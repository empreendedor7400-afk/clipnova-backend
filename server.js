'use strict';
/*
 * ClipNova - servidor de download (Node.js 20+, sem dependências).
 * Aceita apenas links diretos HTTPS para ficheiros MP4 e WEBM públicos.
 * O ficheiro passa em fluxo da origem para o visitante: nada é escrito em disco,
 * por isso não existem ficheiros temporários para limpar.
 */
const http = require('node:http');
const https = require('node:https');
const dns = require('node:dns');
const net = require('node:net');

/* ---------- Endereços de rede proibidos (proteção SSRF) ---------- */
const blocked = new net.BlockList();
[['0.0.0.0', 8], ['10.0.0.0', 8], ['100.64.0.0', 10], ['127.0.0.0', 8], ['169.254.0.0', 16],
 ['172.16.0.0', 12], ['192.0.0.0', 24], ['192.0.2.0', 24], ['192.88.99.0', 24], ['192.168.0.0', 16],
 ['198.18.0.0', 15], ['198.51.100.0', 24], ['203.0.113.0', 24], ['224.0.0.0', 4], ['240.0.0.0', 4]]
  .forEach(([a, p]) => blocked.addSubnet(a, p, 'ipv4'));
const global6 = new net.BlockList();
global6.addSubnet('2000::', 3, 'ipv6');
const special6 = new net.BlockList();
[['2001::', 23], ['2001:db8::', 32], ['2002::', 16], ['3fff::', 20]]
  .forEach(([a, p]) => special6.addSubnet(a, p, 'ipv6'));

function isPublicIp(ip) {
  const v = net.isIP(ip);
  if (v === 4) return !blocked.check(ip, 'ipv4');
  if (v === 6) return global6.check(ip, 'ipv6') && !special6.check(ip, 'ipv6');
  return false;
}

/* ---------- Plataformas sem download autorizado ---------- */
const PLATFORMS = {
  YouTube: ['youtube.com', 'youtu.be', 'youtube-nocookie.com', 'googlevideo.com'],
  TikTok: ['tiktok.com', 'tiktokcdn.com'],
  Instagram: ['instagram.com', 'cdninstagram.com'],
  Facebook: ['facebook.com', 'fb.watch', 'fbcdn.net'],
};
function platformOf(host) {
  return Object.keys(PLATFORMS).find((name) =>
    PLATFORMS[name].some((d) => host === d || host.endsWith('.' + d))) || null;
}
const platformMessage = (p) =>
  `O ClipNova não descarrega vídeos do ${p}: não há aqui uma integração autorizada para esta plataforma.`;

class ApiError extends Error {
  constructor(status, code, message) {
    super(message);
    this.status = status;
    this.code = code;
  }
}

function parseUrl(raw) {
  if (typeof raw !== 'string' || !raw || raw.length > 2048) {
    throw new ApiError(400, 'INVALID_URL', 'Link inválido ou demasiado longo.');
  }
  let u;
  try { u = new URL(raw); } catch { throw new ApiError(400, 'INVALID_URL', 'Link inválido.'); }
  if (u.protocol !== 'https:') throw new ApiError(400, 'INVALID_URL', 'Use um link começado por https://');
  if (u.username || u.password) throw new ApiError(400, 'INVALID_URL', 'Links com utilizador ou palavra-passe não são aceites.');
  u.hostname = u.hostname.replace(/\.+$/, '');
  u.hash = '';
  return u;
}

/* ---------- Deteção do formato pelos primeiros bytes ---------- */
function detectFormat(buf) {
  if (buf.length >= 12 && buf.toString('latin1', 4, 8) === 'ftyp') {
    const brand = buf.toString('latin1', 8, 12);
    if (/^(avif|avis|heic|heix|mif1|msf1|qt  |M4A |M4B )$/.test(brand)) return null;
    return { format: 'mp4', type: 'video/mp4' };
  }
  if (buf.length >= 4 && buf.readUInt32BE(0) === 0x1a45dfa3 && buf.subarray(0, 64).includes('webm')) {
    return { format: 'webm', type: 'video/webm' };
  }
  return null;
}

function fileName(u, format) {
  let base = u.pathname.split('/').pop() || '';
  try { base = decodeURIComponent(base); } catch { /* fica como está */ }
  base = base.replace(/\.(mp4|webm|m4v)$/i, '')
    .normalize('NFKD').replace(/[^A-Za-z0-9 _-]/g, '').trim().slice(0, 80);
  return `${base || 'clipnova-video'}.${format}`;
}

function createServer(options = {}) {
  const env = options.env || process.env;
  const num = (name, fallback) => (Number(env[name]) > 0 ? Number(env[name]) : fallback);
  const cfg = {
    origins: String(env.ALLOWED_ORIGINS || '').split(',')
      .map((s) => s.trim().replace(/\/+$/, '')).filter(Boolean),
    maxBytes: num('MAX_MB', 200) * 1048576,
    maxMs: num('MAX_SECONDS', 600) * 1000,
    idleMs: num('IDLE_SECONDS', 20) * 1000,
    maxActive: num('MAX_CONCURRENT', 3),
    ratePerMin: num('RATE_PER_MINUTE', 20),
  };
  // As três opções seguintes só existem para os testes automáticos (não há variável de ambiente).
  const resolver = options.resolver || dns.lookup;
  const allowIp = options.allowIp || isPublicIp;
  const extraTls = options.tls || {};
  const anyPort = Boolean(options.anyPort);

  let active = 0;
  const hits = new Map();
  const sweep = setInterval(() => {
    const now = Date.now();
    for (const [ip, h] of hits) if (now - h.start > 60000) hits.delete(ip);
  }, 60000);
  sweep.unref();

  function rateLimit(req) {
    // Atrás do proxy do alojamento, o IP do visitante vem em X-Forwarded-For. É um limite básico: o cabeçalho pode ser forjado.
    const ip = String(req.headers['x-forwarded-for'] || '').split(',')[0].trim() || req.socket.remoteAddress;
    const now = Date.now();
    let h = hits.get(ip);
    if (!h || now - h.start > 60000) { h = { start: now, n: 0 }; hits.set(ip, h); }
    if (++h.n > cfg.ratePerMin) throw new ApiError(429, 'RATE_LIMIT', 'Demasiados pedidos. Espere um minuto.');
  }

  // Valida TODOS os IPs no momento da ligação (impede DNS rebinding).
  function safeLookup(hostname, opts, callback) {
    resolver(hostname, { all: true }, (err, list) => {
      if (err || !list || !list.length) {
        return callback(new ApiError(400, 'DNS', 'Não foi possível encontrar esse endereço.'));
      }
      if (!list.every((a) => allowIp(a.address))) {
        return callback(new ApiError(403, 'BLOCKED_ADDRESS', 'Esse endereço não é permitido.'));
      }
      if (opts && opts.all) return callback(null, list);
      return callback(null, list[0].address, list[0].family);
    });
  }

  /* Abre o link seguindo até 5 redirecionamentos, validando cada um. */
  function openUpstream(url, headers, signal, hop = 0) {
    return new Promise((resolve, reject) => {
      const host = url.hostname.replace(/^\[|\]$/g, '');
      const platform = platformOf(host);
      if (platform) return reject(new ApiError(403, 'PLATFORM', platformMessage(platform)));
      if (!anyPort && url.port && url.port !== '443') {
        return reject(new ApiError(403, 'BLOCKED_ADDRESS', 'Só é permitida a porta HTTPS normal.'));
      }
      // Um IP escrito no link não passa pelo DNS, por isso é verificado aqui.
      if (net.isIP(host) && !allowIp(host)) {
        return reject(new ApiError(403, 'BLOCKED_ADDRESS', 'Esse endereço não é permitido.'));
      }
      const req = https.request(url, {
        ...extraTls,
        method: 'GET',
        agent: false,
        lookup: safeLookup,
        signal,
        headers: { 'User-Agent': 'ClipNova/1.0', 'Accept-Encoding': 'identity', Accept: 'video/mp4,video/webm,*/*;q=0.5', ...headers },
      });
      req.setTimeout(cfg.idleMs, () => req.destroy(new ApiError(504, 'TIMEOUT', 'A origem demorou demasiado a responder.')));
      req.on('error', (e) => reject(e instanceof ApiError ? e
        : new ApiError(502, 'UPSTREAM', 'Não foi possível obter o ficheiro na origem.')));
      req.on('response', (res) => {
        const code = res.statusCode;
        if ([301, 302, 303, 307, 308].includes(code)) {
          res.destroy();
          if (hop >= 5 || !res.headers.location) return reject(new ApiError(502, 'REDIRECT', 'Demasiados redirecionamentos.'));
          let next;
          try { next = parseUrl(new URL(res.headers.location, url).href); } catch (e) {
            return reject(e instanceof ApiError ? e : new ApiError(502, 'REDIRECT', 'Redirecionamento inválido.'));
          }
          return resolve(openUpstream(next, headers, signal, hop + 1));
        }
        if (code === 401 || code === 403) { res.destroy(); return reject(new ApiError(403, 'PRIVATE', 'A origem não permite o acesso a este ficheiro.')); }
        if (code === 404 || code === 410) { res.destroy(); return reject(new ApiError(404, 'NOT_FOUND', 'O ficheiro não existe na origem.')); }
        if (code !== 200 && code !== 206) { res.destroy(); return reject(new ApiError(502, 'UPSTREAM', `A origem respondeu com o erro ${code}.`)); }
        if (res.headers['content-encoding'] && res.headers['content-encoding'] !== 'identity') {
          res.destroy();
          return reject(new ApiError(502, 'UPSTREAM', 'A origem enviou o ficheiro comprimido, o que não é suportado.'));
        }
        return resolve(res);
      });
      req.end();
    });
  }

  const tooBig = () => new ApiError(413, 'TOO_LARGE', `O ficheiro ultrapassa o limite de ${Math.round(cfg.maxBytes / 1048576)} MB.`);

  async function analyze(rawUrl, signal) {
    const url = parseUrl(rawUrl);
    const platform = platformOf(url.hostname);
    if (platform) return { ok: true, supported: false, platform, options: [], message: platformMessage(platform) };

    const res = await openUpstream(url, { Range: 'bytes=0-4095' }, signal);
    let size = 0;
    const range = /\/(\d+)\s*$/.exec(res.headers['content-range'] || '');
    if (res.statusCode === 206 && range) size = Number(range[1]);
    else if (res.statusCode === 200) size = Number(res.headers['content-length']) || 0;

    const chunks = [];
    let got = 0;
    for await (const chunk of res) {
      chunks.push(chunk);
      got += chunk.length;
      if (got >= 64) break; // break fecha a ligação
    }
    const kind = detectFormat(Buffer.concat(chunks));
    if (!kind) {
      return { ok: true, supported: false, options: [], message: 'Este link não é um ficheiro MP4 ou WEBM. Cole o link direto do ficheiro, não o da página.' };
    }
    if (size > cfg.maxBytes) throw tooBig();
    return {
      ok: true,
      supported: true,
      platform: null,
      video: { name: fileName(url, kind.format), format: kind.format, size },
      options: [{ id: 'original', label: `Original (${kind.format.toUpperCase()})`, format: kind.format, size }],
    };
  }

  async function download(rawUrl, quality, response, signal) {
    if (quality !== 'original') throw new ApiError(400, 'QUALITY', 'Qualidade não disponível.');
    const url = parseUrl(rawUrl);
    const res = await openUpstream(url, {}, signal);
    try {
      if (res.statusCode !== 200) throw new ApiError(502, 'UPSTREAM', 'A origem não enviou o ficheiro completo.');
      const size = Number(res.headers['content-length']) || 0;
      if (size > cfg.maxBytes) throw tooBig();

      const iterator = res[Symbol.asyncIterator]();
      let head = Buffer.alloc(0);
      while (head.length < 64) {
        const { value, done } = await iterator.next();
        if (done) break;
        head = Buffer.concat([head, value]);
      }
      const kind = detectFormat(head);
      if (!kind) throw new ApiError(415, 'NOT_VIDEO', 'O link não é um ficheiro MP4 ou WEBM.');

      const headers = {
        'Content-Type': kind.type,
        'Content-Disposition': `attachment; filename="${fileName(url, kind.format)}"`,
      };
      if (size) headers['Content-Length'] = size;
      response.writeHead(200, headers);

      let sent = 0;
      const write = async (chunk) => {
        sent += chunk.length;
        if (sent > cfg.maxBytes) throw tooBig();
        if (!response.write(chunk)) {
          await new Promise((ok, no) => {
            const clean = () => { response.off('drain', onDrain); response.off('close', onClose); };
            const onDrain = () => { clean(); ok(); };
            const onClose = () => { clean(); no(new Error('cliente desligou')); };
            response.on('drain', onDrain);
            response.on('close', onClose);
          });
        }
      };
      await write(head);
      for (;;) {
        const { value, done } = await iterator.next();
        if (done) break;
        await write(value);
      }
      if (!res.complete || (size && sent !== size)) throw new Error('ficheiro incompleto');
      response.end();
    } finally {
      res.destroy();
    }
  }

  function json(response, status, body) {
    response.writeHead(status, { 'Content-Type': 'application/json; charset=utf-8' });
    response.end(JSON.stringify(body));
  }

  function readBody(req) {
    return new Promise((resolve, reject) => {
      let data = '';
      req.on('data', (c) => {
        data += c;
        if (data.length > 4096) { reject(new ApiError(413, 'BODY', 'Pedido demasiado grande.')); req.destroy(); }
      });
      req.on('end', () => {
        try { resolve(JSON.parse(data || '{}') || {}); } catch { reject(new ApiError(400, 'JSON', 'Pedido inválido.')); }
      });
      req.on('error', reject);
    });
  }

  const server = http.createServer(async (req, res) => {
    res.setHeader('Vary', 'Origin');
    res.setHeader('X-Content-Type-Options', 'nosniff');
    res.setHeader('Cache-Control', 'no-store');
    const abort = new AbortController();
    let deadline;
    let counted = false;
    res.on('close', () => abort.abort());
    try {
      const u = new URL(req.url, 'http://localhost');
      const origin = req.headers.origin;
      const allowed = origin && cfg.origins.includes(origin);
      if (allowed) {
        res.setHeader('Access-Control-Allow-Origin', origin);
        res.setHeader('Access-Control-Expose-Headers', 'Content-Length, Content-Disposition');
      }
      if (u.pathname === '/api/health' && req.method === 'GET') {
        return json(res, 200, { ok: true, service: 'clipnova', originsConfigured: cfg.origins.length > 0, originAllowed: Boolean(allowed), maxMB: cfg.maxBytes / 1048576 });
      }
      if (origin && !allowed) throw new ApiError(403, 'ORIGIN', 'Este site não está autorizado a usar o servidor.');
      if (req.method === 'OPTIONS') {
        res.writeHead(204, { 'Access-Control-Allow-Methods': 'GET, POST, OPTIONS', 'Access-Control-Allow-Headers': 'Content-Type', 'Access-Control-Max-Age': '600' });
        return res.end();
      }
      const route = `${req.method} ${u.pathname}`;
      if (!['POST /api/analyze', 'GET /api/options', 'GET /api/download'].includes(route)) {
        throw new ApiError(404, 'ROUTE', 'Endereço não encontrado.');
      }
      rateLimit(req);
      if (active >= cfg.maxActive) throw new ApiError(503, 'BUSY', 'O servidor está ocupado. Tente dentro de instantes.');
      active++;
      counted = true;
      deadline = setTimeout(() => { abort.abort(); if (res.headersSent) res.destroy(); }, cfg.maxMs);

      if (route === 'GET /api/download') {
        await download(u.searchParams.get('url'), u.searchParams.get('quality') || 'original', res, abort.signal);
      } else {
        const target = route === 'POST /api/analyze' ? (await readBody(req)).url : u.searchParams.get('url');
        json(res, 200, await analyze(target, abort.signal));
      }
    } catch (e) {
      if (res.headersSent) { res.destroy(); return; }
      if (res.destroyed) return;
      const known = abort.signal.aborted ? new ApiError(504, 'TIMEOUT', 'O pedido excedeu o tempo limite.')
        : e instanceof ApiError ? e
          : new ApiError(502, 'UPSTREAM', 'Não foi possível obter o ficheiro na origem.');
      json(res, known.status, { ok: false, error: { code: known.code, message: known.message } });
    } finally {
      clearTimeout(deadline);
      if (counted) active--;
    }
  });
  server.requestTimeout = 30000;
  server.on('close', () => clearInterval(sweep));
  return server;
}

module.exports = { createServer, isPublicIp, detectFormat, platformOf };

if (require.main === module) {
  const port = Number(process.env.PORT) || 3000;
  createServer().listen(port, '0.0.0.0', () => {
    console.log(`ClipNova backend na porta ${port}`);
    if (!process.env.ALLOWED_ORIGINS) console.warn('AVISO: ALLOWED_ORIGINS vazio; o site não conseguirá usar o servidor.');
  });
}
