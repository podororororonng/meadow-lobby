"use strict";
// MeadowArena v2.24 Global Lobby Server (Node.js / Render drop-in replacement for server.js)
// Zero new dependencies: uses only built-in http, crypto, fs, path + existing ws.
// Combat gameplay stays on encrypted Unity Relay (no frame forwarding).

const http = require("http");
const crypto = require("crypto");
const fs = require("fs");
const path = require("path");
const { WebSocketServer } = require("ws");

const PORT = Number(process.env.PORT || 8080);
const MAX_USERS = Number(process.env.MAX_USERS || 50);
const SERVER_CODE_BUILD_VER = 224;
const LATEST_BUILD_VER = Math.max(SERVER_CODE_BUILD_VER, Number(process.env.LATEST_BUILD_VER || SERVER_CODE_BUILD_VER));
const MIN_BUILD_VER = Math.max(SERVER_CODE_BUILD_VER, Number(process.env.MIN_BUILD_VER || SERVER_CODE_BUILD_VER));
const MAX_CHAT_HISTORY = 300;
const SINGLE_REPORT_FALLBACK_MS = 6000;
const formatBuildVer = v => (Number.isFinite(v) && v > 0 ? `v${Math.floor(v / 100)}.${String(v % 100).padStart(2, "0")}` : "v0.00");
const ELO_START = 1500;
const ELO_MIN = 100;
const ELO_MAX = 3500;
const ELO_SILVER = 1100;
const ELO_GOLD = 1300;
const ELO_PLATINUM = 1500;
const ELO_DIAMOND = 1700;
const ELO_MASTER = 1900;
const ELO_GRANDMASTER = 2100;
let unifiedServerSeq = Date.now() * 1000;
const nextServerSeq = () => ++unifiedServerSeq;
function getAuthoritativeTierName(elo) {
  const p = Math.round(Number(elo) || ELO_START);
  if (p >= ELO_GRANDMASTER) return "Grandmaster";
  if (p >= ELO_MASTER) return "Master";
  if (p >= ELO_DIAMOND) return "Diamond";
  if (p >= ELO_PLATINUM) return "Platinum";
  if (p >= ELO_GOLD) return "Gold";
  if (p >= ELO_SILVER) return "Silver";
  return "Bronze";
}

const NICK_CHANGE_COOLDOWN_SEC = 7 * 86400; // 주 1회(7일) 닉네임 변경 제한
const PLACEMENT_SETS = 10;
const K_PLACEMENT = 48;
const K_NORMAL = 32;
const INACTIVE_SEC = 30 * 86400;
const COMP_HEROES = 9;
// 중복 실행 차단은 playerId가 담당한다. IP 제한은 도배 방지용이라 여유 있게 둔다(같은 집/PC방/모바일 NAT 허용).
const MAX_PER_IP_DEFAULT = Number(process.env.MAX_PER_IP || 12);
// 호스팅 프록시 뒤에서는 소켓 주소가 프록시 주소이므로, 플랫폼 헤더 -> x-forwarded-for -> 소켓 주소 순으로 안전 폴백한다.
const CLIENT_IP_HEADER = (process.env.CLIENT_IP_HEADER || (process.env.RENDER ? "cf-connecting-ip" : process.env.FLY_APP_NAME ? "fly-client-ip" : "")).toLowerCase();
function resolveClientIp(req) {
  if (!req || !req.headers) return "unknown";
  if (CLIENT_IP_HEADER) {
    const primary = String(req.headers[CLIENT_IP_HEADER] || "").split(",")[0].trim();
    if (primary) return primary;
  }
  const xff = String(req.headers["x-forwarded-for"] || "").split(",")[0].trim();
  if (xff) return xff;
  const fly = String(req.headers["fly-client-ip"] || "").split(",")[0].trim();
  if (fly) return fly;
  return (req.socket && req.socket.remoteAddress) || "unknown";
}
const META_DAILY_PAIR_CAP = 12;
const MATCH_LOG_RETENTION_SEC = 30 * 86400; // 중복 방지용 matchId 로그만 30일 보관 (유저 Elo/전적/승률은 영구 보존)
const RECENT_PAIR_TTL_MS = 45 * 60 * 1000;  // 최근 45분 내 실제 매칭/초대/온라인 대전 흔적

const DB_FILE = process.env.MEADOW_LADDER_DB || path.join(__dirname, "meadow_ladder_db.json");
const DB_BACKUP_FILE = DB_FILE + ".bak";
if (process.env.RENDER && !process.env.MEADOW_LADDER_DB) {
  console.warn("[DB] WARNING: Running on Render without MEADOW_LADDER_DB pointing to a Persistent Disk. Rank DB will reset on restart/redeploy!");
}

const players = new Map();       // sessionId -> live session
const watching = new Map();      // viewerSid -> hostSid
const pending = new Map();       // "fromSid|toSid" -> expireMs
const pendingMatches = new Map();// matchId -> { ts, reports: Map(pid -> rep) }
const pendingMeta = new Map();   // matchId -> { ts, reports: Map(pid -> rep) }
const ips = new Map();           // ip -> count
const recentMatchPairs = new Map(); // "pidA|pidB" -> expireMs (단독 보고 랜뽑 구제 + 쌩판 남 Elo 강탈 차단)
const recentOnlineMatchPid = new Map(); // pidLower -> expireMs (최근 45분 내 온라인 대전 상태였던 유저)

function pairKeyPid(a, b) {
  const x = String(a || "").toLowerCase();
  const y = String(b || "").toLowerCase();
  if (!x || !y || x === y) return "";
  return x < y ? `${x}|${y}` : `${y}|${x}`;
}
function markRecentMatchPair(pidA, pidB) {
  const k = pairKeyPid(pidA, pidB);
  if (!k) return;
  const exp = Date.now() + RECENT_PAIR_TTL_MS;
  recentMatchPairs.set(k, exp);
  if (recentMatchPairs.size > 4096) {
    const now = Date.now();
    for (const [pk, pe] of recentMatchPairs) if (pe < now) recentMatchPairs.delete(pk);
  }
}
function hasPlausibleMatchEvidence(pidA, pidB) {
  const now = Date.now();
  const k = pairKeyPid(pidA, pidB);
  if (k && (recentMatchPairs.get(k) || 0) > now) return true;
  // 둘 다 최근 45분 내 실제 온라인 매치(status==="match") 상태였다면 정상 대전 후 랜뽑으로 인정
  const aLow = String(pidA || "").toLowerCase();
  const bLow = String(pidB || "").toLowerCase();
  if ((recentOnlineMatchPid.get(aLow) || 0) > now && (recentOnlineMatchPid.get(bLow) || 0) > now) return true;
  return false;
}

function createEmptyHeroMeta() {
  const obj = {};
  for (let i = 0; i < COMP_HEROES; i++) obj[String(i)] = { w: 0, l: 0, picks: 0 };
  return obj;
}

// Persistent all-time player database (JSON, atomic save + .bak fallback, NEVER wipes existing records)
let ladderDb = { players: {}, matches: {}, heroMeta: createEmptyHeroMeta(), matchups: {}, metaMatches: {}, metaDaily: {}, chatHistory: [] };
for (const candidate of [DB_FILE, DB_BACKUP_FILE]) {
  try {
    if (!fs.existsSync(candidate)) continue;
    const parsed = JSON.parse(fs.readFileSync(candidate, "utf8"));
    if (parsed && typeof parsed === "object") {
      ladderDb.players = parsed.players && typeof parsed.players === "object" ? parsed.players : {};
      ladderDb.matches = parsed.matches && typeof parsed.matches === "object" ? parsed.matches : {};
      ladderDb.heroMeta = parsed.heroMeta && typeof parsed.heroMeta === "object" ? parsed.heroMeta : createEmptyHeroMeta();
      for (let i = 0; i < COMP_HEROES; i++) {
        if (!ladderDb.heroMeta[String(i)]) ladderDb.heroMeta[String(i)] = { w: 0, l: 0, picks: 0 };
      }
      ladderDb.matchups = parsed.matchups && typeof parsed.matchups === "object" ? parsed.matchups : {};
      ladderDb.metaMatches = parsed.metaMatches && typeof parsed.metaMatches === "object" ? parsed.metaMatches : {};
      ladderDb.metaDaily = parsed.metaDaily && typeof parsed.metaDaily === "object" ? parsed.metaDaily : {};
      ladderDb.chatHistory = Array.isArray(parsed.chatHistory) ? parsed.chatHistory.slice(-MAX_CHAT_HISTORY) : [];
      console.log(`[DB] Loaded ${Object.keys(ladderDb.players).length} players & ${ladderDb.chatHistory.length} chats from ${candidate}`);
      break;
    }
  } catch (e) {
    console.warn(`[DB] Load warning (${candidate}):`, e.message);
  }
}

function pruneOldMatchLogs() {
  const cutoff = Math.floor(Date.now() / 1000) - MATCH_LOG_RETENTION_SEC;
  if (ladderDb.matches && typeof ladderDb.matches === "object") {
    for (const [mid, mrec] of Object.entries(ladderDb.matches)) {
      if (mrec && Number(mrec.createdAt) > 0 && Number(mrec.createdAt) < cutoff) delete ladderDb.matches[mid];
    }
  }
  if (ladderDb.metaMatches && typeof ladderDb.metaMatches === "object") {
    for (const [mid, mrec] of Object.entries(ladderDb.metaMatches)) {
      if (mrec && Number(mrec.ts) > 0 && Number(mrec.ts) < cutoff) delete ladderDb.metaMatches[mid];
    }
  }
}

let _supaRestoreDone = false;
let saveTimer = null;
function saveDbSoon() {
  if (saveTimer) return;
  saveTimer = setTimeout(() => {
    saveTimer = null;
    try {
      pruneOldMatchLogs();
      const tmp = DB_FILE + ".tmp";
      fs.writeFileSync(tmp, JSON.stringify(ladderDb), "utf8");
      if (fs.existsSync(DB_FILE)) {
        try { fs.copyFileSync(DB_FILE, DB_BACKUP_FILE); } catch {}
      }
      fs.renameSync(tmp, DB_FILE);
    } catch (e) {
      console.warn("[DB] Save warning:", e.message);
    }
    pushDbToSupabaseSoon();
  }, 150);
}

// ---------- [v2.10] Zero-Dependency Supabase Free-Tier Persistent DB Sync (Protects Render Free-Tier Restarts!) ----------
const SUPABASE_URL = String(process.env.SUPABASE_URL || "").trim().replace(/\/+$/, "");
const SUPABASE_SERVICE_KEY = String(process.env.SUPABASE_SERVICE_KEY || "").trim();
const SUPABASE_KV_TABLE = String(process.env.SUPABASE_KV_TABLE || "meadow_kv").trim();
let _supaTimer = null;

function pushDbToSupabaseSoon() {
  if (!_supaRestoreDone) return; // 콜드 부트 복원 완료 전에는 절대 빈 DB로 클라우드를 덮어쓰지 않음!
  if (!SUPABASE_URL || !SUPABASE_SERVICE_KEY || typeof fetch !== "function") return;
  if (_supaTimer) return;
  _supaTimer = setTimeout(async () => {
    _supaTimer = null;
    try {
      const resp = await fetch(`${SUPABASE_URL}/rest/v1/${SUPABASE_KV_TABLE}?on_conflict=key`, {
        method: "POST",
        headers: {
          "apikey": SUPABASE_SERVICE_KEY,
          "Authorization": `Bearer ${SUPABASE_SERVICE_KEY}`,
          "Content-Type": "application/json",
          "Prefer": "resolution=merge-duplicates,return=minimal"
        },
        body: JSON.stringify({ key: "ladder_db", value: ladderDb, updated_at: new Date().toISOString() })
      });
      if (!resp.ok) console.warn(`[Supabase] Push HTTP ${resp.status}`);
    } catch (e) {
      console.warn("[Supabase] Push warning:", e.message);
    }
  }, 3000);
}

async function restoreDbFromSupabaseIfConfigured() {
  if (!SUPABASE_URL || !SUPABASE_SERVICE_KEY || typeof fetch !== "function") { _supaRestoreDone = true; return; }
  try {
    const resp = await fetch(`${SUPABASE_URL}/rest/v1/${SUPABASE_KV_TABLE}?key=eq.ladder_db&select=value`, {
      headers: {
        "apikey": SUPABASE_SERVICE_KEY,
        "Authorization": `Bearer ${SUPABASE_SERVICE_KEY}`
      }
    });
    if (!resp.ok) { console.warn(`[Supabase] Restore HTTP ${resp.status} — cloud push kept paused to protect remote DB`); return; }
    const rows = await resp.json();
    const remote = Array.isArray(rows) && rows[0] && rows[0].value ? rows[0].value : null;
    if (!remote || typeof remote !== "object") return;
    const localCount = Object.keys(ladderDb.players || {}).length;
    const remoteCount = Object.keys(remote.players || {}).length;
    const localMatchCount = Object.keys(ladderDb.matches || {}).length;
    const remoteMatchCount = Object.keys(remote.matches || {}).length;
    if (remoteCount > localCount || (remoteCount === localCount && remoteMatchCount >= localMatchCount && remoteCount > 0)) {
      const mergedPlayers = Object.assign({}, remote.players || {});
      for (const [k, lrec] of Object.entries(ladderDb.players || {})) {
        const rrec = mergedPlayers[k];
        if (!rrec || (lrec.updatedAt || 0) > (rrec.updatedAt || 0)) mergedPlayers[k] = Object.assign({}, lrec);
        else mergedPlayers[k] = Object.assign({}, rrec);
        // [v2.24] Never regress persistent parkour / ball rally records on restart merge!
        if (rrec && lrec) {
          const lp = int(lrec.parkourBestMs, 0, 36000000, 0);
          const rp = int(rrec.parkourBestMs, 0, 36000000, 0);
          mergedPlayers[k].parkourBestMs = (lp > 0 && rp > 0) ? Math.min(lp, rp) : Math.max(lp, rp);
          mergedPlayers[k].parkourClears = Math.max(int(lrec.parkourClears, 0, 999999, 0), int(rrec.parkourClears, 0, 999999, 0));
          mergedPlayers[k].ballBestRally = Math.max(int(lrec.ballBestRally, 0, 5000, 0), int(rrec.ballBestRally, 0, 5000, 0));
        }
      }
      ladderDb.players = mergedPlayers;
      ladderDb.matches = Object.assign({}, remote.matches || {}, ladderDb.matches || {});
      if (remote.heroMeta && localMatchCount === 0) ladderDb.heroMeta = remote.heroMeta;
      if (remote.matchups && localMatchCount === 0) ladderDb.matchups = remote.matchups;
      if (remote.metaMatches) ladderDb.metaMatches = Object.assign({}, remote.metaMatches || {}, ladderDb.metaMatches || {});
      if (Array.isArray(remote.chatHistory) && ladderDb.chatHistory.length === 0)
        ladderDb.chatHistory = remote.chatHistory.slice(-MAX_CHAT_HISTORY);
      console.log(`[Supabase] Restored ${Object.keys(ladderDb.players).length} players (${Object.keys(ladderDb.matches).length} matches) from cloud backup!`);
    }
    _supaRestoreDone = true;
  } catch (e) {
    console.warn("[Supabase] Restore warning (cloud push paused to avoid wiping remote DB):", e.message);
  }
}

// ---------- Sanitizers ----------
const safeText = (v, n = 120) => {
  if (typeof v !== "string") return "";
  return v
    .replace(/[\u0000-\u001f\u007f\u200b-\u200f\ufeff\u202a-\u202e\u2066-\u2069\u0300-\u036f<>|]/g, "")
    .trim()
    .slice(0, n);
};

const RESERVED_NICKS = new Set([
  "system", "admin", "administrator", "gm", "moderator", "mod", "dev", "developer",
  "bot", "server", "host", "guest", "null", "undefined", "unknown",
  "운영자", "관리자", "시스템", "어드민", "개발자", "공지"
]);

const safeNick = (v, n = 14) => {
  const cleaned = safeText(v, n)
    .replace(/[^\w\u3131-\u318E\uAC00-\uD7A3\u3040-\u30FF\u4E00-\u9FFF \-]/g, "")
    .replace(/\s+/g, " ")
    .trim();
  return cleaned.slice(0, n) || "Player";
};

function validateNicknameStrict(pid, rawNick) {
  const cleaned = safeText(rawNick, 14)
    .replace(/[^\w\u3131-\u318E\uAC00-\uD7A3\u3040-\u30FF\u4E00-\u9FFF \-]/g, "")
    .replace(/\s+/g, " ")
    .trim();
  if (cleaned.length < 2) return { ok: false, reason: "닉네임은 최소 2글자 이상이어야 합니다." };
  if (cleaned.length > 14) return { ok: false, reason: "닉네임은 최대 14글자까지 가능합니다." };
  if (/^[\u3131-\u318E\s\-]+$/.test(cleaned)) return { ok: false, reason: "자음/모음만으로 구성된 닉네임은 사용할 수 없습니다." };
  const low = cleaned.toLowerCase();
  if (RESERVED_NICKS.has(low) || low.startsWith("admin") || low.startsWith("system") || low.startsWith("운영자") || low.startsWith("관리자"))
    return { ok: false, reason: "예약된 닉네임은 사용할 수 없습니다." };
  const pidLow = pid ? pid.toLowerCase() : "";
  for (const [opid, rec] of Object.entries(ladderDb.players)) {
    if (opid.toLowerCase() !== pidLow && safeNick(rec.nickname, 14).toLowerCase() === low)
      return { ok: false, reason: `'${cleaned}' 닉네임은 이미 다른 유저가 사용 중입니다.` };
  }
  for (const s of players.values()) {
    if (s.pid && s.pid.toLowerCase() !== pidLow && safeNick(s.nickname, 14).toLowerCase() === low)
      return { ok: false, reason: `'${cleaned}' 닉네임은 이미 다른 유저가 사용 중입니다.` };
  }
  return { ok: true, nickname: cleaned };
}

let chatMsgSeq = Date.now();
function recordLobbyChatHistory(pkt) {
  if (!pkt || !pkt.text) return;
  ladderDb.chatHistory.push({
    msgId: pkt.msgId || `${++chatMsgSeq}`,
    id: pkt.id || "",
    nickname: pkt.nickname || "Player",
    text: pkt.text,
    status: pkt.status || "cafe",
    scope: pkt.scope || "lobby",
    ts: pkt.ts || Math.floor(Date.now() / 1000)
  });
  if (ladderDb.chatHistory.length > MAX_CHAT_HISTORY)
    ladderDb.chatHistory = ladderDb.chatHistory.slice(-MAX_CHAT_HISTORY);
  saveDbSoon();
}

const safePid = v => {
  if (typeof v !== "string") return "";
  const c = v.replace(/[^A-Za-z0-9_\-]/g, "").slice(0, 40);
  return c.length >= 3 ? c : "";
};

const safeMatchId = v => {
  if (typeof v !== "string") return "";
  const c = v.replace(/[^A-Za-z0-9_\-]/g, "").slice(0, 80);
  return c.length >= 3 ? c : "";
};

const ROSTER_SLOTS = 10;
const DEF_CSV_0 = "0,0,0,0,0,0,0,0,0,0";
const DEF_CSV_1 = "1,1,1,1,1,1,1,1,1,1";
const safeCsv6 = (v, def = DEF_CSV_0) => {
  if (typeof v !== "string") return def;
  const parts = v.split(",");
  if (parts.length < 6) return def;
  const fillVal = def.startsWith("1") ? "1" : "0";
  const out = [];
  for (let i = 0; i < ROSTER_SLOTS; i++) {
    const n = i < parts.length ? Number.parseInt(parts[i], 10) : Number.parseInt(fillVal, 10);
    out.push(String(Number.isFinite(n) ? Math.max(0, Math.min(999999, n)) : 0));
  }
  return out.join(",");
};

const mergeMaxCsv = (existing, incoming, def = DEF_CSV_0) => {
  const a = safeCsv6(existing, def).split(",").map(x => Number.parseInt(x, 10) || 0);
  const b = safeCsv6(incoming, def).split(",").map(x => Number.parseInt(x, 10) || 0);
  const out = [];
  for (let i = 0; i < ROSTER_SLOTS; i++) out.push(String(Math.max(a[i] || 0, b[i] || 0)));
  return out.join(",");
};

const safeCc = v => {
  if (typeof v !== "string") return "GL";
  const letters = v.toUpperCase().replace(/[^A-Z]/g, "").slice(0, 2);
  return letters.length === 2 ? letters : "GL";
};

const int = (v, a, b, def = a) => (Number.isFinite(v) ? Math.max(a, Math.min(b, Math.floor(v))) : def);
const code = v => (typeof v === "string" && /^[A-Z0-9]{4,12}$/.test(v) ? v : "");

const VALID_STATUSES = new Set([
  "cafe", "single", "training", "ai", "roguelike", "local2p",
  "match", "coop_training", "spectating", "waiting", "menu", "afk"
]);

function disambiguateNick(pid, rawNick) {
  const nick = safeNick(rawNick, 16);
  if (!pid) return nick;
  const low = nick.toLowerCase();
  let dup = false;
  for (const [opid, rec] of Object.entries(ladderDb.players)) {
    if (opid !== pid && safeNick(rec.nickname).toLowerCase() === low) {
      dup = true;
      break;
    }
  }
  if (!dup) {
    for (const s of players.values()) {
      if (s.pid && s.pid !== pid && safeNick(s.nickname).toLowerCase() === low) {
        dup = true;
        break;
      }
    }
  }
  return dup ? `${nick}#${pid.slice(-4)}` : nick;
}

function findDbPlayerKey(pid) {
  if (!pid) return "";
  if (Object.prototype.hasOwnProperty.call(ladderDb.players, pid)) return pid;
  const low = pid.toLowerCase();
  for (const k of Object.keys(ladderDb.players)) {
    if (k.toLowerCase() === low) return k;
  }
  return "";
}

function syncTourneyPlayerNickname(sid, pid, displayNick) {
  if (!tournaments || tournaments.size === 0) return false;
  let changed = false;
  const pidLow = pid ? pid.toLowerCase() : "";
  for (const rm of tournaments.values()) {
    if (!rm || !Array.isArray(rm.players)) continue;
    for (const tp of rm.players) {
      if (!tp || tp.isAI) continue;
      if (tp.id === sid || (pidLow && tp.pid && tp.pid.toLowerCase() === pidLow)) {
        if (tp.nickname !== displayNick) {
          tp.nickname = displayNick;
          changed = true;
        }
      }
    }
  }
  return changed;
}

function getOrCreateDbPlayer(pid, nickname, mainChar, charW, charL, charLv) {
  const nowSec = Math.floor(Date.now() / 1000);
  const existingKey = findDbPlayerKey(pid);
  const canonicalPid = existingKey || pid;
  let rec = existingKey ? ladderDb.players[existingKey] : null;
  const cwIn = charW ? safeCsv6(charW, DEF_CSV_0) : null;
  const clIn = charL ? safeCsv6(charL, DEF_CSV_0) : null;
  const lvIn = charLv ? safeCsv6(charLv, DEF_CSV_1) : null;
  if (!rec) {
    rec = {
      playerId: canonicalPid,
      nickname: safeNick(nickname || "Player", 16),
      elo: ELO_START,
      rankedSets: 0,
      wins: 0,
      losses: 0,
      peakElo: ELO_START,
      mainChar: int(mainChar, 0, ROSTER_SLOTS - 1, 0),
      lastDelta: 0,
      recent: [],
      updatedAt: nowSec,
      charW: cwIn || DEF_CSV_0,
      charL: clIn || DEF_CSV_0,
      charLv: lvIn || DEF_CSV_1,
      tourneyWins: 0
    };
    ladderDb.players[canonicalPid] = rec;
    saveDbSoon();
    return rec;
  }
  let dirty = false;
  if (nickname) {
    const clean = safeNick(nickname, 16);
    if (clean && clean !== rec.nickname) { rec.nickname = clean; dirty = true; }
  }
  if (Number.isFinite(mainChar)) {
    const mc = int(mainChar, 0, ROSTER_SLOTS - 1, rec.mainChar || 0);
    if (mc !== rec.mainChar) { rec.mainChar = mc; dirty = true; }
  }
  if (cwIn) { const mW = mergeMaxCsv(rec.charW, cwIn, DEF_CSV_0); if (mW !== rec.charW) { rec.charW = mW; dirty = true; } }
  if (clIn) { const mL = mergeMaxCsv(rec.charL, clIn, DEF_CSV_0); if (mL !== rec.charL) { rec.charL = mL; dirty = true; } }
  if (lvIn) { const mLv = mergeMaxCsv(rec.charLv, lvIn, DEF_CSV_1); if (mLv !== rec.charLv) { rec.charLv = mLv; dirty = true; } }
  if (dirty) { rec.updatedAt = nowSec; saveDbSoon(); }
  return rec;
}

function getLeaderboardPayload() {
  const nowSec = Math.floor(Date.now() / 1000);
  const onlinePids = new Set();
  for (const s of players.values()) if (s.pid) onlinePids.add(s.pid);

  // [v2.05] 접속 중·비접속 구분 없이 등록된 모든 플레이어 전원 랭킹 등재
  const all = Object.values(ladderDb.players)
    .sort((a, b) => (b.elo - a.elo) || (b.wins - a.wins) || ((b.tourneyWins || 0) - (a.tourneyWins || 0)) || ((b.updatedAt || 0) - (a.updatedAt || 0)));

  const nickCounts = new Map();
  for (const r of all) {
    const k = safeNick(r.nickname).toLowerCase();
    nickCounts.set(k, (nickCounts.get(k) || 0) + 1);
  }

  const entries = all.map((r, i) => {
    const baseNick = safeNick(r.nickname);
    const dispNick = (nickCounts.get(baseNick.toLowerCase()) || 0) > 1
      ? `${baseNick}#${String(r.playerId).slice(-4)}`
      : baseNick;
    return {
      rank: i + 1,
      playerId: r.playerId,
      nickname: dispNick,
      elo: int(r.elo, ELO_MIN, ELO_MAX, ELO_START),
      tierName: getAuthoritativeTierName(r.elo),
      rankedSets: int(r.rankedSets, 0, 999999, 0),
      wins: int(r.wins, 0, 999999, 0),
      losses: int(r.losses, 0, 999999, 0),
      peakElo: int(r.peakElo, ELO_MIN, ELO_MAX, ELO_START),
      mainChar: int(r.mainChar, 0, ROSTER_SLOTS - 1, 0),
      lastDelta: Number.isFinite(r.lastDelta) ? Math.round(r.lastDelta) : 0,
      recent: Array.isArray(r.recent) ? r.recent.slice(-5).map(x => (x ? 1 : 0)) : [],
      inactive: (nowSec - (r.updatedAt || nowSec)) > INACTIVE_SEC,
      online: onlinePids.has(r.playerId),
      charW: safeCsv6(r.charW, DEF_CSV_0),
      charL: safeCsv6(r.charL, DEF_CSV_0),
      charLv: safeCsv6(r.charLv, DEF_CSV_1),
      tourneyWins: int(r.tourneyWins || 0, 0, 99999, 0)
    };
  });
  return { type: "leaderboard", seq: nextServerSeq(), totalRegistered: entries.length, onlineCount: players.size, entries };
}

function settleVerifiedMatch(matchId, r1, r2, rulesHash) {
  if (r1.pid === r2.pid) return null;
  if (r1.won === r2.won) {
    console.warn(`[MATCH] Result mismatch ignored for ${matchId}: ${r1.pid}(won=${r1.won}) vs ${r2.pid}(won=${r2.won})`);
    return null;
  }
  if (ladderDb.matches[matchId]) return null;

  const p1 = getOrCreateDbPlayer(r1.pid, r1.nickname, r1.mainChar);
  const p2 = getOrCreateDbPlayer(r2.pid, r2.nickname, r2.mainChar);

  const k1 = p1.rankedSets < PLACEMENT_SETS ? K_PLACEMENT : K_NORMAL;
  const k2 = p2.rankedSets < PLACEMENT_SETS ? K_PLACEMENT : K_NORMAL;
  const e1 = 1 / (1 + Math.pow(10, (p2.elo - p1.elo) / 400));
  const e2 = 1 - e1;
  const s1 = r1.won ? 1 : 0;
  const s2 = 1 - s1;

  let d1 = Math.round(k1 * (s1 - e1));
  let d2 = Math.round(k2 * (s2 - e2));
  if (d1 === 0) d1 = r1.won ? 1 : -1;
  if (d2 === 0) d2 = r2.won ? 1 : -1;

  const nowSec = Math.floor(Date.now() / 1000);
  const ne1 = Math.max(ELO_MIN, Math.min(ELO_MAX, p1.elo + d1));
  const ne2 = Math.max(ELO_MIN, Math.min(ELO_MAX, p2.elo + d2));
  const ad1 = ne1 - p1.elo;
  const ad2 = ne2 - p2.elo;

  p1.elo = ne1; p1.rankedSets += 1; p1.wins += r1.won ? 1 : 0; p1.losses += r1.won ? 0 : 1;
  p1.peakElo = Math.max(p1.peakElo || ELO_START, ne1); p1.lastDelta = ad1; p1.updatedAt = nowSec;
  p1.recent = [...(p1.recent || []), r1.won ? 1 : 0].slice(-5);

  p2.elo = ne2; p2.rankedSets += 1; p2.wins += r2.won ? 1 : 0; p2.losses += r2.won ? 0 : 1;
  p2.peakElo = Math.max(p2.peakElo || ELO_START, ne2); p2.lastDelta = ad2; p2.updatedAt = nowSec;
  p2.recent = [...(p2.recent || []), r2.won ? 1 : 0].slice(-5);

  ladderDb.matches[matchId] = {
    p1: p1.playerId, p2: p2.playerId, winner: r1.won ? p1.playerId : p2.playerId,
    d1: ad1, d2: ad2, rulesHash: safeText(rulesHash, 40), createdAt: nowSec
  };
  saveDbSoon();

  return [
    [p1.playerId, { type: "elo_update", seq: nextServerSeq(), tierName: getAuthoritativeTierName(p1.elo), playerId: p1.playerId, elo: p1.elo, rankedSets: p1.rankedSets, wins: p1.wins, losses: p1.losses, peakElo: p1.peakElo, lastDelta: ad1, recent: p1.recent, tourneyWins: p1.tourneyWins || 0 }],
    [p2.playerId, { type: "elo_update", seq: nextServerSeq(), tierName: getAuthoritativeTierName(p2.elo), playerId: p2.playerId, elo: p2.elo, rankedSets: p2.rankedSets, wins: p2.wins, losses: p2.losses, peakElo: p2.peakElo, lastDelta: ad2, recent: p2.recent, tourneyWins: p2.tourneyWins || 0 }]
  ];
}

function recordVerifiedMetaMatch(matchId, r1, r2) {
  if (!matchId || !r1 || !r2) return false;
  if (!r1.pid || !r2.pid || r1.pid === r2.pid) return false;
  if (r1.won === r2.won) return false;
  const dur = Math.max(Number(r1.durationSec) || 0, Number(r2.durationSec) || 0);
  const rds = Math.max(Number(r1.roundsPlayed) || 0, Number(r2.roundsPlayed) || 0);
  if (dur < 2 || rds < 1) return false;
  if (ladderDb.metaMatches[matchId]) return false;

  const c1 = int(r1.mainChar, 0, COMP_HEROES - 1, -1);
  const c2 = int(r2.mainChar, 0, COMP_HEROES - 1, -1);
  if (c1 < 0 || c2 < 0) return false;

  // Daily anti-boost pair cap (UTC YYYY-MM-DD)
  const dayKey = new Date().toISOString().slice(0, 10);
  const pairId = r1.pid < r2.pid ? `${r1.pid}|${r2.pid}` : `${r2.pid}|${r1.pid}`;
  if (!ladderDb.metaDaily[dayKey]) ladderDb.metaDaily = { [dayKey]: {} };
  const dailyCnt = ladderDb.metaDaily[dayKey][pairId] || 0;
  if (dailyCnt >= META_DAILY_PAIR_CAP) return false;
  ladderDb.metaDaily[dayKey][pairId] = dailyCnt + 1;

  if (!ladderDb.heroMeta[String(c1)]) ladderDb.heroMeta[String(c1)] = { w: 0, l: 0, picks: 0 };
  if (!ladderDb.heroMeta[String(c2)]) ladderDb.heroMeta[String(c2)] = { w: 0, l: 0, picks: 0 };
  ladderDb.heroMeta[String(c1)].picks += 1;
  ladderDb.heroMeta[String(c2)].picks += 1;

  // Exclude mirror matches from win-rate / matchup matrix so win-rate isn't distorted toward 50%
  if (c1 !== c2) {
    if (r1.won) {
      ladderDb.heroMeta[String(c1)].w += 1;
      ladderDb.heroMeta[String(c2)].l += 1;
    } else {
      ladderDb.heroMeta[String(c2)].w += 1;
      ladderDb.heroMeta[String(c1)].l += 1;
    }
    const k12 = `${c1}_${c2}`;
    const k21 = `${c2}_${c1}`;
    if (!ladderDb.matchups[k12]) ladderDb.matchups[k12] = { w: 0, l: 0 };
    if (!ladderDb.matchups[k21]) ladderDb.matchups[k21] = { w: 0, l: 0 };
    if (r1.won) {
      ladderDb.matchups[k12].w += 1;
      ladderDb.matchups[k21].l += 1;
    } else {
      ladderDb.matchups[k12].l += 1;
      ladderDb.matchups[k21].w += 1;
    }
  }
  ladderDb.metaMatches[matchId] = { ts: Math.floor(Date.now() / 1000), c1, c2, w: r1.won ? 1 : 2 };
  saveDbSoon();
  return true;
}

function getMetaStatsPayload() {
  const heroes = [];
  let totalValidMatches = 0;
  for (let i = 0; i < COMP_HEROES; i++) {
    const rec = ladderDb.heroMeta[String(i)] || { w: 0, l: 0, picks: 0 };
    const w = int(rec.w, 0, 999999, 0);
    const l = int(rec.l, 0, 999999, 0);
    const picks = int(rec.picks, 0, 999999, w + l);
    const games = w + l;
    totalValidMatches += games;
    const rawWr = games > 0 ? w / games : 0.5;
    const smoothWr = (w + 5) / (games + 10);
    let tier = "B";
    if (smoothWr >= 0.54) tier = "S";
    else if (smoothWr >= 0.505) tier = "A";
    else if (smoothWr >= 0.465) tier = "B";
    else tier = "C";
    heroes.push({
      charIdx: i,
      wins: w,
      losses: l,
      picks,
      games,
      rawWr: Number((rawWr * 100).toFixed(1)),
      smoothWr: Number((smoothWr * 100).toFixed(1)),
      tier
    });
  }
  const matchups = [];
  for (let a = 0; a < COMP_HEROES; a++) {
    for (let b = 0; b < COMP_HEROES; b++) {
      const m = ladderDb.matchups[`${a}_${b}`];
      const w = m ? int(m.w, 0, 999999, 0) : 0;
      const l = m ? int(m.l, 0, 999999, 0) : 0;
      if (w + l > 0) matchups.push({ c1: a, c2: b, w, l });
    }
  }
  return {
    type: "meta_stats_res",
    seq: nextServerSeq(),
    totalMatches: Math.floor(totalValidMatches / 2),
    updatedAt: Math.floor(Date.now() / 1000),
    heroes,
    matchups
  };
}

// ---------- Transport Helpers ----------
const send = (ws, v) => {
  if (ws.readyState === 1 && ws.bufferedAmount < 262144) {
    try { ws.send(JSON.stringify(v)); } catch {}
  } else if (ws.bufferedAmount >= 262144) {
    try { ws.terminate(); } catch {}
  }
};
const broadcast = (v, except = "") => {
  for (const p of players.values()) if (p.id !== except) send(p.ws, v);
};

const peerPayload = p => ({
  id: p.id,
  pid: p.pid || "",
  nickname: p.displayNickname || p.nickname,
  charIdx: p.charIdx,
  skinIdx: p.skinIdx,
  x: p.x,
  y: p.y || 0,
  vx: p.vx || 0,
  vy: p.vy || 0,
  grounded: p.grounded !== false,
  crouch: p.crouch === true,
  act: p.act || 0,
  moveId: p.moveId || "",
  moveFrame: p.moveFrame || 0,
  moveSeq: p.moveSeq || 0,
  stance: p.stance || "",
  facing: p.facing,
  walking: p.walking,
  cafe: p.cafe,
  status: p.status,
  spectateHost: p.spectateHost,
  opponentName: p.opponentName,
  rating: p.authElo != null ? p.authElo : p.rating,
  rankVerified: p.authElo != null && !!p.pid,
  rankedSets: p.pid && ladderDb.players[p.pid] ? int(ladderDb.players[p.pid].rankedSets, 0, 999999, 0) : 0,
  wins: p.wins,
  losses: p.losses,
  onlineWins: p.onlineWins,
  onlineLosses: p.onlineLosses,
  botWins: p.botWins,
  botLosses: p.botLosses,
  streak: p.streak,
  bestStreak: p.bestStreak,
  charW: p.charW,
  charL: p.charL,
  charLv: p.charLv,
  cc: p.cc,
  deviceIcon: p.deviceIcon,
  buildVer: p.buildVer
});

const rooms = () =>
  [...players.values()]
    .filter(p => p.code && Date.now() - p.lastState < 8000)
    .map(p => ({ id: p.id, roomName: p.roomName, hostName: p.displayNickname || p.nickname, code: p.code, playerCount: 1, maxPlayers: 2 }));

const publishRooms = () => broadcast({ type: "rooms", rooms: rooms() });

// Match/Spectate chat group isolation
function getMatchGroup(sid) {
  const grp = new Set([sid]);
  const s = players.get(sid);
  if (!s) return grp;
  let hostId = null;
  if (s.status === "match" || s.status === "coop_training") {
    hostId = s.spectateHost ? sid : null;
    const oppLow = (s.opponentName || "").trim().toLowerCase();
    const myLow = (s.displayNickname || s.nickname || "").trim().toLowerCase();
    for (const [oid, o] of players.entries()) {
      if (o.status === "match" || o.status === "coop_training") {
        const oNick = (o.displayNickname || o.nickname || "").trim().toLowerCase();
        const oOpp = (o.opponentName || "").trim().toLowerCase();
        if ((oppLow && oNick === oppLow) || (myLow && oOpp === myLow)) {
          grp.add(oid);
          if (o.spectateHost) hostId = oid;
        }
      }
    }
  } else if (s.status === "spectating") {
    hostId = watching.get(sid) || null;
    if (hostId && players.has(hostId)) {
      grp.add(hostId);
      const hOpp = (players.get(hostId).opponentName || "").trim().toLowerCase();
      for (const [oid, o] of players.entries()) {
        if ((o.status === "match" || o.status === "coop_training") && (o.displayNickname || o.nickname || "").trim().toLowerCase() === hOpp) {
          grp.add(oid);
        }
      }
    }
  }
  if (hostId) {
    for (const [viewer, h] of watching.entries()) {
      if (h === hostId && players.has(viewer)) grp.add(viewer);
    }
  }
  return grp;
}

// ---------- [v2.10] Multi-Tournament Coordinator (Concurrent Isolated Rooms) ----------
const AI_BOT_NAMES_V210 = ["루키", "스카우트", "에이스", "에이펙스", "오메가"];
const HERO_NAMES_V210 = ["포도", "킨드레드", "한카리아스", "스몰더", "마스카나", "글레이시아", "인텔리레온", "워윅", "잭스"];
const tournaments = new Map();

const tourneyPayload = () => {
  const now = Date.now();
  for (const [tid, rm] of tournaments.entries()) {
    if (rm.state === "finished" && (now - (rm.finishedAt || now)) > 15 * 60 * 1000) {
      tournaments.delete(tid);
    }
  }
  const list = [];
  for (const rm of tournaments.values()) {
    list.push({
      type: "tourney_state",
      tourneyId: rm.tourneyId,
      title: rm.title,
      state: rm.state,
      format: rm.format,
      roundsToWin: rm.roundsToWin,
      aiTier: rm.aiTier || 3,
      fillAI: rm.fillAI,
      hostId: rm.hostId,
      hostName: rm.hostName || "",
      players: rm.players,
      matches: rm.matches,
      championName: rm.championName || ""
    });
  }
  return { type: "tourney_list", tournaments: list };
};

function findTourneyRoom(tourneyId) {
  const tid = typeof tourneyId === "string" ? tourneyId.trim() : "";
  if (tid && tournaments.has(tid)) return tournaments.get(tid);
  const first = tournaments.values().next();
  return first.done ? null : first.value;
}

function buildTourneyBracket(rm) {
  if (!rm) return;
  const list = [...rm.players];
  const fmt = rm.format;
  const targetN = fmt === "elim8" ? 8 : 4;
  const tier = Math.max(1, Math.min(5, Number(rm.aiTier) || 3));
  if (rm.fillAI && fmt !== "roundrobin") {
    let aiIdx = 1;
    while (list.length < targetN) {
      const ch = (list.length * 2) % COMP_HEROES;
      list.push({
        id: `ai_${rm.tourneyId}_${aiIdx}`,
        pid: "",
        ip: "",
        nickname: `${AI_BOT_NAMES_V210[tier - 1]} · ${HERO_NAMES_V210[ch] || ("AI#" + aiIdx)}`,
        charIdx: ch,
        isAI: true,
        aiTier: tier
      });
      aiIdx++;
    }
  }
  rm.players = list;
  const matches = [];
  if (fmt === "roundrobin") {
    let idx = 0;
    for (let a = 0; a < list.length; a++) {
      for (let b = a + 1; b < list.length; b++) {
        matches.push({ matchIdx: idx, roundName: `풀리그 ${idx + 1}`, p1Idx: a, p2Idx: b, winnerIdx: -1, status: "ready", relayCode: "" });
        idx++;
      }
    }
  } else {
    const rName = list.length >= 8 ? "8강" : "4강";
    for (let k = 0; k < list.length; k += 2) {
      const p2 = k + 1 < list.length ? k + 1 : -1;
      matches.push({
        matchIdx: matches.length,
        roundName: `${rName} ${Math.floor(k / 2) + 1}`,
        p1Idx: k,
        p2Idx: p2,
        winnerIdx: p2 === -1 ? k : -1,
        status: p2 === -1 ? "done" : "ready",
        relayCode: ""
      });
    }
  }
  rm.matches = matches;
  rm.state = matches.length > 0 ? "running" : "idle";
  rm.championName = "";
}

function awardChampion(rm, champ) {
  if (!rm || !champ) return;
  rm.championName = champ.nickname;
  rm.state = "finished";
  rm.finishedAt = Date.now();
  if (champ.pid && !champ.isAI && ladderDb.players[champ.pid]) {
    ladderDb.players[champ.pid].tourneyWins = (ladderDb.players[champ.pid].tourneyWins || 0) + 1;
    saveDbSoon();
  }
}

function advanceTourneyIfNeeded(rm) {
  if (!rm || rm.state !== "running") return;
  const matches = rm.matches;
  const plist = rm.players;
  if (!matches.length || !matches.every(m => m.status === "done")) return;

  if (rm.format === "roundrobin") {
    const wins = new Array(plist.length).fill(0);
    for (const m of matches) if (m.winnerIdx >= 0 && m.winnerIdx < wins.length) wins[m.winnerIdx]++;
    let best = 0;
    for (let i = 1; i < wins.length; i++) if (wins[i] > wins[best]) best = i;
    awardChampion(rm, plist[best]);
    return;
  }

  const lastPrefix = String(matches[matches.length - 1].roundName || "").split(" ")[0];
  const winners = matches.filter(m => String(m.roundName || "").startsWith(lastPrefix) && m.winnerIdx >= 0 && m.winnerIdx < plist.length).map(m => m.winnerIdx);
  if (winners.length <= 1) {
    if (winners.length === 1) awardChampion(rm, plist[winners[0]]);
    return;
  }
  const nextR = winners.length === 2 ? "결승" : (winners.length <= 4 ? "4강" : "8강");
  for (let k = 0; k < winners.length; k += 2) {
    const p1i = winners[k];
    const p2i = k + 1 < winners.length ? winners[k + 1] : -1;
    const lbl = nextR === "결승" ? "결승" : `${nextR} ${Math.floor(k / 2) + 1}`;
    matches.push({
      matchIdx: matches.length, roundName: lbl, p1Idx: p1i, p2Idx: p2i,
      winnerIdx: p2i === -1 ? p1i : -1, status: p2i === -1 ? "done" : "ready", relayCode: ""
    });
  }
}

// ---------- [v2.10] Pure-HTTP Verified OTA AI Policy & Clean Telemetry Routes (Zero Dependencies!) ----------
const AI_OTA_DIR = path.resolve(process.env.AI_OTA_DIR || path.join(path.dirname(DB_FILE), "ai_ota"));
const AI_MANIFEST_PATH = path.join(AI_OTA_DIR, "ai_policy_manifest.json");
const AI_POLICY_PATH = path.join(AI_OTA_DIR, "meadow_neural_policy.bytes");
const AI_TELEMETRY_PATH = path.join(AI_OTA_DIR, "ai_telemetry.jsonl");
const ADMIN_AI_TOKEN = String(process.env.ADMIN_AI_TOKEN || "").trim();
const MANP_MAGIC_U32 = 0x4D414E50;
const VALID_AI_HEROES = new Set([
  "포도", "킨드레드", "한카리아스", "스몰더", "마스카나", "글레이시아", "인텔리레온", "워윅", "잭스",
  "podo", "kindred", "garchomp", "smolder", "meowscarada", "glaceon", "inteleon", "warwick", "jax"
]);
const aiTelemetryRateMap = new Map();

try { fs.mkdirSync(AI_OTA_DIR, { recursive: true }); } catch {}

function sendJsonHttp(res, statusCode, obj) {
  res.writeHead(statusCode, { "Content-Type": "application/json; charset=utf-8", "Access-Control-Allow-Origin": "*" });
  res.end(JSON.stringify(obj));
}

function readJsonBodyHttp(req, maxBytes, cb) {
  let size = 0;
  const chunks = [];
  let aborted = false;
  req.on("data", chunk => {
    if (aborted) return;
    size += chunk.length;
    if (size > maxBytes) { aborted = true; cb(new Error("payload_too_large"), null); return; }
    chunks.push(chunk);
  });
  req.on("end", () => {
    if (aborted) return;
    try { cb(null, JSON.parse(Buffer.concat(chunks).toString("utf8") || "{}")); }
    catch (e) { cb(e, null); }
  });
  req.on("error", err => { if (!aborted) { aborted = true; cb(err, null); } });
}

function handleAiOtaHttp(req, res, urlPath) {
  if (req.method === "GET" && urlPath === "/api/ai/manifest") {
    if (!fs.existsSync(AI_MANIFEST_PATH) || !fs.existsSync(AI_POLICY_PATH)) {
      sendJsonHttp(res, 200, { policyVersion: 0, generation: 0, rulesHash: "", sha256: "", downloadUrl: "", notes: "none" });
      return true;
    }
    try {
      const mf = JSON.parse(fs.readFileSync(AI_MANIFEST_PATH, "utf8"));
      sendJsonHttp(res, 200, mf);
    } catch {
      sendJsonHttp(res, 500, { error: "manifest_corrupt" });
    }
    return true;
  }
  if (req.method === "GET" && urlPath === "/api/ai/policy.bytes") {
    if (!fs.existsSync(AI_POLICY_PATH)) { res.writeHead(404); res.end(); return true; }
    try {
      const buf = fs.readFileSync(AI_POLICY_PATH);
      res.writeHead(200, {
        "Content-Type": "application/octet-stream",
        "Content-Length": buf.length,
        "Cache-Control": "public, max-age=300",
        "Access-Control-Allow-Origin": "*"
      });
      res.end(buf);
    } catch { res.writeHead(500); res.end(); }
    return true;
  }
  if (req.method === "POST" && urlPath === "/api/ai/telemetry") {
    const ip = String(req.headers["x-forwarded-for"] || req.socket.remoteAddress || "unknown").split(",")[0].trim();
    const now = Date.now();
    if (now - (aiTelemetryRateMap.get(ip) || 0) < 30000) {
      sendJsonHttp(res, 429, { ok: false, reason: "rate_limited" });
      return true;
    }
    if (aiTelemetryRateMap.size > 4096) aiTelemetryRateMap.clear();
    aiTelemetryRateMap.set(ip, now);

    readJsonBodyHttp(req, 16 * 1024, (err, b) => {
      if (err || !b || typeof b !== "object") { sendJsonHttp(res, 400, { ok: false, reason: "invalid_body" }); return; }
      const buildVer = Number(b.buildVersion) | 0;
      const aiTier = Number(b.aiTier) | 0;
      const dur = Number(b.durationSec);
      const decisions = Number(b.decisions) | 0;
      const rulesHash = String(b.rulesHash || "").slice(0, 64);
      const aiHero = String(b.aiHero || "").trim();
      const playerHero = String(b.playerHero || "").trim();
      if (buildVer < 210 || aiTier < 3 || aiTier > 5 || !Number.isFinite(dur) || dur < 15 || dur > 600 || decisions < 12 || !rulesHash || !VALID_AI_HEROES.has(aiHero) || !VALID_AI_HEROES.has(playerHero)) {
        sendJsonHttp(res, 400, { ok: false, reason: "sanity_filter_rejected" });
        return;
      }
      const c01 = v => Math.max(0, Math.min(1, Number.isFinite(Number(v)) ? Number(v) : 0));
      const row = {
        ts: new Date(now).toISOString(),
        buildVersion: buildVer, rulesHash, aiTier, aiHero, playerHero,
        playerWon: !!b.playerWon, draw: !!b.draw,
        durationSec: Math.round(dur * 10) / 10,
        p1Wins: Math.max(0, Math.min(10, Number(b.p1Wins) | 0)),
        p2Wins: Math.max(0, Math.min(10, Number(b.p2Wins) | 0)),
        lowRate: Number(c01(b.lowRate).toFixed(3)),
        throwRate: Number(c01(b.throwRate).toFixed(3)),
        jumpRate: Number(c01(b.jumpRate).toFixed(3)),
        projRate: Number(c01(b.projRate).toFixed(3)),
        decisions: Math.min(50000, decisions),
        policySha: String(b.policySha || "").slice(0, 64)
      };
      try {
        fs.mkdirSync(AI_OTA_DIR, { recursive: true });
        fs.appendFileSync(AI_TELEMETRY_PATH, JSON.stringify(row) + "\n", "utf8");
        sendJsonHttp(res, 200, { ok: true });
      } catch { sendJsonHttp(res, 500, { ok: false, reason: "io_error" }); }
    });
    return true;
  }
  if (req.method === "POST" && urlPath === "/api/ai/publish") {
    if (!ADMIN_AI_TOKEN || req.headers["x-admin-token"] !== ADMIN_AI_TOKEN) {
      sendJsonHttp(res, 403, { ok: false, reason: "unauthorized" });
      return true;
    }
    readJsonBodyHttp(req, 4 * 1024 * 1024, (err, b) => {
      if (err || !b || typeof b !== "object") { sendJsonHttp(res, 400, { ok: false, reason: "invalid_body" }); return; }
      const buf = Buffer.from(String(b.policyBase64 || ""), "base64");
      if (buf.length < 64 || buf.length > 2 * 1024 * 1024) { sendJsonHttp(res, 400, { ok: false, reason: "invalid_size" }); return; }
      const magic = buf.readUInt32LE(0), ver = buf.readInt32LE(4), inD = buf.readInt32LE(8), hidD = buf.readInt32LE(12), actD = buf.readInt32LE(16);
      const validManp = (ver === 1 && inD === 66) || (ver === 2 && inD === 84);
      if (magic !== MANP_MAGIC_U32 || !validManp || hidD !== 256 || actD !== 39) {
        sendJsonHttp(res, 400, { ok: false, reason: "invalid_manp_header" }); return;
      }
      const hLen = buf.readInt32LE(20);
      const rulesHash = hLen > 0 ? buf.slice(24, 24 + hLen).toString("utf8") : "";
      const sha256 = crypto.createHash("sha256").update(buf).digest("hex");
      let nextVer = 1;
      if (fs.existsSync(AI_MANIFEST_PATH)) {
        try { nextVer = (JSON.parse(fs.readFileSync(AI_MANIFEST_PATH, "utf8")).policyVersion || 0) + 1; } catch {}
      }
      try {
        fs.mkdirSync(AI_OTA_DIR, { recursive: true });
        const tmpBin = AI_POLICY_PATH + ".tmp";
        fs.writeFileSync(tmpBin, buf);
        fs.renameSync(tmpBin, AI_POLICY_PATH);
        const manifest = {
          policyVersion: Number(b.policyVersion) > nextVer ? (Number(b.policyVersion) | 0) : nextVer,
          generation: Number(b.generation) | 0,
          rulesHash, sha256,
          downloadUrl: "/api/ai/policy.bytes",
          notes: String(b.notes || "").slice(0, 180),
          publishedAtUtc: new Date().toISOString()
        };
        const tmpMf = AI_MANIFEST_PATH + ".tmp";
        fs.writeFileSync(tmpMf, JSON.stringify(manifest, null, 2), "utf8");
        fs.renameSync(tmpMf, AI_MANIFEST_PATH);
        sendJsonHttp(res, 200, { ok: true, manifest });
      } catch (e) { sendJsonHttp(res, 500, { ok: false, reason: e.message }); }
    });
    return true;
  }
  return false;
}

// ---------- [v2.10] Direct Bug Report Endpoint (POST /api/bug-report -> podo9909@gmail.com via Resend + Discord Webhook) ----------
const BUG_REPORT_FILE = path.join(AI_OTA_DIR, "bug_reports.jsonl");
const BUG_REPORT_TO_EMAIL = String(process.env.BUG_REPORT_TO_EMAIL || "podo9909@gmail.com").trim();
const RESEND_API_KEY = String(process.env.RESEND_API_KEY || "").trim();
const RESEND_FROM_EMAIL = String(process.env.RESEND_FROM_EMAIL || "MeadowArena BugBot <onboarding@resend.dev>").trim();
const BUG_DISCORD_WEBHOOK = String(process.env.BUG_DISCORD_WEBHOOK || "").trim();
const bugRateMap = new Map();

function handleBugReportStatusHttp(req, res) {
  sendJsonHttp(res, 200, {
    ok: true,
    emailConfigured: Boolean(RESEND_API_KEY),
    discordConfigured: Boolean(BUG_DISCORD_WEBHOOK),
    toEmail: BUG_REPORT_TO_EMAIL ? (BUG_REPORT_TO_EMAIL.split("@")[0].slice(0, 2) + "***@" + (BUG_REPORT_TO_EMAIL.split("@")[1] || "")) : ""
  });
  return true;
}

function handleBugReportHttp(req, res) {
  if (req.method === "OPTIONS") {
    res.writeHead(204, { "Access-Control-Allow-Origin": "*", "Access-Control-Allow-Methods": "POST, OPTIONS", "Access-Control-Allow-Headers": "Content-Type" });
    res.end();
    return true;
  }
  if (req.method !== "POST") { sendJsonHttp(res, 405, { ok: false, reason: "method_not_allowed" }); return true; }

  const ip = String(req.headers["x-forwarded-for"] || req.socket.remoteAddress || "unknown").split(",")[0].trim();
  const now = Date.now();
  if (now - (bugRateMap.get(ip) || 0) < 5 * 60 * 1000) {
    sendJsonHttp(res, 429, { ok: false, reason: "rate_limited_5m" });
    return true;
  }
  if (bugRateMap.size > 4096) bugRateMap.clear();
  bugRateMap.set(ip, now);

  readJsonBodyHttp(req, 32 * 1024, async (err, b) => {
    if (err || !b || typeof b !== "object") { sendJsonHttp(res, 400, { ok: false, reason: "invalid_body" }); return; }
    const desc = safeText(String(b.description || ""), 600);
    if (desc.length < 4) { sendJsonHttp(res, 400, { ok: false, reason: "description_too_short" }); return; }

    const row = {
      ts: new Date(now).toISOString(),
      category: safeText(String(b.category || "Other"), 32),
      description: desc,
      buildVersion: Number(b.buildVersion) | 0,
      displayVersion: safeText(String(b.displayVersion || ""), 16),
      rulesHash: safeText(String(b.rulesHash || ""), 64),
      os: safeText(String(b.os || ""), 96),
      resolution: safeText(String(b.resolution || ""), 64),
      mode: safeText(String(b.mode || ""), 48),
      heroes: safeText(String(b.heroes || ""), 64),
      playerId: safePid(b.playerId || ""),
      nickname: safeText(String(b.nickname || "Player"), 24),
      recentLogs: String(b.recentLogs || "").slice(0, 2000)
    };

    try {
      fs.mkdirSync(AI_OTA_DIR, { recursive: true });
      fs.appendFileSync(BUG_REPORT_FILE, JSON.stringify(row) + "\n", "utf8");
    } catch (e) { console.warn("[BugReport] Local log write error:", e.message); }

    const summaryText = [
      `[MeadowArena ${row.displayVersion || ("v" + row.buildVersion)}] Bug Report — ${row.category}`,
      `Player: ${row.nickname} (${row.playerId || "guest"})`,
      `Mode/Heroes: ${row.mode} | ${row.heroes}`,
      `OS/Screen: ${row.os} | ${row.resolution}`,
      `RulesHash: ${row.rulesHash}`,
      ``,
      `--- Description ---`,
      row.description,
      ``,
      `--- Recent Error Logs ---`,
      row.recentLogs || "(none)"
    ].join("\n");

    let emailSent = false;
    let emailError = "";
    if (RESEND_API_KEY && typeof fetch === "function") {
      try {
        const er = await fetch("https://api.resend.com/emails", {
          method: "POST",
          headers: { "Authorization": `Bearer ${RESEND_API_KEY}`, "Content-Type": "application/json" },
          body: JSON.stringify({
            from: RESEND_FROM_EMAIL,
            to: [BUG_REPORT_TO_EMAIL],
            subject: `[MeadowArena Bug][${row.category}] ${row.nickname} (${row.displayVersion})`,
            text: summaryText
          })
        });
        emailSent = er.ok;
        if (!er.ok) {
          emailError = `resend_http_${er.status}`;
          console.warn(`[BugReport] Resend HTTP ${er.status}`);
        }
      } catch (e) {
        emailError = e.message || "resend_error";
        console.warn("[BugReport] Resend error:", e.message);
      }
    } else if (!RESEND_API_KEY) {
      emailError = "RESEND_API_KEY_unset";
    }

    let discordSent = false;
    let discordError = "";
    if (BUG_DISCORD_WEBHOOK && typeof fetch === "function") {
      try {
        const dr = await fetch(BUG_DISCORD_WEBHOOK, {
          method: "POST",
          headers: { "Content-Type": "application/json" },
          body: JSON.stringify({ content: "```\n" + summaryText.slice(0, 1900) + "\n```" })
        });
        discordSent = dr.ok;
        if (!dr.ok) {
          discordError = `discord_http_${dr.status}`;
          console.warn(`[BugReport] Discord HTTP ${dr.status}`);
        }
      } catch (e) {
        discordError = e.message || "discord_error";
        console.warn("[BugReport] Discord webhook error:", e.message);
      }
    } else if (!BUG_DISCORD_WEBHOOK) {
      discordError = "BUG_DISCORD_WEBHOOK_unset";
    }

    const hint = (!emailSent && !discordSent)
      ? (!RESEND_API_KEY && !BUG_DISCORD_WEBHOOK
          ? "Set RESEND_API_KEY or BUG_DISCORD_WEBHOOK on Render"
          : [emailError, discordError].filter(Boolean).join(" / "))
      : "";

    sendJsonHttp(res, 200, { ok: true, saved: true, emailSent, discordSent, emailError, discordError, hint });
  });
  return true;
}

// ---------- Watch Helpers ----------
const watchCount = id => [...watching.values()].filter(h => h === id).length;
const notifyWatch = id => { const p = players.get(id); if (p) send(p.ws, { type: "spectate_count", count: watchCount(id) }); };
const leaveWatch = id => { const h = watching.get(id); watching.delete(id); if (h) notifyWatch(h); };
const endWatch = id => {
  for (const [v, h] of watching) {
    if (h === id) {
      watching.delete(v);
      if (players.has(v)) send(players.get(v).ws, { type: "spectate_end" });
    }
  }
  notifyWatch(id);
};

function getLobbyRecordsPayload() {
  const parkour = [];
  const ball = [];
  let totalParkourClearers = 0;
  for (const [pid, rec] of Object.entries(ladderDb.players || {})) {
    if (!rec) continue;
    const nick = String(rec.nickname || "Player").slice(0, 16);
    const pMs = int(rec.parkourBestMs, 0, 36000000, 0);
    const pClears = int(rec.parkourClears, 0, 999999, 0);
    if (pClears > 0) totalParkourClearers++;
    if (pClears > 0 || pMs > 0) {
      parkour.push({ playerId: pid, nickname: nick, bestMs: pMs, clears: pClears, updatedAt: int(rec.parkourBestAt, 0, 9999999999, 0) });
    }
    const bBest = int(rec.ballBestRally, 0, 5000, 0);
    if (bBest > 0) {
      ball.push({ playerId: pid, nickname: nick, bestRally: bBest, updatedAt: int(rec.ballBestAt, 0, 9999999999, 0) });
    }
  }
  parkour.sort((a, b) => {
    const am = a.bestMs > 0 ? a.bestMs : 999999999;
    const bm = b.bestMs > 0 ? b.bestMs : 999999999;
    if (am !== bm) return am - bm;
    return b.clears - a.clears;
  });
  ball.sort((a, b) => b.bestRally - a.bestRally);
  return {
    type: "lobby_records",
    seq: nextServerSeq(),
    totalParkourClearers,
    parkour: parkour.slice(0, 30),
    ball: ball.slice(0, 30)
  };
}

// ---------- HTTP + WebSocket Server ----------
const server = http.createServer((req, res) => {
  const urlPath = (req.url || "").split("?")[0];
  if (urlPath === "/api/bug-report/status" && handleBugReportStatusHttp(req, res)) return;
  if (urlPath === "/api/bug-report" && handleBugReportHttp(req, res)) return;
  if (urlPath.startsWith("/api/ai/") && handleAiOtaHttp(req, res, urlPath)) return;
  if (urlPath === "/version") {
    res.writeHead(200, { "Content-Type": "application/json; charset=utf-8", "Access-Control-Allow-Origin": "*" });
    res.end(JSON.stringify({
      status: "ok",
      latestBuildVer: LATEST_BUILD_VER,
      latestVersion: formatBuildVer(LATEST_BUILD_VER),
      minBuildVer: MIN_BUILD_VER,
      minVersion: formatBuildVer(MIN_BUILD_VER)
    }));
  } else if (urlPath === "/" || urlPath === "/health" || urlPath === "/ping") {
    res.writeHead(200, { "Content-Type": "application/json; charset=utf-8", "Access-Control-Allow-Origin": "*" });
    res.end(JSON.stringify({
      status: "ok",
      protocol: "MA224",
      version: formatBuildVer(LATEST_BUILD_VER).replace(/^v/, ""),
      latestBuildVer: LATEST_BUILD_VER,
      latestVersion: formatBuildVer(LATEST_BUILD_VER),
      minBuildVer: MIN_BUILD_VER,
      minVersion: formatBuildVer(MIN_BUILD_VER),
      onlinePlayers: players.size,
      maxUsers: MAX_USERS,
      totalRegistered: Object.keys(ladderDb.players).length,
      totalMatches: Object.keys(ladderDb.matches).length,
      publicRooms: rooms().length,
      activeTournaments: tournaments.size
    }));
  } else {
    res.writeHead(404);
    res.end("Not found");
  }
});

const wss = new WebSocketServer({ server, maxPayload: 8192, perMessageDeflate: false });

wss.on("connection", (ws, req) => {
  const ip = resolveClientIp(req);
  const limit = MAX_PER_IP_DEFAULT;
  if ((ips.get(ip) || 0) >= limit) {
    send(ws, { type: "error", code: "DUPLICATE_SESSION", reason: "같은 IP에서 이미 접속 중입니다. (중복 접속 차단)" });
    ws.close(1008, "duplicate_ip");
    return;
  }
  if (players.size >= MAX_USERS) {
    send(ws, {
      type: "error",
      code: "LOBBY_FULL",
      onlineCount: players.size,
      maxUsers: MAX_USERS,
      reason: `온라인 로비가 가득 찼습니다 (${players.size}/${MAX_USERS}). 싱글 모드를 이용하시면 빈자리가 날 때 자동 재접속됩니다.`
    });
    ws.close(1013, "lobby_full");
    return;
  }

  const rawHdrCc = String(req.headers["cf-ipcountry"] || req.headers["x-country-code"] || req.headers["x-appengine-country"] || "").trim().toUpperCase();
  const initialCc = /^[A-Z]{2}$/.test(rawHdrCc) && rawHdrCc !== "XX" && rawHdrCc !== "ZZ" ? rawHdrCc : "GL";
  const id = crypto.randomUUID();
  const p = {
    id, ws, ip, pid: "", authElo: null,
    nickname: "Player", displayNickname: "Player",
    charIdx: 0, skinIdx: 0, x: 0, y: 0, vx: 0, vy: 0, grounded: true, crouch: false, act: 0, moveId: "", moveFrame: 0, moveSeq: 0, stance: "", facing: 1, walking: false, cafe: false,
    status: "menu", spectateHost: false, opponentName: "",
    rating: ELO_START, wins: 0, losses: 0, onlineWins: 0, onlineLosses: 0,
    botWins: 0, botLosses: 0, streak: 0, bestStreak: 0,
    charW: DEF_CSV_0, charL: DEF_CSV_0, charLv: DEF_CSV_1,
    cc: initialCc, deviceIcon: 0, buildVer: 0,
    code: "", roomName: "", lastState: Date.now(), lastChat: 0, lastInvite: 0, lastEmote: 0,
    registered: false, connectedAt: Date.now(),
    alive: true, missedPongs: 0, lastMessage: 0, burst: 0, rateStart: Date.now()
  };

  ips.set(ip, (ips.get(ip) || 0) + 1);
  players.set(id, p);

  const regCount = () => [...players.values()].filter(x => x.registered).length;
  send(ws, {
    type: "welcome",
    id,
    cc: initialCc,
    peers: [...players.values()].filter(x => x.id !== id && x.registered).map(peerPayload),
    rooms: rooms(),
    chatHistory: ladderDb.chatHistory.slice(-MAX_CHAT_HISTORY),
    protocol: 2,
    onlineCount: regCount(),
    latestBuildVer: LATEST_BUILD_VER,
    minBuildVer: MIN_BUILD_VER
  });
  send(ws, tourneyPayload());
  send(ws, getLeaderboardPayload());
  send(ws, getMetaStatsPayload());
  send(ws, getLobbyRecordsPayload());
  // [v2.11 FIX] 미등록(register_profile 이전) 소켓은 절대 peer_state/presence로 브로드캐스트하지 않음 ([GL] Player 유령 원천 차단!)

  ws.on("pong", () => { p.alive = true; p.missedPongs = 0; });
  ws.on("message", (raw, binary) => {
    if (binary) return;
    p.alive = true;
    p.missedPongs = 0;
    const now = Date.now();
    if (now - p.rateStart >= 1000) { p.rateStart = now; p.burst = 0; }
    // 관전 호스트/재접속 시 정상 버스트 허용 (80 초과 시 조용히 스킵, 250 초과 명백한 봇 도배만 차단)
    if (++p.burst > 80) { if (p.burst > 250) ws.close(1008, "rate"); return; }

    let m;
    try { m = JSON.parse(raw.toString("utf8")); } catch { return; }
    if (!m || typeof m !== "object") return;

    switch (m.type) {
      case "ping":
        send(ws, { type: "pong", t: Number.isFinite(m.t) ? m.t : now });
        break;

      case "rooms":
        send(ws, { type: "rooms", rooms: rooms() });
        break;

      case "register_profile": {
        const regBuildVer = int(m.buildVer, 0, 99999, 0);
        if (regBuildVer > 0) p.buildVer = regBuildVer;
        if (MIN_BUILD_VER > 0 && p.buildVer < MIN_BUILD_VER) {
          send(ws, {
            type: "version_kick",
            code: "VERSION_MISMATCH",
            minBuildVer: MIN_BUILD_VER,
            latestBuildVer: LATEST_BUILD_VER,
            localBuildVer: p.buildVer,
            reason: `Outdated client (${formatBuildVer(p.buildVer)}). Please update to ${formatBuildVer(LATEST_BUILD_VER)}.`
          });
          try { ws.close(4002, "outdated_client"); } catch {}
          return;
        }
        const rawPid = safePid(m.playerId);
        if (!rawPid) break;
        const pid = findDbPlayerKey(rawPid) || rawPid;
        for (const other of [...players.values()]) {
          if (other.id !== id && other.pid && other.pid.toLowerCase() === pid.toLowerCase()) {
            try { send(other.ws, { type: "error", code: "SESSION_REPLACED", reason: "새 연결이 감지되어 이전 세션을 종료합니다." }); } catch {}
            removePlayerSession(other.id);
            try { other.ws.close(4001, "session_replaced"); } catch {}
          }
        }
        const existingBefore = ladderDb.players[pid];
        const prevNick = existingBefore ? existingBefore.nickname : p.nickname;
        p.pid = pid;
        p.registered = true;
        // [v2.10 영구 닉네임 잠금] 이미 닉네임이 확정된 유저는 클라이언트 변조로 이름을 바꾸지 못하도록 기존 닉네임 보존!
        const incomingNick = (existingBefore && existingBefore.nicknameLocked) ? existingBefore.nickname : (m.nickname || p.nickname);
        const rec = getOrCreateDbPlayer(pid, incomingNick, m.mainChar, m.charW, m.charL, m.charLv);
        if (m.nicknameLocked === true && !rec.nicknameLocked) { rec.nicknameLocked = true; if (!rec.lastNicknameChangeAt) rec.lastNicknameChangeAt = Math.floor(Date.now() / 1000); saveDbSoon(); }
        p.authElo = rec.elo;
        p.rating = rec.elo;
        p.nickname = rec.nickname;
        p.displayNickname = disambiguateNick(pid, rec.nickname);
        p.charW = rec.charW;
        p.charL = rec.charL;
        p.charLv = rec.charLv;
        const tourneyChanged = syncTourneyPlayerNickname(id, pid, p.displayNickname);
        send(ws, {
          type: "profile_sync",
          seq: nextServerSeq(),
          tierName: getAuthoritativeTierName(rec.elo),
          playerId: rec.playerId,
          elo: rec.elo,
          rankedSets: rec.rankedSets,
          wins: rec.wins || 0,
          losses: rec.losses || 0,
          peakElo: rec.peakElo,
          lastDelta: rec.lastDelta,
          recent: rec.recent || [],
          tourneyWins: rec.tourneyWins || 0,
          nicknameLocked: !!rec.nicknameLocked,
          lastNicknameChangeAt: Number(rec.lastNicknameChangeAt || 0)
        });
        broadcast({ type: "presence_count", onlineCount: regCount() });
        broadcast({ type: "peer_state", ...peerPayload(p) }, id);
        broadcast(getLeaderboardPayload());
        if (prevNick !== rec.nickname && p.code) publishRooms();
        if (tourneyChanged) broadcast(tourneyPayload());
        else send(ws, tourneyPayload());
        break;
      }

      case "update_nickname": {
        const rawPid = p.pid || safePid(m.playerId);
        if (!rawPid) {
          send(ws, { type: "nickname_result", ok: false, reason: "계정 식별자가 아직 준비되지 않았습니다." });
          break;
        }
        const pid = findDbPlayerKey(rawPid) || rawPid;
        const nowSecNick = Math.floor(Date.now() / 1000);
        const existingRec = ladderDb.players[pid];
        if (existingRec && existingRec.nicknameLocked && existingRec.lastNicknameChangeAt > 0) {
          const elapsedNick = nowSecNick - existingRec.lastNicknameChangeAt;
          if (elapsedNick < NICK_CHANGE_COOLDOWN_SEC) {
            const rem = NICK_CHANGE_COOLDOWN_SEC - Math.max(0, elapsedNick);
            const rDays = Math.floor(rem / 86400);
            const rHours = Math.floor((rem % 86400) / 3600);
            send(ws, { type: "nickname_result", ok: false, nickname: existingRec.nickname, reason: `닉네임은 주 1회(7일마다) 변경할 수 있습니다. (${rDays}일 ${rHours}시간 남음)` });
            break;
          }
        }
        const check = validateNicknameStrict(pid, m.nickname);
        if (!check.ok) {
          send(ws, { type: "nickname_result", ok: false, reason: check.reason, nickname: p.nickname });
          break;
        }
        p.pid = pid;
        const rec = getOrCreateDbPlayer(pid, check.nickname);
        rec.nicknameLocked = true;
        rec.lastNicknameChangeAt = nowSecNick;
        saveDbSoon();
        p.authElo = rec.elo;
        p.rating = rec.elo;
        p.nickname = rec.nickname;
        p.displayNickname = disambiguateNick(pid, rec.nickname);
        send(ws, { type: "nickname_result", ok: true, nickname: rec.nickname, displayNickname: p.displayNickname, reason: "닉네임이 변경되었습니다." });
        const tourneyChanged = syncTourneyPlayerNickname(id, pid, p.displayNickname);
        broadcast({ type: "presence_count", onlineCount: regCount() });
        broadcast({ type: "peer_state", ...peerPayload(p) }, id);
        broadcast(getLeaderboardPayload());
        if (p.code) publishRooms();
        if (tourneyChanged) broadcast(tourneyPayload());
        break;
      }

      case "leaderboard_req":
        send(ws, getLeaderboardPayload());
        break;

      case "meta_stats_req":
        send(ws, getMetaStatsPayload());
        break;

      case "online_result": {
        if (!p.registered || !p.pid) break;
        if (m.isAiMatch === true || m.mode === "ai" || m.mode === "rl" || m.mode === "training") break;
        for (const [mk, mv] of pendingMeta) if (now - mv.ts > 600000) pendingMeta.delete(mk);
        const rawPid = p.pid;
        const pid = findDbPlayerKey(rawPid) || rawPid;
        const matchId = safeMatchId(m.matchId);
        const rawOpp = safePid(m.opponentId);
        const oppId = findDbPlayerKey(rawOpp) || rawOpp;
        if (!pid || !matchId || !oppId || pid.toLowerCase() === oppId.toLowerCase()) break;
        const rep = {
          pid, oppId, sid: id, won: m.won === true,
          mainChar: int(m.mainChar, 0, COMP_HEROES - 1, -1),
          oppChar: int(m.oppChar, 0, COMP_HEROES - 1, -1),
          durationSec: Number.isFinite(m.durationSec) ? m.durationSec : 5,
          roundsPlayed: int(m.roundsPlayed, 1, 20, 1),
          forfeited: m.forfeited === true
        };
        let keyToUse = matchId;
        let entry = pendingMeta.get(matchId);
        if (!entry) {
          for (const [mk, mv] of pendingMeta) {
            if (now - mv.ts > 30000) continue;
            const first = [...mv.reports.values()][0];
            if (first && first.pid.toLowerCase() === oppId.toLowerCase() && first.oppId.toLowerCase() === pid.toLowerCase()) {
              keyToUse = mk; entry = mv; break;
            }
          }
        }
        if (!entry) {
          entry = { ts: now, reports: new Map([[pid.toLowerCase(), rep]]) };
          pendingMeta.set(keyToUse, entry);
        } else {
          entry.reports.set(pid.toLowerCase(), rep);
          if (entry.reports.size >= 2) {
            const arr = [...entry.reports.values()];
            pendingMeta.delete(keyToUse);
            if (recordVerifiedMetaMatch(keyToUse, arr[0], arr[1])) {
              broadcast(getMetaStatsPayload());
              broadcast(getLeaderboardPayload());
            }
          }
        }
        break;
      }

      case "match_report": {
        if (!p.registered || !p.pid) break;
        if (m.isAiMatch === true || m.mode === "ai" || m.mode === "rl" || m.mode === "training") break;
        for (const [mk, mv] of pendingMatches) if (now - mv.ts > 600000) pendingMatches.delete(mk);
        const rawPid = p.pid;
        const pid = findDbPlayerKey(rawPid) || rawPid;
        const matchId = safeMatchId(m.matchId);
        const rawOpp = safePid(m.opponentId);
        const oppId = findDbPlayerKey(rawOpp) || rawOpp;
        if (!pid || !matchId || !oppId || pid.toLowerCase() === oppId.toLowerCase()) break;
        const rep = {
          pid, oppId, sid: id, nickname: p.displayNickname || p.nickname,
          won: m.won === true, mainChar: int(m.mainChar, 0, ROSTER_SLOTS - 1, 0),
          oppChar: int(m.oppChar, 0, ROSTER_SLOTS - 1, -1),
          rulesHash: safeText(m.rulesHash, 40)
        };
        let keyToUse = matchId;
        let entry = pendingMatches.get(matchId);
        if (!entry) {
          for (const [mk, mv] of pendingMatches) {
            if (now - mv.ts > 30000) continue;
            const first = [...mv.reports.values()][0];
            if (first && first.pid.toLowerCase() === oppId.toLowerCase() && first.oppId.toLowerCase() === pid.toLowerCase()) {
              keyToUse = mk; entry = mv; break;
            }
          }
        }
        if (!entry) {
          entry = { ts: now, reports: new Map([[pid.toLowerCase(), rep]]) };
          pendingMatches.set(keyToUse, entry);
        } else {
          entry.reports.set(pid.toLowerCase(), rep);
          if (entry.reports.size >= 2) {
            const arr = [...entry.reports.values()];
            pendingMatches.delete(keyToUse);
            applySettledMatchAndBroadcast(keyToUse, arr[0], arr[1], rep.rulesHash);
          }
        }
        break;
      }

      case "state": {
        if (!p.registered) return;
        const safeToken = v => String(v || "").replace(/[^A-Za-z0-9_]/g, "").slice(0, 24);
        const nextAct = int(m.act, 0, 20, 0);
        const nextMoveId = safeToken(m.moveId);
        const nextMoveSeq = int(m.moveSeq, 0, 1000000000, 0);
        const nextStance = safeToken(m.stance);
        const nextGrounded = m.grounded !== false;
        const nextCrouch = m.crouch === true;
        const actionEdge = (nextAct !== p.act || nextMoveId !== p.moveId || nextMoveSeq !== p.moveSeq || nextStance !== p.stance || nextGrounded !== p.grounded || nextCrouch !== p.crouch);
        if (now - p.lastMessage < (actionEdge ? 22 : 40)) return;
        p.lastMessage = now;
        p.lastState = now;
        const old = p.code + "|" + p.roomName + "|" + p.displayNickname;

        const lockedDbRec = p.pid ? ladderDb.players[p.pid] : null;
        p.nickname = (lockedDbRec && lockedDbRec.nicknameLocked) ? lockedDbRec.nickname : safeNick(m.nickname, 16);
        p.displayNickname = p.pid ? disambiguateNick(p.pid, p.nickname) : p.nickname;
        p.cafe = m.cafe === true;
        p.charIdx = int(m.charIdx, 0, COMP_HEROES - 1, 0);
        p.skinIdx = int(m.skinIdx, 0, 7, 0);
        p.x = Number.isFinite(m.x) ? Math.max(-152.0, Math.min(152.0, m.x)) : 0;
        p.y = Number.isFinite(m.y) ? Math.max(-2.0, Math.min(900.0, m.y)) : 0;
        p.vx = Number.isFinite(m.vx) ? Math.max(-40.0, Math.min(40.0, m.vx)) : 0;
        p.vy = Number.isFinite(m.vy) ? Math.max(-80.0, Math.min(80.0, m.vy)) : 0;
        p.grounded = nextGrounded;
        p.crouch = nextCrouch;
        p.act = nextAct;
        p.moveId = nextMoveId;
        p.moveFrame = int(m.moveFrame, 0, 300, 0);
        p.moveSeq = nextMoveSeq;
        p.stance = nextStance;
        p.facing = m.facing === -1 ? -1 : 1;
        p.walking = m.walking === true;
        p.status = VALID_STATUSES.has(m.status) ? m.status : (p.cafe ? "cafe" : "menu");
        p.opponentName = safeText(m.opponentName, 64);

        p.wins = int(m.wins, 0, 999999, p.wins);
        p.losses = int(m.losses, 0, 999999, p.losses);
        p.onlineWins = int(m.onlineWins, 0, 999999, p.onlineWins);
        p.onlineLosses = int(m.onlineLosses, 0, 999999, p.onlineLosses);
        p.botWins = int(m.botWins, 0, 999999, p.botWins);
        p.botLosses = int(m.botLosses, 0, 999999, p.botLosses);
        p.streak = int(m.streak, 0, 9999, p.streak);
        p.bestStreak = int(m.bestStreak, 0, 9999, p.bestStreak);
        if (p.authElo == null) p.rating = int(m.rating, ELO_MIN, ELO_MAX, ELO_START);
        if (m.charW) p.charW = safeCsv6(m.charW, p.charW);
        if (m.charL) p.charL = safeCsv6(m.charL, p.charL);
        if (m.charLv) p.charLv = safeCsv6(m.charLv, p.charLv);
        p.cc = safeCc(m.cc);
        p.deviceIcon = int(m.deviceIcon, 0, 3, 0);
        p.buildVer = int(m.buildVer, 0, 99999, 0);
        if (MIN_BUILD_VER > 0 && p.buildVer < MIN_BUILD_VER) {
          send(ws, {
            type: "version_kick",
            code: "VERSION_MISMATCH",
            minBuildVer: MIN_BUILD_VER,
            latestBuildVer: LATEST_BUILD_VER,
            localBuildVer: p.buildVer,
            reason: `Outdated client (${formatBuildVer(p.buildVer)}). Please update to ${formatBuildVer(LATEST_BUILD_VER)}.`
          });
          try { ws.close(4002, "outdated_client"); } catch {}
          return;
        }
        if (p.pid && p.status === "match") {
          recentOnlineMatchPid.set(p.pid.toLowerCase(), now + RECENT_PAIR_TTL_MS);
          if (p.opponentName) {
            const oppLow = p.opponentName.trim().toLowerCase();
            for (const o of players.values()) {
              if (o.id !== id && o.pid && ((o.displayNickname || o.nickname || "").trim().toLowerCase() === oppLow)) {
                markRecentMatchPair(p.pid, o.pid);
                break;
              }
            }
          }
        }

        if (p.pid) {
          const prevRecNick = ladderDb.players[p.pid] ? ladderDb.players[p.pid].nickname : "";
          const rec = getOrCreateDbPlayer(p.pid, p.nickname, p.charIdx, m.charW ? p.charW : null, m.charL ? m.charL : null, m.charLv ? m.charLv : null);
          if (prevRecNick && prevRecNick !== rec.nickname) {
            if (syncTourneyPlayerNickname(id, p.pid, p.displayNickname)) broadcast(tourneyPayload());
            broadcast(getLeaderboardPayload());
          }
        }

        if (p.spectateHost && !(p.status === "match" && m.spectateHost === true)) endWatch(id);
        p.spectateHost = p.status === "match" && m.spectateHost === true;
        p.code = code(m.code);
        p.roomName = p.code ? (safeText(m.roomName, 28) || p.displayNickname + " room") : "";

        broadcast({ type: "peer_state", ...peerPayload(p) }, id);
        if (old !== p.code + "|" + p.roomName + "|" + p.displayNickname) publishRooms();
        break;
      }

      case "chat": {
        const message = safeText(m.text, 120);
        if (!message || now - p.lastChat < 500) return;
        p.lastChat = now;
        const reqScope = m.scope || "";
        const inMatchState = p.status === "match" || p.status === "coop_training" || p.status === "spectating";
        const isMatchScope = reqScope === "match" || (reqScope === "" && inMatchState);
        const pkt = {
          type: "chat",
          msgId: `${++chatMsgSeq}`,
          id,
          nickname: p.displayNickname || p.nickname,
          text: message,
          status: p.status,
          scope: isMatchScope ? "match" : "lobby",
          ts: Math.floor(now / 1000)
        };
        if (isMatchScope) {
          for (const sid of getMatchGroup(id)) {
            const target = players.get(sid);
            if (target) send(target.ws, pkt);
          }
        } else {
          recordLobbyChatHistory(pkt);
          for (const sess of players.values()) {
            if (sess.status !== "match" && sess.status !== "coop_training" && sess.status !== "spectating") {
              send(sess.ws, pkt);
            }
          }
        }
        break;
      }

      case "whisper": {
        const q = players.get(m.target);
        const message = safeText(m.text, 120);
        if (!q || q === p || !message || now - p.lastChat < 500) break;
        p.lastChat = now;
        const packet = {
          type: "whisper", id, target: q.id,
          nickname: p.displayNickname || p.nickname,
          targetName: q.displayNickname || q.nickname,
          text: message, status: p.status
        };
        send(ws, packet);
        send(q.ws, packet);
        break;
      }

      case "spectate_join": {
        let q = players.get(m.target);
        if (q && !q.spectateHost) {
          const qNick = q.displayNickname || q.nickname;
          const matches = [...players.values()].filter(h =>
            h.spectateHost && (h.displayNickname === q.opponentName || h.nickname === q.opponentName) && h.opponentName === qNick
          );
          q = matches.length === 1 ? matches[0] : null;
        }
        if (!q || q === p || !q.spectateHost || watchCount(q.id) >= 4 || now - p.lastInvite < 2500) {
          send(ws, { type: "spectate_end" });
          break;
        }
        p.lastInvite = now;
        leaveWatch(id);
        watching.set(id, q.id);
        notifyWatch(q.id);
        break;
      }

      case "spectate_leave":
        leaveWatch(id);
        break;

      case "spectate_state": {
        if (!p.spectateHost || now - (p.lastSnapshot || 0) < 50 || !m.snapshot || typeof m.snapshot !== "object" || Array.isArray(m.snapshot)) break;
        p.lastSnapshot = now;
        const snapshot = Object.create(null);
        for (const [k, v] of Object.entries(m.snapshot)) {
          if (k.length > 32) continue;
          if (typeof v === "number" && Number.isFinite(v)) snapshot[k] = Math.max(-100000, Math.min(100000, v));
          else if (typeof v === "string") snapshot[k] = safeText(v, 64);
          else if (typeof v === "boolean") snapshot[k] = v;
        }
        for (const [viewer, host] of watching) {
          if (host === id && players.has(viewer)) send(players.get(viewer).ws, { type: "spectate_state", id, snapshot });
        }
        break;
      }

      case "duel_invite": {
        const q = players.get(m.target);
        const c = code(m.code);
        const sameIdentity = q && (q === p || (p.pid && q.pid && q.pid === p.pid) || (MAX_PER_IP_DEFAULT <= 1 && q.ip === p.ip));
        if (!q || sameIdentity || ["match", "spectating", "waiting"].includes(q.status) || !c || now - p.lastInvite < 2500) {
          send(ws, { type: "error", reason: sameIdentity ? "자기 자신에게는 대전 신청을 보낼 수 없습니다." : "상대가 대전 불가 상태이거나 잠시 후 다시 시도해주세요." });
          return;
        }
        p.lastInvite = now;
        pending.set(id + "|" + q.id, now + 18000);
        send(q.ws, {
          type: "duel_invite",
          id,
          nickname: p.displayNickname || p.nickname,
          code: c,
          isCoopTraining: m.isCoopTraining === true,
          isRanked: m.isRanked !== false,
          roundsToWin: int(m.roundsToWin, 1, 5, 2),
          dmgPct: int(m.dmgPct, 50, 200, 100)
        });
        send(ws, { type: "duel_sent", target: q.id });
        break;
      }

      case "duel_decline": {
        if (now - p.lastInvite < 1000) return;
        p.lastInvite = now;
        const q = players.get(m.target);
        if (q && q !== p && pending.get(q.id + "|" + id) > now) {
          pending.delete(q.id + "|" + id);
          send(q.ws, { type: "duel_decline", id, nickname: p.displayNickname || p.nickname });
        }
        break;
      }

      case "tourney_req":
        send(ws, tourneyPayload());
        break;

      case "tourney_create": {
        if (tournaments.size >= 16) {
          send(ws, { type: "error", reason: "동시 토너먼트 상한(16개)에 도달했습니다." });
          break;
        }
        const fmt = ["elim4", "elim8", "roundrobin"].includes(m.format) ? m.format : "elim4";
        const newTid = (typeof m.tourneyId === "string" && m.tourneyId.trim())
          ? m.tourneyId.trim().slice(0, 48)
          : `t_${Date.now().toString(36)}_${crypto.randomBytes(2).toString("hex")}`;
        if (tournaments.has(newTid)) break;
        const hostNick = p.displayNickname || p.nickname;
        const aiTier = int(m.aiTier, 1, 5, 3);
        const rm = {
          tourneyId: newTid,
          title: (typeof m.title === "string" && m.title.trim()) ? m.title.trim().slice(0, 36) : `${hostNick}의 토너먼트`,
          state: "lobby",
          format: fmt,
          roundsToWin: int(m.roundsToWin, 1, 5, 2),
          aiTier,
          fillAI: m.fillAI !== false,
          hostId: id,
          hostName: hostNick,
          players: [{ id, pid: p.pid, ip: p.ip, nickname: hostNick, charIdx: p.charIdx, isAI: false, aiTier }],
          matches: [],
          championName: ""
        };
        tournaments.set(newTid, rm);
        broadcast(tourneyPayload());
        break;
      }

      case "tourney_join": {
        const rm = findTourneyRoom(m.tourneyId);
        if (rm && rm.state === "lobby") {
          const maxP = rm.format === "elim8" ? 8 : (rm.format === "roundrobin" ? 10 : 4);
          const already = rm.players.some(x =>
            x.id === id ||
            (p.pid && x.pid && x.pid === p.pid) ||
            (MAX_PER_IP_DEFAULT <= 1 && x.ip && x.ip === p.ip)
          );
          if (already) {
            send(ws, { type: "error", reason: "이미 이 토너먼트에 참가 신청했습니다." });
            break;
          }
          if (rm.players.length < maxP) {
            rm.players.push({ id, pid: p.pid, ip: p.ip, nickname: p.displayNickname || p.nickname, charIdx: p.charIdx, isAI: false, aiTier: rm.aiTier || 3 });
            broadcast(tourneyPayload());
          }
        }
        break;
      }

      case "tourney_leave": {
        const rm = findTourneyRoom(m.tourneyId);
        if (rm && rm.state === "lobby") {
          rm.players = rm.players.filter(x => x.id !== id);
          if (rm.players.length === 0) tournaments.delete(rm.tourneyId);
          else if (rm.hostId === id) rm.hostId = rm.players[0].id;
          broadcast(tourneyPayload());
        }
        break;
      }

      case "tourney_start": {
        const rm = findTourneyRoom(m.tourneyId);
        if (rm && rm.state === "lobby" && rm.hostId === id) {
          buildTourneyBracket(rm);
          broadcast(tourneyPayload());
        }
        break;
      }

      case "tourney_report": {
        const rm = findTourneyRoom(m.tourneyId);
        const midx = int(m.matchIdx, -1, 128, -1);
        const winIdx = int(m.winnerIdx, -1, 16, -1);
        if (rm && rm.state === "running" && midx >= 0 && midx < rm.matches.length) {
          const row = rm.matches[midx];
          const p1Obj = rm.players[row.p1Idx];
          const p2Obj = rm.players[row.p2Idx];
          const authorized = rm.hostId === id || (p1Obj && p1Obj.id === id) || (p2Obj && p2Obj.id === id);
          if (!authorized) {
            send(ws, { type: "error", reason: "해당 경기 결과 보고 권한이 없습니다." });
            break;
          }
          if (row.status !== "done" && (winIdx === row.p1Idx || winIdx === row.p2Idx)) {
            const bothHuman = p1Obj && p2Obj && !p1Obj.isAI && !p2Obj.isAI;
            if (bothHuman && rm.hostId !== id) {
              if (!row._votes) row._votes = {};
              row._votes[id] = winIdx;
              const v1 = row._votes[p1Obj.id], v2 = row._votes[p2Obj.id];
              if (v1 === undefined || v2 === undefined) {
                send(ws, { type: "tourney_state_ack", tourneyId: rm.tourneyId, matchIdx: midx, waitingOpponent: true });
                break;
              }
              if (v1 !== v2) {
                row._votes = {};
                send(ws, { type: "error", reason: "양측 경기 결과 보고가 일치하지 않습니다. 호스트가 판정할 수 있습니다." });
                break;
              }
            }
            row.winnerIdx = winIdx;
            row.status = "done";
            delete row._votes;
            advanceTourneyIfNeeded(rm);
            broadcast(tourneyPayload());
            if (rm.state === "finished") broadcast(getLeaderboardPayload());
          }
        }
        break;
      }

      case "tourney_cancel": {
        const rm = findTourneyRoom(m.tourneyId);
        if (rm && (rm.hostId === id || rm.state === "finished")) {
          tournaments.delete(rm.tourneyId);
          broadcast(tourneyPayload());
        }
        break;
      }

      case "emote": {
        if (!p.registered) break;
        const emIdx = Math.floor(Number(m.emoteIdx));
        if (!Number.isFinite(emIdx) || emIdx < 1 || emIdx > 8) break;
        if (now - p.lastEmote < 400) break;
        p.lastEmote = now;
        broadcast({ type: "peer_emote", id, pid: p.pid, emoteIdx: emIdx }, id);
        break;
      }

      case "lobby_records_req": {
        send(ws, getLobbyRecordsPayload());
        break;
      }

      case "parkour_record": {
        if (!p.registered || !p.pid) break;
        if (p.lastParkourRec && now - p.lastParkourRec < 20000) break;
        p.lastParkourRec = now;
        const rec = ladderDb.players[p.pid] || (ladderDb.players[p.pid] = { nickname: p.nickname, elo: ELO_START, updatedAt: Math.floor(now / 1000) });
        const clearMs = int(m.clearMs, 0, 36000000, 0);
        const cleanRun = m.cleanRun === true;
        rec.parkourClears = int(rec.parkourClears, 0, 999999, 0) + 1;
        const prevMs = int(rec.parkourBestMs, 0, 36000000, 0);
        let newPb = false;
        if (cleanRun && clearMs >= 15000 && (prevMs === 0 || clearMs < prevMs)) {
          rec.parkourBestMs = clearMs;
          rec.parkourBestAt = Math.floor(now / 1000);
          newPb = true;
        }
        rec.updatedAt = Math.floor(now / 1000);
        saveDbSoon();
        broadcast(getLobbyRecordsPayload());
        const secStr = (clearMs / 1000).toFixed(1);
        const msgTxt = newPb
          ? `🏔 ${p.displayNickname || p.nickname} 님이 스카이 파쿠르 정상을 돌파했습니다! (최단 ${secStr}초)`
          : `🏔 ${p.displayNickname || p.nickname} 님이 스카이 파쿠르 정상을 완주했습니다! (${rec.parkourClears}회)`;
        broadcast({ type: "chat", id: "system", nickname: "SYSTEM", text: msgTxt, scope: "global", status: "cafe", msgId: `pk_${now}_${id}` });
        break;
      }

      case "ball_record": {
        if (!p.registered || !p.pid) break;
        if (p.lastBallRec && now - p.lastBallRec < 2500) break;
        p.lastBallRec = now;
        const rally = int(m.rally, 0, 5000, 0);
        if (rally < 3) break;
        const rec = ladderDb.players[p.pid] || (ladderDb.players[p.pid] = { nickname: p.nickname, elo: ELO_START, updatedAt: Math.floor(now / 1000) });
        const prev = int(rec.ballBestRally, 0, 5000, 0);
        if (rally > prev) {
          rec.ballBestRally = rally;
          rec.ballBestAt = Math.floor(now / 1000);
          rec.updatedAt = Math.floor(now / 1000);
          saveDbSoon();
          broadcast(getLobbyRecordsPayload());
        }
        break;
      }
    }
  });

  function removePlayerSession(targetId) {
    const victim = players.get(targetId);
    if (!victim) return false;
    players.delete(targetId);
    leaveWatch(targetId);
    endWatch(targetId);
    for (const k of pending.keys()) if (k.split("|").includes(targetId)) pending.delete(k);
    let tourneyDirty = false;
    for (const [tid, rm] of tournaments.entries()) {
      if (rm.state === "lobby") {
        const beforeLen = rm.players.length;
        rm.players = rm.players.filter(x => x.id !== targetId);
        if (rm.players.length !== beforeLen) {
          if (rm.players.length === 0) tournaments.delete(tid);
          else if (rm.hostId === targetId) rm.hostId = rm.players[0].id;
          tourneyDirty = true;
        }
      } else if (rm.state === "running") {
        const pIdx = rm.players.findIndex(x => x && x.id === targetId);
        if (pIdx >= 0) {
          for (const row of rm.matches) {
            if (row.status !== "done" && (row.p1Idx === pIdx || row.p2Idx === pIdx)) {
              row.winnerIdx = row.p1Idx === pIdx ? row.p2Idx : row.p1Idx;
              row.status = "done";
              tourneyDirty = true;
            }
          }
          if (rm.hostId === targetId) {
            const aliveHuman = rm.players.find(x => x && !x.isAI && x.id !== targetId && players.has(x.id));
            if (aliveHuman) rm.hostId = aliveHuman.id;
          }
          if (tourneyDirty) advanceTourneyIfNeeded(rm);
        }
      }
    }
    if (tourneyDirty) broadcast(tourneyPayload());
    const vIp = victim.ip || ip;
    if ((ips.get(vIp) || 0) <= 1) ips.delete(vIp);
    else ips.set(vIp, ips.get(vIp) - 1);
    if (victim.registered) {
      broadcast({ type: "presence_count", onlineCount: regCount() });
      broadcast({ type: "peer_left", id: targetId });
      publishRooms();
    }
    return true;
  }

  const close = () => {
    removePlayerSession(id);
  };
  ws.on("close", close);
  ws.on("error", () => { try { ws.terminate(); } catch {} });
});

function applySettledMatchAndBroadcast(matchId, r1, r2, rulesHash) {
  const settled = settleVerifiedMatch(matchId, r1, r2, rulesHash);
  if (!settled) return false;
  for (const [spid, upd] of settled) {
    for (const sess of players.values()) {
      if (sess.pid && sess.pid.toLowerCase() === spid.toLowerCase()) {
        sess.authElo = upd.elo;
        sess.rating = upd.elo;
        if (Number.isFinite(upd.wins)) sess.onlineWins = Math.max(sess.onlineWins, upd.wins);
        if (Number.isFinite(upd.losses)) sess.onlineLosses = Math.max(sess.onlineLosses, upd.losses);
        send(sess.ws, upd);
        broadcast({ type: "peer_state", ...peerPayload(sess) }, sess.id);
      }
    }
  }
  broadcast(getLeaderboardPayload());
  return true;
}

const settleSweeper = setInterval(() => {
  const now = Date.now();
  for (const [mk, entry] of [...pendingMatches.entries()]) {
    if (now - entry.ts < SINGLE_REPORT_FALLBACK_MS) continue;
    pendingMatches.delete(mk);
    const reps = [...entry.reports.values()];
    if (reps.length === 1 && reps[0].oppId) {
      const r1 = reps[0];
      const oppKey = findDbPlayerKey(r1.oppId) || r1.oppId;
      // [안전 균형] 상대가 랜뽑해도 최근 45분 내 실제 대전/초대 흔적이 있으면 정상 정산!
      // 반대로 싸운 적 없는 남의 ID를 찔러 넣은 가짜 보고는 밴 없이 조용히 정산만 무시.
      if (!hasPlausibleMatchEvidence(r1.pid, oppKey)) {
        console.warn(`[MATCH] Ignored unverified solo report (${mk}): ${r1.pid} vs ${oppKey}`);
        continue;
      }
      const oppRec = ladderDb.players[oppKey];
      const r2 = {
        pid: oppKey, oppId: r1.pid, nickname: oppRec ? oppRec.nickname : "Player",
        won: !r1.won, mainChar: r1.oppChar >= 0 ? r1.oppChar : (oppRec ? oppRec.mainChar : 0),
        rulesHash: r1.rulesHash
      };
      applySettledMatchAndBroadcast(mk, r1, r2, r1.rulesHash);
    }
  }
  let metaDirty = false;
  for (const [mk, entry] of [...pendingMeta.entries()]) {
    if (now - entry.ts < SINGLE_REPORT_FALLBACK_MS) continue;
    pendingMeta.delete(mk);
    const reps = [...entry.reports.values()];
    if (reps.length === 1 && reps[0].oppId && reps[0].oppChar >= 0) {
      const r1 = reps[0];
      const oppKey = findDbPlayerKey(r1.oppId) || r1.oppId;
      if (!hasPlausibleMatchEvidence(r1.pid, oppKey)) continue;
      const r2 = {
        pid: oppKey, oppId: r1.pid, won: !r1.won, mainChar: r1.oppChar,
        durationSec: r1.durationSec, roundsPlayed: r1.roundsPlayed, forfeited: false
      };
      if (recordVerifiedMetaMatch(mk, r1, r2)) metaDirty = true;
    }
  }
  if (metaDirty) { broadcast(getMetaStatsPayload()); broadcast(getLeaderboardPayload()); }
}, 2000);
settleSweeper.unref();

const heartbeat = setInterval(() => {
  const now = Date.now();
  for (const [k, v] of pending) if (v < now) pending.delete(k);
  for (const [k, v] of recentMatchPairs) if (v < now) recentMatchPairs.delete(k);
  for (const [k, v] of recentOnlineMatchPid) if (v < now) recentOnlineMatchPid.delete(k);
  for (const p of [...players.values()]) {
    // 모바일/느린 회선 배려: 미등록 유예 35초, 핑 3회 연속 미응답(30초) 시에만 정리
    if (!p.registered && now - (p.connectedAt || now) > 35000) {
      try { p.ws.terminate(); } catch {}
      continue;
    }
    if (!p.alive) {
      p.missedPongs = (p.missedPongs || 0) + 1;
      if (p.missedPongs >= 3) {
        try { p.ws.terminate(); } catch {}
        continue;
      }
    }
    p.alive = false;
    try { p.ws.ping(); } catch {}
    if (p.code && now - p.lastState > 25000) { p.code = ""; p.roomName = ""; publishRooms(); }
  }
}, 10000);
heartbeat.unref();

restoreDbFromSupabaseIfConfigured().finally(() => {
  server.listen(PORT, "0.0.0.0", () => console.log(`MeadowArena ${formatBuildVer(LATEST_BUILD_VER)} global lobby listening on`, PORT));
});
