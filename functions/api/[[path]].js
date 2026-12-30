// siguochess sync backend — Cloudflare Pages Function + D1.
// Deploy: put this file at functions/api/[[path]].js in the
// javadavid/siguochess repo and bind a D1 database as `DB` in the
// Pages project settings (see README.md). No build step, no token.
//
// API (JSON; auth = Authorization: Bearer <playerId>.<token>):
//   GET  /api/health
//   POST /api/session            {name}                 -> {playerId, token, name}
//   POST /api/name               {name}
//   GET  /api/hall?since=<v>                            -> {version, tables:[...]}
//   POST /api/tables             {size,mapId,clock}     -> new extra table (13+), seated
//   POST /api/tables/:id/sit     {seatIx}
//   POST /api/tables/:id/leave
//   POST /api/tables/:id/heartbeat
//   POST /api/tables/:id/start   {state}                initializer posts first snapshot
//   POST /api/tables/:id/move    {baseVersion, move, state}
//   POST /api/tables/:id/action  {baseVersion, type, state}  resign|rematch|chat|finish
//   GET  /api/tables/:id?since=<v>                      -> table + seats + state
//   POST /api/tables/:id/spectate                       presence heartbeat
//   POST /api/bot/:no/lease                             -> {leader:bool, version}
//   POST /api/bot/:no/state      {state, meta}          leader only
//   GET  /api/bot/:no?since=<v>
//
// Trust model (MVP): the mover's browser computes the position with the
// existing engine and posts a serializeNetState() snapshot. The server
// enforces seat ownership, turn order, version CAS and payload shape,
// but does not re-run the chess engine — a modified client could cheat.
// Porting the engine server-side is the anti-cheat upgrade path.

const FIXED = {
  2: {
    maps: ["duel-classic","duel-river","duel-throne","duel-fortress","duel-arena","duel-classic",
           "duel-fortress","duel-throne","duel-river","duel-arena","duel-classic","duel-throne"],
    times: [0,0,300,600,0,300,0,600,300,0,600,300],
    diffs: ["normal","normal","hard","normal","easy","normal","normal","hard","normal","easy","hard","normal"],
  },
  4: {
    maps: ["classic","arena","canyon","throne","fortress","classic",
           "canyon","arena","throne","fortress","classic","canyon"],
    times: [300,0,600,0,300,600,0,300,0,600,300,0],
    diffs: ["normal","normal","hard","normal","easy","normal","normal","hard","normal","easy","hard","normal"],
  },
};
const DUEL_MAPS = ["duel-classic","duel-river","duel-throne","duel-fortress","duel-arena"];
const QUAD_MAPS = ["classic","arena","canyon","throne","fortress","bughouse"];
const BOT_TABLES = [2, 7];
const SEAT_TTL_WAITING = 45_000;     // waiting seat freed if heartbeat stops
const SEAT_TTL_PLAYING = 180_000;    // in-game seat kept 3 min for reconnect
const PRESENCE_TTL = 25_000;
const BOT_LEASE_MS = 12_000;
const MAX_STATE_BYTES = 96_000;

const now = () => Date.now();
const json = (obj, status = 200) =>
  new Response(JSON.stringify(obj), { status, headers: { "content-type": "application/json", "cache-control": "no-store" } });
const err = (status, code, extra = {}) => json({ ok: false, error: code, ...extra }, status);

export function cleanName(v) {
  return String(v ?? "").replace(/[<>&"'`\\]/g, "").trim().slice(0, 24);
}
function factionsFor(size) {
  return size === 2
    ? [{ pos: "top", faction: 2 }, { pos: "bottom", faction: 0 }]
    : [{ pos: "top", faction: 2 }, { pos: "left", faction: 1 },
       { pos: "right", faction: 3 }, { pos: "bottom", faction: 0 }];
}
function fixedTable(size, no) {
  const f = FIXED[size];
  return {
    id: `${size}-${no}`, no, size,
    mode: size === 2 ? "duel" : (no % 2 === 1 ? "teams" : "ffa"),
    mapId: f.maps[no - 1], clock: f.times[no - 1], diff: f.diffs[no - 1],
    bot: size === 2 && BOT_TABLES.includes(no),
  };
}
async function sha256(s) {
  const buf = await crypto.subtle.digest("SHA-256", new TextEncoder().encode(s));
  return [...new Uint8Array(buf)].map(b => b.toString(16).padStart(2, "0")).join("");
}
function randomToken() {
  const a = new Uint8Array(24); crypto.getRandomValues(a);
  return [...a].map(b => b.toString(16).padStart(2, "0")).join("");
}
/* Session isolation: every game at a table gets a fresh gameId when it
   starts (table fills / rematch). The id lives in state_json — first as
   a pending placeholder, then stamped into every snapshot — and
   start/move/action must echo the current id. A delayed or duplicate
   post from the previous game (old resign/finish/start) carries the
   old id and is rejected instead of overwriting the new game. */
function newGameId() { return "g_" + randomToken().slice(0, 20); }
function pendingState(gameId) { return JSON.stringify({ gameId, pending: true, board: [] }); }
function gameIdOf(stateJson) {
  const st = stateJson ? safeParse(stateJson) : null;
  return st && typeof st.gameId === "string" ? st.gameId : null;
}
async function authPlayer(db, req) {
  const h = req.headers.get("authorization") || "";
  const m = /^Bearer ([A-Za-z0-9_-]+)\.([a-f0-9]{32,})$/.exec(h);
  if (!m) return null;
  const row = await db.prepare("SELECT * FROM players WHERE id=?").bind(m[1]).first();
  if (!row || row.token_hash !== await sha256(m[2])) return null;
  return row;
}
async function bumpHall(db) {
  await db.prepare("UPDATE meta SET v=CAST(v AS INTEGER)+1 WHERE k='hall_version'").run();
}
async function hallVersion(db) {
  const r = await db.prepare("SELECT v FROM meta WHERE k='hall_version'").first();
  return r ? Number(r.v) : 1;
}
function validState(state) {
  if (!state || typeof state !== "object" || !Array.isArray(state.board)) return false;
  if (state.board.length > 400) return false;
  try { return JSON.stringify(state).length <= MAX_STATE_BYTES; } catch { return false; }
}

// Free stale seats/presence, drop empty extra tables, reset finished
// fixed tables. Throttled to once per 10s across all callers.
async function cleanup(db) {
  const t = now();
  const r = await db.prepare("SELECT v FROM meta WHERE k='last_cleanup'").first();
  if (r && t - Number(r.v) < 10_000) return;
  await db.prepare("UPDATE meta SET v=? WHERE k='last_cleanup'").bind(String(t)).run();
  const before = await db.prepare("SELECT COUNT(*) c FROM seats").first();
  await db.batch([
    db.prepare(`DELETE FROM seats WHERE kind='human' AND heartbeat < ?
      AND table_id IN (SELECT id FROM tables_state WHERE status!='playing')`)
      .bind(t - SEAT_TTL_WAITING),
    db.prepare(`DELETE FROM seats WHERE kind='human' AND heartbeat < ?
      AND table_id IN (SELECT id FROM tables_state WHERE status='playing')`)
      .bind(t - SEAT_TTL_PLAYING),
    db.prepare("DELETE FROM presence WHERE heartbeat < ?").bind(t - PRESENCE_TTL),
    // extra tables (x13+) vanish when their people leave
    db.prepare(`DELETE FROM tables_state WHERE id LIKE 'x%'
      AND id NOT IN (SELECT table_id FROM seats)`),
    // fixed tables with nobody seated reset to waiting/fresh
    db.prepare(`UPDATE tables_state SET status='waiting', state_json=NULL, host_player=NULL
      WHERE id NOT LIKE 'x%' AND status!='playing'
      AND id NOT IN (SELECT table_id FROM seats WHERE kind='human')`),
    // a playing table whose humans all timed out is finished/abandoned
    db.prepare(`UPDATE tables_state SET status='finished'
      WHERE status='playing'
      AND id NOT IN (SELECT table_id FROM seats WHERE kind='human')`),
  ]);
  const after = await db.prepare("SELECT COUNT(*) c FROM seats").first();
  if (before.c !== after.c) await bumpHall(db);
}

async function loadHall(db) {
  const [states, seats, presence, bots] = await Promise.all([
    db.prepare("SELECT * FROM tables_state").all(),
    db.prepare("SELECT * FROM seats ORDER BY table_id, seat_ix").all(),
    db.prepare("SELECT table_id, COUNT(*) c FROM presence WHERE heartbeat>? GROUP BY table_id")
      .bind(now() - PRESENCE_TTL).all(),
    db.prepare("SELECT no, meta_json, version, leader_id, lease_expires, updated_at FROM bot_state").all(),
  ]);
  const stateById = Object.fromEntries(states.results.map(r => [r.id, r]));
  const seatsByTable = {};
  for (const s of seats.results) (seatsByTable[s.table_id] ??= []).push(s);
  const specByTable = Object.fromEntries(presence.results.map(r => [r.table_id, r.c]));
  const botByNo = Object.fromEntries(bots.results.map(r => [r.no, r]));

  const build = (cfg) => {
    const st = stateById[cfg.id];
    const seatRows = seatsByTable[cfg.id] || [];
    const bot = cfg.bot ? botByNo[cfg.no] : null;
    const botMeta = bot?.meta_json ? safeParse(bot.meta_json) : null;
    return {
      ...cfg,
      mapId: botMeta?.mapId || st?.map_id || cfg.mapId,
      clock: st?.clock ?? cfg.clock,
      mode: st?.mode || cfg.mode,
      status: cfg.bot ? (botMeta?.phase === "human" ? "playing" : "bot")
                       : (st?.status || "empty"),
      version: st?.version || 0,
      spectators: specByTable[cfg.id] || 0,
      seats: factionsFor(cfg.size).map((f, ix) => {
        const s = seatRows.find(x => x.seat_ix === ix);
        if (s) return { ix, ...f, name: s.name, kind: s.kind, rating: s.rating,
                        playerId: s.player_id, online: now() - s.heartbeat < PRESENCE_TTL };
        // bot-league seats come from the leader's meta, not the seats table
        const bn = botMeta?.names?.[f.faction];
        if (cfg.bot && bn) return { ix, ...f, name: bn, kind: "bot", rating: botMeta.ratings?.[f.faction] || 1200 };
        return { ix, ...f, name: null, kind: null };
      }),
      botMeta: cfg.bot ? botMeta : undefined,
      botVersion: cfg.bot ? (bot?.version || 0) : undefined,
    };
  };

  const tables = [];
  for (const size of [2, 4]) for (let no = 1; no <= 12; no++) tables.push(build(fixedTable(size, no)));
  for (const st of states.results.filter(r => r.id.startsWith("x")).sort((a, b) => a.no - b.no)) {
    tables.push(build({ id: st.id, no: st.no, size: st.size, mode: st.mode,
                        mapId: st.map_id, clock: st.clock, diff: st.diff, bot: false }));
  }
  return tables;
}
function safeParse(s) { try { return JSON.parse(s); } catch { return null; } }

async function ensureTableRow(db, cfg) {
  await db.prepare(`INSERT OR IGNORE INTO tables_state
    (id,no,size,mode,map_id,clock,diff,status,created_at,updated_at)
    VALUES (?,?,?,?,?,?,?,'waiting',?,?)`)
    .bind(cfg.id, cfg.no, cfg.size, cfg.mode, cfg.mapId, cfg.clock, cfg.diff, now(), now()).run();
  return db.prepare("SELECT * FROM tables_state WHERE id=?").bind(cfg.id).first();
}
function cfgFromId(id) {
  let m = /^([24])-(\d{1,2})$/.exec(id);
  if (m && Number(m[2]) >= 1 && Number(m[2]) <= 12) return fixedTable(Number(m[1]), Number(m[2]));
  m = /^x(\d{2,4})$/.exec(id);
  if (m) return { id, no: Number(m[1]), size: 2, mode: "duel", mapId: "duel-river", clock: 0, diff: "normal", bot: false, extra: true };
  return null;
}

// Leave wherever the player currently sits (auto-leave before a game
// starts; a playing game keeps you unless force=true).
async function leaveCurrent(db, playerId, force) {
  const mine = await db.prepare(
    `SELECT s.table_id, t.status FROM seats s JOIN tables_state t ON t.id=s.table_id
     WHERE s.player_id=?`).bind(playerId).all();
  for (const row of mine.results) {
    if (row.status === "playing" && !force) return { blocked: row.table_id };
    await db.prepare("DELETE FROM seats WHERE table_id=? AND player_id=?")
      .bind(row.table_id, playerId).run();
    await afterSeatChange(db, row.table_id);
  }
  return {};
}
async function afterSeatChange(db, tableId) {
  const st = await db.prepare("SELECT * FROM tables_state WHERE id=?").bind(tableId).first();
  if (!st) return;
  const humans = await db.prepare(
    "SELECT COUNT(*) c FROM seats WHERE table_id=? AND kind='human'").bind(tableId).first();
  if (tableId.startsWith("x") && humans.c === 0) {
    await db.prepare("DELETE FROM tables_state WHERE id=?").bind(tableId).run();
  } else if (humans.c === 0 && st.status !== "playing") {
    await db.prepare(`UPDATE tables_state SET status='waiting', state_json=NULL,
      host_player=NULL, version=version+1, updated_at=? WHERE id=?`).bind(now(), tableId).run();
  }
  await bumpHall(db);
}

async function sit(db, player, cfg, seatIx) {
  const seatsCfg = factionsFor(cfg.size);
  if (!Number.isInteger(seatIx) || seatIx < 0 || seatIx >= seatsCfg.length)
    return err(400, "bad_seat");
  if (cfg.bot) return err(409, "bot_table", { hint: "use POST /api/bot/:no/take-seat" });
  const st = await ensureTableRow(db, cfg);
  if (st.status === "playing") return err(409, "already_playing");
  const taken = await db.prepare("SELECT player_id FROM seats WHERE table_id=? AND seat_ix=?")
    .bind(cfg.id, seatIx).first();
  if (taken && taken.player_id !== player.id) return err(409, "seat_taken");
  const left = await leaveCurrent(db, player.id, false);
  if (left.blocked && left.blocked !== cfg.id) return err(409, "in_game", { tableId: left.blocked });
  const t = now();
  // INSERT ... ON CONFLICT DO NOTHING + changes check = atomic claim
  const res = await db.prepare(`INSERT INTO seats
    (table_id,seat_ix,faction,player_id,name,kind,rating,heartbeat,joined_at)
    VALUES (?,?,?,?,?,'human',?,?,?)
    ON CONFLICT(table_id,seat_ix) DO UPDATE SET heartbeat=excluded.heartbeat, name=excluded.name
    WHERE seats.player_id=excluded.player_id`)
    .bind(cfg.id, seatIx, seatsCfg[seatIx].faction, player.id, player.name, player.rating, t, t).run();
  if (!res.meta.changes) return err(409, "seat_taken");
  const humans = await db.prepare(
    "SELECT player_id FROM seats WHERE table_id=? AND kind='human' ORDER BY joined_at")
    .bind(cfg.id).all();
  let status = st.status;
  if (humans.results.length >= cfg.size && status !== "playing") {
    // full table -> game starts; first seated player is the initializer
    status = "playing";
    await db.prepare(`UPDATE tables_state SET status='playing', host_player=?,
      state_json=?, version=version+1, updated_at=? WHERE id=?`)
      .bind(humans.results[0].player_id, pendingState(newGameId()), t, cfg.id).run();
  } else if (!st.host_player) {
    await db.prepare("UPDATE tables_state SET host_player=?, updated_at=? WHERE id=?")
      .bind(player.id, t, cfg.id).run();
  }
  await bumpHall(db);
  const fresh = await db.prepare("SELECT * FROM tables_state WHERE id=?").bind(cfg.id).first();
  return json({ ok: true, tableId: cfg.id, seatIx, faction: seatsCfg[seatIx].faction,
                status, version: fresh.version, gameId: gameIdOf(fresh.state_json),
                initializer: fresh.host_player === player.id });
}

export async function onRequest(ctx) {
  const { request, env, params } = ctx;
  const db = env.DB;
  if (!db) return err(500, "no_db_binding", { hint: "Bind a D1 database as DB in Pages settings" });
  const url = new URL(request.url);
  const parts = (Array.isArray(params.path) ? params.path : [params.path]).filter(Boolean);
  const method = request.method;
  const body = method === "POST" ? await request.json().catch(() => ({})) : {};

  try {
    if (parts[0] === "health") return json({ ok: true, service: "siguo-sync", time: now() });

    if (parts[0] === "session" && method === "POST") {
      const name = cleanName(body.name) || "Player";
      const id = "p_" + randomToken().slice(0, 16);
      const token = randomToken();
      await db.prepare(`INSERT INTO players(id,token_hash,name,created_at,seen_at)
        VALUES (?,?,?,?,?)`).bind(id, await sha256(token), name, now(), now()).run();
      return json({ ok: true, playerId: id, token, name, rating: 1200 });
    }

    const player = await authPlayer(db, request);
    if (!player) return err(401, "unauthorized");
    await db.prepare("UPDATE players SET seen_at=? WHERE id=?").bind(now(), player.id).run();
    await cleanup(db);

    if (parts[0] === "name" && method === "POST") {
      const name = cleanName(body.name);
      if (!name) return err(400, "bad_name");
      await db.batch([
        db.prepare("UPDATE players SET name=? WHERE id=?").bind(name, player.id),
        db.prepare("UPDATE seats SET name=? WHERE player_id=?").bind(name, player.id),
      ]);
      await bumpHall(db);
      return json({ ok: true, name });
    }

    if (parts[0] === "hall" && method === "GET") {
      const version = await hallVersion(db);
      if (Number(url.searchParams.get("since")) === version)
        return json({ ok: true, unchanged: true, version });
      return json({ ok: true, version, me: player.id, tables: await loadHall(db) });
    }

    // ---- create extra table (13+): creator sits immediately, waits ----
    if (parts[0] === "tables" && parts.length === 1 && method === "POST") {
      const size = body.size === 4 ? 4 : 2;
      const maps = size === 2 ? DUEL_MAPS : QUAD_MAPS;
      const mapId = maps.includes(body.mapId) ? body.mapId : maps[0];
      const clock = [0, 300, 600].includes(body.clock) ? body.clock : 0;
      const used = await db.prepare("SELECT no FROM tables_state WHERE id LIKE 'x%'").all();
      const usedNos = new Set(used.results.map(r => r.no));
      let no = 13; while (usedNos.has(no)) no++;
      const cfg = { id: `x${no}`, no, size, mode: size === 2 ? "duel" : (body.mode === "ffa" ? "ffa" : "teams"),
                    mapId, clock, diff: "normal", bot: false, extra: true };
      const left = await leaveCurrent(db, player.id, false);
      if (left.blocked) return err(409, "in_game", { tableId: left.blocked });
      await ensureTableRow(db, cfg);
      // creator takes Red (bottom seat = last faction entry for duel)
      const seatIx = factionsFor(size).findIndex(f => f.faction === 0);
      const res = await sit(db, player, cfg, seatIx);
      if (res.status !== 200) return res;
      const data = await res.json();
      return json({ ...data, no, mapId, clock, size });
    }

    // ---- bot league ----
    if (parts[0] === "bot" && BOT_TABLES.includes(Number(parts[1]))) {
      const no = Number(parts[1]);
      if (parts[2] === "lease" && method === "POST") {
        const t = now();
        const res = await db.prepare(`UPDATE bot_state SET leader_id=?, lease_expires=?
          WHERE no=? AND (leader_id IS NULL OR leader_id=? OR lease_expires<?)`)
          .bind(player.id, t + BOT_LEASE_MS, no, player.id, t).run();
        const row = await db.prepare("SELECT version, leader_id FROM bot_state WHERE no=?").bind(no).first();
        return json({ ok: true, leader: row.leader_id === player.id, version: row.version });
      }
      if (parts[2] === "state" && method === "POST") {
        if (!validState(body.state)) return err(400, "bad_state");
        const t = now();
        const res = await db.prepare(`UPDATE bot_state SET state_json=?, meta_json=?,
          version=version+1, updated_at=?, lease_expires=?
          WHERE no=? AND leader_id=? AND lease_expires>=?`)
          .bind(JSON.stringify(body.state), JSON.stringify(body.meta || {}),
                t, t + BOT_LEASE_MS, no, player.id, t).run();
        if (!res.meta.changes) return err(409, "not_leader");
        await bumpHall(db);
        const row = await db.prepare("SELECT version FROM bot_state WHERE no=?").bind(no).first();
        return json({ ok: true, version: row.version });
      }
      if (parts[2] === "take-seat" && method === "POST") {
        // Human replaces one bot: they become leader and drive the local
        // AI opponent; meta.phase='human' tells everyone else.
        const t = now();
        const row = await db.prepare("SELECT * FROM bot_state WHERE no=?").bind(no).first();
        const meta = row.meta_json ? safeParse(row.meta_json) : {};
        if (meta.phase === "human" && row.leader_id !== player.id && row.lease_expires >= t)
          return err(409, "already_human");
        const left = await leaveCurrent(db, player.id, false);
        if (left.blocked) return err(409, "in_game", { tableId: left.blocked });
        meta.phase = "human";
        meta.human = { playerId: player.id, name: player.name, faction: body.faction === 2 ? 2 : 0 };
        await db.prepare(`UPDATE bot_state SET leader_id=?, lease_expires=?, meta_json=?,
          version=version+1, updated_at=? WHERE no=?`)
          .bind(player.id, t + BOT_LEASE_MS, JSON.stringify(meta), t, no).run();
        await bumpHall(db);
        return json({ ok: true, leader: true, state: row.state_json ? safeParse(row.state_json) : null, meta });
      }
      if (parts[2] === "release" && method === "POST") {
        const row = await db.prepare("SELECT meta_json FROM bot_state WHERE no=? AND leader_id=?")
          .bind(no, player.id).first();
        if (row) {
          const meta = row.meta_json ? safeParse(row.meta_json) : {};
          if (meta.phase === "human") { meta.phase = "break"; delete meta.human; }
          await db.prepare(`UPDATE bot_state SET leader_id=NULL, lease_expires=0,
            meta_json=?, version=version+1 WHERE no=?`).bind(JSON.stringify(meta), no).run();
          await bumpHall(db);
        }
        return json({ ok: true });
      }
      if (method === "GET" && parts.length === 2) {
        const row = await db.prepare("SELECT * FROM bot_state WHERE no=?").bind(no).first();
        if (Number(url.searchParams.get("since")) === row.version)
          return json({ ok: true, unchanged: true, version: row.version });
        return json({ ok: true, version: row.version,
                      state: row.state_json ? safeParse(row.state_json) : null,
                      meta: row.meta_json ? safeParse(row.meta_json) : null,
                      leaderAlive: row.lease_expires >= now() });
      }
    }

    // ---- per-table ----
    if (parts[0] === "tables" && parts[1]) {
      const cfg = cfgFromId(parts[1]);
      if (!cfg) return err(404, "no_table");
      const action = parts[2];

      if (method === "GET" && !action) {
        const st = await db.prepare("SELECT * FROM tables_state WHERE id=?").bind(cfg.id).first();
        const seats = await db.prepare("SELECT * FROM seats WHERE table_id=? ORDER BY seat_ix")
          .bind(cfg.id).all();
        const version = st?.version || 0;
        if (st && Number(url.searchParams.get("since")) === version)
          return json({ ok: true, unchanged: true, version });
        const curState = st?.state_json ? safeParse(st.state_json) : null;
        return json({ ok: true, tableId: cfg.id, no: cfg.no, size: cfg.size,
          mode: st?.mode || cfg.mode, mapId: st?.map_id || cfg.mapId,
          clock: st?.clock ?? cfg.clock, status: st?.status || "empty",
          version, gameId: curState?.gameId || null,
          initializer: st?.host_player === player.id,
          seats: seats.results.map(s => ({ ix: s.seat_ix, faction: s.faction, name: s.name,
            kind: s.kind, rating: s.rating, playerId: s.player_id,
            online: now() - s.heartbeat < PRESENCE_TTL })),
          state: curState && !curState.pending ? curState : null });
      }
      if (action === "sit" && method === "POST") return sit(db, player, cfg, body.seatIx);
      if (action === "leave" && method === "POST") {
        await db.prepare("DELETE FROM seats WHERE table_id=? AND player_id=?")
          .bind(cfg.id, player.id).run();
        await db.prepare("DELETE FROM presence WHERE table_id=? AND player_id=?")
          .bind(cfg.id, player.id).run();
        await afterSeatChange(db, cfg.id);
        return json({ ok: true });
      }
      if (action === "heartbeat" && method === "POST") {
        await db.prepare("UPDATE seats SET heartbeat=? WHERE table_id=? AND player_id=?")
          .bind(now(), cfg.id, player.id).run();
        return json({ ok: true });
      }
      if (action === "spectate" && method === "POST") {
        await db.prepare(`INSERT INTO presence(player_id,table_id,role,heartbeat)
          VALUES (?,?, 'spectator', ?)
          ON CONFLICT(player_id,table_id) DO UPDATE SET heartbeat=excluded.heartbeat`)
          .bind(player.id, cfg.id, now()).run();
        const c = await db.prepare(
          "SELECT COUNT(*) c FROM presence WHERE table_id=? AND heartbeat>?")
          .bind(cfg.id, now() - PRESENCE_TTL).first();
        return json({ ok: true, spectators: c.c });
      }
      if ((action === "start" || action === "move" || action === "action") && method === "POST") {
        const st = await db.prepare("SELECT * FROM tables_state WHERE id=?").bind(cfg.id).first();
        if (!st || st.status !== "playing") return err(409, "not_playing");
        const seat = await db.prepare("SELECT * FROM seats WHERE table_id=? AND player_id=?")
          .bind(cfg.id, player.id).first();
        if (!seat) return err(403, "not_seated");
        if (!validState(body.state)) return err(400, "bad_state");
        const curGameId = gameIdOf(st.state_json);
        if (curGameId && body.gameId !== curGameId)
          return err(409, "stale_game", { gameId: curGameId, version: st.version });
        if (action === "start" && st.host_player !== player.id) return err(403, "not_initializer");
        if (action === "move") {
          const prev = st.state_json ? safeParse(st.state_json) : null;
          // turn enforcement: previous snapshot says whose turn it was
          // (bughouse has two boards moving independently — CAS + gameId only)
          if (prev && !prev.pending && !body.state.bughouse
              && typeof prev.turn === "number" && prev.turn !== seat.faction)
            return err(409, "not_your_turn", { turn: prev.turn });
          if (body.baseVersion !== st.version)
            return err(409, "version_conflict", { version: st.version });
        }
        body.state.gameId = curGameId || body.gameId || null;
        const finished = body.state.over === true || body.type === "finish"
          || body.state.bughouse?.over === true;
        const res = await db.prepare(`UPDATE tables_state SET state_json=?,
          status=?, version=version+1, updated_at=? WHERE id=? AND version=?`)
          .bind(JSON.stringify(body.state), finished ? "finished" : "playing",
                now(), cfg.id, st.version).run();
        if (!res.meta.changes) return err(409, "version_conflict");
        await db.prepare("UPDATE seats SET heartbeat=? WHERE table_id=? AND player_id=?")
          .bind(now(), cfg.id, player.id).run();
        await bumpHall(db);
        return json({ ok: true, version: st.version + 1 });
      }
      if (action === "rematch" && method === "POST") {
        const st = await db.prepare("SELECT * FROM tables_state WHERE id=?").bind(cfg.id).first();
        const seat = await db.prepare("SELECT 1 FROM seats WHERE table_id=? AND player_id=?")
          .bind(cfg.id, player.id).first();
        if (!st || !seat) return err(403, "not_seated");
        if (st.status !== "finished") return err(409, "not_finished", { status: st.status });
        const gameId = newGameId();
        await db.prepare(`UPDATE tables_state SET status='playing', state_json=?,
          host_player=?, version=version+1, updated_at=? WHERE id=?`)
          .bind(pendingState(gameId), player.id, now(), cfg.id).run();
        await bumpHall(db);
        const fresh = await db.prepare("SELECT version FROM tables_state WHERE id=?").bind(cfg.id).first();
        return json({ ok: true, initializer: true, gameId, version: fresh.version });
      }
    }

    return err(404, "not_found", { path: parts.join("/") });
  } catch (e) {
    return err(500, "server_error", { message: String(e && e.message || e).slice(0, 200) });
  }
}
