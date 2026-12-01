// The state store: a check that keeps its states in a SQLite database must give what the check in memory
// gives. Two providers: the SQLite file of the native binary (`-store sqlite:FILE`, only in a build with
// the cargo feature `sqlite`; skipped otherwise) and a SQL executor handed to the WebAssembly API, for
// which Node's built-in `node:sqlite` stands in for a Durable Object's `ctx.storage.sql`.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { check, checkAsync, init } from '../wasm/everystate.mjs';
import { cases } from './regress/cases.mjs';

const here = import.meta.dirname;
const bin = path.resolve(here, '../target/release/everystate');
const expected = JSON.parse(fs.readFileSync(path.join(here, 'regress/expected.json'), 'utf8'));
type Case = { name: string; cfg?: string; tla?: string; file?: string; also?: string[] };
const read = (f: string) => fs.readFileSync(path.join(here, 'regress', f), 'utf8');
const sources = (c: Case) => {
  const tla = c.file ? read(c.file) : c.tla!;
  const modules: Record<string, string> = { [/MODULE (\w+)/.exec(tla)![1]]: tla };
  for (const f of c.also ?? []) modules[path.basename(f, '.tla')] = read(f);
  return { root: Object.keys(modules)[0], modules, config: c.cfg ?? read(c.file!.replace(/\.tla$/, '.cfg')) };
};

// without node:sqlite (Node 22.13 or later) the tests that need a database are skipped
let DatabaseSync: any;
try {
  ({ DatabaseSync } = process.getBuiltinModule('node:sqlite') as any);
} catch {}

// `n` counters to `max`, one step at a time: (max + 1)^n states, all in different chunks of a store
const grid = (n: number, max: number, extra = '') => {
  const vs = Array.from({ length: n }, (_, i) => 'v' + i);
  return `---- MODULE Grid ----
EXTENDS Naturals
VARIABLES ${vs.join(', ')}
vars == <<${vs.join(', ')}>>
Init == ${vs.map(v => `${v} = 0`).join(' /\\ ')}
${vs.map(v => `Up_${v} == ${v} < ${max} /\\ ${v}' = ${v} + 1 /\\ UNCHANGED <<${vs.filter(w => w !== v).join(', ') || 'TRUE'}>>`).join('\n')}
Next == ${vs.map(v => `Up_${v}`).join(' \\/ ')}
Spec == Init /\\ [][Next]_vars
NotLast == ~(${vs.map(v => `${v} = ${max}`).join(' /\\ ')})
Sum == ${vs.join(' + ')}
${extra}
====`;
};
const LIVE = `---- MODULE Live ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\\ y = 0
Step == x < 300 /\\ x' = x + 1 /\\ y' = y
Flip == y' = 1 - y /\\ x' = x
Back == x = 300 /\\ x' = 150 /\\ y' = y
Next == Step \\/ Flip \\/ Back
Spec == Init /\\ [][Next]_vars /\\ WF_vars(Step) /\\ WF_vars(Back)
Stays == <>[](x >= 200)
Often == []<>(y = 1)
====`;

// ---------- the native binary ----------
const native = fs.existsSync(bin) && !/no SQLite state store/.test(spawnSync(bin, ['-store', 'sqlite:x', 'X'], { encoding: 'utf8' }).stdout);
const skip = native ? false : 'the binary is built without the sqlite feature (cargo build --release --features sqlite)';
const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-store-'));
process.on('exit', () => fs.rmSync(dir, { recursive: true, force: true }));
const db = path.join(dir, 'states.db');
// chunks of 64 bytes: every state is read back from the database (`null`: the default size)
const run = (cwd: string, args: string[], chunk: string | null = '64') => spawnSync(bin, args, { cwd, encoding: 'utf8', env: chunk === null ? process.env : { ...process.env, EVERYSTATE_STORE_CHUNK: chunk }, timeout: 120_000 });
const write = (name: string, files: Record<string, string>) => {
  const d = path.join(dir, name);
  fs.mkdirSync(d, { recursive: true });
  for (const [f, text] of Object.entries(files)) fs.writeFileSync(path.join(d, f), text);
  return d;
};
// timestamps and durations aside
const scrub = (s: string) => s.replace(/\d{4}-\d\d-\d\d \d\d:\d\d:\d\d/g, 'T').replace(/Finished in [^\n]*/g, 'Finished in D');

test('sqlite file: the regression cases give what memory gives, and what TLC gives', { skip }, () => {
  for (const c of cases as Case[]) {
    const s = sources(c);
    const d = write('regress', { ...Object.fromEntries(Object.entries(s.modules).map(([n, t]) => [n + '.tla', t])), [s.root + '.cfg']: s.config });
    for (const json of [[], ['-json']]) {
      const [mem, sql] = [run(d, [...json, s.root + '.tla']), run(d, [...json, '-store', 'sqlite:' + db, s.root + '.tla'])];
      assert.equal(scrub(sql.stdout), scrub(mem.stdout), c.name);
      assert.equal(sql.status, mem.status, c.name);
      if (json.length) continue;
      const g = /(\d+) states generated, (\d+) distinct/.exec(sql.stdout);
      assert.deepEqual({ exit: sql.status, generated: g ? +g[1] : null, distinct: g ? +g[2] : null }, expected[c.name], c.name);
    }
    fs.rmSync(d, { recursive: true });
  }
});

test('sqlite file: counterexample, temporal properties and -dump as in memory', { skip }, () => {
  const d = write('grid', {
    'Grid.tla': grid(3, 12), 'Grid.cfg': 'SPECIFICATION Spec\nINVARIANT NotLast\n', 'Ok.cfg': 'SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n',
    'Live.tla': LIVE, 'Live.cfg': 'SPECIFICATION Spec\nPROPERTY Stays\n', 'Often.cfg': 'SPECIFICATION Spec\nPROPERTY Often\n',
  });
  const store = ['-store', 'sqlite:' + db];
  const same = (args: string[], status: number, chunk: string | null) => {
    const [mem, sql] = [run(d, args, chunk), run(d, [...store, ...args], chunk)];
    assert.equal(sql.status, status, args.join(' ') + '\n' + sql.stdout);
    assert.equal(scrub(sql.stdout), scrub(mem.stdout), args.join(' '));
  };
  for (const chunk of ['64', '1000', null]) {
    same(['-json', 'Grid.tla'], 12, chunk); // the trace is read from the store, across chunks
    same(['Grid.tla'], 12, chunk);
    same(['-json', '-config', 'Live.cfg', 'Live.tla'], 13, chunk); // a lasso
    same(['-config', 'Live.cfg', 'Live.tla'], 13, chunk);
    same(['-config', 'Often.cfg', 'Live.tla'], 13, chunk);
    same(['-lncheck', 'final', '-config', 'Live.cfg', 'Live.tla'], 13, chunk);
  }
  for (const [kind, file] of [[[], 'g.dump'], [['dot,actionlabels'], 'g.dot']] as [string[], string][]) {
    const [a, b] = [path.join(d, 'mem-' + file), path.join(d, 'sql-' + file)];
    assert.equal(run(d, ['-config', 'Ok.cfg', '-dump', ...kind, a, 'Grid.tla']).status, 0);
    assert.equal(run(d, [...store, '-config', 'Ok.cfg', '-dump', ...kind, b, 'Grid.tla']).status, 0);
    assert.equal(fs.readFileSync(b, 'utf8'), fs.readFileSync(a, 'utf8'), file);
    assert.ok(fs.statSync(a).size > 10_000);
  }
});

test('sqlite file: every state is in one chunk, a second check starts again, a full disk is an error', { skip: skip || (DatabaseSync ? false : 'no node:sqlite in this Node') }, () => {
  const d = write('holds', { 'Grid.tla': grid(3, 12), 'Grid.cfg': 'SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n' });
  const big = write('full', { 'Grid.tla': grid(3, 45), 'Grid.cfg': 'SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n' });
  const chunks = () => {
    const q = new DatabaseSync(db);
    const rows = q.prepare('SELECT first, data FROM everystate_chunks ORDER BY first').all();
    q.close();
    return rows;
  };
  assert.match(run(d, ['-store', 'sqlite:' + db, 'Grid.tla'], '1000').stdout, /2197 distinct states found/);
  // the chunks in order; the last states of a run stay in memory, so the database holds a little fewer
  let next = 0;
  for (const c of chunks()) {
    assert.equal(c.first, next);
    next += new DataView(c.data.buffer, c.data.byteOffset, c.data.byteLength).getUint32(c.data.byteLength - 12, true);
  }
  assert.ok(next > 2100 && next <= 2197, String(next));
  const n = chunks().length;
  assert.ok(n > 10);
  assert.match(run(d, ['-store', 'sqlite:' + db, 'Grid.tla'], '1000').stdout, /2197 distinct states found/);
  assert.equal(chunks().length, n);
  // the file may not grow beyond 300 kB (`ulimit -f` counts 512-byte blocks): the provider's message, no trace, no abort
  const full = spawnSync('sh', ['-c', 'trap "" XFSZ; ulimit -f 600; exec "$0" "$@"', bin, '-store', 'sqlite:' + path.join(dir, 'full.db'), 'Grid.tla'], { cwd: big, encoding: 'utf8', timeout: 120_000 });
  assert.equal(full.status, 255, full.stdout + full.stderr);
  assert.match(full.stdout, /The state store failed: .*(full|I\/O)/);
  assert.doesNotMatch(full.stdout + full.stderr, /panicked|The behavior up to this point/);
});

test('sqlite file: -workers and -simulate say that they do without, bad options are refused', { skip }, () => {
  const d = write('opts', { 'Grid.tla': grid(3, 12), 'Grid.cfg': 'SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n' });
  const w = run(d, ['-workers', '4', '-store', 'sqlite:' + db, 'Grid.tla']);
  assert.match(w.stdout, /^Note: with a state store \(-store\) the search runs on one worker; -workers is not used\.$/m);
  assert.match(w.stdout, /with 1 worker on 1 cores/);
  assert.match(w.stdout, /2197 distinct states found/);
  fs.rmSync(db, { force: true });
  const s = run(d, ['-simulate', 'num=10', '-store', 'sqlite:' + db, 'Grid.tla']);
  assert.match(s.stdout, /^Note: -simulate keeps no states, so the state store \(-store\) is not used\.$/m);
  assert.equal(fs.existsSync(db), false);
  for (const bad of ['sqlite', 'sqlite:', 'memory', '']) {
    const r = run(d, ['-store', bad, 'Grid.tla']);
    assert.equal(r.status, 1, bad);
    assert.match(r.stdout, /expect sqlite:FILE for -store option/);
  }
  const r = run(d, ['-store', 'sqlite:' + path.join(dir, 'no', 'such', 'dir', 'x.db'), 'Grid.tla']);
  assert.equal(r.status, 151);
  assert.match(r.stdout, /The state store cannot be opened: /);
  const notdb = path.join(dir, 'text.db');
  fs.writeFileSync(notdb, 'this is not a database, it is a text file of more than one hundred bytes, which is the size of the header of a SQLite file\n');
  assert.equal(run(d, ['-store', 'sqlite:' + notdb, 'Grid.tla']).status, 151);
});

// ---------- the WebAssembly API ----------
const wasmStore = WebAssembly.Module.exports(await init()).some(e => e.name === 'es_check_stored');
const skipWasm = !wasmStore ? 'wasm/everystate.wasm was built before the state store (sh wasm/build.sh)' : DatabaseSync ? false : 'no node:sqlite in this Node';

/**
 * What a Durable Object hands out as `ctx.storage.sql`, on a `node:sqlite` database: `exec(query, ...bindings)`
 * runs one statement and returns a cursor over the rows, each an object keyed by column name; blobs go
 * in and come out as ArrayBuffer. `log` receives every statement.
 */
function sqlStorage(database: any, log: string[] = []) {
  return {
    exec(query: string, ...bindings: unknown[]) {
      log.push(query);
      const rows = database.prepare(query).all(...bindings.map(b => (b instanceof ArrayBuffer ? new Uint8Array(b) : b)));
      for (const r of rows) for (const k of Object.keys(r)) if (r[k] instanceof Uint8Array) r[k] = r[k].buffer.slice(r[k].byteOffset, r[k].byteOffset + r[k].byteLength);
      return rows[Symbol.iterator]();
    },
  };
}
// The statements of src/store.rs: nothing else may reach the storage.
const STATEMENTS = [
  'CREATE TABLE IF NOT EXISTS everystate_chunks (first INTEGER PRIMARY KEY, data BLOB NOT NULL)',
  'DELETE FROM everystate_chunks',
  'INSERT INTO everystate_chunks (first, data) VALUES (?, ?)',
  'SELECT first, data FROM everystate_chunks WHERE first <= ? ORDER BY first DESC LIMIT 1',
];

test('wasm, SQL storage: the regression cases give what memory gives', { skip: skipWasm }, () => {
  const database = new DatabaseSync(':memory:');
  for (const c of cases as Case[]) {
    const input = sources(c);
    const attempt = (extra: object) => {
      try {
        return check({ ...input, ...extra });
      } catch (e) {
        return String(e);
      }
    };
    assert.deepEqual(attempt({ store: sqlStorage(database) }), attempt({}), c.name);
  }
});

test('wasm, SQL storage: states read back across chunks; counterexample and lasso as in memory', { skip: skipWasm }, () => {
  const database = new DatabaseSync(':memory:');
  const log: string[] = [];
  const store = sqlStorage(database, log);
  const big = { root: 'Grid', modules: { Grid: grid(3, 45) } };
  // 97,336 states: more than a megabyte of records, read back chunk by chunk as the queue advances
  const ok = check({ ...big, config: 'SPECIFICATION Spec\nCHECK_DEADLOCK FALSE', store });
  assert.deepEqual(ok, check({ ...big, config: 'SPECIFICATION Spec\nCHECK_DEADLOCK FALSE' }));
  assert.deepEqual([ok.result.status, ok.result.distinct, ok.result.depth], ['ok', 97336, 136]);
  const count = (q: string) => log.filter(l => l === q).length;
  assert.ok(count(STATEMENTS[2]) > 10, 'chunks written');
  assert.ok(count(STATEMENTS[3]) > 10, 'chunks read');
  // the same storage again: the table is emptied; the trace of 136 states comes from the storage
  const bad = check({ ...big, config: 'SPECIFICATION Spec\nINVARIANT NotLast', store });
  assert.deepEqual(bad, check({ ...big, config: 'SPECIFICATION Spec\nINVARIANT NotLast' }));
  assert.deepEqual([bad.result.status, bad.result.trace!.length], ['invariant', 136]);
  for (const prop of ['Stays', 'Often']) {
    const live = { root: 'Live', modules: { Live: LIVE }, config: 'SPECIFICATION Spec\nPROPERTY ' + prop };
    const r = check({ ...live, store });
    assert.deepEqual(r, check(live));
    assert.equal(r.result.status, 'liveness');
  }
  assert.deepEqual([...new Set(log)].filter(q => !STATEMENTS.includes(q)), []);
  // rows as arrays, as a cursor's raw() gives them, and blobs as typed arrays
  const arrays = { exec: (q: string, ...b: unknown[]) => database.prepare(q).all(...b.map(x => (x instanceof ArrayBuffer ? new Uint8Array(x) : x))).map((r: any) => Object.values(r)) };
  assert.deepEqual(check({ ...big, config: 'SPECIFICATION Spec\nINVARIANT NotLast', store: arrays }), bad);
});

test('wasm, SQL storage: a failing storage ends the check; simulate and checkAsync refuse a store', { skip: skipWasm }, async () => {
  const input = { root: 'Grid', modules: { Grid: grid(3, 45) }, config: 'SPECIFICATION Spec\nCHECK_DEADLOCK FALSE' };
  const database = new DatabaseSync(':memory:');
  const inner = sqlStorage(database);
  let writes = 0;
  const full = { exec: (q: string, ...b: unknown[]) => { if (q.startsWith('INSERT INTO everystate_chunks') && ++writes > 3) throw new Error('the storage is full'); return inner.exec(q, ...b); } };
  assert.throws(() => check({ ...input, store: full }), /the storage is full/);
  // a storage that hands back other bytes than it was given is noticed: an error, not a wrong result
  const cut = { exec: (q: string, ...b: unknown[]) => [...inner.exec(q, ...b)].map((r: any) => (r.data ? { ...r, data: r.data.slice(0, r.data.byteLength - 1) } : r)) };
  const damaged = check({ ...input, store: cut }).result;
  assert.deepEqual([damaged.status, damaged.message], ['error', 'The state store failed: the store returned a chunk that is not the one it was given']);
  assert.throws(() => check({ ...input, store: inner, simulate: true }), TypeError);
  assert.throws(() => check({ ...input, store: {} as any }), TypeError);
  await assert.rejects(checkAsync({ ...input, store: inner }), TypeError);
  // and the next check is not affected
  assert.equal(check({ ...input, store: inner }).result.distinct, 97336);
});
