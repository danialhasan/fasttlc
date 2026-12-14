// Periodic liveness checking (TLC's -lncheck, issue 32). By default the temporal properties are checked
// on the partial state graph during the search (the first time when 65536 states have been expanded, then
// at every fourfold growth) and on the complete graph at the end; `-lncheck final` checks at the end only.
//
// The exit statuses and the state counts of the complete runs are the ones Java TLC 2026.11.06 gives
// (`java -cp tla2tools.jar tlc2.TLC -workers 1 [-lncheck final] LnShallow.tla`). TLC's own periodic check
// runs by the clock (3 s after the start, then every minute), so the counts of a run that it stops early
// differ from run to run; what is compared there is the verdict.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';

const here = import.meta.dirname;
const bin = path.resolve(here, '../target/release/everystate');
const [K, M] = [5, 9]; // 2 * 10^5 states
const cfg = (prop: string, k = K, m = M) => `CONSTANTS K = ${k}\nM = ${m}\nSPECIFICATION Spec\nPROPERTY ${prop}\n`;
function run(spec: string, cfgText: string, args: string[] = [], env: Record<string, string> = {}) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-lncheck-'));
  fs.copyFileSync(path.join(here, 'liveness', spec + '.tla'), path.join(dir, spec + '.tla'));
  fs.writeFileSync(path.join(dir, spec + '.cfg'), cfgText);
  const r = spawnSync(bin, [...args, spec + '.tla'], { cwd: dir, encoding: 'utf8', env: { ...process.env, ...env }, maxBuffer: 1 << 28 });
  fs.rmSync(dir, { recursive: true, force: true });
  return r;
}
const counts = (out: string) => {
  const g = /^(\d+) states generated, (\d+) distinct states found, (\d+) states left on queue\.$/m.exec(out);
  return g ? { generated: +g[1], distinct: +g[2], queue: +g[3] } : null;
};
const checks = (out: string) => [...out.matchAll(/^Checking temporal properties for the (current|complete) state space with (\d+) total distinct states/gm)].map(m => `${m[1]} ${m[2]}`);
const scrub = (s: string) => s.replace(/^Parsing file .*$/gm, 'Parsing file F').replace(/\d{4}-\d\d-\d\d \d\d:\d\d:\d\d/g, 'T').replace(/Finished in [^\n]*/g, 'Finished in D').replace(/with \d+ workers? on \d+ cores/g, 'with N workers');
// several worker threads from the first level on, one state per unit of work
const PAR = { EVERYSTATE_PAR_MIN: '1', EVERYSTATE_PAR_CHUNK: '1' };

// TLC, -lncheck final: exit 13, "1100001 states generated, 200000 distinct states found, 0 states left on queue."
const FULL = { generated: 1100001, distinct: 200000, queue: 0 };

/** The counterexample of LnShallow's `Stable == <>[](x = 1)` must be a behaviour of Spec that violates it. */
function assertLasso(r: { status: string; trace: { state: { x: string; c: string } }[]; loopTo: number }, k: number, m: number) {
  assert.equal(r.status, 'liveness');
  const st = r.trace.map(t => ({ x: +t.state.x, c: (JSON.parse(t.state.c.replace('<<', '[').replace('>>', ']')) as number[]) }));
  assert.deepEqual(st[0], { x: 0, c: Array(k).fill(0) }, 'starts in the initial state');
  const step = (a: typeof st[0], b: typeof st[0]) => {
    const d = b.c.map((v, i) => v - a.c[i]);
    const flip = b.x === 1 - a.x && d.every(v => v === 0);
    const inc = b.x === a.x && d.filter(v => v !== 0).length === 1 && d.reduce((p, v) => p + v, 0) === 1 && b.c.every(v => v <= m);
    assert.ok(flip || inc, `not a step of Next: ${JSON.stringify(a)} -> ${JSON.stringify(b)}`);
  };
  for (let i = 1; i < st.length; i++) step(st[i - 1], st[i]);
  assert.ok(r.loopTo >= 0 && r.loopTo < st.length - 1, 'the behaviour ends in a cycle of Next steps (WF_vars(Next) rules out stuttering)');
  step(st[st.length - 1], st[r.loopTo]);
  assert.ok(st.slice(r.loopTo).some(s => s.x !== 1), 'x = 1 does not hold for ever on the cycle');
}

test('a shallow liveness violation in a large state space stops the search early', () => {
  const r = run('LnShallow', cfg('Stable'));
  assert.equal(r.status, 13, r.stdout.slice(-2000));
  assert.deepEqual(checks(r.stdout), ['current 65536']);
  assert.match(r.stdout, /Error: Temporal properties were violated\./);
  assert.match(r.stdout, /^Back to state \d+: <Flip line/m);
  assert.match(r.stdout, /^Finished checking temporal properties in /m);
  const c = counts(r.stdout)!;
  assert.ok(c.distinct < FULL.distinct / 2 && c.queue > 0 && c.distinct - c.queue === 65536, JSON.stringify(c));
  // the same run again, and with several workers: the same output, line for line
  assert.equal(scrub(run('LnShallow', cfg('Stable')).stdout), scrub(r.stdout));
  for (const w of ['2', '4']) {
    const p = run('LnShallow', cfg('Stable'), ['-workers', w], PAR);
    assert.equal(p.status, 13);
    assert.equal(scrub(p.stdout), scrub(r.stdout), `-workers ${w}`);
  }
});

test('-lncheck final finds it on the complete graph, with the counts of TLC', () => {
  for (const args of [['-lncheck', 'final'], ['-lncheck', 'FINAL'], ['-lncheck', 'seqfinal'], ['-lncheck', 'final', '-workers', '3']]) {
    const r = run('LnShallow', cfg('Stable'), args, PAR);
    assert.equal(r.status, 13, args.join(' '));
    assert.deepEqual(checks(r.stdout), ['complete 200000'], args.join(' '));
    assert.deepEqual(counts(r.stdout), FULL, args.join(' '));
  }
});

test('the counterexample of a periodic check is a behaviour of the specification (-json)', () => {
  const early = run('LnShallow', cfg('Stable'), ['-json']);
  assert.equal(early.status, 13);
  const r = JSON.parse(early.stdout.trim().split('\n').pop()!);
  assertLasso(r, K, M);
  assert.equal(r.distinct - r.queue, 65536);
  const par = run('LnShallow', cfg('Stable'), ['-json', '-workers', '4'], PAR);
  assert.equal(par.stdout, early.stdout);
  const full = JSON.parse(run('LnShallow', cfg('Stable'), ['-json', '-lncheck', 'final']).stdout.trim().split('\n').pop()!);
  assertLasso(full, K, M);
  assert.deepEqual({ generated: full.generated, distinct: full.distinct, queue: full.queue }, FULL);
});

test('a model that satisfies its properties: same verdict and counts in both modes', () => {
  // TLC, with and without -lncheck final: exit 0, 1100001 states generated, 200000 distinct states found
  for (const prop of ['Flips', 'Toggle']) {
    const periodic = run('LnShallow', cfg(prop));
    const final = run('LnShallow', cfg(prop), ['-lncheck', 'final']);
    const par = run('LnShallow', cfg(prop), ['-workers', '4'], PAR);
    for (const r of [periodic, final, par]) {
      assert.equal(r.status, 0, prop);
      assert.match(r.stdout, /Model checking completed. No error has been found./);
      assert.deepEqual(counts(r.stdout), FULL, prop);
    }
    assert.deepEqual(checks(periodic.stdout), ['current 65536', 'complete 200000']);
    assert.deepEqual(checks(final.stdout), ['complete 200000']);
    assert.equal(scrub(par.stdout), scrub(periodic.stdout));
    // apart from the lines of the periodic check, the output is that of -lncheck final
    const lines = scrub(periodic.stdout).split('\n');
    const at = lines.findIndex(l => l.startsWith('Checking temporal properties for the current'));
    assert.match(lines[at + 1], /^Finished checking temporal properties in /);
    lines.splice(at, 2);
    assert.equal(lines.join('\n'), scrub(final.stdout));
  }
});

test('-lncheck: off checks nothing, any other word is the default, a missing value is an error (as TLC)', () => {
  const small = cfg('Stable', 2, 2); // TLC: 43 states generated, 18 distinct states found
  const off = run('LnShallow', small, ['-lncheck', 'off']);
  assert.equal(off.status, 0);
  assert.match(off.stdout, /Model checking completed. No error has been found./);
  assert.deepEqual(checks(off.stdout), []);
  assert.deepEqual(counts(off.stdout), { generated: 43, distinct: 18, queue: 0 });
  for (const v of ['default', 'seq']) {
    const r = run('LnShallow', small, ['-lncheck', v]);
    assert.equal(r.status, 13, v);
    assert.deepEqual(checks(r.stdout), ['complete 18'], v);
    assert.deepEqual(counts(r.stdout), { generated: 43, distinct: 18, queue: 0 }, v);
  }
  const bogus = run('LnShallow', small, ['-lncheck', 'bogus']);
  assert.equal(bogus.status, 1, 'bogus');
  // the word is not taken for the specification, and the specification not for the word
  const none = spawnSync(bin, ['LnShallow.tla', '-lncheck'], { encoding: 'utf8' });
  assert.equal(none.status, 1);
  assert.equal(none.stdout, 'Error: Error: expect a strategy such as final for -lncheck option.\n');
});

// With the first check after one expanded state there is a check at 1, 4, 16, ... states: the verdicts
// of test/liveness.test.ts (TLC's) must not change, and a passing model keeps its counts.
const HAND: [string, number][] = [['P1', 0], ['P2', 0], ['P3', 13], ['P4', 13], ['P5', 0], ['P6', 13], ['P7', 0]];
for (const [prop, status] of HAND) {
  test(`HandFair ${prop} with periodic checks from the first state on`, () => {
    const text = `SPECIFICATION Spec\nCONSTANT K = 2\nPROPERTY ${prop}\nCHECK_DEADLOCK FALSE\n`;
    const r = run('HandFair', text, [], { EVERYSTATE_LNCHECK_FIRST: '1' });
    assert.equal(r.status, status, r.stdout);
    assert.ok(checks(r.stdout).includes('current 1'), r.stdout);
    if (status === 0) assert.deepEqual(counts(r.stdout), { generated: 15, distinct: 6, queue: 0 });
    const par = run('HandFair', text, ['-workers', '3'], { EVERYSTATE_LNCHECK_FIRST: '1', ...PAR });
    assert.equal(scrub(par.stdout), scrub(r.stdout));
    assert.equal(run('HandFair', text, ['-lncheck', 'final'], { EVERYSTATE_LNCHECK_FIRST: '1' }).status, status);
  });
}

test('-tool frames the periodic check like the final one', () => {
  const r = run('LnShallow', cfg('Flips', 3, 3), ['-tool'], { EVERYSTATE_LNCHECK_FIRST: '16' });
  assert.equal(r.status, 0);
  const msgs = [...r.stdout.matchAll(/@!@!@STARTMSG 2192:0 @!@!@\n(Checking temporal properties for the (\w+) state space with (\d+) total)/g)].map(m => `${m[2]} ${m[3]}`);
  assert.deepEqual(msgs, ['current 16', 'current 64', 'complete 128']);
  assert.equal((r.stdout.match(/@!@!@STARTMSG 2267:0 @!@!@\nFinished checking temporal properties in /g) ?? []).length, 3);
});

// Safety-shaped temporal properties (TLC's Github710 models). When the specification has no fairness
// condition, a counterexample to [](P => []Q) is a finite behaviour, and TLC reports it during the search,
// as soon as the state that completes it has been expanded: no stuttering line, the summary of a safety
// violation, exit status 12, whatever -lncheck says. The counts are those of Java TLC 2026.11.06.
const shaped = (spec: string, deadlock = true) => `SPECIFICATION ${spec}\nPROPERTY NeverThree\n${deadlock ? '' : 'CHECK_DEADLOCK FALSE\n'}`;
const states = (out: string) => (out.match(/^State \d+: </gm) ?? []).length;

test('a safety-shaped temporal property stops the search at the state that completes the counterexample', () => {
  // TLC: exit 12, 4 states, "5 states generated, 5 distinct states found, 1 states left on queue.", depth 5
  const r = run('SafetyShaped', shaped('Unbounded'));
  assert.equal(r.status, 12, r.stdout);
  assert.match(r.stdout, /Error: Temporal properties were violated\.\n\nError: The following behavior constitutes a counter-example:\n\nState 1: <Initial predicate>\nx = 0\n/);
  assert.equal(states(r.stdout), 4);
  assert.doesNotMatch(r.stdout, /Stuttering|Back to state|Checking temporal properties|Finished checking temporal properties/);
  assert.deepEqual(counts(r.stdout), { generated: 5, distinct: 5, queue: 1 });
  assert.match(r.stdout, /^The depth of the complete state graph search is 5\.$/m);
  // TLC does this with every -lncheck, off included; several workers give the same output
  for (const args of [['-lncheck', 'final'], ['-lncheck', 'off'], ['-workers', '3']]) {
    const p = run('SafetyShaped', shaped('Unbounded'), args, PAR);
    assert.equal(p.status, 12, args.join(' '));
    assert.equal(scrub(p.stdout), scrub(r.stdout), args.join(' '));
  }
  const j = run('SafetyShaped', shaped('Unbounded'), ['-json']);
  assert.equal(j.status, 12);
  const res = JSON.parse(j.stdout.trim());
  assert.deepEqual({ status: res.status, loopTo: res.loopTo, generated: res.generated, distinct: res.distinct, queue: res.queue }, { status: 'liveness', loopTo: -1, generated: 5, distinct: 5, queue: 1 });
  assert.deepEqual(res.trace.map((t: { state: { x: string } }) => t.state.x), ['0', '1', '2', '3']);
  const t = run('SafetyShaped', shaped('Unbounded'), ['-tool']);
  assert.equal(t.status, 12);
  assert.match(t.stdout, /@!@!@STARTMSG 2116:1 @!@!@\nTemporal properties were violated\.\n\n@!@!@ENDMSG 2116 @!@!@\n@!@!@STARTMSG 2264:1 @!@!@/);
  assert.doesNotMatch(t.stdout, /STARTMSG (2218|2122|2267|2268)/);
});

test('a deadlocked state that completes such a counterexample: both are reported, as TLC does', () => {
  // TLC: exit 11, the behaviour to the deadlock and then the same four states as the counterexample
  const r = run('SafetyShaped', shaped('Spec'));
  assert.equal(r.status, 11, r.stdout);
  assert.match(r.stdout, /Error: Deadlock reached\.\nError: The behavior up to this point is:\n(State \d: [^\n]*\nx = \d\n\n){4}Error: Temporal properties were violated\.\n\nError: The following behavior constitutes a counter-example:\n\n(State \d: [^\n]*\nx = \d\n\n){4}4 states generated, 4 distinct states found, 0 states left on queue\.\n/);
  // without deadlock checking: exit 12, 4 states, 4 states generated
  const n = run('SafetyShaped', shaped('Spec', false));
  assert.equal(n.status, 12, n.stdout);
  assert.equal(states(n.stdout), 4);
  assert.deepEqual(counts(n.stdout), { generated: 4, distinct: 4, queue: 0 });
});

test('with a fairness condition the same property is a liveness property, checked on the graph', () => {
  // TLC: exit 13, four states and "State 5: Stuttering", after "Checking temporal properties for the complete state space"
  const r = run('SafetyShaped', shaped('Fair', false));
  assert.equal(r.status, 13, r.stdout);
  assert.deepEqual(checks(r.stdout), ['complete 4']);
  assert.match(r.stdout, /^State 5: Stuttering$/m);
});

test('a safety-shaped property in a large model: the counts of TLC, with any number of workers', () => {
  // TLC: exit 12, 7 states, "3031 states generated, 929 distinct states found, 424 states left on queue.", depth 8
  const text = `CONSTANTS K = ${K}\nM = ${M}\nSPECIFICATION NoFair\nPROPERTY NoSix\n`;
  const r = run('LnShallow', text);
  assert.equal(r.status, 12, r.stdout.slice(-2000));
  assert.equal(states(r.stdout), 7);
  assert.deepEqual(counts(r.stdout), { generated: 3031, distinct: 929, queue: 424 });
  for (const w of ['2', '4']) assert.equal(scrub(run('LnShallow', text, ['-workers', w], PAR).stdout), scrub(r.stdout), `-workers ${w}`);
  const res = JSON.parse(run('LnShallow', text, ['-json', '-workers', '3'], PAR).stdout.trim());
  const c1 = res.trace.map((t: { state: { c: string } }) => +t.state.c.slice(2).split(',')[0]);
  assert.deepEqual(c1, [0, 1, 2, 3, 4, 5, 6], 'c[1] is 4 and later 6');
  // a property of this shape that holds: TLC's verdict and counts (exit 0, 1100001 generated, 200000 distinct)
  const holds = run('LnShallow', `CONSTANTS K = ${K}\nM = ${M}\nSPECIFICATION NoFair\nPROPERTY NoBack\n`);
  assert.equal(holds.status, 0);
  assert.deepEqual(counts(holds.stdout), FULL);
  assert.deepEqual(checks(holds.stdout), ['current 65536', 'complete 200000']);
});
