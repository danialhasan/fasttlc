// Command-line options: an option that is not one of TLC's is an error, as in TLC; a TLC option that would
// change the result and is not implemented is reported, not dropped silently.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import path from 'node:path';

const here = import.meta.dirname;
const bin = path.resolve(here, '../target/release/everystate');
const run = (...args: string[]) => spawnSync(bin, [...args, 'Counter.tla'], { cwd: path.resolve(here, '../examples'), encoding: 'utf8' });

test('an unknown option is an error', () => {
  const r = run('-bogus');
  assert.equal(r.status, 1);
  assert.match(r.stdout, /^Error: Error: unrecognized option: -bogus\n/);
});
test('-continue is reported as unsupported', () => {
  const r = run('-continue');
  assert.equal(r.status, 12);
  assert.match(r.stdout, /^Warning: the option -continue is not supported by everystate: the check stops at the first violation\.\n/);
});
test("TLC and Java options without an effect on the result are accepted silently", () => {
  const r = run('-cleanup', '-metadir', 'x', '-fp', '3', '-Dfoo=bar', '-XX:+UseParallelGC', '-terse', '-nowarning', '-noTE', '-note', '-noTEBin', '-noGenerateSpecTEBin');
  assert.equal(r.status, 12);
  assert.doesNotMatch(r.stdout, /Warning|unrecognized/);
});

// Issue 8: the error trace and the edges of `-dump dot,actionlabels` name a step the same way. The command
// follows current TLC (`Run(TRUE)`), the Java stand-in, which presents itself as TLC 2.19, that release (`Run`).
test('a step has the same name in the trace and in the dot graph', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-names-'));
  fs.writeFileSync(path.join(dir, 'ActionName.tla'), "---- MODULE ActionName ----\nEXTENDS Naturals\nVARIABLE n\nRun(update) == n < 2 /\\ n' = n + 1\nRunWithUpdate == Run(TRUE)\nNext == RunWithUpdate\nInit == n = 0\nSmall == n < 1\n====\n");
  fs.writeFileSync(path.join(dir, 'ActionName.cfg'), 'INIT Init\nNEXT Next\nINVARIANT Small\nCHECK_DEADLOCK FALSE\n');
  for (const [pre, name] of [[[], 'Run(TRUE)'], [['java', '-cp', 'tla2tools.jar', 'tlc2.TLC'], 'Run']] as [string[], string][]) {
    const r = spawnSync(bin, [...pre, '-dump', 'dot,actionlabels', 'g.dot', 'ActionName.tla'], { cwd: dir, encoding: 'utf8' });
    assert.ok(r.stdout.includes(`State 2: <${name} line 4, col 16 to line 4, col 34 of module ActionName>`), r.stdout);
    assert.ok(fs.readFileSync(path.join(dir, 'g.dot'), 'utf8').includes(`[label="${name}",`));
  }
  fs.rmSync(dir, { recursive: true, force: true });
});

// Issue 55: the stand-in for `java tla2sany.SANY` printed nothing when a module had an error, and looked
// only at the last file it was given.
test('the SANY stand-in reports the errors of the first module that has one', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-sany-'));
  fs.writeFileSync(path.join(dir, 'Good.tla'), '---- MODULE Good ----\nx == 1\n====\n');
  fs.writeFileSync(path.join(dir, 'Bad.tla'), '---- MODULE Bad ----\nx ==\n====\n');
  fs.writeFileSync(path.join(dir, 'Sem.tla'), '---- MODULE Sem ----\nx == y\n====\n');
  const sany = (...files: string[]) => spawnSync(bin, ['java', '-cp', 'tla2tools.jar', 'tla2sany.SANY', ...files], { cwd: dir, encoding: 'utf8' });
  assert.deepEqual([sany('Good.tla').status, sany('Good.tla').stdout], [0, '']);
  for (const [files, message] of [[['Bad.tla'], /line 3, col 1 of module Bad\n\*\*\* Errors: 1\n$/], [['Sem.tla'], /y.*\n\*\*\* Errors: 1\n$/], [['Bad.tla', 'Good.tla'], /module Bad/], [[], /^At least 1 filename is required\./]] as [string[], RegExp][]) {
    const r = sany(...files);
    assert.equal(r.status, 1, files.join(' '));
    assert.match(r.stdout, message);
  }
  fs.rmSync(dir, { recursive: true });
});

// Issue 63: TLC prints the variables of a state in the order SANY's symbol table (a java.util.Hashtable)
// enumerates them. Two variables in one bucket are ordered by when they entered it and by every time the
// table grew since, not by their declaration: here `kind` comes before `cmds`, as TLC prints it.
test('variables that share a hash bucket are printed in the order TLC prints them', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-varorder-'));
  const defs = Array.from({ length: 70 }, (_, i) => `D${i + 1} == ${i + 1}`).join('\n');
  fs.writeFileSync(path.join(dir, 'VarOrder.tla'), `---- MODULE VarOrder ----\nEXTENDS Naturals\nVARIABLES cmds, kind\n${defs}\nInit == cmds = 0 /\\ kind = 0\nNext == cmds' = (cmds + 1) % 3 /\\ kind' = cmds\nInv == cmds < 2\n====\n`);
  fs.writeFileSync(path.join(dir, 'VarOrder.cfg'), 'INIT Init\nNEXT Next\nINVARIANT Inv\n');
  const r = spawnSync(bin, ['VarOrder.tla'], { cwd: dir, encoding: 'utf8' });
  assert.equal(r.status, 12);
  assert.match(r.stdout, /State 1: <Initial predicate>\n\/\\ kind = 0\n\/\\ cmds = 0\n/);
  fs.rmSync(dir, { recursive: true });
});

// Issue 51: IOSerialize / IODeserialize with compression (what TLC's own trace files use). The file
// everystate writes is read by gzip, and files compressed by zlib at each level, in two members and with
// bytes after the last one are read as java.util.zip.GZIPInputStream reads them.
test('IOSerialize and IODeserialize write and read gzip', async () => {
  const fs = await import('node:fs'), os = await import('node:os'), zlib = await import('node:zlib');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-gzip-'));
  const spec = (name: string, assume: string) => {
    fs.writeFileSync(path.join(dir, name + '.tla'), `---- MODULE ${name} ----\nEXTENDS Naturals, Sequences, IOUtils\nV == [i \\in 1..3000 |-> [id |-> i, name |-> "abc", s |-> {i, i + 1, i % 7}, t |-> <<i % 5, "x">>]]\nASSUME ${assume}\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n`);
    fs.writeFileSync(path.join(dir, name + '.cfg'), 'INIT Init\nNEXT Next\n');
    return spawnSync(bin, [name + '.tla'], { cwd: dir, encoding: 'utf8' });
  };
  assert.equal(spec('W', 'IOSerialize(V, "raw.bin", FALSE) /\\ IOSerialize(V, "own.bin", TRUE) /\\ IOSerialize(<<>>, "empty.bin", TRUE) /\\ IODeserialize("own.bin", TRUE) = V /\\ IODeserialize("empty.bin", TRUE) = <<>>').status, 0);
  const raw = fs.readFileSync(path.join(dir, 'raw.bin'));
  assert.deepEqual(zlib.gunzipSync(fs.readFileSync(path.join(dir, 'own.bin'))), raw);
  for (const level of [0, 1, 9]) fs.writeFileSync(path.join(dir, `l${level}.bin`), zlib.gzipSync(raw, { level }));
  fs.writeFileSync(path.join(dir, 'fixed.bin'), zlib.gzipSync(raw, { strategy: zlib.constants.Z_FIXED }));
  fs.writeFileSync(path.join(dir, 'two.bin'), Buffer.concat([zlib.gzipSync(raw.subarray(0, 1000)), zlib.gzipSync(raw.subarray(1000)), Buffer.from('\0\0junk')]));
  assert.equal(spec('R', '\\A f \\in {"l0.bin", "l1.bin", "l9.bin", "fixed.bin", "two.bin"} : IODeserialize(f, TRUE) = V').status, 0);
  fs.writeFileSync(path.join(dir, 'cut.bin'), zlib.gzipSync(raw).subarray(0, 5000));
  const cut = spec('Cut', 'IODeserialize("cut.bin", TRUE) = V');
  assert.equal(cut.status, 10);
  assert.match(cut.stdout, /IODeserialize: cut\.bin: Unexpected end of ZLIB input stream/);
  fs.rmSync(dir, { recursive: true });
});

// Issue 52: TLCGet("level") in an ALIAS is the position of the state in the trace (it was the depth of
// the search for every state, so an animation wrote all its frames to one file).
test('TLCGet("level") in an ALIAS is the position of the state in the trace', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-alias-'));
  fs.writeFileSync(path.join(dir, 'Lvl.tla'), '---- MODULE Lvl ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x\' = x + 1\nInv == x < 3\nAl == [x |-> x, level |-> TLCGet("level")]\n====\n');
  fs.writeFileSync(path.join(dir, 'Lvl.cfg'), 'INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Al\n');
  const r = spawnSync(bin, ['Lvl.tla'], { cwd: dir, encoding: 'utf8' });
  assert.equal(r.status, 12);
  assert.deepEqual([...r.stdout.matchAll(/level = (\d+)/g)].map(m => +m[1]), [1, 2, 3, 4]);
  fs.rmSync(dir, { recursive: true });
});

// Issue 63: a tool that asks the stand-in for its version, as it would ask Java, gets an answer.
test('the java stand-in answers -version', () => {
  const [short, long] = ['-version', '--version'].map(v => spawnSync(bin, ['java', v], { encoding: 'utf8' }));
  assert.deepEqual([short.status, long.status], [0, 0]);
  assert.match(short.stderr, /^openjdk version "21" \(everystate \d+\.\d+\.\d+ standing in for java\)\n$/);
  assert.equal(long.stdout, short.stderr);
});

// SANY's precedence conflicts (found while looking at issue 74): two operators with nothing to say which
// binds tighter are a parse error. Each line is what TLC says for `S == <expression>`: the two operators
// its message names, or null when it parses. The parser agrees with TLC on 6,961 generated combinations;
// these are a sample.
test('operators without a preferred grouping are a precedence conflict, as in SANY', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-prec-'));
  const cases: [string, [string, string] | null][] = [
    ['a \\cup b \\cap c', ['\\union', '\\intersect']], ['a /\\ b \\/ c', ['\\land', '\\lor']], ['a = b = c', ['=', '=']], ['a \\leq b =< c', ['\\leq', '\\leq']],
    ['a => b => c', ['=>', '=>']], ['a \\ b \\ c', ['\\', '\\']], ['a * b / c', ['*', '/']], ['a \\o b \\X c', ['\\o', '\\times']], ['a .. b .. c', ['..', '..']],
    ['UNION a \\cup b', ['UNION', '\\union']], ['SUBSET a \\ b', ['SUBSET', '\\']], ['- a \\X b', ['-.', '\\times']], ["[] x'", ['[]', "'"]], ["UNCHANGED x'", ['UNCHANGED', "'"]],
    ['a + b + c', null], ['a - b + c', null], ['a /\\ b /\\ c', null], ['a \\cup b \\cup c', null], ['a \\X b \\X c', null], ['a + b * c - d', null], ['x \\in a \\cup b', null],
    ['(a \\cup b) \\cap c', null], ['(UNION a) \\cup b', null], ['SUBSET a \\X b', null], ['DOMAIN a \\cup b', null], ["[] (x')", null], ["~ x'", null], ["DOMAIN f'", null], ['a = b /\\ c = d', null],
  ];
  for (const [expr, ops] of cases) {
    fs.writeFileSync(path.join(dir, 'T.tla'), `---- MODULE T ----\nS == ${expr}\n====\n`);
    const out = spawnSync(bin, ['java', '-cp', 'x', 'tla2sany.SANY', 'T.tla'], { cwd: dir, encoding: 'utf8' }).stdout;
    const m = /Precedence conflict between ops (\S+) in block line 2, col \d+ to line 2, col \d+ of module T and (\S+)\.\n/.exec(out);
    assert.deepEqual(m ? [m[1], m[2]] : null, ops, expr);
  }
  fs.rmSync(dir, { recursive: true });
});

// A safety check does not keep a state it has expanded; the states of a counterexample are found again by
// taking its steps (checker.rs, `rebuild_trace`). The trace must be the one a search that keeps every state
// prints (`-dump` makes it keep them): the second initial state, and at each step the successor the search
// stored, which is not the first one generated (outside the CONSTRAINT) nor any other with the same VIEW.
test('a counterexample rebuilt from released states is the one the search stored', async () => {
  const fs = await import('node:fs'), os = await import('node:os');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-lean-'));
  const specs: Record<string, [string, string]> = {
    LeanView: ["EXTENDS Naturals\nVARIABLES x, h\nInit == x \\in {0, 10} /\\ h = 0\nNext == x % 10 < 6 /\\ x' = x + 1 /\\ h' \\in {7, 3, 5}\nC == h # 7\nV == x\nInv == x # 15", 'INIT Init\nNEXT Next\nVIEW V\nCONSTRAINT C\nINVARIANT Inv\n'],
    LeanSym: ["EXTENDS Naturals, FiniteSets, TLC\nCONSTANT P\nVARIABLES s, n\nInit == s = {} /\\ n = 0\nNext == \\E p \\in P \\ s : s' = s \\cup {p} /\\ n' = n + 1\nSym == Permutations(P)\nInv == n < 3", 'CONSTANT P = {a, b, c, d}\nINIT Init\nNEXT Next\nSYMMETRY Sym\nINVARIANT Inv\n'],
    LeanDeep: ["EXTENDS Naturals\nVARIABLES x, y\nInit == x = 0 /\\ y \\in 0..3\nNext == \\/ x < 300 /\\ x' = x + 1 /\\ y' = y\n        \\/ y < 3 /\\ y' = y + 1 /\\ x' = x\nInv == ~(x = 300 /\\ y = 3)", 'INIT Init\nNEXT Next\nINVARIANT Inv\n'],
  };
  const trace = (out: string) => out.slice(out.indexOf('Error:'), out.lastIndexOf(' states generated'));
  for (const [name, [body, cfg]] of Object.entries(specs)) {
    fs.writeFileSync(path.join(dir, name + '.tla'), `---- MODULE ${name} ----\n${body}\n====\n`);
    fs.writeFileSync(path.join(dir, name + '.cfg'), cfg);
    const run = (args: string[], env: Record<string, string> = {}) => spawnSync(bin, [...args, name + '.tla'], { cwd: dir, encoding: 'utf8', env: { ...process.env, ...env } });
    const kept = run(['-dump', path.join(dir, name + '.dump')]);
    assert.equal(kept.status, 12, name);
    assert.match(trace(kept.stdout), /State 3: /);
    for (const [args, env] of [[[], {}], [[], { EVERYSTATE_EVAL: 'tree' }], [[], { EVERYSTATE_STEP_CACHE: 'off' }], [['-workers', '2'], { EVERYSTATE_PAR_MIN: '1' }]] as [string[], Record<string, string>][]) {
      const lean = run(args, env);
      assert.equal(trace(lean.stdout), trace(kept.stdout), `${name} ${args.join(' ')} ${JSON.stringify(env)}`);
    }
  }
  assert.match(trace(spawnSync(bin, ['LeanView.tla'], { cwd: dir, encoding: 'utf8' }).stdout), /State 1: <Initial predicate>\n\/\\ h = 0\n\/\\ x = 10\n\nState 2: [^\n]*\n\/\\ h = 3\n\/\\ x = 11\n/);
  fs.rmSync(dir, { recursive: true });
});
