'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const {parseLean, parseExpr, semantic, semanticLogic, eraseProse} = require('../experiments/reverse.cjs');
const fixture = name => fs.readFileSync(path.join(__dirname, '../experiments', name + '.lean'), 'utf8');
const read = text => semantic(parseExpr(text));
const base = fixture('Deferred');
const program = parseLean(base);
const slice = (s, n) => s.slice(n.start, n.end);
function expectError(run, code, location) {
  assert.throws(run, e => {
    assert.ok(e instanceof SyntaxError, String(e));
    assert.equal(e.code, code, e.message);
    for (const key of ['offset', 'line', 'column', 'start', 'end', 'endLine', 'endColumn'])
      assert.ok(Number.isInteger(e[key]), 'diagnostic lacks ' + key);
    assert.equal(e.start, e.offset);
    if (location) assert.deepEqual([e.line, e.column], location, e.message);
    return true;
  });
}
function edit(from, to) {
  const changed = base.replace(from, to);
  assert.notEqual(changed, base, 'Mutation did not happen: ' + from);
  return changed;
}
function validateSpans(text, root) {
  const visited = new WeakSet();
  function visit(t, parent) {
    if (!t || typeof t !== 'object' || visited.has(t)) return;
    visited.add(t);
    if (t.kind) {
      assert.ok(t.start >= 0 && t.end > t.start && t.end <= text.length, t.kind);
      const coord = pos => { const lines = text.slice(0, pos).split('\n'); return [lines.length, lines.at(-1).length + 1]; };
      assert.deepEqual([t.line, t.column], coord(t.start));
      assert.deepEqual([t.endLine, t.endColumn], coord(t.end));
      if (parent) assert.ok(parent.start <= t.start && t.end <= parent.end, 'nested range ' + t.kind);
    }
    for (const v of Object.values(t)) visit(v, t.kind ? t : parent);
  }
  visit(root);
}
assert.equal(program.kind, 'Program');
assert.deepEqual(program.preamble.map(t => t.kind), ['Import', 'Import', 'OpenScoped', 'SetOption', 'SetOption']);
assert.deepEqual(program.binders.map(t => t.name), ['a', 'b', 'f', 'cnl1', 'y', 'cnl2']);
assert.deepEqual(program.binders.filter(b => b.role === 'assumption').map(b => b.args[0].kind), ['ContinuousOn', 'Or']);
assert.equal(program.binders[2].args[0].kind, 'Arrow');
assert.equal(program.target.kind, 'Exists');
assert.equal(program.target.name, 'c');
assert.equal(program.target.args[1].kind, 'And');
assert.equal(program.target.args[1].args[0].op, '∈');
assert.equal(program.target.args[1].args[0].args[1].leftClosed, false);
assert.equal(program.target.args[1].args[1].args[0].callee.name, 'f');
assert.deepEqual(program.commands.map(t => t.kind), ['Have', 'Cases']);
const [order, cases] = program.commands;
assert.equal(slice(base, order), 'have cnl3 : a ≤ b');
assert.equal(order.args[0].op, '≤');
assert.deepEqual(cases.names, ['cnl4', 'cnl5']);
assert.equal(cases.name, 'cnl2');
assert.equal(cases.args.length, 2);
const [forward, backward] = cases.args.map(x => x.commands);
for (const [k, commands] of [forward, backward].entries()) {
  assert.equal(cases.args[k].name, cases.names[k]);
  assert.equal(commands.at(-1).kind, 'Conclude');
  assert.equal(commands[0].kind, 'Let'); assert.equal(commands[0].name, 'g');
  const lambda = commands[0].args[1];
  assert.equal(lambda.kind, 'Lambda'); assert.equal(lambda.name, 'x');
  assert.equal(lambda.args[1].op, '-'); assert.equal(lambda.args[1].args[k].kind, 'Call');
  const choice = commands.find(t => t.kind === 'Choose');
  assert.equal(choice.names[0], 'c'); assert.equal(choice.names.length, 3);
  assert.equal(choice.args[0].kind, 'Exists');
  assert.equal(commands.find(t => t.args[0]?.kind === 'Implies').args[0].args[1].op, '=');
}
assert.equal(backward[3].args[0].args[0].annotation.name, 'ℝ');
assert.equal(forward[5].args[0].kind, 'And');
assert.equal(slice(base, forward[5].args[0].args[0].args[1]), '((f a) - y)');
validateSpans(base, program);

// Inert prose is ordered separately. Quoted delimiters and comment-looking
// substrings are data. Erasing a Hint never admits its contents as a fact.
assert.equal(program.prose.length,1);
const [hint] = program.prose;
assert.equal(hint.line,8); assert.equal(hint.before,0); assert.deepEqual(hint.scope,[]);
assert.equal(hint.raw,slice(base,hint.literal));
assert.equal(hint.value,JSON.parse(hint.raw));
assert.equal(semantic(program).prose[0].value,hint.value);
const noHint = parseLean(eraseProse(base));
assert.deepEqual(noHint.prose,[]);
assert.deepEqual(semanticLogic(program),semantic(noHint));
assert.notDeepEqual(semantic(program),semantic(noHint));
const custom = '"Quote \\"x\\" -- \\u03b1 \\x41 ∃ ℝ 🌐 \\\\y\\nnext\\tline"';
const customSource=edit(hint.raw,custom);
const withQuotes=parseLean(customSource);
assert.equal(withQuotes.prose[0].value,'Quote "x" -- α A ∃ ℝ 🌐 \\y\nnext\tline');
assert.deepEqual(semanticLogic(withQuotes),semanticLogic(program));
assert.equal(eraseProse(customSource),eraseProse(base));
const interior=edit('      let g', '      Hint "claim only -- have impossible : a > a"\n      let g');
assert.deepEqual(parseLean(interior).prose[1].scope,['cnl4']);
assert.equal(eraseProse(interior),eraseProse(base));
expectError(()=>parseLean(edit(hint.raw,'cnl1')), 'HintString');
expectError(()=>parseLean(edit(hint.raw,'"unclosed')), 'String');
expectError(()=>parseLean(edit(hint.raw,'"\\q"')), 'Escape');
expectError(()=>parseLean(edit(hint.raw,'"\\u12"')), 'Escape');
expectError(()=>parseLean(edit(hint.raw,'"ignored" have cnl99 : a = b')), 'Trailing');
expectError(()=>parseLean(edit('import ProseHint\n','')), 'HintImport');

// Real changes in expression structure must survive the parse.
const replaceOperand = parseLean(edit('((f x) - y)', '(y - (f x))'));
const changedDefinition = replaceOperand.commands[1].args[0].commands[0];
assert.deepEqual(semantic(changedDefinition), semantic(backward[0]));
assert.notDeepEqual(semantic(changedDefinition), semantic(forward[0]));
const changedRel = parseLean(edit('((g a) < 0)', '((g a) ≥ 17)'));
assert.equal(changedRel.commands[1].args[0].commands[1].args[0].op, '≥');
assert.equal(changedRel.commands[1].args[0].commands[1].args[0].args[1].value, '17');
assert.deepEqual(semantic(changedRel.commands[1].args[1]), semantic(cases.args[1]));
const renamed = parseLean(base.replace(/\by\b/g, 'height'));
assert.equal(renamed.binders[4].name, 'height');
assert.equal(renamed.target.args[1].args[1].args[1].name, 'height');
const editedGuard = parseLean(edit('(f a) < y', '(f a) ≠ y'));
assert.equal(editedGuard.binders.at(-1).args[0].args[0].args[0].op, '≠');
const alteredCases = parseLean(edit('cnl4 | cnl5', 'positive | negative'));
assert.deepEqual(alteredCases.commands[1].args.map(b => b.name), ['positive', 'negative']);
const changedWitness = parseLean(edit('⟨c, cnl12, cnl13⟩', '⟨c, interior, equation⟩'));
assert.deepEqual(changedWitness.commands[1].args[0].commands.find(c => c.kind === 'Choose').names,
  ['c', 'interior', 'equation']);
const changedDomain = parseLean(edit('Set.Ioo', 'Set.Ico'));
assert.equal(changedDomain.target.args[1].args[0].args[1].leftClosed, true);
assert.equal(changedDomain.target.args[1].args[0].args[1].rightClosed, false);

// Layout, grouping and harmless commentary can change without altering syntax.
const layout = base.replace('(a : ℝ) (b : ℝ)', '(a b : ℝ)\n    ')
  .replace('-- interval convention left open', '-- arbitrary hint ∃ false ≤ 9')
  .replace('    rcases', '    -- ignored comment\n    rcases').replaceAll('\n', '\r\n');
assert.deepEqual(semantic(parseLean(layout)), semantic(program));
validateSpans(layout, parseLean(layout));
assert.deepEqual(read('((f x) - (y + 3))'), read('f x - (y + 3)'));
assert.notDeepEqual(read('a - b - c'), read('a - (b - c)'));
assert.equal(read('a + b * c ^ d ^ e').args[1].args[1].args[1].op, '^');
assert.equal(read('a = b ∨ a > b ∧ b > c → a ≠ c').args[0].args[1].kind, 'And');
assert.equal(read('a = b → b = a → a = a').args[1].kind, 'Implies');
assert.equal(read('ContinuousOn (fun x : ℝ => x / 2) (Set.Ioc a b)').args[0].args[1].op, '/');
assert.equal(read('Continuous f').args[0].name, 'f');
assert.equal(read('(fun x => x * x) y').callee.kind, 'Lambda');
assert.equal(read('∃ c : ℝ, a < c ∧ c < b').args[1].kind, 'And');

// No acceptance by prefix, and no leakage of branch, lambda or existential names.
expectError(() => parseExpr('x < y < z'), 'Relation', [1, 7]);
expectError(() => parseExpr('Set.Icc x'), 'Arity');
expectError(() => parseExpr('ContinuousOn f Set.Icc a b'), 'Application');
expectError(() => parseExpr('ContinuousOn f (a + b)'), 'Role');
expectError(() => parseExpr('fun x : ℝ => x ∈ y'), 'Role');
expectError(() => parseExpr('∃ c : ℝ, c + 1'), 'Role');
expectError(() => parseExpr('x = (y + )'), 'Expression', [1, 10]);
expectError(() => parseExpr('x = 0, y = 0'), 'Trailing');
expectError(() => parseExpr('x = 0\n#eval 0'), 'Lexical', [2, 1]);
expectError(() => parseLean(edit('have cnl3 : a ≤ b', 'have cnl3 : c ≤ b')), 'Scope', [9, 17]);
expectError(() => parseLean(edit('(b : ℝ)', '(a : ℝ)')), 'Duplicate');
expectError(() => parseLean(edit('(f : ℝ → ℝ)', '(f : ℝ)')), 'Role');
expectError(() => parseLean(edit('(a : ℝ)', '(a : Nat)')), 'Scope');
expectError(() => parseLean(edit('rcases cnl2', 'rcases cnl1')), 'Cases');
expectError(() => parseLean(edit('cnl4 | cnl5', 'cnl4 | cnl4')), 'Duplicate');
expectError(() => parseLean(edit('cnl4 | cnl5', 'cnl4 | cnl5 | extra')), 'Trailing');
expectError(() => parseLean(base.slice(0, cases.args[1].start)), 'Cases');
expectError(() => parseLean(edit('    ·', '     ·')), 'Layout');
expectError(() => parseLean(edit('      have cnl6', '     have cnl6')), 'Layout');
expectError(() => parseLean(edit('      have cnl6', '      have leaked : x = a\n      have cnl6')), 'Scope');
expectError(() => parseLean(edit('      let g : ℝ → ℝ := fun x => (y - (f x))', '      have leaked : g a = c')), 'Scope');
expectError(() => parseLean(edit('⟨c, cnl12, cnl13⟩', '⟨c, cnl12, cnl12⟩')), 'Duplicate');
expectError(() => parseLean(edit('⟨c, cnl12, cnl13⟩', '⟨c, cnl12⟩')), 'Expected');
expectError(() => parseLean(edit('⟨c, cnl12, cnl13⟩ : (∃ c : ℝ, (c ∈ (Set.Ioo a b)) ∧ ((g c) = 0))',
  '⟨c, cnl12, cnl13⟩ : ∃ c : ℝ, c = a')), 'Choice');
expectError(() => parseLean(edit('      conclude', '      sorry')), 'Command');
expectError(() => parseLean(base + '    conclude\n'), 'Trailing');
expectError(() => parseLean(edit('set_option humanProof.auto false', 'set_option pp.all true')), 'Option');
expectError(() => parseLean(edit('    have cnl3', '\thave cnl3')), 'Lexical');
expectError(() => parseLean(edit('import HumanProof', 'import Mathlib')), 'Expected');
for (const name of ['Mixed', 'Reflexive', 'Sign', 'CalcMixed', 'CalcU08', 'U03Deferred', 'U03Auto', 'Bolzano']) {
  const text = fixture(name), ast = parseLean(text);
  validateSpans(text, ast);
  assert.deepEqual(parseLean(text), ast);
}
assert.deepEqual(parseLean(fixture('Mixed')).commands[0].args.map(t => t.op), ['=', '≤', '<']);
const nested = [
  'import HumanProof', 'open scoped HumanProof',
  'example (x y : ℝ) (outer : (x = y ∨ x < y) ∨ x > y) : x = x := by',
  '  declarative', '    rcases outer with lo | hi', '    ·',
  '      rcases lo with same | below', '      ·', '        have localFact : x = y',
  '        conclude', '      ·', '        have localFact : x < y', '        conclude',
  '    ·', '      have localFact : x > y', '      conclude'
].join('\n');
const nestedTree = parseLean(nested);
validateSpans(nested, nestedTree);
assert.deepEqual(nestedTree.commands[0].args[0].commands[0].names, ['same', 'below']);
expectError(() => parseLean(nested.replace('rcases lo', 'rcases hi')), 'Cases');
const {parse, compile} = require('../experiments/translate.cjs');
const proof = require('../proofs/U03.json'), definitions = require('../definitions/U03.json');
for (const baseReading of [true, false]) for (const contextual of [false, true]) {
  const options = {base: baseReading, contextual};
  const source = compile(parse(proof, definitions, options), options).lean;
  const parsed = parseLean(source);
  validateSpans(source, parsed);
  const branches = parsed.commands.find(c => c.kind === 'Cases').args;
  assert.equal(branches.length, 2);
  for (const branch of branches) {
    assert.equal(branch.commands.some(c => c.kind === 'Choose'), !baseReading);
    assert.equal(branch.commands.at(-1).kind, 'Conclude');
  }
}
console.log('PASS: Lean surface syntax, command layout, source ranges, precedence, role checks and branch isolation.');
