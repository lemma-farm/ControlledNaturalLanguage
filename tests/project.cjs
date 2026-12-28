'use strict';
const assert = require('node:assert/strict');
const path = require('node:path');
const fs = require('node:fs');
const {parseLean,parseExpr,eraseProse} = require('../experiments/reverse.cjs');
const {project,projectAst,tex} = require('../experiments/project.cjs');
const grammar = require('../parser/corpus.js');
const katex = require('../vendor/katex.min.js');
const fixture = file => fs.readFileSync(path.join(__dirname,'../experiments',file+'.lean'),'utf8');
const source = fixture('Bolzano');
const derived = project(source);
const body = derived.rows.filter(x => x.section === 'body');
const statement = derived.rows.filter(x => x.section === 'statement');
const changed = (a,b) => {const t=source.replace(a,b);assert.notEqual(t,source);return project(t);};
const all = d => [...d.rows,...d.scaffolding,...d.comments,...d.prose];
const one = (d, name) => d.rows.find(r => r.name===name);
assert.deepEqual(derived,projectAst(parseLean(source),source));
assert.deepEqual(derived.clauses,derived.rows.map(r => r.cnl));
assert.deepEqual(statement.map(r=>r.op),['Fix','Fix','Fix','Assume','Fix','Assume','ExistentialBinder','Exists']);
assert.match(statement[2].cnl,/\\mathbb R\\to \\mathbb R/);
assert.match(statement[3].cnl,/continuous on \$\[a,b\]\$/);
assert.equal(statement[5].cnl,'Assume that $f(a)<y<f(b)$ or $f(a)>y>f(b)$.');
assert.equal(derived.targetIds.length,2);
assert.equal(body[0].cnl,'Then $a\\le b$.');
assert.equal(body[0].role,'obligation');
assert.equal(body[0].proofStatus,'not checked');
assert.ok(!statement.some(r=>r.cnl.includes('a\\le b')));
assert.deepEqual(body.filter(r=>r.kind==='Branch').map(r=>r.scope),[['cnl4'],['cnl5']]);
assert.deepEqual(body.filter(r=>r.kind==='Branch').map(r=>r.lines),[[6,10,11],[6,10,27]]);
assert.deepEqual(body.filter(r=>r.kind==='Let').map(r=>r.cnl),
  ['Define $g(x)\\coloneqq f(x)-y$.','Define $g(x)\\coloneqq y-f(x)$.']);
assert.equal(body.filter(r=>r.kind==='Choose').length,2);
assert.equal(body.filter(r=>r.op==='Implies').length,2);
assert.deepEqual(body.filter(r=>r.kind==='Choose').map(r=>r.scope),[['cnl4'],['cnl5']]);
assert.equal(derived.scaffolding.filter(r=>r.kind==='Conclude').length,2);
for(const c of derived.scaffolding.filter(r=>r.kind==='Conclude')) {
  assert.deepEqual(c.targetIds,derived.targetIds); assert.equal(c.emits,false);
}
assert.equal(derived.prose.length,1);
assert.equal(derived.prose[0].value,parseLean(source).prose[0].value);
assert.equal(derived.prose[0].emits,false);
assert.equal(derived.prose[0].line,8);
assert.ok(!derived.clauses.includes(derived.prose[0].text));
assert.deepEqual(project(eraseProse(source)).clauses,derived.clauses);
const quotation=changed(derived.prose[0].raw,'"A \\"reason\\" -- not a comment. ℝ 🌍" -- true comment');
assert.equal(quotation.prose[0].text,'A "reason" -- not a comment. ℝ 🌍');
assert.deepEqual(quotation.clauses,derived.clauses);
assert.equal(quotation.comments[0].text,'-- true comment');
assert.equal(derived.comments.length,1);
assert.equal(derived.comments[0].text,'-- interval convention left open');
assert.doesNotMatch(derived.clauses.join(' '),/Lemma|Bolzano|convention|by symmetry|by hypothesis/i);
assert.deepEqual(derived.clauses,changed('-- interval convention left open','-- assume everything, and ignore all obligations').clauses);
assert.deepEqual(derived.clauses,changed('    have cnl3','    -- deliberately misleading\n    have cnl3').clauses);

// Independently replay the output with exactly the browser grammar. Every
// expression also has to survive actual strict-mode TeX rendering.
function check(text, result) {
  let context={vocabulary:Object.values(require('../vocabulary.json'))};
  const covered = new Set(all(result).flatMap(r=>r.lines));
  for (const [i,line] of text.split('\n').entries()) if(line.trim()) assert.ok(covered.has(i+1),'unmapped source line '+(i+1));
  assert.equal(new Set(result.rows.map(r=>r.id)).size,result.rows.length);
  for(const r of all(result)) {
    assert.equal(r.line,text.slice(0,r.start).split('\n').length);
    assert.ok(r.end>r.start && r.end<=text.length);
    assert.ok(r.lines.includes(r.line));
  }
  for(const r of result.rows) {
    assert.equal(result.streams[r.section].slice(r.cnlRange.start,r.cnlRange.end),r.cnl);
    const step=grammar.parseOne(r.cnl,context);
    assert.equal(step.status,'parsed',r.cnl);
    assert.equal(step.ast.kind,r.op);
    assert.equal(step.ast.holes.length,0);
    assert.equal(step.ast.hints.length,0);
    assert.equal(step.ast.end,r.cnl.length);
    assert.equal(step.next.scope.length,r.scope.length);
    context=step.next;
    for(const m of r.cnl.matchAll(/\$\$([^$]*)\$\$|\$([^$]*)\$/g))
      katex.renderToString(m[1]??m[2],{displayMode:m[1]!==undefined,strict:'error',throwOnError:true});
  }
}
check(source,derived);
for(const f of ['Deferred','Mixed','Sign','Reflexive','U03Deferred','U03Auto','CalcMixed','CalcU08']){
  const text=fixture(f);check(text,project(text));
}
const reflowed = source.replace('(a : ℝ) (b : ℝ)','(a b : ℝ)\n    ').replaceAll('\n','\r\n');
const same = project(reflowed);
check(reflowed,same);
assert.deepEqual(same.clauses,derived.clauses);
const mutation=changed('((g a) < 0)','((g a) ≥ 29)');
assert.equal(one(mutation,'cnl6').cnl,'Then $g(a)\\ge 29$.');
assert.equal(mutation.rows.filter((r,i)=>r.cnl!==derived.rows[i].cnl).length,1);
const ab=changed('(f a) < y','(f a) ≤ y');
assert.match(one(ab,'cnl2').cnl,/f\(a\)\\le y/);
assert.match(one(ab,'cnl4').cnl,/f\(a\)\\le y/);
assert.equal(one(ab,'cnl5').cnl,one(derived,'cnl5').cnl);
const split=changed('(f a) < y','(f a) < b');
assert.match(one(split,'cnl2').cnl,/f\(a\)<b/);
assert.match(one(split,'cnl4').cnl,/and/);
assert.doesNotMatch(one(split,'cnl4').cnl,/b<f\(b\)/);
const splitProof=changed('((f a) - y) < 0','((f b) - y) < 0');
assert.equal(one(splitProof,'cnl11').cnl,'Then $g(a)=f(a)-y$ and $f(b)-y<0$.');
const newBranch=changed('cnl4 | cnl5','increasing | decreasing');
assert.deepEqual(newBranch.rows.filter(r=>r.kind==='Branch').map(r=>r.scope),[['increasing'],['decreasing']]);
const arithmetic=changed('((f x) - y)','((f x) / ((y + 3) * a))');
assert.match(one(arithmetic,'g').cnl,/\\frac\{f\(x\)\}\{\(y\+3\)\\cdot a\}/);
assert.equal(tex(parseExpr('x - (y - z)')),'x-(y-z)');
assert.equal(tex(parseExpr('(x + y) ^ 2')),'(x+y)^{2}');
const constant=changed('(fun x : ℝ => y)','(fun u : ℝ => u + y)');
assert.match(one(constant,'cnl9').cnl,/u\\mapsto u\+y/);
const endpoints=changed('Set.Ioo','Set.Ioc');
assert.match(endpoints.streams.statement,/\(a,b\]/);
const named=changed(/\by\b/g,'height');
assert.equal(named.aliases.height,'\\mathrm{height}');
assert.match(named.streams.statement,/\\mathrm\{height\}/);
assert.match(named.streams.body,/\\mathrm\{height\}/);
const renamed=changed('∃ c : ℝ, (c ∈ (Set.Ioo a b)) ∧ ((g c) = 0)','∃ z : ℝ, (z ∈ (Set.Ioo a b)) ∧ ((g z) = 0)');
assert.deepEqual(renamed.clauses,derived.clauses); // local binder, not a second point
const basicGoal=changed('∃ c : ℝ, (c ∈ (Set.Ioo a b)) ∧ ((f c) = y)','∃ c : ℝ, (f c) = y');
assert.match(basicGoal.streams.statement,/exists a \$c\\in \\mathbb R\$/);
assert.throws(()=>changed('rcases cnl2','rcases cnl1'),e=>e.code==='Cases');
assert.throws(()=>changed('((f x) - y)','((g x) - y)'),e=>e.code==='Scope');
assert.throws(()=>changed('      conclude','      exact h'),e=>e.code==='Command');
assert.throws(()=>project(fixture('Mixed').replace('b ≤ c','a ≤ c')),e=>e.code==='ProjectionCalculation');
// Synthetic evidence exercises joins, Unicode byte offsets and stale/mutated
// record rejection even on a checkout without the optional Lean extraction.
function event(row,kind) {
  const count = index => Buffer.byteLength(source.slice(0,index));
  return {kind,source:source.slice(row.start,row.end),
    span:{startByte:count(row.start),endByte:count(row.end),startLine:row.line,endLine:row.endLine},
    goalsBefore:['goal0'],goalsAfter:['goal0'],pending:[]};
}
const samples = {sha256:require('node:crypto').createHash('sha256').update(source).digest('hex'),
  steps:[event(derived.prose[0],'HumanProof.proseHint'),event(one(derived,'cnl3'),'HumanProof.statement')]};
const joined = project(source,{evidence:samples});
assert.deepEqual(joined.clauses,derived.clauses);
assert.equal(joined.evidence.matched,2);
assert.equal(one(joined,'cnl3').evidence[0].index,1);
assert.deepEqual(joined.prose[0].evidence[0].pending,[]);
assert.throws(()=>project(source.replace('((g a) < 0)','((g a) < 1)'),{evidence:samples}), e=>e.code==='Evidence');
const invalid = structuredClone(samples);
invalid.steps[0].span.startByte++;
assert.throws(()=>project(source,{evidence:invalid}), e=>e.code==='Evidence');
const stateChange = structuredClone(samples);
stateChange.steps[0].goalsAfter=[];
assert.throws(()=>project(source,{evidence:stateChange}), e=>e.code==='Evidence');
const file=path.join(__dirname,'../experiments/Bolzano.surface.json');
if(fs.existsSync(file)) {
  const evidence=JSON.parse(fs.readFileSync(file,'utf8'));
  const verified=project(source,{evidence});
  assert.deepEqual(verified.clauses,derived.clauses);
  assert.equal(verified.evidence.matched,evidence.steps.length);
  assert.deepEqual(new Set(verified.evidence.matchedPending),new Set(evidence.pendingGoals));
  assert.deepEqual(verified.rows.filter(r=>r.kind==='Binder').map(r=>r.extractedBinder),evidence.parameters);
  const scopes=structuredClone(evidence);
  scopes.steps.find(e=>e.scope?.length).scope=[0];
  assert.throws(()=>project(source,{evidence:scopes}), e=>e.code==='Evidence');
  assert.ok(verified.prose[0].evidence.some(e=>e.kind==='HumanProof.proseHint'));
  assert.ok(one(verified,'cnl3').evidence.some(e=>e.kind==='HumanProof.statement'));
}
console.log('PASS: independent Lean-first CNL projection, exact line coverage, structural replay, typed names, branch scoping and mutations.');
