'use strict';
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const {root,lower,replay,readChain}=require('./analytic.cjs');
const source=require(path.join(root,'proofs/U08.json')),defs=require(path.join(root,'definitions/U08.json'));
const context=require('./context.json'),group=readChain(source,defs);
const clauses=group.clauses.map(r=>r.cnl);
const generate=(texts,signature=context)=>lower(replay(texts,group.before),signature);
const base=generate(clauses);
assert.deepEqual(base,lower(group.calc,context));
assert.equal(base.lean,fs.readFileSync(path.join(__dirname,'Picard.lean'),'utf8'));
assert.equal(base.terms.length,6);
assert.equal(base.obligations.length,18);
assert.equal(base.lean.match(/^      .* = .*$/gm).length,5);
assert.doesNotMatch(base.lean,/\b(sorry|axiom|admit|t[0-5])\b/);
assert.match(base.lean,/F \(t, \(u n t\)\)/);
assert.match(base.lean,/IntervalIntegrable .+ volume 0 x/);
assert.match(base.lean,/TendstoUniformlyOn .+Set\.uIcc 0 x/);
assert.match(base.lean,/limUnder atTop \(fun n : ℕ => \(u \(n \+ 1\) x\)\)/);
// Renumber every display and expansion address, including anchors.
const arbitrary=structuredClone(source);
for(const row of [...arbitrary.steps,...arbitrary.statementSteps,...arbitrary.insertions]){
 row.id='opaque'+row.id;if(row.after)row.after='opaque'+row.after;
}
assert.deepEqual(lower(readChain(arbitrary,defs).calc,context),base);
const bare=group.clauses.map(({cnl,tree})=>{
 for(const h of tree.hints.slice().reverse())cnl=cnl.slice(0,h.start)+cnl.slice(h.end);
 return cnl;
});
assert.deepEqual(generate(bare),base);
const mutate=(pattern,replacement)=>generate(clauses.map(s=>s.replaceAll(pattern,replacement)));
const shifted=mutate('n+1','n+2');
assert.equal(shifted.lean,base.lean.replaceAll('n + 1','n + 2'));
assert.notEqual(shifted.lean,base.lean);
const shiftedRange=mutate('\\int_0','\\int_1');
assert.match(shiftedRange.lean,/∫ t in 1\.\.x,/);
assert.match(shiftedRange.lean,/Set\.uIcc 1 x/);
assert.doesNotMatch(shiftedRange.lean,/volume 0 x/);
const renamed=generate(clauses.map(s=>s.replaceAll('n\\to','k\\to').replaceAll('f_n','f_k').replaceAll('f_{n+','f_{k+')));
assert.match(renamed.lean,/fun k : ℕ => \(u \(k \+ 1\) x\)/);
assert.doesNotMatch(renamed.lean,/fun n : ℕ/);
assert.throws(()=>mutate('f_n','f_m'),/Unbound or mistyped variable/);
assert.throws(()=>mutate('f_{n+1}','f_{t+1}'),/Unbound or mistyped variable/);
assert.throws(()=>mutate('n\\to','x\\to'),/Binder collision/);
assert.throws(()=>mutate('n\\to\\infty','n\\to0'),/Only sequential limits|Malformed calculation/);
assert.throws(()=>mutate('f_n','g_n'),/Unknown indexed function/);
assert.throws(()=>generate(clauses,{...context,field:'F\n#eval 0'}),/Invalid Lean identifier/);
const damaged=structuredClone(group.calc);
damaged.edges[0].obligation.goal.args[0].args[1].args[1].args[0].name='s';
assert.throws(()=>lower(damaged,context),/Differential disagrees|Incorrect calculation conclusion/);
const unrelated=structuredClone(group.calc);unrelated.edges[0].op='<';
assert.throws(()=>lower(unrelated,context),/Only equality links/);
if(process.argv[2])fs.writeFileSync(process.argv[2],shifted.lean);
console.log('PASS: Picard AST, source and fixture agree. Verified address independence, hint erasure, index and bound changes, renaming, scope, sort, differential, operators and malformed inputs.');
const recorded=require('./checked.json');
const {createHash}=require('node:crypto');
for(const [name,artifact] of [['Picard',base],['PicardShift',shifted]]){
 const check=recorded.checks[name];
 assert.equal(createHash('sha256').update(artifact.lean).digest('hex'),check.sha256);
 assert.deepEqual(check.errors,['unsolved goals']);assert.equal(check.exitCode,1);
 assert.equal(check.proved,false);
 assert.deepEqual(check.obligations.map(o=>o.label),
  [...artifact.obligations.map(o=>o.label),...artifact.terms.slice(1).map((_,i)=>'calc.step'+(i+1)),'conclusion']);
}
assert.match(recorded.checks.Picard.obligations.at(-2).target,/u \(n \+ 1\) x/);
assert.match(recorded.checks.PicardShift.obligations.at(-2).target,/u \(n \+ 2\) x/);
console.log('PASS: generated sources match both remotely checked SHA-256 digests and the recorded obligation order.');
