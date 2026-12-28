'use strict';
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const L=require('./language.cjs'),M=require('./map.cjs'),{align}=require('./build.cjs');
const text=fs.readFileSync(path.join(__dirname,'example.cnl'),'utf8');
const run=s=>M.compile(L.parse(s)).code;
const sample=run(text);
assert.equal(L.write(L.parse(text)),text);
assert.equal(sample,fs.readFileSync(path.join(__dirname,'example.lean'),'utf8'));
assert.equal(run(text.replace('k + k','k + k + 17')),sample.replace('k + k','k + k + 17'));
assert.match(run(text.replace('if `0 < k`, then','if `1 ≤ k`, then')),/∀ k : ℕ, 1 ≤ k → k < k \+ k/);
assert.match(run(text.replace('x < z','∃ m : ℕ, x < z ∧ z ≤ m')),/∃ m : ℕ, x < z ∧ z ≤ m/);
assert.match(run(text.replace('x < z','x ≤ z')),/x ≤ z/);
assert.equal(run(text.replace('doubling.','the sum.')),sample.replace('doubling.','the sum.'));
for(const change of [
 ['We have','Presume'], [' then ', ' so '], ['0 < k','sorry'], ['x < z','by admit'],
 ['x < z','True\naxiom injected : False'], ['x < z','unsafe'], ['Conclude.', 'Conclude.\nWe have `x = x`.'],
 ['Context.', 'Context.\nImport `Extra`.'], ['We must show','We have'], ['End.','']
])assert.throws(()=>run(text.replace(...change)),change[1]);
const raw={kind:'source',statementSteps:[{id:'a',text:'claim',cnl:'claim'}],steps:[{id:'b',text:'claim step',cnl:'claim step'}],
 insertions:[{id:'c',after:'b',text:'expanded',cnl:'expanded'}]};
const ed={atoms:{a:'Show `1 ≤ 2`.',b:'Have `1 < 2`.',c:'Have `1 ≠ 2`.'}};
const x=align(raw,ed,true),bare=align(raw,ed,false);
assert(x.code.includes('1 ≠ 2')&&!bare.code.includes('1 ≠ 2'));
const other={kind:'source',statementSteps:[{...raw.statementSteps[0],id:'k'}],steps:[{...raw.steps[0],id:'j'}],insertions:[]};
assert.equal(align(other,{atoms:{k:ed.atoms.a,j:ed.atoms.b}},false).code,bare.code);
for(const b of ['Explain.','Continue b.','Continue z.','Sorry.','Have `by trivial`.'])assert.throws(()=>align(raw,{atoms:{...ed.atoms,b}},true));
assert.throws(()=>align(raw,{atoms:{...ed.atoms,c:'Assume `(a : True)`.'}},true));
assert.throws(()=>align(raw,{atoms:{a:ed.atoms.a}},false));
console.log('PASS executable CNL file, binder/operator/numeral and wording changes, address independence, strict failures, editorial erasure.');
const scoped=run(text.replace('We have `x < z`.','When `h : x = 1`, show `x < z`.\nWe have `h2 : z = 2`.\nConclude.\nEnd proof.'));
assert.match(scoped,/claim step_3 : \(x = 1\) → \(x < z\) :=\n      intro h\n      have h2 : z = 2/);
assert.throws(()=>run(text.replace('We have `x < z`.','When `x < 1`, show `x < z`.')));
assert.throws(()=>run(text.replace('We have `x < z`.','When `h : x < 1`, show `x < z`.')));
assert.match(run(text.replace('x < z','true::demo = [true]')),/have step_3 : true::demo = /);
assert.match(run(text.replace('x < z','isSmall : x < z')),/have isSmall : x < z/);
