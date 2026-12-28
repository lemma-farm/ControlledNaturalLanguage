'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs'),vm=require('node:vm');
const A=require('../alignment.js'),C=require('../parser/corpus.js'),Calc=require('../parser/calc.js');
function step(text,ctx={}){
  const r=C.parseOne(text,ctx);
  assert(r.ast,JSON.stringify([text,r.diagnostic]));
  return r;
}
function goals(calc){
  return {goals:calc.edges.map(e=>e.obligation.goal),conclusion:calc.conclusion,requirements:calc.requirements};
}
const env={a:'Real',b:'Real',c:'Real',d:'Real'};
const target={kind:'UnrelatedTarget',name:'existing'};
const s=String.raw`$$a=b\le c<d$$`;
const result=step(s,{env,goal:target});
const fact=result.ast.calc;
assert.equal(fact.kind,'Have');
assert.equal(fact.status,'open');
assert.deepEqual(fact.edges.map(e=>e.op),['=','≤','<']);
assert.deepEqual(fact.edges.map(e=>s.slice(e.operatorSpan.start,e.operatorSpan.end)),['=','\\le','<']);
assert.deepEqual(fact.edges.map(e=>s.slice(e.span.start,e.span.end)),['a=b','b\\le c','c<d']);
assert(fact.edges.every(e=>e.obligation.status==='open'&&e.obligation.kind==='ProofObligation'));
assert.deepEqual(fact.conclusion.args.map(x=>x.name),['a','d']);
assert.equal(fact.conclusion.op,'<');assert.equal(fact.comparisonType,'Real');
assert.deepEqual(fact.requirements,[]);
assert.deepEqual(result.next.goal,target);assert.equal(result.next.facts.length,1);
assert.deepEqual(step(s,{env}).ast.calc.conclusion,fact.conclusion);
const unknown=step(s).ast.calc;
assert.equal(unknown.requirements[0].class,'OrderedType');
const reversed=step('$d>c≥b=a$.',{env}).ast.calc;
assert.equal(reversed.conclusion.op,'>');assert.deepEqual(reversed.conclusion.args.map(a=>a.name),['d','a']);
assert.equal(step('$a=b=c$.',{env}).ast.calc.conclusion.op,'=');
assert.equal(step('$A⊆B⊂C$.',{env:{A:'Set Nat',B:'Set Nat',C:'Set Nat'}}).ast.calc.conclusion.op,'⊂');
for(const invalid of ['$a<b>c$.','$a≤b≥c$.','$a≠b≠c$.','$x∈A⊆B$.']){
  const r=step(invalid);
  assert.equal(r.ast.calc.conclusion,null,invalid);
  assert.equal(r.ast.calc.diagnostic.code,'IncompatibleRelations',invalid);
  assert.deepEqual(r.next.facts,[]);assert.equal(r.ast.calc.edges.length,2);
}
const start=step('$$a=b$$',{env,goal:target});
const next=step('$$≤c$$',start.next);
const last=step('$$=d$$',next.next);
assert.equal(start.ast.calc.edges.length,1); // extending the prefix is persistent
assert.equal(last.ast.calc.edges.length,3);assert.equal(last.next.facts.length,1);
assert.equal(last.ast.calc.conclusion.op,'≤');
assert.deepEqual(last.next.goal,target);
assert.deepEqual(last.ast.calc.edges[1].leftSpan,start.ast.calc.edges[0].rightSpan);
assert.equal(last.ast.calc.edges[1].operatorSpan.atom,2);
const second=step('$$u=v=w$$',last.next);
assert.equal(second.next.facts.length,2);
assert.equal(second.ast.calc.edges.length,2);
const orphan=step('$$=d$$');
assert.equal(orphan.ast.calc.diagnostic.code,'MissingCalculation');
assert.equal(orphan.ast.calc.conclusion,null);
assert.equal(orphan.status,'contextual');
const gap=C.parseOne('Unrecognized prose.',start.next);
assert.equal(gap.status,'unsupported');
assert.equal(step('$$=d$$',gap.next).ast.calc.conclusion,null);
const separated=step('Assume $a>0$.',start.next);
assert.equal(step('$$=d$$',separated.next).ast.calc.conclusion,null);
const set=step('$$A=B$$',{env:{A:'Set Real',B:'Set Real',x:'Real'}});
const conflict=step('$$≤x$$',set.next);
assert.equal(conflict.ast.calc.diagnostic.code,'IncompatibleTypes');
assert.equal(conflict.ast.calc.conclusion,null);
assert.equal(conflict.next.facts.length,0);
const internal=String.raw`$$a=b\quad\text{(by continuity of } F\text{)}\le c\text{(by uniform convergence)}<d$$`;
const annotated=step(internal,{env}).ast.calc;
assert.deepEqual(annotated.edges.map(e=>e.hints.map(h=>h.display)),[['(by continuity of $F$)'],['(by uniform convergence)'],[]]);
assert.deepEqual(goals(annotated),goals(fact));
const prose=step('$a=b≤c<d$ (by continuity of $F$).',{env}).ast.calc;
assert.deepEqual(prose.edges.map(e=>e.hints.length),[0,0,1]);
assert.deepEqual(goals(prose),goals(fact));
assert.equal(Calc.prepare('$a=(b+c)d$').hints.length,0);
assert.equal(Calc.prepare('$a=(by+1)$').hints.length,0);
assert.equal(Calc.prepare('$a=b$ (a claim).').hints.length,0);
assert.equal(Calc.prepare('$a=b$ (by a lemma (part two)).').hints.length,1);
assert.equal(Calc.prepare('$a=b$ (by an unfinished note').hints.length,0);
const doc=A.prepare(require('../proofs/U08.json'));
for(const mode of ['cnl','expandedCnl']){
  const records=C.analyze(doc,require('../definitions/U08.json'),require('../vocabulary.json'),mode);
  const x=records.get('36').ast.calc;
  assert.deepEqual(x.edges.map(e=>e.op),['=','=','≤','≤']);
  assert.equal(x.conclusion.op,'≤');
  const complete=records.get('57').ast.calc;
  assert.deepEqual(complete.edges.map(e=>e.op),['=','=','=','=','=']);
  assert.deepEqual(complete.edges.map(e=>e.hints.map(h=>h.display)),
    [[],['(by continuity of $F$)'],['(by uniform convergence)'],[],[]]);
  let ctx=records.get('54').before;
  for(const id of ['54','55','56','57']){
    const text=doc.byId.get(id).cnl;
    const r=records.get(id);
    for(const h of r.ast.hints)assert.equal(text.slice(h.start,h.end),h.wording);
    let bare=text;
    for(const h of r.ast.hints.slice().reverse())bare=bare.slice(0,h.start)+bare.slice(h.end);
    const plain=step(bare,ctx);
    assert.deepEqual(goals(plain.ast.calc),goals(r.ast.calc),id);
    ctx=plain.next;
  }
}
const browser=vm.createContext({});
vm.runInContext(fs.readFileSync(require.resolve('../parser/calc.js'),'utf8'),browser);
assert.equal(vm.runInContext('ProofCalc.compose("≤","<")',browser),'<');
console.log('Calculation endpoints, obligations, type checks, source spans, U08 hints and erasure passed.');
