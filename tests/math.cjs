'use strict';
// Run with node tests/math.cjs. No npm dependencies or network are needed.
const assert=require('node:assert/strict');
const fs=require('node:fs');
const path=require('node:path');
const vm=require('node:vm');
const {parse}=require('../parser/math.js');
const real={a:'Real',b:'Real',y:'Real',f:'Real → Real',g:'Real → Real'};
function rejects(s,code,at,env={}){
  assert.throws(()=>parse(s,env,31),e=>e.code===code&&e.offset===31+at,
    'expected '+code+' at '+at+' in '+s);
}
function spans(n,start,end) {
  assert(n.start>=start&&n.end<=end&&n.start<n.end,n.kind+' has bad source span');
  assert.equal(typeof n.type,'string');
  for(const a of n.args||[])spans(a,n.start,n.end);
  for(const k of ['callee','lower','upper'])if(n[k])spans(n[k],n.start,n.end);
}
// Run exactly the same file as a browser script without a Node global.
const browser=vm.createContext({});
vm.runInContext(fs.readFileSync(require.resolve('../parser/math.js'),'utf8'),browser);
assert.equal(vm.runInContext('ProofMath.parse("2+3").type',browser),'Nat');

let pilots=0;
function visit(x,env){
  if(typeof x==='string'){
    for(const m of x.matchAll(/\$\$([\s\S]*?)\$\$|\$([^$]+)\$/g)){
      const s=m[1]??m[2], offset=m.index+(m[1]?2:1);
      const n=parse(s,env,offset);
      spans(n,offset,offset+s.length);
      assert.deepEqual(parse(s,env,offset),n);
      pilots++;
    }
  }else if(x&&typeof x==='object') Object.values(x).forEach(a=>visit(a,env));
}
for(const id of ['U01','U03']){
  for(const folder of ['proofs','definitions']){
    const data=JSON.parse(fs.readFileSync(path.resolve(__dirname,'..',folder,id+'.json')));
    visit(data,id==='U03'?real:{m:'Int',n:'Int',j:'Int',k:'Int'});
  }
}
assert(pilots>80);
const decl=parse('f \\colon [a,b] \\to \\mathbb R');
assert.equal(decl.kind,'Declaration');
assert.equal(decl.name,'f');
assert.equal(decl.bindingType,'Real → Real');
assert.equal(decl.args[1].kind,'Interval');
assert(decl.args[1].leftClosed&&decl.args[1].rightClosed);
assert.equal(decl.args[2].name,'ℝ');
const member=parse('c ∈ (a,b)',real);
assert.equal(member.kind,'Relation');
assert.equal(member.op,'∈');
assert.equal(member.args[0].type,'Real');
assert.equal(member.args[1].leftClosed,false);
const fn=parse('g(x) := f(x)-y',real);
assert.equal(fn.kind,'Definition');
assert.equal(fn.bindingType,'Real → Real');
assert.equal(fn.args[1].args[0].callee.name,'f');
const renamed=parse('h(t) := y-f(t)',real);
assert.equal(renamed.name,'h');
assert.equal(renamed.bindingType,'Real → Real');
assert.equal(renamed.args[1].args[1].args[0].name,'t');
assert.equal(parse('x ↦ x+1',{x:'Real'}).type,'Real → Real');
assert.deepEqual(parse('g(a)=f(a)-y<0',real).ops,['=','<']);
assert.deepEqual(parse('h(z)≥w>r(t)').ops,['≥','>']);
const n=parse('2a+3b^2',real,40);
assert.equal(n.op,'+');
assert.equal(n.args[1].op,'*');
assert.equal(n.args[1].args[1].kind,'Power');
assert.equal(n.args[1].args[1].start,44);
assert.equal(n.end,47);
assert.equal(parse('a/(b+2)',real).args[1].kind,'Group');
assert.equal(parse('-x^2').args[0].kind,'Power');
assert.equal(parse('\\frac{a}{b}',real).op,'/');
assert.equal(parse('\\sqrt{12}').type,'Real');
assert.equal(parse('\\sum_{i=1}^{n} i^2').kind,'Aggregate');
assert.equal(parse('x \\in \\{1,2,3\\}').args[1].type,'Set Nat');
assert.equal(parse('\\{x\\in\\mathbb R: x>0\\}').kind,'SetBuilder');
assert.equal(parse('(a,b,c)').kind,'Tuple');
assert.equal(parse('F(a,b)',{...real,F:'Real × Real → Nat'}).type,'Nat');
assert.equal(parse('x∈(a,b]').args[1].rightClosed,true);
assert.equal(parse('2|x|').args[1].op,'abs');
assert.equal(parse('\\lfloor x\\rfloor').type,'Int');
assert.equal(parse('\\mathbb{R}\\cap A').type,'Set Real');
assert.equal(parse('x\\equiv1\\pmod p').kind,'Congruence');
const scoped=parse('\\forall x\\in\\mathbb R, x>0 ⇒ x+1>0',{x:'Prop'});
assert.equal(scoped.bindingType,'Real');
assert.equal(scoped.args[1].args[0].args[0].type,'Real');
assert.equal(parse('foo+1',{foo:'Real'}).type,'Real');
assert.equal(parse('α+2').args[0].type,'Unknown');
assert.equal(parse('𝑥+1',{},10).args[0].end,12);
rejects('','SYNTAX',0);
rejects('a<','SYNTAX',2);
rejects('f(,x)','SYNTAX',2);
rejects('x==y','SYNTAX',2);
rejects('x+*5','SYNTAX',2);
rejects('[a,b','SYNTAX',4);
rejects('g(x) :=','SYNTAX',7);
rejects('g(x,x):=x','SYNTAX',0);
rejects('\\frac{x}','SYNTAX',8);
rejects('x^2^3','AMBIGUOUS',3);
rejects('2 3','AMBIGUOUS',2);
rejects('x \\mystery{a}','UNSUPPORTED',2);
rejects('x+1','TYPE',0,{x:'Prop'});
rejects('a∈2','TYPE',2);
rejects('p∈ℝ','TYPE',0,{p:'Prop'});
rejects('f(a,b)','TYPE',4,real);
rejects('f(p)','TYPE',2,{...real,p:'Prop'});
rejects('a(b)','TYPE',0,real);
rejects('g(x):=x>0','TYPE',6,real);
rejects('p<1','TYPE',0,{p:'Prop'});
rejects('a∧b','TYPE',0,real);
rejects('𝑥+?','SYNTAX',3);
console.log('Math parser checks passed, including '+pilots+' pilot formula occurrences.');
const ode={I:'Set Real',J:'Set Real',f:'Real → Real',g:'Real → Real',
  F:'Real × Real → Real',L:'Real',M:'Real',C:'Real',h:'Real',t:'Real'};
const picard=require('../proofs/U08.json');
let odeCount=0;
for(const step of [...picard.statementSteps,...picard.steps,...picard.insertions]){
  for(const m of step.cnl.matchAll(/\$\$([\s\S]*?)\$\$|\$([^$]+)\$/g)){
    const source=m[1]??m[2];
    // These are continuations of a previous display, not expressions in isolation.
    if(/^\s*(=|\\leq)/.test(source))continue;
    const tree=parse(source,ode);
    spans(tree,0,source.length);
    odeCount++;
  }
}
assert(odeCount>100);
assert.equal(parse('f([a,b])\\subset I',ode).args[0].kind,'Image');
assert.equal(parse('F\\colon I\\times J\\to\\mathbb R',ode).bindingType,'Real × Real → Real');
assert.equal(parse('I^\\circ',ode).kind,'Interior');
assert.equal(parse('f-g',ode).type,'Real → Real');
assert.equal(parse('\\{x\\in\\mathbb R:x>0\\}').type,'Set Real');
assert.equal(parse('\\tag{1.2} x=1 \\text{and} y=2 .').label,'1.2');
assert.equal(parse('x>0 \\text{for all } x\\in\\mathbb R').binders[0].bindingType,'Real');
rejects('f+1','TYPE',2,ode);
rejects('x,','SYNTAX',2);
rejects('x^\\circ','TYPE',0,{x:'Nat'});
rejects('\\text{an arbitrary argument}','UNSUPPORTED',0);
console.log('Parsed '+odeCount+' independent U08 controlled math occurrences.');
const undeclaredPair=parse('F:I\\times J\\to\\mathbb R');
assert.equal(undeclaredPair.bindingType,'Unknown × Unknown → Real');
assert.equal(parse('F(t,f_k(t))',{F:undeclaredPair.bindingType}).type,'Real');
assert.throws(()=>parse('\\sqrt '.repeat(400)+'x'),e=>e.code==='LIMIT');
