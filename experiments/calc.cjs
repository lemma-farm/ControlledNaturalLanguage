'use strict';
const fs = require('node:fs'), assert = require('node:assert/strict');
const A = require('../alignment.js');
const C = require('../parser/corpus.js');
const dir = __dirname + '/';
const put = (name, data) => fs.writeFileSync(dir + name, data);
const doc = A.prepare(require('../proofs/U08.json'));
const records = C.analyze(doc,require('../definitions/U08.json'),
  require('../vocabulary.json'),'expandedCnl');
const goals = calc => ({edges:calc.edges.map(e=>e.obligation.goal), conclusion:calc.conclusion, requirements:calc.requirements});
const statements = [];
let bareContext = records.get('54').before;
let erased;
for (const id of ['54','55','56','57']) {
  const {ast} = records.get(id);
  const source = doc.byId.get(id).cnl;
  let bare = source;
  for (const h of ast.hints.slice().reverse()) {
    assert.equal(source.slice(h.start,h.end),h.wording);
    bare = bare.slice(0,h.start) + bare.slice(h.end);
  }
  statements.push({id,source,bare});
  const plain = C.parseOne(bare,bareContext);
  erased = plain.ast.calc;
  assert.deepEqual(goals(erased),goals(ast.calc));
  assert(erased.edges.every(e=>e.hints.length===0));
  bareContext = plain.next;
}
const sourceCalc = records.get('57').ast.calc;
const hints = sourceCalc.edges.flatMap((e,i)=>e.hints.map(h=>({edge:i+1,payload:h.payload})));
assert.deepEqual(hints.map(h=>[h.edge,h.payload.resolution]),[[2,'local-reference'],[3,'candidate']]);
assert.equal(hints[0].payload.property,'ContinuousOn');
assert.equal(hints[1].payload.pattern,'UniformConvergence');
const env = {a:'Real',b:'Real',c:'Real',d:'Real',u:'Real',v:'Real'};
const target = C.parseOne('$$u=v$$',{env}).ast.calc.conclusion;
const mixedText = '$$a=b\\le c<d$$';
const mixed = C.parseOne(mixedText,{env,goal:target});
assert.deepEqual(mixed.next.goal,target);
assert.equal(mixed.ast.calc.comparisonType,'Real');
assert.deepEqual(mixed.ast.calc.requirements,[]);
function render(calc,abstract) {
  const terms = new Map(), bindings = {};
  const name = term => {
    if (!abstract) {
      assert.equal(term.kind,'Variable');
      assert(['a','b','c','d'].includes(term.name));
      return term.name;
    }
    const key = JSON.stringify(term);
    if (!terms.has(key)) {
      const t = 't'+terms.size;
      terms.set(key,t);
      bindings[t] = term;
    }
    return terms.get(key);
  };
  const endpoints = calc.edges.map((e,i)=>{
    const g=e.obligation.goal;
    assert.equal(e.obligation.status,'open');
    assert.equal(g.op,e.op);
    assert(['=','≤','<'].includes(g.op));
    if(i>0) assert.deepEqual(g.args[0],calc.edges[i-1].obligation.goal.args[1]);
    return [name(g.args[0]),g.op,name(g.args[1])].join(' ');
  });
  const result = [name(calc.conclusion.args[0]),calc.conclusion.op,name(calc.conclusion.args[1])].join(' ');
  const names = abstract ? [...terms.values()] : ['a','b','c','d'];
  const goal = [target.args[0].name,target.op,target.args[1].name].join(' ');
  assert.equal(goal,'u = v');
  const lean = ['import HumanProof','open scoped HumanProof','set_option humanProof.auto false',
    abstract ? '-- U08.54–57. Each whole expression is a real parameter. No integral or limit semantics are assumed.'
       : '-- Generated from the mixed real calculation. The external target is intentionally independent.',
    'example ('+names.join(' ')+' u v : ℝ) : '+goal+' := by','  declarative','    calc',
    ...endpoints.map(e=>'      '+e),'    conclude',''].join('\n');
  return {bindings,endpoints,result,goal,lean};
}
const projected = render(sourceCalc,true);
assert.deepEqual(projected,render(erased,true));
assert.equal(projected.result,'t0 = t5');
const real = render(mixed.ast.calc,false);
assert.equal(real.result,'a < d');
put('CalcMixed.lean',real.lean);
put('CalcU08.lean',projected.lean);
put('calc-trace.json',JSON.stringify({CalcMixed:{source:mixedText,...real},CalcU08:{statements,hints,
  erasure:'Each prefix has the same obligations, conclusion and type requirements. Generated Lean is identical.',
  abstraction:'Distinct entire endpoints become real variables. This checks chain structure only.',
  ...projected}},null,2)+'\n');
console.log('Mixed real chain and U08.54–57 emitted. Two structured hints erased without changing any goals or generated Lean.');
