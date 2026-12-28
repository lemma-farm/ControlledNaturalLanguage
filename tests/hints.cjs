'use strict';
const assert=require('node:assert/strict'),A=require('../alignment.js'),C=require('../parser/corpus.js');
const doc=A.prepare(require('../proofs/U08.json'));
for(const mode of ['cnl','expandedCnl']){
 const records=C.analyze(doc,require('../definitions/U08.json'),require('../vocabulary.json'),mode);
 const edges=records.get('57').ast.calc.edges;
 const [p,m]=[edges[1],edges[2]].map(e=>e.hints[0].payload);
 assert.equal(p.property,'ContinuousOn');assert.equal(p.subject.name,'F');
 assert.equal(p.subject.type,'Real × Real → Real');assert.equal(p.resolution,'local-reference');
 assert.equal(p.domain.op,'×');assert.deepEqual(p.domain.args.map(a=>a.name),['I','J']);
 assert.equal(m.pattern,'UniformConvergence');assert.equal(m.resolution,'candidate');
 assert.equal(m.slots.family.callee.name,'F');assert.equal(m.slots.family.args[1].callee.name,'f_n');
 assert.equal(m.slots.domain.kind,'ConditionalDomain');assert.equal(m.slots.limit.args[1].callee.name,'f');
 for(const [id,payload] of [['55',p],['56',m]]){
   const h=records.get(id).ast.hints[0];
   assert.equal(h.wording,payload.raw);assert.equal(doc.byId.get(id).cnl.slice(h.start,h.end),payload.raw);
 }
 const clause=doc.byId.get('56').cnl.replace('uniform convergence','a strange  lemma of Ω');
 const edited=C.parseOne(clause,records.get('56').before).ast;
 const mystery=edited.calc.edges[2].hints[0].payload;
 assert.equal(mystery.resolution,'unresolved');assert.equal(mystery.raw,String.raw`\text{(by a strange  lemma of Ω)}`);
 assert.equal(clause.slice(mystery.origin.start,mystery.origin.end),mystery.raw);
 assert.deepEqual(edited.calc.conclusion,records.get('56').ast.calc.conclusion);
 assert.deepEqual(edited.calc.edges.map(e=>e.obligation),records.get('56').ast.calc.edges.map(e=>e.obligation));
}
const unknown=C.parseOne('$x=y$ (by continuity of $Q$).',{env:{x:'Real',y:'Real'}}).ast;
assert.equal(unknown.hints[0].payload.resolution,'unresolved');
assert.equal(unknown.hints[0].payload.domain.kind,'Slot');
console.log('Scoped property, uniform family, unknown hint round trip and logical erasure passed.');
