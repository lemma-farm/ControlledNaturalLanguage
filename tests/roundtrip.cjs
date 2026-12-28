'use strict';
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const {generate,invert}=require('../experiments/roundtrip.cjs');
const {parseLean,semanticLogic,eraseProse}=require('../experiments/reverse.cjs');
const {compile,parse}=require('../experiments/translate.cjs');
const doc=require('../proofs/U03.json'),defs=require('../definitions/U03.json');
const {metadata,report:r}=generate(doc,defs),code=r.code;
assert.deepEqual(JSON.parse(JSON.stringify(r)),require('../experiments/roundtrip.json'));
assert.deepEqual(metadata,require('../experiments/presentation.json'));
assert.equal(r.rows.length,34);assert.equal(r.rows.filter(t=>t.after).length,13);
const tree=parseLean(code),bare=eraseProse(code);
assert.equal(tree.prose.length,1);assert.equal(tree.prose[0].value,doc.commentary.text);
assert.deepEqual(semanticLogic(tree),semanticLogic(parseLean(bare)));
assert(!bare.includes('Hint'));
const x=structuredClone(doc);delete x.commentary;
assert.equal(compile(parse(x,defs),{contextual:true}).lean,bare);
const fake=structuredClone(doc);fake.commentary.cnl='Then $a=b$.';
assert.throws(()=>parse(fake,defs));
fake.commentary.cnl=doc.commentary.cnl;fake.commentary.op='Derive';
assert.throws(()=>parse(fake,defs));
const quoted=structuredClone(doc);quoted.commentary.text='The author writes "α", then \\ and -- this stays prose.';
const annotated=generate(quoted,defs).report;
assert.equal(parseLean(annotated.code).prose[0].value,quoted.commentary.text);
assert.equal(eraseProse(annotated.code),bare);
for(const row of r.rows){
 assert.equal(row.ranges.length===0,row.section==='name');
 for(const {start,end,line} of row.ranges){
  assert(start>=0&&start<end&&end<=r.code.length);
  assert.equal(r.code.slice(0,start).split('\n').length,line);
  assert(!r.code.slice(start,end).includes('\n'));
 }
 for(const h of row.hints)assert.equal(row.cnl.slice(h.start,h.end),h.wording);
 if(row.section==='commentary')assert.equal(row.ranges.length,1);
}
assert.equal(r.rows.flatMap(x=>x.hints).length,8);
const base=invert(code,metadata,defs);
assert.equal(base.changed,false);assert.equal(base.regenerated,code);
const changed=code.replace('((g a) < 0)','((g a) < 17)');
assert.notEqual(changed,code);
const alt=invert(changed,metadata,defs);
assert(alt.changed);assert.equal(alt.regenerated,changed);
assert.deepEqual(alt.clauses.filter((x,i)=>x!==base.clauses[i]),['Then $g(a)<17$']);
const variation=structuredClone(doc);
variation.steps.find(s=>s.cnl==='Then $g(a)<0$').cnl='Then $g(a)<17$';
assert.equal(generate(variation,defs).report.code,changed);
assert.throws(()=>invert(code.replace('g a','g z'),metadata,defs));
assert.throws(()=>invert(code.replace('      conclude','      sorry'),metadata,defs));
assert.throws(()=>invert(code.replace('cnl4 | cnl5','cnl4 | cnl4'),metadata,defs));
assert.throws(()=>invert(bare,metadata,defs));
const bad=structuredClone(metadata);bad.projections.flatMap(p=>p.parts).find(x=>x.role==='number').slot=0;
assert.throws(()=>invert(code,bad,defs));
const unfamiliar=structuredClone(doc);
for(const s of [...unfamiliar.steps,...unfamiliar.insertions])s.cnl=s.cnl.replaceAll('Lemma 3.3.7','Lemma 999.4.9');
const cited=compile(parse(unfamiliar,defs),{contextual:true});
assert.equal(cited.lean,code);
assert(cited.trace.flatMap(t=>t.syntax.hints||[]).some(h=>h.wording==='Lemma 999.4.9'&&h.payload.resolution==='unresolved'));
if(process.argv[2]){
 for(const [name,text] of [['Erased',bare],['Mutated',changed],['Quoted',annotated.code]])
  fs.writeFileSync(path.join(process.argv[2],name+'.lean'),text);
}
console.log('PASS 34 linked rows, 8 source hints, verbatim inert commentary, unknown citations, erasure, mutation, malformed and stale controls.');
