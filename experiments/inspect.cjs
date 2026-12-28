'use strict';
// Generate canonical wording before loading the editorial source alignment.
// Only exact source ranges connect the independently produced readings.
const {project}=require('./project.cjs');
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const src=fs.readFileSync(path.join(__dirname,'Bolzano.lean'),'utf8');
const evidence=require('./Bolzano.surface.json');
const p=project(src,{evidence});
assert.equal(p.evidence.matched,p.evidence.events);
assert.deepEqual([...p.evidence.matchedPending].sort(),[...evidence.pendingGoals].sort());
const m=require('./roundtrip.json');
assert.equal(m.code,src);assert.equal(evidence.sha256,m.fingerprint);
const link=({start,end})=>m.rows.filter(r=>r.ranges.some(t=>t.start<end&&t.end>start)).map(r=>r.id);
const rows=p.rows.map(({id,start,end,line,cnl,scope,kind})=>({id,start,end,line,kind,scope,cnl,owners:link({start,end})}));
assert.equal(rows.length,37);
for(const row of rows)assert(row.owners.length,'Canonical clause without source alignment '+row.id);
const goals=evidence.pendingGoals.map(id=>{
 const g=evidence.goals[id];
 return {id,line:g.origin.span.startLine,target:g.target,tex:g.targetTex};
});
assert.equal(goals.length,27);
const notes=p.prose.map(({line,value,start,end})=>{
 const owners=link({start,end});
 const step=evidence.steps.find(t=>t.kind==='HumanProof.proseHint'&&t.span.startLine===line);
 assert.equal(owners.length,1);assert.equal(value,m.rows.find(r=>r.id===owners[0]).text);
 assert.deepEqual(step.goalsBefore,step.goalsAfter);assert.deepEqual(step.pending,[]);
 return {line,value,owners,start,end};
});
const out=JSON.stringify({fingerprint:m.fingerprint,rows,goals,notes,extraction:p.evidence},null,2)+'\n';
const base=path.join(__dirname,'projection.json');
if(process.argv.includes('--check'))assert.equal(fs.readFileSync(base,'utf8'),out);else fs.writeFileSync(base,out);
console.log('Verified',rows.length,'Lean-first clauses,',notes.length,'inert note and',goals.length,'pending Lean goals.');
