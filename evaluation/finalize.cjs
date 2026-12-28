'use strict';
// This is deliberately separate from first-attempt scoring. Reuse an actual
// check only for an identical program, including matched controlled input.
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const {execFileSync}=require('node:child_process');
const {file,digest}=require('./build.cjs');
const get=(...parts)=>JSON.parse(fs.readFileSync(file(...parts)));
const results=(name)=>get('evaluation','results',name+'.json');
for(const [p,hash] of Object.entries(get('evaluation','freeze-test.json').files))assert.equal(digest(fs.readFileSync(file(p))),hash,p);
const first=results('test-first'),ids=require('./split.json').test;
assert.deepEqual(first.scoredPairs,ids);
execFileSync(process.execPath,[file('evaluation','collect.cjs'),'test-repaired'],{cwd:file()});
const current=results('test-repaired'),checked=results('test-repaired-inputs'),changed=[],same=[];
for(const id of ids){
 const rec=results('first-test/'+id),src=file('.local','first-test',id,'source.json');
 assert.equal(digest(fs.readFileSync(src)),rec.annotation);
 assert.equal(digest(fs.readFileSync(file('.local','submissions',id+'.json'))),rec.annotation);
 const old=first.documents[id],final=current.documents[id];
 const unedited=rec.annotation===digest(fs.readFileSync(file('.local','formal',id+'.json')));
 (unedited?same:changed).push(id);
 for(const key of ['base','expanded']){
  const input=file('.local','runs','test-repaired',id,key);
  const bytes=digest(fs.readFileSync(input+'.lean')),text=digest(fs.readFileSync(input+'.cnl'));
  const check=checked.documents[id][key];
  assert.equal(bytes,check.lean);assert.equal(text,check.typed);
  if(unedited){
   assert.equal(rec[key].controlled,text);assert.equal(old[key].sha256,bytes);
   assert(old[key].compiled&&old[key].companionExit===0);
   // Preserve the frozen first-run provenance even if a redundant replay exists.
   final[key]={...old[key],unchangedFirstPass:true};
  }
  if(final[key])assert.equal(final[key].sha256,bytes);
 }
}
const pairs=Object.values(current.documents),all=pairs.flatMap(p=>Object.values(p));
current.totals={documents:ids.length,bothCompiled:pairs.filter(p=>p.base?.compiled&&p.expanded?.compiled).length,
 readings:2*ids.length,compiled:all.filter(p=>p.compiled).length,goals:all.reduce((a,x)=>a+x.goals,0),closed:all.filter(p=>p.native==='closed').length};
current.remediation={changed,unchanged:same};
fs.writeFileSync(file('evaluation','results','test-repaired.json'),JSON.stringify(current,null,2)+'\n');
console.log(current.totals,'Changed',changed.join(' '),'Unchanged',same.join(' '));
for(const [id,p] of Object.entries(current.documents))if(!p.base||!p.expanded)console.log(id,'awaiting paired checks');
