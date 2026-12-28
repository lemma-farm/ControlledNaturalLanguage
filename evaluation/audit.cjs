'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict'),{file,load,align,digest}=require('./build.cjs');
const split=require('./split.json'),M=require('./map.cjs'),L=require('./language.cjs');
const stage=process.argv[2]||'development';
const read=p=>JSON.parse(fs.readFileSync(p,'utf8'));
const group=stage.replace(/-repaired$/,'');
assert(Object.hasOwn(split,group)&&group!=='seed');
assert(fs.existsSync(file('evaluation','results',group+'-original.json')),'First score original readings');
const results={stage,version:M.version,documents:{}};
for(const id of split[group]){
 const doc=load(id),edition=read(file('.local','formal',id+'.json'));
 const pair={},record=results.documents[id]={annotation:digest(JSON.stringify(edition))};
 for(const basis of ['base','expanded']){
  const data=pair[basis]=align(doc,edition,basis==='expanded');
  assert.equal(M.compile(L.parse(data.document)).code,data.code);
  assert(!data.missing.length);
  const out=file('.local','runs',stage,id,basis);
  assert.equal(fs.readFileSync(out+'.lean','utf8'),data.code,id+' stale output');
  assert.equal(fs.readFileSync(out+'.cnl','utf8'),data.document,id+' stale CNL');
  const kinds={};for(const t of data.input.body)kinds[t.kind]=(kinds[t.kind]||0)+1;
  for(const row of data.rows){
   if(row.meta)continue;
   assert(row.ranges.length&&row.controlled.length);
   for(const t of row.ranges){
    assert(t.start<t.end&&t.end<=data.code.length);
    assert.equal(data.code.slice(0,t.start).split('\n').length,t.line);
   }
  }
  record[basis]={rows:data.rows.length,typed:digest(data.document),lean:data.sha256,operations:kinds,
   shared:data.rows.filter(r=>r.shared).length,unmapped:0,modelNotes:data.gaps.length};
 }
 const slim=s=>s.rows.filter(t=>!t.after).map(t=>[t.id,t.controlled.map(r=>s.document.slice(r.start,r.end))]);
 assert.deepEqual(slim(pair.base),slim(pair.expanded),id+' changes a base command');
}
fs.writeFileSync(file('evaluation','results',stage+'-inputs.json'),JSON.stringify(results,null,2)+'\n',{flag:stage==='development'?'w':'wx'});
console.log(stage,'verified',Object.keys(results.documents).length,'pairs from standalone controlled input');
