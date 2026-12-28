'use strict';
// Local only. Read explicitly selected records. Keep private prose out of public reports.
const fs=require('node:fs'),path=require('node:path');
const {digest,file}=require('./build.cjs'),{compile}=require('./map.cjs'),{parse}=require('./language.cjs');
const assert=require('node:assert/strict');
function pack(id,stage,summary={}){
 const byMode={};
 for(const basis of ['base','expanded']){
  const dir=file('.local','runs',stage,id),read=s=>fs.readFileSync(path.join(dir,basis+s),'utf8');
  const data=JSON.parse(read('.json')),lean=read('.lean'),cnl=read('.cnl');
  assert.equal(compile(parse(cnl)).code,lean);assert.equal(digest(lean),data.sha256);
  assert(!data.missing.length);
  const rows=data.rows.map(r=>{
   const slice=(mode)=>{const a=r.spans[mode];return data.streams[mode].slice(a.start,a.end)};
   const formal=r.controlled.map(t=>cnl.slice(t.start,t.end));
   return {...r,formal,text:slice('natural'),cnl:slice('controlled'),verified:true,lines:[...new Set(r.ranges.map(x=>x.line))]};
  });
  const result=summary[basis];
  let obligations=[];
  if(result){
   assert.equal(result.sha256,data.sha256);
   const p=file('.local','checks',result.run,'reports',result.directory,'report.json');
   const report=JSON.parse(fs.readFileSync(p,'utf8'));
   obligations=report.gaps.goals.map(({target,tag,range,origin})=>({target,tag,range,origin}));
   assert.equal(obligations.length,result.goals);
  }
  byMode[basis]={rows,obligations,code:lean,document:cnl,notes:data.notes,gaps:data.gaps,stage,basis,version:data.version,sha256:data.sha256,check:result||null};
 }
 return byMode;
}
function write(ids,stage){
 const p=file('.local','editions.json'),data=fs.existsSync(p)?JSON.parse(fs.readFileSync(p,'utf8')):{};
 const scores=file('evaluation','results',stage+'.json');
 const stats=fs.existsSync(scores)?JSON.parse(fs.readFileSync(scores,'utf8')).documents:{};
 for(const id of ids)data[id]=pack(id,stage,stats[id]);
 fs.writeFileSync(p,JSON.stringify(data));
 fs.writeFileSync(file('.local','editions.js'),'globalThis.formalEditions='+JSON.stringify(data)+';\n');
 console.log('Packaged',Object.keys(data).length,'local formal editions.');
}
if(require.main===module){
 const stage=process.argv.find(s=>s.startsWith('--stage='))?.split('=')[1]||'development';
const ids=process.argv.slice(2).filter(s=>!s.startsWith('--'));
 assert(ids.length&&ids.every(id=>require('./split.json')[stage.replace(/-repaired$/,'')].includes(id)));
 write(ids,stage);
}
module.exports={pack,write};
