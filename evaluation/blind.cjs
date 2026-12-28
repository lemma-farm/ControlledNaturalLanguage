'use strict';
// This tool performs no training. Each final submission is sealed before its
// first compilation. No edits to a sealed submission are accepted here.
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const {digest,file,align,load}=require('./build.cjs');
const ids=require('./split.json').test;
const frozen=file('evaluation','freeze-test.json'),initial=file('evaluation','results','test-original.json');
assert(fs.existsSync(frozen)&&fs.existsSync(initial),'Do not inspect submissions before the frozen original-text test');
const read=f=>JSON.parse(fs.readFileSync(f,'utf8'));
const freeze=read(frozen);
for(const [name,sha] of Object.entries(freeze.files))assert.equal(digest(fs.readFileSync(file(name))),sha,'Frozen code changed at '+name);
const root=file('.local','first-test'),folder=file('evaluation','results','first-test');
fs.mkdirSync(root,{recursive:true});fs.mkdirSync(folder,{recursive:true});
function measure(id){
 assert(ids.includes(id));
 const submission=file('.local','submissions',id+'.json'),dir=path.join(root,id);
 assert(!fs.existsSync(dir),'First attempt already recorded for '+id);
 const raw=fs.readFileSync(submission);fs.mkdirSync(dir);
 fs.writeFileSync(path.join(dir,'source.json'),raw,{flag:'wx'});
 const status={id,commit:freeze.commit,annotation:digest(raw)};
 const out=file('.local','runs','test-first',id);
 fs.mkdirSync(out,{recursive:true});
 const source=load(id);
 for(const basis of ['base','expanded']){
  try{
   const data=align(source,JSON.parse(raw),basis==='expanded');
   status[basis]={generated:true,sha256:data.sha256,controlled:digest(data.document),rows:data.rows.length,notes:data.gaps.length};
   for(const [suffix,contents] of [['cnl',data.document],['lean',data.code],['json',JSON.stringify(data,null,2)]])
    fs.writeFileSync(path.join(out,basis+'.'+suffix),contents,{flag:'wx'});
  }catch(e){
   if(e.code&&e.code!=='ERR_ASSERTION')throw e;
   status[basis]={generated:false,diagnostic:'Rejected input'};
   fs.writeFileSync(path.join(dir,basis+'-error.txt'),e.message,{flag:'wx'});
  }
 }
 fs.writeFileSync(path.join(folder,id+'.json'),JSON.stringify(status,null,2)+'\n',{flag:'wx'});
 console.log(id,status.base.generated,status.expanded.generated);
}
for(const id of process.argv.slice(2))measure(id);
