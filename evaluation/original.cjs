'use strict';
// Direct, pre-annotation track. This driver does not load the typed editions.
const fs=require('node:fs'),path=require('node:path'),A=require('../alignment.js'),C=require('../parser/corpus.js');
const {load,file,digest}=require('./build.cjs'),legacy=require('../experiments/translate.cjs');
const split=require('./split.json'),vocab=require('../vocabulary.json');
const read=f=>JSON.parse(fs.readFileSync(f,'utf8'));
function evaluate(id,expanded,stage){
 const input=load(id),defs=read(file('definitions',id+'.json'));
 const doc=A.prepare(input),basis=expanded?'expanded':'base',mode=expanded?'expandedCnl':'cnl';
 const rows=A.project(doc,mode).filter(s=>s.section!=='name');
 const result=C.analyze(doc,defs,vocab,mode),values=[...result.values()];
 const stats={clauses:rows.length,parsed:values.filter(t=>t.status==='parsed').length,contextual:values.filter(t=>t.status==='contextual').length,
  rejected:values.filter(t=>!t.ast).length,digest:digest(JSON.stringify(rows.map(s=>s.cnl))),generated:false,complete:false};
 if(stats.rejected){
  stats.firstRejection=rows.find(s=>!result.get(s.id).ast).id;
  stats.diagnostic=result.get(stats.firstRejection).diagnostic.code;return stats;
 }
 const opts={contextual:true,base:!expanded};
 try{
  const draft=legacy.compile(legacy.parse(input,defs,opts),opts);
  stats.generated=true;
  const target=file('.local','direct',stage,id);fs.mkdirSync(target,{recursive:true});
  fs.writeFileSync(path.join(target,basis+'.lean'),draft.lean);
  fs.writeFileSync(path.join(target,basis+'.json'),JSON.stringify(draft.trace));
  stats.leanSha256=digest(draft.lean);
  stats.withoutEmission=draft.trace.filter(t=>!t.operations.some(o=>o.mode==='emitted'||o.mode==='inert'||o.mode==='linked'||o.mode==='reference')).length;
  stats.complete=!stats.withoutEmission&&draft.trace.length===rows.length;
 }catch(e){stats.diagnostic='UnsupportedCompilerOperation';}
 return stats;
}
function score(stage){
 const ids=split[stage];
 if(!Array.isArray(ids))throw Error('Unknown evaluation stage');
 const folder=file('evaluation','results'),dest=path.join(folder,stage+'-original.json');
 fs.mkdirSync(folder,{recursive:true});
 if(stage!=='development'){
  const freeze=read(file('evaluation','freeze-'+stage+'.json'));
  for(const [rel,hash] of Object.entries(freeze.files))if(digest(fs.readFileSync(file(rel)))!==hash)throw Error('Frozen compiler mismatch '+rel);
  if(fs.existsSync(dest))throw Error('The original-text first run is write-once');
 }
 const documents={};
 for(const id of ids)documents[id]={base:evaluate(id,false,stage),expanded:evaluate(id,true,stage)};
 const readings=Object.values(documents).flatMap(x=>[x.base,x.expanded]);
 const sum=k=>readings.reduce((a,r)=>a+Number(r[k]),0);
 const total={documents:ids.length,readings:readings.length,generated:sum('generated'),fullyEmitted:sum('complete'),
  bothEmitted:Object.values(documents).filter(d=>d.base.complete&&d.expanded.complete).length};
 const report={stage,track:'original controlled text',total,documents};
 fs.writeFileSync(dest,JSON.stringify(report,null,2)+'\n',{flag:stage==='development'?'w':'wx'});console.log(stage,total);
}
if(require.main===module)score(process.argv[2]);
