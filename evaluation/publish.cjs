'use strict';
// Publish only when the exact original wording is already in a public author
// record and every Hint payload comes from that same approved edition.
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const {pack}=require('./pack.cjs'),{file}=require('./build.cjs');
const A=require('../alignment.js'),cat=require('../catalog.json');
const read=f=>JSON.parse(fs.readFileSync(f,'utf8'));
const stages=['development','validation','test-repaired'],groups=['development','validation','test'];
const statuses=[],available={};
for(const [i,group] of groups.entries()){
 const stage=stages[i],count=require('./split.json')[group].length;
 const status={label:['Development','Validation','Test'][i],count,summary:'Reserved until the preceding phase is frozen.',files:[]};
 statuses.push(status);
 const raw=file('evaluation','results',group+'-original.json');
 if(!fs.existsSync(raw))continue;
 const info=read(raw).total;
 status.summary='Before typed annotation, '+info.generated+' of '+info.readings+' readings generated code. '+info.fullyEmitted+' emitted every operation. '+info.bothEmitted+' of '+count+' documents met that condition in both readings.';
 status.files.push(['Original readings','results/'+group+'-original.json']);
 if(fs.existsSync(file('evaluation','freeze-'+group+'.json')))status.files.push(['Frozen code','freeze-'+group+'.json']);
 if(fs.existsSync(file('evaluation','results',stage+'-inputs.json')))status.files.push(['Typed input hashes','results/'+stage+'-inputs.json']);
 const audit=file('evaluation','results',stage+'-display.json');
 if(fs.existsSync(audit)){
  const a=read(audit);
  status.files.push(['Displayed and downloaded input audit','results/'+stage+'-display.json']);
  status.forward=a.totals;
 }
 if(group==='test'){
  const first=file('evaluation','results','test-first.json');
  if(fs.existsSync(first)){
   const study=read(first);
   status.summary+=' On the first typed attempt, '+study.totals.bothCompiled+' of '+study.scoredPairs.length+' scored pairs passed both checks ('+study.totals.compiled+' readings).'+(study.scoredPairs.length<count?' Remaining results are pending.':'');
   status.first=study.scoredPairs.map(id=>({id,readings:['base','expanded'].map(k=>{
    const r=study.documents[id][k];
    return r.compiled?'Passed · '+r.goals+' open':!r.generated?'Generation failed':r.status==='rejected'?'Input gate rejected':'Elaboration failed';
   })}));
   status.files.push(['First typed test','results/test-first.json']);
  }
 }
 const scored=file('evaluation','results',stage+'.json');
 if(!fs.existsSync(scored))continue;
 const {documents,totals}=read(scored);
 status.summary+=' '+(group==='test'?'After test remediation':'With manually supplied typed CNL')+', '+totals.bothCompiled+' of '+count+' pairs have matching native and companion checks. The '+totals.compiled+' checked readings have '+totals.goals.toLocaleString('en-US')+' open goals in total. '+totals.closed+' proofs closed.';
 status.files.push(['Lean evidence','results/'+stage+'.json']);
 status.rows=[];
 for(const [id,pair] of Object.entries(documents)){
  const complete=pair.base?.compiled&&pair.expanded?.compiled;
  const row={id,base:pair.base?.goals,expanded:pair.expanded?.goals};
  status.rows.push(row);
  if(!complete||!cat.find(t=>t.id===id).authorText)continue;
  const pub=read(file('proofs',id+'.json'));assert(pub.kind==='source');
  const doc=A.prepare(pub);
  const edition=pack(id,stage,pair);
  const dir=file('evaluation','editions',id);
  fs.mkdirSync(dir,{recursive:true});
  fs.writeFileSync(path.join(dir,'source.md'),'# '+id+'\n\n'+pub.credit+'\n\n[Original source]('+cat.find(t=>t.id===id).url+') · [Aligned reading](../../../proofs/'+id+'.json)\n\nThe controlled files are editorial adaptations. Their mathematical interpretations require review. The Human Lean files are drafts with open goals. The companion files record outstanding goals without asserting an incomplete theorem.\n');
  for(const [basis,reading] of Object.entries(edition)){
   const original=A.project(doc,basis==='base'?'cnl':'expandedCnl');
   assert.equal(original.length,reading.rows.length);
   reading.rows.forEach((r,j)=>{
    assert.equal(r.text,original[j].text);
    assert.equal(r.cnl,original[j].cnl);
    assert.equal(r.id,original[j].id);
   });
   for(const line of reading.code.split('\n').filter(l=>l.trim().startsWith('Hint ')))
    assert(original.some(r=>r.text===JSON.parse(line.trim().slice(5))));
   fs.mkdirSync(dir,{recursive:true});
   const stem=path.join(dir,basis);
   fs.writeFileSync(stem+'.lean',reading.code);
   fs.writeFileSync(stem+'.cnl',reading.document);
   const p=file('.local','checks',reading.check.run,'reports',reading.check.directory);
   fs.copyFileSync(path.join(p,'companion.lean'),stem+'.checked.lean');
   const report=read(path.join(p,'report.json'));
   const goals=report.gaps.goals.map(g=>({target:g.target,tag:g.tag,range:g.range,origin:g.origin}));
   assert.equal(goals.length,reading.check.goals);
   fs.writeFileSync(stem+'.goals.json',JSON.stringify(goals,null,2)+'\n');
  }
  fs.writeFileSync(path.join(dir,'reader.json'),JSON.stringify(edition)+'\n');
  available[id]=true;row.public=true;
 }
}
fs.writeFileSync(file('evaluation','status.json'),JSON.stringify(statuses,null,2)+'\n');
fs.writeFileSync(file('evaluation','offline-status.js'),'globalThis.savedEvaluation='+JSON.stringify(statuses)+';\n');
const manifest='globalThis.publishedEditions='+JSON.stringify(available)+';\n';
fs.writeFileSync(file('evaluation','published.js'),manifest);
const html=file('index.html');
fs.writeFileSync(html,fs.readFileSync(html,'utf8').replace(/published\.js\?v=[a-z0-9]+/,'published.js?v='+require('./build.cjs').digest(manifest).slice(0,10)));
console.log('Public checked pairs',Object.keys(available).join(', '));
