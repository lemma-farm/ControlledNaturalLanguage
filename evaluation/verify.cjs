'use strict';
// Independently verify all links in the private evidence chain without running
// a local Lean process. The raw Lean diagnostics come from the remote package.
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const {digest,file,load,align}=require('./build.cjs');
const {compile}=require('./map.cjs'),{parse}=require('./language.cjs');
const read=f=>fs.readFileSync(f,'utf8'),json=f=>JSON.parse(read(f));
const ev=n=>file('evaluation',n),score=n=>json(ev('results/'+n+'.json'));
const split=json(ev('split.json')),first=score('test-first');
for(const [p,hash] of Object.entries(json(ev('freeze-test.json')).files))assert.equal(digest(read(file(p))),hash,p);
assert.equal(first.scoredPairs.length,16);
const packed=json(file('.local','editions.json')),catalog=json(file('catalog.json'));
assert.equal(Object.keys(packed).length,50);
const report={stages:{},documents:0,readings:0,open:0,closed:0,disclosedCaveats:0,documentsWithCaveats:0,publicPairs:0,rows:0,titles:0,direct:0,continuations:0,scopeEnds:0};
for(const stage of ['development','validation','test-repaired']){
 const ids=split[stage.replace('-repaired','')],evidence=score(stage),inputs=score(stage+'-inputs'),browser=score(stage+'-display');
 assert.equal(evidence.totals.bothCompiled,ids.length);
 assert.deepEqual(browser.reader,['file','loopback-private']);
 assert.equal(browser.sha256,digest(JSON.stringify(browser.documents)));
 assert.equal(browser.totals.downloads,ids.length*4);
 assert.equal(browser.totals.recompilations,ids.length*8);
 report.stages[stage]=evidence.totals;
 for(const id of ids){
  const author=load(id),edition=json(file('.local','formal',id+'.json'));
  assert.equal(author.kind,'source');assert.equal(digest(JSON.stringify(edition)),inputs.documents[id].annotation);
  assert.equal(edition.gaps?.length||0,packed[id].base.gaps.length);
  report.disclosedCaveats+=edition.gaps?.length||0;if(edition.gaps?.length)report.documentsWithCaveats++;
  const released=catalog.find(c=>c.id===id).authorText;
  assert.equal(fs.existsSync(ev('editions/'+id+'/reader.json')),Boolean(released));if(released)report.publicPairs++;
  report.documents++;
  for(const key of ['base','expanded']){
   const dir=file('.local','runs',stage,id),cnl=read(path.join(dir,key+'.cnl')),lean=read(path.join(dir,key+'.lean'));
   const record=evidence.documents[id][key],web=browser.documents[id][key],input=inputs.documents[id][key],unit=packed[id][key];
   const rendered=align(author,edition,key==='expanded');
   assert.equal(digest(rendered.document),digest(cnl));assert.equal(digest(rendered.code),digest(lean));
   assert.equal(digest(compile(parse(cnl)).code),digest(lean));
   for(const sha of [web.cnlSha256,input.typed,digest(unit.document)])assert.equal(sha,digest(cnl));
   for(const sha of [record.sha256,web.leanSha256,input.lean,digest(unit.code),unit.check.sha256])assert.equal(sha,digest(lean));
   assert.equal(web.rows,web.directRows+web.titles+web.continuations);
   assert.equal(web.syntaxNodes,web.emittingNodes+web.endNodes);
   assert.equal(web.rows,rendered.rows.length);assert.equal(rendered.missing.length,0);
   report.rows+=web.rows;report.direct+=web.directRows;report.titles+=web.titles;report.continuations+=web.continuations;report.scopeEnds+=web.endNodes;
   const folder=file('.local','checks',record.run,'reports',record.directory);
   const get=n=>json(path.join(folder,n+'.json'));
   const draft=get('draft'),other=get('companion'),raw=get('report');
   assert(record.compiled);assert.equal(record.companionExit,0);assert.equal(other.processExit,0);
   assert.equal(other.errors,false);assert.equal(raw.issues.length,0);
   const errors=draft.messages.filter(x=>x.severity==='error');
   assert(errors.every(x=>x.kind==='Tactic.unsolvedGoals'));
   assert.equal(Boolean(errors.length),Boolean(record.goals));
   assert.equal(raw.gaps.goals.length,record.goals);
   const norm=s=>s.trim().replace(/\s+/gu,' ');
   assert.equal(digest(norm(errors.map(m=>m.data.replace(/^unsolved goals\n/,'')).join(' '))),record.goalDisplaySha256);
   assert.equal(digest(norm(raw.gaps.goals.map(g=>g.display).join(' '))),record.goalDisplaySha256);
   const src=read(path.join(folder,'companion.lean'));
   assert.equal(digest(src),digest('import GapCheck\n'+lean.replace(/^theorem reading/m,'#record reading')));
   assert.deepEqual(raw.gaps.goals.map(({target,tag,range,origin})=>({target,tag,range,origin})),unit.obligations);
   if(released){
    const base=ev('editions/'+id+'/'+key);
    for(const [suffix,content] of [['.cnl',cnl],['.lean',lean],['.checked.lean',src]])assert.equal(digest(read(base+suffix)),digest(content));
   }
   report.readings++;report.open+=record.goals;if(!record.goals)report.closed++;
  }
 }
}
assert.equal(report.documents,50);assert.equal(report.readings,100);assert.equal(report.publicPairs,11);
const value=JSON.stringify(report,null,2)+'\n';
if(process.argv.includes('--write'))fs.writeFileSync(ev('results/verified.json'),value);
else assert.equal(read(ev('results/verified.json')),value);
console.log(value);
