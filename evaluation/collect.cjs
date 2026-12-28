'use strict';
// Fold reports contain only digests, counts and labels. Read the actual paired
// Lean outputs. Never credit an earlier file with different Lean source bytes.
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const {file,digest}=require('./build.cjs'),split=require('./split.json');
const read=f=>JSON.parse(fs.readFileSync(f,'utf8'));
const stage=process.argv[2]||'development';
const group=stage.replace(/-(repaired|first)$/,'');
assert(Object.hasOwn(split,group)&&group!=='seed');
assert(fs.existsSync(file('evaluation','results',group+'-original.json')));
const base=file('.local','checks'),verified=new Map(),failures=new Map();
for(const run of fs.readdirSync(base)){
 if(!run.startsWith({development:'dev',validation:'val','test-first':'blind','test-repaired':'post'}[stage]))continue;
 const dir=path.join(base,run,'reports'),src=path.join(dir,'index.json');
 if(!fs.existsSync(src))continue;
 for(const entry of read(src)){
  const id=path.basename(path.dirname(entry.file)),basis=path.basename(entry.file,'.lean');
  if(!split[group].includes(id)||!['base','expanded'].includes(basis))continue;
  const key=id+'/'+basis+'@'+entry.sha256;
  if(!['open','closed'].includes(entry.status)){
   failures.set(key,{run,status:entry.status||'pending'});continue;
  }
  const folder=path.join(dir,entry.directory);
  const draft=read(path.join(folder,'draft.json')),other=read(path.join(folder,'companion.json')),report=read(path.join(folder,'report.json'));
  assert.equal(report.status,entry.status);assert.equal(report.issues.length,0);
  assert(!other.errors&&!report.companionErrors);
  const goals=report.gaps.goals;
  const errors=draft.messages.filter(x=>x.severity==='error');
  assert(errors.every(x=>x.kind==='Tactic.unsolvedGoals'));
  assert.equal(other.messages.filter(x=>x.data.startsWith('PROSPECTIVE_GAPS ')).length,1);
  assert.equal(draft.errors,goals.length>0);
  assert.equal(entry.goalCount,goals.length);
  const normalized=s=>s.trim().replace(/\s+/gu,' ');
  const actual=normalized(errors.map(x=>x.data.replace(/^unsolved goals\n/,'')).join(' '));
  const checked=normalized(goals.map(x=>x.display).join(' '));
  assert.equal(digest(actual),digest(checked));
  const companion=fs.readFileSync(path.join(folder,'companion.lean'),'utf8');
  assert.equal(digest(companion.replace(/^import GapCheck\n/,'').replace(/^#record reading/m,'theorem reading')),entry.sha256);
  const record={sha256:entry.sha256,native:entry.status,compiled:other.processExit===0,
    draftExit:draft.processExit,companionExit:other.processExit,mode:other.mode,goals:goals.length,
    originSpans:goals.filter(g=>g.origin==='tactic').length,goalDisplaySha256:digest(checked),run,directory:entry.directory};
  if(!verified.get(key)?.compiled)verified.set(key,record);
 }
}
const documents={},pending=[];
let complete=0,passed=0,goals=0,closed=0;
for(const id of split[group]){
 const pair=documents[id]={};
 for(const basis of ['base','expanded']){
  const p=file('.local','runs',stage,id,basis+'.lean');
  if(!fs.existsSync(p)){pending.push(id+'/'+basis+':unbuilt');continue}
  const hash=digest(fs.readFileSync(p)),key=id+'/'+basis+'@'+hash;
  const item=verified.get(key);
  if(!item||!item.compiled){pending.push(id+'/'+basis+':'+(failures.get(key)?.status||'unconfirmed'));continue}
  pair[basis]=item;passed++;goals+=item.goals;if(item.native==='closed')closed++;
 }
 if(pair.base&&pair.expanded)complete++;
}
const totals={documents:split[group].length,bothCompiled:complete,readings:2*split[group].length,compiled:passed,goals,closed};
const result={stage,totals,documents};
if(stage==='test-first'){
 const coverage=[];
 for(const id of split.test){
  const first=file('evaluation','results','first-test',id+'.json');
  if(!fs.existsSync(first))continue;
  const rec=read(first);
  for(const key of ['base','expanded']){
   const item=rec[key];
   if(!item.generated){documents[id][key]={generated:false,compiled:false};continue}
   const r=documents[id][key];
   if(r){assert.equal(r.sha256,item.sha256);continue}
   const failure=failures.get(id+'/'+key+'@'+item.sha256);
   if(failure&&['rejected','invalid'].includes(failure.status))
    documents[id][key]={generated:true,compiled:false,sha256:item.sha256,...failure};
  }
  if(documents[id].base&&documents[id].expanded)coverage.push(id);
 }
 result.scoredPairs=coverage;
}
console.log(stage,totals,pending.join(', '));
const dest=file('evaluation','results',stage+'.json');
if(stage==='test-first'&&fs.existsSync(dest)){
 const previous=read(dest);
 for(const [id,pair] of Object.entries(previous.documents))for(const basis in pair){
  if(documents[id][basis]?.sha256!==pair[basis].sha256)throw Error('Attempted to change an existing test score');
  assert.equal(documents[id][basis]?.compiled,pair[basis].compiled);
  documents[id][basis]=pair[basis];
 }
}
fs.writeFileSync(dest,JSON.stringify(result,null,2)+'\n');
