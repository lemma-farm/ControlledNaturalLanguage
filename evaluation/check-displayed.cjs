'use strict';
// node evaluation/check-displayed.cjs --stage=validation [--json] [ID ...]
// --url=http://127.0.0.1:4173/ selects published editions. Add --local for
// private runs on loopback. The default is the private file-based reader.
// The browser supplies both inputs. Neither compilation reads a proof map.
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const {pathToFileURL}=require('node:url');
const {isDeepStrictEqual:same}=require('node:util');
const Alignment=require('../alignment.js'),language=require('./language.cjs'),map=require('./map.cjs');
const root=path.resolve(__dirname,'..');
const file=(...parts)=>path.join(root,...parts);
const read=p=>JSON.parse(fs.readFileSync(p,'utf8'));
const sha=x=>crypto.createHash('sha256').update(x).digest('hex');
const stages=['development','validation','test-repaired'];
const here={phase:'arguments'};
// No assertions with payload diffs, paths, console text, URLs or browser stack
// traces. A malformed private input must not become part of a public report.
class CheckFailure extends Error {}
function check(ok,code){if(!ok)throw new CheckFailure(code)}
function options(args){
  let stage='development',site,local=false,json=false;
  const ids=[];
  for(let i=0;i<args.length;i++){
    const arg=args[i];
    if(arg==='--json')json=true;
    else if(arg==='--local'||arg==='--private')local=true;
    else if(arg==='--stage')stage=args[++i];
    else if(arg.startsWith('--stage='))stage=arg.slice(8);
    else if(arg==='--url'||arg==='--site')site=args[++i];
    else if(/^--(?:url|site)=/.test(arg))site=arg.slice(arg.indexOf('=')+1);
    else if(/^(file|https?):/.test(arg))site=arg;
    else if(stages.includes(arg))stage=arg;
    else if(arg.startsWith('--ids='))ids.push(...arg.slice(6).split(','));
    else if(arg.startsWith('--id='))ids.push(arg.slice(5));
    else ids.push(arg);
  }
  check(stages.includes(stage),'stage');
  const url=site?new URL(site):pathToFileURL(file('Local-reader.html'));
  const offline=url.protocol==='file:'&&!url.host;
  check(offline||(['http:','https:'].includes(url.protocol)&&
    ['127.0.0.1','localhost','[::1]'].includes(url.hostname)),'local-origin-required');
  check(!url.username&&!url.password&&!url.searchParams.has('fallback'),'unsupported-reader');
  if(local&&!offline)url.searchParams.set('local','1');
  url.searchParams.set('formal','1');
  return {stage,ids,url,json,privateFiles:offline||url.searchParams.has('local')};
}

function loadPair(id,settings,results){
  const {stage,privateFiles}=settings;
  const privateProof=file('.local','proofs',id+'.json');
  const doc=Alignment.prepare(read(privateFiles&&fs.existsSync(privateProof)?privateProof:file('proofs',id+'.json')));
  const dir=privateFiles?file('.local','runs',stage,id):file('evaluation','editions',id);
  const published=privateFiles?null:read(path.join(dir,'reader.json'));
  const pair={};
  for(const key of ['base','expanded']){
    here.basis=key;
    const meta=published?published[key]:read(path.join(dir,key+'.json'));
    const cnl=fs.readFileSync(path.join(dir,key+'.cnl')),lean=fs.readFileSync(path.join(dir,key+'.lean'));
    const evidence=results.documents[id]?.[key];
    check(evidence?.compiled===true&&['open','closed'].includes(evidence.native),'missing-native-evidence');
    check(meta.basis===key&&(!published||meta.stage===stage),'wrong-edition');
    check(sha(lean)===evidence.sha256&&meta.sha256===evidence.sha256,'evidence-digest');
    check(Buffer.from(meta.document).equals(cnl)&&Buffer.from(meta.code).equals(lean),'packaged-bytes');
    const steps=Alignment.project(doc,key==='base'?'cnl':'expandedCnl');
    check(steps.length===meta.rows.length,'row-count');
    for(const [i,s] of steps.entries()){
      const row=meta.rows[i];
      check(row.id===s.id&&row.section===s.section&&row.after===s.after,'row-order');
      check((row.meta==='title')===(s.section==='name'),'title-projection');
    }
    pair[key]={steps,rows:meta.rows,cnl,lean,sha256:evidence.sha256};
  }
  return pair;
}

// Account for every character in a command, not just presence of a label.
// Offsets are UTF-16 (DOM strings, alignment.js and the compiler trace).
function inspectProgram(bytes,expected){
  const source=bytes.toString('utf8');
  check(Buffer.from(source).equals(bytes),'utf8');
  const input=language.parse(source);
  const out=map.compile(input),recreated=Buffer.from(out.code);
  check(recreated.equals(expected.lean)&&sha(recreated)===expected.sha256,'recompiled-lean');
  const nodes=[...input.prelude,...input.body],positions=[];
  let offset=0,section=null,contextLines=0,markers=0;
  for(const line of source.split('\n')){
    if(['Controlled mathematics 1.','Context.','Argument.','End.'].includes(line)){
      markers++;
      section=line==='Context.'?'prelude':line==='Argument.'?'body':null;
    }else if(section){
      check(line===nodes[positions.length]?.surface,'clause-position');
      positions.push({start:offset,end:offset+line.length});
    }else if(line)contextLines++;
    offset+=line.length+1;
  }
  check(markers===4&&positions.length===nodes.length&&out.trace.length===nodes.length,'syntax-count');
  const counts={syntaxNodes:nodes.length,preludeNodes:input.prelude.length,bodyNodes:input.body.length,
    emittingNodes:0,nonEmittingNodes:0,endNodes:0,emittedRanges:0,whenNodes:0,hintNodes:0,
    framingLines:markers,contextLines,rows:expected.rows.length,titles:0,continuations:0,directRows:0};
  for(const [i,node] of nodes.entries()){
    const t=out.trace[i];
    check(t.kind===node.kind,'syntax-kind');
    const n=t.ranges.length;
    check(n===(node.kind==='End'?0:node.kind==='When'?2:1),'emission-arity');
    counts.emittedRanges+=n;
    counts[n?'emittingNodes':'nonEmittingNodes']++;
    if(node.kind==='End')counts.endNodes++;
    if(node.kind==='When')counts.whenNodes++;
    if(node.kind==='Explain')counts.hintNodes++;
  }
  const byId=new Map(expected.rows.map(r=>[r.id,r]));
  const owners=new Set(),typed=[],lean=[];
  for(const [i,row] of expected.rows.entries()){
    const index=expected.steps[i].index;
    if(row.meta==='title'){
      counts.titles++;
      check(!row.ops.length&&!row.ranges.length&&!row.controlled.length,'emitting-title');
      continue;
    }
    if(row.shared){
      counts.continuations++;
      const chain=new Set([row.id]);
      let ref=row;
      while(ref.shared){
        ref=byId.get(ref.shared);
        check(ref&&!ref.meta&&!chain.has(ref.id)&&same(row.ops,ref.ops),'continuation-target');
        chain.add(ref.id);
      }
    }else counts.directRows++;
    check(row.ops.length>0&&new Set(row.ops).size===row.ops.length,'empty-or-duplicate-operation');
    for(const j of row.ops){
      check(Number.isSafeInteger(j)&&j>=input.prelude.length&&j<nodes.length,'operation-index');
      if(!row.shared){check(!owners.has(j),'duplicate-primary-owner');owners.add(j)}
    }
    const surface=row.ops.map(j=>positions[j]),commands=row.ops.flatMap(j=>out.trace[j].ranges);
    check(same(surface,row.controlled)&&same(commands,row.ranges)&&commands.length>0,'row-source-map');
    for(const r of surface)typed.push({...r,index});
    for(const r of commands)lean.push({...r,index});
  }
  check(owners.size===input.body.length,'body-without-owner');
  return {counts,typed,lean};
}

// Coalesce neighboring fragments *for each owner*. This permits the renderer
// to partition a shared span without accepting an index attached elsewhere.
function coverage(ranges,length){
  const byIndex=new Map();
  for(const {start,end,index} of ranges){
    check([index,start,end].every(Number.isSafeInteger)&&index>=0&&start>=0&&start<end&&end<=length,'range-bounds');
    if(!byIndex.has(index))byIndex.set(index,[]);
    byIndex.get(index).push([start,end]);
  }
  for(const [index,list] of byIndex){
    const merged=[];
    for(const [a,b] of list.sort((u,v)=>u[0]-v[0])){
      const prev=merged.at(-1);
      check(!prev||a>=prev[1],'overlapping-owner');
      if(prev&&a===prev[1])prev[1]=b;else merged.push([a,b]);
    }
    byIndex.set(index,merged);
  }
  return byIndex;
}
async function block(page,pane,kind){
  const code=page.locator('#paper'+pane+' .'+kind+'-source code');
  await code.waitFor({state:'visible'});
  return code.evaluate(el=>{
    const ranges=[];
    let offset=0;
    function walk(node){
      if(node.nodeType===3){offset+=node.data.length;return}
      if(node.nodeType!==1)return;
      const start=offset;
      for(const child of node.childNodes)walk(child);
      if(node.hasAttribute('data-indices')){
        const ids=node.dataset.indices.trim().split(/\s+/);
        for(const str of ids)ranges.push({start,end:offset,index:/^(0|[1-9]\d*)$/.test(str)?Number(str):-1});
      }
    }
    walk(el);
    return {text:el.textContent,ranges};
  });
}
async function download(page,pane){
  const [item]=await Promise.all([page.waitForEvent('download'),page.locator('#download-cnl'+pane).click()]);
  try{
    check(/\.cnl$/i.test(item.suggestedFilename()),'download-extension');
    const stream=await item.createReadStream(),parts=[];
    for await(const part of stream)parts.push(Buffer.from(part));
    check(!(await item.failure()),'download-failed');
    return Buffer.concat(parts);
  }finally{await item.delete()}
}
async function switchTo(page,pane,mode){
  const select=page.locator('#view'+pane);
  if(await select.inputValue()!==mode)await select.selectOption(mode);
  check(await select.inputValue()===mode,'view-switch');
}
async function exercise(page,expected,pane,key){
  const mode=key==='base'?'typed':'expandedTyped';
  here.phase='switch';
  await switchTo(page,pane,mode);
  check(await page.locator('#view'+(1-pane)).inputValue()==='lean','paired-view');
  here.phase='display';
  const cnl=await block(page,pane,'cnl'),lean=await block(page,1-pane,'lean');
  const displayed=Buffer.from(cnl.text),rendered=Buffer.from(lean.text);
  check(displayed.equals(expected.cnl),'displayed-cnl-bytes');
  check(rendered.equals(expected.lean)&&sha(rendered)===expected.sha256,'displayed-lean-bytes');
  here.phase='parse-display';
  const source=inspectProgram(displayed,expected);
  here.phase='alignment';
  for(const [kind,dom,links] of [['cnl',cnl,source.typed],['lean',lean,source.lean]]){
    check(same(coverage(dom.ranges,dom.text.length),coverage(links,dom.text.length)),kind+'-owner-spans');
  }
  here.phase='typeset';
  const trigger=page.locator('#typeset-cnl'+pane);
  await trigger.click();
  const reconstructed=await page.locator('#paper'+pane+' .math-cnl').evaluate(el=>[...el.children].map(c=>c.title).join('\n')+'\n');
  check(reconstructed===cnl.text,'typeset-source-lines');
  await trigger.click();check(await page.locator('#paper'+pane+' .cnl-source code').textContent()===cnl.text,'typeset-roundtrip');
  here.phase='download';
  const saved=await download(page,pane);
  check(saved.equals(expected.cnl),'downloaded-cnl-bytes');
  here.phase='parse-download';
  const exported=inspectProgram(saved,expected);
  check(same(exported,source),'download-translation');
  return {cnlSha256:sha(displayed),leanSha256:sha(rendered),...source.counts};
}

async function run(args){
  const settings=options(args),{stage,url,privateFiles}=settings;
  here.stage=stage;here.phase='selection';
  const group=stage.replace(/-repaired$/,'');
  const allowed=read(path.join(__dirname,'split.json'))[group];
  const ids=settings.ids.length?settings.ids:allowed.filter(id=>privateFiles||fs.existsSync(file('evaluation','editions',id,'reader.json')));
  check(ids.length&&ids.every(id=>allowed.includes(id))&&new Set(ids).size===ids.length,'invalid-selection');
  const results=read(path.join(__dirname,'results',stage+'.json'));
  check(results.stage===stage,'wrong-results');
  const report={stage,reader:url.protocol==='file:'?'file':privateFiles?'loopback-private':'loopback-public',
    documents:{},totals:{documents:ids.length,readings:0,panePairs:0,downloads:0,recompilations:0}};
  here.phase='chromium';
  const browser=await require('playwright').chromium.launch();
  try{
    for(const id of ids){
    const page=await browser.newPage({viewport:{width:1440,height:900},acceptDownloads:true,serviceWorkers:'block'});
    let browserErrors=0;
    page.setDefaultTimeout(45000);
    page.on('pageerror',()=>browserErrors++);
    await page.route('**/*',route=>{
      const target=new URL(route.request().url());
      if(['blob:','data:'].includes(target.protocol)||
        (url.protocol==='file:'?target.protocol==='file:'&&!target.host:target.origin===url.origin))return route.continue();
      browserErrors++;return route.abort();
    });
      Object.assign(here,{phase:'files',id,basis:null,pane:null});
      const pair=loadPair(id,settings,results),document={};
      const first=pair.base.steps.find(s=>s.section!=='name');
      check(first,'empty-selection');
      const location=new URL(url.href);
      location.searchParams.set('left','typed');location.searchParams.set('right','lean');
      location.hash=id+'.'+first.id;
      here.phase='load';here.basis=null;
      await page.goto(location.href,{waitUntil:'domcontentloaded'});
      await page.waitForFunction(id=>document.querySelector('#meta .id')?.textContent===id&&
        document.querySelector('#paper0 .cnl-source code')?.textContent?.length>0,id);
      for(const pane of [0,1]){
        here.pane=pane;
        if(pane===1){
          here.phase='swap';
          await switchTo(page,1,'text');
          await switchTo(page,0,'lean');
        }
        for(const key of pane===0?['base','expanded']:['expanded','base']){
          here.basis=key;
          const result=await exercise(page,pair[key],pane,key);
          check(!browserErrors,'browser-error');
          if(!pane){
            document[key]=result;
            report.totals.readings++;
            for(const [name,n] of Object.entries(result))if(typeof n==='number')
              report.totals[name]=(report.totals[name]||0)+n;
          }else check(same(document[key],result),'directions-disagree');
          report.totals.panePairs++;report.totals.downloads++;report.totals.recompilations+=2;
        }
      }
      await page.close();
      report.documents[id]=document;
      if(!settings.json)console.log(id,'verified both readings, pane directions, downloads and compiler traces');
    }
  }finally{await browser.close()}
  report.sha256=sha(JSON.stringify(report.documents));
  if(settings.json)process.stdout.write(JSON.stringify(report)+'\n');
  else console.log(stage,report.totals,report.sha256);
}
if(require.main===module)run(process.argv.slice(2)).catch(err=>{
  if(process.env.CNL_TRACE_LOCAL)console.error(String(err.stack||err).slice(0,400));
  const failure={ok:false,...here,error:err instanceof CheckFailure?err.message:'verification-failed'};
  const stream=process.argv.includes('--json')?process.stdout:process.stderr;
  stream.write(JSON.stringify(failure)+'\n');process.exitCode=1;
});
