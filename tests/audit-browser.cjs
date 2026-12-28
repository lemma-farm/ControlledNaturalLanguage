'use strict';
const {chromium}=require('playwright'),assert=require('node:assert/strict');
const site=process.argv[2]||'http://127.0.0.1:4173/';
const map=require('../experiments/roundtrip.json'),native=require('../experiments/projection.json');
(async()=>{
 const browser=await chromium.launch();
 try{
  const p=await browser.newPage({viewport:{width:1350,height:840}}),errors=[];
  p.on('pageerror',e=>errors.push(e.message));
  p.on('response',r=>{if(r.status()>=400)errors.push([r.status(),r.url()])});
  await p.goto(site+'roundtrip.html#U03.03');
  await p.waitForSelector('#details .canonical',{timeout:15000});
  const summary=await p.evaluate(async({map,native})=>{
   const counts={};
   const visit=async(hash)=>{
     if(location.hash!=='#'+hash)await new Promise(resolve=>{addEventListener('hashchange',resolve,{once:true});location.hash=hash});
     const details=document.querySelector('#details');
     if(details.querySelector('.katex-error'))throw Error('Math failed for '+hash);
     return {generated:details.querySelectorAll('.canonical').length,notes:details.querySelectorAll('.prose-hint').length,
      goals:details.querySelectorAll('.pending-goal').length};
   };
   for(const r of map.rows){
    const res=await visit('U03.'+r.id);
    if(res.generated!==native.rows.filter(x=>x.owners.includes(r.id)).length)throw Error('Projections at '+r.id);
    if(res.notes!==Number(r.section==='commentary'))throw Error('Commentary at '+r.id);
   }
   for(let line=1;line<=map.code.trimEnd().split('\n').length;line++){
    const res=await visit('L'+line);
    for(const key in res)counts[key]=(counts[key]||0)+res[key];
   }
   return counts;
  },{map,native});
  assert.deepEqual(summary,{generated:37,notes:1,goals:27});
  await p.setViewportSize({width:390,height:844});
  for(const name of ['grammar/','grammar/recovery.html','controlled-english.html#implementation']){
    await p.goto(site+name);await p.waitForSelector('h1');
    assert(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+2),name+' mobile overflow');
  }
  assert.deepEqual(errors,[]);
  console.log('PASS 34 linked readings, 40 Human Lean lines, 37 Lean-first clauses, 27 pending goals, 1 inert explanation and mobile reports.');
 }finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1});
