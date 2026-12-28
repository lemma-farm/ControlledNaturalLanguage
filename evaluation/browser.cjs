'use strict';
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const {chromium}=require('playwright');
const {pathToFileURL}=require('node:url');
const stage=process.argv.find(s=>s.startsWith('--stage='))?.split('=')[1]||'development';
const ids=process.argv.slice(2).filter(s=>!s.startsWith('--'));
assert(ids.length&&ids.every(id=>require('./split.json')[stage.replace(/-repaired$/,'')].includes(id)));
(async()=>{
 const b=await chromium.launch();
 try{
  const p=await b.newPage({viewport:{width:1380,height:840}}),errors=[];
  p.on('pageerror',e=>errors.push(e.message));p.on('request',r=>{if(/^https?:/.test(r.url()))errors.push(r.url())});
  const base=pathToFileURL(path.resolve(__dirname,'../Local-reader.html')).href;
  p.setDefaultTimeout(10000);
  for(const id of ids){
   await p.goto(base+'?left=cnl&right=lean#'+id+'.T01');
   await p.waitForSelector('#paper1 .lean-source');
   for(const [mode,key] of [['cnl','base'],['expandedCnl','expanded']]){
    await p.locator('#view0').selectOption(mode);
    const expected=JSON.parse(fs.readFileSync(path.join(__dirname,'../.local/runs',stage,id,key+'.json')));
    assert.equal(await p.locator('#paper1 code').textContent(),expected.code);
    const counts=await p.evaluate(({id,atoms})=>{
     const paper=document.querySelector('#paper1'),items=[...paper.querySelectorAll('.lean-range')];
     const seen=new Set(items.flatMap(e=>e.dataset.indices.split(' ').map(Number)));
     const missing=atoms.filter(k=>!seen.has(proof.byId.get(k).index));
     return [missing,document.querySelectorAll('#paper0 .typed-cnl').length];
    },{id,atoms:expected.rows.filter(x=>!x.meta).map(x=>x.id)});
    assert.deepEqual(counts,[[],expected.rows.filter(x=>!x.meta).length],id+' '+key);
    const item=expected.rows.find(row=>row.section==='body'&&!!row.after===(key==='expanded')&&row.ranges.length);
    if(item){
     const n=await p.evaluate(id=>proof.byId.get(id).index,item.id);
     await p.locator('#paper0 [data-i="'+n+'"]').first().evaluate(e=>e.click());
     assert(await p.locator('#paper1 .chosen[data-indices~="'+n+'"]').count());
     await p.locator('#paper1 [data-indices~="'+n+'"]').first().evaluate(e=>e.click());
     assert(await p.locator('#paper0 .chosen').count());
    }
   }
   await p.locator('#review-goals').click();
   const checks=require('./results/'+stage+'.json').documents[id];
   for(const [index,key] of [[0,'base'],[1,'expanded']]){
    await p.locator('#goal-review button[aria-pressed]').nth(index).click();
    assert.equal(await p.locator('#goal-review .goal-item').count(),checks[key].goals);
   }
   const jumps=p.locator('#goal-review .goal-item button');
   if(await jumps.count()){
    const atom=(await jumps.first().innerText()).split(' ')[0];
    await jumps.first().click();
    assert(!await p.locator('#goal-review').isVisible());
    assert.equal(new URL(p.url()).hash,'#'+atom);
    assert(await p.locator('#paper1 .chosen').count()>0);
   }else await p.keyboard.press('Escape');
   console.log(id,'base and expanded typed CNL, Human Lean, reverse links');
  }
  assert.deepEqual(errors,[]);
 }finally{await b.close()}
})().catch(e=>{console.error(e.message.slice(0,320),e.stack.split('\n').slice(-2));process.exitCode=1});
