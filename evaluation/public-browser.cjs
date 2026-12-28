'use strict';
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const {chromium}=require('playwright');
const site=process.argv[2]||'http://127.0.0.1:4173/';
const pub=JSON.parse(fs.readFileSync(path.join(__dirname,'published.js'),'utf8').trim().split('=')[1].slice(0,-1));
(async()=>{
 const browser=await chromium.launch();
 try{
  const page=await browser.newPage({viewport:{width:1370,height:855}}),errors=[];
  page.on('pageerror',e=>errors.push(e.message));
  page.on('response',x=>{if(x.status()>=400)errors.push([x.url(),x.status()])});
  page.setDefaultTimeout(18000);
  await page.goto(site+'evaluation/');
  await page.waitForSelector('#results h3');
  assert.equal(await page.locator('#results h3').count(),3);
  assert.equal(await page.locator('#results td a[href*="formal=1"]').count(),Object.keys(pub).length);
  for(const id of Object.keys(pub)){
   await page.goto(site+'?formal=1&left=cnl&right=lean#'+id+'.T01');
   await page.waitForSelector('#paper1 .lean-source');
   const expected=JSON.parse(fs.readFileSync(path.join(__dirname,'editions',id,'reader.json')));
   for(const [mode,key] of [['cnl','base'],['expandedCnl','expanded']]){
    await page.locator('#view0').selectOption(mode);
    const data=expected[key];
    assert.equal(await page.locator('#paper1 code').textContent(),data.code);
    assert.equal(await page.locator('#paper0 .typed-cnl').count(),data.rows.filter(r=>!r.meta).length);
    assert.equal(await page.locator('#paper1 .chosen').count()>0,true,id);
    const rec=data.rows.find(x=>x.after===undefined&&x.section==='body'&&x.ranges.length);
    await page.locator('#paper0 [data-atom="'+id+'.'+rec.id+'"]').first().evaluate(e=>e.click());
    assert.match(await page.locator('#lean-key1').innerText(),/Line/);
   }
   await page.locator('#view0').selectOption('lean');await page.locator('#view1').selectOption('text');
   assert.equal(await page.locator('#paper0 code').textContent(),expected.base.code);
   console.log(id,'exact base and expanded source, linked typed CNL, both pane directions');
  }
  assert.deepEqual(errors,[]);
 }finally{await browser.close()}
})().catch(err=>{console.error(err.message.slice(0,240),err.stack.split('\n').slice(-2));process.exitCode=1});
