'use strict';
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const {chromium}=require('playwright'),{pathToFileURL}=require('node:url');
(async()=>{
 const browser=await chromium.launch();
 try{
  const p=await browser.newPage(),errors=[];
  p.on('pageerror',e=>errors.push(e.message));
  const file=pathToFileURL(path.resolve(__dirname,'translate.html')).href;
  if(!process.argv[2])p.on('request',req=>{if(/^https?:/.test(req.url()))errors.push(req.url())});
  await p.goto(process.argv[2]||file);
  const output=p.locator('#output'),input=p.locator('#input');
  const example=fs.readFileSync(path.resolve(__dirname,'example.lean'),'utf8');
  assert.equal(await output.textContent(),example);
  const text=await input.inputValue();
  await input.fill(text.replace('k + k','k + 42'));
  assert.equal(await output.textContent(),example.replace('k + k','k + 42'));
  await input.evaluate(el=>{const i=el.value.indexOf('k + 42');el.setSelectionRange(i,i+1);el.dispatchEvent(new Event('select'))});
  assert.match(await p.locator('mark').innerText(),/k \+ 42/);
  await input.fill(text.replace('Conclude.','Invent evidence.'));
  assert.equal(await output.textContent(),'');assert(await p.locator('#save').isDisabled());
  await p.locator('#reset').click();assert.equal(await output.textContent(),example);
  await p.locator('#file').setInputFiles(path.join(__dirname,'editions/U03/base.cnl'));
  await p.waitForFunction(()=>document.querySelector('#output').textContent.includes('ContinuousOn'));
  assert.equal(await output.textContent(),fs.readFileSync(path.join(__dirname,'editions/U03/base.lean'),'utf8'));
  for(const width of [390,1450]){
   await p.setViewportSize({width,height:800});
   assert(await p.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth));
  }
  assert.deepEqual(errors,[]);console.log('PASS example, changed term, source highlight, rejection, reset, loaded U03, desktop and mobile.');
 }finally{await browser.close()}
})().catch(err=>{console.error(err.message.slice(0,200),err.stack.split('\n').slice(-2));process.exitCode=1});
