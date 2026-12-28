'use strict';
const {chromium}=require('playwright'),assert=require('node:assert/strict');
const site=process.argv[2]||'http://127.0.0.1:4173/';
(async()=>{
 const browser=await chromium.launch();
 try{
  const p=await browser.newPage();p.setDefaultTimeout(40000);
  const seen=new Set(),base='https://github.com/lemma-farm/ControlledNaturalLanguage/blob/main/experiments/';
  for(const [id,names] of [['U03.03',['Bolzano.lean','Sign.lean','Deferred.lean','translate.cjs','U03Auto.lean','SignControl.lean','U03Deferred.lean','README.md']],['U08.55',['picard/Picard.lean','picard/reading.json','CalcU08.lean','README.md']]]){
   await p.goto(site+'?pilot=1&lean='+Date.now()+'#'+id);
   await p.waitForSelector('.lean-links a');
   const links=await p.locator('.lean-links a').evaluateAll(as=>as.map(a=>a.href));
   const expected=names.map(name=>base+name);
   if(id.startsWith('U03'))expected.unshift(new URL('roundtrip.html',p.url()).href);
   assert.deepEqual(links,expected);
   for(const name of names)seen.add(name);
  }
  if(site.startsWith('https:'))await Promise.all([...seen].map(async name=>{
   // GitHub limits HTML blob requests. Verify the same files via Pages and the Git tree.
   const response=await p.request.get(site+'experiments/'+name+'?check='+Date.now());
   assert.equal(response.status(),200);assert.equal(await response.text(),require('fs').readFileSync('experiments/'+name,'utf8'));
  }));
  console.log(site,'Checked reader links and experiment files', [...seen]);
 }finally{await browser.close()}
})().catch(err=>{console.error(err);process.exit(1)});
