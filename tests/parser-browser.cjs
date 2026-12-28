'use strict';
const {chromium}=require('playwright'),assert=require('node:assert/strict');
const url=process.argv[2]||'http://127.0.0.1:4173/';
(async()=>{
 const browser=await chromium.launch();
 try{
  const p=await browser.newPage({viewport:{width:1370,height:850}}),errors=[];
  p.setDefaultTimeout(45000);
  p.on('pageerror',error=>errors.push(error.message));
  const l=s=>p.locator(s);
  await p.goto(url+'?left=text&right=cnl&check='+Date.now()+'#U03.06');
  await l('[data-parse="06"]').click();
  assert.match(await l('#parse-status').innerText(),/Implies/);
  const input=l('#parse-input'),original=await input.inputValue();
  const tree=async()=>JSON.parse(await l('#parse-out > pre').last().innerText());
  const a=await tree();
  await input.fill(original.replace(' = y',' < y'));await l('#parse-run').click();
  const b=await tree();assert.notDeepEqual(a.args,b.args);
  assert.match(JSON.stringify(b),/"op":"<"/);
  await input.fill('Then $a+=$.');await l('#parse-run').click();assert.match(await l('#parse-status').innerText(),/Unsupported/);
  await l('#parse-reset').click();assert.equal(await input.inputValue(),original);await l('#parse-close').click();
  await l('#definitions').click();
  const terms=await l('.def h3').allTextContents();
  assert.deepEqual(terms,['ℝ · Real','Closed interval','Open interval','Continuity on a set']);
  await l('#document').click();
  await p.evaluate(()=>location.hash='U08.55');await l('[data-parse="55"]').click();
  for(const mode of ['cnl','expandedCnl']){
    await l('#parse-mode').selectOption(mode);const c=await tree();
    assert.equal(c.calc.edges[1].hints[0].payload.domain.op,'×');
  }
  await l('#parse-close').click();await p.evaluate(()=>location.hash='U08.56');await l('[data-parse="56"]').click();
  assert.equal((await tree()).calc.edges[2].hints[0].payload.pattern,'UniformConvergence');
  await l('#parse-close').click();
  await p.evaluate(()=>location.hash='U18');await l('#paper1 .unit.draft').first().click();
  await l('[data-parse].unsupported').click();assert.match(await l('#parse-status').innerText(),/Unsupported/);
  await l('#parse-close').click();
  await p.goto(url+'controlled-english.html?check='+Date.now()+'#implementation');await l('#coverage table').first().waitFor();
  assert.equal(await l('#coverage details table tr').count(),51);
  assert.match(await l('#aggregates').innerText(),/Integrals/);
  if(url.includes('127.0.0.1')){
    await p.goto(url+'?local=1#U01.01');await l('#edition-button').click();await l('#original img').evaluate(el=>el.decode());
    assert.match(await l('#original img').getAttribute('src'),/U01-151/);
    await l('#leave-source').click();assert.equal(await l('.gap').count(),0);
    await p.evaluate(()=>location.hash='R03');await l('#paper0 .illustration').first().evaluate(el=>el.decode());
  }
  assert.deepEqual(errors,[]);console.log('Live parser mutations, diagnostics, U03 vocabulary, U08 hints, coverage and source modes passed',url);
 }finally{await browser.close()}
})().catch(err=>{console.error(err);process.exit(1)});
