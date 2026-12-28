'use strict';
// Run with the same local server and Playwright installation as browser.cjs.
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const {chromium}=require('playwright'), A=require('../alignment.js'), L=require('../lean-pane.js');
const manifest=require('../experiments/roundtrip.json'), doc=A.prepare(require('../proofs/U03.json'));
const source=fs.readFileSync(path.join(__dirname,'../experiments/Bolzano.lean'),'utf8');
const state=L.prepare(doc,manifest,source);
assert.deepEqual(state.byId.get('E01').lines,[8]);
const reading=require('../experiments/picard/reading.json'), ode=A.prepare(require('../proofs/U08.json'));
const picard=fs.readFileSync(path.join(__dirname,'../experiments/picard/Picard.lean'),'utf8');
const partial=L.prepare(ode,reading,picard,'U08');
assert.deepEqual([...partial.byId.keys()],['54','55','56','57']);
assert.deepEqual([...partial.byId.values()].flatMap(r=>r.lines),reading.links.map(l=>l.leanLine));
assert.equal(partial.notes.size,19);
assert.throws(()=>L.prepare(ode,reading,picard+' ','U08'),/differs/);
const invalid=structuredClone(reading);invalid.links[1].source.operator.start++;
assert.throws(()=>L.prepare(ode,invalid,picard,'U08'),/span/);
const incorrect=structuredClone(reading);incorrect.links[1].leanLine++;
assert.throws(()=>L.prepare(ode,incorrect,picard,'U08'),/matching Lean command/);
assert.equal(Object.keys(A.modes).length,4);
assert.equal(state.byId.size,doc.steps.length);
assert.throws(()=>L.prepare(doc,manifest,source+' '),/differs/);
const changed=fn=>{const m=structuredClone(manifest);fn(m);return m;};
assert.throws(()=>L.prepare(doc,changed(m=>m.rows[1].cnl+='!'),source),/out of date/);
assert.throws(()=>L.prepare(doc,changed(m=>m.rows[1].ranges[0].end=source.length+1),source),/span/);
assert.throws(()=>L.prepare(doc,changed(m=>m.rows[1].verified=false),source),/unverified/);
const base=process.argv[2]||'http://127.0.0.1:4173/';
const local=process.argv.includes('--local')?'local=1&':'';
(async()=>{
 const browser=await chromium.launch();
 try{
  const p=await browser.newPage({viewport:{width:1290,height:790}}),errors=[];
  p.setDefaultTimeout(10000);p.on('pageerror',e=>errors.push(e.message));
  const open=(left,right,id)=>p.goto(base+'?pilot=1&'+local+'left='+left+'&right='+right+'#U03.'+id);
  const el=s=>p.locator(s),set=(i,v)=>el('#view'+i).selectOption(v);
  const loaded=i=>p.waitForSelector('#paper'+i+' .lean-source');
  const unit=(i,id)=>el('#paper'+i+' [data-atom="U03.'+id+'"]').first();
  const marker=(i,id,k='active')=>el('#paper'+i+' .'+k+'[data-atom="U03.'+id+'"]').count();
  const mouseOff=()=>p.mouse.move(1,1);
  await open('cnl','lean','03');await loaded(1);
  for(const i of [0,1]){
    assert.equal(await el('#view'+i+' option').count(),5);
    assert.equal(await el('#view'+i+' option[value=lean]').textContent(),'Human Lean');
    assert(await marker(i,'03','chosen'));
  }
  assert.match(await el('#pane1 .panehead').innerText(),/Expanded CNL · 27 open goals/);
  assert.equal(await el('#paper1 code').textContent(),source);
  assert.match(await el('#inspector a').first().getAttribute('href'),/left=cnl&right=lean#U03\.03/);
  assert.equal(await el('#paper1 code').innerText(),source);
  const intervals=await p.evaluate(()=>Array.from(document.querySelectorAll('#paper1 .lean-range'),e=>
    [Number(e.dataset.start),Number(e.dataset.end),e.textContent,e.dataset.indices.split(' ').map(Number)]));
  for(const [a,b,text] of intervals)assert.equal(text,source.slice(a,b));
  for(const [i,s] of doc.steps.entries()){
    const row=state.byId.get(s.id);
    const got=intervals.filter(r=>r[3].includes(i)).map(r=>r[2]).join('');
    assert.equal(got,[...row.ranges].sort((a,b)=>a.start-b.start).map(r=>source.slice(r.start,r.end)).join(''),s.id);
  }
  await el('#atoms').uncheck();
  await unit(0,'03').hover();assert(await marker(1,'03'));assert(await marker(1,'04'));
  await unit(1,'04').hover();assert(await marker(0,'03'));assert(await marker(0,'04'));
  await unit(1,'04').click();await mouseOff();
  assert(await marker(0,'04','chosen'));assert.equal(await marker(0,'03'),0);
  await unit(0,'E01').hover();
  assert.equal(await el('#paper1 [data-line="8"] .active[data-atom="U03.E01"]').count(),1);
  await unit(0,'N').hover();assert.match(await el('#lean-key1').innerText(),/No Human Lean emitted/);
  assert.equal(await el('#paper1 .active').count(),0);
  await set(0,'expandedCnl');
  await unit(0,'X04').hover();assert.equal(await marker(1,'X04'),2);
  await unit(1,'05').click();await unit(1,'05').click();await mouseOff();
  assert(await marker(0,'X05','chosen'));
  await set(0,'cnl');assert(await marker(0,'05','chosen'));
  await set(0,'lean');await loaded(0);assert.equal(await el('#paper0 code').textContent(),source);
  await set(1,'expanded');await unit(0,'09').click();await mouseOff();
  assert(await marker(1,'09','chosen'));
  const link=await el('#inspector .inspecthead a').last().getAttribute('href');
  assert.match(link,/left=lean&right=expanded#U03\.09/);
  await p.goto(link);await loaded(0);
  await el('#definitions').click();await el('#document').click();
  assert(await marker(1,'09','chosen'));
  await el('#atoms').uncheck();await mouseOff();
  for(const [sender,fraction] of [[0,.77],[1,.21],[0,.49],[1,.84]]){
    const before=await p.evaluate(i=>$('paper'+(1-i)).scrollTop,sender);
    await p.evaluate(([i,t])=>{const e=$('paper'+i);e.scrollTop=t*ymax(e);},[sender,fraction]);
    await p.waitForTimeout(100);
    const [after,first,second]=await p.evaluate(i=>[$('paper'+(1-i)).scrollTop,anchorAt(0).j,anchorAt(1).j],sender);
    assert.notEqual(after,before,'other pane follows the scroll');
    assert(Math.abs(first-second)<10,'linked positions differ: '+[first,second]);
  }
  await p.evaluate(()=>{location.hash='U08.55';});await p.waitForSelector('#paper0 [data-atom="U08.55"]');
  assert.match(await el('#pane0 .panehead').innerText(),/U08.54–57 only · 24 open goals/);
  assert.equal(await el('#paper0 code').textContent(),picard);
  assert.deepEqual(await el('#paper0 .lean-range').evaluateAll(nodes=>nodes.map(e=>[e.dataset.atom,+e.parentElement.dataset.line])),
    reading.links.map(link=>['U08.'+link.source.operator.clause,link.leanLine]));
  const u=(i,id)=>el('#paper'+i+' [data-atom="U08.'+id+'"]');
  for(const id of ['54','55','56','57']){
    await u(1,id).hover();
    assert.equal(await el('#paper0 .active').count(),id==='57'?2:1);
    await u(0,id).first().click();await mouseOff();
    assert.equal(await el('#paper1 .chosen[data-atom="U08.'+id+'"]').count(),1);
  }
  await u(1,'58').hover();
  assert.match(await el('#lean-key0').innerText(),/No Human Lean emitted/);
  assert.equal(await el('#paper0 .active').count(),0);
  await el('#paper0 [data-line="14"] .lean-scaffold').hover();
  assert.match(await el('#lean-key0').innerText(),/Open condition/);
  await el('#pane0 .lean-partial a').click();await mouseOff();
  assert.equal(await el('#paper1 .chosen[data-atom="U08.54"]').count(),1);
  await set(1,'lean');await set(0,'expandedCnl');
  await u(1,'57').last().click();await mouseOff();
  assert.equal(await el('#paper0 .chosen[data-atom="U08.57"]').count(),1);
  // A wrapped inline span's bounding-box centre can be in the following atom.
  const point=await u(0,'X24').evaluate(span=>{
    span.scrollIntoView({block:'center'});
    for(const r of span.getClientRects()){
      const x=r.left+r.width/2,y=r.top+r.height/2;
      if(r.width>2&&span.contains(document.elementFromPoint(x,y)))return {x,y};
    }
  });
  assert(point);await p.mouse.move(point.x,point.y);
  await p.waitForFunction(()=>proof.steps[hover]?.id==='X24');
  assert.equal(await el('#paper1 .active').count(),0);
  await el('#atoms').uncheck();
  await u(1,'55').first().hover();assert.equal(await el('#paper0 .active').count(),4);
  await set(0,'lean');await set(1,'text');
  await p.evaluate(()=>{location.hash='U01';});await p.waitForSelector('#paper0 .lean-empty');
  assert.match(await el('#paper0').innerText(),/No mapped Human Lean/);
  assert.equal(await el('#paper0 .lean-range').count(),0);
  await set(0,'text');assert(await el('#paper0 .unit').count());
  await p.setViewportSize({width:390,height:844});await open('lean','text','09');await loaded(0);
  assert(await p.evaluate(()=>[0,1].every(i=>{const p=$('paper'+i),el=item(i,selected);
    const r=el.getBoundingClientRect(),b=p.getBoundingClientRect();
    return p.scrollWidth<=p.clientWidth+1&&r.bottom>b.top&&r.top<b.bottom;})));
  // A stale local server or partial rebuild must fail closed in the UI too.
  await p.route('**/experiments/Bolzano.lean',r=>r.fulfill({body:source+' ',contentType:'text/plain'}));
  await p.setViewportSize({width:1180,height:800});
  await open('text','lean','04');await p.waitForSelector('#paper1 .lean-empty p',{state:'attached'});
  assert.match(await el('#paper1').innerText(),/differs/);
  assert.equal(await el('#paper1 code').count(),0);
  assert.deepEqual(errors,[]);
  console.log('Human Lean source equality, clause ranges, shared spans, both panes, scrolling, links, mobile layout and stale-data rejection passed.');
 }finally{await browser.close();}
})().catch(err=>{console.error(err);process.exit(1);});
