const {chromium}=require('playwright'),assert=require('node:assert/strict');
const url=process.argv[2]||'http://127.0.0.1:4173/';
(async()=>{const browser=await chromium.launch();
try{
const p=await browser.newPage({viewport:{width:1366,height:840}}),errors=[];
p.on('pageerror',e=>errors.push(e.message));p.on('response',r=>{if(r.status()>=400)errors.push([r.status(),r.url()])});
p.setDefaultTimeout(45000);
await p.goto(url+'?left=text&right=cnl&check='+Date.now()+'#U03');await p.waitForSelector('#paper0 .unit');
const loc=s=>p.locator(s),cnt=s=>loc(s).count(), go=async id=>{await p.evaluate(id=>location.hash=id,id);await p.waitForSelector('#paper0 [data-atom^="'+id+'."]')};
assert.equal(await cnt('.item'),50);assert.equal(await cnt('.context,.active'),0);
await loc('#search').fill('bezout');assert.equal(await cnt('.item'),1);await loc('#clear').click();
for(const [id,value,n] of [['level','R',16],['length','short',8],['topic','Graph theory',2]]){
await loc('#'+id).selectOption(value);assert.equal(await cnt('.item'),n);}
await loc('#clear').click();await loc('#pilots').check();assert.equal(await cnt('.item'),require('../catalog.json').filter(x=>x.authorText).length);await loc('#clear').click();
await loc('#about').click();assert.match(await loc('#details').innerText(),/What to tag/);await loc('#close').click();
for(const i of [0,1]){
  for(const name of ['N','T01','T02','T03','T04','T05','T06','T07']){
    const span=loc('#paper'+i+' [data-atom="U03.'+name+'"]');
    await span.evaluate(el=>{

      el.dispatchEvent(new PointerEvent('pointerover',{bubbles:true}));
    });
    assert.equal(await cnt('#paper'+(1-i)+' .active[data-atom="U03.'+name+'"]'),1,name);
    assert.equal(await cnt('#paper'+(1-i)+' .active'),1);
  }
  for(const name of ['T04','T05']){
    const point=await loc('#paper'+i+' [data-atom="U03.'+name+'"]').evaluate(el=>{const r=[...el.getClientRects()].find(r=>r.width>15);return [r.left+8,r.top+r.height/2]});
    await p.mouse.move(...point);
    assert.equal(await cnt('#paper'+(1-i)+' .active[data-atom="U03.'+name+'"]'),1,'real pointer '+name);
    await p.mouse.click(...point);
    assert.equal(await cnt('.chosen[data-atom="U03.'+name+'"]'),2);
    await loc('#atoms').uncheck();
  }
}
for(const side of [0,1]){
 const other=1-side;
 for(const n of ['01','07']){
  const atom=loc('#paper'+side+' [data-atom="U03.'+n+'"]');
  await atom.hover();assert.equal(await cnt('#paper'+other+' .proof .active'),2);
  await atom.click();assert.equal(await cnt('#paper'+other+' .proof .active'),1);
  await loc('#atoms').uncheck();
 }
}
for(const side of [0,1]){
 const c=await loc('#paper'+side+' .proof').innerText();assert(!c.includes('continuous'));assert(!c.includes('continuity'));
 assert.match(await loc('#paper'+side+' .theorem').innerText(),/Bolzano’s intermediate value theorem/);
}
console.log('theorem and proof sentence/atom hover, click, alignment verified on both sides');

for(const i of [0,1]){
  await loc('#paper'+i+' .proof .unit').nth(i?7:4).hover();
  assert.equal(await cnt('#paper'+(1-i)+' .active'),i?2:3);
}
await loc('#paper0 .proof .unit').nth(3).click();await p.mouse.move(1,1);
assert.equal(await cnt('.active'),2);assert.match(await loc('#inspector').innerText(),/U03.04/);
await loc('#next').click();assert.match(await loc('#inspector').innerText(),/U03.05/);
await p.keyboard.press('ArrowLeft');assert.match(await loc('#inspector').innerText(),/U03.04/);
for(const i of [0,1])for(const mode of ['cnl','text']){
  await loc('#view'+i).selectOption(mode);assert.equal(await cnt('#paper'+i+' .unit'),21);
  assert.equal(await cnt('#paper'+i+' .chosen[data-atom="U03.04"]'),1);
}
await loc('#view1').selectOption('cnl');
await loc('#definitions').click();assert.match(await loc('#dictionary').innerText(),/Let \{x\} be a real number/);

await loc('#document').click();assert.equal(await loc('#view1').inputValue(),'cnl');
assert.equal(await cnt('.chosen'),2);
await loc('#atoms').uncheck();
await go('U08');await p.evaluate(()=>document.fonts.ready);

for(const [i,t] of [[0,.45],[1,.77],[0,.25],[1,.55]]){
 await p.evaluate(([i,t])=>{const el=document.getElementById('paper'+i);el.scrollTop=t*(el.scrollHeight-el.clientHeight)},[i,t]);
 await p.waitForTimeout(140);
 const positions=await p.evaluate(()=>[0,1].map(i=>[anchorAt(i).j,document.getElementById('paper'+i).scrollTop]));
 console.log('sync',positions);assert(Math.abs(positions[0][0]-positions[1][0])<4);assert(positions[0][1]>0&&positions[1][1]>0);
}
await loc('#view1').selectOption('text');await p.waitForTimeout(150);
let pos=await p.evaluate(()=>[anchorAt(0).j,anchorAt(1).j]);assert(Math.abs(pos[0]-pos[1])<=2);
await loc('#definitions').click();await loc('#document').click();assert.equal(await loc('#view1').inputValue(),'text');
await loc('#view1').selectOption('cnl');
console.log('filters, clicks, both directions, mode and vocabulary passed');
let total=0;const ids=await p.evaluate(()=>catalog.map(x=>x.id));
for(const id of ids){
 await go(id);const count=await cnt('#paper0 .unit');
 assert(count>1,id);total+=count;assert.equal(await cnt('.katex-error'),0,id);
 await p.evaluate(()=>{showAtoms(true);selectAtom(visibleSteps().at(-1).index)});
 assert.equal(await cnt('#paper0 .chosen'),1,id);assert.match(await loc('#inspector').innerText(),new RegExp(id));
 assert.equal(await cnt('.katex-error'),0,id);
 assert(await cnt('#dictionary .def')>0,id);
 const overflow=await p.evaluate(()=>{const el=document.getElementById('paper0');return el.scrollWidth-el.clientWidth});
 if(overflow>3)console.log(id,'paper overflow',overflow);
}
console.log('Browsed',ids.length,'proofs;',total,'atoms');assert(total>=1660);
await p.setViewportSize({width:390,height:844});await go('U03');await loc('#atoms').uncheck();
await loc('#menu').click();await loc('.item[href="#U08"]').click();await p.waitForSelector('[data-atom="U08.01"]');assert(!await loc('aside').isVisible());
assert.deepEqual(errors,[]);console.log('Mobile and console checks passed',url);
}finally{await browser.close()}})().catch(e=>{console.error(e);process.exit(1)})
