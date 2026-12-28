const {chromium}=require('playwright');
const assert=require('node:assert/strict');
const url=process.argv[2]||'http://127.0.0.1:4173/';
const local=process.argv.includes('--local');
(async()=>{
 const browser=await chromium.launch();
 try{
  const p=await browser.newPage({viewport:{width:1440,height:910}}),errors=[];
  p.setDefaultTimeout(45000);
  p.on('pageerror',err=>errors.push(err.message));
  p.on('response',resp=>{if(resp.status()>=400)errors.push([resp.status(),resp.url()]);});
  await p.goto(url+'?'+(local?'local=1&':'')+'left=text&right=expandedCnl#U03.X03');
  await p.waitForSelector('#paper1 .addition');
  const loc=s=>p.locator(s);
  const set=(i,v)=>loc('#view'+i).selectOption(v);
  const selected=async (i,id)=>assert.equal(await loc('#paper'+i+' .chosen[data-atom="'+id+'"]').count(),1,id);
  await selected(0,'U03.05');await selected(1,'U03.X03');
  assert.match(await loc('#inspector').innerText(),/Insertion after U03.05/);
  await set(0,'expanded');await selected(0,'U03.X03');
  await loc('#next').click();await selected(0,'U03.X04');await selected(1,'U03.X04');
  await loc('#definitions').click();await loc('#document').click();await selected(0,'U03.X04');
  await loc('#atoms').uncheck();
  for(const i of [0,1]){
    await loc('#paper'+i+' [data-atom="U03.X02"]').hover();
    assert.equal(await loc('#paper'+(1-i)+' .active[data-atom="U03.X02"]').count(),1);
  }
  await set(1,'cnl');
  await loc('#paper0 [data-atom="U03.X03"]').hover();
  assert.equal(await loc('#paper1 .active[data-atom="U03.05"]').count(),1);
  await loc('#paper1 [data-atom="U03.05"]').hover();
  assert.equal(await loc('#paper0 .related').count(),5);
  await p.mouse.move(1,1);
  const ids=await p.evaluate(()=>catalog.map(x=>x.id));
  // Warm the same HTTP cache used by the reader. Each document is still
  // selected through its real hash route and rendered by the page.
  await p.evaluate(async ids=>{
    for(let i=0;i<ids.length;i+=5)await Promise.all(ids.slice(i,i+5).flatMap(id=>
      ['proofs/','definitions/'].map(path=>json(path+id+'.json'))));
  },ids);
  let total=0,count=0;
  for(const id of ids){
    await p.evaluate(id=>{location.hash=id;},id);
    await p.waitForSelector('#paper0 [data-atom^="'+id+'."]');
    if(local)assert.equal(await p.evaluate(()=>proof.kind),'source',id+' requires author text');
    const stats=await p.evaluate(()=>{
      const keys=['text','cnl','expanded','expandedCnl'];
      const ensure=(ok,msg)=>{if(!ok)throw Error(entry.id+' '+msg);};
      const read=i=>units(i).map(el=>[el.dataset.atom,el.innerHTML]);
      for(const i of [0,1]){
        ensure([...$('view'+i).options].map(o=>o.value).join()===[...keys,...(edition?['typed','expandedTyped']:[]),'lean'].join(),'menu');
        const base={};
        for(const key of keys){
          switchView(i,key);
          const rows=read(i),field=modes[key].field;
          const nodes=Alignment.project(proof,key);
          ensure(rows.length===nodes.length,'omissions');
          ensure(rows.every(([a],j)=>a===entry.id+'.'+nodes[j].id),'address order');
          ensure(!$('paper'+i).querySelector('.katex-error'),'math render');
          if(!expanded(i))base[field]=rows;
          else ensure(JSON.stringify(base[field])===JSON.stringify(rows.filter((_,j)=>!nodes[j].after)),'erasure');
        }
      }
      for(const s of proof.steps.filter(t=>t.after)){
        for(const i of [0,1]){
          const el=item(i,s.index);
          ensure(el.dataset.after===entry.id+'.'+s.after,'anchor '+s.id);
          ensure(el.dataset.atom===entry.id+'.'+s.id,'link '+s.id);
        }
      }
      return proof.insertions.length;
    });
    total+=stats;count+=4;
    if(['U03','U08','G13','R10','R16'].includes(id)){
      for(const a of ['text','cnl','expanded','expandedCnl'])for(const b of ['text','cnl','expanded','expandedCnl']){
        await set(0,a);await set(1,b);
        await p.evaluate(()=>{
          const extra=proof.steps.find(s=>s.after);
          const sender=expanded(0)?0:expanded(1)?1:0;
          const el=item(sender,extra.index);
          el.dispatchEvent(new PointerEvent('pointerover',{bubbles:true}));
          const dest=item(1-sender,Number(el.dataset.i));
          if(!dest.classList.contains('active')&&!dest.classList.contains('context'))throw Error('missing peer '+entry.id);
        });
      }
      await set(0,'text');await set(1,'expandedCnl');
      for(const [i,t] of [[0,.5],[1,.68],[0,.3],[1,.22]]){
        await p.evaluate(([i,t])=>{const el=$('paper'+i);el.scrollTop=t*ymax(el);},[i,t]);
        await p.waitForTimeout(100);
        const info=await p.evaluate(()=>[0,1].map(i=>[anchorAt(i).j,$('paper'+i).scrollTop,ymax($('paper'+i))]));
        if(info.every(x=>x[2]>500))assert(Math.abs(info[0][0]-info[1][0])<8,id+' '+JSON.stringify(info));
      }
    }
  }
  if(local){
    const files=await p.evaluate(()=>Object.values(localIndex).flatMap(d=>d.pages.map(pg=>pg.image)));
    for(let i=0;i<files.length;i+=6)await p.evaluate(async names=>Promise.all(names.map(async name=>{
      const img=new Image();img.src='.local/pages/'+name;await img.decode();
      if(img.naturalHeight<1000)throw Error('Missing page '+name);
    })),files.slice(i,i+6));
    console.log(files.length,'local source pages decoded');
  }
  assert.equal(count,200);assert.deepEqual(errors,[]);
  console.log({readings:count,insertions:total,pairedSelectors:80,errors});
 }finally{await browser.close();}
})().catch(err=>{console.error(err);process.exit(1)});
