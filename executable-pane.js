'use strict';
// The exact compiler input is the only source of characters in the code block.
// Addresses supply selection and provenance. No address carries semantics.
const ExecutablePane=(()=>{
 function render(paper,i,doc,id,reading){
  const code=document.createElement('code'),pre=document.createElement('pre');
  pre.className='cnl-source';pre.setAttribute('aria-label','Standalone controlled mathematics');
  const text=reading.document;
  const ranges=new Map();
  for(const row of reading.rows){
   const step=doc.byId.get(row.id);
   for(const {start,end} of row.controlled){
    if(!ranges.has(start))ranges.set(start,{start,end,owners:[]});
    const item=ranges.get(start);
    if(!step||end!==item.end||end<=start||start<0||end>text.length)throw Error('Stale controlled range');
    item.owners.push(step);
   }
  }
  let cursor=0;
  for(const {start,end,owners} of [...ranges.values()].sort((a,b)=>a.start-b.start)){
   if(cursor>start)throw Error('Overlapping controlled ranges');
   const span=document.createElement('span'),s=owners[0];
   span.className='unit cnl-range'+(s.after?' addition':'');
   span.dataset.i=s.index;span.dataset.indices=owners.map(t=>t.index).join(' ');
   span.dataset.atom=id+'.'+s.id;span.dataset.start=start;span.dataset.end=end;
   span.dataset.sentence=s.sentence||s.id;span.dataset.op=s.op;
   if(s.after)span.dataset.after=id+'.'+s.after;
   span.title=owners.map(t=>id+'.'+t.id).join(' · ')+(owners.length>1?' · Click again to cycle':'');
   span.textContent=text.slice(start,end);
   code.append(text.slice(cursor,start),span);cursor=end;
  }
  code.append(text.slice(cursor));pre.append(code);paper.classList.add('cnl-paper');paper.replaceChildren(pre);
  const bar=document.createElement('div');bar.className='cnl-actions';
  const notice=document.createElement('small');notice.setAttribute('role','status');
  function button(label,key,fn){
   const el=document.createElement('button');el.id=key+'-cnl'+i;el.textContent=label;el.onclick=fn;bar.append(el);return el;
  }
  function check(){
   const {compiler,language}=globalThis.CNLCompiler;
   const result=compiler.compile(language.parse(code.textContent));
   if(code.textContent!==text||result.code!==reading.code)throw Error('Displayed CNL differs from the checked edition.');
   notice.textContent=reading.check?.compiled?'Exact match to checked Lean':'Matches draft · unchecked';
   return result;
  }
  let presentation;
  const toggle=button('Typeset','typeset',()=>{
   const before=paper.querySelector('.chosen')||paper.querySelector('.active');
   const pos=before?.dataset.start,ratio=paper.scrollTop/Math.max(1,paper.scrollHeight-paper.clientHeight);
   if(pre.isConnected){
    if(!presentation){
     presentation=document.createElement('article');presentation.className='math-cnl';
     presentation.append(globalThis.MathematicalCNL.render(code.textContent));
     const markers=new Map([...code.querySelectorAll('.cnl-range')].map(e=>[e.dataset.start,e]));
     for(const line of presentation.children){
      const src=markers.get(line.dataset.start);
      if(!src)continue;
      if(src.dataset.end!==line.dataset.end)throw Error('Typeset sentence has changed scope');
      line.classList.add(...src.classList);
      for(const [name,value] of Object.entries(src.dataset))line.dataset[name]=value;
      markers.delete(line.dataset.start);
     }
     if(markers.size)throw Error('A controlled sentence is missing from presentation');
    }
    paper.replaceChildren(presentation);toggle.textContent='Show source';
    notice.textContent='Mathematical presentation · exports use source';
   }else{
    paper.replaceChildren(pre);toggle.textContent='Typeset';check();
   }
   highlight();
   if(pos)paper.querySelector('[data-start="'+pos+'"]')?.scrollIntoView({block:'nearest'});
   else paper.scrollTop=ratio*(paper.scrollHeight-paper.clientHeight);
  });
  button('Copy','copy',async()=>{
   check();
   try{await navigator.clipboard.writeText(code.textContent);notice.textContent='Copied complete CNL'}
   catch{
    if(!pre.isConnected)toggle.click();
    const r=document.createRange(),s=window.getSelection();r.selectNodeContents(code);s.removeAllRanges();s.addRange(r);
    notice.textContent='Text selected · use Copy';
   }
  });
  button('Save .cnl','download',()=>{
   check();
   const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([code.textContent],{type:'text/plain;charset=utf-8'}));a.download=id+'-'+reading.basis+'.cnl';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),1000);
  });
  button('Recompile','check',()=>{const r=check();notice.textContent+=' · '+r.trace.length+' operations'});
  bar.append(notice);paper.before(bar);
  check();
 }
 return {render};
})();
