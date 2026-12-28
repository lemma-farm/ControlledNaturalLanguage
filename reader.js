'use strict';
const $ = id => document.getElementById(id);
const levels = {U:'Undergraduate', G:'Graduate', R:'Research'};
const kinds = {source:'Source text', reconstruction:'Independent reconstruction', adaptation:'Adaptation', sketch:'Proof sketch'};
const modes = {text:'Natural Language', cnl:'Controlled Natural Language', lean:'Lean Human Proofs'};
const pilots = ['U03','U08','U01'];
let catalog, vocab, entry, proof, defs, selected=-1, hover=-1, request=0;
const views = ['text','cnl'];
const saved = [null,null];
const escapeHTML = s => String(s).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;');
const json = async path => {
  const response = await fetch(path+'?v=3');
  if (!response.ok) throw new Error(path+' · '+response.status);
  return response.json();
};
const mathCache=new Map();
function typeset(s){
  return s.split(/(\$\$[\s\S]*?\$\$|\$[^$]+?\$)/g).map((part,i)=>{
    if(i%2===0) return escapeHTML(part).replace(/^([.,!?])/, '\u2060$1');
    if(!mathCache.has(part)){
      const n=part.startsWith('$$')?2:1;
      mathCache.set(part,katex.renderToString(part.slice(n,-n),{displayMode:n===2,throwOnError:false,trust:false}));
    }
    return mathCache.get(part);
  }).join('');
}
const pageLabel = x => (x.length===1?'p. ':'pp. ')+x.pages;
const ext = (href,label) => '<a href="'+escapeHTML(href)+'" target="_blank" rel="noopener">'+escapeHTML(label)+' ↗</a>';
const clean = s => s.normalize('NFD').replace(/\p{Diacritic}/gu,'').toLowerCase();
function list(){
  const q=clean($('search').value.trim()).split(/\s+/);
  const items=catalog.filter(x=>
    (!$('level').value||x.id[0]===$('level').value) &&
    (!$('topic').value||x.topic===$('topic').value) &&
    (!$('length').value||($('length').value==='short')===(x.length<=4)) &&
    (!$('pilots').checked||pilots.includes(x.id)) &&
    q.every(word=>clean(Object.values(x).join(' ')).includes(word)));
  $('count').textContent=items.length+' of '+catalog.length;
  $('results').innerHTML=Object.entries(levels).map(([k,name])=>{
    const group=items.filter(x=>x.id[0]===k);
    if(!group.length)return '';
    return '<div class="group">'+name+' · '+group.length+'</div>'+group.map(x=>
      '<a class="item" href="#'+x.id+'" '+(entry?.id===x.id?'aria-current="page"':'')+'><div><b>'+x.id+'</b>'+x.topic+' · '+x.length+(x.length===1?' page':' pages')+(pilots.includes(x.id)?'<em>CNL</em>':'')+'</div><strong>'+escapeHTML(x.title)+'</strong></a>').join('');
  }).join('') || '<div class="empty">No matches. Try another term or reset the filters.</div>';
}
function meta(){
  const x=entry;
  $('meta').innerHTML='<div class="headrow"><span class="id">'+x.id+'</span><span class="level">'+levels[x.id[0]]+' ·</span>'+x.topic+' · '+pageLabel(x)+ext(x.url,'Original PDF')+'</div><h1>'+escapeHTML(x.title)+'</h1><div class="source"><span>'+escapeHTML(x.author+' · '+x.source+' · '+x.section)+'</span><button id="about">Source &amp; tags +</button></div>';
  $('about').onclick=()=>$('info').showModal();
  $('details').innerHTML='<h2>'+x.id+' · '+escapeHTML(x.title)+'</h2><p>'+escapeHTML(x.author+' · '+x.source)+'</p><p>'+escapeHTML(pageLabel(x)+' · '+x.section)+'</p><p>'+ext(x.url,'Original PDF')+(proof.tex?'　'+ext(proof.tex,'Author’s TeX'):'')+'</p><h3>Statement</h3><p>'+typeset(x.statement)+'</p><h3>What to tag</h3><p>'+escapeHTML(x.tag)+'</p><h3>'+kinds[proof.kind]+'</h3><p>'+escapeHTML(proof.credit).replace(/https:\/\/creativecommons.org\/licenses\/[\w./-]+/g,url=>ext(url,'License'))+'</p><h3>Imported results and prerequisites</h3><ul>'+proof.imports.map(t=>'<li>'+typeset(t)+'</li>').join('')+'</ul><p class="fine">Lengths count inclusive printed pages, including supporting results. Segmentation is provisional. No Lean translation has been checked.</p>';
  document.title=x.id+' · '+x.title+' — Controlled Natural Language';
}
function has(key){return proof.steps.every(s=>Boolean(s[key]));}
function pane(i){
  const key=views[i], available=has(key);
  const label=available?({text:kinds[proof.kind],cnl:'CNL pilot',lean:'Unverified outline'})[key]:'Unavailable';
  const options=Object.entries(modes).map(([k,name])=>'<option value="'+k+'" '+(k===key?'selected':'')+'>'+name+'</option>').join('');
  const panel=$('pane'+i);
  panel.innerHTML='<div class="panehead"><select aria-label="'+(i?'Right':'Left')+' representation" id="view'+i+'">'+options+'</select><small>'+label+'</small></div><div class="paper" tabindex="0" id="paper'+i+'" aria-label="'+(i?'Right':'Left')+' proof"></div>';
  const paper=$('paper'+i);
  if(!available){
    paper.innerHTML='<div class="empty" style="font:14px/1.6 system-ui"><h3>'+modes[key]+'</h3><p>This document has no '+(key==='cnl'?'aligned CNL text':'Lean Human Proofs rendering')+' yet.</p><p class="focus">What to tag</p><p>'+escapeHTML(entry.tag)+'</p><button class="readnl">Read natural language</button> '+ext(entry.url,'Original PDF')+'<p>Aligned examples　<a href="#U03">U03</a> · <a href="#U08">U08</a> · <a href="#U01">U01</a></p><p class="focus">Imported results and prerequisites</p><ul>'+proof.imports.map(t=>'<li>'+typeset(t)+'</li>').join('')+'</ul></div>';
    paper.querySelector('button').onclick=()=>switchView(i,'text');
  } else {
    const code=key==='lean';
    const source=proof.kind==='source'&&key==='text';
    function unit(s,j){
      let text=code?escapeHTML(s[key]):typeset(s[key]);
      if(entry.id==='U03'&&key==='text')text=text.replace('Lemma 3.3.7','<span class="lemma">Lemma 3.3.7</span>');
      return '<span class="unit" data-i="'+j+'" data-op="'+escapeHTML(s.op)+'" data-atom="'+entry.id+'.'+s.id+'" data-sentence="'+(s.sentence||s.id)+'">'+text+'</span>';
    }
    const offset=proof.theoremName?1:0;
    const heading=offset?unit(proof.steps[0],0):'';
    const explanation=proof.commentary?unit(proof.commentary,offset+proof.statementSteps.length):'';
    const statement=proof.statementSteps.map((s,j)=>unit(s,j+offset)).join(code?'':' ');
    let html='';
    if(code){
      html='<div class="warning">Illustrative Lean-style outline only. Helper names are placeholders. This is uncompiled and has no LeanHumanProofs dependency.</div><div class="code">'+heading+statement+explanation;
    }else{
      const title=proof.theoremName?'<b>'+escapeHTML(proof.heading||'Theorem')+'</b> ('+heading+').':'<b>Claim.</b>';
      html='<div class="theorem">'+title+' <i>'+statement+'</i>'+(proof.commentary?'<p class="note">'+explanation+'</p>':'')+'</div><div class="proof"><p><i>Proof.</i> ';
    }
    const first=offset+proof.statementSteps.length+Number(!!proof.commentary);
    proof.steps.slice(first).forEach((s,j)=>{
      const start=s.paragraph || (!s.sentence && j%4===0);
      if(j&&!code)html+=start?'</p><p>':' ';
      html+=unit(s,j+first);
    });
    if(key!=='lean')html+='<span class="qed">□</span></p>';
    paper.innerHTML='<article>'+html+'</div></article>';
  }
  $('view'+i).onchange=e=>switchView(i,e.target.value);
  paper.onpointerover=e=>{
    const el=e.target.closest('.unit');
    const k=el?Number(el.dataset.i):-1;
    if(k!==hover){hover=k;highlight();}
  };
  paper.onpointerleave=()=>{hover=-1;highlight()};
  paper.onclick=e=>{
    const el=e.target.closest('.unit');
    if(el&&!window.getSelection().toString())selectAtom(Number(el.dataset.i));
  };
  paper.onscroll=()=>sync(i);
}
const units=i=>[...$('paper'+i).querySelectorAll('.unit')];
const ymax=p=>Math.max(0,p.scrollHeight-p.clientHeight);
function anchors(i){
  const p=$('paper'+i),top=p.getBoundingClientRect().top;
  return [0,...units(i).map(el=>Math.max(0,el.getBoundingClientRect().top-top+p.scrollTop-p.clientHeight*.18)),ymax(p)];
}
function anchorAt(i){
  const p=$('paper'+i), a=anchors(i), y=p.scrollTop;
  if(a.length<3)return saved[i];
  if(y<=1)return {j:0,t:0};
  if(y>=ymax(p)-1)return {j:a.length-2,t:1};
  let j=0;
  while(j<a.length-2&&a[j+1]<=y)j++;
  return {j,t:(y-a[j])/Math.max(1,a[j+1]-a[j])};
}
function scrollToAnchor(i,anchor){
  if(!anchor)return;
  saved[i]=anchor;
  const p=$('paper'+i),a=anchors(i);
  if(a.length<3)return;
  const {j,t}=anchor;
  const y=j>=a.length-2&&t===1?ymax(p):a[j]+t*(a[j+1]-a[j]);
  p.scrollTop=Math.min(ymax(p),Math.max(0,y));
  p.ignoreAt=p.scrollTop;
}
function sync(i){
  const p=$('paper'+i);
  if(Math.abs(p.scrollTop-p.ignoreAt)<1||!p.querySelector('.unit')||!p.clientHeight)return;
  p.ignoreAt=undefined;
  const a=saved[i]=anchorAt(i);
  scrollToAnchor(1-i,a);
}
function switchView(i,key){
  const a=anchorAt(i)||anchorAt(1-i);
  views[i]=key;hover=-1;pane(i);highlight();scrollToAnchor(i,a);
  if(selected>=0)reveal(i,selected);
}
function highlight(){
  const k=hover>=0?hover:selected;
  const s=proof.steps[k], mark=$('atoms').checked;
  $('panes').classList.toggle('mark',mark);
  document.querySelectorAll('.unit').forEach(el=>{
    const index=Number(el.dataset.i);
    const same=!!s&&el.dataset.sentence===(s.sentence||s.id);
    const statement=!!s&&s.id.startsWith('T');
    el.classList.toggle('context',!mark&&statement&&same&&index!==k);
    el.classList.toggle('active',!!s&&(mark||statement?index===k:same));
    el.classList.toggle('chosen',index===selected&&mark);
  });
  $('position').textContent=(k>=0?k+1:'–')+' / '+proof.steps.length;
  $('prev').disabled=selected<=0;$('next').disabled=selected>=proof.steps.length-1;
  $('status').textContent=s?entry.id+'.'+s.id+' · '+(s.sentence?'S'+s.sentence+' · ':'')+s.op:'Hover to compare · Click to inspect';
  if(!mark)return;
  const active=s||proof.steps[0];
  const id=entry.id+'.'+active.id;
  const expansion=active.expansion?'<div class="hint"><b>Optional expansion</b> '+typeset(active.expansion)+'</div>':'';
  const hint=active.hint?'<div class="hint"><b>Optional search hint</b> “'+typeset(active.hint.wording)+'” <span>· No added assumption or goal</span></div>':'';
  $('inspector').innerHTML='<div class="inspecthead"><b>'+id+'</b><strong>'+escapeHTML(active.op)+'</strong><span>'+(/^[NTE]/.test(active.id)?'Statement':'Proof · S'+(active.sentence||active.id))+'</span><span class="fineprint">· Proposed segmentation, unverified</span><span class="spacer"></span><a href="#'+id+'">Permalink</a></div><div class="parallel"><div><small>'+kinds[proof.kind]+'</small>'+typeset(active.text)+'</div>'+(active.cnl?'<div><small>Controlled Natural Language</small>'+typeset(active.cnl)+'</div>':'')+'</div>'+hint+expansion;
}
function showAtoms(on){
  $('atoms').checked=on;
  $('inspector').hidden=!on;
  if(on&&selected<0){
    const first=units(0).length?0:1;
    selected=Math.max(0,(anchorAt(first)?.j||1)-1);
  }
  if(!on){selected=-1;hover=-1;history.replaceState(null,'','#'+entry.id);}
  highlight();
}
function reveal(i,k){
  const el=units(i)[k];if(!el)return;
  const p=$('paper'+i),box=p.getBoundingClientRect(),r=el.getBoundingClientRect();
  if(r.top<box.top||r.bottom>box.bottom)scrollToAnchor(i,{j:k+1,t:0});
}
function selectAtom(k,move=true){
  if(!proof.steps[k])return;
  hover=-1;selected=k;
  showAtoms(true);
  history.replaceState(null,'','#'+entry.id+'.'+proof.steps[k].id);
  if(move){reveal(0,k);reveal(1,k);}
}
function dictionary(){
  const x=entry, words=[...defs];
  const material=[x.statement,proof.theorem,...proof.steps.map(s=>s.text)].join(' ');
  const implicit=[];
  if(/\\mathbb\s*\{?R\b|real[- ](number|line|value)|ℝ/.test(material)||['U01','U08','G03','G04','G06','G16','R06','R15'].includes(x.id))implicit.push(vocab.real);
  if(/\\mathbb\s*\{?N\b|natural number|ℕ/.test(material))implicit.push(vocab.nat);
  if(/\\mathbb\s*\{?Z\b|integer|ℤ/.test(material))implicit.push(vocab.int);
  const all=[...implicit,...words];
  $('dictionary').innerHTML='<p class="fine">'+all.length+' direct vocabulary entries · Draft coverage. Local definitions are illustrative and uncompiled. Templates use braces for parameters.</p>'+all.map(d=>{
    const forms=d.forms||{[(/^(let|choose|take|fix) /i.test(d.phrase)?'Binder':/^(the|a|an) /i.test(d.phrase)?'Noun phrase':'Clause')]:d.phrase};
    const library=d.reference?ext(d.reference,d.reference.includes('lean-lang.org')?'Lean reference':'Mathlib source'):d.lean?'Local definition · unverified':'No library match recorded';
    return '<section class="def"><h3>'+escapeHTML(d.name)+'</h3><div class="defgrid"><div><small>'+library+'</small>'+(d.lean?'<pre>'+escapeHTML(d.lean)+'</pre>':d.reference?'<pre>'+escapeHTML(d.reference.split('#').pop())+'</pre>':'')+'</div><div><p>'+typeset(d.meaning)+'</p>'+Object.entries(forms).map(([role,form])=>'<p><span class="role">'+escapeHTML(role)+'</span>'+typeset(form)+'</p>').join('')+'</div></div></section>';
  }).join('');
  $('dictionary').scrollTop=0;
}
function toggle(definitions){
  $('workspace').hidden=definitions;$('dictionary').hidden=!definitions;
  $('document').setAttribute('aria-pressed',String(!definitions));
  $('definitions').setAttribute('aria-pressed',String(definitions));
}
async function route(){
  const [id,atom]=location.hash.slice(1).split('.');
  const x=catalog.find(t=>t.id===id)||catalog.find(t=>t.id==='U03');
  const current=++request;
  if(entry?.id!==x.id){
    const data=await Promise.all([json('proofs/'+x.id+'.json'),json('definitions/'+x.id+'.json')]);
    if(current!==request)return;
    entry=x;[proof,defs]=data;hover=selected=-1;saved.fill(null);
    const name=proof.theoremName;
    const heading=name?[{id:'N',op:'Theorem name',text:name,cnl:name,lean:'-- '+name}]:[];
    proof.steps=[...heading,...proof.statementSteps,...(proof.commentary?[proof.commentary]:[]),...proof.steps];
    meta();list();dictionary();
    $('panes').innerHTML='<section id="pane0" class="pane"></section><section id="pane1" class="pane"></section>';
    pane(0);pane(1);
    $('results').querySelector('[aria-current]')?.scrollIntoView({block:'nearest'});
  }
  const k=proof.steps.findIndex(s=>s.id===atom);
  if(k>=0){toggle(false);selectAtom(k);document.fonts.ready.then(()=>{if(current===request){reveal(0,k);reveal(1,k)}});}
  else{selected=hover=-1;showAtoms($('atoms').checked);}
}
async function start(){
  [catalog,vocab]=await Promise.all([json('catalog.json'),json('vocabulary.json')]);
  for(const t of [...new Set(catalog.map(x=>x.topic))].sort())$('topic').add(new Option(t,t));
  const controls=['search','level','length','topic','pilots'];
  controls.forEach(id=>$(id).oninput=list);
  $('clear').onclick=()=>{controls.forEach(id=>{if(id==='pilots')$(id).checked=false;else $(id).value=''});list()};
  $('close').onclick=()=>$('info').close();
  $('menu').onclick=()=>document.body.classList.toggle('compact');
  $('results').onclick=e=>{if(e.target.closest('a')&&innerWidth<=1000)document.body.classList.remove('compact')};
  $('document').onclick=()=>toggle(false);$('definitions').onclick=()=>toggle(true);
  $('atoms').onchange=e=>showAtoms(e.target.checked);
  $('prev').onclick=()=>selectAtom(selected-1);$('next').onclick=()=>selectAtom(selected+1);
  document.onkeydown=e=>{
    if($('info').open||$('workspace').hidden||/INPUT|SELECT|TEXTAREA/.test(e.target.tagName)||e.metaKey||e.altKey||e.ctrlKey)return;
    if(['ArrowRight','ArrowLeft'].includes(e.key)){e.preventDefault();selectAtom(selected+(e.key==='ArrowRight'?1:-1));}
    if(e.key==='Escape'){showAtoms(false);if(innerWidth<=1000)document.body.classList.remove('compact');}
  };
  window.onhashchange=()=>route().catch(fail);
  list();await route();
}
function fail(err){$('meta').textContent='Could not load this document. Reload to try again. '+err.message;console.error(err)}
start().catch(fail);
