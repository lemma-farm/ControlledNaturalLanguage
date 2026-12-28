'use strict';
const $ = id => document.getElementById(id);
const levels = {U:'Undergraduate', G:'Graduate', R:'Research'};
const kinds = {source:'Source text', reconstruction:'Independent reconstruction', adaptation:'Adaptation', sketch:'Proof sketch'};
const modes={...Alignment.modes,typed:{title:'Executable CNL',field:'typed'},expandedTyped:{title:'Expanded executable CNL',field:'typed',expanded:true},lean:{title:'Human Lean',field:'lean',expanded:true}};
let leanReading=null,editions={},edition=null;
function basis(){
 const paired=views.find(v=>modes[v]?.field==='typed')||views.find(v=>v!=='lean');
 return !paired||modes[paired]?.expanded?'expanded':'base';
}
function typedReading(){return edition?.[basis()]}
const isTyped=i=>modes[views[i]]?.field==='typed';
const isLean=i=>views[i]==='lean';
function permalink(atom){
  const u=new URL(location.href);
  u.searchParams.set('left',views[0]);u.searchParams.set('right',views[1]);
  u.hash=entry.id+(atom?'.'+atom:'');
  return u.href;
}
function rememberView(){
  history.replaceState(null,'',permalink(proof.steps[selected]?.id));
}
function ensureLean(){
  if(edition){
    leanReading=LeanPane.fromEdition(proof,typedReading(),entry.id);
    return;
  }
  if(leanReading)return;
  if(!Object.hasOwn(LeanPane.sources,entry.id)){
    leanReading={status:'unavailable',reason:LeanPane.unavailable};return;
  }
  const doc=proof,pending=leanReading={status:'loading'};
  LeanPane.load(doc,offline,entry.id).then(result=>{
    if(proof!==doc||leanReading!==pending)return;
    const source=views.findIndex(v=>v!=='lean');
    const anchor=source<0?null:anchorAt(source);
    leanReading=result;
    for(const i of [0,1])if(isLean(i))pane(i);
    highlight();
    for(const i of [0,1])if(isLean(i)){
      if(anchor&&!result.partial)scrollToAnchor(i,anchor);
      if(result.partial&&source>=0){
        const other=$('paper'+source).getBoundingClientRect();
        const present=proof.steps.find(s=>{
          if(!result.byId.has(s.id))return false;
          const box=item(source,s.index)?.getBoundingClientRect();
          return box&&box.top>=other.top&&box.top<other.bottom;
        });
        if(present)reveal(i,present.index);
      }
      if(selected>=0){reveal(i,selected);if(edition)reveal(1-i,selected);}
    }
  });
}
let transcriptions = [],localIndex={},sources={},localRecord=false;
const offline=!!globalThis.localRecords&&(['127.0.0.1','localhost','[::1]'].includes(location.hostname)||location.protocol==='file:');
const privateMode=offline||new URLSearchParams(location.search).has('local')&&['127.0.0.1','localhost','[::1]'].includes(location.hostname);
const fallbackMode=new URLSearchParams(location.search).has('fallback');

let hoveredPart=null,sharedHover=[];
let catalog, vocab, entry, proof, defs, selected=-1, hover=-1, request=0;
const views = ['text','cnl'];
const params=new URLSearchParams(location.search);
for(const [i,name] of ['left','right'].entries()){
  if(Object.hasOwn(modes,params.get(name)))views[i]=params.get(name);
}
const escapeHTML = s => String(s).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;');
const json = async path => {
  if(offline){
    if(!Object.hasOwn(globalThis.localRecords,path))throw Error('Missing local record '+path);
    return globalThis.localRecords[path];
  }
  const response = await fetch(path+'?v=8');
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
    (!$('pilots').checked||transcriptions.includes(x.id)) &&
    q.every(word=>clean(Object.values(x).join(' ')).includes(word)));
  $('count').textContent=items.length+' of '+catalog.length;
  $('source-count').textContent=transcriptions.length+' author transcriptions · '+(catalog.length-transcriptions.length)+' fallbacks';
  $('results').innerHTML=[true,false].map(authored=>{
    const group=items.filter(x=>transcriptions.includes(x.id)===authored);
    if(!group.length)return '';
    return '<div class="group">'+(authored?'Author transcriptions':'Editorial fallbacks')+' · '+group.length+'</div>'+group.map(x=>
      '<a class="item" href="#'+x.id+'" '+(entry?.id===x.id?'aria-current="page"':'')+'><div><b>'+x.id+'</b>'+x.topic+' · '+x.length+(x.length===1?' page':' pages')+'</div><strong>'+escapeHTML(x.title)+'</strong></a>').join('');
  }).join('') || '<div class="empty">No matches. Try another term or reset the filters.</div>';
}
function meta(){
  const x=entry;
  const indication=proof.kind==='source'?'':'<div class="gap"><b>Editorial fallback.</b> The four readings here use a '+(proof.kind==='adaptation'?'credited adaptation':proof.kind==='sketch'?'proof sketch':'reconstruction')+'. '+(x.authorText?'The author transcription is available separately.':'The author’s wording is still pending.')+'</div>';

  $('meta').innerHTML='<div class="headrow"><span class="id">'+x.id+'</span><span class="level">'+levels[x.id[0]]+' ·</span>'+x.topic+' · '+pageLabel(x)+ext(x.url,'Original PDF')+'</div><h1>'+escapeHTML(x.title)+'</h1><div class="source"><span>'+escapeHTML(x.author+' · '+x.source+' · '+x.section)+'</span><button id="about">Source &amp; tags +</button></div>'+indication;
  const access=document.createElement('button');access.id='edition-button';
  access.textContent=privateMode?'Source pages':'Check edition';
  access.onclick=openEdition;$('meta').querySelector('.source').append(access);
  if(x.archivedFallback){
    const link=document.createElement('a');link.textContent=fallbackMode?'Author text':'Archived fallback';
    link.href=(fallbackMode?'?':'?fallback=1')+'#'+x.id;$('meta').querySelector('.source').append(link);
    if(!fallbackMode){
      const notes=document.createElement('a');notes.textContent='Review notes';notes.target='_blank';notes.href='provenance/'+x.id+'.md';
      $('meta').querySelector('.source').append(notes);
    }
  }
  if(localRecord){
    const a=document.createElement('a');a.textContent='Local review notes';a.href='.local/notes/'+x.id+'.md';a.target='_blank';
    $('meta').querySelector('.source').append(a);
  }
  if(!edition&&(x.id==='U03'||x.id==='U08')){
    const base='https://github.com/lemma-farm/ControlledNaturalLanguage/blob/main/experiments/';
    const links=x.id==='U03'?[['Bolzano.lean','Bolzano · open goals'],['Sign.lean','Sign · checked'],['Deferred.lean','Generated · 24 open'],['translate.cjs','Translator'],['U03Auto.lean','Pilot · 3 open'],['SignControl.lean','Pilot sign'],['U03Deferred.lean','13 deferred']]:[['picard/Picard.lean','Picard · 24 open goals'],['picard/reading.json','Five linked equalities'],['CalcU08.lean','Earlier structure only']];
    const el=document.createElement('div');el.className='lean-links';
    el.innerHTML='<b>Human Lean</b>'+(x.id==='U03'?'<a href="roundtrip.html" class="roundtrip">Round trip ↗</a>':'')+[...links,['README.md','Reproduce checks']].map(([f,label])=>ext(base+f,label)).join('');
    $('meta').append(el);
  }
  if(edition){
    const wrap=document.createElement('div');wrap.className='lean-links';
    const button=document.createElement('button');button.type='button';button.className='edition-switch';
    button.textContent='Open typed CNL and Human Lean';
    button.onclick=()=>{switchView(0,'typed');switchView(1,'lean');};
    const note=document.createElement('span');note.textContent=' · '+edition.base.stage+' · manually annotated formulas';
    const review=document.createElement('button');review.type='button';review.className='edition-switch';review.id='review-goals';
    review.textContent='Goals & model notes'+(edition.base.gaps.length?' · '+edition.base.gaps.length+' caveats':'');
    review.onclick=()=>reviewGoals(basis());
    wrap.append(button,review,note);
    const report=document.createElement('a');report.href='evaluation/index.html';report.textContent='Evaluation';wrap.append(report);
    if(!privateMode&&Object.hasOwn(LeanPane.sources,x.id)){
      const pilot=document.createElement('a');pilot.href='?pilot=1&left=cnl&right=lean#'+x.id+(x.id==='U08'?'.54':'.03');pilot.textContent='Earlier pilot';wrap.append(pilot);
    }
    if(!offline&&globalThis.publishedEditions?.[x.id]){
      for(const [key,label] of [['base.cnl','CNL'],['expanded.cnl','Expanded CNL'],['base.lean','Lean'],['expanded.lean','Expanded Lean'],['base.goals.json','Goals'],['expanded.goals.json','Expanded goals']]){
        const a=document.createElement('a');a.textContent=label;a.href='evaluation/editions/'+x.id+'/'+key;a.target='_blank';wrap.append(a);
      }
    }
    $('meta').append(wrap);
  }
  $('about').onclick=()=>$('info').showModal();
  $('details').innerHTML='<h2>'+x.id+' · '+escapeHTML(x.title)+'</h2><p>'+escapeHTML(x.author+' · '+x.source)+'</p><p>'+escapeHTML(pageLabel(x)+' · '+x.section)+'</p><p>'+ext(x.url,'Original PDF')+(proof.tex?'　'+ext(proof.tex,'Author’s TeX'):'')+'</p><h3>Statement</h3><p>'+typeset(x.statement)+'</p><h3>What to tag</h3><p>'+escapeHTML(x.tag)+'</p><h3>'+kinds[proof.kind]+'</h3><p>'+escapeHTML(proof.credit).replace(/https:\/\/creativecommons.org\/licenses\/[\w./-]+/g,url=>ext(url,'License'))+'</p><h3>Imported results and prerequisites</h3><ul>'+proof.imports.map(t=>'<li>'+typeset(t)+'</li>').join('')+'</ul><p class="fine">Lengths count inclusive printed pages, including supporting results. Controlled English is manually aligned. Expanded views add editorial reasoning in green. The grammar covers a subset of the corpus. Dotted underlines identify draft clauses. Only linked Lean examples have separate test results.</p>';
  document.title=x.id+' · '+x.title+' — Controlled Natural Language';
}
function reviewGoals(key){
  const dialog=$('goal-review'),reading=edition[key];
  const add=(parent,tag,text)=>{const el=document.createElement(tag);el.textContent=text;parent.append(el);return el};
  dialog.replaceChildren();
  const header=add(dialog,'div','');header.className='review-header';
  add(header,'strong',entry.id+' · '+entry.title);
  const close=add(header,'button','Close');close.onclick=()=>dialog.close();
  for(const [which,title] of [['base','Base'],['expanded','Expanded']]){
    const tab=add(dialog,'button',title+' · '+(edition[which].check?.goals??'unchecked'));
    tab.setAttribute('aria-pressed',String(key===which));tab.onclick=()=>reviewGoals(which);
  }
  for(const [list,title] of [[reading.gaps,'Model caveats'],[reading.notes,'Interpretation']]){
    if(!list?.length)continue;
    add(dialog,'h3',title);const ul=add(dialog,'ul','');
    for(const text of list)add(ul,'li',text);
  }
  add(dialog,'h3','Open goals');
  add(dialog,'p',reading.check?.compiled?'Lean checked the companion. Each target below remains to be proved. The location is the originating tactic or, when unavailable, the whole proof body.':'This edition has no recorded compilation result.');
  for(const g of reading.obligations||[]){
    const item=add(dialog,'div','');item.className='goal-item';
    const line=g.range.start.line;
    const atoms=g.origin==='tactic'?reading.rows.filter(r=>r.lines.includes(line)):[];
    add(item,'small',g.tag+' · '+(g.origin==='tactic'?'Lean line '+line:'Proof body'));
    for(const r of atoms){
      const jump=add(item,'button',entry.id+'.'+r.id+' ↗');
      jump.onclick=()=>{
        dialog.close();switchView(0,key==='base'?'typed':'expandedTyped');switchView(1,'lean');
        const i=proof.byId.get(r.id).index;selectAtom(i);reveal(0,i);reveal(1,i);
      };
    }
    add(item,'code',g.target);
  }
  if(!dialog.open)dialog.showModal();dialog.scrollTop=0;
}
const expanded=i=>isLean(i)?(edition?basis()==='expanded':entry.id==='U03'):Boolean(modes[views[i]].expanded);
const visibleSteps=()=>Alignment.project(proof,expanded(0)||expanded(1)?'expanded':'text');
const corresponding=(i,k)=>isLean(i)?(edition&&basis()==='base'?Alignment.counterpart(proof,k,'cnl'):k):Alignment.counterpart(proof,k,isTyped(i)?(expanded(i)?'expandedCnl':'cnl'):views[i]);
const units=i=>[...$('paper'+i).querySelectorAll('.unit')];
function item(i,k){
  const paper=$('paper'+i);
  if((isLean(i)||isTyped(i))&&edition)k=corresponding(i,k);
  if(!isLean(i)&&!isTyped(i))return paper.querySelector('[data-i="'+corresponding(i,k)+'"]');
  // A branch guard can occur both in the theorem and at the branch itself.
  // Prefer a clause's own command to a shared occurrence in the declaration.
  return paper.querySelector('[data-indices="'+k+'"]')||
    paper.querySelector('[data-i="'+k+'"]')||paper.querySelector('[data-indices~="'+k+'"]');
}

function pane(i){
  const mode=modes[views[i]], key=mode.field;
  if(isLean(i))ensureLean();
  const stats=mode.field==='cnl'?ParsePanel.stats(views[i]):null;
  const label=isTyped(i)?'Complete input':isLean(i)?(leanReading.status==='ready'?leanReading.label:leanReading.status==='loading'?'Checking alignment…':'No aligned code'):stats?stats.drafts?stats.drafts+' drafts / '+stats.total:stats.total+' parsed · '+stats.holes+' with holes':localRecord?'Local author text':kinds[proof.kind];
  const options=Object.entries(modes).filter(([,m])=>edition||m.field!=='typed').map(([k,m])=>
    '<option value="'+k+'" '+(k===views[i]?'selected':'')+'>'+(m.field==='cnl'?(m.expanded?'Expanded editorial English':'Editorial English'):m.title)+(m.field==='cnl'&&ParsePanel.stats(k).drafts?' · draft':'')+'</option>').join('');
  const side=i?'Right':'Left';
  const note=mode.expanded&&!isLean(i)?'<span class="legend">+'+proof.insertions.length+' insertions</span>':'';
  $('pane'+i).innerHTML='<div class="panehead"><select aria-label="'+side+' representation" id="view'+i+'">'+options+'</select><small>'+label+note+'</small></div><div class="paper" tabindex="0" id="paper'+i+'" aria-label="'+side+' proof"></div>';
  const paper=$('paper'+i);
  if(isLean(i)){
    LeanPane.render(paper,leanReading,entry.id);
    if(leanReading.status==='ready'){
      const bar=document.createElement('div');bar.className='lean-key';bar.id='lean-key'+i;
      bar.textContent=LeanPane.describe(leanReading);
      if(leanReading.partial){
        const wrap=document.createElement('div');wrap.className='lean-partial';
        const jump=document.createElement('a');jump.href='#U08.54';jump.textContent='Go to 54 →';
        jump.onclick=e=>{e.preventDefault();selectAtom(proof.byId.get('54').index);};
        wrap.append(bar,jump);paper.before(wrap);
      }else paper.before(bar);
    }
  }else if(isTyped(i))ExecutablePane.render(paper,i,proof,entry.id,edition[mode.expanded?'expanded':'base']);
  else renderProse();
  function renderProse(){
  function unit(s){
    const syntax=ParsePanel.result(s,views[i]);
    const kind=(s.after?' addition':'')+(syntax?.status==='unsupported'?' draft':'');
    const draft=syntax?.status==='unsupported'?' title="Draft · '+escapeHTML(syntax.diagnostic.message)+'"':'';

    const extra=s.after?' data-after="'+entry.id+'.'+s.after+'"':'';
    const parts=Alignment.sentences(s[key]);
    if(parts.length!==Alignment.sentences(s[key==='text'?'cnl':'text']).length)parts.splice(0,parts.length,s[key]);
    let text=parts.length===1?typeset(s[key]):parts.map((part,n)=>
      '<span data-part="'+n+'">'+typeset(part)+'</span>').join(' ');
    if(entry.id==='U03'&&key==='text'&&!s.after)text=text.replace('Lemma 3.3.7','<span class="lemma">Lemma 3.3.7</span>');
    if(s.sourceHeading)text='<b class="source-heading">'+escapeHTML(s.sourceHeading)+'</b> '+text;
    if(s.figure&&/^figures\/[A-Za-z0-9._-]+\.png$/.test(s.figure))
      text='<img class="illustration" src="'+(localRecord?'.local/':'')+s.figure+'" alt="'+escapeHTML(s.alt||'Source figure')+'">'+text;
    return '<span class="unit'+kind+'"'+draft+' data-i="'+s.index+'" data-op="'+escapeHTML(s.op)+'" data-atom="'+entry.id+'.'+s.id+'" data-sentence="'+(s.sentence||s.id)+'"'+extra+'>'+text+'</span>';
  }
  const paragraphs=rows=>rows.map((s,n)=>(n?s.breakBefore?'</p><p>':' ':'')+unit(s)).join('');
  const list=Alignment.project(proof,views[i]);
  const section=key=>list.filter(s=>s.section===key);
  const heading=proof.theoremName?unit(proof.byId.get('N')):'';
  const explanation=section('commentary').map(unit).join(' ');
  const name=proof.kind==='source'?(proof.heading||''):'Claim.';
  const title=proof.theoremName?'<b>'+escapeHTML(proof.heading||'Theorem')+'</b> ('+heading+').':
    ((proof.flow&&!proof.showHeading)||proof.inlineHeading?'':'<b>'+escapeHTML(name)+'</b>');
  const intro=key=>section(key).length?'<div class="proof"><p>'+paragraphs(section(key))+'</p></div>':'';
  const claim='<div class="theorem"><p>'+title+' '+paragraphs(section('statement'))+'</p>'+(explanation?'<p class="note">'+explanation+'</p>':'')+'</div>';
  const evidence='<div class="proof"><p>'+(proof.proofPrefix===false||proof.flow||proof.statementPosition==='afterProof'?'':'<i>Proof.</i> ')+paragraphs(section('body'))+(proof.flow||proof.statementPosition==='afterProof'?'':'<span class="qed">□</span>')+'</p></div>';
  paper.innerHTML='<article>'+intro('prelude')+(proof.statementPosition==='afterProof'?evidence+claim:claim+evidence)+intro('postlude')+'</article>';
  }
  $('view'+i).onchange=e=>switchView(i,e.target.value);
  paper.onpointerover=e=>{
    const el=e.target.closest('.unit');
    const owners=el?.dataset.indices?.split(' ').map(Number)||[];
    const k=owners.includes(selected)?selected:el?Number(el.dataset.i):-1;
    const part=e.target.closest('[data-part]')?.dataset.part??null;
    if(k!==hover||hoveredPart!==part||sharedHover.join()!==owners.join()){
      hover=k;hoveredPart=part;sharedHover=owners;highlight();
      if(k>=0&&views.includes('lean')&&leanReading?.status==='ready')reveal(1-i,k);
    }
    if(isLean(i)&&e.target.closest('.lean-scaffold')){
      $('lean-key'+i).textContent=e.target.closest('.lean-scaffold').title;
    }
  };
  paper.onpointerleave=()=>{hover=-1;sharedHover=[];highlight()};
  paper.onclick=e=>{
    const el=e.target.closest('.unit');
    if(!el||window.getSelection().toString())return;
    const owners=el.dataset.indices?.split(' ').map(Number)||[Number(el.dataset.i)];
    const j=owners.indexOf(selected);
    selectAtom(owners[(j+1)%owners.length]);
  };
  paper.onscroll=()=>sync(i);
}
const ymax=p=>Math.max(0,p.scrollHeight-p.clientHeight);
// Use only common spans as interpolation knots when one pane omits insertions.
// Compare index IDs, never the numerical position within a particular view.
function anchors(i,all=false){
  const p=$('paper'+i),top=p.getBoundingClientRect().top;
  const rows=[{j:-1,y:0}];
  // Mapped code can repeat a clause or emit an insertion before its parent.
  // Traverse document order and use a single monotone knot per shared address.
  if((views.includes('lean')&&leanReading?.status==='ready')||views.some((_,n)=>isTyped(n))){
    const elements=new Map();
    for(const el of units(i)){
      for(const token of (el.dataset.indices||el.dataset.i).split(' ')){
        if(!elements.has(+token)||el.dataset.indices===token&&elements.get(+token).dataset.indices!==token)
          elements.set(+token,el);
      }
    }
    for(const step of proof.steps){
      const el=elements.get(step.index);
      if(!el||(!all&&(views.includes('lean')&&!leanReading?.byId?.get(step.id)?.ranges.length||
          step.after&&!(expanded(0)&&expanded(1)))))continue;
      const y=el.getBoundingClientRect().top-top+p.scrollTop-p.clientHeight*.18;
      rows.push({j:step.index,y:Math.min(ymax(p),Math.max(rows.at(-1).y,y))});
    }
  }else for(const el of units(i)){
    if(el.dataset.after&&!all&&!(expanded(0)&&expanded(1)))continue;
    const y=el.getBoundingClientRect().top-top+p.scrollTop-p.clientHeight*.18;
    rows.push({j:Number(el.dataset.i),y:Math.min(ymax(p),Math.max(rows.at(-1).y,y))});
  }
  rows.push({j:proof.steps.length,y:ymax(p)});
  return rows;
}
function anchorAt(i){
  const p=$('paper'+i),rows=anchors(i), y=p.scrollTop;
  if(y<=1)return {j:-1,t:0};
  if(y>=ymax(p)-1)return {j:proof.steps.length,t:0};
  let k=0;
  while(k<rows.length-2&&rows[k+1].y<=y)k++;
  return {j:rows[k].j,t:(y-rows[k].y)/Math.max(1,rows[k+1].y-rows[k].y)};
}
function scrollToAnchor(i,anchor,exact=false){
  const p=$('paper'+i);
  const rows=anchors(i,exact);
  let {j,t}=anchor;
  if(j>=0&&j<proof.steps.length)j=corresponding(i,j);
  let k=rows.findIndex(r=>r.j===j);
  if(k<0&&proof.steps[j])k=rows.findIndex(r=>r.j===proof.steps[j].anchor);
  if(k<0&&views.includes('lean'))k=rows.findIndex(r=>r.j>j);
  if(k<0)return;
  p.scrollTop=rows[k].y+t*((rows[k+1]?.y??rows[k].y)-rows[k].y);
  p.ignoreAt=p.scrollTop;
}
function sync(i){
  if(views.includes('lean')&&leanReading?.status!=='ready')return;
  const p=$('paper'+i);
  if(Math.abs(p.scrollTop-p.ignoreAt)<1||!p.clientHeight)return;
  p.ignoreAt=undefined;
  const anchor=anchorAt(i);
  if(views.includes('lean')&&leanReading?.partial&&isLean(i)!==isLean(1-i)){
    // Side conditions do not correspond to the earlier pages of the proof.
    // Couple scrolling only while an actual calculation link is in view.
    const linked=anchors(i).slice(1,-1);
    if(!linked.length||p.scrollTop<linked[0].y-2||p.scrollTop>linked.at(-1).y+2)return;
    const at=linked.findLast(a=>a.y<=p.scrollTop+1)||linked[0];
    scrollToAnchor(1-i,{j:at.j,t:0});return;
  }
  scrollToAnchor(1-i,anchor);
}
function switchView(i,key){
  const pos=anchorAt(isLean(i)&&leanReading?.status!=='ready'?1-i:i);
  views[i]=key;hover=-1;hoveredPart=null;
  if(selected>=0&&!expanded(0)&&!expanded(1)&&proof.steps[selected].after){
    selected=proof.steps[selected].anchor;
    history.replaceState(null,'','#'+entry.id+'.'+proof.steps[selected].id);
  }
  rememberView();
  if(edition&&views.includes('lean')){
    leanReading=null;pane(0);pane(1);
  }else pane(i);
  highlight();scrollToAnchor(i,pos);
  if(selected>=0){reveal(i,selected);if(edition)reveal(1-i,selected);}
}
function highlight(){
  const k=hover>=0?hover:selected;
  const s=proof.steps[k], mark=$('atoms').checked;
  $('panes').classList.toggle('mark',mark);
  for(const i of [0,1]){
    const target=corresponding(i,k);
    const match=proof.steps[target];
    const chosen=corresponding(i,selected);
    const key=$('lean-key'+i);
    if(key){
      const peers=hover>=0?sharedHover:[];
      key.textContent=LeanPane.describe(leanReading,s)+(peers.length>1?' · Shared with '+
        peers.filter(n=>n!==k).map(n=>proof.steps[n].id).join(', ')+' · Click to cycle':'');
      key.title=key.textContent;
    }
    for(const el of units(i)){
      if(isLean(i)||isTyped(i)){
        const owners=el.dataset.indices.split(' ').map(j=>proof.steps[Number(j)]);
        const atomic=mark||!!s?.after||!!match?.id.startsWith('T');
        const direct=owners.some(o=>o.index===target);
        el.classList.toggle('direct',!!leanReading?.partial&&direct);
        const same=!!match&&owners.some(o=>(o.sentence||o.id)===(match.sentence||match.id));
        el.classList.toggle('context',!mark&&atomic&&same&&!direct&&!s?.after);
        el.classList.toggle('active',atomic?direct:same);
        el.classList.toggle('chosen',mark&&owners.some(o=>o.index===chosen));
        el.classList.toggle('related',!!s&&!s.after&&!expanded(1-i)&&owners.some(o=>o.after===s.id));
        continue;
      }
      const index=Number(el.dataset.i),unit=proof.steps[index];
      const same=!!match&&el.dataset.sentence===(match.sentence||match.id);
      const atomic=mark||!!s?.after||!!match?.id.startsWith('T');
      el.classList.toggle('context',!mark&&atomic&&same&&index!==target&&!s?.after);
      const partial=!mark&&hover>=0&&hoveredPart!==null&&index===target&&!!el.querySelector('[data-part]');
      el.classList.toggle('active',!partial&&(atomic?index===target:same));
      for(const part of el.querySelectorAll('[data-part]')){
        part.classList.toggle('active',partial&&part.dataset.part===hoveredPart);
      }
      el.classList.toggle('chosen',index===chosen&&mark);
      el.classList.toggle('related',!!s&&!s.after&&unit.after===s.id&&!expanded(1-i));
      el.classList.toggle('co-owner',hover>=0&&sharedHover.length>1&&index!==target&&sharedHover.includes(index));
    }
  }
  const shown=visibleSteps(),pos=shown.indexOf(s);
  $('position').textContent=(pos>=0?pos+1:'–')+' / '+shown.length;
  $('prev').disabled=selected<0||shown[0]?.index===selected;
  $('next').disabled=selected===shown.at(-1)?.index;
  $('status').textContent=s?entry.id+'.'+s.id+' · '+(s.after?'After '+s.after+' · ':s.sentence?'S'+s.sentence+' · ':'')+s.op:'Hover to compare · Click to inspect';
  if(!mark)return;
  const active=s||proof.steps[0];
  const id=entry.id+'.'+active.id;
  const hint=active.hint?'<div class="hint"><b>Optional search hint</b> “'+typeset(active.hint.wording)+'” <span>· No added assumption or goal</span></div>':'';
  const links=proof.byParent.get(active.id)||[];
  const context=active.after?'Insertion after <a href="#'+entry.id+'.'+active.after+'">'+entry.id+'.'+active.after+'</a>':/^[NTE]/.test(active.id)?'Statement':'Proof · S'+(active.sentence||active.id);
  const expansion=links.length?'<div class="hint"><b>Inspect insertions</b> '+links.map(t=>'<a href="#'+entry.id+'.'+t.id+'">'+t.id+' '+escapeHTML(t.op)+'</a>').join(' · ')+'</div>':active.expansion?'<div class="hint"><b>Optional expansion</b> '+typeset(active.expansion)+'</div>':'';
  $('inspector').innerHTML='<div class="inspecthead"><b>'+id+'</b><strong>'+escapeHTML(active.op)+'</strong><span>'+context+'</span>'+ParsePanel.status(active,expanded(0)||expanded(1))+(active.page?' <span>PDF '+escapeHTML(active.pdfPage||active.page)+'</span>':'')+'<span class="spacer"></span><a href="'+escapeHTML(permalink(active.id))+'">Permalink</a></div><div class="parallel"><div><small>'+(active.after?'Editorial insertion':kinds[proof.kind])+'</small>'+typeset(active.text)+'</div><div><small>'+(ParsePanel.result(active,expanded(0)||expanded(1)?'expandedCnl':'cnl')?.status==='unsupported'?'Draft · unsupported':'Controlled English')+'</small>'+typeset(active.cnl)+'</div></div>'+hint+expansion;
  if(edition&&active){
    const record=typedReading().rows.find(r=>r.id===active.id);
    if(record?.formal.length){
      const note=document.createElement('div');note.className='hint formal-note';
      const command=document.createElement('code');command.textContent=record.formal.join(' ');
      note.append('Typed CNL · ',command);$('inspector').append(note);
    }
  }
}
function showAtoms(on){
  $('atoms').checked=on;
  $('inspector').hidden=!on;
  if(on&&selected<0){
    const j=anchorAt(0).j;
    selected=Math.max(0,Math.min(j,proof.steps.length-1));
  }
  if(!on){selected=-1;hover=-1;rememberView();}
  highlight();
}
function reveal(i,k){
  const el=item(i,k);if(!el)return;
  const p=$('paper'+i),box=p.getBoundingClientRect(),r=el.getBoundingClientRect();
  if(r.top<box.top||r.bottom>box.bottom){
    if(isLean(i)){
      p.scrollTop+=r.top-box.top-p.clientHeight*.18;
      p.ignoreAt=p.scrollTop;
    }else scrollToAnchor(i,{j:k,t:0},true);
  }
}
function selectAtom(k,move=true){
  if(!proof.steps[k])return;
  hover=-1;sharedHover=[];selected=k;
  showAtoms(true);
  rememberView();
  if(move){reveal(0,k);reveal(1,k);}
}
function advance(direction){
  const sequence=visibleSteps();
  const pos=sequence.findIndex(s=>s.index===selected);
  const next=sequence[pos+direction];
  if(next)selectAtom(next.index);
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
    const privateFile=!!localIndex[x.id]?.aligned&&!x.authorText&&!fallbackMode;
    const directory=privateFile?'.local/proofs/':fallbackMode&&x.archivedFallback?'fallbacks/':'proofs/';
    const data=await Promise.all([json(directory+x.id+'.json'),json('definitions/'+x.id+'.json')]);
    if(!params.has('pilot')&&!offline&&!fallbackMode&&data[0].kind==='source'&&!editions[x.id]&&globalThis.publishedEditions?.[x.id]&&
       (!Object.hasOwn(LeanPane.sources,x.id)||params.has('formal')||views.some((_,i)=>isTyped(i))||!views.includes('lean'))){
      editions[x.id]=await json('evaluation/editions/'+x.id+'/reader.json');
    }
    if(current!==request)return;
    edition=(!fallbackMode&&data[0].kind==='source')?editions[x.id]:null;
    for(const i of [0,1]){
      if(!edition&&isTyped(i))views[i]=modes[views[i]].expanded?'expandedCnl':'cnl';
      else if(edition&&i===1&&!params.has('right')&&!entry&&views[i]==='cnl')views[i]='typed';
    }
    entry=x;localRecord=privateFile;leanReading=null;proof=Alignment.prepare(data[0]);defs=data[1];hover=selected=-1;
    ParsePanel.load(proof,defs,vocab);
    meta();list();dictionary();
    $('panes').innerHTML='<section id="pane0" class="pane"></section><section id="pane1" class="pane"></section>';
    pane(0);pane(1);
    $('results').querySelector('[aria-current]')?.scrollIntoView({block:'nearest'});
  }
  const k=proof.steps.findIndex(s=>s.id===atom);
  if(k>=0){
    toggle(false);
    if(proof.steps[k].after&&!expanded(0)&&!expanded(1)){
      if(!isLean(0))views[0]=isTyped(0)?'expandedTyped':'expanded';
      if(!isLean(1))views[1]=isTyped(1)?'expandedTyped':'expandedCnl';
      pane(0);pane(1);
    }
    selectAtom(k);document.fonts.ready.then(()=>{if(current===request){reveal(0,k);reveal(1,k)}});}
  else{selected=hover=-1;showAtoms($('atoms').checked);}
}
async function start(){
  ParsePanel.start();
  [catalog,vocab,sources]=await Promise.all([json('catalog.json'),json('vocabulary.json'),json('sources.json')]);
  if(privateMode){
    localIndex=await json('.local/index.json');
    if(globalThis.formalEditions)editions=globalThis.formalEditions;
    else if(params.has('formal'))editions=await json('.local/editions.json');
  }
  transcriptions=catalog.filter(x=>fallbackMode?x.authorText&&!x.archivedFallback:x.authorText||localIndex[x.id]?.aligned).map(x=>x.id);
  for(const t of [...new Set(catalog.map(x=>x.topic))].sort())$('topic').add(new Option(t,t));
  const controls=['search','level','length','topic','pilots'];
  controls.forEach(id=>$(id).oninput=list);
  $('clear').onclick=()=>{controls.forEach(id=>{if(id==='pilots')$(id).checked=false;else $(id).value=''});list()};
  $('close').onclick=()=>$('info').close();
  $('menu').onclick=()=>document.body.classList.toggle('compact');
  $('results').onclick=e=>{if(e.target.closest('a')&&innerWidth<=1000)document.body.classList.remove('compact')};
  $('document').onclick=()=>toggle(false);$('definitions').onclick=()=>toggle(true);
  $('atoms').onchange=e=>showAtoms(e.target.checked);
  window.addEventListener('resize',()=>{
    if(proof&&views.includes('lean')&&selected>=0&&!$('workspace').hidden){
      reveal(0,selected);reveal(1,selected);
    }
  });
  $('prev').onclick=()=>advance(-1);$('next').onclick=()=>advance(1);
  document.onkeydown=e=>{
    if($('goal-review').open||$('parser-dialog').open||$('info').open||$('workspace').hidden||/INPUT|SELECT|TEXTAREA/.test(e.target.tagName)||e.metaKey||e.altKey||e.ctrlKey)return;
    if(['ArrowRight','ArrowLeft'].includes(e.key)){e.preventDefault();advance(e.key==='ArrowRight'?1:-1);}
    if(e.key==='Escape'){showAtoms(false);if(innerWidth<=1000)document.body.classList.remove('compact');}
  };
  window.onhashchange=()=>route().catch(fail);
  list();await route();
}
function fail(err){$('meta').textContent='Could not load this document. Reload to try again. '+err.message;console.error(err)}
start().catch(fail);
async function openEdition(){
  const data=sources[entry.id],doc=entry.id;
  const panel=$('facsimile'),view=$('original'),choice=$('pdf-pages'),note=$('edition-note');
  let blob=null;
  $('edition').textContent=doc+' · '+entry.source;
  choice.replaceChildren(...data.physicalPages.map(n=>new Option('PDF page '+n,n)));
  const atom=proof.steps[selected],pg=atom?.pdfPage||atom?.page||Number(entry.url.split('=').at(-1));
  if(data.physicalPages.includes(pg))choice.value=pg;
  const draw=()=>{
    view.replaceChildren();
    if(privateMode&&!blob){
      const img=new Image();img.src='.local/pages/'+data.pdf+'-'+choice.value+'.png';
      img.alt=doc+' source, PDF page '+choice.value;view.append(img);
    }else{
      const frame=document.createElement('iframe');
      frame.title='Selected PDF edition';
      frame.src=(blob||entry.url.split('#')[0])+'#page='+choice.value;
      frame.referrerPolicy='no-referrer';view.append(frame);
    }
    view.scrollTop=0;
  };
  const display=msg=>{
    note.textContent=msg+' '+data.terms+' ';
    const a=document.createElement('a');a.href=entry.url;a.target='_blank';a.rel='noopener';a.textContent='Open publisher PDF ↗';note.append(a);
  };
  choice.onchange=draw;
  $('pdf-file').value='';
  $('pdf-file').onchange=async e=>{
    const f=e.target.files[0];if(!f)return;
    const hash=await crypto.subtle.digest('SHA-256',await f.arrayBuffer());
    if(!panel.open||doc!==entry.id)return;
    if(Array.from(new Uint8Array(hash),n=>n.toString(16).padStart(2,'0')).join('')!==data.sha256){
      display('Edition mismatch. The selected file was not opened.');return;
    }
    if(blob)URL.revokeObjectURL(blob);
    blob=URL.createObjectURL(f);display('Local PDF matches the pinned edition.');draw();
  };
  $('leave-source').onclick=()=>panel.close();
  panel.onclose=()=>{if(blob)URL.revokeObjectURL(blob);view.replaceChildren()};
  display(privateMode?'Rendered locally from the pinned edition.':'If embedding is blocked, open the publisher PDF or select a local copy. The file stays in your browser.');
  panel.showModal();draw();
}
