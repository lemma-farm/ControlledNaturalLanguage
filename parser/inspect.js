'use strict';
// This panel reruns the same parser as the corpus check. It never writes to the
// proof or propagates a trial sentence into subsequent annotations.
const ParsePanel=(()=>{
  const get=id=>document.getElementById(id);
  const esc=value=>String(value).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;');
  const label={parsed:'Parsed syntax',contextual:'Parsed with holes',unsupported:'Unsupported'};
  let documentData,table,selectedAtom,reading;
  function load(doc,defs,types){
    documentData=doc;
    table={};
    for(const mode of ['cnl','expandedCnl'])table[mode]=ProofCorpus.analyze(doc,defs,types,mode);
  }
  function status(s,expanded){
    if(s.id==='N')return '<span class="parse-label">Title metadata</span>';
    const mode=expanded?'expandedCnl':'cnl';
    const result=table[mode].get(s.id);
    return '<button class="parse-button '+result.status+'" data-parse="'+s.id+'" data-reading="'+mode+'">'+label[result.status]+' ↗</button>';
  }
  function inspect(id,mode){
    selectedAtom=documentData.byId.get(id);
    reading=mode;
    const dialog=get('parser-dialog');
    get('parse-id').textContent=entry.id+'.'+id+' · Grammar '+ProofCorpus.version;
    get('parse-mode').value=mode;
    get('parse-mode').disabled=!!selectedAtom.after;
    get('parse-input').value=selectedAtom.cnl;
    run();
    dialog.showModal();
    dialog.scrollTop=0;
  }
  function run(){
    const earlier=table[reading].get(selectedAtom.id);
    const input=get('parse-input').value;
    const result=ProofCorpus.parseOne(input,earlier.before);
    const out=get('parse-out');
    out.replaceChildren();
    const status=get('parse-status');
    status.className=result.status;
    status.textContent=label[result.status]+(result.ast?' · '+result.ast.kind:' · '+result.diagnostic.code);
    get('parse-history').textContent=earlier.skipped?earlier.skipped+' earlier unsupported clause(s) skipped. Only recognized bindings are in scope.':'This clause uses the preceding context of the selected reading.';
    const add=(tag,text)=>{const el=document.createElement(tag);el.textContent=text;out.append(el);return el};
    if(result.diagnostic){
      const d=result.diagnostic,at=Math.min(d.offset,input.length);
      add('p',d.message);
      const err=add('pre','');err.className='error-text';
      err.innerHTML=esc(input.slice(0,at))+'<mark>'+esc(input.slice(at,at+1)||'∎')+'</mark>'+esc(input.slice(at+1));
      add('small','Offset '+at+' in the input, starting at zero. No operation was accepted.');
      if(d.candidates)add('pre',JSON.stringify(d.candidates,null,2));
    }else{
      const ast=result.ast;
      add('p','The grammar consumed this clause. This does not establish its truth or certify a Lean expression.');
      if(ast.holes.length)add('p','Context needed for '+ast.holes.map(h=>h.role+' ('+h.type+')').join(', ')+'.');
      for(const h of ast.hints)add('p','Optional hint ['+h.start+', '+h.end+') · '+h.wording);
      for(const h of ast.hints)if(h.payload){
        add('h3','Search hint · '+h.payload.resolution);
        add('pre',JSON.stringify(h.payload,null,2));
      }
      if(ast.calc){
        const c=ast.calc;
        add('h3',c.conclusion?'Inferred local fact · open':'Calculation · no inferred fact');
        add('p',c.edges.map(e=>e.op+(e.hints.length?' '+e.hints.map(h=>h.display).join(' '):'')).join('  ·  '));
        add('p',c.edges.length+' open comparisons. The current goal is unchanged.');
        add('pre',JSON.stringify(c.conclusion||c.diagnostic,null,2));
      }
      add('h3','Operation tree');
      add('pre',JSON.stringify(ast,null,2));
    }
    const block=add('details','');
    const summary=document.createElement('summary');summary.textContent='Scope before this clause';
    const context=document.createElement('pre');
    context.textContent=JSON.stringify({names:earlier.before.env||{},scope:earlier.before.scope||[],pending:earlier.before.pending},null,2);
    block.append(summary,context);
  }
  function start(){
    get('inspector').addEventListener('click',e=>{
      const btn=e.target.closest('[data-parse]');
      if(btn)inspect(btn.dataset.parse,btn.dataset.reading);
    });
    get('parse-close').onclick=()=>get('parser-dialog').close();
    get('parse-run').onclick=run;
    get('parse-reset').onclick=()=>{get('parse-input').value=selectedAtom.cnl;run()};
    get('parse-mode').onchange=e=>{reading=e.target.value;run()};
    get('parse-input').oninput=()=>{
      get('parse-out').replaceChildren();get('parse-status').textContent='Edited · Run parser to update';
    };
  }
  function result(s,mode){return table[mode]?.get(s.id)}
  function stats(mode){
    const records=[...table[mode].values()];
    return {total:records.length,drafts:records.filter(r=>!r.ast).length,holes:records.filter(r=>r.status==='contextual').length};
  }
  return {start,load,status,result,stats};
})();
