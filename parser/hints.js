'use strict';
// This pass is advisory only. It never mutates logical terms or the active goal.
const ProofHints=(()=>{
  function* nodes(n){
    if(!n?.kind)return;
    yield n;
    for(const a of n.args||[])yield* nodes(a);
  }
  const namesOf=ctx=>(ctx?.scope||[]).map(s=>s.index);
  const visible=(item,ctx)=>item.scope.every((s,i)=>s===namesOf(ctx)[i]);
  function payload(h,ctx){
    const raw=h.wording,scope=namesOf(ctx);
    const origin={atom:h.atom,start:h.start,end:h.end};
    const fallback={raw,origin,scope,kind:'Unresolved',resolution:'unresolved'};
    const text=(h.display||raw).replace(/\\text\{([^{}]*)\}/g,'$1').replace(/^\s*\(?by\s+|\)?\s*$/gi,'').replaceAll('$','').trim();
    const memory=(ctx?.advisory||[]).filter(s=>visible(s,ctx));
    const continuity=text.match(/^continuity of\s+([A-Za-z][A-Za-z0-9_]*)$/i);
    if(continuity){
      const name=continuity[1],type=ctx?.env?.[name];
      const declaration=memory.findLast(d=>d.name===name&&d.kind==='Declaration'&&type===d.type);
      return {...fallback,kind:'Property',property:'ContinuousOn',
        resolution:declaration?.domain?'local-reference':'unresolved',
        subject:{kind:'LocalRef',name,type:type||'Unknown',binder:declaration?.atom??null},
        domain:declaration?.domain||{kind:'Slot',type:'Set of the input type',resolution:'unresolved'}};
    }
    if(/^uniform convergence$/i.test(text)){
      const prev=memory.findLast(d=>d.kind==='UniformFamily');
      const restriction=memory.findLast(d=>d.kind==='Restriction'&&d.atom>prev?.atom);
      return {...fallback,kind:'Method',pattern:'UniformConvergence',resolution:prev?'candidate':'unresolved',
        slots:{family:prev?.family||{kind:'Slot',type:'Index → Point → Value'},
          limit:prev?.limit||{kind:'Slot',type:'Point → Value'},
          domain:restriction?.domain||prev?.domain||{kind:'Slot',type:'Set Point'}},
        sources:[prev?.atom,restriction?.atom].filter(Number.isInteger)};
    }
    if(/^(?:Lemma|Theorem|Proposition|Corollary|Exercise)\s+\d+(?:\.\d+)*$/i.test(text))
      return {...fallback,kind:'DeclarationRef',label:text};
    if(Object.hasOwn(ctx?.env||{},text))return {...fallback,kind:'LocalRef',resolution:'local-reference',name:text,type:ctx.env[text]};
    return fallback;
  }
  function enrich(ast,context,next){
    const scopes=namesOf(next);
    const items=(context?.advisory||[]).filter(s=>visible(s,next));
    const push=fields=>items.push({...fields,scope:scopes,atom:next.index});
    for(const n of nodes(ast)){
      if(n.kind==='Declaration'&&n.name&&n.args?.length===3)
        push({kind:'Declaration',name:n.name,type:n.bindingType,domain:n.args[1]});
      if(n.kind==='ConvergesOnBinder'&&n.mode==='uniformly')
        push({kind:'UniformFamily',family:n.args[0],limit:n.args[1],domain:n.args[2]});
      if(n.kind==='UniformConvergence'&&n.args?.[1]?.kind==='ConditionalDomain')
        push({kind:'Restriction',domain:n.args[1]});
    }
    next.advisory=items;
    for(const h of ast.hints||[])h.payload=payload(h,context);
    for(const edge of ast.calc?.edges||[])for(const h of edge.hints||[]){
      if(!h.payload)h.payload=payload(h,context);
    }
  }
  return {payload,enrich};
})();
if(typeof module!=='undefined')module.exports=ProofHints;
