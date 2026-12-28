'use strict';
// A typed expression visitor for real-valued integral and sequential-limit calculations.
// The source context is explicit. Clause addresses, display hints and filenames never enter term lowering.
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const root=path.resolve(process.env.CNL_ROOT||[path.join(__dirname,'..'),path.join(__dirname,'../..'),path.join(__dirname,'../ControlledNaturalLanguage')].find(p=>fs.existsSync(path.join(p,'parser/corpus.js')))||'.');
const A=require(path.join(root,'alignment.js')),C=require(path.join(root,'parser/corpus.js'));
function requireThat(ok,msg){if(!ok)throw Error(msg)}
function readChain(raw,definitions){
 const doc=A.prepare(raw),context={vocabulary:[...definitions,...Object.values(require(path.join(root,'vocabulary.json')))]};
 let ctx=context,active,groups=[];
 for(const row of A.project(doc,'expandedCnl')){
  if(row.section==='name')continue;
  const before=ctx,r=C.parseOne(row.cnl,ctx);ctx=r.next;
  const calc=r.ast?.calc;
  if(!calc?.edges.length){active=null;continue}
  const start=calc.edges[0].operatorSpan.atom;
  if(!active||active.start!==start){active={start,before,clauses:[]};groups.push(active)}
  active.clauses.push({cnl:row.cnl,tree:r.ast});active.calc=calc;
 }
 function contains(t,k){return t?.kind===k||t?.args?.some(x=>contains(x,k))}
 const matches=groups.filter(g=>['Integral','Aggregate'].every(k=>g.calc.edges.some(e=>contains(e.obligation.goal,k))));
 requireThat(matches.length===1,'Expected a unique calculation combining limits and integrals');
 return matches[0];
}
function replay(clauses,ctx){
 let calc;
 for(const text of clauses){
  const r=C.parseOne(text,ctx);requireThat(r.ast?.calc?.edges.length,'Malformed calculation clause');
  if(calc)requireThat(r.ast.calc.edges[0].operatorSpan.atom===calc.edges[0].operatorSpan.atom,'Broken continuation');
  calc=r.ast.calc;ctx=r.next;
 }
 return calc;
}
function identifier(s){
 requireThat(typeof s==='string'&&/^[a-zA-Z][a-zA-Z0-9_₀-₉]*$/.test(s)&&!/^(by|fun|let|in|have|theorem|def|end|example|do|if|then|else|cnl.*)$/.test(s),'Invalid Lean identifier '+s);
 return s;
}
function lower(calc,signature){
 const {timeSet:I,valueSet:J,radius:h,point:x,field:F,limitFunction:f,iterateFamily:u,initialValue:init}=signature;
 const symbols=[I,J,h,x,F,f,u,init.lean].map(identifier);
 requireThat(new Set(symbols).size===symbols.length,'Duplicate global symbol');
 requireThat(Number.isSafeInteger(init.index)&&init.index>=0,'Invalid scalar index');
 identifier(init.base);
 const D='(Set.Icc (-'+h+') '+h+')';
 const variables=new Map([[x,'Real'],[h,'Real']]);
 const conditions=new Map(),segments=new Map(),limSeqs=[],integrals=[];
 function need(kind,p,binders=[]){
  // Keep the variables actually needed in the proposition or the domain of a retained binder.
  let prop=p;
  for(const binder of binders.slice().reverse()){
   if((prop.match(/[A-Za-z][A-Za-z0-9_₀-₉]*/g)||[]).includes(binder.n))prop=binder.quantifier+prop;
  }
  if(!conditions.has(prop))conditions.set(prop,kind);
 }
 need('declared time domain',D+' ⊆ '+I);
 need('limit range','Set.MapsTo '+f+' '+D+' '+J);
 need('iterate ranges','∀ cnlk : ℕ, Set.MapsTo ('+u+' cnlk) '+D+' '+J);
 need('iterate convergence','TendstoUniformlyOn '+u+' '+f+' atTop '+D);
 function push(env,body,n,sort,q){
  identifier(n);requireThat(!env.has(n)&&!symbols.includes(n)&&n!==init.base,'Binder collision '+n);
  const local=new Map(env);local.set(n,sort);return {env:local,body:[...body,{n,sort,quantifier:q}]};
 }
 function checkArgument(arg,body){
  // The chosen point is already restricted. Integral variables are covered by the segment inclusion.
  if(arg!==x&&!body.some(b=>b.n===arg&&b.sort==='Real'))need('function argument',arg+' ∈ '+D,body);
 }
 function term(t,env=variables,body=[],sort='Real'){
  requireThat(t?.kind,'Missing term');
  const a=t.args||[];
  const sub=(p,s=sort)=>term(p,env,body,s);
  function checkArity(n){requireThat(a.length===n,'Wrong arity for '+t.kind)}
  function real(){requireThat(sort==='Real','Expected real expression')}
  switch(t.kind){
   case 'Variable':requireThat(env.get(identifier(t.name))===sort,'Unbound or mistyped variable '+t.name);return t.name;
   case 'Number':requireThat(typeof t.value==='string'&&/^[0-9]+$/.test(t.value),'Invalid natural literal');return t.value;
   case 'Group':checkArity(1);return sub(a[0]);
   case 'Binary':checkArity(2);requireThat((sort==='Nat'?['+','*']:['+','-','*','/']).includes(t.op),'Unsupported operator '+t.op);
    return '('+sub(a[0])+' '+t.op+' '+sub(a[1])+')';
   case 'Index':real();checkArity(2);
    requireThat(a[0].kind==='Variable'&&a[0].name===init.base&&a[1].kind==='Number'&&a[1].value===String(init.index),'Undeclared indexed scalar');
    return init.lean;
   case 'Call':{
    real();const fn=t.callee;
    if(fn.kind==='Index'){
     checkArity(1);requireThat(fn.args.length===2&&fn.args[0].kind==='Variable'&&fn.args[0].name===f,'Unknown indexed function');
     const index=sub(fn.args[1],'Nat'),arg=sub(a[0]);checkArgument(arg,body);
     return '('+u+' '+index+' '+arg+')';
    }
    requireThat(fn.kind==='Variable','Unsupported callee');
    if(fn.name===f){
     checkArity(1);const arg=sub(a[0]);checkArgument(arg,body);return '('+f+' '+arg+')';
    }
    requireThat(fn.name===F,'Undeclared function '+fn.name);checkArity(2);
    const t0=sub(a[0]),y=sub(a[1]);
    // The segment is independent of the natural index in this fragment.
    const ordered=body.slice().sort((a,b)=>a.sort===b.sort?0:a.sort==='Nat'?-1:1);
    need('field domain','('+t0+', '+y+') ∈ '+I+' ×ˢ '+J,ordered);
    return '('+F+' ('+t0+', '+y+'))';
   }
   case 'Integral':{
    real();checkArity(2);
    requireThat(t.bindingType==='Real'&&a[1].kind==='Differential'&&a[1].args.length===1&&a[1].args[0].kind==='Variable'&&a[1].args[0].name===t.name,'Differential disagrees with binder');
    const lo=sub(t.lower),hi=sub(t.upper),n=identifier(t.name),segment='(Set.uIcc '+lo+' '+hi+')';
    const local=push(env,body,n,'Real','∀ '+n+' ∈ '+segment+', ');
    const g=term(a[0],local.env,local.body);
    need('oriented segment inside time domain',segment+' ⊆ '+D,body);
    need('integrability','IntervalIntegrable (fun '+n+' : ℝ => '+g+') volume '+lo+' '+hi,body);
    segments.set(segment,{lo,hi});integrals.push({name:n,segment,integrand:g,outer:body.map(b=>b.n)});
    return '(∫ '+n+' in '+lo+'..'+hi+', '+g+')';
   }
   case 'Aggregate':{
    real();checkArity(1);
    const route=t.lower?.kind==='Group'?t.lower.args[0]:t.lower;
    requireThat(t.op==='lim'&&t.domainKind==='Approach'&&route?.kind==='Arrow'&&route.op==='→'&&route.args.length===2&&route.args[0].kind==='Variable'&&route.args[0].name===t.name&&route.args[1].kind==='Infinity'&&!t.upper,'Only sequential limits to positive infinity are supported');
    const n=identifier(t.name),local=push(env,body,n,'Nat','∀ '+n+' : ℕ, ');
    const v=term(a[0],local.env,local.body),seq='(fun '+n+' : ℕ => '+v+')',lim='(limUnder atTop '+seq+')';
    need('limit exists','Tendsto '+seq+' atTop (𝓝 '+lim+')',body);
    limSeqs.push({name:n,expression:v,outer:body.map(b=>b.n)});return lim;
   }
   default:throw Error('Unsupported analytic expression '+t.kind);
  }
 }
 requireThat(calc?.edges?.length&&calc.conclusion&&!calc.diagnostic,'Incomplete or incompatible calculation');
 const endpoints=[];
 for(const e of calc.edges){
  const g=e.obligation.goal;
  requireThat(e.op==='='&&g.kind==='Relation'&&g.op==='='&&g.args.length===2,'Only equality links are supported');
  if(!endpoints.length)endpoints.push(g.args[0]);else assert.deepEqual(endpoints.at(-1),g.args[0],'Discontinuous AST chain');
  endpoints.push(g.args[1]);
 }
 assert.deepEqual(calc.conclusion.args,[endpoints[0],endpoints.at(-1)],'Incorrect calculation conclusion');
 const terms=endpoints.map(t=>term(t));
 // Build convergence obligations from the two actual integrands, never from advisory text.
 for(const [segment] of segments){
  const first=integrals.find(g=>g.segment===segment&&!g.outer.length);
  const family=integrals.find(g=>g.segment===segment&&g.outer.length===1);
  requireThat(first&&family,'Need a limit integrand and an indexed family on the same segment');
  const sequence='(fun '+family.outer[0]+' : ℕ => fun '+family.name+' : ℝ => '+family.integrand+')';
  const limit='(fun '+first.name+' : ℝ => '+first.integrand+')';
  need('composed uniform convergence','TendstoUniformlyOn '+sequence+' '+limit+' atTop '+segment);
 }
 // A pointwise recurrence is a sufficient justification of a link between adjacent sequential limits.
 for(let i=1;i<endpoints.length;i++){
  const l=endpoints[i-1],r=endpoints[i];
  if(l.kind!=='Aggregate'||r.kind!=='Aggregate')continue;
  const left=limSeqs.find(q=>!q.outer.length&&terms[i-1]==='(limUnder atTop (fun '+q.name+' : ℕ => '+q.expression+'))');
  const right=limSeqs.find(q=>!q.outer.length&&terms[i]==='(limUnder atTop (fun '+q.name+' : ℕ => '+q.expression+'))');
  requireThat(left&&right,'Unresolved sequence body');
  const atIndex=q=>'(fun '+q.name+' : ℕ => '+q.expression+') cnlk';
  need('sufficient pointwise recurrence','∀ cnlk : ℕ, '+atIndex(left)+' = '+atIndex(right));
 }
 const obligations=Array.from(conditions,([proposition,reason],i)=>({label:'cnlNeed'+(i+1),reason,proposition}));
 const lines=['import HumanProof','open Filter MeasureTheory Set Topology','open scoped HumanProof',
  'set_option humanProof.auto false','set_option maxHeartbeats 3200000','',
  '-- Continuous field on the declared rectangle and a point in the local interval.',
  '-- Every additional analytic condition below is a pending obligation.',
  'example ('+I+' '+J+' : Set ℝ) ('+F+' : ℝ × ℝ → ℝ) ('+f+' : ℝ → ℝ) ('+u+' : ℕ → ℝ → ℝ)',
  '    ('+h+' '+x+' '+init.lean+' : ℝ) (cnlField : ContinuousOn '+F+' ('+I+' ×ˢ '+J+'))',
  '    (cnlPoint : '+x+' ∈ '+D+') :',
  '    '+terms[0]+' = '+terms.at(-1)+' := by','  declarative',
  ...obligations.map(o=>'    have '+o.label+' : '+o.proposition),'    calc',
  ...terms.slice(1).map((right,i)=>'      '+terms[i]+' = '+right),'    conclude',''];
 return {lean:lines.join('\n'),obligations,terms,integrals,limSeqs};
}
module.exports={root,readChain,replay,lower};
if(require.main===module){
 const [input,definitions,signature,out]=process.argv.slice(2);
 requireThat(out,'Usage: node analytic.cjs PROOF.json DEFINITIONS.json CONTEXT.json OUTPUT.lean');
 const json=p=>JSON.parse(fs.readFileSync(p,'utf8'));
 const source=readChain(json(input),json(definitions)),ctx=json(signature),result=lower(source.calc,ctx);
 const hints=source.calc.edges.flatMap((e,i)=>e.hints.map(h=>({edge:i+1,payload:h.payload})));
 const bare=source.clauses.map(({cnl,tree})=>{
  for(const h of tree.hints.slice().reverse()){assert.equal(cnl.slice(h.start,h.end),h.wording);cnl=cnl.slice(0,h.start)+cnl.slice(h.end)}
  return cnl;
 });
 const clean=replay(bare,source.before);
 assert.deepEqual(clean.edges.map(e=>e.obligation.goal),source.calc.edges.map(e=>e.obligation.goal));
 assert.deepEqual(lower(clean,ctx),result);
 fs.writeFileSync(out,result.lean);
 fs.writeFileSync(out+'.json',JSON.stringify({input:source.clauses.map(x=>x.cnl),hints,erasureVerified:true,context:ctx,
   terms:result.terms,obligations:result.obligations,integrals:result.integrals,limits:result.limSeqs},null,2)+'\n');
 console.log(result.terms.length-1,'links,',result.obligations.length,'conditions,',hints.length,'advisory hints, erasure checked.');
}
