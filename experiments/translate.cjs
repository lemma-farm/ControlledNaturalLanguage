'use strict';
// This visitor only receives ordered sections and syntax trees. It never sees a proof name or clause address.
const fs=require('node:fs'),path=require('node:path');
const root=path.resolve(process.env.CNL_ROOT||[path.join(__dirname,'..'),path.join(__dirname,'../..'),path.join(__dirname,'../ControlledNaturalLanguage')].find(p=>fs.existsSync(path.join(p,'parser/corpus.js')))||'.');
const Grammar=require(path.join(root,'parser/corpus.js'));
const Alignment=require(path.join(root,'alignment.js'));
function check(test,why){if(!test)throw Error(why)}
function parse(input,definitions=[],{base=false}={}){
 const clauses=Array.isArray(input.statement)?[
  ...input.statement.map(cnl=>({section:'statement',cnl})),...input.body.map(cnl=>({section:'body',cnl}))]
  :Alignment.project(Alignment.prepare(input),base?'cnl':'expandedCnl').filter(r=>r.section!=='name');
 let ctx={vocabulary:[...definitions,...Object.values(require(path.join(root,'vocabulary.json')))]};
 return clauses.map(({section,cnl,text,op},i)=>{
  const r=Grammar.parseOne(cnl,ctx);ctx=r.next;
  check(r.ast,'Unsupported clause '+(i+1)+': '+r.diagnostic?.message);
  if(section==='commentary'){
   check(op==='Explain'&&r.ast.kind==='Explain'&&text?.trim()&&!/[\u0000-\u001f]/u.test(text),
    'Prose needs a reviewed explanation and a single source string');
   return {section,tree:r.ast,cnl,prose:text};
  }
  check(r.ast.kind!=='Explain','Explanatory text needs an explicit commentary annotation');
  return {section,tree:r.ast,cnl};
 });
}
const allowedTypes=new Map([['Real','ℝ'],['Real → Real','ℝ → ℝ']]);
function id(n){
 check(typeof n==='string'&&/^[a-zA-Z][a-zA-Z0-9_]*$/.test(n)&&! /^(by|let|fun|in|theorem|have|def|end|example|do|if|then|else|cnl.*)$/.test(n),'Invalid or reserved identifier '+n);
 return n;
}
function type(t){check(allowedTypes.has(t),'Unsupported type '+t);return allowedTypes.get(t)}
function relation(op){check(['<','>','≤','≥','=','≠','∈'].includes(op),'Unsupported relation '+op);return op}
function compile(rows,{auto=false,checkOrder=true,contextual=false,base=false}={}){
 const lines=['import HumanProof',...(rows.some(r=>r.section==='commentary')?['import ProseHint']:[]),'open scoped HumanProof','set_option humanProof.auto '+Boolean(auto),'set_option maxHeartbeats 1500000'];
 let serial=0;
 const name=()=> 'cnl'+(++serial);
 const scope=new Map(),domains=new Map(),binders=[],assumptions=[],orders=new Map(),trace=[];
 const header=lines.length+1;
 // Source positions are ordinal, independent of editor IDs. A linked operation can
 // refer to an existing line without asserting another fact there.
 function note(r,role,mode,reason,at=[],detail={}){
  const refs=[...new Set(at)];
  r.lines=[...new Set([...r.lines,...refs])].sort((a,b)=>a-b);
  r.operations.push({role,mode,reason,lines:refs,...detail});
  r.actions.push(reason);
 }
 function nodes(x,fn){
  if(!x)return;
  fn(x);
  if(x.callee)nodes(x.callee,fn);
  for(const arg of x.args||[])nodes(arg,fn);
  for(const premise of x.premises||[])nodes(premise,fn);
 }
 function contains(x,test){let found=false;nodes(x,n=>{if(test(n))found=true});return found}
 function declare(env,n,t){check(!env.has(id(n)),'Duplicate binding '+n);env.set(n,type(t));}
 function expr(t,env){
  check(t&&t.kind,'Missing expression');
  const a=t.args||[],at=i=>expr(a[i],env),all=()=>a.map(x=>expr(x,env));
  function arity(n){check(a.length===n,'Wrong arity for '+t.kind)}
  switch(t.kind){
   case 'Variable':check(env.has(id(t.name)),'Unbound variable '+t.name);return t.name;
   case 'Number':check(/^[0-9]+$/.test(t.value),'Invalid number');return String(t.value);
   case 'Call':arity(1);return '('+expr(t.callee,env)+' '+at(0)+')';
   case 'Lambda':{arity(2);const local=new Map(env);declare(local,t.name,'Real');check(a[0].name===t.name,'Bad lambda binder');return '(fun '+id(t.name)+' : ℝ => '+expr(a[1],local)+')'}
   case 'Interval':arity(2);return '(Set.I'+(t.leftClosed?'c':'o')+(t.rightClosed?'c':'o')+' '+all().join(' ')+')';
   case 'Binary':check(['+','-','*','/','^'].includes(t.op),'Unsupported operator '+t.op);arity(2);return '('+at(0)+' '+t.op+' '+at(1)+')';
   case 'Relation':arity(2);return '('+at(0)+' '+relation(t.op)+' '+at(1)+')';
   case 'Member':arity(2);return '('+at(0)+' ∈ '+at(1)+')';
   case 'Chain':arity(t.ops.length+1);return '('+t.ops.map((op,i)=>at(i)+' '+relation(op)+' '+at(i+1)).join(' ∧ ')+')';
   case 'Or':case 'And':case 'Implies':arity(2);return '('+all().join({Or:' ∨ ',And:' ∧ ',Implies:' → '}[t.kind])+')';
   case 'Continuous':{arity(1);const f=at(0);return domains.has(f)?'(ContinuousOn '+f+' '+expr(domains.get(f),env)+')':'(Continuous '+f+')'}
   case 'ContinuousOn':arity(2);return '(ContinuousOn '+all().join(' ')+')';
   case 'Exists':case 'Choose':{
    arity(2);check(a[0].op==='∈'&&a[0].args[0].name===t.name&&a[0].args[1].kind==='Interval','Unsupported witness domain');
    const local=new Map(env);declare(local,t.name,'Real');
    return '(∃ '+id(t.name)+' : ℝ, '+a.map(x=>expr(x,local)).join(' ∧ ')+')';
   }
   default:throw Error('Unsupported or unresolved expression '+t.kind);
  }
 }
 const statement=[],proof=[],comments=[];
 for(const {section,tree:t,cnl,prose} of rows){
  // Preserve the entire parse, including secondary premises, calculation edges,
  // exact hints and hole environments. Never use source text to select a rule.
  const record={position:trace.length+1,kind:t.kind,section,source:cnl,syntax:t,
   holes:(t.holes||[]).map(h=>h.role),references:(t.holes||[]).map(h=>({
    id:h.id,role:h.role,type:h.type,start:h.start,end:h.end,wording:cnl?.slice(h.start,h.end),
    candidates:h.candidates,scope:h.scope?.map(s=>s.index),status:'unresolved'})),
   advisory:(t.hints||[]).map(h=>h.payload||h.wording),actions:[],lines:[],scope:[],operations:[]};
  trace.push(record);
  for(const [i,h] of (t.hints||[]).entries())note(record,'hints['+i+']','metadata','Optional search hint only. No assumption, obligation or lemma application.',[],{wording:h.wording});
  if(section==='statement')statement.push([t,record]);
  else if(section==='body')proof.push([t,record]);
  else {
   check(section==='commentary'&&t.kind==='Explain'&&typeof prose==='string'&&prose.trim()&&!/[\u0000-\u001f]/u.test(prose),
    'Unsupported or unreviewed non-proof section '+section);
   comments.push({record,prose});
  }
 }
 let target,fragment,fragmentRecord,targetRecord;
 for(const [t,r] of statement){
  const first=t.args?.[0];
  check(!target,'Unexpected clause after theorem target');
  if(fragment){
   check(fragment.kind==='AlternativeStart'?t.kind==='Assume'&&first.kind==='Or'&&expr(fragment.args[0],scope)===expr(first.args[0],scope):
    t.kind==='Exists'&&fragment.name===t.name&&expr({...t,args:[fragment.args[0],t.args[1]]},scope)===expr(t,scope),'Incomplete or mismatched statement fragment');
   note(fragmentRecord,'continuation','linked','Joined with the following statement fragment.',[header],{positions:[r.position]});
   note(r,'prefix','linked','Continues an earlier fragment in the same statement.',[header],{positions:[fragmentRecord.position]});
   fragment=null;
  }
  switch(t.kind){
   case 'Fix':{
    if(first.kind==='Declaration'){
     const domain=first.args[1];
     check(first.name===t.name&&t.bindingType==='Real → Real'&&domain.kind==='Interval'&&first.args[2].name==='ℝ','Unsupported function declaration');
     for(const bound of domain.args)if(bound.kind==='Variable'&&!scope.has(bound.name)){
      declare(scope,bound.name,'Real');binders.push('('+bound.name+' : ℝ)');
     }
     domains.set(t.name,domain);
     if(checkOrder&&domain.leftClosed&&domain.rightClosed){
      const order=domain.args.map(x=>expr(x,scope)).join(' ≤ ');
      if(!orders.has(order))orders.set(order,[]);
      orders.get(order).push(r);
     }
    }else check(t.bindingType==='Real'&&first.op==='∈'&&first.args[0].name===t.name&&first.args[1].name==='ℝ','Unsupported fixed object');
    declare(scope,t.name,t.bindingType);binders.push('('+t.name+' : '+type(t.bindingType)+')');
    note(r,'parameter','emitted',first.kind==='Declaration'?'Total real function with interval endpoints bound as parameters. Domain retained for continuity.':'Real parameter.',[header]);break;
   }
   case 'Assume':assumptions.push({n:name(),prop:first,record:r});binders.push('('+assumptions.at(-1).n+' : '+expr(first,scope)+')');note(r,'hypothesis','emitted','Explicit theorem hypothesis.',[header]);break;
   case 'AlternativeStart':case 'ExistentialBinder':fragment=t;fragmentRecord=r;break;
   case 'Assert':case 'Exists':target=expr(t.kind==='Assert'?first:t,scope);targetRecord=r;note(r,'target','emitted','Theorem target.',[header]);break;
   default:throw Error('Unsupported statement operation '+t.kind);
  }
 }
 check(target&&!fragment,'Missing theorem target');
 lines.push('example '+binders.join(' ')+' : '+target+' := by','  declarative');
 for(const {record,prose} of comments){
  lines.push('    Hint '+JSON.stringify(prose));
  note(record,'commentary','inert','Verbatim author explanation. Hint leaves the proof state unchanged.',[lines.length],{prose});
 }
 for(const [order,records] of orders){
  lines.push('    have '+name()+' : '+order+' -- interval convention left open');
  for(const r of records)note(r,'domain convention','emitted','Extra modeling obligation for the declared interval, not a hypothesis.',[lines.length]);
 }
 function visit(body,env,indent,branch=null){
  const put=s=>lines.push(' '.repeat(indent)+s);
  const pending=new Map(),deferred=[],intervals=new Map(),witnesses=new Map(),prefixes=[];
  function remember(map,domain,record,line){
   if(domain?.kind!=='Interval')return;
   const key=expr(domain,env);
   if(!map.has(key))map.set(key,{domain,positions:[],lines:[]});
   const hit=map.get(key);
   hit.positions.push(record.position);hit.lines.push(line);
  }
  function resolveDomain(x,r,role){
   if(!['ContinuousOn','Member'].includes(x.kind)||x.args?.length!==2)return x;
   const [subject,hole]=x.args;
   if(hole.kind!=='Hole'||hole.role!=='domain'||hole.type!=='Set Real')return x;
   const ref=r.references.find(h=>h.id===hole.id);
   const membership=x.kind==='Member';
   // Only explicit intervals already mentioned in this lexical scope qualify.
   // Membership needs the same chosen witness AND the unique target domain.
   const candidates=membership?new Map(witnesses.get(subject.name)||[]):new Map(intervals);
   if(membership){
    const goal=targetRecord.syntax,domain=goal.kind==='Exists'&&goal.args[0]?.args?.[1];
    if(domain?.kind==='Interval')remember(candidates,domain,targetRecord,header);
    if(!witnesses.has(subject.name)||!domain||domain.leftClosed||domain.rightClosed)candidates.clear();
   }
   const alternatives=[...candidates.keys()];
   if(ref)ref.intervalCandidates=alternatives;
   if(!contextual||candidates.size!==1){
    if(ref)ref.reason=!contextual?'Contextual resolution disabled.':candidates.size?'Conflicting interval antecedents.':'No accessible interval antecedent.';
    return x;
   }
   const [value,{domain,positions,lines:at}]=candidates.entries().next().value;
   const reason=membership?'The chosen witness and theorem target specify the same open interval.':'Unique explicit continuity interval in the current branch.';
   if(ref)Object.assign(ref,{status:'resolved',value,positions,reason});
   note(r,role+'.domain','reference',reason,[],{value,positions,antecedentLines:at.slice()});
   return {...x,args:[subject,domain]};
  }
  for(let i=0;i<body.length;i++){
   const [t,r]=body[i],a=t.args||[];
   if(branch)r.scope=[branch.guardPosition];
   const metadata=(role,reason,detail)=>note(r,role,'metadata',reason,[],detail);
   function claim(x,role='claim'){
    if(x.kind==='And'){check(x.args.length>=2,'Malformed conjunction');x.args.forEach((y,k)=>claim(y,role+'['+k+']'));return}
    if(x.kind==='ConstantFunctionClaim'){
     check(x.args.length===1,'Malformed constant function claim');
     metadata(role+'.classification','Constant-function classification retained with its lambda, not a second assertion.');
     claim(x.args[0],role+'.continuity');return;
    }
    if(['EachCase','Exhaustive'].includes(x.kind)){
     check(branch,'Case summary outside case split');
     const split=branch.split;
     if(x.kind==='Exhaustive'){
      check(x.args.length===1&&expr(x.args[0],env)===expr(split.hypothesis.prop,env),'Case summary disagrees with disjunction');
      note(r,role,'linked','Exhaustiveness refers to the matched disjunction and case split. No new assumption.',[header,split.line],{positions:split.positions});
     }else{
      // The reference spans sibling branches. Do not select one branch’s
      // witness or assert its property in the other branch.
      check(x.args.length===1,'Malformed case summary');
      const m=x.args[0],domain=m.kind==='Member'&&m.args[1];
      const key=domain?.kind==='Interval'?expr(domain,env):null;
      const links=split.choices.map(list=>list.filter(c=>c.domain===key));
      const matched=key&&links.every(cs=>cs.length===1);
      note(r,role,'metadata',matched?'Cross-case point reference retained. Each case has a matching witness domain, but no point is selected across branches.':'Cross-case reference retained without a unique matching witness in each branch.',
       matched?links.flat().map(c=>c.line):[split.line],{positions:split.positions,domain:key});
      r.scope=[];r.caseScopes=split.positions;
     }
     return;
    }
    const original=x;
    x=resolveDomain(x,r,role);
    if(contains(x,n=>n.kind==='Hole')){
     metadata(role,'Retained '+x.kind+' with an unresolved typed reference. It is not a Lean proposition yet.',{expression:original});return;
    }
    const needs=[...pending.keys()].filter(n=>contains(x,v=>v.kind==='Variable'&&v.name===n));
    if(base&&needs.length){
     const local=new Map(env);
     for(const n of needs)declare(local,n,pending.get(n).syntax.bindingType);
     // Validate the syntax using provisional types only. Do not introduce a
     // binder, existential property or universal closure into the Lean proof.
     expr(x,local);
     deferred.push({record:r,role,names:needs});return;
    }
    const prop=expr(x,env),h=name(),line=put('have '+h+' : '+prop);
    note(r,role,'emitted','Open obligation '+h+'.',[line],{proposition:prop});
    if(x.kind==='ContinuousOn'&&original.args[1].kind==='Interval')remember(intervals,x.args[1],r,line);
   }
   if(t.kind==='Case'){
    check(!pending.size,'Unresolved provisional witness before case split');
    const blocks=[];
    for(const entry of body.slice(i)){
     if(entry[0].kind==='Case')blocks.push({guard:entry[0].args[0],record:entry[1],steps:[]});
     else blocks.at(-1).steps.push(entry);
    }
    const matches=assumptions.filter(h=>h.prop.kind==='Or'&&h.prop.args.length===blocks.length&&h.prop.args.every((p,k)=>expr(p,env)===expr(blocks[k].guard,env)));
    check(matches.length===1,'Cases must exactly cover one disjunction in order');
    const names=blocks.map(()=>name());
    const split={line:put('rcases '+matches[0].n+' with '+names.join(' | ')),positions:blocks.map(b=>b.record.position),hypothesis:matches[0],choices:blocks.map(()=>[])};
    for(const [k,b] of blocks.entries()){
     const marker=put('·');
     b.record.scope=[b.record.position];
     note(b.record,'guard','emitted','Case '+names[k]+' uses the matching disjunct and opens a fresh branch.',[header,split.line,marker],{positions:[matches[0].record.position],guard:expr(b.guard,env),binder:names[k]});
     visit(b.steps,new Map(env),indent+2,{guardPosition:b.record.position,split,index:k});
     b.record.branch={start:marker,end:lines.length};
    }
    return;
   }
   const following=body[i+1]?.[0].calc;
   if(t.calc?.edges.length&&following&&following.edges.length>t.calc.edges.length&&
      following.edges[0].operatorSpan.atom===t.calc.edges[0].operatorSpan.atom){
    prefixes.push({record:r,count:t.calc.edges.length});continue;
   }
   if(t.calc&&t.calc.edges.length>1){
    const c=t.calc;check(c.conclusion&&!c.diagnostic&&!c.requirements.length,'Unresolved calculation type or direction');
    const at=[put('calc')];
    for(const edge of c.edges){const g=edge.obligation.goal;at.push(put('  '+expr(g.args[0],env)+' '+relation(g.op)+' '+expr(g.args[1],env)))}
    for(const p of prefixes.splice(0))note(p.record,'calc prefix','linked','Calculation continued by the following display.',at.slice(0,p.count+1),{positions:[r.position]});
    note(r,'calc','emitted','Calculation with '+c.edges.length+' open links.',at);continue;
   }
   switch(t.kind){
    case 'Explain':metadata('explanation','Explanatory prose retained without adding a logical assertion.');break;
    case 'Define':{
     const d=a[0],[lhs,rhs]=d.args;
     check(d.kind==='Definition'&&d.name===t.name&&lhs.kind==='Call'&&lhs.callee.name===d.name&&lhs.args.length===1&&lhs.args[0].kind==='Variable'&&d.bindingType==='Real → Real','Unsupported definition shape');
     const local=new Map(env),arg=lhs.args[0].name;declare(local,arg,'Real');
     const value=expr(rhs,local);declare(env,d.name,d.bindingType);
     note(r,'definition','emitted','Local function definition.',[put('let '+d.name+' : '+type(d.bindingType)+' := fun '+arg+' => '+value)]);break;
    }
    case 'Assert':case 'Conjoin':claim(a[0]);break;
    case 'And':case 'Implies':case 'ContinuousOn':case 'Member':claim(t);break;
    case 'Infer':check(a.length===2,'Malformed inference');metadata('premise','Stated reason retained as a premise reference, without assuming or proving it.',{expression:a[0]});claim(a[1]);break;
    case 'Transform':
     check(a.length===4,'Malformed transformation');
     metadata('point','Context of the transformation, not an additional binder.',{expression:a[0]});
     claim(a[1],'premise');
     metadata('operand','Transformation operation and operand retained. No rewrite tactic is run.',{operation:t.operation,expression:a[2]});
     claim(a[3],'result');break;
    case 'ContinuousDifference':
     check(a.length===4&&a[3].kind==='Interval','Malformed continuity claim');
     metadata('minuend','First term of the stated subtraction reason.',{expression:a[0]});
     metadata('subtrahend','Second term of the stated subtraction reason.',{expression:a[1]});
     claim({kind:'ContinuousOn',args:a.slice(-2)});break;
    case 'Choose':{
     if(t.provisional){
      check(!pending.has(id(t.name))&&!env.has(t.name),'Ambiguous provisional witness');
      check(t.bindingType==='Real'&&a.length===3&&a[1].name===t.name&&a[2].kind==='Hole','Malformed provisional witness');
      if(a[0].kind!=='Hole')expr(a[0],env);
      pending.set(t.name,r);metadata('argument','Proposed application argument retained without applying the cited result.',{expression:a[0]});break;
     }
     check(t.obligation==='Exists'&&t.bindingType==='Real','Unsupported choice');
     for(const [k,p] of (t.premises||[]).entries())metadata('premises['+k+']','Reason attached to the choice. No premise or applicability is introduced as a fact.',{expression:p});
     const prop=expr(t,env),earlier=pending.get(t.name);declare(env,t.name,t.bindingType);pending.delete(t.name);
     const line=put('choose ⟨'+t.name+', '+name()+', '+name()+'⟩ : '+prop);
     note(r,'choice','emitted','Open existence obligation and scoped witness.',[line],{proposition:prop,positions:earlier?[earlier.position]:[]});
     if(earlier){
      note(earlier,'witnessProperty','linked','A later explicit choice supplies the property in this branch. No separate lemma application.',[line],{positions:[r.position]});
      const ref=earlier.references.find(h=>h.role==='witnessProperty');
      if(ref)Object.assign(ref,{status:'refined',positions:[r.position],value:prop});
     }
     const domain=a[0].args[1],map=new Map();remember(map,domain,r,line);witnesses.set(t.name,map);
     if(branch)branch.split.choices[branch.index].push({domain:expr(domain,env),line});
     break;
    }
    default:throw Error('Unsupported proof operation '+t.kind);
   }
  }
  check(!prefixes.length,'Unresolved calculation prefix');
  check(base||!pending.size,'Unresolved provisional witness');
  const end=put('conclude');
  for(const entry of pending.values())note(entry,'witnessProperty','metadata','Missing witness property. The branch conclusion stays open. No witness is bound.',[end]);
  for(const d of deferred)note(d.record,d.role,'metadata','The claim depends on a provisional witness with no property at this position. Branch conclusion stays open.',[end],{names:d.names});
 }
 visit(proof,new Map(scope),4);
 for(const r of trace){
  check(r.operations.length&&r.lines.every(n=>Number.isInteger(n)&&n>=1&&n<=lines.length),'Incomplete operation trace at '+r.position);
  for(const ref of r.references)if(ref.status==='unresolved'&&!ref.reason)ref.reason='Retained as typed context only. No referent or fact was supplied by the compiler.';
 }
 return {lean:lines.join('\n')+'\n',trace,model:{domain:'total real functions, continuity restricted to declared intervals',openIntervalConventions:[...orders.keys()],base,contextual,
  traceConvention:'Positions and Lean lines start at 1. Metadata links identify context only. Source text and complete parser syntax are retained, including all unresolved terms and cited reasons.'}};
}
module.exports={compile,parse,root};
if(require.main===module){
 const [input,output,...rest]=process.argv.slice(2),defs=rest[0]?.startsWith('--')?undefined:rest.shift(),options=rest;
 check(input&&output,'Usage: node translate.cjs INPUT.json OUTPUT.lean [DEFINITIONS.json|-] [--base] [--contextual] [--auto]');
 for(const opt of options)check(['--auto','--base','--contextual'].includes(opt),'Unknown option '+opt);
 const json=file=>JSON.parse(fs.readFileSync(file,'utf8'));
 const flags={auto:options.includes('--auto'),base:options.includes('--base'),contextual:options.includes('--contextual')};
 const rows=parse(json(input),defs&&defs!=='-'?json(defs):[],flags);
 const result=compile(rows,flags);
 fs.writeFileSync(output,result.lean);fs.writeFileSync(output+'.json',JSON.stringify({trace:result.trace,model:result.model},null,2)+'\n');
}
