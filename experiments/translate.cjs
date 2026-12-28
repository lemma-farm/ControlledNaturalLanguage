'use strict';
// This visitor only receives ordered sections and syntax trees. It never sees a proof name or clause address.
const fs=require('node:fs'),path=require('node:path');
const root=path.resolve(process.env.CNL_ROOT||[path.join(__dirname,'..'),path.join(__dirname,'../..'),path.join(__dirname,'../ControlledNaturalLanguage')].find(p=>fs.existsSync(path.join(p,'parser/corpus.js')))||'.');
const Grammar=require(path.join(root,'parser/corpus.js'));
const Alignment=require(path.join(root,'alignment.js'));
function check(test,why){if(!test)throw Error(why)}
function parse(input,definitions=[]){
 const clauses=Array.isArray(input.statement)?[
  ...input.statement.map(cnl=>({section:'statement',cnl})),...input.body.map(cnl=>({section:'body',cnl}))]
  :Alignment.project(Alignment.prepare(input),'expandedCnl').filter(r=>r.section!=='name');
 let ctx={vocabulary:[...definitions,...Object.values(require(path.join(root,'vocabulary.json')))]};
 return clauses.map(({section,cnl},i)=>{
  const r=Grammar.parseOne(cnl,ctx);ctx=r.next;
  check(r.ast,'Unsupported clause '+(i+1)+': '+r.diagnostic?.message);
  return {section,tree:r.ast};
 });
}
const allowedTypes=new Map([['Real','ℝ'],['Real → Real','ℝ → ℝ']]);
function id(n){
 check(typeof n==='string'&&/^[a-zA-Z][a-zA-Z0-9_]*$/.test(n)&&! /^(by|let|fun|in|theorem|have|def|end|example|do|if|then|else|cnl.*)$/.test(n),'Invalid or reserved identifier '+n);
 return n;
}
function type(t){check(allowedTypes.has(t),'Unsupported type '+t);return allowedTypes.get(t)}
function relation(op){check(['<','>','≤','≥','=','≠','∈'].includes(op),'Unsupported relation '+op);return op}
function compile(rows,{auto=false,checkOrder=true}={}){
 const lines=['import HumanProof','open scoped HumanProof','set_option humanProof.auto '+Boolean(auto),'set_option maxHeartbeats 1500000'];
 let serial=0;
 const name=()=> 'cnl'+(++serial);
 const scope=new Map(),domains=new Map(),binders=[],assumptions=[],orders=new Set(),trace=[];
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
 const statement=[],proof=[];
 for(const {section,tree:t} of rows){
  const record={position:trace.length+1,kind:t.kind,section,holes:(t.holes||[]).map(h=>h.role),advisory:(t.hints||[]).map(h=>h.payload||h.wording),actions:[]};
  trace.push(record);
  if(section==='statement')statement.push([t,record]);
  else if(section==='body')proof.push([t,record]);
  else {check(t.kind==='Explain','Unsupported non-proof section '+section);record.actions.push('explanation only')}
 }
 let target,fragment;
 for(const [t,r] of statement){
  const first=t.args?.[0];
  check(!target,'Unexpected clause after theorem target');
  if(fragment){
   check(fragment.kind==='AlternativeStart'?t.kind==='Assume'&&first.kind==='Or'&&expr(fragment.args[0],scope)===expr(first.args[0],scope):
    t.kind==='Exists'&&fragment.name===t.name&&expr({...t,args:[fragment.args[0],t.args[1]]},scope)===expr(t,scope),'Incomplete or mismatched statement fragment');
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
     if(checkOrder&&domain.leftClosed&&domain.rightClosed)orders.add(domain.args.map(x=>expr(x,scope)).join(' ≤ '));
    }else check(t.bindingType==='Real'&&first.op==='∈'&&first.args[0].name===t.name&&first.args[1].name==='ℝ','Unsupported fixed object');
    declare(scope,t.name,t.bindingType);binders.push('('+t.name+' : '+type(t.bindingType)+')');r.actions.push('parameter');break;
   }
   case 'Assume':assumptions.push({n:name(),prop:first});binders.push('('+assumptions.at(-1).n+' : '+expr(first,scope)+')');r.actions.push('hypothesis');break;
   case 'AlternativeStart':case 'ExistentialBinder':fragment=t;r.actions.push('joined with following clause');break;
   case 'Assert':case 'Exists':target=expr(t.kind==='Assert'?first:t,scope);r.actions.push('theorem target');break;
   default:throw Error('Unsupported statement operation '+t.kind);
  }
 }
 check(target&&!fragment,'Missing theorem target');
 lines.push('example '+binders.join(' ')+' : '+target+' := by','  declarative');
 for(const order of orders)lines.push('    have '+name()+' : '+order+' -- interval convention left open');
 function visit(body,env,indent){
  const put=s=>lines.push(' '.repeat(indent)+s);
  const pending=new Set();
  for(let i=0;i<body.length;i++){
   const [t,r]=body[i],a=t.args||[];
   const record=x=>r.actions.push(x);
   function claim(x){
    if(x.kind==='And'){for(const conjunct of x.args)claim(conjunct);return}
    if(x.kind==='ConstantFunctionClaim'){claim(x.args[0]);return}
    if(['EachCase','Exhaustive'].includes(x.kind)){record('case summary only, no fact added');return}
    if(x.kind==='Hole'||x.args?.some(y=>y.kind==='Hole')){record('unresolved claim omitted: '+x.kind);return}
    const prop=expr(x,env),h=name();put('have '+h+' : '+prop);record('obligation '+h);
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
    put('rcases '+matches[0].n+' with '+names.join(' | '));
    for(const [k,b] of blocks.entries()){
     b.record.actions.push('case '+names[k]);put('·');visit(b.steps,new Map(env),indent+2);
    }
    return;
   }
   const following=body[i+1]?.[0].calc;
   if(t.calc?.edges.length&&following&&following.edges.length>t.calc.edges.length&&
      following.edges[0].operatorSpan.atom===t.calc.edges[0].operatorSpan.atom){
    record('extended by next display');continue;
   }
   if(t.calc&&t.calc.edges.length>1){
    const c=t.calc;check(c.conclusion&&!c.diagnostic&&!c.requirements.length,'Unresolved calculation type or direction');
    put('calc');
    for(const edge of c.edges){const g=edge.obligation.goal;put('  '+expr(g.args[0],env)+' '+relation(g.op)+' '+expr(g.args[1],env))}
    record('calculation with '+c.edges.length+' links');continue;
   }
   switch(t.kind){
    case 'Explain':record('explanation only');break;
    case 'Define':{
     const d=a[0],[lhs,rhs]=d.args;
     check(d.kind==='Definition'&&d.name===t.name&&lhs.kind==='Call'&&lhs.callee.name===d.name&&lhs.args.length===1&&lhs.args[0].kind==='Variable'&&d.bindingType==='Real → Real','Unsupported definition shape');
     const local=new Map(env),arg=lhs.args[0].name;declare(local,arg,'Real');
     const value=expr(rhs,local);declare(env,d.name,d.bindingType);
     put('let '+d.name+' : '+type(d.bindingType)+' := fun '+arg+' => '+value);record('local definition');break;
    }
    case 'Assert':case 'Conjoin':claim(a[0]);break;
    case 'And':case 'Implies':case 'ContinuousOn':claim(t);break;
    case 'Infer':check(a.length===2,'Malformed inference');claim(a[1]);record('reason is advisory');break;
    case 'Transform':check(a.length===4,'Malformed transformation');claim(a[1]);claim(a[3]);record('operation is advisory');break;
    case 'ContinuousDifference':check(a.length===4&&a[3].kind==='Interval','Malformed continuity claim');claim({kind:'ContinuousOn',args:a.slice(-2)});record('reason is advisory');break;
    case 'Choose':{
     if(t.provisional){check(!pending.has(t.name),'Ambiguous provisional witness');pending.add(t.name);record('wait for explicit witness property');break}
     check(t.obligation==='Exists'&&t.bindingType==='Real','Unsupported choice');
     const prop=expr(t,env);declare(env,t.name,t.bindingType);pending.delete(t.name);
     put('choose ⟨'+t.name+', '+name()+', '+name()+'⟩ : '+prop);record('existence obligation');break;
    }
    default:throw Error('Unsupported proof operation '+t.kind);
   }
  }
  check(!pending.size,'Unresolved provisional witness');put('conclude');
 }
 visit(proof,new Map(scope),4);
 return {lean:lines.join('\n')+'\n',trace,model:{domain:'total real functions, continuity restricted to declared intervals',openIntervalConventions:[...orders]}};
}
module.exports={compile,parse,root};
if(require.main===module){
 const [input,output,defs,...options]=process.argv.slice(2);
 check(input&&output,'Usage: node translate.cjs INPUT.json OUTPUT.lean [DEFINITIONS.json|-] [--auto]');
 const json=file=>JSON.parse(fs.readFileSync(file,'utf8'));
 const rows=parse(json(input),defs&&defs!=='-'?json(defs):[]);
 const result=compile(rows,{auto:options.includes('--auto')});
 fs.writeFileSync(output,result.lean);fs.writeFileSync(output+'.json',JSON.stringify({trace:result.trace,model:result.model},null,2)+'\n');
}
