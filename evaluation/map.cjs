'use strict';
// A syntax-directed translator. This module has no file, address or corpus access.
// The calling layer owns source collation, edition policies and alignment.
const assert=require('node:assert/strict');
const version='1.1.0-validation';
const ident=/^[\p{L}_][\p{L}\p{N}_'.₀-₉]*$/u;
const terms=/[\u0000-\u001f`]|--|\/-|-\/|#|;|\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|opaque|elab|macro|syntax|set_option|namespace|theorem|import|instance|decreasing_by|implemented_by|run_tac|native_decide|by|example|def)\b/u;
function check(ok,msg){if(!ok)throw Error(msg)}
function term(s){
 check(typeof s==='string'&&s.trim()&&!terms.test(s),'Expected one mathematical term, found '+s);
 return s.trim();
}
function parse(sentence){
 check(typeof sentence==='string','Expected a controlled sentence');
 const params=[],shape=sentence.replace(/\x60([^\x60]+)\x60/g,(_,value,start)=>{
  params.push({value:term(value),start:start+1,end:start+1+value.length});return '§';
 });
 check(!sentence.includes('§'),'Reserved delimiter');
 const actions={'Fix §.':'Fix','Assume §.':'Assume','Show §.':'Show','Define § as §.':'Define',
    'Have §.':'Have','Choose § such that §.':'Choose','Conclude.':'Conclude','Explain.':'Explain',
    'When §, show §.':'When','Suffices §.':'Suffices','Introduce §.':'Introduce','Prove §.':'Claim','End proof.':'End'};
 const kind=actions[shape];
 check(typeof kind==='string','Unknown production '+shape);
 check(params.length===shape.split('§').length-1,'Wrong arity');
 const values=params.map(x=>x.value),[x,y]=values;
 if(kind==='Fix'||kind==='Assume'){
  check(/^[({\[].*[)}\]]$/u.test(x)&&!x.includes(':='),'Expected a typed binder');
  if(kind==='Assume')check(/^\([\p{L}_][\p{L}\p{N}_']*\s*:\s*.+\)$/u.test(x),'Expected one named hypothesis');
 }
 if(kind==='Define')check(/^[\p{L}_][\p{L}\p{N}_']*(?:\s|:|\()/.test(x)||ident.test(x)||/^[\p{L}_]/u.test(x),'Expected a definition signature');
 if(kind==='When')check(/^[\p{L}_][\p{L}\p{N}_']*\s*:\s*.+$/u.test(x),'Expected one scoped hypothesis');
 if(kind==='Choose')check(/^(?:⟨[\p{L}\p{N}_', ⟨⟩]+⟩|[\p{L}_][\p{L}\p{N}_']*)$/u.test(x),'Invalid witness pattern');
 if(kind==='Introduce')check(x.split(/\s+/).every(t=>ident.test(t)),'Expected binder names');
 return {kind,params,values,start:0,end:sentence.length};
}
function compile(input){
 const {prelude=[],body,records=[],opens=[],scopes=[],imports=[]}=input;
 const checkNames=xs=>xs.map(s=>{check(ident.test(s),'Invalid namespace '+s);return s});
 const nodes=[...prelude,...body],hasHint=body.some(a=>a.kind==='Explain');
 const output=[],marks=new Map();
 let length=0,line=1;
 const append=s=>{output.push(s);length+=s.length;line+=(s.match(/\n/g)||[]).length};
 const put=s=>append(s+'\n');
 function mark(a,s){
  check(s&&!s.includes('\n'),'Command must be nonempty and single-line');
  const range={start:length,end:length+s.length,line};
  append(s);
  if(!marks.has(a))marks.set(a,[]);
  marks.get(a).push(range);
 }
 for(const mod of new Set(['HumanProof','Mathlib',...(hasHint?['ProseHint']:[]),...checkNames(imports)])){
  check(['HumanProof','ProseHint','Mathlib'].includes(mod)||mod.startsWith('Mathlib.'),'Unapproved import');
  put('import '+mod);
 }
 put('open scoped HumanProof');put('set_option humanProof.auto false');
 put('set_option maxHeartbeats 3200000');put('set_option maxRecDepth 8192');
 put('noncomputable section');
 if(opens.length)put('open '+checkNames(opens).join(' '));
 if(scopes.length)put('open scoped '+checkNames(scopes).join(' '));
 for(const rec of records){
  check(rec.fields?.length,'Empty structure');
  put('structure '+term(rec.signature)+' where');
  for(const field of rec.fields){check(field.includes(':'),'Untyped field');put('  '+term(field))}
 }
 for(const a of prelude){
  check(['Define','Fix','Assume','Show'].includes(a.kind),'Illegal prelude operation');
  if(a.kind==='Define'){mark(a,'def '+a.values[0]+' := '+a.values[1]);put('')}
 }
 const targets=nodes.filter(a=>a.kind==='Show');
 check(targets.length===1,'Expected one target, got '+targets.length);
 append('theorem reading');
 for(const a of nodes.filter(a=>a.kind==='Fix'||a.kind==='Assume')){
  append(' ');mark(a,a.values[0]);
 }
 append(' : ');mark(targets[0],targets[0].values[0]);put(' := by');put('  declarative');
 let serial=0,depth=0,finished=false;
 const fresh=()=> 'step_'+(++serial);
 for(const a of body){
  if(['Fix','Assume','Show'].includes(a.kind))continue;
  check(!finished,'Step after final conclusion');
  const [x,y]=a.values;
  const named=typeof x==='string'&&/^([\p{L}_][\p{L}\p{N}_']*)\s*:(?![:=])/u.test(x);
  let command;
  switch(a.kind){
   case 'When':{
    const j=x.indexOf(':'),name=x.slice(0,j).trim(),premise=x.slice(j+1).trim();
    append(' '.repeat(4+2*depth));mark(a,'claim '+fresh()+' : ('+premise+') → ('+y+') :=');put('');
    depth++;append(' '.repeat(4+2*depth));mark(a,'intro '+name);put('');continue;
   }
   case 'Have':command='have '+(named?x:fresh()+' : '+x);break;
   case 'Claim':command='claim '+(named?x:fresh()+' : '+x)+' :=';break;
   case 'End':check(depth>0,'Missing subproof');depth--;continue;
   case 'Suffices':command='suffices '+x;break;
   case 'Introduce':command='intro '+x;break;
   case 'Choose':command='choose '+x+' : '+y;break;
   case 'Define':command='let '+x+' := '+y;break;
   case 'Conclude':command='conclude';finished=depth===0;break;
   case 'Explain':check(a.review&&a.prose?.trim(),'Missing explicit explanation review');command='Hint '+JSON.stringify(a.prose);break;
   default:throw Error('Unsupported node '+a.kind);
  }
  append(' '.repeat(4+2*depth));mark(a,command);put('');
  if(a.kind==='Claim')depth++;
 }
 check(!depth,'Unclosed subproof');
 if(!finished)put('    conclude');
 const code=output.join('');
 const trace=nodes.map(a=>({kind:a.kind,ranges:marks.get(a)||[]}));
 for(const [i,t] of trace.entries())assert(t.ranges.length||nodes[i].kind==='End');
 return {version,code,trace};
}
module.exports={parse,compile,version};
