'use strict';
// A line-oriented source language. Only mathematics uses Lean notation.
// This file reads no alignments and no authored, historical or expected Lean.
const M=require('./map.cjs');
const q=s=>'\x60'+s+'\x60';
function split(s,needle){
 const stack=[],pairs={'(':')','{':'}','[':']','⟨':'⟩','⦃':'⦄','⟪':'⟫','⌊':'⌋','⌈':'⌉'};
 for(let i=0;i<s.length;i++){
  const c=s[i];
  if(c==='"')return;
  if(stack.length&&stack.at(-1)===c){stack.pop();continue}
  if(Object.hasOwn(pairs,c)){stack.push(pairs[c]);continue}
  if(!stack.length&&s.startsWith(needle,i))return [s.slice(0,i),s.slice(i+needle.length)];
 }
}
function phrase(value){
 // Turn only unambiguously delimited outer connectives into English.
 // Operators inside a binder, lambda, argument or local definition stay mathematical.
 if(value.startsWith('∀ ')){
  const a=split(value.slice(2),', ');
  if(a&&a.every(x=>x&&x.trim()===x))return 'for every '+q(a[0])+', '+phrase(a[1]);
 }
 if(value.startsWith('∃ ')){
  const a=split(value.slice(2),', ');
  if(a&&a.every(x=>x&&x.trim()===x))return 'there exists '+q(a[0])+' such that '+phrase(a[1]);
 }
 if(!/^(?:∃|∀|let |if |fun |match |∑|∏|∫|⋃|⋂|⨆|⨅)/u.test(value)){
  const a=split(value,' → ');
  if(a&&a.every(x=>x&&x.trim()===x)&&!/[∀∃,]/.test(a[0]))return 'if '+q(a[0])+', then '+phrase(a[1]);
 }
 return q(value);
}
function surface(node){
 const [x,y]=node.values;
 switch(node.kind){
  case 'When':return 'When '+q(x)+', show '+q(y)+'.';
  case 'Have':return 'We have '+phrase(x)+'.';
  case 'Show':return 'We must show '+phrase(x)+'.';
  case 'Assume':return 'Assume '+q(x)+'.';
  case 'Fix':return 'Fix '+q(x)+'.';
  case 'Choose':return 'Choose '+q(x)+' such that '+phrase(y)+'.';
  case 'Define':return 'Define '+q(x)+' as '+q(y)+'.';
  case 'Explain':return 'Explanation '+JSON.stringify(node.prose)+'.';
  default:return {End:'End proof.',Conclude:'Conclude.'}[node.kind]||({Claim:'Prove',Introduce:'Introduce',Suffices:'Suffices'}[node.kind]+' '+q(x)+'.');
 }
}
function sentence(s){
 if(s.startsWith('Explanation ')&&s.endsWith('.')){
  const prose=JSON.parse(s.slice(12,-1));if(typeof prose!=='string'||!prose.trim())throw Error('Missing author text');
  return {...M.parse('Explain.'),prose,review:'Explicit author annotation',surface:s};
 }
 const m=/^(We have |We must show |Choose \x60[^\x60]+\x60 such that )(.+)\.$/u.exec(s);
 if(!m)return {...M.parse(s),surface:s};
 let tail=m[2],tree=[];
 while(!/^\x60[^\x60]+\x60$/.test(tail)){
  const next=/^(for every |there exists |if )\x60([^\x60]+)\x60(, then | such that |, )(.+)$/.exec(tail);
  if(!next||({'for every ':', ','there exists ':' such that ','if ':', then '})[next[1]]!==next[3])throw Error('Incomplete quantified or conditional clause');
  tree.push({kind:{'for every ':'Forall','there exists ':'Exists','if ':'Implies'}[next[1]],argument:next[2]});tail=next[4];
 }
 let expr=tail.slice(1,-1);
 for(const {kind,argument} of [...tree].reverse())expr=kind==='Implies'?argument+' → '+expr:(kind==='Forall'?'∀ ':'∃ ')+argument+', '+expr;
 const action=m[1]==='We have '?'Have ':m[1]==='We must show '?'Show ':m[1];
 return {...M.parse(action+q(expr)+'.'),surface:s,connectives:tree};
}
function write(input){
 const lines=['Controlled mathematics 1.'];
 for(const [key,word] of [['imports','Import'],['opens','Open'],['scopes','Use scope']])
  for(const name of input[key]||[])lines.push(word+' '+q(name)+'.');
 for(const rec of input.records||[]){
  lines.push('Structure '+q(rec.signature)+'.');
  for(const x of rec.fields)lines.push('Field '+q(x)+'.');
  lines.push('End structure.');
 }
 lines.push('Context.',...input.prelude.map(surface),'Argument.',...input.body.map(surface),'End.');
 return lines.join('\n')+'\n';
}
function parse(text){
 const lines=text.trimEnd().split('\n');
 if(lines.shift()!=='Controlled mathematics 1.'||lines.pop()!=='End.')throw Error('Expected a complete controlled document');
 const o={opens:[],scopes:[],imports:[],records:[],prelude:[],body:[]};
 let section,rec;
 for(const line of lines){
  if(!section){
   if(line==='Context.'&&!rec){section='prelude';continue}
   if(line==='End structure.'&&rec){rec=null;continue}
   const m=/^(Import|Open|Use scope|Structure|Field) \x60([^\x60]+)\x60\.$/.exec(line);
   if(!m||(rec&&m[1]!=='Field'))throw Error('Invalid context declaration');
   if(m[1]==='Structure'){rec={signature:m[2],fields:[]};o.records.push(rec)}
   else if(m[1]==='Field'){if(!rec)throw Error('Unscoped field');rec.fields.push(m[2])}
   else o[{Import:'imports',Open:'opens','Use scope':'scopes'}[m[1]]].push(m[2]);
  }else if(line==='Argument.'&&section==='prelude')section='body';
  else o[section].push(sentence(line));
 }
 if(section!=='body')throw Error('Missing argument');
 return o;
}
module.exports={parse,write,surface,sentence,phrase};
if(require.main===module){
 const fs=require('node:fs');
 const [file,dest]=process.argv.slice(2);
 if(!file)throw Error('Usage: node evaluation/language.cjs file.cnl [destination.lean]');
 const out=M.compile(parse(fs.readFileSync(file,'utf8')));
 if(dest)fs.writeFileSync(dest,out.code);else process.stdout.write(out.code);
}
