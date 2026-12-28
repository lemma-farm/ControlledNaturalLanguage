'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const language=require('./language.cjs');
const A=require('../alignment.js'),M=require('./map.cjs'),split=require('./split.json');
const root=path.resolve(__dirname,'..'),file=(...p)=>path.join(root,...p);
const read=p=>JSON.parse(fs.readFileSync(p,'utf8'));
const digest=s=>crypto.createHash('sha256').update(s).digest('hex');
const list=x=>Array.isArray(x)?x:[x];
function assert(value,message){if(!value)throw Error(message)}
function align(doc,edition,expanded,partial=false){
 const all=A.prepare(doc),source=A.project(all,expanded?'expandedCnl':'cnl');
 const prelude=(edition.prelude||[]).map(M.parse),body=[],rows=[],missing=[];
 for(const id of Object.keys(edition.atoms))assert(all.byId.has(id),'Unknown address '+id);
 let previous,originalPrevious;
 const streams={natural:'',controlled:'',formal:''};
 for(const s of source){
  const row={id:s.id,section:s.section,after:s.after,sentence:s.sentence,spans:{},ranges:[],ops:[]};
  rows.push(row);
  const add=(key,text)=>{
   if(streams[key])streams[key]+='\n';
   const start=streams[key].length;streams[key]+=text;
   row.spans[key]={start,end:streams[key].length};
  };
  add('natural',s.text);add('controlled',s.cnl);
  if(s.section==='name'){row.meta='title';continue}
  const value=edition.atoms[s.id];
  if(value===undefined){
   missing.push(s.id);continue;
  }
  const sentences=list(value);
  assert(sentences.length,'Empty controlled reading '+s.id);
  add('formal',sentences.join(' '));
  for(const sentence of sentences){
   const ref=/^Continue(?: ([A-Z]*\d+[a-z]?))?\.$/.exec(sentence);
   if(ref){
    assert(sentences.length===1,'A continuation shares one earlier or later source range');
    row.shared=ref[1]||(s.after?previous:originalPrevious);
    assert(row.shared,'No predecessor for '+s.id);
    continue;
   }
   let node;try{node=M.parse(sentence)}catch(e){throw Error(s.id+' '+e.message)}
   if(s.after)assert(!['Assume','Fix','Show','Explain'].includes(node.kind),'Expansion changes statement or supplies prose at '+s.id);
   if(node.kind==='Explain'){
    assert(sentences.length===1&&edition.explanations?.[s.id]?.trim(),'Unreviewed explanation at '+s.id);
    node.review=edition.explanations[s.id];node.prose=s.text;
   }
   row.ops.push(prelude.length+body.length);body.push(node);
  }
  previous=s.id;if(!s.after)originalPrevious=s.id;
 }
 assert(partial||!missing.length,'Missing '+missing.length+' atoms: '+missing.join(', '));
 // A parent fragment can close a subproof. Keep immediately attached
 // elaborations within that scope by postponing only its terminal delimiters.
 if(expanded&&body.some(a=>a.kind==='When')){
  const original=body.slice(),order=[];
  for(const [i,row] of rows.entries()){
   if(row.after)continue;
   const commands=row.ops.map(j=>original[j-prelude.length]);
   let k=commands.length;
   while(k&&['End','Conclude'].includes(commands[k-1].kind))k--;
   order.push(...commands.slice(0,k));
   for(let j=i+1;j<rows.length&&rows[j].after===row.id;j++)
    order.push(...rows[j].ops.map(n=>original[n-prelude.length]));
   order.push(...commands.slice(k));
  }
  assert(order.length===original.length,'Insertion ordering mismatch');
  body.splice(0,body.length,...order);
  for(const row of rows)row.ops=row.ops.map(n=>prelude.length+body.indexOf(original[n-prelude.length]));
 }
 const input={prelude,body,...Object.fromEntries(['opens','scopes','imports','records'].filter(k=>edition[k]).map(k=>[k,edition[k]]))};
 const document=language.write(input),reparsed=language.parse(document);
 const result=M.compile(reparsed);
 assert(result.code===M.compile(input).code,'Controlled text changed mathematical content');
 const formal=[...reparsed.prelude,...reparsed.body];
 const start=document.indexOf('\nContext.\n')+10;
 let cursor=start;
 for(const step of formal){
  const k=document.indexOf(step.surface,cursor);
  assert(k>=0,'Missing formal clause');
  step.span={start:k,end:k+step.surface.length};cursor=step.span.end;
 }
 for(const row of rows)row.controlled=row.ops.map(i=>formal[i].span);
 const byId=new Map(rows.map(r=>[r.id,r]));
 const visit=(row,path=[])=>{
  assert(!path.includes(row.id),'Continuation cycle at '+row.id);
  if(row.shared){
   const next=byId.get(row.shared);
   assert(next&&!next.meta,'Missing continuation target '+row.shared+' at '+row.id);
   visit(next,[...path,row.id]);
   row.ops=next.ops;
  }
  row.controlled=row.ops.map(i=>formal[i].span);
  row.ranges=row.ops.flatMap(i=>result.trace[i].ranges);
  if(!partial&&!row.meta)assert(row.ranges.length,'Unlinked atom '+row.id);
 };
 for(const row of rows)visit(row);
 return {...result,document,sha256:digest(result.code),basis:expanded?'expanded':'base',input,streams,rows,missing,notes:edition.notes||[],gaps:edition.gaps||[]};
}
function load(id){
 const local=file('.local','proofs',id+'.json');
 const doc=read(fs.existsSync(local)?local:file('proofs',id+'.json'));
 assert(doc.kind==='source','Expected actual author source');return doc;
}
function build(id,{stage='development',partial=false}={}){
 const group=stage.replace(/-repaired$/,'');
 assert(['development','validation','validation-repaired','test-repaired'].includes(stage)&&split[group].includes(id),'Input outside active fold');
 if(group!=='development'){
  assert(fs.existsSync(file('evaluation','freeze-'+group+'.json')),'Missing prior freeze');
  assert(fs.existsSync(file('evaluation','results',group+'-original.json')),'First measure unmodified CNL');
 }
 if(group==='test')assert(fs.existsSync(file('evaluation','results','test-original.json')),'Test result required before repairs');
 const doc=load(id),edition=read(file('.local','formal',id+'.json'));
 const dir=file('.local','runs',stage,id);fs.mkdirSync(dir,{recursive:true});
 for(const expanded of [false,true]){
  const out=align(doc,edition,expanded,partial),name=out.basis+(partial?'.partial':'');
  fs.writeFileSync(path.join(dir,name+'.cnl'),out.document);
  fs.writeFileSync(path.join(dir,name+'.lean'),out.code);
  fs.writeFileSync(path.join(dir,name+'.json'),JSON.stringify(out,null,2)+'\n');
  console.log(id,name,out.rows.length,'rows,',out.trace.length,'commands,',out.missing.length,'missing,',out.gaps.length,'reported gaps');
 }
}
module.exports={align,load,build,digest,file};
if(require.main===module){
 const args=process.argv.slice(2);
 const stage=args.find(s=>s.startsWith('--stage='))?.split('=')[1]||'development';
 for(const id of args.filter(s=>!s.startsWith('--')))build(id,{stage,partial:args.includes('--partial')});
}
