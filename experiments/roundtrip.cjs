'use strict';
// The inverse receives only Lean, an address-free linguistic recipe and the
// vocabulary. Original source texts and forward traces are never inputs to it.
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const {parse,compile}=require('./translate.cjs');
const {parseLean,semantic}=require('./reverse.cjs');
const A=require('../alignment.js'),E=require('../parser/english.js'),C=require('../parser/corpus.js');
const vocabulary=require('../vocabulary.json');
const read=f=>fs.readFileSync(path.join(__dirname,f),'utf8');
const digest=text=>require('node:crypto').createHash('sha256').update(text).digest('hex');
const rangesFor=(text,trace,program)=>{
 const lines=text.split('\n'),starts=[0];for(const l of lines)starts.push(starts.at(-1)+l.length+1);
 const pos=n=>({start:n.start,end:n.end,line:n.line});
 const line=i=>({line:i,start:starts[i-1]+lines[i-1].search(/\S/),end:starts[i-1]+lines[i-1].trimEnd().length});
 const guards=program.binders.find(b=>b.args[0].kind==='Or')?.args[0].args;
 let branch=-1;
 return trace.map(r=>{
   const t=r.syntax,n=t.args?.[0],header=program.target.line;
   const body=r.lines.filter(i=>i!==header).map(line);
   if(r.section==='commentary')return r.lines.map(line);
   if(r.section==='statement'){
     if(t.kind==='Fix'){
       const names=[t.name,...(n.kind==='Declaration'?n.args[1].args.map(x=>x.name):[])];
       return [...program.binders.filter(b=>names.includes(b.name)).map(pos),...body];
     }
     if(t.kind==='Assume'&&n.kind==='Continuous')return [pos(program.binders.find(b=>b.args[0].kind==='ContinuousOn'))];
     if(t.kind==='AlternativeStart')return [pos(guards[0])];
     if(t.kind==='Assume'&&n.kind==='Or')return [pos(guards.at(-1))];
     if(t.kind==='ExistentialBinder')return [{...pos(program.target),end:program.target.args[1].args[0].end}];
     if(t.kind==='Exists')return [pos(program.target.args[1].args[1])];
     return r.lines.map(line);
   }
   if(t.kind==='Case'){
     branch++;
     const split=program.commands.find(x=>x.kind==='Cases');
     return [pos(guards[branch]),line(split.line),line(split.args[branch].line)];
   }
   if(t.kind==='Choose'&&t.provisional){
     const split=program.commands.find(x=>x.kind==='Cases');
     const pick=split.args[branch].commands.find(c=>c.kind==='Choose'&&c.names[0]===t.name);
     assert(pick,'Missing contextual witness');
     return [line(pick.line)];
   }
   if(n?.kind==='EachCase')return [pos(program.target.args[1].args[0]),...guards.map(pos)];
   return r.lines.map(line);
 });
};
// Layout is retained as presentation. Identifiers, numeral values, mathematical
// relations and the arithmetic operator come back from parsed Lean source spans.
// Mask prose strings and line comments without changing UTF-16 offsets.
const scan=source=>[...source.replace(/"(?:[^"\\]|\\.)*"|--[^\n]*/g,x=>' '.repeat(x.length)).matchAll(/[A-Za-z][A-Za-z0-9_]*|\d+|:=|=>|[=<>≤≥∈ℝ+*/−-]/gu)].map(m=>({v:m[0],start:m.index,end:m.index+m[0].length}));
function recipe(cnl,ranges,program,source){
 const slots=scan(source), parts=[];
 const inRange=(tok,r)=>tok.start>=r.start&&tok.end<=r.end;
 const local=slots.map((t,i)=>({...t,i})).filter(t=>ranges.some(r=>inRange(t,r)));
 let offset=0;
 const known={'\\mapsto':'=>','\\coloneqq':':=','\\in':'∈','\\mathbb R':'ℝ'};
 for(const t of E.lex(cnl).filter(x=>x.kind==='math')){
   let cursor=0;
   const tokens=t.value.matchAll(/\\mathbb R|\\[A-Za-z]+|[A-Za-z][A-Za-z0-9_]*|\d+|[=<>≤≥+*/-]/gu);
   for(const hit of tokens){
     const raw=hit[0],v=known[raw]||raw,start=t.inner+hit.index;
     if(['\\colon','\\to'].includes(raw))continue;
     // A real type binder projects as set membership in ordinary notation.
     if(raw==='\\in'&&t.value.endsWith('\\mathbb R'))continue;
     let j=local.findIndex((u,k)=>k>=cursor&&u.v===v);
     if(j<0)j=local.findIndex(u=>u.v===v);
     let selected=local[j];
     // A reference to a locally defined function can also occur in a verbal
     // explanation whose conclusion does not repeat the underlying term.
     if(!selected&&/^[A-Za-z]/.test(v)){
       const b=program.binders.find(b=>b.name===v);
       if(b){const i=slots.findIndex(u=>u.v===v&&inRange(u,b));if(i>=0)selected={...slots[i],i};}
     }
     if(!selected)throw Error('Missing Lean term for '+raw+' in '+cnl);
     if(j>=0)cursor=j+1;
     const role=/^\d+$/.test(v)?'number':/^[A-Za-z]/.test(v)?'name':known[raw]?'notation':'operator';
     parts.push(cnl.slice(offset,start),{slot:selected.i,role,...(role==='notation'?{notation:raw}:{})});
     offset=start+raw.length;
   }
 }
 parts.push(cnl.slice(offset));return parts;
}
function invert(source,metadata,defs){
 const actual=parseLean(source),tokens=scan(source);
 const reconstructed=[],rows=[];let commentary=0;
 let context={vocabulary:[...defs,...Object.values(vocabulary)]};
 for(const item of metadata.projections){
  const cnl=item.parts.map(p=>{
    if(typeof p==='string')return p;
    const t=tokens[p.slot];assert(t,'Missing semantic token');
    if(p.role==='number')assert(/^\d+$/.test(t.v),'Expected a numeral');
    if(p.role==='name')assert(/^[A-Za-z]/.test(t.v),'Expected a name');
    if(p.role==='notation'){
     const notation={'=>':'\\mapsto',':=':'\\coloneqq','∈':'\\in','ℝ':'\\mathbb R'}[t.v];
     assert(notation&&notation===p.notation,'Notation mismatch');return notation;
    }
    return t.v;
  }).join('');
  reconstructed.push(cnl);
  if(item.section==='name')continue;
  const r=C.parseOne(cnl,context);
  assert(r.ast,'Reverse projection rejected at '+reconstructed.length+' · '+r.diagnostic?.message);
  context=r.next;rows.push({cnl,section:item.section,tree:r.ast,
   ...(item.section==='commentary'?{prose:actual.prose[commentary++].value}:{})});
 }
 assert.equal(commentary,actual.prose.length,'Unexpected prose annotation count');
 const compiled=compile(rows,{contextual:true});
 assert.deepEqual(semantic(parseLean(compiled.lean)),semantic(actual),'Regenerated logic differs from the Lean program');
 return {clauses:reconstructed,changed:digest(source)!==metadata.fingerprint,regenerated:compiled.lean};
}
function generate(raw,defs){
 const doc=A.prepare(raw),list=A.project(doc,'expandedCnl');
 const forward=compile(parse(raw,defs),{contextual:true}),code=forward.lean,program=parseLean(code);
 const ranges=rangesFor(code,forward.trace,program);
 const cursors={text:0,cnl:0,expanded:0,expandedCnl:0},streams={text:'',cnl:'',expanded:'',expandedCnl:''};
 const projections=[];let index=0;
 const rows=list.map(s=>{
   const isName=s.section==='name',t=isName?null:forward.trace[index],bindings=isName?[]:ranges[index++];
   if(t)assert.equal(t.source,s.cnl);
   const actions=isName?['Theorem name retained as presentation metadata.']:t.actions;
   const spans={};
   for(const [mode,{field,expanded}] of Object.entries(A.modes)){
    if(s.after&&!expanded)continue;
    const separator=!cursors[mode]?'':s.breakBefore?'\n\n':' ';
    streams[mode]+=separator;
    const start=streams[mode].length;streams[mode]+=s[field];cursors[mode]=streams[mode].length;
    spans[mode]={start,end:cursors[mode]};
   }
   const parts=recipe(s.cnl,bindings,program,code);
   projections.push({section:s.section,parts});
   return {id:s.id,section:s.section,sentence:s.sentence,after:s.after,text:s.text,cnl:s.cnl,page:133,spans,
    lines:[...new Set(bindings.map(r=>r.line))],ranges:bindings,actions,holes:t?.holes||[],hints:t?.syntax.hints||[],verified:true};
 });
 const metadata={format:1,fingerprint:digest(code),projections};
 const back=invert(code,metadata,defs);
 assert.deepEqual(back.clauses,list.map(s=>s.cnl));
 for(const mode of ['text','cnl','expanded','expandedCnl']){
   const visible=rows.filter(r=>r.spans[mode]);
   assert.deepEqual(visible.map(r=>r.id),A.project(doc,mode).map(s=>s.id));
   for(const r of visible){const {start,end}=r.spans[mode];assert.equal(streams[mode].slice(start,end),r[A.modes[mode].field]);}
 }
 return {metadata,report:{version:C.version,lean:'Bolzano.lean',code,rows,streams,source:raw.tex,basis:'expandedCnl',fingerprint:digest(code)},forward};
}
module.exports={generate,invert};
if(require.main===module){
 const defs=require('../definitions/U03.json');
 if(process.argv[2]==='--reverse'){
   const src=fs.readFileSync(process.argv[3],'utf8');
   const result=invert(src,JSON.parse(read('presentation.json')),defs);
   console.log(JSON.stringify({changed:result.changed,clauses:result.clauses},null,2));
 }else{
   const {metadata,report,forward}=generate(require('../proofs/U03.json'),defs);
   for(const [f,v] of [['Bolzano.lean',report.code],['presentation.json',metadata],['roundtrip.json',report],['Bolzano.lean.json',{trace:forward.trace,model:forward.model}]]){
    const value=typeof v==='string'?v:JSON.stringify(v,null,2)+'\n';
    if(process.argv.includes('--check'))assert.equal(value,read(f),f+' is stale');
    else fs.writeFileSync(path.join(__dirname,f),value);
   }
   console.log('Round trip verified',report.rows.length,'rows,',metadata.projections.flatMap(p=>p.parts.filter(x=>typeof x!=='string')).length,'Lean token references.');
 }
}
