'use strict';
// This step joins a recorded LeanPrint run to the original syntax. It never uses the source TeX as rendered output.
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const {createHash}=require('node:crypto');
const {root,readChain,lower}=require('./analytic.cjs');
const A=require(path.join(root,'alignment.js')),katex=require(path.join(root,'vendor/katex.min.js'));
const print=require('./leanprint.json'), trace=require('./Picard.lean.json'),checked=require('./checked.json').checks.Picard;
const raw=require(path.join(root,'proofs/U08.json')),defs=require(path.join(root,'definitions/U08.json'));
const group=readChain(raw,defs),doc=A.project(A.prepare(raw),'expandedCnl');
const output=lower(group.calc,require('./context.json'));
assert.equal(createHash('sha256').update(output.lean).digest('hex'),checked.sha256);
assert.deepEqual(output.terms,trace.terms);assert.deepEqual(output.obligations,trace.obligations);
assert.equal(createHash('sha256').update(fs.readFileSync(path.join(__dirname,'Picard.lean.json'))).digest('hex'),print.traceSHA256);
const sources=new Map();
for(const {cnl,tree} of group.clauses){
 const matches=doc.filter(s=>s.cnl===cnl);assert.equal(matches.length,1);
 sources.set(tree.calc.edges.at(-1).operatorSpan.atom,matches[0]);
}
function locate(span){
 const s=sources.get(span.atom);assert(s);
 return {clause:s.id,start:span.start,end:span.end,source:s.cnl.slice(span.start,span.end)};
}
const {tex}=print;
for(const formula of Object.values(tex)){
 assert(!formula.includes('\\LeanCode'));
 katex.renderToString(formula,{displayMode:true,throwOnError:true,strict:'error'});
}
const lines=output.lean.split('\n');
const firstLink=lines.findIndex(line=>line.trim()==='calc')+2;assert(firstLink>1);
const clauses=Array.from(sources.values(),({id,text,cnl})=>({id,text,cnl}));
const links=group.calc.edges.map((edge,i)=>{
 const key='edge'+(i+1),label='calc.step'+(i+1);
 const left='vertex'+i,right='vertex'+(i+1);
 assert.equal(tex[key],tex[left]+' = '+tex[right]);
 const source={left:locate(edge.leftSpan),operator:locate(edge.operatorSpan),right:locate(edge.rightSpan)};
 assert.equal(source.operator.source,'=');
 const target=checked.obligations.find(o=>o.label===label).target;
 const leanLine=firstLink+i;
 assert.equal(lines[leanLine-1].trim(),output.terms[i]+' = '+output.terms[i+1]);
 return {label,status:'open',source,leanLine,leanTarget:target,formula:key,reading:'Show that $$'+tex[key]+'$$.',
  advisory:edge.hints.map(h=>({display:h.display,resolution:h.payload.resolution}))};
});
const conditions=trace.obligations.map(o=>{
 assert(tex[o.label]);return {label:o.label,status:'open',reason:o.reason,reading:'Show that $$'+tex[o.label]+'$$.'};
});
const reading={input:'proofs/U08.json',code:output.lean,clauses,mode:'expandedCnl',spanConvention:'Zero-based UTF-16 offsets, end excluded, relative to each controlled clause.',
 provenance:'Formula strings come from recorded LeanPrint output. The sentence frame encodes a pending obligation.',
 conditions,links,conclusion:{status:'open',label:'conclusion',reading:'Show that $$'+tex.vertex0+' = '+tex['vertex'+links.length]+'$$.'}};
const rendered=JSON.stringify(reading,null,2)+'\n',file=path.join(__dirname,'reading.json');
if(process.argv.includes('--check'))assert.equal(rendered,fs.readFileSync(file,'utf8'));
else fs.writeFileSync(file,rendered);
console.log('Verified',Object.keys(tex).length,'LeanPrint formulas,',links.length,'linked equalities and',conditions.length,'open conditions.');
// The separately extracted outline must agree with the independently printed formulas.
const outline=require('./outline.json');
assert.equal(outline.sourceSHA256,checked.sha256);
assert.equal(outline.status,'outline');assert(outline.axioms.includes('sorryAx'));
assert.equal(outline.automation,'disabled');
assert.deepEqual(outline.obligations.map(g=>g.label),checked.obligations.map(g=>g.label));
assert.equal(outline.actions.find(a=>a.kind==='calc').rows,links.length);
for(const g of outline.obligations){
 const link=links.find(e=>e.label===g.label);
 const expected=g.label==='conclusion'?tex.vertex0+' = '+tex['vertex'+links.length]:tex[link?.formula||g.label];
 assert.equal(g.tex,expected);
 assert.equal(g.leanLine,link?.leanLine||lines.findIndex(t=>g.label==='conclusion'?t.trim()==='conclude':t.includes('have '+g.label+' : '))+1);
}
console.log('Verified the independently extracted HumanProof outline and all',outline.obligations.length,'target formulas and original lines.');
