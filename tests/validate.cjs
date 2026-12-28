const assert = require('node:assert/strict');
const fs = require('node:fs');
const katex = require('../vendor/katex.min.js');
const catalog = require('../catalog.json');
const read = path => JSON.parse(fs.readFileSync(path,'utf8'));
let statementClauses=0,atoms=0, formulas=0, definitions=0;
function check(s,id){
  if(!s)return;
  const rest=s.replace(/\$\$([\s\S]*?)\$\$|\$([^$]+)\$/g,(_,display,inline)=>{
    try{katex.renderToString(display??inline,{displayMode:display!=null,strict:'error',throwOnError:true});}
    catch(e){throw Error(id+' '+e.message)}
    formulas++;return '';
  });
  assert(!rest.includes('$'),id+' unmatched math delimiter');
}
const expected=['U','G','R'].flatMap(prefix=>Array.from({length:prefix==='U'?18:16},(_,i)=>prefix+String(i+1).padStart(2,'0')));
assert.deepEqual(catalog.map(x=>x.id),expected);
for(const x of catalog){
  const id=x.id,p=read('proofs/'+id+'.json'),d=read('definitions/'+id+'.json');
  assert.match(x.url,/^https:.*#page=\d+$/);
  const pages=x.pages.split('–').map(Number);
  assert.equal(pages.at(-1)-pages[0]+1,x.length);
  assert(p.steps.length&&p.credit&&p.kind&&p.imports&&d.length,id);
  assert.equal(p.steps.length,new Set(p.steps.map(s=>s.id)).size);
  assert.equal(p.statementSteps.map(s=>s.text).join(' '),p.theorem||x.statement,id+' statement fidelity');
  for(const s of p.statementSteps){
    assert(s.id.startsWith('T')&&s.op&&s.text,id);
    if(['U01','U03','U08'].includes(id))assert(s.cnl,id);
    check(s.text,id);check(s.cnl,id);statementClauses++;
  }
  for(const s of p.steps){
    assert(s.id&&s.op&&s.text,id);
    if(['U01','U03','U08'].includes(id))assert(s.cnl&&s.sentence,id);
    if(s.hint)assert(s[s.hint.field].includes(s.hint.wording),id+' hint span');
    check(s.expansion,id);check(s.text,id+'.'+s.id);check(s.cnl,id);atoms++;
  }
  if(p.commentary)check(p.commentary.cnl,id);
  if(id==='U03'){
    assert.equal(p.theoremName,'Bolzano’s intermediate value theorem');
    assert.deepEqual(p.steps.map(t=>t.sentence),['01','01','02','02','02','03','04','04','05','05','05','06']);
    assert(!p.steps.some(t=>/continu(ity|ous)/.test(t.cnl)));
    for(const n of [0,6]){
      assert(p.steps[n].cnl.endsWith(','));
      assert(p.steps[n+1].cnl.startsWith('then define'));
    }
  }
  [p.theorem,p.note,x.statement,...p.imports].forEach(t=>check(t,id));
  for(const term of d){
    assert(term.name&&term.meaning&&(term.phrase||term.forms),id);
    [term.name,term.meaning,term.phrase,...Object.values(term.forms||{})].forEach(t=>check(t,id));definitions++;
  }
}
console.log({documents:catalog.length,statementClauses,atoms,definitions,formulas});
