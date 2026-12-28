const assert = require('node:assert/strict');
const fs = require('node:fs');
const katex = require('../vendor/katex.min.js');
const catalog = require('../catalog.json');
const read = path => JSON.parse(fs.readFileSync(path,'utf8'));
let atoms=0, formulas=0, definitions=0;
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
  for(const s of p.steps){
    assert(s.id&&s.op&&s.text,id);
    if(['U01','U03','U08'].includes(id))assert(s.cnl&&s.sentence,id);
    check(s.text,id+'.'+s.id);check(s.cnl,id);atoms++;
  }
  [p.theorem,p.note,x.statement,...p.imports].forEach(t=>check(t,id));
  for(const term of d){
    assert(term.name&&term.meaning&&(term.phrase||term.forms),id);
    [term.name,term.meaning,term.phrase,...Object.values(term.forms||{})].forEach(t=>check(t,id));definitions++;
  }
}
console.log({documents:catalog.length,atoms,definitions,formulas});
