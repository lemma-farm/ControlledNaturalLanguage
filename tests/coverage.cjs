'use strict';
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const Alignment=require('../alignment.js'),Corpus=require('../parser/corpus.js');
const vocabulary=require('../vocabulary.json');
const report={grammar:Corpus.version,documents:[],totals:{}};
const counts=()=>({attempted:0,parsed:0,contextual:0,unsupported:0});
for(const mode of ['cnl','expandedCnl'])report.totals[mode]=counts();
for(const {id,authorText} of require('../catalog.json')){
  const doc=Alignment.prepare(require('../proofs/'+id+'.json'));
  const defs=require('../definitions/'+id+'.json');
  const row={id,authorText};
  assert.equal(doc.kind==="source",authorText);
  for(const mode of ['cnl','expandedCnl']){
    const out=Corpus.analyze(doc,defs,vocabulary,mode);
    const c=row[mode]=counts();
    for(const [address,r] of out){
      c.attempted++;c[r.status]++;
      if(r.ast){
        assert.equal(r.ast.end,doc.byId.get(address).cnl.length);
        for(const h of r.ast.hints||[])assert.equal(doc.byId.get(address).cnl.slice(h.start,h.end),h.wording);
      }else assert(r.diagnostic.code&&r.diagnostic.message);
      if(process.argv.includes('--trace') && (id==='U03'||id===process.argv.at(-1)))
        console.log(id,address,mode,r.status,r.ast?.kind||r.diagnostic);
    }
    assert.equal(c.attempted,Alignment.project(doc,mode).length-Number(!!doc.theoremName));
    for(const k of Object.keys(c))report.totals[mode][k]+=c[k];
  }
  report.documents.push(row);
}
console.log(report.grammar,report.totals);
const file=path.resolve(__dirname,'../parser/coverage.json');
if(process.argv.includes('--write'))fs.writeFileSync(file,JSON.stringify(report,null,2)+'\n');
else if(!process.argv.includes('--trace'))assert.deepEqual(report,JSON.parse(fs.readFileSync(file,'utf8')));
