'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict'),path=require('node:path');
const A=require('../alignment.js'),C=require('../parser/corpus.js'),katex=require('../vendor/katex.min.js');
const catalog=require('../catalog.json'),sources=require('../sources.json'),types=require('../vocabulary.json');
const read=p=>JSON.parse(fs.readFileSync(p,'utf8'));
const local=process.argv.includes('--local')?read('.local/index.json'):{};
const summaries=[];
for (const x of catalog){
  const id=x.id,info=sources[id],priv=local[id]?.aligned&&!x.authorText;
  assert(info.physicalPages.includes(+x.url.split('=')[1]));assert(/^[a-f0-9]{64}$/.test(info.sha256));
  if(local[id])for(const pg of local[id].pages)assert(fs.statSync('.local/pages/'+pg.image).size>2048);
  if(!x.authorText&&!priv)continue;
  const dir=priv?'.local/':'',raw=read(dir+'proofs/'+id+'.json');
  const doc=A.prepare(raw),base=doc.steps.filter(s=>!s.after);
  assert.equal(doc.kind,'source');assert.equal(doc.byId.size,doc.steps.length,id+' IDs');
  assert.equal(A.textFor(doc,'text'),A.textFor(doc,'expanded',true));
  assert.equal(A.textFor(doc,'cnl'),A.textFor(doc,'expandedCnl',true));
  const terms=t=>[...t.matchAll(/\$\$([\s\S]*?)\$\$|\$([^$]+)\$/g)].map(m=>m[1]??m[2]);
  const problems=[];
  for(const s of doc.steps){
    const addr=id+'.'+s.id;
    assert(s.text?.trim()&&s.cnl?.trim()&&s.op,addr);
    assert.deepEqual(A.counterpart(doc,s.index,'cnl'),doc.byId.get(s.after||s.id).index,addr);
    assert.equal(A.counterpart(doc,s.index,'expandedCnl'),s.index,addr);
    if(s.figure)assert(fs.existsSync(dir+s.figure),addr+' '+s.figure);
    if(s.id!=='N'&&!s.after&&!['U03','U08'].includes(id)&&!info.physicalPages.includes(s.pdfPage||s.page))problems.push(addr+' page '+(s.pdfPage||s.page));
    if(s.after)assert(doc.byParent.get(s.after).some(t=>t.id===s.id),addr);
    for(const text of [s.text,s.cnl]){
      for(const formula of terms(text))katex.renderToString(formula,{throwOnError:true,strict:'error',displayMode:true});
      assert(!text.replace(/\$\$[\s\S]*?\$\$|\$[^$]+\$/g,'').includes('$'),addr+' unmatched delimiter');
    }
    const normalized=t=>terms(t).map(f=>f.replace(/\s+/g,'')).join('|');
    if(normalized(s.text)!==normalized(s.cnl))problems.push(addr+' formula difference');
  }
  const stat={id,private:priv||false,base:base.length,added:doc.insertions.length};
  for(const mode of ['cnl','expandedCnl']){
    const out=C.analyze(doc,read('definitions/'+id+'.json'),types,mode);
    stat[mode]={clauses:out.size,parsed:0,contextual:0,unsupported:0};
    for(const r of out.values())stat[mode][r.status]++;
  }
  summaries.push(stat);
  if(problems.length)console.log(id,problems.length,problems.slice(0,6));
}
if(process.argv.includes('--local'))fs.writeFileSync('.local/coverage.json',JSON.stringify(summaries,null,2)+'\n');
console.log(summaries.map(r=>r.id).join(' '),summaries.length,'authored records tested');
