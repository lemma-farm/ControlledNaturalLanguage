'use strict';
// The driver handles addresses and display order. Only the clause string and
// the previous linguistic environment cross the parser boundary.
const ProofCorpus=(()=>{
  const language=typeof module==='undefined'?ProofEnglish:require('./english.js');
  const calc=typeof module==='undefined'?ProofCalc:require('./calc.js');
  const advisory=typeof module==='undefined'?ProofHints:require('./hints.js');
  const alignment=typeof module==='undefined'?Alignment:require('../alignment.js');
  function parseOne(text,context){
    try{
      const {ast,context:next}=calc.extend(text,context,language);
      if(!ast.kind||ast.start!==0||ast.end!==text.length)
        throw Object.assign(new Error('The parser did not consume the full clause.'),{code:'Partial',offset:ast.end||0});
      advisory.enrich(ast,context,next);
      return {ast,next,status:ast.holes?.length?'contextual':'parsed'};
    }catch(error){
      if(!error.code)throw error;
      // A rejected clause breaks display adjacency without altering any
      // established binding, active target, or earlier local fact.
      const next={...context};
      delete next.calculation;delete next.previousExpression;
      return {status:'unsupported',next,diagnostic:{
        code:error.code,offset:error.offset??0,message:error.message,candidates:error.candidates
      }};
    }
  }
  function analyze(doc,definitions,types,mode){
    let context={vocabulary:[...definitions,...Object.values(types)]},skipped=0;
    const records=new Map();
    for(const s of alignment.project(doc,mode)){
      if(s.id==='N')continue; // Optional title metadata has no logical operation.
      const result=parseOne(s.cnl,context);
      records.set(s.id,{...result,before:context,skipped});
      if(!result.ast)skipped++;
      context=result.next;
    }
    return records;
  }
  return {version:language.version,parseOne,analyze};
})();
if(typeof module!=='undefined')module.exports=ProofCorpus;
