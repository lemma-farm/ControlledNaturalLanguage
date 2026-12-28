'use strict';
// A display projection of the curated records, independent of proof elaboration.
const Alignment = (() => {
  const modes = {
    text:{title:'Natural language',field:'text'},
    cnl:{title:'Controlled English',field:'cnl'},
    expanded:{title:'Expanded natural language',field:'text',expanded:true},
    expandedCnl:{title:'Expanded controlled English',field:'cnl',expanded:true}
  };
  function prepare(raw){
    const name=raw.theoremName;
    const heading=name?[{id:'N',op:'Theorem name',text:name,cnl:name}]:[];
    const decorate=(items,section)=>items.map((s,order)=>({...s,sourceHeading:s.section&&s.section!==items[order-1]?.section?s.section:null,section,
      breakBefore:!!s.paragraph||(!s.sentence&&order%4===0&&raw.kind!=='source')}));
    const claim=[...decorate(raw.preludeSteps||[],'prelude'),...decorate(heading,'name'),
      ...decorate(raw.statementSteps,'statement'),...decorate(raw.commentary?[raw.commentary]:[],'commentary')];
    const evidence=decorate(raw.steps,'body'),end=decorate(raw.postludeSteps||[],'postlude');
    const base=raw.statementPosition==='afterProof'?[...evidence,...claim,...end]:[...claim,...evidence,...end];
    const byParent=new Map();
    for(const s of raw.insertions||[]){
      if(!byParent.has(s.after))byParent.set(s.after,[]);
      byParent.get(s.after).push(s);
    }
    const steps=base.flatMap(s=>[s,...(byParent.get(s.id)||[]).map(t=>({...t,section:s.section}))])
      .map((s,index)=>({...s,index}));
    if(steps.length!==base.length+(raw.insertions||[]).length)throw Error('Missing insertion anchor');
    const byId=new Map(steps.map(s=>[s.id,s]));
    for(const s of steps){
      if(s.after&&!byId.has(s.after))throw Error('Missing anchor '+s.after);
      s.anchor=s.after?byId.get(s.after).index:s.index;
    }
    return {...raw,steps,byId,byParent,first:steps.findIndex(s=>s.section==="body")};
  }
  function project(doc,mode){
    return doc.steps.filter(s=>!s.after||modes[mode].expanded);
  }
  function counterpart(doc,index,mode){
    if(index<0)return -1;
    return modes[mode].expanded?index:doc.steps[index].anchor;
  }
  function textFor(doc,mode,erase=false){
    return project(doc,mode).filter(s=>!erase||!s.after).map(s=>s[modes[mode].field]).join(' ');
  }
  // Some historical addresses contain more than one sentence. Preserve that
  // atom as a whole and align each sentence within it by its ordinal.
  function sentences(text){
    const breaks=[];
    const tokens=/\$\$[\s\S]*?\$\$|\$[^$]+\$|[.!?] (?=[A-Z$])/g;
    for(const match of text.matchAll(tokens)){
      if(!match[0].startsWith('$'))breaks.push(match.index+1);
    }
    const parts=[];
    let start=0;
    for(const end of breaks){parts.push(text.slice(start,end));start=end+1;}
    parts.push(text.slice(start));
    return parts;
  }
  return {modes,prepare,project,counterpart,textFor,sentences};
})();
if(typeof module!=='undefined')module.exports=Alignment;
