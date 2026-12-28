/* A calculation introduces a local fact, never a proof of the current goal.
   Source offsets stay on the links. Goals erase offsets and all advice. */
const ProofCalc=(()=>{
  'use strict';
  const order=['Nat','Int','Rat','Real'];
  const relations=new Map([
    ['=', ['equal',0]],['<',['up',1]],['≤',['up',0]],['>',['down',1]],['≥',['down',0]],
    ['⊂',['subset',1]],['⊆',['subset',0]],['⊃',['superset',1]],['⊇',['superset',0]]
  ]);
  const isSet=t=>t.startsWith('Set ');
  const known=t=>t&&t!=='Unknown';
  function compose(a,b){
    if(!relations.has(a)||!relations.has(b))return null;
    if(a==='=')return b;
    if(b==='=')return a;
    const [d,s]=relations.get(a),[d2,s2]=relations.get(b);
    if(d!==d2)return null;
    return s?a:s2?b:a;
  }
  function clean(x){
    if(Array.isArray(x))return x.map(clean);
    if(!x||typeof x!=='object')return x;
    const obj={};
    for(const [k,v] of Object.entries(x)){
      if(['start','end','boundBy','hints','label','punctuation','operatorSpan','operatorSpans','opSpan','opSpans'].includes(k))continue;
      obj[k]=clean(v);
    }
    return obj;
  }
  function relation(left,op,right){
    return {kind:'Relation',type:'Prop',op,args:[clean(left),clean(right)]};
  }
  // Match only marked author notes. A mathematical group such as (by+1)
  // or an arbitrary English parenthesis has no special status here.
  function prepare(text) {
    if(typeof text!=='string')return {text,hints:[]};
    const hints=[],pieces=[];
    let i=0,math='',last=0;
    function save(start,end,display){
      const wording=text.slice(start,end);
      hints.push({kind:'Hint',role:'advisory',placement:'suffix',start,end,wording,display});
      pieces.push(text.slice(last,start),' '.repeat(end-start));
      i=last=end;
    }
    while(i<text.length) {
      if(text[i]==='$'&&text[i-1]!=='\\'){
        const delimiter=text.startsWith('$$',i)?'$$':'$';
        math=math===delimiter?'':delimiter;
        i+=delimiter.length;continue;
      }
      if(math&&text.startsWith('\\text',i)){
        const part=text.slice(i).match(/^\\text\s*\{\(\s*by\s+([^{}$]*)\}/i);
        if(part){
          const label=part[1].trimEnd();
          if(label.endsWith(')')&&label.length>1){
            save(i,i+part[0].length,'(by '+label);
            continue;
          }
          // The author ends a text run, inserts an expression and resumes
          // text to close the parenthesis. Never search past a math boundary.
          const rest=text.slice(i+part[0].length);
          const bridge=rest.match(/^([^$]+?)\\text\s*\{\s*\)\}/);
          if(bridge&&bridge[1].trim()&&!/\\text\b/.test(bridge[1])){
            const formula=bridge[1].trim();
            // An ungrouped relation after the note belongs to the calculation.
            if(!/[=<>≤≥]|\\(?:leq?|geq?)\b/.test(formula)){
              save(i,i+part[0].length+bridge[0].length,'(by '+label+' $'+formula+'$)');
              continue;
            }
          }
        }
      }
      if(!math&&text[i]==='('&&/^\(\s*by\s+/i.test(text.slice(i))){
        let depth=1,j=i+1,delim='';
        for(;j<text.length&&depth;j++){
          if(text[j]==='$'&&text[j-1]!=='\\'){
            const marker=text.startsWith('$$',j)?'$$':'$';
            delim=delim===marker?'':marker;j+=marker.length-1;
          }else if(!delim&&text[j]==='(')depth++;
          else if(!delim&&text[j]===')')depth--;
        }
        if(!depth&&/^\(\s*by\s+\S[\s\S]*\)$/i.test(text.slice(i,j))){
          save(i,j,text.slice(i,j));continue;
        }
      }
      i++;
    }
    pieces.push(text.slice(last));
    return {text:pieces.join(''),hints};
  }
  function subject(ast) {
    let a=ast;
    while(['Assert','Conjoin','Equivalent','Discourse','Conclude'].includes(a?.kind))
      a=a.args?.at(-1);
    return ['Relation','Chain','CalculationContinuation'].includes(a?.kind)?a:null;
  }
  function findOp(text,from,to,atom,op){
    const aliases={'=':'=','≤':'≤|<=|\\\\leq?\\b','≥':'≥|>=|\\\\geq?\\b','<':'<','>':'>',
      '⊆':'⊆|\\\\subseteq\\b','⊇':'⊇|\\\\supseteq\\b','⊂':'⊂|\\\\subset\\b','⊃':'⊃|\\\\supset\\b'};
    const gap=text.slice(from,to);
    const match=aliases[op]&&new RegExp(aliases[op]).exec(gap);
    const start=from+(match?match.index:(gap.search(/\S/)<0?0:gap.search(/\S/)));
    return {atom,start,end:match?start+match[0].length:Math.max(start,from+gap.trimEnd().length)};
  }
  function commonType(a,b){
    if(!known(a))return b;
    if(!known(b)||a===b)return a;
    if(order.includes(a)&&order.includes(b))return order[Math.max(order.indexOf(a),order.indexOf(b))];
    if(isSet(a)&&isSet(b)){
      const x=a.slice(4),y=b.slice(4);
      if(!known(x)||!known(y))return known(x)?a:b;
    }
    return null;
  }
  function infer(ast,previous=null,atom=1,text=''){
    const a=subject(ast);
    if(!a)return null;
    const continued=a.kind==='CalculationContinuation';
    const rhs=continued?a.args[1]:a;
    const split=rhs.kind==='Chain'||rhs.kind==='Relation';
    const terms=split?rhs.args.slice():[rhs];
    const ops=split?(rhs.ops||[rhs.op]).slice():[];
    if(!continued&&ops.length===1&&!relations.has(ops[0]))return null;
    if(continued){
      const prior=previous?.edges?.at(-1)?.right;
      const left=prior||a.args[0]?.expression||a.args[0];
      terms.unshift(left);ops.unshift(a.op);
    }
    const earlier=continued&&previous?previous.edges:[];
    const edges=earlier.slice(),fresh=[];
    for(const [i,op] of ops.entries()){
      const left=terms[i],right=terms[i+1];
      const isBridge=continued&&i===0;
      const from=isBridge?0:left.end;
      const operatorSpan=findOp(text,from,right.start,atom,op);
      const span={atom,start:isBridge?operatorSpan.start:left.start,end:right.end};
      const edge={
        op,left,right,span,operatorSpan,hints:[],
        leftSpan:isBridge?(earlier.at(-1)?.rightSpan||{atom:a.args[0].atom,start:left.start,end:left.end}):
          {atom,start:left.start,end:left.end},
        rightSpan:{atom,start:right.start,end:right.end},
        obligation:{kind:'ProofObligation',status:'open',goal:relation(left,op,right)}
      };
      fresh.push(edge);edges.push(edge);
    }
    for(const h of ast.hints||[]){
      const owner=h.placement==='prefix'?fresh[0]:fresh.filter(e=>e.rightSpan.end<=h.start).at(-1);
      if(owner)owner.hints.push({...h,atom,display:h.display||h.wording});
    }
    const result={kind:'Calculation',type:'Prop',origin:'Calc',id:earlier.length?previous.id:'calc.'+atom,
      edges,conclusion:null,requirements:[],status:'open'};
    const problem=(code,message,e)=>{
      result.diagnostic={code,message,atom:e.span.atom,offset:e.operatorSpan.start};
      return result;
    };
    if(continued&&!earlier.length)return problem('MissingCalculation','No immediately preceding calculation supplies the left endpoint.',edges[0]);
    let op='=',type='Unknown',hasUnknown=false;
    for(const e of edges){
      const composed=compose(op,e.op);
      if(!composed)return problem('IncompatibleRelations','No composition rule for '+op+' followed by '+e.op+'.',e);
      op=composed;
      for(const x of [e.left,e.right]){
        if(!known(x.type))hasUnknown=true;
        type=commonType(type,x.type||'Unknown');
        if(!type)return problem('IncompatibleTypes','The terms do not share a compatible comparison type.',e);
      }
      const family=relations.get(op)[0];
      if(known(type)&&(['up','down'].includes(family)&&!order.includes(type)||
          ['subset','superset'].includes(family)&&!isSet(type)))
        return problem('IncompatibleTypes','The relation '+op+' cannot be composed on '+type+'.',e);
    }
    if(hasUnknown){
      const family=relations.get(op)[0];
      result.requirements.push({kind:'TypeConstraint',class:family==='equal'?'CommonType':
        ['up','down'].includes(family)?'OrderedType':'SetType',type});
    }
    result.kind='Have';
    result.conclusion=relation(edges[0].left,op,edges.at(-1).right);
    result.comparisonType=type;
    return result;
  }
  function extend(text,context,language) {
    const prepared=prepare(text);
    let parsed;
    if(prepared.hints.length){
      try{parsed=language.parse(prepared.text,context);}catch(e){if(!e.code)throw e;}
      if(!parsed||!subject(parsed.ast))parsed=null;
    }
    if(!parsed)parsed=language.parse(text,context);
    else{
      const notes=prepared.hints.map(h=>({...h,atom:parsed.context.index}));
      parsed.ast.hints=[...parsed.ast.hints,...notes].sort((a,b)=>a.start-b.start);
      parsed.context.hints.push(...notes);
    }
    const {ast,context:next}=parsed;
    const scope=(next.scope||[]).map(s=>s.index);
    const visible=x=>(x.scope||[]).every((key,i)=>scope[i]===key);
    const previous=context?.calculation&&visible(context.calculation)?context.calculation:null;
    next.facts=(context?.facts||[]).filter(visible);
    const calc=infer(ast,previous,next.index,text);
    delete next.calculation;
    if(calc){
      calc.scope=scope;
      ast.calc=calc;
      next.calculation=calc;
      // Replace the previous prefix of the same calculation, leaving every
      // earlier independent fact and any ambient target untouched.
      const facts=next.facts.filter(f=>f.id!==calc.id);
      if(calc.conclusion)facts.push({kind:'Have',scope,id:calc.id,origin:'Calc',status:'open',
        conclusion:calc.conclusion,requirements:calc.requirements,obligations:calc.edges.length});
      next.facts=facts;
    }
    return parsed;
  }
  return Object.freeze({prepare,infer,compose,extend});
})();
if(typeof module!=='undefined'&&module.exports)module.exports=ProofCalc;
