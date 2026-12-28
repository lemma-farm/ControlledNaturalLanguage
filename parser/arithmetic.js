/* Arithmetic proof clauses, independent of document IDs or operation annotations.
   Grammar actions describe the author's inference. They do not prove an equation,
   normalize a contradiction, add missing hypotheses or run a theorem prover. */
const ProofArithmetic = (() => {
  'use strict';
  const low=t=>t.kind==='math'?'§':t.value.toLowerCase();
  const shape=ts=>ts.map(low).join(' ');
  const span=ts=>({start:ts[0].start,end:ts.at(-1).end});
  const scopeIDs=c=>c.scope.map(s=>s.index);
  const sees=(x,c)=>x.scope.every((id,i)=>c.scope[i]?.index===id);
  const isInt=t=>['Nat','Int','Unknown'].includes(t);
  const isReal=t=>isInt(t)||['Rat','Real'].includes(t);
  const predicates={even:'Even',odd:'Odd',rational:'Rational',irrational:'Irrational',nonzero:'Nonzero'};
  const parity=p=>p==='even'||p==='odd';
  const ungroup=n=>n.kind==='Group'?ungroup(n.args[0]):n;
  // An entity key ignores punctuation and source positions, never the operator,
  // bound name, numeral, or operand order. It is not algebraic simplification.
  function key(n){
    function tree(a){
      a=ungroup(a);
      return [a.kind,a.op,a.name,a.value,a.predicate,(a.args||[]).map(tree)];
    }
    return JSON.stringify(tree(n));
  }
  function parse(tokens,api) {
    if(!tokens.length)return null;
    const {math,env,node,fail,hint,context:c}=api;
    // Do not leak tentative holes into the next grammar on a non-match.
    const pending=[];
    function hole(...request){
      const h={kind:'PendingHole'};
      pending.push([h,request]);
      return h;
    }
    const all=shape(tokens);
    const local=(ts,k,args=[],extra={})=>node(k,args,{...span(ts),...extra});
    const memory=(c.arithmetic||[]).filter(x=>sees(x,c));
    const find=(kind,test=()=>true)=>memory.findLast(x=>x.kind===kind&&test(x));
    const record=(kind,fields={})=>{
      const r={kind,atom:c.index,scope:scopeIDs(c),...fields};
      memory.push(r);
      c.arithmetic=memory;
      return r;
    };
    const number=(t,integer=false)=>{
      const a=math(t);
      if(!(integer?isInt:isReal)(a.type))
        fail('TypeMismatch',integer?'Expected an integer expression.':'Expected a real numeric expression.',t.inner);
      return a;
    };
    function equation(t){
      const eq=math(t,'Prop');
      if(eq.kind!=='Relation'||eq.op!=='='||!eq.args.every(a=>isReal(a.type)))
        fail('ArithmeticEquation','Expected an equality of numbers.',t.inner);
      return eq;
    }
    function remember(eq,method){
      if(eq.label&&find('Equation',r=>r.label===eq.label))
        fail('DuplicateLabel','Equation '+eq.label+' is already visible.',eq.start);
      record('Equation',{label:eq.label??null,method,expression:eq});
      const fraction=eq.args.map(ungroup).find(n=>n.kind==='Binary'&&n.op==='/');
      if(fraction&&method==='Witness')record('Fraction',{expression:fraction});
    }
    function ref(ts,kind,role,type,test){
      const known=find(kind,test);
      return known?local(ts,'LocalRef',[],{role,type,atom:known.atom,label:known.label??null}):hole(role,type,ts);
    }
    function equationRef(ts){
      const id=ts.find(t=>/^\d+(?:\.\d+)*$/.test(t.value));
      if(!id)return ref(ts,'Equation','squaredEquation','Prop',r=>r.method==='Square');
      return Object.assign(ref(ts,'Equation','equation','Prop',r=>r.label===id.value),{label:id.value});
    }
    const fraction=ts=>ref(ts,'Fraction','fraction','Fraction');
    // Predicate grammar is shared by claims, conditions, assumptions and recalls.
    // Negating joint parity is distinct from negating both individual claims.
    function pred(ts,depth=0) {
      if(depth>64)fail('Depth','Too many nested arithmetic clauses.',ts[0]?.start??0);
      const s=shape(ts);
      let m=s.match(/^(?:the number )?§ (?:is (?:also )?|must be )(even|odd|rational|irrational|nonzero)$/);
      if(m)return local(ts,predicates[m[1]],[number(ts.find(t=>t.kind==='math'),parity(m[1]))]);
      m=s.match(/^§ and § are (not )?both (even|odd)$/);
      if(m) {
        const joint=local(ts,'And',[ts[0],ts[2]].map(t=>local([t],predicates[m[2]],[number(t,true)])));
        return m[1]?local(ts,'Not',[joint]):joint;
      }
      if(/^it is not true that /.test(s)){
        const inner=pred(ts.slice(5),depth+1);
        return inner&&local(ts,'Not',[inner]);
      }
      if(/^both terms cannot be (even|odd)$/.test(s))
        return local(ts,'Not',[local(ts,'Both',[fraction(ts.slice(0,2))],{predicate:predicates[low(ts.at(-1))]})]);
      const and=ts.findIndex(t=>low(t)==='and');
      if(and>0&&and<ts.length-1){
        const left=pred(ts.slice(0,and),depth+1),right=left&&pred(ts.slice(and+1),depth+1);
        if(right)return local(ts,'And',[left,right]);
      }
      return null;
    }
    function assertion(p){
      record('Claim',{key:key(p)});
      return node('Assert',[p]);
    }
    // Witnesses are local to the current proof branch. A binder is never inferred
    // from a free variable in a calculation or from the text of a citation.
    function witnesses(ts,introduce=true){
      const s=shape(ts);
      if(!/^there (?:exist integers § and §|exists an integer §) such that §$/.test(s))return null;
      const vs=ts.filter(t=>t.kind==='math').slice(0,-1).map(t=>number(t,true));
      const names=new Set();
      for(const v of vs){
        if(v.kind!=='Variable')fail('ExpectedName','An integer witness needs a variable.',v.start);
        if(Object.hasOwn(env,v.name)||names.has(v.name))fail('Rebound','Duplicate or hidden witness '+v.name+'.',v.start);
        names.add(v.name);
      }
      for(const v of vs)env[v.name]='Int';
      const eq=math(ts.at(-1),'Prop');
      // Other kinds of properties belong to the general binder grammar.
      if(eq.kind!=='Relation'||!['=','≠','<','>','≤','≥','∣','∤'].includes(eq.op)||
          !eq.args.every(a=>isReal(a.type))){
        for(const name of names)delete env[name];
        return null;
      }
      // An existential assertion alone does not choose a value for subsequent
      // reasoning. A proof-local introduction requires an explicit inference.
      if(!introduce)for(const name of names)delete env[name];
      else if(eq.op==='=')remember(eq,'Witness');
      const binders=vs.map(v=>({...v,type:'Int',bindingType:'Int'}));
      return local(ts,'Exists',[...binders,eq],{names:[...names],bindingType:'Int',introduced:introduce});
    }
    function citation(ts,placement){
      // A reference is advice, never an assumption contributed by the book.
      hint(ts,placement);
    }
    function transformation(method,inputs,roles,t){
      const eq=equation(t);
      remember(eq,method);
      return node('Transform',[...inputs,eq],{method,roles:[...roles,'result']});
    }
    function recognize(){
      let m;
      if((m=all.match(/^(?:assume|suppose) for (?:the sake of )?contradiction that /))){
        const p=pred(tokens.slice(m[0].trim().split(' ').length));
        if(!p)return null;
        c.scope.push({kind:'ContradictionAssumption',index:c.index,guard:p,outerNames:Object.keys(env)});
        return node('AssumeContradiction',[p]);
      }
      if(all.startsWith('by contradiction , reject the assumption that ')){
        const p=pred(tokens.slice(7));
        if(!p)return null;
        const frame=c.scope.at(-1);
        const guard=frame?.kind==='ContradictionAssumption'?frame.guard:null;
        // Preserve the text of the rejected hypothesis. A reference to a related
        // rationality assertion does not rewrite the initial negation in the AST.
        const linked=guard&&(key(guard)===key(p)||
          guard.kind==='Not'&&guard.args[0].kind==='Irrational'&&p.kind==='Rational'&&
          key(guard.args[0].args[0])===key(p.args[0]));
        const origin=linked?local(tokens.slice(4,6),'LocalRef',[],{atom:frame.index,role:'assumption'}):
          hole('assumption','Prop',tokens.slice(4,6));
        const conflict=ref(tokens.slice(0,2),'Contradiction','contradiction','Prop',r=>linked&&r.scope.at(-1)===frame.index);
        if(linked&&conflict.kind==='LocalRef'){
          c.scope.pop();
          for(const name of Object.keys(env))if(!frame.outerNames.includes(name))delete env[name];
          c.arithmetic=memory.filter(x=>sees(x,c));
        }
        return node('RejectAssumption',[p,origin,conflict],{discharged:linked&&conflict.kind==='LocalRef'||false});
      }
      if((m=all.match(/^(?:(?:thus|hence) )?we have (?:the |a )?contradiction (?:that )?/))){
        const p=pred(tokens.slice(m[0].trim().split(' ').length));
        if(!p||p.kind!=='And')return null;
        // Keep the claim even when the asserted inconsistency still needs proof.
        record('Contradiction');
        return node('Contradiction',[p],{status:'asserted'});
      }
      if(all.startsWith('we previously deduced that ')){
        const p=pred(tokens.slice(4));
        if(!p)return null;
        return node('Recall',[p,ref(tokens.slice(0,3),'Claim','earlierClaim','Prop',r=>r.key===key(p))]);
      }
      if((m=all.match(/^by (?:the earlier result \( )?(?:exercise|lemma|theorem|proposition) \d+(?:\.\d+)*(?: on page \d+)?(?: \))? , if /))){
        const comma=tokens.findIndex(t=>t.value===','),then=tokens.findIndex(t=>low(t)==='then');
        if(then<=comma+2)return null;
        const pre=pred(tokens.slice(comma+2,then)),post=pred(tokens.slice(then+1));
        if(!pre||!post||all.includes(' ( ')!==all.includes(' ) '))return null;
        citation(tokens.slice(0,comma),'prefix');
        return node('Implies',[pre,post]);
      }
      if(/^apply (?:exercise|lemma|theorem|proposition) \d+(?:\.\d+)*(?: on page \d+)? to §(?: as before to §)?$/.test(all)){
        const to=tokens.findIndex(t=>low(t)==='to');
        const args=tokens.filter(t=>t.kind==='math').map(t=>math(t));
        if(!args.every(a=>isReal(a.type)))return null;
        citation(tokens.slice(1,to),'infix');
        return node('Apply',args,{roles:args.length===2?['subject','earlierSubject']:['subject']});
      }
      if(/^since (?:this|the) fraction is defined , its denominator § is nonzero$/.test(all)){
        const f=fraction(tokens.slice(1,3)),d=number(tokens[8]);
        return node('From',[local(tokens.slice(1,5),'Defined',[f]),local(tokens.slice(6),'Nonzero',[d],{role:low(tokens[7])})]);
      }
      if(all.startsWith('since ')){
        const comma=tokens.findIndex(t=>t.value===',');
        if(comma<2)return null;
        const pre=pred(tokens.slice(1,comma));
        if(!pre)return null;
        let rest=tokens.slice(comma+1);
        if(shape(rest).startsWith('we conclude that '))rest=rest.slice(3);
        const post=pred(rest)||witnesses(rest);
        if(!post)return null;
        if(post.kind!=='Exists')record('Claim',{key:key(post)});
        return node('From',[pre,post]);
      }
      if(/^(?:take|choose|write) (?:this|the) fraction in (?:fully )?reduced form$/.test(all))
        return node('ChooseReducedForm',[fraction(tokens.slice(1,3))]);
      if(/^to reduce (?:the|this) fraction fully , divide both terms by their (?:positive )?greatest common divisor$/.test(all))
        return node('ReduceFraction',[fraction(tokens.slice(2,4))],{method:'DivideByGCD',positive:all.includes(' positive ')});
      const reduction=String.raw`(?:one|we) (?:could|can) (?:reduce|simplify) (?:this|the) fraction(?: further)?`;
      const commonFactor=String.raw`by factoring out §(?: [’'] s)? from (?:the )?numerator and (?:the )?denominator and (?:canceling|cancelling)`;
      if(new RegExp(String.raw`^\( if both (?:were|are) (?:even|odd) , ${reduction} ${commonFactor} \. \)$`).test(all)){
        const noun=tokens.findIndex(t=>low(t)==='fraction');
        const f=fraction(tokens.slice(noun-1,noun+1)),factor=number(tokens.find(t=>t.kind==='math'),true);
        return node('Implies',[local(tokens.slice(2,5),'Both',[f],{predicate:predicates[low(tokens[4])]}),
          local(tokens.slice(6,-2),'CanReduce',[f,factor],{method:'CancelCommonFactor'})],{parenthetical:true});
      }
      const label='(?:\\d+(?:\\.\\d+)*|\\( \\d+(?:\\.\\d+)* \\))';
      if(new RegExp('^(square|cube) both sides of equation '+label+' to (?:get|obtain) §$').test(all))
        return transformation(low(tokens[0])==='square'?'Square':'Cube',[equationRef(tokens.slice(4,-3))],['equation'],tokens.at(-1));
      if(new RegExp('^substituting (?:this|the) value of § into equation '+label+' (?:gives|yields) §$').test(all)){
        const v=number(tokens[4]);
        if(v.kind!=='Variable')fail('ExpectedName','A substituted variable must be named.',v.start);
        return transformation('Substitute',[v,equationRef(tokens.slice(6,-2)),hole('substitutedValue',v.type,tokens.slice(1,3))],
          ['variable','equation','value'],tokens.at(-1));
      }
      if(/^(?:multiply|divide) the squared equation by § to (?:get|obtain) §$/.test(all))
        return transformation(low(tokens[0])==='multiply'?'Multiply':'Divide',
          [equationRef(tokens.slice(1,4)),number(tokens[5])],['equation','factor'],tokens.at(-1));
      if(/^cancel § from § to (?:get|obtain) §$/.test(all))
        return transformation('Cancel',[number(tokens[1]),equation(tokens[3])],['factor','equation'],tokens.at(-1));
      if(/^use the integer § as (?:a|the) witness that § is (?:odd|even)$/.test(all))
        return node('ParityWitness',[number(tokens[3],true),pred(tokens.slice(8))],{roles:['witness','claim']});
      if(/^for (?:an odd|an even) integer § , the square is § and (?:therefore|hence) (?:odd|even)$/.test(all)){
        const x=number(tokens[4],true),y=number(tokens[9],true);
        // A polynomial can display an implicit parameter without explicitly
        // quantifying it. Keep the missing integer binder local and visible.
        const free=new Map();
        function readNames(a){
          if(a.kind==='Variable'&&!Object.hasOwn(env,a.name))free.set(a.name,a);
          for(const child of a.args||[])readNames(child);
        }
        readNames(x);readNames(y);
        const omitted=[...free].map(([name,v])=>{
          const slot=hole('integerParameter','Int',[],v.start);
          slot.name=name;
          return slot;
        });
        return node('ParityOfSquare',[local(tokens.slice(1,5),predicates[low(tokens[2])],[x]),y,
          local(tokens.slice(10),predicates[low(tokens.at(-1))],[y]),...omitted],{roles:['premise','square','result',...omitted.map(()=>'implicitParameter')]});
      }
      // Consume a finite list of discourse prefixes, preserving the proposition.
      const lead=all.match(/^(?:so|then|thus|hence|therefore|and hence|and therefore|it follows that|in particular ,) /);
      const ts=lead?tokens.slice(lead[0].trim().split(' ').length):tokens;
      if(!ts.length)return null;
      if(shape(ts).startsWith('there exist'))return witnesses(ts,!!lead);
      if(ts.length===1&&ts[0].kind==='math'&&/^\s*\\tag\{\d+(?:\.\d+)*\}/.test(ts[0].value)){
        // Only numeric equalities are this grammar's labelled arithmetic facts.
        const a=math(ts[0]);
        if(a.kind!=='Relation'||a.op!=='='||!a.args.every(n=>isReal(n.type)))return null;
        remember(a,'Assert');
        return node('Assert',[a]);
      }
      const p=pred(ts);
      return p?assertion(p):null;
    }
    const result=recognize();
    if(result)for(const [target,request] of pending)Object.assign(target,api.hole(...request));
    return result;
  }
  return Object.freeze({parse});
})();
if(typeof module!=='undefined'&&module.exports)module.exports=ProofArithmetic;
