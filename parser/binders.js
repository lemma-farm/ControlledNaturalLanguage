/* Compositional binders. No proof IDs, case histories or source strings.
   A scope is private until a complete top-level instruction succeeds. */
const ProofBinders = (() => {
  'use strict';
  const M = typeof module !== 'undefined' ? require('./math.js') : ProofMath;
  const word = t => t?.kind === 'math' ? '@' : t?.value.toLowerCase();
  const spell = ts => ts.map(word).join(' ');
  const isMath = t => t?.kind === 'math';
  const starts = (ts,p) => p.split(' ').every((w,i) => word(ts[i]) === w);
  const skip = (ts,options) => {
    const p = options.find(s => starts(ts,s));
    return p ? ts.slice(p.split(' ').length) : ts;
  };
  const clean = ts => skip(ts,['an arbitrary','a fixed','an','a','the','any','some','arbitrary','fixed']);
  const named = v => ['Variable','Index'].includes(v?.kind);
  const known = t => !!t && t !== 'Unknown';
  const scalar = ['Nat','Int','Rat','Real','Complex'];
  const set = t => t?.startsWith('Set ');
  const input = t => set(t) ? t.slice(4) : 'Unknown';
  const fits = (a,b) => !known(a) || !known(b) || a === b ||
    (scalar.includes(a) && scalar.indexOf(a) <= scalar.indexOf(b)) ||
    (set(a) && set(b) && fits(input(a),input(b))) ||
    (a.includes(' × ') && b.includes(' × ') && !set(a) && !set(b) &&
      a.split(' × ').length===b.split(' × ').length &&
      a.split(' × ').every((type,i)=>fits(type,b.split(' × ')[i])));
  // Only licensed noun heads and modifiers contribute a type or restriction.
  const nouns = new Map(Object.entries({
    integer:'Int', 'natural number':'Nat', real:'Real', 'real number':'Real',
    'rational number':'Rat', prime:'Nat', index:'Nat', 'accuracy index':'Nat',
    cutoff:'Nat', coordinate:'Unknown', 'integer target':'Int', 'common divisor':'Int',
    set:'Set Unknown', subset:'Set Unknown', interval:'Set Real', cut:'Set Unknown',
    map:'Unknown → Unknown', function:'Unknown → Unknown', homomorphism:'Unknown → Unknown',
    'restriction homomorphism':'Unknown → Unknown', operator:'Unknown → Unknown',
    'real-valued function':'Unknown → Real','vector space':'Unknown',
    'intermediate field':'Unknown','closed bounded interval':'Set Real',
    'hilbert space':'Unknown','metric space':'Unknown','normal extension':'Unknown',
    'random variable':'Unknown','brownian motion':'Unknown','probability space':'Unknown',
    'measure space':'Unknown','prefix tree':'Unknown', 'full tree':'Unknown',
    'martingale difference array':'Unknown','error tolerance':'Real',
    'structure map':'Unknown → Unknown','conjugate reflection':'Unknown → Unknown',
    'poisson kernel':'Unknown → Unknown','variance clock':'Unknown','tail sum':'Unknown',
    'window width':'Unknown','external square':'Unknown','floor difference':'Unknown',
    'evaluation matrix':'Unknown','vanishing space':'Unknown','initial matrix':'Unknown',
    'approximation rounded toward zero':'Unknown','reduced cohomology theory':'Unknown'
  }));
  for (const n of ('point target element vector form symbol weight vertex edge arc graph subgraph '+
    'matrix eigenvector parameter tolerance radius constant threshold group subgroup field '+
    'sequence solution pair triple tree measure kernel array event term bound representative '+
    'basis neighborhood path family class cover partition place number exponent increment '+
    'coefficient variable flow chain simplex polynomial space root clause factor '+
    'remainder sum support cost difference retraction part approximation magnitude mass width '+
    'extension mean probability width length size value capacity transformation restriction').split(' '))
    nouns.set(n,'Unknown');
  const plurals = new Map([['indices','index'],['vertices','vertex'],['matrices','matrix'],
    ['bases','basis'],['families','family'],['classes','class'],['simplices','simplex']]);
  const modifiers = new Set(('conditional discarded recentered candidate truncated normalized maximal local positive negative nonnegative nonzero distinct finite infinite nonempty '+
    'compact open closed bounded measurable continuous differentiable injective surjective bijective '+
    'linear independent normal standard ordered optimal feasible hermitian connected induced '+
    'retained auxiliary initial uniform common original lower upper centered smoothed').split(' '));
  const functionProperties = new Set(['continuous','differentiable','injective','surjective','bijective','linear']);
  const scalarProperties = new Set(['positive','negative','nonnegative','nonzero']);
  function noun(ts) {
    const ws=clean(ts).map(word);
    if(!ws.length)return {sort:'variable',type:'Unknown',properties:[]};
    const last=ws.at(-1);
    ws[ws.length-1]=plurals.get(last) || (nouns.has(ws.join(' ')) ? last : last.replace(/s$/,''));
    const properties=[];
    while(ws.length) {
      const sort=ws.join(' ');
      if(nouns.has(sort)) {
        const type=nouns.get(sort);
        if(properties.some(p=>functionProperties.has(p)) && !type.includes(' → '))return null;
        if(properties.some(p=>scalarProperties.has(p)) && (set(type)||type.includes(' → ')))return null;
        return {sort,type,properties};
      }
      if(!modifiers.has(ws[0])||properties.includes(ws[0]))return null;
      properties.push(ws.shift());
    }
    return null;
  }
  function parse(tokens,api) {
    if(!tokens.length)return null;
    const {node,fail}=api;
    const scope={...api.env};
    const span=ts=>({start:ts[0].start,end:ts.at(-1).end});
    function N(ts,kind,args,roles,extra={}) {
      if(!ts.length||!args.every(Boolean))return null;
      return node(kind,args,{...span(ts),roles,...extra});
    }
    const error=(code,at,msg)=>fail(code,msg,at?.inner??at?.start??tokens.at(-1).end);
    // api.math closes over the caller's environment. Parse again through the
    // same mathematical grammar when local names shadow outer bindings.
    function math(t,env) {
      if(!isMath(t))return null;
      return env===api.env ? api.math(t) : M.parse(t.value,env,t.inner??t.start+1);
    }
    function term(t,env,expected='Unknown') {
      const a=math(t,env);
      if(!a)return null;
      if(a.type==='Prop'||!fits(a.type,expected))
        error('TypeMismatch',a,'Expected a term of type '+expected+', found '+a.type+'.');
      return a;
    }
    function bind(env,v,type,local=false) {
      if(!local && Object.hasOwn(env,v.name))error('Rebound',v,'The name '+v.name+' is already in scope.');
      env[v.name]=type;
    }
    function checkName(v) {
      if(!named(v))error('ExpectedName',v,'Expected a variable or a named index.');
    }
    function extract(a) {
      if(named(a))return a;
      if(a.kind==='Declaration')return a.args[0];
      if(a.kind==='Chain' && a.args.length===3 && a.ops.every(op=>['<','≤','>','≥'].includes(op)))return a.args[1];
      if(a.kind==='Relation' && ['∈','∉','⊆','⊂','≤','≥','<','>','≠'].includes(a.op))
        return a.args[0].kind==='Number' && ['≤','≥','<','>'].includes(a.op) ? a.args[1] : a.args[0];
      return null;
    }
    const parts=a=>a.kind==='Sequence'?a.args:[a];
    // Single mathematical binder, list with common domain, or independent
    // declarations. Restrictions are preserved as AST children, not discarded.
    function group(ts,env,local,seen,inherit) {
      const i=ts.findIndex(isMath);
      if(i<0)return null;
      const desc=i===0&&inherit ? inherit : noun(ts.slice(0,i));
      if(!desc)return null;
      const tail=ts.slice(i+1);
      const prep=spell(tail.slice(0,-1));
      if(tail.length&&(!['in','of','not in','on','from','outside','of size','with order'].includes(prep)||!isMath(tail.at(-1))))return null;
      const raw=math(ts[i],{}), first=parts(raw);
      const tuple=first.length===1 && raw.kind==='Relation' && raw.op==='∈' && raw.args[0].kind==='Tuple';
      const vars=tuple ? raw.args[0].args : first.map(extract);
      if(vars.some(v=>!v))return null;
      const lexical={...env};
      for(const v of vars) {
        checkName(v);
        if(seen.has(v.name))error('Rebound',v,'Repeated binder '+v.name+'.');
        seen.add(v.name);
        if(local)delete lexical[v.name];
      }
      const parsed=parts(math(ts[i],lexical));
      if(tuple) {
        if(tail.length||!['pair','triple','variable'].includes(desc.sort))return null;
        if((desc.sort==='pair'&&vars.length!==2)||(desc.sort==='triple'&&vars.length!==3))
          error('TypeMismatch',raw,'The tuple arity does not match the binder.');
        const membership=parsed[0],components=input(membership.args[1].type);
        const types=known(components)?components.split(' × '):vars.map(()=>'Unknown');
        if(types.length!==vars.length)error('TypeMismatch',raw,'The domain must be a product of the same arity.');
        for(const [j,v] of vars.entries())bind(env,v,types[j],local);
        return {bindings:[N(ts,'TupleBinder',[membership],['restriction'],
          {names:vars.map(v=>v.name),bindingTypes:types,sort:desc.sort})],desc};
      }
      const last=parsed.at(-1);
      const shared=parsed.length>1&&parsed.slice(0,-1).every(named)&&
        (last.kind==='Declaration'||last.kind==='Relation'&&last.op==='∈');
      const ambientSet=desc.type==='Set Unknown'&&prep==='in';
      const restrict=tail.length ? term(tail.at(-1),env,
        ['in','not in','outside'].includes(prep)?'Set Unknown':['with order','of size'].includes(prep)?'Nat':'Unknown') : null;
      const bindings=[];
      for(const a of parsed) {
        const v=extract(a), common=shared?last:a;
        const domain=common.kind==='Relation'&&common.op==='∈' ? common.args[1] : null;
        const implied=common.kind==='Declaration' ? common.bindingType : domain ? input(domain.type) :
          ambientSet ? restrict.type :
          ['in','not in','outside'].includes(prep) ? input(restrict.type) :
          ['⊆','⊂'].includes(a.op) ? 'Set Unknown' : v.type;
        let type=desc.type;
        if(!known(type)||type==='Unknown → Unknown'&&implied.includes(' → ')||type==='Set Unknown'&&set(implied))type=implied;
        else if(known(implied)&&!fits(type,implied))
          error('TypeMismatch',v,'Binder type '+type+' conflicts with '+implied+'.');
        if(type==='Prop'||
            desc.properties.some(p=>scalarProperties.has(p))&&(set(type)||type.includes(' → ')))
          error('TypeMismatch',v,'Incompatible type for '+desc.sort+'.');
        if((set(type)||type.includes(' → '))&&(a.kind==='Chain'||['<','>','≤','≥'].includes(a.op)))
          error('TypeMismatch',v,'Expected a scalar in an ordered bound.');
        bind(env,v,type,local);
        const args=[{...v,type}],roles=['name'];
        if(!named(a)){args.push(a);roles.push(a.kind==='Declaration'?'declaration':'restriction');}
        if(shared&&a!==last){args.push(...last.args.slice(1));roles.push(...last.args.slice(1).map(()=>last.kind==='Declaration'?'declaredDomain':'memberOf'));}
        if(restrict){args.push(restrict);roles.push(ambientSet?'subsetOf':prep);}
        bindings.push(N(ts,'Binder',args,roles,{name:v.name,bindingType:type,sort:desc.sort,properties:desc.properties}));
      }
      return {bindings,desc};
    }
    function binders(ts,env,local) {
      if(!ts.length)return null;
      const seen=new Set(), bindings=[];
      let inherit,at=0;
      for(let j=0;j<=ts.length;j++){
        if(j<ts.length && word(ts[j])!=='and')continue;
        const g=group(ts.slice(at,j),env,local,seen,inherit);
        if(!g)return null;
        bindings.push(...g.bindings);
        inherit=g.desc;at=j+1;
      }
      return bindings.length===1 ? bindings[0] : N(ts,'Binders',bindings,bindings.map(()=> 'binder'));
    }
    const unary=new Map(Object.entries({
      even:'Int',odd:'Int',prime:'Int',positive:'Real',negative:'Real',nonnegative:'Real',
      rational:'Real',irrational:'Real',nonzero:'Unknown',finite:'Unknown',bounded:'Unknown',
      nonempty:'Set Unknown',empty:'Set Unknown',compact:'Set Unknown',open:'Set Unknown',
      closed:'Set Unknown',measurable:'Unknown',continuous:'Function',injective:'Function',
      surjective:'Function',bijective:'Function',invertible:'Unknown'
    }));
    const relations=new Map(Object.entries({
      'in':'∈','belongs to':'∈','is in':'∈','lies in':'∈','is not in':'∉','does not belong to':'∉',
      'is contained in':'⊆','is a subset of':'⊆','is equal to':'=','equals':'=',
      'is at least':'≥','is at most':'≤','is greater than':'>','is less than':'<','divides':'∣'
    }));
    function claim(ts,env,depth) {
      if(!ts.length||depth>24)return null;
      if(starts(ts,'for')||starts(ts,'there'))return quantified(ts,env,depth+1,true);
      if(ts.length===1&&isMath(ts[0])){
        const a=math(ts[0],env);
        if(a.type!=='Prop'||['Declaration','Definition'].includes(a.kind))
          error('ExpectedProp',a,'Expected a proposition, found '+a.kind+'.');
        return a;
      }
      for(const op of ['implies','or','and']) {
        const i=ts.findIndex(t=>word(t)===op);
        if(i>0) {
          const left=claim(ts.slice(0,i),env,depth+1);
          if(!left)return null;
          const right=claim(ts.slice(i+1),env,depth+1);
          return N(ts,{implies:'Implies',or:'Or',and:'And'}[op],[left,right],
            op==='implies'?['premise','conclusion']:['left','right']);
        }
      }
      if(starts(ts,'the singleton @')){
        const value=math(ts[2],env);
        if(value.kind!=='Set'||value.args?.length!==1)error('TypeMismatch',value,'Expected a singleton set.');
        return N(ts,'SingletonClaim',[claim(ts.slice(2),env,depth+1)],['claim']);
      }
      if(!isMath(ts[0]))return null;
      if(ts.length===2&&word(ts[1])==='holds')return N(ts,'Holds',[claim(ts.slice(0,1),env,depth+1)],['claim']);
      if(starts(ts,'@ is')){
        const neg=word(ts[2])==='not',p=spell(ts.slice(neg?3:2)),want=unary.get(p);
        if(want){
          const a=term(ts[0],env,want==='Function'?'Unknown':want);
          if(want==='Function'&&known(a.type)&&!a.type.includes(' → '))error('TypeMismatch',a,'Expected a function.');
          const pred=N(ts,'Predicate',[a],['subject'],{predicate:p});
          return neg?N(ts,'Not',[pred],['claim']):pred;
        }
      }
      const op=relations.get(spell(ts.slice(1,-1)));
      if(!op||!isMath(ts.at(-1)))return null;
      const wanted=['≤','≥','<','>'].includes(op)?'Real':op==='∣'?'Int':op==='⊆'?'Set Unknown':'Unknown';
      let lhs=term(ts[0],env,wanted);
      const rhs=term(ts.at(-1),env,['∈','∉'].includes(op)?'Set Unknown':wanted);
      // Separate TeX runs lose the lookahead that distinguishes an open
      // interval from a pair. Membership in a product fixes the interpretation.
      if(['∈','∉'].includes(op)&&input(rhs.type).includes(' × ')&&
         lhs.kind==='Interval'&&!lhs.leftClosed&&!lhs.rightClosed){
        lhs={kind:'Tuple',type:lhs.args.map(a=>a.type).join(' × '),args:lhs.args,start:lhs.start,end:lhs.end};
      }
      if(['∈','∉'].includes(op)&&!fits(lhs.type,input(rhs.type))||
         ['=','⊆'].includes(op)&&!fits(lhs.type,rhs.type)&&!fits(rhs.type,lhs.type))
        error('TypeMismatch',rhs,'The two relation arguments are incompatible.');
      return N(ts,'Relation',[lhs,rhs],['left','right'],{op});
    }
    function mentions(a,name){
      if(!a)return false;
      if(a.kind==='Index'&&a.name!==name)return a.args.slice(1).some(x=>mentions(x,name));
      if(['Lambda','Quantifier'].includes(a.kind)&&a.name===name)return false;
      return a.name===name||mentions(a.callee,name)||[...(a.args||[]),a.lower,a.upper].some(x=>mentions(x,name));
    }
    function definition(ts,env,depth) {
      if(depth>24)return null;
      const body=ts.slice(1);
      const when=body.findIndex(t=>word(t)==='when');
      if(when>0) {
        const guard=claim(body.slice(when+1),env,depth+1);
        if(!guard)return null;
        const def=definition(ts.slice(0,when+1),{...env},depth+1);
        return N(ts,'Conditional',[guard,def],['condition','definition']);
      }
      const suffix=body.findIndex(t=>word(t)==='for');
      if(suffix>0){
        const local={...env},bound=binders(skip(body.slice(suffix+1),['every','each','all','any']),local,true);
        if(!bound)return null;
        return N(ts,'Forall',[bound,definition(ts.slice(0,suffix+1),local,depth+1)],['binder','body']);
      }
      const and=body.findIndex(t=>word(t)==='and');
      if(and>0&&isMath(body[and-1])){
        const left=definition(ts.slice(0,and+1),env,depth+1);
        if(!left)return null;
        const right=body.slice(and+1);
        if(!right.length)return null;
        return N(ts,'Definitions',[left,isMath(right[0])?definition([ts[0],...right],env,depth+1):instruction(right,env,depth+1)],['first','second']);
      }
      const by=body.findIndex(t=>word(t)==='by');
      let prefix=by<0?body.slice(0,-1):body.slice(0,by);
      const equation=by<0?body.slice(-1):skip(body.slice(by+1),['the rule']);
      if(equation.length!==1||!isMath(equation[0])||by===0||!body.length)return null;
      let target=null,domain=null,codomain=null;
      const on=prefix.findIndex(t=>['on','from'].includes(word(t)));
      if(on>=0){
        const range=prefix.slice(on);
        if(!['on @','from @ to @','from @ to its power set'].includes(spell(range)))return null;
        domain=term(range[1],env,'Set Unknown');
        if(range.length===4)codomain=term(range[3],env,'Set Unknown');
        if(range.length===6)codomain=N(range,'PowerSet',[domain],['base'],{type:'Set '+(known(domain.type)?domain.type:'Set Unknown')});
        prefix=prefix.slice(0,on);
      }
      if(isMath(prefix.at(-1))){
        if(by<0)return null;
        target=math(prefix.at(-1),env);
        prefix=prefix.slice(0,-1);
        if(!named(target)&&target.kind!=='Declaration')error('ExpectedName',target,'Expected a name or typed declaration.');
      }
      const desc=noun(prefix);
      if(!desc||(!prefix.length&&!target&&by>=0))return null;
      if(target?.bindingType&&known(desc.type)&&
         (desc.type.includes(' → ')!==target.bindingType.includes(' → ')||
          !desc.type.includes(' → ')&&!fits(target.bindingType,desc.type)))
        error('TypeMismatch',target,'The named sort does not match the declaration.');
      const t=equation[0],raw=math(t,{});
      if(raw.kind==='Lambda'&&target) {
        const v=target.kind==='Declaration'?target.args[0]:target;
        const param=raw.args[0];
        checkName(param);
        if(param.name===v.name)error('Rebound',param,'A parameter cannot be the name of its function.');
        const signature=target.bindingType||desc.type;
        if(known(signature)&&!signature.includes(' → '))error('TypeMismatch',target,'A map requires a function type.');
        const signatureParts=signature.split(' → ');
        if(signatureParts.length>2)error('TypeMismatch',target,'The map requires more than one argument.');
        const paramType=domain?input(domain.type):signatureParts.length===2?signatureParts[0]:'Unknown';
        const expected=codomain?input(codomain.type):signatureParts.at(-1);
        const expression=math(t,{...env,[param.name]:paramType}),rhs=expression.args[1];
        if(!fits(rhs.type,expected))error('TypeMismatch',rhs,'Incompatible map codomain.');
        if(mentions(rhs,v.name))error('RecursiveDefinition',rhs,'The map cannot occur in its own defining rule.');
        const bindingType=paramType+' → '+(known(expected)?expected:rhs.type);
        bind(env,v,bindingType);
        const args=[target],roles=['target'];
        if(domain){args.push(domain);roles.push('domain');}
        if(codomain){args.push(codomain);roles.push('codomain');}
        return N(ts,'Define',[...args,expression],[...roles,'rule'],{name:v.name,bindingType,
          parameters:[param.name],sort:desc.sort,properties:desc.properties});
      }
      const assignment=a=>a.kind==='Definition'||a.kind==='Relation'&&a.op==='=';
      if(!assignment(raw)) {
        if(raw.kind==='Declaration'&&word(ts[0])==='let')return introduction(ts,env,depth);
        if(raw.kind==='Chain'&&raw.ops[0]==='='&&raw.ops.length===2&&['∈','='].includes(raw.ops[1])){
          // Keep the asserted range of a value separate from the assignment.
        }else if(word(ts[0])==='let')return introduction(ts,env,depth);
        else if(['Relation','Chain'].includes(raw.kind))error('ExpectedDefinition',raw,'Expected a single defining equality or assignment.');
        else return null;
      }
      const head=raw.args[0],fn=head.kind==='Call',v=fn?head.callee:head;
      checkName(v);
      if(target&&target.name!==v.name)error('DefinitionName',v,'The equation must define '+target.name+'.');
      const params=fn?head.args:[];
      const signature=target?.bindingType||desc.type;
      const declared=signature.split(' → ');
      if(fn&&target?.bindingType&&declared.length!==params.length+1)
        error('TypeMismatch',head,'The definition has the wrong number of parameters.');
      if(fn&&known(signature)&&!signature.includes(' → '))error('TypeMismatch',head,'Expected a non-function definition.');
      const local={...env},seen=new Set();
      for(const [j,p] of params.entries()){
        checkName(p);
        if(seen.has(p.name)||p.name===v.name)error('Rebound',p,'A parameter must have a distinct name.');
        seen.add(p.name);
        local[p.name]=j===0&&domain?input(domain.type):declared[j+1]?declared[j]:'Unknown';
      }
      if(Object.hasOwn(env,v.name))error('Rebound',v,'The name '+v.name+' is already in scope.');
      const eq=math(t,local),rhs=eq.args[1];
      if(mentions(rhs,v.name))error('RecursiveDefinition',rhs,'A nonrecursive definition cannot refer to its own target.');
      const result=codomain?input(codomain.type):fn?declared.at(-1):signature;
      if(!fits(rhs.type,result)&&!(rhs.type.includes(' → ')&&result==='Unknown → Unknown'))error('TypeMismatch',rhs,'Expected '+result+', found '+rhs.type+'.');
      if(!fn&&(domain||codomain||signature.includes(' → '))&&known(rhs.type)&&!rhs.type.includes(' → '))
        error('TypeMismatch',rhs,'Expected a function-valued expression.');
      if(!fn&&['Declaration','Definition'].includes(rhs.kind))error('ExpectedDefinition',rhs,'Expected a value, not a declaration.');
      const out=known(result)?result:rhs.type;
      const bindingType=fn?[...eq.args[0].args.map(a=>a.type),out].join(' → '):
        known(signature)?signature:rhs.type;
      bind(env,v,bindingType);
      const args=[],roles=[];
      for(const [role,a] of [['target',target],['domain',domain],['codomain',codomain],['equation',eq]]){
        if(a){args.push(a);roles.push(role);}
      }
      return N(ts,'Define',args,roles,{name:v.name,bindingType,sort:desc.sort,properties:desc.properties,parameters:params.map(p=>p.name)});
    }
    function introduction(ts,env,depth) {
      const key=word(ts[0]),kind=['choose','take','select'].includes(key)?'Choose':'Fix';
      let rest=ts.slice(1);
      const be=rest.findIndex(t=>word(t)==='be');
      if(be>0&&key==='let'){
        const subject=rest.slice(0,be),label=rest.slice(be+1);
        if(!label.length||!subject.every(t=>isMath(t)||word(t)==='and'))return null;
        const desc=noun(label);
        if(!desc)return null;
        const bs=binders([...label,...subject],env,false);
        if(!bs)return null;
        // The source label follows its subject in this surface form.
        for(const b of bs.kind==='Binders'?bs.args:[bs])Object.assign(b,span(rest));
        Object.assign(bs,span(rest));
        return N(ts,'Fix',[bs],['binder']);
      }
      const sep=rest.findIndex((t,i)=>word(t)==='satisfying'||(word(t)==='with'&&word(rest[i+1])!=='order')||starts(rest.slice(i),'such that'));
      if(sep>0&&!rest.slice(0,sep).some(isMath)&&sep===rest.length-2&&isMath(rest.at(-1))) {
        const condition=math(rest.at(-1),env);
        if(!['Chain','Relation'].includes(condition.kind)||!extract(condition))return null;
        const b=binders([...rest.slice(0,sep),rest.at(-1)],env,false);
        return N(ts,kind,[b],['binder'],kind==='Choose'?{obligation:'Exists'}:{});
      }
      const at=sep<0?rest.length:sep;
      const b=binders(rest.slice(0,at),env,false);
      if(!b)return null;
      const args=[b],roles=['binder'];
      if(sep>=0){
        const body=rest.slice(at+(word(rest[at])==='such'?2:1));
        if(!body.length)error('ExpectedProp',rest[at],'Expected a property after the binder.');
        const p=claim(body,env,depth+1);
        if(!p)return null;
        args.push(p);roles.push('property');
      }
      return N(ts,kind,args,roles,kind==='Choose'?{obligation:'Exists'}:{});
    }
    function quantified(ts,env,depth,onlyClaim=false){
      if(depth>24)return null;
      const exists=word(ts[0])==='there';
      if(exists&&!['exists','exist','is','are'].includes(word(ts[1])))return null;
      const local={...env};
      let rest=exists?ts.slice(2):skip(ts.slice(1),['every','each','any','all']);
      const unique=exists&&starts(rest,'exactly one');
      if(unique)rest=rest.slice(2);
      let i=rest.findIndex((t,j)=>word(t)===','||starts(rest.slice(j),'such that'));
      if(i<0){
        const first=rest.findIndex(isMath);
        if(first<0)return null;
        i=first+1;
        while(word(rest[i])==='and'&&isMath(rest[i+1]))i+=2;
        if(['in','on','of','from','outside'].includes(word(rest[i]))&&isMath(rest[i+1]))i+=2;
      }
      const b=binders(rest.slice(0,i),local,true);
      if(!b)return null;
      const tail=rest.slice(i),body=skip(tail,[', such that',',','such that','satisfying']);
      if(!body.length){
        if(tail.length||onlyClaim)return null;
        return N(ts,exists?'ExistentialBinder':'UniversalBinder',[b],['binder'],{unique});
      }
      const inner=onlyClaim||exists?claim(body,local,depth+1):instruction(body,local,depth+1);
      return N(ts,exists?unique?'ExistsUnique':'Exists':'Forall',[b,inner],['binder','body']);
    }
    function instruction(ts,env,depth){
      if(!ts.length||depth>24)return null;
      const key=word(ts[0]);
      if(['for','there'].includes(key))return quantified(ts,env,depth);
      if(['fix','choose','select','take'].includes(key)){
        const and=ts.findIndex((t,i)=>word(t)==='and'&&['define','set','put','choose','select','fix','take'].includes(word(ts[i+1])));
        if(and>1) {
          const left=introduction(ts.slice(0,and),env,depth+1);
          if(!left)return null;
          return N(ts,'Then',[left,instruction(ts.slice(and+1),env,depth+1)],['first','second']);
        }
      }
      if(['let','set','put','define'].includes(key)){
        if(key==='let'&&(!isMath(ts.at(-1))||ts.some(t=>word(t)==='be')))return introduction(ts,env,depth);
        return definition(ts,env,depth);
      }
      if(['fix','choose','select','take','given'].includes(key))return introduction(ts,env,depth);
      if(depth===0)return null;
      const body=skip(ts,['it follows that','we thus have','we have','we obtain','conclude that','assume that','suppose that',
        'observe that','deduce that','infer that','obtain','infer','deduce','assume','suppose']);
      const kind=['assume','suppose'].includes(key)?'Assume':key==='conclude'?'Conclude':'Assert';
      return N(ts,kind,[claim(body,env,depth+1)],['claim']);
    }
    const ast=instruction(tokens,scope,0);
    if(ast)for(const [k,v] of Object.entries(scope))if(!Object.hasOwn(api.env,k))api.env[k]=v;
    return ast;
  }
  return Object.freeze({parse});
})();
if(typeof module!=='undefined'&&module.exports)module.exports=ProofBinders;
