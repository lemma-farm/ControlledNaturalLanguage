// Domain grammar. All TeX goes through the same expression parser as the core.
// A production must consume the entire token slice. Only explicit math slots
// may consume math tokens. No source-specific IDs or open-ended English slots.
const ProofDomain = (() => {
  'use strict';
  const names = {
    'integer':'Int', 'positive integer':'PositiveInt', 'natural number':'Nat',
    'real number':'Real', 'rational number':'Rational', 'positive real number':'PositiveReal',
    'set':'Set', 'subset':'Subset', 'measurable set':'MeasurableSet', 'compact set':'CompactSet',
    'group':'Group', 'field':'Field', 'map':'Map', 'function':'Function',
    'measurable function':'MeasurableFunction', 'continuous function':'ContinuousFunction',
    'solution':'Solution', 'sequence':'Sequence', 'constant':'Constant',
    'threshold':'Threshold', 'cutoff':'Cutoff', 'index':'Index', 'swap index':'SwapIndex',
    'accuracy index':'AccuracyIndex', 'position':'Position', 'bound':'Bound',
    'uniform error tolerance':'UniformTolerance', 'tolerance':'Tolerance',
    'permitted approximation error':'ApproximationError', 'positive common divisor':'PositiveCommonDivisor',
    'chart neighborhood':'ChartNeighborhood', 'connected component':'ConnectedComponent',
    'subgraph':'Subgraph', 'induced subgraph':'InducedSubgraph', 'prime':'Prime'
  };
  const predicates = {
    'positive':'Positive', 'nonnegative':'Nonnegative', 'negative':'Negative',
    'nonzero':'Nonzero', 'zero':'Zero', 'rational':'Rational', 'irrational':'Irrational',
    'odd':'Odd', 'even':'Even', 'prime':'Prime', 'finite':'Finite', 'infinite':'Infinite',
    'bounded':'Bounded', 'continuous':'Continuous', 'differentiable':'Differentiable',
    'measurable':'Measurable', 'integrable':'Integrable', 'injective':'Injective',
    'surjective':'Surjective', 'bijective':'Bijective', 'a bijection':'Bijective',
    'empty':'Empty', 'nonempty':'Nonempty', 'closed':'Closed', 'open':'Open',
    'compact':'Compact', 'uniformly cauchy':'UniformlyCauchy', 'cauchy':'Cauchy',
    'another solution':'AnotherSolution','a solution':'Solution', 'increasing':'Increasing',
    'decreasing':'Decreasing', 'a positive integer':'PositiveInt', 'an integer':'Int'
  };
  const relations = {
    'is at least':'Ge', 'is greater than':'Gt', 'exceeds':'Gt',
    'is at most':'Le', 'is bounded above by':'Le', 'is less than':'Lt',
    'is bounded below by':'Ge', 'is equal to':'Eq', 'equals':'Eq',
    'differs from':'Ne', 'is different from':'Ne', 'divides':'Divides',
    'does not divide':'NotDivides', 'belongs to':'Member', 'lies in':'Member',
    'is in':'Member', 'is contained in':'Subset', 'is a subset of':'Subset',
    'does not belong to':'NotMember', 'is outside the image of':'OutsideImage',
    'is in the image of':'InImage', 'is supported in':'SupportedIn',
    'is continuous on':'ContinuousOn', 'is differentiable on':'DifferentiableOn',
    'is injective on':'InjectiveOn', 'is injective on the whole of':'InjectiveOn',
    'is surjective on':'SurjectiveOn', 'vanishes on':'VanishesOn'
  };
  const techniques = {
    'substitution':'Substitute', 'squaring':'Square', 'the same parity argument':'Parity',
    'the parity argument':'Parity', 'induction':'Induction', 'strong induction':'StrongInduction',
    'the induction hypothesis':'InductionHypothesis', 'the first case':'FirstCase',
    'the triangle inequality':'TriangleInequality', 'the floor bound':'FloorBound',
    'the spectral theorem':'SpectralTheorem', 'the chain rule':'ChainRule',
    'monotonicity':'Monotonicity', 'positivity':'Positivity', 'linearity':'Linearity',
    'the fundamental theorem of calculus':'FundamentalTheoremOfCalculus',
    'monotone convergence':'MonotoneConvergence','countable subadditivity':'CountableSubadditivity',
    'the logarithm':'Logarithm', 'the cartan formula':'CartanFormula',
    'concavity':'Concavity', 'density':'Density', 'differentiation':'Differentiation',
    'the definition':'Definition', 'the recursion':'Recursion', 'the exit-time estimate':'ExitTimeEstimate',
    'jordan decomposition':'JordanDecomposition', 'the arithmetic mean':'ArithmeticMean',
    'the geometric mean':'GeometricMean','geometric decay':'GeometricDecay', 'the same argument':'SameArgument',
    'the same lipschitz estimate':'LipschitzEstimate', 'the lipschitz bound':'LipschitzBound',
    'the extreme value theorem':'ExtremeValueTheorem', 'the pigeonhole principle':'Pigeonhole',
    'the cauchy–schwarz inequality':'CauchySchwarz', 'the union bound':'UnionBound',
    'the definition of the supremum':'SupremumDefinition', 'the choice of approximation':'Approximation',
    'the first borel–cantelli lemma':'FirstBorelCantelli', 'the second borel–cantelli lemma':'SecondBorelCantelli',
    'markov’s inequality':'MarkovInequality', "markov's inequality":'MarkovInequality',
    'the maximal inequality':'MaximalInequality', 'the second moment method':'SecondMoment'
  };
  // Lexical categories have closed inventories. The English label is never
  // used as an opaque mathematical proposition.
  const key = t => t.kind === 'math' ? '@' : t.value==='@' ? 'literal-at' : t.value.toLowerCase();
  const surface = ts => ts.map(key).join(' ');
  const dictionary = (d,ts) => Object.hasOwn(d,surface(ts)) ? d[surface(ts)] : null;
  const starts = (ts,p) => {
    const words=p.split(' ');
    return words.every((w,i)=>ts[i] && key(ts[i])===w) ? words.length : 0;
  };
  const seek = (ts,p,from=0) => {
    for(let i=from;i<ts.length;i++) if(starts(ts.slice(i),p)) return i;
    return -1;
  };
  const unarticle = ts => {
    for (const a of ['an arbitrary','a fixed','an','a','any','the','some'])
      if(starts(ts,a)) return ts.slice(a.split(' ').length);
    return ts;
  };
  function parse(tokens,api) {
    const {math,node,fail}=api;
    if(!tokens.length) return null;
    const N=(kind,args,extra={})=>args.every(Boolean) ? node(kind,args,extra) : null;
    const err=(t,message)=>fail('domain-role',message,t.start);
    const isProp=a=>a.type==='Prop';
    const freeType=a=>!a.type||a.type==='Unknown';
    function term(t,role='value') {
      if(!t||t.kind!=='math') return null;
      const a=math(t);
      if(isProp(a)) return err(t,'Expected a '+role+', not a proposition.');
      if(freeType(a)) return a;
      const isSet=/^Set\b/.test(a.type), isFunction=/→|->|^Function/.test(a.type);
      if(role==='number' && (isSet || isFunction)) return err(t,'Expected a numeric expression.');
      if(role==='integer' && (isSet || isFunction || a.type==='Real')) return err(t,'Expected an integer expression.');
      if(role==='set' && !isSet) return err(t,'Expected a set or interval.');
      if(role==='function' && !isFunction) return err(t,'Expected a function.');
      return a;
    }
    function proposition(t) {
      if(!t||t.kind!=='math')return null;
      const a=math(t,'Prop');
      if(!isProp(a)||['Declaration','Definition'].includes(a.kind))
        return err(t,'Expected a mathematical assertion.');
      return a;
    }
    function binder(ts) {
      const phrase=unarticle(ts), t=phrase.at(-1);
      if(t?.kind!=='math') return null;
      const type=phrase.length===1 ? 'Unspecified' : dictionary(names,phrase.slice(0,-1));
      if(!type)return null;
      const a=math(t);
      let v=a;
      if(a.kind==='Sequence' && a.args.length>=2){
        const tail=a.args.at(-1);
        if(tail.kind!=='Relation'||!['<','≤','>','≥','∈'].includes(tail.op))return null;
        const names=[...a.args.slice(0,-1),tail.args[0]];
        if(!names.every(x=>['Variable','Index'].includes(x.kind)))return null;
        if(new Set(names.map(x=>x.name)).size!==names.length)return err(t,'Repeated binder in list.');
        return N('CommonBound',[...names,tail.args[1]],{op:tail.op,sort:type});
      }
      if(a.kind==='Declaration'||a.kind==='Relation') v=a.args[0];
      if(a.kind==='Chain' && a.args.length===3) v=a.args[1];
      if(v?.kind==='Tuple' && a.kind==='Relation' && a.op==='∈' && v.args.every(x=>['Variable','Index'].includes(x.kind))){
        if(new Set(v.args.map(x=>x.name)).size!==v.args.length)return err(t,'Repeated name in a tuple binder.');
        return N('TupleBinder',[a],{names:v.args.map(x=>x.name),sort:type});
      }
      if(!v || !['Variable','Index'].includes(v.kind) || v.type==='Prop')
        return err(t,'A binder needs a variable, a declaration, or a bound on a variable.');
      if(['Int','PositiveInt','Nat','Prime','Index','SwapIndex','AccuracyIndex'].includes(type) && v.type==='Real')
        return err(t,'An integer binder cannot introduce a real variable.');
      if(type==='Real' && ['Int','Nat'].includes(v.type)) return err(t,'A real binder cannot introduce an integer variable.');
      if(['Group','Field','Set','CompactSet','MeasurableSet','Subset','Function','Map','MeasurableFunction','ContinuousFunction'].includes(type)
        && ['Real','Nat','Int'].includes(v.type)) return err(t,'The binder conflicts with the declared scalar type.');
      return N('Binder',[a],{name:v.name,sort:type});
    }
    function predicate(t,id) {
      const role=['Even','Odd','Prime','Int','PositiveInt'].includes(id)?'integer':
        ['Rational','Irrational','Positive','Negative','Nonnegative','Nonzero','Zero'].includes(id)?'number':
        ['Empty','Nonempty','Closed','Open','Compact'].includes(id)?'set':
        ['Injective','Surjective','Bijective','Differentiable','Continuous','Solution','AnotherSolution'].includes(id)?'function':'value';
      // A function declaration can introduce the subject of a property.
      const a=math(t);
      if(a.kind==='Declaration' && role==='function')return N('DeclaredProperty',[a,N(id,[a.args[0]])]);
      return N(id,[term(t,role)]);
    }
    function claim(ts) {
      if(!ts.length)return null;
      const str=surface(ts);
      const analysis=analysisClaim(ts);
      if(analysis)return analysis;
      // A leading mathematical relation requires a preceding calculation.
      // Keep that reference open rather than inventing a left operand.
      if(str==='@' && /^(?:\s*)(?:=|≤|≥|\\(?:leq?|geq?)\b)/.test(ts[0].value)){
        if(!api.hole)return null;
        const t=ts[0];
        const head=t.value.match(/^\s*(=|≤|≥|\\(?:leq?|geq?)\b)\s*/);
        const rel=({ '=':'=', '≤':'≤', '≥':'≥', '\\le':'≤', '\\leq':'≤', '\\ge':'≥', '\\geq':'≥' })[head[1]];
        const start=(t.inner??t.start+1)+head[0].length;
        let value=t.value.slice(head[0].length);
        const tail=value.match(/\\text\s*\{\(by [^{}]+\}(?:\s*[A-Za-z]\s*\\text\s*\{\)\})?\s*$/);
        if(tail && /\)\}\s*$/.test(tail[0])){
          const at=start+tail.index;
          api.hint([{start:at,end:at+tail[0].trimEnd().length}],'suffix');
          value=value.slice(0,tail.index);
        }
        const rhs=math({...t,inner:start,value});
        if(isProp(rhs) && !['Relation','Chain'].includes(rhs.kind))return err(t,'Expected a continuation term or comparison chain.');
        const left=api.previousExpression?
          {kind:'PreviousExpression',...api.previousExpression}:
          api.hole('previousExpression',isProp(rhs)?rhs.args[0].type:rhs.type,[],t.inner??t.start+1);
        const relStart=(t.inner??t.start+1)+head[0].indexOf(head[1]);
        return N('CalculationContinuation',[left,rhs],{op:rel,operatorSpan:{start:relStart,end:relStart+head[1].length}});
      }
      if(str==='@') return proposition(ts[0]);
      if(str==='@ holds') return proposition(ts[0]);
      if(str==='@ implies @') return N('Implies',[proposition(ts[0]),proposition(ts[2])]);
      if(str==='@ and @ are relatively prime')return N('Coprime',[term(ts[0],'integer'),term(ts[2],'integer')]);
      if(starts(ts,'@ and @ are')){
        const pred=dictionary(predicates,ts.slice(4));
        if(pred) return N('And',[predicate(ts[0],pred),predicate(ts[2],pred)]);
      }
      if(str==='@ is at least @ and at most @')
        return N('BetweenInclusive',[term(ts[0],'number'),term(ts[4],'number'),term(ts[8],'number')]);
      if(str==='@ maps @ to @')return N('MapsTo',[term(ts[0],'function'),term(ts[2],'set'),term(ts[4],'set')]);
      if(str==='@ is continuous as a function of @ on @')
        return N('ContinuousIn',[term(ts[0]),binder([ts[7]]),term(ts[9],'set')]);
      if(str==='@ is a well-defined function of @ for @')
        return N('WellDefinedOn',[term(ts[0]),binder([ts[6]]),proposition(ts[8])]);
      if(/^the sequence converges to a function @ that solves (?:the equation )?\( \d+(?:\.\d+)* \)(?: and (?:hence|therefore) \( \d+(?:\.\d+)* \))?$/.test(str)){
        const labels=ts.filter(t=>/^\d+(?:\.\d+)*$/.test(t.value));
        const b=binder(ts.slice(4,7));if(!b||!api.hole)return null;
        return N('SolutionLimit',[api.hole('sequence','Unknown',ts.slice(0,2)),b],{equations:labels.map(t=>t.value)});
      }
      if(str==='the convergence is uniform for @'||str==='the convergence is uniform for @ ( or @ if @ )'){
        const domain=binder([ts[5]]);
        if(!api.hole||!domain)return null;
        const scope=ts.length===6?domain:N('ConditionalDomain',[domain,term(ts[8],'set'),proposition(ts[10])]);
        return N('UniformConvergence',[api.hole('convergence','Prop',ts.slice(0,2)),scope]);
      }
      if(/^lipschitz in the (first|second|third) variable$/.test(str)){
        if(!api.hole)return null;
        return N('LipschitzIn',[api.hole('function','Unknown',[],ts[0].start)],{coordinate:key(ts[3])});
      }
      if(str==='@ is differentiable and its derivative is @'){
        const f=term(ts[0],'function');
        return N('And',[N('Differentiable',[f]),N('DerivativeFormula',[f,term(ts[7])])]);
      }
      if(str==='@ is the uniform limit of continuous functions and is therefore continuous'){
        const f=term(ts[0],'function');
        api.hint(ts.slice(2,8),'method');
        return N('Continuous',[f]);
      }
      if(str==='@ is bounded as it is continuous'){
        const f=term(ts[0],'function');
        return N('From',[N('Continuous',[f]),N('Bounded',[f])]);
      }
      if(/^@ solves (?:the equation )?\( \d+(?:\.\d+)* \)$/.test(str))
        return N('Solves',[term(ts[0],'function')],{equation:ts.at(-2).value});
      if(str==='@ is twice an integer')return N('Even',[term(ts[0],'integer')]);
      if(str==='@ is the uniform limit of continuous functions')return N('UniformLimitOfContinuous',[term(ts[0],'function')]);
      if(str==='the solution is unique')return N('UniqueSolution',[]);
      if(str==='@ is a positive common divisor')return N('PositiveCommonDivisor',[term(ts[0],'integer')]);
      if(str==='@ is the greatest common divisor')return N('GreatestCommonDivisor',[term(ts[0],'integer')]);
      if(str==='@ is not @')return N('Ne',[term(ts[0]),term(ts[3])]);
      if(starts(ts,'@ is')){
        const pred=dictionary(predicates,ts.slice(2));
        if(pred)return predicate(ts[0],pred);
      }
      if(ts[0].kind==='math' && ts.at(-1).kind==='math' && ts.length>=3){
        const id=dictionary(relations,ts.slice(1,-1));
        if(id){
          const nums=['Ge','Gt','Le','Lt'].includes(id), ints=['Divides','NotDivides'].includes(id);
          const fns=['ContinuousOn','InjectiveOn','SurjectiveOn','DifferentiableOn','VanishesOn'].includes(id);
          const left=nums?'number':ints?'integer':fns?'function':id==='Subset'?'set':'value';
          const right=nums?'number':ints?'integer':fns||['Member','NotMember','Subset','SupportedIn'].includes(id)?'set':id.endsWith('Image')?'function':'value';
          return N(id,[term(ts[0],left),term(ts.at(-1),right)]);
        }
      }
      if(starts(ts,'@ converges')||starts(ts,'@ tends')){
        let i=2,mode='unspecified',domain=null;
        if(['uniformly','pointwise'].includes(key(ts[i]||{kind:'word',value:''})))mode=key(ts[i++]);
        if(ts[i]?.value==='on'){domain=term(ts[i+1],'set');i+=2;}
        if(ts[i]?.value!=='to')return null;
        i++;
        if(starts(ts.slice(i),'some function @') && ts.length===i+3){
          const b=binder(ts.slice(i));if(!b)return null;
          return N('ConvergesToFunction',[term(ts[0]),b,...(domain?[domain]:[])],{mode});
        }
        if(starts(ts.slice(i),'some function on @') && ts.length===i+4 && !domain)
          return N('HasFunctionLimitOn',[term(ts[0]),term(ts[i+3],'set')],{mode});
        const dest=ts[i];if(!dest)return null;
        const target=dest.kind==='math'?term(dest):key(dest)==='zero'?N('ZeroLiteral',[],{type:'Real'}):null;
        if(!target)return null;
        i++;
        if(!domain && starts(ts.slice(i),'on @')){domain=term(ts[i+1],'set');i+=2;}
        if(!domain && starts(ts.slice(i),'for @') && i+2===ts.length){
          const b=binder([ts[i+1]]);
          if(!b)return null;
          return N('ConvergesOnBinder',[term(ts[0]),target,b],{mode});
        }
        if(i!==ts.length)return null;
        return N('Converges',[term(ts[0]),target,...(domain?[domain]:[])],{mode});
      }
      if(starts(ts,'the sequence @ converges'))return claim(ts.slice(2));
      if(starts(ts,'the number @ is')||starts(ts,'the function @ is')||starts(ts,'the integer @ is'))
        return claim(ts.slice(2));
      if(starts(ts,'it is false that'))return N('Not',[claim(ts.slice(4))]);
      for(const [suffix,kind] of [['almost surely','AlmostSurely'],['almost everywhere','AlmostEverywhere'],['in probability','InProbability'],['at every point','Everywhere'],['pointwise','Pointwise']]){
        const count=suffix.split(' ').length;
        if(ts.length>count && surface(ts.slice(-count))===suffix)return N(kind,[claim(ts.slice(0,-count))]);
      }
      for(const sep of ['whenever','and hence','and therefore','and then','and','or']){
        const i=seek(ts,sep,1);
        if(i<0)continue;
        const left=claim(ts.slice(0,i));if(!left)return null;
        if(sep==='whenever')return N('Implies',[claim(ts.slice(i+1)),left]);
        return N(sep==='or'?'Or':sep==='and'?'And':'Then',[left,claim(ts.slice(i+sep.split(' ').length))]);
      }
      for(const prep of ['for every','for each','for all','for some','for']){
        const i=seek(ts,prep,1);
        if(i<0)continue;
        const bound=binder(ts.slice(i+prep.split(' ').length));
        if(!bound)return null;
        return N(prep==='for some'?'Exists':'Forall',[bound,claim(ts.slice(0,i))]);
      }
      return null;
    }
    function equation(t){
      const eq=proposition(t);
      if(!eq || eq.kind!=='Relation'||eq.op!=='=')return err(t,'Expected an equation.');
      return eq;
    }
    function assignment(t){
      const a=math(t);
      if(a.kind==='Chain' && a.ops.length===2 && a.ops[0]==='=' && a.ops[1]==='∈'){
        const lhs=a.args[0];
        if(!['Variable','Index'].includes(lhs.kind))return err(t,'Expected a named target before the membership constraint.');
        return N('DefineMember',[a],{name:lhs.name,bindingType:a.args[1].type});
      }
      if(a.kind!=='Definition' && !(a.kind==='Relation'&&a.op==='='))
        return err(t,'A definition requires an assignment or an equation.');
      const [lhs,body]=a.args;
      if(!['Variable','Index','Call'].includes(lhs.kind))
        return err(t,'The left side of a definition must name a variable or a function.');
      const name=lhs.callee?.name||lhs.name;
      if(!name)return err(t,'A definition needs a named target.');
      if(lhs.kind==='Call' && (!lhs.args.every(v=>['Variable','Index'].includes(v.kind))||
         new Set(lhs.args.map(x=>x.name)).size!==lhs.args.length))
        return err(t,'Use distinct names for the function parameters.');
      function mentions(x){
        if(!x)return false;
        if(x.kind==='Index' && x.name!==name)return x.args.slice(1).some(mentions);
        return x.name===name||mentions(x.callee)||(x.args||[]).some(mentions);
      }
      if(mentions(body))return err(t,'A nonrecursive definition cannot use its own name.');
      return N('Define',[a],{name,bindingType:a.bindingType||body.type});
    }
    function consequence(ts) {
      for(const p of ['it follows that','we also have','we have','we obtain','conclude that','infer that','deduce that','observe that','we observe','then','deduce','infer','obtain','get','have','conclude']){
        if(starts(ts,p))return claim(ts.slice(p.split(' ').length));
      }
      return claim(ts);
    }
    function reason(ts) {
      if(ts.length>4 && /^\( (?:theorem|proposition|lemma|corollary) \d+(?:\.\d+)* \)$/.test(surface(ts.slice(-4)))){
        const method=reason(ts.slice(0,-4));
        if(!method)return null;
        api.hint(ts,'citation');
        return method;
      }
      const method=dictionary(techniques,ts);
      if(method)return N('Method',[],{name:method,type:'Method'});
      if(surface(ts)==='@')return math(ts[0]);
      return null;
    }
    // Small slot grammar for prose surrounding computations. Productions
    // below assemble nested operations, not opaque sentence or proof IDs.
    const dictionaries={
      method:['Picard','Newton','Jacobi','Gauss-Seidel','Euler'],
      object:['functions','approximations','terms','vectors'],
      stage:['initial','final','next','previous'],
      coord:['first','second','third'],axis:['first-variable','second-variable','third-variable'], side:['left-hand','right-hand'],
      action:['substitute','insert'], improvement:['better','new','improved'],
      sign:['positive','nonnegative','nonpositive','negative','zero','nonzero'],
      quantity:['minimum','maximum','supremum','infimum'],
      point:['point','value','time'], size:['smaller','larger'],
      property:['continuous','differentiable','bounded','integrable','measurable','finite','positive','nonnegative'],
      noun:['map','function','operator'], reference:['sequence','series','iteration'],
      connector:['therefore','hence','thus'], verb:['deduce','infer','obtain','conclude'],
      bound:['bound','estimate','inequality'], endpoint:['upper','lower','first','second'],
      normalization:['zero','one'], mode:['uniform','pointwise'],
      transform:['translation','rescaling','substitution'], invariant:['norm','magnitude','absolute value'],
      compare:['greater','less'], delta:['raises','lowers'], step:['one','two'],
      attention:['goal','idea','aim'], type:['integral','differential']
    };
    // A parameter may capture exactly one TeX token, a numbered reference,
    // a typed noun from the vocabulary, or a lexical alternative. A failed
    // match produces no labels, annotations or bindings.
    function slots(ts,pattern){
      let index=0;
      const fields=[];
      for(const field of pattern.split(' ')){
        if(index>=ts.length)return null;
        if(field==='@'){
          if(ts[index].kind!=='math')return null;
          fields.push(ts[index++]);continue;
        }
        if(field==='#'){
          const label=ts.slice(index,index+3);
          if(!/^\( \d+(?:\.\d+)* \)$/.test(surface(label)))return null;
          fields.push(N('EquationReference',[],{name:label[1].value,type:'Equation',
            start:label[0].start,end:label[2].end}));
          index+=3;continue;
        }
        if(field.startsWith(':')){
          const lexicon=dictionaries[field.slice(1)];
          const hit=lexicon.find(name=>starts(ts.slice(index),name.toLowerCase()));
          if(!hit)return null;
          fields.push(hit);index+=hit.split(' ').length;continue;
        }
        if(key(ts[index++])!==field)return null;
      }
      return index===ts.length?fields:null;
    }
    // Predicates licensed for an explicit subject or a typed discourse
    // referent. In particular a sketched explanation never generates a
    // replacement mathematical premise.
    function analysisClaim(ts){
      const match=pattern=>slots(ts,pattern);
      const ref=(role,type,part)=>api.hole?.(role,type,part,part[0]?.start);
      let m;
      if((m=match('the assumed solution @ is :property')))
        return N('SolutionProperty',[term(m[0],'function')],{predicate:predicates[m[1]]});
      if((m=match('@ is :property on its domain'))){
        const f=term(m[0],'function');
        return N('OnDomain',[f,N('Domain',[f],{type:'Set Unknown'})],{predicate:predicates[m[1]]});
      }
      if((m=match('the integrand is :property')))
        return N(predicates[m[0]],[ref('integrand','Real → Real',ts.slice(0,2))]);
      if((m=match('the :quantity is :property')))
        return N(predicates[m[1]],[ref(m[0],'Real',ts.slice(0,2))]);
      if((m=match('the absolute difference is :property on the compact interval @'))){
        const interval=term(m[1],'set');
        if(interval.kind!=='Interval')return err(m[1],'Expected an interval.');
        return N('OnCompactInterval',[ref('absoluteDifference','Real → Real',ts.slice(0,3)),interval],{predicate:predicates[m[0]]});
      }
      if((m=match('@ is compact by closedness and boundedness of the intervals'))){
        const product=term(m[0],'set');
        if(product.kind!=='Binary'||product.op!=='×')return err(m[0],'Expected a product of intervals.');
        return N('From',[N('ClosedBoundedFactors',product.args),N('Compact',[product])]);
      }
      if((m=match('@ contains distinct values @'))){
        const scope=term(m[0],'set'), pair=term(m[1]);
        if(pair.kind!=='Sequence'||pair.args.length!==2||pair.args.some(isProp))
          return err(m[1],'Expected a pair of values.');
        return N('ContainsDistinct',[scope,pair]);
      }
      if((m=match('both :stage coordinates are interior points')))
        return N('InteriorPoints',[ref(m[0]+'Coordinates','Real × Real',ts.slice(0,3))],{count:2});
      if((m=match('@ is :property with its sole value @ in @'))){
        const f=term(m[0],'function'),y=term(m[2]),domain=term(m[3],'set');
        return N('And',[N(predicates[m[1]],[f]),N('ConstantValue',[f,y]),N('Member',[y,domain])]);
      }
      if((m=match('the denominator exceeds the :sign numerator by @'))){
        const delta=proposition(m[1]);
        if(delta.kind!=='Relation'||delta.op!=='>'||delta.args[1].value!=='0')
          return err(m[1],'Expected a positive difference of the form d > 0.');
        const den=ref('denominator','Real',ts.slice(0,2)),num=ref('numerator','Real',ts.slice(3,6));
        return N('ExceedsBy',[den,N('Sign',[num],{sign:m[0]}),delta]);
      }
      if(match('the integration endpoints coincide'))
        return N('CoincidentEndpoints',[ref('integrationEndpoints','Real × Real',ts.slice(0,3))]);
      if((m=match('the integral equals :normalization')))
        return N('Eq',[ref('integral','Real',ts.slice(0,2)),N('Number',[],{type:'Real',value:m[0]==='zero'?'0':'1'})]);
      return null;
    }
    function prose(ts,sub){
      const match=pattern=>slots(ts,pattern);
      const ref=(role,type,part)=>api.hole?.(role,type,part,part[0]?.start);
      const describe=(kind,args,attrs={})=>N(kind,args,{type:'Explanation',...attrs});
      let m;
      // Strategies are modal. An intended result is not asserted or assumed.
      if(starts(ts,'the idea of our proof is that we try to')||starts(ts,'we try to')){
        const content=ts.slice(key(ts[0])==='we'?3:10);
        return describe('Strategy',[sub(content)]);
      }
      if(starts(ts,'we hope that')){
        const body=ts.slice(key(ts[3]||ts[0])==='ultimately'?4:3);
        return describe('Hope',[sub(body)],{eventual:body.length===ts.length-4});
      }
      if((m=match(':action approximations to a solution into the :side side of # to get :improvement approximations on the :side side of #'))){
        const [action,from,equation,quality,to,result]=m;
        return describe('ImproveApproximation',[
          N('EquationSide',[equation],{side:from}),N('EquationSide',[result],{side:to})
        ],{action,quality,object:'solution'});
      }
      if((m=match('the :reference converges and solves # and :connector #'))||
         (m=match('the :reference converges and solves #'))){
        const subject=ref(m[0],'Unknown',ts.slice(0,2));
        const first=N('Solves',[subject,m[1]]);
        return N('And',[N('Converges',[subject]),m[3]?N('Then',[first,N('Solves',[subject,m[3]])]):first]);
      }
      if((m=match('call the following technique :method iteration')))
        return describe('NameTechnique',[N('Iteration',[],{name:m[0]})],{direction:'following'});
      if((m=match('call the individual :object @ the :method iterates')))
        return describe('NameIterates',[term(m[1])],{sort:m[0],method:m[2]});
      // Calculus, changes of variables and the use of an initial value.
      if((m=match('integrating the derivative from @ to @ gives @ and :connector accounts for the :stage term @'))){
        const evaluation=N('EvaluateDerivativeIntegral',[ref('derivative','Real → Real',ts.slice(1,3)),
          term(m[0],'number'),term(m[1],'number'),term(m[2],'number')]);
        return describe('AccountsFor',[evaluation,term(m[5],'number')],{stage:m[4]});
      }
      if((m=match('set @ and use the :side side @ so that the :stage :point becomes :normalization'))){
        return N('ChangeVariable',[equation(m[0]),equation(m[2]),N('Normalize',[],{
          stage:m[3],quantity:m[4],value:m[5]==='zero'?0:1})],{side:m[1]});
      }
      if((m=match('the :transform preserves the :axis lipschitz bound and has inverse @'))){
        return N('PreservesLipschitz',[ref(m[0],'Unknown',ts.slice(0,2)),N('InverseRule',[equation(m[2])])],{coordinate:m[1]});
      }
      if((m=match('integrate the equation for @ with the same :stage value to :verb @')))
        return N('IntegrateSolution',[term(m[0],'function'),ref(m[1]+'Value','Real',ts.slice(6,10)),equation(m[3])]);
      if((m=match('compose the :property :noun @ with the :property :noun @'))){
        const f=term(m[2],'function'),g=term(m[5],'function');
        return N('Compose',[f,g],{innerProperty:m[0],outerProperty:m[3],innerKind:m[1],outerKind:m[4]});
      }
      if((m=match('reverse the integration limits to change the sign while retaining the absolute :bound @')))
        return N('ReverseLimits',[ref('integral','Real',ts.slice(2,4)),term(m[1],'number')],{negate:true,preserve:'absoluteBound'});
      if((m=match('apply the same lipschitz :bound to @ and @ since both take values in @'))){
        const f=term(m[1],'function'),g=term(m[2],'function'),range=term(m[3],'set');
        return N('From',[N('And',[N('TakesValuesIn',[f,range]),N('TakesValuesIn',[g,range])]),
          N('Apply',[N('Method',[],{name:'LipschitzBound',type:'Method'}),f,g])]);
      }
      if((m=match('apply the lipschitz :bound to this pair to :verb @')))
        return N('Apply',[N('Method',[],{name:'LipschitzBound',type:'Method'}),
          ref('pair','Unknown × Unknown',ts.slice(5,7)),proposition(m[2])]);
      // Local estimates. A comparison is always parsed as a proposition;
      // a scalar magnitude and a member of its domain are term slots.
      if((m=match('choose a common @ as the :quantity of two :sign admissible radii'))){
        const radii=ref('admissibleRadii','Real × Real',ts.slice(-4));
        return N('Choose',[binder([m[0]]),N('Extremum',[radii],{operation:m[1],property:m[2],count:2})]);
      }
      if((m=match('the two entries are :sign by @ , @ and @ , and :connector @'))){
        const reasons=N('And',[proposition(m[1]),proposition(m[2]),proposition(m[3])]);
        const entries=ref('entries','Real × Real',ts.slice(0,3));
        return N('Then',[N('From',[reasons,N('EachHasSign',[entries],{sign:m[0]})]),proposition(m[5])]);
      }
      if((m=match('cancel the two terms @ and note that the integrand :bound is independent of @'))){
        const estimate=ref('integrandBound','Real',ts.slice(8,11));
        return N('Then',[N('CancelPair',[term(m[0],'number')]),N('IndependentOf',[estimate,term(m[2])])]);
      }
      if((m=match('interchanging @ and @ preserves the :invariant of the difference by invariance under negation'))){
        const a=term(m[0],'integer'),b=term(m[1],'integer');
        return N('From',[N('InvariantUnderNegation',[],{quantity:m[2]}),
          N('SwapPreserves',[a,b,ref('difference','Unknown',ts.slice(9,11))],{quantity:m[2]})]);
      }
      if((m=match('each step :delta both indices by :step and contributes the factor @ , making the :coord index :normalization after @ steps'))){
        return N('IterationEstimate',[N('PerStep',[term(m[2],'number')],{
          indexDelta:(m[0]==='raises'?1:-1)*(m[1]==='one'?1:2),indices:2}),
          N('IndexAfter',[term(m[5],'integer')],{coordinate:m[3],value:m[4]==='zero'?0:1})]);
      }
      if((m=match('use the :size index as exponent to :verb @')))
        return N('PowerEstimate',[ref('indexPair','Nat × Nat',ts.slice(1,4)),proposition(m[2])],{index:m[0]});
      if((m=match('rewrite the :bound as @ , where the first factor is :sign and the second is :sign'))){
        const p=proposition(m[1]),lhs=p.args?.[0];
        if(p.kind!=='Relation'||!['<','≤','>','≥'].includes(p.op)||lhs.kind!=='Binary'||!['*','·'].includes(lhs.op))
          return err(m[1],'Expected an inequality with two factors on its left side.');
        return N('RewriteWithSigns',[p,N('Sign',[lhs.args[0]],{sign:m[2]}),N('Sign',[lhs.args[1]],{sign:m[3]})]);
      }
      // Restrictions of convergence and uniform bounds.
      if((m=match('at each fixed @ use :mode convergence from :mode convergence and the fact that @ is closed under limits of convergent sequences'))){
        return N('Forall',[binder([m[0]]),N('Use',[N('ConvergenceImplication',[],{from:m[2],to:m[1]}),
          N('SequentiallyClosed',[term(m[3],'set')])])]);
      }
      if((m=match('the :bound @ tends to :normalization independently of @ , giving one cutoff for all points'))){
        const limit=N('Converges',[term(m[1],'number'),N('Number',[],{value:m[2]==='zero'?'0':'1',type:'Real'})]);
        return N('Then',[N('IndependentOf',[limit,term(m[3])]),N('UniformCutoff',[])]);
      }
      if((m=match('for either endpoint order the subinterval lies in @ , so it inherits the :mode error bound'))){
        const subinterval=ref('subinterval','Set Real',ts.slice(4,6));
        return N('Restriction',[N('Subset',[subinterval,term(m[0],'set')]),N('InheritErrorBound',[subinterval],{mode:m[1]})],{endpointOrder:'either'});
      }
      if((m=match('for the :stage equality , use that @ has the same limit as @')))
        return N('Use',[N('SameLimit',[term(m[1]),term(m[2])])],{stage:m[0]});
      if((m=match(':verb @ , giving the range condition for the :stage iterate'))){
        const relation=proposition(m[1]);
        if(!['Chain','Relation'].includes(relation.kind))return err(m[1],'A range estimate needs a comparison.');
        return N('Provides',[relation,N('RangeCondition',[],{stage:m[2]})]);
      }
      if((m=match('@ is :property , meeting the hypothesis for differentiating the integral')))
        return N('Provides',[predicate(m[0],predicates[m[1]]),N('DifferentiationHypothesis',[])]);
      return null;
    }
    function op(ts,depth=0){
      if(!ts.length||depth>20)return null;
      const str=surface(ts), sub=part=>op(part,depth+1);
      const first=key(ts[0]);
      const narrative=prose(ts,sub);
      if(narrative)return narrative;
      const uses=seek(ts,'to choose',1);
      if(first==='use' && uses>1){
        const method=reason(ts.slice(1,uses));if(!method)return null;
        return N('Apply',[method,sub(ts.slice(uses+1))]);
      }
      // Discourse connectives modify the operation, not the proposition.
      for(const p of ['without loss of generality','in the other case','in the first case','in this case',
        'for the remaining case','for the bounded case','for the induction step','for the inductive step',
        'for the upper bound','for surjectivity','in particular','or equivalently','as before',
        'first','for the recursion','furthermore','therefore','thus','hence','clearly','finally','now','next','again','then','and','but']){
        const n=starts(ts,p);if(!n)continue;
        const rest=ts.slice(n+(ts[n]?.value===','?1:0));
        const result=sub(rest);
        if(!result)return null;
        return N('Discourse',[result],{marker:p});
      }
      // Parenthesized prompts remain editorial, never new premises.
      for(const suffix of ['( exercise below )','( left as an exercise )','( why ? )']){
        const n=suffix.split(' ').length;
        if(surface(ts.slice(-n))===suffix){
          const inner=sub(ts.slice(0,-n));if(!inner)return null;
          api.hint(ts.slice(-n),'suffix');
          return inner;
        }
      }
      if(str==='let @ and @ be their interiors'){
        const a=term(ts[1],'set'),b=term(ts[3],'set');
        if(a.kind!=='Interior'||b.kind!=='Interior')return err(ts[1],'Expected interior expressions.');
        if(!api.hole)return null;
        return N('NameInteriors',[a,b,api.hole('sourceSets','Set Real',ts.slice(5,6))]);
      }
      if(starts(ts,'that is ,'))return N('Elaborate',[sub(ts.slice(3))]);
      if(str==='where @ is the uniform norm , that is , the supremum of @ for @')
        return N('UniformNormDefinition',[term(ts[1],'number'),term(ts[13],'number'),binder([ts[15]])]);
      if(str==='integrate the equation @ , @')
        return N('Integrate',[equation(ts[3]),equation(ts[5])],{roles:['equation','initialValue']});
      if(/^write \( \d+(?:\.\d+)* \) as the (integral|differential) equation @$/.test(str))
        return N('Reformulate',[equation(ts.at(-1))],{equation:ts[2].value,form:key(ts.at(-3))});
      if(str==='define @ using @ and so on'){
        const target=term(ts[1]),source=term(ts[3]);
        if(target.kind!=='Index'||source.kind!=='Index')return err(ts[1],'Expected indexed terms of a sequence.');
        return N('Iterate',[target,source]);
      }
      if(str==='we have inductively defined a sequence @ of continuous functions')
        return N('SequenceConstruction',[term(ts[6])],{method:'induction',property:'Continuous'});
      if(str==='the integer @ witnesses that @ is even'||str==='the integer @ witnesses that @ is odd')
        return N('ParityWitness',[term(ts[2],'integer'),term(ts[5],'integer')],{parity:key(ts[7])});
      if(str==='we may cancel it')return null; // No license without a divisor and an equation.
      if(str==='since @ is nonzero and divides both sides of @ , we may cancel it')
        return N('CancelCommonFactor',[term(ts[1],'number'),equation(ts[9])],{requiresNonzero:true});
      if(str==='@ , and therefore @'||str==='@ , and hence @')
        return N('Then',[proposition(ts[0]),proposition(ts[4])]);
      if(str==='@ would contradict the minimality of @')
        return N('Contradicts',[proposition(ts[0]),N('Minimal',[term(ts[6])])]);
      if(str.endsWith(' , a contradiction')){
        const proof=sub(ts.slice(0,-3));
        return N('Contradiction',[proof]);
      }
      if(str==='this is a contradiction'||str==='a contradiction follows')return N('Contradiction',[]);
      if(str==='it remains to show uniqueness')return N('Goal',[N('Uniqueness',[])]);
      if(str==='@ contradicts @')return N('Contradicts',[proposition(ts[0]),proposition(ts[2])]);
      if(str==='the common factor @ contradicts the choice of a reduced fraction')
        return N('Contradicts',[N('CommonFactor',[term(ts[3],'integer')]),N('ReducedFraction',[])]);
      if(/^(?:an|a) (odd|even) integer has (?:an|a) (odd|even) square , so /.test(str))
        return N('From',[N('SquareParityLaw',[],{input:key(ts[1]),output:key(ts[5])}),sub(ts.slice(9))]);
      if(str==='write @ with relatively prime positive integers @ and @'){
        const eq=equation(ts[1]),m=binder([ts[7]]),n=binder([ts[9]]);
        const frac=eq.args[1];
        if(frac.kind!=='Binary'||frac.op!=='/'||frac.args[0].name!==m.name||frac.args[1].name!==n.name||m.name===n.name)
          return err(ts[1],'The numerator and denominator must be the two specified variables in order.');
        return N('ReducedFractionRepresentation',[eq,m,n],{positive:true,coprime:true});
      }
      if(str==='write @')return N('Represent',[equation(ts[1])]);
      if(str==='write @ with @ a positive integer')return N('Represent',[equation(ts[1]),predicate(ts[3],'PositiveInt')]);
      if(starts(ts,'clear the denominator')){
        const square=starts(ts.slice(3),'and square');
        const i=square?5:3;
        if(ts.length===i+3 && (starts(ts.slice(i),'to obtain @')||starts(ts.slice(i),'to get @')))
          return N('Transform',[N('ClearDenominator',[]),...(square?[N('Square',[])]:[]),equation(ts.at(-1))]);
        return null;
      }
      if(str==='for @ , the witness to evenness is the integer @')
        return N('EvenWitness',[term(ts[1],'integer'),term(ts[9],'integer')]);
      if(str==='divide @ by @ to get @ with @'||str==='divide @ by @ to obtain @ with @')
        return N('DivideWithRemainder',[term(ts[1],'integer'),term(ts[3],'integer'),equation(ts[6]),proposition(ts[8])]);
      if(str==='use strong induction'||str==='use induction'||str==='proceed by induction'||str==='proceed by strong induction')
        return N('Induct',[],{strong:str.includes('strong')});
      if(str==='induct on @'||str==='use induction on @'||str==='use strong induction on @'||str==='proceed by induction on @')
        return N('Induct',[term(ts.at(-1))],{strong:str.includes('strong')});
      if(str==='the claim therefore follows by strong induction'||str==='the claim follows by induction')
        return N('FinishInduction',[],{strong:str.includes('strong')});
      if(starts(ts,'conclude by induction that'))return N('InductionConclusion',[claim(ts.slice(4))]);
      if(starts(ts,'assume for contradiction that')||starts(ts,'for a contradiction assume'))
        return N('AssumeContradiction',[claim(ts.slice(4))]);
      if(starts(ts,'suppose we can find a solution @') && ts.length===7)
        return N('Assume',[N('ExistsSolution',[binder([ts[6]])])]);
      if(starts(ts,'there exists')||starts(ts,'there is')||starts(ts,'there exist')){
        const at=seek(ts,'such that',2);
        if(at>=0)return N('Exists',[binder(ts.slice(2,at)),claim(ts.slice(at+2))]);
        return N('ExistentialBinder',[binder(ts.slice(2))]);
      }
      if(starts(ts,'such that'))return N('WitnessProperty',[claim(ts.slice(2))]);
      if(str==='let @ be arbitrary')return N('Fix',[binder([ts[1]])]);
      if(str==='let @ be a real number'||str==='let @ be an integer'||str==='let @ be a positive integer'){
        return N('Fix',[binder([...ts.slice(3),ts[1]])]);
      }
      if(['since','because','from','if','when','given','as'].includes(first)){
        const comma=seek(ts,',',1);
        let at=comma;
        if(at===-1 && ['from','when','given'].includes(first)&&starts(ts.slice(1),'@'))at=2;
        if(at===-1)return null;
        const premise=claim(ts.slice(1,at));if(!premise)return null;
        const rest=ts.slice(at+(comma>=0?1:0));
        if(!rest.length)return ['if','when'].includes(first)?N('Guard',[premise]):null;
        const result=sub(rest);if(!result)return null;
        return N(['if','when'].includes(first)?'Conditional':'From',[premise,result]);
      }
      if(first==='for'){
        const begin=['any','each','every','all'].includes(key(ts[1]||ts[0]))?2:1;
        const i=ts.findIndex((t,k)=>k>=begin&&t.kind==='math');if(i<0)return null;
        const quant=binder(ts.slice(begin,i+1));if(!quant)return null;
        const rest=ts.slice(i+1+(ts[i+1]?.value===','?1:0));
        return rest.length?N('Forall',[quant,sub(rest)]):N('UniversalBinder',[quant]);
      }
      if(['choose','take','select','fix'].includes(first)){
        const kind=first==='fix'?'Fix':'Choose';
        if(str==='fix any positive common divisor @ of @ and @')
          return N('FixCommonDivisor',[binder([ts[5]]),term(ts[7],'integer'),term(ts[9],'integer')],{positive:true});
        if(str==='fix a compact set @ in @')return N('FixIn',[binder(ts.slice(1,5)),term(ts[6])]);
        if(str==='fix an integer @ for this argument')return N('Fix',[binder(ts.slice(1,4))],{scope:'argument'});
        const s=ts.slice(1);
        for(const sep of ['such that','satisfying','with']){
          const i=seek(s,sep,1);if(i<0)continue;
          const b=binder(s.slice(0,i));if(!b)return null;
          return N(kind,[b,claim(s.slice(i+sep.split(' ').length))]);
        }
        if(starts(s,'@ as the least element of @')&&s.length===7)
          return N(kind,[binder([s[0]]),N('LeastElementOf',[term(s[6],'set')])]);
        if(surface(s)==='positive integers @ and @'||surface(s)==='integers @ and @'){
          const i=s.length-3;
          return N(kind,[binder([s[i]]),binder([s[i+2]])],{sort:i===2?'PositiveInt':'Int'});
        }
        const conjunction=seek(s,'and',1);
        if(conjunction>0){
          const left=binder(s.slice(0,conjunction));if(!left)return null;
          const rhs=s.slice(conjunction+1);
          if(starts(rhs,'define'))return N('Then',[N(kind,[left]),sub(rhs)]);
          return N(kind,[left,binder(rhs)]);
        }
        const of=seek(s,'of',1);
        if(of>0 && s[of-1].kind==='math' && of===s.length-2){
          const b=binder(s.slice(0,of));
          if(!b||!['ChartNeighborhood','ConnectedComponent','Subset','Subgraph'].includes(b.sort))return null;
          return N(kind,[b,term(s.at(-1))]);
        }
        return N(kind,[binder(s)]);
      }
      if(['define','set','let'].includes(first)){
        const s=ts.slice(1);
        if(surface(s)==='@ inductively'){
          const a=term(s[0]);if(!['Variable','Index'].includes(a.kind))return err(s[0],'The inductive target must be a name.');
          return N('InductiveDefinition',[a]);
        }
        if(surface(s)==='@ and @')return N('Definitions',[assignment(s[0]),assignment(s[2])]);
        if(surface(s)==='@ with the convention @')return N('WithConvention',[assignment(s[0]),equation(s[4])]);
        if(surface(s)==='@ , which gives @')return N('Then',[assignment(s[0]),N('Assert',[proposition(s[4])])]);
        if(starts(s,'@ for')||starts(s,'@ when')){
          const at=['each','every','all'].includes(key(s[2]||s[0]))?3:2;
          const bound=key(s[1])==='when'?claim(s.slice(at)):binder(s.slice(at));
          return N(key(s[1])==='when'?'Conditional':'Forall',[bound,assignment(s[0])]);
        }
        if(surface(s)==='@'){
          if(first==='let'){
            const a=math(s[0]);
            if(a.kind==='Declaration'||(a.kind==='Relation'&&a.op==='∈'))return N('Fix',[binder(s)]);
          }
          return assignment(s[0]);
        }
        if(s.at(-1)?.kind==='math'){
          const tail=s.at(-2)?.value==='by'?2:1;
          const sort=dictionary(names,unarticle(s.slice(0,-tail)));
          if(sort)return N('NamedDefinition',[assignment(s.at(-1))],{sort});
        }
        return null;
      }
      if(['assume','suppose'].includes(first)){
        let s=ts.slice(1);
        if(starts(s,'in addition'))s=s.slice(2);
        if(starts(s,'that'))s=s.slice(1);
        if(starts(s,'the bound @')&&s.length===3)return N('Assume',[proposition(s[2])]);
        if(starts(s,'there exists')||starts(s,'there is'))return N('Assume',[sub(s)]);
        return N('Assume',[claim(s)]);
      }
      if(first==='by'){
        for(const p of ['we obtain','we have','obtain','choose','select','infer','deduce']){
          const i=seek(ts,p,2);if(i<0)continue;
          if(!dictionary(techniques,ts.slice(1,i)))continue;
          const inner=sub(ts.slice(i));if(!inner)return null;
          api.hint(ts.slice(0,i),'prefix');
          return inner;
        }
        if(str==='by taking the supremum over @ on the left-hand side we obtain @'){
          const q=binder([ts[5]]);
          return N('SupremumBound',[q,proposition(ts.at(-1))],{side:'left'});
        }
        return null;
      }
      if(first==='apply'||first==='use'){
        for(const p of ['to obtain','to get','to conclude','to deduce','to infer','to show that','to write']){
          const i=seek(ts,p,2);if(i<0)continue;
          const direct=ts.slice(1,i),j=seek(direct,'to',1);
          const method=reason(j<0?direct:direct.slice(0,j));if(!method)return null;
          const arg=j<0?[]:j===direct.length-2?[term(direct.at(-1))]:[null];
          const target=ts.slice(i+p.split(' ').length);
          const asserted=claim(target);
          if(method.kind==='Method' && !arg.length && p==='to show that'){
            if(!direct.some(t=>t.value==='('))api.hint(direct,'method');
            return N('Apply',[asserted],{roles:['conclusion']});
          }
          return N('Apply',[method,...arg,asserted]);
        }
        const to=seek(ts,'to',1);
        if(to>1&&to===ts.length-2)return N('Apply',[reason(ts.slice(1,to)),term(ts.at(-1))]);
        if(first==='use'&&starts(ts.slice(1),'the fact that'))return N('Use',[claim(ts.slice(4))]);
        return null;
      }
      if(str==='substitute @ to obtain @'||str==='substitute @ to get @')
        return N('Substitute',[equation(ts[1]),math(ts[4])]);
      if(str==='substitute @ and @')return N('Substitute',[equation(ts[1]),equation(ts[3])]);
      if(starts(ts,'we aim to show that')||starts(ts,'we need to show that'))
        return N('Goal',[claim(ts.slice(5))]);
      if(starts(ts,'to show that')||starts(ts,'we must now show that'))
        return N('Goal',[claim(ts.slice(first==='to'?3:5))]);
      if(str==='bound the absolute difference by @')
        return N('BoundDifference',[proposition(ts.at(-1))]);
      if(str==='compute for @')return N('ComputeFor',[binder([ts[2]])]);
      if(str==='taking the supremum on the left-hand side gives @')
        return N('SupremumBound',[proposition(ts.at(-1))],{side:'left'});
      if(str==='this is possible only if @')return N('NecessaryCondition',[proposition(ts.at(-1))]);
      if(starts(ts,'we have the following bound'))return N('AssertBound',[claim(ts.slice(5))]);
      if(starts(ts,'conclude that')||starts(ts,'we conclude that'))
        return N('Conclude',[claim(ts.slice(first==='we'?3:2))]);
      const gives=seek(ts,'gives',1);
      if(gives>0)return N('Apply',[reason(ts.slice(0,gives)),claim(ts.slice(gives+1))]);
      for(const marker of ['since','because']){
        const i=seek(ts,marker,1);
        if(i>0)return N('From',[claim(ts.slice(i+1)),sub(ts.slice(0,i))]);
      }
      const by=seek(ts,'by',1);
      if(by>0&&dictionary(techniques,ts.slice(by+1))){
        const a=sub(ts.slice(0,by));if(!a)return null;
        if(api.hint)api.hint(ts.slice(by),'suffix');
        return a;
      }
      return N('Assert',[consequence(ts)]);
    }
    const clean=t=>t.at(-1)?.value===','?t.slice(0,-1):t;
    const prefix=key(tokens[0]);
    const ts=['if','when','for'].includes(prefix)?tokens:clean(tokens);
    return op(ts);
  }
  return Object.freeze({parse});
})();
if(typeof module!=='undefined'&&module.exports)module.exports=ProofDomain;
