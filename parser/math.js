/* A deliberately small mathematical language. Input is TeX between dollar
   delimiters. All spans are half-open UTF-16 offsets into the original input. */
const ProofMath = (() => {
  'use strict';
  const aliases = {
    le:'≤', leq:'≤', ge:'≥', geq:'≥', ne:'≠', neq:'≠', in:'∈', notin:'∉',
    subset:'⊂', subseteq:'⊆', supset:'⊃', supseteq:'⊇', cup:'∪', cap:'∩',
    setminus:'∖', times:'×', cdot:'·', div:'/', colon:':', coloneqq:'≔',
    to:'→', rightarrow:'→', mapsto:'↦', iff:'↔', implies:'⇒', land:'∧',
    lor:'∨', wedge:'∧', vee:'∨', neg:'¬', forall:'∀', exists:'∃',
    approx:'≈', sim:'∼', equiv:'≡', cong:'≅', mid:'∣', nmid:'∤', circ:'∘',
    emptyset:'∅', varnothing:'∅', infty:'∞', ldots:'…', cdots:'…', dots:'…',
    lvert:'⎸', rvert:'⎹', vert:'|', lVert:'⟪', rVert:'⟫', Vert:'‖',
    lceil:'⌈', rceil:'⌉', lfloor:'⌊', rfloor:'⌋', langle:'⟨', rangle:'⟩',
    '{':'⦃','}':'⦄','|':'‖', bmod:'mod', pm:'±', tfrac:'frac', dfrac:'frac',
    longrightarrow:'→', hookrightarrow:'↪', downarrow:'↓', uparrow:'↑',
    ll:'≪',gg:'≫',oplus:'⊕',otimes:'⊗',perp:'⊥',frown:'⌢',smile:'⌣',leftarrow:'←',pmod:'pmod',
  };
  const names = s => new Set(s.split(' '));
  const spaces = names('left right big bigl bigr Big Bigl Bigr biggl biggr Biggl Biggr quad qquad , ! ; : thinspace');
  const greek = names('alpha beta gamma delta epsilon varepsilon zeta eta theta vartheta iota kappa lambda mu nu xi pi varpi rho varrho sigma varsigma tau upsilon phi varphi chi psi omega Gamma Delta Theta Lambda Xi Pi Sigma Upsilon Phi Psi Omega ell partial nabla');
  const funcs = names('gcd log ln exp sin cos tan max min sup inf Pr dim ker det deg');
  const commands = names('frac binom sqrt mathbb mathcal mathbf mathrm operatorname overline bar widehat widetilde hat tilde sum prod int lim limsup liminf bigcup bigcap bigoplus');
  const comparisons = names('= ≠ ≤ ≥ < > ≈ ∼ ≡ ≅ ∈ ∉ ⊆ ⊂ ⊇ ⊃ ∣ ∤ ≪ ≫ ⊥ ↓ ↑');
  const powers = new Map();
  for (const [rank,ops] of [
    [2,': ≔ ↦'], [3,'→ ↔ ⇒ ↪ ←'], [4,'∨'], [5,'∧'], [7,[...comparisons].join(' ')],
    [9,'∪ ∖ ⊕'], [10,'∩'], [11,'+ - ±'], [13,'* · × / mod ⊗ ∘ ⌢ ⌣']
  ]) for(const op of ops.split(' ')) powers.set(op,rank);
  const numberTypes = ['Nat','Int','Rat','Real','Complex'];
  const scalarSet = {R:'Real',N:'Nat',Z:'Int',Q:'Rat',C:'Complex'};
  const unknown = 'Unknown';
  const aliasesOfTypes = new Map([
    ['PositiveInt','Int'], ['PositiveReal','Real'], ['Rational','Rat'],
    ['Set','Set Unknown'], ['Subset','Set Unknown'], ['CompactSet','Set Unknown'],
    ['MeasurableSet','Set Unknown'], ['Map','Unknown → Unknown'],
    ['Function','Unknown → Unknown'], ['ContinuousFunction','Unknown → Unknown'],
    ['MeasurableFunction','Unknown → Unknown']
  ]);
  const numeric = t => numberTypes.includes(t);
  const setOf = t => t.startsWith('Set ') ? t.slice(4) : unknown;
  const isFunction = t => t.includes(' → ');
  const known = t => t !== unknown;
  const fits = (a,b) => !known(a) || !known(b) || a===b ||
    (numeric(a) && numeric(b) && numberTypes.indexOf(a)<=numberTypes.indexOf(b)) ||
    (a.startsWith('Set ') && b.startsWith('Set ') && fits(setOf(a),setOf(b))) ||
    (a.includes(' × ') && b.includes(' × ') && a.split(' × ').length===b.split(' × ').length &&
      a.split(' × ').every((t,i)=>fits(t,b.split(' × ')[i]))) ||
    (isFunction(a) && isFunction(b) && a.split(' → ').length===b.split(' → ').length &&
      a.split(' → ').every((t,i)=>t===unknown||b.split(' → ')[i]===unknown||t===b.split(' → ')[i]));
  function fail(code,message,offset) {
    throw Object.assign(new Error(message), {code,offset});
  }
  function lex(tex,offset,env) {
    const out=[];
    const re=/\s+|\\(?:[a-zA-Z]+|[^\n])|(?:\d+\.\d+|\d+)|:=|<=|>=|!=|->|[\s\S]/gu;
    const multi = Object.keys(env).filter(k=>/^[A-Za-z]{2,}$/.test(k)).sort((a,b)=>b.length-a.length);
    let match;
    while ((match=re.exec(tex))) {
      let raw=match[0],value=raw,tag='symbol';
      const start=offset+match.index;
      if(/^\s+$/.test(raw)) continue;
      if(raw.startsWith('\\')) {
        const cmd=raw.slice(1);
        if(spaces.has(cmd)||cmd===' ') continue;
        if(cmd==='tag'){
          const tagMatch=/^\s*\{(\d+(?:\.\d+)*)\}/.exec(tex.slice(re.lastIndex));
          if(!tagMatch||out.length)fail('SYNTAX','Expected an initial numeric equation tag',start);
          re.lastIndex+=tagMatch[0].length;
          out.push({value:tagMatch[1],tag:'label',start,end:offset+re.lastIndex});
          continue;
        }
        if(cmd==='text'){
          const phrase=/^\{\s*(and|or|for all|for every)\s*\}/.exec(tex.slice(re.lastIndex));
          if(!phrase)fail('UNSUPPORTED','Unrecognized mathematical connective',start);
          re.lastIndex+=phrase[0].length;
          const connective=phrase[1]==='and'?'∧':phrase[1]==='or'?'∨':'where-all';
          out.push({value:connective,tag:'symbol',start,end:offset+re.lastIndex});
          continue;
        }
        if(Object.hasOwn(aliases,cmd)) value=aliases[cmd];
        else if(greek.has(cmd)) tag='id';
        else if(funcs.has(cmd)) {tag='func';value=cmd;}
        else if(commands.has(cmd)) {tag='cmd';value=cmd;}
        else fail('UNSUPPORTED','Unsupported math command '+raw,start);
      } else if(/^\d/.test(raw)) tag='num';
      else if(/^\p{L}$/u.test(raw) && !'ℝℤℕℚℂ'.includes(raw)) {
        const key=multi.find(k=>tex.startsWith(k,match.index) && !/[a-zA-Z]/.test(tex[match.index+k.length]||''));
        if(key) {value=key;re.lastIndex=match.index+key.length;}
        tag='id';
      } else {
        value=({':=':'≔','<=':'≤','>=':'≥','!=':'≠','->':'→','−':'-'})[raw]||raw;
        if(!'0123456789+-*/=<>^_()[]{}|,:.!\'ℝℤℕℚℂ≤≥≠∈∉⊆⊂⊇⊃∪∩∖×·≔→↦↔⇒∧∨¬∀∃≈∼≡≅∣∤∘∅∞…‖⌈⌉⌊⌋⟨⟩±√'.includes(value))
          fail('SYNTAX','Unexpected math character '+raw,start);
        if(value==='√'){value='sqrt';tag='cmd';}
      }
      out.push({value,tag,start,end:offset+re.lastIndex});
    }
    out.push({value:'',tag:'end',start:offset+tex.length,end:offset+tex.length});
    return out;
  }

  function parse(tex,env={},offset=0) {
    if(typeof tex!=='string') fail('SYNTAX','Expected TeX source',offset);
    const ts=lex(tex,offset,env);
    const label=ts[0].tag==='label'?ts.shift():null;
    // A period or a space-separated final comma can punctuate a display.
    const last=ts.at(-2);
    const punctuation=last&&(last.value==='.'||(last.value===','&&ts.length>2&&last.start>ts.at(-3).end))
      ?ts.splice(-2,1)[0]:null;
    const types=Object.create(null);
    for(const [name,type] of Object.entries(env)) {
      if(typeof type!=='string') fail('TYPE','Expected a type name for '+name,offset);
      const canonical=type.trim().replace(/\s*(?:→|->)\s*/g,' → ');
      types[name]=aliasesOfTypes.get(canonical)??canonical;
    }
    let pos=0,depth=0,argDepth=0;
    const delimiters=[];
    const within=(delim,fn)=>{
      delimiters.push(delim);
      const result=fn();
      delimiters.pop();
      return result;
    };
    const peek=()=>ts[pos], at=v=>peek().value===v;
    const take=()=>ts[pos++];
    const node=(kind,type,start,end,fields={})=>({kind,type,start,end,...fields});
    const expect=v=>{
      if(!at(v)) fail('SYNTAX','Expected '+v+' but found '+(peek().value||'end of formula'),peek().start);
      return take();
    };
    const check=(test,msg,x)=>{if(!test) fail('TYPE',msg,x.start);};
    const scalar=x=>check(!known(x.type)||numeric(x.type),'Expected a number, got '+x.type,x);
    const prop=x=>check(fits(x.type,'Prop'),'Expected a proposition, got '+x.type,x);
    const collection=x=>check(!known(x.type)||x.type.startsWith('Set '),'Expected a set, got '+x.type,x);
    const compatible=(x,y)=>check(fits(x.type,y.type)||fits(y.type,x.type),'Incompatible types '+x.type+' and '+y.type,y);
    const promote=(a,b)=>numeric(a)&&numeric(b)?numberTypes[Math.max(numberTypes.indexOf(a),numberTypes.indexOf(b))]:unknown;
    const atomStart=t=>['num','id','cmd','func'].includes(t.tag)||['(','[','{','⦃','⌈','⌊','⟨','⎸','⟪','∅','∞','ℝ','ℕ','ℤ','ℚ','ℂ','…'].includes(t.value);
    const scope=new Map();
    const variable=(name,start,end)=>node('Variable',types[name]??unknown,start,end,
      {name,...(scope.has(name)?{boundBy:scope.get(name)}:{})});
    const setName=(name,element,start,end)=>node('Set','Set '+element,start,end,{name});
    const grouped=(x,t,end)=>node('Group',x.type,t.start,end,{args:[x]});
    function items() {
      const args=[expr()];
      while(at(',')){take();args.push(expr());}
      return args;
    }
    function group(t) {
      const open=t.value;
      if(open==='⦃'&&at('⦄'))return node('Set','Set Unknown',t.start,take().end,{args:[]});
      if(open==='⦃'){
        // A colon or a vertical bar after the first term starts the predicate.
        const first=within('builder',()=>expr(3));
        if(at(':')||at('|')||at('∣')){
          const op=take().value;
          const value=first.kind==='Relation'&&first.op==='∈'?first.args[0]:first;
          const name=value.kind==='Variable'?value.name:undefined,old=types[name];
          if(name)types[name]=value.type;
          const conditions=items();
          conditions.forEach(prop);
          if(name){if(old===undefined)delete types[name];else types[name]=old;}
          const end=expect('⦄').end;
          return node('SetBuilder','Set '+value.type,t.start,end,{op,name,args:[first,...conditions]});
        }
        const args=[first];
        while(at(',')){take();args.push(expr());}
        const end=expect('⦄').end;
        for(const x of args.slice(1)) compatible(args[0],x);
        const element=args.reduce((a,b)=>numeric(a)&&numeric(b.type)?promote(a,b.type):a===b.type?a:unknown,args[0].type);
        return node('Set','Set '+element,t.start,end,{args});
      }
      const args=within(open,items);
      const close=peek();
      if((open==='('||open==='[')&&args.length===2&&(at(')')||at(']'))) {
        take();
        if(open==='('&&close.value===')'&&(['∈','∉','↦','≔'].includes(peek().value)||args.some(x=>x.type==='Prop'||x.type.startsWith('Set ')))) {
          return node('Tuple',args.map(x=>x.type).join(' × '),t.start,close.end,{args});
        }
        args.forEach(scalar);
        return node('Interval','Set Real',t.start,close.end,{leftClosed:open==='[',rightClosed:close.value===']',args});
      }
      expect({'(':')','[':']','{':'}','⦃':'⦄','⟨':'⟩'}[open]);
      if(open==='⟨'&&args.length===2)return node('InnerProduct',unknown,t.start,close.end,{args});
      if(args.length===1 && open!=='⟨') return grouped(args[0],t,close.end);
      return node('Tuple',args.map(x=>x.type).join(' × '),t.start,close.end,{args});
    }
    function arg() {
      if(at('{')) return group(take());
      if(!atomStart(peek()))fail('SYNTAX','Expected a math argument',peek().start);
      // TeX takes one unbraced digit, even in e.g. \frac12 or x^23.
      const t=peek();
      if(t.tag==='num'&&t.value.length>1&&!t.value.includes('.')){
        ts.splice(pos,1,{...t,value:t.value[0],end:t.start+1},{...t,value:t.value.slice(1),start:t.start+1});
      }
      if(++argDepth>128)fail('LIMIT','Math argument nested too deeply',t.start);
      const result=prefix();
      argDepth--;
      return result;
    }
    function call(callee) {
      expect('(');
      const args=within('(',items),end=expect(')').end;
      let type=callee.type;
      if(callee.kind==='Operator'){
        type=callee.name==='gcd'?'Nat':unknown;
        if(callee.name==='gcd') args.forEach(scalar);
      } else if(known(type)) {
        check(isFunction(type),'Cannot call a value of type '+type,callee);
        const parts=type.split(' → ');
        if(args.length===1 && args[0].type.startsWith('Set ') && !parts[0].startsWith('Set ') &&
            ['⊂','⊆','⊇','⊃'].includes(peek().value)){
          check(fits(setOf(args[0].type),parts[0]),'Wrong domain for the direct image',args[0]);
          return node('Image','Set '+parts.slice(1).join(' → '),callee.start,end,{callee,args});
        }
        if(parts[0].includes(' × ') && args.length>1)parts.splice(0,1,...parts[0].split(' × '));
        for(const a of args) {
          check(parts.length>1,'Too many arguments',a);
          const input=parts.shift();
          check(fits(a.type,input),'Expected '+input+', got '+a.type,a);
          if(a.kind==='Variable'&&!known(a.type)) a.type=input;
        }
        type=parts.join(' → ');
      }
      return node('Call',type,callee.start,end,{callee,args});
    }
    // Integral limits are in the outer scope. Only the integrand sees the
    // differential's binder. Keep the token itself so its span is recoverable.
    const differentialStops=new Set();
    function integral(t,bounds){
      if(bounds.upper&&!bounds.lower)fail('SYNTAX','Missing lower integration limit',bounds.upper.start);
      if(bounds.upper){scalar(bounds.lower);scalar(bounds.upper);}
      if(bounds.lower&&!bounds.upper&&numeric(bounds.lower.type))
        fail('SYNTAX','Missing upper integration limit',bounds.lower.end);
      let stop,depth=0,variableToken,measure;
      for(let j=pos;j<ts.length;j++){
        const a=ts[j],v=a.value;
        if(!depth&&(comparisons.has(v)||v==='int'||v===','||v==='⎹'||v==='⟫'||!v)) break;
        if(['(','[','{','⦃','⎸','⟪'].includes(v)){depth++;continue;}
        if([')',']','}','⦄','⎹','⟫'].includes(v)){if(--depth<0)break;continue;}
        if(depth)continue;
        let k=j;
        if(v==='mathrm'&&ts[k+1]?.value==='{'&&ts[k+2]?.value==='d'&&ts[k+3]?.value==='}')k+=4;
        else if(v==='d')k++;
        else continue;
        if(ts[k]?.tag!=='id')continue;
        const id=ts[k];
        if(ts[k+1]?.value==='('&&ts[k+2]?.tag==='id'&&ts[k+3]?.value===')'){
          measure=id;variableToken=ts[k+2];
        } else if(!bounds.upper&&['\\mu','\\nu','\\rho','\\lambda'].includes(id.value)){
          measure=id;
        } else variableToken=id;
        stop=a;break;
      }
      if(!stop)fail('SYNTAX','An integral requires an explicit differential such as dt',peek().start);
      if(stop===peek())fail('SYNTAX','Missing integrand',stop.start);
      const name=variableToken?.value,old=types[name];
      if(name)types[name]='Real';
      differentialStops.add(stop);
      const body=expr();
      differentialStops.delete(stop);
      if(name){if(old===undefined)delete types[name];else types[name]=old;}
      if(peek()!==stop)fail('SYNTAX','Malformed integrand before the differential',peek().start);
      scalar(body);
      const binding=variableToken&&node('Variable','Real',variableToken.start,variableToken.end,{name});
      const annotate=x=>{
        if(x.kind==='Variable'&&x.name===name)x.boundBy=binding.start;
        if(x.lower)annotate(x.lower);
        if(x.upper)annotate(x.upper);
        if(x.callee)annotate(x.callee);
        if(!(['Lambda','Quantifier','Integral'].includes(x.kind)&&x.name===name))
          (x.args||[]).forEach(annotate);
      };
      if(binding)annotate(body);
      const measureTerm=measure&&variable(measure.value,measure.start,measure.end);
      const last=measure&&variableToken?ts[ts.indexOf(variableToken)+1]:variableToken||measure;
      pos=ts.indexOf(last)+1;
      const differential=node('Differential',measure?'Measure':'Real',stop.start,last.end,
        {args:[measureTerm,binding].filter(Boolean)});
      return node('Integral','Real',t.start,last.end,{...bounds,...(name?{name,bindingType:'Real'}:{}),
        args:[body,differential]});
    }
    function aggregate(t,bounds) {
      const op=t.value,limit=['lim','limsup','liminf'].includes(op);
      const unwrap=x=>x?.kind==='Group'?x.args[0]:x;
      const clause=unwrap(bounds.lower);
      if(!clause)fail('SYNTAX','A bound variable is required for '+op,t.start);
      const parameter=clause.kind==='Variable'?clause:clause.args?.[0];
      if(parameter?.kind!=='Variable')fail('UNSUPPORTED','Expected a single bound variable',clause.start);
      const name=parameter.name,rule=clause.op;
      let bindingType=unknown,domainKind;
      if(limit){
        if(!['→','↓','↑'].includes(rule)||bounds.upper)fail('SYNTAX','A limit requires a single approach condition',clause.start);
        domainKind='Approach';
        bindingType=clause.args[1].kind==='Infinity'?unknown:'Real';
      }else if(rule==='='){
        if(!bounds.upper)fail('SYNTAX','An inclusive range needs an upper bound',clause.end);
        scalar(clause.args[1]);scalar(bounds.upper);
        bindingType=clause.args[1].type==='Int'?'Int':'Nat';
        domainKind='InclusiveRange';
      }else{
        if(bounds.upper)fail('SYNTAX','Use a lower equality for an inclusive range',bounds.upper.start);
        if(['∈','∉'].includes(rule)){
          domainKind=rule==='∈'?'Membership':'Exclusion';
          bindingType=setOf(clause.args[1].type);
        }else if(['≤','≥','<','>'].includes(rule)){
          domainKind='RestrictedIndex';
          bindingType='Int';
        }else if(clause.kind==='Variable')domainKind='ImplicitIndex';
        else fail('UNSUPPORTED','Unsupported index condition',clause.start);
      }
      parameter.type=bindingType;
      const old=types[name],previous=scope.get(name);
      scope.set(name,parameter.start);
      types[name]=bindingType;
      const body=expr(12);
      if(old===undefined)delete types[name];else types[name]=old;
      if(previous===undefined)scope.delete(name);else scope.set(name,previous);
      if(op==='bigcup'||op==='bigcap')collection(body);
      if(op==='sum'||op==='prod')check(body.type!=='Prop','Cannot aggregate propositions',body);
      return node('Aggregate',body.type,t.start,body.end,{op,name,bindingType,domainKind,...bounds,args:[body]});
    }
    function prefix(){
      const t=peek(),v=t.value;
      if(!v) fail('SYNTAX','Expected a term at end of formula',t.start);
      take();
      if(t.tag==='num')return node('Number',v.includes('.')?'Real':'Nat',t.start,t.end,{value:v});
      if(t.tag==='id')return t.binder?node('Variable',unknown,t.start,t.end,{name:v}):variable(v,t.start,t.end);
      if(t.tag==='func')return node('Operator',unknown,t.start,t.end,{name:v});
      if(['(','[','{','⦃','⟨'].includes(v))return group(t);
      if(['ℝ','ℕ','ℤ','ℚ','ℂ','∅'].includes(v))return setName(v,({ℝ:'Real',ℕ:'Nat',ℤ:'Int',ℚ:'Rat',ℂ:'Complex'})[v]||unknown,t.start,t.end);
      if(v==='∞'||v==='…')return node(v==='∞'?'Infinity':'Ellipsis',unknown,t.start,t.end);
      if(v==='-'||v==='+'||v==='±'||v==='¬'){
        const a=expr(v==='¬'?6:14);
        if(v==='¬')prop(a);else scalar(a);
        return node('Unary',v==='-'&&a.type==='Nat'?'Int':v==='¬'?'Prop':a.type,t.start,a.end,{op:v,args:[a]});
      }
      if(['|','‖','⎸','⟪','⌊','⌈'].includes(v)){
        const close={'|':'|','‖':'‖','⎸':'⎹','⟪':'⟫','⌊':'⌋','⌈':'⌉'}[v];
        const a=within(close,()=>expr()),end=expect(close).end;
        const op={'|':'abs','⎸':'abs','‖':'norm','⟪':'norm','⌊':'floor','⌈':'ceil'}[v];
        if(op==='floor'||op==='ceil') scalar(a);
        check(a.type!=='Prop','Unexpected proposition in '+op,a);
        const card=op==='abs'&&a.type.startsWith('Set ');
        return node('Unary',card?'Nat':op==='floor'||op==='ceil'?'Int':'Real',t.start,end,{op:card?'card':op,args:[a]});
      }
      if(v==='sqrt') {
        const degree=at('[')?group(take()):null;
        if(degree)scalar(degree);
        const a=arg();scalar(a);
        return node('Unary','Real',t.start,a.end,{op:'sqrt',args:degree?[a,degree]:[a]});
      }
      if(v==='frac'||v==='binom') {
        const a=arg(),b=arg();scalar(a);scalar(b);
        return node('Binary',v==='frac'?'Real':'Nat',t.start,b.end,{op:v==='frac'?'/':'binom',args:[a,b]});
      }
      if(v==='mathbb'||v==='mathcal'||v==='mathbf'||v==='mathrm'||v==='operatorname'){
        const brace=at('{');if(brace)take();
        let name='';
        do {
          if(peek().tag!=='id' && peek().tag!=='num')fail('SYNTAX','Expected a name after '+v,peek().start);
          name+=take().value;
        } while(brace&&!at('}'));
        const end=brace?take().end:ts[pos-1].end;
        if(v==='mathbb'&&Object.hasOwn(scalarSet,name))return setName('ℝℕℤℚℂ'['RNZQC'.indexOf(name)],scalarSet[name],t.start,end);
        if(v==='operatorname')return node('Operator',unknown,t.start,end,{name});
        return variable('\\'+v+'{'+name+'}',t.start,end);
      }
      if(['widehat','widetilde','hat','bar','tilde','overline'].includes(v)){
        const a=arg();return node('Accent',unknown,t.start,a.end,{op:v,args:[a]});
      }
      if(['sum','prod','int','lim','limsup','liminf','bigcup','bigcap','bigoplus'].includes(v)){
        const bounds={};
        while(at('_')||at('^')){
          const script=take(),key=script.value==='_'?'lower':'upper';
          if(bounds[key])fail('SYNTAX','Repeated bound',script.start);
          const first=ts[pos+(at('{')?1:0)];
          const target=key==='lower'&&v!=='int'&&first?.tag==='id'?first:null;
          if(target){
            // Only the binder occurrence shadows here. The other occurrences
            // in the bounds (as in i=0,...,i) refer to the outside scope.
            target.binder=true;
          }
          bounds[key]=arg();
        }
        if(v==='int')return integral(t,bounds);
        return aggregate(t,bounds);
      }
      if(v==='∀'||v==='∃'){
        const candidate=peek().value,outer=types[candidate];
        // The binder shadows any homonymous outer variable.
        if(peek().tag==='id'&&ts[pos+1]?.value==='∈')delete types[candidate];
        const binder=expr(6);
        if(binder.kind!=='Variable'&&!(binder.kind==='Relation'&&binder.op==='∈'&&binder.args[0].kind==='Variable'))
          fail('SYNTAX','Expected a variable or a membership binder',binder.start);
        expect(',');
        const variable=binder.kind==='Variable'?binder:binder.args[0],name=variable.name,old=outer;
        const bindingType=binder.kind==='Variable'?variable.type:setOf(binder.args[1].type);
        types[name]=bindingType;
        const body=expr();prop(body);
        if(old===undefined)delete types[name];else types[name]=old;
        return node('Quantifier','Prop',t.start,body.end,{op:v,name,bindingType,args:[binder,body]});
      }
      fail('SYNTAX','Expected a term, got '+v,t.start);
    }
    function relation(left,op,right){
      const prev=left.kind==='Chain'||left.kind==='Relation'?left.args.at(-1):left;
      if(op==='∈'||op==='∉'){
        collection(right);
        const element=setOf(right.type);
        check(fits(prev.type,element),'Expected a member of type '+element+', got '+prev.type,prev);
        if(!known(prev.type))prev.type=element;
        if(!known(right.type))right.type='Set '+prev.type;
      } else if(['⊆','⊂','⊇','⊃'].includes(op)){
        collection(prev);collection(right);compatible(prev,right);
      } else if(['<','>','≤','≥','≪','≫','∣','∤'].includes(op)){
        scalar(prev);scalar(right);
      } else if(op==='='||op==='≠'){
        compatible(prev,right);
      }
      if(prev!==left)return node('Chain','Prop',left.start,right.end,{
        ops:[...(left.ops||[left.op]),op],args:[...left.args,right]
      });
      return node('Relation','Prop',left.start,right.end,{op,args:[left,right]});
    }
    function combine(left,op,right,implicit=false) {
      const args=[left,right],start=left.start,end=right.end;
      if(comparisons.has(op))return relation(left,op,right);
      if(op===':'){
        if(!['Variable','Index'].includes(left.kind)) fail('SYNTAX','A declaration needs a variable',start);
        const domains=right.kind==='Arrow'?right.args.slice():[right];
        let restriction;
        const last=domains.at(-1);
        if(last.kind==='Relation'&&['⊆','⊂'].includes(last.op)){
          restriction=last;
          domains[domains.length-1]=last.args[0];
          if(!known(last.args[0].type))last.args[0].type=last.args[1].type;
        }
        // Within a declaration, × denotes a product of domains even when
        // neither factor has a known element type yet. Preserve the arity.
        const asDomain=x=>{
          if(x.kind==='Binary'&&x.op==='×'){
            x.args.forEach(asDomain);
            x.type='Set '+x.args.map(a=>setOf(a.type)).join(' × ');
          }
          if(!known(x.type))x.type='Set Unknown';
          collection(x);
        };
        domains.forEach(asDomain);
        const bindingType=domains.map(x=>setOf(x.type)).join(' → ');
        check(fits(left.type,bindingType)||left.type===bindingType,'Conflicting declaration of '+left.name,left);
        left.type=bindingType;
        return node('Declaration','Prop',start,end,{name:left.name,bindingType,args:[left,...domains],...(restriction?{restriction}:{})});
      }
      if(op==='≔'||op==='↦'){
        if(!['Variable','Call','Index','Tuple'].includes(left.kind)||(left.kind==='Tuple'&&op!=='↦'))
          fail('SYNTAX','Expected a name or parameters on the left of '+op,start);
        if(op==='↦'){
          if(left.kind==='Call')fail('SYNTAX','Expected a parameter on the left of a lambda',left.start);
          return node('Lambda',left.type+' → '+right.type,start,end,{name:left.name,args});
        }
        if(right.kind==='Definition')fail('AMBIGUOUS','Nested definitions require separate clauses',right.start);
        let bindingType=right.type;
        if(left.kind==='Call'){
          if(!['Variable','Index'].includes(left.callee.kind))fail('SYNTAX','Expected a function name',left.start);
          if(!left.args.every(a=>a.kind==='Variable'||a.kind==='Index')||new Set(left.args.map(a=>a.name)).size!==left.args.length)
            fail('SYNTAX','Definition parameters must be distinct names',left.start);
          // Recover a parameter type imposed by a typed call in the body.
          const infer=x=>{
            if(x.kind==='Variable'&&known(x.type)){
              const formal=left.args.find(a=>a.name===x.name);
              if(formal){check(fits(formal.type,x.type),'Inconsistent parameter type for '+x.name,x);if(!known(formal.type))formal.type=x.type;}
            }
            if(!['Lambda','Quantifier','Definition'].includes(x.kind)) (x.args||[]).forEach(infer);
          };
          infer(right);
          bindingType=[...left.args.map(x=>x.type),right.type].join(' → ');
        }
        check(fits(right.type,left.type),'Definition has incompatible result type',right);
        if(left.kind==='Call') left.callee.type=bindingType;
        if(!known(left.type))left.type=right.type;
        return node('Definition','Prop',start,end,{name:left.callee?.name??left.name,bindingType,args});
      }
      if(op==='→'||op==='↪'||op==='←'){
        if(left.type==='Prop'&&right.type==='Prop')return node('Logical','Prop',start,end,{op,args});
        return node('Arrow',unknown,start,end,{op,args});
      }
      if(['↔','⇒','∧','∨'].includes(op)) {
        prop(left);prop(right);
        return node('Logical','Prop',start,end,{op,args});
      }
      let type=unknown;
      if(['∩','∪','∖'].includes(op)){
        collection(left);collection(right);compatible(left,right);
        type=known(left.type)?left.type:known(right.type)?right.type:'Set Unknown';
      } else if(op==='×'&&(left.type.startsWith('Set ')||right.type.startsWith('Set '))){
        collection(left);collection(right);
        type='Set '+setOf(left.type)+' × '+setOf(right.type);
      } else if(['+','-'].includes(op)&&(isFunction(left.type)||isFunction(right.type))){
        compatible(left,right);
        type=known(left.type)?left.type:right.type;
        const output=type.split(' → ').at(-1);
        check(!known(output)||numeric(output),'Expected numeric function values',left);
      } else if(['+','-','±','*','·','×','/','mod'].includes(op)){
        scalar(left);scalar(right);
        type=op==='/'?'Real':promote(left.type,right.type);
        if(op==='-'&&type==='Nat')type='Int';
      }
      return node('Binary',type,start,end,{op,args,...(implicit?{implicit:true}:{})});
    }
    function expr(min=0){
      if(++depth>128)fail('LIMIT','Math expression nested too deeply',peek().start);
      let left=prefix();
      while(true) {
        const t=peek(),v=t.value;
        if(differentialStops.has(t))break;
        if(v==='('&&(['Variable','Index','Call','Operator','Accent','Prime'].includes(left.kind)||
            (left.kind==='Power'&&(left.args[1].kind==='Symbol'||left.args[0].kind==='Accent'||/^[A-Z]$/.test(left.args[0].name||''))))){
          left=call(left);continue;
        }
        if(v==='_'||v==='^'){
          if(left.kind===(v==='_'?'Index':'Power')||
              (left.kind===(v==='_'?'Power':'Index')&&left.args[0].kind===(v==='_'?'Index':'Power')))fail('AMBIGUOUS','Use braces to disambiguate repeated scripts',t.start);
          take();if(v==='^'&&at('∘')){
            const end=take().end;
            collection(left);
            left=node('Interior',known(left.type)?left.type:'Set Unknown',left.start,end,{args:[left]});
            continue;
          }
          const marker=['*','×','⊕'].includes(peek().value)?take():null;
          const a=marker?node('Symbol',unknown,marker.start,marker.end,{name:marker.value}):arg();
          if(v==='_'){
            const name=tex.slice(left.start-offset,a.end-offset);
            left=node('Index',types[name]??unknown,left.start,a.end,{name,args:[left,a]});
          }else{
            check(left.type!=='Prop'&&a.type!=='Prop','Cannot exponentiate propositions',t);
            if(numeric(left.type))scalar(a);
            left=node('Power',left.type,left.start,a.end,{op:'^',args:[left,a]});
          }
          continue;
        }
        if(v==="'"||v==='!'){
          take();if(v==='!')scalar(left);
          left=node(v==='!'?'Factorial':'Prime',v==='!'?'Nat':unknown,left.start,t.end,{args:[left]});
          continue;
        }
        // Juxtaposition is multiplication except for a named function followed
        // by parentheses, or a built-in operator applied to its next argument.
        if(delimiters.at(-1)==='builder'&&['∣','|'].includes(v))break;
        if(v==='pmod'){
          if(min>7)break;
          take();const modulus=arg();scalar(modulus);
          if(left.op!=='≡')fail('SYNTAX','A modulus requires a congruence',t.start);
          left=node('Congruence','Prop',left.start,modulus.end,{op:'≡',args:[...left.args,modulus]});
          continue;
        }
        const implicit=atomStart(t)||((v==='|'||v==='‖')&&delimiters.at(-1)!==v);
        const prec=implicit?13:powers.get(v);
        if(prec===undefined||prec<min)break;
        if(implicit){
          if(v==='⦃'&&left.kind==='Variable'&&!known(left.type)){
            const set=prefix();
            left=node('Call',unknown,left.start,set.end,{callee:left,args:[set]});continue;
          }
          if(left.kind==='Number'&&t.tag==='num')fail('AMBIGUOUS','Separate numbers with an explicit operator',t.start);
          if(left.kind==='Operator'||(left.kind==='Index'&&left.args[0].kind==='Operator')){
            const a=expr(14);
            left=node('Call',unknown,left.start,a.end,{callee:left,args:[a]});continue;
          }
        } else take();
        const right=expr(prec+(['↦','≔','→','⇒'].includes(v)?0:1));
        left=combine(left,implicit?'*':v,right,implicit);
      }
      depth--;
      return left;
    }
    const parts=items();
    if(at('where-all')){
      take();
      if(parts.length!==1)fail('AMBIGUOUS','Expected a single quantified predicate',parts[0].start);
      const body=parts[0],args=items();
      prop(body);
      // In a list such as y,z ∈ J, x ∈ I each membership terminates a group.
      let pending=[];
      const binders=[];
      for(const entry of args) {
        if(entry.kind==='Variable'){pending.push(entry);continue;}
        if(entry.kind!=='Relation'||entry.op!=='∈'||entry.args[0].kind!=='Variable')
          fail('SYNTAX','Expected a membership binder',entry.start);
        pending.push(entry.args[0]);
        for(const parameter of pending){
          const bindingType=setOf(entry.args[1].type);
          check(fits(parameter.type,bindingType),'Incompatible binder type',parameter);
          if(!known(parameter.type))parameter.type=bindingType;
          binders.push({name:parameter.name,bindingType,start:parameter.start,end:entry.end});
        }
        pending=[];
      }
      if(pending.length)fail('SYNTAX','A quantified variable needs a domain',pending[0].start);
      parts[0]=node('Quantifier','Prop',body.start,args.at(-1).end,{op:'∀',binders,args:[body,...args]});
    }
    if(peek().tag!=='end')fail('SYNTAX','Unexpected '+peek().value,peek().start);
    const result=parts.length===1?parts[0]:node('Sequence',unknown,parts[0].start,parts.at(-1).end,{args:parts});
    if(label){result.label=label.value;result.start=label.start;}
    if(punctuation){result.punctuation=punctuation.value;result.end=punctuation.end;}
    return result;
  }
  return Object.freeze({parse});
})();
if(typeof module!=='undefined'&&module.exports)module.exports=ProofMath;
