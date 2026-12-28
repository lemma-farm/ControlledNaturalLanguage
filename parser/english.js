'use strict';
// Each invocation parses one controlled-English fragment. No IDs or operation annotations are inputs.
const ProofEnglish = (() => {
  const M = typeof module !== 'undefined' ? require('./math.js') : ProofMath;
  const version = '0.2.0';
  const realFunction = 'Real → Real', regionType = 'Set Real';
  const own = (o,k) => Object.prototype.hasOwnProperty.call(o,k);
  function fail(code,message,offset,candidates) {
    throw Object.assign(new Error(message), {code,offset,...(candidates ? {candidates} : {})});
  }
  function lex(text) {
    const tokens = [];
    // Do not normalize the input string itself: public spans are original UTF-16 indices.
    const re = /\s+|\$\$?|\d+(?:\.\d+)*|[\p{L}\p{M}][\p{L}\p{M}\p{N}]*(?:[’'\-][\p{L}\p{M}\p{N}]+)*|./guy;
    let m;
    while ((m = re.exec(text))) {
      const start = m.index, raw = m[0];
      if (/^\s/u.test(raw)) continue;
      if (raw.startsWith('$')) {
        const pos = re.lastIndex, stop = text.indexOf(raw, pos);
        if (stop < 0) fail('Delimiter','Expected a closing '+raw+'.',start);
        if (!text.slice(pos,stop).trim()) fail('EmptyMath','Expected a mathematical expression.',pos);
        re.lastIndex = stop + raw.length;
        tokens.push({kind:'math', value:text.slice(pos,stop), start, end:re.lastIndex, inner:pos});
      } else {
        const kind = /^[\p{L}\p{M}\p{N}]/u.test(raw) ? 'word' : 'punct';
        tokens.push({kind, value:raw.normalize('NFC'), start, end:re.lastIndex});
      }
    }
    return tokens;
  }
  const lower = t => t?.kind==='word' ? t.value.toLowerCase() : t?.value;
  const shape = ts => ts.map(t => t.kind==='math' ? '§' : lower(t)).join(' ');
  const isMath = t => t?.kind==='math';
  const splitAt = (ts,word) => ts.findIndex(t=>t.kind!=='math' && lower(t)===word);
  const numberTypes = {'a real number':'Real','a natural number':'Nat','an integer':'Int','a positive integer':'Int','a real':'Real'};
  const span = ts => ({start:ts[0]?.start??0,end:ts.at(-1)?.end??0});
  function compatible(type,want) {
    if(type?.includes(' → ') && want?.includes(' → ')){
      const actual=type.split(' → '), expected=want.split(' → ');
      return actual.length===expected.length && actual.every((t,i)=>t==='Unknown'||expected[i]==='Unknown'||t===expected[i]);
    }
    return !want || type===want || want==='Unknown' || (type==='Unknown' && want!=='Prop')
      || (type==='Nat' && ['Real','Int'].includes(want)) || (type==='Int' && want==='Real');
  }
  function parse(text, context = {}) {
    if(typeof text!=='string') fail('Input','Expected a string.',0);
    const all=lex(text), tokens=all.slice();
    const terminal = ['.',',',';'].includes(tokens.at(-1)?.value) ? tokens.pop().value : '';
    if (!tokens.length) fail('Empty','Expected a proof clause.',0);
    const c={...context,env:{...context.env},scope:[...(context.scope||[])],
      holes:[...(context.holes||[])],hints:[...(context.hints||[])],index:(context.index||0)+1};
    const hints=[], holes=[];
    const vocabulary=Object.values(c.vocabulary||{});
    const env=c.env;
    const initial={...c,env:{...env},scope:c.scope.slice()};
    const node=(kind,args=[],extra={})=>({kind,type:'Prop',args,...span(tokens),...extra});
    const local=(ts,kind,args=[],extra={})=>node(kind,args,{...span(ts),...extra});
    function expect(n,want,at=n.start) {
      if(!compatible(n.type,want)) fail('TypeMismatch','Expected '+want+' but found '+n.type+'.',at);
      return n;
    }
    function math(t,want) {
      if(!isMath(t)) fail('ExpectedMath','Expected a dollar-delimited expression.',t?.start??text.length);
      let n=M.parse(t.value,env,t.inner??t.start+1);
      // A function-typed slot constrains an otherwise unconstrained lambda parameter.
      if(n.kind==='Lambda' && want===realFunction && n.type==='Unknown → Real')
        n={...n,type:want,args:[{...n.args[0],type:'Real'},...n.args.slice(1)]};
      else if(n.type?.includes('Unknown → ') && want?.includes(' → ') && compatible(n.type,want))
        n={...n,type:want};
      return expect(n,want,t.inner);
    }
    function variable(t) {
      const v=math(t);
      if(v.kind!=='Variable') fail('ExpectedName','Expected a single variable name.',t.inner);
      return v;
    }
    function bind(v,type) {
      if(own(env,v.name)) fail('Rebound','The name '+v.name+' is already in scope.',v.start);
      env[v.name]=type||'Unknown';
    }
    function hint(ts,placement='prefix') {
      if(!ts.length) fail('EmptyHint','A hint needs nonempty wording.',0);
      const {start,end}=span(ts);
      hints.push({kind:'Hint',role:'advisory',placement,start,end,wording:text.slice(start,end),atom:c.index});
    }
    function hole(role,type,ts=[],offset=tokens.at(-1).end) {
      const h={kind:'Hole',id:'h'+c.index+'.'+(holes.length+1),role,type,
        ...(ts.length?span(ts):{start:offset,end:offset}),visible:{...env},scope:c.scope.slice(),
        candidates:Object.keys(env).filter(k=>env[k]===type)};
      holes.push(h);
      return h;
    }
    function reference(ts,want,role) {
      if(ts.length===1 && isMath(ts[0])) return math(ts[0],want);
      if(['it','this function','this point','this interval','there','the required open interval',
          'the constant function','the first function','the second','the second function'].includes(shape(ts)))
        return hole(role,want,ts);
      fail('Reference','Expected an expression or a licensed reference.',ts[0]?.start??text.length);
    }
    function checkNames(n,locals,forbidden,recursive){
      if(!n)return;
      if(n.kind==='Variable'&&!locals.has(n.name)){
        if(n.name===recursive)fail('RecursiveDefinition','An ordinary definition cannot refer to itself.',n.start);
        if(forbidden.has(n.name))fail('Unbound','The name '+n.name+' is outside this scope.',n.start);
      }
      if(n.kind==='Lambda')locals=new Set([...locals,n.name]);
      if(n.callee&&typeof n.callee==='object')checkNames(n.callee,locals,forbidden,recursive);
      for(const arg of n.args||[])checkNames(arg,locals,forbidden,recursive);
    }
    function getBinding(n) {
      if(n.kind==='Declaration'||n.kind==='Definition') return {...n.args[0],kind:'Variable',name:n.name,type:n.bindingType};
      if(n.kind==='Relation' && n.op==='∈' && n.args[0].kind==='Variable') {
        return {...n.args[0],type:n.args[1].type?.replace(/^Set /,'')||'Unknown'};
      }
      fail('ExpectedBinder','Expected a typed name or a membership binder.',n.start);
    }
    function startCase(guard,sibling) {
      if(sibling) {
        if(!c.caseBase) fail('Scope','A second case needs an earlier branch.',guard.start);
        for(const k of Object.keys(env)) delete env[k];
        Object.assign(env,c.caseBase.env);
        c.scope=c.caseBase.scope.slice();
        delete c.pendingWitness;
      } else c.caseBase={env:{...env},scope:c.scope.slice()};
      c.scope.push({kind:'Case',index:c.index,guard});
    }
    function named(ts) {
      if(ts.length===1&&ts[0].kind==='word'&&own(env,ts[0].value))
        return local(ts,'Variable',[],{name:ts[0].value,type:env[ts[0].value]});
      return null;
    }
    // Registered templates match whole token sequences. A placeholder never absorbs arbitrary prose.
    function registered(ts,roles) {
      const hits=new Map();
      for(const entry of vocabulary) {
        if(!entry||typeof entry!=='object')continue;
        const forms=Object.entries(entry.forms||{});
        if(entry.role&&entry.phrase) forms.push([entry.role,entry.phrase]);
        for(const [roleName,form] of forms) {
          const role=roleName.toLowerCase();
          if(!roles.includes(role)||typeof form!=='string')continue;
          const slots=[];
          const pattern=form.replace(/[.]\s*$/,'').replace(/\{([\p{L}][\p{L}\p{N}_]*)\}/gu,(_,name)=>{
            slots.push(name);return ' § ';
          });
          const parts=lex(pattern);
          if(!slots.length||parts.length!==ts.length||parts.some((p,i)=>p.value==='§'?
              !(isMath(ts[i])||lower(ts[i])==='it'||(role==='binder'&&ts[i].kind==='word')):lower(p)!==lower(ts[i]))) continue;
          let index=0,ok=true;
          const values=Object.create(null), args=[],captured=[];
          for(let i=0;i<parts.length;i++) if(parts[i].value==='§') {
            const name=slots[index++], t=ts[i], expected=entry.slots?.[name]||'Unknown';
            if(own(values,name)&&values[name]!==t.value) {ok=false;break;}
            values[name]=t.value;
            const v=isMath(t)?math(t):role==='binder'?local([t],'Variable',[],{name:t.value,type:expected}):null;
            if(v&&!compatible(v.type,expected)) {ok=false;break;}
            captured.push({name,t,v,expected});
          }
          if(!ok)continue;
          const declaration=entry.declaration||entry.name||entry.id;
          const key=JSON.stringify([declaration,role,values]);
          hits.set(key,{declaration,role,captured,args,result:entry.type||'Prop'});
        }
      }
      if(hits.size>1) fail('Ambiguous','Multiple vocabulary declarations fit this phrase.',ts[0].start,[...hits.values()].map(h=>h.declaration));
      if(!hits.size)return null;
      const {declaration,role,captured,args,result}=hits.values().next().value;
      for(const {name,t,v,expected} of captured)args.push(v||hole(name,expected,[t]));
      if(role==='binder') {
        if(args[0].kind!=='Variable')fail('ExpectedName','A binder needs a fresh variable.',args[0].start);
        bind(args[0],captured[0].expected);
      }
      return local(ts,'Vocabulary',args,{declaration,role,type:result,slots:captured.map(x=>x.name)});
    }
    function genericSubject(ts) {
      if(ts.length===1&&isMath(ts[0]))return math(ts[0],realFunction);
      const on=splitAt(ts,'on'), head=on<0?ts:ts.slice(0,on);
      if(!['a','an','any','every'].includes(lower(head[0])) ||
        !['function','map'].includes(lower(head.at(-1))))fail('Grammar','Expected a quantified function subject.',ts[0]?.start??0);
      const properties=head.slice(1,-1).map(lower);
      for(const [i,p] of properties.entries())if(!['continuous','differentiable','bounded','constant','increasing','decreasing'].includes(p))
        fail('Grammar','Expected a supported function modifier.',head[i+1].start);
      const args=[];
      if(on>=0){
        const region=ts.slice(on+1);
        if(/^(a|an|any|each) (open|closed|bounded|compact) interval$/.test(shape(region)))
          args.push(local(region,'GenericInterval',[],{type:regionType,property:lower(region[1])}));
        else args.push(reference(region,regionType,'domain'));
      }
      return local(ts,'GenericFunction',args,{type:realFunction,quantifier:lower(ts[0]),properties});
    }
    function gloss(ts) {
      const verb=ts.findIndex(t=>['takes','attains','achieves'].includes(lower(t)));
      if(verb<1)return proposition(ts);
      const subject=genericSubject(ts.slice(0,verb)),obj=ts.slice(verb+1);
      const between=splitAt(obj,'between'),head=between<0?obj:obj.slice(0,between);
      if(!/^(all|some|every|no) (the )?values?$/.test(shape(head)))
        fail('Grammar','Expected a quantified value phrase.',obj[0]?.start??text.length);
      const args=[subject];
      if(between>=0){
        const bounds=obj.slice(between+1);
        if(/^(its|the) endpoint values$/.test(shape(bounds)))
          args.push(local(bounds,'EndpointValues',[],{type:'Pair Real Real',owner:'subject'}));
        else if(shape(bounds)==='§ and §')args.push(math(bounds[0],'Real'),math(bounds[2],'Real'));
        else fail('Grammar','Expected two values or endpoint values.',bounds[0]?.start??text.length);
      }
      return local(ts,between<0?'Attains':'AttainsBetween',args,{quantifier:lower(head[0])});
    }
    function proposition(ts) {
      if(!ts.length)fail('ExpectedProp','Expected a proposition.',tokens.at(-1).end);
      const s=shape(ts);
      if(ts.length===1&&isMath(ts[0])){
        const claim=math(ts[0],'Prop');
        if(['Definition','Declaration'].includes(claim.kind))
          fail('Grammar','Use a binder for a declaration or assignment.',claim.start);
        return claim;
      }
      const name=named(ts); if(name)return expect(name,'Prop');
      const and=splitAt(ts,'and');
      if(and>=0) {
        const full=registered(ts,['predicate','membership']);
        if(full)return expect(full,'Prop');
        return local(ts,'And',[proposition(ts.slice(0,and)),proposition(ts.slice(and+1))]);
      }
      if(s.startsWith('it is false that '))return local(ts,'Not',[proposition(ts.slice(4))]);
      if(s.startsWith('in each case ')||s.startsWith('in either case ')||s.startsWith('in both cases ')){
        return local(ts,'EachCase',[proposition(ts.slice(3))],{quantifier:lower(ts[1])});
      }
      const membership=ts.findIndex(t=>['lies','belongs'].includes(lower(t)));
      if(membership>0&&['lies in','belongs to'].includes(shape(ts.slice(membership,membership+2)))){
        const subject=ts.slice(0,membership);
        const point=reference(shape(subject)==='this §'?subject.slice(1):subject,'Real','point');
        const domain=reference(ts.slice(membership+2),regionType,'domain');
        return local(ts,'Member',[point,domain]);
      }
      const cover=ts.findIndex(t=>['cover','exhaust'].includes(lower(t)));
      if(cover>0&&/^(these|the|both) (cases|branches)$/.test(shape(ts.slice(0,cover)))){
        const object=ts.slice(cover+1),prep=splitAt(object,'in');
        const desc=prep<0?object:object.slice(0,prep);
        if(!/^(the|both|all) (alternatives|possibilities|cases)$/.test(shape(desc)))
          fail('Grammar','Expected a set of alternatives.',object[0]?.start??text.length);
        if(prep>=0&&!/^(the|this) (hypothesis|assumption|disjunction)$/.test(shape(object.slice(prep+1))))
          fail('Grammar','Expected the source of the alternatives.',object[prep].end);
        return local(ts,'Exhaustive',[c.alternatives||hole('alternatives','Prop',object)],{quantifier:lower(desc[0])});
      }
      if(s.startsWith('the number ')||s.startsWith('the integer '))return proposition(ts.slice(2));
      if(s.startsWith('the constant function '))return local(ts,'ConstantFunctionClaim',[proposition(ts.slice(3))]);
      const is=splitAt(ts,'is');
      if(is>0) {
        let p=ts.slice(is+1), after=shape(p);
        if(after.startsWith('also ')){p=p.slice(1);after=shape(p);}
        if(/^(?:a )?continuous(?: constant function| function)?(?: on .+| there)?(?: by .+)?$/.test(after)) {
          // Consult all explicitly registered candidates even when they share the
          // surface form of a built-in continuity predicate.
          if(isMath(ts[0])&&is===1)registered(ts,['predicate']);
          const subject=reference(ts.slice(0,is),realFunction,'function');
          const by=splitAt(p,'by');
          if(by>=0){if(!p[by+1])fail('EmptyHint','Expected a reason after by.',p[by].end);hint(p.slice(by),'suffix');p=p.slice(0,by);}
          const on=splitAt(p,'on'),there=lower(p.at(-1))==='there';
          const domain=on>=0?reference(p.slice(on+1),regionType,'domain'):there?
            reference(p.slice(-1),regionType,'domain'):hole('domain',regionType,[],p.at(-1).end);
          return local(ts,'ContinuousOn',[subject,domain],{constant:shape(p).includes('constant function')});
        }
        if(['even','odd','irrational','rational','positive','negative','nonzero','prime','finite','empty','nonempty','bounded','measurable','injective','surjective','bijective'].includes(after)) {
          const wanted=['injective','surjective','bijective'].includes(after)?'Unknown → Unknown':['even','odd','prime'].includes(after)?'Int':['irrational','rational','positive','negative'].includes(after)?'Real':'Unknown';
          return local(ts,'Predicate',[reference(ts.slice(0,is),wanted,'subject')],{predicate:after});
        }
      }
      const vocab=registered(ts,['predicate','membership']);
      if(vocab)return expect(vocab,'Prop');
      if(ts.length===1&&ts[0].kind==='word')fail('Unbound','No proposition named '+ts[0].value+' is in scope.',ts[0].start);
      fail('Grammar','Expected a proposition or a registered predicate.',ts[0].start);
    }
    function choose(bound,property,expand=false) {
      const b=math(bound),v=getBinding(b);
      if(expand && c.pendingWitness===v.name) {
        if(!compatible(env[v.name],v.type))fail('TypeMismatch','Witness has a different type.',v.start);
        env[v.name]=v.type; delete c.pendingWitness;
      } else bind(v,v.type);
      const pred=proposition(property);
      return node('Choose',[b,pred],{name:v.name,bindingType:v.type,obligation:'Exists'});
    }
    function assignment(t) {
      const n=math(t);
      if(n.kind!=='Definition')fail('ExpectedDefinition','Expected a definitional assignment.',t.inner);
      const v=getBinding(n);
      const params=n.args[0].kind==='Call'?n.args[0].args.map(x=>x.name):[];
      const free=new Set();
      function collect(a){
        if(!a)return;
        if(a.kind==='Variable'&&!own(env,a.name))free.add(a.name);
        if(typeof a.callee==='object')collect(a.callee);
        for(const x of a.args||[])collect(x);
      }
      if(c.scope.length)collect(n.args[1]);
      checkNames(n.args[1],new Set(params),free,v.name);
      bind(v,v.type);
      return node('Define',[n],{name:v.name,bindingType:v.type});
    }
    function citation(ts) {
      const s=shape(ts);
      if(!/^(lemma|theorem|proposition|corollary|claim) (?:[0-9]+(?:\.[0-9]+)*|[a-z])$/.test(s))
        fail('Citation','Expected a numbered or lettered result.',ts[0]?.start??text.length);
      hint(ts,'citation');
    }
    function result(ts) {
      const s=shape(ts), m=ts.filter(isMath), at=(i,want)=>math(m[i],want);
      const comma=splitAt(ts,',');
      const prop=(from=0,to=ts.length)=>proposition(ts.slice(from,to));
      if(!ts.length)fail('Grammar','Expected a clause.',tokens.at(-1).end);
      if(s.startsWith('by symmetry §')){hint(ts.slice(0,2));return result(ts.slice(2));}
      if(s.startsWith('by ')){
        let depth=0, end=-1;
        for(let i=1;i<ts.length;i++) {
          const v=lower(ts[i]);
          if(v==='(')depth++;
          if(v===')')depth--;
          if(depth<0)fail('HintDelimiter','Unmatched closing parenthesis in hint.',ts[i].start);
          if(!depth&&(v===','||v==='choose')){end=i;break;}
        }
        if(end===1)fail('EmptyHint','Supply a nonempty hint.',ts[1].start);
        if(end<0)fail('HintDelimiter','End the prefix hint with a comma or a choice.',ts.at(-1).end);
        hint(ts.slice(0,end));
        return result(ts.slice(end+(ts[end].value===','?1:0)));
      }
      if(s.startsWith('if ')||s.startsWith('similarly , if ')||s.startsWith('as before , if ')){
        const start=splitAt(ts,'if')+1;
        let sep=ts.findIndex((t,i)=>i>=start&&t.value===',');
        const sibling=s.startsWith('similarly')||(!s.startsWith('as before')&&!!c.caseBase&&
          ((sep<0&&terminal===',')||(sep>=0&&lower(ts[sep+2])==='define')));
        const retired=sibling&&c.caseBase?new Set(Object.keys(env).filter(k=>!own(c.caseBase.env,k))):new Set();
        if(sibling && c.caseBase){
          for(const k of Object.keys(env))delete env[k];
          Object.assign(env,c.caseBase.env);
        }
        if(sep<0 && terminal!==',')fail('Conditional','Expected a comma after the condition.',ts.at(-1).end);
        const guard=prop(start,sep<0?ts.length:sep);
        if(retired.size)checkNames(guard,new Set(),retired);
        if(sep<0){startCase(guard,sibling);c.pending={kind:'Guard',guard:{...guard,origin:c.index}};return node('Case',[guard],{branch:sibling?2:1});}
        if(lower(ts[sep+1])!=='then')fail('Conditional','Expected then after the condition.',ts[sep+1]?.start??ts[sep].end);
        if(lower(ts[sep+2])==='define'&&ts.length===sep+4){
          startCase(guard,sibling);return node('Case',[guard,assignment(ts[sep+3])],{branch:sibling?2:1});
        }
        return node('Implies',[guard,prop(sep+2)]);
      }
      if(c.pending?.kind==='Guard' && s.startsWith('then ')){
        if(s!=='then define §')fail('GuardContinuation','Expected the definition following the case guard.',ts[0].start);
        const guard=c.pending.guard;delete c.pending;
        return {...assignment(m[0]),guard};
      }
      if(s==='let §' || s==='fix §'||s==='suppose §'){
        const expr=at(0);
        if(expr.kind==='Definition')return assignment(m[0]);
        if(s==='suppose §'&&!(expr.kind==='Relation'&&expr.op==='∈'&&expr.args[0].kind==='Variable'&&!own(env,expr.args[0].name)))
          return node('Assume',[expect(expr,'Prop')]);
        const v=getBinding(expr);
        bind(v,v.type);
        if(expr.kind==='Declaration' && expr.args[1]?.kind==='Interval'){
          for(const end of expr.args[1].args)if(end.kind==='Variable'&&!own(env,end.name))env[end.name]='Real';
        }
        if(!terminal)c.pending={kind:'Subject',subject:v};
        return node('Fix',[expr],{name:v.name,bindingType:v.type});
      }
      if(s==='be a continuous function'){
        const v=c.pending?.subject;
        if(!v)fail('Continuation','A preceding function binder is required.',ts[0].start);
        expect(v,realFunction);delete c.pending;
        return node('Assume',[node('Continuous',[v])]);
      }
      if(s.startsWith('satisfies either ')){
        if(c.pending?.kind!=='Subject')fail('Continuation','Expected a preceding subject.',ts[0].start);
        const first={...prop(2),origin:c.index};c.pending={kind:'Either',first};
        return node('AlternativeStart',[first]);
      }
      if(s.startsWith('or ') && c.pending?.kind==='Either'){
        const disjunction=node('Or',[c.pending.first,prop(1)]);
        delete c.pending;c.alternatives=disjunction;
        return node('Assume',[disjunction]);
      }
      if(/^(then )?there (exists|is) (an? )?§$/.test(s)){
        const b=at(0);
        const v=b.kind==='Relation'&&['>','≥','<','≤'].includes(b.op)&&b.args[0].kind==='Variable'?
          b.args[0]:getBinding(b);
        bind(v,v.type);
        c.pending={kind:'Exists',bound:{...b,origin:c.index},name:v.name};
        return node('ExistentialBinder',[b],{name:v.name,bindingType:v.type});
      }
      if(/^and a (unique )?(differentiable|continuous|bounded) (function|map) §$/.test(s)&&c.pending?.kind==='ExistentialConjunction'){
        const b=at(0),v=getBinding(b);
        if(!v.type.includes(' → '))fail('TypeMismatch','The existential binder requires a function type.',v.start);
        const unique=lower(ts[2])==='unique',property=lower(ts[unique?3:2]);
        bind(v,v.type);
        c.pending={kind:'Exists',name:v.name,bound:b,outer:c.pending,property,unique};
        return node('ExistentialBinder',[b],{name:v.name,bindingType:v.type,property,unique});
      }
      if(s.startsWith('such that ')){
        if(c.pending?.kind!=='Exists')fail('Continuation','Expected an existential binder.',ts[0].start);
        const body=prop(2),{name,bound,outer,property,unique}=c.pending;
        if(!terminal&&!outer){
          c.pending={kind:'ExistentialConjunction',name,bound,body};
          return node('ExistentialCondition',[body],{name});
        }
        delete env[name];delete c.pending;
        const goal=node(unique?'ExistsUnique':'Exists',[bound,body],{name,...(property?{property}:{})});
        if(outer)delete env[outer.name];
        c.goal=outer?node('Exists',[outer.bound,node('And',[outer.body,goal])],{name:outer.name}):goal;
        return c.goal;
      }
      if(s.startsWith('choose § such that '))return choose(ts[1],ts.slice(4));
      if(s==='define §'||s==='put §')return assignment(ts[1]);
      if(s==='define § on § by §') {
        const declared=variable(m[0]),domain=at(1,regionType),def=at(2);
        if(!['Definition','Relation'].includes(def.kind)||def.kind==='Relation'&&def.op!=='=')fail('ExpectedDefinition','Expected a defining equation.',def.start);
        const lhs=def.args[0],name=def.name||lhs.name||lhs.callee?.name||lhs.callee;
        if(name!==declared.name)fail('DefinitionName','The equation must define '+declared.name+'.',lhs.start);
        const type=def.bindingType||realFunction;bind(declared,type);
        return node('Define',[declared,domain,def],{name,bindingType:type});
      }
      if(s.startsWith('let § be ')&&numberTypes[shape(ts.slice(3))]){
        const v=variable(ts[1]),type=numberTypes[shape(ts.slice(3))];bind(v,type);
        const positive=shape(ts.slice(3))==='a positive integer';
        return node('Fix',[{...v,type}],{name:v.name,bindingType:type,...(positive?{constraints:[node('Predicate',[{...v,type}],{predicate:'positive'})]}:{})});
      }
      if(s.startsWith('first suppose that ')||s.startsWith('now suppose that ')){
        const guard=prop(3);startCase(guard,s.startsWith('now'));return node('Case',[guard]);
      }
      if(s.startsWith('assume for contradiction that ')){
        const p=prop(4);c.scope.push({kind:'Reductio',index:c.index});return node('Reductio',[p]);
      }
      if((s==='suppose § is continuous'||s==='assume § is continuous')&&at(0).kind==='Declaration'){
        const expr=at(0),v=getBinding(expr);
        if(!v.type?.includes(' → '))fail('TypeMismatch','A continuous subject must be a function.',v.start);
        bind(v,v.type);return node('Assume',[expr,node('Continuous',[v])],{name:v.name,bindingType:v.type});
      }
      if(s.startsWith('suppose ')||s.startsWith('assume '))return node('Assume',[prop(lower(ts[1])==='that'?2:1)]);
      if(s==='this is a contradiction')return node('Contradiction');
      if(s==='this § is the required witness')return node('Witness',[at(0,c.goal?.args[0]?.args[0]?.type)]);
      if(s.startsWith('conclude that '))return node('Conclude',[prop(2)]);
      if(s.startsWith('from ')&&splitAt(ts,'obtain')>1){
        const i=splitAt(ts,'obtain');return node('Infer',[prop(1,i),prop(i+1)],{roles:['premise','claim']});
      }
      if(s.startsWith('since ')&&comma>1&&shape(ts.slice(comma+1,comma+3))==='we have')
        return node('Infer',[prop(1,comma),prop(comma+3)],{roles:['premise','claim']});
      // A theorem gloss is an explanation, with no logical effect.
      if(/^(this|the) (theorem|proposition|lemma) says that /.test(s)){
        return node('Explain',[gloss(ts.slice(4))],{type:'Commentary'});
      }
      if(/^(and )?(we )?apply /.test(s)){
        const from=splitAt(ts,'apply')+1, to=splitAt(ts,'to');
        if(to>=from && (to===from||['lemma','theorem','proposition','corollary','claim'].includes(lower(ts[from]))) && /^(to § )?to (find|obtain|choose) §$/.test(shape(ts.slice(to)))) {
          if(to>from)citation(ts.slice(from,to));
          const source=isMath(ts[to+1])?math(ts[to+1],realFunction):hole('argument',realFunction,[],ts[to].start);
          const witness=variable(ts.at(-1)),type=c.goal?.args[0]?.args[0]?.type||'Unknown';
          bind(witness,type); c.pendingWitness=witness.name;
          const missing=hole('witnessProperty','Prop');
          return node('Choose',[source,{...witness,type},missing],{name:witness.name,bindingType:type,
            roles:['argument','witness','property'],obligation:'Exists',provisional:true});
        }
      }
      // A premise and an advisory lemma name have different roles.
      const obtain=ts.findIndex(t=>['gives','obtain','yields'].includes(lower(t)));
      if(obtain>0 && /^§ (with|such that) §$/.test(shape(ts.slice(obtain+1)))) {
        const premise=ts.slice(0,obtain), label=ts.findIndex(t=>['lemma','theorem','proposition','corollary','claim'].includes(lower(t)));
        const reason=[];
        if(label>=0) {
          citation(ts.slice(label,label+2));
          if(label>0 && lower(ts[0])==='since' && comma===label-1 && obtain===label+2) {
            const parts=ts.slice(1,comma), and=splitAt(parts,'and');
            if(and<0)reason.push(proposition(parts));
            else {
              reason.push(proposition(parts.slice(0,and)));
              if(!/^has (the stated|these|the required) endpoint signs$/.test(shape(parts.slice(and+1))))
                fail('Grammar','Expected a statement about endpoint signs.',parts[and+1]?.start??text.length);
              reason.push(local(parts.slice(and+1),'EndpointSigns',[math(parts[0],realFunction),hole('signs','Prop',parts.slice(and+1))]));
            }
          } else if(label>0&&/^, (so|thus|hence)( we)?$/.test(shape(ts.slice(label+2,obtain)))) {
            const meet=ts.findIndex(t=>['satisfy','meet','fulfill'].includes(lower(t)));
            if(meet<1||!/^the (conditions|hypotheses|assumptions) of$/.test(shape(ts.slice(meet+1,label))))
              fail('Grammar','Expected hypotheses of the named result.',ts[0].start);
            const premises=[];
            for(let i=0;i<meet;){
              let j=i+1;while(j<meet&&lower(ts[j])!=='and')j++;
              const group=ts.slice(i,j),role=shape(group).replace(/^(the|these|this|stated) /,'');
              if(!['continuity','endpoint signs','monotonicity','boundedness','differentiability','inequalities'].includes(role))
                fail('Grammar','Unknown prerequisite reference.',ts[i].start);
              premises.push(hole(role==='endpoint signs'?'signs':role,'Prop',group));i=j+1;
            }
            reason.push(local(ts.slice(0,label),'Prerequisites',premises));
          } else if(!(label===0&&obtain===2))fail('Grammar','Expected the premises of an application.',ts[0].start);
        } else if(!['we','thus we','hence we'].includes(shape(premise)))fail('Grammar','Expected an explicit choice or a result citation.',ts[0].start);
        const choice=choose(ts[obtain+1],ts.slice(-1),true);
        return {...choice,premises:reason};
      }
      if(s.startsWith('for this application , ')||s.startsWith('in this case , '))return result(ts.slice(comma+1));
      if(s.startsWith('here '))return result(ts.slice(1));
      if(s.startsWith('with the subtraction reversed , ')) {
        const rest=ts.slice(comma+1),give=splitAt(rest,'give');
        if(give>0&&/^the (inequalities|hypotheses) in this case$/.test(shape(rest.slice(0,give))))
          return node('Infer',[hole('casePremises','Prop',rest.slice(0,give)),proposition(rest.slice(give+1))],{transformation:'ReverseDifference'});
      }
      if(s.startsWith('the difference of ')&&comma>0) {
        const and=splitAt(ts,'and'), is=splitAt(ts,'is');
        if(and>3&&is>and&&shape(ts.slice(is,comma+2))==='is continuous , so'){
          const a=reference(ts.slice(3,and),realFunction,'minuend'), b=reference(ts.slice(and+1,is),realFunction,'subtrahend');
          return node('Infer',[local(ts.slice(0,comma),'ContinuousDifference',[a,b]),prop(comma+2)],{roles:['premise','claim']});
        }
      }
      if(s.startsWith('subtracting § from ')){
        const gives=splitAt(ts,'gives'),end=lower(ts[gives-1])==='again'?gives-1:gives;
        if(gives>3&&shape(ts.slice(gives+1))==='a continuous function § on §'){
          const a=reference(ts.slice(3,end),realFunction,'minuend'),b=at(0,realFunction);
          return node('ContinuousDifference',[a,b,at(1,realFunction),at(2,regionType)],{roles:['minuend','subtrahend','result','domain']});
        }
      }
      if(s.startsWith('at this point ')||s.startsWith('for the chosen § , ')){
        const point=lower(ts[0])==='for'?at(0,'Real'):hole('point','Real',ts.slice(1,3));
        const begin=lower(ts[0])==='for'?5:3, sep=ts.findIndex((t,i)=>i>begin&&t.value===',');
        if(sep>0 && /^(and|so) (adding|subtracting) §( to both sides| from both sides)? (yields|gives) §$/.test(shape(ts.slice(sep+1))))
          return node('Transform',[point,prop(begin,sep),math(ts[sep+3],'Real'),prop(ts.length-1)],{operation:lower(ts[sep+2]),roles:['point','premise','operand','result']});
      }
      if(comma>0&&lower(ts[comma+1])==='and') {
        const right=ts.slice(comma+2);
        const left=prop(0,comma), next=proposition(right);
        if(next.kind==='Exhaustive'&&c.caseBase){
          for(const k of Object.keys(env))delete env[k];
          Object.assign(env,c.caseBase.env);c.scope=c.caseBase.scope.slice();
          delete c.caseBase;delete c.pendingWitness;
        }
        return node('And',[left,next]);

      }
      if(/^(we have|then|again ,|thus|hence|therefore|in particular ,|and|or equivalently) /.test(s)) {
        let start=lower(ts[0])==='we'||ts[1]?.value===','||['in','or'].includes(lower(ts[0]))?2:1;
        if(lower(ts[start])==='that'||ts[start]?.value===',')start++;
        const kind=lower(ts[0])==='and'?'Conjoin':lower(ts[0])==='or'?'Equivalent':'Assert';
        return node(kind,[prop(start)]);
      }
      const vocab=registered(ts,['binder','hypothesis']);
      if(vocab) return vocab;
      return node('Assert',[prop()]);
    }
    let ast;
    try {
      const arithmetic=typeof module!=='undefined'?require('./arithmetic.js'):
        typeof ProofArithmetic!=='undefined'?ProofArithmetic:null;
      ast=arithmetic?.parse(tokens,{math,env,node,fail,text,hint,hole,context:c})||result(tokens);
    } catch(error) {
      // Only offer unrecognized syntax to the extension. Never mask a type,
      // binding, ambiguity or math diagnostic from a recognized production.
      const leadingRelation=tokens.length===1&&isMath(tokens[0])&&/^\s*(?:[=<>≤≥]|\\(?:leq?|geq?|approx|neq)\b)/.test(tokens[0].value);
      if(!['Grammar','ExpectedBinder','ExpectedDefinition','Reference','Conditional',
            'GuardContinuation','HintDelimiter'].includes(error.code)&&
          !(leadingRelation&&['SYNTAX','UNSUPPORTED'].includes(error.code)))throw error;
      const domain=typeof module!=='undefined'?require('./domain.js'):
        typeof ProofDomain!=='undefined'?ProofDomain:null;
      const binders=typeof module!=='undefined'?optionalBinders():
        typeof ProofBinders!=='undefined'?ProofBinders:null;
      const prefix=hints.find(h=>h.placement==='prefix');
      let rest=tokens;
      if(prefix){rest=rest.filter(t=>t.start>=prefix.end);if(rest[0]?.value===',')rest=rest.slice(1);}
      const binderFirst=['let','choose','fix','define','set','put','take','for','given','there'].includes(lower(rest[0]));
      for(const extension of binderFirst?[binders,domain]:[domain,binders]){
        if(!extension||!rest.length)continue;
        // An unsuccessful parse can never leak a declaration, scope or hint.
        for(const k of Object.keys(c))delete c[k];
        for(const k of Object.keys(env))delete env[k];
        Object.assign(env,initial.env);
        Object.assign(c,initial,{env,scope:initial.scope.slice()});
        holes.length=0;hints.length=0;
        if(prefix)hints.push(prefix);
        ast=extension.parse(rest,{math,env,node,fail,text,hint,hole,previousExpression:context.previousExpression});
        if(ast)break;
      }
      if(!ast)throw error;
    }
    if(context.pending?.kind==='Guard'&&c.pending===context.pending){
      if(lower(tokens[0])==='then'){
        ast=node('Implies',[context.pending.guard,ast]);
        if(c.caseBase){
          for(const k of Object.keys(env))delete env[k];
          Object.assign(env,c.caseBase.env);c.scope=c.caseBase.scope.slice();
          delete c.caseBase;delete c.pendingWitness;
        }
      }
      delete c.pending;
    }
    // A continuation can refer only to the immediately preceding calculation.
    delete c.previousExpression;
    let last=ast;
    while(['Assert','Conjoin','Equivalent','Discourse'].includes(last?.kind))
      last=last.args?.at(-1);
    if(last?.kind==='CalculationContinuation')last=last.args?.at(-1);
    if(['Relation','Chain'].includes(last?.kind))last=last.args?.at(-1);
    else if(last===ast||ast.args?.at(-1)?.kind!=='CalculationContinuation')last=null;
    if(last&&last.type!=='Prop')c.previousExpression={kind:'PreviousExpression',atom:c.index,type:last.type,expression:last};
    c.hints.push(...hints);c.holes.push(...holes);
    return {ast:{...ast,start:0,end:text.length,hints,holes},context:c};
  }
  function optionalBinders(){
    try{return require('./binders.js');}catch(e){if(e.code==='MODULE_NOT_FOUND'&&e.message.includes("'./binders.js'"))return null;throw e;}
  }
  return Object.freeze({parse,version,lex});
})();
if(typeof module!=='undefined'&&module.exports)module.exports=ProofEnglish;
