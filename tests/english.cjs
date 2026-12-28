'use strict';
const assert=require('node:assert/strict');
const {parse,lex}=require('../parser/english.js');
const proof=require('../proofs/U03.json');
const vocabulary=[...require('../definitions/U03.json'),...Object.values(require('../vocabulary.json'))];
const callable='Real → Real', base={env:{a:'Real',b:'Real',f:callable,y:'Real'}};
const rejects=(s,code,ctx={})=>assert.throws(()=>parse(s,ctx),
  e=>e.code===code&&Number.isInteger(e.offset)&&e.offset>=0&&e.offset<=s.length&&!!e.message,
  'Expected '+code+' for '+s);
const read=(s,c=base)=>parse(s,c).ast;
const sameMeaning=(a,b)=>{
  const ignore=new Set(['start','end','hints','atom']);
  const strip=x=>JSON.parse(JSON.stringify(x,(k,v)=>ignore.has(k)?undefined:v));
  assert.deepEqual(strip(a),strip(b));
};
for(const expanded of [false,true]){
  const body=proof.steps.flatMap(s=>[s,...(expanded?proof.insertions.filter(x=>x.after===s.id):[])]);
  let c={vocabulary};
  const rows=new Map();
  for(const s of [...proof.statementSteps,proof.commentary,...body]){
    const before=JSON.stringify(c);
    // Exactly the words cross the boundary, with no atom ID, proof operation or hint annotation.
    const r=parse(s.cnl,c);
    assert.equal(JSON.stringify(c),before,'Mutation at '+s.id);
    assert.equal(r.ast.start,0);
    assert.equal(r.ast.end,s.cnl.length);
    for(const h of r.ast.hints)assert.equal(s.cnl.slice(h.start,h.end),h.wording);
    rows.set(s.id,r);c=r.context;
  }
  assert.equal(rows.size,expanded?33:20);
  assert.equal(rows.get('T01').context.env.f,callable);
  assert.equal(rows.get('T05').ast.args[0].kind,'Or');
  assert.equal(rows.get('T07').ast.kind,'Exists');
  assert.equal(rows.get('T07').context.env.c,undefined);
  assert.equal(rows.get('E01').ast.type,'Commentary');
  assert.equal(rows.get('02').context.env.g,callable);
  assert.equal(rows.get('05').ast.hints[0].wording,'Lemma 3.3.7');
  assert.equal(rows.get('05').ast.holes[0].role,'witnessProperty');
  assert.equal(rows.get('05').ast.holes[0].start,rows.get('05').ast.holes[0].end);
  assert.equal(rows.get('05').context.env.c,'Real');
  assert.equal(rows.get('06').ast.kind,'Implies');
  assert.equal(rows.get('07').context.env.g,undefined);
  assert.equal(rows.get('07').context.env.c,undefined);
  assert.notDeepEqual(rows.get('02').context.scope,rows.get('08').context.scope);
  assert.deepEqual(rows.get('11').ast.holes.map(h=>h.role),['argument','witnessProperty']);
  assert.equal(rows.get('12').ast.kind,'Implies');
  if(expanded){
    assert.equal(rows.get('X05').ast.obligation,'Exists');
    assert.equal(rows.get('X05').ast.args[1].kind,'Relation');
    assert.equal(rows.get('X12').ast.operation,'adding');
    assert.equal(rows.get('X13').ast.args[1].kind,'Exhaustive');
    assert.deepEqual(c.env,base.env);
  }
}
const c=Object.freeze({env:Object.freeze({u:'Real',v:'Real',h:callable,k:callable})});
const guard=parse('If $h(u)<h(v)$,',c);
assert.equal(guard.context.pending.kind,'Guard');
const def=parse('then define $p(t) := h(t)-h(u)$.',guard.context);
assert.equal(def.context.env.p,callable);
assert.equal(guard.context.env.p,undefined);
assert.equal(read('If $a<b$, then $f(a)<f(b)$.').kind,'Implies');
assert.equal(read('If $a<b$, then define $q(t):=f(t)+y$.').kind,'Case');
assert.equal(read('Since $a<b$, we have $a+1<b+1$.').args.length,2);
assert.equal(read('From $a<b$ obtain $b>a$.').kind,'Infer');
assert.equal(read('It is false that $a=b$ and $a>b$ and $a<b$.').args[0].args[0].kind,'Not');
assert.equal(read('It is false that $a=b$ and $a>b$ and $a<b$.').args[0].args[1].kind,'And');
const pronoun=read('It is continuous on $[u,v]$.',c);
assert.deepEqual(pronoun.holes[0].candidates,['h','k']);
assert.equal(pronoun.holes[0].type,callable);
assert.equal(pronoun.holes[0].start,0);
assert.equal(pronoun.holes[0].end,2);
const hint='By a criterion (first, second) and $w>0$';
const advised=read(hint+', we have $a<b$.');
assert.equal(advised.hints[0].wording,hint);
sameMeaning(advised,read('We have $a<b$.'));
sameMeaning(read('It is continuous by subtraction.'),read('It is continuous.'));
sameMeaning(read('By an unknown method choose $x\\in(a,b)$ such that $f(x)=y$.'),
  read('Choose $x\\in(a,b)$ such that $f(x)=y$.'));
const vocab={name:'Supported',role:'predicate',phrase:'{f} is supported near {x}.',slots:{f:callable,x:'Real'}};
const custom={...base,vocabulary:[vocab]};
assert.equal(read('$f$ is supported near $a$.',custom).args[0].declaration,'Supported');
rejects('$f$ is supported near $a$.','Grammar',base);
rejects('$f$ is supported near $a$.','Ambiguous',{...base,vocabulary:[vocab,{...vocab,name:'AnotherSupport'}]});
rejects('Suppose that $a+1$.','TypeMismatch',base);
rejects('Suppose that $a$ is continuous.','TypeMismatch',base);
rejects('Let $a$ be a real number.','Rebound',base);
rejects('be a continuous function.','Continuation',base);
rejects('such that $a=b$.','Continuation',base);
rejects('By , $a=b$.','EmptyHint',base);
rejects('We have $a=b.','Delimiter',base);
rejects('We have $a=b$ and.','ExpectedProp',base);
rejects('A remarkable fact about symmetry.','Grammar',base);
rejects('We have $a=b$ because unicorns.','Grammar',base);
assert.equal(lex('  $f(a)$  is real.')[0].inner,3);
assert.equal(lex('By Lemma 3.3.7, $a=b$.')[2].value,'3.3.7');
console.log('Controlled English tests passed, including U03 with and without expansions.');
// Cross-fragment addresses and sibling-scope mutations.
{
  let ctx={vocabulary};
  const snapshots={};
  for(const s of [...proof.statementSteps,proof.commentary,...proof.steps]){
    const r=parse(s.cnl,ctx);snapshots[s.id]=r;ctx=r.context;
  }
  assert.equal(snapshots.T05.ast.args[0].args[0].origin,4);
  assert.equal(snapshots.T07.ast.args[0].origin,6);
  assert.equal(snapshots['07'].context.pendingWitness,undefined);
  rejects('Similarly, if $g(c)=0$,','Unbound',snapshots['06'].context);
  rejects('then define $g(x):=g(x)-y$.','RecursiveDefinition',snapshots['01'].context);
  rejects('then define $g(x):=f(z)-y$.','Unbound',snapshots['01'].context);
  rejects('This $f$ is the required witness.','TypeMismatch',snapshots['05'].context);
  rejects('Suppose $a$ is injective.','TypeMismatch',snapshots.T07.context);
  const witness='Lemma 2.4 gives $c\\in(a,b)$ such that $g(c)=0$.';
  assert.equal(parse(witness,snapshots['09'].context).context.env.c,'Real');
  rejects(witness,'Rebound',parse('Let $c$ be a real number.',snapshots['09'].context).context);
  assert.equal(read('Let $n$ be a positive integer.').constraints[0].predicate,'positive');
  const template={role:'predicate',phrase:'{f} is continuous on {S}.'};
  rejects('$f$ is continuous on $[a,b]$.','Ambiguous',{...base,vocabulary:[{...template,name:'A'},{...template,name:'B'}]});
}
