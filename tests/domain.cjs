'use strict';
// Exercise the extension directly, so a change in core routing cannot hide a
// regression. The tokenizer and expression parser are the production modules.
const assert=require('node:assert/strict');
const english=require('../parser/english.js'), math=require('../parser/math.js');
const domain=require('../parser/domain.js');
function run(text,env={}){
  const tokens=english.lex(text),hints=[],holes=[];
  if(['.',','].includes(tokens.at(-1)?.value))tokens.pop();
  const fail=(code,message,offset)=>{throw Object.assign(new Error(message),{code,offset});};
  const api={
    env,text,fail,
    math(t,expected){
      assert.equal(t.kind,'math');
      const a=math.parse(t.value,env,t.inner);
      if(expected==='Prop'&&a.type!=='Prop')fail('TypeMismatch','Expected proposition.',t.start);
      return a;
    },
    node:(kind,args,extra)=>({kind,args,type:'Prop',...extra}),
    hole(role,type,ts,at){const h={kind:'Hole',role,type,at};holes.push(h);return h;},
    hint(ts,placement){hints.push({wording:text.slice(ts[0].start,ts.at(-1).end),placement});}
  };
  return {ast:domain.parse(tokens,api),hints,holes};
}
function ok(text,kind,env){
  const {ast}=run(text,env);
  assert(ast,text);
  assert.equal(ast.kind,kind,text);
  return ast;
}
function reject(text,env){
  try{assert.equal(run(text,env).ast,null,text);}
  catch(e){if(!e.code||e.code==='ERR_ASSERTION')throw e;}
}
// These names, bounds and predicates are deliberately varied across tests.
const expr=ok('Assume for contradiction that $r$ is rational.','AssumeContradiction',{r:'Real'});
assert.equal(expr.args[0].kind,'Rational');
assert.equal(expr.args[0].args[0].name,'r');
ok('For a contradiction assume $a^2+9<b$.','AssumeContradiction');
ok('In the other case, suppose $t$ is nonzero.','Discourse');
ok('If $b>c$, then $a$ is at least $b$ and at most $d$.','Conditional');
ok('For each integer $k$ choose $z$ such that $z>k$ and $z<k+2$.','Forall');
ok('Select a cutoff $n_j$ with $n_j>j$.','Choose');
ok('Choose $u>0$ such that $x<u$ for every $x\\in X$.','Choose');
ok('Take $s$ satisfying $s^2<t$ whenever $t>1$.','Choose');
ok('Suppose there exists $z\\in S$ such that $z>0$.','Assume');
ok('Suppose $h$ and $g$ are injective.','Assume',{h:'Real → Real',g:'Real → Real'});
ok('Use strong induction on $m$.','Induct');
ok('Conclude by induction that $t_n\\ge n$.','InductionConclusion');
ok('The induction hypothesis gives $b_{i+1}>1$.','Apply');
ok('Apply the triangle inequality to obtain $|x+y|\\le |x|+|y|$.','Apply');
ok('Apply concavity to $p$ to infer $p<2$.','Apply');
ok('Since $a>0$, we obtain $a+b>b$.','From');
ok('From $x=3$ deduce $x^2=9$.','From');
ok('Substitution gives $1<0$.','Apply');
ok('Clear the denominator to get $p=q$.','Transform');
ok('Clear the denominator and square to obtain $r^2=3s^2$.','Transform');
ok('Write $x=p/q$ with relatively prime positive integers $p$ and $q$.','ReducedFractionRepresentation');
ok('An even integer has an even square, so $z^2$ is even.','From');
ok('The integer $r$ witnesses that $2r$ is even.','ParityWitness');
ok('Divide $y$ by $x$ to get $y=xk+t$ with $0\\le t<x$.','DivideWithRemainder');
ok('Define $g(u)=u^2+c$.','Define');
ok('Define $a_i$ inductively.','InductiveDefinition');
ok('Let $f$ be arbitrary.','Fix');
ok('Define $f_n$ using $f_{n-1}$ and so on.','Iterate');
ok('Assume $f$ maps $[0,1]$ to $[1,2]$.','Assume',{f:'Real → Real'});
ok('The function $g$ is the uniform limit of continuous functions and is therefore continuous.','Assert');
ok('Since $c<1$, $u_n$ is uniformly Cauchy.','From');
ok('The sequence $u_n$ converges uniformly on $[0,1]$ to $g$.','Assert');
ok('Suppose $x_n$ converges pointwise to $y$ on $A$.','Assume');
ok('Suppose $a_n$ tends to zero.','Assume');
ok('Assume $f$ is differentiable and its derivative is $3x^2$.','Assume');
ok('To show that $u$ solves (8.14),','Goal');
ok("Integrate the equation $h'(s)=G(s,h(s))$, $h(1)=3$.",'Integrate');
ok('Write (3.17) as the integral equation $v(x)=c+\\int_1^x f(t)\\,dt$.','Reformulate');
ok('Taking the supremum on the left-hand side gives $r\\le 7$.','SupremumBound');
const bare=run('Assume $b>0$.');
const guided=run('Assume $b>0$ (left as an exercise).');
assert.deepEqual(guided.ast,bare.ast);
assert.deepEqual(guided.hints,[{placement:'suffix',wording:'(left as an exercise)'}]);
const continued=run('$$\\leq 7a\\quad\\text{(by monotonicity)}$$');
assert.equal(continued.holes[0].role,'previousExpression');
assert.equal(continued.ast.args[0].op,'≤');
assert.equal(continued.hints[0].wording,'\\text{(by monotonicity)}');
assert.deepEqual(continued.ast,run('$$\\leq 7a$$').ast);
const different=run('$$= f(x) = q$$');
assert.equal(different.ast.args[0].args[1].kind,'Relation');
for(const t of [
  'Suppose $x+3$.', 'Choose $x+1$ such that $y=0$.',
  'Choose $z$ such that $z+1$.','Apply the triangle inequality to obtain $f$.',
  'If $x+y$, then $x=1$.','Assume for contradiction that $x$.',
  'Define $x<2$.','Define $f(1)=1$.','Define $f(x,x)=x$.','Define $g(x)=g(x)+1$.',
  'Write $a=u/v$ with relatively prime positive integers $v$ and $u$.',
  'Write $a=u+v$ with relatively prime positive integers $u$ and $v$.',
  'Since $x>2$, this opaque sentence is a proposition.',
  'Conclude that $x>1$ and unparsed remainder.', 'Apply some mysterious stuff to obtain $a=b$.',
  'Use induction on $x=y$.', 'Define $f$ using $g$ and so on.',
  'Suppose $h$ converges uniformly to $x=y$.','Assume @ is even.',
  'Suppose $g$ maps $x=1$ to $B$.', 'We have $a=1$ by unsupported advice.',
  'Assume $x>2$ and.', 'Select $y$ such that.', 'If $x>1$, then.',
  'A totally arbitrary sentence.', 'Assume $x$ is at least $y>3$.'
])reject(t);
reject('Assume $r$ is even.',{r:'Real'});
reject('Assume $r$ is injective.',{r:'Int'});
reject('Suppose $f$ maps $A$ to $B$.',{A:'Nat'});
reject('Assume $h$ is nonnegative.',{h:'Set Real'});
reject('Fix an integer $r$.',{r:'Real'});
console.log('Domain syntax, roles, explicit holes and advisory erasure passed.');
// Explanatory and modal constructions use the same role grammar with new
// equation numbers and objects. A plan or hope must not assert its content.
const strategy=ok('We try to insert approximations to a solution into the left-hand side of (7.4) to get improved approximations on the right-hand side of (7.9).','Strategy');
assert.equal(strategy.type,'Explanation');
assert.equal(strategy.args[0].args[1].args[0].name,'7.9');
ok('We hope that the series converges and solves (4.2).','Hope');
ok('Call the following technique Newton iteration.','NameTechnique');
ok('Call the individual vectors $v_n$ the Jacobi iterates.','NameIterates');
ok('The translation preserves the first-variable Lipschitz bound and has inverse $s=t-c$.','PreservesLipschitz');
ok('Since $J$ contains distinct values $a,b$, apply the Lipschitz estimate to this pair to obtain $K>0$.','From');
ok('The bound $3r^k$ tends to zero independently of $z$, giving one cutoff for all points.','Then');
ok('Interchanging $i$ and $j$ preserves the magnitude of the difference by invariance under negation.','From');
ok('Rewrite the inequality as $(2-r)v>0$, where the first factor is nonnegative and the second is positive.','RewriteWithSigns');
reject('Call the following technique potato iteration.');
reject('We hope that the sequence converges and solves (garbage).');
reject('Rewrite the inequality as $a+b>0$, where the first factor is positive and the second is positive.');
reject('Since $J$ contains distinct values $a=b$, apply the Lipschitz estimate to this pair to infer $K>0$.');
reject('The bound $x=1$ tends to zero independently of $w$, giving one cutoff for all points.');
const corpus=require('../parser/corpus.js'),alignment=require('../alignment.js');
const doc=alignment.prepare(require('../proofs/U08.json'));
for(const mode of ['cnl','expandedCnl']){
  const records=corpus.analyze(doc,require('../definitions/U08.json'),require('../vocabulary.json'),mode);
  let formulas=0,continuations=0;
  for(const [id,record] of records){
    const step=doc.byId.get(id);
    assert(record.ast,[mode,id,record.diagnostic?.message].join(' '));
    const nodes=[];
    function visit(n){
      if(!n||typeof n!=='object'||['PreviousExpression','Hole','Hint'].includes(n.kind))return;
      if(n.kind)nodes.push(n);
      for(const [k,v] of Object.entries(n))
        if(!['guard','visible','origin','scope','hints','holes'].includes(k))visit(v);
    }
    visit(record.ast);
    for(const token of english.lex(step.cnl).filter(x=>x.kind==='math')){
      formulas++;
      assert(nodes.some(a=>a.start>=token.inner && a.end<=token.inner+token.value.length&&a.end>a.start),
        mode+' '+id+' missing math syntax for '+token.value);
    }
    if(step.hint)assert(record.ast.hints.some(h=>h.wording===step.hint.wording),mode+' '+id+' missing hint');
    for(const calc of nodes.filter(n=>n.kind==='CalculationContinuation')){
      continuations++;
      assert.equal(calc.args[0].kind,'PreviousExpression');
      assert.equal(calc.args[0].atom,record.before.index);
      assert(calc.args[0].expression?.kind);
      assert.match(step.cnl.slice(calc.operatorSpan.start,calc.operatorSpan.end),/^(=|\\leq)$/);
      assert(calc.args[1].kind);
    }
  }
  assert.equal(continuations,8);
  assert.equal(formulas,mode==='cnl'?105:167);
  console.log(mode,records.size,'clauses,',formulas,'formula spans,',continuations,'calculation references');
}
