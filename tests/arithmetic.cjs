'use strict';
// Synthetic clauses exercise the grammar in isolation. No proof file or
// annotations are available to the parser in this test.
const assert=require('node:assert/strict');
const {lex}=require('../parser/english.js'), M=require('../parser/math.js');
const grammar=require('../parser/arithmetic.js');
function run(text,prior={}){
  const before=JSON.stringify(prior);
  const c={...prior,index:(prior.index||0)+1,env:{...prior.env},scope:[...(prior.scope||[])]};
  const tokens=lex(text),hints=[],holes=[];
  if(['.',',',';'].includes(tokens.at(-1)?.value))tokens.pop();
  function fail(code,message,offset){throw Object.assign(new Error(message),{code,offset});}
  const api={
    env:c.env,text,context:c,fail,
    math(t,want){
      assert.equal(t.kind,'math');
      const n=M.parse(t.value,c.env,t.inner);
      if(want==='Prop'&&n.type!=='Prop')fail('TypeMismatch','Expected proposition.',t.inner);
      return n;
    },
    node:(kind,args=[],extra={})=>({kind,args,type:'Prop',start:0,end:text.length,...extra}),
    hole(role,type,ts,at){
      const h={kind:'Hole',role,type,start:ts[0]?.start??at,end:ts.at(-1)?.end??at};
      holes.push(h);return h;
    },
    hint(ts,placement){hints.push({wording:text.slice(ts[0].start,ts.at(-1).end),placement});}
  };
  const ast=grammar.parse(tokens,api);
  assert.equal(JSON.stringify(prior),before,'A parse may not mutate its input.');
  if(!ast){assert.deepEqual(holes,[]);assert.deepEqual(hints,[]);}
  return {ast,context:c,hints,holes};
}
const rejects=(s,code,c)=>assert.throws(()=>run(s,c),e=>e.code===code&&Number.isInteger(e.offset));
const root={env:{z:'Real'}};
const outer=run('The number $z$ is irrational.',root);
assert.equal(outer.ast.args[0].kind,'Irrational');
const assumption=run('Suppose for contradiction that it is not true that $z$ is irrational.',outer.context);
assert.equal(assumption.ast.args[0].kind,'Not');
assert.equal(assumption.context.scope.length,1);
const represented=run(String.raw`Thus there exist integers $m$ and $n$ such that $$\tag{13.7}z=\frac mn.$$`,assumption.context);
const ctx=represented.context;
assert.deepEqual(ctx.env,{...root.env,m:'Int',n:'Int'});
assert.equal(represented.ast.args.at(-1).label,'13.7');
assert.equal(represented.ast.args.at(-1).punctuation,'.');
assert.equal(run('Choose the fraction in reduced form.',ctx).ast.args[0].atom,ctx.index);
assert.equal(run('Write this fraction in reduced form.',root).holes[0].role,'fraction');
const standAlone=run('There exists an integer $r$ such that $r=17$.',root);
assert.equal(standAlone.ast.introduced,false);
assert.deepEqual(standAlone.context.env,root.env);
assert.equal(standAlone.ast.args.at(-1).args[0].type,'Int');
assert.equal(run('There exists an integer $r$ such that $r>7$.',root).ast.args.at(-1).op,'>');
assert.equal(run('Apply Theorem 2 to $f$.',{env:{f:'Real → Real'}}).ast,null);
const both=run('$m$ and $n$ are not both odd.',ctx);
assert.equal(both.ast.args[0].kind,'Not');
assert.deepEqual(both.ast.args[0].args[0].args.map(a=>a.kind),['Odd','Odd']);
const square=run('Square both sides of Equation (13.7) to obtain $z^2=m^2/n^2$.',ctx);
assert.equal(square.ast.args[0].label,'13.7');
assert.equal(square.ast.args[0].atom,ctx.index);
assert.equal(square.ast.method,'Square');
const rearrange=run('Multiply the squared equation by $n^2$ to get $z^2n^2=m^2$.',square.context);
assert.equal(rearrange.ast.args[0].atom,square.context.index);
assert.equal(rearrange.ast.args[1].kind,'Power');
assert.equal(run('Cube both sides of Equation 49 to obtain $p^3=q^3$.').ast.args[0].label,'49');
const alt=run('Substituting the value of $m$ into Equation 13.7 yields $z=8/n$.',ctx);
assert.equal(alt.ast.args[1].atom,ctx.index);
assert.deepEqual(alt.holes.map(h=>h.role),['substitutedValue']);
const local=run('Since $m$ is odd, there exists an integer $t$ such that $m=2t+1$.',ctx);
assert.equal(local.context.env.t,'Int');
assert.equal(local.ast.args[1].args.at(-1).args[1].type,'Int');
const prior=run('Since $n$ is odd, we conclude that $m$ is even.',local.context);
const recalled=run('We previously deduced that $m$ is even.',prior.context);
assert.equal(recalled.ast.args[1].atom,prior.context.index);
assert.equal(run('We previously deduced that $m$ is odd.',prior.context).holes[0].role,'earlierClaim');
assert.equal(run('By contradiction, reject the assumption that $z$ is rational.',prior.context).ast.discharged,false);
const clash=run('Thus we have a contradiction that $m$ is odd and $m$ is even.',prior.context);
assert.equal(clash.ast.status,'asserted');
const wrong=run('By contradiction, reject the assumption that $z+1$ is rational.',clash.context);
assert.equal(wrong.ast.discharged,false);
assert.equal(wrong.context.scope.length,1);
const closed=run('By contradiction, reject the assumption that $z$ is rational.',clash.context);
assert.equal(closed.ast.discharged,true);
assert.deepEqual(closed.context.env,root.env);
assert.deepEqual(closed.context.scope,[]);
assert.equal(run('Cube both sides of Equation 13.7 to get $x^3=y^3$.',closed.context).holes[0].role,'equation');
const advised=run('By Lemma 3.4, if $t^3$ is odd then $t$ is odd.',local.context);
assert.equal(advised.ast.kind,'Implies');
assert.deepEqual(advised.hints,[{wording:'By Lemma 3.4',placement:'prefix'}]);
assert.deepEqual(advised.context.arithmetic,local.context.arithmetic);
const application=run('Apply Proposition 12.3 to $m$ as before to $n$.',ctx);
assert.equal(application.hints[0].wording,'Proposition 12.3');
assert.deepEqual(application.ast.args.map(a=>a.name),['m','n']);
const implicit=run('For an even integer $2r$, the square is $4r^2$ and hence even.');
assert.equal(implicit.ast.args.at(-1).role,'integerParameter');
assert.equal(implicit.context.env.r,undefined);
assert.equal(run('Use the integer $t$ as a witness that $2t$ is even.',local.context).ast.kind,'ParityWitness');
assert.equal(run('Cancel $7$ from $7u=7v$ to get $u=v$.').ast.method,'Cancel');
rejects('Thus there exist integers $q$ and $q$ such that $q=4$.','Rebound');
rejects('Then there exists an integer $n$ such that $n=9$.','Rebound',ctx);
rejects('There exists an integer $u+2$ such that $u=3$.','ExpectedName');
rejects('Thus $z$ is even.','TypeMismatch',root);
rejects('Hence $F$ is rational.','TypeMismatch',{env:{F:'Real → Real'}});
rejects('Cancel $9$ from $m<n$ to obtain $n=m$.','ArithmeticEquation');
rejects('Square both sides of Equation 4 to get $u+2$.','TypeMismatch');
rejects(String.raw`Hence $$\tag{13.7}m=n.$$`,'DuplicateLabel',ctx);
for(const s of [
  'Can we assume that $m$ is odd?', 'The author discussed why $t$ is odd.',
  'In the future, prove that $n$ is even.', 'A random remark about fractions.',
  'Since both terms cannot be even, consider a vague alternative.',
  'Suppose for contradiction that $z$ is irrational or perhaps something else.',
  'Cube both sides of Equation (4.8 to get $m=n$.',
  'By Lemma 9, if $r$ is odd then $s$ is even and.',
  'For every sequence $x_n$ take an arbitrary subsequence.'
])assert.equal(run(s).ast,null,s);
console.log('Arithmetic scope, local equations, arithmetic transformations, omissions and advisory citations passed.');
