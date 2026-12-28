'use strict';
const {language,compiler,example}=CNLCompiler;
const get=id=>document.getElementById(id);
const input=get('input'),out=get('output'),statusBox=get('status'),table=document.querySelector('#trace tbody');
function row(parent,values){
 const r=parent.insertRow();
 for(const text of values){const el=document.createElement('code');el.textContent=text;r.insertCell().append(el)}
}
for(const item of [
 ['Fix `(x : α)`.','Fix','(x : α) in the theorem header'],
 ['Assume `(h : P)`.','Assume','(h : P) in the theorem header'],
 ['We must show `P`.','Show',': P := by'],
 ['for every `x : α`, …','Forall','∀ x : α, …'],
 ['there exists `x : α` such that …','Exists','∃ x : α, …'],
 ['if `P`, then …','Implies','P → …'],
 ['Define `f : α` as `t`.','Define','def f : α := t in context, let f : α := t inside an argument'],
 ['We have `P`.','Have','have step_n : P'],
 ['We have `h : P`.','Have','have h : P'],
 ['Choose `⟨x, h⟩` such that `P`.','Choose','choose ⟨x, h⟩ : P'],
 ['Prove `h : P`.','Claim','claim h : P :=  (open subproof)'],
 ['Introduce `x h`.','Introduce','intro x h'],
 ['When `h : P`, show `Q`.','When','claim step_n : (P) → (Q) :=  followed by intro h'],
 ['Suffices `P`.','Suffices','suffices P'],
 ['Explanation "text".','Explain','Hint "text"'],
 ['Conclude.','Conclude','conclude'],
 ['End proof.','End','Return to the enclosing indentation']
])row(get('rules'),item);
let result,spans=[];
function select(){
 if(!result)return;
 const i=spans.findIndex(([a,b])=>input.selectionStart>=a&&input.selectionStart<=b);
 const ranges=result.trace[i]?.ranges||[];
 out.replaceChildren();let start=0;
 for(const r of ranges){
  const m=document.createElement('mark');m.textContent=result.code.slice(r.start,r.end);
  out.append(result.code.slice(start,r.start),m);start=r.end;
 }
 out.append(result.code.slice(start));
 const mark=out.querySelector('mark');
 if(mark){const y=mark.getBoundingClientRect().top-out.getBoundingClientRect().top;if(y<0||y>out.clientHeight-32)out.scrollTop+=y-out.clientHeight/3}
}
function compile(){
 table.replaceChildren();result=null;spans=[];get('save').disabled=true;
 try{
  const tree=language.parse(input.value);result=compiler.compile(tree);
  let loc=0;
  for(const [i,t] of [...tree.prelude,...tree.body].entries()){
   const start=input.value.indexOf(t.surface,loc);loc=start+t.surface.length;spans.push([start,loc]);
   row(table,[t.kind+(t.connectives||[]).map(x=>' / '+x.kind).join(''),t.surface,result.trace[i].ranges.map(r=>r.line).join(', ')||'Close scope']);
  }
  statusBox.className='';statusBox.textContent=spans.length+' operations · '+compiler.version+' · Generated locally. Lean has not checked this edit.';
  get('save').disabled=false;select();
 }catch(e){result=null;out.replaceChildren();statusBox.className='bad';statusBox.textContent=e.message;table.replaceChildren()}
}
function restore(){input.value=example;input.setSelectionRange(0,0);compile()}
get('file').onchange=async e=>{const f=e.target.files[0];if(f){input.value=await f.text();compile()}};
get('reset').onclick=restore;input.oninput=compile;input.onselect=select;input.onclick=select;input.onkeyup=select;
get('save').onclick=()=>{
 if(!result)return;
 const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([result.code],{type:'text/plain'}));a.download='reading.lean';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),1000);
};
restore();
