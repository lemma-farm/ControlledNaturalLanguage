'use strict';
// A presentation of the standalone language. Never use rendered text as input
// to the compiler. Every direct child span points back into the original string.
globalThis.MathematicalCNL=(()=>{
  const greek=new Map();
  for(const [letters,names] of [
    ['αβγδεζηθικλμνξπρστυφχψω','alpha beta gamma delta varepsilon zeta eta theta iota kappa lambda mu nu xi pi rho sigma tau upsilon varphi chi psi omega'],
    ['ΓΔΘΛΞΠΣΥΦΨΩ','Gamma Delta Theta Lambda Xi Pi Sigma Upsilon Phi Psi Omega']
  ])Array.from(letters).forEach((letter,i)=>greek.set(letter,'\\'+names.split(' ')[i]));
  const constants=new Map(Object.entries({
    'ℕ':'\\mathbb{N}','ℤ':'\\mathbb{Z}','ℚ':'\\mathbb{Q}','ℝ':'\\mathbb{R}',
    'ℂ':'\\mathbb{C}','𝕜':'\\mathbb{k}','∞':'\\infty','∅':'\\varnothing',
    '⊤':'\\top','⊥':'\\bot','ℝ≥0∞':'\\mathbb{R}_{\\ge 0}^{\\infty}',
    'Type*':'\\mathrm{Type}^{*}'
  }));
  const binary=new Map(Object.entries({
    '+':'+','-':'-','*':'\\cdot','/':'/','•':'\\bullet','×':'\\times',
    '=':'=','≠':'\\ne','<':'<','>':'>','≤':'\\le','≥':'\\ge',
    '∈':'\\in','∉':'\\notin','⊂':'\\subset','⊆':'\\subseteq',
    '∩':'\\cap','∪':'\\cup','∧':'\\wedge','∨':'\\vee',
    '↔':'\\leftrightarrow','→':'\\to','∘':'\\circ','∣':'\\mid'
  }));
  const forbidden=new Set(['fun','if','then','else','match','with','let','in','do','by','where','show','from','have','return','at','only']);
  const sub='₀₁₂₃₄₅₆₇₈₉';
  function identifier(s){
    if(typeof s!=='string')return null;
    if(constants.has(s))return constants.get(s);
    if(/^\d+(?:\.\d+)?$/.test(s))return s;
    const m=/^([A-Za-z][A-Za-z0-9_]*|[α-ωΓΔΘΛΞΠΣΥΦΨΩ])([₀-₉]*)('*)$/u.exec(s);
    if(!m||forbidden.has(m[1]))return null;
    const head=greek.get(m[1])||(/^[A-Za-z]$/.test(m[1])?m[1]:
      /^[A-Za-z][A-Za-z0-9_]*$/.test(m[1])?'\\mathrm{'+m[1].replaceAll('_','\\_')+'}':null);
    if(!head)return null;
    return head+(m[2]?'_{'+Array.from(m[2],d=>sub.indexOf(d)).join('')+'}':'')+m[3];
  }
  // Only ASCII identifiers from the allowlist above and fixed TeX fragments
  // reach KaTeX. An unsupported token rejects the *entire* mathematical span.
  function formula(raw,binder=false){
    if(raw.length>320)return null;
    const lex=/\s+|ℝ≥0∞|Type\*|[ℕℤℚℝℂ𝕜∞∅⊤⊥]|\d+(?:\.\d+)?|(?:[A-Za-z][A-Za-z0-9_]*|[α-ωΓΔΘΛΞΠΣΥΦΨΩ])[₀-₉]*'*|./gu;
    const ts=[];
    let adjacent=false;
    for(const [part] of raw.matchAll(lex)){
      // Do not split a single mixed-script Lean name into an application.
      if(adjacent&&identifier(part))return null;
      adjacent=!!identifier(part);
      if(part.trim())ts.push(part);
    }
    if(!ts.length||ts.length>90)return null;
    let pos=0;
    const peek=()=>ts[pos],take=()=>ts[pos++];
    const reject=()=>{throw new Error('Use original notation')};
    function expect(token){if(take()!==token)reject()}
    function nameList(){
      const out=[];
      while(pos<ts.length){
        const s=peek(),v=identifier(s);
        if(!v||(constants.has(s)&&s!=='𝕜')||/^\d/.test(s))break;
        out.push(v);take();
      }
      if(!out.length)reject();
      return out.join('\\;');
    }
    function names(){
      let out=nameList();
      if(peek()===':'){take();out+=' \\mathrel{:} '+expression()}
      return out;
    }
    function atom(){
      const t=take();
      if(t==='('){
        let inside=expression();
        if(peek()===':'){take();inside+=' \\mathrel{:} '+expression()}
        expect(')');return '\\left('+inside+'\\right)';
      }
      if(t==='‖'||t==='|'){
        const s=expression(t);
        expect(t);
        return t==='‖'?'\\left\\lVert '+s+'\\right\\rVert':'\\left|'+s+'\\right|';
      }
      const v=identifier(t);
      if(!v)reject();
      return v;
    }
    function expression(stop){
      let out='';
      while(true){
        while(peek()==='-'||peek()==='¬')out+=take()==='-'?'-':'\\neg ';
        const start=peek();
        if(start===undefined||start===stop)reject();
        let term=atom();
        // Lean application associates to the left. Keep each argument
        // explicit rather than displaying juxtaposition as multiplication.
        while(pos<ts.length&&(peek()==='('||identifier(peek()))){
          if(!identifier(start)||constants.has(start)||/^\d/.test(start))reject();
          term+=peek()==='('?atom():'\\left('+atom()+'\\right)';
        }
        if(peek()==='^'){
          take();
          const power=atom();
          term+='^{'+power+'}';
        }
        out+=term;
        if(!binary.has(peek()))break;
        out+=' '+binary.get(take())+' ';
      }
      return out;
    }
    try{
      let tex='';
      if(peek()==='⟨'){
        take();
        const items=[nameList()];
        while(peek()===','){take();items.push(nameList())}
        expect('⟩');tex='\\langle '+items.join(', ')+'\\rangle';
      }else if(binder&&['(','[','{'].includes(peek())){
        const groups=[];
        while(['(','[','{'].includes(peek())){
          const opening=take(),closing={'(':')','[':']','{':'}'}[opening];
          const inside=opening==='['&&ts[pos+1]!==':'?expression():names();
          expect(closing);
          groups.push('\\left'+(opening==='{'?'\\{':opening)+inside+
            '\\right'+(closing==='}'?'\\}':closing));
        }
        tex=groups.join('\\;');
      }else if(binder&&ts.some(t=>t===':'||binary.has(t))){
        // A bounded binder, such as x ∈ S, is an expression. A declared
        // variable list, such as x y : ℝ, must not become x(y).
        if(!ts.includes(':')&&identifier(ts[0])&&identifier(ts[1]))reject();
        tex=ts.includes(':')?names():expression();
      }else tex=binder?names():expression();
      return pos===ts.length?tex:null;
    }catch{return null}
  }
  function el(tag,cls,text){
    const node=document.createElement(tag);node.className=cls;
    if(text!==undefined)node.textContent=text;
    return node;
  }
  function term(raw,binder,plain){
    const tex=plain?null:formula(raw,binder);
    if(tex&&globalThis.katex?.renderToString){
      try{
        const span=el('span','math-cnl-term');
        span.innerHTML=globalThis.katex.renderToString(tex,{
          displayMode:false,trust:false,throwOnError:true,strict:'error',
          maxExpand:128,output:'htmlAndMathml'
        });
        span.title=raw;
        return span;
      }catch{/* Preserve the term verbatim if a font or command is unsupported. */}
    }
    return el('code','math-cnl-code',raw);
  }
  function present(line,raw,step){
    if(step?.kind==='Explain'){
      // Quoted prose may itself contain backticks, markup or line escapes.
      line.textContent=raw;return;
    }
    let cursor=0,i=0;
    const shift=step?.kind==='Choose'?1:0;
    for(const match of raw.matchAll(/\x60([^\x60]+)\x60/g)){
      const before=raw.slice(cursor,match.index),value=match[1];
      const edge=step?.connectives?.[i-shift];
      const binder=edge?edge.kind!=='Implies':
        (['Fix','Assume','Introduce','Choose','When','Define'].includes(step?.kind)&&i===0);
      if(edge){
        if(edge.argument!==value)throw new Error('CNL connective does not match the source');
        const phrase=el('span','math-cnl-connective',before);
        phrase.dataset.kind=edge.kind;line.append(phrase);
      }else line.append(before);
      line.append(term(value,binder,!step));
      cursor=match.index+match[0].length;i++;
    }
    line.append(raw.slice(cursor));
  }
  function render(source){
    const language=globalThis.CNLCompiler.language;
    const parsed=language.parse(source),frag=document.createDocumentFragment();
    const steps=[...parsed.prelude,...parsed.body];
    let start=0,active=false,i=0;
    while(start<source.length){
      const next=source.indexOf('\n',start),end=next<0?source.length:next;
      const raw=source.slice(start,end);
      const marker=['Context.','Argument.','End.'].includes(raw);
      if(marker)active=raw!=='End.';
      const step=active&&!marker?steps[i++]:null;
      if(active&&!marker&&(!step||(step.surface??language.surface(step))!==raw))
        throw new Error('CNL line does not match the parsed document');
      const line=el('span','math-cnl-line'+(step?'':' math-cnl-frame'));
      line.dataset.start=String(start);line.dataset.end=String(end);
      line.dataset.kind=step?.kind||'Frame';line.title=raw;
      present(line,raw,step);
      frag.append(line);
      if(next<0)break;
      frag.append('\n');start=end+1;
    }
    if(i!==steps.length)throw new Error('Missing CNL sentences');
    return frag;
  }
  return Object.freeze({render});
})();
