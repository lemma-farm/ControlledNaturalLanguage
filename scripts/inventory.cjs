'use strict';
// Run with Node from any directory. No download and no author strings in the outputs.
// node scripts/inventory.cjs --write     rebuild both artifacts from the local readings
// node scripts/inventory.cjs --check     compare against a complete local rebuild
// node scripts/inventory.cjs --verify    validate the public artifact without source files
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const root=path.resolve(__dirname,'..'),file=name=>path.join(root,name);
const read=name=>JSON.parse(fs.readFileSync(file(name),'utf8'));
const out='grammar/inventory.json',report='grammar/index.html';
const A=require('../alignment.js'),C=require('../parser/corpus.js'),types=require('../vocabulary.json');
const levels=['U','G','R'],views=['author','controlled'],keys=['parsed','contextual','unsupported'];
const byKey=(a,b)=>a<b?-1:a>b?1:0;
const scopedExtension={forallFront:'forEach',hypothesis:'supposing',goal:'weShow',letvalue:'weDefine',define:'weDefine',reason:'weHave … because',invoke:'weApply',witness:'takeWitness',cases:'distinguish',correspondence:'respectively',chain:'recordLinks',displayTarget:'citeLink'};
const routes={
  have:['HumanProof','have','State a local fact with optional name, string and using terms. A prose reason still needs a resolved argument.'],
  claim:['HumanProof','claim','State a local assertion and supply its proof as a tactic sequence.'],
  conclude:['HumanProof','conclude','Finish a goal, optionally specifying its proposition. A transition word alone does not close a goal.'],
  choose:['HumanProof','choose','Eliminate an existential into a pattern. This is different from providing a witness for an existential goal.'],
  suffices:['HumanProof','suffices','Replace a goal by a sufficient proposition and retain the implication obligation.'],
  fix:['HumanProof','fix','Introduce named universal binders against an existing target.'],
  intro:['HumanProof','intro','Introduce a name with a binder predicate against an existing target.'],
  calc:['HumanProof','calc','Link at least two comparisons. A lexical relation chain still needs typed endpoints and a valid composition rule.'],
  let:['Lean tactic','let','A local definition can use Lean’s ordinary let tactic.'],
  witness:['Lean tactic','refine / exact','Supply a witness and prove its property. HumanProof choose has the opposite direction.'],
  cases:['Lean tactic','cases / by_cases','Split supported data, hypotheses or alternatives. Check exhaustiveness and the scope of each branch.'],
  induction:['Lean tactic','induction','Select a motive, base and induction hypotheses.'],
  apply:['Lean tactic','apply / exact','Resolve a named result and instantiate its arguments before use.'],
  rewrite:['Lean tactic','rw','Identify an equality, its direction, the occurrence and the target.'],
  logic:['Lean tactic','constructor / intro','Split a logical target or introduce an assumption, according to its type.'],
  contradiction:['Lean tactic','by_contra / contradiction','Open a negated target or close contradictory hypotheses.'],
  none:['No direct form','—','Requires discourse interpretation, mathematical elaboration or no proof action.']
};
// Predicates range over normalized words with complete math runs replaced by @.
// They do not read editorial operations, record IDs, parser results or source headings.
const patterns=[];
function group(axis,items){
  for(const [id,label,route,test] of items){
    assert(routes[route]);assert(!patterns.some(r=>r.id===id));
    patterns.push({id,label,axis,route,test:test instanceof RegExp?x=>test.test(x.words):test});
  }
}
group('Introduction and scope',[
 ['binder','Initial binder or assumption','intro',/^(?:let|assume|suppose|fix|define|choose|take)\b/],
 ['let','Initial let','fix',/^let\b/],
 ['letBe','Let with a copular complement','fix',/^let\b.*\bbe\b/],
 ['hypothesis','Initial assume or suppose','intro',/^(?:assume|suppose|assuming|supposing)\b/],
 ['choose','Initial choose, pick or select','choose',/^(?:choose|pick|select)\b/],
 ['fix','Initial fix or take','fix',/^(?:fix|take)\b/],
 ['definition','Definition or naming cue','let',/\b(?:define|defines|defined|denote|denotes|denoted|write|called)\b|^(?:put|set|name)\b/],
 ['define','Initial define','let',/^define\b/],
 ['letvalue','Let, set or define with an assignment','let',x=>/^(?:let|define|set|put)(?![A-Za-z])/.test(x.words)&&x.math.some(m=>/(?:=|\\(?:coloneqq?|defeq)(?![A-Za-z]))/.test(m))],
 ['forall','Universal phrase','fix',/\bfor (?:each|all|any|every)\b/],
 ['forallFront','Fronted universal phrase','fix',/^for (?:each|all|any|every)\b/],
 ['forallTail','Noninitial universal phrase','fix',/^.+\bfor (?:each|all|any|every)\b/],
 ['exists','Existential phrase','choose',/\bthere (?:exists?|are|is)\b/],
 ['unique','Uniqueness or unique existence','logic',/\b(?:unique(?:ly|ness)?|exactly one|one and only one)\b/],
 ['suchThat','Property restriction','intro',/\b(?:such that|satisfying|subject to|for which)\b/],
 ['mixedScope','Universal and existential cues together','none',x=>/\bfor (?:each|all|any|every)\b/.test(x.words)&&/\b(?:there (?:exists?|are|is)|some|exists?)\b/.test(x.words)],
 ['witness','Witness construction cue','witness',/\b(?:witness|exhibit|it suffices to find|it is enough to take|we can take|we may take|it suffices to take)\b/],
 ['if','Any if, including iff phrasing','intro',/\bif\b/],
 ['ifThen','If followed by then in one atom','intro',/\bif\b.*\bthen\b/],
 ['ifOpen','Initial if without a following then','intro',/^if\b(?!.*\bthen\b)/],
 ['then','Initial then','have',/^then\b/],
 ['iff','Biconditional cue','logic',/\b(?:if and only if|iff|equivalent to|conversely)\b/],
 ['nested','Multiple conditional cues','none',/\bif\b(?! and only if\b).*\bif\b/],
 ['andOr','Alternative or conjunction between formulas','logic',/@(?:,)? (?:and|or) @/]
]);
group('Proof moves',[
 ['reason','By, because or since','have',/\b(?:by|because|since)\b/],
 ['leadingReason','Reason at the start','have',/^(?:by|since|because)\b/],
 ['trailingReason','Reason after a formula','have',/@.*\b(?:by|because|since)\b/],
 ['parenthetical','Parenthetical reason in prose or TeX','have',x=>/\(\s*(?:by|since|because|using)\b/.test(x.words)||x.math.some(m=>/\\text\s*\{\s*\(\s*(?:by|since|because|using)\b/i.test(m))],
 ['citation','Numbered or bracketed reference','apply',x=>/\b(?:theorem|proposition|lemma|exercise|corollary|definition|equation|section|figure|remark|claim|part)\s+(?:\d|[a-z]\.\d|@|\()|\[(?:\d|[a-z]{2,}\d)|\(\d+(?:\.\d+)+\)/.test(x.words)||x.math.some(m=>/\\(?:ref|eqref|cite)(?![A-Za-z])/.test(m))],
 ['invoke','Initial use, apply or invoke','apply',/^(?:use|apply|invoke)\b/],
 ['claim','Explicit claim or assertion','claim',/\b(?:claim|assert|assertion|we show that|we prove that)\b/],
 ['goal','Prove, show or suffice','suffices',/\b(?:prove|show|suffices?)\b/],
 ['reduction','Sufficiency or remaining subgoal','suffices',/\b(?:suffices?|sufficient to|enough to|remains to|need only|reduce to)\b/],
 ['conclusion','Initial conclusion marker','conclude',/^(?:thus|hence|so|therefore|consequently|conclude|it follows)\b/],
 ['induction','Induction, base or inductive step','induction',/\b(?:induction|inductively|inductive|base case|induction hypothesis)\b/],
 ['cases','Case or alternative branch','cases',/\b(?:cases?|otherwise|either|on the other hand)\b/],
 ['contradiction','Contradiction or impossibility','contradiction',/\b(?:contradict(?:s|ion|ing)?|impossible|absurd|absurdity)\b/],
 ['rewrite','Rewrite, substitution or replacement','rewrite',/\b(?:rewrit(?:e|ing)|substitut(?:e|ion|ing)|replac(?:e|ing)|plugging|rearranging)\b/],
 ['wlog','Without loss or symmetry','none',/\b(?:without loss|w\.?l\.?o\.?g\b|by symmetry|symmetrically)\b/],
 ['limit','Limit, convergence or continuity cue','none',/\b(?:limit|limits|taking limits|tends to|converg(?:ence|e|es|ent|ing)|continuity|continuous)\b/]
]);
group('Discourse and special cases',[
 ['correspondence','Ordered correspondence','none',/\brespectively\b/],
 ['displayTarget','Relative line or comparison reference','none',/\b(?:first|second|third|fourth|last|middle|previous|preceding|final|next) (?:line|step|display|inequality|equality|identity|equation|bound|estimate)s?\b/],
 ['counterfactual','Modal or counterfactual cue','none',/\b(?:would|might|could|otherwise|were to)\b/],
 ['dependency','Dependence or independence phrase','none',/\b(?:depends?(?: only)? on|depending(?: only)? on|independent(?:ly)? of|does not depend on)\b/],
 ['reference','Anaphoric opening','none',/^(?:this|that|these|those|it|the latter|the former|as above|as before)\b/],
 ['parallel','Analogy or repetition','none',/\b(?:similarly|likewise|analogously|same argument|similar argument|repeating|as before)\b/],
 ['question','Question outside math','none',/\?/],
 ['omission','Deferred proof or verification cue','none',/\b(?:left (?:as|to|for)|omit(?:ted)?|leave (?:it|this|the proof)|reader|exercise|verify)\b/],
 ['algorithm','Algorithm or pseudocode cue','none',/\b(?:algorithm|procedure|pseudocode|loop|while|return|repeat until|input|output)\b/],
 ['cueOnly','No inline or displayed math','none',x=>!x.math.length],
 ['formulaOnly','One formula without prose','none',/^@[\s,.;:]*$/],
 ['fragment','Terminal comma or semicolon','none',/[,;]$/],
 ['display','Displayed math','none',x=>x.display],
 ['multiple','At least three formulas','none',x=>x.math.length>=3]
]);
group('Formula structures',[
 ['relation','Top-level comparison in a math run','have',x=>x.links.some(a=>a.length)],
 ['chain','At least two top-level comparisons in one run','calc',x=>x.links.some(a=>a.length>=2)],
 ['mixedChain','Different comparison signs in one chain','calc',x=>x.links.some(a=>new Set(a).size>1)],
 ['continuation','Formula starts with a comparison','calc',x=>x.lead],
 ['eqOnly','One top-level equality and no prose','have',x=>/^@[\s,.;:]*$/.test(x.words)&&x.links[0]?.join('')==='='],
 ['membership','Membership or set containment','intro',x=>x.math.some(m=>/\\(?:in|notin|subset(?:eq)?|supset(?:eq)?)(?![A-Za-z])|[∈∉⊂⊆⊃⊇]/.test(m))],
 ['symbolQuant','Symbolic quantifier','intro',x=>x.math.some(m=>/\\(?:forall|exists|nexists)(?![A-Za-z])|[∀∃∄]/.test(m))],
 ['symbolImp','Symbolic implication or equivalence','logic',x=>x.math.some(m=>/\\(?:iff|implies|Rightarrow|Leftrightarrow|Longrightarrow|Longleftrightarrow)(?![A-Za-z])|[⇒⇔]/.test(m))],
 ['indexBind','Sum, product or integral','none',x=>x.math.some(m=>/\\(?:sum|prod|int|iint|iiint|oint|bigcup|bigcap)(?![A-Za-z])|[∑∏∫]/.test(m))],
 ['symbolLimit','Limit notation','none',x=>x.math.some(m=>/\\(?:lim|liminf|limsup)(?![A-Za-z])/.test(m))],
 ['piecewise','Cases environment','cases',x=>x.math.some(m=>/\\begin\{[dr]?cases\}/.test(m))],
 ['alignment','Multirow or aligned display','none',x=>x.math.some(m=>/\\begin\{(?:aligned|align\*?|array|gathered|split|matrix|pmatrix|bmatrix)\}|\\\\/.test(m))],
 ['map','Arrow notation','none',x=>x.math.some(m=>/\\(?:to|mapsto|longmapsto|rightarrow|longrightarrow|hookrightarrow|twoheadrightarrow)(?![A-Za-z])|[→↦]/.test(m))]
]);
group('Discourse and special cases',[
 ['reuse','Proof reuse with replacements','none',/\b(?:replac(?:ing|e)|interchang(?:e|ing)|swap(?:ping)?|substitut(?:ing|e))\b.*\b(?:by|for|with|and|everywhere)\b/],
 ['extremal','Extremal choice cue','choose',/\b(?:least|greatest|minimum|maximum|minimal|maximal|smallest|largest|shortest|longest)\b/],
 ['algorithmGuard','Loop, stop or restart cue','none',/\b(?:while|until|as long as|stop(?:s|ping)?|restart|repeat)\b/],
 ['guardedDefinition','Biconditional with a naming cue','let',x=>/\b(?:if and only if|iff)\b/.test(x.words)&&/\b(?:define|defines|defined|say|call|called|write|means)\b/.test(x.words)]
]);
// A scan of relation tokens outside groups. This deliberately does not attempt
// expansion of TeX macros or prove that adjacent relation signs can be composed.
function comparisons(tex){
  const seq=[],stack=[];let lead=false,seen=false;
  const aliases={le:'≤',leq:'≤',ge:'≥',geq:'≥',lt:'<',gt:'>',subset:'⊂',subseteq:'⊆',supset:'⊃',supseteq:'⊇',ne:'≠',neq:'≠',equiv:'≡',approx:'≈',sim:'∼',cong:'≅'};
  const s=tex.replace(/\\(?:begin|end)\{(?:align\*?|aligned|gathered|split)\}/g,'').replace(/\\(?:quad|qquad|enspace|thinspace|displaystyle|left|right)\b|\\[,!;: ]|[&\s]/g,' ');
  for(const [x] of s.matchAll(/\\[a-zA-Z]+|\\.|<=|>=|[^\s]/gu)){
    if(x==='\\\\'){seq.push('|');continue}
    if(['{','(','[','\\{','\\langle','\\lvert','\\lVert'].includes(x)){stack.push(x);seen=true;continue}
    if(['}',')',']','\\}','\\rangle','\\rvert','\\rVert'].includes(x)){stack.pop();continue}
    if(stack.length)continue;
    if(x===','||x===';'||x==='\\text'){seq.push('|');continue}
    const a=x.startsWith('\\')?aliases[x.slice(1)]:x==='<='?'≤':x==='>='?'≥':x;
    if(a&&/^[=<>≤≥⊂⊆⊃⊇≠≡≈∼≅]$/.test(a)){if(!seen)lead=true;seq.push(a)}
    seen=true;
  }
  return {runs:seq.join('').split('|').filter(Boolean).map(s=>[...s]),lead};
}
function inspect(text){
  const math=[];let display=false;
  const words=text.normalize('NFC').replace(/\$\$([\s\S]*?)\$\$|\$([^$]+)\$/g,(_,d,i)=>{
    if(d!==undefined)display=true;math.push(d??i);return ' @ ';
  }).trim().replace(/\s+/g,' ').replace(/ +([,.;:?!])/g,'$1').toLowerCase();
  const c=math.map(comparisons);
  const links=c.flatMap(x=>x.runs);
  return {words,math,links,display,lead:Boolean(c[0]?.lead&&words.startsWith('@'))};
}
// A finite vocabulary of grammatical cues, never data-derived open-class words.
// A frame is induced by its opening class, first two function cues (if any),
// number of math runs, first relation profile, and terminal punctuation class.
const cues={
  let:'let',assume:'assume',suppose:'assume',fix:'fix',take:'take',consider:'consider',choose:'choose',pick:'choose',define:'define',set:'define',
  if:'if',then:'then',since:'reason',by:'reason',because:'reason',therefore:'infer',thus:'infer',hence:'infer',so:'infer',consequently:'infer',
  and:'and',or:'or',but:'but',where:'where',whenever:'when',when:'when',that:'that',as:'as',which:'relative',whose:'relative',
  for:'for',all:'all',any:'any',every:'every',each:'each',some:'some',there:'there',exists:'exists',exist:'exists',
  be:'be',is:'be',are:'be',we:'we',it:'it',this:'this',these:'this',the:'article',a:'article',an:'article',
  apply:'apply',use:'apply',show:'goal',prove:'goal',suffices:'goal',claim:'claim',conclude:'conclude',obtain:'obtain',case:'case',proof:'proof'
};
function frame(x){
  const words=x.words.match(/@|[a-z]+/g)||[];
  const classify=w=>w==='@'?'M':Object.hasOwn(cues,w)?cues[w]:'content';
  const first=words[0]?classify(words[0]):'other';
  const second=words[1]?classify(words[1]):'end';
  const count=x.math.length>=3?'3+':x.math.length;
  const profile=x.lead?'continuation':x.links.some(a=>a.length>=2)?'chain':x.links.length?'relation':x.math.length?'term':'prose';
  const end=/[,;]$/.test(x.words)?'open':/\?$/.test(x.words)?'question':/:$/.test(x.words)?'colon':'other';
  return [first,second,count,profile,end].join('/');
}
function pageFor(id,s){
  if(id==='U03')return 133;
  // Checked against the local edition. 18 and 47 cross into the next page.
  if(id==='U08')return s.section==='statement'||Number(s.id)<=18?247:Number(s.id)<=47?248:249;
  return s.pdfPage??s.page;
}
function loc(row){return row[0]}
function countOf(entries){
  const a={};for(const k of entries)a[k]=(a[k]||0)+1;
  return Object.fromEntries(Object.entries(a).sort(([a],[b])=>byKey(a,b)));
}
function histogram(rows,view){
  const i=view==='author'?4:5;
  const accepted=rows.filter(x=>x[i][0]!=='u');
  const unresolved=rows.filter(x=>x[i][0]==='c');
  return {parsed:accepted.length-unresolved.length,contextual:unresolved.length,unsupported:rows.length-accepted.length};
}
function rollup(rows){
  return {atoms:rows.length,records:new Set(rows.map(r=>loc(r).split('.')[0])).size,author:histogram(rows,'author'),controlled:histogram(rows,'controlled')};
}
function byLevel(rows,fn=rollup){
  return Object.fromEntries(levels.map(k=>[k,fn(rows.filter(r=>r[0][0]===k))]));
}
function concordance(rows){
  const a={both:[],authorOnly:[],controlledOnly:[],neither:[],changedRoot:[]};
  rows.forEach((s,i)=>{
    const l=s[4][0]!=='u',r=s[5][0]!=='u';
    a[l?r?'both':'authorOnly':r?'controlledOnly':'neither'].push(i);
    if(l&&r&&s[4].slice(2)!==s[5].slice(2))a.changedRoot.push(i);
  });
  return a;
}
function projection(rows){
  const bag={};
  for(const [i,name] of [[4,'author'],[5,'controlled']]){
    bag[name]={roots:countOf(rows.filter(r=>r[i][0]!=='u').map(r=>r[i].slice(2))),diagnostics:countOf(rows.filter(r=>r[i][0]==='u').map(r=>r[i].slice(2)))};
  }
  return bag;
}
function familyStats(indexes,rows,v){
  const selected=indexes.map(i=>rows[i]), uniqueRecords=[...new Set(selected.map(r=>r[0].split('.')[0]))];
  const metrics=ss=>({atoms:ss.length,records:new Set(ss.map(r=>r[0].split('.')[0])).size,...histogram(ss,v)});
  return {...metrics(selected),byLevel:byLevel(selected,metrics),sections:countOf(selected.map(r=>r[2])),recordIds:uniqueRecords,indexes};
}
// Manually reviewed in the source view. These are publication-safe addresses and
// rationales, not a productive grammar or an instruction to ignore arbitrary prose.
const reviewReasons={
  gloss:'Plain-language recap of an already stated theorem, with no new premise.',
  history:'Historical or biographical context only.',
  writing:'Advice on exposition or learning rather than an instruction in the argument.',
  rhetoric:'Rhetorical prompt or response with no mathematical obligation.',
  transition:'Expository transition without a result, reference, assumption or proof instruction.',
  appraisal:'Author assessment of difficulty, novelty or presentation only.',
  narrative:'Nonmathematical story or motivation without a problem constraint.'
};
const reviewed={
  gloss:'U03.E01',
  history:'U01.P01 U11.T28 U11.T30 U11.T31 U11.T32 U11.T33 U16.41 U18.88 G05.11 G16.77 G16.78 G16.102',
  writing:'U01.P09 U06.13 U06.14 U06.E04 U06.E06 U06.E12 G16.47',
  rhetoric:'U01.E02 U01.E03 U01.E04 U06.06 U07.P02 U16.29 U16.138',
  transition:'U02.P08 U06.16 U07.01 U15.28 U16.52 G04.01 G04.10 G09.31 G12.18 G14.29 G16.15 R06.16 R07.23 R08.03 R09.14 R11.11 R11.55 R13.145 R13.164',
  appraisal:'U04.E07 U06.E01 U11.T20 U11.30 U15.90 G08.02 G08.03 G12.61 G15.45 G15.62 G16.146 R07.25 R13.02 R14.73',
  narrative:'U06.P02'
};
const commentary=new Map();
for(const [reason,addresses] of Object.entries(reviewed))for(const id of addresses.split(' ')){
  assert(!commentary.has(id));commentary.set(id,reason);
}
const reviewLabels=/^(?:Explain|Remark|Aside|Question|Note|Warn|Observation|Plan|Method|Obstacle|Example|Focus|Footnote)$/;
function classify(rows){
  const labels=['authorCommentary','mathBearing','otherUnknown'];
  const selected=rows.filter(s=>s[6]==='authorCommentary');
  assert.equal(selected.length,commentary.size);
  const review=selected.map(s=>({id:s[0],pdfPage:s[1],reason:commentary.get(s[0])}));
  return {rule:'Only the fixed list reviewed in author context is tagged as explanatory. The review pool consists of formula-free author atoms with selected expository labels. Math-bearing means an original inline or display math run. Other/unknown includes formula-free mathematical claims, arguments, citations, headings and any unreviewed prose. All outcomes retain their original denominators.',
    denominator:rows.length,reviewLabels:reviewLabels.source.slice(4,-2).split('|'),
    reviewPool:rows.filter(r=>r[6]!=='mathBearing'&&reviewLabels.test(r[3])).length,
    reasons:reviewReasons,review,counts:Object.fromEntries(labels.map(k=>{
      const sel=rows.filter(r=>r[6]===k);
      return [k,{...rollup(sel),byLevel:byLevel(sel)}];
    }))};
}
function generate(){
  const local=read('.local/index.json'),catalog=read('catalog.json'),sources=read('sources.json');
  assert.equal(Object.keys(local).length,50);assert.equal(catalog.length,50);
  const rows=[],documents=[],seen=new Set(),groups=new Map(),frames=[new Map(),new Map()];
  const matches=patterns.map(()=>[[],[]]);
  for(const {id,url} of catalog){
    assert(local[id]);const isPublic=id==='U03'||id==='U08';
    const name=isPublic?'proofs/'+id+'.json':'.local/proofs/'+id+'.json';
    assert(isPublic||local[id].aligned,'Missing local alignment for '+id);
    const raw=read(name);assert.equal(raw.kind,'source');
    const doc=A.prepare(raw),base=A.project(doc,'text').filter(s=>s.id!=='N');
    const defs=read('definitions/'+id+'.json');
    const state=views.map(()=>({vocabulary:[...defs,...Object.values(types)]}));
    const start=rows.length,pages=local[id].pages.map(p=>p.page);
    assert.deepEqual(pages,sources[id].physicalPages);
    for(const s of base){
      const key=id+'.'+s.id,page=pageFor(id,s),idx=rows.length;
      assert(!seen.has(key),key);seen.add(key);assert(pages.includes(page),key+' page '+page);
      const row=[key,page,s.section,s.op];
      for(const [j,field] of ['text','cnl'].entries()){
        assert.equal(typeof s[field],'string');assert(s[field].trim());
        const x=inspect(s[field]),result=C.parseOne(s[field],state[j]);state[j]=result.next;
        row.push(result.status[0]+':'+(result.ast?.kind||result.diagnostic.code));
        for(const [k,p] of patterns.entries())if(p.test(x))matches[k][j].push(idx);
        const f=frame(x);if(!frames[j].has(f))frames[j].set(f,[]);
        frames[j].get(f).push(idx);
        if(result.ast?.calc){const group='calc'+j;if(!groups.has(group))groups.set(group,[]);groups.get(group).push(idx)}
      }
      const mathematical=inspect(s.text).math.length>0;
      if(commentary.has(key)){assert(!mathematical&&reviewLabels.test(s.op),key);row.push('authorCommentary')}
      else row.push(mathematical?'mathBearing':'otherUnknown');
      rows.push(row);
      const group='op:'+s.op;if(!groups.has(group))groups.set(group,[]);groups.get(group).push(idx);
    }
    const ss=rows.slice(start);
    documents.push({id,pdf:url.split('#')[0],pages,range:[start,rows.length],...rollup(ss),authorClasses:countOf(ss.map(r=>r[6])),sections:countOf(ss.map(r=>r[2]))});
  }
  const facets=patterns.map(({id,label,axis,route},i)=>({
    id,label,axis,route,extension:scopedExtension[id]||null,author:familyStats(matches[i][0],rows,'author'),controlled:familyStats(matches[i][1],rows,'controlled')
  }));
  const manual=[...groups].filter(([k])=>k.startsWith('op:')).map(([k,idx])=>{
    const selected=idx.map(i=>rows[i]);return {op:k.slice(3),...rollup(selected),byLevel:byLevel(selected),indexes:idx}
  }).sort((a,b)=>b.atoms-a.atoms||byKey(a.op,b.op));
  const frameTables=frames.map(m=>[...m].map(([key,indexes])=>{
    const levelCounts=levels.map(l=>indexes.filter(i=>rows[i][0][0]===l).length);
    return [key,...levelCounts,indexes];
  }).sort((a,b)=>b[4].length-a[4].length||byKey(a[0],b[0])));
  const data={
    schema:1,grammarVersion:C.version,
    scope:'50 unexpanded readings. Include prelude, statement, source commentary, body and postlude in alignment order. Exclude editorial insertions and optional title N.',
    provenance:'Use .local/index.json and the 48 aligned .local/proofs records plus proofs/U03.json and proofs/U08.json. Require kind source. Use pdfPage before page. U03 and U08 use checked starting-page boundaries.',
    columns:['record.atom','physical PDF start page','alignment section','manual operation','author result','controlled result','reviewed author classification'],
    key:'All indexes are zero-based offsets into atoms. Document ranges are half-open. p = parsed, c = contextual with holes, u = unsupported. Suffixes are observed AST roots or diagnostic codes. Sections denote editorial fields, not logical roles.',
    levels:{U:'Undergraduate',G:'Graduate',R:'Research'},
    totals:rollup(rows),byLevel:byLevel(rows),authorClassification:classify(rows),
    sections:Object.fromEntries([...new Set(rows.map(s=>s[2]))].map(k=>[k,rollup(rows.filter(s=>s[2]===k))])),
    outcomes:projection(rows),paired:concordance(rows),
    calculationAnnotations:{author:groups.get('calc0')||[],controlled:groups.get('calc1')||[]},
    operationReference:{source:'LeanHumanProofs/lean/HumanProof.lean, lines 346–524',package:'humanProofCorpus 0.1.0',lean:'v4.35.0-rc2',note:'declarative wraps tacticSeq. The named syntax is scoped. Route links are editorial possibilities only. No Lean execution or proof success is inferred. Extension denotes a separate HumanCNL production on explicit Lean input.',columns:['origin','operation','interpretation'],routes},
    documents,atoms:rows,forms:facets,manualLabels:manual,
    frameKey:'[frame,U,G,R,indexes]. Each induced frame uses the first two abstract cue classes, math count (3+ capped), comparison profile and terminal class. M marks math. Content words are suppressed. Frames partition each view. Forms overlap.',
    frames:{author:frameTables[0],controlled:frameTables[1]}
  };
  return data;
}
function verify(d){
  const rows=d.atoms;
  assert.equal(d.documents.length,50);assert.equal(new Set(rows.map(loc)).size,rows.length);
  assert.deepEqual(d.totals,rollup(rows));assert.deepEqual(d.byLevel,byLevel(rows));
  assert.deepEqual(d.outcomes,projection(rows));assert.deepEqual(d.paired,concordance(rows));
  const all=rows.map((_,i)=>i);
  function isPartition(sets){assert.deepEqual(sets.flat().sort((a,b)=>a-b),all)}
  isPartition(d.manualLabels.map(m=>m.indexes));
  const catalog=read('catalog.json'),sources=read('sources.json');
  let last=0;
  for(const [i,doc] of d.documents.entries()){
    const [a,b]=doc.range;assert.equal(a,last);last=b;
    assert.equal(doc.id,catalog[i].id);assert.deepEqual(doc.pages,sources[doc.id].physicalPages);
    assert.equal(doc.pdf,catalog[i].url.split('#')[0]);assert(doc.pdf.startsWith('https://'));
    const subset=rows.slice(a,b);
    for(const [key,page,part,op,left,right,classification,...other] of subset){
      assert(["authorCommentary","mathBearing","otherUnknown"].includes(classification));
      assert(!other.length);assert(key.startsWith(doc.id+'.')&&/^[UGR]\d{2}\.[A-Z]?\d+[a-z]?$/.test(key),key);
      assert(doc.pages.includes(page),key);
      assert(['statement','body','prelude','postlude','commentary'].includes(part));
      assert(/^[A-Za-z]+(?: [A-Za-z]+)?$/.test(op),op);
      for(const r of [left,right])assert(/^[pcu]:[A-Za-z][A-Za-z0-9_-]*$/.test(r),r);
    }
    const expected=rollup(subset);for(const k in expected)assert.deepEqual(doc[k],expected[k]);
    assert.deepEqual(doc.sections,countOf(subset.map(r=>r[2])));
    assert.deepEqual(doc.authorClasses,countOf(subset.map(r=>r[6])));
  }
  assert.equal(last,rows.length);
  assert.deepEqual(d.authorClassification,classify(rows));
  for(const m of d.manualLabels){
    const sel=m.indexes.map(i=>rows[i]);assert(sel.every(r=>r[3]===m.op));
    const r=rollup(sel);for(const k in r)assert.deepEqual(m[k],r[k]);assert.deepEqual(m.byLevel,byLevel(sel));
  }
  assert.deepEqual(d.forms.map(f=>f.id),patterns.map(p=>p.id));
  for(const v of views){
    isPartition(d.frames[v].map(f=>f[4]));
    for(const [key,u,g,r,indexes] of d.frames[v]){
      const ss=indexes.map(i=>rows[i]);assert.deepEqual([u,g,r],levels.map(l=>ss.filter(x=>x[0][0]===l).length));
      assert(/^[A-Za-z]+\/[A-Za-z]+\/(?:[0-2]|3\+)\/(?:prose|term|relation|chain|continuation)\/(?:question|colon|open|other)$/.test(key),key);
    }
    for(const f of d.forms){
      const ids=f[v].indexes;assert.equal(new Set(ids).size,ids.length);
      assert.deepEqual(f[v],familyStats(ids,rows,v));
    }
  }
  assert.deepEqual(comparisons('a = b \\le c < d').runs,[['=','≤','<']]);
  assert.deepEqual(comparisons('f(x=y) = z').runs,[['=']]);
  assert.equal(inspect('$$= b $$').lead,true);
  assert.equal(inspect('A $x$ and $y$.').math.length,2);
  assert(patterns.find(x=>x.id==='symbolLimit').test(inspect('$\\lim_{n\\to\\infty}x_n$')));
  assert(patterns.find(x=>x.id==='indexBind').test(inspect('$\\sum_{k=1}^n k$')));
  assert(!JSON.stringify(d).includes('$'));
}
const escape=s=>String(s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const n=x=>x.toLocaleString('en-US');
const pc=(a,b)=>b?(100*a/b).toFixed(1)+'%':'—';
const td=(...cells)=>'<tr>'+cells.map((c,i)=>i?'<td>'+c+'</td>':'<th scope="row">'+c+'</th>').join('')+'</tr>';
const table=(heads,rows)=>'<div class="scroll"><table><thead><tr>'+heads.map(h=>'<th scope="col">'+h+'</th>').join('')+'</tr></thead><tbody>'+rows.join('')+'</tbody></table></div>';
function html(d){
  const docs=new Map(d.documents.map(x=>[x.id,x]));
  function example(i){
    if(i===undefined)return '—';
    const [key,page]=d.atoms[i],id=key.split('.')[0];
    return '<a href="'+escape(docs.get(id).pdf)+'#page='+page+'" title="Open the source PDF at physical page '+page+'">'+key+' · p. '+page+'</a>';
  }
  const linkSample=(v,j=5)=>example(v.indexes.find(i=>d.atoms[i][j][0]==='u')??v.indexes[0]);
  const t=d.totals,p=d.paired;
  const summary=(name,x)=>td(name,n(x.atoms),...views.flatMap(v=>keys.map(k=>n(x[v][k]))));
  const titles=['Group','Atoms','Author P','C','U','CNL P','C','U'];
  const rows=d.documents.map(x=>summary('<a href="'+escape(x.pdf)+'#page='+x.pages[0]+'">'+x.id+'</a>',x).replace('</tr>','<td>'+(x.authorClasses.authorCommentary||0)+'</td><td>'+(x.authorClasses.mathBearing||0)+'</td><td>'+(x.authorClasses.otherUnknown||0)+'</td></tr>'));
  const hand=read('grammar/hand-review.json'),recovery=read('grammar/recovery.json');
  const screened=recovery.screenedCounts.all,raw=recovery.counts.all,ht=hand.totals.all;
  const accepted=x=>x.parsed+x.contextual;
  assert.deepEqual(screened.baseline,d.totals.controlled);
  const known=new Map(d.atoms.map(a=>[a[0],a]));
  assert.equal(new Set(hand.rows.map(r=>r.id)).size,36);
  for(const l of levels)assert.equal(hand.rows.filter(x=>x.level===l).length,12);
  for(const r of hand.rows){
    const row=known.get(r.id);assert.equal(row[5][0],'u',r.id);assert.equal(row[1],r.pdfPage,r.id);
  }
  assert.equal(recovery.rows.length,d.atoms.length);
  for(const r of recovery.rows)assert(known.has(r.id));
  const review=d.authorClassification;
  const classificationTable=table(titles,[summary('Reviewed author notes',review.counts.authorCommentary),summary('Visible math',review.counts.mathBearing),summary('Other or unknown',review.counts.otherUnknown)]);
  const classifiedReview=table(['Reason','Reviewed locators'],Object.entries(review.reasons).map(([k,reason])=>td(escape(reason),'<div style="text-align:left;white-space:normal;min-width:16rem">'+review.review.filter(x=>x.reason===k).map(x=>example(d.atoms.findIndex(r=>r[0]===x.id))).join(' · ')+'</div>')));
  const priorities=['reason','citation','binder','forall','if','goal','exists','invoke','chain','displayTarget','mixedScope','witness'].map(k=>d.forms.find(f=>f.id===k)).sort((a,b)=>b.controlled.unsupported-a.controlled.unsupported);
  const famTable=fs=>table(['Detected form','Author U / hits','CNL U / hits','CNL records','Possible route','Example'],fs.map(f=>{
    const route=routes[f.route];
    return td(escape(f.label),n(f.author.unsupported)+' / '+n(f.author.atoms),n(f.controlled.unsupported)+' / '+n(f.controlled.atoms),f.controlled.records,
      '<span title="'+escape(route[2])+'">'+(route[0]==='Lean tactic'?'Lean · ':'')+escape(route[1])+'</span>'+(f.extension?'<br><small>HumanCNL · '+escape(f.extension)+'</small>':''),
      f.controlled.atoms?linkSample(f.controlled):linkSample(f.author,4));
  }));
  const counts=v=>d.frames[v].filter(f=>f[4].length===1).length;
  const sections=[...new Set(d.forms.map(f=>f.axis))].map(k=>'<details><summary>'+escape(k)+'</summary>'+famTable(d.forms.filter(f=>f.axis===k))+'</details>').join('');
  const roots=[...new Set(views.flatMap(v=>Object.keys(d.outcomes[v].roots)))].sort(byKey);
  const ranked=d.manualLabels.slice(0,12);
  return '<!doctype html>\n<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Grammar inventory · 50 proofs</title><style>'+
  '*{box-sizing:border-box}body{margin:0;color:#192f34;background:#faf9f5;font:16px/1.53 system-ui,sans-serif}main{max-width:1060px;margin:auto;padding:2rem clamp(1rem,4vw,3rem) 4rem}h1,h2{font-family:Georgia,serif;line-height:1.16;font-weight:500;letter-spacing:-.02em}h1{font-size:clamp(2rem,5vw,3.3rem);margin:.55em 0 .4em}h2{font-size:1.75rem;margin:1.65em 0 .5em}a{color:#006555;text-underline-offset:.2em}p{max-width:79ch}nav{display:flex;flex-wrap:wrap;gap:.45rem 1.2rem;font-size:.92em}nav a:first-child{font-weight:700}strong{font-weight:650}summary{cursor:pointer;font-weight:600;color:#164e49;padding:.75em 0}details{border-top:1px solid #cbd9d1}small{color:#47615f}.scroll{overflow:auto;margin:.5rem 0 1.2rem}table{width:100%;border-collapse:collapse;font:normal .88rem/1.45 system-ui,sans-serif;font-variant-numeric:tabular-nums}thead{background:#e2eee8}td,th{padding:.49rem .64rem;border-bottom:1px solid #d6dfdb;text-align:right;white-space:nowrap}th:first-child{text-align:left;white-space:normal;min-width:8rem}tbody th{font-weight:500}td:nth-last-child(2) small{display:inline-block}tbody tr:hover{background:#eef4f1}code{font-size:.92em;overflow-wrap:anywhere}aside{border-left:3px solid #2d746c;padding:.15rem 1rem;margin:1rem 0;background:#eff4ef}aside p{margin:.46rem 0}section{scroll-margin:1rem}footer{margin-top:2rem;font-size:.91em;color:#405858}@media(max-width:570px){main{padding-top:1rem}td,th{padding:.44rem}table{font-size:.8rem}nav{gap:.4rem .8rem}}'+
  '</style></head><body><main><nav><a href="../index.html">Proof reader</a><a href="#forms">Forms</a><a href="#records">Per proof</a><a href="#method">Method</a><a href="inventory.json">Inventory JSON</a></nav>'+
  '<h1>Grammar across 50 proofs</h1><p>Of '+n(t.atoms)+' aligned atoms, the parser fully parsed <strong>'+n(t.author.parsed)+' author atoms ('+pc(t.author.parsed,t.atoms)+')</strong> and <strong>'+n(t.controlled.parsed)+' controlled English atoms ('+pc(t.controlled.parsed,t.atoms)+')</strong>. Each view also has '+n(t.controlled.contextual)+' contextual results'+(t.author.contextual===t.controlled.contextual?'':' in controlled English and '+n(t.author.contextual)+' in author English')+'.</p>'+
  '<aside><p><strong><a href="recovery.html">Recovery experiments and hand review</a></strong></p><p>The <a href="recovery.json">wording experiment</a> starts from '+n(accepted(screened.baseline))+' parses including contextual ones. After screening, extra vocabulary raises this to '+n(accepted(screened.lexicon))+' and minor wording changes bring it to '+n(accepted(screened.combined))+'. The combined raw count was '+n(accepted(raw.combined))+'. Each trial starts with the original context immediately before the clause. Syntactic acceptance alone does not establish semantic equivalence.</p><p>The <a href="hand-review.json">stratified review of 36 rejections</a> examines 12 controlled atoms per level. Reviewers attributed '+n(ht.construction)+' to missing constructions and '+n(ht.mixed)+' to mixed causes. None isolated vocabulary or wording alone. The sample does not estimate prevalence. Its broader discourse category may include formulas, unlike the conservative author-note list below.</p></aside>'+
  '<section><h2>What the parser accepted</h2><p><strong>P</strong> means a complete parse without marked holes. <strong>C</strong> means a full parse with contextual holes. <strong>U</strong> means unsupported. These are parser outcomes only. No proof checking is counted.</p>'+
  table(titles,[...levels.map(k=>summary(d.levels[k],d.byLevel[k])),summary('All readings',t)])+
  '<p>Including contextual results, '+n(p.both.length)+' atom pairs parse in both views, '+n(p.authorOnly.length)+' only in the author view and '+n(p.controlledOnly.length)+' only in controlled English. Neither view parses '+n(p.neither.length)+'. The outer syntax node changes in '+n(p.changedRoot.length)+' paired successes, for example '+example(p.changedRoot[0])+'. A node change alone does not establish a change of meaning.</p>'+
  '<details><summary>Statement, body and supporting material</summary>'+table(titles,Object.entries(d.sections).map(([k,x])=>summary(escape(k),x)))+'</details></section>'+
  '<section id="notes"><h2>Which atoms are author commentary?</h2><p>We reviewed '+n(review.reviewPool)+' formula-free candidates with expository labels and tagged <strong>'+n(review.review.length)+' of '+n(review.denominator)+'</strong> atoms as commentary. This conservative list includes the recap at '+example(d.atoms.findIndex(r=>r[0]==='U03.E01'))+'. A note can be carried as an inert hint. It contributes no premise, closes no obligation and earns no formal credit.</p>'+
  classificationTable+'<p>Visible math means an inline or display formula in the author text. Other or unknown includes mathematical claims in words, citations, headings and unreviewed prose. All three groups remain in every overall parser denominator. No rejection was reclassified as a successful parse.</p><details><summary>Reviewed source addresses and reasons</summary>'+classifiedReview+'</details></section>'+
  '<section id="forms"><h2>Where to test grammar extensions</h2><p>These are selected families ranked by the number of unsupported controlled atoms. Each row gives rejections over candidate hits. A hit comes from wording or formula structure, even when the parser recognized a different operation. Rows overlap. The examples link to the source PDF at the atom’s starting page and favor controlled rejections.</p>'+
  famTable(priorities)+
  '<p>First test the scope of reasons and citations, then binders with conditions and quantified bodies. Calculation continuations need a preceding expression. Less common cases include ordered lists, mixed quantifiers and references to individual lines.</p>'+
  '<details><summary>HumanProof mapping and limits</summary><p>The scoped syntax in <code>LeanHumanProofs/lean/HumanProof.lean</code>, lines 346–524, wraps Lean tactic sequences in <code>declarative</code>. The baseline is <code>humanProofCorpus 0.1.0</code> on Lean <code>v4.35.0-rc2</code>. Routes are possible formal targets. HumanCNL marks separate extension syntax taking explicit Lean input. The counts measure neither elaboration nor discharge.</p>'+
  table(['Operation','Origin','Interpretation'],Object.values(routes).map(([source,op,note])=>td(escape(op),escape(source),'<div style="white-space:normal;text-align:left;min-width:18rem">'+escape(note)+'</div>')))+'</details>'+
  '<h2>All detected forms</h2><p>The closed set of '+d.forms.length+' tests gives one hit at most per atom and form. Independently, the opening classes, formula count, comparison shape and punctuation yield '+n(d.frames.author.length)+' author frames and '+n(d.frames.controlled.length)+' controlled frames. Of these, '+n(counts('author'))+' and '+n(counts('controlled'))+' occur once respectively. The JSON preserves the rare forms and their locators.</p>'+sections+
  '<details><summary>Observed parser nodes</summary>'+table(['Outer node','Author','CNL'],roots.map(k=>td(escape(k),d.outcomes.author.roots[k]||0,d.outcomes.controlled.roots[k]||0)))+'</details>'+
  '<details><summary>Manual labels and their frequency</summary><p>The twelve most frequent editorial labels below are separate from parser nodes and from the wording tests. The JSON contains all '+d.manualLabels.length+' labels.</p>'+
  table(['Label','Atoms','Records','U level','G level','R level'],ranked.map(m=>td(escape(m.op),m.atoms,m.records,...levels.map(l=>m.byLevel[l].atoms))))+'</details></section>'+
  '<section id="records"><h2>Per-proof coverage</h2><p>Each identifier links to the selected source. Counts include the author’s context, commentary and supporting lemmas wherever the alignment contains them. The last three columns partition each reading into reviewed author notes, visible math and other or unknown material.</p>'+
  levels.map(l=>'<details><summary>'+d.levels[l]+' · '+d.byLevel[l].records+' proofs</summary>'+table([...titles,"Notes","Math","Other"],rows.filter((_,i)=>d.documents[i].id[0]===l))+'</details>').join('')+'</section>'+
  '<section id="method"><h2>How to read the counts</h2><p>The unit is an aligned atom, which may be part of a sentence, a whole display, a caption or several sentences. The two columns run separately through parser '+escape(d.grammarVersion)+' in document order with fresh per-proof contexts and the same vocabulary. An unsupported atom breaks calculation adjacency. Optional title metadata and editorial insertions are excluded.</p>'+
  '<p>There are 48 private alignments and two shared source readings, U03 and U08. The audit never substitutes independent reconstructions. The statement and body categories follow the alignment fields. Supporting theorem statements can appear in the body. Public links point to the source edition, whose pagination can change.</p>'+
  '<p>Word tests mask formulas. A shallow TeX scan examines comparison signs outside grouped expressions. It can miss macros and nested steps or group unrelated comparisons. An atom may match many tests, and an operation label or cue can be ambiguous. A controlled paraphrase can preserve a formula while changing the parse.</p>'+
  '<p>To reproduce the inventory with the pinned private records, run <code>node scripts/inventory.cjs --check</code>. Anyone can verify the public counts, indexes and report with <code>node scripts/inventory.cjs --verify</code>. The <a href="inventory.json">machine-readable inventory</a> stores one locator per atom and references it by zero-based index. Pair the locator with its physical PDF page to inspect the source.</p></section>'+
  '<footer><a href="../index.html">Return to the proof reader</a> · <a href="../scripts/inventory.cjs">Audit script</a></footer></main></body></html>\n';
}
const mode=process.argv[2]||'--verify';
assert(['--verify','--write','--check'].includes(mode),'Choose --verify, --check or --write');
const data=mode==='--verify'?read(out):generate();verify(data);
const rendered=html(data);
if(mode==='--write'){
  fs.mkdirSync(file('grammar'),{recursive:true});
  fs.writeFileSync(file(out),JSON.stringify(data)+'\n');fs.writeFileSync(file(report),rendered);
}else{
  if(mode==='--check')assert(JSON.stringify(data)===fs.readFileSync(file(out),'utf8').trim(),'The inventory differs from the current local corpus or parser.');
  assert(fs.readFileSync(file(report),'utf8')===rendered,'Report out of date');
}
console.log(mode,data.totals,data.forms.length+' forms, '+data.manualLabels.length+' manual labels');
