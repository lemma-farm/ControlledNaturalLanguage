'use strict';
// node scripts/recovery.cjs --write  /  --check  (requires the private aligned corpus)
// node scripts/recovery.cjs --verify             (public, validates the published counts)
// No edited proof or clause text is emitted. No edits to the parser itself.
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const root=path.resolve(__dirname,'..'),file=name=>path.join(root,name);
const read=name=>JSON.parse(fs.readFileSync(file(name),'utf8'));
const dest='grammar/recovery.json',A=require('../alignment.js'),C=require('../parser/corpus.js');
const types=read('vocabulary.json');
const levels=['U','G','R'],groups=[...levels,'all'];
const passes=['baseline','predicatesOnly','symbolsOnly','lexicon','surfaceOnly','combined'];
const statusKeys=['parsed','contextual','unsupported'];
const zerostats=()=>Object.fromEntries(statusKeys.map(k=>[k,0]));
const init=()=>({clauses:0,...Object.fromEntries(passes.map(k=>[k,zerostats()])),gainedLexicon:0,gainedSurfaceAfterLexicon:0,gainedSurfaceOnly:0,jointOnly:0,bothIndependently:0,lostBaseline:0});
const sum=()=>Object.fromEntries(groups.map(k=>[k,init()]));
const accept=r=>r!=='unsupported';
function tally(t,row) {
  t.clauses++;
  for(const k of passes){assert(statusKeys.includes(row[k])); t[k][row[k]]++;}
  const b=accept(row.baseline),l=accept(row.lexicon),s=accept(row.surfaceOnly),c=accept(row.combined);
  if (!b && l) t.gainedLexicon++;
  if (!b && s) t.gainedSurfaceOnly++;
  if (!b && !l && c) t.gainedSurfaceAfterLexicon++;
  if (!b && !s && !l && c) t.jointOnly++;
  if (!b && s && l) t.bothIndependently++;
  if (b && !c) t.lostBaseline++;
}
function summarize(rows) {
  const counts=sum();
  for(const r of rows)for(const level of [r.id[0],'all'])tally(counts[level],r);
  return counts;
}
// A pre-existing definitions entry normally has a human-facing 'phrase' but
// the registered-vocabulary interface requires 'role' or 'forms'. Only a
// complete declarative subject + predicate is eligible. No free-text slots.
function lexicalEntries(defs) {
  const result=defs.filter(d=>!d.forms && !d.role &&
    /^\{[\p{L}][\p{L}\p{N}_]*\} (?:is|are|has|have|forms?|belongs|maps|conserves|acts|fixes|saturates|separates|vanishes|converges|takes|lies|divides|satisfies|splits|permutes|exchanges|refines|solves|occurs|counts|interlaces|represents|retracts|contracts|minimizes|indexes|embeds)\b/u.test(d.phrase||'') &&
    !/[{}]/.test(d.phrase.replace(/\{[\p{L}][\p{L}\p{N}_]*\}/gu,'')))
    .map(d=>({name:d.name,phrase:d.phrase,role:'Predicate'}));
  // Independently suggested by a second, manual review of the source corpus.
  // This declares functional dependence, without granting any probabilistic law.
  result.push({name:'Functional dependence of a random variable',role:'Predicate',phrase:'The random variable {X} depends on {Y}.'});
  return result;
}
// The same conventional operators are named in the document's own definitions.
// Only the exact spellings below are licensed, inside math, with their original
// operator names. Never map a symbol of implication to a probabilistic limit.
const symbols=[
  {id:'listEllipsis',term:null,regex:/(?<=,)\s*\.\.\.(?=\s*,)/g,to:'\\ldots'},
  {id:'powerSet',term:'Power set',regex:/\\mathscr\s*(?:\{P\}|P(?![A-Za-z]))/g,to:'\\mathcal{P}'},
  {id:'treeCost',term:'Weighted length',regex:/\\mathit\{cost\}/g,to:'\\operatorname{cost}'},
  {id:'treeDepth',term:'Depth',regex:/\\mathit\{depth\}/g,to:'\\operatorname{depth}'}
];
const math=/\$\$[\s\S]+?\$\$|\$[^$]+?\$/g;
function lexicalText(text,available) {
  const changed=new Set();
  const next=text.replace(math,m=>{
    for(const rule of available)m=m.replace(rule.regex,()=>{changed.add(rule.id);return rule.to;});
    return m;
  });
  return {text:next,aliases:[...changed]};
}
// No grammar action, cue, address, hint body or mathematical term is inferred
// from a proof ID. One rule per candidate. Math runs are compared byte for byte.
const changes=[
  ['conditionalComma','If A then B → If A, then B',/^(If \${1,2}[^$]+\${1,2}) then (?=\$)/i,'$1, then ',['Implies']],
  ['conditionalUnder','Under A we have B → If A, then B',/^Under (\${1,2}[^$]+\${1,2})[,]? we have (?=\$)/i,'If $1, then ',['Implies']],
  ['premiseCopula','Since P, Q → Since P, we have Q',/^(Since \${1,2}[^$]+\${1,2},) (?=\$)/i,'$1 we have ',['Infer']],
  ['citationComma','By [numbered reference] … → By [numbered reference], …',/^(By (?:(?:Lemma|Theorem|Proposition|Corollary|Exercise) )?\d+(?:\.\d+)*(?:\([ivx]+\))?) (?=(?:we have |conclude that )?\$)/i,'$1, ',['Assert','Conclude']],
  ['soThus','So → Thus',/^So,? (?=\$)/i,'Thus ',['Assert']],
  ['consequentlyThus','Consequently → Thus',/^Consequently,? (?=\$)/i,'Thus ',['Assert']],
  ['followsThus','It follows that → Thus',/^It follows that (?=\$)/i,'Thus ',['Assert']],
  ['concludeThat','Conclude → Conclude that',/^Conclude (?=\$)/i,'Conclude that ',['Conclude']],
  ['obtainHave','We obtain → We have',/^We obtain (?=\$)/i,'We have ',['Assert']],
  ['thenHave','We then have → Then',/^We then have (?=\$)/i,'Then ',['Assert']],
  ['equiv','Equivalently, → Or equivalently,',/^Equivalently,? (?=\$)/i,'Or equivalently, ',['Equivalent']],
  ['assumeComma','Assume that, → Assume that',/^Assume that, (?=\$)/i,'Assume that ',['Assume']]
];
function conservative(result) {
  if(!result.ast || result.ast.calc?.diagnostic)return false;
  const visit=n=>{
    if(n.kind==='Vocabulary') {
      // The registry can otherwise accept a proposition in an untyped term
      // slot (for example a declaration embedded in a predicate subject).
      if(n.args.some(a=>a.type==='Prop'||['Hole','Definition','Declaration'].includes(a.kind)))return false;
    }
    return (n.args||[]).every(visit);
  };
  return visit(result.ast);
}
function surface(text,ctx) {
  for(const [id,,pattern,replacement,allowed] of changes) {
    if(!pattern.test(text))continue;
    const candidate=text.replace(pattern,replacement);
    assert.deepEqual(candidate.match(math),text.match(math));
    const r=C.parseOne(candidate,ctx);
    if(!r.ast||!allowed.includes(r.ast.kind))continue;
    if(id==='citationComma'&&!r.ast.hints?.some(h=>h.placement==='prefix'))continue;
    if (['conditionalComma','conditionalUnder','premiseCopula'].includes(id)&&r.ast.args.length!==2)continue;
    return {r,change:id,text:candidate};
  }
  return null;
}
function formNames(ast) {
  const names=new Set();
  function visit(n) {
    if (!n)return;
    if(n.kind==='Vocabulary')names.add(n.declaration);
    (n.args||[]).forEach(visit);
  }
  visit(ast);
  return [...names];
}
const parse=(text,context)=>({r:C.parseOne(text,context),text,context});
function experiment(text,before,extra,available) {
  const context={...before,vocabulary:[...before.vocabulary,...extra]};
  const lex=lexicalText(text,available);
  const a=parse(lex.text,context);
  const b=surface(text,before);
  const both=a.r.ast?a:surface(lex.text,context);
  const p=lex.text===text?a:parse(text,context);
  const y=lex.text===text?null:parse(lex.text,before);
  return {a,b,both,p,y,context,aliases:lex.aliases};
}
// Negative adjudications only. The parser is never given an address. This
// separate review layer may *remove* an apparent gain, never manufacture one.
const veto={
  'U04.T02':'setCardinality', 'U05.26':'functionApplication',
  'U11.11':'arrayAccess', 'U11.40':'arrayAccess', 'U17.90':'wrongPredicate',
  'G16.74':'convolution', 'G16.89':'operatorScope',
  'R02.16':'setCardinality', 'R09.04':'setCardinality',
  'R15.124':'scalarAsFunction'
};
const reasons={
  setCardinality:'Bars on a set were interpreted as real absolute value.',
  functionApplication:'An iterated map or inverse applied to an argument was read as multiplication.',
  arrayAccess:'An indexed array lookup was read as multiplication.',
  wrongPredicate:'The entry for separable field extensions matched a polynomial.',
  convolution:'Convolution and application of an operator were read as scalar products.',
  operatorScope:'An operator on an integral was read as a multiplicative factor.',
  scalarAsFunction:'A scalar multiplied by a parenthesis was read as a function call.',
  rejectedSlot:'A proposition, declaration, gap or invalid calculation occupied a term position.'
};
const hintsRE=/(?:\b(?:theorem|proposition|lemma|corollary|exercise)\s+\d+(?:\.\d+)*|\b\d+(?:\.\d+)+\b)/ig;
function testAdvisory(entry,checks) {
  const hints=entry.r.ast?.hints||[];
  if(!hints.length)return;
  let probe=entry.text;
  for(const h of hints){
    if (h.role!=='advisory')continue;
    const phrase=entry.text.slice(h.start,h.end);
    // Keep syntax, lengths and mathematical arguments intact. Only renumber
    // references in prose that the parser already classified as advisory.
    const altered=phrase.replace(/\$\$[\s\S]+?\$\$|\$[^$]+?\$|[^$]+/g,part=>part.startsWith('$')?part:
      part.replace(hintsRE,m=>m.replace(/\d/g,x=>x==='9'?'8':'9')));
    if(altered===phrase)continue;
    probe=probe.slice(0,h.start)+altered+probe.slice(h.end);
  }
  if(probe===entry.text)return;
  const result=C.parseOne(probe,entry.context);
  const logical=node=>JSON.stringify(node,(k,v)=>['hints','payload','advisory'].includes(k)?undefined:v);
  assert.equal(result.status,entry.r.status,'Renumbering a citation changed acceptance');
  assert(logical(result.ast)===logical(entry.r.ast),'Renumbering a citation changed logical content');
  checks.renumbered++;
}
function controls(){
  const examples=[
    ['By Lemma 987654321.987654321, we have $a=b$.','We have $a=b$.'],
    ['By Theorem 987654321.987654321, suppose $x>0$.','Suppose $x>0$.'],
    ['By Proposition 987654321.987654321, if $x>0$, then $x>1$.','If $x>0$, then $x>1$.']
  ];
  const context={vocabulary:types};
  for (const [hinted,plain] of examples){
    const l=C.parseOne(hinted,context),r=C.parseOne(plain,context);
    assert(l.ast && r.ast);assert.equal(l.status,r.status);
    assert.equal(l.ast.hints[0].role,'advisory');
    const strip=x=>JSON.stringify(x,(k,v)=>['hints','start','end','opSpan','opSpans','operatorSpan','operatorSpans','span','leftSpan','rightSpan','offset'].includes(k)?undefined:v);
    assert.equal(strip(l.ast),strip(r.ast));
    assert.deepEqual(l.next.env,r.next.env);
  }
  // An unknown hint cannot turn arbitrary prose into a proposition.
  assert.equal(C.parseOne('By Lemma 987654321, unlicensed prose here.',context).status,'unsupported');
  return {unknownVsAbsent:examples.length,unsupportedControl:1,renumbered:0};
}
function generate(){
  const rows=[],documents=[],seen=new Set(),baseline=read('.local/index.json');
  const checks=controls();
  for(const {id} of read('catalog.json')){
    const priv=!['U03','U08'].includes(id);
    assert(!priv||baseline[id].aligned);
    const raw=read((priv?'.local/':'')+'proofs/'+id+'.json');
    assert.equal(raw.kind,'source');
    const doc=A.prepare(raw),defs=read('definitions/'+id+'.json');
    const entries=lexicalEntries(defs),available=symbols.filter(s=>!s.term||defs.some(t=>t.name===s.term));
    const records=C.analyze(doc,defs,types,'cnl');
    const docRows=[];
    for(const s of A.project(doc,'cnl')){
      if(s.id==='N')continue;
      assert(!s.after);
      const base=records.get(s.id),address=id+'.'+s.id;
      assert(!seen.has(address));seen.add(address);
      const row={id:address,baseline:base.status};
      // Frozen context means neither a new success nor a new failure below
      // can change the input state of the following original clause.
      const {a,b,both,p,y,context,aliases}=experiment(s.cnl,base.before,entries,available);
      row.predicatesOnly=p.r.status;
      row.symbolsOnly=y?.r.status||base.status;
      row.lexicon=a.r.status;
      row.surfaceOnly=base.ast?base.status:b?.r.status||base.status;
      row.combined=both?.r.status||a.r.status;
      if(base.ast){
        testAdvisory({r:base,text:s.cnl,context:base.before},checks);
        assert.equal(base.status,row.combined,'Baseline status regression at '+address);
      } else {
        if(b)row.surfaceRule=b.change;
        if(both){
          if(both.change)row.rule=both.change;
          if(aliases.length)row.symbols=aliases;
          const forms=formNames(both.r.ast);
          if(forms.length)row.definitions=forms;
          row.kind=both.r.ast.kind;
          if(veto[address])row.excluded=veto[address];
          else if(!conservative(both.r))row.excluded='rejectedSlot';
          testAdvisory({...both,context},checks);
        }
      }
      docRows.push(row);rows.push(row);
    }
    documents.push({id,eligiblePredicates:entries.length,counts:summarize(docRows).all});
  }
  const screened=rows.map(screen),delta=rows.filter(r=>!accept(r.baseline)&&accept(r.combined));
  const rules=changes.map(([id,pattern])=>({id,pattern,...ruleCounts(delta.filter(r=>r.rule===id))}));
  const codes=symbols.map(s=>({id:s.id,term:s.term||'Comma-separated ellipsis',...ruleCounts(delta.filter(r=>r.symbols?.includes(s.id)))}));
  return {schema:1,grammarVersion:C.version,
    scope:'All 50 source selections in the aligned collection. Exclude editorial insertions and optional name metadata N. Use controlled English only.',
    method:[
      'Reuse each original parser state immediately before the current clause. No result from a trial is fed into a later clause.',
      'The same full-clause parser is used throughout. Parsed and contextual both count as accepted. Contextual means the parser reported explicit holes.',
      'Predicates activate subject-first declarative templates already present in the local definitions through the parser’s registered vocabulary interface. One independently reviewed random-variable dependence template is also included.',
      'Symbols canonicalize three named operators only where the corresponding definitions exist and recognize a literal three-dot list ellipsis between commas. No arbitrary identifier, missing premise or placeholder is supplied.',
      'Surface changes are tried only after rejection. Use at most one listed introductory or punctuation variant. The mathematical runs must remain byte-identical to the input of this stage. No citation is looked up or removed.',
      'The independent surface arm starts from unchanged math and vocabulary. The combined arm tries the lexical pass first, then a single surface change on remaining failures.',
      'counts reports observed syntactic outcomes. screenedCounts subtracts new apparent gains with identified meaning conflicts, without reclassifying the baseline. This is a conservative gain screen, not semantic validation of all baseline parses.',
      'The rules were developed on this collection. Repeated templates can dominate a level. The experiment measures neither generalization nor completion of Lean proofs.'
    ],
    counts:summarize(rows),screenedCounts:summarize(screened),checks,rules,symbols:codes,
    exclusions:reasons,documents,rows};
}
function screen(row) {
  if(!row.excluded)return row;
  return {...row,...Object.fromEntries(passes.map(p=>[p,row.baseline]))};
}
function ruleCounts(rows){
  return {raw:rows.length,screened:rows.filter(r=>!r.excluded).length};
}
function verify(d){
  assert.equal(d.grammarVersion,C.version);assert.equal(d.documents.length,50);
  assert.equal(d.rows.length,4592);assert.equal(new Set(d.rows.map(r=>r.id)).size,4592);
  assert.deepEqual(d.counts,summarize(d.rows));assert.deepEqual(d.screenedCounts,summarize(d.rows.map(screen)));
  assert.deepEqual(d.counts.all.baseline,{parsed:398,contextual:11,unsupported:4183});
  assert.equal(d.counts.all.lostBaseline,0);
  for(const r of d.rows){
    assert(/^[UGR]\d{2}\.\w+$/.test(r.id),r.id);
    assert(!r.excluded||!accept(r.baseline)&&accept(r.combined)&&d.exclusions[r.excluded]);
  }
  for(const t of d.documents)assert.deepEqual(t.counts,summarize(d.rows.filter(r=>r.id.startsWith(t.id+'.'))).all);
  for(const t of d.rules)assert.deepEqual(ruleCounts(d.rows.filter(r=>r.rule===t.id)),{raw:t.raw,screened:t.screened});
  for(const t of d.symbols)assert.deepEqual(ruleCounts(d.rows.filter(r=>r.symbols?.includes(t.id))),{raw:t.raw,screened:t.screened});
  if(fs.existsSync(file('grammar/inventory.json'))){
    const map=new Map(read('grammar/inventory.json').atoms.map(a=>[a[0],a[5][0]]));
    assert.equal(map.size,d.rows.length);
    for(const row of d.rows)assert.equal(row.baseline[0],map.get(row.id),row.id);
  }
}
function encode(d){
  // Keep the 4,592 individually addressable records easy to diff.
  const {rows,...rest}=d;
  return JSON.stringify(rest,null,2).slice(0,-2)+',\n  "rows": [\n'+rows.map(r=>'    '+JSON.stringify(r)).join(',\n')+'\n  ]\n}\n';
}
if(require.main===module){
  const cmd=process.argv[2]||'--verify';
  assert(['--write','--check','--verify'].includes(cmd));
  const data=cmd==='--verify'?read(dest):generate();
  verify(data);
  if(cmd==='--write')fs.writeFileSync(file(dest),encode(data));
  if(cmd==='--check')assert(encode(data)===fs.readFileSync(file(dest),'utf8'),'recovery.json is stale');
  for(const group of groups){
    const c=data.counts[group],s=data.screenedCounts[group];
    console.log(group,c.clauses, 'raw',passes.map(p=>c[p].parsed+c[p].contextual),'screened',passes.map(p=>s[p].parsed+s[p].contextual));
  }
  console.log(data.checks);
}
