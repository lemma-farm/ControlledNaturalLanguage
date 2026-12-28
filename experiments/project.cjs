'use strict';
// Canonical Lean-first projection. Input is a HumanProof program, not an
// annotated transcript. Source wording and omitted tactics are not recoverable.
const {parseLean, semantic} = require('./reverse.cjs');
const grammar = require('../parser/corpus.js');
const vocabulary = Object.values(require('../vocabulary.json'));
const {isDeepStrictEqual: equal} = require('node:util');

function reject(n, code, message, detail = {}) {
  const err = new SyntaxError(message + ' at Lean ' + n.line + ':' + n.column);
  Object.assign(err, {code, offset:n.start, line:n.line, column:n.column, ...detail});
  throw err;
}
const range = n => ({start:n.start, end:n.end, line:n.line, column:n.column,
                      endLine:n.endLine, endColumn:n.endColumn});
const linesOf = n => Array.from({length:n.endLine - n.line + 1}, (_,i) => n.line + i);
const math = x => '$' + x + '$';
// A multiletter identifier in ordinary TeX would be parsed as multiplication.
// Keep words together and escape punctuation bijectively in the supported
// alphanumeric alphabet. The escape prefix itself is always escaped.
function identifier(name) {
  if (/^[A-Za-z]$/.test(name)) return name;
  const word = /^[A-Za-z][A-Za-z0-9]*$/.test(name) && !name.startsWith('ZEsc') ?
    name : 'ZEsc' + Buffer.from(name, 'utf8').toString('hex');
  return '\\mathrm{' + word + '}';
}
const opText = new Map([['≤','\\le '], ['≥','\\ge '], ['≠','\\ne '], ['∈','\\in '],
                        ['*','\\cdot '], ['∧','\\land '], ['∨','\\lor '], ['→','\\implies ']]);
const operator = x => opText.get(x) || x;
const ranks = {'+':1, '-':1, '*':2, '/':2, '^':3};
function tex(n) {
  const a = n.args, get = i => tex(a[i]);
  switch (n.kind) {
    case 'Type': return '\\mathbb R';
    case 'Arrow': return get(0) + '\\to ' + get(1);
    case 'Variable': return identifier(n.name);
    case 'Number': return n.value;
    case 'Interval': return (n.leftClosed?'[':'(') + get(0) + ',' + get(1) + (n.rightClosed?']':')');
    case 'Call':
      if (n.callee.kind !== 'Variable') reject(n,'ProjectionTerm','Only named unary applications are expressible in this CNL');
      return tex(n.callee) + '(' + get(0) + ')';
    case 'Lambda': return get(0) + '\\mapsto ' + get(1);
    case 'Binary': {
      const term = i => {
        const x = a[i], s = get(i);
        if (x.kind !== 'Binary') return s;
        const wrap = ranks[x.op] < ranks[n.op] || (ranks[x.op] === ranks[n.op] && (i === 1 || n.op === '^'));
        return wrap ? '(' + s + ')' : s;
      };
      if (n.op === '^') return term(0) + '^{' + get(1) + '}';
      if (n.op === '/') return '\\frac{' + get(0) + '}{' + get(1) + '}';
      return term(0) + operator(n.op) + term(1);
    }
    case 'Relation': return get(0) + operator(n.op) + get(1);
    case 'And': case 'Or': case 'Implies': {
      const op = {And:'∧', Or:'∨', Implies:'→'}[n.kind];
      return '(' + get(0) + ')' + operator(op) + '(' + get(1) + ')';
    }
    default: reject(n, 'ProjectionTerm', 'No supported math notation for ' + n.kind);
  }
}

// Only adjacent equal *trees* justify coalescing a conjunction into a chain.
// In particular an edited endpoint breaks the chain rather than disappearing.
function chain(edges) {
  if (!edges.length || edges.some(e => e.kind !== 'Relation' || !['=', '<', '>', '≤', '≥'].includes(e.op))) return null;
  let direction;
  for (const [i,e] of edges.entries()) {
    if (i && !equal(semantic(edges[i - 1].args[1]), semantic(e.args[0]))) return null;
    if (e.op !== '=') {
      const up = ['<','≤'].includes(e.op);
      if (direction !== undefined && up !== direction) return null;
      direction = up;
    }
  }
  return tex(edges[0].args[0]) + edges.map(e => operator(e.op) + tex(e.args[1])).join('');
}
function flatten(n, kind) { return n.kind === kind ? n.args.flatMap(x => flatten(x,kind)) : [n]; }
function proposition(n) {
  switch (n.kind) {
    case 'ContinuousOn': return math(tex(n.args[0])) + ' is continuous on ' + math(tex(n.args[1]));
    case 'Continuous': return math(tex(n.args[0])) + ' is continuous on ' + math('\\mathbb R');
    case 'Relation': return math(tex(n));
    case 'And': {
      const parts = flatten(n,'And'), text = chain(parts);
      if (text) return math(text);
      if (parts.some(x => ['Or','Implies'].includes(x.kind))) return math(tex(n));
      return parts.map(proposition).join(' and ');
    }
    case 'Or': {
      const parts = flatten(n,'Or');
      // Keep explicit grouping if an alternative has its own non-chain conjunction.
      if (parts.some(x => x.kind === 'Implies' || (x.kind === 'And' && !chain(flatten(x,'And'))))) return math(tex(n));
      return parts.map(proposition).join(' or ');
    }
    case 'Implies': return math(tex(n));
    default: reject(n, 'ProjectionProposition', 'Unsupported proposition form ' + n.kind);
  }
}

// The browser grammar sometimes groups a relation chain, spells a product with
// a dot, or inserts parentheses. Compare complete mathematical syntax modulo
// precisely those conventions, independently of parser annotations and offsets.
function logic(t, lean = false) {
  const a = t.args || [], child = x => logic(x, lean);
  const name = s => lean ? identifier(s) : s;
  const join = (op, parts) => [op, ...parts.flatMap(x => x[0] === op && ['∧','∨'].includes(op) ? x.slice(1) : [x])];
  switch (t.kind) {
    case 'Group': return child(a[0]);
    case 'Variable': return ['name', name(t.name)];
    case 'Number': return ['number', String(t.value)];
    case 'Set': return ['set', t.name];
    case 'Type': return ['set', t.name];
    case 'Call': return ['call', child(t.callee), ...a.map(child)];
    case 'Interval': return ['interval', t.leftClosed, t.rightClosed, ...a.map(child)];
    case 'Lambda': return ['lambda', name(t.name), child(a[1])];
    case 'Continuous': return ['ContinuousOn', child(a[0]), ['set','ℝ']];
    case 'ContinuousOn': return ['ContinuousOn', ...a.map(child)];
    case 'Binary': case 'Power': case 'Relation': return [t.op === '·' ? '*' : t.op, ...a.map(child)];
    case 'Chain': return join('∧', t.ops.map((op,i) => [op,child(a[i]),child(a[i+1])]));
    case 'Logical': return join(t.op === '⇒' ? '→' : t.op, a.map(child));
    case 'And': case 'Or': case 'Implies': return join({And:'∧',Or:'∨',Implies:'→'}[t.kind], a.map(child));
    default: return ['unsupported', t.kind];
  }
}
function checkMath(lean, parsed, source) {
  const expected = logic(lean, true), actual = logic(parsed);
  if (!equal(expected, actual)) reject(source,'ProjectionMismatch','A mathematical expression changed during CNL parsing',{expected,actual});
}
function realBinder(variable) {
  return {kind:'Relation', op:'∈', args:[variable, {kind:'Type', name:'ℝ', args:[]}]};
}
function rename(t, from, to) {
  if (from === to) return t;
  if (t.kind === 'Variable' && t.name === from) return {...t,name:to};
  if (['Exists','Lambda'].includes(t.kind) && t.name === to) reject(t, 'Capture', 'Witness renaming would capture a binder');
  return {...t, args:t.args.map(x => rename(x,from,to)), ...(t.callee ? {callee:rename(t.callee,from,to)} : {})};
}
function existential(e, witness = e.name) {
  const body = rename(e.args[1], e.name, witness);
  const prefix = body.args[0];
  const restricted = body.kind === 'And' && prefix.kind === 'Relation' && prefix.op === '∈' &&
    prefix.args[0].kind === 'Variable' && prefix.args[0].name === witness;
  const bound = restricted ? prefix : realBinder({...e.args[0],name:witness});
  return {bound, property: restricted ? body.args[1] : body, witness};
}

function projectAst(program, source, {evidence} = {}) {
  if (program?.kind !== 'Program' || typeof source !== 'string') throw new TypeError('Expected parseLean output and its source text');
  const rows = [], scaffolding = [], comments = [], aliases = new Map();
  const physical = source.split('\n'), starts = [0];
  for (const line of physical) starts.push(starts.at(-1) + line.length + 1);
  function slice(line, from, to) {
    return {start:starts[line-1]+from,end:starts[line-1]+to,line,column:from+1,endLine:line,endColumn:to+1};
  }
  function lineCode(line) {
    const s = physical[line-1].split('--')[0].trimEnd();
    return slice(line, Math.max(0,s.search(/\S/)), s.length);
  }
  function metadata(n, kind, reason, scope = [], extra = {}) {
    scaffolding.push({...range(n),kind,lines:linesOf(n),scope:[...scope],emits:false,reason,...extra});
  }
  // The text of an explicit Hint is supplied by the Lean author. Do not
  // synthesize it from the goal or treat any of its words as a premise.
  const prose = program.prose.map(n => ({...range(n),kind:n.kind,scope:[...n.scope],lines:linesOf(n),
    value:n.value,text:n.value,raw:n.raw,literal:range(n.literal),before:n.before,emits:false,
    role:'authored prose',reason:'The inert annotation carries wording only. It introduces no declaration or obligation.'}));
  const quotedEnds = new Map(prose.map(n=>[n.line,n.endColumn-1]));
  for (const [i,s] of physical.entries()) {
    const marker = s.indexOf('--',quotedEnds.get(i+1) || 0);
    if (marker >= 0) {
      const end = s.endsWith('\r') ? s.length-1 : s.length;
      comments.push({...slice(i+1, marker, end),kind:'Comment',lines:[i+1],emits:false,text:s.slice(marker,end),
                     reason:'Source comment. It contributes no premise or proof command.'});
    }
  }
  for (const n of program.preamble)
    metadata(n,n.kind,'Lean module or configuration directive.',[],{name:n.name,...(n.value ? {value:n.value} : {})});
  // Only surface wrappers have no expression node. Locate their tokens in
  // validated source code, never by fixed header length or theorem addresses.
  const headerLine = physical.findIndex(x => /^example\b/.test(x)) + 1;
  metadata(slice(headerLine,0,7),'Example','Anonymous Lean declaration. Its parameters and target are projected separately.');
  const endHeader = physical.findIndex((x,i) => i >= headerLine-1 && /:=\s*by\s*$/.test(x.split('--')[0])) + 1;
  const endCode = lineCode(endHeader);
  metadata(slice(endHeader, physical[endHeader-1].indexOf(':='), endCode.endColumn-1), 'By', 'Lean proof introducer.');
  const markerLine = physical.findIndex((x,i) => i >= endHeader && x.split('--')[0].trim() === 'declarative') + 1;
  const marker = lineCode(markerLine);
  metadata(marker,'Declarative','HumanProof block delimiter.',[],{eventRange:{
    ...marker,end:program.end,endLine:program.endLine,endColumn:program.endColumn}});
  let ctx = {vocabulary};
  function emit(section, n, cnl, kinds, verify, scope = [], extra = {}) {
    const parsed = grammar.parseOne(cnl, ctx);
    if (parsed.status !== 'parsed' || !kinds.includes(parsed.ast?.kind)) {
      reject(n, 'ProjectionGrammar', 'Controlled English did not parse as ' + kinds.join(' or '),
        {cnl, diagnostic:parsed.diagnostic, actual:parsed.ast?.kind, holes:parsed.ast?.holes});
    }
    const tree = parsed.ast;
    if (tree.hints?.length) reject(n,'ProjectionHint','Projection may not introduce an advisory hint');
    verify(tree);
    ctx = parsed.next;
    const ranges = extra.ranges || [range(n)];
    const lines = [...new Set(ranges.flatMap(linesOf))].sort((a,b) => a-b);
    const row = {id:'P'+String(rows.length+1).padStart(3,'0'), section, cnl, kind:n.kind, op:tree.kind, ...range(n),
      scope:[...scope],lines, ranges, tree, validated:true, ...extra};
    rows.push(row);
    return row;
  }
  function renderName(name) {
    const rendered = identifier(name);
    if (rendered !== name) aliases.set(name, rendered);
    return rendered;
  }
  const propositions = new Map();
  for (const b of program.binders) {
    const expr = b.args[0];
    if (b.role === 'parameter') {
      const label = renderName(b.name), fn = expr.kind === 'Arrow';
      const declaration = label + (fn ? '\\colon ' : '\\in ') + tex(expr);
      emit('statement',b,'Let '+math(declaration)+'.',['Fix'], t => {
        const [decl] = t.args;
        if (t.name !== label || t.bindingType !== (fn?'Real → Real':'Real') ||
            (fn ? decl.kind !== 'Declaration' || decl.args[1].name !== 'ℝ' || decl.args[2].name !== 'ℝ' :
                  decl.op !== '∈' || decl.args[1].name !== 'ℝ'))
          reject(b,'ProjectionBinder','Binder name or real type changed');
      },[],{role:b.role,name:b.name});
    } else {
      emit('statement',b,'Assume that '+proposition(expr)+'.',['Assume'],t=>checkMath(expr,t.args[0],b),[],{role:b.role,name:b.name});
      propositions.set(b.name,expr);
    }
  }
  const goal = program.target;
  const targetIds = [];
  if (goal.kind === 'Exists') {
    const {bound,property,witness} = existential(goal);
    renderName(witness);
    const boundSpan = {...range(goal), end:bound.end ?? goal.args[0].end,
      endLine:bound.endLine ?? goal.args[0].endLine,endColumn:bound.endColumn ?? goal.args[0].endColumn};
    targetIds.push(emit('statement',{...goal,...boundSpan},'Then there exists a '+math(tex(bound)),['ExistentialBinder'],
      t=>checkMath(bound,t.args[0],goal),[],{role:'target',part:'binder',name:witness}).id);
    targetIds.push(emit('statement',{...goal,...range(property)},'such that '+proposition(property)+'.',['Exists'],t=>{
      checkMath(bound,t.args[0],goal); checkMath(property,t.args[1],goal);
    },[],{role:'target',part:'condition',name:witness}).id);
  } else {
    targetIds.push(emit('statement',goal,'Then '+proposition(goal)+'.',['Assert'],t=>checkMath(goal,t.args[0],goal),[],{role:'target'}).id);
  }
  function visit(commands, scope, known) {
    for (const n of commands) {
      const [x,y] = n.args;
      switch (n.kind) {
        case 'Cases': {
          const or = known.get(n.name);
          if (or?.kind !== 'Or') reject(n,'ProjectionCases','A case split needs a visible disjunction');
          const instruction = lineCode(n.line);
          metadata(instruction,'Cases','The split is represented by its two scoped case guards.',scope,{name:n.name,names:n.names});
          // Each branch starts from the same state, independently of any
          // declarations, choices or nested splits in the preceding branch.
          const outer = ctx;
          for (const [k,b] of n.args.entries()) {
            const local = new Map(known), guard = or.args[k], nextScope = [...scope,b.name];
            local.set(b.name,guard);
            if (k) ctx = {...ctx, caseBase:{env:{...outer.env},scope:[...(outer.scope || [])]}};
            const marker = lineCode(b.line);
            const cnl = (k ? 'Now' : 'First') + ' suppose that ' + proposition(guard) + '.';
            emit('body',{kind:b.kind,...marker},cnl,['Case'], t => checkMath(guard,t.args[0],guard),nextScope,
              {name:b.name,sourceName:n.name,role:'guard',eventRange:range(b),ranges:[range(guard),instruction,marker]});
            visit(b.commands,nextScope,local);
          }
          break;
        }
        case 'Let': {
          const name = renderName(n.name), fn = y.kind === 'Lambda';
          const left = name + (fn?'('+renderName(y.name)+')':'');
          const value = fn ? y.args[1] : y;
          const statement = left+'\\coloneqq '+tex(value);
          emit('body',n,'Define '+math(statement)+'.',['Define'],t=>{
            const [definition] = t.args, [target,body] = definition.args;
            if (definition.name !== name || (fn ? target.kind !== 'Call' || target.callee.name !== name ||
              target.args.length !== 1 || target.args[0].name !== identifier(y.name) : target.name !== name))
              reject(n,'ProjectionDefinition','Definition target or parameter changed');
            checkMath(value,body,n);
          },scope,{name:n.name,role:'definition'});
          break;
        }
        case 'Have': {
          const implication = x.kind === 'Implies';
          const cnl = implication ? 'If '+proposition(x.args[0])+', then '+proposition(x.args[1])+'.' :
                                   'Then '+proposition(x)+'.';
          emit('body',n,cnl,[implication?'Implies':'Assert'],t=>checkMath(x,implication?t:t.args[0],n),scope,
            {name:n.name,role:'obligation',proofStatus:'not checked'});
          known.set(n.name,x);
          break;
        }
        case 'Choose': {
          const {bound,property,witness} = existential(x,n.names[0]);
          const label = renderName(witness);
          emit('body',n,'Choose '+math(tex(bound))+' such that '+proposition(property)+'.',['Choose'],t=>{
            if (t.name !== label || t.obligation !== 'Exists') reject(n,'ProjectionWitness','Witness binding changed');
            checkMath(bound,t.args[0],n); checkMath(property,t.args[1],n);
          },scope,{name:witness,names:n.names,role:'existence obligation',proofStatus:'not checked'});
          const body = rename(x.args[1],x.name,witness);
          known.set(n.names[1],body.args[0]); known.set(n.names[2],body.args[1]);
          break;
        }
        case 'Calc': {
          const text = chain(n.args);
          if (!text) reject(n,'ProjectionCalculation','A calculation needs shared adjacent endpoints and compatible directions');
          const statement = '$$'+text+'$$';
          emit('body',n,statement,['Assert'],t=>{
            const got = t.args[0];
            if (n.args.length === 1) checkMath(n.args[0],got,n);
            else if (!equal(logic(got),['∧',...n.args.map(x=>logic(x,true))]))
              reject(n,'ProjectionCalculation','A comparison link changed');
          },scope,{role:'calculation',proofStatus:'not checked',links:n.args.map(range)});
          break;
        }
        case 'Conclude':
          metadata(n,n.kind,'This command requests closure of the current goal. It does not state another proposition or supply a proof term.',
            scope,{targetIds:[...targetIds],proofStatus:'not checked'});
          break;
        default: reject(n,'ProjectionCommand','No projection for ' + n.kind);
      }
    }
  }
  visit(program.commands,[],propositions);
  function commentScopes(commands, scope = []) {
    for (const cmd of commands) if (cmd.kind === 'Cases') {
      for (const branch of cmd.args) {
        const path = [...scope,branch.name];
        for (const c of comments) if (c.line >= branch.line && c.line <= branch.endLine) c.scope = path;
        commentScopes(branch.commands,path);
      }
    }
  }
  for (const comment of comments) comment.scope = [];
  commentScopes(program.commands);
  const streams = {statement:'',body:''};
  for (const r of rows) {
    const key = r.section;
    if (streams[key]) streams[key] += r.id === targetIds[1] ? ' ' : '\n';
    r.cnlRange = {start:streams[key].length, end:streams[key].length+r.cnl.length};
    streams[key] += r.cnl;
  }
  const report = {format:'humanproof-canonical-cnl/1',parser:grammar.version,rows,prose,clauses:rows.map(r=>r.cnl),
          streams,scaffolding,comments,aliases:Object.fromEntries(aliases),targetIds,
          verification:'Controlled English reparsed and compared structurally. No Lean proof check.'};
  if (evidence) attachEvidence(report, source, evidence);
  return report;
}
// Optional extracted elaborator events can annotate the independently produced
// rows. Reject stale or misaddressed evidence before adding a single reference.
// The surface extractor indexes UTF-8 bytes. JS syntax nodes index UTF-16.
function attachEvidence(report, source, evidence) {
  const sha256 = require('node:crypto').createHash('sha256').update(source).digest('hex');
  const bytes = Buffer.from(source,'utf8');
  const fail = message => reject({line:1,column:1,start:0},'Evidence',message);
  if (!evidence || evidence.sha256 !== sha256 || !Array.isArray(evidence.steps))
    fail('Expected extraction evidence for these exact Lean source bytes');
  const index = new Map();
  for (const [i,event] of evidence.steps.entries()) {
    const span = event.span;
    if (!span || !Number.isInteger(span.startByte) || !Number.isInteger(span.endByte) ||
        span.startByte<0 || span.endByte<=span.startByte || span.endByte>bytes.length ||
        bytes.subarray(span.startByte,span.endByte).toString('utf8') !== event.source)
      fail('Invalid extracted source range at event '+i);
    const ref = {index:i,kind:event.kind,scope:event.scope,goalsBefore:event.goalsBefore,goalsAfter:event.goalsAfter,pending:event.pending};
    const key = span.startByte + ':' + span.endByte;
    if (!index.has(key)) index.set(key,[]);
    index.get(key).push(ref);
  }
  const matched = new Set(), pending = new Set();
  const branches = report.rows.filter(r=>r.kind === 'Branch');
  const scopeNumbers = path => path.map((name,i) => branches.find(r =>
    r.name === name && equal(r.scope,path.slice(0,i+1)))?.line);
  for (const row of [...report.rows,...report.prose,...report.scaffolding]) {
    const pos = row.eventRange || row;
    const key = Buffer.byteLength(source.slice(0,pos.start)) + ':' + Buffer.byteLength(source.slice(0,pos.end));
    const hits = index.get(key);
    if (hits) {
      row.evidence = hits;
      for (const event of hits) {
        const scope = row.kind === 'Branch' ? row.scope.slice(0,-1) : row.scope;
        if (event.scope && !equal(event.scope,scopeNumbers(scope))) fail('Wrong branch in evidence at line '+row.line);
        matched.add(event.index);
        for (const id of event.pending || []) pending.add(id);
        if (event.pending?.length) row.proofStatus = 'pending';
      }
      if (row.kind === 'Hint' && hits.some(event => !equal(event.goalsBefore,event.goalsAfter) || event.pending?.length))
        fail('The prose event changes proof state');
    }
  }
  if (evidence.parameters) {
    const xs=report.rows.filter(r=>r.kind==='Binder');
    if (xs.length !== evidence.parameters.length) fail('Parameter count does not match');
    for (const [i,id] of evidence.parameters.entries()) {
      const row = xs[i], local=evidence.locals?.[id];
      if (!local || local.name!==row.name || local.isProp!==(row.role==='assumption'))
        fail('Mismatched parameter in extraction evidence');
      row.extractedBinder=id;
    }
  }
  report.evidence = {sha256,matched:matched.size,events:evidence.steps.length,matchedPending:[...pending],policy:'Exact UTF-8 ranges only.'};
}
function project(source,options) { return projectAst(parseLean(source),source,options); }
module.exports = {project,projectAst,tex};
if (require.main === module) {
  try {
    const path = process.argv[2];
    if (!path) throw new Error('Usage: node experiments/project.cjs PROGRAM.lean');
    const text = require('node:fs').readFileSync(path,'utf8');
    const evidence = process.argv[3] && JSON.parse(require('node:fs').readFileSync(process.argv[3],'utf8'));
    console.log(JSON.stringify(project(text,{evidence}),null,2));
  } catch (e) {
    console.error(JSON.stringify({code:e.code || 'Input',message:e.message,line:e.line,column:e.column,cnl:e.cnl,detail:e.diagnostic}));
    process.exitCode = 1;
  }
}
