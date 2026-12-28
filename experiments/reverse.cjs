'use strict';
// Parser for the emitted HumanProof language. No trace, source proof, or theorem
// database is consulted. This checks a small surface grammar and local roles,
// not Lean elaboration, proof search, or the truth of an obligation.
const reserved = new Set(('Hint by fun let in have theorem def example assume do if then else end ' +
  'open scoped import set_option declarative rcases with choose conclude calc true false ' +
  'Continuous ContinuousOn sorry admit axiom exact show from where match return').split(' '));
const constructors = new Map([
  ['Continuous', 1], ['ContinuousOn', 2],
  ['Set.Icc', 2], ['Set.Ico', 2], ['Set.Ioc', 2], ['Set.Ioo', 2]
]);
const precedence = new Map([
  ['→', 1], ['∨', 2], ['∧', 3],
  ...['=', '≠', '<', '>', '≤', '≥', '∈'].map(x => [x, 4]),
  ['+', 5], ['-', 5], ['*', 6], ['/', 6], ['^', 7]
]);
const associatingRight = new Set(['→', '∨', '∧', '^']);
const spanKeys = new Set(['start', 'end', 'line', 'column', 'endLine', 'endColumn']);
function span(first, last = first) {
  return {start: first.start, end: last.end, line: first.line, column: first.column,
    endLine: last.endLine, endColumn: last.endColumn};
}
function node(kind, first, last, args = [], extra = {}) {
  return {kind, args, ...extra, ...span(first, last)};
}
function fail(token, code, message) {
  const err = new SyntaxError(message + ' at ' + token.line + ':' + token.column);
  Object.assign(err, {code, offset: token.start, ...span(token)});
  throw err;
}
function point(offset, line, column) {
  return {start: offset, end: offset, line, column, endLine: line, endColumn: column};
}
function after(t) { return point(t.end, t.endLine, t.endColumn); }

// Half-open UTF-16 offsets, one-based lines and columns. Comments are never
// parsed as commands. The line structure is kept for the indentation grammar.
function tokenize(source) {
  if (typeof source !== 'string') throw new TypeError('Expected Lean source text');
  const rows = [];
  let row = [], pos = 0, line = 1, bol = 0;
  const word = /[A-Za-z][A-Za-z_0-9']*(?:\.[A-Za-z][A-Za-z_0-9']*)*/y;
  const digits = /[0-9]+/y;
  function flush() { if (row.length) rows.push(row); row = []; }
  while (pos < source.length) {
    const ch = source[pos];
    if (ch === ' ') { pos++; continue; }
    if (ch === '\n' || source.startsWith('\r\n', pos)) {
      flush(); pos += ch === '\r' ? 2 : 1; line++; bol = pos; continue;
    }
    if (source.startsWith('--', pos)) {
      const stop = source.indexOf('\n', pos + 2);
      pos = stop < 0 ? source.length : stop;
      continue;
    }
    const start = pos, at = point(pos, line, pos - bol + 1);
    let kind = 'symbol', decoded;
    if (ch === '"') {
      kind = 'string';
      pos++; decoded = '';
      while (pos < source.length && source[pos] !== '"') {
        const c = source[pos++];
        if (c === '\n' || c === '\r') fail(at,'String','A Hint string must end on the same line');
        if (c !== '\\') {
          if (c.charCodeAt(0) < 32) fail(point(pos-1,line,pos-bol),'String','Escape control characters in Hint text');
          decoded += c; continue;
        }
        const escapeAt = point(pos-1,line,pos-bol);
        const code = source[pos++];
        const simple = {'"':'"', "'":"'", '\\':'\\', n:'\n', t:'\t', r:'\r'};
        if (Object.hasOwn(simple, code)) decoded += simple[code];
        else if (code === 'x' || code === 'u') {
          const len = code === 'x' ? 2 : 4;
          const hex = source.slice(pos,pos+len);
          if (hex.length !== len || !/^[0-9a-fA-F]+$/.test(hex)) fail(escapeAt,'Escape','Invalid hexadecimal string escape');
          decoded += String.fromCharCode(parseInt(hex,16)); pos += len;
        } else fail(escapeAt,'Escape','Unsupported Lean string escape');
      }
      if (pos >= source.length) fail(at,'String','Unclosed Hint string');
      if (/[\uD800-\uDFFF]/u.test(decoded)) fail(at,'String','Invalid Unicode scalar in Hint text');
      pos++;
    } else if (/[A-Za-z]/.test(ch)) {
      word.lastIndex = pos; word.exec(source); pos = word.lastIndex; kind = 'word';
    } else if (/[0-9]/.test(ch)) {
      digits.lastIndex = pos; digits.exec(source); pos = digits.lastIndex; kind = 'digits';
    } else if (source.startsWith(':=', pos) || source.startsWith('=>', pos)) pos += 2;
    else if ('()⟨⟩:,|·ℝ∃→∧∨=≠<>≤≥∈+-*/^'.includes(ch)) pos++;
    else fail(at, 'Lexical', ch === '\t' ? 'Use spaces for Lean layout' : 'Unsupported Lean character ' + JSON.stringify(ch));
    row.push({kind, value: source.slice(start, pos), ...(decoded === undefined ? {} : {decoded}), ...at, end: pos, endColumn: pos - bol + 1});
  }
  flush();
  return {rows, eof: point(pos, line, pos - bol + 1)};
}
function isName(t) {
  return t && t.kind === 'word' && !t.value.includes('.') && !reserved.has(t.value);
}
class Cursor {
  constructor(tokens, eof) {
    this.tokens = tokens; this.i = 0;
    this.eof = eof || (tokens.length ? after(tokens.at(-1)) : point(0, 1, 1));
  }
  peek() { return this.tokens[this.i] || this.eof; }
  at(s) { return this.peek().value === s; }
  take() {
    if (this.i === this.tokens.length) fail(this.eof, 'UnexpectedEnd', 'Unexpected end of clause');
    return this.tokens[this.i++];
  }
  expect(s) {
    if (!this.at(s)) fail(this.peek(), 'Expected', 'Expected ' + s + ', found ' + (this.peek().value || 'end of clause'));
    return this.take();
  }
  name() {
    if (!isName(this.peek())) fail(this.peek(), 'Identifier', 'Expected a nonreserved local identifier');
    return this.take();
  }
  finish() {
    if (this.i < this.tokens.length) fail(this.peek(), 'Trailing', 'Unexpected trailing token ' + this.peek().value);
  }
  atom(argument = false) {
    const first = this.peek();
    if (this.at('(')) {
      this.take();
      const inner = this.expression();
      const last = this.expect(')');
      return {...inner, ...span(first, last)};
    }
    if (this.at('ℝ')) return node('Type', first, this.take(), [], {name: 'ℝ'});
    if (first.kind === 'digits') return node('Number', first, this.take(), [], {value: first.value});
    if (constructors.has(first.value)) {
      if (argument) fail(first, 'Application', 'Parenthesize a constructor application used as an argument');
      const name = this.take().value;
      const args = [];
      for (let i = 0; i < constructors.get(name); i++) {
        if (!this.startsAtom()) fail(this.peek(), 'Arity', name + ' needs ' + constructors.get(name) + ' arguments');
        args.push(this.atom(true));
      }
      if (name.startsWith('Set.I')) return node('Interval', first, args.at(-1), args,
        {leftClosed: name.at(-2) === 'c', rightClosed: name.at(-1) === 'c'});
      return node(name, first, args.at(-1), args);
    }
    if (isName(first)) return node('Variable', first, this.take(), [], {name: first.value});
    fail(first, 'Expression', 'Expected a term, found ' + (first.value || 'end of clause'));
  }
  startsAtom() {
    const t = this.peek();
    return isName(t) || constructors.has(t.value) || t.kind === 'digits' || this.at('(') || this.at('ℝ');
  }
  binding() {
    const head = this.take(), exists = head.value === '∃', binder = this.name();
    const variable = node('Variable', binder, binder, [], {name: binder.value});
    let annotation = null;
    if (exists || this.at(':')) {
      this.expect(':');
      const type = this.expect('ℝ');
      annotation = node('Type', type, type, [], {name: 'ℝ'});
    }
    this.expect(exists ? ',' : '=>');
    const body = this.expression();
    return node(exists ? 'Exists' : 'Lambda', head, body, [variable, body], {name: binder.value, annotation});
  }
  expression(min = 1) {
    let left;
    if (this.at('fun') || this.at('∃')) left = this.binding();
    else {
      left = this.atom();
      while (this.startsAtom()) {
        if (!['Variable', 'Lambda'].includes(left.kind)) fail(this.peek(), 'Application', 'Expected a unary real-valued function');
        const arg = this.atom(true);
        left = node('Call', left, arg, [arg], {callee: left});
      }
    }
    while ((precedence.get(this.peek().value) || 0) >= min) {
      const opToken = this.take(), op = opToken.value, rank = precedence.get(op);
      if (rank === 4 && left.kind === 'Relation') fail(opToken, 'Relation', 'A chain must use explicit conjunctions');
      const right = this.expression(rank + (associatingRight.has(op) ? 0 : 1));
      if (rank >= 4) left = node(rank === 4 ? 'Relation' : 'Binary', left, right, [left, right], {op});
      else {
        const kind = op === '∨' ? 'Or' : op === '∧' ? 'And' : left.kind === 'Type' ? 'Arrow' : 'Implies';
        left = node(kind, left, right, [left, right]);
      }
    }
    return left;
  }
}

// Roles are intentionally only those supported by the emitter. Standalone
// expressions may have free identifiers. A complete program is always closed.
const real = 'Real', fn = 'Real → Real', prop = 'Prop', set = 'Set Real';
function add(env, token, type, proposition = null) {
  const name = token.value || token.name;
  if (env.has(name)) fail(token, 'Duplicate', 'Duplicate binding ' + name);
  env.set(name, {type, proposition});
}
function infer(t, env, expected = null, free = false) {
  const a = t.args;
  const requireRole = (x, role) => infer(x, env, role, free);
  let type;
  switch (t.kind) {
    case 'Type': case 'Arrow':
      if (t.kind === 'Arrow' && (a[0].kind !== 'Type' || a[1].kind !== 'Type'))
        fail(t, 'Type', 'Only ℝ → ℝ is a supported function type');
      type = 'Type'; break;
    case 'Number': type = real; break;
    case 'Variable': {
      const binding = env.get(t.name);
      if (!binding && !free) fail(t, 'Scope', 'Unbound identifier ' + t.name);
      if (!binding) {
        type = expected || real;
        env.set(t.name, {type});
      } else type = binding.type;
      break;
    }
    case 'Call': requireRole(t.callee, fn); requireRole(a[0], real); type = real; break;
    case 'Binary': requireRole(a[0], real); requireRole(a[1], real); type = real; break;
    case 'Relation':
      requireRole(a[0], real); requireRole(a[1], t.op === '∈' ? set : real); type = prop; break;
    case 'And': case 'Or': case 'Implies':
      requireRole(a[0], prop); requireRole(a[1], prop); type = prop; break;
    case 'Interval': requireRole(a[0], real); requireRole(a[1], real); type = set; break;
    case 'Continuous': case 'ContinuousOn':
      requireRole(a[0], fn); if (a[1]) requireRole(a[1], set); type = prop; break;
    case 'Lambda': case 'Exists': {
      const local = new Map(env);
      add(local, a[0], real);
      infer(a[1], local, t.kind === 'Lambda' ? real : prop, free);
      type = t.kind === 'Lambda' ? fn : prop;
      break;
    }
    default: fail(t, 'Unsupported', 'Unknown expression kind ' + t.kind);
  }
  if (expected && type !== expected) fail(t, 'Role', 'Expected ' + expected + ', found ' + type);
  return type;
}
function parseExpr(source) {
  const {rows, eof} = tokenize(source);
  const c = new Cursor(rows.flat(), eof), expr = c.expression();
  c.finish(); infer(expr, new Map(), null, true);
  return expr;
}
function declaredType(expr, env) {
  infer(expr, env, 'Type');
  return expr.kind === 'Type' ? real : fn;
}
function header(tokens, env) {
  const c = new Cursor(tokens), binders = [];
  c.expect('example');
  while (c.at('(')) {
    const start = c.take(), names = [c.name()];
    while (!c.at(':')) names.push(c.name());
    c.take();
    const expression = c.expression();
    const last = c.expect(')');
    const parameter = ['Type', 'Arrow'].includes(expression.kind);
    const type = parameter ? declaredType(expression, env) : infer(expression, env, prop);
    for (const token of names) {
      add(env, token, type, parameter ? null : expression);
      binders.push(node('Binder', start, last, [expression], {name: token.value, role: parameter ? 'parameter' : 'assumption'}));
    }
  }
  c.expect(':');
  const target = c.expression();
  infer(target, env, prop);
  c.expect(':='); c.expect('by'); c.finish();
  return {binders, target};
}
function prelude(row) {
  const c = new Cursor(row), head = c.take(), last = row.at(-1);
  let result;
  if (head.value === 'import') {
    const name = c.at('ProseHint') ? c.take() : c.expect('HumanProof');
    result = node('Import', head, last, [], {name:name.value});
  }
  else if (head.value === 'open') {
    c.expect('scoped');
    result = node('OpenScoped', head, last, [], {name: c.expect('HumanProof').value});
  } else if (head.value === 'set_option') {
    const name = c.take(), value = c.take();
    const bool = name.value === 'humanProof.auto';
    if (!bool && name.value !== 'maxHeartbeats') fail(name, 'Option', 'Unsupported Lean option ' + name.value);
    if (bool ? !['true', 'false'].includes(value.value) : value.kind !== 'digits')
      fail(value, 'Option', 'Invalid value for ' + name.value);
    result = node('SetOption', head, last, [], {name: name.value, value: value.value});
  } else fail(head, 'Preamble', 'Unsupported declaration before example');
  c.finish();
  return result;
}
function parseLean(source) {
  const {rows, eof} = tokenize(source);
  let i = 0;
  const here = () => rows[i]?.[0] || eof;
  function rowAt(column) {
    if (i >= rows.length) fail(eof, 'UnexpectedEnd', 'Expected another Lean command');
    if (here().column !== column) fail(here(), 'Layout', 'Expected indentation to column ' + column);
    return rows[i++];
  }
  const preamble = [], prose = [], options = new Set(), scope = new Map();
  while (i < rows.length && here().value !== 'example') {
    const cmd = prelude(rowAt(1));
    if (cmd.kind === 'SetOption') {
      if (options.has(cmd.name)) fail(cmd, 'Option', 'Duplicate option ' + cmd.name);
      options.add(cmd.name);
    }
    preamble.push(cmd);
  }
  const proseImport = preamble[1]?.kind === 'Import' && preamble[1].name === 'ProseHint';
  const openIndex = proseImport ? 2 : 1;
  if (preamble[0]?.kind !== 'Import' || preamble[0].name !== 'HumanProof' ||
      preamble[openIndex]?.kind !== 'OpenScoped' || preamble.slice(openIndex+1).some(x => x.kind !== 'SetOption'))
    fail(preamble[0] || here(), 'Preamble', 'Expected import HumanProof and open scoped HumanProof');
  const signature = rowAt(1).slice();
  while (signature.at(-1).value !== 'by') {
    if (i >= rows.length || here().column === 1 || here().value === 'declarative')
      fail(here(), 'Header', 'Expected an example ending with := by');
    signature.push(...rows[i++]);
  }
  const {binders, target} = header(signature, scope);
  const marker = here(), declaration = new Cursor(rowAt(marker.column));
  if (marker.column <= 1) fail(marker, 'Layout', 'Indent declarative beneath example');
  declaration.expect('declarative'); declaration.finish();

  function block(parent, env, scope = []) {
    const commands = [];
    const indent = here().column;
    if (i === rows.length || indent <= parent) fail(here(), 'Layout', 'Expected an indented proof block');
    while (i < rows.length) {
      const row = rowAt(indent), c = new Cursor(row);
      const head = c.take(), last = row.at(-1);
      switch (head.value) {
        case 'Hint': {
          if (!proseImport) fail(head,'HintImport','Hint requires import ProseHint');
          const literal = c.take();
          if (literal.kind !== 'string') fail(literal,'HintString','Expected one quoted Lean string after Hint');
          c.finish();
          // Authored prose stays outside the command stream and the environment.
          // Keep the command boundary so equal words in different positions do not coincide.
          prose.push(node('Hint',head,last,[],{value:literal.decoded,raw:literal.value,
            literal:span(literal),scope:[...scope],before:commands.length}));
          break;
        }
        case 'conclude':
          c.finish();
          commands.push(node('Conclude', head, last));
          return commands;
        case 'have': {
          const label = c.name();
          c.expect(':'); const assertion = c.expression(); c.finish();
          infer(assertion, env, prop); add(env, label, prop, assertion);
          commands.push(node('Have', head, last, [assertion], {name: label.value}));
          break;
        }
        case 'let': {
          const label = c.name();
          c.expect(':'); const type = c.expression();
          const required = declaredType(type, env);
          c.expect(':='); const value = c.expression(); c.finish();
          infer(value, env, required); add(env, label, required);
          commands.push(node('Let', head, last, [type, value], {name: label.value}));
          break;
        }
        case 'choose': {
          c.expect('⟨'); const witness = c.name();
          c.expect(','); const h1 = c.name();
          c.expect(','); const h2 = c.name();
          c.expect('⟩'); c.expect(':');
          const exists = c.expression(); c.finish();
          if (exists.kind !== 'Exists' || exists.args[1].kind !== 'And')
            fail(exists, 'Choice', 'This three-name choice requires an existential with a conjunctive body');
          infer(exists, env, prop);
          add(env, witness, real);
          add(env, h1, prop, exists.args[1].args[0]);
          add(env, h2, prop, exists.args[1].args[1]);
          commands.push(node('Choose', head, last, [exists], {names: [witness.value, h1.value, h2.value]}));
          break;
        }
        case 'rcases': {
          const sourceName = c.name(), split = env.get(sourceName.value)?.proposition;
          if (split?.kind !== 'Or') fail(sourceName, 'Cases', 'Expected a disjunction in scope for rcases');
          c.expect('with');
          const labels = [c.name()];
          c.expect('|'); labels.push(c.name()); c.finish();
          if (labels[0].value === labels[1].value) fail(labels[1], 'Duplicate', 'Distinct case labels required');
          const branches = [];
          for (let k = 0; k < labels.length; k++) {
            const next = here();
            if (next.value !== '·') fail(next, 'Cases', 'Expected branch ' + (k + 1) + ' of the disjunction');
            const bullet = new Cursor(rowAt(indent)); bullet.expect('·'); bullet.finish();
            const local = new Map(env);
            add(local, labels[k], prop, split.args[k]);
            const body = block(indent, local, [...scope,labels[k].value]);
            branches.push(node('Branch', next, body.at(-1), body, {name: labels[k].value, commands: body}));
          }
          commands.push(node('Cases', head, branches.at(-1), branches,
            {name: sourceName.value, names: labels.map(t => t.value)}));
          return commands;
        }
        case 'calc': {
          c.finish();
          const edges = [], column = here().column;
          if (i === rows.length || column <= indent) fail(here(), 'Layout', 'Expected indented calculation links');
          while (i < rows.length && here().column > indent) {
            const step = new Cursor(rowAt(column));
            const edge = step.expression(); step.finish();
            if (edge.kind !== 'Relation') fail(edge, 'Calculation', 'Each calculation link must be a comparison');
            infer(edge, env, prop); edges.push(edge);
          }
          commands.push(node('Calc', head, edges.at(-1), edges));
          break;
        }
        default: fail(head, 'Command', 'Unsupported HumanProof command ' + head.value);
      }
    }
    fail(eof, 'Conclusion', 'Unfinished proof block, expected conclude or a complete case split');
  }
  const commands = block(marker.column, scope);
  if (i !== rows.length) fail(here(), 'Trailing', 'Unexpected command after the proof block');
  return node('Program', preamble[0], commands.at(-1), [...preamble, ...binders, target, ...commands],
    {preamble, binders, target, commands, prose});
}

// Canonical syntax retains bound names, types, commands and operator choices.
// It ignores whitespace, comments, redundant grouping and coordinates.
function semantic(tree) { return stripSpans(tree, new WeakMap()); }
function stripSpans(tree, seen) {
  if (!tree || typeof tree !== 'object') return tree;
  if (seen.has(tree)) return seen.get(tree);
  const out = Array.isArray(tree) ? [] : {};
  seen.set(tree, out);
  for (const [k, v] of Object.entries(tree)) if (!spanKeys.has(k)) out[k] = stripSpans(v, seen);
  return out;
}
// The normal semantic view retains decoded Hint text, its scope and placement.
// This second view deliberately erases only inert prose and its helper import.
function semanticLogic(program) {
  const remove = n => n.kind !== 'Import' || n.name !== 'ProseHint';
  return semantic({...program, prose:[], args:program.args.filter(remove), preamble:program.preamble.filter(remove)});
}
function eraseProse(source) {
  const program = parseLean(source);
  const omit = [...program.prose,...program.preamble.filter(t => t.kind === 'Import' && t.name === 'ProseHint')];
  let out = source;
  for (const n of omit.sort((a,b) => b.start-a.start)) {
    const start = source.lastIndexOf('\n',n.start-1)+1;
    const newline = source.indexOf('\n',n.end);
    const end = newline < 0 ? source.length : newline + 1;
    // Keep an unrelated trailing line comment, if present.
    out = source.slice(n.end,end).trim() ? out.slice(0,n.start)+out.slice(n.end) :
                                           out.slice(0,start)+out.slice(end);
  }
  return out;
}
module.exports = {parseLean, parseExpr, semantic, semanticLogic, eraseProse};
