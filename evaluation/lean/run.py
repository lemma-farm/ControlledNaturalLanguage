#!/usr/bin/env python3
"""Check generated Lean files and register real residual goals independently."""
from pathlib import Path
import argparse, collections, hashlib, json, os, re, resource, subprocess, sys

HERE = Path(__file__).resolve().parent
HEAD = re.compile(r'^theorem reading(?:\s|$).* := by$')
IMPORT = re.compile(r'import (?:Mathlib(?:\.[\w\']+)*|ProseHint|HumanProof|HumanCNL)$')
FORBID = re.compile(r'\b(?:sorry|admit|sorryAx|axiom|axioms|opaque|unsafe|partial|elab|macro|macro_rules|syntax|syntax_cat|initialize|builtin_initialize|instance|decreasing_by|implemented_by|run_tac|run_elab|run_meta|native_decide|attribute|register_option|deriving|set_option|example|theorem|def|structure|namespace|import|end|where|by|abbrev|termination_by|inductive|class|mutual|mutual_def|notation|command_elab|tactic_extension)\b|[;#`"]|(?<!\s)\\|\\(?!\s)|--|/-|-/|@\[|\x00')
OPTION = re.compile(r'set_option (?:humanProof\.auto false|(?:maxHeartbeats|maxRecDepth) [1-9]\d{0,7})$')
PRIMITIVE = re.compile(r'^(?:intro|fix|let|have|claim|suffices|choose|conclude|exact|rfl|apply|assumption|weApply|weShow|weDefine|weHave|takeWitness|supposing|forEach|respectively|recordLinks|citeLink|distinguish|constructor|left|right|declarative)(?:\s|$)')
def require(test, reason):
    if not test:
        raise ValueError(reason)
def guard(code):
    """Trusted generator format only. Never run this service on untrusted input."""
    imports, heading, body, structure, seen = [], None, False, False, False
    for n, line in enumerate(code.splitlines(), 1):
        if not line.strip():
            continue
        def ok(cond):
            require(cond, f"line {n} is outside the generated input grammar")
        s = line.strip()
        ok(not any(ord(c) < 32 for c in line))
        if line.startswith("import "):
            ok(not seen and IMPORT.fullmatch(line))
            imports.append(line)
            continue
        seen = True
        if HEAD.fullmatch(line):
            ok(not heading and not FORBID.search(line[len("theorem reading"):-len(" := by")]))
            heading = n
            continue
        if line.startswith(" "):
            if heading:
                if s.startswith("Hint "):
                    ok(body and re.fullmatch(r'Hint "(?:[^"\\]|\\.)*"', s))
                    ok(isinstance(json.loads(s[5:]), str))
                    continue
                ok(PRIMITIVE.match(s) and not FORBID.search(s))
                if not body:
                    ok(s == "declarative")
                    body = True
            else:
                ok(structure and ":" in s and not FORBID.search(s))
            continue
        structure = False
        if re.fullmatch(r'end(?: [\w.\']+)?', line):
            continue
        ok(not heading)
        if line.startswith('structure ') and line.endswith(' where'):
            ok(not FORBID.search(line[10:-6]))
            structure = True
        elif line.startswith('def '):
            ok(' := ' in line and not FORBID.search(line[4:]))
        elif OPTION.fullmatch(line):
            if 'maxHeartbeats' in line: ok(int(line.split()[-1]) <= 10000000)
            if 'maxRecDepth' in line: ok(int(line.split()[-1]) <= 16384)
        else:
            ok(line in ('section','noncomputable section') or
               re.fullmatch(r'(?:open(?: scoped)?|namespace|section) [\w.\' ]+', line))
    require('import HumanProof' in imports and heading and body, 'Missing import, theorem reading or declarative block')
    return tuple(imports), heading

def prepare(src, folder):
    raw = src.read_bytes()
    require(len(raw) <= 1024 * 1024, 'Input limit is 1 MiB per draft')
    code = raw.decode('utf-8')
    imports, n = guard(code)
    lines = code.splitlines(keepends=True)
    lines[n-1] = lines[n-1].replace('theorem reading', '#record reading', 1)
    companion = folder / 'companion.lean'
    companion.write_text('import GapCheck\n' + ''.join(lines))
    return imports, companion

def adjust(o):
    if isinstance(o, list):
        return [adjust(i) for i in o]
    if isinstance(o, dict):
        return {k: v - 1 if k == 'line' and 'column' in o else adjust(v) for k, v in o.items()}
    return o

def summarize(native, companion):
    errs = [m for m in native['messages'] if m['severity'] == 'error']
    records = [json.loads(m['data'].removeprefix('PROSPECTIVE_GAPS ')) for m in companion['messages']
               if m['severity'] == 'information' and m['data'].startswith('PROSPECTIVE_GAPS ')]
    failures = []
    for mode, side in [('draft',native), ('companion',companion)]:
        for msg in side['messages']:
            text = msg.get('data', '')
            if ('PANIC at ' in text or 'declaration uses ' in text and 'sorry' in text or
                msg['severity'] == 'error' and not (mode == 'draft' and msg.get('kind') == 'Tactic.unsolvedGoals')):
                failures.append(mode + ': ' + text[:1200])
    if len(records) != 1:
        failures.append('Expected exactly one completed gap report')
    report = adjust(records[0]) if len(records) == 1 else None
    if report:
        goals = report['goals']
        native_text = '\n\n'.join(m['data'].removeprefix('unsolved goals\n') for m in errs)
        companion_text = '\n\n'.join(g['display'] for g in goals)
        if native_text.split() != companion_text.split():
            failures.append('The two runs do not report the same ordered goal displays')
        if bool(goals) != native['errors']:
            failures.append('Native open-goal status differs from companion')
    if companion['errors']:
        failures.append('Companion had an elaboration error')
    return dict(status='invalid' if failures else ('open' if errs else 'closed'), gaps=report,
                issues=failures, draftErrors=len(errs), companionErrors=companion['errors'])

def invoke(paths, opts, env):
    single = len(paths)==1
    args = ['lean', '-j1', '-M', str(opts.memory)]
    args += ['--json',str(paths[0])] if single else ['--run',str(HERE/'Batch.lean'),*map(str,paths)]
    def bound():
        sz = opts.address_space * 1024 * 1024
        resource.setrlimit(resource.RLIMIT_AS, (sz, sz))
    p = subprocess.run(args,cwd=HERE,env=env,capture_output=True,text=True,
                       preexec_fn=bound,timeout=opts.timeout)
    require(p.returncode in (0,1) and not p.stderr.strip(),
            f'Lean process failed ({p.returncode}): '+(p.stderr+p.stdout)[:2000])
    lines = [s for s in p.stdout.splitlines() if s.strip()]
    require(not any('PANIC at ' in s for s in lines), 'Lean internal panic')
    if single:
        messages = [json.loads(s) for s in lines]
        packets = [dict(file=str(paths[0]), messages=messages,
                        errors=any(m['severity']=='error' for m in messages))]
    else:
        require(all(s.startswith('PROSPECTIVE_FILE ') for s in lines),'Unexpected non-JSON frontend output')
        packets = [json.loads(s.removeprefix('PROSPECTIVE_FILE ')) for s in lines]
    require([p['file'] for p in packets] == [str(x) for x in paths], 'Incomplete or reordered frontend output')
    require(bool(p.returncode) == any(x['errors'] for x in packets),'Unexplained Lean process exit')
    for item in packets:
        item['processExit']=p.returncode
        item['mode']='lean' if single else 'fresh-command-state'
    return packets

def save(path, data):
    path.write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n')

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--batch-size',type=int,default=10)
    parser.add_argument('--timeout',type=int,default=420,help='seconds per frontend invocation')
    parser.add_argument('--memory',type=int,default=16384,help='Lean memory threshold (MiB)')
    parser.add_argument('--address-space',type=int,default=32768,help='hard virtual address-space limit (MiB)')
    parser.add_argument('inputs',type=Path,nargs='+')
    opts=parser.parse_args()
    require(1 <= opts.batch_size <= 64,'Batch size must be in [1,64]')
    require('LEAN_PATH' in os.environ,'Use lake env python3 ... in the existing HumanProof package')
    require(all((HERE/f).is_file() for f in ('GapCheck.olean','ProseHint.olean','HumanCNL.olean')), 'Build extension modules first')
    env=dict(os.environ)
    env['LEAN_PATH']=str(HERE)+os.pathsep+os.pathsep.join(str(Path(x).resolve()) for x in env['LEAN_PATH'].split(os.pathsep) if x)
    out=opts.output.resolve()
    out.mkdir(parents=True,exist_ok=True)
    records,groups=[],collections.defaultdict(list)
    for i,src in enumerate(opts.inputs):
        src=src.resolve()
        f=out/f'{i:04d}-{src.stem}'
        f.mkdir(exist_ok=True)
        record=dict(file=str(src), directory=f.name)
        records.append(record)
        try:
            imports, companion=prepare(src,f)
            record['sha256']=hashlib.sha256(src.read_bytes()).hexdigest()
            groups[imports].append((src,companion,f,record))
        except (ValueError,OSError) as exc:
            record.update(status='rejected',issues=[str(exc)])
    for group in groups.values():
        for start in range(0,len(group),opts.batch_size):
            chunk=group[start:start+opts.batch_size]
            try:
                native=invoke([s for s,_,_,_ in chunk],opts,env)
                registered=invoke([c for _,c,_,_ in chunk],opts,env)
                for (_,_,f,r),a,b in zip(chunk,native,registered):
                    save(f/'draft.json',a)
                    save(f/'companion.json',b)
                    summary=summarize(a,b)
                    save(f/'report.json',summary)
                    r.update(status=summary['status'],issues=summary['issues'],
                             goalCount=len((summary['gaps'] or {}).get('goals',[])))
            except (ValueError,OSError,subprocess.TimeoutExpired) as e:
                for _,_,_,r in chunk:
                    r.update(status='infrastructure-error', issues=[str(e)[:2000]])
            save(out/'index.json',records)
    save(out/'index.json',records)
    print(json.dumps(records,ensure_ascii=False,indent=2))
    return int(any(r['status'] not in ('open','closed') for r in records))
if __name__=='__main__':
    sys.exit(main())
