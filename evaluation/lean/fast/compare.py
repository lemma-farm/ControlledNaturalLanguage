"""Generate 150 synthetic assertions and compare the entire reported JSON."""
import hashlib, json, os, subprocess, tempfile, time
from pathlib import Path
here=Path(__file__).resolve().parent
def digest(b):
    return hashlib.sha256(b).hexdigest()
source="""import GapCheck
open scoped HumanProof
set_option humanProof.auto false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
noncomputable section
#record reading (a b : ℝ) (P : ℝ → Prop) (h : a > 0) : a ≤ b := by
  declarative
    let x := a + 1
"""
source+=''.join(f'    have step_{n} : P (x + {n})\n' for n in range(1,151))+'    conclude\n'
assert digest(source.encode())=='508744a0a88f00c4f45be378c24efa2de384ef0199ffc3d22f5010b3ed16602d'
def run(module, scratch):
    if not (module/'GapCheck.olean').is_file():
        raise SystemExit('Build both versions first')
    env=dict(os.environ)
    env['LEAN_PATH']=str(module)+os.pathsep+os.pathsep.join(str(Path(x).resolve()) for x in env['LEAN_PATH'].split(os.pathsep) if x)
    start=time.monotonic()
    p=subprocess.run(['lean','-j1','--json','Verify.lean'],env=env,cwd=scratch,
                     capture_output=True,text=True,timeout=420,check=True)
    elapsed=time.monotonic()-start
    msgs=[json.loads(line) for line in p.stdout.splitlines()]
    assert not any(m['severity']=='error' or 'PANIC at' in m['data'] for m in msgs)
    report,=[json.loads(m['data'].removeprefix('PROSPECTIVE_GAPS ')) for m in msgs
             if m['data'].startswith('PROSPECTIVE_GAPS ')]
    return report, elapsed
with tempfile.TemporaryDirectory(dir=here/'build') as temp:
    (Path(temp)/'Verify.lean').write_text(source)
    base,t0=run(here.parent,temp)
    fast,t1=run(here/'build',temp)
assert base==fast
assert len(fast['goals'])==151 and sum(len(g['context']) for g in fast['goals'])==12080
fingerprint=digest(json.dumps(fast,ensure_ascii=False,sort_keys=True,separators=(',',':')).encode())
assert fingerprint=='aa03ce72fba4435ce09b2d101db9974f6f85b9d3acf3dd75cb5837e3887b7179'
print(json.dumps(dict(goals=151,contextEntries=12080,identical=True,reportSha256=fingerprint,
                      baselineElapsed=t0,cachedElapsed=t1),indent=2))
