"""Synthetic-only integration checks. Run after building the modules."""
from pathlib import Path
import json, tempfile, subprocess, sys
from run import guard

here=Path(__file__).resolve().parent
examples=here/'synthetic'
if not examples.exists():
    examples=here
good=(examples/'Open.lean').read_text()
assert guard(good)
for extra in ['axiom fabricated : False', 'macro "f" : term => `(False)',
              'unsafe def risk : Nat := 0', 'set_option pp.all true', '#eval 42',
              'def fabricated : False := sorryAx False true', 'def f : False := by sorry']:
    try:
        guard(good.replace('theorem reading',extra+'\ntheorem reading'))
    except ValueError:
        pass
    else:
        raise AssertionError(extra)
assert guard(good.replace('This is commentary, not a premise.', 'sorry, axiom and #eval in text.'))
paths=[examples/f'{s}.lean' for s in ['Bad','Closed','Open','Negation']]
with tempfile.TemporaryDirectory(prefix='synthetic-',dir=here) as tmp:
    out=Path(tmp)
    def run(files,folder):
        cmd=[sys.executable,str(here/'run.py'),'--output',str(folder),*map(str,files)]
        proc=subprocess.run(cmd,capture_output=True,text=True)
        return proc.returncode,json.loads(proc.stdout)
    code,allrows=run(paths,out/'batch')
    assert code==1 and [r['status'] for r in allrows]==['invalid','closed','open','open'],allrows
    assert [r['goalCount'] for r in allrows[1:]]==[0,2,3]
    assert any('Type mismatch' in s for s in allrows[0]['issues'])
    code,rows=run([paths[2]],out/'standalone')
    assert code==0 and rows[0]['status']=='open',rows
    def report(where):return json.loads((where/'report.json').read_text())['gaps']
    packet=report(out/'standalone'/rows[0]['directory'])
    assert packet==report(out/'batch'/allrows[2]['directory'])
    assert [g['range']['start']['line'] for g in packet['goals']]==[16,17]
    assert [g['tag'] for g in packet['goals']]==['obligation.intermediate','obligation.conclusion']
    assert [d['name'] for d in packet['goals'][0]['context']]==['a','h','b']
    assert packet['goals'][1]['context'][-1]['name']=='intermediate'
    assertions=[]
    for row in allrows:
        root=out/'batch'/row['directory']
        gaps=report(root)
        assertions.append(dict(file=Path(row['file']).name,sha256=row['sha256'],status=row['status'],
            goals=gaps['goals'] if gaps else None,
            errors=[m['data'] for m in json.loads((root/'draft.json').read_text())['messages']
                    if m['severity']=='error' and m['kind']!='Tactic.unsolvedGoals']))
    print(json.dumps(dict(syntheticOnly=True,batch=assertions,guardRejections=7,
         standaloneMatchesBatch=True,standaloneDraftExit=json.loads((out/'standalone'/rows[0]['directory']/'draft.json').read_text())['processExit'],
         standaloneCompanionExit=json.loads((out/'standalone'/rows[0]['directory']/'companion.json').read_text())['processExit']),indent=2,ensure_ascii=False))
