#!/usr/bin/env python3
"""Replay in the pinned HumanProof project through lake env. No library is built in place."""
from pathlib import Path
import hashlib, json, os, re, subprocess, sys, tempfile

here = Path(__file__).resolve().parent
human = Path.cwd()
if not (human / "HumanProof.lean").is_file() or "LEAN_PATH" not in os.environ:
    sys.exit("Run from the HumanProof Lean package using lake env python3 /path/to/replay.py")

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def run(cmd, cwd, env):
    proc = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True, timeout=360)
    return proc.returncode, proc.stdout

manifest = json.loads((human / "lake-manifest.json").read_text())
module_source = here.parent / "ProseHint.lean"
result = {
    "lean": subprocess.check_output(["lean", "--version"], text=True).strip(),
    "mathlib": next(x["rev"] for x in manifest["packages"] if x["name"] == "mathlib"),
    "humanProofSha256": digest(human / "HumanProof.lean"),
    "sourceSha256": {p.name: digest(p) for p in [module_source, here / "HumanCNL.lean",
        here / "Examples.lean", here / "HintCheck.lean", here / "Mutations.lean", Path(__file__).resolve()]},
    "checks": {}
}
flags = ["lean", "-j1", "-DwarningAsError=true"]
expected = {
    "wrongBinder": "Type mismatch: Hypothesis",
    "wrongGuard": "Type mismatch: Hypothesis",
    "mismatchedTarget": "not definitionally equal to target",
    "wrongDefinition": "Type mismatch",
    "wrongReason": "Type mismatch",
    "cyclicReason": "Unknown identifier `invented`",
    "unresolvedPremise": "case obligation.conclusion",
    "wrongWitnessType": "Application type mismatch",
    "wrongWitnessValue": "Tactic `rfl` failed",
    "swappedReasons": "Application type mismatch",
    "leakingPair": "Unknown identifier `leftNew`",
    "badPosition": "Application type mismatch",
    "beyondChain": "Application type mismatch",
    "zeroLink": "link number must be between 1 and 256",
    "wrongBranch": "¬P",
    "inertText": "case obligation.conclusion",
    "nonliteralHint": "expected string literal",
}
with tempfile.TemporaryDirectory(prefix="replay-", dir=here) as tmp:
    env = dict(os.environ)
    env["LEAN_PATH"] = tmp + os.pathsep + env["LEAN_PATH"]
    for path in [module_source, here / "HumanCNL.lean", here / "Examples.lean",
                 here / "HintCheck.lean", here / "Mutations.lean"]:
        build = path.name in ("HumanCNL.lean", "ProseHint.lean")
        args = flags + (["-o", str(Path(tmp) / (path.stem + ".olean"))] if build else []) + [path.name]
        rc, output = run(args, path.parent, env)
        r = {"exit": rc, "command": " ".join(args).replace(tmp, "<build>")}
        result["checks"][path.name] = r
        if path.name != "Mutations.lean":
            if rc != 0:
                sys.exit(output)
            names = re.findall(r"^'([^']+)' does not depend on any axioms$", output, re.M)
            target_count = {"Examples.lean": 7, "HintCheck.lean": 1}.get(path.name, 0)
            if len(set(names)) != target_count:
                sys.exit("Unexpected axiom report: " + output)
            if names:
                r["noAxioms"] = names
            continue
        if rc != 1:
            sys.exit(f"Expected Lean diagnostic exit 1, got {rc}.\n{output}")
        markers = [(k, row.split()[-1]) for k, row in enumerate(path.read_text().splitlines(), 1)
                   if row.startswith("-- reject ")]
        if [name for _, name in markers] != list(expected):
            sys.exit("Mutation list and expected-diagnostic table disagree")
        matched = {}
        for msg in re.split(r"(?m)(?=^Mutations\.lean:\d+:\d+: )", output):
            if not msg.strip():
                continue
            head = re.match(r"Mutations\.lean:(\d+):(\d+): error(?:\([^)]+\))?:", msg)
            if not head:
                sys.exit("Unexpected diagnostic: " + msg)
            n = int(head[1])
            tag = next((name for k, name in reversed(markers) if k < n), None)
            if tag is None or tag in matched or expected[tag] not in msg:
                sys.exit(f"Unexpected diagnostic in {tag}: {msg}")
            matched[tag] = {"line": n, "column": int(head[2]), "diagnostic": msg.strip()}
        if set(matched) != set(expected):
            sys.exit("Missing rejections: " + str(sorted(set(expected) - set(matched))))
        r["rejections"] = matched
print(json.dumps(result, indent=2, ensure_ascii=False))
