"""Reproduce the compact U03 evidence using an installed LeanHumanProofs renderer."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True


def require(condition, message):
    if not condition:
        raise ValueError(message)


def project_branches(render, evidence):
    """Handle just the observed disjunction shape. Leave nested planning to the host."""
    original = render.Planner

    class BranchPlanner(original):
        def sequence(self, node):
            if node["kind"] != "Lean.Parser.Tactic.tacticSeq1Indented":
                return super().sequence(node)
            items = [self.resolve(x) for x in node["children"][0]["children"] if x["source"]]
            splits = [i for i, x in enumerate(items) if x["kind"] == "Lean.Parser.Tactic.rcases"]
            if not splits:
                return super().sequence(node)
            index, = splits
            bullets = items[index+1:]
            require(len(bullets) == 2 and all(b["kind"] == "Lean.cdot" for b in bullets),
                    "Expected the final two authored disjunction branches")
            body, notes = [], []
            for item in items[:index]:
                if item["kind"] == "HumanProof.proseHint":
                    note = self.event(item)
                    require(note["goalsBefore"] == note["goalsAfter"], "Hint changed a goal")
                    notes.append({"span": item["span"], "source": item["source"]})
                else:
                    body.extend(self.tactic(item))
            split = self.event(items[index])
            base, = split["goalsBefore"]
            require([g["tag"] for g in split["goalsAfter"]] == ["inl", "inr"],
                    "Expected two disjunction continuations")
            branches = []
            for bullet, goal in zip(bullets, split["goalsAfter"]):
                active = self.event(bullet)["goalsBefore"][0]
                seq, = self.sequences(bullet)
                before, = self.event(seq)["goalsBefore"]
                require(active["id"] == before["id"] == goal["id"] and
                        before["target"] == base["target"], "Unexpected branch goal")
                fresh, = render.added(base["locals"], before["locals"])
                dropped, = render.added(before["locals"], base["locals"])
                require(fresh["isProp"] and dropped["isProp"] and
                        dropped["name"] == split["source"].split()[1], "Unexpected case context")
                branches.append({"assumptions": [self.bind(fresh)],
                                 "target": render.formula(before, "target"),
                                 "body": super().sequence(seq), "span": bullet["span"]})
            body.append({"kind": "cases", "branches": branches, "span": split["span"],
                         "sourceKind": split["kind"], "authoredHints": notes})
            return body

    try:
        render.Planner = BranchPlanner
        return render.make_plan(evidence, allow_outlines=True)
    finally:
        render.Planner = original


def compact(data, original, named, planner_error):
    decl, = data["declarations"]
    require(data["source"]["text"].encode() == named, "Evidence is stale")
    require(decl["status"] == "outline" and data["automation"] == "disabled",
            "Expected an outline with automation disabled")
    shift = len(named) - len(original)

    def span(record):
        result = dict(record["span"])
        for side in ["start", "end"]:
            result[side+"Byte"] -= shift
            offset = result[side+"Byte"]
            require(original[:offset].count(b"\n")+1 == result[side+"Line"], "Line mismatch")
        src = original[result["startByte"]:result["endByte"]].decode()
        require(src == record["source"], "Source span mismatch")
        return result

    binder_ids, goal_ids, goals, bindings = {}, {}, {}, {}

    def local(record):
        key = binder_ids.setdefault(record["id"], f"b{len(binder_ids)+1}")
        fields = ("name", "type", "typeTex", "isProp", "value", "valueTex")
        entry = {k: record[k] for k in fields if k in record}
        if key in bindings:
            require(all(entry[k] == bindings[key][k] for k in ("name", "type")), "Binder mismatch")
        bindings[key] = entry
        return key

    def goal(record):
        key = goal_ids.setdefault(record["id"], f"g{len(goal_ids)+1}")
        entry = {k: record[k] for k in ("tag", "target", "targetTex")}
        entry["locals"] = [local(item) for item in record["locals"]]
        if "origin" in record:
            origin = record["origin"]
            entry["origin"] = {"kind": origin["kind"], "span": span(origin)}
        if key in goals:
            require(all(entry[k] == goals[key][k] for k in ("locals", "target")), "Goal mismatch")
        goals[key] = entry
        return key

    kinds = {"HumanProof.declarative", "HumanProof.proseHint", "HumanProof.statement",
             "HumanProof.selection", "HumanProof.conclusion", "Lean.Parser.Tactic.tacticLet__",
             "Lean.Parser.Tactic.rcases", "Lean.cdot"}
    events = []
    selected = [s for s in decl["steps"] if s["kind"] in kinds]
    bullets = [s["span"] for s in selected if s["kind"] == "Lean.cdot"]
    for s in selected:
        location = span(s)
        scope = [b["startLine"] for b in bullets
                 if b["startLine"] < location["startLine"] <= b["endLine"]]
        events.append(dict(kind=s["kind"], span=location, source=s["source"], scope=scope,
                           goalsBefore=[goal(g) for g in s["goalsBefore"]],
                           goalsAfter=[goal(g) for g in s["goalsAfter"]], pending=[]))
    pending = [goal(g) for g in decl["pendingGoals"]]
    for key in pending:
        origin = goals[key]["origin"]
        owner, = [e for e in events if e["span"] == origin["span"] and e["kind"] == origin["kind"]]
        owner["pending"].append(key)
    require(len(pending) == 27 and len(events) == 34, "Different U03 fixture")
    extraction = dict(schema=data["schema"], mode=data["mode"], automation=data["automation"],
                      declaration=decl["name"], status=decl["status"],
                      adaptation="The anonymous example was named theorem bolzano for extraction. "
                                 "All reported UTF-8 byte ranges refer to the unmodified example and "
                                 "were compared to the extractor source slices. End bytes are exclusive. "
                                 "Scope entries are enclosing bullet line numbers.",
                      rawEvents=len(decl["steps"]), plannerError=planner_error)
    return dict(schema="human-proof-surface/1", source="Bolzano.lean",
                sha256=hashlib.sha256(original).hexdigest(), extraction=extraction,
                statement=decl["statement"], statementTex=decl["statementTex"],
                parameters=[local(x) for x in decl["parameters"]], steps=events,
                goals=goals, locals=bindings, pendingGoals=pending)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("renderer", type=Path, help="External directory containing Extract.lean and render.py")
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--evidence", type=Path, help="Reuse an existing native export with matching source")
    parser.add_argument("--tex", type=Path, help="Write the adapted host's optional TeX projection")
    args = parser.parse_args()
    sys.path.insert(0, str(args.renderer.resolve()))
    import render
    raw = args.source.read_bytes()
    require(raw.count(b"\nexample ") == 1, "Expected one anonymous example")
    named = raw.replace(b"\nexample ", b"\ntheorem bolzano ", 1)
    if args.evidence:
        data = json.loads(args.evidence.read_bytes())
    else:
        with tempfile.TemporaryDirectory(dir=args.output.parent) as tmp:
            src, dst = Path(tmp)/"Named.lean", Path(tmp)/"Named.json"
            src.write_bytes(named)
            subprocess.run([args.lean, "--run", str(args.renderer/"Extract.lean"),
                            str(src), str(dst), "--outline"], check=True)
            data = json.loads(dst.read_bytes())
    error = None
    try:
        render.make_plan(data, allow_outlines=True)
    except render.RenderError as exc:
        error = str(exc)
    result = compact(data, raw, named, error)
    plan = project_branches(render, data)
    text = render.render_tex(plan)
    if args.tex:
        args.tex.write_text(text, encoding="utf-8")
    args.output.write_text(json.dumps(result, ensure_ascii=False, indent=2)+"\n", encoding="utf-8")
    print("Outline", len(result["steps"]), "events,", len(result["pendingGoals"]), "pending goals")


if __name__ == "__main__":
    main()
