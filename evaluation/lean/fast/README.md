# Optional context cache

This alternative [GapCheck module](GapCheck.lean) changes only the companion's reporting work. It collects the tactic metadata once per proof. Within that proof it reuses a local declaration display only for a non-let variable whose internal identifier, displayed name and instantiated type still agree, and only if a fresh Lean rendering contains the exact name and type as a complete, ungrouped line. Grouped hypotheses, local definitions and changed names fall back to ordinary printing. The independent full goal display is retained for every obligation. Large proofs can still have quadratic output size.

Build the [ordinary checker](../README.md) first. Then, from the repository root, run these commands with an installed HumanProof package.

```sh
fast="$PWD/evaluation/lean/fast"
cd /path/to/LeanHumanProofs/lean
lake env bash "$fast/build.sh"
lake env python3 "$fast/compare.py"
lake env python3 "$fast/build/run.py" --output "$fast/build/demo" "$fast/../synthetic/Open.lean"
```

The build copies the parent runner and its support modules into a separate directory. Arguments, exit rules and source locations follow the parent runner. The [comparison](compare.py) generates 150 synthetic assertions over real numbers, runs both companion implementations, and compares every JSON field including displays, contexts, tags and locations.

## Synthetic measurement

On one Linux host run with the pinned Lean toolchain, both versions returned 151 goals with 12,080 total local-context entries. The final uninstrumented report had the same canonical SHA-256 digest as the two timed versions, after removing timing fields from the latter. The digest is asserted by the comparison script.

| Companion phase | Original | Cached |
|---|---:|---:|
| Structured local declarations | 3.96 s | 0.27 s |
| Tactic source lookup | 1.17 s | 0.16 s |
| Independent Lean goal display | 4.02 s | 3.76 s |
| Total gap reporting | 9.25 s | 4.27 s |

Times came from temporary monotonic-clock probes around the reporting operations, excluding imports and JSON transport. The comparison script measures whole-process elapsed time instead, so host load and initialization affect the figures. This synthetic check establishes equality on the generated example only.
