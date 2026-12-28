#!/bin/bash
# Called from the pinned HumanProof project via lake env bash /path/to/verify.sh.
set -eu
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -DwarningAsError=true -o ProseHint.olean ProseHint.lean
for name in Bolzano Erased Mutated Quoted Deferred; do
  status=0
  lean "$name.lean" > "$name.log" 2>&1 || status=$?
  printf '%s exit %s, goals ' "$name" "$status"
  grep -c '^⊢' "$name.log"
  test "$status" = 1
  test "$(grep -c 'error:' "$name.log")" = 1
  grep -q 'error: unsolved goals' "$name.log"
  # Compare every pending goal including its entire context in order.
  sed -n '/error: unsolved goals/,$p' "$name.log" | tail -n +2 > "$name.goals"
done
test "$(grep -c '^⊢' Bolzano.goals)" = 27
cmp Bolzano.goals Erased.goals
cmp Bolzano.goals Quoted.goals
grep -F '⊢ g a < 17' Mutated.goals
! cmp -s Bolzano.goals Mutated.goals
echo 'The annotation and its wording leave all Lean goal contexts and targets unchanged.'
