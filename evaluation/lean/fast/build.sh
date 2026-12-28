#!/usr/bin/env bash
# Run after the parent build. Keep the original module available for comparison.
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")" && pwd)
: "${LEAN_PATH:?Run through lake env in the installed HumanProof package}"
mkdir -p "$here/build"
cp "$here"/../{HumanCNL.olean,ProseHint.olean,Batch.lean,run.py} "$here/build/"
cd "$here"
export LEAN_PATH="$here/build:$LEAN_PATH"
lean -j1 -DwarningAsError=true -o "$here/build/GapCheck.olean" GapCheck.lean
