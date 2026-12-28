#!/usr/bin/env bash
# Run with lake env bash /path/to/evaluation/lean/build.sh in the HumanProof package.
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")" && pwd)
exp=$(cd "$here/../../experiments" && pwd)
: "${LEAN_PATH:?Run the build inside the installed Lean package using lake env}"
export LEAN_PATH="$here:$LEAN_PATH"
compile_module() {
  local source=$1
  local stem
  stem=$(basename "$source" .lean)
  (cd "$(dirname "$source")" && lean -j1 -DwarningAsError=true -o "$here/$stem.olean" "$stem.lean")
}
compile_module "$exp/ProseHint.lean"
compile_module "$exp/extension/HumanCNL.lean"
compile_module "$here/GapCheck.lean"
(cd "$here" && lean -j1 -DwarningAsError=true Batch.lean)
