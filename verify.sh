#!/usr/bin/env bash
set -eu
workspace=$(cd "$(dirname "$0")" && pwd)
checkout=$(cd "$1" && pwd)
cd "$workspace"
sha256sum --quiet -c sha256.txt
python3 verify_dimension_tree.py
python3 verify_sparse_cells.py | diff - sparse-cells-independent.json
cd "$checkout"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$1:$LEAN_PATH"
  while IFS= read -r mod; do
    src="$mod.lean"
    if [ ! -s "$mod.olean" ] || [ "$src" -nt "$mod.olean" ]; then
      echo "Checking $mod"
      lean -j1 -s 65536 -o "$mod.olean" "$src"
    fi
  done < build-order.txt
  lean -j1 -s 65536 UniformDimensionAudit.lean
  lean -j1 -s 65536 ThreeQuartersAudit.lean
  lean -j1 -s 65536 SparseCensusAudit.lean
' bash "$workspace"
