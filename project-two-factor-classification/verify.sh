#!/usr/bin/env bash
set -eu
here=$(cd "$(dirname "$0")" && pwd)
fc=$(cd "$1" && pwd)
cd "$here"
sha256sum --quiet -c sha256.txt
bash ../verify.sh "$fc"
cd "$fc"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$1:$1/..:$LEAN_PATH"
  for m in NativeClassifierBounds NativeClassifierCaps ClassifierClosure ClassifierLinked; do
    lean -j1 -s 65536 -o "$m.olean" "$m.lean"
  done
' bash "$here"
