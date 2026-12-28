#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:$LEAN_PATH"
for f in "$@"; do
  echo "== $f"
  lean -o "$f.olean" "$f.lean"
done
