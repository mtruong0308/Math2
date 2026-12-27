#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
for f in TorusCore TW3 TwistedDefs Base Shell Next Amp Amp2 Link Erg Orbit Erg2 Hom Dense Dense2 Dense3 IntB Leta Final; do
  lean -o "$f.olean" "$f.lean"
done
