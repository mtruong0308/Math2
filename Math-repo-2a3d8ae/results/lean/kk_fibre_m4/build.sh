#!/usr/bin/env bash
# Build m4's independent D=5 chain (T1..T8, Unconditional, FibreIdentityComplete)
# against ../kk_fibre and ../AmplitudePhi.lean.
# Lean needs every input file under the root directory, so the sources are staged in a
# throwaway build/ directory and compiled flat (module name = file name).
set -euo pipefail
cd "$(dirname "$0")"
BUILD="$PWD/.build"
rm -rf "$BUILD"
mkdir -p "$BUILD"
trap 'rm -rf "$BUILD"' EXIT
cp ../kk_fibre/*.lean ../AmplitudePhi.lean T{1,2,3,4,5,6,7,8}.lean Unconditional.lean FibreIdentityComplete.lean "$BUILD/"
cd "$BUILD"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
for f in Euclid HNF GenLat Bijection Count TripleCount SigmaCount Arith AmplitudePhi T1 T2 T3 T4 T5 T6 T7 T8 Unconditional; do
  echo "== $f"
  lean -o "$f.olean" "$f.lean"
done
echo "== FibreIdentityComplete"
lean -o FibreIdentityComplete.olean FibreIdentityComplete.lean
echo "M4 BUILD OK"
