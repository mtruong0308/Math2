#!/usr/bin/env bash
# Rebuild everything from the repository sources.
#   bash build_all.sh
# Requires the repo at ../../../../results/lean/... relative to this file (i.e. the
# repository root .ultramath/<swarm>/<member>/work/).
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
# repository root: nearest ancestor that contains the contour tree (works both from
# .ultramath/<swarm>/<member>/work/ and from the folded results/lean/... location)
ROOT="$HERE"
while [ ! -d "$ROOT/results/lean/weil_positivity/contour/smxvckdmw/m5" ] && [ "$ROOT" != "/" ]; do
  ROOT="$(dirname "$ROOT")"
done
M5="$ROOT/results/lean/weil_positivity/contour/smxvckdmw/m5"
ARCH="$ROOT/results/lean/weil_positivity/contour/m5/ArchUnconditional.lean"

# 1. local copy of the contour/smxvckdmw/m5 tree (unconditional ExplicitFormula31Mult)
M5TREE="$HERE/../m5tree"
mkdir -p "$M5TREE"
cp "$M5"/*.lean "$M5"/build.py "$M5TREE/"
# 2. ArchUnconditional.lean (unconditional ArchimedeanIdentity): adapt its import to the
#    local base module name `WeilEFBase` and rename its `GaussProof` namespace to avoid a
#    clash with `GaussDigammaProof` (which is also part of the m5 tree).
sed -e 's/^import weil_explicit_formula/import WeilEFBase/' -e 's/GaussProof/GaussProofB/g' \
  "$ARCH" > "$M5TREE/ArchUnconditional.lean"

cd "$M5TREE"
export LEAN_PATH="$PWD:$LEAN_PATH"
python3 build.py                       # builds the 42 m5 files + ArchUnconditional

cd "$HERE"
export LEAN_PATH="$HERE:$M5TREE:$LEAN_PATH"
lean -o TestFunction.olean TestFunction.lean
lean -o Negative.olean Negative.lean
lean -o Main.olean Main.lean
lean -o Orbit.olean Orbit.lean
lean -o Converse.olean Converse.lean
lean -o PositiveDefinite.olean PositiveDefinite.lean
lean -o BochnerSchwartz.olean BochnerSchwartz.lean
lean Statements.lean                   # axiom transcript (part 1: test functions, orbit, reductions)
lean PrintStatements.lean              # exact statements (part 1)
lean BSStatements.lean                 # axiom transcript + statements (part 2: positive-definite route)
