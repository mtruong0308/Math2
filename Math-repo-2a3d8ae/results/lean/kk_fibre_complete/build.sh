#!/usr/bin/env bash
# Build the unconditional fibre identity (12.6) chain in this directory.
# Usage: bash build.sh
set -euo pipefail
export LEAN_PATH="$PWD:$PWD/kk_fibre:${LEAN_PATH:-}"
mkdir -p logs/kk_fibre
compile() {
  local src="$1" name="$2"
  echo "== $name"
  lean -o "$name.olean" "$src" > "logs/$name.out" 2>&1
}
for f in Euclid HNF GenLat Bijection Count TripleCount SigmaCount Arith; do
  compile "kk_fibre/$f.lean" "kk_fibre/$f"
done
compile step5_chi5.lean step5_chi5
compile Legendre.lean Legendre
compile Hensel.lean Hensel
compile AmplitudePhi.lean AmplitudePhi
compile Glue.lean Glue
compile Compare.lean Compare
compile Local.lean Local
compile Core.lean Core
compile LegendreA.lean LegendreA
compile HenselA.lean HenselA
compile Completion.lean Completion
compile PrimePowers.lean PrimePowers
compile Final.lean Final
echo "BUILD OK"
