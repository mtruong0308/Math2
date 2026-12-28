#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:$LEAN_PATH"
FILES="WeilEFBase Contour GaussDigammaProof WeilZeroConv ZeroCounting BallStripAgreement \
MellinPerron MultBasic MultOneSub BallStripMult CritLineRe CorrectedReduction \
CritLineAux CritLineFix CorrectedReductionMult ZeroStructure XiBasic GrowthTest \
TopInt LambdaBound XiGrowth TargetA TargetAMultiplicity FinalAssembly \
PVBridge LiteralBridge RealPartReduction RectResidue ZetaLocal ContourShiftRect \
HeightReduction CondAux CondBoundary CondAssembly AuxLemmas BoundarySetup \
BoundaryLimit BoundaryMain BoundaryFinal BoundaryFromM8 Main"
for f in $FILES; do
  if [ -f "$f.olean" ] && [ "$f.olean" -nt "$f.lean" ]; then continue; fi
  echo "== $f"
  start=$SECONDS
  lean -o "$f.olean" "$f.lean"
  echo "   ($((SECONDS-start))s)"
done
echo "BUILD OK"
