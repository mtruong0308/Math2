#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:$LEAN_PATH"
for f in WeilEFBase Contour GaussDigammaProof WeilZeroConv ZeroCounting BallStripAgreement \
         MellinPerron MultBasic MultOneSub BallStripMult CritLineRe CorrectedReduction \
         CritLineAux CritLineFix CorrectedReductionMult ZeroStructure XiBasic GrowthTest \
         TopInt LambdaBound XiGrowth TargetA TargetAMultiplicity FinalAssembly \
         PVBridge LiteralBridge RealPartReduction RectResidue ZetaLocal ContourShiftRect \
         HeightReduction CondAux CondBoundary CondAssembly AuxLemmas BoundarySetup \
         BoundaryLimit BoundaryMain BoundaryFinal BoundaryFromM8 Main; do
  echo "== $f"
  lean -o "$f.olean" "$f.lean"
done
lean Axioms.lean > Axioms.txt
echo "OK"
