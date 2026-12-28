#!/usr/bin/env bash
# Full rebuild of this directory from the copied repo sources.
# Usage: ./build.sh      (takes a few minutes; needs LEAN_PATH with prebuilt Mathlib)
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:$LEAN_PATH"
for f in WeilEFBase Contour GaussDigammaProof WeilZeroConv ZeroCounting BallStripAgreement \
         MellinPerron MultBasic MultOneSub BallStripMult CritLineRe CorrectedReduction \
         CritLineAux CritLineFix CorrectedReductionMult ZeroStructure XiBasic GrowthTest \
         TopInt LambdaBound XiGrowth TargetA TargetAMultiplicity FinalAssembly PVBridge \
         LiteralBridge RealPartReduction RectResidue ZetaLocal ContourShiftRect \
         HeightReduction CondAux CondBoundary CondAssembly AuxLemmas BoundarySetup \
         BoundaryLimit BoundaryMain BoundaryFinal BoundaryFromM8 FourierDecay HorizontalEdge \
         NoGo NoHSignature GoodHeightReduction Sharpness Main TitchmarshBridge; do
  if [ ! -f "$f.olean" ] || [ "$f.lean" -nt "$f.olean" ]; then
    echo "== $f $(date +%T)"
    lean -o "$f.olean" "$f.lean"
  fi
done
echo "== Axioms $(date +%T)"
lean Axioms.lean
echo "BUILD OK $(date +%T)"
