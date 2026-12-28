#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:$LEAN_PATH"
FILES="WeilEFBase Contour GaussDigammaProof WeilZeroConv ZeroCounting BallStripAgreement MellinPerron MultBasic MultOneSub BallStripMult CritLineRe CorrectedReduction CritLineAux CritLineFix CorrectedReductionMult ZeroStructure XiBasic GrowthTest TopInt LambdaBound XiGrowth TargetA TargetAMultiplicity FinalAssembly PVBridge LiteralBridge RealPartReduction RectResidue ZetaLocal ContourShiftRect HeightReduction CondAux CondBoundary CondAssembly AuxLemmas BoundarySetup BoundaryLimit BoundaryMain BoundaryFinal BoundaryFromM8 Main VerticalLine FourierDecay DigammaBound Reflection MainResults Edges"
for f in $FILES; do
  echo "== $f"
  lean -o "$f.olean" "$f.lean" > ".build_$f.log" 2>&1 || { echo "FAILED $f"; tail -40 ".build_$f.log"; exit 1; }
done
lean Axioms.lean > Axioms.out 2>&1
echo "BUILD OK"
