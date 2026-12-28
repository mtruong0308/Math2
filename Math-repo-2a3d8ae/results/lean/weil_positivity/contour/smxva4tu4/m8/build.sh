#!/bin/bash
set -e
export LEAN_PATH="$PWD:$LEAN_PATH"
FILES="WeilEFBase Contour GaussDigammaProof WeilZeroConv ZeroCounting CritLineRe MultBasic BallStripAgreement MellinPerron CorrectedReduction MultOneSub RectResidue ZetaLocal Exp ZeroStructure XiBasic GrowthTest TopInt LambdaBound XiGrowth TargetA TargetAMultiplicity BallStripMult CorrectedReductionMult RectShift AuxLemmas BoundarySetup BoundaryLimit BoundaryMain BoundaryFinal MainTheorem Assembly Final"
for f in $FILES; do
  echo "== $f"
  lean -o "$f.olean" "$f.lean" > ".build_$f.log" 2>&1 || { echo "FAILED $f"; tail -30 ".build_$f.log"; exit 1; }
done
lean Axioms.lean > Axioms.out 2>&1
echo "BUILD OK"
