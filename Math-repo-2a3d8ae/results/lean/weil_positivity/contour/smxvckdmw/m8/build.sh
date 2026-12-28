#!/bin/bash
set -e
export LEAN_PATH="$PWD:$LEAN_PATH"
FILES="WeilEFBase Contour GaussDigammaProof WeilZeroConv ZeroCounting BallStripAgreement MellinPerron MultBasic BallStripMult CritLineRe CorrectedReduction CritLineDefectA CritLineDefect Combined ZeroStructure XiBasic GrowthTest TopInt LambdaBound XiGrowth TargetA TargetAMultiplicity FinalAssembly MultOneSub CorrectedReductionMult Xi Summability Equivalence FourierDecay HorizontalEdge ZeroSumConvergence AutomaticLimit ZeroSumSeries VerticalLine RectResidue ZetaLocal Exp RectShift AuxLemmas BoundarySetup BoundaryLimit BoundaryMain BoundaryFinal MainTheorem Assembly Final HeightReduction ZSBasic ZSBound ZSTsum ZSTsumBound ZeroSumMain"
for f in $FILES; do
  if [ -f "$f.olean" ] && [ "$f.olean" -nt "$f.lean" ]; then echo "skip $f"; continue; fi
  echo "== $f"
  lean -o "$f.olean" "$f.lean" > ".build_$f.log" 2>&1 || { echo "FAILED $f"; tail -30 ".build_$f.log"; exit 1; }
done
lean Axioms.lean > Axioms.out 2>&1
echo "BUILD OK"
