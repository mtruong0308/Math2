#!/bin/bash
set -e
export LEAN_PATH="$PWD:$LEAN_PATH"
order="WeilEFBase Contour GaussDigammaProof WeilZeroConv ZeroCounting BallStripAgreement MellinPerron MultBasic BallStripMult CritLineRe CritLineDefectA CritLineDefect CorrectedReduction Combined MultOneSub CorrectedReductionMult ZeroStructure XiBasic GrowthTest TopInt LambdaBound XiGrowth TargetA TargetAMultiplicity ZeroSumConvergence FinalAssembly Xi Summability Equivalence FourierDecay HorizontalEdge AutomaticLimit ZeroSumSeries Axioms"
for f in $order; do
  echo "=== $f"
  /usr/bin/time -f "%e s" lean -o "$f.olean" "$f.lean" 2>&1 | tail -5
done
echo ALLDONE
