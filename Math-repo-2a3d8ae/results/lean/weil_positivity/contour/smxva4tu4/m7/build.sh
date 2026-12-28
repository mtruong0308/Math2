#!/bin/bash
set -e
export LEAN_PATH="$PWD:$LEAN_PATH"
for f in WeilEFBase WeilZeroConv ZeroCounting ZeroStructure XiBasic GrowthTest TopInt LambdaBound XiGrowth TargetA TargetAMultiplicity GaussDigammaProof Contour CritLineRe MultBasic MellinPerron BallStripAgreement BallStripMult CorrectedReduction FinalAssembly MultOneSub Xi Summability; do
  echo "=== building $f"
  lean -o "$f.olean" "$f.lean"
done
echo ALLDONE
