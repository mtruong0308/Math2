import GoodHeightReduction
import CorrectedReductionMult

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace GoodHeightReduction

open WeilEF WeilCritLineRe WeilContour

/-- The multiplicity-corrected explicit formula from the good-height bound alone. -/
theorem explicitFormula31Mult_of_goodHeightBound (hG : GoodHeightBound) :
    WeilCritLineRe.ExplicitFormula31Mult :=
  WeilCritLineRe.explicitFormula31Mult_of_multZeroCounting_contourMult
    WeilCritLineRe.multZeroCountingBound_unconditional
    (contourShiftMult_of_goodHeightBound hG)

/-- The explicit formula (distinct zeros) from the good-height bound and simplicity. -/
theorem explicitFormula31_of_goodHeightBound_simple (hG : GoodHeightBound)
    (hS : WeilCritLineRe.SimpleNontrivialZeros) : WeilEF.ExplicitFormula31 :=
  WeilCritLineRe.explicitFormula31_of_zeroCounting_contourMult_simple
    WeilCritLineRe.zeroCountingBound_unconditional hS
    (contourShiftMult_of_goodHeightBound hG)

/-- The multiplicity-corrected explicit formula from the good-height lower bound. -/
theorem explicitFormula31Mult_of_goodHeightLowerBound (hL : GoodHeightLowerBound) :
    WeilCritLineRe.ExplicitFormula31Mult :=
  explicitFormula31Mult_of_goodHeightBound (goodHeightBound_of_lowerBound hL)

/-- The explicit formula (distinct zeros) from the good-height lower bound and simplicity. -/
theorem explicitFormula31_of_goodHeightLowerBound_simple (hL : GoodHeightLowerBound)
    (hS : WeilCritLineRe.SimpleNontrivialZeros) : WeilEF.ExplicitFormula31 :=
  explicitFormula31_of_goodHeightBound_simple (goodHeightBound_of_lowerBound hL) hS

end GoodHeightReduction
