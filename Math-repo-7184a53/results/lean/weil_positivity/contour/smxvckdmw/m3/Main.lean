import NoGo
import GoodHeightReduction
import Sharpness

/-!
# Assembly: the minimal analytic hypothesis and its consequences

`WeilSharp.GoodHeightGrowthBound` and `WeilCritLineRe.GoodHeightGrowthBound` are the
same statement (the two `GoodHeight` predicates are definitionally equal).  This file
records the equivalences and the final conditional theorems in one place.
-/

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilSharp

open WeilEF WeilContour WeilCritLineRe

/-- The two presentations of the good-height growth bound are equivalent. -/
theorem goodHeightGrowthBound_iff :
    WeilSharp.GoodHeightGrowthBound ↔ WeilCritLineRe.GoodHeightGrowthBound := by
  unfold WeilSharp.GoodHeightGrowthBound WeilCritLineRe.GoodHeightGrowthBound
  unfold WeilSharp.GoodHeight WeilCritLineRe.GoodHeight
  exact Iff.rfl

/-- **The minimal-hypothesis theorem**: the good-height polynomial growth bound for
`ζ'/ζ` implies the multiplicity-corrected contour shift `ContourShiftMult`. -/
theorem contourShiftMult_of_goodHeight (hG : WeilSharp.GoodHeightGrowthBound) :
    WeilCritLineRe.ContourShiftMult :=
  WeilCritLineRe.contourShiftMult_of_goodHeightGrowthBound
    (goodHeightGrowthBound_iff.mp hG)

/-- The multiplicity-weighted explicit formula from the good-height bound. -/
theorem explicitFormula31Mult_of_goodHeight (hG : WeilSharp.GoodHeightGrowthBound) :
    WeilCritLineRe.ExplicitFormula31Mult :=
  WeilCritLineRe.explicitFormula31Mult_of_goodHeightGrowthBound
    (goodHeightGrowthBound_iff.mp hG)

/-- The distinct-zero contour shift from the good-height bound and simplicity of the
nontrivial zeros. -/
theorem contourShiftReal_of_goodHeight_and_simple (hG : WeilSharp.GoodHeightGrowthBound)
    (hS : WeilCritLineRe.SimpleNontrivialZeros) : WeilCritLineRe.ContourShiftReal :=
  WeilCritLineRe.contourShiftReal_of_goodHeightGrowthBound_and_simple
    (goodHeightGrowthBound_iff.mp hG) hS

/-- Weil's explicit formula (3.1) from the good-height bound and simplicity of the
nontrivial zeros. -/
theorem explicitFormula31_of_goodHeight_and_simple (hG : WeilSharp.GoodHeightGrowthBound)
    (hS : WeilCritLineRe.SimpleNontrivialZeros) : WeilEF.ExplicitFormula31 :=
  WeilCritLineRe.explicitFormula31_of_goodHeightGrowthBound_simple
    (goodHeightGrowthBound_iff.mp hG) hS

end WeilSharp
