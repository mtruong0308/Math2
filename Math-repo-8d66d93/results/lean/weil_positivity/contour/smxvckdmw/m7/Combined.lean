import XiFinalAssembly
import GoodHeight

open Real Filter MeasureTheory Complex Metric
open scoped Topology

open Classical

namespace WeilXiBound

/-! ## Conditional explicit formula theorems -/

/-- **Conditional contour shift**: the two analytic inputs imply the multiplicity-corrected
contour shift `WeilCritLineRe.ContourShiftMult`. -/
theorem contourShiftMult_of_analytic_inputs
    (h1 : XiLogNormLowerBound) (h2 : DigammaGrowthBound) :
    WeilCritLineRe.ContourShiftMult :=
  WeilCritLineRe.contourShiftMult_of_goodHeightGrowthBound (goodHeightGrowthBound_of h1 h2)

/-- The multiplicity-weighted explicit formula from the two analytic inputs. -/
theorem explicitFormula31Mult_of_analytic_inputs
    (h1 : XiLogNormLowerBound) (h2 : DigammaGrowthBound) :
    WeilCritLineRe.ExplicitFormula31Mult :=
  WeilCritLineRe.explicitFormula31Mult_of_goodHeightGrowthBound (goodHeightGrowthBound_of h1 h2)

/-- The literal contour shift from the two analytic inputs and simplicity of zeros. -/
theorem contourShiftReal_of_analytic_inputs_simple
    (h1 : XiLogNormLowerBound) (h2 : DigammaGrowthBound)
    (hS : WeilCritLineRe.SimpleNontrivialZeros) :
    WeilCritLineRe.ContourShiftReal :=
  WeilCritLineRe.contourShiftReal_of_goodHeightGrowthBound_and_simple
    (goodHeightGrowthBound_of h1 h2) hS

/-- Weil's explicit formula (3.1) from the two analytic inputs and simplicity of zeros. -/
theorem explicitFormula31_of_analytic_inputs_simple
    (h1 : XiLogNormLowerBound) (h2 : DigammaGrowthBound)
    (hS : WeilCritLineRe.SimpleNontrivialZeros) :
    WeilEF.ExplicitFormula31 :=
  WeilCritLineRe.explicitFormula31_of_goodHeightGrowthBound_simple
    (goodHeightGrowthBound_of h1 h2) hS

end WeilXiBound

#print axioms WeilXiBound.contourShiftMult_of_analytic_inputs
#print axioms WeilXiBound.explicitFormula31Mult_of_analytic_inputs
#print axioms WeilXiBound.explicitFormula31_of_analytic_inputs_simple
