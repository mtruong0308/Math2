import Mathlib
import weil_explicit_formula
import FinalAssembly
import CorrectedReductionMult
import MultForM4

open Real Filter MeasureTheory Complex
open scoped Topology

namespace ZC

/-- Multiplicity-weighted zero counting in m4's exact form. -/
theorem multZeroCountingBound_m4 : WeilCritLineRe.MultZeroCountingBound :=
  ZC.multZeroCountingBound_WeilCritLineRe

/-- **Corrected Weil explicit formula (unconditional from the single named analytic input
`ContourShiftMult`)**: the multiplicity-weighted form (3.1) follows from the
multiplicity-corrected contour shift; all other analytic inputs (Mellin–Perron,
multiplicity-weighted ball/strip agreement, real-part critical-line identity, and the
multiplicity-weighted zero counting) are discharged. -/
theorem explicitFormula31Mult_of_contourShiftMult
    (hCS : WeilCritLineRe.ContourShiftMult) :
    WeilCritLineRe.ExplicitFormula31Mult :=
  WeilCritLineRe.explicitFormula31Mult_of_multZeroCounting_contourMult
    ZC.multZeroCountingBound_WeilCritLineRe hCS

/-- Symmetrised multiplicity-weighted form (3.2). -/
theorem explicitFormulaMult_of_contourShiftMult
    (hCS : WeilCritLineRe.ContourShiftMult) :
    WeilCritLineRe.ExplicitFormulaMult :=
  WeilCritLineRe.explicitFormula31Mult_iff.mp (explicitFormula31Mult_of_contourShiftMult hCS)

/-- **Literal Weil explicit formula (3.1)** from simplicity of all nontrivial zeros and the
multiplicity-corrected contour shift. -/
theorem explicitFormula31_of_contourShiftMult_simple
    (hS : WeilCritLineRe.SimpleNontrivialZeros)
    (hCS : WeilCritLineRe.ContourShiftMult) :
    WeilEF.ExplicitFormula31 :=
  WeilCritLineRe.explicitFormula31_of_zeroCounting_contourMult_simple
    ZC.zeroCountingBound hS hCS

/-- Literal form (3.2). -/
theorem explicitFormula_of_contourShiftMult_simple
    (hS : WeilCritLineRe.SimpleNontrivialZeros)
    (hCS : WeilCritLineRe.ContourShiftMult) :
    WeilEF.ExplicitFormula :=
  WeilEF.explicitFormula31_iff.mp (explicitFormula31_of_contourShiftMult_simple hS hCS)

end ZC
