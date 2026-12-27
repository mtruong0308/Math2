import TargetA
import CorrectedReductionMult
import BallStripMult

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilCritLineRe

open WeilEF WeilContour

/-- **Target A, unconditional**: the Riemann–von Mangoldt upper bound
`N(T) = O(T log T)` for the nontrivial zeros of `ζ`. -/
theorem zeroCountingBound_unconditional : WeilZeroConv.ZeroCountingBound :=
  TargetA.zeroCountingBound

/-- Unconditional convergence of the truncated zero sums (Weil convergence hypothesis). -/
theorem weilConvergence_unconditional : WeilEF.WeilConvergence :=
  TargetA.weilConvergence

/-- Unconditional ball/strip agreement of the zero sum. -/
theorem ballStripAgreement_unconditional : WeilContour.BallStripAgreement :=
  WeilBallStrip.ballStripAgreement_of_zeroCounting TargetA.zeroCountingBound

/-- **Target B reduced to the corrected contour shift**: `ContourShiftReal` implies
Weil's explicit formula (3.1). -/
theorem explicitFormula31_of_contourReal (hCS : ContourShiftReal) :
    WeilEF.ExplicitFormula31 :=
  explicitFormula31_of_zeroCounting_contourReal TargetA.zeroCountingBound hCS

/-- Same in the `ExplicitFormula` normal form. -/
theorem explicitFormula_of_contourReal (hCS : ContourShiftReal) :
    WeilEF.ExplicitFormula :=
  explicitFormula31_iff.mp (explicitFormula31_of_contourReal hCS)

/-- **Target B from the multiplicity-corrected contour shift and simplicity of zeros**:
all analytic inputs (`ZeroCountingBound`, `MellinPerron`, `BallStripAgreement`) are
discharged unconditionally. -/
theorem explicitFormula31_of_contourMult_simple
    (hS : SimpleNontrivialZeros) (hCM : ContourShiftMult) :
    WeilEF.ExplicitFormula31 :=
  explicitFormula31_of_zeroCounting_contourMult_simple TargetA.zeroCountingBound hS hCM

/-- Same in the `ExplicitFormula` normal form. -/
theorem explicitFormula_of_contourMult_simple
    (hS : SimpleNontrivialZeros) (hCM : ContourShiftMult) :
    WeilEF.ExplicitFormula :=
  explicitFormula31_iff.mp (explicitFormula31_of_contourMult_simple hS hCM)

/-- Multiplicity-corrected explicit formula from the multiplicity-corrected contour shift
under simplicity of zeros. -/
theorem explicitFormula31Mult_of_contourMult_simple
    (hS : SimpleNontrivialZeros) (hCM : ContourShiftMult) :
    ExplicitFormula31Mult :=
  explicitFormula31Mult_of_zeroCounting_contourMult_simple TargetA.zeroCountingBound hS hCM

/-- Same in the symmetrised (3.2) form. -/
theorem explicitFormulaMult_of_contourMult_simple
    (hS : SimpleNontrivialZeros) (hCM : ContourShiftMult) :
    ExplicitFormulaMult :=
  explicitFormula31Mult_iff.mp (explicitFormula31Mult_of_contourMult_simple hS hCM)


/-- Multiplicity-corrected explicit formula from the multiplicity-corrected contour shift
under a uniform bound on zero multiplicities (alternative to simplicity). -/
theorem explicitFormula31Mult_of_contourMult_of_boundedMult
    (hBM : BoundedZeroMultiplicity) (hCM : ContourShiftMult) :
    ExplicitFormula31Mult :=
  explicitFormula31Mult_of_multZeroCounting_contourMult
    (multZeroCountingBound_of_zeroCounting_of_boundedMult TargetA.zeroCountingBound hBM) hCM

/-- Same in the symmetrised (3.2) form. -/
theorem explicitFormulaMult_of_contourMult_of_boundedMult
    (hBM : BoundedZeroMultiplicity) (hCM : ContourShiftMult) :
    ExplicitFormulaMult :=
  explicitFormula31Mult_iff.mp
    (explicitFormula31Mult_of_contourMult_of_boundedMult hBM hCM)

end WeilCritLineRe
