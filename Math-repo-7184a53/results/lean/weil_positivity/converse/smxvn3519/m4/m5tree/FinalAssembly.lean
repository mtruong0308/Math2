import TargetA
import TargetAMultiplicity
import CorrectedReduction
import BallStripMult

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilCritLineRe

open WeilEF WeilContour

/-- **Target A, unconditional**: the Riemann–von Mangoldt upper bound `N(T) = O(T log T)`
for the nontrivial zeros of `ζ`. -/
theorem zeroCountingBound_unconditional : WeilZeroConv.ZeroCountingBound :=
  TargetA.zeroCountingBound

/-- Unconditional convergence of the truncated zero sums. -/
theorem weilConvergence_unconditional : WeilEF.WeilConvergence :=
  TargetA.weilConvergence

/-- Unconditional ball/strip agreement of the zero sum. -/
theorem ballStripAgreement_unconditional : WeilContour.BallStripAgreement :=
  WeilBallStrip.ballStripAgreement_of_zeroCounting TargetA.zeroCountingBound

/-- Multiplicity-weighted zero-counting bound, unconditional. -/
theorem multZeroCountingBound_unconditional : MultZeroCountingBound := by
  obtain ⟨C, hC, h⟩ := TargetA.exists_multiplicity_zeroCountingBound
  refine ⟨C, hC, fun T hT => ?_⟩
  have h' := h T hT
  simpa only [Nat.cast_sum] using h'

/-- Multiplicity-weighted ball/strip agreement, unconditional. -/
theorem ballStripAgreementMult_unconditional : BallStripAgreementMult :=
  ballStripAgreementMult_of_multZeroCounting multZeroCountingBound_unconditional

/-- **The explicit formula (3.1) from the corrected contour shift**: `ZeroCountingBound`
and `MellinPerron` are discharged. -/
theorem explicitFormula31_of_contourReal (hCS : ContourShiftReal) :
    WeilEF.ExplicitFormula31 :=
  explicitFormula31_of_zeroCounting_contourReal TargetA.zeroCountingBound hCS

/-- Same in the `ExplicitFormula` normal form. -/
theorem explicitFormula_of_contourReal (hCS : ContourShiftReal) :
    WeilEF.ExplicitFormula :=
  explicitFormula31_iff.mp (explicitFormula31_of_contourReal hCS)

/-- **The explicit formula from the multiplicity-corrected contour shift and simplicity
of the zeros.** -/
theorem explicitFormula31_of_contourMult_simple
    (hS : SimpleNontrivialZeros) (hCM : ContourShiftMult) :
    WeilEF.ExplicitFormula31 :=
  explicitFormula31_of_zeroCounting_contourMult_simple TargetA.zeroCountingBound hS hCM

/-- Same in the `ExplicitFormula` normal form. -/
theorem explicitFormula_of_contourMult_simple
    (hS : SimpleNontrivialZeros) (hCM : ContourShiftMult) :
    WeilEF.ExplicitFormula :=
  explicitFormula31_iff.mp (explicitFormula31_of_contourMult_simple hS hCM)

end WeilCritLineRe
