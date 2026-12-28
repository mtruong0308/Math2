import Mathlib
import weil_explicit_formula
import ZeroCounting
import Growth
import ZeroCountingProof
import MultZeroCounting
import Contour
import BallStripAgreement

open Real Filter MeasureTheory Complex
open scoped Topology

namespace ZC

/-- **Target A, unconditional**: the Riemann–von Mangoldt upper bound
`N(T) = O(T log T)` for the nontrivial zeros of `ζ` in the ball `|ρ| ≤ T`. -/
theorem zeroCountingBound_literal : WeilZeroConv.ZeroCountingBound := ZC.zeroCountingBound

/-- Multiplicity-weighted zero-counting bound (sum of vanishing orders). -/
theorem multZeroCountingBound_literal : ZC.MultZeroCountingBound := ZC.multZeroCountingBound

/-- `WeilConvergence` follows unconditionally from `ZeroCountingBound`. -/
theorem weilConvergence_unconditional : WeilEF.WeilConvergence :=
  WeilZeroConv.weilConvergence_of_zeroCounting ZC.zeroCountingBound

/-- The ball/strip agreement hypothesis of the contour reduction holds unconditionally. -/
theorem ballStripAgreement_unconditional : WeilContour.BallStripAgreement :=
  WeilBallStrip.ballStripAgreement_of_zeroCounting ZC.zeroCountingBound

/-- **Target B reduced to three named propositions**: `MellinPerron`, `ContourShiftStrip`,
and `CritLineIntegrable` imply Weil's explicit formula (3.1) unconditionally (the fourth
hypothesis `BallStripAgreement` is discharged by our zero-counting bound). -/
theorem explicitFormula31_of_hypotheses
    (hMP : WeilContour.MellinPerron)
    (hCS : WeilContour.ContourShiftStrip)
    (hCI : WeilContour.CritLineIntegrable) :
    WeilEF.ExplicitFormula31 :=
  WeilContour.explicitFormula31_of_hypotheses hMP hCS
    (WeilBallStrip.ballStripAgreement_of_zeroCounting ZC.zeroCountingBound) hCI

/-- The same in the `ExplicitFormula` normal form (3.1) ↔ (3.2). -/
theorem explicitFormula_of_hypotheses
    (hMP : WeilContour.MellinPerron)
    (hCS : WeilContour.ContourShiftStrip)
    (hCI : WeilContour.CritLineIntegrable) :
    WeilEF.ExplicitFormula :=
  WeilEF.explicitFormula31_iff.mp (explicitFormula31_of_hypotheses hMP hCS hCI)

end ZC
