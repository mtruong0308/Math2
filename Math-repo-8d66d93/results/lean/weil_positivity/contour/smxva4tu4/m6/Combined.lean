import MellinPerron
import BallStripAgreement

/-!
# Combining the unconditional Mellin–Perron identity with the remaining reductions

`WeilMP.mellinPerron` (proved unconditionally in `MellinPerron.lean`) discharges the
`MellinPerron` hypothesis of `WeilContour.explicitFormula31_of_hypotheses`.
Combining it with `WeilBallStrip.ballStripAgreement_of_zeroCounting` reduces Weil's
explicit formula (3.1)/(3.2) to the three remaining named hypotheses
`ZeroCountingBound`, `ContourShiftStrip`, `CritLineIntegrable`.
-/

open WeilEF WeilContour

namespace WeilMP

theorem explicitFormula31_of_zeroCounting_contour_crit
    (hN : WeilZeroConv.ZeroCountingBound)
    (hCS : WeilContour.ContourShiftStrip)
    (hCI : WeilContour.CritLineIntegrable) :
    WeilEF.ExplicitFormula31 :=
  WeilContour.explicitFormula31_of_hypotheses
    WeilMP.mellinPerron hCS
    (WeilBallStrip.ballStripAgreement_of_zeroCounting hN) hCI

theorem explicitFormula_of_zeroCounting_contour_crit
    (hN : WeilZeroConv.ZeroCountingBound)
    (hCS : WeilContour.ContourShiftStrip)
    (hCI : WeilContour.CritLineIntegrable) :
    WeilEF.ExplicitFormula :=
  WeilEF.explicitFormula31_iff.mp
    (explicitFormula31_of_zeroCounting_contour_crit hN hCS hCI)

#print axioms WeilMP.explicitFormula31_of_zeroCounting_contour_crit
#print axioms WeilMP.explicitFormula_of_zeroCounting_contour_crit

end WeilMP
