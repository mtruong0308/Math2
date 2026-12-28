/-
  Audit of the literal targets `WeilZeroConv.ZeroCountingBound` and
  `WeilEF.ExplicitFormula31` (swarm smxv8777k, member m3, direction d8).

  Main results (all unconditional, no sorry, no new axioms):

  * `WeilAudit.exists_Phi_ne_zero_critical_line` : at every critical-line point
    `1/2 + i t0` there is an even real test function `g` with `Φ_g(1/2 + i t0) ≠ 0`.
  * `WeilAudit.critLineIntegrable_imp_no_critical_zero` :
    `WeilContour.CritLineIntegrable → ∀ t, ζ(1/2 + i t) ≠ 0`.
    Hence `WeilContour.CritLineIntegrable` is not a soft growth assumption: it forces
    nonvanishing of `ζ` on the critical line (a false statement by Hardy's theorem).
  * `WeilAudit.critLinePartial_eq_zero_of_critical_zero` : at a critical-line zero
    with `Φ_g ≠ 0`, the truncated integral `critLinePartial g T` is the junk value `0`
    for every `T > |t0|`.
  * `WeilAudit.explicitFormula31_of_simple_of_mult` :
    `ExplicitFormula31Mult → (∀ ρ, NontrivialZero ρ → zetaZeroMult ρ = 1) → ExplicitFormula31`.
  * `WeilAudit.simple_zeros_of_explicitFormula31_of_mult_of_RH` :
    `ExplicitFormula31Mult → ExplicitFormula31 → RiemannHypothesis → ∀ ρ, NontrivialZero ρ → zetaZeroMult ρ = 1`.
    Thus, modulo the (classically true) multiplicity-corrected explicit formula, the
    literal distinct-zero formula together with RH implies that all zeros of `ζ` are
    simple — a famous open problem. In particular the literal `ExplicitFormula31`
    is not unconditionally accessible.
  * `WeilAudit.tendsto_zeroSide31_of_critical_zero_of_hypotheses` :
    `MellinPerron → ContourShiftStrip → BallStripAgreement → ζ(1/2+i t0)=0 →
      Φ_g(1/2+i t0) ≠ 0 → Tendsto (zeroSide31 g) atTop (𝓝 (primeSumGen g))`,
    showing that the literal `ContourShiftStrip` loses the archimedean term at a
    critical-line zero.
-/
import Audit1_TestFunction
import Audit2_CritLine
import Audit3_Multiplicity
import Audit4_Simplicity
import Audit5_ContourDefect
import MultZeroCounting
