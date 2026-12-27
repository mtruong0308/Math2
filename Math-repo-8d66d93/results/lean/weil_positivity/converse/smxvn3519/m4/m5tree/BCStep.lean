import Mathlib
import WeilEFBase
import ZetaBehav

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace GoodHeight

set_option maxHeartbeats 800000

/-- On a ball avoiding `1` where `ζ` is zero-free, `ζ` has a holomorphic logarithm `L`
with `exp (L z) = ζ z` and `L' = ζ'/ζ`. -/
lemma exists_local_log {z0 : ℂ} {R : ℝ} (hR : 0 < R)
    (hno1 : ∀ z ∈ Metric.ball z0 R, z ≠ 1)
    (hζne : ∀ z ∈ Metric.ball z0 R, riemannZeta z ≠ 0) :
    ∃ L : ℂ → ℂ,
      (∀ z ∈ Metric.ball z0 R, HasDerivAt L (logDeriv riemannZeta z) z) ∧
      (∀ z ∈ Metric.ball z0 R, Complex.exp (L z) = riemannZeta z) ∧
      (∀ z ∈ Metric.ball z0 R, (L z).re = Real.log ‖riemannZeta z‖) := by
  have hζdiff : ∀ z ∈ Metric.ball z0 R, DifferentiableAt ℂ riemannZeta z :=
    fun z hz => differentiableAt_riemannZeta (hno1 z hz)
  have hlogdiff : ∀ z ∈ Metric.ball z0 R, DifferentiableAt ℂ (logDeriv riemannZeta) z := by
    intro z hz
    have ha : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z (hno1 z hz)
    have hda : DifferentiableAt ℂ (deriv riemannZeta) z := ha.deriv.differentiableAt
    have h := hda.div (hζdiff z hz) (hζne z hz)
    unfold logDeriv
    exact h
  have hlogOn : DifferentiableOn ℂ (logDeriv riemannZeta) (Metric.ball z0 R) :=
    fun z hz => (hlogdiff z hz).differentiableWithinAt
  obtain ⟨P, hP⟩ := DifferentiableOn.isExactOn_ball hlogOn
  let H : ℂ → ℂ := fun z => riemannZeta z * Complex.exp (-P z)
  have hHderiv : ∀ z ∈ Metric.ball z0 R, deriv H z = 0 := by
    intro z hz
    have hζd : HasDerivAt riemannZeta (deriv riemannZeta z) z :=
      (differentiableAt_riemannZeta (hno1 z hz)).hasDerivAt
    have hPd : HasDerivAt P (logDeriv riemannZeta z) z := hP z hz
    have hexp : HasDerivAt (fun w => Complex.exp (-P w))
        (Complex.exp (-P z) * (-(logDeriv riemannZeta z))) z := by
      simpa using (hPd.neg).cexp
    have hHd : HasDerivAt H
        (deriv riemannZeta z * Complex.exp (-P z) +
          riemannZeta z * (Complex.exp (-P z) * (-(logDeriv riemannZeta z)))) z :=
      hζd.mul hexp
    have hzero : deriv riemannZeta z * Complex.exp (-P z) +
          riemannZeta z * (Complex.exp (-P z) * (-(logDeriv riemannZeta z))) = 0 := by
      simp only [logDeriv_apply]
      field_simp [hζne z hz]
      ring
    rw [hHd.deriv, hzero]
  have hHdiff : DifferentiableOn ℂ H (Metric.ball z0 R) := by
    intro z hz
    have hζd : DifferentiableAt ℂ riemannZeta z := differentiableAt_riemannZeta (hno1 z hz)
    have hPd : DifferentiableAt ℂ P z := (hP z hz).differentiableAt
    exact (hζd.mul hPd.neg.cexp).differentiableWithinAt
  have hHz0 : z0 ∈ Metric.ball z0 R := Metric.mem_ball_self hR
  have hHconst : ∀ z ∈ Metric.ball z0 R, H z = H z0 := by
    intro z hz
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball z0 R).isPreconnected hHdiff (fun w hw => hHderiv w hw) hz hHz0
  let L : ℂ → ℂ := fun z => P z - P z0 + Complex.log (riemannZeta z0)
  have hLderiv : ∀ z ∈ Metric.ball z0 R, HasDerivAt L (logDeriv riemannZeta z) z := by
    intro z hz
    have h1 : HasDerivAt (fun w => P w - P z0 + Complex.log (riemannZeta z0))
        (logDeriv riemannZeta z) z := by
      simpa using ((hP z hz).sub_const (P z0)).add_const (Complex.log (riemannZeta z0))
    exact h1
  have hLexp : ∀ z ∈ Metric.ball z0 R, Complex.exp (L z) = riemannZeta z := by
    intro z hz
    have hc := hHconst z hz
    simp only [H] at hc
    have hz0ne : riemannZeta z0 ≠ 0 := hζne z0 hHz0
    have hratio : Complex.exp (L z) =
        riemannZeta z0 * Complex.exp (-P z0) * Complex.exp (P z) := by
      have harg : L z = P z + (Complex.log (riemannZeta z0) + -P z0) := by
        simp only [L]; ring
      rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_log hz0ne]
      ring
    rw [hratio]
    have h1 : riemannZeta z0 * Complex.exp (-P z0) = riemannZeta z * Complex.exp (-P z) :=
      hc.symm
    rw [h1, mul_assoc, ← Complex.exp_add]
    have hsum : -P z + P z = 0 := by ring
    rw [hsum, Complex.exp_zero, mul_one]
  have hLre : ∀ z ∈ Metric.ball z0 R, (L z).re = Real.log ‖riemannZeta z‖ := by
    intro z hz
    have h := congrArg norm (hLexp z hz)
    rw [Complex.norm_exp] at h
    have h' : Real.exp (L z).re = ‖riemannZeta z‖ := h
    rw [← h', Real.log_exp]
  exact ⟨L, hLderiv, hLexp, hLre⟩

/-- One Borel–Carathéodory propagation step on a zero-free ball of radius `R`. -/
lemma bc_step {z0 : ℂ} {R M N : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hno1 : ∀ z ∈ Metric.ball z0 R, z ≠ 1)
    (hζne : ∀ z ∈ Metric.ball z0 R, riemannZeta z ≠ 0)
    (hupper : ∀ z ∈ Metric.ball z0 R, ‖riemannZeta z‖ ≤ Real.exp M)
    (hlower : Real.exp (-N) ≤ ‖riemannZeta z0‖) :
    (∀ z ∈ Metric.closedBall z0 (R / 2),
        Real.exp (-(3 * N + 2 * M + 2)) ≤ ‖riemannZeta z‖) ∧
      ‖logDeriv riemannZeta z0‖ ≤ 4 * (M + N + 1) / R := by
  obtain ⟨L, hLderiv, hLexp, hLre⟩ := exists_local_log hR hno1 hζne
  have hz0_mem : z0 ∈ Metric.ball z0 R := Metric.mem_ball_self hR
  let g : ℂ → ℂ := fun w => L (z0 + w) - L z0
  have hmem_shift : ∀ w : ℂ, w ∈ Metric.ball 0 R → z0 + w ∈ Metric.ball z0 R := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
    simpa [add_comm, add_sub_cancel_left] using hw
  have hgdiff : DifferentiableOn ℂ g (Metric.ball 0 R) := by
    intro w hw
    have hL : DifferentiableAt ℂ L (z0 + w) := (hLderiv (z0 + w) (hmem_shift w hw)).differentiableAt
    have hcomp : DifferentiableAt ℂ (fun w : ℂ => L (z0 + w)) w :=
      hL.comp w ((hasDerivAt_id w).const_add z0).differentiableAt
    exact (hcomp.sub_const (L z0)).differentiableWithinAt
  have hg0 : g 0 = 0 := by simp [g]
  have hRe_le : ∀ w ∈ Metric.ball 0 R, (g w).re ≤ M + N + 1 := by
    intro w hw
    have hw' := hmem_shift w hw
    have h1 : (g w).re = (L (z0 + w)).re - (L z0).re := by simp [g]
    rw [h1, hLre (z0 + w) hw', hLre z0 hz0_mem]
    have hup : Real.log ‖riemannZeta (z0 + w)‖ ≤ M := by
      rw [Real.log_le_iff_le_exp (norm_pos_iff.mpr (hζne (z0 + w) hw'))]
      exact hupper (z0 + w) hw'
    have hlo : -N ≤ Real.log ‖riemannZeta z0‖ := by
      have hpos : 0 < ‖riemannZeta z0‖ := norm_pos_iff.mpr (hζne z0 hz0_mem)
      rw [Real.le_log_iff_exp_le hpos]
      exact hlower
    linarith
  have hMpos : 0 < M + N + 1 := by positivity
  have hBC : ∀ w ∈ Metric.ball 0 R, ‖g w‖ ≤ 2 * (M + N + 1) * ‖w‖ / (R - ‖w‖) := by
    intro w hw
    exact Complex.borelCaratheodory_zero hMpos hgdiff (fun x hx => hRe_le x hx) hR hw hg0
  constructor
  · intro z hz
    have hdist : ‖z - z0‖ ≤ R / 2 := by
      simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
    have hw_mem : z - z0 ∈ Metric.ball (0:ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hbc := hBC (z - z0) hw_mem
    have hdenpos : 0 < R - ‖z - z0‖ := by linarith
    have hfrac : ‖z - z0‖ / (R - ‖z - z0‖) ≤ 1 := by
      rw [div_le_one hdenpos]; linarith
    have h1 : ‖g (z - z0)‖ ≤ 2 * (M + N + 1) := by
      have hbc' : ‖g (z - z0)‖ ≤ 2 * (M + N + 1) * (‖z - z0‖ / (R - ‖z - z0‖)) := by
        calc ‖g (z - z0)‖ ≤ 2 * (M + N + 1) * ‖z - z0‖ / (R - ‖z - z0‖) := hbc
          _ = 2 * (M + N + 1) * (‖z - z0‖ / (R - ‖z - z0‖)) := by ring
      calc ‖g (z - z0)‖ ≤ 2 * (M + N + 1) * (‖z - z0‖ / (R - ‖z - z0‖)) := hbc'
        _ ≤ 2 * (M + N + 1) * 1 := by
            apply mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = 2 * (M + N + 1) := by ring
    have hz_eq : z0 + (z - z0) = z := by ring
    have hgw : g (z - z0) = L z - L z0 := by simp [g, hz_eq]
    rw [hgw] at h1
    have hzmem : z ∈ Metric.ball z0 R := by
      have hc := Metric.mem_closedBall.mp hz
      rw [dist_eq_norm] at hc
      exact Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith)
    have habs_re : |(L z - L z0).re| ≤ ‖L z - L z0‖ := Complex.abs_re_le_norm _
    have hre_ge : -2 * (M + N + 1) ≤ (L z).re - (L z0).re := by
      rw [← Complex.sub_re]
      have := (abs_le.mp habs_re).1
      linarith
    have hre_le : (L z).re - (L z0).re ≤ 2 * (M + N + 1) := by
      rw [← Complex.sub_re]
      have := (abs_le.mp habs_re).2
      linarith
    have hloglo : -N ≤ (L z0).re := by
      rw [hLre z0 hz0_mem]
      have hpos : 0 < ‖riemannZeta z0‖ := norm_pos_iff.mpr (hζne z0 hz0_mem)
      rw [Real.le_log_iff_exp_le hpos]
      exact hlower
    have hlogz : (L z).re = Real.log ‖riemannZeta z‖ := hLre z hzmem
    have hposz : 0 < ‖riemannZeta z‖ := norm_pos_iff.mpr (hζne z hzmem)
    have hlog_ge : -(3 * N + 2 * M + 2) ≤ Real.log ‖riemannZeta z‖ := by
      linarith [hre_ge, hloglo, hlogz]
    rw [← Real.exp_log hposz]
    apply Real.exp_le_exp.mpr
    linarith
  · -- derivative bound at the centre
    have hsphere : ∀ w ∈ Metric.sphere (0:ℂ) (R / 2), ‖g w‖ ≤ 2 * (M + N + 1) := by
      intro w hw
      have hnormw : ‖w‖ = R / 2 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hw
      have hwball : w ∈ Metric.ball (0:ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith
      have hbc := hBC w hwball
      have hcalc : 2 * (M + N + 1) * ‖w‖ / (R - ‖w‖) = 2 * (M + N + 1) := by
        rw [hnormw]
        field_simp [ne_of_gt hR]
        ring
      linarith [hbc, hcalc.le, hcalc.ge]
    have hdiffclosed : DiffContOnCl ℂ g (Metric.ball 0 (R / 2)) :=
      DifferentiableOn.diffContOnCl_ball (U := Metric.ball (0:ℂ) R) (c := 0) (R := R / 2)
        (hgdiff.mono (Metric.ball_subset_ball (by linarith)))
        (Metric.closedBall_subset_ball (by linarith))
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by positivity : (0:ℝ) < R / 2) hdiffclosed hsphere
    have hgderiv : deriv g 0 = logDeriv riemannZeta z0 := by
      have hcomp : HasDerivAt (fun w : ℂ => L (z0 + w)) (logDeriv riemannZeta z0) 0 := by
        have h' : HasDerivAt L (logDeriv riemannZeta z0) (z0 + 0) := by simpa using hLderiv z0 hz0_mem
        simpa using h'.comp_const_add z0 0
      have h := hcomp.sub_const (L z0)
      simpa [g] using h.deriv
    rw [hgderiv] at hcauchy
    have hval : 2 * (M + N + 1) / (R / 2) = 4 * (M + N + 1) / R := by
      field_simp [ne_of_gt hR]
      ring
    linarith [hcauchy, hval.le, hval.ge]

end GoodHeight
