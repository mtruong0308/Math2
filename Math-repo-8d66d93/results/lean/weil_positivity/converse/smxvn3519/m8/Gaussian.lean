import Isolation

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators ContDiff

open Classical

namespace WeilIsolation

/-- The complex Gaussian whose bilateral Laplace transform is `exp((w - w₀)² / ε²)`. -/
noncomputable def gaussC (ε : ℝ) (w₀ : ℂ) : ℝ → ℂ :=
  fun u : ℝ =>
    (((π : ℂ) / (((ε : ℂ) ^ 2) / 4)) ^ (1 / 2 : ℂ))⁻¹ *
      Complex.exp (-(((ε : ℂ) ^ 2) / 4) * (u : ℂ) ^ 2 - w₀ * (u : ℂ))

lemma gaussC_const_ne_zero {ε : ℝ} (hε : 0 < ε) :
    (((π : ℂ) / (((ε : ℂ) ^ 2) / 4)) ^ (1 / 2 : ℂ))⁻¹ ≠ 0 := by
  have hbase : ((π : ℂ) / (((ε : ℂ) ^ 2) / 4)) ≠ 0 := by
    apply div_ne_zero
    · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    · have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
      exact div_ne_zero (pow_ne_zero 2 hεc) (by norm_num)
  have hcp : ((π : ℂ) / (((ε : ℂ) ^ 2) / 4)) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff]
    exact Or.inl hbase
  exact inv_ne_zero hcp

lemma gaussC_integrable {ε : ℝ} (hε : 0 < ε) (w₀ : ℂ) :
    Integrable (gaussC ε w₀) := by
  let a : ℂ := ((ε : ℂ) ^ 2) / 4
  have ha_eq : a = ((ε ^ 2 / 4 : ℝ) : ℂ) := by
    unfold a
    push_cast
    ring
  have ha : 0 < a.re := by
    rw [ha_eq, Complex.ofReal_re]
    have hεsq : 0 < ε ^ 2 := sq_pos_of_ne_zero hε.ne'
    linarith
  have h := integrable_cexp_quadratic (b := a) (c := -w₀) (d := 0) ha
  have hfun : gaussC ε w₀ = fun u : ℝ =>
      (((π : ℂ) / a) ^ (1 / 2 : ℂ))⁻¹ * Complex.exp (-a * (u : ℂ) ^ 2 + (-w₀) * (u : ℂ) + 0) := by
    funext u
    simp only [gaussC]
    congr 1
    dsimp [a]
    ring
  rw [hfun]
  exact h.const_mul _

lemma psi_gaussC {ε : ℝ} (hε : 0 < ε) (w₀ w : ℂ) :
    Psi (gaussC ε w₀) w = Complex.exp ((w - w₀) ^ 2 / (ε : ℂ) ^ 2) := by
  let a : ℂ := ((ε : ℂ) ^ 2) / 4
  have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have ha_eq : a = ((ε ^ 2 / 4 : ℝ) : ℂ) := by
    unfold a
    push_cast
    ring
  have ha_ne : a ≠ 0 := by
    rw [ha_eq]
    have hεsq : 0 < ε ^ 2 := sq_pos_of_ne_zero hε.ne'
    exact_mod_cast (ne_of_gt (by linarith : (0 : ℝ) < ε ^ 2 / 4))
  have ha_re : 0 < a.re := by
    rw [ha_eq, Complex.ofReal_re]
    have hεsq : 0 < ε ^ 2 := sq_pos_of_ne_zero hε.ne'
    linarith
  have hneg : (-a).re < 0 := by
    simp [Complex.neg_re]
    linarith
  have hbase : ((π : ℂ) / a) ≠ 0 := by
    apply div_ne_zero
    · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    · exact ha_ne
  have hcp : ((π : ℂ) / a) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff]
    exact Or.inl hbase
  let C : ℂ := ((π : ℂ) / a) ^ (1 / 2 : ℂ)
  have hfun : (fun u : ℝ => gaussC ε w₀ u * Complex.exp (w * (u : ℂ)))
      = fun u : ℝ => C⁻¹ * Complex.exp ((-a) * (u : ℂ) ^ 2 + (w - w₀) * (u : ℂ) + 0) := by
    funext u
    unfold gaussC
    dsimp [a, C]
    rw [mul_assoc, ← Complex.exp_add]
    congr 1
    ring
  unfold Psi
  rw [show (fun u : ℝ => gaussC ε w₀ u * Complex.exp (w * (u : ℂ)))
      = fun u : ℝ => C⁻¹ * Complex.exp ((-a) * (u : ℂ) ^ 2 + (w - w₀) * (u : ℂ) + 0) from hfun]
  rw [integral_const_mul]
  rw [integral_cexp_quadratic (b := -a) (c := w - w₀) (d := 0) hneg]
  have hC : C⁻¹ * ((π : ℂ) / -(-a)) ^ (1 / 2 : ℂ) = 1 := by
    have : -(-a) = a := by ring
    rw [this]
    dsimp [C]
    exact inv_mul_cancel₀ hcp
  rw [← mul_assoc, hC, one_mul]
  congr 1
  have h4a : (4 : ℂ) * a = (ε : ℂ) ^ 2 := by
    unfold a
    ring
  have hden : (4 : ℂ) * (-a) = -((ε : ℂ) ^ 2) := by
    rw [← h4a]
    ring
  rw [hden]
  field_simp [hεc]
  ring

/-- The cut-off Gaussian used to obtain compactly supported test functions. -/
noncomputable def gaussCut (ε : ℝ) (w₀ : ℂ) (L : ℝ) : ℝ → ℂ :=
  fun u : ℝ => (bump (u / L) : ℂ) * gaussC ε w₀ u

lemma gaussCut_contDiff {ε : ℝ} {w₀ : ℂ} {L : ℝ} (hL : 0 < L) :
    ContDiff ℝ ∞ (gaussCut ε w₀ L) := by
  have hb : ContDiff ℝ ∞ (fun u : ℝ => (bump (u / L) : ℂ)) := by
    have hlin : ContDiff ℝ ∞ (fun u : ℝ => u / L) :=
      contDiff_id.div_const L
    exact Complex.ofRealCLM.contDiff.comp (bump.contDiff.comp hlin)
  have hg : ContDiff ℝ ∞ (gaussC ε w₀) := by
    unfold gaussC
    have hlin : ContDiff ℝ ∞ (fun u : ℝ => (u : ℂ)) := Complex.ofRealCLM.contDiff
    have hsq : ContDiff ℝ ∞ (fun u : ℝ => (u : ℂ) ^ 2) := hlin.pow 2
    have hexp_arg : ContDiff ℝ ∞ (fun u : ℝ =>
        -(((ε : ℂ) ^ 2) / 4) * (u : ℂ) ^ 2 - w₀ * (u : ℂ)) :=
      (contDiff_const.mul hsq).sub (contDiff_const.mul hlin)
    exact contDiff_const.mul (Complex.contDiff_exp.comp hexp_arg)
  exact hb.mul hg

lemma gaussCut_hasCompactSupport {ε : ℝ} {w₀ : ℂ} {L : ℝ} (hL : 0 < L) :
    HasCompactSupport (gaussCut ε w₀ L) := by
  have hb : HasCompactSupport (fun u : ℝ => (bump (u / L) : ℂ)) := by
    have hcomp : HasCompactSupport (fun u : ℝ => bump (u / L)) := by
      have h := bump.hasCompactSupport.comp_homeomorph
        (Homeomorph.mulLeft₀ (L⁻¹) (inv_ne_zero hL.ne'))
      convert h using 1
      ext u
      simp [Function.comp_def, div_eq_mul_inv, mul_comm]
    have h := hcomp.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
    simpa [Function.comp_def] using h
  exact hb.mul_right (f' := gaussC ε w₀)



lemma tendsto_bump_div (u : ℝ) :
    Tendsto (fun L : ℝ => bump (u / L)) atTop (𝓝 1) := by
  have hev : ∀ᶠ L : ℝ in atTop, bump (u / L) = 1 := by
    filter_upwards [eventually_ge_atTop (max |u| 1)] with L hL
    apply bump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hL)
    have huL : |u| ≤ L := le_trans (le_max_left _ _) hL
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hLpos]
    rw [div_le_iff₀ hLpos]
    simpa [bump] using huL
  exact tendsto_const_nhds.congr' (hev.mono fun L hL => hL.symm)

/-- Pointwise convergence of the cut-off Gaussian transforms to the Gaussian transform. -/
lemma tendsto_psi_gaussCut {ε : ℝ} (hε : 0 < ε) (w₀ w : ℂ) :
    Tendsto (fun L : ℝ => Psi (gaussCut ε w₀ L) w) atTop (𝓝 (Psi (gaussC ε w₀) w)) := by
  let a : ℂ := ((ε : ℂ) ^ 2) / 4
  have ha_eq : a = ((ε ^ 2 / 4 : ℝ) : ℂ) := by
    unfold a
    push_cast
    ring
  have ha : 0 < a.re := by
    rw [ha_eq, Complex.ofReal_re]
    have hεsq : 0 < ε ^ 2 := sq_pos_of_ne_zero hε.ne'
    linarith
  have hC : (((π : ℂ) / a) ^ (1 / 2 : ℂ))⁻¹ ≠ 0 := by
    have hbase : ((π : ℂ) / a) ≠ 0 := by
      apply div_ne_zero
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · rw [ha_eq]
        exact_mod_cast (ne_of_gt (by
          have hεsq : 0 < ε ^ 2 := sq_pos_of_ne_zero hε.ne'
          linarith : (0 : ℝ) < ε ^ 2 / 4))
    have hcp : ((π : ℂ) / a) ^ (1 / 2 : ℂ) ≠ 0 := by
      rw [Complex.cpow_ne_zero_iff]
      exact Or.inl hbase
    exact inv_ne_zero hcp
  have hint : Integrable (fun u : ℝ => gaussC ε w₀ u * Complex.exp (w * (u : ℂ))) := by
    have h := integrable_cexp_quadratic (b := a) (c := w - w₀) (d := 0) ha
    have hfun : (fun u : ℝ => gaussC ε w₀ u * Complex.exp (w * (u : ℂ)))
        = fun u : ℝ => (((π : ℂ) / a) ^ (1 / 2 : ℂ))⁻¹ *
            Complex.exp (-a * (u : ℂ) ^ 2 + (w - w₀) * (u : ℂ) + 0) := by
      funext u
      unfold gaussC
      dsimp [a]
      rw [mul_assoc, ← Complex.exp_add]
      congr 1
      ring
    rw [hfun]
    exact h.const_mul _
  let bound : ℝ → ℝ := fun u => ‖gaussC ε w₀ u * Complex.exp (w * (u : ℂ))‖
  have hbound : Integrable bound := hint.norm
  unfold Psi
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (F := fun L u : ℝ => (bump (u / L) : ℂ) * gaussC ε w₀ u * Complex.exp (w * (u : ℂ)))
    bound ?_ ?_ hbound ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hcont : Continuous (fun u : ℝ =>
        (bump (u / L) : ℂ) * gaussC ε w₀ u * Complex.exp (w * (u : ℂ))) := by
      have h1 := (gaussCut_contDiff (ε := ε) (w₀ := w₀) hL).continuous
      exact h1.mul (by fun_prop)
    exact hcont.aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    filter_upwards with u
    have hbu : ‖(bump (u / L) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bump.nonneg)]
      exact bump.le_one
    have hmul : ‖(bump (u / L) : ℂ) * gaussC ε w₀ u * Complex.exp (w * (u : ℂ))‖
        ≤ ‖gaussC ε w₀ u * Complex.exp (w * (u : ℂ))‖ := by
      rw [mul_assoc, norm_mul]
      calc ‖(bump (u / L) : ℂ)‖ * ‖gaussC ε w₀ u * Complex.exp (w * (u : ℂ))‖
          ≤ 1 * ‖gaussC ε w₀ u * Complex.exp (w * (u : ℂ))‖ :=
            mul_le_mul_of_nonneg_right hbu (norm_nonneg _)
        _ = ‖gaussC ε w₀ u * Complex.exp (w * (u : ℂ))‖ := one_mul _
    exact hmul
  · filter_upwards with u
    have hb : Tendsto (fun L : ℝ => (bump (u / L) : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) := by
      simpa [Function.comp_def] using
        (Complex.ofRealCLM.continuous.tendsto (1 : ℝ)).comp (tendsto_bump_div u)
    have h1 : Tendsto (fun L : ℝ => (bump (u / L) : ℂ) * gaussC ε w₀ u * Complex.exp (w * (u : ℂ)))
        atTop (𝓝 (1 * gaussC ε w₀ u * Complex.exp (w * (u : ℂ)))) := by
      exact (hb.mul tendsto_const_nhds).mul tendsto_const_nhds
    simpa using h1

end WeilIsolation
