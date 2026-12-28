import WeilEFBase

open Real Filter MeasureTheory Complex
open scoped Topology ContDiff

open Classical

namespace WeilEF

/-! ## Explicit bump test functions and single-zero detection -/

/-- A fixed smooth bump on `ℝ` supported in `(-2, 2)` and equal to `1` on `[-1, 1]`. -/
noncomputable def stdBump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, by norm_num⟩

lemma stdBump_rIn : stdBump.rIn = 1 := rfl
lemma stdBump_rOut : stdBump.rOut = 2 := rfl

lemma stdBump_contDiff : ContDiff ℝ ∞ (stdBump : ℝ → ℝ) := stdBump.contDiff

lemma stdBump_even : Function.Even (stdBump : ℝ → ℝ) := fun x => stdBump.neg x

lemma stdBump_nonneg (x : ℝ) : 0 ≤ (stdBump : ℝ → ℝ) x := stdBump.nonneg

lemma stdBump_eq_one {x : ℝ} (hx : |x| ≤ 1) : (stdBump : ℝ → ℝ) x = 1 := by
  apply stdBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, stdBump_rIn]
  simpa [Real.norm_eq_abs] using hx

lemma stdBump_eq_zero {x : ℝ} (hx : 2 ≤ |x|) : (stdBump : ℝ → ℝ) x = 0 := by
  apply stdBump.zero_of_le_dist
  rw [Real.dist_eq, stdBump_rOut]
  simpa [abs_sub_comm] using hx

lemma stdBump_hasCompactSupport : HasCompactSupport (stdBump : ℝ → ℝ) :=
  stdBump.hasCompactSupport

/-- Rescaled bump supported in `(-2ε, 2ε)` and equal to `1` on `[-ε, ε]`. -/
noncomputable def bump (ε : ℝ) (u : ℝ) : ℝ := (stdBump : ℝ → ℝ) (u / ε)

lemma bump_contDiff (ε : ℝ) : ContDiff ℝ ∞ (bump ε) := by
  unfold bump
  exact stdBump_contDiff.comp (contDiff_id.div_const ε)

lemma bump_even (ε : ℝ) : Function.Even (bump ε) := by
  intro u
  unfold bump
  rw [neg_div]
  exact stdBump_even (u / ε)

lemma bump_hasCompactSupport {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (bump ε) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℝ) (2 * ε)) ?_
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  by_contra hlt
  push Not at hlt
  apply hu
  unfold bump
  apply stdBump_eq_zero
  rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]
  linarith

lemma bump_eq_one {ε : ℝ} (hε : 0 < ε) {u : ℝ} (hu : |u| ≤ ε) : bump ε u = 1 := by
  unfold bump
  apply stdBump_eq_one
  rw [abs_div, abs_of_pos hε, div_le_one hε]
  exact hu

lemma bump_eq_zero {ε : ℝ} (hε : 0 < ε) {u : ℝ} (hu : 2 * ε ≤ |u|) : bump ε u = 0 := by
  unfold bump
  apply stdBump_eq_zero
  rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]
  linarith

lemma bump_nonneg (ε u : ℝ) : 0 ≤ bump ε u := stdBump_nonneg _

lemma bump_evenRealTest {ε : ℝ} (hε : 0 < ε) : EvenRealTest (bump ε) :=
  ⟨bump_contDiff ε, bump_hasCompactSupport hε, bump_even ε⟩

lemma bump_integrable (ε : ℝ) (hε : 0 < ε) : Integrable (bump ε) := by
  exact (bump_contDiff ε).continuous.integrable_of_hasCompactSupport (bump_hasCompactSupport hε)

lemma complex_bump_hasCompactSupport {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (fun u : ℝ => (bump ε u : ℂ)) :=
  HasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) (bump_hasCompactSupport hε) (by simp)

lemma bump_integrable_complex {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun u : ℝ => (bump ε u : ℂ)) :=
  (Complex.continuous_ofReal.comp (bump_contDiff ε).continuous).integrable_of_hasCompactSupport
    (complex_bump_hasCompactSupport hε)

lemma bump_mul_exp_hasCompactSupport {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    HasCompactSupport (fun u : ℝ => (bump ε u : ℂ) * Complex.exp (z * (u : ℂ))) :=
  (complex_bump_hasCompactSupport hε).mul_right (f' := fun u : ℝ => Complex.exp (z * (u : ℂ)))

lemma bump_mul_exp_integrable {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    Integrable (fun u : ℝ => (bump ε u : ℂ) * Complex.exp (z * (u : ℂ))) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (bump_mul_exp_hasCompactSupport hε z)
  exact (Complex.continuous_ofReal.comp (bump_contDiff ε).continuous).mul (by fun_prop)

lemma bump_mul_exp_sub_one_integrable {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    Integrable (fun u : ℝ => (bump ε u : ℂ) * (Complex.exp (z * (u : ℂ)) - 1)) := by
  have h := (bump_mul_exp_integrable hε z).sub (bump_integrable_complex hε)
  refine h.congr (Eventually.of_forall fun u => ?_)
  simp only [Pi.sub_apply]
  ring

lemma integral_bump_ge {ε : ℝ} (hε : 0 < ε) : 2 * ε ≤ ∫ u : ℝ, bump ε u := by
  have hint : Integrable (bump ε) := bump_integrable ε hε
  have hnn : 0 ≤ᵐ[volume] bump ε :=
    Eventually.of_forall (fun u => bump_nonneg ε u)
  have hsub : (∫ u in Set.Icc (-ε) ε, bump ε u) ≤ ∫ u : ℝ, bump ε u :=
    setIntegral_le_integral hint hnn
  have heq : (∫ u in Set.Icc (-ε) ε, bump ε u) = 2 * ε := by
    have hone : (∫ u in Set.Icc (-ε) ε, bump ε u)
        = ∫ u in Set.Icc (-ε) ε, (1 : ℝ) := by
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
      intro u hu
      rw [Set.mem_Icc] at hu
      exact bump_eq_one hε (by rw [abs_le]; exact ⟨by linarith [hu.1], hu.2⟩)
    rw [hone, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
    rw [MeasureTheory.measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ ε - (-ε))]
    ring
  linarith

lemma norm_integral_bump_mul_exp_sub_one_le (ε : ℝ) (hε : 0 < ε) (z : ℂ)
    (hsmall : 4 * ε * ‖z‖ ≤ 1 / 2) :
    ‖∫ u : ℝ, (bump ε u : ℂ) * (Complex.exp (z * (u : ℂ)) - 1)‖
      ≤ (1 / 2) * ∫ u : ℝ, bump ε u := by
  have hint_sub := bump_mul_exp_sub_one_integrable (ε := ε) hε z
  have hnorm := norm_integral_le_integral_norm (μ := volume)
    (fun u : ℝ => (bump ε u : ℂ) * (Complex.exp (z * (u : ℂ)) - 1))
  have hpoint : ∀ u : ℝ,
      ‖(bump ε u : ℂ) * (Complex.exp (z * (u : ℂ)) - 1)‖
        ≤ (4 * ε * ‖z‖) * bump ε u := by
    intro u
    by_cases hu : |u| ≤ 2 * ε
    · have hzu : ‖z * (u : ℂ)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : ‖z‖ * |u| ≤ ‖z‖ * (2 * ε) :=
          mul_le_mul_of_nonneg_left hu (norm_nonneg z)
        have h2 : ‖z‖ * (2 * ε) = 2 * ε * ‖z‖ := by ring
        nlinarith [hsmall, norm_nonneg z, hε]
      have hexp := Complex.norm_exp_sub_one_le hzu
      have hzu2 : ‖z * (u : ℂ)‖ ≤ 2 * ε * ‖z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖z‖ * |u| ≤ ‖z‖ * (2 * ε) := mul_le_mul_of_nonneg_left hu (norm_nonneg z)
          _ = 2 * ε * ‖z‖ := by ring
      have hb : ‖(bump ε u : ℂ)‖ = bump ε u := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bump_nonneg ε u)]
      calc ‖(bump ε u : ℂ) * (Complex.exp (z * (u : ℂ)) - 1)‖
          = ‖(bump ε u : ℂ)‖ * ‖Complex.exp (z * (u : ℂ)) - 1‖ := norm_mul _ _
        _ ≤ bump ε u * (2 * ‖z * (u : ℂ)‖) := by
              rw [hb]; exact mul_le_mul_of_nonneg_left hexp (bump_nonneg ε u)
        _ ≤ bump ε u * (2 * (2 * ε * ‖z‖)) := by
              apply mul_le_mul_of_nonneg_left _ (bump_nonneg ε u)
              linarith
        _ = (4 * ε * ‖z‖) * bump ε u := by ring
    · push Not at hu
      have hzero : bump ε u = 0 := by
        apply bump_eq_zero hε
        linarith
      simp [hzero]
  have hint_bound : (∫ u : ℝ, ‖(bump ε u : ℂ) * (Complex.exp (z * (u : ℂ)) - 1)‖)
      ≤ ∫ u : ℝ, (4 * ε * ‖z‖) * bump ε u :=
    integral_mono hint_sub.norm ((bump_integrable ε hε).const_mul _) hpoint
  have hcalc : (∫ u : ℝ, (4 * ε * ‖z‖) * bump ε u) =
      (4 * ε * ‖z‖) * ∫ u : ℝ, bump ε u := integral_const_mul _ _
  have hfin : ‖∫ u : ℝ, (bump ε u : ℂ) * (Complex.exp (z * (u : ℂ)) - 1)‖
      ≤ (4 * ε * ‖z‖) * ∫ u : ℝ, bump ε u := by
    calc _ ≤ ∫ u : ℝ, ‖(bump ε u : ℂ) * (Complex.exp (z * (u : ℂ)) - 1)‖ := hnorm
      _ ≤ (4 * ε * ‖z‖) * ∫ u : ℝ, bump ε u := by rw [← hcalc]; exact hint_bound
  have hI : 0 ≤ ∫ u : ℝ, bump ε u := by
    exact integral_nonneg (fun u => bump_nonneg ε u)
  calc ‖∫ u : ℝ, (bump ε u : ℂ) * (Complex.exp (z * (u : ℂ)) - 1)‖
      ≤ (4 * ε * ‖z‖) * ∫ u : ℝ, bump ε u := hfin
    _ ≤ (1 / 2) * ∫ u : ℝ, bump ε u := by
        exact mul_le_mul_of_nonneg_right hsmall hI

lemma re_Phi_bump_pos {ε : ℝ} (hε : 0 < ε) (z : ℂ) (hsmall : 4 * ε * ‖z‖ ≤ 1 / 2) :
    0 < (Phi (bump ε) (1 / 2 + z)).re := by
  have hintA := bump_integrable_complex (ε := ε) hε
  have hintB := bump_mul_exp_sub_one_integrable (ε := ε) hε z
  have hsplit : (∫ u : ℝ, (bump ε u : ℂ) * Complex.exp (z * (u : ℂ)))
      = (∫ u : ℝ, (bump ε u : ℂ)) + ∫ u : ℝ, (bump ε u : ℂ) * (Complex.exp (z * (u : ℂ)) - 1) := by
    rw [← integral_add hintA hintB]
    congr 1 with u
    ring
  have hA : (∫ u : ℝ, (bump ε u : ℂ)) = ((∫ u : ℝ, bump ε u : ℝ) : ℂ) :=
    integral_ofReal
  have hPhi : Phi (bump ε) (1 / 2 + z)
      = (∫ u : ℝ, (bump ε u : ℂ) * Complex.exp (z * (u : ℂ))) := by
    unfold Phi
    congr 1 with u
    congr 1
    ring
  have hre : (Phi (bump ε) (1 / 2 + z)).re
      = (∫ u : ℝ, bump ε u) + (∫ u : ℝ, (bump ε u : ℂ) * (Complex.exp (z * (u : ℂ)) - 1)).re := by
    rw [hPhi, hsplit, hA, Complex.add_re, Complex.ofReal_re]
  have hbound := norm_integral_bump_mul_exp_sub_one_le ε hε z hsmall
  set B : ℂ := ∫ u : ℝ, (bump ε u : ℂ) * (Complex.exp (z * (u : ℂ)) - 1) with hB
  have hre_abs : |B.re| ≤ ‖B‖ := Complex.abs_re_le_norm B
  have hre_ge : -‖B‖ ≤ B.re := (abs_le.mp hre_abs).1
  have hIge := integral_bump_ge hε
  have hIpos : 0 < ∫ u : ℝ, bump ε u := by linarith
  have hIgt : (1 / 2) * ∫ u : ℝ, bump ε u > 0 := by positivity
  rw [hre]
  linarith

/-! ### Shift identities and the single-zero detector -/

lemma cosh_im_eq (z : ℂ) : (Complex.cosh z).im = Real.sinh z.re * Real.sin z.im := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  conv_lhs => rw [hz]
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  simp [Complex.cosh_ofReal_re, Complex.cosh_ofReal_im, Complex.sinh_ofReal_re,
    Complex.sinh_ofReal_im, Real.sin, Complex.mul_re, Complex.mul_im, Complex.add_im]

lemma exists_shift_im_cosh_ne_zero {z : ℂ} (hre : z.re ≠ 0) (him : z.im ≠ 0) :
    ∃ τ : ℝ, 0 < τ ∧ (Complex.cosh (z * (τ : ℂ))).im ≠ 0 := by
  set τ : ℝ := Real.pi / (2 * |z.im|) with hτdef
  have hτpos : 0 < τ := by
    have : 0 < |z.im| := abs_pos.mpr him
    rw [hτdef]; positivity
  refine ⟨τ, hτpos, ?_⟩
  rw [cosh_im_eq]
  have hre_mul : (z * (τ : ℂ)).re = z.re * τ := by
    simp [Complex.mul_re]
  have him_mul : (z * (τ : ℂ)).im = z.im * τ := by
    simp [Complex.mul_im]
  rw [hre_mul, him_mul]
  have hsin_ne : Real.sin (z.im * τ) ≠ 0 := by
    rcases lt_or_gt_of_ne him with hneg | hpos
    · have habs : |z.im| = -z.im := abs_of_neg hneg
      have hsub : z.im * τ = -(Real.pi / 2) := by
        rw [hτdef, habs]; field_simp
      rw [hsub, Real.sin_neg, Real.sin_pi_div_two]; norm_num
    · have habs : |z.im| = z.im := abs_of_pos hpos
      have hsub : z.im * τ = Real.pi / 2 := by
        rw [hτdef, habs]; field_simp
      rw [hsub, Real.sin_pi_div_two]; norm_num
  have hsinh_ne : Real.sinh (z.re * τ) ≠ 0 := by
    rw [Real.sinh_ne_zero]
    exact mul_ne_zero hre (ne_of_gt hτpos)
  exact mul_ne_zero hsinh_ne hsin_ne

lemma Phi_add_of_compact {f g : ℝ → ℝ} (hf : Continuous f) (hfs : HasCompactSupport f)
    (hg : Continuous g) (hgs : HasCompactSupport g) (s : ℂ) :
    Phi (fun u => f u + g u) s = Phi f s + Phi g s := by
  unfold Phi
  have hfi : Integrable (fun u : ℝ => (f u : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ))) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (Complex.continuous_ofReal.comp hf).mul (by fun_prop)
    · exact (HasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) hfs (by simp)).mul_right
        (f' := fun u : ℝ => Complex.exp ((s - 1 / 2) * (u : ℂ)))
  have hgi : Integrable (fun u : ℝ => (g u : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ))) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (Complex.continuous_ofReal.comp hg).mul (by fun_prop)
    · exact (HasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) hgs (by simp)).mul_right
        (f' := fun u : ℝ => Complex.exp ((s - 1 / 2) * (u : ℂ)))
  rw [← integral_add hfi hgi]
  congr 1 with u
  push_cast
  ring

lemma Phi_const_mul_of_compact {f : ℝ → ℝ} (a : ℝ) (hf : Continuous f)
    (hfs : HasCompactSupport f) (s : ℂ) :
    Phi (fun u => a * f u) s = (a : ℂ) * Phi f s := by
  unfold Phi
  have hfi : Integrable (fun u : ℝ => (f u : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ))) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (Complex.continuous_ofReal.comp hf).mul (by fun_prop)
    · exact (HasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) hfs (by simp)).mul_right
        (f' := fun u : ℝ => Complex.exp ((s - 1 / 2) * (u : ℂ)))
  have hpt : (fun u : ℝ => ((a * f u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ)))
      = fun u : ℝ => (a : ℂ) * ((f u : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ))) := by
    ext u; push_cast; ring
  rw [hpt, integral_const_mul]

lemma bump_comp_add_contDiff (ε τ : ℝ) : ContDiff ℝ ∞ (fun u : ℝ => bump ε (u + τ)) :=
  (bump_contDiff ε).comp (contDiff_id.add contDiff_const)

lemma bump_comp_sub_contDiff (ε τ : ℝ) : ContDiff ℝ ∞ (fun u : ℝ => bump ε (u - τ)) :=
  (bump_contDiff ε).comp (contDiff_id.sub contDiff_const)

lemma bump_comp_add_hasCompactSupport {ε : ℝ} (hε : 0 < ε) (τ : ℝ) :
    HasCompactSupport (fun u : ℝ => bump ε (u + τ)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℝ) (2 * ε + |τ|)) ?_
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  by_contra hgt
  push Not at hgt
  apply hu
  apply bump_eq_zero hε
  have h1 : |u| - |τ| ≤ |u + τ| := by
    have := abs_sub_abs_le_abs_sub u (-τ)
    simpa [abs_neg, sub_neg_eq_add, add_comm] using this
  linarith

lemma bump_comp_sub_hasCompactSupport {ε : ℝ} (hε : 0 < ε) (τ : ℝ) :
    HasCompactSupport (fun u : ℝ => bump ε (u - τ)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℝ) (2 * ε + |τ|)) ?_
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  by_contra hgt
  push Not at hgt
  apply hu
  apply bump_eq_zero hε
  have h1 : |u| - |τ| ≤ |u - τ| := by
    have := abs_sub_abs_le_abs_sub u τ
    exact this
  linarith

lemma Phi_comp_add_bump (ε τ : ℝ) (z : ℂ) :
    Phi (fun u : ℝ => bump ε (u + τ)) (1 / 2 + z)
      = Complex.exp (-(z * (τ : ℂ))) * Phi (bump ε) (1 / 2 + z) := by
  unfold Phi
  have h_exp : ∀ u : ℝ, Complex.exp (((1 / 2 + z) - 1 / 2) * (u : ℂ))
      = Complex.exp (-(z * (τ : ℂ))) * Complex.exp (z * (((u + τ : ℝ)) : ℂ)) := by
    intro u
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h1 : (fun u : ℝ => (bump ε (u + τ) : ℂ) * Complex.exp (((1 / 2 + z) - 1 / 2) * (u : ℂ)))
      = fun u : ℝ => Complex.exp (-(z * (τ : ℂ))) *
          ((bump ε (u + τ) : ℂ) * Complex.exp (z * (((u + τ : ℝ)) : ℂ))) := by
    ext u
    rw [h_exp u]
    ring
  rw [h1, integral_const_mul]
  congr 1
  have htrans := integral_add_left_eq_self (μ := volume)
    (fun v : ℝ => (bump ε v : ℂ) * Complex.exp (z * (v : ℂ))) τ
  simpa [add_comm] using htrans

lemma Phi_comp_sub_bump (ε τ : ℝ) (z : ℂ) :
    Phi (fun u : ℝ => bump ε (u - τ)) (1 / 2 + z)
      = Complex.exp (z * (τ : ℂ)) * Phi (bump ε) (1 / 2 + z) := by
  have h := Phi_comp_add_bump ε (-τ) z
  have h1 : (fun u : ℝ => bump ε (u + (-τ))) = fun u : ℝ => bump ε (u - τ) := by
    ext u; ring_nf
  have h2 : Complex.exp (-(z * ((-τ : ℝ) : ℂ))) = Complex.exp (z * (τ : ℂ)) := by
    congr 1; push_cast; ring
  rw [h1, h2] at h
  exact h

lemma Phi_linear_combination_bump {ε : ℝ} (hε : 0 < ε) (a0 a1 τ : ℝ) (z : ℂ) :
    Phi (fun u : ℝ => a0 * bump ε u + a1 * (bump ε (u - τ) + bump ε (u + τ))) (1 / 2 + z)
      = (a0 : ℂ) * Phi (bump ε) (1 / 2 + z)
        + (a1 : ℂ) * (Complex.exp (z * (τ : ℂ)) * Phi (bump ε) (1 / 2 + z)
          + Complex.exp (-(z * (τ : ℂ))) * Phi (bump ε) (1 / 2 + z)) := by
  have hc0 : Continuous (bump ε) := (bump_contDiff ε).continuous
  have hc_sub : Continuous (fun u : ℝ => bump ε (u - τ)) :=
    (bump_comp_sub_contDiff ε τ).continuous
  have hc_add : Continuous (fun u : ℝ => bump ε (u + τ)) :=
    (bump_comp_add_contDiff ε τ).continuous
  have hs0 : HasCompactSupport (bump ε) := bump_hasCompactSupport hε
  have hs_sub : HasCompactSupport (fun u : ℝ => bump ε (u - τ)) :=
    bump_comp_sub_hasCompactSupport hε τ
  have hs_add : HasCompactSupport (fun u : ℝ => bump ε (u + τ)) :=
    bump_comp_add_hasCompactSupport hε τ
  have hcs_const_mul : ∀ (a : ℝ) (f : ℝ → ℝ), HasCompactSupport f →
      HasCompactSupport (fun u : ℝ => a * f u) := by
    intro a f hf
    have h := hf.comp_left (g := fun x : ℝ => a * x) (by simp)
    simpa [Function.comp_def] using h
  have hs01 : HasCompactSupport (fun u : ℝ => a0 * bump ε u + a1 * bump ε (u - τ)) :=
    (hcs_const_mul a0 (bump ε) hs0).add (hcs_const_mul a1 (fun u => bump ε (u - τ)) hs_sub)
  have hs3 : HasCompactSupport (fun u : ℝ => a1 * bump ε (u + τ)) :=
    hcs_const_mul a1 (fun u => bump ε (u + τ)) hs_add
  have hc01 : Continuous (fun u : ℝ => a0 * bump ε u + a1 * bump ε (u - τ)) :=
    (continuous_const.mul hc0).add (continuous_const.mul hc_sub)
  have hc3 : Continuous (fun u : ℝ => a1 * bump ε (u + τ)) :=
    continuous_const.mul hc_add
  have hfun : (fun u : ℝ => a0 * bump ε u + a1 * (bump ε (u - τ) + bump ε (u + τ)))
      = fun u : ℝ => (a0 * bump ε u + a1 * bump ε (u - τ)) + a1 * bump ε (u + τ) := by
    ext u; ring
  rw [hfun]
  have hsplitAll := Phi_add_of_compact (f := fun u : ℝ => a0 * bump ε u + a1 * bump ε (u - τ))
    (g := fun u : ℝ => a1 * bump ε (u + τ)) hc01 hs01 hc3 hs3 (1 / 2 + z)
  rw [hsplitAll]
  have hsplit01 := Phi_add_of_compact (f := fun u : ℝ => a0 * bump ε u)
    (g := fun u : ℝ => a1 * bump ε (u - τ))
    (continuous_const.mul hc0) (hcs_const_mul a0 (bump ε) hs0)
    (continuous_const.mul hc_sub) (hcs_const_mul a1 (fun u => bump ε (u - τ)) hs_sub)
    (1 / 2 + z)
  rw [hsplit01]
  rw [Phi_const_mul_of_compact a0 hc0 hs0, Phi_const_mul_of_compact a1 hc_sub hs_sub,
    Phi_const_mul_of_compact a1 hc_add hs_add]
  rw [Phi_comp_sub_bump, Phi_comp_add_bump]
  ring

/-- **Single-zero detection.** For every `z` with `z.re ≠ 0` and `z.im ≠ 0` there is an
even real `C^∞` compactly supported `f` whose Mellin transform at `1/2 + z` equals `i`,
so that `(Φ_f(1/2+z))^2 = -1`. -/
theorem exists_test_Phi_eq_I {z : ℂ} (hre : z.re ≠ 0) (him : z.im ≠ 0) :
    ∃ f : ℝ → ℝ, EvenRealTest f ∧ Phi f (1 / 2 + z) = Complex.I := by
  obtain ⟨τ, hτpos, hτim⟩ := exists_shift_im_cosh_ne_zero hre him
  set ε : ℝ := 1 / (8 * (‖z‖ + 1)) with hεdef
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hsmall : 4 * ε * ‖z‖ ≤ 1 / 2 := by
    rw [hεdef]
    have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
    have hpos : 0 < 8 * (‖z‖ + 1) := by positivity
    rw [show 4 * (1 / (8 * (‖z‖ + 1))) * ‖z‖ = ‖z‖ / (2 * (‖z‖ + 1)) by
      field_simp; ring]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (‖z‖ + 1))]
    nlinarith
  set B : ℂ := Phi (bump ε) (1 / 2 + z) with hBdef
  have hBpos : 0 < B.re := re_Phi_bump_pos hε z hsmall
  have hBne : B ≠ 0 := by
    intro h; rw [h] at hBpos; simp at hBpos
  set c : ℂ := Complex.cosh (z * (τ : ℂ)) with hcdef
  have hcim : c.im ≠ 0 := hτim
  set w : ℂ := Complex.I / B with hwdef
  have hBw : B * w = Complex.I := by
    rw [hwdef]; field_simp
  set a1 : ℝ := w.im / (2 * c.im) with ha1def
  set a0 : ℝ := w.re - w.im * c.re / c.im with ha0def
  have hre_eq : a0 + 2 * a1 * c.re = w.re := by
    rw [ha0def, ha1def]; field_simp [hcim]; ring
  have him_eq : 2 * a1 * c.im = w.im := by
    rw [ha1def]; field_simp [hcim]
  have hlin : (a0 : ℂ) + 2 * (a1 : ℂ) * c = w := by
    apply Complex.ext
    · simp [Complex.add_re, Complex.mul_re]
      linarith
    · simp [Complex.add_im, Complex.mul_im]
      linarith
  let f : ℝ → ℝ := fun u => a0 * bump ε u + a1 * (bump ε (u - τ) + bump ε (u + τ))
  have hf : EvenRealTest f := by
    refine ⟨?_, ?_, ?_⟩
    · have h0 : ContDiff ℝ ∞ (fun u : ℝ => bump ε u) := bump_contDiff ε
      have h1 : ContDiff ℝ ∞ (fun u : ℝ => bump ε (u - τ)) := bump_comp_sub_contDiff ε τ
      have h2 : ContDiff ℝ ∞ (fun u : ℝ => bump ε (u + τ)) := bump_comp_add_contDiff ε τ
      have h3 : ContDiff ℝ ∞ (fun u : ℝ => a0 * bump ε u) := contDiff_const.mul h0
      have h4 : ContDiff ℝ ∞ (fun u : ℝ => a1 * bump ε (u - τ)) := contDiff_const.mul h1
      have h5 : ContDiff ℝ ∞ (fun u : ℝ => a1 * bump ε (u + τ)) := contDiff_const.mul h2
      have h6 : ContDiff ℝ ∞ (fun u : ℝ => a1 * bump ε (u - τ) + a1 * bump ε (u + τ)) :=
        h4.add h5
      have h7 : ContDiff ℝ ∞ (fun u : ℝ => a0 * bump ε u +
          (a1 * bump ε (u - τ) + a1 * bump ε (u + τ))) := h3.add h6
      convert h7 using 1
      ext u; ring
    · refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : ℝ) (2 * ε + τ)) ?_
      intro u hu
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      by_contra hgt
      push Not at hgt
      apply hu
      have hb0 : bump ε u = 0 := bump_eq_zero hε (by linarith)
      have hbsub : bump ε (u - τ) = 0 := by
        apply bump_eq_zero hε
        have h1 : |u| - |τ| ≤ |u - τ| := abs_sub_abs_le_abs_sub u τ
        have hτabs : |τ| = τ := abs_of_pos hτpos
        linarith
      have hbadd : bump ε (u + τ) = 0 := by
        apply bump_eq_zero hε
        have h1 : |u| - |τ| ≤ |u + τ| := by
          have := abs_sub_abs_le_abs_sub u (-τ)
          simpa [abs_neg, sub_neg_eq_add, add_comm] using this
        have hτabs : |τ| = τ := abs_of_pos hτpos
        linarith
      simp only [f]
      rw [hb0, hbsub, hbadd]
      ring
    · intro u
      simp only [f]
      have h0 : bump ε (-u) = bump ε u := bump_even ε u
      have hsub : bump ε (-u - τ) = bump ε (u + τ) := by
        have := bump_even ε (u + τ)
        rwa [show -(u + τ) = -u - τ by ring] at this
      have hadd : bump ε (-u + τ) = bump ε (u - τ) := by
        have := bump_even ε (u - τ)
        rwa [show -(u - τ) = -u + τ by ring] at this
      rw [h0, hsub, hadd]
      ring
  refine ⟨f, hf, ?_⟩
  have hPhi := Phi_linear_combination_bump (ε := ε) hε a0 a1 τ z
  have hcosh : Complex.exp (z * (τ : ℂ)) + Complex.exp (-(z * (τ : ℂ))) = 2 * c := by
    rw [hcdef]
    have h := Complex.cosh_add_sinh (z * (τ : ℂ))
    have h2 := Complex.cosh_sub_sinh (z * (τ : ℂ))
    calc Complex.exp (z * (τ : ℂ)) + Complex.exp (-(z * (τ : ℂ)))
        = (Complex.cosh (z * (τ : ℂ)) + Complex.sinh (z * (τ : ℂ)))
            + (Complex.cosh (z * (τ : ℂ)) - Complex.sinh (z * (τ : ℂ))) := by rw [h, h2]
      _ = 2 * Complex.cosh (z * (τ : ℂ)) := by ring
  change Phi f (1 / 2 + z) = Complex.I
  rw [hPhi]
  have hsum : Complex.exp (z * (τ : ℂ)) * B + Complex.exp (-(z * (τ : ℂ))) * B
      = 2 * c * B := by
    rw [← add_mul, hcosh]
  rw [hsum]
  have hring : (a0 : ℂ) * B + (a1 : ℂ) * (2 * c * B) = ((a0 : ℂ) + 2 * (a1 : ℂ) * c) * B := by
    ring
  rw [hring, hlin]
  rw [mul_comm]
  exact hBw

/-- The four-point orbit identity: for an even real test function and any `ρ`, the sum of
`Φ(ρ)^2` over `{ρ, 1-ρ, conj ρ, 1-conj ρ}` equals `4 * Re(Φ(ρ)^2)`. -/
lemma sum_four_Phi_sq {f : ℝ → ℝ} (hf : EvenRealTest f) (ρ : ℂ) :
    (Phi f ρ) ^ 2 + (Phi f (1 - ρ)) ^ 2 + (Phi f (starRingEnd ℂ ρ)) ^ 2
      + (Phi f (1 - starRingEnd ℂ ρ)) ^ 2
      = 4 * (((Phi f ρ) ^ 2).re : ℂ) := by
  set z : ℂ := Phi f ρ with hz
  have h1 : Phi f (1 - ρ) = z := by
    rw [hz]; exact Phi_one_sub f hf.even ρ
  have h2 : Phi f (starRingEnd ℂ ρ) = starRingEnd ℂ z := by
    rw [hz]; exact (Phi_conj f ρ).symm
  have h3 : Phi f (1 - starRingEnd ℂ ρ) = starRingEnd ℂ z := by
    rw [Phi_one_sub f hf.even (starRingEnd ℂ ρ), h2]
  rw [h1, h2, h3]
  have : z ^ 2 + z ^ 2 + (starRingEnd ℂ z) ^ 2 + (starRingEnd ℂ z) ^ 2
      = 2 * (z ^ 2 + (starRingEnd ℂ z) ^ 2) := by ring
  rw [this]
  have hz2 : (starRingEnd ℂ z) ^ 2 = ((z ^ 2).re : ℂ) - ((z ^ 2).im : ℂ) * Complex.I := by
    have hsq : (starRingEnd ℂ z) ^ 2 = (starRingEnd ℂ) (z ^ 2) :=
      (map_pow (starRingEnd ℂ) z 2).symm
    rw [hsq]
    have h1 := Complex.conj_re (z ^ 2)
    have h2 := Complex.conj_im (z ^ 2)
    apply Complex.ext
    · rw [h1]; simp
    · rw [h2]; simp
  have hz1 : z ^ 2 = ((z ^ 2).re : ℂ) + ((z ^ 2).im : ℂ) * Complex.I :=
    (Complex.re_add_im (z ^ 2)).symm
  have hconj : z ^ 2 + (starRingEnd ℂ z) ^ 2 = 2 * ((z ^ 2).re : ℂ) := by
    conv_lhs => rw [hz1, hz2]
    ring
  rw [hconj]
  ring

end WeilEF
