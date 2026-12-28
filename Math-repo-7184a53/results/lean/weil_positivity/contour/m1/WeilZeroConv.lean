import Mathlib
import weil_explicit_formula

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators ContDiff

open Classical

namespace WeilZeroConv

open WeilEF

/-! ## 1. Decay of `Φ f` on vertical strips -/

lemma deriv_ofReal_complex (f : ℝ → ℝ) (hf : Differentiable ℝ f) (x : ℝ) :
    deriv (fun y : ℝ => (f y : ℂ)) x = ((deriv f x : ℝ) : ℂ) := by
  have h1 : HasDerivAt f (deriv f x) x := (hf x).hasDerivAt
  have h2 := h1.ofReal_comp
  exact h2.deriv


lemma ibp_exp (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g)
    (a : ℂ) (ha : a ≠ 0) :
    ∫ x : ℝ, g x * Complex.exp (a * x)
      = - (1 / a) * ∫ x : ℝ, deriv g x * Complex.exp (a * x) := by
  let v : ℝ → ℂ := fun x => Complex.exp (a * x) / a
  let v' : ℝ → ℂ := fun x => Complex.exp (a * x)
  have hgdiff : Differentiable ℝ g := hg.differentiable (by simp)
  have hu : ∀ x ∈ tsupport v, HasDerivAt g (deriv g x) x := fun x _ => (hgdiff x).hasDerivAt
  have hv : ∀ x ∈ tsupport g, HasDerivAt v (v' x) x := by
    intro x _
    have hlin : HasDerivAt (fun y : ℝ => a * (y : ℂ)) a x := by
      simpa using (hasDerivAt_id (x : ℂ)).const_mul a |> fun h => h.comp_ofReal
    have hexp : HasDerivAt (fun y : ℝ => Complex.exp (a * (y : ℂ)))
        (Complex.exp (a * x) * a) x := (Complex.hasDerivAt_exp (a * x)).comp x hlin
    have := hexp.div_const a
    simpa [v, v', mul_comm, mul_left_comm, mul_assoc, ha] using this
  have hcont_exp : Continuous (fun x : ℝ => Complex.exp (a * x)) := by fun_prop
  have hcont_v : Continuous v := by fun_prop
  have hcont_g' : Continuous (deriv g) := (contDiff_infty_iff_deriv.mp hg).2.continuous
  have huv' : Integrable (g * v') := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact hg.continuous.mul hcont_exp
    · exact hgs.mul_right
  have hu'v : Integrable (deriv g * v) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact hcont_g'.mul hcont_v
    · exact hgs.deriv.mul_right
  have huv : Integrable (g * v) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact hg.continuous.mul hcont_v
    · exact hgs.mul_right
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv huv' hu'v huv
  -- h : ∫ x, g x * v' x = - ∫ x, deriv g x * v x
  calc ∫ x : ℝ, g x * Complex.exp (a * x)
      = ∫ x : ℝ, g x * v' x := rfl
    _ = - ∫ x : ℝ, deriv g x * v x := h
    _ = - (1 / a) * ∫ x : ℝ, deriv g x * Complex.exp (a * x) := by
        rw [show (fun x : ℝ => deriv g x * v x) = fun x => (1 / a) * (deriv g x * Complex.exp (a * x)) by
          funext x; simp [v]; ring]
        rw [integral_const_mul]
        ring

end WeilZeroConv

namespace WeilZeroConv

lemma contDiff_ofReal_comp {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun y : ℝ => (f y : ℂ)) := by
  simpa [Function.comp_def] using (Complex.ofRealCLM.contDiff (n := ∞)).comp hf

lemma hasCompactSupport_ofReal_comp {f : ℝ → ℝ} (hfs : HasCompactSupport f) :
    HasCompactSupport (fun y : ℝ => (f y : ℂ)) := by
  simpa [Function.comp_def] using hfs.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)

lemma Phi_two_ibp (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hfs : HasCompactSupport f)
    (a : ℂ) (ha : a ≠ 0) :
    ∫ u : ℝ, (f u : ℂ) * Complex.exp (a * u)
      = (a ^ 2)⁻¹ * ∫ u : ℝ, ((deriv (deriv f) u : ℝ) : ℂ) * Complex.exp (a * u) := by
  have hfdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hf'diff : Differentiable ℝ (deriv f) := hf'.differentiable (by simp)
  have h1 := ibp_exp (fun y : ℝ => (f y : ℂ)) (contDiff_ofReal_comp hf)
    (hasCompactSupport_ofReal_comp hfs) a ha
  have hderiv1 : ∀ x : ℝ, deriv (fun y : ℝ => (f y : ℂ)) x = ((deriv f x : ℝ) : ℂ) :=
    fun x => deriv_ofReal_complex f hfdiff x
  simp only [hderiv1] at h1
  have h2 := ibp_exp (fun y : ℝ => ((deriv f y : ℝ) : ℂ)) (contDiff_ofReal_comp hf')
    (hasCompactSupport_ofReal_comp hfs.deriv) a ha
  have hderiv2 : ∀ x : ℝ, deriv (fun y : ℝ => ((deriv f y : ℝ) : ℂ)) x
      = ((deriv (deriv f) x : ℝ) : ℂ) :=
    fun x => deriv_ofReal_complex (deriv f) hf'diff x
  simp only [hderiv2] at h2
  rw [h1, h2]
  field_simp [ha]

end WeilZeroConv

namespace WeilZeroConv

lemma exists_support_radius_complex (g : ℝ → ℂ) (hg : HasCompactSupport g) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ u : ℝ, R < |u| → g u = 0 := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
    hg.isCompact.isBounded
  refine ⟨max R 0, le_max_right _ _, fun u hu => ?_⟩
  by_contra h
  have hu' : u ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport g h)
  rw [Metric.mem_closedBall, dist_zero_right] at hu'
  have : |u| ≤ R := by simpa [Real.norm_eq_abs] using hu'
  linarith [le_max_left R 0]

lemma exp_mul_le {s : ℂ} (hs0 : 0 ≤ s.re) (hs1 : s.re ≤ 1) {u R : ℝ}
    (hu : |u| ≤ R) :
    Real.exp (((s - 1 / 2) * u).re) ≤ Real.exp (R / 2) := by
  have hre : ((s - 1 / 2) * u).re = (s.re - 1 / 2) * u := by
    simp
  rw [hre]
  apply Real.exp_le_exp.mpr
  have h1 : |s.re - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith
  have h2 : |(s.re - 1 / 2) * u| ≤ (1 / 2) * R := by
    rw [abs_mul]
    exact mul_le_mul h1 (by simpa [Real.norm_eq_abs] using hu) (abs_nonneg _) (by norm_num)
  have h3 : (s.re - 1 / 2) * u ≤ |(s.re - 1 / 2) * u| := le_abs_self _
  linarith

open WeilEF

lemma norm_Phi_le {f : ℝ → ℝ} (hf : EvenRealTest f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 →
      ‖Phi f s‖ ≤ C / (1 + s.im ^ 2) := by
  obtain ⟨R, hR0, hR⟩ := hf.exists_support_radius
  have hcs2 : HasCompactSupport (deriv (deriv f)) := hf.compact_support.deriv.deriv
  obtain ⟨R2, hR20, hR2⟩ := exists_support_radius_complex
    (fun u : ℝ => ((deriv (deriv f) u : ℝ) : ℂ)) (hasCompactSupport_ofReal_comp hcs2)
  have hR2' : ∀ u : ℝ, R2 < |u| → deriv (deriv f) u = 0 := by
    intro u hu
    have := hR2 u hu
    exact_mod_cast this
  have hcont2 : Continuous (deriv (deriv f)) := by
    have h' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf.contDiff).2
    exact (contDiff_infty_iff_deriv.mp h').2.continuous
  let E0 : ℝ := Real.exp (R / 2)
  let E2 : ℝ := Real.exp (R2 / 2)
  let M0 : ℝ := ∫ u : ℝ, ‖f u‖
  let M2 : ℝ := ∫ u : ℝ, ‖deriv (deriv f) u‖
  have hM0nn : 0 ≤ M0 := integral_nonneg (fun u => norm_nonneg _)
  have hM2nn : 0 ≤ M2 := integral_nonneg (fun u => norm_nonneg _)
  have hInt0 : Integrable (fun u : ℝ => ‖f u‖) := hf.integrable.norm
  have hInt2 : Integrable (fun u : ℝ => ‖deriv (deriv f) u‖) :=
    (hcont2.integrable_of_hasCompactSupport hcs2).norm
  let C : ℝ := 2 * max (E0 * M0) (E2 * M2)
  have hE0nn : 0 ≤ E0 := (Real.exp_pos _).le
  have hE2nn : 0 ≤ E2 := (Real.exp_pos _).le
  have hCnn : 0 ≤ C := by positivity
  refine ⟨C, hCnn, fun s hs0 hs1 => ?_⟩
  have hbound0 : ‖Phi f s‖ ≤ E0 * M0 := by
    have h1 : ‖Phi f s‖ ≤ ∫ u : ℝ, ‖(f u : ℂ) * Complex.exp ((s - 1 / 2) * u)‖ :=
      norm_integral_le_integral_norm _
    have h2 : (fun u : ℝ => ‖(f u : ℂ) * Complex.exp ((s - 1 / 2) * u)‖)
        ≤ fun u : ℝ => E0 * ‖f u‖ := by
      intro u
      change ‖(f u : ℂ) * Complex.exp ((s - 1 / 2) * u)‖ ≤ E0 * ‖f u‖
      rw [Complex.norm_mul, Complex.norm_exp]
      have hnorm : ‖(f u : ℂ)‖ = ‖f u‖ := Complex.norm_real _
      rw [hnorm]
      by_cases hf0 : f u = 0
      · simp [hf0]
      · have hu : |u| ≤ R := not_lt.mp (fun hgt => hf0 (hR u hgt))
        have hexp : Real.exp (((s - 1 / 2) * u).re) ≤ E0 := exp_mul_le hs0 hs1 hu
        have := mul_le_mul_of_nonneg_right hexp (norm_nonneg (f u))
        simpa [mul_comm] using this
    have h3 : ∫ u : ℝ, ‖(f u : ℂ) * Complex.exp ((s - 1 / 2) * u)‖ ≤
        ∫ u : ℝ, E0 * ‖f u‖ := by
      refine integral_mono_of_nonneg (Eventually.of_forall (fun u => norm_nonneg _))
        (hInt0.const_mul E0) (Eventually.of_forall h2)
    have h4 : ∫ u : ℝ, E0 * ‖f u‖ = E0 * M0 := by
      rw [integral_const_mul]
    linarith
  by_cases ht : |s.im| ≤ 1
  · have hden : 1 + s.im ^ 2 ≤ 2 := by nlinarith [abs_le.mp ht]
    have hratio : E0 * M0 ≤ C / (1 + s.im ^ 2) := by
      have hpos : 0 < 1 + s.im ^ 2 := by positivity
      have h2 : C / 2 ≤ C / (1 + s.im ^ 2) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
      have h3 : C / 2 = max (E0 * M0) (E2 * M2) := by dsimp [C]; ring
      calc E0 * M0 ≤ max (E0 * M0) (E2 * M2) := le_max_left _ _
        _ = C / 2 := h3.symm
        _ ≤ C / (1 + s.im ^ 2) := h2
    exact le_trans hbound0 hratio
  · push Not at ht
    have htim : s.im ≠ 0 := by
      intro h0
      rw [h0] at ht
      exact absurd ht (by norm_num)
    have ha : s - 1 / 2 ≠ 0 := by
      intro h0
      have : (s - 1 / 2).im = 0 := by rw [h0]; simp
      simp at this
      exact htim this
    have hibp := Phi_two_ibp f hf.contDiff hf.compact_support (s - 1 / 2) ha
    change ‖∫ u : ℝ, (f u : ℂ) * Complex.exp ((s - 1 / 2) * u)‖ ≤ C / (1 + s.im ^ 2)
    rw [hibp]
    have h1 : ‖((s - 1 / 2) ^ 2)⁻¹ * ∫ u : ℝ, ((deriv (deriv f) u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u)‖
        ≤ ‖((s - 1 / 2) ^ 2)⁻¹‖ *
            ∫ u : ℝ, ‖((deriv (deriv f) u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u)‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
    have h2 : ‖((s - 1 / 2) ^ 2)⁻¹‖ = ‖s - 1 / 2‖⁻¹ ^ 2 := by
      rw [norm_inv, norm_pow, inv_pow]
    have h3 : ∫ u : ℝ, ‖((deriv (deriv f) u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u)‖ ≤ E2 * M2 := by
      have hle : (fun u : ℝ => ‖((deriv (deriv f) u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u)‖)
          ≤ fun u : ℝ => E2 * ‖deriv (deriv f) u‖ := by
        intro u
        change ‖((deriv (deriv f) u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u)‖ ≤ E2 * ‖deriv (deriv f) u‖
        rw [Complex.norm_mul, Complex.norm_exp]
        have hnorm : ‖((deriv (deriv f) u : ℝ) : ℂ)‖ = ‖deriv (deriv f) u‖ := Complex.norm_real _
        rw [hnorm]
        by_cases hg0 : deriv (deriv f) u = 0
        · simp [hg0]
        · have hu : |u| ≤ R2 := not_lt.mp (fun hgt => hg0 (hR2' u hgt))
          have hexp : Real.exp (((s - 1 / 2) * u).re) ≤ E2 := exp_mul_le hs0 hs1 hu
          have := mul_le_mul_of_nonneg_right hexp (norm_nonneg (deriv (deriv f) u))
          simpa [mul_comm] using this
      calc ∫ u : ℝ, ‖((deriv (deriv f) u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u)‖
          ≤ ∫ u : ℝ, E2 * ‖deriv (deriv f) u‖ :=
            integral_mono_of_nonneg (Eventually.of_forall (fun u => norm_nonneg _))
              (hInt2.const_mul E2) (Eventually.of_forall hle)
        _ = E2 * M2 := by rw [integral_const_mul]
    have hnorm_a : |s.im| ≤ ‖s - 1 / 2‖ := by
      have hsq : s.im ^ 2 ≤ ‖s - 1 / 2‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        norm_num [Complex.sub_re, Complex.sub_im]
        nlinarith [sq_nonneg (s.re - 1 / 2)]
      exact abs_le_of_sq_le_sq hsq (norm_nonneg _)
    have hnorm_pos : 0 < ‖s - 1 / 2‖ := lt_of_lt_of_le (by linarith) hnorm_a
    have h4 : ‖s - 1 / 2‖⁻¹ ^ 2 ≤ (|s.im|)⁻¹ ^ 2 := by
      rw [inv_pow, inv_pow]
      have hsq_le : |s.im| ^ 2 ≤ ‖s - 1 / 2‖ ^ 2 := by
        have h1 := abs_nonneg s.im
        have h2 := norm_nonneg (s - 1 / 2)
        nlinarith [hnorm_a]
      exact inv_anti₀ (by positivity) hsq_le
    have h5 : (|s.im|)⁻¹ ^ 2 ≤ 2 / (1 + s.im ^ 2) := by
      have hsq : s.im ^ 2 = |s.im| ^ 2 := by rw [sq_abs]
      have hsq1 : 1 ≤ s.im ^ 2 := by
        have h1 := abs_nonneg s.im
        nlinarith [ht, hsq, sq_abs s.im]
      have hpos : 0 < s.im ^ 2 := by linarith
      have heq : (|s.im|)⁻¹ ^ 2 = 1 / s.im ^ 2 := by
        rw [inv_pow, one_div, sq_abs]
      rw [heq, div_le_div_iff₀ hpos (by positivity)]
      nlinarith
    calc ‖((s - 1 / 2) ^ 2)⁻¹ * ∫ u : ℝ, ((deriv (deriv f) u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u)‖
        ≤ ‖((s - 1 / 2) ^ 2)⁻¹‖ *
            ∫ u : ℝ, ‖((deriv (deriv f) u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u)‖ := h1
      _ ≤ ‖((s - 1 / 2) ^ 2)⁻¹‖ * (E2 * M2) := by
          exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = ‖s - 1 / 2‖⁻¹ ^ 2 * (E2 * M2) := by rw [h2]
      _ ≤ (|s.im|)⁻¹ ^ 2 * (E2 * M2) := by
          exact mul_le_mul_of_nonneg_right h4 (by positivity)
      _ ≤ (2 / (1 + s.im ^ 2)) * (E2 * M2) := by
          exact mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = (2 * (E2 * M2)) / (1 + s.im ^ 2) := by ring
      _ ≤ C / (1 + s.im ^ 2) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have : E2 * M2 ≤ max (E0 * M0) (E2 * M2) := le_max_right _ _
          simp only [C]
          linarith

end WeilZeroConv
