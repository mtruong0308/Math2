import Mathlib

/-!
# Gauss's integral representation for the digamma function via the Beta function

We prove, for `0 < z.re`,
`Complex.digamma z = -γ + ∫ x in 0..1, (1 - x ^ (z - 1)) / (1 - x)`
by comparing the pole of the Beta integral at `w = 0` with the Gamma expansion at `0`.
-/

open Real Filter MeasureTheory Complex
open scoped Topology

namespace GaussBeta

noncomputable section

local notation "γ" => Real.eulerMascheroniConstant

/-- Expansion of the Gamma function at `0`: `Γ(w) - 1/w → -γ`. -/
lemma tendsto_Gamma_sub_inv :
    Tendsto (fun w : ℂ => Complex.Gamma w - 1 / w) (𝓝[≠] (0 : ℂ))
      (𝓝 (-(γ : ℂ))) := by
  have h := Complex.hasDerivAt_Gamma_one.tendsto_slope_zero
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw0 : w ≠ 0 := hw
  rw [smul_eq_mul, Complex.Gamma_one, show (1 : ℂ) + w = w + 1 by ring,
    Complex.Gamma_add_one w hw0]
  field_simp [hw0]

/-- Derivative at `0` of `w ↦ Γ z * Γ (w+1) / Γ (z+w)`. -/
lemma hasDerivAt_h {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun w : ℂ => Complex.Gamma z * Complex.Gamma (w + 1) / Complex.Gamma (z + w))
      (-(γ : ℂ) - Complex.digamma z) 0 := by
  have hz' : ∀ m : ℕ, z ≠ -m := by
    intro m hm
    have : z.re = (-(m : ℂ)).re := by rw [hm]
    simp at this
    linarith
  have hg2 : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hz
  have h1 : HasDerivAt (fun w : ℂ => Complex.Gamma (w + 1)) (-(γ : ℂ)) 0 := by
    have hinner : HasDerivAt (fun w : ℂ => w + 1) (1 : ℂ) 0 :=
      (hasDerivAt_id (0 : ℂ)).add_const 1
    have := Complex.hasDerivAt_Gamma_one.comp_of_eq (0 : ℂ) hinner (by simp)
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun w : ℂ => Complex.Gamma (z + w)) (deriv Complex.Gamma z) 0 := by
    have hd : DifferentiableAt ℂ Complex.Gamma z := Complex.differentiableAt_Gamma z hz'
    have hinner : HasDerivAt (fun w : ℂ => z + w) (1 : ℂ) 0 :=
      (hasDerivAt_id (0 : ℂ)).const_add z
    have := hd.hasDerivAt.comp_of_eq (0 : ℂ) hinner (by simp)
    simpa [Function.comp_def] using this
  have hdiv : HasDerivAt (fun w : ℂ => Complex.Gamma (w + 1) / Complex.Gamma (z + w))
      (((-↑γ) * Complex.Gamma (z + 0) - Complex.Gamma (0 + 1) * deriv Complex.Gamma z) /
        (Complex.Gamma (z + 0)) ^ 2) 0 := by
    exact h1.fun_div h2 (by simpa using hg2)
  have h := hdiv.const_mul (Complex.Gamma z)
  have hfun : (fun w : ℂ => Complex.Gamma z * (Complex.Gamma (w + 1) / Complex.Gamma (z + w)))
      = fun w : ℂ => Complex.Gamma z * Complex.Gamma (w + 1) / Complex.Gamma (z + w) := by
    ext w; rw [mul_div_assoc]
  rw [hfun] at h
  refine h.congr_deriv ?_
  rw [Complex.digamma_def, logDeriv_apply]
  simp only [zero_add, Complex.Gamma_one]
  field_simp [hg2]
  ring

/-- The complex Beta quotient minus `1/w` tends to `-γ - ψ(z)` as `w → 0`. -/
lemma tendsto_beta_sub_inv_complex {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun w : ℂ => Complex.Gamma z * Complex.Gamma w / Complex.Gamma (z + w) - 1 / w)
      (𝓝[≠] (0 : ℂ)) (𝓝 (-(γ : ℂ) - Complex.digamma z)) := by
  have h := (hasDerivAt_h hz).tendsto_slope_zero
  refine h.congr' ?_
  have h0 : Complex.Gamma z * Complex.Gamma 1 / Complex.Gamma z = 1 := by
    simp [Complex.Gamma_one, Complex.Gamma_ne_zero_of_re_pos hz]
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw0 : w ≠ 0 := hw
  simp only [zero_add, add_zero, smul_eq_mul]
  rw [h0, Complex.Gamma_add_one w hw0]
  field_simp [hw0]

/-- Restriction of the Beta quotient limit to positive real `w = ε`. -/
lemma tendsto_beta_sub_inv_real {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun ε : ℝ => Complex.Gamma z * Complex.Gamma (ε : ℂ) / Complex.Gamma (z + (ε : ℂ))
        - 1 / (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (-(γ : ℂ) - Complex.digamma z)) := by
  have hof : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · exact (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact_mod_cast (ne_of_gt hε)
  exact (tendsto_beta_sub_inv_complex hz).comp hof

/-- For `Re z > 0` and `Re w > 0`, the Beta integral minus `1/w` is the integral of
`(x^{z-1} - 1)(1-x)^{w-1}`. -/
lemma betaIntegral_sub_inv_eq_integral {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    Complex.betaIntegral z w - 1 / w =
      ∫ x : ℝ in (0 : ℝ)..1, ((x : ℂ) ^ (z - 1) - 1) * (1 - (x : ℂ)) ^ (w - 1) := by
  have hf1 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (z - 1) * (1 - (x : ℂ)) ^ (w - 1))
      volume 0 1 := Complex.betaIntegral_convergent hz hw
  have hf2 : IntervalIntegrable (fun x : ℝ => (1 - (x : ℂ)) ^ (w - 1)) volume 0 1 := by
    have h := Complex.betaIntegral_convergent (u := (1 : ℂ)) (v := w) (by norm_num) hw
    refine IntervalIntegrable.congr ?_ h
    intro x _
    simp
  have hf3 : IntervalIntegrable
      (fun x : ℝ => ((x : ℂ) ^ (z - 1) - 1) * (1 - (x : ℂ)) ^ (w - 1)) volume 0 1 := by
    refine IntervalIntegrable.congr ?_ (hf1.sub hf2)
    intro x _
    ring
  have hsplit : (∫ x : ℝ in (0 : ℝ)..1, (x : ℂ) ^ (z - 1) * (1 - (x : ℂ)) ^ (w - 1)) =
      (∫ x : ℝ in (0 : ℝ)..1, ((x : ℂ) ^ (z - 1) - 1) * (1 - (x : ℂ)) ^ (w - 1)) +
        ∫ x : ℝ in (0 : ℝ)..1, (1 - (x : ℂ)) ^ (w - 1) := by
    rw [← intervalIntegral.integral_add hf3 hf2]
    refine intervalIntegral.integral_congr ?_
    intro x _
    ring
  have hB : (∫ x : ℝ in (0 : ℝ)..1, (1 - (x : ℂ)) ^ (w - 1)) = 1 / w := by
    have h := Complex.betaIntegral_symm (1 : ℂ) w
    rw [Complex.betaIntegral_eval_one_right (u := w) hw] at h
    rw [h]
    simp only [Complex.betaIntegral]
    refine intervalIntegral.integral_congr ?_
    intro x _
    simp
  show (∫ x : ℝ in (0 : ℝ)..1, (x : ℂ) ^ (z - 1) * (1 - (x : ℂ)) ^ (w - 1)) - 1 / w = _
  rw [hsplit, hB]
  ring

/-- Near `x = 1`, `x^(z-1) - 1` is `O(1-x)`. -/
lemma norm_cpow_sub_one_le_linear {z : ℂ} {x : ℝ} (hx : 1 / 2 ≤ x) (hx1 : x < 1) :
    ‖(x : ℂ) ^ (z - 1) - 1‖ ≤ 2 * ‖z - 1‖ * Real.exp ‖z - 1‖ * (1 - x) := by
  have hx0 : 0 < x := by linarith
  have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hlog : Complex.log (x : ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hx0.le).symm
  have hcp : (x : ℂ) ^ (z - 1) = Complex.exp (Complex.log (x : ℂ) * (z - 1)) :=
    Complex.cpow_def_of_ne_zero hxne (z - 1)
  have hlogbound : |Real.log x| ≤ 2 * (1 - x) := by
    rw [abs_of_nonpos (le_of_lt (Real.log_neg hx0 hx1)), ← Real.log_inv]
    calc
      Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = (1 - x) / x := by field_simp [hx0.ne']
      _ ≤ 2 * (1 - x) := by
        rw [div_le_iff₀ hx0]
        nlinarith [hx, hx1]
  have hu : ‖Complex.log (x : ℂ) * (z - 1)‖ ≤ 2 * ‖z - 1‖ * (1 - x) := by
    rw [hlog, norm_mul, Complex.norm_real]
    calc
      |Real.log x| * ‖z - 1‖ ≤ (2 * (1 - x)) * ‖z - 1‖ := by
        exact mul_le_mul_of_nonneg_right hlogbound (norm_nonneg _)
      _ = 2 * ‖z - 1‖ * (1 - x) := by ring
  have hu1 : ‖Complex.log (x : ℂ) * (z - 1)‖ ≤ ‖z - 1‖ := by
    calc
      ‖Complex.log (x : ℂ) * (z - 1)‖ ≤ 2 * ‖z - 1‖ * (1 - x) := hu
      _ ≤ 2 * ‖z - 1‖ * (1 / 2) := by
        have : 0 ≤ ‖z - 1‖ := norm_nonneg _
        nlinarith
      _ = ‖z - 1‖ := by ring
  have hexp : ‖Complex.exp (Complex.log (x : ℂ) * (z - 1)) - 1‖ ≤
      ‖Complex.log (x : ℂ) * (z - 1)‖ * Real.exp ‖Complex.log (x : ℂ) * (z - 1)‖ := by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (Complex.log (x : ℂ) * (z - 1)) 1
    simpa using h
  rw [hcp]
  calc
    ‖Complex.exp (Complex.log (x : ℂ) * (z - 1)) - 1‖
        ≤ ‖Complex.log (x : ℂ) * (z - 1)‖ * Real.exp ‖Complex.log (x : ℂ) * (z - 1)‖ := hexp
    _ ≤ (2 * ‖z - 1‖ * (1 - x)) * Real.exp ‖z - 1‖ := by
      gcongr
    _ = 2 * ‖z - 1‖ * Real.exp ‖z - 1‖ * (1 - x) := by ring

/-- Crude bound for `x^(z-1) - 1` on `(0,1)`. -/
lemma norm_cpow_sub_one_le {z : ℂ} {x : ℝ} (hx0 : 0 < x) :
    ‖(x : ℂ) ^ (z - 1) - 1‖ ≤ x ^ (z.re - 1) + 1 := by
  calc
    ‖(x : ℂ) ^ (z - 1) - 1‖ ≤ ‖(x : ℂ) ^ (z - 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = x ^ (z.re - 1) + 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      simp

/-- Uniform bound for the Beta-integral difference integrand. -/
lemma norm_integrand_le {z : ℂ} {ε x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ‖((x : ℂ) ^ (z - 1) - 1) * (1 - (x : ℂ)) ^ ((ε : ℂ) - 1)‖ ≤
      max 2 (2 * ‖z - 1‖ * Real.exp ‖z - 1‖) * (x ^ (z.re - 1) + 1) := by
  have h1x0 : 0 < 1 - x := by linarith
  have hpow : ‖(1 - (x : ℂ)) ^ ((ε : ℂ) - 1)‖ = (1 - x) ^ (ε - 1) := by
    have hbase : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos h1x0]
    simp
  have hpowle : (1 - x) ^ (ε - 1) ≤ (1 - x) ^ (-1 : ℝ) := by
    rw [Real.rpow_le_rpow_left_iff_of_base_lt_one h1x0 (by linarith)]
    linarith
  have hpowle' : (1 - x) ^ (ε - 1) ≤ (1 - x)⁻¹ := by
    simpa [Real.rpow_neg_one] using hpowle
  rw [norm_mul, hpow]
  have hpos : 0 < x ^ (z.re - 1) + 1 := by
    have := Real.rpow_pos_of_pos hx0 (z.re - 1)
    linarith
  by_cases hx : x ≤ 1 / 2
  · have hinv : (1 - x)⁻¹ ≤ 2 := by
      calc
        (1 - x)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := by
          gcongr
          linarith
        _ = 2 := by norm_num
    calc
      ‖(x : ℂ) ^ (z - 1) - 1‖ * (1 - x) ^ (ε - 1)
          ≤ (x ^ (z.re - 1) + 1) * (1 - x)⁻¹ := by
            gcongr
            exact norm_cpow_sub_one_le (z := z) hx0
      _ ≤ (x ^ (z.re - 1) + 1) * 2 := by gcongr
      _ ≤ max 2 (2 * ‖z - 1‖ * Real.exp ‖z - 1‖) * (x ^ (z.re - 1) + 1) := by
            have hle : (2 : ℝ) ≤ max 2 (2 * ‖z - 1‖ * Real.exp ‖z - 1‖) := le_max_left _ _
            nlinarith
  · push_neg at hx
    have hlin := norm_cpow_sub_one_le_linear (z := z) (le_of_lt hx) hx1
    calc
      ‖(x : ℂ) ^ (z - 1) - 1‖ * (1 - x) ^ (ε - 1)
          ≤ (2 * ‖z - 1‖ * Real.exp ‖z - 1‖ * (1 - x)) * (1 - x)⁻¹ := by
            gcongr
      _ = 2 * ‖z - 1‖ * Real.exp ‖z - 1‖ := by
            field_simp [ne_of_gt h1x0]
      _ ≤ max 2 (2 * ‖z - 1‖ * Real.exp ‖z - 1‖) * (x ^ (z.re - 1) + 1) := by
            have hle : 2 * ‖z - 1‖ * Real.exp ‖z - 1‖ ≤
                max 2 (2 * ‖z - 1‖ * Real.exp ‖z - 1‖) := le_max_right _ _
            have hM : 0 ≤ max 2 (2 * ‖z - 1‖ * Real.exp ‖z - 1‖) :=
              le_trans (by norm_num) (le_max_left _ _)
            have hB1 : 1 ≤ x ^ (z.re - 1) + 1 := by
              have := Real.rpow_pos_of_pos hx0 (z.re - 1)
              linarith
            have := mul_le_mul_of_nonneg_left hB1 hM
            nlinarith

/-- The dominating function `M * (x^(Re z - 1) + 1)` is integrable on `(0,1)`. -/
lemma integrableOn_bound {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun x : ℝ => max 2 (2 * ‖z - 1‖ * Real.exp ‖z - 1‖) * (x ^ (z.re - 1) + 1))
      (Set.Ioo (0 : ℝ) 1) := by
  have h1 : IntegrableOn (fun x : ℝ => x ^ (z.re - 1)) (Set.Ioo (0 : ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
  have h2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) := by
    refine MeasureTheory.integrableOn_const (hs := ?_) (hC := ?_)
    · rw [Real.volume_Ioo]; simp
    · simp
  have h3 : IntegrableOn (fun x : ℝ => x ^ (z.re - 1) + 1) (Set.Ioo (0 : ℝ) 1) := h1.add h2
  exact h3.const_mul _

/-- Pointwise convergence of the Beta difference integrand as `ε → 0+`. -/
lemma tendsto_integrand_pointwise {z : ℂ} {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto (fun ε : ℝ => ((x : ℂ) ^ (z - 1) - 1) * (1 - (x : ℂ)) ^ ((ε : ℂ) - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (((x : ℂ) ^ (z - 1) - 1) / (1 - (x : ℂ)))) := by
  have hne : (1 - (x : ℂ)) ≠ 0 := by
    have h : (1 : ℝ) - x ≠ 0 := ne_of_gt (by linarith)
    exact_mod_cast h
  have hε : Tendsto (fun ε : ℝ => (ε : ℂ) - 1) (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
    have h1 : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have := h1.sub_const (1 : ℂ)
    simpa using this
  have hcp := (continuousAt_const_cpow hne).tendsto.comp hε
  have hmul := hcp.const_mul ((x : ℂ) ^ (z - 1) - 1)
  have hneg : (1 - (x : ℂ)) ^ (-1 : ℂ) = 1 / (1 - (x : ℂ)) := by
    rw [Complex.cpow_neg_one, one_div]
  rw [hneg] at hmul
  simpa [div_eq_mul_inv] using hmul

/-- Continuity of the Beta difference integrand on `(0,1)`. -/
lemma continuousOn_integrand (z : ℂ) (ε : ℝ) :
    ContinuousOn (fun x : ℝ => ((x : ℂ) ^ (z - 1) - 1) * (1 - (x : ℂ)) ^ ((ε : ℂ) - 1))
      (Set.Ioo (0 : ℝ) 1) := by
  intro x hx
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have h1 : ContinuousAt (fun y : ℝ => (y : ℂ) ^ (z - 1)) x :=
    Complex.continuousAt_ofReal_cpow_const x (z - 1) (Or.inr (ne_of_gt hx0))
  have h2 : ContinuousAt (fun y : ℝ => (1 - (y : ℂ)) ^ ((ε : ℂ) - 1)) x := by
    have hsub : ContinuousAt (fun y : ℝ => 1 - y) x := by fun_prop
    have hcomp := (Complex.continuousAt_ofReal_cpow_const (1 - x) ((ε : ℂ) - 1)
      (Or.inr (by linarith))).comp hsub
    simpa [Function.comp_def, Complex.ofReal_sub] using hcomp
  exact ((h1.sub continuousAt_const).mul h2).continuousWithinAt

/-- Dominated convergence for the Beta difference integral. -/
lemma tendsto_betaIntegral_diff {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun ε : ℝ => ∫ x : ℝ in (0 : ℝ)..1,
        ((x : ℂ) ^ (z - 1) - 1) * (1 - (x : ℂ)) ^ ((ε : ℂ) - 1))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x : ℝ in (0 : ℝ)..1, ((x : ℂ) ^ (z - 1) - 1) / (1 - (x : ℂ)))) := by
  let F : ℝ → ℝ → ℂ := fun ε x => ((x : ℂ) ^ (z - 1) - 1) * (1 - (x : ℂ)) ^ ((ε : ℂ) - 1)
  let f : ℝ → ℂ := fun x => ((x : ℂ) ^ (z - 1) - 1) / (1 - (x : ℂ))
  let bound : ℝ → ℝ :=
    fun x => max 2 (2 * ‖z - 1‖ * Real.exp ‖z - 1‖) * (x ^ (z.re - 1) + 1)
  have hDCT : Tendsto (fun ε : ℝ => ∫ x, F ε x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, f x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound := bound) ?_ ?_ ?_ ?_
    · filter_upwards with ε
      exact (continuousOn_integrand z ε).aestronglyMeasurable measurableSet_Ioo
    · have hεev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ 1 := by
        have hlt : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
          eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds zero_lt_one)
        filter_upwards [self_mem_nhdsWithin, hlt] with ε hε hε1
        exact ⟨hε, le_of_lt hε1⟩
      filter_upwards [hεev] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact norm_integrand_le hx.1 hx.2 hε.1.le hε.2
    · exact integrableOn_bound hz
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact tendsto_integrand_pointwise hx.1 hx.2
  have hconv : ∀ g : ℝ → ℂ,
      (∫ x : ℝ in (0 : ℝ)..1, g x) = ∫ x, g x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro g
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_Ioc_eq_integral_Ioo
  simpa only [← hconv] using hDCT

/-- **Gauss's integral representation for the digamma function**, complex form:
for `0 < Re z`,
`ψ(z) = -γ + ∫_0^1 (1 - x^(z-1))/(1 - x) dx`. -/
theorem gauss_digamma_complex {z : ℂ} (hz : 0 < z.re) :
    Complex.digamma z = -(γ : ℂ) +
      ∫ x : ℝ in (0 : ℝ)..1, (1 - (x : ℂ) ^ (z - 1)) / (1 - (x : ℂ)) := by
  have hleft : Tendsto (fun ε : ℝ => Complex.betaIntegral z (ε : ℂ) - 1 / (ε : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(γ : ℂ) - Complex.digamma z)) := by
    refine (tendsto_beta_sub_inv_real hz).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεpos : 0 < ((ε : ℂ)).re := by simpa using hε
    rw [Complex.betaIntegral_eq_Gamma_mul_div z (ε : ℂ) hz hεpos]
  have hright : Tendsto (fun ε : ℝ => Complex.betaIntegral z (ε : ℂ) - 1 / (ε : ℂ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x : ℝ in (0 : ℝ)..1, ((x : ℂ) ^ (z - 1) - 1) / (1 - (x : ℂ)))) := by
    refine (tendsto_betaIntegral_diff hz).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεpos : 0 < ((ε : ℂ)).re := by simpa using hε
    rw [betaIntegral_sub_inv_eq_integral hz hεpos]
  have heq : (-(γ : ℂ) - Complex.digamma z) =
      ∫ x : ℝ in (0 : ℝ)..1, ((x : ℂ) ^ (z - 1) - 1) / (1 - (x : ℂ)) :=
    tendsto_nhds_unique hleft hright
  have hneg : (∫ x : ℝ in (0 : ℝ)..1, ((x : ℂ) ^ (z - 1) - 1) / (1 - (x : ℂ)))
      = -∫ x : ℝ in (0 : ℝ)..1, (1 - (x : ℂ) ^ (z - 1)) / (1 - (x : ℂ)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr ?_
    intro x _
    ring
  rw [hneg] at heq
  have h3 : Complex.digamma z =
      (∫ x : ℝ in (0 : ℝ)..1, (1 - (x : ℂ) ^ (z - 1)) / (1 - (x : ℂ))) - (γ : ℂ) := by
    have h2 := congrArg Neg.neg heq
    simp only [neg_sub, neg_neg] at h2
    rw [← h2]
    ring
  rw [h3]
  ring

/-- Real part of a complex power of a positive real number. -/
lemma re_cpow_ofReal {w : ℂ} {s : ℝ} (hs : 0 < s) :
    ((s : ℂ) ^ w).re = s ^ w.re * Real.cos (w.im * Real.log s) := by
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hlog : Complex.log (s : ℂ) = (Real.log s : ℂ) := (Complex.ofReal_log hs.le).symm
  rw [Complex.cpow_def_of_ne_zero hsc, hlog, Complex.exp_re]
  have h1 : ((Real.log s : ℂ) * w).re = Real.log s * w.re := by
    simp [Complex.mul_re]
  have h2 : ((Real.log s : ℂ) * w).im = Real.log s * w.im := by
    simp [Complex.mul_im]
  rw [h1, h2, Real.rpow_def_of_pos hs]
  congr 1
  ring

/-- Real part of `s^(z-1)` for `z = 1/4 + i t/2`. -/
lemma re_cpow_fourth (t s : ℝ) (hs : 0 < s) :
    ((s : ℂ) ^ ((1 / 4 : ℂ) + (t / 2 : ℂ) * Complex.I - 1)).re =
      s ^ (-3 / 4 : ℝ) * Real.cos ((t / 2) * Real.log s) := by
  have h := re_cpow_ofReal (w := (1 / 4 : ℂ) + (t / 2 : ℂ) * Complex.I - 1) hs
  convert h using 2
  · norm_num [Complex.sub_re, Complex.add_re]
  · simp [Complex.sub_im, Complex.add_im]

/-- Interval integrability of the Gauss integrand `(1 - x^(z-1))/(1-x)` on `(0,1)`
for `Re z > 0`. -/
lemma intervalIntegrable_gaussIntegrand {z : ℂ} (hz : 0 < z.re) :
    IntervalIntegrable (fun s : ℝ => (1 - (s : ℂ) ^ (z - 1)) / (1 - (s : ℂ))) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hbound := integrableOn_bound hz
  have hmeas : AEStronglyMeasurable (fun s : ℝ => (1 - (s : ℂ) ^ (z - 1)) / (1 - (s : ℂ)))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    have h1 : ContinuousAt (fun y : ℝ => (y : ℂ) ^ (z - 1)) x :=
      Complex.continuousAt_ofReal_cpow_const x (z - 1) (Or.inr (ne_of_gt hx0))
    have h2 : ContinuousAt (fun y : ℝ => (1 : ℂ) - (y : ℂ)) x := by fun_prop
    have hden : (1 : ℂ) - (x : ℂ) ≠ 0 := by
      have : (1 : ℝ) - x ≠ 0 := ne_of_gt (by linarith)
      exact_mod_cast this
    exact ((continuousAt_const.sub h1).div h2 hden).continuousWithinAt
  refine hbound.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have h := norm_integrand_le (z := z) (ε := 0) hx.1 hx.2 le_rfl (by norm_num)
  have hx1c : (1 : ℂ) - (x : ℂ) ≠ 0 := by
    have : (1 : ℝ) - x ≠ 0 := ne_of_gt (by linarith [hx.2])
    exact_mod_cast this
  have heq : (1 - (x : ℂ) ^ (z - 1)) / (1 - (x : ℂ)) =
      -(((x : ℂ) ^ (z - 1) - 1) * (1 - (x : ℂ)) ^ (-1 : ℂ)) := by
    rw [Complex.cpow_neg_one]
    field_simp [hx1c]
    ring
  rw [heq, norm_neg]
  simpa using h

/-- Real part of the Gauss integrand at `z = 1/4 + i t/2`, on `(0,1)`. -/
lemma re_gaussIntegrand_eq {t s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ((1 - (s : ℂ) ^ ((1 / 4 : ℂ) + (t / 2 : ℂ) * Complex.I - 1)) / (1 - (s : ℂ))).re =
      (1 - s ^ (-3 / 4 : ℝ) * Real.cos ((t / 2) * Real.log s)) / (1 - s) := by
  have hbase : (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) := by push_cast; ring
  rw [hbase, Complex.div_ofReal_re]
  rw [Complex.sub_re, Complex.one_re]
  rw [re_cpow_fourth t s hs0]

/-- Change of variables `s = exp (-2 x)` from `(0,1)` to `(0,∞)`. -/
lemma integral_Ioo_zero_one_eq_Ioi (G : ℝ → ℝ) :
    ∫ s : ℝ in Set.Ioo (0 : ℝ) 1, G s =
      ∫ x : ℝ in Set.Ioi (0 : ℝ), (2 * Real.exp (-2 * x)) * G (Real.exp (-2 * x)) := by
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ => Real.exp (-2 * x)) (-2 * Real.exp (-2 * x)) (Set.Ioi 0) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => -2 * y) (-2) x := by
      simpa using ((hasDerivAt_id x).const_mul (-2 : ℝ))
    have h2 := h1.exp
    have h2' : HasDerivAt (fun y : ℝ => Real.exp (-2 * y)) (-2 * Real.exp (-2 * x)) x := by
      convert h2 using 1
      ring
    exact h2'.hasDerivWithinAt
  have hinj : Set.InjOn (fun x : ℝ => Real.exp (-2 * x)) (Set.Ioi 0) := by
    intro x _ y _ hxy
    have := Real.exp_injective hxy
    linarith
  have himage : (fun x : ℝ => Real.exp (-2 * x)) '' (Set.Ioi (0 : ℝ)) = Set.Ioo (0 : ℝ) 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨Real.exp_pos _, ?_⟩
      rw [Real.exp_lt_one_iff]
      have : 0 < x := hx
      linarith
    · intro hy
      refine ⟨-Real.log y / 2, ?_, ?_⟩
      · have hylog : Real.log y < 0 := Real.log_neg hy.1 hy.2
        show 0 < -Real.log y / 2
        linarith
      · show Real.exp (-2 * (-Real.log y / 2)) = y
        rw [show -2 * (-Real.log y / 2) = Real.log y by ring, Real.exp_log hy.1]
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.Ioi (0 : ℝ)) (f := fun x : ℝ => Real.exp (-2 * x))
    (f' := fun x : ℝ => -2 * Real.exp (-2 * x)) (g := G)
    measurableSet_Ioi hderiv hinj
  rw [himage] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro x _
  have habs : |(-2 : ℝ) * Real.exp (-2 * x)| = 2 * Real.exp (-2 * x) := by
    rw [abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0), abs_of_pos (Real.exp_pos _)]
    norm_num
  simp only [habs, smul_eq_mul]

/-- **Real form of Gauss's digamma representation** at `z = 1/4 + i t/2`. -/
theorem gaussDigamma_real (t : ℝ) :
    (Complex.digamma (1 / 4 + (t / 2 : ℂ) * Complex.I)).re =
      -(γ : ℝ) + ∫ x : ℝ in Set.Ioi (0 : ℝ),
        2 * (Real.exp (-2 * x) - Real.exp (-x / 2) * Real.cos (t * x)) /
          (1 - Real.exp (-2 * x)) := by
  set z : ℂ := 1 / 4 + (t / 2 : ℂ) * Complex.I with hzdef
  have hz : 0 < z.re := by
    rw [hzdef]
    simp [Complex.add_re, Complex.mul_re]
  have hcomplex := gauss_digamma_complex hz
  have hre : (Complex.digamma z).re =
      -(γ : ℝ) + (∫ s : ℝ in (0 : ℝ)..1, (1 - (s : ℂ) ^ (z - 1)) / (1 - (s : ℂ))).re := by
    have := congrArg Complex.re hcomplex
    simpa [Complex.add_re, Complex.neg_re, Complex.ofReal_re] using this
  have hint : IntervalIntegrable (fun s : ℝ => (1 - (s : ℂ) ^ (z - 1)) / (1 - (s : ℂ)))
      volume 0 1 := intervalIntegrable_gaussIntegrand hz
  have hre_int : (∫ s : ℝ in (0 : ℝ)..1, (1 - (s : ℂ) ^ (z - 1)) / (1 - (s : ℂ))).re =
      ∫ s : ℝ in (0 : ℝ)..1,
        (1 - s ^ (-3 / 4 : ℝ) * Real.cos ((t / 2) * Real.log s)) / (1 - s) := by
    change Complex.reCLM (∫ s : ℝ in (0 : ℝ)..1,
      (1 - (s : ℂ) ^ (z - 1)) / (1 - (s : ℂ))) = _
    rw [← Complex.reCLM.intervalIntegral_comp_comm hint]
    simp only [Complex.reCLM_apply]
    refine intervalIntegral.integral_congr_ae (μ := volume) ?_
    rw [← ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs0 : 0 < s := hs.1
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · subst h1
      simp
    · have hzsub : z - 1 = (1 / 4 : ℂ) + (t / 2 : ℂ) * Complex.I - 1 := by rw [hzdef]
      rw [hzsub]
      exact re_gaussIntegrand_eq (t := t) hs0 h1
  have hIoo : (∫ s : ℝ in (0 : ℝ)..1,
        (1 - s ^ (-3 / 4 : ℝ) * Real.cos ((t / 2) * Real.log s)) / (1 - s)) =
      ∫ s : ℝ in Set.Ioo (0 : ℝ) 1,
        (1 - s ^ (-3 / 4 : ℝ) * Real.cos ((t / 2) * Real.log s)) / (1 - s) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_Ioc_eq_integral_Ioo
  have hsub := integral_Ioo_zero_one_eq_Ioi
    (fun s : ℝ => (1 - s ^ (-3 / 4 : ℝ) * Real.cos ((t / 2) * Real.log s)) / (1 - s))
  have harchK : ∀ x ∈ Set.Ioi (0 : ℝ),
      (2 * Real.exp (-2 * x)) *
          ((1 - (Real.exp (-2 * x)) ^ (-3 / 4 : ℝ) *
              Real.cos ((t / 2) * Real.log (Real.exp (-2 * x)))) /
            (1 - Real.exp (-2 * x)))
      = 2 * (Real.exp (-2 * x) - Real.exp (-x / 2) * Real.cos (t * x)) /
          (1 - Real.exp (-2 * x)) := by
    intro x hx
    have hx0 : 0 < x := hx
    have hlog : Real.log (Real.exp (-2 * x)) = -2 * x := Real.log_exp _
    have hpow : (Real.exp (-2 * x)) ^ (-3 / 4 : ℝ) = Real.exp (3 * x / 2) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), hlog]
      congr 1
      ring
    have hcos : Real.cos ((t / 2) * Real.log (Real.exp (-2 * x))) = Real.cos (t * x) := by
      rw [hlog]
      have harg : (t / 2) * (-2 * x) = -(t * x) := by ring
      rw [harg, Real.cos_neg]
    have hexp : Real.exp (-2 * x) * Real.exp (3 * x / 2) = Real.exp (-x / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hpow, hcos]
    have hident : Real.exp (-2 * x) * (1 - Real.exp (3 * x / 2) * Real.cos (t * x)) =
        Real.exp (-2 * x) - Real.exp (-x / 2) * Real.cos (t * x) := by
      calc
        Real.exp (-2 * x) * (1 - Real.exp (3 * x / 2) * Real.cos (t * x))
            = Real.exp (-2 * x) - (Real.exp (-2 * x) * Real.exp (3 * x / 2)) *
                Real.cos (t * x) := by ring
        _ = Real.exp (-2 * x) - Real.exp (-x / 2) * Real.cos (t * x) := by rw [hexp]
    calc
      2 * Real.exp (-2 * x) *
            ((1 - Real.exp (3 * x / 2) * Real.cos (t * x)) / (1 - Real.exp (-2 * x)))
          = 2 * (Real.exp (-2 * x) *
              (1 - Real.exp (3 * x / 2) * Real.cos (t * x))) / (1 - Real.exp (-2 * x)) := by
            ring
      _ = 2 * (Real.exp (-2 * x) - Real.exp (-x / 2) * Real.cos (t * x)) /
            (1 - Real.exp (-2 * x)) := by rw [hident]
  rw [hre, hre_int, hIoo, hsub]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi harchK

end

end GaussBeta
