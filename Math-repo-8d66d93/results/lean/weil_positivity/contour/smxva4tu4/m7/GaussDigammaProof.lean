import Mathlib

open Complex Filter Set MeasureTheory intervalIntegral Topology
open scoped ComplexConjugate Real

namespace GaussProof

noncomputable section

local notation "γ" => Real.eulerMascheroniConstant

/-- As `t → 0⁺` (real), `Γ(t) - 1/t → -γ`. -/
lemma tendsto_Gamma_sub_inv :
    Tendsto (fun t : ℝ => Gamma (t : ℂ) - ((t : ℂ)⁻¹)) (𝓝[>] (0 : ℝ))
      (𝓝 (-(γ : ℂ))) := by
  have hlin : HasDerivAt (fun w : ℂ => w + 1) 1 (0 : ℂ) := by
    simpa using (hasDerivAt_id (0 : ℂ)).add_const (1 : ℂ)
  have h3 : HasDerivAt (fun w : ℂ => Gamma (w + 1)) (-(γ : ℂ)) (0 : ℂ) := by
    have h := Complex.hasDerivAt_Gamma_one.comp_of_eq 0 hlin (by norm_num : (1 : ℂ) = (0 : ℂ) + 1)
    simpa [Function.comp_def] using h
  have hderiv : HasDerivAt (fun t : ℝ => Gamma (((t + (1 : ℝ) : ℝ)) : ℂ)) (-(γ : ℂ)) 0 := by
    have h := h3.comp_ofReal (z := (0 : ℝ))
    simpa [Function.comp_def] using h
  have hslope := hderiv.tendsto_slope_zero_right
  have hlim : Tendsto (fun t : ℝ => ((t : ℂ)⁻¹) * (Gamma (((1 : ℝ) + t : ℝ) : ℂ) - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(γ : ℂ))) := by
    refine hslope.congr' ?_
    filter_upwards with t
    simp only [Complex.real_smul, Complex.ofReal_inv]
    have e1 : ((0 : ℝ) + t + 1 : ℝ) = 1 + t := by ring
    have e2 : ((0 : ℝ) + 1 : ℝ) = 1 := by norm_num
    rw [e1, e2]
    simp only [Complex.ofReal_one, Complex.Gamma_one]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht
  have h1 : Gamma ((t : ℂ) + 1) = (t : ℂ) * Gamma (t : ℂ) := Gamma_add_one (t : ℂ) ht0
  have h2 : ((t : ℂ) + 1) = (((1 : ℝ) + t : ℝ) : ℂ) := by push_cast; ring
  have hΓt : Gamma (t : ℂ) = Gamma (((1 : ℝ) + t : ℝ) : ℂ) / (t : ℂ) := by
    rw [← h2, h1]
    field_simp [ht0]
  rw [hΓt, div_eq_inv_mul]
  ring

/-- Slope limit of `t ↦ Γ(s)/Γ(s+t)` at `0⁺` equals `-ψ(s)`. -/
lemma tendsto_Gamma_div_shift_slope {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun t : ℝ => (Gamma s / Gamma (s + (t : ℂ)) - 1) / (t : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(digamma s))) := by
  have hsne : ∀ m : ℕ, s ≠ -(m : ℂ) := by
    intro m hm
    have h := congrArg Complex.re hm
    simp only [Complex.neg_re, Complex.natCast_re] at h
    have : (m : ℝ) ≥ 0 := Nat.cast_nonneg m
    linarith
  have hGs : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos hs
  have hdiff : DifferentiableAt ℂ Gamma s := differentiableAt_Gamma s hsne
  have hlin : HasDerivAt (fun w : ℂ => s + w) 1 (0 : ℂ) := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_add s
  have hshift : HasDerivAt (fun w : ℂ => Gamma (s + w)) (deriv Gamma s) (0 : ℂ) := by
    have h := hdiff.hasDerivAt.comp_of_eq 0 hlin (by simp : s = s + 0)
    simpa [Function.comp_def] using h
  have hgs0 : Gamma (s + (0 : ℂ)) ≠ 0 := by simpa using hGs
  have hinv := (hasDerivAt_inv (x := Gamma (s + (0 : ℂ))) hgs0).comp 0 hshift
  have hmul := hinv.const_mul (Gamma s)
  have hreal := hmul.comp_ofReal (z := (0 : ℝ))
  have hslope := hreal.tendsto_slope_zero_right
  have hval : Gamma s * (-((Gamma (s + (0 : ℂ))) ^ 2)⁻¹ * deriv Gamma s) = -(digamma s) := by
    rw [show s + (0 : ℂ) = s by simp, digamma_def, logDeriv_apply]
    field_simp [hGs]
  rw [hval] at hslope
  refine hslope.congr' ?_
  filter_upwards with t
  simp only [Complex.real_smul, Complex.ofReal_inv, Function.comp_apply, Complex.ofReal_zero,
    zero_add, add_zero, Complex.ofReal_add]
  rw [div_eq_mul_inv]
  ring_nf
  simp [hGs]
  ring

/-- Integrability on `(0,1)` of the limiting derivative-type bound. -/
lemma integrableOn_norm_cpow_sub_one_div (s : ℂ) (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => ‖(x : ℂ) ^ (s - 1) - 1‖ / (1 - x)) (Ioo (0 : ℝ) 1) := by
  by_cases hs1 : s = 1
  · subst hs1
    have hzero : (fun x : ℝ => ‖(x : ℂ) ^ ((1 : ℂ) - 1) - 1‖ / (1 - x)) = fun _ => 0 := by
      funext x
      simp
    rw [hzero]
    exact integrableOn_zero
  · set σ : ℝ := s.re with hσdef
    have hσ : σ = s.re := rfl
    have hσpos : 0 < σ := hs
    let M : ℝ := max 1 ((1 / 2 : ℝ) ^ (σ - 2))
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let D : ℝ := ‖s - 1‖ * M
    have hDn : 0 ≤ D := mul_nonneg (norm_nonneg _) (le_of_lt hMpos)
    let C : ℝ := max 2 D
    have hC2 : 2 ≤ C := le_max_left _ _
    have hCD : D ≤ C := le_max_right _ _
    have hpow_int : IntegrableOn (fun x : ℝ => x ^ (σ - 1)) (Ioo (0 : ℝ) 1) := by
      rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
      linarith
    have hone_int : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (0 : ℝ) 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact intervalIntegrable_const
    have hsum_int : IntegrableOn (fun x : ℝ => x ^ (σ - 1) + 1) (Ioo (0 : ℝ) 1) := by
      exact hpow_int.add hone_int
    have hbound : ∀ x ∈ Ioo (0 : ℝ) 1,
        ‖(x : ℂ) ^ (s - 1) - 1‖ / (1 - x) ≤ C * (x ^ (σ - 1) + 1) := by
      intro x hx
      have hx0 : 0 < x := hx.1
      have hx1 : x < 1 := hx.2
      have hden : 0 < 1 - x := by linarith
      have hxnn : 0 ≤ x ^ (σ - 1) + 1 := by
        have := Real.rpow_pos_of_pos hx0 (σ - 1)
        linarith
      rcases le_or_gt x (1 / 2) with hxhalf | hxhalf
      · have hnum : ‖(x : ℂ) ^ (s - 1) - 1‖ ≤ x ^ (σ - 1) + 1 := by
          calc ‖(x : ℂ) ^ (s - 1) - 1‖ ≤ ‖(x : ℂ) ^ (s - 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = x ^ (σ - 1) + 1 := by
              rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
              simp [hσ]
        have hquot : ‖(x : ℂ) ^ (s - 1) - 1‖ / (1 - x) ≤ 2 * (x ^ (σ - 1) + 1) := by
          rw [div_le_iff₀ hden]
          have hden2 : (1 / 2 : ℝ) ≤ 1 - x := by linarith
          nlinarith [hnum, hxnn, hden2]
        have := mul_le_mul_of_nonneg_right hC2 hxnn
        nlinarith [hquot, this]
      · have hxhalf' : (1 / 2 : ℝ) ≤ x := le_of_lt hxhalf
        let f : ℝ → ℂ := fun y => (y : ℂ) ^ (s - 1)
        have hr : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
        have hderiv : ∀ y ∈ Icc (1 / 2 : ℝ) 1, deriv f y = (s - 1) * (y : ℂ) ^ (s - 2) := by
          intro y hy
          have hy0 : y ≠ 0 := by linarith [hy.1]
          have h := (hasDerivAt_ofReal_cpow_const (x := y) hy0 hr).deriv
          convert h using 2
          ring
        have hdbound : ∀ y ∈ Icc (1 / 2 : ℝ) 1, ‖deriv f y‖ ≤ D := by
          intro y hy
          rw [hderiv y hy]
          have hy0 : 0 < y := by linarith [hy.1]
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
          have hre : (s - 2).re = σ - 2 := by simp [hσ]
          rw [hre]
          have hyM : y ^ (σ - 2) ≤ M := by
            by_cases hσ2 : 0 ≤ σ - 2
            · exact le_trans (Real.rpow_le_one hy0.le hy.2 hσ2) (le_max_left _ _)
            · push_neg at hσ2
              exact le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) hy.1 (le_of_lt hσ2))
                (le_max_right _ _)
          exact mul_le_mul le_rfl hyM (Real.rpow_nonneg hy0.le _) (norm_nonneg _)
        have hdiff : ∀ y ∈ Icc (1 / 2 : ℝ) 1, DifferentiableAt ℝ f y := by
          intro y hy
          have hy0 : y ≠ 0 := by linarith [hy.1]
          exact (hasDerivAt_ofReal_cpow_const (x := y) hy0 hr).differentiableAt
        have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
          (f := f) (s := Icc (1 / 2 : ℝ) 1) (x := x) (y := 1) (C := D)
          hdiff hdbound (convex_Icc (1 / 2 : ℝ) 1) ⟨hxhalf', le_of_lt hx1⟩ ⟨by norm_num, le_rfl⟩
        have hfx1 : f 1 = 1 := by simp [f]
        have hmvt' : ‖(x : ℂ) ^ (s - 1) - 1‖ ≤ D * (1 - x) := by
          rw [hfx1] at hmvt
          have hnorm : ‖(1 : ℂ) - f x‖ = ‖f x - 1‖ := norm_sub_rev _ _
          rw [hnorm] at hmvt
          have hsub : ‖f x - 1‖ = ‖(x : ℂ) ^ (s - 1) - 1‖ := rfl
          rw [hsub] at hmvt
          rw [Real.norm_eq_abs, abs_of_pos hden] at hmvt
          simpa using hmvt
        have hquot : ‖(x : ℂ) ^ (s - 1) - 1‖ / (1 - x) ≤ D := by
          rw [div_le_iff₀ hden]
          exact hmvt'
        have hge1 : 1 ≤ x ^ (σ - 1) + 1 := by
          have := Real.rpow_pos_of_pos hx0 (σ - 1)
          linarith
        calc ‖(x : ℂ) ^ (s - 1) - 1‖ / (1 - x) ≤ D := hquot
          _ ≤ C := hCD
          _ = C * 1 := (mul_one C).symm
          _ ≤ C * (x ^ (σ - 1) + 1) := mul_le_mul_of_nonneg_left hge1 (le_trans zero_le_two hC2)
    have hmeas : AEStronglyMeasurable
        (fun x : ℝ => ‖(x : ℂ) ^ (s - 1) - 1‖ / (1 - x)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      have h1 : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (s - 1)) (Ioo (0 : ℝ) 1) := by
        intro x hx
        exact (Complex.continuousAt_ofReal_cpow_const x (s - 1) (Or.inr (ne_of_gt hx.1))).continuousWithinAt
      have h2 : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (s - 1) - 1) (Ioo (0 : ℝ) 1) :=
        h1.sub continuousOn_const
      have h3 : ContinuousOn (fun x : ℝ => ‖(x : ℂ) ^ (s - 1) - 1‖) (Ioo (0 : ℝ) 1) := h2.norm
      have h4 : ContinuousOn (fun x : ℝ => 1 - x) (Ioo (0 : ℝ) 1) := by fun_prop
      exact h3.div h4 (fun x hx => ne_of_gt (by linarith [hx.2] : 0 < 1 - x))
    refine Integrable.mono' (hsum_int.const_mul C) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (le_of_lt (by linarith [hx.2] : 0 < 1 - x)))]
    exact hbound x hx


/-- The Beta integral minus `1/t` equals an integral over `(0,1)`. -/
lemma betaIntegral_sub_inv_eq_integral {s : ℂ} (hs : 0 < s.re) {t : ℝ} (ht : 0 < t) :
    betaIntegral s (t : ℂ) - (t : ℂ)⁻¹
      = ∫ x in (0 : ℝ)..1, ((x : ℂ) ^ (s - 1) - 1) * (1 - (x : ℂ)) ^ ((t : ℂ) - 1) := by
  have htC : 0 < (t : ℂ).re := by simpa using ht
  have h1 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ ((t : ℂ) - 1)) volume 0 1 :=
    betaIntegral_convergent hs htC
  have h2 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ ((1 : ℂ) - 1) * (1 - (x : ℂ)) ^ ((t : ℂ) - 1)) volume 0 1 :=
    betaIntegral_convergent (by simp : 0 < ((1 : ℂ)).re) htC
  have hbeta1 : betaIntegral (1 : ℂ) (t : ℂ) = (t : ℂ)⁻¹ := by
    rw [betaIntegral_symm, betaIntegral_eval_one_right htC, one_div]
  rw [← hbeta1]
  simp only [betaIntegral]
  rw [← intervalIntegral.integral_sub h1 h2]
  apply intervalIntegral.integral_congr
  intro x hx
  simp
  ring

/-- Dominated convergence: as `t → 0⁺`, the Beta-type integrand tends to the `1/(1-x)` integrand. -/
lemma tendsto_integral_cpow_sub_one {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun t : ℝ => ∫ x in (0 : ℝ)..1,
        ((x : ℂ) ^ (s - 1) - 1) * (1 - (x : ℂ)) ^ ((t : ℂ) - 1))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in (0 : ℝ)..1, ((x : ℂ) ^ (s - 1) - 1) / (1 - (x : ℂ)))) := by
  let F : ℝ → ℝ → ℂ := fun t x => ((x : ℂ) ^ (s - 1) - 1) * (1 - (x : ℂ)) ^ ((t : ℂ) - 1)
  let f : ℝ → ℂ := fun x => ((x : ℂ) ^ (s - 1) - 1) / (1 - (x : ℂ))
  let bound : ℝ → ℝ := fun x => ‖(x : ℂ) ^ (s - 1) - 1‖ / (1 - x)
  have hconv : ∀ t : ℝ, (∫ x in (0 : ℝ)..1, F t x) = ∫ x in Ioo (0 : ℝ) 1, F t x := by
    intro t
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
  have hconv' : (∫ x in (0 : ℝ)..1, f x) = ∫ x in Ioo (0 : ℝ) 1, f x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
  change Tendsto (fun t : ℝ => ∫ x in (0 : ℝ)..1, F t x) (𝓝[>] (0 : ℝ))
    (𝓝 (∫ x in (0 : ℝ)..1, f x))
  rw [funext hconv, hconv']
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (bound := bound) ?_ ?_ ?_ ?_
  · filter_upwards with t
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    intro x hx
    have hc1 : ContinuousAt (fun y : ℝ => (y : ℂ) ^ (s - 1)) x :=
      Complex.continuousAt_ofReal_cpow_const x (s - 1) (Or.inr (ne_of_gt hx.1))
    have hc1' : ContinuousAt (fun y : ℝ => (y : ℂ) ^ (s - 1) - 1) x := hc1.sub continuousAt_const
    have hc2 : ContinuousAt (fun y : ℝ => (1 - (y : ℂ)) ^ ((t : ℂ) - 1)) x := by
      have hbase : ContinuousAt (fun y : ℝ => 1 - y) x := by fun_prop
      have h := (Complex.continuousAt_ofReal_cpow_const (1 - x) ((t : ℂ) - 1)
        (Or.inr (by linarith [hx.2] : (1 : ℝ) - x ≠ 0))).comp hbase
      convert h using 1
      ext y
      simp only [Function.comp_apply, Pi.sub_apply]
      push_cast
      ring
    exact (hc1'.mul hc2).continuousWithinAt
  · filter_upwards [Ioo_mem_nhdsGT (a := (1 : ℝ)) (b := 0) (by norm_num)] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have hnorm1 : ‖(1 - (x : ℂ)) ^ ((t : ℂ) - 1)‖ ≤ (1 - x)⁻¹ := by
      have hcast : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
      rw [hcast]
      have hpos : 0 < 1 - x := by linarith
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      have hre : ((t : ℂ) - 1).re = t - 1 := by simp
      rw [hre]
      have hle : (1 - x) ^ (t - 1) ≤ (1 - x) ^ (-1 : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_ge hpos (by linarith) ?_
        linarith
      simpa [Real.rpow_neg_one] using hle
    have hnorm : ‖F t x‖ ≤ bound x := by
      simp only [F, bound, norm_mul]
      calc ‖(x : ℂ) ^ (s - 1) - 1‖ * ‖(1 - (x : ℂ)) ^ ((t : ℂ) - 1)‖
          ≤ ‖(x : ℂ) ^ (s - 1) - 1‖ * (1 - x)⁻¹ :=
            mul_le_mul_of_nonneg_left hnorm1 (norm_nonneg _)
        _ = ‖(x : ℂ) ^ (s - 1) - 1‖ / (1 - x) := by rw [div_eq_mul_inv]
    exact hnorm
  · exact integrableOn_norm_cpow_sub_one_div s hs
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    have hpos : 0 < 1 - x := by linarith
    have hreal : Tendsto (fun t : ℝ => (1 - x) ^ (t - 1)) (𝓝[>] (0 : ℝ)) (𝓝 ((1 - x)⁻¹)) := by
      have hlin : Tendsto (fun t : ℝ => (t - 1) * Real.log (1 - x)) (𝓝[>] (0 : ℝ))
          (𝓝 ((-1) * Real.log (1 - x))) := by
        have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        have h := (ht.sub_const (1 : ℝ)).mul_const (Real.log (1 - x))
        simpa using h
      have hexp : Tendsto (fun t : ℝ => Real.exp ((t - 1) * Real.log (1 - x)))
          (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp ((-1) * Real.log (1 - x)))) :=
        (Real.continuous_exp.tendsto _).comp hlin
      have hgoal : Real.exp ((-1) * Real.log (1 - x)) = (1 - x)⁻¹ := by
        rw [show (-1 : ℝ) * Real.log (1 - x) = - Real.log (1 - x) by ring, Real.exp_neg,
          Real.exp_log hpos]
      rw [← hgoal]
      refine hexp.congr' ?_
      filter_upwards with t
      rw [Real.rpow_def_of_pos hpos, mul_comm]
    have hrealC : Tendsto (fun t : ℝ => (((1 - x) ^ (t - 1) : ℝ) : ℂ)) (𝓝[>] (0 : ℝ))
        (𝓝 (((1 - x)⁻¹ : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hreal
    have hpow : Tendsto (fun t : ℝ => (1 - (x : ℂ)) ^ ((t : ℂ) - 1)) (𝓝[>] (0 : ℝ))
        (𝓝 ((1 - (x : ℂ))⁻¹)) := by
      have hcast : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
      have hlimval : (((1 - x)⁻¹ : ℝ) : ℂ) = (1 - (x : ℂ))⁻¹ := by
        rw [hcast, Complex.ofReal_inv]
      rw [← hlimval]
      refine hrealC.congr' ?_
      filter_upwards with t
      rw [hcast]
      have hexp : ((t : ℂ) - 1) = ((t - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hexp, ← Complex.ofReal_cpow (le_of_lt hpos)]
    have hconst : Tendsto (fun _ : ℝ => ((x : ℂ) ^ (s - 1) - 1)) (𝓝[>] (0 : ℝ))
        (𝓝 ((x : ℂ) ^ (s - 1) - 1)) := tendsto_const_nhds
    have hmul := hconst.mul hpow
    rw [show f x = ((x : ℂ) ^ (s - 1) - 1) * (1 - (x : ℂ))⁻¹ from by
      simp [f, div_eq_mul_inv]]
    simpa [F] using hmul


/-- Limit of `betaIntegral s t - 1/t` as `t → 0⁺` is `-ψ(s) - γ`. -/
lemma tendsto_betaIntegral_sub_inv {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun t : ℝ => betaIntegral s (t : ℂ) - (t : ℂ)⁻¹) (𝓝[>] (0 : ℝ))
      (𝓝 (-(digamma s) - (γ : ℂ))) := by
  -- First compute from the Gamma expansion and the slope at zero
  have hA : Tendsto (fun t : ℝ => Gamma s / Gamma (s + (t : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hslope := tendsto_Gamma_div_shift_slope hs
    have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using h
    have hprod : Tendsto (fun t : ℝ => (t : ℂ) * ((Gamma s / Gamma (s + (t : ℂ)) - 1) / (t : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 * -(digamma s))) := ht.mul hslope
    have hprod' : Tendsto (fun t : ℝ => (t : ℂ) * ((Gamma s / Gamma (s + (t : ℂ)) - 1) / (t : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa using hprod
    have hsum : Tendsto (fun t : ℝ => 1 + (t : ℂ) * ((Gamma s / Gamma (s + (t : ℂ)) - 1) / (t : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 + 0)) := tendsto_const_nhds.add hprod'
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht0
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht0
    field_simp [htC]
    ring
  have hlim1 : Tendsto (fun t : ℝ => betaIntegral s (t : ℂ) - (t : ℂ)⁻¹) (𝓝[>] (0 : ℝ))
      (𝓝 (-(digamma s) - (γ : ℂ))) := by
    have h1 := tendsto_Gamma_sub_inv
    have h2 := tendsto_Gamma_div_shift_slope hs
    have hsum := (h1.mul hA).add h2
    have hval : (-(γ : ℂ)) * 1 + (-(digamma s)) = -(digamma s) - (γ : ℂ) := by ring
    rw [hval] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht0
    have htC : 0 < (t : ℂ).re := by simpa using ht0
    have htne : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht0
    have hbeta : betaIntegral s (t : ℂ) = Gamma s * Gamma (t : ℂ) / Gamma (s + (t : ℂ)) :=
      betaIntegral_eq_Gamma_mul_div s (t : ℂ) hs htC
    rw [hbeta]
    field_simp [htne]
    ring
  -- Second, from dominated convergence
  have hlim2 : Tendsto (fun t : ℝ => betaIntegral s (t : ℂ) - (t : ℂ)⁻¹) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in (0 : ℝ)..1, ((x : ℂ) ^ (s - 1) - 1) / (1 - (x : ℂ)))) := by
    have hint := tendsto_integral_cpow_sub_one hs
    refine hint.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht0
    exact (betaIntegral_sub_inv_eq_integral hs ht0).symm
  exact tendsto_nhds_unique hlim1 hlim2 |>.symm ▸ hlim1

/-- Complex Gauss representation for `Re s > 0`. -/
theorem digamma_eq_integral {s : ℂ} (hs : 0 < s.re) :
    digamma s = -(γ : ℂ) + ∫ x in (0 : ℝ)..1, (1 - (x : ℂ) ^ (s - 1)) / (1 - (x : ℂ)) := by
  have hlim1 := tendsto_betaIntegral_sub_inv hs
  have hlim2 : Tendsto (fun t : ℝ => betaIntegral s (t : ℂ) - (t : ℂ)⁻¹) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in (0 : ℝ)..1, ((x : ℂ) ^ (s - 1) - 1) / (1 - (x : ℂ)))) := by
    have hint := tendsto_integral_cpow_sub_one hs
    refine hint.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht0
    exact (betaIntegral_sub_inv_eq_integral hs ht0).symm
  have hEq : -(digamma s) - (γ : ℂ)
      = ∫ x in (0 : ℝ)..1, ((x : ℂ) ^ (s - 1) - 1) / (1 - (x : ℂ)) :=
    tendsto_nhds_unique hlim1 hlim2
  have hneg : (∫ x in (0 : ℝ)..1, (1 - (x : ℂ) ^ (s - 1)) / (1 - (x : ℂ)))
      = - ∫ x in (0 : ℝ)..1, ((x : ℂ) ^ (s - 1) - 1) / (1 - (x : ℂ)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    ring
  rw [hneg, ← hEq]
  ring


/-- Integrability of the Gauss integrand `(1 - x^{s-1})/(1-x)` on `(0,1)`. -/
lemma integrableOn_one_sub_cpow_div (s : ℂ) (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => (1 - (x : ℂ) ^ (s - 1)) / (1 - (x : ℂ))) (Ioo (0 : ℝ) 1) := by
  have hg := integrableOn_norm_cpow_sub_one_div s hs
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => (1 - (x : ℂ) ^ (s - 1)) / (1 - (x : ℂ)))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    intro x hx
    have hc1 : ContinuousAt (fun y : ℝ => (y : ℂ) ^ (s - 1)) x :=
      Complex.continuousAt_ofReal_cpow_const x (s - 1) (Or.inr (ne_of_gt hx.1))
    have hc2 : ContinuousAt (fun y : ℝ => 1 - (y : ℂ)) x := by fun_prop
    have hne : (1 - (x : ℂ)) ≠ 0 := by
      have hcast : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
      rw [hcast]
      exact_mod_cast (by linarith [hx.2] : (1 : ℝ) - x ≠ 0)
    exact ((continuousAt_const.sub hc1).div hc2 hne).continuousWithinAt
  refine Integrable.mono' hg hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hpos : 0 < 1 - x := by linarith [hx.2]
  have hcast : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
  rw [norm_div, hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, norm_sub_rev]

/-- Real-part form of the complex Gauss representation. -/
lemma digamma_re_eq_integral {s : ℂ} (hs : 0 < s.re) :
    (digamma s).re =
      -(γ) + ∫ x in Ioo (0 : ℝ) 1,
        (1 - x ^ (s.re - 1) * Real.cos (s.im * Real.log x)) / (1 - x) := by
  have hf_int := integrableOn_one_sub_cpow_div s hs
  have hconv : (∫ x in (0 : ℝ)..1, (1 - (x : ℂ) ^ (s - 1)) / (1 - (x : ℂ)))
      = ∫ x in Ioo (0 : ℝ) 1, (1 - (x : ℂ) ^ (s - 1)) / (1 - (x : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
  rw [digamma_eq_integral hs, hconv]
  have hre_int : (∫ x in Ioo (0 : ℝ) 1, (1 - (x : ℂ) ^ (s - 1)) / (1 - (x : ℂ))).re
      = ∫ x in Ioo (0 : ℝ) 1, ((1 - (x : ℂ) ^ (s - 1)) / (1 - (x : ℂ))).re := by
    have h := Complex.reCLM.integral_comp_comm (μ := volume.restrict (Ioo (0 : ℝ) 1)) hf_int
    simpa using h.symm
  rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re, hre_int]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have hx0 : 0 < x := hx.1
  have hlog : Complex.log (x : ℂ) = ((Real.log x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log (le_of_lt hx0)]
  have hcpow : (x : ℂ) ^ (s - 1) =
      ((x ^ (s.re - 1) * Real.cos (s.im * Real.log x) : ℝ) : ℂ) +
        ((x ^ (s.re - 1) * Real.sin (s.im * Real.log x) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ne_of_gt hx0), hlog]
    have hsplit : ((Real.log x : ℝ) : ℂ) * (s - 1) =
        ((Real.log x * (s.re - 1) : ℝ) : ℂ) + ((Real.log x * s.im : ℝ) : ℂ) * Complex.I := by
      have hsre : s = ((s.re : ℝ) : ℂ) + ((s.im : ℝ) : ℂ) * Complex.I := (Complex.re_add_im s).symm
      conv_lhs => rw [hsre]
      push_cast
      ring
    rw [hsplit, Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [← Real.rpow_def_of_pos hx0 (s.re - 1)]
    push_cast
    ring
  have hre_cpow : ((x : ℂ) ^ (s - 1)).re = x ^ (s.re - 1) * Real.cos (s.im * Real.log x) := by
    rw [hcpow]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, add_zero]
    ring
  have hden : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
  change ((1 - (x : ℂ) ^ (s - 1)) / (1 - (x : ℂ))).re =
    (1 - x ^ (s.re - 1) * Real.cos (s.im * Real.log x)) / (1 - x)
  rw [hden, Complex.div_ofReal_re, Complex.sub_re, Complex.one_re, hre_cpow]


/-- The archimedean kernel of (4.5). -/
noncomputable def archK (t x : ℝ) : ℝ :=
  2 * (Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)) / (1 - Real.exp (-2*x))

/-- Change of variables `x = exp (-2u)` identifies the `(0,1)`-integral with the
archimedean integral over `(0,∞)`. -/
lemma integral_one_sub_cpow_eq_archK (t : ℝ) :
    (∫ x in Ioo (0 : ℝ) 1,
        (1 - x ^ (-3/4 : ℝ) * Real.cos ((t / 2) * Real.log x)) / (1 - x))
      = ∫ u in Ioi (0 : ℝ), archK t u := by
  let g : ℝ → ℝ := fun x =>
    (1 - x ^ (-3/4 : ℝ) * Real.cos ((t / 2) * Real.log x)) / (1 - x)
  let f : ℝ → ℝ := fun u => Real.exp (-2 * u)
  let f' : ℝ → ℝ := fun u => -2 * Real.exp (-2 * u)
  have himage : f '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨Real.exp_pos _, ?_⟩
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith [mem_Ioi.mp hu])
    · intro hx
      refine ⟨-(Real.log x) / 2, ?_, ?_⟩
      · show (0 : ℝ) < -(Real.log x) / 2
        have := Real.log_neg hx.1 hx.2
        linarith
      · simp only [f]
        rw [show -2 * (-(Real.log x) / 2) = Real.log x by ring, Real.exp_log hx.1]
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt f (f' u) (Ioi (0 : ℝ)) u := by
    intro u hu
    have hlin : HasDerivAt (fun y : ℝ => -2 * y) (-2) u := by
      simpa using (hasDerivAt_id u).const_mul (-2)
    have hexp := hlin.exp
    simpa [f, f', mul_comm] using hexp.hasDerivWithinAt
  have hinj : Set.InjOn f (Ioi (0 : ℝ)) := by
    intro u hu v hv huv
    have h := Real.exp_injective huv
    linarith
  have hchange := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Ioi (0 : ℝ)) (f := f) (f' := f') measurableSet_Ioi hderiv hinj g
  rw [himage] at hchange
  rw [show (fun x : ℝ => (1 - x ^ (-3/4 : ℝ) * Real.cos ((t / 2) * Real.log x)) / (1 - x)) = g from rfl]
  rw [hchange]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu0 : 0 < u := hu
  have hexp_pos : 0 < Real.exp (-2 * u) := Real.exp_pos _
  have hlog : Real.log (Real.exp (-2 * u)) = -2 * u := Real.log_exp _
  have hrpow : (Real.exp (-2 * u)) ^ (-3/4 : ℝ) = Real.exp (3 * u / 2) := by
    rw [Real.rpow_def_of_pos hexp_pos, hlog]
    congr 1
    ring
  have hcos : Real.cos ((t / 2) * Real.log (Real.exp (-2 * u))) = Real.cos (t * u) := by
    rw [hlog, show (t / 2) * (-2 * u) = -(t * u) by ring, Real.cos_neg]
  have hg : g (f u) =
      (1 - Real.exp (3 * u / 2) * Real.cos (t * u)) / (1 - Real.exp (-2 * u)) := by
    simp only [g, f, hrpow, hcos]
  have habs : |f' u| = 2 * Real.exp (-2 * u) := by
    simp only [f', f]
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hexp_pos]
  have he : Real.exp (-2 * u) * Real.exp (3 * u / 2) = Real.exp (-u / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hden : 1 - Real.exp (-2 * u) ≠ 0 := by
    have hlt : Real.exp (-2 * u) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith)
    linarith
  change |f' u| • g (f u) = archK t u
  rw [habs, hg]
  simp only [smul_eq_mul]
  have harch : archK t u = 2 * (Real.exp (-2 * u) - Real.exp (-u / 2) * Real.cos (t * u)) /
      (1 - Real.exp (-2 * u)) := rfl
  have he' : Real.exp (-(2 * u)) * Real.exp (u * 3 / 2) = Real.exp (-(u / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hden' : 1 - Real.exp (-(2 * u)) ≠ 0 := by
    have hlt : Real.exp (-(2 * u)) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith)
    linarith
  rw [harch]
  field_simp [hden']
  linear_combination (-Real.cos (u * t)) * he'

/-- The Gauss digamma representation in real-part form along `Re s = 1/4`. -/
theorem digamma_re_eq_archK_integral (t : ℝ) :
    (Complex.digamma (1 / 4 + (t / 2 : ℂ) * Complex.I)).re =
      -(γ) + ∫ x in Ioi (0 : ℝ), archK t x := by
  have hs : 0 < ((1 / 4 + (t / 2 : ℂ) * Complex.I)).re := by simp
  have h := digamma_re_eq_integral (s := (1 / 4 + (t / 2 : ℂ) * Complex.I)) hs
  have hre : ((1 / 4 + (t / 2 : ℂ) * Complex.I)).re = 1 / 4 := by simp
  have him : ((1 / 4 + (t / 2 : ℂ) * Complex.I)).im = t / 2 := by simp
  rw [hre, him] at h
  have hpow : (1 / 4 - 1 : ℝ) = -3 / 4 := by norm_num
  rw [hpow] at h
  rw [h, integral_one_sub_cpow_eq_archK t]

/-- Gauss's digamma representation (4.5) in the exact form of `WeilArch.GaussDigamma`. -/
theorem gaussDigamma :
    ∀ t : ℝ, (Complex.digamma (1 / 4 + (t / 2 : ℂ) * Complex.I)).re =
      -Real.eulerMascheroniConstant + ∫ x in Ioi (0 : ℝ), archK t x :=
  fun t => digamma_re_eq_archK_integral t

end

end GaussProof

#print axioms GaussProof.digamma_eq_integral
#print axioms GaussProof.digamma_re_eq_archK_integral
#print axioms GaussProof.gaussDigamma
