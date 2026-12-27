import ZSBasic

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators ContDiff
open Classical

namespace WeilZeroSum

open WeilEF WeilContour WeilCritLineRe WeilZeroConv

/-! ## The relation between `ξ'/ξ` and `ζ'/ζ` on the strip `0 < Re s < 1` -/

/-- The logarithmic derivative relation `ξ'/ξ = 1/s + 1/(s-1) - (1/2) log π
+ (1/2) ψ(s/2) + ζ'/ζ` for `0 < Re s`, `s ≠ 1`, away from zeros of `ζ`. -/
lemma logDeriv_xi_eq_of_re_pos {s : ℂ} (hre : 0 < s.re) (hs1 : s ≠ 1)
    (hζ : riemannZeta s ≠ 0) :
    logDeriv WeilHadamard.xi s = 1 / s + 1 / (s - 1) - (1 / 2 : ℂ) * Complex.log (↑Real.pi)
      + (1 / 2 : ℂ) * Complex.digamma (s / 2) + logDeriv riemannZeta s := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hre; simp only [Complex.zero_re] at hre; linarith
  let G : ℂ → ℂ := fun z => (1 / 2 : ℂ) * z * (z - 1) *
    ((↑Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) * riemannZeta z)
  have heq : WeilHadamard.xi =ᶠ[𝓝 s] G := by
    have hpos : ∀ᶠ z in 𝓝 s, 0 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre
    have hne0 : ∀ᶠ z in 𝓝 s, z ≠ 0 := by
      have : {0}ᶜ ∈ 𝓝 s := (isOpen_compl_singleton).mem_nhds (by simpa using hs0)
      filter_upwards [this] with z hz; simpa using hz
    have hne1 : ∀ᶠ z in 𝓝 s, z ≠ 1 := by
      have : {1}ᶜ ∈ 𝓝 s := (isOpen_compl_singleton).mem_nhds (by simpa using hs1)
      filter_upwards [this] with z hz; simpa using hz
    filter_upwards [hpos, hne0, hne1] with z hz h0 h1
    exact WeilHadamard.xi_eq_zeta_mul_GammaR h0 h1 hz
  have hcongr := (logDeriv_congr_nhds heq).eq_of_nhds
  rw [hcongr]
  let f1 : ℂ → ℂ := fun z => (1 / 2 : ℂ) * z
  let f2 : ℂ → ℂ := fun z => z - 1
  let f3 : ℂ → ℂ := fun z => (↑Real.pi : ℂ) ^ (-z / 2)
  let f4 : ℂ → ℂ := fun z => Complex.Gamma (z / 2)
  let f5 : ℂ → ℂ := fun z => riemannZeta z
  have hG : G = fun z => f1 z * (f2 z * (f3 z * (f4 z * f5 z))) := by
    funext z; simp only [G, f1, f2, f3, f4, f5]; ring
  rw [hG]
  have hf1 : f1 s ≠ 0 := by simp only [f1]; exact mul_ne_zero (by norm_num) hs0
  have hf2 : f2 s ≠ 0 := by simp only [f2]; exact sub_ne_zero.mpr hs1
  have hf3 : f3 s ≠ 0 := by
    simp only [f3]
    have hpi : (↑Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h := Complex.cpow_def_of_ne_zero hpi (-s / 2)
    rw [h]
    exact Complex.exp_ne_zero _
  have hf4 : f4 s ≠ 0 := by
    simp only [f4]
    apply Complex.Gamma_ne_zero
    intro m hm
    have h := congrArg Complex.re hm
    simp at h
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hf5 : f5 s ≠ 0 := by simpa [f5] using hζ
  have hd1 : DifferentiableAt ℂ f1 s := by
    simp only [f1]; exact (differentiableAt_const _).mul differentiableAt_id
  have hd2 : DifferentiableAt ℂ f2 s := by
    simp only [f2]; exact differentiableAt_id.sub (differentiableAt_const _)
  have hd3 : DifferentiableAt ℂ f3 s := by
    simp only [f3]
    exact (differentiableAt_id.neg.div_const 2).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hd4 : DifferentiableAt ℂ f4 s := by
    simp only [f4]
    have hg : DifferentiableAt ℂ Complex.Gamma (s / 2) := by
      apply Complex.differentiableAt_Gamma
      intro m hm
      have h := congrArg Complex.re hm
      simp at h
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    exact hg.comp s (differentiableAt_id.div_const 2)
  have hd5 : DifferentiableAt ℂ f5 s := by
    simp only [f5]
    exact differentiableAt_riemannZeta hs1
  rw [logDeriv_mul (f := f1) (g := fun z => f2 z * (f3 z * (f4 z * f5 z))) s hf1
      (mul_ne_zero hf2 (mul_ne_zero hf3 (mul_ne_zero hf4 hf5))) hd1
      (hd2.mul (hd3.mul (hd4.mul hd5)))]
  rw [logDeriv_mul (f := f2) (g := fun z => f3 z * (f4 z * f5 z)) s hf2
      (mul_ne_zero hf3 (mul_ne_zero hf4 hf5)) hd2 (hd3.mul (hd4.mul hd5))]
  rw [logDeriv_mul (f := f3) (g := fun z => f4 z * f5 z) s hf3
      (mul_ne_zero hf4 hf5) hd3 (hd4.mul hd5)]
  rw [logDeriv_mul (f := f4) (g := f5) s hf4 hf5 hd4 hd5]
  have e1 : logDeriv f1 s = 1 / s := by
    simp only [f1]
    have : (fun z : ℂ => (1 / 2 : ℂ) * z) = (fun z => (1 / 2 : ℂ) * id z) := rfl
    rw [this, logDeriv_const_mul s (1 / 2 : ℂ) (by norm_num)]
    simp
  have e2 : logDeriv f2 s = 1 / (s - 1) := by
    simp only [f2]
    exact WeilHadamard.logDeriv_sub_one s
  have e3 : logDeriv f3 s = -(1 / 2 : ℂ) * Complex.log (↑Real.pi) := by
    simp only [f3]
    exact WeilHadamard.logDeriv_cpow_pi s
  have e4 : logDeriv f4 s = (1 / 2 : ℂ) * Complex.digamma (s / 2) := by
    simp only [f4]
    apply WeilHadamard.logDeriv_Gamma_comp
    intro m hm
    have h := congrArg Complex.re hm
    simp at h
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have e5 : logDeriv f5 s = logDeriv riemannZeta s := rfl
  rw [e1, e2, e3, e4, e5]
  ring

/-! ## A polynomial bound for the digamma function on `Re w ≥ 1/4` -/

/-- Elementary bound: `‖1 - x^(w-1)‖ ≤ (‖w‖+1)·|log x|` for `0 < x < 1` and `Re w ≥ 1`. -/
lemma norm_one_sub_cpow_le {w : ℂ} (hw : 1 ≤ w.re) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ‖1 - (x : ℂ) ^ (w - 1)‖ ≤ (‖w‖ + 1) * (-Real.log x) := by
  rcases eq_or_ne w 1 with rfl | hw1
  · have hlog : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1.le
    have hz : (1 : ℂ) - 1 = (0 : ℂ) := by ring
    simp only [hz, Complex.cpow_zero, sub_self, norm_zero, norm_one]
    nlinarith
  have hwne : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  have hderiv : ∀ t ∈ Set.uIcc x 1,
      HasDerivAt (fun y : ℝ => (y : ℂ) ^ (w - 1)) ((w - 1) * (t : ℂ) ^ (w - 1 - 1)) t := by
    intro t ht
    rw [Set.uIcc_of_le (le_of_lt hx1)] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hx0 ht.1
    exact hasDerivAt_ofReal_cpow_const (x := t) (by exact_mod_cast ht0.ne') (r := w - 1) hwne
  have hint : IntervalIntegrable (fun t : ℝ => (w - 1) * (t : ℂ) ^ (w - 1 - 1)) volume x 1 := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le (le_of_lt hx1)] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hx0 ht.1
    have hc : ContinuousAt (fun y : ℝ => (y : ℂ) ^ (w - 1 - 1)) t :=
      Complex.continuousAt_ofReal_cpow_const t (w - 1 - 1) (Or.inr (by exact_mod_cast ht0.ne'))
    exact (continuousAt_const.mul hc).continuousWithinAt
  have hFTC : ∫ t in x..1, (w - 1) * (t : ℂ) ^ (w - 1 - 1) = 1 ^ (w - 1) - (x : ℂ) ^ (w - 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp
  have hsub : 1 - (x : ℂ) ^ (w - 1) = ∫ t in x..1, (w - 1) * (t : ℂ) ^ (w - 1 - 1) := by
    rw [hFTC]; simp
  rw [hsub]
  have hint_norm : IntervalIntegrable (fun t : ℝ => ‖(w - 1) * (t : ℂ) ^ (w - 1 - 1)‖) volume x 1 :=
    hint.norm
  have hint_bound : IntervalIntegrable (fun t : ℝ => (‖w‖ + 1) * t⁻¹) volume x 1 := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le (le_of_lt hx1)] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hx0 ht.1
    exact (continuousAt_const.mul (continuousAt_inv₀ (by exact_mod_cast ht0.ne'))).continuousWithinAt
  calc ‖∫ t in x..1, (w - 1) * (t : ℂ) ^ (w - 1 - 1)‖
      ≤ ∫ t in x..1, ‖(w - 1) * (t : ℂ) ^ (w - 1 - 1)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (le_of_lt hx1)
    _ ≤ ∫ t in x..1, (‖w‖ + 1) * t⁻¹ := by
        apply intervalIntegral.integral_mono_on (le_of_lt hx1) hint_norm hint_bound
        intro t ht
        have ht0 : 0 < t := lt_of_lt_of_le hx0 ht.1
        have ht1 : t ≤ 1 := ht.2
        have h1 : ‖(t : ℂ) ^ (w - 1 - 1)‖ = t ^ (w.re - 2) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          congr 1
          simp only [Complex.sub_re, Complex.sub_re, Complex.one_re]
          ring
        have h2 : t ^ (w.re - 2) ≤ t⁻¹ := by
          have hsplit : t ^ (w.re - 2) = t ^ (w.re - 1) * t ^ (-1 : ℝ) := by
            rw [← Real.rpow_add ht0]
            congr 1
            ring
          rw [hsplit, Real.rpow_neg_one]
          have hle1 : t ^ (w.re - 1) ≤ 1 := Real.rpow_le_one ht0.le ht1 (by linarith)
          calc t ^ (w.re - 1) * t⁻¹ ≤ 1 * t⁻¹ := by
                apply mul_le_mul_of_nonneg_right hle1 (inv_nonneg.mpr ht0.le)
            _ = t⁻¹ := one_mul _
        have h3 : ‖w - 1‖ ≤ ‖w‖ + 1 := by
          calc ‖w - 1‖ ≤ ‖w‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
            _ = ‖w‖ + 1 := by simp
        calc ‖(w - 1) * (t : ℂ) ^ (w - 1 - 1)‖
            = ‖w - 1‖ * ‖(t : ℂ) ^ (w - 1 - 1)‖ := norm_mul _ _
          _ = ‖w - 1‖ * t ^ (w.re - 2) := by rw [h1]
          _ ≤ (‖w‖ + 1) * t ^ (w.re - 2) := by
              apply mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg ht0.le _)
          _ ≤ (‖w‖ + 1) * t⁻¹ := by
              apply mul_le_mul_of_nonneg_left h2 (by have := norm_nonneg w; linarith)
    _ = (‖w‖ + 1) * (-Real.log x) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        rw [integral_inv_of_pos hx0 (by norm_num : (0:ℝ) < 1)]
        rw [show (1:ℝ) / x = x⁻¹ by field_simp, Real.log_inv]

/-- Bound for `‖1 - x^(w-1)‖` on `0 < x ≤ 1/2` when `Re w ≥ 1`. -/
lemma norm_one_sub_cpow_le_half {w : ℂ} (hw : 1 ≤ w.re) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    ‖1 - (x : ℂ) ^ (w - 1)‖ ≤ 2 := by
  have h1 : ‖(x : ℂ) ^ (w - 1)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re, Complex.one_re]
    exact Real.rpow_le_one hx0.le (by linarith) (by linarith)
  calc ‖1 - (x : ℂ) ^ (w - 1)‖ ≤ ‖(1:ℂ)‖ + ‖(x : ℂ) ^ (w - 1)‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := by rw [norm_one]; linarith
    _ = 2 := by norm_num

/-- Polynomial bound for the digamma function on `Re w ≥ 1`. -/
theorem norm_digamma_le_of_one_le_re {w : ℂ} (hw : 1 ≤ w.re) :
    ‖Complex.digamma w‖ ≤ ‖w‖ + 4 := by
  have hw0 : 0 < w.re := by linarith
  have hint := GaussProof.integrableOn_one_sub_cpow_div w hw0
  set F : ℝ → ℂ := fun x => (1 - (x : ℂ) ^ (w - 1)) / (1 - (x : ℂ)) with hFdef
  have hint1 : IntervalIntegrable F volume 0 (1/2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
    exact hint.mono_set (by intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)
  have hint2 : IntervalIntegrable F volume (1/2) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
    exact hint.mono_set (by intro x hx; exact ⟨by linarith [hx.1], hx.2⟩)
  have hsplit : ∫ x in (0:ℝ)..1, F x = (∫ x in (0:ℝ)..(1/2), F x) + ∫ x in (1/2)..1, F x := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hI1 : ‖∫ x in (0:ℝ)..(1/2), F x‖ ≤ 2 := by
    calc ‖∫ x in (0:ℝ)..(1/2), F x‖
        ≤ ∫ x in (0:ℝ)..(1/2), ‖F x‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ ≤ ∫ x in (0:ℝ)..(1/2), (4 : ℝ) := by
          apply intervalIntegral.integral_mono_on (by norm_num) hint1.norm
            (intervalIntegrable_const)
          intro x hx
          by_cases hx0' : x = 0
          · subst hx0'
            have h0norm : ‖((0:ℝ) : ℂ) ^ (w - 1)‖ ≤ 1 := by
              have h := Complex.norm_cpow_le ((0:ℝ) : ℂ) (w - 1)
              have harg : ((0:ℝ) : ℂ).arg = 0 := by simp
              rw [Complex.norm_real, Real.norm_eq_abs, abs_zero, harg] at h
              have hre : 0 ≤ (w - 1).re := by
                simp only [Complex.sub_re, Complex.one_re]; linarith
              calc ‖((0:ℝ) : ℂ) ^ (w - 1)‖
                  ≤ (0:ℝ) ^ (w - 1).re / Real.exp (0 * (w - 1).im) := h
                _ ≤ 1 := by
                    rw [zero_mul, Real.exp_zero, div_one]
                    exact Real.zero_rpow_le_one _
            have hF0 : F 0 = 1 - ((0:ℝ) : ℂ) ^ (w - 1) := by
              simp [hFdef]
            rw [hF0]
            calc ‖1 - ((0:ℝ) : ℂ) ^ (w - 1)‖
                ≤ ‖(1:ℂ)‖ + ‖((0:ℝ) : ℂ) ^ (w - 1)‖ := norm_sub_le _ _
              _ ≤ 1 + 1 := by rw [norm_one]; linarith
              _ = 2 := by norm_num
              _ ≤ 4 := by norm_num
          have hx0 : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0')
          have hx12 : x ≤ 1/2 := hx.2
          have hnum := norm_one_sub_cpow_le_half hw hx0 hx12
          have hden : (1 / 2 : ℝ) ≤ 1 - x := by linarith
          have hdenpos : 0 < 1 - x := by linarith
          rw [hFdef]
          simp only
          rw [norm_div]
          have hden_norm : ‖(1 : ℂ) - (x : ℂ)‖ = 1 - x := by
            rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdenpos]
          rw [hden_norm]
          calc ‖1 - (x : ℂ) ^ (w - 1)‖ / (1 - x) ≤ 2 / (1 - x) := by
                apply div_le_div_of_nonneg_right hnum hdenpos.le
            _ ≤ 2 / (1 / 2) := by
                apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
            _ = 4 := by norm_num
      _ = 2 := by norm_num
  have hI2 : ‖∫ x in (1/2)..1, F x‖ ≤ ‖w‖ + 1 := by
    calc ‖∫ x in (1/2)..1, F x‖
        ≤ ∫ x in (1/2)..1, ‖F x‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ ≤ ∫ x in (1/2)..1, (2 * (‖w‖ + 1)) := by
          apply intervalIntegral.integral_mono_on (by norm_num) hint2.norm
            (intervalIntegrable_const)
          · intro x hx
            by_cases hx1' : x = 1
            · subst hx1'
              simp only [hFdef]
              rw [show (1 : ℂ) - ((1:ℝ) : ℂ) = 0 by norm_num, div_zero, norm_zero]
              have := norm_nonneg w
              linarith
            have hx0 : 0 < x := by linarith [hx.1]
            have hx1 : x < 1 := lt_of_le_of_ne hx.2 hx1'
            have hnum := norm_one_sub_cpow_le hw hx0 hx1
            have hlog : -Real.log x ≤ 2 * (1 - x) := by
              have h1 : Real.log (1 / x) ≤ 1 / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
              rw [Real.log_div one_ne_zero hx0.ne', Real.log_one] at h1
              have h2 : 1 / x - 1 = (1 - x) / x := by field_simp
              rw [h2] at h1
              have h3 : (1 - x) / x ≤ 2 * (1 - x) := by
                rw [div_le_iff₀ hx0]
                nlinarith [hx.1]
              have : -Real.log x = Real.log (1 / x) := by
                rw [Real.log_div one_ne_zero hx0.ne', Real.log_one]; ring
              linarith
            have hdenpos : 0 < 1 - x := by linarith
            rw [hFdef]
            simp only
            rw [norm_div]
            have hden_norm : ‖(1 : ℂ) - (x : ℂ)‖ = 1 - x := by
              rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
                Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdenpos]
            rw [hden_norm]
            have h1 : ‖1 - (x : ℂ) ^ (w - 1)‖ / (1 - x) ≤
                ((‖w‖ + 1) * (-Real.log x)) / (1 - x) :=
              div_le_div_of_nonneg_right hnum hdenpos.le
            have h2 : ((‖w‖ + 1) * (-Real.log x)) / (1 - x) ≤
                ((‖w‖ + 1) * (2 * (1 - x))) / (1 - x) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlog (by have := norm_nonneg w; linarith))
                hdenpos.le
            have h3 : ((‖w‖ + 1) * (2 * (1 - x))) / (1 - x) = 2 * (‖w‖ + 1) := by
              rw [div_eq_iff hdenpos.ne']
              ring
            exact le_trans h1 (h3 ▸ h2)
      _ = ‖w‖ + 1 := by
          rw [intervalIntegral.integral_const]
          norm_num
          ring
  have hInt : ‖∫ x in (0:ℝ)..1, F x‖ ≤ ‖w‖ + 3 := by
    rw [hsplit]
    calc ‖(∫ x in (0:ℝ)..(1/2), F x) + ∫ x in (1/2)..1, F x‖
        ≤ ‖∫ x in (0:ℝ)..(1/2), F x‖ + ‖∫ x in (1/2)..1, F x‖ := norm_add_le _ _
      _ ≤ 2 + (‖w‖ + 1) := add_le_add hI1 hI2
      _ = ‖w‖ + 3 := by ring
  have hdig := GaussProof.digamma_eq_integral (s := w) hw0
  rw [hdig]
  have hγ : |Real.eulerMascheroniConstant| ≤ 1 := by
    have h1 := Real.one_half_lt_eulerMascheroniConstant
    have h2 := Real.eulerMascheroniConstant_lt_two_thirds
    rw [abs_of_pos (by linarith)]
    linarith
  calc ‖-(Real.eulerMascheroniConstant : ℂ) + ∫ x in (0:ℝ)..1, F x‖
      ≤ ‖-(Real.eulerMascheroniConstant : ℂ)‖ + ‖∫ x in (0:ℝ)..1, F x‖ := norm_add_le _ _
    _ ≤ 1 + (‖w‖ + 3) := by
        apply add_le_add _ hInt
        rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
        exact hγ
    _ = ‖w‖ + 4 := by ring

/-- Polynomial bound for the digamma function on `Re w ≥ 1/4`. -/
theorem norm_digamma_le_of_quarter_le_re {w : ℂ} (hw : 1 / 4 ≤ w.re) :
    ‖Complex.digamma w‖ ≤ ‖w‖ + 9 := by
  have hw1 : (1 : ℝ) ≤ (w + 1).re := by simp; linarith
  have hstep := Complex.digamma_apply_add_one w (by
    intro m hm
    have h := congrArg Complex.re hm
    simp at h
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith)
  have hweq : Complex.digamma w = Complex.digamma (w + 1) - w⁻¹ := by
    rw [hstep]; ring
  rw [hweq]
  have h1 : ‖Complex.digamma (w + 1)‖ ≤ ‖w + 1‖ + 4 := norm_digamma_le_of_one_le_re hw1
  have hinv : ‖w⁻¹‖ ≤ 4 := by
    rw [norm_inv]
    have h1 : (1 / 4 : ℝ) ≤ ‖w‖ := by
      calc (1/4 : ℝ) ≤ w.re := hw
        _ ≤ ‖w‖ := Complex.re_le_norm w
    rw [inv_eq_one_div]
    apply div_le_of_le_mul₀ (by norm_num) (by linarith)
    linarith
  calc ‖Complex.digamma (w + 1) - w⁻¹‖ ≤ ‖Complex.digamma (w + 1)‖ + ‖w⁻¹‖ := norm_sub_le _ _
    _ ≤ (‖w + 1‖ + 4) + 4 := add_le_add h1 hinv
    _ ≤ (‖w‖ + 1 + 4) + 4 := by
        have h2 : ‖w + 1‖ ≤ ‖w‖ + 1 := by
          calc ‖w + 1‖ ≤ ‖w‖ + ‖(1:ℂ)‖ := norm_add_le _ _
            _ = ‖w‖ + 1 := by simp
        linarith
    _ = ‖w‖ + 9 := by ring

end WeilZeroSum
