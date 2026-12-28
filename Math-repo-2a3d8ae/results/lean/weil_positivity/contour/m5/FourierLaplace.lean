import Mathlib
open Real MeasureTheory Complex Filter
open scoped Topology FourierTransform ContDiff

namespace WeilHadamard

lemma fourier_deriv_eq {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) :
    𝓕 (deriv F) = fun w => ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * w) * 𝓕 F w := by
  have hFint : Integrable F := hF.continuous.integrable_of_hasCompactSupport hFc
  have hFdiff : Differentiable ℝ F := (contDiff_infty_iff_deriv.mp hF).1
  have hderivc : HasCompactSupport (deriv F) := hFc.deriv
  have hF' : ContDiff ℝ ∞ (deriv F) := (contDiff_infty_iff_deriv.mp hF).2
  have hderivcont : Continuous (deriv F) := hF'.continuous
  have hderivint : Integrable (deriv F) := hderivcont.integrable_of_hasCompactSupport hderivc
  have h := Real.fourier_deriv (f := F) hFint hFdiff hderivint
  funext w
  rw [h]
  simp [smul_eq_mul]

lemma norm_fourier_le_integral_norm (G : ℝ → ℂ) (w : ℝ) :
    ‖𝓕 G w‖ ≤ ∫ u : ℝ, ‖G u‖ := by
  rw [Real.fourier_eq']
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1 with u
  simp [smul_eq_mul, Complex.norm_exp]

lemma continuous_fourier_of_integrable {G : ℝ → ℂ} (hG : Integrable G) : Continuous (𝓕 G) := by
  have h := VectorFourier.fourierIntegral_continuous (e := Real.fourierChar) (L := innerₗ ℝ)
    Real.continuous_fourierChar (by fun_prop) hG
  convert h using 1
  ext w
  rfl

lemma norm_two_pi_I_mul (w : ℝ) :
    ‖(2 : ℂ) * (Real.pi : ℂ) * Complex.I * (w : ℂ)‖ = 2 * Real.pi * |w| := by
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  rw [abs_of_pos Real.pi_pos]
  norm_num

lemma integrable_fourier_of_contDiff_compact {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) : Integrable (𝓕 F) := by
  have hFint : Integrable F := hF.continuous.integrable_of_hasCompactSupport hFc
  have hF' : ContDiff ℝ ∞ (deriv F) := (contDiff_infty_iff_deriv.mp hF).2
  have hFc' : HasCompactSupport (deriv F) := hFc.deriv
  have hF'' : ContDiff ℝ ∞ (deriv (deriv F)) := (contDiff_infty_iff_deriv.mp hF').2
  have hFc'' : HasCompactSupport (deriv (deriv F)) := hFc'.deriv
  have hder := fourier_deriv_eq hF hFc
  have hder2 := fourier_deriv_eq hF' hFc'
  let A : ℝ := ∫ u : ℝ, ‖F u‖
  let B : ℝ := ∫ u : ℝ, ‖deriv (deriv F) u‖
  have hAnn : 0 ≤ A := integral_nonneg (fun u => norm_nonneg _)
  have hBnn : 0 ≤ B := integral_nonneg (fun u => norm_nonneg _)
  have hbound : ∀ w : ℝ, ‖𝓕 F w‖ ≤ (2 * A + B) * (1 + w ^ 2)⁻¹ := by
    intro w
    by_cases hw : w = 0
    · rw [hw]
      have h0 := norm_fourier_le_integral_norm F 0
      have h1 : (1 + (0:ℝ) ^ 2)⁻¹ = 1 := by norm_num
      rw [h1, mul_one]
      change ‖𝓕 F 0‖ ≤ 2 * A + B
      have hA' : ∫ u : ℝ, ‖F u‖ = A := rfl
      rw [hA'] at h0
      linarith
    · have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
      have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      let r : ℂ := (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (w : ℂ)
      have hr : r ≠ 0 := by
        simp only [r]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpiC) Complex.I_ne_zero) hwC
      have h1 : 𝓕 F w = r⁻¹ * 𝓕 (deriv F) w := by
        have hthis : 𝓕 (deriv F) w = r * 𝓕 F w := congrFun hder w
        rw [hthis, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]
      have h2 : 𝓕 (deriv F) w = r⁻¹ * 𝓕 (deriv (deriv F)) w := by
        have hthis : 𝓕 (deriv (deriv F)) w = r * 𝓕 (deriv F) w := congrFun hder2 w
        rw [hthis, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]
      have h4 : 𝓕 F w = (r ^ 2)⁻¹ * 𝓕 (deriv (deriv F)) w := by
        rw [h1, h2, sq, mul_inv]
        ring
      have hnorm2 : ‖𝓕 (deriv (deriv F)) w‖ ≤ B := norm_fourier_le_integral_norm _ _
      have hden : ‖(r ^ 2)⁻¹‖ = 1 / (2 * Real.pi * |w|) ^ 2 := by
        rw [norm_inv, norm_pow]
        have hrn : ‖r‖ = 2 * Real.pi * |w| := norm_two_pi_I_mul w
        rw [hrn]
        field_simp [Real.pi_ne_zero]
      have hstep : ‖𝓕 F w‖ ≤ (1 / (2 * Real.pi * |w|) ^ 2) * B := by
        rw [h4, norm_mul, hden]
        exact mul_le_mul_of_nonneg_left hnorm2 (by positivity)
      by_cases hw1 : 1 ≤ |w|
      · have hw2 : 1 ≤ w ^ 2 := by
          have := sq_abs w
          nlinarith [abs_nonneg w]
        have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
        have hpos : 0 < 1 + w ^ 2 := by positivity
        have hpos2 : 0 < (2 * Real.pi * |w|) ^ 2 := by positivity
        have hsq : (2 * Real.pi * |w|) ^ 2 = 4 * Real.pi ^ 2 * w ^ 2 := by
          rw [mul_pow, mul_pow, sq_abs]; ring
        have key : B * (1 + w ^ 2) ≤ (2 * A + B) * (2 * Real.pi * |w|) ^ 2 := by
          rw [hsq]
          have h1 : B * (1 + w ^ 2) ≤ B * (2 * w ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ hBnn
            nlinarith
          have h2 : B * (2 * w ^ 2) ≤ (2 * A + B) * (4 * Real.pi ^ 2 * w ^ 2) := by
            have hBle : B ≤ 2 * A + B := by linarith
            have hpi2 : 4 * Real.pi ^ 2 ≥ 2 := by nlinarith
            have hw2nn : 0 ≤ w ^ 2 := sq_nonneg w
            have : B * (2 * w ^ 2) ≤ B * (4 * Real.pi ^ 2 * w ^ 2) := by
              apply mul_le_mul_of_nonneg_left _ hBnn
              nlinarith
            exact this.trans (by
              have hnn : 0 ≤ 4 * Real.pi ^ 2 * w ^ 2 := by positivity
              nlinarith)
          exact h1.trans h2
        have hfinal : (1 / (2 * Real.pi * |w|) ^ 2) * B ≤ (2 * A + B) * (1 + w ^ 2)⁻¹ := by
          have hL : (1 / (2 * Real.pi * |w|) ^ 2) * B = B / (2 * Real.pi * |w|) ^ 2 := by ring
          have hR : (2 * A + B) * (1 + w ^ 2)⁻¹ = (2 * A + B) / (1 + w ^ 2) := by ring
          rw [hL, hR, div_le_div_iff₀ hpos2 hpos]
          exact key
        exact hstep.trans hfinal
      · push Not at hw1
        have hw2 : w ^ 2 < 1 := by
          have := sq_abs w
          nlinarith [abs_nonneg w]
        have h0 := norm_fourier_le_integral_norm F w
        have hA' : ∫ u : ℝ, ‖F u‖ = A := rfl
        rw [hA'] at h0
        have hinv : (1 / 2 : ℝ) ≤ (1 + w ^ 2)⁻¹ := by
          have h1 : 1 + w ^ 2 ≤ 2 := by linarith
          have hpos : 0 < 1 + w ^ 2 := by positivity
          have h := inv_anti₀ (a := (2 : ℝ)) (b := 1 + w ^ 2) hpos h1
          norm_num at h ⊢
          exact h
        have key2 : A ≤ (2 * A + B) * (1 + w ^ 2)⁻¹ := by
          have : (2 * A + B) * (1 + w ^ 2)⁻¹ ≥ (2 * A) * (1 / 2) := by
            have h2A : 0 ≤ 2 * A := by positivity
            nlinarith [hBnn, hinv]
          linarith
        exact h0.trans key2
  refine (integrable_inv_one_add_sq.const_mul (2 * A + B)).mono' ?_ ?_
  · exact (continuous_fourier_of_integrable hFint).aestronglyMeasurable
  · filter_upwards with w using hbound w

end WeilHadamard

namespace WeilHadamard

open scoped FourierTransform

noncomputable def fourierC (F : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ u : ℝ, F u * Complex.exp (Complex.I * t * u)

lemma fourierC_eq_fourier (F : ℝ → ℂ) (t : ℝ) :
    fourierC F t = 𝓕 F (-t / (2 * Real.pi)) := by
  unfold fourierC
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with u
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 1
  congr 1
  simp [RCLike.inner_apply]
  field_simp [Real.pi_ne_zero]

lemma fourierC_integrable_of_contDiff_compact {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) : Integrable (fourierC F) := by
  have hfi : Integrable (𝓕 F) := integrable_fourier_of_contDiff_compact hF hFc
  have hc : (-1 / (2 * Real.pi) : ℝ) ≠ 0 := by positivity
  have hcomp := hfi.comp_mul_left' hc
  refine hcomp.congr ?_
  filter_upwards with t
  rw [fourierC_eq_fourier]
  congr 1
  field_simp [Real.pi_ne_zero]

lemma fourierC_continuous {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) :
    Continuous (fourierC F) := by
  have hFint : Integrable F := hF.continuous.integrable_of_hasCompactSupport hFc
  have h1 : Continuous (fun t : ℝ => (-1 / (2 * Real.pi)) * t) := by fun_prop
  have hcont := (continuous_fourier_of_integrable hFint).comp h1
  refine hcont.congr ?_
  intro t
  rw [fourierC_eq_fourier]
  change 𝓕 F ((-1 / (2 * Real.pi)) * t) = 𝓕 F (-t / (2 * Real.pi))
  have harg : (-1 / (2 * Real.pi)) * t = -t / (2 * Real.pi) := by
    field_simp [Real.pi_ne_zero]
  rw [harg]

/-- Fourier inversion in the convention of `fourierC`. -/
lemma tendsto_fourierC_inv {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) (s : ℝ) :
    Tendsto (fun T : ℝ => (1 / (2 * Real.pi)) *
      ∫ t in (-T)..T, fourierC F t * Complex.exp (-Complex.I * t * s))
      atTop (𝓝 (F s)) := by
  have hFint : Integrable F := hF.continuous.integrable_of_hasCompactSupport hFc
  have hfi : Integrable (𝓕 F) := integrable_fourier_of_contDiff_compact hF hFc
  have hphase : Continuous (fun w : ℝ => Complex.exp (2 * Real.pi * Complex.I * w * s)) := by fun_prop
  have hbound_phase : ∀ w : ℝ, ‖Complex.exp (2 * Real.pi * Complex.I * w * s)‖ ≤ 1 := by
    intro w
    rw [Complex.norm_exp]
    have hre : (2 * (Real.pi : ℂ) * Complex.I * (w : ℂ) * (s : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    simp
  have hint : Integrable (fun w : ℝ => 𝓕 F w * Complex.exp (2 * Real.pi * Complex.I * w * s)) := by
    exact hfi.mul_bdd (c := 1) hphase.aestronglyMeasurable (Eventually.of_forall hbound_phase)
  have hchange : ∀ T : ℝ, (1 / (2 * Real.pi)) *
      ∫ t in (-T)..T, fourierC F t * Complex.exp (-Complex.I * t * s)
      = ∫ w in (-T / (2 * Real.pi))..(T / (2 * Real.pi)),
          𝓕 F w * Complex.exp (2 * Real.pi * Complex.I * w * s) := by
    intro T
    let a : ℝ := T / (2 * Real.pi)
    let f : ℝ → ℂ := fun v => 𝓕 F v * Complex.exp (2 * Real.pi * Complex.I * (v : ℂ) * (s : ℂ))
    let g : ℝ → ℂ := fun w => 𝓕 F (-w) * Complex.exp (-2 * Real.pi * Complex.I * (w : ℂ) * (s : ℂ))
    have hint_eq : ∫ t in (-T)..T, fourierC F t * Complex.exp (-Complex.I * t * s)
        = ∫ t in (-T)..T, g (t / (2 * Real.pi)) := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [g]
      rw [fourierC_eq_fourier]
      congr 1
      · congr 1
        field_simp [Real.pi_ne_zero]
      · push_cast
        field_simp [Real.pi_ne_zero]
    have hcomp := intervalIntegral.integral_comp_div (f := g) (a := -T) (b := T)
      (c := 2 * Real.pi) (by positivity)
    have hscale : (1 / (2 * Real.pi)) * ∫ t in (-T)..T, g (t / (2 * Real.pi))
        = ∫ w in (-T / (2 * Real.pi))..(T / (2 * Real.pi)), g w := by
      rw [hcomp]
      rw [Complex.real_smul]
      push_cast
      have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpiC]
    have hneg : ∫ w in (-T / (2 * Real.pi))..(T / (2 * Real.pi)), g w
        = ∫ w in (-T / (2 * Real.pi))..(T / (2 * Real.pi)), f w := by
      have h := intervalIntegral.integral_comp_neg (f := f)
        (a := (-T / (2 * Real.pi))) (b := (T / (2 * Real.pi)))
      -- h : ∫ x in -b..-a, f (-x) = ∫ x in a..b, f x
      have ha : -(-T / (2 * Real.pi)) = T / (2 * Real.pi) := by ring
      have hb : -(T / (2 * Real.pi)) = -T / (2 * Real.pi) := by ring
      rw [ha, hb] at h
      -- h : ∫ x in -T/2π..T/2π, f (-x) = ∫ x in -T/2π..T/2π, f x
      have hfg : (fun x : ℝ => f (-x)) = g := by
        funext w
        simp only [f, g]
        congr 1
        push_cast
        ring
      rw [hfg] at h
      exact h
    rw [hint_eq, hscale, hneg]
  have hdiv : Tendsto (fun T : ℝ => T / (2 * Real.pi)) atTop atTop :=
    Tendsto.atTop_div_const (by positivity) tendsto_id
  have ha : Tendsto (fun T : ℝ => -T / (2 * Real.pi)) atTop atBot := by
    have hneg : Tendsto (fun T : ℝ => -(T / (2 * Real.pi))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hdiv
    exact hneg.congr (fun T => by ring)
  have htend := intervalIntegral_tendsto_integral (μ := volume) hint ha hdiv
  have hinv_eq : (∫ w : ℝ, 𝓕 F w * Complex.exp (2 * Real.pi * Complex.I * w * s)) = F s := by
    have hfu := Continuous.fourierInv_fourier_eq (f := F) hF.continuous hFint hfi
    have hval := congrFun hfu s
    rw [Real.fourierInv_eq'] at hval
    rw [← hval]
    apply integral_congr_ae
    filter_upwards with w
    simp only [smul_eq_mul]
    rw [mul_comm (𝓕 F w)]
    congr 1
    simp [RCLike.inner_apply]
    ring
  rw [← hinv_eq]
  exact htend.congr (fun T => (hchange T).symm)

end WeilHadamard

namespace WeilHadamard

open scoped FourierTransform

/-- The Laplace representation of `1/(a + it)` integrated against the Fourier transform. -/
lemma tendsto_laplace_divided {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F)
    {a : ℂ} (ha : 0 < a.re) :
    Tendsto (fun T : ℝ => (1 / (2 * Real.pi)) *
      ∫ t in (-T)..T, fourierC F t / (a + Complex.I * t))
      atTop (𝓝 (∫ s in Set.Ioi (0 : ℝ), F s * Complex.exp (-a * s))) := by
  have hFint : Integrable F := hF.continuous.integrable_of_hasCompactSupport hFc
  have hfC_int : Integrable (fourierC F) := fourierC_integrable_of_contDiff_compact hF hFc
  have hfC_cont : Continuous (fourierC F) := fourierC_continuous hF hFc
  -- integrability of exp(-a s) on (0, ∞)
  have hexp_int : IntegrableOn (fun s : ℝ => Complex.exp (-a * (s : ℂ))) (Set.Ioi (0 : ℝ)) := by
    have h := integrableOn_exp_mul_complex_Ioi (a := -a) (by simpa using ha) (0 : ℝ)
    simpa using h
  -- Fubini integrability for each T
  have hprod_int : ∀ T : ℝ, Integrable
      (Function.uncurry (fun t s : ℝ =>
        fourierC F t * Complex.exp (-(a + Complex.I * (t : ℂ)) * (s : ℂ))))
      ((volume.restrict (Set.uIoc (-T) T)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    intro T
    have h1 : Integrable (fun t : ℝ => ‖fourierC F t‖) (volume.restrict (Set.uIoc (-T) T)) :=
      hfC_cont.norm.integrableOn_uIoc
    have h2 : Integrable (fun s : ℝ => Real.exp (-a.re * s)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
      have h := integrableOn_exp_mul_Ioi (a := -a.re) (by simpa using ha) (0 : ℝ)
      exact h
    have hprod := h1.mul_prod h2
    refine hprod.mono' ?_ ?_
    · have hcont : Continuous (Function.uncurry (fun t s : ℝ =>
          fourierC F t * Complex.exp (-(a + Complex.I * (t : ℂ)) * (s : ℂ)))) := by
        have h1c : Continuous (fun p : ℝ × ℝ => fourierC F p.1) := hfC_cont.comp continuous_fst
        have h2c : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
          Complex.continuous_ofReal.comp continuous_fst
        have h3c : Continuous (fun p : ℝ × ℝ => (p.2 : ℂ)) :=
          Complex.continuous_ofReal.comp continuous_snd
        fun_prop
      exact hcont.aestronglyMeasurable
    · filter_upwards with p
      obtain ⟨t, s⟩ := p
      simp only [Function.uncurry_apply_pair]
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(a + Complex.I * (t : ℂ)) * (s : ℂ)).re = -a.re * s := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre]
  -- the Fubini computation
  have hFub : ∀ T : ℝ, ∫ t in (-T)..T, fourierC F t / (a + Complex.I * t)
      = ∫ s in Set.Ioi (0 : ℝ), Complex.exp (-a * s) *
          (∫ t in (-T)..T, fourierC F t * Complex.exp (-Complex.I * t * s)) := by
    intro T
    have hdiv : ∀ t : ℝ, (a + Complex.I * (t : ℂ))⁻¹ =
        ∫ s in Set.Ioi (0 : ℝ), Complex.exp (-(a + Complex.I * (t : ℂ)) * (s : ℂ)) := by
      intro t
      have hha : (-(a + Complex.I * (t : ℂ))).re < 0 := by
        simp [Complex.add_re, Complex.mul_re]
        linarith
      have h := integral_exp_mul_complex_Ioi (a := -(a + Complex.I * (t : ℂ))) hha 0
      rw [show (-(a + Complex.I * (t : ℂ))) * ((0 : ℝ) : ℂ) = 0 by simp] at h
      simp only [Complex.exp_zero] at h
      rw [h]
      have hne : a + Complex.I * (t : ℂ) ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp at this
        linarith
      field_simp [hne]
    simp_rw [div_eq_mul_inv, hdiv]
    simp_rw [← MeasureTheory.integral_const_mul]
    have hswap := intervalIntegral_integral_swap
      (f := fun t s : ℝ => fourierC F t * Complex.exp (-(a + Complex.I * (t : ℂ)) * (s : ℂ)))
      (μ := volume.restrict (Set.Ioi (0 : ℝ))) (a := -T) (b := T) (hprod_int T)
    rw [hswap]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hfac : (∫ t in (-T)..T, fourierC F t * Complex.exp (-(a + Complex.I * (t : ℂ)) * (s : ℂ)))
        = Complex.exp (-a * (s : ℂ)) *
            ∫ t in (-T)..T, fourierC F t * Complex.exp (-Complex.I * (t : ℂ) * (s : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      have hR : Complex.exp (-a * (s : ℂ)) * (fourierC F t * Complex.exp (-Complex.I * (t : ℂ) * (s : ℂ)))
          = fourierC F t * (Complex.exp (-a * (s : ℂ)) * Complex.exp (-Complex.I * (t : ℂ) * (s : ℂ))) := by
        ring
      rw [hR, ← Complex.exp_add]
      congr 1
      ring
    dsimp only
    rw [hfac]
  -- bound on the inner Fourier integral
  let C : ℝ := (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖fourierC F t‖
  have hCnn : 0 ≤ C := by positivity
  have hinner_bound : ∀ T s : ℝ,
      ‖(1 / (2 * Real.pi)) * ∫ t in (-T)..T, fourierC F t * Complex.exp (-Complex.I * t * s)‖ ≤ C := by
    intro T s
    have hc_norm : ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) := by
      have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have heq : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
        push_cast; field_simp [hpiC]
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hstep : ‖∫ t in (-T)..T, fourierC F t * Complex.exp (-Complex.I * t * s)‖
        ≤ ∫ t : ℝ, ‖fourierC F t‖ := by
      refine (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans ?_
      have hEq : ∀ t : ℝ, ‖fourierC F t * Complex.exp (-Complex.I * t * s)‖ = ‖fourierC F t‖ := by
        intro t
        rw [norm_mul, Complex.norm_exp]
        have hre : (-Complex.I * (t : ℂ) * (s : ℂ)).re = 0 := by
          simp [Complex.mul_re, Complex.mul_im]
        rw [hre]
        simp
      simp_rw [hEq]
      exact setIntegral_le_integral hfC_int.norm (Eventually.of_forall (fun t => norm_nonneg _))
    rw [norm_mul, hc_norm]
    calc (1 / (2 * Real.pi)) * ‖∫ t in (-T)..T, fourierC F t * Complex.exp (-Complex.I * t * s)‖
        ≤ (1 / (2 * Real.pi)) * (∫ t : ℝ, ‖fourierC F t‖) := by
          apply mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = C := rfl
  -- rewrite and apply dominated convergence
  have hrewrite : ∀ T : ℝ, (1 / (2 * Real.pi)) *
      ∫ t in (-T)..T, fourierC F t / (a + Complex.I * t)
      = ∫ s in Set.Ioi (0 : ℝ), Complex.exp (-a * (s : ℂ)) *
          ((1 / (2 * Real.pi)) * ∫ t in (-T)..T, fourierC F t * Complex.exp (-Complex.I * t * s)) := by
    intro T
    rw [hFub T, ← MeasureTheory.integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    ring
  have hdom : Integrable (fun s : ℝ => C * Real.exp (-a.re * s)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h := (integrableOn_exp_mul_Ioi (a := -a.re) (by simpa using ha) (0 : ℝ))
    simpa [mul_comm, C] using h.const_mul C
  have hmeas : ∀ᶠ T in atTop, AEStronglyMeasurable
      (fun s : ℝ => Complex.exp (-a * (s : ℂ)) *
        ((1 / (2 * Real.pi)) * ∫ t in (-T)..T, fourierC F t * Complex.exp (-Complex.I * t * s)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hle : -T ≤ T := by linarith
    have hcont : Continuous (fun s : ℝ => Complex.exp (-a * (s : ℂ)) *
        ((1 / (2 * Real.pi)) * ∫ t in (-T)..T, fourierC F t * Complex.exp (-Complex.I * t * s))) := by
      refine Continuous.mul ?_ ?_
      · exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      · refine Continuous.mul continuous_const ?_
        have heqfun : (fun s : ℝ => ∫ t in (-T)..T, fourierC F t * Complex.exp (-Complex.I * (t : ℂ) * (s : ℂ)))
            = fun s : ℝ => ∫ t in Set.Ioc (-T) T, fourierC F t * Complex.exp (-Complex.I * (t : ℂ) * (s : ℂ)) := by
          funext s
          exact intervalIntegral.integral_of_le hle
        rw [heqfun]
        refine continuous_of_dominated (μ := volume.restrict (Set.Ioc (-T) T))
          (bound := fun t => ‖fourierC F t‖) ?_ ?_ ?_ ?_
        · intro s
          have hc : Continuous (fun t : ℝ => fourierC F t * Complex.exp (-Complex.I * (t : ℂ) * (s : ℂ))) := by
            refine Continuous.mul hfC_cont ?_
            exact Complex.continuous_exp.comp
              ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
          exact hc.aestronglyMeasurable
        · intro s
          filter_upwards with t
          rw [norm_mul, Complex.norm_exp]
          have hre : (-Complex.I * (t : ℂ) * (s : ℂ)).re = 0 := by
            simp [Complex.mul_re, Complex.mul_im]
          rw [hre]
          simp
        · exact hfC_int.norm.integrableOn
        · filter_upwards with t
          refine Continuous.mul continuous_const ?_
          refine Complex.continuous_exp.comp ?_
          exact continuous_const.mul Complex.continuous_ofReal
    exact hcont.aestronglyMeasurable
  have hbound_ae : ∀ᶠ T in atTop, ∀ᵐ s : ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖Complex.exp (-a * (s : ℂ)) *
        ((1 / (2 * Real.pi)) * ∫ t in (-T)..T, fourierC F t * Complex.exp (-Complex.I * t * s))‖
        ≤ C * Real.exp (-a.re * s) := by
    filter_upwards with T
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [norm_mul, Complex.norm_exp]
    have hre : (-a * (s : ℂ)).re = -a.re * s := by
      simp [Complex.mul_re]
    rw [hre]
    have hb := hinner_bound T s
    calc Real.exp (-a.re * s) *
        ‖(1 / (2 * Real.pi)) * ∫ t in (-T)..T, fourierC F t * Complex.exp (-Complex.I * t * s)‖
        ≤ Real.exp (-a.re * s) * C := by
          apply mul_le_mul_of_nonneg_left hb (by positivity)
      _ = C * Real.exp (-a.re * s) := by ring
  have hlim_ae : ∀ᵐ s : ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Tendsto (fun T : ℝ => Complex.exp (-a * (s : ℂ)) *
        ((1 / (2 * Real.pi)) * ∫ t in (-T)..T, fourierC F t * Complex.exp (-Complex.I * t * s)))
        atTop (𝓝 (Complex.exp (-a * (s : ℂ)) * F s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (tendsto_fourierC_inv hF hFc s).const_mul (Complex.exp (-a * (s : ℂ)))
  have hconv := tendsto_integral_filter_of_dominated_convergence (l := atTop)
    (bound := fun s : ℝ => C * Real.exp (-a.re * s)) hmeas hbound_ae hdom hlim_ae
  have hlim_eq : (∫ s in Set.Ioi (0 : ℝ), Complex.exp (-a * (s : ℂ)) * F s)
      = ∫ s in Set.Ioi (0 : ℝ), F s * Complex.exp (-a * (s : ℂ)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s _
    ring
  rw [hlim_eq] at hconv
  exact hconv.congr (fun T => (hrewrite T).symm)

end WeilHadamard
