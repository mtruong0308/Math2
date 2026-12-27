import ArchE2
import MainTheorem

set_option maxHeartbeats 1600000

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators ContDiff

open Classical

namespace WeilHadamard
open WeilEF WeilZeroConv

/-! ## The archimedean `Re s = 2` limit, unconditional

We prove `WeilHadamard.ArchimedeanRe2Limit` by using the Gauss digamma
representation and Fourier inversion, following the plan of `ArchE2.lean`. -/

/-- Complex Gauss representation on the open unit interval. -/
lemma digamma_eq_integral_Ioo {s : ℂ} (hs : 0 < s.re) :
    Complex.digamma s = -(Real.eulerMascheroniConstant : ℂ) +
      ∫ x in Set.Ioo (0 : ℝ) 1, (1 - (x : ℂ) ^ (s - 1)) / (1 - (x : ℂ)) := by
  rw [GaussProof.digamma_eq_integral hs]
  have h1 : (∫ x in (0 : ℝ)..1, (1 - (x : ℂ) ^ (s - 1)) / (1 - (x : ℂ)))
      = ∫ x in Set.Ioc (0 : ℝ) 1, (1 - (x : ℂ) ^ (s - 1)) / (1 - (x : ℂ)) :=
    intervalIntegral.integral_of_le (by norm_num)
  rw [h1, integral_Ioc_eq_integral_Ioo]

/-- Pointwise kernel identity for `Re s = 2`:
`-(1/2) log π + (1/2) ψ(1 + it/2)` is a constant minus a `(0,1)`-integral. -/
lemma archRe2_kernel_eq (t : ℝ) :
    -(1 / 2 : ℂ) * Complex.log (Real.pi : ℂ) +
        (1 / 2 : ℂ) * Complex.digamma ((2 + Complex.I * (t : ℂ)) / 2)
      = -(1 / 2 : ℂ) * (Complex.log (Real.pi : ℂ) + (Real.eulerMascheroniConstant : ℂ))
        + (1 / 2 : ℂ) * ∫ x in Set.Ioo (0 : ℝ) 1,
            (1 - (x : ℂ) ^ (Complex.I * (t : ℂ) / 2)) / (1 - (x : ℂ)) := by
  have hs : 0 < (((2 + Complex.I * (t : ℂ)) / 2 : ℂ)).re := by
    simp [Complex.add_re, Complex.mul_re]
  have h := digamma_eq_integral_Ioo hs
  have harg : (2 + Complex.I * (t : ℂ)) / 2 - 1 = Complex.I * (t : ℂ) / 2 := by ring
  rw [h, harg]
  ring

/-- `archIntegral` written as a `(0,1)`-integral (the form matching `Re s = 2`). -/
lemma archIntegral_eq_Ioo {g : ℝ → ℝ} (hg : EvenRealTest g) :
    archIntegral g = (-Real.log Real.pi - Real.eulerMascheroniConstant) * g 0
      + ∫ x in Set.Ioo (0 : ℝ) 1,
          (g 0 - x ^ (-3 / 4 : ℝ) * g (Real.log x / 2)) / (1 - x) := by
  rw [WeilArch.archIntegral_eq_gauss_eval hg WeilArch.gaussDigamma]
  congr 1
  let G : ℝ → ℝ := fun x =>
    (g 0 - x ^ (-3 / 4 : ℝ) * g (Real.log x / 2)) / (1 - x)
  let f : ℝ → ℝ := fun u => Real.exp (-2 * u)
  let f' : ℝ → ℝ := fun u => -2 * Real.exp (-2 * u)
  have himage : f '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨Real.exp_pos _, ?_⟩
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith [Set.mem_Ioi.mp hu])
    · intro hx
      refine ⟨-(Real.log x) / 2, ?_, ?_⟩
      · show (0 : ℝ) < -(Real.log x) / 2
        have := Real.log_neg hx.1 hx.2
        linarith
      · simp only [f]
        rw [show -2 * (-(Real.log x) / 2) = Real.log x by ring, Real.exp_log hx.1]
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f (f' u) (Set.Ioi (0 : ℝ)) u := by
    intro u hu
    have hlin : HasDerivAt (fun y : ℝ => -2 * y) (-2) u := by
      simpa using (hasDerivAt_id u).const_mul (-2)
    have hexp := hlin.exp
    simpa [f, f', mul_comm] using hexp.hasDerivWithinAt
  have hinj : Set.InjOn f (Set.Ioi (0 : ℝ)) := by
    intro u hu v hv huv
    have h := Real.exp_injective huv
    linarith
  have hchange := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.Ioi (0 : ℝ)) (f := f) (f' := f') measurableSet_Ioi hderiv hinj G
  rw [himage] at hchange
  rw [hchange]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu0 : 0 < u := hu
  have hexp_pos : 0 < Real.exp (-2 * u) := Real.exp_pos _
  have hlog : Real.log (Real.exp (-2 * u)) = -2 * u := Real.log_exp _
  have hrpow : (Real.exp (-2 * u)) ^ (-3 / 4 : ℝ) = Real.exp (3 * u / 2) := by
    rw [Real.rpow_def_of_pos hexp_pos, hlog]
    congr 1
    ring
  have hg_even : g (-u) = g u := hg.even u
  have hgf : g (Real.log (Real.exp (-2 * u)) / 2) = g u := by
    rw [hlog, show -2 * u / 2 = -u by ring, hg_even]
  have hG : G (f u) =
      (g 0 - Real.exp (3 * u / 2) * g u) / (1 - Real.exp (-2 * u)) := by
    simp only [G, f, hrpow, hgf]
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
  have hR : |f' u| • G (f u) =
      2 * (Real.exp (-2 * u) * g 0 - Real.exp (-u / 2) * g u) /
        (1 - Real.exp (-2 * u)) := by
    rw [habs, hG]
    simp only [smul_eq_mul]
    have hsplit : (2 * Real.exp (-2 * u)) *
        ((g 0 - Real.exp (3 * u / 2) * g u) / (1 - Real.exp (-2 * u)))
        = 2 * (Real.exp (-2 * u) * g 0 -
            (Real.exp (-2 * u) * Real.exp (3 * u / 2)) * g u) /
          (1 - Real.exp (-2 * u)) := by
      field_simp [hden]
    rw [hsplit, he]
  change WeilArch.archXKernel g u = |f' u| • G (f u)
  rw [hR]
  rfl

/-- `x^{it/2} = exp(-i t (-log x / 2))` for `x > 0`. -/
lemma cpow_I_mul_eq_exp (x : ℝ) (hx : 0 < x) (t : ℝ) :
    (x : ℂ) ^ (Complex.I * (t : ℂ) / 2)
      = Complex.exp (-Complex.I * (t : ℂ) * ((-Real.log x / 2 : ℝ) : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le]
  congr 1
  push_cast
  ring

/-- The general `(0,1)`-kernel Fourier limit: for `F` smooth and compactly supported,
`(1/2π) ∫_{-T}^{T} (c + λ ∫_0^1 (1 - x^{it/2})/(1-x) dx) \hat F(t) dt`
converges to `c F(0) + λ ∫_0^1 (F(0) - F(-log x / 2))/(1-x) dx`. -/
lemma tendsto_arch_general {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F)
    (c lam : ℂ) :
    Tendsto (fun T : ℝ => (1 / (2 * Real.pi)) * ∫ t in (-T)..T,
      (c + lam * ∫ x in Set.Ioo (0 : ℝ) 1,
        (1 - (x : ℂ) ^ (Complex.I * (t : ℂ) / 2)) / (1 - (x : ℂ))) * fourierC F t)
      atTop (𝓝 (c * F 0 + lam * ∫ x in Set.Ioo (0 : ℝ) 1,
        (1 / (1 - (x : ℂ))) * (F 0 - F (-Real.log x / 2)))) := by
  set fC : ℝ → ℂ := fourierC F with hfCdef
  have hfC_cont : Continuous fC := fourierC_continuous hF hFc
  have hfC_int : Integrable fC := fourierC_integrable_of_contDiff_compact hF hFc
  have htfC_norm_int : Integrable (fun t : ℝ => |t| * ‖fC t‖) := by
    have h := (fourierC_mul_integrable hF hFc).norm
    refine h.congr ?_
    filter_upwards with t
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hlog_int : Integrable (fun x : ℝ => |Real.log x| / (2 * (1 - x)))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have h := (integrableOn_abs_log_div_one_sub).const_mul (1 / 2)
    refine h.congr ?_
    filter_upwards with x
    field_simp
  let K : ℝ → ℝ → ℂ := fun t x =>
    (1 - (x : ℂ) ^ (Complex.I * (t : ℂ) / 2)) / (1 - (x : ℂ))
  let B : ℝ → ℂ := fun T => (1 / (2 * Real.pi)) * ∫ t in (-T)..T, fC t
  let C : ℝ → ℝ → ℂ := fun T x =>
    (1 / (2 * Real.pi)) * ∫ t in (-T)..T, (x : ℂ) ^ (Complex.I * (t : ℂ) / 2) * fC t
  let G : ℝ → ℝ → ℂ := fun T x => (1 / (1 - (x : ℂ))) * (B T - C T x)
  let Ginf : ℝ → ℂ := fun x => (1 / (1 - (x : ℂ))) * (F 0 - F (-Real.log x / 2))
  -- Joint continuity of the kernel on `ℝ × (0,1)`.
  have hK_cont : ContinuousOn (fun p : ℝ × ℝ =>
      (1 - (p.2 : ℂ) ^ (Complex.I * (p.1 : ℂ) / 2)) / (1 - (p.2 : ℂ)))
      (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) := by
    intro p hp
    have hx0 : (0 : ℝ) < p.2 := hp.2.1
    have hcp : ContinuousAt (fun q : ℝ × ℝ => (q.2 : ℂ) ^ (Complex.I * (q.1 : ℂ) / 2)) p := by
      have h1 : ContinuousAt (fun q : ℝ × ℝ => ((q.2 : ℝ), Complex.I * (q.1 : ℂ) / 2)) p := by
        fun_prop
      have h2 := (Complex.continuousAt_ofReal_cpow p.2 (Complex.I * (p.1 : ℂ) / 2)
        (Or.inr (ne_of_gt hx0))).comp (f := fun q : ℝ × ℝ =>
          ((q.2 : ℝ), Complex.I * (q.1 : ℂ) / 2)) h1
      simpa [Function.comp_def] using h2
    have hnum : ContinuousAt (fun q : ℝ × ℝ =>
        1 - (q.2 : ℂ) ^ (Complex.I * (q.1 : ℂ) / 2)) p :=
      continuousAt_const.sub hcp
    have hden : ContinuousAt (fun q : ℝ × ℝ => 1 - (q.2 : ℂ)) p := by fun_prop
    have hne : (1 - (p.2 : ℂ)) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith [hp.2.2]
    exact (hnum.div hden hne).continuousWithinAt
  -- Integrability over the product for the Fubini step.
  have hK_bd_pow : ∀ (t x : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 →
      ‖K t x‖ ≤ |t| * (|Real.log x| / (2 * (1 - x))) := by
    intro t x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    have hden : ‖1 - (x : ℂ)‖ = 1 - x := by
      rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hnum := norm_one_sub_cpow_I x t hx0 hx1
    simp only [K]
    rw [norm_div, hden]
    calc ‖1 - (x : ℂ) ^ (Complex.I * (t : ℂ) / 2)‖ / (1 - x)
        ≤ (|t| * |Real.log x| / 2) / (1 - x) :=
          div_le_div_of_nonneg_right hnum (by linarith)
      _ = |t| * (|Real.log x| / (2 * (1 - x))) := by field_simp
  have hswap_int : ∀ T : ℝ, 0 ≤ T → Integrable
      (Function.uncurry (fun t x : ℝ => K t x * fC t))
      ((volume.restrict (Set.uIoc (-T) T)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    intro T hT
    have h1 : Integrable (fun t : ℝ => |t| * ‖fC t‖) (volume.restrict (Set.uIoc (-T) T)) :=
      htfC_norm_int.integrableOn
    have hprod := h1.mul_prod hlog_int
    have hmeas : AEStronglyMeasurable (Function.uncurry (fun t x : ℝ => K t x * fC t))
        ((volume.restrict (Set.uIoc (-T) T)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
      rw [Measure.prod_restrict]
      have hcont : ContinuousOn (Function.uncurry (fun t x : ℝ => K t x * fC t))
          (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) := by
        have hf' : ContinuousOn (fun p : ℝ × ℝ => fC p.1) (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) :=
          (hfC_cont.comp continuous_fst).continuousOn
        have hmul := hK_cont.mul hf'
        show ContinuousOn (fun p : ℝ × ℝ =>
          ((fun q : ℝ × ℝ => (1 - (q.2 : ℂ) ^ (Complex.I * (q.1 : ℂ) / 2)) /
            (1 - (q.2 : ℂ))) * fun q : ℝ × ℝ => fC q.1) p) (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1)
        exact hmul
      exact (hcont.mono (fun p hp => ⟨Set.mem_univ _, hp.2⟩)).aestronglyMeasurable
        (measurableSet_uIoc.prod measurableSet_Ioo)
    have hbound : ∀ᵐ p ∂((volume.restrict (Set.uIoc (-T) T)).prod
        (volume.restrict (Set.Ioo (0 : ℝ) 1))),
        ‖Function.uncurry (fun t x : ℝ => K t x * fC t) p‖ ≤
          (fun p : ℝ × ℝ => (|p.1| * ‖fC p.1‖) * (|Real.log p.2| / (2 * (1 - p.2)))) p := by
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod measurableSet_Ioo)] with p hp
      have h := hK_bd_pow p.1 p.2 hp.2
      simp only [Function.uncurry]
      rw [norm_mul]
      calc ‖K p.1 p.2‖ * ‖fC p.1‖
          ≤ (|p.1| * (|Real.log p.2| / (2 * (1 - p.2)))) * ‖fC p.1‖ := by gcongr
        _ = (|p.1| * ‖fC p.1‖) * (|Real.log p.2| / (2 * (1 - p.2))) := by ring
    exact hprod.mono' hmeas hbound
  -- Bound of the `x`-integral of the kernel.
  let A0 : ℝ := ∫ x in Set.Ioo (0 : ℝ) 1, |Real.log x| / (2 * (1 - x))
  have hA0_nonneg : 0 ≤ A0 := by
    apply setIntegral_nonneg measurableSet_Ioo
    intro x hx
    have h : 0 < 1 - x := by linarith [hx.2]
    positivity
  -- Measurability of `t ↦ ∫_0^1 K(t,x) dx`.
  have hJ_meas : AEStronglyMeasurable (fun t : ℝ => ∫ x in Set.Ioo (0 : ℝ) 1, K t x) volume := by
    have hmeas2 : AEStronglyMeasurable (Function.uncurry K)
        (volume.prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
      have hprod : ((volume : Measure ℝ).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)))
          = ((volume : Measure ℝ).prod volume).restrict (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [hprod]
      exact hK_cont.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioo)
    exact hmeas2.integral_prod_right'
  -- Bound of the `x`-integral of the kernel.
  have hK_bd : ∀ t : ℝ, ‖∫ x in Set.Ioo (0 : ℝ) 1, K t x‖ ≤ A0 * |t| := by
    intro t
    have hKx_int : Integrable (fun x : ℝ => K t x) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      have hs : 0 < (((2 : ℂ) + Complex.I * (t : ℂ)) / 2).re := by
        simp [Complex.add_re, Complex.mul_re]
      have h := GaussProof.integrableOn_one_sub_cpow_div (((2 : ℂ) + Complex.I * (t : ℂ)) / 2) hs
      refine h.congr_fun ?_ measurableSet_Ioo
      intro x hx
      show (1 - (x : ℂ) ^ (((2 : ℂ) + Complex.I * (t : ℂ)) / 2 - 1)) / (1 - (x : ℂ))
        = K t x
      have harg : ((2 : ℂ) + Complex.I * (t : ℂ)) / 2 - 1 = Complex.I * (t : ℂ) / 2 := by ring
      rw [harg]
    have hint_bound : Integrable (fun x : ℝ => |t| * (|Real.log x| / (2 * (1 - x))))
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := hlog_int.const_mul |t|
    calc ‖∫ x in Set.Ioo (0 : ℝ) 1, K t x‖
        ≤ ∫ x in Set.Ioo (0 : ℝ) 1, ‖K t x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Set.Ioo (0 : ℝ) 1, |t| * (|Real.log x| / (2 * (1 - x))) := by
          refine integral_mono_ae (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) hKx_int.norm hint_bound ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          exact hK_bd_pow t x hx
      _ = A0 * |t| := by
          rw [integral_const_mul]
          ring
  -- Pointwise `x`-continuity of `x^{it/2}`.
  have hpow_cont_x : ∀ x : ℝ, 0 < x →
      Continuous (fun t : ℝ => (x : ℂ) ^ (Complex.I * (t : ℂ) / 2)) := by
    intro x hx
    have h : (fun t : ℝ => (x : ℂ) ^ (Complex.I * (t : ℂ) / 2))
        = fun t : ℝ => Complex.exp (Complex.I * (t : ℂ) * Complex.log (x : ℂ) / 2) := by
      funext t
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hx))]
      congr 1
      ring
    rw [h]
    fun_prop
  -- Step 1: finite-`T` Fubini identity.
  have hStep1 : ∀ᶠ T : ℝ in atTop,
      (1 / (2 * Real.pi)) * ∫ t in (-T)..T,
        (c + lam * ∫ x in Set.Ioo (0 : ℝ) 1, K t x) * fC t
      = c * B T + lam * ∫ x in Set.Ioo (0 : ℝ) 1, G T x := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hFub := intervalIntegral_integral_swap (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
      (a := -T) (b := T) (f := fun t x : ℝ => K t x * fC t) (hswap_int T hT)
    have hInt1 : IntervalIntegrable (fun t : ℝ => fC t) volume (-T) T :=
      hfC_cont.intervalIntegrable _ _
    have hInt2 : IntervalIntegrable
        (fun t : ℝ => (∫ x in Set.Ioo (0 : ℝ) 1, K t x) * fC t) volume (-T) T := by
      have hmeas : AEStronglyMeasurable
          (fun t : ℝ => (∫ x in Set.Ioo (0 : ℝ) 1, K t x) * fC t) volume :=
        hJ_meas.mul hfC_cont.aestronglyMeasurable
      have hbound : ∀ᵐ t ∂(volume.restrict (Set.uIoc (-T) T)),
          ‖(∫ x in Set.Ioo (0 : ℝ) 1, K t x) * fC t‖ ≤ (A0 * T) * ‖fC t‖ := by
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
        rw [Set.uIoc_of_le (by linarith : -T ≤ T)] at ht
        have htabs : |t| ≤ T := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
        rw [norm_mul]
        calc ‖∫ x in Set.Ioo (0 : ℝ) 1, K t x‖ * ‖fC t‖
            ≤ (A0 * |t|) * ‖fC t‖ := by gcongr; exact hK_bd t
          _ ≤ (A0 * T) * ‖fC t‖ := by
              apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
              exact mul_le_mul_of_nonneg_left htabs hA0_nonneg
      have hint := (hfC_int.norm.integrableOn (s := Set.uIoc (-T) T)).const_mul (A0 * T)
      have hmeas' := hmeas.mono_measure (Measure.restrict_le_self (μ := volume) (s := Set.uIoc (-T) T))
      have hint2 : Integrable (fun t : ℝ => (∫ x in Set.Ioo (0 : ℝ) 1, K t x) * fC t)
          (volume.restrict (Set.uIoc (-T) T)) := Integrable.mono' hint hmeas' hbound
      refine ⟨?_, ?_⟩
      · have h := hint2
        rwa [Set.uIoc_of_le (by linarith : -T ≤ T)] at h
      · have hempty : Set.Ioc T (-T) = ∅ := Set.Ioc_eq_empty (by linarith)
        rw [hempty]
        exact integrableOn_empty
    have hlin : ∫ t in (-T)..T,
        (c + lam * ∫ x in Set.Ioo (0 : ℝ) 1, K t x) * fC t
        = (c * ∫ t in (-T)..T, fC t)
          + lam * (∫ t in (-T)..T, (∫ x in Set.Ioo (0 : ℝ) 1, K t x) * fC t) := by
      have h1 : ∫ t in (-T)..T,
          (c + lam * ∫ x in Set.Ioo (0 : ℝ) 1, K t x) * fC t
          = ∫ t in (-T)..T,
              (c * fC t + lam * ((∫ x in Set.Ioo (0 : ℝ) 1, K t x) * fC t)) :=
        intervalIntegral.integral_congr (fun t _ => by ring)
      have h2 : ∫ t in (-T)..T,
              (c * fC t + lam * ((∫ x in Set.Ioo (0 : ℝ) 1, K t x) * fC t))
          = (∫ t in (-T)..T, c * fC t)
              + (∫ t in (-T)..T, lam * ((∫ x in Set.Ioo (0 : ℝ) 1, K t x) * fC t)) :=
        intervalIntegral.integral_add (hInt1.const_mul c) (hInt2.const_mul lam)
      have e1 : (∫ t in (-T)..T, c * fC t) = c * (∫ t in (-T)..T, fC t) :=
        intervalIntegral.integral_const_mul c fC
      have e2 : (∫ t in (-T)..T, lam * ((∫ x in Set.Ioo (0 : ℝ) 1, K t x) * fC t))
          = lam * (∫ t in (-T)..T, (∫ x in Set.Ioo (0 : ℝ) 1, K t x) * fC t) :=
        intervalIntegral.integral_const_mul lam
          (fun t => (∫ x in Set.Ioo (0 : ℝ) 1, K t x) * fC t)
      rw [h1, h2, e1, e2]
    have hI2 : ∫ t in (-T)..T, (∫ x in Set.Ioo (0 : ℝ) 1, K t x) * fC t
        = ∫ x in Set.Ioo (0 : ℝ) 1, ∫ t in (-T)..T, K t x * fC t := by
      rw [← hFub]
      apply intervalIntegral.integral_congr
      intro t _
      exact (integral_mul_const (fC t) (fun x : ℝ => K t x)).symm
    have hInner : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        ∫ t in (-T)..T, K t x * fC t
          = (1 / (1 - (x : ℂ))) * ((∫ t in (-T)..T, fC t)
              - ∫ t in (-T)..T, (x : ℂ) ^ (Complex.I * (t : ℂ) / 2) * fC t) := by
      intro x hx
      have hxne : (1 - (x : ℂ)) ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        simp at this
        linarith [hx.2]
      have hcontx := hpow_cont_x x hx.1
      have h2 : IntervalIntegrable
          (fun t : ℝ => (x : ℂ) ^ (Complex.I * (t : ℂ) / 2) * fC t) volume (-T) T :=
        (hcontx.mul hfC_cont).intervalIntegrable _ _
      have hpt : ∀ t ∈ Set.uIcc (-T) T, K t x * fC t
          = (1 / (1 - (x : ℂ))) * (fC t - (x : ℂ) ^ (Complex.I * (t : ℂ) / 2) * fC t) := by
        intro t _
        simp only [K]
        field_simp [hxne]
      rw [intervalIntegral.integral_congr hpt]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hInt1 h2]
    have hmul : (1 / (2 * Real.pi)) * ∫ t in (-T)..T,
        (c + lam * ∫ x in Set.Ioo (0 : ℝ) 1, K t x) * fC t
        = c * B T + lam * ((1 / (2 * Real.pi)) *
            ∫ x in Set.Ioo (0 : ℝ) 1, ∫ t in (-T)..T, K t x * fC t) := by
      rw [hlin]
      simp only [B]
      rw [hI2]
      have hmul' : (1 / (2 * Real.pi)) *
            (c * (∫ t in (-T)..T, fC t) +
              lam * (∫ x in Set.Ioo (0 : ℝ) 1, ∫ t in (-T)..T, K t x * fC t))
          = c * ((1 / (2 * Real.pi)) * ∫ t in (-T)..T, fC t)
            + lam * ((1 / (2 * Real.pi)) *
                ∫ x in Set.Ioo (0 : ℝ) 1, ∫ t in (-T)..T, K t x * fC t) := by
        ring
      rw [hmul']
    rw [hmul]
    have hgoal : ((1 / (2 * Real.pi)) *
        ∫ x in Set.Ioo (0 : ℝ) 1, ∫ t in (-T)..T, K t x * fC t)
        = ∫ x in Set.Ioo (0 : ℝ) 1, G T x := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      change (1 / (2 * Real.pi)) * ∫ t in (-T)..T, K t x * fC t = G T x
      rw [hInner x hx]
      simp only [G, B, C]
      ring
    rw [hgoal]
  -- Step 2: dominated convergence as `T → ∞`.
  have hB_lim : Tendsto B atTop (𝓝 (F 0)) := by
    have h := tendsto_fourierC_inv hF hFc 0
    simpa [B, fC] using h
  have hC_lim : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun T => C T x) atTop (𝓝 (F (-Real.log x / 2))) := by
    intro x hx
    have h := tendsto_fourierC_inv hF hFc (-Real.log x / 2)
    refine h.congr ?_
    intro T
    simp only [C, fC]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    simp only [cpow_I_mul_eq_exp x hx.1 t]
    ring
  have hG_conv : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      Tendsto (fun T : ℝ => G T x) atTop (𝓝 (Ginf x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h := (hB_lim.sub (hC_lim x hx)).const_mul (1 / (1 - (x : ℂ)))
    simpa [G, Ginf] using h
  let M : ℝ := (1 / (2 * Real.pi)) * ∫ t : ℝ, |t| * ‖fC t‖
  have hM_nonneg : 0 ≤ M := by
    apply mul_nonneg (by positivity)
    exact integral_nonneg (fun t => by positivity)
  have hBC_bound : ∀ T : ℝ, 0 ≤ T → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ‖B T - C T x‖ ≤ (|Real.log x| / 2) * M := by
    intro T hT x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    have hInt1 : IntervalIntegrable (fun t : ℝ => fC t) volume (-T) T :=
      hfC_cont.intervalIntegrable _ _
    have hcontx := hpow_cont_x x hx0
    have hInt2 : IntervalIntegrable
        (fun t : ℝ => (x : ℂ) ^ (Complex.I * (t : ℂ) / 2) * fC t) volume (-T) T :=
      (hcontx.mul hfC_cont).intervalIntegrable _ _
    have hBminusC : B T - C T x
        = (1 / (2 * Real.pi)) * ∫ t in (-T)..T,
            (1 - (x : ℂ) ^ (Complex.I * (t : ℂ) / 2)) * fC t := by
      simp only [B, C]
      rw [← mul_sub, ← intervalIntegral.integral_sub hInt1 hInt2]
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      ring
    rw [hBminusC, norm_mul]
    have hfac : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one]
      have h2 : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
        rw [norm_mul]
        have hpi : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [hpi, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      rw [h2]
    rw [hfac]
    have hbd : ∀ t : ℝ,
        ‖(1 - (x : ℂ) ^ (Complex.I * (t : ℂ) / 2)) * fC t‖
          ≤ (|Real.log x| / 2) * (|t| * ‖fC t‖) := by
      intro t
      rw [norm_mul]
      have h1 := norm_one_sub_cpow_I x t hx0 hx1
      calc ‖1 - (x : ℂ) ^ (Complex.I * (t : ℂ) / 2)‖ * ‖fC t‖
          ≤ (|t| * |Real.log x| / 2) * ‖fC t‖ := by gcongr
        _ = (|Real.log x| / 2) * (|t| * ‖fC t‖) := by ring
    have hint_bound : Integrable (fun t : ℝ => (|Real.log x| / 2) * (|t| * ‖fC t‖))
        (volume.restrict (Set.uIoc (-T) T)) := (htfC_norm_int.integrableOn).const_mul _
    have hstep1 : ‖∫ t in (-T)..T, (1 - (x : ℂ) ^ (Complex.I * (t : ℂ) / 2)) * fC t‖
        ≤ (|Real.log x| / 2) * ∫ t : ℝ, |t| * ‖fC t‖ := by
      have h := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := -T) (b := T)
        (f := fun t : ℝ => (1 - (x : ℂ) ^ (Complex.I * (t : ℂ) / 2)) * fC t) (by linarith : -T ≤ T)
      have h2 : ∫ t in (-T)..T, ‖(1 - (x : ℂ) ^ (Complex.I * (t : ℂ) / 2)) * fC t‖
          ≤ ∫ t in (-T)..T, (|Real.log x| / 2) * (|t| * ‖fC t‖) := by
        apply intervalIntegral.integral_mono_on (by linarith : -T ≤ T)
        · exact ((continuous_const.sub hcontx).mul hfC_cont).norm.intervalIntegrable _ _
        · refine ⟨?_, ?_⟩
          · have h := hint_bound
            rwa [Set.uIoc_of_le (by linarith : -T ≤ T)] at h
          · have hempty : Set.Ioc T (-T) = ∅ := Set.Ioc_eq_empty (by linarith)
            rw [hempty]
            exact integrableOn_empty
        · intro t ht
          exact hbd t
      have h3 : ∫ t in (-T)..T, (|Real.log x| / 2) * (|t| * ‖fC t‖)
          = (|Real.log x| / 2) * ∫ t in (-T)..T, |t| * ‖fC t‖ :=
        intervalIntegral.integral_const_mul _ _
      have h4 : ∫ t in (-T)..T, |t| * ‖fC t‖ ≤ ∫ t : ℝ, |t| * ‖fC t‖ := by
        rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
        have hmono := setIntegral_mono_set (μ := volume)
          (f := fun t : ℝ => |t| * ‖fC t‖) (s := Set.Ioc (-T) T) (t := Set.univ)
          (htfC_norm_int.integrableOn (s := Set.univ))
          (Eventually.of_forall (fun t => by positivity))
          (Eventually.of_forall (fun t _ => trivial))
        simpa only [Measure.restrict_univ] using hmono
      calc ‖∫ t in (-T)..T, (1 - (x : ℂ) ^ (Complex.I * (t : ℂ) / 2)) * fC t‖
          ≤ ∫ t in (-T)..T, ‖(1 - (x : ℂ) ^ (Complex.I * (t : ℂ) / 2)) * fC t‖ := h
        _ ≤ ∫ t in (-T)..T, (|Real.log x| / 2) * (|t| * ‖fC t‖) := h2
        _ = (|Real.log x| / 2) * ∫ t in (-T)..T, |t| * ‖fC t‖ := h3
        _ ≤ (|Real.log x| / 2) * ∫ t : ℝ, |t| * ‖fC t‖ := by
            apply mul_le_mul_of_nonneg_left h4 (by positivity)
    calc (1 / (2 * Real.pi)) *
          ‖∫ t in (-T)..T, (1 - (x : ℂ) ^ (Complex.I * (t : ℂ) / 2)) * fC t‖
        ≤ (1 / (2 * Real.pi)) * ((|Real.log x| / 2) * ∫ t : ℝ, |t| * ‖fC t‖) := by
          apply mul_le_mul_of_nonneg_left hstep1 (by positivity)
      _ = (|Real.log x| / 2) * M := by simp only [M]; ring
  have hG_bound : ∀ᶠ T : ℝ in atTop, ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ‖G T x‖ ≤ M * (|Real.log x| / (2 * (1 - x))) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hxne : ‖(1 : ℂ) - (x : ℂ)‖ = 1 - x := by
      rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hx.2])]
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    simp only [G]
    rw [norm_mul, norm_div, hxne, norm_one]
    have h := hBC_bound T hT x hx
    calc 1 / (1 - x) * ‖B T - C T x‖
        ≤ 1 / (1 - x) * ((|Real.log x| / 2) * M) := by gcongr
      _ = M * (|Real.log x| / (2 * (1 - x))) := by
          field_simp [hx1.ne']
  have hG_meas : ∀ᶠ T : ℝ in atTop,
      AEStronglyMeasurable (G T) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hCmeas : AEStronglyMeasurable (fun x : ℝ => C T x)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      have hjoint : AEStronglyMeasurable
          (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (Complex.I * (p.2 : ℂ) / 2) * fC p.2)
          ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.uIoc (-T) T))) := by
        rw [Measure.prod_restrict]
        have hcont : ContinuousOn (fun p : ℝ × ℝ =>
            (p.1 : ℂ) ^ (Complex.I * (p.2 : ℂ) / 2) * fC p.2)
            (Set.Ioo (0 : ℝ) 1 ×ˢ Set.uIoc (-T) T) := by
          have hbase : ContinuousOn (fun p : ℝ × ℝ =>
              (p.1 : ℂ) ^ (Complex.I * (p.2 : ℂ) / 2)) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
            intro p hp
            have hx : p.1 ≠ 0 := ne_of_gt hp.1
            have hcp : ContinuousAt (fun q : ℝ × ℝ =>
                (q.1 : ℂ) ^ (Complex.I * (q.2 : ℂ) / 2)) p := by
              have h1 : ContinuousAt (fun q : ℝ × ℝ =>
                  ((q.1 : ℝ), Complex.I * (q.2 : ℂ) / 2)) p := by fun_prop
              have h2 := (Complex.continuousAt_ofReal_cpow p.1 (Complex.I * (p.2 : ℂ) / 2)
                (Or.inr hx)).comp (f := fun q : ℝ × ℝ =>
                  ((q.1 : ℝ), Complex.I * (q.2 : ℂ) / 2)) h1
              simpa [Function.comp_def] using h2
            exact hcp.continuousWithinAt
          have hmono : Set.Ioo (0 : ℝ) 1 ×ˢ Set.uIoc (-T) T ⊆
              Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) :=
            fun p hp => ⟨hp.1.1, Set.mem_univ _⟩
          have hf' : ContinuousOn (fun p : ℝ × ℝ => fC p.2)
              (Set.Ioo (0 : ℝ) 1 ×ˢ Set.uIoc (-T) T) :=
            (hfC_cont.comp continuous_snd).continuousOn
          have hm := (hbase.mono hmono).mul hf'
          have heq : ((fun p : ℝ × ℝ => (p.1 : ℂ) ^ (Complex.I * (p.2 : ℂ) / 2)) *
              fun p : ℝ × ℝ => fC p.2) =
              fun p : ℝ × ℝ => (p.1 : ℂ) ^ (Complex.I * (p.2 : ℂ) / 2) * fC p.2 := by
            funext p; rfl
          rw [heq] at hm
          exact hm
        exact hcont.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_uIoc)
      have hI := hjoint.integral_prod_right'
      have hct : ∀ x : ℝ, C T x = (1 / (2 * Real.pi)) *
          ∫ t : ℝ, (x : ℂ) ^ (Complex.I * (t : ℂ) / 2) * fC t ∂(volume.restrict (Set.uIoc (-T) T)) := by
        intro x
        simp only [C]
        congr 1
        rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
        rw [Set.uIoc_of_le (by linarith : -T ≤ T)]
      have hfun : (fun x : ℝ => C T x) = fun x : ℝ => (1 / (2 * Real.pi)) *
          ∫ t : ℝ, (x : ℂ) ^ (Complex.I * (t : ℂ) / 2) * fC t ∂(volume.restrict (Set.uIoc (-T) T)) := by
        funext x; exact hct x
      rw [hfun]
      exact hI.const_mul _
    have hBmeas : AEStronglyMeasurable (fun x : ℝ => B T) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      aestronglyMeasurable_const
    have hsub := hBmeas.sub hCmeas
    have hdiv : AEStronglyMeasurable (fun x : ℝ => (1 / (1 - (x : ℂ)))) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      apply ContinuousOn.aestronglyMeasurable
      · intro x hx
        have hne : (1 - (x : ℂ)) ≠ 0 := by
          intro h0
          have := congrArg Complex.re h0
          simp at this
          linarith [hx.2]
        have hcont : ContinuousAt (fun y : ℝ => (1 : ℂ) / (1 - (y : ℂ))) x :=
          continuousAt_const.div (by fun_prop) hne
        exact hcont.continuousWithinAt
      · exact measurableSet_Ioo
    exact hdiv.mul hsub
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
    (F := fun T x => G T x) (f := Ginf)
    (bound := fun x => M * (|Real.log x| / (2 * (1 - x))))
    hG_meas hG_bound (hlog_int.const_mul M) hG_conv
  -- Assemble.
  have hlim : Tendsto (fun T : ℝ => c * B T + lam * ∫ x in Set.Ioo (0 : ℝ) 1, G T x)
      atTop (𝓝 (c * F 0 + lam * ∫ x in Set.Ioo (0 : ℝ) 1, Ginf x)) := by
    exact (hB_lim.const_mul c).add (hDCT.const_mul lam)
  exact hlim.congr' (hStep1.mono (fun T hT => hT.symm))

/-- **Unconditional evaluation of the archimedean `Re s = 2` limit**. -/
theorem archimedeanRe2Limit : ArchimedeanRe2Limit := by
  intro g hg
  have hF : ContDiff ℝ ∞ (Fc g 2) := Fc_contDiff hg 2
  have hFc : HasCompactSupport (Fc g 2) := Fc_hasCompactSupport hg 2
  set c0 : ℂ := -(1 / 2 : ℂ) * (Complex.log (Real.pi : ℂ) +
    (Real.eulerMascheroniConstant : ℂ)) with hc0
  have hgen := tendsto_arch_general hF hFc c0 (1 / 2 : ℂ)
  have hfun : (fun T : ℝ => (1 / (2 * Real.pi)) * ∫ t in (-T)..T,
      (-(1 / 2 : ℂ) * Complex.log (Real.pi : ℂ) +
        (1 / 2 : ℂ) * Complex.digamma ((2 + Complex.I * (t : ℂ)) / 2)) *
          Phi g (2 + Complex.I * (t : ℂ)))
      = fun T : ℝ => (1 / (2 * Real.pi)) * ∫ t in (-T)..T,
          (c0 + (1 / 2 : ℂ) * ∫ x in Set.Ioo (0 : ℝ) 1,
            (1 - (x : ℂ) ^ (Complex.I * (t : ℂ) / 2)) / (1 - (x : ℂ))) *
            fourierC (Fc g 2) t := by
    funext T
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    have hPhi : Phi g (2 + Complex.I * (t : ℂ)) = fourierC (Fc g 2) t := by
      have := Phi_eq_fourierC g 2 t
      simpa using this
    rw [archRe2_kernel_eq t, hPhi]
  rw [hfun]
  -- Identify the limit with `(1/2) archIntegral g` by the substitution `x = exp(-2u)`.
  have hlim_eq : c0 * (Fc g 2) 0 + (1 / 2 : ℂ) * ∫ x in Set.Ioo (0 : ℝ) 1,
      (1 / (1 - (x : ℂ))) * ((Fc g 2) 0 - (Fc g 2) (-Real.log x / 2))
      = (1 / 2 : ℂ) * (archIntegral g : ℂ) := by
    let Gc : ℝ → ℂ := fun x =>
      (1 / (1 - (x : ℂ))) * ((Fc g 2) 0 - (Fc g 2) (-Real.log x / 2))
    let f : ℝ → ℝ := fun u => Real.exp (-2 * u)
    let f' : ℝ → ℝ := fun u => -2 * Real.exp (-2 * u)
    have himage : f '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨Real.exp_pos _, ?_⟩
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.mpr (by linarith [Set.mem_Ioi.mp hu])
      · intro hx
        refine ⟨-(Real.log x) / 2, ?_, ?_⟩
        · show (0 : ℝ) < -(Real.log x) / 2
          have := Real.log_neg hx.1 hx.2
          linarith
        · simp only [f]
          rw [show -2 * (-(Real.log x) / 2) = Real.log x by ring, Real.exp_log hx.1]
    have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f (f' u) (Set.Ioi (0 : ℝ)) u := by
      intro u hu
      have hlin : HasDerivAt (fun y : ℝ => -2 * y) (-2) u := by
        simpa using (hasDerivAt_id u).const_mul (-2)
      have hexp := hlin.exp
      simpa [f, f', mul_comm] using hexp.hasDerivWithinAt
    have hinj : Set.InjOn f (Set.Ioi (0 : ℝ)) := by
      intro u hu v hv huv
      have h := Real.exp_injective huv
      linarith
    have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Set.Ioi (0 : ℝ)) (f := f) (f' := f') measurableSet_Ioi hderiv hinj Gc
    rw [himage] at hsub
    have hpt : ∀ u ∈ Set.Ioi (0 : ℝ),
        |f' u| • Gc (f u) = ((WeilArch.archXKernel g u : ℝ) : ℂ) := by
      intro u hu
      have hu0 : 0 < u := hu
      have hexp_pos : 0 < Real.exp (-2 * u) := Real.exp_pos _
      have hlog : Real.log (Real.exp (-2 * u)) = -2 * u := Real.log_exp _
      have hFc0 : (Fc g 2) 0 = (g 0 : ℂ) := Fc_zero (g := g) 2
      have hFcu : (Fc g 2) (-Real.log (f u) / 2) =
          ((Real.exp (3 * u / 2) * g u : ℝ) : ℂ) := by
        have hu' : -Real.log (f u) / 2 = u := by
          simp only [f, hlog]; ring
        rw [hu']
        simp only [Fc]
        push_cast
        ring
      have hlt : Real.exp (-2 * u) < 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.mpr (by linarith)
      have hneR : (1 : ℝ) - Real.exp (-2 * u) ≠ 0 := by linarith
      have hfu : f u = Real.exp (-2 * u) := rfl
      have hGc : Gc (f u) =
          (((1 / (1 - Real.exp (-2 * u))) *
            (g 0 - Real.exp (3 * u / 2) * g u) : ℝ) : ℂ) := by
        simp only [Gc, hFc0, hFcu]
        have hfu' : (f u : ℂ) = ((Real.exp (-2 * u) : ℝ) : ℂ) := rfl
        rw [hfu']
        push_cast
        ring
      have habs : |f' u| = 2 * Real.exp (-2 * u) := by
        simp only [f', f]
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hexp_pos]
      have hpt_real : |f' u| * ((1 / (1 - Real.exp (-2 * u))) *
            (g 0 - Real.exp (3 * u / 2) * g u)) = WeilArch.archXKernel g u := by
        have he : Real.exp (-(u * 2)) * Real.exp (u * (3 / 2)) = Real.exp (u * (-1 / 2)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [habs]
        unfold WeilArch.archXKernel
        field_simp [hneR]
        ring_nf
        rw [he]
        ring
      rw [hGc, Complex.real_smul, ← Complex.ofReal_mul, hpt_real]
    have hcongr : ∫ u in Set.Ioi (0 : ℝ), |f' u| • Gc (f u)
        = ∫ u in Set.Ioi (0 : ℝ), ((WeilArch.archXKernel g u : ℝ) : ℂ) := by
      apply setIntegral_congr_fun measurableSet_Ioi hpt
    have hreal : ∫ u in Set.Ioi (0 : ℝ), ((WeilArch.archXKernel g u : ℝ) : ℂ)
        = ((∫ u in Set.Ioi (0 : ℝ), WeilArch.archXKernel g u : ℝ) : ℂ) := by
      have h := Complex.ofRealCLM.integral_comp_comm (μ := volume.restrict (Set.Ioi (0 : ℝ)))
        (φ := fun u => WeilArch.archXKernel g u) (WeilArch.integrable_archXKernel hg)
      simpa using h
    have hstart : c0 * (Fc g 2) 0 + (1 / 2 : ℂ) * ∫ x in Set.Ioo (0 : ℝ) 1,
        (1 / (1 - (x : ℂ))) * ((Fc g 2) 0 - (Fc g 2) (-Real.log x / 2))
        = c0 * (g 0 : ℂ) + (1 / 2 : ℂ) * ∫ x in Set.Ioo (0 : ℝ) 1, Gc x := by
      simp only [Gc, Fc_zero (g := g) 2]
    have hgoal : c0 * (g 0 : ℂ) + (1 / 2 : ℂ) * ∫ x in Set.Ioo (0 : ℝ) 1, Gc x
        = (1 / 2 : ℂ) * (archIntegral g : ℂ) := by
      rw [hsub, hcongr, hreal, WeilArch.archIntegral_eq_gauss_eval hg WeilArch.gaussDigamma]
      simp only [c0]
      push_cast
      rw [Complex.ofReal_log Real.pi_pos.le]
      ring
    rw [hstart, hgoal]
  rw [hlim_eq] at hgen
  exact hgen

end WeilHadamard
