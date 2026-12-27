import Contour
import GaussDigammaProof

open Real Filter MeasureTheory Complex Metric
open scoped Topology BigOperators ContDiff FourierTransform

open Classical

namespace WeilCritLineRe

open WeilEF WeilContour

/-! ## Elementary bound on the archimedean kernel and on `Re ψ(1/4 + i t/2)` -/

private lemma exp_neg_deriv (z : ℝ) : deriv (fun z : ℝ => Real.exp (-z)) z = -Real.exp (-z) := by
  have h : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-z)) z := by
    have h : HasDerivAt (fun z : ℝ => -z) (-1) z := (hasDerivAt_id z).neg
    have h2 := h.exp
    convert h2 using 1
    ring
  exact h.deriv

private lemma exp_neg_sub_exp_neg_abs_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-y) - Real.exp (-x)| ≤ |y - x| := by
  have hdiff : ∀ z ∈ Set.Ici (0:ℝ), DifferentiableAt ℝ (fun z : ℝ => Real.exp (-z)) z := by
    intro z _
    exact ((hasDerivAt_id z).neg.exp).differentiableAt
  have hbound : ∀ z ∈ Set.Ici (0:ℝ), ‖deriv (fun z : ℝ => Real.exp (-z)) z‖ ≤ (1:ℝ) := by
    intro z hz
    rw [exp_neg_deriv]
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ici.mp hz])
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun z : ℝ => Real.exp (-z))
    (s := Set.Ici (0:ℝ)) (C := (1:ℝ)) hdiff hbound (convex_Ici 0) hx hy
  simpa [Real.norm_eq_abs] using h

private lemma one_sub_cos_le_sq_div_two (y : ℝ) : 1 - Real.cos y ≤ y^2 / 2 := by
  have h : 1 - Real.cos y = 2 * (Real.sin (y/2))^2 := by
    have h2 : Real.cos (y/2)^2 + Real.sin (y/2)^2 = 1 := Real.cos_sq_add_sin_sq (y/2)
    have h3 := Real.cos_two_mul (y/2)
    rw [show 2 * (y/2) = y by ring] at h3
    nlinarith [h3, h2]
  rw [h]
  have hsin : |Real.sin (y/2)| ≤ |y/2| := Real.abs_sin_le_abs
  have hsq : (Real.sin (y/2))^2 ≤ (y/2)^2 := by
    have := sq_le_sq.mpr hsin
    simpa [sq_abs] using this
  nlinarith [hsq]

private lemma one_sub_exp_neg_ge {x : ℝ} (hx : 0 ≤ x) : 2*x/(1+2*x) ≤ 1 - Real.exp (-2*x) := by
  have h1 : 1 + 2*x ≤ Real.exp (2*x) := by
    simpa [add_comm] using Real.add_one_le_exp (2*x)
  have hpos : 0 < 1 + 2*x := by linarith
  have h2 : Real.exp (-2*x) ≤ 1 / (1 + 2*x) := by
    rw [show (-2*x : ℝ) = -(2*x) by ring, Real.exp_neg]
    simpa only [one_div] using inv_anti₀ hpos h1
  have h3 : 1 - 1/(1+2*x) = 2*x/(1+2*x) := by
    field_simp
    ring
  linarith

private lemma den_pos {x : ℝ} (hx : 0 < x) : 0 < 1 - Real.exp (-2*x) := by
  have h1 := one_sub_exp_neg_ge (x := x) hx.le
  have h2 : 0 < 2*x/(1+2*x) := by positivity
  linarith

private lemma K_abs_le (t x : ℝ) (hx : 0 < x) :
    |2 * (Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)) / (1 - Real.exp (-2*x))|
      ≤ 100 * (1 + t^2) * Real.exp (-x/2) := by
  have hexp_pos : 0 < Real.exp (-x/2) := Real.exp_pos _
  have hden_pos : 0 < 1 - Real.exp (-2*x) := den_pos hx
  have hnum : |Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)|
      ≤ (3/2)*x + t^2 * x^2 := by
    calc |Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)|
        = |(Real.exp (-2*x) - Real.exp (-x/2)) + Real.exp (-x/2) * (1 - Real.cos (t*x))| := by
            congr 1; ring
      _ ≤ |Real.exp (-2*x) - Real.exp (-x/2)| + |Real.exp (-x/2) * (1 - Real.cos (t*x))| := abs_add_le _ _
      _ ≤ (3/2)*x + t^2 * x^2 := by
          have h1 : |Real.exp (-2*x) - Real.exp (-x/2)| ≤ (3/2)*x := by
            have h := exp_neg_sub_exp_neg_abs_le (x := x/2) (y := 2*x) (by positivity) (by positivity)
            have h2 : 2*x - x/2 = (3/2)*x := by ring
            rw [h2, abs_of_nonneg (by positivity : (0:ℝ) ≤ (3/2)*x)] at h
            convert h using 2 <;> ring
          have h2 : |Real.exp (-x/2) * (1 - Real.cos (t*x))| ≤ t^2 * x^2 := by
            rw [abs_mul, abs_of_pos hexp_pos]
            have hcos : 0 ≤ 1 - Real.cos (t*x) := by linarith [Real.cos_le_one (t*x)]
            rw [abs_of_nonneg hcos]
            have hle := one_sub_cos_le_sq_div_two (t*x)
            have hexp_le : Real.exp (-x/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have hml := mul_le_mul hexp_le hle (by linarith [Real.cos_le_one (t*x)])
              (by norm_num : (0:ℝ) ≤ 1)
            nlinarith
          linarith
  have hcore : 2 * |Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)| / (1 - Real.exp (-2*x))
      = 2 * (|Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)| / (1 - Real.exp (-2*x))) := by ring
  rw [abs_div, abs_mul, abs_of_pos hden_pos, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  by_cases hx1 : x ≤ 1
  · have hden_ge : (2/3)*x ≤ 1 - Real.exp (-2*x) := by
      have h := one_sub_exp_neg_ge hx.le
      have : (2/3)*x ≤ 2*x/(1+2*x) := by
        rw [le_div_iff₀ (by positivity : (0:ℝ) < 1+2*x)]
        nlinarith
      linarith
    have hcore' : 2 * |Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)| / (1 - Real.exp (-2*x))
        ≤ (3/2) * (3 + 2*t^2) := by
      rw [div_le_iff₀ hden_pos]
      have hb : 2 * |Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)| ≤ 3*x + 2*t^2*x^2 := by
        linarith
      calc 2 * |Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)|
          ≤ 3*x + 2*t^2*x^2 := hb
        _ = x * (3 + 2*t^2*x) := by ring
        _ ≤ x * (3 + 2*t^2) := by
            apply mul_le_mul_of_nonneg_left _ hx.le
            nlinarith [sq_nonneg t, hx1]
        _ ≤ ((3/2)*(3+2*t^2)) * (1 - Real.exp (-2*x)) := by
            have hpos : 0 ≤ (3/2)*(3+2*t^2) := by positivity
            have h := mul_le_mul_of_nonneg_left hden_ge hpos
            nlinarith [h]
    have hexp_ge : (1/2:ℝ) ≤ Real.exp (-x/2) := by
      have h : Real.exp (-1/2) ≤ Real.exp (-x/2) := by
        apply Real.exp_le_exp.mpr; linarith
      have h2 : (1/2:ℝ) ≤ Real.exp (-1/2) := by
        have h3 := Real.add_one_le_exp (-(1/2))
        linarith
      linarith
    calc 2 * |Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)| / (1 - Real.exp (-2*x))
        ≤ (3/2) * (3 + 2*t^2) := hcore'
      _ ≤ 100 * (1 + t^2) * Real.exp (-x/2) := by
          have ht : 0 ≤ t^2 := sq_nonneg t
          nlinarith
  · push Not at hx1
    have hden_ge : (1/2:ℝ) ≤ 1 - Real.exp (-2*x) := by
      have h1 : Real.exp (-2*x) ≤ Real.exp (-2) := by
        apply Real.exp_le_exp.mpr; linarith
      have h2 : Real.exp (-2) ≤ 1/2 := by
        have h3 : (2:ℝ) ≤ Real.exp 2 := by
          have := Real.add_one_le_exp (2:ℝ); linarith
        rw [show (-2:ℝ) = -(2:ℝ) by norm_num, Real.exp_neg]
        have h4 := inv_anti₀ (by norm_num : (0:ℝ) < 2) h3
        simpa [one_div] using h4
      linarith
    have hnum2 : |Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)| ≤ 2 * Real.exp (-x/2) := by
      calc |Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)|
          ≤ |Real.exp (-2*x)| + |Real.exp (-x/2) * Real.cos (t*x)| := abs_sub _ _
        _ ≤ Real.exp (-x/2) + Real.exp (-x/2) := by
            have h1 : |Real.exp (-2*x)| = Real.exp (-2*x) := abs_of_pos (Real.exp_pos _)
            have h2 : |Real.exp (-x/2) * Real.cos (t*x)| = Real.exp (-x/2) * |Real.cos (t*x)| := by
              rw [abs_mul, abs_of_pos hexp_pos]
            rw [h1, h2]
            have hcosle : |Real.cos (t*x)| ≤ 1 := Real.abs_cos_le_one (t*x)
            have hexp_le : Real.exp (-2*x) ≤ Real.exp (-x/2) := by
              apply Real.exp_le_exp.mpr; linarith
            nlinarith [mul_le_mul_of_nonneg_left hcosle hexp_pos.le]
        _ = 2 * Real.exp (-x/2) := by ring
    have hcore' : 2 * |Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)| / (1 - Real.exp (-2*x))
        ≤ 8 * Real.exp (-x/2) := by
      rw [div_le_iff₀ hden_pos]
      nlinarith [hnum2, hexp_pos, hden_ge]
    calc 2 * |Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)| / (1 - Real.exp (-2*x))
        ≤ 8 * Real.exp (-x/2) := hcore'
      _ ≤ 100 * (1 + t^2) * Real.exp (-x/2) := by
          have ht : 0 ≤ t^2 := sq_nonneg t
          nlinarith [hexp_pos]

private lemma archK_abs_le_aux (t x : ℝ) (hx : 0 < x) :
    |GaussProof.archK t x| ≤ 100 * (1 + t^2) * Real.exp (-x/2) := by
  simpa [GaussProof.archK] using K_abs_le t x hx

private lemma continuousOn_archK :
    ContinuousOn (fun p : ℝ × ℝ => GaussProof.archK p.1 p.2)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  intro p hp
  have hx : 0 < p.2 := hp.2
  have hnum : ContinuousAt
      (fun q : ℝ × ℝ => 2 * (Real.exp (-2 * q.2) - Real.exp (-q.2 / 2) * Real.cos (q.1 * q.2))) p := by
    fun_prop
  have hden : ContinuousAt (fun q : ℝ × ℝ => 1 - Real.exp (-2 * q.2)) p := by
    fun_prop
  have hdiv : ContinuousAt (fun q : ℝ × ℝ =>
      2 * (Real.exp (-2 * q.2) - Real.exp (-q.2 / 2) * Real.cos (q.1 * q.2)) /
        (1 - Real.exp (-2 * q.2))) p :=
    hnum.div hden (ne_of_gt (den_pos hx))
  simpa only [GaussProof.archK] using hdiv.continuousWithinAt

private lemma integrable_archK (t : ℝ) :
    Integrable (fun x : ℝ => GaussProof.archK t x) (volume.restrict (Set.Ioi 0)) := by
  have hx : Integrable (fun x : ℝ => 100 * (1 + t^2) * Real.exp (-x/2))
      (volume.restrict (Set.Ioi 0)) := by
    have h := exp_neg_integrableOn_Ioi (a := (0:ℝ)) (b := (1/2:ℝ)) (by norm_num)
    have hc := h.const_mul (100 * (1 + t^2))
    refine hc.congr ?_
    filter_upwards with x
    congr 2
    ring
  have hmeas : AEStronglyMeasurable (fun x : ℝ => GaussProof.archK t x)
      (volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro x hx
    have hnum : ContinuousAt
        (fun y : ℝ => 2 * (Real.exp (-2 * y) - Real.exp (-y / 2) * Real.cos (t * y))) x := by
      fun_prop
    have hden : ContinuousAt (fun y : ℝ => 1 - Real.exp (-2 * y)) x := by
      fun_prop
    have hdiv := hnum.div hden (ne_of_gt (den_pos hx))
    change ContinuousWithinAt (fun y : ℝ =>
      2 * (Real.exp (-2 * y) - Real.exp (-y / 2) * Real.cos (t * y)) /
        (1 - Real.exp (-2 * y))) (Set.Ioi 0) x
    exact hdiv.continuousWithinAt
  refine Integrable.mono' hx hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hxpos
  rw [Real.norm_eq_abs]
  exact archK_abs_le_aux t x hxpos

/-- Crude polynomial bound on the real part of the digamma function along `Re s = 1/4`. -/
lemma abs_re_digamma_le (t : ℝ) :
    |(Complex.digamma (1 / 4 + Complex.I * (t : ℂ) / 2)).re| ≤ 201 * (1 + t ^ 2) := by
  have harg : (1 / 4 + Complex.I * (t : ℂ) / 2) = (1 / 4 + (t / 2 : ℂ) * Complex.I) := by ring
  rw [harg, GaussProof.digamma_re_eq_archK_integral t]
  have hγ_abs : |Real.eulerMascheroniConstant| ≤ 1 := by
    have h0 := Real.one_half_lt_eulerMascheroniConstant
    have h1 := Real.eulerMascheroniConstant_lt_two_thirds
    rw [abs_of_pos (by linarith)]
    linarith
  have hint_exp : Integrable (fun x : ℝ => Real.exp (-x/2)) (volume.restrict (Set.Ioi 0)) := by
    have h := exp_neg_integrableOn_Ioi (a := (0:ℝ)) (b := (1/2:ℝ)) (by norm_num)
    refine h.congr ?_
    filter_upwards with x
    congr 1
    ring
  have hbound_const : Integrable (fun x : ℝ => 100 * (1 + t^2) * Real.exp (-x/2))
      (volume.restrict (Set.Ioi 0)) := hint_exp.const_mul _
  have hint_abs : Integrable (fun x : ℝ => |GaussProof.archK t x|)
      (volume.restrict (Set.Ioi 0)) := (integrable_archK t).abs
  have hint_arch : Integrable (fun x : ℝ => GaussProof.archK t x)
      (volume.restrict (Set.Ioi 0)) := integrable_archK t
  have hInt_exp : (∫ x : ℝ in Set.Ioi 0, Real.exp (-x/2)) = 2 := by
    have h1 : (fun x : ℝ => Real.exp (-x/2)) = fun x : ℝ => Real.exp ((-1/2 : ℝ) * x) := by
      ext x; congr 1; ring
    rw [h1, integral_exp_mul_Ioi (by norm_num : (-1/2 : ℝ) < 0) 0]
    norm_num
  have hInt_const : (∫ x : ℝ in Set.Ioi 0, 100 * (1 + t^2) * Real.exp (-x/2)) =
      200 * (1 + t^2) := by
    rw [integral_const_mul, hInt_exp]
    ring
  have hmono : (∫ x : ℝ in Set.Ioi 0, |GaussProof.archK t x|) ≤
      ∫ x : ℝ in Set.Ioi 0, 100 * (1 + t^2) * Real.exp (-x/2) := by
    apply integral_mono_of_nonneg (Eventually.of_forall (fun x => abs_nonneg _)) hbound_const
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact archK_abs_le_aux t x hx
  have hbound : |∫ x : ℝ in Set.Ioi 0, GaussProof.archK t x| ≤ 200 * (1 + t^2) := by
    calc |∫ x : ℝ in Set.Ioi 0, GaussProof.archK t x|
        ≤ ∫ x : ℝ in Set.Ioi 0, |GaussProof.archK t x| :=
          abs_integral_le_integral_abs (μ := volume.restrict (Set.Ioi 0))
      _ ≤ ∫ x : ℝ in Set.Ioi 0, 100 * (1 + t^2) * Real.exp (-x/2) := hmono
      _ = 200 * (1 + t^2) := hInt_const
  calc |-Real.eulerMascheroniConstant + ∫ x : ℝ in Set.Ioi 0, GaussProof.archK t x|
      ≤ |Real.eulerMascheroniConstant| + |∫ x : ℝ in Set.Ioi 0, GaussProof.archK t x| := by
        simpa [neg_add_eq_sub, abs_sub_comm] using abs_add_le (-Real.eulerMascheroniConstant)
          (∫ x : ℝ in Set.Ioi 0, GaussProof.archK t x)
    _ ≤ 1 + 200 * (1 + t^2) := by linarith
    _ ≤ 201 * (1 + t^2) := by nlinarith [sq_nonneg t]

/-! ## Fourier transform decay for compactly supported smooth functions -/

/-- Fourier transform in the convention of `WeilEF.fhat`. -/
lemma fhat_eq_fourier_weil (g : ℝ → ℝ) (t : ℝ) :
    WeilEF.fhat g (t : ℂ) = 𝓕 (fun x : ℝ => (g x : ℂ)) (-(t / (2 * Real.pi)) : ℝ) := by
  simp only [WeilEF.fhat]
  rw [fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  rw [RCLike.inner_apply, smul_eq_mul]
  simp only [starRingEnd_apply, star_trivial]
  have h : (-2 * Real.pi * (-(t / (2 * Real.pi)) * x) : ℝ) = x * t := by
    field_simp
  have hex : (↑(-2 * Real.pi * (-(t / (2 * Real.pi)) * x) : ℝ) : ℂ) * Complex.I =
      Complex.I * (t : ℂ) * x := by
    rw [h]; push_cast; ring
  rw [hex]; ring

/-- `(1+t^2) ‖fhat g t‖` is integrable for `g ∈ C_c^∞`. -/
lemma integrable_fhat_norm_pow2_weil {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Integrable (fun t : ℝ => (1 + t^2) * ‖WeilEF.fhat g (t : ℂ)‖) := by
  have hcont := hg.continuous
  have hcd := hg.contDiff
  have hcomp := hg.compact_support
  let gC : ℝ → ℂ := fun x => (g x : ℂ)
  have hcompC : HasCompactSupport gC := hcomp.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  have hcdC : ContDiff ℝ ∞ gC := Complex.ofRealCLM.contDiff.comp hcd
  let gS : SchwartzMap ℝ ℂ := hcompC.toSchwartzMap hcdC
  have hgS : ⇑gS = gC := rfl
  have hint_F : Integrable (𝓕 gC) := by
    have hF : 𝓕 gC = ⇑(𝓕 gS : SchwartzMap ℝ ℂ) := by
      rw [← hgS, SchwartzMap.fourier_coe]
    rw [hF]; exact (𝓕 gS : SchwartzMap ℝ ℂ).integrable (μ := volume)
  have hF2 : Integrable (fun v : ℝ => ‖v‖^2 * ‖𝓕 gC v‖) := by
    have h := (𝓕 gS : SchwartzMap ℝ ℂ).integrable_pow_mul (μ := volume) 2
    refine h.congr ?_
    filter_upwards with v
    rw [SchwartzMap.fourier_coe, hgS]
  let c : ℝ := -(1 / (2 * π))
  have hc : c ≠ 0 := neg_ne_zero.mpr (by positivity)
  have h1 : Integrable (fun t : ℝ => ‖c * t‖^2 * ‖𝓕 gC (c * t)‖) := hF2.comp_mul_left' hc
  have h2 : Integrable (fun t : ℝ => ‖𝓕 gC (c * t)‖) := hint_F.norm.comp_mul_left' hc
  have hcomb : Integrable (fun t : ℝ => ‖𝓕 gC (c * t)‖ + (1 / c^2) * (‖c * t‖^2 * ‖𝓕 gC (c * t)‖)) :=
    h2.add (h1.const_mul (1 / c^2))
  refine hcomb.congr ?_
  filter_upwards with t
  have hft : WeilEF.fhat g (t : ℂ) = 𝓕 gC (c * t) := by
    rw [fhat_eq_fourier_weil]
    change 𝓕 gC (-(t / (2 * π))) = 𝓕 gC (c * t)
    congr 1
    simp only [c]
    ring
  rw [hft]
  have hc2 : c^2 ≠ 0 := pow_ne_zero 2 hc
  have ht2 : ‖c * t‖^2 = c^2 * t^2 := by
    rw [norm_mul, Real.norm_eq_abs, mul_pow, sq_abs, Real.norm_eq_abs, sq_abs]
  rw [ht2]
  field_simp [hc2]

end WeilCritLineRe

namespace WeilCritLineRe

open WeilEF WeilContour

/-- `Complex.digamma` is continuous at every point of the open right half-plane. -/
lemma continuousAt_digamma_of_re_pos {z : ℂ} (hz : 0 < z.re) : ContinuousAt Complex.digamma z := by
  let r : ℝ := z.re / 2
  have hr : 0 < r := by positivity
  have hdiffOn : DifferentiableOn ℂ Complex.Gamma (Metric.ball z r) := by
    intro w hw
    apply (Complex.differentiableAt_Gamma w ?_).differentiableWithinAt
    intro m hwm
    have hwball : ‖w - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hre_abs : |w.re - z.re| ≤ ‖w - z‖ := by
      have := Complex.abs_re_le_norm (w - z)
      simpa [Complex.sub_re] using this
    have hwre : 0 < w.re := by
      have := abs_le.mp hre_abs
      dsimp [r] at hwball
      linarith
    have hm : (m : ℂ).re = (m : ℝ) := by simp
    have hre : w.re = -(m : ℝ) := by
      rw [hwm, Complex.neg_re, hm]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hGamma_an : AnalyticAt ℂ Complex.Gamma z :=
    (hdiffOn.analyticOnNhd isOpen_ball) z (Metric.mem_ball_self hr)
  have hGamma_ne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hz
  have hderiv_an : AnalyticAt ℂ (deriv Complex.Gamma) z := hGamma_an.deriv
  have hquot_an : AnalyticAt ℂ (fun w => deriv Complex.Gamma w / Complex.Gamma w) z :=
    hderiv_an.div hGamma_an hGamma_ne
  rw [Complex.digamma_def]
  exact hquot_an.continuousAt

/-- The real part of the digamma function on the line `Re s = 1/4` is continuous in `t`. -/
lemma continuous_re_digamma_line :
    Continuous (fun t : ℝ => (Complex.digamma (1 / 4 + Complex.I * (t : ℂ) / 2)).re) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hz : 0 < (1 / 4 + Complex.I * (t : ℂ) / 2).re := by simp
  have h1 : ContinuousAt (fun t : ℝ => Complex.digamma (1 / 4 + Complex.I * (t : ℂ) / 2)) t := by
    have hlin : ContinuousAt (fun t : ℝ => (1 / 4 + Complex.I * (t : ℂ) / 2)) t := by fun_prop
    have hcomp := ContinuousAt.comp (f := fun t : ℝ => (1 / 4 + Complex.I * (t : ℂ) / 2))
      (g := Complex.digamma) (continuousAt_digamma_of_re_pos hz) hlin
    simpa [Function.comp_def] using hcomp
  exact ContinuousAt.comp (g := Complex.re) Complex.continuous_re.continuousAt h1

/-- The real-part critical-line truncation
`(1/2π) ∫_{-T}^{T} Re[(-ζ'/ζ)(1/2+it) Φ_g(1/2+it)] dt`. -/
noncomputable def critLineRePartial (g : ℝ → ℝ) (T : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ t in (-T)..T,
    ((-logDeriv riemannZeta (1 / 2 + Complex.I * t)) *
      Phi g (1 / 2 + Complex.I * t)).re

/-- **Real-part form of (3.6), unconditionally**: the symmetric real-part critical-line
integral converges to half of the archimedean integral. This replaces the false absolute
integrability hypothesis `CritLineIntegrable`. -/
theorem tendsto_two_mul_critLineRePartial {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Tendsto (fun T : ℝ => 2 * critLineRePartial g T) atTop (𝓝 (archIntegral g)) := by
  set a : ℝ → ℂ := fun t => -logDeriv riemannZeta (1 / 2 + Complex.I * t) with ha_def
  set φ : ℝ → ℝ := fun t => ∫ u : ℝ, g u * Real.cos (t * u) with hφ_def
  have hΦ : ∀ t : ℝ, Phi g (1 / 2 + Complex.I * (t : ℂ)) = (φ t : ℂ) := fun t =>
    Phi_critical_line hg t
  have hfhat_phi : ∀ t : ℝ, WeilEF.fhat g (t : ℂ) = (φ t : ℂ) := by
    intro t
    have harg : ((1 / 2 + Complex.I * (t : ℂ) - 1 / 2) / Complex.I) = (t : ℂ) := by
      field_simp [Complex.I_ne_zero]
      ring
    calc WeilEF.fhat g (t : ℂ)
        = WeilEF.fhat g (((1 / 2 + Complex.I * (t : ℂ)) - 1 / 2) / Complex.I) := by rw [harg]
      _ = Phi g (1 / 2 + Complex.I * (t : ℂ)) := (Phi_eq_fhat g _).symm
      _ = (φ t : ℂ) := hΦ t
  have hF_re : ∀ t : ℝ,
      ((a t) * Phi g (1 / 2 + Complex.I * (t : ℂ))).re = (a t).re * φ t := by
    intro t; rw [hΦ]; simp [Complex.mul_re]
  have hre_eq : (fun t : ℝ => ((a t) * Phi g (1 / 2 + Complex.I * (t : ℂ))).re) =ᵐ[volume]
      fun t : ℝ => φ t * (-(1 / 2) * Real.log Real.pi +
        (1 / 2) * (Complex.digamma (1 / 4 + Complex.I * t / 2)).re) := by
    filter_upwards [ae_re_neg_logDeriv_zeta_critical_line] with t ht
    rw [hF_re]
    simp only [ha_def]
    rw [ht]
    ring
  -- continuity and integrability of the limiting real-part integrand
  have hφ_cont : Continuous φ := by
    have h : Continuous (fun t : ℝ => Phi g (1 / 2 + Complex.I * (t : ℂ))) :=
      (Phi_differentiable hg).continuous.comp (by fun_prop)
    have hre : Continuous (fun t : ℝ => (Phi g (1 / 2 + Complex.I * (t : ℂ))).re) :=
      Complex.continuous_re.comp h
    refine hre.congr ?_
    intro t
    rw [hΦ t]
    simp
  let R : ℝ → ℝ := fun t => φ t * (-(1 / 2) * Real.log Real.pi +
        (1 / 2) * (Complex.digamma (1 / 4 + Complex.I * t / 2)).re)
  have hR_cont : Continuous R := by
    refine hφ_cont.mul ?_
    refine continuous_const.add (continuous_const.mul ?_)
    simpa [mul_comm, div_eq_mul_inv] using continuous_re_digamma_line
  have hlogpi_le : |Real.log Real.pi| ≤ 3 := by
    have hpos : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.two_le_pi])
    rw [abs_of_pos hpos]
    have h1 := Real.log_le_sub_one_of_pos Real.pi_pos
    have hpi : Real.pi < 4 := by linarith [Real.pi_lt_four]
    linarith
  have hR_bound : ∀ t : ℝ, |R t| ≤ 102 * ((1 + t ^ 2) * ‖WeilEF.fhat g (t : ℂ)‖) := by
    intro t
    have hψ := abs_re_digamma_le t
    have hφeq : |φ t| = ‖WeilEF.fhat g (t : ℂ)‖ := by
      rw [hfhat_phi t, Complex.norm_real, Real.norm_eq_abs]
    have hlin : |-(1 / 2) * Real.log Real.pi +
        (1 / 2) * (Complex.digamma (1 / 4 + Complex.I * t / 2)).re| ≤ 102 * (1 + t ^ 2) := by
      calc |-(1 / 2) * Real.log Real.pi +
            (1 / 2) * (Complex.digamma (1 / 4 + Complex.I * t / 2)).re|
          ≤ |-(1 / 2) * Real.log Real.pi| +
              |(1 / 2) * (Complex.digamma (1 / 4 + Complex.I * t / 2)).re| := abs_add_le _ _
        _ ≤ (3 / 2) + (1 / 2) * (201 * (1 + t ^ 2)) := by
            have h1 : |-(1 / 2) * Real.log Real.pi| = (1 / 2) * |Real.log Real.pi| := by
              rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
            have h2 : |(1 / 2) * (Complex.digamma (1 / 4 + Complex.I * t / 2)).re| =
                (1 / 2) * |(Complex.digamma (1 / 4 + Complex.I * t / 2)).re| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
            rw [h1, h2]
            nlinarith [hlogpi_le, hψ]
        _ ≤ 102 * (1 + t ^ 2) := by nlinarith [sq_nonneg t]
    have h2 : |R t| = |φ t| * |(-(1 / 2) * Real.log Real.pi +
        (1 / 2) * (Complex.digamma (1 / 4 + Complex.I * t / 2)).re)| := by
      simp only [R, abs_mul]
    have hstep : |φ t| * |(-(1 / 2) * Real.log Real.pi +
        (1 / 2) * (Complex.digamma (1 / 4 + Complex.I * t / 2)).re)|
        ≤ |φ t| * (102 * (1 + t ^ 2)) :=
      mul_le_mul_of_nonneg_left hlin (abs_nonneg _)
    have hfinal : |φ t| * (102 * (1 + t ^ 2)) =
        102 * ((1 + t ^ 2) * ‖WeilEF.fhat g (t : ℂ)‖) := by
      rw [hφeq]; ring
    exact le_trans (le_of_eq h2) (le_trans hstep (le_of_eq hfinal))
  have hR_int : Integrable R := by
    have hdom : Integrable (fun t : ℝ =>
        102 * ((1 + t ^ 2) * ‖WeilEF.fhat g (t : ℂ)‖)) :=
      (integrable_fhat_norm_pow2_weil hg).const_mul 102
    refine Integrable.mono' hdom hR_cont.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs]
    exact hR_bound t
  -- interval integral of `F` equals interval integral of `R`
  have hinterval_congr : ∀ T : ℝ,
      ∫ t in (-T)..T, ((a t) * Phi g (1 / 2 + Complex.I * (t : ℂ))).re =
        ∫ t in (-T)..T, R t := by
    intro T
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hre_eq] with t ht _
    exact ht
  -- limit of truncated integrals
  have hlim : Tendsto (fun T : ℝ => ∫ t in (-T)..T, R t) atTop (𝓝 (∫ t : ℝ, R t)) := by
    have h := intervalIntegral_tendsto_integral (μ := volume) hR_int
      (a := fun T : ℝ => -T) (b := fun T : ℝ => T)
      tendsto_neg_atTop_atBot tendsto_id
    simpa using h
  have hlim_scaled : Tendsto (fun T : ℝ => critLineRePartial g T) atTop
      (𝓝 ((1 / (2 * Real.pi)) * ∫ t : ℝ, R t)) := by
    have h1 := hlim.const_mul (1 / (2 * Real.pi))
    refine h1.congr ?_
    intro T
    simp only [critLineRePartial]
    rw [hinterval_congr T]
  -- evaluate the full integral of `R`
  have harch : archIntegral g = (1 / (2 * Real.pi)) *
      ∫ t : ℝ, φ t * (-Real.log Real.pi +
        (Complex.digamma (1 / 4 + Complex.I * t / 2)).re) := by
    simp only [archIntegral, hφ_def]
  have hI2 : (∫ t : ℝ, φ t * (-Real.log Real.pi +
        (Complex.digamma (1 / 4 + Complex.I * t / 2)).re)) =
      2 * ∫ t : ℝ, R t := by
    have heq : ∀ t : ℝ, φ t * (-Real.log Real.pi +
          (Complex.digamma (1 / 4 + Complex.I * t / 2)).re) =
        2 * (φ t * (-(1 / 2) * Real.log Real.pi +
          (1 / 2) * (Complex.digamma (1 / 4 + Complex.I * t / 2)).re)) := by
      intro t; ring
    simp_rw [heq, R]
    rw [integral_const_mul]
  have hval : archIntegral g = 2 * ((1 / (2 * Real.pi)) * ∫ t : ℝ, R t) := by
    rw [harch, hI2]
    ring
  simpa [hval] using hlim_scaled.const_mul 2

end WeilCritLineRe
