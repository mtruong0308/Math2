import Mathlib
import WeilEFBase
import GaussDigammaProof

open Real MeasureTheory Filter
open scoped Topology FourierTransform ContDiff

namespace Arch

noncomputable def fhat (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ u : ℝ, (f u : ℂ) * Complex.exp (Complex.I * z * u)

lemma fhat_conj (f : ℝ → ℝ) (z : ℂ) :
    starRingEnd ℂ (fhat f z) = fhat f (-starRingEnd ℂ z) := by
  simp only [fhat]
  rw [← integral_conj]
  congr 1 with u
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring_nf

lemma fhat_neg (f : ℝ → ℝ) (z : ℂ) :
    fhat f (-z) = ∫ u : ℝ, (f (-u) : ℂ) * Complex.exp (Complex.I * z * u) := by
  simp only [fhat]
  simpa using (integral_neg_eq_self (fun u : ℝ => (f u : ℂ) * Complex.exp (Complex.I * (-z) * u)) volume).symm

lemma fhat_eq_of_even {f : ℝ → ℝ} (hf : Function.Even f) (z : ℂ) : fhat f (-z) = fhat f z := by
  rw [fhat_neg]
  simp only [fhat]
  congr 1 with u
  rw [hf u]

lemma fhat_conj_eq_of_even {f : ℝ → ℝ} (hf : Function.Even f) (t : ℝ) :
    starRingEnd ℂ (fhat f (t : ℂ)) = fhat f (t : ℂ) := by
  rw [fhat_conj]
  simpa using fhat_eq_of_even hf (t : ℂ)

lemma fhat_real_of_even {f : ℝ → ℝ} (hf : Function.Even f) (t : ℝ) :
    fhat f (t : ℂ) = ((fhat f (t : ℂ)).re : ℂ) := by
  have h3 : starRingEnd ℂ (fhat f (t : ℂ)) = fhat f (t : ℂ) := fhat_conj_eq_of_even hf t
  exact (Complex.conj_eq_iff_re.mp h3).symm

lemma fhat_im_eq_zero {f : ℝ → ℝ} (hf : Function.Even f) (t : ℝ) :
    (fhat f (t : ℂ)).im = 0 := by
  have h := fhat_real_of_even hf t
  rw [h]
  simp

lemma exp_I_mul_ofReal (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

lemma integral_mul_sin_eq_zero {f : ℝ → ℝ} (hf : Function.Even f) (t : ℝ) :
    ∫ u : ℝ, f u * Real.sin (t * u) = 0 := by
  let F : ℝ → ℝ := fun u => f u * Real.sin (t * u)
  have hodd : ∀ u : ℝ, F (-u) = - F u := by
    intro u
    simp only [F]
    rw [hf u]
    have : t * -u = -(t*u) := by ring
    rw [this, Real.sin_neg]
    ring
  have h := integral_neg_eq_self F volume
  have h2 : ∫ u : ℝ, F (-u) = - ∫ u : ℝ, F u := by
    simp_rw [hodd]
    rw [integral_neg]
  rw [h2] at h
  linarith

/-- For even real `f`, `fhat f t` is the real cosine transform. -/
lemma fhat_eq_cos {f : ℝ → ℝ} (hcont : Continuous f) (hcomp : HasCompactSupport f)
    (hf : Function.Even f) (t : ℝ) :
    fhat f (t : ℂ) = ((∫ u : ℝ, f u * Real.cos (t * u)) : ℂ) := by
  have h1 : ∀ u : ℝ, Complex.exp (Complex.I * (t:ℂ) * u) =
      (Real.cos (t*u) : ℂ) + Complex.I * (Real.sin (t*u) : ℂ) := by
    intro u
    rw [mul_assoc, ← Complex.ofReal_mul, exp_I_mul_ofReal]
  have hcompC : HasCompactSupport (fun u : ℝ => (f u : ℂ)) :=
    hcomp.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  have hint1 : Integrable (fun u : ℝ => (f u : ℂ) * (Real.cos (t*u) : ℂ)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (Complex.continuous_ofReal.comp hcont).mul (by fun_prop)
    · exact hcompC.mul_right (f' := fun u : ℝ => (Real.cos (t*u) : ℂ))
  have hint2 : Integrable (fun u : ℝ => (f u : ℂ) * (Complex.I * (Real.sin (t*u) : ℂ))) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (Complex.continuous_ofReal.comp hcont).mul (by fun_prop)
    · exact hcompC.mul_right (f' := fun u : ℝ => Complex.I * (Real.sin (t*u) : ℂ))
  simp only [fhat]
  simp_rw [h1, mul_add]
  rw [integral_add hint1 hint2]
  have hsin : ∫ u : ℝ, (f u : ℂ) * (Complex.I * (Real.sin (t*u) : ℂ)) = 0 := by
    have : (fun u : ℝ => (f u : ℂ) * (Complex.I * (Real.sin (t*u) : ℂ)))
        = fun u => Complex.I * ((f u * Real.sin (t*u) : ℝ) : ℂ) := by
      ext u; push_cast; ring
    rw [this, integral_const_mul]
    have hI : (∫ a : ℝ, (↑(f a * Real.sin (t*a)) : ℂ)) = ↑(∫ a : ℝ, f a * Real.sin (t*a)) :=
      integral_ofReal (𝕜 := ℂ)
    rw [hI, integral_mul_sin_eq_zero hf t]
    simp
  rw [hsin, add_zero]

lemma fhat_eq_fourier (g : ℝ → ℝ) (t : ℝ) :
    fhat g (t : ℂ) = 𝓕 (fun x : ℝ => (g x : ℂ)) (-(t / (2 * π)) : ℝ) := by
  simp only [fhat]
  rw [fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  rw [RCLike.inner_apply, smul_eq_mul]
  simp only [starRingEnd_apply, star_trivial]
  have h : (-2 * π * (-(t / (2 * π)) * x) : ℝ) = x * t := by
    field_simp
  have hex : (↑(-2 * π * (-(t / (2 * π)) * x) : ℝ) : ℂ) * Complex.I =
      Complex.I * (t : ℂ) * x := by
    rw [h]; push_cast; ring
  rw [hex]
  ring

/-- Fourier inversion in the note's convention: for real `g ∈ C_c^∞`,
`(1/2π) ∫ t, fhat g t · e^{-i t x} dt = g x`. -/
theorem fourier_inversion_complex {g : ℝ → ℝ} (hcont : Continuous g)
    (hcd : ContDiff ℝ ∞ g) (hcomp : HasCompactSupport g) (x : ℝ) :
    (1 / (2 * π)) * ∫ t : ℝ, Complex.exp (-Complex.I * x * t) * fhat g (t : ℂ) = (g x : ℂ) := by
  let gC : ℝ → ℂ := fun x => (g x : ℂ)
  have hcontC : Continuous gC := Complex.continuous_ofReal.comp hcont
  have hcdC : ContDiff ℝ ∞ gC := Complex.ofRealCLM.contDiff.comp hcd
  have hcompC : HasCompactSupport gC := hcomp.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  let gS : SchwartzMap ℝ ℂ := hcompC.toSchwartzMap hcdC
  have hgS : ⇑gS = gC := rfl
  have hint_g : Integrable gC := by
    rw [← hgS]; exact gS.integrable (μ := volume)
  have hint_F : Integrable (𝓕 gC) := by
    have hF : 𝓕 gC = ⇑(𝓕 gS : SchwartzMap ℝ ℂ) := by
      rw [← hgS, SchwartzMap.fourier_coe]
    rw [hF]; exact (𝓕 gS : SchwartzMap ℝ ℂ).integrable (μ := volume)
  have hinv := Continuous.fourierInv_fourier_eq (f := gC) hcontC hint_g hint_F
  have hx : 𝓕⁻ (𝓕 gC) x = (g x : ℂ) := by
    simpa [gC] using congrFun hinv x
  rw [← hx, fourierInv_eq]
  let H : ℝ → ℂ := fun v => Complex.exp (2 * π * Complex.I * (v : ℂ) * x) * 𝓕 gC v
  have hRH : (∫ v : ℝ, 𝐞 (inner ℝ v x) • 𝓕 gC v) = ∫ v : ℝ, H v := by
    apply integral_congr_ae
    filter_upwards with v
    simp only [H, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, RCLike.inner_apply,
      starRingEnd_apply, star_trivial]
    congr 2
    push_cast
    ring
  rw [hRH]
  have hcomp_smul := MeasureTheory.Measure.integral_comp_smul volume H (-(1 / (2 * π)) : ℝ)
  have h2 : (∫ v : ℝ, H v) = ((1 / (2 * π) : ℝ) : ℂ) * ∫ t : ℝ, H (-(1 / (2 * π)) • t) := by
    rw [hcomp_smul, Module.finrank_self, pow_one]
    have hval : |((-(1 / (2 * π)) : ℝ))⁻¹| = 2 * π := by
      rw [one_div, inv_neg, inv_inv, abs_neg, abs_of_pos (by positivity)]
    rw [hval]
    simp only [Complex.real_smul]
    push_cast
    have hπ : (2 * π : ℂ) ≠ 0 := by
      have : (2 * π : ℝ) ≠ 0 := by positivity
      exact_mod_cast this
    field_simp
  rw [h2]
  have hH : ∀ t : ℝ, H (-(1 / (2 * π)) • t) =
      Complex.exp (-Complex.I * x * t) * fhat g (t : ℂ) := by
    intro t
    simp only [H, smul_eq_mul]
    change Complex.exp (2 * π * Complex.I * ((-(1 / (2 * π)) * t : ℝ) : ℂ) * x) *
        𝓕 (fun x : ℝ => (g x : ℂ)) (-(1 / (2 * π)) * t) =
      Complex.exp (-Complex.I * x * t) * fhat g (t : ℂ)
    rw [fhat_eq_fourier]
    have harg : (-(1 / (2 * π)) * t : ℝ) = -(t / (2 * π)) := by ring
    rw [harg]
    congr 1
    congr 1
    push_cast
    field_simp
  simp_rw [hH]
  congr 1
  push_cast
  ring

/-- Integrability of `fhat g` for `g ∈ C_c^∞`. -/
lemma integrable_fhat {g : ℝ → ℝ} (hcont : Continuous g) (hcd : ContDiff ℝ ∞ g)
    (hcomp : HasCompactSupport g) : Integrable (fun t : ℝ => fhat g (t : ℂ)) := by
  let gC : ℝ → ℂ := fun x => (g x : ℂ)
  have hcompC : HasCompactSupport gC := hcomp.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  have hcdC : ContDiff ℝ ∞ gC := Complex.ofRealCLM.contDiff.comp hcd
  let gS : SchwartzMap ℝ ℂ := hcompC.toSchwartzMap hcdC
  have hgS : ⇑gS = gC := rfl
  have hint_F : Integrable (𝓕 gC) := by
    have hF : 𝓕 gC = ⇑(𝓕 gS : SchwartzMap ℝ ℂ) := by
      rw [← hgS, SchwartzMap.fourier_coe]
    rw [hF]; exact (𝓕 gS : SchwartzMap ℝ ℂ).integrable (μ := volume)
  have hR : (-(1 / (2 * π)) : ℝ) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have h1 : Integrable (fun t : ℝ => 𝓕 gC ((-(1 / (2 * π)) : ℝ) * t)) :=
    hint_F.comp_mul_left' hR
  refine h1.congr ?_
  filter_upwards with t
  change 𝓕 (fun x : ℝ => (g x : ℂ)) (-(1 / (2 * π)) * t) = fhat g (t : ℂ)
  rw [fhat_eq_fourier]
  congr 1
  ring

/-- Cosine Fourier inversion for even real `g ∈ C_c^∞`:
`(1/2π) ∫ t, ĝ(t) cos(t x) dt = g x`. -/
theorem fourier_inversion_cos {g : ℝ → ℝ} (hcont : Continuous g) (hcd : ContDiff ℝ ∞ g)
    (hcomp : HasCompactSupport g) (heven : Function.Even g) (x : ℝ) :
    (1 / (2 * π)) * ∫ t : ℝ, (fhat g (t : ℂ)).re * Real.cos (t * x) = g x := by
  have hc := fourier_inversion_complex hcont hcd hcomp x
  have hint := integrable_fhat hcont hcd hcomp
  have hint2 : Integrable (fun t : ℝ => Complex.exp (-Complex.I * x * t) * fhat g (t : ℂ)) := by
    refine hint.mono ?_ ?_
    · exact ((by fun_prop : Continuous fun t : ℝ => Complex.exp (-Complex.I * x * t))).aestronglyMeasurable.mul hint.aestronglyMeasurable
    · filter_upwards with t
      rw [norm_mul]
      have hexp : (-Complex.I * x * t : ℂ) = (-(x * t) : ℝ) * Complex.I := by push_cast; ring
      rw [hexp, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hre := congrArg Complex.re hc
  rw [Complex.ofReal_re] at hre
  have h1 : ((1 / (2 * π) : ℂ) * ∫ t : ℝ, Complex.exp (-Complex.I * x * t) * fhat g (t : ℂ)).re
      = (1 / (2 * π)) * ∫ t : ℝ, (fhat g (t : ℂ)).re * Real.cos (t * x) := by
    have hc' : (1 / (2 * π) : ℂ) = ((1 / (2 * π) : ℝ) : ℂ) := by push_cast; ring
    rw [hc', Complex.re_ofReal_mul]
    congr 1
    have hRe : (∫ t : ℝ, Complex.exp (-Complex.I * x * t) * fhat g (t : ℂ)).re
        = ∫ t : ℝ, (Complex.exp (-Complex.I * x * t) * fhat g (t : ℂ)).re :=
      (integral_re hint2).symm
    rw [hRe]
    apply integral_congr_ae
    filter_upwards with t
    have him := fhat_im_eq_zero heven t
    have hexp : (-Complex.I * x * t : ℂ) = (-(x * t) : ℝ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    simp only [him, mul_zero, sub_zero]
    rw [Real.cos_neg]
    ring
  rw [h1] at hre
  exact hre

/-- Special case `x = 0`: `(1/2π) ∫ t, ĝ(t) dt = g(0)`. -/
theorem fourier_inversion_cos_zero {g : ℝ → ℝ} (hcont : Continuous g) (hcd : ContDiff ℝ ∞ g)
    (hcomp : HasCompactSupport g) (heven : Function.Even g) :
    (1 / (2 * π)) * ∫ t : ℝ, (fhat g (t : ℂ)).re = g 0 := by
  simpa using fourier_inversion_cos hcont hcd hcomp heven 0




lemma exp_neg_deriv (z : ℝ) : deriv (fun z : ℝ => Real.exp (-z)) z = -Real.exp (-z) := by
  have h : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-z)) z := by
    have h : HasDerivAt (fun z : ℝ => -z) (-1) z := (hasDerivAt_id z).neg
    have h2 := h.exp
    convert h2 using 1
    ring
  exact h.deriv

lemma exp_neg_sub_exp_neg_abs_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-y) - Real.exp (-x)| ≤ |y - x| := by
  have hdiff : ∀ z ∈ Set.Ici (0:ℝ), DifferentiableAt ℝ (fun z : ℝ => Real.exp (-z)) z := by
    intro z hz
    have h : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-z)) z := by
      have h : HasDerivAt (fun z : ℝ => -z) (-1) z := (hasDerivAt_id z).neg
      have h2 := h.exp
      convert h2 using 1
      ring
    exact h.differentiableAt
  have hbound : ∀ z ∈ Set.Ici (0:ℝ), ‖deriv (fun z : ℝ => Real.exp (-z)) z‖ ≤ (1:ℝ) := by
    intro z hz
    rw [exp_neg_deriv]
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ici.mp hz])
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun z : ℝ => Real.exp (-z))
    (s := Set.Ici (0:ℝ)) (C := (1:ℝ)) hdiff hbound (convex_Ici 0) hx hy
  simpa [Real.norm_eq_abs] using h

lemma one_sub_cos_le_sq_div_two (y : ℝ) : 1 - Real.cos y ≤ y^2 / 2 := by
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

lemma one_sub_exp_neg_ge {x : ℝ} (hx : 0 ≤ x) : 2*x/(1+2*x) ≤ 1 - Real.exp (-2*x) := by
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

lemma K_abs_le (t x : ℝ) (hx : 0 < x) :
    |2 * (Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)) / (1 - Real.exp (-2*x))|
      ≤ 100 * (1 + t^2) * Real.exp (-x/2) := by
  have hexp_pos : 0 < Real.exp (-x/2) := Real.exp_pos _
  have hden_pos : 0 < 1 - Real.exp (-2*x) := by
    have := one_sub_exp_neg_ge (x := x) hx.le
    have : 0 < 2*x/(1+2*x) := by positivity
    linarith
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
  have hdenge : 2 * |Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)| / (1 - Real.exp (-2*x))
      = 2 * (|Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)| / (1 - Real.exp (-2*x))) := by ring
  rw [abs_div, abs_mul, abs_of_pos hden_pos, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  by_cases hx1 : x ≤ 1
  · have hden_ge : (2/3)*x ≤ 1 - Real.exp (-2*x) := by
      have h := one_sub_exp_neg_ge hx.le
      have : (2/3)*x ≤ 2*x/(1+2*x) := by
        rw [le_div_iff₀ (by positivity : (0:ℝ) < 1+2*x)]
        nlinarith
      linarith
    have hcore : 2 * |Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)| / (1 - Real.exp (-2*x))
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
        ≤ (3/2) * (3 + 2*t^2) := hcore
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
    have hcore : 2 * |Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)| / (1 - Real.exp (-2*x))
        ≤ 8 * Real.exp (-x/2) := by
      rw [div_le_iff₀ hden_pos]
      nlinarith [hnum2, hexp_pos, hden_ge]
    calc 2 * |Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)| / (1 - Real.exp (-2*x))
        ≤ 8 * Real.exp (-x/2) := hcore
      _ ≤ 100 * (1 + t^2) * Real.exp (-x/2) := by
          have ht : 0 ≤ t^2 := sq_nonneg t
          nlinarith [hexp_pos]



/-- The archimedean kernel `2(e^{-2x} - e^{-x/2} cos(tx))/(1 - e^{-2x})` of (4.5). -/
noncomputable def archK (t x : ℝ) : ℝ :=
  2 * (Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)) / (1 - Real.exp (-2*x))

/-- The Gauss integral representation of the digamma function along `Re s = 1/4`
(the identity (4.5) of the note), including integrability of the kernel. -/
def GaussDigammaIntegral : Prop :=
  ∀ t : ℝ, Integrable (fun x : ℝ => archK t x) (volume.restrict (Set.Ioi (0:ℝ))) ∧
    (Complex.digamma (1/4 + (t/2 : ℂ) * Complex.I)).re =
      -Real.eulerMascheroniConstant + ∫ x : ℝ in Set.Ioi (0:ℝ), archK t x

lemma archK_eq (t x : ℝ) :
    archK t x = 2 * (Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)) / (1 - Real.exp (-2*x)) := rfl

lemma archK_abs_le (t x : ℝ) (hx : 0 < x) :
    |archK t x| ≤ 100 * (1 + t^2) * Real.exp (-x/2) :=
  K_abs_le t x hx

/-- `(1+t^2) ‖fhat g t‖` is integrable for `g ∈ C_c^∞`. -/
lemma integrable_fhat_norm_pow2 {g : ℝ → ℝ} (hcont : Continuous g) (hcd : ContDiff ℝ ∞ g)
    (hcomp : HasCompactSupport g) :
    Integrable (fun t : ℝ => (1 + t^2) * ‖fhat g (t : ℂ)‖) := by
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
  have hft : fhat g (t : ℂ) = 𝓕 gC (c * t) := by
    rw [fhat_eq_fourier]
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

end Arch


open Real MeasureTheory Filter
open scoped Topology FourierTransform ContDiff

set_option maxHeartbeats 800000

noncomputable section

namespace WeilArch

open WeilEF Arch

/-- If `f` is supported in `[-L,L]`, then `g = f * f` is supported in `[-2L,2L]`. -/
lemma convSelf_support {f : ℝ → ℝ} {L : ℝ} (hsupp : ∀ u : ℝ, L < |u| → f u = 0)
    {u : ℝ} (hu : 2 * L < |u|) : WeilEF.convSelf f u = 0 := by
  simp only [WeilEF.convSelf]
  have hzero : (fun x : ℝ => f x * f (u - x)) = fun _ => 0 := by
    ext x
    by_cases hx : |x| ≤ L
    · have hux : L < |u - x| := by
        have h1 : |u| ≤ |x| + |u - x| := by
          calc |u| = |x + (u - x)| := by ring_nf
            _ ≤ |x| + |u - x| := abs_add_le _ _
        linarith
      rw [hsupp (u - x) hux, mul_zero]
    · rw [hsupp x (not_le.mp hx), zero_mul]
  simp [hzero]

lemma fhat_arch_eq_weil (f : ℝ → ℝ) (z : ℂ) :
    Arch.fhat f z = WeilEF.fhat f z := rfl

/-- The cosine transform appearing in `archIntegral` is the real part of `fhat`. -/
lemma cosine_transform_eq_re_fhat {g : ℝ → ℝ} (hg : EvenRealTest g) (t : ℝ) :
    (∫ u : ℝ, g u * Real.cos (t * u)) = (Arch.fhat g (t : ℂ)).re := by
  have h := Arch.fhat_eq_cos hg.continuous hg.compact_support hg.even t
  have hreal : Integrable (fun u : ℝ => g u * Real.cos (t * u)) := by
    refine hg.integrable.mul_bdd (c := 1) (by fun_prop : Continuous fun u : ℝ => Real.cos (t * u)).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hcomplex : Integrable (fun u : ℝ => ((g u * Real.cos (t * u) : ℝ) : ℂ)) := hreal.ofReal
  have hre := Complex.reCLM.integral_comp_comm hcomplex
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  have hcongr : (∫ u : ℝ, (g u : ℂ) * (Real.cos (t * u) : ℂ)) =
      ∫ u : ℝ, ((g u * Real.cos (t * u) : ℝ) : ℂ) := by
    apply integral_congr_ae
    filter_upwards with u
    push_cast
    ring
  rw [h, hcongr, hre]

/-- Integrability of the cosine transform `t ↦ ∫ g(u) cos(tu) du`. -/
lemma integrable_cosine_transform {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Integrable (fun t : ℝ => ∫ u : ℝ, g u * Real.cos (t * u)) := by
  have hf : Integrable (fun t : ℝ => Arch.fhat g (t : ℂ)) :=
    Arch.integrable_fhat hg.continuous hg.contDiff hg.compact_support
  have hre : Integrable (fun t : ℝ => (Arch.fhat g (t : ℂ)).re) :=
    Complex.reCLM.integrable_comp hf
  refine hre.congr ?_
  filter_upwards with t
  exact (cosine_transform_eq_re_fhat hg t).symm

/-- The Gauss representation of the digamma function in real-part form (4.5).
Integrability of `archK t` on `(0,∞)` is proved unconditionally in `integrable_archK`,
so it is not included in this hypothesis. -/
def GaussDigamma : Prop :=
  ∀ t : ℝ,
    (Complex.digamma (1 / 4 + (t / 2 : ℂ) * Complex.I)).re =
      -Real.eulerMascheroniConstant +
        ∫ x : ℝ in Set.Ioi (0 : ℝ), Arch.archK t x

/-- Convert the `digamma` argument to the one in `archIntegral`. -/
lemma digamma_repr_of_gauss (hG : GaussDigamma) (t : ℝ) :
    (Complex.digamma (1 / 4 + Complex.I * (t : ℂ) / 2)).re =
      -Real.eulerMascheroniConstant +
        ∫ x : ℝ in Set.Ioi (0 : ℝ), Arch.archK t x := by
  have h := hG t
  have harg : (1 / 4 + (t / 2 : ℂ) * Complex.I) =
      (1 / 4 + Complex.I * (t : ℂ) / 2) := by
    ring
  rwa [harg] at h



/-- Positivity of `1 - exp(-2x)` for `x > 0`. -/
lemma den_pos {x : ℝ} (hx : 0 < x) : 0 < 1 - Real.exp (-2 * x) := by
  have h := Arch.one_sub_exp_neg_ge hx.le
  have h2 : 0 < 2 * x / (1 + 2 * x) := by positivity
  linarith

/-- The archimedean kernel as a difference of a constant and a cosine term in `t`. -/
lemma archK_eq_sub (t x : ℝ) (hx : 0 < x) :
    Arch.archK t x =
      (2 * Real.exp (-2 * x) / (1 - Real.exp (-2 * x))) -
      (2 * Real.exp (-x / 2) / (1 - Real.exp (-2 * x))) * Real.cos (t * x) := by
  have hden : 1 - Real.exp (-2 * x) ≠ 0 := (ne_of_gt (den_pos hx))
  simp only [Arch.archK]
  field_simp [hden]


lemma continuous_fhat_real {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Continuous (fun t : ℝ => Arch.fhat g (t : ℂ)) := by
  let F : ℝ → ℝ → ℂ := fun t u => (g u : ℂ) * Complex.exp (Complex.I * (t : ℂ) * u)
  have hF : Continuous (fun t : ℝ => ∫ u : ℝ, F t u) := by
    refine continuous_of_dominated (bound := fun u : ℝ => ‖g u‖) ?_ ?_ hg.integrable.norm ?_
    · intro t
      have hcont_u : Continuous fun u : ℝ => F t u := by
        simp only [F]
        exact (Complex.continuous_ofReal.comp hg.continuous).mul (by fun_prop)
      exact hcont_u.aestronglyMeasurable
    · intro t
      filter_upwards with u
      have hexp : Complex.I * (t : ℂ) * u = ((t * u : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      simp only [F, norm_mul, Complex.norm_real, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact le_rfl
    · filter_upwards with u
      simp only [F]
      exact continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))
  refine hF.congr ?_
  intro t
  simp only [F, Arch.fhat]

lemma continuous_phi {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Continuous (fun t : ℝ => (Arch.fhat g (t : ℂ)).re) :=
  Complex.continuous_re.comp (continuous_fhat_real hg)

lemma continuousOn_archK :
    ContinuousOn (fun p : ℝ × ℝ => Arch.archK p.1 p.2)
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
  simpa only [Arch.archK] using hdiv.continuousWithinAt


/-- Joint integrability of the `t`- and `x`-integrand in (4.6). -/
lemma integrable_archK_mul_phi {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Integrable (Function.uncurry fun (t : ℝ) (x : ℝ) =>
        (Arch.fhat g (t : ℂ)).re * Arch.archK t x)
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
  have hprod_eq : (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) =
      ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
        (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
    simpa using (Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (s := Set.univ) (t := Set.Ioi (0 : ℝ)))
  rw [hprod_eq]
  have hS : MeasurableSet ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ioi
  have ht : Integrable (fun t : ℝ => (1 + t ^ 2) * ‖Arch.fhat g (t : ℂ)‖) volume :=
    Arch.integrable_fhat_norm_pow2 hg.continuous hg.contDiff hg.compact_support
  have hx : Integrable (fun x : ℝ => Real.exp (-x / 2)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h := exp_neg_integrableOn_Ioi (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num)
    refine h.congr ?_
    filter_upwards with x
    congr 1
    ring
  have hbound0 : Integrable (fun p : ℝ × ℝ =>
      ((1 + p.1 ^ 2) * ‖Arch.fhat g (p.1 : ℂ)‖) * Real.exp (-p.2 / 2))
      ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))) := by
    rw [← hprod_eq]
    exact ht.mul_prod hx
  have hbound : Integrable (fun p : ℝ × ℝ =>
      100 * (((1 + p.1 ^ 2) * ‖Arch.fhat g (p.1 : ℂ)‖) * Real.exp (-p.2 / 2)))
      ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))) :=
    hbound0.const_mul 100
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun (t : ℝ) (x : ℝ) => (Arch.fhat g (t : ℂ)).re * Arch.archK t x)
      ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ hS
    exact ((continuous_phi hg).comp continuous_fst).continuousOn.mul continuousOn_archK
  refine Integrable.mono' hbound hmeas ?_
  filter_upwards [ae_restrict_mem hS] with p hp
  have hxpos : 0 < p.2 := hp.2
  have hphi_le : |(Arch.fhat g (p.1 : ℂ)).re| ≤ ‖Arch.fhat g (p.1 : ℂ)‖ :=
    Complex.abs_re_le_norm _
  have harch := Arch.archK_abs_le p.1 p.2 hxpos
  change ‖(Arch.fhat g (p.1 : ℂ)).re * Arch.archK p.1 p.2‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |(Arch.fhat g (p.1 : ℂ)).re| * |Arch.archK p.1 p.2|
        ≤ ‖Arch.fhat g (p.1 : ℂ)‖ * (100 * (1 + p.1 ^ 2) * Real.exp (-p.2 / 2)) :=
          mul_le_mul hphi_le harch (abs_nonneg _) (norm_nonneg _)
    _ = 100 * (((1 + p.1 ^ 2) * ‖Arch.fhat g (p.1 : ℂ)‖) * Real.exp (-p.2 / 2)) := by
          ring


/-- The `t`-integration in (4.6): the Fourier inversion formula evaluates the inner
integral to `2π` times the `x`-space kernel. -/
lemma integral_cosine_mul_archK {g : ℝ → ℝ} (hg : EvenRealTest g) {x : ℝ} (hx : 0 < x) :
    ∫ t : ℝ, (∫ u : ℝ, g u * Real.cos (t * u)) * Arch.archK t x =
      2 * Real.pi *
        (2 * (Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x) /
          (1 - Real.exp (-2 * x))) := by
  let phi : ℝ → ℝ := fun t => ∫ u : ℝ, g u * Real.cos (t * u)
  let A : ℝ := 2 * Real.exp (-2 * x) / (1 - Real.exp (-2 * x))
  let B : ℝ := 2 * Real.exp (-x / 2) / (1 - Real.exp (-2 * x))
  have hphi_int : Integrable phi := integrable_cosine_transform hg
  have hphi_cos_int : Integrable (fun t : ℝ => phi t * Real.cos (t * x)) := by
    refine hphi_int.mul_bdd (c := 1)
      (by fun_prop : Continuous fun t : ℝ => Real.cos (t * x)).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hphi_eq_fhat : phi = fun t : ℝ => (Arch.fhat g (t : ℂ)).re := by
    ext t
    exact cosine_transform_eq_re_fhat hg t
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hzero := Arch.fourier_inversion_cos_zero hg.continuous hg.contDiff hg.compact_support hg.even
  have hcos := Arch.fourier_inversion_cos hg.continuous hg.contDiff hg.compact_support hg.even x
  have hcancel : ∀ y : ℝ, (2 * Real.pi) * ((1 / (2 * Real.pi)) * y) = y := by
    intro y
    have h : (2 * Real.pi) * (1 / (2 * Real.pi)) = 1 := by
      field_simp [h2pi]
    rw [← mul_assoc, h, one_mul]
  have hint_phi : ∫ t : ℝ, phi t = 2 * Real.pi * g 0 := by
    rw [hphi_eq_fhat]
    calc
      ∫ t : ℝ, (Arch.fhat g (t : ℂ)).re =
          (2 * Real.pi) * ((1 / (2 * Real.pi)) *
            ∫ t : ℝ, (Arch.fhat g (t : ℂ)).re) := (hcancel _).symm
      _ = 2 * Real.pi * g 0 := by rw [hzero]
  have hint_cos : ∫ t : ℝ, phi t * Real.cos (t * x) = 2 * Real.pi * g x := by
    rw [hphi_eq_fhat]
    calc
      ∫ t : ℝ, (Arch.fhat g (t : ℂ)).re * Real.cos (t * x) =
          (2 * Real.pi) * ((1 / (2 * Real.pi)) *
            ∫ t : ℝ, (Arch.fhat g (t : ℂ)).re * Real.cos (t * x)) := (hcancel _).symm
      _ = 2 * Real.pi * g x := by rw [hcos]
  have hden : 1 - Real.exp (-2 * x) ≠ 0 := ne_of_gt (den_pos hx)
  have hK_eq : (fun t : ℝ => phi t * Arch.archK t x) =
      fun t : ℝ => A * phi t - B * (phi t * Real.cos (t * x)) := by
    ext t
    simp only [A, B]
    rw [archK_eq_sub t x hx]
    ring
  have hsub : ∫ t : ℝ, phi t * Arch.archK t x =
      ∫ t : ℝ, (A * phi t - B * (phi t * Real.cos (t * x))) := by
    rw [hK_eq]
  rw [hsub]
  rw [integral_sub (hphi_int.const_mul A) (hphi_cos_int.const_mul B)]
  rw [integral_const_mul, integral_const_mul]
  rw [hint_phi, hint_cos]
  simp only [A, B]
  field_simp [hden]

/-- Fubini and Fourier inversion evaluate the double archimedean integral (4.6). -/
lemma integral_archK_swap {g : ℝ → ℝ} (hg : EvenRealTest g) :
    ∫ t : ℝ, (Arch.fhat g (t : ℂ)).re *
        (∫ x : ℝ in Set.Ioi (0 : ℝ), Arch.archK t x)
      = 2 * Real.pi * ∫ x : ℝ in Set.Ioi (0 : ℝ),
          2 * (Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x) /
            (1 - Real.exp (-2 * x)) := by
  have hjoint := integrable_archK_mul_phi hg
  have hswap := integral_integral_swap (μ := volume)
    (ν := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))
    (f := fun (t : ℝ) (x : ℝ) => (Arch.fhat g (t : ℂ)).re * Arch.archK t x) hjoint
  calc
    ∫ t : ℝ, (Arch.fhat g (t : ℂ)).re *
        (∫ x : ℝ in Set.Ioi (0 : ℝ), Arch.archK t x)
        = ∫ t : ℝ, ∫ x : ℝ in Set.Ioi (0 : ℝ),
            (Arch.fhat g (t : ℂ)).re * Arch.archK t x := by
          apply integral_congr_ae
          filter_upwards with t
          rw [integral_const_mul]
    _ = ∫ x : ℝ in Set.Ioi (0 : ℝ), ∫ t : ℝ,
          (Arch.fhat g (t : ℂ)).re * Arch.archK t x := hswap
    _ = ∫ x : ℝ in Set.Ioi (0 : ℝ), 2 * Real.pi *
          (2 * (Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x) /
            (1 - Real.exp (-2 * x))) := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hxpos : 0 < x := hx
          rw [← integral_cosine_mul_archK hg hxpos]
          apply integral_congr_ae
          filter_upwards with t
          rw [cosine_transform_eq_re_fhat hg t]
    _ = 2 * Real.pi * ∫ x : ℝ in Set.Ioi (0 : ℝ),
          2 * (Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x) /
            (1 - Real.exp (-2 * x)) := by
          rw [integral_const_mul]


/-- The `x`-space integrand on the right of (4.3). -/
noncomputable def archXKernel (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * (Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x) /
    (1 - Real.exp (-2 * x))

lemma integrable_exp_neg_half :
    Integrable (fun x : ℝ => Real.exp (-x / 2)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have h := exp_neg_integrableOn_Ioi (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num)
  refine h.congr ?_
  filter_upwards with x
  congr 1
  ring

/-- Integrability of the kernel `archK t` on `(0,∞)`, unconditionally. -/
lemma integrable_archK (t : ℝ) :
    Integrable (fun x : ℝ => Arch.archK t x) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hbound : Integrable (fun x : ℝ => 100 * (1 + t ^ 2) * Real.exp (-x / 2))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    integrable_exp_neg_half.const_mul _
  have hmeas : AEStronglyMeasurable (fun x : ℝ => Arch.archK t x)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro x hx
    have hxpos : 0 < x := hx
    have hnum : ContinuousAt
        (fun y : ℝ => 2 * (Real.exp (-2 * y) - Real.exp (-y / 2) * Real.cos (t * y))) x := by
      fun_prop
    have hden : ContinuousAt (fun y : ℝ => 1 - Real.exp (-2 * y)) x := by fun_prop
    have hdiv : ContinuousAt (fun y : ℝ =>
        2 * (Real.exp (-2 * y) - Real.exp (-y / 2) * Real.cos (t * y)) /
          (1 - Real.exp (-2 * y))) x :=
      hnum.div hden (ne_of_gt (den_pos hxpos))
    simpa only [Arch.archK] using hdiv.continuousWithinAt
  refine hbound.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs]
  exact Arch.archK_abs_le t x hx

lemma gaussDigamma_iff_arch : GaussDigamma ↔ Arch.GaussDigammaIntegral := by
  constructor
  · intro h t
    exact ⟨integrable_archK t, h t⟩
  · intro h t
    exact (h t).2


lemma continuousOn_archXKernel {g : ℝ → ℝ} (hg : Continuous g) :
    ContinuousOn (fun x : ℝ => archXKernel g x) (Set.Ioi (0 : ℝ)) := by
  intro x hx
  have hxpos : 0 < x := hx
  have hexp1 : ContinuousAt (fun y : ℝ => Real.exp (-2 * y)) x :=
    (by fun_prop : Continuous fun y : ℝ => Real.exp (-2 * y)).continuousAt
  have hexp2 : ContinuousAt (fun y : ℝ => Real.exp (-y / 2)) x :=
    (by fun_prop : Continuous fun y : ℝ => Real.exp (-y / 2)).continuousAt
  have hg_at : ContinuousAt g x := hg.continuousAt
  have hnum : ContinuousAt
      (fun y : ℝ => 2 * (Real.exp (-2 * y) * g 0 - Real.exp (-y / 2) * g y)) x := by
    exact continuousAt_const.mul
      ((hexp1.mul continuousAt_const).sub (hexp2.mul hg_at))
  have hden : ContinuousAt (fun y : ℝ => 1 - Real.exp (-2 * y)) x :=
    continuousAt_const.sub hexp1
  have hdiv : ContinuousAt (fun y : ℝ =>
      2 * (Real.exp (-2 * y) * g 0 - Real.exp (-y / 2) * g y) /
        (1 - Real.exp (-2 * y))) x :=
    hnum.div hden (ne_of_gt (den_pos hxpos))
  simpa only [archXKernel] using hdiv.continuousWithinAt


/-- Near `x = 0`, the `x`-space kernel is bounded (using differentiability of `g`). -/
lemma archXKernel_near_zero_bound {g : ℝ → ℝ} (hg : EvenRealTest g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → x ≤ 1 → |archXKernel g x| ≤ C := by
  obtain ⟨M0, hM0⟩ := hg.compact_support.exists_bound_of_continuous hg.continuous
  have hM0_nonneg : 0 ≤ M0 := le_trans (norm_nonneg (g 0)) (hM0 0)
  have hderiv_cont : Continuous (deriv g) := hg.contDiff.continuous_deriv (by simp)
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hderiv_cont.continuousOn
  have hM1_nonneg : 0 ≤ M1 := le_trans (norm_nonneg (deriv g 0)) (hM1 0 (by simp))
  let C : ℝ := 3 * M1 + 5 * M0 + 1
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    linarith
  · intro x hx hx1
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hx, hx1⟩
    have hgdiff : |g x - g 0| ≤ M1 * x := by
      have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
        (f := g) (C := M1) (x := 0) (y := x)
        (fun y _ => (hg.contDiff.differentiable (by simp)) y) hM1 (by simp) hx_mem
      simpa [Real.norm_eq_abs, abs_of_nonneg (le_of_lt hx)] using h
    have hexpdiff : |Real.exp (-2 * x) - Real.exp (-x / 2)| ≤ (3 / 2) * x := by
      have h := Arch.exp_neg_sub_exp_neg_abs_le (x := x / 2) (y := 2 * x)
        (by positivity) (by positivity)
      have h2 : 2 * x - x / 2 = (3 / 2) * x := by ring
      rw [h2, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (3 / 2) * x)] at h
      convert h using 2 <;> ring
    have hE1_le : |Real.exp (-2 * x)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith)
    have hnum : |Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x| ≤
        (M1 + (3 / 2) * M0) * x := by
      have hsplit : Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x =
          Real.exp (-2 * x) * (g 0 - g x) +
            (Real.exp (-2 * x) - Real.exp (-x / 2)) * g x := by ring
      rw [hsplit]
      calc
        |Real.exp (-2 * x) * (g 0 - g x) +
            (Real.exp (-2 * x) - Real.exp (-x / 2)) * g x|
            ≤ |Real.exp (-2 * x) * (g 0 - g x)| +
              |(Real.exp (-2 * x) - Real.exp (-x / 2)) * g x| := abs_add_le _ _
        _ ≤ 1 * (M1 * x) + ((3 / 2) * x) * M0 := by
            apply add_le_add
            · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul (Real.exp_le_one_iff.mpr (by linarith))
                (by rwa [abs_sub_comm] at hgdiff)
                (abs_nonneg _) (by norm_num)
            · rw [abs_mul]
              exact mul_le_mul hexpdiff (by simpa [Real.norm_eq_abs] using hM0 x)
                (abs_nonneg _) (by positivity)
        _ = (M1 + (3 / 2) * M0) * x := by ring
    have hden_ge : (2 / 3) * x ≤ 1 - Real.exp (-2 * x) := by
      have h := Arch.one_sub_exp_neg_ge (x := x) (le_of_lt hx)
      have hxle : (2 / 3) * x ≤ 2 * x / (1 + 2 * x) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + 2 * x)]
        nlinarith
      linarith
    have hden_pos : 0 < 1 - Real.exp (-2 * x) := den_pos hx
    have hF : |archXKernel g x| ≤ C := by
      simp only [archXKernel]
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hden_pos]
      have hnum2 : 2 * |Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x| ≤
          (2 * M1 + 3 * M0) * x := by
        have := hnum
        nlinarith
      rw [div_le_iff₀ hden_pos]
      have hconst : 2 * M1 + 3 * M0 ≤ (2 / 3) * C := by
        dsimp [C]
        nlinarith [hM0_nonneg, hM1_nonneg]
      calc
        2 * |Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x|
            ≤ (2 * M1 + 3 * M0) * x := hnum2
        _ ≤ ((2 / 3) * C) * x :=
            mul_le_mul_of_nonneg_right hconst (le_of_lt hx)
        _ = C * ((2 / 3) * x) := by ring
        _ ≤ C * (1 - Real.exp (-2 * x)) := by
            exact mul_le_mul_of_nonneg_left hden_ge (by dsimp [C]; linarith)
    exact hF

/-- For large `x`, the `x`-space kernel decays like `exp(-x/2)`. -/
lemma archXKernel_tail_bound {g : ℝ → ℝ} (hg : EvenRealTest g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      |archXKernel g x| ≤ C * Real.exp (-x / 2) := by
  obtain ⟨M0, hM0⟩ := hg.compact_support.exists_bound_of_continuous hg.continuous
  have hM0_nonneg : 0 ≤ M0 := le_trans (norm_nonneg (g 0)) (hM0 0)
  have hD0_pos : 0 < 1 - Real.exp (-2) := by
    have h := Arch.one_sub_exp_neg_ge (x := (1 : ℝ)) (by norm_num)
    have h2 : 0 < 2 * (1 : ℝ) / (1 + 2 * (1 : ℝ)) := by norm_num
    linarith
  let C : ℝ := 4 * M0 / (1 - Real.exp (-2))
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    exact div_nonneg (by nlinarith [hM0_nonneg]) (le_of_lt hD0_pos)
  · intro x hx1
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hD_pos : 0 < 1 - Real.exp (-2 * x) := den_pos hxpos
    have hD_ge : 1 - Real.exp (-2) ≤ 1 - Real.exp (-2 * x) := by
      have : Real.exp (-2 * x) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hE_le : Real.exp (-2 * x) ≤ Real.exp (-x / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hgx_abs : |g x| ≤ M0 := by simpa [Real.norm_eq_abs] using hM0 x
    have hg0_abs : |g 0| ≤ M0 := by simpa [Real.norm_eq_abs] using hM0 0
    have hnum_abs : |2 * (Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x)| ≤
        4 * M0 * Real.exp (-x / 2) := by
      have hsplit : Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x =
          Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x := rfl
      have h1 : |Real.exp (-2 * x) * g 0| ≤ Real.exp (-x / 2) * M0 := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul hE_le hg0_abs (abs_nonneg _) (Real.exp_pos _).le
      have h2 : |Real.exp (-x / 2) * g x| ≤ Real.exp (-x / 2) * M0 := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul le_rfl hgx_abs (abs_nonneg _) (Real.exp_pos _).le
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsum : |Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x| ≤
          2 * (Real.exp (-x / 2) * M0) := by
        calc
          |Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x|
              = |Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x| := rfl
          _ ≤ |Real.exp (-2 * x) * g 0| + |Real.exp (-x / 2) * g x| := abs_sub _ _
          _ ≤ Real.exp (-x / 2) * M0 + Real.exp (-x / 2) * M0 := add_le_add h1 h2
          _ = 2 * (Real.exp (-x / 2) * M0) := by ring
      calc
        2 * |Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x|
            ≤ 2 * (2 * (Real.exp (-x / 2) * M0)) := by nlinarith
        _ = 4 * M0 * Real.exp (-x / 2) := by ring
    have hF : |archXKernel g x| ≤ C * Real.exp (-x / 2) := by
      simp only [archXKernel]
      rw [abs_div, abs_of_pos hD_pos]
      have hdiv : |2 * (Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x)| /
          (1 - Real.exp (-2 * x)) ≤
          (4 * M0 * Real.exp (-x / 2)) / (1 - Real.exp (-2 * x)) :=
        div_le_div_of_nonneg_right hnum_abs (le_of_lt hD_pos)
      refine le_trans hdiv ?_
      have hnonneg : 0 ≤ 4 * M0 * Real.exp (-x / 2) := by positivity
      have hstep := div_le_div_of_nonneg_left hnonneg hD0_pos hD_ge
      refine le_trans hstep ?_
      dsimp [C]
      field_simp [ne_of_gt hD0_pos]
      exact le_rfl
    exact hF

/-- Global integrability of the `x`-space kernel on `(0,∞)`. -/
lemma integrable_archXKernel {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Integrable (fun x : ℝ => archXKernel g x) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  obtain ⟨C1, hC1_nonneg, hC1⟩ := archXKernel_near_zero_bound hg
  obtain ⟨C2, hC2_nonneg, hC2⟩ := archXKernel_tail_bound hg
  have hnear : IntegrableOn (fun x : ℝ => archXKernel g x) (Set.Ioc (0 : ℝ) 1) := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ => archXKernel g x)
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      exact (continuousOn_archXKernel hg.continuous).mono (fun x hx => hx.1)
    refine Integrable.of_bound hmeas C1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs]
    exact hC1 x hx.1 hx.2
  have htail : IntegrableOn (fun x : ℝ => archXKernel g x) (Set.Ioi (1 : ℝ)) := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ => archXKernel g x)
        (volume.restrict (Set.Ioi (1 : ℝ))) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (continuousOn_archXKernel hg.continuous).mono
        (fun x hx => Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp hx)))
    have hexp : Integrable (fun x : ℝ => C2 * Real.exp (-x / 2))
        (volume.restrict (Set.Ioi (1 : ℝ))) := by
      have h := exp_neg_integrableOn_Ioi (a := (1 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num)
      have h' : Integrable (fun x : ℝ => Real.exp (-x / 2))
          (volume.restrict (Set.Ioi (1 : ℝ))) := by
        refine h.congr ?_
        filter_upwards with x
        congr 1
        ring
      exact h'.const_mul C2
    refine Integrable.mono' hexp hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs]
    exact hC2 x (le_of_lt hx)
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]
  exact IntegrableOn.union hnear htail


lemma integrable_phi {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Integrable (fun t : ℝ => (Arch.fhat g (t : ℂ)).re) := by
  have hf : Integrable (fun t : ℝ => Arch.fhat g (t : ℂ)) :=
    Arch.integrable_fhat hg.continuous hg.contDiff hg.compact_support
  exact Complex.reCLM.integrable_comp hf

lemma integral_phi_eq_two_pi_g0 {g : ℝ → ℝ} (hg : EvenRealTest g) :
    ∫ t : ℝ, (Arch.fhat g (t : ℂ)).re = 2 * Real.pi * g 0 := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hzero := Arch.fourier_inversion_cos_zero hg.continuous hg.contDiff hg.compact_support hg.even
  have hcancel : ∀ y : ℝ, (2 * Real.pi) * ((1 / (2 * Real.pi)) * y) = y := by
    intro y
    have h : (2 * Real.pi) * (1 / (2 * Real.pi)) = 1 := by
      field_simp [h2pi]
    rw [← mul_assoc, h, one_mul]
  calc
    ∫ t : ℝ, (Arch.fhat g (t : ℂ)).re =
        (2 * Real.pi) * ((1 / (2 * Real.pi)) *
          ∫ t : ℝ, (Arch.fhat g (t : ℂ)).re) := (hcancel _).symm
    _ = 2 * Real.pi * g 0 := by rw [hzero]

lemma integrable_phi_mul_archK_inner {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Integrable (fun t : ℝ => (Arch.fhat g (t : ℂ)).re *
      (∫ x : ℝ in Set.Ioi (0 : ℝ), Arch.archK t x)) volume := by
  have hjoint := integrable_archK_mul_phi hg
  have hleft := hjoint.integral_prod_left
  refine hleft.congr ?_
  filter_upwards with t
  change ∫ y : ℝ in Set.Ioi (0 : ℝ),
      (Arch.fhat g (t : ℂ)).re * Arch.archK t y =
    (Arch.fhat g (t : ℂ)).re *
      ∫ x : ℝ in Set.Ioi (0 : ℝ), Arch.archK t x
  rw [integral_const_mul]

/-- Under the Gauss representation hypothesis, the archimedean integral (4.3) is the
`t`-integral of the `x`-kernel, and Fubini/Fourier inversion evaluates it. -/
lemma archIntegral_eq_gauss_eval {g : ℝ → ℝ} (hg : EvenRealTest g) (hG : GaussDigamma) :
    archIntegral g = (-Real.log Real.pi - Real.eulerMascheroniConstant) * g 0 +
      ∫ x : ℝ in Set.Ioi (0 : ℝ), archXKernel g x := by
  have hphi_int : Integrable (fun t : ℝ => (Arch.fhat g (t : ℂ)).re) := integrable_phi hg
  have hprod_int : Integrable (fun t : ℝ => (Arch.fhat g (t : ℂ)).re *
      (∫ x : ℝ in Set.Ioi (0 : ℝ), Arch.archK t x)) volume :=
    integrable_phi_mul_archK_inner hg
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  -- Rewrite the integrand using the Gauss representation.
  have hrewrite : archIntegral g =
      (1 / (2 * Real.pi)) * ∫ t : ℝ, (Arch.fhat g (t : ℂ)).re *
        (-Real.log Real.pi + (-Real.eulerMascheroniConstant +
          ∫ x : ℝ in Set.Ioi (0 : ℝ), Arch.archK t x)) := by
    simp only [archIntegral]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    rw [cosine_transform_eq_re_fhat hg t]
    rw [digamma_repr_of_gauss hG t]
  rw [hrewrite]
  have hlin : ∫ t : ℝ, (Arch.fhat g (t : ℂ)).re *
        (-Real.log Real.pi + (-Real.eulerMascheroniConstant +
          ∫ x : ℝ in Set.Ioi (0 : ℝ), Arch.archK t x)) =
      ((-Real.log Real.pi - Real.eulerMascheroniConstant) *
          (∫ t : ℝ, (Arch.fhat g (t : ℂ)).re)) +
        (∫ t : ℝ, (Arch.fhat g (t : ℂ)).re *
          (∫ x : ℝ in Set.Ioi (0 : ℝ), Arch.archK t x)) := by
    have hpoint : (fun t : ℝ => (Arch.fhat g (t : ℂ)).re *
        (-Real.log Real.pi + (-Real.eulerMascheroniConstant +
          ∫ x : ℝ in Set.Ioi (0 : ℝ), Arch.archK t x))) =
        fun t : ℝ => (-Real.log Real.pi - Real.eulerMascheroniConstant) *
            (Arch.fhat g (t : ℂ)).re +
          (Arch.fhat g (t : ℂ)).re *
            (∫ x : ℝ in Set.Ioi (0 : ℝ), Arch.archK t x) := by
      ext t
      ring
    rw [hpoint, integral_add (hphi_int.const_mul _) hprod_int, integral_const_mul]
  rw [hlin]
  have hphi := integral_phi_eq_two_pi_g0 hg
  have hswap := integral_archK_swap hg
  rw [hphi, hswap]
  simp only [archXKernel]
  field_simp [h2pi]

/-- Evaluation of the elementary tail integral
`∫_a^∞ 2 e^{-2x}/(1 - e^{-2x}) dx = -log(1 - e^{-2a})`. -/
lemma integral_tail_kernel {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ in Set.Ioi a, 2 * Real.exp (-2 * x) / (1 - Real.exp (-2 * x)) =
      -Real.log (1 - Real.exp (-2 * a)) := by
  let f : ℝ → ℝ := fun x => Real.log (1 - Real.exp (-2 * x))
  let f' : ℝ → ℝ := fun x => 2 * Real.exp (-2 * x) / (1 - Real.exp (-2 * x))
  have hderiv : ∀ x ∈ Set.Ici a, HasDerivAt f (f' x) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx
    have h1 : HasDerivAt (fun y : ℝ => Real.exp (-2 * y))
        (-(2 * Real.exp (-2 * x))) x := by
      have hlin : HasDerivAt (fun y : ℝ => -2 * y) (-2) x := by
        simpa using ((hasDerivAt_id x).const_mul (-2 : ℝ))
      convert hlin.exp using 1
      ring
    have hinner : HasDerivAt (fun y : ℝ => 1 - Real.exp (-2 * y))
        (2 * Real.exp (-2 * x)) x := by
      simpa using h1.const_sub (1 : ℝ)
    have hlog := hinner.log (ne_of_gt (den_pos hxpos))
    simpa [f, f'] using hlog
  have hint : IntegrableOn f' (Set.Ioi a) := by
    have hbase : IntegrableOn (fun x : ℝ => Real.exp (-2 * x)) (Set.Ioi a) := by
      have h := exp_neg_integrableOn_Ioi (a := a) (b := (2 : ℝ)) (by norm_num)
      refine h.congr ?_
      filter_upwards with x
      congr 1
    have hbound : IntegrableOn
        (fun x : ℝ => (2 / (1 - Real.exp (-2 * a))) * Real.exp (-2 * x)) (Set.Ioi a) :=
      hbase.const_mul _
    have hD0_pos : 0 < 1 - Real.exp (-2 * a) := den_pos ha
    have hmeas : AEStronglyMeasurable f' (volume.restrict (Set.Ioi a)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro x hx
      have hxpos : 0 < x := lt_trans ha hx
      have hnum : ContinuousAt (fun y : ℝ => 2 * Real.exp (-2 * y)) x :=
        (by fun_prop : Continuous fun y : ℝ => 2 * Real.exp (-2 * y)).continuousAt
      have hden : ContinuousAt (fun y : ℝ => 1 - Real.exp (-2 * y)) x :=
        (by fun_prop : Continuous fun y : ℝ => 1 - Real.exp (-2 * y)).continuousAt
      have hdiv : ContinuousAt (fun y : ℝ =>
          2 * Real.exp (-2 * y) / (1 - Real.exp (-2 * y))) x :=
        hnum.div hden (ne_of_gt (den_pos hxpos))
      simpa only [f'] using hdiv.continuousWithinAt
    refine hbound.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxpos : 0 < x := lt_trans ha hx
    have hD_pos : 0 < 1 - Real.exp (-2 * x) := den_pos hxpos
    have hD_ge : 1 - Real.exp (-2 * a) ≤ 1 - Real.exp (-2 * x) := by
      have : Real.exp (-2 * x) ≤ Real.exp (-2 * a) :=
        Real.exp_le_exp.mpr (by linarith [Set.mem_Ioi.mp hx])
      linarith
    have hposnum : 0 < 2 * Real.exp (-2 * x) := by positivity
    simp only [f']
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hposnum, abs_of_pos hD_pos]
    calc
      2 * Real.exp (-2 * x) / (1 - Real.exp (-2 * x))
          ≤ 2 * Real.exp (-2 * x) / (1 - Real.exp (-2 * a)) :=
            div_le_div_of_nonneg_left (le_of_lt hposnum) hD0_pos hD_ge
      _ = (2 / (1 - Real.exp (-2 * a))) * Real.exp (-2 * x) := by ring
  have hlim : Tendsto f atTop (𝓝 0) := by
    have hlin : Tendsto (fun x : ℝ => -2 * x) atTop atBot := by
      simpa using (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
    have hexp0 : Tendsto (fun x : ℝ => Real.exp (-2 * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlin
    have h1 : Tendsto (fun x : ℝ => 1 - Real.exp (-2 * x)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub hexp0)
    have hlog := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h1
    simpa [f, Real.log_one, Function.comp_def] using hlog
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (f := f) (f' := f')
    (a := a) hderiv hint hlim
  simpa [f, f'] using h

/-- Tail evaluation for the `x`-space kernel when `g` is supported in `[-2L,2L]`. -/
lemma integral_archXKernel_tail {g : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hsupp : ∀ u : ℝ, 2 * L < |u| → g u = 0) :
    ∫ x : ℝ in Set.Ioi (2 * L), archXKernel g x =
      -Real.log (1 - Real.exp (-4 * L)) * g 0 := by
  have hpt : ∀ x ∈ Set.Ioi (2 * L), archXKernel g x =
      g 0 * (2 * Real.exp (-2 * x) / (1 - Real.exp (-2 * x))) := by
    intro x hx
    have hx2 : 2 * L < x := Set.mem_Ioi.mp hx
    have hxpos : 0 < x := lt_trans (by linarith) hx2
    have hgx : g x = 0 := hsupp x (by rwa [abs_of_pos hxpos])
    simp only [archXKernel, hgx]
    ring
  calc
    ∫ x : ℝ in Set.Ioi (2 * L), archXKernel g x =
        ∫ x : ℝ in Set.Ioi (2 * L),
          g 0 * (2 * Real.exp (-2 * x) / (1 - Real.exp (-2 * x))) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro x hx
          exact hpt x hx
    _ = g 0 * ∫ x : ℝ in Set.Ioi (2 * L),
          2 * Real.exp (-2 * x) / (1 - Real.exp (-2 * x)) := by
          rw [integral_const_mul]
    _ = g 0 * (-Real.log (1 - Real.exp (-2 * (2 * L)))) := by
          rw [integral_tail_kernel (by positivity : 0 < 2 * L)]
    _ = -Real.log (1 - Real.exp (-4 * L)) * g 0 := by
          rw [show -2 * (2 * L) = -4 * L by ring]
          ring


/-- Split the `x`-integral over `(0,∞)` at `2L`. -/
lemma integral_archXKernel_split {g : ℝ → ℝ} (hg : EvenRealTest g) {L : ℝ} (hL : 0 < L) :
    ∫ x : ℝ in Set.Ioi (0 : ℝ), archXKernel g x =
      (∫ x : ℝ in Set.Icc (0 : ℝ) (2 * L), archXKernel g x) +
        ∫ x : ℝ in Set.Ioi (2 * L), archXKernel g x := by
  have hint : Integrable (fun x : ℝ => archXKernel g x)
      (volume.restrict (Set.Ioi (0 : ℝ))) := integrable_archXKernel hg
  have hIoc : IntegrableOn (fun x : ℝ => archXKernel g x) (Set.Ioc (0 : ℝ) (2 * L)) :=
    hint.mono_measure (Measure.restrict_mono (fun x hx => hx.1) le_rfl)
  have hInt : IntervalIntegrable (fun x : ℝ => archXKernel g x) volume (0 : ℝ) (2 * L) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ 2 * L)).2 hIoc
  have htail : IntegrableOn (fun x : ℝ => archXKernel g x) (Set.Ioi (2 * L)) :=
    hint.mono_measure (Measure.restrict_mono (fun x hx => by
      have hx2 : 2 * L < x := Set.mem_Ioi.mp hx
      exact Set.mem_Ioi.mpr (lt_trans (by linarith) hx2)) le_rfl)
  have hsplit := intervalIntegral.integral_interval_add_Ioi' hInt htail
  calc
    ∫ x : ℝ in Set.Ioi (0 : ℝ), archXKernel g x =
        (∫ x : ℝ in (0 : ℝ)..(2 * L), archXKernel g x) +
          ∫ x : ℝ in Set.Ioi (2 * L), archXKernel g x := hsplit.symm
    _ = (∫ x : ℝ in Set.Ioc (0 : ℝ) (2 * L), archXKernel g x) +
          ∫ x : ℝ in Set.Ioi (2 * L), archXKernel g x := by
          rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * L)]
    _ = (∫ x : ℝ in Set.Icc (0 : ℝ) (2 * L), archXKernel g x) +
          ∫ x : ℝ in Set.Ioi (2 * L), archXKernel g x := by
          rw [integral_Icc_eq_integral_Ioc]

/-- The general form of the archimedean identity (4.3) for every even real `C^∞`
test function `g` supported in `[-2L,2L]`, conditional on the Gauss representation (4.5). -/
theorem archimedeanIdentity_general (hG : GaussDigamma) {g : ℝ → ℝ} (hg : EvenRealTest g)
    {L : ℝ} (hL : 0 < L) (hsupp : ∀ u : ℝ, 2 * L < |u| → g u = 0) :
    archIntegral g = archX g L := by
  have heval := archIntegral_eq_gauss_eval hg hG
  have hsplit := integral_archXKernel_split hg hL
  have htail := integral_archXKernel_tail (g := g) hL hsupp
  rw [heval, hsplit, htail]
  simp only [archX, archXKernel]
  ring

/-- The archimedean identity (4.3) for `g = f * f` with `supp f ⊆ [-L,L]`,
conditional on the Gauss representation (4.5). -/
theorem archimedeanIdentity_from_gauss (hG : GaussDigamma) :
    WeilEF.ArchimedeanIdentity := by
  intro f L hf hL hsupp
  have hg : EvenRealTest (WeilEF.convSelf f) := WeilEF.convSelf_evenRealTest hf
  have hsuppg : ∀ u : ℝ, 2 * L < |u| → WeilEF.convSelf f u = 0 :=
    fun u hu => convSelf_support hsupp hu
  exact archimedeanIdentity_general hG hg hL hsuppg

theorem archimedeanIdentity_general_arch (hG : Arch.GaussDigammaIntegral)
    {g : ℝ → ℝ} (hg : EvenRealTest g) {L : ℝ} (hL : 0 < L)
    (hsupp : ∀ u : ℝ, 2 * L < |u| → g u = 0) :
    archIntegral g = archX g L :=
  archimedeanIdentity_general (gaussDigamma_iff_arch.mpr hG) hg hL hsupp

theorem archimedeanIdentity_from_arch_gauss (hG : Arch.GaussDigammaIntegral) :
    WeilEF.ArchimedeanIdentity :=
  archimedeanIdentity_from_gauss (gaussDigamma_iff_arch.mpr hG)


theorem weilQ_eq_geometric_of_gauss (hEF : ExplicitFormula) (hconv : WeilConvergence)
    (hG : Arch.GaussDigammaIntegral) {f : ℝ → ℝ} (hf : EvenRealTest f) {L : ℝ} (hL : 0 < L)
    (hsupp : ∀ u : ℝ, L < |u| → f u = 0) :
    WeilQ f = geometricSide f L :=
  WeilEF.weilQ_eq_geometric hEF hconv (archimedeanIdentity_from_arch_gauss hG) hf hL hsupp

theorem weil_criterion_geometric_of_gauss (hEF : ExplicitFormula) (hconv : WeilConvergence)
    (hG : Arch.GaussDigammaIntegral) (hconverse : WeilConverse) :
    RiemannHypothesis ↔ GeometricPositivity :=
  WeilEF.weil_criterion_geometric hEF hconv (archimedeanIdentity_from_arch_gauss hG) hconverse

end WeilArch


#print axioms WeilArch.gaussDigamma_iff_arch
#print axioms WeilArch.archIntegral_eq_gauss_eval
#print axioms WeilArch.archimedeanIdentity_general
#print axioms WeilArch.archimedeanIdentity_from_gauss
#print axioms WeilArch.archimedeanIdentity_general_arch
#print axioms WeilArch.archimedeanIdentity_from_arch_gauss
#print axioms WeilArch.weilQ_eq_geometric_of_gauss
#print axioms WeilArch.weil_criterion_geometric_of_gauss



namespace WeilArch

open WeilEF Arch

/-- **Gauss's digamma representation** (4.5), proved unconditionally. -/
theorem gaussDigamma : WeilArch.GaussDigamma :=
  GaussProof.gaussDigamma

/-- The archimedean integral representation of the digamma function including integrability. -/
theorem archGaussDigammaIntegral : Arch.GaussDigammaIntegral :=
  WeilArch.gaussDigamma_iff_arch.mp gaussDigamma

/-- The x-space archimedean identity (4.3) of the Weil explicit formula, unconditional. -/
theorem archimedeanIdentity : WeilEF.ArchimedeanIdentity :=
  WeilArch.archimedeanIdentity_from_gauss gaussDigamma

/-- The general form of the archimedean identity (4.3) for every even smooth compactly supported
test function, unconditional. -/
theorem archimedeanIdentity_general_unconditional {g : ℝ → ℝ} (hg : EvenRealTest g) {L : ℝ}
    (hL : 0 < L) (hsupp : ∀ u : ℝ, 2 * L < |u| → g u = 0) :
    archIntegral g = archX g L :=
  WeilArch.archimedeanIdentity_general gaussDigamma hg hL hsupp

theorem weilQ_eq_geometric_unconditional (hEF : ExplicitFormula) (hconv : WeilConvergence)
    {f : ℝ → ℝ} (hf : EvenRealTest f) {L : ℝ} (hL : 0 < L)
    (hsupp : ∀ u : ℝ, L < |u| → f u = 0) :
    WeilQ f = geometricSide f L :=
  WeilEF.weilQ_eq_geometric hEF hconv (archimedeanIdentity_from_arch_gauss archGaussDigammaIntegral)
    hf hL hsupp

theorem weil_criterion_geometric_unconditional (hEF : ExplicitFormula) (hconv : WeilConvergence)
    (hconverse : WeilConverse) :
    RiemannHypothesis ↔ GeometricPositivity :=
  WeilEF.weil_criterion_geometric hEF hconv
    (archimedeanIdentity_from_arch_gauss archGaussDigammaIntegral) hconverse

end WeilArch

#print axioms WeilArch.gaussDigamma
#print axioms WeilArch.archGaussDigammaIntegral
#print axioms WeilArch.archimedeanIdentity
#print axioms WeilArch.archimedeanIdentity_general_unconditional
#print axioms WeilArch.weilQ_eq_geometric_unconditional
#print axioms WeilArch.weil_criterion_geometric_unconditional
