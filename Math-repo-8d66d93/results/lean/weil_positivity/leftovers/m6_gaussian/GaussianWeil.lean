import Mathlib
import weil_explicit_formula

open Real Filter MeasureTheory Complex
open scoped Topology ContDiff

noncomputable section

namespace GaussianWeil

open WeilEF

/-! ## The Gaussian test function and its Fourier/Mellin transforms -/

/-- The Gaussian test function `g_a(u) = exp(-a u^2)`. -/
noncomputable def gauss (a : ℝ) (u : ℝ) : ℝ := Real.exp (-a * u ^ 2)

lemma gauss_zero (a : ℝ) : gauss a 0 = 1 := by simp [gauss]

lemma gauss_even (a : ℝ) : Function.Even (gauss a) := by
  intro u
  simp [gauss]

lemma gauss_pos (a u : ℝ) : 0 < gauss a u := Real.exp_pos _

lemma gauss_contDiff (a : ℝ) : ContDiff ℝ ∞ (gauss a) := by
  unfold gauss
  fun_prop

lemma gauss_continuous (a : ℝ) : Continuous (gauss a) := (gauss_contDiff a).continuous

lemma integrable_gauss {a : ℝ} (ha : 0 < a) : Integrable (gauss a) :=
  integrable_exp_neg_mul_sq (b := a) ha

lemma ofReal_gauss_eq (a u : ℝ) :
    (gauss a u : ℂ) = Complex.exp (-(a : ℂ) * (u : ℂ) ^ 2) := by
  simp only [gauss]
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

lemma sqrt_pi_div_eq_cpow {a : ℝ} (ha : 0 < a) :
    ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) = ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) := by
  have hx : (0 : ℝ) ≤ Real.pi / a := (div_pos Real.pi_pos ha).le
  rw [Real.sqrt_eq_rpow]
  calc (((Real.pi / a : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
      = ((Real.pi / a : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := Complex.ofReal_cpow hx _
    _ = ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) := by
        congr 1
        · push_cast
          ring
        · norm_num

/-- The Fourier transform `fhat` of the Gaussian, in the convention of
`WeilEF.fhat` (i.e. `∫ u, g(u) e^{i z u} du`). -/
theorem fhat_gauss {a : ℝ} (ha : 0 < a) (z : ℂ) :
    fhat (gauss a) z =
      ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) * Complex.exp (-z ^ 2 / (4 * (a : ℂ))) := by
  rw [sqrt_pi_div_eq_cpow ha]
  have hb : 0 < ((a : ℂ)).re := by simpa using ha
  have h := fourierIntegral_gaussian (b := (a : ℂ)) hb z
  simp only [fhat]
  rw [← h]
  apply integral_congr_ae
  filter_upwards with u
  rw [ofReal_gauss_eq, mul_comm]

/-- For an even integrable real function `f`, the complex Fourier transform at a real
frequency `t` is the real cosine transform. -/
lemma fhat_eq_cos_of_integrable {f : ℝ → ℝ} (hfint : Integrable f)
    (hf : Function.Even f) (t : ℝ) :
    fhat f (t : ℂ) = ((∫ u : ℝ, f u * Real.cos (t * u)) : ℂ) := by
  have hcos_int : Integrable (fun u : ℝ => (f u : ℂ) * (Real.cos (t * u) : ℂ)) :=
    hfint.ofReal.mul_bdd (by fun_prop) (Eventually.of_forall fun u => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_cos_le_one _)
  have hsin_int : Integrable (fun u : ℝ => (f u : ℂ) * (Real.sin (t * u) : ℂ)) :=
    hfint.ofReal.mul_bdd (by fun_prop) (Eventually.of_forall fun u => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_sin_le_one _)
  have h_exp : ∀ u : ℝ, (f u : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))
      = (f u : ℂ) * (Real.cos (t * u) : ℂ)
        + Complex.I * ((f u : ℂ) * (Real.sin (t * u) : ℂ)) := by
    intro u
    have harg : Complex.I * (t : ℂ) * (u : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring_nf
  have hsin : ∫ u : ℝ, (f u : ℂ) * (Real.sin (t * u) : ℂ) = 0 := by
    have h2 : (fun u : ℝ => (f u : ℂ) * (Real.sin (t * u) : ℂ))
        = fun u => ((f u * Real.sin (t * u) : ℝ) : ℂ) := by
      ext u
      push_cast
      ring
    rw [h2]
    have hI : (∫ a : ℝ, (↑(f a * Real.sin (t * a)) : ℂ))
        = ↑(∫ a : ℝ, f a * Real.sin (t * a)) := integral_ofReal (𝕜 := ℂ)
    rw [hI]
    have hzero : ∫ u : ℝ, f u * Real.sin (t * u) = 0 := by
      have hodd : ∀ u : ℝ, f (-u) * Real.sin (t * (-u)) = -(f u * Real.sin (t * u)) := by
        intro u
        rw [hf u]
        have : t * -u = -(t * u) := by ring
        rw [this, Real.sin_neg]
        ring
      have h := integral_neg_eq_self (fun u : ℝ => f u * Real.sin (t * u)) volume
      have h2' : ∫ u : ℝ, f (-u) * Real.sin (t * (-u))
          = - ∫ u : ℝ, f u * Real.sin (t * u) := by
        simp_rw [hodd]
        rw [integral_neg]
      rw [h2'] at h
      linarith
    rw [hzero]
    simp
  have hcos_cast : (fun u : ℝ => (f u : ℂ) * (Real.cos (t * u) : ℂ))
      = fun u => ((f u * Real.cos (t * u) : ℝ) : ℂ) := by
    ext u
    push_cast
    ring
  simp only [fhat]
  simp_rw [h_exp]
  rw [integral_add hcos_int (hsin_int.const_mul Complex.I), integral_const_mul, hsin,
    mul_zero, add_zero, hcos_cast]

/-- The real cosine transform of the Gaussian. -/
theorem integral_gauss_cos {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ∫ u : ℝ, gauss a u * Real.cos (t * u) =
      Real.sqrt (Real.pi / a) * Real.exp (-t ^ 2 / (4 * a)) := by
  have h1 := fhat_eq_cos_of_integrable (integrable_gauss ha) (gauss_even a) t
  have h2 := fhat_gauss ha (t : ℂ)
  rw [h1] at h2
  have hre := congrArg Complex.re h2
  have hcast : (fun u : ℝ => (gauss a u : ℂ) * (Real.cos (t * u) : ℂ))
      = fun u => ((gauss a u * Real.cos (t * u) : ℝ) : ℂ) := by
    ext u
    push_cast
    ring
  have hI : (∫ u : ℝ, (↑(gauss a u * Real.cos (t * u)) : ℂ))
      = ↑(∫ u : ℝ, gauss a u * Real.cos (t * u)) := integral_ofReal (𝕜 := ℂ)
  rw [hcast, hI, Complex.ofReal_re] at hre
  have harg : -((t : ℂ) ^ 2) / (4 * (a : ℂ)) = ((-(t ^ 2 / (4 * a)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  simpa [neg_div] using hre

/-- The `Φ` (Mellin) transform of the Gaussian:
`Φ_a(s) = ∫ exp(-a u^2) exp((s - 1/2) u) du = sqrt(π/a) exp((s-1/2)^2/(4a))`. -/
theorem Phi_gauss {a : ℝ} (ha : 0 < a) (s : ℂ) :
    Phi (gauss a) s =
      ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
        Complex.exp ((s - 1 / 2) ^ 2 / (4 * (a : ℂ))) := by
  rw [Phi_eq_fhat, fhat_gauss ha]
  congr 2
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hsq : Complex.I ^ 2 = -1 := Complex.I_sq
  field_simp [hI]
  rw [hsq]
  ring

/-! ## The archimedean kernel of (4.5) and its Gaussian integrals -/

/-- The archimedean kernel `2(e^{-2x} - e^{-x/2} cos(tx))/(1 - e^{-2x})` of (4.5). -/
noncomputable def archK (t x : ℝ) : ℝ :=
  2 * (Real.exp (-2 * x) - Real.exp (-x / 2) * Real.cos (t * x)) / (1 - Real.exp (-2 * x))

/-- The real-part Gauss digamma representation (4.5) of the note, in the exact form
needed for the Gaussian archimedean identity:
`Re ψ(1/4 + it/2) = -γ + ∫_0^∞ archK(t,x) dx`. -/
def GaussDigammaCosine : Prop :=
  ∀ t : ℝ, (Complex.digamma (1 / 4 + Complex.I * t / 2)).re =
    -Real.eulerMascheroniConstant + ∫ x : ℝ in Set.Ioi (0 : ℝ), archK t x

lemma exp_neg_deriv' (z : ℝ) : deriv (fun z : ℝ => Real.exp (-z)) z = -Real.exp (-z) := by
  have h : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-z)) z := by
    have h : HasDerivAt (fun z : ℝ => -z) (-1) z := (hasDerivAt_id z).neg
    have h2 := h.exp
    convert h2 using 1
    ring
  exact h.deriv

lemma exp_neg_sub_exp_neg_abs_le' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-y) - Real.exp (-x)| ≤ |y - x| := by
  have hdiff : ∀ z ∈ Set.Ici (0 : ℝ), DifferentiableAt ℝ (fun z : ℝ => Real.exp (-z)) z := by
    intro z _
    have h : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-z)) z := by
      have h : HasDerivAt (fun z : ℝ => -z) (-1) z := (hasDerivAt_id z).neg
      have h2 := h.exp
      convert h2 using 1
      ring
    exact h.differentiableAt
  have hbound : ∀ z ∈ Set.Ici (0 : ℝ), ‖deriv (fun z : ℝ => Real.exp (-z)) z‖ ≤ (1 : ℝ) := by
    intro z hz
    rw [exp_neg_deriv']
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ici.mp hz])
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun z : ℝ => Real.exp (-z))
    (s := Set.Ici (0 : ℝ)) (C := (1 : ℝ)) hdiff hbound (convex_Ici 0) hx hy
  simpa [Real.norm_eq_abs] using h

lemma one_sub_cos_le_sq_div_two' (y : ℝ) : 1 - Real.cos y ≤ y ^ 2 / 2 := by
  have h : 1 - Real.cos y = 2 * (Real.sin (y / 2)) ^ 2 := by
    have h2 : Real.cos (y / 2) ^ 2 + Real.sin (y / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (y / 2)
    have h3 := Real.cos_two_mul (y / 2)
    rw [show 2 * (y / 2) = y by ring] at h3
    nlinarith [h3, h2]
  rw [h]
  have hsin : |Real.sin (y / 2)| ≤ |y / 2| := Real.abs_sin_le_abs
  have hsq : (Real.sin (y / 2)) ^ 2 ≤ (y / 2) ^ 2 := by
    have := sq_le_sq.mpr hsin
    simpa [sq_abs] using this
  nlinarith [hsq]

lemma one_sub_exp_neg_ge' {x : ℝ} (hx : 0 ≤ x) : 2 * x / (1 + 2 * x) ≤ 1 - Real.exp (-2 * x) := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by
    simpa [add_comm] using Real.add_one_le_exp (2 * x)
  have hpos : 0 < 1 + 2 * x := by linarith
  have h2 : Real.exp (-2 * x) ≤ 1 / (1 + 2 * x) := by
    rw [show (-2 * x : ℝ) = -(2 * x) by ring, Real.exp_neg]
    simpa only [one_div] using inv_anti₀ hpos h1
  have h3 : 1 - 1 / (1 + 2 * x) = 2 * x / (1 + 2 * x) := by
    field_simp
    ring
  linarith

lemma one_sub_exp_neg2_pos {x : ℝ} (hx : 0 < x) : 0 < 1 - Real.exp (-2 * x) := by
  have hlt : Real.exp (-2 * x) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  linarith

/-- A clean polynomial-times-exponential bound for the archimedean kernel. -/
lemma archK_abs_le (t x : ℝ) (hx : 0 < x) :
    |archK t x| ≤ 3 * (4 + t ^ 2) * Real.exp (-x / 2) := by
  have hexp : 0 < Real.exp (-x / 2) := Real.exp_pos _
  have hden : 0 < 1 - Real.exp (-2 * x) := one_sub_exp_neg2_pos hx
  have hnum : |Real.exp (-2 * x) - Real.exp (-x / 2) * Real.cos (t * x)|
      ≤ 2 * x + t ^ 2 * x ^ 2 / 2 := by
    have h1 : |Real.exp (-2 * x) - Real.exp (-x / 2)| ≤ (3 / 2) * x := by
      have h := exp_neg_sub_exp_neg_abs_le' (x := x / 2) (y := 2 * x) (by positivity) (by positivity)
      have hsub : 2 * x - x / 2 = (3 / 2) * x := by ring
      rw [hsub, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (3 / 2) * x)] at h
      convert h using 2 <;> ring
    have h2 : |Real.exp (-x / 2) * (1 - Real.cos (t * x))| ≤ t ^ 2 * x ^ 2 / 2 := by
      rw [abs_mul, abs_of_pos hexp]
      have hcos : 0 ≤ 1 - Real.cos (t * x) := by linarith [Real.cos_le_one (t * x)]
      rw [abs_of_nonneg hcos]
      have hle := one_sub_cos_le_sq_div_two' (t * x)
      have hexp_le : Real.exp (-x / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc Real.exp (-x / 2) * (1 - Real.cos (t * x))
          ≤ 1 * ((t * x) ^ 2 / 2) := by
            exact mul_le_mul hexp_le hle hcos (by norm_num)
        _ = t ^ 2 * x ^ 2 / 2 := by ring
    calc |Real.exp (-2 * x) - Real.exp (-x / 2) * Real.cos (t * x)|
        = |(Real.exp (-2 * x) - Real.exp (-x / 2)) + Real.exp (-x / 2) * (1 - Real.cos (t * x))| := by
          congr 1; ring
      _ ≤ |Real.exp (-2 * x) - Real.exp (-x / 2)| + |Real.exp (-x / 2) * (1 - Real.cos (t * x))| :=
          abs_add_le _ _
      _ ≤ (3 / 2) * x + t ^ 2 * x ^ 2 / 2 := by linarith
      _ ≤ 2 * x + t ^ 2 * x ^ 2 / 2 := by nlinarith [sq_nonneg t, hx]
  rw [archK, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hden]
  by_cases hx1 : x ≤ 1
  · have hden_ge : (2 / 3) * x ≤ 1 - Real.exp (-2 * x) := by
      have h := one_sub_exp_neg_ge' hx.le
      have h1 : (2 / 3) * x ≤ 2 * x / (1 + 2 * x) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + 2 * x)]
        nlinarith [hx, hx1]
      linarith
    have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-x / 2) := by
      have hmono : Real.exp (-(1 / 2)) ≤ Real.exp (-x / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
        have := Real.add_one_le_exp (-(1 / 2 : ℝ))
        linarith
      linarith
    have hcore : 2 * |Real.exp (-2 * x) - Real.exp (-x / 2) * Real.cos (t * x)|
        / (1 - Real.exp (-2 * x)) ≤ 6 + (3 / 2) * t ^ 2 := by
      rw [div_le_iff₀ hden]
      have h1 : 2 * |Real.exp (-2 * x) - Real.exp (-x / 2) * Real.cos (t * x)|
          ≤ (4 + t ^ 2) * x := by
        have hx2 : x ^ 2 ≤ x := by nlinarith [hx, hx1]
        nlinarith [hnum, mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hx2)]
      have h2 : (6 + (3 / 2) * t ^ 2) * ((2 / 3) * x) = (4 + t ^ 2) * x := by ring
      have h3 := mul_le_mul_of_nonneg_left hden_ge (by positivity : (0 : ℝ) ≤ 6 + (3 / 2) * t ^ 2)
      nlinarith [h1, h2, h3]
    calc 2 * |Real.exp (-2 * x) - Real.exp (-x / 2) * Real.cos (t * x)|
          / (1 - Real.exp (-2 * x)) ≤ 6 + (3 / 2) * t ^ 2 := hcore
      _ ≤ 3 * (4 + t ^ 2) * Real.exp (-x / 2) := by
          nlinarith [hexp_ge, sq_nonneg t, hexp]
  · push Not at hx1
    have hden_ge : (1 / 2 : ℝ) ≤ 1 - Real.exp (-2 * x) := by
      have hge2 : (2 : ℝ) ≤ Real.exp (2 * x) := by
        have h := Real.add_one_le_exp (2 * x)
        have h1 : (0 : ℝ) ≤ 2 * x := by linarith
        have h2 : Real.exp 0 ≤ Real.exp (2 * x) := Real.exp_le_exp.mpr h1
        rw [Real.exp_zero] at h2
        linarith
      have he : Real.exp (-2 * x) = (Real.exp (2 * x))⁻¹ := by
        rw [← Real.exp_neg]
        congr 1
        ring
      rw [he]
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hge2
      norm_num at this ⊢
      linarith
    have hnum2 : |Real.exp (-2 * x) - Real.exp (-x / 2) * Real.cos (t * x)|
        ≤ 2 * Real.exp (-x / 2) := by
      calc |Real.exp (-2 * x) - Real.exp (-x / 2) * Real.cos (t * x)|
          ≤ |Real.exp (-2 * x)| + |Real.exp (-x / 2) * Real.cos (t * x)| := abs_sub _ _
        _ ≤ Real.exp (-x / 2) + Real.exp (-x / 2) := by
            have h1 : |Real.exp (-2 * x)| = Real.exp (-2 * x) := abs_of_pos (Real.exp_pos _)
            have h2 : |Real.exp (-x / 2) * Real.cos (t * x)|
                = Real.exp (-x / 2) * |Real.cos (t * x)| := by
              rw [abs_mul, abs_of_pos hexp]
            rw [h1, h2]
            have hcosle : |Real.cos (t * x)| ≤ 1 := Real.abs_cos_le_one _
            have hle : Real.exp (-2 * x) ≤ Real.exp (-x / 2) := Real.exp_le_exp.mpr (by linarith)
            nlinarith [hexp, hcosle, hle]
        _ = 2 * Real.exp (-x / 2) := by ring
    have hcore : 2 * |Real.exp (-2 * x) - Real.exp (-x / 2) * Real.cos (t * x)|
        / (1 - Real.exp (-2 * x)) ≤ 8 * Real.exp (-x / 2) := by
      rw [div_le_iff₀ hden]
      nlinarith [hnum2, hden_ge, hexp]
    calc 2 * |Real.exp (-2 * x) - Real.exp (-x / 2) * Real.cos (t * x)|
          / (1 - Real.exp (-2 * x)) ≤ 8 * Real.exp (-x / 2) := hcore
      _ ≤ 3 * (4 + t ^ 2) * Real.exp (-x / 2) := by
          nlinarith [sq_nonneg t, hexp]

/-- The cosine transform `φ_a(t) = ∫ g_a(u) cos(tu) du` of the Gaussian. -/
noncomputable def phi (a : ℝ) (t : ℝ) : ℝ := ∫ u : ℝ, gauss a u * Real.cos (t * u)

lemma phi_eq_exp {a : ℝ} (ha : 0 < a) :
    phi a = fun t : ℝ => Real.sqrt (Real.pi / a) * Real.exp (-(1 / (4 * a)) * t ^ 2) := by
  ext t
  rw [phi, integral_gauss_cos ha]
  congr 1
  ring

lemma integrable_phi {a : ℝ} (ha : 0 < a) : Integrable (phi a) := by
  rw [phi_eq_exp ha]
  exact (integrable_exp_neg_mul_sq (b := 1 / (4 * a)) (by positivity)).const_mul _

lemma integrable_phi_cos {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Integrable (fun t : ℝ => phi a t * Real.cos (t * x)) := by
  refine (integrable_phi ha).mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

lemma integrable_archK (t : ℝ) :
    Integrable (fun x : ℝ => archK t x) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hg : Integrable (fun x : ℝ => 3 * (4 + t ^ 2) * Real.exp (-(1 / 2) * x))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h := exp_neg_integrableOn_Ioi (0 : ℝ) (b := (1 / 2 : ℝ)) (by norm_num)
    exact h.const_mul (3 * (4 + t ^ 2))
  refine hg.mono' ?_ ?_
  · have hmeas : Measurable (fun x : ℝ => archK t x) := by
      unfold archK
      fun_prop
    exact hmeas.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    rw [Real.norm_eq_abs]
    calc |archK t x| ≤ 3 * (4 + t ^ 2) * Real.exp (-x / 2) := archK_abs_le t x hx'
      _ = 3 * (4 + t ^ 2) * Real.exp (-(1 / 2) * x) := by
          congr 1
          ring

/-- `(1/2π) ∫ φ_a(t) dt = 1` (used through `∫ φ_a = 2π`). -/
theorem integral_phi_eq {a : ℝ} (ha : 0 < a) : ∫ t : ℝ, phi a t = 2 * Real.pi := by
  have harg : ∀ t : ℝ, Real.exp (-t ^ 2 / (4 * a)) = Real.exp (-(1 / (4 * a)) * t ^ 2) := by
    intro t
    congr 1
    ring
  simp only [phi]
  simp_rw [integral_gauss_cos ha, harg]
  rw [integral_const_mul, integral_gaussian]
  have h1 : Real.pi / (1 / (4 * a)) = 4 * a * Real.pi := by
    field_simp
  rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ Real.pi / a), h1]
  have h2 : Real.pi / a * (4 * a * Real.pi) = (2 * Real.pi) ^ 2 := by
    field_simp
    ring
  rw [h2, Real.sqrt_sq (by positivity)]

/-- `(1/2π) ∫ φ_a(t) cos(tx) dt = g_a(x)`. -/
theorem integral_phi_cos {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∫ t : ℝ, phi a t * Real.cos (t * x) = 2 * Real.pi * gauss a x := by
  have hb : 0 < 1 / (4 * a) := by positivity
  have harg : ∀ t : ℝ, Real.exp (-t ^ 2 / (4 * a)) = Real.exp (-(1 / (4 * a)) * t ^ 2) := by
    intro t
    congr 1
    ring
  simp only [phi]
  simp_rw [integral_gauss_cos ha, harg]
  have hcongr : (fun t : ℝ => Real.sqrt (Real.pi / a) * Real.exp (-(1 / (4 * a)) * t ^ 2)
        * Real.cos (t * x))
      = fun t : ℝ => Real.sqrt (Real.pi / a) *
          (Real.exp (-(1 / (4 * a)) * t ^ 2) * Real.cos (x * t)) := by
    ext t
    rw [mul_comm t x]
    ring
  rw [hcongr, integral_const_mul]
  have hgc : (∫ t : ℝ, Real.exp (-(1 / (4 * a)) * t ^ 2) * Real.cos (x * t))
      = Real.sqrt (Real.pi / (1 / (4 * a))) *
          Real.exp (-x ^ 2 / (4 * (1 / (4 * a)))) := by
    simpa [gauss] using integral_gauss_cos (a := 1 / (4 * a)) hb x
  rw [hgc]
  have hexp : -x ^ 2 / (4 * (1 / (4 * a))) = -a * x ^ 2 := by
    field_simp
  rw [hexp]
  have hsq : Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / (1 / (4 * a))) = 2 * Real.pi := by
    have h1 : Real.pi / (1 / (4 * a)) = 4 * a * Real.pi := by field_simp
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ Real.pi / a), h1]
    have h2 : Real.pi / a * (4 * a * Real.pi) = (2 * Real.pi) ^ 2 := by
      field_simp
      ring
    rw [h2, Real.sqrt_sq (by positivity)]
  calc Real.sqrt (Real.pi / a) * (Real.sqrt (Real.pi / (1 / (4 * a))) * Real.exp (-a * x ^ 2))
      = (Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / (1 / (4 * a)))) * Real.exp (-a * x ^ 2) := by
        ring
    _ = 2 * Real.pi * Real.exp (-a * x ^ 2) := by rw [hsq]
    _ = 2 * Real.pi * gauss a x := rfl

/-- The inner `t`-integral against the archimedean kernel. -/
theorem integral_archK_phi {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    ∫ t : ℝ, phi a t * archK t x =
      2 * Real.pi * (2 * (Real.exp (-2 * x) - Real.exp (-x / 2) * gauss a x) /
        (1 - Real.exp (-2 * x))) := by
  have hden : (1 : ℝ) - Real.exp (-2 * x) ≠ 0 := (one_sub_exp_neg2_pos hx).ne'
  have hfun : (fun t : ℝ => phi a t * archK t x)
      = fun t : ℝ => (2 / (1 - Real.exp (-2 * x))) *
          (Real.exp (-2 * x) * phi a t
            - Real.exp (-x / 2) * (phi a t * Real.cos (t * x))) := by
    ext t
    simp only [archK]
    field_simp [hden]
  rw [hfun, integral_const_mul]
  have h1 : Integrable (fun t : ℝ => Real.exp (-2 * x) * phi a t) :=
    (integrable_phi ha).const_mul _
  have h2 : Integrable (fun t : ℝ => Real.exp (-x / 2) * (phi a t * Real.cos (t * x))) :=
    (integrable_phi_cos ha x).const_mul _
  rw [integral_sub h1 h2, integral_const_mul, integral_const_mul,
    integral_phi_eq ha, integral_phi_cos ha x]
  field_simp [hden]

/-- Joint integrability of `(t,x) ↦ φ_a(t) archK(t,x)` on `ℝ × (0,∞)`. -/
lemma integrable_phi_archK {a : ℝ} (ha : 0 < a) :
    Integrable (Function.uncurry (fun (t x : ℝ) => phi a t * archK t x))
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
  set b : ℝ := 1 / (4 * a) with hb_def
  have hb : 0 < b := by rw [hb_def]; positivity
  have hsq : Integrable (fun t : ℝ => t ^ 2 * Real.exp (-b * t ^ 2)) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := b) hb (s := (2 : ℝ)) (by norm_num)
    simpa [Real.rpow_two] using h
  have hexp : Integrable (fun t : ℝ => Real.exp (-b * t ^ 2)) :=
    integrable_exp_neg_mul_sq (b := b) hb
  have hg1 : Integrable (fun t : ℝ =>
      3 * Real.sqrt (Real.pi / a) * ((4 + t ^ 2) * Real.exp (-b * t ^ 2))) := by
    have h4 : Integrable (fun t : ℝ => (4 : ℝ) * Real.exp (-b * t ^ 2)) := hexp.const_mul 4
    have hsum : Integrable (fun t : ℝ => (4 + t ^ 2) * Real.exp (-b * t ^ 2)) := by
      refine (h4.add hsq).congr (Eventually.of_forall fun t => ?_)
      simp only [Pi.add_apply]
      ring
    exact hsum.const_mul _
  have hg2 : Integrable (fun x : ℝ => Real.exp (-(1 / 2) * x))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    exp_neg_integrableOn_Ioi (0 : ℝ) (b := (1 / 2 : ℝ)) (by norm_num)
  have hprod := hg1.mul_prod hg2
  refine hprod.mono' ?_ ?_
  · have hmeas_phi : Measurable (phi a) := by
      rw [phi_eq_exp ha]
      fun_prop
    have hmeas_K : Measurable (fun p : ℝ × ℝ => archK p.1 p.2) := by
      unfold archK
      fun_prop
    exact ((hmeas_phi.comp measurable_fst).mul hmeas_K).aestronglyMeasurable
  · have hae : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))), 0 < p.2 := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)]
      exact Eventually.of_forall fun t => ae_restrict_mem measurableSet_Ioi
    filter_upwards [hae] with p hp
    have hp' : 0 < p.2 := hp
    change ‖phi a p.1 * archK p.1 p.2‖ ≤ 3 * Real.sqrt (Real.pi / a) *
      ((4 + p.1 ^ 2) * Real.exp (-b * p.1 ^ 2)) * Real.exp (-(1 / 2) * p.2)
    rw [Real.norm_eq_abs, abs_mul, phi_eq_exp ha]
    have hphi_abs : |Real.sqrt (Real.pi / a) * Real.exp (-(1 / (4 * a)) * p.1 ^ 2)|
        = Real.sqrt (Real.pi / a) * Real.exp (-b * p.1 ^ 2) := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.exp_pos _).le]
    rw [hphi_abs]
    calc Real.sqrt (Real.pi / a) * Real.exp (-b * p.1 ^ 2) * |archK p.1 p.2|
        ≤ Real.sqrt (Real.pi / a) * Real.exp (-b * p.1 ^ 2) *
            (3 * (4 + p.1 ^ 2) * Real.exp (-p.2 / 2)) := by
          gcongr
          exact archK_abs_le p.1 p.2 hp'
      _ = (3 * Real.sqrt (Real.pi / a) * ((4 + p.1 ^ 2) * Real.exp (-b * p.1 ^ 2))) *
            Real.exp (-(1 / 2) * p.2) := by
          ring

/-- The full-line `x`-space archimedean expression (4.6) for a general `g`. -/
noncomputable def archXFull (g : ℝ → ℝ) : ℝ :=
  - (Real.eulerMascheroniConstant + Real.log Real.pi) * g 0
    + ∫ x : ℝ in Set.Ioi (0 : ℝ),
        2 * (Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x) / (1 - Real.exp (-2 * x))

/-- **Gaussian archimedean identity** (the `L → ∞` version (4.6) of (4.3) for
`g = g_a(u) = exp(-a u²)`), conditional on the real-part Gauss digamma
representation (4.5). -/
theorem archIntegral_gauss {a : ℝ} (ha : 0 < a) (hG : GaussDigammaCosine) :
    archIntegral (gauss a) = archXFull (gauss a) := by
  have hintF := integrable_phi_archK ha
  have hinner_int : Integrable (fun t : ℝ => phi a t * ∫ x : ℝ in Set.Ioi (0 : ℝ), archK t x)
      volume := by
    have h := hintF.integral_prod_left
    refine h.congr (Eventually.of_forall fun t => ?_)
    change ∫ x : ℝ in Set.Ioi (0 : ℝ), phi a t * archK t x = _
    rw [integral_const_mul]
  have hsplit : ∫ t : ℝ, phi a t *
        (-(Real.eulerMascheroniConstant + Real.log Real.pi) +
          ∫ x : ℝ in Set.Ioi (0 : ℝ), archK t x)
      = -(Real.eulerMascheroniConstant + Real.log Real.pi) * (∫ t : ℝ, phi a t)
        + (∫ t : ℝ, phi a t * (∫ x : ℝ in Set.Ioi (0 : ℝ), archK t x)) := by
    have h1 : Integrable (fun t : ℝ =>
        (-(Real.eulerMascheroniConstant + Real.log Real.pi)) * phi a t) :=
      (integrable_phi ha).const_mul _
    have hfun : (fun t : ℝ => phi a t *
          (-(Real.eulerMascheroniConstant + Real.log Real.pi) +
            ∫ x : ℝ in Set.Ioi (0 : ℝ), archK t x))
        = fun t : ℝ => (-(Real.eulerMascheroniConstant + Real.log Real.pi)) * phi a t
            + phi a t * ∫ x : ℝ in Set.Ioi (0 : ℝ), archK t x := by
      ext t
      ring
    rw [hfun, integral_add h1 hinner_int, integral_const_mul]
  have hswap : ∫ t : ℝ, phi a t * ∫ x : ℝ in Set.Ioi (0 : ℝ), archK t x
      = ∫ x : ℝ in Set.Ioi (0 : ℝ), ∫ t : ℝ, phi a t * archK t x := by
    have h := integral_integral_swap hintF
    -- LHS of h has the inner integral over x
    have hlhs : (∫ t : ℝ, ∫ x : ℝ in Set.Ioi (0 : ℝ), phi a t * archK t x)
        = ∫ t : ℝ, phi a t * ∫ x : ℝ in Set.Ioi (0 : ℝ), archK t x := by
      congr 1 with t
      rw [integral_const_mul]
    rw [hlhs] at h
    exact h
  have hinner : ∀ x ∈ Set.Ioi (0 : ℝ), ∫ t : ℝ, phi a t * archK t x
      = 2 * Real.pi * (2 * (Real.exp (-2 * x) - Real.exp (-x / 2) * gauss a x) /
          (1 - Real.exp (-2 * x))) := by
    intro x hx
    exact integral_archK_phi ha hx
  have harch : archIntegral (gauss a) =
      (1 / (2 * Real.pi)) * ∫ t : ℝ, phi a t *
        (-(Real.eulerMascheroniConstant + Real.log Real.pi) +
          ∫ x : ℝ in Set.Ioi (0 : ℝ), archK t x) := by
    simp only [archIntegral]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [hG t]
    change phi a t * (-Real.log Real.pi +
        (-Real.eulerMascheroniConstant + ∫ x : ℝ in Set.Ioi (0 : ℝ), archK t x))
      = phi a t * (-(Real.eulerMascheroniConstant + Real.log Real.pi) +
          ∫ x : ℝ in Set.Ioi (0 : ℝ), archK t x)
    ring
  rw [harch, hsplit, hswap]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner]
  rw [integral_const_mul, integral_phi_eq ha]
  simp only [archXFull, gauss_zero]
  field_simp [Real.pi_ne_zero]

/-! ## The arithmetic side and the Gaussian explicit formula -/

lemma vonMangoldt_div_sqrt_le_two (n : ℕ) :
    ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    simp [ArithmeticFunction.vonMangoldt_apply]
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsqrtpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
    have hlog_sqrt := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hnpos)
    rw [Real.log_sqrt hnpos.le] at hlog_sqrt
    have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have hsqrt_nonneg := Real.sqrt_nonneg (n : ℝ)
      linarith
    calc ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)
        ≤ Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
          gcongr
          exact ArithmeticFunction.vonMangoldt_le_log
      _ ≤ 2 := by
          rw [div_le_iff₀ hsqrtpos]
          linarith

/-- Absolute convergence of the Gaussian prime-power sum `Σ Λ(n)/√n · g_a(log n)`. -/
lemma summable_vonMangoldt_gauss {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ =>
      ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) * gauss a (Real.log n)) := by
  have hbound1 : ∀ n : ℕ,
      ‖ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) * gauss a (Real.log n)‖
        ≤ 2 * gauss a (Real.log n) := by
    intro n
    have h2 : 0 ≤ ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) :=
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
    have hg : 0 ≤ gauss a (Real.log n) := (gauss_pos a _).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h2, abs_of_nonneg hg]
    exact mul_le_mul_of_nonneg_right (vonMangoldt_div_sqrt_le_two n) hg
  have hev : ∀ᶠ n : ℕ in atTop,
      ‖ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) * gauss a (Real.log n)‖
        ≤ 2 * (1 / (n : ℝ) ^ 2) := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp (2 / a)))] with n hn
    have hnN : Real.exp (2 / a) ≤ (n : ℝ) := by
      have h1 : ((Nat.ceil (Real.exp (2 / a)) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact le_trans (Nat.le_ceil _) h1
    have hnpos : 0 < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hnN
    have hlog : 2 / a ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp (2 / a)]
      exact Real.log_le_log (Real.exp_pos _) hnN
    have hLpos : 0 ≤ Real.log (n : ℝ) := le_trans (by positivity) hlog
    have hsq : 2 * Real.log (n : ℝ) ≤ a * (Real.log (n : ℝ)) ^ 2 := by
      have h1 : 2 ≤ a * Real.log (n : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hlog ha.le
        rwa [mul_div_cancel₀ _ ha.ne'] at h
      nlinarith [hLpos, h1]
    have hgauss : gauss a (Real.log (n : ℝ)) ≤ 1 / (n : ℝ) ^ 2 := by
      simp only [gauss]
      calc Real.exp (-a * (Real.log (n : ℝ)) ^ 2) ≤ Real.exp (-2 * Real.log (n : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = 1 / (n : ℝ) ^ 2 := by
            rw [show -2 * Real.log (n : ℝ) = -(2 * Real.log (n : ℝ)) by ring, Real.exp_neg,
              show 2 * Real.log (n : ℝ) = (2 : ℕ) * Real.log (n : ℝ) by push_cast; ring,
              Real.exp_nat_mul, Real.exp_log hnpos]
            norm_num [one_div]
    calc ‖ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) * gauss a (Real.log n)‖
        ≤ 2 * gauss a (Real.log n) := hbound1 n
      _ ≤ 2 * (1 / (n : ℝ) ^ 2) := by gcongr
  have hps : Summable (fun n : ℕ => 2 * (1 / (n : ℝ) ^ 2)) := by
    have h := ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)).mul_left 2
    simpa using h
  exact Summable.of_norm_bounded_eventually hps (by simpa [Nat.cofinite_eq_atTop] using hev)

/-- Gaussian convolution: `(g_a * g_a)(u) = √(π/(2a)) exp(-a u²/2)` (note (4.9)). -/
lemma convSelf_gauss {a : ℝ} (ha : 0 < a) (u : ℝ) :
    convSelf (gauss a) u = Real.sqrt (Real.pi / (2 * a)) * Real.exp (-a * u ^ 2 / 2) := by
  simp only [convSelf, gauss]
  have hcongr : ∀ x : ℝ, Real.exp (-a * x ^ 2) * Real.exp (-a * (u - x) ^ 2)
      = Real.exp (-a * u ^ 2 / 2) * Real.exp (-(2 * a) * (x - u / 2) ^ 2) := by
    intro x
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hcongr]
  rw [integral_const_mul]
  have htrans : (∫ x : ℝ, Real.exp (-(2 * a) * (x - u / 2) ^ 2))
      = ∫ y : ℝ, Real.exp (-(2 * a) * y ^ 2) := by
    have h := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun y : ℝ => Real.exp (-(2 * a) * y ^ 2)) (u / 2)
    simpa using h
  rw [htrans, integral_gaussian]
  ring

lemma Phi_const_mul (c : ℝ) (f : ℝ → ℝ) (s : ℂ) :
    Phi (fun u => c * f u) s = (c : ℂ) * Phi f s := by
  simp only [Phi]
  have h : (fun u : ℝ => ((c * f u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u))
      = fun u : ℝ => (c : ℂ) * ((f u : ℂ) * Complex.exp ((s - 1 / 2) * u)) := by
    ext u
    push_cast
    ring
  rw [h, integral_const_mul]

/-- The Mellin transform of the Gaussian convolution is the square of `Φ_a`. -/
lemma Phi_convSelf_gauss {a : ℝ} (ha : 0 < a) (s : ℂ) :
    Phi (convSelf (gauss a)) s = (Phi (gauss a) s) ^ 2 := by
  have hfun : convSelf (gauss a) = fun u => Real.sqrt (Real.pi / (2 * a)) * gauss (a / 2) u := by
    ext u
    rw [convSelf_gauss ha u]
    simp only [gauss]
    congr 1
    ring
  rw [hfun, Phi_const_mul, Phi_gauss (by positivity : 0 < a / 2), Phi_gauss ha]
  have hsqrt : Real.sqrt (Real.pi / (2 * a)) * Real.sqrt (Real.pi / (a / 2)) = Real.pi / a := by
    rw [← Real.sqrt_mul (by positivity)]
    have h2 : Real.pi / (2 * a) * (Real.pi / (a / 2)) = (Real.pi / a) ^ 2 := by
      field_simp
    rw [h2, Real.sqrt_sq (by positivity)]
  have hexp : (s - 1 / 2) ^ 2 / (4 * ((a / 2 : ℝ) : ℂ))
      = 2 * ((s - 1 / 2) ^ 2 / (4 * (a : ℂ))) := by
    push_cast
    field_simp
  have hsquare : (Complex.exp ((s - 1 / 2) ^ 2 / (4 * (a : ℂ)))) ^ 2
      = Complex.exp (2 * ((s - 1 / 2) ^ 2 / (4 * (a : ℂ)))) := by
    rw [sq, ← Complex.exp_add]
    congr 1
    ring
  rw [hexp, ← mul_assoc, ← Complex.ofReal_mul, hsqrt, mul_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt (by positivity), hsquare]

lemma primeSum_convSelf_gauss {a : ℝ} (ha : 0 < a) :
    primeSum (convSelf (gauss a)) =
      2 * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n *
        (Real.sqrt (Real.pi / (2 * a)) * Real.exp (-a * (Real.log n) ^ 2 / 2)) := by
  simp only [primeSum]
  congr 1
  apply tsum_congr
  intro n
  rw [convSelf_gauss ha (Real.log n)]

/-- The Gaussian form (4.11) of the geometric side of the Weil functional. -/
noncomputable def gaussianGeometricSide (a : ℝ) : ℝ :=
  2 * (Phi (gauss a) 1).re ^ 2 + archXFull (convSelf (gauss a))
    - primeSum (convSelf (gauss a))

/-- The explicit formula (4.11) of the note for the Gaussian `f_a(x) = e^{-a x²}`. -/
theorem gaussianGeometricSide_eq {a : ℝ} (ha : 0 < a) :
    gaussianGeometricSide a =
      2 * (Real.pi / a) * Real.exp (1 / (8 * a))
        - (Real.eulerMascheroniConstant + Real.log Real.pi) *
            Real.sqrt (Real.pi / (2 * a))
        + (∫ x : ℝ in Set.Ioi (0 : ℝ),
            2 * (Real.exp (-2 * x) * Real.sqrt (Real.pi / (2 * a))
              - Real.exp (-x / 2) * (Real.sqrt (Real.pi / (2 * a)) *
                  Real.exp (-a * x ^ 2 / 2))) / (1 - Real.exp (-2 * x)))
        - 2 * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n *
            (Real.sqrt (Real.pi / (2 * a)) * Real.exp (-a * (Real.log n) ^ 2 / 2)) := by
  have hPhi1 : (Phi (gauss a) 1).re =
      Real.sqrt (Real.pi / a) * Real.exp (1 / (16 * a)) := by
    rw [Phi_gauss ha]
    have harg : ((1 : ℂ) - 1 / 2) ^ 2 / (4 * (a : ℂ)) = ((1 / (16 * a) : ℝ) : ℂ) := by
      push_cast
      field_simp
      ring
    rw [harg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsq : 2 * (Real.sqrt (Real.pi / a) * Real.exp (1 / (16 * a))) ^ 2
      = 2 * (Real.pi / a) * Real.exp (1 / (8 * a)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), sq, ← Real.exp_add]
    have harg : 1 / (16 * a) + 1 / (16 * a) = 1 / (8 * a) := by ring
    rw [harg]
    ring
  have hconv : ∀ u : ℝ, convSelf (gauss a) u =
      Real.sqrt (Real.pi / (2 * a)) * Real.exp (-a * u ^ 2 / 2) :=
    fun u => convSelf_gauss ha u
  rw [gaussianGeometricSide, archXFull, primeSum_convSelf_gauss ha, hPhi1, hsq]
  simp only [hconv, mul_zero, zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero,
    mul_one]
  ring

/-- The Gaussian explicit formula (3.2) for `g_a(u) = exp(-a u²)`. -/
def GaussianExplicitFormula (a : ℝ) : Prop :=
  Tendsto (fun T : ℝ => zeroSide (gauss a) T) atTop
    (𝓝 ((primeSum (gauss a) - archIntegral (gauss a) : ℝ) : ℂ))

/-- The unsymmetrised Gaussian explicit formula (3.1) for `g_a(u) = exp(-a u²)`. -/
def GaussianExplicitFormula31 (a : ℝ) : Prop :=
  Tendsto (fun T : ℝ => zeroSide31 (gauss a) T) atTop
    (𝓝 ((primeSumGen (gauss a) - archIntegral (gauss a) : ℝ) : ℂ))

lemma primeSumGen_gauss (a : ℝ) : primeSumGen (gauss a) = primeSum (gauss a) := by
  simp only [primeSumGen, primeSum]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [gauss_even a (Real.log n)]
  ring

theorem gaussianExplicitFormula31_iff (a : ℝ) :
    GaussianExplicitFormula31 a ↔ GaussianExplicitFormula a := by
  have hzero : ∀ T : ℝ, zeroSide31 (gauss a) T = zeroSide (gauss a) T := by
    intro T
    simp only [zeroSide31, zeroSide]
    rw [Phi_one_eq_Phi_zero (gauss a) (gauss_even a)]
    ring
  simp only [GaussianExplicitFormula31, GaussianExplicitFormula, hzero, primeSumGen_gauss]

/-- Under the Gauss digamma representation (4.5), the Gaussian explicit formula
(3.2) is equivalent to its `x`-space geometric form with `archXFull`. -/
theorem gaussianExplicitFormula_iff_archXFull {a : ℝ} (ha : 0 < a)
    (hG : GaussDigammaCosine) :
    GaussianExplicitFormula a ↔
      Tendsto (fun T : ℝ => zeroSide (gauss a) T) atTop
        (𝓝 ((primeSum (gauss a) - archXFull (gauss a) : ℝ) : ℂ)) := by
  rw [GaussianExplicitFormula, archIntegral_gauss ha hG]

/-! ## Scaling and the zero-side convergence for the Gaussian `Q(f_a)` -/

lemma archIntegral_const_mul (c : ℝ) (f : ℝ → ℝ) :
    archIntegral (fun u => c * f u) = c * archIntegral f := by
  have hinner : ∀ t : ℝ, (∫ u : ℝ, (c * f u) * Real.cos (t * u))
      = c * ∫ u : ℝ, f u * Real.cos (t * u) := by
    intro t
    rw [← integral_const_mul]
    congr 1 with u
    ring
  simp only [archIntegral]
  have hfun : (fun t : ℝ => (∫ u : ℝ, (c * f u) * Real.cos (t * u)) *
        (-Real.log Real.pi + (Complex.digamma (1 / 4 + Complex.I * t / 2)).re))
      = fun t : ℝ => c * ((∫ u : ℝ, f u * Real.cos (t * u)) *
        (-Real.log Real.pi + (Complex.digamma (1 / 4 + Complex.I * t / 2)).re)) := by
    ext t
    rw [hinner t]
    ring
  rw [hfun, integral_const_mul]
  ring

lemma archXFull_const_mul (c : ℝ) (f : ℝ → ℝ) :
    archXFull (fun u => c * f u) = c * archXFull f := by
  simp only [archXFull]
  have hfun : (fun x : ℝ => 2 * (Real.exp (-2 * x) * (c * f 0)
        - Real.exp (-x / 2) * (c * f x)) / (1 - Real.exp (-2 * x)))
      = fun x : ℝ => c * (2 * (Real.exp (-2 * x) * f 0
        - Real.exp (-x / 2) * f x) / (1 - Real.exp (-2 * x))) := by
    ext x
    ring
  rw [hfun, integral_const_mul]
  ring

lemma primeSum_const_mul (c : ℝ) (f : ℝ → ℝ) :
    primeSum (fun u => c * f u) = c * primeSum f := by
  have h : (fun n : ℕ => ArithmeticFunction.vonMangoldt n / Real.sqrt n *
        ((fun u => c * f u) (Real.log n)))
      = fun n : ℕ => c * (ArithmeticFunction.vonMangoldt n / Real.sqrt n * f (Real.log n)) := by
    ext n
    ring
  simp only [primeSum, h]
  rw [tsum_mul_left]
  ring

lemma zeroSide_const_mul (c : ℝ) (f : ℝ → ℝ) (T : ℝ) :
    zeroSide (fun u => c * f u) T = (c : ℂ) * zeroSide f T := by
  simp only [zeroSide, Phi_const_mul]
  rw [← Finset.mul_sum]
  ring

/-- The zero-side convergence `Q(f_a) = lim_T Q_T(f_a)` for the Gaussian `f_a(x) = e^{-a x²}`,
conditional on the Gaussian explicit formula (3.2) at parameter `a` and the Gauss digamma
representation (4.5). The limit is the explicit geometric side (4.11). -/
theorem tendsto_Qtrunc_gauss {a : ℝ} (ha : 0 < a) (hG : GaussDigammaCosine)
    (hEF : GaussianExplicitFormula a) :
    Tendsto (fun T : ℝ => Qtrunc (gauss (2 * a)) T) atTop
      (𝓝 (gaussianGeometricSide (2 * a) : ℂ)) := by
  set c : ℝ := Real.sqrt (Real.pi / (4 * a)) with hc_def
  have hconv : convSelf (gauss (2 * a)) = fun u => c * gauss a u := by
    ext u
    have hexp : -(2 * a) * u ^ 2 / 2 = -a * u ^ 2 := by ring
    have hsqrt : Real.sqrt (Real.pi / (2 * (2 * a))) = Real.sqrt (Real.pi / (4 * a)) := by
      congr 1
      field_simp
      norm_num
    rw [convSelf_gauss (by positivity : 0 < 2 * a) u, hexp, hc_def, hsqrt]
    simp only [gauss]
  -- the explicit formula at parameter `a`, scaled by `c`
  have hlim1 : Tendsto (fun T : ℝ => zeroSide (convSelf (gauss (2 * a))) T) atTop
      (𝓝 ((primeSum (convSelf (gauss (2 * a)))
        - archIntegral (convSelf (gauss (2 * a))) : ℝ) : ℂ)) := by
    have hscale : ∀ T : ℝ, zeroSide (convSelf (gauss (2 * a))) T
        = (c : ℂ) * zeroSide (gauss a) T := by
      intro T
      rw [hconv]
      exact zeroSide_const_mul c (gauss a) T
    have hcomp := hEF.const_mul (c : ℂ)
    have hfun : (fun T : ℝ => (c : ℂ) * zeroSide (gauss a) T)
        = fun T : ℝ => zeroSide (convSelf (gauss (2 * a))) T := by
      ext T
      exact (hscale T).symm
    rw [hfun] at hcomp
    convert hcomp using 1
    simp only [hconv, primeSum_const_mul, archIntegral_const_mul, archIntegral_gauss ha hG]
    push_cast
    ring
  have harchconv : archIntegral (convSelf (gauss (2 * a)))
      = archXFull (convSelf (gauss (2 * a))) := by
    rw [hconv, archIntegral_const_mul, archIntegral_gauss ha hG,
      ← archXFull_const_mul c (gauss a)]
  have hzero : ∀ T : ℝ, zeroSide (convSelf (gauss (2 * a))) T
      = 2 * (Phi (gauss (2 * a)) 1) ^ 2 - Qtrunc (gauss (2 * a)) T := by
    intro T
    simp only [zeroSide, Qtrunc, Phi_convSelf_gauss (by positivity : 0 < 2 * a)]
  have hQ : Tendsto (fun T : ℝ => Qtrunc (gauss (2 * a)) T) atTop
      (𝓝 (2 * (Phi (gauss (2 * a)) 1) ^ 2
        - ((primeSum (convSelf (gauss (2 * a)))
          - archIntegral (convSelf (gauss (2 * a))) : ℝ) : ℂ))) := by
    have h := (tendsto_const_nhds (x := (2 * (Phi (gauss (2 * a)) 1) ^ 2 : ℂ))).sub hlim1
    refine h.congr (fun T => ?_)
    rw [hzero T]
    ring
  convert hQ using 1
  -- identify the limit with `gaussianGeometricSide (2*a)`
  have hPhi1real : Phi (gauss (2 * a)) 1
      = (((Phi (gauss (2 * a)) 1).re : ℝ) : ℂ) := by
    have him : (Phi (gauss (2 * a)) 1).im = 0 := by
      rw [Phi_gauss (by positivity : 0 < 2 * a)]
      have harg : ((1 : ℂ) - 1 / 2) ^ 2 / (4 * ((2 * a : ℝ) : ℂ))
          = ((1 / (16 * (2 * a)) : ℝ) : ℂ) := by
        push_cast
        field_simp
        norm_num
      rw [harg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_im]
    exact Complex.ext rfl (by simp [him])
  have hsq : (2 * (Phi (gauss (2 * a)) 1) ^ 2 : ℂ)
      = ((2 * (Phi (gauss (2 * a)) 1).re ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [hPhi1real]
    rw [← Complex.ofReal_pow]
    push_cast
    ring
  rw [gaussianGeometricSide, harchconv, hsq, ← Complex.ofReal_sub]
  congr 1
  ring

end GaussianWeil

/-! ## Axiom audit -/

#print axioms GaussianWeil.fhat_gauss
#print axioms GaussianWeil.integral_gauss_cos
#print axioms GaussianWeil.Phi_gauss
#print axioms GaussianWeil.archK_abs_le
#print axioms GaussianWeil.integrable_archK
#print axioms GaussianWeil.integral_phi_eq
#print axioms GaussianWeil.integral_phi_cos
#print axioms GaussianWeil.integral_archK_phi
#print axioms GaussianWeil.integrable_phi_archK
#print axioms GaussianWeil.archIntegral_gauss
#print axioms GaussianWeil.summable_vonMangoldt_gauss
#print axioms GaussianWeil.convSelf_gauss
#print axioms GaussianWeil.Phi_convSelf_gauss
#print axioms GaussianWeil.gaussianGeometricSide_eq
#print axioms GaussianWeil.gaussianExplicitFormula31_iff
#print axioms GaussianWeil.gaussianExplicitFormula_iff_archXFull
#print axioms GaussianWeil.tendsto_Qtrunc_gauss
