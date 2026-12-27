import Mathlib

/-!
# Sharp vertical bounds for the complex Gamma function

We prove that for `a > 0` and real `T` with `|T| ≥ 1`,

  ‖Γ(a + iT)‖ ≤ e · Γ(a) · (π |T| / 2)^a · exp(-π |T| / 2).

The proof rotates the Euler integral `Γ(s) = ∫_0^∞ t^{s-1} e^{-t} dt` to the ray
`t = exp(x + iθ)` (with `θ = π/2 - 1/|T|`), using Cauchy's theorem on a rectangle
in the `w = log t` plane (where the integrand `exp(s w - exp w)` is entire), and
then estimates the rotated integral by its modulus.
-/

open Real Filter MeasureTheory Complex
open scoped Topology

namespace GammaVertical

/-! ## The real integral `∫ exp(a x - c exp x) dx = c^{-a} Γ(a)` -/

lemma integrableOn_rpow_mul_exp_neg_mul {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * Real.exp (-(c * t))) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := a - 1) (b := c)
    (by linarith) one_pos hc
  simpa [Real.rpow_one, mul_comm] using h

lemma exp_image_univ : Real.exp '' (Set.univ : Set ℝ) = Set.Ioi (0 : ℝ) := by
  rw [Set.image_univ]
  exact Real.range_exp

/-- The exponential change of variables `t = exp x` on `univ ↔ Ioi 0`. -/
lemma integral_exp_comp_univ_real {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioi 0)) :
    ∫ t : ℝ in Set.Ioi 0, g t =
      ∫ x : ℝ, Real.exp x * g (Real.exp x) := by
  rw [← exp_image_univ]
  rw [integral_image_eq_integral_abs_deriv_smul (f := Real.exp) (f' := Real.exp)
    MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (fun x _ y _ h => Real.exp_injective h) g]
  rw [setIntegral_univ]
  refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
  beta_reduce
  rw [abs_of_pos (Real.exp_pos x), smul_eq_mul]

lemma integral_exp_comp_univ_complex {g : ℝ → ℂ}
    (hg : IntegrableOn g (Set.Ioi 0)) :
    ∫ t : ℝ in Set.Ioi 0, g t =
      ∫ x : ℝ, (Real.exp x : ℂ) * g (Real.exp x) := by
  rw [← exp_image_univ]
  rw [integral_image_eq_integral_abs_deriv_smul (f := Real.exp) (f' := Real.exp)
    MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (fun x _ y _ h => Real.exp_injective h) g]
  rw [setIntegral_univ]
  refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
  beta_reduce
  rw [abs_of_pos (Real.exp_pos x), Complex.real_smul]

/-- The real integral `∫_ℝ exp(a x - c exp x) dx = c^{-a} Γ(a)` for `a, c > 0`. -/
theorem integral_exp_linear_sub_exp {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫ x : ℝ, Real.exp (a * x - c * Real.exp x) = (1 / c) ^ a * Real.Gamma a := by
  conv_rhs => rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi ha hc]
  conv_rhs => rw [integral_exp_comp_univ_real (g := fun t : ℝ => t ^ (a - 1) * Real.exp (-(c * t)))
    (integrableOn_rpow_mul_exp_neg_mul ha hc)]
  refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
  beta_reduce
  rw [Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Complex version: `∫_ℝ exp(s x - exp x) dx = Γ(s)` for `Re s > 0`. -/
theorem integral_exp_linear_sub_exp_complex {s : ℂ} (hs : 0 < s.re) :
    ∫ x : ℝ, Complex.exp (s * (x : ℂ) - Complex.exp (x : ℂ)) = Complex.Gamma s := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
  have hg : IntegrableOn (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1))
      (Set.Ioi 0) := by
    convert Complex.GammaIntegral_convergent hs using 2 with t
  conv_rhs => rw [integral_exp_comp_univ_complex hg]
  refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
  beta_reduce
  have hxpos : (0 : ℝ) < Real.exp x := Real.exp_pos x
  have hcp : ((Real.exp x : ℝ) : ℂ) ^ (s - 1) = Complex.exp ((s - 1) * (x : ℂ)) := by
    have hne : ((Real.exp x : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hxpos.ne'
    rw [Complex.cpow_def_of_ne_zero hne]
    have hx1 : (Real.exp x : ℂ) = Complex.exp (x : ℂ) := by simp [Complex.ofReal_exp]
    have hlog : Complex.log ((Real.exp x : ℝ) : ℂ) = (x : ℂ) := by
      rw [hx1]
      exact Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])
    rw [hlog]
    ring_nf
  have hx1 : (Real.exp x : ℂ) = Complex.exp (x : ℂ) := by simp [Complex.ofReal_exp]
  have hx2 : ((Real.exp (-(Real.exp x)) : ℝ) : ℂ) = Complex.exp (-(Complex.exp (x : ℂ))) := by
    simp [Complex.ofReal_exp, hx1]
  rw [hcp, hx2, hx1]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ## Integrability of the rotated integrand -/

lemma integrable_exp_linear_sub_exp_complex {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) :
    Integrable (fun x : ℝ => Complex.exp (α * (x : ℂ) - β * Complex.exp (x : ℂ))) := by
  have hreal : Integrable (fun x : ℝ => Real.exp (α.re * x - β.re * Real.exp x)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul (a := α.re) (c := β.re) hα hβ
    rw [← exp_image_univ] at h
    rw [integrableOn_image_iff_integrableOn_abs_deriv_smul (f := Real.exp) (f' := Real.exp)
      MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
      (fun x _ y _ h => Real.exp_injective h)
      (fun t : ℝ => t ^ (α.re - 1) * Real.exp (-(β.re * t)))] at h
    rw [integrableOn_univ] at h
    refine h.congr (Eventually.of_forall (fun x => ?_))
    beta_reduce
    rw [abs_of_pos (Real.exp_pos x), smul_eq_mul]
    have hx : (0 : ℝ) < Real.exp x := Real.exp_pos x
    rw [Real.rpow_def_of_pos hx, Real.log_exp, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  refine Integrable.mono' hreal (by fun_prop) (Eventually.of_forall (fun x => ?_))
  beta_reduce
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.exp_re, Complex.ofReal_re]


/-! ## Limits of the vertical pieces -/

lemma tendsto_exp_mul_exp_neg_exp {a c : ℝ} (hc : 0 < c) :
    Tendsto (fun R : ℝ => Real.exp (a * R) * Real.exp (-(Real.exp R * c))) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun R : ℝ => Real.exp R / R) atTop atTop := by
    simpa using Real.tendsto_exp_div_pow_atTop 1
  have h1 : Tendsto (fun R : ℝ => c * (Real.exp R / R)) atTop atTop :=
    hdiv.const_mul_atTop hc
  have h2 : Tendsto (fun R : ℝ => c * (Real.exp R / R) - a) atTop atTop := by
    exact h1.atTop_add tendsto_const_nhds
  have h3 : Tendsto (fun R : ℝ => R * (c * (Real.exp R / R) - a)) atTop atTop :=
    Tendsto.atTop_mul_atTop₀ tendsto_id h2
  have h4 : Tendsto (fun R : ℝ => -(R * (c * (Real.exp R / R) - a))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp h3
  have hcomp : Tendsto (fun R : ℝ => Real.exp (-(R * (c * (Real.exp R / R) - a)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h4
  have hcomp' : Tendsto (fun R : ℝ => Real.exp (a * R - c * Real.exp R)) atTop (𝓝 0) := by
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    congr 1
    field_simp [hR.ne']
    ring
  refine hcomp'.congr (fun R => ?_)
  rw [← Real.exp_add]
  ring_nf

lemma tendsto_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    Tendsto (fun R : ℝ => Real.exp (-(a * R))) atTop (𝓝 0) := by
  have h : Tendsto (fun R : ℝ => -(a * R)) atTop atBot := by
    have hpos : Tendsto (fun R : ℝ => a * R) atTop atTop := tendsto_id.const_mul_atTop ha
    exact tendsto_neg_atTop_atBot.comp hpos
  exact Real.tendsto_exp_atBot.comp h

/-! ## The contour rotation -/

private lemma norm_f_top_le (s : ℂ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi)
    {R : ℝ} (hR : 0 ≤ R) {y : ℝ} (hy0 : 0 ≤ y) (hyθ : y ≤ θ) :
    ‖Complex.exp (s * ((R : ℂ) + (y : ℂ) * Complex.I) - Complex.exp ((R : ℂ) + (y : ℂ) * Complex.I))‖
      ≤ Real.exp (s.re * R + |s.im| * θ) * Real.exp (-(Real.exp R * Real.cos θ)) := by
  rw [Complex.norm_exp]
  have hre : (s * ((R : ℂ) + (y : ℂ) * Complex.I) - Complex.exp ((R : ℂ) + (y : ℂ) * Complex.I)).re =
      s.re * R - s.im * y - Real.exp R * Real.cos y := by
    simp [Complex.mul_re, Complex.exp_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [hre]
  have hcos : Real.cos θ ≤ Real.cos y :=
    Real.cos_le_cos_of_nonneg_of_le_pi hy0 hθπ hyθ
  have h1 : Real.exp R * Real.cos θ ≤ Real.exp R * Real.cos y :=
    mul_le_mul_of_nonneg_left hcos (Real.exp_pos R).le
  have h2 : -s.im * y ≤ |s.im| * θ := by
    have hyθ' : 0 ≤ θ := hθ0
    have := mul_le_mul_of_nonneg_left hyθ (abs_nonneg s.im)
    have hc : -s.im * y ≤ |s.im * y| := by
      rw [show -s.im * y = -(s.im * y) by ring]
      exact neg_le_abs _
    calc -s.im * y ≤ |s.im * y| := hc
      _ = |s.im| * y := by rw [abs_mul, abs_of_nonneg hy0]
      _ ≤ |s.im| * θ := this
  have h3 : s.re * R - s.im * y - Real.exp R * Real.cos y ≤
      s.re * R + |s.im| * θ - Real.exp R * Real.cos θ := by linarith
  calc Real.exp (s.re * R - s.im * y - Real.exp R * Real.cos y)
      ≤ Real.exp (s.re * R + |s.im| * θ - Real.exp R * Real.cos θ) := Real.exp_le_exp.mpr h3
    _ = Real.exp (s.re * R + |s.im| * θ) * Real.exp (-(Real.exp R * Real.cos θ)) := by
        rw [← Real.exp_add]
        ring_nf

private lemma norm_f_bot_le (s : ℂ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi)
    {R : ℝ} (hR : 0 ≤ R) {y : ℝ} (hy0 : 0 ≤ y) (hyθ : y ≤ θ) :
    ‖Complex.exp (s * (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I) - Complex.exp (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖
      ≤ Real.exp (-(s.re * R) + |s.im| * θ) * Real.exp (Real.exp (-R)) := by
  rw [Complex.norm_exp]
  have hre : (s * (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I) - Complex.exp (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re =
      s.re * (-R) - s.im * y - Real.exp (-R) * Real.cos y := by
    simp [Complex.mul_re, Complex.exp_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [hre]
  have h1 : -s.im * y ≤ |s.im| * θ := by
    have := mul_le_mul_of_nonneg_left hyθ (abs_nonneg s.im)
    have hc : -s.im * y ≤ |s.im * y| := by
      rw [show -s.im * y = -(s.im * y) by ring]
      exact neg_le_abs _
    calc -s.im * y ≤ |s.im * y| := hc
      _ = |s.im| * y := by rw [abs_mul, abs_of_nonneg hy0]
      _ ≤ |s.im| * θ := this
  have hcos : -1 ≤ Real.cos y := Real.neg_one_le_cos y
  have h2 : -Real.exp (-R) * Real.cos y ≤ Real.exp (-R) := by
    have hexp := Real.exp_pos (-R)
    nlinarith
  have h3 : s.re * (-R) - s.im * y - Real.exp (-R) * Real.cos y ≤
      -(s.re * R) + |s.im| * θ + Real.exp (-R) := by
    have : s.re * (-R) = -(s.re * R) := by ring
    linarith
  calc Real.exp (s.re * (-R) - s.im * y - Real.exp (-R) * Real.cos y)
      ≤ Real.exp (-(s.re * R) + |s.im| * θ + Real.exp (-R)) := Real.exp_le_exp.mpr h3
    _ = Real.exp (-(s.re * R) + |s.im| * θ) * Real.exp (Real.exp (-R)) := by
        rw [← Real.exp_add]

/-- Rotation of the Euler integral to the ray `w = x + iθ`. -/
theorem Gamma_contour_shift (s : ℂ) (hs : 0 < s.re) {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi / 2) :
    ∫ x : ℝ, Complex.exp (s * ((x : ℂ) + (θ : ℂ) * Complex.I) - Complex.exp ((x : ℂ) + (θ : ℂ) * Complex.I))
      = Complex.Gamma s := by
  rw [← integral_exp_linear_sub_exp_complex hs]
  let f : ℂ → ℂ := fun w => Complex.exp (s * w - Complex.exp w)
  have hf : Differentiable ℂ f := by fun_prop
  have hint0 : Integrable (fun x : ℝ => f (x : ℂ)) := by
    have h := integrable_exp_linear_sub_exp_complex (α := s) (β := 1) hs (by simp)
    simpa [f] using h
  have hθcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθπ⟩
  have hintθ : Integrable (fun x : ℝ => f ((x : ℂ) + (θ : ℂ) * Complex.I)) := by
    have h0 := integrable_exp_linear_sub_exp_complex (α := s) (β := Complex.exp ((θ : ℂ) * Complex.I))
      hs (by simpa [Complex.exp_re] using hθcos)
    have h := h0.const_mul (Complex.exp (s * ((θ : ℂ) * Complex.I)))
    refine h.congr (Eventually.of_forall (fun x => ?_))
    simp only [f]
    have hxexp : Complex.exp ((x : ℂ) + (θ : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (x : ℂ) := by
      rw [Complex.exp_add, mul_comm]
    rw [hxexp]
    rw [← Complex.exp_add]
    congr 1
    ring
  -- rectangle identity
  have hrect : ∀ R : ℝ, 0 < R →
      (∫ x : ℝ in (-R)..R, f (x : ℂ)) - (∫ x : ℝ in (-R)..R, f ((x : ℂ) + (θ : ℂ) * Complex.I)) +
        Complex.I • (∫ y : ℝ in (0 : ℝ)..θ, f ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y : ℝ in (0 : ℝ)..θ, f (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    intro R hR
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (-(R : ℂ)) ((R : ℂ) + (θ : ℂ) * Complex.I)
      (H := hf.differentiableOn)
    simpa [f, Complex.ofReal_neg, add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm,
      mul_assoc] using h
  -- bounds for vertical integrals
  have htop : Tendsto (fun R : ℝ => (∫ y : ℝ in (0 : ℝ)..θ, f ((R : ℂ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
    have ht := (tendsto_exp_mul_exp_neg_exp (a := s.re) (c := Real.cos θ) hθcos).const_mul
      (θ * Real.exp (|s.im| * θ))
    have ht' : Tendsto (fun R : ℝ => θ * Real.exp (|s.im| * θ) *
        (Real.exp (s.re * R) * Real.exp (-(Real.exp R * Real.cos θ)))) atTop (𝓝 0) := by
      simpa using ht
    refine squeeze_zero_norm' ?_ ht'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hint : IntervalIntegrable (fun y : ℝ => f ((R : ℂ) + (y : ℂ) * Complex.I)) volume 0 θ := by
      apply Continuous.intervalIntegrable
      fun_prop
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := θ)
      (C := Real.exp (s.re * R + |s.im| * θ) * Real.exp (-(Real.exp R * Real.cos θ)))
      (fun y hy => by
        have hy' := Set.uIoc_subset_uIcc hy
        have hy0 : 0 ≤ y := by
          have := Set.mem_uIcc.mp hy'
          rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
        have hyθ : y ≤ θ := by
          have := Set.mem_uIcc.mp hy'
          rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
        exact norm_f_top_le s hθ0.le (by linarith) hR hy0 hyθ)
    calc ‖∫ y : ℝ in (0 : ℝ)..θ, f ((R : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ (Real.exp (s.re * R + |s.im| * θ) * Real.exp (-(Real.exp R * Real.cos θ))) * |θ - 0| := hle
      _ = θ * Real.exp (|s.im| * θ) * (Real.exp (s.re * R) * Real.exp (-(Real.exp R * Real.cos θ))) := by
          rw [sub_zero, abs_of_pos hθ0]
          have h1 : Real.exp (s.re * R + |s.im| * θ) =
              Real.exp (|s.im| * θ) * Real.exp (s.re * R) := by
            rw [← Real.exp_add]; ring_nf
          rw [h1]; ring
  have hbot : Tendsto (fun R : ℝ => (∫ y : ℝ in (0 : ℝ)..θ, f (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
    have ht := (tendsto_exp_neg_mul hs).const_mul (θ * Real.exp (|s.im| * θ) * Real.exp 1)
    have ht' : Tendsto (fun R : ℝ => θ * Real.exp (|s.im| * θ) * Real.exp 1 *
        Real.exp (-(s.re * R))) atTop (𝓝 0) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using ht
    refine squeeze_zero_norm' ?_ ht'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hint : IntervalIntegrable (fun y : ℝ => f (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) volume 0 θ := by
      apply Continuous.intervalIntegrable
      fun_prop
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := θ)
      (C := Real.exp (-(s.re * R) + |s.im| * θ) * Real.exp (Real.exp (-R)))
      (fun y hy => by
        have hy' := Set.uIoc_subset_uIcc hy
        have hy0 : 0 ≤ y := by
          have := Set.mem_uIcc.mp hy'
          rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
        have hyθ : y ≤ θ := by
          have := Set.mem_uIcc.mp hy'
          rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
        exact norm_f_bot_le s hθ0.le (by linarith) hR hy0 hyθ)
    have hexpR : Real.exp (Real.exp (-R)) ≤ Real.exp 1 := by
      apply Real.exp_le_exp.mpr
      have : Real.exp (-R) ≤ 1 := by
        rw [Real.exp_neg]
        exact inv_le_one_of_one_le₀ (Real.one_le_exp (by linarith))
      linarith
    calc ‖∫ y : ℝ in (0 : ℝ)..θ, f (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ (Real.exp (-(s.re * R) + |s.im| * θ) * Real.exp (Real.exp (-R))) * |θ - 0| := hle
      _ ≤ (Real.exp (-(s.re * R) + |s.im| * θ) * Real.exp 1) * θ := by
          rw [sub_zero, abs_of_pos hθ0]
          apply mul_le_mul_of_nonneg_right _ hθ0.le
          exact mul_le_mul_of_nonneg_left hexpR (Real.exp_nonneg _)
      _ = θ * Real.exp (|s.im| * θ) * Real.exp 1 * Real.exp (-(s.re * R)) := by
          have h1 : Real.exp (-(s.re * R) + |s.im| * θ) =
              Real.exp (|s.im| * θ) * Real.exp (-(s.re * R)) := by
            rw [← Real.exp_add]; ring_nf
          rw [h1]; ring
  -- pass to the limit in the rectangle identity
  have hlim0 : Tendsto (fun R : ℝ => ∫ x : ℝ in (-R)..R, f (x : ℂ)) atTop
      (𝓝 (∫ x : ℝ, f (x : ℂ))) :=
    intervalIntegral_tendsto_integral hint0 tendsto_neg_atTop_atBot tendsto_id
  have hlimθ : Tendsto (fun R : ℝ => ∫ x : ℝ in (-R)..R, f ((x : ℂ) + (θ : ℂ) * Complex.I)) atTop
      (𝓝 (∫ x : ℝ, f ((x : ℂ) + (θ : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hintθ tendsto_neg_atTop_atBot tendsto_id
  have heq : ∀ R : ℝ, 0 < R →
      ∫ x : ℝ in (-R)..R, f ((x : ℂ) + (θ : ℂ) * Complex.I) =
        (∫ x : ℝ in (-R)..R, f (x : ℂ)) +
          Complex.I • (∫ y : ℝ in (0 : ℝ)..θ, f ((R : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I • (∫ y : ℝ in (0 : ℝ)..θ, f (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    intro R hR
    have h := hrect R hR
    linear_combination -h
  have htend : Tendsto (fun R : ℝ =>
      (∫ x : ℝ in (-R)..R, f (x : ℂ)) +
        Complex.I • (∫ y : ℝ in (0 : ℝ)..θ, f ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y : ℝ in (0 : ℝ)..θ, f (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 (∫ x : ℝ, f (x : ℂ))) := by
    have h1 := hlim0.add (htop.const_smul Complex.I)
    have h2 := h1.sub (hbot.const_smul Complex.I)
    simpa using h2
  have htend' : Tendsto (fun R : ℝ => ∫ x : ℝ in (-R)..R, f ((x : ℂ) + (θ : ℂ) * Complex.I))
      atTop (𝓝 (∫ x : ℝ, f (x : ℂ))) := by
    refine htend.congr' (eventually_atTop.mpr ⟨1, fun R hR => ?_⟩)
    exact (heq R (by linarith)).symm
  have huniq := tendsto_nhds_unique hlimθ htend'
  simpa [f] using huniq


/-- Sharp vertical bound for `Γ(a + iT)` with `a > 0` and `T ≥ 1`. -/
theorem norm_Gamma_vertical_le {a T : ℝ} (ha : 0 < a) (hT : 1 ≤ T) :
    ‖Complex.Gamma ((a : ℂ) + (T : ℂ) * Complex.I)‖
      ≤ Real.exp 1 * Real.Gamma a * (Real.pi * T / 2) ^ a *
          Real.exp (-(Real.pi * T / 2)) := by
  set s : ℂ := (a : ℂ) + (T : ℂ) * Complex.I with hsdef
  have hs : 0 < s.re := by simp [s, ha]
  set θ : ℝ := Real.pi / 2 - 1 / T with hθdef
  have hTpos : 0 < T := by linarith
  have hθ0 : 0 < θ := by
    have h1 : 1 / T ≤ 1 := by
      rw [div_le_one hTpos]; linarith
    have hπ : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    dsimp [θ]; linarith
  have hθπ : θ < Real.pi / 2 := by
    dsimp [θ]
    have : 0 < 1 / T := by positivity
    linarith
  have hθcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθπ⟩
  have hθcos_eq : Real.cos θ = Real.sin (1 / T) := by
    dsimp [θ]
    rw [Real.cos_pi_div_two_sub]
  -- integrability of the rotated integrand
  have hintθ : Integrable (fun x : ℝ => Complex.exp (s * ((x : ℂ) + (θ : ℂ) * Complex.I) -
      Complex.exp ((x : ℂ) + (θ : ℂ) * Complex.I))) := by
    have h0 := integrable_exp_linear_sub_exp_complex (α := s)
      (β := Complex.exp ((θ : ℂ) * Complex.I)) hs (by simpa [Complex.exp_re] using hθcos)
    have h := h0.const_mul (Complex.exp (s * ((θ : ℂ) * Complex.I)))
    refine h.congr (Eventually.of_forall (fun x => ?_))
    beta_reduce
    have hxexp : Complex.exp ((x : ℂ) + (θ : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (x : ℂ) := by
      rw [Complex.exp_add, mul_comm]
    rw [hxexp, ← Complex.exp_add]
    congr 1
    ring
  -- main computation
  have hsplit : ∀ x : ℝ,
      ‖Complex.exp (s * ((x : ℂ) + (θ : ℂ) * Complex.I) - Complex.exp ((x : ℂ) + (θ : ℂ) * Complex.I))‖
        = Real.exp (-(T * θ)) * Real.exp (a * x - Real.cos θ * Real.exp x) := by
    intro x
    rw [Complex.norm_exp]
    have hre : (s * ((x : ℂ) + (θ : ℂ) * Complex.I) - Complex.exp ((x : ℂ) + (θ : ℂ) * Complex.I)).re =
        a * x - T * θ - Real.cos θ * Real.exp x := by
      simp [hsdef, Complex.mul_re, Complex.exp_re, Complex.exp_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hre, ← Real.exp_add]
    ring_nf
  have hstep1 : ∫ x : ℝ, ‖Complex.exp (s * ((x : ℂ) + (θ : ℂ) * Complex.I) -
      Complex.exp ((x : ℂ) + (θ : ℂ) * Complex.I))‖
      = Real.exp (-(T * θ)) * ((1 / Real.cos θ) ^ a * Real.Gamma a) := by
    rw [show (fun x : ℝ => ‖Complex.exp (s * ((x : ℂ) + (θ : ℂ) * Complex.I) -
        Complex.exp ((x : ℂ) + (θ : ℂ) * Complex.I))‖) = fun x : ℝ =>
          Real.exp (-(T * θ)) * Real.exp (a * x - Real.cos θ * Real.exp x) from funext hsplit,
      integral_const_mul, integral_exp_linear_sub_exp ha hθcos]
  have hshift := Gamma_contour_shift s hs hθ0 hθπ
  rw [← hshift]
  calc ‖∫ x : ℝ, Complex.exp (s * ((x : ℂ) + (θ : ℂ) * Complex.I) -
        Complex.exp ((x : ℂ) + (θ : ℂ) * Complex.I))‖
      ≤ ∫ x : ℝ, ‖Complex.exp (s * ((x : ℂ) + (θ : ℂ) * Complex.I) -
        Complex.exp ((x : ℂ) + (θ : ℂ) * Complex.I))‖ := norm_integral_le_integral_norm _
    _ = Real.exp (-(T * θ)) * ((1 / Real.cos θ) ^ a * Real.Gamma a) := hstep1
    _ ≤ Real.exp 1 * Real.Gamma a * (Real.pi * T / 2) ^ a * Real.exp (-(Real.pi * T / 2)) := by
        -- `1/cos θ ≤ π T / 2` and `exp(-Tθ) = e * exp(-πT/2)`
        have hsin : 2 / Real.pi * (1 / T) ≤ Real.sin (1 / T) := by
          apply Real.mul_le_sin
          · positivity
          · have : (1 : ℝ) ≤ T := hT
            rw [div_le_iff₀ hTpos]
            nlinarith [Real.pi_gt_three]
        have h1T_lt_pi : (1 : ℝ) / T < Real.pi := by
          rw [div_lt_iff₀ hTpos]
          nlinarith [Real.pi_gt_three, hT]
        have hsinpos : 0 < Real.sin (1 / T) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) h1T_lt_pi
        have hinv : 1 / Real.cos θ ≤ Real.pi * T / 2 := by
          rw [hθcos_eq]
          rw [div_le_iff₀ hsinpos]
          -- 1 ≤ (π T / 2) * sin(1/T)
          have h1 := mul_le_mul_of_nonneg_left hsin (by positivity : (0 : ℝ) ≤ Real.pi * T / 2)
          have heq : Real.pi * T / 2 * (2 / Real.pi * (1 / T)) = 1 := by
            field_simp
          linarith
        have hbase : 1 ≤ Real.pi * T / 2 := by nlinarith [Real.pi_gt_three, hT]
        have hpow : (1 / Real.cos θ) ^ a ≤ (Real.pi * T / 2) ^ a := by
          apply Real.rpow_le_rpow (by positivity) hinv ha.le
        have hexp : Real.exp (-(T * θ)) = Real.exp 1 * Real.exp (-(Real.pi * T / 2)) := by
          rw [← Real.exp_add]
          congr 1
          dsimp [θ]
          field_simp
          ring
        rw [hexp]
        have hnn : 0 ≤ Real.exp 1 * Real.Gamma a := by positivity
        have hnn2 : 0 ≤ Real.exp (-(Real.pi * T / 2)) := Real.exp_nonneg _
        calc Real.exp 1 * Real.exp (-(Real.pi * T / 2)) * ((1 / Real.cos θ) ^ a * Real.Gamma a)
            = Real.exp 1 * Real.Gamma a * (1 / Real.cos θ) ^ a * Real.exp (-(Real.pi * T / 2)) := by ring
          _ ≤ Real.exp 1 * Real.Gamma a * (Real.pi * T / 2) ^ a * Real.exp (-(Real.pi * T / 2)) := by
              apply mul_le_mul_of_nonneg_right _ hnn2
              apply mul_le_mul_of_nonneg_left hpow hnn

/-- Sharp vertical bound valid for both signs of `T` (with `|T| ≥ 1`). -/
theorem norm_Gamma_vertical_le_abs {a T : ℝ} (ha : 0 < a) (hT : 1 ≤ |T|) :
    ‖Complex.Gamma ((a : ℂ) + (T : ℂ) * Complex.I)‖
      ≤ Real.exp 1 * Real.Gamma a * (Real.pi * |T| / 2) ^ a *
          Real.exp (-(Real.pi * |T| / 2)) := by
  rcases le_or_gt 0 T with hT0 | hTneg
  · have hTab : |T| = T := abs_of_nonneg hT0
    rw [hTab]
    exact norm_Gamma_vertical_le ha (by linarith)
  · have hTab : |T| = -T := abs_of_neg hTneg
    rw [hTab]
    have hpos : 1 ≤ -T := by linarith
    have hconj : ((a : ℂ) + (T : ℂ) * Complex.I) =
        starRingEnd ℂ ((a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) := by
      simp [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [hconj, Complex.Gamma_conj, Complex.norm_conj]
    exact norm_Gamma_vertical_le ha hpos

end GammaVertical
