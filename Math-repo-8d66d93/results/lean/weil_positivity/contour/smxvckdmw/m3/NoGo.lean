import Mathlib

/-!
# No-go theorem for soft proofs of the strip bound for `f'/f`

The analytic input missing for `ζ'/ζ` on the critical strip is often phrased softly:
`f` is holomorphic and zero-free on `1/2 ≤ Re s ≤ c`, has polynomial growth there,
and has a positive finite boundary limit on `Re s = c`; one might hope this forces a
polynomial bound on `f'/f`.

This file refutes that hope.  For every candidate bound `‖f'/f(σ+iT)‖ ≤ C' T^A`
we construct an explicit zero-free holomorphic function on a neighbourhood of the
strip (a single exponential of a Möbius function) with all the soft properties and
a violation at `T = 2`, `σ = 1/2`.  Hence some arithmetic input about the zeros of
`ζ` (Hadamard factorization / zero counting) is indispensable.
-/

open Real Filter Complex
open scoped Topology

namespace WeilNoGo

/-- The shifted centre `-1/2 + i T₀`, strictly to the left of the closed strip
`1/2 ≤ Re s ≤ c`. -/
noncomputable def center (T₀ : ℝ) : ℂ :=
  ((-(1 / 2 : ℝ) : ℝ) : ℂ) + (T₀ : ℂ) * Complex.I

/-- The explicit soft counterexample
`f(s) = λ · exp ( -K / (s - center T₀) )`. -/
noncomputable def counterF (K T₀ lam : ℝ) : ℂ → ℂ :=
  fun s => (lam : ℂ) * Complex.exp (-(K : ℂ) / (s - center T₀))

lemma sub_center_re (T₀ : ℝ) (s : ℂ) : (s - center T₀).re = s.re + 1 / 2 := by
  simp [center, Complex.sub_re]

lemma sub_center_ne_zero {T₀ : ℝ} {s : ℂ} (hs : 1 / 2 ≤ s.re) : s - center T₀ ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  rw [sub_center_re] at hre
  simp at hre
  linarith

/-- Closed form of the real part of the exponent on the strip. -/
lemma exponent_re (K T₀ : ℝ) (s : ℂ) :
    (-(K : ℂ) / (s - center T₀)).re =
      -(K * (s.re + 1 / 2)) / (s.re ^ 2 + s.re + 1 / 4 + (s.im - T₀) ^ 2) := by
  rw [Complex.div_re]
  simp [center, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

lemma exponent_re_nonpos {K T₀ : ℝ} (hK : 0 ≤ K) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    (-(K : ℂ) / (s - center T₀)).re ≤ 0 := by
  rw [exponent_re]
  have hnum : 0 ≤ K * (s.re + 1 / 2) := by nlinarith
  have hden : 0 < s.re ^ 2 + s.re + 1 / 4 + (s.im - T₀) ^ 2 := by
    nlinarith [sq_nonneg s.re, sq_nonneg (s.im - T₀)]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le

lemma counterF_ne_zero {K T₀ lam : ℝ} (hlam : lam ≠ 0) (s : ℂ) :
    counterF K T₀ lam s ≠ 0 := by
  simp [counterF, hlam, Complex.exp_ne_zero]

/-- Differentiability of the counterexample on the closed strip. -/
lemma differentiableAt_counterF (K T₀ lam : ℝ) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    DifferentiableAt ℂ (counterF K T₀ lam) s := by
  have hne := sub_center_ne_zero (T₀ := T₀) hs
  have h1 : DifferentiableAt ℂ (fun x : ℂ => x - center T₀) s := by
    fun_prop
  have h2 : DifferentiableAt ℂ (fun x : ℂ => -(K : ℂ) / (x - center T₀)) s :=
    (differentiableAt_const _).div h1 hne
  have h3 : DifferentiableAt ℂ (fun x : ℂ => Complex.exp (-(K : ℂ) / (x - center T₀))) s := by
    have h4 : DifferentiableAt ℂ Complex.exp (-(K : ℂ) / (s - center T₀)) :=
      Complex.differentiableAt_exp
    exact h4.comp s h2
  exact (differentiableAt_const (lam : ℂ)).mul h3

/-- Derivative of the counterexample: `f' = f · K/(s - center)^2`. -/
lemma hasDerivAt_counterF (K T₀ lam : ℝ) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    HasDerivAt (counterF K T₀ lam)
      (counterF K T₀ lam s * ((K : ℂ) / (s - center T₀) ^ 2)) s := by
  have hne := sub_center_ne_zero (T₀ := T₀) hs
  have h1 : HasDerivAt (fun x : ℂ => x - center T₀) 1 s := by
    simpa using (hasDerivAt_id s).sub_const (center T₀)
  have h2 : HasDerivAt (fun x : ℂ => (x - center T₀)⁻¹)
      (-(1 : ℂ) / (s - center T₀) ^ 2) s := h1.inv hne
  have h3 : HasDerivAt (fun x : ℂ => -(K : ℂ) / (x - center T₀))
      ((-(K : ℂ)) * (-(1 : ℂ) / (s - center T₀) ^ 2)) s := by
    simpa [div_eq_mul_inv] using h2.const_mul (-(K : ℂ))
  have h4 : HasDerivAt (fun x : ℂ => Complex.exp (-(K : ℂ) / (x - center T₀)))
      (Complex.exp (-(K : ℂ) / (s - center T₀)) *
        ((-(K : ℂ)) * (-(1 : ℂ) / (s - center T₀) ^ 2))) s :=
    (Complex.hasDerivAt_exp _).comp s h3
  have h5 := h4.const_mul (lam : ℂ)
  have hfeq : counterF K T₀ lam = fun y : ℂ => (lam : ℂ) * Complex.exp (-(K : ℂ) / (y - center T₀)) := by
    funext y; simp [counterF]
  rw [hfeq]
  exact h5.congr_deriv (by
    simp only [counterF]
    field_simp [hne])

lemma deriv_counterF (K T₀ lam : ℝ) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    deriv (counterF K T₀ lam) s =
      counterF K T₀ lam s * ((K : ℂ) / (s - center T₀) ^ 2) :=
  (hasDerivAt_counterF K T₀ lam hs).deriv

/-- Polynomial growth on the strip: `‖f s‖ ≤ λ` for `K ≥ 0`. -/
lemma norm_counterF_le {K T₀ lam : ℝ} (hK : 0 ≤ K) (hlam : 0 ≤ lam) {s : ℂ}
    (hs : 1 / 2 ≤ s.re) : ‖counterF K T₀ lam s‖ ≤ lam := by
  have hre := exponent_re_nonpos (K := K) (T₀ := T₀) hK hs
  calc ‖counterF K T₀ lam s‖
      = ‖(lam : ℂ)‖ * ‖Complex.exp (-(K : ℂ) / (s - center T₀))‖ := by
        simp [counterF, norm_mul]
    _ = lam * Real.exp ((-(K : ℂ) / (s - center T₀)).re) := by
        rw [Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlam]
    _ ≤ lam * 1 := by
        apply mul_le_mul_of_nonneg_left _ hlam
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr hre
    _ = lam := mul_one lam

/-- Boundary limit on `Re s = c`: `‖f(c + it)‖ → λ` as `t → +∞`. -/
lemma tendsto_norm_counterF_boundary {K T₀ lam c : ℝ} (hK : 0 ≤ K) (hlam : 0 ≤ lam)
    (hc : 1 < c) :
    Tendsto (fun t : ℝ => ‖counterF K T₀ lam ((c : ℂ) + (t : ℂ) * Complex.I)‖)
      atTop (𝓝 lam) := by
  have hre : Tendsto
      (fun t : ℝ => (-(K : ℂ) / (((c : ℂ) + (t : ℂ) * Complex.I) - center T₀)).re)
      atTop (𝓝 0) := by
    have heq : ∀ t : ℝ,
        (-(K : ℂ) / (((c : ℂ) + (t : ℂ) * Complex.I) - center T₀)).re =
          -(K * (c + 1 / 2)) / ((c + 1 / 2) ^ 2 + (t - T₀) ^ 2) := by
      intro t
      rw [exponent_re]
      have h1 : (((c : ℂ) + (t : ℂ) * Complex.I)).re = c := by simp
      have h2 : (((c : ℂ) + (t : ℂ) * Complex.I)).im = t := by simp
      rw [h1, h2]
      congr 1
      ring
    have hden : Tendsto (fun t : ℝ => (c + 1 / 2) ^ 2 + (t - T₀) ^ 2) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨T₀ + Real.sqrt (max b 0) + 1, fun t ht => ?_⟩
      have h1 : Real.sqrt (max b 0) ≤ t - T₀ := by linarith
      have h2 : 0 ≤ Real.sqrt (max b 0) := Real.sqrt_nonneg _
      have h3 : Real.sqrt (max b 0) ^ 2 ≤ (t - T₀) ^ 2 := by nlinarith
      have h4 : Real.sqrt (max b 0) ^ 2 = max b 0 := Real.sq_sqrt (le_max_right _ _)
      have h5 : b ≤ max b 0 := le_max_left _ _
      have h6 : 0 ≤ (c + 1 / 2) ^ 2 := sq_nonneg _
      linarith
    have hlim : Tendsto (fun t : ℝ => (-(K * (c + 1 / 2))) /
        ((c + 1 / 2) ^ 2 + (t - T₀) ^ 2)) atTop (𝓝 0) :=
      hden.const_div_atTop (-(K * (c + 1 / 2)))
    refine hlim.congr' ?_
    filter_upwards with t
    exact (heq t).symm
  have hcomp : Tendsto
      (fun t : ℝ => lam * Real.exp
        ((-(K : ℂ) / (((c : ℂ) + (t : ℂ) * Complex.I) - center T₀)).re))
      atTop (𝓝 (lam * Real.exp 0)) := by
    exact tendsto_const_nhds.mul ((Real.continuous_exp.tendsto 0).comp hre)
  have hval : lam * Real.exp 0 = lam := by simp
  rw [hval] at hcomp
  refine hcomp.congr ?_
  intro t
  simp [counterF, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlam]

/-- The soft principle: holomorphy, zero-freeness, polynomial growth on the strip and a
positive finite boundary limit on `Re s = c` force a polynomial bound on `f'/f`
on the strip. -/
def SoftStripBound : Prop :=
  ∀ (c B C : ℝ), 1 < c → 0 < B → 0 < C →
    ∃ C' A : ℝ, ∀ f : ℂ → ℂ,
      (∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ c → DifferentiableAt ℂ f s) →
      (∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ c → f s ≠ 0) →
      (∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ c → ‖f s‖ ≤ C * (1 + |s.im|) ^ B) →
      (∃ lam : ℝ, 0 < lam ∧
        Tendsto (fun t : ℝ => ‖f ((c : ℂ) + (t : ℂ) * Complex.I)‖) atTop (𝓝 lam)) →
      ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ c →
        ‖(deriv f ((σ : ℂ) + (T : ℂ) * Complex.I)) /
          (f ((σ : ℂ) + (T : ℂ) * Complex.I))‖ ≤ C' * T ^ A

/-- **No-go theorem**: the soft principle is false. -/
theorem not_softStripBound : ¬ SoftStripBound := by
  intro h
  obtain ⟨C', A, hC'A⟩ := h 2 1 1 (by norm_num) (by norm_num) (by norm_num)
  -- parameters of the counterexample
  set T₀ : ℝ := 2 with hT₀
  set K : ℝ := max 0 (C' * T₀ ^ A) + 1 with hKdef
  set lam : ℝ := 1 / 2 with hlamdef
  have hKpos : 0 < K := by rw [hKdef]; linarith [le_max_left 0 (C' * T₀ ^ A)]
  have hlampos : 0 < lam := by rw [hlamdef]; norm_num
  have hdiff : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
      DifferentiableAt ℂ (counterF K T₀ lam) s :=
    fun s hs _ => differentiableAt_counterF K T₀ lam hs
  have hne : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 → counterF K T₀ lam s ≠ 0 :=
    fun s _ _ => counterF_ne_zero (by linarith) s
  have hgrowth : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖counterF K T₀ lam s‖ ≤ 1 * (1 + |s.im|) ^ (1 : ℝ) := by
    intro s hs _
    have h1 := norm_counterF_le (K := K) (T₀ := T₀) (lam := lam) hKpos.le hlampos.le hs
    have h2 : lam ≤ 1 := by rw [hlamdef]; norm_num
    have h3 : (1 : ℝ) ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
    have h4 : (1 : ℝ) ≤ (1 + |s.im|) ^ (1 : ℝ) := by
      rw [Real.rpow_one]; exact h3
    simpa using le_trans h1 (le_trans h2 h4)
  have hboundary : ∃ lam' : ℝ, 0 < lam' ∧
      Tendsto (fun t : ℝ => ‖counterF K T₀ lam ((T₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        atTop (𝓝 lam') :=
    ⟨lam, hlampos, tendsto_norm_counterF_boundary (K := K) (T₀ := T₀) (lam := lam)
      (c := T₀) hKpos.le hlampos.le (by norm_num [hT₀])⟩
  have hres := hC'A (counterF K T₀ lam) hdiff hne hgrowth hboundary T₀
    (by norm_num [hT₀]) (1 / 2) (by norm_num) (by norm_num [hT₀])
  -- evaluate the left-hand side at s₀ = 1/2 + i T₀
  set s₀ : ℂ := ((1 / 2 : ℝ) : ℂ) + (T₀ : ℂ) * Complex.I with hs₀
  have hs₀re : 1 / 2 ≤ s₀.re := by rw [hs₀]; simp
  have hsub : s₀ - center T₀ = 1 := by
    apply Complex.ext
    · simp [s₀, center]
      norm_num
    · simp [s₀, center]
  have hderiv : deriv (counterF K T₀ lam) s₀ / counterF K T₀ lam s₀ = (K : ℂ) := by
    rw [deriv_counterF K T₀ lam hs₀re, mul_div_cancel_left₀]
    · rw [hsub]; norm_num
    · exact counterF_ne_zero (by linarith) s₀
  have hlhs : ‖deriv (counterF K T₀ lam) s₀ / counterF K T₀ lam s₀‖ = K := by
    rw [hderiv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hKpos]
  have hgt : C' * T₀ ^ A < K := by
    rw [hKdef]; linarith [le_max_right 0 (C' * T₀ ^ A)]
  have hres' : ‖deriv (counterF K T₀ lam) s₀ / counterF K T₀ lam s₀‖ ≤ C' * T₀ ^ A := by
    simpa [s₀] using hres
  rw [hlhs] at hres'
  linarith

end WeilNoGo
