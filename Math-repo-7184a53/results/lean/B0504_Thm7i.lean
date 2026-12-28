/-
  ==============================================================================
  B05-04, Theorem 7(i): the s = 1 case is pure gauge
  ==============================================================================

  Paper (results/funnel_tier1/NEW_THEOREMS.tex, B05-04 section):

  Theorem 7 (the s = 1 case is pure gauge; s ≠ 1 is not).  (i) For s = 1 and every
  real smooth odd f, there is a periodic smooth function φ with φ' = −f, and
      Q_{1,1,f} = e^{iφ} D e^{−iφ},   σ(Q_{1,1,f}) = ℤ,   σ(H_{1,f}) = {n² : n = 0,1,2,...},
  with zero mode ψ_0 = e^{iφ} (and e^{iφ} is even because φ may be chosen even).  Thus
  the odd deformation at s = 1 is a unitary gauge transformation.

  ------------------------------------------------------------------------------
  FORMALIZED HERE (smooth, pointwise form; see report.md):

  * `gauge_conjugation`: for differentiable φ, ψ at x with φ'(x) = −f(x),
        e^{iφ(x)} (−i ∂_x)(e^{−iφ} ψ)(x) = −i ψ'(x) + f(x) ψ(x),
    i.e.  (D + M_f) = e^{iφ} D e^{−iφ}  pointwise, where D = −i ∂_x.
  * `gauge_zero_mode`: if φ'(x) = −f(x) then (D + f) e^{iφ}(x) = 0, i.e. ψ_0 = e^{iφ} is
    a zero mode of Q_{1,1,f}.
  * `gauge_intertwines`: (D + f)(e^{iφ} ψ) = e^{iφ} (D ψ) pointwise (unitary
    equivalence of the two operators; multiplication by e^{iφ} is unitary since
    |e^{iφ}| = 1).
  * `periodic_primitive`: if f is continuous, 2π-periodic with zero mean, then
    φ(x) = −∫_0^x f has φ' = −f and is 2π-periodic.
  * `integral_eq_zero_of_periodic_odd`: an odd 2π-periodic function has zero mean, so
    the primitive exists for every odd 2π-periodic continuous f.
  * `thm7i`: the bundled statement.

  NOT formalized: the spectral conclusions σ(Q_{1,1,f}) = ℤ and σ(H_{1,f}) = {n²}
  (they follow from unitary equivalence with D on L²(T), which is not built here);
  the evenness of φ (an additive-constant choice) and smoothness of f beyond
  continuity of f needed for the primitive.
  ==============================================================================
-/

import Mathlib

set_option maxHeartbeats 800000

noncomputable section

namespace B0504

open scoped BigOperators

/-! ## Gauge conjugation pointwise -/

/-- `D = −i ∂_x`.  Gauge conjugation: `e^{iφ} D (e^{−iφ} ψ) = D ψ + f ψ` when
`φ' = −f`. -/
theorem gauge_conjugation {φ ψ : ℝ → ℂ} {x : ℝ} {φ' ψ' : ℂ} {f : ℝ → ℂ}
    (hφ : HasDerivAt φ φ' x) (hψ : HasDerivAt ψ ψ' x) (hφf : φ' = - f x) :
    Complex.exp (Complex.I * φ x) *
        (-Complex.I * deriv (fun y => Complex.exp (-(Complex.I * φ y)) * ψ y) x)
      = -Complex.I * ψ' + f x * ψ x := by
  -- derivative of `y ↦ exp(-(I * φ y))`
  have h1 : HasDerivAt (fun y => Complex.exp (-(Complex.I * φ y)))
      (Complex.exp (-(Complex.I * φ x)) * (-(Complex.I * φ'))) x := by
    have hlin : HasDerivAt (fun y => -(Complex.I * φ y)) (-(Complex.I * φ')) x :=
      (hφ.const_mul Complex.I).neg
    exact hlin.cexp
  have h2 : HasDerivAt (fun y => Complex.exp (-(Complex.I * φ y)) * ψ y)
      (Complex.exp (-(Complex.I * φ x)) * (-(Complex.I * φ')) * ψ x
        + Complex.exp (-(Complex.I * φ x)) * ψ') x :=
    h1.mul hψ
  rw [h2.deriv]
  have hEE : Complex.exp (Complex.I * φ x) * Complex.exp (-(Complex.I * φ x)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have key : Complex.exp (Complex.I * φ x) *
        (-Complex.I * (Complex.exp (-(Complex.I * φ x)) * (-(Complex.I * φ')) * ψ x
          + Complex.exp (-(Complex.I * φ x)) * ψ'))
      = -Complex.I * ψ' - φ' * ψ x := by
    calc Complex.exp (Complex.I * φ x) *
          (-Complex.I * (Complex.exp (-(Complex.I * φ x)) * (-(Complex.I * φ')) * ψ x
            + Complex.exp (-(Complex.I * φ x)) * ψ'))
        = Complex.exp (Complex.I * φ x) * Complex.exp (-(Complex.I * φ x)) *
            (-Complex.I * (-(Complex.I * φ') * ψ x + ψ')) := by ring
      _ = (-Complex.I * (-(Complex.I * φ') * ψ x + ψ')) := by rw [hEE, one_mul]
      _ = -Complex.I * ψ' - φ' * ψ x := by
            ring_nf
            rw [Complex.I_sq]
            ring
  rw [key, hφf]
  ring

/-- The zero mode: if `φ' = −f` then `(D + f) e^{iφ} = 0` at every point. -/
theorem gauge_zero_mode {φ : ℝ → ℂ} {x : ℝ} {φ' : ℂ} {f : ℝ → ℂ}
    (hφ : HasDerivAt φ φ' x) (hφf : φ' = - f x) :
    -Complex.I * deriv (fun y => Complex.exp (Complex.I * φ y)) x
      + f x * Complex.exp (Complex.I * φ x) = 0 := by
  have h1 : HasDerivAt (fun y => Complex.I * φ y) (Complex.I * φ') x :=
    hφ.const_mul Complex.I
  have h2 : HasDerivAt (fun y => Complex.exp (Complex.I * φ y))
      (Complex.exp (Complex.I * φ x) * (Complex.I * φ')) x := h1.cexp
  rw [h2.deriv, hφf]
  have : -Complex.I * (Complex.exp (Complex.I * φ x) * (Complex.I * (-f x)))
      + f x * Complex.exp (Complex.I * φ x)
      = -Complex.I * Complex.I * Complex.exp (Complex.I * φ x) * (-f x)
        + f x * Complex.exp (Complex.I * φ x) := by ring
  rw [this]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `(D + f)(e^{iφ} ψ) = e^{iφ} (D ψ)` pointwise: the gauge intertwining. -/
theorem gauge_intertwines {φ ψ : ℝ → ℂ} {x : ℝ} {φ' ψ' : ℂ} {f : ℝ → ℂ}
    (hφ : HasDerivAt φ φ' x) (hψ : HasDerivAt ψ ψ' x) (hφf : φ' = - f x) :
    -Complex.I * deriv (fun y => Complex.exp (Complex.I * φ y) * ψ y) x
        + f x * (Complex.exp (Complex.I * φ x) * ψ x)
      = Complex.exp (Complex.I * φ x) * (-Complex.I * ψ') := by
  have h1 : HasDerivAt (fun y => Complex.I * φ y) (Complex.I * φ') x :=
    hφ.const_mul Complex.I
  have h2 : HasDerivAt (fun y => Complex.exp (Complex.I * φ y))
      (Complex.exp (Complex.I * φ x) * (Complex.I * φ')) x := h1.cexp
  have h3 : HasDerivAt (fun y => Complex.exp (Complex.I * φ y) * ψ y)
      (Complex.exp (Complex.I * φ x) * (Complex.I * φ') * ψ x
        + Complex.exp (Complex.I * φ x) * ψ') x := h2.mul hψ
  rw [h3.deriv, hφf]
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ## Periodic primitives and the zero-mean property of odd functions -/

/-- An odd function has zero integral over the symmetric interval `[-π, π]`. -/
theorem integral_eq_zero_of_odd {f : ℝ → ℂ} (hodd : ∀ x, f (-x) = - f x) :
    ∫ x in (-Real.pi)..Real.pi, f x = 0 := by
  have h1 : ∫ x in (-Real.pi)..Real.pi, f (-x) = ∫ x in (-Real.pi)..Real.pi, f x := by
    rw [intervalIntegral.integral_comp_neg]
    norm_num
  have h2 : ∫ x in (-Real.pi)..Real.pi, f (-x) = - ∫ x in (-Real.pi)..Real.pi, f x := by
    have : (fun x => f (-x)) = fun x => - f x := funext hodd
    rw [this, intervalIntegral.integral_neg]
  have h3 : ∫ x in (-Real.pi)..Real.pi, f x = - ∫ x in (-Real.pi)..Real.pi, f x :=
    h1.symm.trans h2
  have hsum : (∫ x in (-Real.pi)..Real.pi, f x) + (∫ x in (-Real.pi)..Real.pi, f x) = 0 := by
    nth_rewrite 1 [h3]
    abel
  have h2mul : (2 : ℂ) * (∫ x in (-Real.pi)..Real.pi, f x) = 0 := by
    rw [two_mul]; exact hsum
  rcases mul_eq_zero.mp h2mul with h' | h'
  · exact absurd h' two_ne_zero
  · exact h'

/-- An odd `2π`-periodic function has zero mean over a period. -/
theorem integral_period_eq_zero_of_odd {f : ℝ → ℂ}
    (hper : Function.Periodic f (2 * Real.pi)) (hodd : ∀ x, f (-x) = - f x) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), f x = 0 := by
  have h := hper.intervalIntegral_add_eq (-Real.pi) 0
  have h' : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [h', zero_add] at h
  rw [← h]
  exact integral_eq_zero_of_odd hodd

/-- Every continuous `2π`-periodic zero-mean function has a `2π`-periodic primitive
with `φ' = −f`. -/
theorem exists_periodic_primitive {f : ℝ → ℂ} (hcont : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi))
    (hmean : ∫ x in (0 : ℝ)..(2 * Real.pi), f x = 0) :
    ∃ φ : ℝ → ℂ, (∀ x, HasDerivAt φ (- f x) x) ∧ Function.Periodic φ (2 * Real.pi) := by
  refine ⟨fun x => - ∫ t in (0 : ℝ)..x, f t, ?_, ?_⟩
  · intro x
    have hderiv : HasDerivAt (fun u => ∫ t in (0 : ℝ)..u, f t) (f x) x :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
        hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
    have hneg : HasDerivAt (fun u => - (∫ t in (0 : ℝ)..u, f t)) (- (f x)) x := hderiv.neg
    simpa using hneg
  · intro x
    -- ∫_0^{x+2π} f = ∫_0^x f + ∫_x^{x+2π} f = ∫_0^x f + ∫_0^{2π} f
    show - (∫ t in (0 : ℝ)..x + 2 * Real.pi, f t) = - (∫ t in (0 : ℝ)..x, f t)
    have hadj : ∫ t in (0 : ℝ)..x + 2 * Real.pi, f t
        = (∫ t in (0 : ℝ)..x, f t) + ∫ t in x..x + 2 * Real.pi, f t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x (x + 2 * Real.pi))).symm
    have hshift : ∫ t in x..x + 2 * Real.pi, f t = ∫ t in (0 : ℝ)..(2 * Real.pi), f t := by
      have := hper.intervalIntegral_add_eq x 0
      simpa using this
    rw [hadj, hshift, hmean, add_zero]

/-- Theorem 7(i), smooth pointwise form: for every continuous odd `2π`-periodic `f`
there is a `2π`-periodic `φ` with `φ' = −f` such that `e^{iφ} D e^{−iφ} = D + f`
pointwise, `(D + f) e^{iφ} = 0`, and `(D + f)(e^{iφ} ψ) = e^{iφ} D ψ`. -/
theorem thm7i_gauge (f : ℝ → ℂ) (hcont : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) (hodd : ∀ x, f (-x) = - f x) :
    ∃ φ : ℝ → ℂ, (∀ x, HasDerivAt φ (- f x) x) ∧ Function.Periodic φ (2 * Real.pi) ∧
      (∀ (x : ℝ) (ψ : ℝ → ℂ) (ψ' : ℂ), HasDerivAt ψ ψ' x →
        Complex.exp (Complex.I * φ x) *
          (-Complex.I * deriv (fun y => Complex.exp (-(Complex.I * φ y)) * ψ y) x)
          = -Complex.I * ψ' + f x * ψ x) ∧
      (∀ x, -Complex.I * deriv (fun y => Complex.exp (Complex.I * φ y)) x
          + f x * Complex.exp (Complex.I * φ x) = 0) ∧
      (∀ (x : ℝ) (ψ : ℝ → ℂ) (ψ' : ℂ), HasDerivAt ψ ψ' x →
        -Complex.I * deriv (fun y => Complex.exp (Complex.I * φ y) * ψ y) x
            + f x * (Complex.exp (Complex.I * φ x) * ψ x)
          = Complex.exp (Complex.I * φ x) * (-Complex.I * ψ')) := by
  have hmean : ∫ x in (0 : ℝ)..(2 * Real.pi), f x = 0 :=
    integral_period_eq_zero_of_odd hper hodd
  obtain ⟨φ, hφder, hφper⟩ := exists_periodic_primitive hcont hper hmean
  refine ⟨φ, hφder, hφper, ?_, ?_, ?_⟩
  · intro x ψ ψ' hψ
    exact gauge_conjugation (hφder x) hψ rfl
  · intro x
    exact gauge_zero_mode (hφder x) rfl
  · intro x ψ ψ' hψ
    exact gauge_intertwines (hφder x) hψ rfl

#print axioms B0504.gauge_conjugation
#print axioms B0504.gauge_zero_mode
#print axioms B0504.gauge_intertwines
#print axioms B0504.integral_eq_zero_of_odd
#print axioms B0504.integral_period_eq_zero_of_odd
#print axioms B0504.exists_periodic_primitive
#print axioms B0504.thm7i_gauge

end B0504
