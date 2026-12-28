/-
  ==============================================================================
  B08_01_WardAbstract.lean

  Swarm smy6knuxp, member m1 (direction d3).

  Self-contained Lean 4 formalization (import Mathlib only) of an abstract
  finite-discrete form of paper Theorem 1.1 (B08-01, exact finite-volume
  strain Ward identity) and its log-Z companion (1.10).

  For a finite configuration set X, a smooth family of actions S : ℝ → X → ℝ
  with derivative Q at τ=0, and an observable F, put
      Z(τ) = ∑_{x∈X} exp(-S_τ(x)),
      E_τ[F] = Z(τ)^{-1} ∑_{x∈X} F(x) exp(-S_τ(x)),
      Cov(F,Q) = E_0[FQ] - E_0[F] E_0[Q].
  Then
      d/dτ|_{τ=0} E_τ[F] = -Cov(F,Q),
      d/dτ|_{τ=0} log Z(τ) = -E_0[Q].

  NOTE: this is a FINITE-DISCRETE SPECIAL CASE (finite sums replacing the
  Lebesgue integral over ℝ^{N^3} of the paper).  The passage to the actual
  finite-volume quartic measure requires dominated convergence and
  integrability of exp(-quartic), which is not formalized here.
  ==============================================================================
-/
import Mathlib
set_option maxHeartbeats 800000

namespace B0801Ward

open Real Finset Filter Topology

variable {X : Type*} [Fintype X]

noncomputable def Z (S : ℝ → X → ℝ) (τ : ℝ) : ℝ :=
  ∑ x : X, Real.exp (-S τ x)

noncomputable def avg (S : ℝ → X → ℝ) (F : X → ℝ) (τ : ℝ) : ℝ :=
  (Z S τ)⁻¹ * ∑ x : X, F x * Real.exp (-S τ x)

noncomputable def cov (S : ℝ → X → ℝ) (F Q : X → ℝ) : ℝ :=
  (Z S 0)⁻¹ * ∑ x : X, F x * Q x * Real.exp (-S 0 x)
    - avg S F 0 * ((Z S 0)⁻¹ * ∑ x : X, Q x * Real.exp (-S 0 x))

lemma Z_pos [Nonempty X] (S : ℝ → X → ℝ) (τ : ℝ) : 0 < Z S τ := by
  unfold Z
  simpa using Finset.sum_pos (s := Finset.univ)
    (fun x _ => Real.exp_pos (-S τ x)) Finset.univ_nonempty

lemma Z_ne_zero [Nonempty X] (S : ℝ → X → ℝ) (τ : ℝ) : Z S τ ≠ 0 :=
  ne_of_gt (Z_pos S τ)

lemma hasDerivAt_Z (S : ℝ → X → ℝ) (Q : X → ℝ)
    (hS : ∀ x, HasDerivAt (fun τ => S τ x) (Q x) 0) :
    HasDerivAt (fun τ => Z S τ) (- ∑ x : X, Q x * Real.exp (-S 0 x)) 0 := by
  have h : ∀ x ∈ (Finset.univ : Finset X),
      HasDerivAt (fun τ => Real.exp (-S τ x))
        (Real.exp (-S 0 x) * (-Q x)) 0 := by
    intro x _
    have h1 : HasDerivAt (fun τ => -S τ x) (-Q x) 0 := (hS x).neg
    simpa using h1.exp
  have hsum := HasDerivAt.fun_sum h
  have hfun : (fun τ => Z S τ) =
      (fun y => ∑ x ∈ (Finset.univ : Finset X), Real.exp (-S y x)) := by
    funext τ
    rfl
  rw [hfun]
  refine hsum.congr_deriv ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

lemma hasDerivAt_num (S : ℝ → X → ℝ) (F Q : X → ℝ)
    (hS : ∀ x, HasDerivAt (fun τ => S τ x) (Q x) 0) :
    HasDerivAt (fun τ => ∑ x : X, F x * Real.exp (-S τ x))
      (- ∑ x : X, F x * Q x * Real.exp (-S 0 x)) 0 := by
  have h : ∀ x ∈ (Finset.univ : Finset X),
      HasDerivAt (fun τ => F x * Real.exp (-S τ x))
        (F x * (Real.exp (-S 0 x) * (-Q x))) 0 := by
    intro x _
    have h1 : HasDerivAt (fun τ => -S τ x) (-Q x) 0 := (hS x).neg
    exact HasDerivAt.const_mul (F x) (by simpa using h1.exp)
  have hsum := HasDerivAt.fun_sum h
  have hfun : (fun τ => ∑ x : X, F x * Real.exp (-S τ x)) =
      (fun y => ∑ x ∈ (Finset.univ : Finset X), F x * Real.exp (-S y x)) := by
    funext τ
    rfl
  rw [hfun]
  refine hsum.congr_deriv ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem theorem_1_1_finite [Nonempty X] (S : ℝ → X → ℝ) (F Q : X → ℝ)
    (hS : ∀ x, HasDerivAt (fun τ => S τ x) (Q x) 0) :
    HasDerivAt (fun τ => avg S F τ) (- cov S F Q) 0 := by
  have hZ := hasDerivAt_Z S Q hS
  have hZne : Z S 0 ≠ 0 := Z_ne_zero S 0
  have hNum := hasDerivAt_num S F Q hS
  have hinv := hZ.inv hZne
  have hmul := hinv.mul hNum
  have hfun : (fun τ => avg S F τ) =ᶠ[𝓝 (0 : ℝ)]
      ((fun τ => (Z S τ)⁻¹) * fun τ => ∑ x : X, F x * Real.exp (-S τ x)) := by
    filter_upwards with τ
    rfl
  refine (hmul.congr_of_eventuallyEq hfun).congr_deriv ?_
  unfold cov avg
  simp only [Pi.inv_apply]
  field_simp [hZne]
  ring

theorem theorem_1_1_logZ_finite [Nonempty X] (S : ℝ → X → ℝ) (Q : X → ℝ)
    (hS : ∀ x, HasDerivAt (fun τ => S τ x) (Q x) 0) :
    HasDerivAt (fun τ => Real.log (Z S τ))
      (- ((Z S 0)⁻¹ * ∑ x : X, Q x * Real.exp (-S 0 x))) 0 := by
  have hlog := (hasDerivAt_Z S Q hS).log (Z_ne_zero S 0)
  refine hlog.congr_deriv ?_
  field_simp [Z_ne_zero S 0]

end B0801Ward

/-! ## Axiom audit -/
#print axioms B0801Ward.theorem_1_1_finite
#print axioms B0801Ward.theorem_1_1_logZ_finite
