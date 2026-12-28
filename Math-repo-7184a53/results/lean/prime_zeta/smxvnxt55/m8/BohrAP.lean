import Basic
import Avg

/-!
# Bohr almost periodic functions, trigonometric polynomials, and Bohr coefficients

We define trigonometric polynomials and Bohr almost periodicity on `ℝ` for complex-valued
functions, introduce the Bohr coefficient with the `+i lam t` convention, and prove the
elementary averaging facts.  The convention is chosen so that
`P(σ + i t) = ∑_p p^{-σ} e^{-i t log p}` has Bohr coefficient `p^{-σ}` at frequency
`lam = log p` (equivalently, the standard convention applied to `conj P(σ + i t)`).
-/

open Complex Filter Topology MeasureTheory

namespace KKPrimeZeta

/-- A trigonometric polynomial: a finite complex linear combination of `t ↦ exp(i ω t)`
with real frequencies `ω`. -/
def IsTrigPoly (T : ℝ → ℂ) : Prop :=
  ∃ (s : Finset ℝ) (c : ℝ → ℂ),
    ∀ t, T t = ∑ ω ∈ s, c ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))

/-- The Bohr coefficient of `f` at frequency `lam` equals `c`: the mean value of
`f(t) e^{i lam t}` converges to `c` as `T → ∞`. -/
def HasBohrCoeff (f : ℝ → ℂ) (lam : ℝ) (c : ℂ) : Prop :=
  Tendsto (fun T : ℝ => (1 / (2 * (T : ℂ))) *
      ∫ t in (-T)..T, f t * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)))
    atTop (𝓝 c)

/-- The Bohr spectrum: frequencies with non-zero Bohr coefficient. -/
def BohrSpectrum (f : ℝ → ℂ) : Set ℝ :=
  {lam | ∃ c : ℂ, c ≠ 0 ∧ HasBohrCoeff f lam c}

/-- Bohr almost periodicity, in the uniform-approximation form used in the note:
for every `ε > 0` there is a trigonometric polynomial `T` with `‖f - T‖_∞ < ε`. -/
def BohrAlmostPeriodic (f : ℝ → ℂ) : Prop :=
  ∀ ε > 0, ∃ T : ℝ → ℂ, IsTrigPoly T ∧ ∀ t : ℝ, ‖f t - T t‖ < ε

/-! ## Elementary facts about trigonometric polynomials -/

lemma isTrigPoly_zero : IsTrigPoly (fun _ : ℝ => (0 : ℂ)) := by
  refine ⟨∅, fun _ => 0, fun t => ?_⟩
  simp

lemma isTrigPoly_exp_mul (ω : ℝ) (a : ℂ) :
    IsTrigPoly (fun t : ℝ => a * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) := by
  refine ⟨{ω}, fun ω' => if ω' = ω then a else 0, fun t => ?_⟩
  simp

lemma IsTrigPoly.add {T U : ℝ → ℂ} (hT : IsTrigPoly T) (hU : IsTrigPoly U) :
    IsTrigPoly (fun t => T t + U t) := by
  obtain ⟨s, c, hT⟩ := hT
  obtain ⟨s', c', hU⟩ := hU
  refine ⟨s ∪ s', fun ω => (if ω ∈ s then c ω else 0) + (if ω ∈ s' then c' ω else 0),
    fun t => ?_⟩
  change T t + U t = _
  rw [hT t, hU t]
  have h1 : (∑ ω ∈ s ∪ s', (((if ω ∈ s then c ω else 0) + (if ω ∈ s' then c' ω else 0)) *
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))))
      = ∑ ω ∈ s ∪ s', ((if ω ∈ s then c ω else 0) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))
        + ∑ ω ∈ s ∪ s', ((if ω ∈ s' then c' ω else 0) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    ring
  rw [h1]
  have h2 : (∑ ω ∈ s ∪ s', ((if ω ∈ s then c ω else 0) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))))
      = ∑ ω ∈ s, c ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
    have hsub := Finset.sum_subset (s₁ := s) (s₂ := s ∪ s')
      (f := fun ω => (if ω ∈ s then c ω else 0) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))
      Finset.subset_union_left (by intro x hx hxnot; simp [hxnot])
    rw [← hsub]
    exact Finset.sum_congr rfl (fun x hx => by simp [hx])
  have h3 : (∑ ω ∈ s ∪ s', ((if ω ∈ s' then c' ω else 0) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))))
      = ∑ ω ∈ s', c' ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
    have hsub := Finset.sum_subset (s₁ := s') (s₂ := s ∪ s')
      (f := fun ω => (if ω ∈ s' then c' ω else 0) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))
      Finset.subset_union_right (by intro x hx hxnot; simp [hxnot])
    rw [← hsub]
    exact Finset.sum_congr rfl (fun x hx => by simp [hx])
  rw [h2, h3]

lemma IsTrigPoly.finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, IsTrigPoly (f i)) :
    IsTrigPoly (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using isTrigPoly_zero
  | insert a s ha ih =>
      have haT : IsTrigPoly (f a) := hf a (Finset.mem_insert_self a s)
      have hsT : IsTrigPoly (fun t => ∑ i ∈ s, f i t) :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have h := haT.add hsT
      have hfun : (fun t => f a t + ∑ i ∈ s, f i t) =
          fun t => ∑ i ∈ insert a s, f i t := by
        funext t
        rw [Finset.sum_insert ha]
      rw [← hfun]
      exact h

lemma isTrigPoly_const (a : ℂ) : IsTrigPoly (fun _ : ℝ => a) := by
  simpa using isTrigPoly_exp_mul 0 a

lemma IsTrigPoly.continuous {T : ℝ → ℂ} (hT : IsTrigPoly T) : Continuous T := by
  obtain ⟨s, c, hT⟩ := hT
  rw [show T = fun t : ℝ => ∑ ω ∈ s, c ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) from funext hT]
  refine continuous_finsetSum s (fun ω _ => ?_)
  fun_prop

/-! ## The average of an exponential -/

/-- The Bohr coefficient of a single exponential `e^{i ω t}` at frequency `lam` is `1` when
`ω + lam = 0` and `0` otherwise. -/
lemma hasBohrCoeff_exp (ω lam : ℝ) :
    HasBohrCoeff (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) lam
      (if ω + lam = 0 then 1 else 0) := by
  unfold HasBohrCoeff
  have h : ∀ t : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
      Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))
      = Complex.exp (Complex.I * ((ω + lam : ℝ) : ℂ) * (t : ℂ)) := by
    intro t
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h]
  exact tendsto_avg_exp_I_mul (ω + lam)

lemma hasBohrCoeff_zero (lam : ℝ) : HasBohrCoeff (fun _ : ℝ => (0 : ℂ)) lam 0 := by
  unfold HasBohrCoeff
  simp

lemma HasBohrCoeff.const_mul {f : ℝ → ℂ} {lam : ℝ} {c : ℂ} (a : ℂ)
    (h : HasBohrCoeff f lam c) :
    HasBohrCoeff (fun t => a * f t) lam (a * c) := by
  unfold HasBohrCoeff at *
  have hfun : (fun T : ℝ => (1 / (2 * (T : ℂ))) *
        ∫ t in (-T)..T, (a * f t) * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)))
      = fun T : ℝ => a * ((1 / (2 * (T : ℂ))) *
        ∫ t in (-T)..T, f t * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) := by
    funext T
    have hEq : (fun t : ℝ => (a * f t) * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)))
        = fun t : ℝ => a * (f t * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) := by
      funext t; ring
    rw [hEq, intervalIntegral.integral_const_mul]
    ring
  rw [hfun]
  exact h.const_mul a

lemma HasBohrCoeff.add {f g : ℝ → ℂ} {lam : ℝ} {c d : ℂ}
    (hf : HasBohrCoeff f lam c) (hg : HasBohrCoeff g lam d)
    (hfc : Continuous f) (hgc : Continuous g) :
    HasBohrCoeff (fun t => f t + g t) lam (c + d) := by
  unfold HasBohrCoeff at *
  have hcont_e : Continuous (fun t : ℝ => Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) := by
    fun_prop
  have hfun : (fun T : ℝ => (1 / (2 * (T : ℂ))) *
        ∫ t in (-T)..T, (f t + g t) * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)))
      = fun T : ℝ => ((1 / (2 * (T : ℂ))) *
          ∫ t in (-T)..T, f t * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) +
        ((1 / (2 * (T : ℂ))) *
          ∫ t in (-T)..T, g t * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) := by
    funext T
    have hEq : (fun t : ℝ => (f t + g t) * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)))
        = fun t : ℝ => f t * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) +
            g t * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) := by
      funext t; ring
    rw [hEq, intervalIntegral.integral_add]
    · ring
    · exact (hfc.mul hcont_e).intervalIntegrable _ _
    · exact (hgc.mul hcont_e).intervalIntegrable _ _
  rw [hfun]
  exact hf.add hg

lemma HasBohrCoeff.finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {c : ι → ℂ} {lam : ℝ}
    (hf : ∀ i ∈ s, HasBohrCoeff (f i) lam (c i))
    (hcont : ∀ i ∈ s, Continuous (f i)) :
    HasBohrCoeff (fun t => ∑ i ∈ s, f i t) lam (∑ i ∈ s, c i) := by
  unfold HasBohrCoeff at *
  have hcont_e : Continuous (fun t : ℝ => Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) := by
    fun_prop
  have hfun : (fun T : ℝ => (1 / (2 * (T : ℂ))) *
        ∫ t in (-T)..T, (∑ i ∈ s, f i t) * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)))
      = fun T : ℝ => ∑ i ∈ s, (1 / (2 * (T : ℂ))) *
          ∫ t in (-T)..T, f i t * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) := by
    funext T
    have hEq : (fun t : ℝ => (∑ i ∈ s, f i t) * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)))
        = fun t : ℝ => ∑ i ∈ s, f i t * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) := by
      funext t; rw [Finset.sum_mul]
    rw [hEq, intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum]
    · exact fun i hi => ((hcont i hi).mul hcont_e).intervalIntegrable _ _
  rw [hfun]
  exact tendsto_finsetSum s (fun i hi => hf i hi)

/-- The Bohr coefficient of a trigonometric polynomial. -/
lemma hasBohrCoeff_trigPoly {T : ℝ → ℂ} {s : Finset ℝ} {c : ℝ → ℂ}
    (hT : ∀ t, T t = ∑ ω ∈ s, c ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))
    (lam : ℝ) :
    HasBohrCoeff T lam (∑ ω ∈ s, if ω = -lam then c ω else 0) := by
  have hfun : T = fun t : ℝ => ∑ ω ∈ s, c ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) :=
    funext hT
  rw [hfun]
  have hcont : ∀ ω ∈ s, Continuous
      (fun t : ℝ => c ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) := by
    intro ω _; fun_prop
  have hsum : HasBohrCoeff
      (fun t : ℝ => ∑ ω ∈ s, c ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) lam
      (∑ ω ∈ s, if ω = -lam then c ω else 0) := by
    refine HasBohrCoeff.finset_sum (s := s)
      (f := fun ω t => c ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))
      (c := fun ω => if ω = -lam then c ω else 0) (lam := lam) ?_ ?_
    · intro ω hω
      have h := (hasBohrCoeff_exp ω lam).const_mul (c ω)
      convert h using 1
      by_cases h' : ω + lam = 0
      · have : ω = -lam := by linarith
        simp [this]
      · have : ω ≠ -lam := by intro hh; apply h'; linarith
        simp [h', this]
    · intro ω hω; fun_prop
  exact hsum

end KKPrimeZeta
