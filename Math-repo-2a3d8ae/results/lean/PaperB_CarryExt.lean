/-
  Paper B, §9 — carry data, minimal ranks and the Aut-lift obstruction.

  Self-contained Lean 4 file (imports Mathlib only).

  Formalised here (Proposition 9.1):
  * the carry cocycle `ε(a,b)=⌊(a+b)/8⌋`, the elementary division identity, cocycle and
    coboundary notions, `carry_comp_coboundary` (the pull-back of `ε` along an additive
    invariant `c(π x) = (Σ xᵢ aᵢ) mod 8` is a coboundary on `ℕ^k`) and
    `not_coboundary_of_two_mul_eq` (the parity obstruction);
  * the finite metric groups `x=(ℤ/3,u²/3)` and `y=(ℤ/3,2u²/3)`:
    `hasPhase_cyclicForm_three_one : HasPhase x 2` and
    `hasPhase_cyclicForm_three_two : HasPhase y 6` (i.e. `c(x)=2`, `c(y)=6`);
  * the matrix model `EvenGram n` of a rank-`n` even lattice, its discriminant group
    `discGroup D = ℤⁿ/Gℤⁿ` and discriminant form `discForm D`, and positive definiteness
    `IsPosDef D`;
  * positive definiteness of `A₂` (rank 2), `E₆` (rank 6) and `A₂⊕A₂` (rank 4);
    the isometries `discForm A2Gram ≅ x`, `discForm DE6 ≅ y`, and
    `discForm B4Gram ≅ x⊕x ≅ y⊕y`;
  * the minimal ranks `s_min(x)=2`, `s_min(y)=6`, `s_min(2x)=s_min(2y)=4`, formalised by
    `IsMinimalRank`; the lower bounds use `even_det_of_odd_rank`, `det_two_even_mod_four`,
    `det_four_even_mod_four`, and the binary classification `binary_det_three_eq_A2`
    together with `isometric_discForm_of_binary_equiv`;
  * the isometry `2x ≅ 2y` (`O311_sq_iso_O312_sq`) and the values
    `d(x,x)=0`, `d(y,y)=-1`, `d(x,x)-d(y,y)=1`, packaged in `prop_9_1_counterexample`.

  Not formalised here: Theorem 9.2 (the rank-15 and rank-17 classifications and the
  splitting/defect combinations), and a cohomological definition of `H²(M,ℤ)` and of
  `[d]=-c^*[ε]` beyond the explicit cocycle computation on `ℕ^k`.
-/
import Mathlib

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

open scoped BigOperators
open Matrix

namespace PaperB

abbrev QZ := AddCircle (1 : ℝ)

/-- The canonical character `ℝ/ℤ → ℂ`, `x ↦ exp(2π i x)`. -/
noncomputable def cexp (x : QZ) : ℂ := (AddCircle.toCircle x : ℂ)

@[simp] lemma cexp_zero : cexp 0 = 1 := by
  simp [cexp]

lemma cexp_add (x y : QZ) : cexp (x + y) = cexp x * cexp y := by
  simp [cexp, AddCircle.toCircle_add]

lemma cexp_neg (x : QZ) : cexp (-x) = star (cexp x) := by
  rw [cexp, cexp, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
  rfl

lemma cexp_eq_one_iff (x : QZ) : cexp x = 1 ↔ x = 0 := by
  constructor
  · intro h
    have h1 : AddCircle.toCircle x = (AddCircle.toCircle (0 : QZ)) := by
      apply Subtype.ext
      simpa [cexp] using h
    exact AddCircle.injective_toCircle (by norm_num : (1 : ℝ) ≠ 0) h1
  · rintro rfl
    simp

lemma cexp_ne_zero (x : QZ) : cexp x ≠ 0 := by
  intro h
  have h1 := cexp_add x (-x)
  rw [add_neg_cancel, cexp_zero, h, zero_mul] at h1
  exact zero_ne_one h1.symm

lemma cexp_zsmul (n : ℤ) (x : QZ) : cexp (n • x) = cexp x ^ n := by
  unfold cexp
  rw [AddCircle.toCircle_zsmul]
  simp only [Circle.coe_zpow]

lemma cexp_nsmul (n : ℕ) (x : QZ) : cexp (n • x) = cexp x ^ n := by
  unfold cexp
  rw [AddCircle.toCircle_nsmul]
  simp only [Circle.coe_pow]


/-! ## Quadratic forms and finite metric groups -/

section Quadratic

variable {A : Type*} [AddCommGroup A]

/-- The polar form `b(x,y) = q(x+y) - q(x) - q(y)` of a quadratic form. -/
def polar (q : A → QZ) (x y : A) : QZ := q (x + y) - q x - q y

/-- A quadratic form on an abelian group with values in `ℝ/ℤ`. -/
structure IsQuadraticForm (q : A → QZ) : Prop where
  map_zero : q 0 = 0
  map_neg : ∀ x, q (-x) = q x
  polar_add_left : ∀ x y z, polar q (x + y) z = polar q x z + polar q y z
  polar_add_right : ∀ x y z, polar q x (y + z) = polar q x y + polar q x z

/-- Non-degeneracy of the polar form. -/
def IsNonDegenerate (q : A → QZ) : Prop :=
  ∀ x : A, (∀ y : A, polar q x y = 0) → x = 0

/-- A finite metric group: a finite abelian group with a non-degenerate quadratic form. -/
def IsFiniteMetricGroup (q : A → QZ) : Prop :=
  IsQuadraticForm q ∧ IsNonDegenerate q

namespace IsQuadraticForm

variable {q : A → QZ}

lemma quad_add (h : IsQuadraticForm q) (x y : A) :
    q (x + y) = q x + q y + polar q x y := by
  simp only [polar]
  abel

lemma polar_symm (h : IsQuadraticForm q) (x y : A) : polar q x y = polar q y x := by
  simp only [polar]
  rw [add_comm x y]
  abel

lemma polar_zero_left (h : IsQuadraticForm q) (y : A) : polar q 0 y = 0 := by
  have h1 := h.polar_add_left 0 0 y
  simp only [zero_add] at h1
  exact (add_left_cancel (a := polar q 0 y) (by simpa using h1)).symm

lemma polar_zero_right (h : IsQuadraticForm q) (x : A) : polar q x 0 = 0 := by
  rw [h.polar_symm, h.polar_zero_left]

lemma polar_neg_left (h : IsQuadraticForm q) (x y : A) : polar q (-x) y = -polar q x y := by
  have h1 := h.polar_add_left (-x) x y
  rw [neg_add_cancel, h.polar_zero_left] at h1
  exact eq_neg_of_add_eq_zero_left h1.symm

lemma polar_neg_right (h : IsQuadraticForm q) (x y : A) : polar q x (-y) = -polar q x y := by
  rw [h.polar_symm, h.polar_neg_left, h.polar_symm]

lemma polar_nsmul_left (h : IsQuadraticForm q) (n : ℕ) (x y : A) :
    polar q (n • x) y = n • polar q x y := by
  induction n with
  | zero => simp [h.polar_zero_left]
  | succ n ih =>
    rw [succ_nsmul, h.polar_add_left, ih, succ_nsmul]

lemma polar_nsmul_right (h : IsQuadraticForm q) (n : ℕ) (x y : A) :
    polar q x (n • y) = n • polar q x y := by
  rw [h.polar_symm, h.polar_nsmul_left, h.polar_symm]

lemma polar_zsmul_left (h : IsQuadraticForm q) (n : ℤ) (x y : A) :
    polar q (n • x) y = n • polar q x y := by
  cases n with
  | ofNat n => simpa using h.polar_nsmul_left n x y
  | negSucc n =>
    rw [negSucc_zsmul, negSucc_zsmul, h.polar_neg_left, h.polar_nsmul_left]

lemma polar_self (h : IsQuadraticForm q) (x : A) : polar q x x = 2 • q x := by
  have h0 : q (x + (-x)) = q x + q (-x) + polar q x (-x) := h.quad_add x (-x)
  rw [add_neg_cancel, h.map_zero, h.map_neg, h.polar_neg_right] at h0
  have h1 : polar q x x = q x + q x := by
    have := congrArg (fun t : QZ => t + polar q x x) h0
    simpa [add_assoc] using this
  rw [h1]
  exact (two_nsmul (q x)).symm

lemma quad_nsmul (h : IsQuadraticForm q) (n : ℕ) (x : A) :
    q (n • x) = (n : ℕ) ^ 2 • q x := by
  induction n with
  | zero => simp [h.map_zero]
  | succ n ih =>
    rw [succ_nsmul, h.quad_add, ih, h.polar_nsmul_left, h.polar_self, ← mul_nsmul']
    have hkey : n ^ 2 • q x + q x + (n * 2) • q x = (n ^ 2 + (1 + n * 2)) • q x := by
      rw [add_nsmul, add_nsmul, one_nsmul]
      abel
    rw [hkey]
    congr 1
    ring

lemma quad_zsmul (h : IsQuadraticForm q) (n : ℤ) (x : A) :
    q (n • x) = (n : ℤ) ^ 2 • q x := by
  cases n with
  | ofNat n =>
    show q ((n : ℤ) • x) = ((n : ℤ) ^ 2) • q x
    rw [natCast_zsmul, h.quad_nsmul]
    norm_cast
  | negSucc n =>
    have h1 : Int.negSucc n • x = -((n + 1 : ℕ) • x) := by
      rw [negSucc_zsmul]
    rw [h1, h.map_neg, h.quad_nsmul]
    have h2 : (Int.negSucc n) ^ 2 = ((n + 1 : ℕ) ^ 2 : ℕ) := by
      rw [Int.negSucc_eq]
      push_cast
      ring
    rw [h2, natCast_zsmul]

end IsQuadraticForm

/-- The additive character `b(x, ·)` attached to a fixed `x`. -/
def polarHom (q : A → QZ) (h : IsQuadraticForm q) (x : A) : A →+ QZ where
  toFun := fun y => polar q x y
  map_zero' := h.polar_zero_right x
  map_add' := h.polar_add_right x

end Quadratic


/-! ## Gauss sums -/

section GaussSum

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- The (unnormalised) Gauss sum `G(q) = ∑_{a ∈ A} exp(2πi q(a))`. -/
noncomputable def gaussSum (q : A → QZ) : ℂ :=
  ∑ a : A, cexp (q a)

/-- The normalised Gauss sum `τ(q) = |A|^{-1/2} ∑_{a ∈ A} exp(2πi q(a))`. -/
noncomputable def tau (q : A → QZ) : ℂ :=
  gaussSum q / (Real.sqrt (Fintype.card A) : ℂ)

lemma gaussSum_neg (q : A → QZ) : gaussSum (-q) = star (gaussSum q) := by
  simp only [gaussSum, Pi.neg_apply]
  rw [star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cexp_neg]

/-- Orthogonal sum of two quadratic forms on `A × B`. -/
def orth {B : Type*} (q₁ : A → QZ) (q₂ : B → QZ) : A × B → QZ :=
  fun p => q₁ p.1 + q₂ p.2

section Orth

variable {B : Type*} [AddCommGroup B] [Fintype B]

lemma gaussSum_orth (q₁ : A → QZ) (q₂ : B → QZ) :
    gaussSum (orth q₁ q₂) = gaussSum q₁ * gaussSum q₂ := by
  simp only [gaussSum, orth, cexp_add, Fintype.sum_prod_type, Finset.sum_mul_sum]

lemma tau_orth (q₁ : A → QZ) (q₂ : B → QZ) :
    tau (orth q₁ q₂) = tau q₁ * tau q₂ := by
  simp only [tau, gaussSum_orth, Fintype.card_prod]
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  push_cast
  field_simp

lemma polar_orth (q₁ : A → QZ) (q₂ : B → QZ) (x z : A × B) :
    polar (orth q₁ q₂) x z = polar q₁ x.1 z.1 + polar q₂ x.2 z.2 := by
  simp only [polar, orth, Prod.fst_add, Prod.snd_add]
  abel

lemma isQuadraticForm_orth {q₁ : A → QZ} {q₂ : B → QZ}
    (h₁ : IsQuadraticForm q₁) (h₂ : IsQuadraticForm q₂) :
    IsQuadraticForm (orth q₁ q₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show orth q₁ q₂ (0,0) = 0
    simp [orth, h₁.map_zero, h₂.map_zero]
  · intro x
    show orth q₁ q₂ (-x) = orth q₁ q₂ x
    simp only [orth, Prod.fst_neg, Prod.snd_neg]
    rw [h₁.map_neg, h₂.map_neg]
  · intro x y z
    rw [polar_orth, polar_orth, polar_orth]
    simp only [Prod.fst_add, Prod.snd_add]
    rw [h₁.polar_add_left, h₂.polar_add_left]
    abel
  · intro x y z
    rw [polar_orth, polar_orth, polar_orth]
    simp only [Prod.fst_add, Prod.snd_add]
    rw [h₁.polar_add_right, h₂.polar_add_right]
    abel

lemma isNonDegenerate_orth {q₁ : A → QZ} {q₂ : B → QZ}
    (h₁ : IsQuadraticForm q₁) (h₂ : IsQuadraticForm q₂)
    (hnd₁ : IsNonDegenerate q₁) (hnd₂ : IsNonDegenerate q₂) :
    IsNonDegenerate (orth q₁ q₂) := by
  intro x hx
  apply Prod.ext
  · apply hnd₁ x.1
    intro y
    have h := hx (y, 0)
    rw [polar_orth] at h
    simp only [h₂.polar_zero_right, add_zero] at h
    exact h
  · apply hnd₂ x.2
    intro y
    have h := hx (0, y)
    rw [polar_orth] at h
    simp only [h₁.polar_zero_right, zero_add] at h
    exact h

end Orth

/-- Orthogonality of a nontrivial additive character: `∑_a cexp (φ a) = 0` for `φ ≠ 0`. -/
lemma sum_cexp_addHom_eq_zero {φ : A →+ QZ} (hφ : φ ≠ 0) :
    ∑ a : A, cexp (φ a) = 0 := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, φ x ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ (AddMonoidHom.ext h)
  have hshift : ∑ a : A, cexp (φ (a + x₀)) = ∑ a : A, cexp (φ a) :=
    Equiv.sum_comp (Equiv.addRight x₀) (fun a => cexp (φ a))
  have h2 : ∑ a : A, cexp (φ (a + x₀)) = (∑ a : A, cexp (φ a)) * cexp (φ x₀) := by
    simp only [map_add, cexp_add, Finset.sum_mul]
  rw [h2] at hshift
  have hne : cexp (φ x₀) ≠ 1 := fun h => hx₀ ((cexp_eq_one_iff _).mp h)
  have h3 : (∑ a : A, cexp (φ a)) * (cexp (φ x₀) - 1) = 0 := by
    rw [mul_sub, mul_one, hshift, sub_self]
  exact (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr hne)

/-- The bijection `(a, b) ↦ (a - b, b)` of `A × A`. -/
def subBotEquiv (A : Type*) [AddCommGroup A] : A × A ≃ A × A where
  toFun p := (p.1 - p.2, p.2)
  invFun p := (p.1 + p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- **Unit modulus of the Gauss sum** (the identity behind the definition of `c(A,q)`):
for a non-degenerate quadratic form, `G(q) * conj G(q) = |A|`, i.e. `|τ(q)| = 1`. -/
theorem gaussSum_mul_star {q : A → QZ} (hq : IsFiniteMetricGroup q) :
    gaussSum q * star (gaussSum q) = (Fintype.card A : ℂ) := by
  obtain ⟨hform, hnd⟩ := hq
  have hstar : star (gaussSum q) = ∑ b : A, cexp (-q b) := by
    simp only [gaussSum, star_sum]
    exact Finset.sum_congr rfl fun b _ => (cexp_neg (q b)).symm
  calc gaussSum q * star (gaussSum q)
      = ∑ a : A, ∑ b : A, cexp (q a) * cexp (-q b) := by
          rw [hstar, gaussSum]
          simp only [Finset.sum_mul_sum]
    _ = ∑ a : A, ∑ b : A, cexp (q a - q b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [← cexp_add]
          congr 1
          abel
    _ = ∑ u : A, ∑ b : A, cexp (q u + polar q u b) := by
          rw [← Fintype.sum_prod_type (f := fun p : A × A => cexp (q p.1 - q p.2)),
            ← Fintype.sum_prod_type (f := fun p : A × A => cexp (q p.1 + polar q p.1 p.2))]
          refine Fintype.sum_equiv (subBotEquiv A) _ _ fun p => ?_
          simp only [subBotEquiv, Equiv.coe_fn_mk, Function.comp_apply]
          have hqadd := hform.quad_add (p.1 - p.2) p.2
          rw [sub_add_cancel] at hqadd
          rw [hqadd]
          congr 1
          abel
    _ = ∑ u : A, cexp (q u) * ∑ b : A, cexp (polar q u b) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => cexp_add _ _
    _ = (Fintype.card A : ℂ) := by
          have hzero : ∀ u : A, u ≠ 0 → ∑ b : A, cexp (polar q u b) = 0 := by
            intro u hu
            refine sum_cexp_addHom_eq_zero (φ := polarHom q hform u) ?_
            intro hφ
            apply hu
            apply hnd u
            intro y
            have := congrArg (fun f : A →+ QZ => f y) hφ
            simpa [polarHom] using this
          rw [Finset.sum_eq_single (0 : A)]
          · simp [hform.polar_zero_left, hform.map_zero]
          · intro u _ hu
            rw [hzero u hu, mul_zero]
          · simp

lemma tau_mul_star {q : A → QZ} (hq : IsFiniteMetricGroup q) :
    tau q * star (tau q) = 1 := by
  have hcard : (0 : ℝ) < (Fintype.card A : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hsq : (Real.sqrt (Fintype.card A) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.mpr hcard).ne'
  have hstar : star (tau q) = star (gaussSum q) / (Real.sqrt (Fintype.card A) : ℂ) := by
    simp [tau]
  rw [hstar, tau, div_mul_div_comm, gaussSum_mul_star hq]
  have hsq2 : (Real.sqrt (Fintype.card A) : ℂ) * (Real.sqrt (Fintype.card A) : ℂ)
      = (Fintype.card A : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast
    ring
  rw [hsq2]
  push_cast
  exact div_self (by exact_mod_cast (Fintype.card_ne_zero))

lemma tau_ne_zero {q : A → QZ} (hq : IsFiniteMetricGroup q) : tau q ≠ 0 := by
  intro h
  have := tau_mul_star hq
  rw [h, zero_mul] at this
  exact zero_ne_one this

lemma norm_tau {q : A → QZ} (hq : IsFiniteMetricGroup q) : ‖tau q‖ = 1 := by
  have h := tau_mul_star hq
  have h2 : ‖tau q‖ ^ 2 = 1 := by
    have := congrArg norm h
    rw [norm_mul, norm_star, norm_one] at this
    calc ‖tau q‖ ^ 2 = ‖tau q‖ * ‖tau q‖ := by ring
      _ = 1 := by simpa [sq] using this
  have h3 : 0 ≤ ‖tau q‖ := norm_nonneg _
  nlinarith


/-! ## The Gauss-sum phase `c(A,q) ∈ ℤ/8` -/

/-- `ζ₈ = exp(2πi/8)`. -/
noncomputable def zeta8 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 8)

lemma zeta8_pow_eq_exp (n : ℕ) :
    zeta8 ^ n = Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I / 8)) := by
  rw [zeta8, ← Complex.exp_nat_mul]

lemma zeta8_pow_eight : zeta8 ^ 8 = 1 := by
  rw [zeta8_pow_eq_exp]
  have : ((8 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 8) = (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [this, Complex.exp_eq_one_iff]
  exact ⟨1, by ring⟩

lemma zeta8_pow_add_eight (n : ℕ) : zeta8 ^ (n + 8) = zeta8 ^ n := by
  rw [pow_add, zeta8_pow_eight, mul_one]

lemma zeta8_pow_mod (n : ℕ) : zeta8 ^ n = zeta8 ^ (n % 8) := by
  conv_lhs => rw [← Nat.div_add_mod n 8]
  rw [pow_add, pow_mul, zeta8_pow_eight, one_pow, one_mul]

lemma zeta8_pow_inj {a b : ℕ} (ha : a < 8) (hb : b < 8)
    (h : zeta8 ^ a = zeta8 ^ b) : a = b := by
  rw [zeta8_pow_eq_exp, zeta8_pow_eq_exp] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hdiv : (a : ℂ) * (2 * Real.pi * Complex.I / 8)
      = (b : ℂ) * (2 * Real.pi * Complex.I / 8) + n * (2 * Real.pi * Complex.I) := hn
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h2 : ((a : ℂ) - b) = 8 * n := by
    have : ((a : ℂ) - b) * (2 * Real.pi * Complex.I / 8) = n * (2 * Real.pi * Complex.I) := by
      linear_combination hdiv
    have h3 : ((a : ℂ) - b) * (1/8) = n := by
      have := congrArg (fun z : ℂ => z / (2 * Real.pi * Complex.I)) this
      field_simp at this ⊢
      linear_combination this
    linear_combination 8 * h3
  have h3 : (a : ℂ) = b + 8 * n := by linear_combination h2
  have hint : (a : ℤ) = b + 8 * n := by
    have h4 : ((a : ℤ) : ℂ) = ((b + 8 * n : ℤ) : ℂ) := by
      push_cast
      exact h3
    exact_mod_cast h4
  have ha' : (a : ℤ) < 8 := by exact_mod_cast ha
  have hb' : (0 : ℤ) ≤ b := by exact_mod_cast Nat.zero_le b
  have hb'' : (b : ℤ) < 8 := by exact_mod_cast hb
  have : n = 0 := by omega
  rw [this] at hint
  omega

/-- `c` is a Gauss-sum phase of `q` if `τ(q) = ζ₈^c`. -/
def HasPhase (q : A → QZ) (c : ZMod 8) : Prop :=
  tau q = zeta8 ^ c.val

lemma hasPhase_unique {q : A → QZ} (hq : IsFiniteMetricGroup q) {c c' : ZMod 8}
    (h : HasPhase q c) (h' : HasPhase q c') : c = c' := by
  have heq : zeta8 ^ c.val = zeta8 ^ c'.val := by
    rw [← h, ← h']
  have hv := zeta8_pow_inj (ZMod.val_lt c) (ZMod.val_lt c') heq
  exact ZMod.val_injective 8 hv

/-- Additivity of the Gauss-sum phase under orthogonal sums (Paper A, after Def. 2.1):
`c(A ⊕ A') = c(A) + c(A')`. -/
lemma hasPhase_orth {B : Type*} [AddCommGroup B] [Fintype B] {q₁ : A → QZ} {q₂ : B → QZ}
    {c₁ c₂ : ZMod 8} (h₁ : HasPhase q₁ c₁) (h₂ : HasPhase q₂ c₂) :
    HasPhase (orth q₁ q₂) (c₁ + c₂) := by
  rw [HasPhase] at h₁ h₂ ⊢
  rw [tau_orth, h₁, h₂, ← pow_add, ZMod.val_add c₁ c₂]
  exact zeta8_pow_mod (c₁.val + c₂.val)

/-- `star ζ₈ = ζ₈ ^ 7`. -/
lemma star_zeta8 : star zeta8 = zeta8 ^ 7 := by
  have hz : zeta8 = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := by
    rw [zeta8]
    congr 1
    push_cast
    ring
  have hnorm : ‖zeta8‖ = 1 := by
    rw [hz]
    exact Complex.norm_exp_ofReal_mul_I (Real.pi / 4)
  have hmul : zeta8 * star zeta8 = 1 := by
    have h := Complex.mul_conj zeta8
    rw [Complex.normSq_eq_norm_sq, hnorm] at h
    simpa using h
  rw [(inv_eq_of_mul_eq_one_right hmul).symm]
  exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact zeta8_pow_eight)

/-- Negation: `c(A, -q) = -c(A, q)`. -/
lemma hasPhase_neg {q : A → QZ} {c : ZMod 8} (h : HasPhase q c) : HasPhase (-q) (-c) := by
  rw [HasPhase] at h ⊢
  have hτ : tau (-q) = star (tau q) := by
    simp only [tau, gaussSum_neg, star_div₀]
    simp
  rw [hτ, h]
  by_cases hc : c = 0
  · subst hc
    simp
  · haveI : NeZero c := ⟨hc⟩
    rw [ZMod.val_neg_of_ne_zero c, star_pow, star_zeta8, ← pow_mul]
    rw [zeta8_pow_mod (7 * c.val), zeta8_pow_mod (8 - c.val)]
    have hlt : c.val < 8 := ZMod.val_lt c
    have hpos : 0 < c.val := by
      rcases Nat.eq_zero_or_pos c.val with h0 | h0
      · exact absurd (ZMod.val_injective 8 (by simpa using h0)) hc
      · exact h0
    congr 1
    omega


section WP1

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]

/-- The (unnormalised) Gauss sum is invariant under an additive equivalence that
preserves the quadratic form. -/
lemma gaussSum_congr (e : A ≃+ B) {q : A → QZ} {q' : B → QZ}
    (h : ∀ x, q' (e x) = q x) : gaussSum q' = gaussSum q := by
  unfold gaussSum
  rw [← Equiv.sum_comp e.toEquiv (fun b => cexp (q' b))]
  exact Finset.sum_congr rfl fun a _ => by
    exact congrArg (fun z => cexp z) (h a)

/-- The normalised Gauss sum `τ` is invariant under an additive equivalence that
preserves the quadratic form. -/
lemma tau_congr (e : A ≃+ B) {q : A → QZ} {q' : B → QZ}
    (h : ∀ x, q' (e x) = q x) : tau q' = tau q := by
  unfold tau
  rw [gaussSum_congr e h]
  have hcard : Fintype.card B = Fintype.card A := Fintype.card_congr e.symm.toEquiv
  rw [hcard]

/-- The Gauss-sum phase is invariant under an additive equivalence preserving the
form. -/
lemma hasPhase_congr (e : A ≃+ B) {q : A → QZ} {q' : B → QZ}
    (h : ∀ x, q' (e x) = q x) {c : ZMod 8} (hc : HasPhase q c) : HasPhase q' c := by
  unfold HasPhase at hc ⊢
  rw [tau_congr e h]
  exact hc

/-- Existence of a Gauss-sum phase is stable under orthogonal sums. -/
lemma hasPhase_exists_orth {q₁ : A → QZ} {q₂ : B → QZ}
    (h₁ : ∃ c, HasPhase q₁ c) (h₂ : ∃ c, HasPhase q₂ c) :
    ∃ c, HasPhase (orth q₁ q₂) c := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  exact ⟨c₁ + c₂, hasPhase_orth hc₁ hc₂⟩

/-- `τ(q)^8 = 1` is stable under orthogonal sums. -/
lemma tau_pow_eight_orth {q₁ : A → QZ} {q₂ : B → QZ}
    (h₁ : tau q₁ ^ 8 = 1) (h₂ : tau q₂ ^ 8 = 1) : tau (orth q₁ q₂) ^ 8 = 1 := by
  rw [tau_orth, mul_pow, h₁, h₂, mul_one]

end WP1

/-! ## WP3b (start): the cyclic odd-prime-power forms `O(p,k,u)` -/

section WP3b

/-- The cyclic form `O(p,k,u)` on `ℤ/p^k` with values in `ℚ/ℤ`: `x ↦ u x²/p^k`. -/
noncomputable def cyclicForm (p k : ℕ) (u : ℤ) (x : ZMod (p ^ k)) : QZ :=
  (((u * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / ((p : ℝ) ^ k) : QZ)

@[simp] lemma cyclicForm_zero (p k : ℕ) (u : ℤ) : cyclicForm p k u 0 = 0 := by
  unfold cyclicForm
  simp

/-- `[a] = [b]` in `QZ = ℝ/ℤ` iff `a - b` is an integer. -/
lemma QZ.coe_eq_iff (a b : ℝ) : ((a : QZ) = (b : QZ)) ↔ ∃ m : ℤ, (m : ℝ) = a - b := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp

/-- Equality in `QZ` of rationals with common denominator `n ≠ 0` is congruence mod `n`. -/
lemma QZ.coe_div_eq_iff {a b : ℤ} {n : ℕ} (hn : n ≠ 0) :
    (((a : ℝ) / n : ℝ) : QZ) = (((b : ℝ) / n : ℝ) : QZ) ↔ (a : ZMod n) = (b : ZMod n) := by
  rw [QZ.coe_eq_iff]
  constructor
  · rintro ⟨m, hm⟩
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hR : (a : ℝ) - (b : ℝ) = (m : ℝ) * (n : ℝ) := by
      field_simp [hnR] at hm
      linarith
    have hZ : a - b = m * (n : ℤ) := by exact_mod_cast hR
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
    exact ⟨-m, by linarith⟩
  · intro h
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at h
    obtain ⟨t, ht⟩ := h
    refine ⟨-t, ?_⟩
    have hZ : a - b = (-t) * (n : ℤ) := by
      have : (b : ℤ) - a = (n : ℤ) * t := ht
      linarith
    have hR : (a : ℝ) - (b : ℝ) = ((-t : ℤ) : ℝ) * (n : ℝ) := by exact_mod_cast hZ
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp [hnR]
    linarith

/-- The pol` of `cyclicForm p k u` is `2 u x y / p^k`. -/
lemma polar_cyclicForm (p k : ℕ) (hp : p.Prime) (u : ℤ) (x y : ZMod (p ^ k)) :
    polar (cyclicForm p k u) x y =
      (((2 * u * (x.val : ℤ) * (y.val : ℤ) : ℤ) : ℝ) / ((p : ℝ) ^ k) : QZ) := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hn : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  have hnR : ((p : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by exact_mod_cast hp.ne_zero)
  -- representative bookkeeping
  have hS0 : (x + y).val = (x.val + y.val) % (p ^ k) := ZMod.val_add x y
  have hdm : (p ^ k) * ((x.val + y.val) / (p ^ k)) + (x.val + y.val) % (p ^ k) = x.val + y.val :=
    Nat.div_add_mod (x.val + y.val) (p ^ k)
  have hS : ((x + y).val : ℤ) = (x.val : ℤ) + (y.val : ℤ)
      - ((x.val + y.val) / (p ^ k) : ℕ) * (p ^ k : ℤ) := by
    have hval : (x + y).val + (p ^ k) * ((x.val + y.val) / (p ^ k)) = x.val + y.val := by
      rw [hS0, add_comm]; exact hdm
    have hvalZ : ((x + y).val : ℤ) + (p ^ k : ℤ) * (((x.val + y.val) / (p ^ k) : ℕ) : ℤ)
        = (x.val : ℤ) + (y.val : ℤ) := by
      exact_mod_cast hval
    linarith
  -- reduce to the integer identity
  have h1 : polar (cyclicForm p k u) x y =
      (((((u * ((x + y).val : ℤ) ^ 2 : ℤ) : ℝ) / ((p : ℝ) ^ k))
        - (((u * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / ((p : ℝ) ^ k))
        - (((u * (y.val : ℤ) ^ 2 : ℤ) : ℝ) / ((p : ℝ) ^ k))) : QZ) := by
    simp only [polar, cyclicForm]
    rw [← AddCircle.coe_sub, ← AddCircle.coe_sub]
  rw [h1, QZ.coe_eq_iff]
  refine ⟨u * (-((x.val + y.val) / (p ^ k) : ℕ) : ℤ) * (((x + y).val : ℤ) + (x.val : ℤ) + (y.val : ℤ)), ?_⟩
  have hX : ((x.val : ℤ) : ℝ) = (x.val : ℝ) := by push_cast; rfl
  have key : (u : ℤ) * ((x + y).val : ℤ) ^ 2 - u * (x.val : ℤ) ^ 2 - u * (y.val : ℤ) ^ 2
      = 2 * u * (x.val : ℤ) * (y.val : ℤ)
        + (p ^ k : ℤ) * (u * (-((x.val + y.val) / (p ^ k) : ℕ) : ℤ)
            * (((x + y).val : ℤ) + (x.val : ℤ) + (y.val : ℤ))) := by
    rw [hS]; ring
  have keyR : (u : ℝ) * (((x + y).val : ℤ) : ℝ) ^ 2 - u * ((x.val : ℤ) : ℝ) ^ 2
      - u * ((y.val : ℤ) : ℝ) ^ 2
      = 2 * u * ((x.val : ℤ) : ℝ) * ((y.val : ℤ) : ℝ)
        + ((p : ℝ) ^ k) * ((u * (-((x.val + y.val) / (p ^ k) : ℕ) : ℤ)
            * (((x + y).val : ℤ) + (x.val : ℤ) + (y.val : ℤ)) : ℤ) : ℝ) := by
    exact_mod_cast key
  have e1 : (((u * ((x + y).val : ℤ) ^ 2 : ℤ) : ℝ)) = (u : ℝ) * (((x + y).val : ℕ) : ℝ) ^ 2 := by
    push_cast; ring
  have e2 : (((u * (x.val : ℤ) ^ 2 : ℤ) : ℝ)) = (u : ℝ) * ((x.val : ℕ) : ℝ) ^ 2 := by
    push_cast; ring
  have e3 : (((u * (y.val : ℤ) ^ 2 : ℤ) : ℝ)) = (u : ℝ) * ((y.val : ℕ) : ℝ) ^ 2 := by
    push_cast; ring
  have e4 : (((2 * u * (x.val : ℤ) * (y.val : ℤ) : ℤ) : ℝ))
      = 2 * (u : ℝ) * ((x.val : ℕ) : ℝ) * ((y.val : ℕ) : ℝ) := by
    push_cast; ring
  rw [e1, e2, e3, e4]
  have keyR' : (u : ℝ) * (((x + y).val : ℕ) : ℝ) ^ 2 - (u : ℝ) * ((x.val : ℕ) : ℝ) ^ 2
      - (u : ℝ) * ((y.val : ℕ) : ℝ) ^ 2
      = 2 * (u : ℝ) * ((x.val : ℕ) : ℝ) * ((y.val : ℕ) : ℝ)
        + ((p : ℝ) ^ k) * (u * (-((x.val + y.val) / (p ^ k) : ℕ) : ℤ)
            * (((x + y).val : ℤ) + (x.val : ℤ) + (y.val : ℤ)) : ℝ) := by
    exact_mod_cast key
  field_simp
  simp only [Int.cast_mul, Int.cast_neg, Int.cast_add, Int.cast_sub, Int.cast_pow,
    Int.cast_ofNat, Int.cast_natCast, Nat.cast_add, Nat.cast_mul] at keyR' ⊢
  linarith [keyR']

/-- `cyclicForm p k u` is a quadratic form (for `p` prime). -/
lemma isQuadraticForm_cyclicForm (p k : ℕ) (hp : p.Prime) (u : ℤ) :
    IsQuadraticForm (cyclicForm p k u) := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hn : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact cyclicForm_zero p k u
  · intro x
    simp only [cyclicForm]
    rw [← Nat.cast_pow, ← Nat.cast_pow, QZ.coe_div_eq_iff hn]
    have hneg : (((-x).val : ℕ) : ZMod (p ^ k)) = -(((x.val : ℕ)) : ZMod (p ^ k)) := by
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    push_cast
    rw [hneg]
    ring
  · intro x y z
    rw [polar_cyclicForm p k hp u (x + y) z, polar_cyclicForm p k hp u x z,
      polar_cyclicForm p k hp u y z]
    simp only [← Nat.cast_pow]
    rw [← AddCircle.coe_add]
    have hR : (((2 * u * (x.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ)
        + (((2 * u * (y.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ)))
        = (((2 * u * (x.val : ℤ) * (z.val : ℤ) + 2 * u * (y.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ)
            / ((p ^ k : ℕ) : ℝ)) := by
      push_cast; ring
    rw [hR, QZ.coe_div_eq_iff hn]
    push_cast
    have hsum : ((((x + y).val : ℕ)) : ZMod (p ^ k)) = (((x.val : ℕ)) : ZMod (p ^ k))
        + (((y.val : ℕ)) : ZMod (p ^ k)) := by
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hsum]
    ring
  · intro x y z
    rw [polar_cyclicForm p k hp u x (y + z), polar_cyclicForm p k hp u x y,
      polar_cyclicForm p k hp u x z]
    simp only [← Nat.cast_pow]
    rw [← AddCircle.coe_add]
    have hR : (((2 * u * (x.val : ℤ) * (y.val : ℤ) : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ)
        + (((2 * u * (x.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ)))
        = (((2 * u * (x.val : ℤ) * (y.val : ℤ) + 2 * u * (x.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ)
            / ((p ^ k : ℕ) : ℝ)) := by
      push_cast; ring
    rw [hR, QZ.coe_div_eq_iff hn]
    push_cast
    have hsum : ((((y + z).val : ℕ)) : ZMod (p ^ k)) = (((y.val : ℕ)) : ZMod (p ^ k))
        + (((z.val : ℕ)) : ZMod (p ^ k)) := by
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hsum]
    ring

/-- `cyclicForm p k u` is non-degenerate for `p` odd prime, `p ∤ u` and `k > 0`. -/
lemma isNonDegenerate_cyclicForm (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (u : ℤ)
    (hu : ¬ (p : ℤ) ∣ u) (hk : 0 < k) :
    IsNonDegenerate (cyclicForm p k u) := by
  intro x hx
  have hn : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  haveI : NeZero (p ^ k) := ⟨hn⟩
  -- test against `y = 1`
  have h1 := hx 1
  rw [polar_cyclicForm p k hp u x 1] at h1
  have hn1 : p ^ k ≠ 1 := by
    have : 1 < p ^ k := Nat.one_lt_pow (by omega) hp.one_lt
    omega
  rw [ZMod.val_one'' hn1] at h1
  simp only [Nat.cast_one, mul_one] at h1
  have h0 : ((((0 : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ)) : QZ) = 0 := by simp
  rw [← Nat.cast_pow] at h1
  rw [← h0] at h1
  have h2eq : (((2 * u * (x.val : ℤ) : ℤ) : ZMod (p ^ k))) = 0 := by
    simpa using (QZ.coe_div_eq_iff hn).mp h1
  -- `p ∤ 2u`
  have hpdvd : ¬ (p : ℤ) ∣ (2 * u) := by
    intro hd
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hd with h2' | h3'
    · have : p ∣ 2 := by exact_mod_cast h2'
      have hle := Nat.le_of_dvd (by norm_num) this
      have := hp.two_le
      exact hp2 (by omega)
    · exact hu h3'
  -- `IsCoprime (p^k) (2u)`
  have hnot : ¬ p ∣ (2 * u).natAbs := by
    intro hd
    apply hpdvd
    have hd' : (p : ℤ).natAbs ∣ (2 * u).natAbs := by simpa using hd
    exact Int.natAbs_dvd_natAbs.mp hd'
  have hcop1 : IsCoprime (p : ℤ) (2 * u) := by
    have h0' : IsCoprime (p : ℤ) (((2 * u).natAbs : ℕ) : ℤ) := by
      rw [Nat.isCoprime_iff_coprime]
      exact hp.coprime_iff_not_dvd.mpr hnot
    rcases Int.natAbs_eq (2 * u) with h | h
    · rwa [h]
    · rw [h]; exact h0'.neg_right
  have hcop2 : IsCoprime ((p ^ k : ℕ) : ℤ) (2 * u) := by
    have hcast : ((p ^ k : ℕ) : ℤ) = (p : ℤ) ^ k := by push_cast; ring
    rw [hcast]
    exact hcop1.pow_left
  have hunit : IsUnit (((2 * u : ℤ)) : ZMod (p ^ k)) :=
    (ZMod.coe_int_isUnit_iff_isCoprime (2 * u) (p ^ k)).mpr hcop2
  -- multiply by the inverse of the unit
  have h3 : (((2 * u : ℤ)) : ZMod (p ^ k)) * ((x.val : ℕ) : ZMod (p ^ k)) = 0 := by
    rw [← h2eq]
    push_cast
    ring
  have h4 : ((x.val : ℕ) : ZMod (p ^ k)) = 0 := (IsUnit.mul_right_eq_zero hunit).mp h3
  have hx0 : x = 0 := by
    rw [← ZMod.natCast_zmod_val x, h4]
  exact hx0




/-! ## WP3b (continued): Gauss sums of the cyclic forms -/

section CyclicGaussSum

/-- `cexp` of a rational `a/N` is the standard additive character `ZMod N → ℂ`. -/
lemma cexp_div_eq_stdAddChar {N : ℕ} [NeZero N] (a : ℤ) :
    cexp (((a : ℝ) / (N : ℝ) : ℝ) : QZ) = ZMod.stdAddChar (a : ZMod N) := by
  rw [ZMod.stdAddChar_coe, cexp, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1
  push_cast
  field_simp

lemma cexp_cyclicForm (p k : ℕ) [NeZero (p ^ k)] (u : ℤ) (x : ZMod (p ^ k)) :
    cexp (cyclicForm p k u x) = ZMod.stdAddChar ((u : ZMod (p ^ k)) * x ^ 2) := by
  rw [cyclicForm]
  simp only [← Nat.cast_pow]
  rw [cexp_div_eq_stdAddChar]
  congr 1
  push_cast
  rw [ZMod.natCast_zmod_val]

lemma gaussSum_cyclicForm (p k : ℕ) [NeZero (p ^ k)] (u : ℤ) :
    gaussSum (cyclicForm p k u) =
      ∑ x : ZMod (p ^ k), ZMod.stdAddChar ((u : ZMod (p ^ k)) * x ^ 2) := by
  simp only [gaussSum, cexp_cyclicForm]


lemma zeta8_sq : zeta8 ^ 2 = Complex.I := by
  rw [zeta8_pow_eq_exp]
  have h : ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 8) = Real.pi / 2 * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_div_two_mul_I]


/-- Two forms are isometric if an additive equivalence identifies them. -/
def Isometric {A B : Type*} [AddCommGroup A] [AddCommGroup B] (q : A → QZ) (q' : B → QZ) : Prop :=
  ∃ e : A ≃+ B, ∀ x, q' (e x) = q x

/-- A Lagrangian subgroup: totally isotropic and maximal. -/
def IsLagrangian {A : Type*} [AddCommGroup A] (q : A → QZ) (L : AddSubgroup A) : Prop :=
  (∀ x ∈ L, q x = 0) ∧ (∀ x ∈ L, ∀ y ∈ L, polar q x y = 0) ∧
    (∀ x : A, (∀ y ∈ L, polar q x y = 0) → x ∈ L)

lemma QZ.coe_div_two_pow_eq_iff {K : ℕ} {a b : ℤ} :
    ((((a : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) = ((((b : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) ↔
      (a : ZMod (2 ^ K)) = (b : ZMod (2 ^ K)) := by
  have hcast : ((2 : ℝ) ^ K) = ((2 ^ K : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  exact QZ.coe_div_eq_iff (pow_ne_zero K (by norm_num))

lemma QZ.coe_div_pow_eq_iff' {p K : ℕ} (hp : p ≠ 0) {a b : ℤ} :
    ((((a : ℝ) / ((p : ℝ) ^ K)) : ℝ) : QZ) = ((((b : ℝ) / ((p : ℝ) ^ K)) : ℝ) : QZ) ↔
      (a : ZMod (p ^ K)) = (b : ZMod (p ^ K)) := by
  have hcast : ((p : ℝ) ^ K) = ((p ^ K : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  exact QZ.coe_div_eq_iff (pow_ne_zero K hp)

lemma QZ.coe_div_add_pow (p K : ℕ) (A B : ℤ) :
    ((((A : ℝ) / ((p : ℝ) ^ K)) : ℝ) : QZ) + ((((B : ℝ) / ((p : ℝ) ^ K)) : ℝ) : QZ) =
      ((((A + B : ℤ) : ℝ) / ((p : ℝ) ^ K)) : ℝ) := by
  rw [← AddCircle.coe_add]
  congr 1
  push_cast
  ring

lemma QZ.coe_div_two_pow_shift {K M : ℕ} (h : K ≤ M) (A : ℤ) :
    ((((A : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) =
      (((((((2 ^ (M - K) : ℕ) : ℤ) * A : ℤ) : ℝ)) / ((2 : ℝ) ^ M)) : QZ) := by
  congr 1
  have hM : ((2 : ℝ) ^ M) = ((2 : ℝ) ^ K) * ((2 : ℝ) ^ (M - K)) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hM]
  have hK : ((2 : ℝ) ^ K) ≠ 0 := pow_ne_zero K (by norm_num)
  have hMK : ((2 : ℝ) ^ (M - K)) ≠ 0 := pow_ne_zero (M - K) (by norm_num)
  push_cast
  field_simp [hK, hMK]


def e311 : (ZMod 3 × ZMod 3) →+ (ZMod 3 × ZMod 3) where
  toFun p := (p.1 + p.2, p.1 - p.2)
  map_zero' := by decide
  map_add' := by
    intro p q
    apply Prod.ext <;> dsimp <;> ring

theorem O311_sq_iso_O312_sq :
    Isometric (orth (cyclicForm 3 1 1) (cyclicForm 3 1 1))
      (orth (cyclicForm 3 1 2) (cyclicForm 3 1 2)) := by
  let qL : ZMod 3 × ZMod 3 → QZ :=
    fun p => cyclicForm 3 1 1 p.1 + cyclicForm 3 1 1 p.2
  let qR : ZMod 3 × ZMod 3 → QZ :=
    fun p => cyclicForm 3 1 2 p.1 + cyclicForm 3 1 2 p.2
  change Isometric qL qR
  refine ⟨AddEquiv.ofBijective e311 (by decide), ?_⟩
  intro v
  change qR (e311 v) = qL v
  dsimp [qR, qL, e311]
  unfold cyclicForm
  rw [QZ.coe_div_add_pow 3 1, QZ.coe_div_add_pow 3 1]
  rw [QZ.coe_div_pow_eq_iff' (by norm_num : (3 : ℕ) ≠ 0)]
  decide +revert


section CyclicOddPackaging

lemma isFiniteMetricGroup_cyclicForm_odd (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (u : ℤ) (hu : ¬ (p : ℤ) ∣ u) (hk : 0 < k) :
    IsFiniteMetricGroup (cyclicForm p k u) :=
  ⟨isQuadraticForm_cyclicForm p k hp u, isNonDegenerate_cyclicForm p k hp hp2 u hu hk⟩

end CyclicOddPackaging

/-! ### Isometric equivalence relation and basic functoriality -/

section IsometricAPI

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

lemma isometric_refl (q : A → QZ) : Isometric q q :=
  ⟨AddEquiv.refl A, fun _ => rfl⟩

lemma isometric_symm {q : A → QZ} {q' : B → QZ} (h : Isometric q q') : Isometric q' q := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun y => ?_⟩
  have h1 := he (e.symm y)
  rw [e.apply_symm_apply] at h1
  exact h1.symm

lemma isometric_trans {q : A → QZ} {q' : B → QZ} {q'' : C → QZ}
    (h : Isometric q q') (h' : Isometric q' q'') : Isometric q q'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  refine ⟨e.trans f, fun x => ?_⟩
  rw [AddEquiv.trans_apply, hf, he]

lemma isometric_orth_comm (q₁ : A → QZ) (q₂ : B → QZ) :
    Isometric (orth q₁ q₂) (orth q₂ q₁) := by
  refine ⟨AddEquiv.prodComm, fun p => ?_⟩
  simp [orth, add_comm]

end IsometricAPI


/-! ## §3 The matrix model of an even lattice and its discriminant form -/

/-- Even Gram data: a symmetric integer matrix with even diagonal and nonzero determinant. -/
structure EvenGram (n : ℕ) where
  G : Matrix (Fin n) (Fin n) ℤ
  isSymm : G.IsSymm
  even_diag : ∀ i, Even (G i i)
  det_ne_zero : G.det ≠ 0

/-- `v : Fin n → ℤ` viewed as a rational vector. -/
def zq {n : ℕ} (v : Fin n → ℤ) : Fin n → ℚ := fun i => (v i : ℚ)

@[simp] lemma zq_apply {n : ℕ} (v : Fin n → ℤ) (i : Fin n) : zq v i = (v i : ℚ) := rfl
@[simp] lemma zq_add {n : ℕ} (v w : Fin n → ℤ) : zq (v + w) = zq v + zq w := by
  ext i; simp [zq]
@[simp] lemma zq_neg {n : ℕ} (v : Fin n → ℤ) : zq (-v) = -zq v := by
  ext i; simp [zq]
@[simp] lemma zq_zero {n : ℕ} : zq (0 : Fin n → ℤ) = 0 := by
  ext i; simp [zq]

lemma zq_injective {n : ℕ} : Function.Injective (@zq n) := by
  intro v w h
  ext i
  have h' := congrFun h i
  simp only [zq_apply] at h'
  exact_mod_cast h'

section Combinatorics

/-- For a symmetric pairing on `Fin n × Fin n`, the double sum is the diagonal sum plus
twice the sum over `i < j`. -/
lemma sum_offdiag_eq_two_mul {n : ℕ} (f : Fin n → Fin n → ℤ) (hf : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) =
      (∑ i, f i i) + 2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j := by
  have hsplit : ∀ i : Fin n, (∑ j, f i j)
      = f i i + (∑ j ∈ Finset.univ.filter (fun j => i < j), f i j)
            + (∑ j ∈ Finset.univ.filter (fun j => j < i), f i j) := by
    intro i
    have h1 : (∑ j, f i j) = f i i + ∑ j ∈ Finset.univ.erase i, f i j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have herase : Finset.univ.erase i
        = (Finset.univ.filter (fun j => i < j)) ∪ (Finset.univ.filter (fun j => j < i)) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_union,
        Finset.mem_filter]
      constructor
      · intro h
        rcases lt_or_gt_of_ne h with h' | h'
        · exact Or.inr h'
        · exact Or.inl h'
      · rintro (h | h)
        · exact ne_of_gt h
        · exact ne_of_lt h
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n => i < j))
        (Finset.univ.filter (fun j : Fin n => j < i)) := by
      rw [Finset.disjoint_left]
      intro j hj hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
      exact lt_asymm hj hj'
    rw [h1, herase, Finset.sum_union hdisj]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hsplit i)]
  simp only [Finset.sum_add_distrib]
  have hswap : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => j < i), f i j)
      = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by
      split_ifs with h
      · exact hf i j
      · rfl))
  rw [hswap]
  ring

/-- Expansion of `v ⬝ (A w)` as a double sum. -/
lemma dotProduct_mulVec_eq_sum {n : ℕ} (v : Fin n → ℚ) (A : Matrix (Fin n) (Fin n) ℚ)
    (w : Fin n → ℚ) :
    dotProduct v (A.mulVec w) = ∑ i, ∑ j, v i * (A i j * w j) := by
  simp [dotProduct, mulVec, Finset.mul_sum]

/-- A symmetric integer matrix with even diagonal is even: `uᵀ G u` is even for all
`u : Fin n → ℤ`. -/
lemma even_dotProduct_mulVec {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (hG : G.IsSymm)
    (he : ∀ i, Even (G i i)) (u : Fin n → ℤ) : Even (dotProduct u (G.mulVec u)) := by
  have h1 : dotProduct u (G.mulVec u) = ∑ i, ∑ j, u i * (G i j * u j) := by
    simp [dotProduct, mulVec, Finset.mul_sum]
  rw [h1]
  have hf : ∀ i j : Fin n, u i * (G i j * u j) = u j * (G j i * u i) := by
    intro i j
    rw [hG.apply j i]
    ring
  have h2 := sum_offdiag_eq_two_mul (fun i j => u i * (G i j * u j)) hf
  rw [h2]
  have hdiag : Even (∑ i, u i * (G i i * u i)) := by
    apply Finset.even_sum
    intro i _
    obtain ⟨k, hk⟩ := he i
    exact ⟨k * u i * u i, by rw [hk]; ring⟩
  obtain ⟨m, hm⟩ := hdiag
  exact ⟨m + ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), u i * (G i j * u j), by rw [hm]; ring⟩

end Combinatorics

namespace EvenGram

variable {n : ℕ} (D : EvenGram n)

/-- The Gram matrix, viewed over `ℚ`. -/
def Gq : Matrix (Fin n) (Fin n) ℚ := D.G.map (Int.cast : ℤ → ℚ)

/-- The inverse of the Gram matrix over `ℚ`. -/
noncomputable def Ginv : Matrix (Fin n) (Fin n) ℚ := D.Gq⁻¹

@[simp] lemma Gq_apply (i j : Fin n) : D.Gq i j = (D.G i j : ℚ) := rfl

lemma Gq_transpose : D.Gqᵀ = D.Gq := by
  ext i j
  simp [Gq, D.isSymm.apply j i]

lemma Gq_isSymm : D.Gq.IsSymm := D.Gq_transpose

lemma Gq_det_ne_zero : D.Gq.det ≠ 0 := by
  have h := RingHom.map_det (Int.castRingHom ℚ) D.G
  have h2 : (Int.castRingHom ℚ).mapMatrix D.G = D.Gq := by
    ext i j; rfl
  rw [h2] at h
  rw [← h]
  exact (map_ne_zero_iff (Int.castRingHom ℚ) Int.cast_injective).mpr D.det_ne_zero

lemma Ginv_mul_Gq : D.Ginv * D.Gq = 1 := by
  rw [Ginv, Matrix.nonsing_inv_mul]
  exact isUnit_iff_ne_zero.mpr D.Gq_det_ne_zero

lemma Gq_mul_Ginv : D.Gq * D.Ginv = 1 := by
  rw [Ginv, Matrix.mul_nonsing_inv]
  exact isUnit_iff_ne_zero.mpr D.Gq_det_ne_zero

lemma Ginv_transpose : D.Ginvᵀ = D.Ginv := by
  rw [Ginv, Matrix.transpose_nonsing_inv, D.Gq_transpose]

lemma Ginv_isSymm : D.Ginv.IsSymm := D.Ginv_transpose

/-- The sublattice map `u ↦ G u` on dual coordinates. -/
def Gmul (u : Fin n → ℤ) : Fin n → ℤ := D.G.mulVec u

/-- The discriminant pairing `b(v,w) = vᵀ G⁻¹ w` in dual coordinates. -/
noncomputable def bform (v w : Fin n → ℤ) : ℚ :=
  dotProduct (zq v) (D.Ginv.mulVec (zq w))

/-- The discriminant quadratic form `q(v) = ½ vᵀ G⁻¹ v` in dual coordinates. -/
noncomputable def qform (v : Fin n → ℤ) : ℚ := (1 / 2) * D.bform v v

lemma bform_eq_sum (v w : Fin n → ℤ) :
    D.bform v w = ∑ i, ∑ j, (v i : ℚ) * (D.Ginv i j * (w j : ℚ)) := by
  rw [bform]
  exact dotProduct_mulVec_eq_sum _ _ _

lemma bform_comm (v w : Fin n → ℤ) : D.bform v w = D.bform w v := by
  rw [D.bform_eq_sum, D.bform_eq_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
    rw [D.Ginv_isSymm.apply i j]; ring))

lemma bform_add_left (v v' w : Fin n → ℤ) :
    D.bform (v + v') w = D.bform v w + D.bform v' w := by
  simp only [bform, zq_add, add_dotProduct]

lemma bform_add_right (v w w' : Fin n → ℤ) :
    D.bform v (w + w') = D.bform v w + D.bform v w' := by
  simp only [bform, zq_add, mulVec_add, dotProduct_add]

lemma bform_neg_left (v w : Fin n → ℤ) : D.bform (-v) w = -D.bform v w := by
  simp only [bform, zq_neg, neg_dotProduct]

lemma bform_neg_right (v w : Fin n → ℤ) : D.bform v (-w) = -D.bform v w := by
  simp only [bform, zq_neg, mulVec_neg, dotProduct_neg]

lemma bform_zero_left (w : Fin n → ℤ) : D.bform 0 w = 0 := by
  simp [bform]

lemma bform_zero_right (v : Fin n → ℤ) : D.bform v 0 = 0 := by
  simp [bform]

lemma qform_add (v w : Fin n → ℤ) :
    D.qform (v + w) = D.qform v + D.qform w + D.bform v w := by
  have h1 : D.bform (v + w) (v + w)
      = D.bform v v + D.bform v w + D.bform w v + D.bform w w := by
    rw [D.bform_add_left, D.bform_add_right, D.bform_add_right]
    ring
  have h2 : D.bform v w = D.bform w v := D.bform_comm v w
  simp only [qform, h1, h2]
  ring

lemma qform_neg (v : Fin n → ℤ) : D.qform (-v) = D.qform v := by
  simp only [qform, D.bform_neg_left, D.bform_neg_right]
  ring

/-- `G u`, seen in `ℚⁿ`, is `Gq` applied to `u`. -/
lemma zq_Gmul (u : Fin n → ℤ) : zq (D.Gmul u) = D.Gq.mulVec (zq u) := by
  ext i
  simp only [zq_apply, Gmul, Gq, mulVec, Matrix.map_apply, dotProduct]
  push_cast
  rfl

lemma Ginv_mulVec_zq_Gmul (u : Fin n → ℤ) : D.Ginv.mulVec (zq (D.Gmul u)) = zq u := by
  rw [D.zq_Gmul, ← Matrix.mulVecLin_apply, ← Matrix.mulVecLin_apply,
    ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, D.Ginv_mul_Gq]
  simp

/-- The pairing of an integral dual vector with `G u` is an integer. -/
lemma bform_Gmul_int (v u : Fin n → ℤ) : ∃ k : ℤ, D.bform v (D.Gmul u) = k := by
  refine ⟨v ⬝ᵥ u, ?_⟩
  rw [bform, D.Ginv_mulVec_zq_Gmul]
  simp [dotProduct, zq]

/-- `q(G u) = ½ uᵀ G u` is an integer because the Gram matrix `G` is even. -/
lemma qform_Gmul_int (u : Fin n → ℤ) : ∃ k : ℤ, D.qform (D.Gmul u) = k := by
  obtain ⟨k, hk⟩ := even_dotProduct_mulVec D.G D.isSymm D.even_diag u
  refine ⟨k, ?_⟩
  have h1 : D.bform (D.Gmul u) (D.Gmul u) = ((u ⬝ᵥ D.G.mulVec u : ℤ) : ℚ) := by
    rw [bform, D.Ginv_mulVec_zq_Gmul]
    simp only [dotProduct, zq_apply]
    push_cast
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [qform, h1, hk]
  push_cast
  ring

lemma bform_single (v : Fin n → ℤ) (j : Fin n) :
    D.bform v (Pi.single j (1 : ℤ)) = ∑ i, (v i : ℚ) * D.Ginv i j := by
  rw [D.bform_eq_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk]
    simp
  · intro hj
    exact absurd (Finset.mem_univ j) hj

lemma Ginv_mulVec_apply (v : Fin n → ℤ) (j : Fin n) :
    (D.Ginv.mulVec (zq v)) j = D.bform v (Pi.single j (1 : ℤ)) := by
  rw [D.bform_single]
  simp only [mulVec, dotProduct, zq_apply]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [D.Ginv_isSymm.apply j i]; ring)

end EvenGram

/-! ### The discriminant group `A_L = ℤⁿ/Gℤⁿ` and the discriminant form -/

/-- The subgroup `G ℤⁿ ⊆ ℤⁿ` in dual coordinates (the image of the Gram matrix). -/
def discRel {n : ℕ} (D : EvenGram n) : AddSubgroup (Fin n → ℤ) :=
  (LinearMap.range (Matrix.mulVecLin D.G)).toAddSubgroup

lemma mem_discRel_iff {n : ℕ} (D : EvenGram n) (v : Fin n → ℤ) :
    v ∈ discRel D ↔ ∃ u : Fin n → ℤ, D.G.mulVec u = v := by
  simp only [discRel, Submodule.mem_toAddSubgroup, LinearMap.mem_range, Matrix.mulVecLin_apply]

/-- The discriminant group `A_L = L^∨/L`, in dual coordinates `ℤⁿ/Gℤⁿ`. -/
abbrev discGroup {n : ℕ} (D : EvenGram n) : Type := (Fin n → ℤ) ⧸ discRel D

/-- The discriminant quadratic form `q(v) = ½ vᵀ G⁻¹ v mod ℤ` in dual coordinates. -/
noncomputable def discFormQ {n : ℕ} (D : EvenGram n) (v : Fin n → ℤ) : QZ :=
  (((D.qform v : ℚ) : ℝ) : QZ)

lemma discFormQ_add_gmul {n : ℕ} (D : EvenGram n) (v u : Fin n → ℤ) :
    discFormQ D (v + D.Gmul u) = discFormQ D v := by
  obtain ⟨k1, hk1⟩ := D.qform_Gmul_int u
  obtain ⟨k2, hk2⟩ := D.bform_Gmul_int v u
  have hq : D.qform (v + D.Gmul u) = D.qform v + ((k1 + k2 : ℤ) : ℚ) := by
    rw [D.qform_add, hk1, hk2]
    push_cast
    ring
  rw [discFormQ, discFormQ, hq]
  rw [QZ.coe_eq_iff]
  refine ⟨k1 + k2, ?_⟩
  push_cast
  ring

lemma discFormQ_eq_of_mem_discRel {n : ℕ} (D : EvenGram n) {v w : Fin n → ℤ}
    (h : -v + w ∈ discRel D) : discFormQ D v = discFormQ D w := by
  obtain ⟨u, hu⟩ := (mem_discRel_iff D _).mp h
  have hw : w = v + D.Gmul u := by
    rw [EvenGram.Gmul, hu]
    abel
  rw [hw, discFormQ_add_gmul]

/-- The discriminant quadratic form on `A_L = ℤⁿ/Gℤⁿ` (well defined by
`discFormQ_eq_of_mem_discRel`). -/
noncomputable def discForm {n : ℕ} (D : EvenGram n) : discGroup D → QZ :=
  Quotient.lift (discFormQ D)
    (fun _v _w hvw => discFormQ_eq_of_mem_discRel D (QuotientAddGroup.leftRel_apply.mp hvw))

@[simp] lemma discForm_mk {n : ℕ} (D : EvenGram n) (v : Fin n → ℤ) :
    discForm D (QuotientAddGroup.mk v) = discFormQ D v := rfl

lemma discForm_apply {n : ℕ} (D : EvenGram n) (v : Fin n → ℤ) :
    discForm D (QuotientAddGroup.mk v) = (((D.qform v : ℚ) : ℝ) : QZ) := rfl

/-! ### The discriminant form is a finite metric group -/

lemma polar_discForm_mk {n : ℕ} (D : EvenGram n) (v w : Fin n → ℤ) :
    polar (discForm D) (QuotientAddGroup.mk v) (QuotientAddGroup.mk w)
      = (((D.bform v w : ℚ) : ℝ) : QZ) := by
  rw [polar, ← QuotientAddGroup.mk_add, discForm_mk, discForm_mk, discForm_mk]
  simp only [discFormQ]
  rw [D.qform_add]
  have h1 : (((D.qform v + D.qform w + D.bform v w : ℚ) : ℝ) : QZ)
      = (((D.qform v : ℚ) : ℝ) : QZ) + (((D.qform w : ℚ) : ℝ) : QZ)
        + (((D.bform v w : ℚ) : ℝ) : QZ) := by
    push_cast
    rw [AddCircle.coe_add, AddCircle.coe_add]
  rw [h1]
  abel

theorem isQuadraticForm_discForm {n : ℕ} (D : EvenGram n) : IsQuadraticForm (discForm D) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← QuotientAddGroup.mk_zero (discRel D), discForm_mk]
    simp [discFormQ, EvenGram.qform, EvenGram.bform]
  · intro x
    induction x using QuotientAddGroup.induction_on with
    | H v =>
      rw [← QuotientAddGroup.mk_neg, discForm_mk, discForm_mk]
      simp only [discFormQ]
      rw [D.qform_neg]
  · intro x y z
    induction x using QuotientAddGroup.induction_on with
    | H v =>
      induction y using QuotientAddGroup.induction_on with
      | H v' =>
        induction z using QuotientAddGroup.induction_on with
        | H w =>
          rw [← QuotientAddGroup.mk_add, polar_discForm_mk, polar_discForm_mk,
            polar_discForm_mk, D.bform_add_left]
          push_cast
          rw [AddCircle.coe_add]
  · intro x y z
    induction x using QuotientAddGroup.induction_on with
    | H v =>
      induction y using QuotientAddGroup.induction_on with
      | H v' =>
        induction z using QuotientAddGroup.induction_on with
        | H w =>
          rw [← QuotientAddGroup.mk_add, polar_discForm_mk, polar_discForm_mk,
            polar_discForm_mk, D.bform_add_right]
          push_cast
          rw [AddCircle.coe_add]

theorem isNonDegenerate_discForm {n : ℕ} (D : EvenGram n) : IsNonDegenerate (discForm D) := by
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H v =>
    have hint : ∀ w : Fin n → ℤ, ∃ k : ℤ, D.bform v w = k := by
      intro w
      have h0 := hx (QuotientAddGroup.mk w)
      rw [polar_discForm_mk] at h0
      have h0' : (((D.bform v w : ℚ) : ℝ) : QZ) = ((0 : ℝ) : QZ) := by simpa using h0
      rw [QZ.coe_eq_iff] at h0'
      obtain ⟨m, hm⟩ := h0'
      refine ⟨m, ?_⟩
      have hm' : (m : ℝ) = ((D.bform v w : ℚ) : ℝ) := by simpa using hm
      exact_mod_cast hm'.symm
    choose u hu using fun j : Fin n => hint (Pi.single j (1 : ℤ))
    have hzu : zq u = D.Ginv.mulVec (zq v) := by
      ext j
      rw [zq_apply, D.Ginv_mulVec_apply, hu j]
    have hv : zq v = D.Gq.mulVec (zq u) := by
      rw [hzu, Matrix.mulVec_mulVec, D.Gq_mul_Ginv, Matrix.one_mulVec]
    have hv' : zq v = zq (D.Gmul u) := by rw [hv, D.zq_Gmul]
    have hmem : v ∈ discRel D := by
      rw [mem_discRel_iff]
      exact ⟨u, (zq_injective hv').symm⟩
    exact (QuotientAddGroup.eq_zero_iff v).mpr hmem

theorem discForm_isFiniteMetricGroup {n : ℕ} (D : EvenGram n) :
    IsFiniteMetricGroup (discForm D) :=
  ⟨isQuadraticForm_discForm D, isNonDegenerate_discForm D⟩


/-! ### Cardinality of the discriminant group -/

lemma mulVecLin_injective {n : ℕ} (D : EvenGram n) : Function.Injective (Matrix.mulVecLin D.G) := by
  rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
  intro v hv
  have h1 : zq v = 0 := by
    have h3 := D.Ginv_mulVec_zq_Gmul v
    rw [EvenGram.Gmul, hv, zq_zero] at h3
    simpa using h3.symm
  exact zq_injective (by rw [h1, zq_zero])

lemma det_mulVecLin {n : ℕ} (D : EvenGram n) :
    LinearMap.det (Matrix.mulVecLin D.G) = D.G.det := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℤ (Fin n)) (Matrix.mulVecLin D.G)]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply]
  simp [Pi.basisFun_apply, Pi.basisFun_repr]

theorem card_discGroup {n : ℕ} (D : EvenGram n) : Nat.card (discGroup D) = D.G.det.natAbs := by
  let N : Submodule ℤ (Fin n → ℤ) := LinearMap.range (Matrix.mulVecLin D.G)
  have hinj : Function.Injective (Matrix.mulVecLin D.G) := mulVecLin_injective D
  let e : (Fin n → ℤ) ≃ₗ[ℤ] ↥N := LinearEquiv.ofInjective _ hinj
  have h := Submodule.natAbs_det_equiv N e
  have hcomp : N.subtype ∘ₗ AddMonoidHom.toIntLinearMap (e : (Fin n → ℤ) →+ ↥N) =
      Matrix.mulVecLin D.G := by
    ext x
    rfl
  rw [hcomp, det_mulVecLin D] at h
  exact h.symm

theorem finite_discGroup {n : ℕ} (D : EvenGram n) : Finite (discGroup D) := by
  let N : Submodule ℤ (Fin n → ℤ) := LinearMap.range (Matrix.mulVecLin D.G)
  have hinj : Function.Injective (Matrix.mulVecLin D.G) := mulVecLin_injective D
  let e : (Fin n → ℤ) ≃ₗ[ℤ] ↥N := LinearEquiv.ofInjective _ hinj
  have hrank : Module.finrank ℤ ↥N = Module.finrank ℤ (Fin n → ℤ) := e.finrank_eq.symm
  exact Submodule.finiteQuotientOfFreeOfRankEq N hrank

noncomputable instance instFintypeDiscGroup {n : ℕ} (D : EvenGram n) : Fintype (discGroup D) :=
  @Fintype.ofFinite _ (finite_discGroup D)

lemma card_discGroup_fintype {n : ℕ} (D : EvenGram n) :
    Fintype.card (discGroup D) = D.G.det.natAbs := by
  rw [← Nat.card_eq_fintype_card]
  exact card_discGroup D


end CyclicGaussSum
end WP3b
end GaussSum

/-! ## The cyclic forms on ℤ/3 and their Gauss-sum phases -/

section PaperA_Section5

/-! ## The counterexample pair for Theorem O1 -/

/-- The sum over `ZMod 3`. -/
lemma sum_zmod_three (f : ZMod 3 → ℂ) : ∑ x : ZMod 3, f x = f 0 + f 1 + f 2 := by
  have h0 : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)) := by decide
  have h1 : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) := by decide
  have huniv : (Finset.univ : Finset (ZMod 3)) = insert 0 (insert 1 {2}) := by decide
  rw [huniv, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_singleton]
  ring

/-- The sum over `ZMod 2`. -/
lemma sum_zmod_two (f : ZMod 2 → ℂ) : ∑ x : ZMod 2, f x = f 0 + f 1 := by
  have h0 : (0 : ZMod 2) ∉ ({1} : Finset (ZMod 2)) := by decide
  have huniv : (Finset.univ : Finset (ZMod 2)) = insert 0 {1} := by decide
  rw [huniv, Finset.sum_insert h0, Finset.sum_singleton]

/-- `exp(2πi/3) = -1/2 + (√3/2) i`. -/
lemma exp_two_pi_div_three :
    Complex.exp (2 * Real.pi * Complex.I / 3) = -(1 / 2) + (Real.sqrt 3 / 2) * Complex.I := by
  have h : 2 * (Real.pi : ℂ) * Complex.I / 3 = (((2 * Real.pi / 3 : ℝ)) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I]
  have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
  push_cast
  ring

/-- `exp(4πi/3) = -1/2 - (√3/2) i`. -/
lemma exp_four_pi_div_three :
    Complex.exp (4 * Real.pi * Complex.I / 3) = -(1 / 2) - (Real.sqrt 3 / 2) * Complex.I := by
  have h : 4 * (Real.pi : ℂ) * Complex.I / 3 = (((4 * Real.pi / 3 : ℝ)) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I]
  have hc : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
    norm_num
  have hs : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
  push_cast
  ring

lemma stdAddChar_three_one :
    ZMod.stdAddChar (1 : ZMod 3) = -(1 / 2) + (Real.sqrt 3 / 2) * Complex.I := by
  rw [show (1 : ZMod 3) = ((1 : ℤ) : ZMod 3) by norm_num,
    ZMod.stdAddChar_coe (N := 3) (j := 1)]
  push_cast
  have h : 2 * (Real.pi : ℂ) * Complex.I * 1 / 3 = 2 * Real.pi * Complex.I / 3 := by ring
  rw [h]
  exact exp_two_pi_div_three

lemma stdAddChar_three_two :
    ZMod.stdAddChar (2 : ZMod 3) = -(1 / 2) - (Real.sqrt 3 / 2) * Complex.I := by
  rw [show (2 : ZMod 3) = ((2 : ℤ) : ZMod 3) by norm_num,
    ZMod.stdAddChar_coe (N := 3) (j := 2)]
  push_cast
  have h : 2 * (Real.pi : ℂ) * Complex.I * 2 / 3 = 4 * Real.pi * Complex.I / 3 := by ring
  rw [h]
  exact exp_four_pi_div_three

/-- Gauss sum of the cyclic form `O(3,1,u)`: `1 + 2 exp(2πi u/3)`. -/
lemma gaussSum_cyclicForm_three (u : ℤ) :
    gaussSum (cyclicForm 3 1 u) = 1 + 2 * ZMod.stdAddChar (u : ZMod 3) := by
  haveI : NeZero (3 ^ 1) := ⟨by norm_num⟩
  rw [gaussSum_cyclicForm 3 1 u]
  change (∑ x : ZMod 3, ZMod.stdAddChar ((u : ZMod 3) * x ^ 2))
    = 1 + 2 * ZMod.stdAddChar (u : ZMod 3)
  rw [sum_zmod_three]
  have h0 : (u : ZMod 3) * (0 : ZMod 3) ^ 2 = 0 := by ring
  have h1 : (u : ZMod 3) * (1 : ZMod 3) ^ 2 = (u : ZMod 3) := by ring
  have h2 : (u : ZMod 3) * (2 : ZMod 3) ^ 2 = (u : ZMod 3) := by
    have hsq : (2 : ZMod 3) ^ 2 = 1 := by decide
    rw [hsq, mul_one]
  simp only [h0, h1, h2]
  have hz : ZMod.stdAddChar (0 : ZMod 3) = 1 := AddChar.map_zero_eq_one _
  rw [hz]
  ring

/-- `τ(O(3,1,1)) = i`. -/
lemma tau_cyclicForm_three_one : tau (cyclicForm 3 1 1) = Complex.I := by
  haveI : NeZero (3 ^ 1) := ⟨by norm_num⟩
  rw [tau, gaussSum_cyclicForm_three 1, ZMod.card]
  have h3 : ((3 ^ 1 : ℕ) : ℝ) = 3 := by norm_num
  rw [h3]
  simp only [Int.cast_one]
  rw [stdAddChar_three_one]
  have hs : (Real.sqrt 3 : ℂ) ≠ 0 := by
    have h : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    exact_mod_cast h.ne'
  rw [show (1 : ℂ) + 2 * (-(1 / 2) + (Real.sqrt 3 / 2) * Complex.I)
      = (Real.sqrt 3 : ℂ) * Complex.I by ring]
  field_simp

/-- `τ(O(3,1,2)) = -i`. -/
lemma tau_cyclicForm_three_two : tau (cyclicForm 3 1 2) = -Complex.I := by
  haveI : NeZero (3 ^ 1) := ⟨by norm_num⟩
  rw [tau, gaussSum_cyclicForm_three 2, ZMod.card]
  have h3 : ((3 ^ 1 : ℕ) : ℝ) = 3 := by norm_num
  rw [h3]
  simp only [Int.cast_ofNat]
  rw [stdAddChar_three_two]
  have hs : (Real.sqrt 3 : ℂ) ≠ 0 := by
    have h : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    exact_mod_cast h.ne'
  rw [show (1 : ℂ) + 2 * (-(1 / 2) - (Real.sqrt 3 / 2) * Complex.I)
      = -((Real.sqrt 3 : ℂ) * Complex.I) by ring]
  field_simp

lemma zeta8_pow_four : zeta8 ^ 4 = -1 := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, zeta8_sq]
  rw [pow_two, Complex.I_mul_I]

lemma zeta8_pow_six : zeta8 ^ 6 = -Complex.I := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, zeta8_sq]
  have hI : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, pow_two, Complex.I_mul_I]
    ring
  rw [hI]

lemma hasPhase_cyclicForm_three_one : HasPhase (cyclicForm 3 1 1) 2 := by
  rw [HasPhase, tau_cyclicForm_three_one]
  rw [show ((2 : ZMod 8).val) = 2 by decide]
  exact zeta8_sq.symm

lemma hasPhase_cyclicForm_three_two : HasPhase (cyclicForm 3 1 2) 6 := by
  rw [HasPhase, tau_cyclicForm_three_two]
  rw [show ((6 : ZMod 8).val) = 6 by decide]
  exact zeta8_pow_six.symm

lemma isFiniteMetricGroup_cyclicForm_three_one :
    IsFiniteMetricGroup (cyclicForm 3 1 1) :=
  isFiniteMetricGroup_cyclicForm_odd 3 1 (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)

lemma isFiniteMetricGroup_cyclicForm_three_two :
    IsFiniteMetricGroup (cyclicForm 3 1 2) :=
  isFiniteMetricGroup_cyclicForm_odd 3 1 (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)

/-! ## Theorem O1: no additive integer lift of the phase -/


end PaperA_Section5

/-! ## Rational values and the root lattice A₂ / E₆ -/

/-! ## The value group `ℝ/ℤ` and rational values -/

/-- The canonical map `ℚ → ℝ/ℤ`. -/
noncomputable def ratQZ (r : ℚ) : QZ := ((r : ℝ) : QZ)

@[simp] lemma ratQZ_zero : ratQZ 0 = 0 := by
  unfold ratQZ; simp

lemma ratQZ_add (a b : ℚ) : ratQZ (a + b) = ratQZ a + ratQZ b := by
  unfold ratQZ
  rw [← AddCircle.coe_add]
  congr 1
  push_cast
  ring

lemma ratQZ_neg (a : ℚ) : ratQZ (-a) = - ratQZ a := by
  unfold ratQZ
  rw [← AddCircle.coe_neg]
  congr 1
  push_cast
  ring

lemma ratQZ_int (k : ℤ) : ratQZ (k : ℚ) = 0 := by
  unfold ratQZ
  rw [show ((k : ℚ) : ℝ) = (k : ℝ) by push_cast; ring]
  rw [show (0 : QZ) = ((0 : ℝ) : QZ) by simp]
  rw [QZ.coe_eq_iff]
  exact ⟨k, by simp⟩

lemma ratQZ_eq_zero_iff (r : ℚ) : ratQZ r = 0 ↔ ∃ k : ℤ, r = k := by
  unfold ratQZ
  rw [show (0 : QZ) = ((0 : ℝ) : QZ) by simp]
  rw [QZ.coe_eq_iff]
  constructor
  · rintro ⟨m, hm⟩
    simp only [sub_zero] at hm
    refine ⟨m, ?_⟩
    have hm' : (m : ℚ) = r := by exact_mod_cast hm
    exact hm'.symm
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

lemma ratQZ_eq_iff (a b : ℚ) : ratQZ a = ratQZ b ↔ ∃ k : ℤ, a - b = k := by
  constructor
  · intro h
    have h' : ratQZ (a - b) = 0 := by
      rw [show a - b = a + (-b) by ring, ratQZ_add, ratQZ_neg, h, add_neg_cancel]
    exact (ratQZ_eq_zero_iff _).mp h'
  · rintro ⟨k, hk⟩
    have h' : a = b + (k : ℚ) := by
      have : a - b = (k : ℚ) := by exact_mod_cast hk
      rw [← this]; ring
    rw [h', ratQZ_add, ratQZ_int, add_zero]

/-! ### The root lattice `A₂` (rank `2`, determinant `3`) -/

/-- The `A₂` Cartan matrix `[[2,-1],[-1,2]]`. -/
def A2Matrix : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]

lemma A2Matrix_det : A2Matrix.det = 3 := by
  simp [A2Matrix, Matrix.det_fin_two]

/-- The `A₂` Gram matrix as an `EvenGram`. -/
def A2Gram : EvenGram 2 where
  G := A2Matrix
  isSymm := by unfold A2Matrix; decide
  even_diag := by intro i; fin_cases i <;> decide
  det_ne_zero := by rw [A2Matrix_det]; norm_num

/-- The reduction map `(a,b) ↦ a - b mod 3`, identifying `A_{A₂} ≅ ℤ/3`. -/
def a2Hom : (Fin 2 → ℤ) →+ ZMod 3 where
  toFun v := (v 0 : ZMod 3) - (v 1 : ZMod 3)
  map_zero' := by simp
  map_add' := by
    intro v w
    simp only [Pi.add_apply, Int.cast_add]
    ring

lemma a2Hom_ker : a2Hom.ker = discRel A2Gram := by
  ext v
  rw [AddMonoidHom.mem_ker, mem_discRel_iff]
  constructor
  · intro hv
    have hmod : (v 0 : ZMod 3) = (v 1 : ZMod 3) := sub_eq_zero.mp hv
    have hdvd : (3 : ℤ) ∣ v 1 - v 0 := by
      have h := (ZMod.intCast_eq_intCast_iff (v 0) (v 1) 3).mp hmod
      exact Int.modEq_iff_dvd.mp h
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨![v 0 + k, v 1 - k], ?_⟩
    ext i
    fin_cases i <;>
      simp [A2Gram, A2Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      linarith
  · rintro ⟨u, hu⟩
    have h0 : 2 * u 0 - u 1 = v 0 := by
      have := congrFun hu 0
      simp [A2Gram, A2Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
      linarith
    have h1 : -u 0 + 2 * u 1 = v 1 := by
      have := congrFun hu 1
      simp [A2Gram, A2Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
      linarith
    show (v 0 : ZMod 3) - (v 1 : ZMod 3) = 0
    rw [← h0, ← h1]
    calc ((2 * u 0 - u 1 : ℤ) : ZMod 3) - ((-u 0 + 2 * u 1 : ℤ) : ZMod 3)
        = (u 0 : ZMod 3) * 3 - (u 1 : ZMod 3) * 3 := by push_cast; ring
      _ = 0 := by
          have h3 : (3 : ZMod 3) = 0 := by decide
          rw [h3]; ring

lemma a2Hom_surjective : Function.Surjective a2Hom := by
  intro y
  refine ⟨![(y.val : ℤ), 0], ?_⟩
  simp [a2Hom]

noncomputable def A2Equiv : discGroup A2Gram ≃+ ZMod 3 :=
  QuotientAddGroup.liftEquiv (discRel A2Gram) a2Hom_surjective (by rw [a2Hom_ker])

lemma A2_Ginv : A2Gram.Ginv = (1 / 3 : ℚ) • !![2, 1; 1, 2] := by
  rw [EvenGram.Ginv]
  have hGq : A2Gram.Gq = !![2, -1; -1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [EvenGram.Gq, A2Gram, A2Matrix, Matrix.map_apply]
  rw [hGq]
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma A2_qform (v : Fin 2 → ℤ) :
    A2Gram.qform v = ((v 0 : ℚ)^2 + (v 0 : ℚ) * (v 1 : ℚ) + (v 1 : ℚ)^2) / 3 := by
  rw [EvenGram.qform, EvenGram.bform, A2_Ginv]
  simp [dotProduct, zq, Matrix.mulVec, Fin.sum_univ_two]
  ring

lemma A2_discForm_eq_cyclicForm_apply (x : discGroup A2Gram) :
    cyclicForm 3 1 1 (A2Equiv x) = discForm A2Gram x := by
  induction x using QuotientAddGroup.induction_on with
  | _ v =>
    have he : A2Equiv (QuotientAddGroup.mk v) = (v 0 : ZMod 3) - (v 1 : ZMod 3) := rfl
    rw [he]
    rw [discForm_mk]
    simp only [discFormQ, A2_qform]
    set t : ZMod 3 := (v 0 : ZMod 3) - (v 1 : ZMod 3) with ht_def
    show cyclicForm 3 1 1 t
      = ratQZ (((v 0 : ℚ)^2 + (v 0 : ℚ) * (v 1 : ℚ) + (v 1 : ℚ)^2) / 3)
    have hrhs : ((((v 0 : ℚ)^2 + (v 0 : ℚ) * (v 1 : ℚ) + (v 1 : ℚ)^2) / 3 : ℚ) : ℝ)
        = (((((v 0 : ℤ)^2 + (v 0) * (v 1) + (v 1)^2 : ℤ) : ℝ) / 3)) := by
      push_cast
      ring
    unfold ratQZ
    rw [hrhs]
    have hlhs : cyclicForm 3 1 1 t
        = (((((t.val : ℤ)^2 : ℤ) : ℝ) / (3 : ℝ)) : QZ) := by
      simp [cyclicForm]
    rw [hlhs]
    have ht : ((t.val : ℤ) : ZMod 3) = t := by
      have := ZMod.natCast_zmod_val t
      push_cast at this ⊢
      exact this
    have hv0 : (v 0 : ZMod 3) = (v 1 : ZMod 3) + ((t.val : ℤ) : ZMod 3) := by
      rw [ht_def] at ht
      rw [ht]
      ring
    have h3 : (3 : ZMod 3) = 0 := by decide
    have key : ((v 0 : ZMod 3)^2 + (v 0 : ZMod 3) * (v 1 : ZMod 3) + (v 1 : ZMod 3)^2)
        = (((t.val : ℤ) : ZMod 3))^2 := by
      rw [hv0]
      have hring : ((v 1 : ZMod 3) + ((t.val : ℤ) : ZMod 3))^2
          + ((v 1 : ZMod 3) + ((t.val : ℤ) : ZMod 3)) * (v 1 : ZMod 3)
          + (v 1 : ZMod 3)^2
          = (((t.val : ℤ) : ZMod 3))^2 + (v 1 : ZMod 3)^2 * 3
            + (v 1 : ZMod 3) * ((t.val : ℤ) : ZMod 3) * 3 := by ring
      rw [hring]
      simp [h3]
    have hQ : (((((t.val : ℤ)^2 : ℤ) : ℝ) / (3 : ℝ)) : QZ)
        = (((((v 0 : ℤ)^2 + (v 0) * (v 1) + (v 1)^2 : ℤ) : ℝ) / (3 : ℝ)) : QZ) := by
      refine (QZ.coe_div_eq_iff (a := (t.val : ℤ)^2)
        (b := (v 0 : ℤ)^2 + (v 0) * (v 1) + (v 1)^2) (n := 3) (by norm_num)).mpr ?_
      push_cast
      exact key.symm
    exact hQ

theorem isometric_disc_A2 :
    Isometric (discForm A2Gram) (cyclicForm 3 1 1) :=
  ⟨A2Equiv, A2_discForm_eq_cyclicForm_apply⟩

open Matrix

def E6G : Matrix (Fin 6) (Fin 6) ℤ :=
  !![2, 0, -1, 0, 0, 0;
     0, 2, 0, -1, 0, 0;
     -1, 0, 2, -1, 0, 0;
     0, -1, -1, 2, -1, 0;
     0, 0, 0, -1, 2, -1;
     0, 0, 0, 0, -1, 2]

def E6adj : Matrix (Fin 6) (Fin 6) ℤ :=
  !![4, 3, 5, 6, 4, 2;
     3, 6, 6, 9, 6, 3;
     5, 6, 10, 12, 8, 4;
     6, 9, 12, 18, 12, 6;
     4, 6, 8, 12, 10, 5;
     2, 3, 4, 6, 5, 4]

set_option maxRecDepth 20000 in
example : E6G.det = 3 := by decide

set_option maxRecDepth 20000 in
example : E6G * E6adj = 3 • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by decide

set_option maxRecDepth 20000 in
example : E6adj * E6G = 3 • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by decide


open Matrix

set_option maxRecDepth 20000 in
lemma E6G_det : E6G.det = 3 := by decide

set_option maxRecDepth 20000 in
lemma E6G_adj_mul : E6G * E6adj = 3 • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by decide

set_option maxRecDepth 20000 in
lemma E6adj_G_mul : E6adj * E6G = 3 • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by decide

set_option maxRecDepth 20000 in
lemma E6G_isSymm : E6G.IsSymm := by
  rw [Matrix.IsSymm]
  decide

lemma E6G_even_diag : ∀ i, Even (E6G i i) := by
  intro i
  fin_cases i <;> norm_num [E6G]

/-- The even Gram matrix of the root lattice `E₆`. -/
noncomputable def DE6 : EvenGram 6 where
  G := E6G
  isSymm := E6G_isSymm
  even_diag := E6G_even_diag
  det_ne_zero := by rw [E6G_det]; norm_num

def E6invQ : Matrix (Fin 6) (Fin 6) ℚ :=
  !![4/3, 1, 5/3, 2, 4/3, 2/3;
     1, 2, 2, 3, 2, 1;
     5/3, 2, 10/3, 4, 8/3, 4/3;
     2, 3, 4, 6, 4, 2;
     4/3, 2, 8/3, 4, 10/3, 5/3;
     2/3, 1, 4/3, 2, 5/3, 4/3]

lemma E6invQ_left : E6invQ * DE6.Gq = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_six, E6invQ, DE6, EvenGram.Gq, E6G] <;>
    norm_num

lemma DE6_Ginv_eq : DE6.Ginv = E6invQ := by
  unfold EvenGram.Ginv
  apply Matrix.inv_eq_left_inv
  exact E6invQ_left


open Matrix

/-- Linear functional `ℤ⁶ → ℤ/3` vanishing on the `E₆` root lattice. -/
def psiE6 : (Fin 6 → ℤ) →+ ZMod 3 where
  toFun v := (v 0 : ZMod 3) - (v 2 : ZMod 3) + (v 4 : ZMod 3) - (v 5 : ZMod 3)
  map_zero' := by simp
  map_add' := by
    intro v u
    simp only [Pi.add_apply, Int.cast_add]
    ring

lemma psiE6_vanishes (u : Fin 6 → ℤ) : psiE6 (E6G.mulVec u) = 0 := by
  simp [psiE6, E6G, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  have h3 : (3 : ZMod 3) = 0 := by decide
  linear_combination ((u 0 : ZMod 3) - (u 2 : ZMod 3) + (u 4 : ZMod 3) - (u 5 : ZMod 3)) * h3

noncomputable def psiBar : discGroup DE6 →+ ZMod 3 :=
  QuotientAddGroup.lift (discRel DE6) psiE6 (by
    intro v hv
    obtain ⟨u, hu⟩ := (mem_discRel_iff _ v).mp hv
    rw [← hu]
    simpa [EvenGram.Gmul, DE6] using psiE6_vanishes u)

@[simp] lemma psiBar_mk (v : Fin 6 → ℤ) :
    psiBar (QuotientAddGroup.mk v) = psiE6 v := rfl

lemma psiBar_surjective : Function.Surjective psiBar := by
  intro z
  refine ⟨QuotientAddGroup.mk (fun i : Fin 6 => if i = 0 then (z.val : ℤ) else 0), ?_⟩
  simp only [psiBar_mk, psiE6, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have h0 : ¬ (2 : Fin 6) = 0 := by decide
  have h4 : ¬ (4 : Fin 6) = 0 := by decide
  have h5 : ¬ (5 : Fin 6) = 0 := by decide
  simp [h0, h4, h5]

lemma card_discGroup_DE6 : Fintype.card (discGroup DE6) = 3 := by
  rw [card_discGroup_fintype DE6]
  change E6G.det.natAbs = 3
  rw [E6G_det]
  rfl

lemma psiBar_bijective : Function.Bijective psiBar := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨psiBar_surjective, ?_⟩
  rw [card_discGroup_DE6, ZMod.card]

noncomputable def DE6EquivZMod3 : discGroup DE6 ≃+ ZMod 3 :=
  AddEquiv.ofBijective psiBar psiBar_bijective

/-- Exact integrality identity for the `E₆` quadratic form: the adjugate quadratic
form agrees with `4 (v₀ - v₂ + v₄ - v₅)²` modulo `6`. -/
lemma E6_quad_int (v : Fin 6 → ℤ) :
    (∑ i : Fin 6, ∑ j : Fin 6, v i * (E6adj i j * v j)) -
        4 * (v 0 - v 2 + v 4 - v 5) ^ 2 =
      6 * ((v 1) ^ 2 + (v 2) ^ 2 + 3 * (v 3) ^ 2 + (v 4) ^ 2 +
        (v 0) * (v 1) + 3 * (v 0) * (v 2) + 2 * (v 0) * (v 3) +
        2 * (v 0) * (v 5) + 2 * (v 1) * (v 2) + 3 * (v 1) * (v 3) +
        2 * (v 1) * (v 4) + (v 1) * (v 5) + 4 * (v 2) * (v 3) +
        4 * (v 2) * (v 4) + 4 * (v 3) * (v 4) + 2 * (v 3) * (v 5) +
        3 * (v 4) * (v 5)) := by
  simp [Fin.sum_univ_six, E6adj]
  ring

lemma DE6_qform_eq (v : Fin 6 → ℤ) :
    DE6.qform v = ((∑ i : Fin 6, ∑ j : Fin 6, v i * (E6adj i j * v j) : ℤ) : ℚ) / 6 := by
  have hE6inv : E6invQ = (1 / 3 : ℚ) • (E6adj.map (Int.cast : ℤ → ℚ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E6invQ, E6adj] <;> norm_num
  unfold EvenGram.qform EvenGram.bform
  rw [DE6_Ginv_eq, hE6inv]
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    zq_apply, Fin.sum_univ_six]
  push_cast
  ring

lemma cyclicForm_3_1_2_intCast (A : ℤ) :
    cyclicForm 3 1 2 (A : ZMod 3) = ratQZ (2 * (A : ℚ) ^ 2 / 3) := by
  have hdiv : (3 : ℤ) ∣ A - (((A : ZMod 3).val : ℤ)) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd (A - (((A : ZMod 3).val : ℤ))) 3).mp ?_
    push_cast
    rw [ZMod.natCast_zmod_val]
    simp
  obtain ⟨k, hk⟩ := hdiv
  have hL : cyclicForm 3 1 2 (A : ZMod 3) =
      ratQZ ((2 : ℚ) * ((((A : ZMod 3).val : ℤ) : ℚ) ^ 2) / 3) := by
    unfold cyclicForm ratQZ
    congr 2
    push_cast
    ring
  rw [hL]
  apply (ratQZ_eq_iff _ _).mpr
  refine ⟨-(4 * (((A : ZMod 3).val : ℤ)) * k + 6 * k ^ 2), ?_⟩
  have hkQ : (A : ℚ) = (((A : ZMod 3).val : ℤ) : ℚ) + 3 * (k : ℚ) := by
    have : (A : ℤ) = (((A : ZMod 3).val : ℤ)) + 3 * k := by linarith
    exact_mod_cast this
  push_cast
  rw [hkQ]
  norm_num
  ring

lemma discForm_DE6_eq_cyclicForm (v : Fin 6 → ℤ) :
    cyclicForm 3 1 2 (psiE6 v) = discForm DE6 (QuotientAddGroup.mk v) := by
  have hpsi : psiE6 v = ((v 0 - v 2 + v 4 - v 5 : ℤ) : ZMod 3) := by
    simp [psiE6]
  rw [hpsi, cyclicForm_3_1_2_intCast]
  rw [discForm_apply, DE6_qform_eq]
  apply (ratQZ_eq_iff _ _).mpr
  have hq := E6_quad_int v
  refine ⟨-((v 1) ^ 2 + (v 2) ^ 2 + 3 * (v 3) ^ 2 + (v 4) ^ 2 +
        (v 0) * (v 1) + 3 * (v 0) * (v 2) + 2 * (v 0) * (v 3) +
        2 * (v 0) * (v 5) + 2 * (v 1) * (v 2) + 3 * (v 1) * (v 3) +
        2 * (v 1) * (v 4) + (v 1) * (v 5) + 4 * (v 2) * (v 3) +
        4 * (v 2) * (v 4) + 4 * (v 3) * (v 4) + 2 * (v 3) * (v 5) +
        3 * (v 4) * (v 5) : ℤ), ?_⟩
  -- show rational difference equals the integer
  have hqQ : ((∑ i : Fin 6, ∑ j : Fin 6, v i * (E6adj i j * v j) : ℤ) : ℚ) =
      4 * ((v 0 - v 2 + v 4 - v 5 : ℤ) : ℚ) ^ 2 +
      6 * ((v 1) ^ 2 + (v 2) ^ 2 + 3 * (v 3) ^ 2 + (v 4) ^ 2 +
        (v 0) * (v 1) + 3 * (v 0) * (v 2) + 2 * (v 0) * (v 3) +
        2 * (v 0) * (v 5) + 2 * (v 1) * (v 2) + 3 * (v 1) * (v 3) +
        2 * (v 1) * (v 4) + (v 1) * (v 5) + 4 * (v 2) * (v 3) +
        4 * (v 2) * (v 4) + 4 * (v 3) * (v 4) + 2 * (v 3) * (v 5) +
        3 * (v 4) * (v 5) : ℤ) := by
    have := congrArg (Int.cast : ℤ → ℚ) hq
    push_cast at this ⊢
    linarith
  rw [hqQ]
  push_cast
  ring

theorem isometric_disc_DE6 :
    Isometric (discForm DE6) (cyclicForm 3 1 2) := by
  refine ⟨DE6EquivZMod3, ?_⟩
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ v =>
    change cyclicForm 3 1 2 (psiE6 v) = discForm DE6 (QuotientAddGroup.mk v)
    exact discForm_DE6_eq_cyclicForm v

def A2M : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]

/-- A fixed-point-free involution on a finite set has even cardinality. -/
lemma even_card_finset_of_involution {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α)
    (hmem : ∀ x ∈ s, f x ∈ s) (hf : ∀ x, f (f x) = x) (hfix : ∀ x ∈ s, f x ≠ x) :
    Even s.card := by
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hfx : f x ∈ s := hmem x hx
      have hxne : f x ≠ x := hfix x hx
      have hxne' : x ≠ f x := fun h => hxne h.symm
      have hfx_er : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hxne, hfx⟩
      let t : Finset α := (s.erase x).erase (f x)
      have ht_sub : t ⊆ s := by
        intro y hy
        simp only [t, Finset.mem_erase] at hy
        exact hy.2.2
      have hx_not_t : x ∉ t := by
        simp only [t, Finset.mem_erase]
        rintro ⟨-, h, -⟩
        exact h rfl
      have ht_ssub : t ⊂ s := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨ht_sub, ?_⟩
        intro heq
        have : x ∈ t := heq ▸ hx
        exact hx_not_t this
      have ht_mem : ∀ y ∈ t, f y ∈ t := by
        intro y hy
        simp only [t, Finset.mem_erase] at hy ⊢
        obtain ⟨hyfx, hyx, hys⟩ := hy
        have hinj : Function.Injective f := Function.Involutive.injective hf
        refine ⟨?_, ?_, hmem y hys⟩
        · intro h
          exact hyx (hinj h)
        · intro h
          have h2 : f (f y) = f x := congrArg f h
          rw [hf y] at h2
          exact hyfx h2
      have ht_fix : ∀ y ∈ t, f y ≠ y := by
        intro y hy
        exact hfix y (ht_sub hy)
      have hcard : t.card + 2 = s.card := by
        have h1 : (s.erase x).card = s.card - 1 := Finset.card_erase_of_mem hx
        have h2 : t.card = (s.erase x).card - 1 := Finset.card_erase_of_mem hfx_er
        have hpos : 1 ≤ (s.erase x).card := Finset.card_pos.mpr ⟨f x, hfx_er⟩
        have hpos2 : 1 ≤ s.card := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      have hev : Even t.card := ih t ht_ssub ht_mem ht_fix
      rw [← hcard]
      exact hev.add (by decide : Even 2)

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

/-- Over `ZMod 2`, the determinant of an alternating matrix of odd size vanishes. -/
lemma det_alt_odd_zmod2 {n : ℕ} (hn : Odd n) (B : Matrix (Fin n) (Fin n) (ZMod 2))
    (hsymm : B.IsSymm) (hdiag : ∀ i, B i i = 0) : B.det = 0 := by
  classical
  rw [Matrix.det_apply']
  have hsign : ∀ σ : Equiv.Perm (Fin n),
      ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ZMod 2)) = 1 := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> decide
  have hsum : ∑ σ : Equiv.Perm (Fin n),
      ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ZMod 2)) * ∏ i, B (σ i) i
      = ∑ σ : Equiv.Perm (Fin n), ∏ i, B (σ i) i := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hsign σ, one_mul]
  rw [hsum]
  have hf_inv : ∀ σ : Equiv.Perm (Fin n), (∏ i, B (σ⁻¹ i) i) = ∏ i, B (σ i) i := by
    intro σ
    calc (∏ i, B (σ⁻¹ i) i)
        = ∏ j, B (σ⁻¹ (σ j)) (σ j) :=
            (Equiv.prod_comp σ (fun i => B (σ⁻¹ i) i)).symm
      _ = ∏ j, B j (σ j) := by simp
      _ = ∏ j, B (σ j) j := by
            refine Finset.prod_congr rfl fun j _ => ?_
            exact (hsymm.apply j (σ j)).symm
  have hnoinv : ∀ σ : Equiv.Perm (Fin n), (∏ i, B (σ i) i) ≠ 0 → σ⁻¹ ≠ σ := by
    intro σ hfne heq
    have hinv : ∀ i, σ (σ i) = i := by
      intro i
      have h := congrArg (fun τ : Equiv.Perm (Fin n) => τ (σ i)) heq
      simpa using h.symm
    have hfix : ∀ i, σ i ≠ i := by
      intro i hi
      apply hfne
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [hi, hdiag i]
    have hev : Even n := by
      have h := even_card_finset_of_involution (Finset.univ : Finset (Fin n)) σ
        (fun x _ => Finset.mem_univ _) hinv (fun x _ => hfix x)
      simpa using h
    have hn' : ¬ Even n := by
      rcases hn with ⟨k, hk⟩
      rintro ⟨m, hm⟩
      omega
    exact hn' hev
  refine Finset.sum_ninvolution (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    (f := fun σ => ∏ i, B (σ i) i) (fun σ => σ⁻¹) ?_ ?_ ?_ ?_
  · intro σ
    rw [hf_inv σ]
    exact zmod2_add_self _
  · intro σ
    exact hnoinv σ
  · intro σ
    exact Finset.mem_univ _
  · intro σ
    exact inv_inv σ

/-- A symmetric integer matrix with even diagonal and odd size has even determinant. -/
lemma even_det_of_odd_rank {n : ℕ} (hn : Odd n) (G : Matrix (Fin n) (Fin n) ℤ)
    (hsymm : G.IsSymm) (heven : ∀ i, Even (G i i)) : Even G.det := by
  let B : Matrix (Fin n) (Fin n) (ZMod 2) := G.map (Int.cast : ℤ → ZMod 2)
  have hB_symm : B.IsSymm := by
    unfold Matrix.IsSymm
    dsimp only [B]
    rw [← Matrix.transpose_map, hsymm]
  have hB_diag : ∀ i, B i i = 0 := by
    intro i
    simp only [B, Matrix.map_apply]
    exact (ZMod.intCast_eq_zero_iff_even).mpr (heven i)
  have hBdet : B.det = 0 := det_alt_odd_zmod2 hn B hB_symm hB_diag
  have hcast : (G.det : ZMod 2) = B.det := by
    simpa [B] using RingHom.map_det (Int.castRingHom (ZMod 2)) G
  rw [hBdet] at hcast
  exact (ZMod.intCast_eq_zero_iff_even.mp hcast)

/-- For a symmetric `2 × 2` integer matrix with even diagonal and odd determinant,
the determinant is `≡ 3 (mod 4)`. -/
lemma det_two_even_mod_four (G : Matrix (Fin 2) (Fin 2) ℤ) (hsymm : G.IsSymm)
    (heven : ∀ i, Even (G i i)) (hodd : ¬ Even G.det) : G.det % 4 = 3 := by
  have hdet : G.det = G 0 0 * G 1 1 - G 0 1 * G 1 0 := by
    rw [Matrix.det_fin_two]
  obtain ⟨a, ha⟩ : ∃ a : ℤ, G 0 0 = a + a := heven 0
  obtain ⟨c, hc⟩ : ∃ c : ℤ, G 1 1 = c + c := heven 1
  have h10 : G 1 0 = G 0 1 := hsymm.apply 0 1
  have hb : ¬ Even (G 0 1) := by
    intro hb
    obtain ⟨b, hb⟩ := hb
    apply hodd
    rw [hdet, h10, ha, hc, hb]
    exact ⟨2 * (a * c - b * b), by ring⟩
  -- direct modular computation
  have hbmod : G 0 1 % 2 ≠ 0 := by
    intro h
    apply hb
    rw [Int.even_iff, h]
  -- write G01 = 2k+1
  obtain ⟨k, hk⟩ : ∃ k : ℤ, G 0 1 = 2 * k + 1 := by
    have h1 : G 0 1 % 2 = 1 := by omega
    refine ⟨G 0 1 / 2, ?_⟩
    omega
  have hEq : G.det = 4 * (a * c - k * k - k - 1) + 3 := by
    rw [hdet, h10, ha, hc, hk]
    ring
  rw [hEq]
  omega


lemma minor0 (A : Matrix (Fin 4) (Fin 4) ℤ) :
    (A.submatrix (Fin.succ : Fin 3 → Fin 4) (Fin.succ : Fin 3 → Fin 4)).det =
      A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2)
      - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1)
      + A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply]
  have h00 : A (Fin.succ 0) (Fin.succ 0) = A 1 1 := by
    simp only [show (Fin.succ 0 : Fin 4) = 1 from by decide, show (Fin.succ 0 : Fin 4) = 1 from by decide]
  have h01 : A (Fin.succ 0) (Fin.succ 1) = A 1 2 := by
    simp only [show (Fin.succ 0 : Fin 4) = 1 from by decide, show (Fin.succ 1 : Fin 4) = 2 from by decide]
  have h02 : A (Fin.succ 0) (Fin.succ 2) = A 1 3 := by
    simp only [show (Fin.succ 0 : Fin 4) = 1 from by decide, show (Fin.succ 2 : Fin 4) = 3 from by decide]
  have h10 : A (Fin.succ 1) (Fin.succ 0) = A 2 1 := by
    simp only [show (Fin.succ 1 : Fin 4) = 2 from by decide, show (Fin.succ 0 : Fin 4) = 1 from by decide]
  have h11 : A (Fin.succ 1) (Fin.succ 1) = A 2 2 := by
    simp only [show (Fin.succ 1 : Fin 4) = 2 from by decide, show (Fin.succ 1 : Fin 4) = 2 from by decide]
  have h12 : A (Fin.succ 1) (Fin.succ 2) = A 2 3 := by
    simp only [show (Fin.succ 1 : Fin 4) = 2 from by decide, show (Fin.succ 2 : Fin 4) = 3 from by decide]
  have h20 : A (Fin.succ 2) (Fin.succ 0) = A 3 1 := by
    simp only [show (Fin.succ 2 : Fin 4) = 3 from by decide, show (Fin.succ 0 : Fin 4) = 1 from by decide]
  have h21 : A (Fin.succ 2) (Fin.succ 1) = A 3 2 := by
    simp only [show (Fin.succ 2 : Fin 4) = 3 from by decide, show (Fin.succ 1 : Fin 4) = 2 from by decide]
  have h22 : A (Fin.succ 2) (Fin.succ 2) = A 3 3 := by
    simp only [show (Fin.succ 2 : Fin 4) = 3 from by decide, show (Fin.succ 2 : Fin 4) = 3 from by decide]
  simp only [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  ring

lemma minor1 (A : Matrix (Fin 4) (Fin 4) ℤ) :
    (A.submatrix (Fin.succ : Fin 3 → Fin 4) (Fin.succAbove 1)).det =
      A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2)
      - A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0)
      + A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply]
  have h00 : A (Fin.succ 0) (Fin.succAbove 1 0) = A 1 0 := by
    simp only [show (Fin.succ 0 : Fin 4) = 1 from by decide, show (Fin.succAbove 1 0 : Fin 4) = 0 from by decide]
  have h01 : A (Fin.succ 0) (Fin.succAbove 1 1) = A 1 2 := by
    simp only [show (Fin.succ 0 : Fin 4) = 1 from by decide, show (Fin.succAbove 1 1 : Fin 4) = 2 from by decide]
  have h02 : A (Fin.succ 0) (Fin.succAbove 1 2) = A 1 3 := by
    simp only [show (Fin.succ 0 : Fin 4) = 1 from by decide, show (Fin.succAbove 1 2 : Fin 4) = 3 from by decide]
  have h10 : A (Fin.succ 1) (Fin.succAbove 1 0) = A 2 0 := by
    simp only [show (Fin.succ 1 : Fin 4) = 2 from by decide, show (Fin.succAbove 1 0 : Fin 4) = 0 from by decide]
  have h11 : A (Fin.succ 1) (Fin.succAbove 1 1) = A 2 2 := by
    simp only [show (Fin.succ 1 : Fin 4) = 2 from by decide, show (Fin.succAbove 1 1 : Fin 4) = 2 from by decide]
  have h12 : A (Fin.succ 1) (Fin.succAbove 1 2) = A 2 3 := by
    simp only [show (Fin.succ 1 : Fin 4) = 2 from by decide, show (Fin.succAbove 1 2 : Fin 4) = 3 from by decide]
  have h20 : A (Fin.succ 2) (Fin.succAbove 1 0) = A 3 0 := by
    simp only [show (Fin.succ 2 : Fin 4) = 3 from by decide, show (Fin.succAbove 1 0 : Fin 4) = 0 from by decide]
  have h21 : A (Fin.succ 2) (Fin.succAbove 1 1) = A 3 2 := by
    simp only [show (Fin.succ 2 : Fin 4) = 3 from by decide, show (Fin.succAbove 1 1 : Fin 4) = 2 from by decide]
  have h22 : A (Fin.succ 2) (Fin.succAbove 1 2) = A 3 3 := by
    simp only [show (Fin.succ 2 : Fin 4) = 3 from by decide, show (Fin.succAbove 1 2 : Fin 4) = 3 from by decide]
  simp only [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  ring

lemma minor2 (A : Matrix (Fin 4) (Fin 4) ℤ) :
    (A.submatrix (Fin.succ : Fin 3 → Fin 4) (Fin.succAbove 2)).det =
      A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1)
      - A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0)
      + A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply]
  have h00 : A (Fin.succ 0) (Fin.succAbove 2 0) = A 1 0 := by
    simp only [show (Fin.succ 0 : Fin 4) = 1 from by decide, show (Fin.succAbove 2 0 : Fin 4) = 0 from by decide]
  have h01 : A (Fin.succ 0) (Fin.succAbove 2 1) = A 1 1 := by
    simp only [show (Fin.succ 0 : Fin 4) = 1 from by decide, show (Fin.succAbove 2 1 : Fin 4) = 1 from by decide]
  have h02 : A (Fin.succ 0) (Fin.succAbove 2 2) = A 1 3 := by
    simp only [show (Fin.succ 0 : Fin 4) = 1 from by decide, show (Fin.succAbove 2 2 : Fin 4) = 3 from by decide]
  have h10 : A (Fin.succ 1) (Fin.succAbove 2 0) = A 2 0 := by
    simp only [show (Fin.succ 1 : Fin 4) = 2 from by decide, show (Fin.succAbove 2 0 : Fin 4) = 0 from by decide]
  have h11 : A (Fin.succ 1) (Fin.succAbove 2 1) = A 2 1 := by
    simp only [show (Fin.succ 1 : Fin 4) = 2 from by decide, show (Fin.succAbove 2 1 : Fin 4) = 1 from by decide]
  have h12 : A (Fin.succ 1) (Fin.succAbove 2 2) = A 2 3 := by
    simp only [show (Fin.succ 1 : Fin 4) = 2 from by decide, show (Fin.succAbove 2 2 : Fin 4) = 3 from by decide]
  have h20 : A (Fin.succ 2) (Fin.succAbove 2 0) = A 3 0 := by
    simp only [show (Fin.succ 2 : Fin 4) = 3 from by decide, show (Fin.succAbove 2 0 : Fin 4) = 0 from by decide]
  have h21 : A (Fin.succ 2) (Fin.succAbove 2 1) = A 3 1 := by
    simp only [show (Fin.succ 2 : Fin 4) = 3 from by decide, show (Fin.succAbove 2 1 : Fin 4) = 1 from by decide]
  have h22 : A (Fin.succ 2) (Fin.succAbove 2 2) = A 3 3 := by
    simp only [show (Fin.succ 2 : Fin 4) = 3 from by decide, show (Fin.succAbove 2 2 : Fin 4) = 3 from by decide]
  simp only [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  ring

lemma minor3 (A : Matrix (Fin 4) (Fin 4) ℤ) :
    (A.submatrix (Fin.succ : Fin 3 → Fin 4) (Fin.succAbove 3)).det =
      A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)
      - A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)
      + A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply]
  have h00 : A (Fin.succ 0) (Fin.succAbove 3 0) = A 1 0 := by
    simp only [show (Fin.succ 0 : Fin 4) = 1 from by decide, show (Fin.succAbove 3 0 : Fin 4) = 0 from by decide]
  have h01 : A (Fin.succ 0) (Fin.succAbove 3 1) = A 1 1 := by
    simp only [show (Fin.succ 0 : Fin 4) = 1 from by decide, show (Fin.succAbove 3 1 : Fin 4) = 1 from by decide]
  have h02 : A (Fin.succ 0) (Fin.succAbove 3 2) = A 1 2 := by
    simp only [show (Fin.succ 0 : Fin 4) = 1 from by decide, show (Fin.succAbove 3 2 : Fin 4) = 2 from by decide]
  have h10 : A (Fin.succ 1) (Fin.succAbove 3 0) = A 2 0 := by
    simp only [show (Fin.succ 1 : Fin 4) = 2 from by decide, show (Fin.succAbove 3 0 : Fin 4) = 0 from by decide]
  have h11 : A (Fin.succ 1) (Fin.succAbove 3 1) = A 2 1 := by
    simp only [show (Fin.succ 1 : Fin 4) = 2 from by decide, show (Fin.succAbove 3 1 : Fin 4) = 1 from by decide]
  have h12 : A (Fin.succ 1) (Fin.succAbove 3 2) = A 2 2 := by
    simp only [show (Fin.succ 1 : Fin 4) = 2 from by decide, show (Fin.succAbove 3 2 : Fin 4) = 2 from by decide]
  have h20 : A (Fin.succ 2) (Fin.succAbove 3 0) = A 3 0 := by
    simp only [show (Fin.succ 2 : Fin 4) = 3 from by decide, show (Fin.succAbove 3 0 : Fin 4) = 0 from by decide]
  have h21 : A (Fin.succ 2) (Fin.succAbove 3 1) = A 3 1 := by
    simp only [show (Fin.succ 2 : Fin 4) = 3 from by decide, show (Fin.succAbove 3 1 : Fin 4) = 1 from by decide]
  have h22 : A (Fin.succ 2) (Fin.succAbove 3 2) = A 3 2 := by
    simp only [show (Fin.succ 2 : Fin 4) = 3 from by decide, show (Fin.succAbove 3 2 : Fin 4) = 2 from by decide]
  simp only [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  ring

lemma det_four_expand (A : Matrix (Fin 4) (Fin 4) ℤ) :
    A.det =
      A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2)
             - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1)
             + A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1))
    - A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2)
             - A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0)
             + A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0))
    + A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1)
             - A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0)
             + A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0))
    - A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)
             - A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)
             + A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  norm_num
  rw [minor0, minor1, minor2, minor3]
  ring

lemma det_four_even_eq (a b c d p q r s t u : ℤ) :
    Matrix.det !![a+a, p, q, r; p, b+b, s, t; q, s, c+c, u; r, t, u, d+d] =
      (p*u + q*t + r*s)^2 + 4*(4*a*b*c*d - a*b*u^2 - a*c*t^2 - a*d*s^2 + a*s*t*u
        - b*c*r^2 - b*d*q^2 + b*q*r*u - c*d*p^2 + c*p*r*t + d*p*q*s
        - p*q*t*u - p*r*s*u - q*r*s*t) := by
  rw [det_four_expand]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma det_four_even_eq_of (G : Matrix (Fin 4) (Fin 4) ℤ) (hsymm : G.IsSymm)
    (heven : ∀ i, Even (G i i)) :
    ∃ Q : ℤ, G.det = (G 0 1 * G 2 3 + G 0 2 * G 1 3 + G 0 3 * G 1 2)^2 + 4 * Q := by
  obtain ⟨a, ha⟩ := heven 0
  obtain ⟨b, hb⟩ := heven 1
  obtain ⟨c, hc⟩ := heven 2
  obtain ⟨d, hd⟩ := heven 3
  have h10 : G 1 0 = G 0 1 := hsymm.apply 0 1
  have h20 : G 2 0 = G 0 2 := hsymm.apply 0 2
  have h30 : G 3 0 = G 0 3 := hsymm.apply 0 3
  have h21 : G 2 1 = G 1 2 := hsymm.apply 1 2
  have h31 : G 3 1 = G 1 3 := hsymm.apply 1 3
  have h32 : G 3 2 = G 2 3 := hsymm.apply 2 3
  rw [det_four_expand]
  rw [ha, hb, hc, hd, h10, h20, h30, h21, h31, h32]
  refine ⟨4*a*b*c*d - a*b*(G 2 3)^2 - a*c*(G 1 3)^2 - a*d*(G 1 2)^2 + a*(G 1 2)*(G 1 3)*(G 2 3)
    - b*c*(G 0 3)^2 - b*d*(G 0 2)^2 + b*(G 0 2)*(G 0 3)*(G 2 3)
    - c*d*(G 0 1)^2 + c*(G 0 1)*(G 0 3)*(G 1 3) + d*(G 0 1)*(G 0 2)*(G 1 2)
    - (G 0 1)*(G 0 2)*(G 1 3)*(G 2 3) - (G 0 1)*(G 0 3)*(G 1 2)*(G 2 3)
    - (G 0 2)*(G 0 3)*(G 1 2)*(G 1 3), ?_⟩
  ring

lemma det_four_even_mod_four (G : Matrix (Fin 4) (Fin 4) ℤ) (hsymm : G.IsSymm)
    (heven : ∀ i, Even (G i i)) (hodd : ¬ Even G.det) : G.det % 4 = 1 := by
  obtain ⟨Q, hQ⟩ := det_four_even_eq_of G hsymm heven
  set P : ℤ := G 0 1 * G 2 3 + G 0 2 * G 1 3 + G 0 3 * G 1 2
  have hPodd : ¬ Even P := by
    intro hP
    apply hodd
    obtain ⟨k, hk⟩ := hP
    rw [hQ]
    exact ⟨2 * k * k + 2 * Q, by rw [hk]; ring⟩
  have hPmod : P % 2 ≠ 0 := fun h => hPodd (Int.even_iff.mpr h)
  have hP1 : P % 2 = 1 := by omega
  obtain ⟨k, hk⟩ : ∃ k : ℤ, P = 2 * k + 1 := by
    refine ⟨P / 2, ?_⟩
    omega
  have hEq : G.det = 4 * (k * k + k + Q) + 1 := by
    rw [hQ, hk]
    ring
  rw [hEq]
  omega


lemma Pk_conj (a b c k : ℤ) :
    (!![1, -k; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ *
        !![2*a, b; b, 2*c] * !![1, -k; 0, 1] =
      !![2*a, b - 2*a*k; b - 2*a*k, 2*(c - k*b + a*k^2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma S_conj (a b c : ℤ) :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ *
        !![2*a, b; b, 2*c] * !![0, 1; 1, 0] =
      !![2*c, b; b, 2*a] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma D_conj :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ *
        !![2, 1; 1, 2] * !![1, 0; 0, -1] = A2M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A2M, Matrix.mul_apply, Fin.sum_univ_two]

lemma exists_nearest (a : ℕ) (ha : 0 < a) (b : ℤ) :
    ∃ k : ℤ, |b - 2 * (a : ℤ) * k| ≤ (a : ℤ) := by
  have haZ : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
  have h2a : (0 : ℤ) < 2 * (a : ℤ) := by linarith
  let q := b / (2 * (a : ℤ))
  let r := b % (2 * (a : ℤ))
  have hb : (2 * (a : ℤ)) * q + r = b := by
    dsimp [q, r]
    rw [Int.mul_ediv_add_emod]
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact Int.emod_nonneg b (by linarith)
  have hrlt : r < 2 * (a : ℤ) := by
    dsimp [r]
    exact Int.emod_lt_of_pos b h2a
  by_cases hra : r ≤ (a : ℤ)
  · refine ⟨q, ?_⟩
    have heq : b - 2 * (a : ℤ) * q = r := by linarith
    rw [heq, abs_le]
    exact ⟨by linarith, hra⟩
  · refine ⟨q + 1, ?_⟩
    have heq : b - 2 * (a : ℤ) * (q + 1) = r - 2 * (a : ℤ) := by
      have h1 : 2 * (a : ℤ) * (q + 1) = 2 * (a : ℤ) * q + 2 * (a : ℤ) := by ring
      linarith
    rw [heq, abs_le]
    constructor <;> omega

lemma binary_reduce_nat (a : ℕ) : ∀ (b c : ℤ),
    4 * (a : ℤ) * c - b ^ 2 = 3 → 0 < a →
    ∃ P : Matrix (Fin 2) (Fin 2) ℤ, (P.det = 1 ∨ P.det = -1) ∧
      Pᵀ * !![2 * (a : ℤ), b; b, 2 * c] * P = A2M := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b c hdet ha
    obtain ⟨k, hk⟩ := exists_nearest a ha b
    let b' : ℤ := b - 2 * (a : ℤ) * k
    let c' : ℤ := c - k * b + (a : ℤ) * k ^ 2
    have hk' : |b'| ≤ (a : ℤ) := hk
    have hdet' : 4 * (a : ℤ) * c' - b' ^ 2 = 3 := by
      have hEq : 4 * (a : ℤ) * c' - b' ^ 2 = 4 * (a : ℤ) * c - b ^ 2 := by
        dsimp [b', c']; ring
      rw [hEq, hdet]
    let Pk : Matrix (Fin 2) (Fin 2) ℤ := !![1, -k; 0, 1]
    have hconj : Pkᵀ * !![2 * (a : ℤ), b; b, 2 * c] * Pk =
        !![2 * (a : ℤ), b'; b', 2 * c'] := by
      simpa [Pk, b', c'] using Pk_conj (a : ℤ) b c k
    by_cases ha1 : a = 1
    · subst ha1
      simp only [Nat.cast_one] at hdet' hk' hconj ⊢
      have hdet1 : 4 * (1 : ℤ) * c' - b' ^ 2 = 3 := by simpa using hdet'
      have hb'2 : b' ^ 2 = 4 * c' - 3 := by linarith
      have hb'bounds : -1 ≤ b' ∧ b' ≤ 1 := by
        have := abs_le.mp hk'
        simpa using this
      have hb'ne : b' ≠ 0 := by
        intro h0
        rw [h0] at hb'2
        omega
      have hb'cases : b' = 1 ∨ b' = -1 := by omega
      have hb'sq : b' ^ 2 = 1 := by
        rcases hb'cases with h | h <;> rw [h] <;> norm_num
      have hc'1 : c' = 1 := by omega
      rcases hb'cases with hb1 | hbm1
      · -- b' = 1
        refine ⟨Pk * !![1, 0; 0, -1], ?_, ?_⟩
        · have hPkdet : Pk.det = 1 := by simp [Pk, Matrix.det_fin_two]
          have hDdet : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
            simp [Matrix.det_fin_two]
          rw [Matrix.det_mul, hPkdet, hDdet]
          norm_num
        · have hG1 : !![2 * (1 : ℤ), b'; b', 2 * c'] =
              !![2, 1; 1, 2] := by
            rw [hb1, hc'1]
            ext i j <;> fin_cases i <;> fin_cases j <;> simp
          have hcalc : (Pk * !![1, 0; 0, -1])ᵀ * !![2 * (1 : ℤ), b; b, 2 * c] *
              (Pk * !![1, 0; 0, -1]) =
              (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ *
                (Pkᵀ * !![2 * (1 : ℤ), b; b, 2 * c] * Pk) *
                !![1, 0; 0, -1] := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          rw [hcalc, hconj, hG1]
          exact D_conj
      · -- b' = -1
        refine ⟨Pk, ?_, ?_⟩
        · have hPkdet : Pk.det = 1 := by simp [Pk, Matrix.det_fin_two]
          exact Or.inl hPkdet
        · have hG1 : !![2 * (1 : ℤ), b'; b', 2 * c'] = A2M := by
            rw [hbm1, hc'1]
            ext i j <;> fin_cases i <;> fin_cases j <;> simp [A2M]
          rw [hconj, hG1]
    · -- a > 1
      have ha2 : 1 < a := by omega
      have haZ : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
      have hc'_pos : 0 < c' := by
        have h1 : 4 * (a : ℤ) * c' = b' ^ 2 + 3 := by linarith
        nlinarith [sq_nonneg b']
      have hb2_le : b' ^ 2 ≤ (a : ℤ) ^ 2 := by
        have hb := abs_le.mp hk'
        nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ (a:ℤ) - b') (by linarith : (0:ℤ) ≤ (a:ℤ) + b')]
      have hc'_lt : c' < (a : ℤ) := by
        by_contra hle
        push_neg at hle
        have h1 : 4 * (a : ℤ) * c' = b' ^ 2 + 3 := by linarith
        have h2 : 4 * (a : ℤ) * c' ≤ (a : ℤ) ^ 2 + 3 := by linarith
        have h3 : (a : ℤ) ^ 2 + 3 < 4 * (a : ℤ) * (a : ℤ) := by
          have haZ2 : (1 : ℤ) < (a : ℤ) := by exact_mod_cast ha2
          nlinarith
        have h4 : 4 * (a : ℤ) * (a : ℤ) ≤ 4 * (a : ℤ) * c' := by nlinarith
        linarith
      have hc'nat : ((c'.toNat : ℤ)) = c' := Int.toNat_of_nonneg hc'_pos.le
      have hc'nat_lt : c'.toNat < a := by omega
      have hdet_new : 4 * ((c'.toNat : ℤ)) * (a : ℤ) - b' ^ 2 = 3 := by
        rw [hc'nat]
        linarith
      have hc'_pos_nat : 0 < c'.toNat := by omega
      obtain ⟨P₂, hP₂det, hP₂⟩ := ih c'.toNat hc'nat_lt b' (a : ℤ) hdet_new hc'_pos_nat
      rw [hc'nat] at hP₂
      let S : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
      refine ⟨Pk * S * P₂, ?_, ?_⟩
      · have hPkdet : Pk.det = 1 := by simp [Pk, Matrix.det_fin_two]
        have hSdet : S.det = -1 := by simp [S, Matrix.det_fin_two]
        rw [Matrix.det_mul, Matrix.det_mul, hPkdet, hSdet]
        rcases hP₂det with h | h <;> rw [h] <;> norm_num
      · have hswap : Sᵀ * !![2 * (a : ℤ), b'; b', 2 * c'] * S =
            !![2 * c', b'; b', 2 * (a : ℤ)] := by
          simpa [S] using S_conj (a : ℤ) b' c'
        have hcalc : (Pk * S * P₂)ᵀ * !![2 * (a : ℤ), b; b, 2 * c] * (Pk * S * P₂) =
            P₂ᵀ * (Sᵀ * (Pkᵀ * !![2 * (a : ℤ), b; b, 2 * c] * Pk) * S) * P₂ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        rw [hcalc, hconj, hswap]
        simpa using hP₂


/-- The inverse transpose of a `2 × 2` matrix of determinant `±1`. -/
def pinvT (P : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  P.det • !![P 1 1, -P 1 0; -P 0 1, P 0 0]

lemma pinvT_mul_transpose (P : Matrix (Fin 2) (Fin 2) ℤ) (hP : P.det = 1 ∨ P.det = -1) :
    pinvT P * Pᵀ = 1 := by
  rcases hP with h | h
  · have hdet : P.det = 1 := h
    simp only [Matrix.det_fin_two] at h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pinvT, hdet, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linarith | ring
  · have hdet : P.det = -1 := h
    simp only [Matrix.det_fin_two] at h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pinvT, hdet, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linarith | ring

lemma transpose_mul_pinvT (P : Matrix (Fin 2) (Fin 2) ℤ) (hP : P.det = 1 ∨ P.det = -1) :
    Pᵀ * pinvT P = 1 := by
  rcases hP with h | h
  · have hdet : P.det = 1 := h
    simp only [Matrix.det_fin_two] at h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pinvT, hdet, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linarith | ring
  · have hdet : P.det = -1 := h
    simp only [Matrix.det_fin_two] at h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pinvT, hdet, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linarith | ring

lemma pinvT_transpose_mul (P : Matrix (Fin 2) (Fin 2) ℤ) (hP : P.det = 1 ∨ P.det = -1) :
    (pinvT P)ᵀ * P = 1 := by
  rcases hP with h | h
  · have hdet : P.det = 1 := h
    simp only [Matrix.det_fin_two] at h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pinvT, hdet, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linarith | ring
  · have hdet : P.det = -1 := h
    simp only [Matrix.det_fin_two] at h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pinvT, hdet, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linarith | ring

lemma mul_pinvT_transpose (P : Matrix (Fin 2) (Fin 2) ℤ) (hP : P.det = 1 ∨ P.det = -1) :
    P * (pinvT P)ᵀ = 1 := by
  rcases hP with h | h
  · have hdet : P.det = 1 := h
    simp only [Matrix.det_fin_two] at h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pinvT, hdet, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linarith | ring
  · have hdet : P.det = -1 := h
    simp only [Matrix.det_fin_two] at h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pinvT, hdet, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linarith | ring

lemma zq_mulVec_map {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) :
    zq (A.mulVec v) = (A.map (Int.cast : ℤ → ℚ)).mulVec (zq v) := by
  ext i
  simp [zq, Matrix.mulVec, dotProduct, Finset.sum_apply, Int.cast_sum, Int.cast_mul]

/-- A change of basis of determinant `±1` induces an isometry of the discriminant forms
(of the two Gram matrices in the reverse direction). -/
lemma isometric_discForm_of_binary_equiv (D D' : EvenGram 2)
    (P : Matrix (Fin 2) (Fin 2) ℤ) (hP : P.det = 1 ∨ P.det = -1)
    (h : Pᵀ * D.G * P = D'.G) :
    Isometric (discForm D') (discForm D) := by
  classical
  let Q : Matrix (Fin 2) (Fin 2) ℤ := pinvT P
  have hQP : Q * Pᵀ = 1 := pinvT_mul_transpose P hP
  have hPQ : Pᵀ * Q = 1 := transpose_mul_pinvT P hP
  have hQPt : Qᵀ * P = 1 := pinvT_transpose_mul P hP
  have hPQt : P * Qᵀ = 1 := mul_pinvT_transpose P hP
  let φ : (Fin 2 → ℤ) →+ (Fin 2 → ℤ) := (Matrix.mulVecLin Q).toAddMonoidHom
  let ψ : (Fin 2 → ℤ) →+ (Fin 2 → ℤ) := (Matrix.mulVecLin Pᵀ).toAddMonoidHom
  have hφ_mem : ∀ v ∈ discRel D', φ v ∈ discRel D := by
    intro v hv
    obtain ⟨u, rfl⟩ := (mem_discRel_iff D' v).mp hv
    refine (mem_discRel_iff D (φ (D'.G.mulVec u))).mpr ⟨P.mulVec u, ?_⟩
    change D.G.mulVec (P.mulVec u) = Q.mulVec (D'.G.mulVec u)
    calc D.G.mulVec (P.mulVec u)
        = (D.G * P).mulVec u := Matrix.mulVec_mulVec u D.G P
      _ = ((Q * Pᵀ) * D.G * P).mulVec u := by rw [hQP, Matrix.one_mul]
      _ = (Q * (Pᵀ * D.G * P)).mulVec u := by
            congr 1; simp only [Matrix.mul_assoc]
      _ = (Q * D'.G).mulVec u := by rw [h]
      _ = Q.mulVec (D'.G.mulVec u) := (Matrix.mulVec_mulVec u Q D'.G).symm
  have hψ_mem : ∀ w ∈ discRel D, ψ w ∈ discRel D' := by
    intro w hw
    obtain ⟨u, rfl⟩ := (mem_discRel_iff D w).mp hw
    refine (mem_discRel_iff D' (ψ (D.G.mulVec u))).mpr ⟨Qᵀ.mulVec u, ?_⟩
    change D'.G.mulVec (Qᵀ.mulVec u) = Pᵀ.mulVec (D.G.mulVec u)
    have hmul : D'.G * Qᵀ = Pᵀ * D.G := by
      rw [← h]
      calc (Pᵀ * D.G * P) * Qᵀ = Pᵀ * D.G * (P * Qᵀ) := by simp only [Matrix.mul_assoc]
        _ = Pᵀ * D.G := by rw [hPQt, Matrix.mul_one]
    calc D'.G.mulVec (Qᵀ.mulVec u)
        = (D'.G * Qᵀ).mulVec u := Matrix.mulVec_mulVec u D'.G Qᵀ
      _ = (Pᵀ * D.G).mulVec u := by rw [hmul]
      _ = Pᵀ.mulVec (D.G.mulVec u) := (Matrix.mulVec_mulVec u Pᵀ D.G).symm
  let e : discGroup D' →+ discGroup D :=
    QuotientAddGroup.lift (discRel D')
      ((QuotientAddGroup.mk' (discRel D)).comp φ)
      (by
        intro v hv
        rw [AddMonoidHom.mem_ker]
        exact (QuotientAddGroup.eq_zero_iff (φ v)).mpr (hφ_mem v hv))
  let e' : discGroup D →+ discGroup D' :=
    QuotientAddGroup.lift (discRel D)
      ((QuotientAddGroup.mk' (discRel D')).comp ψ)
      (by
        intro w hw
        rw [AddMonoidHom.mem_ker]
        exact (QuotientAddGroup.eq_zero_iff (ψ w)).mpr (hψ_mem w hw))
  have he_mk : ∀ v : Fin 2 → ℤ, e (QuotientAddGroup.mk v) = QuotientAddGroup.mk (Q.mulVec v) := by
    intro v
    change (QuotientAddGroup.lift (discRel D')
      ((QuotientAddGroup.mk' (discRel D)).comp φ) _) (QuotientAddGroup.mk v) = _
    rw [QuotientAddGroup.lift_mk]
    rfl
  have he'_mk : ∀ v : Fin 2 → ℤ, e' (QuotientAddGroup.mk v) = QuotientAddGroup.mk (Pᵀ.mulVec v) := by
    intro v
    change (QuotientAddGroup.lift (discRel D)
      ((QuotientAddGroup.mk' (discRel D')).comp ψ) _) (QuotientAddGroup.mk v) = _
    rw [QuotientAddGroup.lift_mk]
    rfl
  have he'_left : ∀ x : discGroup D', e' (e x) = x := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | _ v =>
      rw [he_mk, he'_mk]
      have hv : Pᵀ.mulVec (Q.mulVec v) = v := by
        rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
      rw [hv]
  have he'_right : ∀ x : discGroup D, e (e' x) = x := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | _ v =>
      rw [he'_mk, he_mk]
      have hv : Q.mulVec (Pᵀ.mulVec v) = v := by
        rw [Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
      rw [hv]
  let eEquiv : discGroup D' ≃+ discGroup D :=
    { toFun := e, invFun := e', left_inv := he'_left, right_inv := he'_right,
      map_add' := e.map_add }
  refine ⟨eEquiv, ?_⟩
  intro x
  -- rational matrix algebra
  let Pq : Matrix (Fin 2) (Fin 2) ℚ := P.map (Int.cast : ℤ → ℚ)
  let Qq : Matrix (Fin 2) (Fin 2) ℚ := Q.map (Int.cast : ℤ → ℚ)
  have hmapmul : ∀ A B : Matrix (Fin 2) (Fin 2) ℤ,
      (A * B).map (Int.cast : ℤ → ℚ) =
        A.map (Int.cast : ℤ → ℚ) * B.map (Int.cast : ℤ → ℚ) := by
    intro A B
    simpa using (Matrix.map_mul (f := (Int.castRingHom ℚ)) (L := A) (M := B))
  have hGq : D'.Gq = Pqᵀ * D.Gq * Pq := by
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M.map (Int.cast : ℤ → ℚ)) h
    rw [hmapmul, hmapmul] at hh
    simpa [EvenGram.Gq, Pq, Matrix.transpose_map] using hh.symm
  have hQPq : Qq * Pqᵀ = 1 := by
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M.map (Int.cast : ℤ → ℚ)) hQP
    rw [hmapmul] at hh
    simpa [Qq, Pq, Matrix.transpose_map] using hh
  have hQPtq : Qqᵀ * Pq = 1 := by
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M.map (Int.cast : ℤ → ℚ)) hQPt
    rw [hmapmul] at hh
    simpa [Qq, Pq, Matrix.transpose_map] using hh
  have hGinv : D'.Ginv = Qqᵀ * D.Ginv * Qq := by
    unfold EvenGram.Ginv
    rw [hGq]
    apply Matrix.inv_eq_left_inv
    calc (Qqᵀ * D.Ginv * Qq) * (Pqᵀ * D.Gq * Pq)
        = Qqᵀ * D.Ginv * (Qq * Pqᵀ) * D.Gq * Pq := by
          simp only [Matrix.mul_assoc]
      _ = Qqᵀ * D.Ginv * D.Gq * Pq := by rw [hQPq, Matrix.mul_one]
      _ = Qqᵀ * Pq := by
            rw [Matrix.mul_assoc Qqᵀ D.Ginv D.Gq, D.Ginv_mul_Gq, Matrix.mul_one]
      _ = 1 := hQPtq
  induction x using QuotientAddGroup.induction_on with
  | _ v =>
    have hev : eEquiv (QuotientAddGroup.mk v) = QuotientAddGroup.mk (Q.mulVec v) := he_mk v
    rw [hev]
    change discForm D (QuotientAddGroup.mk (Q.mulVec v)) = discForm D' (QuotientAddGroup.mk v)
    rw [discForm_apply, discForm_apply]
    congr 1
    -- qform equality
    rw [EvenGram.qform, EvenGram.qform, EvenGram.bform, EvenGram.bform]
    have hzq : zq (Q.mulVec v) = Qq.mulVec (zq v) := by
      simpa [Qq] using zq_mulVec_map Q v
    rw [hzq, hGinv]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_transpose_mulVec]
    rw [dotProduct_comm]

/-! ## Positive definiteness of Gram matrices -/

/-- The real Gram matrix attached to an `EvenGram`. -/
noncomputable def Greal {n : ℕ} (D : EvenGram n) : Matrix (Fin n) (Fin n) ℝ :=
  D.G.map (Int.cast : ℤ → ℝ)

/-- Positive definiteness of the real quadratic form of an `EvenGram`. -/
def IsPosDef {n : ℕ} (D : EvenGram n) : Prop := (Greal D).PosDef

lemma Greal_isSymm {n : ℕ} (D : EvenGram n) : (Greal D).IsSymm := by
  rw [Matrix.IsSymm]
  ext i j
  simp only [Greal, Matrix.transpose_apply, Matrix.map_apply]
  rw [D.isSymm.apply i j]

lemma dotProduct_mulVec_real {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    star v ⬝ᵥ (M.mulVec v) = ∑ i, ∑ j, M i j * v i * v j := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma Greal_dotProduct {n : ℕ} (D : EvenGram n) (v : Fin n → ℝ) :
    star v ⬝ᵥ ((Greal D).mulVec v) =
      ∑ i, ∑ j, (D.G i j : ℝ) * v i * v j := by
  rw [dotProduct_mulVec_real]
  rfl

lemma isPosDef_iff_quadVal {n : ℕ} (D : EvenGram n) :
    IsPosDef D ↔ ∀ v : Fin n → ℝ, v ≠ 0 →
      0 < ∑ i, ∑ j, (D.G i j : ℝ) * v i * v j := by
  rw [IsPosDef, Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · intro h v hv
    have := h.2 hv
    rwa [Greal_dotProduct] at this
  · intro h
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (Greal_isSymm D), fun v hv => ?_⟩
    rw [Greal_dotProduct]
    exact h v hv

lemma isPosDef_det_pos {n : ℕ} (D : EvenGram n) (h : IsPosDef D) : 0 < D.G.det := by
  have hR : 0 < (Greal D).det := h.det_pos
  have hcast : ((D.G.det : ℝ)) = (Greal D).det := by
    have hmap := RingHom.map_det (Int.castRingHom ℝ) D.G
    simpa [Greal, Matrix.map_apply] using hmap
  rw [← hcast] at hR
  exact_mod_cast hR

lemma isPosDef_diag_pos {n : ℕ} (D : EvenGram n) (h : IsPosDef D) (i : Fin n) :
    0 < D.G i i := by
  have hne : (Pi.single i (1 : ℝ) : Fin n → ℝ) ≠ 0 := by
    intro h0
    have := congrFun h0 i
    simpa using this
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp h).2 hne
  have hval : star (Pi.single i (1 : ℝ) : Fin n → ℝ) ⬝ᵥ
      ((Greal D).mulVec (Pi.single i (1 : ℝ))) = (D.G i i : ℝ) := by
    rw [Greal_dotProduct]
    simp [Pi.single_apply]
  rw [hval] at hpos
  exact_mod_cast hpos

lemma A2_isPosDef : IsPosDef A2Gram := by
  rw [isPosDef_iff_quadVal]
  intro v hv
  have hsum : ∑ i : Fin 2, ∑ j : Fin 2, (A2Gram.G i j : ℝ) * v i * v j =
      v 0 ^ 2 + (v 0 - v 1) ^ 2 + v 1 ^ 2 := by
    simp [A2Gram, A2Matrix, Fin.sum_univ_two]
    ring
  rw [hsum]
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    funext i
    fin_cases i <;> simp [h.1, h.2]
  rcases hne with h0 | h1
  · have : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0
    nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1)]
  · have : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
    nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0)]

lemma E6G_quad_eq (v : Fin 6 → ℝ) :
    (∑ i : Fin 6, ∑ j : Fin 6, (E6G i j : ℝ) * v i * v j) =
      2 * (v 0 - v 2 / 2) ^ 2 + 2 * (v 1 - v 3 / 2) ^ 2 +
        (3 / 2 : ℝ) * (v 2 - (2 / 3 : ℝ) * v 3) ^ 2 +
        (5 / 6 : ℝ) * (v 3 - (6 / 5 : ℝ) * v 4) ^ 2 +
        (4 / 5 : ℝ) * (v 4 - (5 / 4 : ℝ) * v 5) ^ 2 +
        (3 / 4 : ℝ) * (v 5) ^ 2 := by
  simp [Fin.sum_univ_six, E6G]
  ring

lemma DE6_isPosDef : IsPosDef DE6 := by
  rw [isPosDef_iff_quadVal]
  intro v hv
  change 0 < ∑ i : Fin 6, ∑ j : Fin 6, (E6G i j : ℝ) * v i * v j
  rw [E6G_quad_eq]
  set z0 : ℝ := v 0 - v 2 / 2
  set z1 : ℝ := v 1 - v 3 / 2
  set z2 : ℝ := v 2 - (2 / 3 : ℝ) * v 3
  set z3 : ℝ := v 3 - (6 / 5 : ℝ) * v 4
  set z4 : ℝ := v 4 - (5 / 4 : ℝ) * v 5
  set z5 : ℝ := v 5
  have hderive : z0 = 0 → z1 = 0 → z2 = 0 → z3 = 0 → z4 = 0 → z5 = 0 → v = 0 := by
    intro h0 h1 h2 h3 h4 h5
    dsimp only [z0, z1, z2, z3, z4, z5] at h0 h1 h2 h3 h4 h5
    have hv5 : v 5 = 0 := h5
    have hv4 : v 4 = 0 := by linarith
    have hv3 : v 3 = 0 := by linarith
    have hv2 : v 2 = 0 := by linarith
    have hv1 : v 1 = 0 := by linarith
    have hv0 : v 0 = 0 := by linarith
    funext i
    fin_cases i
    · exact hv0
    · exact hv1
    · exact hv2
    · exact hv3
    · exact hv4
    · exact hv5
  have hnotall : z0 ≠ 0 ∨ z1 ≠ 0 ∨ z2 ≠ 0 ∨ z3 ≠ 0 ∨ z4 ≠ 0 ∨ z5 ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    exact hv (hderive h0 h1 h2 h3 h4 h5)
  rcases hnotall with h | h | h | h | h | h
  · have hsq : 0 < z0 ^ 2 := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg z1, sq_nonneg z2, sq_nonneg z3, sq_nonneg z4, sq_nonneg z5]
  · have hsq : 0 < z1 ^ 2 := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg z0, sq_nonneg z2, sq_nonneg z3, sq_nonneg z4, sq_nonneg z5]
  · have hsq : 0 < z2 ^ 2 := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg z0, sq_nonneg z1, sq_nonneg z3, sq_nonneg z4, sq_nonneg z5]
  · have hsq : 0 < z3 ^ 2 := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg z0, sq_nonneg z1, sq_nonneg z2, sq_nonneg z4, sq_nonneg z5]
  · have hsq : 0 < z4 ^ 2 := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg z0, sq_nonneg z1, sq_nonneg z2, sq_nonneg z3, sq_nonneg z5]
  · have hsq : 0 < z5 ^ 2 := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg z0, sq_nonneg z1, sq_nonneg z2, sq_nonneg z3, sq_nonneg z4]

/-! ## The rank-four Gram matrix `A₂ ⊕ A₂` -/

def B4Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, -1, 0, 0;
     -1, 2, 0, 0;
     0, 0, 2, -1;
     0, 0, -1, 2]

set_option maxRecDepth 20000 in
lemma B4Matrix_det : B4Matrix.det = 9 := by decide

def B4Gram : EvenGram 4 where
  G := B4Matrix
  isSymm := by unfold B4Matrix; decide
  even_diag := by intro i; fin_cases i <;> decide
  det_ne_zero := by rw [B4Matrix_det]; norm_num

lemma B4_Ginv :
    B4Gram.Ginv = (1 / 3 : ℚ) • !![2, 1, 0, 0; 1, 2, 0, 0; 0, 0, 2, 1; 0, 0, 1, 2] := by
  rw [EvenGram.Ginv]
  have hGq : B4Gram.Gq =
      !![2, -1, 0, 0; -1, 2, 0, 0; 0, 0, 2, -1; 0, 0, -1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B4Gram, B4Matrix, EvenGram.Gq]
  rw [hGq]
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma B4_qform (v : Fin 4 → ℤ) :
    B4Gram.qform v =
      ((v 0 : ℚ) ^ 2 + (v 0) * (v 1) + (v 1) ^ 2 +
        (v 2) ^ 2 + (v 2) * (v 3) + (v 3) ^ 2) / 3 := by
  unfold EvenGram.qform EvenGram.bform
  rw [B4_Ginv]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, zq]
  ring

lemma B4_isPosDef : IsPosDef B4Gram := by
  rw [isPosDef_iff_quadVal]
  intro v hv
  have hsum : ∑ i : Fin 4, ∑ j : Fin 4, (B4Gram.G i j : ℝ) * v i * v j =
      v 0 ^ 2 + (v 0 - v 1) ^ 2 + v 1 ^ 2 +
        v 2 ^ 2 + (v 2 - v 3) ^ 2 + v 3 ^ 2 := by
    simp [B4Gram, B4Matrix, Fin.sum_univ_four]
    ring
  rw [hsum]
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    funext i
    fin_cases i <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2]
  rcases hne with h0 | h1 | h2 | h3
  · have : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0
    nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1), sq_nonneg (v 2),
      sq_nonneg (v 2 - v 3), sq_nonneg (v 3)]
  · have : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
    nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0), sq_nonneg (v 2),
      sq_nonneg (v 2 - v 3), sq_nonneg (v 3)]
  · have : 0 < v 2 ^ 2 := sq_pos_of_ne_zero h2
    nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0), sq_nonneg (v 1),
      sq_nonneg (v 2 - v 3), sq_nonneg (v 3)]
  · have : 0 < v 3 ^ 2 := sq_pos_of_ne_zero h3
    nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0), sq_nonneg (v 1),
      sq_nonneg (v 2), sq_nonneg (v 2 - v 3)]

def b4Hom : (Fin 4 → ℤ) →+ (ZMod 3 × ZMod 3) where
  toFun v := ((v 0 : ZMod 3) - (v 1 : ZMod 3), (v 2 : ZMod 3) - (v 3 : ZMod 3))
  map_zero' := by simp
  map_add' := by
    intro v w
    apply Prod.ext
    · simp only [Pi.add_apply, Int.cast_add, Prod.fst_add]; ring
    · simp only [Pi.add_apply, Int.cast_add, Prod.snd_add]; ring

lemma b4Hom_surjective : Function.Surjective b4Hom := by
  intro p
  refine ⟨![(p.1.val : ℤ), 0, (p.2.val : ℤ), 0], ?_⟩
  simp [b4Hom]

lemma b4Hom_vanishes (u : Fin 4 → ℤ) : b4Hom (B4Matrix.mulVec u) = 0 := by
  apply Prod.ext
  · change ((B4Matrix.mulVec u) 0 : ZMod 3) - ((B4Matrix.mulVec u) 1 : ZMod 3) = 0
    simp [B4Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have h3 : (3 : ZMod 3) = 0 := by decide
    linear_combination ((u 0 : ZMod 3) - (u 1 : ZMod 3)) * h3
  · change ((B4Matrix.mulVec u) 2 : ZMod 3) - ((B4Matrix.mulVec u) 3 : ZMod 3) = 0
    simp [B4Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have h3 : (3 : ZMod 3) = 0 := by decide
    linear_combination ((u 2 : ZMod 3) - (u 3 : ZMod 3)) * h3

lemma b4Hom_ker_le : discRel B4Gram ≤ b4Hom.ker := by
  intro v hv
  obtain ⟨u, rfl⟩ := (mem_discRel_iff B4Gram v).mp hv
  rw [AddMonoidHom.mem_ker]
  change b4Hom (B4Matrix.mulVec u) = 0
  exact b4Hom_vanishes u

noncomputable def B4hom : discGroup B4Gram →+ (ZMod 3 × ZMod 3) :=
  QuotientAddGroup.lift (discRel B4Gram) b4Hom b4Hom_ker_le

lemma B4hom_surjective : Function.Surjective B4hom := by
  intro p
  obtain ⟨v, hv⟩ := b4Hom_surjective p
  refine ⟨QuotientAddGroup.mk v, ?_⟩
  rw [B4hom, QuotientAddGroup.lift_mk]
  exact hv

lemma card_discGroup_B4 : Fintype.card (discGroup B4Gram) = 9 := by
  rw [card_discGroup_fintype B4Gram]
  change B4Matrix.det.natAbs = 9
  rw [B4Matrix_det]
  norm_num

lemma B4hom_bijective : Function.Bijective B4hom := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨B4hom_surjective, ?_⟩
  rw [card_discGroup_B4, Fintype.card_prod, ZMod.card]

noncomputable def B4Equiv : discGroup B4Gram ≃+ (ZMod 3 × ZMod 3) :=
  AddEquiv.ofBijective B4hom B4hom_bijective

lemma cyclicForm_3_1_1_intCast (A : ℤ) :
    cyclicForm 3 1 1 (A : ZMod 3) = ratQZ ((A : ℚ) ^ 2 / 3) := by
  have hdiv : (3 : ℤ) ∣ A - (((A : ZMod 3).val : ℤ)) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd (A - (((A : ZMod 3).val : ℤ))) 3).mp ?_
    push_cast
    rw [ZMod.natCast_zmod_val]
    simp
  obtain ⟨k, hk⟩ := hdiv
  have hL : cyclicForm 3 1 1 (A : ZMod 3) =
      ratQZ (((((A : ZMod 3).val : ℤ) : ℚ) ^ 2) / 3) := by
    unfold cyclicForm ratQZ
    congr 2
    push_cast
    ring
  rw [hL]
  apply (ratQZ_eq_iff _ _).mpr
  refine ⟨-(2 * (((A : ZMod 3).val : ℤ)) * k + 3 * k ^ 2), ?_⟩
  have hkQ : (A : ℚ) = (((A : ZMod 3).val : ℤ) : ℚ) + 3 * (k : ℚ) := by
    have : (A : ℤ) = (((A : ZMod 3).val : ℤ)) + 3 * k := by linarith
    exact_mod_cast this
  push_cast
  rw [hkQ]
  norm_num
  ring

lemma B4_discForm_eq_orth (x : discGroup B4Gram) :
    orth (cyclicForm 3 1 1) (cyclicForm 3 1 1) (B4Equiv x) = discForm B4Gram x := by
  induction x using QuotientAddGroup.induction_on with
  | _ v =>
    have he : B4Equiv (QuotientAddGroup.mk v) =
        ((v 0 : ZMod 3) - (v 1 : ZMod 3), (v 2 : ZMod 3) - (v 3 : ZMod 3)) := by
      change B4hom (QuotientAddGroup.mk v) = _
      rw [B4hom, QuotientAddGroup.lift_mk]
      rfl
    rw [he]
    change cyclicForm 3 1 1 ((v 0 : ZMod 3) - (v 1 : ZMod 3)) +
        cyclicForm 3 1 1 ((v 2 : ZMod 3) - (v 3 : ZMod 3)) =
      discForm B4Gram (QuotientAddGroup.mk v)
    change cyclicForm 3 1 1 ((v 0 : ZMod 3) - (v 1 : ZMod 3)) +
        cyclicForm 3 1 1 ((v 2 : ZMod 3) - (v 3 : ZMod 3)) =
      ratQZ (B4Gram.qform v)
    rw [B4_qform]
    have hc1 : cyclicForm 3 1 1 ((v 0 : ZMod 3) - (v 1 : ZMod 3)) =
        ratQZ ((((v 0 - v 1 : ℤ) : ℚ) ^ 2) / 3) := by
      have hcast : ((v 0 : ZMod 3) - (v 1 : ZMod 3)) = (((v 0 - v 1 : ℤ)) : ZMod 3) := by
        push_cast; ring
      rw [hcast]
      exact cyclicForm_3_1_1_intCast (v 0 - v 1)
    have hc2 : cyclicForm 3 1 1 ((v 2 : ZMod 3) - (v 3 : ZMod 3)) =
        ratQZ ((((v 2 - v 3 : ℤ) : ℚ) ^ 2) / 3) := by
      have hcast : ((v 2 : ZMod 3) - (v 3 : ZMod 3)) = (((v 2 - v 3 : ℤ)) : ZMod 3) := by
        push_cast; ring
      rw [hcast]
      exact cyclicForm_3_1_1_intCast (v 2 - v 3)
    rw [hc1, hc2, ← ratQZ_add]
    apply (ratQZ_eq_iff _ _).mpr
    refine ⟨-(v 0 * v 1 + v 2 * v 3), ?_⟩
    push_cast
    ring

theorem isometric_disc_B4 :
    Isometric (discForm B4Gram) (orth (cyclicForm 3 1 1) (cyclicForm 3 1 1)) :=
  ⟨B4Equiv, B4_discForm_eq_orth⟩

lemma binary_det_three_eq_A2 (G : Matrix (Fin 2) (Fin 2) ℤ) (hsymm : G.IsSymm)
    (heven : ∀ i, Even (G i i)) (hdet : G.det = 3) (hpos0 : 0 < G 0 0) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℤ, (P.det = 1 ∨ P.det = -1) ∧ Pᵀ * G * P = A2Matrix := by
  obtain ⟨a0, ha0⟩ := heven 0
  obtain ⟨c0, hc0⟩ := heven 1
  have h10 : G 1 0 = G 0 1 := hsymm.apply 0 1
  have ha0_pos : 0 < a0 := by linarith
  let a : ℕ := a0.toNat
  have ha_cast : (a : ℤ) = a0 := Int.toNat_of_nonneg ha0_pos.le
  have ha_pos : 0 < a := by
    have : (0 : ℤ) < (a : ℤ) := by rw [ha_cast]; exact ha0_pos
    exact_mod_cast this
  have hdet' : 4 * (a : ℤ) * c0 - (G 0 1) ^ 2 = 3 := by
    have h := hdet
    rw [Matrix.det_fin_two, ha0, hc0, h10] at h
    rw [ha_cast]
    ring_nf at h ⊢
    linarith
  obtain ⟨P, hPdet, hPconj⟩ := binary_reduce_nat a (G 0 1) c0 hdet' ha_pos
  refine ⟨P, hPdet, ?_⟩
  have hG : G = !![2 * (a : ℤ), G 0 1; G 0 1, 2 * c0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ha_cast, ha0, hc0, h10, two_mul]
  rw [hG]
  simpa [A2M, A2Matrix] using hPconj

/-! ## Minimal ranks and the counterexample of Proposition 9.1 -/

/-- The form `q` admits a realisation of rank `n` by a positive definite even lattice. -/
def HasRankRealization {A : Type*} [AddCommGroup A] (q : A → QZ) (n : ℕ) : Prop :=
  ∃ D : EvenGram n, IsPosDef D ∧ Isometric (discForm D) q

/-- `n = s_min(q)`: minimal rank of a positive definite even lattice with discriminant
form isometric to `q`. -/
def IsMinimalRank {A : Type*} [AddCommGroup A] (q : A → QZ) (n : ℕ) : Prop :=
  HasRankRealization q n ∧ ∀ m < n, ¬ HasRankRealization q m

lemma cyclicForm_three_one_one_eq_rat :
    cyclicForm 3 1 1 (1 : ZMod 3) = ratQZ (1 / 3) := by
  simpa using cyclicForm_3_1_1_intCast 1

lemma cyclicForm_three_one_one_ne_zero : cyclicForm 3 1 1 (1 : ZMod 3) ≠ 0 := by
  rw [cyclicForm_three_one_one_eq_rat]
  intro h
  rw [ratQZ_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  have h3 : (3 : ℚ) * k = 1 := by linarith
  have h3Z : (3 : ℤ) * k = 1 := by exact_mod_cast h3
  omega

lemma cyclicForm_three_one_two_eq_rat :
    cyclicForm 3 1 2 (1 : ZMod 3) = ratQZ (2 / 3) := by
  simpa using cyclicForm_3_1_2_intCast 1

lemma cyclicForm_three_one_two_ne_zero : cyclicForm 3 1 2 (1 : ZMod 3) ≠ 0 := by
  rw [cyclicForm_three_one_two_eq_rat]
  intro h
  rw [ratQZ_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  have h3 : (3 : ℚ) * k = 2 := by linarith
  have h3Z : (3 : ℤ) * k = 2 := by exact_mod_cast h3
  omega

lemma orth_three_one_one_ne_zero :
    orth (cyclicForm 3 1 1) (cyclicForm 3 1 1) ((1 : ZMod 3), (0 : ZMod 3)) ≠ 0 := by
  change cyclicForm 3 1 1 (1 : ZMod 3) + cyclicForm 3 1 1 (0 : ZMod 3) ≠ 0
  simp only [cyclicForm_zero, add_zero]
  exact cyclicForm_three_one_one_ne_zero

lemma orth_three_one_two_ne_zero :
    orth (cyclicForm 3 1 2) (cyclicForm 3 1 2) ((1 : ZMod 3), (0 : ZMod 3)) ≠ 0 := by
  change cyclicForm 3 1 2 (1 : ZMod 3) + cyclicForm 3 1 2 (0 : ZMod 3) ≠ 0
  simp only [cyclicForm_zero, add_zero]
  exact cyclicForm_three_one_two_ne_zero

lemma not_hasRankRealization_zero_of_ne_zero {A : Type*} [AddCommGroup A] {q : A → QZ}
    (h : ∃ x : A, q x ≠ 0) : ¬ HasRankRealization q 0 := by
  rintro ⟨D, hpos, e, he⟩
  obtain ⟨x, hx⟩ := h
  haveI hsub : Subsingleton (discGroup D) := by
    constructor
    intro a b
    induction a using QuotientAddGroup.induction_on with
    | H v =>
      induction b using QuotientAddGroup.induction_on with
      | H w =>
        have hv : v = 0 := Subsingleton.elim _ _
        have hw : w = 0 := Subsingleton.elim _ _
        rw [hv, hw]
  have hq0 : q x = 0 := by
    have h1 := he (e.symm x)
    rw [e.apply_symm_apply] at h1
    rw [h1, show e.symm x = 0 from Subsingleton.elim _ _]
    exact (isQuadraticForm_discForm D).map_zero
  exact hx hq0

lemma not_hasRankRealization_of_odd_card {A : Type*} [AddCommGroup A] [Fintype A]
    {q : A → QZ} (hcard : Odd (Fintype.card A)) {n : ℕ} (hn : Odd n) :
    ¬ HasRankRealization q n := by
  rintro ⟨D, hpos, e, he⟩
  have hcardD : Fintype.card (discGroup D) = Fintype.card A :=
    Fintype.card_congr e.toEquiv
  have hdet : D.G.det.natAbs = Fintype.card A := by
    rw [← card_discGroup_fintype D, hcardD]
  have hodd_det : ¬ Even D.G.det := by
    intro hev
    have hnat : Even D.G.det.natAbs := Int.natAbs_even.mpr hev
    rw [hdet] at hnat
    rcases hcard with ⟨k, hk⟩
    rcases hnat with ⟨m, hm⟩
    omega
  exact hodd_det (even_det_of_odd_rank hn D.G D.isSymm D.even_diag)

lemma not_hasRankRealization_two_of_card_nine {A : Type*} [AddCommGroup A] [Fintype A]
    {q : A → QZ} (hcard : Fintype.card A = 9) : ¬ HasRankRealization q 2 := by
  rintro ⟨D, hpos, e, he⟩
  have hcardD : Fintype.card (discGroup D) = 9 := by
    rw [Fintype.card_congr e.toEquiv, hcard]
  have hdetabs : D.G.det.natAbs = 9 := by
    rw [← card_discGroup_fintype D, hcardD]
  have hdetpos : 0 < D.G.det := isPosDef_det_pos D hpos
  have hdet9 : D.G.det = 9 := by
    have hsq : D.G.det ^ 2 = 81 := by
      have h9 : D.G.det.natAbs = (9 : ℤ).natAbs := by simpa using hdetabs
      have := (Int.natAbs_eq_iff_sq_eq.mp h9)
      norm_num at this ⊢
      exact this
    nlinarith
  have hodd : ¬ Even D.G.det := by rw [hdet9]; decide
  have hmod := det_two_even_mod_four D.G D.isSymm D.even_diag hodd
  rw [hdet9] at hmod
  norm_num at hmod

lemma not_hasRankRealization_four_of_card_three {A : Type*} [AddCommGroup A] [Fintype A]
    {q : A → QZ} (hcard : Fintype.card A = 3) : ¬ HasRankRealization q 4 := by
  rintro ⟨D, hpos, e, he⟩
  have hcardD : Fintype.card (discGroup D) = 3 := by
    rw [Fintype.card_congr e.toEquiv, hcard]
  have hdetabs : D.G.det.natAbs = 3 := by
    rw [← card_discGroup_fintype D, hcardD]
  have hdetpos : 0 < D.G.det := isPosDef_det_pos D hpos
  have hdet3 : D.G.det = 3 := by
    have hsq : D.G.det ^ 2 = 9 := by
      have h3 : D.G.det.natAbs = (3 : ℤ).natAbs := by simpa using hdetabs
      have := (Int.natAbs_eq_iff_sq_eq.mp h3)
      norm_num at this ⊢
      exact this
    nlinarith
  have hodd : ¬ Even D.G.det := by rw [hdet3]; decide
  have hmod := det_four_even_mod_four D.G D.isSymm D.even_diag hodd
  rw [hdet3] at hmod
  norm_num at hmod

lemma not_hasRankRealization_two_cyclicForm_three_two :
    ¬ HasRankRealization (cyclicForm 3 1 2) 2 := by
  rintro ⟨D, hpos, e, he⟩
  have hcardD : Fintype.card (discGroup D) = 3 := by
    rw [Fintype.card_congr e.toEquiv, ZMod.card]
    norm_num
  have hdetabs : D.G.det.natAbs = 3 := by
    rw [← card_discGroup_fintype D, hcardD]
  have hdetpos : 0 < D.G.det := isPosDef_det_pos D hpos
  have hdet3 : D.G.det = 3 := by
    have hsq : D.G.det ^ 2 = 9 := by
      have h3 : D.G.det.natAbs = (3 : ℤ).natAbs := by simpa using hdetabs
      have := (Int.natAbs_eq_iff_sq_eq.mp h3)
      norm_num at this ⊢
      exact this
    nlinarith
  have hG00pos : 0 < D.G 0 0 := isPosDef_diag_pos D hpos 0
  obtain ⟨P, hPdet, hPconj⟩ := binary_det_three_eq_A2 D.G D.isSymm D.even_diag hdet3 hG00pos
  have hGram : Pᵀ * D.G * P = A2Gram.G := by
    simpa [A2Gram] using hPconj
  have hiso1 : Isometric (discForm A2Gram) (discForm D) :=
    isometric_discForm_of_binary_equiv D A2Gram P hPdet hGram
  have hDx : Isometric (discForm D) (cyclicForm 3 1 1) :=
    isometric_trans (isometric_symm hiso1) isometric_disc_A2
  have hDy : Isometric (discForm D) (cyclicForm 3 1 2) := ⟨e, he⟩
  have hxy : Isometric (cyclicForm 3 1 1) (cyclicForm 3 1 2) :=
    isometric_trans (isometric_symm hDx) hDy
  obtain ⟨eiso, heiso⟩ := hxy
  have hy2 : HasPhase (cyclicForm 3 1 2) 2 :=
    hasPhase_congr eiso heiso hasPhase_cyclicForm_three_one
  have h26 := hasPhase_unique isFiniteMetricGroup_cyclicForm_three_two hy2
    hasPhase_cyclicForm_three_two
  exact absurd h26 (by decide)

lemma hasRankRealization_cyclicForm_three_one : HasRankRealization (cyclicForm 3 1 1) 2 :=
  ⟨A2Gram, A2_isPosDef, isometric_disc_A2⟩

lemma hasRankRealization_cyclicForm_three_two : HasRankRealization (cyclicForm 3 1 2) 6 :=
  ⟨DE6, DE6_isPosDef, isometric_disc_DE6⟩

lemma hasRankRealization_orth_three_one :
    HasRankRealization (orth (cyclicForm 3 1 1) (cyclicForm 3 1 1)) 4 :=
  ⟨B4Gram, B4_isPosDef, isometric_disc_B4⟩

lemma hasRankRealization_orth_three_two :
    HasRankRealization (orth (cyclicForm 3 1 2) (cyclicForm 3 1 2)) 4 :=
  ⟨B4Gram, B4_isPosDef,
    isometric_trans isometric_disc_B4 O311_sq_iso_O312_sq⟩

lemma isMinimalRank_cyclicForm_three_one :
    IsMinimalRank (cyclicForm 3 1 1) 2 := by
  refine ⟨hasRankRealization_cyclicForm_three_one, ?_⟩
  intro m hm
  interval_cases m
  · exact not_hasRankRealization_zero_of_ne_zero ⟨1, cyclicForm_three_one_one_ne_zero⟩
  · exact not_hasRankRealization_of_odd_card (A := ZMod 3) (q := cyclicForm 3 1 1)
      (by rw [ZMod.card]; decide) (by decide)

lemma isMinimalRank_cyclicForm_three_two :
    IsMinimalRank (cyclicForm 3 1 2) 6 := by
  refine ⟨hasRankRealization_cyclicForm_three_two, ?_⟩
  intro m hm
  interval_cases m
  · exact not_hasRankRealization_zero_of_ne_zero ⟨1, cyclicForm_three_one_two_ne_zero⟩
  · exact not_hasRankRealization_of_odd_card (A := ZMod 3) (q := cyclicForm 3 1 2)
      (by rw [ZMod.card]; decide) (by decide)
  · exact not_hasRankRealization_two_cyclicForm_three_two
  · exact not_hasRankRealization_of_odd_card (A := ZMod 3) (q := cyclicForm 3 1 2)
      (by rw [ZMod.card]; decide) (by decide)
  · exact not_hasRankRealization_four_of_card_three (A := ZMod 3)
      (q := cyclicForm 3 1 2) (by rw [ZMod.card])
  · exact not_hasRankRealization_of_odd_card (A := ZMod 3) (q := cyclicForm 3 1 2)
      (by rw [ZMod.card]; decide) (by decide)

lemma odd_card_zmod3x3 : Odd (Fintype.card (ZMod 3 × ZMod 3)) := by
  rw [Fintype.card_prod, ZMod.card]
  decide

lemma card_zmod3x3 : Fintype.card (ZMod 3 × ZMod 3) = 9 := by
  simp [Fintype.card_prod, ZMod.card]

lemma isMinimalRank_orth_three_one :
    IsMinimalRank (orth (cyclicForm 3 1 1) (cyclicForm 3 1 1)) 4 := by
  refine ⟨hasRankRealization_orth_three_one, ?_⟩
  intro m hm
  interval_cases m
  · exact not_hasRankRealization_zero_of_ne_zero
      ⟨((1 : ZMod 3), (0 : ZMod 3)), orth_three_one_one_ne_zero⟩
  · exact not_hasRankRealization_of_odd_card (A := ZMod 3 × ZMod 3)
      (q := orth (cyclicForm 3 1 1) (cyclicForm 3 1 1)) odd_card_zmod3x3 (by decide)
  · exact not_hasRankRealization_two_of_card_nine (q := orth (cyclicForm 3 1 1)
      (cyclicForm 3 1 1)) card_zmod3x3
  · exact not_hasRankRealization_of_odd_card (A := ZMod 3 × ZMod 3)
      (q := orth (cyclicForm 3 1 1) (cyclicForm 3 1 1)) odd_card_zmod3x3 (by decide)

lemma isMinimalRank_orth_three_two :
    IsMinimalRank (orth (cyclicForm 3 1 2) (cyclicForm 3 1 2)) 4 := by
  refine ⟨hasRankRealization_orth_three_two, ?_⟩
  intro m hm
  interval_cases m
  · exact not_hasRankRealization_zero_of_ne_zero
      ⟨((1 : ZMod 3), (0 : ZMod 3)), orth_three_one_two_ne_zero⟩
  · exact not_hasRankRealization_of_odd_card (A := ZMod 3 × ZMod 3)
      (q := orth (cyclicForm 3 1 2) (cyclicForm 3 1 2)) odd_card_zmod3x3 (by decide)
  · exact not_hasRankRealization_two_of_card_nine (q := orth (cyclicForm 3 1 2)
      (cyclicForm 3 1 2)) card_zmod3x3
  · exact not_hasRankRealization_of_odd_card (A := ZMod 3 × ZMod 3)
      (q := orth (cyclicForm 3 1 2) (cyclicForm 3 1 2)) odd_card_zmod3x3 (by decide)

/-- **Proposition 9.1, second assertion (the numerical counterexample).**
For `x = (ℤ/3, u²/3)` and `y = (ℤ/3, 2u²/3)`: `c(x) = 2`, `c(y) = 6`,
`s_min(x) = 2`, `s_min(y) = 6`, `s_min(2x) = s_min(2y) = 4`, `2x ≅ 2y`, and
`d(x,x) - d(y,y) = 1`. -/
theorem prop_9_1_counterexample :
    HasPhase (cyclicForm 3 1 1) 2 ∧ HasPhase (cyclicForm 3 1 2) 6 ∧
    IsMinimalRank (cyclicForm 3 1 1) 2 ∧ IsMinimalRank (cyclicForm 3 1 2) 6 ∧
    IsMinimalRank (orth (cyclicForm 3 1 1) (cyclicForm 3 1 1)) 4 ∧
    IsMinimalRank (orth (cyclicForm 3 1 2) (cyclicForm 3 1 2)) 4 ∧
    Isometric (orth (cyclicForm 3 1 1) (cyclicForm 3 1 1))
              (orth (cyclicForm 3 1 2) (cyclicForm 3 1 2)) ∧
    (((4 : ℤ) - 2 * 2) / 8 = 0 ∧ ((4 : ℤ) - 2 * 6) / 8 = -1 ∧
      (((4 : ℤ) - 2 * 2) / 8 - ((4 : ℤ) - 2 * 6) / 8 = 1)) := by
  refine ⟨hasPhase_cyclicForm_three_one, hasPhase_cyclicForm_three_two,
    isMinimalRank_cyclicForm_three_one, isMinimalRank_cyclicForm_three_two,
    isMinimalRank_orth_three_one, isMinimalRank_orth_three_two,
    O311_sq_iso_O312_sq, ?_⟩
  norm_num

section CarryCocycle
open Finset

/-! ## 1. The carry cocycle and the carry identity -/

/-- The carry `ε(a,b) = ⌊(a+b)/8⌋` on residues `a,b ∈ {0,…,7}`. -/
def carryEps (a b : ℕ) : ℕ := (a + b) / 8

/-- The division identity behind `δh = ε(c(·),c(·))`. -/
lemma carry_identity (A B : ℕ) :
    A / 8 + B / 8 + (A % 8 + B % 8) / 8 = (A + B) / 8 := by
  omega

lemma carryEps_eq (A B : ℕ) :
    carryEps (A % 8) (B % 8) = (A + B) / 8 - A / 8 - B / 8 := by
  rw [carryEps, ← carry_identity]
  omega

/-- A normalised 2-cocycle on an additive commutative monoid, with values in `ℤ`. -/
def IsTwoCocycle {M : Type*} [AddCommMonoid M] (d : M → M → ℤ) : Prop :=
  (∀ a, d 0 a = 0) ∧ (∀ a, d a 0 = 0) ∧
    ∀ a b c, d a b + d (a + b) c = d b c + d a (b + c)

/-- A 2-coboundary on an additive commutative monoid. -/
def IsCoboundary {M : Type*} [AddCommMonoid M] (d : M → M → ℤ) : Prop :=
  ∃ h : M → ℤ, ∀ a b, d a b = h a + h b - h (a + b)

/-- **Proposition 9.1, first assertion (relation-level)**: for an additive
invariant `c(π x) = (Σ xᵢ aᵢ) mod 8`, the pull-back of the carry cocycle
`ε` along `c ∘ π` is a coboundary on `ℕ^k`. -/
theorem carry_comp_coboundary {ι : Type*} [Fintype ι] (a : ι → ℕ) :
    IsCoboundary (fun x y : ι → ℕ =>
      (((∑ i, x i * a i) % 8 + (∑ i, y i * a i) % 8) / 8 : ℕ)) := by
  refine ⟨fun x => -(((∑ i, x i * a i) / 8 : ℕ) : ℤ), fun x y => ?_⟩
  dsimp only
  have hsum : (∑ i, (x + y) i * a i) = (∑ i, x i * a i) + (∑ i, y i * a i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [add_mul]
  have hid := carry_identity (∑ i, x i * a i) (∑ i, y i * a i)
  rw [hsum]
  have hcast : (((∑ i, x i * a i) / 8 : ℕ) : ℤ) + (((∑ i, y i * a i) / 8 : ℕ) : ℤ)
      + ((((∑ i, x i * a i) % 8 + (∑ i, y i * a i) % 8) / 8 : ℕ) : ℤ)
      = (((∑ i, x i * a i + ∑ i, y i * a i) / 8 : ℕ) : ℤ) := by
    exact_mod_cast hid
  push_cast
  linarith

/-- **Proposition 9.1, second assertion (parity obstruction)**: if `2x = 2y` in a
monoid and `d(x,x) − d(y,y) = 1`, then `d` is not a coboundary on the submonoid
generated by `x,y`. -/
theorem not_coboundary_of_two_mul_eq {M : Type*} [AddCommMonoid M] (d : M → M → ℤ)
    (x y : M) (h2 : x + x = y + y) (hval : d x x - d y y = 1) :
    ¬ ∃ f : M → ℤ, ∀ a b, d a b = f a + f b - f (a + b) := by
  rintro ⟨f, hf⟩
  have hx := hf x x
  have hy := hf y y
  rw [h2] at hx
  omega

/-! ## 2. The explicit rank-two examples `x = (ℤ/3, u²/3)` and `y = (ℤ/3, 2u²/3)` -/

/-- The numerator form `u²` on `ℤ/3` (standing for the `ℚ/ℤ`-valued form `u²/3`). -/
def q3 : ZMod 3 → ZMod 3 := fun u => u ^ 2

/-- The numerator form `2u²` on `ℤ/3`. -/
def q3' : ZMod 3 → ZMod 3 := fun u => 2 * u ^ 2

/-- `2x ≅ 2y`: the two quadratic forms `u² + v²` and `2(u² + v²)` on `(ℤ/3)²`
are isometric via the matrix `[[1,1],[1,2]]` (whose columns are orthogonal of
square `2`). -/
def isoMatrix : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 1; 1, 2]

lemma isoMatrix_det : isoMatrix.det = 1 := by
  simp [isoMatrix, Matrix.det_fin_two]
  decide

lemma isoMatrix_isometry :
    ∀ v : Fin 2 → ZMod 3,
      (∑ i, (v i) ^ 2) = 2 * (∑ i, (∑ j, isoMatrix i j * v j) ^ 2) := by
  decide

/-- The numerical content of the example: `d(x,x) = 0`, `d(y,y) = −1`, so
`d(x,x) − d(y,y) = 1`. -/
lemma example_d_values :
    ((4 : ℤ) - 2 * 2) / 8 = 0 ∧ ((4 : ℤ) - 2 * 6) / 8 = -1 ∧
      ((4 : ℤ) - 2 * 2) / 8 - ((4 : ℤ) - 2 * 6) / 8 = 1 := by
  norm_num

end CarryCocycle

end PaperB

/-! ## Axiom audit -/

#print axioms PaperB.A2_isPosDef
#print axioms PaperB.DE6_isPosDef
#print axioms PaperB.B4_isPosDef
#print axioms PaperB.det_two_even_mod_four
#print axioms PaperB.det_four_even_mod_four
#print axioms PaperB.binary_det_three_eq_A2
#print axioms PaperB.isometric_discForm_of_binary_equiv
#print axioms PaperB.isometric_disc_B4
#print axioms PaperB.prop_9_1_counterexample
#print axioms PaperB.hasPhase_cyclicForm_three_one
#print axioms PaperB.hasPhase_cyclicForm_three_two
#print axioms PaperB.isometric_disc_A2
#print axioms PaperB.isometric_disc_DE6
#print axioms PaperB.O311_sq_iso_O312_sq
#print axioms PaperB.isMinimalRank_cyclicForm_three_one
#print axioms PaperB.isMinimalRank_cyclicForm_three_two
#print axioms PaperB.isMinimalRank_orth_three_one
#print axioms PaperB.isMinimalRank_orth_three_two
#print axioms PaperB.even_det_of_odd_rank
#print axioms PaperB.carry_comp_coboundary
#print axioms PaperB.not_coboundary_of_two_mul_eq
