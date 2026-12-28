/-
  Paper A (`results/tex/signature-mod8.tex`), §4 and §5:

  * Theorem O1 (§5): there is no additive map `s : Met → ℤ` with
    `s(A,q) ≡ c(A,q) (mod 8)`.  Includes the explicit pair
    `x = (ℤ/3, x²/3)`, `y = (ℤ/3, 2x²/3)` with `x ⊕ x ≅ y ⊕ y`,
    `c(x) = 2`, `c(y) = 6`.
  * Proposition O2 (§5): (3) `c(A,-q) = -c(A,q)` forces `2c = 0` when `(A,q)`
    is real; (2) for `c = 4`, any even lattice realising `(A,q)` has
    `σ(L) ≡ 4 (mod 8)` (conditional on Milgram's congruence for `L`), hence
    `σ(L) ≠ 0`, `L ≇ -L`, and `V(L)` has no anti-isometry; the abstract
    balance statement `anti-isometry ⇒ sigPos = sigNeg`;
    minimal `c = 4` examples `F₁ = D₄` on `(ℤ/2)²`, `(ℤ/3)²` with
    anti-isometries of orders 4 and 8, and `(ℤ/2)^4` with `I + 11ᵀ`.
  * §4: arithmetic part of Lemma `bdsign` (active boundary sign) and the rank
    lower bound `rank(L) ≥ ℓ(A)` (Theorem `sigspec`(2) / lower bound of
    Theorem `smin`), where `ℓ_p(A) = dim_{F_p}(A/pA)` and
    `ℓ(A) = max_p ℓ_p(A)`.

  Self-contained file: imports Mathlib only.  The §2/§3 preliminaries below
  (QZ, quadratic forms, Gauss sums and phases, cyclic forms, binary 2-adic
  forms, the matrix model and discriminant form, real signature) are copied
  verbatim from `PaperA_Core.lean`; the new results start at
  "The counterexample pair for Theorem O1".

  Not formalised: the lattice form of O1 (`A₂²` and `E₆²`), O2(1) (Nikulin
  existence), the Hermitian-space balance statement, and the parts of §4 that
  depend on Nikulin's theorem or Milgram's general congruence.
-/
import Mathlib

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

open scoped BigOperators
open Matrix

namespace PaperA

/-! ## The value group `ℝ/ℤ` and the exponential map -/

/-- The value group of a quadratic form: `ℝ/ℤ`. -/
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


/-! ## Real signature of integral Gram matrices via Sylvester inertia -/

/-- The real quadratic form `v ↦ vᵀ G v` associated to an integer matrix `G`. -/
noncomputable def realForm {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) : QuadraticForm ℝ (Fin n → ℝ) :=
  Matrix.toQuadraticForm' (G.map (fun x : ℤ => (x : ℝ)))

lemma realForm_apply {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℝ) :
    realForm G v = ∑ i, ∑ j, (G i j : ℝ) * v i * v j := by
  rw [realForm, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply']
  simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma realForm_neg {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) :
    realForm (-G) = - realForm G := by
  ext v
  simp [realForm_apply, Finset.sum_neg_distrib]

/-- Positive inertia index of the real quadratic form attached to `G`. -/
noncomputable def realSigPos {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) : ℕ := sigPos (realForm G)
/-- Negative inertia index of the real quadratic form attached to `G`. -/
noncomputable def realSigNeg {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) : ℕ := sigNeg (realForm G)
/-- The real signature `p - q` of the quadratic form attached to `G`. -/
noncomputable def realSignature {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  (realSigPos G : ℤ) - (realSigNeg G : ℤ)

lemma realSigPos_neg {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) : realSigPos (-G) = realSigNeg G := by
  simp [realSigPos, realSigNeg, realForm_neg]

lemma realSigNeg_neg {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) : realSigNeg (-G) = realSigPos G := by
  simp [realSigPos, realSigNeg, realForm_neg]

lemma realSignature_neg {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) :
    realSignature (-G) = - realSignature G := by
  simp [realSignature, realSigPos_neg, realSigNeg_neg]


/-! ### Congruence invariance (Sylvester's law of inertia) -/

lemma realForm_congruence {n : ℕ} (P G : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℝ) :
    realForm (Pᵀ * G * P) v = realForm G ((P.map (fun x : ℤ => (x : ℝ))) *ᵥ v) := by
  set M : Matrix (Fin n) (Fin n) ℝ := G.map (Int.castRingHom ℝ)
  set Pℝ : Matrix (Fin n) (Fin n) ℝ := P.map (Int.castRingHom ℝ)
  have hmap : (Pᵀ * G * P).map (Int.castRingHom ℝ) = Pℝᵀ * M * Pℝ := by
    simp only [Pℝ, M]
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
  have hcomp := Matrix.toLinearMap₂'_comp (R := ℝ) M Pℝ Pℝ
  have h2 := congrArg (fun f => f v v) hcomp
  simp only [LinearMap.compl₁₂_apply, Matrix.toLin'_apply] at h2
  rw [← hmap] at h2
  exact h2.symm

lemma realSigPos_congruence {n : ℕ} (P G : Matrix (Fin n) (Fin n) ℤ) (hP : P.det ≠ 0) :
    realSigPos (Pᵀ * G * P) = realSigPos G := by
  set Pℝ : Matrix (Fin n) (Fin n) ℝ := P.map (fun x : ℤ => (x : ℝ))
  have hPdet : Pℝ.det ≠ 0 := by
    have h1 : ((P.det : ℤ) : ℝ) = Pℝ.det := by
      simp only [Pℝ]
      have := RingHom.map_det (Int.castRingHom ℝ) P
      simpa using this
    rw [← h1]
    exact_mod_cast hP
  have hinj : Function.Injective Pℝ.mulVecLin := by
    intro x y hxy
    have hsub : Pℝ *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr (by simpa [Matrix.mulVecLin_apply] using hxy)
    have := Matrix.eq_zero_of_mulVec_eq_zero hPdet hsub
    exact sub_eq_zero.mp this
  have hbij : Function.Bijective Pℝ.mulVecLin :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofBijective Pℝ.mulVecLin hbij
  have hEq : (realForm (Pᵀ * G * P)).Equivalent (realForm G) := by
    refine ⟨QuadraticMap.IsometryEquiv.mk e ?_⟩
    intro v
    change realForm G (Pℝ *ᵥ v) = realForm (Pᵀ * G * P) v
    rw [realForm_congruence P G v]
  rw [realSigPos, realSigPos]
  exact QuadraticMap.Equivalent.sigPos_eq hEq

lemma realSigNeg_congruence {n : ℕ} (P G : Matrix (Fin n) (Fin n) ℤ) (hP : P.det ≠ 0) :
    realSigNeg (Pᵀ * G * P) = realSigNeg G := by
  set Pℝ : Matrix (Fin n) (Fin n) ℝ := P.map (fun x : ℤ => (x : ℝ))
  have hPdet : Pℝ.det ≠ 0 := by
    have h1 : ((P.det : ℤ) : ℝ) = Pℝ.det := by
      simp only [Pℝ]
      have := RingHom.map_det (Int.castRingHom ℝ) P
      simpa using this
    rw [← h1]
    exact_mod_cast hP
  have hinj : Function.Injective Pℝ.mulVecLin := by
    intro x y hxy
    have hsub : Pℝ *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr (by simpa [Matrix.mulVecLin_apply] using hxy)
    have := Matrix.eq_zero_of_mulVec_eq_zero hPdet hsub
    exact sub_eq_zero.mp this
  have hbij : Function.Bijective Pℝ.mulVecLin :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofBijective Pℝ.mulVecLin hbij
  have hEq : (realForm (Pᵀ * G * P)).Equivalent (realForm G) := by
    refine ⟨QuadraticMap.IsometryEquiv.mk e ?_⟩
    intro v
    change realForm G (Pℝ *ᵥ v) = realForm (Pᵀ * G * P) v
    rw [realForm_congruence P G v]
  rw [realSigNeg, realSigNeg]
  exact QuadraticMap.Equivalent.sigNeg_eq hEq

lemma realSignature_congruence {n : ℕ} (P G : Matrix (Fin n) (Fin n) ℤ) (hP : P.det ≠ 0) :
    realSignature (Pᵀ * G * P) = realSignature G := by
  simp [realSignature, realSigPos_congruence P G hP, realSigNeg_congruence P G hP]


lemma QZ.coe_div_pow_eq_iff {p K : ℕ} (hp : p.Prime) {a b : ℤ} :
    ((((a : ℝ) / ((p : ℝ) ^ K)) : ℝ) : QZ) =
        ((((b : ℝ) / ((p : ℝ) ^ K)) : ℝ) : QZ) ↔
      (a : ZMod (p ^ K)) = (b : ZMod (p ^ K)) := by
  have hn : p ^ K ≠ 0 := pow_ne_zero K hp.ne_zero
  have hcast : ((p : ℝ) ^ K) = ((p ^ K : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hcast]
  exact QZ.coe_div_eq_iff hn


noncomputable def zmodToQZ (K : ℕ) (z : ZMod (2 ^ K)) : QZ :=
  ((((z.val : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : QZ)

lemma QZ.coe_div_eq_zmodToQZ {K : ℕ} {A : ℤ} {z : ZMod (2 ^ K)}
    (h : (A : ZMod (2 ^ K)) = z) :
    ((((A : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) = zmodToQZ K z := by
  unfold zmodToQZ
  exact (QZ.coe_div_pow_eq_iff Nat.prime_two).mpr (by
    rw [← h]
    simp)

lemma QZ.coe_div_eq_zmodToQZ_iff {K : ℕ} {A B : ℤ} :
    ((((A : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) =
        ((((B : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) ↔
      (A : ZMod (2 ^ K)) = (B : ZMod (2 ^ K)) :=
  QZ.coe_div_pow_eq_iff Nat.prime_two

/-- The binary quadratic form with integer coefficients on `(ZMod (2^K))^2`,
in residue-class form. -/
noncomputable def binFormZ (K : ℕ) (U V S : ZMod (2 ^ K)) :
    ZMod (2 ^ K) × ZMod (2 ^ K) → QZ :=
  fun p => zmodToQZ K (U * p.1 ^ 2 + V * p.1 * p.2 + S * p.2 ^ 2)

/-- The binary quadratic form with integer coefficients on `(ZMod (2^K))^2`. -/
noncomputable def binForm (K : ℕ) (u v s : ℤ) :
    ZMod (2 ^ K) × ZMod (2 ^ K) → QZ :=
  fun p => ((((u * (p.1.val : ℤ) ^ 2 + v * (p.1.val : ℤ) * (p.2.val : ℤ) +
      s * (p.2.val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : QZ)

lemma binForm_eq_binFormZ (K : ℕ) (u v s : ℤ) :
    binForm K u v s = binFormZ K (u : ZMod (2 ^ K)) (v : ZMod (2 ^ K)) (s : ZMod (2 ^ K)) := by
  funext p
  unfold binForm binFormZ
  rw [QZ.coe_div_eq_zmodToQZ]
  congr 1
  push_cast
  simp [ZMod.natCast_zmod_val]


section ZmodToQZLemmas

@[simp] lemma zmodToQZ_zero (K : ℕ) : zmodToQZ K 0 = 0 := by
  unfold zmodToQZ
  simp

lemma zmodToQZ_add (K : ℕ) (a b : ZMod (2 ^ K)) :
    zmodToQZ K (a + b) = zmodToQZ K a + zmodToQZ K b := by
  have hsum : (((((((a.val : ℤ) + (b.val : ℤ)) : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) =
      zmodToQZ K (a + b) := by
    rw [QZ.coe_div_eq_zmodToQZ]
    push_cast
    simp
  rw [← hsum]
  unfold zmodToQZ
  rw [← AddCircle.coe_add]
  congr 1
  push_cast
  ring

lemma zmodToQZ_neg (K : ℕ) (a : ZMod (2 ^ K)) :
    zmodToQZ K (-a) = - zmodToQZ K a := by
  have h := zmodToQZ_add K a (-a)
  rw [add_neg_cancel, zmodToQZ_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma zmodToQZ_sub (K : ℕ) (a b : ZMod (2 ^ K)) :
    zmodToQZ K (a - b) = zmodToQZ K a - zmodToQZ K b := by
  rw [sub_eq_add_neg, zmodToQZ_add, zmodToQZ_neg, sub_eq_add_neg]

end ZmodToQZLemmas

section BinFormQuadratic

/-- The polar form of a binary form over `ℤ/2^K`. -/
lemma polar_binFormZ (K : ℕ) (U V S : ZMod (2 ^ K))
    (x y : ZMod (2 ^ K) × ZMod (2 ^ K)) :
    polar (binFormZ K U V S) x y =
      zmodToQZ K (2 * U * x.1 * y.1 + V * (x.1 * y.2 + x.2 * y.1) +
        2 * S * x.2 * y.2) := by
  unfold polar binFormZ
  simp only [Prod.fst_add, Prod.snd_add]
  have hQ : zmodToQZ K (U * (x.1 + y.1) ^ 2 + V * (x.1 + y.1) * (x.2 + y.2) +
        S * (x.2 + y.2) ^ 2) =
      zmodToQZ K (U * x.1 ^ 2 + V * x.1 * x.2 + S * x.2 ^ 2) +
        zmodToQZ K (U * y.1 ^ 2 + V * y.1 * y.2 + S * y.2 ^ 2) +
        zmodToQZ K (2 * U * x.1 * y.1 + V * (x.1 * y.2 + x.2 * y.1) +
          2 * S * x.2 * y.2) := by
    rw [← zmodToQZ_add, ← zmodToQZ_add]
    congr 1
    ring
  rw [hQ]
  abel

lemma isQuadraticForm_binFormZ (K : ℕ) (U V S : ZMod (2 ^ K)) :
    IsQuadraticForm (binFormZ K U V S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold binFormZ
    simp
  · intro x
    unfold binFormZ
    simp only [Prod.fst_neg, Prod.snd_neg]
    congr 1
    ring
  · intro x y z
    rw [polar_binFormZ, polar_binFormZ, polar_binFormZ]
    simp only [Prod.fst_add, Prod.snd_add]
    rw [← zmodToQZ_add]
    congr 1
    ring
  · intro x y z
    rw [polar_binFormZ, polar_binFormZ, polar_binFormZ]
    simp only [Prod.fst_add, Prod.snd_add]
    rw [← zmodToQZ_add]
    congr 1
    ring

lemma isQuadraticForm_binForm (K : ℕ) (u v s : ℤ) :
    IsQuadraticForm (binForm K u v s) := by
  rw [binForm_eq_binFormZ]
  exact isQuadraticForm_binFormZ K (u : ZMod (2 ^ K)) (v : ZMod (2 ^ K)) (s : ZMod (2 ^ K))

end BinFormQuadratic

section ZmodToQZZero

lemma zmodToQZ_eq_zero_iff (K : ℕ) (z : ZMod (2 ^ K)) :
    zmodToQZ K z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h0 : ((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : QZ) = 0 := by simp
    rw [← h0] at h
    have hz : (z.val : ZMod (2 ^ K)) = 0 := by
      simpa using (QZ.coe_div_pow_eq_iff Nat.prime_two (a := (z.val : ℤ)) (b := 0)).mp h
    haveI : NeZero (2 ^ K) := ⟨pow_ne_zero K (by norm_num)⟩
    rwa [ZMod.natCast_zmod_val] at hz
  · intro h
    rw [h]
    simp

end ZmodToQZZero

end CyclicGaussSum
end WP3b
end GaussSum

/-! # Paper A §5: Obstructions -/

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

/-- A finite metric group, bundled with its underlying finite abelian group. -/
structure FMG where
  A : Type
  [addGroup : AddCommGroup A]
  [fintype : Fintype A]
  q : A → QZ
  hq : IsFiniteMetricGroup q

attribute [instance] FMG.addGroup FMG.fintype

namespace FMG

/-- Orthogonal sum of two finite metric groups. -/
@[reducible] def orth (f g : FMG) : FMG where
  A := f.A × g.A
  q := PaperA.orth f.q g.q
  hq := ⟨isQuadraticForm_orth f.hq.1 g.hq.1,
         isNonDegenerate_orth f.hq.1 g.hq.1 f.hq.2 g.hq.2⟩

end FMG

/-- **Theorem O1** (Paper A §5): there is no additive map `s : Met → ℤ` with
`s(A,q) ≡ c(A,q) (mod 8)`.  The counterexample uses `x = (ℤ/3, x²/3)` and
`y = (ℤ/3, 2x²/3)`: `x ⊕ x ≅ y ⊕ y` while `c(x) = 2` and `c(y) = 6`. -/
theorem O1_no_additive_integer_lift :
    ¬ ∃ s : FMG → ℤ,
      (∀ f g : FMG, s (FMG.orth f g) = s f + s g) ∧
      (∀ f g : FMG, Isometric f.q g.q → s f = s g) ∧
      (∀ f : FMG, ∀ c : ZMod 8, HasPhase f.q c → (s f : ZMod 8) = c) := by
  rintro ⟨s, hadd, hcongr, hphase⟩
  let x : FMG :=
    { A := ZMod 3
      q := cyclicForm 3 1 1
      hq := isFiniteMetricGroup_cyclicForm_three_one }
  let y : FMG :=
    { A := ZMod 3
      q := cyclicForm 3 1 2
      hq := isFiniteMetricGroup_cyclicForm_three_two }
  have hx : (s x : ZMod 8) = 2 := hphase x 2 hasPhase_cyclicForm_three_one
  have hy : (s y : ZMod 8) = 6 := hphase y 6 hasPhase_cyclicForm_three_two
  have hiso : Isometric (FMG.orth x x).q (FMG.orth y y).q := O311_sq_iso_O312_sq
  have h1 : s (FMG.orth x x) = s x + s x := hadd x x
  have h2 : s (FMG.orth y y) = s y + s y := hadd y y
  have h3 : s (FMG.orth x x) = s (FMG.orth y y) := hcongr _ _ hiso
  have hxy : s x = s y := by
    have h4 : s x + s x = s y + s y := by rw [← h1, h3, h2]
    omega
  rw [hxy] at hx
  have h26 : (2 : ZMod 8) = 6 := hx.symm.trans hy
  exact absurd h26 (by decide)

/-! ## Proposition O2: anti-isometries -/

/-- An anti-isometry of a quadratic form: an additive automorphism negating `q`. -/
def IsAntiIsometry {A : Type*} [AddCommGroup A] (q : A → QZ) (e : A ≃+ A) : Prop :=
  ∀ x, q (e x) = - q x

lemma isometric_neg_iff_anti_isometry {A : Type*} [AddCommGroup A] (q : A → QZ) :
    Isometric q (-q) ↔ ∃ e : A ≃+ A, IsAntiIsometry q e := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, fun x => ?_⟩
    have h := he x
    simp only [Pi.neg_apply] at h
    exact neg_eq_iff_eq_neg.mp h
  · rintro ⟨e, he⟩
    refine ⟨e, fun x => ?_⟩
    simp only [Pi.neg_apply]
    rw [he x, neg_neg]

lemma isFiniteMetricGroup_neg {A : Type*} [AddCommGroup A] {q : A → QZ}
    (hq : IsFiniteMetricGroup q) : IsFiniteMetricGroup (-q) := by
  obtain ⟨hform, hnd⟩ := hq
  have hpolar : ∀ x y : A, polar (-q) x y = - polar q x y := by
    intro x y
    simp only [polar, Pi.neg_apply]
    abel
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [hform.map_zero]
  · intro x
    simp [hform.map_neg]
  · intro x y z
    rw [hpolar, hpolar, hpolar, hform.polar_add_left]
    abel
  · intro x y z
    rw [hpolar, hpolar, hpolar, hform.polar_add_right]
    abel
  · intro x hx
    apply hnd x
    intro y
    have h := hx y
    rw [hpolar] at h
    exact neg_eq_zero.mp h

/-- **Proposition O2(3)** (Paper A §5): a real finite metric group has `2c = 0`. -/
theorem O2_phase_two_mul_eq_zero {A : Type*} [AddCommGroup A] [Fintype A]
    {q : A → QZ} (hq : IsFiniteMetricGroup q)
    (hreal : ∃ e : A ≃+ A, IsAntiIsometry q e) {c : ZMod 8} (hc : HasPhase q c) :
    2 * c = 0 := by
  obtain ⟨e, he⟩ := hreal
  have hqneg : IsFiniteMetricGroup (-q) := isFiniteMetricGroup_neg hq
  have h1 : HasPhase (-q) c := by
    apply hasPhase_congr e ?_ hc
    intro x
    simp only [Pi.neg_apply]
    rw [he x, neg_neg]
  have h2 : HasPhase (-q) (-c) := hasPhase_neg hc
  have hceq : c = -c := hasPhase_unique hqneg h1 h2
  have h : c + c = 0 := by
    have h' : c + c = c + (-c) := congrArg (fun z => c + z) hceq
    simpa using h'
  calc (2 : ZMod 8) * c = c + c := by ring
    _ = 0 := h

theorem O2_phase_eq_zero_or_four {A : Type*} [AddCommGroup A] [Fintype A]
    {q : A → QZ} (hq : IsFiniteMetricGroup q)
    (hreal : ∃ e : A ≃+ A, IsAntiIsometry q e) {c : ZMod 8} (hc : HasPhase q c) :
    c = 0 ∨ c = 4 := by
  have h := O2_phase_two_mul_eq_zero hq hreal hc
  have key : ∀ c : ZMod 8, (2 : ZMod 8) * c = 0 → c = 0 ∨ c = 4 := by decide
  exact key c h

theorem O2_no_anti_isometry_of_phase {A : Type*} [AddCommGroup A] [Fintype A]
    {q : A → QZ} (hq : IsFiniteMetricGroup q) {c : ZMod 8} (hc : HasPhase q c)
    (h0 : c ≠ 0) (h4 : c ≠ 4) :
    ¬ ∃ e : A ≃+ A, IsAntiIsometry q e := by
  rintro hreal
  rcases O2_phase_eq_zero_or_four hq hreal hc with h | h
  · exact h0 h
  · exact h4 h

/-! ## Real signature and the balance forced by an anti-isometry -/

/-- An anti-isometry of a real quadratic space forces `sigPos = sigNeg` (i.e. `p = q`). -/
theorem sigPos_eq_sigNeg_of_equiv_neg {M : Type*} [AddCommGroup M] [Module ℝ M]
    (Q : QuadraticForm ℝ M) (h : Q.Equivalent (-Q)) : sigPos Q = sigNeg Q := by
  change sigPos Q = sigPos (-Q)
  exact h.sigPos_eq

/-- An anti-isometry of `V(L)` forces the signature of `L` to vanish. -/
theorem realSignature_eq_zero_of_anti_isometry {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ)
    (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (h : ∀ v, realForm G (e v) = - realForm G v) :
    realSignature G = 0 := by
  have hEq : (realForm G).Equivalent (-(realForm G)) := by
    refine ⟨QuadraticMap.IsometryEquiv.mk e ?_⟩
    intro v
    show - realForm G (e v) = realForm G v
    rw [h v]
    ring
  have hp : sigPos (realForm G) = sigNeg (realForm G) :=
    sigPos_eq_sigNeg_of_equiv_neg (realForm G) hEq
  unfold realSignature realSigPos realSigNeg
  rw [hp]
  simp

/-- Congruence invariance of `M ↦ Mᵀ M`-type quadratic forms over `ℝ`. -/
lemma toQuadraticForm'_comp_real {n : ℕ} (M J : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    Matrix.toQuadraticForm' (Jᵀ * M * J) v = Matrix.toQuadraticForm' M (J *ᵥ v) := by
  have hcomp := Matrix.toLinearMap₂'_comp (R := ℝ) M J J
  have h2 := congrArg (fun f => f v v) hcomp
  simp only [LinearMap.compl₁₂_apply, Matrix.toLin'_apply] at h2
  exact h2.symm

/-- A real anti-isometry `Jᵀ M J = -M` with `J` invertible forces the signature of the
integer Gram matrix `G` (where `M = G.map cast`) to vanish. -/
theorem realSignature_eq_zero_of_real_congruence_neg {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ)
    (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J.det ≠ 0)
    (h : Jᵀ * (G.map (fun x : ℤ => (x : ℝ))) * J =
      -(G.map (fun x : ℤ => (x : ℝ)))) :
    realSignature G = 0 := by
  let M : Matrix (Fin n) (Fin n) ℝ := G.map (fun x : ℤ => (x : ℝ))
  have hinj : Function.Injective J.mulVecLin := Matrix.mulVec_injective_of_det_ne_zero hJ
  have hbij : Function.Bijective J.mulVecLin :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofBijective J.mulVecLin hbij
  change Jᵀ * M * J = -M at h
  refine realSignature_eq_zero_of_anti_isometry G e ?_
  intro v
  change realForm G (J *ᵥ v) = - realForm G v
  have hcong2 : realForm (-G) v = realForm G (J *ᵥ v) := by
    have h1 := toQuadraticForm'_comp_real M J v
    rw [h] at h1
    have hleft : Matrix.toQuadraticForm' (-M) v = realForm (-G) v := by
      have hM : (-G).map (fun x : ℤ => (x : ℝ)) = -M := by
        ext i j
        simp [M]
      rw [realForm, hM]
    rw [hleft] at h1
    exact h1
  rw [← hcong2, realForm_neg]
  simp

/-- An integer anti-isometry `Pᵀ G P = -G` forces the signature of `G` to vanish. -/
theorem realSignature_eq_zero_of_congruence_neg {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ)
    (P : Matrix (Fin n) (Fin n) ℤ) (hP : P.det ≠ 0) (h : Pᵀ * G * P = -G) :
    realSignature G = 0 := by
  have hc := realSignature_congruence P G hP
  rw [h, realSignature_neg] at hc
  linarith

namespace EvenGram

variable {n : ℕ}

noncomputable def sigPos (D : EvenGram n) : ℕ := realSigPos D.G
noncomputable def sigNeg (D : EvenGram n) : ℕ := realSigNeg D.G
noncomputable def signature (D : EvenGram n) : ℤ := realSignature D.G
noncomputable def signatureMod8 (D : EvenGram n) : ZMod 8 := (D.signature : ZMod 8)

def neg (D : EvenGram n) : EvenGram n where
  G := -D.G
  isSymm := by
    show (-D.G)ᵀ = -D.G
    rw [Matrix.transpose_neg, D.isSymm.eq]
  even_diag := fun i => by
    obtain ⟨k, hk⟩ := D.even_diag i
    exact ⟨-k, by simp [hk]⟩
  det_ne_zero := by
    rw [Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) D.det_ne_zero

@[simp] lemma neg_G (D : EvenGram n) : D.neg.G = -D.G := rfl

theorem signature_neg (D : EvenGram n) : D.neg.signature = - D.signature := by
  simp [signature, neg_G, realSignature_neg]

theorem signature_congruence (D : EvenGram n) (P : Matrix (Fin n) (Fin n) ℤ)
    (hP : P.det ≠ 0) : realSignature (Pᵀ * D.G * P) = D.signature :=
  realSignature_congruence P D.G hP

end EvenGram

/-- **Proposition O2(2)** (Paper A §5): if `c = 4`, then every even lattice `L`
realising `(A,q)` has `σ(L) ≡ 4 (mod 8)` — assuming Milgram's congruence
`σ(L) ≡ c(A_L,q_L) (mod 8)` for this lattice, which is not proved in the current
formalisation. -/
theorem O2_signature_mod8_eq_four {n : ℕ} (D : EvenGram n)
    {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hq : IsFiniteMetricGroup q) (hreal : Isometric (discForm D) q)
    {c : ZMod 8} (hc : HasPhase q c) (hc4 : c = 4)
    (hmil : HasPhase (discForm D) D.signatureMod8) :
    D.signatureMod8 = 4 ∧ D.signature ≠ 0 := by
  obtain ⟨e, he⟩ := hreal
  have hDc : HasPhase (discForm D) c := by
    have h' : ∀ y : A, discForm D (e.symm y) = q y := by
      intro y
      have h := he (e.symm y)
      rw [e.apply_symm_apply] at h
      exact h.symm
    exact hasPhase_congr e.symm h' hc
  have huniq := hasPhase_unique (discForm_isFiniteMetricGroup D) hmil hDc
  have hsig : D.signatureMod8 = 4 := by
    rw [huniq, hc4]
  refine ⟨hsig, ?_⟩
  intro hzero
  have h0 : D.signatureMod8 = 0 := by
    simp [EvenGram.signatureMod8, hzero]
  rw [h0] at hsig
  exact absurd hsig (by decide)

theorem O2_not_isometric_neg {n : ℕ} (D : EvenGram n)
    {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hq : IsFiniteMetricGroup q) (hreal : Isometric (discForm D) q)
    {c : ZMod 8} (hc : HasPhase q c) (hc4 : c = 4)
    (hmil : HasPhase (discForm D) D.signatureMod8) :
    ¬ ∃ P : Matrix (Fin n) (Fin n) ℤ, P.det ≠ 0 ∧ Pᵀ * D.G * P = -D.G := by
  have hne := (O2_signature_mod8_eq_four D hq hreal hc hc4 hmil).2
  rintro ⟨P, hP, hconj⟩
  exact hne (realSignature_eq_zero_of_congruence_neg D.G P hP hconj)

theorem O2_no_anti_isometry_V {n : ℕ} (D : EvenGram n)
    {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hq : IsFiniteMetricGroup q) (hreal : Isometric (discForm D) q)
    {c : ZMod 8} (hc : HasPhase q c) (hc4 : c = 4)
    (hmil : HasPhase (discForm D) D.signatureMod8) :
    ¬ ∃ e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ),
      ∀ v, realForm D.G (e v) = - realForm D.G v := by
  have hne := (O2_signature_mod8_eq_four D hq hreal hc hc4 hmil).2
  rintro ⟨e, he⟩
  exact hne (realSignature_eq_zero_of_anti_isometry D.G e he)

/-! ## Minimal `c = 4` examples (Paper A §5, after Proposition O2) -/

lemma QZ.neg_coe_div {a : ℤ} {d : ℝ} :
    - ((((a : ℝ) / d : ℝ)) : QZ) = (((((-a : ℤ) : ℝ) / d : ℝ)) : QZ) := by
  rw [← AddCircle.coe_neg]
  congr 1
  push_cast
  ring

def qF1Num (x : ZMod 2 × ZMod 2) : ℤ :=
  (x.1.val : ℤ) ^ 2 + (x.1.val : ℤ) * (x.2.val : ℤ) + (x.2.val : ℤ) ^ 2

noncomputable def qF1 (x : ZMod 2 × ZMod 2) : QZ :=
  ((((qF1Num x : ℝ) / ((2 : ℝ) ^ 1) : ℝ)) : QZ)

lemma qF1Num_zero_zero : qF1Num (0, 0) = 0 := by decide
lemma qF1Num_one_zero : qF1Num (1, 0) = 1 := by decide
lemma qF1Num_zero_one : qF1Num (0, 1) = 1 := by decide
lemma qF1Num_one_one : qF1Num (1, 1) = 3 := by decide

lemma qF1_self_neg (x : ZMod 2 × ZMod 2) : qF1 x = - qF1 x := by
  unfold qF1
  rw [QZ.neg_coe_div (a := qF1Num x), QZ.coe_div_two_pow_eq_iff (K := 1)]
  simp only [qF1Num]
  revert x
  decide

lemma sum_zmod2_prod (f : ZMod 2 × ZMod 2 → ℂ) :
    ∑ x : ZMod 2 × ZMod 2, f x = f (0, 0) + f (1, 0) + f (0, 1) + f (1, 1) := by
  rw [Fintype.sum_prod_type]
  simp only [sum_zmod_two, Finset.sum_add_distrib]
  ring

lemma cexp_half : cexp ((((1 : ℤ) : ℝ) / ((2 : ℝ) ^ 1) : ℝ) : QZ) = -1 := by
  have hd : (((1 : ℤ) : ℝ) / ((2 : ℝ) ^ 1) : ℝ) = (1 / 2 : ℝ) := by norm_num
  rw [hd, cexp, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have h : (((2 * Real.pi / 1 * (1 / 2 : ℝ) : ℝ)) : ℂ) * Complex.I = Real.pi * Complex.I := by
    push_cast
    field_simp
  rw [h, Complex.exp_pi_mul_I]

lemma gaussSum_qF1 : gaussSum qF1 = -2 := by
  unfold gaussSum
  rw [sum_zmod2_prod]
  have h00 : cexp (qF1 (0, 0)) = 1 := by
    have h : qF1 (0, 0) = 0 := by
      unfold qF1
      rw [qF1Num_zero_zero]
      simp
    rw [h, cexp_zero]
  have h10 : cexp (qF1 (1, 0)) = -1 := by
    have h : qF1 (1, 0) = ((((1 : ℤ) : ℝ) / ((2 : ℝ) ^ 1) : ℝ) : QZ) := by
      unfold qF1
      rw [qF1Num_one_zero]
    rw [h, cexp_half]
  have h01 : cexp (qF1 (0, 1)) = -1 := by
    have h : qF1 (0, 1) = ((((1 : ℤ) : ℝ) / ((2 : ℝ) ^ 1) : ℝ) : QZ) := by
      unfold qF1
      rw [qF1Num_zero_one]
    rw [h, cexp_half]
  have h11 : cexp (qF1 (1, 1)) = -1 := by
    have h : qF1 (1, 1) = ((((1 : ℤ) : ℝ) / ((2 : ℝ) ^ 1) : ℝ) : QZ) := by
      unfold qF1
      rw [qF1Num_one_one, QZ.coe_div_two_pow_eq_iff (K := 1)]
      decide
    rw [h, cexp_half]
  rw [h00, h10, h01, h11]
  ring

lemma tau_qF1 : tau qF1 = -1 := by
  rw [tau, gaussSum_qF1]
  have hcard : Fintype.card (ZMod 2 × ZMod 2) = 4 := by
    simp [Fintype.card_prod, ZMod.card]
  rw [hcard]
  have hsqrt : (Real.sqrt ((4 : ℕ) : ℝ) : ℂ) = 2 := by
    have h4 : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hsqrt]
  norm_num

lemma hasPhase_qF1 : HasPhase qF1 4 := by
  rw [HasPhase, tau_qF1]
  rw [show ((4 : ZMod 8).val) = 4 by decide, zeta8_pow_four]

lemma qF1_identity_anti_isometry :
    IsAntiIsometry qF1 (AddEquiv.refl (ZMod 2 × ZMod 2)) := by
  intro x
  simpa using qF1_self_neg x

lemma qF1_eq_binForm : qF1 = binForm 1 1 1 1 := by
  funext p
  simp [qF1, qF1Num, binForm]

lemma isQuadraticForm_qF1 : IsQuadraticForm qF1 := by
  rw [qF1_eq_binForm]
  exact isQuadraticForm_binForm 1 1 1 1

lemma isNonDegenerate_qF1 : IsNonDegenerate qF1 := by
  have hform : qF1 = binFormZ 1 ((1 : ℤ) : ZMod (2 ^ 1)) ((1 : ℤ) : ZMod (2 ^ 1))
      ((1 : ℤ) : ZMod (2 ^ 1)) := by
    rw [← binForm_eq_binFormZ, qF1_eq_binForm]
  have h1cast : ((1 : ℤ) : ZMod (2 ^ 1)) = 1 := by norm_num
  rw [h1cast] at hform
  rw [hform]
  intro x hx
  have h1 : zmodToQZ 1 (2 * x.1 + x.2) = 0 := by
    have h : polar (binFormZ 1 (1 : ZMod (2 ^ 1)) (1 : ZMod (2 ^ 1)) (1 : ZMod (2 ^ 1)))
        x (1, 0) = 0 := by simpa using hx (1, 0)
    rw [polar_binFormZ] at h
    simpa using h
  have h2 : zmodToQZ 1 (x.1 + 2 * x.2) = 0 := by
    have h : polar (binFormZ 1 (1 : ZMod (2 ^ 1)) (1 : ZMod (2 ^ 1)) (1 : ZMod (2 ^ 1)))
        x (0, 1) = 0 := by simpa using hx (0, 1)
    rw [polar_binFormZ] at h
    simpa using h
  have h1' : 2 * x.1 + x.2 = 0 := (zmodToQZ_eq_zero_iff 1 _).mp h1
  have h2' : x.1 + 2 * x.2 = 0 := (zmodToQZ_eq_zero_iff 1 _).mp h2
  have h3 : (3 : ZMod (2 ^ 1)) * x.1 = 0 := by
    linear_combination 2 * h1' - h2'
  have hcop : Nat.Coprime 3 (2 ^ 1) := (by norm_num : Nat.Coprime 3 2).pow_right 1
  have hu : IsUnit (3 : ZMod (2 ^ 1)) := (ZMod.isUnit_iff_coprime 3 (2 ^ 1)).mpr hcop
  have hx1 : x.1 = 0 := (IsUnit.mul_right_eq_zero hu).mp h3
  have hx2 : x.2 = 0 := by
    rw [hx1, mul_zero, zero_add] at h1'
    exact h1'
  exact Prod.ext hx1 hx2

lemma isFiniteMetricGroup_qF1 : IsFiniteMetricGroup qF1 :=
  ⟨isQuadraticForm_qF1, isNonDegenerate_qF1⟩

/-- The form `(x² + y²)/3` on `(ℤ/3)²`. -/
def q31Num (x : ZMod 3 × ZMod 3) : ℤ :=
  (x.1.val : ℤ) ^ 2 + (x.2.val : ℤ) ^ 2

noncomputable def q31 : ZMod 3 × ZMod 3 → QZ :=
  orth (cyclicForm 3 1 1) (cyclicForm 3 1 1)

lemma q31_apply (x : ZMod 3 × ZMod 3) :
    q31 x = ((((q31Num x : ℝ) / ((3 : ℝ) ^ 1) : ℝ)) : QZ) := by
  simp only [q31, orth, cyclicForm, one_mul, q31Num]
  rw [QZ.coe_div_add_pow 3 1]
  congr 1

/-- An anti-isometry of order `4`: `(x,y) ↦ (x+y, x-y)`. -/
def J4Equiv : (ZMod 3 × ZMod 3) ≃+ (ZMod 3 × ZMod 3) where
  toFun p := (p.1 + p.2, p.1 - p.2)
  invFun p := (2 * (p.1 + p.2), 2 * (p.1 - p.2))
  left_inv := by decide
  right_inv := by decide
  map_add' p q := by
    apply Prod.ext <;> dsimp <;> ring

/-- An anti-isometry of order `8`: `(x,y) ↦ (x+y, -x+y)`. -/
def J8Equiv : (ZMod 3 × ZMod 3) ≃+ (ZMod 3 × ZMod 3) where
  toFun p := (p.1 + p.2, -p.1 + p.2)
  invFun p := (2 * p.1 - 2 * p.2, 2 * p.1 + 2 * p.2)
  left_inv := by decide
  right_inv := by decide
  map_add' p q := by
    apply Prod.ext <;> dsimp <;> ring

lemma QZ.coe_div_three_iff {a b : ℤ} :
    ((((a : ℝ) / ((3 : ℝ) ^ 1) : ℝ)) : QZ) = ((((b : ℝ) / ((3 : ℝ) ^ 1) : ℝ)) : QZ)
      ↔ (a : ZMod 3) = (b : ZMod 3) := by
  have h : ((3 : ℝ) ^ 1) = ((3 : ℕ) : ℝ) := by norm_num
  rw [h]
  exact QZ.coe_div_eq_iff (by norm_num : (3 : ℕ) ≠ 0)

lemma q31_anti_J4 : IsAntiIsometry q31 J4Equiv := by
  intro x
  rw [q31_apply (J4Equiv x), q31_apply x, QZ.neg_coe_div (a := q31Num x),
    QZ.coe_div_three_iff]
  dsimp only [q31Num, J4Equiv]
  revert x
  decide

lemma q31_anti_J8 : IsAntiIsometry q31 J8Equiv := by
  intro x
  rw [q31_apply (J8Equiv x), q31_apply x, QZ.neg_coe_div (a := q31Num x),
    QZ.coe_div_three_iff]
  dsimp only [q31Num, J8Equiv]
  revert x
  decide

lemma J4_iterate_two : ∀ x : ZMod 3 × ZMod 3, J4Equiv (J4Equiv x) = -x := by
  intro x
  dsimp only [J4Equiv]
  revert x
  decide

lemma J4_iterate_four : ∀ x : ZMod 3 × ZMod 3,
    J4Equiv (J4Equiv (J4Equiv (J4Equiv x))) = x := by
  intro x
  simp only [J4_iterate_two, neg_neg]

lemma J4_not_identity_two : ¬ (∀ x : ZMod 3 × ZMod 3, J4Equiv (J4Equiv x) = x) := by
  decide

lemma J8_iterate_four : ∀ x : ZMod 3 × ZMod 3,
    J8Equiv (J8Equiv (J8Equiv (J8Equiv x))) = -x := by
  intro x
  dsimp only [J8Equiv]
  revert x
  decide

lemma J8_iterate_eight : ∀ x : ZMod 3 × ZMod 3,
    J8Equiv (J8Equiv (J8Equiv (J8Equiv (J8Equiv (J8Equiv (J8Equiv (J8Equiv x))))))) = x := by
  intro x
  dsimp only [J8Equiv]
  revert x
  decide

lemma J8_not_identity_four : ¬ (∀ x : ZMod 3 × ZMod 3,
    J8Equiv (J8Equiv (J8Equiv (J8Equiv x))) = x) := by
  decide

/-- The form `Σ x_i²/4` on `(ℤ/2)^4`. -/
def q24Num (x : Fin 4 → ZMod 2) : ℤ :=
  ∑ i : Fin 4, ((x i).val : ℤ) ^ 2

noncomputable def q24 (x : Fin 4 → ZMod 2) : QZ :=
  ((((q24Num x : ℝ) / ((2 : ℝ) ^ 2) : ℝ)) : QZ)

/-- The matrix `I + 11ᵀ` over `F₂`: `(Jx)_i = x_i + Σ_j x_j`. -/
def J24Fun (x : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 :=
  fun i => x i + ∑ j, x j

lemma J24Fun_apply_self : ∀ x : Fin 4 → ZMod 2, J24Fun (J24Fun x) = x := by
  decide

/-- The involution `I + 11ᵀ` on `(ℤ/2)^4`. -/
def J24Equiv : (Fin 4 → ZMod 2) ≃+ (Fin 4 → ZMod 2) where
  toFun := J24Fun
  invFun := J24Fun
  left_inv := J24Fun_apply_self
  right_inv := J24Fun_apply_self
  map_add' x y := by
    funext i
    simp only [J24Fun, Pi.add_apply, Finset.sum_add_distrib]
    abel

lemma q24_anti_J24 : IsAntiIsometry q24 J24Equiv := by
  intro x
  unfold q24
  rw [QZ.neg_coe_div (a := q24Num x), QZ.coe_div_two_pow_eq_iff (K := 2)]
  dsimp only [q24Num, J24Equiv]
  revert x
  decide


/-! ## The active boundary sign (arithmetic part of Lemma bdsign) -/

/-- **Lemma bdsign (active boundary sign)** (Paper A §4), arithmetic part:
if `t_+ + t_- = ℓ` and `t_+ - t_- ≡ c (mod 8)` with `t_± ≥ 0`, then `ℓ - c` is even
and `t_-` and `(ℓ - c)/2` have the same parity — so `(-1)^{t_-} = (-1)^{(ℓ-c)/2}`. -/
theorem bdsign_active_boundary (tp tm l c : ℤ) (htp : 0 ≤ tp) (htm : 0 ≤ tm)
    (hsum : tp + tm = l) (hcong : (tp - tm) % 8 = c % 8) :
    (l - c) % 2 = 0 ∧ (tm : ZMod 2) = (((l - c) / 2 : ℤ) : ZMod 2) := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, c = tp - tm + 8 * k := by
    refine ⟨c / 8 - (tp - tm) / 8, ?_⟩
    have h1 := Int.emod_add_mul_ediv (tp - tm) 8
    have h2 := Int.emod_add_mul_ediv c 8
    rw [← hcong] at h2
    linear_combination h1 - h2
  have htwo : l - c = 2 * (tm - 4 * k) := by
    rw [← hsum, hk]
    ring
  have hdiv : (l - c) / 2 = tm - 4 * k := by
    rw [htwo]
    exact Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)
  have hpar : (l - c) % 2 = 0 := by
    rw [← Int.dvd_iff_emod_eq_zero]
    exact ⟨tm - 4 * k, by linarith [htwo]⟩
  refine ⟨hpar, ?_⟩
  rw [hdiv]
  push_cast
  have h4 : (4 : ZMod 2) = 0 := by decide
  rw [h4]
  simp

/-! ## §4 lower bound: the rank of a lattice is at least `ℓ(A)` -/

/-- The subgroup of `p`-multiples in an abelian group `A`. -/
def pMulSubgroup (p : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup A :=
  AddMonoidHom.range ((p : ℕ) • AddMonoidHom.id A)

lemma mem_pMulSubgroup {p : ℕ} {A : Type*} [AddCommGroup A] {x : A} :
    x ∈ pMulSubgroup p A ↔ ∃ y : A, p • y = x := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, by simpa using hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, by simp⟩

noncomputable def quotPModule (p : ℕ) (A : Type*) [AddCommGroup A] :
    Module (ZMod p) (A ⧸ pMulSubgroup p A) :=
  QuotientAddGroup.zmodModule (n := p) (H := pMulSubgroup p A)
    (fun x => mem_pMulSubgroup.mpr ⟨x, rfl⟩)

/-- `ℓ_p(A) = dim_{F_p}(A/pA)`, the length of the `p`-primary part. -/
noncomputable def ellP (p : ℕ) [Fact p.Prime] (A : Type*) [AddCommGroup A] [Fintype A] : ℕ :=
  letI := quotPModule p A
  Module.finrank (ZMod p) (A ⧸ pMulSubgroup p A)

/-- If `A` is a quotient of `ℤⁿ`, then `ℓ_p(A) ≤ n` for every prime `p`. -/
theorem ellP_le_of_surjective {p : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A] [Fintype A]
    {n : ℕ} (φ : (Fin n → ℤ) →+ A) (hφ : Function.Surjective φ) :
    ellP p A ≤ n := by
  classical
  letI : Module (ZMod p) (A ⧸ pMulSubgroup p A) := quotPModule p A
  let q : A →+ A ⧸ pMulSubgroup p A := QuotientAddGroup.mk' (pMulSubgroup p A)
  let v : Fin n → A ⧸ pMulSubgroup p A := fun i => q (φ (Pi.single i (1 : ℤ)))
  have hspan : Submodule.span (ZMod p) (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro b _
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective (s := pMulSubgroup p A) b
    obtain ⟨u, rfl⟩ := hφ a
    have hu : u = ∑ i : Fin n, Pi.single i (u i) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hsingle : ∀ i : Fin n, (Pi.single i (u i) : Fin n → ℤ) = u i • Pi.single i (1 : ℤ) := by
      intro i
      funext j
      by_cases h : j = i <;> simp [Pi.smul_apply, Pi.single_apply, h]
    have hb_eq : q (φ u) = ∑ i : Fin n, (u i : ZMod p) • v i := by
      calc q (φ u) = q (φ (∑ i : Fin n, Pi.single i (u i))) :=
              congrArg (fun w => q (φ w)) hu
        _ = q (∑ i : Fin n, φ (Pi.single i (u i))) := by rw [map_sum]
        _ = ∑ i : Fin n, q (φ (Pi.single i (u i))) := by rw [map_sum]
        _ = ∑ i : Fin n, (u i : ZMod p) • v i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hsingle i]
            simp only [map_zsmul]
            exact (Int.cast_smul_eq_zsmul (R := ZMod p) (u i) (v i)).symm
    change q (φ u) ∈ Submodule.span (ZMod p) (Set.range v)
    rw [hb_eq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hle := finrank_le_of_span_eq_top (R := ZMod p) hspan
  simpa [ellP] using hle

theorem ellP_discGroup_le {n : ℕ} (D : EvenGram n) (p : ℕ) [Fact p.Prime] :
    ellP p (discGroup D) ≤ n := by
  refine ellP_le_of_surjective (p := p) (φ := QuotientAddGroup.mk' (discRel D)) ?_
  intro x
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (s := discRel D) x
  exact ⟨v, by simpa [QuotientAddGroup.mk'_apply] using hv⟩

theorem ellP_congr {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    (p : ℕ) [Fact p.Prime] (e : A ≃+ B) : ellP p A = ellP p B := by
  classical
  letI : Module (ZMod p) (A ⧸ pMulSubgroup p A) := quotPModule p A
  letI : Module (ZMod p) (B ⧸ pMulSubgroup p B) := quotPModule p B
  have hmap : (pMulSubgroup p A).map (e : A →+ B) = pMulSubgroup p B := by
    ext y
    rw [AddSubgroup.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, rfl⟩ := mem_pMulSubgroup.mp hx
      exact mem_pMulSubgroup.mpr ⟨e z, by simp⟩
    · intro hy
      obtain ⟨z, hz⟩ := mem_pMulSubgroup.mp hy
      refine ⟨e.symm y, ?_, by simp⟩
      refine mem_pMulSubgroup.mpr ⟨e.symm z, ?_⟩
      apply e.injective
      rw [map_nsmul, e.apply_symm_apply, e.apply_symm_apply]
      exact hz
  let φ : (A ⧸ pMulSubgroup p A) ≃+ (B ⧸ pMulSubgroup p B) :=
    QuotientAddGroup.congr (pMulSubgroup p A) (pMulSubgroup p B) e hmap
  let φlin : (A ⧸ pMulSubgroup p A) ≃ₗ[ZMod p] (B ⧸ pMulSubgroup p B) :=
    { toFun := φ
      invFun := φ.symm
      left_inv := φ.left_inv
      right_inv := φ.right_inv
      map_add' := φ.map_add
      map_smul' := fun c x => ZMod.map_smul φ c x }
  exact φlin.finrank_eq

theorem ellP_le_of_isometric {n : ℕ} (D : EvenGram n)
    {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (h : Isometric (discForm D) q) (p : ℕ) [Fact p.Prime] :
    ellP p A ≤ n := by
  obtain ⟨e, _⟩ := h
  rw [← ellP_congr p e]
  exact ellP_discGroup_le D p

/-- `ℓ(A) = max_p ℓ_p(A)`, the maximal length of a primary part. -/
noncomputable def ell (A : Type*) [AddCommGroup A] [Fintype A] : ℕ :=
  (Finset.range (Fintype.card A + 1)).sup (fun p =>
    if hp : p.Prime then @ellP p ⟨hp⟩ A _ _ else 0)

lemma ellP_le_ell {A : Type*} [AddCommGroup A] [Fintype A] (p : ℕ) [Fact p.Prime] :
    ellP p A ≤ ell A := by
  by_cases hp : p ≤ Fintype.card A
  · have hmem : p ∈ Finset.range (Fintype.card A + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hp)
    have hval : (if h : p.Prime then @ellP p ⟨h⟩ A _ _ else 0) = ellP p A := by
      rw [dif_pos (Fact.out : p.Prime)]
    calc ellP p A = (if h : p.Prime then @ellP p ⟨h⟩ A _ _ else 0) := hval.symm
      _ ≤ ell A :=
        Finset.le_sup (f := fun q => if h : q.Prime then @ellP q ⟨h⟩ A _ _ else 0) hmem
  · have hgt : Fintype.card A < p := lt_of_not_ge hp
    have hzero : ellP p A = 0 := by
      classical
      letI : Module (ZMod p) (A ⧸ pMulSubgroup p A) := quotPModule p A
      have hsurj : Function.Surjective (fun y : A => p • y) := by
        apply Finite.injective_iff_surjective.mp
        intro x y hxy
        change p • x = p • y at hxy
        have hsub : p • (x - y) = 0 := by
          rw [smul_sub, hxy, sub_self]
        have hord : addOrderOf (x - y) ∣ p :=
          (addOrderOf_dvd_iff_nsmul_eq_zero).mpr hsub
        have hordA : addOrderOf (x - y) ∣ Fintype.card A := addOrderOf_dvd_card
        have hle : addOrderOf (x - y) ≤ Fintype.card A :=
          Nat.le_of_dvd Fintype.card_pos hordA
        rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ hord with h1 | hp'
        · exact sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h1)
        · omega
      have hsubsing : Subsingleton (A ⧸ pMulSubgroup p A) := by
        refine ⟨fun a b => ?_⟩
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
        obtain ⟨z, hz⟩ := hsurj (x - y)
        exact QuotientAddGroup.eq_iff_sub_mem.mpr (mem_pMulSubgroup.mpr ⟨z, hz⟩)
      have hfin : Module.finrank (ZMod p) (A ⧸ pMulSubgroup p A) = 0 :=
        Module.finrank_eq_zero_of_subsingleton (R := ZMod p) (M := A ⧸ pMulSubgroup p A)
      simpa [ellP] using hfin
    rw [hzero]
    exact Nat.zero_le _

/-- **Theorem sigspec(2) / lower bound of Theorem smin** (Paper A §4): an even lattice
`D : EvenGram n` whose discriminant form is isometric to `q` has rank `n ≥ ℓ(A)`. -/
theorem ell_le_of_isometric {n : ℕ} (D : EvenGram n)
    {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (h : Isometric (discForm D) q) : ell A ≤ n := by
  unfold ell
  refine Finset.sup_le fun p hp => ?_
  by_cases hprime : p.Prime
  · rw [dif_pos hprime]
    letI : Fact p.Prime := ⟨hprime⟩
    exact ellP_le_of_isometric D h p
  · rw [dif_neg hprime]
    exact Nat.zero_le n

end PaperA_Section5

end PaperA

#print axioms PaperA.O311_sq_iso_O312_sq
#print axioms PaperA.O1_no_additive_integer_lift
#print axioms PaperA.isometric_neg_iff_anti_isometry
#print axioms PaperA.O2_phase_two_mul_eq_zero
#print axioms PaperA.O2_phase_eq_zero_or_four
#print axioms PaperA.O2_no_anti_isometry_of_phase
#print axioms PaperA.sigPos_eq_sigNeg_of_equiv_neg
#print axioms PaperA.realSignature_eq_zero_of_anti_isometry
#print axioms PaperA.realSignature_eq_zero_of_congruence_neg
#print axioms PaperA.O2_signature_mod8_eq_four
#print axioms PaperA.O2_not_isometric_neg
#print axioms PaperA.O2_no_anti_isometry_V
#print axioms PaperA.qF1_self_neg
#print axioms PaperA.gaussSum_qF1
#print axioms PaperA.tau_qF1
#print axioms PaperA.hasPhase_qF1
#print axioms PaperA.qF1_identity_anti_isometry
#print axioms PaperA.isQuadraticForm_qF1
#print axioms PaperA.isNonDegenerate_qF1
#print axioms PaperA.isFiniteMetricGroup_qF1
#print axioms PaperA.q31_anti_J4
#print axioms PaperA.q31_anti_J8
#print axioms PaperA.J4_iterate_two
#print axioms PaperA.J4_iterate_four
#print axioms PaperA.J4_not_identity_two
#print axioms PaperA.J8_iterate_four
#print axioms PaperA.J8_iterate_eight
#print axioms PaperA.J8_not_identity_four
#print axioms PaperA.q24_anti_J24
#print axioms PaperA.hasPhase_cyclicForm_three_one
#print axioms PaperA.hasPhase_cyclicForm_three_two
#print axioms PaperA.ellP_le_of_surjective
#print axioms PaperA.ellP_discGroup_le
#print axioms PaperA.ellP_congr
#print axioms PaperA.ellP_le_of_isometric
#print axioms PaperA.ellP_le_ell
#print axioms PaperA.ell_le_of_isometric
#print axioms PaperA.bdsign_active_boundary
#print axioms PaperA.realSignature_eq_zero_of_real_congruence_neg
