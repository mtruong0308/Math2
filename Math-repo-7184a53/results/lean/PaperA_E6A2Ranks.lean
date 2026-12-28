/-
  Paper A (`results/tex/signature-mod8.tex`), §7: E₆/A₂ rank interpretations.

  Self-contained (imports Mathlib only).  Proves:
  * rank-two Gauss reduction / classification of positive definite binary even
    forms of determinant 3 (`Pure.norm_step`, `Pure.binGram_reduce`,
    `Pure.bin_gram_classify_A2`);
  * congruence invariance of the discriminant form
    (`PaperA.isometric_disc_of_congr`);
  * positive definiteness gives positive determinant for even Gram matrices
    (`PaperA.det_pos_of_posDef_evenGram`), and every positive definite even
    rank-two lattice of determinant 3 has discriminant form `O(3,1,1)`
    (`PaperA.isometric_disc_of_evenGram_two_det_three`);
  * determinant parity in odd rank (`Pure.det_even_of_odd_size`) and the
    mod-4 congruence in rank 4 (`Pure.det_four_mod_four`);
  * `O(3,1,1)` and `O(3,1,2)` are not isometric
    (`PaperA.not_isometric_cyclicForm_three_one_two`);
  * `s_min(O(3,1,2)) = 6`, realised by the E₆ root lattice
    (`PaperA.sMin_O312`), and the packaged E₆/A₂ rank interpretation
    (`PaperA.E6_A2_rank_interpretation`).

  The base definitions (QZ, quadratic forms, Gauss sums, phases, cyclic forms,
  EvenGram/discriminant forms, A₂, E₆ and `sMin_O311`) are copied verbatim
  from committed `PaperA_Section45.lean`; new results start at `namespace Pure`
  and the final `namespace PaperA` block.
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



end CyclicGaussSum
end WP3b
end GaussSum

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


end PaperA_Section5


/-! ## Cardinality of the discriminant group (Fintype form) -/

lemma card_discGroup_fintype {n : ℕ} (D : EvenGram n) :
    Fintype.card (discGroup D) = D.G.det.natAbs := by
  rw [← Nat.card_eq_fintype_card]
  exact card_discGroup D

lemma card_eq_of_isometric {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] {q : A → QZ} {q' : B → QZ} (h : Isometric q q') :
    Fintype.card A = Fintype.card B := by
  obtain ⟨e, _⟩ := h
  exact Fintype.card_congr e.toEquiv

/-! ## The root lattice `A₂` (rank 2, determinant 3) -/

section A2Lattice

open Matrix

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

lemma A2_discForm_eq_cyclicForm_apply (x : discGroup A2Gram) :
    cyclicForm 3 1 1 (A2Equiv x) = discForm A2Gram x := by
  induction x using QuotientAddGroup.induction_on with
  | _ v =>
    have he : A2Equiv (QuotientAddGroup.mk v) = (v 0 : ZMod 3) - (v 1 : ZMod 3) := rfl
    rw [he, discForm_apply, A2_qform]
    set t : ZMod 3 := (v 0 : ZMod 3) - (v 1 : ZMod 3) with ht_def
    have hlhs : cyclicForm 3 1 1 t =
        (((((t.val : ℤ) ^ 2 : ℤ) : ℝ) / 3 : ℝ) : QZ) := by
      simp [cyclicForm]
    have hrhs : (((((v 0 : ℚ) ^ 2 + (v 0 : ℚ) * (v 1 : ℚ) + (v 1 : ℚ) ^ 2) / 3 : ℚ) : ℝ) : QZ)
        = (((((v 0 : ℤ) ^ 2 + (v 0) * (v 1) + (v 1) ^ 2 : ℤ) : ℝ) / 3 : ℝ) : QZ) := by
      congr 1
      push_cast
      ring
    rw [hlhs, hrhs]
    have h3den : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [h3den]
    rw [QZ.coe_div_eq_iff (n := 3) (by norm_num)]
    have ht : ((t.val : ℤ) : ZMod 3) = t := by
      have := ZMod.natCast_zmod_val t
      push_cast at this ⊢
      exact this
    have hv0 : (v 0 : ZMod 3) = (v 1 : ZMod 3) + ((t.val : ℤ) : ZMod 3) := by
      rw [ht_def] at ht
      rw [ht]
      ring
    have h3 : (3 : ZMod 3) = 0 := by decide
    have key : ((v 0 : ZMod 3) ^ 2 + (v 0 : ZMod 3) * (v 1 : ZMod 3) + (v 1 : ZMod 3) ^ 2)
        = (((t.val : ℤ) : ZMod 3)) ^ 2 := by
      rw [hv0]
      have hring : ((v 1 : ZMod 3) + ((t.val : ℤ) : ZMod 3)) ^ 2
          + ((v 1 : ZMod 3) + ((t.val : ℤ) : ZMod 3)) * (v 1 : ZMod 3)
          + (v 1 : ZMod 3) ^ 2
          = (((t.val : ℤ) : ZMod 3)) ^ 2 + (v 1 : ZMod 3) ^ 2 * 3
            + (v 1 : ZMod 3) * ((t.val : ℤ) : ZMod 3) * 3 := by ring
      rw [hring]
      simp [h3]
    push_cast
    exact key.symm

theorem isometric_disc_A2 :
    Isometric (discForm A2Gram) (cyclicForm 3 1 1) :=
  ⟨A2Equiv, A2_discForm_eq_cyclicForm_apply⟩

end A2Lattice


/-! ## The root lattice `E₆` (rank 6, determinant 3) -/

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


/-! ### Positive definiteness of `A₂` and `E₆` over `ℝ` -/

lemma A2_realForm_posDef : (realForm A2Gram.G).PosDef := by
  intro v hv
  have hform : realForm A2Gram.G v = (v 0) ^ 2 + (v 0 - v 1) ^ 2 + (v 1) ^ 2 := by
    rw [realForm_apply]
    simp [A2Gram, A2Matrix, Fin.sum_univ_two]
    ring
  rw [hform]
  have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  rcases hv' with h | h
  · have hp : 0 < (v 0) ^ 2 := pow_two_pos_of_ne_zero h
    nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1)]
  · have hp : 0 < (v 1) ^ 2 := pow_two_pos_of_ne_zero h
    nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0)]

lemma E6G_quad_eq_real (v : Fin 6 → ℝ) :
    (∑ i : Fin 6, ∑ j : Fin 6, (((E6G i j : ℤ) : ℝ)) * v i * v j) =
      2 * (v 0 - v 2 / 2) ^ 2 + 2 * (v 1 - v 3 / 2) ^ 2 +
        (3 / 2 : ℝ) * (v 2 - (2 / 3 : ℝ) * v 3) ^ 2 +
        (5 / 6 : ℝ) * (v 3 - (6 / 5 : ℝ) * v 4) ^ 2 +
        (4 / 5 : ℝ) * (v 4 - (5 / 4 : ℝ) * v 5) ^ 2 +
        (3 / 4 : ℝ) * (v 5) ^ 2 := by
  simp [Fin.sum_univ_six, E6G]
  ring

lemma E6_realForm_posDef : (realForm DE6.G).PosDef := by
  intro v hv
  show 0 < realForm E6G v
  rw [realForm_apply, E6G_quad_eq_real]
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


lemma A2Gram_det_natAbs : A2Gram.G.det.natAbs = 3 := by
  change A2Matrix.det.natAbs = 3
  rw [A2Matrix_det]
  rfl

lemma DE6_det_natAbs : DE6.G.det.natAbs = 3 := by
  change E6G.det.natAbs = 3
  rw [E6G_det]
  rfl

/-- Minimal rank of an even positive definite lattice with a given discriminant form. -/
def IsMinimalRank {A : Type*} [AddCommGroup A] [Fintype A] (q : A → QZ) (n : ℕ) : Prop :=
  (∃ D : EvenGram n, (realForm D.G).PosDef ∧ Isometric (discForm D) q) ∧
    ∀ m : ℕ, (∃ D : EvenGram m, (realForm D.G).PosDef ∧ Isometric (discForm D) q) → n ≤ m

lemma IsMinimalRank.unique {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ} {n m : ℕ}
    (hn : IsMinimalRank q n) (hm : IsMinimalRank q m) : n = m :=
  le_antisymm (hn.2 m hm.1) (hm.2 n hn.1)

theorem sMin_O311 : IsMinimalRank (cyclicForm 3 1 1) 2 := by
  refine ⟨⟨A2Gram, A2_realForm_posDef, isometric_disc_A2⟩, ?_⟩
  intro m hm
  rcases hm with ⟨D, hpos, hiso⟩
  have hc := card_eq_of_isometric hiso
  rw [card_discGroup_fintype D] at hc
  haveI : NeZero 3 := ⟨by norm_num⟩
  rw [ZMod.card] at hc
  by_contra hlt
  push Not at hlt
  interval_cases m
  · have hdet : D.G.det = 1 := Matrix.det_fin_zero
    rw [hdet] at hc
    simp at hc
  · have hdet : D.G.det = D.G 0 0 := Matrix.det_fin_one D.G
    rw [hdet] at hc
    obtain ⟨k, hk⟩ := D.even_diag 0
    rw [hk] at hc
    norm_num at hc
    have h2 : (k + k).natAbs = 2 * k.natAbs := by
      rw [show k + k = 2 * k by ring, Int.natAbs_mul]
      norm_num
    omega

end PaperA

namespace Pure

def binGram (a b c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![2*a, b; b, 2*c]

def A2M : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]

lemma binGram_det (a b c : ℤ) : (binGram a b c).det = 4*a*c - b^2 := by
  simp [binGram, Matrix.det_fin_two]
  ring

def swapM : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

def transM (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, k; 0, 1]

def signM : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

lemma swap_congr (a b c : ℤ) :
    binGram a b c = swapMᵀ * binGram c b a * swapM := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [binGram, swapM, Matrix.mul_apply, Fin.sum_univ_two]

lemma trans_congr (a b c k : ℤ) :
    binGram a b c =
      (transM (-k))ᵀ * binGram a (b + 2*a*k) (a*k^2 + b*k + c) * transM (-k) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [binGram, transM, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma sign_congr (a b c : ℤ) :
    binGram a (-b) c = signMᵀ * binGram a b c * signM := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [binGram, signM, Matrix.mul_apply, Fin.sum_univ_two]

lemma one_congr : binGram 1 1 1 = signMᵀ * A2M * signM := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [binGram, signM, A2M, Matrix.mul_apply, Fin.sum_univ_two]

lemma exists_k_abs_le (a b : ℤ) (ha : 0 < a) : ∃ k : ℤ, |b + 2*a*k| ≤ a := by
  have hb : 0 < 2*a := by linarith
  set q := b / (2*a)
  set r := b % (2*a)
  have hqr : (2*a) * q + r = b := Int.mul_ediv_add_emod b (2*a)
  have hr0 : 0 ≤ r := Int.emod_nonneg b (by linarith)
  have hrlt : r < 2*a := Int.emod_lt_of_pos b hb
  by_cases hle : r ≤ a
  · refine ⟨-q, ?_⟩
    have h1 : b + 2*a*(-q) = r := by linarith
    rw [h1, abs_of_nonneg hr0]
    exact hle
  · push Not at hle
    refine ⟨-q - 1, ?_⟩
    have h1 : b + 2*a*(-q - 1) = r - 2*a := by linarith
    rw [h1, abs_of_neg (by linarith)]
    linarith

lemma odd_of_eq (a c b : ℤ) (heq : 4*a*c - b^2 = 3) : Odd b := by
  rcases Int.even_or_odd b with hb | hb
  · exfalso
    obtain ⟨k, hk⟩ := hb
    have h4 : 4 * (a*c - k*k) = 3 := by
      have hsq : (k+k)^2 = 4*k^2 := by ring
      rw [hk, hsq] at heq
      linarith
    omega
  · exact hb

lemma int_toNat_lt {x y : ℤ} (hx : 0 ≤ x) (h : x < y) : x.toNat < y.toNat := by
  have hx' : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx
  have hy' : (y.toNat : ℤ) = y := Int.toNat_of_nonneg (by linarith)
  omega

lemma norm_step (a c b : ℤ) (ha : 0 < a) (hc : 0 < c) (hle : a ≤ c)
    (heq : 4*a*c - b^2 = 3) :
    (∃ M : Matrix (Fin 2) (Fin 2) ℤ, (M.det = 1 ∨ M.det = -1) ∧
      binGram a b c = Mᵀ * binGram 1 1 1 * M) ∨
    (∃ (a' c' b' : ℤ) (E : Matrix (Fin 2) (Fin 2) ℤ),
      0 < a' ∧ 0 < c' ∧ 4*a'*c' - b'^2 = 3 ∧ a' + c' < a + c ∧
      (E.det = 1 ∨ E.det = -1) ∧ binGram a b c = Eᵀ * binGram a' b' c' * E) := by
  have hbodd : Odd b := odd_of_eq a c b heq
  by_cases hb_le : |b| ≤ a
  · left
    have hb2_le : b^2 ≤ a^2 := by
      have h := abs_le.mp hb_le
      nlinarith [h.1, h.2]
    have ha2_le : a^2 ≤ 1 := by
      have h1 : 4*a^2 ≤ 4*a*c := by nlinarith [ha, hle]
      have h2 : 4*a*c = b^2 + 3 := by linarith
      nlinarith
    have ha1 : a = 1 := by
      nlinarith [ha, ha2_le]
    have hb2_le1 : b^2 ≤ 1 := by simpa [ha1] using hb2_le
    have hc1 : c = 1 := by
      have h2 : 4*c = b^2 + 3 := by rw [ha1] at heq; linarith
      have hc_le : c ≤ 1 := by nlinarith [hc, hb2_le1, h2]
      omega
    have hb1 : b = 1 ∨ b = -1 := by
      have hb2 : b^2 = 1 := by
        rw [ha1, hc1] at heq
        linarith
      exact sq_eq_one_iff.mp hb2
    rcases hb1 with rfl | rfl
    · subst ha1; subst hc1
      refine ⟨1, Or.inl Matrix.det_one, ?_⟩
      simp
    · subst ha1; subst hc1
      refine ⟨signM, Or.inr ?_, ?_⟩
      · simp [signM, Matrix.det_fin_two]
      · exact sign_congr 1 1 1
  · right
    push Not at hb_le
    obtain ⟨k, hk⟩ := exists_k_abs_le a b ha
    set b2 := b + 2*a*k
    set c2 := a*k^2 + b*k + c
    have hEq2 : 4*a*c2 - b2^2 = 3 := by
      dsimp [b2, c2]
      rw [show 4*a*(a*k^2 + b*k + c) - (b + 2*a*k)^2 = 4*a*c - b^2 by ring, heq]
    have hc2pos : 0 < c2 := by
      have h4 : 4*a*c2 = b2^2 + 3 := by linarith
      nlinarith [ha, h4, sq_nonneg b2]
    have hc2lt : c2 < c := by
      have hb2sq_le : b2^2 ≤ a^2 := by
        have h := abs_le.mp hk
        nlinarith [h.1, h.2]
      have h4 : 4*a*c2 = b2^2 + 3 := by linarith
      by_cases ha1 : a = 1
      · subst ha1
        have hb2odd : Odd b2 := by
          dsimp [b2]
          rcases hbodd with ⟨m, hm⟩
          exact ⟨m + k, by omega⟩
        have habs1 : |b2| ≤ 1 := by simpa using hk
        have hb2abs : |b2| = 1 := by
          have h := abs_le.mp habs1
          rcases hb2odd with ⟨m, hm⟩
          have hcases : m = 0 ∨ m = -1 := by omega
          rcases hcases with h | h <;> rw [hm, h] <;> norm_num
        have hb2sq1 : b2^2 = 1 := by
          rw [← sq_abs b2, hb2abs]
          norm_num
        have hc2eq : c2 = 1 := by nlinarith
        have hcne1 : c ≠ 1 := by
          intro hc1
          have hb2eq : b^2 = 1 := by
            rw [hc1] at heq
            linarith
          have hb1 : b = 1 ∨ b = -1 := sq_eq_one_iff.mp hb2eq
          rcases hb1 with h | h <;> rw [h] at hb_le <;> norm_num at hb_le
        omega
      · have ha2 : 2 ≤ a := by omega
        have h5 : a^2 + 3 < 4*a^2 := by nlinarith
        have h6 : 4*a*c2 < 4*a*a := by nlinarith [h4, hb2sq_le, h5]
        have h7 : c2 < a := by nlinarith [ha, h6]
        linarith
    refine ⟨a, c2, b2, transM (-k), ha, hc2pos, hEq2, by linarith, ?_, ?_⟩
    · simp [transM, Matrix.det_fin_two]
    · exact trans_congr a b c k

lemma binGram_reduce (a c b : ℤ) (ha : 0 < a) (hc : 0 < c)
    (heq : 4*a*c - b^2 = 3) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, (M.det = 1 ∨ M.det = -1) ∧
      binGram a b c = Mᵀ * binGram 1 1 1 * M := by
  have key : ∀ n : ℕ, ∀ (a c b : ℤ), 0 < a → 0 < c → 4*a*c - b^2 = 3 →
      (a + c).toNat = n →
      ∃ M : Matrix (Fin 2) (Fin 2) ℤ, (M.det = 1 ∨ M.det = -1) ∧
        binGram a b c = Mᵀ * binGram 1 1 1 * M := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a c b ha hc heq hsum
      by_cases hle : a ≤ c
      · rcases norm_step a c b ha hc hle heq with h | ⟨a', c', b', E, ha', hc', heq', hlt', hEdet, hEq⟩
        · exact h
        · have hltn : (a' + c').toNat < n := by
            rw [← hsum]
            exact int_toNat_lt (by linarith) hlt'
          obtain ⟨M', hM'det, hM'⟩ := ih (a' + c').toNat hltn a' c' b' ha' hc' heq' rfl
          refine ⟨M' * E, ?_, ?_⟩
          · rw [Matrix.det_mul]
            rcases hM'det with h | h <;> rcases hEdet with h' | h' <;> rw [h, h'] <;> norm_num
          · rw [hEq, hM', Matrix.transpose_mul]
            simp only [Matrix.mul_assoc]
      · have hca : c ≤ a := le_of_lt (lt_of_not_ge hle)
        have heq' : 4*c*a - b^2 = 3 := by
          rw [show 4*c*a = 4*a*c by ring]; exact heq
        rcases norm_step c a b hc ha hca heq' with h | ⟨a', c', b', E, ha', hc', heq', hlt', hEdet, hEq⟩
        · obtain ⟨M, hMdet, hM⟩ := h
          refine ⟨M * swapM, ?_, ?_⟩
          · rw [Matrix.det_mul]
            rcases hMdet with h | h
            · rw [h]; simp [swapM, Matrix.det_fin_two]
            · rw [h]; simp [swapM, Matrix.det_fin_two]
          · calc binGram a b c = swapMᵀ * binGram c b a * swapM := swap_congr a b c
              _ = swapMᵀ * (Mᵀ * binGram 1 1 1 * M) * swapM := by rw [hM]
              _ = (M * swapM)ᵀ * binGram 1 1 1 * (M * swapM) := by
                    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        · have hltn : (a' + c').toNat < n := by
            rw [← hsum]
            have hlt2 : a' + c' < a + c := by linarith
            exact int_toNat_lt (by linarith) hlt2
          obtain ⟨M', hM'det, hM'⟩ := ih (a' + c').toNat hltn a' c' b' ha' hc' heq' rfl
          refine ⟨M' * (E * swapM), ?_, ?_⟩
          · rw [Matrix.det_mul, Matrix.det_mul]
            rcases hM'det with h | h <;> rcases hEdet with h' | h' <;>
              rw [h, h'] <;> simp [swapM, Matrix.det_fin_two] <;> norm_num
          · calc binGram a b c = swapMᵀ * binGram c b a * swapM := swap_congr a b c
              _ = swapMᵀ * (Eᵀ * binGram a' b' c' * E) * swapM := by rw [hEq]
              _ = swapMᵀ * (Eᵀ * (M'ᵀ * binGram 1 1 1 * M') * E) * swapM := by rw [hM']
              _ = (M' * (E * swapM))ᵀ * binGram 1 1 1 * (M' * (E * swapM)) := by
                    rw [Matrix.transpose_mul, Matrix.transpose_mul]
                    simp only [Matrix.mul_assoc]
  exact key (a + c).toNat a c b ha hc heq rfl

lemma bin_gram_classify_A2 (a c b : ℤ) (ha : 0 < a) (hc : 0 < c)
    (heq : 4*a*c - b^2 = 3) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, (M.det = 1 ∨ M.det = -1) ∧
      binGram a b c = Mᵀ * A2M * M := by
  obtain ⟨M, hMdet, hM⟩ := binGram_reduce a c b ha hc heq
  refine ⟨signM * M, ?_, ?_⟩
  · rw [Matrix.det_mul]
    have hsign : signM.det = -1 := by simp [signM, Matrix.det_fin_two]
    rw [hsign]
    rcases hMdet with h | h <;> rw [h] <;> norm_num
  · rw [hM, one_congr, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

def skewLift {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i = j then 0 else if i < j then G i j else -G i j

lemma det_even_of_odd_size {n : ℕ} (hn : Odd n) (G : Matrix (Fin n) (Fin n) ℤ)
    (hsymm : G.IsSymm) (heven : ∀ i, Even (G i i)) : Even G.det := by
  have hBskew : (skewLift G)ᵀ = -skewLift G := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, skewLift]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : j ≠ i := Ne.symm hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hnot : ¬ j < i := not_lt.mpr (le_of_lt hlt)
        rw [if_neg hij, if_neg hne, if_pos hlt, if_neg hnot, hsymm.apply i j]
      · have hnot : ¬ i < j := not_lt.mpr (le_of_lt hgt)
        rw [if_neg hij, if_neg hne, if_neg hnot, if_pos hgt, hsymm.apply i j]
        simp
  have hBdet0 : (skewLift G).det = 0 := by
    have h1 : (skewLift G).det = (skewLift G)ᵀ.det := (Matrix.det_transpose (skewLift G)).symm
    rw [hBskew, Matrix.det_neg] at h1
    rcases hn with ⟨m, hm⟩
    have hpow : (-1 : ℤ) ^ Fintype.card (Fin n) = -1 := by
      rw [Fintype.card_fin, hm, pow_add, pow_mul]
      norm_num
    rw [hpow] at h1
    omega
  have hGB : ((G.det : ℤ) : ZMod 2) = (((skewLift G).det : ℤ) : ZMod 2) := by
    have hmap : (G.map (Int.castRingHom (ZMod 2))) = ((skewLift G).map (Int.castRingHom (ZMod 2))) := by
      ext i j
      simp only [Matrix.map_apply]
      change (Int.castRingHom (ZMod 2)) (G i j) = (Int.castRingHom (ZMod 2)) (skewLift G i j)
      rw [skewLift]
      by_cases hij : i = j
      · subst hij
        obtain ⟨k, hk⟩ := heven i
        rw [if_pos rfl, hk]
        have h2 : (Int.castRingHom (ZMod 2)) 2 = 0 := by decide
        rw [show k + k = 2 * k by ring, map_mul, h2, zero_mul]
        simp
      · have hne : j ≠ i := Ne.symm hij
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · rw [if_neg hij, if_pos hlt]
        · have hnot : ¬ i < j := not_lt.mpr (le_of_lt hgt)
          rw [if_neg hij, if_neg hnot, map_neg]
          have h2 : (2 : ZMod 2) = 0 := by decide
          linear_combination ((Int.castRingHom (ZMod 2)) (G i j)) * h2
    have hG := RingHom.map_det (Int.castRingHom (ZMod 2)) G
    have hB := RingHom.map_det (Int.castRingHom (ZMod 2)) (skewLift G)
    have hG' : ((G.det : ℤ) : ZMod 2) = (G.map (Int.castRingHom (ZMod 2))).det := hG
    have hB' : (((skewLift G).det : ℤ) : ZMod 2) =
        ((skewLift G).map (Int.castRingHom (ZMod 2))).det := hB
    rw [hG', hB', hmap]
  rw [even_iff_two_dvd]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd G.det 2).mp
  rw [hGB, hBdet0]
  simp

lemma det_fin_four_expand {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3
        + A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1)
      - A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3
        + A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0)
      + A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3
        + A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0)
      - A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2
        + A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

lemma det_four_mod_four (G : Matrix (Fin 4) (Fin 4) ℤ) (hsymm : G.IsSymm)
    (heven : ∀ i, Even (G i i)) :
    ((G.det : ℤ) : ZMod 4) =
      (((G 0 1 * G 2 3 + G 0 2 * G 1 3 + G 0 3 * G 1 2 : ℤ) : ZMod 4)) ^ 2 := by
  obtain ⟨a0, h0⟩ := heven 0
  obtain ⟨a1, h1⟩ := heven 1
  obtain ⟨a2, h2⟩ := heven 2
  obtain ⟨a3, h3⟩ := heven 3
  let M : Matrix (Fin 4) (Fin 4) ℤ :=
    !![a0 + a0, G 0 1, G 0 2, G 0 3;
       G 1 0, a1 + a1, G 1 2, G 1 3;
       G 2 0, G 2 1, a2 + a2, G 2 3;
       G 3 0, G 3 1, G 3 2, a3 + a3]
  have hG : G = M := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, h0, h1, h2, h3]
  have hdet : ((G.det : ℤ) : ZMod 4) = (M.map (Int.castRingHom (ZMod 4))).det := by
    rw [show ((G.det : ℤ) : ZMod 4) =
      (G.map (Int.castRingHom (ZMod 4))).det from RingHom.map_det (Int.castRingHom (ZMod 4)) G, hG]
  rw [hdet]
  let N : Matrix (Fin 4) (Fin 4) (ZMod 4) :=
    !![(a0 : ZMod 4) + (a0 : ZMod 4), (G 0 1 : ZMod 4), (G 0 2 : ZMod 4), (G 0 3 : ZMod 4);
       (G 1 0 : ZMod 4), (a1 : ZMod 4) + (a1 : ZMod 4), (G 1 2 : ZMod 4), (G 1 3 : ZMod 4);
       (G 2 0 : ZMod 4), (G 2 1 : ZMod 4), (a2 : ZMod 4) + (a2 : ZMod 4), (G 2 3 : ZMod 4);
       (G 3 0 : ZMod 4), (G 3 1 : ZMod 4), (G 3 2 : ZMod 4), (a3 : ZMod 4) + (a3 : ZMod 4)]
  have hMN : M.map (Int.castRingHom (ZMod 4)) = N := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, N]
  rw [hMN]
  rw [det_fin_four_expand N]
  simp [N]
  have hs01 : G 1 0 = G 0 1 := hsymm.apply 0 1
  have hs02 : G 2 0 = G 0 2 := hsymm.apply 0 2
  have hs03 : G 3 0 = G 0 3 := hsymm.apply 0 3
  have hs12 : G 2 1 = G 1 2 := hsymm.apply 1 2
  have hs13 : G 3 1 = G 1 3 := hsymm.apply 1 3
  have hs23 : G 3 2 = G 2 3 := hsymm.apply 2 3
  simp only [hs01, hs02, hs03, hs12, hs13, hs23]
  let Q : ZMod 4 :=
    4 * (a0 : ZMod 4) * (a1 : ZMod 4) * (a2 : ZMod 4) * (a3 : ZMod 4)
    - ((a0 : ZMod 4) * (a1 : ZMod 4) * (G 2 3 : ZMod 4)^2
       + (a0 : ZMod 4) * (a2 : ZMod 4) * (G 1 3 : ZMod 4)^2
       + (a0 : ZMod 4) * (a3 : ZMod 4) * (G 1 2 : ZMod 4)^2
       + (a1 : ZMod 4) * (a2 : ZMod 4) * (G 0 3 : ZMod 4)^2
       + (a1 : ZMod 4) * (a3 : ZMod 4) * (G 0 2 : ZMod 4)^2
       + (a2 : ZMod 4) * (a3 : ZMod 4) * (G 0 1 : ZMod 4)^2)
    + ((a0 : ZMod 4) * (G 2 3 : ZMod 4) * (G 1 2 : ZMod 4) * (G 1 3 : ZMod 4)
       + (a1 : ZMod 4) * (G 2 3 : ZMod 4) * (G 0 2 : ZMod 4) * (G 0 3 : ZMod 4)
       + (a2 : ZMod 4) * (G 1 3 : ZMod 4) * (G 0 1 : ZMod 4) * (G 0 3 : ZMod 4)
       + (a3 : ZMod 4) * (G 1 2 : ZMod 4) * (G 0 1 : ZMod 4) * (G 0 2 : ZMod 4))
    - ((G 2 3 : ZMod 4) * (G 1 2 : ZMod 4) * (G 0 1 : ZMod 4) * (G 0 3 : ZMod 4)
       + (G 2 3 : ZMod 4) * (G 1 3 : ZMod 4) * (G 0 1 : ZMod 4) * (G 0 2 : ZMod 4)
       + (G 1 2 : ZMod 4) * (G 1 3 : ZMod 4) * (G 0 2 : ZMod 4) * (G 0 3 : ZMod 4))
  have h4 : (4 : ZMod 4) = 0 := by decide
  linear_combination Q * h4

end Pure

namespace PaperA

/-! ## Matrix-vector helpers -/

lemma mulVec_mul_apply {R : Type*} [Semiring R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    A.mulVec (B.mulVec v) = (A * B).mulVec v := by
  simpa using (Matrix.mulVec_mulVec v A B)

lemma map_mul_intCast {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    (A * B).map (fun x : ℤ => (x : ℚ)) =
      A.map (fun x : ℤ => (x : ℚ)) * B.map (fun x : ℤ => (x : ℚ)) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply]
  push_cast
  exact Finset.sum_congr rfl fun k _ => by ring

lemma map_one_intCast {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) ℤ).map (fun x : ℤ => (x : ℚ)) = 1 := by
  ext i j
  simp [Matrix.one_apply]

lemma map_transpose_intCast {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (Aᵀ).map (fun x : ℤ => (x : ℚ)) =
      (A.map (fun x : ℤ => (x : ℚ)))ᵀ := by
  ext i j
  simp [Matrix.transpose_apply]

lemma zq_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) :
    zq (A.mulVec v) = (A.map (fun x : ℤ => (x : ℚ))).mulVec (zq v) := by
  ext i
  simp only [zq, Matrix.mulVec, dotProduct, Matrix.map_apply]
  push_cast
  exact Finset.sum_congr rfl fun j _ => by ring

lemma dotProduct_mulVec_transpose_aux {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (u v : Fin n → ℚ) :
    dotProduct u (A.mulVec v) = dotProduct (Aᵀ.mulVec u) v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- An integer matrix inverse gives an additive equivalence on `Fin n → ℤ`. -/
noncomputable def mulVecAddEquiv {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ)
    (hBA : B * A = 1) (hAB : A * B = 1) : (Fin n → ℤ) ≃+ (Fin n → ℤ) where
  toFun v := A.mulVec v
  invFun v := B.mulVec v
  left_inv v := by
    change B.mulVec (A.mulVec v) = v
    rw [mulVec_mul_apply, hBA, Matrix.one_mulVec]
  right_inv v := by
    change A.mulVec (B.mulVec v) = v
    rw [mulVec_mul_apply, hAB, Matrix.one_mulVec]
  map_add' v w := Matrix.mulVec_add A v w

/-! ## Congruence invariance of the discriminant form -/

/-- If `E.G = Pᵀ D.G P` with `det P = ±1`, then `discForm E` and `discForm D`
are isometric. -/
lemma isometric_disc_of_congr {n : ℕ} (D E : EvenGram n)
    (P : Matrix (Fin n) (Fin n) ℤ) (hP : P.det = 1 ∨ P.det = -1)
    (hE : E.G = Pᵀ * D.G * P) :
    Isometric (discForm E) (discForm D) := by
  let Q : Matrix (Fin n) (Fin n) ℤ := P.det • P.adjugate
  have hd2 : P.det * P.det = 1 := by
    rcases hP with h | h <;> rw [h] <;> norm_num
  have hQP : Q * P = 1 := by
    dsimp [Q]
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hd2, one_smul]
  have hPQ : P * Q = 1 := by
    dsimp [Q]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hd2, one_smul]
  have hPQt : Pᵀ * Qᵀ = 1 := by
    rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one]
  have hQPt : Qᵀ * Pᵀ = 1 := by
    rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]
  let e : (Fin n → ℤ) ≃+ (Fin n → ℤ) := mulVecAddEquiv Qᵀ Pᵀ hPQt hQPt
  have hmap : AddSubgroup.map (e : (Fin n → ℤ) →+ (Fin n → ℤ)) (discRel E) = discRel D := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨u, rfl⟩ := (mem_discRel_iff E w).mp hw
      rw [mem_discRel_iff]
      refine ⟨P.mulVec u, ?_⟩
      change D.G.mulVec (P.mulVec u) = Qᵀ.mulVec (E.G.mulVec u)
      rw [hE]
      symm
      calc Qᵀ.mulVec ((Pᵀ * D.G * P).mulVec u)
          = (Qᵀ * (Pᵀ * D.G * P)).mulVec u := mulVec_mul_apply Qᵀ (Pᵀ * D.G * P) u
        _ = ((Qᵀ * Pᵀ) * D.G * P).mulVec u := by simp only [Matrix.mul_assoc]
        _ = (D.G * P).mulVec u := by rw [hQPt, Matrix.one_mul]
        _ = D.G.mulVec (P.mulVec u) := (mulVec_mul_apply D.G P u).symm
    · intro hv
      obtain ⟨u, rfl⟩ := (mem_discRel_iff D v).mp hv
      refine ⟨E.G.mulVec (Q.mulVec u), ?_, ?_⟩
      · exact (mem_discRel_iff E _).mpr ⟨Q.mulVec u, rfl⟩
      · change Qᵀ.mulVec (E.G.mulVec (Q.mulVec u)) = D.G.mulVec u
        have hconj : Qᵀ * E.G * Q = D.G := by
          rw [hE]
          calc Qᵀ * (Pᵀ * D.G * P) * Q
              = (Qᵀ * Pᵀ) * D.G * (P * Q) := by simp only [Matrix.mul_assoc]
            _ = D.G := by rw [hQPt, hPQ, Matrix.one_mul, Matrix.mul_one]
        calc Qᵀ.mulVec (E.G.mulVec (Q.mulVec u))
            = (Qᵀ * E.G).mulVec (Q.mulVec u) := mulVec_mul_apply Qᵀ E.G (Q.mulVec u)
          _ = (Qᵀ * E.G * Q).mulVec u := mulVec_mul_apply (Qᵀ * E.G) Q u
          _ = D.G.mulVec u := by rw [hconj]
  let φ : discGroup E ≃+ discGroup D :=
    QuotientAddGroup.congr (discRel E) (discRel D) e hmap
  refine ⟨φ, ?_⟩
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ v =>
    have hφ : φ (QuotientAddGroup.mk v) = QuotientAddGroup.mk (Qᵀ.mulVec v) := by
      simp [φ, QuotientAddGroup.congr, QuotientAddGroup.map_mk, e, mulVecAddEquiv]
    rw [hφ]
    change discForm D (QuotientAddGroup.mk (Qᵀ.mulVec v)) = discForm E (QuotientAddGroup.mk v)
    rw [discForm_mk, discForm_mk]
    simp only [discFormQ]
    have hq : D.qform (Qᵀ.mulVec v) = E.qform v := by
      let fq : ℤ → ℚ := fun x => (x : ℚ)
      let Pq : Matrix (Fin n) (Fin n) ℚ := P.map fq
      let Qq : Matrix (Fin n) (Fin n) ℚ := Q.map fq
      have hQPq : Qq * Pq = 1 := by
        have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M.map (fun x : ℤ => (x : ℚ))) hQP
        simpa [Qq, Pq, fq, map_mul_intCast, map_one_intCast] using h
      have hPQq : Pq * Qq = 1 := by
        have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M.map (fun x : ℤ => (x : ℚ))) hPQ
        simpa [Qq, Pq, fq, map_mul_intCast, map_one_intCast] using h
      have hEGq : E.Gq = Pqᵀ * D.Gq * Pq := by
        have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M.map (fun x : ℤ => (x : ℚ))) hE
        rw [map_mul_intCast, map_mul_intCast, map_transpose_intCast] at h
        simpa [EvenGram.Gq, Pq, fq] using h
      have hGinv : E.Ginv = Qq * D.Ginv * Qqᵀ := by
        have hmul : E.Gq * (Qq * D.Ginv * Qqᵀ) = 1 := by
          rw [hEGq]
          calc Pqᵀ * D.Gq * Pq * (Qq * D.Ginv * Qqᵀ)
              = Pqᵀ * D.Gq * (Pq * Qq) * D.Ginv * Qqᵀ := by simp only [Matrix.mul_assoc]
            _ = Pqᵀ * D.Gq * D.Ginv * Qqᵀ := by simp only [hPQq, Matrix.mul_one]
            _ = Pqᵀ * (D.Gq * D.Ginv) * Qqᵀ := by simp only [Matrix.mul_assoc]
            _ = Pqᵀ * 1 * Qqᵀ := by rw [EvenGram.Gq_mul_Ginv D]
            _ = Pqᵀ * Qqᵀ := by simp only [Matrix.mul_one]
            _ = (Qq * Pq)ᵀ := (Matrix.transpose_mul Qq Pq).symm
            _ = 1 := by rw [hQPq, Matrix.transpose_one]
        calc E.Ginv = E.Ginv * 1 := by rw [Matrix.mul_one]
          _ = E.Ginv * (E.Gq * (Qq * D.Ginv * Qqᵀ)) := by rw [hmul]
          _ = (E.Ginv * E.Gq) * (Qq * D.Ginv * Qqᵀ) := by simp only [Matrix.mul_assoc]
          _ = Qq * D.Ginv * Qqᵀ := by rw [EvenGram.Ginv_mul_Gq E, Matrix.one_mul]
      have hzq : zq (Qᵀ.mulVec v) = Qqᵀ.mulVec (zq v) := by
        have h := zq_mulVec Qᵀ v
        have hQmap : (Qᵀ).map (fun x : ℤ => (x : ℚ)) = Qqᵀ := by
          dsimp [Qq]
          rw [map_transpose_intCast]
        rw [hQmap] at h
        exact h
      have hstep : dotProduct (zq v) ((Qq * D.Ginv * Qqᵀ).mulVec (zq v))
          = dotProduct (Qqᵀ.mulVec (zq v))
              (D.Ginv.mulVec (Qqᵀ.mulVec (zq v))) := by
        rw [show (Qq * D.Ginv * Qqᵀ).mulVec (zq v) =
            Qq.mulVec (D.Ginv.mulVec (Qqᵀ.mulVec (zq v))) by
          rw [mulVec_mul_apply, mulVec_mul_apply]]
        exact dotProduct_mulVec_transpose_aux Qq (zq v)
          (D.Ginv.mulVec (Qqᵀ.mulVec (zq v)))
      unfold EvenGram.qform EvenGram.bform
      rw [hzq, hGinv, hstep]
    rw [hq]

/-! ## Positivity in rank two -/

lemma diag_pos_of_posDef_two (D : EvenGram 2) (hpos : (realForm D.G).PosDef)
    (i : Fin 2) : 0 < D.G i i := by
  let u : Fin 2 → ℝ := fun j => if j = i then 1 else 0
  have hu : u ≠ 0 := by
    intro h
    have h1 := congrFun h i
    simp [u] at h1
  have h := hpos u hu
  rw [realForm_apply] at h
  have hsum : (∑ k : Fin 2, ∑ l : Fin 2, (D.G k l : ℝ) * u k * u l) =
      (D.G i i : ℝ) := by
    fin_cases i <;> simp [u, Fin.sum_univ_two]
  rw [hsum] at h
  exact_mod_cast h

lemma det_pos_of_posDef_evenGram {n : ℕ} (D : EvenGram n)
    (hpos : (realForm D.G).PosDef) : 0 < D.G.det := by
  have hsymm : (D.G.map (fun x : ℤ => (x : ℝ))).IsSymm := by
    rw [Matrix.IsSymm]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.map_apply]
    rw [D.isSymm.apply i j]
  have hpd : (D.G.map (fun x : ℤ => (x : ℝ))).PosDef :=
    Matrix.PosDef.of_toQuadraticForm' hsymm hpos
  have hdetpos := Matrix.PosDef.det_pos hpd
  have hdet_eq : (D.G.map (fun x : ℤ => (x : ℝ))).det = (D.G.det : ℝ) := by
    have h := RingHom.map_det (Int.castRingHom ℝ) D.G
    simpa using h.symm
  rw [hdet_eq] at hdetpos
  exact_mod_cast hdetpos

lemma det_pos_of_posDef_two (D : EvenGram 2) (hpos : (realForm D.G).PosDef) :
    0 < D.G.det := by
  have h00 : 0 < D.G 0 0 := diag_pos_of_posDef_two D hpos 0
  have hsymm : D.G 1 0 = D.G 0 1 := D.isSymm.apply 0 1
  let v : Fin 2 → ℝ := ![ (D.G 0 1 : ℝ), -(D.G 0 0 : ℝ)]
  have hv : v ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    simp [v] at h1
    have h00R : (0 : ℝ) < (D.G 0 0 : ℝ) := by exact_mod_cast h00
    linarith
  have h := hpos v hv
  rw [realForm_apply] at h
  have hform : (∑ k : Fin 2, ∑ l : Fin 2, (D.G k l : ℝ) * v k * v l) =
      (D.G 0 0 : ℝ) * (D.G.det : ℝ) := by
    simp [v, Fin.sum_univ_two, Matrix.det_fin_two, hsymm]
    ring
  rw [hform] at h
  have h00R : (0 : ℝ) < (D.G 0 0 : ℝ) := by exact_mod_cast h00
  have hdetR : (0 : ℝ) < (D.G.det : ℝ) := by nlinarith
  exact_mod_cast hdetR

/-- Every positive definite even lattice of rank two and determinant `3` has
discriminant form `O(3,1,1) = C₁(1)`. -/
lemma isometric_disc_of_evenGram_two_det_three (D : EvenGram 2)
    (hpos : (realForm D.G).PosDef) (hcard : D.G.det.natAbs = 3) :
    Isometric (discForm D) (cyclicForm 3 1 1) := by
  obtain ⟨a, ha⟩ := D.even_diag 0
  obtain ⟨c, hc⟩ := D.even_diag 1
  let b : ℤ := D.G 0 1
  have ha_pos : 0 < a := by
    have h := diag_pos_of_posDef_two D hpos 0
    rw [ha] at h
    omega
  have hc_pos : 0 < c := by
    have h := diag_pos_of_posDef_two D hpos 1
    rw [hc] at h
    omega
  have hG : D.G = Pure.binGram a b c := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Pure.binGram, b, ha, hc, D.isSymm.apply] <;> try ring
  have hdet_pos : 0 < D.G.det := det_pos_of_posDef_two D hpos
  have hdet3 : D.G.det = 3 := by
    have h := (Int.natAbs_eq_iff).mp hcard
    rcases h with h | h
    · exact h
    · omega
  have heq : 4*a*c - b^2 = 3 := by
    rw [← Pure.binGram_det a b c, ← hG]
    exact hdet3
  obtain ⟨M, hMdet, hM⟩ := Pure.bin_gram_classify_A2 a c b ha_pos hc_pos heq
  have hcongr : D.G = Mᵀ * A2Gram.G * M := by
    rw [hG, hM]
    rfl
  have hisoA2 : Isometric (discForm D) (discForm A2Gram) :=
    isometric_disc_of_congr A2Gram D M hMdet hcongr
  exact isometric_trans hisoA2 isometric_disc_A2

/-! ## Non-isometry of `O(3,1,1)` and `O(3,1,2)` -/

lemma not_isometric_cyclicForm_three_one_two :
    ¬ Isometric (cyclicForm 3 1 1) (cyclicForm 3 1 2) := by
  intro h
  obtain ⟨e, he⟩ := h
  have he' : ∀ x, cyclicForm 3 1 1 (e.symm x) = cyclicForm 3 1 2 x := by
    intro x
    have h := he (e.symm x)
    rw [e.apply_symm_apply] at h
    exact h.symm
  have h6 : HasPhase (cyclicForm 3 1 1) 6 :=
    hasPhase_congr e.symm he' hasPhase_cyclicForm_three_two
  have h26 : (2 : ZMod 8) = 6 :=
    hasPhase_unique isFiniteMetricGroup_cyclicForm_three_one
      hasPhase_cyclicForm_three_one h6
  exact absurd h26 (by decide)

/-! ## The rank-six block value `s_min(O(3,1,2)) = 6` -/

theorem sMin_O312 : IsMinimalRank (cyclicForm 3 1 2) 6 := by
  refine ⟨⟨DE6, E6_realForm_posDef, isometric_disc_DE6⟩, ?_⟩
  intro m hm
  rcases hm with ⟨D, hpos, hiso⟩
  by_contra hlt
  push Not at hlt
  have hcard := card_eq_of_isometric hiso
  rw [card_discGroup_fintype D] at hcard
  haveI : NeZero 3 := ⟨by norm_num⟩
  rw [ZMod.card] at hcard
  interval_cases m
  · have hdet : D.G.det = 1 := Matrix.det_fin_zero
    rw [hdet] at hcard
    simp at hcard
  · have hdet : D.G.det = D.G 0 0 := Matrix.det_fin_one D.G
    rw [hdet] at hcard
    obtain ⟨k, hk⟩ := D.even_diag 0
    rw [hk] at hcard
    have h2 : (k + k).natAbs = 2 * k.natAbs := by
      rw [show k + k = 2 * k by ring, Int.natAbs_mul]
      norm_num
    omega
  · have hiso1 : Isometric (discForm D) (cyclicForm 3 1 1) :=
      isometric_disc_of_evenGram_two_det_three D hpos hcard
    exact not_isometric_cyclicForm_three_one_two (isometric_trans (isometric_symm hiso1) hiso)
  · have heven : Even D.G.det :=
      Pure.det_even_of_odd_size (by decide : Odd 3) D.G D.isSymm D.even_diag
    rw [even_iff_two_dvd] at heven
    obtain ⟨k, hk⟩ := heven
    rw [hk] at hcard
    have h2 : (2 * k).natAbs = 2 * k.natAbs := by
      rw [Int.natAbs_mul]
      norm_num
    omega
  · have hno : ∀ t : ZMod 4, t ^ 2 ≠ (3 : ZMod 4) := by decide
    have hdetpos : 0 < D.G.det := det_pos_of_posDef_evenGram D hpos
    have hdet3 : D.G.det = 3 := by
      have h := (Int.natAbs_eq_iff).mp hcard
      rcases h with h | h
      · exact h
      · omega
    have hmod := Pure.det_four_mod_four D.G D.isSymm D.even_diag
    rw [hdet3] at hmod
    have hmod' : (3 : ZMod 4) = ((D.G 0 1 * D.G 2 3 + D.G 0 2 * D.G 1 3 +
        D.G 0 3 * D.G 1 2 : ℤ) : ZMod 4) ^ 2 := by simpa using hmod
    exact hno _ hmod'.symm
  · have heven : Even D.G.det :=
      Pure.det_even_of_odd_size (by decide : Odd 5) D.G D.isSymm D.even_diag
    rw [even_iff_two_dvd] at heven
    obtain ⟨k, hk⟩ := heven
    rw [hk] at hcard
    have h2 : (2 * k).natAbs = 2 * k.natAbs := by
      rw [Int.natAbs_mul]
      norm_num
    omega

/-- **Paper A §7, E₆/A₂ rank interpretation**: `O(3,1,2)` is the discriminant
form of `E₆` and has minimal positive definite rank `6`; `O(3,1,1)` is the
discriminant form of `A₂` and has minimal positive definite rank `2`. -/
theorem E6_A2_rank_interpretation :
    (IsMinimalRank (cyclicForm 3 1 2) 6 ∧
      (realForm DE6.G).PosDef ∧ DE6.G.det.natAbs = 3 ∧
      Isometric (discForm DE6) (cyclicForm 3 1 2) ∧
      HasPhase (cyclicForm 3 1 2) 6) ∧
    (IsMinimalRank (cyclicForm 3 1 1) 2 ∧
      (realForm A2Gram.G).PosDef ∧ A2Gram.G.det.natAbs = 3 ∧
      Isometric (discForm A2Gram) (cyclicForm 3 1 1) ∧
      HasPhase (cyclicForm 3 1 1) 2) :=
  ⟨⟨sMin_O312, E6_realForm_posDef, DE6_det_natAbs, isometric_disc_DE6,
      hasPhase_cyclicForm_three_two⟩,
   ⟨sMin_O311, A2_realForm_posDef, A2Gram_det_natAbs, isometric_disc_A2,
      hasPhase_cyclicForm_three_one⟩⟩

end PaperA

#print axioms PaperA.isometric_disc_of_congr
#print axioms PaperA.det_pos_of_posDef_two
#print axioms PaperA.diag_pos_of_posDef_two
#print axioms PaperA.isometric_disc_of_evenGram_two_det_three
#print axioms PaperA.not_isometric_cyclicForm_three_one_two
#print axioms PaperA.sMin_O312
#print axioms PaperA.E6_A2_rank_interpretation
