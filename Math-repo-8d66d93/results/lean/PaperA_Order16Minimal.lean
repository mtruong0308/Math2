/-
  Paper A, §2 ("Finite metric groups"): the core definitions and general lemmas.

  This file formalises the basic set-up of *Signature modulo 8 and lattice
  realisations of finite metric groups*:

  * `PaperA.QZ` = ℝ/ℤ, the value group of a quadratic form;
  * `PaperA.polar` = the polar form `b(x,y) = q(x+y)-q(x)-q(y)` (Definition 2.1);
  * `PaperA.IsQuadraticForm`, `PaperA.IsNonDegenerate`, `PaperA.IsFiniteMetricGroup`
    (Definition 2.1: a finite abelian group with a non-degenerate quadratic form);
  * `PaperA.gaussSum`, `PaperA.tau` (the normalised Gauss sum `τ(q)`);
  * multiplicativity of the Gauss sum under orthogonal sums, behaviour under `q ↦ -q`,
    the unit-modulus identity `|τ(q)| = 1` for non-degenerate forms (used implicitly in
    the definition of the Gauss-sum phase `c(A,q)`), and the phase calculus
    (`HasPhase`, uniqueness, additivity, negation) for `c(A,q) ∈ ℤ/8`.

  Not formalised here: Milgram's theorem `τ(q)^8 = 1` (existence of the phase for
  every non-degenerate `q`), the block values of Proposition 2.2, and the
  isomorphism form of non-degeneracy (`A ≃ Hom(A, ℚ/ℤ)`; `IsNonDegenerate` is
  stated as injectivity of `x ↦ b(x, ·)`).
-/
import Mathlib

set_option linter.unusedSectionVars false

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

/-! ## WP1 of the Milgram roadmap: invariance under isometries and the product rule -/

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

/-! ## WP2 of the Milgram roadmap: primary components and orthogonal decompositions -/

section WP2

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- Distinct primary components are orthogonal for the polar form. -/
lemma polar_primaryComponent_eq_zero {q : A → QZ} (hq : IsQuadraticForm q)
    {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime) (hne : p ≠ p')
    {x y : A} (hx : x ∈ AddCommGroup.primaryComponent A p)
    (hy : y ∈ AddCommGroup.primaryComponent A p') : polar q x y = 0 := by
  rw [AddCommGroup.mem_primaryComponent] at hx hy
  obtain ⟨k, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  have hpx : p ^ k • polar q x y = 0 := by
    rw [← hq.polar_nsmul_left, hk, hq.polar_zero_left]
  have hpy : p' ^ l • polar q x y = 0 := by
    rw [← hq.polar_nsmul_right, hl, hq.polar_zero_right]
  have h1 : addOrderOf (polar q x y) ∣ p ^ k := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpx
  have h2 : addOrderOf (polar q x y) ∣ p' ^ l := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpy
  have hcop : Nat.Coprime (p ^ k) (p' ^ l) := Nat.coprime_pow_primes k l hp hp' hne
  have hdvd : addOrderOf (polar q x y) ∣ 1 := by
    have h := Nat.dvd_gcd h1 h2
    rwa [hcop.gcd_eq_one] at h
  have h3 := (addOrderOf_dvd_iff_nsmul_eq_zero (x := polar q x y) (n := 1)).mp hdvd
  simpa using h3

/-- Two-factor orthogonal decomposition: if `A = H ⊕ K` (`H ⊔ K = ⊤`, `H ⊓ K = ⊥`)
and `H ⊥ K` for the polar form, then `τ(q) = τ(q|_H) · τ(q|_K)`. -/
theorem tau_isCompl_mul {q : A → QZ} (hq : IsQuadraticForm q) (H K : AddSubgroup A)
    [Fintype H] [Fintype K]
    (hsup : H ⊔ K = ⊤) (hdisj : Disjoint H K)
    (horth : ∀ x ∈ H, ∀ y ∈ K, polar q x y = 0) :
    tau q = tau (fun x : H => q x.1) * tau (fun y : K => q y.1) := by
  classical
  let φ : H × K → A := fun p => p.1.1 + p.2.1
  have hφ_inj : Function.Injective φ := by
    intro p p' hp
    have hmem : p.1.1 - p'.1.1 ∈ H := H.sub_mem p.1.2 p'.1.2
    have hmem' : p.1.1 - p'.1.1 ∈ K := by
      have hrw : p.1.1 - p'.1.1 = p'.2.1 - p.2.1 := by
        have h := hp
        simp only [φ] at h
        have h' := congrArg (fun t => t - p'.1.1 - p.2.1) h
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h'
      rw [hrw]
      exact K.sub_mem p'.2.2 p.2.2
    have hzero : p.1.1 - p'.1.1 = 0 := by
      have h := (disjoint_iff_inf_le.mp hdisj) (AddSubgroup.mem_inf.mpr ⟨hmem, hmem'⟩)
      exact AddSubgroup.mem_bot.mp h
    have h1 : p.1 = p'.1 := by
      apply Subtype.ext
      exact sub_eq_zero.mp hzero
    have h2 : p.2 = p'.2 := by
      apply Subtype.ext
      have h := hp
      simp only [φ] at h
      rw [h1] at h
      exact add_left_cancel h
    exact Prod.ext h1 h2
  have hφ_surj : Function.Surjective φ := by
    intro a
    have ha : a ∈ H ⊔ K := by rw [hsup]; trivial
    obtain ⟨x, hx, y, hy, hxy⟩ := AddSubgroup.mem_sup.mp ha
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), hxy⟩
  let e : H × K ≃ A := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  have hsum : gaussSum q = gaussSum (fun x : H => q x.1) * gaussSum (fun y : K => q y.1) := by
    unfold gaussSum
    rw [← Equiv.sum_comp e (fun a => cexp (q a))]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ p : H × K, cexp (q (e p)) = cexp (q p.1.1) * cexp (q p.2.1) := by
      intro p
      change cexp (q (p.1.1 + p.2.1)) = cexp (q p.1.1) * cexp (q p.2.1)
      rw [hq.quad_add p.1.1 p.2.1, horth p.1.1 p.1.2 p.2.1 p.2.2, add_zero, cexp_add]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hterm (x, y)]
    dsimp only
    rw [← Finset.sum_mul_sum]
  have hcard : Fintype.card A = Fintype.card H * Fintype.card K := by
    rw [← Fintype.card_congr e, Fintype.card_prod]
  unfold tau
  rw [hsum, hcard, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  push_cast
  have hHpos : (0:ℝ) < (Fintype.card H : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  have hKpos : (0:ℝ) < (Fintype.card K : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  have hHne : ((Real.sqrt (Fintype.card H) : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.mpr hHpos).ne'
  have hKne : ((Real.sqrt (Fintype.card K) : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.mpr hKpos).ne'
  field_simp

/-- The quadratic-form structure restricts to every primary component. -/
lemma isQuadraticForm_primaryComponent {q : A → QZ} (hq : IsQuadraticForm q) (p : ℕ) :
    IsQuadraticForm (fun x : AddCommGroup.primaryComponent A p => q x.1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hq.map_zero
  · intro x
    exact hq.map_neg x.1
  · intro x y z
    exact hq.polar_add_left x.1 y.1 z.1
  · intro x y z
    exact hq.polar_add_right x.1 y.1 z.1

/-- The subgroup of elements killed by `m`. -/
def kerSmul (A : Type*) [AddCommGroup A] (m : ℕ) : AddSubgroup A where
  carrier := {x | m • x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    show m • (x + y) = 0
    rw [smul_add, show m • x = 0 from hx, show m • y = 0 from hy, add_zero]
  neg_mem' := by
    intro x hx
    show m • (-x) = 0
    rw [smul_neg, show m • x = 0 from hx, neg_zero]

@[simp] lemma mem_kerSmul {A : Type*} [AddCommGroup A] {m : ℕ} {x : A} :
    x ∈ kerSmul A m ↔ m • x = 0 := Iff.rfl

/-- CRT idempotent: for coprime `p^k` and `m` there is `e : ℕ` with
`e ≡ 1 (mod p^k)` and `e ≡ 0 (mod m)`. -/
lemma exists_crt_idem {p k m : ℕ} (hcop : Nat.Coprime (p ^ k) m) :
    ∃ e : ℕ, e ≡ 1 [MOD p ^ k] ∧ e ≡ 0 [MOD m] := by
  obtain ⟨e, he⟩ := Nat.chineseRemainder hcop 1 0
  exact ⟨e, he.1, he.2⟩

/-- **CRT splitting of a finite abelian group.** If `p^k` and `m` are coprime and
`p^k * m = |A|`, then `A = A_p + A[m]`, where `A_p` is the `p`-primary component
and `A[m] = {x : m • x = 0}`. -/
theorem sup_primaryComponent_kerSmul {A : Type*} [AddCommGroup A] [Fintype A]
    {p k m : ℕ} (hcop : Nat.Coprime (p ^ k) m)
    (hN : p ^ k * m = Fintype.card A) :
    AddCommGroup.primaryComponent A p ⊔ kerSmul A m = ⊤ := by
  rw [AddSubgroup.eq_top_iff']
  intro x
  obtain ⟨e, he1, he0⟩ := exists_crt_idem hcop
  have h1 : (p ^ k : ℤ) ∣ (1 : ℤ) - (e : ℤ) := Nat.modEq_iff_dvd.mp he1
  have h0 : (m : ℤ) ∣ (0 : ℤ) - (e : ℤ) := Nat.modEq_iff_dvd.mp he0
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h0
  have heA : (e : ℤ) = 1 - a * (p ^ k : ℤ) := by linarith
  have heB : (e : ℤ) = -b * (m : ℤ) := by linarith
  have hNcast : ((Fintype.card A : ℕ) : ℤ) = (p ^ k : ℤ) * (m : ℤ) := by
    rw [← hN]; push_cast; ring
  have hx : x = (e : ℤ) • x + (x - (e : ℤ) • x) := by abel
  rw [hx]
  refine AddSubgroup.mem_sup.mpr ⟨(e : ℤ) • x, ?_, x - (e : ℤ) • x, ?_, rfl⟩
  · rw [AddCommGroup.mem_primaryComponent]
    refine ⟨k, ?_⟩
    have hcard : ((Fintype.card A : ℕ) : ℤ) • x = 0 := by
      rw [natCast_zsmul, card_nsmul_eq_zero]
    have hcoef : ((p ^ k : ℕ) : ℤ) * (e : ℤ) = (-b) * ((Fintype.card A : ℕ) : ℤ) := by
      rw [heB, hNcast]; push_cast; ring
    rw [← natCast_zsmul, ← mul_zsmul x ((p ^ k : ℕ) : ℤ) (e : ℤ), hcoef,
      mul_zsmul x (-b) ((Fintype.card A : ℕ) : ℤ), hcard, zsmul_zero]
  · show m • (x - (e : ℤ) • x) = 0
    have hcard : ((Fintype.card A : ℕ) : ℤ) • x = 0 := by
      rw [natCast_zsmul, card_nsmul_eq_zero]
    have hsub : x - (e : ℤ) • x = ((1 : ℤ) - (e : ℤ)) • x := by
      rw [sub_smul, one_zsmul]
    rw [hsub, ← natCast_zsmul, ← mul_zsmul x ((m : ℕ) : ℤ) ((1 : ℤ) - (e : ℤ))]
    have hcoef : ((m : ℕ) : ℤ) * ((1 : ℤ) - (e : ℤ)) = a * ((Fintype.card A : ℕ) : ℤ) := by
      rw [heA, hNcast]; push_cast; ring
    rw [hcoef, mul_zsmul x a ((Fintype.card A : ℕ) : ℤ), hcard, zsmul_zero]

/-- The `p`-primary component and `A[m]` are disjoint when `p ∤ m`. -/
theorem disjoint_primaryComponent_kerSmul {A : Type*} [AddCommGroup A] [Fintype A]
    {p k m : ℕ} (hp : p.Prime) (hk : 0 < k) (hcop : Nat.Coprime (p ^ k) m) :
    Disjoint (AddCommGroup.primaryComponent A p) (kerSmul A m) := by
  rw [disjoint_iff_inf_le]
  intro x hx
  rw [AddSubgroup.mem_inf] at hx
  obtain ⟨hxp, hxm⟩ := hx
  rw [AddCommGroup.mem_primaryComponent] at hxp
  obtain ⟨j, hj⟩ := hxp
  have hxm' : m • x = 0 := hxm
  have h1 : addOrderOf x ∣ p ^ j := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hj
  have h2 : addOrderOf x ∣ m := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hxm'
  have hpm : Nat.Coprime p m := (Nat.coprime_pow_left_iff hk p m).mp hcop
  have hcop' : Nat.Coprime (p ^ j) m := hpm.pow_left j
  have hdvd : addOrderOf x ∣ 1 := by
    have h := Nat.dvd_gcd h1 h2
    rwa [hcop'.gcd_eq_one] at h
  have h3 := (addOrderOf_dvd_iff_nsmul_eq_zero (x := x) (n := 1)).mp hdvd
  rw [AddSubgroup.mem_bot]
  simpa using h3

/-- Orthogonality of the CRT pieces: `A_p` and `A[m]` are polar-orthogonal. -/
theorem polar_eq_zero_of_primaryComponent_kerSmul {A : Type*} [AddCommGroup A] [Fintype A]
    {q : A → QZ} (hq : IsQuadraticForm q)
    {p k m : ℕ} (hk : 0 < k) (hcop : Nat.Coprime (p ^ k) m)
    {x y : A} (hx : x ∈ AddCommGroup.primaryComponent A p) (hy : m • y = 0) :
    polar q x y = 0 := by
  rw [AddCommGroup.mem_primaryComponent] at hx
  obtain ⟨j, hj⟩ := hx
  have hpx : p ^ j • polar q x y = 0 := by
    rw [← hq.polar_nsmul_left, hj, hq.polar_zero_left]
  have hpy : m • polar q x y = 0 := by
    rw [← hq.polar_nsmul_right, hy, hq.polar_zero_right]
  have h1 : addOrderOf (polar q x y) ∣ p ^ j := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpx
  have h2 : addOrderOf (polar q x y) ∣ m := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpy
  have hpm : Nat.Coprime p m := (Nat.coprime_pow_left_iff hk p m).mp hcop
  have hcop' : Nat.Coprime (p ^ j) m := hpm.pow_left j
  have hdvd : addOrderOf (polar q x y) ∣ 1 := by
    have h := Nat.dvd_gcd h1 h2
    rwa [hcop'.gcd_eq_one] at h
  have h3 := (addOrderOf_dvd_iff_nsmul_eq_zero (x := polar q x y) (n := 1)).mp hdvd
  simpa using h3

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

open scoped Classical

lemma sum_sq_eq_sum_card_mul {N : Type*} [Fintype N] [DecidableEq N] [Ring N] (f : N → ℂ) :
    ∑ x : N, f (x ^ 2) =
      ∑ y : N, ((Finset.univ.filter (fun x : N => x ^ 2 = y)).card : ℂ) * f y := by
  calc ∑ x : N, f (x ^ 2)
      = ∑ x : N, ∑ y : N, if x ^ 2 = y then f y else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_ite_eq]
          simp
    _ = ∑ y : N, ∑ x : N, if x ^ 2 = y then f y else 0 := Finset.sum_comm
    _ = ∑ y : N, ((Finset.univ.filter (fun x : N => x ^ 2 = y)).card : ℂ) * f y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_filter]
          simp [Finset.sum_const, nsmul_eq_mul]

lemma card_sq_eq (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) (y : ZMod p) :
    ((Finset.univ.filter (fun x : ZMod p => x ^ 2 = y)).card : ℂ) =
      ((quadraticChar (ZMod p) y : ℤ) : ℂ) + 1 := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have h := quadraticChar_card_sqrts (F := ZMod p) hF y
  have h' : ((Finset.univ.filter (fun x : ZMod p => x ^ 2 = y)).card : ℤ) =
      quadraticChar (ZMod p) y + 1 := by
    have hset : ({x : ZMod p | x ^ 2 = y}.toFinset : Finset (ZMod p)) =
        Finset.univ.filter (fun x : ZMod p => x ^ 2 = y) := by
      ext x; simp
    rw [hset] at h
    exact h
  have h'' := congrArg (fun z : ℤ => (z : ℂ)) h'
  push_cast at h''
  exact h''

lemma stdAddChar_ne_one (p : ℕ) [NeZero p] (hp : 1 < p) : (ZMod.stdAddChar (N := p)) ≠ 1 := by
  intro h
  have h1 : ZMod.stdAddChar (N := p) (1 : ZMod p) = ZMod.stdAddChar (0 : ZMod p) := by
    rw [h]; simp
  have h2 : (1 : ZMod p) = 0 := ZMod.injective_stdAddChar h1
  rw [ZMod.one_eq_zero_iff] at h2
  omega

lemma sum_stdAddChar_eq_zero (p : ℕ) [NeZero p] (hp : 1 < p) :
    ∑ y : ZMod p, ZMod.stdAddChar y = 0 :=
  AddChar.sum_eq_zero_of_ne_one (stdAddChar_ne_one p hp)

noncomputable def quadCharC (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

lemma quadCharC_apply (p : ℕ) [Fact p.Prime] (y : ZMod p) :
    quadCharC p y = ((quadraticChar (ZMod p) y : ℤ) : ℂ) := rfl

lemma sum_stdAddChar_sq_eq (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) :
    ∑ x : ZMod p, ZMod.stdAddChar (x ^ 2) =
      _root_.gaussSum (quadCharC p) ZMod.stdAddChar := by
  rw [sum_sq_eq_sum_card_mul (f := fun y => ZMod.stdAddChar y)]
  simp only [_root_.gaussSum, quadCharC_apply]
  have hsplit : ∑ y : ZMod p, (((quadraticChar (ZMod p) y : ℤ) : ℂ) + 1) * ZMod.stdAddChar y
      = (∑ y : ZMod p, ((quadraticChar (ZMod p) y : ℤ) : ℂ) * ZMod.stdAddChar y)
        + ∑ y : ZMod p, ZMod.stdAddChar y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  calc ∑ y : ZMod p, ((Finset.univ.filter (fun x : ZMod p => x ^ 2 = y)).card : ℂ) * ZMod.stdAddChar y
      = ∑ y : ZMod p, (((quadraticChar (ZMod p) y : ℤ) : ℂ) + 1) * ZMod.stdAddChar y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [card_sq_eq p hp2 y]
    _ = _ := by
        rw [hsplit, sum_stdAddChar_eq_zero p (by have h2 : p.Prime := Fact.out; have := h2.two_le; omega)]
        simp


lemma gaussSum_quadCharC_sq (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) :
    _root_.gaussSum (quadCharC p) ZMod.stdAddChar ^ 2 =
      ((-1 : ℂ) ^ ((p - 1) / 2)) * (p : ℂ) := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hpodd : p % 2 = 1 := by
    have hp : p.Prime := Fact.out
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have hχ₁ : quadCharC p ≠ 1 := by
    intro h
    apply quadraticChar_ne_one hF
    refine MulChar.ext fun a => ?_
    have ha : quadCharC p (a : ZMod p) = 1 := by
      rw [h]; exact MulChar.one_apply a.isUnit
    rw [quadCharC_apply] at ha
    have h2 : quadraticChar (ZMod p) (a : ZMod p) = 1 := by exact_mod_cast ha
    rw [h2]
    exact (MulChar.one_apply a.isUnit).symm
  have hχ₂ : (quadCharC p).IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  have hsq := _root_.gaussSum_sq (χ := quadCharC p) hχ₁ hχ₂ (ψ := ZMod.stdAddChar)
    (ZMod.isPrimitive_stdAddChar p)
  rw [hsq]
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  rw [hcard]
  have hneg : quadCharC p (-1) = ((-1 : ℂ) ^ ((p - 1) / 2)) := by
    rw [quadCharC_apply, quadraticChar_neg_one hF, ZMod.card]
    have hχ4 : ZMod.χ₄ (p : ZMod 4) = (-1) ^ (p / 2) := ZMod.χ₄_eq_neg_one_pow hpodd
    rw [hχ4]
    have hdiv : p / 2 = (p - 1) / 2 := by omega
    rw [hdiv]
    push_cast
    ring
  rw [hneg]


lemma sum_quadChar_mul_stdAddChar (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) (u : ℤ)
    (hu : (u : ZMod p) ≠ 0) :
    ∑ x : ZMod p, ZMod.stdAddChar ((u : ZMod p) * x ^ 2) =
      ∑ y : ZMod p, quadCharC p y * ZMod.stdAddChar ((u : ZMod p) * y) := by
  rw [sum_sq_eq_sum_card_mul (f := fun y => ZMod.stdAddChar ((u : ZMod p) * y))]
  have hzero : ∑ y : ZMod p, ZMod.stdAddChar ((u : ZMod p) * y) = 0 := by
    have h1 : (ZMod.stdAddChar (N := p)).mulShift (u : ZMod p) ≠ 1 :=
      ZMod.isPrimitive_stdAddChar p hu
    have := AddChar.sum_eq_zero_of_ne_one h1
    simpa [AddChar.mulShift_apply] using this
  have hsplit : ∑ y : ZMod p, (((quadraticChar (ZMod p) y : ℤ) : ℂ) + 1) * ZMod.stdAddChar ((u : ZMod p) * y)
      = (∑ y : ZMod p, quadCharC p y * ZMod.stdAddChar ((u : ZMod p) * y))
        + ∑ y : ZMod p, ZMod.stdAddChar ((u : ZMod p) * y) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [quadCharC_apply]; ring
  calc ∑ y : ZMod p, ((Finset.univ.filter (fun x : ZMod p => x ^ 2 = y)).card : ℂ) * ZMod.stdAddChar ((u : ZMod p) * y)
      = ∑ y : ZMod p, (((quadraticChar (ZMod p) y : ℤ) : ℂ) + 1) * ZMod.stdAddChar ((u : ZMod p) * y) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [card_sq_eq p hp2 y]
    _ = _ := by
        rw [hsplit, hzero]
        simp

lemma gaussSum_mul_p (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) (u : ℤ)
    (hu : (u : ZMod p) ≠ 0) :
    ∑ x : ZMod p, ZMod.stdAddChar ((u : ZMod p) * x ^ 2) =
      quadCharC p (u : ZMod p) * ∑ x : ZMod p, ZMod.stdAddChar (x ^ 2) := by
  rw [sum_quadChar_mul_stdAddChar p hp2 u hu]
  let a : (ZMod p)ˣ := Units.mk0 (u : ZMod p) hu
  have ha : (a : ZMod p) = (u : ZMod p) := Units.val_mk0 hu
  have hshift : ∑ y : ZMod p, quadCharC p y * ZMod.stdAddChar ((u : ZMod p) * y)
      = _root_.gaussSum (quadCharC p) ((ZMod.stdAddChar (N := p)).mulShift (a : ZMod p)) := by
    simp [_root_.gaussSum, AddChar.mulShift_apply, ha, mul_comm]
  rw [hshift, _root_.gaussSum_mulShift_eq]
  have hinv : (quadCharC p)⁻¹ = quadCharC p :=
    ((quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)).inv
  rw [hinv, ← sum_stdAddChar_sq_eq p hp2]
  simp [ha]


lemma val_add_mul_lt (p m : ℕ) [NeZero p] (y : ZMod (p^(m+1))) (t : ZMod p) :
    y.val + p^(m+1) * t.val < p^(m+2) := by
  have h1 : y.val < p^(m+1) := ZMod.val_lt y
  have h2 : t.val < p := ZMod.val_lt t
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hA : 0 < p^(m+1) := pow_pos hp _
  have hs : p^(m+2) = p^(m+1) * p := by rw [show m + 2 = m + 1 + 1 from rfl, pow_succ]
  nlinarith [h1, h2, hp, hA, hs]

noncomputable def zmodDigitEquiv (p m : ℕ) [NeZero p] :
    ZMod (p ^ (m + 1)) × ZMod p ≃ ZMod (p ^ (m + 2)) := by
  classical
  have hinj : Function.Injective
      (fun z : ZMod (p^(m+1)) × ZMod p => ((z.1.val + p^(m+1) * z.2.val : ℕ) : ZMod (p^(m+2)))) := by
    intro z1 z2 h
    have hval : z1.1.val + p^(m+1) * z1.2.val = z2.1.val + p^(m+1) * z2.2.val := by
      have h1 := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt (val_add_mul_lt p m z1.1 z1.2),
           ZMod.val_natCast_of_lt (val_add_mul_lt p m z2.1 z2.2)] at h1
    have hA : p^(m+1) ≠ 0 := pow_ne_zero _ (NeZero.ne p)
    have ha : z1.1.val = z2.1.val := by
      have := congrArg (fun n => n % p^(m+1)) hval
      have h1 : (z1.1.val + p^(m+1) * z1.2.val) % p^(m+1) = z1.1.val := by
        rw [Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (ZMod.val_lt z1.1)
      have h2 : (z2.1.val + p^(m+1) * z2.2.val) % p^(m+1) = z2.1.val := by
        rw [Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (ZMod.val_lt z2.1)
      rw [h1, h2] at this
      exact this
    have hb : z1.2.val = z2.2.val := by
      have h' : p^(m+1) * z1.2.val = p^(m+1) * z2.2.val := by omega
      exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hA) h'
    ext
    · exact ZMod.val_injective _ ha
    · exact ZMod.val_injective _ hb
  refine Equiv.ofBijective _ ⟨hinj, ?_⟩
  have hcard : Fintype.card (ZMod (p ^ (m + 1)) × ZMod p) = Fintype.card (ZMod (p ^ (m + 2))) := by
    simp only [Fintype.card_prod, ZMod.card]
    ring
  exact (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard)).mp hinj

lemma zmodDigitEquiv_apply (p m : ℕ) [NeZero p] (z : ZMod (p^(m+1)) × ZMod p) :
    (zmodDigitEquiv p m z).val = z.1.val + p^(m+1) * z.2.val :=
  ZMod.val_natCast_of_lt (val_add_mul_lt p m z.1 z.2)



lemma stdAddChar_pow_mul_int (p m : ℕ) [NeZero p] (z : ℤ) :
    ZMod.stdAddChar (N := p ^ (m + 2)) (((p ^ (m + 1) : ℕ) : ZMod (p ^ (m + 2))) * (z : ZMod (p ^ (m + 2)))) =
      ZMod.stdAddChar (N := p) (z : ZMod p) := by
  rw [show (((p ^ (m + 1) : ℕ) : ZMod (p ^ (m + 2))) * (z : ZMod (p ^ (m + 2))))
      = ((((p ^ (m + 1) : ℕ) * z : ℤ) : ZMod (p ^ (m + 2)))) by push_cast; ring]
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  rw [show (p : ℂ) ^ (m + 2) = ((p : ℂ) ^ (m + 1)) * (p : ℂ) by
    rw [show m + 2 = m + 1 + 1 from rfl, pow_succ]]
  field_simp

lemma stdAddChar_pow_sq_mul_int (p m : ℕ) [NeZero p] (z : ℤ) :
    ZMod.stdAddChar (N := p ^ (m + 2)) (((p ^ 2 : ℕ) : ZMod (p ^ (m + 2))) * (z : ZMod (p ^ (m + 2)))) =
      ZMod.stdAddChar (N := p ^ m) (z : ZMod (p ^ m)) := by
  rw [show (((p ^ 2 : ℕ) : ZMod (p ^ (m + 2))) * (z : ZMod (p ^ (m + 2))))
      = ((((p ^ 2 : ℕ) * z : ℤ) : ZMod (p ^ (m + 2)))) by push_cast; ring]
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  rw [show (p : ℂ) ^ (m + 2) = (p : ℂ) ^ m * (p : ℂ) ^ 2 by
    rw [show m + 2 = m + 2 from rfl, pow_add]]
  field_simp


open scoped Classical

lemma cyclicGaussSum_recurrence (p m : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) (u : ℤ)
    (hu : (u : ZMod p) ≠ 0) :
    (∑ x : ZMod (p ^ (m + 2)), ZMod.stdAddChar ((u : ZMod (p ^ (m + 2))) * x ^ 2))
      = (p : ℂ) * (∑ x : ZMod (p ^ m), ZMod.stdAddChar ((u : ZMod (p ^ m)) * x ^ 2)) := by
  classical
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hp2Z : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have h2 : (p : ℕ) ∣ 2 := by
      have := Int.natAbs_dvd_natAbs.mpr h
      simpa using this
    rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h1 | h1
    · have hpp : p.Prime := Fact.out
      exact hpp.ne_one h1
    · exact hp2 h1
  have huZ : ¬ (p : ℤ) ∣ u := by
    intro h
    exact hu ((CharP.intCast_eq_zero_iff (ZMod p) p u).mpr h)
  have hA2 : ((p ^ (m + 1) : ℕ) : ZMod (p ^ (m + 2))) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, ← pow_mul]
    exact Nat.pow_dvd_pow p (by omega)
  -- Step 1: reindex
  have step1 : (∑ x : ZMod (p ^ (m + 2)), ZMod.stdAddChar ((u : ZMod (p ^ (m + 2))) * x ^ 2))
      = ∑ y : ZMod (p ^ (m + 1)), ∑ t : ZMod p,
          ZMod.stdAddChar ((u : ZMod (p ^ (m + 2))) * (zmodDigitEquiv p m (y, t)) ^ 2) := by
    rw [← Equiv.sum_comp (zmodDigitEquiv p m)]
    rw [Fintype.sum_prod_type]
  rw [step1]
  -- Step 2: inner sum
  have hinner : ∀ y : ZMod (p ^ (m + 1)),
      ∑ t : ZMod p, ZMod.stdAddChar ((u : ZMod (p ^ (m + 2))) * (zmodDigitEquiv p m (y, t)) ^ 2)
        = ZMod.stdAddChar ((u : ZMod (p ^ (m + 2))) * ((y.val : ℕ) : ZMod (p^(m+2))) ^ 2)
            * (if (p : ℕ) ∣ y.val then (p : ℂ) else 0) := by
    intro y
    set Y : ZMod (p^(m+2)) := ((y.val : ℕ) : ZMod (p^(m+2))) with hY
    set Aa : ZMod (p^(m+2)) := ((p ^ (m + 1) : ℕ) : ZMod (p^(m+2))) with hAa
    have hAa2 : Aa ^ 2 = 0 := by rw [hAa]; exact hA2
    have hterm : ∀ t : ZMod p,
        ZMod.stdAddChar ((u : ZMod (p ^ (m + 2))) * (zmodDigitEquiv p m (y, t)) ^ 2)
          = ZMod.stdAddChar ((u : ZMod (p ^ (m + 2))) * Y ^ 2)
            * ZMod.stdAddChar (N := p) (((2 * u * (y.val : ℤ) : ℤ) : ZMod p) * t) := by
      intro t
      set T : ZMod (p^(m+2)) := ((t.val : ℕ) : ZMod (p^(m+2))) with hT
      have herw : zmodDigitEquiv p m (y, t) = Y + Aa * T := by
        have h1 : zmodDigitEquiv p m (y, t) = ((y.val + p^(m+1) * t.val : ℕ) : ZMod (p^(m+2))) := by
          rw [← ZMod.natCast_zmod_val (zmodDigitEquiv p m (y, t)), zmodDigitEquiv_apply]
        rw [h1, hY, hAa, hT]
        push_cast
        ring
      have hsq : (zmodDigitEquiv p m (y, t)) ^ 2 = Y ^ 2 + Aa * (2 * Y * T) := by
        rw [herw]
        calc (Y + Aa * T) ^ 2 = Y ^ 2 + 2 * Aa * Y * T + Aa ^ 2 * T ^ 2 := by ring
          _ = Y ^ 2 + Aa * (2 * Y * T) := by rw [hAa2]; ring
      have hu_sq : (u : ZMod (p^(m+2))) * (zmodDigitEquiv p m (y, t)) ^ 2
          = (u : ZMod (p^(m+2))) * Y ^ 2
            + Aa * ((((2 * u * (y.val : ℤ) : ℤ) * (t.val : ℤ)) : ℤ) : ZMod (p^(m+2))) := by
        rw [hsq, hY, hT]
        push_cast
        ring
      rw [hu_sq, AddChar.map_add_eq_mul, stdAddChar_pow_mul_int]
      congr 1
      congr 1
      push_cast
      rw [ZMod.natCast_zmod_val t]
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    congr 1
    have hsum : ∑ t : ZMod p, ZMod.stdAddChar (N := p) (((2 * u * (y.val : ℤ) : ℤ) : ZMod p) * t)
        = if ((2 * u * (y.val : ℤ) : ℤ) : ZMod p) = 0 then (p : ℂ) else 0 := by
      have h := AddChar.sum_mulShift (ψ := ZMod.stdAddChar (N := p))
        (((2 * u * (y.val : ℤ) : ℤ) : ZMod p)) (ZMod.isPrimitive_stdAddChar p)
      rw [ZMod.card] at h
      by_cases hc : (((2 * u * (y.val : ℤ) : ℤ) : ZMod p) = 0)
      · rw [if_pos hc]
        rw [if_pos hc] at h
        rw [← h]
        exact Finset.sum_congr rfl fun t _ => by rw [mul_comm]
      · rw [if_neg hc]
        rw [if_neg hc] at h
        simp only [Nat.cast_zero] at h
        rw [← h]
        exact Finset.sum_congr rfl fun t _ => by rw [mul_comm]
    rw [hsum]
    have hiff : (((2 * u * (y.val : ℤ) : ℤ) : ZMod p) = 0) ↔ (p : ℕ) ∣ y.val := by
      rw [CharP.intCast_eq_zero_iff (ZMod p) p]
      constructor
      · intro h
        rcases hpZ.dvd_mul.mp h with h1 | h1
        · rcases hpZ.dvd_mul.mp h1 with h2 | h2
          · exact absurd h2 hp2Z
          · exact absurd h2 huZ
        · exact_mod_cast h1
      · intro h
        exact dvd_mul_of_dvd_right (by exact_mod_cast h) _
    simp only [hiff]
  simp_rw [hinner]
  -- Step 3: pull out p and filter
  have hstep : ∀ y : ZMod (p ^ (m + 1)),
      ZMod.stdAddChar ((u : ZMod (p ^ (m + 2))) * ((y.val : ℕ) : ZMod (p^(m+2))) ^ 2)
          * (if (p : ℕ) ∣ y.val then (p : ℂ) else 0)
        = if (p : ℕ) ∣ y.val then (p : ℂ) * ZMod.stdAddChar ((u : ZMod (p ^ (m + 2))) * ((y.val : ℕ) : ZMod (p^(m+2))) ^ 2) else 0 := by
    intro y
    split_ifs <;> ring

  have hreindex : ∑ y ∈ Finset.univ.filter (fun y : ZMod (p ^ (m + 1)) => (p : ℕ) ∣ y.val),
        ZMod.stdAddChar ((u : ZMod (p ^ (m + 2))) * ((y.val : ℕ) : ZMod (p^(m+2))) ^ 2)
      = ∑ z : ZMod (p ^ m), ZMod.stdAddChar ((u : ZMod (p ^ (m + 2))) * ((p * z.val : ℕ) : ZMod (p^(m+2))) ^ 2) := by
    symm
    refine Finset.sum_bij (fun z _ => ((p * z.val : ℕ) : ZMod (p^(m+1)))) ?_ ?_ ?_ ?_
    · intro z _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt : p * z.val < p ^ (m + 1) := by
        have h1 : z.val < p ^ m := ZMod.val_lt z
        have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
        calc p * z.val < p * p ^ m := Nat.mul_lt_mul_of_pos_left h1 hp
          _ = p ^ (m + 1) := by rw [pow_succ']
      rw [ZMod.val_natCast_of_lt hlt]
      exact dvd_mul_right p z.val
    · intro z1 _ z2 _ h
      have h1 : ((p * z1.val : ℕ) : ZMod (p^(m+1))).val = ((p * z2.val : ℕ) : ZMod (p^(m+1))).val := by rw [h]
      have hlt1 : p * z1.val < p ^ (m + 1) := by
        have := ZMod.val_lt z1
        have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
        calc p * z1.val < p * p ^ m := Nat.mul_lt_mul_of_pos_left this hp
          _ = p ^ (m + 1) := by rw [pow_succ']
      have hlt2 : p * z2.val < p ^ (m + 1) := by
        have := ZMod.val_lt z2
        have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
        calc p * z2.val < p * p ^ m := Nat.mul_lt_mul_of_pos_left this hp
          _ = p ^ (m + 1) := by rw [pow_succ']
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at h1
      have h2 : z1.val = z2.val := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne p)) h1
      exact ZMod.val_injective _ h2
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨k, hk⟩ := hy
      have hklt : k < p ^ m := by
        have h1 : y.val < p ^ (m + 1) := ZMod.val_lt y
        rw [hk] at h1
        rw [pow_succ'] at h1
        exact (Nat.mul_lt_mul_left (Nat.pos_of_ne_zero (NeZero.ne p))).mp h1
      refine ⟨(k : ZMod (p ^ m)), Finset.mem_univ _, ?_⟩
      apply ZMod.val_injective
      have hkval : ((k : ZMod (p^m)).val) = k := ZMod.val_natCast_of_lt hklt
      have hlt : p * ((k : ZMod (p^m)).val) < p ^ (m + 1) := by
        rw [hkval]
        have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
        calc p * k < p * p ^ m := Nat.mul_lt_mul_of_pos_left hklt hp
          _ = p ^ (m + 1) := by rw [pow_succ']
      rw [ZMod.val_natCast_of_lt hlt, hkval, hk]
    · intro z _
      -- the function values agree
      congr 2
      have hlt : p * z.val < p ^ (m + 1) := by
        have := ZMod.val_lt z
        have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
        calc p * z.val < p * p ^ m := Nat.mul_lt_mul_of_pos_left this hp
          _ = p ^ (m + 1) := by rw [pow_succ']
      rw [ZMod.val_natCast_of_lt hlt]
  simp_rw [hstep]
  rw [← Finset.sum_filter]
  rw [← Finset.mul_sum]
  rw [hreindex]
  -- Step 5: convert each summand
  have hfinal : ∀ z : ZMod (p ^ m),
      ZMod.stdAddChar ((u : ZMod (p ^ (m + 2))) * ((p * z.val : ℕ) : ZMod (p^(m+2))) ^ 2)
        = ZMod.stdAddChar ((u : ZMod (p ^ m)) * z ^ 2) := by
    intro z
    have h1 : (u : ZMod (p ^ (m + 2))) * ((p * z.val : ℕ) : ZMod (p^(m+2))) ^ 2
        = ((p ^ 2 : ℕ) : ZMod (p^(m+2))) * ((u * (z.val : ℤ) ^ 2 : ℤ) : ZMod (p^(m+2))) := by
      push_cast
      ring
    rw [h1, stdAddChar_pow_sq_mul_int]
    congr 1
    push_cast
    rw [ZMod.natCast_zmod_val]
  simp_rw [hfinal]



/-- The unnormalised Gauss sum `G(u,p^k) = ∑_{x ∈ ℤ/p^k} exp(2πi u x²/p^k)`. -/
noncomputable def cyclicGaussSum (p k : ℕ) [NeZero (p ^ k)] (u : ℤ) : ℂ :=
  ∑ x : ZMod (p ^ k), ZMod.stdAddChar ((u : ZMod (p ^ k)) * x ^ 2)

lemma gaussSum_cyclicForm_eq (p k : ℕ) [NeZero (p ^ k)] (u : ℤ) :
    gaussSum (cyclicForm p k u) = cyclicGaussSum p k u :=
  gaussSum_cyclicForm p k u

/-- Transport of the `k = 1` Gauss sum from `ℤ/p¹` to `ℤ/p`. -/
lemma cyclicGaussSum_one_eq_sum (p : ℕ) [NeZero p] (u : ℤ) :
    cyclicGaussSum p 1 u = ∑ y : ZMod p, ZMod.stdAddChar ((u : ZMod p) * y ^ 2) := by
  let e := ZMod.ringEquivCongr (pow_one p : p^1 = p)
  rw [cyclicGaussSum, ← Equiv.sum_comp e.toEquiv (fun y : ZMod p => ZMod.stdAddChar ((u : ZMod p) * y ^ 2))]
  refine Finset.sum_congr rfl fun x _ => ?_
  change ZMod.stdAddChar ((u : ZMod (p^1)) * x ^ 2) = ZMod.stdAddChar ((u : ZMod p) * (e x) ^ 2)
  have he : e ((u : ZMod (p^1)) * x ^ 2) = (u : ZMod p) * (e x) ^ 2 := by
    rw [map_mul, map_pow]
    have hu : e (u : ZMod (p^1)) = (u : ZMod p) :=
      ZMod.ringEquivCongr_intCast (pow_one p) u
    rw [hu]
  rw [← he]
  have h1 : ZMod.stdAddChar (N := p^1) ((u : ZMod (p^1)) * x ^ 2)
      = ZMod.stdAddChar (N := p) (e ((u : ZMod (p^1)) * x ^ 2)) := by
    set a : ZMod (p^1) := (u : ZMod (p^1)) * x ^ 2 with ha_def
    have ha : a = (((a.val : ℤ)) : ZMod (p^1)) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    have hb : e a = (((a.val : ℤ)) : ZMod p) := by
      conv_lhs => rw [ha]
      exact map_intCast e (a.val : ℤ)
    have hb' : e (((a.val : ℤ)) : ZMod (p^1)) = (((a.val : ℤ)) : ZMod p) := by
      rw [← ha]; exact hb
    rw [ha, hb', ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    simp only [pow_one]
  exact h1

lemma cyclicGaussSum_zero (p : ℕ) [NeZero p] (u : ℤ) : cyclicGaussSum p 0 u = 1 := by
  unfold cyclicGaussSum
  rw [Finset.sum_eq_single 0]
  · simp only [pow_two, mul_zero, AddChar.map_zero_eq_one]
  · intro b _ hb
    exfalso
    apply hb
    apply ZMod.val_injective
    have hlt : b.val < 1 := (pow_zero p) ▸ ZMod.val_lt b
    have h0 : b.val = 0 := by omega
    rw [ZMod.val_zero, h0]
  · intro h
    exact absurd (Finset.mem_univ 0) h

lemma cyclicGaussSum_add_two (p m : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) (u : ℤ)
    (hu : (u : ZMod p) ≠ 0) :
    cyclicGaussSum p (m + 2) u = (p : ℂ) * cyclicGaussSum p m u :=
  cyclicGaussSum_recurrence p m hp2 u hu

lemma cyclicGaussSum_one (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) (u : ℤ)
    (hu : (u : ZMod p) ≠ 0) :
    cyclicGaussSum p 1 u = ((legendreSym p u : ℤ) : ℂ) * cyclicGaussSum p 1 1 := by
  rw [cyclicGaussSum_one_eq_sum p u, cyclicGaussSum_one_eq_sum p 1]
  have h := gaussSum_mul_p p hp2 u hu
  have hleg : quadCharC p (u : ZMod p) = ((legendreSym p u : ℤ) : ℂ) := rfl
  rw [hleg] at h
  simpa [one_mul] using h

lemma cyclicGaussSum_one_one_sq (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) :
    cyclicGaussSum p 1 1 ^ 2 = (-1 : ℂ) ^ ((p - 1) / 2) * (p : ℂ) := by
  rw [cyclicGaussSum_one_eq_sum p 1]
  have h := gaussSum_quadCharC_sq p hp2
  rw [← sum_stdAddChar_sq_eq p hp2] at h
  simpa [one_mul] using h

lemma cyclicGaussSum_even (p m : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) (u : ℤ)
    (hu : (u : ZMod p) ≠ 0) :
    cyclicGaussSum p (2 * m) u = (p : ℂ) ^ m := by
  induction m with
  | zero => simpa using cyclicGaussSum_zero p u
  | succ m ih =>
      have h : 2 * (m + 1) = 2 * m + 2 := by ring
      rw [h, cyclicGaussSum_add_two p (2*m) hp2 u hu, ih, pow_succ]
      ring

lemma cyclicGaussSum_odd (p m : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) (u : ℤ)
    (hu : (u : ZMod p) ≠ 0) :
    cyclicGaussSum p (2 * m + 1) u = (p : ℂ) ^ m * cyclicGaussSum p 1 u := by
  induction m with
  | zero => simp
  | succ m ih =>
      have h : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by ring
      rw [h, cyclicGaussSum_add_two p (2*m+1) hp2 u hu, ih, pow_succ]
      ring

/-- `G(u, p^{2m}) = p^m` (Gauss-sum evaluation for even `k`), for `p` an odd prime and `p ∤ u`. -/
lemma gaussSum_cyclicForm_even (p m : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) (u : ℤ)
    (hu : (u : ZMod p) ≠ 0) :
    gaussSum (cyclicForm p (2 * m) u) = (p : ℂ) ^ m := by
  rw [gaussSum_cyclicForm_eq]
  exact cyclicGaussSum_even p m hp2 u hu

/-- `G(u, p^{2m+1}) = p^m G(u, p)` (Gauss-sum evaluation for odd `k`). -/
lemma gaussSum_cyclicForm_odd (p m : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) (u : ℤ)
    (hu : (u : ZMod p) ≠ 0) :
    gaussSum (cyclicForm p (2 * m + 1) u) = (p : ℂ) ^ m * gaussSum (cyclicForm p 1 u) := by
  rw [gaussSum_cyclicForm_eq, gaussSum_cyclicForm_eq]
  exact cyclicGaussSum_odd p m hp2 u hu

/-- `G(u, p) = (u/p) G(1, p)`: the dependence of the base Gauss sum on `u` is through the
Legendre symbol. -/
lemma gaussSum_cyclicForm_one (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) (u : ℤ)
    (hu : (u : ZMod p) ≠ 0) :
    gaussSum (cyclicForm p 1 u) = ((legendreSym p u : ℤ) : ℂ) * gaussSum (cyclicForm p 1 1) := by
  rw [gaussSum_cyclicForm_eq, gaussSum_cyclicForm_eq]
  exact cyclicGaussSum_one p hp2 u hu

/-- **Quadratic Gauss sum**: `G(1,p)^2 = (-1)^{(p-1)/2} p`. -/
theorem gaussSum_cyclicForm_one_sq (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) :
    gaussSum (cyclicForm p 1 1) ^ 2 = (-1 : ℂ) ^ ((p - 1) / 2) * (p : ℂ) := by
  rw [gaussSum_cyclicForm_eq]
  exact cyclicGaussSum_one_one_sq p hp2


/-! ### Normalised Gauss sums and the sign `ε_p` -/

/-- The quartic sign `ε_p`: `1` when `p ≡ 1 (mod 4)` and `i = ζ₈²` when `p ≡ 3 (mod 4)`. -/
noncomputable def gaussEps (p : ℕ) : ℂ := if p % 4 = 1 then 1 else Complex.I

lemma zeta8_sq : zeta8 ^ 2 = Complex.I := by
  rw [zeta8_pow_eq_exp]
  have h : ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 8) = Real.pi / 2 * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_div_two_mul_I]

lemma gaussEps_sq (p : ℕ) (hp2 : p ≠ 2) (hp : p.Prime) :
    gaussEps p ^ 2 = ((-1 : ℂ) ^ ((p - 1) / 2)) := by
  have hpmod : p % 4 = 1 ∨ p % 4 = 3 := by
    have h2 : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · exact absurd h hp2
      · exact h
    omega
  rcases hpmod with h | h
  · rw [gaussEps, if_pos h, one_pow]
    exact (Even.neg_one_pow (n := (p - 1) / 2) ⟨(p - 1) / 4, by omega⟩).symm
  · rw [gaussEps, if_neg (by omega), Complex.I_sq]
    exact (Odd.neg_one_pow (n := (p - 1) / 2) ⟨(p - 3) / 4, by omega⟩).symm

lemma tau_cyclicForm_eq (p k : ℕ) [NeZero (p ^ k)] (u : ℤ) :
    tau (cyclicForm p k u) = cyclicGaussSum p k u / (Real.sqrt ((p ^ k : ℕ) : ℝ) : ℂ) := by
  rw [tau, gaussSum_cyclicForm_eq, ZMod.card]

lemma tau_cyclicForm_even (p m : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) (u : ℤ)
    (hu : (u : ZMod p) ≠ 0) :
    tau (cyclicForm p (2 * m) u) = 1 := by
  rw [tau_cyclicForm_eq, cyclicGaussSum_even p m hp2 u hu]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  have hsqrt : Real.sqrt ((p ^ (2 * m) : ℕ) : ℝ) = (p : ℝ) ^ m := by
    have h : ((p ^ (2 * m) : ℕ) : ℝ) = ((p : ℝ) ^ m) ^ 2 := by
      push_cast
      rw [← pow_mul]
      congr 1
      ring
    rw [h, Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  push_cast
  exact div_self (pow_ne_zero m (by exact_mod_cast (NeZero.ne p)))

/-! ### Sign of the quadratic Gauss sum (Estermann's elementary proof) -/

open scoped BigOperators
open Complex Real

/-- EstA primitive `4p`-th root of unity `γ = exp(π i / (2p))`. -/
noncomputable def gamma (p : ℕ) : ℂ :=
  Complex.exp (((Real.pi / (2 * (p : ℝ))) : ℝ) * Complex.I)

/-- `E(n) = exp(π i n² / (2p)) = γ^{n²}`. -/
noncomputable def E (p n : ℕ) : ℂ := gamma p ^ (n ^ 2)

lemma gamma_pow_p (p : ℕ) [NeZero p] : gamma p ^ p = Complex.I := by
  unfold gamma
  rw [← Complex.exp_nat_mul]
  have h : ((p : ℕ) : ℂ) * (((Real.pi / (2 * (p : ℝ))) : ℝ) * Complex.I)
      = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
    push_cast
    field_simp
  rw [h]
  have h2 : ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) / 2 * Complex.I := by
    push_cast; ring
  rw [h2, Complex.exp_pi_div_two_mul_I]

lemma gamma_pow_four_mul (p : ℕ) [NeZero p] : gamma p ^ (4 * p) = 1 := by
  unfold gamma
  rw [← Complex.exp_nat_mul]
  have h : ((4 * p : ℕ) : ℂ) * (((Real.pi / (2 * (p : ℝ))) : ℝ) * Complex.I)
      = 2 * (Real.pi : ℂ) * Complex.I := by
    have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
    push_cast
    field_simp
    ring
  rw [h, Complex.exp_two_pi_mul_I]

lemma E_eq_exp (p n : ℕ) [NeZero p] :
    E p n = Complex.exp (((Real.pi * (n : ℝ) ^ 2 / (2 * (p : ℝ))) : ℝ) * Complex.I) := by
  unfold E gamma
  rw [← Complex.exp_nat_mul]
  congr 1
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  push_cast
  field_simp

lemma E_zero (p : ℕ) [NeZero p] : E p 0 = 1 := by
  unfold E
  simp

lemma E_two_mul (p r : ℕ) [NeZero p] : E p (2 * r) = E p r ^ 4 := by
  unfold E
  rw [show (2 * r) ^ 2 = 4 * r ^ 2 by ring]
  ring

lemma E_sub_two_mul (p r : ℕ) [NeZero p] (h : 2 * r ≤ p) :
    E p (p - 2 * r) = (gamma p) ^ (p ^ 2) * E p r ^ 4 := by
  unfold E
  have h4 : gamma p ^ (4 * p) = 1 := gamma_pow_four_mul p
  have hpr : gamma p ^ (4 * p * r) = 1 := by
    rw [show 4 * p * r = (4 * p) * r by ring, pow_mul, h4, one_pow]
  have hadd : gamma p ^ ((p - 2 * r) ^ 2) =
      gamma p ^ ((p - 2 * r) ^ 2 + 4 * p * r) := by
    rw [pow_add, hpr, mul_one]
  rw [hadd]
  have hexp : (p - 2 * r) ^ 2 + 4 * p * r = p ^ 2 + 4 * r ^ 2 := by
    zify [h]
    ring
  rw [hexp]
  rw [pow_add, pow_mul]
  ring

/-- The canonical bijection `ZMod p ≃ Fin p` given by `val`. -/
noncomputable def zmodEquivFin (p : ℕ) [NeZero p] : ZMod p ≃ Fin p where
  toFun x := ⟨x.val, ZMod.val_lt x⟩
  invFun i := (i.val : ZMod p)
  left_inv x := by
    dsimp
    exact ZMod.natCast_zmod_val x
  right_inv i := by
    apply Fin.ext
    dsimp
    exact ZMod.val_natCast_of_lt i.isLt

lemma sum_ZMod_eq_sum_range (p : ℕ) [NeZero p] (f : ZMod p → ℂ) :
    (∑ x : ZMod p, f x) = ∑ n ∈ Finset.range p, f (n : ZMod p) := by
  calc (∑ x : ZMod p, f x)
      = ∑ i : Fin p, f ((i.val : ℕ) : ZMod p) := by
        rw [← Equiv.sum_comp (zmodEquivFin p).symm f]
        exact Finset.sum_congr rfl fun i _ => rfl
    _ = ∑ n ∈ Finset.range p, f (n : ZMod p) := by
        rw [Fin.sum_univ_eq_sum_range (fun n => f (n : ZMod p)) p]

lemma E_pow_four_eq_stdAddChar (p n : ℕ) [NeZero p] :
    E p n ^ 4 = ZMod.stdAddChar (N := p) ((n ^ 2 : ℕ) : ZMod p) := by
  rw [show ((n ^ 2 : ℕ) : ZMod p) = (((n ^ 2 : ℕ) : ℤ) : ZMod p) by push_cast; ring]
  rw [ZMod.stdAddChar_coe]
  have h4 : E p n ^ 4 = gamma p ^ (4 * n ^ 2) := by
    unfold E
    rw [show 4 * n ^ 2 = n ^ 2 * 4 by ring, ← pow_mul]
  rw [h4]
  unfold gamma
  rw [← Complex.exp_nat_mul]
  congr 1
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  push_cast
  field_simp
  ring

lemma cyclicGaussSum_eq_sum_E4 (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) :
    cyclicGaussSum p 1 1 = ∑ n ∈ Finset.range p, E p n ^ 4 := by
  rw [cyclicGaussSum_one_eq_sum p 1]
  have h1 : (∑ y : ZMod p, ZMod.stdAddChar (((1 : ℤ) : ZMod p) * y ^ 2))
      = ∑ y : ZMod p, ZMod.stdAddChar (y ^ 2) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    norm_num
  rw [h1]
  rw [sum_ZMod_eq_sum_range p (fun y : ZMod p => ZMod.stdAddChar (y ^ 2))]
  refine Finset.sum_congr rfl fun n _ => ?_
  calc ZMod.stdAddChar ((n : ZMod p) ^ 2)
      = ZMod.stdAddChar ((n ^ 2 : ℕ) : ZMod p) := by
        congr 1
        push_cast
        ring
    _ = E p n ^ 4 := (E_pow_four_eq_stdAddChar p n).symm

lemma E_pow_four_eq_gamma (p n : ℕ) :
    E p n ^ 4 = gamma p ^ (4 * n ^ 2) := by
  unfold E
  rw [show 4 * n ^ 2 = n ^ 2 * 4 by ring, ← pow_mul]

lemma E_sub_pow_four (p r : ℕ) [NeZero p] (h : r ≤ p) :
    E p (p - r) ^ 4 = E p r ^ 4 := by
  rw [E_pow_four_eq_gamma p (p - r), E_pow_four_eq_gamma p r]
  have h4 : gamma p ^ (4 * p) = 1 := gamma_pow_four_mul p
  have h8 : gamma p ^ (8 * p) = 1 := by
    rw [show 8 * p = (4 * p) * 2 by ring, pow_mul, h4, one_pow]
  have h8r : gamma p ^ (8 * p * r) = 1 := by
    rw [show 8 * p * r = (8 * p) * r by ring, pow_mul, h8, one_pow]
  have hstep : gamma p ^ (4 * (p - r) ^ 2)
      = gamma p ^ (4 * (p - r) ^ 2 + 8 * p * r) := by
    rw [pow_add, h8r, mul_one]
  rw [hstep]
  have hexp : 4 * (p - r) ^ 2 + 8 * p * r = 4 * p ^ 2 + 4 * r ^ 2 := by
    zify [h]
    ring
  rw [hexp, pow_add]
  have hp2 : gamma p ^ (4 * p ^ 2) = 1 := by
    rw [show 4 * p ^ 2 = (4 * p) * p by ring, pow_mul, h4, one_pow]
  rw [hp2, one_mul]

lemma gamma_pow_p_sq (p : ℕ) [NeZero p] : gamma p ^ (p ^ 2) = Complex.I ^ p := by
  rw [show p ^ 2 = p * p by ring, pow_mul, gamma_pow_p]

/-- Splitting `∑_{0 ≤ n < 2m}` into even and odd indices. -/
lemma sum_range_two_mul_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    (∑ n ∈ Finset.range (2 * m), f n)
      = (∑ r ∈ Finset.range m, f (2 * r)) + (∑ r ∈ Finset.range m, f (2 * r + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.mul_succ]
      rw [show 2 * m + 2 = (2 * m + 1) + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ]
      rw [ih, Finset.sum_range_succ, Finset.sum_range_succ]
      abel

/-- Splitting `∑_{1 ≤ n < 2m+1}` into even and odd indices (indexed `1..m`). -/
lemma sum_Ico_one_two_mul_add_one {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    (∑ n ∈ Finset.Ico 1 (2 * m + 1), f n)
      = (∑ r ∈ Finset.Ico 1 (m + 1), f (2 * r - 1))
        + (∑ r ∈ Finset.Ico 1 (m + 1), f (2 * r)) := by
  rw [Finset.sum_Ico_eq_sum_range]
  rw [show 2 * m + 1 - 1 = 2 * m by omega]
  rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
  rw [show m + 1 - 1 = m by omega]
  calc (∑ k ∈ Finset.range (2 * m), f (1 + k))
      = (∑ r ∈ Finset.range m, f (1 + 2 * r)) + (∑ r ∈ Finset.range m, f (1 + (2 * r + 1))) :=
        sum_range_two_mul_split (fun k => f (1 + k)) m
    _ = (∑ r ∈ Finset.range m, f (2 * (1 + r) - 1))
          + (∑ r ∈ Finset.range m, f (2 * (1 + r))) := by
        congr 1
        · refine Finset.sum_congr rfl fun r _ => ?_
          congr 1
          omega
        · refine Finset.sum_congr rfl fun r _ => ?_
          congr 1
          omega

/-- Reflection `j ↦ m+1-j` of the index interval `1..m`. -/
lemma sum_Ico_one_reflect {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    (∑ r ∈ Finset.Ico 1 (m + 1), f (m + 1 - r))
      = ∑ r ∈ Finset.Ico 1 (m + 1), f r := by
  simpa using Finset.sum_Ico_reflect f 1 (m := m + 1) (n := m + 1) (by omega)

/-- Splitting `1..2m` at `m+1` and reflecting the second half. -/
lemma sum_Ico_one_two_mul_add_one_reflect {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    (∑ n ∈ Finset.Ico 1 (2 * m + 1), f n)
      = (∑ r ∈ Finset.Ico 1 (m + 1), f r)
        + (∑ r ∈ Finset.Ico 1 (m + 1), f (2 * m + 1 - r)) := by
  have hsplit : (∑ n ∈ Finset.Ico 1 (2 * m + 1), f n)
      = (∑ n ∈ Finset.Ico 1 (m + 1), f n)
        + (∑ n ∈ Finset.Ico (m + 1) (2 * m + 1), f n) := by
    rw [Finset.sum_Ico_consecutive f (by omega) (by omega)]
  rw [hsplit]
  congr 1
  -- reflect second sum: substitute n ↦ 2m+1 - n
  refine Finset.sum_nbij (fun n => 2 * m + 1 - n) ?hi ?hinj ?hsurj ?h
  · intro n hn
    simp only [Finset.mem_Ico] at hn ⊢
    omega
  · intro n1 hn1 n2 hn2 h
    simp only [Finset.mem_coe, Finset.mem_Ico] at hn1 hn2
    dsimp only at h
    omega
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_Ico] at hr
    refine ⟨2 * m + 1 - r, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_Ico]
      omega
    · dsimp only
      omega
  · intro n hn
    simp only [Finset.mem_Ico] at hn
    congr 1
    omega

lemma sum_Ico_one_two_mul_add_one_eq_two {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ)
    (hrefl : ∀ r ∈ Finset.Ico 1 (m + 1), f (2 * m + 1 - r) = f r) :
    (∑ n ∈ Finset.Ico 1 (2 * m + 1), f n)
      = (∑ r ∈ Finset.Ico 1 (m + 1), f r) + ∑ r ∈ Finset.Ico 1 (m + 1), f r := by
  rw [sum_Ico_one_two_mul_add_one_reflect]
  congr 1
  exact Finset.sum_congr rfl fun r hr => hrefl r hr

lemma p_eq_two_mul_add_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p = 2 * ((p - 1) / 2) + 1 := by
  rcases hp.odd_of_ne_two hp2 with ⟨k, hk⟩
  rw [hk]
  have h1 : 2 * k + 1 - 1 = 2 * k := by omega
  rw [h1]
  simp

lemma cyclicGaussSum_eq_one_add_two_sum_E4 (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) :
    cyclicGaussSum p 1 1 = 1 + 2 * ∑ r ∈ Finset.Ico 1 ((p - 1) / 2 + 1), E p r ^ 4 := by
  set m := (p - 1) / 2 with hm
  have hp_eq : p = 2 * m + 1 := by
    have hp : p.Prime := Fact.out
    rw [hm]
    exact p_eq_two_mul_add_one hp hp2
  rw [cyclicGaussSum_eq_sum_E4 p hp2, Finset.range_eq_Ico]
  have hsplit : (∑ n ∈ Finset.Ico 0 p, E p n ^ 4)
      = (∑ n ∈ Finset.Ico 0 1, E p n ^ 4) + ∑ n ∈ Finset.Ico 1 p, E p n ^ 4 := by
    rw [Finset.sum_Ico_consecutive (fun n => E p n ^ 4) (by omega) (by omega)]
  rw [hsplit]
  have h01 : (∑ n ∈ Finset.Ico 0 1, E p n ^ 4) = 1 := by
    simp [E_zero]
  rw [h01]
  have hconv : (∑ n ∈ Finset.Ico 1 p, E p n ^ 4)
      = ∑ n ∈ Finset.Ico 1 (2 * m + 1), E p n ^ 4 := by rw [hp_eq]
  rw [hconv]
  have hrefl : ∀ r ∈ Finset.Ico 1 (m + 1), E p (2 * m + 1 - r) ^ 4 = E p r ^ 4 := by
    intro r hr
    simp only [Finset.mem_Ico] at hr
    rw [← hp_eq]
    exact E_sub_pow_four p r (by omega)
  rw [sum_Ico_one_two_mul_add_one_eq_two (fun n => E p n ^ 4) m hrefl]
  ring

/-- The real-axis rotating factor `η_p = 1` for `p ≡ 1 mod 4`, `-i` for `p ≡ 3 mod 4`. -/
noncomputable def eta (p : ℕ) : ℂ := if p % 4 = 1 then 1 else -Complex.I

lemma prime_mod_four (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : p % 4 = 1 ∨ p % 4 = 3 := by
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two hp2
  rcases hodd with ⟨k, hk⟩
  omega

lemma eta_sq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    eta p ^ 2 = (-1 : ℂ) ^ ((p - 1) / 2) := by
  have hp : p.Prime := Fact.out
  rcases prime_mod_four p hp2 with h | h
  · rw [eta, if_pos h, one_pow]
    exact (Even.neg_one_pow (n := (p - 1) / 2) ⟨(p - 1) / 4, by omega⟩).symm
  · rw [eta, if_neg (by omega), neg_sq, Complex.I_sq]
    exact (Odd.neg_one_pow (n := (p - 1) / 2) ⟨(p - 3) / 4, by omega⟩).symm

lemma star_eta (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    star (eta p) = (-1 : ℂ) ^ ((p - 1) / 2) * eta p := by
  have hp : p.Prime := Fact.out
  rcases prime_mod_four p hp2 with h | h
  · have hev : Even ((p - 1) / 2) := ⟨(p - 1) / 4, by omega⟩
    rw [eta, if_pos h]
    simp [Even.neg_one_pow hev]
  · have hodd : Odd ((p - 1) / 2) := ⟨(p - 3) / 4, by omega⟩
    rw [eta, if_neg (by omega)]
    rw [Odd.neg_one_pow hodd]
    simp [Complex.conj_I]

lemma cyclicGaussSum_mul_star (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) :
    cyclicGaussSum p 1 1 * star (cyclicGaussSum p 1 1) = (p : ℂ) := by
  have hp : p.Prime := Fact.out
  have hfin : IsFiniteMetricGroup (cyclicForm p 1 1) := by
    refine ⟨isQuadraticForm_cyclicForm p 1 hp 1, ?_⟩
    exact isNonDegenerate_cyclicForm p 1 hp hp2 1 (by
      intro h
      exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h)) (by omega)
  have h := gaussSum_mul_star (q := cyclicForm p 1 1) hfin
  rw [gaussSum_cyclicForm_eq] at h
  simpa [ZMod.card] using h

lemma cyclicGaussSum_star_eq (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) :
    star (cyclicGaussSum p 1 1)
      = (-1 : ℂ) ^ ((p - 1) / 2) * cyclicGaussSum p 1 1 := by
  let g : ℂ := cyclicGaussSum p 1 1
  let s : ℂ := (-1 : ℂ) ^ ((p - 1) / 2)
  have hg2 : g ^ 2 = s * p := by
    simpa [g, s] using cyclicGaussSum_one_one_sq p hp2
  have hgs : g * star g = (p : ℂ) := by
    simpa [g] using cyclicGaussSum_mul_star p hp2
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  have hs2 : s ^ 2 = 1 := by
    dsimp [s]
    rw [sq, ← pow_add, show (p - 1) / 2 + (p - 1) / 2 = 2 * ((p - 1) / 2) by omega,
      pow_mul]
    norm_num
  have hs_ne : s ≠ 0 := by
    dsimp [s]
    exact pow_ne_zero _ (by norm_num)
  have hg_ne : g ≠ 0 := by
    intro h0
    have hzero : g ^ 2 = 0 := by rw [h0]; ring
    rw [hg2] at hzero
    exact mul_ne_zero hs_ne hpC hzero
  have hsp : s * g ^ 2 = p := by
    rw [hg2]
    calc s * (s * p) = s ^ 2 * p := by ring
      _ = p := by rw [hs2, one_mul]
  have hmul : g * star g = g * (s * g) := by
    rw [hgs, ← hsp]
    ring
  have hcancel : star g = s * g := by
    exact mul_left_cancel₀ hg_ne hmul
  simpa [g, s] using hcancel

lemma two_eta (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    2 * eta p = (1 - Complex.I) * (1 + Complex.I ^ p) := by
  rcases prime_mod_four p hp2 with h | h
  · rw [eta, if_pos h, Complex.I_pow_eq_pow_mod, h]
    simp only [pow_one]
    ring_nf
    rw [Complex.I_sq]
    ring
  · rw [eta, if_neg (by omega), Complex.I_pow_eq_pow_mod, h, Complex.I_pow_three]
    ring_nf
    rw [Complex.I_sq]
    ring

lemma sum_Ico_E_eq (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) :
    (∑ n ∈ Finset.Ico 1 p, E p n)
      = (1 + Complex.I ^ p) * ∑ r ∈ Finset.Ico 1 ((p - 1) / 2 + 1), E p r ^ 4 := by
  set m := (p - 1) / 2 with hm
  have hp_eq : p = 2 * m + 1 := by
    have hp : p.Prime := Fact.out
    rw [hm]
    exact p_eq_two_mul_add_one hp hp2
  have hmain := sum_Ico_one_two_mul_add_one (E p) m
  have hleft : (∑ n ∈ Finset.Ico 1 p, E p n)
      = ∑ n ∈ Finset.Ico 1 (2 * m + 1), E p n := by rw [hp_eq]
  rw [hleft, hmain]
  have heven : (∑ r ∈ Finset.Ico 1 (m + 1), E p (2 * r))
      = ∑ r ∈ Finset.Ico 1 (m + 1), E p r ^ 4 := by
    refine Finset.sum_congr rfl fun r _ => ?_
    exact E_two_mul p r
  have hodd : (∑ r ∈ Finset.Ico 1 (m + 1), E p (2 * r - 1))
      = Complex.I ^ p * ∑ r ∈ Finset.Ico 1 (m + 1), E p r ^ 4 := by
    have hreflect := sum_Ico_one_reflect (fun x => E p (2 * x - 1)) m
    have hsum1 : (∑ r ∈ Finset.Ico 1 (m + 1), E p (2 * r - 1))
        = ∑ r ∈ Finset.Ico 1 (m + 1), E p (2 * (m + 1 - r) - 1) := by
      exact hreflect.symm
    rw [hsum1]
    have hsum2 : (∑ r ∈ Finset.Ico 1 (m + 1), E p (2 * (m + 1 - r) - 1))
        = ∑ r ∈ Finset.Ico 1 (m + 1), E p (p - 2 * r) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [Finset.mem_Ico] at hr
      congr 1
      omega
    rw [hsum2]
    calc (∑ r ∈ Finset.Ico 1 (m + 1), E p (p - 2 * r))
        = ∑ r ∈ Finset.Ico 1 (m + 1), Complex.I ^ p * E p r ^ 4 := by
          refine Finset.sum_congr rfl fun r hr => ?_
          simp only [Finset.mem_Ico] at hr
          rw [E_sub_two_mul p r (by omega), gamma_pow_p_sq p]
      _ = Complex.I ^ p * ∑ r ∈ Finset.Ico 1 (m + 1), E p r ^ 4 := by
          rw [Finset.mul_sum]
  rw [hodd, heven]
  ring

lemma H_eq (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) :
    eta p * cyclicGaussSum p 1 1
      = eta p + (1 - Complex.I) * ∑ n ∈ Finset.Ico 1 p, E p n := by
  set S := ∑ r ∈ Finset.Ico 1 ((p - 1) / 2 + 1), E p r ^ 4
  calc eta p * cyclicGaussSum p 1 1
      = eta p * (1 + 2 * S) := by
        rw [cyclicGaussSum_eq_one_add_two_sum_E4 p hp2]
    _ = eta p + (2 * eta p) * S := by ring
    _ = eta p + ((1 - Complex.I) * (1 + Complex.I ^ p)) * S := by rw [two_eta p hp2]
    _ = eta p + (1 - Complex.I) * ((1 + Complex.I ^ p) * S) := by ring
    _ = eta p + (1 - Complex.I) * ∑ n ∈ Finset.Ico 1 p, E p n := by
        rw [sum_Ico_E_eq p hp2]

lemma H_sq (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) :
    (eta p * cyclicGaussSum p 1 1) ^ 2 = (p : ℂ) := by
  set s : ℂ := (-1 : ℂ) ^ ((p - 1) / 2)
  have hs2 : s ^ 2 = 1 := by
    dsimp [s]
    rw [sq, ← pow_add, show (p - 1) / 2 + (p - 1) / 2 = 2 * ((p - 1) / 2) by omega,
      pow_mul]
    norm_num
  rw [mul_pow, eta_sq p hp2, cyclicGaussSum_one_one_sq p hp2]
  change s * (s * (p : ℂ)) = (p : ℂ)
  calc s * (s * (p : ℂ)) = s ^ 2 * (p : ℂ) := by ring
    _ = (p : ℂ) := by rw [hs2, one_mul]

lemma H_star (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) :
    star (eta p * cyclicGaussSum p 1 1) = eta p * cyclicGaussSum p 1 1 := by
  rw [star_mul, star_eta p hp2, cyclicGaussSum_star_eq p hp2]
  set s : ℂ := (-1 : ℂ) ^ ((p - 1) / 2)
  have hs2 : s ^ 2 = 1 := by
    dsimp [s]
    rw [sq, ← pow_add, show (p - 1) / 2 + (p - 1) / 2 = 2 * ((p - 1) / 2) by omega,
      pow_mul]
    norm_num
  calc (s * cyclicGaussSum p 1 1) * (s * eta p)
      = s ^ 2 * (eta p * cyclicGaussSum p 1 1) := by ring
    _ = eta p * cyclicGaussSum p 1 1 := by rw [hs2, one_mul]

/-- `θ_n = π n² / (2p)`. -/
noncomputable def theta (p n : ℕ) : ℝ := Real.pi * (n : ℝ) ^ 2 / (2 * (p : ℝ))

/-- `φ_n = π n / (2p)`. -/
noncomputable def phi (p n : ℕ) : ℝ := Real.pi * (n : ℝ) / (2 * (p : ℝ))

lemma E_eq_exp_theta (p n : ℕ) [NeZero p] :
    E p n = Complex.exp ((theta p n : ℂ) * Complex.I) := by
  rw [E_eq_exp]
  rfl

lemma theta_nonneg (p n : ℕ) [NeZero p] : 0 ≤ theta p n := by
  unfold theta
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.pos_of_neZero p
  positivity

lemma theta_le_pi_div_two {p n : ℕ} [NeZero p] (hn : n ^ 2 ≤ p) :
    theta p n ≤ Real.pi / 2 := by
  unfold theta
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.pos_of_neZero p
  have hnR : ((n : ℝ) ^ 2) ≤ (p : ℝ) := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (p : ℝ))]
  nlinarith [Real.pi_pos]

lemma phi_nonneg (p n : ℕ) [NeZero p] : 0 ≤ phi p n := by
  unfold phi
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.pos_of_neZero p
  positivity

lemma phi_pos {p n : ℕ} [NeZero p] (hn : 0 < n) : 0 < phi p n := by
  unfold phi
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.pos_of_neZero p
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  positivity

lemma phi_le_pi_div_two {p n : ℕ} [NeZero p] (hn : n ≤ p) :
    phi p n ≤ Real.pi / 2 := by
  unfold phi
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.pos_of_neZero p
  have hnR : (n : ℝ) ≤ (p : ℝ) := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (p : ℝ))]
  nlinarith [Real.pi_pos]

lemma re_one_sub_I_mul_E (p n : ℕ) [NeZero p] :
    Complex.re ((1 - Complex.I) * E p n)
      = Real.cos (theta p n) + Real.sin (theta p n) := by
  rw [E_eq_exp_theta]
  simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

lemma H_re_eq (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) :
    Complex.re (eta p * cyclicGaussSum p 1 1)
      = Complex.re (eta p) + ∑ n ∈ Finset.Ico 1 p,
          (Real.cos (theta p n) + Real.sin (theta p n)) := by
  rw [H_eq p hp2, Complex.add_re, Complex.mul_re]
  have hre1 : (1 - Complex.I).re = 1 := by simp
  have him1 : (1 - Complex.I).im = -1 := by simp
  rw [hre1, him1]
  have hsum_re : (∑ n ∈ Finset.Ico 1 p, E p n).re
      = ∑ n ∈ Finset.Ico 1 p, Real.cos (theta p n) := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun n _ => by
      rw [E_eq_exp_theta]
      exact Complex.exp_ofReal_mul_I_re _
  have hsum_im : (∑ n ∈ Finset.Ico 1 p, E p n).im
      = ∑ n ∈ Finset.Ico 1 p, Real.sin (theta p n) := by
    rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun n _ => by
      rw [E_eq_exp_theta]
      exact Complex.exp_ofReal_mul_I_im _
  rw [hsum_re, hsum_im]
  have hcos1 : (1 : ℝ) * (∑ n ∈ Finset.Ico 1 p, Real.cos (theta p n))
      = ∑ n ∈ Finset.Ico 1 p, Real.cos (theta p n) := one_mul _
  have hsin1 : (-1 : ℝ) * (∑ n ∈ Finset.Ico 1 p, Real.sin (theta p n))
      = -(∑ n ∈ Finset.Ico 1 p, Real.sin (theta p n)) := neg_one_mul _
  rw [hcos1, hsin1, sub_neg_eq_add, ← Finset.sum_add_distrib]

lemma cos_add_sin_ge_one {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ Real.pi / 2) :
    1 ≤ Real.cos x + Real.sin x := by
  have hpi := Real.pi_pos
  have hsin : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith)
  have hcos : 0 ≤ Real.cos x :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hx
  have hsq : (Real.cos x + Real.sin x) ^ 2 = 1 + 2 * Real.sin x * Real.cos x := by
    nlinarith [Real.sin_sq_add_cos_sq x]
  by_contra hlt
  push_neg at hlt
  have hA0 : 0 ≤ Real.cos x + Real.sin x := add_nonneg hcos hsin
  have hA2 : (Real.cos x + Real.sin x) ^ 2 < 1 := by nlinarith
  nlinarith

lemma theta_le_pi_div_two_of_le_sqrt {p n : ℕ} [NeZero p]
    (hn : n ≤ Nat.sqrt p) : theta p n ≤ Real.pi / 2 := by
  apply theta_le_pi_div_two
  calc n ^ 2 ≤ (Nat.sqrt p) ^ 2 := Nat.pow_le_pow_left hn 2
    _ ≤ p := by
      have := Nat.sqrt_le p
      simpa [sq] using this

lemma sum_cos_sin_ge_card (p : ℕ) [NeZero p] (M : ℕ) (hM : ∀ n ≤ M, theta p n ≤ Real.pi / 2) :
    (M : ℝ) ≤ ∑ n ∈ Finset.Ico 1 (M + 1),
      (Real.cos (theta p n) + Real.sin (theta p n)) := by
  have hterm : ∀ n ∈ Finset.Ico 1 (M + 1),
      (1 : ℝ) ≤ Real.cos (theta p n) + Real.sin (theta p n) := by
    intro n hn
    simp only [Finset.mem_Ico] at hn
    exact cos_add_sin_ge_one (theta_nonneg p n) (hM n (by omega))
  calc (M : ℝ) = ∑ n ∈ Finset.Ico 1 (M + 1), (1 : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico]
        simp
    _ ≤ ∑ n ∈ Finset.Ico 1 (M + 1),
          (Real.cos (theta p n) + Real.sin (theta p n)) :=
        Finset.sum_le_sum hterm

/-- `A_n = exp(π i n(n+1)/(2p)) = exp(i (θ_n + φ_n))`. -/
noncomputable def EstA (p n : ℕ) : ℂ :=
  Complex.exp (((theta p n + phi p n : ℝ) : ℂ) * Complex.I)

/-- `β_n = csc(φ_n) = (sin φ_n)^{-1}`. -/
noncomputable def beta (p n : ℕ) : ℝ := (Real.sin (phi p n))⁻¹

noncomputable def B (p n : ℕ) : ℂ := (beta p n : ℂ)

lemma EstA_eq_E_mul_exp_phi (p n : ℕ) [NeZero p] :
    EstA p n = E p n * Complex.exp ((phi p n : ℂ) * Complex.I) := by
  unfold EstA
  rw [E_eq_exp_theta, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma EstA_pred_eq (p n : ℕ) [NeZero p] (hn : 1 ≤ n) :
    EstA p (n - 1) = E p n * Complex.exp (-((phi p n : ℂ) * Complex.I)) := by
  unfold EstA
  rw [E_eq_exp_theta, ← Complex.exp_add]
  congr 1
  have hnR : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn]
    norm_num
  unfold theta phi
  rw [hnR]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  push_cast
  field_simp
  ring

lemma EstA_sub_eq (p n : ℕ) [NeZero p] (hn : 1 ≤ n) :
    EstA p n - EstA p (n - 1)
      = E p n * (2 * Complex.I * (Real.sin (phi p n) : ℂ)) := by
  rw [EstA_eq_E_mul_exp_phi, EstA_pred_eq p n hn]
  have hdiff : Complex.exp ((phi p n : ℂ) * Complex.I)
      - Complex.exp (-((phi p n : ℂ) * Complex.I))
      = 2 * Complex.I * (Real.sin (phi p n) : ℂ) := by
    have hx : -((phi p n : ℂ) * Complex.I) = ((-(phi p n) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hx, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  calc E p n * Complex.exp ((phi p n : ℂ) * Complex.I)
        - E p n * Complex.exp (-((phi p n : ℂ) * Complex.I))
      = E p n * (Complex.exp ((phi p n : ℂ) * Complex.I)
          - Complex.exp (-((phi p n : ℂ) * Complex.I))) := by ring
    _ = E p n * (2 * Complex.I * (Real.sin (phi p n) : ℂ)) := by rw [hdiff]

lemma phi_pos' {p n : ℕ} [NeZero p] (hn : 0 < n) : 0 < phi p n := phi_pos hn

lemma sin_phi_pos {p n : ℕ} [NeZero p] (hn1 : 1 ≤ n) (hn2 : n ≤ p - 1) :
    0 < Real.sin (phi p n) := by
  have h0 : 0 < phi p n := phi_pos (by omega)
  have h1 : phi p n ≤ Real.pi / 2 := phi_le_pi_div_two (by omega)
  apply Real.sin_pos_of_pos_of_lt_pi h0
  linarith [Real.pi_pos]

lemma summation_identity (p n : ℕ) [NeZero p] (hn1 : 1 ≤ n) (hn2 : n ≤ p - 1) :
    (EstA p n - EstA p (n - 1)) * B p n = 2 * Complex.I * E p n := by
  rw [EstA_sub_eq p n hn1]
  unfold B beta
  rw [Complex.ofReal_inv]
  have hsin : (Real.sin (phi p n) : ℂ) ≠ 0 := by
    exact_mod_cast (sin_phi_pos hn1 hn2).ne'
  field_simp [hsin]

lemma phi_mono (p n : ℕ) [NeZero p] : phi p n ≤ phi p (n + 1) := by
  unfold phi
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.pos_of_neZero p
  have hn : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
  have hpi := Real.pi_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hn (le_of_lt hpi), hp]

lemma beta_nonneg {p n : ℕ} [NeZero p] (hn1 : 1 ≤ n) (hn2 : n ≤ p - 1) :
    0 ≤ beta p n := by
  unfold beta
  exact inv_nonneg.mpr (le_of_lt (sin_phi_pos hn1 hn2))

lemma beta_antitone {p n : ℕ} [NeZero p] (hn1 : 1 ≤ n) (hn2 : n + 1 ≤ p - 1) :
    beta p (n + 1) ≤ beta p n := by
  unfold beta
  have hposn : 0 < Real.sin (phi p n) := sin_phi_pos hn1 (by omega)
  have hposn1 : 0 < Real.sin (phi p (n + 1)) := sin_phi_pos (by omega) hn2
  have hle : Real.sin (phi p n) ≤ Real.sin (phi p (n + 1)) := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · have := phi_nonneg p n
      linarith [Real.pi_pos]
    · exact phi_le_pi_div_two (p := p) (n := n + 1) (by omega)
    · exact phi_mono p n
  simpa [one_div] using one_div_le_one_div_of_le hposn hle

lemma norm_EstA (p n : ℕ) [NeZero p] : ‖EstA p n‖ = 1 := by
  unfold EstA
  exact Complex.norm_exp_ofReal_mul_I _

lemma norm_B (p n : ℕ) (hβ : 0 ≤ beta p n) : ‖B p n‖ = beta p n := by
  unfold B
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβ]

lemma norm_B_sub (p n : ℕ) (hle : beta p (n + 1) ≤ beta p n) :
    ‖B p n - B p (n + 1)‖ = beta p n - beta p (n + 1) := by
  unfold B
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)]

lemma sum_Ico_by_parts_complex (a b : ℕ → ℂ) {L U : ℕ} (hL : 1 ≤ L) (hLU : L ≤ U) :
    (∑ n ∈ Finset.Ico L (U + 1), (a n - a (n - 1)) * b n)
      = a U * b U - a (L - 1) * b L
        + ∑ n ∈ Finset.Ico L U, a n * (b n - b (n + 1)) := by
  induction U, hLU using Nat.le_induction with
  | base =>
      have hI : Finset.Ico L (L + 1) = {L} := by
        rw [Nat.Ico_succ_singleton]
      rw [hI, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty]
      ring
  | succ U hLU ih =>
      rw [show U + 1 + 1 = (U + 1) + 1 by ring]
      rw [Finset.sum_Ico_succ_top (by omega : L ≤ U + 1)]
      rw [ih]
      rw [Finset.sum_Ico_succ_top hLU]
      simp only [Nat.add_sub_cancel, Nat.add_comm 1]
      ring

lemma sum_Ico_sub_succ (f : ℕ → ℝ) {L U : ℕ} (hLU : L ≤ U) :
    (∑ n ∈ Finset.Ico L U, (f n - f (n + 1))) = f L - f U := by
  rw [Finset.sum_Ico_eq_sum_range]
  have h := Finset.sum_range_sub' (fun k => f (L + k)) (U - L)
  have h' : (∑ k ∈ Finset.range (U - L), (f (L + k) - f (L + (k + 1))))
      = f (L + 0) - f (L + (U - L)) := h
  calc (∑ k ∈ Finset.range (U - L), (f (L + k) - f (L + k + 1)))
      = ∑ k ∈ Finset.range (U - L), (f (L + k) - f (L + (k + 1))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 2
    _ = f (L + 0) - f (L + (U - L)) := h'
    _ = f L - f U := by
        rw [Nat.add_sub_of_le hLU]
        simp

lemma sqrt_succ_le_pred (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Nat.sqrt p + 1 ≤ p - 1 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    omega
  by_contra h
  push_neg at h
  have hle : p ≤ Nat.sqrt p + 1 := by omega
  have hM2nat : Nat.sqrt p ^ 2 ≤ p := by
    simpa [sq] using Nat.sqrt_le p
  have hM2 : ((Nat.sqrt p : ℕ) : ℝ) ^ 2 ≤ (p : ℝ) := by
    exact_mod_cast hM2nat
  have hge : (p : ℝ) ≤ (Nat.sqrt p : ℝ) + 1 := by exact_mod_cast hle
  have hp3R : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hM0 : (0 : ℝ) ≤ Nat.sqrt p := by positivity
  nlinarith

lemma beta_sqrt_lt (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) :
    beta p (Nat.sqrt p + 1) < Real.sqrt (p : ℝ) := by
  set M := Nat.sqrt p with hM
  have hLle : M + 1 ≤ p := by
    have := sqrt_succ_le_pred p hp2
    omega
  have hphi0 : 0 ≤ phi p (M + 1) := phi_nonneg p (M + 1)
  have hphi_le : phi p (M + 1) ≤ Real.pi / 2 := phi_le_pi_div_two hLle
  have hsin_lower : ((M + 1 : ℕ) : ℝ) / (p : ℝ) ≤ Real.sin (phi p (M + 1)) := by
    have h := Real.mul_le_sin hphi0 hphi_le
    have heq : (2 / Real.pi) * phi p (M + 1) = ((M + 1 : ℕ) : ℝ) / (p : ℝ) := by
      unfold phi
      have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
      have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
      field_simp
    rwa [heq] at h
  have hL_gt_sqrt : Real.sqrt (p : ℝ) < ((M + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_lt' (by positivity : (0 : ℝ) < ((M + 1 : ℕ) : ℝ))]
    have h := Nat.lt_succ_sqrt p
    have hnat : p < (M + 1) ^ 2 := by
      simpa [M, sq] using h
    exact_mod_cast hnat
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_neZero p
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsin_gt : 1 / Real.sqrt (p : ℝ) < Real.sin (phi p (M + 1)) := by
    have h1 : Real.sqrt (p : ℝ) / (p : ℝ) = 1 / Real.sqrt (p : ℝ) := by
      have hs : Real.sqrt (p : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
      field_simp
      rw [Real.sq_sqrt (le_of_lt hp_pos)]
    have h2 : Real.sqrt (p : ℝ) / (p : ℝ) < ((M + 1 : ℕ) : ℝ) / (p : ℝ) :=
      div_lt_div_of_pos_right hL_gt_sqrt hp_pos
    linarith
  have hsin_pos : 0 < Real.sin (phi p (M + 1)) :=
    lt_trans (by positivity : (0 : ℝ) < 1 / Real.sqrt (p : ℝ)) hsin_gt
  unfold beta
  rw [inv_eq_one_div, div_lt_iff₀ hsin_pos]
  have := mul_lt_mul_of_pos_left hsin_gt hsqrt_pos
  have hsimp : Real.sqrt (p : ℝ) * (1 / Real.sqrt (p : ℝ)) = 1 := by
    have hs : Real.sqrt (p : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
    field_simp
  linarith

lemma sum_E_tail_bound (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) :
    ‖∑ n ∈ Finset.Ico (Nat.sqrt p + 1) p, E p n‖ ≤ beta p (Nat.sqrt p + 1) := by
  set M := Nat.sqrt p with hM
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hL1 : 1 ≤ M + 1 := by omega
  have hLU : M + 1 ≤ p - 1 := sqrt_succ_le_pred p hp2
  set T : ℂ := ∑ n ∈ Finset.Ico (M + 1) p, E p n with hTdef
  have hp_eq : p = (p - 1) + 1 := by omega
  have hI : Finset.Ico (M + 1) p = Finset.Ico (M + 1) ((p - 1) + 1) :=
    congrArg (fun x => Finset.Ico (M + 1) x) hp_eq
  have hsum : (2 * Complex.I) * T
      = ∑ n ∈ Finset.Ico (M + 1) ((p - 1) + 1), (EstA p n - EstA p (n - 1)) * B p n := by
    rw [hTdef, hI]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [Finset.mem_Ico] at hn
    exact (summation_identity p n (by omega) (by omega)).symm
  have hbp := sum_Ico_by_parts_complex (EstA p) (B p) (L := M + 1) (U := p - 1) hL1 hLU
  have hbp' : (∑ n ∈ Finset.Ico (M + 1) ((p - 1) + 1),
        (EstA p n - EstA p (n - 1)) * B p n)
      = EstA p (p - 1) * B p (p - 1) - EstA p M * B p (M + 1)
        + ∑ n ∈ Finset.Ico (M + 1) (p - 1), EstA p n * (B p n - B p (n + 1)) := by
    simpa using hbp
  have hnorm_eq : 2 * ‖T‖
      = ‖EstA p (p - 1) * B p (p - 1) - EstA p M * B p (M + 1)
          + ∑ n ∈ Finset.Ico (M + 1) (p - 1), EstA p n * (B p n - B p (n + 1))‖ := by
    have h2I : ‖(2 : ℂ) * Complex.I‖ = 2 := by
      rw [Complex.norm_mul]
      norm_num [Complex.norm_I]
    calc 2 * ‖T‖ = ‖(2 * Complex.I) * T‖ := by
          rw [Complex.norm_mul, h2I]
      _ = ‖EstA p (p - 1) * B p (p - 1) - EstA p M * B p (M + 1)
          + ∑ n ∈ Finset.Ico (M + 1) (p - 1), EstA p n * (B p n - B p (n + 1))‖ := by
          rw [hsum, hbp']
  have hterm1 : ‖EstA p (p - 1) * B p (p - 1)‖ = beta p (p - 1) := by
    rw [Complex.norm_mul, norm_EstA, one_mul]
    exact norm_B p (p - 1) (beta_nonneg (p := p) (n := p - 1) (by omega) (by omega))
  have hterm2 : ‖EstA p M * B p (M + 1)‖ = beta p (M + 1) := by
    rw [Complex.norm_mul, norm_EstA, one_mul]
    exact norm_B p (M + 1) (beta_nonneg (p := p) (n := M + 1) hL1 hLU)
  have hsum_term : ‖∑ n ∈ Finset.Ico (M + 1) (p - 1),
        EstA p n * (B p n - B p (n + 1))‖
      ≤ ∑ n ∈ Finset.Ico (M + 1) (p - 1), (beta p n - beta p (n + 1)) := by
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun n hn => ?_
    simp only [Finset.mem_Ico] at hn
    rw [Complex.norm_mul, norm_EstA, one_mul]
    rw [norm_B_sub (p := p) (n := n) (beta_antitone (p := p) (n := n) (by omega) (by omega))]
  have hfinal : 2 * ‖T‖ ≤ 2 * beta p (M + 1) := by
    calc 2 * ‖T‖
        = ‖EstA p (p - 1) * B p (p - 1) - EstA p M * B p (M + 1)
            + ∑ n ∈ Finset.Ico (M + 1) (p - 1), EstA p n * (B p n - B p (n + 1))‖ := hnorm_eq
      _ ≤ ‖EstA p (p - 1) * B p (p - 1)‖ + ‖EstA p M * B p (M + 1)‖
            + ‖∑ n ∈ Finset.Ico (M + 1) (p - 1), EstA p n * (B p n - B p (n + 1))‖ := by
          have h1 := norm_add_le (EstA p (p - 1) * B p (p - 1) - EstA p M * B p (M + 1))
            (∑ n ∈ Finset.Ico (M + 1) (p - 1), EstA p n * (B p n - B p (n + 1)))
          have h2 := norm_sub_le (EstA p (p - 1) * B p (p - 1)) (EstA p M * B p (M + 1))
          linarith
      _ = beta p (p - 1) + beta p (M + 1)
            + ‖∑ n ∈ Finset.Ico (M + 1) (p - 1), EstA p n * (B p n - B p (n + 1))‖ := by
          rw [hterm1, hterm2]
      _ ≤ beta p (p - 1) + beta p (M + 1)
            + ∑ n ∈ Finset.Ico (M + 1) (p - 1), (beta p n - beta p (n + 1)) := by
          gcongr
      _ = 2 * beta p (M + 1) := by
          rw [sum_Ico_sub_succ (fun n => beta p n) hLU]
          ring
  have hbeta_nonneg : 0 ≤ beta p (M + 1) := beta_nonneg (p := p) (n := M + 1) hL1 hLU
  have : ‖T‖ ≤ beta p (M + 1) := by linarith
  simpa [T, M] using this

lemma two_sub_sqrt2_mul_sqrt_gt_one {p : ℕ} (hp3 : 3 ≤ p) :
    1 < (2 - Real.sqrt 2) * Real.sqrt (p : ℝ) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hx : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (le_of_lt hp_pos)
  have hy : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hy0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hp3R : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hy_lt : Real.sqrt 2 < 17 / 12 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 17 / 12)]
    norm_num
  have h6pos : 0 < 6 - 4 * Real.sqrt 2 := by nlinarith
  have hsq : ((2 - Real.sqrt 2) * Real.sqrt (p : ℝ)) ^ 2
      = (6 - 4 * Real.sqrt 2) * (p : ℝ) := by
    have h1 : (2 - Real.sqrt 2) ^ 2 = 6 - 4 * Real.sqrt 2 := by nlinarith
    rw [mul_pow, h1, hx]
  have hgt1 : 1 < (6 - 4 * Real.sqrt 2) * 3 := by nlinarith
  have hle : (6 - 4 * Real.sqrt 2) * 3 ≤ (6 - 4 * Real.sqrt 2) * (p : ℝ) :=
    mul_le_mul_of_nonneg_left hp3R (le_of_lt h6pos)
  have hsq_gt : 1 < ((2 - Real.sqrt 2) * Real.sqrt (p : ℝ)) ^ 2 := by
    rw [hsq]
    linarith
  have hpos : 0 < (2 - Real.sqrt 2) * Real.sqrt (p : ℝ) := by
    have hpos2 : 0 < 2 - Real.sqrt 2 := by nlinarith
    exact mul_pos hpos2 (Real.sqrt_pos.mpr hp_pos)
  by_contra h
  push_neg at h
  have : ((2 - Real.sqrt 2) * Real.sqrt (p : ℝ)) * ((2 - Real.sqrt 2) * Real.sqrt (p : ℝ))
      ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left h hpos.le]
  nlinarith

lemma sqrt_floor_sub_sqrt_two_mul_gt (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    -Real.sqrt (p : ℝ) < (Nat.sqrt p : ℝ) - Real.sqrt (2 * (p : ℝ)) := by
  set M := Nat.sqrt p
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hL_gt : Real.sqrt (p : ℝ) < (M : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity : (0 : ℝ) < (M : ℝ) + 1)]
    have h := Nat.lt_succ_sqrt p
    have hnat : p < (M + 1) ^ 2 := by simpa [M, sq] using h
    exact_mod_cast hnat
  have htwo := two_sub_sqrt2_mul_sqrt_gt_one hp3
  have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (p : ℝ))
  have hsqrt2 : Real.sqrt 2 * Real.sqrt (p : ℝ) = Real.sqrt (2 * (p : ℝ)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hineq : (Real.sqrt 2 - 1) * Real.sqrt (p : ℝ) < (M : ℝ) := by
    have heq : (Real.sqrt 2 - 1) * Real.sqrt (p : ℝ)
        = Real.sqrt (p : ℝ) - (2 - Real.sqrt 2) * Real.sqrt (p : ℝ) := by ring
    rw [heq]
    linarith
  rw [← hsqrt2]
  linarith

lemma re_eta_nonneg (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : 0 ≤ Complex.re (eta p) := by
  rcases prime_mod_four p hp2 with h | h <;> simp [eta, h]

lemma norm_one_sub_I : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  congr 1
  simp [Complex.sub_re, Complex.sub_im]
  norm_num

lemma H_re_gt_neg_sqrt (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) :
    -Real.sqrt (p : ℝ) < Complex.re (eta p * cyclicGaussSum p 1 1) := by
  set M := Nat.sqrt p with hM
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hMp : M + 1 ≤ p := by
    have := sqrt_succ_le_pred p hp2
    omega
  set term : ℕ → ℝ := fun n => Real.cos (theta p n) + Real.sin (theta p n) with hterm
  have hsplit : (∑ n ∈ Finset.Ico 1 p, term n)
      = (∑ n ∈ Finset.Ico 1 (M + 1), term n) + ∑ n ∈ Finset.Ico (M + 1) p, term n := by
    exact (Finset.sum_Ico_consecutive term (by omega) hMp).symm
  have hfirst : (M : ℝ) ≤ ∑ n ∈ Finset.Ico 1 (M + 1), term n := by
    refine sum_cos_sin_ge_card p M ?_
    intro n hn
    exact theta_le_pi_div_two_of_le_sqrt (p := p) (by simpa [M] using hn)
  set T : ℂ := ∑ n ∈ Finset.Ico (M + 1) p, E p n with hTdef
  have htail_eq : Complex.re ((1 - Complex.I) * T)
      = ∑ n ∈ Finset.Ico (M + 1) p, term n := by
    rw [hTdef, Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun n _ => re_one_sub_I_mul_E p n
  have hT_lt : ‖T‖ < Real.sqrt (p : ℝ) := by
    exact lt_of_le_of_lt (sum_E_tail_bound p hp2) (beta_sqrt_lt p hp2)
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_neZero p
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have htail_lower : -Real.sqrt (2 * (p : ℝ)) < Complex.re ((1 - Complex.I) * T) := by
    have habs := Complex.abs_re_le_norm ((1 - Complex.I) * T)
    have hre_ge : -‖(1 - Complex.I) * T‖ ≤ Complex.re ((1 - Complex.I) * T) := by
      have := neg_abs_le (Complex.re ((1 - Complex.I) * T))
      linarith
    have hnorm : ‖(1 - Complex.I) * T‖ = Real.sqrt 2 * ‖T‖ := by
      rw [Complex.norm_mul, norm_one_sub_I]
    have hstrict : Real.sqrt 2 * ‖T‖ < Real.sqrt 2 * Real.sqrt (p : ℝ) :=
      mul_lt_mul_of_pos_left hT_lt hsqrt2_pos
    have hsqrt2p : Real.sqrt 2 * Real.sqrt (p : ℝ) = Real.sqrt (2 * (p : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hHre := H_re_eq p hp2
  have hre_eta := re_eta_nonneg p hp2
  have hfinal1 : (M : ℝ) - Real.sqrt (2 * (p : ℝ))
      < Complex.re (eta p * cyclicGaussSum p 1 1) := by
    rw [hHre, hsplit]
    have := htail_eq
    linarith
  have hfinal2 := sqrt_floor_sub_sqrt_two_mul_gt p hp2
  have : (M : ℝ) = (Nat.sqrt p : ℝ) := by simp [M]
  linarith

lemma H_eq_sqrt (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) :
    eta p * cyclicGaussSum p 1 1 = (Real.sqrt (p : ℝ) : ℂ) := by
  set H : ℂ := eta p * cyclicGaussSum p 1 1 with hH
  have hsq : H ^ 2 = (Real.sqrt (p : ℝ) : ℂ) ^ 2 := by
    rw [hH, H_sq p hp2, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ p)]
    norm_num
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · simpa [hH] using h
  · exfalso
    have hre : Complex.re H = -Real.sqrt (p : ℝ) := by
      rw [h]
      simp
    have hgt := H_re_gt_neg_sqrt p hp2
    have hgt' : -Real.sqrt (p : ℝ) < Complex.re H := by simpa [hH] using hgt
    linarith

lemma cyclicGaussSum_one_eq_gaussEps_mul_sqrt (p : ℕ) [Fact p.Prime] [NeZero p]
    (hp2 : p ≠ 2) :
    cyclicGaussSum p 1 1 = gaussEps p * (Real.sqrt (p : ℝ) : ℂ) := by
  have hH := H_eq_sqrt p hp2
  rcases prime_mod_four p hp2 with h | h
  · have heta : eta p = 1 := by simp [eta, h]
    have heps : gaussEps p = 1 := by simp [gaussEps, h]
    rw [heps, one_mul]
    simpa [heta] using hH
  · have heta : eta p = -Complex.I := by
      simp [eta, if_neg (by omega : p % 4 ≠ 1)]
    have heps : gaussEps p = Complex.I := by
      simp [gaussEps, if_neg (by omega : p % 4 ≠ 1)]
    rw [heps]
    have hmul := congrArg (fun z : ℂ => Complex.I * z) hH
    rw [heta] at hmul
    have hleft : Complex.I * (-Complex.I * cyclicGaussSum p 1 1)
        = cyclicGaussSum p 1 1 := by
      rw [← mul_assoc, mul_neg]
      have hII : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
      rw [hII]
      ring
    rwa [hleft] at hmul

theorem cyclicGaussSum_one_eq_sqrt (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2)
    (h1 : p % 4 = 1) :
    cyclicGaussSum p 1 1 = (Real.sqrt (p : ℝ) : ℂ) := by
  rw [cyclicGaussSum_one_eq_gaussEps_mul_sqrt p hp2]
  simp [gaussEps, h1]

theorem cyclicGaussSum_one_eq_I_sqrt (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2)
    (h3 : p % 4 = 3) :
    cyclicGaussSum p 1 1 = Complex.I * (Real.sqrt (p : ℝ) : ℂ) := by
  rw [cyclicGaussSum_one_eq_gaussEps_mul_sqrt p hp2]
  have : p % 4 ≠ 1 := by omega
  simp [gaussEps, this]

/-- The `τ`-value of an odd cyclic block: `τ = (u/p) · ε_p`, with `ε_p = 1` when `p ≡ 1 (mod 4)`
and `ε_p = i` when `p ≡ 3 (mod 4)` (unconditional). -/
lemma tau_cyclicForm_odd (p m : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) (u : ℤ)
    (hu : (u : ZMod p) ≠ 0) :
    tau (cyclicForm p (2 * m + 1) u) = ((legendreSym p u : ℤ) : ℂ) * gaussEps p := by
  rw [tau_cyclicForm_eq, cyclicGaussSum_odd p m hp2 u hu, cyclicGaussSum_one p hp2 u hu,
    cyclicGaussSum_one_eq_gaussEps_mul_sqrt p hp2]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  have hsqrt : Real.sqrt ((p ^ (2 * m + 1) : ℕ) : ℝ) = (p : ℝ) ^ m * Real.sqrt (p : ℝ) := by
    have h : ((p ^ (2 * m + 1) : ℕ) : ℝ) = ((p : ℝ) ^ m) ^ 2 * p := by
      push_cast
      rw [← pow_mul]
      congr 1
      ring
    rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  push_cast
  have hpC : (p : ℂ) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast (NeZero.ne p))
  have hsp : (Real.sqrt (p : ℝ) : ℂ) ≠ 0 := by
    simp [hp0]
  field_simp

lemma zeta8_pow_four : zeta8 ^ 4 = -1 := by
  rw [zeta8_pow_eq_exp]
  have h : ((4 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 8) = Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_mul_I]

lemma zeta8_pow_six : zeta8 ^ 6 = -Complex.I := by
  have h : zeta8 ^ 6 = zeta8 ^ 4 * zeta8 ^ 2 := by ring
  rw [h, zeta8_pow_four, zeta8_sq]
  ring

/-- The Gauss-sum phase of the even cyclic blocks: `c(O(p,2m,u)) = 0`. -/
lemma hasPhase_cyclicForm_even (p m : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) (u : ℤ)
    (hu : (u : ZMod p) ≠ 0) :
    HasPhase (cyclicForm p (2 * m) u) 0 := by
  rw [HasPhase, ZMod.val_zero, pow_zero]
  exact tau_cyclicForm_even p m hp2 u hu

/-- The Gauss-sum phase of the odd cyclic blocks for `p ≡ 3 (mod 4)`: `c(O(p,2m+1,u)) = 2(u/p)`. -/
lemma hasPhase_cyclicForm_odd_p3 (p m : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) (u : ℤ)
    (hu : (u : ZMod p) ≠ 0) (h3 : p % 4 = 3) :
    HasPhase (cyclicForm p (2 * m + 1) u) (2 * (legendreSym p u : ZMod 8)) := by
  rw [HasPhase, tau_cyclicForm_odd p m hp2 u hu]
  have heps : gaussEps p = Complex.I := by rw [gaussEps, if_neg (by omega)]
  rw [heps]
  rcases legendreSym.eq_one_or_neg_one (p := p) (a := u) hu with h | h
  · rw [h]
    rw [show (2 * ((1 : ℤ) : ZMod 8)) = (2 : ZMod 8) by push_cast; ring]
    rw [show (2 : ZMod 8).val = 2 by decide, zeta8_sq]
    simp
  · rw [h]
    rw [show (2 * ((-1 : ℤ) : ZMod 8)) = (-2 : ZMod 8) by push_cast; ring]
    rw [show (-2 : ZMod 8).val = 6 by decide, zeta8_pow_six]
    simp

/-- The Gauss-sum phase of the odd cyclic blocks for `p ≡ 1 (mod 4)`, `(u/p) = 1`: it is `0`. -/
lemma hasPhase_cyclicForm_odd_p1_pos (p m : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) (u : ℤ)
    (hu : (u : ZMod p) ≠ 0) (h1 : p % 4 = 1) (hleg : legendreSym p u = 1) :
    HasPhase (cyclicForm p (2 * m + 1) u) 0 := by
  rw [HasPhase, tau_cyclicForm_odd p m hp2 u hu]
  have heps : gaussEps p = 1 := by rw [gaussEps, if_pos h1]
  rw [heps, hleg]
  simp

/-- The Gauss-sum phase of the odd cyclic blocks for `p ≡ 1 (mod 4)`, `(u/p) = -1`: it is `4`. -/
lemma hasPhase_cyclicForm_odd_p1_neg (p m : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) (u : ℤ)
    (hu : (u : ZMod p) ≠ 0) (h1 : p % 4 = 1) (hleg : legendreSym p u = -1) :
    HasPhase (cyclicForm p (2 * m + 1) u) 4 := by
  rw [HasPhase, tau_cyclicForm_odd p m hp2 u hu]
  have heps : gaussEps p = 1 := by rw [gaussEps, if_pos h1]
  rw [heps, hleg]
  rw [show (4 : ZMod 8).val = 4 by decide, zeta8_pow_four]
  norm_num

/-- Squared modulus of the odd cyclic `τ`-value (unconditional): `τ² = (-1)^((p-1)/2)`. -/
lemma tau_cyclicForm_odd_sq (p m : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) (u : ℤ)
    (hu : (u : ZMod p) ≠ 0) :
    tau (cyclicForm p (2 * m + 1) u) ^ 2 = (-1 : ℂ) ^ ((p - 1) / 2) := by
  rw [tau_cyclicForm_eq, cyclicGaussSum_odd p m hp2 u hu, cyclicGaussSum_one p hp2 u hu]
  have hL2 : ((legendreSym p u : ℤ) : ℂ) ^ 2 = 1 := by
    rcases legendreSym.eq_one_or_neg_one (p := p) (a := u) hu with h | h <;> simp [h]
  have hG2 := cyclicGaussSum_one_one_sq p hp2
  have hsqrt : Real.sqrt ((p ^ (2 * m + 1) : ℕ) : ℝ) = (p : ℝ) ^ m * Real.sqrt (p : ℝ) := by
    have h : ((p ^ (2 * m + 1) : ℕ) : ℝ) = ((p : ℝ) ^ m) ^ 2 * p := by
      push_cast
      rw [← pow_mul]
      congr 1
      ring
    rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  have hpC : (p : ℂ) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast (NeZero.ne p))
  have hsp : (Real.sqrt (p : ℝ) : ℂ) ≠ 0 := by
    simp [show (p : ℝ) ≠ 0 by exact_mod_cast (NeZero.ne p)]
  have hsq : ((Real.sqrt (p : ℝ) : ℂ)) ^ 2 = (p : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ p)
  have hpC' : (p : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  rw [div_pow, mul_pow, mul_pow, hL2, one_mul, hG2]
  push_cast
  rw [mul_pow, hsq]
  field_simp


end CyclicGaussSum

end WP3b

end WP2

end GaussSum

end PaperA

/-! ## Axiom audit -/

#print axioms PaperA.gaussSum_orth
#print axioms PaperA.tau_orth
#print axioms PaperA.isQuadraticForm_orth
#print axioms PaperA.isNonDegenerate_orth
#print axioms PaperA.sum_cexp_addHom_eq_zero
#print axioms PaperA.gaussSum_mul_star
#print axioms PaperA.tau_mul_star
#print axioms PaperA.tau_ne_zero
#print axioms PaperA.norm_tau
#print axioms PaperA.zeta8_pow_eight
#print axioms PaperA.zeta8_pow_inj
#print axioms PaperA.hasPhase_unique
#print axioms PaperA.hasPhase_orth
#print axioms PaperA.hasPhase_neg
#print axioms PaperA.gaussSum_congr
#print axioms PaperA.tau_congr
#print axioms PaperA.hasPhase_congr
#print axioms PaperA.hasPhase_exists_orth
#print axioms PaperA.tau_pow_eight_orth
#print axioms PaperA.polar_primaryComponent_eq_zero
#print axioms PaperA.tau_isCompl_mul
#print axioms PaperA.isQuadraticForm_primaryComponent
#print axioms PaperA.QZ.coe_eq_iff
#print axioms PaperA.QZ.coe_div_eq_iff
#print axioms PaperA.polar_cyclicForm
#print axioms PaperA.isQuadraticForm_cyclicForm
#print axioms PaperA.exists_crt_idem
#print axioms PaperA.sup_primaryComponent_kerSmul
#print axioms PaperA.disjoint_primaryComponent_kerSmul
#print axioms PaperA.polar_eq_zero_of_primaryComponent_kerSmul
#print axioms PaperA.isNonDegenerate_cyclicForm
#print axioms PaperA.cyclicGaussSum_recurrence
#print axioms PaperA.cyclicGaussSum_one_one_sq
#print axioms PaperA.cyclicGaussSum_one
#print axioms PaperA.cyclicGaussSum_even
#print axioms PaperA.cyclicGaussSum_odd
#print axioms PaperA.gaussSum_cyclicForm_even
#print axioms PaperA.gaussSum_cyclicForm_odd
#print axioms PaperA.gaussSum_cyclicForm_one
#print axioms PaperA.gaussSum_cyclicForm_one_sq
#print axioms PaperA.gaussEps_sq
#print axioms PaperA.zeta8_sq
#print axioms PaperA.tau_cyclicForm_even
#print axioms PaperA.tau_cyclicForm_odd
#print axioms PaperA.tau_cyclicForm_odd_sq
#print axioms PaperA.hasPhase_cyclicForm_even
#print axioms PaperA.hasPhase_cyclicForm_odd_p3
#print axioms PaperA.hasPhase_cyclicForm_odd_p1_pos
#print axioms PaperA.hasPhase_cyclicForm_odd_p1_neg
#print axioms PaperA.cyclicGaussSum_one_eq_gaussEps_mul_sqrt
#print axioms PaperA.cyclicGaussSum_one_eq_sqrt
#print axioms PaperA.cyclicGaussSum_one_eq_I_sqrt

/-! ## WP2 assembly: strong induction on `|A|` -/

namespace PaperA

section WP2Assembly

universe u

/-- Restriction of a quadratic form to an additive subgroup. -/
lemma isQuadraticForm_restrict {A : Type*} [AddCommGroup A] {q : A → QZ}
    (hq : IsQuadraticForm q) (S : AddSubgroup A) :
    IsQuadraticForm (fun x : S => q x.1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hq.map_zero
  · intro x
    exact hq.map_neg x.1
  · intro x y z
    exact hq.polar_add_left x.1 y.1 z.1
  · intro x y z
    exact hq.polar_add_right x.1 y.1 z.1

/-- Non-degeneracy of the restriction to the first factor of a polar-orthogonal
complementary decomposition. -/
lemma isNonDegenerate_restrict_left {A : Type*} [AddCommGroup A] {q : A → QZ}
    (hq : IsQuadraticForm q) (hnd : IsNonDegenerate q)
    {S T : AddSubgroup A} (hsup : S ⊔ T = ⊤)
    (horth : ∀ x ∈ S, ∀ y ∈ T, polar q x y = 0) :
    IsNonDegenerate (fun x : S => q x.1) := by
  intro x hx
  apply Subtype.ext
  apply hnd x.1
  intro a
  have ha : a ∈ S ⊔ T := by rw [hsup]; trivial
  obtain ⟨s, hs, t, ht, rfl⟩ := AddSubgroup.mem_sup.mp ha
  rw [hq.polar_add_right]
  have h1 : polar q x.1 s = 0 := hx ⟨s, hs⟩
  have h2 : polar q x.1 t = 0 := horth x.1 x.2 t ht
  rw [h1, h2, add_zero]

/-- Non-degeneracy of the restriction to the second factor of a polar-orthogonal
complementary decomposition. -/
lemma isNonDegenerate_restrict_right {A : Type*} [AddCommGroup A] {q : A → QZ}
    (hq : IsQuadraticForm q) (hnd : IsNonDegenerate q)
    {S T : AddSubgroup A} (hsup : S ⊔ T = ⊤)
    (horth : ∀ x ∈ S, ∀ y ∈ T, polar q x y = 0) :
    IsNonDegenerate (fun y : T => q y.1) := by
  intro y hy
  apply Subtype.ext
  apply hnd y.1
  intro a
  have ha : a ∈ S ⊔ T := by rw [hsup]; trivial
  obtain ⟨s, hs, t, ht, rfl⟩ := AddSubgroup.mem_sup.mp ha
  rw [hq.polar_add_right]
  have h1 : polar q y.1 s = 0 := by
    rw [hq.polar_symm]
    exact horth s hs y.1 y.2
  have h2 : polar q y.1 t = 0 := hy ⟨t, ht⟩
  rw [h1, h2, add_zero]

/-- The canonical additive equivalence `S × T ≃+ A`, `(x, y) ↦ x + y`, attached to a
complementary pair of subgroups `S ⊔ T = ⊤`, `Disjoint S T`. -/
noncomputable def complAddEquiv {A : Type*} [AddCommGroup A] (S T : AddSubgroup A)
    (hsup : S ⊔ T = ⊤) (hdisj : Disjoint S T) : S × T ≃+ A := by
  classical
  let φ : S × T →+ A :=
    { toFun := fun p => p.1.1 + p.2.1
      map_zero' := by simp
      map_add' := by
        intro p p'
        change p.1.1 + p'.1.1 + (p.2.1 + p'.2.1)
          = (p.1.1 + p.2.1) + (p'.1.1 + p'.2.1)
        abel }
  have hφ_inj : Function.Injective φ := by
    intro p p' hp
    change p.1.1 + p.2.1 = p'.1.1 + p'.2.1 at hp
    have hmem : p.1.1 - p'.1.1 ∈ S := S.sub_mem p.1.2 p'.1.2
    have hmem' : p.1.1 - p'.1.1 ∈ T := by
      have hrw : p.1.1 - p'.1.1 = p'.2.1 - p.2.1 := by
        have h' := congrArg (fun t => t - p'.1.1 - p.2.1) hp
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h'
      rw [hrw]
      exact T.sub_mem p'.2.2 p.2.2
    have hzero : p.1.1 - p'.1.1 = 0 := by
      have h := (disjoint_iff_inf_le.mp hdisj) (AddSubgroup.mem_inf.mpr ⟨hmem, hmem'⟩)
      exact AddSubgroup.mem_bot.mp h
    have h1 : p.1 = p'.1 := by
      apply Subtype.ext
      exact sub_eq_zero.mp hzero
    have h2 : p.2 = p'.2 := by
      apply Subtype.ext
      have h := hp
      rw [h1] at h
      exact add_left_cancel h
    exact Prod.ext h1 h2
  have hφ_surj : Function.Surjective φ := by
    intro a
    have ha : a ∈ S ⊔ T := by rw [hsup]; trivial
    obtain ⟨x, hx, y, hy, hxy⟩ := AddSubgroup.mem_sup.mp ha
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), hxy⟩
  exact AddEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩

/-- Phase gluing for a complementary polar-orthogonal decomposition: if both restrictions
have a phase, so does `q`. -/
lemma hasPhase_exists_of_compl {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (S T : AddSubgroup A) [Fintype S] [Fintype T]
    (hq : IsQuadraticForm q) (hsup : S ⊔ T = ⊤) (hdisj : Disjoint S T)
    (horth : ∀ x ∈ S, ∀ y ∈ T, polar q x y = 0)
    (hS : ∃ c : ZMod 8, HasPhase (fun x : S => q x.1) c)
    (hT : ∃ c : ZMod 8, HasPhase (fun y : T => q y.1) c) :
    ∃ c : ZMod 8, HasPhase q c := by
  obtain ⟨cS, hcS⟩ := hS
  obtain ⟨cT, hcT⟩ := hT
  let e := complAddEquiv S T hsup hdisj
  refine ⟨cS + cT, ?_⟩
  refine hasPhase_congr e ?_ (hasPhase_orth hcS hcT)
  intro p
  change q (p.1.1 + p.2.1) = q p.1.1 + q p.2.1
  rw [hq.quad_add, horth p.1.1 p.1.2 p.2.1 p.2.2, add_zero]

/-- WP2 assembly: if every finite metric group whose underlying group is a `p`-group
(for every prime `p`) has a Gauss-sum phase, then so does every finite metric group. -/
theorem hasPhase_exists_of_primary
    (hprim : ∀ (p : ℕ), p.Prime → ∀ (B : Type u) [AddCommGroup B] [Fintype B]
      (r : B → QZ), IsFiniteMetricGroup r → (∀ x : B, ∃ k : ℕ, p ^ k • x = 0) →
        ∃ c : ZMod 8, HasPhase r c)
    {A : Type u} [AddCommGroup A] [Fintype A] {q : A → QZ} (hq : IsFiniteMetricGroup q) :
    ∃ c : ZMod 8, HasPhase q c := by
  classical
  suffices h : ∀ N : ℕ, ∀ (A : Type u) [AddCommGroup A] [Fintype A] (q : A → QZ),
      Fintype.card A = N → IsFiniteMetricGroup q → ∃ c : ZMod 8, HasPhase q c from
    h (Fintype.card A) A q rfl hq
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro A _ _ q hcard hq
    by_cases hN1 : N = 1
    · -- trivial group
      have hcard1 : Fintype.card A = 1 := hcard.trans hN1
      refine ⟨0, ?_⟩
      rw [HasPhase, ZMod.val_zero, pow_zero]
      have hsub : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard1)
      have hsum : gaussSum q = 1 := by
        unfold gaussSum
        rw [Fintype.sum_eq_single (0 : A)]
        · simp [hq.1.map_zero]
        · intro x hx
          exact absurd (hsub.elim x 0) hx
      unfold tau
      rw [hsum, hcard1]
      simp
    · -- inductive step
      have hN0 : N ≠ 0 := by
        rw [← hcard]
        exact Fintype.card_ne_zero
      obtain ⟨p, hp, hpdvdN⟩ := Nat.exists_prime_and_dvd hN1
      have hpdvd : p ∣ Fintype.card A := by rwa [hcard]
      set k : ℕ := N.factorization p with hk_def
      set m : ℕ := N / p ^ k with hm_def
      have hpk_mul : p ^ k * m = N := by
        rw [hk_def, hm_def]
        exact Nat.ordProj_mul_ordCompl_eq_self N p
      have hcop_pm : Nat.Coprime p m := by
        rw [hm_def, hk_def]
        exact Nat.coprime_ordCompl hp hN0
      have hcop : Nat.Coprime (p ^ k) m := hcop_pm.pow_left k
      have hk : 0 < k := by
        rw [hk_def]
        exact hp.factorization_pos_of_dvd hN0 hpdvdN
      have hpk_gt_one : 1 < p ^ k := Nat.one_lt_pow hk.ne' hp.one_lt
      have hNpos : 0 < N := by rw [← hcard]; exact Fintype.card_pos
      have hm_pos : 0 < m := by
        by_contra h
        have hm0 : m = 0 := Nat.eq_zero_of_not_pos h
        rw [hm0, mul_zero] at hpk_mul
        omega
      have hm_lt : m < N := by
        have h1 : 1 * m < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt_one hm_pos
        rw [one_mul, hpk_mul] at h1
        exact h1
      let H : AddSubgroup A := AddCommGroup.primaryComponent A p
      let K : AddSubgroup A := kerSmul A m
      have hcardHK : p ^ k * m = Fintype.card A := hpk_mul.trans hcard.symm
      have hsup : H ⊔ K = ⊤ := sup_primaryComponent_kerSmul hcop hcardHK
      have hdisj : Disjoint H K := disjoint_primaryComponent_kerSmul hp hk hcop
      have horth : ∀ x ∈ H, ∀ y ∈ K, polar q x y = 0 := by
        intro x hx y hy
        exact polar_eq_zero_of_primaryComponent_kerSmul hq.1 hk hcop hx (mem_kerSmul.mp hy)
      have hqH : IsFiniteMetricGroup (fun x : H => q x.1) :=
        ⟨isQuadraticForm_restrict hq.1 H,
          isNonDegenerate_restrict_left hq.1 hq.2 hsup horth⟩
      have hqK : IsFiniteMetricGroup (fun y : K => q y.1) :=
        ⟨isQuadraticForm_restrict hq.1 K,
          isNonDegenerate_restrict_right hq.1 hq.2 hsup horth⟩
      have hHp : ∀ x : H, ∃ j : ℕ, p ^ j • x = 0 := by
        intro x
        obtain ⟨j, hj⟩ := AddCommGroup.mem_primaryComponent.mp x.2
        exact ⟨j, Subtype.ext hj⟩
      obtain ⟨cH, hcH⟩ := hprim p hp H (fun x : H => q x.1) hqH hHp
      -- `H` is nontrivial by Cauchy's theorem, hence `|H| ≥ 2`
      have hHcard : 2 ≤ Fintype.card H := by
        haveI : Fact p.Prime := ⟨hp⟩
        obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hpdvd
        have hpx : p • x = 0 :=
          (addOrderOf_dvd_iff_nsmul_eq_zero (x := x) (n := p)).mp
            (by rw [hx])
        have hxH : x ∈ H := by
          dsimp [H]
          rw [AddCommGroup.mem_primaryComponent]
          refine ⟨1, ?_⟩
          simpa using hpx
        have hx0 : x ≠ 0 := by
          intro h0
          rw [h0, addOrderOf_zero] at hx
          exact hp.ne_one hx.symm
        have hnt : Nontrivial H := by
          refine ⟨⟨⟨x, hxH⟩, 0, ?_⟩⟩
          intro h
          apply hx0
          simpa using congrArg Subtype.val h
        have h1 := Fintype.one_lt_card_iff_nontrivial.mpr hnt
        omega
      -- `|A| = |H| * |K|`, so `|K| < |A|`
      have hcard_eq : Fintype.card A = Fintype.card H * Fintype.card K := by
        rw [← Fintype.card_congr (complAddEquiv H K hsup hdisj).toEquiv, Fintype.card_prod]
      have hKpos : 0 < Fintype.card K := Fintype.card_pos
      have hKlt : Fintype.card K < N := by
        have h1 : 1 * Fintype.card K < Fintype.card H * Fintype.card K :=
          Nat.mul_lt_mul_of_pos_right (by omega : 1 < Fintype.card H) hKpos
        rw [one_mul] at h1
        rw [← hcard, hcard_eq]
        exact h1
      obtain ⟨cK, hcK⟩ := ih (Fintype.card K) hKlt K (fun y : K => q y.1) rfl hqK
      exact hasPhase_exists_of_compl H K hq.1 hsup hdisj horth ⟨cH, hcH⟩ ⟨cK, hcK⟩

end WP2Assembly

end PaperA

#print axioms PaperA.hasPhase_exists_of_primary
#print axioms PaperA.isQuadraticForm_restrict
#print axioms PaperA.isNonDegenerate_restrict_left
#print axioms PaperA.isNonDegenerate_restrict_right
#print axioms PaperA.hasPhase_exists_of_compl


set_option linter.unusedSectionVars false

namespace PaperA

universe w

/-! ## Auxiliary lemmas for WP3a -/

section QZAux

lemma QZ.nsmul_coe_div (n : ℕ) (u : ℤ) (p K : ℕ) :
    n • ((((u : ℝ) / ((p : ℝ) ^ K)) : ℝ) : QZ) =
      (((((u * (n : ℤ) : ℤ) : ℝ) / ((p : ℝ) ^ K)) : ℝ) : QZ) := by
  rw [← AddCircle.coe_nsmul (1 : ℝ)]
  congr 1
  push_cast
  ring

lemma QZ.zsmul_coe_div (n u : ℤ) (p K : ℕ) :
    n • ((((u : ℝ) / ((p : ℝ) ^ K)) : ℝ) : QZ) =
      (((((n * u : ℤ) : ℝ) / ((p : ℝ) ^ K)) : ℝ) : QZ) := by
  rw [← AddCircle.coe_zsmul (1 : ℝ)]
  congr 1
  push_cast
  ring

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

lemma QZ.exists_int_div_of_addOrderOf_eq {p K : ℕ} (hp : p.Prime) (hK : 0 < K)
    {x : QZ} (hx : addOrderOf x = p ^ K) :
    ∃ u : ℤ, ¬ (p : ℤ) ∣ u ∧
      x = (((u : ℝ) / ((p : ℝ) ^ K)) : QZ) := by
  have hKpos : 0 < p ^ K := pow_pos hp.pos K
  obtain ⟨m, hm_lt, hgcd, heq⟩ :=
    (AddCircle.addOrderOf_eq_pos_iff (p := (1 : ℝ)) hKpos).mp hx
  refine ⟨(m : ℤ), ?_, ?_⟩
  · intro hdvd
    have hmdvd : p ∣ m := by exact_mod_cast hdvd
    have hpKdvd : p ∣ p ^ K := by
      obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
      rw [pow_succ]
      exact dvd_mul_left p (p ^ K')
    have hgd : p ∣ Nat.gcd m (p ^ K) := Nat.dvd_gcd hmdvd hpKdvd
    rw [hgcd] at hgd
    exact hp.not_dvd_one hgd
  · have hreal : (((m : ℝ) / ((p ^ K : ℕ) : ℝ)) * (1 : ℝ)) =
        (((m : ℤ) : ℝ) / ((p : ℝ) ^ K)) := by
      push_cast
      ring
    rw [hreal] at heq
    exact heq.symm

lemma QZ.exists_int_div_of_nsmul_eq_zero {p K : ℕ} (hp : p.Prime) (hK : 0 < K)
    {y : QZ} (hy : p ^ K • y = 0) :
    ∃ u : ℤ, y = (((u : ℝ) / ((p : ℝ) ^ K)) : QZ) := by
  have hKpos : 0 < p ^ K := pow_pos hp.pos K
  obtain ⟨m, hm_lt, heq⟩ :=
    (AddCircle.nsmul_eq_zero_iff (p := (1 : ℝ)) hKpos).mp hy
  refine ⟨(m : ℤ), ?_⟩
  have hreal : (((m : ℝ) / ((p ^ K : ℕ) : ℝ)) * (1 : ℝ)) =
      (((m : ℤ) : ℝ) / ((p : ℝ) ^ K)) := by
    push_cast
    ring
  rw [hreal] at heq
  exact heq.symm

lemma exists_int_mul_sub_dvd_of_not_dvd_prime_pow {p K : ℕ} (hp : p.Prime)
    {u v : ℤ} (hu : ¬ (p : ℤ) ∣ u) :
    ∃ t : ℤ, (p ^ K : ℤ) ∣ t * u - v := by
  classical
  have hnot : ¬ p ∣ u.natAbs := by
    intro h
    apply hu
    rw [← Int.natAbs_dvd_natAbs]
    simpa using h
  have hcop_nat : Nat.Coprime u.natAbs (p ^ K) := by
    exact (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr hnot)).pow_right K
  have hcop : IsCoprime ((p ^ K : ℕ) : ℤ) u := by
    rw [Int.isCoprime_iff_nat_coprime]
    have hcomm : Nat.Coprime (p ^ K) u.natAbs := Nat.coprime_comm.mp hcop_nat
    simpa using hcomm
  set n : ℕ := p ^ K with hn
  have hn0 : n ≠ 0 := by
    rw [hn]
    exact pow_ne_zero K hp.ne_zero
  haveI : NeZero n := ⟨hn0⟩
  have hunit : IsUnit ((u : ZMod n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    simpa [hn] using hcop
  let z : ZMod n := (v : ZMod n) * ((u : ZMod n))⁻¹
  let t : ℤ := (z.val : ℤ)
  refine ⟨t, ?_⟩
  have hzt : ((t : ℤ) : ZMod n) = z := by
    simp only [t]
    push_cast
    exact ZMod.natCast_zmod_val z
  have hmul : ((t * u - v : ℤ) : ZMod n) = 0 := by
    rw [Int.cast_sub, Int.cast_mul, hzt]
    have hu_inv : ((u : ZMod n))⁻¹ * (u : ZMod n) = 1 :=
      ZMod.inv_mul_of_unit _ hunit
    simp only [z]
    calc (v : ZMod n) * (u : ZMod n)⁻¹ * (u : ZMod n) - (v : ZMod n)
        = (v : ZMod n) * ((u : ZMod n)⁻¹ * (u : ZMod n)) - (v : ZMod n) := by ring
      _ = (v : ZMod n) * 1 - (v : ZMod n) := by rw [hu_inv]
      _ = 0 := by ring
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd (t * u - v) n).mp hmul
  simpa [hn] using hdvd

lemma QZ.exists_int_smul_eq_of_addOrderOf_eq {p K : ℕ} (hp : p.Prime) (hK : 0 < K)
    {x y : QZ} (hx : addOrderOf x = p ^ K) (hy : p ^ K • y = 0) :
    ∃ t : ℤ, t • x = y := by
  obtain ⟨u, hu, hxeq⟩ := QZ.exists_int_div_of_addOrderOf_eq hp hK hx
  obtain ⟨v, hyeq⟩ := QZ.exists_int_div_of_nsmul_eq_zero hp hK hy
  obtain ⟨t, ht⟩ := exists_int_mul_sub_dvd_of_not_dvd_prime_pow (K := K) hp hu
  refine ⟨t, ?_⟩
  have hmod : ((t * u : ℤ) : ZMod (p ^ K)) = (v : ZMod (p ^ K)) := by
    have hzero : ((t * u - v : ℤ) : ZMod (p ^ K)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (t * u - v) (p ^ K)).mpr ht
    have hsub : ((t * u : ℤ) : ZMod (p ^ K)) - (v : ZMod (p ^ K)) = 0 := by
      simpa [Int.cast_sub] using hzero
    exact sub_eq_zero.mp hsub
  rw [hxeq, hyeq, QZ.zsmul_coe_div]
  exact (QZ.coe_div_pow_eq_iff hp).mpr hmod

lemma addOrderOf_eq_prime_pow {G : Type*} [AddGroup G] {p : ℕ} (hp : p.Prime)
    {x : G} {K : ℕ} (hx : p ^ K • x = 0) (hx' : p ^ (K - 1) • x ≠ 0) :
    addOrderOf x = p ^ K := by
  have hdvd : addOrderOf x ∣ p ^ K := addOrderOf_dvd_of_nsmul_eq_zero hx
  obtain ⟨e, heK, heq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  by_cases he : e = K
  · rw [heq, he]
  · exfalso
    have he_le : e ≤ K - 1 := by omega
    have hdvd' : addOrderOf x ∣ p ^ (K - 1) := by
      rw [heq]
      exact pow_dvd_pow p he_le
    exact hx' ((addOrderOf_dvd_iff_nsmul_eq_zero).mp hdvd')

lemma coprime_two_pow_prime_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (K : ℕ) :
    Nat.Coprime 2 (p ^ K) := by
  have h2p : Nat.Coprime 2 p := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    rw [hp.dvd_iff_eq (by norm_num : (2 : ℕ) ≠ 1)]
    exact hp2
  exact h2p.pow_right K

lemma two_zsmul_ne_zero_of_prime_nsmul_eq_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {v : QZ} (hpv : p • v = 0) (hv : v ≠ 0) : 2 • v ≠ 0 := by
  intro h2
  have hdvd2 : addOrderOf v ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2
  have hdvdp : addOrderOf v ∣ p := addOrderOf_dvd_of_nsmul_eq_zero hpv
  have hcop : Nat.Coprime 2 p := by
    simpa using coprime_two_pow_prime_ne_two hp hp2 1
  have hdvd1 : addOrderOf v ∣ 1 := by
    have := Nat.dvd_gcd hdvd2 hdvdp
    rwa [hcop.gcd_eq_one] at this
  have h1 : (1 : ℕ) • v = 0 := (addOrderOf_dvd_iff_nsmul_eq_zero).mp hdvd1
  exact hv (by simpa using h1)

lemma QZ.addOrderOf_eq_of_two_zsmul_eq {p K : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hK : 0 < K)
    {x : QZ} (hkill2K : p ^ (2 * K) • x = 0)
    (hord2 : addOrderOf (2 • x) = p ^ K) :
    addOrderOf x = p ^ K := by
  have h2K : p ^ (2 * K) = p ^ K * p ^ K := by
    rw [show 2 * K = K + K by omega, pow_add]
  have hkill_pK : p ^ K • x = 0 := by
    let y : QZ := p ^ K • x
    have hy_pK : p ^ K • y = 0 := by
      show p ^ K • (p ^ K • x) = 0
      rw [← mul_nsmul x (p ^ K) (p ^ K), ← h2K]
      exact hkill2K
    have hy_two : 2 • y = 0 := by
      have h2x : p ^ K • (2 • x) = 0 := by
        rw [← hord2]
        exact addOrderOf_nsmul_eq_zero (2 • x)
      show 2 • (p ^ K • x) = 0
      rw [← mul_nsmul x (p ^ K) 2, Nat.mul_comm (p ^ K) 2, mul_nsmul x 2 (p ^ K)]
      exact h2x
    have hdvd_p : addOrderOf y ∣ p ^ K := addOrderOf_dvd_of_nsmul_eq_zero hy_pK
    have hdvd_2 : addOrderOf y ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero hy_two
    have hcop : Nat.Coprime (p ^ K) 2 := (coprime_two_pow_prime_ne_two hp hp2 K).symm
    have hdvd1 : addOrderOf y ∣ 1 := by
      have := Nat.dvd_gcd hdvd_p hdvd_2
      rwa [hcop.gcd_eq_one] at this
    have h1 : (1 : ℕ) • y = 0 := (addOrderOf_dvd_iff_nsmul_eq_zero).mp hdvd1
    simpa using h1
  have hdvd_pK : addOrderOf x ∣ p ^ K := addOrderOf_dvd_of_nsmul_eq_zero hkill_pK
  have hdvd_ord : p ^ K ∣ addOrderOf x := by
    have := addOrderOf_smul_dvd (x := x) 2
    simpa [hord2] using this
  exact Nat.dvd_antisymm hdvd_pK hdvd_ord

end QZAux


section WP3aAux

lemma nsmul_nsmul_comm {G : Type*} [AddCommMonoid G] (m n : ℕ) (x : G) :
    m • (n • x) = n • (m • x) := by
  rw [← mul_nsmul x n m, ← mul_nsmul x m n, Nat.mul_comm n m]

lemma IsQuadraticForm.polar_zsmul_right {A : Type*} [AddCommGroup A] {q : A → QZ}
    (h : IsQuadraticForm q) (n : ℤ) (x y : A) :
    polar q x (n • y) = n • polar q x y := by
  rw [h.polar_symm, h.polar_zsmul_left, h.polar_symm]

lemma IsQuadraticForm.polar_add_self {A : Type*} [AddCommGroup A] {q : A → QZ}
    (h : IsQuadraticForm q) (x y : A) :
    polar q (x + y) (x + y) = polar q x x + 2 • polar q x y + polar q y y := by
  rw [h.polar_add_left, h.polar_add_right, h.polar_add_right, h.polar_symm y x]
  rw [two_nsmul]
  abel

def zmultiplesGen {A : Type*} [AddCommGroup A] (z : A) : AddSubgroup.zmultiples z :=
  ⟨z, AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩⟩

@[simp] lemma zmultiplesGen_val {A : Type*} [AddCommGroup A] (z : A) :
    (zmultiplesGen z).1 = z := rfl

noncomputable def zmodEquivZmultiples {A : Type*} [AddCommGroup A] [Fintype A]
    {p K : ℕ} (hp : p.Prime) {z : A} (hz : addOrderOf z = p ^ K) :
    ZMod (p ^ K) ≃+ AddSubgroup.zmultiples z := by
  classical
  let g : AddSubgroup.zmultiples z := zmultiplesGen z
  have hg : ∀ x : AddSubgroup.zmultiples z, x ∈ AddSubgroup.zmultiples g := by
    intro x
    rw [AddSubgroup.mem_zmultiples_iff]
    have hx : x.1 ∈ AddSubgroup.zmultiples z := x.2
    rw [AddSubgroup.mem_zmultiples_iff] at hx
    obtain ⟨t, ht⟩ := hx
    refine ⟨t, ?_⟩
    apply Subtype.ext
    change t • g.1 = x.1
    rw [show g.1 = z from rfl]
    exact ht
  have hn : Nat.card (AddSubgroup.zmultiples z) = p ^ K := by
    rw [Nat.card_eq_fintype_card, Fintype.card_zmultiples, hz]
  exact zmodAddEquivOfGenerator hg hn

lemma zmodEquivZmultiples_apply {A : Type*} [AddCommGroup A] [Fintype A]
    {p K : ℕ} (hp : p.Prime) {z : A} (hz : addOrderOf z = p ^ K)
    (t : ZMod (p ^ K)) :
    (zmodEquivZmultiples hp hz t).1 = (t.val : ℕ) • z := by
  classical
  haveI : NeZero (p ^ K) := ⟨pow_ne_zero K hp.ne_zero⟩
  have hcast : (((t.val : ℕ) : ℤ) : ZMod (p ^ K)) = t := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  conv_lhs => rw [← hcast]
  unfold zmodEquivZmultiples
  rw [zmodAddEquivOfGenerator_apply_intCast]
  simp only [zmultiplesGen, AddSubgroup.coe_mk]
  exact natCast_zsmul z (t.val : ℕ)

lemma exists_full_order_element {A : Type*} [AddCommGroup A] [Fintype A]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {q : A → QZ} (hq : IsQuadraticForm q) (hnd : IsNonDegenerate q)
    (hA : ∀ x : A, ∃ n : ℕ, p ^ n • x = 0)
    (hnt : ∃ x : A, x ≠ 0) :
    ∃ (K : ℕ) (z : A),
      0 < K ∧ addOrderOf z = p ^ K ∧ addOrderOf (polar q z z) = p ^ K ∧
        ∀ x : A, p ^ K • x = 0 := by
  classical
  haveI : Nonempty A := ⟨hnt.choose⟩
  obtain ⟨x0, -, hx0max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset A) addOrderOf Finset.univ_nonempty
  obtain ⟨n0, hn0⟩ := hA x0
  obtain ⟨K, hKle_n0, hK_eq⟩ :=
    (Nat.dvd_prime_pow hp).mp (addOrderOf_dvd_of_nsmul_eq_zero hn0)
  have hkill : ∀ x : A, p ^ K • x = 0 := by
    intro x
    obtain ⟨n, hn⟩ := hA x
    obtain ⟨k, hk_le, hk_eq⟩ :=
      (Nat.dvd_prime_pow hp).mp (addOrderOf_dvd_of_nsmul_eq_zero hn)
    have hkK : k ≤ K := by
      apply (Nat.pow_le_pow_iff_right hp.one_lt).mp
      calc p ^ k = addOrderOf x := hk_eq.symm
        _ ≤ addOrderOf x0 := hx0max x (Finset.mem_univ x)
        _ = p ^ K := hK_eq
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hk_eq]
    exact pow_dvd_pow p hkK
  have hKpos : 0 < K := by
    by_contra hK0
    have hK0' : K = 0 := Nat.eq_zero_of_not_pos hK0
    have hx0ord : addOrderOf x0 = 1 := by rw [hK_eq, hK0']; simp
    obtain ⟨y, hy⟩ := hnt
    have hyord_le : addOrderOf y ≤ 1 := by
      calc addOrderOf y ≤ addOrderOf x0 := hx0max y (Finset.mem_univ y)
        _ = 1 := hx0ord
    have hyord_pos : 0 < addOrderOf y := addOrderOf_pos y
    have hyord1 : addOrderOf y = 1 := Nat.le_antisymm hyord_le hyord_pos
    exact hy (AddMonoid.addOrderOf_eq_one_iff.mp hyord1)
  by_cases hxx : addOrderOf (polar q x0 x0) = p ^ K
  · exact ⟨K, x0, hKpos, hK_eq, hxx, hkill⟩
  · have hbxx_dvd : addOrderOf (polar q x0 x0) ∣ p ^ K := by
      apply addOrderOf_dvd_of_nsmul_eq_zero
      rw [← hq.polar_nsmul_left, hkill x0, hq.polar_zero_left]
    have hbxx_dvd_small : addOrderOf (polar q x0 x0) ∣ p ^ (K - 1) := by
      obtain ⟨e, heK, heq⟩ := (Nat.dvd_prime_pow hp).mp hbxx_dvd
      have hene : e ≠ K := by intro h; apply hxx; rw [heq, h]
      have he_le : e ≤ K - 1 := by omega
      rw [heq]
      exact pow_dvd_pow p he_le
    have hbxx_small : p ^ (K - 1) • polar q x0 x0 = 0 :=
      (addOrderOf_dvd_iff_nsmul_eq_zero).mp hbxx_dvd_small
    have hy_exists : ∃ y : A, p ^ (K - 1) • polar q x0 y ≠ 0 := by
      by_contra h
      push_neg at h
      have hx0_kill : p ^ (K - 1) • x0 = 0 := by
        apply hnd
        intro y
        rw [hq.polar_nsmul_left]
        exact h y
      have hdvd : addOrderOf x0 ∣ p ^ (K - 1) := addOrderOf_dvd_of_nsmul_eq_zero hx0_kill
      rw [hK_eq] at hdvd
      have hle : p ^ K ≤ p ^ (K - 1) := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
      have hlt : p ^ (K - 1) < p ^ K := by
        apply Nat.pow_lt_pow_right hp.one_lt
        omega
      omega
    obtain ⟨y, hy_big⟩ := hy_exists
    have hbxy_kill : p ^ K • polar q x0 y = 0 := by
      rw [← hq.polar_nsmul_left, hkill x0, hq.polar_zero_left]
    have hbxy_ord : addOrderOf (polar q x0 y) = p ^ K :=
      addOrderOf_eq_prime_pow hp hbxy_kill hy_big
    by_cases hyy : addOrderOf (polar q y y) = p ^ K
    · have hy_kill : p ^ K • y = 0 := hkill y
      have hy_ord : addOrderOf y = p ^ K := by
        apply addOrderOf_eq_prime_pow hp hy_kill
        intro hzero
        have hbyy_kill_small : p ^ (K - 1) • polar q y y = 0 := by
          rw [← hq.polar_nsmul_right, hzero, hq.polar_zero_right]
        have hdvd : addOrderOf (polar q y y) ∣ p ^ (K - 1) :=
          addOrderOf_dvd_of_nsmul_eq_zero hbyy_kill_small
        rw [hyy] at hdvd
        have hle := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
        have hlt : p ^ (K - 1) < p ^ K := by
          apply Nat.pow_lt_pow_right hp.one_lt; omega
        omega
      exact ⟨K, y, hKpos, hy_ord, hyy, hkill⟩
    · have hyy_dvd : addOrderOf (polar q y y) ∣ p ^ K := by
        apply addOrderOf_dvd_of_nsmul_eq_zero
        rw [← hq.polar_nsmul_right, hkill y, hq.polar_zero_right]
      have hyy_dvd_small : addOrderOf (polar q y y) ∣ p ^ (K - 1) := by
        obtain ⟨e, heK, heq⟩ := (Nat.dvd_prime_pow hp).mp hyy_dvd
        have hene : e ≠ K := by intro h; apply hyy; rw [heq, h]
        have he_le : e ≤ K - 1 := by omega
        rw [heq]
        exact pow_dvd_pow p he_le
      have hyy_small : p ^ (K - 1) • polar q y y = 0 :=
        (addOrderOf_dvd_iff_nsmul_eq_zero).mp hyy_dvd_small
      let z : A := x0 + y
      have hbzz_formula : polar q z z =
          polar q x0 x0 + 2 • polar q x0 y + polar q y y := by
        dsimp [z]
        exact hq.polar_add_self x0 y
      have hbxx_kill : p ^ K • polar q x0 x0 = 0 :=
        (addOrderOf_dvd_iff_nsmul_eq_zero).mp hbxx_dvd
      have hbyy_kill : p ^ K • polar q y y = 0 :=
        (addOrderOf_dvd_iff_nsmul_eq_zero).mp hyy_dvd
      have htwo_bxy_kill : p ^ K • (2 • polar q x0 y) = 0 := by
        rw [nsmul_nsmul_comm (p ^ K) 2 (polar q x0 y), hbxy_kill, nsmul_zero]
      have hbzz_kill : p ^ K • polar q z z = 0 := by
        rw [hbzz_formula, nsmul_add, nsmul_add, hbxx_kill, htwo_bxy_kill, hbyy_kill]
        simp
      have hpK_mul : p ^ K = p * p ^ (K - 1) := by
        calc p ^ K = p ^ ((K - 1) + 1) := by rw [Nat.sub_add_cancel hKpos]
          _ = p ^ (K - 1) * p := by rw [pow_succ]
          _ = p * p ^ (K - 1) := by ring
      have hbxy_small_kill : p • (p ^ (K - 1) • polar q x0 y) = 0 := by
        have hrew : p • (p ^ (K - 1) • polar q x0 y) = p ^ K • polar q x0 y := by
          rw [← mul_nsmul (polar q x0 y) (p ^ (K - 1)) p, Nat.mul_comm (p ^ (K - 1)) p, hpK_mul]
        rw [hrew, hbxy_kill]
      have hbzz_small : p ^ (K - 1) • polar q z z ≠ 0 := by
        rw [hbzz_formula, nsmul_add, nsmul_add, hbxx_small, hyy_small]
        rw [zero_add, add_zero, nsmul_nsmul_comm (p ^ (K - 1)) 2 (polar q x0 y)]
        exact two_zsmul_ne_zero_of_prime_nsmul_eq_zero hp hp2 hbxy_small_kill hy_big
      have hbzz_ord : addOrderOf (polar q z z) = p ^ K :=
        addOrderOf_eq_prime_pow hp hbzz_kill hbzz_small
      have hz_kill : p ^ K • z = 0 := by
        dsimp [z]
        rw [smul_add, hkill x0, hkill y, add_zero]
      have hz_small : p ^ (K - 1) • z ≠ 0 := by
        intro h0
        apply hbzz_small
        rw [← hq.polar_nsmul_left, h0, hq.polar_zero_left]
      have hz_ord : addOrderOf z = p ^ K :=
        addOrderOf_eq_prime_pow hp hz_kill hz_small
      exact ⟨K, z, hKpos, hz_ord, hbzz_ord, hkill⟩

lemma exists_full_form_rep {A : Type*} [AddCommGroup A] [Fintype A]
    {p K : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hK : 0 < K)
    {q : A → QZ} (hq : IsQuadraticForm q) {z : A} (hz : addOrderOf z = p ^ K)
    (hbz : addOrderOf (polar q z z) = p ^ K) :
    ∃ u : ℤ, ¬ (p : ℤ) ∣ u ∧ q z = (((u : ℝ) / ((p : ℝ) ^ K)) : QZ) := by
  have hz_kill : p ^ K • z = 0 := by simpa [hz] using addOrderOf_nsmul_eq_zero z
  have hqz_kill2K : p ^ (2 * K) • q z = 0 := by
    have h := hq.quad_nsmul (p ^ K) z
    rw [hz_kill, hq.map_zero] at h
    have hpow : p ^ (2 * K) = (p ^ K) ^ 2 := by
      rw [show 2 * K = K + K by omega, pow_add, pow_two]
    rw [hpow]
    exact h.symm
  have hord2 : addOrderOf (2 • q z) = p ^ K := by
    rw [← hq.polar_self z]
    exact hbz
  have hord : addOrderOf (q z) = p ^ K :=
    QZ.addOrderOf_eq_of_two_zsmul_eq hp hp2 hK hqz_kill2K hord2
  exact QZ.exists_int_div_of_addOrderOf_eq hp hK hord

lemma q_cyclicBlock_eq {A : Type*} [AddCommGroup A] [Fintype A]
    {p K : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hK : 0 < K)
    {q : A → QZ} (hq : IsQuadraticForm q)
    {z : A} (hz : addOrderOf z = p ^ K)
    {u : ℤ} (hqz : q z = (((u : ℝ) / ((p : ℝ) ^ K)) : QZ)) :
    ∀ t : ZMod (p ^ K),
      q ((zmodEquivZmultiples hp hz t).1) = cyclicForm p K u t := by
  intro t
  rw [zmodEquivZmultiples_apply hp hz t]
  rw [hq.quad_nsmul t.val z, hqz]
  unfold cyclicForm
  rw [QZ.nsmul_coe_div ((t.val) ^ 2) u p K]
  have hcoef : u * (((t.val) ^ 2 : ℕ) : ℤ) = u * (t.val : ℤ) ^ 2 := by
    push_cast
    ring
  rw [hcoef]

end WP3aAux

end PaperA

namespace PaperA

section WP3aMain

universe w

/-- Additive version of `Fin.consEquiv`: split off the zeroth coordinate of a dependent
function over `Fin (n+1)`. -/
def addEquivPiFinSucc {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, Add (α i)] :
    α 0 × ((i : Fin n) → α i.succ) ≃+ ((i : Fin (n + 1)) → α i) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv p := by
    apply Prod.ext
    · simp
    · funext i
      simp
  right_inv f := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp
  map_add' p q := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp

theorem exists_orthogonal_cyclic_decomposition
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {A : Type w} [AddCommGroup A] [Fintype A]
    (hA : ∀ x : A, ∃ n : ℕ, p ^ n • x = 0)
    (q : A → QZ) (hq : IsFiniteMetricGroup q) :
    ∃ (r : ℕ) (k : Fin r → ℕ) (u : Fin r → ℤ)
      (e : A ≃+ (∀ i : Fin r, ZMod (p ^ k i))),
      (∀ i, 0 < k i) ∧ (∀ i, ¬ (p : ℤ) ∣ u i) ∧
      ∀ x : A, q x = ∑ i : Fin r, cyclicForm p (k i) (u i) (e x i) := by
  classical
  suffices h : ∀ N : ℕ, ∀ (A : Type w) [AddCommGroup A] [Fintype A]
      (hA : ∀ x : A, ∃ n : ℕ, p ^ n • x = 0) (q : A → QZ),
      Fintype.card A = N → IsFiniteMetricGroup q →
      ∃ (r : ℕ) (k : Fin r → ℕ) (u : Fin r → ℤ)
        (e : A ≃+ (∀ i : Fin r, ZMod (p ^ k i))),
        (∀ i, 0 < k i) ∧ (∀ i, ¬ (p : ℤ) ∣ u i) ∧
        ∀ x : A, q x = ∑ i : Fin r, cyclicForm p (k i) (u i) (e x i) from
    h (Fintype.card A) A hA q rfl hq
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro A _ _ hA q hcard hq
    by_cases hN1 : N = 1
    · have hcard1 : Fintype.card A = 1 := by rw [hcard, hN1]
      haveI : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard1)
      let k0 : Fin 0 → ℕ := fun i => i.elim0
      let u0 : Fin 0 → ℤ := fun i => i.elim0
      let f : A →+ (∀ i : Fin 0, ZMod (p ^ k0 i)) :=
        { toFun := fun _ => 0
          map_zero' := rfl
          map_add' := fun _ _ => by
            funext i
            exact Fin.elim0 i }
      have hf_inj : Function.Injective f := by
        intro x y _
        exact Subsingleton.elim x y
      have hf_surj : Function.Surjective f := by
        intro y
        refine ⟨0, ?_⟩
        funext i
        exact Fin.elim0 i
      let e : A ≃+ (∀ i : Fin 0, ZMod (p ^ k0 i)) :=
        AddEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
      refine ⟨0, k0, u0, e, ?_, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
      · intro x
        rw [Fin.sum_univ_zero]
        have hx0 : x = 0 := Subsingleton.elim x 0
        rw [hx0, hq.1.map_zero]
    · have hNge1 : 1 ≤ N := by
        rw [← hcard]
        exact Fintype.card_pos
      have hNgt1 : 1 < N := by omega
      have hnt_card : 1 < Fintype.card A := by rw [hcard]; exact hNgt1
      haveI : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp hnt_card
      have hnt : ∃ x : A, x ≠ 0 := exists_ne 0
      obtain ⟨K, z, hKpos, hzord, hbzord, hkill⟩ :=
        exists_full_order_element hp hp2 hq.1 hq.2 hA hnt
      have hz_kill : p ^ K • z = 0 := by
        simpa [hzord] using addOrderOf_nsmul_eq_zero z
      let C : AddSubgroup A := AddSubgroup.zmultiples z
      let D : AddSubgroup A := (polarHom q hq.1 z).ker
      have memD : ∀ d : A, d ∈ D ↔ polar q z d = 0 := by
        intro d
        simp [D, polarHom]
      have hsup : C ⊔ D = ⊤ := by
        rw [AddSubgroup.eq_top_iff']
        intro a
        have hza_kill : p ^ K • polar q z a = 0 := by
          rw [← hq.1.polar_nsmul_left, hz_kill, hq.1.polar_zero_left]
        obtain ⟨t, ht⟩ :=
          QZ.exists_int_smul_eq_of_addOrderOf_eq hp hKpos hbzord hza_kill
        refine AddSubgroup.mem_sup.mpr ⟨t • z, ?_, a - t • z, ?_, ?_⟩
        · exact AddSubgroup.mem_zmultiples_iff.mpr ⟨t, rfl⟩
        · rw [memD]
          have hpol : polar q z (a - t • z) =
              polar q z a - polar q z (t • z) := by
            rw [show a - t • z = a + (-(t • z)) by abel]
            rw [hq.1.polar_add_right, hq.1.polar_neg_right]
            abel
          rw [hpol, hq.1.polar_zsmul_right, ht, sub_self]
        · abel
      have hdisj : Disjoint C D := by
        rw [disjoint_iff_inf_le]
        intro x hx
        rw [AddSubgroup.mem_inf] at hx
        obtain ⟨hxC, hxD⟩ := hx
        rw [AddSubgroup.mem_zmultiples_iff] at hxC
        obtain ⟨t, rfl⟩ := hxC
        have hzero : polar q z (t • z) = 0 := (memD _).mp hxD
        rw [hq.1.polar_zsmul_right] at hzero
        have hdvd_b : ((addOrderOf (polar q z z) : ℕ) : ℤ) ∣ t :=
          (addOrderOf_dvd_iff_zsmul_eq_zero (x := polar q z z) (i := t)).mpr hzero
        have hdvd : (p ^ K : ℤ) ∣ t := by simpa [hbzord] using hdvd_b
        have htz : t • z = 0 := by
          apply (addOrderOf_dvd_iff_zsmul_eq_zero (x := z) (i := t)).mp
          simpa [hzord] using hdvd
        exact AddSubgroup.mem_bot.mpr htz
      have horth : ∀ x ∈ C, ∀ y ∈ D, polar q x y = 0 := by
        intro x hx y hy
        rw [AddSubgroup.mem_zmultiples_iff] at hx
        obtain ⟨t, rfl⟩ := hx
        rw [hq.1.polar_zsmul_left]
        have hy' : polar q z y = 0 := (memD _).mp hy
        rw [hy', zsmul_zero]
      have hqD : IsFiniteMetricGroup (fun y : D => q y.1) :=
        ⟨isQuadraticForm_restrict hq.1 D,
         isNonDegenerate_restrict_right hq.1 hq.2 hsup horth⟩
      have hAD : ∀ y : D, ∃ n : ℕ, p ^ n • y = 0 := by
        intro y
        obtain ⟨n, hn⟩ := hA y.1
        refine ⟨n, ?_⟩
        apply Subtype.ext
        simpa using hn
      have hcardC : Fintype.card C = p ^ K := by
        dsimp [C]
        rw [Fintype.card_zmultiples, hzord]
      have hcardA_split : Fintype.card A = Fintype.card C * Fintype.card D := by
        rw [← Fintype.card_congr (complAddEquiv C D hsup hdisj).toEquiv, Fintype.card_prod]
      have hcardD_lt : Fintype.card D < N := by
        have hCgt1 : 1 < Fintype.card C := by
          rw [hcardC]
          exact Nat.one_lt_pow hKpos.ne' hp.one_lt
        have hDpos : 0 < Fintype.card D := Fintype.card_pos
        have hprod : Fintype.card C * Fintype.card D = N := by
          rw [← hcardA_split, hcard]
        calc Fintype.card D = 1 * Fintype.card D := (one_mul _).symm
          _ < Fintype.card C * Fintype.card D := Nat.mul_lt_mul_of_pos_right hCgt1 hDpos
          _ = N := hprod
      obtain ⟨rB, kB, uB, eB, hposB, hndB, hsumB⟩ :=
        ih (Fintype.card D) hcardD_lt D hAD (fun y : D => q y.1) rfl hqD
      obtain ⟨u, hu, hqz⟩ := exists_full_form_rep hp hp2 hKpos hq.1 hzord hbzord
      let eC0 := zmodEquivZmultiples hp hzord
      have hblockC : ∀ t : ZMod (p ^ K),
          q (eC0 t).1 = cyclicForm p K u t := by
        intro t
        exact q_cyclicBlock_eq hp hp2 hKpos hq.1 hzord hqz t
      let k' : Fin (rB + 1) → ℕ := Fin.cons K kB
      let u' : Fin (rB + 1) → ℤ := Fin.cons u uB
      let eC : C ≃+ ZMod (p ^ K) := eC0.symm
      let eSplit : A ≃+ C × D := (complAddEquiv C D hsup hdisj).symm
      let e : A ≃+ (∀ i : Fin (rB + 1), ZMod (p ^ (k' i))) :=
        eSplit.trans
          ((AddEquiv.prodCongr eC eB).trans
            (addEquivPiFinSucc (α := fun i : Fin (rB + 1) => ZMod (p ^ (k' i)))))
      refine ⟨rB + 1, k', u', e, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · simpa [k'] using hKpos
        · intro j
          simpa [k'] using hposB j
      · intro i
        refine Fin.cases ?_ ?_ i
        · simpa [u'] using hu
        · intro j
          simpa [u'] using hndB j
      · intro x
        let p0 := eSplit x
        let c : C := p0.1
        let d : D := p0.2
        have hxcd : x = c.1 + d.1 := by
          have h := (complAddEquiv C D hsup hdisj).apply_symm_apply x
          rw [← h]
          rfl
        have hex : e x = Fin.cons (eC c) (fun j => eB d j) := by
          rfl
        have hcval : q c.1 = cyclicForm p K u (eC c) := by
          have hbc := hblockC (eC c)
          simpa [eC] using hbc
        have hdval : q d.1 = ∑ j : Fin rB, cyclicForm p (kB j) (uB j) (eB d j) :=
          hsumB d
        have hsum : ∑ i : Fin (rB + 1), cyclicForm p (k' i) (u' i) (e x i)
            = cyclicForm p K u (eC c) +
                ∑ j : Fin rB, cyclicForm p (kB j) (uB j) (eB d j) := by
          rw [hex, Fin.sum_univ_succ]
          congr 1
        rw [hsum, ← hcval, ← hdval, hxcd, hq.1.quad_add, horth c.1 c.2 d.1 d.2, add_zero]

end WP3aMain

end PaperA

#print axioms PaperA.exists_orthogonal_cyclic_decomposition
#print axioms PaperA.QZ.exists_int_smul_eq_of_addOrderOf_eq
#print axioms PaperA.exists_full_order_element
#print axioms PaperA.exists_full_form_rep
#print axioms PaperA.zmodEquivZmultiples
#print axioms PaperA.q_cyclicBlock_eq
#print axioms PaperA.addEquivPiFinSucc


namespace PaperA

universe w

/-! ## WP4a block definitions -/

inductive Block2 : Type
  | C (r : ℕ) (t : ℤ) : Block2
  | E (r : ℕ) : Block2
  | F (r : ℕ) : Block2

namespace Block2

/-- The underlying finite abelian group of a block. -/
def group : Block2 → Type
  | C r _ => ZMod (2 ^ r)
  | E r => ZMod (2 ^ r) × ZMod (2 ^ r)
  | F r => ZMod (2 ^ r) × ZMod (2 ^ r)

instance : (b : Block2) → AddCommGroup b.group
  | C r _ => inferInstanceAs (AddCommGroup (ZMod (2 ^ r)))
  | E r => inferInstanceAs (AddCommGroup (ZMod (2 ^ r) × ZMod (2 ^ r)))
  | F r => inferInstanceAs (AddCommGroup (ZMod (2 ^ r) × ZMod (2 ^ r)))

instance : (b : Block2) → Fintype b.group
  | C r _ => inferInstanceAs (Fintype (ZMod (2 ^ r)))
  | E r => inferInstanceAs (Fintype (ZMod (2 ^ r) × ZMod (2 ^ r)))
  | F r => inferInstanceAs (Fintype (ZMod (2 ^ r) × ZMod (2 ^ r)))

noncomputable def form : (b : Block2) → b.group → QZ
  | C r t, x => ((((t * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1))) : QZ)
  | E r, p => ((((p.1.val : ℤ) * (p.2.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ r) : QZ)
  | F r, p => (((((p.1.val : ℤ) ^ 2 + (p.1.val : ℤ) * (p.2.val : ℤ) + (p.2.val : ℤ) ^ 2 : ℤ)
      : ℝ) / ((2 : ℝ) ^ r)) : QZ)

/-- Admissibility of a block: 0 < r and, for C_r(t), t odd. -/
def Valid : Block2 → Prop
  | C r t => 0 < r ∧ Odd t
  | E r => 0 < r
  | F r => 0 < r

end Block2

/-! ## Auxiliary lemmas for WP4a -/

section WP4aAux

lemma QZ.nsmul_coe_div2 (n : ℕ) (u : ℤ) (K : ℕ) :
    n • ((((u : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) =
      (((((u * (n : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) := by
  simpa using QZ.nsmul_coe_div n u 2 K

lemma QZ.zsmul_coe_div2 (n u : ℤ) (K : ℕ) :
    n • ((((u : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) =
      (((((n * u : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) := by
  simpa using QZ.zsmul_coe_div n u 2 K

/-- Map a residue class mod `2^K` to `ℤ/2^K ⊆ ℝ/ℤ`. -/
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

lemma binForm_E_form (r : ℕ) :
    Block2.form (Block2.E r) = binForm r 0 1 0 := by
  funext p
  unfold Block2.form binForm
  congr 1
  ring

lemma binForm_F_form (r : ℕ) :
    Block2.form (Block2.F r) = binForm r 1 1 1 := by
  funext p
  unfold Block2.form binForm
  congr 1
  ring

/-! ### Order lemmas -/

lemma QZ.addOrderOf_two_nsmul_eq {y : QZ} {r : ℕ} (hy : addOrderOf y = 2 ^ (r + 1)) :
    addOrderOf (2 • y) = 2 ^ r := by
  by_cases hr : r = 0
  · subst hr
    have hy2 : addOrderOf y = 2 := by simpa using hy
    have hzero : 2 • y = 0 := by simpa [hy2] using addOrderOf_nsmul_eq_zero y
    rw [hzero, addOrderOf_zero]
    norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    have hy' : addOrderOf y = 2 ^ (k + 1 + 1) := by
      simpa [Nat.add_assoc] using hy
    have hkill : 2 ^ (k + 1) • (2 • y) = 0 := by
      rw [← mul_nsmul']
      have h : 2 ^ (k + 1) * 2 = 2 ^ (k + 1 + 1) := by ring
      rw [h]
      have := addOrderOf_nsmul_eq_zero y
      rw [hy'] at this
      exact this
    have hne : 2 ^ ((k + 1) - 1) • (2 • y) ≠ 0 := by
      have hsimp : 2 ^ ((k + 1) - 1) • (2 • y) = 2 ^ (k + 1) • y := by
        rw [← mul_nsmul']
        have hk : (k + 1) - 1 = k := by omega
        rw [hk]
        congr 1
      rw [hsimp]
      intro h0
      have hdvd : addOrderOf y ∣ 2 ^ (k + 1) := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0
      rw [hy'] at hdvd
      have hle : 2 ^ (k + 1 + 1) ≤ 2 ^ (k + 1) :=
        Nat.le_of_dvd (pow_pos (by norm_num) (k + 1)) hdvd
      have hlt : 2 ^ (k + 1) < 2 ^ (k + 1 + 1) :=
        Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    exact addOrderOf_eq_prime_pow Nat.prime_two (K := k + 1) hkill hne

lemma IsQuadraticForm.addOrderOf_q_dvd_two_pow {A : Type*} [AddCommGroup A]
    {q : A → QZ} (hq : IsQuadraticForm q) {x : A} {r : ℕ}
    (hx : addOrderOf x = 2 ^ r) : addOrderOf (q x) ∣ 2 ^ (r + 1) := by
  have hxkill : 2 ^ r • x = 0 := by
    simpa [hx] using addOrderOf_nsmul_eq_zero x
  have hkill2r : 2 ^ (2 * r) • q x = 0 := by
    have h := hq.quad_nsmul (2 ^ r) x
    rw [hxkill, hq.map_zero] at h
    have hpow : (2 : ℕ) ^ (2 * r) = (2 ^ r) ^ 2 := by
      rw [show 2 * r = r + r by omega, pow_add, pow_two]
    rw [hpow, ← h]
  have hstep : ((2 ^ r + 1) ^ 2 : ℕ) • q x = q x := by
    have hx' : (2 ^ r + 1) • x = x := by
      rw [add_nsmul, hxkill, zero_add, one_nsmul]
    have hqn := hq.quad_nsmul (2 ^ r + 1) x
    rw [hx'] at hqn
    exact hqn.symm
  have heq : ((2 ^ r + 1) ^ 2 : ℕ) = 2 ^ (2 * r) + 2 ^ (r + 1) + 1 := by ring
  have hstepA : (2 ^ (2 * r) + 2 ^ (r + 1) + 1) • q x = q x := by
    simpa [heq] using hstep
  have hzero : 2 ^ (2 * r) • q x + 2 ^ (r + 1) • q x = 0 := by
    have h1 : (2 ^ (2 * r) • q x + 2 ^ (r + 1) • q x) + q x = 0 + q x := by
      calc (2 ^ (2 * r) • q x + 2 ^ (r + 1) • q x) + q x
          = (2 ^ (2 * r) + 2 ^ (r + 1) + 1) • q x := by
            rw [add_nsmul, add_nsmul, one_nsmul]
        _ = q x := hstepA
        _ = 0 + q x := by simp
    exact add_right_cancel h1
  rw [hkill2r, zero_add] at hzero
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr hzero

lemma addOrderOf_le_of_dvd_two_pow {y : QZ} {r : ℕ}
    (hdiv : addOrderOf y ∣ 2 ^ (r + 1)) (hne : addOrderOf y ≠ 2 ^ (r + 1)) :
    addOrderOf y ∣ 2 ^ r := by
  obtain ⟨e, he_le, heq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  have hene : e ≠ r + 1 := by
    intro h; apply hne; rw [heq, h]
  have he' : e ≤ r := by omega
  rw [heq]
  exact pow_dvd_pow 2 he'

lemma IsQuadraticForm.addOrderOf_q_le_of_no_C {A : Type*} [AddCommGroup A]
    {q : A → QZ} (hq : IsQuadraticForm q)
    (hA : ∀ x : A, ∃ n : ℕ, 2 ^ n • x = 0)
    (hNC : ∀ x : A, addOrderOf (q x) ≠ 2 * addOrderOf x) (x : A) :
    addOrderOf (q x) ≤ addOrderOf x := by
  obtain ⟨n, hn⟩ := hA x
  obtain ⟨r, hrle, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (addOrderOf_dvd_of_nsmul_eq_zero hn)
  have hxord : addOrderOf x = 2 ^ r := hr
  have hdiv : addOrderOf (q x) ∣ 2 ^ (r + 1) := by
    have := hq.addOrderOf_q_dvd_two_pow (x := x) hxord
    exact this
  have hne : addOrderOf (q x) ≠ 2 ^ (r + 1) := by
    intro h
    apply hNC x
    rw [h, hxord]
    ring
  have hdiv' := addOrderOf_le_of_dvd_two_pow hdiv hne
  rw [hxord]
  exact Nat.le_of_dvd (pow_pos (by norm_num) r) hdiv'

/-- Existence of an exponent `2^K` killing all elements of a finite `2`-group,
together with an element of exact order `2^K`. -/
lemma exists_exponent_two {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : ∀ x : A, ∃ n : ℕ, 2 ^ n • x = 0) :
    ∃ (K : ℕ) (z0 : A), (∀ x : A, 2 ^ K • x = 0) ∧ addOrderOf z0 = 2 ^ K := by
  classical
  haveI : Nonempty A := ⟨0⟩
  have hex : ∀ x : A, ∃ k : ℕ, addOrderOf x = 2 ^ k := by
    intro x
    obtain ⟨n, hn⟩ := hA x
    obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (addOrderOf_dvd_of_nsmul_eq_zero hn)
    exact ⟨k, hk'⟩
  let kfun : A → ℕ := fun x => Classical.choose (hex x)
  have hkfun : ∀ x : A, addOrderOf x = 2 ^ (kfun x) := fun x => Classical.choose_spec (hex x)
  let K := Finset.univ.sup kfun
  have hK : ∀ x : A, kfun x ≤ K := fun x => Finset.le_sup (Finset.mem_univ x)
  obtain ⟨z0, -, hz0max⟩ := Finset.exists_mem_eq_sup (s := Finset.univ) (f := kfun)
    Finset.univ_nonempty
  refine ⟨K, z0, ?_, ?_⟩
  · intro x
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hkfun x]
    exact pow_dvd_pow 2 (hK x)
  · rw [hkfun z0, ← hz0max]

/-! ### Binary quadratic forms over `ℤ/2^K` -/

lemma odd_iff_not_dvd_two_int {z : ℤ} : Odd z ↔ ¬ (2 : ℤ) ∣ z := by
  constructor
  · rintro ⟨k, rfl⟩ h
    obtain ⟨m, hm⟩ := h
    omega
  · intro h
    have h0 : z % 2 = 0 ∨ z % 2 = 1 := by omega
    rcases h0 with h0 | h0
    · exfalso; apply h; exact ⟨z / 2, by omega⟩
    · exact Int.odd_iff.mpr h0

noncomputable def matAddEquivZ (K : ℕ) (a b c d e : ZMod (2 ^ K))
    (he : (a * d - b * c) * e = 1) :
    (ZMod (2 ^ K) × ZMod (2 ^ K)) ≃+ (ZMod (2 ^ K) × ZMod (2 ^ K)) where
  toFun p := (a * p.1 + b * p.2, c * p.1 + d * p.2)
  invFun p := (d * e * p.1 - b * e * p.2, -(c * e) * p.1 + a * e * p.2)
  left_inv p := by
    apply Prod.ext
    · dsimp
      linear_combination p.1 * he
    · dsimp
      linear_combination p.2 * he
  right_inv p := by
    apply Prod.ext
    · dsimp
      linear_combination p.1 * he
    · dsimp
      linear_combination p.2 * he
  map_add' p q := by
    apply Prod.ext <;> dsimp <;> ring

noncomputable def matAddEquivInt (K : ℕ) (a b c d : ℤ) (hdet : Odd (a * d - b * c)) :
    (ZMod (2 ^ K) × ZMod (2 ^ K)) ≃+ (ZMod (2 ^ K) × ZMod (2 ^ K)) := by
  classical
  have hndvd : ¬ ((2 : ℤ) ∣ (a * d - b * c)) := odd_iff_not_dvd_two_int.mp hdet
  let t : ℤ := Classical.choose (exists_int_mul_sub_dvd_of_not_dvd_prime_pow (p := 2) (K := K)
    Nat.prime_two (u := a * d - b * c) (v := 1) hndvd)
  have ht : (2 : ℤ) ^ K ∣ t * (a * d - b * c) - 1 :=
    Classical.choose_spec (exists_int_mul_sub_dvd_of_not_dvd_prime_pow (p := 2) (K := K)
      Nat.prime_two (u := a * d - b * c) (v := 1) hndvd)
  have hte : ((t : ZMod (2 ^ K)) * ((a : ZMod (2 ^ K)) * (d : ZMod (2 ^ K)) -
      (b : ZMod (2 ^ K)) * (c : ZMod (2 ^ K)))) = 1 := by
    have hcast : (((t * (a * d - b * c) - 1 : ℤ)) : ZMod (2 ^ K)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ht
    have : (((t * (a * d - b * c) - 1 : ℤ)) : ZMod (2 ^ K)) =
        (t : ZMod (2 ^ K)) * ((a : ZMod (2 ^ K)) * (d : ZMod (2 ^ K)) -
          (b : ZMod (2 ^ K)) * (c : ZMod (2 ^ K))) - 1 := by
      push_cast
      ring
    rw [this] at hcast
    exact sub_eq_zero.mp hcast
  exact matAddEquivZ K (a : ZMod (2 ^ K)) (b : ZMod (2 ^ K)) (c : ZMod (2 ^ K))
    (d : ZMod (2 ^ K)) (t : ZMod (2 ^ K)) (by
      rw [mul_comm]
      exact hte)

def T_U (u v s a b c d : ℤ) : ℤ := u * a ^ 2 + v * a * c + s * c ^ 2
def T_V (u v s a b c d : ℤ) : ℤ := 2 * u * a * b + v * (a * d + b * c) + 2 * s * c * d
def T_S (u v s a b c d : ℤ) : ℤ := u * b ^ 2 + v * b * d + s * d ^ 2

lemma binFormZ_mat (K : ℕ) (A B C D U V S : ZMod (2 ^ K))
    (x : ZMod (2 ^ K) × ZMod (2 ^ K)) :
    binFormZ K U V S (A * x.1 + B * x.2, C * x.1 + D * x.2) =
      binFormZ K (U * A ^ 2 + V * A * C + S * C ^ 2)
        (2 * U * A * B + V * (A * D + B * C) + 2 * S * C * D)
        (U * B ^ 2 + V * B * D + S * D ^ 2) x := by
  unfold binFormZ
  congr 1
  ring

lemma binForm_mat (K : ℕ) (u v s a b c d : ℤ) (x : ZMod (2 ^ K) × ZMod (2 ^ K)) :
    binForm K u v s (((a : ZMod (2 ^ K)) * x.1 + (b : ZMod (2 ^ K)) * x.2),
        (c : ZMod (2 ^ K)) * x.1 + (d : ZMod (2 ^ K)) * x.2) =
      binForm K (T_U u v s a b c d) (T_V u v s a b c d) (T_S u v s a b c d) x := by
  rw [binForm_eq_binFormZ, binForm_eq_binFormZ]
  have h := binFormZ_mat K (a : ZMod (2 ^ K)) (b : ZMod (2 ^ K)) (c : ZMod (2 ^ K))
    (d : ZMod (2 ^ K)) (u : ZMod (2 ^ K)) (v : ZMod (2 ^ K)) (s : ZMod (2 ^ K)) x
  rw [h]
  have hU : ((u : ZMod (2 ^ K)) * (a : ZMod (2 ^ K)) ^ 2 + (v : ZMod (2 ^ K)) *
      (a : ZMod (2 ^ K)) * (c : ZMod (2 ^ K)) + (s : ZMod (2 ^ K)) * (c : ZMod (2 ^ K)) ^ 2) =
      ((T_U u v s a b c d : ℤ) : ZMod (2 ^ K)) := by
    simp only [T_U, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  have hV : (2 * (u : ZMod (2 ^ K)) * (a : ZMod (2 ^ K)) * (b : ZMod (2 ^ K)) +
      (v : ZMod (2 ^ K)) * ((a : ZMod (2 ^ K)) * (d : ZMod (2 ^ K)) +
        (b : ZMod (2 ^ K)) * (c : ZMod (2 ^ K))) +
      2 * (s : ZMod (2 ^ K)) * (c : ZMod (2 ^ K)) * (d : ZMod (2 ^ K))) =
      ((T_V u v s a b c d : ℤ) : ZMod (2 ^ K)) := by
    simp only [T_V, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  have hS : ((u : ZMod (2 ^ K)) * (b : ZMod (2 ^ K)) ^ 2 + (v : ZMod (2 ^ K)) *
      (b : ZMod (2 ^ K)) * (d : ZMod (2 ^ K)) + (s : ZMod (2 ^ K)) * (d : ZMod (2 ^ K)) ^ 2) =
      ((T_S u v s a b c d : ℤ) : ZMod (2 ^ K)) := by
    simp only [T_S, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [hU, hV, hS]

lemma binForm_congr (K : ℕ) {u v s u' v' s' : ℤ}
    (hu : (u : ZMod (2 ^ K)) = (u' : ZMod (2 ^ K)))
    (hv : (v : ZMod (2 ^ K)) = (v' : ZMod (2 ^ K)))
    (hs : (s : ZMod (2 ^ K)) = (s' : ZMod (2 ^ K))) :
    binForm K u v s = binForm K u' v' s' := by
  funext x
  rw [binForm_eq_binFormZ, binForm_eq_binFormZ]
  unfold binFormZ
  rw [hu, hv, hs]

def FormEquiv (K : ℕ) (u v s u' v' s' : ℤ) : Prop :=
  ∃ e : (ZMod (2 ^ K) × ZMod (2 ^ K)) ≃+ (ZMod (2 ^ K) × ZMod (2 ^ K)),
    ∀ x, binForm K u v s x = binForm K u' v' s' (e x)

lemma FormEquiv.trans {K : ℕ} {u v s u' v' s' u'' v'' s'' : ℤ}
    (h1 : FormEquiv K u v s u' v' s') (h2 : FormEquiv K u' v' s' u'' v'' s'') :
    FormEquiv K u v s u'' v'' s'' := by
  obtain ⟨e1, he1⟩ := h1
  obtain ⟨e2, he2⟩ := h2
  refine ⟨e1.trans e2, fun x => ?_⟩
  rw [he1 x]
  exact he2 (e1 x)

lemma FormEquiv.congr {K : ℕ} {u v s u' v' s' u'' v'' s'' : ℤ}
    (h : FormEquiv K u v s u' v' s')
    (hu : (u' : ZMod (2 ^ K)) = (u'' : ZMod (2 ^ K)))
    (hv : (v' : ZMod (2 ^ K)) = (v'' : ZMod (2 ^ K)))
    (hs : (s' : ZMod (2 ^ K)) = (s'' : ZMod (2 ^ K))) :
    FormEquiv K u v s u'' v'' s'' := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun x => ?_⟩
  rw [he x]
  exact congrFun (binForm_congr K hu hv hs) (e x)

lemma FormEquiv.refl {K : ℕ} {u v s u' v' s' : ℤ}
    (h : binForm K u v s = binForm K u' v' s') :
    FormEquiv K u v s u' v' s' :=
  ⟨AddEquiv.refl _, fun x => congrFun h x⟩

lemma formEquiv_of_matrix (K : ℕ) (u v s a b c d : ℤ) (hdet : Odd (a * d - b * c)) :
    FormEquiv K u v s (T_U u v s a b c d) (T_V u v s a b c d) (T_S u v s a b c d) := by
  let e0 := matAddEquivInt K a b c d hdet
  refine ⟨e0.symm, fun x => ?_⟩
  have h := binForm_mat K u v s a b c d (e0.symm x)
  have he0 : e0 (e0.symm x) = x := e0.apply_symm_apply x
  have he0' : (((a : ZMod (2 ^ K)) * (e0.symm x).1 + (b : ZMod (2 ^ K)) * (e0.symm x).2),
      (c : ZMod (2 ^ K)) * (e0.symm x).1 + (d : ZMod (2 ^ K)) * (e0.symm x).2) = x := he0
  rw [he0'] at h
  exact h


section ParityAux

lemma zmod_two_eq_zero_of_even {z : ℤ} (h : Even z) : (z : ZMod 2) = 0 := by
  obtain ⟨k, rfl⟩ := h
  have h2 : (2 : ZMod 2) = 0 := by
    rw [show (2 : ZMod 2) = ((2 : ℕ) : ZMod 2) from rfl, ZMod.natCast_self]
  push_cast
  rw [show (k : ZMod 2) + (k : ZMod 2) = (2 : ZMod 2) * (k : ZMod 2) by ring, h2, zero_mul]

lemma zmod_two_eq_one_of_odd {z : ℤ} (h : Odd z) : (z : ZMod 2) = 1 := by
  obtain ⟨k, rfl⟩ := h
  have h2 : (2 : ZMod 2) = 0 := by
    rw [show (2 : ZMod 2) = ((2 : ℕ) : ZMod 2) from rfl, ZMod.natCast_self]
  push_cast
  rw [show (2 : ZMod 2) * (k : ZMod 2) = 0 by rw [h2, zero_mul], zero_add]

lemma zmod_eq_of_dvd_sub {K : ℕ} {x y : ℤ} (h : (2 ^ K : ℤ) ∣ x - y) :
    (x : ZMod (2 ^ K)) = (y : ZMod (2 ^ K)) := by
  have h0 : ((x - y : ℤ) : ZMod (2 ^ K)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  have h1 : (x : ZMod (2 ^ K)) - (y : ZMod (2 ^ K)) = 0 := by
    simpa using h0
  exact sub_eq_zero.mp h1

lemma dvd_of_zmod_eq {K : ℕ} {x y : ℤ}
    (h : (x : ZMod (2 ^ K)) = (y : ZMod (2 ^ K))) :
    (2 ^ K : ℤ) ∣ x - y := by
  have h0 : ((x - y : ℤ) : ZMod (2 ^ K)) = 0 := by
    rw [Int.cast_sub, h, sub_self]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0

end ParityAux

/-! ### Matrix reduction predicate and its composition -/

def MatReduce (K : ℕ) (u v s u0 v0 s0 : ℤ) : Prop :=
  ∃ a b c d : ℤ, Odd (a * d - b * c) ∧
    ((T_U u v s a b c d : ℤ) : ZMod (2 ^ K)) = (u0 : ZMod (2 ^ K)) ∧
    ((T_V u v s a b c d : ℤ) : ZMod (2 ^ K)) = (v0 : ZMod (2 ^ K)) ∧
    ((T_S u v s a b c d : ℤ) : ZMod (2 ^ K)) = (s0 : ZMod (2 ^ K))

lemma FormEquiv.of_matReduce {K : ℕ} {u v s u0 v0 s0 : ℤ}
    (h : MatReduce K u v s u0 v0 s0) : FormEquiv K u v s u0 v0 s0 := by
  obtain ⟨a, b, c, d, hdet, hu, hv, hs⟩ := h
  exact (formEquiv_of_matrix K u v s a b c d hdet).congr hu hv hs

lemma MatReduce.congr {K : ℕ} {u v s u0 v0 s0 u0' v0' s0' : ℤ}
    (h : MatReduce K u v s u0 v0 s0)
    (hu : (u0 : ZMod (2 ^ K)) = (u0' : ZMod (2 ^ K)))
    (hv : (v0 : ZMod (2 ^ K)) = (v0' : ZMod (2 ^ K)))
    (hs : (s0 : ZMod (2 ^ K)) = (s0' : ZMod (2 ^ K))) :
    MatReduce K u v s u0' v0' s0' := by
  obtain ⟨a, b, c, d, hdet, h1, h2, h3⟩ := h
  exact ⟨a, b, c, d, hdet, h1.trans hu, h2.trans hv, h3.trans hs⟩

lemma T_U_congr {K : ℕ} {u v s u' v' s' a b c d : ℤ}
    (hu : (u : ZMod (2 ^ K)) = (u' : ZMod (2 ^ K)))
    (hv : (v : ZMod (2 ^ K)) = (v' : ZMod (2 ^ K)))
    (hs : (s : ZMod (2 ^ K)) = (s' : ZMod (2 ^ K))) :
    ((T_U u v s a b c d : ℤ) : ZMod (2 ^ K)) =
      ((T_U u' v' s' a b c d : ℤ) : ZMod (2 ^ K)) := by
  simp only [T_U, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hu, hv, hs]

lemma T_V_congr {K : ℕ} {u v s u' v' s' a b c d : ℤ}
    (hu : (u : ZMod (2 ^ K)) = (u' : ZMod (2 ^ K)))
    (hv : (v : ZMod (2 ^ K)) = (v' : ZMod (2 ^ K)))
    (hs : (s : ZMod (2 ^ K)) = (s' : ZMod (2 ^ K))) :
    ((T_V u v s a b c d : ℤ) : ZMod (2 ^ K)) =
      ((T_V u' v' s' a b c d : ℤ) : ZMod (2 ^ K)) := by
  simp only [T_V, Int.cast_add, Int.cast_mul, Int.cast_ofNat, hu, hv, hs]

lemma T_S_congr {K : ℕ} {u v s u' v' s' a b c d : ℤ}
    (hu : (u : ZMod (2 ^ K)) = (u' : ZMod (2 ^ K)))
    (hv : (v : ZMod (2 ^ K)) = (v' : ZMod (2 ^ K)))
    (hs : (s : ZMod (2 ^ K)) = (s' : ZMod (2 ^ K))) :
    ((T_S u v s a b c d : ℤ) : ZMod (2 ^ K)) =
      ((T_S u' v' s' a b c d : ℤ) : ZMod (2 ^ K)) := by
  simp only [T_S, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hu, hv, hs]

/-- Multiplication of 2×2 matrices encoded as quadruples `(a,b,c,d) ↦ [[a,b],[c,d]]`. -/
def matMul (M1 M2 : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  let a := M1.1; let b := M1.2.1; let c := M1.2.2.1; let d := M1.2.2.2
  let e := M2.1; let f := M2.2.1; let g := M2.2.2.1; let h := M2.2.2.2
  (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)

lemma T_poly_comp (u v s : ℤ) (M1 M2 : ℤ × ℤ × ℤ × ℤ) :
    let a := M1.1; let b := M1.2.1; let c := M1.2.2.1; let d := M1.2.2.2
    let e := M2.1; let f := M2.2.1; let g := M2.2.2.1; let h := M2.2.2.2
    T_U u v s (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) =
      T_U (T_U u v s a b c d) (T_V u v s a b c d) (T_S u v s a b c d) e f g h ∧
    T_V u v s (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) =
      T_V (T_U u v s a b c d) (T_V u v s a b c d) (T_S u v s a b c d) e f g h ∧
    T_S u v s (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) =
      T_S (T_U u v s a b c d) (T_V u v s a b c d) (T_S u v s a b c d) e f g h := by
  dsimp only
  constructor
  · simp only [T_U, T_V, T_S]; ring
  constructor
  · simp only [T_U, T_V, T_S]; ring
  · simp only [T_U, T_V, T_S]; ring

lemma MatReduce.comp {K : ℕ} {u v s u1 v1 s1 u2 v2 s2 : ℤ}
    (h1 : MatReduce K u v s u1 v1 s1) (h2 : MatReduce K u1 v1 s1 u2 v2 s2) :
    MatReduce K u v s u2 v2 s2 := by
  obtain ⟨a, b, c, d, hd1, h1u, h1v, h1s⟩ := h1
  obtain ⟨e, f, g, h, hd2, h2u, h2v, h2s⟩ := h2
  let M1 : ℤ × ℤ × ℤ × ℤ := (a, b, c, d)
  let M2 : ℤ × ℤ × ℤ × ℤ := (e, f, g, h)
  let Mc := matMul M1 M2
  have hMc : Mc = (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h) := rfl
  have hpoly := T_poly_comp u v s M1 M2
  have hdet : Odd (Mc.1 * Mc.2.2.2 - Mc.2.1 * Mc.2.2.1) := by
    have hval : Mc.1 * Mc.2.2.2 - Mc.2.1 * Mc.2.2.1 =
        (a * d - b * c) * (e * h - f * g) := by
      simp [Mc, matMul, M1, M2]; ring
    rw [hval]
    exact Odd.mul hd1 hd2
  refine ⟨Mc.1, Mc.2.1, Mc.2.2.1, Mc.2.2.2, hdet, ?_, ?_, ?_⟩
  · have := hpoly.1
    simp only [Mc, matMul, M1, M2] at this ⊢
    rw [this]
    -- T_U(u1,v1,s1, e f g h) cast equals u2
    exact (T_U_congr (K := K) h1u h1v h1s).trans h2u
  · have := hpoly.2.1
    simp only [Mc, matMul, M1, M2] at this ⊢
    rw [this]
    exact (T_V_congr (K := K) h1u h1v h1s).trans h2v
  · have := hpoly.2.2
    simp only [Mc, matMul, M1, M2] at this ⊢
    rw [this]
    exact (T_S_congr (K := K) h1u h1v h1s).trans h2s


lemma zmod2_eq_zero_of_dvd {z : ℤ} (h : (2 : ℤ) ∣ z) : (z : ZMod (2^1)) = 0 := by
  have h0 : ((z - 0 : ℤ) : ZMod (2^1)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using h)
  simpa using h0

lemma zmod2_eq_one_of_dvd_sub_one {z : ℤ} (h : (2 : ℤ) ∣ z - 1) : (z : ZMod (2^1)) = 1 := by
  have h0 : ((z - 1 : ℤ) : ZMod (2^1)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  have h1 : (z : ZMod (2^1)) - 1 = 0 := by simpa using h0
  exact sub_eq_zero.mp h1

lemma matReduce_one_even (u v s : ℤ) (hv : Odd v) (he : Even (u * s)) :
    MatReduce 1 u v s 0 1 0 := by
  obtain ⟨kv, rfl⟩ := hv
  rcases Int.even_or_odd u with ⟨ku, rfl⟩ | ⟨ku, rfl⟩
  · rcases Int.even_or_odd s with ⟨ks, rfl⟩ | ⟨ks, rfl⟩
    · refine ⟨1, 0, 0, 1, by norm_num, ?_, ?_, ?_⟩
      · apply zmod2_eq_zero_of_dvd; simp only [T_U]; omega
      · apply zmod2_eq_one_of_dvd_sub_one; simp only [T_V]; omega
      · apply zmod2_eq_zero_of_dvd; simp only [T_S]; omega
    · refine ⟨1, 1, 0, 1, by norm_num, ?_, ?_, ?_⟩
      · apply zmod2_eq_zero_of_dvd; simp only [T_U]; omega
      · apply zmod2_eq_one_of_dvd_sub_one; simp only [T_V]; omega
      · apply zmod2_eq_zero_of_dvd; simp only [T_S]; omega
  · rcases Int.even_or_odd s with ⟨ks, rfl⟩ | ⟨ks, rfl⟩
    · refine ⟨1, 0, 1, 1, by norm_num, ?_, ?_, ?_⟩
      · apply zmod2_eq_zero_of_dvd; simp only [T_U]; omega
      · apply zmod2_eq_one_of_dvd_sub_one; simp only [T_V]; omega
      · apply zmod2_eq_zero_of_dvd; simp only [T_S]; omega
    · exfalso
      obtain ⟨m, hm⟩ := he
      have hodd : (2 * ku + 1) * (2 * ks + 1) = 2 * (2 * ku * ks + ku + ks) + 1 := by ring
      rw [hodd] at hm
      omega

lemma matReduce_one_odd (u v s : ℤ) (hv : Odd v) (ho : Odd (u * s)) :
    MatReduce 1 u v s 1 1 1 := by
  obtain ⟨kv, rfl⟩ := hv
  rcases Int.even_or_odd u with ⟨ku, rfl⟩ | ⟨ku, rfl⟩
  · exfalso
    obtain ⟨m, hm⟩ := ho
    have h : (ku + ku) * s = 2 * (ku * s) := by ring
    rw [h] at hm
    omega
  · rcases Int.even_or_odd s with ⟨ks, rfl⟩ | ⟨ks, rfl⟩
    · exfalso
      obtain ⟨m, hm⟩ := ho
      have h : (2 * ku + 1) * (ks + ks) = 2 * ((2 * ku + 1) * ks) := by ring
      rw [h] at hm
      omega
    · refine ⟨1, 0, 0, 1, by norm_num, ?_, ?_, ?_⟩
      · apply zmod2_eq_one_of_dvd_sub_one; simp only [T_U]; omega
      · apply zmod2_eq_one_of_dvd_sub_one; simp only [T_V]; omega
      · apply zmod2_eq_one_of_dvd_sub_one; simp only [T_S]; omega

lemma matReduce_one (u v s : ℤ) (hv : Odd v) :
    (Even (u * s) → MatReduce 1 u v s 0 1 0) ∧
    (Odd (u * s) → MatReduce 1 u v s 1 1 1) :=
  ⟨matReduce_one_even u v s hv, matReduce_one_odd u v s hv⟩

lemma pow_two_dvd_pow_two {a b : ℕ} (h : a ≤ b) : ((2 : ℤ) ^ a) ∣ ((2 : ℤ) ^ b) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨(2 : ℤ) ^ c, by rw [pow_add]⟩


lemma matReduce_step {K : ℕ} (hK : 1 ≤ K) {u v s u0 s0 : ℤ}
    (ih : MatReduce K u v s u0 1 s0) :
    MatReduce (K + 1) u v s u0 1 s0 := by
  obtain ⟨a, b, c, d, hdet, hU0, hV0, hS0⟩ := ih
  let q : ℤ := (2 : ℤ) ^ K
  let M : ℤ := (2 : ℤ) ^ (K + 1)
  let U1 : ℤ := T_U u v s a b c d
  let V1 : ℤ := T_V u v s a b c d
  let S1 : ℤ := T_S u v s a b c d
  have hU1u0 : q ∣ U1 - u0 := by
    simpa [U1, q] using dvd_of_zmod_eq (K := K) hU0
  have hV1one : q ∣ V1 - 1 := by
    simpa [V1, q] using dvd_of_zmod_eq (K := K) hV0
  have hS1s0 : q ∣ S1 - s0 := by
    simpa [S1, q] using dvd_of_zmod_eq (K := K) hS0
  obtain ⟨β, hβ⟩ := hV1one
  -- hβ : V1 - 1 = q * β
  have hV1eq : V1 = 1 + q * β := by linarith
  let lam : ℤ := 1 - q * β
  have hlamodd : Odd lam := by
    let r : ℤ := (2 : ℤ) ^ (K - 1)
    have hq_eq : q = 2 * r := by
      dsimp [q, r]
      have hK' : K = (K - 1) + 1 := by omega
      calc (2 : ℤ) ^ K = (2 : ℤ) ^ ((K - 1) + 1) := congrArg (fun n : ℕ => (2 : ℤ) ^ n) hK'
        _ = (2 : ℤ) ^ (K - 1) * 2 := pow_succ _ _
        _ = 2 * (2 : ℤ) ^ (K - 1) := by ring
    refine ⟨-(r * β), ?_⟩
    dsimp [lam]
    rw [hq_eq]
    ring
  let U2 : ℤ := T_U U1 V1 S1 lam 0 0 1
  let V2 : ℤ := T_V U1 V1 S1 lam 0 0 1
  let S2 : ℤ := T_S U1 V1 S1 lam 0 0 1
  have hU2val : U2 = U1 * lam ^ 2 := by simp [U2, T_U]
  have hV2val : V2 = V1 * lam := by simp [V2, T_V]
  have hS2val : S2 = S1 := by simp [S2, T_S]
  -- key divisibilities
  have hMq_eq : M = 2 * q := by
    dsimp [M, q]
    rw [pow_succ]
    ring
  have hM_dvd_q2 : M ∣ q ^ 2 := by
    dsimp [M, q]
    rw [sq, ← pow_add]
    exact pow_two_dvd_pow_two (by omega : K + 1 ≤ K + K)
  have hM_dvd_V2_sub : M ∣ V2 - 1 := by
    obtain ⟨αq, hαq⟩ := hM_dvd_q2
    refine ⟨-(αq * β ^ 2), ?_⟩
    rw [hV2val, hV1eq]
    dsimp [lam]
    have h1 : (1 + q * β) * (1 - q * β) - 1 = -(q ^ 2 * β ^ 2) := by ring
    rw [h1, hαq]
    ring
  have hU2u0 : q ∣ U2 - u0 := by
    obtain ⟨δ0, hδ0⟩ := hU1u0
    refine ⟨δ0 + U1 * (-2 * β + q * β ^ 2), ?_⟩
    rw [hU2val]
    have hlam : lam ^ 2 - 1 = q * (-2 * β + q * β ^ 2) := by
      dsimp [lam]; ring
    calc U1 * lam ^ 2 - u0 = (U1 - u0) + U1 * (lam ^ 2 - 1) := by ring
      _ = q * δ0 + U1 * (q * (-2 * β + q * β ^ 2)) := by rw [hδ0, hlam]
      _ = q * (δ0 + U1 * (-2 * β + q * β ^ 2)) := by ring
  obtain ⟨δ, hδ⟩ := hU2u0
  obtain ⟨ε, hε⟩ := hS1s0
  let τ : ℤ := -δ
  let ρ : ℤ := -ε
  let σ : ℤ := q * τ
  let σ' : ℤ := q * ρ
  let U3 : ℤ := T_U U2 V2 S2 1 0 σ 1
  let V3 : ℤ := T_V U2 V2 S2 1 0 σ 1
  let S3 : ℤ := T_S U2 V2 S2 1 0 σ 1
  let U4 : ℤ := T_U U3 V3 S3 1 σ' 0 1
  let V4 : ℤ := T_V U3 V3 S3 1 σ' 0 1
  let S4 : ℤ := T_S U3 V3 S3 1 σ' 0 1
  -- intermediate MatReduce facts
  have h0 : MatReduce (K + 1) u v s U1 V1 S1 := ⟨a, b, c, d, hdet, rfl, rfl, rfl⟩
  have h1 : MatReduce (K + 1) U1 V1 S1 U2 V2 S2 :=
    ⟨lam, 0, 0, 1, by simpa using hlamodd, rfl, rfl, rfl⟩
  have h2 : MatReduce (K + 1) U2 V2 S2 U3 V3 S3 :=
    ⟨1, 0, σ, 1, by norm_num, rfl, rfl, rfl⟩
  have h3 : MatReduce (K + 1) U3 V3 S3 U4 V4 S4 :=
    ⟨1, σ', 0, 1, by norm_num, rfl, rfl, rfl⟩
  have hcomp : MatReduce (K + 1) u v s U4 V4 S4 :=
    ((h0.comp h1).comp h2).comp h3
  -- divisibility for final triple
  have hV3_1 : M ∣ V3 - 1 := by
    obtain ⟨αV, hαV⟩ := hM_dvd_V2_sub
    have hV3val : V3 = V2 + 2 * S2 * σ := by simp only [V3, T_V]; ring
    refine ⟨αV + S2 * τ, ?_⟩
    rw [hV3val]
    dsimp only [σ]
    have h2 : 2 * S2 * (q * τ) = M * (S2 * τ) := by rw [hMq_eq]; ring
    rw [show V2 + 2 * S2 * (q * τ) - 1 = (V2 - 1) + 2 * S2 * (q * τ) by ring, hαV, h2]
    ring
  have hU3u0 : M ∣ U3 - u0 := by
    obtain ⟨αV, hαV⟩ := hM_dvd_V2_sub
    obtain ⟨αq, hαq⟩ := hM_dvd_q2
    have hU3val : U3 = U2 + V2 * σ + S2 * σ ^ 2 := by simp only [U3, T_U]; ring
    refine ⟨-(q * δ * αV) + S2 * δ ^ 2 * αq, ?_⟩
    rw [hU3val]
    dsimp only [σ, τ]
    have hV2eqM : V2 = 1 + M * αV := by linarith
    have hU2eq : U2 = u0 + q * δ := by linarith
    rw [hU2eq, hV2eqM, show (q * -δ) ^ 2 = q ^ 2 * δ ^ 2 by ring, hαq]
    ring
  have hV4_1 : M ∣ V4 - 1 := by
    obtain ⟨αV3, hαV3⟩ := hV3_1
    have hV4val : V4 = V3 + 2 * U3 * σ' := by simp only [V4, T_V]; ring
    refine ⟨αV3 + U3 * ρ, ?_⟩
    rw [hV4val]
    dsimp only [σ']
    have h2 : 2 * U3 * (q * ρ) = M * (U3 * ρ) := by rw [hMq_eq]; ring
    rw [show V3 + 2 * U3 * (q * ρ) - 1 = (V3 - 1) + 2 * U3 * (q * ρ) by ring, hαV3, h2]
    ring
  have hS4s0 : M ∣ S4 - s0 := by
    obtain ⟨αV3, hαV3⟩ := hV3_1
    obtain ⟨αq, hαq⟩ := hM_dvd_q2
    have hS4val : S4 = S3 + V3 * σ' + U3 * σ' ^ 2 := by simp only [S4, T_S]; ring
    have hS3val : S3 = S1 := by rw [show S3 = S2 by simp only [S3, T_S]; ring, hS2val]
    refine ⟨-(q * ε * αV3) + U3 * ε ^ 2 * αq, ?_⟩
    rw [hS4val, hS3val, show S1 + V3 * σ' + U3 * σ' ^ 2 - s0 =
      (S1 - s0) + V3 * σ' + U3 * σ' ^ 2 by ring, hε]
    dsimp only [σ', ρ]
    have hV3eqM : V3 = 1 + M * αV3 := by linarith
    rw [hV3eqM, show (q * (-ε)) ^ 2 = q ^ 2 * ε ^ 2 by ring, hαq]
    ring
  have hU4val : U4 = U3 := by simp only [U4, T_U]; ring
  refine hcomp.congr ?_ ?_ ?_
  · exact zmod_eq_of_dvd_sub (by simpa [hU4val, M] using hU3u0)
  · exact zmod_eq_of_dvd_sub (by simpa [M] using hV4_1)
  · exact zmod_eq_of_dvd_sub (by simpa [M] using hS4s0)


theorem matReduce_classification (K : ℕ) (hK : 1 ≤ K) (u v s : ℤ) (hv : Odd v) :
    (Even (u * s) → MatReduce K u v s 0 1 0) ∧
    (Odd (u * s) → MatReduce K u v s 1 1 1) := by
  exact Nat.le_induction (m := 1)
    (P := fun K _ => ∀ u v s : ℤ, Odd v →
      (Even (u * s) → MatReduce K u v s 0 1 0) ∧
      (Odd (u * s) → MatReduce K u v s 1 1 1))
    (fun u v s hv => matReduce_one u v s hv)
    (fun K hK ih u v s hv => by
      refine ⟨fun he => ?_, fun ho => ?_⟩
      · exact matReduce_step hK (ih u v s hv |>.1 he)
      · exact matReduce_step hK (ih u v s hv |>.2 ho))
    K hK u v s hv

theorem binForm_classification (K : ℕ) (hK : 1 ≤ K) (u v s : ℤ) (hv : Odd v) :
    (Even (u * s) → FormEquiv K u v s 0 1 0) ∧
    (Odd (u * s) → FormEquiv K u v s 1 1 1) := by
  obtain ⟨h1, h2⟩ := matReduce_classification K hK u v s hv
  exact ⟨fun he => FormEquiv.of_matReduce (h1 he), fun ho => FormEquiv.of_matReduce (h2 ho)⟩

lemma addOrderOf_two_nsmul_eq_of_pow {G : Type*} [AddCommGroup G] {y : G} {s : ℕ}
    (hy : addOrderOf y = 2 ^ s) : addOrderOf (2 • y) = 2 ^ (s - 1) := by
  by_cases hs0 : s = 0
  · subst hs0
    have hy1 : addOrderOf y = 1 := by simpa using hy
    have hy0 : y = 0 := AddMonoid.addOrderOf_eq_one_iff.mp hy1
    rw [hy0, nsmul_zero, addOrderOf_zero]
    norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    by_cases hk : k = 0
    · subst hk
      have hy2 : addOrderOf y = 2 := by simpa using hy
      have hzero : 2 • y = 0 := by
        have := addOrderOf_nsmul_eq_zero y
        rwa [hy2] at this
      rw [hzero, addOrderOf_zero]
      norm_num
    · have hkill : 2 ^ (k + 1 - 1) • (2 • y) = 0 := by
        rw [show k + 1 - 1 = k by omega, ← mul_nsmul']
        have h : 2 ^ k * 2 = 2 ^ (k + 1) := by ring
        rw [h]
        have := addOrderOf_nsmul_eq_zero y
        rwa [hy] at this
      have hne : 2 ^ ((k + 1 - 1) - 1) • (2 • y) ≠ 0 := by
        have hk1 : ((k + 1 - 1) - 1) = k - 1 := by omega
        rw [hk1, ← mul_nsmul']
        have h : 2 ^ (k - 1) * 2 = 2 ^ k := by
          conv_rhs => rw [show k = (k - 1) + 1 by omega]
          rw [pow_succ]
        rw [h]
        intro h0
        have hdvd : addOrderOf y ∣ 2 ^ k := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0
        rw [hy] at hdvd
        have hle : 2 ^ (k + 1) ≤ 2 ^ k := Nat.le_of_dvd (pow_pos (by norm_num) k) hdvd
        have hlt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      have := addOrderOf_eq_prime_pow Nat.prime_two (K := k + 1 - 1) hkill hne
      simpa using this

lemma addOrderOf_polar_dvd_addOrderOf {A : Type*} [AddCommGroup A] {q : A → QZ}
    (hq : IsQuadraticForm q) (x y : A) :
    addOrderOf (polar q x y) ∣ addOrderOf y := by
  have h : addOrderOf y • polar q x y = 0 := by
    rw [← hq.polar_nsmul_right, addOrderOf_nsmul_eq_zero, hq.polar_zero_right]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr h

lemma addOrderOf_two_q_dvd {A : Type*} [AddCommGroup A] {q : A → QZ}
    (hq : IsQuadraticForm q) {x : A} {K : ℕ} (hK : 1 ≤ K)
    (hdvd : addOrderOf (q x) ∣ 2 ^ K) :
    addOrderOf (2 • q x) ∣ 2 ^ (K - 1) := by
  have h : 2 ^ (K - 1) • (2 • q x) = 0 := by
    rw [← mul_nsmul']
    have hpow : 2 ^ (K - 1) * 2 = 2 ^ K := by
      conv_rhs => rw [show K = (K - 1) + 1 by omega]
      rw [pow_succ]
    rw [hpow]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr h

lemma exists_polar_order_eq_of_full_order {A : Type*} [AddCommGroup A] [Fintype A]
    {q : A → QZ} (hq : IsFiniteMetricGroup q) {K : ℕ} (hK : 0 < K) {z : A}
    (hz : addOrderOf z = 2 ^ K) (hkill : ∀ w : A, 2 ^ K • w = 0) :
    ∃ y : A, addOrderOf (polar q z y) = 2 ^ K := by
  by_contra h
  push_neg at h
  have hdvd : ∀ y, addOrderOf (polar q z y) ∣ 2 ^ (K - 1) := by
    intro y
    have hkillb : 2 ^ K • polar q z y = 0 := by
      rw [← hq.1.polar_nsmul_right, hkill y, hq.1.polar_zero_right]
    have hd : addOrderOf (polar q z y) ∣ 2 ^ K := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hkillb
    obtain ⟨e, he_le, heq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hene : e ≠ K := by
      intro h'; apply h y; rw [heq, h']
    have hle' : e ≤ K - 1 := by omega
    rw [heq]
    exact pow_dvd_pow 2 hle'
  have hrad : 2 ^ (K - 1) • z = 0 := by
    apply hq.2
    intro y
    rw [hq.1.polar_nsmul_left]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (hdvd y)
  have hdvd_z : addOrderOf z ∣ 2 ^ (K - 1) := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hrad
  rw [hz] at hdvd_z
  have hle := Nat.le_of_dvd (pow_pos (by norm_num) (K - 1)) hdvd_z
  have hlt : 2 ^ (K - 1) < 2 ^ K := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

lemma addOrderOf_polar_add_eq {A : Type*} [AddCommGroup A] {q : A → QZ}
    (hq : IsQuadraticForm q) {K : ℕ} (hK : 2 ≤ K) {x y : A}
    (hx : addOrderOf (polar q x x) ∣ 2 ^ (K - 2))
    (hy : addOrderOf (polar q y y) ∣ 2 ^ (K - 2))
    (hxy : addOrderOf (polar q x y) = 2 ^ K) :
    addOrderOf (polar q (x + y) (x + y)) = 2 ^ (K - 1) := by
  rw [hq.polar_add_self]
  have hK1 : 1 ≤ K - 1 := by omega
  have hkill : 2 ^ (K - 1) • (polar q x x + 2 • polar q x y + polar q y y) = 0 := by
    rw [nsmul_add, nsmul_add]
    have hx0 : 2 ^ (K - 1) • polar q x x = 0 := by
      have hd : addOrderOf (polar q x x) ∣ 2 ^ (K - 1) :=
        dvd_trans hx (pow_dvd_pow 2 (by omega : K - 2 ≤ K - 1))
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hd
    have hy0 : 2 ^ (K - 1) • polar q y y = 0 := by
      have hd : addOrderOf (polar q y y) ∣ 2 ^ (K - 1) :=
        dvd_trans hy (pow_dvd_pow 2 (by omega : K - 2 ≤ K - 1))
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hd
    have hc0 : 2 ^ (K - 1) • (2 • polar q x y) = 0 := by
      rw [← mul_nsmul']
      have hpow : 2 ^ (K - 1) * 2 = 2 ^ K := by
        conv_rhs => rw [show K = (K - 1) + 1 by omega]
        rw [pow_succ]
      rw [hpow]
      have := addOrderOf_nsmul_eq_zero (polar q x y)
      rwa [hxy] at this
    rw [hx0, hy0, hc0]
    simp
  have hne : 2 ^ ((K - 1) - 1) • (polar q x x + 2 • polar q x y + polar q y y) ≠ 0 := by
    intro h0
    have hKsub : (K - 1) - 1 = K - 2 := by omega
    rw [hKsub, nsmul_add, nsmul_add] at h0
    have hx0 : 2 ^ (K - 2) • polar q x x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hx
    have hy0 : 2 ^ (K - 2) • polar q y y = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hy
    rw [hx0, hy0, zero_add, add_zero] at h0
    have hc : 2 ^ (K - 2) • (2 • polar q x y) = 0 := h0
    rw [← mul_nsmul'] at hc
    have hpow : 2 ^ (K - 2) * 2 = 2 ^ (K - 1) := by
      conv_rhs => rw [show K - 1 = (K - 2) + 1 by omega]
      rw [pow_succ]
    rw [hpow] at hc
    have hdvd : addOrderOf (polar q x y) ∣ 2 ^ (K - 1) :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr hc
    rw [hxy] at hdvd
    have hle : 2 ^ K ≤ 2 ^ (K - 1) := Nat.le_of_dvd (pow_pos (by norm_num) (K - 1)) hdvd
    have hlt : 2 ^ (K - 1) < 2 ^ K := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  exact addOrderOf_eq_prime_pow Nat.prime_two (K := K - 1) hkill hne


/-! ## C-block splitting -/


lemma Cblock_eq {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ} (hq : IsQuadraticForm q)
    {x : A} {r : ℕ} {u : ℤ}
    (hxord : addOrderOf x = 2 ^ r)
    (hqu : q x = (((u : ℝ) / ((2 : ℝ) ^ (r + 1))) : QZ)) :
    ∀ t : ZMod (2 ^ r),
      q ((zmodEquivZmultiples Nat.prime_two hxord t).1) = Block2.form (Block2.C r u) t := by
  intro t
  rw [zmodEquivZmultiples_apply Nat.prime_two hxord t]
  rw [hq.quad_nsmul t.val x, hqu]
  change t.val ^ 2 • ((((u : ℝ) / ((2 : ℝ) ^ (r + 1))) : QZ)) =
      ((((u * (t.val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1))) : QZ)
  rw [QZ.nsmul_coe_div2 (t.val ^ 2) u (r + 1)]
  congr 1

lemma split_C_of_full {A : Type*} [AddCommGroup A] [Fintype A]
    {q : A → QZ} (hq : IsFiniteMetricGroup q)
    (hA : ∀ x : A, ∃ n : ℕ, 2 ^ n • x = 0)
    {x : A} {r : ℕ} (hxord : addOrderOf x = 2 ^ r)
    (hqxord : addOrderOf (q x) = 2 ^ (r + 1)) :
    ∃ u : ℤ, Odd u ∧
      let C := AddSubgroup.zmultiples x
      let D := (polarHom q hq.1 x).ker
      C ⊔ D = ⊤ ∧ Disjoint C D ∧
      (∀ a ∈ C, ∀ b ∈ D, polar q a b = 0) ∧
      IsFiniteMetricGroup (fun y : D => q y.1) ∧
      (∀ y : D, ∃ n : ℕ, 2 ^ n • y = 0) ∧
      (∃ eC : C ≃+ ZMod (2 ^ r), ∀ c : C,
        q c.1 = Block2.form (Block2.C r u) (eC c)) ∧
      Fintype.card C = 2 ^ r := by
  classical
  have hrpos : 0 < r := by
    by_contra h
    have hr0 : r = 0 := Nat.eq_zero_of_not_pos h
    subst hr0
    have hx1 : addOrderOf x = 1 := by simpa using hxord
    have hx0 : x = 0 := AddMonoid.addOrderOf_eq_one_iff.mp hx1
    rw [hx0, hq.1.map_zero, addOrderOf_zero] at hqxord
    norm_num at hqxord
  have hbxxord : addOrderOf (polar q x x) = 2 ^ r := by
    rw [hq.1.polar_self]
    exact QZ.addOrderOf_two_nsmul_eq hqxord
  obtain ⟨u, hu_notdvd, hqu⟩ :=
    QZ.exists_int_div_of_addOrderOf_eq Nat.prime_two (by omega : 0 < r + 1) hqxord
  have huodd : Odd u := odd_iff_not_dvd_two_int.mpr hu_notdvd
  refine ⟨u, huodd, ?_⟩
  intro C D
  have hxkill : 2 ^ r • x = 0 := by
    simpa [hxord] using addOrderOf_nsmul_eq_zero x
  have memD : ∀ d : A, d ∈ D ↔ polar q x d = 0 := by
    intro d
    simp [D, polarHom]
  have hsup : C ⊔ D = ⊤ := by
    rw [AddSubgroup.eq_top_iff']
    intro a
    have hxa_kill : 2 ^ r • polar q x a = 0 := by
      rw [← hq.1.polar_nsmul_left, hxkill, hq.1.polar_zero_left]
    obtain ⟨t, ht⟩ :=
      QZ.exists_int_smul_eq_of_addOrderOf_eq (p := 2) (K := r) Nat.prime_two hrpos hbxxord hxa_kill
    refine AddSubgroup.mem_sup.mpr ⟨t • x, ?_, a - t • x, ?_, ?_⟩
    · exact AddSubgroup.mem_zmultiples_iff.mpr ⟨t, rfl⟩
    · rw [memD]
      have hpol : polar q x (a - t • x) =
          polar q x a - polar q x (t • x) := by
        rw [show a - t • x = a + (-(t • x)) by abel]
        rw [hq.1.polar_add_right, hq.1.polar_neg_right]
        abel
      rw [hpol, hq.1.polar_zsmul_right, ht, sub_self]
    · abel
  have hdisj : Disjoint C D := by
    rw [disjoint_iff_inf_le]
    intro x0 hx0
    rw [AddSubgroup.mem_inf] at hx0
    obtain ⟨hxC, hxD⟩ := hx0
    rw [AddSubgroup.mem_zmultiples_iff] at hxC
    obtain ⟨t, rfl⟩ := hxC
    have hzero : polar q x (t • x) = 0 := (memD _).mp hxD
    rw [hq.1.polar_zsmul_right] at hzero
    have hdvd_b : ((addOrderOf (polar q x x) : ℕ) : ℤ) ∣ t :=
      (addOrderOf_dvd_iff_zsmul_eq_zero (x := polar q x x) (i := t)).mpr hzero
    have hdvd : ((2 ^ r : ℕ) : ℤ) ∣ t := by simpa [hbxxord] using hdvd_b
    have htx : t • x = 0 := by
      apply (addOrderOf_dvd_iff_zsmul_eq_zero (x := x) (i := t)).mp
      simpa [hxord] using hdvd
    exact AddSubgroup.mem_bot.mpr htx
  have horth : ∀ a ∈ C, ∀ b ∈ D, polar q a b = 0 := by
    intro a ha b hb
    rw [AddSubgroup.mem_zmultiples_iff] at ha
    obtain ⟨t, rfl⟩ := ha
    rw [hq.1.polar_zsmul_left]
    have hb' : polar q x b = 0 := (memD _).mp hb
    rw [hb', zsmul_zero]
  have hqD : IsFiniteMetricGroup (fun y : D => q y.1) :=
    ⟨isQuadraticForm_restrict hq.1 D,
     isNonDegenerate_restrict_right hq.1 hq.2 hsup horth⟩
  have hAD : ∀ y : D, ∃ n : ℕ, 2 ^ n • y = 0 := by
    intro y
    obtain ⟨n, hn⟩ := hA y.1
    refine ⟨n, ?_⟩
    apply Subtype.ext
    simpa using hn
  have hCblock : ∃ eC : C ≃+ ZMod (2 ^ r), ∀ c : C,
      q c.1 = Block2.form (Block2.C r u) (eC c) := by
    let eC0 := zmodEquivZmultiples (p := 2) (K := r) Nat.prime_two hxord
    refine ⟨eC0.symm, fun c => ?_⟩
    have hc : (eC0 (eC0.symm c)).1 = c.1 := by rw [AddEquiv.apply_symm_apply]
    have h := Cblock_eq (q := q) hq.1 hxord hqu (eC0.symm c)
    simpa [eC0, hc] using h
  have hcardC : Fintype.card C = 2 ^ r := by
    dsimp [C]
    rw [Fintype.card_zmultiples, hxord]
  exact ⟨hsup, hdisj, horth, hqD, hAD, hCblock, hcardC⟩


/-! ## E/F-block splitting -/


lemma odd_four_mul_sub_sq {u v s : ℤ} (hv : Odd v) : Odd (4 * u * s - v ^ 2) := by
  obtain ⟨k, rfl⟩ := hv
  refine ⟨2 * u * s - 2 * k ^ 2 - 2 * k - 1, by ring⟩

lemma gram_unique {K : ℕ} {u v s : ℤ} (hv : Odd v) {a c : ZMod (2 ^ K)}
    (h1 : (((2 * u : ℤ) : ZMod (2 ^ K)) * a + (v : ZMod (2 ^ K)) * c = 0))
    (h2 : ((v : ZMod (2 ^ K)) * a + (((2 * s : ℤ) : ZMod (2 ^ K))) * c = 0)) :
    a = 0 ∧ c = 0 := by
  classical
  have hDodd : Odd (4 * u * s - v ^ 2) := odd_four_mul_sub_sq hv
  have hDndvd : ¬ ((2 : ℤ) ∣ (4 * u * s - v ^ 2)) := odd_iff_not_dvd_two_int.mp hDodd
  let t : ℤ := Classical.choose (exists_int_mul_sub_dvd_of_not_dvd_prime_pow (p := 2) (K := K)
    Nat.prime_two (u := 4 * u * s - v ^ 2) (v := 1) hDndvd)
  have ht : (2 : ℤ) ^ K ∣ t * (4 * u * s - v ^ 2) - 1 :=
    Classical.choose_spec (exists_int_mul_sub_dvd_of_not_dvd_prime_pow (p := 2) (K := K)
      Nat.prime_two (u := 4 * u * s - v ^ 2) (v := 1) hDndvd)
  have htZ : ((t : ZMod (2 ^ K)) * ((4 * u * s - v ^ 2 : ℤ) : ZMod (2 ^ K))) = 1 := by
    have hcast : (((t * (4 * u * s - v ^ 2) - 1 : ℤ)) : ZMod (2 ^ K)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ht
    have : (((t * (4 * u * s - v ^ 2) - 1 : ℤ)) : ZMod (2 ^ K)) =
        (t : ZMod (2 ^ K)) * ((4 * u * s - v ^ 2 : ℤ) : ZMod (2 ^ K)) - 1 := by
      push_cast
      ring
    rw [this] at hcast
    exact sub_eq_zero.mp hcast
  have hDa : ((4 * u * s - v ^ 2 : ℤ) : ZMod (2 ^ K)) * a = 0 := by
    calc ((4 * u * s - v ^ 2 : ℤ) : ZMod (2 ^ K)) * a
        = ((2 * s : ℤ) : ZMod (2 ^ K)) *
            ((((2 * u : ℤ) : ZMod (2 ^ K)) * a + (v : ZMod (2 ^ K)) * c)) -
          (v : ZMod (2 ^ K)) *
            (((v : ZMod (2 ^ K)) * a + (((2 * s : ℤ) : ZMod (2 ^ K))) * c)) := by
            push_cast
            ring
      _ = 0 := by rw [h1, h2]; ring
  have hDc : ((4 * u * s - v ^ 2 : ℤ) : ZMod (2 ^ K)) * c = 0 := by
    calc ((4 * u * s - v ^ 2 : ℤ) : ZMod (2 ^ K)) * c
        = (((2 * u : ℤ) : ZMod (2 ^ K))) *
            (((v : ZMod (2 ^ K)) * a + (((2 * s : ℤ) : ZMod (2 ^ K))) * c)) -
          (v : ZMod (2 ^ K)) *
            ((((2 * u : ℤ) : ZMod (2 ^ K)) * a + (v : ZMod (2 ^ K)) * c)) := by
            push_cast
            ring
      _ = 0 := by rw [h1, h2]; ring
  constructor
  · have h := congrArg (fun z => (t : ZMod (2 ^ K)) * z) hDa
    rw [mul_zero] at h
    calc a = (1 : ZMod (2 ^ K)) * a := by rw [one_mul]
      _ = ((t : ZMod (2 ^ K)) * ((4 * u * s - v ^ 2 : ℤ) : ZMod (2 ^ K))) * a := by rw [htZ]
      _ = (t : ZMod (2 ^ K)) * (((4 * u * s - v ^ 2 : ℤ) : ZMod (2 ^ K)) * a) := by rw [mul_assoc]
      _ = 0 := h
  · have h := congrArg (fun z => (t : ZMod (2 ^ K)) * z) hDc
    rw [mul_zero] at h
    calc c = (1 : ZMod (2 ^ K)) * c := by rw [one_mul]
      _ = ((t : ZMod (2 ^ K)) * ((4 * u * s - v ^ 2 : ℤ) : ZMod (2 ^ K))) * c := by rw [htZ]
      _ = (t : ZMod (2 ^ K)) * (((4 * u * s - v ^ 2 : ℤ) : ZMod (2 ^ K)) * c) := by rw [mul_assoc]
      _ = 0 := h

lemma gram_solve {K : ℕ} {u v s : ℤ} (hv : Odd v) (r1 r2 : ZMod (2 ^ K)) :
    ∃ a c : ZMod (2 ^ K),
      ((((2 * u : ℤ) : ZMod (2 ^ K)) * a + (v : ZMod (2 ^ K)) * c = r1)) ∧
      ((v : ZMod (2 ^ K)) * a + (((2 * s : ℤ) : ZMod (2 ^ K))) * c = r2) := by
  classical
  have hDodd : Odd (4 * u * s - v ^ 2) := odd_four_mul_sub_sq hv
  have hDndvd : ¬ ((2 : ℤ) ∣ (4 * u * s - v ^ 2)) := odd_iff_not_dvd_two_int.mp hDodd
  let t : ℤ := Classical.choose (exists_int_mul_sub_dvd_of_not_dvd_prime_pow (p := 2) (K := K)
    Nat.prime_two (u := 4 * u * s - v ^ 2) (v := 1) hDndvd)
  have ht : (2 : ℤ) ^ K ∣ t * (4 * u * s - v ^ 2) - 1 :=
    Classical.choose_spec (exists_int_mul_sub_dvd_of_not_dvd_prime_pow (p := 2) (K := K)
      Nat.prime_two (u := 4 * u * s - v ^ 2) (v := 1) hDndvd)
  have htZ : ((t : ZMod (2 ^ K)) * ((4 * u * s - v ^ 2 : ℤ) : ZMod (2 ^ K))) = 1 := by
    have hcast : (((t * (4 * u * s - v ^ 2) - 1 : ℤ)) : ZMod (2 ^ K)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ht
    have : (((t * (4 * u * s - v ^ 2) - 1 : ℤ)) : ZMod (2 ^ K)) =
        (t : ZMod (2 ^ K)) * ((4 * u * s - v ^ 2 : ℤ) : ZMod (2 ^ K)) - 1 := by
      push_cast
      ring
    rw [this] at hcast
    exact sub_eq_zero.mp hcast
  let a : ZMod (2 ^ K) := (t : ZMod (2 ^ K)) *
    ((((2 * s : ℤ) : ZMod (2 ^ K))) * r1 - (v : ZMod (2 ^ K)) * r2)
  let c : ZMod (2 ^ K) := (t : ZMod (2 ^ K)) *
    (-(v : ZMod (2 ^ K)) * r1 + (((2 * u : ℤ) : ZMod (2 ^ K))) * r2)
  refine ⟨a, c, ?_, ?_⟩
  · dsimp [a, c]
    have htZ' : ((4 * u * s - v ^ 2 : ℤ) : ZMod (2 ^ K)) * (t : ZMod (2 ^ K)) = 1 := by
      rw [mul_comm]; exact htZ
    calc (((2 * u : ℤ) : ZMod (2 ^ K))) * ((t : ZMod (2 ^ K)) *
            ((((2 * s : ℤ) : ZMod (2 ^ K))) * r1 - (v : ZMod (2 ^ K)) * r2)) +
          (v : ZMod (2 ^ K)) * ((t : ZMod (2 ^ K)) *
            (-(v : ZMod (2 ^ K)) * r1 + (((2 * u : ℤ) : ZMod (2 ^ K))) * r2))
        = (t : ZMod (2 ^ K)) * (((4 * u * s - v ^ 2 : ℤ) : ZMod (2 ^ K)) * r1) := by
          push_cast
          ring
      _ = ((t : ZMod (2 ^ K)) * ((4 * u * s - v ^ 2 : ℤ) : ZMod (2 ^ K))) * r1 := by ring
      _ = r1 := by rw [htZ, one_mul]
  · dsimp [a, c]
    calc (v : ZMod (2 ^ K)) * ((t : ZMod (2 ^ K)) *
            ((((2 * s : ℤ) : ZMod (2 ^ K))) * r1 - (v : ZMod (2 ^ K)) * r2)) +
          (((2 * s : ℤ) : ZMod (2 ^ K))) * ((t : ZMod (2 ^ K)) *
            (-(v : ZMod (2 ^ K)) * r1 + (((2 * u : ℤ) : ZMod (2 ^ K))) * r2))
        = (t : ZMod (2 ^ K)) * (((4 * u * s - v ^ 2 : ℤ) : ZMod (2 ^ K)) * r2) := by
          push_cast
          ring
      _ = ((t : ZMod (2 ^ K)) * ((4 * u * s - v ^ 2 : ℤ) : ZMod (2 ^ K))) * r2 := by ring
      _ = r2 := by rw [htZ, one_mul]

noncomputable def zmodToA {A : Type*} [AddCommGroup A] (K : ℕ) (z : A) (hz : 2 ^ K • z = 0) :
    ZMod (2 ^ K) →+ A :=
  ZMod.lift (2 ^ K) ⟨zmultiplesHom A z, by
    have h := hz
    rw [← natCast_zsmul] at h
    simpa [zmultiplesHom] using h⟩

lemma zmodToA_apply {A : Type*} [AddCommGroup A] (K : ℕ) (z : A) (hz : 2 ^ K • z = 0)
    (a : ZMod (2 ^ K)) : zmodToA K z hz a = (a.val : ℕ) • z := by
  have hcast : (((a.val : ℕ) : ℤ) : ZMod (2 ^ K)) = a := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  conv_lhs => rw [← hcast]
  unfold zmodToA
  rw [ZMod.lift_coe]
  exact natCast_zsmul z a.val



lemma QZ.coe_div_add2 {K : ℕ} (A B : ℤ) :
    ((((A : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) + ((((B : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) =
      ((((A + B : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : ℝ) := by
  rw [← AddCircle.coe_add]
  congr 1
  push_cast
  ring

lemma QZ.coe_div_zero2 (K : ℕ) :
    (((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) = 0 := by
  simp

lemma polar_comb_z {A : Type*} [AddCommGroup A] {q : A → QZ} (hq : IsQuadraticForm q)
    {K : ℕ} {z y : A} {u v s : ℤ}
    (hzq : q z = (((u : ℝ) / ((2 : ℝ) ^ K)) : QZ))
    (hyq : q y = (((s : ℝ) / ((2 : ℝ) ^ K)) : QZ))
    (hzy : polar q z y = (((v : ℝ) / ((2 : ℝ) ^ K)) : QZ))
    (n m : ℤ) :
    polar q (n • z + m • y) z =
      ((((2 * u * n + v * m : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : QZ) := by
  rw [hq.polar_add_left, hq.polar_zsmul_left, hq.polar_zsmul_left]
  rw [hq.polar_self, hzq, hq.polar_symm y z, hzy]
  have h2 : 2 • (((u : ℝ) / ((2 : ℝ) ^ K)) : QZ) =
      ((((2 * u : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : QZ) := by
    rw [QZ.nsmul_coe_div2 2 u K]
    congr 2
    ring
  rw [h2, QZ.zsmul_coe_div2 n (2 * u) K, QZ.zsmul_coe_div2 m v K,
    QZ.coe_div_add2 (n * (2 * u)) (m * v)]
  congr 1
  ring

lemma polar_comb_y {A : Type*} [AddCommGroup A] {q : A → QZ} (hq : IsQuadraticForm q)
    {K : ℕ} {z y : A} {u v s : ℤ}
    (hzq : q z = (((u : ℝ) / ((2 : ℝ) ^ K)) : QZ))
    (hyq : q y = (((s : ℝ) / ((2 : ℝ) ^ K)) : QZ))
    (hzy : polar q z y = (((v : ℝ) / ((2 : ℝ) ^ K)) : QZ))
    (n m : ℤ) :
    polar q (n • z + m • y) y =
      ((((v * n + 2 * s * m : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : QZ) := by
  rw [hq.polar_add_left, hq.polar_zsmul_left, hq.polar_zsmul_left]
  rw [hzy, hq.polar_self, hyq]
  have h2 : 2 • (((s : ℝ) / ((2 : ℝ) ^ K)) : QZ) =
      ((((2 * s : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : QZ) := by
    rw [QZ.nsmul_coe_div2 2 s K]
    congr 2
    ring
  rw [h2, QZ.zsmul_coe_div2 n v K, QZ.zsmul_coe_div2 m (2 * s) K,
    QZ.coe_div_add2 (n * v) (m * (2 * s))]
  congr 1
  ring

noncomputable def phi2 {A : Type*} [AddCommGroup A] (K : ℕ) (z y : A)
    (hz : 2 ^ K • z = 0) (hy : 2 ^ K • y = 0) :
    ZMod (2 ^ K) × ZMod (2 ^ K) →+ A where
  toFun p := zmodToA K z hz p.1 + zmodToA K y hy p.2
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    abel

lemma phi2_apply {A : Type*} [AddCommGroup A] (K : ℕ) (z y : A)
    (hz : 2 ^ K • z = 0) (hy : 2 ^ K • y = 0) (p : ZMod (2 ^ K) × ZMod (2 ^ K)) :
    phi2 K z y hz hy p = (p.1.val : ℕ) • z + (p.2.val : ℕ) • y := by
  simp [phi2, zmodToA_apply]



lemma qz_eq_zero_of_zmod_eq_zero {K : ℕ} {Aexpr : ℤ}
    (h : (Aexpr : ZMod (2 ^ K)) = 0) :
    ((((Aexpr : ℝ) / ((2 : ℝ) ^ K)) : QZ)) = 0 := by
  have h0 := (QZ.coe_div_pow_eq_iff (p := 2) (K := K) Nat.prime_two
    (a := Aexpr) (b := 0)).mpr (by simpa using h)
  simpa using h0

lemma zmod_eq_zero_of_qz_eq_zero {K : ℕ} {Aexpr : ℤ}
    (h : ((((Aexpr : ℝ) / ((2 : ℝ) ^ K)) : QZ)) = 0) :
    (Aexpr : ZMod (2 ^ K)) = 0 := by
  have h0 : ((((Aexpr : ℝ) / ((2 : ℝ) ^ K)) : QZ)) =
      (((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : QZ)) := by simpa using h
  simpa using (QZ.coe_div_pow_eq_iff (p := 2) (K := K) Nat.prime_two).mp h0

lemma qz_eq_of_zmod_eq {K : ℕ} {A B : ℤ}
    (h : (A : ZMod (2 ^ K)) = (B : ZMod (2 ^ K))) :
    ((((A : ℝ) / ((2 : ℝ) ^ K)) : QZ)) = ((((B : ℝ) / ((2 : ℝ) ^ K)) : QZ)) :=
  (QZ.coe_div_pow_eq_iff (p := 2) (K := K) Nat.prime_two).mpr h

lemma phi2_polar_z_eq_zero {A : Type*} [AddCommGroup A] {q : A → QZ} (hq : IsQuadraticForm q)
    {K : ℕ} {z y : A} {u v s : ℤ}
    (hzq : q z = (((u : ℝ) / ((2 : ℝ) ^ K)) : QZ))
    (hyq : q y = (((s : ℝ) / ((2 : ℝ) ^ K)) : QZ))
    (hzy : polar q z y = (((v : ℝ) / ((2 : ℝ) ^ K)) : QZ))
    (hzkill : 2 ^ K • z = 0) (hykill : 2 ^ K • y = 0)
    (a c : ZMod (2 ^ K))
    (h : polar q (phi2 K z y hzkill hykill (a, c)) z = 0) :
    (((2 * u : ℤ) : ZMod (2 ^ K)) * a + (v : ZMod (2 ^ K)) * c = 0) := by
  rw [phi2_apply] at h
  have h' : polar q ((((a.val : ℕ) : ℤ) • z) + (((c.val : ℕ) : ℤ) • y)) z = 0 := by
    rw [natCast_zsmul, natCast_zsmul]
    exact h
  rw [polar_comb_z hq hzq hyq hzy (((a.val : ℕ) : ℤ)) (((c.val : ℕ) : ℤ))] at h'
  have hmod : (((2 * u * ((a.val : ℕ) : ℤ) + v * ((c.val : ℕ) : ℤ) : ℤ)) : ZMod (2 ^ K)) = 0 :=
    zmod_eq_zero_of_qz_eq_zero h'
  have hconv : (((2 * u * ((a.val : ℕ) : ℤ) + v * ((c.val : ℕ) : ℤ) : ℤ)) : ZMod (2 ^ K)) =
      (((2 * u : ℤ) : ZMod (2 ^ K)) * a + (v : ZMod (2 ^ K)) * c) := by
    push_cast
    rw [ZMod.natCast_zmod_val a, ZMod.natCast_zmod_val c]
  rwa [hconv] at hmod

lemma phi2_polar_y_eq_zero {A : Type*} [AddCommGroup A] {q : A → QZ} (hq : IsQuadraticForm q)
    {K : ℕ} {z y : A} {u v s : ℤ}
    (hzq : q z = (((u : ℝ) / ((2 : ℝ) ^ K)) : QZ))
    (hyq : q y = (((s : ℝ) / ((2 : ℝ) ^ K)) : QZ))
    (hzy : polar q z y = (((v : ℝ) / ((2 : ℝ) ^ K)) : QZ))
    (hzkill : 2 ^ K • z = 0) (hykill : 2 ^ K • y = 0)
    (a c : ZMod (2 ^ K))
    (h : polar q (phi2 K z y hzkill hykill (a, c)) y = 0) :
    ((v : ZMod (2 ^ K)) * a + ((2 * s : ℤ) : ZMod (2 ^ K)) * c = 0) := by
  rw [phi2_apply] at h
  have h' : polar q ((((a.val : ℕ) : ℤ) • z) + (((c.val : ℕ) : ℤ) • y)) y = 0 := by
    rw [natCast_zsmul, natCast_zsmul]
    exact h
  rw [polar_comb_y hq hzq hyq hzy (((a.val : ℕ) : ℤ)) (((c.val : ℕ) : ℤ))] at h'
  have hmod : (((v * ((a.val : ℕ) : ℤ) + 2 * s * ((c.val : ℕ) : ℤ) : ℤ)) : ZMod (2 ^ K)) = 0 :=
    zmod_eq_zero_of_qz_eq_zero h'
  have hconv : (((v * ((a.val : ℕ) : ℤ) + 2 * s * ((c.val : ℕ) : ℤ) : ℤ)) : ZMod (2 ^ K)) =
      ((v : ZMod (2 ^ K)) * a + ((2 * s : ℤ) : ZMod (2 ^ K)) * c) := by
    push_cast
    rw [ZMod.natCast_zmod_val a, ZMod.natCast_zmod_val c]
  rwa [hconv] at hmod

lemma phi2_eq_zero {A : Type*} [AddCommGroup A] {q : A → QZ} (hq : IsQuadraticForm q)
    {K : ℕ} {z y : A} {u v s : ℤ}
    (hzq : q z = (((u : ℝ) / ((2 : ℝ) ^ K)) : QZ))
    (hyq : q y = (((s : ℝ) / ((2 : ℝ) ^ K)) : QZ))
    (hzy : polar q z y = (((v : ℝ) / ((2 : ℝ) ^ K)) : QZ))
    (hv : Odd v)
    (hzkill : 2 ^ K • z = 0) (hykill : 2 ^ K • y = 0)
    (p : ZMod (2 ^ K) × ZMod (2 ^ K))
    (h : phi2 K z y hzkill hykill p = 0) : p = 0 := by
  obtain ⟨a, c⟩ := p
  have h1 : (((2 * u : ℤ) : ZMod (2 ^ K)) * a + (v : ZMod (2 ^ K)) * c = 0) := by
    apply phi2_polar_z_eq_zero hq hzq hyq hzy hzkill hykill
    rw [h, hq.polar_zero_left]
  have h2 : ((v : ZMod (2 ^ K)) * a + ((2 * s : ℤ) : ZMod (2 ^ K)) * c = 0) := by
    apply phi2_polar_y_eq_zero hq hzq hyq hzy hzkill hykill
    rw [h, hq.polar_zero_left]
  have := gram_unique (K := K) (u := u) (v := v) (s := s) hv h1 h2
  exact Prod.ext this.1 this.2



lemma IsQuadraticForm.quad_lin_comb {A : Type*} [AddCommGroup A] {q : A → QZ}
    (hq : IsQuadraticForm q) (n m : ℕ) (z y : A) :
    q (n • z + m • y) =
      (n ^ 2 : ℕ) • q z + (m ^ 2 : ℕ) • q y + ((n * m : ℕ)) • polar q z y := by
  rw [hq.quad_add, hq.quad_nsmul, hq.quad_nsmul, hq.polar_nsmul_left, hq.polar_nsmul_right]
  rw [← mul_nsmul']

lemma phi2_polar_z_eq {A : Type*} [AddCommGroup A] {q : A → QZ} (hq : IsQuadraticForm q)
    {K : ℕ} {z y : A} {u v s : ℤ}
    (hzq : q z = (((u : ℝ) / ((2 : ℝ) ^ K)) : QZ))
    (hyq : q y = (((s : ℝ) / ((2 : ℝ) ^ K)) : QZ))
    (hzy : polar q z y = (((v : ℝ) / ((2 : ℝ) ^ K)) : QZ))
    (hzkill : 2 ^ K • z = 0) (hykill : 2 ^ K • y = 0)
    (a c : ZMod (2 ^ K)) (r : ℤ)
    (h : (((2 * u : ℤ) : ZMod (2 ^ K)) * a + (v : ZMod (2 ^ K)) * c = r)) :
    polar q (phi2 K z y hzkill hykill (a, c)) z = (((r : ℝ) / ((2 : ℝ) ^ K)) : QZ) := by
  rw [phi2_apply]
  have h2 : ((((a.val : ℕ) : ℤ) • z) + (((c.val : ℕ) : ℤ) • y) =
      (a.val : ℕ) • z + (c.val : ℕ) • y) := by
    rw [natCast_zsmul, natCast_zsmul]
  rw [← h2]
  rw [polar_comb_z hq hzq hyq hzy (((a.val : ℕ) : ℤ)) (((c.val : ℕ) : ℤ))]
  apply qz_eq_of_zmod_eq
  have hconv : (((2 * u * ((a.val : ℕ) : ℤ) + v * ((c.val : ℕ) : ℤ) : ℤ)) : ZMod (2 ^ K)) =
      (((2 * u : ℤ) : ZMod (2 ^ K)) * a + (v : ZMod (2 ^ K)) * c) := by
    push_cast
    rw [ZMod.natCast_zmod_val a, ZMod.natCast_zmod_val c]
  rw [hconv, h]

lemma phi2_polar_y_eq {A : Type*} [AddCommGroup A] {q : A → QZ} (hq : IsQuadraticForm q)
    {K : ℕ} {z y : A} {u v s : ℤ}
    (hzq : q z = (((u : ℝ) / ((2 : ℝ) ^ K)) : QZ))
    (hyq : q y = (((s : ℝ) / ((2 : ℝ) ^ K)) : QZ))
    (hzy : polar q z y = (((v : ℝ) / ((2 : ℝ) ^ K)) : QZ))
    (hzkill : 2 ^ K • z = 0) (hykill : 2 ^ K • y = 0)
    (a c : ZMod (2 ^ K)) (r : ℤ)
    (h : ((v : ZMod (2 ^ K)) * a + ((2 * s : ℤ) : ZMod (2 ^ K)) * c = r)) :
    polar q (phi2 K z y hzkill hykill (a, c)) y = (((r : ℝ) / ((2 : ℝ) ^ K)) : QZ) := by
  rw [phi2_apply]
  have h2 : ((((a.val : ℕ) : ℤ) • z) + (((c.val : ℕ) : ℤ) • y) =
      (a.val : ℕ) • z + (c.val : ℕ) • y) := by
    rw [natCast_zsmul, natCast_zsmul]
  rw [← h2]
  rw [polar_comb_y hq hzq hyq hzy (((a.val : ℕ) : ℤ)) (((c.val : ℕ) : ℤ))]
  apply qz_eq_of_zmod_eq
  have hconv : (((v * ((a.val : ℕ) : ℤ) + 2 * s * ((c.val : ℕ) : ℤ) : ℤ)) : ZMod (2 ^ K)) =
      ((v : ZMod (2 ^ K)) * a + ((2 * s : ℤ) : ZMod (2 ^ K)) * c) := by
    push_cast
    rw [ZMod.natCast_zmod_val a, ZMod.natCast_zmod_val c]
  rw [hconv, h]



lemma phi2_one_zero {A : Type*} [AddCommGroup A] {K : ℕ} (hK : 0 < K) (z y : A)
    (hzkill : 2 ^ K • z = 0) (hykill : 2 ^ K • y = 0) :
    phi2 K z y hzkill hykill (1, 0) = z := by
  rw [phi2_apply]
  haveI : Fact (1 < 2 ^ K) := ⟨Nat.one_lt_pow hK.ne' (by norm_num)⟩
  simp [ZMod.val_one]

lemma phi2_zero_one {A : Type*} [AddCommGroup A] {K : ℕ} (hK : 0 < K) (z y : A)
    (hzkill : 2 ^ K • z = 0) (hykill : 2 ^ K • y = 0) :
    phi2 K z y hzkill hykill (0, 1) = y := by
  rw [phi2_apply]
  haveI : Fact (1 < 2 ^ K) := ⟨Nat.one_lt_pow hK.ne' (by norm_num)⟩
  simp [ZMod.val_one]

lemma split_EF_subgroup {A : Type*} [AddCommGroup A] [Fintype A]
    {q : A → QZ} (hq : IsFiniteMetricGroup q)
    (hA : ∀ x : A, ∃ n : ℕ, 2 ^ n • x = 0)
    (hle : ∀ x : A, addOrderOf (q x) ≤ addOrderOf x)
    {K : ℕ} (hK : 0 < K) (z y : A)
    (hzord : addOrderOf z = 2 ^ K) (hqzord : addOrderOf (q z) = 2 ^ K)
    (hzyord : addOrderOf (polar q z y) = 2 ^ K)
    (hkill : ∀ x : A, 2 ^ K • x = 0) :
    ∃ (u v s : ℤ) (P D : AddSubgroup A)
      (eP : (ZMod (2 ^ K) × ZMod (2 ^ K)) ≃+ P),
      Odd u ∧ Odd v ∧
      (∀ p : ZMod (2 ^ K) × ZMod (2 ^ K), q (eP p).1 = binForm K u v s p) ∧
      P ⊔ D = ⊤ ∧ Disjoint P D ∧
      (∀ a ∈ P, ∀ b ∈ D, polar q a b = 0) ∧
      IsFiniteMetricGroup (fun d : D => q d.1) ∧
      (∀ d : D, ∃ n : ℕ, 2 ^ n • d = 0) ∧
      Nat.card P = 2 ^ (2 * K) := by
  classical
  obtain ⟨u, hu_ndvd, hqz⟩ :=
    QZ.exists_int_div_of_addOrderOf_eq (p := 2) (K := K) Nat.prime_two hK hqzord
  have huodd : Odd u := odd_iff_not_dvd_two_int.mpr hu_ndvd
  obtain ⟨v, hv_ndvd, hzy⟩ :=
    QZ.exists_int_div_of_addOrderOf_eq (p := 2) (K := K) Nat.prime_two hK hzyord
  have hvodd : Odd v := odd_iff_not_dvd_two_int.mpr hv_ndvd
  have hqz' : q z = (((u : ℝ) / ((2 : ℝ) ^ K)) : QZ) := by simpa using hqz
  have hzy' : polar q z y = (((v : ℝ) / ((2 : ℝ) ^ K)) : QZ) := by simpa using hzy
  have hyord : addOrderOf y = 2 ^ K := by
    have h1 : addOrderOf (polar q z y) ∣ addOrderOf y :=
      addOrderOf_polar_dvd_addOrderOf hq.1 z y
    have h2 : addOrderOf y ∣ 2 ^ K :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hkill y)
    exact Nat.dvd_antisymm h2 (by rwa [hzyord] at h1)
  have hqy_dvd : addOrderOf (q y) ∣ 2 ^ K := by
    have hd := hq.1.addOrderOf_q_dvd_two_pow hyord
    have hle' := hle y
    rw [hyord] at hle'
    obtain ⟨e, he_le, heq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hene : e ≠ K + 1 := by
      intro h
      rw [heq, h] at hle'
      have hlt : 2 ^ K < 2 ^ (K + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    have he' : e ≤ K := by omega
    rw [heq]
    exact pow_dvd_pow 2 he'
  have hqy_kill : 2 ^ K • q y = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hqy_dvd
  obtain ⟨s, hqy⟩ := QZ.exists_int_div_of_nsmul_eq_zero (p := 2) (K := K) Nat.prime_two hK hqy_kill
  have hqy' : q y = (((s : ℝ) / ((2 : ℝ) ^ K)) : QZ) := by simpa using hqy
  have hzkill : 2 ^ K • z = 0 := by simpa [hzord] using addOrderOf_nsmul_eq_zero z
  have hykill : 2 ^ K • y = 0 := hkill y
  let φ : ZMod (2 ^ K) × ZMod (2 ^ K) →+ A := phi2 K z y hzkill hykill
  have hφinj : Function.Injective φ := by
    intro p q' hpq
    have hzero : φ (p - q') = 0 := by
      rw [map_sub, hpq, sub_self]
    have hsub := phi2_eq_zero hq.1 hqz' hqy' hzy' hvodd hzkill hykill (p - q') hzero
    exact sub_eq_zero.mp hsub
  let P : AddSubgroup A := φ.range
  let eP0 : (ZMod (2 ^ K) × ZMod (2 ^ K)) →+ P :=
    φ.codRestrict P (fun x => ⟨x, rfl⟩)
  have heP0_inj : Function.Injective eP0 := by
    intro p q' hpq
    apply hφinj
    have := congrArg Subtype.val hpq
    exact this
  have heP0_surj : Function.Surjective eP0 := by
    intro p
    obtain ⟨x, hx⟩ := p.2
    exact ⟨x, Subtype.ext hx⟩
  let eP : (ZMod (2 ^ K) × ZMod (2 ^ K)) ≃+ P :=
    AddEquiv.ofBijective eP0 ⟨heP0_inj, heP0_surj⟩
  have heP_apply : ∀ p, (eP p).1 = φ p := by
    intro p; rfl
  have hqP : ∀ p : ZMod (2 ^ K) × ZMod (2 ^ K), q (eP p).1 = binForm K u v s p := by
    intro p
    obtain ⟨a, c⟩ := p
    have hval : (eP (a, c)).1 = (a.val : ℕ) • z + (c.val : ℕ) • y := by
      rw [heP_apply]
      exact phi2_apply K z y hzkill hykill (a, c)
    rw [hval, hq.1.quad_lin_comb a.val c.val z y, hqz', hqy', hzy']
    rw [QZ.nsmul_coe_div2 (a.val ^ 2) u K, QZ.nsmul_coe_div2 (c.val ^ 2) s K,
      QZ.nsmul_coe_div2 (a.val * c.val) v K]
    rw [QZ.coe_div_add2 (u * ((a.val ^ 2 : ℕ) : ℤ)) (s * ((c.val ^ 2 : ℕ) : ℤ))]
    rw [QZ.coe_div_add2 (u * ((a.val ^ 2 : ℕ) : ℤ) + s * ((c.val ^ 2 : ℕ) : ℤ))
      (v * ((a.val * c.val : ℕ) : ℤ))]
    unfold binForm
    apply (QZ.coe_div_pow_eq_iff (p := 2) (K := K) Nat.prime_two).mpr
    push_cast
    ring
  have hzmem : z ∈ P := ⟨(1, 0), phi2_one_zero hK z y hzkill hykill⟩
  have hymem : y ∈ P := ⟨(0, 1), phi2_zero_one hK z y hzkill hykill⟩
  have hP_nondeg : IsNonDegenerate (fun p : P => q p.1) := by
    intro p hp
    let x : ZMod (2 ^ K) × ZMod (2 ^ K) := eP.symm p
    have hpx : eP x = p := eP.apply_symm_apply p
    obtain ⟨a, c⟩ := x
    have hxe : p.1 = φ (a, c) := by
      have := congrArg Subtype.val hpx
      rw [heP_apply] at this
      exact this.symm
    have hzp : polar q p.1 z = 0 := by
      have h := hp ⟨z, hzmem⟩
      change polar q p.1 z = 0 at h
      exact h
    have hyp : polar q p.1 y = 0 := by
      have h := hp ⟨y, hymem⟩
      change polar q p.1 y = 0 at h
      exact h
    have h1 : (((2 * u : ℤ) : ZMod (2 ^ K)) * a + (v : ZMod (2 ^ K)) * c = 0) := by
      apply phi2_polar_z_eq_zero hq.1 hqz' hqy' hzy' hzkill hykill a c
      rwa [← hxe]
    have h2 : ((v : ZMod (2 ^ K)) * a + ((2 * s : ℤ) : ZMod (2 ^ K)) * c = 0) := by
      apply phi2_polar_y_eq_zero hq.1 hqz' hqy' hzy' hzkill hykill a c
      rwa [← hxe]
    have hpair := gram_unique (K := K) (u := u) (v := v) (s := s) hvodd h1 h2
    rw [← hpx]
    simp [Prod.ext_iff, hpair.1, hpair.2]
  let D : AddSubgroup A := (polarHom q hq.1 z).ker ⊓ (polarHom q hq.1 y).ker
  have memD : ∀ d : A, d ∈ D ↔ polar q z d = 0 ∧ polar q y d = 0 := by
    intro d
    simp [D, polarHom]
  have horth : ∀ a ∈ P, ∀ b ∈ D, polar q a b = 0 := by
    intro a ha b hb
    obtain ⟨p, hp⟩ := ha
    have hpb : polar q (φ p) b = 0 := by
      have hmem := (memD b).mp hb
      rw [phi2_apply]
      rw [hq.1.polar_add_left, hq.1.polar_nsmul_left, hq.1.polar_nsmul_left,
        hmem.1, hmem.2]
      simp
    rw [← hp]
    exact hpb
  have hdisj : Disjoint P D := by
    rw [disjoint_iff_inf_le]
    intro a ha
    rw [AddSubgroup.mem_inf] at ha
    obtain ⟨haP, haD⟩ := ha
    have hmem := (memD a).mp haD
    have horthP : ∀ p' : P, polar q a p'.1 = 0 := by
      intro p'
      obtain ⟨p, hp⟩ := p'.2
      have hpa : polar q a (φ p) = 0 := by
        have h1 : polar q z a = 0 := hmem.1
        have h2 : polar q y a = 0 := hmem.2
        rw [hq.1.polar_symm] at h1 h2
        rw [phi2_apply]
        rw [hq.1.polar_add_right, hq.1.polar_nsmul_right, hq.1.polar_nsmul_right, h1, h2]
        simp
      rw [← hp]
      exact hpa
    have hz := hP_nondeg ⟨a, haP⟩ horthP
    exact AddSubgroup.mem_bot.mpr (congrArg Subtype.val hz)
  have hsup : P ⊔ D = ⊤ := by
    rw [AddSubgroup.eq_top_iff']
    intro a
    have haz_kill : 2 ^ K • polar q a z = 0 := by
      rw [← hq.1.polar_nsmul_right, hzkill, hq.1.polar_zero_right]
    have hay_kill : 2 ^ K • polar q a y = 0 := by
      rw [← hq.1.polar_nsmul_right, hykill, hq.1.polar_zero_right]
    obtain ⟨r1, hr1⟩ := QZ.exists_int_div_of_nsmul_eq_zero (p := 2) (K := K) Nat.prime_two hK haz_kill
    obtain ⟨r2, hr2⟩ := QZ.exists_int_div_of_nsmul_eq_zero (p := 2) (K := K) Nat.prime_two hK hay_kill
    obtain ⟨a', c', ha', hc'⟩ := gram_solve (K := K) (u := u) (v := v) (s := s) hvodd r1 r2
    let pp : A := φ (a', c')
    have hppP : pp ∈ P := ⟨(a', c'), rfl⟩
    have hpolz : polar q z pp = (((r1 : ℝ) / ((2 : ℝ) ^ K)) : QZ) := by
      rw [hq.1.polar_symm]
      exact phi2_polar_z_eq hq.1 hqz' hqy' hzy' hzkill hykill a' c' r1 ha'
    have hpoly : polar q y pp = (((r2 : ℝ) / ((2 : ℝ) ^ K)) : QZ) := by
      rw [hq.1.polar_symm]
      exact phi2_polar_y_eq hq.1 hqz' hqy' hzy' hzkill hykill a' c' r2 hc'
    have hr1' : polar q z a = (((r1 : ℝ) / ((2 : ℝ) ^ K)) : QZ) := by
      rw [hq.1.polar_symm]; exact hr1
    have hr2' : polar q z a = (((r1 : ℝ) / ((2 : ℝ) ^ K)) : QZ) := hr1'
    have hr2y : polar q y a = (((r2 : ℝ) / ((2 : ℝ) ^ K)) : QZ) := by
      rw [hq.1.polar_symm]; exact hr2
    have hdD : a - pp ∈ D := by
      rw [memD]
      constructor
      · rw [show a - pp = a + (-pp) by abel, hq.1.polar_add_right, hq.1.polar_neg_right,
          hr1', hpolz]
        simp
      · rw [show a - pp = a + (-pp) by abel, hq.1.polar_add_right, hq.1.polar_neg_right,
          hr2y, hpoly]
        simp
    exact AddSubgroup.mem_sup.mpr ⟨pp, hppP, a - pp, hdD, by abel⟩
  have hqD : IsFiniteMetricGroup (fun d : D => q d.1) :=
    ⟨isQuadraticForm_restrict hq.1 D,
     isNonDegenerate_restrict_right hq.1 hq.2 hsup horth⟩
  have hAD : ∀ d : D, ∃ n : ℕ, 2 ^ n • d = 0 := by
    intro d
    obtain ⟨n, hn⟩ := hA d.1
    refine ⟨n, ?_⟩
    apply Subtype.ext
    simpa using hn
  have hcardP : Nat.card P = 2 ^ (2 * K) := by
    rw [← Nat.card_congr eP.toEquiv, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]
    rw [← pow_add]
    congr 1
    ring
  exact ⟨u, v, s, P, D, eP, huodd, hvodd, hqP, hsup, hdisj, horth, hqD, hAD, hcardP⟩



/-! ## No-C extraction -/


lemma dvd_two_pow_pred_of_ne {y : QZ} {K : ℕ}
    (hd : addOrderOf y ∣ 2 ^ K) (hne : addOrderOf y ≠ 2 ^ K) :
    addOrderOf y ∣ 2 ^ (K - 1) := by
  obtain ⟨e, he_le, heq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hene : e ≠ K := by
    intro h; apply hne; rw [heq, h]
  rw [heq]
  exact pow_dvd_pow 2 (by omega)

lemma exists_full_order_eq_of_no_C {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : ∀ x : A, ∃ n : ℕ, 2 ^ n • x = 0)
    {q : A → QZ} (hq : IsFiniteMetricGroup q)
    (hNC : ∀ x : A, addOrderOf (q x) ≠ 2 * addOrderOf x)
    (hnt : ∃ x : A, x ≠ 0) :
    ∃ (K : ℕ) (z : A), 0 < K ∧ addOrderOf z = 2 ^ K ∧ addOrderOf (q z) = 2 ^ K ∧
      (∀ x : A, 2 ^ K • x = 0) := by
  classical
  obtain ⟨K, x0, hkill, hx0ord⟩ := exists_exponent_two hA
  have hKpos : 0 < K := by
    by_contra h
    have hK0 : K = 0 := Nat.eq_zero_of_not_pos h
    obtain ⟨x, hx⟩ := hnt
    have h0 : x = 0 := by
      have := hkill x
      simpa [hK0] using this
    exact hx h0
  have hle : ∀ x : A, addOrderOf (q x) ≤ addOrderOf x :=
    fun x => hq.1.addOrderOf_q_le_of_no_C hA hNC x
  have hq_dvd : ∀ x : A, ∀ {k : ℕ}, addOrderOf x = 2 ^ k → addOrderOf (q x) ∣ 2 ^ k := by
    intro x k hx
    have hd := hq.1.addOrderOf_q_dvd_two_pow hx
    have hne : addOrderOf (q x) ≠ 2 ^ (k + 1) := by
      intro h; apply hNC x; rw [h, hx]; ring
    exact addOrderOf_le_of_dvd_two_pow hd hne
  suffices hex : ∃ z : A, addOrderOf z = 2 ^ K ∧ addOrderOf (q z) = 2 ^ K from by
    obtain ⟨z, h1, h2⟩ := hex
    exact ⟨K, z, hKpos, h1, h2, hkill⟩
  by_contra hno
  push Not at hno
  by_cases hK1 : K = 1
  · subst hK1
    have hqzero : ∀ x : A, q x = 0 := by
      intro x
      have hdvd : addOrderOf x ∣ 2 := by
        have hx := hkill x
        rw [show 2 ^ 1 = 2 by norm_num] at hx
        exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx
      have hle2 : addOrderOf x ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      have hpos : 0 < addOrderOf x := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
      have hcases : addOrderOf x = 1 ∨ addOrderOf x = 2 := by omega
      rcases hcases with h | h
      · rw [AddMonoid.addOrderOf_eq_one_iff.mp h, hq.1.map_zero]
      · have hxord : addOrderOf x = 2 ^ 1 := by simpa using h
        have hne : addOrderOf (q x) ≠ 2 := by
          have := hno x hxord
          simpa using this
        have hqle := hle x
        rw [h] at hqle
        have hqdiv := hq.1.addOrderOf_q_dvd_two_pow hxord
        have hqpos : 0 < addOrderOf (q x) := Nat.pos_of_dvd_of_pos hqdiv (by norm_num)
        have hq1 : addOrderOf (q x) = 1 := by omega
        rw [AddMonoid.addOrderOf_eq_one_iff.mp hq1]
    obtain ⟨x, hx⟩ := hnt
    exact hx (hq.2 x (fun y => by
      have h1 := hqzero (x+y)
      simp [polar, hqzero x, hqzero y, hqzero (x + y)]))
  · have hK2 : 2 ≤ K := by omega
    by_cases hcase : addOrderOf (q x0) = 2 ^ K
    · exact hno x0 hx0ord hcase
    · exfalso
      have hqx0dvd : addOrderOf (q x0) ∣ 2 ^ K := hq_dvd x0 hx0ord
      have hqx0dvd' : addOrderOf (q x0) ∣ 2 ^ (K - 1) :=
        dvd_two_pow_pred_of_ne hqx0dvd hcase
      have hxx : addOrderOf (polar q x0 x0) ∣ 2 ^ (K - 2) := by
        rw [hq.1.polar_self]
        have := addOrderOf_two_q_dvd (K := K - 1) hq.1 (by omega) hqx0dvd'
        simpa [show K - 1 - 1 = K - 2 by omega] using this
      obtain ⟨y, hyb⟩ := exists_polar_order_eq_of_full_order hq hKpos hx0ord hkill
      have hyord : addOrderOf y = 2 ^ K := by
        have h1 : addOrderOf (polar q x0 y) ∣ addOrderOf y :=
          addOrderOf_polar_dvd_addOrderOf hq.1 x0 y
        have h2 : addOrderOf y ∣ 2 ^ K :=
          addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hkill y)
        exact Nat.dvd_antisymm h2 (by rwa [hyb] at h1)
      have hqydvd : addOrderOf (q y) ∣ 2 ^ K := hq_dvd y hyord
      have hqycase : addOrderOf (q y) ≠ 2 ^ K := hno y hyord
      have hqydvd' : addOrderOf (q y) ∣ 2 ^ (K - 1) :=
        dvd_two_pow_pred_of_ne hqydvd hqycase
      have hyy : addOrderOf (polar q y y) ∣ 2 ^ (K - 2) := by
        rw [hq.1.polar_self]
        have := addOrderOf_two_q_dvd (K := K - 1) hq.1 (by omega) hqydvd'
        simpa [show K - 1 - 1 = K - 2 by omega] using this
      have hzz : addOrderOf (polar q (x0 + y) (x0 + y)) = 2 ^ (K - 1) :=
        addOrderOf_polar_add_eq hq.1 hK2 hxx hyy hyb
      -- order of q(x0+y)
      have hz_kill : 2 ^ K • (x0 + y) = 0 := by
        rw [smul_add, hkill x0, hkill y, add_zero]
      have hzord_dvd : addOrderOf (x0 + y) ∣ 2 ^ K :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz_kill
      obtain ⟨s, hs_le, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hzord_dvd
      have hqz_dvd : addOrderOf (q (x0 + y)) ∣ 2 ^ (s + 1) := by
        exact hq.1.addOrderOf_q_dvd_two_pow hs
      obtain ⟨m, hm_le, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hqz_dvd
      have hzpol : 2 • q (x0 + y) = polar q (x0 + y) (x0 + y) := (hq.1.polar_self _).symm
      have hm2 : addOrderOf (2 • q (x0 + y)) = 2 ^ (m - 1) := by
        rw [addOrderOf_two_nsmul_eq_of_pow hm]
      rw [hzpol, hzz] at hm2
      have hmpos : 0 < m := by
        by_contra h
        have hm0 : m = 0 := Nat.eq_zero_of_not_pos h
        rw [hm0] at hm2
        simp at hm2
        have : 2 ^ (K - 1) ≥ 2 := by
          have h1 : 1 ≤ K - 1 := by omega
          calc 2 ^ (K - 1) ≥ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) h1
            _ = 2 := by norm_num
        omega
      have hmK : m - 1 = K - 1 := Nat.pow_right_injective (by norm_num : 2 ≤ 2) hm2.symm
      have hmK' : m = K := by omega
      have hqzord : addOrderOf (q (x0 + y)) = 2 ^ K := by rw [hm, hmK']
      have hsumord_dvd : addOrderOf (x0 + y) ∣ 2 ^ K := hzord_dvd
      have hle_sum := hle (x0 + y)
      rw [hqzord] at hle_sum
      have hsumle : addOrderOf (x0 + y) ≤ 2 ^ K :=
        Nat.le_of_dvd (pow_pos (by norm_num) K) hsumord_dvd
      have hsumord : addOrderOf (x0 + y) = 2 ^ K := le_antisymm hsumle hle_sum
      exact hno (x0 + y) hsumord hqzord


end WP4aAux




/-- Assemble a decomposition of `A` from a polar-orthogonal splitting `A = P ⊔ D`,
a single block decomposition of `P`, and a block decomposition of `D`. -/
lemma assemble_decomposition {A : Type*} [AddCommGroup A] [Fintype A]
    {q : A → QZ} (qform : IsQuadraticForm q)
    (P D : AddSubgroup A) (hsup : P ⊔ D = ⊤) (hdisj : Disjoint P D)
    (horth : ∀ a ∈ P, ∀ b ∈ D, polar q a b = 0)
    (b0 : Block2) (hvalid0 : b0.Valid)
    (eP : P ≃+ b0.group) (hPform : ∀ p : P, q p.1 = b0.form (eP p))
    (rB : ℕ) (bB : Fin rB → Block2) (eB : D ≃+ (∀ j : Fin rB, (bB j).group))
    (hvalidB : ∀ j, (bB j).Valid)
    (hsumB : ∀ d : D, q d.1 = ∑ j : Fin rB, (bB j).form (eB d j)) :
    ∃ (r : ℕ) (b : Fin r → Block2) (e : A ≃+ (∀ i : Fin r, (b i).group)),
      (∀ i, (b i).Valid) ∧
      ∀ x : A, q x = ∑ i : Fin r, (b i).form (e x i) := by
  classical
  let b' : Fin (rB + 1) → Block2 := Fin.cons b0 bB
  let eSplit : A ≃+ P × D := (complAddEquiv P D hsup hdisj).symm
  let e : A ≃+ (∀ i : Fin (rB + 1), (b' i).group) :=
    eSplit.trans
      ((AddEquiv.prodCongr eP eB).trans
        (addEquivPiFinSucc (α := fun i : Fin (rB + 1) => (b' i).group)))
  refine ⟨rB + 1, b', e, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ ?_ i
    · simpa [b'] using hvalid0
    · intro j
      simpa [b'] using hvalidB j
  · intro x
    let p0 := eSplit x
    let p : P := p0.1
    let d : D := p0.2
    have hxpd : x = p.1 + d.1 := by
      have h := (complAddEquiv P D hsup hdisj).apply_symm_apply x
      rw [← h]
      rfl
    have hex : e x = Fin.cons (eP p) (fun j => eB d j) := by
      rfl
    have hsum : ∑ i : Fin (rB + 1), (b' i).form (e x i) =
        b0.form (eP p) + ∑ j : Fin rB, (bB j).form (eB d j) := by
      rw [hex, Fin.sum_univ_succ]
      congr 1
    rw [hsum, ← hPform p, ← hsumB d, hxpd, qform.quad_add, horth p.1 p.2 d.1 d.2, add_zero]

theorem exists_wallDurfee_decomposition
    {A : Type w} [AddCommGroup A] [Fintype A]
    (hA : ∀ x : A, ∃ n : ℕ, 2 ^ n • x = 0)
    (q : A → QZ) (hq : IsFiniteMetricGroup q) :
    ∃ (r : ℕ) (b : Fin r → Block2) (e : A ≃+ (∀ i : Fin r, (b i).group)),
      (∀ i, (b i).Valid) ∧
      ∀ x : A, q x = ∑ i : Fin r, (b i).form (e x i) := by
  classical
  suffices h : ∀ N : ℕ, ∀ (A : Type w) [AddCommGroup A] [Fintype A]
      (hA : ∀ x : A, ∃ n : ℕ, 2 ^ n • x = 0) (q : A → QZ),
      Fintype.card A = N → IsFiniteMetricGroup q →
      ∃ (r : ℕ) (b : Fin r → Block2) (e : A ≃+ (∀ i : Fin r, (b i).group)),
        (∀ i, (b i).Valid) ∧
        ∀ x : A, q x = ∑ i : Fin r, (b i).form (e x i) from
    h (Fintype.card A) A hA q rfl hq
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro A _ _ hA q hcard hq
    by_cases hN1 : N = 1
    · have hcard1 : Fintype.card A = 1 := by rw [hcard, hN1]
      haveI : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard1)
      let b0 : Fin 0 → Block2 := fun i => i.elim0
      let f : A →+ (∀ i : Fin 0, (b0 i).group) :=
        { toFun := fun _ => 0
          map_zero' := rfl
          map_add' := fun x y => by
            funext i
            exact Fin.elim0 i }
      have hf_inj : Function.Injective f := by
        intro x y _
        exact Subsingleton.elim x y
      have hf_surj : Function.Surjective f := by
        intro y
        refine ⟨0, ?_⟩
        funext i
        exact Fin.elim0 i
      let e : A ≃+ (∀ i : Fin 0, (b0 i).group) :=
        AddEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
      refine ⟨0, b0, e, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro x
        rw [Fin.sum_univ_zero]
        have hx0 : x = 0 := Subsingleton.elim x 0
        rw [hx0, hq.1.map_zero]
    · have hNge1 : 1 ≤ N := by
        rw [← hcard]
        exact Fintype.card_pos
      have hNgt1 : 1 < N := by omega
      have hnt_card : 1 < Fintype.card A := by rw [hcard]; exact hNgt1
      haveI : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp hnt_card
      have hnt : ∃ x : A, x ≠ 0 := exists_ne 0
      by_cases hC : ∃ x : A, addOrderOf (q x) = 2 * addOrderOf x
      · -- split off a C-block
        obtain ⟨x, hxeq⟩ := hC
        have hxne : x ≠ 0 := by
          intro hx0
          rw [hx0, hq.1.map_zero, addOrderOf_zero] at hxeq
          norm_num at hxeq
        obtain ⟨n, hn⟩ := hA x
        obtain ⟨r, hrle, hxord⟩ :=
          (Nat.dvd_prime_pow Nat.prime_two).mp (addOrderOf_dvd_of_nsmul_eq_zero hn)
        have hqxord : addOrderOf (q x) = 2 ^ (r + 1) := by
          rw [hxeq, hxord]
          ring
        have hrpos : 0 < r := by
          by_contra h
          have hr0 : r = 0 := Nat.eq_zero_of_not_pos h
          have hx1 : addOrderOf x = 1 := by simpa [hr0] using hxord
          exact hxne (AddMonoid.addOrderOf_eq_one_iff.mp hx1)
        let C := AddSubgroup.zmultiples x
        let D := (polarHom q hq.1 x).ker
        have hsplit := split_C_of_full hq hA hxord hqxord
        obtain ⟨u, huodd, hsup, hdisj, horth, hqD, hAD, hCblock, hcardC⟩ := hsplit
        have hcardA_split : Fintype.card A = Fintype.card C * Fintype.card D := by
          rw [← Fintype.card_congr (complAddEquiv C D hsup hdisj).toEquiv, Fintype.card_prod]
        have hcardCval : Fintype.card C = 2 ^ r := by
          simpa [C] using hcardC
        have hCgt1 : 1 < Fintype.card C := by
          rw [hcardCval]
          exact Nat.one_lt_pow hrpos.ne' (by norm_num)
        have hDpos : 0 < Fintype.card D := Fintype.card_pos
        have hprod : Fintype.card C * Fintype.card D = N := by
          rw [← hcardA_split, hcard]
        have hcardD_lt : Fintype.card D < N := by
          calc Fintype.card D = 1 * Fintype.card D := (one_mul _).symm
            _ < Fintype.card C * Fintype.card D := Nat.mul_lt_mul_of_pos_right hCgt1 hDpos
            _ = N := hprod
        obtain ⟨rB, bB, eB, hvalidB, hsumB⟩ :=
          ih (Fintype.card D) hcardD_lt D hAD (fun d : D => q d.1) rfl hqD
        obtain ⟨eC, hCeq⟩ := hCblock
        have hCform : ∀ c : C, q c.1 = (Block2.C r u).form (eC c) := by
          intro c
          simpa using hCeq c
        have hbvalid : (Block2.C r u).Valid := ⟨hrpos, huodd⟩
        exact assemble_decomposition hq.1 C D hsup hdisj horth (Block2.C r u) hbvalid eC hCform
          rB bB eB hvalidB hsumB
      · push Not at hC
        have hle : ∀ x : A, addOrderOf (q x) ≤ addOrderOf x :=
          fun x => hq.1.addOrderOf_q_le_of_no_C hA hC x
        obtain ⟨K, z, hKpos, hzord, hqzord, hkill⟩ := exists_full_order_eq_of_no_C hA hq hC hnt
        obtain ⟨y, hybord⟩ := exists_polar_order_eq_of_full_order hq hKpos hzord hkill
        obtain ⟨u, v, s, P, D, eP, huodd, hvodd, hqP, hsup, hdisj, horth, hqD, hAD, hcardP⟩ :=
          split_EF_subgroup hq hA hle hKpos z y hzord hqzord hybord hkill
        have hK1 : 1 ≤ K := by omega
        have hex : ∃ (b0 : Block2) (eP' : P ≃+ b0.group),
            b0.Valid ∧ ∀ p : P, q p.1 = b0.form (eP' p) := by
          rcases Int.even_or_odd (u * s) with hev | hodd
          · obtain ⟨e, he⟩ := (binForm_classification K hK1 u v s hvodd).1 hev
            refine ⟨Block2.E K, eP.symm.trans e, ?_, ?_⟩
            · show 0 < K
              exact hKpos
            · intro p
              have h' : q p.1 = binForm K u v s (eP.symm p) := by
                have h := hqP (eP.symm p)
                simpa using h
              rw [h', he (eP.symm p), ← binForm_E_form K]
              rfl
          · obtain ⟨e, he⟩ := (binForm_classification K hK1 u v s hvodd).2 hodd
            refine ⟨Block2.F K, eP.symm.trans e, ?_, ?_⟩
            · show 0 < K
              exact hKpos
            · intro p
              have h' : q p.1 = binForm K u v s (eP.symm p) := by
                have h := hqP (eP.symm p)
                simpa using h
              rw [h', he (eP.symm p), ← binForm_F_form K]
              rfl
        obtain ⟨b0, eP', hbvalid, hPform⟩ := hex
        have hPcard : Fintype.card P = 2 ^ (2 * K) := by
          rw [← Nat.card_eq_fintype_card]
          exact hcardP
        have hPgt1 : 1 < Fintype.card P := by
          rw [hPcard]
          exact Nat.one_lt_pow (by omega : 2 * K ≠ 0) (by norm_num)
        have hcardA_split : Fintype.card A = Fintype.card P * Fintype.card D := by
          rw [← Fintype.card_congr (complAddEquiv P D hsup hdisj).toEquiv, Fintype.card_prod]
        have hDpos : 0 < Fintype.card D := Fintype.card_pos
        have hprod : Fintype.card P * Fintype.card D = N := by
          rw [← hcardA_split, hcard]
        have hcardD_lt : Fintype.card D < N := by
          calc Fintype.card D = 1 * Fintype.card D := (one_mul _).symm
            _ < Fintype.card P * Fintype.card D := Nat.mul_lt_mul_of_pos_right hPgt1 hDpos
            _ = N := hprod
        obtain ⟨rB, bB, eB, hvalidB, hsumB⟩ :=
          ih (Fintype.card D) hcardD_lt D hAD (fun d : D => q d.1) rfl hqD
        exact assemble_decomposition hq.1 P D hsup hdisj horth b0 hbvalid eP' hPform
          rB bB eB hvalidB hsumB


end PaperA

#print axioms PaperA.exists_wallDurfee_decomposition


open scoped BigOperators


open scoped BigOperators

namespace PaperA

/-! ### Range-sum splitting lemmas -/

lemma sum_range_two_mul_eq (f : ℕ → ℂ) (m : ℕ) :
    ∑ k ∈ Finset.range (2*m), f k =
      ∑ j ∈ Finset.range m, f (2*j) + ∑ j ∈ Finset.range m, f (2*j+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 2 * (m + 1) = 2*m + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ (fun j => f (2*j)) m,
        Finset.sum_range_succ (fun j => f (2*j+1)) m]
      ring

lemma sum_range_shift_eq (f : ℕ → ℂ) (m : ℕ) :
    ∑ x ∈ Finset.range (2*m), f x =
      ∑ σ ∈ Finset.range 2, ∑ x ∈ Finset.range m, f (x + m*σ) := by
  rw [show 2*m = m + m by ring, Finset.sum_range_add]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_mul, add_zero, mul_one]
  ring

lemma sum_range_two_mul_period (f : ℕ → ℂ) (m : ℕ)
    (h : ∀ u < m, f (u + m) = f u) :
    ∑ y ∈ Finset.range (2*m), f y = 2 * ∑ u ∈ Finset.range m, f u := by
  rw [show 2*m = m + m by ring, Finset.sum_range_add]
  have h2 : ∑ x ∈ Finset.range m, f (m + x) = ∑ x ∈ Finset.range m, f x :=
    Finset.sum_congr rfl fun x hx => by
      rw [add_comm]
      exact h x (Finset.mem_range.mp hx)
  rw [h2]
  ring

lemma sum_range_two_mul_cancel (f : ℕ → ℂ) (m : ℕ)
    (h : ∀ y < m, f (y + m) = - f y) :
    ∑ y ∈ Finset.range (2*m), f y = 0 := by
  rw [show 2*m = m + m by ring, Finset.sum_range_add]
  have h2 : ∑ x ∈ Finset.range m, f (m + x) = - ∑ x ∈ Finset.range m, f x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x hx => by
      rw [add_comm]
      exact h x (Finset.mem_range.mp hx)
  rw [h2]
  ring

lemma one_add_neg_one_pow (n : ℕ) :
    (1 : ℂ) + (-1)^n = if Even n then 2 else 0 := by
  by_cases h : Even n
  · rw [if_pos h, h.neg_one_pow]; norm_num
  · rw [if_neg h]
    have ho : Odd n := Nat.not_even_iff_odd.mp h
    rw [ho.neg_one_pow]; norm_num

end PaperA



open scoped BigOperators

namespace PaperA

lemma cexp_F (r : ℕ) (p : ZMod (2^r) × ZMod (2^r)) :
    cexp (Block2.form (.F r) p) =
      ZMod.stdAddChar (N := 2^r) (p.1^2 + p.1*p.2 + p.2^2) := by
  show cexp (((((p.1.val : ℤ)^2 + (p.1.val : ℤ)*(p.2.val : ℤ) + (p.2.val : ℤ)^2 : ℤ) : ℝ) / ((2:ℝ)^r) : ℝ) : QZ) = _
  rw [show ((2:ℝ)^r) = ((2^r : ℕ) : ℝ) by push_cast; ring]
  rw [cexp_div_eq_stdAddChar]
  congr 1
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

noncomputable def qexp (r : ℕ) (a b : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a ^ 2 + a * b + b ^ 2 : ℕ) : ℂ) / ((2 ^ r : ℕ) : ℂ))

lemma exp_pi_mul_I_nat (n : ℕ) : Complex.exp (Real.pi * Complex.I * (n : ℂ)) = (-1 : ℂ)^n := by
  have h : Real.pi * Complex.I * (n : ℂ) = (n : ℂ) * (Real.pi * Complex.I) := by ring
  rw [h, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

lemma qexp_shift (r : ℕ) (hr : 2 ≤ r) (a b σ τ : ℕ) :
    qexp r (a + 2^(r-1)*σ) (b + 2^(r-1)*τ)
      = qexp r a b * (-1:ℂ)^((2*a+b)*σ + (a+2*b)*τ) := by
  unfold qexp
  rw [← exp_pi_mul_I_nat]
  rw [← Complex.exp_add]
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  set M := 2^(r-1) with hM
  set K := 2^(r-2) with hK
  set z := (2*a+b)*σ + (a+2*b)*τ with hz
  set w := σ^2 + σ*τ + τ^2 with hw
  refine ⟨((K * w : ℕ) : ℤ), ?_⟩
  have h2r : 2^r = 2 * M := by
    rw [hM]
    have h : r = (r - 1) + 1 := by omega
    nth_rewrite 1 [h]
    rw [pow_succ]
    ring
  have hM2 : M = 2 * K := by
    rw [hM, hK]
    have h : r - 1 = (r - 2) + 1 := by omega
    nth_rewrite 1 [h]
    rw [pow_succ]
    ring
  have hQ' : (a + M*σ)^2 + (a + M*σ)*(b + M*τ) + (b + M*τ)^2
      = (a^2 + a*b + b^2) + M*z + M^2*w := by
    rw [hz, hw]; ring
  have hK0 : (K : ℂ) ≠ 0 := by
    rw [hK]
    exact_mod_cast (pow_ne_zero (r - 2) (by norm_num : (2:ℕ) ≠ 0))
  rw [hQ', h2r, hM2]
  push_cast
  field_simp

lemma sum_neg_one_pow_mul_two_add (x y : ℕ) :
    (∑ σ ∈ Finset.range 2, (-1 : ℂ)^((2*x+y)*σ)) = 1 + (-1)^y := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [zero_add, mul_zero, pow_zero, one_mul, mul_one]
  congr 1
  rw [show 2*x+y = y + 2*x by ring, pow_add]
  have h : (-1 : ℂ)^(2*x) = 1 := by
    rw [show 2*x = 2 * x by ring, pow_mul]
    norm_num
  rw [h, mul_one]

lemma sum_neg_one_pow_mul_add_two (x y : ℕ) :
    (∑ τ ∈ Finset.range 2, (-1 : ℂ)^((x+2*y)*τ)) = 1 + (-1)^x := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [zero_add, mul_zero, pow_zero, one_mul, mul_one]
  congr 1
  rw [show x+2*y = x + 2*y by ring, pow_add]
  have h : (-1 : ℂ)^(2*y) = 1 := by
    rw [show 2*y = 2 * y by ring, pow_mul]
    norm_num
  rw [h, mul_one]

lemma sum_qexp_factor (r : ℕ) (hr : 2 ≤ r) (x y : ℕ) :
    (∑ σ ∈ Finset.range 2, ∑ τ ∈ Finset.range 2,
        qexp r (x + 2^(r-1)*σ) (y + 2^(r-1)*τ))
      = qexp r x y * ((1 + (-1)^y) * (1 + (-1)^x)) := by
  have hq : ∀ σ τ : ℕ,
      qexp r (x + 2^(r-1)*σ) (y + 2^(r-1)*τ)
        = qexp r x y * ((-1:ℂ)^((2*x+y)*σ) * (-1)^((x+2*y)*τ)) := by
    intro σ τ
    rw [qexp_shift r hr x y σ τ, pow_add]
  calc (∑ σ ∈ Finset.range 2, ∑ τ ∈ Finset.range 2,
        qexp r (x + 2^(r-1)*σ) (y + 2^(r-1)*τ))
      = ∑ σ ∈ Finset.range 2, ∑ τ ∈ Finset.range 2,
          qexp r x y * ((-1:ℂ)^((2*x+y)*σ) * (-1)^((x+2*y)*τ)) := by
        apply Finset.sum_congr rfl; intro σ _
        apply Finset.sum_congr rfl; intro τ _
        exact hq σ τ
    _ = qexp r x y * ((∑ σ ∈ Finset.range 2, (-1:ℂ)^((2*x+y)*σ))
          * (∑ τ ∈ Finset.range 2, (-1:ℂ)^((x+2*y)*τ))) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro σ _
        rw [Finset.mul_sum]
    _ = qexp r x y * ((1 + (-1)^y) * (1 + (-1)^x)) := by
        rw [sum_neg_one_pow_mul_two_add x y, sum_neg_one_pow_mul_add_two x y]

end PaperA

namespace PaperA

lemma sum_even_factor (f : ℕ → ℕ → ℂ) (K : ℕ) :
    (∑ x ∈ Finset.range (2*K), ∑ y ∈ Finset.range (2*K),
        f x y * ((1 + (-1:ℂ)^y) * (1 + (-1)^x)))
      = 4 * ∑ u ∈ Finset.range K, ∑ v ∈ Finset.range K, f (2*u) (2*v) := by
  have key : ∀ n : ℕ, (-1:ℂ)^(2*n) = 1 := by
    intro n
    rw [show 2*n = 2 * n by ring, pow_mul]
    norm_num
  have key1 : ∀ n : ℕ, (1:ℂ) + (-1)^(2*n+1) = 0 := by
    intro n
    rw [show 2*n+1 = 2*n + 1 by ring, pow_add, pow_one, key n]
    ring
  have key2 : ∀ n : ℕ, (1:ℂ) + (-1)^(2*n) = 2 := by
    intro n; rw [key n]; norm_num
  rw [sum_range_two_mul_eq
    (fun x => ∑ y ∈ Finset.range (2*K), f x y * ((1 + (-1:ℂ)^y) * (1 + (-1)^x))) K]
  have hodd : (∑ u ∈ Finset.range K, ∑ y ∈ Finset.range (2*K),
      f (2*u+1) y * ((1 + (-1:ℂ)^y) * (1 + (-1)^(2*u+1)))) = 0 := by
    apply Finset.sum_eq_zero; intro u hu
    apply Finset.sum_eq_zero; intro y hy
    rw [key1 u]; ring
  rw [hodd, add_zero]
  have heven : ∀ u ∈ Finset.range K,
      (∑ y ∈ Finset.range (2*K), f (2*u) y * ((1 + (-1:ℂ)^y) * (1 + (-1)^(2*u))))
        = 4 * ∑ v ∈ Finset.range K, f (2*u) (2*v) := by
    intro u hu
    rw [key2 u]
    rw [sum_range_two_mul_eq (fun y => f (2*u) y * ((1 + (-1:ℂ)^y) * 2)) K]
    have hodd' : (∑ v ∈ Finset.range K, f (2*u) (2*v+1) * ((1 + (-1:ℂ)^(2*v+1)) * 2)) = 0 := by
      apply Finset.sum_eq_zero; intro v hv
      rw [key1 v]; ring
    rw [hodd', add_zero]
    have heven' : ∀ v ∈ Finset.range K,
        f (2*u) (2*v) * ((1 + (-1:ℂ)^(2*v)) * 2) = 4 * f (2*u) (2*v) := by
      intro v hv
      rw [key2 v]; ring
    rw [Finset.sum_congr rfl heven', Finset.mul_sum]
  rw [Finset.sum_congr rfl heven, Finset.mul_sum]

end PaperA

namespace PaperA

lemma qexp_two_mul (r : ℕ) (hr : 2 ≤ r) (u v : ℕ) :
    qexp r (2*u) (2*v) = qexp (r-2) u v := by
  unfold qexp
  congr 1
  have h2 : 2^r = 4 * 2^(r-2) := by
    have h : r = (r-2)+2 := by omega
    nth_rewrite 1 [h]
    rw [pow_add]
    ring
  have hQ : (2*u)^2 + (2*u)*(2*v) + (2*v)^2 = 4 * (u^2 + u*v + v^2) := by ring
  rw [hQ, h2]
  push_cast
  have h4 : ((2^(r-2) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero (r-2) (by norm_num : (2:ℕ) ≠ 0))
  field_simp

end PaperA

namespace PaperA

lemma GF_recurrence_sum (r : ℕ) (hr : 2 ≤ r) :
    (∑ a ∈ Finset.range (2^r), ∑ b ∈ Finset.range (2^r), qexp r a b)
      = 4 * (∑ u ∈ Finset.range (2^(r-2)), ∑ v ∈ Finset.range (2^(r-2)), qexp (r-2) u v) := by
  have h2r : 2^r = 2 * 2^(r-1) := by
    have h : 2^r = 2^((r-1)+1) := by
      congr 1; omega
    rw [h, pow_succ]
    ring
  have hM2 : 2^(r-1) = 2 * 2^(r-2) := by
    have h : 2^(r-1) = 2^((r-2)+1) := by
      congr 1; omega
    rw [h, pow_succ]
    ring
  -- Step 1: expand double sum into 4-fold sum over digits
  have step1 : (∑ a ∈ Finset.range (2^r), ∑ b ∈ Finset.range (2^r), qexp r a b)
      = ∑ σ ∈ Finset.range 2, ∑ x ∈ Finset.range (2^(r-1)),
          ∑ τ ∈ Finset.range 2, ∑ y ∈ Finset.range (2^(r-1)),
            qexp r (x + 2^(r-1)*σ) (y + 2^(r-1)*τ) := by
    rw [h2r, sum_range_shift_eq]
    apply Finset.sum_congr rfl; intro σ hσ
    apply Finset.sum_congr rfl; intro x hx
    rw [sum_range_shift_eq]
  rw [step1]
  -- Step 2: reorder sums
  have step2 : (∑ σ ∈ Finset.range 2, ∑ x ∈ Finset.range (2^(r-1)),
          ∑ τ ∈ Finset.range 2, ∑ y ∈ Finset.range (2^(r-1)),
            qexp r (x + 2^(r-1)*σ) (y + 2^(r-1)*τ))
      = ∑ x ∈ Finset.range (2^(r-1)), ∑ y ∈ Finset.range (2^(r-1)),
          ∑ σ ∈ Finset.range 2, ∑ τ ∈ Finset.range 2,
            qexp r (x + 2^(r-1)*σ) (y + 2^(r-1)*τ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x hx
    calc (∑ σ ∈ Finset.range 2, ∑ τ ∈ Finset.range 2,
            ∑ y ∈ Finset.range (2^(r-1)), qexp r (x + 2^(r-1)*σ) (y + 2^(r-1)*τ))
        = ∑ σ ∈ Finset.range 2, ∑ y ∈ Finset.range (2^(r-1)),
            ∑ τ ∈ Finset.range 2, qexp r (x + 2^(r-1)*σ) (y + 2^(r-1)*τ) := by
          apply Finset.sum_congr rfl; intro σ hσ
          rw [Finset.sum_comm]
      _ = ∑ y ∈ Finset.range (2^(r-1)), ∑ σ ∈ Finset.range 2,
            ∑ τ ∈ Finset.range 2, qexp r (x + 2^(r-1)*σ) (y + 2^(r-1)*τ) := by
          rw [Finset.sum_comm]
  rw [step2]
  -- Step 3: factor inner sum
  have step3 : (∑ x ∈ Finset.range (2^(r-1)), ∑ y ∈ Finset.range (2^(r-1)),
          ∑ σ ∈ Finset.range 2, ∑ τ ∈ Finset.range 2,
            qexp r (x + 2^(r-1)*σ) (y + 2^(r-1)*τ))
      = ∑ x ∈ Finset.range (2^(r-1)), ∑ y ∈ Finset.range (2^(r-1)),
          qexp r x y * ((1 + (-1)^y) * (1 + (-1)^x)) := by
    apply Finset.sum_congr rfl; intro x hx
    apply Finset.sum_congr rfl; intro y hy
    exact sum_qexp_factor r hr x y
  rw [step3]
  -- Step 4: even restriction
  rw [hM2, sum_even_factor (fun x y => qexp r x y) (2^(r-2))]
  congr 1
  -- Step 5: qexp r (2u)(2v) = qexp (r-2) u v
  apply Finset.sum_congr rfl; intro u hu
  apply Finset.sum_congr rfl; intro v hv
  exact qexp_two_mul r hr u v

end PaperA

namespace PaperA

lemma gaussSum_F_eq (r : ℕ) :
    gaussSum (Block2.form (.F r)) =
      ∑ a ∈ Finset.range (2^r), ∑ b ∈ Finset.range (2^r), qexp r a b := by
  haveI : NeZero (2^r) := ⟨pow_ne_zero r (by norm_num)⟩
  change (∑ p : ZMod (2^r) × ZMod (2^r), cexp (Block2.form (.F r) p)) = _
  simp only [cexp_F, Fintype.sum_prod_type]
  rw [sum_ZMod_eq_sum_range (2^r)
    (fun a : ZMod (2^r) => ∑ b : ZMod (2^r), ZMod.stdAddChar (N := 2^r) (a^2 + a*b + b^2))]
  apply Finset.sum_congr rfl
  intro a ha
  rw [sum_ZMod_eq_sum_range (2^r)
    (fun b : ZMod (2^r) => ZMod.stdAddChar (N := 2^r) ((a : ZMod (2^r))^2 + (a : ZMod (2^r))*b + b^2))]
  apply Finset.sum_congr rfl
  intro b hb
  have hcast : ((a : ZMod (2^r))^2 + (a : ZMod (2^r))*(b : ZMod (2^r)) + (b : ZMod (2^r))^2 : ZMod (2^r))
      = (((a ^ 2 + a * b + b ^ 2 : ℕ) : ℤ) : ZMod (2^r)) := by
    push_cast
    ring
  rw [hcast, ZMod.stdAddChar_coe]
  unfold qexp
  congr 2

end PaperA

namespace PaperA

lemma gaussSum_F_zero : gaussSum (Block2.form (.F 0)) = 1 := by
  rw [gaussSum_F_eq 0]
  simp only [pow_zero, Finset.range_one, Finset.sum_singleton]
  unfold qexp
  norm_num

lemma qexp_one_eq (a b : ℕ) : qexp 1 a b = (-1:ℂ)^(a^2 + a*b + b^2) := by
  unfold qexp
  have h : 2 * Real.pi * Complex.I * ((a ^ 2 + a * b + b ^ 2 : ℕ) : ℂ) / ((2 ^ 1 : ℕ) : ℂ)
      = Real.pi * Complex.I * ((a ^ 2 + a * b + b ^ 2 : ℕ) : ℂ) := by
    push_cast
    ring
  rw [h, exp_pi_mul_I_nat]

lemma gaussSum_F_one : gaussSum (Block2.form (.F 1)) = -2 := by
  rw [gaussSum_F_eq 1]
  simp only [qexp_one_eq]
  change (∑ x ∈ Finset.range 2, ∑ y ∈ Finset.range 2, (-1:ℂ)^(x^2 + x*y + y^2)) = -2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma gaussSum_F_recurrence (r : ℕ) (hr : 2 ≤ r) :
    gaussSum (Block2.form (.F r)) = 4 * gaussSum (Block2.form (.F (r-2))) := by
  rw [gaussSum_F_eq r, gaussSum_F_eq (r-2), GF_recurrence_sum r hr]

lemma gaussSum_F_val (r : ℕ) : gaussSum (Block2.form (.F r)) = (-2 : ℂ)^r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 => rw [gaussSum_F_zero]; norm_num
    | 1 => rw [gaussSum_F_one]; norm_num
    | k + 2 =>
        rw [gaussSum_F_recurrence (k+2) (by omega),
          show k + 2 - 2 = k by omega, ih k (by omega)]
        rw [pow_add]
        norm_num
        ring

theorem tau_F_block (r : ℕ) (hr : 1 ≤ r) :
    tau (Block2.form (.F r)) = (-1 : ℂ) ^ r := by
  rw [tau, gaussSum_F_val r]
  have hcard : Fintype.card (ZMod (2^r) × ZMod (2^r)) = 2^r * 2^r := by simp [ZMod.card]
  have hsqrt : Real.sqrt ((Fintype.card (ZMod (2^r) × ZMod (2^r)) : ℕ) : ℝ) = (2^r : ℝ) := by
    rw [hcard]
    rw [show (((2^r * 2^r : ℕ)) : ℝ) = ((2^r : ℝ))^2 by push_cast; ring]
    exact Real.sqrt_sq (by positivity)
  have hcast : ((Real.sqrt ((Fintype.card (ZMod (2^r) × ZMod (2^r)) : ℕ) : ℝ) : ℝ) : ℂ)
      = (2^r : ℂ) := by
    rw [hsqrt]
    push_cast
    ring
  change (-2 : ℂ)^r / ((Real.sqrt ((Fintype.card (ZMod (2^r) × ZMod (2^r)) : ℕ) : ℝ) : ℝ) : ℂ) = (-1)^r
  rw [hcast]
  rw [show (-2 : ℂ) = (-1) * 2 by norm_num, mul_pow]
  have h2 : (2^r : ℂ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero r (by norm_num : (2:ℕ) ≠ 0))
  field_simp

end PaperA



open scoped BigOperators

namespace PaperA

lemma cexp_E (r : ℕ) (p : ZMod (2^r) × ZMod (2^r)) :
    cexp (Block2.form (.E r) p) = ZMod.stdAddChar (N := 2^r) (p.1 * p.2) := by
  show cexp (((((p.1.val : ℤ) * (p.2.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ r) : ℝ) : QZ) = _
  rw [show (((2 : ℝ) ^ r)) = ((2 ^ r : ℕ) : ℝ) by push_cast; ring]
  rw [cexp_div_eq_stdAddChar]
  congr 1
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem tau_E_block (r : ℕ) (hr : 1 ≤ r) :
    tau (Block2.form (.E r)) = 1 := by
  haveI : NeZero (2^r) := ⟨pow_ne_zero r (by norm_num)⟩
  have hgauss : gaussSum (Block2.form (.E r)) = (2^r : ℂ) := by
    change (∑ p : ZMod (2^r) × ZMod (2^r), cexp (Block2.form (.E r) p)) = (2^r : ℂ)
    simp only [cexp_E, Fintype.sum_prod_type]
    have hinner : ∀ a : ZMod (2^r),
        ∑ b : ZMod (2^r), ZMod.stdAddChar (N := 2^r) (a * b) =
          ((if a = 0 then 2^r else 0 : ℕ) : ℂ) := by
      intro a
      have h := AddChar.sum_mulShift (ψ := ZMod.stdAddChar (N := 2^r)) a
        (ZMod.isPrimitive_stdAddChar (2^r))
      rw [ZMod.card] at h
      rw [← h]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_comm]
    simp only [hinner]
    simp [Finset.sum_ite_eq']
  rw [tau, hgauss]
  change (2^r : ℂ) / (Real.sqrt (Fintype.card (ZMod (2^r) × ZMod (2^r))) : ℂ) = 1
  have hcard : Fintype.card (ZMod (2^r) × ZMod (2^r)) = 2^r * 2^r := by simp [ZMod.card]
  rw [hcard]
  have hsqrt : Real.sqrt (((2^r * 2^r : ℕ)) : ℝ) = (2^r : ℝ) := by
    rw [show (((2^r * 2^r : ℕ)) : ℝ) = ((2^r : ℝ))^2 by push_cast; ring]
    exact Real.sqrt_sq (by positivity)
  rw [hsqrt]
  have hcast : ((2^r : ℝ) : ℂ) = (2^r : ℂ) := by push_cast; ring
  rw [hcast]
  exact div_self (by exact_mod_cast (pow_ne_zero r (by norm_num : (2:ℕ) ≠ 0)))

end PaperA



open scoped BigOperators

namespace PaperA

lemma cexp_C (r : ℕ) (t : ℤ) (x : ZMod (2^r)) :
    cexp (Block2.form (.C r t) x) =
      ZMod.stdAddChar (N := 2^(r+1)) ((t * (x.val : ℤ)^2 : ℤ) : ZMod (2^(r+1))) := by
  show cexp (((((t * (x.val : ℤ)^2 : ℤ) : ℝ) / ((2:ℝ)^(r+1)) : ℝ) : QZ)) = _
  rw [show ((2:ℝ)^(r+1)) = ((2^(r+1) : ℕ) : ℝ) by push_cast; ring]
  rw [cexp_div_eq_stdAddChar]

noncomputable def cexpC (r : ℕ) (t : ℤ) (x : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((t * (x : ℤ)^2 : ℤ) : ℂ) / ((2^(r+1) : ℕ) : ℂ))

lemma gaussSum_C_eq (r : ℕ) (t : ℤ) :
    gaussSum (Block2.form (.C r t)) =
      ∑ x ∈ Finset.range (2^r), cexpC r t x := by
  haveI : NeZero (2^(r+1)) := ⟨pow_ne_zero (r+1) (by norm_num)⟩
  change (∑ x : ZMod (2^r), cexp (Block2.form (.C r t) x)) = _
  simp only [cexp_C]
  rw [sum_ZMod_eq_sum_range (2^r) (fun x : ZMod (2^r) =>
    ZMod.stdAddChar (N := 2^(r+1)) ((t * (x.val : ℤ)^2 : ℤ) : ZMod (2^(r+1))))]
  apply Finset.sum_congr rfl
  intro x hx
  rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hx)]
  rw [ZMod.stdAddChar_coe]
  unfold cexpC
  rfl

lemma cexpC_even (r : ℕ) (hr : 2 ≤ r) (t : ℤ) (y : ℕ) :
    cexpC r t (2*y) = cexpC (r-2) t y := by
  unfold cexpC
  congr 1
  have hexp : (r - 2) + 1 = r - 1 := by omega
  rw [hexp]
  have h2 : 2^r = 4 * 2^(r-2) := by
    have h : r = (r-2)+2 := by omega
    nth_rewrite 1 [h]
    rw [pow_add]
    ring
  have h2' : 2^(r+1) = 4 * 2^(r-1) := by
    have h : r + 1 = (r-1)+2 := by omega
    nth_rewrite 1 [h]
    rw [pow_add]
    ring
  have hsq : ((2*y : ℕ) : ℤ)^2 = 4 * (y : ℤ)^2 := by push_cast; ring
  rw [hsq, h2']
  push_cast
  have h4 : ((2^(r-1) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero (r-1) (by norm_num : (2:ℕ) ≠ 0))
  field_simp

end PaperA

namespace PaperA

noncomputable def gfun (r : ℕ) (t : ℤ) (y : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((t * ((y * (y+1) : ℕ) : ℤ) : ℂ)) / ((2^(r-1) : ℕ) : ℂ))

lemma cexpC_odd (r : ℕ) (hr : 2 ≤ r) (t : ℤ) (y : ℕ) :
    cexpC r t (2*y+1) = cexpC r t 1 * gfun r t y := by
  unfold cexpC gfun
  rw [← Complex.exp_add]
  congr 1
  have h2' : 2^(r+1) = 4 * 2^(r-1) := by
    have h : r + 1 = (r-1)+2 := by omega
    nth_rewrite 1 [h]
    rw [pow_add]
    ring
  have hsq : (2*(y:ℤ)+1)^2 = 1 + 4*((y:ℤ)*((y:ℤ)+1)) := by ring
  have hcast : (((2*y+1 : ℕ) : ℤ)) = 2*(y:ℤ)+1 := by push_cast; ring
  have hcast2 : (((y*(y+1) : ℕ) : ℤ)) = (y:ℤ)*((y:ℤ)+1) := by push_cast; ring
  rw [hcast, hsq, hcast2, h2']
  push_cast
  have h4 : ((2^(r-1) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero (r-1) (by norm_num : (2:ℕ) ≠ 0))
  field_simp

end PaperA

namespace PaperA

lemma gfun_shift (r : ℕ) (hr : 3 ≤ r) (t : ℤ) (ht : Odd t) (y : ℕ) :
    gfun r t (y + 2^(r-2)) = - gfun r t y := by
  unfold gfun
  rw [← neg_one_mul, ← Complex.exp_pi_mul_I, ← Complex.exp_add]
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  set m := 2^(r-2) with hm
  have hm_even : Even m := by
    obtain ⟨j, hj⟩ : ∃ j, r - 2 = j + 1 := ⟨r - 3, by omega⟩
    rw [hm, hj, pow_succ]
    exact ⟨2^j, by ring⟩
  have hodd1 : Odd (2*(y:ℤ) + 1 + (m:ℤ)) := by
    have h1 : Odd (2*(y:ℤ) + 1) := by
      have := odd_two_mul_add_one (y:ℤ)
      simpa using this
    exact h1.add_even (by exact_mod_cast hm_even)
  have hodd2 : Odd (t * (2*(y:ℤ) + 1 + (m:ℤ))) := Odd.mul ht hodd1
  have heven : Even (t * (2*(y:ℤ) + 1 + (m:ℤ)) - 1) := by
    have h1 : Odd (1:ℤ) := odd_one
    exact Odd.sub_odd hodd2 h1
  obtain ⟨k, hk⟩ := heven
  refine ⟨k, ?_⟩
  have h2pow : 2^(r-1) = 2 * m := by
    rw [hm]
    have h : r - 1 = (r-2)+1 := by omega
    nth_rewrite 1 [h]
    rw [pow_succ]
    ring
  have hdiff : (((y + m) * (y + m + 1) : ℕ) : ℤ)
      = ((y * (y+1) : ℕ) : ℤ) + m * (2*(y:ℤ) + 1 + (m:ℤ)) := by
    push_cast; ring
  have hm0 : ((2^(r-1) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero (r-1) (by norm_num : (2:ℕ) ≠ 0))
  have hm0' : ((m : ℕ) : ℂ) ≠ 0 := by
    rw [hm]
    exact_mod_cast (pow_ne_zero (r-2) (by norm_num : (2:ℕ) ≠ 0))
  have hkC : (t : ℂ) * (2*(y:ℂ) + 1 + (m:ℂ)) = 1 + 2*(k:ℂ) := by
    have h := congrArg (fun z : ℤ => (z : ℂ)) hk
    push_cast at h
    linear_combination h
  rw [hdiff, h2pow]
  push_cast
  rw [h2pow] at hm0
  field_simp
  linear_combination (↑m : ℂ) * hkC

lemma cexpC_period (r : ℕ) (hr : 3 ≤ r) (t : ℤ) (u : ℕ) :
    cexpC (r-2) t (u + 2^(r-2)) = cexpC (r-2) t u := by
  unfold cexpC
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨t * ((u : ℤ) + 2^(r-3)), ?_⟩
  have h1 : (r - 2) + 1 = r - 1 := by omega
  have h2pow : 2^(r-1) = 2 * 2^(r-2) := by
    have h2 : r - 1 = (r - 2) + 1 := by omega
    nth_rewrite 1 [h2]
    rw [pow_succ]
    ring
  have h3c : (2 : ℂ)^(r-2) = 2 * (2 : ℂ)^(r-3) := by
    have h3 : r - 2 = (r - 3) + 1 := by omega
    nth_rewrite 1 [h3]
    rw [pow_succ]
    ring
  rw [h1, h2pow]
  push_cast
  have hm0 : ((2^(r-2) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero (r-2) (by norm_num : (2:ℕ) ≠ 0))
  field_simp
  rw [h3c]
  ring

end PaperA

namespace PaperA

lemma sum_range_two_mul_eq' (f : ℕ → ℂ) (m : ℕ) :
    ∑ k ∈ Finset.range (2*m), f k =
      ∑ j ∈ Finset.range m, f (2*j) + ∑ j ∈ Finset.range m, f (2*j+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 2 * (m + 1) = 2*m + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ (fun j => f (2*j)) m,
        Finset.sum_range_succ (fun j => f (2*j+1)) m]
      ring

lemma sum_range_two_mul_period' (f : ℕ → ℂ) (m : ℕ)
    (h : ∀ u < m, f (u + m) = f u) :
    ∑ y ∈ Finset.range (2*m), f y = 2 * ∑ u ∈ Finset.range m, f u := by
  rw [show 2*m = m + m by ring, Finset.sum_range_add]
  have h2 : ∑ x ∈ Finset.range m, f (m + x) = ∑ x ∈ Finset.range m, f x :=
    Finset.sum_congr rfl fun x hx => by
      rw [add_comm]
      exact h x (Finset.mem_range.mp hx)
  rw [h2]
  ring

lemma sum_range_two_mul_cancel' (f : ℕ → ℂ) (m : ℕ)
    (h : ∀ y < m, f (y + m) = - f y) :
    ∑ y ∈ Finset.range (2*m), f y = 0 := by
  rw [show 2*m = m + m by ring, Finset.sum_range_add]
  have h2 : ∑ x ∈ Finset.range m, f (m + x) = - ∑ x ∈ Finset.range m, f x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x hx => by
      rw [add_comm]
      exact h x (Finset.mem_range.mp hx)
  rw [h2]
  ring

lemma gaussSum_C_recurrence (r : ℕ) (hr : 3 ≤ r) (t : ℤ) (ht : Odd t) :
    gaussSum (Block2.form (.C r t)) = 2 * gaussSum (Block2.form (.C (r-2) t)) := by
  rw [gaussSum_C_eq r t, gaussSum_C_eq (r-2) t]
  have hr2 : 2 ≤ r := by omega
  have h2r : 2^r = 2 * 2^(r-1) := by
    have h : r = (r - 1) + 1 := by omega
    nth_rewrite 1 [h]
    rw [pow_succ]
    ring
  have h2r1 : 2^(r-1) = 2 * 2^(r-2) := by
    have h : r - 1 = (r - 2) + 1 := by omega
    nth_rewrite 1 [h]
    rw [pow_succ]
    ring
  rw [h2r, sum_range_two_mul_eq' (fun x => cexpC r t x) (2^(r-1))]
  have heven : (∑ y ∈ Finset.range (2^(r-1)), cexpC r t (2*y))
      = 2 * ∑ u ∈ Finset.range (2^(r-2)), cexpC (r-2) t u := by
    have h1 : ∀ y, cexpC r t (2*y) = cexpC (r-2) t y := fun y => cexpC_even r hr2 t y
    simp only [h1]
    rw [h2r1, sum_range_two_mul_period' (fun u => cexpC (r-2) t u) (2^(r-2))
      (fun u hu => cexpC_period r hr t u)]
  have hodd : (∑ y ∈ Finset.range (2^(r-1)), cexpC r t (2*y+1)) = 0 := by
    have h1 : ∀ y, cexpC r t (2*y+1) = cexpC r t 1 * gfun r t y := fun y => cexpC_odd r hr2 t y
    simp only [h1]
    rw [← Finset.mul_sum]
    have h2 : ∑ y ∈ Finset.range (2^(r-1)), gfun r t y = 0 := by
      rw [h2r1]
      exact sum_range_two_mul_cancel' (fun y => gfun r t y) (2^(r-2))
        (fun y hy => gfun_shift r hr t ht y)
    rw [h2, mul_zero]
  rw [heven, hodd, add_zero]

end PaperA

namespace PaperA

lemma tau_C_step (r : ℕ) (hr : 3 ≤ r) (t : ℤ) (ht : Odd t) :
    tau (Block2.form (.C r t)) = tau (Block2.form (.C (r-2) t)) := by
  rw [tau, tau, gaussSum_C_recurrence r hr t ht]
  change 2 * gaussSum (Block2.form (.C (r-2) t)) / (Real.sqrt (Fintype.card (ZMod (2^r)) : ℝ) : ℂ)
    = gaussSum (Block2.form (.C (r-2) t)) / (Real.sqrt (Fintype.card (ZMod (2^(r-2))) : ℝ) : ℂ)
  have hcard1 : Fintype.card (ZMod (2^r)) = 2^r := ZMod.card _
  have hcard2 : Fintype.card (ZMod (2^(r-2))) = 2^(r-2) := ZMod.card _
  rw [hcard1, hcard2]
  have hpow : ((2^r : ℕ) : ℝ) = 4 * ((2^(r-2) : ℕ) : ℝ) := by
    have h : r = (r-2)+2 := by omega
    nth_rewrite 1 [h]
    rw [pow_add]
    push_cast
    ring
  have hsqrt : Real.sqrt ((2^r : ℕ) : ℝ) = 2 * Real.sqrt ((2^(r-2) : ℕ) : ℝ) := by
    rw [hpow, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    norm_num
  have hpos : 0 < ((2^(r-2) : ℕ) : ℝ) := by positivity
  have hsqpos : 0 < Real.sqrt ((2^(r-2) : ℕ) : ℝ) := Real.sqrt_pos.mpr hpos
  have hne : ((Real.sqrt ((2^(r-2) : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hsqpos)
  rw [hsqrt]
  push_cast
  field_simp

end PaperA

namespace PaperA

def eps2 (t : ℤ) : ℕ := if t % 8 = 1 ∨ t % 8 = 7 then 0 else 1

lemma gaussSum_C_one (t : ℤ) :
    gaussSum (Block2.form (.C 1 t)) = 1 + Complex.exp (Real.pi * Complex.I * (t : ℂ) / 2) := by
  rw [gaussSum_C_eq 1 t]
  simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  unfold cexpC
  norm_num
  congr 1
  push_cast
  ring

end PaperA

namespace PaperA

lemma exp_eps2_case_one (t : ℤ) (h4 : t % 4 = 1) :
    ((t + 4 * (1 : ℤ) * (eps2 t : ℤ)) % 8).toNat = 1 := by
  unfold eps2
  have ht8 : t % 8 = 1 ∨ t % 8 = 5 := by omega
  rcases ht8 with h8 | h8
  · rw [if_pos (by omega)]
    have hmod : (t + 4 * (1 : ℤ) * ((0:ℕ) : ℤ)) % 8 = 1 := by
      push_cast; omega
    rw [hmod]; simp
  · rw [if_neg (by omega)]
    have hmod : (t + 4 * (1 : ℤ) * ((1:ℕ) : ℤ)) % 8 = 1 := by
      push_cast; omega
    rw [hmod]; simp

lemma exp_eps2_case_three (t : ℤ) (h4 : t % 4 = 3) :
    ((t + 4 * (1 : ℤ) * (eps2 t : ℤ)) % 8).toNat = 7 := by
  unfold eps2
  have ht8 : t % 8 = 3 ∨ t % 8 = 7 := by omega
  rcases ht8 with h8 | h8
  · rw [if_neg (by omega)]
    have hmod : (t + 4 * (1 : ℤ) * ((1:ℕ) : ℤ)) % 8 = 7 := by
      push_cast; omega
    rw [hmod]; simp
  · rw [if_pos (by omega)]
    have hmod : (t + 4 * (1 : ℤ) * ((0:ℕ) : ℤ)) % 8 = 7 := by
      push_cast; omega
    rw [hmod]; simp

end PaperA

namespace PaperA

lemma zeta8_eq_one_add_I : zeta8 = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
  rw [zeta8]
  have h : 2 * Real.pi * Complex.I / 8 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have h2 : ((Real.sqrt 2 : ℝ) * Real.sqrt 2 : ℝ) = 2 := by
      rw [← sq]; exact this
    exact_mod_cast h2
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro h0
    have := congrArg (fun z : ℂ => z * z) h0
    simp [hsq] at this
  have hhalf : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℂ) = 1 := by
    rw [show ((Real.sqrt 2 / 2 : ℝ) : ℂ) = (Real.sqrt 2 : ℂ)/2 by push_cast; ring]
    linear_combination (1/2 : ℂ) * hsq
  field_simp
  linear_combination Complex.I * hhalf + hhalf

lemma exp_pi_I_half_eq_one (t : ℤ) (h : t % 4 = 1) :
    Complex.exp (Real.pi * Complex.I * (t : ℂ) / 2) = Complex.I := by
  have ht : t = 1 + 4 * (t / 4) := by
    have := Int.emod_add_mul_ediv t 4
    rw [h] at this
    linarith
  have harg : Real.pi * Complex.I * (t : ℂ) / 2
      = Real.pi / 2 * Complex.I + ((t / 4 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    conv_lhs => rw [ht]
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_pi_div_two_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma exp_pi_I_half_eq_neg_I (t : ℤ) (h : t % 4 = 3) :
    Complex.exp (Real.pi * Complex.I * (t : ℂ) / 2) = -Complex.I := by
  have ht : t = 3 + 4 * (t / 4) := by
    have := Int.emod_add_mul_ediv t 4
    rw [h] at this
    linarith
  have harg : Real.pi * Complex.I * (t : ℂ) / 2
      = Real.pi / 2 * Complex.I + Real.pi * Complex.I + ((t / 4 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    conv_lhs => rw [ht]
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_pi_div_two_mul_I, Complex.exp_pi_mul_I,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]
  ring

lemma tau_C_one (t : ℤ) (ht : Odd t) :
    tau (Block2.form (.C 1 t)) = zeta8 ^ ((t + 4 * (1 : ℤ) * (eps2 t : ℤ)) % 8).toNat := by
  have htau : tau (Block2.form (.C 1 t))
      = (1 + Complex.exp (Real.pi * Complex.I * (t : ℂ) / 2)) / (Real.sqrt 2 : ℂ) := by
    rw [tau, gaussSum_C_one t]
    have hcard : Fintype.card (Block2.C 1 t).group = 2 := by
      exact ZMod.card (2^1)
    rw [hcard]
    norm_num
  rw [htau]
  have h4 : t % 4 = 1 ∨ t % 4 = 3 := by
    have h2 : t % 2 = 1 := Int.odd_iff.mp ht
    omega
  rcases h4 with h4 | h4
  · rw [exp_pi_I_half_eq_one t h4, exp_eps2_case_one t h4, pow_one]
    exact (zeta8_eq_one_add_I).symm
  · rw [exp_pi_I_half_eq_neg_I t h4, exp_eps2_case_three t h4, ← star_zeta8]
    rw [zeta8_eq_one_add_I]
    simp

end PaperA

namespace PaperA

lemma exp_pi_I_mul_odd_int (a : ℤ) (ha : Odd a) :
    Complex.exp (Real.pi * Complex.I * (a : ℂ)) = -1 := by
  obtain ⟨k, hk⟩ := ha
  have h : Real.pi * Complex.I * (a : ℂ)
      = Real.pi * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hk]; push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma exp_two_pi_I_div_eight_eq_zeta8_pow (t : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / 8) = zeta8 ^ ((t % 8).toNat) := by
  rw [zeta8_pow_eq_exp]
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨t / 8, ?_⟩
  have ht : t = t % 8 + 8 * (t / 8) := by
    have := Int.emod_add_mul_ediv t 8
    linarith
  have htoNat : (((t % 8).toNat : ℕ) : ℂ) = ((t % 8 : ℤ) : ℂ) := by
    have h := Int.toNat_of_nonneg (Int.emod_nonneg t (by norm_num : (8:ℤ) ≠ 0))
    exact_mod_cast h
  rw [htoNat]
  conv_lhs => rw [ht]
  push_cast
  ring

lemma cexpC_two_zero (t : ℤ) : cexpC 2 t 0 = 1 := by
  unfold cexpC
  norm_num

lemma cexpC_two_one (t : ℤ) :
    cexpC 2 t 1 = Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / 8) := by
  unfold cexpC
  norm_num

lemma cexpC_two_two (t : ℤ) (ht : Odd t) : cexpC 2 t 2 = -1 := by
  unfold cexpC
  have harg : 2 * Real.pi * Complex.I * ((t * (((2:ℕ):ℤ)^2) : ℤ) : ℂ) / ((2^(2+1) : ℕ) : ℂ)
      = Real.pi * Complex.I * (t : ℂ) := by
    push_cast
    ring
  rw [harg, exp_pi_I_mul_odd_int t ht]

lemma cexpC_two_three (t : ℤ) :
    cexpC 2 t 3 = Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / 8) := by
  unfold cexpC
  have harg : 2 * Real.pi * Complex.I * ((t * (((3:ℕ):ℤ)^2) : ℤ) : ℂ) / ((2^(2+1) : ℕ) : ℂ)
      = 2 * Real.pi * Complex.I * (t : ℂ) / 8 + ((t:ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end PaperA

namespace PaperA

lemma gaussSum_C_two (t : ℤ) (ht : Odd t) :
    gaussSum (Block2.form (.C 2 t)) = 2 * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / 8) := by
  rw [gaussSum_C_eq 2 t]
  rw [show (2:ℕ)^2 = 4 by norm_num]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [cexpC_two_zero, cexpC_two_one, cexpC_two_two t ht, cexpC_two_three]
  ring

lemma tau_C_two (t : ℤ) (ht : Odd t) :
    tau (Block2.form (.C 2 t)) = zeta8 ^ ((t + 4 * (2 : ℤ) * (eps2 t : ℤ)) % 8).toNat := by
  have htau : tau (Block2.form (.C 2 t)) = zeta8 ^ ((t % 8).toNat) := by
    rw [tau, gaussSum_C_two t ht]
    have hcard : Fintype.card (Block2.C 2 t).group = 4 := by
      exact ZMod.card (2^2)
    rw [hcard]
    norm_num
    rw [exp_two_pi_I_div_eight_eq_zeta8_pow]
  rw [htau]
  congr 1
  have h : (t + 4 * (2 : ℤ) * (eps2 t : ℤ)) = t + 8 * (eps2 t : ℤ) := by ring
  rw [h, Int.add_mul_emod_self_left]

end PaperA

namespace PaperA

theorem tau_C_block (r : ℕ) (hr : 1 ≤ r) (t : ℤ) (ht : Odd t) :
    tau (Block2.form (.C r t)) = zeta8 ^ ((t + 4 * (r : ℤ) * (eps2 t : ℤ)) % 8).toNat := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 => omega
    | 1 => exact tau_C_one t ht
    | 2 => exact tau_C_two t ht
    | k + 3 =>
        rw [tau_C_step (k+3) (by omega) t ht,
          show k + 3 - 2 = k + 1 by omega, ih (k+1) (by omega) (by omega)]
        congr 1
        have h : t + 4 * ((k + 3 : ℕ) : ℤ) * (eps2 t : ℤ)
            = (t + 4 * ((k+1 : ℕ) : ℤ) * (eps2 t : ℤ)) + 8 * (eps2 t : ℤ) := by
          push_cast; ring
        rw [h, Int.add_mul_emod_self_left]

end PaperA



namespace PaperA

theorem hasPhase_C_block (r : ℕ) (hr : 1 ≤ r) (t : ℤ) (ht : Odd t) :
    HasPhase (Block2.form (.C r t)) (((t + 4 * (r : ℤ) * (eps2 t : ℤ)) : ℤ) : ZMod 8) := by
  rw [HasPhase, tau_C_block r hr t ht]
  congr 1
  set E : ℤ := t + 4 * (r : ℤ) * (eps2 t : ℤ) with hE
  have hval := ZMod.val_intCast (n := 8) E
  have hnn : 0 ≤ E % 8 := Int.emod_nonneg E (by norm_num)
  have hlt : E % 8 < 8 := Int.emod_lt_of_pos E (by norm_num)
  omega

theorem hasPhase_E_block (r : ℕ) (hr : 1 ≤ r) :
    HasPhase (Block2.form (.E r)) 0 := by
  rw [HasPhase, tau_E_block r hr]
  simp

theorem hasPhase_F_block (r : ℕ) (hr : 1 ≤ r) :
    HasPhase (Block2.form (.F r)) (4 * (r : ZMod 8)) := by
  rw [HasPhase, tau_F_block r hr]
  have hval : (4 * (r : ZMod 8)).val = (4 * r) % 8 := by
    rw [ZMod.val_mul]
    have h4 : (4 : ZMod 8).val = 4 := by
      rw [show (4 : ZMod 8) = ((4:ℕ) : ZMod 8) by norm_num]
      exact ZMod.val_natCast_of_lt (by norm_num)
    rw [h4, ZMod.val_natCast]
    simp [Nat.mul_mod]
  rw [hval]
  by_cases h : Even r
  · have hmod : (4 * r) % 8 = 0 := by
      obtain ⟨k, rfl⟩ := h
      omega
    rw [hmod, h.neg_one_pow]
    simp
  · have hodd : Odd r := Nat.not_even_iff_odd.mp h
    have hmod : (4 * r) % 8 = 4 := by
      obtain ⟨k, rfl⟩ := hodd
      omega
    rw [hmod, zeta8_pow_four, hodd.neg_one_pow]

end PaperA

namespace PaperA

def Isometric {A B : Type*} [AddCommGroup A] [AddCommGroup B] (q : A → QZ) (q' : B → QZ) : Prop :=
  ∃ e : A ≃+ B, ∀ x, q' (e x) = q x

/-! ## Paper A §7: higher Gauss sums and the quotient-form theorem (Q2) -/

open scoped Classical

section HigherGauss

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- `A[2^k] = {x ∈ A | 2^k • x = 0}`: the `2^k`-torsion subgroup of `A`. -/
def twoTorsion (A : Type*) [AddCommGroup A] (k : ℕ) : AddSubgroup A where
  carrier := {x | (2 ^ k : ℕ) • x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [smul_add, ha, hb, add_zero]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    rw [smul_neg, ha, neg_zero]

@[simp] lemma mem_twoTorsion {x : A} {k : ℕ} :
    x ∈ twoTorsion A k ↔ (2 ^ k : ℕ) • x = 0 := Iff.rfl

/-- The unnormalised higher Gauss sum `τ_{2^k}(q) = ∑_{a∈A} exp(2πi 2^k q(a))`. -/
noncomputable def tau2pow (k : ℕ) (q : A → QZ) : ℂ :=
  ∑ a : A, cexp ((2 ^ k : ℕ) • q a)

@[simp] lemma tau2pow_zero (q : A → QZ) : tau2pow 0 q = gaussSum q := by
  simp [tau2pow, gaussSum]

/-- The polar form of the rescaled form `x ↦ n • q x` is `n • polar q`. -/
lemma polar_nsmul_form (n : ℕ) (q : A → QZ) (x y : A) :
    polar (fun z => n • q z) x y = n • polar q x y := by
  simp only [polar, nsmul_sub]

lemma isQuadraticForm_nsmul (n : ℕ) {q : A → QZ} (hq : IsQuadraticForm q) :
    IsQuadraticForm (fun z => n • q z) where
  map_zero := by simp [hq.map_zero]
  map_neg := fun x => by rw [hq.map_neg]
  polar_add_left := fun x y z => by
    rw [polar_nsmul_form, polar_nsmul_form, polar_nsmul_form, hq.polar_add_left, smul_add]
  polar_add_right := fun x y z => by
    rw [polar_nsmul_form, polar_nsmul_form, polar_nsmul_form, hq.polar_add_right, smul_add]

/-- Shifting by an element of `A[2^k]` adds a constant to `2^k q`. -/
lemma nsmul_quad_add_torsion {k : ℕ} {q : A → QZ} (hq : IsQuadraticForm q)
    {x x₀ : A} (hx₀ : x₀ ∈ twoTorsion A k) :
    (2 ^ k : ℕ) • q (x + x₀) = (2 ^ k : ℕ) • q x + (2 ^ k : ℕ) • q x₀ := by
  have h := hq.quad_add x x₀
  rw [h, smul_add, smul_add]
  have hzero : (2 ^ k : ℕ) • polar q x x₀ = 0 := by
    rw [← hq.polar_nsmul_right]
    have h2 : (2 ^ k : ℕ) • x₀ = 0 := hx₀
    rw [h2, hq.polar_zero_right]
  rw [hzero, add_zero]

/-- One direction of the vanishing criterion: a nonvanishing value of `2^k q` on
`A[2^k]` forces `τ_{2^k}(q) = 0` (translation argument). -/
lemma tau2pow_eq_zero_of_mem {k : ℕ} {q : A → QZ} (hq : IsQuadraticForm q)
    {x₀ : A} (hx₀ : x₀ ∈ twoTorsion A k) (hne : (2 ^ k : ℕ) • q x₀ ≠ 0) :
    tau2pow k q = 0 := by
  have hshift : ∑ x : A, cexp ((2 ^ k : ℕ) • q (x + x₀)) = tau2pow k q := by
    have := Equiv.sum_comp (Equiv.addRight x₀) (fun x : A => cexp ((2 ^ k : ℕ) • q x))
    simpa [tau2pow] using this
  have h2 : (∑ x : A, cexp ((2 ^ k : ℕ) • q (x + x₀)))
      = tau2pow k q * cexp ((2 ^ k : ℕ) • q x₀) := by
    simp only [tau2pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [nsmul_quad_add_torsion hq hx₀, cexp_add]
  have h3 : tau2pow k q * (cexp ((2 ^ k : ℕ) • q x₀) - 1) = 0 := by
    rw [mul_sub, mul_one, ← h2, hshift, sub_self]
  have hne1 : cexp ((2 ^ k : ℕ) • q x₀) ≠ 1 :=
    fun h => hne ((cexp_eq_one_iff _).mp h)
  exact (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr hne1)

/-- The descended form `q̃_k(x̄) = 2^k q(x)` on `A / A[2^k]`, under the vanishing
hypothesis on `A[2^k]`. -/
noncomputable def quotForm (k : ℕ) (q : A → QZ) (hq : IsQuadraticForm q)
    (h : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q x = 0) :
    A ⧸ twoTorsion A k → QZ :=
  Quotient.lift (fun x => (2 ^ k : ℕ) • q x) (by
    intro a b hab
    have hm : -a + b ∈ twoTorsion A k := QuotientAddGroup.leftRel_apply.mp hab
    have hb : b = a + (-a + b) := by abel
    rw [hb, nsmul_quad_add_torsion hq hm, h (-a + b) hm, add_zero])

@[simp] lemma quotForm_mk (k : ℕ) (q : A → QZ) (hq : IsQuadraticForm q)
    (h : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q x = 0) (x : A) :
    quotForm k q hq h (QuotientAddGroup.mk x) = (2 ^ k : ℕ) • q x := rfl

lemma polar_quotForm_mk (k : ℕ) (q : A → QZ) (hq : IsQuadraticForm q)
    (h : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q x = 0) (x y : A) :
    polar (quotForm k q hq h) (QuotientAddGroup.mk x) (QuotientAddGroup.mk y)
      = (2 ^ k : ℕ) • polar q x y := by
  rw [polar, ← QuotientAddGroup.mk_add, quotForm_mk, quotForm_mk, quotForm_mk]
  exact polar_nsmul_form (2 ^ k) q x y

lemma isQuadraticForm_quotForm (k : ℕ) (q : A → QZ) (hq : IsQuadraticForm q)
    (h : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q x = 0) :
    IsQuadraticForm (quotForm k q hq h) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← QuotientAddGroup.mk_zero (twoTorsion A k), quotForm_mk, hq.map_zero, smul_zero]
  · intro x
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [← QuotientAddGroup.mk_neg, quotForm_mk, quotForm_mk, hq.map_neg]
  · intro x y z
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [← QuotientAddGroup.mk_add, polar_quotForm_mk, polar_quotForm_mk,
      polar_quotForm_mk, hq.polar_add_left, smul_add]
  · intro x y z
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [← QuotientAddGroup.mk_add, polar_quotForm_mk, polar_quotForm_mk,
      polar_quotForm_mk, hq.polar_add_right, smul_add]

lemma isNonDegenerate_quotForm (k : ℕ) (q : A → QZ) (hq : IsFiniteMetricGroup q)
    (h : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q x = 0) :
    IsNonDegenerate (quotForm k q hq.1 h) := by
  intro x hx
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hna : (2 ^ k : ℕ) • a = 0 := by
    apply hq.2 ((2 ^ k : ℕ) • a)
    intro y
    have h1 := hx (QuotientAddGroup.mk y)
    rw [polar_quotForm_mk] at h1
    rw [hq.1.polar_nsmul_left]
    exact h1
  have hmem : a ∈ twoTorsion A k := hna
  rw [← QuotientAddGroup.mk_zero (twoTorsion A k), QuotientAddGroup.eq]
  simpa using neg_mem hmem

lemma isFiniteMetricGroup_quotForm (k : ℕ) (q : A → QZ) (hq : IsFiniteMetricGroup q)
    (h : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q x = 0) :
    IsFiniteMetricGroup (quotForm k q hq.1 h) :=
  ⟨isQuadraticForm_quotForm k q hq.1 h, isNonDegenerate_quotForm k q hq h⟩

/-- Every fiber of `A → A/A[2^k]` has `|A[2^k]|` elements. -/
lemma card_filter_quotient_mk (k : ℕ) (c : A ⧸ twoTorsion A k) :
    (Finset.univ.filter (fun x : A => QuotientAddGroup.mk x = c)).card
      = Fintype.card (twoTorsion A k) := by
  obtain ⟨xc, hxc⟩ := QuotientAddGroup.mk_surjective c
  rw [← Finset.card_univ (α := twoTorsion A k)]
  refine Finset.card_bij (fun x hx => (⟨-xc + x, ?_⟩ : twoTorsion A k)) ?_ ?_ ?_
  · exact QuotientAddGroup.eq.mp (hxc.trans (Finset.mem_filter.mp hx).2.symm)
  · intro x _
    exact Finset.mem_univ _
  · intro x₁ _ x₂ _ heq
    exact add_left_cancel (congrArg Subtype.val heq)
  · intro h _
    refine ⟨xc + (h : A), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [QuotientAddGroup.mk_add, hxc]
      have hh : QuotientAddGroup.mk (h : A) = (0 : A ⧸ twoTorsion A k) := by
        rw [← QuotientAddGroup.mk_zero (twoTorsion A k), QuotientAddGroup.eq]
        simpa using neg_mem h.property
      rw [hh, add_zero]
    · apply Subtype.ext
      simp only
      abel

/-- Well-definedness of the descent `x̄ ↦ 2^k q(x)` on `A/A[2^k]`: two points of
the same coset have the same value. -/
lemma nsmul_quad_eq_of_sub_mem {k : ℕ} {q : A → QZ} (hq : IsQuadraticForm q)
    (h : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q x = 0)
    {x y : A} (hxy : x - y ∈ twoTorsion A k) :
    (2 ^ k : ℕ) • q x = (2 ^ k : ℕ) • q y := by
  have h' := nsmul_quad_add_torsion hq (x := y) (x₀ := x - y) hxy
  rw [show y + (x - y) = x from by abel] at h'
  rw [h']
  have h0 : (2 ^ k : ℕ) • q (x - y) = 0 := h (x - y) hxy
  rw [h0, add_zero]

/-- The quotient-form identity `τ_{2^k}(q) = |A[2^k]| · G(q̃_k)` for the
unnormalised Gauss sum `G(q̃_k) = ∑_{x̄} exp(2πi q̃_k(x̄))`. -/
theorem tau2pow_eq_card_mul_gaussSum (k : ℕ) (q : A → QZ) (hq : IsQuadraticForm q)
    (h : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q x = 0) :
    tau2pow k q = (Fintype.card (twoTorsion A k) : ℂ) *
      gaussSum (quotForm k q hq h) := by
  have hL : tau2pow k q =
      ∑ x : A, cexp (quotForm k q hq h (QuotientAddGroup.mk x)) := by
    simp only [tau2pow, quotForm_mk]
  rw [hL]
  have hfib := Finset.sum_fiberwise (Finset.univ : Finset A)
    (fun x : A => (QuotientAddGroup.mk x : A ⧸ twoTorsion A k))
    (fun x => cexp (quotForm k q hq h (QuotientAddGroup.mk x)))
  rw [← hfib]
  have hinner : ∀ c : A ⧸ twoTorsion A k,
      ∑ x ∈ Finset.univ.filter (fun x : A => QuotientAddGroup.mk x = c),
        cexp (quotForm k q hq h (QuotientAddGroup.mk x))
        = (Fintype.card (twoTorsion A k) : ℂ) *
            cexp (quotForm k q hq h c) := by
    intro c
    have hcard := card_filter_quotient_mk (A := A) k c
    have hconst : ∑ x ∈ Finset.univ.filter (fun x : A => QuotientAddGroup.mk x = c),
        cexp (quotForm k q hq h (QuotientAddGroup.mk x))
        = ∑ _x ∈ Finset.univ.filter (fun x : A => QuotientAddGroup.mk x = c),
            cexp (quotForm k q hq h c) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.mp hx).2]
    rw [hconst, Finset.sum_const, hcard, nsmul_eq_mul]
  simp only [hinner]
  rw [← Finset.mul_sum]
  rfl

/-- The paper's normalised form `τ_{2^k}(q) = |A[2^k]| √|Ã_k| τ(q̃_k)`. -/
theorem tau2pow_eq_card_mul_sqrt_mul_tau (k : ℕ) (q : A → QZ) (hq : IsFiniteMetricGroup q)
    (h : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q x = 0) :
    tau2pow k q = (Fintype.card (twoTorsion A k) : ℂ) *
      (Real.sqrt (Fintype.card (A ⧸ twoTorsion A k)) : ℂ) *
        tau (quotForm k q hq.1 h) := by
  rw [tau2pow_eq_card_mul_gaussSum k q hq.1 h, tau]
  have hpos : (0 : ℝ) < (Fintype.card (A ⧸ twoTorsion A k) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hsq : (Real.sqrt (Fintype.card (A ⧸ twoTorsion A k)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hsq]

lemma tau2pow_ne_zero_of_vanishes (k : ℕ) (q : A → QZ) (hq : IsFiniteMetricGroup q)
    (h : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q x = 0) :
    tau2pow k q ≠ 0 := by
  rw [tau2pow_eq_card_mul_gaussSum k q hq.1 h]
  refine mul_ne_zero ?_ ?_
  · exact_mod_cast (Fintype.card_ne_zero (α := twoTorsion A k))
  · intro hg
    have hmul := gaussSum_mul_star (isFiniteMetricGroup_quotForm k q hq h)
    rw [hg, zero_mul] at hmul
    have hcard : (Fintype.card (A ⧸ twoTorsion A k) : ℂ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero (α := A ⧸ twoTorsion A k))
    exact hcard hmul.symm

/-- **Paper A §7, Theorem "Quotient forms" (thm:quot), vanishing criterion**:
`τ_{2^k}(q) ≠ 0` iff `2^k q` vanishes on `A[2^k]`. -/
theorem tau2pow_ne_zero_iff (k : ℕ) (q : A → QZ) (hq : IsFiniteMetricGroup q) :
    tau2pow k q ≠ 0 ↔ ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q x = 0 := by
  constructor
  · intro h x hx
    by_contra hne
    exact h (tau2pow_eq_zero_of_mem hq.1 hx hne)
  · exact tau2pow_ne_zero_of_vanishes k q hq

theorem tau2pow_eq_zero_iff (k : ℕ) (q : A → QZ) (hq : IsFiniteMetricGroup q) :
    tau2pow k q = 0 ↔ ∃ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q x ≠ 0 := by
  have := tau2pow_ne_zero_iff k q hq
  constructor
  · intro hzero
    by_contra h
    push_neg at h
    exact this.mpr h hzero
  · rintro ⟨x, hx, hne⟩
    exact tau2pow_eq_zero_of_mem hq.1 hx hne

/-- The phase `c(Ã_k, q̃_k)` equals the higher-Gauss-sum phase `σ_k(A,q)`. -/
theorem hasPhase_quotForm_iff_tau2pow (k : ℕ) (q : A → QZ) (hq : IsFiniteMetricGroup q)
    (h : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q x = 0) (c : ZMod 8) :
    HasPhase (quotForm k q hq.1 h) c ↔
      tau2pow k q = (Fintype.card (twoTorsion A k) : ℂ) *
        (Real.sqrt (Fintype.card (A ⧸ twoTorsion A k)) : ℂ) * zeta8 ^ c.val := by
  rw [HasPhase, tau2pow_eq_card_mul_sqrt_mul_tau k q hq h]
  have hcard : (Fintype.card (twoTorsion A k) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := twoTorsion A k))
  have hpos : (0 : ℝ) < (Fintype.card (A ⧸ twoTorsion A k) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hsq : (Real.sqrt (Fintype.card (A ⧸ twoTorsion A k)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  exact (mul_right_inj' (mul_ne_zero hcard hsq)).symm

/-- At `k = 0` the torsion subgroup `A[1]` is trivial, so the quotient form is the
original form and `σ_0 = c(A,q)`. -/
lemma twoTorsion_zero (A : Type*) [AddCommGroup A] : twoTorsion A 0 = ⊥ := by
  ext x
  show (2 ^ 0 : ℕ) • x = 0 ↔ x = 0
  simp

lemma isometric_quotForm_zero (q : A → QZ) (hq : IsQuadraticForm q)
    (h : ∀ x ∈ twoTorsion A 0, (2 ^ 0 : ℕ) • q x = 0) :
    Isometric (quotForm 0 q hq h) q := by
  have hker : twoTorsion A 0 ≤ (AddMonoidHom.id A).ker := by
    intro x hx
    show x = 0
    have h2 : (2 ^ 0 : ℕ) • x = 0 := hx
    simpa using h2
  let f : (A ⧸ twoTorsion A 0) →+ A :=
    QuotientAddGroup.lift (twoTorsion A 0) (AddMonoidHom.id A) hker
  have hf_mk : ∀ a : A, f (QuotientAddGroup.mk a) = a := fun a =>
    QuotientAddGroup.lift_mk _ _ a
  have hf_inj : Function.Injective f := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
    rw [hf_mk, hf_mk] at hxy
    rw [QuotientAddGroup.eq]
    have hmem : -a + b ∈ twoTorsion A 0 := by
      show (2 ^ 0 : ℕ) • (-a + b) = 0
      simp [hxy]
    exact hmem
  have hf_surj : Function.Surjective f := fun a =>
    ⟨QuotientAddGroup.mk a, hf_mk a⟩
  let e : (A ⧸ twoTorsion A 0) ≃+ A :=
    AddEquiv.ofBijective f (by refine ⟨hf_inj, hf_surj⟩)
  refine ⟨e, fun x => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  have he : e (QuotientAddGroup.mk a) = a := by
    change f (QuotientAddGroup.mk a) = a
    exact hf_mk a
  rw [he, quotForm_mk]
  simp

/-- At `k = 0` the quotient form has the same phase as the original form:
`σ_0(A,q) = c(A,q)`. -/
theorem hasPhase_quotForm_zero {q : A → QZ} (hq : IsFiniteMetricGroup q) {c : ZMod 8}
    (h : ∀ x ∈ twoTorsion A 0, (2 ^ 0 : ℕ) • q x = 0) (hc : HasPhase q c) :
    HasPhase (quotForm 0 q hq.1 h) c := by
  obtain ⟨e, he⟩ := isometric_quotForm_zero q hq.1 h
  refine hasPhase_congr e.symm ?_ hc
  intro x
  have h' := he (e.symm x)
  simpa using h'.symm

/-- If `A[2^k] = A` (every element is `2^k`-torsion) then the quotient is trivial
and `τ_{2^k}(q) = |A| > 0`, so `σ_k(A,q) = 0`. -/
theorem tau2pow_eq_card_of_torsion_top (k : ℕ) (q : A → QZ) (hq : IsFiniteMetricGroup q)
    (h : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q x = 0)
    (htop : twoTorsion A k = ⊤) :
    tau2pow k q = (Fintype.card A : ℂ) := by
  have hcardH : Fintype.card (twoTorsion A k) = Fintype.card A := by
    rw [htop]
    exact Fintype.card_congr
      { toFun := fun x => (x : A)
        invFun := fun a => ⟨a, trivial⟩
        left_inv := fun x => rfl
        right_inv := fun a => rfl }
  have hquot : Fintype.card (A ⧸ twoTorsion A k) = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨QuotientAddGroup.mk (0 : A), fun x => ?_⟩
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [QuotientAddGroup.eq]
    rw [htop]
    exact AddSubgroup.mem_top _
  obtain ⟨x0, hx0⟩ := Fintype.card_eq_one_iff.mp hquot
  have hgauss : gaussSum (quotForm k q hq.1 h) = 1 := by
    rw [gaussSum, Finset.sum_eq_single x0]
    · have hzero : quotForm k q hq.1 h x0 = 0 := by
        have h0 := (isQuadraticForm_quotForm k q hq.1 h).map_zero
        rw [← hx0 0]
        exact h0
      rw [hzero, cexp_zero]
    · intro b _ hb
      exact absurd (hx0 b) hb
    · intro hmem
      exact absurd (Finset.mem_univ x0) hmem
  rw [tau2pow_eq_card_mul_gaussSum k q hq.1 h, hgauss, mul_one, hcardH]

end HigherGauss

/-! ### Functoriality: isometries, anti-isometries and orthogonal sums -/

section QuotientFunctor

variable {A B : Type*} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B]

/-- An additive equivalence induces an equivalence of `2^k`-torsion subgroups. -/
def torsionEquiv (e : A ≃+ B) (k : ℕ) : twoTorsion A k ≃ twoTorsion B k :=
  Equiv.subtypeEquiv e.toEquiv (fun x => by
    constructor
    · intro hx
      show (2 ^ k : ℕ) • e x = 0
      have hmap : e ((2 ^ k : ℕ) • x) = (2 ^ k : ℕ) • e x := by
        simpa only [AddEquiv.coe_toAddMonoidHom] using map_nsmul e.toAddMonoidHom (2 ^ k) x
      rw [← hmap, show (2 ^ k : ℕ) • x = 0 from hx, map_zero]
    · intro hx
      show (2 ^ k : ℕ) • x = 0
      have := congrArg e.symm hx
      simpa using this)

lemma torsion_map_eq (e : A ≃+ B) (k : ℕ) :
    (twoTorsion A k).map (e : A →+ B) = twoTorsion B k := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    show (2 ^ k : ℕ) • e x = 0
    have hmap : e ((2 ^ k : ℕ) • x) = (2 ^ k : ℕ) • e x := by
      simpa only [AddEquiv.coe_toAddMonoidHom] using map_nsmul e.toAddMonoidHom (2 ^ k) x
    rw [← hmap, show (2 ^ k : ℕ) • x = 0 from hx, map_zero]
  · intro hy
    refine ⟨e.symm y, ?_, by simp⟩
    show (2 ^ k : ℕ) • e.symm y = 0
    have := congrArg e.symm hy
    simpa using this

/-- An additive equivalence induces an additive equivalence of the quotients
by `A[2^k]`. -/
noncomputable def quotEquiv (e : A ≃+ B) (k : ℕ) :
    (A ⧸ twoTorsion A k) ≃+ (B ⧸ twoTorsion B k) :=
  QuotientAddGroup.congr (twoTorsion A k) (twoTorsion B k) e (torsion_map_eq e k)

@[simp] lemma quotEquiv_mk (e : A ≃+ B) (k : ℕ) (x : A) :
    quotEquiv e k (QuotientAddGroup.mk x) = QuotientAddGroup.mk (e x) := rfl

lemma nsmul_vanishes_of_isometry (k : ℕ) (e : A ≃+ B) {q : A → QZ} {q' : B → QZ}
    (he : ∀ x, q' (e x) = q x)
    (h : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q x = 0) :
    ∀ y ∈ twoTorsion B k, (2 ^ k : ℕ) • q' y = 0 := by
  intro y hy
  have hx : e.symm y ∈ twoTorsion A k := by
    show (2 ^ k : ℕ) • e.symm y = 0
    have := congrArg e.symm hy
    simpa using this
  have h1 := h (e.symm y) hx
  have h2 : q' y = q (e.symm y) := by simpa using he (e.symm y)
  rw [h2]
  exact h1

lemma nsmul_vanishes_of_anti_isometry (k : ℕ) (e : A ≃+ B) {q : A → QZ} {q' : B → QZ}
    (he : ∀ x, q' (e x) = - q x)
    (h : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q x = 0) :
    ∀ y ∈ twoTorsion B k, (2 ^ k : ℕ) • q' y = 0 := by
  intro y hy
  have hx : e.symm y ∈ twoTorsion A k := by
    show (2 ^ k : ℕ) • e.symm y = 0
    have := congrArg e.symm hy
    simpa using this
  have h1 := h (e.symm y) hx
  have h2 : q' y = - q (e.symm y) := by simpa using he (e.symm y)
  rw [h2, smul_neg, h1, neg_zero]

/-- Functoriality under isometries: isometric finite metric groups have isometric
quotient forms `q̃_k`. -/
theorem isometric_quotForm_of_isometric (k : ℕ) {q : A → QZ} {q' : B → QZ}
    (hq : IsFiniteMetricGroup q) (hq' : IsFiniteMetricGroup q')
    (e : A ≃+ B) (he : ∀ x, q' (e x) = q x)
    (h : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q x = 0) :
    Isometric (quotForm k q hq.1 h)
      (quotForm k q' hq'.1 (nsmul_vanishes_of_isometry k e he h)) := by
  refine ⟨quotEquiv e k, fun x => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  simp only [quotEquiv_mk, quotForm_mk]
  rw [he a]

/-- Functoriality under anti-isometries: an anti-isometry `(A,q) → (B,q')` induces
an anti-isometry of the quotient forms `q̃_k`. -/
theorem isometric_quotForm_of_anti_isometric (k : ℕ) {q : A → QZ} {q' : B → QZ}
    (hq : IsFiniteMetricGroup q) (hq' : IsFiniteMetricGroup q')
    (e : A ≃+ B) (he : ∀ x, q' (e x) = - q x)
    (h : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q x = 0) :
    Isometric (quotForm k q hq.1 h)
      (fun y => -(quotForm k q' hq'.1 (nsmul_vanishes_of_anti_isometry k e he h) y)) := by
  refine ⟨quotEquiv e k, fun x => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  simp only [quotEquiv_mk, quotForm_mk]
  rw [he a, smul_neg, neg_neg]

/-- The map `(A × B)/ (A[2^k] × B[2^k]) → (A/A[2^k]) × (B/B[2^k])`. -/
noncomputable def quotProdHom (k : ℕ) :
    ((A × B) ⧸ twoTorsion (A × B) k) →+
      (A ⧸ twoTorsion A k) × (B ⧸ twoTorsion B k) :=
  QuotientAddGroup.lift (twoTorsion (A × B) k)
    (((QuotientAddGroup.mk' (twoTorsion A k)).comp (AddMonoidHom.fst A B)).prod
      ((QuotientAddGroup.mk' (twoTorsion B k)).comp (AddMonoidHom.snd A B)))
    (by
      intro p hp
      have h1 : (2 ^ k : ℕ) • p.1 = 0 := by
        have := congrArg Prod.fst hp
        simpa using this
      have h2 : (2 ^ k : ℕ) • p.2 = 0 := by
        have := congrArg Prod.snd hp
        simpa using this
      change (QuotientAddGroup.mk p.1, QuotientAddGroup.mk p.2) = 0
      refine Prod.ext ?_ ?_
      · change QuotientAddGroup.mk p.1 = (0 : A ⧸ twoTorsion A k)
        have hmem : p.1 ∈ twoTorsion A k := h1
        rw [← QuotientAddGroup.mk_zero (twoTorsion A k), QuotientAddGroup.eq]
        simpa using neg_mem hmem
      · change QuotientAddGroup.mk p.2 = (0 : B ⧸ twoTorsion B k)
        have hmem : p.2 ∈ twoTorsion B k := h2
        rw [← QuotientAddGroup.mk_zero (twoTorsion B k), QuotientAddGroup.eq]
        simpa using neg_mem hmem)

@[simp] lemma quotProdHom_mk (k : ℕ) (p : A × B) :
    quotProdHom (A := A) (B := B) k (QuotientAddGroup.mk p) =
      (QuotientAddGroup.mk p.1, QuotientAddGroup.mk p.2) := by
  rw [quotProdHom, QuotientAddGroup.lift_mk]
  rfl

lemma quotProdHom_surjective (k : ℕ) :
    Function.Surjective (quotProdHom (A := A) (B := B) k) := by
  intro q
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective q.1
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective q.2
  exact ⟨QuotientAddGroup.mk (a, b), by rw [quotProdHom_mk, ha, hb]⟩

lemma quotProdHom_injective (k : ℕ) :
    Function.Injective (quotProdHom (A := A) (B := B) k) := by
  intro x y hxy
  obtain ⟨⟨a, b⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨⟨a', b'⟩, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [quotProdHom_mk, quotProdHom_mk] at hxy
  have h1 : QuotientAddGroup.mk a = QuotientAddGroup.mk a' := congrArg Prod.fst hxy
  have h2 : QuotientAddGroup.mk b = QuotientAddGroup.mk b' := congrArg Prod.snd hxy
  rw [QuotientAddGroup.eq] at h1 h2
  rw [QuotientAddGroup.eq]
  have hpair : (-(a, b) + (a', b') : A × B) = (-a + a', -b + b') := by simp
  rw [hpair]
  show (2 ^ k : ℕ) • ((-a + a', -b + b') : A × B) = 0
  rw [Prod.smul_def]
  exact Prod.ext (by simpa using h1) (by simpa using h2)

/-- `(A × B)/(A[2^k] × B[2^k]) ≃+ (A/A[2^k]) × (B/B[2^k])`. -/
noncomputable def quotProdEquiv (k : ℕ) :
    ((A × B) ⧸ twoTorsion (A × B) k) ≃+
      (A ⧸ twoTorsion A k) × (B ⧸ twoTorsion B k) :=
  AddEquiv.ofBijective (quotProdHom k)
    (by refine ⟨quotProdHom_injective k, quotProdHom_surjective k⟩)

@[simp] lemma quotProdEquiv_mk (k : ℕ) (p : A × B) :
    quotProdEquiv (A := A) (B := B) k (QuotientAddGroup.mk p) =
      (QuotientAddGroup.mk p.1, QuotientAddGroup.mk p.2) := by
  change quotProdHom k (QuotientAddGroup.mk p) = _
  rw [quotProdHom_mk]

/-- Vanishing on the torsion of a product from vanishing on the factors. -/
lemma nsmul_vanishes_orth (k : ℕ) {q₁ : A → QZ} {q₂ : B → QZ}
    (v₁ : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q₁ x = 0)
    (v₂ : ∀ y ∈ twoTorsion B k, (2 ^ k : ℕ) • q₂ y = 0) :
    ∀ p ∈ twoTorsion (A × B) k, (2 ^ k : ℕ) • (orth q₁ q₂ p) = 0 := by
  intro p hp
  have h1 : (2 ^ k : ℕ) • p.1 = 0 := by
    have := congrArg Prod.fst hp
    simpa using this
  have h2 : (2 ^ k : ℕ) • p.2 = 0 := by
    have := congrArg Prod.snd hp
    simpa using this
  simp only [orth, smul_add, v₁ p.1 h1, v₂ p.2 h2, add_zero]

/-- Monoidality: the quotient form of an orthogonal sum is the orthogonal sum of
the quotient forms (when `τ_{2^k}` is finite on both factors). -/
theorem isometric_quotForm_orth (k : ℕ) {q₁ : A → QZ} {q₂ : B → QZ}
    (h₁ : IsFiniteMetricGroup q₁) (h₂ : IsFiniteMetricGroup q₂)
    (v₁ : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q₁ x = 0)
    (v₂ : ∀ y ∈ twoTorsion B k, (2 ^ k : ℕ) • q₂ y = 0) :
    Isometric (quotForm k (orth q₁ q₂) (isQuadraticForm_orth h₁.1 h₂.1)
        (nsmul_vanishes_orth k v₁ v₂))
      (orth (quotForm k q₁ h₁.1 v₁) (quotForm k q₂ h₂.1 v₂)) := by
  refine ⟨quotProdEquiv k, fun x => ?_⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
  simp only [quotProdEquiv_mk, quotForm_mk, orth, smul_add]

/-- Multiplicativity of the higher Gauss sum under orthogonal sums:
`τ_{2^k}(q₁ ⊕ q₂) = τ_{2^k}(q₁) · τ_{2^k}(q₂)`. -/
theorem tau2pow_orth (k : ℕ) (q₁ : A → QZ) (q₂ : B → QZ) :
    tau2pow k (orth q₁ q₂) = tau2pow k q₁ * tau2pow k q₂ := by
  simp only [tau2pow, orth, smul_add, cexp_add, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]

/-- The nonvanishing locus is a submonoid: `τ_{2^k}(q₁ ⊕ q₂) ≠ 0` iff both factors
are nonzero. -/
theorem tau2pow_orth_ne_zero_iff (k : ℕ) (q₁ : A → QZ) (q₂ : B → QZ) :
    tau2pow k (orth q₁ q₂) ≠ 0 ↔ tau2pow k q₁ ≠ 0 ∧ tau2pow k q₂ ≠ 0 := by
  rw [tau2pow_orth, mul_ne_zero_iff]

end QuotientFunctor

/-! ## Application: the `C_r(t)` block and the block formula `σ_r(C_r(t)) = ∞` -/

section CBlock

open scoped Classical


lemma QZ.coe_div_two_pow_eq_iff {K : ℕ} {a b : ℤ} :
    ((((a : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) = ((((b : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) ↔
      (a : ZMod (2 ^ K)) = (b : ZMod (2 ^ K)) := by
  have hcast : ((2 : ℝ) ^ K) = ((2 ^ K : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  exact QZ.coe_div_eq_iff (pow_ne_zero K (by norm_num))

lemma QZ.coe_div_add2' (K : ℕ) (A B : ℤ) :
    ((((A : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) + ((((B : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) =
      ((((A + B : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : ℝ) := by
  rw [← AddCircle.coe_add]
  congr 1
  push_cast
  ring

lemma QZ.coe_div_zero2' (K : ℕ) :
    (((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) = 0 := by
  simp

/-- The `C_r(t)` quadratic form written directly on `ZMod (2^r)`. -/
noncomputable def Cform (r : ℕ) (t : ℤ) (x : ZMod (2 ^ r)) : QZ :=
  ((((t * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1))) : QZ)

lemma polar_C_block (r : ℕ) (hr : 1 ≤ r) (t : ℤ) (x y : ZMod (2 ^ r)) :
    polar (Cform r t) x y =
      ((((t * (x.val : ℤ) * (y.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ r)) : QZ) := by
  have hN0 : (2 ^ r : ℕ) ≠ 0 := pow_ne_zero r (by norm_num)
  haveI : NeZero (2 ^ r) := ⟨hN0⟩
  have hS0 : (x + y).val = (x.val + y.val) % (2 ^ r) := ZMod.val_add x y
  have hdm : (2 ^ r) * ((x.val + y.val) / (2 ^ r)) + (x.val + y.val) % (2 ^ r) = x.val + y.val :=
    Nat.div_add_mod (x.val + y.val) (2 ^ r)
  let k : ℕ := (x.val + y.val) / (2 ^ r)
  have hS : ((x + y).val : ℤ) = (x.val : ℤ) + (y.val : ℤ) - (k : ℤ) * (2 : ℤ) ^ r := by
    have hval : (x + y).val + (2 ^ r) * k = x.val + y.val := by
      rw [hS0]; dsimp [k]; rw [add_comm]; exact hdm
    have hvalZ : ((x + y).val : ℤ) + ((2 ^ r : ℕ) : ℤ) * (k : ℤ) = (x.val : ℤ) + (y.val : ℤ) := by
      exact_mod_cast hval
    push_cast at hvalZ
    linarith
  simp only [polar, Cform]
  rw [← AddCircle.coe_sub, ← AddCircle.coe_sub]
  rw [QZ.coe_eq_iff]
  let m : ℤ := - t * (k : ℤ) * (((x.val : ℤ) + (y.val : ℤ)) - (k : ℤ) * (2 : ℤ) ^ (r - 1))
  refine ⟨m, ?_⟩
  have hN : (2 : ℤ) ^ r = 2 * (2 : ℤ) ^ (r - 1) := by
    have hr' : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hr']
    rw [pow_succ]
    ring
  have hD : (2 : ℤ) ^ (r + 1) = 2 * (2 : ℤ) ^ r := by
    rw [pow_succ]
    ring
  have keyZ : t * (((x + y).val : ℤ)) ^ 2 - t * (x.val : ℤ) ^ 2 - t * (y.val : ℤ) ^ 2
      - 2 * t * (x.val : ℤ) * (y.val : ℤ) = m * (2 : ℤ) ^ (r + 1) := by
    dsimp [m]
    rw [hS, hD, hN]
    ring
  have keyR : (t : ℝ) * ((((x + y).val : ℤ) : ℝ)) ^ 2 - (t : ℝ) * (((x.val : ℤ) : ℝ)) ^ 2
      - (t : ℝ) * (((y.val : ℤ) : ℝ)) ^ 2
      - 2 * (t : ℝ) * (((x.val : ℤ) : ℝ)) * (((y.val : ℤ) : ℝ))
      = (m : ℝ) * ((2 : ℝ) ^ (r + 1)) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) keyZ
    push_cast at h
    exact h
  have hDr : ((2 : ℝ) ^ r) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hDpos : ((2 : ℝ) ^ (r + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hDpos, hDr]
  have keyR2 := congrArg (fun z : ℝ => z * (2 : ℝ) ^ r) keyR
  push_cast at keyR2 ⊢
  ring_nf at keyR2 ⊢
  exact keyR2.symm

lemma isQuadraticForm_C_block (r : ℕ) (hr : 1 ≤ r) (t : ℤ) :
    IsQuadraticForm (Cform r t) := by
  have hN0 : (2 ^ r : ℕ) ≠ 0 := pow_ne_zero r (by norm_num)
  haveI : NeZero (2 ^ r) := ⟨hN0⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Cform r t 0 = 0
    simp [Cform]
  · intro x
    simp only [Cform]
    rw [QZ.coe_div_two_pow_eq_iff (K := r + 1)]
    by_cases hx : x = 0
    · simp [hx]
    · have hval : ((-x).val : ℤ) = ((2 ^ r : ℕ) : ℤ) - (x.val : ℤ) := by
        have h := ZMod.neg_val x
        simp only [hx, if_false] at h
        have hxlt : x.val < 2 ^ r := ZMod.val_lt x
        have h2 : ((2 ^ r - x.val : ℕ) : ℤ) = ((2 ^ r : ℕ) : ℤ) - (x.val : ℤ) := by omega
        rw [h, h2]
      have hfac : t * (((2 ^ r : ℕ) : ℤ) - (x.val : ℤ)) ^ 2 - t * (x.val : ℤ) ^ 2
          = ((2 ^ (r + 1) : ℕ) : ℤ) * (t * (((2 ^ (r - 1) : ℕ) : ℤ) - (x.val : ℤ))) := by
        have hN : ((2 ^ r : ℕ) : ℤ) = 2 * ((2 ^ (r - 1) : ℕ) : ℤ) := by
          have hr' : r = (r - 1) + 1 := by omega
          conv_lhs => rw [hr']
          rw [pow_succ]
          push_cast
          ring
        have hD : ((2 ^ (r + 1) : ℕ) : ℤ) = 2 * ((2 ^ r : ℕ) : ℤ) := by
          rw [pow_succ]
          push_cast
          ring
        rw [hD, hN]
        ring
      have hzero : ((t * ((-x).val : ℤ) ^ 2 - t * (x.val : ℤ) ^ 2 : ℤ) : ZMod (2 ^ (r + 1))) = 0 := by
        rw [hval, hfac]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨_, rfl⟩
      have hsub : ((t * ((-x).val : ℤ) ^ 2 : ℤ) : ZMod (2 ^ (r + 1))) -
          ((t * (x.val : ℤ) ^ 2 : ℤ) : ZMod (2 ^ (r + 1))) = 0 := by
        simpa [Int.cast_sub] using hzero
      exact sub_eq_zero.mp hsub
  · intro x y z
    rw [polar_C_block r hr t (x + y) z, polar_C_block r hr t x z, polar_C_block r hr t y z]
    rw [QZ.coe_div_add2' (K := r) (A := t * (x.val : ℤ) * (z.val : ℤ)) (B := t * (y.val : ℤ) * (z.val : ℤ))]
    rw [QZ.coe_div_two_pow_eq_iff (K := r)]
    push_cast
    have hvaladd : (((x + y).val : ℕ) : ZMod (2 ^ r)) =
        (x : ZMod (2 ^ r)) + (y : ZMod (2 ^ r)) := by
      rw [ZMod.natCast_zmod_val]
    rw [hvaladd]
    simp only [ZMod.natCast_zmod_val]
    ring
  · intro x y z
    rw [polar_C_block r hr t x (y + z), polar_C_block r hr t x y, polar_C_block r hr t x z]
    rw [QZ.coe_div_add2' (K := r) (A := t * (x.val : ℤ) * (y.val : ℤ)) (B := t * (x.val : ℤ) * (z.val : ℤ))]
    rw [QZ.coe_div_two_pow_eq_iff (K := r)]
    push_cast
    have hvaladd : (((y + z).val : ℕ) : ZMod (2 ^ r)) =
        (y : ZMod (2 ^ r)) + (z : ZMod (2 ^ r)) := by
      rw [ZMod.natCast_zmod_val]
    rw [hvaladd]
    simp only [ZMod.natCast_zmod_val]
    ring

/-- `t/2 ∈ ℝ/ℤ` is nonzero for odd `t`. -/
lemma qz_coe_div_two_ne_zero {t : ℤ} (ht : Odd t) : ((((t : ℝ) / 2 : ℝ)) : QZ) ≠ 0 := by
  intro h
  have h' : (((t : ℝ) / 2 : ℝ) : QZ) = ((0 : ℝ) : QZ) := by simpa using h
  rw [QZ.coe_eq_iff] at h'
  obtain ⟨m, hm⟩ := h'
  have h2 : (t : ℝ) = 2 * (m : ℝ) := by linarith
  have hint : t = 2 * m := by exact_mod_cast h2
  obtain ⟨k, hk⟩ := ht
  omega

/-- **Paper A §7, block formula**: `σ_r(C_r(t)) = ∞` for `r ≥ 1` and `t` odd, i.e.
`τ_{2^r}(C_r(t)) = 0`. -/
theorem tau2pow_Cform_eq_zero (r : ℕ) (hr : 1 ≤ r) (t : ℤ) (ht : Odd t) :
    tau2pow r (Cform r t) = 0 := by
  refine tau2pow_eq_zero_of_mem (isQuadraticForm_C_block r hr t)
    (x₀ := (1 : ZMod (2 ^ r))) ?_ ?_
  · show (2 ^ r : ℕ) • (1 : ZMod (2 ^ r)) = 0
    simp
  · have h2r_ne : 2 ^ r ≠ 1 := by
      have := Nat.one_lt_pow (n := r) (a := 2) (by omega) (by norm_num)
      omega
    have hval1 : ((1 : ZMod (2 ^ r)).val : ℤ) = 1 := by
      rw [ZMod.val_one'' h2r_ne]
      norm_num
    set u : ℤ := t * ((1 : ZMod (2 ^ r)).val : ℤ) ^ 2 with hu
    have hstep : (2 ^ r : ℕ) • Cform r t 1 =
        (((((u * (2 ^ r : ℕ) : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1))) : ℝ) : QZ) := by
      unfold Cform
      exact QZ.nsmul_coe_div (2 ^ r) u 2 (r + 1)
    rw [hstep]
    have hEq : (((((u * (2 ^ r : ℕ) : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1))) : ℝ) : QZ)
        = ((((t : ℝ) / 2 : ℝ)) : QZ) := by
      have hcast : (((u * (2 ^ r : ℕ) : ℤ) : ℝ)) = (t : ℝ) * (2 : ℝ) ^ r := by
        rw [hu, hval1]
        push_cast
        ring
      rw [hcast]
      congr 1
      have hsplit : ((2 : ℝ) ^ (r + 1)) = 2 * (2 : ℝ) ^ r := by rw [pow_succ]; ring
      rw [hsplit]
      have h2r : ((2 : ℝ) ^ r) ≠ 0 := pow_ne_zero r (by norm_num)
      field_simp
    rw [hEq]
    exact qz_coe_div_two_ne_zero ht

end CBlock

/-! ## Paper A §7: the higher-Gauss-sum phase `σ_k` and the remaining block formulas -/

/-- `HasSigma k q c` is the paper's assertion `σ_k(A,q) = c`: the higher Gauss sum
`τ_{2^k}(q)` is a positive real multiple of `ζ₈ ^ c` (in particular it is nonzero). -/
def HasSigma {A : Type*} [AddCommGroup A] [Fintype A] (k : ℕ) (q : A → QZ) (c : ZMod 8) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ tau2pow k q = (ρ : ℂ) * zeta8 ^ c.val

lemma zeta8_ne_zero' : zeta8 ≠ 0 := by
  intro h
  have h8 := zeta8_pow_eight
  rw [h] at h8
  norm_num at h8

lemma HasSigma.tau2pow_ne_zero {A : Type*} [AddCommGroup A] [Fintype A] {k : ℕ} {q : A → QZ}
    {c : ZMod 8} (h : HasSigma k q c) : tau2pow k q ≠ 0 := by
  obtain ⟨ρ, hρ, hq⟩ := h
  rw [hq]
  exact mul_ne_zero (by exact_mod_cast hρ.ne') (pow_ne_zero _ zeta8_ne_zero')

/-- Bridge from the quotient-form theorem: if `2^k q` vanishes on `A[2^k]` and the
descended form `q̃_k` on `A / A[2^k]` has Gauss-sum phase `c`, then `σ_k(A,q) = c`.
Only `IsQuadraticForm` is needed. -/
theorem hasSigma_of_hasPhase_quotForm {A : Type*} [AddCommGroup A] [Fintype A]
    (k : ℕ) (q : A → QZ) (hq : IsQuadraticForm q)
    (h : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q x = 0) {c : ZMod 8}
    (hc : HasPhase (quotForm k q hq h) c) : HasSigma k q c := by
  refine ⟨(Fintype.card (twoTorsion A k) : ℝ) * Real.sqrt (Fintype.card (A ⧸ twoTorsion A k)),
    by positivity, ?_⟩
  have htau : tau (quotForm k q hq h) = zeta8 ^ c.val := hc
  have hpos : (0 : ℝ) < (Fintype.card (A ⧸ twoTorsion A k) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsq : (Real.sqrt (Fintype.card (A ⧸ twoTorsion A k)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have hg : gaussSum (quotForm k q hq h) =
      (Real.sqrt (Fintype.card (A ⧸ twoTorsion A k)) : ℂ) * zeta8 ^ c.val := by
    rw [← htau, tau]
    field_simp
  rw [tau2pow_eq_card_mul_gaussSum k q hq h, hg]
  push_cast
  ring

/-- Version for a form whose quotient is trivial: if `A[2^k] = A` then `σ_k(A,q) = 0`. -/
theorem hasSigma_of_torsion_top {A : Type*} [AddCommGroup A] [Fintype A]
    (k : ℕ) (q : A → QZ) (hq : IsQuadraticForm q)
    (h : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q x = 0) (htop : twoTorsion A k = ⊤) :
    HasSigma k q 0 := by
  have hcardH : Fintype.card (twoTorsion A k) = Fintype.card A := by
    rw [htop]
    exact Fintype.card_congr
      { toFun := fun x => (x : A)
        invFun := fun a => ⟨a, trivial⟩
        left_inv := fun x => rfl
        right_inv := fun a => rfl }
  have hquot : Fintype.card (A ⧸ twoTorsion A k) = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨QuotientAddGroup.mk (0 : A), fun x => ?_⟩
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [QuotientAddGroup.eq]
    rw [htop]
    exact AddSubgroup.mem_top _
  refine ⟨(Fintype.card A : ℝ), by exact_mod_cast Fintype.card_pos, ?_⟩
  simp only [ZMod.val_zero, pow_zero, mul_one]
  -- τ_{2^k}(q) = |A[2^k]| · G(q̃) and G(q̃) = 1
  rw [tau2pow_eq_card_mul_gaussSum k q hq h]
  -- the quotient is a subsingleton, so `gaussSum` of a quadratic form on it is `1`
  obtain ⟨x0, hx0⟩ := Fintype.card_eq_one_iff.mp hquot
  have hg : gaussSum (quotForm k q hq h) = 1 := by
    rw [gaussSum, Finset.sum_eq_single x0]
    · have hzero : quotForm k q hq h x0 = 0 := by
        have h0 := (isQuadraticForm_quotForm k q hq h).map_zero
        rw [← hx0 0]
        exact h0
      rw [hzero, cexp_zero]
    · intro b _ hb
      exact absurd (hx0 b) hb
    · intro hmem
      exact absurd (Finset.mem_univ x0) hmem
  rw [hg, mul_one, hcardH]
  push_cast
  ring
/-! ## Auxiliary material for the E and F blocks (verbatim from PaperA_Core.lean, §E/F blocks) -/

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

section EFBlocks

lemma isNonDegenerate_E_block (r : ℕ) (_hr : 0 < r) :
    IsNonDegenerate (Block2.form (.E r)) := by
  rw [binForm_E_form, binForm_eq_binFormZ]
  simp only [Int.cast_zero, Int.cast_one]
  change IsNonDegenerate (binFormZ r (0 : ZMod (2 ^ r)) (1 : ZMod (2 ^ r)) (0 : ZMod (2 ^ r)))
  intro x hx
  refine Prod.ext ?_ ?_
  · change x.1 = 0
    have h : polar (binFormZ r (0 : ZMod (2 ^ r)) (1 : ZMod (2 ^ r))
        (0 : ZMod (2 ^ r))) x (0, 1) = 0 := by simpa using hx (0, 1)
    rw [polar_binFormZ] at h
    have hz : zmodToQZ r x.1 = 0 := by simpa using h
    exact (zmodToQZ_eq_zero_iff r x.1).mp hz
  · change x.2 = 0
    have h : polar (binFormZ r (0 : ZMod (2 ^ r)) (1 : ZMod (2 ^ r))
        (0 : ZMod (2 ^ r))) x (1, 0) = 0 := by simpa using hx (1, 0)
    rw [polar_binFormZ] at h
    have hz : zmodToQZ r x.2 = 0 := by simpa using h
    exact (zmodToQZ_eq_zero_iff r x.2).mp hz

lemma isNonDegenerate_F_block (r : ℕ) (_hr : 0 < r) :
    IsNonDegenerate (Block2.form (.F r)) := by
  rw [binForm_F_form, binForm_eq_binFormZ]
  simp only [Int.cast_zero, Int.cast_one]
  change IsNonDegenerate (binFormZ r (1 : ZMod (2 ^ r)) (1 : ZMod (2 ^ r)) (1 : ZMod (2 ^ r)))
  intro x hx
  have h1 : zmodToQZ r (2 * x.1 + x.2) = 0 := by
    have h : polar (binFormZ r (1 : ZMod (2 ^ r)) (1 : ZMod (2 ^ r))
        (1 : ZMod (2 ^ r))) x (1, 0) = 0 := by simpa using hx (1, 0)
    rw [polar_binFormZ] at h
    simpa using h
  have h2 : zmodToQZ r (x.1 + 2 * x.2) = 0 := by
    have h : polar (binFormZ r (1 : ZMod (2 ^ r)) (1 : ZMod (2 ^ r))
        (1 : ZMod (2 ^ r))) x (0, 1) = 0 := by simpa using hx (0, 1)
    rw [polar_binFormZ] at h
    simpa using h
  have h1' : 2 * x.1 + x.2 = 0 := (zmodToQZ_eq_zero_iff r _).mp h1
  have h2' : x.1 + 2 * x.2 = 0 := (zmodToQZ_eq_zero_iff r _).mp h2
  have h3 : (3 : ZMod (2 ^ r)) * x.1 = 0 := by
    linear_combination 2 * h1' - h2'
  have hcop : Nat.Coprime 3 (2 ^ r) :=
    (by norm_num : Nat.Coprime 3 2).pow_right r
  have hu : IsUnit (3 : ZMod (2 ^ r)) := (ZMod.isUnit_iff_coprime 3 (2 ^ r)).mpr hcop
  have hx1 : x.1 = 0 := (IsUnit.mul_right_eq_zero hu).mp h3
  have hx2 : x.2 = 0 := by
    rw [hx1, mul_zero, zero_add] at h1'
    exact h1'
  exact Prod.ext hx1 hx2

lemma isFiniteMetricGroup_E_block (r : ℕ) (hr : 0 < r) :
    IsFiniteMetricGroup (Block2.form (.E r)) := by
  refine ⟨?_, isNonDegenerate_E_block r hr⟩
  rw [binForm_E_form]
  exact isQuadraticForm_binForm r 0 1 0

lemma isFiniteMetricGroup_F_block (r : ℕ) (hr : 0 < r) :
    IsFiniteMetricGroup (Block2.form (.F r)) := by
  refine ⟨?_, isNonDegenerate_F_block r hr⟩
  rw [binForm_F_form]
  exact isQuadraticForm_binForm r 1 1 1

end EFBlocks




/-! ### Quotients of `ℤ/2^r` by its `2^k`-torsion, and the `C_r(t)` block formula -/

section ZModQuot

lemma nsmul_two_pow_eq_zero_iff (r k : ℕ) (hk : k ≤ r) (x : ZMod (2 ^ r)) :
    (2 ^ k : ℕ) • x = 0 ↔ 2 ^ (r - k) ∣ x.val := by
  have hx : x = ((x.val : ℕ) : ZMod (2 ^ r)) := (ZMod.natCast_zmod_val x).symm
  conv_lhs => rw [hx, nsmul_eq_mul, ← Nat.cast_mul]
  rw [ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    have hr : r = k + (r - k) := by omega
    have h2 : 2 ^ r = 2 ^ k * 2 ^ (r - k) := by
      conv_lhs => rw [hr]
      rw [pow_add]
    have h3 : 2 ^ k * 2 ^ (r - k) ∣ 2 ^ k * x.val := by rw [← h2]; exact h
    exact Nat.dvd_of_mul_dvd_mul_left (by positivity) h3
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [ht, ← mul_assoc, ← pow_add, show k + (r - k) = r by omega]

lemma ker_castHom_two_pow (r k : ℕ) (hk : k ≤ r) :
    AddMonoidHom.ker
        ((ZMod.castHom (pow_dvd_pow 2 (by omega : r - k ≤ r)) (ZMod (2 ^ (r - k)))).toAddMonoidHom)
      = twoTorsion (ZMod (2 ^ r)) k := by
  ext x
  rw [AddMonoidHom.mem_ker]
  show (ZMod.castHom (pow_dvd_pow 2 (by omega : r - k ≤ r)) (ZMod (2 ^ (r - k)))) x = 0 ↔
    (2 ^ k : ℕ) • x = 0
  rw [nsmul_two_pow_eq_zero_iff r k hk x]
  have hx : x = ((x.val : ℕ) : ZMod (2 ^ r)) := (ZMod.natCast_zmod_val x).symm
  constructor
  · intro h
    rw [hx] at h
    have h' : ((x.val : ℕ) : ZMod (2 ^ (r - k))) = 0 := by simpa using h
    exact (ZMod.natCast_eq_zero_iff _ _).mp h'
  · intro h
    obtain ⟨t, ht⟩ := h
    have h' : ((x.val : ℕ) : ZMod (2 ^ (r - k))) = 0 := by
      rw [ht]; simp [ZMod.natCast_eq_zero_iff]
    rw [hx]
    simpa using h'

noncomputable def zmodQuotTwoTorsionEquiv (r k : ℕ) (hk : k ≤ r) :
    (ZMod (2 ^ r) ⧸ twoTorsion (ZMod (2 ^ r)) k) ≃+ ZMod (2 ^ (r - k)) :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_castHom_two_pow r k hk)).symm.trans
    (QuotientAddGroup.quotientKerEquivOfSurjective
      ((ZMod.castHom (pow_dvd_pow 2 (by omega : r - k ≤ r)) (ZMod (2 ^ (r - k)))).toAddMonoidHom)
      (ZMod.castHom_surjective (pow_dvd_pow 2 (by omega : r - k ≤ r))))

lemma zmodQuotTwoTorsionEquiv_mk (r k : ℕ) (hk : k ≤ r) (x : ZMod (2 ^ r)) :
    zmodQuotTwoTorsionEquiv r k hk (QuotientAddGroup.mk x) =
      ZMod.castHom (pow_dvd_pow 2 (by omega : r - k ≤ r)) (ZMod (2 ^ (r - k))) x := by
  have h1 : (QuotientAddGroup.quotientAddEquivOfEq (ker_castHom_two_pow r k hk)).symm
      (QuotientAddGroup.mk x) = QuotientAddGroup.mk x := by
    rw [← QuotientAddGroup.quotientAddEquivOfEq_mk (ker_castHom_two_pow r k hk) x]
    exact AddEquiv.symm_apply_apply _ _
  rw [zmodQuotTwoTorsionEquiv, AddEquiv.trans_apply, h1]
  exact QuotientAddGroup.kerLift_mk ((ZMod.castHom (pow_dvd_pow 2 (by omega : r - k ≤ r)) (ZMod (2 ^ (r - k)))).toAddMonoidHom) x

/-- The representative of a cast `ℤ/2^r → ℤ/2^{r-k}`. -/
lemma val_castHom_two_pow (r k : ℕ) (hk : k ≤ r) (x : ZMod (2 ^ r)) :
    (ZMod.castHom (pow_dvd_pow 2 (by omega : r - k ≤ r)) (ZMod (2 ^ (r - k))) x).val
      = x.val % 2 ^ (r - k) := by
  have h : ZMod.castHom (pow_dvd_pow 2 (by omega : r - k ≤ r)) (ZMod (2 ^ (r - k))) x
      = ((x.val : ℕ) : ZMod (2 ^ (r - k))) := by
    conv_lhs => rw [show x = ((x.val : ℕ) : ZMod (2 ^ r)) from (ZMod.natCast_zmod_val x).symm]
    simp
  rw [h, ZMod.val_natCast]

lemma twoTorsion_zmod_top {r k : ℕ} (hk : r ≤ k) : twoTorsion (ZMod (2 ^ r)) k = ⊤ := by
  ext x
  show (2 ^ k : ℕ) • x = 0 ↔ x ∈ (⊤ : AddSubgroup (ZMod (2 ^ r)))
  simp only [AddSubgroup.mem_top, iff_true]
  have hx : x = ((x.val : ℕ) : ZMod (2 ^ r)) := (ZMod.natCast_zmod_val x).symm
  conv_lhs => rw [hx, nsmul_eq_mul, ← Nat.cast_mul]
  rw [ZMod.natCast_eq_zero_iff]
  exact ⟨2 ^ (k - r) * x.val, by rw [← mul_assoc, ← pow_add, show r + (k - r) = k by omega]⟩

end ZModQuot

/-! ### A rational-division identity in `ℝ/ℤ` -/

lemma qz_div_two_pow_mul (A : ℤ) (K k : ℕ) :
    ((((A * (2 ^ k : ℕ) : ℤ) : ℝ) / ((2 : ℝ) ^ (K + k))) : QZ) =
      ((((A : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) := by
  rw [QZ.coe_eq_iff]
  refine ⟨0, ?_⟩
  have h2 : ((2 : ℝ) ^ (K + k)) = (2 : ℝ) ^ K * 2 ^ k := by rw [pow_add]
  rw [h2]
  push_cast
  have hK : (2 : ℝ) ^ K ≠ 0 := pow_ne_zero _ (by norm_num)
  have hk : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  ring

lemma qz_div_two_pow_mul' (A : ℤ) (K k : ℕ) :
    ((((A : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : QZ) =
      ((((A * (2 ^ k : ℕ) : ℤ) : ℝ) / ((2 : ℝ) ^ (K + k))) : QZ) :=
  (qz_div_two_pow_mul A K k).symm

section CBlockFormula

lemma nsmul_Cform (r k : ℕ) (t : ℤ) (x : ZMod (2 ^ r)) :
    (2 ^ k : ℕ) • Cform r t x =
      ((((t * (x.val : ℤ) ^ 2 * (2 ^ k : ℕ) : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1))) : QZ) :=
  QZ.nsmul_coe_div (2 ^ k) (t * (x.val : ℤ) ^ 2) 2 (r + 1)

/-- Vanishing of `2^k C_r(t)` on the `2^k`-torsion, for `k < r`. -/
lemma Cform_nsmul_eq_zero_of_mem {r k : ℕ} (hkr : k < r) (t : ℤ) {x : ZMod (2 ^ r)}
    (hx : x ∈ twoTorsion (ZMod (2 ^ r)) k) : (2 ^ k : ℕ) • Cform r t x = 0 := by
  have hk : k ≤ r := by omega
  have hd : 2 ^ (r - k) ∣ x.val := (nsmul_two_pow_eq_zero_iff r k hk x).mp hx
  obtain ⟨a, ha⟩ := hd
  rw [nsmul_Cform]
  have hsplit : (2 : ℝ) ^ (r + 1) = (2 : ℝ) ^ (r + 1 - k + k) := by congr 1; omega
  rw [hsplit]
  rw [qz_div_two_pow_mul (t * (x.val : ℤ) ^ 2) (r + 1 - k) k]
  have h0 : (0 : QZ) = ((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1 - k)) : ℝ) : QZ) := by simp
  rw [h0, QZ.coe_div_two_pow_eq_iff (K := r + 1 - k), Int.cast_zero]
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨t * (a : ℤ) ^ 2 * (2 ^ (r - k - 1) : ℕ), ?_⟩
  have h2 : ((2 ^ (r - k) : ℕ) : ℤ) * ((2 ^ (r - k) : ℕ) : ℤ)
      = ((2 ^ (r + 1 - k) : ℕ) : ℤ) * ((2 ^ (r - k - 1) : ℕ) : ℤ) := by
    push_cast
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hcast : ((x.val : ℕ) : ℤ) = ((2 ^ (r - k) : ℕ) : ℤ) * (a : ℤ) := by
    rw [ha]; push_cast; ring
  rw [hcast]
  calc t * (((2 ^ (r - k) : ℕ) : ℤ) * (a : ℤ)) ^ 2
      = t * (((2 ^ (r - k) : ℕ) : ℤ) * ((2 ^ (r - k) : ℕ) : ℤ)) * (a : ℤ) ^ 2 := by ring
    _ = t * (((2 ^ (r + 1 - k) : ℕ) : ℤ) * ((2 ^ (r - k - 1) : ℕ) : ℤ)) * (a : ℤ) ^ 2 := by rw [h2]
    _ = ((2 ^ (r + 1 - k) : ℕ) : ℤ) * (t * (a : ℤ) ^ 2 * ((2 ^ (r - k - 1) : ℕ) : ℤ)) := by ring

/-- The quotient of `C_r(t)` by its `2^k`-torsion is `C_{r-k}(t)`. -/
theorem isometric_quotForm_Cform (r k : ℕ) (t : ℤ) (hk : 1 ≤ k) (hkr : k < r) :
    Isometric (quotForm k (Cform r t) (isQuadraticForm_C_block r (by omega) t)
        (fun x hx => Cform_nsmul_eq_zero_of_mem hkr t hx))
      (Cform (r - k) t) := by
  have hk : k ≤ r := by omega
  refine ⟨zmodQuotTwoTorsionEquiv r k hk, fun x => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  show Cform (r - k) t (zmodQuotTwoTorsionEquiv r k hk (QuotientAddGroup.mk a)) = _
  rw [zmodQuotTwoTorsionEquiv_mk]
  set c : ZMod (2 ^ (r - k)) := ZMod.castHom (pow_dvd_pow 2 (by omega : r - k ≤ r)) (ZMod (2 ^ (r - k))) a with hc_def
  have hL : Cform (r - k) t c = ((((t * ((c.val : ℕ) : ℤ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ (r - k + 1))) : QZ) := rfl
  have hR : (2 ^ k : ℕ) • Cform r t a = ((((t * (a.val : ℤ) ^ 2 * (2 ^ k : ℕ) : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1))) : QZ) := nsmul_Cform r k t a
  have hQ : quotForm k (Cform r t) (isQuadraticForm_C_block r (by omega) t)
      (fun x hx => Cform_nsmul_eq_zero_of_mem hkr t hx) (QuotientAddGroup.mk a) = (2 ^ k : ℕ) • Cform r t a := rfl
  rw [hQ, hL, hR]
  have hden : (2 : ℝ) ^ (r + 1) = (2 : ℝ) ^ ((r - k + 1) + k) := by congr 1; omega
  rw [hden]
  rw [qz_div_two_pow_mul (t * (a.val : ℤ) ^ 2) (r - k + 1) k]
  rw [QZ.coe_div_two_pow_eq_iff (K := r - k + 1)]
  -- reduce to `2^{r-k+1} ∣ t (a² - y²)`
  set y : ℤ := ((a.val % 2 ^ (r - k) : ℕ) : ℤ) with hydef
  have hyval : ((c.val : ℕ) : ℤ) = y := by
    rw [hc_def, val_castHom_two_pow r k hk a, hydef]
  rw [hyval]
  have hsub : ((a.val : ℤ) - y) = (2 : ℤ) ^ (r - k) * ((a.val / 2 ^ (r - k) : ℕ) : ℤ) := by
    have hdm := Nat.div_add_mod a.val (2 ^ (r - k))
    have hdmZ : (a.val : ℤ) = (2 : ℤ) ^ (r - k) * ((a.val / 2 ^ (r - k) : ℕ) : ℤ)
        + ((a.val % 2 ^ (r - k) : ℕ) : ℤ) := by
      exact_mod_cast (by linarith : a.val = 2 ^ (r - k) * (a.val / 2 ^ (r - k)) + a.val % 2 ^ (r - k))
    rw [hydef]; linarith
  have hdvd_sq : (2 : ℤ) ^ (r - k + 1) ∣ ((a.val : ℤ) ^ 2 - y ^ 2) := by
    obtain ⟨u, hu⟩ : ∃ u : ℤ, (a.val : ℤ) - y = (2 : ℤ) ^ (r - k) * u :=
      ⟨((a.val / 2 ^ (r - k) : ℕ) : ℤ), hsub⟩
    have h2 : (a.val : ℤ) + y = 2 * ((2 : ℤ) ^ (r - k - 1) * u + y) := by
      have hpow2 : (2 : ℤ) ^ (r - k) = 2 * (2 : ℤ) ^ (r - k - 1) := by
        rw [← pow_succ', show r - k - 1 + 1 = r - k by omega]
      have : (a.val : ℤ) = (2 : ℤ) ^ (r - k) * u + y := by linarith [hu]
      rw [this, hpow2]; ring
    refine ⟨u * ((2 : ℤ) ^ (r - k - 1) * u + y), ?_⟩
    have hpow3 : (2 : ℤ) ^ (r - k + 1) = (2 : ℤ) ^ (r - k) * 2 := by
      rw [show r - k + 1 = (r - k) + 1 by omega, pow_succ]
    rw [hpow3]
    have : (a.val : ℤ) ^ 2 - y ^ 2 = ((a.val : ℤ) - y) * ((a.val : ℤ) + y) := by ring
    rw [this, hu, h2]
    ring
  obtain ⟨w, hw⟩ := hdvd_sq
  have h0 : ((t * (a.val : ℤ) ^ 2 - t * y ^ 2 : ℤ) : ZMod (2 ^ (r - k + 1))) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨t * w, ?_⟩
    push_cast
    linear_combination t * hw
  rw [Int.cast_sub] at h0
  exact (sub_eq_zero.mp h0).symm

end CBlockFormula

/-! ### The `E_r` and `F_r` block formulas -/

section TwoVarBlocks

/-- The `E_r` block form, with its domain written as `(ℤ/2^r)²`. -/
noncomputable def Eform (r : ℕ) : ZMod (2 ^ r) × ZMod (2 ^ r) → QZ :=
  fun x => Block2.form (.E r) x

/-- The `F_r` block form, with its domain written as `(ℤ/2^r)²`. -/
noncomputable def Fform (r : ℕ) : ZMod (2 ^ r) × ZMod (2 ^ r) → QZ :=
  fun x => Block2.form (.F r) x

lemma isQuadraticForm_Eform (r : ℕ) (hr : 0 < r) : IsQuadraticForm (Eform r) :=
  (isFiniteMetricGroup_E_block r hr).1

lemma isQuadraticForm_Fform (r : ℕ) (hr : 0 < r) : IsQuadraticForm (Fform r) :=
  (isFiniteMetricGroup_F_block r hr).1

lemma hasPhase_Eform (r : ℕ) (hr : 1 ≤ r) : HasPhase (Eform r) 0 :=
  hasPhase_E_block r hr

lemma hasPhase_Fform (r : ℕ) (hr : 1 ≤ r) : HasPhase (Fform r) (4 * (r : ZMod 8)) :=
  hasPhase_F_block r hr

lemma twoTorsion_prod_fst {A B : Type*} [AddCommGroup A] [AddCommGroup B] {k : ℕ}
    {x : A × B} (hx : x ∈ twoTorsion (A × B) k) : x.1 ∈ twoTorsion A k := by
  have h : (2 ^ k : ℕ) • x = 0 := hx
  exact congrArg Prod.fst h

lemma twoTorsion_prod_snd {A B : Type*} [AddCommGroup A] [AddCommGroup B] {k : ℕ}
    {x : A × B} (hx : x ∈ twoTorsion (A × B) k) : x.2 ∈ twoTorsion B k := by
  have h : (2 ^ k : ℕ) • x = 0 := hx
  exact congrArg Prod.snd h

lemma nsmul_Eform (r k : ℕ) (x : ZMod (2 ^ r) × ZMod (2 ^ r)) :
    (2 ^ k : ℕ) • Eform r x =
      (((((x.1.val : ℤ) * (x.2.val : ℤ) * (2 ^ k : ℕ) : ℤ) : ℝ) / ((2 : ℝ) ^ r)) : QZ) := by
  have h : Eform r x = (((((x.1.val : ℤ) * (x.2.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ r)) : QZ) := rfl
  rw [h]
  exact QZ.nsmul_coe_div (2 ^ k) ((x.1.val : ℤ) * (x.2.val : ℤ)) 2 r

lemma nsmul_Fform (r k : ℕ) (x : ZMod (2 ^ r) × ZMod (2 ^ r)) :
    (2 ^ k : ℕ) • Fform r x =
      ((((((x.1.val : ℤ) ^ 2 + (x.1.val : ℤ) * (x.2.val : ℤ) + (x.2.val : ℤ) ^ 2)
        * (2 ^ k : ℕ) : ℤ) : ℝ) / ((2 : ℝ) ^ r)) : QZ) := by
  have h : Fform r x
      = (((((x.1.val : ℤ) ^ 2 + (x.1.val : ℤ) * (x.2.val : ℤ) + (x.2.val : ℤ) ^ 2 : ℤ) : ℝ)
          / ((2 : ℝ) ^ r)) : QZ) := rfl
  rw [h]
  exact QZ.nsmul_coe_div (2 ^ k)
    ((x.1.val : ℤ) ^ 2 + (x.1.val : ℤ) * (x.2.val : ℤ) + (x.2.val : ℤ) ^ 2) 2 r

lemma div_two_pow_of_mem_prod {r k : ℕ} (hk : k ≤ r) {x : ZMod (2 ^ r) × ZMod (2 ^ r)}
    (hx : x ∈ twoTorsion (ZMod (2 ^ r) × ZMod (2 ^ r)) k) :
    2 ^ (r - k) ∣ x.1.val ∧ 2 ^ (r - k) ∣ x.2.val :=
  ⟨(nsmul_two_pow_eq_zero_iff r k hk x.1).mp (twoTorsion_prod_fst hx),
   (nsmul_two_pow_eq_zero_iff r k hk x.2).mp (twoTorsion_prod_snd hx)⟩

lemma Eform_nsmul_eq_zero_of_mem {r k : ℕ} (hkr : k < r) {x : ZMod (2 ^ r) × ZMod (2 ^ r)}
    (hx : x ∈ twoTorsion (ZMod (2 ^ r) × ZMod (2 ^ r)) k) :
    (2 ^ k : ℕ) • Eform r x = 0 := by
  have hk : k ≤ r := by omega
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := div_two_pow_of_mem_prod hk hx
  rw [nsmul_Eform]
  have h0 : (0 : QZ) = ((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ r) : ℝ) : QZ) := by simp
  rw [h0, QZ.coe_div_two_pow_eq_iff (K := r), Int.cast_zero]
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    ⟨(a : ℤ) * (b : ℤ) * (2 ^ (r - k) : ℕ), ?_⟩
  have hca : ((x.1.val : ℕ) : ℤ) = ((2 ^ (r - k) : ℕ) : ℤ) * (a : ℤ) := by
    rw [ha]; push_cast; ring
  have hcb : ((x.2.val : ℕ) : ℤ) = ((2 ^ (r - k) : ℕ) : ℤ) * (b : ℤ) := by
    rw [hb]; push_cast; ring
  rw [hca, hcb]
  have hsplit : (2:ℤ) ^ r = (2:ℤ) ^ (r - k) * (2:ℤ) ^ k := by
    rw [← pow_add]; congr 1; omega
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [hsplit]
  ring

lemma Fform_nsmul_eq_zero_of_mem {r k : ℕ} (hkr : k < r) {x : ZMod (2 ^ r) × ZMod (2 ^ r)}
    (hx : x ∈ twoTorsion (ZMod (2 ^ r) × ZMod (2 ^ r)) k) :
    (2 ^ k : ℕ) • Fform r x = 0 := by
  have hk : k ≤ r := by omega
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := div_two_pow_of_mem_prod hk hx
  rw [nsmul_Fform]
  have h0 : (0 : QZ) = ((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ r) : ℝ) : QZ) := by simp
  rw [h0, QZ.coe_div_two_pow_eq_iff (K := r), Int.cast_zero]
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    ⟨((a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2) * (2 ^ (r - k) : ℕ), ?_⟩
  have hca : ((x.1.val : ℕ) : ℤ) = ((2 ^ (r - k) : ℕ) : ℤ) * (a : ℤ) := by
    rw [ha]; push_cast; ring
  have hcb : ((x.2.val : ℕ) : ℤ) = ((2 ^ (r - k) : ℕ) : ℤ) * (b : ℤ) := by
    rw [hb]; push_cast; ring
  rw [hca, hcb]
  have hsplit : (2:ℤ) ^ r = (2:ℤ) ^ (r - k) * (2:ℤ) ^ k := by
    rw [← pow_add]; congr 1; omega
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [hsplit]
  ring

/-- Products of two copies of `ℤ/2^r` modulo `2^k`-torsion. -/
noncomputable def sqQuotTwoTorsionEquiv (r k : ℕ) (hk : k ≤ r) :
    ((ZMod (2 ^ r) × ZMod (2 ^ r)) ⧸ twoTorsion (ZMod (2 ^ r) × ZMod (2 ^ r)) k) ≃+
      (ZMod (2 ^ (r - k)) × ZMod (2 ^ (r - k))) :=
  (quotProdEquiv (A := ZMod (2 ^ r)) (B := ZMod (2 ^ r)) k).trans
    (AddEquiv.prodCongr (zmodQuotTwoTorsionEquiv r k hk) (zmodQuotTwoTorsionEquiv r k hk))

lemma sqQuotTwoTorsionEquiv_mk (r k : ℕ) (hk : k ≤ r) (x y : ZMod (2 ^ r)) :
    sqQuotTwoTorsionEquiv r k hk (QuotientAddGroup.mk (x, y)) =
      (ZMod.castHom (pow_dvd_pow 2 (by omega : r - k ≤ r)) (ZMod (2 ^ (r - k))) x,
       ZMod.castHom (pow_dvd_pow 2 (by omega : r - k ≤ r)) (ZMod (2 ^ (r - k))) y) := by
  simp only [sqQuotTwoTorsionEquiv, AddEquiv.trans_apply, quotProdEquiv_mk]
  show (zmodQuotTwoTorsionEquiv r k hk (QuotientAddGroup.mk x),
      zmodQuotTwoTorsionEquiv r k hk (QuotientAddGroup.mk y)) = _
  rw [zmodQuotTwoTorsionEquiv_mk, zmodQuotTwoTorsionEquiv_mk]

/-- The inverse of `sqQuotTwoTorsionEquiv` on a lifted pair. -/
lemma sqQuotTwoTorsionEquiv_symm_apply (r k : ℕ) (hk : k ≤ r)
    (u v : ZMod (2 ^ (r - k))) :
    (sqQuotTwoTorsionEquiv r k hk).symm (u, v)
      = QuotientAddGroup.mk (((u.val : ℕ) : ZMod (2 ^ r)), ((v.val : ℕ) : ZMod (2 ^ r))) := by
  rw [AddEquiv.symm_apply_eq, sqQuotTwoTorsionEquiv_mk]
  simp

lemma qz_div_two_pow_mul_eq {r k K : ℕ} (h : K + k = r) (A : ℤ) :
    ((((A * (2 ^ k : ℕ) : ℤ) : ℝ) / ((2 : ℝ) ^ r)) : QZ) =
      ((((A : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) := by
  subst h
  exact qz_div_two_pow_mul A K k

/-- The quotient of `E_r` by its `2^k`-torsion is `E_{r-k}`. -/
theorem isometric_E_quotForm (r k : ℕ) (hk : 1 ≤ k) (hkr : k < r) :
    Isometric (Eform (r - k)) (quotForm k (Eform r) (isQuadraticForm_Eform r (by omega))
        (fun x hx => Eform_nsmul_eq_zero_of_mem hkr hx)) := by
  have hk' : k ≤ r := by omega
  refine ⟨(sqQuotTwoTorsionEquiv r k hk').symm, fun y => ?_⟩
  obtain ⟨⟨u, v⟩, rfl⟩ : ∃ p : ZMod (2 ^ (r - k)) × ZMod (2 ^ (r - k)), p = y := ⟨y, rfl⟩
  rw [sqQuotTwoTorsionEquiv_symm_apply]
  rw [show quotForm k (Eform r) (isQuadraticForm_Eform r (by omega))
        (fun x hx => Eform_nsmul_eq_zero_of_mem hkr hx)
        (QuotientAddGroup.mk (((u.val : ℕ) : ZMod (2 ^ r)), ((v.val : ℕ) : ZMod (2 ^ r))))
      = (2 ^ k : ℕ) • Eform r (((u.val : ℕ) : ZMod (2 ^ r)), ((v.val : ℕ) : ZMod (2 ^ r))) from rfl]
  rw [nsmul_Eform]
  have hE : Eform (r - k) (u, v)
      = (((((u.val : ℤ) * (v.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ (r - k))) : QZ) := rfl
  rw [hE]
  have hval1 : ((((u.val : ℕ) : ZMod (2 ^ r)).val : ℕ) : ℤ) = (u.val : ℤ) := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    exact lt_of_lt_of_le u.val_lt (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hval2 : ((((v.val : ℕ) : ZMod (2 ^ r)).val : ℕ) : ℤ) = (v.val : ℤ) := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    exact lt_of_lt_of_le v.val_lt (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [hval1, hval2]
  rw [qz_div_two_pow_mul_eq (K := r - k) (by omega) ((u.val : ℤ) * (v.val : ℤ))]

/-- The quotient of `F_r` by its `2^k`-torsion is `F_{r-k}`. -/
theorem isometric_F_quotForm (r k : ℕ) (hk : 1 ≤ k) (hkr : k < r) :
    Isometric (Fform (r - k)) (quotForm k (Fform r) (isQuadraticForm_Fform r (by omega))
        (fun x hx => Fform_nsmul_eq_zero_of_mem hkr hx)) := by
  have hk' : k ≤ r := by omega
  refine ⟨(sqQuotTwoTorsionEquiv r k hk').symm, fun y => ?_⟩
  obtain ⟨⟨u, v⟩, rfl⟩ : ∃ p : ZMod (2 ^ (r - k)) × ZMod (2 ^ (r - k)), p = y := ⟨y, rfl⟩
  rw [sqQuotTwoTorsionEquiv_symm_apply]
  rw [show quotForm k (Fform r) (isQuadraticForm_Fform r (by omega))
        (fun x hx => Fform_nsmul_eq_zero_of_mem hkr hx)
        (QuotientAddGroup.mk (((u.val : ℕ) : ZMod (2 ^ r)), ((v.val : ℕ) : ZMod (2 ^ r))))
      = (2 ^ k : ℕ) • Fform r (((u.val : ℕ) : ZMod (2 ^ r)), ((v.val : ℕ) : ZMod (2 ^ r))) from rfl]
  rw [nsmul_Fform]
  have hF : Fform (r - k) (u, v)
      = (((((u.val : ℤ) ^ 2 + (u.val : ℤ) * (v.val : ℤ) + (v.val : ℤ) ^ 2 : ℤ) : ℝ)
          / ((2 : ℝ) ^ (r - k))) : QZ) := rfl
  rw [hF]
  have hval1 : ((((u.val : ℕ) : ZMod (2 ^ r)).val : ℕ) : ℤ) = (u.val : ℤ) := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    exact lt_of_lt_of_le u.val_lt (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hval2 : ((((v.val : ℕ) : ZMod (2 ^ r)).val : ℕ) : ℤ) = (v.val : ℤ) := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    exact lt_of_lt_of_le v.val_lt (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [hval1, hval2]
  rw [qz_div_two_pow_mul_eq (K := r - k) (by omega)
    ((u.val : ℤ) ^ 2 + (u.val : ℤ) * (v.val : ℤ) + (v.val : ℤ) ^ 2)]

/-- Isometry is symmetric. -/
lemma Isometric.symm {A B : Type*} [AddCommGroup A] [AddCommGroup B] {q : A → QZ} {q' : B → QZ}
    (h : Isometric q q') : Isometric q' q := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun y => by
    have := he (e.symm y)
    rw [e.apply_symm_apply] at this
    exact this.symm⟩

end TwoVarBlocks

/-! ### The block formulas of Paper A §7 -/

/-- `A[2^k] = A` for a product of two copies of `ℤ/2^r` when `k ≥ r ≥ 1`. -/
lemma prod_twoTorsion_top {r k : ℕ} (hr : 1 ≤ r) (hk : r ≤ k) :
    twoTorsion (ZMod (2 ^ r) × ZMod (2 ^ r)) k = ⊤ := by
  ext x
  show (2 ^ k : ℕ) • x = 0 ↔ x ∈ (⊤ : AddSubgroup (ZMod (2 ^ r) × ZMod (2 ^ r)))
  simp only [AddSubgroup.mem_top, iff_true]
  have h1 : (2 ^ k : ℕ) • x.1 = 0 := by
    have h := twoTorsion_zmod_top (r := r) (k := k) hk
    have : x.1 ∈ twoTorsion (ZMod (2 ^ r)) k := by rw [h]; trivial
    exact this
  have h2 : (2 ^ k : ℕ) • x.2 = 0 := by
    have h := twoTorsion_zmod_top (r := r) (k := k) hk
    have : x.2 ∈ twoTorsion (ZMod (2 ^ r)) k := by rw [h]; trivial
    exact this
  exact Prod.ext h1 h2

lemma hasPhase_Cform (r : ℕ) (hr : 1 ≤ r) (t : ℤ) (ht : Odd t) :
    HasPhase (Cform r t) ((t + 4 * (r : ℤ) * (eps2 t : ℤ) : ℤ) : ZMod 8) :=
  hasPhase_C_block r hr t ht

section CBlockFormula2

/-- **Paper A §7, block formula for `C_r(t)`** (`1 ≤ k < r`):
`σ_k(C_r(t)) = t + 4(r-k) ε(t) (mod 8)`. -/
theorem hasSigma_Cform (r k : ℕ) (t : ℤ) (ht : Odd t) (hr : 1 ≤ r) (hk : 1 ≤ k) (hkr : k < r) :
    HasSigma k (Cform r t) ((t + 4 * ((r - k : ℕ) : ℤ) * (eps2 t : ℤ) : ℤ) : ZMod 8) := by
  have hq : IsQuadraticForm (Cform r t) := isQuadraticForm_C_block r hr t
  have hv : ∀ x ∈ twoTorsion (ZMod (2 ^ r)) k, (2 ^ k : ℕ) • Cform r t x = 0 :=
    fun x hx => Cform_nsmul_eq_zero_of_mem hkr t hx
  refine hasSigma_of_hasPhase_quotForm k (Cform r t) hq hv ?_
  have hiso : Isometric (Cform (r - k) t)
      (quotForm k (Cform r t) hq hv) := (isometric_quotForm_Cform r k t hk hkr).symm
  have hph : HasPhase (Cform (r - k) t)
      ((t + 4 * ((r - k : ℕ) : ℤ) * (eps2 t : ℤ) : ℤ) : ZMod 8) :=
    hasPhase_Cform (r - k) (by omega) t ht
  obtain ⟨e, he⟩ := hiso
  exact hasPhase_congr e he hph

/-- `σ_r(C_r(t)) = ∞` for `t` odd: the higher Gauss sum vanishes. -/
theorem tau2pow_Cform_eq_zero' (r : ℕ) (hr : 1 ≤ r) (t : ℤ) (ht : Odd t) :
    tau2pow r (Cform r t) = 0 :=
  tau2pow_Cform_eq_zero r hr t ht

/-- **Paper A §7, block formula for `C_r(t)`** (`k > r`): `σ_k(C_r(t)) = 0`. -/
theorem hasSigma_Cform_gt (r k : ℕ) (t : ℤ) (hr : 1 ≤ r) (hkr : r < k) :
    HasSigma k (Cform r t) 0 := by
  refine hasSigma_of_torsion_top k (Cform r t) (isQuadraticForm_C_block r hr t)
    (fun x _ => ?_) (twoTorsion_zmod_top (by omega))
  rw [nsmul_Cform]
  have h0 : (0 : QZ) = ((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1)) : ℝ) : QZ) := by simp
  rw [h0, QZ.coe_div_two_pow_eq_iff (K := r + 1), Int.cast_zero]
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    ⟨t * (x.val : ℤ) ^ 2 * (2 ^ (k - r - 1) : ℕ), ?_⟩
  have hpow : (2:ℤ) ^ k = (2:ℤ) ^ (r + 1) * (2:ℤ) ^ (k - r - 1) := by
    rw [← pow_add]; congr 1; omega
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [hpow]
  ring

/-- **Paper A §7, block formula for `E_r`** (`1 ≤ k < r`): `σ_k(E_r) = 0`. -/
theorem hasSigma_Eform (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) (hkr : k < r) :
    HasSigma k (Eform r) 0 := by
  have hq : IsQuadraticForm (Eform r) := isQuadraticForm_Eform r (by omega)
  have hv : ∀ x ∈ twoTorsion (ZMod (2 ^ r) × ZMod (2 ^ r)) k, (2 ^ k : ℕ) • Eform r x = 0 :=
    fun x hx => Eform_nsmul_eq_zero_of_mem hkr hx
  refine hasSigma_of_hasPhase_quotForm k (Eform r) hq hv ?_
  have hiso : Isometric (Eform (r - k)) (quotForm k (Eform r) hq hv) :=
    isometric_E_quotForm r k hk hkr
  have hph : HasPhase (Eform (r - k)) 0 := hasPhase_Eform (r - k) (by omega)
  obtain ⟨e, he⟩ := hiso
  exact hasPhase_congr e he hph

/-- `4 * (m : ZMod 8) = 4` if `m` is odd and `0` otherwise. -/
lemma four_mul_natCast_zmod8 (m : ℕ) :
    (4 : ZMod 8) * (m : ZMod 8) = if Odd m then 4 else 0 := by
  have h8 : (m : ZMod 8) = ((m % 8 : ℕ) : ZMod 8) := by
    rw [ZMod.natCast_eq_natCast_iff']; simp
  rw [h8]
  have hdiv := Nat.div_add_mod m 8
  have hodd : Odd m ↔ Odd (m % 8) := by
    constructor
    · intro ⟨k, hk⟩
      exact ⟨(m % 8) / 2, by omega⟩
    · intro ⟨k, hk⟩
      exact ⟨m / 8 * 4 + k, by omega⟩
  have hiff : (if Odd m then (4 : ZMod 8) else 0) = (if Odd (m % 8) then 4 else 0) := by
    simp only [hodd]
  rw [hiff]
  have hlt : m % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize hm : m % 8 = r at hlt ⊢
  interval_cases r <;> decide

/-- **Paper A §7, block formula for `F_r`** (`1 ≤ k < r`):
`σ_k(F_r) = 4` if `r - k` is odd and `0` otherwise. -/
theorem hasSigma_Fform (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) (hkr : k < r) :
    HasSigma k (Fform r) (if Odd (r - k) then 4 else 0) := by
  have hq : IsQuadraticForm (Fform r) := isQuadraticForm_Fform r (by omega)
  have hv : ∀ x ∈ twoTorsion (ZMod (2 ^ r) × ZMod (2 ^ r)) k, (2 ^ k : ℕ) • Fform r x = 0 :=
    fun x hx => Fform_nsmul_eq_zero_of_mem hkr hx
  refine hasSigma_of_hasPhase_quotForm k (Fform r) hq hv ?_
  have hiso : Isometric (Fform (r - k)) (quotForm k (Fform r) hq hv) :=
    isometric_F_quotForm r k hk hkr
  have hph : HasPhase (Fform (r - k)) (4 * ((r - k : ℕ) : ZMod 8)) := hasPhase_Fform (r - k) (by omega)
  rw [four_mul_natCast_zmod8] at hph
  obtain ⟨e, he⟩ := hiso
  exact hasPhase_congr e he hph

/-- **Paper A §7, block formula for `E_r`** (`k ≥ r`): `σ_k(E_r) = 0`. -/
theorem hasSigma_Eform_ge (r k : ℕ) (hr : 1 ≤ r) (hkr : r ≤ k) :
    HasSigma k (Eform r) 0 := by
  refine hasSigma_of_torsion_top k (Eform r) (isQuadraticForm_Eform r (by omega))
    (fun x _ => ?_) (prod_twoTorsion_top hr hkr)
  rw [nsmul_Eform]
  have h0 : (0 : QZ) = ((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ r) : ℝ) : QZ) := by simp
  rw [h0, QZ.coe_div_two_pow_eq_iff (K := r), Int.cast_zero]
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    ⟨(x.1.val : ℤ) * (x.2.val : ℤ) * (2 ^ (k - r) : ℕ), ?_⟩
  have hpow : (2:ℤ) ^ k = (2:ℤ) ^ r * (2:ℤ) ^ (k - r) := by
    rw [← pow_add]; congr 1; omega
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [hpow]
  ring

/-- **Paper A §7, block formula for `F_r`** (`k ≥ r`): `σ_k(F_r) = 0`. -/
theorem hasSigma_Fform_ge (r k : ℕ) (hr : 1 ≤ r) (hkr : r ≤ k) :
    HasSigma k (Fform r) 0 := by
  refine hasSigma_of_torsion_top k (Fform r) (isQuadraticForm_Fform r (by omega))
    (fun x _ => ?_) (prod_twoTorsion_top hr hkr)
  rw [nsmul_Fform]
  have h0 : (0 : QZ) = ((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ r) : ℝ) : QZ) := by simp
  rw [h0, QZ.coe_div_two_pow_eq_iff (K := r), Int.cast_zero]
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    ⟨((x.1.val : ℤ) ^ 2 + (x.1.val : ℤ) * (x.2.val : ℤ) + (x.2.val : ℤ) ^ 2) * (2 ^ (k - r) : ℕ), ?_⟩
  have hpow : (2:ℤ) ^ k = (2:ℤ) ^ r * (2:ℤ) ^ (k - r) := by
    rw [← pow_add]; congr 1; omega
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [hpow]
  ring

end CBlockFormula2

/-! ### The odd-primary block formulas `σ_j(O(p,k,u))` -/

section CyclicOddFormula

lemma twoTorsion_zmod_odd_prime {p k j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    twoTorsion (ZMod (p ^ k)) j = ⊥ := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  ext x
  show (2 ^ j : ℕ) • x = 0 ↔ x ∈ (⊥ : AddSubgroup (ZMod (p ^ k)))
  rw [AddSubgroup.mem_bot]
  have hns : (2 ^ j : ℕ) • x = ((2 ^ j * x.val : ℕ) : ZMod (p ^ k)) := by
    conv_lhs => rw [show x = ((x.val : ℕ) : ZMod (p ^ k)) from (ZMod.natCast_zmod_val x).symm]
    rw [nsmul_eq_mul, ← Nat.cast_mul]
  rw [hns, ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    have h2p : Nat.Coprime 2 p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd
      rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
      · exact absurd h1 (by have := hp.two_le; omega)
      · exact hp2 h2
    have hcop : Nat.Coprime (p ^ k) (2 ^ j) := (h2p.pow j k).symm
    have hd : p ^ k ∣ x.val := hcop.dvd_of_dvd_mul_left h
    have h0 : ((x.val : ℕ) : ZMod (p ^ k)) = 0 := (ZMod.natCast_eq_zero_iff x.val (p ^ k)).mpr hd
    rwa [ZMod.natCast_zmod_val] at h0
  · intro h
    rw [h]
    simp [ZMod.val_zero]

/-- For odd `p`, the quotient of `O(p,k,u)` by its `2^j`-torsion (`= 0`) is
`O(p,k,u 2^j)`, i.e. `σ_j(O(p,k,u)) = c(O(p,k,u 2^j))`. -/
theorem isometric_cyclicForm_quotForm (p k j : ℕ) [NeZero (p ^ k)] (hp : p.Prime) (hp2 : p ≠ 2) (u : ℤ) :
    Isometric (cyclicForm p k (u * 2 ^ j))
      (quotForm j (cyclicForm p k u) (isQuadraticForm_cyclicForm p k hp u)
        (fun x hx => by
          rw [twoTorsion_zmod_odd_prime hp hp2] at hx
          rw [AddSubgroup.mem_bot] at hx
          rw [hx]; simp)) := by
  refine ⟨QuotientAddGroup.quotientBot.symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq
      (twoTorsion_zmod_odd_prime (k := k) (j := j) hp hp2)).symm, fun x => ?_⟩
  have hbot : ∀ y : ZMod (p ^ k),
      (QuotientAddGroup.quotientBot (QuotientAddGroup.mk y : ZMod (p ^ k) ⧸ (⊥ : AddSubgroup (ZMod (p ^ k)))))
        = y := by
    intro y
    change QuotientAddGroup.kerLift (AddMonoidHom.id (ZMod (p ^ k))) (QuotientAddGroup.mk y) = y
    rw [QuotientAddGroup.kerLift_mk]
    rfl
  have hq : QuotientAddGroup.quotientBot.symm x
      = (QuotientAddGroup.mk x : ZMod (p ^ k) ⧸ (⊥ : AddSubgroup (ZMod (p ^ k)))) := by
    rw [AddEquiv.symm_apply_eq]
    exact (hbot x).symm
  have hmk : (QuotientAddGroup.quotientBot.symm.trans
      (QuotientAddGroup.quotientAddEquivOfEq
        (twoTorsion_zmod_odd_prime (k := k) (j := j) hp hp2)).symm) x
      = QuotientAddGroup.mk x := by
    rw [AddEquiv.trans_apply, hq]
    rw [← QuotientAddGroup.quotientAddEquivOfEq_mk
      (twoTorsion_zmod_odd_prime (k := k) (j := j) hp hp2)]
    exact AddEquiv.symm_apply_apply _ _
  rw [hmk]
  show quotForm j (cyclicForm p k u) (isQuadraticForm_cyclicForm p k hp u) _ (QuotientAddGroup.mk x)
    = cyclicForm p k (u * 2 ^ j) x
  rw [show quotForm j (cyclicForm p k u) (isQuadraticForm_cyclicForm p k hp u) _ (QuotientAddGroup.mk x)
    = (2 ^ j : ℕ) • cyclicForm p k u x from rfl]
  rw [cyclicForm, cyclicForm, QZ.nsmul_coe_div]
  congr 1
  push_cast
  ring

lemma zmod_odd_mul_two_pow_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u : ℤ}
    (hu : (u : ZMod p) ≠ 0) (j : ℕ) : ((u * 2 ^ j : ℤ) : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have h2ne : ((2 : ℕ) : ZMod p) = 0 → False := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
    · exact absurd h1 (by have := hp.two_le; omega)
    · exact hp2 h2
  push_cast
  exact mul_ne_zero hu (pow_ne_zero _ h2ne)

/-- **Paper A §7, block formula for `O(p,k,u)`**, `k` even: `σ_j = 0`. -/
theorem hasSigma_cyclicForm_even (p m j : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) (u : ℤ)
    (hu : (u : ZMod p) ≠ 0) : HasSigma j (cyclicForm p (2 * m) u) 0 := by
  have hp : p.Prime := Fact.out
  haveI : NeZero (p ^ (2 * m)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hv : ∀ x ∈ twoTorsion (ZMod (p ^ (2 * m))) j,
      (2 ^ j : ℕ) • cyclicForm p (2 * m) u x = 0 := by
    intro x hx
    rw [twoTorsion_zmod_odd_prime hp hp2, AddSubgroup.mem_bot] at hx
    rw [hx]; simp
  refine hasSigma_of_hasPhase_quotForm j (cyclicForm p (2 * m) u)
    (isQuadraticForm_cyclicForm p (2 * m) hp u) hv ?_
  obtain ⟨e, he⟩ := isometric_cyclicForm_quotForm p (2 * m) j hp hp2 u
  exact hasPhase_congr e he (hasPhase_cyclicForm_even p m hp2 (u * 2 ^ j)
    (zmod_odd_mul_two_pow_ne_zero hp2 hu j))

/-- **Paper A §7, block formula for `O(p,k,u)`**, `k` odd, `p ≡ 3 (mod 4)`:
`σ_j = 2 (u 2^j / p) (mod 8)`. -/
theorem hasSigma_cyclicForm_odd_p3 (p m j : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2) (u : ℤ)
    (hu : (u : ZMod p) ≠ 0) (h3 : p % 4 = 3) :
    HasSigma j (cyclicForm p (2 * m + 1) u) (2 * (legendreSym p (u * 2 ^ j) : ZMod 8)) := by
  have hp : p.Prime := Fact.out
  haveI : NeZero (p ^ (2 * m + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hv : ∀ x ∈ twoTorsion (ZMod (p ^ (2 * m + 1))) j,
      (2 ^ j : ℕ) • cyclicForm p (2 * m + 1) u x = 0 := by
    intro x hx
    rw [twoTorsion_zmod_odd_prime hp hp2, AddSubgroup.mem_bot] at hx
    rw [hx]; simp
  refine hasSigma_of_hasPhase_quotForm j (cyclicForm p (2 * m + 1) u)
    (isQuadraticForm_cyclicForm p (2 * m + 1) hp u) hv ?_
  obtain ⟨e, he⟩ := isometric_cyclicForm_quotForm p (2 * m + 1) j hp hp2 u
  exact hasPhase_congr e he (hasPhase_cyclicForm_odd_p3 p m hp2 (u * 2 ^ j)
    (zmod_odd_mul_two_pow_ne_zero hp2 hu j) h3)

/-- **Paper A §7, block formula for `O(p,k,u)`**, `k` odd, `p ≡ 1 (mod 4)`, `(u 2^j/p) = 1`:
`σ_j = 0`. -/
theorem hasSigma_cyclicForm_odd_p1_pos (p m j : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2)
    (u : ℤ) (hu : (u : ZMod p) ≠ 0) (h1 : p % 4 = 1) (hleg : legendreSym p (u * 2 ^ j) = 1) :
    HasSigma j (cyclicForm p (2 * m + 1) u) 0 := by
  have hp : p.Prime := Fact.out
  haveI : NeZero (p ^ (2 * m + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hv : ∀ x ∈ twoTorsion (ZMod (p ^ (2 * m + 1))) j,
      (2 ^ j : ℕ) • cyclicForm p (2 * m + 1) u x = 0 := by
    intro x hx
    rw [twoTorsion_zmod_odd_prime hp hp2, AddSubgroup.mem_bot] at hx
    rw [hx]; simp
  refine hasSigma_of_hasPhase_quotForm j (cyclicForm p (2 * m + 1) u)
    (isQuadraticForm_cyclicForm p (2 * m + 1) hp u) hv ?_
  obtain ⟨e, he⟩ := isometric_cyclicForm_quotForm p (2 * m + 1) j hp hp2 u
  exact hasPhase_congr e he (hasPhase_cyclicForm_odd_p1_pos p m hp2 (u * 2 ^ j)
    (zmod_odd_mul_two_pow_ne_zero hp2 hu j) h1 hleg)

/-- **Paper A §7, block formula for `O(p,k,u)`**, `k` odd, `p ≡ 1 (mod 4)`, `(u 2^j/p) = -1`:
`σ_j = 4`. -/
theorem hasSigma_cyclicForm_odd_p1_neg (p m j : ℕ) [Fact p.Prime] [NeZero p] (hp2 : p ≠ 2)
    (u : ℤ) (hu : (u : ZMod p) ≠ 0) (h1 : p % 4 = 1) (hleg : legendreSym p (u * 2 ^ j) = -1) :
    HasSigma j (cyclicForm p (2 * m + 1) u) 4 := by
  have hp : p.Prime := Fact.out
  haveI : NeZero (p ^ (2 * m + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hv : ∀ x ∈ twoTorsion (ZMod (p ^ (2 * m + 1))) j,
      (2 ^ j : ℕ) • cyclicForm p (2 * m + 1) u x = 0 := by
    intro x hx
    rw [twoTorsion_zmod_odd_prime hp hp2, AddSubgroup.mem_bot] at hx
    rw [hx]; simp
  refine hasSigma_of_hasPhase_quotForm j (cyclicForm p (2 * m + 1) u)
    (isQuadraticForm_cyclicForm p (2 * m + 1) hp u) hv ?_
  obtain ⟨e, he⟩ := isometric_cyclicForm_quotForm p (2 * m + 1) j hp hp2 u
  exact hasPhase_congr e he (hasPhase_cyclicForm_odd_p1_neg p m hp2 (u * 2 ^ j)
    (zmod_odd_mul_two_pow_ne_zero hp2 hu j) h1 hleg)

end CyclicOddFormula

/-! ### Paper A §7: obstructions to a natural graded family -/

section Obstructions

/-- Anti-isometry of a form with itself: an additive equivalence reversing the sign. -/
def AntiIsometric {A : Type*} [AddCommGroup A] (q : A → QZ) : Prop :=
  ∃ e : A ≃+ A, ∀ x, q (e x) = -q x

/-- **Paper A §7, obstruction 1 (infinite values)**: `σ_k(C_k(1)) = ∞` while `σ_k(E_k) = 0`;
no integer signature represents `∞` distinctly from `0`. -/
theorem obstruction_infinite_values (k : ℕ) (hk : 1 ≤ k) :
    tau2pow k (Cform k 1) = 0 ∧ HasSigma k (Eform k) 0 :=
  ⟨tau2pow_Cform_eq_zero k hk 1 (by decide), hasSigma_Eform_ge k k hk le_rfl⟩

lemma legendreSym_three_two : legendreSym 3 2 = -1 := by decide
lemma legendreSym_three_four : legendreSym 3 4 = 1 := by decide
lemma one_ne_zero_zmod3 : (1 : ZMod 3) ≠ 0 := by decide
lemma two_ne_zero_zmod3 : (2 : ZMod 3) ≠ 0 := by decide
lemma three_mod_four : (3 : ℕ) % 4 = 3 := by decide
lemma three_ne_two : (3 : ℕ) ≠ 2 := by decide

/-! #### Obstruction 4 (additivity), odd part -/

/-- The matrix `[[1,1],[1,-1]]` mod 3, an additive equivalence `(ℤ/3)² ≃ (ℤ/3)²`. -/
noncomputable def addEquiv3 : (ZMod 3 × ZMod 3) ≃+ (ZMod 3 × ZMod 3) where
  toFun p := (p.1 + p.2, p.1 - p.2)
  invFun p := (2 * (p.1 + p.2), 2 * (p.1 - p.2))
  left_inv p := by
    obtain ⟨a, b⟩ := p
    have h4 : (4 : ZMod 3) = 1 := by decide
    simp only [Prod.mk.injEq]
    constructor
    · calc 2 * ((a + b) + (a - b)) = 4 * a := by ring
        _ = a := by rw [h4, one_mul]
    · calc 2 * ((a + b) - (a - b)) = 4 * b := by ring
        _ = b := by rw [h4, one_mul]
  right_inv p := by
    obtain ⟨a, b⟩ := p
    have h4 : (4 : ZMod 3) = 1 := by decide
    simp only [Prod.mk.injEq]
    constructor
    · calc 2 * (a + b) + 2 * (a - b) = 4 * a := by ring
        _ = a := by rw [h4, one_mul]
    · calc 2 * (a + b) - 2 * (a - b) = 4 * b := by ring
        _ = b := by rw [h4, one_mul]
  map_add' p q := by ext <;> simp <;> ring

/-- `O(p,1,u)` on `ℤ/3` written as a fraction over `3`. -/
lemma cyclicForm_three_eq (u : ℤ) (x : ZMod 3) :
    cyclicForm 3 1 u x = ((((u * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / 3 : ℝ) : QZ) := by
  rw [cyclicForm]
  norm_num

/-- `2(a+b)²/3 + 2(a-b)²/3 = a²/3 + b²/3` in `ℝ/ℤ`: the doubles of `x = (ℤ/3, x²/3)`
and `y = (ℤ/3, 2x²/3)` agree. -/
lemma additivity_odd_form (a b : ZMod 3) :
    cyclicForm 3 1 2 (a + b) + cyclicForm 3 1 2 (a - b)
      = cyclicForm 3 1 1 a + cyclicForm 3 1 1 b := by
  rw [cyclicForm_three_eq 2 (a + b), cyclicForm_three_eq 2 (a - b),
    cyclicForm_three_eq 1 a, cyclicForm_three_eq 1 b]
  have hadd : ∀ A B : ℤ, (((A : ℝ) / 3 : ℝ) : QZ) + (((B : ℝ) / 3 : ℝ) : QZ)
      = ((((A + B : ℤ) : ℝ) / 3 : ℝ) : QZ) := by
    intro A B
    rw [← AddCircle.coe_add]
    congr 1
    push_cast
    ring
  rw [hadd, hadd]
  apply (QZ.coe_div_eq_iff (by norm_num : (3 : ℕ) ≠ 0)).mpr
  have ha : (((a + b).val : ℕ) : ZMod 3) = a + b := ZMod.natCast_zmod_val _
  have hb : (((a - b).val : ℕ) : ZMod 3) = a - b := ZMod.natCast_zmod_val _
  have ha' : ((a.val : ℕ) : ZMod 3) = a := ZMod.natCast_zmod_val _
  have hb' : ((b.val : ℕ) : ZMod 3) = b := ZMod.natCast_zmod_val _
  push_cast
  rw [ha, hb, ha', hb']
  have h4 : (4 : ZMod 3) = 1 := by decide
  have h : (2 : ZMod 3) * (a + b) ^ 2 + 2 * (a - b) ^ 2 = 4 * a ^ 2 + 4 * b ^ 2 := by ring
  rw [h]
  rw [show (4 : ZMod 3) * a ^ 2 + 4 * b ^ 2
      = (4 : ZMod 3) * a ^ 2 + (4 : ZMod 3) * b ^ 2 from by ring, h4]

/-- **Paper A §7, obstruction 4 (additivity), odd part**: `x = (ℤ/3, x²/3)` and
`y = (ℤ/3, 2x²/3)` have isometric doubles `x ⊕ x ≅ y ⊕ y` (matrix `[[1,1],[1,-1]]`),
while `σ_1(x) = 6 ≠ 2 = σ_1(y)`. -/
theorem obstruction_additivity_odd :
    Isometric (orth (cyclicForm 3 1 1) (cyclicForm 3 1 1))
      (orth (cyclicForm 3 1 2) (cyclicForm 3 1 2)) ∧
    HasSigma 1 (cyclicForm 3 1 1) 6 ∧ HasSigma 1 (cyclicForm 3 1 2) 2 := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  haveI : NeZero 3 := ⟨by decide⟩
  haveI : NeZero (3 ^ 1) := ⟨by norm_num⟩
  refine ⟨⟨addEquiv3, fun p => ?_⟩, ?_, ?_⟩
  · obtain ⟨a, b⟩ := p
    show cyclicForm 3 1 2 (a + b) + cyclicForm 3 1 2 (a - b) = cyclicForm 3 1 1 a + cyclicForm 3 1 1 b
    exact additivity_odd_form a b
  · have hleg : legendreSym 3 ((1 : ℤ) * 2 ^ 1) = -1 := by
      rw [show ((1 : ℤ) * 2 ^ 1) = 2 by norm_num]; exact legendreSym_three_two
    have h := hasSigma_cyclicForm_odd_p3 3 0 1 three_ne_two (1 : ℤ)
      one_ne_zero_zmod3 three_mod_four
    rw [hleg] at h
    have h' : (2 * ((-1 : ℤ) : ZMod 8)) = (6 : ZMod 8) := by decide
    rwa [h'] at h
  · have hleg : legendreSym 3 ((2 : ℤ) * 2 ^ 1) = 1 := by
      rw [show ((2 : ℤ) * 2 ^ 1) = 4 by norm_num]; exact legendreSym_three_four
    have h := hasSigma_cyclicForm_odd_p3 3 0 1 three_ne_two (2 : ℤ)
      two_ne_zero_zmod3 three_mod_four
    rw [hleg] at h
    have h' : (2 * ((1 : ℤ) : ZMod 8)) = (2 : ZMod 8) := by decide
    rwa [h'] at h

/-! #### Obstruction 3 (anti-isometry): `F_2` is real -/

/-- The anti-involution `J = [[1,2],[2,3]]` of `F_2 = ((ℤ/4)², (x²+xy+y²)/4)`. -/
def F2anti : (ZMod 4 × ZMod 4) →+ (ZMod 4 × ZMod 4) where
  toFun p := (p.1 + 2 * p.2, 2 * p.1 + 3 * p.2)
  map_zero' := by ext <;> simp
  map_add' p q := by ext <;> simp <;> ring

lemma F2anti_invol (p : ZMod 4 × ZMod 4) : F2anti (F2anti p) = p := by
  obtain ⟨x, y⟩ := p
  have h5 : (5 : ZMod 4) = 1 := by decide
  have h8 : (8 : ZMod 4) = 0 := by decide
  have h13 : (13 : ZMod 4) = 1 := by decide
  show ((x + 2 * y) + 2 * (2 * x + 3 * y), 2 * (x + 2 * y) + 3 * (2 * x + 3 * y)) = (x, y)
  simp only [Prod.mk.injEq]
  constructor
  · calc x + 2 * y + 2 * (2 * x + 3 * y) = 5 * x + 8 * y := by ring
      _ = x := by
        rw [show (5 : ZMod 4) * x + 8 * y = (5 : ZMod 4) * x + (8 : ZMod 4) * y from by ring, h5, h8]
        ring
  · calc 2 * (x + 2 * y) + 3 * (2 * x + 3 * y) = 8 * x + 13 * y := by ring
      _ = y := by
        rw [show (8 : ZMod 4) * x + 13 * y = (8 : ZMod 4) * x + (13 : ZMod 4) * y from by ring, h8, h13]
        ring

noncomputable def F2antiEquiv : (ZMod 4 × ZMod 4) ≃+ (ZMod 4 × ZMod 4) where
  toFun := F2anti
  invFun := F2anti
  left_inv := F2anti_invol
  right_inv := F2anti_invol
  map_add' := F2anti.map_add

/-- `J` reverses the sign of `F_2 = ((ℤ/4)², (x²+xy+y²)/4)`. -/
lemma F2anti_anti (p : ZMod 4 × ZMod 4) : Fform 2 (F2antiEquiv p) = - Fform 2 p := by
  obtain ⟨x, y⟩ := p
  have hF : ∀ q : ZMod 4 × ZMod 4, Fform 2 q
      = (((((q.1.val : ℤ) ^ 2 + (q.1.val : ℤ) * (q.2.val : ℤ) + (q.2.val : ℤ) ^ 2 : ℤ) : ℝ)
          / ((2 : ℝ) ^ 2)) : QZ) := fun q => rfl
  rw [hF, hF]
  have hneg : - (((((x.val : ℤ) ^ 2 + (x.val : ℤ) * (y.val : ℤ) + (y.val : ℤ) ^ 2 : ℤ) : ℝ)
        / ((2 : ℝ) ^ 2)) : QZ)
      = ((((-((x.val : ℤ) ^ 2 + (x.val : ℤ) * (y.val : ℤ) + (y.val : ℤ) ^ 2) : ℤ) : ℝ)
          / ((2 : ℝ) ^ 2)) : QZ) := by
    rw [← AddCircle.coe_neg]
    congr 1
    push_cast
    ring
  rw [hneg, QZ.coe_div_two_pow_eq_iff (K := 2)]
  have hu : ((((F2antiEquiv (x, y)).1.val : ℕ) : ℕ) : ZMod 4) = x + 2 * y := by
    have h1 : (F2antiEquiv (x, y)).1 = x + 2 * y := rfl
    rw [h1]; exact ZMod.natCast_zmod_val _
  have hv : ((((F2antiEquiv (x, y)).2.val : ℕ) : ℕ) : ZMod 4) = 2 * x + 3 * y := by
    have h1 : (F2antiEquiv (x, y)).2 = 2 * x + 3 * y := rfl
    rw [h1]; exact ZMod.natCast_zmod_val _
  push_cast
  rw [hu, hv, ZMod.natCast_zmod_val x, ZMod.natCast_zmod_val y]
  have h8 : (8 : ZMod 4) = 0 := by decide
  have h24 : (24 : ZMod 4) = 0 := by decide
  have h20 : (20 : ZMod 4) = 0 := by decide
  have hsq : (x + 2 * y) ^ 2 + (x + 2 * y) * (2 * x + 3 * y) + (2 * x + 3 * y) ^ 2
      + (x ^ 2 + x * y + y ^ 2) = 8 * x ^ 2 + 24 * x * y + 20 * y ^ 2 := by ring
  have hzero : (8 * x ^ 2 + 24 * x * y + 20 * y ^ 2 : ZMod 4) = 0 := by
    rw [show (8 * x ^ 2 + 24 * x * y + 20 * y ^ 2 : ZMod 4)
      = (8 : ZMod 4) * x ^ 2 + (24 : ZMod 4) * (x * y) + (20 : ZMod 4) * y ^ 2 from by ring,
      h8, h24, h20]
    ring
  rw [hzero] at hsq
  linear_combination hsq

/-- **Paper A §7, obstruction 3 (anti-isometry)**: `F_2` is real (anti-isometric to itself
via `J = [[1,2],[2,3]]`), while `σ_1(F_2) = 4`.  A functorial integer signature
`s ≡ 4 (mod 8)` compatible with anti-isometries would satisfy `s = -s`, hence `s = 0`,
a contradiction. -/
theorem obstruction_anti_isometry_F2 :
    AntiIsometric (Fform 2) ∧ HasSigma 1 (Fform 2) 4 := by
  refine ⟨⟨F2antiEquiv, F2anti_anti⟩, ?_⟩
  have h := hasSigma_Fform 2 1 (by decide : 1 ≤ 2) (by decide : 1 ≤ 1) (by decide : 1 < 2)
  have h' : (if Odd (2 - 1) then (4 : ZMod 8) else 0) = 4 := by decide
  rwa [h'] at h

/-- The arithmetic content of Paper A §7, obstruction 3: an integer signature `s ≡ 4 (mod 8)`
compatible with anti-isometries would satisfy `s = -s`, hence `s = 0`, a contradiction. -/
theorem no_anti_isometry_integer_signature : ¬ ∃ s : ℤ, s = -s ∧ (s : ZMod 8) = 4 := by
  rintro ⟨s, hs, hmod⟩
  have hs0 : s = 0 := by omega
  rw [hs0] at hmod
  exact absurd hmod (by decide)

end Obstructions

/-! #### Obstruction 4 (additivity), 2-primary part -/

/-- The matrix `[[2,3],[3,6]]` mod 8, an additive equivalence `(ℤ/8)² ≃ (ℤ/8)²`
(determinant `3`, a unit). -/
noncomputable def matEquiv8 : (ZMod 8 × ZMod 8) ≃+ (ZMod 8 × ZMod 8) where
  toFun p := (2 * p.1 + 3 * p.2, 3 * p.1 + 6 * p.2)
  invFun p := (2 * p.1 + 7 * p.2, 7 * p.1 + 6 * p.2)
  left_inv p := by
    obtain ⟨a, b⟩ := p
    have h25 : (25 : ZMod 8) = 1 := by decide
    have h48 : (48 : ZMod 8) = 0 := by decide
    have h32 : (32 : ZMod 8) = 0 := by decide
    have h57 : (57 : ZMod 8) = 1 := by decide
    show (2 * (2 * a + 3 * b) + 7 * (3 * a + 6 * b),
      7 * (2 * a + 3 * b) + 6 * (3 * a + 6 * b)) = (a, b)
    simp only [Prod.mk.injEq]
    constructor
    · calc 2 * (2 * a + 3 * b) + 7 * (3 * a + 6 * b) = 25 * a + 48 * b := by ring
        _ = a := by
          rw [show (25 : ZMod 8) * a + 48 * b = (25 : ZMod 8) * a + (48 : ZMod 8) * b from by ring,
            h25, h48]
          ring
    · calc 7 * (2 * a + 3 * b) + 6 * (3 * a + 6 * b) = 32 * a + 57 * b := by ring
        _ = b := by
          rw [show (32 : ZMod 8) * a + 57 * b = (32 : ZMod 8) * a + (57 : ZMod 8) * b from by ring,
            h32, h57]
          ring
  right_inv p := by
    obtain ⟨a, b⟩ := p
    have h25 : (25 : ZMod 8) = 1 := by decide
    have h48 : (48 : ZMod 8) = 0 := by decide
    have h32 : (32 : ZMod 8) = 0 := by decide
    have h57 : (57 : ZMod 8) = 1 := by decide
    show (2 * (2 * a + 7 * b) + 3 * (7 * a + 6 * b),
      3 * (2 * a + 7 * b) + 6 * (7 * a + 6 * b)) = (a, b)
    simp only [Prod.mk.injEq]
    constructor
    · calc 2 * (2 * a + 7 * b) + 3 * (7 * a + 6 * b) = 25 * a + 32 * b := by ring
        _ = a := by
          rw [show (25 : ZMod 8) * a + 32 * b = (25 : ZMod 8) * a + (32 : ZMod 8) * b from by ring,
            h25, h32]
          ring
    · calc 3 * (2 * a + 7 * b) + 6 * (7 * a + 6 * b) = 48 * a + 57 * b := by ring
        _ = b := by
          rw [show (48 : ZMod 8) * a + 57 * b = (48 : ZMod 8) * a + (57 : ZMod 8) * b from by ring,
            h48, h57]
          ring
  map_add' p q := by ext <;> simp <;> ring

lemma qz_div16_add (A B : ℤ) :
    (((A : ℝ) / 16 : ℝ) : QZ) + (((B : ℝ) / 16 : ℝ) : QZ) = (((A + B : ℤ) : ℝ) / 16 : ℝ) := by
  rw [← AddCircle.coe_add]
  congr 1
  push_cast
  ring

/-- A square congruence: `u ≡ A (mod 8)` implies `u² ≡ A² (mod 16)`. -/
lemma sq_congr_mod_eight {u A : ℤ} (h : (8 : ℤ) ∣ (u - A)) : (16 : ℤ) ∣ (u ^ 2 - A ^ 2) := by
  obtain ⟨k, hk⟩ := h
  have h2 : (2 : ℤ) ∣ (u + A) := by
    refine ⟨A + 4 * k, ?_⟩
    linarith
  obtain ⟨j, hj⟩ := h2
  refine ⟨k * j, ?_⟩
  have hfac : u ^ 2 - A ^ 2 = (u - A) * (u + A) := by ring
  rw [hfac, hk, hj]
  ring

/-- `5(u² + v²)/16 = (a² + b²)/16` when `u ≡ 2a+3b`, `v ≡ 3a+6b (mod 8)`. -/
lemma additivity_two_form (a b : ZMod 8) :
    Cform 3 5 (2 * a + 3 * b) + Cform 3 5 (3 * a + 6 * b) = Cform 3 1 a + Cform 3 1 b := by
  have hC : ∀ (t : ℤ) (x : ZMod 8), Cform 3 t x = (((t * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / 16 : ℝ) := by
    intro t x
    rw [Cform]
    norm_num
  rw [hC, hC, hC, hC, qz_div16_add, qz_div16_add]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  apply (QZ.coe_div_two_pow_eq_iff (K := 4)).mpr
  set u : ℤ := ((2 * a + 3 * b : ZMod 8).val : ℤ) with hu_def
  set v : ℤ := ((3 * a + 6 * b : ZMod 8).val : ℤ) with hv_def
  set a₀ : ℤ := (a.val : ℤ) with ha₀
  set b₀ : ℤ := (b.val : ℤ) with hb₀
  have hu : ((u : ℤ) : ZMod 8) = 2 * a + 3 * b := by
    rw [hu_def]
    push_cast
    exact ZMod.natCast_zmod_val _
  have hv : ((v : ℤ) : ZMod 8) = 3 * a + 6 * b := by
    rw [hv_def]
    push_cast
    exact ZMod.natCast_zmod_val _
  have ha : ((a₀ : ℤ) : ZMod 8) = a := ZMod.natCast_zmod_val a
  have hb : ((b₀ : ℤ) : ZMod 8) = b := ZMod.natCast_zmod_val b
  have hdu : (8 : ℤ) ∣ (u - (2 * a₀ + 3 * b₀)) := by
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub (2 * a₀ + 3 * b₀) u 8).mp ?_
    push_cast
    rw [ha, hb]
    exact hu.symm
  have hdv : (8 : ℤ) ∣ (v - (3 * a₀ + 6 * b₀)) := by
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub (3 * a₀ + 6 * b₀) v 8).mp ?_
    push_cast
    rw [ha, hb]
    exact hv.symm
  have hsu := sq_congr_mod_eight hdu
  have hsv := sq_congr_mod_eight hdv
  have hdiv : (16 : ℤ) ∣ (5 * u ^ 2 + 5 * v ^ 2 - (a₀ ^ 2 + b₀ ^ 2)) := by
    have h1 : 5 * u ^ 2 + 5 * v ^ 2 - (a₀ ^ 2 + b₀ ^ 2)
        = 5 * (u ^ 2 - (2 * a₀ + 3 * b₀) ^ 2) + 5 * (v ^ 2 - (3 * a₀ + 6 * b₀) ^ 2)
          + 16 * (4 * a₀ ^ 2 + 15 * a₀ * b₀ + 14 * b₀ ^ 2) := by ring
    rw [h1]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hsu 5) (dvd_mul_of_dvd_right hsv 5))
      (dvd_mul_right 16 _)
  rw [show (2 ^ 4 : ℕ) = 16 by norm_num]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  obtain ⟨t, ht⟩ := hdiv
  refine ⟨-t, ?_⟩
  push_cast
  rw [show (16 : ℤ) * -t = -(16 * t) by ring, ← ht]
  ring

/-- **Paper A §7, obstruction 4 (additivity), 2-primary part**: `C_3(1)` and `C_3(5)` on `ℤ/8`
have isometric doubles (matrix `[[2,3],[3,6]]` mod 8), while
`σ_1(C_3(1)) = 1 ≠ 5 = σ_1(C_3(5))`. -/
theorem obstruction_additivity_two :
    Isometric (orth (Cform 3 1) (Cform 3 1)) (orth (Cform 3 5) (Cform 3 5)) ∧
    HasSigma 1 (Cform 3 1) 1 ∧ HasSigma 1 (Cform 3 5) 5 := by
  refine ⟨⟨matEquiv8, fun p => ?_⟩, ?_, ?_⟩
  · obtain ⟨a, b⟩ := p
    show Cform 3 5 (2 * a + 3 * b) + Cform 3 5 (3 * a + 6 * b) = Cform 3 1 a + Cform 3 1 b
    exact additivity_two_form a b
  · have h := hasSigma_Cform 3 1 1 (by decide : Odd (1 : ℤ)) (by decide : 1 ≤ 3)
      (by decide : 1 ≤ 1) (by decide : 1 < 3)
    have h' : ((1 + 4 * ((3 - 1 : ℕ) : ℤ) * (eps2 1 : ℤ) : ℤ) : ZMod 8) = 1 := by decide
    rwa [h'] at h
  · have h := hasSigma_Cform 3 1 5 (by decide : Odd (5 : ℤ)) (by decide : 1 ≤ 3)
      (by decide : 1 ≤ 1) (by decide : 1 < 3)
    have h' : ((5 + 4 * ((3 - 1 : ℕ) : ℤ) * (eps2 5 : ℤ) : ℤ) : ZMod 8) = 5 := by decide
    rwa [h'] at h

#print axioms PaperA.hasSigma_Cform
#print axioms PaperA.tau2pow_Cform_eq_zero'
#print axioms PaperA.hasSigma_Cform_gt
#print axioms PaperA.hasSigma_Eform
#print axioms PaperA.hasSigma_Eform_ge
#print axioms PaperA.hasSigma_Fform
#print axioms PaperA.hasSigma_Fform_ge
#print axioms PaperA.hasSigma_cyclicForm_even
#print axioms PaperA.hasSigma_cyclicForm_odd_p3
#print axioms PaperA.hasSigma_cyclicForm_odd_p1_pos
#print axioms PaperA.hasSigma_cyclicForm_odd_p1_neg
#print axioms PaperA.isometric_quotForm_Cform
#print axioms PaperA.isometric_E_quotForm
#print axioms PaperA.isometric_F_quotForm
#print axioms PaperA.isometric_cyclicForm_quotForm
#print axioms PaperA.hasSigma_of_hasPhase_quotForm
#print axioms PaperA.hasSigma_of_torsion_top
#print axioms PaperA.obstruction_infinite_values
#print axioms PaperA.obstruction_additivity_odd
#print axioms PaperA.obstruction_additivity_two
#print axioms PaperA.obstruction_anti_isometry_F2
#print axioms PaperA.no_anti_isometry_integer_signature
#print axioms PaperA.hasPhase_Cform
#print axioms PaperA.hasPhase_Eform
#print axioms PaperA.hasPhase_Fform


end PaperA

namespace PaperA

open scoped BigOperators

/-! ## Auxiliary lemmas for the order-16 minimality of obstruction 3 -/

section Aux

/-- `cexp` of a finite sum is the product of the exponentials. -/
lemma cexp_sum {ι : Type*} (s : Finset ι) (f : ι → QZ) :
    cexp (∑ i ∈ s, f i) = ∏ i ∈ s, cexp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cexp_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, cexp_add, ih]

/-- `ζ₈` has unit modulus. -/
lemma norm_zeta8_one : ‖zeta8‖ = 1 := by
  have hz : zeta8 = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := by
    rw [zeta8]
    congr 1
    push_cast
    ring
  rw [hz]
  exact Complex.norm_exp_ofReal_mul_I (Real.pi / 4)

lemma norm_zeta8_pow_one (n : ℕ) : ‖zeta8 ^ n‖ = 1 := by
  rw [norm_pow, norm_zeta8_one, one_pow]

/-- The value of an odd integer in `ZMod 8` is odd (cf. `PaperA_Core`). -/
lemma zmod8_val_odd_of_odd' (E : ℤ) (h : Odd E) : ((E : ZMod 8).val) % 2 = 1 := by
  have hv := ZMod.val_intCast (n := 8) E
  have hnn : 0 ≤ E % 8 := Int.emod_nonneg E (by norm_num)
  have hlt : E % 8 < 8 := Int.emod_lt_of_pos E (by norm_num)
  obtain ⟨k, hk⟩ := h
  have hdiv := Int.emod_add_mul_ediv E 8
  have hodd : E % 8 = 1 ∨ E % 8 = 3 ∨ E % 8 = 5 ∨ E % 8 = 7 := by omega
  rcases hodd with h' | h' | h' | h' <;> omega

/-- Uniqueness of the `σ_k` value. -/
lemma hasSigma_unique {A : Type*} [AddCommGroup A] [Fintype A] {k : ℕ} {q : A → QZ}
    {c c' : ZMod 8} (h : HasSigma k q c) (h' : HasSigma k q c') : c = c' := by
  obtain ⟨ρ, hρ, hτ⟩ := h
  obtain ⟨ρ', hρ', hτ'⟩ := h'
  have hnorm : ρ = ρ' := by
    have h1 : ‖tau2pow k q‖ = ρ := by
      rw [hτ, norm_mul, norm_zeta8_pow_one, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hρ.le]
    have h2 : ‖tau2pow k q‖ = ρ' := by
      rw [hτ', norm_mul, norm_zeta8_pow_one, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hρ'.le]
    rw [← h1, h2]
  have hζ : zeta8 ^ c.val = zeta8 ^ c'.val := by
    have heq : (ρ : ℂ) * zeta8 ^ c.val = (ρ : ℂ) * zeta8 ^ c'.val := by
      rw [← hτ, hnorm, ← hτ']
    exact mul_left_cancel₀ (by exact_mod_cast hρ.ne') heq
  have hv := zeta8_pow_inj (ZMod.val_lt c) (ZMod.val_lt c') hζ
  exact ZMod.val_injective 8 hv

/-- `τ_{2^k}` is invariant under an additive equivalence preserving the form. -/
lemma tau2pow_congr {A B : Type*} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B]
    (e : A ≃+ B) {q : A → QZ} {q' : B → QZ} (h : ∀ x, q' (e x) = q x) (k : ℕ) :
    tau2pow k q' = tau2pow k q := by
  unfold tau2pow
  rw [← Equiv.sum_comp e.toEquiv (fun b => cexp ((2 ^ k : ℕ) • q' b))]
  exact Finset.sum_congr rfl (fun a _ => by
    show cexp ((2 ^ k : ℕ) • q' (e a)) = cexp ((2 ^ k : ℕ) • q a)
    rw [h a])

/-- `HasSigma` is invariant under isometries. -/
lemma hasSigma_congr {A B : Type*} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B]
    (e : A ≃+ B) {q : A → QZ} {q' : B → QZ} (h : ∀ x, q' (e x) = q x) {k : ℕ} {c : ZMod 8}
    (hc : HasSigma k q c) : HasSigma k q' c := by
  obtain ⟨ρ, hρ, hτ⟩ := hc
  exact ⟨ρ, hρ, by rw [tau2pow_congr e h k, hτ]⟩

/-- Additivity of `σ_k` over orthogonal sums of two forms. -/
lemma hasSigma_orth {A B : Type*} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B]
    {k : ℕ} {q₁ : A → QZ} {q₂ : B → QZ} {c₁ c₂ : ZMod 8}
    (h₁ : HasSigma k q₁ c₁) (h₂ : HasSigma k q₂ c₂) :
    HasSigma k (orth q₁ q₂) (c₁ + c₂) := by
  obtain ⟨ρ₁, hρ₁, hτ₁⟩ := h₁
  obtain ⟨ρ₂, hρ₂, hτ₂⟩ := h₂
  refine ⟨ρ₁ * ρ₂, mul_pos hρ₁ hρ₂, ?_⟩
  rw [tau2pow_orth, hτ₁, hτ₂]
  have hζ : zeta8 ^ c₁.val * zeta8 ^ c₂.val = zeta8 ^ (c₁ + c₂).val := by
    rw [← pow_add, ZMod.val_add c₁ c₂, zeta8_pow_mod]
  calc (ρ₁ : ℂ) * zeta8 ^ c₁.val * ((ρ₂ : ℂ) * zeta8 ^ c₂.val)
      = ((ρ₁ * ρ₂ : ℝ) : ℂ) * (zeta8 ^ c₁.val * zeta8 ^ c₂.val) := by
        push_cast; ring
    _ = ((ρ₁ * ρ₂ : ℝ) : ℂ) * zeta8 ^ (c₁ + c₂).val := by rw [hζ]

/-- Orthogonal sum of a family of quadratic forms indexed by a finite type. -/
noncomputable def finOrth {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
    (q : ∀ i, G i → QZ) : (∀ i, G i) → QZ :=
  fun x => ∑ i, q i (x i)

@[simp] lemma finOrth_apply {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] (q : ∀ i, G i → QZ) (x : ∀ i, G i) :
    finOrth q x = ∑ i, q i (x i) := rfl

lemma cexp_nsmul_sum {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
    (k : ℕ) (q : ∀ i, G i → QZ) (x : ∀ i, G i) :
    cexp ((2 ^ k : ℕ) • (∑ i, q i (x i))) = ∏ i, cexp ((2 ^ k : ℕ) • q i (x i)) := by
  rw [Finset.smul_sum]
  exact cexp_sum Finset.univ (fun i => (2 ^ k : ℕ) • q i (x i))

/-- Multiplicativity of the higher Gauss sum over a finite orthogonal sum. -/
lemma tau2pow_finOrth {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] (k : ℕ) (q : ∀ i, G i → QZ) :
    tau2pow k (finOrth q) = ∏ i, tau2pow k (q i) := by
  unfold tau2pow finOrth
  rw [Fintype.prod_sum (κ := G) (f := fun i x => cexp ((2 ^ k : ℕ) • q i x))]
  exact Finset.sum_congr rfl (fun x _ => cexp_nsmul_sum k q x)

lemma zeta8_pow_sum_val {ι : Type*} (s : Finset ι) (c : ι → ZMod 8) :
    ∏ i ∈ s, zeta8 ^ (c i).val = zeta8 ^ (∑ i ∈ s, c i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← pow_add, ZMod.val_add,
        zeta8_pow_mod]

/-- Additivity of `σ_k` over a finite orthogonal sum. -/
lemma hasSigma_finOrth {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] {k : ℕ} {q : ∀ i, G i → QZ}
    {c : ι → ZMod 8}
    (h : ∀ i, HasSigma k (q i) (c i)) :
    HasSigma k (finOrth q) (∑ i, c i) := by
  choose ρ hρ hτ using h
  refine ⟨∏ i, ρ i, Finset.prod_pos (fun i _ => hρ i), ?_⟩
  rw [tau2pow_finOrth]
  simp only [hτ]
  rw [Finset.prod_mul_distrib, zeta8_pow_sum_val]
  congr 1
  exact (map_prod Complex.ofRealHom ρ Finset.univ).symm

end Aux

/-! ## Block weights and the block `σ_k` dichotomy -/

namespace Block2

/-- The `2`-adic weight of a block: `|b.group| = 2 ^ b.weight`. -/
def weight : Block2 → ℕ
  | C r _ => r
  | E r => 2 * r
  | F r => 2 * r

lemma card_group_eq (b : Block2) : Fintype.card b.group = 2 ^ b.weight := by
  cases b with
  | C r t =>
      show Fintype.card (ZMod (2 ^ r)) = 2 ^ r
      rw [ZMod.card]
  | E r =>
      show Fintype.card (ZMod (2 ^ r) × ZMod (2 ^ r)) = 2 ^ (2 * r)
      rw [Fintype.card_prod, ZMod.card, ← pow_add]
      congr 1
      ring
  | F r =>
      show Fintype.card (ZMod (2 ^ r) × ZMod (2 ^ r)) = 2 ^ (2 * r)
      rw [Fintype.card_prod, ZMod.card, ← pow_add]
      congr 1
      ring

end Block2

/-- For a valid block of weight at most `3` and `k ≥ 1`, either `τ_{2^k}` vanishes
(the value `σ_k = ∞`), or `σ_k` is `0`, or `σ_k` is odd and the block is a
`C_r(t)` with `k < r`. -/
lemma block_sigma_dichotomy {b : Block2} (hb : b.Valid) (hw : b.weight ≤ 3) {k : ℕ}
    (hk : 1 ≤ k) :
    tau2pow k b.form = 0 ∨
      ∃ c : ZMod 8, HasSigma k b.form c ∧
        (c = 0 ∨ (c.val % 2 = 1 ∧ ∃ r t, b = Block2.C r t ∧ k < r)) := by
  cases b with
  | C r t =>
      obtain ⟨hr, ht⟩ := hb
      by_cases hkr : k < r
      · refine Or.inr ⟨((t + 4 * ((r - k : ℕ) : ℤ) * (eps2 t : ℤ) : ℤ) : ZMod 8),
          hasSigma_Cform r k t ht (by omega) hk hkr, Or.inr ⟨?_, ⟨r, t, rfl, hkr⟩⟩⟩
        apply zmod8_val_odd_of_odd'
        obtain ⟨a, ha⟩ := ht
        exact ⟨a + 2 * ((r - k : ℕ) : ℤ) * (eps2 t : ℤ), by rw [ha]; ring⟩
      · by_cases hkr' : k = r
        · refine Or.inl ?_
          rw [hkr']
          exact tau2pow_Cform_eq_zero' r hr t ht
        · exact Or.inr ⟨0, hasSigma_Cform_gt r k t hr (by omega), Or.inl rfl⟩
  | E r =>
      have hb' : 0 < r := by simpa [Block2.Valid] using hb
      have hw' : 2 * r ≤ 3 := by simpa [Block2.weight] using hw
      exact Or.inr ⟨0, hasSigma_Eform_ge r k (by omega) (by omega), Or.inl rfl⟩
  | F r =>
      have hb' : 0 < r := by simpa [Block2.Valid] using hb
      have hw' : 2 * r ≤ 3 := by simpa [Block2.weight] using hw
      exact Or.inr ⟨0, hasSigma_Fform_ge r k (by omega) (by omega), Or.inl rfl⟩

/-! ## The 2-primary minimality theorem -/

/-- **Paper A §7, obstruction 3 minimality (2-primary form)**: a `2`-primary finite
metric group of order `< 16` has no `σ_k = 4` for `k ≥ 1`; indeed any finite `σ_k`
is either `0` or odd. -/
theorem two_primary_sigma_odd_or_zero_of_card_lt_sixteen
    {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : ∀ x : A, ∃ n : ℕ, 2 ^ n • x = 0)
    (q : A → QZ) (hq : IsFiniteMetricGroup q) (hcard : Fintype.card A < 16)
    {k : ℕ} (hk : 1 ≤ k) {c : ZMod 8} (hc : HasSigma k q c) :
    c = 0 ∨ c.val % 2 = 1 := by
  obtain ⟨r, b, e, hbvalid, hqform⟩ := exists_wallDurfee_decomposition hA q hq
  -- the total weight of the decomposition is at most `3`
  have hwsum : ∑ i, (b i).weight ≤ 3 := by
    have hcardA : Fintype.card A = 2 ^ (∑ i, (b i).weight) := by
      rw [Fintype.card_congr e.toEquiv, Fintype.card_pi]
      simp only [Block2.card_group_eq]
      exact Finset.prod_pow_eq_pow_sum Finset.univ (fun i => (b i).weight) 2
    rw [hcardA] at hcard
    by_contra hle
    push Not at hle
    have hge : 2 ^ 4 ≤ 2 ^ (∑ i, (b i).weight) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- transfer `HasSigma` to the block product
  let q' : (∀ i : Fin r, (b i).group) → QZ := finOrth (fun i => (b i).form)
  have hq' : ∀ x : A, q' (e x) = q x := by
    intro x
    change finOrth (fun i => (b i).form) (e x) = q x
    rw [finOrth_apply]
    exact (hqform x).symm
  have hc' : HasSigma k q' c := hasSigma_congr e hq' hc
  have hne : tau2pow k q' ≠ 0 := hc'.tau2pow_ne_zero
  change tau2pow k (finOrth (fun i : Fin r => (b i).form)) ≠ 0 at hne
  rw [tau2pow_finOrth] at hne
  have hfactor : ∀ i : Fin r, tau2pow k ((b i).form) ≠ 0 :=
    fun i => (Finset.prod_ne_zero_iff.mp hne) i (Finset.mem_univ i)
  -- each block is either zero-valued or odd-valued
  have hblock : ∀ i : Fin r, ∃ c : ZMod 8, HasSigma k ((b i).form) c ∧
      (c = 0 ∨ (c.val % 2 = 1 ∧ ∃ r' t, b i = Block2.C r' t ∧ k < r')) := by
    intro i
    have hwi : (b i).weight ≤ 3 := by
      have hle : (b i).weight ≤ ∑ j, (b j).weight :=
        Finset.single_le_sum (f := fun j => (b j).weight) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega
    rcases block_sigma_dichotomy (hbvalid i) hwi hk with h0 | h
    · exact absurd h0 (hfactor i)
    · exact h
  choose d hd_i hd_prop using hblock
  have hsum_sigma : HasSigma k q' (∑ i, d i) := hasSigma_finOrth hd_i
  have hqsum : HasSigma k q (∑ i, d i) :=
    hasSigma_congr e.symm (fun y => by simpa using (hq' (e.symm y)).symm) hsum_sigma
  have hc_eq : c = ∑ i, d i := hasSigma_unique hc hqsum
  rw [hc_eq]
  by_cases hall : ∀ i, d i = 0
  · exact Or.inl (Finset.sum_eq_zero (fun i _ => hall i))
  · right
    push Not at hall
    obtain ⟨j, hj⟩ := hall
    have hjodd : (d j).val % 2 = 1 := by
      rcases hd_prop j with h0 | ⟨h1, _⟩
      · exact absurd h0 hj
      · exact h1
    have hothers : ∀ i, i ≠ j → d i = 0 := by
      intro i hij
      by_contra hne0
      rcases hd_prop i with h0 | ⟨_, r₀, t₀, hbi, hki⟩
      · exact hne0 h0
      rcases hd_prop j with hj0 | ⟨_, r₁, t₁, hbj, hkj⟩
      · exact hj hj0
      have hwi : (b i).weight = r₀ := by rw [hbi]; rfl
      have hwj : (b j).weight = r₁ := by rw [hbj]; rfl
      have hle : (b i).weight + (b j).weight ≤ ∑ x, (b x).weight := by
        have hsub : ({i, j} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun x _ _ => Nat.zero_le ((b x).weight))
        rwa [Finset.sum_pair hij] at hle
      omega
    have hsumj : (∑ i, d i) = d j := by
      rw [Finset.sum_eq_single j]
      · intro i _ hij
        exact hothers i hij
      · intro hjnotin
        exact absurd (Finset.mem_univ j) hjnotin
    rw [hsumj]
    exact hjodd

/-- **Paper A §7, obstruction 3 minimality (2-primary)**: no `2`-primary finite
metric group of order `< 16` has `σ_k = 4` (`k ≥ 1`). -/
theorem no_two_primary_sigma_eq_four_of_card_lt_sixteen
    {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : ∀ x : A, ∃ n : ℕ, 2 ^ n • x = 0)
    (q : A → QZ) (hq : IsFiniteMetricGroup q) (hcard : Fintype.card A < 16)
    {k : ℕ} (hk : 1 ≤ k) {c : ZMod 8} (hc : HasSigma k q c) : c ≠ 4 := by
  intro hc4
  rcases two_primary_sigma_odd_or_zero_of_card_lt_sixteen hA q hq hcard hk hc with h0 | hodd
  · rw [hc4] at h0
    exact absurd h0 (by decide)
  · rw [hc4] at hodd
    exact absurd hodd (by decide)

/-- The paper's obstruction-3 minimality statement, for **real** `2`-primary forms:
no real `2`-primary finite metric group of order `< 16` has `σ_k = 4` (`k ≥ 1`). -/
theorem order16_minimal_two_primary
    {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : ∀ x : A, ∃ n : ℕ, 2 ^ n • x = 0)
    (q : A → QZ) (hq : IsFiniteMetricGroup q) (hcard : Fintype.card A < 16)
    (_hreal : AntiIsometric q) {k : ℕ} (hk : 1 ≤ k) : ¬ HasSigma k q 4 :=
  fun h4 => no_two_primary_sigma_eq_four_of_card_lt_sixteen hA q hq hcard hk h4 rfl

/-- `F_2 = ((ℤ/4)², (x²+xy+y²)/4)` is a real finite metric group of order `16`
with `σ_1(F_2) = 4`. -/
theorem F2_order16_witness :
    IsFiniteMetricGroup (Block2.form (.F 2)) ∧
      Fintype.card (Block2.F 2).group = 16 ∧
      AntiIsometric (Block2.form (.F 2)) ∧ HasSigma 1 (Block2.form (.F 2)) 4 := by
  refine ⟨isFiniteMetricGroup_F_block 2 (by norm_num), ?_, obstruction_anti_isometry_F2⟩
  rw [Block2.card_group_eq]
  norm_num [Block2.weight]

/-! ## The unrestricted (all finite metric groups) statement fails at order 5 -/

/-- Multiplication by `2` on `ℤ/5`. -/
def zmod5Mul2Hom : ZMod 5 →+ ZMod 5 where
  toFun x := 2 * x
  map_zero' := by ring
  map_add' := by intros; ring

/-- Multiplication by `3` on `ℤ/5` (inverse of multiplication by `2`). -/
def zmod5Mul3Hom : ZMod 5 →+ ZMod 5 where
  toFun x := 3 * x
  map_zero' := by ring
  map_add' := by intros; ring

/-- The additive automorphism `x ↦ 2x` of `ℤ/5`. -/
noncomputable def zmod5Mul2Equiv : ZMod 5 ≃+ ZMod 5 where
  toFun := zmod5Mul2Hom
  invFun := zmod5Mul3Hom
  left_inv x := by
    show 3 * (2 * x) = x
    have h : (3 * 2 : ZMod 5) = 1 := by decide
    rw [← mul_assoc, h, one_mul]
  right_inv x := by
    show 2 * (3 * x) = x
    have h : (2 * 3 : ZMod 5) = 1 := by decide
    rw [← mul_assoc, h, one_mul]
  map_add' := zmod5Mul2Hom.map_add

/-- `x ↦ 2x` is an anti-isometry of `O(5,1,1)` because `2² ≡ -1 (mod 5)`. -/
lemma cyclicForm_5_1_1_anti (x : ZMod 5) :
    cyclicForm 5 1 1 (zmod5Mul2Equiv x) = - cyclicForm 5 1 1 x := by
  have hval : (((zmod5Mul2Equiv x).val : ℕ) : ZMod 5) = 2 * x := by
    show ((((2 * x : ZMod 5)).val : ℕ) : ZMod 5) = 2 * x
    rw [ZMod.natCast_zmod_val]
  have hxv : ((x.val : ℕ) : ZMod 5) = x := ZMod.natCast_zmod_val x
  have hmain : cyclicForm 5 1 1 (zmod5Mul2Equiv x)
      = ((((-(1 * (x.val : ℤ) ^ 2) : ℤ) : ℝ) / ((5 : ℝ) ^ 1)) : QZ) := by
    unfold cyclicForm
    apply (QZ.coe_div_pow_eq_iff (p := 5) (K := 1) (by decide)).mpr
    push_cast
    rw [hval, hxv]
    have h4 : (4 : ZMod 5) = -1 := by decide
    simp only [one_mul]
    calc (2 * x) ^ 2 = 4 * x ^ 2 := by ring
      _ = (-1) * x ^ 2 := by rw [h4]
      _ = -(x ^ 2) := by ring
  have hneg : ((((-(1 * (x.val : ℤ) ^ 2) : ℤ) : ℝ) / ((5 : ℝ) ^ 1)) : QZ)
      = - cyclicForm 5 1 1 x := by
    unfold cyclicForm
    rw [← AddCircle.coe_neg]
    congr 1
    push_cast
    ring
  rw [hmain, hneg]

/-- Small arithmetic facts for the order-`5` counterexample. -/
lemma five_prime : Nat.Prime 5 := by decide

lemma five_ne_two : (5 : ℕ) ≠ 2 := by decide

lemma five_not_dvd_one : ¬ (5 : ℤ) ∣ (1 : ℤ) := by decide

lemma one_ne_zero_zmod5 : ((1 : ℤ) : ZMod 5) ≠ 0 := by decide

lemma five_mod_four : (5 : ℕ) % 4 = 1 := by decide

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨five_prime⟩

lemma legendreSym_five_two : legendreSym 5 ((1 : ℤ) * 2 ^ 1) = -1 := by decide

/-- **Counterexample to the unrestricted minimality claim**: `O(5,1,1)` on `ℤ/5`
is a real finite metric group of order `5` with `σ_1 = 4`. -/
theorem counterexample_order5 :
    IsFiniteMetricGroup (cyclicForm 5 1 1) ∧ Fintype.card (ZMod 5) = 5 ∧
      AntiIsometric (cyclicForm 5 1 1) ∧ HasSigma 1 (cyclicForm 5 1 1) 4 := by
  haveI : Fact (Nat.Prime 5) := ⟨five_prime⟩
  haveI : NeZero 5 := ⟨by norm_num⟩
  haveI : NeZero (5 ^ 1) := ⟨by norm_num⟩
  have hq : IsFiniteMetricGroup (cyclicForm 5 1 1) :=
    ⟨isQuadraticForm_cyclicForm 5 1 five_prime 1,
      isNonDegenerate_cyclicForm 5 1 five_prime five_ne_two 1 five_not_dvd_one (by norm_num)⟩
  refine ⟨hq, ZMod.card 5, ⟨zmod5Mul2Equiv, cyclicForm_5_1_1_anti⟩, ?_⟩
  · have h := hasSigma_cyclicForm_odd_p1_neg 5 0 1 five_ne_two (1 : ℤ)
      one_ne_zero_zmod5 five_mod_four legendreSym_five_two
    simpa using h

/-- The literal (unrestricted) reading of "order 16 is minimal for this finite-value
obstruction" is false: there is a real finite metric group of order `5 < 16` with
`σ_1 = 4`. -/
theorem order16_not_minimal_unrestricted :
    ¬ (∀ {A : Type} [AddCommGroup A] [Fintype A] (q : A → QZ),
        IsFiniteMetricGroup q → Fintype.card A < 16 → AntiIsometric q →
          ¬ HasSigma 1 q 4) := by
  intro h
  obtain ⟨hq, hcard, hanti, hsig⟩ := counterexample_order5
  have hlt : Fintype.card (ZMod (5 ^ 1)) < 16 := by
    have hc : Fintype.card (ZMod (5 ^ 1)) = 5 ^ 1 := ZMod.card _
    rw [hc]
    norm_num
  exact h (cyclicForm 5 1 1) hq hlt hanti hsig

/-! ## Axiom checks -/

#print axioms PaperA.two_primary_sigma_odd_or_zero_of_card_lt_sixteen
#print axioms PaperA.no_two_primary_sigma_eq_four_of_card_lt_sixteen
#print axioms PaperA.order16_minimal_two_primary
#print axioms PaperA.F2_order16_witness
#print axioms PaperA.counterexample_order5
#print axioms PaperA.order16_not_minimal_unrestricted

end PaperA
