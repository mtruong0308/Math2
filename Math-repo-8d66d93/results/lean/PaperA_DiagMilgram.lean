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

set_option maxHeartbeats 1000000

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

open scoped BigOperators

/-! ## Auxiliary lemmas on `QZ = ℝ/ℤ` -/

lemma QZ.coe_eq_iff' (a b : ℝ) : ((a : QZ) = (b : QZ)) ↔ ∃ m : ℤ, (m : ℝ) = a - b := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp

lemma QZ.coe_div_eq_iff' {a b : ℤ} {n : ℕ} (hn : n ≠ 0) :
    (((a : ℝ) / (n : ℝ) : ℝ) : QZ) = (((b : ℝ) / (n : ℝ) : ℝ) : QZ) ↔
      (a : ZMod n) = (b : ZMod n) := by
  rw [QZ.coe_eq_iff']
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

lemma cexp_div_eq_exp {N : ℕ} [NeZero N] (k : ℤ) :
    cexp (((k : ℝ) / (N : ℝ) : ℝ) : QZ) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) := by
  rw [cexp, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1
  push_cast
  field_simp

lemma cexp_div_eq_exp_nat {N : ℕ} [NeZero N] (k : ℕ) :
    cexp (((k : ℝ) / (N : ℝ) : ℝ) : QZ) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) := by
  have h := cexp_div_eq_exp (N := N) (k := (k : ℤ))
  push_cast at h ⊢
  exact h

/-! ## The rank-one form `x ↦ ε x² / (2N)` on `ℤ/N` -/

/-- `rankOneForm N ε (x) = ε x² / (2N)` on `ℤ/N`. -/
noncomputable def rankOneForm (N : ℕ) [NeZero N] (ε : ℤ) (x : ZMod N) : QZ :=
  (((ε * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / (2 * (N : ℝ)) : QZ)

@[simp] lemma rankOneForm_zero (N : ℕ) [NeZero N] (ε : ℤ) : rankOneForm N ε 0 = 0 := by
  simp [rankOneForm]

lemma sum_zmod_eq_sum_range (N : ℕ) [NeZero N] (f : ZMod N → ℂ) :
    ∑ x : ZMod N, f x = ∑ b ∈ Finset.range N, f (b : ZMod N) := by
  refine Finset.sum_nbij (fun x : ZMod N => x.val) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro x _ y _ h
    exact ZMod.val_injective N h
  · intro b hb
    refine ⟨(b : ZMod N), Finset.mem_univ _, ?_⟩
    change ((b : ZMod N).val) = b
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hb)]
  · intro x _
    rw [ZMod.natCast_zmod_val]

lemma sum_range_exp_div_eq (c : ℕ) (hc : 0 < c) (k : ℕ) :
    ∑ q ∈ Finset.range c,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (q : ℂ) / (c : ℂ))
      = if c ∣ k then (c : ℂ) else 0 := by
  haveI : NeZero c := ⟨Nat.pos_iff_ne_zero.mp hc⟩
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (c : ℂ))
  have hterm : ∀ q : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (q : ℂ) / (c : ℂ)) = z ^ q := by
    intro q
    unfold z
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hc)
  by_cases hdvd : c ∣ k
  · obtain ⟨m, hm⟩ := hdvd
    have hz1 : z = 1 := by
      unfold z
      rw [Complex.exp_eq_one_iff]
      refine ⟨(m : ℤ), ?_⟩
      rw [hm]
      push_cast
      field_simp
    rw [if_pos (show c ∣ k from ⟨m, hm⟩), hz1]
    simp
  · rw [if_neg hdvd]
    have hz1 : z ≠ 1 := by
      intro hz
      have hq1 : ((((k : ℝ) / (c : ℝ) : ℝ)) : QZ) = 0 := by
        refine (cexp_eq_one_iff _).mp ?_
        rw [cexp_div_eq_exp_nat]
        exact hz
      have hq1' : ((((k : ℝ) / (c : ℝ) : ℝ)) : QZ) = ((0 : ℝ) : QZ) := by
        simpa using hq1
      rw [QZ.coe_eq_iff'] at hq1'
      obtain ⟨m, hm⟩ := hq1'
      have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hc)
      have hk : (k : ℝ) = (m : ℝ) * (c : ℝ) := by
        rw [sub_zero] at hm
        field_simp [hcR] at hm
        linarith
      apply hdvd
      have hkZ : (k : ℤ) = (m : ℤ) * (c : ℤ) := by exact_mod_cast hk
      have hc_dvd : (c : ℤ) ∣ (k : ℤ) := by
        refine ⟨m, ?_⟩
        rw [hkZ, mul_comm]
      exact_mod_cast hc_dvd
    rw [geom_sum_eq hz1 c]
    have hzc : z ^ c = 1 := by
      unfold z
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨(k : ℤ), ?_⟩
      push_cast
      field_simp
    rw [hzc, sub_self, zero_div]

lemma sum_range_mul_split_gen (a b : ℕ) (f : ℕ → ℂ) :
    ∑ x ∈ Finset.range (a * b), f x =
      ∑ r ∈ Finset.range a, ∑ k ∈ Finset.range b, f (a * k + r) := by
  by_cases ha : a = 0
  · subst ha
    simp
  · have hapos : 0 < a := Nat.pos_of_ne_zero ha
    have hprod : (∑ p ∈ (Finset.range a).product (Finset.range b), f (a * p.2 + p.1))
        = ∑ r ∈ Finset.range a, ∑ k ∈ Finset.range b, f (a * k + r) := by
      simpa using (Finset.sum_product (s := Finset.range a) (t := Finset.range b)
        (f := fun p : ℕ × ℕ => f (a * p.2 + p.1)))
    rw [← hprod]
    refine Finset.sum_nbij (fun x : ℕ => (x % a, x / a)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_range] at hx
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt x hapos),
          Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hx))⟩
    · intro x1 hx1 x2 hx2 heq
      have h1 : x1 % a = x2 % a := congrArg Prod.fst heq
      have h2 : x1 / a = x2 / a := congrArg Prod.snd heq
      calc x1 = a * (x1 / a) + x1 % a := (Nat.div_add_mod x1 a).symm
        _ = a * (x2 / a) + x2 % a := by rw [h1, h2]
        _ = x2 := Nat.div_add_mod x2 a
    · intro p hp
      obtain ⟨hr, hk⟩ := Finset.mem_product.mp hp
      rw [Finset.mem_range] at hr hk
      refine ⟨a * p.2 + p.1, Finset.mem_range.mpr ?_, ?_⟩
      · have hle : p.2 + 1 ≤ b := by omega
        have := Nat.mul_le_mul_left a hle
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
      · apply Prod.ext
        · dsimp only
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        · dsimp only
          rw [Nat.mul_add_div hapos, Nat.div_eq_of_lt hr, add_zero]
    · intro x hx
      rw [Finset.mem_range] at hx
      rw [Nat.div_add_mod x a]

lemma gaussSum_rankOneForm_eq_sum_range (N : ℕ) [NeZero N] (ε : ℤ) :
    gaussSum (rankOneForm N ε) =
      ∑ b ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I * (ε : ℂ) * ((((b : ZMod N).val : ℤ) : ℂ)) ^ 2
          / ((2 * N : ℕ) : ℂ)) := by
  haveI h2N : NeZero (2 * N) := ⟨mul_ne_zero (by norm_num) (NeZero.ne N)⟩
  rw [gaussSum, sum_zmod_eq_sum_range N (fun x : ZMod N => cexp (rankOneForm N ε x))]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : rankOneForm N ε (b : ZMod N) =
      ((((ε * (((b : ZMod N).val : ℤ)) ^ 2 : ℤ) : ℝ) / ((2 * N : ℕ) : ℝ)) : QZ) := by
    unfold rankOneForm
    congr 1
    push_cast
    ring
  rw [h1, cexp_div_eq_exp]
  congr 1
  push_cast
  ring

lemma rankOneForm_val_eq (N : ℕ) [NeZero N] {b : ℕ} (hb : b < N) :
    ((((b : ZMod N).val : ℤ)) : ℂ) = (b : ℂ) := by
  rw [ZMod.val_natCast]
  have h : b % N = b := Nat.mod_eq_of_lt hb
  rw [h]
  push_cast
  ring

lemma one_add_I_div_sqrt_two : (1 + Complex.I) / (Real.sqrt 2 : ℂ) = zeta8 := by
  have hz : zeta8 = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [zeta8]
    congr 1
    push_cast
    ring
  rw [hz, Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hroot : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro h
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 0 := by rw [h, zero_mul]
    rw [hroot] at h2
    norm_num at h2
  have hhalf : ((Real.sqrt 2 / 2 : ℝ) : ℂ) = (Real.sqrt 2 : ℂ) / 2 := by
    push_cast
    ring
  rw [hhalf]
  field_simp [hsq2]
  ring_nf
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by rw [sq, hroot]
  rw [hsq]
  ring

lemma gaussSum_rankOne_two_sq (c : ℕ) (hc : Odd c) (hcpos : 0 < c)
    [NeZero (2 * c ^ 2)] :
    gaussSum (rankOneForm (2 * c ^ 2) 1) = (c : ℂ) * (1 + Complex.I) := by
  have hcne : c ≠ 0 := Nat.pos_iff_ne_zero.mp hcpos
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hcne
  rw [gaussSum_rankOneForm_eq_sum_range]
  trans ∑ b ∈ Finset.range (2 * c ^ 2),
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) ^ 2 / ((4 * c ^ 2 : ℕ) : ℂ))
  · refine Finset.sum_congr rfl fun b hb => ?_
    rw [rankOneForm_val_eq _ (Finset.mem_range.mp hb)]
    congr 1
    push_cast
    ring
  rw [show 2 * c ^ 2 = (2 * c) * c by ring]
  rw [sum_range_mul_split_gen (2 * c) c]
  let E : ℕ → ℂ := fun r =>
    Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) ^ 2 / ((4 * c ^ 2 : ℕ) : ℂ))
  have hfac : ∀ r ∈ Finset.range (2 * c),
      ∑ k ∈ Finset.range c,
        Complex.exp (2 * Real.pi * Complex.I * ((2 * c * k + r : ℕ) : ℂ) ^ 2
          / ((4 * c ^ 2 : ℕ) : ℂ))
      = E r * (if c ∣ r then (c : ℂ) else 0) := by
    intro r _
    have hstep : ∀ k : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * ((2 * c * k + r : ℕ) : ℂ) ^ 2
          / ((4 * c ^ 2 : ℕ) : ℂ))
        = E r * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (c : ℂ)) := by
      intro k
      dsimp [E]
      rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨(k : ℤ) ^ 2, ?_⟩
      push_cast
      field_simp [hcC]
      ring
    simp_rw [hstep]
    rw [← Finset.mul_sum, sum_range_exp_div_eq c hcpos r]
  rw [Finset.sum_congr rfl hfac]
  have hE0 : E 0 = 1 := by
    dsimp [E]
    simp
  have hEc : E c = Complex.I := by
    dsimp [E]
    have harg : 2 * Real.pi * Complex.I * (c : ℂ) ^ 2 / ((4 * c ^ 2 : ℕ) : ℂ)
        = (Real.pi / 2 : ℂ) * Complex.I := by
      push_cast
      field_simp [hcC]
      ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
  have hnot1 : ∀ r : ℕ, 0 < r → r < c → ¬ c ∣ r := by
    intro r hr0 hrc hd
    exact (Nat.not_le_of_lt hrc) (Nat.le_of_dvd hr0 hd)
  have hnot2 : ∀ r : ℕ, 0 < r → r < c → ¬ c ∣ c + r := by
    intro r hr0 hrc hd
    obtain ⟨t, ht⟩ := hd
    have ht1 : 1 ≤ t := by
      by_contra h
      have ht0 : t = 0 := by omega
      rw [ht0, mul_zero] at ht
      omega
    have hdr : c ∣ r := by
      refine ⟨t - 1, ?_⟩
      have hct : c * t = c + r := ht.symm
      have hsub : c * (t - 1) = c * t - c := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      rw [hsub, hct]
      omega
    exact (Nat.not_le_of_lt hrc) (Nat.le_of_dvd hr0 hdr)
  rw [show 2 * c = c + c by ring, Finset.sum_range_add]
  have h1 : ∑ r ∈ Finset.range c, E r * (if c ∣ r then (c : ℂ) else 0) = (c : ℂ) := by
    rw [Finset.sum_eq_single 0]
    · simp [hE0]
    · intro r hr hne
      have hrpos : 0 < r := Nat.pos_of_ne_zero hne
      have hlt : r < c := Finset.mem_range.mp hr
      simp [hnot1 r hrpos hlt]
    · intro h
      exact absurd (Finset.mem_range.mpr hcpos) h
  have h2 : ∑ r ∈ Finset.range c,
        E (c + r) * (if c ∣ c + r then (c : ℂ) else 0) = (c : ℂ) * Complex.I := by
    rw [Finset.sum_eq_single 0]
    · simp [hEc]
      ring
    · intro r hr hne
      have hrpos : 0 < r := Nat.pos_of_ne_zero hne
      have hlt : r < c := Finset.mem_range.mp hr
      simp [hnot2 r hrpos hlt]
    · intro h
      exact absurd (Finset.mem_range.mpr hcpos) h
  rw [h1, h2]
  ring

lemma rankOneForm_neg (N : ℕ) [NeZero N] :
    rankOneForm N (-1) = -rankOneForm N 1 := by
  funext x
  simp only [Pi.neg_apply]
  unfold rankOneForm
  rw [← AddCircle.coe_neg]
  congr 1
  push_cast
  ring

lemma tau_rankOne_two_sq (c : ℕ) (hc : Odd c) (hcpos : 0 < c) [NeZero (2 * c ^ 2)] :
    tau (rankOneForm (2 * c ^ 2) 1) = zeta8 := by
  have hcne : c ≠ 0 := Nat.pos_iff_ne_zero.mp hcpos
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hcne
  rw [tau, gaussSum_rankOne_two_sq c hc hcpos, ZMod.card]
  have hsqrt : Real.sqrt ((2 * c ^ 2 : ℕ) : ℝ) = (c : ℝ) * Real.sqrt 2 := by
    have h : ((2 * c ^ 2 : ℕ) : ℝ) = (c : ℝ) ^ 2 * 2 := by push_cast; ring
    rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  push_cast
  have hcC' : (c : ℂ) ≠ 0 := by exact_mod_cast hcne
  rw [show ((c : ℂ) * (1 + Complex.I)) / ((c : ℂ) * (Real.sqrt 2 : ℂ))
      = (1 + Complex.I) / (Real.sqrt 2 : ℂ) by
    field_simp [hcC']]
  exact one_add_I_div_sqrt_two

lemma hasPhase_rankOne_two_sq (c : ℕ) (hc : Odd c) (hcpos : 0 < c) [NeZero (2 * c ^ 2)] :
    HasPhase (rankOneForm (2 * c ^ 2) 1) 1 := by
  rw [HasPhase, tau_rankOne_two_sq c hc hcpos]
  rw [show (1 : ZMod 8).val = 1 by decide]
  simp

lemma hasPhase_rankOne_two_sq_neg (c : ℕ) (hc : Odd c) (hcpos : 0 < c) [NeZero (2 * c ^ 2)] :
    HasPhase (rankOneForm (2 * c ^ 2) (-1)) (-1) := by
  rw [rankOneForm_neg]
  simpa using hasPhase_neg (hasPhase_rankOne_two_sq c hc hcpos)

/-! ## Diagonal assembly -/

noncomputable def diagForm {n : ℕ} (N : Fin n → ℕ) [∀ i, NeZero (N i)] (s : Fin n → ℤ) :
    (∀ i, ZMod (N i)) → QZ :=
  fun x => ∑ i, rankOneForm (N i) (s i) (x i)

lemma hasPhase_diag {n : ℕ} (N : Fin n → ℕ) [∀ i, NeZero (N i)]
    (s : Fin n → ℤ) (c : Fin n → ZMod 8)
    (h : ∀ i, HasPhase (rankOneForm (N i) (s i)) (c i)) :
    HasPhase (diagForm N s) (∑ i, c i) := by
  induction n with
  | zero =>
    have hzero : diagForm N s = fun _ => 0 := by
      funext x
      simp [diagForm]
    rw [hzero, HasPhase]
    have huniq : Unique (∀ i : Fin 0, ZMod (N i)) :=
      ⟨⟨fun i => Fin.elim0 i⟩, fun x => funext fun i => Fin.elim0 i⟩
    letI : Unique (∀ i : Fin 0, ZMod (N i)) := huniq
    unfold tau gaussSum
    rw [Fintype.card_unique]
    simp
  | succ n ih =>
    let e : (∀ i : Fin (n + 1), ZMod (N i)) ≃+
        (ZMod (N 0) × (∀ i : Fin n, ZMod (N i.succ))) :=
    { toFun := fun x => (x 0, fun i => x i.succ)
      invFun := fun p => Fin.cons (α := fun i => ZMod (N i)) p.1 p.2
      left_inv := by
        intro x
        funext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; simp
      right_inv := by
        intro p
        apply Prod.ext
        · simp
        · funext j; simp
      map_add' := by
        intro x y
        apply Prod.ext
        · simp
        · funext j; simp }
    have htail := ih (fun i : Fin n => N i.succ) (fun i => s i.succ)
      (fun i => c i.succ) (fun i => h i.succ)
    have horth := hasPhase_orth (h 0) htail
    have hcsum : (∑ i : Fin (n + 1), c i) = c 0 + ∑ i : Fin n, c i.succ :=
      Fin.sum_univ_succ c
    rw [hcsum]
    refine hasPhase_congr e.symm ?_ horth
    intro p
    simp only [diagForm, orth]
    rw [Fin.sum_univ_succ]
    simp [e]


lemma polar_rankOneForm (N : ℕ) [NeZero N] (hN : Even N) (ε : ℤ) (x y : ZMod N) :
    polar (rankOneForm N ε) x y =
      (((ε * (x.val : ℤ) * (y.val : ℤ) : ℤ) : ℝ) / (N : ℝ) : QZ) := by
  have hn : N ≠ 0 := NeZero.ne N
  obtain ⟨N2, hN2⟩ := hN
  have hhalf : (N : ℤ) = 2 * (N / 2 : ℕ) := by
    have h : N / 2 = N2 := by omega
    rw [h, hN2]
    push_cast
    ring
  have hS0 : (x + y).val = (x.val + y.val) % N := ZMod.val_add x y
  have hdm : N * ((x.val + y.val) / N) + (x.val + y.val) % N = x.val + y.val :=
    Nat.div_add_mod (x.val + y.val) N
  have hS : ((x + y).val : ℤ) = (x.val : ℤ) + (y.val : ℤ)
      - ((x.val + y.val) / N : ℕ) * (N : ℤ) := by
    have hval : (x + y).val + N * ((x.val + y.val) / N) = x.val + y.val := by
      rw [hS0, add_comm]; exact hdm
    have hvalZ : ((x + y).val : ℤ) + (N : ℤ) * (((x.val + y.val) / N : ℕ) : ℤ)
        = (x.val : ℤ) + (y.val : ℤ) := by
      exact_mod_cast hval
    linarith
  have hden : (2 : ℝ) * (N : ℝ) = ((2 * N : ℕ) : ℝ) := by push_cast; ring
  have h1 : polar (rankOneForm N ε) x y =
      ((((ε * ((x + y).val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 * N : ℕ) : ℝ))
        - (((ε * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 * N : ℕ) : ℝ))
        - (((ε * (y.val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 * N : ℕ) : ℝ)) : QZ) := by
    simp only [polar, rankOneForm]
    rw [← AddCircle.coe_sub, ← AddCircle.coe_sub]
    congr 1
    simp only [hden]
  have hcomb : (((((ε * ((x + y).val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 * N : ℕ) : ℝ))
        - (((ε * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 * N : ℕ) : ℝ))
        - (((ε * (y.val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 * N : ℕ) : ℝ))) : QZ)
      = ((((ε * ((x + y).val : ℤ) ^ 2 - ε * (x.val : ℤ) ^ 2
            - ε * (y.val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 * N : ℕ) : ℝ)) : QZ) := by
    congr 1
    push_cast
    ring
  have h2N : (2 * N : ℕ) ≠ 0 := by
    have := NeZero.ne N
    omega
  have hRhs : (((ε * (x.val : ℤ) * (y.val : ℤ) : ℤ) : ℝ) / (N : ℝ) : QZ)
      = ((((2 * ε * (x.val : ℤ) * (y.val : ℤ) : ℤ) : ℝ) / ((2 * N : ℕ) : ℝ)) : QZ) := by
    rw [QZ.coe_eq_iff']
    refine ⟨0, ?_⟩
    have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hn
    push_cast
    field_simp [hNR]
    ring
  rw [h1, hcomb, hRhs, QZ.coe_div_eq_iff' h2N]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  have key : (ε : ℤ) * ((x + y).val : ℤ) ^ 2 - ε * (x.val : ℤ) ^ 2
      - ε * (y.val : ℤ) ^ 2
      = 2 * ε * (x.val : ℤ) * (y.val : ℤ)
        + (2 * N : ℤ) * (-(ε * (((x.val + y.val) / N : ℕ) : ℤ)
              * ((x.val : ℤ) + (y.val : ℤ)))
            + ε * ((((x.val + y.val) / N : ℕ) : ℤ) ^ 2) * ((N / 2 : ℕ) : ℤ)) := by
    rw [hS, hhalf]
    ring
  refine ⟨ε * (((x.val + y.val) / N : ℕ) : ℤ)
      * ((x.val : ℤ) + (y.val : ℤ))
      - ε * ((((x.val + y.val) / N : ℕ) : ℤ) ^ 2) * ((N / 2 : ℕ) : ℤ), ?_⟩
  have hdiff : (2 * ε * (x.val : ℤ) * (y.val : ℤ))
      - (ε * ((x + y).val : ℤ) ^ 2 - ε * (x.val : ℤ) ^ 2 - ε * (y.val : ℤ) ^ 2)
      = (2 * N : ℤ) * (ε * (((x.val + y.val) / N : ℕ) : ℤ)
            * ((x.val : ℤ) + (y.val : ℤ))
          - ε * ((((x.val + y.val) / N : ℕ) : ℤ) ^ 2) * ((N / 2 : ℕ) : ℤ)) := by
    linarith [key]
  exact hdiff

lemma isQuadraticForm_rankOneForm (N : ℕ) [NeZero N] (hN : Even N) (ε : ℤ) :
    IsQuadraticForm (rankOneForm N ε) := by
  have hn : N ≠ 0 := NeZero.ne N
  have hNeven : Even N := hN
  obtain ⟨N2, hN2⟩ := hN
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact rankOneForm_zero N ε
  · intro x
    have hnegval : ((-x).val : ℤ) =
        if x = 0 then 0 else (N : ℤ) - (x.val : ℤ) := by
      by_cases hx : x = 0
      · simp [hx]
      · simp only [hx, if_false]
        haveI : NeZero x := ⟨hx⟩
        have hv := ZMod.val_neg_of_ne_zero x
        rw [hv]
        have hle : x.val ≤ N := le_of_lt (ZMod.val_lt x)
        rw [Nat.cast_sub hle]
    have hNreal : (N : ℝ) = 2 * (N2 : ℝ) := by rw [hN2]; push_cast; ring
    unfold rankOneForm
    rw [QZ.coe_eq_iff']
    by_cases hx : x = 0
    · subst hx
      refine ⟨0, ?_⟩
      simp
    · have hneg := hnegval
      rw [if_neg hx] at hneg
      rw [hneg]
      refine ⟨ε * ((N2 : ℤ) - (x.val : ℤ)), ?_⟩
      have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hn
      have hN2R : (N2 : ℝ) ≠ 0 := by
        have hpos : 0 < N := Nat.pos_of_ne_zero hn
        rw [hN2] at hpos
        have : (0 : ℝ) < (N2 : ℝ) := by exact_mod_cast (show 0 < N2 by omega)
        exact ne_of_gt this
      push_cast
      rw [hNreal]
      field_simp [hN2R]
      ring
  · intro x y z
    rw [polar_rankOneForm N hNeven ε (x + y) z, polar_rankOneForm N hNeven ε x z,
      polar_rankOneForm N hNeven ε y z]
    rw [← AddCircle.coe_add]
    have hsumR : (((ε * (x.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ) / (N : ℝ))
        + (((ε * (y.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ) / (N : ℝ))
        = (((ε * (x.val : ℤ) * (z.val : ℤ) : ℤ)
            + ε * (y.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ) / (N : ℝ) := by
      push_cast; ring
    rw [hsumR, QZ.coe_div_eq_iff' hn]
    push_cast
    have hsum : ((((x + y).val : ℕ)) : ZMod N) = (((x.val : ℕ)) : ZMod N)
        + (((y.val : ℕ)) : ZMod N) := by
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hsum]
    ring
  · intro x y z
    rw [polar_rankOneForm N hNeven ε x (y + z), polar_rankOneForm N hNeven ε x y,
      polar_rankOneForm N hNeven ε x z]
    rw [← AddCircle.coe_add]
    have hsumR : (((ε * (x.val : ℤ) * (y.val : ℤ) : ℤ) : ℝ) / (N : ℝ))
        + (((ε * (x.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ) / (N : ℝ))
        = (((ε * (x.val : ℤ) * (y.val : ℤ) : ℤ)
            + ε * (x.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ) / (N : ℝ) := by
      push_cast; ring
    rw [hsumR, QZ.coe_div_eq_iff' hn]
    push_cast
    have hsum : ((((y + z).val : ℕ)) : ZMod N) = (((y.val : ℕ)) : ZMod N)
        + (((z.val : ℕ)) : ZMod N) := by
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hsum]
    ring

lemma isNonDegenerate_rankOneForm (N : ℕ) [NeZero N] (hN : Even N) (hN2 : 2 ≤ N)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    IsNonDegenerate (rankOneForm N ε) := by
  have hn : N ≠ 0 := NeZero.ne N
  intro x hx
  have h1 := hx 1
  rw [polar_rankOneForm N hN ε x 1] at h1
  have hv : (1 : ZMod N).val = 1 := ZMod.val_one'' (by omega)
  have h1s : (((ε * (x.val : ℤ) : ℤ) : ℝ) / (N : ℝ) : QZ) = 0 := by
    simpa [hv] using h1
  have h0 : ((((0 : ℤ) : ℝ) / (N : ℝ)) : QZ) = 0 := by simp
  rw [← h0] at h1s
  have hmod := (QZ.coe_div_eq_iff' (n := N) hn).mp h1s
  have hdvd : (N : ℤ) ∣ (x.val : ℤ) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hmod
    rcases hε with rfl | rfl
    · have h := hmod
      simp only [Int.cast_one, one_mul, Int.cast_zero, zero_sub] at h
      exact dvd_neg.mp h
    · have h := hmod
      simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, Int.cast_zero, zero_sub,
        neg_neg] at h
      exact h
  have hxv : x.val = 0 := by
    obtain ⟨k, hk⟩ := hdvd
    have hlt := ZMod.val_lt x
    have hk0 : 0 ≤ x.val := Nat.zero_le _
    have : (x.val : ℤ) = 0 := by
      have hNpos : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hkzero : k = 0 := by nlinarith
      rw [hkzero, mul_zero] at hk
      exact hk
    exact_mod_cast this
  rw [← ZMod.natCast_zmod_val x, hxv]
  simp

lemma polar_diagForm {n : ℕ} (N : Fin n → ℕ) [∀ i, NeZero (N i)]
    (hN : ∀ i, Even (N i)) (s : Fin n → ℤ)
    (x y : ∀ i, ZMod (N i)) :
    polar (diagForm N s) x y =
      ∑ i, (((s i * (x i).val * (y i).val : ℤ) : ℝ) / ((N i : ℕ) : ℝ) : QZ) := by
  unfold diagForm polar
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    polar_rankOneForm (N i) (hN i) (s i) (x i) (y i)

lemma isQuadraticForm_diagForm {n : ℕ} (N : Fin n → ℕ) [∀ i, NeZero (N i)]
    (hN : ∀ i, Even (N i)) (s : Fin n → ℤ) :
    IsQuadraticForm (diagForm N s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show diagForm N s 0 = 0
    simp [diagForm]
  · intro x
    simp only [diagForm, Pi.neg_apply]
    exact Finset.sum_congr rfl fun i _ =>
      (isQuadraticForm_rankOneForm (N i) (hN i) (s i)).map_neg (x i)
  · intro x y z
    rw [polar_diagForm N hN s (x + y) z, polar_diagForm N hN s x z,
      polar_diagForm N hN s y z, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := (isQuadraticForm_rankOneForm (N i) (hN i) (s i)).polar_add_left
      (x i) (y i) (z i)
    rw [polar_rankOneForm (N i) (hN i) (s i) (x i + y i) (z i),
      polar_rankOneForm (N i) (hN i) (s i) (x i) (z i),
      polar_rankOneForm (N i) (hN i) (s i) (y i) (z i)] at hi
    simpa using hi
  · intro x y z
    rw [polar_diagForm N hN s x (y + z), polar_diagForm N hN s x y,
      polar_diagForm N hN s x z, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := (isQuadraticForm_rankOneForm (N i) (hN i) (s i)).polar_add_right
      (x i) (y i) (z i)
    rw [polar_rankOneForm (N i) (hN i) (s i) (x i) (y i + z i),
      polar_rankOneForm (N i) (hN i) (s i) (x i) (y i),
      polar_rankOneForm (N i) (hN i) (s i) (x i) (z i)] at hi
    simpa using hi

lemma isNonDegenerate_diagForm {n : ℕ} (N : Fin n → ℕ) [∀ i, NeZero (N i)]
    (hN : ∀ i, Even (N i)) (hN2 : ∀ i, 2 ≤ N i) (s : Fin n → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    IsNonDegenerate (diagForm N s) := by
  classical
  intro x hx
  funext i
  have hnd : IsNonDegenerate (rankOneForm (N i) (s i)) :=
    isNonDegenerate_rankOneForm (N i) (hN i) (hN2 i) (s i) (hs i)
  apply hnd (x i)
  intro z
  let y : ∀ j, ZMod (N j) := Pi.single i z
  have h := hx y
  rw [polar_diagForm N hN s x y] at h
  have hsum : (∑ j, (((s j * (x j).val * (y j).val : ℤ) : ℝ) / ((N j : ℕ) : ℝ) : QZ))
      = (((s i * (x i).val * (y i).val : ℤ) : ℝ) / ((N i : ℕ) : ℝ) : QZ) := by
    refine Finset.sum_eq_single i ?_ ?_
    · intro j _ hji
      have hyj : y j = 0 := by
        simp [y, Pi.single_apply, hji]
      rw [hyj]
      simp
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum] at h
  have hyi : y i = z := by simp [y]
  rw [hyi] at h
  rw [polar_rankOneForm (N i) (hN i) (s i) (x i) z]
  exact h

lemma hasPhase_rankOne_two_sq_of_eq {N : ℕ} [NeZero N] {c : ℕ} (hc : Odd c) (hcpos : 0 < c)
    (hN : N = 2 * c ^ 2) : HasPhase (rankOneForm N 1) 1 := by
  subst hN
  exact hasPhase_rankOne_two_sq c hc hcpos

lemma hasPhase_rankOne_two_sq_neg_of_eq {N : ℕ} [NeZero N] {c : ℕ} (hc : Odd c) (hcpos : 0 < c)
    (hN : N = 2 * c ^ 2) : HasPhase (rankOneForm N (-1)) (-1) := by
  subst hN
  exact hasPhase_rankOne_two_sq_neg c hc hcpos

/-- **Milgram congruence for diagonal even lattices with entries `±2c²` (`c` odd).** -/
theorem milgram_diagonal_two_square {n : ℕ} (N : Fin n → ℕ) [∀ i, NeZero (N i)]
    (s : Fin n → ℤ)
    (hN : ∀ i, ∃ c : ℕ, c ≠ 0 ∧ Odd c ∧ N i = 2 * c ^ 2)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    IsFiniteMetricGroup (diagForm N s) ∧
    HasPhase (diagForm N s) ((∑ i, s i : ℤ) : ZMod 8) := by
  have hEven : ∀ i, Even (N i) := by
    intro i
    obtain ⟨c, _, _, h⟩ := hN i
    rw [h]
    exact ⟨c ^ 2, by ring⟩
  have hTwo : ∀ i, 2 ≤ N i := by
    intro i
    obtain ⟨c, hc0, _, h⟩ := hN i
    rw [h]
    have hcpos : 0 < c := Nat.pos_of_ne_zero hc0
    have hc1 : 1 ≤ c ^ 2 := by nlinarith
    omega
  constructor
  · exact ⟨isQuadraticForm_diagForm N hEven s, isNonDegenerate_diagForm N hEven hTwo s hs⟩
  · choose c hc0 hcodd hNc using hN
    have hphase : ∀ i, HasPhase (rankOneForm (N i) (s i)) (s i : ZMod 8) := by
      intro i
      have hNi := hNc i
      have hcpos : 0 < c i := Nat.pos_of_ne_zero (hc0 i)
      haveI : NeZero (2 * c i ^ 2) := ⟨by rw [← hNi]; exact NeZero.ne (N i)⟩
      rcases hs i with h | h
      · rw [h]
        simp only [Int.cast_one]
        exact hasPhase_rankOne_two_sq_of_eq (hcodd i) hcpos hNi
      · rw [h]
        simp only [Int.cast_neg, Int.cast_one]
        exact hasPhase_rankOne_two_sq_neg_of_eq (hcodd i) hcpos hNi
    have h := hasPhase_diag N s (fun i => (s i : ZMod 8)) hphase
    have hcast : (∑ i, (s i : ZMod 8)) = ((∑ i, s i : ℤ) : ZMod 8) := by
      push_cast
      ring
    rwa [hcast] at h

end GaussSum

end PaperA

/-! ## Axiom audit -/

#print axioms PaperA.gaussSum_rankOne_two_sq
#print axioms PaperA.tau_rankOne_two_sq
#print axioms PaperA.hasPhase_rankOne_two_sq
#print axioms PaperA.hasPhase_rankOne_two_sq_neg
#print axioms PaperA.hasPhase_diag
#print axioms PaperA.isQuadraticForm_diagForm
#print axioms PaperA.isNonDegenerate_diagForm
#print axioms PaperA.milgram_diagonal_two_square
