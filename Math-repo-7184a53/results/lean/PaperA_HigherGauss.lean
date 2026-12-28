/-
  Paper A, §7: higher Gauss sums and the quotient-form theorem (Q2).

  This file is self-contained (imports Mathlib only).  It restates the basic
  §2 API of `PaperA_Core.lean` (value group `QZ = ℝ/ℤ`, quadratic forms,
  non-degeneracy, Gauss sums, phase `HasPhase`) and proves the paper's
  Theorem "Quotient forms" (Paper A, §7, `thm:quot`):

    τ_{2^k}(q) ≠ 0  ↔  2^k q vanishes on A[2^k];

  in that case q̃_k(x̄) = 2^k q(x) is a well-defined non-degenerate finite
  metric form on Ã_k = A / A[2^k], functorial under isometries and
  anti-isometries and monoidal, with

    τ_{2^k}(q) = |A[2^k]| · √|Ã_k| · τ(q̃_k),     c(Ã_k, q̃_k) = σ_k(A,q).

  (The unconditional existence of the phase c is Milgram's theorem, proved in
  `PaperA_Core.lean` as `hasPhase_exists`; here the phase statement is proved
  in the form `HasPhase q̃ c → τ_{2^k}(q) = |A[2^k]| √|Ã_k| ζ₈^c`.)

  Also proved:
  * the `k = 0` compatibility `σ_0 = c(A,q)` (`hasPhase_quotForm_zero`);
  * the torsion-top case `A[2^k] = A ⟹ τ_{2^k}(q) = |A|` (`tau2pow_eq_card_of_torsion_top`);
  * the block formula `σ_r(C_r(t)) = ∞`, i.e. `τ_{2^r}(C_r(t)) = 0` for `r ≥ 1`
    and `t` odd (`tau2pow_Cform_eq_zero`), with the `C_r(t)` form and its
    polar/quadratic-form lemmas copied from `PaperA_Core.lean`.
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

end GaussSum

/-- Two forms are isometric if an additive equivalence identifies them. -/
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

lemma QZ.nsmul_coe_div (n : ℕ) (u : ℤ) (p K : ℕ) :
    n • ((((u : ℝ) / ((p : ℝ) ^ K)) : ℝ) : QZ) =
      (((((u * (n : ℤ) : ℤ) : ℝ) / ((p : ℝ) ^ K)) : ℝ) : QZ) := by
  rw [← AddCircle.coe_nsmul (1 : ℝ)]
  congr 1
  push_cast
  ring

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

end PaperA

#print axioms PaperA.tau2pow_ne_zero_iff
#print axioms PaperA.tau2pow_eq_zero_iff
#print axioms PaperA.tau2pow_eq_card_mul_gaussSum
#print axioms PaperA.tau2pow_eq_card_mul_sqrt_mul_tau
#print axioms PaperA.isometric_quotForm_of_isometric
#print axioms PaperA.isometric_quotForm_of_anti_isometric
#print axioms PaperA.isometric_quotForm_orth
#print axioms PaperA.hasPhase_quotForm_iff_tau2pow
#print axioms PaperA.nsmul_quad_eq_of_sub_mem
#print axioms PaperA.twoTorsion_zero
#print axioms PaperA.isometric_quotForm_zero
#print axioms PaperA.hasPhase_quotForm_zero
#print axioms PaperA.tau2pow_eq_card_of_torsion_top
#print axioms PaperA.qz_coe_div_two_ne_zero
#print axioms PaperA.tau2pow_Cform_eq_zero

/-! # Paper A §7: general `n`-th Gauss sums and independence of the quadratic refinement

  This block is new (appended to the verbatim copy of `PaperA_QuotientForms.lean`).
  It proves, self-contained:

  * the modulus identity for the `n`-th Gauss sum of a finite metric group
    `τ_n(q) · conj τ_n(q) = |A| · ∑_{c ∈ A[n]} exp(-2π i n q(c))`
    (`tauN_mul_star`), its corollary `|τ_n(q)|² = |A| · |A[n]|` when `n q`
    vanishes on `A[n]` (`tauN_mul_star_of_vanishes`), and the dichotomy
    `τ_n(q) = 0` or `|τ_n(q)|² = |A| · |A[n]|` (`tauN_eq_zero_or_mul_star`);
  * the generalisation of the vanishing criterion of Paper A §7 (`thm:quot`) from
    `2^k` to arbitrary `n` (`tauN_eq_zero_of_mem`);
  * **independence of the quadratic refinement** (Paper A §7, sentence
    “`σ_k` is independent of the quadratic refinement of `b` for `k ≥ 1`”):
    two quadratic forms with the same polar form have the same `τ_n` for even `n`
    (`tauN_eq_of_two_dvd`), hence the same `τ_{2^k}` and the same `σ_k` for `k ≥ 1`
    (`tau2pow_eq_of_samePolar`, `hasSigma_iff_of_samePolar`), and their quotient
    forms `q̃_k` on `A / A[2^k]` coincide (`quotForm_eq_of_samePolar`);
  * the sharpness of `k ≥ 1`: on `(ℤ/2)²` the two refinements
    `q₀(x₁,x₂) = x₁x₂/2` and `q₁(x₁,x₂) = (x₁x₂ + x₁ + x₂)/2` of the hyperbolic
    polar form have `c(q₀) = 0 ≠ 4 = c(q₁)` (`sharpness_at_zero`).
-/

namespace PaperA

open scoped Classical

section GeneralGauss

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- The `n`-torsion subgroup `A[n] = {x ∈ A | n • x = 0}`. -/
def nTorsion (A : Type*) [AddCommGroup A] (n : ℕ) : AddSubgroup A where
  carrier := {x | n • x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [smul_add, ha, hb, add_zero]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    rw [smul_neg, ha, neg_zero]

@[simp] lemma mem_nTorsion {x : A} {n : ℕ} : x ∈ nTorsion A n ↔ n • x = 0 := Iff.rfl

/-- The unnormalised `n`-th Gauss sum `τ_n(q) = ∑_{a ∈ A} exp(2π i n q(a))`. -/
noncomputable def tauN (n : ℕ) (q : A → QZ) : ℂ :=
  ∑ a : A, cexp (n • q a)

@[simp] lemma tauN_zero (q : A → QZ) : tauN 0 q = (Fintype.card A : ℂ) := by
  simp [tauN, cexp_zero]

lemma tauN_one (q : A → QZ) : tauN 1 q = gaussSum q := by
  simp [tauN, gaussSum]

lemma tauN_two_pow (k : ℕ) (q : A → QZ) : tauN (2 ^ k) q = tau2pow k q := rfl

lemma tauN_neg (n : ℕ) (q : A → QZ) : tauN n (-q) = star (tauN n q) := by
  simp only [tauN, Pi.neg_apply]
  rw [star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← cexp_neg]
  congr 1
  have hneg : ∀ m : ℕ, m • (-(q a)) = -(m • q a) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul, succ_nsmul, ih]; abel
  exact hneg n

lemma tauN_congr {B : Type*} [AddCommGroup B] [Fintype B] (n : ℕ) (e : A ≃+ B)
    {q : A → QZ} {q' : B → QZ} (h : ∀ x, q' (e x) = q x) :
    tauN n q' = tauN n q := by
  simp only [tauN]
  refine (Fintype.sum_equiv e.toEquiv (fun x : A => cexp (n • q x))
    (fun b : B => cexp (n • q' b)) ?_).symm
  intro x
  show cexp (n • q x) = cexp (n • q' (e x))
  rw [h x]

lemma tauN_orth {B : Type*} [AddCommGroup B] [Fintype B] (n : ℕ)
    (q₁ : A → QZ) (q₂ : B → QZ) :
    tauN n (orth q₁ q₂) = tauN n q₁ * tauN n q₂ := by
  simp only [tauN, orth, smul_add, cexp_add, Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- For arbitrary `n`, a nonvanishing value of `n q` on `A[n]` forces `τ_n(q) = 0`
(generalises the vanishing criterion of Paper A §7, `thm:quot`, from `2^k` to `n`). -/
lemma tauN_eq_zero_of_mem {n : ℕ} {q : A → QZ} (hq : IsQuadraticForm q)
    {x₀ : A} (hx₀ : x₀ ∈ nTorsion A n) (hne : n • q x₀ ≠ 0) :
    tauN n q = 0 := by
  have hshift : ∑ x : A, cexp (n • q (x + x₀)) = tauN n q := by
    have := Equiv.sum_comp (Equiv.addRight x₀) (fun x : A => cexp (n • q x))
    simpa [tauN] using this
  have h2 : (∑ x : A, cexp (n • q (x + x₀))) = tauN n q * cexp (n • q x₀) := by
    simp only [tauN, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hpolar0 : n • polar q x x₀ = 0 := by
      rw [← hq.polar_nsmul_right]
      have h2 : n • x₀ = 0 := hx₀
      rw [h2, hq.polar_zero_right]
    have hquad : n • q (x + x₀) = n • q x + n • q x₀ := by
      have h := hq.quad_add x x₀
      calc n • q (x + x₀) = n • (q x + q x₀ + polar q x x₀) := by rw [h]
        _ = n • q x + n • q x₀ + n • polar q x x₀ := by rw [smul_add, smul_add]
        _ = n • q x + n • q x₀ := by rw [hpolar0, add_zero]
    rw [hquad, cexp_add]
  have h3 : tauN n q * (cexp (n • q x₀) - 1) = 0 := by
    rw [mul_sub, mul_one, ← h2, hshift, sub_self]
  have hne1 : cexp (n • q x₀) ≠ 1 := fun h => hne ((cexp_eq_one_iff _).mp h)
  exact (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr hne1)

/-- **Modulus identity for `n`-th Gauss sums.** For a finite metric group `(A,q)` and
any `n`,
  `|τ_n(q)|² = |A| · ∑_{c ∈ A[n]} exp(-2π i n q(c))`. -/
theorem tauN_mul_star {q : A → QZ} (hq : IsFiniteMetricGroup q) (n : ℕ) :
    tauN n q * star (tauN n q) =
      (Fintype.card A : ℂ) *
        ∑ c ∈ Finset.univ.filter (fun c : A => n • c = 0), cexp (-(n • q c)) := by
  obtain ⟨hform, hnd⟩ := hq
  have hstar : star (tauN n q) = ∑ b : A, cexp (-(n • q b)) := by
    simp only [tauN, star_sum]
    exact Finset.sum_congr rfl fun b _ => (cexp_neg (n • q b)).symm
  have hinner : ∀ c : A,
      ∑ a : A, cexp (-(n • polar q a c)) =
        if n • c = 0 then (Fintype.card A : ℂ) else 0 := by
    intro c
    have hhom : (n • polarHom q hform c : A →+ QZ) = polarHom q hform (n • c) := by
      ext a
      rw [AddMonoidHom.nsmul_apply]
      exact (hform.polar_nsmul_left n c a).symm
    have hneg : (fun a : A => cexp (-(n • polar q a c)))
        = fun a : A => star (cexp ((n • polarHom q hform c) a)) := by
      funext a
      rw [← cexp_neg]
      congr 1
      rw [AddMonoidHom.nsmul_apply, hform.polar_symm a c]
      rfl
    rw [hneg, ← star_sum]
    by_cases hc : n • c = 0
    · rw [if_pos hc]
      have hzero : (n • polarHom q hform c : A →+ QZ) = 0 := by
        rw [hhom]
        ext a
        simp [polarHom, hc, hform.polar_zero_left]
      simp [hzero]
    · rw [if_neg hc]
      have hne : (n • polarHom q hform c : A →+ QZ) ≠ 0 := by
        intro h
        apply hc
        apply hnd (n • c)
        intro y
        have h1 : (n • polarHom q hform c) y = 0 := by rw [h]; rfl
        simp only [AddMonoidHom.nsmul_apply, polarHom] at h1
        rw [hform.polar_nsmul_left]
        exact h1
      rw [sum_cexp_addHom_eq_zero hne, star_zero]
  calc tauN n q * star (tauN n q)
      = ∑ a : A, ∑ b : A, cexp (n • q a) * cexp (-(n • q b)) := by
          rw [hstar, tauN]
          simp only [Finset.sum_mul_sum]
    _ = ∑ a : A, ∑ b : A, cexp (n • q a - n • q b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [← cexp_add]
          congr 1
          abel
    _ = ∑ a : A, ∑ c : A, cexp (-(n • q c) - n • polar q a c) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Equiv.sum_comp (Equiv.addLeft a)
            (fun b : A => cexp (n • q a - n • q b))]
          refine Finset.sum_congr rfl fun c _ => ?_
          congr 1
          change n • q a - n • q (a + c) = -(n • q c) - n • polar q a c
          have hqac := congrArg (fun t : QZ => n • t) (hform.quad_add a c)
          simp only [smul_add] at hqac
          rw [hqac]
          abel
    _ = ∑ c : A, cexp (-(n • q c)) * ∑ a : A, cexp (-(n • polar q a c)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← cexp_add, sub_eq_add_neg]
    _ = ∑ c : A, cexp (-(n • q c)) *
          (if n • c = 0 then (Fintype.card A : ℂ) else 0) := by
          exact Finset.sum_congr rfl fun c _ => by rw [hinner c]
    _ = (Fintype.card A : ℂ) *
          ∑ c ∈ Finset.univ.filter (fun c : A => n • c = 0), cexp (-(n • q c)) := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases hc : n • c = 0 <;> simp [hc, mul_comm]

/-- If `n q` vanishes on `A[n]`, then `|τ_n(q)|² = |A| · |A[n]|`. -/
theorem tauN_mul_star_of_vanishes {q : A → QZ} (hq : IsFiniteMetricGroup q) (n : ℕ)
    (h : ∀ x ∈ nTorsion A n, n • q x = 0) :
    tauN n q * star (tauN n q) =
      (Fintype.card A : ℂ) * (Fintype.card (nTorsion A n) : ℂ) := by
  rw [tauN_mul_star hq n]
  congr 1
  have hsum : (∑ c ∈ Finset.univ.filter (fun c : A => n • c = 0), cexp (-(n • q c)))
      = ∑ _x : nTorsion A n, (1 : ℂ) := by
    refine Finset.sum_bij
      (fun c hc => (⟨c, (Finset.mem_filter.mp hc).2⟩ : nTorsion A n))
      (fun c hc => Finset.mem_univ _) ?_ ?_ ?_
    · intro c₁ hc₁ c₂ hc₂ heq
      exact congrArg Subtype.val heq
    · intro x _
      exact ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, by simp⟩
    · intro c hc
      have hc0 : n • c = 0 := (Finset.mem_filter.mp hc).2
      have hmem : c ∈ nTorsion A n := hc0
      rw [h c hmem]
      simp
  rw [hsum]
  simp

/-- **Dichotomy for `n`-th Gauss sums**: either `τ_n(q) = 0`, or
`|τ_n(q)|² = |A| · |A[n]|`. -/
theorem tauN_eq_zero_or_mul_star {q : A → QZ} (hq : IsFiniteMetricGroup q) (n : ℕ) :
    tauN n q = 0 ∨ tauN n q * star (tauN n q) =
      (Fintype.card A : ℂ) * (Fintype.card (nTorsion A n) : ℂ) := by
  by_cases h0 : tauN n q = 0
  · exact Or.inl h0
  · right
    refine tauN_mul_star_of_vanishes hq n ?_
    intro x hx
    by_contra hne
    exact h0 (tauN_eq_zero_of_mem hq.1 hx hne)

lemma nTorsion_two_pow (A : Type*) [AddCommGroup A] (k : ℕ) :
    nTorsion A (2 ^ k) = twoTorsion A k := by
  ext x
  simp [nTorsion, twoTorsion]

/-- Specialisation of the dichotomy to `n = 2^k`: `τ_{2^k}(q) = 0` or
`|τ_{2^k}(q)|² = |A| · |A[2^k]|`. -/
theorem tau2pow_eq_zero_or_mul_star {q : A → QZ} (hq : IsFiniteMetricGroup q) (k : ℕ) :
    tau2pow k q = 0 ∨ tau2pow k q * star (tau2pow k q) =
      (Fintype.card A : ℂ) * (Fintype.card (twoTorsion A k) : ℂ) := by
  have h := tauN_eq_zero_or_mul_star hq (2 ^ k)
  have hc : (Fintype.card (nTorsion A (2 ^ k)) : ℂ) = (Fintype.card (twoTorsion A k) : ℂ) := by
    rw [nTorsion_two_pow]
  rw [hc] at h
  simpa only [tauN_two_pow] using h

end GeneralGauss

/-! ## Independence of the quadratic refinement for `σ_k` (`k ≥ 1`) -/

section Refinement

variable {A : Type*} [AddCommGroup A] [Fintype A] {q q' : A → QZ}

/-- Two quadratic forms refine the same polar form. -/
def SamePolar (q q' : A → QZ) : Prop := ∀ x y, polar q x y = polar q' x y

lemma refinement_sub_add (hq : IsQuadraticForm q) (hq' : IsQuadraticForm q')
    (hp : SamePolar q q') (x y : A) :
    (q' x - q x) + (q' y - q y) = q' (x + y) - q (x + y) := by
  rw [hq.quad_add x y, hq'.quad_add x y, hp x y]
  abel

/-- The difference of two quadratic refinements of the same polar form is an additive
homomorphism `A → ℝ/ℤ`. -/
def refinementHom (hq : IsQuadraticForm q) (hq' : IsQuadraticForm q')
    (hp : SamePolar q q') : A →+ QZ where
  toFun x := q' x - q x
  map_zero' := by rw [hq.map_zero, hq'.map_zero, sub_self]
  map_add' x y := (refinement_sub_add hq hq' hp x y).symm

@[simp] lemma refinementHom_apply (hq : IsQuadraticForm q) (hq' : IsQuadraticForm q')
    (hp : SamePolar q q') (x : A) :
    refinementHom hq hq' hp x = q' x - q x := rfl

lemma two_nsmul_refinement_sub (hq : IsQuadraticForm q) (hq' : IsQuadraticForm q')
    (hp : SamePolar q q') (x : A) :
    (2 : ℕ) • (q' x - q x) = 0 := by
  have hneg : refinementHom hq hq' hp (-x) = -refinementHom hq hq' hp x :=
    map_neg (refinementHom hq hq' hp) x
  have hval : refinementHom hq hq' hp (-x) = refinementHom hq hq' hp x := by
    rw [refinementHom_apply, refinementHom_apply, hq.map_neg, hq'.map_neg]
  have hz : refinementHom hq hq' hp x = -refinementHom hq hq' hp x :=
    hval.symm.trans hneg
  have h2 : refinementHom hq hq' hp x + refinementHom hq hq' hp x = 0 := by
    nth_rewrite 2 [hz]
    exact add_neg_cancel (refinementHom hq hq' hp x)
  rw [two_nsmul]
  simpa only [refinementHom_apply] using h2

lemma refinement_sub_two_pow_nsmul (hq : IsQuadraticForm q) (hq' : IsQuadraticForm q')
    (hp : SamePolar q q') {k : ℕ} (hk : 1 ≤ k) (x : A) :
    (2 ^ k : ℕ) • (q' x - q x) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [pow_succ', mul_nsmul]
  rw [two_nsmul_refinement_sub hq hq' hp x, nsmul_zero]

/-- For even `n = 2m`, the `n`-th Gauss sum depends only on the polar form. -/
theorem tauN_eq_of_two_dvd (hq : IsQuadraticForm q) (hq' : IsQuadraticForm q')
    (hp : SamePolar q q') (m : ℕ) :
    tauN (2 * m) q' = tauN (2 * m) q := by
  simp only [tauN]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  have h2 := two_nsmul_refinement_sub hq hq' hp x
  have hzero : (2 * m) • (q' x - q x) = 0 := by
    rw [mul_nsmul, h2, nsmul_zero]
  rw [smul_sub] at hzero
  exact sub_eq_zero.mp hzero

/-- **Paper A §7**: for `k ≥ 1`, `τ_{2^k}(q)` depends only on the polar form of `q`,
i.e. `σ_k` is independent of the quadratic refinement of `b`. -/
theorem tau2pow_eq_of_samePolar (hq : IsQuadraticForm q) (hq' : IsQuadraticForm q')
    (hp : SamePolar q q') {k : ℕ} (hk : 1 ≤ k) :
    tau2pow k q' = tau2pow k q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h := tauN_eq_of_two_dvd hq hq' hp (2 ^ m)
  rw [show 2 * 2 ^ m = 2 ^ (m + 1) by rw [pow_succ']] at h
  exact h

/-- `HasSigma k q c` is Paper A's assertion `σ_k(A,q) = c`: the higher Gauss sum
`τ_{2^k}(q)` is a positive real multiple of `ζ₈^c` (in particular nonzero). -/
def HasSigma (k : ℕ) (q : A → QZ) (c : ZMod 8) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ tau2pow k q = (ρ : ℂ) * zeta8 ^ c.val

theorem hasSigma_iff_of_samePolar (hq : IsQuadraticForm q) (hq' : IsQuadraticForm q')
    (hp : SamePolar q q') {k : ℕ} (hk : 1 ≤ k) (c : ZMod 8) :
    HasSigma k q c ↔ HasSigma k q' c := by
  simp only [HasSigma, tau2pow_eq_of_samePolar hq hq' hp hk]

lemma tau2pow_neg (k : ℕ) (q : A → QZ) : tau2pow k (-q) = star (tau2pow k q) := by
  simpa only [tauN_two_pow] using tauN_neg (2 ^ k) q

/-- Negation: `σ_k(A,-q) = -σ_k(A,q)`. -/
theorem hasSigma_neg {k : ℕ} {q : A → QZ} {c : ZMod 8} (h : HasSigma k q c) :
    HasSigma k (-q) (-c) := by
  obtain ⟨ρ, hρ, hq⟩ := h
  refine ⟨ρ, hρ, ?_⟩
  rw [tau2pow_neg, hq]
  by_cases hc : c = 0
  · subst hc
    simp
  · haveI : NeZero c := ⟨hc⟩
    have hstar : star ((ρ : ℂ) * zeta8 ^ c.val) = (ρ : ℂ) * star (zeta8 ^ c.val) := by
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
    have hzeta : star (zeta8 ^ c.val) = zeta8 ^ (-c).val := by
      rw [star_pow, star_zeta8, ← pow_mul, ZMod.val_neg_of_ne_zero c]
      rw [zeta8_pow_mod (7 * c.val), zeta8_pow_mod (8 - c.val)]
      have hlt : c.val < 8 := ZMod.val_lt c
      have hpos : 0 < c.val := by
        rcases Nat.eq_zero_or_pos c.val with h0 | h0
        · exact absurd (ZMod.val_injective 8 (by simpa using h0)) hc
        · exact h0
      congr 1
      omega
    rw [hstar, hzeta]

/-- Additivity: `σ_k(A ⊕ B) = σ_k(A) + σ_k(B)` (both finite). -/
theorem hasSigma_orth {B : Type*} [AddCommGroup B] [Fintype B] {k : ℕ}
    {q₁ : A → QZ} {q₂ : B → QZ} {c₁ c₂ : ZMod 8}
    (h₁ : HasSigma k q₁ c₁) (h₂ : HasSigma k q₂ c₂) :
    HasSigma k (orth q₁ q₂) (c₁ + c₂) := by
  obtain ⟨ρ₁, hρ₁, hq₁⟩ := h₁
  obtain ⟨ρ₂, hρ₂, hq₂⟩ := h₂
  refine ⟨ρ₁ * ρ₂, mul_pos hρ₁ hρ₂, ?_⟩
  rw [tau2pow_orth, hq₁, hq₂]
  have hζ : zeta8 ^ c₁.val * zeta8 ^ c₂.val = zeta8 ^ (c₁ + c₂).val := by
    rw [← pow_add, ZMod.val_add c₁ c₂]
    exact zeta8_pow_mod (c₁.val + c₂.val)
  calc (ρ₁ : ℂ) * zeta8 ^ c₁.val * ((ρ₂ : ℂ) * zeta8 ^ c₂.val)
      = ((ρ₁ * ρ₂ : ℝ) : ℂ) * (zeta8 ^ c₁.val * zeta8 ^ c₂.val) := by
        push_cast
        ring
    _ = ((ρ₁ * ρ₂ : ℝ) : ℂ) * zeta8 ^ (c₁ + c₂).val := by rw [hζ]

theorem tau2pow_eq_zero_iff_of_samePolar (hq : IsQuadraticForm q) (hq' : IsQuadraticForm q')
    (hp : SamePolar q q') {k : ℕ} (hk : 1 ≤ k) :
    tau2pow k q' = 0 ↔ tau2pow k q = 0 := by
  rw [tau2pow_eq_of_samePolar hq hq' hp hk]

/-- For `k ≥ 1` the descended quotient forms `q̃_k` on `A / A[2^k]` of two
refinements of the same polar form coincide. -/
theorem quotForm_eq_of_samePolar (hq : IsQuadraticForm q) (hq' : IsQuadraticForm q')
    (hp : SamePolar q q') {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q x = 0) :
    quotForm k q' hq'
      (fun x hx => by
        have h' := refinement_sub_two_pow_nsmul hq hq' hp hk x
        rw [smul_sub] at h'
        rw [sub_eq_zero.mp h']
        exact h x hx) = quotForm k q hq h := by
  funext x
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  simp only [quotForm_mk]
  have h' := refinement_sub_two_pow_nsmul hq hq' hp hk a
  rw [smul_sub] at h'
  exact sub_eq_zero.mp h'

theorem hasPhase_quotForm_iff_of_samePolar (hq : IsQuadraticForm q) (hq' : IsQuadraticForm q')
    (hp : SamePolar q q') {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q x = 0)
    (h' : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q' x = 0) (c : ZMod 8) :
    HasPhase (quotForm k q' hq' h') c ↔ HasPhase (quotForm k q hq h) c := by
  have heq : quotForm k q' hq' h' = quotForm k q hq h :=
    quotForm_eq_of_samePolar hq hq' hp hk h
  rw [heq]

end Refinement

/-! ## Sharpness of `k ≥ 1`: the two refinements of the hyperbolic form on `(ℤ/2)²` -/

section Sharpness

variable {A : Type*} [AddCommGroup A]

local instance : NeZero 2 := ⟨by norm_num⟩
local instance : Fact (1 < 2) := ⟨by norm_num⟩

/-- The half-integral value `a/2 ∈ ℝ/ℤ`. -/
noncomputable def qzHalf (a : ℤ) : QZ := (((a : ℝ) / 2 : ℝ) : QZ)

lemma qzHalf_eq_iff (a b : ℤ) : qzHalf a = qzHalf b ↔ (a : ZMod 2) = (b : ZMod 2) := by
  unfold qzHalf
  exact QZ.coe_div_eq_iff (by norm_num : (2 : ℕ) ≠ 0)

@[simp] lemma qzHalf_zero : qzHalf 0 = 0 := by
  unfold qzHalf
  simp

@[simp] lemma qzHalf_two : qzHalf 2 = 0 := by
  have h : qzHalf 2 = qzHalf 0 := (qzHalf_eq_iff 2 0).mpr (by decide)
  rw [h, qzHalf_zero]

@[simp] lemma qzHalf_one : qzHalf 1 = ((1 / 2 : ℝ) : QZ) := by
  unfold qzHalf
  norm_num

lemma qzHalf_add (a b : ℤ) : qzHalf a + qzHalf b = qzHalf (a + b) := by
  unfold qzHalf
  rw [← AddCircle.coe_add]
  congr 1
  push_cast
  ring

lemma qzHalf_neg (a : ℤ) : -qzHalf a = qzHalf (-a) := by
  have h : qzHalf a + qzHalf (-a) = 0 := by
    rw [qzHalf_add, add_neg_cancel, qzHalf_zero]
  symm
  rw [eq_neg_iff_add_eq_zero]
  simpa [add_comm] using h

lemma qzHalf_sub (a b : ℤ) : qzHalf a - qzHalf b = qzHalf (a - b) := by
  have h := qzHalf_add a (-b)
  rw [show a + -b = a - b by ring] at h
  rw [← h, sub_eq_add_neg, qzHalf_neg]

lemma qzHalf_sub_sub (a b c : ℤ) :
    qzHalf a - qzHalf b - qzHalf c = qzHalf (a - b - c) := by
  rw [qzHalf_sub, qzHalf_sub]

/-- `exp(2π i · 1) = 1` in `ℝ/ℤ`. -/
lemma cexp_one_QZ : cexp (((1 : ℝ) : QZ)) = 1 := by
  have h : ((1 : ℝ) : QZ) = ((0 : ℝ) : QZ) := by
    rw [QZ.coe_eq_iff]
    exact ⟨1, by norm_num⟩
  rw [h]
  simp

/-- `exp(2π i · (1/2)) = -1`. -/
lemma cexp_halfQZ : cexp (((2⁻¹ : ℝ) : QZ)) = -1 := by
  have h2 : cexp (((2⁻¹ : ℝ) : QZ)) * cexp (((2⁻¹ : ℝ) : QZ)) = 1 := by
    rw [← cexp_add]
    have hsum : (((2⁻¹ : ℝ) : QZ) + ((2⁻¹ : ℝ) : QZ)) = ((1 : ℝ) : QZ) := by
      rw [← AddCircle.coe_add]
      congr 1
      norm_num
    rw [hsum, cexp_one_QZ]
  have hne : cexp (((2⁻¹ : ℝ) : QZ)) ≠ 1 := by
    intro h
    have h0 := (cexp_eq_one_iff _).mp h
    have h0' : (((2⁻¹ : ℝ) : QZ)) = ((0 : ℝ) : QZ) := by simpa using h0
    rw [QZ.coe_eq_iff] at h0'
    obtain ⟨m, hm⟩ := h0'
    have hmR : (m : ℝ) = (1 / 2 : ℝ) := by
      have hhalf : ((2⁻¹ : ℝ)) = 1 / 2 := by norm_num
      linarith
    have hR : ((2 * m : ℤ) : ℝ) = 1 := by push_cast; linarith
    have hZ : 2 * m = 1 := by exact_mod_cast hR
    omega
  rcases mul_self_eq_one_iff.mp h2 with h | h
  · exact absurd h hne
  · exact h

lemma cexp_halfQZ' : cexp (((1 / 2 : ℝ) : QZ)) = -1 := by
  have h : ((1 / 2 : ℝ) : QZ) = ((2⁻¹ : ℝ) : QZ) := by norm_num
  rw [h]
  exact cexp_halfQZ

lemma zeta8_pow_four : zeta8 ^ 4 = -1 := by
  rw [zeta8_pow_eq_exp]
  have h : (4 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 8) = (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_mul_I]

/-- `x : ZMod 2` is `0` or `1`. -/
lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hx : x = ((x.val : ℕ) : ZMod 2) := (ZMod.natCast_zmod_val x).symm
  rw [hx]
  have hlt : x.val < 2 := ZMod.val_lt x
  interval_cases x.val
  · left; simp
  · right; simp

/-- The four elements of `(ℤ/2)²`. -/
lemma pair2_cases (x : ZMod 2 × ZMod 2) :
    x = (0, 0) ∨ x = (1, 0) ∨ x = (0, 1) ∨ x = (1, 1) := by
  rcases zmod2_eq_zero_or_one x.1 with h1 | h1 <;>
  rcases zmod2_eq_zero_or_one x.2 with h2 | h2
  · left; exact Prod.ext h1 h2
  · right; right; left; exact Prod.ext h1 h2
  · right; left; exact Prod.ext h1 h2
  · right; right; right; exact Prod.ext h1 h2

lemma mem_univ_four (x : ZMod 2 × ZMod 2) :
    x ∈ ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 2 × ZMod 2)) := by
  rcases pair2_cases x with rfl | rfl | rfl | rfl <;> simp

lemma univ_zmod2_prod :
    (Finset.univ : Finset (ZMod 2 × ZMod 2)) = {(0, 0), (1, 0), (0, 1), (1, 1)} := by
  refine Finset.ext fun x => ⟨fun _ => mem_univ_four x, fun _ => Finset.mem_univ x⟩

/-- The hyperbolic form `q₀(x₁,x₂) = x₁x₂/2` on `(ℤ/2)²` (the block `E₁`). -/
noncomputable def qHyp (x : ZMod 2 × ZMod 2) : QZ :=
  qzHalf ((x.1.val : ℤ) * (x.2.val : ℤ))

/-- The homomorphism `x ↦ x₁/2 + x₂/2` on `(ℤ/2)²`. -/
noncomputable def ellHom : (ZMod 2 × ZMod 2) →+ QZ where
  toFun x := qzHalf ((x.1.val : ℤ) + (x.2.val : ℤ))
  map_zero' := by simp
  map_add' := by
    intro x y
    show qzHalf (((x + y).1.val : ℤ) + ((x + y).2.val : ℤ)) =
      qzHalf ((x.1.val : ℤ) + (x.2.val : ℤ)) + qzHalf ((y.1.val : ℤ) + (y.2.val : ℤ))
    rw [qzHalf_add, qzHalf_eq_iff]
    push_cast
    simp only [Prod.fst_add, Prod.snd_add, ZMod.natCast_zmod_val]
    ring

/-- The second refinement `q₁(x₁,x₂) = (x₁x₂ + x₁ + x₂)/2` of the hyperbolic polar form. -/
noncomputable def qHyp' (x : ZMod 2 × ZMod 2) : QZ := qHyp x + ellHom x

lemma polar_qHyp (x y : ZMod 2 × ZMod 2) :
    polar qHyp x y =
      qzHalf ((x.1.val : ℤ) * (y.2.val : ℤ) + (x.2.val : ℤ) * (y.1.val : ℤ)) := by
  rcases pair2_cases x with rfl | rfl | rfl | rfl <;>
  rcases pair2_cases y with rfl | rfl | rfl | rfl <;>
  simp only [polar, qHyp, qzHalf_sub_sub, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk,
    Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one,
    ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one,
    mul_zero, zero_mul, zero_add, add_zero, mul_one, one_mul]
  all_goals exact (qzHalf_eq_iff _ _).mpr (by decide)

lemma isQuadraticForm_qHyp : IsQuadraticForm qHyp := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [qHyp]
  · intro x
    rcases pair2_cases x with rfl | rfl | rfl | rfl <;> simp [qHyp]
  · intro x y z
    rw [polar_qHyp, polar_qHyp, polar_qHyp, qzHalf_add]
    rcases pair2_cases x with rfl | rfl | rfl | rfl <;>
    rcases pair2_cases y with rfl | rfl | rfl | rfl <;>
    rcases pair2_cases z with rfl | rfl | rfl | rfl <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk,
      Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one,
      ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one,
      mul_zero, zero_mul, zero_add, add_zero, mul_one, one_mul]
    all_goals exact (qzHalf_eq_iff _ _).mpr (by decide)
  · intro x y z
    rw [polar_qHyp, polar_qHyp, polar_qHyp, qzHalf_add]
    rcases pair2_cases x with rfl | rfl | rfl | rfl <;>
    rcases pair2_cases y with rfl | rfl | rfl | rfl <;>
    rcases pair2_cases z with rfl | rfl | rfl | rfl <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk,
      Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one,
      ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one,
      mul_zero, zero_mul, zero_add, add_zero, mul_one, one_mul]
    all_goals exact (qzHalf_eq_iff _ _).mpr (by decide)

lemma qzHalf_one_ne_zero : qzHalf 1 ≠ 0 := by
  intro h
  have h' : qzHalf 1 = qzHalf 0 := by rw [qzHalf_zero]; exact h
  have h'' : ((1 : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2) := (qzHalf_eq_iff 1 0).mp h'
  exact absurd h'' (by decide)

lemma isNonDegenerate_qHyp : IsNonDegenerate qHyp := by
  intro x hx
  rcases pair2_cases x with rfl | rfl | rfl | rfl
  · rfl
  · exfalso
    have h := hx (0, 1)
    rw [polar_qHyp] at h
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one,
      ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one,
      mul_zero, zero_mul, zero_add, add_zero, mul_one, one_mul] at h
    exact qzHalf_one_ne_zero h
  · exfalso
    have h := hx (1, 0)
    rw [polar_qHyp] at h
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one,
      ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one,
      mul_zero, zero_mul, zero_add, add_zero, mul_one, one_mul] at h
    exact qzHalf_one_ne_zero h
  · exfalso
    have h := hx (1, 0)
    rw [polar_qHyp] at h
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one,
      ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one,
      mul_zero, zero_mul, zero_add, add_zero, mul_one, one_mul] at h
    exact qzHalf_one_ne_zero h

lemma isFiniteMetricGroup_qHyp : IsFiniteMetricGroup qHyp :=
  ⟨isQuadraticForm_qHyp, isNonDegenerate_qHyp⟩

lemma polar_add_hom {q : A → QZ} (hq : IsQuadraticForm q) (ℓ : A →+ QZ) (x y : A) :
    polar (fun z => q z + ℓ z) x y = polar q x y := by
  simp only [polar, map_add]
  abel

lemma isQuadraticForm_add_hom {q : A → QZ} (hq : IsQuadraticForm q) (ℓ : A →+ QZ)
    (hℓ : ∀ x, ℓ (-x) = ℓ x) :
    IsQuadraticForm (fun z => q z + ℓ z) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hq.map_zero]
  · intro x
    show q (-x) + ℓ (-x) = q x + ℓ x
    rw [hq.map_neg, hℓ x]
  · intro x y z
    rw [polar_add_hom hq ℓ (x + y) z, polar_add_hom hq ℓ x z, polar_add_hom hq ℓ y z]
    exact hq.polar_add_left x y z
  · intro x y z
    rw [polar_add_hom hq ℓ x (y + z), polar_add_hom hq ℓ x y, polar_add_hom hq ℓ x z]
    exact hq.polar_add_right x y z

lemma isNonDegenerate_add_hom {q : A → QZ} (hq : IsQuadraticForm q)
    (hnd : IsNonDegenerate q) (ℓ : A →+ QZ) :
    IsNonDegenerate (fun z => q z + ℓ z) := by
  intro x hx
  apply hnd x
  intro y
  have := hx y
  rwa [polar_add_hom hq ℓ x y] at this

lemma neg_eq_self_zmod2_prod (x : ZMod 2 × ZMod 2) : -x = x := by
  rcases pair2_cases x with rfl | rfl | rfl | rfl <;> decide

lemma ellHom_neg : ∀ x : ZMod 2 × ZMod 2, ellHom (-x) = ellHom x := by
  intro x
  rw [neg_eq_self_zmod2_prod x]

lemma isQuadraticForm_qHyp' : IsQuadraticForm qHyp' :=
  isQuadraticForm_add_hom isQuadraticForm_qHyp ellHom ellHom_neg

lemma isNonDegenerate_qHyp' : IsNonDegenerate qHyp' :=
  isNonDegenerate_add_hom isQuadraticForm_qHyp isNonDegenerate_qHyp ellHom

lemma isFiniteMetricGroup_qHyp' : IsFiniteMetricGroup qHyp' :=
  ⟨isQuadraticForm_qHyp', isNonDegenerate_qHyp'⟩

lemma samePolar_qHyp_qHyp' : SamePolar qHyp qHyp' := by
  intro x y
  exact (polar_add_hom isQuadraticForm_qHyp ellHom x y).symm

lemma qHyp_00 : qHyp (0, 0) = 0 := by
  show qzHalf (((0 : ZMod 2).val : ℤ) * ((0 : ZMod 2).val : ℤ)) = 0
  simp [qzHalf_zero]

lemma qHyp_10 : qHyp (1, 0) = 0 := by
  show qzHalf (((1 : ZMod 2).val : ℤ) * ((0 : ZMod 2).val : ℤ)) = 0
  simp [qzHalf_zero]

lemma qHyp_01 : qHyp (0, 1) = 0 := by
  show qzHalf (((0 : ZMod 2).val : ℤ) * ((1 : ZMod 2).val : ℤ)) = 0
  simp [qzHalf_zero]

lemma qHyp_11 : qHyp (1, 1) = ((1 / 2 : ℝ) : QZ) := by
  show qzHalf (((1 : ZMod 2).val : ℤ) * ((1 : ZMod 2).val : ℤ)) = _
  have h : ((1 : ZMod 2).val : ℤ) * ((1 : ZMod 2).val : ℤ) = 1 := by decide
  rw [h]
  exact qzHalf_one

lemma ellHom_00 : ellHom (0, 0) = 0 := by
  change qzHalf (((0 : ZMod 2).val : ℤ) + ((0 : ZMod 2).val : ℤ)) = 0
  simp [qzHalf_zero]

lemma ellHom_10 : ellHom (1, 0) = ((1 / 2 : ℝ) : QZ) := by
  change qzHalf (((1 : ZMod 2).val : ℤ) + ((0 : ZMod 2).val : ℤ)) = _
  have h : ((1 : ZMod 2).val : ℤ) + ((0 : ZMod 2).val : ℤ) = 1 := by decide
  rw [h]
  exact qzHalf_one

lemma ellHom_01 : ellHom (0, 1) = ((1 / 2 : ℝ) : QZ) := by
  change qzHalf (((0 : ZMod 2).val : ℤ) + ((1 : ZMod 2).val : ℤ)) = _
  have h : ((0 : ZMod 2).val : ℤ) + ((1 : ZMod 2).val : ℤ) = 1 := by decide
  rw [h]
  exact qzHalf_one

lemma ellHom_11 : ellHom (1, 1) = 0 := by
  change qzHalf (((1 : ZMod 2).val : ℤ) + ((1 : ZMod 2).val : ℤ)) = 0
  have h : ((1 : ZMod 2).val : ℤ) + ((1 : ZMod 2).val : ℤ) = 2 := by decide
  rw [h]
  exact qzHalf_two

lemma gaussSum_qHyp : gaussSum qHyp = 2 := by
  rw [gaussSum, univ_zmod2_prod]
  simp [qHyp_00, qHyp_10, qHyp_01, qHyp_11, cexp_halfQZ, cexp_halfQZ']
  norm_num

lemma gaussSum_qHyp' : gaussSum qHyp' = -2 := by
  rw [gaussSum, univ_zmod2_prod]
  simp [qHyp', qHyp_00, qHyp_10, qHyp_01, qHyp_11, ellHom_00, ellHom_10, ellHom_01,
    ellHom_11, cexp_halfQZ, cexp_halfQZ']
  norm_num

lemma card_prod_zmod2 : Fintype.card (ZMod 2 × ZMod 2) = 4 := by
  simp [Fintype.card_prod, ZMod.card]

lemma sqrt_four_c : ((Real.sqrt (((4 : ℕ) : ℝ)) : ℝ) : ℂ) = 2 := by
  have h : Real.sqrt (((4 : ℕ) : ℝ)) = 2 := by
    rw [show (((4 : ℕ) : ℝ)) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact_mod_cast h

lemma tau_qHyp : tau qHyp = 1 := by
  rw [tau, gaussSum_qHyp, card_prod_zmod2]
  change (2 : ℂ) / ((Real.sqrt (((4 : ℕ) : ℝ)) : ℝ) : ℂ) = 1
  rw [sqrt_four_c]
  norm_num

lemma tau_qHyp' : tau qHyp' = -1 := by
  rw [tau, gaussSum_qHyp', card_prod_zmod2]
  change (-2 : ℂ) / ((Real.sqrt (((4 : ℕ) : ℝ)) : ℝ) : ℂ) = -1
  rw [sqrt_four_c]
  norm_num

lemma hasPhase_qHyp : HasPhase qHyp 0 := by
  rw [HasPhase, tau_qHyp]
  simp

lemma hasPhase_qHyp' : HasPhase qHyp' 4 := by
  rw [HasPhase, tau_qHyp']
  have h4 : ((4 : ZMod 8).val) = 4 := by decide
  rw [h4, zeta8_pow_four]

/-- **Sharpness of the hypothesis `k ≥ 1`**: there exist two quadratic refinements of
the same non-degenerate polar form on `(ℤ/2)²` with different Gauss-sum phases
`c = σ₀` (namely `0 ≠ 4`). -/
theorem sharpness_at_zero :
    ∃ (q q' : (ZMod 2 × ZMod 2) → QZ),
      IsFiniteMetricGroup q ∧ IsFiniteMetricGroup q' ∧ SamePolar q q' ∧
        HasPhase q 0 ∧ HasPhase q' 4 ∧ ¬ HasPhase q' 0 := by
  refine ⟨qHyp, qHyp', isFiniteMetricGroup_qHyp, isFiniteMetricGroup_qHyp',
    samePolar_qHyp_qHyp', hasPhase_qHyp, hasPhase_qHyp', ?_⟩
  intro h
  have h04 : (4 : ZMod 8) = 0 :=
    hasPhase_unique isFiniteMetricGroup_qHyp' hasPhase_qHyp' h
  exact absurd h04 (by decide)

end Sharpness

end PaperA

#print axioms PaperA.tauN_congr
#print axioms PaperA.tauN_orth
#print axioms PaperA.tauN_eq_zero_of_mem
#print axioms PaperA.tauN_mul_star
#print axioms PaperA.tauN_mul_star_of_vanishes
#print axioms PaperA.tauN_eq_zero_or_mul_star
#print axioms PaperA.tau2pow_eq_zero_or_mul_star
#print axioms PaperA.two_nsmul_refinement_sub
#print axioms PaperA.refinement_sub_two_pow_nsmul
#print axioms PaperA.tauN_eq_of_two_dvd
#print axioms PaperA.tau2pow_eq_of_samePolar
#print axioms PaperA.hasSigma_iff_of_samePolar
#print axioms PaperA.tau2pow_neg
#print axioms PaperA.hasSigma_neg
#print axioms PaperA.hasSigma_orth
#print axioms PaperA.tau2pow_eq_zero_iff_of_samePolar
#print axioms PaperA.quotForm_eq_of_samePolar
#print axioms PaperA.hasPhase_quotForm_iff_of_samePolar
#print axioms PaperA.cexp_halfQZ
#print axioms PaperA.zeta8_pow_four
#print axioms PaperA.polar_qHyp
#print axioms PaperA.isQuadraticForm_qHyp
#print axioms PaperA.isNonDegenerate_qHyp
#print axioms PaperA.isFiniteMetricGroup_qHyp'
#print axioms PaperA.samePolar_qHyp_qHyp'
#print axioms PaperA.gaussSum_qHyp
#print axioms PaperA.gaussSum_qHyp'
#print axioms PaperA.hasPhase_qHyp
#print axioms PaperA.hasPhase_qHyp'
#print axioms PaperA.sharpness_at_zero
