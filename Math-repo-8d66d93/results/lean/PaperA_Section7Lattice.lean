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

namespace PaperA

open scoped Classical

open Matrix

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


end PaperA

namespace PaperA

open scoped Classical
open Matrix

/-- The phase predicate for a nonzero higher Gauss sum: `τ_{2^k}(q) = R ζ₈^c`
with `R > 0` (Paper A §7, definition of `σ_k`). -/
def HasTau2powPhase {A : Type*} [AddCommGroup A] [Fintype A] (k : ℕ) (q : A → QZ)
    (c : ZMod 8) : Prop :=
  ∃ R : ℝ, 0 < R ∧ tau2pow k q = (R : ℂ) * zeta8 ^ c.val

lemma zeta8_ne_zero' : zeta8 ≠ 0 := by
  intro h
  have h8 := zeta8_pow_eight
  rw [h] at h8
  norm_num at h8

lemma norm_zeta8 : ‖zeta8‖ = 1 := by
  have hz : zeta8 = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := by
    rw [zeta8]
    congr 1
    push_cast
    ring
  rw [hz]
  exact Complex.norm_exp_ofReal_mul_I (Real.pi / 4)

/-- Paper A §7, Theorem "Quotient forms": the finite higher Gauss-sum phase
`σ_k(A,q)=c` equals the Gauss-sum phase of the descended form `q̃_k` on
`A/A[2^k]`.  Here this is proved unconditionally from `τ_{2^k}(q)=R ζ₈^c`
(the descent hypothesis follows from `τ_{2^k}(q) ≠ 0`). -/
theorem hasPhase_quotForm_of_hasTau2powPhase {A : Type*} [AddCommGroup A] [Fintype A]
    {q : A → QZ} (hq : IsFiniteMetricGroup q) {k : ℕ} {c : ZMod 8}
    (hσ : HasTau2powPhase k q c) :
    ∃ h : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q x = 0,
      HasPhase (quotForm k q hq.1 h) c := by
  obtain ⟨R, hRpos, hτ⟩ := hσ
  have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast hRpos.ne'
  have hne : tau2pow k q ≠ 0 := by
    rw [hτ]
    exact mul_ne_zero hRne (pow_ne_zero _ zeta8_ne_zero')
  have h : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q x = 0 :=
    (tau2pow_ne_zero_iff k q hq).mp hne
  refine ⟨h, ?_⟩
  set C : ℂ := (Fintype.card (twoTorsion A k) : ℂ) *
    (Real.sqrt (Fintype.card (A ⧸ twoTorsion A k)) : ℂ) with hCdef
  set Cr : ℝ := (Fintype.card (twoTorsion A k) : ℝ) *
    Real.sqrt (Fintype.card (A ⧸ twoTorsion A k)) with hCrdef
  have hCrpos : 0 < Cr := by
    have h1 : (0 : ℝ) < (Fintype.card (twoTorsion A k) : ℝ) := by
      exact_mod_cast (Fintype.card_pos (α := twoTorsion A k))
    have h2 : (0 : ℝ) < (Fintype.card (A ⧸ twoTorsion A k) : ℝ) := by
      exact_mod_cast (Fintype.card_pos (α := A ⧸ twoTorsion A k))
    exact mul_pos h1 (Real.sqrt_pos.mpr h2)
  have hCeq : C = ((Cr : ℝ) : ℂ) := by
    rw [hCdef, hCrdef]
    push_cast
    ring
  have hqQ : IsFiniteMetricGroup (quotForm k q hq.1 h) :=
    isFiniteMetricGroup_quotForm k q hq h
  have hEq : (R : ℂ) * zeta8 ^ c.val = C * tau (quotForm k q hq.1 h) := by
    rw [← hτ]
    exact tau2pow_eq_card_mul_sqrt_mul_tau k q hq h
  have hnorm := congrArg (fun z : ℂ => ‖z‖) hEq
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos,
    norm_pow, norm_zeta8, one_pow, mul_one, hCeq, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hCrpos, norm_tau hqQ] at hnorm
  have hCR : C = (R : ℂ) := by
    rw [hCeq, ← hnorm]
  unfold HasPhase
  have hEqR : (R : ℂ) * zeta8 ^ c.val = (R : ℂ) * tau (quotForm k q hq.1 h) := by
    rw [hEq, hCR]
  exact (mul_left_cancel₀ hRne hEqR).symm

/-- Converse direction: a phase of the quotient form `q̃_k` on `A/A[2^k]` gives
the higher Gauss-sum phase `σ_k(A,q)` with the positive normalisation
`|A[2^k]| √|A/A[2^k]|`. -/
theorem hasTau2powPhase_of_hasPhase_quotForm {A : Type*} [AddCommGroup A] [Fintype A]
    {q : A → QZ} (hq : IsFiniteMetricGroup q) {k : ℕ}
    (h : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q x = 0) {c : ZMod 8}
    (hc : HasPhase (quotForm k q hq.1 h) c) :
    HasTau2powPhase k q c := by
  refine ⟨(Fintype.card (twoTorsion A k) : ℝ) *
      Real.sqrt (Fintype.card (A ⧸ twoTorsion A k)), ?_, ?_⟩
  · have h1 : (0 : ℝ) < (Fintype.card (twoTorsion A k) : ℝ) := by
      exact_mod_cast (Fintype.card_pos (α := twoTorsion A k))
    have h2 : (0 : ℝ) < (Fintype.card (A ⧸ twoTorsion A k) : ℝ) := by
      exact_mod_cast (Fintype.card_pos (α := A ⧸ twoTorsion A k))
    exact mul_pos h1 (Real.sqrt_pos.mpr h2)
  · rw [tau2pow_eq_card_mul_sqrt_mul_tau k q hq h]
    unfold HasPhase at hc
    rw [hc]
    push_cast
    ring

/-- Paper A §7 Theorem "Quotient forms": the finite higher phase `σ_k(A,q)` is
equivalent to the existence of a phase of the descended quotient form on
`A/A[2^k]`. -/
theorem hasTau2powPhase_iff_exists_hasPhase_quotForm {A : Type*} [AddCommGroup A] [Fintype A]
    {q : A → QZ} (hq : IsFiniteMetricGroup q) {k : ℕ} {c : ZMod 8} :
    HasTau2powPhase k q c ↔
      ∃ h : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q x = 0,
        HasPhase (quotForm k q hq.1 h) c := by
  constructor
  · intro hσ
    exact hasPhase_quotForm_of_hasTau2powPhase hq hσ
  · rintro ⟨h, hc⟩
    exact hasTau2powPhase_of_hasPhase_quotForm hq h hc

/-- Positive definiteness of the real quadratic form of an even Gram matrix. -/
def EvenPosDef {n : ℕ} (D : EvenGram n) : Prop :=
  ∀ v : Fin n → ℝ, v ≠ 0 →
    0 < ∑ i : Fin n, ∑ j : Fin n, (D.G i j : ℝ) * v i * v j

/-- Theorem C1 (existence half), in semantic form: every finite metric group is
isometric to the discriminant form of an even positive definite lattice. -/
def TheoremC1PosDef : Prop :=
  ∀ {A : Type} [AddCommGroup A] [Fintype A] (q : A → QZ), IsFiniteMetricGroup q →
    ∃ (n : ℕ) (D : EvenGram n), EvenPosDef D ∧ Isometric (discForm D) q

/-- Milgram's congruence for even positive definite lattices, in semantic form:
the phase of the discriminant form equals the rank modulo `8`. -/
def MilgramPosDef : Prop :=
  ∀ (n : ℕ) (D : EvenGram n), EvenPosDef D → HasPhase (discForm D) (n : ZMod 8)

/-- **Paper A §7, Theorem "Quotient forms", lattice-realisation sentence**:
if a finite metric group has finite higher Gauss-sum phase `σ_k(A,q) = c`, then
the descended quotient form `q̃_k` on `A/A[2^k]` is realised by an even positive
definite lattice of rank congruent to `c` modulo `8`.

The two open inputs are carried as explicit hypotheses: `TheoremC1PosDef` (the
existence half of Theorem C1) and `MilgramPosDef` (Milgram's congruence for even
positive definite lattices). -/
theorem thm_quot_lattice_realisation
    (hC1 : TheoremC1PosDef) (hmil : MilgramPosDef)
    {A : Type} [AddCommGroup A] [Fintype A] {q : A → QZ} (hq : IsFiniteMetricGroup q)
    {k : ℕ} {c : ZMod 8} (hσ : HasTau2powPhase k q c) :
    ∃ (h : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q x = 0)
      (n : ℕ) (D : EvenGram n),
      EvenPosDef D ∧ (n : ZMod 8) = c ∧
        ∃ e : discGroup D ≃+ (A ⧸ twoTorsion A k),
          ∀ v : discGroup D, quotForm k q hq.1 h (e v) = discForm D v := by
  obtain ⟨hvan, hPhaseQ⟩ := hasPhase_quotForm_of_hasTau2powPhase hq hσ
  have hqQ : IsFiniteMetricGroup (quotForm k q hq.1 hvan) :=
    isFiniteMetricGroup_quotForm k q hq hvan
  obtain ⟨n, D, hpos, hiso⟩ := hC1 (quotForm k q hq.1 hvan) hqQ
  obtain ⟨e, he⟩ := hiso
  have hPhaseD : HasPhase (discForm D) (n : ZMod 8) := hmil n D hpos
  have hPhaseQn : HasPhase (quotForm k q hq.1 hvan) (n : ZMod 8) :=
    hasPhase_congr e he hPhaseD
  have hnc : (n : ZMod 8) = c := hasPhase_unique hqQ hPhaseQn hPhaseQ
  exact ⟨hvan, n, D, hpos, hnc, e, he⟩

/-- Corollary: the rank of any even positive definite lattice realising `q̃_k`
is congruent to `σ_k` modulo `8`, so in particular is unique modulo `8`. -/
theorem rank_congruent_sigma
    (_hC1 : TheoremC1PosDef) (hmil : MilgramPosDef)
    {A : Type} [AddCommGroup A] [Fintype A] {q : A → QZ} (hq : IsFiniteMetricGroup q)
    {k : ℕ} {c : ZMod 8} (hσ : HasTau2powPhase k q c)
    (hvan : ∀ x ∈ twoTorsion A k, (2 ^ k : ℕ) • q x = 0)
    (n : ℕ) (D : EvenGram n) (hpos : EvenPosDef D)
    (hiso : Isometric (discForm D) (quotForm k q hq.1 hvan)) :
    (n : ZMod 8) = c := by
  have hqQ : IsFiniteMetricGroup (quotForm k q hq.1 hvan) :=
    isFiniteMetricGroup_quotForm k q hq hvan
  obtain ⟨_, hPhaseQ⟩ := hasPhase_quotForm_of_hasTau2powPhase hq hσ
  obtain ⟨e, he⟩ := hiso
  have hPhaseD : HasPhase (discForm D) (n : ZMod 8) := hmil n D hpos
  have hPhaseQn : HasPhase (quotForm k q hq.1 hvan) (n : ZMod 8) :=
    hasPhase_congr e he hPhaseD
  exact hasPhase_unique hqQ hPhaseQn hPhaseQ

end PaperA

#print axioms PaperA.hasPhase_quotForm_of_hasTau2powPhase
#print axioms PaperA.hasTau2powPhase_of_hasPhase_quotForm
#print axioms PaperA.hasTau2powPhase_iff_exists_hasPhase_quotForm
#print axioms PaperA.thm_quot_lattice_realisation
#print axioms PaperA.rank_congruent_sigma
