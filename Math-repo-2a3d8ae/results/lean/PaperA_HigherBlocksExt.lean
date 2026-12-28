/-
  Paper A, §7: higher Gauss sums, quotient forms, block formulas and obstructions.

  Self-contained Lean 4 file (imports Mathlib only).

  Part 1 (base, from `PaperA_QuotientForms.lean`): the §2 API of
  `PaperA_Core.lean` (value group `QZ = ℝ/ℤ`, quadratic forms, non-degeneracy,
  Gauss sums, phase `HasPhase`) and the paper's Theorem "Quotient forms"
  (Paper A §7, `thm:quot`):

    τ_{2^k}(q) ≠ 0  ↔  2^k q vanishes on A[2^k];

  in that case q̃_k(x̄) = 2^k q(x) is a well-defined non-degenerate finite
  metric form on Ã_k = A / A[2^k], functorial under isometries and
  anti-isometries and monoidal, with

    τ_{2^k}(q) = |A[2^k]| · √|Ã_k| · τ(q̃_k),     c(Ã_k, q̃_k) = σ_k(A,q).

  Part 2 (new): the §7 "Block formulas" for the 2-primary Wall--Durfee blocks:
  * `tau2pow_Cform_lt`: τ_{2^k}(C_r(t)) = √(2^{r+k}) ζ₈^{t+4(r-k)ε(t)} for 0 ≤ k < r;
    `tau2pow_Cform_eq_zero`: τ_{2^r}(C_r(t)) = 0;
    `tau2pow_Cform_gt`: τ_{2^k}(C_r(t)) = 2^r for k > r;
    phases `hasTau2powPhase_Cform_lt` / `_gt` (σ_k = t+4(r-k)ε(t) resp. 0);
  * `tau2pow_Eform`: τ_{2^k}(E_r) = 2^{r+min(k,r)}, phase `hasTau2powPhase_Eform` 0;
  * `tau2pow_Fform_le`: τ_{2^k}(F_r) = (-2)^{r+k} for k ≤ r,
    `tau2pow_Fform_gt`: τ_{2^k}(F_r) = 2^{2r} for k > r, with phases
    `hasTau2powPhase_Fform_le` / `_gt` (4(r-k) mod 8 resp. 0).
  It also proves the reduction `tau2pow_Oform`:
  τ_{2^j}(O(p,k,u)) = gaussSum(O(p,k,2^j u)).

  Part 3 (new): the §7 "Obstructions to a natural graded family":
  * infinite values: `infinite_value_obstruction`;
  * anti-isometry: `Fform_two_anti`, `tau2pow_Fform_two`, `hasTau2powPhase_Fform_two`,
    `no_anti_invariant_integer_signature`;
  * additivity: `isometric_O311_sq_O312_sq`, `hasTau2powPhase_Oform_311/312`,
    `isometric_C3_one_sq_C3_five_sq`, `hasTau2powPhase_Cform_3_1/3_5`;
  * order-12 class `A₀`: `tau2pow_zero_qA0`, `tau2pow_one_qA0`,
    `tau2pow_qA0_even/odd`, `hasTau2powPhase_qA0_zero/even/odd`,
    `normSq_tau2pow_zero_qA0`, `normSq_tau2pow_qA0_ge_two`.

  Not formalised: the condensation-failure examples (obstruction 2), the
  lattice-realisation sentence, the odd-prime block phases (their reduction is
  `tau2pow_Oform`), minimality of order 16, the quotient-form identification for
  `A₀`, and the completeness census.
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


namespace PaperA

/-! ## Prerequisites copied from the Paper A §2/§3 API (kept self-contained) -/

/-- `cexp` of a rational `a/N` is the standard additive character `ZMod N → ℂ`. -/
lemma cexp_div_eq_stdAddChar {N : ℕ} [NeZero N] (a : ℤ) :
    cexp (((a : ℝ) / (N : ℝ) : ℝ) : QZ) = ZMod.stdAddChar (a : ZMod N) := by
  rw [ZMod.stdAddChar_coe, cexp, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1
  push_cast
  field_simp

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

end PaperA

namespace PaperA
/-- The `E_r` block: `xy / 2^r` on `(ZMod (2^r))^2` (Paper A, Prop. 2.2). -/
noncomputable def Eform (r : ℕ) (p : ZMod (2 ^ r) × ZMod (2 ^ r)) : QZ :=
  ((((p.1.val : ℤ) * (p.2.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ r) : QZ)

/-- The `F_r` block: `(x^2 + xy + y^2) / 2^r` on `(ZMod (2^r))^2` (Paper A, Prop. 2.2). -/
noncomputable def Fform (r : ℕ) (p : ZMod (2 ^ r) × ZMod (2 ^ r)) : QZ :=
  (((((p.1.val : ℤ) ^ 2 + (p.1.val : ℤ) * (p.2.val : ℤ) + (p.2.val : ℤ) ^ 2 : ℤ) : ℝ) /
    ((2 : ℝ) ^ r)) : QZ)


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






lemma cexp_F (r : ℕ) (p : ZMod (2^r) × ZMod (2^r)) :
    cexp (Fform r p) =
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



lemma gaussSum_F_eq (r : ℕ) :
    gaussSum (Fform r) =
      ∑ a ∈ Finset.range (2^r), ∑ b ∈ Finset.range (2^r), qexp r a b := by
  haveI : NeZero (2^r) := ⟨pow_ne_zero r (by norm_num)⟩
  change (∑ p : ZMod (2^r) × ZMod (2^r), cexp (Fform r p)) = _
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



lemma gaussSum_F_zero : gaussSum (Fform 0) = 1 := by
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

lemma gaussSum_F_one : gaussSum (Fform 1) = -2 := by
  rw [gaussSum_F_eq 1]
  simp only [qexp_one_eq]
  change (∑ x ∈ Finset.range 2, ∑ y ∈ Finset.range 2, (-1:ℂ)^(x^2 + x*y + y^2)) = -2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma gaussSum_F_recurrence (r : ℕ) (hr : 2 ≤ r) :
    gaussSum (Fform r) = 4 * gaussSum (Fform (r-2)) := by
  rw [gaussSum_F_eq r, gaussSum_F_eq (r-2), GF_recurrence_sum r hr]

lemma gaussSum_F_val (r : ℕ) : gaussSum (Fform r) = (-2 : ℂ)^r := by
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
    tau (Fform r) = (-1 : ℂ) ^ r := by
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






lemma cexp_E (r : ℕ) (p : ZMod (2^r) × ZMod (2^r)) :
    cexp (Eform r p) = ZMod.stdAddChar (N := 2^r) (p.1 * p.2) := by
  show cexp (((((p.1.val : ℤ) * (p.2.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ r) : ℝ) : QZ) = _
  rw [show (((2 : ℝ) ^ r)) = ((2 ^ r : ℕ) : ℝ) by push_cast; ring]
  rw [cexp_div_eq_stdAddChar]
  congr 1
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem tau_E_block (r : ℕ) (hr : 1 ≤ r) :
    tau (Eform r) = 1 := by
  haveI : NeZero (2^r) := ⟨pow_ne_zero r (by norm_num)⟩
  have hgauss : gaussSum (Eform r) = (2^r : ℂ) := by
    change (∑ p : ZMod (2^r) × ZMod (2^r), cexp (Eform r p)) = (2^r : ℂ)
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






lemma cexp_C (r : ℕ) (t : ℤ) (x : ZMod (2^r)) :
    cexp (Cform r t x) =
      ZMod.stdAddChar (N := 2^(r+1)) ((t * (x.val : ℤ)^2 : ℤ) : ZMod (2^(r+1))) := by
  show cexp (((((t * (x.val : ℤ)^2 : ℤ) : ℝ) / ((2:ℝ)^(r+1)) : ℝ) : QZ)) = _
  rw [show ((2:ℝ)^(r+1)) = ((2^(r+1) : ℕ) : ℝ) by push_cast; ring]
  rw [cexp_div_eq_stdAddChar]

noncomputable def cexpC (r : ℕ) (t : ℤ) (x : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((t * (x : ℤ)^2 : ℤ) : ℂ) / ((2^(r+1) : ℕ) : ℂ))

lemma gaussSum_C_eq (r : ℕ) (t : ℤ) :
    gaussSum (Cform r t) =
      ∑ x ∈ Finset.range (2^r), cexpC r t x := by
  haveI : NeZero (2^(r+1)) := ⟨pow_ne_zero (r+1) (by norm_num)⟩
  change (∑ x : ZMod (2^r), cexp (Cform r t x)) = _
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
    gaussSum (Cform r t) = 2 * gaussSum (Cform (r-2) t) := by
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



lemma tau_C_step (r : ℕ) (hr : 3 ≤ r) (t : ℤ) (ht : Odd t) :
    tau (Cform r t) = tau (Cform (r-2) t) := by
  rw [tau, tau, gaussSum_C_recurrence r hr t ht]
  change 2 * gaussSum (Cform (r-2) t) / (Real.sqrt (Fintype.card (ZMod (2^r)) : ℝ) : ℂ)
    = gaussSum (Cform (r-2) t) / (Real.sqrt (Fintype.card (ZMod (2^(r-2))) : ℝ) : ℂ)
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



def eps2 (t : ℤ) : ℕ := if t % 8 = 1 ∨ t % 8 = 7 then 0 else 1

lemma gaussSum_C_one (t : ℤ) :
    gaussSum (Cform 1 t) = 1 + Complex.exp (Real.pi * Complex.I * (t : ℂ) / 2) := by
  rw [gaussSum_C_eq 1 t]
  simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  unfold cexpC
  norm_num
  congr 1
  push_cast
  ring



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
    tau (Cform 1 t) = zeta8 ^ ((t + 4 * (1 : ℤ) * (eps2 t : ℤ)) % 8).toNat := by
  have htau : tau (Cform 1 t)
      = (1 + Complex.exp (Real.pi * Complex.I * (t : ℂ) / 2)) / (Real.sqrt 2 : ℂ) := by
    rw [tau, gaussSum_C_one t]
    have hcard : Fintype.card (ZMod (2^1)) = 2 := by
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



lemma gaussSum_C_two (t : ℤ) (ht : Odd t) :
    gaussSum (Cform 2 t) = 2 * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / 8) := by
  rw [gaussSum_C_eq 2 t]
  rw [show (2:ℕ)^2 = 4 by norm_num]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [cexpC_two_zero, cexpC_two_one, cexpC_two_two t ht, cexpC_two_three]
  ring

lemma tau_C_two (t : ℤ) (ht : Odd t) :
    tau (Cform 2 t) = zeta8 ^ ((t + 4 * (2 : ℤ) * (eps2 t : ℤ)) % 8).toNat := by
  have htau : tau (Cform 2 t) = zeta8 ^ ((t % 8).toNat) := by
    rw [tau, gaussSum_C_two t ht]
    have hcard : Fintype.card (ZMod (2^2)) = 4 := by
      exact ZMod.card (2^2)
    rw [hcard]
    norm_num
    rw [exp_two_pi_I_div_eight_eq_zeta8_pow]
  rw [htau]
  congr 1
  have h : (t + 4 * (2 : ℤ) * (eps2 t : ℤ)) = t + 8 * (eps2 t : ℤ) := by ring
  rw [h, Int.add_mul_emod_self_left]



theorem tau_C_block (r : ℕ) (hr : 1 ≤ r) (t : ℤ) (ht : Odd t) :
    tau (Cform r t) = zeta8 ^ ((t + 4 * (r : ℤ) * (eps2 t : ℤ)) % 8).toNat := by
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

/-! ## Paper A §7: higher Gauss-sum block evaluations

We prove the "Block formulas" paragraph of Paper A §7:
the values of `τ_{2^k}(C_r(t))`, `τ_{2^k}(E_r)`, `τ_{2^k}(F_r)` for all `k ≥ 0`,
and the resulting phases `σ_k` (in `ZMod 8`, or `∞` when the sum vanishes). -/

/-- The phase predicate for a nonzero higher Gauss sum: `τ_{2^k}(q) = R ζ₈^c` with `R > 0`. -/
def HasTau2powPhase {A : Type*} [AddCommGroup A] [Fintype A] (k : ℕ) (q : A → QZ)
    (c : ZMod 8) : Prop :=
  ∃ R : ℝ, 0 < R ∧ tau2pow k q = (R : ℂ) * zeta8 ^ c.val

/-- Scaling by a natural number in `ℝ/ℤ` with denominator `2^K`. -/
lemma QZ.nsmul_coe_div2 (n : ℕ) (u : ℤ) (K : ℕ) :
    n • ((((u : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) =
      (((((u * (n : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) := by
  simpa using QZ.nsmul_coe_div n u 2 K

/-- Scaling a rational by a power of two in `ℝ/ℤ`. -/
lemma QZ.coe_div_two_pow_mul {a : ℤ} {m k : ℕ} :
    ((((a * (2 ^ k : ℕ) : ℤ) : ℝ) / ((2 : ℝ) ^ (m + k))) : QZ)
      = ((((a : ℤ) : ℝ) / ((2 : ℝ) ^ m)) : QZ) := by
  rw [QZ.coe_eq_iff]
  refine ⟨0, ?_⟩
  have hpow : ((2 : ℝ) ^ (m + k)) = ((2 : ℝ) ^ m) * ((2 : ℝ) ^ k) := by rw [pow_add]
  have hne : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
  have hnem : ((2 : ℝ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
  have hcast : (((a * (2 ^ k : ℕ) : ℤ) : ℝ)) = (a : ℝ) * ((2 : ℝ) ^ k) := by push_cast; ring
  rw [hcast, hpow]
  field_simp
  ring

/-- A rational whose numerator is divisible by the denominator is zero in `ℝ/ℤ`. -/
lemma QZ.coe_div_two_pow_eq_zero_of_le {a : ℤ} {K n : ℕ} (hn : K ≤ n) :
    ((((a * (2 ^ n : ℕ) : ℤ) : ℝ) / ((2 : ℝ) ^ K) : ℝ) : QZ) = 0 := by
  change ((((a * (2 ^ n : ℕ) : ℤ) : ℝ) / ((2 : ℝ) ^ K) : ℝ) : QZ) = ((0 : ℝ) : QZ)
  rw [QZ.coe_eq_iff]
  refine ⟨a * (2 ^ (n - K) : ℕ), ?_⟩
  have hpow : ((2 : ℝ) ^ n) = ((2 : ℝ) ^ K) * ((2 : ℝ) ^ (n - K)) := by
    rw [← pow_add]; congr 1; omega
  have hne : ((2 : ℝ) ^ K) ≠ 0 := pow_ne_zero K (by norm_num)
  have hcast : (((a * (2 ^ n : ℕ) : ℤ) : ℝ)) = (a : ℝ) * ((2 : ℝ) ^ n) := by push_cast; ring
  rw [hcast, hpow]
  push_cast
  field_simp
  ring

/-- A function periodic with period `2^s` sums over `range (2^(s+k))` to `2^k` times its
sum over `range (2^s)`. -/
lemma sum_range_period_two_pow_mul (s k : ℕ) (F : ℕ → ℂ)
    (h : ∀ x : ℕ, F (x + 2 ^ s) = F x) :
    ∑ x ∈ Finset.range (2 ^ (s + k)), F x
      = (2 ^ k : ℕ) * ∑ y ∈ Finset.range (2 ^ s), F y := by
  have hper : ∀ m x : ℕ, F (x + m * 2 ^ s) = F x := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ihm =>
      intro x
      have hstep : x + (m + 1) * 2 ^ s = (x + m * 2 ^ s) + 2 ^ s := by ring
      rw [hstep, h, ihm]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show s + (k + 1) = (s + k) + 1 by omega]
    rw [show 2 ^ ((s + k) + 1) = 2 ^ (s + k) + 2 ^ (s + k) by rw [pow_succ]; ring]
    rw [Finset.sum_range_add]
    have hshift : ∑ x ∈ Finset.range (2 ^ (s + k)), F (2 ^ (s + k) + x)
        = ∑ x ∈ Finset.range (2 ^ (s + k)), F x := by
      apply Finset.sum_congr rfl
      intro x _
      have hpk : 2 ^ (s + k) = 2 ^ k * 2 ^ s := by rw [pow_add]; ring
      have hx : 2 ^ (s + k) + x = x + 2 ^ k * 2 ^ s := by rw [hpk]; ring
      rw [hx, hper (2 ^ k) x]
    rw [hshift, ih]
    push_cast
    ring

/-- Periodicity reduction of a sum over `ZMod (2^r)` to a sum over `ZMod (2^s)`, `s ≤ r`. -/
lemma sum_ZMod_period_two_pow (r s : ℕ) (hs : s ≤ r) (f : ZMod (2 ^ r) → ℂ)
    (h : ∀ x : ZMod (2 ^ r), f (x + ((2 ^ s : ℕ) : ZMod (2 ^ r))) = f x) :
    ∑ x : ZMod (2 ^ r), f x
      = (2 ^ (r - s) : ℕ) * ∑ y : ZMod (2 ^ s), f ((y.val : ℕ) : ZMod (2 ^ r)) := by
  haveI : NeZero (2 ^ r) := ⟨pow_ne_zero r (by norm_num)⟩
  haveI : NeZero (2 ^ s) := ⟨pow_ne_zero s (by norm_num)⟩
  rw [sum_ZMod_eq_sum_range (2 ^ r) f,
    sum_ZMod_eq_sum_range (2 ^ s) (fun y : ZMod (2 ^ s) => f ((y.val : ℕ) : ZMod (2 ^ r)))]
  have hcast : ∀ n ∈ Finset.range (2 ^ s),
      f ((((n : ZMod (2 ^ s)).val : ℕ) : ZMod (2 ^ r))) = f ((n : ℕ) : ZMod (2 ^ r)) := by
    intro n hn
    rw [ZMod.val_natCast_of_lt (n := 2 ^ s) (a := n) (Finset.mem_range.mp hn)]
  rw [Finset.sum_congr rfl hcast]
  have hrange : Finset.range (2 ^ r) = Finset.range (2 ^ (s + (r - s))) := by
    rw [show s + (r - s) = r by omega]
  rw [hrange]
  rw [sum_range_period_two_pow_mul s (r - s) (fun n : ℕ => f ((n : ℕ) : ZMod (2 ^ r))) ?_]
  · intro x
    have hx : ((x + 2 ^ s : ℕ) : ZMod (2 ^ r))
        = (x : ZMod (2 ^ r)) + ((2 ^ s : ℕ) : ZMod (2 ^ r)) := by push_cast; ring
    rw [hx, h]

/-! ### The `C_r(t)` block -/

/-- Scaling `C_r(t)` by `2^k` lands on the smaller block `C_{r-k}(t)` on residues `< 2^{r-k}`. -/
lemma nsmul_Cform_eq_Cform_sub (r k : ℕ) (hk : 1 ≤ k) (hkr : k < r) (t : ℤ)
    (n : ℕ) (hn : n < 2 ^ (r - k)) :
    (2 ^ k : ℕ) • Cform r t ((n : ℕ) : ZMod (2 ^ r))
      = Cform (r - k) t ((n : ℕ) : ZMod (2 ^ (r - k))) := by
  have hvalr : (((n : ℕ) : ZMod (2 ^ r)).val : ℕ) = n := by
    rw [ZMod.val_natCast_of_lt]
    calc n < 2 ^ (r - k) := hn
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hvals : (((n : ℕ) : ZMod (2 ^ (r - k))).val : ℕ) = n :=
    ZMod.val_natCast_of_lt hn
  unfold Cform
  rw [QZ.nsmul_coe_div2]
  rw [hvalr, hvals]
  have hK : r + 1 = (r - k + 1) + k := by omega
  rw [hK]
  exact QZ.coe_div_two_pow_mul

/-- Periodicity of `2^k • C_r(t)` under addition of `2^{r-k}`. -/
lemma Cform_smul_period (r k : ℕ) (hk : 1 ≤ k) (hkr : k < r) (t : ℤ) (x : ZMod (2 ^ r)) :
    (2 ^ k : ℕ) • Cform r t (x + ((2 ^ (r - k) : ℕ) : ZMod (2 ^ r)))
      = (2 ^ k : ℕ) • Cform r t x := by
  have hr : 1 ≤ r := by omega
  have hq := isQuadraticForm_C_block r hr t
  have hstep := hq.quad_add x ((2 ^ (r - k) : ℕ) : ZMod (2 ^ r))
  rw [hstep, smul_add, smul_add]
  have hvalh : ((((2 ^ (r - k) : ℕ) : ZMod (2 ^ r))).val : ℤ) = ((2 ^ (r - k) : ℕ) : ℤ) := by
    have hlt : 2 ^ (r - k) < 2 ^ r := Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact_mod_cast ZMod.val_natCast_of_lt (n := 2 ^ r) (a := 2 ^ (r - k)) hlt
  have h1 : (2 ^ k : ℕ) • Cform r t ((2 ^ (r - k) : ℕ) : ZMod (2 ^ r)) = 0 := by
    unfold Cform
    rw [QZ.nsmul_coe_div2, hvalh]
    rw [show t * ((2 ^ (r - k) : ℕ) : ℤ) ^ 2 * ((2 ^ k : ℕ) : ℤ)
        = t * (2 ^ (2 * (r - k) + k) : ℕ) by push_cast; ring]
    exact QZ.coe_div_two_pow_eq_zero_of_le (a := t) (K := r + 1) (n := 2 * (r - k) + k) (by omega)
  have h2 : (2 ^ k : ℕ) • polar (Cform r t) x ((2 ^ (r - k) : ℕ) : ZMod (2 ^ r)) = 0 := by
    rw [polar_C_block r hr t x ((2 ^ (r - k) : ℕ) : ZMod (2 ^ r)), hvalh]
    rw [QZ.nsmul_coe_div2]
    rw [show t * (x.val : ℤ) * ((2 ^ (r - k) : ℕ) : ℤ) * ((2 ^ k : ℕ) : ℤ)
        = (t * (x.val : ℤ)) * (2 ^ r : ℕ) by
      push_cast
      have h2pow : (2 : ℤ) ^ (r - k) * 2 ^ k = (2 : ℤ) ^ r := by
        rw [← pow_add, show r - k + k = r by omega]
      calc t * ↑x.val * 2 ^ (r - k) * 2 ^ k
          = t * ↑x.val * ((2 : ℤ) ^ (r - k) * 2 ^ k) := by ring
        _ = t * ↑x.val * (2 : ℤ) ^ r := by rw [h2pow]
        _ = (t * ↑x.val) * 2 ^ r := by ring]
    exact QZ.coe_div_two_pow_eq_zero_of_le (a := t * (x.val : ℤ)) (K := r) (n := r) (le_refl r)
  rw [h1, h2, add_zero, add_zero]

/-- Reduction of `τ_{2^k}(C_r(t))` for `1 ≤ k < r` to the `k = 0` evaluation of `C_{r-k}(t)`. -/
theorem tau2pow_Cform_reduction (r k : ℕ) (hk : 1 ≤ k) (hkr : k < r) (t : ℤ) :
    tau2pow k (Cform r t) = ((2 ^ k : ℕ) : ℂ) * gaussSum (Cform (r - k) t) := by
  haveI : NeZero (2 ^ r) := ⟨pow_ne_zero r (by norm_num)⟩
  unfold tau2pow
  rw [sum_ZMod_period_two_pow r (r - k) (Nat.sub_le r k)
    (fun x : ZMod (2 ^ r) => cexp ((2 ^ k : ℕ) • Cform r t x)) ?_]
  · have hg : ∑ y : ZMod (2 ^ (r - k)),
        cexp ((2 ^ k : ℕ) • Cform r t ((y.val : ℕ) : ZMod (2 ^ r)))
          = gaussSum (Cform (r - k) t) := by
      unfold gaussSum
      apply Finset.sum_congr rfl
      intro y _
      rw [nsmul_Cform_eq_Cform_sub r k hk hkr t y.val (ZMod.val_lt y), ZMod.natCast_zmod_val]
    rw [hg]
    have hsub : r - (r - k) = k := by omega
    rw [hsub]
  · intro x
    rw [Cform_smul_period r k hk hkr t x]

/-- `τ_1(C_r(t)) = gaussSum(C_r(t)) = 2^{r/2} ζ₈^{t + 4 r ε(t)}`. -/
lemma gaussSum_Cform_eq (s : ℕ) (hs : 1 ≤ s) (t : ℤ) (ht : Odd t) :
    gaussSum (Cform s t) =
      (((Real.sqrt (((2 ^ s : ℕ) : ℝ)) : ℝ) : ℂ)) *
        zeta8 ^ ((t + 4 * (s : ℤ) * (eps2 t : ℤ)) % 8).toNat := by
  have h := tau_C_block s hs t ht
  unfold tau at h
  have hcard : Fintype.card (ZMod (2 ^ s)) = 2 ^ s := ZMod.card _
  rw [hcard] at h
  have hpos : 0 < ((2 ^ s : ℕ) : ℝ) := by positivity
  have hne : ((Real.sqrt (((2 ^ s : ℕ) : ℝ)) : ℝ) : ℂ) ≠ 0 := by
    have := Real.sqrt_pos.mpr hpos
    exact_mod_cast (ne_of_gt this)
  rw [← h]
  field_simp

/-! ### The `C_r(t)` block: final formulas and phases -/

/-- **Paper A §7, block formula**: for `0 ≤ k < r`, `t` odd,
`τ_{2^k}(C_r(t)) = 2^{(r+k)/2} ζ₈^{t + 4(r-k)ε(t)}`. -/
theorem tau2pow_Cform_lt (r k : ℕ) (hr : 1 ≤ r) (hkr : k < r) (t : ℤ) (ht : Odd t) :
    tau2pow k (Cform r t) =
      (((Real.sqrt (((2 ^ (r + k) : ℕ) : ℝ)) : ℝ) : ℂ)) *
        zeta8 ^ ((t + 4 * ((r - k : ℕ) : ℤ) * (eps2 t : ℤ)) % 8).toNat := by
  by_cases hk : k = 0
  · subst hk
    rw [tau2pow_zero]
    exact gaussSum_Cform_eq r hr t ht
  · have hk1 : 1 ≤ k := by omega
    rw [tau2pow_Cform_reduction r k hk1 hkr t, gaussSum_Cform_eq (r - k) (by omega) t ht]
    have hsqrt : Real.sqrt (((2 ^ (r + k) : ℕ) : ℝ))
        = (2 ^ k : ℝ) * Real.sqrt (((2 ^ (r - k) : ℕ) : ℝ)) := by
      have hpow : ((2 ^ (r + k) : ℕ) : ℝ)
          = ((2 ^ k : ℝ) ^ 2) * ((2 ^ (r - k) : ℕ) : ℝ) := by
        have h : 2 ^ (r + k) = 2 ^ k * 2 ^ k * 2 ^ (r - k) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [h]; push_cast; ring
      rw [hpow, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [hsqrt]
    push_cast
    ring

/-- **Paper A §7, block formula**: the phase `σ_k(C_r(t)) = t + 4(r-k)ε(t)` for `0 ≤ k < r`. -/
theorem hasTau2powPhase_Cform_lt (r k : ℕ) (hr : 1 ≤ r) (hkr : k < r) (t : ℤ) (ht : Odd t) :
    HasTau2powPhase k (Cform r t)
      (((t + 4 * ((r - k : ℕ) : ℤ) * (eps2 t : ℤ)) : ℤ) : ZMod 8) := by
  refine ⟨Real.sqrt (((2 ^ (r + k) : ℕ) : ℝ)), Real.sqrt_pos.mpr (by positivity), ?_⟩
  rw [tau2pow_Cform_lt r k hr hkr t ht]
  congr 1
  have hval : ((((t + 4 * ((r - k : ℕ) : ℤ) * (eps2 t : ℤ)) : ℤ) : ZMod 8)).val
      = ((t + 4 * ((r - k : ℕ) : ℤ) * (eps2 t : ℤ)) % 8).toNat := by
    have h := ZMod.val_intCast (n := 8) (t + 4 * ((r - k : ℕ) : ℤ) * (eps2 t : ℤ))
    omega
  rw [hval]

/-- **Paper A §7, block formula**: `τ_{2^k}(C_r(t)) = 2^r` for `k > r`. -/
theorem tau2pow_Cform_gt (r k : ℕ) (hkr : r < k) (t : ℤ) :
    tau2pow k (Cform r t) = ((2 ^ r : ℕ) : ℂ) := by
  unfold tau2pow
  have h1 : ∀ x : ZMod (2 ^ r), cexp ((2 ^ k : ℕ) • Cform r t x) = 1 := by
    intro x
    rw [cexp_eq_one_iff]
    unfold Cform
    rw [QZ.nsmul_coe_div2]
    rw [show t * (x.val : ℤ) ^ 2 * ((2 ^ k : ℕ) : ℤ)
        = (t * (x.val : ℤ) ^ 2) * (2 ^ k : ℕ) by ring]
    exact QZ.coe_div_two_pow_eq_zero_of_le (a := t * (x.val : ℤ) ^ 2) (K := r + 1) (n := k) (by omega)
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [ZMod.card]

/-- **Paper A §7, block formula**: the phase `σ_k(C_r(t)) = 0` for `k > r`. -/
theorem hasTau2powPhase_Cform_gt (r k : ℕ) (hkr : r < k) (t : ℤ) :
    HasTau2powPhase k (Cform r t) 0 := by
  refine ⟨(2 ^ r : ℝ), by positivity, ?_⟩
  rw [tau2pow_Cform_gt r k hkr t]
  simp

/-! ### The `E_r` block -/

/-- `2^r • E_r = 0`: all values of `E_r` have denominator `2^r`. -/
lemma nsmul_Eform_self (r : ℕ) (p : ZMod (2 ^ r) × ZMod (2 ^ r)) :
    (2 ^ r : ℕ) • Eform r p = 0 := by
  unfold Eform
  rw [QZ.nsmul_coe_div2]
  exact QZ.coe_div_two_pow_eq_zero_of_le (a := (p.1.val : ℤ) * (p.2.val : ℤ))
    (K := r) (n := r) (le_refl r)

/-- If `n • q` vanishes identically then so does `n • polar q`. -/
lemma nsmul_polar_eq_zero_of_nsmul_form_eq_zero {A : Type*} [AddCommGroup A] {n : ℕ}
    {q : A → QZ} (h : ∀ x, n • q x = 0) (x y : A) : n • polar q x y = 0 := by
  simp [polar, smul_sub, h]

/-- Periodicity of `2^k • E_r` in the first variable, period `2^{r-k}`. -/
lemma Eform_smul_period_fst (r k : ℕ) (hk : 1 ≤ k) (hkr : k < r) (x y : ZMod (2 ^ r)) :
    (2 ^ k : ℕ) • Eform r (x + ((2 ^ (r - k) : ℕ) : ZMod (2 ^ r)), y)
      = (2 ^ k : ℕ) • Eform r (x, y) := by
  have hpow : (2 : ZMod (2 ^ r)) ^ (r - k) * (2 : ZMod (2 ^ r)) ^ k = 0 := by
    rw [← pow_add, show r - k + k = r by omega]
    have h2 : (2 : ZMod (2 ^ r)) ^ r = ((2 ^ r : ℕ) : ZMod (2 ^ r)) := by push_cast; ring
    rw [h2, ZMod.natCast_self]
  unfold Eform
  rw [QZ.nsmul_coe_div2, QZ.nsmul_coe_div2]
  rw [QZ.coe_div_two_pow_eq_iff (K := r)]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  linear_combination (y : ZMod (2 ^ r)) * hpow

/-- Periodicity of `2^k • E_r` in the second variable, period `2^{r-k}`. -/
lemma Eform_smul_period_snd (r k : ℕ) (hk : 1 ≤ k) (hkr : k < r) (x y : ZMod (2 ^ r)) :
    (2 ^ k : ℕ) • Eform r (x, y + ((2 ^ (r - k) : ℕ) : ZMod (2 ^ r)))
      = (2 ^ k : ℕ) • Eform r (x, y) := by
  have hpow : (2 : ZMod (2 ^ r)) ^ (r - k) * (2 : ZMod (2 ^ r)) ^ k = 0 := by
    rw [← pow_add, show r - k + k = r by omega]
    have h2 : (2 : ZMod (2 ^ r)) ^ r = ((2 ^ r : ℕ) : ZMod (2 ^ r)) := by push_cast; ring
    rw [h2, ZMod.natCast_self]
  unfold Eform
  rw [QZ.nsmul_coe_div2, QZ.nsmul_coe_div2]
  rw [QZ.coe_div_two_pow_eq_iff (K := r)]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  linear_combination (x : ZMod (2 ^ r)) * hpow

/-- Scaling `E_r` by `2^k` lands on `E_{r-k}` on small residues. -/
lemma nsmul_Eform_eq_Eform_sub (r k : ℕ) (hk : 1 ≤ k) (hkr : k < r) (m n : ℕ)
    (hm : m < 2 ^ (r - k)) (hn : n < 2 ^ (r - k)) :
    (2 ^ k : ℕ) • Eform r ((m : ℕ), (n : ℕ)) = Eform (r - k) ((m : ℕ), (n : ℕ)) := by
  have hvalm : ((((m : ℕ), (n : ℕ)) : ZMod (2 ^ r) × ZMod (2 ^ r)).1.val : ℕ) = m := by
    rw [ZMod.val_natCast_of_lt]
    calc m < 2 ^ (r - k) := hm
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hvaln : ((((m : ℕ), (n : ℕ)) : ZMod (2 ^ r) × ZMod (2 ^ r)).2.val : ℕ) = n := by
    rw [ZMod.val_natCast_of_lt]
    calc n < 2 ^ (r - k) := hn
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hvalm' : (((m : ℕ) : ZMod (2 ^ (r - k))).val : ℕ) = m := ZMod.val_natCast_of_lt hm
  have hvaln' : (((n : ℕ) : ZMod (2 ^ (r - k))).val : ℕ) = n := ZMod.val_natCast_of_lt hn
  unfold Eform
  rw [QZ.nsmul_coe_div2]
  simp only [Prod.fst, Prod.snd, hvalm, hvaln, hvalm', hvaln']
  conv_lhs => rw [show r = (r - k) + k by omega]
  exact QZ.coe_div_two_pow_mul

/-- `gaussSum(E_r) = 2^r`. -/
lemma gaussSum_Eform_eq (s : ℕ) (hs : 1 ≤ s) : gaussSum (Eform s) = ((2 ^ s : ℕ) : ℂ) := by
  have h := tau_E_block s hs
  unfold tau at h
  have hcard : Fintype.card (ZMod (2 ^ s) × ZMod (2 ^ s)) = 2 ^ s * 2 ^ s := by simp [ZMod.card]
  rw [hcard] at h
  have hsqrt : Real.sqrt (((2 ^ s * 2 ^ s : ℕ)) : ℝ) = (2 ^ s : ℝ) := by
    rw [show (((2 ^ s * 2 ^ s : ℕ)) : ℝ) = ((2 ^ s : ℝ)) ^ 2 by push_cast; ring]
    exact Real.sqrt_sq (by positivity)
  have hne : ((Real.sqrt (((2 ^ s * 2 ^ s : ℕ)) : ℝ)) : ℂ) ≠ 0 := by
    rw [hsqrt]
    exact_mod_cast (pow_ne_zero s (by norm_num : (2 : ℕ) ≠ 0))
  field_simp at h
  rw [h, hsqrt]
  push_cast
  ring

/-- Reduction of `τ_{2^k}(E_r)` for `1 ≤ k < r` to `gaussSum(E_{r-k})`. -/
theorem tau2pow_Eform_reduction (r k : ℕ) (hk : 1 ≤ k) (hkr : k < r) :
    tau2pow k (Eform r) =
      ((2 ^ k : ℕ) : ℂ) * ((2 ^ k : ℕ) : ℂ) * gaussSum (Eform (r - k)) := by
  haveI : NeZero (2 ^ r) := ⟨pow_ne_zero r (by norm_num)⟩
  unfold tau2pow
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x : ZMod (2 ^ r),
      ∑ y : ZMod (2 ^ r), cexp ((2 ^ k : ℕ) • Eform r (x, y))
        = ((2 ^ k : ℕ) : ℂ) * ∑ v : ZMod (2 ^ (r - k)),
            cexp ((2 ^ k : ℕ) • Eform r (x, ((v.val : ℕ) : ZMod (2 ^ r)))) := by
    intro x
    rw [sum_ZMod_period_two_pow r (r - k) (Nat.sub_le r k)
      (fun y : ZMod (2 ^ r) => cexp ((2 ^ k : ℕ) • Eform r (x, y))) ?_]
    · have hsub : r - (r - k) = k := by omega
      rw [hsub]
    · intro y
      rw [Eform_smul_period_snd r k hk hkr x y]
  simp_rw [hinner]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner2 : ∀ v : ZMod (2 ^ (r - k)),
      ∑ x : ZMod (2 ^ r),
          cexp ((2 ^ k : ℕ) • Eform r (x, ((v.val : ℕ) : ZMod (2 ^ r))))
        = ((2 ^ k : ℕ) : ℂ) * ∑ u : ZMod (2 ^ (r - k)),
            cexp ((2 ^ k : ℕ) • Eform r (((u.val : ℕ) : ZMod (2 ^ r)),
              ((v.val : ℕ) : ZMod (2 ^ r)))) := by
    intro v
    rw [sum_ZMod_period_two_pow r (r - k) (Nat.sub_le r k)
      (fun x : ZMod (2 ^ r) =>
        cexp ((2 ^ k : ℕ) • Eform r (x, ((v.val : ℕ) : ZMod (2 ^ r))))) ?_]
    · have hsub : r - (r - k) = k := by omega
      rw [hsub]
    · intro x
      rw [Eform_smul_period_fst r k hk hkr x ((v.val : ℕ) : ZMod (2 ^ r))]
  simp_rw [hinner2]
  rw [← Finset.mul_sum]
  have hg : ∑ v : ZMod (2 ^ (r - k)), ∑ u : ZMod (2 ^ (r - k)),
      cexp ((2 ^ k : ℕ) • Eform r (((u.val : ℕ) : ZMod (2 ^ r)),
        ((v.val : ℕ) : ZMod (2 ^ r)))) = gaussSum (Eform (r - k)) := by
    unfold gaussSum
    rw [Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    rw [nsmul_Eform_eq_Eform_sub r k hk hkr a.val b.val (ZMod.val_lt a) (ZMod.val_lt b),
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hg]
  push_cast
  ring

/-- **Paper A §7, block formula**: `τ_{2^k}(E_r) = 2^{r+min(k,r)}` for `r ≥ 1`. -/
theorem tau2pow_Eform (r k : ℕ) (hr : 1 ≤ r) :
    tau2pow k (Eform r) = ((2 ^ (r + min k r) : ℕ) : ℂ) := by
  rcases lt_or_ge k r with hlt | hge
  · rcases Nat.eq_zero_or_pos k with hk0 | hk
    · subst hk0
      rw [tau2pow_zero, min_eq_left (Nat.zero_le r)]
      exact gaussSum_Eform_eq r hr
    · rw [tau2pow_Eform_reduction r k hk hlt, gaussSum_Eform_eq (r - k) (by omega),
        min_eq_left (le_of_lt hlt)]
      have h : r = (r - k) + k := by omega
      conv_rhs => rw [h]
      push_cast
      ring
  · rw [min_eq_right hge]
    unfold tau2pow
    have h1 : ∀ p : ZMod (2 ^ r) × ZMod (2 ^ r), cexp ((2 ^ k : ℕ) • Eform r p) = 1 := by
      intro p
      rw [cexp_eq_one_iff]
      unfold Eform
      rw [QZ.nsmul_coe_div2]
      exact QZ.coe_div_two_pow_eq_zero_of_le
        (a := (p.1.val : ℤ) * (p.2.val : ℤ)) (K := r) (n := k) hge
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcard : Fintype.card (ZMod (2 ^ r) × ZMod (2 ^ r)) = 2 ^ (2 * r) := by
      simp only [Fintype.card_prod, ZMod.card]
      rw [two_mul, pow_add]
    rw [hcard]
    push_cast
    ring

/-- **Paper A §7, block formula**: `σ_k(E_r) = 0` for all `k ≥ 0` (`r ≥ 1`). -/
theorem hasTau2powPhase_Eform (r k : ℕ) (hr : 1 ≤ r) :
    HasTau2powPhase k (Eform r) 0 := by
  refine ⟨(2 ^ (r + min k r) : ℝ), by positivity, ?_⟩
  rw [tau2pow_Eform r k hr]
  simp

/-! ### The `F_r` block -/

lemma zeta8_pow_four : zeta8 ^ 4 = -1 := by
  rw [zeta8_pow_eq_exp]
  have h : ((4 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 8) = Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

/-- `ζ₈^{4n} = (-1)^n` for `n : ℕ`, written with `4n ∈ ZMod 8`. -/
lemma zeta8_pow_four_mul (n : ℕ) :
    zeta8 ^ ((4 : ZMod 8) * (n : ZMod 8)).val = (-1 : ℂ) ^ n := by
  have hval : ((4 : ZMod 8) * (n : ZMod 8)).val = (4 * n) % 8 := by
    have h : (4 : ZMod 8) * (n : ZMod 8) = ((4 * n : ℕ) : ZMod 8) := by push_cast; ring
    rw [h, ZMod.val_natCast]
  rw [hval]
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h0 : (4 * n) % 8 = 0 := by omega
    rw [h0, pow_zero, hm, show m + m = 2 * m by ring, pow_mul]
    norm_num
  · have h4 : (4 * n) % 8 = 4 := by omega
    rw [h4, zeta8_pow_four, hm, show 2 * m + 1 = 2 * m + 1 by ring, pow_add, pow_mul]
    norm_num

/-- `2^r • F_r = 0`: all values of `F_r` have denominator `2^r`. -/
lemma nsmul_Fform_self (r : ℕ) (p : ZMod (2 ^ r) × ZMod (2 ^ r)) :
    (2 ^ r : ℕ) • Fform r p = 0 := by
  unfold Fform
  rw [QZ.nsmul_coe_div2]
  exact QZ.coe_div_two_pow_eq_zero_of_le
    (a := (p.1.val : ℤ) ^ 2 + (p.1.val : ℤ) * (p.2.val : ℤ) + (p.2.val : ℤ) ^ 2)
    (K := r) (n := r) (le_refl r)

/-- Periodicity of `2^k • F_r` in the first variable, period `2^{r-k}`. -/
lemma Fform_smul_period_fst (r k : ℕ) (hk : 1 ≤ k) (hkr : k < r) (x y : ZMod (2 ^ r)) :
    (2 ^ k : ℕ) • Fform r (x + ((2 ^ (r - k) : ℕ) : ZMod (2 ^ r)), y)
      = (2 ^ k : ℕ) • Fform r (x, y) := by
  have hpow : (2 : ZMod (2 ^ r)) ^ (r - k) * (2 : ZMod (2 ^ r)) ^ k = 0 := by
    rw [← pow_add, show r - k + k = r by omega]
    have h2 : (2 : ZMod (2 ^ r)) ^ r = ((2 ^ r : ℕ) : ZMod (2 ^ r)) := by push_cast; ring
    rw [h2, ZMod.natCast_self]
  unfold Fform
  rw [QZ.nsmul_coe_div2, QZ.nsmul_coe_div2]
  rw [QZ.coe_div_two_pow_eq_iff (K := r)]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  linear_combination (2 * x + (2 : ZMod (2 ^ r)) ^ (r - k) + y) * hpow

/-- Periodicity of `2^k • F_r` in the second variable, period `2^{r-k}`. -/
lemma Fform_smul_period_snd (r k : ℕ) (hk : 1 ≤ k) (hkr : k < r) (x y : ZMod (2 ^ r)) :
    (2 ^ k : ℕ) • Fform r (x, y + ((2 ^ (r - k) : ℕ) : ZMod (2 ^ r)))
      = (2 ^ k : ℕ) • Fform r (x, y) := by
  have hpow : (2 : ZMod (2 ^ r)) ^ (r - k) * (2 : ZMod (2 ^ r)) ^ k = 0 := by
    rw [← pow_add, show r - k + k = r by omega]
    have h2 : (2 : ZMod (2 ^ r)) ^ r = ((2 ^ r : ℕ) : ZMod (2 ^ r)) := by push_cast; ring
    rw [h2, ZMod.natCast_self]
  unfold Fform
  rw [QZ.nsmul_coe_div2, QZ.nsmul_coe_div2]
  rw [QZ.coe_div_two_pow_eq_iff (K := r)]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  linear_combination (x + 2 * y + (2 : ZMod (2 ^ r)) ^ (r - k)) * hpow

/-- Scaling `F_r` by `2^k` lands on `F_{r-k}` on small residues. -/
lemma nsmul_Fform_eq_Fform_sub (r k : ℕ) (hk : 1 ≤ k) (hkr : k < r) (m n : ℕ)
    (hm : m < 2 ^ (r - k)) (hn : n < 2 ^ (r - k)) :
    (2 ^ k : ℕ) • Fform r ((m : ℕ), (n : ℕ)) = Fform (r - k) ((m : ℕ), (n : ℕ)) := by
  have hvalm : ((((m : ℕ), (n : ℕ)) : ZMod (2 ^ r) × ZMod (2 ^ r)).1.val : ℕ) = m := by
    rw [ZMod.val_natCast_of_lt]
    calc m < 2 ^ (r - k) := hm
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hvaln : ((((m : ℕ), (n : ℕ)) : ZMod (2 ^ r) × ZMod (2 ^ r)).2.val : ℕ) = n := by
    rw [ZMod.val_natCast_of_lt]
    calc n < 2 ^ (r - k) := hn
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hvalm' : (((m : ℕ) : ZMod (2 ^ (r - k))).val : ℕ) = m := ZMod.val_natCast_of_lt hm
  have hvaln' : (((n : ℕ) : ZMod (2 ^ (r - k))).val : ℕ) = n := ZMod.val_natCast_of_lt hn
  unfold Fform
  rw [QZ.nsmul_coe_div2]
  simp only [hvalm, hvaln, hvalm', hvaln']
  conv_lhs => rw [show r = (r - k) + k by omega]
  exact QZ.coe_div_two_pow_mul

/-- `gaussSum(F_r) = (-2)^r`. -/
lemma gaussSum_Fform_eq (s : ℕ) (hs : 1 ≤ s) : gaussSum (Fform s) = (-2 : ℂ) ^ s := by
  have h := tau_F_block s hs
  unfold tau at h
  have hcard : Fintype.card (ZMod (2 ^ s) × ZMod (2 ^ s)) = 2 ^ s * 2 ^ s := by simp [ZMod.card]
  rw [hcard] at h
  have hsqrt : Real.sqrt (((2 ^ s * 2 ^ s : ℕ)) : ℝ) = (2 ^ s : ℝ) := by
    rw [show (((2 ^ s * 2 ^ s : ℕ)) : ℝ) = ((2 ^ s : ℝ)) ^ 2 by push_cast; ring]
    exact Real.sqrt_sq (by positivity)
  have hne : ((Real.sqrt (((2 ^ s * 2 ^ s : ℕ)) : ℝ)) : ℂ) ≠ 0 := by
    rw [hsqrt]
    exact_mod_cast (pow_ne_zero s (by norm_num : (2 : ℕ) ≠ 0))
  field_simp at h
  rw [h, hsqrt]
  rw [show (-2 : ℂ) = (-1) * 2 by norm_num, mul_pow]
  push_cast
  ring

/-- Reduction of `τ_{2^k}(F_r)` for `1 ≤ k < r` to `gaussSum(F_{r-k})`. -/
theorem tau2pow_Fform_reduction (r k : ℕ) (hk : 1 ≤ k) (hkr : k < r) :
    tau2pow k (Fform r) =
      ((2 ^ k : ℕ) : ℂ) * ((2 ^ k : ℕ) : ℂ) * gaussSum (Fform (r - k)) := by
  haveI : NeZero (2 ^ r) := ⟨pow_ne_zero r (by norm_num)⟩
  unfold tau2pow
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x : ZMod (2 ^ r),
      ∑ y : ZMod (2 ^ r), cexp ((2 ^ k : ℕ) • Fform r (x, y))
        = ((2 ^ k : ℕ) : ℂ) * ∑ v : ZMod (2 ^ (r - k)),
            cexp ((2 ^ k : ℕ) • Fform r (x, ((v.val : ℕ) : ZMod (2 ^ r)))) := by
    intro x
    rw [sum_ZMod_period_two_pow r (r - k) (Nat.sub_le r k)
      (fun y : ZMod (2 ^ r) => cexp ((2 ^ k : ℕ) • Fform r (x, y))) ?_]
    · have hsub : r - (r - k) = k := by omega
      rw [hsub]
    · intro y
      rw [Fform_smul_period_snd r k hk hkr x y]
  simp_rw [hinner]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner2 : ∀ v : ZMod (2 ^ (r - k)),
      ∑ x : ZMod (2 ^ r),
          cexp ((2 ^ k : ℕ) • Fform r (x, ((v.val : ℕ) : ZMod (2 ^ r))))
        = ((2 ^ k : ℕ) : ℂ) * ∑ u : ZMod (2 ^ (r - k)),
            cexp ((2 ^ k : ℕ) • Fform r (((u.val : ℕ) : ZMod (2 ^ r)),
              ((v.val : ℕ) : ZMod (2 ^ r)))) := by
    intro v
    rw [sum_ZMod_period_two_pow r (r - k) (Nat.sub_le r k)
      (fun x : ZMod (2 ^ r) =>
        cexp ((2 ^ k : ℕ) • Fform r (x, ((v.val : ℕ) : ZMod (2 ^ r))))) ?_]
    · have hsub : r - (r - k) = k := by omega
      rw [hsub]
    · intro x
      rw [Fform_smul_period_fst r k hk hkr x ((v.val : ℕ) : ZMod (2 ^ r))]
  simp_rw [hinner2]
  rw [← Finset.mul_sum]
  have hg : ∑ v : ZMod (2 ^ (r - k)), ∑ u : ZMod (2 ^ (r - k)),
      cexp ((2 ^ k : ℕ) • Fform r (((u.val : ℕ) : ZMod (2 ^ r)),
        ((v.val : ℕ) : ZMod (2 ^ r)))) = gaussSum (Fform (r - k)) := by
    unfold gaussSum
    rw [Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    rw [nsmul_Fform_eq_Fform_sub r k hk hkr a.val b.val (ZMod.val_lt a) (ZMod.val_lt b),
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hg]
  push_cast
  ring

/-- **Paper A §7, block formula**: `τ_{2^k}(F_r) = (-2)^{r+k}` for `0 ≤ k ≤ r` (and in
particular `(-1)^{r-k} 2^{r+k}` for `k < r`). -/
theorem tau2pow_Fform_le (r k : ℕ) (hr : 1 ≤ r) (hkr : k ≤ r) :
    tau2pow k (Fform r) = (-2 : ℂ) ^ (r + k) := by
  rcases lt_or_eq_of_le hkr with hlt | heq
  · rcases Nat.eq_zero_or_pos k with hk0 | hk
    · subst hk0
      rw [tau2pow_zero, gaussSum_Fform_eq r hr, add_zero]
    · rw [tau2pow_Fform_reduction r k hk hlt, gaussSum_Fform_eq (r - k) (by omega)]
      have h4 : (((2 ^ k : ℕ) : ℂ) * ((2 ^ k : ℕ) : ℂ)) = (-2 : ℂ) ^ k * (-2) ^ k := by
        push_cast
        rw [← mul_pow, ← mul_pow]
        norm_num
      rw [h4, ← pow_add, ← pow_add]
      congr 1
      omega
  · rw [heq]
    unfold tau2pow
    have h1 : ∀ p : ZMod (2 ^ r) × ZMod (2 ^ r), cexp ((2 ^ r : ℕ) • Fform r p) = 1 := by
      intro p
      rw [cexp_eq_one_iff]
      unfold Fform
      rw [QZ.nsmul_coe_div2]
      rw [show ((p.1.val : ℤ) ^ 2 + (p.1.val : ℤ) * (p.2.val : ℤ) + (p.2.val : ℤ) ^ 2) * ((2 ^ r : ℕ) : ℤ)
          = ((p.1.val : ℤ) ^ 2 + (p.1.val : ℤ) * (p.2.val : ℤ) + (p.2.val : ℤ) ^ 2) * (2 ^ r : ℕ) by ring]
      exact QZ.coe_div_two_pow_eq_zero_of_le
        (a := (p.1.val : ℤ) ^ 2 + (p.1.val : ℤ) * (p.2.val : ℤ) + (p.2.val : ℤ) ^ 2)
        (K := r) (n := r) (le_refl r)
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcard : Fintype.card (ZMod (2 ^ r) × ZMod (2 ^ r)) = 2 ^ (2 * r) := by
      simp only [Fintype.card_prod, ZMod.card]
      rw [two_mul, pow_add]
    rw [hcard]
    rw [show (-2 : ℂ) = (-1) * 2 by norm_num, mul_pow]
    have hsign : (-1 : ℂ) ^ (r + r) = 1 := by
      rw [show r + r = 2 * r by ring, pow_mul]
      norm_num
    rw [hsign, one_mul, show r + r = 2 * r by ring]
    push_cast
    ring

/-- **Paper A §7, block formula**: `τ_{2^k}(F_r) = 2^{2r}` for `k > r` (`σ_k = 0`). -/
theorem tau2pow_Fform_gt (r k : ℕ) (hr : 1 ≤ r) (hkr : r < k) :
    tau2pow k (Fform r) = ((2 ^ (2 * r) : ℕ) : ℂ) := by
  unfold tau2pow
  have h1 : ∀ p : ZMod (2 ^ r) × ZMod (2 ^ r), cexp ((2 ^ k : ℕ) • Fform r p) = 1 := by
    intro p
    rw [cexp_eq_one_iff]
    unfold Fform
    rw [QZ.nsmul_coe_div2]
    exact QZ.coe_div_two_pow_eq_zero_of_le
      (a := (p.1.val : ℤ) ^ 2 + (p.1.val : ℤ) * (p.2.val : ℤ) + (p.2.val : ℤ) ^ 2)
      (K := r) (n := k) (by omega)
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcard : Fintype.card (ZMod (2 ^ r) × ZMod (2 ^ r)) = 2 ^ (2 * r) := by
    simp only [Fintype.card_prod, ZMod.card]
    rw [two_mul, pow_add]
  rw [hcard]

/-- **Paper A §7, block formula**: `σ_k(F_r) = 4` if `k < r` and `r - k` is odd, else `0`. -/
theorem hasTau2powPhase_Fform_le (r k : ℕ) (hr : 1 ≤ r) (hkr : k ≤ r) :
    HasTau2powPhase k (Fform r) ((4 : ZMod 8) * ((r - k : ℕ) : ZMod 8)) := by
  refine ⟨(2 ^ (r + k) : ℝ), by positivity, ?_⟩
  rw [tau2pow_Fform_le r k hr hkr]
  rw [zeta8_pow_four_mul (r - k)]
  rw [show (-2 : ℂ) = (-1) * 2 by norm_num, mul_pow]
  have hsign : (-1 : ℂ) ^ (r + k) = (-1) ^ (r - k) := by
    have : r + k = (r - k) + 2 * k := by omega
    rw [this, pow_add, pow_mul]
    norm_num
  rw [hsign]
  push_cast
  ring

/-- **Paper A §7, block formula**: `σ_k(F_r) = 0` for `k > r`. -/
theorem hasTau2powPhase_Fform_gt (r k : ℕ) (hr : 1 ≤ r) (hkr : r < k) :
    HasTau2powPhase k (Fform r) 0 := by
  refine ⟨(2 ^ (2 * r) : ℝ), by positivity, ?_⟩
  rw [tau2pow_Fform_gt r k hr hkr]
  simp

/-! ### Odd cyclic blocks `O(p,k,u)` and the §7 additivity obstruction -/

/-- The odd cyclic block `O(p,k,u) = (ZMod (p^k), u x² / p^k)` (Paper A §2). -/
noncomputable def Oform (p k : ℕ) (u : ℤ) (x : ZMod (p ^ k)) : QZ :=
  ((((u * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / ((p : ℝ) ^ k)) : QZ)

/-- Paper A §7, proof of the block formulas: `τ_{2^j}(O(p,k,u)) = gaussSum(O(p,k,2^j u))`
(equivalently `p^{k/2} τ(O(p,k,2^j u))`). -/
lemma tau2pow_Oform (p k : ℕ) [NeZero (p ^ k)] (u : ℤ) (j : ℕ) :
    tau2pow j (Oform p k u) = gaussSum (Oform p k (((2 ^ j : ℕ)) * u)) := by
  unfold tau2pow gaussSum
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  unfold Oform
  rw [QZ.nsmul_coe_div]
  congr 1
  push_cast
  ring

/-- `cexp` of a rational `a/n` equals `exp(2πi a/n)`. -/
lemma cexp_div_real (a n : ℝ) (hn : n ≠ 0) :
    cexp ((((a / n : ℝ)) : QZ))
      = Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (n : ℂ)) := by
  rw [cexp, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1
  push_cast
  field_simp

/-- `exp(2πi/3) = -1/2 + i√3/2`. -/
lemma exp_two_pi_I_div_three :
    Complex.exp (2 * Real.pi * Complex.I / 3) = -1/2 + Complex.I * (Real.sqrt 3 / 2) := by
  have h : 2 * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I]
  have hcos : Real.cos (2 * Real.pi / 3) = -1/2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [hcos, hsin]
  push_cast
  ring

lemma zeta8_sq : zeta8 ^ 2 = Complex.I := by
  rw [zeta8_pow_eq_exp]
  have h : ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 8) = (Real.pi / 2) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_div_two_mul_I]

lemma zeta8_pow_six : zeta8 ^ 6 = -Complex.I := by
  have h : zeta8 ^ 6 = zeta8 ^ 4 * zeta8 ^ 2 := by ring
  rw [h, zeta8_pow_four, zeta8_sq]
  ring

/-- `exp(2πi·8/3) = exp(2πi·2/3)`. -/
lemma exp_two_pi_I_eight_thirds :
    Complex.exp (2 * Real.pi * Complex.I * (8 : ℂ) / 3)
      = Complex.exp (2 * Real.pi * Complex.I * (2 : ℂ) / 3) := by
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨2, ?_⟩
  push_cast
  ring

/-- `exp(2πi·4/3) = exp(2πi/3)`. -/
lemma exp_two_pi_I_four_thirds :
    Complex.exp (2 * Real.pi * Complex.I * (4 : ℂ) / 3)
      = Complex.exp (2 * Real.pi * Complex.I / 3) := by
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨1, ?_⟩
  push_cast
  ring

/-- `exp(2πi·16/3) = exp(2πi/3)`. -/
lemma exp_two_pi_I_sixteen_thirds :
    Complex.exp (2 * Real.pi * Complex.I * (16 : ℂ) / 3)
      = Complex.exp (2 * Real.pi * Complex.I / 3) := by
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨5, ?_⟩
  push_cast
  ring

/-- Helper: value of a `2^j`-scaled `O(3,1,u)` at a natural residue. -/
lemma nsmul_Oform_31_eq (u : ℤ) (m : ℕ) (hm : m < 3) :
    (2 ^ 1 : ℕ) • Oform 3 1 u ((m : ℕ) : ZMod 3)
      = ((((2 * u * (m : ℤ) ^ 2 : ℤ) : ℝ) / (3 : ℝ) : ℝ) : QZ) := by
  unfold Oform
  rw [QZ.nsmul_coe_div]
  rw [ZMod.val_natCast_of_lt (n := 3) (a := m) hm]
  congr 1
  push_cast
  ring

/-- `τ_2(O(3,1,1)) = -i√3`, so `σ_1(O(3,1,1)) = 6`. -/
theorem tau2pow_Oform_311 :
    tau2pow 1 (Oform 3 1 1) = -Complex.I * (Real.sqrt 3 : ℂ) := by
  haveI : NeZero 3 := ⟨by norm_num⟩
  unfold tau2pow
  change ∑ x : ZMod 3, cexp ((2 ^ 1 : ℕ) • Oform 3 1 1 x) =
    -Complex.I * (Real.sqrt 3 : ℂ)
  rw [sum_ZMod_eq_sum_range 3
    (fun x : ZMod 3 => cexp ((2 ^ 1 : ℕ) • Oform 3 1 1 x))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h0 : cexp ((2 ^ 1 : ℕ) • Oform 3 1 1 ((0 : ℕ) : ZMod 3)) = 1 := by
    rw [nsmul_Oform_31_eq 1 0 (by norm_num)]
    simp
  have h1 : cexp ((2 ^ 1 : ℕ) • Oform 3 1 1 ((1 : ℕ) : ZMod 3))
      = Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 := by
    rw [nsmul_Oform_31_eq 1 1 (by norm_num)]
    norm_num
    rw [cexp_div_real 2 3 (by norm_num)]
    norm_num
    rw [show 2 * Real.pi * Complex.I * (2 : ℂ) / (3 : ℂ)
        = ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) by push_cast; ring]
    rw [Complex.exp_nat_mul]
  have h2 : cexp ((2 ^ 1 : ℕ) • Oform 3 1 1 ((2 : ℕ) : ZMod 3))
      = Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 := by
    rw [nsmul_Oform_31_eq 1 2 (by norm_num)]
    norm_num
    rw [cexp_div_real 8 3 (by norm_num)]
    norm_num
    rw [exp_two_pi_I_eight_thirds]
    norm_num
    rw [show 2 * Real.pi * Complex.I * (2 : ℂ) / (3 : ℂ)
        = ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) by push_cast; ring]
    rw [Complex.exp_nat_mul]
  rw [h0, h1, h2, exp_two_pi_I_div_three]
  have hsqrt : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have h2 : ((Real.sqrt 3 : ℝ) * Real.sqrt 3 : ℝ) = 3 := by rw [← sq]; exact h
    exact_mod_cast h2
  ring_nf
  rw [Complex.I_sq, sq, hsqrt]
  ring

/-- `τ_2(O(3,1,2)) = i√3`, so `σ_1(O(3,1,2)) = 2`. -/
theorem tau2pow_Oform_312 :
    tau2pow 1 (Oform 3 1 2) = Complex.I * (Real.sqrt 3 : ℂ) := by
  haveI : NeZero 3 := ⟨by norm_num⟩
  unfold tau2pow
  change ∑ x : ZMod 3, cexp ((2 ^ 1 : ℕ) • Oform 3 1 2 x) =
    Complex.I * (Real.sqrt 3 : ℂ)
  rw [sum_ZMod_eq_sum_range 3
    (fun x : ZMod 3 => cexp ((2 ^ 1 : ℕ) • Oform 3 1 2 x))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h0 : cexp ((2 ^ 1 : ℕ) • Oform 3 1 2 ((0 : ℕ) : ZMod 3)) = 1 := by
    rw [nsmul_Oform_31_eq 2 0 (by norm_num)]
    simp
  have h1 : cexp ((2 ^ 1 : ℕ) • Oform 3 1 2 ((1 : ℕ) : ZMod 3))
      = Complex.exp (2 * Real.pi * Complex.I / 3) := by
    rw [nsmul_Oform_31_eq 2 1 (by norm_num)]
    norm_num
    rw [cexp_div_real 4 3 (by norm_num)]
    norm_num
    rw [exp_two_pi_I_four_thirds]
  have h2 : cexp ((2 ^ 1 : ℕ) • Oform 3 1 2 ((2 : ℕ) : ZMod 3))
      = Complex.exp (2 * Real.pi * Complex.I / 3) := by
    rw [nsmul_Oform_31_eq 2 2 (by norm_num)]
    norm_num
    rw [cexp_div_real 16 3 (by norm_num)]
    norm_num
    rw [exp_two_pi_I_sixteen_thirds]
  rw [h0, h1, h2, exp_two_pi_I_div_three]
  have hsqrt : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have h2 : ((Real.sqrt 3 : ℝ) * Real.sqrt 3 : ℝ) = 3 := by rw [← sq]; exact h
    exact_mod_cast h2
  ring_nf

/-! ### §7 obstructions: additivity and anti-isometry -/

/-- Sum of two rationals in `ℝ/ℤ` with common denominator `n`. -/
lemma QZ.coe_div_add_nat (n : ℕ) (A B : ℤ) :
    ((((A : ℝ) / (n : ℝ) : ℝ)) : QZ) + ((((B : ℝ) / (n : ℝ) : ℝ)) : QZ)
      = ((((A + B : ℤ) : ℝ) / (n : ℝ) : ℝ) : QZ) := by
  rw [← AddCircle.coe_add]
  congr 1
  push_cast
  ring

/-- The additive equivalence `(a,b) ↦ (a+b, a-b)` on `(Z/3)^2`. -/
noncomputable def addEquivZMod3 : (ZMod 3 × ZMod 3) ≃+ (ZMod 3 × ZMod 3) where
  toFun p := (p.1 + p.2, p.1 - p.2)
  invFun q := (2 * (q.1 + q.2), 2 * (q.1 - q.2))
  left_inv p := by ext <;> decide +revert
  right_inv q := by ext <;> decide +revert
  map_add' p q := by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel

/-- **Paper A §7, additivity obstruction**: `O(3,1,1)² ≅ O(3,1,2)²` on `(Z/3)^2`, via
`(a,b) ↦ (a+b, a-b)`. -/
theorem isometric_O311_sq_O312_sq :
    Isometric (orth (Oform 3 1 1) (Oform 3 1 1)) (orth (Oform 3 1 2) (Oform 3 1 2)) := by
  refine ⟨addEquivZMod3, ?_⟩
  intro p
  unfold orth Oform
  have hfst : (addEquivZMod3 p).1 = p.1 + p.2 := rfl
  have hsnd : (addEquivZMod3 p).2 = p.1 - p.2 := rfl
  simp only [hfst, hsnd, pow_one]
  rw [QZ.coe_div_add_nat 3 (2 * ((p.1 + p.2).val : ℤ) ^ 2) (2 * ((p.1 - p.2).val : ℤ) ^ 2)]
  rw [QZ.coe_div_add_nat 3 (1 * (p.1.val : ℤ) ^ 2) (1 * (p.2.val : ℤ) ^ 2)]
  rw [QZ.coe_div_eq_iff (n := 3) (by norm_num)]
  push_cast
  simp only [ZMod.natCast_zmod_val]
  decide +revert

/-- Phases: `σ₁(O(3,1,1)) = 6`. -/
theorem hasTau2powPhase_Oform_311 : HasTau2powPhase 1 (Oform 3 1 1) 6 := by
  refine ⟨Real.sqrt 3, Real.sqrt_pos.mpr (by norm_num), ?_⟩
  rw [tau2pow_Oform_311]
  rw [show (6 : ZMod 8).val = 6 by decide, zeta8_pow_six]
  ring

/-- Phases: `σ₁(O(3,1,2)) = 2`. -/
theorem hasTau2powPhase_Oform_312 : HasTau2powPhase 1 (Oform 3 1 2) 2 := by
  refine ⟨Real.sqrt 3, Real.sqrt_pos.mpr (by norm_num), ?_⟩
  rw [tau2pow_Oform_312]
  rw [show (2 : ZMod 8).val = 2 by decide, zeta8_sq]
  ring

/-- The anti-isometry `J = [[1,2],[2,3]]` of the `F_2` block on `(Z/4)^2`. -/
def J4 : ZMod 4 × ZMod 4 → ZMod 4 × ZMod 4 := fun p => (p.1 + 2 * p.2, 2 * p.1 + 3 * p.2)

/-- **Paper A §7, anti-isometry obstruction**: `J₄` is an anti-isometry of
`F_2 = ((Z/4)^2, (x²+xy+y²)/4)`. -/
theorem Fform_two_anti : ∀ p : ZMod 4 × ZMod 4, Fform 2 (J4 p) = - Fform 2 p := by
  intro p
  have hneg : - Fform 2 p =
      ((((-((p.1.val : ℤ) ^ 2 + (p.1.val : ℤ) * (p.2.val : ℤ) + (p.2.val : ℤ) ^ 2) : ℤ) : ℝ) /
        ((2 : ℝ) ^ 2)) : QZ) := by
    unfold Fform
    rw [← AddCircle.coe_neg]
    congr 1
    push_cast
    ring
  rw [hneg]
  unfold Fform J4
  rw [QZ.coe_div_two_pow_eq_iff (K := 2)]
  push_cast
  simp only [ZMod.natCast_zmod_val]
  clear hneg
  decide +revert

/-- `cexp` of a half-integer: `exp(2πi q/2) = (-1)^q`. -/
lemma cexp_half_int (q : ℕ) : cexp ((((q : ℤ) : ℝ) / 2 : ℝ) : QZ) = (-1 : ℂ) ^ q := by
  rw [cexp_div_real (((q : ℤ) : ℝ)) 2 (by norm_num)]
  norm_num
  rw [show 2 * Real.pi * Complex.I * (q : ℂ) / 2
      = Real.pi * Complex.I * (q : ℂ) by push_cast; ring]
  exact exp_pi_mul_I_nat q

/-- `τ₂(F₂) = -8`. -/
theorem tau2pow_Fform_two : tau2pow 1 (Fform 2) = -8 := by
  unfold tau2pow
  change ∑ p : ZMod 4 × ZMod 4, cexp ((2 ^ 1 : ℕ) • Fform 2 p) = -8
  have hterm : ∀ p : ZMod 4 × ZMod 4,
      cexp ((2 ^ 1 : ℕ) • Fform 2 p)
        = (-1 : ℂ) ^ (p.1.val ^ 2 + p.1.val * p.2.val + p.2.val ^ 2) := by
    intro p
    unfold Fform
    rw [QZ.nsmul_coe_div2]
    have hQ : ((((((p.1.val : ℤ) ^ 2 + (p.1.val : ℤ) * (p.2.val : ℤ) + (p.2.val : ℤ) ^ 2) *
          ((2 ^ 1 : ℕ) : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ 2)) : QZ)
        = ((((((p.1.val ^ 2 + p.1.val * p.2.val + p.2.val ^ 2 : ℕ) : ℤ) : ℝ) / 2 : ℝ)) : QZ) := by
      congr 1
      push_cast
      ring
    rw [hQ]
    exact cexp_half_int (p.1.val ^ 2 + p.1.val * p.2.val + p.2.val ^ 2)
  simp_rw [hterm]
  have hcast : ∀ p : ZMod 4 × ZMod 4,
      (-1 : ℂ) ^ (p.1.val ^ 2 + p.1.val * p.2.val + p.2.val ^ 2)
        = (((-1 : ℤ) ^ (p.1.val ^ 2 + p.1.val * p.2.val + p.2.val ^ 2) : ℤ) : ℂ) := by
    intro p
    push_cast
    ring
  simp_rw [hcast, ← Int.cast_sum]
  have hsum : ∑ p : ZMod 4 × ZMod 4,
      (-1 : ℤ) ^ (p.1.val ^ 2 + p.1.val * p.2.val + p.2.val ^ 2) = -8 := by decide
  rw [hsum]
  norm_num

/-- **Paper A §7, anti-isometry obstruction**: `σ₁(F₂) = 4`. -/
theorem hasTau2powPhase_Fform_two : HasTau2powPhase 1 (Fform 2) 4 := by
  refine ⟨8, by norm_num, ?_⟩
  rw [tau2pow_Fform_two]
  rw [show (4 : ZMod 8).val = 4 by decide, zeta8_pow_four]
  norm_num

/-- Abstract form of the anti-isometry obstruction: an anti-isometry-compatible integer
signature with `s ≡ 4 (mod 8)` on `F₂` would force `s = -s`, hence `s = 0 ∉ 4 mod 8`. -/
theorem no_anti_invariant_integer_signature (s : ℤ) (hanti : s = -s)
    (h4 : (s : ZMod 8) = 4) : False := by
  have hs : s = 0 := by omega
  subst hs
  exact absurd h4 (by decide)

/-- **Paper A §7, additivity obstruction, 2-primary case**: `σ₁(C₃(1)) = 1`. -/
theorem hasTau2powPhase_Cform_3_1 : HasTau2powPhase 1 (Cform 3 1) 1 := by
  have h := hasTau2powPhase_Cform_lt 3 1 (by norm_num) (by norm_num) 1 (by decide)
  have hc : (((1 + 4 * ((3 - 1 : ℕ) : ℤ) * (eps2 1 : ℤ)) : ℤ) : ZMod 8) = 1 := by
    norm_num [eps2]
  rwa [hc] at h

/-- **Paper A §7, additivity obstruction, 2-primary case**: `σ₁(C₃(5)) = 5`. -/
theorem hasTau2powPhase_Cform_3_5 : HasTau2powPhase 1 (Cform 3 5) 5 := by
  have h := hasTau2powPhase_Cform_lt 3 1 (by norm_num) (by norm_num) 5 (by decide)
  have hc : (((5 + 4 * ((3 - 1 : ℕ) : ℤ) * (eps2 5 : ℤ)) : ℤ) : ZMod 8) = 5 := by
    decide
  rwa [hc] at h

/-! ### §7 obstructions: infinite values and the 2-primary additivity example -/

/-- **Paper A §7, obstruction 1 (infinite values)**: `σ_k(C_k(1)) = ∞` while
`σ_k(E_k) = 0` for every `k ≥ 1`; a single integer signature cannot distinguish
`∞` from `0`. -/
theorem infinite_value_obstruction (k : ℕ) (hk : 1 ≤ k) :
    tau2pow k (Cform k 1) = 0 ∧ HasTau2powPhase k (Eform k) 0 :=
  ⟨tau2pow_Cform_eq_zero k hk 1 (by decide), hasTau2powPhase_Eform k k hk⟩

/-- The additive equivalence `(x,y) ↦ (x+2y, 6x+y)` of `(Z/8)^2`; its matrix
`[[1,2],[6,1]]` satisfies `MᵀM = [[37,8],[8,5]] ≡ 5·I (mod 16)`. -/
noncomputable def doubleC3Equiv : (ZMod 8 × ZMod 8) ≃+ (ZMod 8 × ZMod 8) where
  toFun p := (p.1 + 2 * p.2, 6 * p.1 + p.2)
  invFun q := (5 * q.1 + 6 * q.2, 2 * q.1 + 5 * q.2)
  left_inv p := by ext <;> decide +revert
  right_inv q := by ext <;> decide +revert
  map_add' p q := by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

/-- **Paper A §7, additivity obstruction, 2-primary case**: `C₃(1)² ≅ C₃(5)²`.
(We use the matrix `[[1,2],[6,1]]`; the matrix `[[2,3],[3,6]]` printed in the paper
is an isometry of the polar bilinear forms mod 8 but not of the quadratic forms.) -/
theorem isometric_C3_one_sq_C3_five_sq :
    Isometric (orth (Cform 3 5) (Cform 3 5)) (orth (Cform 3 1) (Cform 3 1)) := by
  let D : ZMod 8 × ZMod 8 → ℤ := fun p =>
    ((p.1 + 2 * p.2).val : ℤ) ^ 2 + ((6 * p.1 + p.2).val : ℤ) ^ 2
      - 5 * (((p.1.val : ℤ) ^ 2) + ((p.2.val : ℤ) ^ 2))
  have hmod : ∀ p : ZMod 8 × ZMod 8, D p % 16 = 0 := by
    decide +revert
  refine ⟨doubleC3Equiv, ?_⟩
  intro p
  have hd : (16 : ℤ) ∣ D p := (Int.dvd_iff_emod_eq_zero).mpr (hmod p)
  obtain ⟨m, hm⟩ := hd
  unfold orth Cform
  have he1 : (doubleC3Equiv p).1 = p.1 + 2 * p.2 := rfl
  have he2 : (doubleC3Equiv p).2 = 6 * p.1 + p.2 := rfl
  rw [he1, he2]
  rw [QZ.coe_div_add2' (K := 4), QZ.coe_div_add2' (K := 4)]
  rw [QZ.coe_eq_iff]
  refine ⟨m, ?_⟩
  have hmR : ((D p : ℤ) : ℝ) = 16 * (m : ℝ) := by
    exact_mod_cast hm
  simp only [D] at hmR ⊢
  push_cast at hmR ⊢
  field_simp
  linarith

/-! ### §7 obstruction 5: the order-12 class `A₀`

`A₀ = Z₂² × Z₃` with `q = (x²+y²)/4 + 2z²/3`.  We compute
`(σ₀, σ₁, σ₂, σ₃, …) = (0, ∞, 6, 2, 6, 2, …)` and `|τ₁|² = 12`, `|τ_{2^k}|² = 48`
for `k ≥ 2`. -/

/-- The order-12 class `qA0 = (x²+y²)/4 + 2z²/3` on `Z₂² × Z₃`. -/
noncomputable def qA0 (p : (ZMod 2 × ZMod 2) × ZMod 3) : QZ :=
  orth (orth (Cform 1 1) (Cform 1 1)) (Oform 3 1 2) p

lemma qA0_eq_orth :
    qA0 = orth (orth (Cform 1 1) (Cform 1 1)) (Oform 3 1 2) := rfl

/-- The higher Gauss sums of `qA0` factor into the 2- and 3-primary parts. -/
lemma tau2pow_qA0_factor (k : ℕ) :
    tau2pow k qA0 = (tau2pow k (Cform 1 1)) ^ 2 * tau2pow k (Oform 3 1 2) := by
  rw [qA0_eq_orth, tau2pow_orth, tau2pow_orth, sq]

lemma tau2pow_zero_Cform_one_one : tau2pow 0 (Cform 1 1) = 1 + Complex.I := by
  rw [tau2pow_zero, gaussSum_C_one 1]
  norm_num
  rw [show Real.pi * Complex.I / 2 = (Real.pi / 2) * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I]

/-- `τ₂(O(3,1,2)) = -i√3` (the `k = 0` case of the 3-primary part). -/
lemma tau2pow_zero_O312 : tau2pow 0 (Oform 3 1 2) = -Complex.I * (Real.sqrt 3 : ℂ) := by
  haveI : NeZero 3 := ⟨by norm_num⟩
  unfold tau2pow
  change ∑ x : ZMod 3, cexp ((2 ^ 0 : ℕ) • Oform 3 1 2 x) =
    -Complex.I * (Real.sqrt 3 : ℂ)
  rw [sum_ZMod_eq_sum_range 3
    (fun x : ZMod 3 => cexp ((2 ^ 0 : ℕ) • Oform 3 1 2 x))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_smul]
  have h0 : cexp (Oform 3 1 2 ((0 : ℕ) : ZMod 3)) = 1 := by simp [Oform]
  have h1 : cexp (Oform 3 1 2 ((1 : ℕ) : ZMod 3))
      = Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 := by
    unfold Oform
    rw [ZMod.val_natCast_of_lt (n := 3) (a := 1) (by norm_num)]
    norm_num
    rw [cexp_div_real 2 3 (by norm_num)]
    norm_num
    rw [show 2 * Real.pi * Complex.I * (2 : ℂ) / (3 : ℂ)
        = ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) by push_cast; ring]
    rw [Complex.exp_nat_mul]
  have h2 : cexp (Oform 3 1 2 ((2 : ℕ) : ZMod 3))
      = Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 := by
    unfold Oform
    rw [ZMod.val_natCast_of_lt (n := 3) (a := 2) (by norm_num)]
    norm_num
    rw [cexp_div_real 8 3 (by norm_num)]
    norm_num
    rw [exp_two_pi_I_eight_thirds]
    norm_num
    rw [show 2 * Real.pi * Complex.I * (2 : ℂ) / (3 : ℂ)
        = ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) by push_cast; ring]
    rw [Complex.exp_nat_mul]
  rw [h0, h1, h2, exp_two_pi_I_div_three]
  have hsqrt : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have h2 : ((Real.sqrt 3 : ℝ) * Real.sqrt 3 : ℝ) = 3 := by rw [← sq]; exact h
    exact_mod_cast h2
  ring_nf
  rw [Complex.I_sq, sq, hsqrt]
  ring

/-- Values of `O(3,1,u)` are unchanged when `u` is changed modulo `3`. -/
lemma Oform_three_congr {u v : ℤ} (h : (u : ZMod 3) = (v : ZMod 3)) (x : ZMod 3) :
    Oform 3 1 u x = Oform 3 1 v x := by
  unfold Oform
  simp only [pow_one]
  rw [QZ.coe_div_eq_iff (n := 3) (by norm_num)]
  push_cast
  simp only [h]

lemma gaussSum_Oform_three_congr {u v : ℤ} (h : (u : ZMod 3) = (v : ZMod 3)) :
    gaussSum (Oform 3 1 u) = gaussSum (Oform 3 1 v) := by
  unfold gaussSum
  apply Finset.sum_congr rfl
  intro x _
  rw [Oform_three_congr h x]

/-- `gaussSum(O(3,1,1)) = i√3`. -/
lemma gaussSum_O311_val : gaussSum (Oform 3 1 1) = Complex.I * (Real.sqrt 3 : ℂ) := by
  haveI : NeZero (3 ^ 1) := ⟨by norm_num⟩
  have h := tau2pow_Oform 3 1 2 1
  rw [tau2pow_Oform_312] at h
  have h4 : ((((2 ^ 1 : ℕ)) * (2 : ℤ) : ℤ) : ZMod 3) = ((1 : ℤ) : ZMod 3) := by decide
  rw [h]
  exact (gaussSum_Oform_three_congr (u := (((2 ^ 1 : ℕ)) * (2 : ℤ))) (v := 1) h4).symm

/-- `2^{k+1} ≡ 1 (mod 3)` for odd `k`. -/
lemma zmod3_two_pow_add_one_of_odd (k : ℕ) (hk : Odd k) :
    (((2 ^ (k + 1) : ℕ) : ℤ) : ZMod 3) = 1 := by
  have h2 : ((2 : ZMod 3)) = -1 := by decide
  have hcast : (((2 ^ (k + 1) : ℕ) : ℤ) : ZMod 3) = (2 : ZMod 3) ^ (k + 1) := by
    push_cast; ring
  rw [hcast, h2]
  obtain ⟨m, rfl⟩ := hk
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul,
    show (-1 : ZMod 3) ^ 2 = 1 by decide, one_pow]

/-- `2^{k+1} ≡ 2 (mod 3)` for even `k`. -/
lemma zmod3_two_pow_add_one_of_even (k : ℕ) (hk : Even k) :
    (((2 ^ (k + 1) : ℕ) : ℤ) : ZMod 3) = 2 := by
  have h2 : ((2 : ZMod 3)) = -1 := by decide
  have hcast : (((2 ^ (k + 1) : ℕ) : ℤ) : ZMod 3) = (2 : ZMod 3) ^ (k + 1) := by
    push_cast; ring
  rw [hcast, h2]
  obtain ⟨m, rfl⟩ := hk
  rw [show m + m + 1 = 2 * m + 1 by ring, pow_succ,
    show (-1 : ZMod 3) ^ (2 * m) = ((-1 : ZMod 3) ^ 2) ^ m by rw [pow_mul],
    show (-1 : ZMod 3) ^ 2 = 1 by decide, one_pow, one_mul]

/-- `τ_{2^k}(O(3,1,2)) = i√3` for odd `k`. -/
lemma tau2pow_O312_odd (k : ℕ) (hk : Odd k) :
    tau2pow k (Oform 3 1 2) = Complex.I * (Real.sqrt 3 : ℂ) := by
  haveI : NeZero (3 ^ 1) := ⟨by norm_num⟩
  rw [tau2pow_Oform]
  have hw : (((2 ^ k : ℕ)) * (2 : ℤ)) = ((2 ^ (k + 1) : ℕ) : ℤ) := by push_cast; ring
  rw [hw]
  have hcongr := gaussSum_Oform_three_congr (u := ((2 ^ (k + 1) : ℕ) : ℤ)) (v := 1)
    (by simpa using zmod3_two_pow_add_one_of_odd k hk)
  rw [hcongr]
  exact gaussSum_O311_val

/-- `τ_{2^k}(O(3,1,2)) = -i√3` for even `k`. -/
lemma tau2pow_O312_even (k : ℕ) (hk : Even k) :
    tau2pow k (Oform 3 1 2) = -Complex.I * (Real.sqrt 3 : ℂ) := by
  haveI : NeZero (3 ^ 1) := ⟨by norm_num⟩
  rw [tau2pow_Oform]
  have hw : (((2 ^ k : ℕ)) * (2 : ℤ)) = ((2 ^ (k + 1) : ℕ) : ℤ) := by push_cast; ring
  rw [hw]
  have hcongr := gaussSum_Oform_three_congr (u := ((2 ^ (k + 1) : ℕ) : ℤ)) (v := 2)
    (by simpa using zmod3_two_pow_add_one_of_even k hk)
  rw [hcongr]
  rw [← tau2pow_zero, tau2pow_zero_O312]

/-- **Paper A §7, obstruction 5**: `τ_1(qA0) = 2√3` (so `σ₀ = 0`). -/
theorem tau2pow_zero_qA0 : tau2pow 0 qA0 = 2 * (Real.sqrt 3 : ℂ) := by
  rw [tau2pow_qA0_factor]
  rw [tau2pow_zero_Cform_one_one, tau2pow_zero_O312]
  have hsq : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
    have hI : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
    linear_combination hI
  rw [hsq]
  have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
  linear_combination (-2 * (Real.sqrt 3 : ℂ)) * hI2

/-- **Paper A §7, obstruction 5**: `τ_2(qA0) = 0` (so `σ₁ = ∞`). -/
theorem tau2pow_one_qA0 : tau2pow 1 qA0 = 0 := by
  rw [tau2pow_qA0_factor, tau2pow_Cform_eq_zero 1 (le_refl 1) 1 (by decide)]
  ring

/-- **Paper A §7, obstruction 5**: for even `k ≥ 2`,
`τ_{2^k}(qA0) = -4i√3` (so `σ_k = 6`). -/
theorem tau2pow_qA0_even (k : ℕ) (hk : 2 ≤ k) (heven : Even k) :
    tau2pow k qA0 = -4 * Complex.I * (Real.sqrt 3 : ℂ) := by
  rw [tau2pow_qA0_factor, tau2pow_Cform_gt 1 k (by omega) 1, tau2pow_O312_even k heven]
  norm_num
  ring

/-- **Paper A §7, obstruction 5**: for odd `k ≥ 3`,
`τ_{2^k}(qA0) = 4i√3` (so `σ_k = 2`). -/
theorem tau2pow_qA0_odd (k : ℕ) (hk : 3 ≤ k) (hodd : Odd k) :
    tau2pow k qA0 = 4 * Complex.I * (Real.sqrt 3 : ℂ) := by
  rw [tau2pow_qA0_factor, tau2pow_Cform_gt 1 k (by omega) 1, tau2pow_O312_odd k hodd]
  norm_num
  ring

/-- **Paper A §7, obstruction 5**: `σ₀(qA0) = 0`. -/
theorem hasTau2powPhase_qA0_zero : HasTau2powPhase 0 qA0 0 := by
  refine ⟨2 * Real.sqrt 3, by positivity, ?_⟩
  rw [tau2pow_zero_qA0]
  rw [show (0 : ZMod 8).val = 0 by decide, pow_zero, mul_one]
  push_cast
  ring

/-- **Paper A §7, obstruction 5**: `σ_k(qA0) = 6` for even `k ≥ 2`. -/
theorem hasTau2powPhase_qA0_even (k : ℕ) (hk : 2 ≤ k) (heven : Even k) :
    HasTau2powPhase k qA0 6 := by
  refine ⟨4 * Real.sqrt 3, by positivity, ?_⟩
  rw [tau2pow_qA0_even k hk heven]
  rw [show (6 : ZMod 8).val = 6 by decide, zeta8_pow_six]
  push_cast
  ring

/-- **Paper A §7, obstruction 5**: `σ_k(qA0) = 2` for odd `k ≥ 3`. -/
theorem hasTau2powPhase_qA0_odd (k : ℕ) (hk : 3 ≤ k) (hodd : Odd k) :
    HasTau2powPhase k qA0 2 := by
  refine ⟨4 * Real.sqrt 3, by positivity, ?_⟩
  rw [tau2pow_qA0_odd k hk hodd]
  rw [show (2 : ZMod 8).val = 2 by decide, zeta8_sq]
  push_cast
  ring

/-- **Paper A §7, obstruction 5**: `|τ₁(qA0)|² = 12`. -/
theorem normSq_tau2pow_zero_qA0 : Complex.normSq (tau2pow 0 qA0) = 12 := by
  rw [tau2pow_zero_qA0]
  have h3 : (Real.sqrt 3) * Real.sqrt 3 = 3 := by
    rw [← sq]; exact Real.sq_sqrt (by norm_num)
  simp only [Complex.normSq_mul, Complex.normSq_ofNat, Complex.normSq_ofReal]
  rw [h3]
  norm_num

/-- **Paper A §7, obstruction 5**: `|τ_{2^k}(qA0)|² = 48` for every `k ≥ 2`. -/
theorem normSq_tau2pow_qA0_ge_two (k : ℕ) (hk : 2 ≤ k) :
    Complex.normSq (tau2pow k qA0) = 48 := by
  have h3 : (Real.sqrt 3) * Real.sqrt 3 = 3 := by
    rw [← sq]; exact Real.sq_sqrt (by norm_num)
  rcases Nat.even_or_odd k with heven | hodd
  · rw [tau2pow_qA0_even k hk heven]
    simp only [Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_ofNat,
      Complex.normSq_ofReal, Complex.normSq_I]
    rw [h3]
    norm_num
  · have hk3 : 3 ≤ k := by rcases hodd with ⟨m, hm⟩; omega
    rw [tau2pow_qA0_odd k hk3 hodd]
    simp only [Complex.normSq_mul, Complex.normSq_ofNat,
      Complex.normSq_ofReal, Complex.normSq_I]
    rw [h3]
    norm_num

/-- The 2-primary part of `qA0` has `σ₁ = ∞` (`τ₂ = 0`). -/
lemma tau2pow_one_two_primary_A0 :
    tau2pow 1 (orth (Cform 1 1) (Cform 1 1)) = 0 := by
  rw [tau2pow_orth, tau2pow_Cform_eq_zero 1 (le_refl 1) 1 (by decide)]
  ring

/-- The 2-primary part of `qA0` has `σ_k = 0` for `k ≥ 2` (`τ_{2^k} = 4`). -/
lemma tau2pow_two_primary_A0_ge_two (k : ℕ) (hk : 2 ≤ k) :
    tau2pow k (orth (Cform 1 1) (Cform 1 1)) = 4 := by
  rw [tau2pow_orth, tau2pow_Cform_gt 1 k (by omega) 1]
  norm_num

/-- `c(O(3,1,1)) = 2`. -/
lemma hasPhase_O311 : HasPhase (Oform 3 1 1) 2 := by
  unfold HasPhase tau
  rw [gaussSum_O311_val]
  have hcard : Fintype.card (ZMod (3 ^ 1)) = 3 := by rw [ZMod.card]; norm_num
  rw [hcard]
  have hne : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  rw [show (2 : ZMod 8).val = 2 by decide, zeta8_sq]
  field_simp
  ring

/-- `c(O(3,1,2)) = 6`. -/
lemma hasPhase_O312 : HasPhase (Oform 3 1 2) 6 := by
  unfold HasPhase tau
  rw [← tau2pow_zero, tau2pow_zero_O312]
  have hcard : Fintype.card (ZMod (3 ^ 1)) = 3 := by rw [ZMod.card]; norm_num
  rw [hcard]
  have hne : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  rw [show (6 : ZMod 8).val = 6 by decide, zeta8_pow_six]
  field_simp
  ring

end PaperA


#print axioms PaperA.tau2pow_ne_zero_iff
#print axioms PaperA.tau2pow_eq_card_mul_sqrt_mul_tau
#print axioms PaperA.hasPhase_quotForm_iff_tau2pow
#print axioms PaperA.isometric_quotForm_of_isometric
#print axioms PaperA.isometric_quotForm_of_anti_isometric
#print axioms PaperA.isometric_quotForm_orth
#print axioms PaperA.tau2pow_Cform_eq_zero
#print axioms PaperA.tau_C_block
#print axioms PaperA.tau_E_block
#print axioms PaperA.tau_F_block
#print axioms PaperA.tau2pow_Cform_reduction
#print axioms PaperA.tau2pow_Cform_lt
#print axioms PaperA.hasTau2powPhase_Cform_lt
#print axioms PaperA.tau2pow_Cform_gt
#print axioms PaperA.hasTau2powPhase_Cform_gt
#print axioms PaperA.gaussSum_Cform_eq
#print axioms PaperA.tau2pow_Eform_reduction
#print axioms PaperA.gaussSum_Eform_eq
#print axioms PaperA.tau2pow_Eform
#print axioms PaperA.hasTau2powPhase_Eform
#print axioms PaperA.tau2pow_Fform_reduction
#print axioms PaperA.gaussSum_Fform_eq
#print axioms PaperA.tau2pow_Fform_le
#print axioms PaperA.tau2pow_Fform_gt
#print axioms PaperA.hasTau2powPhase_Fform_le
#print axioms PaperA.hasTau2powPhase_Fform_gt
#print axioms PaperA.tau2pow_Oform
#print axioms PaperA.tau2pow_Oform_311
#print axioms PaperA.tau2pow_Oform_312
#print axioms PaperA.isometric_O311_sq_O312_sq
#print axioms PaperA.hasTau2powPhase_Oform_311
#print axioms PaperA.hasTau2powPhase_Oform_312
#print axioms PaperA.Fform_two_anti
#print axioms PaperA.tau2pow_Fform_two
#print axioms PaperA.hasTau2powPhase_Fform_two
#print axioms PaperA.no_anti_invariant_integer_signature
#print axioms PaperA.hasTau2powPhase_Cform_3_1
#print axioms PaperA.hasTau2powPhase_Cform_3_5
#print axioms PaperA.infinite_value_obstruction
#print axioms PaperA.isometric_C3_one_sq_C3_five_sq
#print axioms PaperA.tau2pow_qA0_factor
#print axioms PaperA.tau2pow_zero_qA0
#print axioms PaperA.tau2pow_one_qA0
#print axioms PaperA.tau2pow_qA0_even
#print axioms PaperA.tau2pow_qA0_odd
#print axioms PaperA.hasTau2powPhase_qA0_zero
#print axioms PaperA.hasTau2powPhase_qA0_even
#print axioms PaperA.hasTau2powPhase_qA0_odd
#print axioms PaperA.normSq_tau2pow_zero_qA0
#print axioms PaperA.normSq_tau2pow_qA0_ge_two
#print axioms PaperA.tau2pow_one_two_primary_A0
#print axioms PaperA.tau2pow_two_primary_A0_ge_two
#print axioms PaperA.hasPhase_O311
#print axioms PaperA.hasPhase_O312
