/-
  Paper A (`results/tex/signature-mod8.tex`) §4–§5 and the explicit §5 block shifts.

  ## What this file proves (self-contained, Mathlib only, no sorry/axiom)

  Paper A §5, Theorem O1:
  * `O1_no_additive_integer_lift` (in the base below): no additive isometry-invariant
    `s : Met → ℤ` with `s ≡ c (mod 8)`; counterexample `x = (ℤ/3, x²/3)`,
    `y = (ℤ/3, 2x²/3)`, `x ⊕ x ≅ y ⊕ y` via `[[1,1],[1,-1]]`.
  * `O1_lattice_form`: the lattice form of O1 — `A₂ ⊕ A₂` (rank 4, signature 4) and
    `E₆ ⊕ E₆` (rank 12, signature 12) have isometric discriminant forms (order 9),
    both with phase `c = 4`; explicit Gram matrices `A2sq`, `E6sq`, determinants 9.

  Paper A §5, Proposition O2:
  * `O2_phase_two_mul_eq_zero`, `O2_phase_eq_zero_or_four`,
    `O2_no_anti_isometry_of_phase` (clause (3)).
  * `O2_signature_mod8_eq_four`, `O2_not_isometric_neg`, `O2_no_anti_isometry_V`
    (clause (2), conditional on Milgram's congruence `HasPhase (discForm D) D.signatureMod8`
    for the realising lattice — the general Milgram congruence is not proved).
  * `sigPos_eq_sigNeg_of_equiv_neg`, `realSignature_eq_zero_of_*` (balance of signatures).
  * The Hermitian-space dichotomy of §5: `anti_isometry_iff_realSignature_eq_zero`
    (an anti-isometry `J` with `Q(Jv) = -Q(v)` exists iff the signature is 0).
  * Minimal `c = 4` examples: `qF1` = `F₁` on `(ℤ/2)²`, `D4_realises_F1` (`D₄` has
    signature 4 and discriminant form `F₁`), `q31` with anti-isometries `J4Equiv`,
    `J8Equiv` of orders 4 and 8, `q24` with `J24Equiv`.

  Paper A §4:
  * `bdsign_active_boundary`: arithmetic part of Lemma `bdsign`.
  * `ell_le_of_isometric`: part (2) of Theorem `sigspec` (rank ≥ ℓ(A)).
  * Block value of Theorem `smin`: `sMin_Cform_one` (`s_min(C_r(1)) = 1`) and
    `sMin_O311` (`s_min(O(3,1,1)) = 2`, realised by `A₂`).

  Paper A §5, parity/block re-decompositions (`§5 "Parity, block shifts, non-injectivity"`):
  * `block_shift_C13_C25`: `C₁(3) ⊕ C₂(5) ≅ C₁(1) ⊕ C₂(3)` with `c = 4`; the common
    form is realised at signature `+4` by `A₃ ⊕ A₁` (`A3A1_signature = 4`) and at
    signature `−4` by its negative (`A3A1_neg_signature = -4`).
  * `block_shift_F1_E1`: `F₁ ⊕ F₁ ≅ E₁ ⊕ E₁` with `c = 0`; realised at signature `8`
    by `D₄ ⊕ D₄` (`D4sq_signature = 8`) and at signature `0` by `H₂ ⊕ H₂`
    (`H2sq_signature = 0`, `H₂ = [[0,2],[2,0]]`).
  * `block_shift_O311_O312`: `O(3,1,1)² ≅ O(3,1,2)²` with `c = 4`; realised at
    signature `+4` by `A₂ ⊕ A₂` and at signature `−4` by `−(A₂ ⊕ A₂)`.

  Auxiliary explicit evaluations used above: the phases of `C₁(1)`, `C₁(3)`, `C₂(t)`
  (odd `t`), `E₁`, `F₁` (`hasPhase_Cform_*`, `hasPhase_binForm_*`), the small even
  Gram matrices `A₃`, `H₂`, and the signature computation for diagonal matrices.

  ## Not formalised in this file

  * Unconditional O2(2) (needs Milgram's congruence `σ(L) ≡ c(A_L,q_L) mod 8` for a
    general even lattice; the results above take it as the hypothesis `hmil`).
  * O2(1) (Nikulin's existence and anti-isometry lifting theorem).
  * Theorem `sigspec` parts (1) and (3), the full Theorem `smin`, the Nikulin boundary
    bits `ε^σ_ℓ(A)`, Proposition `cyclic`, and the census statements — all depend on
    Nikulin's existence criterion (and, for the census, enumerated classification).
  * The lattice form of O1 is proved at the level of discriminant forms; the two
    lattices are not isomorphic (different ranks/signatures), only their discriminant
    forms are isometric (which is exactly the paper's statement).

  The base below (through `sMin_Cform_one`) is the earlier `PaperA_Obstructions.lean`
  content (compiled, no sorry) supplemented with the lattice constructions from the
  stopped file `.ultramath/smxsctloe/m8/PaperA_Section45.lean`, all re-checked here;
  the new results start at `Elementary evaluations of small 2-adic Gauss sums`.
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

/-! # Additions for Paper A §4–§5 (target 4) -/

namespace PaperA

/-! ## Orthogonal sums of even Gram matrices -/

section OrthEvenGram

noncomputable def blockDiagMatrix {m n : ℕ}
    (G : Matrix (Fin m) (Fin m) ℤ) (H : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℤ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks G 0 0 H)

lemma blockDiagMatrix_apply_inl_inl {m n : ℕ}
    (G : Matrix (Fin m) (Fin m) ℤ) (H : Matrix (Fin n) (Fin n) ℤ) (i j : Fin m) :
    blockDiagMatrix G H (Fin.castAdd n i) (Fin.castAdd n j) = G i j := by
  rw [blockDiagMatrix, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp only [finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁]

lemma blockDiagMatrix_apply_inr_inr {m n : ℕ}
    (G : Matrix (Fin m) (Fin m) ℤ) (H : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    blockDiagMatrix G H (Fin.natAdd m i) (Fin.natAdd m j) = H i j := by
  rw [blockDiagMatrix, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp only [finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₂]

lemma blockDiagMatrix_apply_inl_inr {m n : ℕ}
    (G : Matrix (Fin m) (Fin m) ℤ) (H : Matrix (Fin n) (Fin n) ℤ) (i : Fin m) (j : Fin n) :
    blockDiagMatrix G H (Fin.castAdd n i) (Fin.natAdd m j) = 0 := by
  rw [blockDiagMatrix, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    Matrix.fromBlocks_apply₁₂]
  rfl

lemma blockDiagMatrix_apply_inr_inl {m n : ℕ}
    (G : Matrix (Fin m) (Fin m) ℤ) (H : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) (j : Fin m) :
    blockDiagMatrix G H (Fin.natAdd m i) (Fin.castAdd n j) = 0 := by
  rw [blockDiagMatrix, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    Matrix.fromBlocks_apply₂₁]
  rfl

lemma blockDiagMatrix_isSymm {m n : ℕ} {G : Matrix (Fin m) (Fin m) ℤ}
    {H : Matrix (Fin n) (Fin n) ℤ} (hG : G.IsSymm) (hH : H.IsSymm) :
    (blockDiagMatrix G H).IsSymm := by
  rw [Matrix.IsSymm]
  rw [blockDiagMatrix, Matrix.transpose_reindex, Matrix.fromBlocks_transpose]
  simp [hG.eq, hH.eq]

lemma blockDiagMatrix_even_diag {m n : ℕ} {G : Matrix (Fin m) (Fin m) ℤ}
    {H : Matrix (Fin n) (Fin n) ℤ} (hG : ∀ i, Even (G i i)) (hH : ∀ j, Even (H j j)) :
    ∀ i, Even (blockDiagMatrix G H i i) := by
  intro i
  set x := finSumFinEquiv.symm i with hx
  have hi : i = finSumFinEquiv x := (finSumFinEquiv.apply_symm_apply i).symm
  rw [hi]
  cases x with
  | inl a =>
    rw [finSumFinEquiv_apply_left, blockDiagMatrix_apply_inl_inl]
    exact hG a
  | inr b =>
    rw [finSumFinEquiv_apply_right, blockDiagMatrix_apply_inr_inr]
    exact hH b

lemma blockDiagMatrix_det {m n : ℕ} (G : Matrix (Fin m) (Fin m) ℤ)
    (H : Matrix (Fin n) (Fin n) ℤ) :
    (blockDiagMatrix G H).det = G.det * H.det := by
  rw [blockDiagMatrix, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

namespace EvenGram

variable {m n : ℕ}

/-- The orthogonal sum of two even Gram matrices. -/
noncomputable def orth (D : EvenGram m) (E : EvenGram n) : EvenGram (m + n) where
  G := blockDiagMatrix D.G E.G
  isSymm := blockDiagMatrix_isSymm D.isSymm E.isSymm
  even_diag := blockDiagMatrix_even_diag D.even_diag E.even_diag
  det_ne_zero := by
    rw [blockDiagMatrix_det]
    exact mul_ne_zero D.det_ne_zero E.det_ne_zero

lemma orth_Gq (D : EvenGram m) (E : EvenGram n) :
    (D.orth E).Gq = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks D.Gq (0 : Matrix (Fin m) (Fin n) ℚ) 0 E.Gq) := by
  ext i j
  simp only [EvenGram.Gq, EvenGram.orth, blockDiagMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.map_apply]
  rcases hi : finSumFinEquiv.symm i with a | a <;>
    rcases hj : finSumFinEquiv.symm j with b | b <;>
    simp [hi, hj]

lemma orth_Ginv (D : EvenGram m) (E : EvenGram n) :
    (D.orth E).Ginv = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks D.Ginv (0 : Matrix (Fin m) (Fin n) ℚ) 0 E.Ginv) := by
  unfold EvenGram.Ginv
  rw [D.orth_Gq]
  apply Matrix.inv_eq_left_inv
  set e := finSumFinEquiv
  set Binv : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℚ :=
    Matrix.fromBlocks D.Ginv (0 : Matrix (Fin m) (Fin n) ℚ) 0 E.Ginv
  set Bq : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℚ :=
    Matrix.fromBlocks D.Gq (0 : Matrix (Fin m) (Fin n) ℚ) 0 E.Gq
  have hB : Binv * Bq = 1 := by
    simp only [Binv, Bq, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, D.Ginv_mul_Gq, E.Ginv_mul_Gq, Matrix.fromBlocks_one]
  calc Matrix.reindex e e Binv * Matrix.reindex e e Bq
      = (Matrix.reindexRingEquiv ℚ e) Binv * (Matrix.reindexRingEquiv ℚ e) Bq := by
          rw [Matrix.coe_reindexRingEquiv]
    _ = (Matrix.reindexRingEquiv ℚ e) (Binv * Bq) := by rw [map_mul]
    _ = 1 := by rw [hB, map_one]

end EvenGram

/-- Precomposition by an equivalence as an additive equivalence of function spaces. -/
def precompAddEquiv {α β : Type*} (e : α ≃ β) (γ : Type*) [AddCommGroup γ] :
    (β → γ) ≃+ (α → γ) where
  toFun g := g ∘ e
  invFun f := f ∘ e.symm
  left_inv g := by funext b; simp
  right_inv f := by funext a; simp
  map_add' g h := rfl

/-- Splitting a function on a sum as a pair of functions. -/
def sumArrowAddEquiv (α β γ : Type*) [AddCommGroup γ] :
    (α ⊕ β → γ) ≃+ (α → γ) × (β → γ) where
  toFun f := (fun a => f (Sum.inl a), fun b => f (Sum.inr b))
  invFun p := Sum.elim p.1 p.2
  left_inv f := by funext s; cases s <;> rfl
  right_inv p := by ext a <;> rfl
  map_add' f g := by ext a <;> rfl

noncomputable def orthVecEquiv (n m : ℕ) :
    (Fin (n + m) → ℤ) ≃+ ((Fin n → ℤ) × (Fin m → ℤ)) :=
  (precompAddEquiv (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m)) ℤ).trans
    (sumArrowAddEquiv (Fin n) (Fin m) ℤ)

@[simp] lemma orthVecEquiv_apply_fst {n m : ℕ} (v : Fin (n + m) → ℤ) (i : Fin n) :
    (orthVecEquiv n m v).1 i = v (finSumFinEquiv (Sum.inl i)) := rfl

@[simp] lemma orthVecEquiv_apply_snd {n m : ℕ} (v : Fin (n + m) → ℤ) (j : Fin m) :
    (orthVecEquiv n m v).2 j = v (finSumFinEquiv (Sum.inr j)) := rfl

section ReindexVec

variable {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [Semiring R]

lemma reindex_mulVec_apply (e : α ≃ β) (B : Matrix α α R) (y : β → R) (z : α) :
    (Matrix.reindex e e B).mulVec y (e z) = (B.mulVec (y ∘ e)) z := by
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  rw [← Equiv.sum_comp e (fun i : β => B (e.symm (e z)) (e.symm i) * y i)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

lemma dotProduct_reindex_mulVec (e : α ≃ β) (B : Matrix α α R) (x y : β → R) :
    dotProduct x ((Matrix.reindex e e B).mulVec y) =
      dotProduct (x ∘ e) (B.mulVec (y ∘ e)) := by
  rw [dotProduct, dotProduct]
  rw [← Equiv.sum_comp e
    (fun i : β => x i * (Matrix.reindex e e B).mulVec y i)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Function.comp_apply, reindex_mulVec_apply]

lemma dotProduct_fromBlocks_diag_left {ι κ : Type*} [Fintype ι] [Fintype κ] [Semiring R]
    (A : Matrix ι ι R) (D : Matrix κ κ R) (f g : ι ⊕ κ → R) :
    dotProduct f ((Matrix.fromBlocks A 0 0 D).mulVec g) =
      dotProduct (f ∘ Sum.inl) (A.mulVec (g ∘ Sum.inl)) +
      dotProduct (f ∘ Sum.inr) (D.mulVec (g ∘ Sum.inr)) := by
  rw [Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add]
  simp only [dotProduct, Function.comp_apply]
  rw [Fintype.sum_sum_type]
  simp [Sum.elim_inl, Sum.elim_inr]

end ReindexVec

namespace EvenGram

variable {m n : ℕ} (D : EvenGram m) (E : EvenGram n)

lemma bform_orth (v w : Fin (m + n) → ℤ) :
    (D.orth E).bform v w =
      D.bform (orthVecEquiv m n v).1 (orthVecEquiv m n w).1 +
      E.bform (orthVecEquiv m n v).2 (orthVecEquiv m n w).2 := by
  rw [EvenGram.bform, EvenGram.bform, EvenGram.bform, D.orth_Ginv]
  rw [dotProduct_reindex_mulVec]
  have hcomp : ∀ v : Fin (m + n) → ℤ,
      zq v ∘ (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)) =
        Sum.elim (zq (orthVecEquiv m n v).1) (zq (orthVecEquiv m n v).2) := by
    intro v
    funext s
    cases s with
    | inl i => simp [zq]
    | inr j => simp [zq]
  rw [hcomp v, hcomp w]
  rw [dotProduct_fromBlocks_diag_left]
  simp [Sum.elim_comp_inl, Sum.elim_comp_inr]

lemma qform_orth (v : Fin (m + n) → ℤ) :
    (D.orth E).qform v =
      D.qform (orthVecEquiv m n v).1 + E.qform (orthVecEquiv m n v).2 := by
  rw [EvenGram.qform, EvenGram.qform, EvenGram.qform, D.bform_orth]
  ring

lemma orth_Gmul_fst (u : Fin (m + n) → ℤ) (i : Fin m) :
    ((D.orth E).Gmul u) (finSumFinEquiv (Sum.inl i)) =
      D.Gmul (orthVecEquiv m n u).1 i := by
  simp only [EvenGram.Gmul, EvenGram.orth, blockDiagMatrix]
  rw [reindex_mulVec_apply]
  rw [Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_inl]
  rfl

lemma orth_Gmul_snd (u : Fin (m + n) → ℤ) (j : Fin n) :
    ((D.orth E).Gmul u) (finSumFinEquiv (Sum.inr j)) =
      E.Gmul (orthVecEquiv m n u).2 j := by
  simp only [EvenGram.Gmul, EvenGram.orth, blockDiagMatrix]
  rw [reindex_mulVec_apply]
  rw [Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_inr]
  rfl

lemma orthVecEquiv_orth_Gmul (u : Fin (m + n) → ℤ) :
    orthVecEquiv m n ((D.orth E).Gmul u) =
      (D.Gmul (orthVecEquiv m n u).1, E.Gmul (orthVecEquiv m n u).2) := by
  apply Prod.ext
  · funext i
    rw [orthVecEquiv_apply_fst, orth_Gmul_fst]
  · funext j
    rw [orthVecEquiv_apply_snd, orth_Gmul_snd]

lemma map_orthVecEquiv_discRel :
    AddSubgroup.map (orthVecEquiv m n).toAddMonoidHom (discRel (D.orth E)) =
      (discRel D).prod (discRel E) := by
  ext p
  rw [AddSubgroup.mem_map, AddSubgroup.mem_prod]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨u, rfl⟩ := (mem_discRel_iff _ v).mp hv
    constructor
    · rw [mem_discRel_iff]
      refine ⟨(orthVecEquiv m n u).1, ?_⟩
      funext i
      change D.Gmul (orthVecEquiv m n u).1 i =
        (orthVecEquiv m n ((D.orth E).Gmul u)).1 i
      rw [orthVecEquiv_apply_fst, orth_Gmul_fst]
    · rw [mem_discRel_iff]
      refine ⟨(orthVecEquiv m n u).2, ?_⟩
      funext j
      change E.Gmul (orthVecEquiv m n u).2 j =
        (orthVecEquiv m n ((D.orth E).Gmul u)).2 j
      rw [orthVecEquiv_apply_snd, orth_Gmul_snd]
  · rintro ⟨hp1, hp2⟩
    obtain ⟨u1, hu1⟩ := (mem_discRel_iff D _).mp hp1
    obtain ⟨u2, hu2⟩ := (mem_discRel_iff E _).mp hp2
    let u : Fin (m + n) → ℤ := (orthVecEquiv m n).symm (u1, u2)
    refine ⟨(D.orth E).Gmul u, (mem_discRel_iff _ _).mpr ⟨u, rfl⟩, ?_⟩
    change orthVecEquiv m n ((D.orth E).Gmul u) = p
    rw [orthVecEquiv_orth_Gmul]
    have hcomp : orthVecEquiv m n u = (u1, u2) :=
      (orthVecEquiv m n).apply_symm_apply (u1, u2)
    rw [hcomp]
    change (D.Gmul u1, E.Gmul u2) = p
    simp only [EvenGram.Gmul]
    rw [hu1, hu2]

end EvenGram

/-- Orthogonal sums of even lattices have discriminant forms equal to the
orthogonal sum of the discriminant forms. -/
theorem isometric_disc_orth {n m : ℕ} (D : EvenGram n) (E : EvenGram m) :
    Isometric (discForm (D.orth E)) (orth (discForm D) (discForm E)) := by
  let φ : (Fin (n + m) → ℤ) ≃+ ((Fin n → ℤ) × (Fin m → ℤ)) := orthVecEquiv n m
  let e₁ : discGroup (D.orth E) ≃+
      (((Fin n → ℤ) × (Fin m → ℤ)) ⧸ ((discRel D).prod (discRel E))) :=
    QuotientAddGroup.congr (discRel (D.orth E)) ((discRel D).prod (discRel E)) φ
      (D.map_orthVecEquiv_discRel E)
  let e₂ : (((Fin n → ℤ) × (Fin m → ℤ)) ⧸ ((discRel D).prod (discRel E))) ≃+
      (discGroup D) × (discGroup E) :=
    QuotientAddGroup.prodAddEquiv (discRel D) (discRel E)
  refine ⟨e₁.trans e₂, ?_⟩
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ v =>
    have he₁ : e₁ (QuotientAddGroup.mk v) = QuotientAddGroup.mk (φ v) := by
      simp [e₁, QuotientAddGroup.congr, QuotientAddGroup.map_mk]
    have he₂ : e₂ (QuotientAddGroup.mk (φ v)) =
        (QuotientAddGroup.mk (φ v).1, QuotientAddGroup.mk (φ v).2) := by
      rw [QuotientAddGroup.prodAddEquiv_apply, Quotient.liftOn'_mk]
    rw [AddEquiv.trans_apply, he₁, he₂]
    change discForm D (QuotientAddGroup.mk (orthVecEquiv n m v).1) +
        discForm E (QuotientAddGroup.mk (orthVecEquiv n m v).2) =
      discForm (D.orth E) (QuotientAddGroup.mk v)
    rw [discForm_apply, discForm_apply, discForm_apply, D.qform_orth]
    have hcast : ((((D.qform (orthVecEquiv n m v).1 + E.qform (orthVecEquiv n m v).2 : ℚ) :
        ℝ)) : QZ) =
        ((((D.qform (orthVecEquiv n m v).1 : ℚ) : ℝ) : QZ) +
          (((E.qform (orthVecEquiv n m v).2 : ℚ) : ℝ) : QZ)) := by
      push_cast
      rw [AddCircle.coe_add]
    exact hcast.symm

/-- Congruence of orthogonal sums of forms. -/
lemma isometric_orth_congr {A B A' B' : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup A'] [AddCommGroup B'] {q₁ : A → QZ} {q₂ : B → QZ}
    {q₁' : A' → QZ} {q₂' : B' → QZ}
    (h₁ : Isometric q₁ q₁') (h₂ : Isometric q₂ q₂') :
    Isometric (orth q₁ q₂) (orth q₁' q₂') := by
  obtain ⟨e₁, h₁⟩ := h₁
  obtain ⟨e₂, h₂⟩ := h₂
  let e : A × B ≃+ A' × B' :=
    { toFun := fun p => (e₁ p.1, e₂ p.2)
      invFun := fun p => (e₁.symm p.1, e₂.symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      map_add' := fun p q => by simp }
  refine ⟨e, fun p => ?_⟩
  simp only [e, orth]
  change q₁' (e₁ p.1) + q₂' (e₂ p.2) = q₁ p.1 + q₂ p.2
  rw [h₁, h₂]

end OrthEvenGram

end PaperA

namespace PaperA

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

end PaperA

/-! ## The root lattice `E₆` (rank 6, determinant 3) -/

namespace PaperA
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

end PaperA

/-! ## Determinants and signatures of orthogonal sums, and the O1 lattice form -/

namespace PaperA

lemma orth_det_natAbs {n m : ℕ} (D : EvenGram n) (E : EvenGram m) :
    (D.orth E).G.det.natAbs = D.G.det.natAbs * E.G.det.natAbs := by
  simp only [EvenGram.orth, blockDiagMatrix, Matrix.det_reindex_self,
    Matrix.det_fromBlocks_zero₂₁, Int.natAbs_mul]

/-! ### Positivity of the real form for positive definite Gram matrices -/

lemma realSigPos_add_realSigNeg_of_posDef {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
    (hpos : (realForm G).PosDef) :
    realSigPos G + realSigNeg G = n := by
  have hrad : (realForm G).radical = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact hpos.anisotropic x ((QuadraticMap.mem_radical_iff').mp hx).1
  have h := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := realForm G)
  rw [hrad, finrank_bot, add_zero] at h
  simpa [realSigPos, realSigNeg, Module.finrank_fin_fun] using h

lemma realSigPos_of_posDef {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
    (hpos : (realForm G).PosDef) : realSigPos G = n := by
  have hle : n ≤ realSigPos G := by
    have hV : (QuadraticMap.restrict (realForm G) ⊤).PosDef := by
      intro x hx
      exact hpos x.1 (by simpa using hx)
    have h := le_sigPos_of_posDef (realForm G) (V := ⊤) hV
    simpa [realSigPos, Module.finrank_fin_fun] using h
  have hge : realSigPos G ≤ n := by
    have h := sigPos_le_finrank (realForm G)
    simpa [realSigPos, Module.finrank_fin_fun] using h
  exact le_antisymm hge hle

lemma realSigNeg_of_posDef {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
    (hpos : (realForm G).PosDef) : realSigNeg G = 0 := by
  have hsum := realSigPos_add_realSigNeg_of_posDef hpos
  have hp := realSigPos_of_posDef hpos
  omega

lemma realSignature_of_posDef {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
    (hpos : (realForm G).PosDef) : realSignature G = n := by
  simp [realSignature, realSigPos_of_posDef hpos, realSigNeg_of_posDef hpos]

namespace EvenGram

theorem signature_of_posDef {n : ℕ} (D : EvenGram n) (hpos : (realForm D.G).PosDef) :
    D.signature = n := by
  rw [EvenGram.signature]
  exact realSignature_of_posDef hpos

theorem signatureMod8_of_posDef {n : ℕ} (D : EvenGram n) (hpos : (realForm D.G).PosDef) :
    D.signatureMod8 = (n : ZMod 8) := by
  rw [EvenGram.signatureMod8, signature_of_posDef D hpos]
  simp

end EvenGram

/-! ### Real positivity for block-diagonal matrices -/

lemma realForm_blockDiagMatrix {m n : ℕ}
    (G : Matrix (Fin m) (Fin m) ℤ) (H : Matrix (Fin n) (Fin n) ℤ)
    (v : Fin (m + n) → ℝ) :
    realForm (blockDiagMatrix G H) v =
      realForm G (fun i => v (Fin.castAdd n i)) +
        realForm H (fun j => v (Fin.natAdd m j)) := by
  rw [realForm_apply, realForm_apply, realForm_apply]
  calc ∑ i : Fin (m + n), ∑ j : Fin (m + n),
        (blockDiagMatrix G H i j : ℝ) * v i * v j
      = ∑ x : Fin m ⊕ Fin n, ∑ y : Fin m ⊕ Fin n,
          (blockDiagMatrix G H (finSumFinEquiv x) (finSumFinEquiv y) : ℝ) *
            v (finSumFinEquiv x) * v (finSumFinEquiv y) := by
        rw [← Equiv.sum_comp finSumFinEquiv]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Equiv.sum_comp finSumFinEquiv]
    _ = _ := by
        simp only [Fintype.sum_sum_type]
        simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          blockDiagMatrix_apply_inl_inl, blockDiagMatrix_apply_inr_inr,
          blockDiagMatrix_apply_inl_inr, blockDiagMatrix_apply_inr_inl,
          Int.cast_zero, zero_mul, Finset.sum_const_zero,
          add_zero, zero_add]

lemma realForm_orth_posDef {m n : ℕ} (D : EvenGram m) (E : EvenGram n)
    (hD : (realForm D.G).PosDef) (hE : (realForm E.G).PosDef) :
    (realForm (D.orth E).G).PosDef := by
  intro v hv
  show 0 < realForm (blockDiagMatrix D.G E.G) v
  rw [realForm_blockDiagMatrix]
  set vL : Fin m → ℝ := fun i => v (Fin.castAdd n i)
  set vR : Fin n → ℝ := fun j => v (Fin.natAdd m j)
  have hvne : vL ≠ 0 ∨ vR ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨hL0, hR0⟩ := h
    apply hv
    funext i
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
    cases x with
    | inl a =>
      have h1 : v (Fin.castAdd n a) = 0 := congrFun hL0 a
      simpa [finSumFinEquiv_apply_left] using h1
    | inr b =>
      have h1 : v (Fin.natAdd m b) = 0 := congrFun hR0 b
      simpa [finSumFinEquiv_apply_right] using h1
  have hDnonneg : 0 ≤ realForm D.G vL := by
    by_cases h : vL = 0
    · rw [h]; simp
    · exact le_of_lt (hD vL h)
  have hEnonneg : 0 ≤ realForm E.G vR := by
    by_cases h : vR = 0
    · rw [h]; simp
    · exact le_of_lt (hE vR h)
  rcases hvne with h | h
  · have hpos := hD vL h
    linarith
  · have hpos := hE vR h
    linarith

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

/-! ### The lattices `A₂²` and `E₆²`, and the lattice form of Theorem O1 -/

noncomputable def A2sq : EvenGram 4 := A2Gram.orth A2Gram
noncomputable def E6sq : EvenGram 12 := DE6.orth DE6

theorem isometric_disc_A2sq :
    Isometric (discForm A2sq) (orth (cyclicForm 3 1 1) (cyclicForm 3 1 1)) :=
  isometric_trans (isometric_disc_orth A2Gram A2Gram)
    (isometric_orth_congr isometric_disc_A2 isometric_disc_A2)

theorem isometric_disc_E6sq :
    Isometric (discForm E6sq) (orth (cyclicForm 3 1 2) (cyclicForm 3 1 2)) :=
  isometric_trans (isometric_disc_orth DE6 DE6)
    (isometric_orth_congr isometric_disc_DE6 isometric_disc_DE6)

/-- **Lattice form of Theorem O1** (Paper A §5): `A₂ ⊕ A₂` (rank 4) and `E₆ ⊕ E₆`
(rank 12) have isometric discriminant forms. -/
theorem isometric_disc_A2sq_E6sq :
    Isometric (discForm A2sq) (discForm E6sq) :=
  isometric_trans isometric_disc_A2sq
    (isometric_trans O311_sq_iso_O312_sq (isometric_symm isometric_disc_E6sq))

lemma A2Gram_det_natAbs : A2Gram.G.det.natAbs = 3 := by
  change A2Matrix.det.natAbs = 3
  rw [A2Matrix_det]
  rfl

lemma DE6_det_natAbs : DE6.G.det.natAbs = 3 := by
  change E6G.det.natAbs = 3
  rw [E6G_det]
  rfl

lemma A2sq_det_natAbs : A2sq.G.det.natAbs = 9 := by
  rw [A2sq, orth_det_natAbs, A2Gram_det_natAbs]

lemma E6sq_det_natAbs : E6sq.G.det.natAbs = 9 := by
  rw [E6sq, orth_det_natAbs, DE6_det_natAbs]

lemma A2sq_posDef : (realForm A2sq.G).PosDef :=
  realForm_orth_posDef A2Gram A2Gram A2_realForm_posDef A2_realForm_posDef

lemma E6sq_posDef : (realForm E6sq.G).PosDef :=
  realForm_orth_posDef DE6 DE6 E6_realForm_posDef E6_realForm_posDef

theorem A2sq_signature : A2sq.signature = 4 :=
  EvenGram.signature_of_posDef A2sq A2sq_posDef

theorem E6sq_signature : E6sq.signature = 12 :=
  EvenGram.signature_of_posDef E6sq E6sq_posDef

theorem A2sq_signatureMod8 : A2sq.signatureMod8 = 4 := by
  rw [EvenGram.signatureMod8, A2sq_signature]
  decide

theorem E6sq_signatureMod8 : E6sq.signatureMod8 = 4 := by
  rw [EvenGram.signatureMod8, E6sq_signature]
  decide

end PaperA

/-! ## The root lattice `D₄` and the minimal `c = 4` example `F₁ = D₄` -/

namespace PaperA
open Matrix

/-- The `D₄` Cartan matrix. -/
def D4Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, -1, 0, 0;
     -1, 2, -1, -1;
     0, -1, 2, 0;
     0, -1, 0, 2]

/-- The adjugate of the `D₄` Cartan matrix. -/
def D4adj : Matrix (Fin 4) (Fin 4) ℤ :=
  !![4, 4, 2, 2;
     4, 8, 4, 4;
     2, 4, 4, 2;
     2, 4, 2, 4]

set_option maxRecDepth 10000 in
lemma D4Matrix_det : D4Matrix.det = 4 := by decide

set_option maxRecDepth 10000 in
lemma D4Matrix_adj_mul : D4Matrix * D4adj = 4 • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by decide

set_option maxRecDepth 10000 in
lemma D4adj_Matrix_mul : D4adj * D4Matrix = 4 • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by decide

set_option maxRecDepth 10000 in
lemma D4Matrix_isSymm : D4Matrix.IsSymm := by
  rw [Matrix.IsSymm]
  decide

lemma D4Matrix_even_diag : ∀ i, Even (D4Matrix i i) := by
  intro i
  fin_cases i <;> norm_num [D4Matrix]

/-- The even Gram matrix of the root lattice `D₄`. -/
noncomputable def D4Gram : EvenGram 4 where
  G := D4Matrix
  isSymm := D4Matrix_isSymm
  even_diag := D4Matrix_even_diag
  det_ne_zero := by rw [D4Matrix_det]; norm_num

def D4invQ : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 1, 1/2, 1/2;
     1, 2, 1, 1;
     1/2, 1, 1, 1/2;
     1/2, 1, 1/2, 1]

lemma D4invQ_left : D4invQ * D4Gram.Gq = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, D4invQ, D4Gram, EvenGram.Gq, D4Matrix] <;>
    norm_num

lemma D4_Ginv_eq : D4Gram.Ginv = D4invQ := by
  unfold EvenGram.Ginv
  apply Matrix.inv_eq_left_inv
  exact D4invQ_left

lemma D4_qform_eq (v : Fin 4 → ℤ) :
    D4Gram.qform v = ((∑ i : Fin 4, ∑ j : Fin 4, v i * (D4adj i j * v j) : ℤ) : ℚ) / 8 := by
  have hD4inv : D4invQ = (1 / 4 : ℚ) • (D4adj.map (Int.cast : ℤ → ℚ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D4invQ, D4adj] <;> norm_num
  unfold EvenGram.qform EvenGram.bform
  rw [D4_Ginv_eq, hD4inv]
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    zq_apply, Fin.sum_univ_four]
  push_cast
  ring

/-- Reduction map `ℤ⁴ → (ℤ/2)²` with kernel `D₄`. -/
def d4Psi : (Fin 4 → ℤ) →+ ZMod 2 × ZMod 2 where
  toFun v := ((v 0 : ZMod 2) + (v 2 : ZMod 2), (v 0 : ZMod 2) + (v 3 : ZMod 2))
  map_zero' := by simp
  map_add' := by
    intro v w
    apply Prod.ext <;>
      simp only [Prod.mk_add_mk, Pi.add_apply, Int.cast_add] <;> ring

lemma d4Psi_vanishes (u : Fin 4 → ℤ) : d4Psi (D4Matrix.mulVec u) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  apply Prod.ext
  · simp [d4Psi, D4Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    linear_combination ((u 0 : ZMod 2) + (u 1 : ZMod 2) + (u 2 : ZMod 2)) * h2
  · simp [d4Psi, D4Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    linear_combination ((u 0 : ZMod 2) + (u 1 : ZMod 2) + (u 3 : ZMod 2)) * h2

lemma d4Psi_surjective : Function.Surjective d4Psi := by
  intro p
  refine ⟨fun i : Fin 4 => if i = 2 then (p.1.val : ℤ) else if i = 3 then (p.2.val : ℤ) else 0, ?_⟩
  apply Prod.ext
  · simp [d4Psi, ZMod.natCast_zmod_val]
  · simp [d4Psi, ZMod.natCast_zmod_val]

noncomputable def d4PsiBar : discGroup D4Gram →+ ZMod 2 × ZMod 2 :=
  QuotientAddGroup.lift (discRel D4Gram) d4Psi (by
    intro v hv
    obtain ⟨u, hu⟩ := (mem_discRel_iff _ v).mp hv
    rw [← hu]
    simpa [EvenGram.Gmul, D4Gram] using d4Psi_vanishes u)

@[simp] lemma d4PsiBar_mk (v : Fin 4 → ℤ) :
    d4PsiBar (QuotientAddGroup.mk v) = d4Psi v := rfl

lemma card_discGroup_D4 : Fintype.card (discGroup D4Gram) = 4 := by
  rw [card_discGroup_fintype D4Gram]
  change D4Matrix.det.natAbs = 4
  rw [D4Matrix_det]
  rfl

lemma d4PsiBar_surjective : Function.Surjective d4PsiBar := by
  intro p
  obtain ⟨v, hv⟩ := d4Psi_surjective p
  exact ⟨QuotientAddGroup.mk v, by simpa [d4PsiBar_mk] using hv⟩

lemma d4PsiBar_bijective : Function.Bijective d4PsiBar := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨d4PsiBar_surjective, ?_⟩
  rw [card_discGroup_D4]
  simp [Fintype.card_prod, ZMod.card]

noncomputable def D4Equiv : discGroup D4Gram ≃+ (ZMod 2 × ZMod 2) :=
  AddEquiv.ofBijective d4PsiBar d4PsiBar_bijective

/-- Chosen representative vector for each class of `(ℤ/2)²` under `d4Psi`. -/
def d4Pre (r : ZMod 2 × ZMod 2) : Fin 4 → ℤ :=
  fun i => if i = 2 then (r.1.val : ℤ) else if i = 3 then (r.2.val : ℤ) else 0

lemma d4Psi_d4Pre (r : ZMod 2 × ZMod 2) : d4Psi (d4Pre r) = r := by
  rcases r with ⟨a, b⟩
  apply Prod.ext
  · show ((d4Pre (a, b) 0 : ZMod 2) + (d4Pre (a, b) 2 : ZMod 2)) = a
    simp [d4Pre, ZMod.natCast_zmod_val]
  · show ((d4Pre (a, b) 0 : ZMod 2) + (d4Pre (a, b) 3 : ZMod 2)) = b
    simp [d4Pre, ZMod.natCast_zmod_val]

/-- The discriminant form of `D₄` on the four chosen coset representatives. -/
lemma D4_discForm_d4Pre (r : ZMod 2 × ZMod 2) :
    discForm D4Gram (QuotientAddGroup.mk (d4Pre r)) = qF1 r := by
  rcases r with ⟨a, b⟩
  rw [discForm_apply, D4_qform_eq]
  have ha : a.val = 0 ∨ a.val = 1 := by
    have := ZMod.val_lt a; omega
  have hb : b.val = 0 ∨ b.val = 1 := by
    have := ZMod.val_lt b; omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [d4Pre, qF1, qF1Num, Fin.sum_univ_four, D4adj, ha, hb] <;>
    norm_num

/-- **`F₁ = D₄`** (Paper A §5, minimal `c = 4` examples): the root lattice `D₄`
realises the form `F₁ = ((ℤ/2)², (x² + xy + y²)/2)`. -/
theorem isometric_disc_D4_qF1 : Isometric (discForm D4Gram) qF1 := by
  refine ⟨D4Equiv, ?_⟩
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ v =>
    have hmk : (QuotientAddGroup.mk v : discGroup D4Gram) =
        (QuotientAddGroup.mk (d4Pre (d4Psi v)) : discGroup D4Gram) := by
      apply d4PsiBar_bijective.1
      rw [d4PsiBar_mk, d4PsiBar_mk, d4Psi_d4Pre]
    rw [hmk]
    have h2 : D4Equiv (QuotientAddGroup.mk (d4Pre (d4Psi v))) = d4Psi v := by
      show d4PsiBar (QuotientAddGroup.mk (d4Pre (d4Psi v))) = d4Psi v
      rw [d4PsiBar_mk, d4Psi_d4Pre]
    rw [h2]
    exact (D4_discForm_d4Pre (d4Psi v)).symm

lemma D4_realForm_posDef : (realForm D4Gram.G).PosDef := by
  intro v hv
  have hform : realForm D4Gram.G v =
      2 * (v 0 - v 1 / 2) ^ 2 + (3 / 2 : ℝ) * (v 1 - (2 / 3 : ℝ) * v 2 -
        (2 / 3 : ℝ) * v 3) ^ 2 + (4 / 3 : ℝ) * (v 2 - v 3 / 2) ^ 2 + (v 3) ^ 2 := by
    rw [realForm_apply]
    simp [D4Gram, D4Matrix, Fin.sum_univ_four]
    ring
  rw [hform]
  set z0 : ℝ := v 0 - v 1 / 2
  set z1 : ℝ := v 1 - (2 / 3 : ℝ) * v 2 - (2 / 3 : ℝ) * v 3
  set z2 : ℝ := v 2 - v 3 / 2
  set z3 : ℝ := v 3
  have hderive : z0 = 0 → z1 = 0 → z2 = 0 → z3 = 0 → v = 0 := by
    intro h0 h1 h2 h3
    dsimp only [z0, z1, z2, z3] at h0 h1 h2 h3
    have hv3 : v 3 = 0 := h3
    have hv2 : v 2 = 0 := by linarith
    have hv1 : v 1 = 0 := by linarith
    have hv0 : v 0 = 0 := by linarith
    funext i
    fin_cases i
    · exact hv0
    · exact hv1
    · exact hv2
    · exact hv3
  have hnotall : z0 ≠ 0 ∨ z1 ≠ 0 ∨ z2 ≠ 0 ∨ z3 ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    exact hv (hderive h0 h1 h2 h3)
  rcases hnotall with h | h | h | h
  · have hsq : 0 < z0 ^ 2 := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg z1, sq_nonneg z2, sq_nonneg z3]
  · have hsq : 0 < z1 ^ 2 := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg z0, sq_nonneg z2, sq_nonneg z3]
  · have hsq : 0 < z2 ^ 2 := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg z0, sq_nonneg z1, sq_nonneg z3]
  · have hsq : 0 < z3 ^ 2 := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg z0, sq_nonneg z1, sq_nonneg z2]

theorem D4_signature : D4Gram.signature = 4 :=
  EvenGram.signature_of_posDef D4Gram D4_realForm_posDef

theorem D4_signatureMod8 : D4Gram.signatureMod8 = 4 := by
  rw [EvenGram.signatureMod8, D4_signature]
  decide

lemma D4_det_natAbs : D4Gram.G.det.natAbs = 4 := by
  change D4Matrix.det.natAbs = 4
  rw [D4Matrix_det]
  rfl

end PaperA

/-! ## Rank-one lattices, the `C_r(1)` block, and minimal rank `s_min` -/

namespace PaperA
open Matrix

lemma ratQZ_div_two_pow (A : ℤ) (K : ℕ) :
    ratQZ (((A : ℚ) / ((2 : ℚ) ^ K))) =
      ((((A : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) := by
  unfold ratQZ
  congr 1
  push_cast
  ring

/-- Squaring is compatible with reduction from `ZMod (2^r)` to `ZMod (2^(r+1))`
when `r ≥ 1`. -/
lemma sq_eq_sq_of_zmod_eq {r : ℕ} (hr : 1 ≤ r) {a : ℤ} {z : ZMod (2 ^ r)}
    (h : (a : ZMod (2 ^ r)) = z) :
    (((a ^ 2 : ℤ)) : ZMod (2 ^ (r + 1))) =
      (((z.val : ℤ) ^ 2 : ℤ) : ZMod (2 ^ (r + 1))) := by
  have h1 : (a : ZMod (2 ^ r)) = ((z.val : ℤ) : ZMod (2 ^ r)) := by
    rw [h]
    have hnat : ((z.val : ℤ) : ZMod (2 ^ r)) = ((z.val : ℕ) : ZMod (2 ^ r)) := by
      push_cast
      ring
    rw [hnat]
    exact (ZMod.natCast_zmod_val z).symm
  have hdvd : ((2 ^ r : ℕ) : ℤ) ∣ ((z.val : ℤ) - a) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub a (z.val : ℤ) (2 ^ r)).mp h1
  obtain ⟨k, hk⟩ := hdvd
  refine (ZMod.intCast_eq_intCast_iff_dvd_sub (a ^ 2) ((z.val : ℤ) ^ 2) (2 ^ (r + 1))).mpr ?_
  refine ⟨k * (a + (2 : ℤ) ^ (r - 1) * k), ?_⟩
  have hz : (z.val : ℤ) = a + (2 : ℤ) ^ r * k := by
    have hcast : ((2 ^ r : ℕ) : ℤ) = (2 : ℤ) ^ r := by push_cast; ring
    rw [hcast] at hk
    linarith
  have hcast2 : ((2 ^ (r + 1) : ℕ) : ℤ) = (2 : ℤ) ^ (r + 1) := by push_cast; ring
  rw [hcast2]
  have h2 : (2 : ℤ) ^ (r + 1) = 2 * (2 : ℤ) ^ r := by rw [pow_succ]; ring
  have h3 : (2 : ℤ) ^ r = 2 * (2 : ℤ) ^ (r - 1) := by
    have hs : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hs]
    rw [pow_succ]
    ring
  rw [hz, h2, h3]
  ring

/-- The rank-one even lattice with Gram matrix `(2^r)`, for `r ≥ 1`. -/
noncomputable def gramPow2 (r : ℕ) (hr : 1 ≤ r) : EvenGram 1 where
  G := Matrix.of (fun _ _ : Fin 1 => (2 : ℤ) ^ r)
  isSymm := by
    rw [Matrix.IsSymm]
    ext i j
    simp
  even_diag := by
    intro i
    simp only [Matrix.of_apply]
    refine ⟨(2 : ℤ) ^ (r - 1), ?_⟩
    have hr' : r = (r - 1) + 1 := by omega
    nth_rewrite 1 [hr']
    rw [pow_succ]
    ring
  det_ne_zero := by
    rw [Matrix.det_fin_one]
    simp only [Matrix.of_apply]
    exact pow_ne_zero r (by norm_num)

namespace gramPow2

lemma Gq_eq (r : ℕ) (hr : 1 ≤ r) :
    (gramPow2 r hr).Gq = Matrix.of (fun _ _ : Fin 1 => ((2 : ℚ) ^ r)) := by
  ext i j
  simp [EvenGram.Gq, gramPow2]

lemma Ginv_eq (r : ℕ) (hr : 1 ≤ r) :
    (gramPow2 r hr).Ginv = Matrix.of (fun _ _ : Fin 1 => (((2 : ℚ) ^ r)⁻¹)) := by
  unfold EvenGram.Ginv
  rw [Gq_eq]
  apply Matrix.inv_eq_left_inv
  ext i j
  rw [Matrix.mul_apply]
  simp only [Fin.sum_univ_one, Matrix.of_apply]
  rw [Matrix.one_apply]
  simp only [Subsingleton.elim i j, if_true]
  have h2 : ((2 : ℚ) ^ r) ≠ 0 := pow_ne_zero r (by norm_num)
  field_simp

lemma qform_eq (r : ℕ) (hr : 1 ≤ r) (v : Fin 1 → ℤ) :
    (gramPow2 r hr).qform v = (((v 0 : ℤ) ^ 2 : ℚ) / ((2 : ℚ) ^ (r + 1))) := by
  have h2 : ((2 : ℚ) ^ r) ≠ 0 := pow_ne_zero r (by norm_num)
  simp only [EvenGram.qform, EvenGram.bform, Ginv_eq, Matrix.mulVec, dotProduct, zq_apply]
  simp only [Fin.sum_univ_one, Matrix.of_apply, Pi.mul_apply]
  field_simp
  ring

/-- Evaluation at the unique coordinate, as a homomorphism to `ZMod (2^r)`. -/
noncomputable def evalHom (r : ℕ) (hr : 1 ≤ r) :
    discGroup (gramPow2 r hr) →+ ZMod (2 ^ r) :=
  QuotientAddGroup.lift (discRel (gramPow2 r hr))
    { toFun := fun v : Fin 1 → ℤ => ((v 0 : ℤ) : ZMod (2 ^ r))
      map_zero' := by simp
      map_add' := by intro v w; simp }
    (by
      intro v hv
      obtain ⟨u, hu⟩ := (mem_discRel_iff _ v).mp hv
      have hv0 : v 0 = (2 : ℤ) ^ r * u 0 := by
        have h := congrFun hu 0
        simp [EvenGram.Gmul, gramPow2, Matrix.mulVec, dotProduct, Fin.sum_univ_one] at h
        exact h.symm
      change ((v 0 : ℤ) : ZMod (2 ^ r)) = 0
      rw [hv0, Int.cast_mul]
      have h0 : (((2 : ℤ) ^ r : ℤ) : ZMod (2 ^ r)) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        exact dvd_refl _
      rw [h0, zero_mul])

lemma evalHom_apply (r : ℕ) (hr : 1 ≤ r) (v : Fin 1 → ℤ) :
    evalHom r hr (QuotientAddGroup.mk v) = ((v 0 : ℤ) : ZMod (2 ^ r)) := by
  simp [evalHom]

lemma evalHom_surjective (r : ℕ) (hr : 1 ≤ r) :
    Function.Surjective (evalHom r hr) := by
  intro z
  refine ⟨QuotientAddGroup.mk (fun _ : Fin 1 => (z.val : ℤ)), ?_⟩
  rw [evalHom_apply]
  have h : ((z.val : ℤ) : ZMod (2 ^ r)) = ((z.val : ℕ) : ZMod (2 ^ r)) := by push_cast; ring
  rw [h]
  exact ZMod.natCast_zmod_val z

lemma evalHom_injective (r : ℕ) (hr : 1 ≤ r) :
    Function.Injective (evalHom r hr) := by
  have hker : ∀ x, evalHom r hr x = 0 → x = 0 := by
    intro x hx
    induction x using QuotientAddGroup.induction_on with
    | _ v =>
      rw [evalHom_apply] at hx
      have hdvd : ((2 ^ r : ℕ) : ℤ) ∣ v 0 := by
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (v 0) (2 ^ r)).mp hx
      obtain ⟨k, hk⟩ := hdvd
      rw [QuotientAddGroup.eq_zero_iff]
      rw [mem_discRel_iff]
      refine ⟨fun _ : Fin 1 => k, ?_⟩
      funext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp only [EvenGram.Gmul, gramPow2, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
        Matrix.of_apply, Pi.mul_apply]
      rw [hk]
      push_cast
      ring
  intro x y hxy
  have hsub : x - y = 0 := hker (x - y) (by rw [map_sub, hxy, sub_self])
  exact sub_eq_zero.mp hsub

/-- The discriminant group of `(2^r)` is `ℤ/2^r`. -/
noncomputable def equivZMod (r : ℕ) (hr : 1 ≤ r) :
    discGroup (gramPow2 r hr) ≃+ ZMod (2 ^ r) :=
  AddEquiv.ofBijective (evalHom r hr)
    ⟨evalHom_injective r hr, evalHom_surjective r hr⟩

lemma equivZMod_apply (r : ℕ) (hr : 1 ≤ r) (v : Fin 1 → ℤ) :
    equivZMod r hr (QuotientAddGroup.mk v) = ((v 0 : ℤ) : ZMod (2 ^ r)) := by
  change evalHom r hr (QuotientAddGroup.mk v) = _
  rw [evalHom_apply]

end gramPow2

/-- The `C_r(t)` quadratic form `(ℤ/2^r, t x² / 2^(r+1))`. -/
noncomputable def Cform (r : ℕ) (t : ℤ) (x : ZMod (2 ^ r)) : QZ :=
  ((((t * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1))) : QZ)

/-- The rank-one even lattice `⟨2^r⟩` realises `C_r(1)`. -/
theorem isometric_disc_gramPow2_Cform (r : ℕ) (hr : 1 ≤ r) :
    Isometric (discForm (gramPow2 r hr)) (Cform r 1) := by
  refine ⟨gramPow2.equivZMod r hr, ?_⟩
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ v =>
    rw [gramPow2.equivZMod_apply, discForm_apply]
    have hq : (gramPow2 r hr).qform v =
        ((((v 0 : ℤ) ^ 2 : ℤ) : ℚ) / ((2 : ℚ) ^ (r + 1))) := by
      rw [gramPow2.qform_eq]
      push_cast
      ring
    rw [hq]
    change Cform r 1 ((v 0 : ℤ) : ZMod (2 ^ r)) =
      ratQZ ((((v 0 : ℤ) ^ 2 : ℤ) : ℚ) / ((2 : ℚ) ^ (r + 1)))
    rw [ratQZ_div_two_pow, Cform]
    simp only [one_mul]
    rw [QZ.coe_div_two_pow_eq_iff (K := r + 1)]
    exact (sq_eq_sq_of_zmod_eq (r := r) hr (a := v 0)
      (z := ((v 0 : ℤ) : ZMod (2 ^ r))) (by push_cast; ring)).symm

lemma gramPow2_posDef (r : ℕ) (hr : 1 ≤ r) :
    (realForm (gramPow2 r hr).G).PosDef := by
  intro v hv
  have hform : realForm (gramPow2 r hr).G v = ((2 : ℝ) ^ r) * (v 0) ^ 2 := by
    rw [realForm_apply]
    simp [gramPow2, Fin.sum_univ_one]
    ring
  rw [hform]
  have hv0 : v 0 ≠ 0 := by
    intro h
    apply hv
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact h
  have h2 : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hsq : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero hv0
  positivity

/-- Minimal rank of an even positive definite lattice with a given discriminant form. -/
def IsMinimalRank {A : Type*} [AddCommGroup A] [Fintype A] (q : A → QZ) (n : ℕ) : Prop :=
  (∃ D : EvenGram n, (realForm D.G).PosDef ∧ Isometric (discForm D) q) ∧
    ∀ m : ℕ, (∃ D : EvenGram m, (realForm D.G).PosDef ∧ Isometric (discForm D) q) → n ≤ m

lemma IsMinimalRank.unique {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ} {n m : ℕ}
    (hn : IsMinimalRank q n) (hm : IsMinimalRank q m) : n = m :=
  le_antisymm (hn.2 m hm.1) (hm.2 n hn.1)

/-- **Block value `s_min(C_r(1)) = 1`** (Paper A §4): the rank-one even lattice
`⟨2^r⟩` realises `C_r(1)` and no even positive definite lattice of rank `0` can
realise a nontrivial discriminant form. -/
theorem sMin_Cform_one (r : ℕ) (hr : 1 ≤ r) : IsMinimalRank (Cform r 1) 1 := by
  refine ⟨⟨gramPow2 r hr, gramPow2_posDef r hr, isometric_disc_gramPow2_Cform r hr⟩, ?_⟩
  intro m hm
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · exfalso
    subst hm0
    obtain ⟨D, _, hiso⟩ := hm
    have hc := card_eq_of_isometric hiso
    rw [card_discGroup_fintype D] at hc
    have hdet : D.G.det = 1 := Matrix.det_fin_zero
    rw [hdet] at hc
    simp only [Int.natAbs_one] at hc
    haveI : NeZero (2 ^ r) := ⟨pow_ne_zero r (by norm_num)⟩
    rw [ZMod.card] at hc
    have hge : 2 ≤ 2 ^ r := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    omega
  · exact hmpos

end PaperA


set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

open scoped BigOperators
open Matrix

namespace PaperA

/-! ## Elementary evaluations of small `2`-adic Gauss sums -/

lemma sum_zmod_four (f : ZMod 4 → ℂ) : ∑ x : ZMod 4, f x = f 0 + f 1 + f 2 + f 3 := by
  have h0 : (0 : ZMod 4) ∉ ({1, 2, 3} : Finset (ZMod 4)) := by decide
  have h1 : (1 : ZMod 4) ∉ ({2, 3} : Finset (ZMod 4)) := by decide
  have h2 : (2 : ZMod 4) ∉ ({3} : Finset (ZMod 4)) := by decide
  have huniv : (Finset.univ : Finset (ZMod 4)) = insert 0 (insert 1 (insert 2 {3})) := by decide
  rw [huniv, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2,
    Finset.sum_singleton]
  ring

lemma zeta8_eq_one_add_I' : zeta8 = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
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

lemma sqrt2_mul_self_c : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h2 : ((Real.sqrt 2 : ℝ) * Real.sqrt 2 : ℝ) = 2 := by
    rw [← sq]; exact this
  exact_mod_cast h2

lemma sqrt2_ne_zero_c : (Real.sqrt 2 : ℂ) ≠ 0 := by
  intro h0
  have := congrArg (fun z : ℂ => z * z) h0
  simp [sqrt2_mul_self_c] at this

lemma zeta8_pow_seven : zeta8 ^ 7 = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
  rw [zeta8_eq_one_add_I']
  set z : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)
  set w : ℂ := (1 - Complex.I) / (Real.sqrt 2 : ℂ)
  have hzw : z * w = 1 := by
    rw [div_mul_div_comm]
    have hnum : (1 + Complex.I) * (1 - Complex.I) = 2 := by
      have hI := Complex.I_mul_I
      linear_combination -hI
    rw [hnum, sqrt2_mul_self_c]
    norm_num
  have hz8 : z ^ 8 = 1 := by
    rw [show z = zeta8 by rw [zeta8_eq_one_add_I']]
    exact zeta8_pow_eight
  calc z ^ 7 = z ^ 7 * 1 := by rw [mul_one]
    _ = z ^ 7 * (z * w) := by rw [hzw]
    _ = z ^ 8 * w := by ring
    _ = 1 * w := by rw [hz8]
    _ = w := one_mul w
lemma exp_pi_I_mul_odd_int' (a : ℤ) (ha : Odd a) :
    Complex.exp (Real.pi * Complex.I * (a : ℂ)) = -1 := by
  obtain ⟨k, hk⟩ := ha
  have h : Real.pi * Complex.I * (a : ℂ)
      = Real.pi * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hk]; push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma exp_two_pi_I_div_eight_eq_zeta8_pow' (t : ℤ) :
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

lemma cexp_div_eight_eq_zeta8 (t : ℤ) :
    cexp ((((t : ℝ) / 8 : ℝ) : QZ)) = zeta8 ^ ((t % 8).toNat) := by
  rw [show ((((t : ℝ) / 8 : ℝ) : QZ)) = ((t : ℝ) / ((8 : ℕ) : ℝ) : QZ) by norm_num]
  rw [cexp_div_eq_stdAddChar (N := 8) t]
  rw [ZMod.stdAddChar_coe (N := 8) (j := t)]
  exact exp_two_pi_I_div_eight_eq_zeta8_pow' t

lemma cexp_quarter_eq_I : cexp ((((1 : ℤ) : ℝ) / 4 : ℝ) : QZ) = Complex.I := by
  have h : ((((1 : ℤ) : ℝ) / 4 : ℝ) : QZ) = ((((2 : ℤ) : ℝ) / 8 : ℝ) : QZ) := by
    congr 1; norm_num
  rw [h, cexp_div_eight_eq_zeta8]
  norm_num
  exact zeta8_sq

lemma cexp_three_quarters_eq_neg_I : cexp ((((3 : ℤ) : ℝ) / 4 : ℝ) : QZ) = -Complex.I := by
  have h : ((((3 : ℤ) : ℝ) / 4 : ℝ) : QZ) = ((((6 : ℤ) : ℝ) / 8 : ℝ) : QZ) := by
    congr 1; norm_num
  rw [h, cexp_div_eight_eq_zeta8]
  norm_num
  exact zeta8_pow_six

lemma gaussSum_Cform_one (t : ℤ) :
    gaussSum (Cform 1 t) = 1 + cexp ((((t : ℝ) / 4 : ℝ) : QZ)) := by
  change (∑ x : ZMod 2, cexp (Cform 1 t x)) = _
  rw [sum_zmod_two]
  have h0 : cexp (Cform 1 t 0) = 1 := by
    have : Cform 1 t (0 : ZMod 2) = 0 := by unfold Cform; simp
    rw [this, cexp_zero]
  have h1 : cexp (Cform 1 t 1) = cexp ((((t : ℝ) / 4 : ℝ) : QZ)) := by
    congr 1
    unfold Cform
    rw [show (((1 : ZMod 2).val : ℤ)) = 1 by decide]
    congr 1
    push_cast <;> ring
  rw [h0, h1]

lemma gaussSum_Cform_two (t : ℤ) (ht : Odd t) :
    gaussSum (Cform 2 t) = 2 * cexp ((((t : ℝ) / 8 : ℝ) : QZ)) := by
  change (∑ x : ZMod 4, cexp (Cform 2 t x)) = _
  rw [sum_zmod_four]
  have h0 : Cform 2 t (0 : ZMod 4) = 0 := by unfold Cform; simp
  have h1 : Cform 2 t (1 : ZMod 4) = ((((t : ℝ) / 8 : ℝ) : QZ)) := by
    unfold Cform
    rw [show (((1 : ZMod 4).val : ℤ)) = 1 by decide]
    congr 1
    push_cast
    ring
  have h2 : Cform 2 t (2 : ZMod 4) = ((((t : ℝ) / 2 : ℝ) : QZ)) := by
    unfold Cform
    rw [show (((2 : ZMod 4).val : ℤ)) = 2 by decide]
    congr 1
    push_cast
    ring
  have h3 : Cform 2 t (3 : ZMod 4) = ((((t : ℝ) / 8 : ℝ) : QZ)) := by
    unfold Cform
    rw [show (((3 : ZMod 4).val : ℤ)) = 3 by decide]
    rw [QZ.coe_eq_iff]
    refine ⟨t, ?_⟩
    push_cast
    ring
  rw [h0, h1, h2, h3, cexp_zero]
  have hce : cexp ((((t : ℝ) / 2 : ℝ) : QZ)) = -1 := by
    have hq : ((((t : ℝ) / 2 : ℝ) : QZ)) = ((((4 * t : ℤ) : ℝ) / 8 : ℝ) : QZ) := by
      congr 1
      push_cast
      ring
    rw [hq, cexp_div_eight_eq_zeta8 (4 * t)]
    obtain ⟨k, hk⟩ := ht
    have hmod : ((4 * t % 8).toNat) = 4 := by
      rw [hk]
      omega
    rw [hmod, zeta8_pow_four]
  rw [hce]
  ring

lemma tau_Cform_one_one : tau (Cform 1 1) = zeta8 := by
  haveI : NeZero (2 ^ 1) := ⟨by norm_num⟩
  rw [tau, gaussSum_Cform_one 1, ZMod.card]
  have h2 : ((2 ^ 1 : ℕ) : ℝ) = 2 := by norm_num
  rw [h2, cexp_quarter_eq_I]
  exact (zeta8_eq_one_add_I').symm

lemma tau_Cform_one_three : tau (Cform 1 3) = zeta8 ^ 7 := by
  haveI : NeZero (2 ^ 1) := ⟨by norm_num⟩
  rw [tau, gaussSum_Cform_one 3, ZMod.card]
  have h2 : ((2 ^ 1 : ℕ) : ℝ) = 2 := by norm_num
  rw [h2, cexp_three_quarters_eq_neg_I]
  exact zeta8_pow_seven.symm

lemma tau_Cform_two (t : ℤ) (ht : Odd t) :
    tau (Cform 2 t) = zeta8 ^ ((t % 8).toNat) := by
  haveI : NeZero (2 ^ 2) := ⟨by norm_num⟩
  rw [tau, gaussSum_Cform_two t ht, ZMod.card]
  have h4 : ((2 ^ 2 : ℕ) : ℝ) = 4 := by norm_num
  rw [h4]
  have hsqrt : (Real.sqrt (4 : ℝ) : ℂ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hsqrt]
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  rw [mul_div_cancel_left₀ _ h2]
  exact cexp_div_eight_eq_zeta8 t

lemma hasPhase_Cform_one_one : HasPhase (Cform 1 1) 1 := by
  rw [HasPhase, tau_Cform_one_one]
  rw [show ((1 : ZMod 8).val) = 1 by decide]
  simp

lemma hasPhase_Cform_one_three : HasPhase (Cform 1 3) 7 := by
  rw [HasPhase, tau_Cform_one_three]
  rw [show ((7 : ZMod 8).val) = 7 by decide]

lemma hasPhase_Cform_two (t : ℤ) (ht : Odd t) : HasPhase (Cform 2 t) (t : ZMod 8) := by
  rw [HasPhase, tau_Cform_two t ht]
  congr 1
  have hv : (((t : ZMod 8).val : ℤ)) = t % 8 := ZMod.val_intCast t
  have hnn : 0 ≤ t % 8 := Int.emod_nonneg t (by norm_num)
  have hlt : t % 8 < 8 := Int.emod_lt_of_pos t (by norm_num)
  omega

end PaperA


set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

open scoped BigOperators
open Matrix

namespace PaperA

/-! ## The block re-decompositions of Paper A §5 -/

/-- Projection `ℤ/4 → ℤ/2` (reduction mod 2). -/
def red24 : ZMod 4 →+ ZMod 2 where
  toFun x := (x.val : ZMod 2)
  map_zero' := by decide
  map_add' := by decide

/-- The injective map `ℤ/2 → ℤ/4`, `x ↦ 2x`. -/
def phi24 : ZMod 2 →+ ZMod 4 where
  toFun x := (2 : ZMod 4) * (x.val : ZMod 4)
  map_zero' := by decide
  map_add' := by decide

/-- Isometry `C₁(3) ⊕ C₂(5) ≅ C₁(1) ⊕ C₂(3)` (Paper A §5, block re-decomposition). -/
def eC : (ZMod 2 × ZMod 4) ≃+ (ZMod 2 × ZMod 4) where
  toFun p := (p.1 + red24 p.2, phi24 p.1 + p.2)
  invFun p := (p.1 + red24 p.2, p.2 - phi24 (p.1 + red24 p.2))
  left_inv := by decide
  right_inv := by decide
  map_add' := by decide

lemma Cform_one_eq_div8 (t : ℤ) (x : ZMod 2) :
    Cform 1 t x = ((((2 * (t * (x.val : ℤ) ^ 2) : ℤ) : ℝ) / ((2 : ℝ) ^ 3) : ℝ) : QZ) := by
  have h := QZ.coe_div_two_pow_shift (K := 2) (M := 3) (by norm_num)
    (t * (x.val : ℤ) ^ 2)
  simpa [Cform] using h

lemma Cform_two_eq_div8 (t : ℤ) (x : ZMod 4) :
    Cform 2 t x = ((((t * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ 3) : ℝ) : QZ) := rfl

lemma binForm_one_eq_div2 (u v s : ℤ) (p : ZMod (2 ^ 1) × ZMod (2 ^ 1)) :
    binForm 1 u v s p =
      ((((u * (p.1.val : ℤ) ^ 2 + v * (p.1.val : ℤ) * (p.2.val : ℤ) +
          s * (p.2.val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ 1) : ℝ) : QZ) := rfl

lemma QZ.div3_add_div3 (A B : ℤ) :
    ((((A : ℝ) / ((2 : ℝ) ^ 3) : ℝ) : QZ) + (((B : ℝ) / ((2 : ℝ) ^ 3) : ℝ) : QZ))
      = ((((A + B : ℤ) : ℝ) / ((2 : ℝ) ^ 3) : ℝ) : QZ) := by
  simpa using QZ.coe_div_add_pow 2 3 A B

lemma QZ.div1_add_div1 (A B : ℤ) :
    ((((A : ℝ) / ((2 : ℝ) ^ 1) : ℝ) : QZ) + (((B : ℝ) / ((2 : ℝ) ^ 1) : ℝ) : QZ))
      = ((((A + B : ℤ) : ℝ) / ((2 : ℝ) ^ 1) : ℝ) : QZ) := by
  simpa using QZ.coe_div_add_pow 2 1 A B

theorem isometric_C13_C25_C11_C23 :
    Isometric (orth (Cform 1 3) (Cform 2 5)) (orth (Cform 1 1) (Cform 2 3)) := by
  refine ⟨eC, ?_⟩
  intro p
  change Cform 1 1 (eC p).1 + Cform 2 3 (eC p).2 =
    Cform 1 3 p.1 + Cform 2 5 p.2
  rw [Cform_one_eq_div8, Cform_two_eq_div8, Cform_one_eq_div8, Cform_two_eq_div8]
  rw [QZ.div3_add_div3, QZ.div3_add_div3]
  rw [QZ.coe_div_two_pow_eq_iff (K := 3)]
  decide +revert

lemma hasPhase_C13_C25 : HasPhase (orth (Cform 1 3) (Cform 2 5)) 4 := by
  have h1 : HasPhase (Cform 1 3) 7 := hasPhase_Cform_one_three
  have h2 : HasPhase (Cform 2 5) 5 := by
    simpa using hasPhase_Cform_two 5 (by decide)
  have h := hasPhase_orth h1 h2
  convert h using 1
  decide

lemma hasPhase_C11_C23 : HasPhase (orth (Cform 1 1) (Cform 2 3)) 4 := by
  have h1 : HasPhase (Cform 1 1) 1 := hasPhase_Cform_one_one
  have h2 : HasPhase (Cform 2 3) 3 := by
    simpa using hasPhase_Cform_two 3 (by decide)
  have h := hasPhase_orth h1 h2
  convert h using 1
  decide

/-- Isometry `F₁ ⊕ F₁ ≅ E₁ ⊕ E₁` (Paper A §5, block re-decomposition). -/
def eF : ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) ≃+
    ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) where
  toFun p := ((p.1.1 + p.2.1, p.1.2 + p.2.1),
    (p.1.1 + p.1.2 + p.2.2, p.1.1 + p.1.2 + p.2.1 + p.2.2))
  invFun p := ((p.1.1 + p.2.1 + p.2.2, p.1.2 + p.2.1 + p.2.2),
    (p.2.1 + p.2.2, p.1.1 + p.1.2 + p.2.1))
  left_inv := by decide
  right_inv := by decide
  map_add' := by decide

theorem isometric_F1sq_E1sq :
    Isometric (orth (binForm 1 1 1 1) (binForm 1 1 1 1))
      (orth (binForm 1 0 1 0) (binForm 1 0 1 0)) := by
  refine ⟨eF, ?_⟩
  intro p
  change binForm 1 0 1 0 (eF p).1 + binForm 1 0 1 0 (eF p).2 =
    binForm 1 1 1 1 p.1 + binForm 1 1 1 1 p.2
  rw [binForm_one_eq_div2, binForm_one_eq_div2, binForm_one_eq_div2, binForm_one_eq_div2]
  rw [QZ.div1_add_div1, QZ.div1_add_div1]
  rw [QZ.coe_div_two_pow_eq_iff (K := 1)]
  decide +revert

lemma gaussSum_binForm_E1 : gaussSum (binForm 1 0 1 0) = 2 := by
  rw [gaussSum]
  simp only [Fintype.sum_prod_type]
  change (∑ a : ZMod 2, ∑ b : ZMod 2, cexp (binForm 1 0 1 0 (a, b))) = 2
  simp only [sum_zmod_two]
  have h00 : cexp (binForm 1 0 1 0 (0, 0)) = 1 := by
    have : binForm 1 0 1 0 ((0 : ZMod 2), (0 : ZMod 2)) = 0 := by
      unfold binForm; simp
    rw [this, cexp_zero]
  have h10 : cexp (binForm 1 0 1 0 (1, 0)) = 1 := by
    have : binForm 1 0 1 0 ((1 : ZMod 2), (0 : ZMod 2)) = 0 := by
      unfold binForm; simp
    rw [this, cexp_zero]
  have h01 : cexp (binForm 1 0 1 0 (0, 1)) = 1 := by
    have : binForm 1 0 1 0 ((0 : ZMod 2), (1 : ZMod 2)) = 0 := by
      unfold binForm; simp
    rw [this, cexp_zero]
  have h11 : cexp (binForm 1 0 1 0 (1, 1)) = -1 := by
    have hq : binForm 1 0 1 0 ((1 : ZMod 2), (1 : ZMod 2)) =
        ((((1 : ℤ) : ℝ) / ((2 : ℝ) ^ 1) : ℝ) : QZ) := by
      unfold binForm
      rw [show (((1 : ZMod 2).val : ℤ)) = 1 by decide]
      congr 1
    rw [hq, cexp_half]
  rw [h00, h10, h01, h11]
  ring

lemma hasPhase_binForm_E1 : HasPhase (binForm 1 0 1 0) 0 := by
  rw [HasPhase, tau, gaussSum_binForm_E1]
  norm_num

lemma hasPhase_binForm_F1 : HasPhase (binForm 1 1 1 1) 4 := by
  rw [← qF1_eq_binForm]
  exact hasPhase_qF1

lemma hasPhase_F1sq : HasPhase (orth (binForm 1 1 1 1) (binForm 1 1 1 1)) 0 := by
  have h := hasPhase_orth hasPhase_binForm_F1 hasPhase_binForm_F1
  convert h using 1
  decide

lemma hasPhase_E1sq : HasPhase (orth (binForm 1 0 1 0) (binForm 1 0 1 0)) 0 := by
  have h := hasPhase_orth hasPhase_binForm_E1 hasPhase_binForm_E1
  convert h using 1
  decide

end PaperA


set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

open scoped BigOperators
open Matrix

namespace PaperA

/-! ## Negation of the discriminant form -/

namespace EvenGram

variable {n : ℕ} (D : EvenGram n)

lemma neg_Gq : D.neg.Gq = - D.Gq := by
  ext i j
  simp [EvenGram.Gq, EvenGram.neg]

lemma neg_Ginv : D.neg.Ginv = - D.Ginv := by
  unfold EvenGram.Ginv
  rw [D.neg_Gq]
  apply Matrix.inv_eq_left_inv
  calc -D.Ginv * -D.Gq = D.Ginv * D.Gq := by
        rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    _ = 1 := D.Ginv_mul_Gq

lemma neg_bform (v w : Fin n → ℤ) : D.neg.bform v w = - D.bform v w := by
  rw [EvenGram.bform, EvenGram.bform, D.neg_Ginv]
  simp only [Matrix.neg_mulVec, dotProduct_neg]

lemma neg_qform (v : Fin n → ℤ) : D.neg.qform v = - D.qform v := by
  rw [EvenGram.qform, EvenGram.qform, D.neg_bform]
  ring

lemma discRel_neg : discRel D.neg = discRel D := by
  ext v
  rw [mem_discRel_iff, mem_discRel_iff]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨-u, ?_⟩
    simp [EvenGram.Gmul, EvenGram.neg, Matrix.mulVec_neg, Matrix.neg_mulVec]
  · rintro ⟨u, rfl⟩
    refine ⟨-u, ?_⟩
    simp [EvenGram.Gmul, EvenGram.neg, Matrix.mulVec_neg, Matrix.neg_mulVec]

end EvenGram

theorem isometric_disc_neg {n : ℕ} (D : EvenGram n) :
    Isometric (discForm D.neg) (fun x => - discForm D x) := by
  let e : discGroup D.neg ≃+ discGroup D :=
    QuotientAddGroup.quotientAddEquivOfEq D.discRel_neg
  refine ⟨e, ?_⟩
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ v =>
    have he : e (QuotientAddGroup.mk v) = QuotientAddGroup.mk v :=
      QuotientAddGroup.quotientAddEquivOfEq_mk D.discRel_neg v
    rw [he]
    change - discForm D (QuotientAddGroup.mk v) = discForm D.neg (QuotientAddGroup.mk v)
    rw [discForm_apply, discForm_apply, D.neg_qform]
    exact (ratQZ_neg (D.qform v)).symm

/-! ## Basic isometry helpers and negation of `C`-blocks -/

lemma isometric_of_pointwise {A : Type*} [AddCommGroup A] {q q' : A → QZ}
    (h : ∀ x, q x = q' x) : Isometric q q' :=
  ⟨AddEquiv.refl A, fun x => (h x).symm⟩

lemma isometric_neg {A B : Type*} [AddCommGroup A] [AddCommGroup B] {q : A → QZ} {q' : B → QZ}
    (h : Isometric q q') : Isometric (fun x => - q x) (fun x => - q' x) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun x => ?_⟩
  simp only [Pi.neg_apply]
  rw [he x]

lemma Cform_neg_t (r : ℕ) (t : ℤ) (x : ZMod (2 ^ r)) :
    - Cform r t x = Cform r (-t) x := by
  unfold Cform
  rw [QZ.neg_coe_div]
  congr 1
  push_cast
  ring

lemma Cform_two_neg_three_eq_five : Cform 2 (-3) = Cform 2 5 := by
  funext x
  unfold Cform
  rw [QZ.coe_div_two_pow_eq_iff (K := 3)]
  have h1 : (-3 : ZMod 8) = 5 := by decide
  push_cast
  rw [h1]

lemma Cform_one_neg_one_eq_three : Cform 1 (-1) = Cform 1 3 := by
  funext x
  unfold Cform
  rw [QZ.coe_div_two_pow_eq_iff (K := 2)]
  have h1 : (-1 : ZMod 4) = 3 := by decide
  push_cast
  rw [h1]

lemma cyclicForm_three_neg_one_eq_two :
    cyclicForm 3 1 (-1) = cyclicForm 3 1 2 := by
  funext x
  unfold cyclicForm
  rw [QZ.coe_div_pow_eq_iff' (by norm_num : (3 : ℕ) ≠ 0)]
  have h1 : (-1 : ZMod 3) = 2 := by decide
  push_cast
  rw [h1]

/-! ## The lattice `A₃` (rank 3, determinant 4) -/

def A3Matrix : Matrix (Fin 3) (Fin 3) ℤ := !![2, -1, 0; -1, 2, -1; 0, -1, 2]

lemma A3Matrix_det : A3Matrix.det = 4 := by decide

def A3Gram : EvenGram 3 where
  G := A3Matrix
  isSymm := by unfold A3Matrix; decide
  even_diag := by intro i; fin_cases i <;> decide
  det_ne_zero := by rw [A3Matrix_det]; norm_num

def A3adj : Matrix (Fin 3) (Fin 3) ℤ := !![3, 2, 1; 2, 4, 2; 1, 2, 3]

lemma A3adj_quad (v : Fin 3 → ℤ) :
    (∑ i : Fin 3, ∑ j : Fin 3, v i * (A3adj i j * v j)) =
      3 * (v 0) ^ 2 + 4 * (v 1) ^ 2 + 3 * (v 2) ^ 2 +
        4 * (v 0) * (v 1) + 2 * (v 0) * (v 2) + 4 * (v 1) * (v 2) := by
  simp [Fin.sum_univ_three, A3adj]
  ring

def A3invQ : Matrix (Fin 3) (Fin 3) ℚ :=
  !![3/4, 1/2, 1/4; 1/2, 1, 1/2; 1/4, 1/2, 3/4]

lemma A3invQ_left : A3invQ * A3Gram.Gq = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, A3invQ, A3Gram, EvenGram.Gq, A3Matrix] <;>
    norm_num

lemma A3_Ginv_eq : A3Gram.Ginv = A3invQ := by
  unfold EvenGram.Ginv
  apply Matrix.inv_eq_left_inv
  exact A3invQ_left

lemma A3_qform_eq (v : Fin 3 → ℤ) :
    A3Gram.qform v = ((∑ i : Fin 3, ∑ j : Fin 3, v i * (A3adj i j * v j) : ℤ) : ℚ) / 8 := by
  have hA3inv : A3invQ = (1 / 4 : ℚ) • (A3adj.map (Int.cast : ℤ → ℚ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A3invQ, A3adj] <;> norm_num
  unfold EvenGram.qform EvenGram.bform
  rw [A3_Ginv_eq, hA3inv]
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    zq_apply, Fin.sum_univ_three]
  push_cast
  ring

lemma A3_quad_int (v : Fin 3 → ℤ) :
    (∑ i : Fin 3, ∑ j : Fin 3, v i * (A3adj i j * v j)) -
        3 * (v 0 + 2 * v 1 + 3 * v 2) ^ 2 =
      -8 * ((v 1) ^ 2 + 3 * (v 2) ^ 2 + (v 0) * (v 1) +
        2 * (v 0) * (v 2) + 4 * (v 1) * (v 2)) := by
  rw [A3adj_quad]
  ring

def psi3 : (Fin 3 → ℤ) →+ ZMod 4 where
  toFun v := (v 0 : ZMod 4) + 2 * (v 1 : ZMod 4) + 3 * (v 2 : ZMod 4)
  map_zero' := by simp
  map_add' := by
    intro v u
    simp only [Pi.add_apply, Int.cast_add]
    ring

lemma psi3_vanishes (u : Fin 3 → ℤ) : psi3 (A3Matrix.mulVec u) = 0 := by
  have h4 : (4 : ZMod 4) = 0 := by decide
  simp [psi3, A3Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  linear_combination (u 2 : ZMod 4) * h4

noncomputable def psiBar3 : discGroup A3Gram →+ ZMod 4 :=
  QuotientAddGroup.lift (discRel A3Gram) psi3 (by
    intro v hv
    obtain ⟨u, hu⟩ := (mem_discRel_iff _ v).mp hv
    rw [← hu]
    simpa [EvenGram.Gmul, A3Gram] using psi3_vanishes u)

@[simp] lemma psiBar3_mk (v : Fin 3 → ℤ) :
    psiBar3 (QuotientAddGroup.mk v) = psi3 v := rfl

lemma psiBar3_surjective : Function.Surjective psiBar3 := by
  intro z
  refine ⟨QuotientAddGroup.mk (fun i : Fin 3 => if i = 0 then (z.val : ℤ) else 0), ?_⟩
  simp only [psiBar3_mk, psi3, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have h1 : ¬ (1 : Fin 3) = 0 := by decide
  have h2 : ¬ (2 : Fin 3) = 0 := by decide
  simp [h1, h2]

lemma card_discGroup_A3 : Fintype.card (discGroup A3Gram) = 4 := by
  rw [card_discGroup_fintype A3Gram]
  change A3Matrix.det.natAbs = 4
  rw [A3Matrix_det]
  rfl

lemma psiBar3_bijective : Function.Bijective psiBar3 := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨psiBar3_surjective, ?_⟩
  rw [card_discGroup_A3, ZMod.card]

noncomputable def A3EquivZMod4 : discGroup A3Gram ≃+ ZMod 4 :=
  AddEquiv.ofBijective psiBar3 psiBar3_bijective

lemma Cform_two_three_intCast (A : ℤ) :
    Cform 2 3 (A : ZMod 4) = ratQZ (3 * (A : ℚ) ^ 2 / 8) := by
  have hv : Cform 2 3 (A : ZMod 4) =
      ratQZ (3 * ((((A : ZMod 4).val : ℤ) : ℚ)) ^ 2 / 8) := by
    unfold Cform ratQZ
    congr 1
    push_cast
    ring
  rw [hv]
  apply (ratQZ_eq_iff _ _).mpr
  have hdvd : (4 : ℤ) ∣ A - (((A : ZMod 4).val : ℤ)) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd (A - (((A : ZMod 4).val : ℤ))) 4).mp ?_
    push_cast
    rw [ZMod.natCast_zmod_val]
    simp
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨3 * (-k * (((A : ZMod 4).val : ℤ)) - 2 * k ^ 2), ?_⟩
  have hA : (A : ℚ) = ((((A : ZMod 4).val : ℤ) : ℚ)) + 4 * (k : ℚ) := by
    have : A = (((A : ZMod 4).val : ℤ)) + 4 * k := by linarith
    exact_mod_cast this
  rw [hA]
  push_cast
  ring

lemma discForm_A3_eq (v : Fin 3 → ℤ) :
    Cform 2 3 (psi3 v) = discForm A3Gram (QuotientAddGroup.mk v) := by
  have hpsi : psi3 v = ((v 0 + 2 * v 1 + 3 * v 2 : ℤ) : ZMod 4) := by
    simp [psi3]
  rw [hpsi, Cform_two_three_intCast, discForm_apply, A3_qform_eq]
  apply (ratQZ_eq_iff _ _).mpr
  have hq := A3_quad_int v
  refine ⟨(v 1) ^ 2 + 3 * (v 2) ^ 2 + (v 0) * (v 1) +
      2 * (v 0) * (v 2) + 4 * (v 1) * (v 2), ?_⟩
  have hqQ : ((∑ i : Fin 3, ∑ j : Fin 3, v i * (A3adj i j * v j) : ℤ) : ℚ) =
      3 * ((v 0 + 2 * v 1 + 3 * v 2 : ℤ) : ℚ) ^ 2 - 8 * (((v 1) ^ 2 + 3 * (v 2) ^ 2 +
        (v 0) * (v 1) + 2 * (v 0) * (v 2) + 4 * (v 1) * (v 2) : ℤ) : ℚ) := by
    have := congrArg (Int.cast : ℤ → ℚ) hq
    push_cast at this ⊢
    linarith
  rw [hqQ]
  push_cast
  ring


lemma isometric_disc_A3 : Isometric (discForm A3Gram) (Cform 2 3) := by
  refine ⟨A3EquivZMod4, ?_⟩
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ v =>
    change Cform 2 3 (psi3 v) = discForm A3Gram (QuotientAddGroup.mk v)
    exact discForm_A3_eq v

lemma A3_realForm_posDef : (realForm A3Gram.G).PosDef := by
  intro v hv
  have hform : realForm A3Gram.G v =
      (v 0) ^ 2 + (v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + (v 2) ^ 2 := by
    rw [realForm_apply]
    simp [A3Gram, A3Matrix, Fin.sum_univ_three]
    ring
  rw [hform]
  by_contra hle
  push_neg at hle
  have h0 : (v 0) ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2), sq_nonneg (v 2)]
  have h1 : (v 0 - v 1) ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2), sq_nonneg (v 2)]
  have h2 : (v 1 - v 2) ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2), sq_nonneg (v 2)]
  have h3 : (v 2) ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2), sq_nonneg (v 2)]
  have e0 : v 0 = 0 := sq_eq_zero_iff.mp h0
  have e1 : v 0 - v 1 = 0 := sq_eq_zero_iff.mp h1
  have e2 : v 1 - v 2 = 0 := sq_eq_zero_iff.mp h2
  have e3 : v 2 = 0 := sq_eq_zero_iff.mp h3
  apply hv
  funext i
  fin_cases i
  · change v 0 = 0; exact e0
  · change v 1 = 0; linarith [e0, e1]
  · change v 2 = 0; exact e3

noncomputable def A3A1 : EvenGram 4 := A3Gram.orth (gramPow2 1 (by norm_num))

lemma A3A1_posDef : (realForm A3A1.G).PosDef :=
  realForm_orth_posDef A3Gram (gramPow2 1 (by norm_num))
    A3_realForm_posDef (gramPow2_posDef 1 (by norm_num))

lemma A3A1_signature : A3A1.signature = 4 := EvenGram.signature_of_posDef A3A1 A3A1_posDef

lemma A3A1_neg_signature : A3A1.neg.signature = -4 := by
  rw [EvenGram.signature_neg, A3A1_signature]

lemma isometric_disc_A3A1 :
    Isometric (discForm A3A1) (orth (Cform 1 1) (Cform 2 3)) := by
  have h := isometric_trans (isometric_disc_orth A3Gram (gramPow2 1 (by norm_num)))
    (isometric_orth_congr isometric_disc_A3 (isometric_disc_gramPow2_Cform 1 (by norm_num)))
  exact isometric_trans h (isometric_orth_comm (Cform 2 3) (Cform 1 1))

lemma isometric_disc_A3A1_neg :
    Isometric (discForm A3A1.neg) (orth (Cform 1 3) (Cform 2 5)) := by
  have h1 : Isometric (discForm A3A1.neg) (fun x => - discForm A3A1 x) :=
    isometric_disc_neg A3A1
  have h2 : Isometric (fun x => - discForm A3A1 x)
      (fun x => - (orth (Cform 1 1) (Cform 2 3)) x) :=
    isometric_neg isometric_disc_A3A1
  have h3 : Isometric (fun x => - (orth (Cform 1 1) (Cform 2 3)) x)
      (orth (Cform 1 3) (Cform 2 5)) := by
    refine isometric_of_pointwise ?_
    intro x
    have hA : - Cform 1 1 x.1 = Cform 1 3 x.1 := by
      rw [Cform_neg_t]
      exact congrFun Cform_one_neg_one_eq_three x.1
    have hB : - Cform 2 3 x.2 = Cform 2 5 x.2 := by
      rw [Cform_neg_t]
      exact congrFun Cform_two_neg_three_eq_five x.2
    simp only [orth, Pi.neg_apply]
    rw [neg_add, hA, hB]
  exact isometric_trans h1 (isometric_trans h2 h3)

/-! ## The hyperbolic plane lattice `H₂ = [[0,2],[2,0]]` and the `F₁/E₁` shift -/

def H2Matrix : Matrix (Fin 2) (Fin 2) ℤ := !![0, 2; 2, 0]

lemma H2Matrix_det : H2Matrix.det = -4 := by decide

def H2Gram : EvenGram 2 where
  G := H2Matrix
  isSymm := by unfold H2Matrix; decide
  even_diag := by intro i; fin_cases i <;> decide
  det_ne_zero := by rw [H2Matrix_det]; norm_num

def H2invQ : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1/2; 1/2, 0]

lemma H2invQ_left : H2invQ * H2Gram.Gq = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, H2invQ, H2Gram, EvenGram.Gq, H2Matrix] <;>
    norm_num

lemma H2_Ginv_eq : H2Gram.Ginv = H2invQ := by
  unfold EvenGram.Ginv
  apply Matrix.inv_eq_left_inv
  exact H2invQ_left

lemma H2_qform_eq (v : Fin 2 → ℤ) : H2Gram.qform v = ((v 0 : ℚ) * (v 1 : ℚ)) / 2 := by
  unfold EvenGram.qform EvenGram.bform
  rw [H2_Ginv_eq]
  simp [H2invQ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, zq]
  ring

def h2Psi : (Fin 2 → ℤ) →+ ZMod 2 × ZMod 2 where
  toFun v := ((v 0 : ZMod 2), (v 1 : ZMod 2))
  map_zero' := by simp
  map_add' := by
    intro v u
    simp only [Pi.add_apply, Int.cast_add, Prod.mk_add_mk]

lemma h2Psi_vanishes (u : Fin 2 → ℤ) : h2Psi (H2Matrix.mulVec u) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  simp [h2Psi, H2Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h2]

noncomputable def h2PsiBar : discGroup H2Gram →+ (ZMod 2 × ZMod 2) :=
  QuotientAddGroup.lift (discRel H2Gram) h2Psi (by
    intro v hv
    obtain ⟨u, hu⟩ := (mem_discRel_iff _ v).mp hv
    rw [← hu]
    simpa [EvenGram.Gmul, H2Gram] using h2Psi_vanishes u)

@[simp] lemma h2PsiBar_mk (v : Fin 2 → ℤ) :
    h2PsiBar (QuotientAddGroup.mk v) = h2Psi v := rfl

lemma h2PsiBar_surjective : Function.Surjective h2PsiBar := by
  intro z
  refine ⟨QuotientAddGroup.mk ![ (z.1.val : ℤ), (z.2.val : ℤ)], ?_⟩
  simp only [h2PsiBar_mk, h2Psi, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  apply Prod.ext
  · simp [ZMod.natCast_zmod_val]
  · simp [ZMod.natCast_zmod_val]

lemma card_discGroup_H2 : Fintype.card (discGroup H2Gram) = 4 := by
  rw [card_discGroup_fintype H2Gram]
  change H2Matrix.det.natAbs = 4
  rw [H2Matrix_det]
  rfl

lemma h2PsiBar_bijective : Function.Bijective h2PsiBar := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨h2PsiBar_surjective, ?_⟩
  rw [card_discGroup_H2]
  simp

noncomputable def H2Equiv : discGroup H2Gram ≃+ (ZMod 2 × ZMod 2) :=
  AddEquiv.ofBijective h2PsiBar h2PsiBar_bijective

lemma discForm_H2_eq (v : Fin 2 → ℤ) :
    binForm 1 0 1 0 (h2Psi v) = discForm H2Gram (QuotientAddGroup.mk v) := by
  rw [discForm_apply, H2_qform_eq]
  have hR : (((((v 0 : ℚ) * (v 1 : ℚ)) / 2 : ℚ) : ℝ) : QZ) =
      ((((v 0 * v 1 : ℤ) : ℝ) / ((2 : ℝ) ^ 1) : ℝ) : QZ) := by
    congr 1
    push_cast
    ring
  rw [hR]
  unfold binForm
  rw [QZ.coe_div_two_pow_eq_iff (K := 1)]
  simp only [h2Psi, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  push_cast
  simp [ZMod.natCast_zmod_val]

lemma isometric_disc_H2_E1 : Isometric (discForm H2Gram) (binForm 1 0 1 0) := by
  refine ⟨H2Equiv, ?_⟩
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ v =>
    change binForm 1 0 1 0 (h2Psi v) = discForm H2Gram (QuotientAddGroup.mk v)
    exact discForm_H2_eq v

lemma realSignature_diagonal {n : ℕ} (w : Fin n → ℤ) :
    realSignature (Matrix.diagonal w) =
      ((Finset.univ.filter (fun i => 0 < w i)).card : ℤ) -
      ((Finset.univ.filter (fun i => w i < 0)).card : ℤ) := by
  have hw : realForm (Matrix.diagonal w) =
      QuadraticMap.weightedSumSquares ℝ (fun i => (w i : ℝ)) := by
    ext v
    rw [realForm_apply]
    simp [Matrix.diagonal_apply, QuadraticMap.weightedSumSquares_apply]
    ring
  have heq : QuadraticMap.Equivalent (realForm (Matrix.diagonal w))
      (QuadraticMap.weightedSumSquares ℝ (fun i => (w i : ℝ))) := by
    rw [hw]
    exact ⟨QuadraticMap.IsometryEquiv.refl _⟩
  unfold realSignature realSigPos realSigNeg
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares heq,
      QuadraticForm.sigNeg_of_equiv_weightedSumSquares heq]
  congr 1
  · rw [Set.ncard_eq_toFinset_card']
    simp
  · rw [Set.ncard_eq_toFinset_card']
    simp

def H2P : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]

lemma H2P_det : H2P.det ≠ 0 := by decide

lemma H2_congr : H2Pᵀ * H2Matrix * H2P = !![4, 0; 0, -4] := by decide

lemma H2_signature : H2Gram.signature = 0 := by
  unfold EvenGram.signature
  have hcong := realSignature_congruence H2P H2Matrix H2P_det
  rw [H2_congr] at hcong
  change realSignature H2Matrix = 0
  rw [← hcong]
  have hdiag : (!![4, 0; 0, -4] : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.diagonal ![4, -4] := by
    decide
  rw [hdiag, realSignature_diagonal]
  decide

noncomputable def H2sq : EvenGram 4 := H2Gram.orth H2Gram

def P4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 1, 0, 0; 1, -1, 0, 0; 0, 0, 1, 1; 0, 0, 1, -1]

lemma P4_det : P4.det ≠ 0 := by decide

lemma H2sq_congr : P4ᵀ * H2sq.G * P4 =
    !![4, 0, 0, 0; 0, -4, 0, 0; 0, 0, 4, 0; 0, 0, 0, -4] := by decide

lemma H2sq_signature : H2sq.signature = 0 := by
  unfold EvenGram.signature
  have hcong := realSignature_congruence P4 H2sq.G P4_det
  rw [H2sq_congr] at hcong
  change realSignature H2sq.G = 0
  rw [← hcong]
  have hdiag : (!![4, 0, 0, 0; 0, -4, 0, 0; 0, 0, 4, 0; 0, 0, 0, -4] :
      Matrix (Fin 4) (Fin 4) ℤ) = Matrix.diagonal ![4, -4, 4, -4] := by decide
  rw [hdiag, realSignature_diagonal]
  decide

lemma isometric_disc_H2sq :
    Isometric (discForm H2sq) (orth (binForm 1 0 1 0) (binForm 1 0 1 0)) := by
  refine isometric_trans (isometric_disc_orth H2Gram H2Gram) ?_
  exact isometric_orth_congr isometric_disc_H2_E1 isometric_disc_H2_E1

noncomputable def D4sq : EvenGram 8 := D4Gram.orth D4Gram

lemma D4sq_posDef : (realForm D4sq.G).PosDef :=
  realForm_orth_posDef D4Gram D4Gram D4_realForm_posDef D4_realForm_posDef

lemma D4sq_signature : D4sq.signature = 8 := EvenGram.signature_of_posDef D4sq D4sq_posDef

lemma isometric_disc_D4sq :
    Isometric (discForm D4sq) (orth (binForm 1 1 1 1) (binForm 1 1 1 1)) := by
  have h : Isometric (discForm D4Gram) (binForm 1 1 1 1) := by
    rw [← qF1_eq_binForm]
    exact isometric_disc_D4_qF1
  refine isometric_trans (isometric_disc_orth D4Gram D4Gram) ?_
  exact isometric_orth_congr h h

/-! ## `A₂` and the `O(3,1,·)` shift -/

lemma cyclicForm_neg_t (p k : ℕ) (u : ℤ) (x : ZMod (p ^ k)) :
    - cyclicForm p k u x = cyclicForm p k (-u) x := by
  unfold cyclicForm
  rw [QZ.neg_coe_div]
  congr 1
  push_cast
  ring

lemma A2_signature : A2Gram.signature = 2 := EvenGram.signature_of_posDef A2Gram A2_realForm_posDef

lemma A2sq_neg_signature : A2sq.neg.signature = -4 := by
  rw [EvenGram.signature_neg, A2sq_signature]

lemma isometric_disc_A2sq_neg :
    Isometric (discForm A2sq.neg) (orth (cyclicForm 3 1 2) (cyclicForm 3 1 2)) := by
  have h1 := isometric_disc_neg A2sq
  have h2 : Isometric (fun x => - discForm A2sq x)
      (fun x => - (orth (cyclicForm 3 1 1) (cyclicForm 3 1 1)) x) :=
    isometric_neg isometric_disc_A2sq
  have h3 : Isometric (fun x => - (orth (cyclicForm 3 1 1) (cyclicForm 3 1 1)) x)
      (orth (cyclicForm 3 1 2) (cyclicForm 3 1 2)) := by
    refine isometric_of_pointwise ?_
    intro x
    have hA : - cyclicForm 3 1 1 x.1 = cyclicForm 3 1 2 x.1 := by
      rw [cyclicForm_neg_t]
      exact congrFun cyclicForm_three_neg_one_eq_two x.1
    have hB : - cyclicForm 3 1 1 x.2 = cyclicForm 3 1 2 x.2 := by
      rw [cyclicForm_neg_t]
      exact congrFun cyclicForm_three_neg_one_eq_two x.2
    simp only [orth, Pi.neg_apply]
    rw [neg_add, hA, hB]
  exact isometric_trans h1 (isometric_trans h2 h3)

end PaperA


set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

open scoped BigOperators
open Matrix

namespace PaperA

/-! ## Block value `s_min(O(3,1,1)) = 2` -/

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

/-! ## Phases of the explicit lattices -/

lemma hasPhase_discForm_A2sq : HasPhase (discForm A2sq) 4 := by
  obtain ⟨e, he⟩ := isometric_disc_A2sq
  have h' : HasPhase (orth (cyclicForm 3 1 1) (cyclicForm 3 1 1)) 4 := by
    have h := hasPhase_orth hasPhase_cyclicForm_three_one hasPhase_cyclicForm_three_one
    convert h using 1
    decide
  refine hasPhase_congr e.symm (fun y => ?_) h'
  rw [← he (e.symm y), e.apply_symm_apply]

lemma hasPhase_discForm_E6sq : HasPhase (discForm E6sq) 4 := by
  obtain ⟨e, he⟩ := isometric_disc_E6sq
  have h' : HasPhase (orth (cyclicForm 3 1 2) (cyclicForm 3 1 2)) 4 := by
    have h := hasPhase_orth hasPhase_cyclicForm_three_two hasPhase_cyclicForm_three_two
    convert h using 1
    decide
  refine hasPhase_congr e.symm (fun y => ?_) h'
  rw [← he (e.symm y), e.apply_symm_apply]

lemma hasPhase_O311_sq : HasPhase (orth (cyclicForm 3 1 1) (cyclicForm 3 1 1)) 4 := by
  have h := hasPhase_orth hasPhase_cyclicForm_three_one hasPhase_cyclicForm_three_one
  convert h using 1
  decide

lemma hasPhase_O312_sq : HasPhase (orth (cyclicForm 3 1 2) (cyclicForm 3 1 2)) 4 := by
  have h := hasPhase_orth hasPhase_cyclicForm_three_two hasPhase_cyclicForm_three_two
  convert h using 1
  decide

/-! ## Packaged forms of the Paper A §5 statements -/

/-- **Theorem O1, lattice form** (Paper A §5): `A₂ ⊕ A₂` (rank 4, signature 4) and
`E₆ ⊕ E₆` (rank 12, signature 12) have isometric discriminant forms (of order 9). -/
theorem O1_lattice_form :
    Isometric (discForm A2sq) (discForm E6sq) ∧
    A2sq.signature = 4 ∧ E6sq.signature = 12 ∧
    EvenGram.signatureMod8 A2sq = 4 ∧ EvenGram.signatureMod8 E6sq = 4 ∧
    A2sq.G.det.natAbs = 9 ∧ E6sq.G.det.natAbs = 9 ∧
    HasPhase (discForm A2sq) 4 ∧ HasPhase (discForm E6sq) 4 :=
  ⟨isometric_disc_A2sq_E6sq, A2sq_signature, E6sq_signature,
    A2sq_signatureMod8, E6sq_signatureMod8, A2sq_det_natAbs, E6sq_det_natAbs,
    hasPhase_discForm_A2sq, hasPhase_discForm_E6sq⟩

/-- The positive definite root lattice `D₄` realises `F₁` in rank 4, signature 4. -/
theorem D4_realises_F1 :
    (realForm D4Gram.G).PosDef ∧ D4Gram.signature = 4 ∧
    Isometric (discForm D4Gram) qF1 ∧ HasPhase qF1 4 :=
  ⟨D4_realForm_posDef, D4_signature, isometric_disc_D4_qF1, hasPhase_qF1⟩

/-- **Paper A §5 block re-decomposition** `C₁(3) ⊕ C₂(5) ≅ C₁(1) ⊕ C₂(3)`:
the common form is realised at signatures `−4` and `+4` (by `−(A₃ ⊕ A₁)` and
`A₃ ⊕ A₁`), and has `c = 4`. -/
theorem block_shift_C13_C25 :
    Isometric (orth (Cform 1 3) (Cform 2 5)) (orth (Cform 1 1) (Cform 2 3)) ∧
    HasPhase (orth (Cform 1 3) (Cform 2 5)) 4 ∧
    HasPhase (orth (Cform 1 1) (Cform 2 3)) 4 ∧
    A3A1.signature = 4 ∧ A3A1.neg.signature = -4 ∧
    Isometric (discForm A3A1) (orth (Cform 1 1) (Cform 2 3)) ∧
    Isometric (discForm A3A1.neg) (orth (Cform 1 3) (Cform 2 5)) :=
  ⟨isometric_C13_C25_C11_C23, hasPhase_C13_C25, hasPhase_C11_C23,
    A3A1_signature, A3A1_neg_signature, isometric_disc_A3A1, isometric_disc_A3A1_neg⟩

/-- **Paper A §5 block re-decomposition** `F₁ ⊕ F₁ ≅ E₁ ⊕ E₁`: realised at
signatures `8` (by `D₄ ⊕ D₄`) and `0` (by `H₂ ⊕ H₂`), with `c = 0`. -/
theorem block_shift_F1_E1 :
    Isometric (orth (binForm 1 1 1 1) (binForm 1 1 1 1))
      (orth (binForm 1 0 1 0) (binForm 1 0 1 0)) ∧
    HasPhase (orth (binForm 1 1 1 1) (binForm 1 1 1 1)) 0 ∧
    HasPhase (orth (binForm 1 0 1 0) (binForm 1 0 1 0)) 0 ∧
    D4sq.signature = 8 ∧ H2sq.signature = 0 ∧
    Isometric (discForm D4sq) (orth (binForm 1 1 1 1) (binForm 1 1 1 1)) ∧
    Isometric (discForm H2sq) (orth (binForm 1 0 1 0) (binForm 1 0 1 0)) :=
  ⟨isometric_F1sq_E1sq, hasPhase_F1sq, hasPhase_E1sq,
    D4sq_signature, H2sq_signature, isometric_disc_D4sq, isometric_disc_H2sq⟩

/-- **Paper A §5 block re-decomposition** `O(3,1,1)² ≅ O(3,1,2)²`: realised at
signatures `4` (by `A₂ ⊕ A₂`) and `−4` (by `−(A₂ ⊕ A₂)`), with `c = 4`. -/
theorem block_shift_O311_O312 :
    Isometric (orth (cyclicForm 3 1 1) (cyclicForm 3 1 1))
      (orth (cyclicForm 3 1 2) (cyclicForm 3 1 2)) ∧
    HasPhase (orth (cyclicForm 3 1 1) (cyclicForm 3 1 1)) 4 ∧
    HasPhase (orth (cyclicForm 3 1 2) (cyclicForm 3 1 2)) 4 ∧
    A2sq.signature = 4 ∧ A2sq.neg.signature = -4 ∧
    Isometric (discForm A2sq) (orth (cyclicForm 3 1 1) (cyclicForm 3 1 1)) ∧
    Isometric (discForm A2sq.neg) (orth (cyclicForm 3 1 2) (cyclicForm 3 1 2)) :=
  ⟨O311_sq_iso_O312_sq, hasPhase_O311_sq, hasPhase_O312_sq,
    A2sq_signature, A2sq_neg_signature, isometric_disc_A2sq, isometric_disc_A2sq_neg⟩

end PaperA


set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

open scoped BigOperators Classical
open Matrix

namespace PaperA

noncomputable def scaleEquiv {ι : Type*} (c : ι → ℝ) (hc : ∀ i, c i ≠ 0) :
    (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) where
  toFun x := fun i => c i * x i
  invFun x := fun i => (c i)⁻¹ * x i
  map_add' := by intro x y; funext i; simp [mul_add]
  map_smul' := by
    intro a x
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv := by intro x; funext i; simp [hc i]
  right_inv := by intro x; funext i; simp [hc i]

noncomputable def permEquiv {ι : Type*} (σ : ι ≃ ι) :
    (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) where
  toFun x := fun i => x (σ i)
  invFun x := fun i => x (σ.symm i)
  map_add' := by intro x y; funext i; simp
  map_smul' := by intro a x; funext i; simp
  left_inv := by intro x; funext i; simp
  right_inv := by intro x; funext i; simp

section WeightedSumSquaresAnti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def signSplit (w : ι → ℝ) :
    ι ≃ {i // 0 < w i} ⊕ ({i // w i < 0} ⊕ {i // w i = 0}) where
  toFun i :=
    if h : 0 < w i then Sum.inl ⟨i, h⟩
    else if h' : w i < 0 then Sum.inr (Sum.inl ⟨i, h'⟩)
    else Sum.inr (Sum.inr ⟨i, le_antisymm (le_of_not_gt h) (le_of_not_gt h')⟩)
  invFun x := match x with
    | Sum.inl p => p.1
    | Sum.inr (Sum.inl n) => n.1
    | Sum.inr (Sum.inr z) => z.1
  left_inv := by
    intro i
    by_cases h : 0 < w i
    · simp [h]
    · by_cases h' : w i < 0
      · simp [h, h']
      · have hz : w i = 0 := le_antisymm (le_of_not_gt h) (le_of_not_gt h')
        simp [h, h', hz]
  right_inv := by
    rintro (p | n | z)
    · simp [p.2]
    · have hn : ¬ 0 < w n.1 := not_lt_of_ge (le_of_lt n.2)
      simp [n.2, hn]
    · have hz : w z.1 = 0 := z.2
      have h1 : ¬ 0 < w z.1 := by rw [hz]; norm_num
      have h2 : ¬ w z.1 < 0 := by rw [hz]; norm_num
      simp [h1, h2]

noncomputable def signSwapAux (w : ι → ℝ)
    (hcard : Fintype.card {i // 0 < w i} = Fintype.card {i // w i < 0}) :
    ({i // 0 < w i} ⊕ ({i // w i < 0} ⊕ {i // w i = 0})) ≃
      ({i // 0 < w i} ⊕ ({i // w i < 0} ⊕ {i // w i = 0})) where
  toFun x := match x with
    | Sum.inl p => Sum.inr (Sum.inl (Fintype.equivOfCardEq hcard p))
    | Sum.inr (Sum.inl n) => Sum.inl ((Fintype.equivOfCardEq hcard).symm n)
    | Sum.inr (Sum.inr z) => Sum.inr (Sum.inr z)
  invFun x := match x with
    | Sum.inl p => Sum.inr (Sum.inl (Fintype.equivOfCardEq hcard p))
    | Sum.inr (Sum.inl n) => Sum.inl ((Fintype.equivOfCardEq hcard).symm n)
    | Sum.inr (Sum.inr z) => Sum.inr (Sum.inr z)
  left_inv := by rintro (p | n | z) <;> simp
  right_inv := by rintro (p | n | z) <;> simp

noncomputable def signSwap (w : ι → ℝ)
    (hcard : Fintype.card {i // 0 < w i} = Fintype.card {i // w i < 0}) : ι ≃ ι :=
  (signSplit w).trans ((signSwapAux w hcard).trans (signSplit w).symm)

lemma signSwap_pos (w : ι → ℝ)
    (hcard : Fintype.card {i // 0 < w i} = Fintype.card {i // w i < 0})
    {i : ι} (h : 0 < w i) : w (signSwap w hcard i) < 0 := by
  have hval : signSwap w hcard i = ((Fintype.equivOfCardEq hcard) ⟨i, h⟩).1 := by
    simp [signSwap, signSwapAux, signSplit, h]
  rw [hval]
  exact ((Fintype.equivOfCardEq hcard) ⟨i, h⟩).2

lemma signSwap_neg (w : ι → ℝ)
    (hcard : Fintype.card {i // 0 < w i} = Fintype.card {i // w i < 0})
    {i : ι} (h : w i < 0) : 0 < w (signSwap w hcard i) := by
  have hn : ¬ 0 < w i := not_lt_of_ge (le_of_lt h)
  have hval : signSwap w hcard i =
      (((Fintype.equivOfCardEq hcard).symm ⟨i, h⟩).1) := by
    simp [signSwap, signSwapAux, signSplit, h, hn]
  rw [hval]
  exact ((Fintype.equivOfCardEq hcard).symm ⟨i, h⟩).2

lemma signSwap_zero (w : ι → ℝ)
    (hcard : Fintype.card {i // 0 < w i} = Fintype.card {i // w i < 0})
    {i : ι} (h : w i = 0) : w (signSwap w hcard i) = 0 := by
  have h1 : ¬ 0 < w i := by rw [h]; norm_num
  have h2 : ¬ w i < 0 := by rw [h]; norm_num
  have hval : signSwap w hcard i = i := by
    simp [signSwap, signSwapAux, signSplit, h1, h2]
  rw [hval, h]

lemma exists_anti_isometry_weightedSumSquares (w : ι → ℝ)
    (hcard : Fintype.card {i // 0 < w i} = Fintype.card {i // w i < 0}) :
    ∃ e : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ), ∀ v,
      QuadraticMap.weightedSumSquares ℝ w (e v) =
        - QuadraticMap.weightedSumSquares ℝ w v := by
  classical
  let σ := signSwap w hcard
  let c : ι → ℝ := fun i => if w i = 0 then 1 else Real.sqrt ((- w (σ i)) / w i)
  have hc_ne : ∀ i, c i ≠ 0 := by
    intro i
    dsimp [c]
    split_ifs with h
    · norm_num
    · have hne : w i ≠ 0 := h
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hp : 0 < w (σ i) := signSwap_neg w hcard hneg
        exact (Real.sqrt_pos.mpr (div_pos_of_neg_of_neg (by linarith) hneg)).ne'
      · have hn : w (σ i) < 0 := signSwap_pos w hcard hpos
        exact (Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))).ne' 
  have hc_sq : ∀ i, w i * (c i) ^ 2 = - w (σ i) := by
    intro i
    dsimp [c]
    split_ifs with h
    · have hz : w (σ i) = 0 := signSwap_zero w hcard h
      simp [h, hz]
    · have hne : w i ≠ 0 := h
      have hpos : 0 < (- w (σ i)) / w i := by
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · have hp : 0 < w (σ i) := signSwap_neg w hcard hneg
          exact div_pos_of_neg_of_neg (by linarith) hneg
        · have hn : w (σ i) < 0 := signSwap_pos w hcard hpos
          exact div_pos (by linarith) (by linarith)
      rw [Real.sq_sqrt (le_of_lt hpos)]
      field_simp [hne]
  refine ⟨(permEquiv σ) ≪≫ₗ (scaleEquiv c hc_ne), ?_⟩
  intro v
  have hTapply : ∀ i, (((permEquiv σ) ≪≫ₗ (scaleEquiv c hc_ne)) v) i = c i * v (σ i) := by
    intro i
    simp [LinearEquiv.trans_apply, permEquiv, scaleEquiv]
  rw [QuadraticMap.weightedSumSquares_apply, QuadraticMap.weightedSumSquares_apply]
  simp only [smul_eq_mul, hTapply]
  have hterm : ∀ i, w i * ((c i * v (σ i)) * (c i * v (σ i))) =
      - (w (σ i) * (v (σ i) * v (σ i))) := by
    intro i
    have h := hc_sq i
    calc w i * ((c i * v (σ i)) * (c i * v (σ i)))
        = (w i * (c i) ^ 2) * (v (σ i) * v (σ i)) := by ring
      _ = - (w (σ i) * (v (σ i) * v (σ i))) := by rw [h]; ring
  have hsum : (∑ i, w (σ i) * (v (σ i) * v (σ i))) =
      ∑ i, w i * (v i * v i) :=
    Equiv.sum_comp σ (fun i => w i * (v i * v i))
  calc (∑ i, w i * ((c i * v (σ i)) * (c i * v (σ i))))
      = ∑ i, - (w (σ i) * (v (σ i) * v (σ i))) := by
        exact Finset.sum_congr rfl fun i _ => hterm i
    _ = - ∑ i, w (σ i) * (v (σ i) * v (σ i)) := by
        simpa using (Finset.sum_neg_distrib (s := Finset.univ)
          (f := fun i => w (σ i) * (v (σ i) * v (σ i))))
    _ = - ∑ i, w i * (v i * v i) := by rw [hsum]

end WeightedSumSquaresAnti

theorem exists_anti_isometry_of_realSignature_eq_zero {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℤ) (h : realSignature G = 0) :
    ∃ e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ),
      ∀ v, realForm G (e v) = - realForm G v := by
  obtain ⟨w, heq⟩ := QuadraticForm.equivalent_weightedSumSquares (realForm G)
  obtain ⟨e₀⟩ := heq
  have hsp : sigPos (realForm G) =
      ({i : Fin (Module.finrank ℝ (Fin n → ℝ)) | 0 < w i}).ncard :=
    QuadraticForm.sigPos_of_equiv_weightedSumSquares ⟨e₀⟩
  have hsn : sigNeg (realForm G) =
      ({i : Fin (Module.finrank ℝ (Fin n → ℝ)) | w i < 0}).ncard :=
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares ⟨e₀⟩
  have hsign : sigPos (realForm G) = sigNeg (realForm G) := by
    unfold realSignature realSigPos realSigNeg at h
    omega
  have hcard : Fintype.card {i : Fin (Module.finrank ℝ (Fin n → ℝ)) // 0 < w i} =
      Fintype.card {i : Fin (Module.finrank ℝ (Fin n → ℝ)) // w i < 0} := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    have h1 : Nat.card {i : Fin (Module.finrank ℝ (Fin n → ℝ)) // 0 < w i} =
        ({i : Fin (Module.finrank ℝ (Fin n → ℝ)) | 0 < w i}).ncard :=
      Nat.card_coe_set_eq _
    have h2 : Nat.card {i : Fin (Module.finrank ℝ (Fin n → ℝ)) // w i < 0} =
        ({i : Fin (Module.finrank ℝ (Fin n → ℝ)) | w i < 0}).ncard :=
      Nat.card_coe_set_eq _
    rw [h1, h2, ← hsp, ← hsn, hsign]
  obtain ⟨T, hT⟩ := exists_anti_isometry_weightedSumSquares w hcard
  refine ⟨e₀.toLinearEquiv ≪≫ₗ T ≪≫ₗ e₀.symm.toLinearEquiv, ?_⟩
  intro v
  change realForm G (e₀.symm (T (e₀ v))) = - realForm G v
  rw [show realForm G v = QuadraticMap.weightedSumSquares ℝ w (e₀ v) from (e₀.map_app v).symm]
  rw [show realForm G (e₀.symm (T (e₀ v))) =
      QuadraticMap.weightedSumSquares ℝ w (e₀ (e₀.symm (T (e₀ v)))) from (e₀.map_app _).symm]
  rw [e₀.apply_symm_apply]
  exact hT (e₀ v)


/-- **Paper A §5 (Hermitian-space anti-isometry criterion)**: a nondegenerate real
quadratic space of signature `(p,q)` admits an anti-isometry `J` with
`Q(Jv) = -Q(v)` if and only if `p = q` (`realSignature = 0`). -/
theorem anti_isometry_iff_realSignature_eq_zero {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℤ) :
    (∃ e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ),
      ∀ v, realForm G (e v) = - realForm G v) ↔ realSignature G = 0 := by
  constructor
  · rintro ⟨e, he⟩
    exact realSignature_eq_zero_of_anti_isometry G e he
  · intro h
    exact exists_anti_isometry_of_realSignature_eq_zero G h

end PaperA

#print axioms PaperA.isometric_disc_neg
#print axioms PaperA.isometric_disc_A2
#print axioms PaperA.isometric_disc_DE6
#print axioms PaperA.isometric_disc_A2sq
#print axioms PaperA.isometric_disc_E6sq
#print axioms PaperA.isometric_disc_A2sq_E6sq
#print axioms PaperA.A2sq_signature
#print axioms PaperA.E6sq_signature
#print axioms PaperA.A2sq_det_natAbs
#print axioms PaperA.E6sq_det_natAbs
#print axioms PaperA.D4_realForm_posDef
#print axioms PaperA.D4_signature
#print axioms PaperA.isometric_disc_D4_qF1
#print axioms PaperA.gramPow2_posDef
#print axioms PaperA.isometric_disc_gramPow2_Cform
#print axioms PaperA.sMin_Cform_one
#print axioms PaperA.hasPhase_Cform_one_one
#print axioms PaperA.hasPhase_Cform_one_three
#print axioms PaperA.hasPhase_Cform_two
#print axioms PaperA.isometric_C13_C25_C11_C23
#print axioms PaperA.hasPhase_C13_C25
#print axioms PaperA.hasPhase_C11_C23
#print axioms PaperA.isometric_F1sq_E1sq
#print axioms PaperA.hasPhase_binForm_E1
#print axioms PaperA.hasPhase_binForm_F1
#print axioms PaperA.hasPhase_F1sq
#print axioms PaperA.hasPhase_E1sq
#print axioms PaperA.isometric_disc_A3
#print axioms PaperA.A3_realForm_posDef
#print axioms PaperA.A3A1_signature
#print axioms PaperA.A3A1_neg_signature
#print axioms PaperA.isometric_disc_A3A1
#print axioms PaperA.isometric_disc_A3A1_neg
#print axioms PaperA.isometric_disc_H2_E1
#print axioms PaperA.H2_signature
#print axioms PaperA.H2sq_signature
#print axioms PaperA.isometric_disc_H2sq
#print axioms PaperA.D4sq_signature
#print axioms PaperA.isometric_disc_D4sq
#print axioms PaperA.A2_signature
#print axioms PaperA.A2sq_neg_signature
#print axioms PaperA.isometric_disc_A2sq_neg
#print axioms PaperA.sMin_O311
#print axioms PaperA.hasPhase_discForm_A2sq
#print axioms PaperA.hasPhase_discForm_E6sq
#print axioms PaperA.O1_lattice_form
#print axioms PaperA.D4_realises_F1
#print axioms PaperA.block_shift_C13_C25
#print axioms PaperA.block_shift_F1_E1
#print axioms PaperA.block_shift_O311_O312
#print axioms PaperA.exists_anti_isometry_weightedSumSquares
#print axioms PaperA.exists_anti_isometry_of_realSignature_eq_zero
#print axioms PaperA.anti_isometry_iff_realSignature_eq_zero


/-! ## Extension: Paper A §4–§5 remaining gaps (swarm smxshmrg2, member m2, direction d3)

The material below extends `PaperA_Section45.lean` (reproduced verbatim above as the
self-contained base, Mathlib only) with the following new results:

* §4 arithmetic of `r₀`, the closed formula `sMinF` of Theorem smin, its bounds and
  congruence, the indefinite rank `sIndefF`, the gap consequence
  `g = s_min - s_indef ∈ {-2,0,2,4,6}` (`gap_mem`), and the sharpened boundary-sign
  congruence `t₋ ≡ (ℓ-c)/2 (mod 4)` (`bdsign_mod_four`).
* §4 Theorem smin and Theorem sigspec derived from two explicitly stated open inputs:
  Milgram's congruence for all even lattices (`MilgramAll`) and Nikulin's existence
  theorem / criterion (`NikulinPD`, `NikulinCriterion`).  The lower bound
  `rZero (ell A) c.val ≤ n` and the boundary-obstructed bound are proved from
  `MilgramAll` (`smin_lower_bound_rZero_of_milgram`,
  `smin_lower_bound_boundary_of_milgram`); `theorem_smin` is the exact value formula
  and `sigspec_1`, `sigspec_2`, `sigspec_3`, `sigspec_3_sign` are the clauses of
  Theorem sigspec.
* §5 Proposition O2(2) in unconditional form modulo `MilgramAll`
  (`O2_signature_mod8_eq_four_of_milgram`, `O2_not_isometric_neg_of_milgram`,
  `O2_no_anti_isometry_V_of_milgram`, `O2_no_balanced_signature_of_milgram`).
* §4 Proposition cyclic: the arithmetic scaling identity `cyclic_scale` for
  `s_min(nA) = n ℓ(A) + δ_n`.
* §4 unconditional block value `s_min(C_2(3)) = 3` (`sMin_Cform_two_three`), proved
  without Milgram or Nikulin by an elementary rank ≤ 2 analysis.

No Milgram congruence for general even lattices and no Nikulin existence theorem is
proved here; those two statements appear only as explicit hypotheses of the
conditional theorems.
-/


set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

open scoped BigOperators
open Matrix

namespace PaperA

/-! ## §4 arithmetic: `r₀`, the boundary formula for `s_min`, and the indefinite rank -/

/-- `r₀ = min {r ≥ ℓ : r ≡ c (mod 8)}` in closed form. -/
def rZero (l c : ℕ) : ℕ := l + ((c + 8 - l % 8) % 8)

lemma le_rZero (l c : ℕ) : l ≤ rZero l c := Nat.le_add_right _ _

lemma add_eight_mod (n : ℕ) : (n + 8) % 8 = n % 8 := by
  have h := Nat.div_add_mod n 8
  omega

lemma rZero_mod (l c : ℕ) : rZero l c % 8 = c % 8 := by
  have hl := Nat.div_add_mod l 8
  have h1 : (c + 8 - l % 8) % 8 < 8 := Nat.mod_lt _ (by decide)
  unfold rZero
  omega

lemma rZero_le {l c r : ℕ} (hr : l ≤ r) (hmod : r % 8 = c % 8) : rZero l c ≤ r := by
  have hl := Nat.div_add_mod l 8
  have hr' := Nat.div_add_mod r 8
  have h1 : (c + 8 - l % 8) % 8 < 8 := Nat.mod_lt _ (by decide)
  have h2 : l % 8 < 8 := Nat.mod_lt l (by decide)
  have h3 : r % 8 < 8 := Nat.mod_lt r (by decide)
  unfold rZero
  omega

lemma rZero_eq_iff {l c : ℕ} (hc : c < 8) : rZero l c = l ↔ l % 8 = c := by
  unfold rZero
  have hl := Nat.div_add_mod l 8
  have h1 : (c + 8 - l % 8) % 8 < 8 := Nat.mod_lt _ (by decide)
  have h2 : l % 8 < 8 := Nat.mod_lt l (by decide)
  constructor <;> intro h <;> omega

lemma rZero_le_add (l c : ℕ) : rZero l c ≤ l + 8 := by
  unfold rZero
  have h1 : (c + 8 - l % 8) % 8 < 8 := Nat.mod_lt _ (by decide)
  omega

/-- The closed formula for `s_min` in Theorem smin, with the boundary bit `eps`
(`false` = boundary obstruction at `r₀ = ℓ`). -/
def sMinF (l c : ℕ) (eps : Bool) : ℕ :=
  if rZero l c = l ∧ eps = false then rZero l c + 8 else rZero l c

lemma sMinF_mod (l c : ℕ) (eps : Bool) : sMinF l c eps % 8 = c % 8 := by
  unfold sMinF
  split_ifs
  · rw [add_eight_mod]; exact rZero_mod l c
  · exact rZero_mod l c

lemma le_sMinF (l c : ℕ) (eps : Bool) : l ≤ sMinF l c eps := by
  unfold sMinF
  split_ifs
  · exact le_trans (le_rZero l c) (Nat.le_add_right _ _)
  · exact le_rZero l c

lemma sMinF_le (l c : ℕ) (eps : Bool) : sMinF l c eps ≤ l + 8 := by
  unfold sMinF
  have h := rZero_le_add l c
  split_ifs <;> omega

lemma sMinF_eq_rZero_or (l c : ℕ) (eps : Bool) :
    sMinF l c eps = rZero l c ∨ sMinF l c eps = rZero l c + 8 := by
  unfold sMinF
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Least rank of a lattice mediating the signature congruence with both `t₊, t₋ ≥ 1`. -/
def sIndefF (l c : ℕ) (eps : Bool) : ℕ :=
  let m := max l (2 + min c (8 - c))
  let n0 := m + ((c + 2 - m % 2) % 2)
  if n0 = l ∧ eps = false then n0 + 2 else n0

/-- Stable form of `sIndefF` when `l ≥ 8`. -/
def sIndefStable (r c : ℕ) (eps : Bool) : ℕ :=
  let off := (c + 2 - r % 2) % 2
  r + off + (if off = 0 ∧ eps = false then 2 else 0)

lemma rZero_eight_add (q r c : ℕ) (hr : r < 8) :
    rZero (8 * q + r) c = 8 * q + rZero r c := by
  unfold rZero
  have h : (8 * q + r) % 8 = r := by omega
  rw [h]
  have h2 : r % 8 = r := Nat.mod_eq_of_lt hr
  rw [h2]
  omega

lemma sMinF_eight_add (q r c : ℕ) (hr : r < 8) (eps : Bool) :
    sMinF (8 * q + r) c eps = 8 * q + sMinF r c eps := by
  unfold sMinF
  rw [rZero_eight_add q r c hr]
  by_cases h : rZero r c = r ∧ eps = false
  · have h' : 8 * q + rZero r c = 8 * q + r ∧ eps = false := by
      rw [h.1]; exact ⟨rfl, h.2⟩
    rw [if_pos h, if_pos h']
    omega
  · have h' : ¬ (8 * q + rZero r c = 8 * q + r ∧ eps = false) := by
      intro ⟨h1, h2⟩
      exact h ⟨by omega, h2⟩
    rw [if_neg h, if_neg h']

lemma sIndefF_eight_add (q r c : ℕ) (hr : r < 8) (hc : c < 8) (hq : 1 ≤ q) (eps : Bool) :
    sIndefF (8 * q + r) c eps = 8 * q + sIndefStable r c eps := by
  unfold sIndefF sIndefStable
  dsimp only
  have hM : 2 + min c (8 - c) ≤ 6 := by omega
  have hmax : max (8 * q + r) (2 + min c (8 - c)) = 8 * q + r := by omega
  rw [hmax]
  have hpar : (8 * q + r) % 2 = r % 2 := by omega
  rw [hpar]
  set o := (c + 2 - r % 2) % 2 with ho
  have ho2 : o < 2 := Nat.mod_lt _ (by decide)
  by_cases h : o = 0 ∧ eps = false
  · have hcond : 8 * q + r + o = 8 * q + r ∧ eps = false := by
      rw [h.1]; exact ⟨by omega, h.2⟩
    rw [if_pos hcond, if_pos h]
    omega
  · have hcond : ¬ (8 * q + r + o = 8 * q + r ∧ eps = false) := by
      intro hh; exact h ⟨by omega, hh.2⟩
    rw [if_neg hcond, if_neg h]
    omega

lemma gap_finite : ∀ r : Fin 8, ∀ c : Fin 8, ∀ eps : Bool,
    ((sMinF r.val c.val eps : ℤ) - (sIndefF r.val c.val eps : ℤ)) = -2 ∨
    ((sMinF r.val c.val eps : ℤ) - (sIndefF r.val c.val eps : ℤ)) = 0 ∨
    ((sMinF r.val c.val eps : ℤ) - (sIndefF r.val c.val eps : ℤ)) = 2 ∨
    ((sMinF r.val c.val eps : ℤ) - (sIndefF r.val c.val eps : ℤ)) = 4 ∨
    ((sMinF r.val c.val eps : ℤ) - (sIndefF r.val c.val eps : ℤ)) = 6 := by
  decide

lemma gap_finite_stable : ∀ r : Fin 8, ∀ c : Fin 8, ∀ eps : Bool,
    ((sMinF r.val c.val eps : ℤ) - (sIndefStable r.val c.val eps : ℤ)) = -2 ∨
    ((sMinF r.val c.val eps : ℤ) - (sIndefStable r.val c.val eps : ℤ)) = 0 ∨
    ((sMinF r.val c.val eps : ℤ) - (sIndefStable r.val c.val eps : ℤ)) = 2 ∨
    ((sMinF r.val c.val eps : ℤ) - (sIndefStable r.val c.val eps : ℤ)) = 4 ∨
    ((sMinF r.val c.val eps : ℤ) - (sIndefStable r.val c.val eps : ℤ)) = 6 := by
  decide

/-- **Theorem sigspec, gap consequence** (Paper A §4): with `k = c - ℓ` and the
closed formula of Theorem smin, the gap `g = s_min - s_indef` lies in
`{-2, 0, 2, 4, 6}`. -/
theorem gap_eq_cases (l c : ℕ) (hc : c < 8) (eps : Bool) :
    ((sMinF l c eps : ℤ) - (sIndefF l c eps : ℤ)) = -2 ∨
    ((sMinF l c eps : ℤ) - (sIndefF l c eps : ℤ)) = 0 ∨
    ((sMinF l c eps : ℤ) - (sIndefF l c eps : ℤ)) = 2 ∨
    ((sMinF l c eps : ℤ) - (sIndefF l c eps : ℤ)) = 4 ∨
    ((sMinF l c eps : ℤ) - (sIndefF l c eps : ℤ)) = 6 := by
  obtain ⟨q, r, hr, hl⟩ : ∃ q r, r < 8 ∧ l = 8 * q + r :=
    ⟨l / 8, l % 8, Nat.mod_lt l (by decide), by omega⟩
  subst hl
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    have hlf : 8 * 0 + r = r := by omega
    rw [hlf]
    exact gap_finite ⟨r, hr⟩ ⟨c, hc⟩ eps
  · rw [sMinF_eight_add q r c hr eps, sIndefF_eight_add q r c hr hc hq eps]
    have hcast : (((8 * q + sMinF r c eps : ℕ) : ℤ) - ((8 * q + sIndefStable r c eps : ℕ) : ℤ))
        = ((sMinF r c eps : ℤ) - (sIndefStable r c eps : ℤ)) := by push_cast; ring
    rw [hcast]
    exact gap_finite_stable ⟨r, hr⟩ ⟨c, hc⟩ eps

theorem gap_mem (l c : ℕ) (hc : c < 8) (eps : Bool) :
    ((sMinF l c eps : ℤ) - (sIndefF l c eps : ℤ)) ∈ ({-2, 0, 2, 4, 6} : Finset ℤ) := by
  have h := gap_eq_cases l c hc eps
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases h with h | h | h | h | h <;> simp [h]

/-- Lemma bdsign, sharpened: `t₋ ≡ (ℓ - c)/2 (mod 4)`. -/
theorem bdsign_mod_four (tp tm l c : ℤ) (hsum : tp + tm = l)
    (hcong : (tp - tm) % 8 = c % 8) :
    (tm - (l - c) / 2) % 4 = 0 := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, c = tp - tm + 8 * k := by
    refine ⟨c / 8 - (tp - tm) / 8, ?_⟩
    have h1 := Int.emod_add_mul_ediv (tp - tm) 8
    have h2 := Int.emod_add_mul_ediv c 8
    rw [← hcong] at h2
    linear_combination h1 - h2
  have htwo : l - c = 2 * (tm - 4 * k) := by
    rw [← hsum, hk]; ring
  have hdiv : (l - c) / 2 = tm - 4 * k := by
    rw [htwo]
    exact Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)
  rw [hdiv]
  have h4 : tm - (tm - 4 * k) = 4 * k := by ring
  rw [h4]
  simp

end PaperA

namespace PaperA

/-! ## §4–§5: Milgram congruence as a hypothesis and the remaining theorems -/

/-- Milgram's congruence for all even lattices: `σ(L) ≡ c(A_L, q_L) (mod 8)`.
The general form is the main open input at HEAD (the diagonal case is direction d1). -/
def MilgramAll : Prop :=
  ∀ (n : ℕ) (D : EvenGram n), HasPhase (discForm D) D.signatureMod8

lemma hasPhase_discForm_of_isometric {n : ℕ} (D : EvenGram n)
    {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hiso : Isometric (discForm D) q) {c : ZMod 8} (hc : HasPhase q c) :
    HasPhase (discForm D) c := by
  obtain ⟨e, he⟩ := hiso
  refine hasPhase_congr e.symm (fun x => ?_) hc
  have h := he (e.symm x)
  rw [e.apply_symm_apply] at h
  exact h.symm

/-- **Theorem smin, lower bound** (Paper A §4): a positive-definite even lattice
realising `(A,q)` has rank at least `r₀ = min {r ≥ ℓ(A) : r ≡ c (mod 8)}`.
This is the rigorous lower-bound half of Theorem smin, modulo Milgram's congruence. -/
theorem smin_lower_bound_rZero_of_milgram (hmil : MilgramAll) {n : ℕ} (D : EvenGram n)
    (hpos : (realForm D.G).PosDef) {A : Type*} [AddCommGroup A] [Fintype A]
    {q : A → QZ} (hq : IsFiniteMetricGroup q) (hiso : Isometric (discForm D) q)
    {c : ZMod 8} (hc : HasPhase q c) :
    rZero (ell A) c.val ≤ n := by
  have hℓ : ell A ≤ n := ell_le_of_isometric D hiso
  have hDc : HasPhase (discForm D) c := hasPhase_discForm_of_isometric D hiso hc
  have huniq : D.signatureMod8 = c :=
    hasPhase_unique (discForm_isFiniteMetricGroup D) (hmil n D) hDc
  have hsig : (n : ZMod 8) = c := by
    rw [← huniq]
    exact (EvenGram.signatureMod8_of_posDef D hpos).symm
  have hmod : n % 8 = c.val := by
    have hv := congrArg ZMod.val hsig
    simpa [ZMod.val_natCast] using hv
  exact rZero_le hℓ (by rw [hmod]; exact (Nat.mod_eq_of_lt (ZMod.val_lt c)).symm)

/-- The positive-definite boundary bit: whether `(A,q)` is realised by an even
positive-definite lattice of rank `ℓ(A)` (semantic form of `ε^+_{ℓ(A)}(A)`). -/
noncomputable def epsPD {A : Type*} [AddCommGroup A] [Fintype A] (q : A → QZ) : Bool := by
  classical
  exact if ∃ D : EvenGram (ell A), (realForm D.G).PosDef ∧ Isometric (discForm D) q
    then true else false

lemma epsPD_eq_true_iff {A : Type*} [AddCommGroup A] [Fintype A] (q : A → QZ) :
    epsPD q = true ↔
      ∃ D : EvenGram (ell A), (realForm D.G).PosDef ∧ Isometric (discForm D) q := by
  classical
  unfold epsPD
  split_ifs with h <;> simp [h]

/-- **Theorem smin, lower bound with boundary obstruction** (Paper A §4): if the
boundary bit vanishes at `r₀ = ℓ(A)`, the rank is at least `r₀ + 8`. -/
theorem smin_lower_bound_boundary_of_milgram (hmil : MilgramAll) {n : ℕ} (D : EvenGram n)
    (hpos : (realForm D.G).PosDef) {A : Type*} [AddCommGroup A] [Fintype A]
    {q : A → QZ} (hq : IsFiniteMetricGroup q) (hiso : Isometric (discForm D) q)
    {c : ZMod 8} (hc : HasPhase q c) :
    sMinF (ell A) c.val (epsPD q) ≤ n := by
  have hr0 : rZero (ell A) c.val ≤ n :=
    smin_lower_bound_rZero_of_milgram hmil D hpos hq hiso hc
  have hℓ : ell A ≤ n := ell_le_of_isometric D hiso
  have hmodn : n % 8 = c.val := by
    have hDc : HasPhase (discForm D) c := hasPhase_discForm_of_isometric D hiso hc
    have huniq : D.signatureMod8 = c :=
      hasPhase_unique (discForm_isFiniteMetricGroup D) (hmil n D) hDc
    have hsig : (n : ZMod 8) = c := by
      rw [← huniq]
      exact (EvenGram.signatureMod8_of_posDef D hpos).symm
    have hv := congrArg ZMod.val hsig
    simpa [ZMod.val_natCast] using hv
  unfold sMinF
  by_cases hcond : rZero (ell A) c.val = ell A ∧ epsPD q = false
  · rw [if_pos hcond]
    have hellmod : ell A % 8 = c.val := by
      have h1 : rZero (ell A) c.val % 8 = c.val := by
        rw [rZero_mod]
        exact Nat.mod_eq_of_lt (ZMod.val_lt c)
      rw [← hcond.1]; exact h1
    have hne : n ≠ ell A := by
      intro hn
      subst hn
      have heps : epsPD q = true := (epsPD_eq_true_iff q).mpr ⟨D, hpos, hiso⟩
      rw [hcond.2] at heps
      exact absurd heps (by decide)
    rw [hcond.1]
    have hd1 := Nat.div_add_mod n 8
    have hd2 := Nat.div_add_mod (ell A) 8
    omega
  · rw [if_neg hcond]
    exact hr0

/-- **Theorem smin** (Paper A §4), modulo Milgram's congruence and the existence of
the rank `sMinF` realising lattice `hex` (Nikulin's sufficiency input). -/
theorem theorem_smin_of_milgram (hmil : MilgramAll)
    {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ} (hq : IsFiniteMetricGroup q)
    {c : ZMod 8} (hc : HasPhase q c)
    (hex : ∃ D : EvenGram (sMinF (ell A) c.val (epsPD q)),
      (realForm D.G).PosDef ∧ Isometric (discForm D) q) :
    IsMinimalRank q (sMinF (ell A) c.val (epsPD q)) := by
  refine ⟨hex, fun m hm => ?_⟩
  obtain ⟨D, hpos, hiso⟩ := hm
  exact smin_lower_bound_boundary_of_milgram hmil D hpos hq hiso hc

/-- Nikulin's existence input (1979, Theorem 1.10.1): the first allowed rank of
Theorem smin is attained by a positive-definite even lattice. -/
def NikulinPD : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] (q : A → QZ), IsFiniteMetricGroup q →
    ∀ c : ZMod 8, HasPhase q c →
      ∃ D : EvenGram (sMinF (ell A) c.val (epsPD q)),
        (realForm D.G).PosDef ∧ Isometric (discForm D) q

/-- **Theorem smin** (Paper A §4), as a consequence of Milgram's congruence and
Nikulin's existence theorem (both stated as explicit hypotheses). -/
theorem theorem_smin (hmil : MilgramAll) (hnik : NikulinPD)
    {A : Type} [AddCommGroup A] [Fintype A] {q : A → QZ} (hq : IsFiniteMetricGroup q)
    {c : ZMod 8} (hc : HasPhase q c) :
    IsMinimalRank q (sMinF (ell A) c.val (epsPD q)) :=
  theorem_smin_of_milgram hmil hq hc (hnik A q hq c hc)

/-- Realisation of the signature `(t₊, t₋)` by an even lattice with discriminant
form `q`. -/
def Realised {A : Type} [AddCommGroup A] [Fintype A] (q : A → QZ) (tp tm : ℕ) : Prop :=
  ∃ D : EvenGram (tp + tm),
    D.sigPos = tp ∧ D.sigNeg = tm ∧ Isometric (discForm D) q

/-- The boundary bit at rank `ℓ(A)` (semantic form of the paper's
`ε^{σ_ℓ(A)}_{ℓ(A)}(A)`): some even lattice of rank `ℓ(A)` realises `q`. -/
noncomputable def epsBoundary {A : Type} [AddCommGroup A] [Fintype A] (q : A → QZ) : Bool := by
  classical
  exact if ∃ D : EvenGram (ell A), Isometric (discForm D) q then true else false

lemma epsBoundary_eq_true_iff {A : Type} [AddCommGroup A] [Fintype A] (q : A → QZ) :
    epsBoundary q = true ↔ ∃ D : EvenGram (ell A), Isometric (discForm D) q := by
  classical
  unfold epsBoundary
  split_ifs with h <;> simp [h]

/-- Nikulin's existence criterion (Paper A §4 proof sketch), in semantic form:
a signature `(t₊, t₋)` is realised by an even lattice with discriminant form
`(A,q)` iff `t₊ - t₋ ≡ c (mod 8)` and either `t₊ + t₋ > ℓ(A)` or
`t₊ + t₋ = ℓ(A)` with the boundary bit equal to `1`. -/
def NikulinCriterion : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] (q : A → QZ), IsFiniteMetricGroup q →
    ∀ c : ZMod 8, HasPhase q c → ∀ tp tm : ℕ,
      Realised q tp tm ↔
        (((tp : ℤ) - (tm : ℤ)) % 8 = (c.val : ℤ) % 8 ∧
          (ell A < tp + tm ∨ (tp + tm = ell A ∧ epsBoundary q = true)))

/-- **Theorem sigspec(1)** (Paper A §4): every signature with `t₊ + t₋ > ℓ(A)`
and `t₊ - t₋ ≡ c (mod 8)` is realised. -/
theorem sigspec_1 (hnik : NikulinCriterion)
    {A : Type} [AddCommGroup A] [Fintype A] {q : A → QZ} (hq : IsFiniteMetricGroup q)
    {c : ZMod 8} (hc : HasPhase q c) {tp tm : ℕ}
    (hcong : ((tp : ℤ) - (tm : ℤ)) % 8 = (c.val : ℤ) % 8)
    (hgt : ell A < tp + tm) :
    Realised q tp tm :=
  (hnik A q hq c hc tp tm).mpr ⟨hcong, Or.inl hgt⟩

/-- **Theorem sigspec(2)** (Paper A §4): no signature with `t₊ + t₋ < ℓ(A)`
is realised. (The unconditional rank bound `ell_le_of_isometric` implies this
for positive definite lattices.) -/
theorem sigspec_2 (hnik : NikulinCriterion)
    {A : Type} [AddCommGroup A] [Fintype A] {q : A → QZ} (hq : IsFiniteMetricGroup q)
    {c : ZMod 8} (hc : HasPhase q c) {tp tm : ℕ} (hlt : tp + tm < ell A) :
    ¬ Realised q tp tm := by
  intro h
  rw [hnik A q hq c hc tp tm] at h
  rcases h.2 with hgt | ⟨heq, _⟩ <;> omega

/-- **Theorem sigspec(3)** (Paper A §4): at rank `t₊ + t₋ = ℓ(A)` the signatures
with `t₊ - t₋ ≡ c (mod 8)` are realised exactly when the boundary bit is `1`. -/
theorem sigspec_3 (hnik : NikulinCriterion)
    {A : Type} [AddCommGroup A] [Fintype A] {q : A → QZ} (hq : IsFiniteMetricGroup q)
    {c : ZMod 8} (hc : HasPhase q c) {tp tm : ℕ}
    (hcong : ((tp : ℤ) - (tm : ℤ)) % 8 = (c.val : ℤ) % 8)
    (heq : tp + tm = ell A) :
    Realised q tp tm ↔ epsBoundary q = true := by
  rw [hnik A q hq c hc tp tm]
  constructor
  · intro h
    rcases h.2 with hgt | ⟨_, hbit⟩
    · omega
    · exact hbit
  · intro hbit
    exact ⟨hcong, Or.inr ⟨heq, hbit⟩⟩

/-- **Lemma bdsign, sign forcing** (Paper A §4): a signature of rank `ℓ(A)` with
`t₊ - t₋ ≡ c (mod 8)` has `t₋ ≡ (ℓ(A) - c)/2 (mod 2)`, i.e. the active sign
`(-1)^{t₋}` equals `σ_ℓ = (-1)^{(ℓ(A)-c)/2}`. -/
theorem sigspec_3_sign {A : Type} [AddCommGroup A] [Fintype A] {q : A → QZ}
    {c : ZMod 8} {tp tm : ℕ} (heq : tp + tm = ell A)
    (hcong : ((tp : ℤ) - (tm : ℤ)) % 8 = (c.val : ℤ) % 8) :
    (tm : ZMod 2) = (((((ell A : ℤ) - (c.val : ℤ)) / 2 : ℤ)) : ZMod 2) := by
  have hsum : (tp : ℤ) + (tm : ℤ) = (ell A : ℤ) := by omega
  have h := (bdsign_active_boundary (tp : ℤ) (tm : ℤ) (ell A : ℤ) (c.val : ℤ)
    (by positivity) (by positivity) hsum hcong).2
  simpa using h

/-! ### Proposition O2(2) modulo Milgram's congruence -/

/-- **Proposition O2(2)** (Paper A §5), unconditional modulo `MilgramAll`: if
`(A,q)` is real with `c = 4`, every even lattice `L` realising `(A,q)` has
`σ(L) ≡ 4 (mod 8)`. -/
theorem O2_signature_mod8_eq_four_of_milgram (hmil : MilgramAll) {n : ℕ} (D : EvenGram n)
    {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hq : IsFiniteMetricGroup q) (hreal : Isometric (discForm D) q)
    {c : ZMod 8} (hc : HasPhase q c) (hc4 : c = 4) :
    D.signatureMod8 = 4 ∧ D.signature ≠ 0 :=
  O2_signature_mod8_eq_four D hq hreal hc hc4 (hmil n D)

/-- **Proposition O2(2)** (Paper A §5): `L ≇ -L`. -/
theorem O2_not_isometric_neg_of_milgram (hmil : MilgramAll) {n : ℕ} (D : EvenGram n)
    {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hq : IsFiniteMetricGroup q) (hreal : Isometric (discForm D) q)
    {c : ZMod 8} (hc : HasPhase q c) (hc4 : c = 4) :
    ¬ ∃ P : Matrix (Fin n) (Fin n) ℤ, P.det ≠ 0 ∧ Pᵀ * D.G * P = -D.G :=
  O2_not_isometric_neg D hq hreal hc hc4 (hmil n D)

/-- **Proposition O2(2)** (Paper A §5): `V(L)` admits no anti-isometry. -/
theorem O2_no_anti_isometry_V_of_milgram (hmil : MilgramAll) {n : ℕ} (D : EvenGram n)
    {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hq : IsFiniteMetricGroup q) (hreal : Isometric (discForm D) q)
    {c : ZMod 8} (hc : HasPhase q c) (hc4 : c = 4) :
    ¬ ∃ e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ),
      ∀ v, realForm D.G (e v) = - realForm D.G v :=
  O2_no_anti_isometry_V D hq hreal hc hc4 (hmil n D)

/-- **Proposition O2(2), signature form**: no even lattice of signature `(p,p)`
realises a real form with `c = 4`. -/
theorem O2_no_balanced_signature_of_milgram (hmil : MilgramAll) {n : ℕ} (D : EvenGram n)
    {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hq : IsFiniteMetricGroup q) (hreal : Isometric (discForm D) q)
    {c : ZMod 8} (hc : HasPhase q c) (hc4 : c = 4) (hzero : D.signature = 0) : False := by
  have h := (O2_signature_mod8_eq_four_of_milgram hmil D hq hreal hc hc4).2
  exact h hzero

end PaperA

open scoped BigOperators
open Matrix

namespace PaperA

lemma eq_of_mod8_cast_eq {a b : ℕ} (ha : a < 8) (hb : b < 8)
    (h : (a : ZMod 8) = (b : ZMod 8)) : a = b := by
  have h' := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'
  exact h'

lemma rZero_scale (l c n : ℕ) (hc : c < 8) :
    rZero (n * l) ((n * c) % 8) = n * l + (n * (c + 8 - l % 8)) % 8 := by
  unfold rZero
  have hd : ((n * c) % 8 + 8 - (n * l) % 8) % 8 = (n * (c + 8 - l % 8)) % 8 := by
    apply eq_of_mod8_cast_eq (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    have hcn : (((n * c) % 8 : ℕ) : ZMod 8) = (n : ZMod 8) * (c : ZMod 8) := by
      rw [ZMod.natCast_mod]; push_cast; ring
    have hln : (((n * l) % 8 : ℕ) : ZMod 8) = (n : ZMod 8) * (l : ZMod 8) := by
      rw [ZMod.natCast_mod]; push_cast; ring
    have hlt : (n * l) % 8 < 8 := Nat.mod_lt _ (by decide)
    have hlt' : (n * c) % 8 < 8 := Nat.mod_lt _ (by decide)
    have h8sub : ((8 - (n * l) % 8 : ℕ) : ZMod 8) = - (((n * l) % 8 : ℕ) : ZMod 8) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self 8, zero_sub]
    have hc' : ((n * c) % 8 + 8 - (n * l) % 8) = ((n * c) % 8) + (8 - (n * l) % 8) := by omega
    have hlmod : ((l : ZMod 8)) = ((l % 8 : ℕ) : ZMod 8) := by rw [ZMod.natCast_mod]
    have hstep : (((n * (c + 8 - l % 8)) : ℕ) : ZMod 8)
        = (n : ZMod 8) * (c : ZMod 8) - (n : ZMod 8) * ((l % 8 : ℕ) : ZMod 8) := by
      have hcl : c + 8 - l % 8 = c + (8 - l % 8) := by
        have := Nat.mod_lt l (by decide : 0 < 8); omega
      rw [hcl, Nat.cast_mul, Nat.cast_add]
      have h8 : ((8 - l % 8 : ℕ) : ZMod 8) = - ((l % 8 : ℕ) : ZMod 8) := by
        rw [Nat.cast_sub (by have := Nat.mod_lt l (by decide : 0 < 8); omega),
          ZMod.natCast_self 8, zero_sub]
      rw [h8]; ring
    rw [ZMod.natCast_mod, ZMod.natCast_mod, hc', Nat.cast_add, h8sub, hcn, hln, hstep, hlmod]
    ring
  rw [hd]

/-- Boundary bit of `n·A` in the cyclic-submonoid formula. -/
def epsScale (l c : ℕ) (eps : Bool) (n : ℕ) : Bool :=
  if n % 2 = 1 ∧ c % 8 = l % 8 ∧ eps = false then false else true

/-- **Proposition cyclic, arithmetic identity** (Paper A §4): for `n ≥ 1`,
`s_min(nA) = n·ℓ(A) + δ_n` with `δ_n` as in the proposition. -/
theorem cyclic_scale (l c n : ℕ) (hc : c < 8) (hn : 1 ≤ n) (eps : Bool) :
    sMinF (n * l) ((n * c) % 8) (epsScale l c eps n)
      = n * l + (if n % 2 = 1 ∧ c % 8 = l % 8 ∧ eps = false then 8
                  else (n * (c + 8 - l % 8)) % 8) := by
  unfold sMinF
  rw [rZero_scale l c n hc]
  unfold epsScale
  by_cases hcond : n * l + (n * (c + 8 - l % 8)) % 8 = n * l ∧
      (if n % 2 = 1 ∧ c % 8 = l % 8 ∧ eps = false then false else true) = false
  · have hoff : (n * (c + 8 - l % 8)) % 8 = 0 := by omega
    have hif := hcond.2
    have hcond' : n % 2 = 1 ∧ c % 8 = l % 8 ∧ eps = false := by
      by_contra h
      simp [h] at hif
    rw [if_pos hcond, if_pos hcond']
    omega
  · have hiff : ¬ (n % 2 = 1 ∧ c % 8 = l % 8 ∧ eps = false) := by
      intro h
      apply hcond
      constructor
      · have hcl : c = l % 8 := by omega
        rw [hcl]
        have h8 : l % 8 + 8 - l % 8 = 8 := by omega
        rw [h8]
        have hdm := Nat.div_add_mod (n * 8) 8
        omega
      · simp [h]
    rw [if_neg hcond, if_neg hiff]

/-! ### Unconditional block value `s_min(C_2(3)) = 3` -/

lemma isometric_discForm_of_G_eq {n : ℕ} (D E : EvenGram n) (h : D.G = E.G) :
    Isometric (discForm D) (discForm E) := by
  obtain ⟨G1, s1, e1, d1⟩ := D
  obtain ⟨G2, s2, e2, d2⟩ := E
  dsimp only at h
  subst h
  exact ⟨AddEquiv.refl _, fun x => rfl⟩

lemma card_discGroup_eq_four {n : ℕ} (D : EvenGram n)
    (hiso : Isometric (discForm D) (Cform 2 3)) :
    D.G.det.natAbs = 4 := by
  have h := card_eq_of_isometric hiso
  rw [card_discGroup_fintype D] at h
  haveI : NeZero (2 ^ 2) := ⟨by norm_num⟩
  rw [h, ZMod.card]
  norm_num

lemma phase_C23 {n : ℕ} (D : EvenGram n) (hiso : Isometric (discForm D) (Cform 2 3)) :
    HasPhase (discForm D) 3 := by
  have h : HasPhase (Cform 2 3) 3 := by
    have h0 := hasPhase_Cform_two 3 (by decide : Odd (3 : ℤ))
    simpa using h0
  exact hasPhase_discForm_of_isometric D hiso h

lemma not_isometric_C23_of_rank_one (D : EvenGram 1)
    (hiso : Isometric (discForm D) (Cform 2 3)) : False := by
  have hdet := card_discGroup_eq_four D hiso
  rw [Matrix.det_fin_one] at hdet
  have h4 : D.G 0 0 = 4 ∨ D.G 0 0 = -4 := by
    have := (Int.natAbs_eq_natAbs_iff (a := D.G 0 0) (b := (4 : ℤ))).mp (by simpa using hdet)
    simpa using this
  have hph3 : HasPhase (discForm D) 3 := phase_C23 D hiso
  rcases h4 with hw | hw
  · have hG : D.G = (gramPow2 2 (by norm_num : 1 ≤ 2)).G := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [gramPow2, hw] <;> norm_num
    have hiso1 : Isometric (discForm D) (discForm (gramPow2 2 (by norm_num : 1 ≤ 2))) :=
      isometric_discForm_of_G_eq D _ hG
    have hph1 : HasPhase (discForm (gramPow2 2 (by norm_num : 1 ≤ 2))) 1 := by
      have h := hasPhase_Cform_two 1 (by decide : Odd (1 : ℤ))
      have h' : HasPhase (Cform 2 1) 1 := by simpa using h
      exact hasPhase_discForm_of_isometric _ (isometric_disc_gramPow2_Cform 2 (by norm_num)) h'
    have hD1 : HasPhase (discForm D) 1 :=
      hasPhase_discForm_of_isometric D hiso1 hph1
    exact absurd (hasPhase_unique (discForm_isFiniteMetricGroup D) hph3 hD1) (by decide)
  · let E := (gramPow2 2 (by norm_num : 1 ≤ 2)).neg
    have hG : D.G = E.G := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [E, EvenGram.neg, gramPow2, hw] <;> norm_num
    have hiso1 : Isometric (discForm D) (discForm E) :=
      isometric_discForm_of_G_eq D E hG
    have hph1 : HasPhase (discForm (gramPow2 2 (by norm_num : 1 ≤ 2))) 1 := by
      have h := hasPhase_Cform_two 1 (by decide : Odd (1 : ℤ))
      have h' : HasPhase (Cform 2 1) 1 := by simpa using h
      exact hasPhase_discForm_of_isometric _ (isometric_disc_gramPow2_Cform 2 (by norm_num)) h'
    have hneg : HasPhase (fun x : discGroup (gramPow2 2 (by norm_num : 1 ≤ 2)) =>
        - discForm (gramPow2 2 (by norm_num : 1 ≤ 2)) x) (-1) :=
      hasPhase_neg hph1
    have hiso2 : Isometric (discForm D)
        (fun x : discGroup (gramPow2 2 (by norm_num : 1 ≤ 2)) =>
          - discForm (gramPow2 2 (by norm_num : 1 ≤ 2)) x) :=
      isometric_trans hiso1 (isometric_disc_neg _)
    have hD7 : HasPhase (discForm D) (-1) :=
      hasPhase_discForm_of_isometric D hiso2 hneg
    exact absurd (hasPhase_unique (discForm_isFiniteMetricGroup D) hph3 hD7) (by decide)

lemma discGroup_two_torsion_of_rank_two (D : EvenGram 2) (hdet : D.G.det.natAbs = 4) :
    ∀ x : discGroup D, (2 : ℤ) • x = 0 := by
  obtain ⟨a, ha⟩ := D.even_diag 0
  obtain ⟨c, hc⟩ := D.even_diag 1
  have hsym : D.G 1 0 = D.G 0 1 := by
    have := D.isSymm
    exact congrFun (congrFun this 0) 1
  have hdetval : D.G.det = 4 ∨ D.G.det = -4 := by
    have := (Int.natAbs_eq_natAbs_iff (a := D.G.det) (b := (4 : ℤ))).mp (by simpa using hdet)
    simpa using this
  set b : ℤ := D.G 0 1 with hbdef
  have hdd : D.G 0 0 = 2 * a := by omega
  have hcc : D.G 1 1 = 2 * c := by omega
  have hdet2 : D.G.det = (2 * a) * (2 * c) - b * b := by
    rw [Matrix.det_fin_two]
    simp [hdd, hcc, hsym, hbdef]
  have hbeven : (2 : ℤ) ∣ b := by
    have hdvd_of : ∀ k : ℤ, b * b = 4 * k → (2 : ℤ) ∣ b := by
      intro k hk
      have hdvd : (2 : ℤ) ∣ b ^ 2 := by
        rw [pow_two]
        exact ⟨2 * k, by omega⟩
      exact Prime.dvd_of_dvd_pow (by norm_num : Prime (2 : ℤ)) hdvd
    rcases hdetval with h | h
    · apply hdvd_of (a * c - 1)
      have h2 : (2 * a) * (2 * c) - b * b = 4 := by rw [← hdet2]; exact h
      linarith
    · apply hdvd_of (a * c + 1)
      have h2 : (2 * a) * (2 * c) - b * b = -4 := by rw [← hdet2]; exact h
      linarith
  obtain ⟨b', hb'⟩ := hbeven
  set H : Matrix (Fin 2) (Fin 2) ℤ := !![a, b'; b', c] with hH
  set adjH : Matrix (Fin 2) (Fin 2) ℤ := !![c, -b'; -b', a] with hadj
  have hHadj : H * adjH = (a * c - b' * b') • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hH, hadj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply] <;>
      ring
  have hdetH : a * c - b' * b' = 1 ∨ a * c - b' * b' = -1 := by
    rcases hdetval with h | h
    · left
      have h2 : (2 * a) * (2 * c) - b * b = 4 := by rw [← hdet2]; exact h
      rw [hb'] at h2
      nlinarith
    · right
      have h2 : (2 * a) * (2 * c) - b * b = -4 := by rw [← hdet2]; exact h
      rw [hb'] at h2
      nlinarith
  have hG2H : D.G = (2 : ℤ) • H := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hH, hdd, hcc, hsym, hbdef.symm, hb', Matrix.smul_apply] <;> try ring
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ v =>
    have hε2 : (a * c - b' * b') * (a * c - b' * b') = 1 := by
      rcases hdetH with h | h <;> rw [h] <;> norm_num
    set u : Fin 2 → ℤ := (a * c - b' * b') • (adjH.mulVec v) with hu
    have hHu : H.mulVec u = v := by
      rw [hu, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hHadj, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      rw [smul_smul, hε2, one_smul]
    have hGu : D.G.mulVec u = (2 : ℤ) • v := by
      rw [hG2H, Matrix.smul_mulVec, hHu]
    have hmem : (2 : ℤ) • v ∈ discRel D := by
      rw [mem_discRel_iff]
      exact ⟨u, by simpa [EvenGram.Gmul] using hGu⟩
    have hfin : (2 : ℤ) • (QuotientAddGroup.mk v : discGroup D) = 0 := by
      have h2 : (2 : ℤ) • (QuotientAddGroup.mk' (discRel D) v) =
          QuotientAddGroup.mk' (discRel D) ((2 : ℤ) • v) := (map_zsmul _ _ _).symm
      rw [← QuotientAddGroup.mk'_apply (N := discRel D) (x := v), h2,
        QuotientAddGroup.mk'_apply]
      exact (QuotientAddGroup.eq_zero_iff (N := discRel D) _).mpr hmem
    exact hfin

lemma not_isometric_C23_of_rank_two (D : EvenGram 2)
    (hiso : Isometric (discForm D) (Cform 2 3)) : False := by
  have hdet := card_discGroup_eq_four D hiso
  have htor := discGroup_two_torsion_of_rank_two D hdet
  obtain ⟨e, he⟩ := hiso
  let x : discGroup D := e.symm 1
  have hx : (2 : ℤ) • x = 0 := htor x
  have h2 : e ((2 : ℤ) • x) = 0 := by rw [hx, map_zero]
  rw [map_zsmul, AddEquiv.apply_symm_apply] at h2
  have hne : (2 : ℤ) • (1 : ZMod (2 ^ 2)) ≠ 0 := by decide
  exact hne h2

/-- **Block value `s_min(C_2(3)) = 3`** (Paper A §4): the rank-3 lattice `A₃`
realises `C_2(3)` and no even lattice of rank ≤ 2 does. -/
theorem sMin_Cform_two_three : IsMinimalRank (Cform 2 3) 3 := by
  refine ⟨⟨A3Gram, A3_realForm_posDef, isometric_disc_A3⟩, ?_⟩
  intro m hm
  obtain ⟨D, _, hiso⟩ := hm
  by_contra hlt
  have hm3 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hm3 with rfl | rfl | rfl
  · have hdet := card_discGroup_eq_four D hiso
    have h0 : D.G.det = 1 := Matrix.det_fin_zero
    rw [h0] at hdet
    simp at hdet
  · exact not_isometric_C23_of_rank_one D hiso
  · exact not_isometric_C23_of_rank_two D hiso

end PaperA

/-! ## Axiom audit for the new declarations -/
#print axioms PaperA.rZero
#print axioms PaperA.le_rZero
#print axioms PaperA.add_eight_mod
#print axioms PaperA.rZero_mod
#print axioms PaperA.rZero_le
#print axioms PaperA.rZero_eq_iff
#print axioms PaperA.rZero_le_add
#print axioms PaperA.sMinF
#print axioms PaperA.sMinF_mod
#print axioms PaperA.le_sMinF
#print axioms PaperA.sMinF_le
#print axioms PaperA.sMinF_eq_rZero_or
#print axioms PaperA.sIndefF
#print axioms PaperA.sIndefStable
#print axioms PaperA.rZero_eight_add
#print axioms PaperA.sMinF_eight_add
#print axioms PaperA.sIndefF_eight_add
#print axioms PaperA.gap_finite
#print axioms PaperA.gap_finite_stable
#print axioms PaperA.gap_eq_cases
#print axioms PaperA.gap_mem
#print axioms PaperA.bdsign_mod_four
#print axioms PaperA.MilgramAll
#print axioms PaperA.hasPhase_discForm_of_isometric
#print axioms PaperA.smin_lower_bound_rZero_of_milgram
#print axioms PaperA.epsPD
#print axioms PaperA.epsPD_eq_true_iff
#print axioms PaperA.smin_lower_bound_boundary_of_milgram
#print axioms PaperA.theorem_smin_of_milgram
#print axioms PaperA.NikulinPD
#print axioms PaperA.theorem_smin
#print axioms PaperA.Realised
#print axioms PaperA.epsBoundary
#print axioms PaperA.epsBoundary_eq_true_iff
#print axioms PaperA.NikulinCriterion
#print axioms PaperA.sigspec_1
#print axioms PaperA.sigspec_2
#print axioms PaperA.sigspec_3
#print axioms PaperA.sigspec_3_sign
#print axioms PaperA.O2_signature_mod8_eq_four_of_milgram
#print axioms PaperA.O2_not_isometric_neg_of_milgram
#print axioms PaperA.O2_no_anti_isometry_V_of_milgram
#print axioms PaperA.O2_no_balanced_signature_of_milgram
#print axioms PaperA.eq_of_mod8_cast_eq
#print axioms PaperA.rZero_scale
#print axioms PaperA.epsScale
#print axioms PaperA.cyclic_scale
#print axioms PaperA.isometric_discForm_of_G_eq
#print axioms PaperA.card_discGroup_eq_four
#print axioms PaperA.phase_C23
#print axioms PaperA.not_isometric_C23_of_rank_one
#print axioms PaperA.discGroup_two_torsion_of_rank_two
#print axioms PaperA.not_isometric_C23_of_rank_two
#print axioms PaperA.sMin_Cform_two_three


namespace PaperA

/-! ## §4 census: finite certificate for the gap distribution over the 523 classes -/

/-- One row of the 523-class census invariant table:
`(ell, c mod 8, eps^+_ell, eps^{sigma_ell}_ell, multiplicity)`.
The table is the invariant multiset extracted from the Wall--Durfee block census
(all 260 classes of order `<= 32`, 99 of order 64, 14 of order 81, 150 of order 128;
total 523). -/
abbrev CensusRow := Nat × Nat × Bool × Bool × Nat

/-- The 72 distinct invariant profiles of the 523 classes, with multiplicities. -/
def census72 : List CensusRow := [
  (0, 0, true, true, 1),
  (1, 0, false, false, 8),
  (1, 0, true, false, 4),
  (1, 1, false, false, 9),
  (1, 1, true, true, 18),
  (1, 2, false, false, 5),
  (1, 2, true, false, 4),
  (1, 3, false, false, 11),
  (1, 3, true, false, 7),
  (1, 4, false, false, 2),
  (1, 4, true, false, 4),
  (1, 5, false, false, 18),
  (1, 6, false, false, 5),
  (1, 6, true, false, 4),
  (1, 7, false, false, 8),
  (1, 7, false, true, 8),
  (1, 7, true, false, 1),
  (1, 7, true, true, 10),
  (2, 0, false, false, 7),
  (2, 0, false, true, 4),
  (2, 0, true, false, 1),
  (2, 0, true, true, 32),
  (2, 1, true, false, 1),
  (2, 2, false, false, 10),
  (2, 2, true, true, 25),
  (2, 3, false, false, 1),
  (2, 4, false, false, 11),
  (2, 4, true, false, 3),
  (2, 4, true, true, 17),
  (2, 5, false, false, 1),
  (2, 6, false, false, 10),
  (2, 6, true, true, 25),
  (2, 7, true, false, 1),
  (3, 0, false, false, 1),
  (3, 0, true, false, 1),
  (3, 1, false, false, 5),
  (3, 1, true, true, 29),
  (3, 2, true, false, 1),
  (3, 3, false, false, 7),
  (3, 3, true, true, 20),
  (3, 4, false, false, 1),
  (3, 4, true, false, 1),
  (3, 5, false, false, 7),
  (3, 5, true, true, 20),
  (3, 6, false, false, 1),
  (3, 7, false, false, 5),
  (3, 7, true, true, 29),
  (4, 0, false, false, 2),
  (4, 0, true, true, 17),
  (4, 2, false, false, 2),
  (4, 2, true, true, 14),
  (4, 4, false, false, 5),
  (4, 4, true, true, 13),
  (4, 6, false, false, 2),
  (4, 6, true, true, 14),
  (5, 1, false, false, 1),
  (5, 1, true, true, 8),
  (5, 3, false, false, 2),
  (5, 3, true, true, 7),
  (5, 5, false, false, 2),
  (5, 5, true, true, 7),
  (5, 7, false, false, 1),
  (5, 7, true, true, 8),
  (6, 0, true, true, 3),
  (6, 2, true, true, 2),
  (6, 4, false, false, 1),
  (6, 4, true, true, 2),
  (6, 6, true, true, 2),
  (7, 1, true, true, 1),
  (7, 3, true, true, 1),
  (7, 5, true, true, 1),
  (7, 7, true, true, 1),
]

/-- The gap `g = s_min - s_indef` computed from a census invariant profile. -/
def censusGap (r : CensusRow) : Int :=
  (sMinF r.1 r.2.1 r.2.2.1 : Int) - (sIndefF r.1 r.2.1 r.2.2.2.1 : Int)

/-- Number of census classes with a given gap value. -/
def gapCount (g : Int) : Nat :=
  (census72.map (fun r => if censusGap r = g then r.2.2.2.2 else 0)).sum

/-- Total number of classes in the table. -/
def censusTotal : Nat := (census72.map (fun r => r.2.2.2.2)).sum

/-- Number of boundary-obstructed classes: `r0 = ell` and `eps^+_ell = 0`. -/
def boundaryObstructedCount : Nat :=
  (census72.map (fun r =>
    if r.1 % 8 = r.2.1 && r.2.2.1 = false then r.2.2.2.2 else 0)).sum

/-- **Theorem sigspec, gap distribution** (Paper A §4): over the 523 classes the gap
`g = s_min - s_indef` takes the values `-2:144, 0:59, 2:79, 4:105, 6:136`. -/
theorem census_gap_distribution :
    gapCount (-2) = 144 ∧ gapCount 0 = 59 ∧ gapCount 2 = 79 ∧
      gapCount 4 = 105 ∧ gapCount 6 = 136 := by
  decide

/-- The table has 523 entries. -/
theorem census_total_eq : censusTotal = 523 := by
  decide

/-- The census has 33 boundary-obstructed classes (Paper A §4, Table 1). -/
theorem census_boundary_obstructed : boundaryObstructedCount = 33 := by
  decide

end PaperA

namespace PaperA

/-! ## §4 block value `s_min(O(p,k,u)) = 2` for `p ≡ 3 (mod 4)`, `k` odd, `(u/p) = 1` -/

section OformBlock

/-- `cO p k = (p^k+1)/2`, the lower-right entry of the rank-2 Gram matrix. -/
def cO (p k : ℕ) : ℕ := (p ^ k + 1) / 2

lemma pow_mod_four_of_odd {p k : ℕ} (hp : p % 4 = 3) (hk : Odd k) : p ^ k % 4 = 3 := by
  obtain ⟨m, rfl⟩ := hk
  induction m with
  | zero => simpa using hp
  | succ m ih =>
      have hsq : p ^ 2 % 4 = 1 := by
        rw [pow_two, Nat.mul_mod, hp]
      have hEq : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [hEq, pow_add, Nat.mul_mod, ih, hsq]

lemma even_cO {p k : ℕ} (hmod : p % 4 = 3) (hk : Odd k) : Even (cO p k) := by
  unfold cO
  have h4 : (p ^ k + 1) % 4 = 0 := by
    rw [Nat.add_mod, pow_mod_four_of_odd hmod hk]
  have hdiv := Nat.div_add_mod (p ^ k + 1) 4
  have hn : p ^ k + 1 = 4 * ((p ^ k + 1) / 4) := by omega
  refine ⟨(p ^ k + 1) / 4, ?_⟩
  rw [hn]
  omega

lemma two_cO {p k : ℕ} (hmod : p % 4 = 3) (hk : Odd k) : 2 * cO p k = p ^ k + 1 := by
  unfold cO
  have h2 : (p ^ k + 1) % 2 = 0 := by
    have hpow2 : p ^ k % 2 = 1 := by
      have h4 := pow_mod_four_of_odd hmod hk
      omega
    rw [Nat.add_mod, hpow2]
  have hdiv := Nat.div_add_mod (p ^ k + 1) 2
  omega

/-- The rank-2 even positive definite Gram matrix `[[2, 1], [1, (p^k+1)/2]]`. -/
noncomputable def gramOform (p k : ℕ) (hp : p.Prime) (hmod : p % 4 = 3) (hk : Odd k) :
    EvenGram 2 where
  G := !![(2 : ℤ), 1; 1, ((cO p k : ℕ) : ℤ)]
  isSymm := by
    rw [Matrix.IsSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  even_diag := by
    intro i
    fin_cases i
    · exact ⟨1, by norm_num⟩
    · change Even (((cO p k : ℕ) : ℤ))
      obtain ⟨m, hm⟩ := even_cO hmod hk
      refine ⟨(m : ℤ), ?_⟩
      exact_mod_cast hm
  det_ne_zero := by
    have h2c : (2 : ℤ) * ((cO p k : ℕ) : ℤ) = ((p ^ k : ℕ) : ℤ) + 1 := by
      exact_mod_cast two_cO hmod hk
    have hdet : (!![(2 : ℤ), 1; 1, ((cO p k : ℕ) : ℤ)] : Matrix (Fin 2) (Fin 2) ℤ).det
        = ((p ^ k : ℕ) : ℤ) := by
      rw [Matrix.det_fin_two]
      simp
      push_cast at h2c ⊢
      linarith
    rw [hdet]
    exact_mod_cast (ne_of_gt (pow_pos hp.pos k))

lemma gramOform_posDef (p k : ℕ) (hp : p.Prime) (hmod : p % 4 = 3) (hk : Odd k) :
    (realForm (gramOform p k hp hmod hk).G).PosDef := by
  intro v hv
  rw [realForm_apply]
  have hsum : (∑ i : Fin 2, ∑ j : Fin 2,
      (((gramOform p k hp hmod hk).G i j : ℤ) : ℝ) * v i * v j)
      = 2 * (v 0) ^ 2 + 2 * v 0 * v 1 + ((cO p k : ℕ) : ℝ) * (v 1) ^ 2 := by
    simp [gramOform, Fin.sum_univ_two]
    ring
  rw [hsum]
  have hv' : ¬ (v 0 = 0 ∧ v 1 = 0) := by
    intro h
    apply hv
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  have h2c : 2 * ((cO p k : ℕ) : ℝ) = ((p ^ k : ℕ) : ℝ) + 1 := by
    exact_mod_cast two_cO hmod hk
  have hcomp : 2 * (v 0) ^ 2 + 2 * v 0 * v 1 + ((cO p k : ℕ) : ℝ) * (v 1) ^ 2
      = (1 / 2) * (2 * v 0 + v 1) ^ 2 + (((p ^ k : ℕ) : ℝ) / 2) * (v 1) ^ 2 := by
    have h2c' : ((cO p k : ℕ) : ℝ) = (((p ^ k : ℕ) : ℝ) + 1) / 2 := by linarith
    rw [h2c']
    ring
  rw [hcomp]
  have hpk : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos k
  rcases eq_or_ne (v 1) 0 with h1 | h1
  · rw [h1]
    have hv0 : v 0 ≠ 0 := by intro h0; exact hv' ⟨h0, h1⟩
    have hsq : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero hv0
    have e : (1 / 2 : ℝ) * (2 * v 0 + 0) ^ 2 + (((p ^ k : ℕ) : ℝ) / 2) * 0 ^ 2
        = 2 * (v 0) ^ 2 := by ring
    rw [e]
    positivity
  · have : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero h1
    positivity

noncomputable def oformHom (p k : ℕ) (hp : p.Prime) (hmod : p % 4 = 3) (hk : Odd k) :
    (Fin 2 → ℤ) →+ ZMod (p ^ k) where
  toFun v := ((cO p k * v 0 - v 1 : ℤ) : ZMod (p ^ k))
  map_zero' := by simp
  map_add' := by
    intro v w
    simp only [Pi.add_apply, mul_add, sub_add]
    push_cast
    ring

lemma oformHom_kills (p k : ℕ) (hp : p.Prime) (hmod : p % 4 = 3) (hk : Odd k)
    (u : Fin 2 → ℤ) :
    oformHom p k hp hmod hk ((gramOform p k hp hmod hk).G.mulVec u) = 0 := by
  have h2c : 2 * (cO p k : ℤ) = ((p ^ k : ℕ) : ℤ) + 1 := by
    exact_mod_cast two_cO hmod hk
  have hmul0 : ((gramOform p k hp hmod hk).G.mulVec u) 0 = 2 * u 0 + u 1 := by
    simp [gramOform, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hmul1 : ((gramOform p k hp hmod hk).G.mulVec u) 1 = u 0 + cO p k * u 1 := by
    simp [gramOform, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  change ((cO p k * ((gramOform p k hp hmod hk).G.mulVec u) 0
      - ((gramOform p k hp hmod hk).G.mulVec u) 1 : ℤ) : ZMod (p ^ k)) = 0
  rw [hmul0, hmul1]
  have hval : cO p k * (2 * u 0 + u 1) - (u 0 + cO p k * u 1)
      = ((p ^ k : ℕ) : ℤ) * u 0 := by
    linear_combination (u 0 : ℤ) * h2c
  rw [hval]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨u 0, by push_cast; ring⟩

lemma oformHom_ker (p k : ℕ) (hp : p.Prime) (hmod : p % 4 = 3) (hk : Odd k) :
    (oformHom p k hp hmod hk).ker = discRel (gramOform p k hp hmod hk) := by
  ext v
  rw [AddMonoidHom.mem_ker, mem_discRel_iff]
  constructor
  · intro hv
    have hdvd : ((p ^ k : ℕ) : ℤ) ∣ cO p k * v 0 - v 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hv
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨![t, v 0 - 2 * t], ?_⟩
    have h2c : 2 * (cO p k : ℤ) = ((p ^ k : ℕ) : ℤ) + 1 := by
      exact_mod_cast two_cO hmod hk
    ext i
    fin_cases i
    · simp [gramOform, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp only [gramOform, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.of_apply, Matrix.cons_val_fin_one]
      have h2c' : 2 * (cO p k : ℤ) - 1 = ((p ^ k : ℕ) : ℤ) := by linarith
      calc (1 : ℤ) * t + (cO p k : ℤ) * (v 0 - 2 * t)
          = ((cO p k : ℤ) * v 0 - v 1) + v 1 - t * (2 * (cO p k : ℤ) - 1) := by ring
        _ = ((p ^ k : ℕ) : ℤ) * t + v 1 - t * ((p ^ k : ℕ) : ℤ) := by rw [ht, h2c']
        _ = v 1 := by ring
  · rintro ⟨u, hu⟩
    rw [← hu]
    exact oformHom_kills p k hp hmod hk u

lemma oformHom_surjective (p k : ℕ) (hp : p.Prime) (hmod : p % 4 = 3) (hk : Odd k) :
    Function.Surjective (oformHom p k hp hmod hk) := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  intro y
  refine ⟨![(0 : ℤ), -(y.val : ℤ)], ?_⟩
  have hv0 : (![(0 : ℤ), -(y.val : ℤ)] : Fin 2 → ℤ) 0 = 0 := rfl
  have hv1 : (![(0 : ℤ), -(y.val : ℤ)] : Fin 2 → ℤ) 1 = -(y.val : ℤ) := rfl
  change ((cO p k * (![(0 : ℤ), -(y.val : ℤ)] : Fin 2 → ℤ) 0
      - (![(0 : ℤ), -(y.val : ℤ)] : Fin 2 → ℤ) 1 : ℤ) : ZMod (p ^ k)) = y
  rw [hv0, hv1]
  rw [show cO p k * 0 - -(y.val : ℤ) = (y.val : ℤ) by ring]
  have h := ZMod.natCast_zmod_val y
  push_cast at h ⊢
  exact h

noncomputable def oformEquiv (p k : ℕ) (hp : p.Prime) (hmod : p % 4 = 3) (hk : Odd k) :
    discGroup (gramOform p k hp hmod hk) ≃+ ZMod (p ^ k) :=
  QuotientAddGroup.liftEquiv (discRel (gramOform p k hp hmod hk))
    (oformHom_surjective p k hp hmod hk)
    (by rw [oformHom_ker p k hp hmod hk])

lemma gramOform_Ginv (p k : ℕ) (hp : p.Prime) (hmod : p % 4 = 3) (hk : Odd k) :
    (gramOform p k hp hmod hk).Ginv =
      (1 / ((p ^ k : ℕ) : ℚ)) • !![((cO p k : ℕ) : ℚ), -1; -1, 2] := by
  rw [EvenGram.Ginv]
  have hGq : (gramOform p k hp hmod hk).Gq =
      !![(2 : ℚ), 1; 1, ((cO p k : ℕ) : ℚ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [EvenGram.Gq, gramOform]
  rw [hGq]
  apply Matrix.inv_eq_left_inv
  have hP : ((p : ℚ) ^ k) ≠ 0 := pow_ne_zero k (by exact_mod_cast hp.ne_zero)
  have h2c : 2 * ((cO p k : ℕ) : ℚ) = (p : ℚ) ^ k + 1 := by
    have h := congrArg (fun x : ℕ => (x : ℚ)) (two_cO hmod hk)
    push_cast at h
    exact h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]
  all_goals field_simp [hP]; try linarith; try ring

lemma gramOform_qform (p k : ℕ) (hp : p.Prime) (hmod : p % 4 = 3) (hk : Odd k)
    (v : Fin 2 → ℤ) :
    (gramOform p k hp hmod hk).qform v =
      ((((cO p k / 2 : ℕ) : ℚ) * (v 0 : ℚ) ^ 2 - (v 0 : ℚ) * (v 1 : ℚ)
        + (v 1 : ℚ) ^ 2) / ((p ^ k : ℕ) : ℚ)) := by
  rw [EvenGram.qform, EvenGram.bform, gramOform_Ginv]
  have hP : ((p : ℚ) ^ k) ≠ 0 := pow_ne_zero k (by exact_mod_cast hp.ne_zero)
  obtain ⟨m, hm⟩ := even_cO hmod hk
  have hcO : (cO p k : ℕ) = 2 * m := by omega
  have hco2 : (cO p k / 2 : ℕ) = m := by omega
  simp [dotProduct, zq, Matrix.mulVec, Fin.sum_univ_two, Matrix.smul_apply, hcO, hco2]
  field_simp [hP]
  ring

theorem isometric_disc_gramOform (p k : ℕ) (hp : p.Prime) (hmod : p % 4 = 3) (hk : Odd k) :
    Isometric (discForm (gramOform p k hp hmod hk)) (cyclicForm p k 1) := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  obtain ⟨m, hm⟩ := even_cO hmod hk
  have hcO : (cO p k : ℕ) = 2 * m := by omega
  have hco2 : (cO p k / 2 : ℕ) = m := by omega
  refine ⟨oformEquiv p k hp hmod hk, fun x => ?_⟩
  induction x using QuotientAddGroup.induction_on with
  | _ v =>
    have he : oformEquiv p k hp hmod hk (QuotientAddGroup.mk v) =
        ((cO p k * v 0 - v 1 : ℤ) : ZMod (p ^ k)) := rfl
    rw [he]
    rw [discForm_apply]
    set ell : ℤ := cO p k * v 0 - v 1
    set B : ℤ := (m : ℤ) * (v 0) ^ 2 - v 0 * v 1 + (v 1) ^ 2
    have hcyc : cyclicForm p k 1 ((ell : ℤ) : ZMod (p ^ k)) =
        ((((ell ^ 2 : ℤ) : ℝ) / ((p : ℝ) ^ k) : ℝ) : QZ) := by
      have hc1 : cyclicForm p k 1 ((ell : ℤ) : ZMod (p ^ k)) =
          (((((((((ell : ℤ) : ZMod (p ^ k))).val : ℤ) ^ 2 : ℤ) : ℝ) /
            ((p : ℝ) ^ k) : ℝ) : QZ)) := by
        simp [cyclicForm]
      rw [hc1]
      apply (QZ.coe_div_pow_eq_iff' hp.ne_zero).mpr
      have hval : (((((ell : ℤ) : ZMod (p ^ k))).val : ℤ) : ZMod (p ^ k)) =
          (ell : ZMod (p ^ k)) := by
        have := ZMod.natCast_zmod_val ((ell : ℤ) : ZMod (p ^ k))
        push_cast at this ⊢
        exact this
      have hsq := congrArg (fun z : ZMod (p ^ k) => z ^ 2) hval
      push_cast at hsq ⊢
      exact hsq
    have hqform : ((((gramOform p k hp hmod hk).qform v : ℚ) : ℝ) : QZ) =
        (((B : ℤ) : ℝ) / ((p : ℝ) ^ k) : ℝ) := by
      change ratQZ ((gramOform p k hp hmod hk).qform v) = _
      rw [gramOform_qform]
      unfold ratQZ
      congr 1
      simp only [B]
      push_cast
      rw [hco2]
    rw [hcyc, hqform]
    apply (QZ.coe_div_pow_eq_iff' hp.ne_zero).mpr
    have hfac : ell ^ 2 - B = ((p ^ k : ℕ) : ℤ) * ((m : ℤ) * (v 0) ^ 2 - v 0 * v 1) := by
      simp only [ell, B]
      have h2c : 2 * (cO p k : ℤ) = ((p ^ k : ℕ) : ℤ) + 1 := by
        exact_mod_cast two_cO hmod hk
      have hcOZ : (cO p k : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hcO
      have hP : ((p ^ k : ℕ) : ℤ) = 4 * (m : ℤ) - 1 := by
        linarith
      rw [hP, hcOZ]; ring
    have hzero : ((ell ^ 2 - B : ℤ) : ZMod (p ^ k)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨_, hfac⟩
    push_cast at hzero
    push_cast
    exact sub_eq_zero.mp hzero

lemma isometric_cyclicForm_of_sq {p k : ℕ} (hp : p.Prime) {u : ℤ} (t : ZMod (p ^ k))
    (ht : t ^ 2 = (u : ZMod (p ^ k)))
    (hu : IsUnit (u : ZMod (p ^ k))) :
    Isometric (cyclicForm p k u) (cyclicForm p k 1) := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have htw : t * (t * w) = 1 := by
    rw [← mul_assoc, ← pow_two, ht, hw]
  let e : ZMod (p ^ k) ≃+ ZMod (p ^ k) :=
    { toFun := fun x => t * x
      invFun := fun x => (t * w) * x
      left_inv := fun x => by
        calc (t * w) * (t * x) = (t * (t * w)) * x := by ring
          _ = x := by rw [htw, one_mul]
      right_inv := fun x => by
        calc t * ((t * w) * x) = (t * (t * w)) * x := by ring
          _ = x := by rw [htw, one_mul]
      map_add' := fun x y => by ring }
  refine ⟨e, fun x => ?_⟩
  have hxval : (x.val : ZMod (p ^ k)) = x := ZMod.natCast_zmod_val x
  have hexval : ((e x).val : ZMod (p ^ k)) = e x := ZMod.natCast_zmod_val (e x)
  simp only [cyclicForm, one_mul]
  apply (QZ.coe_div_pow_eq_iff' hp.ne_zero).mpr
  push_cast
  rw [hexval, hxval]
  change (t * x) ^ 2 = (u : ZMod (p ^ k)) * x ^ 2
  rw [show (t * x) ^ 2 = t ^ 2 * x ^ 2 by ring, ht]

lemma sq_lift_step {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {u s : ℤ} {k : ℕ} (hk : 1 ≤ k)
    (hu : ¬ (p : ℤ) ∣ u) (hdiv : ((p : ℤ) ^ k) ∣ s ^ 2 - u) :
    ∃ s' : ℤ, ((p : ℤ) ^ (k + 1)) ∣ s' ^ 2 - u := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp_dvd : (p : ℤ) ∣ s ^ 2 - u := by
    obtain ⟨w, hw⟩ := hdiv
    refine ⟨(p : ℤ) ^ (k - 1) * w, ?_⟩
    rw [hw]
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1, pow_succ]
    ring
  have hs : ¬ (p : ℤ) ∣ s := by
    intro hps
    apply hu
    have hps2 : (p : ℤ) ∣ s ^ 2 := by
      rw [pow_two]
      exact dvd_mul_of_dvd_left hps s
    obtain ⟨a, ha⟩ := hps2
    obtain ⟨b, hb⟩ := hp_dvd
    refine ⟨a - b, ?_⟩
    have h3 : (p : ℤ) * (a - b) = (p : ℤ) * a - (p : ℤ) * b := by ring
    rw [h3]
    linarith
  obtain ⟨m, hm⟩ := hdiv
  set P : ℤ := (p : ℤ) ^ k with hPdef
  have hmP : s ^ 2 - u = P * m := by rw [hPdef]; exact hm
  have h2s_ne : ((2 * s : ℤ) : ZMod p) ≠ 0 := by
    intro h
    have hdvd : (p : ℤ) ∣ 2 * s := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpp.dvd_mul.mp hdvd with h2 | hs'
    · have hle : p ≤ 2 := by
        have := Int.le_of_dvd (by norm_num : (0 : ℤ) < 2) h2
        exact_mod_cast this
      have := hp.two_le
      omega
    · exact hs hs'
  let c0 : ZMod p := - (m : ZMod p) * ((2 * s : ℤ) : ZMod p)⁻¹
  let c : ℤ := c0.val
  have hc0 : (c : ZMod p) = c0 := by
    have := ZMod.natCast_zmod_val c0
    simpa [c] using this
  have hc : (m : ZMod p) + ((2 * s : ℤ) : ZMod p) * (c : ZMod p) = 0 := by
    rw [hc0]
    change (m : ZMod p) + ((2 * s : ℤ) : ZMod p) *
      (-(m : ZMod p) * ((2 * s : ℤ) : ZMod p)⁻¹) = 0
    field_simp [h2s_ne]
    ring
  have hc_dvd : (p : ℤ) ∣ m + 2 * s * c := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hc' : ((m + 2 * s * c : ℤ) : ZMod p) = 0 := by
      push_cast
      simpa [mul_assoc] using hc
    exact hc'
  obtain ⟨w, hw⟩ := hc_dvd
  refine ⟨s + c * P, ?_⟩
  have hPk : P = (p : ℤ) * (p : ℤ) ^ (k - 1) := by
    rw [hPdef]
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ]
    ring
  have hPpow : (p : ℤ) ^ (k + 1) = P * p := by
    rw [pow_succ, hPdef]
  rw [hPpow]
  refine ⟨w + c ^ 2 * (p : ℤ) ^ (k - 1), ?_⟩
  have hstep1 : (s + c * P) ^ 2 - u = P * ((m + 2 * s * c) + c ^ 2 * P) := by
    calc (s + c * P) ^ 2 - u = (s ^ 2 - u) + P * (2 * s * c + c ^ 2 * P) := by ring
      _ = P * m + P * (2 * s * c + c ^ 2 * P) := by rw [hmP]
      _ = P * ((m + 2 * s * c) + c ^ 2 * P) := by ring
  calc (s + c * P) ^ 2 - u = P * ((m + 2 * s * c) + c ^ 2 * P) := hstep1
    _ = P * (p * w + c ^ 2 * (p * (p : ℤ) ^ (k - 1))) := by rw [hw, hPk]
    _ = P * p * (w + c ^ 2 * (p : ℤ) ^ (k - 1)) := by ring

lemma exists_sq_mod_prime_pow {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u : ℤ}
    (hleg : legendreSym p u = 1) :
    ∀ k : ℕ, 1 ≤ k → ∃ t : ZMod (p ^ k), t ^ 2 = (u : ZMod (p ^ k)) := by
  have hp : p.Prime := Fact.out
  have ha0 : (u : ZMod p) ≠ 0 := by
    intro h
    have h0 : legendreSym p u = 0 := (legendreSym.eq_zero_iff p u).mpr h
    rw [hleg] at h0
    norm_num at h0
  obtain ⟨x, hx⟩ := (legendreSym.eq_one_iff p ha0).mp hleg
  have hx2 : x ^ 2 = (u : ZMod p) := by rw [pow_two]; exact hx.symm
  let s0 : ℤ := (x.val : ℤ)
  have hbase : ((p : ℤ) ^ 1) ∣ s0 ^ 2 - u := by
    rw [pow_one]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hxval : ((x.val : ℤ) : ZMod p) = x := by
      have := ZMod.natCast_zmod_val x
      push_cast at this ⊢
      exact this
    push_cast
    rw [hxval, hx2]
    ring
  have hu : ¬ (p : ℤ) ∣ u := by
    intro h
    apply ha0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  have hmain : ∀ n : ℕ, ∃ s : ℤ, ((p : ℤ) ^ (n + 1)) ∣ s ^ 2 - u := by
    intro n
    induction n with
    | zero => exact ⟨s0, by simpa using hbase⟩
    | succ n ih =>
      obtain ⟨s, hs⟩ := ih
      exact sq_lift_step hp hp2 (by omega) hu hs
  intro k hk
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  obtain ⟨s, hs⟩ := hmain n
  refine ⟨((s : ℤ) : ZMod (p ^ (n + 1))), ?_⟩
  have hzero : ((s ^ 2 - u : ℤ) : ZMod (p ^ (n + 1))) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hs
  push_cast at hzero
  exact sub_eq_zero.mp hzero

lemma isUnit_int_zmod_prime_pow {p k : ℕ} [Fact p.Prime] {u : ℤ}
    (hleg : legendreSym p u = 1) (hk : 1 ≤ k) : IsUnit (u : ZMod (p ^ k)) := by
  have hp : p.Prime := Fact.out
  have ha0 : (u : ZMod p) ≠ 0 := by
    intro h
    have h0 : legendreSym p u = 0 := (legendreSym.eq_zero_iff p u).mpr h
    rw [hleg] at h0
    norm_num at h0
  have hu : ¬ (p : ℤ) ∣ u := by
    intro h
    exact ha0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h)
  rw [ZMod.coe_int_isUnit_iff_isCoprime]
  rw [Int.isCoprime_iff_nat_coprime]
  have hpk_nat : ((p ^ k : ℕ) : ℤ).natAbs = p ^ k := Int.natAbs_natCast _
  rw [hpk_nat]
  have hu_ndvd : ¬ p ∣ u.natAbs := by
    intro h
    apply hu
    obtain ⟨c, hc⟩ := h
    have hcZ : (u.natAbs : ℤ) = (p : ℤ) * c := by exact_mod_cast hc
    have hu_eq : u = (u.natAbs : ℤ) ∨ u = -((u.natAbs : ℤ)) := Int.natAbs_eq u
    rcases hu_eq with h' | h'
    · refine ⟨c, ?_⟩; rw [h', hcZ]
    · refine ⟨-c, ?_⟩; rw [h', hcZ]; ring
  have hcop : Nat.Coprime (p ^ k) u.natAbs := by
    rw [Nat.coprime_pow_left_iff (by omega : 0 < k)]
    exact (hp.coprime_iff_not_dvd).mpr hu_ndvd
  exact hcop

/-- **Block value `s_min(O(p,k,u)) = 2`** (Paper A §4): for an odd prime
`p ≡ 3 (mod 4)`, `k` odd, and `(u/p) = 1`, the cyclic form `O(p,k,u)` is realised
by an even positive definite lattice of rank `2` and by none of rank `< 2`. -/
theorem sMin_Oform_two {p : ℕ} [Fact p.Prime] {k : ℕ} (hmod : p % 4 = 3) (hk : Odd k)
    {u : ℤ} (hleg : legendreSym p u = 1) :
    IsMinimalRank (cyclicForm p k u) 2 := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hk1 : 1 ≤ k := by
    obtain ⟨m, hm⟩ := hk
    omega
  obtain ⟨t, ht⟩ := exists_sq_mod_prime_pow (p := p) hp2 hleg k hk1
  have hu_unit : IsUnit (u : ZMod (p ^ k)) :=
    isUnit_int_zmod_prime_pow (p := p) (k := k) hleg hk1
  have hiso_u1 : Isometric (cyclicForm p k u) (cyclicForm p k 1) :=
    isometric_cyclicForm_of_sq hp t ht hu_unit
  have hiso1u : Isometric (cyclicForm p k 1) (cyclicForm p k u) := isometric_symm hiso_u1
  have hisoD : Isometric (discForm (gramOform p k hp hmod hk)) (cyclicForm p k u) :=
    isometric_trans (isometric_disc_gramOform p k hp hmod hk) hiso1u
  refine ⟨⟨gramOform p k hp hmod hk, gramOform_posDef p k hp hmod hk, hisoD⟩, ?_⟩
  intro m hm
  rcases hm with ⟨D, hpos, hiso⟩
  by_contra hlt
  have hm2 : m = 0 ∨ m = 1 := by omega
  rcases hm2 with rfl | rfl
  · have hc := card_eq_of_isometric hiso
    rw [card_discGroup_fintype D] at hc
    have hdet : D.G.det = 1 := Matrix.det_fin_zero
    rw [hdet] at hc
    simp only [Int.natAbs_one] at hc
    haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    rw [ZMod.card] at hc
    have hge : 2 ≤ p ^ k := by
      have hk' : k = (k - 1) + 1 := by omega
      have hpowpos : 0 < p ^ (k - 1) := pow_pos hp.pos _
      calc 2 ≤ p := hp.two_le
        _ = p * 1 := (mul_one p).symm
        _ ≤ p * p ^ (k - 1) := Nat.mul_le_mul_left p hpowpos
        _ = p ^ k := by
          conv_rhs => rw [hk']
          rw [pow_succ]
          ring
    omega
  · have hc := card_eq_of_isometric hiso
    rw [card_discGroup_fintype D] at hc
    have hdet : D.G.det = D.G 0 0 := Matrix.det_fin_one D.G
    rw [hdet] at hc
    obtain ⟨a, ha⟩ := D.even_diag 0
    have h2a : D.G 0 0 = 2 * a := by omega
    rw [h2a] at hc
    haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    rw [ZMod.card] at hc
    have hpk2 : p ^ k % 2 = 1 := by
      have hp2mod : p % 2 = 1 := by omega
      rw [Nat.pow_mod, hp2mod]
      norm_num
    have hodd : Odd (p ^ k) := Nat.odd_iff.mpr hpk2
    have heven : Even (2 * a).natAbs := by
      refine ⟨a.natAbs, ?_⟩
      rw [Int.natAbs_mul]
      norm_num
      ring
    obtain ⟨r, hr⟩ := heven
    obtain ⟨s, hs⟩ := hodd
    omega

end OformBlock

end PaperA

#print axioms PaperA.census_gap_distribution
#print axioms PaperA.census_total_eq
#print axioms PaperA.census_boundary_obstructed
#print axioms PaperA.sMin_Oform_two
#print axioms PaperA.isometric_disc_gramOform

namespace PaperA

/-! ### Table 1 census counts by order, and the defect `τ` -/

/-- The defect `τ` from Theorem `thm:tau`, evaluated on a census invariant profile. -/
def tauRow (r : CensusRow) : Int :=
  if r.1 = 0 then 0 else
    ((r.1 / 8 : ℕ) : Int) + (if r.1 % 8 > r.2.1 then 1 else 0)
      - (if r.2.1 = 0 then 1 else 0)
      + (if r.1 % 8 = r.2.1 ∧ r.2.2.1 = false then 1 else 0)

/-- Number of census classes with defect `t`. -/
def tauCount (t : Int) : Nat :=
  (census72.map (fun r => if tauRow r = t then r.2.2.2.2 else 0)).sum

/-- **Theorem thm:tau, census distribution** (Paper A §6, Table 1): the 523 classes
have `τ = 0 : 412` and `τ = 1 : 111`. -/
theorem census_tau_distribution : tauCount 0 = 412 ∧ tauCount 1 = 111 := by
  decide

/-- Census rows by order: `(N, classes, boundary-obstructed, τ=0, τ=1)`. -/
def censusByOrder : List (Nat × Nat × Nat × Nat × Nat) := [
  (1, 1, 0, 1, 0), (2, 2, 0, 2, 0), (3, 2, 0, 2, 0), (4, 9, 0, 9, 0),
  (5, 2, 0, 2, 0), (6, 4, 0, 4, 0), (7, 2, 0, 2, 0), (8, 12, 1, 10, 2),
  (9, 4, 0, 4, 0), (10, 4, 0, 4, 0), (11, 2, 0, 2, 0), (12, 18, 2, 16, 2),
  (13, 2, 0, 2, 0), (14, 4, 0, 4, 0), (15, 4, 0, 4, 0), (16, 30, 3, 24, 6),
  (17, 2, 0, 2, 0), (18, 8, 1, 6, 2), (19, 2, 0, 2, 0), (20, 18, 1, 17, 1),
  (21, 4, 0, 4, 0), (22, 4, 0, 4, 0), (23, 2, 0, 2, 0), (24, 24, 1, 21, 3),
  (25, 4, 0, 4, 0), (26, 4, 0, 4, 0), (27, 8, 1, 6, 2), (28, 18, 2, 16, 2),
  (29, 2, 0, 2, 0), (30, 8, 1, 7, 1), (31, 2, 0, 2, 0), (32, 48, 3, 36, 12),
  (64, 99, 8, 70, 29), (81, 14, 1, 13, 1), (128, 150, 8, 102, 48)
]

def bucketClasses (N : Nat) : Nat :=
  ((censusByOrder.filter (fun r => r.1 = N)).map (fun r => r.2.1)).sum
def bucketLeClasses (B : Nat) : Nat :=
  ((censusByOrder.filter (fun r => r.1 ≤ B)).map (fun r => r.2.1)).sum
def bucketBoundary (N : Nat) : Nat :=
  ((censusByOrder.filter (fun r => r.1 = N)).map (fun r => r.2.2.1)).sum
def bucketLeBoundary (B : Nat) : Nat :=
  ((censusByOrder.filter (fun r => r.1 ≤ B)).map (fun r => r.2.2.1)).sum
def bucketTau0 (N : Nat) : Nat :=
  ((censusByOrder.filter (fun r => r.1 = N)).map (fun r => r.2.2.2.1)).sum
def bucketLeTau0 (B : Nat) : Nat :=
  ((censusByOrder.filter (fun r => r.1 ≤ B)).map (fun r => r.2.2.2.1)).sum
def bucketTau1 (N : Nat) : Nat :=
  ((censusByOrder.filter (fun r => r.1 = N)).map (fun r => r.2.2.2.2)).sum
def bucketLeTau1 (B : Nat) : Nat :=
  ((censusByOrder.filter (fun r => r.1 ≤ B)).map (fun r => r.2.2.2.2)).sum

/-- **Table 1 census** (Paper A §4): numbers of classes, boundary-obstructed classes
and defects in the four order buckets `|A| ≤ 32`, `64`, `81`, `128`. -/
theorem census_table1 :
    bucketLeClasses 32 = 260 ∧ bucketClasses 64 = 99 ∧
    bucketClasses 81 = 14 ∧ bucketClasses 128 = 150 ∧
    bucketLeBoundary 32 = 16 ∧ bucketBoundary 64 = 8 ∧
    bucketBoundary 81 = 1 ∧ bucketBoundary 128 = 8 ∧
    bucketLeTau0 32 = 227 ∧ bucketTau0 64 = 70 ∧
    bucketTau0 81 = 13 ∧ bucketTau0 128 = 102 ∧
    bucketLeTau1 32 = 33 ∧ bucketTau1 64 = 29 ∧
    bucketTau1 81 = 1 ∧ bucketTau1 128 = 48 := by
  decide

end PaperA

#print axioms PaperA.census_tau_distribution
#print axioms PaperA.census_table1
