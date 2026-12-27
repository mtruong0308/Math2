/-
  Paper A, §9, Theorem `thm:q5lat` ("Lattice translation").

  This file is self-contained (imports Mathlib only): it consists of a verbatim copy of
  the committed `results/lean/PaperA_Core.lean` as a base, followed by a new block
  formalising the following clauses of Theorem `thm:q5lat` of
  `results/tex/signature-mod8.tex`:

  * `LatticeIso D E` (lattice isometries between even Gram matrices) and the induced
    isometry of discriminant forms `LatticeIso.isometric_disc_of_latticeIso`;
  * `sigPos_eq_sigNeg_of_latticeIso_neg`: an isometry `L → -L` forces balanced signature;
  * `hasPhase_zero_of_latticeIso_neg`: balanced signature forces `c(A) = 0` (mod Milgram);
  * `not_latticeIso_neg_of_hasPhase_four` / `q5lat_no_lift_of_phase_four`: `c(A) = 4`
    forbids an anti-isometry of any lattice realising `A`;
  * `q5lat_lift_iff`: under Nikulin uniqueness, in the stable range, `L ≅ -L` iff `A_L`
    is real (`Isometric (discForm D) (-discForm D)`);
  * `q5lat_splitting`: under Nikulin uniqueness, a non-degenerate splitting `A_L ≅ B ⊕ C`
    lifts to an orthogonal lattice splitting `L ≅ L_B ⊕ L_C`;
  * `overlatSub_even_iff_isotropic` and `overlatSub_not_even_of_nonDegenerate`: even
    overlattices are exactly isotropic condensation subgroups; the preimage of a non-zero
    non-degenerate subgroup is not even.

  Not formalised: the surjectivity refinement of the proof sketch, and Nikulin's theorems
  themselves (they enter as the explicit hypotheses `NikulinUnique`, `NikulinSurj`).
-/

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


open PaperA
open scoped BigOperators


open PaperA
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



open PaperA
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



open PaperA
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



open PaperA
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


#print axioms PaperA.tau_C_block
#print axioms PaperA.tau_E_block
#print axioms PaperA.tau_F_block
#print axioms PaperA.hasPhase_C_block
#print axioms PaperA.hasPhase_E_block
#print axioms PaperA.hasPhase_F_block
/-! ## WP5: assembly of `hasPhase_exists` -/

namespace PaperA

section FinOrthSection

variable {n : ℕ} {α : Fin n → Type*} [∀ i, AddCommGroup (α i)] [∀ i, Fintype (α i)]

/-- Orthogonal sum of a finite family of forms on a dependent product. -/
noncomputable def finOrth (f : ∀ i, α i → QZ) : (∀ i, α i) → QZ :=
  fun x => ∑ i, f i (x i)

/-- A finite orthogonal sum of forms each having a phase has a phase. -/
lemma hasPhase_exists_finOrth {f : ∀ i, α i → QZ}
    (h : ∀ i, ∃ c : ZMod 8, HasPhase (f i) c) :
    ∃ c : ZMod 8, HasPhase (finOrth f) c := by
  induction n with
  | zero =>
      refine ⟨0, ?_⟩
      rw [HasPhase, ZMod.val_zero, pow_zero]
      have hsub : Subsingleton (∀ i : Fin 0, α i) :=
        ⟨fun a b => funext fun i => i.elim0⟩
      have hsum : gaussSum (finOrth f) = 1 := by
        unfold gaussSum
        rw [Fintype.sum_eq_single (0 : ∀ i : Fin 0, α i)]
        · have h0 : finOrth f 0 = 0 := by
            unfold finOrth
            simp
          rw [h0, cexp_zero]
        · intro x hx
          exact absurd (hsub.elim x 0) hx
      have hcard : Fintype.card (∀ i : Fin 0, α i) = 1 := by
        haveI := hsub
        exact Fintype.card_eq_one_iff.mpr ⟨0, fun x => hsub.elim x 0⟩
      unfold tau
      rw [hsum, hcard]
      simp
  | succ n ih =>
      obtain ⟨c0, hc0⟩ := h 0
      obtain ⟨cS, hcS⟩ := ih (fun j : Fin n => h j.succ)
      refine ⟨c0 + cS, ?_⟩
      have hq : HasPhase (orth (f 0) (finOrth (fun j : Fin n => f j.succ))) (c0 + cS) :=
        hasPhase_orth hc0 hcS
      refine hasPhase_congr (addEquivPiFinSucc (α := α)) ?_ hq
      intro x
      simp only [finOrth, orth]
      rw [Fin.sum_univ_succ]
      simp [addEquivPiFinSucc]

end FinOrthSection

/-- Every finite metric 2-group has a Gauss-sum phase (from the Wall–Durfee decomposition). -/
theorem hasPhase_exists_of_two {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hq : IsFiniteMetricGroup q) (hA : ∀ x : A, ∃ n : ℕ, 2 ^ n • x = 0) :
    ∃ c : ZMod 8, HasPhase q c := by
  obtain ⟨r, b, e, hbvalid, hqform⟩ := exists_wallDurfee_decomposition hA q hq
  have hblock : ∀ i : Fin r, ∃ c : ZMod 8, HasPhase ((b i).form) c := by
    intro i
    have hv := hbvalid i
    cases hbi : b i with
    | C r' t =>
        have hval : 0 < r' ∧ Odd t := by
          simpa [hbi, Block2.Valid] using hv
        exact ⟨_, hasPhase_C_block r' hval.1 t hval.2⟩
    | E r' =>
        have hval : 0 < r' := by
          simpa [hbi, Block2.Valid] using hv
        exact ⟨0, hasPhase_E_block r' hval⟩
    | F r' =>
        have hval : 0 < r' := by
          simpa [hbi, Block2.Valid] using hv
        exact ⟨4 * (r' : ZMod 8), hasPhase_F_block r' hval⟩
  obtain ⟨c, hc⟩ := hasPhase_exists_finOrth (f := fun i => (b i).form) hblock
  refine ⟨c, ?_⟩
  refine hasPhase_congr e.symm ?_ hc
  intro y
  rw [hqform (e.symm y)]
  simp [finOrth]

/-- Every finite metric `p`-group with `p` odd has a Gauss-sum phase (from the odd-prime
diagonalisation and the cyclic-block evaluations). -/
theorem hasPhase_exists_of_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hq : IsFiniteMetricGroup q) (hA : ∀ x : A, ∃ n : ℕ, p ^ n • x = 0) :
    ∃ c : ZMod 8, HasPhase q c := by
  obtain ⟨r, k, u, e, hk, hu, hqform⟩ := exists_orthogonal_cyclic_decomposition hp hp2 hA q hq
  haveI hfact : Fact p.Prime := ⟨hp⟩
  haveI hne : NeZero p := ⟨hp.ne_zero⟩
  have hblock : ∀ i : Fin r, ∃ c : ZMod 8, HasPhase (cyclicForm p (k i) (u i)) c := by
    intro i
    have hki : 0 < k i := hk i
    have hui : (u i : ZMod p) ≠ 0 := by
      intro h0
      exact hu i ((CharP.intCast_eq_zero_iff (ZMod p) p (u i)).mp h0)
    rcases Nat.even_or_odd (k i) with hk_even | hk_odd
    · obtain ⟨m, hm⟩ := hk_even
      have hk2 : k i = 2 * m := by omega
      rw [hk2]
      exact ⟨0, hasPhase_cyclicForm_even p m hp2 (u i) hui⟩
    · obtain ⟨m, hm⟩ := hk_odd
      have hk2 : k i = 2 * m + 1 := by omega
      rw [hk2]
      have hpmod : p % 4 = 1 ∨ p % 4 = 3 := by
        have h2 : p % 2 = 1 := by
          rcases hp.eq_two_or_odd with h | h
          · exact absurd h hp2
          · exact h
        omega
      rcases hpmod with h1 | h3
      · rcases legendreSym.eq_one_or_neg_one (p := p) (a := u i) hui with hleg | hleg
        · exact ⟨0, hasPhase_cyclicForm_odd_p1_pos p m hp2 (u i) hui h1 hleg⟩
        · exact ⟨4, hasPhase_cyclicForm_odd_p1_neg p m hp2 (u i) hui h1 hleg⟩
      · exact ⟨_, hasPhase_cyclicForm_odd_p3 p m hp2 (u i) hui h3⟩
  obtain ⟨c, hc⟩ := hasPhase_exists_finOrth (f := fun i => cyclicForm p (k i) (u i)) hblock
  refine ⟨c, ?_⟩
  refine hasPhase_congr e.symm ?_ hc
  intro y
  rw [hqform (e.symm y)]
  simp [finOrth]

/-- **Every finite metric group has a Gauss-sum phase**: `τ(q) = ζ₈^c` for some `c : ZMod 8`. -/
theorem hasPhase_exists {A : Type u} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hq : IsFiniteMetricGroup q) : ∃ c : ZMod 8, HasPhase q c :=
  hasPhase_exists_of_primary (fun p hp => by
    by_cases h2 : p = 2
    · subst h2
      intro B _ _ r hr hB
      exact hasPhase_exists_of_two hr hB
    · intro B _ _ r hr hB
      exact hasPhase_exists_of_odd hp h2 hr hB) hq

/-- The eighth power of the normalised Gauss sum of a finite metric group is `1`. -/
theorem tau_pow_eight {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hq : IsFiniteMetricGroup q) : tau q ^ 8 = 1 := by
  obtain ⟨c, hc⟩ := hasPhase_exists hq
  rw [HasPhase] at hc
  rw [hc, ← pow_mul, mul_comm, pow_mul, zeta8_pow_eight, one_pow]

end PaperA

#print axioms PaperA.hasPhase_exists_of_two
#print axioms PaperA.hasPhase_exists_of_odd
#print axioms PaperA.hasPhase_exists
#print axioms PaperA.tau_pow_eight

/-! ## Proposition 2.3: the parity law `c(A,q) ≡ rank₂(A) (mod 2)` -/

namespace PaperA

/-- Multiplication by `n` as an additive endomorphism. -/
def nsmulHom (A : Type*) [AddCommGroup A] (n : ℕ) : A →+ A where
  toFun x := n • x
  map_zero' := nsmul_zero n
  map_add' x y := nsmul_add x y n

/-- The `ZMod 2`-module structure on `A / 2A` (exponent-2 quotient). -/
noncomputable instance instModuleZModTwoQuot (A : Type*) [AddCommGroup A] :
    Module (ZMod 2) (A ⧸ (nsmulHom A 2).range) :=
  QuotientAddGroup.zmodModule (n := 2) (H := (nsmulHom A 2).range) (fun x => ⟨x, rfl⟩)

/-- `rank₂(A)`: the `F₂`-dimension of `A / 2A` (the number of cyclic summands of the
2-primary part of `A`). -/
noncomputable def rank2 (A : Type*) [AddCommGroup A] : ℕ :=
  Module.finrank (ZMod 2) (A ⧸ (nsmulHom A 2).range)

section Rank2Basic

variable {A : Type*} [AddCommGroup A]

lemma mem_range_nsmulHom_two_iff (x : A) :
    x ∈ (nsmulHom A 2).range ↔ ∃ y : A, 2 • y = x := by
  simp [AddMonoidHom.mem_range, nsmulHom]

/-- Cardinality form of `rank₂`: `|A / 2A| = 2 ^ rank₂(A)`. -/
lemma pow_rank2_eq_card [Fintype A] :
    2 ^ rank2 A = Nat.card (A ⧸ (nsmulHom A 2).range) := by
  classical
  haveI : Fintype (A ⧸ (nsmulHom A 2).range) :=
    AddSubgroup.fintypeQuotientOfFiniteIndex (H := (nsmulHom A 2).range)
  unfold rank2
  rw [Nat.card_eq_fintype_card]
  have hcf := Module.card_eq_pow_finrank (K := ZMod 2) (V := A ⧸ (nsmulHom A 2).range)
  rw [show Fintype.card (ZMod 2) = 2 by simp [ZMod.card]] at hcf
  exact hcf.symm

/-- `rank₂` is invariant under additive equivalences. -/
lemma rank2_congr {B : Type*} [AddCommGroup B] [Fintype A] [Fintype B] (e : A ≃+ B) :
    rank2 A = rank2 B := by
  classical
  have hmap : AddSubgroup.map (e : A →+ B) (nsmulHom A 2).range = (nsmulHom B 2).range := by
    ext b
    rw [AddSubgroup.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [mem_range_nsmulHom_two_iff] at ha ⊢
      obtain ⟨y, hy⟩ := ha
      exact ⟨e y, by simpa [hy] using (map_nsmul (e : A →+ B) 2 y).symm⟩
    · intro hb
      rw [mem_range_nsmulHom_two_iff] at hb
      obtain ⟨y, rfl⟩ := hb
      refine ⟨e.symm (2 • y), ?_, e.apply_symm_apply (2 • y)⟩
      exact (mem_range_nsmulHom_two_iff _).mpr ⟨e.symm y, by rw [map_nsmul]⟩
  let q := QuotientAddGroup.congr (nsmulHom A 2).range (nsmulHom B 2).range e hmap
  have hcard : Nat.card (A ⧸ (nsmulHom A 2).range) = Nat.card (B ⧸ (nsmulHom B 2).range) :=
    Nat.card_congr q.toEquiv
  have h1 := pow_rank2_eq_card (A := A)
  have h2 := pow_rank2_eq_card (A := B)
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by
    change 2 ^ rank2 A = 2 ^ rank2 B
    rw [h1, h2, hcard])

/-- `rank₂` is additive over direct products. -/
lemma rank2_prod (B : Type*) [AddCommGroup B] [Fintype A] [Fintype B] :
    rank2 (A × B) = rank2 A + rank2 B := by
  classical
  let f : A × B →+ (A ⧸ (nsmulHom A 2).range) × (B ⧸ (nsmulHom B 2).range) :=
    ((QuotientAddGroup.mk' (nsmulHom A 2).range).comp (AddMonoidHom.fst A B)).prod
      ((QuotientAddGroup.mk' (nsmulHom B 2).range).comp (AddMonoidHom.snd A B))
  have hfker : f.ker = (nsmulHom (A × B) 2).range := by
    ext p
    simp only [AddMonoidHom.mem_ker, f, AddMonoidHom.prod_apply, AddMonoidHom.comp_apply,
      QuotientAddGroup.mk'_apply, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd]
    constructor
    · intro h
      have h1 : p.1 ∈ (nsmulHom A 2).range :=
        (QuotientAddGroup.eq_zero_iff p.1).mp (congrArg Prod.fst h)
      have h2 : p.2 ∈ (nsmulHom B 2).range :=
        (QuotientAddGroup.eq_zero_iff p.2).mp (congrArg Prod.snd h)
      rw [mem_range_nsmulHom_two_iff] at h1 h2 ⊢
      obtain ⟨y1, hy1⟩ := h1
      obtain ⟨y2, hy2⟩ := h2
      exact ⟨(y1, y2), Prod.ext (by simpa using hy1) (by simpa using hy2)⟩
    · intro hp
      rw [mem_range_nsmulHom_two_iff] at hp
      obtain ⟨y, hy⟩ := hp
      rw [← hy]
      ext
      · exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨y.1, by simp [nsmulHom]⟩
      · exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨y.2, by simp [nsmulHom]⟩
  have hsurj : Function.Surjective f := by
    intro ⟨a, b⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (nsmulHom A 2).range a
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (nsmulHom B 2).range b
    exact ⟨(x, y), rfl⟩
  let q := QuotientAddGroup.quotientKerEquivOfSurjective f hsurj
  have hcard : Nat.card ((A × B) ⧸ (nsmulHom (A × B) 2).range)
      = Nat.card (A ⧸ (nsmulHom A 2).range) * Nat.card (B ⧸ (nsmulHom B 2).range) := by
    rw [← hfker, Nat.card_congr q.toEquiv, Nat.card_prod]
  have h1 := pow_rank2_eq_card (A := A × B)
  have h2 := pow_rank2_eq_card (A := A)
  have h3 := pow_rank2_eq_card (A := B)
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by
    change 2 ^ rank2 (A × B) = 2 ^ (rank2 A + rank2 B)
    rw [h1, hcard, ← h2, ← h3, ← pow_add])

/-- If `|A|` is odd then `rank₂(A) = 0`. -/
lemma rank2_eq_zero_of_odd_card [Fintype A] (h : Odd (Fintype.card A)) : rank2 A = 0 := by
  classical
  have hinj : Function.Injective (fun y : A => 2 • y) := by
    intro y1 y2 h12
    have hzero : 2 • (y1 - y2) = 0 := by
      rw [smul_sub, sub_eq_zero]; exact h12
    have hord : addOrderOf (y1 - y2) ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hzero
    have hord2 : addOrderOf (y1 - y2) ∣ Fintype.card A := addOrderOf_dvd_card
    rcases (Nat.dvd_prime Nat.prime_two).mp hord with h1 | h2
    · exact sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h1)
    · exact absurd (h2 ▸ hord2) h.not_two_dvd_nat
  have hsurj : Function.Surjective (fun y : A => 2 • y) :=
    Finite.injective_iff_surjective.mp hinj
  have htop : (nsmulHom A 2).range = ⊤ := by
    rw [AddSubgroup.eq_top_iff']
    intro x
    obtain ⟨y, hy⟩ := hsurj x
    exact (mem_range_nsmulHom_two_iff x).mpr ⟨y, hy⟩
  have hcard1 : Nat.card (A ⧸ (nsmulHom A 2).range) = 1 := by
    rw [htop]
    haveI : Subsingleton (A ⧸ (⊤ : AddSubgroup A)) := QuotientAddGroup.subsingleton_quotient_top
    haveI : Fintype (A ⧸ (⊤ : AddSubgroup A)) := Fintype.ofSubsingleton 0
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_eq_one_iff.mpr ⟨0, fun x => Subsingleton.elim x 0⟩
  have h2 := pow_rank2_eq_card (A := A)
  rw [hcard1] at h2
  by_contra hk
  have hk1 : 1 ≤ rank2 A := Nat.one_le_iff_ne_zero.mpr hk
  have hge : 2 ≤ 2 ^ rank2 A := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ rank2 A := Nat.pow_le_pow_right (by norm_num) hk1
  omega

end Rank2Basic

section Rank2Computations

/-- `rank₂(ZMod (2^r)) = 1` for `r ≥ 1`. -/
lemma rank2_zmod_two_pow (r : ℕ) (hr : 1 ≤ r) : rank2 (ZMod (2 ^ r)) = 1 := by
  classical
  haveI : NeZero (2 ^ r) := ⟨pow_ne_zero _ (by norm_num)⟩
  have hdvd : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
  let φ : ZMod (2 ^ r) →+ ZMod 2 := (ZMod.castHom hdvd (ZMod 2)).toAddMonoidHom
  have hφ : ∀ x : ZMod (2 ^ r), φ x = ((x.val : ℕ) : ZMod 2) := by
    intro x
    change (ZMod.castHom hdvd (ZMod 2)) x = _
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  have hker : φ.ker = (nsmulHom (ZMod (2 ^ r)) 2).range := by
    ext x
    rw [AddMonoidHom.mem_ker, mem_range_nsmulHom_two_iff]
    constructor
    · intro hx
      rw [hφ] at hx
      have hdvd2 : 2 ∣ x.val := (ZMod.natCast_eq_zero_iff x.val 2).mp hx
      obtain ⟨k, hk⟩ := hdvd2
      refine ⟨((k : ℕ) : ZMod (2 ^ r)), ?_⟩
      rw [← ZMod.natCast_zmod_val x, hk]
      push_cast
      rw [nsmul_eq_mul]
      ring
    · rintro ⟨y, rfl⟩
      change φ (2 • y) = 0
      rw [map_nsmul, two_nsmul]
      have h2 : (2 : ZMod 2) = 0 := by decide
      calc φ y + φ y = (2 : ZMod 2) * φ y := by ring
        _ = 0 := by rw [h2, zero_mul]
  have hsurj : Function.Surjective φ := by
    intro c
    refine ⟨((c.val : ℕ) : ZMod (2 ^ r)), ?_⟩
    rw [hφ, ZMod.val_natCast]
    have hlt : c.val < 2 ^ r := by
      have h1 : c.val < 2 := ZMod.val_lt c
      have h2 : 2 ≤ 2 ^ r := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
      omega
    rw [Nat.mod_eq_of_lt hlt, ZMod.natCast_zmod_val]
  have hq : ZMod (2 ^ r) ⧸ (nsmulHom (ZMod (2 ^ r)) 2).range ≃+ ZMod 2 := by
    rw [← hker]
    exact QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj
  have hcard : Nat.card (ZMod (2 ^ r) ⧸ (nsmulHom (ZMod (2 ^ r)) 2).range) = 2 := by
    rw [Nat.card_congr hq.toEquiv, Nat.card_zmod]
  have h2 := pow_rank2_eq_card (A := ZMod (2 ^ r))
  rw [hcard] at h2
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by
    change 2 ^ rank2 (ZMod (2 ^ r)) = 2 ^ 1
    rw [h2])

/-- `rank₂` of a `C`-block group: `rank₂(ZMod (2^r)) = 1`. -/
lemma rank2_block_C (r : ℕ) (hr : 1 ≤ r) (t : ℤ) : rank2 (Block2.group (.C r t)) = 1 :=
  rank2_zmod_two_pow r hr

/-- `rank₂` of an `E`-block group: `rank₂((ZMod (2^r))²) = 2`. -/
lemma rank2_block_E (r : ℕ) (hr : 1 ≤ r) : rank2 (Block2.group (.E r)) = 2 := by
  change rank2 (ZMod (2 ^ r) × ZMod (2 ^ r)) = 2
  rw [rank2_prod (A := ZMod (2 ^ r)) (B := ZMod (2 ^ r)), rank2_zmod_two_pow r hr]

/-- `rank₂` of an `F`-block group: `rank₂((ZMod (2^r))²) = 2`. -/
lemma rank2_block_F (r : ℕ) (hr : 1 ≤ r) : rank2 (Block2.group (.F r)) = 2 := by
  change rank2 (ZMod (2 ^ r) × ZMod (2 ^ r)) = 2
  rw [rank2_prod (A := ZMod (2 ^ r)) (B := ZMod (2 ^ r)), rank2_zmod_two_pow r hr]

end Rank2Computations

section ParityLemmas

/-- The value of an odd integer in `ZMod 8` is odd. -/
lemma zmod8_val_odd_of_odd (E : ℤ) (h : Odd E) : ((E : ZMod 8).val) % 2 = 1 := by
  have hv := ZMod.val_intCast (n := 8) E
  have hnn : 0 ≤ E % 8 := Int.emod_nonneg E (by norm_num)
  have hlt : E % 8 < 8 := Int.emod_lt_of_pos E (by norm_num)
  obtain ⟨k, hk⟩ := h
  have hdiv := Int.emod_add_mul_ediv E 8
  have hodd : E % 8 = 1 ∨ E % 8 = 3 ∨ E % 8 = 5 ∨ E % 8 = 7 := by omega
  rcases hodd with h' | h' | h' | h' <;> omega

/-- The value of `4 * (r : ZMod 8)` is even. -/
lemma zmod8_four_mul_val_parity (r : ℕ) : (4 * (r : ZMod 8)).val % 2 = 0 := by
  have h : (4 * (r : ZMod 8)) = ((4 * r : ℕ) : ZMod 8) := by push_cast; ring
  rw [h, ZMod.val_natCast]
  omega

/-- The value of `2 * (1 : ZMod 8)` is even. -/
lemma zmod8_two_leg_one_parity : (2 * ((1 : ℤ) : ZMod 8)).val % 2 = 0 := by
  have h : (2 * ((1 : ℤ) : ZMod 8)) = (2 : ZMod 8) := by push_cast; ring
  rw [h]
  decide

/-- The value of `2 * (-1 : ZMod 8)` is even. -/
lemma zmod8_two_leg_neg_one_parity : (2 * ((-1 : ℤ) : ZMod 8)).val % 2 = 0 := by
  have h : (2 * ((-1 : ℤ) : ZMod 8)) = (-2 : ZMod 8) := by push_cast; ring
  rw [h]
  decide

/-- The value of `4 : ZMod 8` is even. -/
lemma zmod8_four_parity : ((4 : ZMod 8)).val % 2 = 0 := by decide

/-- The value of `0 : ZMod 8` is even. -/
lemma zmod8_zero_parity : ((0 : ZMod 8)).val % 2 = 0 := by simp

/-- Parity of a sum of `ZMod 8` elements is the parity of the sum of the values. -/
lemma zmod8_sum_val_parity {ι : Type*} (s : Finset ι) (c : ι → ZMod 8) :
    (∑ i ∈ s, c i).val % 2 = (∑ i ∈ s, (c i).val) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ZMod.val_add,
        Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 8)]
      have h1 : ((c a).val + (∑ i ∈ s, c i).val) % 2
          = ((c a).val % 2 + (∑ i ∈ s, c i).val % 2) % 2 := Nat.add_mod _ _ 2
      rw [h1, ih, ← Nat.add_mod _ _ 2]

end ParityLemmas

section FinOrthPhase

variable {n : ℕ} {α : Fin n → Type*} [∀ i, AddCommGroup (α i)] [∀ i, Fintype (α i)]

/-- Explicit phase of a finite orthogonal sum: the sum of the phases. -/
lemma hasPhase_finOrth_phase {f : ∀ i, α i → QZ} {c : Fin n → ZMod 8}
    (h : ∀ i, HasPhase (f i) (c i)) :
    HasPhase (finOrth f) (∑ i, c i) := by
  induction n with
  | zero =>
      have hsum : (∑ i : Fin 0, c i) = 0 := by simp
      rw [hsum, HasPhase, ZMod.val_zero, pow_zero]
      have hsub : Subsingleton (∀ i : Fin 0, α i) :=
        ⟨fun a b => funext fun i => i.elim0⟩
      have hsum0 : gaussSum (finOrth f) = 1 := by
        unfold gaussSum
        rw [Fintype.sum_eq_single (0 : ∀ i : Fin 0, α i)]
        · have h0 : finOrth f 0 = 0 := by unfold finOrth; simp
          rw [h0, cexp_zero]
        · intro x hx
          exact absurd (hsub.elim x 0) hx
      have hcard : Fintype.card (∀ i : Fin 0, α i) = 1 := by
        haveI := hsub
        exact Fintype.card_eq_one_iff.mpr ⟨0, fun x => hsub.elim x 0⟩
      unfold tau
      rw [hsum0, hcard]
      simp
  | succ n ih =>
      have h0 := h 0
      have hS : HasPhase (finOrth (fun j : Fin n => f j.succ)) (∑ j : Fin n, c j.succ) :=
        ih (fun j => h j.succ)
      have hq := hasPhase_orth h0 hS
      rw [Fin.sum_univ_succ]
      refine hasPhase_congr (addEquivPiFinSucc (α := α)) ?_ hq
      intro x
      simp only [finOrth, orth]
      rw [Fin.sum_univ_succ]
      simp [addEquivPiFinSucc]

end FinOrthPhase

section ParityLaw

/-- Sums of naturals have the parity of the sum of their parities. -/
lemma sum_mod_two {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i) % 2 = (∑ i ∈ s, f i % 2) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod (f a) (∑ i ∈ s, f i) 2, ih,
        Nat.add_mod (f a % 2) (∑ i ∈ s, f i % 2) 2, Nat.mod_mod_of_dvd (f a) (dvd_refl 2)]

/-- `rank₂` of a finite dependent product is the sum of the `rank₂` of the factors. -/
lemma rank2_pi {n : ℕ} {α : Fin n → Type*} [∀ i, AddCommGroup (α i)] [∀ i, Fintype (α i)] :
    rank2 (∀ i, α i) = ∑ i, rank2 (α i) := by
  classical
  induction n with
  | zero =>
      have hsub : Subsingleton (∀ i : Fin 0, α i) :=
        ⟨fun a b => funext fun i => i.elim0⟩
      have hcard : Fintype.card (∀ i : Fin 0, α i) = 1 := by
        haveI := hsub
        exact Fintype.card_eq_one_iff.mpr ⟨0, fun x => hsub.elim x 0⟩
      rw [rank2_eq_zero_of_odd_card (by rw [hcard]; norm_num)]
      simp
  | succ n ih =>
      rw [← rank2_congr (addEquivPiFinSucc (α := α))]
      rw [rank2_prod (A := α 0) (B := (j : Fin n) → α j.succ)]
      rw [ih]
      rw [Fin.sum_univ_succ]

/-- **Parity law for finite metric 2-groups**: `c ≡ rank₂(A) (mod 2)`. -/
theorem parity_law_of_two {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hq : IsFiniteMetricGroup q) (hA : ∀ x : A, ∃ n : ℕ, 2 ^ n • x = 0)
    {c : ZMod 8} (hc : HasPhase q c) : c.val % 2 = rank2 A % 2 := by
  classical
  obtain ⟨r, b, e, hbvalid, hqform⟩ := exists_wallDurfee_decomposition hA q hq
  have hblock : ∀ i : Fin r,
      ∃ c : ZMod 8, HasPhase ((b i).form) c ∧ c.val % 2 = rank2 ((b i).group) % 2 := by
    intro i
    have hv := hbvalid i
    cases hbi : b i with
    | C r' t =>
        have hval : 0 < r' ∧ Odd t := by simpa [hbi, Block2.Valid] using hv
        refine ⟨((t + 4 * (r' : ℤ) * (eps2 t : ℤ) : ℤ) : ZMod 8),
          hasPhase_C_block r' hval.1 t hval.2, ?_⟩
        have hodd : Odd (t + 4 * (r' : ℤ) * (eps2 t : ℤ)) := by
          obtain ⟨k, hk⟩ := hval.2
          exact ⟨k + 2 * (r' : ℤ) * (eps2 t : ℤ), by rw [hk]; ring⟩
        rw [zmod8_val_odd_of_odd _ hodd, rank2_block_C r' hval.1 t]
    | E r' =>
        have hval : 0 < r' := by simpa [hbi, Block2.Valid] using hv
        refine ⟨0, hasPhase_E_block r' hval, ?_⟩
        rw [zmod8_zero_parity, rank2_block_E r' hval]
    | F r' =>
        have hval : 0 < r' := by simpa [hbi, Block2.Valid] using hv
        refine ⟨4 * (r' : ZMod 8), hasPhase_F_block r' hval, ?_⟩
        rw [zmod8_four_mul_val_parity, rank2_block_F r' hval]
  choose cb hcb hcp using hblock
  have hsum : HasPhase (finOrth (fun i => (b i).form)) (∑ i, cb i) :=
    hasPhase_finOrth_phase hcb
  have hqphase : HasPhase q (∑ i, cb i) := by
    refine hasPhase_congr e.symm ?_ hsum
    intro y
    rw [hqform (e.symm y)]
    simp [finOrth]
  have hceq : c = ∑ i, cb i := hasPhase_unique hq hc hqphase
  rw [hceq, zmod8_sum_val_parity]
  -- compare the two sums mod 2
  have hterm : ∀ i : Fin r, (cb i).val % 2 = rank2 ((b i).group) % 2 := hcp
  have hsum_parity : (∑ i, (cb i).val) % 2 = (∑ i, rank2 ((b i).group)) % 2 := by
    rw [sum_mod_two Finset.univ (fun i => (cb i).val)]
    simp_rw [hcp]
    rw [← sum_mod_two Finset.univ (fun i => rank2 ((b i).group))]
  rw [hsum_parity]
  -- rank2 A = sum of block ranks
  have hrk : rank2 A = ∑ i, rank2 ((b i).group) := by
    rw [rank2_congr e]
    exact rank2_pi
  rw [hrk]

/-- **Parity law for finite metric `p`-groups with `p` odd**: the phase is even. -/
theorem parity_law_of_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hq : IsFiniteMetricGroup q) (hA : ∀ x : A, ∃ n : ℕ, p ^ n • x = 0)
    {c : ZMod 8} (hc : HasPhase q c) : c.val % 2 = rank2 A % 2 := by
  classical
  obtain ⟨r, k, u, e, hk, hu, hqform⟩ := exists_orthogonal_cyclic_decomposition hp hp2 hA q hq
  haveI hfact : Fact p.Prime := ⟨hp⟩
  haveI hne : NeZero p := ⟨hp.ne_zero⟩
  have hblock : ∀ i : Fin r,
      ∃ c : ZMod 8, HasPhase (cyclicForm p (k i) (u i)) c ∧ c.val % 2 = 0 := by
    intro i
    have hui : (u i : ZMod p) ≠ 0 := by
      intro h0
      exact hu i ((CharP.intCast_eq_zero_iff (ZMod p) p (u i)).mp h0)
    rcases Nat.even_or_odd (k i) with hk_even | hk_odd
    · obtain ⟨m, hm⟩ := hk_even
      have hk2 : k i = 2 * m := by omega
      rw [hk2]
      exact ⟨0, hasPhase_cyclicForm_even p m hp2 (u i) hui, zmod8_zero_parity⟩
    · obtain ⟨m, hm⟩ := hk_odd
      have hk2 : k i = 2 * m + 1 := by omega
      rw [hk2]
      have hpmod : p % 4 = 1 ∨ p % 4 = 3 := by
        have h2 : p % 2 = 1 := by
          rcases hp.eq_two_or_odd with h | h
          · exact absurd h hp2
          · exact h
        omega
      rcases hpmod with h1 | h3
      · rcases legendreSym.eq_one_or_neg_one (p := p) (a := u i) hui with hleg | hleg
        · exact ⟨0, hasPhase_cyclicForm_odd_p1_pos p m hp2 (u i) hui h1 hleg, zmod8_zero_parity⟩
        · exact ⟨4, hasPhase_cyclicForm_odd_p1_neg p m hp2 (u i) hui h1 hleg, zmod8_four_parity⟩
      · refine ⟨2 * (legendreSym p (u i) : ZMod 8),
          hasPhase_cyclicForm_odd_p3 p m hp2 (u i) hui h3, ?_⟩
        rcases legendreSym.eq_one_or_neg_one (p := p) (a := u i) hui with hleg | hleg
        · rw [hleg]; exact zmod8_two_leg_one_parity
        · rw [hleg]; exact zmod8_two_leg_neg_one_parity
  choose cb hcb hcp using hblock
  have hsum : HasPhase (finOrth (fun i => cyclicForm p (k i) (u i))) (∑ i, cb i) :=
    hasPhase_finOrth_phase hcb
  have hqphase : HasPhase q (∑ i, cb i) := by
    refine hasPhase_congr e.symm ?_ hsum
    intro y
    rw [hqform (e.symm y)]
    simp [finOrth]
  have hceq : c = ∑ i, cb i := hasPhase_unique hq hc hqphase
  rw [hceq, zmod8_sum_val_parity]
  have hsum0 : (∑ i, (cb i).val) % 2 = 0 := by
    have hdvd : 2 ∣ ∑ i, (cb i).val := by
      refine Finset.dvd_sum ?_
      intro i _
      exact Nat.dvd_iff_mod_eq_zero.mpr (hcp i)
    exact Nat.dvd_iff_mod_eq_zero.mp hdvd
  rw [hsum0]
  have hodd : Odd (Fintype.card A) := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h2d
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card 2 h2d
    obtain ⟨n, hn⟩ := hA x
    have hdvd : addOrderOf x ∣ p ^ n := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn
    rw [hx] at hdvd
    have h2dvd : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow hdvd
    rcases (Nat.dvd_prime hp).mp h2dvd with h | h
    · exact absurd h (by norm_num)
    · exact hp2 h.symm
  rw [rank2_eq_zero_of_odd_card hodd]

/-- **Proposition 2.3 (parity law)**: for every finite metric group, `c(A,q) ≡ rank₂(A) (mod 2)`. -/
theorem parity_law {A : Type u} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hq : IsFiniteMetricGroup q) {c : ZMod 8} (hc : HasPhase q c) :
    c.val % 2 = rank2 A % 2 := by
  classical
  suffices h : ∀ N : ℕ, ∀ (A : Type u) [AddCommGroup A] [Fintype A] (q : A → QZ),
      Fintype.card A = N → IsFiniteMetricGroup q →
      ∀ c : ZMod 8, HasPhase q c → c.val % 2 = rank2 A % 2 from
    h (Fintype.card A) A q rfl hq c hc
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro A _ _ q hcard hq c hc
    by_cases hN1 : N = 1
    · have hcard1 : Fintype.card A = 1 := hcard.trans hN1
      have hsub : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard1)
      have hcval : c.val = 0 := by
        rw [HasPhase] at hc
        have hsum : gaussSum q = 1 := by
          unfold gaussSum
          rw [Fintype.sum_eq_single (0 : A)]
          · simp [hq.1.map_zero]
          · intro x hx
            exact absurd (hsub.elim x 0) hx
        have htau : tau q = 1 := by
          unfold tau
          rw [hsum, hcard1]
          simp
        rw [htau] at hc
        exact zeta8_pow_inj (ZMod.val_lt c) (by norm_num) (by rw [← hc]; simp)
      rw [hcval, rank2_eq_zero_of_odd_card (by rw [hcard1]; norm_num)]
    · have hN0 : N ≠ 0 := by rw [← hcard]; exact Fintype.card_ne_zero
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
      have hcard_eq : Fintype.card A = Fintype.card H * Fintype.card K := by
        rw [← Fintype.card_congr (complAddEquiv H K hsup hdisj).toEquiv, Fintype.card_prod]
      have hKpos : 0 < Fintype.card K := Fintype.card_pos
      have hKlt : Fintype.card K < N := by
        have h1 : 1 * Fintype.card K < Fintype.card H * Fintype.card K :=
          Nat.mul_lt_mul_of_pos_right (by omega : 1 < Fintype.card H) hKpos
        rw [one_mul] at h1
        rw [← hcard, hcard_eq]
        exact h1
      -- phases of the two pieces
      have hHex : ∃ cH : ZMod 8, HasPhase (fun x : H => q x.1) cH := by
        by_cases h2 : p = 2
        · refine hasPhase_exists_of_two hqH (fun x => ?_)
          obtain ⟨j, hj⟩ := hHp x
          exact ⟨j, by simpa [h2] using hj⟩
        · exact hasPhase_exists_of_odd hp h2 hqH hHp
      obtain ⟨cH, hcH⟩ := hHex
      obtain ⟨cK, hcK⟩ := hasPhase_exists hqK
      have hHpar : cH.val % 2 = rank2 H % 2 := by
        by_cases h2 : p = 2
        · refine parity_law_of_two hqH (fun x => ?_) hcH
          obtain ⟨j, hj⟩ := hHp x
          exact ⟨j, by simpa [h2] using hj⟩
        · exact parity_law_of_odd hp h2 hqH hHp hcH
      have hKpar : cK.val % 2 = rank2 K % 2 :=
        ih (Fintype.card K) hKlt K (fun y : K => q y.1) rfl hqK cK hcK
      have hphase : HasPhase q (cH + cK) := by
        have hq' : HasPhase (orth (fun x : H => q x.1) (fun y : K => q y.1)) (cH + cK) :=
          hasPhase_orth hcH hcK
        refine hasPhase_congr (complAddEquiv H K hsup hdisj) ?_ hq'
        intro p
        change q (p.1.1 + p.2.1) = q p.1.1 + q p.2.1
        rw [hq.1.quad_add, horth p.1.1 p.1.2 p.2.1 p.2.2, add_zero]
      have hceq : c = cH + cK := hasPhase_unique hq hc hphase
      have hrank : rank2 A = rank2 H + rank2 K := by
        rw [← rank2_congr (complAddEquiv H K hsup hdisj)]
        exact rank2_prod (A := H) (B := K)
      rw [hceq, ZMod.val_add, hrank, Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 8),
        Nat.add_mod cH.val cK.val 2, Nat.add_mod (rank2 H) (rank2 K) 2, hHpar, hKpar]

end ParityLaw



end PaperA

#print axioms PaperA.parity_law
#print axioms PaperA.parity_law_of_two
#print axioms PaperA.parity_law_of_odd
#print axioms PaperA.rank2_prod
#print axioms PaperA.rank2_zmod_two_pow

namespace PaperA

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

theorem F1_self_neg : ∀ x : ZMod 2 × ZMod 2, Block2.form (.F 1) x = - Block2.form (.F 1) x := by
  intro x
  have h2 : Block2.form (.F 1) x + Block2.form (.F 1) x = 0 := by
    have h : (2 : ℕ) • Block2.form (.F 1) x = 0 := by
      unfold Block2.form
      rw [QZ.nsmul_coe_div2 2 _ 1]
      rw [show (0 : QZ) = (((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ 1)) : ℝ) : QZ) by simp]
      rw [QZ.coe_div_two_pow_eq_iff]
      have h2z : (2 : ZMod 2) = 0 := by decide
      push_cast
      rw [h2z, mul_zero]
    simpa [two_nsmul] using h
  exact eq_neg_of_add_eq_zero_left h2

theorem F1_anisotropic : ∀ x : ZMod 2 × ZMod 2, x ≠ 0 → Block2.form (.F 1) x ≠ 0 := by
  intro x hx hzero
  apply hx
  have hA : (((x.1.val : ℤ) ^ 2 + (x.1.val : ℤ) * (x.2.val : ℤ) + (x.2.val : ℤ) ^ 2 : ℤ) : ZMod 2) = 0 := by
    have h := hzero
    unfold Block2.form at h
    rw [show (0 : QZ) = (((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ 1)) : ℝ) : QZ) by simp] at h
    exact (QZ.coe_div_two_pow_eq_iff).mp h
  have hmain : ∀ x : ZMod 2 × ZMod 2,
      (((x.1.val : ℤ) ^ 2 + (x.1.val : ℤ) * (x.2.val : ℤ) + (x.2.val : ℤ) ^ 2 : ℤ) : ZMod 2) = 0 → x = 0 := by decide
  exact hmain x hA

theorem E1_has_lagrangian :
    ∃ L : AddSubgroup (ZMod 2 × ZMod 2), IsLagrangian (Block2.form (.E 1)) L := by
  let q : ZMod 2 × ZMod 2 → QZ := fun x =>
    ((((x.1.val : ℤ) * (x.2.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ 1) : QZ)
  change ∃ L : AddSubgroup (ZMod 2 × ZMod 2), IsLagrangian q L
  refine ⟨AddSubgroup.zmultiples ((1 : ZMod 2), 0), ?_⟩
  have hmem : ∀ x : ZMod 2 × ZMod 2, x ∈ AddSubgroup.zmultiples ((1 : ZMod 2), 0) ↔ x.2 = 0 := by
    intro x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := (AddSubgroup.mem_zmultiples_iff).mp hx
      rw [← hk]
      simp
    · intro hx
      rw [AddSubgroup.mem_zmultiples_iff]
      refine ⟨(x.1.val : ℤ), ?_⟩
      apply Prod.ext
      · simp [zsmul_eq_mul]
      · simp [hx]
  have hzero : ∀ x ∈ AddSubgroup.zmultiples ((1 : ZMod 2), 0), q x = 0 := by
    intro x hx
    have hx2 : x.2 = 0 := (hmem x).mp hx
    unfold q
    simp [hx2]
  refine ⟨hzero, ?_, ?_⟩
  · intro x hx y hy
    rw [polar, hzero (x + y) (AddSubgroup.add_mem _ hx hy), hzero x hx, hzero y hy]
    simp
  · intro x hx
    rw [hmem]
    have hy0 : ((1 : ZMod 2), (0 : ZMod 2)) ∈ AddSubgroup.zmultiples ((1 : ZMod 2), 0) := by
      rw [hmem]
    have h := hx ((1 : ZMod 2), 0) hy0
    rw [polar] at h
    have hq1 : q ((1 : ZMod 2), (0 : ZMod 2)) = 0 := by
      unfold q
      simp
    have hxy : q (x + ((1 : ZMod 2), (0 : ZMod 2))) = q x := by
      rw [hq1] at h
      have h' : q (x + ((1 : ZMod 2), (0 : ZMod 2))) - q x = 0 := by simpa using h
      exact sub_eq_zero.mp h'
    have hcong : ((((x.1 + 1).val : ℤ) * (x.2.val : ℤ) : ℤ) : ZMod 2) =
        (((x.1.val : ℤ) * (x.2.val : ℤ) : ℤ) : ZMod 2) := by
      unfold q at hxy
      simp only [Prod.fst_add, Prod.snd_add, add_zero] at hxy
      exact (QZ.coe_div_two_pow_eq_iff).mp hxy
    have himp : ∀ x : ZMod 2 × ZMod 2,
        ((((x.1 + 1).val : ℤ) * (x.2.val : ℤ) : ℤ) : ZMod 2) =
          (((x.1.val : ℤ) * (x.2.val : ℤ) : ℤ) : ZMod 2) → x.2 = 0 := by decide
    exact himp x hcong

abbrev G22 := (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)

def fF : G22 →+ G22 where
  toFun v := ((v.1.1 + v.2.1, v.1.2 + v.2.1),
     (v.1.1 + v.1.2 + v.2.2, v.1.1 + v.1.2 + v.2.1 + v.2.2))
  map_zero' := by decide
  map_add' := by
    intro v w
    apply Prod.ext <;> apply Prod.ext <;> dsimp <;> ring

theorem F1_sq_iso_E1_sq :
    Isometric (orth (Block2.form (.F 1)) (Block2.form (.F 1)))
      (orth (Block2.form (.E 1)) (Block2.form (.E 1))) := by
  let qF : G22 → QZ := fun p => Block2.form (.F 1) p.1 + Block2.form (.F 1) p.2
  let qE : G22 → QZ := fun p => Block2.form (.E 1) p.1 + Block2.form (.E 1) p.2
  change Isometric qF qE
  refine ⟨AddEquiv.ofBijective fF (by decide), ?_⟩
  intro v
  change qE (fF v) = qF v
  dsimp [qE, qF, fF]
  simp only [Block2.form]
  rw [QZ.coe_div_add2 (K := 1), QZ.coe_div_add2 (K := 1)]
  rw [QZ.coe_div_two_pow_eq_iff]
  decide +revert

def eC13 : (ZMod 2 × ZMod 4) →+ (ZMod 2 × ZMod 4) where
  toFun p := (p.1 + (p.2.val : ZMod 2), 2 * (p.1.val : ZMod 4) + p.2)
  map_zero' := by decide
  map_add' := by
    intro p q
    apply Prod.ext
    · dsimp
      decide +revert
    · dsimp
      decide +revert

theorem C13_C25_iso :
    Isometric (orth (Block2.form (.C 1 3)) (Block2.form (.C 2 5)))
      (orth (Block2.form (.C 1 1)) (Block2.form (.C 2 3))) := by
  let qL : ZMod 2 × ZMod 4 → QZ :=
    fun p => Block2.form (.C 1 3) p.1 + Block2.form (.C 2 5) p.2
  let qR : ZMod 2 × ZMod 4 → QZ :=
    fun p => Block2.form (.C 1 1) p.1 + Block2.form (.C 2 3) p.2
  change Isometric qL qR
  refine ⟨AddEquiv.ofBijective eC13 (by decide), ?_⟩
  intro v
  change qR (eC13 v) = qL v
  dsimp [qR, qL, eC13]
  simp only [Block2.form]
  rw [QZ.coe_div_two_pow_shift (K := 2) (M := 3) (by norm_num) (3 * (v.1.val : ℤ) ^ 2)]
  rw [QZ.coe_div_two_pow_shift (K := 2) (M := 3) (by norm_num)
      (1 * ((v.1 + (v.2.val : ZMod 2)).val : ℤ) ^ 2)]
  rw [QZ.coe_div_add2 (K := 3), QZ.coe_div_add2 (K := 3)]
  rw [QZ.coe_div_two_pow_eq_iff]
  decide +revert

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

theorem twist_C_block (r : ℕ) (t n : ℤ) (x : ZMod (2 ^ r)) :
    (n : ℤ) • Block2.form (.C r t) x = Block2.form (.C r (n * t)) x := by
  simp only [Block2.form]
  rw [QZ.zsmul_coe_div2]
  congr 1
  push_cast
  ring

theorem twist_C1_sign (n : ℤ) (hn : Odd n) :
    (n % 4 = 1 → ∀ x : ZMod 2, Block2.form (.C 1 n) x = Block2.form (.C 1 1) x) ∧
    (n % 4 = 3 → ∀ x : ZMod 2, Block2.form (.C 1 n) x = - Block2.form (.C 1 1) x) := by
  constructor
  · intro h1 x
    simp only [Block2.form]
    rw [QZ.coe_div_two_pow_eq_iff]
    have hn1 : (n : ZMod (2 ^ (1 + 1))) = 1 := by
      rw [show 2 ^ (1 + 1) = 4 by norm_num, ← Int.cast_one (R := ZMod 4),
        ZMod.intCast_eq_intCast_iff']
      simp [h1]
    push_cast
    rw [hn1, one_mul]
  · intro h3 x
    have hn1 : (n : ZMod (2 ^ (1 + 1))) = (-1 : ℤ) := by
      rw [show 2 ^ (1 + 1) = 4 by norm_num, ZMod.intCast_eq_intCast_iff']
      simp [h3]
    have hq : Block2.form (.C 1 n) x = Block2.form (.C 1 (-1)) x := by
      simp only [Block2.form]
      rw [QZ.coe_div_two_pow_eq_iff]
      push_cast
      rw [hn1]
      norm_num
    rw [hq]
    simp only [Block2.form]
    rw [← QZ.zsmul_coe_div2 (-1) ((x.val : ℤ) ^ 2) (1 + 1)]
    rw [neg_one_zsmul]
    congr 1
    push_cast
    ring

theorem twist_E_iso (r : ℕ) (n : ℤ) (hn : Odd n) :
    Isometric (fun x : ZMod (2 ^ r) × ZMod (2 ^ r) => (n : ℤ) • Block2.form (.E r) x)
      (Block2.form (.E r)) := by
  let q0 : ZMod (2 ^ r) × ZMod (2 ^ r) → QZ := fun x => Block2.form (.E r) x
  change Isometric (fun x => (n : ℤ) • q0 x) q0
  have hnotdvd : ¬ (2 : ℤ) ∣ n := by
    obtain ⟨k, hk⟩ := hn
    intro h
    obtain ⟨m, hm⟩ := h
    omega
  obtain ⟨t, ht⟩ := exists_int_mul_sub_dvd_of_not_dvd_prime_pow (p := 2) (K := r)
    Nat.prime_two (u := n) (v := 1) hnotdvd
  have htn : (t : ZMod (2 ^ r)) * (n : ZMod (2 ^ r)) = 1 := by
    have h0 : (((t * n - 1 : ℤ)) : ZMod (2 ^ r)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ht
    have h1 : (((t * n - 1 : ℤ)) : ZMod (2 ^ r)) =
        (t : ZMod (2 ^ r)) * (n : ZMod (2 ^ r)) - 1 := by
      push_cast
      ring
    rw [h1] at h0
    exact sub_eq_zero.mp h0
  let e : (ZMod (2 ^ r) × ZMod (2 ^ r)) ≃+ (ZMod (2 ^ r) × ZMod (2 ^ r)) := {
    toFun := fun x => ((n : ZMod (2 ^ r)) * x.1, x.2)
    invFun := fun x => ((t : ZMod (2 ^ r)) * x.1, x.2)
    left_inv := by
      intro x
      apply Prod.ext
      · dsimp
        rw [← mul_assoc, htn, one_mul]
      · rfl
    right_inv := by
      intro x
      apply Prod.ext
      · dsimp
        rw [← mul_assoc, mul_comm ((n : ZMod (2 ^ r))) (t : ZMod (2 ^ r)), htn, one_mul]
      · rfl
    map_add' := by
      intro x y
      apply Prod.ext
      · dsimp
        rw [mul_add]
      · rfl
  }
  refine ⟨e, ?_⟩
  intro x
  change q0 (e x) = (n : ℤ) • q0 x
  dsimp [q0, e]
  simp only [Block2.form]
  rw [QZ.zsmul_coe_div2]
  rw [QZ.coe_div_two_pow_eq_iff]
  push_cast
  have hx1 : ((((n : ZMod (2 ^ r)) * x.1).val : ℕ) : ZMod (2 ^ r)) =
      (n : ZMod (2 ^ r)) * x.1 := ZMod.natCast_zmod_val _
  have hx2 : ((x.2.val : ℕ) : ZMod (2 ^ r)) = x.2 := ZMod.natCast_zmod_val _
  have hx0 : ((x.1.val : ℕ) : ZMod (2 ^ r)) = x.1 := ZMod.natCast_zmod_val _
  rw [hx1, hx2, hx0]
  ring

theorem tensor_O311_two :
    HasPhase (fun x : ZMod 3 => (2 : ℤ) • cyclicForm 3 1 1 x) 6 := by
  have hfun : (fun x : ZMod 3 => (2 : ℤ) • cyclicForm 3 1 1 x) = cyclicForm 3 1 2 := by
    funext x
    simp only [cyclicForm, one_mul]
    rw [QZ.zsmul_coe_div 2 ((x.val : ℤ) ^ 2) 3 1]
  rw [hfun]
  have h := hasPhase_cyclicForm_odd_p3 (p := 3) (m := 0) (u := 2)
    (by norm_num) (by decide) (by norm_num)
  have hphase : (2 * (legendreSym 3 2 : ZMod 8)) = 6 := by decide
  rw [← hphase]
  simpa using h

theorem tensor_O311_four :
    (fun x : ZMod 3 => (4 : ℤ) • cyclicForm 3 1 1 x) = cyclicForm 3 1 1 := by
  funext x
  simp only [cyclicForm, one_mul]
  rw [QZ.zsmul_coe_div 4 ((x.val : ℤ) ^ 2) 3 1]
  rw [QZ.coe_div_pow_eq_iff' (by norm_num : (3 : ℕ) ≠ 0)]
  decide +revert

end PaperA

#print axioms PaperA.F1_self_neg
#print axioms PaperA.F1_anisotropic
#print axioms PaperA.E1_has_lagrangian
#print axioms PaperA.F1_sq_iso_E1_sq
#print axioms PaperA.C13_C25_iso
#print axioms PaperA.O311_sq_iso_O312_sq
#print axioms PaperA.twist_C_block
#print axioms PaperA.twist_C1_sign
#print axioms PaperA.twist_E_iso
#print axioms PaperA.tensor_O311_two
#print axioms PaperA.tensor_O311_four
#print axioms PaperA.Isometric
#print axioms PaperA.IsLagrangian

/-! ## Added development (m5): target interface for the Witt group `W_pt(2)` -/

namespace PaperA

/-- A finite metric 2-group: a finite abelian group of power-of-two order with a
non-degenerate `QZ`-valued quadratic form. -/
structure FMG2 where
  A : Type
  addGroup : AddCommGroup A
  fintype : Fintype A
  q : A → QZ
  hq : IsFiniteMetricGroup q
  twoPow : ∃ r : ℕ, Fintype.card A = 2 ^ r

attribute [instance] FMG2.addGroup FMG2.fintype

section FMG2Helpers

variable {A : Type*} [AddCommGroup A]

lemma polar_negForm (q : A → QZ) (x y : A) :
    polar (fun x => - q x) x y = - polar q x y := by
  simp only [polar]; abel

lemma isQuadraticForm_negForm {q : A → QZ} (hq : IsQuadraticForm q) :
    IsQuadraticForm (fun x => - q x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hq.map_zero]
  · intro x
    simp [hq.map_neg]
  · intro x y z
    rw [polar_negForm, polar_negForm, polar_negForm, hq.polar_add_left]
    abel
  · intro x y z
    rw [polar_negForm, polar_negForm, polar_negForm, hq.polar_add_right]
    abel

lemma isNonDegenerate_negForm {q : A → QZ} (hq : IsNonDegenerate q) :
    IsNonDegenerate (fun x => - q x) := by
  intro x hx
  apply hq x
  intro y
  have h := hx y
  rw [polar_negForm] at h
  exact neg_eq_zero.mp h

end FMG2Helpers

namespace FMG2

/-- Orthogonal sum of two finite metric 2-groups. -/
@[reducible] def orth (f g : FMG2) : FMG2 where
  A := f.A × g.A
  addGroup := inferInstance
  fintype := inferInstance
  q := PaperA.orth f.q g.q
  hq := ⟨isQuadraticForm_orth f.hq.1 g.hq.1,
    isNonDegenerate_orth f.hq.1 g.hq.1 f.hq.2 g.hq.2⟩
  twoPow := by
    obtain ⟨r, hr⟩ := f.twoPow
    obtain ⟨s, hs⟩ := g.twoPow
    refine ⟨r + s, ?_⟩
    rw [Fintype.card_prod, hr, hs, pow_add]

/-- Negation of the quadratic form (same underlying group). -/
@[reducible] def neg (f : FMG2) : FMG2 where
  A := f.A
  addGroup := f.addGroup
  fintype := f.fintype
  q := fun x => - f.q x
  hq := ⟨isQuadraticForm_negForm f.hq.1, isNonDegenerate_negForm f.hq.2⟩
  twoPow := f.twoPow

/-- The trivial finite metric 2-group on `PUnit`. -/
@[reducible] def zero : FMG2 where
  A := PUnit
  addGroup := inferInstance
  fintype := inferInstance
  q := fun _ => 0
  hq := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [polar]
    · intro x
      simp [polar]
    · intro x y z
      simp [polar]
    · intro x y z
      simp [polar]
    · intro x hx
      exact Subsingleton.elim x 0
  twoPow := ⟨0, by simp⟩

end FMG2

/-! ### Finite-metric-group structure of the `C`-blocks -/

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

lemma Cform_eq_form (r : ℕ) (t : ℤ) : Cform r t = Block2.form (.C r t) := by
  funext x
  rfl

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

lemma isNonDegenerate_C_block (r : ℕ) (t : ℤ) (hr : 1 ≤ r) (ht : Odd t) :
    IsNonDegenerate (Cform r t) := by
  have hN0 : (2 ^ r : ℕ) ≠ 0 := pow_ne_zero r (by norm_num)
  haveI : NeZero (2 ^ r) := ⟨hN0⟩
  intro x hx
  let one : ZMod (2 ^ r) := 1
  have h1 := hx one
  rw [polar_C_block r hr t x one] at h1
  have h2r : 2 ^ r ≠ 1 := by
    have hgt : 1 < 2 ^ r := Nat.one_lt_pow (n := r) (a := 2) (by omega) (by norm_num)
    omega
  have honeval : (one.val : ℤ) = 1 := by
    dsimp [one]
    rw [ZMod.val_one'' h2r]
    norm_num
  rw [honeval] at h1
  simp only [mul_one] at h1
  have h0 : (((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ r)) : ℝ) : QZ) = 0 := QZ.coe_div_zero2' r
  rw [← h0] at h1
  have hmod : ((t * (x.val : ℤ) : ℤ) : ZMod (2 ^ r)) = 0 := by
    simpa using (QZ.coe_div_two_pow_eq_iff (K := r)).mp h1
  have hxmod : (t : ZMod (2 ^ r)) * x = 0 := by
    have h := hmod
    push_cast at h
    rwa [ZMod.natCast_zmod_val] at h
  have hunit : IsUnit (t : ZMod (2 ^ r)) := by
    have hndvd : ¬ (2 : ℤ) ∣ t := odd_iff_not_dvd_two_int.mp ht
    obtain ⟨a, ha⟩ := exists_int_mul_sub_dvd_of_not_dvd_prime_pow
      (p := 2) (K := r) Nat.prime_two (u := t) (v := 1) hndvd
    have hz : (((a * t - 1 : ℤ)) : ZMod (2 ^ r)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha
    have hcast : (((a * t - 1 : ℤ)) : ZMod (2 ^ r)) =
        (a : ZMod (2 ^ r)) * (t : ZMod (2 ^ r)) - 1 := by
      push_cast
      ring
    rw [hcast] at hz
    have hat : (a : ZMod (2 ^ r)) * (t : ZMod (2 ^ r)) = 1 := sub_eq_zero.mp hz
    exact isUnit_iff_exists_inv.mpr ⟨a, by rw [mul_comm]; exact hat⟩
  exact (IsUnit.mul_right_eq_zero hunit).mp hxmod

lemma isFiniteMetricGroup_C_block (r : ℕ) (t : ℤ) (hr : 1 ≤ r) (ht : Odd t) :
    IsFiniteMetricGroup (Block2.form (.C r t)) := by
  rw [← Cform_eq_form r t]
  exact ⟨isQuadraticForm_C_block r hr t, isNonDegenerate_C_block r t hr ht⟩

namespace FMG2

/-- The `C`-block `C_r(t)` as a finite metric 2-group. -/
@[reducible] noncomputable def C (r : ℕ) (t : ℤ) (hr : 1 ≤ r) (ht : Odd t) : FMG2 where
  A := ZMod (2 ^ r)
  addGroup := inferInstance
  fintype := inferInstance
  q := Block2.form (.C r t)
  hq := isFiniteMetricGroup_C_block r t hr ht
  twoPow := ⟨r, by rw [ZMod.card]⟩

end FMG2

/-- A metabolic finite metric 2-group: one admitting a Lagrangian subgroup. -/
def Metabolic (f : FMG2) : Prop := ∃ L : AddSubgroup f.A, IsLagrangian f.q L

end PaperA
set_option maxRecDepth 20000
namespace PaperA


/-- Generating relations for the free presentation of `W_pt(2)`. -/
noncomputable def W2Rel : Set (FMG2 →₀ ℤ) :=
  {x | (∃ f g : FMG2,
        x = Finsupp.single (FMG2.orth f g) 1 - Finsupp.single f 1 - Finsupp.single g 1)
    ∨ (∃ f g : FMG2, Isometric f.q g.q ∧ x = Finsupp.single f 1 - Finsupp.single g 1)
    ∨ (∃ f : FMG2, Metabolic f ∧ x = Finsupp.single f 1)}

noncomputable def W2Sub : AddSubgroup (FMG2 →₀ ℤ) := AddSubgroup.closure W2Rel

abbrev W2 : Type 1 := (FMG2 →₀ ℤ) ⧸ W2Sub

noncomputable instance : AddCommGroup W2 := by
  unfold W2
  infer_instance

noncomputable def W2.mk (f : FMG2) : W2 := QuotientAddGroup.mk' W2Sub (Finsupp.single f 1)

lemma W2.mk_eq_zero_iff {f : FMG2} :
    W2.mk f = 0 ↔ Finsupp.single f 1 ∈ W2Sub := by
  unfold W2.mk
  rw [QuotientAddGroup.mk'_apply]
  exact QuotientAddGroup.eq_zero_iff (N := W2Sub) (Finsupp.single f 1)

lemma W2.single_mem_of_rel {x : FMG2 →₀ ℤ} (hx : x ∈ W2Rel) : x ∈ W2Sub :=
  AddSubgroup.subset_closure hx

lemma W2.mk_sub_mk {f g : FMG2} (h : Finsupp.single f 1 - Finsupp.single g 1 ∈ W2Sub) :
    W2.mk f = W2.mk g := by
  have hzero : ((Finsupp.single f 1 - Finsupp.single g 1 : FMG2 →₀ ℤ) : W2) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr h
  have hzero' : W2.mk f - W2.mk g = 0 := by
    unfold W2.mk
    simpa [map_sub] using hzero
  exact sub_eq_zero.mp hzero'

theorem W2.mk_orth (f g : FMG2) : W2.mk (FMG2.orth f g) = W2.mk f + W2.mk g := by
  have hmem : Finsupp.single (FMG2.orth f g) 1 - Finsupp.single f 1 - Finsupp.single g 1 ∈ W2Sub :=
    W2.single_mem_of_rel (Or.inl ⟨f, g, rfl⟩)
  have hzero : ((Finsupp.single (FMG2.orth f g) 1 - Finsupp.single f 1 - Finsupp.single g 1 : FMG2 →₀ ℤ) : W2) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hmem
  have hzero' : W2.mk (FMG2.orth f g) - W2.mk f - W2.mk g = 0 := by
    unfold W2.mk
    simpa [map_sub] using hzero
  calc W2.mk (FMG2.orth f g) = (W2.mk (FMG2.orth f g) - W2.mk f - W2.mk g)
        + (W2.mk f + W2.mk g) := by abel
    _ = W2.mk f + W2.mk g := by rw [hzero']; simp

theorem W2.mk_congr {f g : FMG2} (h : Isometric f.q g.q) : W2.mk f = W2.mk g := by
  have hmem : Finsupp.single f 1 - Finsupp.single g 1 ∈ W2Sub :=
    W2.single_mem_of_rel (Or.inr (Or.inl ⟨f, g, h, rfl⟩))
  exact W2.mk_sub_mk hmem

theorem W2.mk_metabolic {f : FMG2} (hf : Metabolic f) : W2.mk f = 0 := by
  have hmem : Finsupp.single f 1 ∈ W2Sub :=
    W2.single_mem_of_rel (Or.inr (Or.inr ⟨f, hf, rfl⟩))
  exact W2.mk_eq_zero_iff.mpr hmem


/-! ### Form-theoretic lemmas for twisting and metabolicity -/

section TwistForms

variable {A : Type*} [AddCommGroup A]

lemma polar_zsmul_form (n : ℤ) (q : A → QZ) (x y : A) :
    polar (fun z => n • q z) x y = n • polar q x y := by
  simp only [polar]
  rw [zsmul_sub, zsmul_sub]

lemma isQuadraticForm_twistForm (n : ℤ) {q : A → QZ} (hq : IsQuadraticForm q) :
    IsQuadraticForm (fun x => n • q x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hq.map_zero]
  · intro x
    simp [hq.map_neg]
  · intro x y z
    rw [polar_zsmul_form, hq.polar_add_left, zsmul_add, polar_zsmul_form, polar_zsmul_form]
  · intro x y z
    rw [polar_zsmul_form, hq.polar_add_right, zsmul_add, polar_zsmul_form, polar_zsmul_form]

end TwistForms

lemma zsmul_eq_zero_of_odd_twoPow {s : ℕ} {n : ℤ} (hn : Odd n) {z : QZ}
    (hnz : n • z = 0) (h2z : (2 ^ s : ℕ) • z = 0) : z = 0 := by
  have hndvd : ¬ (2 : ℤ) ∣ n := odd_iff_not_dvd_two_int.mp hn
  obtain ⟨t, ht⟩ := exists_int_mul_sub_dvd_of_not_dvd_prime_pow
    (p := 2) (K := s) Nat.prime_two (u := n) (v := 1) hndvd
  obtain ⟨m, hm⟩ := ht
  have htn : t * n = 1 + ((2 ^ s : ℕ) : ℤ) * m := by
    have : t * n - 1 = ((2 ^ s : ℕ) : ℤ) * m := hm
    linarith
  have hzero : ((t * n : ℤ) • z) = 0 := by
    rw [mul_zsmul, hnz, zsmul_zero]
  have hzero2 : ((1 + ((2 ^ s : ℕ) : ℤ) * m : ℤ) • z) = 0 := by
    rw [← htn]
    exact hzero
  rw [add_zsmul, one_zsmul, mul_zsmul] at hzero2
  have h2z' : (((2 ^ s : ℕ) : ℤ) • z) = 0 := by
    rw [natCast_zsmul]
    exact h2z
  have h2m : (((2 ^ s : ℕ) : ℤ) • (m • z)) = 0 := by
    rw [zsmul_comm z m (((2 ^ s : ℕ) : ℤ)), h2z', zsmul_zero]
  rw [h2m, add_zero] at hzero2
  exact hzero2

lemma polar_eq_zero_of_odd_zsmul (f : FMG2) {n : ℤ} (hn : Odd n) (x y : f.A)
    (h : n • polar f.q x y = 0) : polar f.q x y = 0 := by
  obtain ⟨s, hs⟩ := f.twoPow
  have hord_y : addOrderOf y ∣ 2 ^ s := by
    have hd := addOrderOf_dvd_card (G := f.A) (x := y)
    rwa [hs] at hd
  have hord_p : addOrderOf (polar f.q x y) ∣ 2 ^ s :=
    dvd_trans (addOrderOf_polar_dvd_addOrderOf f.hq.1 x y) hord_y
  have h2 : (2 ^ s : ℕ) • polar f.q x y = 0 :=
    (addOrderOf_dvd_iff_nsmul_eq_zero).mp hord_p
  exact zsmul_eq_zero_of_odd_twoPow hn h h2

/-- Twist a finite metric 2-group by an odd integer `n`: scale the form by `n`. -/
@[reducible] noncomputable def twistF (n : ℤ) (hn : Odd n) (f : FMG2) : FMG2 where
  A := f.A
  addGroup := f.addGroup
  fintype := f.fintype
  q := fun x => n • f.q x
  hq := by
    refine ⟨isQuadraticForm_twistForm n f.hq.1, ?_⟩
    intro x hx
    apply f.hq.2 x
    intro y
    have h := hx y
    rw [polar_zsmul_form] at h
    exact polar_eq_zero_of_odd_zsmul f hn x y h
  twoPow := f.twoPow


lemma twistF_orth_isometric (n : ℤ) (hn : Odd n) (f g : FMG2) :
    Isometric (twistF n hn (FMG2.orth f g)).q
      (FMG2.orth (twistF n hn f) (twistF n hn g)).q := by
  refine ⟨AddEquiv.refl (f.A × g.A), fun x => ?_⟩
  change n • f.q x.1 + n • g.q x.2 = n • (f.q x.1 + g.q x.2)
  rw [zsmul_add]

lemma twistF_isometric (n : ℤ) (hn : Odd n) {f g : FMG2} (h : Isometric f.q g.q) :
    Isometric (twistF n hn f).q (twistF n hn g).q := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun x => ?_⟩
  change n • g.q (e x) = n • f.q x
  rw [he x]

lemma twistF_metabolic (n : ℤ) (hn : Odd n) {f : FMG2} (hf : Metabolic f) :
    Metabolic (twistF n hn f) := by
  obtain ⟨L, hL⟩ := hf
  refine ⟨L, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    change n • f.q x = 0
    rw [hL.1 x hx, zsmul_zero]
  · intro x hx y hy
    change polar (fun z => n • f.q z) x y = 0
    rw [polar_zsmul_form, hL.2.1 x hx y hy, zsmul_zero]
  · intro x hx
    apply hL.2.2 x
    intro y hy
    have h := hx y hy
    change polar (fun z => n • f.q z) x y = 0 at h
    rw [polar_zsmul_form] at h
    exact polar_eq_zero_of_odd_zsmul f hn x y h

lemma metabolic_zero : Metabolic FMG2.zero := by
  refine ⟨⊤, ?_, ?_, ?_⟩
  · intro x hx
    rfl
  · intro x hx y hy
    simp [FMG2.zero, polar]
  · intro x hx
    exact AddSubgroup.mem_top x

lemma metabolic_orth_self_neg (f : FMG2) :
    Metabolic (FMG2.orth f (FMG2.neg f)) := by
  let L : AddSubgroup (f.A × f.A) :=
    { carrier := {p | p.1 = p.2}
      zero_mem' := rfl
      add_mem' := by
        intro a b ha hb
        change a.1 + b.1 = a.2 + b.2
        rw [ha, hb]
      neg_mem' := by
        intro a ha
        change -a.1 = -a.2
        rw [ha] }
  refine ⟨L, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x.1 = x.2 := hx
    change f.q x.1 + (- f.q x.2) = 0
    rw [hx']
    simp
  · intro x hx y hy
    have hx' : x.1 = x.2 := hx
    have hy' : y.1 = y.2 := hy
    have hp : polar (FMG2.orth f (FMG2.neg f)).q x y
        = polar f.q x.1 y.1 - polar f.q x.2 y.2 := by
      change polar (PaperA.orth f.q (fun z => - f.q z)) x y = _
      rw [polar_orth, polar_negForm]
      abel
    rw [hp, hx', hy']
    simp
  · intro x hx
    change x.1 = x.2
    apply sub_eq_zero.mp
    apply f.hq.2
    intro b
    have hy : (b, b) ∈ L := rfl
    have h := hx (b, b) hy
    have hp : polar (FMG2.orth f (FMG2.neg f)).q x (b, b)
        = polar f.q x.1 b - polar f.q x.2 b := by
      change polar (PaperA.orth f.q (fun z => - f.q z)) x (b, b) = _
      rw [polar_orth, polar_negForm]
      simp only [Prod.fst, Prod.snd]
      abel
    rw [hp] at h
    -- h : polar f x.1 b - polar f x.2 b = 0
    have hpadd : polar f.q (x.1 - x.2) b = polar f.q x.1 b - polar f.q x.2 b := by
      rw [sub_eq_add_neg, f.hq.1.polar_add_left, f.hq.1.polar_neg_left, sub_eq_add_neg]
    rw [hpadd]
    exact h

lemma W2.mk_neg (f : FMG2) : W2.mk (FMG2.neg f) = - W2.mk f := by
  have hm := W2.mk_metabolic (metabolic_orth_self_neg f)
  rw [W2.mk_orth] at hm
  exact eq_neg_of_add_eq_zero_right hm

lemma W2.mk_zero : W2.mk FMG2.zero = 0 := W2.mk_metabolic metabolic_zero


/-! ### The Adams twist endomorphism `psi` -/

noncomputable def psiLift (n : ℤ) (hn : Odd n) : (FMG2 →₀ ℤ) →+ W2 :=
  Finsupp.liftAddHom (fun f : FMG2 => zmultiplesHom W2 (W2.mk (twistF n hn f)))

lemma psiLift_single (n : ℤ) (hn : Odd n) (f : FMG2) :
    psiLift n hn (Finsupp.single f 1) = W2.mk (twistF n hn f) := by
  unfold psiLift
  rw [Finsupp.liftAddHom_apply_single]
  simp [zmultiplesHom]

lemma psiLift_ker (n : ℤ) (hn : Odd n) : W2Sub ≤ (psiLift n hn).ker := by
  change AddSubgroup.closure W2Rel ≤ (psiLift n hn).ker
  rw [AddSubgroup.closure_le]
  intro x hx
  change psiLift n hn x = 0
  rcases hx with ⟨f, g, rfl⟩ | ⟨f, g, hfg, rfl⟩ | ⟨f, hf, rfl⟩
  · rw [map_sub, map_sub, psiLift_single, psiLift_single, psiLift_single]
    have h1 : W2.mk (twistF n hn (FMG2.orth f g)) =
        W2.mk (FMG2.orth (twistF n hn f) (twistF n hn g)) :=
      W2.mk_congr (twistF_orth_isometric n hn f g)
    rw [h1, W2.mk_orth]
    abel
  · rw [map_sub, psiLift_single, psiLift_single]
    rw [W2.mk_congr (twistF_isometric n hn hfg), sub_self]
  · rw [psiLift_single]
    exact W2.mk_metabolic (twistF_metabolic n hn hf)

noncomputable def psi (n : ℤ) (hn : Odd n) : W2 →+ W2 :=
  QuotientAddGroup.lift W2Sub (psiLift n hn) (psiLift_ker n hn)

lemma psi_mk (n : ℤ) (hn : Odd n) (f : FMG2) :
    psi n hn (W2.mk f) = W2.mk (twistF n hn f) := by
  unfold psi W2.mk
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk]
  exact psiLift_single n hn f


/-! ### Finite products and `FMG2.pi` -/

section PiFMG

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

lemma polar_of_isometric (e : A ≃+ B) {q : A → QZ} {q' : B → QZ}
    (h : ∀ x, q' (e x) = q x) (x y : A) :
    polar q' (e x) (e y) = polar q x y := by
  simp only [polar, ← map_add, h]

lemma isQuadraticForm_of_isometric (e : A ≃+ B) {q : A → QZ} {q' : B → QZ}
    (h : ∀ x, q' (e x) = q x) (hq : IsQuadraticForm q) : IsQuadraticForm q' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 := h 0
    have he0 : e 0 = 0 := map_zero e
    rw [he0] at h0
    rw [h0, hq.map_zero]
  · intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← map_neg, h, h, hq.map_neg]
  · intro y1 y2 y3
    obtain ⟨x1, rfl⟩ := e.surjective y1
    obtain ⟨x2, rfl⟩ := e.surjective y2
    obtain ⟨x3, rfl⟩ := e.surjective y3
    rw [← map_add, polar_of_isometric e h, polar_of_isometric e h, polar_of_isometric e h,
      hq.polar_add_left]
  · intro y1 y2 y3
    obtain ⟨x1, rfl⟩ := e.surjective y1
    obtain ⟨x2, rfl⟩ := e.surjective y2
    obtain ⟨x3, rfl⟩ := e.surjective y3
    rw [← map_add, polar_of_isometric e h, polar_of_isometric e h, polar_of_isometric e h,
      hq.polar_add_right]

lemma isNonDegenerate_of_isometric (e : A ≃+ B) {q : A → QZ} {q' : B → QZ}
    (h : ∀ x, q' (e x) = q x) (hq : IsNonDegenerate q) : IsNonDegenerate q' := by
  intro y hy
  obtain ⟨x, rfl⟩ := e.surjective y
  have hx : x = 0 := by
    apply hq x
    intro z
    have hz := hy (e z)
    rwa [polar_of_isometric e h] at hz
  rw [hx, map_zero]

lemma isFiniteMetricGroup_of_isometric (e : A ≃+ B) {q : A → QZ} {q' : B → QZ}
    (h : ∀ x, q' (e x) = q x) (hq : IsFiniteMetricGroup q) : IsFiniteMetricGroup q' :=
  ⟨isQuadraticForm_of_isometric e h hq.1, isNonDegenerate_of_isometric e h hq.2⟩

end PiFMG


/-- Form-level isometry used to build `FMG2.pi`. -/
lemma isometric_finOrth_succ {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, AddCommGroup (α i)]
    [∀ i, Fintype (α i)] (f : ∀ i, α i → QZ) :
    Isometric (finOrth f) (PaperA.orth (f 0) (finOrth (fun i : Fin n => f i.succ))) := by
  refine ⟨(addEquivPiFinSucc (α := α)).symm, ?_⟩
  intro x
  change (f 0) (x 0) + (finOrth (fun i : Fin n => f i.succ)) (fun i => x i.succ)
      = ∑ i : Fin (n + 1), f i (x i)
  rw [Fin.sum_univ_succ]
  simp [finOrth]

/-- The orthogonal sum of a finite family of finite metric 2-groups. -/
@[reducible] noncomputable def FMG2.pi {n : ℕ} (f : Fin n → FMG2) : FMG2 where
  A := ∀ i : Fin n, (f i).A
  addGroup := inferInstance
  fintype := inferInstance
  q := finOrth (fun i (x : (f i).A) => (f i).q x)
  hq := by
    induction n with
    | zero =>
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · simp [finOrth]
        · intro x
          simp [finOrth]
        · intro x y z
          simp [finOrth, polar]
        · intro x y z
          simp [finOrth, polar]
        · intro x hx
          funext i
          exact i.elim0
    | succ n ih =>
        have h0 := (f 0).hq
        have htail : IsFiniteMetricGroup
            (finOrth (fun (i : Fin n) (x : (f i.succ).A) => (f i.succ).q x)) :=
          ih (fun i : Fin n => f i.succ)
        have horth : IsFiniteMetricGroup
            (PaperA.orth (f 0).q (finOrth (fun (i : Fin n) (x : (f i.succ).A) => (f i.succ).q x))) :=
          ⟨isQuadraticForm_orth h0.1 htail.1,
            isNonDegenerate_orth h0.1 htail.1 h0.2 htail.2⟩
        have hiso := isometric_finOrth_succ (fun (i : Fin (n + 1)) (x : (f i).A) => (f i).q x)
        obtain ⟨e, he⟩ := hiso
        exact isFiniteMetricGroup_of_isometric e.symm
          (fun y => by
            have h := he (e.symm y)
            rw [e.apply_symm_apply] at h
            exact h.symm)
          horth
  twoPow := by
    classical
    choose r hr using fun i : Fin n => (f i).twoPow
    refine ⟨∑ i : Fin n, r i, ?_⟩
    rw [Fintype.card_pi]
    calc ∏ i : Fin n, Fintype.card (f i).A = ∏ i : Fin n, 2 ^ r i := by
          apply Finset.prod_congr rfl; intro i _; exact hr i
      _ = 2 ^ (∑ i : Fin n, r i) := by
          rw [Finset.prod_pow_eq_pow_sum]

lemma W2.mk_pi {n : ℕ} (f : Fin n → FMG2) :
    W2.mk (FMG2.pi f) = ∑ i : Fin n, W2.mk (f i) := by
  induction n with
  | zero =>
      have hiso : Isometric (FMG2.pi f).q FMG2.zero.q := by
        let e : (∀ i : Fin 0, (f i).A) ≃+ PUnit :=
          { toFun := fun _ => PUnit.unit
            invFun := fun _ => fun i => i.elim0
            left_inv := fun x => funext fun i => i.elim0
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl }
        refine ⟨e, fun x => ?_⟩
        change (0 : QZ) = (FMG2.pi f).q x
        simp [FMG2.pi, finOrth]
      rw [W2.mk_congr hiso, W2.mk_zero, Fin.sum_univ_zero]
  | succ n ih =>
      have hiso : Isometric (FMG2.pi f).q
          (FMG2.orth (f 0) (FMG2.pi (fun i : Fin n => f i.succ))).q := by
        exact isometric_finOrth_succ (fun (i : Fin (n + 1)) (x : (f i).A) => (f i).q x)
      rw [W2.mk_congr hiso, W2.mk_orth, ih (fun i : Fin n => f i.succ), Fin.sum_univ_succ]


/-! ### Sum lemmas for `QZ`-valued forms on finite products -/

lemma QZ.sum_coe_div_two_pow {ι : Type*} (s : Finset ι) (f : ι → ℤ) (K : ℕ) :
    ∑ i ∈ s, ((((f i : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ)
      = (((((∑ i ∈ s, f i : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih, QZ.coe_div_add2', Finset.sum_insert ha]

lemma polar_finOrth {n : ℕ} {α : Fin n → Type*} [∀ i, AddCommGroup (α i)]
    [∀ i, Fintype (α i)] (f : ∀ i, α i → QZ) (x y : ∀ i, α i) :
    polar (finOrth f) x y = ∑ i, polar (f i) (x i) (y i) := by
  unfold polar finOrth
  simp only [Pi.add_apply]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]

lemma zmod2_val_sq (z : ZMod 2) : (z.val : ℤ) ^ 2 = (z.val : ℤ) := by
  revert z
  decide


/-! ### Lagrangian certificate (a): the 8-fold sum of `C_1(1)` -/

@[reducible] noncomputable def uBlock : FMG2 := FMG2.C 1 1 (by norm_num) (by decide)

@[reducible] noncomputable def famA : Fin 8 → FMG2 := fun _ => uBlock

noncomputable def qAfun : (Fin 8 → ZMod 2) → QZ :=
  finOrth (fun (_ : Fin 8) => Cform 1 1)

def numQA (x : Fin 8 → ZMod 2) : ℤ := ∑ i : Fin 8, ((x i).val : ℤ)
def numBA (x y : Fin 8 → ZMod 2) : ℤ :=
  ∑ i : Fin 8, ((x i).val : ℤ) * ((y i).val : ℤ)

lemma qAfun_formula (x : Fin 8 → ZMod 2) :
    qAfun x = ((((numQA x : ℝ) / (4 : ℝ)) : ℝ) : QZ) := by
  unfold qAfun finOrth
  have hterm : ∀ i : Fin 8, Cform 1 1 (x i) =
      ((((((x i).val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ 2)) : QZ) := by
    intro i
    simp [Cform]
  calc ∑ i : Fin 8, Cform 1 1 (x i)
      = ∑ i : Fin 8, ((((((x i).val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ 2)) : QZ) := by
        apply Finset.sum_congr rfl
        intro i _
        exact hterm i
    _ = ((((∑ i : Fin 8, (((x i).val : ℤ) ^ 2) : ℤ) : ℝ) / ((2 : ℝ) ^ 2)) : QZ) := by
        rw [QZ.sum_coe_div_two_pow (Finset.univ)
          (fun i : Fin 8 => ((x i).val : ℤ) ^ 2) 2]
    _ = ((((numQA x : ℝ) / (4 : ℝ)) : ℝ) : QZ) := by
        have hsq : (∑ i : Fin 8, (((x i).val : ℤ) ^ 2) : ℤ) = numQA x := by
          unfold numQA
          apply Finset.sum_congr rfl
          intro i _
          exact zmod2_val_sq (x i)
        rw [hsq]
        norm_num

lemma polarAfun_formula (x y : Fin 8 → ZMod 2) :
    polar qAfun x y = ((((numBA x y : ℝ) / (2 : ℝ)) : ℝ) : QZ) := by
  unfold qAfun
  rw [polar_finOrth]
  have hterm : ∀ i : Fin 8, polar (Cform 1 1) (x i) (y i) =
      ((((((x i).val : ℤ) * ((y i).val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ 1)) : QZ) := by
    intro i
    have h := polar_C_block 1 (by norm_num) 1 (x i) (y i)
    simpa using h
  calc ∑ i : Fin 8, polar (Cform 1 1) (x i) (y i)
      = ∑ i : Fin 8, ((((((x i).val : ℤ) * ((y i).val : ℤ) : ℤ) : ℝ) /
          ((2 : ℝ) ^ 1)) : QZ) := by
        apply Finset.sum_congr rfl
        intro i _
        exact hterm i
    _ = ((((numBA x y : ℝ) / (2 : ℝ)) : ℝ) : QZ) := by
        rw [QZ.sum_coe_div_two_pow (Finset.univ)
          (fun i : Fin 8 => ((x i).val : ℤ) * ((y i).val : ℤ)) 1]
        unfold numBA
        norm_num

lemma piA_q_eq : (FMG2.pi famA).q = qAfun := by
  funext x
  change (∑ i : Fin 8, (famA i).q (x i)) = ∑ i : Fin 8, Cform 1 1 (x i)
  apply Finset.sum_congr rfl
  intro i _
  exact (congrFun (Cform_eq_form 1 1).symm (x i))

@[reducible] noncomputable def PA : FMG2 where
  A := Fin 8 → ZMod 2
  addGroup := inferInstance
  fintype := inferInstance
  q := qAfun
  hq := by
    have hpi : IsFiniteMetricGroup (FMG2.pi famA).q := (FMG2.pi famA).hq
    rwa [piA_q_eq] at hpi
  twoPow := ⟨8, by simp⟩

lemma isometric_PA_pi : Isometric PA.q (FMG2.pi famA).q := by
  refine ⟨AddEquiv.refl (Fin 8 → ZMod 2), fun x => ?_⟩
  change (FMG2.pi famA).q x = qAfun x
  exact congrFun piA_q_eq x


/-! ### Certificate (a): explicit homomorphism and finite checks -/

def genA : Fin 4 → (Fin 8 → ZMod 2)
  | 0 => ![1, 1, 1, 1, 0, 0, 0, 0]
  | 1 => ![1, 1, 0, 0, 1, 1, 0, 0]
  | 2 => ![1, 0, 1, 0, 1, 0, 1, 0]
  | 3 => ![1, 1, 1, 1, 1, 1, 1, 1]

def phiA : (Fin 4 → ZMod 2) →+ (Fin 8 → ZMod 2) where
  toFun c := fun j => ∑ i : Fin 4, c i * genA i j
  map_zero' := by
    funext j
    simp
  map_add' := by
    intro c d
    funext j
    simp [add_mul, Finset.sum_add_distrib]

lemma qAfun_eq_zero_iff (x : Fin 8 → ZMod 2) :
    qAfun x = 0 ↔ (numQA x : ZMod 4) = 0 := by
  rw [qAfun_formula]
  have h0 : (((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ 2)) : ℝ) : QZ) = 0 := QZ.coe_div_zero2' 2
  have h4 : ((((numQA x : ℝ) / (4 : ℝ)) : ℝ) : QZ) =
      ((((numQA x : ℝ) / ((2 : ℝ) ^ 2)) : ℝ) : QZ) := by norm_num
  rw [h4, ← h0, QZ.coe_div_two_pow_eq_iff]
  norm_num

lemma polarAfun_eq_zero_iff (x y : Fin 8 → ZMod 2) :
    polar qAfun x y = 0 ↔ (numBA x y : ZMod 2) = 0 := by
  rw [polarAfun_formula]
  have h0 : (((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ 1)) : ℝ) : QZ) = 0 := QZ.coe_div_zero2' 1
  have h2 : ((((numBA x y : ℝ) / (2 : ℝ)) : ℝ) : QZ) =
      ((((numBA x y : ℝ) / ((2 : ℝ) ^ 1)) : ℝ) : QZ) := by norm_num
  rw [h2, ← h0, QZ.coe_div_two_pow_eq_iff]
  norm_num

lemma qAfun_phiA_zero (c : Fin 4 → ZMod 2) : qAfun (phiA c) = 0 := by
  rw [qAfun_eq_zero_iff]
  revert c
  decide

lemma polarAfun_phiA_zero (c d : Fin 4 → ZMod 2) :
    polar qAfun (phiA c) (phiA d) = 0 := by
  rw [polarAfun_eq_zero_iff]
  revert c d
  decide

lemma maximalityA_check :
    ∀ x : Fin 8 → ZMod 2,
      (∀ c : Fin 4 → ZMod 2, (numBA x (phiA c) : ZMod 2) = 0) →
        ∃ c : Fin 4 → ZMod 2, ∀ j : Fin 8, phiA c j = x j := by
  set_option maxRecDepth 20000 in
  decide


lemma isLagrangian_A : IsLagrangian qAfun phiA.range := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [AddMonoidHom.mem_range] at hx
    obtain ⟨c, rfl⟩ := hx
    exact qAfun_phiA_zero c
  · intro x hx y hy
    rw [AddMonoidHom.mem_range] at hx hy
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    exact polarAfun_phiA_zero c d
  · intro x hx
    rw [AddMonoidHom.mem_range]
    have hcond : ∀ c : Fin 4 → ZMod 2, (numBA x (phiA c) : ZMod 2) = 0 := by
      intro c
      have hmem : phiA c ∈ phiA.range := AddMonoidHom.mem_range.mpr ⟨c, rfl⟩
      have h := hx (phiA c) hmem
      rwa [polarAfun_eq_zero_iff] at h
    obtain ⟨c, hc⟩ := maximalityA_check x hcond
    exact ⟨c, funext hc⟩

lemma metabolic_PA : Metabolic PA := by
  refine ⟨phiA.range, ?_⟩
  exact isLagrangian_A

lemma W2.eight_u : (8 : ℕ) • W2.mk uBlock = 0 := by
  have hPA : W2.mk PA = 0 := W2.mk_metabolic metabolic_PA
  have h1 : W2.mk PA = (8 : ℕ) • W2.mk uBlock := by
    rw [W2.mk_congr isometric_PA_pi]
    rw [W2.mk_pi famA]
    simp [famA, uBlock]
  rw [← h1, hPA]


/-! ### Lagrangian certificate (c): `C_2(3) + C_2(-1)^3` -/

lemma Cform_neg_t (r : ℕ) (t : ℤ) (x : ZMod (2 ^ r)) :
    Cform r (-t) x = - Cform r t x := by
  have h : Cform r (-t) x = (-1 : ℤ) • Cform r t x := by
    simp only [Cform]
    rw [QZ.zsmul_coe_div2]
    congr 1
    push_cast
    ring
  rw [h, neg_one_zsmul]

@[reducible] noncomputable def bC23 : FMG2 := FMG2.C 2 3 (by norm_num) (by decide)
@[reducible] noncomputable def bC2m1 : FMG2 := FMG2.C 2 (-1) (by norm_num) (by decide)

def tC : Fin 4 → ℤ
  | 0 => 3
  | 1 => -1
  | 2 => -1
  | 3 => -1

@[reducible] noncomputable def famC (i : Fin 4) : FMG2 :=
  FMG2.C 2 (tC i) (by norm_num) (by
    fin_cases i <;> simp [tC] <;> decide)

noncomputable def qCfun : (Fin 4 → ZMod 4) → QZ :=
  finOrth (fun i : Fin 4 => Cform 2 (tC i))

def numQC (x : Fin 4 → ZMod 4) : ℤ :=
  ∑ i : Fin 4, tC i * ((x i).val : ℤ) ^ 2
def numBC (x y : Fin 4 → ZMod 4) : ℤ :=
  ∑ i : Fin 4, tC i * ((x i).val : ℤ) * ((y i).val : ℤ)

lemma qCfun_formula (x : Fin 4 → ZMod 4) :
    qCfun x = ((((numQC x : ℝ) / (8 : ℝ)) : ℝ) : QZ) := by
  unfold qCfun finOrth
  have hterm : ∀ i : Fin 4, Cform 2 (tC i) (x i) =
      (((((tC i * ((x i).val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ 3)) : QZ)) := by
    intro i
    simp [Cform]
  calc ∑ i : Fin 4, Cform 2 (tC i) (x i)
      = ∑ i : Fin 4, (((((tC i * ((x i).val : ℤ) ^ 2 : ℤ) : ℝ) /
          ((2 : ℝ) ^ 3)) : QZ)) := by
        apply Finset.sum_congr rfl
        intro i _
        exact hterm i
    _ = ((((∑ i : Fin 4, tC i * ((x i).val : ℤ) ^ 2 : ℤ) : ℝ) /
          ((2 : ℝ) ^ 3)) : QZ) := by
        rw [QZ.sum_coe_div_two_pow (Finset.univ)
          (fun i : Fin 4 => tC i * ((x i).val : ℤ) ^ 2) 3]
    _ = ((((numQC x : ℝ) / (8 : ℝ)) : ℝ) : QZ) := by
        unfold numQC
        norm_num

lemma polarCfun_formula (x y : Fin 4 → ZMod 4) :
    polar qCfun x y = ((((numBC x y : ℝ) / (4 : ℝ)) : ℝ) : QZ) := by
  unfold qCfun
  rw [polar_finOrth]
  have hterm : ∀ i : Fin 4, polar (Cform 2 (tC i)) (x i) (y i) =
      (((((tC i * ((x i).val : ℤ) * ((y i).val : ℤ) : ℤ) : ℝ) /
          ((2 : ℝ) ^ 2)) : QZ)) := by
    intro i
    have h := polar_C_block 2 (by norm_num) (tC i) (x i) (y i)
    simpa using h
  calc ∑ i : Fin 4, polar (Cform 2 (tC i)) (x i) (y i)
      = ∑ i : Fin 4, (((((tC i * ((x i).val : ℤ) * ((y i).val : ℤ) : ℤ) : ℝ) /
          ((2 : ℝ) ^ 2)) : QZ)) := by
        apply Finset.sum_congr rfl
        intro i _
        exact hterm i
    _ = ((((numBC x y : ℝ) / (4 : ℝ)) : ℝ) : QZ) := by
        rw [QZ.sum_coe_div_two_pow (Finset.univ)
          (fun i : Fin 4 => tC i * ((x i).val : ℤ) * ((y i).val : ℤ)) 2]
        unfold numBC
        norm_num

lemma piC_q_eq : (FMG2.pi famC).q = qCfun := by
  funext x
  change (∑ i : Fin 4, (famC i).q (x i)) = ∑ i : Fin 4, Cform 2 (tC i) (x i)
  apply Finset.sum_congr rfl
  intro i _
  fin_cases i <;> simp [famC, tC, Cform_eq_form]

@[reducible] noncomputable def PC : FMG2 where
  A := Fin 4 → ZMod 4
  addGroup := inferInstance
  fintype := inferInstance
  q := qCfun
  hq := by
    have hpi : IsFiniteMetricGroup (FMG2.pi famC).q := (FMG2.pi famC).hq
    rwa [piC_q_eq] at hpi
  twoPow := ⟨8, by simp [Fintype.card_fun, ZMod.card]⟩

lemma isometric_PC_pi : Isometric PC.q (FMG2.pi famC).q := by
  refine ⟨AddEquiv.refl (Fin 4 → ZMod 4), fun x => ?_⟩
  change (FMG2.pi famC).q x = qCfun x
  exact congrFun piC_q_eq x

lemma qCfun_eq_zero_iff (x : Fin 4 → ZMod 4) :
    qCfun x = 0 ↔ (numQC x : ZMod 8) = 0 := by
  rw [qCfun_formula]
  have h0 : (((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ 3)) : ℝ) : QZ) = 0 := QZ.coe_div_zero2' 3
  have h8 : ((((numQC x : ℝ) / (8 : ℝ)) : ℝ) : QZ) =
      ((((numQC x : ℝ) / ((2 : ℝ) ^ 3)) : ℝ) : QZ) := by norm_num
  rw [h8, ← h0, QZ.coe_div_two_pow_eq_iff]
  norm_num

lemma polarCfun_eq_zero_iff (x y : Fin 4 → ZMod 4) :
    polar qCfun x y = 0 ↔ (numBC x y : ZMod 4) = 0 := by
  rw [polarCfun_formula]
  have h0 : (((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ 2)) : ℝ) : QZ) = 0 := QZ.coe_div_zero2' 2
  have h4 : ((((numBC x y : ℝ) / (4 : ℝ)) : ℝ) : QZ) =
      ((((numBC x y : ℝ) / ((2 : ℝ) ^ 2)) : ℝ) : QZ) := by norm_num
  rw [h4, ← h0, QZ.coe_div_two_pow_eq_iff]
  norm_num

def aC : Fin 4 → ZMod 4 := ![1, 1, 1, 3]
def bCv : Fin 4 → ZMod 4 := ![0, 0, 2, 2]
def cCv : Fin 4 → ZMod 4 := ![0, 2, 0, 2]

def phiCfun (p : ZMod 4 × ZMod 2 × ZMod 2) (j : Fin 4) : ZMod 4 :=
  (p.1.val : ZMod 4) * aC j + (p.2.1.val : ZMod 4) * bCv j + (p.2.2.val : ZMod 4) * cCv j

lemma phiCfun_add (p q : ZMod 4 × ZMod 2 × ZMod 2) :
    phiCfun (p + q) = phiCfun p + phiCfun q := by
  funext j
  fin_cases j <;> revert p q <;> decide

def phiC : (ZMod 4 × ZMod 2 × ZMod 2) →+ (Fin 4 → ZMod 4) where
  toFun := phiCfun
  map_zero' := by
    funext j
    fin_cases j <;> decide
  map_add' := phiCfun_add

lemma qCfun_phiC_zero (p : ZMod 4 × ZMod 2 × ZMod 2) : qCfun (phiC p) = 0 := by
  rw [qCfun_eq_zero_iff]
  revert p
  decide

lemma polarCfun_phiC_zero (p q : ZMod 4 × ZMod 2 × ZMod 2) :
    polar qCfun (phiC p) (phiC q) = 0 := by
  rw [polarCfun_eq_zero_iff]
  revert p q
  decide

lemma maximalityC_check :
    ∀ x : Fin 4 → ZMod 4,
      (∀ p : ZMod 4 × ZMod 2 × ZMod 2, (numBC x (phiC p) : ZMod 4) = 0) →
        ∃ p : ZMod 4 × ZMod 2 × ZMod 2, ∀ j : Fin 4, phiC p j = x j := by
  set_option maxRecDepth 20000 in
  decide


lemma isLagrangian_C : IsLagrangian qCfun phiC.range := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [AddMonoidHom.mem_range] at hx
    obtain ⟨p, rfl⟩ := hx
    exact qCfun_phiC_zero p
  · intro x hx y hy
    rw [AddMonoidHom.mem_range] at hx hy
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact polarCfun_phiC_zero p q
  · intro x hx
    rw [AddMonoidHom.mem_range]
    have hcond : ∀ p : ZMod 4 × ZMod 2 × ZMod 2, (numBC x (phiC p) : ZMod 4) = 0 := by
      intro p
      have hmem : phiC p ∈ phiC.range := AddMonoidHom.mem_range.mpr ⟨p, rfl⟩
      have h := hx (phiC p) hmem
      rwa [polarCfun_eq_zero_iff] at h
    obtain ⟨p, hp⟩ := maximalityC_check x hcond
    exact ⟨p, funext hp⟩

lemma metabolic_PC : Metabolic PC := by
  refine ⟨phiC.range, ?_⟩
  exact isLagrangian_C

@[reducible] noncomputable def vBlock : FMG2 := FMG2.C 2 1 (by norm_num) (by decide)

lemma isometric_bC2m1_neg_v : Isometric bC2m1.q (FMG2.neg vBlock).q := by
  refine ⟨AddEquiv.refl (ZMod 4), fun x => ?_⟩
  change - Block2.form (.C 2 1) x = Block2.form (.C 2 (-1)) x
  have h := Cform_neg_t 2 1 x
  rw [Cform_eq_form 2 1, Cform_eq_form 2 (-1)] at h
  exact h.symm

lemma W2.mk_bC2m1 : W2.mk bC2m1 = - W2.mk vBlock := by
  rw [W2.mk_congr isometric_bC2m1_neg_v, W2.mk_neg]

lemma W2.mk_bC23_eq_three : W2.mk bC23 = (3 : ℕ) • W2.mk vBlock := by
  have h0 : W2.mk PC = 0 := W2.mk_metabolic metabolic_PC
  rw [W2.mk_congr isometric_PC_pi, W2.mk_pi] at h0
  rw [Fin.sum_univ_four] at h0
  change W2.mk bC23 + W2.mk bC2m1 + W2.mk bC2m1 + W2.mk bC2m1 = 0 at h0
  rw [W2.mk_bC2m1] at h0
  have hlin : W2.mk bC23 = W2.mk vBlock + (W2.mk vBlock + W2.mk vBlock) := by
    calc W2.mk bC23
        = (W2.mk bC23 + (-W2.mk vBlock) + (-W2.mk vBlock) + (-W2.mk vBlock))
            + (W2.mk vBlock + W2.mk vBlock + W2.mk vBlock) := by abel
      _ = W2.mk vBlock + W2.mk vBlock + W2.mk vBlock := by rw [h0]; simp
      _ = W2.mk vBlock + (W2.mk vBlock + W2.mk vBlock) := by abel
  rw [three_nsmul]
  exact hlin


/-! ### Lagrangian certificate (b): `C_2(1)^2 + C_1(3)^2` -/

abbrev Btype := (ZMod 4 × ZMod 4) × (ZMod 2 × ZMod 2)

@[reducible] noncomputable def bC13 : FMG2 := FMG2.C 1 3 (by norm_num) (by decide)

@[reducible] noncomputable def PBorth : FMG2 :=
  FMG2.orth (FMG2.orth vBlock vBlock) (FMG2.orth bC13 bC13)

noncomputable def qBfun (x : Btype) : QZ :=
  (Cform 2 1 x.1.1 + Cform 2 1 x.1.2) + (Cform 1 3 x.2.1 + Cform 1 3 x.2.2)

def numQB (x : Btype) : ℤ :=
  ((x.1.1.val : ℤ) ^ 2 + (x.1.2.val : ℤ) ^ 2) +
    6 * (((x.2.1.val : ℤ) ^ 2) + ((x.2.2.val : ℤ) ^ 2))
def numBB (x y : Btype) : ℤ :=
  (((x.1.1.val : ℤ) * (y.1.1.val : ℤ)) + ((x.1.2.val : ℤ) * (y.1.2.val : ℤ))) +
    6 * (((x.2.1.val : ℤ) * (y.2.1.val : ℤ)) + ((x.2.2.val : ℤ) * (y.2.2.val : ℤ)))

lemma Cform2_eq_denom8 (t : ℤ) (z : ZMod 4) :
    Cform 2 t z = (((((t * (z.val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ 3)) : QZ)) := by
  simp [Cform]

lemma Cform1_eq_denom8 (t : ℤ) (z : ZMod 2) :
    Cform 1 t z = (((((2 * t * (z.val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ 3)) : QZ)) := by
  have h := QZ.coe_div_two_pow_shift (K := 2) (M := 3) (by norm_num) (t * (z.val : ℤ) ^ 2)
  have h' : Cform 1 t z = ((((t * (z.val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ 2)) : QZ) := by
    simp [Cform]
  rw [h']
  have h2 : (((((2 ^ (3 - 2) : ℕ) : ℤ) * (t * (z.val : ℤ) ^ 2) : ℤ) : ℝ) /
      ((2 : ℝ) ^ 3)) = ((((2 * t * (z.val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ 3))) := by
    norm_num
    ring
  rw [← h2]
  exact h

lemma qBfun_formula (x : Btype) :
    qBfun x = ((((numQB x : ℝ) / (8 : ℝ)) : ℝ) : QZ) := by
  unfold qBfun
  rw [Cform2_eq_denom8 1 x.1.1, Cform2_eq_denom8 1 x.1.2,
    Cform1_eq_denom8 3 x.2.1, Cform1_eq_denom8 3 x.2.2]
  rw [QZ.coe_div_add2' (K := 3), QZ.coe_div_add2' (K := 3), QZ.coe_div_add2' (K := 3)]
  unfold numQB
  congr 1
  push_cast
  ring

lemma polarCform1_eq_denom4 (t : ℤ) (z w : ZMod 2) :
    polar (Cform 1 t) z w = ((((2 * t * (z.val : ℤ) * (w.val : ℤ) : ℤ) : ℝ) /
      ((2 : ℝ) ^ 2)) : QZ) := by
  have h := polar_C_block 1 (by norm_num) t z w
  rw [h]
  have hs := QZ.coe_div_two_pow_shift (K := 1) (M := 2) (by norm_num)
    (t * (z.val : ℤ) * (w.val : ℤ))
  rw [hs]
  congr 1
  norm_num
  ring

lemma polarBfun_formula (x y : Btype) :
    polar qBfun x y = ((((numBB x y : ℝ) / (4 : ℝ)) : ℝ) : QZ) := by
  change polar (PaperA.orth (PaperA.orth (Cform 2 1) (Cform 2 1))
    (PaperA.orth (Cform 1 3) (Cform 1 3))) x y = _
  rw [polar_orth, polar_orth, polar_orth]
  have h11 := polar_C_block 2 (by norm_num) 1 x.1.1 y.1.1
  have h12 := polar_C_block 2 (by norm_num) 1 x.1.2 y.1.2
  have h21 := polarCform1_eq_denom4 3 x.2.1 y.2.1
  have h22 := polarCform1_eq_denom4 3 x.2.2 y.2.2
  simp only [one_mul] at h11 h12
  rw [h11, h12, h21, h22]
  rw [QZ.coe_div_add2' (K := 2), QZ.coe_div_add2' (K := 2), QZ.coe_div_add2' (K := 2)]
  unfold numBB
  congr 1
  push_cast
  ring

lemma PBorth_q_eq : PBorth.q = qBfun := by
  funext x
  simp [qBfun, FMG2.orth, PaperA.orth, vBlock, bC13, FMG2.C, Cform_eq_form]

@[reducible] noncomputable def PB : FMG2 where
  A := Btype
  addGroup := inferInstance
  fintype := inferInstance
  q := qBfun
  hq := by
    have h : IsFiniteMetricGroup PBorth.q := PBorth.hq
    rwa [PBorth_q_eq] at h
  twoPow := ⟨6, by simp [Btype, ZMod.card]⟩

lemma isometric_PB_orth : Isometric PB.q PBorth.q := by
  refine ⟨AddEquiv.refl Btype, fun x => ?_⟩
  change PBorth.q x = qBfun x
  exact congrFun PBorth_q_eq x


lemma qBfun_eq_zero_iff (x : Btype) :
    qBfun x = 0 ↔ (numQB x : ZMod 8) = 0 := by
  rw [qBfun_formula]
  have h0 : (((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ 3)) : ℝ) : QZ) = 0 := QZ.coe_div_zero2' 3
  have h8 : ((((numQB x : ℝ) / (8 : ℝ)) : ℝ) : QZ) =
      ((((numQB x : ℝ) / ((2 : ℝ) ^ 3)) : ℝ) : QZ) := by norm_num
  rw [h8, ← h0, QZ.coe_div_two_pow_eq_iff]
  norm_num

lemma polarBfun_eq_zero_iff (x y : Btype) :
    polar qBfun x y = 0 ↔ (numBB x y : ZMod 4) = 0 := by
  rw [polarBfun_formula]
  have h0 : (((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ 2)) : ℝ) : QZ) = 0 := QZ.coe_div_zero2' 2
  have h4 : ((((numBB x y : ℝ) / (4 : ℝ)) : ℝ) : QZ) =
      ((((numBB x y : ℝ) / ((2 : ℝ) ^ 2)) : ℝ) : QZ) := by norm_num
  rw [h4, ← h0, QZ.coe_div_two_pow_eq_iff]
  norm_num

def aBv : Btype := ((1, 3), (1, 0))
def bBv : Btype := ((0, 2), (1, 1))

def phiBfun (p : ZMod 4 × ZMod 2) : Btype :=
  ( ((p.1.val : ZMod 4) * aBv.1.1 + (p.2.val : ZMod 4) * bBv.1.1,
     (p.1.val : ZMod 4) * aBv.1.2 + (p.2.val : ZMod 4) * bBv.1.2),
    ((p.1.val : ZMod 2) * aBv.2.1 + (p.2.val : ZMod 2) * bBv.2.1,
     (p.1.val : ZMod 2) * aBv.2.2 + (p.2.val : ZMod 2) * bBv.2.2) )

lemma phiBfun_add (p q : ZMod 4 × ZMod 2) :
    phiBfun (p + q) = phiBfun p + phiBfun q := by
  revert p q
  decide

def phiB : (ZMod 4 × ZMod 2) →+ Btype where
  toFun := phiBfun
  map_zero' := by decide
  map_add' := phiBfun_add

lemma qBfun_phiB_zero (p : ZMod 4 × ZMod 2) : qBfun (phiB p) = 0 := by
  rw [qBfun_eq_zero_iff]
  revert p
  decide

lemma polarBfun_phiB_zero (p q : ZMod 4 × ZMod 2) :
    polar qBfun (phiB p) (phiB q) = 0 := by
  rw [polarBfun_eq_zero_iff]
  revert p q
  decide

lemma maximalityB_check :
    ∀ x : Btype,
      (∀ p : ZMod 4 × ZMod 2, (numBB x (phiB p) : ZMod 4) = 0) →
        ∃ p : ZMod 4 × ZMod 2, phiB p = x := by
  decide


lemma isLagrangian_B : IsLagrangian qBfun phiB.range := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [AddMonoidHom.mem_range] at hx
    obtain ⟨p, rfl⟩ := hx
    exact qBfun_phiB_zero p
  · intro x hx y hy
    rw [AddMonoidHom.mem_range] at hx hy
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact polarBfun_phiB_zero p q
  · intro x hx
    rw [AddMonoidHom.mem_range]
    have hcond : ∀ p : ZMod 4 × ZMod 2, (numBB x (phiB p) : ZMod 4) = 0 := by
      intro p
      have hmem : phiB p ∈ phiB.range := AddMonoidHom.mem_range.mpr ⟨p, rfl⟩
      have h := hx (phiB p) hmem
      rwa [polarBfun_eq_zero_iff] at h
    obtain ⟨p, hp⟩ := maximalityB_check x hcond
    exact ⟨p, hp⟩

lemma metabolic_PB : Metabolic PB := by
  refine ⟨phiB.range, ?_⟩
  exact isLagrangian_B

lemma isometric_bC13_neg_u : Isometric bC13.q (FMG2.neg uBlock).q := by
  refine ⟨AddEquiv.refl (ZMod 2), fun x => ?_⟩
  change - Block2.form (.C 1 1) x = Block2.form (.C 1 3) x
  have h := (twist_C1_sign 3 (by decide)).2 (by decide) x
  exact h.symm

lemma W2.mk_bC13 : W2.mk bC13 = - W2.mk uBlock := by
  rw [W2.mk_congr isometric_bC13_neg_u, W2.mk_neg]

lemma W2.two_v_eq_two_u :
    (2 : ℕ) • W2.mk vBlock = (2 : ℕ) • W2.mk uBlock := by
  have h0 : W2.mk PB = 0 := W2.mk_metabolic metabolic_PB
  rw [W2.mk_congr isometric_PB_orth] at h0
  simp only [PBorth, W2.mk_orth, W2.mk_bC13] at h0
  have hlin : W2.mk vBlock + W2.mk vBlock = W2.mk uBlock + W2.mk uBlock := by
    calc W2.mk vBlock + W2.mk vBlock
        = ((W2.mk vBlock + W2.mk vBlock) +
            (-W2.mk uBlock + -W2.mk uBlock))
            + (W2.mk uBlock + W2.mk uBlock) := by abel
      _ = W2.mk uBlock + W2.mk uBlock := by rw [show
          (W2.mk vBlock + W2.mk vBlock) + (-W2.mk uBlock + -W2.mk uBlock) = 0 from h0]; simp
  rw [two_nsmul, two_nsmul]
  exact hlin

end PaperA
open PaperA
namespace PaperA

/-! Finishing the target interface: u, v, k, eps, psi_u, psi_v, psi_k -/

lemma QZ.neg_coe_div_two_pow_v (K : ℕ) (A : ℤ) :
    - ((((A : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) =
      ((((-A : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : ℝ) := by
  rw [← neg_one_zsmul, QZ.zsmul_coe_div2]
  congr 1
  push_cast
  ring

lemma C2_form_mod8_pt (n : ℤ) (x : ZMod 4) :
    Block2.form (.C 2 n) x = Block2.form (.C 2 (n % 8)) x := by
  simp only [Block2.form]
  rw [QZ.coe_div_two_pow_eq_iff (K := 2 + 1)]
  have hn : (n : ZMod (2 ^ (2 + 1))) = ((n % 8 : ℤ) : ZMod (2 ^ (2 + 1))) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    omega
  push_cast
  rw [hn]

lemma C2_5_eq_neg_C2_3_pt (x : ZMod 4) :
    Block2.form (.C 2 5) x = - Block2.form (.C 2 3) x := by
  simp only [Block2.form]
  rw [QZ.neg_coe_div_two_pow_v (K := 2 + 1) (A := 3 * (x.val : ℤ) ^ 2)]
  rw [QZ.coe_div_two_pow_eq_iff]
  push_cast
  have h8 : (8 : ZMod (2 ^ (2 + 1))) = 0 := by decide
  linear_combination ((x.val : ZMod (2 ^ (2 + 1))) ^ 2) * h8

lemma C2_7_eq_neg_C2_1_pt (x : ZMod 4) :
    Block2.form (.C 2 7) x = - Block2.form (.C 2 1) x := by
  simp only [Block2.form]
  rw [QZ.neg_coe_div_two_pow_v (K := 2 + 1) (A := 1 * (x.val : ℤ) ^ 2)]
  rw [QZ.coe_div_two_pow_eq_iff]
  push_cast
  have h8 : (8 : ZMod (2 ^ (2 + 1))) = 0 := by decide
  linear_combination ((x.val : ZMod (2 ^ (2 + 1))) ^ 2) * h8

noncomputable def u : W2 := W2.mk (FMG2.C 1 1 (by norm_num) (by decide))
noncomputable def v : W2 := W2.mk (FMG2.C 2 1 (by norm_num) (by decide))
noncomputable def k : W2 := v - u
def eps (n : ℤ) : ℤ := if n % 4 = 1 then 1 else -1

lemma u_eq_mk : u = W2.mk uBlock := rfl
lemma v_eq_mk : v = W2.mk vBlock := rfl

lemma C1n_apply (n : ℤ) (hn : Odd n) (x : ZMod 2) :
    (FMG2.C 1 n (by norm_num) hn).q x = n • Block2.form (.C 1 1) x := by
  have h := twist_C_block 1 1 n x
  rw [mul_one] at h
  exact h.symm

lemma C2n_apply (n : ℤ) (hn : Odd n) (x : ZMod 4) :
    (FMG2.C 2 n (by norm_num) hn).q x = n • Block2.form (.C 2 1) x := by
  have h := twist_C_block 2 1 n x
  rw [mul_one] at h
  exact h.symm

-- twist of uBlock is C_1(n)
lemma twistF_uBlock_isometric (n : ℤ) (hn : Odd n) :
    Isometric (twistF n hn uBlock).q (FMG2.C 1 n (by norm_num) hn).q := by
  refine ⟨AddEquiv.refl (ZMod 2), fun x => ?_⟩
  exact C1n_apply n hn x

-- twist of vBlock is C_2(n)
lemma twistF_vBlock_isometric (n : ℤ) (hn : Odd n) :
    Isometric (twistF n hn vBlock).q (FMG2.C 2 n (by norm_num) hn).q := by
  refine ⟨AddEquiv.refl (ZMod 4), fun x => ?_⟩
  exact C2n_apply n hn x

lemma mk_C1n (n : ℤ) (hn : Odd n) :
    W2.mk (FMG2.C 1 n (by norm_num) hn) = eps n • u := by
  have hcases : n % 4 = 1 ∨ n % 4 = 3 := by
    obtain ⟨m, rfl⟩ := hn
    omega
  rcases hcases with h | h
  · have he : eps n = 1 := by unfold eps; rw [if_pos h]
    rw [he, one_zsmul]
    apply W2.mk_congr
    refine ⟨AddEquiv.refl (ZMod 2), fun x => ?_⟩
    exact ((twist_C1_sign n hn).1 h x).symm
  · have he : eps n = -1 := by unfold eps; rw [if_neg (by omega)]
    rw [he, neg_one_zsmul]
    rw [show u = W2.mk uBlock from rfl, ← W2.mk_neg]
    apply W2.mk_congr
    refine ⟨AddEquiv.refl (ZMod 2), fun x => ?_⟩
    exact ((twist_C1_sign n hn).2 h x).symm

lemma eps_odd (n : ℤ) : Odd (eps n) := by
  unfold eps
  split_ifs <;> decide

lemma four_dvd_sub_eps (n : ℤ) (hn : Odd n) : (4 : ℤ) ∣ n - eps n := by
  have hcases : n % 4 = 1 ∨ n % 4 = 3 := by
    obtain ⟨m, rfl⟩ := hn
    omega
  unfold eps
  rcases hcases with h | h <;> simp [h] <;> omega

theorem psi_u (n : ℤ) (hn : Odd n) : psi n hn u = eps n • u := by
  rw [u_eq_mk]
  rw [psi_mk n hn uBlock]
  rw [W2.mk_congr (twistF_uBlock_isometric n hn)]
  exact mk_C1n n hn

lemma W2.eight_v_zsmul : (8 : ℤ) • W2.mk vBlock = 0 := by
  have h2 : (2 : ℤ) • W2.mk vBlock = (2 : ℤ) • W2.mk uBlock := by
    simpa only [two_nsmul, two_zsmul] using W2.two_v_eq_two_u
  have h8u : (8 : ℤ) • W2.mk uBlock = 0 := by
    rw [show (8 : ℤ) = ((8 : ℕ) : ℤ) by norm_num, natCast_zsmul]
    exact W2.eight_u
  calc (8 : ℤ) • W2.mk vBlock
      = (4 : ℤ) • ((2 : ℤ) • W2.mk vBlock) := by
          rw [← mul_zsmul]; norm_num
    _ = (4 : ℤ) • ((2 : ℤ) • W2.mk uBlock) := by rw [h2]
    _ = (8 : ℤ) • W2.mk uBlock := by rw [← mul_zsmul]; norm_num
    _ = 0 := h8u

lemma zsmul_mod_eight_v {W : Type*} [AddCommGroup W] (x : W) (h8 : (8 : ℤ) • x = 0) (n : ℤ) :
    n • x = (n % 8) • x := by
  have h : n = 8 * (n / 8) + n % 8 := (Int.mul_ediv_add_emod n 8).symm
  conv_lhs => rw [h]
  rw [add_zsmul, mul_comm 8 (n / 8), mul_zsmul, h8, smul_zero, zero_add]

lemma nsmul_eq_zsmul_v (m : ℕ) (x : W2) : m • x = (m : ℤ) • x := by
  rw [natCast_zsmul]

lemma C2_eq_of_mod8_pt (n m : ℤ) (h : n % 8 = m % 8) (x : ZMod 4) :
    Block2.form (.C 2 n) x = Block2.form (.C 2 m) x := by
  rw [C2_form_mod8_pt n x, C2_form_mod8_pt m x, h]

lemma mk_C2n (n : ℤ) (hn : Odd n) :
    W2.mk (FMG2.C 2 n (by norm_num) hn) = n • W2.mk vBlock := by
  rw [zsmul_mod_eight_v _ W2.eight_v_zsmul n]
  have hcases : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by
    obtain ⟨m, rfl⟩ := hn
    omega
  have hpt : ∀ m : ℤ, (hm : Odd m) → n % 8 = m % 8 →
      W2.mk (FMG2.C 2 n (by norm_num) hn) = W2.mk (FMG2.C 2 m (by norm_num) hm) := by
    intro m hm hm8
    apply W2.mk_congr
    refine ⟨AddEquiv.refl (ZMod 4), fun x => ?_⟩
    change Block2.form (.C 2 m) x = Block2.form (.C 2 n) x
    rw [C2_eq_of_mod8_pt m n hm8.symm x]
  rcases hcases with h | h | h | h
  · rw [h]
    rw [hpt 1 (by decide) (by rw [h]; decide)]
    rw [show W2.mk (FMG2.C 2 1 (by norm_num) (by decide)) = W2.mk vBlock from rfl]
    rw [one_zsmul]
  · rw [h]
    rw [hpt 3 (by decide) (by rw [h]; decide)]
    rw [show W2.mk (FMG2.C 2 3 (by norm_num) (by decide)) = W2.mk bC23 from rfl]
    rw [W2.mk_bC23_eq_three]
    exact nsmul_eq_zsmul_v 3 (W2.mk vBlock)
  · rw [h]
    rw [hpt 5 (by decide) (by rw [h]; decide)]
    have h5 : W2.mk (FMG2.C 2 5 (by norm_num) (by decide)) = - W2.mk bC23 := by
      rw [show bC23 = FMG2.C 2 3 (by norm_num) (by decide) from rfl, ← W2.mk_neg]
      apply W2.mk_congr
      refine ⟨AddEquiv.refl (ZMod 4), fun x => ?_⟩
      exact ((C2_5_eq_neg_C2_3_pt x).symm)
    rw [h5, W2.mk_bC23_eq_three, nsmul_eq_zsmul_v 3 (W2.mk vBlock)]
    have h8 := W2.eight_v_zsmul
    have h53 : (5 : ℤ) • W2.mk vBlock + (3 : ℤ) • W2.mk vBlock = 0 := by
      rw [← add_zsmul]
      have : (5 : ℤ) + (3 : ℤ) = (8 : ℤ) := by norm_num
      rw [this, h8]
    exact (eq_neg_of_add_eq_zero_left h53).symm
  · rw [h]
    rw [hpt 7 (by decide) (by rw [h]; decide)]
    have h7 : W2.mk (FMG2.C 2 7 (by norm_num) (by decide)) = - W2.mk vBlock := by
      rw [show vBlock = FMG2.C 2 1 (by norm_num) (by decide) from rfl, ← W2.mk_neg]
      apply W2.mk_congr
      refine ⟨AddEquiv.refl (ZMod 4), fun x => ?_⟩
      exact ((C2_7_eq_neg_C2_1_pt x).symm)
    rw [h7]
    have h8 := W2.eight_v_zsmul
    have h71 : (7 : ℤ) • W2.mk vBlock + W2.mk vBlock = 0 := by
      have h1 : (1 : ℤ) • W2.mk vBlock = W2.mk vBlock := one_zsmul _
      calc (7 : ℤ) • W2.mk vBlock + W2.mk vBlock
          = (7 : ℤ) • W2.mk vBlock + (1 : ℤ) • W2.mk vBlock := by rw [h1]
        _ = ((7 : ℤ) + 1) • W2.mk vBlock := by rw [add_zsmul]
        _ = (8 : ℤ) • W2.mk vBlock := by norm_num
        _ = 0 := h8
    exact (eq_neg_of_add_eq_zero_left h71).symm

theorem psi_v (n : ℤ) (hn : Odd n) : psi n hn v = n • v := by
  rw [v_eq_mk]
  rw [psi_mk n hn vBlock]
  rw [W2.mk_congr (twistF_vBlock_isometric n hn)]
  exact mk_C2n n hn

lemma W2.two_k : (2 : ℤ) • k = 0 := by
  have h2 : (2 : ℤ) • W2.mk vBlock = (2 : ℤ) • W2.mk uBlock := by
    simpa only [two_nsmul, two_zsmul] using W2.two_v_eq_two_u
  change (2 : ℤ) • (W2.mk vBlock - W2.mk uBlock) = 0
  rw [smul_sub, h2, sub_self]

theorem psi_k (n : ℤ) (hn : Odd n) : psi n hn k = (n - eps n) • u + k := by
  rw [k, map_sub, psi_u n hn, psi_v n hn]
  have hnk : n • k = k := by
    obtain ⟨m, rfl⟩ := hn
    have h2k : (2 : ℤ) • k = 0 := W2.two_k
    calc (2 * m + 1 : ℤ) • k = (2 * m) • k + (1 : ℤ) • k := by rw [add_zsmul]
      _ = m • ((2 : ℤ) • k) + k := by rw [mul_comm (2 : ℤ) m, mul_zsmul, one_zsmul]
      _ = k := by rw [h2k, smul_zero, zero_add]
  have hv : v = u + k := by simp [k]
  have hv' : n • v = n • u + k := by rw [hv, smul_add, hnk]
  calc n • v - eps n • u = (n • u + k) - eps n • u := by
        conv_lhs => rw [hv']
    _ = (n - eps n) • u + k := by rw [sub_smul]; abel

/-! Universal property: `W2` is the universal group receiving an orth-additive,
isometry-invariant, metabolic-killing map from `FMG2`. -/
theorem W2.universal {G : Type*} [AddCommGroup G] (φ : FMG2 → G)
    (horth : ∀ f g : FMG2, φ (FMG2.orth f g) = φ f + φ g)
    (hcongr : ∀ {f g : FMG2}, Isometric f.q g.q → φ f = φ g)
    (hmet : ∀ {f : FMG2}, Metabolic f → φ f = 0) :
    ∃ Φ : W2 →+ G, ∀ f : FMG2, Φ (W2.mk f) = φ f := by
  let ψl : (FMG2 →₀ ℤ) →+ G :=
    Finsupp.liftAddHom (fun f : FMG2 => zmultiplesHom G (φ f))
  have hψl : ∀ f : FMG2, ψl (Finsupp.single f 1) = φ f := by
    intro f
    unfold ψl
    rw [Finsupp.liftAddHom_apply_single]
    simp [zmultiplesHom]
  have hker : W2Sub ≤ ψl.ker := by
    change AddSubgroup.closure W2Rel ≤ ψl.ker
    rw [AddSubgroup.closure_le]
    rintro x (⟨f, g, rfl⟩ | ⟨f, g, hfg, rfl⟩ | ⟨f, hf, rfl⟩)
    · change ψl (Finsupp.single (FMG2.orth f g) 1 - Finsupp.single f 1
          - Finsupp.single g 1) = 0
      rw [map_sub, map_sub, hψl, hψl, hψl, horth, add_sub_cancel_left, sub_self]
    · change ψl (Finsupp.single f 1 - Finsupp.single g 1) = 0
      rw [map_sub, hψl, hψl, hcongr hfg, sub_self]
    · change ψl (Finsupp.single f 1) = 0
      rw [hψl, hmet hf]
  refine ⟨QuotientAddGroup.lift W2Sub ψl hker, fun f => ?_⟩
  unfold W2.mk
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk]
  exact hψl f

end PaperA

open PaperA
#print axioms PaperA.FMG2
#print axioms PaperA.FMG2.orth
#print axioms PaperA.FMG2.neg
#print axioms PaperA.FMG2.zero
#print axioms PaperA.FMG2.C
#print axioms PaperA.Metabolic
#print axioms PaperA.W2
#print axioms PaperA.W2.mk
#print axioms PaperA.W2.mk_orth
#print axioms PaperA.W2.mk_metabolic
#print axioms PaperA.W2.mk_congr
#print axioms PaperA.u
#print axioms PaperA.v
#print axioms PaperA.k
#print axioms PaperA.eps
#print axioms PaperA.psi
#print axioms PaperA.psi_mk
#print axioms PaperA.psi_u
#print axioms PaperA.psi_v
#print axioms PaperA.psi_k
#print axioms PaperA.W2.universal

/-! ## §3 Matrix model (block appended by m3, direction d1) -/

namespace PaperA

open Matrix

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

/-! ### Basic API for the discriminant form -/

lemma discForm_eq_of_sub_mem {n : ℕ} (D : EvenGram n) {v w : Fin n → ℤ}
    (h : v - w ∈ discRel D) :
    discForm D (QuotientAddGroup.mk v) = discForm D (QuotientAddGroup.mk w) := by
  rw [QuotientAddGroup.eq_iff_sub_mem.mpr h]

lemma discForm_add_gmul {n : ℕ} (D : EvenGram n) (v u : Fin n → ℤ) :
    discForm D (QuotientAddGroup.mk (v + D.Gmul u)) = discForm D (QuotientAddGroup.mk v) := by
  rw [discForm_mk, discForm_mk, discFormQ_add_gmul]

lemma polar_discForm_add_left {n : ℕ} (D : EvenGram n) (x y z : discGroup D) :
    polar (discForm D) (x + y) z = polar (discForm D) x z + polar (discForm D) y z :=
  (isQuadraticForm_discForm D).polar_add_left x y z

lemma polar_discForm_add_right {n : ℕ} (D : EvenGram n) (x y z : discGroup D) :
    polar (discForm D) x (y + z) = polar (discForm D) x y + polar (discForm D) x z :=
  (isQuadraticForm_discForm D).polar_add_right x y z

lemma discForm_neg {n : ℕ} (D : EvenGram n) (x : discGroup D) :
    discForm D (-x) = discForm D x :=
  (isQuadraticForm_discForm D).map_neg x

lemma discForm_zero {n : ℕ} (D : EvenGram n) : discForm D 0 = 0 :=
  (isQuadraticForm_discForm D).map_zero

lemma discForm_add {n : ℕ} (D : EvenGram n) (x y : discGroup D) :
    discForm D (x + y) = discForm D x + discForm D y + polar (discForm D) x y :=
  (isQuadraticForm_discForm D).quad_add x y

/-- Every even Gram matrix has a well-defined Gauss-sum phase `c(A_L, q_L) ∈ ℤ/8`. -/
theorem exists_hasPhase_discForm {n : ℕ} (D : EvenGram n) :
    ∃ c : ZMod 8, HasPhase (discForm D) c :=
  hasPhase_exists (discForm_isFiniteMetricGroup D)

lemma card_discGroup_fintype {n : ℕ} (D : EvenGram n) :
    Fintype.card (discGroup D) = D.G.det.natAbs := by
  rw [← Nat.card_eq_fintype_card]
  exact card_discGroup D

lemma discForm_gmul_mk {n : ℕ} (D : EvenGram n) (u : Fin n → ℤ) :
    discForm D (QuotientAddGroup.mk (D.Gmul u)) = 0 := by
  obtain ⟨k, hk⟩ := D.qform_Gmul_int u
  rw [discForm_mk]
  simp only [discFormQ]
  rw [hk]
  have h2 : (((k : ℚ) : ℝ) : QZ) = ((0 : ℝ) : QZ) := by
    rw [QZ.coe_eq_iff]
    exact ⟨k, by push_cast; ring⟩
  rw [h2]
  simp

/-- A unimodular even lattice has trivial discriminant group. -/
lemma subsingleton_discGroup_of_det_natAbs_eq_one {n : ℕ} (D : EvenGram n)
    (h : D.G.det.natAbs = 1) : Subsingleton (discGroup D) := by
  rw [← Fintype.card_le_one_iff_subsingleton, card_discGroup_fintype D, h]

end PaperA

#print axioms PaperA.EvenGram
#print axioms PaperA.discRel
#print axioms PaperA.discGroup
#print axioms PaperA.discForm
#print axioms PaperA.discForm_apply
#print axioms PaperA.polar_discForm_mk
#print axioms PaperA.isQuadraticForm_discForm
#print axioms PaperA.isNonDegenerate_discForm
#print axioms PaperA.discForm_isFiniteMetricGroup
#print axioms PaperA.card_discGroup
#print axioms PaperA.card_discGroup_fintype
#print axioms PaperA.finite_discGroup
#print axioms PaperA.instFintypeDiscGroup
#print axioms PaperA.exists_hasPhase_discForm
#print axioms PaperA.discForm_gmul_mk
#print axioms PaperA.subsingleton_discGroup_of_det_natAbs_eq_one

open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace PaperA

section C3Gauss

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- An isotropic subgroup for the quadratic form `q`: `q` vanishes on it and its polar form
vanishes on it. -/
def IsIsotropic (q : A → QZ) (K : AddSubgroup A) : Prop :=
  (∀ k ∈ K, q k = 0) ∧ (∀ k ∈ K, ∀ k' ∈ K, polar q k k' = 0)

/-- Orthogonal complement of a subgroup `K` with respect to the polar form of `q`. -/
def perpSub (q : A → QZ) (hq : IsQuadraticForm q) (K : AddSubgroup A) : AddSubgroup A where
  carrier := {x | ∀ k ∈ K, polar q x k = 0}
  zero_mem' := by intro k _; exact hq.polar_zero_left k
  add_mem' := by
    intro x y hx hy k hk
    rw [hq.polar_add_left, hx k hk, hy k hk, add_zero]
  neg_mem' := by
    intro x hx k hk
    rw [hq.polar_neg_left, hx k hk, neg_zero]

@[simp] lemma mem_perpSub {q : A → QZ} {hq : IsQuadraticForm q} {K : AddSubgroup A} {x : A} :
    x ∈ perpSub q hq K ↔ ∀ k ∈ K, polar q x k = 0 := Iff.rfl

/-- Inner sum over an isotropic subgroup `K`: it is `|K| · e^{2πi q(x)}` when `x ∈ K^⊥`
and vanishes otherwise. -/
lemma sum_K_shift (hq : IsQuadraticForm q) {K : AddSubgroup A} (hK : IsIsotropic q K) (x : A) :
    ∑ k : K, cexp (q (x + k.1)) =
      if x ∈ perpSub q hq K then (Fintype.card K : ℂ) * cexp (q x) else 0 := by
  have hqadd : ∀ k : K, cexp (q (x + k.1)) = cexp (q x) * cexp (polar q x k.1) := by
    intro k
    rw [hq.quad_add x k.1, hK.1 k.1 k.2, add_zero, cexp_add]
  rw [Finset.sum_congr rfl (fun k _ => hqadd k), ← Finset.mul_sum]
  by_cases hx : x ∈ perpSub q hq K
  · rw [if_pos hx]
    have h1 : ∀ k : K, cexp (polar q x k.1) = 1 := by
      intro k
      rw [hx k.1 k.2, cexp_zero]
    have hsum1 : ∑ k : K, cexp (polar q x k.1) = (Fintype.card K : ℂ) := by
      rw [Finset.sum_congr rfl (fun k _ => h1 k)]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsum1, mul_comm]
  · rw [if_neg hx]
    let φ : K →+ QZ := {
      toFun := fun k => polar q x k.1
      map_zero' := hq.polar_zero_right x
      map_add' := fun a b => hq.polar_add_right x a.1 b.1 }
    have hφ : φ ≠ 0 := by
      intro h
      apply hx
      intro k hk
      have := DFunLike.congr_fun h ⟨k, hk⟩
      simpa [φ] using this
    have hsum0 : ∑ k : K, cexp (polar q x k.1) = 0 := by
      have := sum_cexp_addHom_eq_zero (A := K) hφ
      simpa [φ] using this
    rw [hsum0, mul_zero]

/-- **Condensation, Gauss-sum form**: for an isotropic subgroup `K ≤ A`, the Gauss sum of
`(A,q)` equals the sum over the orthogonal complement `K^⊥` (equivalently, `|K|` times the
Gauss sum of the induced form on `K^⊥/K`). -/
lemma gaussSum_eq_sum_perp (hq : IsQuadraticForm q) {K : AddSubgroup A}
    (hK : IsIsotropic q K) :
    gaussSum q = ∑ x : perpSub q hq K, cexp (q x.1) := by
  have hcardK : (Fintype.card K : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hstep1 : ∑ x : A, ∑ k : K, cexp (q (x + k.1)) =
      (Fintype.card K : ℂ) * gaussSum q := by
    rw [Finset.sum_comm]
    have htrans : ∀ k : K, ∑ x : A, cexp (q (x + k.1)) = gaussSum q := by
      intro k
      exact Equiv.sum_comp (Equiv.addRight k.1) (fun x => cexp (q x))
    rw [Finset.sum_congr rfl (fun k _ => htrans k)]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hstep2 : ∑ x : A, ∑ k : K, cexp (q (x + k.1)) =
      ∑ x : A, (if x ∈ perpSub q hq K then (Fintype.card K : ℂ) * cexp (q x) else 0) := by
    exact Finset.sum_congr rfl (fun x _ => sum_K_shift hq hK x)
  have hsub : ∑ x : A, (if x ∈ perpSub q hq K then cexp (q x) else 0) =
      ∑ x : perpSub q hq K, cexp (q x.1) := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype (Finset.univ.filter (fun x => x ∈ perpSub q hq K))
      (fun x => by simp) (fun x => cexp (q x))
  have hstep3 : ∑ x : A, (if x ∈ perpSub q hq K then (Fintype.card K : ℂ) * cexp (q x) else 0)
      = (Fintype.card K : ℂ) * ∑ x : perpSub q hq K, cexp (q x.1) := by
    calc ∑ x : A, (if x ∈ perpSub q hq K then (Fintype.card K : ℂ) * cexp (q x) else 0)
        = ∑ x : A, (Fintype.card K : ℂ) * (if x ∈ perpSub q hq K then cexp (q x) else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          split_ifs <;> ring
      _ = (Fintype.card K : ℂ) * ∑ x : A, (if x ∈ perpSub q hq K then cexp (q x) else 0) := by
          rw [Finset.mul_sum]
      _ = (Fintype.card K : ℂ) * ∑ x : perpSub q hq K, cexp (q x.1) := by rw [hsub]
  have hmain := hstep1.symm.trans (hstep2.trans hstep3)
  exact mul_left_cancel₀ hcardK hmain

end C3Gauss

end PaperA

namespace PaperA

section C3Quotient

variable {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}

/-- `K` viewed as a subgroup of its orthogonal complement `K^⊥` (for isotropic `K`). -/
def subInPerp (hq : IsQuadraticForm q) {K : AddSubgroup A} (hK : IsIsotropic q K) :
    AddSubgroup ↥(perpSub q hq K) where
  carrier := {x | x.1 ∈ K}
  zero_mem' := K.zero_mem
  add_mem' := fun {a b} ha hb => K.add_mem ha hb
  neg_mem' := fun {a} ha => K.neg_mem ha

/-- The quotient `K^⊥/K` attached to an isotropic subgroup `K`. -/
abbrev quotPerp (q : A → QZ) (hq : IsQuadraticForm q) {K : AddSubgroup A} (hK : IsIsotropic q K) :=
  ↥(perpSub q hq K) ⧸ subInPerp hq hK

/-- The quadratic form induced on `K^⊥/K`. -/
def formPerp (q : A → QZ) (hq : IsQuadraticForm q) {K : AddSubgroup A} (hK : IsIsotropic q K) :
    quotPerp q hq hK → QZ :=
  Quotient.lift (fun x : ↥(perpSub q hq K) => q x.1) (by
    intro a b hab
    have hd : (-a + b).1 ∈ K := by
      have h' : (-a + b) ∈ subInPerp hq hK :=
        QuotientAddGroup.leftRel_apply.mp (show QuotientAddGroup.leftRel (subInPerp hq hK) a b from hab)
      exact h'
    have hb : a.1 + (-a + b).1 = b.1 := by
      have h : a + (-a + b) = b := by abel
      have := congrArg Subtype.val h
      simpa using this
    rw [← hb, hq.quad_add]
    have hqk : q (-a + b).1 = 0 := hK.1 _ hd
    have hp : polar q a.1 (-a + b).1 = 0 := a.2 _ hd
    rw [hqk, hp, add_zero, add_zero])

@[simp] lemma formPerp_mk (hq : IsQuadraticForm q) {K : AddSubgroup A} (hK : IsIsotropic q K)
    (x : ↥(perpSub q hq K)) :
    formPerp q hq hK (QuotientAddGroup.mk x) = q x.1 := by
  rw [formPerp]
  exact Quotient.lift_mk _ _ x

/-- Sum over one fibre of `K^⊥ → K^⊥/K`. -/
lemma sum_fibre_eq (hq : IsQuadraticForm q) {K : AddSubgroup A} (hK : IsIsotropic q K)
    (t : quotPerp q hq hK) :
    ∑ x : {x : ↥(perpSub q hq K) // QuotientAddGroup.mk x = t}, cexp (q x.1.1) =
      (Fintype.card K : ℂ) * cexp (formPerp q hq hK t) := by
  obtain ⟨x₀, hx₀⟩ := QuotientAddGroup.mk_surjective (s := subInPerp hq hK) t
  let e : ↥(subInPerp hq hK) ≃ {x : ↥(perpSub q hq K) // QuotientAddGroup.mk x = t} := {
    toFun := fun k => ⟨x₀ + k.1, by
      have hk0 : QuotientAddGroup.mk (k.1 : ↥(perpSub q hq K)) = 0 :=
        (QuotientAddGroup.eq_zero_iff (N := subInPerp hq hK)
          (k.1 : ↥(perpSub q hq K))).mpr k.2
      change QuotientAddGroup.mk x₀ + QuotientAddGroup.mk (k.1 : ↥(perpSub q hq K)) = t
      rw [hx₀, hk0, add_zero]⟩
    invFun := fun x => ⟨x.1 - x₀, by
      have hxeq : QuotientAddGroup.mk (s := subInPerp hq hK) x.1
          = QuotientAddGroup.mk (s := subInPerp hq hK) x₀ := by
        rw [x.2, hx₀]
      exact (QuotientAddGroup.eq_iff_sub_mem (x := x.1) (y := x₀)
        (N := subInPerp hq hK)).mp hxeq⟩
    left_inv := fun k => by
      apply Subtype.ext
      show (x₀ + k.1) - x₀ = k.1
      abel
    right_inv := fun x => by
      apply Subtype.ext
      show x₀ + (x.1 - x₀) = x.1
      abel }
  have hsum1 : ∑ x : {x : ↥(perpSub q hq K) // QuotientAddGroup.mk x = t}, cexp (q x.1.1)
      = ∑ k : ↥(subInPerp hq hK), cexp (q (x₀ + k.1).1) := by
    refine (Fintype.sum_equiv e
      (fun k : ↥(subInPerp hq hK) => cexp (q (x₀ + k.1).1))
      (fun x : {x : ↥(perpSub q hq K) // QuotientAddGroup.mk x = t} => cexp (q x.1.1)) ?_).symm
    intro k
    rfl
  have hsum2 : ∑ k : ↥(subInPerp hq hK), cexp (q (x₀ + k.1).1)
      = (Fintype.card ↥(subInPerp hq hK) : ℂ) * cexp (q x₀.1) := by
    have hqk : ∀ k : ↥(subInPerp hq hK), cexp (q (x₀ + k.1).1) = cexp (q x₀.1) := by
      intro k
      have hk : k.1.1 ∈ K := k.2
      have h1 : q (x₀.1 + k.1.1) = q x₀.1 := by
        rw [hq.quad_add, hK.1 _ hk]
        have hp : polar q x₀.1 k.1.1 = 0 := x₀.2 _ hk
        rw [hp, add_zero, add_zero]
      simpa using congrArg cexp h1
    rw [Finset.sum_congr rfl (fun k _ => hqk k)]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hcard : Fintype.card ↥(subInPerp hq hK) = Fintype.card K := by
    refine Fintype.card_congr ?_
    exact {
      toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun k => ⟨⟨k.1, by
        intro k' hk'
        exact hK.2 k.1 k.2 k' hk'⟩, k.2⟩
      left_inv := fun x => by apply Subtype.ext; rfl
      right_inv := fun k => by apply Subtype.ext; rfl }
  have hform : formPerp q hq hK t = q x₀.1 := by
    rw [← hx₀]
    exact formPerp_mk hq hK x₀
  rw [hsum1, hsum2, hcard, hform]

/-- **Condensation, Gauss-sum form, quotient version**: for an isotropic subgroup `K ≤ A`,
`gaussSum q = |K| · gaussSum (q on K^⊥/K)`. -/
lemma gaussSum_eq_card_mul_gaussSum_quot (hq : IsQuadraticForm q) {K : AddSubgroup A}
    (hK : IsIsotropic q K) :
    gaussSum q = (Fintype.card K : ℂ) * gaussSum (formPerp q hq hK) := by
  rw [gaussSum_eq_sum_perp hq hK]
  rw [← Fintype.sum_fiberwise (g := QuotientAddGroup.mk (s := subInPerp hq hK))
    (f := fun x : ↥(perpSub q hq K) => cexp (q x.1))]
  rw [gaussSum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun t _ => sum_fibre_eq hq hK t)

/-- The induced form on `K^⊥/K` is a quadratic form. -/
lemma formPerp_isQuadraticForm (hq : IsQuadraticForm q) {K : AddSubgroup A} (hK : IsIsotropic q K) :
    IsQuadraticForm (formPerp q hq hK) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change formPerp q hq hK (QuotientAddGroup.mk (0 : ↥(perpSub q hq K))) = 0
    rw [formPerp_mk]
    exact hq.map_zero
  · intro x
    induction x using QuotientAddGroup.induction_on with
    | H a =>
      change formPerp q hq hK (QuotientAddGroup.mk (-a))
        = formPerp q hq hK (QuotientAddGroup.mk a)
      rw [formPerp_mk, formPerp_mk]
      simpa using hq.map_neg a.1
  · intro x y z
    induction x using QuotientAddGroup.induction_on with
    | H a =>
      induction y using QuotientAddGroup.induction_on with
      | H b =>
        induction z using QuotientAddGroup.induction_on with
        | H c =>
          change polar (formPerp q hq hK) (QuotientAddGroup.mk (a + b)) (QuotientAddGroup.mk c)
            = polar (formPerp q hq hK) (QuotientAddGroup.mk a) (QuotientAddGroup.mk c)
              + polar (formPerp q hq hK) (QuotientAddGroup.mk b) (QuotientAddGroup.mk c)
          simp only [polar, ← QuotientAddGroup.mk_add]
          simp only [formPerp_mk, polar]
          exact hq.polar_add_left a.1 b.1 c.1
  · intro x y z
    induction x using QuotientAddGroup.induction_on with
    | H a =>
      induction y using QuotientAddGroup.induction_on with
      | H b =>
        induction z using QuotientAddGroup.induction_on with
        | H c =>
          change polar (formPerp q hq hK) (QuotientAddGroup.mk a) (QuotientAddGroup.mk (b + c))
            = polar (formPerp q hq hK) (QuotientAddGroup.mk a) (QuotientAddGroup.mk b)
              + polar (formPerp q hq hK) (QuotientAddGroup.mk a) (QuotientAddGroup.mk c)
          simp only [polar, ← QuotientAddGroup.mk_add]
          simp only [formPerp_mk, polar]
          exact hq.polar_add_right a.1 b.1 c.1

/-- Phase invariance under condensation: if `|A| = |K|² · |K^⊥/K|`, then `c(A,q) = c(K^⊥/K)`. -/
lemma hasPhase_quotPerp_iff (hq : IsQuadraticForm q) {K : AddSubgroup A} (hK : IsIsotropic q K)
    (c : ZMod 8)
    (hcard : Fintype.card A = Fintype.card K ^ 2 * Fintype.card (quotPerp q hq hK)) :
    HasPhase q c ↔ HasPhase (formPerp q hq hK) c := by
  have hcardC : (Fintype.card A : ℂ) = (Fintype.card K : ℂ) ^ 2 * (Fintype.card (quotPerp q hq hK) : ℂ) := by
    rw [hcard]; push_cast; ring
  have hsqrt : (Real.sqrt (Fintype.card A : ℝ) : ℂ)
      = (Fintype.card K : ℂ) * (Real.sqrt (Fintype.card (quotPerp q hq hK) : ℝ) : ℂ) := by
    have hAR : (Fintype.card A : ℝ) = (Fintype.card K : ℝ) ^ 2 * (Fintype.card (quotPerp q hq hK) : ℝ) := by
      rw [hcard]; push_cast; ring
    rw [hAR, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    push_cast
    ring
  have hKne : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have htau : tau q = tau (formPerp q hq hK) := by
    rw [tau, tau, gaussSum_eq_card_mul_gaussSum_quot hq hK, hsqrt]
    field_simp [hKne]
  rw [HasPhase, HasPhase, htau]


end C3Quotient

end PaperA

namespace PaperA

#print axioms PaperA.sum_K_shift
#print axioms PaperA.gaussSum_eq_sum_perp
#print axioms PaperA.formPerp_isQuadraticForm
#print axioms PaperA.hasPhase_quotPerp_iff
#print axioms PaperA.gaussSum_eq_card_mul_gaussSum_quot
#print axioms PaperA.formPerp
#print axioms PaperA.sum_fibre_eq

end PaperA

open scoped BigOperators
open Matrix QuadraticMap

namespace PaperA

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

/-! ### Nonsingularity and rank: `p + q = n` -/

lemma radical_realForm_eq_bot {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
    (hsymm : G.IsSymm) (hdet : G.det ≠ 0) :
    (realForm G).radical = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  set M : Matrix (Fin n) (Fin n) ℝ := G.map (fun x : ℤ => (x : ℝ)) with hMdef
  have hMsymm : M.IsSymm := hsymm.map _
  have hMdet : M.det ≠ 0 := by
    have h1 : ((G.det : ℤ) : ℝ) = M.det := by
      rw [hMdef]
      have := RingHom.map_det (Int.castRingHom ℝ) G
      simpa using this
    rw [← h1]
    exact_mod_cast hdet
  let B : LinearMap.BilinMap ℝ (Fin n → ℝ) ℝ := Matrix.toLinearMap₂' ℝ M
  have hQ : realForm G = B.toQuadraticMap := rfl
  have hp : QuadraticMap.polarBilin (realForm G) v = 0 := by
    have hmem := QuadraticMap.radical_le_ker_polarBilin hv
    simpa [LinearMap.mem_ker] using hmem
  have hBsymm : ∀ w : Fin n → ℝ, B v w = B w v := by
    intro w
    simp only [B, Matrix.toLinearMap₂'_apply']
    have h := Matrix.dotProduct_transpose_mulVec M v w
    rw [hMsymm.eq] at h
    exact h
  have hBzero : ∀ w : Fin n → ℝ, B v w = 0 := by
    intro w
    have h0 : (B + LinearMap.flip B) v w = 0 := by
      rw [← LinearMap.BilinMap.polarBilin_toQuadraticMap, ← hQ, hp]
      rfl
    simp only [LinearMap.add_apply, LinearMap.flip_apply] at h0
    have hsym := hBsymm w
    rw [hsym] at h0
    have h2 : (2 : ℝ) * B w v = 0 := by linarith
    have hzero : B w v = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
    exact hsym.trans hzero
  have hMv : M *ᵥ v = 0 := by
    funext i
    have h := hBzero (Pi.single i 1)
    have hsym : B v (Pi.single i 1) = (Pi.single i 1) ⬝ᵥ (M *ᵥ v) := by
      rw [hBsymm]
      simp only [B, Matrix.toLinearMap₂'_apply']
    have hval : (Pi.single i 1) ⬝ᵥ (M *ᵥ v) = (M *ᵥ v) i := by
      simp [dotProduct, Pi.single_apply]
    have hzero : (M *ᵥ v) i = 0 := by
      rw [← hval, ← hsym, h]
    simpa using hzero
  by_contra hv0
  exact hMdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hMv⟩)

lemma realSigPos_add_realSigNeg {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
    (hsymm : G.IsSymm) (hdet : G.det ≠ 0) :
    realSigPos G + realSigNeg G = n := by
  have hrad := radical_realForm_eq_bot hsymm hdet
  have h := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := realForm G)
  rw [hrad, finrank_bot, add_zero] at h
  simpa [realSigPos, realSigNeg, Module.finrank_fin_fun] using h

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

/-! ### Additivity of `sigPos`, `sigNeg` under product of quadratic forms -/

lemma ncard_pos_sum_elim {m n : ℕ} (w₁ : Fin m → ℝ) (w₂ : Fin n → ℝ) :
    {x : Fin m ⊕ Fin n | 0 < Sum.elim w₁ w₂ x}.ncard =
      {i : Fin m | 0 < w₁ i}.ncard + {j : Fin n | 0 < w₂ j}.ncard := by
  classical
  let A : Set (Fin m ⊕ Fin n) := Sum.inl '' {i : Fin m | 0 < w₁ i}
  let B : Set (Fin m ⊕ Fin n) := Sum.inr '' {j : Fin n | 0 < w₂ j}
  have hS : {x : Fin m ⊕ Fin n | 0 < Sum.elim w₁ w₂ x} = A ∪ B := by
    ext x
    rcases x with i | j <;> simp [A, B]
  rw [hS, Set.ncard_union_eq]
  · rw [Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective]
  · simp [A, B, Set.disjoint_left]

lemma sigPos_prod {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℝ M₁] [FiniteDimensional ℝ M₁]
    [AddCommGroup M₂] [Module ℝ M₂] [FiniteDimensional ℝ M₂]
    (Q₁ : QuadraticForm ℝ M₁) (Q₂ : QuadraticForm ℝ M₂) :
    sigPos (Q₁.prod Q₂) = sigPos Q₁ + sigPos Q₂ := by
  obtain ⟨w₁, ⟨E₁⟩⟩ := QuadraticForm.equivalent_weightedSumSquares Q₁
  obtain ⟨w₂, ⟨E₂⟩⟩ := QuadraticForm.equivalent_weightedSumSquares Q₂
  let L : ((Fin (Module.finrank ℝ M₁) → ℝ) × (Fin (Module.finrank ℝ M₂) → ℝ)) ≃ₗ[ℝ]
      ((Fin (Module.finrank ℝ M₁) ⊕ Fin (Module.finrank ℝ M₂)) → ℝ) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm
  let E : (M₁ × M₂) ≃ₗ[ℝ]
      ((Fin (Module.finrank ℝ M₁) ⊕ Fin (Module.finrank ℝ M₂)) → ℝ) :=
    (E₁.toLinearEquiv.prodCongr E₂.toLinearEquiv).trans L
  have hE : ∀ x : M₁ × M₂,
      weightedSumSquares ℝ (Sum.elim w₁ w₂) (E x) = (Q₁.prod Q₂) x := by
    intro x
    simp only [QuadraticMap.prod_apply]
    change weightedSumSquares ℝ (Sum.elim w₁ w₂)
      ((LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm
        (E₁.toLinearEquiv x.1, E₂.toLinearEquiv x.2)) = Q₁ x.1 + Q₂ x.2
    rw [QuadraticMap.weightedSumSquares_apply, Fintype.sum_sum_type]
    simp only [LinearEquiv.sumArrowLequivProdArrow_symm_apply_inl,
      LinearEquiv.sumArrowLequivProdArrow_symm_apply_inr, Sum.elim_inl, Sum.elim_inr]
    rw [← QuadraticMap.weightedSumSquares_apply (R := ℝ) w₁ (E₁.toLinearEquiv x.1),
      ← QuadraticMap.weightedSumSquares_apply (R := ℝ) w₂ (E₂.toLinearEquiv x.2)]
    exact congrArg₂ (· + ·) (E₁.map_app x.1) (E₂.map_app x.2)
  have hEq : (Q₁.prod Q₂).Equivalent (weightedSumSquares ℝ (Sum.elim w₁ w₂)) :=
    ⟨QuadraticMap.IsometryEquiv.mk E hE⟩
  have h₁ : Q₁.Equivalent (weightedSumSquares ℝ w₁) := ⟨E₁⟩
  have h₂ : Q₂.Equivalent (weightedSumSquares ℝ w₂) := ⟨E₂⟩
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares hEq,
      QuadraticForm.sigPos_of_equiv_weightedSumSquares h₁,
      QuadraticForm.sigPos_of_equiv_weightedSumSquares h₂]
  exact ncard_pos_sum_elim w₁ w₂

lemma sigNeg_prod {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℝ M₁] [FiniteDimensional ℝ M₁]
    [AddCommGroup M₂] [Module ℝ M₂] [FiniteDimensional ℝ M₂]
    (Q₁ : QuadraticForm ℝ M₁) (Q₂ : QuadraticForm ℝ M₂) :
    sigNeg (Q₁.prod Q₂) = sigNeg Q₁ + sigNeg Q₂ := by
  have hneg : -(Q₁.prod Q₂) = (-Q₁).prod (-Q₂) := by
    ext x
    simp [QuadraticMap.prod_apply]
    ring
  rw [sigNeg, hneg, sigPos_prod]
  rfl

/-! ### Block-diagonal Gram matrices -/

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

lemma realForm_blockDiagMatrix_equiv {m n : ℕ}
    (G : Matrix (Fin m) (Fin m) ℤ) (H : Matrix (Fin n) (Fin n) ℤ) :
    (realForm (blockDiagMatrix G H)).Equivalent ((realForm G).prod (realForm H)) := by
  let E : (Fin (m + n) → ℝ) ≃ₗ[ℝ] ((Fin m → ℝ) × (Fin n → ℝ)) :=
    (LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv).trans
      (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) ℝ ℝ)
  refine ⟨QuadraticMap.IsometryEquiv.mk E ?_⟩
  intro v
  simp only [QuadraticMap.prod_apply]
  rw [realForm_blockDiagMatrix]
  congr 1

lemma realSigPos_blockDiagMatrix {m n : ℕ}
    (G : Matrix (Fin m) (Fin m) ℤ) (H : Matrix (Fin n) (Fin n) ℤ) :
    realSigPos (blockDiagMatrix G H) = realSigPos G + realSigPos H := by
  rw [realSigPos, realSigPos, realSigPos]
  rw [QuadraticMap.Equivalent.sigPos_eq (realForm_blockDiagMatrix_equiv G H)]
  exact sigPos_prod (realForm G) (realForm H)

lemma realSigNeg_blockDiagMatrix {m n : ℕ}
    (G : Matrix (Fin m) (Fin m) ℤ) (H : Matrix (Fin n) (Fin n) ℤ) :
    realSigNeg (blockDiagMatrix G H) = realSigNeg G + realSigNeg H := by
  rw [realSigNeg, realSigNeg, realSigNeg]
  rw [QuadraticMap.Equivalent.sigNeg_eq (realForm_blockDiagMatrix_equiv G H)]
  exact sigNeg_prod (realForm G) (realForm H)

lemma realSignature_blockDiagMatrix {m n : ℕ}
    (G : Matrix (Fin m) (Fin m) ℤ) (H : Matrix (Fin n) (Fin n) ℤ) :
    realSignature (blockDiagMatrix G H) = realSignature G + realSignature H := by
  simp [realSignature, realSigPos_blockDiagMatrix, realSigNeg_blockDiagMatrix]
  ring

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

/-! ### Diagonal Gram matrices -/

lemma realForm_diagonal {n : ℕ} (w : Fin n → ℤ) :
    realForm (Matrix.diagonal w) = weightedSumSquares ℝ (fun i => (w i : ℝ)) := by
  ext v
  rw [realForm_apply, QuadraticMap.weightedSumSquares_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]
    ring
  · intro j _ hji
    rw [Matrix.diagonal_apply_ne w (Ne.symm hji)]
    simp
  · simp

lemma realSigPos_diagonal {n : ℕ} (w : Fin n → ℤ) :
    realSigPos (Matrix.diagonal w) = {i | 0 < w i}.ncard := by
  rw [realSigPos, realForm_diagonal]
  have h := QuadraticForm.sigPos_weightedSumSquares (𝕜 := ℝ) (w := fun i => (w i : ℝ))
  simpa [Int.cast_pos] using h

lemma realSigNeg_diagonal {n : ℕ} (w : Fin n → ℤ) :
    realSigNeg (Matrix.diagonal w) = {i | w i < 0}.ncard := by
  rw [realSigNeg, realForm_diagonal]
  have h := QuadraticForm.sigNeg_weightedSumSquares (𝕜 := ℝ) (w := fun i => (w i : ℝ))
  simpa [Int.cast_lt] using h

lemma realSignature_diagonal {n : ℕ} (w : Fin n → ℤ) :
    realSignature (Matrix.diagonal w) =
      ({(i : Fin n) | 0 < w i}.ncard : ℤ) - ({(i : Fin n) | w i < 0}.ncard : ℤ) := by
  simp [realSignature, realSigPos_diagonal, realSigNeg_diagonal]

lemma realSigPos_diagonal_of_pos {n : ℕ} (w : Fin n → ℤ) (hw : ∀ i, 0 < w i) :
    realSigPos (Matrix.diagonal w) = n := by
  rw [realSigPos_diagonal]
  have h : {i : Fin n | 0 < w i} = Set.univ := by
    ext i; simp [hw i]
  rw [h, Set.ncard_univ]
  simp

/-! ### The bundled even Gram matrix and its signature -/

lemma realForm_diagonal_posDef {n : ℕ} (w : Fin n → ℤ) (hw : ∀ i, 0 < w i) :
    (realForm (Matrix.diagonal w)).PosDef := by
  intro v hv
  rw [realForm_diagonal]
  rw [QuadraticMap.weightedSumSquares_apply]
  have hnex : ∃ i, v i ≠ 0 := by
    by_contra h
    apply hv
    funext i
    by_contra hi
    exact h ⟨i, hi⟩
  refine Finset.sum_pos' ?_ ?_
  · intro i _
    have hwi : (0 : ℝ) < (w i : ℝ) := by exact_mod_cast hw i
    exact mul_nonneg hwi.le (mul_self_nonneg _)
  · obtain ⟨i, hi⟩ := hnex
    refine ⟨i, Finset.mem_univ _, ?_⟩
    have hwi : (0 : ℝ) < (w i : ℝ) := by exact_mod_cast hw i
    exact mul_pos hwi (mul_self_pos.mpr hi)

namespace EvenGram

variable {n : ℕ}

/-- Positive inertia index of the real quadratic form of `D`. -/
noncomputable def sigPos (D : EvenGram n) : ℕ := realSigPos D.G
/-- Negative inertia index of the real quadratic form of `D`. -/
noncomputable def sigNeg (D : EvenGram n) : ℕ := realSigNeg D.G
/-- The signature `p - q` of the real quadratic form of `D`. -/
noncomputable def signature (D : EvenGram n) : ℤ := realSignature D.G
/-- The signature reduced modulo `8`. -/
noncomputable def signatureMod8 (D : EvenGram n) : ZMod 8 := (D.signature : ZMod 8)

@[simp] lemma sigPos_def (D : EvenGram n) : D.sigPos = realSigPos D.G := rfl
@[simp] lemma sigNeg_def (D : EvenGram n) : D.sigNeg = realSigNeg D.G := rfl
@[simp] lemma signature_def (D : EvenGram n) : D.signature = realSignature D.G := rfl

/-- The inertia identity `p + q = n` for a nonsingular Gram matrix. -/
theorem sigPos_add_sigNeg (D : EvenGram n) : D.sigPos + D.sigNeg = n :=
  realSigPos_add_realSigNeg D.isSymm D.det_ne_zero

theorem sigNeg_add_sigPos (D : EvenGram n) : D.sigNeg + D.sigPos = n := by
  rw [add_comm]
  exact D.sigPos_add_sigNeg

/-- Sylvester inertia: congruence by any nonsingular matrix preserves the signature. -/
theorem signature_congruence (D : EvenGram n) (P : Matrix (Fin n) (Fin n) ℤ)
    (hP : P.det ≠ 0) : realSignature (Pᵀ * D.G * P) = D.signature :=
  realSignature_congruence P D.G hP

theorem sigPos_congruence (D : EvenGram n) (P : Matrix (Fin n) (Fin n) ℤ)
    (hP : P.det ≠ 0) : realSigPos (Pᵀ * D.G * P) = D.sigPos :=
  realSigPos_congruence P D.G hP

theorem sigNeg_congruence (D : EvenGram n) (P : Matrix (Fin n) (Fin n) ℤ)
    (hP : P.det ≠ 0) : realSigNeg (Pᵀ * D.G * P) = D.sigNeg :=
  realSigNeg_congruence P D.G hP

/-- The signature is `n` when the real quadratic form is positive definite. -/
theorem signature_of_posDef (D : EvenGram n) (hpos : (realForm D.G).PosDef) :
    D.signature = n := by
  rw [signature_def]
  exact realSignature_of_posDef hpos

theorem sigPos_of_posDef (D : EvenGram n) (hpos : (realForm D.G).PosDef) :
    D.sigPos = n :=
  realSigPos_of_posDef hpos

theorem sigNeg_of_posDef (D : EvenGram n) (hpos : (realForm D.G).PosDef) :
    D.sigNeg = 0 :=
  realSigNeg_of_posDef hpos

/-! #### Negation -/

/-- The negated even Gram matrix `-G`. -/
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

lemma sigPos_neg (D : EvenGram n) : D.neg.sigPos = D.sigNeg := by
  simp [sigPos, sigNeg, neg_G, realSigPos_neg]

lemma sigNeg_neg (D : EvenGram n) : D.neg.sigNeg = D.sigPos := by
  simp [sigPos, sigNeg, neg_G, realSigNeg_neg]

theorem signature_neg (D : EvenGram n) : D.neg.signature = - D.signature := by
  simp [signature, neg_G, realSignature_neg]

theorem signatureMod8_neg (D : EvenGram n) :
    D.neg.signatureMod8 = - D.signatureMod8 := by
  rw [signatureMod8, signature_neg, signatureMod8]
  push_cast
  ring

/-! #### Orthogonal sum (block diagonal) -/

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

/-- The orthogonal sum of two even Gram matrices. -/
noncomputable def orth (D : EvenGram m) (E : EvenGram n) : EvenGram (m + n) where
  G := blockDiagMatrix D.G E.G
  isSymm := blockDiagMatrix_isSymm D.isSymm E.isSymm
  even_diag := blockDiagMatrix_even_diag D.even_diag E.even_diag
  det_ne_zero := by
    rw [blockDiagMatrix_det]
    exact mul_ne_zero D.det_ne_zero E.det_ne_zero

lemma sigPos_orth (D : EvenGram m) (E : EvenGram n) :
    (D.orth E).sigPos = D.sigPos + E.sigPos :=
  realSigPos_blockDiagMatrix D.G E.G

lemma sigNeg_orth (D : EvenGram m) (E : EvenGram n) :
    (D.orth E).sigNeg = D.sigNeg + E.sigNeg :=
  realSigNeg_blockDiagMatrix D.G E.G

theorem signature_orth (D : EvenGram m) (E : EvenGram n) :
    (D.orth E).signature = D.signature + E.signature :=
  realSignature_blockDiagMatrix D.G E.G

theorem signatureMod8_orth (D : EvenGram m) (E : EvenGram n) :
    (D.orth E).signatureMod8 = D.signatureMod8 + E.signatureMod8 := by
  rw [signatureMod8, signature_orth, signatureMod8, signatureMod8]
  push_cast
  ring

/-! #### Diagonal even Gram matrices -/

/-- The diagonal even Gram matrix `diag(w)` with all `w i` even and nonzero. -/
def diag (w : Fin n → ℤ) (heven : ∀ i, Even (w i)) (hne : ∀ i, w i ≠ 0) : EvenGram n where
  G := Matrix.diagonal w
  isSymm := Matrix.isSymm_diagonal w
  even_diag := fun i => by simpa [Matrix.diagonal_apply_eq] using heven i
  det_ne_zero := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hne i)

@[simp] lemma diag_G (w : Fin n → ℤ) (heven) (hne) :
    (diag w heven hne).G = Matrix.diagonal w := rfl

theorem diag_sigPos (w : Fin n → ℤ) (heven) (hne) :
    (diag w heven hne).sigPos = {i | 0 < w i}.ncard :=
  realSigPos_diagonal w

theorem diag_sigNeg (w : Fin n → ℤ) (heven) (hne) :
    (diag w heven hne).sigNeg = {i | w i < 0}.ncard :=
  realSigNeg_diagonal w

theorem diag_signature (w : Fin n → ℤ) (heven) (hne) :
    (diag w heven hne).signature =
      ({(i : Fin n) | 0 < w i}.ncard : ℤ) - ({(i : Fin n) | w i < 0}.ncard : ℤ) :=
  realSignature_diagonal w

theorem diag_signature_of_pos (w : Fin n → ℤ) (heven) (hne)
    (hw : ∀ i, 0 < w i) :
    (diag w heven hne).signature = n := by
  rw [diag_signature]
  have hpos : {i : Fin n | 0 < w i} = Set.univ := by
    ext i; simp [hw i]
  have hneg : {i : Fin n | w i < 0} = ∅ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact le_of_lt (hw i)
  rw [hpos, hneg, Set.ncard_univ, Set.ncard_empty]
  simp

/-- The rank-`r` lattice `A₁^r` with Gram matrix `diag(2,…,2)`. -/
def A1pow (r : ℕ) : EvenGram r :=
  diag (fun _ : Fin r => (2 : ℤ))
    (fun _ => by norm_num)
    (fun _ => by norm_num)

theorem A1pow_sigPos (r : ℕ) : (A1pow r).sigPos = r := by
  rw [A1pow, diag_sigPos]
  have h : {i : Fin r | 0 < (2 : ℤ)} = Set.univ := by
    ext i; simp
  rw [h, Set.ncard_univ]
  simp

theorem A1pow_sigNeg (r : ℕ) : (A1pow r).sigNeg = 0 := by
  rw [A1pow, diag_sigNeg]
  have h : {i : Fin r | (2 : ℤ) < 0} = ∅ := by
    ext i; simp
  rw [h, Set.ncard_empty]

theorem A1pow_signature (r : ℕ) : (A1pow r).signature = r := by
  rw [A1pow, diag_signature_of_pos]
  intro i
  norm_num

theorem A1pow_signatureMod8 (r : ℕ) : (A1pow r).signatureMod8 = (r : ZMod 8) := by
  rw [signatureMod8, A1pow_signature]
  simp

theorem diag_posDef (w : Fin n → ℤ) (heven : ∀ i, Even (w i)) (hne : ∀ i, w i ≠ 0)
    (hw : ∀ i, 0 < w i) : (realForm (diag w heven hne).G).PosDef :=
  realForm_diagonal_posDef w hw

theorem A1pow_posDef (r : ℕ) : (realForm (A1pow r).G).PosDef := by
  rw [A1pow]
  exact realForm_diagonal_posDef _ (fun _ => by norm_num)

theorem A1pow_signature_eq_rank (r : ℕ) : (A1pow r).signature = (r : ℤ) := by
  simpa using A1pow_signature r

theorem signatureMod8_of_posDef (D : EvenGram n) (hpos : (realForm D.G).PosDef) :
    D.signatureMod8 = (n : ZMod 8) := by
  rw [signatureMod8, signature_of_posDef D hpos]
  simp

theorem signature_orth_neg (D : EvenGram n) : (D.orth D.neg).signature = 0 := by
  rw [signature_orth, signature_neg]
  ring

theorem signatureMod8_orth_neg (D : EvenGram n) : (D.orth D.neg).signatureMod8 = 0 := by
  rw [signatureMod8, signature_orth_neg]
  simp

end EvenGram

/-! ### The rank-2 hyperbolic plane `U` -/

/-- The Gram matrix `[[0,2],[2,0]]` of the even hyperbolic plane `U`. -/
def U2mat : Matrix (Fin 2) (Fin 2) ℤ := !![0, 2; 2, 0]

lemma U2mat_isSymm : U2mat.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U2mat]

/-- The even hyperbolic plane as an `EvenGram`. -/
def U2 : EvenGram 2 where
  G := U2mat
  isSymm := U2mat_isSymm
  even_diag := by
    intro i
    fin_cases i <;> simp [U2mat]
  det_ne_zero := by
    norm_num [U2mat, Matrix.det_fin_two]

lemma realForm_U2_apply (v : Fin 2 → ℝ) :
    realForm U2mat v = 4 * v 0 * v 1 := by
  rw [realForm_apply]
  simp [Fin.sum_univ_two, U2mat]
  ring

/-- The change of variables `(x,y) ↦ (x+y, x-y)` diagonalising `U`. -/
def U2change : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]

lemma U2change_det : U2change.det ≠ 0 := by
  norm_num [U2change, Matrix.det_fin_two]

lemma realForm_U2_weighted (v : Fin 2 → ℝ) :
    weightedSumSquares ℝ (fun i : Fin 2 => if i = 0 then (1 : ℝ) else -1)
      (U2change.mulVec v) = realForm U2mat v := by
  rw [realForm_U2_apply]
  simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, U2change,
    dotProduct]
  ring

theorem realSigPos_U2mat : realSigPos U2mat = 1 := by
  have hinj : Function.Injective U2change.mulVecLin := Matrix.mulVec_injective_of_det_ne_zero U2change_det
  have hbij : Function.Bijective U2change.mulVecLin :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := LinearEquiv.ofBijective U2change.mulVecLin hbij
  have hEq : (realForm U2mat).Equivalent
      (weightedSumSquares ℝ (fun i : Fin 2 => if i = 0 then (1 : ℝ) else -1)) := by
    refine ⟨QuadraticMap.IsometryEquiv.mk e ?_⟩
    intro v
    change weightedSumSquares ℝ (fun i : Fin 2 => if i = 0 then (1 : ℝ) else -1)
      (U2change.mulVec v) = realForm U2mat v
    exact realForm_U2_weighted v
  rw [realSigPos, QuadraticMap.Equivalent.sigPos_eq hEq]
  have h := QuadraticForm.sigPos_weightedSumSquares (𝕜 := ℝ)
    (w := fun i : Fin 2 => if i = 0 then (1 : ℝ) else -1)
  rw [h]
  have hset : {i : Fin 2 | 0 < (if i = 0 then (1 : ℝ) else -1)} = {0} := by
    ext i; fin_cases i <;> simp
  rw [hset]
  simp

theorem realSigNeg_U2mat : realSigNeg U2mat = 1 := by
  have hinj : Function.Injective U2change.mulVecLin := Matrix.mulVec_injective_of_det_ne_zero U2change_det
  have hbij : Function.Bijective U2change.mulVecLin :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := LinearEquiv.ofBijective U2change.mulVecLin hbij
  have hEq : (realForm U2mat).Equivalent
      (weightedSumSquares ℝ (fun i : Fin 2 => if i = 0 then (1 : ℝ) else -1)) := by
    refine ⟨QuadraticMap.IsometryEquiv.mk e ?_⟩
    intro v
    change weightedSumSquares ℝ (fun i : Fin 2 => if i = 0 then (1 : ℝ) else -1)
      (U2change.mulVec v) = realForm U2mat v
    exact realForm_U2_weighted v
  rw [realSigNeg, QuadraticMap.Equivalent.sigNeg_eq hEq]
  have h := QuadraticForm.sigNeg_weightedSumSquares (𝕜 := ℝ)
    (w := fun i : Fin 2 => if i = 0 then (1 : ℝ) else -1)
  rw [h]
  have hset : {i : Fin 2 | (if i = 0 then (1 : ℝ) else -1) < 0} = {1} := by
    ext i; fin_cases i <;> simp
  rw [hset]
  simp

theorem signature_U2 : U2.signature = 0 := by
  simp [EvenGram.signature, U2, realSignature, realSigPos_U2mat, realSigNeg_U2mat]

end PaperA

#print axioms PaperA.realForm_apply
#print axioms PaperA.radical_realForm_eq_bot
#print axioms PaperA.realSigPos_add_realSigNeg
#print axioms PaperA.realSigPos_of_posDef
#print axioms PaperA.sigPos_prod
#print axioms PaperA.sigNeg_prod
#print axioms PaperA.realSignature_blockDiagMatrix
#print axioms PaperA.realSignature_congruence
#print axioms PaperA.realSignature_diagonal
#print axioms PaperA.EvenGram.sigPos_add_sigNeg
#print axioms PaperA.EvenGram.signature_congruence
#print axioms PaperA.EvenGram.signature_neg
#print axioms PaperA.EvenGram.signature_orth
#print axioms PaperA.EvenGram.signatureMod8_of_posDef
#print axioms PaperA.EvenGram.A1pow_signature
#print axioms PaperA.EvenGram.A1pow_signatureMod8
#print axioms PaperA.EvenGram.A1pow_posDef
#print axioms PaperA.realSigPos_U2mat
#print axioms PaperA.realSigNeg_U2mat
#print axioms PaperA.signature_U2

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

namespace PaperA

section Cardinality

variable {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}

lemma sum_over_K_cexp_polar (hq : IsQuadraticForm q) (K : AddSubgroup A) (x : A) :
    ∑ k : K, cexp (polar q x k.1) =
      if x ∈ perpSub q hq K then (Fintype.card K : ℂ) else 0 := by
  by_cases hx : x ∈ perpSub q hq K
  · rw [if_pos hx]
    have h1 : ∀ k : K, cexp (polar q x k.1) = 1 := by
      intro k; rw [hx k.1 k.2, cexp_zero]
    rw [Finset.sum_congr rfl (fun k _ => h1 k)]
    simp [Finset.sum_const, nsmul_eq_mul]
  · rw [if_neg hx]
    let φ : K →+ QZ := {
      toFun := fun k => polar q x k.1
      map_zero' := hq.polar_zero_right x
      map_add' := fun a b => hq.polar_add_right x a.1 b.1 }
    have hφ : φ ≠ 0 := by
      intro h
      apply hx
      intro k hk
      have := DFunLike.congr_fun h ⟨k, hk⟩
      simpa [φ] using this
    have := sum_cexp_addHom_eq_zero (A := K) hφ
    simpa [φ] using this

lemma sum_over_A_cexp_polar (hq : IsFiniteMetricGroup q) (K : AddSubgroup A) (k : K) :
    ∑ x : A, cexp (polar q x k.1) = if k.1 = 0 then (Fintype.card A : ℂ) else 0 := by
  by_cases hk : k.1 = 0
  · rw [if_pos hk]
    have h1 : ∀ x : A, cexp (polar q x k.1) = 1 := by
      intro x; rw [hk, hq.1.polar_zero_right, cexp_zero]
    rw [Finset.sum_congr rfl (fun x _ => h1 x)]
    simp [Finset.sum_const, nsmul_eq_mul]
  · rw [if_neg hk]
    let ψ : A →+ QZ := {
      toFun := fun x => polar q x k.1
      map_zero' := hq.1.polar_zero_left k.1
      map_add' := fun a b => hq.1.polar_add_left a b k.1 }
    have hψ : ψ ≠ 0 := by
      intro h
      apply hk
      apply hq.2 k.1
      intro y
      have hy := DFunLike.congr_fun h y
      simp only [ψ, AddMonoidHom.coe_mk, AddMonoidHom.zero_apply] at hy
      rw [hq.1.polar_symm]
      exact hy
    have := sum_cexp_addHom_eq_zero (A := A) hψ
    simpa [ψ] using this

/-- Double counting: for a non-degenerate finite metric group and any subgroup `K`,
`|K| · |K^⊥| = |A|`. -/
theorem card_mul_card_perp (hq : IsFiniteMetricGroup q) (K : AddSubgroup A) :
    Fintype.card K * Fintype.card (perpSub q hq.1 K) = Fintype.card A := by
  have h1 : ∑ x : A, ∑ k : K, cexp (polar q x k.1)
      = (Fintype.card (perpSub q hq.1 K) : ℂ) * (Fintype.card K : ℂ) := by
    rw [Finset.sum_congr rfl (fun x _ => sum_over_K_cexp_polar hq.1 K x)]
    have hsub : ∑ x : A, (if x ∈ perpSub q hq.1 K then (1 : ℂ) else 0)
        = (Fintype.card (perpSub q hq.1 K) : ℂ) := by
      let hF : Fintype (Subtype (fun x : A => x ∈ perpSub q hq.1 K)) := Fintype.ofFinite _
      rw [← Finset.sum_filter]
      rw [Finset.sum_subtype (F := hF) (p := fun x => x ∈ perpSub q hq.1 K)
        (Finset.univ.filter (fun x => x ∈ perpSub q hq.1 K))
        (fun x => by simp) (fun _ => (1 : ℂ))]
      simp [Finset.sum_const, nsmul_eq_mul]
    calc ∑ x : A, (if x ∈ perpSub q hq.1 K then (Fintype.card K : ℂ) else 0)
        = ∑ x : A, (Fintype.card K : ℂ) * (if x ∈ perpSub q hq.1 K then (1 : ℂ) else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          split_ifs <;> ring
      _ = (Fintype.card K : ℂ) * ∑ x : A, (if x ∈ perpSub q hq.1 K then (1 : ℂ) else 0) := by
          rw [Finset.mul_sum]
      _ = (Fintype.card K : ℂ) * (Fintype.card (perpSub q hq.1 K) : ℂ) := by rw [hsub]
      _ = (Fintype.card (perpSub q hq.1 K) : ℂ) * (Fintype.card K : ℂ) := by ring
  have h2 : ∑ x : A, ∑ k : K, cexp (polar q x k.1) = (Fintype.card A : ℂ) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun k _ => sum_over_A_cexp_polar hq K k)]
    rw [Finset.sum_eq_single (⟨0, K.zero_mem⟩ : K)]
    · simp
    · intro k _ hkne
      have hk : k.1 ≠ 0 := by intro h; exact hkne (Subtype.ext h)
      simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h3 : (Fintype.card (perpSub q hq.1 K) : ℂ) * (Fintype.card K : ℂ) = (Fintype.card A : ℂ) := by
    rw [← h1, h2]
  have h4 : Fintype.card (perpSub q hq.1 K) * Fintype.card K = Fintype.card A := by
    exact_mod_cast h3
  rw [mul_comm]
  exact h4

lemma card_subInPerp (hq : IsQuadraticForm q) {K : AddSubgroup A} (hK : IsIsotropic q K) :
    Fintype.card ↥(subInPerp hq hK) = Fintype.card K := by
  refine Fintype.card_congr ?_
  exact {
    toFun := fun x => ⟨x.1.1, x.2⟩
    invFun := fun k => ⟨⟨k.1, by intro k' hk'; exact hK.2 k.1 k.2 k' hk'⟩, k.2⟩
    left_inv := fun x => by apply Subtype.ext; rfl
    right_inv := fun k => by apply Subtype.ext; rfl }

lemma card_perp_eq_card_K_mul_quot (hq : IsQuadraticForm q) {K : AddSubgroup A} (hK : IsIsotropic q K) :
    Fintype.card (perpSub q hq K) = Fintype.card K * Fintype.card (quotPerp q hq hK) := by
  have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (s := subInPerp hq hK)
  simp only [Nat.card_eq_fintype_card] at h
  rw [card_subInPerp hq hK] at h
  rw [h, mul_comm]

/-- Cardinality identity behind condensation: `|A| = |K|² · |K^⊥/K|`. -/
theorem card_eq_sq_mul_card_quotPerp (hq : IsFiniteMetricGroup q) {K : AddSubgroup A}
    (hK : IsIsotropic q K) :
    Fintype.card A = Fintype.card K ^ 2 * Fintype.card (quotPerp q hq.1 hK) := by
  have h1 := card_mul_card_perp hq K
  have h2 := card_perp_eq_card_K_mul_quot hq.1 hK
  rw [h2] at h1
  rw [← h1]
  ring

/-- Phase invariance under condensation, unconditional form. -/
theorem hasPhase_condForm_iff (hq : IsFiniteMetricGroup q) {K : AddSubgroup A}
    (hK : IsIsotropic q K) (c : ZMod 8) :
    HasPhase q c ↔ HasPhase (formPerp q hq.1 hK) c :=
  hasPhase_quotPerp_iff hq.1 hK c (card_eq_sq_mul_card_quotPerp hq hK)

lemma le_perp_perp (hq : IsQuadraticForm q) (K : AddSubgroup A) :
    K ≤ perpSub q hq (perpSub q hq K) := by
  intro k hk x hx
  rw [hq.polar_symm]
  exact hx k hk

/-- Double orthogonal complement for a non-degenerate finite metric group. -/
theorem perp_perp_eq (hq : IsFiniteMetricGroup q) (K : AddSubgroup A) :
    perpSub q hq.1 (perpSub q hq.1 K) = K := by
  apply le_antisymm _ (le_perp_perp hq.1 K)
  have h1 := card_mul_card_perp hq K
  have h2 := card_mul_card_perp hq (perpSub q hq.1 K)
  have h2' := h2
  rw [mul_comm] at h2'
  have heq : Fintype.card K * Fintype.card (perpSub q hq.1 K)
      = Fintype.card (perpSub q hq.1 (perpSub q hq.1 K)) * Fintype.card (perpSub q hq.1 K) :=
    h1.trans h2'.symm
  have hpos : 0 < Fintype.card (perpSub q hq.1 K) := Fintype.card_pos
  have hcard : Fintype.card (perpSub q hq.1 (perpSub q hq.1 K)) = Fintype.card K := by
    have := Nat.eq_of_mul_eq_mul_right hpos heq
    exact this.symm
  let f : ↥K → ↥(perpSub q hq.1 (perpSub q hq.1 K)) :=
    fun k => ⟨k.1, le_perp_perp hq.1 K k.2⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun z : ↥(perpSub q hq.1 (perpSub q hq.1 K)) => z.1) h
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by rw [hcard]⟩
  intro x hx
  obtain ⟨k, hk⟩ := hbij.2 ⟨x, hx⟩
  have hkx : k.1 = x := congrArg Subtype.val hk
  rw [← hkx]
  exact k.2

lemma polar_formPerp_mk (hq : IsQuadraticForm q) {K : AddSubgroup A} (hK : IsIsotropic q K)
    (a b : ↥(perpSub q hq K)) :
    polar (formPerp q hq hK) (QuotientAddGroup.mk a) (QuotientAddGroup.mk b)
      = polar q a.1 b.1 := by
  rw [polar]
  change formPerp q hq hK (QuotientAddGroup.mk (a + b)) - formPerp q hq hK (QuotientAddGroup.mk a)
      - formPerp q hq hK (QuotientAddGroup.mk b) = polar q a.1 b.1
  rw [formPerp_mk, formPerp_mk, formPerp_mk]
  rw [polar]
  congr 2

/-- The induced form on `K^⊥/K` is non-degenerate when `q` is. -/
theorem isNonDegenerate_formPerp (hq : IsFiniteMetricGroup q) {K : AddSubgroup A}
    (hK : IsIsotropic q K) :
    IsNonDegenerate (formPerp q hq.1 hK) := by
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    have hmem : a.1 ∈ perpSub q hq.1 (perpSub q hq.1 K) := by
      intro y hy
      have h := hx (QuotientAddGroup.mk (⟨y, hy⟩ : ↥(perpSub q hq.1 K)))
      have h' : polar q a.1 (⟨y, hy⟩ : ↥(perpSub q hq.1 K)).1 = 0 := by
        rw [← polar_formPerp_mk hq.1 hK a ⟨y, hy⟩]
        exact h
      exact h'
    rw [perp_perp_eq hq K] at hmem
    exact (QuotientAddGroup.eq_zero_iff (N := subInPerp hq.1 hK) a).mpr hmem

theorem isFiniteMetricGroup_formPerp (hq : IsFiniteMetricGroup q) {K : AddSubgroup A}
    (hK : IsIsotropic q K) :
    IsFiniteMetricGroup (formPerp q hq.1 hK) :=
  ⟨formPerp_isQuadraticForm hq.1 hK, isNonDegenerate_formPerp hq hK⟩

end Cardinality

end PaperA

namespace PaperA

#print axioms PaperA.card_mul_card_perp
#print axioms PaperA.card_eq_sq_mul_card_quotPerp
#print axioms PaperA.hasPhase_condForm_iff
#print axioms PaperA.perp_perp_eq
#print axioms PaperA.isNonDegenerate_formPerp
#print axioms PaperA.isFiniteMetricGroup_formPerp

end PaperA

namespace PaperA

section LatticeC3

variable {n : ℕ} (D : EvenGram n)

/-- The preimage `M = π^{-1}(K)` of a subgroup `K ≤ A_L` under `π : ℤⁿ → A_L`
(in dual coordinates). -/
def overlatSub (K : AddSubgroup (discGroup D)) : AddSubgroup (Fin n → ℤ) where
  carrier := {v | QuotientAddGroup.mk v ∈ K}
  zero_mem' := by
    change QuotientAddGroup.mk (0 : Fin n → ℤ) ∈ K
    have h0 : QuotientAddGroup.mk (0 : Fin n → ℤ) = (0 : discGroup D) := rfl
    rw [h0]; exact K.zero_mem
  add_mem' := fun {a b} ha hb => by
    change QuotientAddGroup.mk (a + b) ∈ K
    rw [show QuotientAddGroup.mk (a + b) = QuotientAddGroup.mk a + QuotientAddGroup.mk b from rfl]
    exact K.add_mem ha hb
  neg_mem' := fun {a} ha => by
    change QuotientAddGroup.mk (-a) ∈ K
    rw [show QuotientAddGroup.mk (-a) = - QuotientAddGroup.mk a from rfl]
    exact K.neg_mem ha

@[simp] lemma mem_overlatSub {K : AddSubgroup (discGroup D)} {v : Fin n → ℤ} :
    v ∈ overlatSub D K ↔ QuotientAddGroup.mk v ∈ K := Iff.rfl

lemma discRel_le_overlatSub (K : AddSubgroup (discGroup D)) :
    discRel D ≤ overlatSub D K := by
  intro v hv
  change QuotientAddGroup.mk v ∈ K
  have h0 : QuotientAddGroup.mk v = 0 := (QuotientAddGroup.eq_zero_iff (N := discRel D) v).mpr hv
  rw [h0]; exact K.zero_mem

/-- `M = π^{-1}(K)` is even integral: `q(v) = ½ vᵀG⁻¹v` is an integer on `M`. -/
theorem overlatSub_isEven {K : AddSubgroup (discGroup D)} (hK : IsIsotropic (discForm D) K)
    {v : Fin n → ℤ} (hv : v ∈ overlatSub D K) : ∃ k : ℤ, D.qform v = k := by
  have hmem : QuotientAddGroup.mk v ∈ K := hv
  have h0 : discForm D (QuotientAddGroup.mk v) = 0 := hK.1 _ hmem
  rw [discForm_apply] at h0
  have h0' : (((D.qform v : ℚ) : ℝ) : QZ) = ((0 : ℝ) : QZ) := by simpa using h0
  obtain ⟨m, hm⟩ := (QZ.coe_eq_iff (((D.qform v : ℚ) : ℝ)) (0 : ℝ)).mp h0'
  refine ⟨m, ?_⟩
  have hm' : (m : ℝ) = ((D.qform v : ℚ) : ℝ) := by simpa using hm
  exact_mod_cast hm'.symm

/-- Index `[M:L] = |K|`: the quotient `M/L = π⁻¹(K)/L` is `K`. -/
theorem relIndex_discRel_overlatSub (K : AddSubgroup (discGroup D)) :
    (discRel D).relIndex (overlatSub D K) = Fintype.card K := by
  classical
  let φ : ↥(overlatSub D K) →+ ↥K := {
    toFun := fun x => ⟨QuotientAddGroup.mk x.1, x.2⟩
    map_zero' := by apply Subtype.ext; rfl
    map_add' := fun a b => by apply Subtype.ext; rfl }
  have hφ : Function.Surjective φ := by
    intro k
    obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (s := discRel D) k.1
    exact ⟨⟨v, by change QuotientAddGroup.mk v ∈ K; rw [hv]; exact k.2⟩,
      by apply Subtype.ext; exact hv⟩
  have hker : φ.ker = (discRel D).comap (overlatSub D K).subtype := by
    ext x
    constructor
    · intro hx
      have h : QuotientAddGroup.mk (s := discRel D) x.1 = 0 := by
        have := congrArg (fun z : ↥K => z.1) hx
        simpa [φ] using this
      exact (QuotientAddGroup.eq_zero_iff (N := discRel D) x.1).mp h
    · intro hx
      have h0 : QuotientAddGroup.mk (s := discRel D) x.1 = 0 :=
        (QuotientAddGroup.eq_zero_iff (N := discRel D) x.1).mpr hx
      apply Subtype.ext
      exact h0
  have hcard : Nat.card (↥(overlatSub D K) ⧸ φ.ker) = Nat.card ↥K :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ).toEquiv
  rw [AddSubgroup.relIndex, AddSubgroup.index]
  have hsub : (discRel D).addSubgroupOf (overlatSub D K) = φ.ker := hker.symm
  rw [hsub]
  rw [← Nat.card_eq_fintype_card]
  exact hcard

/-- The induced form on `M^∨/M`, identified with the form on `K^⊥/K`. -/
noncomputable def overlatticeForm {K : AddSubgroup (discGroup D)} (hK : IsIsotropic (discForm D) K) :=
  formPerp (discForm D) (isQuadraticForm_discForm D) hK

/-- C3 Gauss-sum identity for the lattice model:
`G(q_L) = [M:L] · G(q_M)`. -/
theorem gaussSum_discForm_eq_card_mul_overlatticeForm {K : AddSubgroup (discGroup D)}
    (hK : IsIsotropic (discForm D) K) :
    gaussSum (discForm D) = (Fintype.card K : ℂ) * gaussSum (overlatticeForm D hK) :=
  gaussSum_eq_card_mul_gaussSum_quot (isQuadraticForm_discForm D) hK

/-- C3 phase invariance for the lattice model: `c(L) = c(M)`. -/
theorem hasPhase_overlatticeForm_iff {K : AddSubgroup (discGroup D)}
    (hK : IsIsotropic (discForm D) K) (c : ZMod 8) :
    HasPhase (discForm D) c ↔ HasPhase (overlatticeForm D hK) c :=
  hasPhase_condForm_iff (discForm_isFiniteMetricGroup D) hK c

end LatticeC3

end PaperA

namespace PaperA

#print axioms PaperA.overlatSub
#print axioms PaperA.overlatSub_isEven
#print axioms PaperA.relIndex_discRel_overlatSub
#print axioms PaperA.gaussSum_discForm_eq_card_mul_overlatticeForm
#print axioms PaperA.hasPhase_overlatticeForm_iff

end PaperA

open Matrix

namespace PaperA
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

end PaperA
namespace PaperA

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

/-- The discriminant groups of `D` and `D.neg` are equal (same underlying subgroup). -/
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

/-- Negating the even lattice negates the discriminant form. -/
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

end PaperA
namespace PaperA

/-- Reindexing an even Gram matrix along an equivalence of finite index sets. -/
def EvenGram.reindex {n m : ℕ} (e : Fin n ≃ Fin m) (D : EvenGram n) : EvenGram m where
  G := Matrix.reindex e e D.G
  isSymm := by
    rw [Matrix.IsSymm]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact D.isSymm.apply (e.symm i) (e.symm j)
  even_diag := by
    intro i
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    exact D.even_diag (e.symm i)
  det_ne_zero := by
    rw [Matrix.det_reindex_self]
    exact D.det_ne_zero

namespace EvenGram

variable {n m : ℕ}

variable (D : EvenGram n) (E : EvenGram m)

lemma orth_Gq :
    (D.orth E).Gq = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks D.Gq (0 : Matrix (Fin n) (Fin m) ℚ) 0 E.Gq) := by
  ext i j
  simp only [EvenGram.Gq, EvenGram.orth, blockDiagMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.map_apply]
  rcases hi : finSumFinEquiv.symm i with a | a <;>
    rcases hj : finSumFinEquiv.symm j with b | b <;>
    simp [hi, hj]

lemma orth_Ginv :
    (D.orth E).Ginv = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks D.Ginv (0 : Matrix (Fin n) (Fin m) ℚ) 0 E.Ginv) := by
  unfold EvenGram.Ginv
  rw [D.orth_Gq]
  apply Matrix.inv_eq_left_inv
  set e := finSumFinEquiv
  set Binv : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℚ :=
    Matrix.fromBlocks D.Ginv (0 : Matrix (Fin n) (Fin m) ℚ) 0 E.Ginv
  set Bq : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℚ :=
    Matrix.fromBlocks D.Gq (0 : Matrix (Fin n) (Fin m) ℚ) 0 E.Gq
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

/-- The additive equivalence `(Fin (n+m) → ℤ) ≃+ (Fin n → ℤ) × (Fin m → ℤ)` used to
identify the discriminant group of an orthogonal sum with the product. -/
noncomputable def orthVecEquiv (n m : ℕ) :
    (Fin (n + m) → ℤ) ≃+ ((Fin n → ℤ) × (Fin m → ℤ)) :=
  (precompAddEquiv (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m)) ℤ).trans
    (sumArrowAddEquiv (Fin n) (Fin m) ℤ)

@[simp] lemma orthVecEquiv_apply_fst {n m : ℕ} (v : Fin (n + m) → ℤ) (i : Fin n) :
    (orthVecEquiv n m v).1 i = v (finSumFinEquiv (Sum.inl i)) := rfl

@[simp] lemma orthVecEquiv_apply_snd {n m : ℕ} (v : Fin (n + m) → ℤ) (j : Fin m) :
    (orthVecEquiv n m v).2 j = v (finSumFinEquiv (Sum.inr j)) := rfl

end PaperA
namespace PaperA

section ReindexVec

variable {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [Semiring R]

/-- Multiplication by a reindexed matrix, evaluated at a reindexed point. -/
lemma reindex_mulVec_apply (e : α ≃ β) (B : Matrix α α R) (y : β → R) (z : α) :
    (Matrix.reindex e e B).mulVec y (e z) = (B.mulVec (y ∘ e)) z := by
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  rw [← Equiv.sum_comp e (fun i : β => B (e.symm (e z)) (e.symm i) * y i)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

/-- Pairing a vector with a reindexed matrix times another vector. -/
lemma dotProduct_reindex_mulVec (e : α ≃ β) (B : Matrix α α R) (x y : β → R) :
    dotProduct x ((Matrix.reindex e e B).mulVec y) =
      dotProduct (x ∘ e) (B.mulVec (y ∘ e)) := by
  rw [dotProduct, dotProduct]
  rw [← Equiv.sum_comp e
    (fun i : β => x i * (Matrix.reindex e e B).mulVec y i)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Function.comp_apply, reindex_mulVec_apply]

/-- The pairing of two vectors against a block-diagonal matrix splits. -/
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

variable {n m : ℕ} (D : EvenGram n) (E : EvenGram m)

/-- The bilinear form of the orthogonal sum splits into the two summands. -/
lemma bform_orth (v w : Fin (n + m) → ℤ) :
    (D.orth E).bform v w =
      D.bform (orthVecEquiv n m v).1 (orthVecEquiv n m w).1 +
      E.bform (orthVecEquiv n m v).2 (orthVecEquiv n m w).2 := by
  rw [EvenGram.bform, EvenGram.bform, EvenGram.bform, D.orth_Ginv]
  rw [dotProduct_reindex_mulVec]
  have hcomp : ∀ v : Fin (n + m) → ℤ,
      zq v ∘ (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m)) =
        Sum.elim (zq (orthVecEquiv n m v).1) (zq (orthVecEquiv n m v).2) := by
    intro v
    funext s
    cases s with
    | inl i => simp [zq]
    | inr j => simp [zq]
  rw [hcomp v, hcomp w]
  rw [dotProduct_fromBlocks_diag_left]
  simp [Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- The quadratic form of the orthogonal sum splits into the two summands. -/
lemma qform_orth (v : Fin (n + m) → ℤ) :
    (D.orth E).qform v =
      D.qform (orthVecEquiv n m v).1 + E.qform (orthVecEquiv n m v).2 := by
  rw [EvenGram.qform, EvenGram.qform, EvenGram.qform, D.bform_orth]
  ring

end EvenGram

end PaperA
namespace PaperA

namespace EvenGram

variable {n m : ℕ} (D : EvenGram n) (E : EvenGram m)

/-- First component of `G u` for the orthogonal sum. -/
lemma orth_Gmul_fst (u : Fin (n + m) → ℤ) (i : Fin n) :
    ((D.orth E).Gmul u) (finSumFinEquiv (Sum.inl i)) =
      D.Gmul (orthVecEquiv n m u).1 i := by
  simp only [EvenGram.Gmul, EvenGram.orth, blockDiagMatrix]
  rw [reindex_mulVec_apply]
  rw [Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_inl]
  rfl

/-- Second component of `G u` for the orthogonal sum. -/
lemma orth_Gmul_snd (u : Fin (n + m) → ℤ) (j : Fin m) :
    ((D.orth E).Gmul u) (finSumFinEquiv (Sum.inr j)) =
      E.Gmul (orthVecEquiv n m u).2 j := by
  simp only [EvenGram.Gmul, EvenGram.orth, blockDiagMatrix]
  rw [reindex_mulVec_apply]
  rw [Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_inr]
  rfl

/-- The vector equivalence sends `G u` of the orthogonal sum to the pair of the
`G u` of the summands. -/
lemma orthVecEquiv_orth_Gmul (u : Fin (n + m) → ℤ) :
    orthVecEquiv n m ((D.orth E).Gmul u) =
      (D.Gmul (orthVecEquiv n m u).1, E.Gmul (orthVecEquiv n m u).2) := by
  apply Prod.ext
  · funext i
    rw [orthVecEquiv_apply_fst, orth_Gmul_fst]
  · funext j
    rw [orthVecEquiv_apply_snd, orth_Gmul_snd]

/-- The vector equivalence carries the relation `discRel` of the orthogonal sum
to the product of the relations of the summands. -/
lemma map_orthVecEquiv_discRel :
    AddSubgroup.map (orthVecEquiv n m).toAddMonoidHom (discRel (D.orth E)) =
      (discRel D).prod (discRel E) := by
  ext p
  rw [AddSubgroup.mem_map, AddSubgroup.mem_prod]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨u, rfl⟩ := (mem_discRel_iff _ v).mp hv
    constructor
    · rw [mem_discRel_iff]
      refine ⟨(orthVecEquiv n m u).1, ?_⟩
      funext i
      change D.Gmul (orthVecEquiv n m u).1 i =
        (orthVecEquiv n m ((D.orth E).Gmul u)).1 i
      rw [orthVecEquiv_apply_fst, orth_Gmul_fst]
    · rw [mem_discRel_iff]
      refine ⟨(orthVecEquiv n m u).2, ?_⟩
      funext j
      change E.Gmul (orthVecEquiv n m u).2 j =
        (orthVecEquiv n m ((D.orth E).Gmul u)).2 j
      rw [orthVecEquiv_apply_snd, orth_Gmul_snd]
  · rintro ⟨hp1, hp2⟩
    obtain ⟨u1, hu1⟩ := (mem_discRel_iff D _).mp hp1
    obtain ⟨u2, hu2⟩ := (mem_discRel_iff E _).mp hp2
    let u : Fin (n + m) → ℤ := (orthVecEquiv n m).symm (u1, u2)
    refine ⟨(D.orth E).Gmul u, (mem_discRel_iff _ _).mpr ⟨u, rfl⟩, ?_⟩
    change orthVecEquiv n m ((D.orth E).Gmul u) = p
    rw [orthVecEquiv_orth_Gmul]
    have hcomp : orthVecEquiv n m u = (u1, u2) :=
      (orthVecEquiv n m).apply_symm_apply (u1, u2)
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
    exact (ratQZ_add _ _).symm

end PaperA
namespace PaperA

lemma neg_det_natAbs {n : ℕ} (D : EvenGram n) :
    D.neg.G.det.natAbs = D.G.det.natAbs := by
  rw [EvenGram.neg, Matrix.det_neg]
  rw [Int.natAbs_mul]
  simp

lemma orth_det_natAbs {n m : ℕ} (D : EvenGram n) (E : EvenGram m) :
    (D.orth E).G.det.natAbs = D.G.det.natAbs * E.G.det.natAbs := by
  simp only [EvenGram.orth, blockDiagMatrix, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂,
    Int.natAbs_mul]

namespace EvenGram

variable {n : ℕ} (D : EvenGram n)

/-- Package the discriminant form of an even Gram matrix of 2-power order as a
finite metric 2-group. -/
noncomputable def toFMG2 (r : ℕ) (hdet : D.G.det.natAbs = 2 ^ r) : FMG2 where
  A := discGroup D
  addGroup := inferInstance
  fintype := instFintypeDiscGroup D
  q := discForm D
  hq := discForm_isFiniteMetricGroup D
  twoPow := ⟨r, by rw [card_discGroup_fintype D, hdet]⟩

end EvenGram

namespace W2

/-- The class of the discriminant form of an orthogonal sum is the sum of classes. -/
theorem mk_toFMG2_orth {n m r s : ℕ} (D : EvenGram n) (E : EvenGram m)
    (hD : D.G.det.natAbs = 2 ^ r) (hE : E.G.det.natAbs = 2 ^ s)
    (h : (D.orth E).G.det.natAbs = 2 ^ (r + s)) :
    W2.mk ((D.orth E).toFMG2 (r + s) h) =
      W2.mk (D.toFMG2 r hD) + W2.mk (E.toFMG2 s hE) := by
  rw [← W2.mk_orth]
  apply W2.mk_congr
  exact isometric_disc_orth D E

/-- The class of the discriminant form of the negated lattice is the negative class. -/
theorem mk_toFMG2_neg {n r : ℕ} (D : EvenGram n) (hD : D.G.det.natAbs = 2 ^ r)
    (h : D.neg.G.det.natAbs = 2 ^ r) :
    W2.mk (D.neg.toFMG2 r h) = - W2.mk (D.toFMG2 r hD) := by
  rw [← W2.mk_neg (D.toFMG2 r hD)]
  apply W2.mk_congr
  exact isometric_disc_neg D

end W2

end PaperA
namespace PaperA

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

end PaperA

namespace PaperA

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

/-- The rank-one even lattice with Gram matrix `(2^r)` has discriminant form
`C_r(1) = x² / 2^(r+1)` on `ℤ/2^r`. -/
theorem isometric_disc_gramPow2 (r : ℕ) (hr : 1 ≤ r) :
    Isometric (discForm (gramPow2 r hr)) (FMG2.C r 1 hr (by decide)).q := by
  refine ⟨gramPow2.equivZMod r hr, ?_⟩
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ v =>
    rw [gramPow2.equivZMod_apply, discForm_apply, gramPow2.qform_eq]
    change Block2.form (.C r 1) (((v 0 : ℤ) : ZMod (2 ^ r))) =
      ratQZ (((v 0 : ℤ) ^ 2 : ℚ) / ((2 : ℚ) ^ (r + 1)))
    rw [show Block2.form (.C r 1) = Cform r 1 from (Cform_eq_form r 1).symm]
    simp only [Cform]
    have hR : (((v 0 : ℚ)) ^ 2 / ((2 : ℚ) ^ (r + 1))) =
        (((((v 0 : ℤ) ^ 2 : ℤ)) : ℚ) / ((2 : ℚ) ^ (r + 1))) := by
      push_cast
      ring
    rw [hR, ratQZ_div_two_pow]
    rw [QZ.coe_div_two_pow_eq_iff (K := r + 1)]
    have hsq := sq_eq_sq_of_zmod_eq (r := r) hr (a := v 0)
      (z := ((v 0 : ℤ) : ZMod (2 ^ r))) (by push_cast; ring)
    simpa using hsq.symm

end PaperA
namespace PaperA

lemma gramPow2_det_eq (r : ℕ) (hr : 1 ≤ r) : (gramPow2 r hr).G.det = (2 : ℤ) ^ r := by
  rw [Matrix.det_fin_one]
  simp [gramPow2]

lemma gramPow2_det_natAbs (r : ℕ) (hr : 1 ≤ r) :
    (gramPow2 r hr).G.det.natAbs = 2 ^ r := by
  rw [gramPow2_det_eq, Int.natAbs_pow]
  norm_num

/-- The discriminant form of the rank-one lattice `(2^r)` represents the class of
`C_r(1)` in `W_pt(2)`. -/
theorem W2.mk_gramPow2_eq (r : ℕ) (hr : 1 ≤ r) :
    W2.mk ((gramPow2 r hr).toFMG2 r (gramPow2_det_natAbs r hr)) =
      W2.mk (FMG2.C r 1 hr (by decide)) := by
  apply W2.mk_congr
  exact isometric_disc_gramPow2 r hr

/-- The class `u = C_1(1)` is the discriminant form of the `A₁` lattice (Gram matrix `[2]`). -/
theorem W2.mk_gramPow2_one :
    W2.mk ((gramPow2 1 (by norm_num)).toFMG2 1 (gramPow2_det_natAbs 1 (by norm_num))) = u := by
  rw [W2.mk_gramPow2_eq 1 (by norm_num)]
  rfl

/-- The class `v = C_2(1)` is the discriminant form of the rank-one even lattice
with Gram matrix `[4]`. -/
theorem W2.mk_gramPow2_two :
    W2.mk ((gramPow2 2 (by norm_num)).toFMG2 2 (gramPow2_det_natAbs 2 (by norm_num))) = v := by
  rw [W2.mk_gramPow2_eq 2 (by norm_num)]
  rfl

end PaperA
namespace PaperA

/-! ## Basic `Isometric` API -/

section IsometricAPI

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

lemma Isometric.refl (q : A → QZ) : Isometric q q :=
  ⟨AddEquiv.refl A, fun x => rfl⟩

lemma Isometric.symm {q : A → QZ} {q' : B → QZ} (h : Isometric q q') : Isometric q' q := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun y => ?_⟩
  have h := he (e.symm y)
  simpa using h.symm

lemma Isometric.trans {q : A → QZ} {q' : B → QZ} {q'' : C → QZ}
    (h₁ : Isometric q q') (h₂ : Isometric q' q'') : Isometric q q'' := by
  obtain ⟨e₁, h₁⟩ := h₁
  obtain ⟨e₂, h₂⟩ := h₂
  refine ⟨e₁.trans e₂, fun x => ?_⟩
  rw [AddEquiv.trans_apply, h₂, h₁]

end IsometricAPI

lemma isometric_neg_congr {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {q : A → QZ} {q' : B → QZ} (h : Isometric q q') :
    Isometric (fun x => - q x) (fun y => - q' y) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun x => ?_⟩
  change - q' (e x) = - q x
  rw [he x]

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

/-- An additive equivalence between subsingleton groups and `PUnit`. -/
noncomputable def subsingletonAddEquivPUnit {G : Type*} [AddCommGroup G] [Subsingleton G] :
    G ≃+ PUnit where
  toFun := fun _ => PUnit.unit
  invFun := fun _ => 0
  left_inv := fun x => Subsingleton.elim _ _
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl

/-- An even Gram matrix with determinant `±1` has trivial discriminant form, hence
zero class in `W_pt(2)`. -/
theorem W2.mk_toFMG2_eq_zero_of_det_one {n : ℕ} (D : EvenGram n)
    (hdet : D.G.det.natAbs = 1) :
    W2.mk (D.toFMG2 0 (by rw [hdet]; norm_num)) = 0 := by
  have hcard : Fintype.card (discGroup D) = 1 := by
    rw [card_discGroup_fintype D, hdet]
  haveI : Subsingleton (discGroup D) :=
    Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hiso : Isometric (discForm D) FMG2.zero.q := by
    refine ⟨subsingletonAddEquivPUnit, fun x => ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    subst hx
    change (0 : QZ) = discForm D 0
    exact (isQuadraticForm_discForm D).map_zero.symm
  rw [W2.mk_congr hiso, W2.mk_zero]

/-- `k = v - u` is realised by the discriminant form of the orthogonal sum of the
rank-one lattices `(4)` and `-(2)`, of determinant `8`. -/
theorem W2.mk_gramPow2_orth_neg_eq_k :
    W2.mk (((gramPow2 2 (by norm_num)).orth (gramPow2 1 (by norm_num)).neg).toFMG2 3
      (by
        rw [orth_det_natAbs, gramPow2_det_natAbs 2 (by norm_num), neg_det_natAbs,
          gramPow2_det_natAbs 1 (by norm_num)]
        decide)) = k := by
  have h1 : 1 ≤ 1 := by norm_num
  have h2 : 1 ≤ 2 := by norm_num
  set D := gramPow2 2 h2
  set E := (gramPow2 1 h1).neg
  have hD : D.G.det.natAbs = 2 ^ 2 := gramPow2_det_natAbs 2 h2
  have hE0 : (gramPow2 1 h1).G.det.natAbs = 2 ^ 1 := gramPow2_det_natAbs 1 h1
  have hE : E.G.det.natAbs = 2 ^ 1 := by
    change (gramPow2 1 h1).neg.G.det.natAbs = 2 ^ 1
    rw [neg_det_natAbs, hE0]
  have hDE : (D.orth E).G.det.natAbs = 2 ^ (2 + 1) := by
    rw [orth_det_natAbs, hD, hE]
    decide
  have horth := W2.mk_toFMG2_orth D E hD hE hDE
  have hneg := W2.mk_toFMG2_neg (gramPow2 1 h1) hE0 hE
  have hu := W2.mk_gramPow2_one
  have hv := W2.mk_gramPow2_two
  rw [horth, hneg]
  change W2.mk (D.toFMG2 2 hD) + (- W2.mk ((gramPow2 1 h1).toFMG2 1 hE0)) = k
  rw [show W2.mk (D.toFMG2 2 hD) = v from by
        dsimp [D]; exact W2.mk_gramPow2_two]
  rw [show W2.mk ((gramPow2 1 h1).toFMG2 1 hE0) = u from W2.mk_gramPow2_one]
  unfold k
  exact (sub_eq_add_neg v u).symm

end PaperA

namespace PaperA

lemma W2.mk_toFMG2_congr {n : ℕ} {D E : EvenGram n} {r : ℕ}
    (hD : D.G.det.natAbs = 2 ^ r) (hE : E.G.det.natAbs = 2 ^ r)
    (h : Isometric (discForm D) (discForm E)) :
    W2.mk (D.toFMG2 r hD) = W2.mk (E.toFMG2 r hE) :=
  W2.mk_congr h

/-- An even Gram matrix whose discriminant form admits a Lagrangian subgroup
represents `0` in `W_pt(2)`. -/
theorem W2.mk_toFMG2_eq_zero_of_lagrangian {n r : ℕ} (D : EvenGram n)
    (hD : D.G.det.natAbs = 2 ^ r) (L : AddSubgroup (discGroup D))
    (hL : IsLagrangian (discForm D) L) :
    W2.mk (D.toFMG2 r hD) = 0 :=
  W2.mk_metabolic ⟨L, hL⟩

end PaperA
namespace PaperA

#print axioms PaperA.isometric_disc_neg
#print axioms PaperA.isometric_disc_orth
#print axioms PaperA.EvenGram.toFMG2
#print axioms PaperA.W2.mk_toFMG2_orth
#print axioms PaperA.W2.mk_toFMG2_neg
#print axioms PaperA.isometric_disc_gramPow2
#print axioms PaperA.W2.mk_gramPow2_eq
#print axioms PaperA.W2.mk_gramPow2_one
#print axioms PaperA.W2.mk_gramPow2_two
#print axioms PaperA.W2.mk_gramPow2_orth_neg_eq_k
#print axioms PaperA.W2.mk_toFMG2_eq_zero_of_det_one
#print axioms PaperA.W2.mk_toFMG2_eq_zero_of_lagrangian
#print axioms PaperA.W2.mk_toFMG2_congr

end PaperA

namespace PaperA

open scoped Classical

/-- A class wrapper around `IsIsotropic` so that instance search can use an
isotropy hypothesis (the overlattice quotient is finite only when `K` is isotropic). -/
class IsIso {A : Type*} [AddCommGroup A] (q : A → QZ) (K : AddSubgroup A) : Prop where
  out : IsIsotropic q K

/-- An integer, viewed in `ℝ/ℤ`, is zero. -/
lemma QZ.coe_rat_int (k : ℤ) : (((k : ℚ) : ℝ) : QZ) = 0 := by
  have h2 : (((k : ℚ) : ℝ) : QZ) = ((0 : ℝ) : QZ) := by
    exact (QZ.coe_eq_iff _ _).mpr ⟨k, by push_cast; ring⟩
  simpa using h2

namespace EvenGram

variable {n : ℕ} (D : EvenGram n)

variable {n : ℕ} (D : EvenGram n)

/-- The dual lattice, in dual coordinates, of a subgroup `H ≤ ℤⁿ`:
`v ∈ H^⊥ ↔ b(v,w) ∈ ℤ` for all `w ∈ H`. -/
def Hperp (H : AddSubgroup (Fin n → ℤ)) : AddSubgroup (Fin n → ℤ) where
  carrier := {v | ∀ w ∈ H, ∃ k : ℤ, D.bform v w = k}
  zero_mem' := by
    intro w _
    exact ⟨0, by simp [D.bform_zero_left]⟩
  add_mem' := by
    intro v v' hv hv' w hw
    obtain ⟨k1, hk1⟩ := hv w hw
    obtain ⟨k2, hk2⟩ := hv' w hw
    refine ⟨k1 + k2, ?_⟩
    rw [D.bform_add_left, hk1, hk2]
    push_cast
    ring
  neg_mem' := by
    intro v hv w hw
    obtain ⟨k, hk⟩ := hv w hw
    refine ⟨-k, ?_⟩
    rw [D.bform_neg_left, hk]
    push_cast
    ring

@[simp] lemma mem_Hperp_iff {H : AddSubgroup (Fin n → ℤ)} {v : Fin n → ℤ} :
    v ∈ D.Hperp H ↔ ∀ w ∈ H, ∃ k : ℤ, D.bform v w = k := by
  change v ∈ {v : Fin n → ℤ | ∀ w ∈ H, ∃ k : ℤ, D.bform v w = k} ↔ _
  exact Iff.rfl

/-- An overlattice in dual coordinates is even if `q(v) ∈ ℤ` for all `v ∈ H`. -/
def IsEvenOverlattice (H : AddSubgroup (Fin n → ℤ)) : Prop :=
  ∀ v ∈ H, ∃ k : ℤ, D.qform v = k

/-- For an even overlattice `H`, its elements pair integrally. -/
lemma bform_int_of_even {H : AddSubgroup (Fin n → ℤ)} (hHeven : D.IsEvenOverlattice H)
    {v w : Fin n → ℤ} (hv : v ∈ H) (hw : w ∈ H) :
    ∃ k : ℤ, D.bform v w = k := by
  obtain ⟨k1, hk1⟩ := hHeven (v + w) (H.add_mem hv hw)
  obtain ⟨k2, hk2⟩ := hHeven v hv
  obtain ⟨k3, hk3⟩ := hHeven w hw
  refine ⟨k1 - k2 - k3, ?_⟩
  have h := D.qform_add v w
  rw [hk1, hk2, hk3] at h
  have h' : (k1 : ℚ) = (k2 : ℚ) + (k3 : ℚ) + D.bform v w := h
  push_cast
  linarith

lemma le_Hperp_of_even {H : AddSubgroup (Fin n → ℤ)} (hHeven : D.IsEvenOverlattice H) :
    H ≤ D.Hperp H := by
  intro v hv
  rw [D.mem_Hperp_iff]
  intro w hw
  exact D.bform_int_of_even hHeven hv hw

/-- A class in `A_L` has `q = 0` iff its dual-coordinate representative has integer `qform`. -/
lemma qform_int_of_discForm_mk_eq_zero {v : Fin n → ℤ}
    (h : (discForm D) (QuotientAddGroup.mk v) = 0) :
    ∃ k : ℤ, D.qform v = k := by
  rw [discForm_mk D] at h
  unfold discFormQ at h
  have h' : (((D.qform v : ℚ) : ℝ) : QZ) = (((0 : ℚ) : ℝ) : QZ) := by simpa using h
  rw [QZ.coe_eq_iff] at h'
  obtain ⟨k, hk⟩ := h'
  refine ⟨k, ?_⟩
  have hk' : (k : ℝ) = ((D.qform v : ℚ) : ℝ) := by simpa using hk
  exact_mod_cast hk'.symm

/-- The discriminant form on `H^⊥/H` induced by `q_L` on an even overlattice. -/
noncomputable def overlatticeForm (H : AddSubgroup (Fin n → ℤ))
    (hHeven : D.IsEvenOverlattice H) :
    (D.Hperp H) ⧸ H.comap (D.Hperp H).subtype → QZ :=
  fun x => Quotient.liftOn' x (fun y : D.Hperp H => (((D.qform y.val : ℚ) : ℝ) : QZ))
    (by
      intro a b hab
      have hrel : -a + b ∈ H.comap (D.Hperp H).subtype :=
        QuotientAddGroup.leftRel_apply.mp hab
      have hk : -a.val + b.val ∈ H := hrel
      have hb : b.val = a.val + (-a.val + b.val) := by abel
      have h1 := D.qform_add a.val (-a.val + b.val)
      obtain ⟨k1, hk1⟩ := hHeven _ hk
      obtain ⟨k2, hk2⟩ := (D.mem_Hperp_iff.mp a.2) _ hk
      rw [hb, h1, hk1, hk2, QZ.coe_eq_iff]
      refine ⟨-(k1 + k2), ?_⟩
      push_cast
      ring)

@[simp] lemma overlatticeForm_mk (H : AddSubgroup (Fin n → ℤ))
    (hHeven : D.IsEvenOverlattice H) (x : D.Hperp H) :
    D.overlatticeForm H hHeven (QuotientAddGroup.mk x) =
      (((D.qform x.val : ℚ) : ℝ) : QZ) := rfl

end EvenGram

/-- Normalised Gauss sums agree under condensation: `τ(q) = τ(q_{K^⊥/K})`. -/
theorem tau_formPerp_eq {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hq : IsFiniteMetricGroup q) {K : AddSubgroup A} (hK : IsIsotropic q K) :
    tau q = tau (formPerp q hq.1 hK) := by
  have hcard : Fintype.card A = Fintype.card K ^ 2 * Fintype.card (quotPerp q hq.1 hK) :=
    card_eq_sq_mul_card_quotPerp hq hK
  have hA : (Fintype.card A : ℝ) =
      (Fintype.card (quotPerp q hq.1 hK) : ℝ) * (Fintype.card K : ℝ) ^ 2 := by
    rw [hcard]; push_cast; ring
  have hsqrtA : Real.sqrt (Fintype.card A : ℝ) =
      Real.sqrt (Fintype.card (quotPerp q hq.1 hK) : ℝ) * (Fintype.card K : ℝ) := by
    rw [hA, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hKne : ((Fintype.card K : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := K))
  have hBne : ((Real.sqrt (Fintype.card (quotPerp q hq.1 hK) : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have hpos : 0 < (Fintype.card (quotPerp q hq.1 hK) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := quotPerp q hq.1 hK)
    have hsq : 0 < Real.sqrt (Fintype.card (quotPerp q hq.1 hK) : ℝ) := Real.sqrt_pos.mpr hpos
    exact_mod_cast hsq.ne'
  rw [tau, tau, gaussSum_eq_card_mul_gaussSum_quot (q := q) (hq := hq.1) hK]
  have hsqrtA_C : ((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ) =
      ((Real.sqrt (Fintype.card (quotPerp q hq.1 hK) : ℝ) : ℝ) : ℂ) * (Fintype.card K : ℂ) := by
    rw [hsqrtA]
    push_cast
    rfl
  rw [hsqrtA_C]
  field_simp [hKne, hBne]

namespace EvenGram

variable {n : ℕ} (D : EvenGram n)

/-- The subgroup `π⁻¹(K) ≤ ℤⁿ` in dual coordinates. -/
def preimageSubgroup (K : AddSubgroup (discGroup D)) : AddSubgroup (Fin n → ℤ) :=
  K.comap (QuotientAddGroup.mk' (discRel D))

@[simp] lemma mem_preimageSubgroup_iff (K : AddSubgroup (discGroup D)) (v : Fin n → ℤ) :
    v ∈ D.preimageSubgroup K ↔ (QuotientAddGroup.mk v : (discGroup D)) ∈ K := by
  rw [preimageSubgroup, AddSubgroup.mem_comap, QuotientAddGroup.mk'_apply]

lemma discRel_le_preimageSubgroup (K : AddSubgroup (discGroup D)) :
    (discRel D) ≤ D.preimageSubgroup K := by
  intro v hv
  rw [D.mem_preimageSubgroup_iff]
  have h0 : (QuotientAddGroup.mk v : (discGroup D)) = 0 := (QuotientAddGroup.eq_zero_iff v).mpr hv
  rw [h0]
  exact K.zero_mem

/-- The preimage of an isotropic subgroup is an even overlattice. -/
lemma preimageSubgroup_isEven {K : AddSubgroup (discGroup D)}
    (hK : IsIsotropic (discForm D) K) : D.IsEvenOverlattice (D.preimageSubgroup K) := by
  intro v hv
  have hk : (QuotientAddGroup.mk v : (discGroup D)) ∈ K := (D.mem_preimageSubgroup_iff K v).mp hv
  exact D.qform_int_of_discForm_mk_eq_zero (hK.1 _ hk)

/-- The equivalence `H^⊥/H ≃ K^⊥/K` for `H = π⁻¹(K)`. -/
lemma mem_Hperp_preimage_iff (K : AddSubgroup (discGroup D)) (v : Fin n → ℤ) :
    v ∈ D.Hperp (D.preimageSubgroup K) ↔
      (QuotientAddGroup.mk v : (discGroup D)) ∈
        perpSub (discForm D) (isQuadraticForm_discForm D) K := by
  constructor
  · intro hv
    rw [mem_perpSub]
    intro k hk
    obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective k
    subst hw
    have hwH : w ∈ D.preimageSubgroup K := (D.mem_preimageSubgroup_iff K w).mpr hk
    obtain ⟨m, hm⟩ := (D.mem_Hperp_iff.mp hv) w hwH
    rw [polar_discForm_mk D]
    have hQ : (D.bform v w : ℚ) = (m : ℚ) := hm
    rw [hQ]
    exact QZ.coe_rat_int m
  · intro hv w hw
    have hkw : (QuotientAddGroup.mk w : (discGroup D)) ∈ K :=
      (D.mem_preimageSubgroup_iff K w).mp hw
    have h0 := (mem_perpSub.mp hv) _ hkw
    rw [polar_discForm_mk D] at h0
    have h0' : (((D.bform v w : ℚ) : ℝ) : QZ) = (((0 : ℚ) : ℝ) : QZ) := by
      simpa using h0
    rw [QZ.coe_eq_iff] at h0'
    obtain ⟨m, hm⟩ := h0'
    refine ⟨m, ?_⟩
    have hm' : (m : ℝ) = ((D.bform v w : ℚ) : ℝ) := by simpa using hm
    exact_mod_cast hm'.symm

/-- The map `H^⊥ → K^⊥`, `v ↦ [v]`. -/
noncomputable def HperpToOrth (K : AddSubgroup (discGroup D)) :
    D.Hperp (D.preimageSubgroup K) →+ perpSub (discForm D) (isQuadraticForm_discForm D) K where
  toFun v := ⟨QuotientAddGroup.mk v.val, (D.mem_Hperp_preimage_iff K v.val).mp v.2⟩
  map_zero' := by
    apply Subtype.ext
    simp
  map_add' := by
    intro a b
    apply Subtype.ext
    simp [QuotientAddGroup.mk_add]

/-- The quotient map `H^⊥/H → K^⊥/K`. -/
noncomputable def overlatticeQuotientMap (K : AddSubgroup (discGroup D))
    (hK : IsIsotropic (discForm D) K) :
    (D.Hperp (D.preimageSubgroup K)) ⧸
        (D.preimageSubgroup K).comap (D.Hperp (D.preimageSubgroup K)).subtype →+
      quotPerp (discForm D) (isQuadraticForm_discForm D) hK :=
  QuotientAddGroup.lift ((D.preimageSubgroup K).comap (D.Hperp (D.preimageSubgroup K)).subtype)
    ((QuotientAddGroup.mk' (subInPerp (isQuadraticForm_discForm D) hK)).comp
      (D.HperpToOrth K))
    (by
      intro x hx
      -- x ∈ H ≺ and x ∈ Hperp
      have hxH : x.val ∈ D.preimageSubgroup K := hx
      have hmk : (QuotientAddGroup.mk x.val : (discGroup D)) ∈ K :=
        (D.mem_preimageSubgroup_iff K x.val).mp hxH
      -- show the class of φ x in K^⊥/K is zero
      rw [AddMonoidHom.mem_ker]
      change (QuotientAddGroup.mk' (subInPerp (isQuadraticForm_discForm D) hK))
        (D.HperpToOrth K x) = 0
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact hmk)

/-- The additive equivalence `H^⊥/H ≃+ K^⊥/K` for `H = π⁻¹(K)`. -/
noncomputable def overlatticeEquiv (K : AddSubgroup (discGroup D))
    (hK : IsIsotropic (discForm D) K) :
    (D.Hperp (D.preimageSubgroup K)) ⧸
        (D.preimageSubgroup K).comap (D.Hperp (D.preimageSubgroup K)).subtype ≃+
      quotPerp (discForm D) (isQuadraticForm_discForm D) hK := by
  refine AddEquiv.ofBijective (D.overlatticeQuotientMap K hK) ⟨?_, ?_⟩
  · -- injective
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using QuotientAddGroup.induction_on with
    | _ v =>
      rw [QuotientAddGroup.eq_zero_iff]
      have hx0 : D.overlatticeQuotientMap K hK (QuotientAddGroup.mk v) = 0 := hx
      rw [overlatticeQuotientMap, QuotientAddGroup.lift_mk] at hx0
      change (QuotientAddGroup.mk' (subInPerp (isQuadraticForm_discForm D) hK))
        (D.HperpToOrth K v) = 0 at hx0
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hx0
      exact (D.mem_preimageSubgroup_iff K v.val).mpr hx0
  · -- surjective
    intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective x.val
    have hvperp : v ∈ D.Hperp (D.preimageSubgroup K) := by
      rw [D.mem_Hperp_preimage_iff, hv]
      exact x.2
    refine ⟨QuotientAddGroup.mk ⟨v, hvperp⟩, ?_⟩
    rw [overlatticeQuotientMap, QuotientAddGroup.lift_mk]
    change (QuotientAddGroup.mk' (subInPerp (isQuadraticForm_discForm D) hK))
      (D.HperpToOrth K ⟨v, hvperp⟩) = QuotientAddGroup.mk x
    rw [QuotientAddGroup.mk'_apply]
    congr 1
    apply Subtype.ext
    exact hv


noncomputable instance overlatticePreimageFintype (K : AddSubgroup (discGroup D))
    [IsIso (discForm D) K] :
    Fintype ((D.Hperp (D.preimageSubgroup K)) ⧸
      (D.preimageSubgroup K).comap (D.Hperp (D.preimageSubgroup K)).subtype) :=
  Fintype.ofEquiv (quotPerp (discForm D) (isQuadraticForm_discForm D) (IsIso.out))
    (D.overlatticeEquiv K IsIso.out).toEquiv.symm

/-- The equivalence identifies the double-dual form with the overlattice form. -/
lemma condForm_overlatticeEquiv (K : AddSubgroup (discGroup D))
    (hK : IsIsotropic (discForm D) K) :
    ∀ x, formPerp (discForm D) (isQuadraticForm_discForm D) hK (D.overlatticeEquiv K hK x) =
      D.overlatticeForm (D.preimageSubgroup K) (D.preimageSubgroup_isEven hK) x := by
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ v =>
    have he : D.overlatticeEquiv K hK (QuotientAddGroup.mk v) =
        QuotientAddGroup.mk (D.HperpToOrth K v) := by
      change D.overlatticeQuotientMap K hK (QuotientAddGroup.mk v) = _
      rw [overlatticeQuotientMap, QuotientAddGroup.lift_mk]
      change (QuotientAddGroup.mk' (subInPerp (isQuadraticForm_discForm D) hK))
        (D.HperpToOrth K v) = QuotientAddGroup.mk (D.HperpToOrth K v)
      rw [QuotientAddGroup.mk'_apply]
    rw [he, formPerp_mk, D.overlatticeForm_mk]
    rfl

/-- **Theorem C3 (isometry part)**: `M^∨/M ≅ K^⊥/K` isometric for the induced form. -/
theorem isometric_overlatticeForm_condForm (K : AddSubgroup (discGroup D))
    (hK : IsIsotropic (discForm D) K) :
    Isometric (D.overlatticeForm (D.preimageSubgroup K) (D.preimageSubgroup_isEven hK))
      (formPerp (discForm D) (isQuadraticForm_discForm D) hK) :=
  ⟨D.overlatticeEquiv K hK, D.condForm_overlatticeEquiv K hK⟩

/-- **Theorem C3 (Gauss-sum part)**: `G(q_L) = |K| · G(q_M)`. -/
theorem gaussSum_discForm_eq_card_mul_overlatticeForm {K : AddSubgroup (discGroup D)}
    [IsIso (discForm D) K] :
    gaussSum (discForm D) = (Nat.card K : ℂ) *
      gaussSum (D.overlatticeForm (D.preimageSubgroup K)
        (D.preimageSubgroup_isEven (IsIso.out (q := discForm D) (K := K)))) := by
  have hK : IsIsotropic (discForm D) K := IsIso.out
  rw [gaussSum_eq_card_mul_gaussSum_quot (q := (discForm D))
    (hq := (discForm_isFiniteMetricGroup D).1) hK]
  rw [Nat.card_eq_fintype_card]
  congr 1
  exact gaussSum_congr (D.overlatticeEquiv K hK) (D.condForm_overlatticeEquiv K hK)

/-- The subgroup of `A_L` generated by an overlattice `H ≤ ℤⁿ`. -/
def imageSubgroup (H : AddSubgroup (Fin n → ℤ)) : AddSubgroup (discGroup D) :=
  H.map (QuotientAddGroup.mk' (discRel D))

lemma mem_imageSubgroup_iff (H : AddSubgroup (Fin n → ℤ)) (x : (discGroup D)) :
    x ∈ D.imageSubgroup H ↔ ∃ h ∈ H, (QuotientAddGroup.mk h : (discGroup D)) = x := by
  rw [imageSubgroup, AddSubgroup.mem_map]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h, hh, by rw [QuotientAddGroup.mk'_apply]⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h, hh, by rw [QuotientAddGroup.mk'_apply]⟩


/-- **Converse of Theorem C3**: an even overlattice gives an isotropic subgroup `K`, with
`H = π⁻¹(K)`. -/
theorem imageSubgroup_isisotropic {H : AddSubgroup (Fin n → ℤ)}
    (hHeven : D.IsEvenOverlattice H) :
    IsIsotropic (discForm D) (D.imageSubgroup H) := by
  have hzero : ∀ k ∈ D.imageSubgroup H, discForm D k = 0 := by
    intro k hk
    rw [D.mem_imageSubgroup_iff] at hk
    obtain ⟨h, hh, rfl⟩ := hk
    rw [discForm_mk D]
    change (((D.qform h : ℚ) : ℝ) : QZ) = 0
    obtain ⟨m, hm⟩ := hHeven h hh
    rw [show (D.qform h : ℚ) = (m : ℚ) from hm]
    exact QZ.coe_rat_int m
  exact ⟨hzero, fun k hk k' hk' => by
    rw [polar, hzero k hk, hzero k' hk', hzero (k + k') ((D.imageSubgroup H).add_mem hk hk')]
    simp⟩

theorem preimageSubgroup_imageSubgroup {H : AddSubgroup (Fin n → ℤ)}
    (hRel : (discRel D) ≤ H) :
    D.preimageSubgroup (D.imageSubgroup H) = H := by
  ext v
  rw [D.mem_preimageSubgroup_iff, D.mem_imageSubgroup_iff]
  constructor
  · rintro ⟨h, hh, hh'⟩
    have hsub : v - h ∈ (discRel D) := by
      rw [← QuotientAddGroup.eq_zero_iff]
      rw [QuotientAddGroup.mk_sub, hh', sub_self]
    have hmem : v - h ∈ H := hRel hsub
    have hv : v = (v - h) + h := by abel
    rw [hv]
    exact H.add_mem hmem hh
  · intro hv
    exact ⟨v, hv, rfl⟩

/-- The quotient `H/L ≅ K` for `K = π(H)`. -/
noncomputable def quotientEquivImageSubgroup (H : AddSubgroup (Fin n → ℤ))
    (_hRel : (discRel D) ≤ H) :
    H ⧸ ((discRel D).comap H.subtype) ≃+ D.imageSubgroup H := by
  let χ : H →+ D.imageSubgroup H :=
    { toFun := fun x =>
        ⟨(QuotientAddGroup.mk x.val : (discGroup D)), by
          rw [D.mem_imageSubgroup_iff]
          exact ⟨x.val, x.2, rfl⟩⟩
      map_zero' := by
        apply Subtype.ext
        simp
      map_add' := by
        intro a b
        apply Subtype.ext
        simp [QuotientAddGroup.mk_add] }
  let ψ : H ⧸ ((discRel D).comap H.subtype) →+ D.imageSubgroup H :=
    QuotientAddGroup.lift ((discRel D).comap H.subtype) χ
      (by
        intro x hx
        rw [AddMonoidHom.mem_ker]
        apply Subtype.ext
        change (QuotientAddGroup.mk x.val : (discGroup D)) = 0
        exact (QuotientAddGroup.eq_zero_iff x.val).mpr hx)
  refine AddEquiv.ofBijective ψ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using QuotientAddGroup.induction_on with
    | _ v =>
      rw [QuotientAddGroup.eq_zero_iff]
      have hx0 : ψ (QuotientAddGroup.mk v) = 0 := hx
      dsimp only [ψ] at hx0
      rw [QuotientAddGroup.lift_mk] at hx0
      have hv0 : (QuotientAddGroup.mk v.val : (discGroup D)) = 0 := by
        have := congrArg Subtype.val hx0
        simpa [χ] using this
      exact (QuotientAddGroup.eq_zero_iff v.val).mp hv0
  · intro k
    have hk : (k : (discGroup D)) ∈ D.imageSubgroup H := k.2
    rw [D.mem_imageSubgroup_iff] at hk
    obtain ⟨h, hh, hk'⟩ := hk
    refine ⟨QuotientAddGroup.mk ⟨h, hh⟩, ?_⟩
    dsimp only [ψ]
    rw [QuotientAddGroup.lift_mk]
    apply Subtype.ext
    exact hk'

/-- `[M : L] = |K|` in dual coordinates. -/
theorem relIndex_discRel_eq_card_imageSubgroup (H : AddSubgroup (Fin n → ℤ))
    (hRel : (discRel D) ≤ H) :
    (discRel D).relIndex H = Nat.card (D.imageSubgroup H) := by
  rw [AddSubgroup.relIndex, ← AddSubgroup.comap_subtype]
  rw [AddSubgroup.index_eq_card]
  exact Nat.card_congr (D.quotientEquivImageSubgroup H hRel).toEquiv

/-- The dual lattice of the preimage is the preimage of the orthogonal subgroup:
`M^∨ = π⁻¹(K^⊥)`. -/
theorem Hperp_preimage_eq_comap (K : AddSubgroup (discGroup D)) :
    D.Hperp (D.preimageSubgroup K) =
      (perpSub (discForm D) (isQuadraticForm_discForm D) K).comap (QuotientAddGroup.mk' (discRel D)) := by
  ext v
  rw [D.mem_Hperp_preimage_iff, AddSubgroup.mem_comap, QuotientAddGroup.mk'_apply]

/-- The overlattice discriminant form is a finite metric group. -/
lemma isFiniteMetricGroup_overlatticeForm {K : AddSubgroup (discGroup D)}
    [IsIso (discForm D) K] :
    IsFiniteMetricGroup
      (D.overlatticeForm (D.preimageSubgroup K)
        (D.preimageSubgroup_isEven (IsIso.out (q := discForm D) (K := K)))) := by
  have hK : IsIsotropic (discForm D) K := IsIso.out
  obtain ⟨e, he⟩ := D.isometric_overlatticeForm_condForm K hK
  have hq := isFiniteMetricGroup_formPerp (q := (discForm D))
    (hq := discForm_isFiniteMetricGroup D) hK
  refine isFiniteMetricGroup_of_isometric e.symm ?_ hq
  intro y
  rw [← he (e.symm y), AddEquiv.apply_symm_apply]

/-- **Theorem C3 (Gauss-sum part, unnormalised)**: `G(q_L) = [M:L] · G(q_M)`. -/
theorem gaussSum_discForm_eq_relIndex_mul_gaussSum_overlatticeForm
    {K : AddSubgroup (discGroup D)} [IsIso (discForm D) K] :
    gaussSum (discForm D) = ((discRel D).relIndex (D.preimageSubgroup K) : ℂ) *
      gaussSum (D.overlatticeForm (D.preimageSubgroup K)
        (D.preimageSubgroup_isEven (IsIso.out (q := discForm D) (K := K)))) := by
  have hK : IsIsotropic (discForm D) K := IsIso.out
  have himg : D.imageSubgroup (D.preimageSubgroup K) = K := by
    ext x
    rw [D.mem_imageSubgroup_iff]
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact (D.mem_preimageSubgroup_iff K h).mp hh
    · intro hx
      obtain ⟨h, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact ⟨h, (D.mem_preimageSubgroup_iff K h).mpr hx, rfl⟩
  have hrel := D.relIndex_discRel_eq_card_imageSubgroup (D.preimageSubgroup K)
    (D.discRel_le_preimageSubgroup K)
  rw [himg] at hrel
  rw [hrel]
  exact D.gaussSum_discForm_eq_card_mul_overlatticeForm (K := K)

/-- **Theorem C3 (normalised Gauss sum)**: `τ(q_L) = τ(q_M)`. -/
theorem tau_overlatticeForm_eq {K : AddSubgroup (discGroup D)}
    [IsIso (discForm D) K] :
    tau (discForm D) = tau
      (D.overlatticeForm (D.preimageSubgroup K)
        (D.preimageSubgroup_isEven (IsIso.out (q := discForm D) (K := K)))) := by
  have hK : IsIsotropic (discForm D) K := IsIso.out
  obtain ⟨e, he⟩ := D.isometric_overlatticeForm_condForm K hK
  exact (tau_formPerp_eq (q := (discForm D))
    (hq := discForm_isFiniteMetricGroup D) hK).trans (tau_congr e he)

/-- **Theorem C3 (phase invariance)**: the phase `c` is unchanged by condensation. -/
theorem hasPhase_overlatticeForm_iff {K : AddSubgroup (discGroup D)}
    [IsIso (discForm D) K] (c : ZMod 8) :
    HasPhase (D.overlatticeForm (D.preimageSubgroup K)
        (D.preimageSubgroup_isEven (IsIso.out (q := discForm D) (K := K)))) c ↔
      HasPhase (discForm D) c := by
  have hK : IsIsotropic (discForm D) K := IsIso.out
  constructor
  · intro h
    exact (hasPhase_condForm_iff (q := (discForm D))
      (hq := discForm_isFiniteMetricGroup D) hK c).mpr
      (hasPhase_congr (D.overlatticeEquiv K hK) (D.condForm_overlatticeEquiv K hK) h)
  · intro h
    have hc : HasPhase (formPerp (discForm D) (isQuadraticForm_discForm D) hK) c :=
      (hasPhase_condForm_iff (q := (discForm D))
        (hq := discForm_isFiniteMetricGroup D) hK c).mp h
    have he' : ∀ y : quotPerp (discForm D) (isQuadraticForm_discForm D) hK,
        D.overlatticeForm (D.preimageSubgroup K) (D.preimageSubgroup_isEven hK)
          ((D.overlatticeEquiv K hK).symm y) =
          formPerp (discForm D) (isQuadraticForm_discForm D) hK y := by
      intro y
      rw [← D.condForm_overlatticeEquiv K hK ((D.overlatticeEquiv K hK).symm y),
        AddEquiv.apply_symm_apply]
    exact hasPhase_congr (D.overlatticeEquiv K hK).symm he' hc

/-- **Theorem C3 (summarised, dual-coordinate form)**. -/
theorem condensation_C3 (K : AddSubgroup (discGroup D)) [IsIso (discForm D) K] :
    (discRel D) ≤ D.preimageSubgroup K ∧
    D.IsEvenOverlattice (D.preimageSubgroup K) ∧
    (discRel D).relIndex (D.preimageSubgroup K) = Nat.card K ∧
    IsIsotropic (discForm D) K ∧
    D.Hperp (D.preimageSubgroup K) =
      (perpSub (discForm D) (isQuadraticForm_discForm D) K).comap (QuotientAddGroup.mk' (discRel D)) ∧
    Isometric (D.overlatticeForm (D.preimageSubgroup K)
        (D.preimageSubgroup_isEven (IsIso.out (q := discForm D) (K := K))))
      (formPerp (discForm D) (isQuadraticForm_discForm D) (IsIso.out (q := discForm D) (K := K))) ∧
    gaussSum (discForm D) = (Nat.card K : ℂ) *
      gaussSum (D.overlatticeForm (D.preimageSubgroup K)
        (D.preimageSubgroup_isEven (IsIso.out (q := discForm D) (K := K)))) ∧
    (∀ c : ZMod 8,
      HasPhase (D.overlatticeForm (D.preimageSubgroup K)
          (D.preimageSubgroup_isEven (IsIso.out (q := discForm D) (K := K)))) c ↔
        HasPhase (discForm D) c) ∧
    Nat.card (quotPerp (discForm D) (isQuadraticForm_discForm D) (IsIso.out (q := discForm D) (K := K)))
        * Nat.card K ^ 2 =
      Nat.card (discGroup D) := by
  have hK : IsIsotropic (discForm D) K := IsIso.out
  refine ⟨D.discRel_le_preimageSubgroup K, D.preimageSubgroup_isEven hK, ?_, hK,
    D.Hperp_preimage_eq_comap K, D.isometric_overlatticeForm_condForm K hK,
    D.gaussSum_discForm_eq_card_mul_overlatticeForm (K := K),
    fun c => D.hasPhase_overlatticeForm_iff (K := K) c, ?_⟩
  · have himg : D.imageSubgroup (D.preimageSubgroup K) = K := by
      ext x
      rw [D.mem_imageSubgroup_iff]
      constructor
      · rintro ⟨h, hh, rfl⟩
        exact (D.mem_preimageSubgroup_iff K h).mp hh
      · intro hx
        obtain ⟨h, rfl⟩ := QuotientAddGroup.mk_surjective x
        exact ⟨h, (D.mem_preimageSubgroup_iff K h).mpr hx, rfl⟩
    have hcard : Nat.card K = Nat.card (D.imageSubgroup (D.preimageSubgroup K)) := by rw [himg]
    rw [hcard]
    exact D.relIndex_discRel_eq_card_imageSubgroup _ (D.discRel_le_preimageSubgroup K)
  · have h := card_eq_sq_mul_card_quotPerp (q := (discForm D))
      (hq := discForm_isFiniteMetricGroup D) hK
    simp only [Nat.card_eq_fintype_card]
    rw [h]; ring

/-- **Converse of Theorem C3**: every even overlattice `H ⊇ L` gives an isotropic subgroup
`K = H/L` with `H = π⁻¹(K)`. -/
theorem condensation_C3_converse (H : AddSubgroup (Fin n → ℤ))
    (hRel : (discRel D) ≤ H) (hHeven : D.IsEvenOverlattice H) :
    IsIsotropic (discForm D) (D.imageSubgroup H) ∧
    D.preimageSubgroup (D.imageSubgroup H) = H ∧
    (discRel D).relIndex H = Nat.card (D.imageSubgroup H) ∧
    D.Hperp H =
      (perpSub (discForm D) (isQuadraticForm_discForm D) (D.imageSubgroup H)).comap
        (QuotientAddGroup.mk' (discRel D)) := by
  have hK : IsIsotropic (discForm D) (D.imageSubgroup H) := D.imageSubgroup_isisotropic hHeven
  have hpre : D.preimageSubgroup (D.imageSubgroup H) = H :=
    D.preimageSubgroup_imageSubgroup hRel
  refine ⟨hK, hpre, D.relIndex_discRel_eq_card_imageSubgroup H hRel, ?_⟩
  have hH := D.Hperp_preimage_eq_comap (D.imageSubgroup H)
  rwa [hpre] at hH

end EvenGram

end PaperA
namespace PaperA

#print axioms PaperA.tau_formPerp_eq
#print axioms PaperA.EvenGram.Hperp
#print axioms PaperA.EvenGram.IsEvenOverlattice
#print axioms PaperA.EvenGram.bform_int_of_even
#print axioms PaperA.EvenGram.overlatticeForm
#print axioms PaperA.EvenGram.preimageSubgroup
#print axioms PaperA.EvenGram.preimageSubgroup_isEven
#print axioms PaperA.EvenGram.mem_Hperp_preimage_iff
#print axioms PaperA.EvenGram.overlatticeEquiv
#print axioms PaperA.EvenGram.condForm_overlatticeEquiv
#print axioms PaperA.EvenGram.isometric_overlatticeForm_condForm
#print axioms PaperA.EvenGram.gaussSum_discForm_eq_card_mul_overlatticeForm
#print axioms PaperA.EvenGram.imageSubgroup
#print axioms PaperA.EvenGram.imageSubgroup_isisotropic
#print axioms PaperA.EvenGram.preimageSubgroup_imageSubgroup
#print axioms PaperA.EvenGram.relIndex_discRel_eq_card_imageSubgroup
#print axioms PaperA.EvenGram.Hperp_preimage_eq_comap
#print axioms PaperA.EvenGram.isFiniteMetricGroup_overlatticeForm
#print axioms PaperA.EvenGram.gaussSum_discForm_eq_relIndex_mul_gaussSum_overlatticeForm
#print axioms PaperA.EvenGram.tau_overlatticeForm_eq
#print axioms PaperA.EvenGram.hasPhase_overlatticeForm_iff
#print axioms PaperA.EvenGram.condensation_C3
#print axioms PaperA.EvenGram.condensation_C3_converse

end PaperA

open Matrix

namespace PaperA
namespace M7Check

/-! ## Concrete verification of Proposition N: the order-12 form A₀ -/

/-- The order-12 form `A₀ = Z/2 × Z/2 × Z/3` with `q = (x²+y²)/4 + 2z²/3`,
written in terms of the core block forms `C₁(1)` and `O(3,1,2)`. -/
noncomputable def qA0 : ((ZMod 2 × ZMod 2) × ZMod 3) → QZ :=
  fun p => (Block2.form (.C 1 1) p.1.1 + Block2.form (.C 1 1) p.1.2) + cyclicForm 3 1 2 p.2

lemma hasPhase_C1_one : HasPhase (Block2.form (.C 1 1)) 1 := by
  have h := hasPhase_C_block 1 (by norm_num) 1 (by decide)
  simpa [eps2] using h

lemma hasPhase_O312 : HasPhase (cyclicForm 3 1 2) 6 := by
  have h := hasPhase_cyclicForm_odd_p3 3 0 (by norm_num) 2 (by decide) (by norm_num)
  have hleg : legendreSym 3 2 = -1 := by decide
  rw [hleg] at h
  convert h using 1
  decide

lemma hasPhase_A0 : HasPhase qA0 0 := by
  have h := hasPhase_orth (hasPhase_orth hasPhase_C1_one hasPhase_C1_one) hasPhase_O312
  have h8 : (1 + 1 + 6 : ZMod 8) = 0 := by decide
  rw [h8] at h
  exact h

/-- The bare rational formula for `qA0`. -/
lemma qA0_apply (x : ZMod 2) (y : ZMod 2) (z : ZMod 3) :
    qA0 ((x, y), z) =
      (((((x.val : ℤ) ^ 2 + (y.val : ℤ) ^ 2 : ℤ) : ℝ) / 4 +
        ((2 * (z.val : ℤ) ^ 2 : ℤ) : ℝ) / 3 : ℝ) : QZ) := by
  simp only [qA0, Block2.form, cyclicForm]
  rw [← AddCircle.coe_add, ← AddCircle.coe_add]
  congr 1
  push_cast
  ring

lemma isFiniteMetricGroup_qA0 : IsFiniteMetricGroup qA0 := by
  have hC : IsFiniteMetricGroup (Block2.form (.C 1 1)) :=
    isFiniteMetricGroup_C_block 1 1 (by norm_num) (by decide)
  have hOq : IsQuadraticForm (cyclicForm 3 1 2) :=
    isQuadraticForm_cyclicForm 3 1 (by norm_num) 2
  have hOn : IsNonDegenerate (cyclicForm 3 1 2) :=
    isNonDegenerate_cyclicForm 3 1 (by norm_num) (by norm_num) 2 (by decide) (by norm_num)
  have hqq : IsQuadraticForm (orth (orth (Block2.form (.C 1 1)) (Block2.form (.C 1 1)))
      (cyclicForm 3 1 2)) :=
    isQuadraticForm_orth (isQuadraticForm_orth hC.1 hC.1) hOq
  have hnd : IsNonDegenerate (orth (orth (Block2.form (.C 1 1)) (Block2.form (.C 1 1)))
      (cyclicForm 3 1 2)) :=
    isNonDegenerate_orth (isQuadraticForm_orth hC.1 hC.1) hOq
      (isNonDegenerate_orth hC.1 hC.1 hC.2 hC.2) hOn
  exact ⟨hqq, hnd⟩

/-- The order of the group underlying `A₀` is 12. -/
lemma card_A0 : Fintype.card ((ZMod 2 × ZMod 2) × ZMod 3) = 12 := by
  simp [ZMod.card]

/-- The 2-primary part `C₁(1)²` of `A₀` represents `2u = u + u` in `W₂`. -/
lemma A0_two_primary_class :
    W2.mk (FMG2.orth (FMG2.C 1 1 (by norm_num) (by decide))
      (FMG2.C 1 1 (by norm_num) (by decide))) = u + u := by
  rw [W2.mk_orth]
  rfl

/-- Consequence of the core relations: `4·(2u) = 0`. -/
lemma A0_two_primary_four_smul :
    (4 : ℤ) • ((2 : ℤ) • u) = 0 := by
  have h8 : (8 : ℤ) • u = 0 := by
    rw [show (8 : ℤ) = ((8 : ℕ) : ℤ) by norm_num, natCast_zsmul, u_eq_mk]
    exact W2.eight_u
  calc (4 : ℤ) • ((2 : ℤ) • u) = ((4 : ℤ) * (2 : ℤ)) • u := by rw [smul_smul]
    _ = (8 : ℤ) • u := by norm_num
    _ = 0 := h8

/-- Conditional order-4 certificate for the 2-primary part of `A₀`: if `4u ≠ 0`,
then `2u` is nonzero and killed by `4`. -/
lemma A0_two_primary_nonzero_of_four_u (h4 : (4 : ℤ) • u ≠ 0) :
    (2 : ℤ) • ((2 : ℤ) • u) ≠ 0 := by
  have h : (2 : ℤ) • ((2 : ℤ) • u) = (4 : ℤ) • u := by
    rw [smul_smul]
    norm_num
  rwa [h]

/-! ## Matrix-model validation lemmas over `ℚ` -/

section MatrixModel

variable {n : ℕ}

/-- Embed `Fin n → ℤ` into `Fin n → ℚ`. -/
def zq (v : Fin n → ℤ) : Fin n → ℚ := fun i => (v i : ℚ)

@[simp] lemma zq_apply (v : Fin n → ℤ) (i : Fin n) : zq v i = (v i : ℚ) := rfl
@[simp] lemma zq_add (v w : Fin n → ℤ) : zq (v + w) = zq v + zq w := by ext i; simp [zq]
@[simp] lemma zq_neg (v : Fin n → ℤ) : zq (-v) = -zq v := by ext i; simp [zq]
@[simp] lemma zq_zero : zq (0 : Fin n → ℤ) = 0 := by ext i; simp [zq]
lemma zq_injective : Function.Injective (zq (n := n)) := by
  intro v w h
  ext i
  have hi := congrFun h i
  simp only [zq_apply] at hi
  exact_mod_cast hi

/-- The Gram matrix viewed over `ℚ`. -/
def Gq (G : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℚ :=
  G.map (Int.castRingHom ℚ)

/-- The inverse of the Gram matrix over `ℚ`. -/
noncomputable def Ginv (G : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℚ := (Gq G)⁻¹

@[simp] lemma Gq_apply (G : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    Gq G i j = (G i j : ℚ) := rfl

lemma Gq_transpose {G : Matrix (Fin n) (Fin n) ℤ} (hSymm : G.IsSymm) : (Gq G)ᵀ = Gq G := by
  ext i j
  simp [Gq, hSymm.apply j i]

lemma Gq_det_ne_zero {G : Matrix (Fin n) (Fin n) ℤ} (hdet : G.det ≠ 0) : (Gq G).det ≠ 0 := by
  have h := RingHom.map_det (Int.castRingHom ℚ) G
  have h2 : (Int.castRingHom ℚ).mapMatrix G = Gq G := by ext i j; rfl
  rw [h2] at h
  rw [← h]
  exact (map_ne_zero_iff (Int.castRingHom ℚ) Int.cast_injective).mpr hdet

lemma Ginv_mul_Gq {G : Matrix (Fin n) (Fin n) ℤ} (hdet : G.det ≠ 0) :
    Ginv G * Gq G = 1 := by
  rw [Ginv, Matrix.nonsing_inv_mul]
  exact isUnit_iff_ne_zero.mpr (Gq_det_ne_zero hdet)

lemma Gq_mul_Ginv {G : Matrix (Fin n) (Fin n) ℤ} (hdet : G.det ≠ 0) :
    Gq G * Ginv G = 1 := by
  rw [Ginv, Matrix.mul_nonsing_inv]
  exact isUnit_iff_ne_zero.mpr (Gq_det_ne_zero hdet)

lemma Ginv_transpose {G : Matrix (Fin n) (Fin n) ℤ} (hSymm : G.IsSymm) :
    (Ginv G)ᵀ = Ginv G := by
  rw [Ginv, Matrix.transpose_nonsing_inv, Gq_transpose hSymm]

lemma Ginv_isSymm {G : Matrix (Fin n) (Fin n) ℤ} (hSymm : G.IsSymm) : (Ginv G).IsSymm :=
  Ginv_transpose hSymm

/-- Dot product expansion. -/
lemma dotProduct_mulVec_eq_sum' (v : Fin n → ℚ) (A : Matrix (Fin n) (Fin n) ℚ) (w : Fin n → ℚ) :
    dotProduct v (A.mulVec w) = ∑ i, ∑ j, v i * (A i j * w j) := by
  simp [dotProduct, mulVec, Finset.mul_sum]

/-- The discriminant pairing `b(v,w) = vᵀ G⁻¹ w` in dual coordinates. -/
noncomputable def bq (G : Matrix (Fin n) (Fin n) ℤ) (v w : Fin n → ℤ) : ℚ :=
  dotProduct (zq v) ((Ginv G).mulVec (zq w))

/-- The discriminant quadratic form `q(v) = ½ vᵀ G⁻¹ v` in dual coordinates. -/
noncomputable def qq (G : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) : ℚ :=
  (1 / 2) * bq G v v

lemma bq_eq_sum (G : Matrix (Fin n) (Fin n) ℤ) (v w : Fin n → ℤ) :
    bq G v w = ∑ i, ∑ j, (v i : ℚ) * (Ginv G i j * (w j : ℚ)) := by
  rw [bq]
  exact dotProduct_mulVec_eq_sum' _ _ _

lemma bq_comm {G : Matrix (Fin n) (Fin n) ℤ} (hSymm : G.IsSymm) (v w : Fin n → ℤ) :
    bq G v w = bq G w v := by
  rw [bq_eq_sum, bq_eq_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
    rw [Ginv_isSymm hSymm |>.apply i j]; ring))

lemma bq_add_left (G : Matrix (Fin n) (Fin n) ℤ) (v v' w : Fin n → ℤ) :
    bq G (v + v') w = bq G v w + bq G v' w := by
  simp only [bq, zq_add, add_dotProduct]

lemma bq_add_right (G : Matrix (Fin n) (Fin n) ℤ) (v w w' : Fin n → ℤ) :
    bq G v (w + w') = bq G v w + bq G v w' := by
  simp only [bq, zq_add, mulVec_add, dotProduct_add]

lemma bq_neg_left (G : Matrix (Fin n) (Fin n) ℤ) (v w : Fin n → ℤ) :
    bq G (-v) w = -bq G v w := by
  simp only [bq, zq_neg, neg_dotProduct]

lemma bq_neg_right (G : Matrix (Fin n) (Fin n) ℤ) (v w : Fin n → ℤ) :
    bq G v (-w) = -bq G v w := by
  simp only [bq, zq_neg, mulVec_neg, dotProduct_neg]

lemma bq_zero_left (G : Matrix (Fin n) (Fin n) ℤ) (w : Fin n → ℤ) : bq G 0 w = 0 := by
  simp [bq]

lemma bq_zero_right (G : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) : bq G v 0 = 0 := by
  simp [bq]

lemma qq_add {G : Matrix (Fin n) (Fin n) ℤ} (hSymm : G.IsSymm) (v w : Fin n → ℤ) :
    qq G (v + w) = qq G v + qq G w + bq G v w := by
  have h1 : bq G (v + w) (v + w)
      = bq G v v + bq G v w + bq G w v + bq G w w := by
    rw [bq_add_left, bq_add_right, bq_add_right]
    ring
  have h2 : bq G v w = bq G w v := bq_comm hSymm v w
  simp only [qq, h1, h2]
  ring

lemma qq_neg (G : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) : qq G (-v) = qq G v := by
  simp only [qq, bq_neg_left, bq_neg_right]
  ring

/-- `G u`, seen in `ℚⁿ`, is `Gq` applied to `u`. -/
lemma zq_Gmul (G : Matrix (Fin n) (Fin n) ℤ) (u : Fin n → ℤ) :
    zq (G.mulVec u) = (Gq G).mulVec (zq u) := by
  ext i
  simp only [zq_apply, Gq, mulVec, Matrix.map_apply, dotProduct]
  push_cast
  rfl

lemma Ginv_mulVec_zq_Gmul {G : Matrix (Fin n) (Fin n) ℤ} (hdet : G.det ≠ 0)
    (u : Fin n → ℤ) : (Ginv G).mulVec (zq (G.mulVec u)) = zq u := by
  rw [zq_Gmul, ← Matrix.mulVecLin_apply, ← Matrix.mulVecLin_apply,
    ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, Ginv_mul_Gq hdet]
  simp

/-- The pairing of an integral dual vector with `G u` is an integer. -/
lemma bq_Gmul_int {G : Matrix (Fin n) (Fin n) ℤ} (hdet : G.det ≠ 0)
    (v u : Fin n → ℤ) : ∃ k : ℤ, bq G v (G.mulVec u) = k := by
  refine ⟨v ⬝ᵥ u, ?_⟩
  rw [bq, Ginv_mulVec_zq_Gmul hdet]
  push_cast
  simp [dotProduct, zq]

/-- A symmetric matrix with even diagonal has `uᵀ G u` even. -/
lemma even_dotProduct_mulVec' (G : Matrix (Fin n) (Fin n) ℤ) (hG : G.IsSymm)
    (he : ∀ i, Even (G i i)) (u : Fin n → ℤ) : Even (u ⬝ᵥ G.mulVec u) := by
  have h1 : u ⬝ᵥ G.mulVec u = ∑ i, ∑ j, u i * (G i j * u j) := by
    simp [dotProduct, mulVec, Finset.mul_sum]
  rw [h1]
  have hf : ∀ i j : Fin n, u i * (G i j * u j) = u j * (G j i * u i) := by
    intro i j
    rw [hG.apply j i]
    ring
  -- diagonal/off-diagonal double-sum identity
  have h2 : (∑ i, ∑ j, u i * (G i j * u j))
      = (∑ i, u i * (G i i * u i)) + 2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          u i * (G i j * u j) := by
    -- copy of PaperA_Glueing.sum_offdiag_eq_two_mul
    have hsplit : ∀ i : Fin n, (∑ j, u i * (G i j * u j))
        = u i * (G i i * u i)
          + (∑ j ∈ Finset.univ.filter (fun j => i < j), u i * (G i j * u j))
          + (∑ j ∈ Finset.univ.filter (fun j => j < i), u i * (G i j * u j)) := by
      intro i
      have h1 : (∑ j, u i * (G i j * u j))
          = u i * (G i i * u i) + ∑ j ∈ Finset.univ.erase i, u i * (G i j * u j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have herase : Finset.univ.erase i
          = (Finset.univ.filter (fun j => i < j)) ∪
              (Finset.univ.filter (fun j => j < i)) := by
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
    have hswap : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => j < i),
        u i * (G i j * u j))
        = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), u i * (G i j * u j) := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by
        split_ifs with h
        · exact hf i j
        · rfl))
    rw [hswap]
    ring
  rw [h2]
  have hdiag : Even (∑ i, u i * (G i i * u i)) := by
    apply Finset.even_sum
    intro i _
    obtain ⟨k, hk⟩ := he i
    exact ⟨k * u i * u i, by rw [hk]; ring⟩
  obtain ⟨m, hm⟩ := hdiag
  exact ⟨m + ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    u i * (G i j * u j), by rw [hm]; ring⟩

/-- `q(G u) = ½ uᵀ G u` is an integer because the Gram matrix `G` is even. -/
lemma qq_Gmul_int {G : Matrix (Fin n) (Fin n) ℤ} (hSymm : G.IsSymm)
    (he : ∀ i, Even (G i i)) (hdet : G.det ≠ 0) (u : Fin n → ℤ) :
    ∃ k : ℤ, qq G (G.mulVec u) = k := by
  obtain ⟨k, hk⟩ := even_dotProduct_mulVec' G hSymm he u
  refine ⟨k, ?_⟩
  have h1 : bq G (G.mulVec u) (G.mulVec u) = ((u ⬝ᵥ G.mulVec u : ℤ) : ℚ) := by
    rw [bq, Ginv_mulVec_zq_Gmul hdet]
    simp only [dotProduct, zq_apply]
    push_cast
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [qq, h1, hk]
  push_cast
  ring

/-- Adding a relation vector `G u` changes `q` by an integer: `q` is well defined
on the quotient `ℤⁿ / G ℤⁿ`. -/
lemma qq_add_Gmul_int {G : Matrix (Fin n) (Fin n) ℤ} (hSymm : G.IsSymm)
    (he : ∀ i, Even (G i i)) (hdet : G.det ≠ 0) (v u : Fin n → ℤ) :
    ∃ m : ℤ, qq G (v + G.mulVec u) = qq G v + m := by
  obtain ⟨k1, hk1⟩ := qq_Gmul_int hSymm he hdet u
  obtain ⟨k2, hk2⟩ := bq_Gmul_int hdet v u
  refine ⟨k1 + k2, ?_⟩
  rw [qq_add hSymm, hk1, hk2]
  push_cast
  ring

/-- Adding a relation vector `G u` on the right changes `b` by an integer. -/
lemma bq_add_Gmul_right_int {G : Matrix (Fin n) (Fin n) ℤ} (hdet : G.det ≠ 0)
    (v w u : Fin n → ℤ) :
    ∃ m : ℤ, bq G v (w + G.mulVec u) = bq G v w + m := by
  obtain ⟨k, hk⟩ := bq_Gmul_int hdet v u
  refine ⟨k, ?_⟩
  rw [bq_add_right, hk]

/-- Adding a relation vector `G u` on the left changes `b` by an integer. -/
lemma bq_add_Gmul_left_int {G : Matrix (Fin n) (Fin n) ℤ} (hSymm : G.IsSymm)
    (hdet : G.det ≠ 0) (v w u : Fin n → ℤ) :
    ∃ m : ℤ, bq G (w + G.mulVec u) v = bq G w v + m := by
  obtain ⟨k, hk⟩ := bq_add_Gmul_right_int hdet v w u
  refine ⟨k, ?_⟩
  have h1 : bq G (w + G.mulVec u) v = bq G v (w + G.mulVec u) := bq_comm hSymm _ _
  have h2 : bq G w v = bq G v w := bq_comm hSymm _ _
  rw [h1, h2, hk]

/-- Necessity of the even-diagonal hypothesis: if `q(G u)` is integral for all `u`,
then every diagonal entry of `G` is even. -/
lemma even_diag_of_qq_Gmul_int {G : Matrix (Fin n) (Fin n) ℤ} (hdet : G.det ≠ 0)
    (h : ∀ u : Fin n → ℤ, ∃ k : ℤ, qq G (G.mulVec u) = k) (i : Fin n) :
    Even (G i i) := by
  obtain ⟨k, hk⟩ := h (Pi.single i (1 : ℤ))
  refine ⟨k, ?_⟩
  have hcol : G.mulVec (Pi.single i (1 : ℤ)) = fun j => G j i := by
    ext j
    simp [mulVec]
  have hb : bq G (G.mulVec (Pi.single i (1 : ℤ))) (G.mulVec (Pi.single i (1 : ℤ)))
      = (G i i : ℚ) := by
    rw [bq, Ginv_mulVec_zq_Gmul hdet]
    simp only [dotProduct, zq_apply, hcol]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi
      simp at hi
  have hq : qq G (G.mulVec (Pi.single i (1 : ℤ))) = ((G i i : ℤ) : ℚ) / 2 := by
    rw [qq, hb]
    ring
  rw [hq] at hk
  have : ((G i i : ℤ) : ℚ) = 2 * k := by linarith
  have hZ : G i i = 2 * k := by exact_mod_cast this
  simpa [two_mul] using hZ

/-- Non-degeneracy kernel criterion: an integral vector `v` pairs integrally with
all of `ℤⁿ` iff it lies in the image `G ℤⁿ`. -/
lemma polar_zero_iff_mem_range {G : Matrix (Fin n) (Fin n) ℤ} (hSymm : G.IsSymm)
    (hdet : G.det ≠ 0) (v : Fin n → ℤ) :
    (∀ w : Fin n → ℤ, ∃ k : ℤ, bq G v w = k) ↔ ∃ u : Fin n → ℤ, G.mulVec u = v := by
  constructor
  · intro h
    have hint : ∀ j : Fin n, ∃ k : ℤ, (Ginv G).mulVec (zq v) j = k := by
      intro j
      obtain ⟨k, hk⟩ := h (Pi.single j (1 : ℤ))
      refine ⟨k, ?_⟩
      have hsingle : bq G v (Pi.single j (1 : ℤ)) = (Ginv G).mulVec (zq v) j := by
        have h1 : bq G v (Pi.single j (1 : ℤ)) = ∑ i, (v i : ℚ) * (Ginv G i j) := by
          rw [bq_eq_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_eq_single j]
          · simp
          · intro l _ hl
            simp [Pi.single_eq_of_ne hl]
          · intro hj
            simp at hj
        rw [h1, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [zq_apply]
        rw [Ginv_isSymm hSymm |>.apply j i]
        ring
      rw [← hsingle]
      exact hk
    let u : Fin n → ℤ := fun j => Classical.choose (hint j)
    have hu : ∀ j, (Ginv G).mulVec (zq v) j = (u j : ℚ) := by
      intro j
      exact Classical.choose_spec (hint j)
    refine ⟨u, ?_⟩
    have hz : zq (G.mulVec u) = zq v := by
      rw [zq_Gmul]
      have hzu : zq u = (Ginv G).mulVec (zq v) := by
        ext j
        simp only [zq_apply]
        exact (hu j).symm
      rw [hzu, ← Matrix.mulVecLin_apply, ← Matrix.mulVecLin_apply,
        ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, Gq_mul_Ginv hdet]
      simp
    exact zq_injective hz
  · rintro ⟨u, rfl⟩ w
    obtain ⟨k, hk⟩ := bq_Gmul_int hdet w u
    exact ⟨k, by rw [bq_comm hSymm]; exact hk⟩

end MatrixModel

/-! ## Concrete Gram matrix certificates -/

/-- The `A₁` Gram matrix `[2]`. -/
def gramA1 : Matrix (Fin 1) (Fin 1) ℤ := !![2]

lemma gramA1_det : gramA1.det = 2 := by decide
lemma gramA1_symm : gramA1.IsSymm := by decide
lemma gramA1_even : ∀ i, Even (gramA1 i i) := by decide

/-- The `E₈` Cartan matrix (chain 0-1-2-3-4-5-6, node 7 attached to node 2). -/
def gramE8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 2, -1,  0,  0,  0,  0,  0,  0;
     -1,  2, -1,  0,  0,  0,  0,  0;
      0, -1,  2, -1,  0,  0,  0, -1;
      0,  0, -1,  2, -1,  0,  0,  0;
      0,  0,  0, -1,  2, -1,  0,  0;
      0,  0,  0,  0, -1,  2, -1,  0;
      0,  0,  0,  0,  0, -1,  2,  0;
      0,  0, -1,  0,  0,  0,  0,  2]

lemma gramE8_symm : gramE8.IsSymm := by decide
lemma gramE8_even : ∀ i, Even (gramE8 i i) := by decide

/-- LU decomposition certificate for the `E₈` Cartan matrix over `ℚ`. -/
def gramE8_L : Matrix (Fin 8) (Fin 8) ℚ :=
  !![ 1, 0, 0, 0, 0, 0, 0, 0;
     -1/2, 1, 0, 0, 0, 0, 0, 0;
      0, -2/3, 1, 0, 0, 0, 0, 0;
      0, 0, -3/4, 1, 0, 0, 0, 0;
      0, 0, 0, -4/5, 1, 0, 0, 0;
      0, 0, 0, 0, -5/6, 1, 0, 0;
      0, 0, 0, 0, 0, -6/7, 1, 0;
      0, 0, -3/4, -3/5, -1/2, -3/7, -3/8, 1]

def gramE8_U : Matrix (Fin 8) (Fin 8) ℚ :=
  !![ 2, -1, 0, 0, 0, 0, 0, 0;
      0, 3/2, -1, 0, 0, 0, 0, 0;
      0, 0, 4/3, -1, 0, 0, 0, -1;
      0, 0, 0, 5/4, -1, 0, 0, -3/4;
      0, 0, 0, 0, 6/5, -1, 0, -3/5;
      0, 0, 0, 0, 0, 7/6, -1, -1/2;
      0, 0, 0, 0, 0, 0, 8/7, -3/7;
      0, 0, 0, 0, 0, 0, 0, 1/8]

lemma gramE8_LU : Gq gramE8 = gramE8_L * gramE8_U := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Gq, gramE8, gramE8_L, gramE8_U, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num

lemma gramE8_L_lower : gramE8_L.IsLowerTriangular := by decide
lemma gramE8_U_upper : gramE8_U.IsUpperTriangular := by decide

lemma gramE8_det : gramE8.det = 1 := by
  have hmap : ((gramE8.det : ℤ) : ℚ) = (Gq gramE8).det := by
    have h := RingHom.map_det (Int.castRingHom ℚ) gramE8
    simpa [Gq] using h
  have hd : (Gq gramE8).det = 1 := by
    rw [gramE8_LU, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ gramE8_L_lower,
      Matrix.det_of_isUpperTriangular gramE8_U_upper]
    simp [gramE8_L, gramE8_U, Fin.prod_univ_eight]
    norm_num
  have : ((gramE8.det : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
    rw [hmap, hd]
    norm_num
  exact_mod_cast this

/-- The `D₁₆⁺` Gram matrix (in an HNF basis of `D₁₆ + ℤ·(1/2,…,1/2)`);
its determinant is checked to be `1` via an LU certificate. -/
def gramD16plus : Matrix (Fin 16) (Fin 16) ℤ :=
!![
  4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1;
  2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
  2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
  2, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
  2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
  2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
  2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1;
  2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1;
  2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1;
  2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1;
  2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1;
  2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1;
  2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1;
  2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1;
  2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1;
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4]

def gramD16plus_L : Matrix (Fin 16) (Fin 16) ℚ :=
!![
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  (1/2 : ℚ), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  (1/2 : ℚ), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  (1/2 : ℚ), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  (1/2 : ℚ), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  (1/2 : ℚ), 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  (1/2 : ℚ), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  (1/2 : ℚ), 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  (1/2 : ℚ), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
  (1/2 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
  (1/2 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
  (1/2 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
  (1/2 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
  (1/2 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
  (1/2 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
  (1/4 : ℚ), (1/2 : ℚ), (1/2 : ℚ), (1/2 : ℚ), (1/2 : ℚ), (1/2 : ℚ), (1/2 : ℚ), (1/2 : ℚ), (1/2 : ℚ), (1/2 : ℚ), (1/2 : ℚ), (1/2 : ℚ), (1/2 : ℚ), (1/2 : ℚ), (1/2 : ℚ), 1]

def gramD16plus_U : Matrix (Fin 16) (Fin 16) ℚ :=
!![
  4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1;
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1/2 : ℚ);
  0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1/2 : ℚ);
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1/2 : ℚ);
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1/2 : ℚ);
  0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1/2 : ℚ);
  0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, (1/2 : ℚ);
  0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, (1/2 : ℚ);
  0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, (1/2 : ℚ);
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, (1/2 : ℚ);
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, (1/2 : ℚ);
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (1/2 : ℚ);
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (1/2 : ℚ);
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (1/2 : ℚ);
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (1/2 : ℚ);
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1/4 : ℚ)]

set_option maxHeartbeats 2000000 in
lemma gramD16plus_LU : Gq gramD16plus = gramD16plus_L * gramD16plus_U := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Gq, gramD16plus, gramD16plus_L, gramD16plus_U, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

lemma gramD16plus_L_lower : gramD16plus_L.IsLowerTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp only [gramD16plus_L, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.empty_val', Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons,
      Matrix.head_fin_const] at hij ⊢
  all_goals first | exact absurd hij (by decide) | rfl

lemma gramD16plus_U_upper : gramD16plus_U.IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp only [gramD16plus_U, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.empty_val', Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons,
      Matrix.head_fin_const] at hij ⊢
  all_goals first | exact absurd hij (by decide) | rfl

lemma gramD16plus_symm : gramD16plus.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

lemma gramD16plus_even : ∀ i, Even (gramD16plus i i) := by
  intro i
  fin_cases i <;> decide

lemma gramD16plus_det : gramD16plus.det = 1 := by
  have hmap : ((gramD16plus.det : ℤ) : ℚ) = (Gq gramD16plus).det := by
    have h := RingHom.map_det (Int.castRingHom ℚ) gramD16plus
    simpa [Gq] using h
  have hd : (Gq gramD16plus).det = 1 := by
    rw [gramD16plus_LU, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ gramD16plus_L_lower,
      Matrix.det_of_isUpperTriangular gramD16plus_U_upper]
    simp [gramD16plus_L, gramD16plus_U, Fin.prod_univ_succ]
  have : ((gramD16plus.det : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
    rw [hmap, hd]
    norm_num
  exact_mod_cast this

lemma qq_Gmul_self {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (hdet : G.det ≠ 0) (u : Fin n → ℤ) :
    qq G (G.mulVec u) = (1 / 2) * ((u ⬝ᵥ G.mulVec u : ℤ) : ℚ) := by
  have h1 : bq G (G.mulVec u) (G.mulVec u) = ((u ⬝ᵥ G.mulVec u : ℤ) : ℚ) := by
    rw [bq, Ginv_mulVec_zq_Gmul hdet]
    simp only [dotProduct, zq_apply]
    push_cast
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [qq, h1]

lemma Ginv_gramA1 : Ginv gramA1 = !![(1 / 2 : ℚ)] := by
  rw [Ginv, Matrix.inv_eq_right_inv]
  ext i j; fin_cases i; fin_cases j
  simp [Gq, gramA1, Matrix.mul_apply]

lemma gramA1_qq_one : qq gramA1 (fun _ => (1 : ℤ)) = (1 / 4 : ℚ) := by
  simp [qq, bq, Ginv_gramA1, dotProduct, mulVec]
  norm_num

lemma gramA1_det_ne_zero : gramA1.det ≠ 0 := by
  rw [gramA1_det]; norm_num

/-- The non-even symmetric matrix `[[1,0],[0,2]]` violates well-definedness:
`q(G·e₁) = 1/2 ∉ ℤ`. -/
def gramNonEven : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 2]

lemma gramNonEven_qq_G_e0 :
    qq gramNonEven (gramNonEven.mulVec (fun i => if i = 0 then (1 : ℤ) else 0)) = (1 / 2 : ℚ) := by
  rw [qq_Gmul_self]
  · simp [gramNonEven, dotProduct, mulVec]
  · simp [gramNonEven, Matrix.det_fin_two]

lemma gramNonEven_not_wd :
    ¬ ∃ k : ℤ, qq gramNonEven
      (gramNonEven.mulVec (fun i => if i = 0 then (1 : ℤ) else 0)) = k := by
  rintro ⟨k, hk⟩
  rw [gramNonEven_qq_G_e0] at hk
  have h2 : (1 : ℚ) = 2 * k := by linarith
  have h3 : (1 : ℤ) = 2 * k := by exact_mod_cast h2
  omega
end M7Check
end PaperA

namespace PaperA

#print axioms PaperA.M7Check.hasPhase_A0
#print axioms PaperA.M7Check.isFiniteMetricGroup_qA0
#print axioms PaperA.M7Check.card_A0
#print axioms PaperA.M7Check.A0_two_primary_class
#print axioms PaperA.M7Check.gramE8_det
#print axioms PaperA.M7Check.gramD16plus_det
#print axioms PaperA.M7Check.polar_zero_iff_mem_range
#print axioms PaperA.M7Check.even_diag_of_qq_Gmul_int

end PaperA

open Matrix

namespace PaperA

/-! ## Milgram congruence for explicit even lattices -/

/-! ### The rank-1 block `C₁(1)` -/

lemma hasPhase_Cform_one_one : HasPhase (Cform 1 1) 1 := by
  have h := hasPhase_C_block 1 (by norm_num) 1 (by decide)
  rw [← Cform_eq_form] at h
  have he : eps2 1 = 0 := by decide
  rw [he] at h
  norm_num at h
  exact h

/-- Finite sums of rational classes in `ℝ/ℤ`. -/
lemma ratQZ_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    (∑ i ∈ s, ratQZ (f i)) = ratQZ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ratQZ_add]

/-! ### The family `A₁^r = ⟨2⟩^r` -/

/-- Coordinatewise reduction modulo `2`. -/
def zmodTwoHom (r : ℕ) : (Fin r → ℤ) →+ (Fin r → ZMod 2) where
  toFun v i := (v i : ZMod 2)
  map_zero' := by ext i; simp
  map_add' := by intro v w; ext i; simp

lemma A1pow_mulVec (r : ℕ) (u : Fin r → ℤ) :
    (EvenGram.A1pow r).G.mulVec u = fun i => 2 * u i := by
  ext i
  simp [EvenGram.A1pow, EvenGram.diag, Matrix.mulVec_diagonal]

lemma zmodTwoHom_ker (r : ℕ) :
    (zmodTwoHom r).ker = discRel (EvenGram.A1pow r) := by
  ext v
  rw [AddMonoidHom.mem_ker, mem_discRel_iff]
  constructor
  · intro hv
    have hdvd : ∀ i, (2 : ℤ) ∣ v i := by
      intro i
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (v i) 2).mp (by
        have := congrFun hv i
        simpa [zmodTwoHom] using this)
    choose u hu using hdvd
    refine ⟨u, ?_⟩
    ext i
    rw [A1pow_mulVec]
    exact (hu i).symm
  · rintro ⟨u, hu⟩
    ext i
    have h := congrFun hu i
    rw [A1pow_mulVec] at h
    show (v i : ZMod 2) = 0
    rw [← h]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul]

lemma zmodTwoHom_surjective (r : ℕ) : Function.Surjective (zmodTwoHom r) := by
  intro y
  refine ⟨fun i => ((y i).val : ℤ), ?_⟩
  ext i
  simp [zmodTwoHom]

noncomputable def A1powEquiv (r : ℕ) :
    discGroup (EvenGram.A1pow r) ≃+ (Fin r → ZMod 2) :=
  QuotientAddGroup.liftEquiv (discRel (EvenGram.A1pow r)) (zmodTwoHom_surjective r)
    (by rw [zmodTwoHom_ker])

lemma A1pow_Ginv_eq (r : ℕ) :
    (EvenGram.A1pow r).Ginv = Matrix.diagonal (fun _ : Fin r => ((1 / 2 : ℚ))) := by
  rw [EvenGram.Ginv]
  have hGq : (EvenGram.A1pow r).Gq = Matrix.diagonal (fun _ : Fin r => ((2 : ℚ))) := by
    ext i j
    simp [EvenGram.Gq, EvenGram.A1pow, EvenGram.diag, Matrix.diagonal_apply]
  rw [hGq]
  apply Matrix.inv_eq_left_inv
  simp [Matrix.diagonal_mul_diagonal]

lemma A1pow_qform (r : ℕ) (v : Fin r → ℤ) :
    (EvenGram.A1pow r).qform v = ∑ i : Fin r, ((v i : ℚ) ^ 2) / 4 := by
  rw [EvenGram.qform, EvenGram.bform, A1pow_Ginv_eq]
  simp only [dotProduct, zq_apply, Matrix.mulVec_diagonal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `(a mod 2)² ≡ a² (mod 4)`. -/
lemma sq_zmod_four_eq_of_mod_two (a r : ℤ) (h : (a : ZMod 2) = (r : ZMod 2)) :
    (a : ZMod 4) ^ 2 = (r : ZMod 4) ^ 2 := by
  have h' : a ≡ r [ZMOD 2] := (ZMod.intCast_eq_intCast_iff a r 2).mp h
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd).mp h'
  have h4 : ((a ^ 2 : ℤ) : ZMod 4) = ((r ^ 2 : ℤ) : ZMod 4) := by
    rw [ZMod.intCast_eq_intCast_iff]
    rw [Int.modEq_iff_dvd]
    refine ⟨k * (r - k), ?_⟩
    have ha : a = r - 2 * k := by linarith
    rw [ha]
    ring
  push_cast at h4
  exact h4

lemma Cform_one_one_eq (a : ℤ) :
    Cform 1 1 ((a : ZMod 2)) = ratQZ (((a : ℚ) ^ 2) / 4) := by
  have hR : ratQZ (((a : ℚ) ^ 2) / 4)
      = (((a ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ (1 + 1))) := by
    unfold ratQZ
    push_cast
    norm_num
  rw [hR]
  have hL : Cform 1 1 ((a : ZMod 2)) =
      ((((((a : ZMod 2).val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ (1 + 1))) : QZ) := by
    simp [Cform]
  rw [hL]
  rw [QZ.coe_div_two_pow_eq_iff]
  have hm : ((((a : ZMod 2).val : ℤ) : ZMod 2) = (a : ZMod 2)) := by
    push_cast
    exact ZMod.natCast_zmod_val (a : ZMod 2)
  have h := sq_zmod_four_eq_of_mod_two (((a : ZMod 2).val : ℤ)) a hm
  push_cast at h ⊢
  exact h

lemma isometric_disc_A1pow_apply (r : ℕ) (x : discGroup (EvenGram.A1pow r)) :
    finOrth (fun _ : Fin r => Cform 1 1) (A1powEquiv r x)
      = discForm (EvenGram.A1pow r) x := by
  induction x using QuotientAddGroup.induction_on with
  | _ v =>
    have he : A1powEquiv r (QuotientAddGroup.mk v) = fun i => (v i : ZMod 2) := rfl
    rw [he]
    simp only [finOrth]
    rw [discForm_mk]
    simp only [discFormQ, A1pow_qform]
    change (∑ i : Fin r, Cform 1 1 ((v i : ZMod 2)))
      = ratQZ (∑ i : Fin r, ((v i : ℚ) ^ 2) / 4)
    calc (∑ i : Fin r, Cform 1 1 ((v i : ZMod 2)))
        = ∑ i : Fin r, ratQZ (((v i : ℚ) ^ 2) / 4) :=
          Finset.sum_congr rfl (fun i _ => Cform_one_one_eq (v i))
      _ = ratQZ (∑ i : Fin r, ((v i : ℚ) ^ 2) / 4) := by
          simpa using ratQZ_sum (Finset.univ : Finset (Fin r))
            (fun i => ((v i : ℚ) ^ 2) / 4)

theorem isometric_disc_A1pow (r : ℕ) :
    Isometric (discForm (EvenGram.A1pow r)) (finOrth (fun _ : Fin r => Cform 1 1)) :=
  ⟨A1powEquiv r, isometric_disc_A1pow_apply r⟩

theorem hasPhase_A1pow (r : ℕ) : HasPhase (discForm (EvenGram.A1pow r)) (r : ZMod 8) := by
  have h1 : HasPhase (finOrth (fun _ : Fin r => Cform 1 1))
      (∑ _ : Fin r, (1 : ZMod 8)) :=
    hasPhase_finOrth_phase (fun _ => hasPhase_Cform_one_one)
  have h2 : HasPhase (finOrth (fun _ : Fin r => Cform 1 1)) (r : ZMod 8) := by
    convert h1 using 1
    simp
  exact hasPhase_congr (A1powEquiv r).symm (fun y => by
    have h := isometric_disc_A1pow_apply r ((A1powEquiv r).symm y)
    simpa using h.symm) h2

/-- **Milgram congruence for `A₁^r`**: `c(A₁^r) = r = σ(A₁^r) mod 8`. -/
theorem milgram_A1pow (r : ℕ) :
    HasPhase (discForm (EvenGram.A1pow r)) (EvenGram.A1pow r).signatureMod8 := by
  rw [EvenGram.A1pow_signatureMod8]
  exact hasPhase_A1pow r

/-! ### Unimodular lattices -/

lemma hasPhase_of_subsingleton {A : Type*} [AddCommGroup A] [Fintype A]
    {q : A → QZ} (hq : IsQuadraticForm q) (hsub : Subsingleton A) : HasPhase q 0 := by
  have hcard : Fintype.card A = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨0, fun y => hsub.elim y 0⟩
  have hsum : gaussSum q = 1 := by
    unfold gaussSum
    rw [Finset.sum_eq_single (0 : A)]
    · rw [hq.map_zero, cexp_zero]
    · intro x _ hx
      exact absurd (hsub.elim x 0) hx
    · simp
  rw [HasPhase, ZMod.val_zero, pow_zero, tau, hsum, hcard]
  simp

theorem hasPhase_discForm_of_det_natAbs_one {n : ℕ} (D : EvenGram n)
    (h : D.G.det.natAbs = 1) : HasPhase (discForm D) 0 :=
  hasPhase_of_subsingleton (isQuadraticForm_discForm D)
    (subsingleton_discGroup_of_det_natAbs_eq_one D h)

theorem hasPhase_discForm_unimodular_rank {n : ℕ} (D : EvenGram n)
    (h : D.G.det.natAbs = 1) (hn : n % 8 = 0) :
    HasPhase (discForm D) (n : ZMod 8) := by
  have hn0 : (n : ZMod 8) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero hn
  rw [hn0]
  exact hasPhase_discForm_of_det_natAbs_one D h

/-- **Milgram congruence for positive definite unimodular even lattices of rank
divisible by `8`**: `c(L) = σ(L) = n ≡ 0 (mod 8)`. -/
theorem milgram_posDef_unimodular {n : ℕ} (D : EvenGram n)
    (hpos : (realForm D.G).PosDef) (hdet : D.G.det.natAbs = 1) (hn : n % 8 = 0) :
    HasPhase (discForm D) D.signatureMod8 := by
  rw [EvenGram.signatureMod8_of_posDef D hpos]
  exact hasPhase_discForm_unimodular_rank D hdet hn

/-! ### Positive definiteness from integer `L D Lᵀ` certificates -/

lemma mulVec_transpose_ne_zero_of_lowerTriangular_real {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ) (hL : ∀ i j, i < j → L i j = 0)
    (hdiag : ∀ i, L i i ≠ 0) {v : Fin n → ℝ} (hv : v ≠ 0) :
    Lᵀ.mulVec v ≠ 0 := by
  intro h
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hS : (Finset.univ.filter (fun i : Fin n => v i ≠ 0)).Nonempty :=
    ⟨i₀, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hi₀⟩
  let j := (Finset.univ.filter (fun i : Fin n => v i ≠ 0)).max' hS
  have hjmem : j ∈ Finset.univ.filter (fun i : Fin n => v i ≠ 0) := Finset.max'_mem _ hS
  have hj : v j ≠ 0 := by simpa using hjmem
  have hmax : ∀ k, j < k → v k = 0 := by
    intro k hk
    by_contra hkne
    have hkmem : k ∈ Finset.univ.filter (fun i : Fin n => v i ≠ 0) := by simp [hkne]
    have hle : k ≤ j := Finset.le_max' _ k hkmem
    exact not_lt_of_ge hle hk
  have hwj : (Lᵀ.mulVec v) j = 0 := by rw [h]; rfl
  simp only [Matrix.mulVec, dotProduct] at hwj
  have hsum : ∑ i, (Lᵀ) j i * v i = L j j * v j := by
    refine Finset.sum_eq_single j ?_ ?_
    · intro i _ hi
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · rw [Matrix.transpose_apply, hL i j hlt, zero_mul]
      · rw [hmax i hgt, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  rw [hsum] at hwj
  exact mul_ne_zero (hdiag j) hj hwj

lemma realForm_eq_dotProduct_mulVec {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℝ) :
    realForm G x = x ⬝ᵥ ((G.map (Int.cast : ℤ → ℝ)).mulVec x) := by
  rw [realForm_apply]
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma dotProduct_mulVec_ldl_real {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (v : Fin n → ℝ) :
    v ⬝ᵥ ((L * Matrix.diagonal d * Lᵀ).mulVec v)
      = ∑ i, d i * ((Lᵀ.mulVec v) i)^2 := by
  set w := Lᵀ.mulVec v
  have h1 : (L * Matrix.diagonal d * Lᵀ).mulVec v
      = L.mulVec ((Matrix.diagonal d).mulVec w) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [h1]
  have h2 : v ⬝ᵥ (L.mulVec ((Matrix.diagonal d).mulVec w))
      = w ⬝ᵥ ((Matrix.diagonal d).mulVec w) := by
    have h := Matrix.dotProduct_transpose_mulVec (A := Lᵀ) (x := v)
      (y := (Matrix.diagonal d).mulVec w)
    simp only [Matrix.transpose_transpose] at h
    rw [h, dotProduct_comm]
  rw [h2]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- An integer `L D Lᵀ` certificate `m • G = L D Lᵀ` with `m > 0`, `D > 0` and `L`
lower triangular with nonzero diagonal shows that `realForm G` is positive definite. -/
lemma realForm_posDef_of_integer_ldl_certificate {n : ℕ}
    (G L : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (m : ℤ)
    (hm : 0 < m) (hd : ∀ i, 0 < d i)
    (hL : ∀ i j, i < j → L i j = 0) (hdiag : ∀ i, L i i ≠ 0)
    (hcert : m • G = L * Matrix.diagonal d * Lᵀ) :
    (realForm G).PosDef := by
  let Lr : Matrix (Fin n) (Fin n) ℝ := L.map (Int.cast : ℤ → ℝ)
  let dr : Fin n → ℝ := fun i => (d i : ℝ) / (m : ℝ)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hdr : ∀ i, 0 < dr i := fun i => div_pos (by exact_mod_cast hd i) hmR
  have hLr : ∀ i j, i < j → Lr i j = 0 := by
    intro i j hij
    simp [Lr, hL i j hij]
  have hdiagr : ∀ i, Lr i i ≠ 0 := by
    intro i
    have := hdiag i
    simpa [Lr] using (Int.cast_ne_zero.mpr this : ((L i i : ℤ) : ℝ) ≠ 0)
  have hcertR : G.map (Int.cast : ℤ → ℝ) = Lr * Matrix.diagonal dr * Lrᵀ := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M.map (Int.cast : ℤ → ℝ)) hcert
    have hLHS : ((m : ℤ) • G).map (Int.cast : ℤ → ℝ)
        = (m : ℝ) • G.map (Int.cast : ℤ → ℝ) := by
      rw [Matrix.map_smul' (Int.cast : ℤ → ℝ) m G (fun a b => by push_cast; ring)]
    have hRHS : (L * Matrix.diagonal d * Lᵀ).map (Int.cast : ℤ → ℝ)
        = Lr * Matrix.diagonal (fun i => (d i : ℝ)) * Lrᵀ := by
      change (Int.castRingHom ℝ).mapMatrix (L * Matrix.diagonal d * Lᵀ) = _
      rw [map_mul, map_mul]
      simp only [RingHom.mapMatrix_apply, Matrix.diagonal_map (f := Int.castRingHom ℝ) (by simp),
        Matrix.transpose_map]
      rfl
    rw [hLHS, hRHS] at h
    have hD : Matrix.diagonal dr = (1 / (m : ℝ)) • Matrix.diagonal (fun i => (d i : ℝ)) := by
      rw [← Matrix.diagonal_smul]
      congr 1
      funext i
      simp [dr, Pi.smul_apply, div_eq_inv_mul]
    rw [hD]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [← h, smul_smul]
    field_simp
    simp
  intro x hx
  have hw : Lrᵀ.mulVec x ≠ 0 :=
    mulVec_transpose_ne_zero_of_lowerTriangular_real Lr hLr hdiagr hx
  have hpos : 0 < ∑ i, dr i * ((Lrᵀ.mulVec x) i)^2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
    have hnonneg : ∀ i, 0 ≤ dr i * ((Lrᵀ.mulVec x) i)^2 := by
      intro i
      have h1 : 0 < dr i := hdr i
      have h2 : 0 ≤ ((Lrᵀ.mulVec x) i)^2 := sq_nonneg _
      positivity
    have hpos' : 0 < dr i₀ * ((Lrᵀ.mulVec x) i₀)^2 := by
      have h2 : 0 < ((Lrᵀ.mulVec x) i₀)^2 := by
        rw [pow_two]
        exact mul_self_pos.mpr hi₀
      exact mul_pos (hdr i₀) h2
    exact lt_of_lt_of_le hpos' (Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i₀))
  rw [realForm_eq_dotProduct_mulVec, hcertR, dotProduct_mulVec_ldl_real]
  exact hpos

/-! ### The `E₈` Cartan matrix -/

def E8L : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 60,   0,   0,  0,  0,  0,  0,  0;
       0,  60,   0,  0,  0,  0,  0,  0;
     -30,   0,  60,  0,  0,  0,  0,  0;
       0, -30, -40, 60,  0,  0,  0,  0;
       0,   0,   0, -72, 60,  0,  0,  0;
       0,   0,   0,  0, -75, 60,  0,  0;
       0,   0,   0,  0,  0, -80, 60,  0;
       0,   0,   0,  0,  0,  0, -90, 60]

def E8D : Fin 8 → ℤ := ![120, 120, 90, 50, 48, 45, 40, 30]

lemma E8_ldl_int :
    (216000 : ℤ) • CartanMatrix.E₈ = E8L * Matrix.diagonal E8D * E8Lᵀ := by
  decide

/-- The `E₈` Gram matrix as an `EvenGram`. -/
def E8Gram : EvenGram 8 where
  G := CartanMatrix.E₈
  isSymm := CartanMatrix.E₈_isSymm
  even_diag := by
    intro i
    rw [CartanMatrix.E₈_diag]
    norm_num
  det_ne_zero := by
    rw [CartanMatrix.E₈_det]
    norm_num

lemma E8_posDef : (realForm E8Gram.G).PosDef := by
  apply realForm_posDef_of_integer_ldl_certificate (G := CartanMatrix.E₈)
    (L := E8L) (d := E8D) (m := 216000)
  · norm_num
  · intro i; fin_cases i <;> norm_num [E8D]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [E8L]
  · intro i; fin_cases i <;> norm_num [E8L]
  · exact E8_ldl_int

theorem hasPhase_E8 : HasPhase (discForm E8Gram) (8 : ZMod 8) := by
  rw [show (8 : ZMod 8) = 0 by decide]
  exact hasPhase_discForm_of_det_natAbs_one E8Gram (by
    show CartanMatrix.E₈.det.natAbs = 1
    rw [CartanMatrix.E₈_det]
    norm_num)

/-- **Milgram congruence for `E₈`**. -/
theorem milgram_E8 : HasPhase (discForm E8Gram) E8Gram.signatureMod8 := by
  rw [EvenGram.signatureMod8, EvenGram.signature_of_posDef E8Gram E8_posDef]
  simpa using hasPhase_E8

/-! ### The even unimodular rank-16 lattice `D₁₆⁺` -/

def D16PlusMatrix : Matrix (Fin 16) (Fin 16) ℤ :=
  !![         2,   0,   0,   0,  -1,   0,   0,   0,  -1,   0,   0,   0,   0,   0,   0,   0;
        0,   2,   0,   0,   0,   0,   0,  -1,   0,   0,   0,   0,   0,   0,   0,   0;
        0,   0,   2,   0,   0,   0,   0,   0,   0,   0,   0,   0,  -1,  -1,   0,   0;
        0,   0,   0,   2,   0,  -1,   0,   0,  -1,   0,   0,   0,   0,   0,   0,   0;
       -1,   0,   0,   0,   2,   0,   0,   0,   0,   0,  -1,   0,   0,   0,   0,   0;
        0,   0,   0,  -1,   0,   2,   0,   0,   0,  -1,   0,   0,   0,   0,   0,   0;
        0,   0,   0,   0,   0,   0,   2,  -1,   0,   0,   0,   1,   0,   0,   0,   0;
        0,  -1,   0,   0,   0,   0,  -1,   2,   0,  -1,   0,   0,   0,   0,   0,   0;
       -1,   0,   0,  -1,   0,   0,   0,   0,   2,   0,   0,   0,   0,   0,   0,   0;
        0,   0,   0,   0,   0,  -1,   0,  -1,   0,   2,   0,   0,   0,   0,   0,   0;
        0,   0,   0,   0,  -1,   0,   0,   0,   0,   0,   2,   0,   0,  -1,   0,   0;
        0,   0,   0,   0,   0,   0,   1,   0,   0,   0,   0,   4,   0,   0,   0,   0;
        0,   0,  -1,   0,   0,   0,   0,   0,   0,   0,   0,   0,   2,   0,   0,  -1;
        0,   0,  -1,   0,   0,   0,   0,   0,   0,   0,  -1,   0,   0,   2,   0,   0;
        0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   2,  -1;
        0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,  -1,   0,  -1,   2]

def D16L : Matrix (Fin 16) (Fin 16) ℤ :=
  !![    6,   0,   0,   0,   0,   0,   0,   0,   0,    0,   0,   0,   0,    0,   0,   0;
        0,   6,   0,   0,   0,   0,   0,   0,   0,    0,   0,   0,   0,    0,   0,   0;
        0,   0,   6,   0,   0,   0,   0,   0,   0,    0,   0,   0,   0,    0,   0,   0;
        0,   0,   0,   6,   0,   0,   0,   0,   0,    0,   0,   0,   0,    0,   0,   0;
       -3,   0,   0,   0,   6,   0,   0,   0,   0,    0,   0,   0,   0,    0,   0,   0;
        0,   0,   0,  -3,   0,   6,   0,   0,   0,    0,   0,   0,   0,    0,   0,   0;
        0,   0,   0,   0,   0,   0,   6,   0,   0,    0,   0,   0,   0,    0,   0,   0;
        0,  -3,   0,   0,   0,   0,  -3,   6,   0,    0,   0,   0,   0,    0,   0,   0;
       -3,   0,   0,  -3,  -2,  -2,   0,   0,   6,    0,   0,   0,   0,    0,   0,   0;
        0,   0,   0,   0,   0,  -4,   0,  -6,  -3,    6,   0,   0,   0,    0,   0,   0;
        0,   0,   0,   0,  -4,   0,   0,   0,  -3,   -6,   6,   0,   0,    0,   0,   0;
        0,   0,   0,   0,   0,   0,   3,   3,   0,   18,   3,   6,   0,    0,   0,   0;
        0,   0,  -3,   0,   0,   0,   0,   0,   0,    0,   0,   0,   6,    0,   0,   0;
        0,   0,  -3,   0,   0,   0,   0,   0,   0,    0,  -6,   2,  -2,    6,   0,   0;
        0,   0,   0,   0,   0,   0,   0,   0,   0,    0,   0,   0,   0,    0,   6,   0;
        0,   0,   0,   0,   0,   0,   0,   0,   0,    0,   0,   0,  -4,  -12,  -3,   6]

def D16D : Fin 16 → ℤ := ![12, 12, 12, 12, 9, 9, 12, 6, 4, 1, 6, 9, 9, 1, 12, 1]

theorem D16PlusMatrix_det : D16PlusMatrix.det = 1 := by
  simp only [D16PlusMatrix, norm_det]

lemma D16Plus_ldl_int :
    (216 : ℤ) • D16PlusMatrix = D16L * Matrix.diagonal D16D * D16Lᵀ := by
  decide

/-- The `D₁₆⁺` Gram matrix as an `EvenGram`. -/
def D16PlusGram : EvenGram 16 where
  G := D16PlusMatrix
  isSymm := by
    unfold D16PlusMatrix
    decide
  even_diag := by
    intro i
    fin_cases i <;> decide
  det_ne_zero := by
    rw [D16PlusMatrix_det]
    norm_num

lemma D16Plus_posDef : (realForm D16PlusGram.G).PosDef := by
  apply realForm_posDef_of_integer_ldl_certificate (G := D16PlusMatrix)
    (L := D16L) (d := D16D) (m := 216)
  · norm_num
  · intro i; fin_cases i <;> norm_num [D16D]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [D16L] at hij ⊢
  · intro i; fin_cases i <;> norm_num [D16L]
  · exact D16Plus_ldl_int

theorem hasPhase_D16Plus : HasPhase (discForm D16PlusGram) (16 : ZMod 8) := by
  rw [show (16 : ZMod 8) = 0 by decide]
  exact hasPhase_discForm_of_det_natAbs_one D16PlusGram (by
    show D16PlusMatrix.det.natAbs = 1
    rw [D16PlusMatrix_det]
    norm_num)

/-- **Milgram congruence for `D₁₆⁺`**. -/
theorem milgram_D16Plus : HasPhase (discForm D16PlusGram) D16PlusGram.signatureMod8 := by
  rw [EvenGram.signatureMod8, EvenGram.signature_of_posDef D16PlusGram D16Plus_posDef]
  simpa using hasPhase_D16Plus

/-! ### Orthogonal sums: `E₈ ⊕ E₈` -/

theorem hasPhase_discForm_orth {n m : ℕ} (D : EvenGram n) (E : EvenGram m) {c d : ZMod 8}
    (hD : HasPhase (discForm D) c) (hE : HasPhase (discForm E) d) :
    HasPhase (discForm (D.orth E)) (c + d) := by
  obtain ⟨e, he⟩ := isometric_disc_orth D E
  exact hasPhase_congr e.symm (fun y => by
    have h := he (e.symm y)
    simpa using h.symm) (hasPhase_orth hD hE)

theorem hasPhase_E8_orth_E8 :
    HasPhase (discForm (E8Gram.orth E8Gram)) (16 : ZMod 8) := by
  have h := hasPhase_discForm_orth E8Gram E8Gram hasPhase_E8 hasPhase_E8
  convert h using 1
  decide

/-- **Milgram congruence for `E₈ ⊕ E₈`**. -/
theorem milgram_E8_orth_E8 :
    HasPhase (discForm (E8Gram.orth E8Gram)) (E8Gram.orth E8Gram).signatureMod8 := by
  rw [EvenGram.signatureMod8_orth,
    EvenGram.signatureMod8_of_posDef E8Gram E8_posDef]
  convert hasPhase_E8_orth_E8 using 1
  decide

end PaperA

#print axioms PaperA.discForm_isFiniteMetricGroup
#print axioms PaperA.card_discGroup
#print axioms PaperA.isometric_disc_neg
#print axioms PaperA.isometric_disc_orth
#print axioms PaperA.hasPhase_A1pow
#print axioms PaperA.milgram_A1pow
#print axioms PaperA.hasPhase_E8
#print axioms PaperA.milgram_E8
#print axioms PaperA.hasPhase_D16Plus
#print axioms PaperA.milgram_D16Plus
#print axioms PaperA.hasPhase_E8_orth_E8
#print axioms PaperA.milgram_E8_orth_E8
#print axioms PaperA.hasPhase_discForm_unimodular_rank
#print axioms PaperA.milgram_posDef_unimodular

open Matrix

namespace PaperA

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

lemma legendreSym_three_one : legendreSym 3 (1 : ℤ) = 1 := by decide

theorem hasPhase_A2 : HasPhase (discForm A2Gram) 2 := by
  have h := hasPhase_cyclicForm_odd_p3 3 0 (by norm_num) 1 (by decide) (by decide)
  rw [legendreSym_three_one] at h
  norm_num at h
  obtain ⟨e, he⟩ := isometric_disc_A2
  exact hasPhase_congr e.symm (fun y => by
    have h' := he (e.symm y)
    simpa using h'.symm) h

lemma A2_posDef : (realForm A2Gram.G).PosDef := by
  intro x hx
  have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext i
    fin_cases i <;> simp [h.1, h.2]
  have hform : realForm A2Gram.G x = (x 0)^2 + (x 0 - x 1)^2 + (x 1)^2 := by
    rw [realForm_apply]
    simp [A2Gram, A2Matrix, Fin.sum_univ_two]
    ring
  rw [hform]
  have hpos : 0 < (x 0)^2 + (x 1)^2 := by
    rcases hx' with h | h
    · have : 0 < (x 0)^2 := pow_two_pos_of_ne_zero h
      nlinarith [sq_nonneg (x 1)]
    · have : 0 < (x 1)^2 := pow_two_pos_of_ne_zero h
      nlinarith [sq_nonneg (x 0)]
  nlinarith [sq_nonneg (x 0 - x 1)]

theorem milgram_A2 :
    HasPhase (discForm A2Gram) A2Gram.signatureMod8 := by
  rw [EvenGram.signatureMod8, EvenGram.signature_of_posDef A2Gram A2_posDef]
  simpa using hasPhase_A2

end PaperA

#print axioms PaperA.hasPhase_A2
#print axioms PaperA.milgram_A2

namespace PaperA

/-! ## The model bridge: `QZ = ℝ/ℤ` versus `ℚ/ℤ` -/

section GroupBridge

/-- The rational model of the value group: `ℚ ⧸ ℤ`. -/
abbrev RatQZ : Type := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

/-- `ℚ →+ ℝ` as an additive homomorphism. -/
noncomputable def ratCastAddHom : ℚ →+ ℝ where
  toFun := fun q => (q : ℝ)
  map_zero' := by simp
  map_add' := by intro a b; push_cast; ring

/-- The projection `ℝ →+ ℝ/ℤ = QZ`. -/
noncomputable def ratProjQZ : ℝ →+ QZ :=
  QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))

/-- The canonical embedding `ℚ/ℤ → ℝ/ℤ = QZ` induced by `ℚ ↪ ℝ`. -/
noncomputable def ratToQZ : RatQZ →+ QZ :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ)) (ratProjQZ.comp ratCastAddHom)
    (by
      intro x hx
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, ratProjQZ, ratCastAddHom,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk, QuotientAddGroup.mk'_apply]
      rw [← hk]
      simp only [zsmul_eq_mul, mul_one]
      exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨k, by push_cast; ring⟩)

@[simp] lemma ratToQZ_mk (r : ℚ) :
    ratToQZ (QuotientAddGroup.mk r) = ((r : ℝ) : QZ) := by
  simp [ratToQZ, ratProjQZ, ratCastAddHom]

lemma RatQZ.mk_eq_zero_iff (r : ℚ) : (QuotientAddGroup.mk r : RatQZ) = 0 ↔ ∃ k : ℤ, (k : ℚ) = r := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by simpa using hk⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, by simp⟩

lemma RatQZ.mk_eq_mk_iff (a b : ℚ) :
    (QuotientAddGroup.mk a : RatQZ) = QuotientAddGroup.mk b ↔ ∃ k : ℤ, a - b = k := by
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by simpa using hk.symm⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by simpa using hk.symm⟩

lemma RatQZ.mk_eq_mk_of_sub_eq_int (a b : ℚ) (h : ∃ k : ℤ, a - b = k) :
    (QuotientAddGroup.mk a : RatQZ) = QuotientAddGroup.mk b :=
  (RatQZ.mk_eq_mk_iff a b).mpr h

lemma ratToQZ_injective : Function.Injective ratToQZ := by
  intro a b hab
  induction a using QuotientAddGroup.induction_on with | _ a =>
  induction b using QuotientAddGroup.induction_on with | _ b =>
  rw [ratToQZ_mk, ratToQZ_mk] at hab
  obtain ⟨m, hm⟩ := (QZ.coe_eq_iff (a : ℝ) (b : ℝ)).mp hab
  have hmq : (m : ℚ) = a - b := by exact_mod_cast hm
  rw [QuotientAddGroup.eq_iff_sub_mem]
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, by simpa using hmq⟩

/-- Every torsion element of `QZ = ℝ/ℤ` comes from `ℚ/ℤ`. -/
lemma exists_ratQZ_of_nsmul_eq_zero {x : QZ} {n : ℕ} (hn : n ≠ 0) (hx : n • x = 0) :
    ∃ y : RatQZ, ratToQZ y = x := by
  induction x using QuotientAddGroup.induction_on with | _ r =>
  rw [← AddCircle.coe_nsmul] at hx
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hx
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [nsmul_eq_mul, zsmul_eq_mul, mul_one] at hk
  refine ⟨QuotientAddGroup.mk ((k : ℚ) / n), ?_⟩
  rw [ratToQZ_mk, QZ.coe_eq_iff]
  refine ⟨0, ?_⟩
  have h1 : (((k : ℚ) / n : ℚ) : ℝ) = (k : ℝ) / (n : ℝ) := by push_cast; ring
  rw [h1, hk]
  field_simp
  ring

/-- Values of a quadratic form on a finite group are torsion. -/
lemma exists_nsmul_eq_zero_quadValue {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hq : IsQuadraticForm q) (a : A) : ∃ n : ℕ, n ≠ 0 ∧ n • q a = 0 := by
  have hcard : 0 < Fintype.card A := Fintype.card_pos
  refine ⟨(Fintype.card A) ^ 2, by positivity, ?_⟩
  have hN : ((Fintype.card A : ℤ)) • a = 0 := by
    rw [natCast_zsmul]
    exact card_nsmul_eq_zero
  have h := hq.quad_zsmul (Fintype.card A : ℤ) a
  rw [hN, hq.map_zero] at h
  have h2 : ((Fintype.card A : ℤ) ^ 2) = (((Fintype.card A) ^ 2 : ℕ) : ℤ) := by push_cast; ring
  rw [h2, natCast_zsmul] at h
  exact h.symm

/-- Every value of a quadratic form on a finite group is the image of a rational model value. -/
lemma exists_ratQZ_quadValue {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hq : IsQuadraticForm q) (a : A) : ∃ y : RatQZ, ratToQZ y = q a := by
  obtain ⟨n, hn, hx⟩ := exists_nsmul_eq_zero_quadValue hq a
  exact exists_ratQZ_of_nsmul_eq_zero hn hx

/-- The rational lift of a `QZ`-valued quadratic form on a finite group: the unique
`ℚ/ℤ`-valued form whose image under `ratToQZ` is `q`. -/
noncomputable def ratLift {A : Type*} [AddCommGroup A] [Fintype A] (q : A → QZ)
    (hq : IsQuadraticForm q) : A → RatQZ :=
  fun a => Classical.choose (exists_ratQZ_quadValue hq a)

lemma ratToQZ_ratLift {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hq : IsQuadraticForm q) (a : A) : ratToQZ (ratLift q hq a) = q a :=
  Classical.choose_spec (exists_ratQZ_quadValue hq a)

lemma ratLift_unique {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hq : IsQuadraticForm q) (q' : A → RatQZ) (h : ∀ a, ratToQZ (q' a) = q a) :
    q' = ratLift q hq := by
  funext a
  exact ratToQZ_injective (by rw [h, ratToQZ_ratLift])

end GroupBridge

/-! ### Forms over `ℚ/ℤ` and their transport to `QZ` -/

section RatForms

variable {A : Type*} [AddCommGroup A]

/-- The polar form of a `ℚ/ℤ`-valued quadratic form. -/
def polarRat (q : A → RatQZ) (x y : A) : RatQZ := q (x + y) - q x - q y

/-- A quadratic form with values in `ℚ/ℤ`. -/
structure IsQuadraticFormRat (q : A → RatQZ) : Prop where
  map_zero : q 0 = 0
  map_neg : ∀ x, q (-x) = q x
  polar_add_left : ∀ x y z, polarRat q (x + y) z = polarRat q x z + polarRat q y z
  polar_add_right : ∀ x y z, polarRat q x (y + z) = polarRat q x y + polarRat q x z

/-- Non-degeneracy of a `ℚ/ℤ`-valued form. -/
def IsNonDegenerateRat (q : A → RatQZ) : Prop :=
  ∀ x : A, (∀ y : A, polarRat q x y = 0) → x = 0

/-- A finite metric group in the rational model. -/
def IsFiniteMetricGroupRat (q : A → RatQZ) : Prop :=
  IsQuadraticFormRat q ∧ IsNonDegenerateRat q

lemma ratToQZ_polarRat (q : A → RatQZ) (x y : A) :
    ratToQZ (polarRat q x y) = polar (fun a => ratToQZ (q a)) x y := by
  simp only [polarRat, polar, map_sub]

/-- Pushing a rational form forward along `ℚ/ℤ ↪ ℝ/ℤ`. -/
noncomputable def pushRat (q : A → RatQZ) : A → QZ := fun a => ratToQZ (q a)

@[simp] lemma pushRat_apply (q : A → RatQZ) (a : A) : pushRat q a = ratToQZ (q a) := rfl

lemma isQuadraticForm_push_iff {q : A → RatQZ} :
    IsQuadraticForm (pushRat q) ↔ IsQuadraticFormRat q := by
  constructor
  · intro h
    have h' : IsQuadraticForm (fun a => ratToQZ (q a)) := h
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ratToQZ_injective (by
        show ratToQZ (q 0) = ratToQZ 0
        rw [map_zero, h'.map_zero])
    · intro x
      exact ratToQZ_injective (h'.map_neg x)
    · intro x y z
      apply ratToQZ_injective
      rw [map_add]
      have ha := h'.polar_add_left x y z
      rwa [← ratToQZ_polarRat, ← ratToQZ_polarRat, ← ratToQZ_polarRat] at ha
    · intro x y z
      apply ratToQZ_injective
      rw [map_add]
      have ha := h'.polar_add_right x y z
      rwa [← ratToQZ_polarRat, ← ratToQZ_polarRat, ← ratToQZ_polarRat] at ha
  · rintro ⟨h0, hn, h1, h2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ratToQZ (q 0) = 0
      rw [h0, map_zero]
    · intro x
      show ratToQZ (q (-x)) = ratToQZ (q x)
      rw [hn x]
    · intro x y z
      change polar (fun a => ratToQZ (q a)) (x + y) z =
        polar (fun a => ratToQZ (q a)) x z + polar (fun a => ratToQZ (q a)) y z
      rw [← ratToQZ_polarRat, ← ratToQZ_polarRat, ← ratToQZ_polarRat, h1 x y z, map_add]
    · intro x y z
      change polar (fun a => ratToQZ (q a)) x (y + z) =
        polar (fun a => ratToQZ (q a)) x y + polar (fun a => ratToQZ (q a)) x z
      rw [← ratToQZ_polarRat, ← ratToQZ_polarRat, ← ratToQZ_polarRat, h2 x y z, map_add]

lemma isNonDegenerate_push_iff {q : A → RatQZ} :
    IsNonDegenerate (pushRat q) ↔ IsNonDegenerateRat q := by
  constructor
  · intro h x hx
    apply h x
    intro y
    change polar (fun a => ratToQZ (q a)) x y = 0
    rw [← ratToQZ_polarRat, hx y, map_zero]
  · intro h x hx
    apply h x
    intro y
    have h' := hx y
    change polar (fun a => ratToQZ (q a)) x y = 0 at h'
    rw [← ratToQZ_polarRat] at h'
    exact ratToQZ_injective (by rw [h', map_zero])

lemma isFiniteMetricGroup_push_iff {q : A → RatQZ} :
    IsFiniteMetricGroup (pushRat q) ↔ IsFiniteMetricGroupRat q := by
  unfold IsFiniteMetricGroup IsFiniteMetricGroupRat
  rw [isQuadraticForm_push_iff, isNonDegenerate_push_iff]

lemma isQuadraticFormRat_ratLift {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hq : IsQuadraticForm q) : IsQuadraticFormRat (ratLift q hq) :=
  isQuadraticForm_push_iff.mp (by
    have hfun : pushRat (ratLift q hq) = q := by
      funext a; exact ratToQZ_ratLift hq a
    rw [hfun]; exact hq)

lemma pushRat_ratLift {A : Type*} [AddCommGroup A] [Fintype A] (q : A → QZ)
    (hq : IsQuadraticForm q) : pushRat (ratLift q hq) = q := by
  funext a; exact ratToQZ_ratLift hq a

lemma ratLift_pushRat {A : Type*} [AddCommGroup A] [Fintype A] (q : A → RatQZ)
    (hq : IsQuadraticForm (pushRat q)) : ratLift (pushRat q) hq = q :=
  (ratLift_unique hq q (fun _ => rfl)).symm

lemma isFiniteMetricGroup_ratLift_iff {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hq : IsQuadraticForm q) :
    IsFiniteMetricGroupRat (ratLift q hq) ↔ IsFiniteMetricGroup q := by
  rw [← isFiniteMetricGroup_push_iff, pushRat_ratLift]

/-! ### The exponential character and Gauss sums in the rational model -/

/-- The character `ℚ/ℤ → ℂ`, `x ↦ exp(2πi x)`, transported from `QZ`. -/
noncomputable def cexpRat (x : RatQZ) : ℂ := cexp (ratToQZ x)

lemma cexpRat_mk (r : ℚ) :
    cexpRat (QuotientAddGroup.mk r) = Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) := by
  simp only [cexpRat, ratToQZ_mk, cexp]
  rw [AddCircle.toCircle_apply_mk]
  rw [Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- The Gauss sum of a `ℚ/ℤ`-valued form. -/
noncomputable def gaussSumRat {A : Type*} [AddCommGroup A] [Fintype A] (q : A → RatQZ) : ℂ :=
  ∑ a, cexpRat (q a)

/-- The normalised Gauss sum of a `ℚ/ℤ`-valued form. -/
noncomputable def tauRat {A : Type*} [AddCommGroup A] [Fintype A] (q : A → RatQZ) : ℂ :=
  gaussSumRat q / (Real.sqrt (Fintype.card A) : ℂ)

/-- The Gauss-sum phase in the rational model. -/
def HasPhaseRat {A : Type*} [AddCommGroup A] [Fintype A] (q : A → RatQZ) (c : ZMod 8) : Prop :=
  tauRat q = zeta8 ^ c.val

lemma gaussSum_pushRat {A : Type*} [AddCommGroup A] [Fintype A] (q : A → RatQZ) :
    gaussSum (pushRat q) = gaussSumRat q := rfl

lemma tau_pushRat {A : Type*} [AddCommGroup A] [Fintype A] (q : A → RatQZ) :
    tau (pushRat q) = tauRat q := rfl

lemma hasPhase_push_iff {A : Type*} [AddCommGroup A] [Fintype A] (q : A → RatQZ) (c : ZMod 8) :
    HasPhase (pushRat q) c ↔ HasPhaseRat q c := Iff.rfl

lemma gaussSum_ratLift {A : Type*} [AddCommGroup A] [Fintype A] (q : A → QZ)
    (hq : IsQuadraticForm q) : gaussSumRat (ratLift q hq) = gaussSum q := by
  rw [← gaussSum_pushRat, pushRat_ratLift]

lemma tau_ratLift {A : Type*} [AddCommGroup A] [Fintype A] (q : A → QZ)
    (hq : IsQuadraticForm q) : tauRat (ratLift q hq) = tau q := by
  rw [← tau_pushRat, pushRat_ratLift]

lemma hasPhase_ratLift_iff {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hq : IsQuadraticForm q) (c : ZMod 8) :
    HasPhaseRat (ratLift q hq) c ↔ HasPhase q c := by
  rw [← hasPhase_push_iff, pushRat_ratLift]

/-! ### Transport of isometries, orthogonal sums, negation and Lagrangians -/

/-- Isometry of rational forms. -/
def IsometricRat {A B : Type*} [AddCommGroup A] [AddCommGroup B] (q : A → RatQZ)
    (q' : B → RatQZ) : Prop :=
  ∃ e : A ≃+ B, ∀ x, q' (e x) = q x

lemma IsometricRat.symm {A B : Type*} [AddCommGroup A] [AddCommGroup B] {q : A → RatQZ}
    {q' : B → RatQZ} (h : IsometricRat q q') : IsometricRat q' q := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun x => ?_⟩
  have hx := he (e.symm x)
  simpa using hx.symm

/-- Lagrangian subgroups for rational forms. -/
def IsLagrangianRat {A : Type*} [AddCommGroup A] (q : A → RatQZ) (L : AddSubgroup A) : Prop :=
  (∀ x ∈ L, q x = 0) ∧ (∀ x ∈ L, ∀ y ∈ L, polarRat q x y = 0) ∧
    (∀ x : A, (∀ y ∈ L, polarRat q x y = 0) → x ∈ L)

lemma isometric_push_iff {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {q : A → RatQZ} {q' : B → RatQZ} :
    Isometric (pushRat q) (pushRat q') ↔ IsometricRat q q' := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, fun x => ?_⟩
    exact ratToQZ_injective (he x)
  · rintro ⟨e, he⟩
    refine ⟨e, fun x => ?_⟩
    change ratToQZ (q' (e x)) = ratToQZ (q x)
    rw [he x]

lemma isometric_ratLift_iff {A B : Type*} [AddCommGroup A] [Fintype A]
    [AddCommGroup B] [Fintype B] {q : A → QZ} {q' : B → QZ}
    (hq : IsQuadraticForm q) (hq' : IsQuadraticForm q') :
    IsometricRat (ratLift q hq) (ratLift q' hq') ↔ Isometric q q' := by
  rw [← isometric_push_iff]
  simp only [pushRat_ratLift]

/-- Orthogonal sum of rational forms. -/
def orthRat {B : Type*} [AddCommGroup B] (q₁ : A → RatQZ) (q₂ : B → RatQZ) : A × B → RatQZ :=
  fun p => q₁ p.1 + q₂ p.2

lemma isometric_pushRat_orth {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (q₁ : A → RatQZ) (q₂ : B → RatQZ) :
    Isometric (pushRat (orthRat q₁ q₂)) (orth (pushRat q₁) (pushRat q₂)) := by
  refine ⟨AddEquiv.refl (A × B), fun x => ?_⟩
  simp only [AddEquiv.refl_apply]
  change ratToQZ (q₁ x.1) + ratToQZ (q₂ x.2) = ratToQZ (q₁ x.1 + q₂ x.2)
  rw [map_add]

lemma isometric_ratLift_orth {A B : Type*} [AddCommGroup A] [Fintype A]
    [AddCommGroup B] [Fintype B] (q₁ : A → QZ) (q₂ : B → QZ)
    (h₁ : IsQuadraticForm q₁) (h₂ : IsQuadraticForm q₂) :
    IsometricRat (ratLift (orth q₁ q₂) (isQuadraticForm_orth h₁ h₂))
      (orthRat (ratLift q₁ h₁) (ratLift q₂ h₂)) := by
  rw [← isometric_push_iff, pushRat_ratLift]
  have h2 := isometric_pushRat_orth (ratLift q₁ h₁) (ratLift q₂ h₂)
  rw [pushRat_ratLift, pushRat_ratLift] at h2
  exact Isometric.symm h2

lemma isometric_pushRat_neg {A : Type*} [AddCommGroup A] (q : A → RatQZ) :
    Isometric (pushRat (fun x => - q x)) (fun x => - pushRat q x) := by
  refine ⟨AddEquiv.refl A, fun x => ?_⟩
  simp only [AddEquiv.refl_apply]
  change - ratToQZ (q x) = ratToQZ (- q x)
  rw [map_neg]

lemma isometric_ratLift_neg {A : Type*} [AddCommGroup A] [Fintype A] (q : A → QZ)
    (hq : IsQuadraticForm q) :
    IsometricRat (ratLift (fun x => - q x) (isQuadraticForm_negForm hq))
      (fun x => - ratLift q hq x) := by
  rw [← isometric_push_iff, pushRat_ratLift]
  have h2 := isometric_pushRat_neg (ratLift q hq)
  rw [pushRat_ratLift] at h2
  exact Isometric.symm h2

lemma isLagrangian_push_iff {A : Type*} [AddCommGroup A] {q : A → RatQZ} (L : AddSubgroup A) :
    IsLagrangian (pushRat q) L ↔ IsLagrangianRat q L := by
  have hzero : ∀ x, pushRat q x = 0 ↔ q x = 0 := by
    intro x
    constructor
    · intro h
      have h' : ratToQZ (q x) = 0 := h
      exact ratToQZ_injective (by rw [h', map_zero])
    · intro h
      show ratToQZ (q x) = 0
      rw [h, map_zero]
  have hpol : ∀ x y, polar (pushRat q) x y = ratToQZ (polarRat q x y) := by
    intro x y
    exact (ratToQZ_polarRat q x y).symm
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x hx => (hzero x).mp (h1 x hx), fun x hx y hy => ?_, fun x hx => ?_⟩
    · have h := h2 x hx y hy
      rw [hpol] at h
      exact ratToQZ_injective (by rw [h, map_zero])
    · apply h3 x
      intro y hy
      rw [hpol]
      have h := hx y hy
      rw [h, map_zero]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x hx => (hzero x).mpr (h1 x hx), fun x hx y hy => ?_, fun x hx => ?_⟩
    · rw [hpol]
      have h := h2 x hx y hy
      rw [h, map_zero]
    · apply h3 x
      intro y hy
      have h := hx y hy
      rw [hpol] at h
      exact ratToQZ_injective (by rw [h, map_zero])

lemma isLagrangian_ratLift_iff {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hq : IsQuadraticForm q) (L : AddSubgroup A) :
    IsLagrangianRat (ratLift q hq) L ↔ IsLagrangian q L := by
  rw [← isLagrangian_push_iff, pushRat_ratLift]

end RatForms

/-! ### The rational mirror of the phase calculus -/

section RatPhase

variable {A : Type*} [AddCommGroup A] [Fintype A]

lemma gaussSumRat_orth {B : Type*} [AddCommGroup B] [Fintype B] (q₁ : A → RatQZ)
    (q₂ : B → RatQZ) : gaussSumRat (orthRat q₁ q₂) = gaussSumRat q₁ * gaussSumRat q₂ := by
  rw [← gaussSum_pushRat, ← gaussSum_pushRat, ← gaussSum_pushRat, ← gaussSum_orth]
  have hsymm : Isometric (orth (pushRat q₁) (pushRat q₂)) (pushRat (orthRat q₁ q₂)) :=
    Isometric.symm (isometric_pushRat_orth q₁ q₂)
  exact gaussSum_congr hsymm.choose hsymm.choose_spec

lemma tauRat_orth {B : Type*} [AddCommGroup B] [Fintype B] (q₁ : A → RatQZ)
    (q₂ : B → RatQZ) : tauRat (orthRat q₁ q₂) = tauRat q₁ * tauRat q₂ := by
  rw [← tau_pushRat, ← tau_pushRat, ← tau_pushRat, ← tau_orth]
  have hsymm : Isometric (orth (pushRat q₁) (pushRat q₂)) (pushRat (orthRat q₁ q₂)) :=
    Isometric.symm (isometric_pushRat_orth q₁ q₂)
  exact tau_congr hsymm.choose hsymm.choose_spec

/-- Existence of the Gauss-sum phase in the rational model. -/
theorem hasPhaseRat_exists {q : A → RatQZ} (hq : IsFiniteMetricGroupRat q) :
    ∃ c : ZMod 8, HasPhaseRat q c := by
  have hq' : IsFiniteMetricGroup (pushRat q) := isFiniteMetricGroup_push_iff.mpr hq
  obtain ⟨c, hc⟩ := hasPhase_exists hq'
  exact ⟨c, (hasPhase_push_iff q c).mp hc⟩

/-- Uniqueness of the Gauss-sum phase in the rational model. -/
theorem hasPhaseRat_unique {q : A → RatQZ} (hq : IsFiniteMetricGroupRat q) {c c' : ZMod 8}
    (h : HasPhaseRat q c) (h' : HasPhaseRat q c') : c = c' := by
  have hq' : IsFiniteMetricGroup (pushRat q) := isFiniteMetricGroup_push_iff.mpr hq
  exact hasPhase_unique hq' ((hasPhase_push_iff q c).mpr h) ((hasPhase_push_iff q c').mpr h')

/-- Additivity of the rational phase under orthogonal sums. -/
lemma hasPhaseRat_orth {B : Type*} [AddCommGroup B] [Fintype B] {q₁ : A → RatQZ}
    {q₂ : B → RatQZ} {c₁ c₂ : ZMod 8} (h₁ : HasPhaseRat q₁ c₁) (h₂ : HasPhaseRat q₂ c₂) :
    HasPhaseRat (orthRat q₁ q₂) (c₁ + c₂) := by
  have h₁' : HasPhase (pushRat q₁) c₁ := (hasPhase_push_iff q₁ c₁).mpr h₁
  have h₂' : HasPhase (pushRat q₂) c₂ := (hasPhase_push_iff q₂ c₂).mpr h₂
  have horth : HasPhase (orth (pushRat q₁) (pushRat q₂)) (c₁ + c₂) := hasPhase_orth h₁' h₂'
  have hsymm : Isometric (orth (pushRat q₁) (pushRat q₂)) (pushRat (orthRat q₁ q₂)) :=
    Isometric.symm (isometric_pushRat_orth q₁ q₂)
  exact (hasPhase_push_iff (orthRat q₁ q₂) (c₁ + c₂)).mp
    (hasPhase_congr hsymm.choose hsymm.choose_spec horth)

/-- Invariance of the rational phase under isometries. -/
lemma hasPhaseRat_congr {B : Type*} [AddCommGroup B] [Fintype B] (e : A ≃+ B)
    {q : A → RatQZ} {q' : B → RatQZ} (h : ∀ x, q' (e x) = q x) {c : ZMod 8}
    (hc : HasPhaseRat q c) : HasPhaseRat q' c := by
  have hc' : HasPhase (pushRat q) c := (hasPhase_push_iff q c).mpr hc
  have h' : ∀ x, pushRat q' (e x) = pushRat q x := fun x => by
    show ratToQZ (q' (e x)) = ratToQZ (q x)
    rw [h x]
  exact (hasPhase_push_iff q' c).mp (hasPhase_congr e h' hc')

end RatPhase

/-! ### Coherence with the core matrix model -/

section Coherence

open Matrix

variable {n : ℕ}

/-- The sublattice relation `G ℤⁿ` is exactly the kernel of the projection to the
discriminant group; we record its rationality. -/
lemma qform_add_gmul_eq (D : EvenGram n) (v u : Fin n → ℤ) :
    D.qform (v + D.Gmul u) = D.qform v + ((D.qform (D.Gmul u) + D.bform v (D.Gmul u) : ℚ)) := by
  rw [D.qform_add]
  ring

/-- The discriminant quadratic form of an even Gram matrix, valued in the rational model
`ℚ/ℤ`. -/
noncomputable def discFormRat (D : EvenGram n) : discGroup D → RatQZ :=
  Quotient.lift (fun v : Fin n → ℤ => QuotientAddGroup.mk (D.qform v)) (by
    intro v w hvw
    change QuotientAddGroup.leftRel (discRel D) v w at hvw
    rw [QuotientAddGroup.leftRel_apply] at hvw
    obtain ⟨u, hu⟩ := (mem_discRel_iff D (-v + w)).mp hvw
    have hw : w = v + D.Gmul u := by
      rw [EvenGram.Gmul, hu]; abel
    obtain ⟨k1, hk1⟩ := D.qform_Gmul_int u
    obtain ⟨k2, hk2⟩ := D.bform_Gmul_int v u
    rw [hw, D.qform_add, hk1, hk2]
    apply RatQZ.mk_eq_mk_of_sub_eq_int
    exact ⟨-(k1 + k2), by push_cast; ring⟩)

lemma discFormRat_mk (D : EvenGram n) (v : Fin n → ℤ) :
    discFormRat D (QuotientAddGroup.mk v) = QuotientAddGroup.mk (D.qform v) := rfl

/-- The `QZ`-valued discriminant form is the image of the rational one under the bridge. -/
theorem pushRat_discFormRat (D : EvenGram n) : pushRat (discFormRat D) = discForm D := by
  funext x
  induction x using QuotientAddGroup.induction_on with | _ v =>
  rw [show pushRat (discFormRat D) (QuotientAddGroup.mk v) = ratToQZ (discFormRat D (QuotientAddGroup.mk v)) from rfl]
  rw [discFormRat_mk, ratToQZ_mk, ← discForm_apply]

theorem gaussSumRat_discFormRat (D : EvenGram n) :
    gaussSumRat (discFormRat D) = gaussSum (discForm D) := by
  rw [← gaussSum_pushRat, pushRat_discFormRat]

theorem tauRat_discFormRat (D : EvenGram n) :
    tauRat (discFormRat D) = tau (discForm D) := by
  rw [← tau_pushRat, pushRat_discFormRat]

theorem hasPhaseRat_discFormRat_iff (D : EvenGram n) (c : ZMod 8) :
    HasPhaseRat (discFormRat D) c ↔ HasPhase (discForm D) c := by
  rw [← hasPhase_push_iff, pushRat_discFormRat]

theorem isQuadraticFormRat_discFormRat (D : EvenGram n) :
    IsQuadraticFormRat (discFormRat D) :=
  isQuadraticForm_push_iff.mp (by rw [pushRat_discFormRat]; exact isQuadraticForm_discForm D)

theorem isFiniteMetricGroupRat_discFormRat (D : EvenGram n) :
    IsFiniteMetricGroupRat (discFormRat D) :=
  isFiniteMetricGroup_push_iff.mp (by rw [pushRat_discFormRat]; exact discForm_isFiniteMetricGroup D)

/-- A concrete rational-model formula: the phase of the discriminant form in the rational
model is the same class `c ∈ ℤ/8`. -/
theorem exists_hasPhaseRat_discFormRat (D : EvenGram n) :
    ∃ c : ZMod 8, HasPhaseRat (discFormRat D) c :=
  hasPhaseRat_exists (isFiniteMetricGroupRat_discFormRat D)

/-- The polar form on the rational side: `b_form v w = vᵀ G⁻¹ w mod ℤ`. -/
lemma polar_discFormRat_mk (D : EvenGram n) (v w : Fin n → ℤ) :
    polarRat (discFormRat D) (QuotientAddGroup.mk v) (QuotientAddGroup.mk w)
      = QuotientAddGroup.mk (D.bform v w) := by
  rw [polarRat, ← QuotientAddGroup.mk_add, discFormRat_mk, discFormRat_mk, discFormRat_mk]
  rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub]
  rw [D.qform_add]
  apply RatQZ.mk_eq_mk_of_sub_eq_int
  exact ⟨0, by ring⟩

end Coherence

end PaperA

namespace PaperA

open Matrix

section CondLattice

variable {n : ℕ}

/-- `zq : ℤⁿ → ℚⁿ` as an additive homomorphism. -/
def zqAddHom (n : ℕ) : (Fin n → ℤ) →+ (Fin n → ℚ) where
  toFun := zq
  map_zero' := by simp
  map_add' := by intro u v; simp

@[simp] lemma zqAddHom_apply (n : ℕ) (v : Fin n → ℤ) : zqAddHom n v = zq v := rfl

/-- `x ↦ G x` on `ℚⁿ` as an additive homomorphism. -/
noncomputable def GqHom (D : EvenGram n) : (Fin n → ℚ) →+ (Fin n → ℚ) :=
  (Matrix.mulVecLin D.Gq).toAddMonoidHom

lemma GqHom_apply (D : EvenGram n) (x : Fin n → ℚ) : GqHom D x = D.Gq.mulVec x := rfl

lemma Ginv_mulVec_Gq_mulVec (D : EvenGram n) (x : Fin n → ℚ) :
    D.Ginv.mulVec (D.Gq.mulVec x) = x := by
  rw [Matrix.mulVec_mulVec, D.Ginv_mul_Gq, Matrix.one_mulVec]

lemma Gq_mulVec_Ginv_mulVec (D : EvenGram n) (x : Fin n → ℚ) :
    D.Gq.mulVec (D.Ginv.mulVec x) = x := by
  rw [Matrix.mulVec_mulVec, D.Gq_mul_Ginv, Matrix.one_mulVec]

/-- The bilinear form `b(x,y) = xᵀ G y` on `V = ℚⁿ` (the bilinear form of the lattice
`L = ℤⁿ ⊂ V` with Gram matrix `G`). -/
noncomputable def bV (D : EvenGram n) (x y : Fin n → ℚ) : ℚ :=
  dotProduct x (D.Gq.mulVec y)

lemma bV_apply (D : EvenGram n) (x y : Fin n → ℚ) :
    bV D x y = ∑ i, ∑ j, x i * (D.Gq i j * y j) := by
  simp [bV, dotProduct, mulVec, Finset.mul_sum]

lemma bV_comm (D : EvenGram n) (x y : Fin n → ℚ) : bV D x y = bV D y x := by
  rw [bV_apply, bV_apply, Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
    rw [D.Gq_isSymm.apply j i]; ring))

lemma bV_add_left (D : EvenGram n) (x x' y : Fin n → ℚ) :
    bV D (x + x') y = bV D x y + bV D x' y := by
  simp [bV, add_dotProduct]

lemma bV_add_right (D : EvenGram n) (x y y' : Fin n → ℚ) :
    bV D x (y + y') = bV D x y + bV D x y' := by
  simp [bV, mulVec_add, dotProduct_add]

/-- The lattice `L = ℤⁿ ⊂ ℚⁿ`. -/
noncomputable def intLat (n : ℕ) : AddSubgroup (Fin n → ℚ) :=
  (⊤ : AddSubgroup (Fin n → ℤ)).map (zqAddHom n)

lemma mem_intLat_iff (x : Fin n → ℚ) :
    x ∈ intLat n ↔ ∃ v : Fin n → ℤ, zq v = x := by
  simp [intLat]

/-- The intermediate lattice `M = G⁻¹ H ⊂ ℚⁿ` attached to a subgroup `H ≤ ℤⁿ`
in dual coordinates. -/
noncomputable def latSub (D : EvenGram n) (H : AddSubgroup (Fin n → ℤ)) : AddSubgroup (Fin n → ℚ) :=
  (H.map (zqAddHom n)).comap (GqHom D)

lemma mem_latSub_iff (D : EvenGram n) (H : AddSubgroup (Fin n → ℤ)) (x : Fin n → ℚ) :
    x ∈ latSub D H ↔ ∃ h ∈ H, x = D.Ginv.mulVec (zq h) := by
  constructor
  · intro hx
    rw [latSub, AddSubgroup.mem_comap, GqHom_apply] at hx
    obtain ⟨h, hh, hxh⟩ := (AddSubgroup.mem_map).mp hx
    have hxh' : zq h = D.Gq.mulVec x := hxh
    refine ⟨h, hh, ?_⟩
    rw [hxh', Ginv_mulVec_Gq_mulVec]
  · rintro ⟨h, hh, rfl⟩
    rw [latSub, AddSubgroup.mem_comap, GqHom_apply]
    exact (AddSubgroup.mem_map).mpr ⟨h, hh, by rw [Gq_mulVec_Ginv_mulVec]; rfl⟩

lemma mem_latSub_iff' (D : EvenGram n) (H : AddSubgroup (Fin n → ℤ)) (x : Fin n → ℚ) :
    x ∈ latSub D H ↔ ∃ h ∈ H, D.Gq.mulVec x = zq h := by
  rw [mem_latSub_iff]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h, hh, by rw [Gq_mulVec_Ginv_mulVec]⟩
  · rintro ⟨h, hh, hx⟩
    refine ⟨h, hh, ?_⟩
    rw [← hx, Ginv_mulVec_Gq_mulVec]

lemma latSub_mono (D : EvenGram n) {H H' : AddSubgroup (Fin n → ℤ)} (h : H ≤ H') :
    latSub D H ≤ latSub D H' := by
  intro x hx
  rw [mem_latSub_iff] at hx ⊢
  obtain ⟨v, hv, rfl⟩ := hx
  exact ⟨v, h hv, rfl⟩

lemma latSub_injective (D : EvenGram n) : Function.Injective (latSub D) := by
  intro H H' h
  ext v
  have hmem : D.Ginv.mulVec (zq v) ∈ latSub D H ↔ D.Ginv.mulVec (zq v) ∈ latSub D H' := by rw [h]
  rw [mem_latSub_iff, mem_latSub_iff] at hmem
  have key : ∀ (h' : Fin n → ℤ), D.Ginv.mulVec (zq v) = D.Ginv.mulVec (zq h') → v = h' := by
    intro h' heq
    apply zq_injective
    have h2 := congrArg D.Gq.mulVec heq
    rwa [Gq_mulVec_Ginv_mulVec, Gq_mulVec_Ginv_mulVec] at h2
  constructor
  · intro hv
    obtain ⟨h', hh', heq⟩ := hmem.mp ⟨v, hv, rfl⟩
    rw [key h' heq]
    exact hh'
  · intro hv
    obtain ⟨h', hh', heq⟩ := hmem.mpr ⟨v, hv, rfl⟩
    rw [key h' heq]
    exact hh'

/-- The fundamental lattice `L = ℤⁿ` is the intermediate lattice of `G ℤⁿ`. -/
lemma latSub_discRel (D : EvenGram n) : latSub D (discRel D) = intLat n := by
  ext x
  rw [mem_latSub_iff, mem_intLat_iff]
  constructor
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨u, hu⟩ := (mem_discRel_iff D h).mp hh
    refine ⟨u, ?_⟩
    rw [← hu]
    exact (D.Ginv_mulVec_zq_Gmul u).symm
  · rintro ⟨u, rfl⟩
    exact ⟨D.Gmul u, ⟨u, rfl⟩, (D.Ginv_mulVec_zq_Gmul u).symm⟩

/-- The dual lattice `L^∨ = G⁻¹ ℤⁿ` as an additive subgroup of `ℚⁿ`. -/
noncomputable def dualLatSub (D : EvenGram n) : AddSubgroup (Fin n → ℚ) :=
  ((⊤ : AddSubgroup (Fin n → ℤ)).map (zqAddHom n)).comap (GqHom D)

lemma mem_dualLatSub_iff (D : EvenGram n) (x : Fin n → ℚ) :
    x ∈ dualLatSub D ↔ ∃ v : Fin n → ℤ, x = D.Ginv.mulVec (zq v) := by
  constructor
  · intro hx
    rw [dualLatSub, AddSubgroup.mem_comap, GqHom_apply] at hx
    obtain ⟨h, -, hxh⟩ := (AddSubgroup.mem_map).mp hx
    have hxh' : zq h = D.Gq.mulVec x := hxh
    refine ⟨h, ?_⟩
    rw [hxh', Ginv_mulVec_Gq_mulVec]
  · rintro ⟨h, rfl⟩
    rw [dualLatSub, AddSubgroup.mem_comap, GqHom_apply]
    exact (AddSubgroup.mem_map).mpr ⟨h, trivial, by rw [Gq_mulVec_Ginv_mulVec]; rfl⟩

/-- The dual `M^∨ = {x ∈ ℚⁿ : b(x, M) ⊆ ℤ}` of an intermediate lattice. -/
noncomputable def dualOf (D : EvenGram n) (M : AddSubgroup (Fin n → ℚ)) : AddSubgroup (Fin n → ℚ) where
  carrier := {x | ∀ y ∈ M, ∃ k : ℤ, bV D x y = k}
  zero_mem' := by
    intro y _
    refine ⟨0, ?_⟩
    simp [bV]
  add_mem' := by
    intro x x' hx hx' y hy
    obtain ⟨k, hk⟩ := hx y hy
    obtain ⟨k', hk'⟩ := hx' y hy
    refine ⟨k + k', ?_⟩
    rw [bV_add_left, hk, hk']
    push_cast
    ring
  neg_mem' := by
    intro x hx y hy
    obtain ⟨k, hk⟩ := hx y hy
    refine ⟨-k, ?_⟩
    have : bV D (-x) y = - bV D x y := by
      have := bV_add_left D (-x) x y
      rw [neg_add_cancel] at this
      have h0 : bV D 0 y = 0 := by simp [bV]
      rw [h0] at this
      exact eq_neg_of_add_eq_zero_left this.symm |> fun h => by linarith
    rw [this, hk]
    push_cast
    ring

/-- The orthogonal complement `H^⊥ = {v ∈ ℤⁿ : b(v, H) ⊆ ℤ}` of `H ≤ ℤⁿ` in dual
coordinates. -/
noncomputable def Hdual (D : EvenGram n) (H : AddSubgroup (Fin n → ℤ)) : AddSubgroup (Fin n → ℤ) where
  carrier := {v | ∀ h ∈ H, ∃ k : ℤ, D.bform v h = k}
  zero_mem' := by
    intro h _
    refine ⟨0, ?_⟩
    simp [EvenGram.bform]
  add_mem' := by
    intro v v' hv hv' h hh
    obtain ⟨k, hk⟩ := hv h hh
    obtain ⟨k', hk'⟩ := hv' h hh
    refine ⟨k + k', ?_⟩
    rw [D.bform_add_left, hk, hk']
    push_cast
    ring
  neg_mem' := by
    intro v hv h hh
    obtain ⟨k, hk⟩ := hv h hh
    refine ⟨-k, ?_⟩
    rw [D.bform_neg_left, hk]
    push_cast
    ring

lemma bV_ginv_ginv (D : EvenGram n) (h h' : Fin n → ℤ) :
    bV D (D.Ginv.mulVec (zq h)) (D.Ginv.mulVec (zq h')) = D.bform h h' := by
  have h1 : bV D (D.Ginv.mulVec (zq h)) (D.Ginv.mulVec (zq h')) =
      dotProduct (D.Ginv.mulVec (zq h)) (zq h') := by
    rw [bV, Gq_mulVec_Ginv_mulVec]
  rw [h1, EvenGram.bform]
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum, zq_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [D.Ginv_isSymm.apply i j]
  ring


/-! ### Subgroups of the discriminant group and intermediate lattices -/

/-- A rational number is zero in `QZ = ℝ/ℤ` iff it is an integer. -/
lemma rat_cast_QZ_eq_zero_iff (r : ℚ) :
    ((r : ℝ) : QZ) = 0 ↔ ∃ k : ℤ, r = k := by
  rw [AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h' : (n : ℝ) = (r : ℝ) := by simpa using hn
    exact_mod_cast h'.symm
  · rintro ⟨n, rfl⟩
    exact ⟨n, by simp⟩

/-- The pairing of an integral dual vector with a vector of `G ℤⁿ`. -/
lemma bV_zq_ginv_int (D : EvenGram n) (u v : Fin n → ℤ) :
    ∃ k : ℤ, bV D (zq u) (D.Ginv.mulVec (zq v)) = k := by
  refine ⟨u ⬝ᵥ v, ?_⟩
  rw [bV, Gq_mulVec_Ginv_mulVec]
  simp only [dotProduct, zq_apply]
  push_cast
  rfl

/-- The preimage in `ℤⁿ` of a subgroup `K ≤ A_L = ℤⁿ/Gℤⁿ`. -/
def Kpre (D : EvenGram n) (K : AddSubgroup (discGroup D)) : AddSubgroup (Fin n → ℤ) :=
  K.comap (QuotientAddGroup.mk' (discRel D))

@[simp] lemma mem_Kpre_iff (D : EvenGram n) (K : AddSubgroup (discGroup D)) (v : Fin n → ℤ) :
    v ∈ Kpre D K ↔ (QuotientAddGroup.mk v : discGroup D) ∈ K := by
  simp [Kpre]

lemma discRel_le_Kpre (D : EvenGram n) (K : AddSubgroup (discGroup D)) :
    discRel D ≤ Kpre D K := by
  intro v hv
  rw [mem_Kpre_iff]
  have hv0 : (QuotientAddGroup.mk v : discGroup D) = 0 :=
    (QuotientAddGroup.eq_zero_iff (N := discRel D) v).mpr hv
  rw [hv0]
  exact K.zero_mem

lemma Kpre_mono (D : EvenGram n) {K K' : AddSubgroup (discGroup D)} (h : K ≤ K') :
    Kpre D K ≤ Kpre D K' := by
  intro v hv
  rw [mem_Kpre_iff] at hv ⊢
  exact h hv

/-- The image in `A_L` of a subgroup `H ≤ ℤⁿ`. -/
def Kimg (D : EvenGram n) (H : AddSubgroup (Fin n → ℤ)) : AddSubgroup (discGroup D) :=
  H.map (QuotientAddGroup.mk' (discRel D))

lemma Kpre_Kimg (D : EvenGram n) {H : AddSubgroup (Fin n → ℤ)} (hH : discRel D ≤ H) :
    Kpre D (Kimg D H) = H := by
  ext v
  constructor
  · intro hv
    rw [mem_Kpre_iff, Kimg, AddSubgroup.mem_map] at hv
    obtain ⟨h, hh, heq⟩ := hv
    have heq' : (QuotientAddGroup.mk h : discGroup D) = QuotientAddGroup.mk v := by
      simpa using heq
    have hsub : v - h ∈ discRel D := by
      have h0 : (QuotientAddGroup.mk (v - h) : discGroup D) = 0 := by
        rw [QuotientAddGroup.mk_sub, heq', sub_self]
      exact (QuotientAddGroup.eq_zero_iff (N := discRel D) (v - h)).mp h0
    have : v = h + (v - h) := by abel
    rw [this]
    exact H.add_mem hh (hH hsub)
  · intro hv
    rw [mem_Kpre_iff]
    exact (AddSubgroup.mem_map).mpr ⟨v, hv, rfl⟩

lemma Kimg_Kpre (D : EvenGram n) (K : AddSubgroup (discGroup D)) :
    Kimg D (Kpre D K) = K := by
  ext k
  constructor
  · intro hk
    rw [Kimg, AddSubgroup.mem_map] at hk
    obtain ⟨v, hv, heq⟩ := hk
    have heq' : (QuotientAddGroup.mk v : discGroup D) = k := by simpa using heq
    rw [← heq']
    exact (mem_Kpre_iff D K v).mp hv
  · intro hk
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective k
    exact (AddSubgroup.mem_map).mpr ⟨v, (mem_Kpre_iff D K v).mpr hk, rfl⟩

/-- The dual lattice `L^∨` coincides with the dual `(intLat)ᵛ` of `L = ℤⁿ`. -/
lemma dualOf_intLat (D : EvenGram n) : dualOf D (intLat n) = latSub D (⊤ : AddSubgroup (Fin n → ℤ)) := by
  ext x
  rw [mem_latSub_iff]
  constructor
  · intro hx
    have hcoord : ∀ j : Fin n, ∃ k : ℤ, (D.Gq.mulVec x) j = (k : ℚ) := by
      intro j
      have hy : zq (Pi.single j (1 : ℤ)) ∈ intLat n :=
        (mem_intLat_iff _).mpr ⟨Pi.single j (1 : ℤ), rfl⟩
      obtain ⟨k, hk⟩ := hx _ hy
      refine ⟨k, ?_⟩
      rw [bV] at hk
      -- bV x (zq (single j 1)) = (Gq x) j
      have h1 : x ⬝ᵥ D.Gq.mulVec (zq (Pi.single j (1 : ℤ))) = (D.Gq.mulVec x) j := by
        have h2 : bV D (zq (Pi.single j (1 : ℤ))) x = (D.Gq.mulVec x) j := by
          rw [bV]
          simp [dotProduct, zq, Pi.single_apply]
        rw [← h2, bV_comm]
        rfl
      rw [h1] at hk
      exact hk
    choose v hv using hcoord
    refine ⟨v, trivial, ?_⟩
    have hzv : zq v = D.Gq.mulVec x := by
      funext j
      exact (hv j).symm
    rw [hzv, Ginv_mulVec_Gq_mulVec]
  · rintro ⟨v, -, rfl⟩ y hy
    rw [mem_intLat_iff] at hy
    obtain ⟨u, rfl⟩ := hy
    rw [bV_comm]
    exact bV_zq_ginv_int D u v

/-- **Duality**: `(π⁻¹ K)^∨ = π⁻¹(K^⊥)`. -/
lemma dualOf_latSub_Kpre (D : EvenGram n) (K : AddSubgroup (discGroup D)) :
    dualOf D (latSub D (Kpre D K)) =
      latSub D (Kpre D (perpSub (discForm D) (isQuadraticForm_discForm D) K)) := by
  ext x
  constructor
  · intro hx
    have hmono : dualOf D (latSub D (Kpre D K)) ≤ dualOf D (intLat n) := by
      intro y hy z hz
      rw [← latSub_discRel D] at hz
      exact hy z (latSub_mono D (discRel_le_Kpre D K) hz)
    have hxL : x ∈ latSub D (⊤ : AddSubgroup (Fin n → ℤ)) := by
      rw [← dualOf_intLat D]
      exact hmono hx
    rw [mem_latSub_iff] at hxL
    obtain ⟨v, -, rfl⟩ := hxL
    rw [mem_latSub_iff]
    refine ⟨v, ?_, rfl⟩
    rw [mem_Kpre_iff, mem_perpSub]
    intro k hk
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective k
    rw [polar_discForm_mk]
    have hmem : D.Ginv.mulVec (zq w) ∈ latSub D (Kpre D K) := by
      rw [mem_latSub_iff]
      exact ⟨w, (mem_Kpre_iff D K w).mpr hk, rfl⟩
    obtain ⟨m, hm⟩ := hx _ hmem
    rw [bV_ginv_ginv] at hm
    rw [rat_cast_QZ_eq_zero_iff]
    exact ⟨m, hm⟩
  · intro hx
    rw [mem_latSub_iff] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    rw [mem_Kpre_iff] at hv
    intro y hy
    rw [mem_latSub_iff] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    rw [bV_ginv_ginv]
    have hwK : (QuotientAddGroup.mk w : discGroup D) ∈ K := (mem_Kpre_iff D K w).mp hw
    have hpol := hv w hwK
    rw [polar_discForm_mk] at hpol
    rw [rat_cast_QZ_eq_zero_iff] at hpol
    exact hpol

/-- **Evenness of the overlattice**: `M = π⁻¹(K)` is even iff `K` is isotropic. -/
theorem latSub_Kpre_even_iff_isotropic (D : EvenGram n) (K : AddSubgroup (discGroup D)) :
    (∀ x ∈ latSub D (Kpre D K), ∃ k : ℤ, bV D x x = 2 * k) ↔
      IsIsotropic (discForm D) K := by
  constructor
  · intro heven
    have hq0 : ∀ k ∈ K, discForm D k = 0 := by
      intro k hk
      obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective k
      have hv : v ∈ Kpre D K := (mem_Kpre_iff D K v).mpr hk
      have hmem : D.Ginv.mulVec (zq v) ∈ latSub D (Kpre D K) := by
        rw [mem_latSub_iff]
        exact ⟨v, hv, rfl⟩
      obtain ⟨m, hm⟩ := heven _ hmem
      rw [bV_ginv_ginv] at hm
      rw [discForm_mk]
      change (((D.qform v : ℚ) : ℝ) : QZ) = 0
      rw [rat_cast_QZ_eq_zero_iff]
      refine ⟨m, ?_⟩
      show (1 / 2) * D.bform v v = (m : ℚ)
      rw [hm]
      push_cast
      ring
    refine ⟨hq0, fun k hk k' hk' => ?_⟩
    rw [polar, hq0 (k + k') (K.add_mem hk hk'), hq0 k hk, hq0 k' hk']
    simp
  · rintro ⟨h1, -⟩ x hx
    rw [mem_latSub_iff] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    rw [bV_ginv_ginv]
    rw [mem_Kpre_iff] at hv
    have hq0 : discForm D (QuotientAddGroup.mk v) = 0 := h1 _ hv
    rw [discForm_mk] at hq0
    change (((D.qform v : ℚ) : ℝ) : QZ) = 0 at hq0
    rw [rat_cast_QZ_eq_zero_iff] at hq0
    obtain ⟨m, hm⟩ := hq0
    refine ⟨m, ?_⟩
    show D.bform v v = 2 * (m : ℚ)
    rw [show D.bform v v = 2 * D.qform v from by
      show D.bform v v = 2 * ((1 / 2) * D.bform v v); ring, hm]


/-! ### The index `[M : L] = |K|` -/

/-- The dual coordinate of an element of `M = G⁻¹ H`: the unique `h ∈ H` with
`x = G⁻¹ h`. -/
noncomputable def dualCoord (D : EvenGram n) (H : AddSubgroup (Fin n → ℤ))
    (x : ↥(latSub D H)) : Fin n → ℤ :=
  Classical.choose ((mem_latSub_iff D H x.1).mp x.2)

lemma dualCoord_spec (D : EvenGram n) (H : AddSubgroup (Fin n → ℤ)) (x : ↥(latSub D H)) :
    dualCoord D H x ∈ H ∧ x.1 = D.Ginv.mulVec (zq (dualCoord D H x)) :=
  Classical.choose_spec ((mem_latSub_iff D H x.1).mp x.2)

lemma dualCoord_unique (D : EvenGram n) (H : AddSubgroup (Fin n → ℤ)) {x : ↥(latSub D H)}
    {h : Fin n → ℤ} (hx : x.1 = D.Ginv.mulVec (zq h)) : dualCoord D H x = h := by
  have h1 : D.Gq.mulVec x.1 = zq (dualCoord D H x) := by
    rw [(dualCoord_spec D H x).2, Gq_mulVec_Ginv_mulVec]
  have h2 : D.Gq.mulVec x.1 = zq h := by
    rw [hx, Gq_mulVec_Ginv_mulVec]
  exact zq_injective (h1.symm.trans h2)

lemma dualCoord_zero (D : EvenGram n) (H : AddSubgroup (Fin n → ℤ)) :
    dualCoord D H 0 = 0 := by
  apply dualCoord_unique
  simp

lemma dualCoord_add (D : EvenGram n) (H : AddSubgroup (Fin n → ℤ)) (x y : ↥(latSub D H)) :
    dualCoord D H (x + y) = dualCoord D H x + dualCoord D H y := by
  apply dualCoord_unique
  show x.1 + y.1 = D.Ginv.mulVec (zq (dualCoord D H x + dualCoord D H y))
  rw [zq_add, Matrix.mulVec_add, ← (dualCoord_spec D H x).2, ← (dualCoord_spec D H y).2]

/-- The homomorphism `M = G⁻¹(Kpre K) → K`, `G⁻¹ h ↦ [h]`. -/
noncomputable def toK (D : EvenGram n) (K : AddSubgroup (discGroup D)) :
    ↥(latSub D (Kpre D K)) →+ K where
  toFun x := ⟨QuotientAddGroup.mk (dualCoord D (Kpre D K) x),
    (mem_Kpre_iff D K (dualCoord D (Kpre D K) x)).mp (dualCoord_spec D (Kpre D K) x).1⟩
  map_zero' := by
    apply Subtype.ext
    show (QuotientAddGroup.mk (dualCoord D (Kpre D K) 0) : discGroup D) = 0
    rw [dualCoord_zero]
    simp
  map_add' := by
    intro x y
    apply Subtype.ext
    show (QuotientAddGroup.mk (dualCoord D (Kpre D K) (x + y)) : discGroup D) =
      QuotientAddGroup.mk (dualCoord D (Kpre D K) x) +
        QuotientAddGroup.mk (dualCoord D (Kpre D K) y)
    rw [dualCoord_add, QuotientAddGroup.mk_add]

lemma ker_toK (D : EvenGram n) (K : AddSubgroup (discGroup D)) :
    (toK D K).ker =
      (latSub D (discRel D)).comap (latSub D (Kpre D K)).subtype := by
  ext x
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro hx
    have h : (QuotientAddGroup.mk (dualCoord D (Kpre D K) x) : discGroup D) = 0 := by
      have := congrArg Subtype.val hx
      simpa [toK] using this
    have hmem : dualCoord D (Kpre D K) x ∈ discRel D :=
      (QuotientAddGroup.eq_zero_iff (N := discRel D) _).mp h
    rw [AddSubgroup.mem_comap, mem_latSub_iff]
    exact ⟨_, hmem, (dualCoord_spec D (Kpre D K) x).2⟩
  · intro hx
    rw [AddSubgroup.mem_comap, mem_latSub_iff] at hx
    obtain ⟨h, hh, heq⟩ := hx
    have hdc : dualCoord D (Kpre D K) x = h := dualCoord_unique D (Kpre D K) heq
    have hz : (QuotientAddGroup.mk h : discGroup D) = 0 :=
      (QuotientAddGroup.eq_zero_iff (N := discRel D) h).mpr hh
    apply Subtype.ext
    show (QuotientAddGroup.mk (dualCoord D (Kpre D K) x) : discGroup D) = 0
    rw [hdc, hz]

lemma toK_surjective (D : EvenGram n) (K : AddSubgroup (discGroup D)) :
    Function.Surjective (toK D K) := by
  intro k
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (s := discRel D) (k : discGroup D)
  have hvK : v ∈ Kpre D K := (mem_Kpre_iff D K v).mpr (by rw [hv]; exact k.2)
  let x : ↥(latSub D (Kpre D K)) :=
    ⟨D.Ginv.mulVec (zq v), (mem_latSub_iff D (Kpre D K) _).mpr ⟨v, hvK, rfl⟩⟩
  refine ⟨x, ?_⟩
  apply Subtype.ext
  show (QuotientAddGroup.mk (dualCoord D (Kpre D K) x) : discGroup D) = k
  have hdc : dualCoord D (Kpre D K) x = v := dualCoord_unique D (Kpre D K) rfl
  rw [hdc, hv]

/-- **The index formula**: for an isotropic subgroup `K ≤ A_L`, the corresponding even
overlattice `M = π⁻¹(K)` satisfies `[M : L] = |K|`. -/
theorem relIndex_latSub_Kpre (D : EvenGram n) (K : AddSubgroup (discGroup D)) :
    (latSub D (discRel D)).relIndex (latSub D (Kpre D K)) = Nat.card K := by
  have e : ↥(latSub D (Kpre D K)) ⧸
      (latSub D (discRel D)).comap (latSub D (Kpre D K)).subtype ≃+ K := by
    rw [← ker_toK D K]
    exact QuotientAddGroup.quotientKerEquivOfSurjective (toK D K) (toK_surjective D K)
  rw [AddSubgroup.relIndex, AddSubgroup.index]
  exact Nat.card_congr e.toEquiv

/-- The index formula in terms of `M = latSub (Kpre K)` and `L = latSub (discRel D)`. -/
theorem relIndex_latSub_Kpre_eq (D : EvenGram n) (K : AddSubgroup (discGroup D)) :
    (latSub D (discRel D)).relIndex (latSub D (Kpre D K)) = Nat.card K :=
  relIndex_latSub_Kpre D K


/-! ### The converse direction and the induced form on `K^⊥/K` -/

/-- `H^⊥` for `H = π⁻¹ K` is `π⁻¹(K^⊥)`. -/
lemma Hdual_Kpre (D : EvenGram n) (K : AddSubgroup (discGroup D)) :
    Hdual D (Kpre D K) =
      Kpre D (perpSub (discForm D) (isQuadraticForm_discForm D) K) := by
  ext v
  rw [mem_Kpre_iff]
  constructor
  · intro hv
    rw [mem_perpSub]
    intro k hk
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective (s := discRel D) k
    rw [polar_discForm_mk, rat_cast_QZ_eq_zero_iff]
    exact hv w ((mem_Kpre_iff D K w).mpr hk)
  · intro hv h hh
    have hh' : (QuotientAddGroup.mk h : discGroup D) ∈ K := (mem_Kpre_iff D K h).mp hh
    have hpol := hv h hh'
    rw [polar_discForm_mk, rat_cast_QZ_eq_zero_iff] at hpol
    exact hpol

/-- The form is integral on `Kpre K` when `K` is isotropic. -/
lemma qform_int_of_mem_Kpre (D : EvenGram n) (K : AddSubgroup (discGroup D))
    (hK : IsIsotropic (discForm D) K) {v : Fin n → ℤ} (hv : v ∈ Kpre D K) :
    ∃ k : ℤ, D.qform v = k := by
  have h0 : discForm D (QuotientAddGroup.mk v) = 0 := hK.1 _ ((mem_Kpre_iff D K v).mp hv)
  rw [discForm_mk] at h0
  change (((D.qform v : ℚ) : ℝ) : QZ) = 0 at h0
  exact (rat_cast_QZ_eq_zero_iff _).mp h0

/-- **Converse direction of C3**: an even intermediate lattice `H ≥ Gℤⁿ` is exactly the
preimage of an isotropic subgroup `K = H/Gℤⁿ`. -/
theorem even_intermediate_iff (D : EvenGram n) {H : AddSubgroup (Fin n → ℤ)}
    (hH : discRel D ≤ H) :
    (∀ x ∈ latSub D H, ∃ k : ℤ, bV D x x = 2 * k) ↔
      IsIsotropic (discForm D) (Kimg D H) ∧ Kpre D (Kimg D H) = H := by
  have hH' : H = Kpre D (Kimg D H) := (Kpre_Kimg D hH).symm
  constructor
  · intro heven
    refine ⟨?_, Kpre_Kimg D hH⟩
    rw [← Kpre_Kimg D hH] at heven
    exact (latSub_Kpre_even_iff_isotropic D _).mp heven
  · rintro ⟨hKis, -⟩
    rw [hH']
    exact (latSub_Kpre_even_iff_isotropic D _).mpr hKis

/-- An even intermediate lattice is integral: `b(x,y) ∈ ℤ` for `x,y ∈ M`. -/
lemma bV_int_of_even (D : EvenGram n) {H : AddSubgroup (Fin n → ℤ)}
    (heven : ∀ x ∈ latSub D H, ∃ k : ℤ, bV D x x = 2 * k)
    {x y : Fin n → ℚ} (hx : x ∈ latSub D H) (hy : y ∈ latSub D H) :
    ∃ k : ℤ, bV D x y = k := by
  obtain ⟨m1, hm1⟩ := heven (x + y) (AddSubgroup.add_mem _ hx hy)
  obtain ⟨m2, hm2⟩ := heven x hx
  obtain ⟨m3, hm3⟩ := heven y hy
  have h2 : 2 * bV D x y = bV D (x + y) (x + y) - bV D x x - bV D y y := by
    rw [bV_add_left, bV_add_right, bV_add_right, bV_comm D y x]
    ring
  refine ⟨m1 - m2 - m3, ?_⟩
  have h2' : 2 * bV D x y = 2 * ((m1 - m2 - m3 : ℤ) : ℚ) := by
    rw [h2, hm1, hm2, hm3]
    push_cast
    ring
  have := congrArg (fun z : ℚ => z / 2) h2'
  field_simp at this
  exact this

/-- An integer, viewed in `QZ = ℝ/ℤ`, is zero. -/
lemma int_cast_QZ_eq_zero' (k : ℤ) : ((k : ℝ) : QZ) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨k, by simp⟩

/-- The lattice-side quadratic form on `M^∨ = π⁻¹(K^⊥)` in dual coordinates. -/
noncomputable def qDual (D : EvenGram n) (K : AddSubgroup (discGroup D))
    (h : ↥(Kpre D (perpSub (discForm D) (isQuadraticForm_discForm D) K))) : QZ :=
  (((D.qform h.1 : ℚ) : ℝ) : QZ)

/-- The lattice form on `M^∨ = π⁻¹(K^⊥)` is constant on cosets of `M = π⁻¹(K)`
(vector form). -/
lemma qDual_vec_eq (D : EvenGram n) (K : AddSubgroup (discGroup D))
    (hK : IsIsotropic (discForm D) K) (h h' : Fin n → ℤ)
    (hh' : h' ∈ Kpre D (perpSub (discForm D) (isQuadraticForm_discForm D) K))
    (hsub : h - h' ∈ Kpre D K) :
    (((D.qform h : ℚ) : ℝ) : QZ) = (((D.qform h' : ℚ) : ℝ) : QZ) := by
  obtain ⟨k1, hk1⟩ := qform_int_of_mem_Kpre D K hK hsub
  have hh'' : h' ∈ Hdual D (Kpre D K) := by
    rw [Hdual_Kpre]
    exact hh'
  obtain ⟨k2, hk2⟩ := hh'' (h - h') hsub
  have hvec : h = h' + (h - h') := by abel
  have hdiff : D.qform h - D.qform h' = ((k1 + k2 : ℤ) : ℚ) := by
    have hq : D.qform h = D.qform h' + (k1 : ℚ) + (k2 : ℚ) := by
      rw [hvec, D.qform_add, hk1, hk2]
    rw [hq]
    push_cast
    ring
  have hzero : (((D.qform h - D.qform h' : ℚ) : ℝ) : QZ) = 0 := by
    have h2 : ((((k1 + k2 : ℤ) : ℚ) : ℝ) : QZ) = 0 := by
      have h1 : ((((k1 + k2 : ℤ) : ℚ) : ℝ)) = ((k1 : ℝ) + (k2 : ℝ)) := by push_cast; ring
      rw [h1, AddCircle.coe_add, int_cast_QZ_eq_zero', int_cast_QZ_eq_zero']
      simp
    exact (congrArg (fun r : ℚ => ((r : ℝ) : QZ)) hdiff).trans h2
  have hsub' : (((D.qform h - D.qform h' : ℚ) : ℝ) : QZ) =
      (((D.qform h : ℚ) : ℝ) : QZ) - (((D.qform h' : ℚ) : ℝ) : QZ) := by
    have hcast : (((D.qform h - D.qform h' : ℚ) : ℝ)) =
        (((D.qform h : ℚ) : ℝ) - ((D.qform h' : ℚ) : ℝ)) := by push_cast; ring
    rw [hcast]
    exact AddCircle.coe_sub 1 _ _
  rw [hsub'] at hzero
  exact sub_eq_zero.mp hzero

/-- The lattice form on `M^∨ = π⁻¹(K^⊥)` is constant on cosets of `M = π⁻¹(K)`. -/
lemma qDual_eq_of_sub_mem (D : EvenGram n) (K : AddSubgroup (discGroup D))
    (hK : IsIsotropic (discForm D) K)
    {h h' : ↥(Kpre D (perpSub (discForm D) (isQuadraticForm_discForm D) K))}
    (hsub : h.1 - h'.1 ∈ Kpre D K) : qDual D K h = qDual D K h' :=
  qDual_vec_eq D K hK h.1 h'.1 h'.2 hsub

/-- The induced form on `M^∨/M ≅ K^⊥/K` (in dual coordinates). -/
noncomputable def qDualQuot (D : EvenGram n) (K : AddSubgroup (discGroup D))
    (hK : IsIsotropic (discForm D) K) :
    ↥(Kpre D (perpSub (discForm D) (isQuadraticForm_discForm D) K)) ⧸
      (Kpre D K).comap (Kpre D (perpSub (discForm D) (isQuadraticForm_discForm D) K)).subtype →
      QZ :=
  Quotient.lift (fun h => qDual D K h) (by
    intro h h' hrel
    change QuotientAddGroup.leftRel
      ((Kpre D K).comap (Kpre D (perpSub (discForm D) (isQuadraticForm_discForm D) K)).subtype)
      h h' at hrel
    rw [QuotientAddGroup.leftRel_apply] at hrel
    rw [AddSubgroup.mem_comap] at hrel
    apply qDual_eq_of_sub_mem D K hK
    -- hrel : -h + h' ∈ Kpre K; rewrite as h - h' ∈ Kpre K
    have := (Kpre D K).neg_mem hrel
    simpa [neg_add_eq_sub, sub_eq_add_neg, add_comm] using this)

/-- **The form induced on `K^⊥/K` is the lattice form of `M = π⁻¹(K)`**: on
representatives, both evaluate to `qform v mod ℤ`. -/
theorem qDualQuot_eq_formPerp (D : EvenGram n) (K : AddSubgroup (discGroup D))
    (hK : IsIsotropic (discForm D) K) (v : Fin n → ℤ)
    (hv : (QuotientAddGroup.mk v : discGroup D) ∈
      perpSub (discForm D) (isQuadraticForm_discForm D) K) :
    qDualQuot D K hK
        (QuotientAddGroup.mk ⟨v, (mem_Kpre_iff D _ v).mpr hv⟩) =
      formPerp (discForm D) (isQuadraticForm_discForm D) hK
        (QuotientAddGroup.mk ⟨QuotientAddGroup.mk v, hv⟩) := by
  rw [formPerp_mk]
  rfl


/-- **Theorem C3 (condensation, lattice side, dual coordinates)**: an isotropic subgroup
`K ≤ A_L = ℤⁿ/Gℤⁿ` corresponds to the even intermediate lattice `M = π⁻¹(K) = G⁻¹(Kpre K)`,
with `L ≤ M ≤ L^∨`, `[M : L] = |K|`, `M^∨ = π⁻¹(K^⊥)`, and the induced form on `M^∨/M`
agrees with the discriminant form of `K^⊥/K`. -/
theorem condensation_C3_lattice (D : EvenGram n) (K : AddSubgroup (discGroup D))
    (hK : IsIsotropic (discForm D) K) :
    latSub D (discRel D) ≤ latSub D (Kpre D K) ∧
    latSub D (Kpre D K) ≤ latSub D (⊤ : AddSubgroup (Fin n → ℤ)) ∧
    (∀ x ∈ latSub D (Kpre D K), ∃ k : ℤ, bV D x x = 2 * k) ∧
    (latSub D (discRel D)).relIndex (latSub D (Kpre D K)) = Nat.card K ∧
    dualOf D (latSub D (Kpre D K)) =
      latSub D (Kpre D (perpSub (discForm D) (isQuadraticForm_discForm D) K)) := by
  refine ⟨latSub_mono D (discRel_le_Kpre D K), latSub_mono D le_top, ?_,
    relIndex_latSub_Kpre D K, dualOf_latSub_Kpre D K⟩
  exact (latSub_Kpre_even_iff_isotropic D K).mpr hK

/-- **Theorem C3 (converse direction)**: every even intermediate lattice `H` with
`G ℤⁿ ≤ H ≤ ℤⁿ` is the preimage of an isotropic subgroup `K = H/Gℤⁿ`. -/
theorem condensation_C3_converse (D : EvenGram n) {H : AddSubgroup (Fin n → ℤ)}
    (hH : discRel D ≤ H)
    (heven : ∀ x ∈ latSub D H, ∃ k : ℤ, bV D x x = 2 * k) :
    IsIsotropic (discForm D) (Kimg D H) ∧ Kpre D (Kimg D H) = H :=
  (even_intermediate_iff D hH).mp heven

/-- An even intermediate lattice is integral for the bilinear form `b(x,y) = xᵀ G y`. -/
theorem integral_of_even (D : EvenGram n) {H : AddSubgroup (Fin n → ℤ)}
    (heven : ∀ x ∈ latSub D H, ∃ k : ℤ, bV D x x = 2 * k)
    {x y : Fin n → ℚ} (hx : x ∈ latSub D H) (hy : y ∈ latSub D H) :
    ∃ k : ℤ, bV D x y = k :=
  bV_int_of_even D heven hx hy

/-- The dual of the fundamental lattice `L = ℤⁿ` equals `latSub ⊤ = G⁻¹ ℤⁿ`. -/
theorem dualOf_intLat_eq (D : EvenGram n) :
    dualOf D (intLat n) = latSub D (⊤ : AddSubgroup (Fin n → ℤ)) := dualOf_intLat D

end CondLattice

end PaperA

namespace PaperA

open Matrix

section C3Isometry

variable {n : ℕ} (D : EvenGram n) (K : AddSubgroup (discGroup D))

/-! ### The lattice form on `M^∨ = H^⊥` and the equivalence `K^⊥/K ≃ H^⊥/H` -/

/-- The lattice-side quadratic form on `M^∨ = H^⊥` (`H = Kpre K`) in dual coordinates. -/
noncomputable def qDualH (h : ↥(Hdual D (Kpre D K))) : QZ :=
  (((D.qform h.1 : ℚ) : ℝ) : QZ)

/-- `qDualH` is constant on cosets of `H = Kpre K` when `K` is isotropic. -/
lemma qDualH_eq_of_sub_mem (hK : IsIsotropic (discForm D) K)
    {h h' : ↥(Hdual D (Kpre D K))} (hsub : h.1 - h'.1 ∈ Kpre D K) :
    qDualH D K h = qDualH D K h' := by
  obtain ⟨k1, hk1⟩ := qform_int_of_mem_Kpre D K hK hsub
  obtain ⟨k2, hk2⟩ := h'.2 (h.1 - h'.1) hsub
  have hvec : h.1 = h'.1 + (h.1 - h'.1) := by abel
  have hdiff : D.qform h.1 - D.qform h'.1 = ((k1 + k2 : ℤ) : ℚ) := by
    have hq : D.qform h.1 = D.qform h'.1 + (k1 : ℚ) + (k2 : ℚ) := by
      rw [hvec, D.qform_add, hk1, hk2]
    rw [hq]
    push_cast
    ring
  have hzero : (((D.qform h.1 - D.qform h'.1 : ℚ) : ℝ) : QZ) = 0 := by
    have h2 : ((((k1 + k2 : ℤ) : ℚ) : ℝ) : QZ) = 0 := by
      have h1 : ((((k1 + k2 : ℤ) : ℚ) : ℝ)) = ((k1 : ℝ) + (k2 : ℝ)) := by push_cast; ring
      rw [h1, AddCircle.coe_add, int_cast_QZ_eq_zero', int_cast_QZ_eq_zero']
      simp
    exact (congrArg (fun r : ℚ => ((r : ℝ) : QZ)) hdiff).trans h2
  have hsub' : (((D.qform h.1 - D.qform h'.1 : ℚ) : ℝ) : QZ) =
      (((D.qform h.1 : ℚ) : ℝ) : QZ) - (((D.qform h'.1 : ℚ) : ℝ) : QZ) := by
    have hcast : (((D.qform h.1 - D.qform h'.1 : ℚ) : ℝ)) =
        (((D.qform h.1 : ℚ) : ℝ) - ((D.qform h'.1 : ℚ) : ℝ)) := by push_cast; ring
    rw [hcast]
    exact AddCircle.coe_sub 1 _ _
  rw [hsub'] at hzero
  exact sub_eq_zero.mp hzero

/-- The lattice form on `M^∨/M ≅ H^⊥/H`. -/
noncomputable def qDualQuotH (hK : IsIsotropic (discForm D) K) :
    ↥(Hdual D (Kpre D K)) ⧸ (Kpre D K).comap (Hdual D (Kpre D K)).subtype → QZ :=
  Quotient.lift (fun h => qDualH D K h) (by
    intro h h' hrel
    change QuotientAddGroup.leftRel
      ((Kpre D K).comap (Hdual D (Kpre D K)).subtype) h h' at hrel
    rw [QuotientAddGroup.leftRel_apply] at hrel
    rw [AddSubgroup.mem_comap] at hrel
    apply qDualH_eq_of_sub_mem D K hK
    have := (Kpre D K).neg_mem hrel
    simpa [neg_add_eq_sub, sub_eq_add_neg, add_comm] using this)

/-- A representative in `ℤⁿ` of a class in `K^⊥ ≤ A_L`. -/
noncomputable def perpRep (x : ↥(perpSub (discForm D) (isQuadraticForm_discForm D) K)) :
    Fin n → ℤ :=
  Quotient.out x.1

lemma perpRep_spec (x : ↥(perpSub (discForm D) (isQuadraticForm_discForm D) K)) :
    (QuotientAddGroup.mk (perpRep D K x) : discGroup D) = x.1 :=
  Quotient.out_eq x.1

lemma perpRep_mem_Hdual (x : ↥(perpSub (discForm D) (isQuadraticForm_discForm D) K)) :
    perpRep D K x ∈ Hdual D (Kpre D K) := by
  rw [Hdual_Kpre, mem_Kpre_iff, perpRep_spec]
  exact x.2

/-- The homomorphism from `K^⊥` (as a subgroup of `A_L`) to `H^⊥/H`, where
`H = Kpre K`. -/
noncomputable def perpHom (hK : IsIsotropic (discForm D) K) :
    ↥(perpSub (discForm D) (isQuadraticForm_discForm D) K) →+
      ↥(Hdual D (Kpre D K)) ⧸ (Kpre D K).comap (Hdual D (Kpre D K)).subtype where
  toFun x := QuotientAddGroup.mk ⟨perpRep D K x, perpRep_mem_Hdual D K x⟩
  map_zero' := by
    apply (QuotientAddGroup.eq_zero_iff (N := (Kpre D K).comap (Hdual D (Kpre D K)).subtype) _).mpr
    rw [AddSubgroup.mem_comap]
    change perpRep D K 0 ∈ Kpre D K
    rw [mem_Kpre_iff]
    have h0 : (QuotientAddGroup.mk (perpRep D K 0) : discGroup D) = 0 := by
      rw [perpRep_spec]; rfl
    rw [h0]
    exact K.zero_mem
  map_add' := by
    intro x y
    have hadd : (⟨perpRep D K (x + y), perpRep_mem_Hdual D K (x + y)⟩ : ↥(Hdual D (Kpre D K)))
        - (⟨perpRep D K x, perpRep_mem_Hdual D K x⟩ +
            ⟨perpRep D K y, perpRep_mem_Hdual D K y⟩) ∈
        (Kpre D K).comap (Hdual D (Kpre D K)).subtype := by
      rw [AddSubgroup.mem_comap]
      change perpRep D K (x + y) - (perpRep D K x + perpRep D K y) ∈ Kpre D K
      apply discRel_le_Kpre D K
      rw [← QuotientAddGroup.eq_zero_iff (N := discRel D)]
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add,
        perpRep_spec, perpRep_spec, perpRep_spec]
      simp
    show (QuotientAddGroup.mk ⟨perpRep D K (x + y), perpRep_mem_Hdual D K (x + y)⟩ :
        ↥(Hdual D (Kpre D K)) ⧸ (Kpre D K).comap (Hdual D (Kpre D K)).subtype) =
      QuotientAddGroup.mk ⟨perpRep D K x, perpRep_mem_Hdual D K x⟩ +
        QuotientAddGroup.mk ⟨perpRep D K y, perpRep_mem_Hdual D K y⟩
    rw [← QuotientAddGroup.mk_add]
    exact (QuotientAddGroup.eq_iff_sub_mem (N := (Kpre D K).comap (Hdual D (Kpre D K)).subtype)).mpr hadd

lemma subInPerp_le_ker (hK : IsIsotropic (discForm D) K) :
    subInPerp (isQuadraticForm_discForm D) (K := K) hK ≤ (perpHom D K hK).ker := by
  intro x hx
  rw [AddMonoidHom.mem_ker]
  rw [← QuotientAddGroup.mk_zero]
  apply (QuotientAddGroup.eq_zero_iff (N := (Kpre D K).comap (Hdual D (Kpre D K)).subtype) _).mpr
  rw [AddSubgroup.mem_comap]
  change perpRep D K x ∈ Kpre D K
  rw [mem_Kpre_iff]
  rw [perpRep_spec]
  exact hx

/-- The homomorphism `K^⊥/K → H^⊥/H`. -/
noncomputable def quotPerpHom (hK : IsIsotropic (discForm D) K) :
    quotPerp (discForm D) (isQuadraticForm_discForm D) hK →+
      ↥(Hdual D (Kpre D K)) ⧸ (Kpre D K).comap (Hdual D (Kpre D K)).subtype :=
  QuotientAddGroup.lift (subInPerp (isQuadraticForm_discForm D) (K := K) hK)
    (perpHom D K hK) (subInPerp_le_ker D K hK)

lemma quotPerpHom_mk (hK : IsIsotropic (discForm D) K)
    (x : ↥(perpSub (discForm D) (isQuadraticForm_discForm D) K)) :
    quotPerpHom D K hK (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk ⟨perpRep D K x, perpRep_mem_Hdual D K x⟩ :=
  QuotientAddGroup.lift_mk _ _ x

lemma quotPerpHom_surjective (hK : IsIsotropic (discForm D) K) :
    Function.Surjective (quotPerpHom D K hK) := by
  intro y
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective (s :=
    (Kpre D K).comap (Hdual D (Kpre D K)).subtype) y
  have hw2 : w.1 ∈ Kpre D (perpSub (discForm D) (isQuadraticForm_discForm D) K) := by
    rw [← Hdual_Kpre]
    exact w.2
  have hw : (QuotientAddGroup.mk w.1 : discGroup D) ∈
      perpSub (discForm D) (isQuadraticForm_discForm D) K :=
    (mem_Kpre_iff D _ w.1).mp hw2
  let x : ↥(perpSub (discForm D) (isQuadraticForm_discForm D) K) := ⟨QuotientAddGroup.mk w.1, hw⟩
  refine ⟨QuotientAddGroup.mk x, ?_⟩
  rw [quotPerpHom_mk]
  apply (QuotientAddGroup.eq_iff_sub_mem (N := (Kpre D K).comap (Hdual D (Kpre D K)).subtype)).mpr
  rw [AddSubgroup.mem_comap]
  change perpRep D K x - w.1 ∈ Kpre D K
  apply discRel_le_Kpre D K
  rw [← QuotientAddGroup.eq_zero_iff (N := discRel D)]
  rw [QuotientAddGroup.mk_sub, perpRep_spec]
  exact sub_self _

lemma quotPerpHom_injective (hK : IsIsotropic (discForm D) K) :
    Function.Injective (quotPerpHom D K hK) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective (s :=
    subInPerp (isQuadraticForm_discForm D) (K := K) hK) t
  rw [quotPerpHom_mk] at ht
  have hmem : perpRep D K x ∈ Kpre D K := by
    have h0 : (⟨perpRep D K x, perpRep_mem_Hdual D K x⟩ :
        ↥(Hdual D (Kpre D K))) ∈
        (Kpre D K).comap (Hdual D (Kpre D K)).subtype :=
      (QuotientAddGroup.eq_zero_iff (N := (Kpre D K).comap (Hdual D (Kpre D K)).subtype) _).mp ht
    rw [AddSubgroup.mem_comap] at h0
    exact h0
  apply (QuotientAddGroup.eq_zero_iff (N := subInPerp (isQuadraticForm_discForm D) (K := K) hK) _).mpr
  change x.1 ∈ K
  have hmem' : (QuotientAddGroup.mk (perpRep D K x) : discGroup D) ∈ K :=
    (mem_Kpre_iff D K _).mp hmem
  rw [perpRep_spec] at hmem'
  exact hmem'

/-- The additive equivalence `K^⊥/K ≃ M^∨/M` in dual coordinates. -/
noncomputable def quotPerpEquiv (hK : IsIsotropic (discForm D) K) :
    quotPerp (discForm D) (isQuadraticForm_discForm D) hK ≃+
      ↥(Hdual D (Kpre D K)) ⧸ (Kpre D K).comap (Hdual D (Kpre D K)).subtype :=
  AddEquiv.ofBijective (quotPerpHom D K hK)
    ⟨quotPerpHom_injective D K hK, quotPerpHom_surjective D K hK⟩

/-- **`disc(M) ≅ K^⊥/K` isometric**: the form induced on `K^⊥/K` is isometric to the
lattice form on `M^∨/M` (in dual coordinates). -/
theorem isometric_formPerp_qDualQuot (hK : IsIsotropic (discForm D) K) :
    Isometric (formPerp (discForm D) (isQuadraticForm_discForm D) hK) (qDualQuotH D K hK) := by
  refine ⟨quotPerpEquiv D K hK, fun t => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective (s :=
    subInPerp (isQuadraticForm_discForm D) (K := K) hK) t
  change qDualQuotH D K hK (quotPerpHom D K hK (QuotientAddGroup.mk x)) =
    formPerp (discForm D) (isQuadraticForm_discForm D) hK (QuotientAddGroup.mk x)
  rw [quotPerpHom_mk, formPerp_mk]
  change qDualH D K ⟨perpRep D K x, perpRep_mem_Hdual D K x⟩ = discForm D x.1
  rw [← perpRep_spec D K x]
  rfl

end C3Isometry

end PaperA

/-! ## Compatibility with the core's `overlatSub` (lattice C3) -/

namespace PaperA

section OverlatCompat

variable {n : ℕ}

/-- `Kpre` coincides with the core's `overlatSub`. -/
lemma Kpre_eq_overlatSub (D : EvenGram n) (K : AddSubgroup (discGroup D)) :
    Kpre D K = overlatSub D K := rfl

/-- Duality for the core's `overlatSub`: `(π⁻¹ K)^∨ = π⁻¹(K^⊥)` in `ℚⁿ`. -/
theorem dualOf_latSub_overlatSub (D : EvenGram n) (K : AddSubgroup (discGroup D)) :
    dualOf D (latSub D (overlatSub D K)) =
      latSub D (overlatSub D (perpSub (discForm D) (isQuadraticForm_discForm D) K)) := by
  rw [← Kpre_eq_overlatSub]
  exact dualOf_latSub_Kpre D K

/-- Evenness of the core's overlattice `π⁻¹(K)` iff `K` is isotropic. -/
theorem latSub_overlatSub_even_iff_isotropic (D : EvenGram n)
    (K : AddSubgroup (discGroup D)) :
    (∀ x ∈ latSub D (overlatSub D K), ∃ k : ℤ, bV D x x = 2 * k) ↔
      IsIsotropic (discForm D) K := by
  rw [← Kpre_eq_overlatSub]
  exact latSub_Kpre_even_iff_isotropic D K

/-- Index formula `[M : L] = |K|` for the core's `overlatSub`. -/
theorem relIndex_latSub_overlatSub (D : EvenGram n) (K : AddSubgroup (discGroup D)) :
    (latSub D (discRel D)).relIndex (latSub D (overlatSub D K)) = Nat.card K := by
  rw [← Kpre_eq_overlatSub]
  exact relIndex_latSub_Kpre D K

/-- The core's `overlatticeForm` is isometric to the lattice form on `M^∨/M`. -/
theorem isometric_overlatticeForm_qDualQuotH (D : EvenGram n) (K : AddSubgroup (discGroup D))
    (hK : IsIsotropic (discForm D) K) :
    Isometric (overlatticeForm D hK) (qDualQuotH D K hK) :=
  isometric_formPerp_qDualQuot D K hK

/-- The intermediate lattice attached to `K` recovers `K` under `Kimg`. -/
theorem Kimg_overlatSub (D : EvenGram n) (K : AddSubgroup (discGroup D)) :
    Kimg D (overlatSub D K) = K := by
  rw [← Kpre_eq_overlatSub]
  exact Kimg_Kpre D K

end OverlatCompat

end PaperA

namespace PaperA

#print axioms PaperA.ratToQZ_injective
#print axioms PaperA.ratToQZ_mk
#print axioms PaperA.ratLift_unique
#print axioms PaperA.ratToQZ_ratLift
#print axioms PaperA.hasPhase_push_iff
#print axioms PaperA.isFiniteMetricGroup_push_iff
#print axioms PaperA.gaussSumRat_discFormRat
#print axioms PaperA.pushRat_discFormRat
#print axioms PaperA.hasPhaseRat_discFormRat_iff
#print axioms PaperA.discFormRat
#print axioms PaperA.isFiniteMetricGroupRat_discFormRat
#print axioms PaperA.dualOf_latSub_Kpre
#print axioms PaperA.Hdual_Kpre
#print axioms PaperA.latSub_Kpre_even_iff_isotropic
#print axioms PaperA.relIndex_latSub_Kpre
#print axioms PaperA.Kpre_Kimg
#print axioms PaperA.Kimg_Kpre
#print axioms PaperA.even_intermediate_iff
#print axioms PaperA.quotPerpEquiv
#print axioms PaperA.isometric_formPerp_qDualQuot
#print axioms PaperA.condensation_C3_lattice
#print axioms PaperA.Kpre_eq_overlatSub
#print axioms PaperA.relIndex_latSub_overlatSub
#print axioms PaperA.isometric_overlatticeForm_qDualQuotH

end PaperA
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

namespace PaperA

universe u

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

/-! ### Complementary polar-orthogonal decompositions -/

section ComplDecomposition

variable {A : Type*} [AddCommGroup A]

/-- Restriction of a form to an additive subgroup. -/
def restrictForm (q : A → QZ) (S : AddSubgroup A) : S → QZ := fun x => q x.1

/-- A complementary polar-orthogonal decomposition of a quadratic form gives an
isometry with the orthogonal sum of the two restricted forms. -/
theorem isometric_compl_orth (q : A → QZ) (hq : IsQuadraticForm q)
    (S T : AddSubgroup A) (hsup : S ⊔ T = ⊤) (hdisj : Disjoint S T)
    (horth : ∀ x ∈ S, ∀ y ∈ T, polar q x y = 0) :
    Isometric q (orth (restrictForm q S) (restrictForm q T)) := by
  refine ⟨(complAddEquiv S T hsup hdisj).symm, fun x => ?_⟩
  let e := complAddEquiv S T hsup hdisj
  let p := e.symm x
  have hx : p.1.1 + p.2.1 = x := by
    have h := e.apply_symm_apply x
    change p.1.1 + p.2.1 = x at h
    exact h
  change q p.1.1 + q p.2.1 = q x
  rw [← hx, hq.quad_add p.1.1 p.2.1, horth p.1.1 p.1.2 p.2.1 p.2.2, add_zero]

/-- Gauss sums multiply along a complementary polar-orthogonal decomposition. -/
theorem gaussSum_compl_orth [Fintype A] (q : A → QZ) (hq : IsQuadraticForm q)
    (S T : AddSubgroup A) [Fintype S] [Fintype T]
    (hsup : S ⊔ T = ⊤) (hdisj : Disjoint S T)
    (horth : ∀ x ∈ S, ∀ y ∈ T, polar q x y = 0) :
    gaussSum q = gaussSum (restrictForm q S) * gaussSum (restrictForm q T) := by
  obtain ⟨e, he⟩ := isometric_compl_orth q hq S T hsup hdisj horth
  have h : gaussSum (orth (restrictForm q S) (restrictForm q T)) = gaussSum q :=
    gaussSum_congr e he
  rw [← h, gaussSum_orth]

end ComplDecomposition

/-! ### Finite metric groups of prime-power type and primary decomposition -/

/-- A finite metric group whose underlying group is a `p`-group (for a prime `p`). -/
structure PFMG where
  p : ℕ
  hp : p.Prime
  A : Type u
  addGroup : AddCommGroup A
  fintype : Fintype A
  q : A → QZ
  hq : IsFiniteMetricGroup q
  primary : ∀ x : A, ∃ k : ℕ, p ^ k • x = 0

attribute [instance] PFMG.addGroup PFMG.fintype

namespace PFMG

variable (f : PFMG.{u})

/-- The underlying group is nontrivial if its cardinality is > 1. -/
lemma exists_ne_zero_of_one_lt_card (h : 1 < Fintype.card f.A) : ∃ x : f.A, x ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hsub : Subsingleton f.A := ⟨fun x y => by rw [hcon x, hcon y]⟩
  have hcard : Fintype.card f.A ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
  omega

end PFMG

/-- Helper: if two coprime multiples annihilate `x`, then `x = 0`. -/
lemma eq_zero_of_coprime_nsmul_eq_zero {G : Type*} [AddCommGroup G] {a b : ℕ}
    (hcop : Nat.Coprime a b) {x : G} (ha : a • x = 0) (hb : b • x = 0) : x = 0 := by
  have h1 : addOrderOf x ∣ a := addOrderOf_dvd_iff_nsmul_eq_zero.mpr ha
  have h2 : addOrderOf x ∣ b := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hb
  have hd : addOrderOf x ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd h1 h2
  have h3 := (addOrderOf_dvd_iff_nsmul_eq_zero (x := x) (n := 1)).mp hd
  simpa using h3

/-- **Primary orthogonal decomposition.** Every finite metric group is isometric to an
orthogonal sum of finite metric groups of prime-power type, with pairwise distinct
primes. -/
theorem exists_primary_PFMG_decomposition {A : Type u} [AddCommGroup A] [Fintype A]
    {q : A → QZ} (hq : IsFiniteMetricGroup q) :
    ∃ (n : ℕ) (f : Fin n → PFMG.{u}) (e : A ≃+ (∀ i, (f i).A)),
      (∀ i j, i ≠ j → (f i).p ≠ (f j).p) ∧
      (∀ i, 1 < Fintype.card (f i).A) ∧
      (∀ x : A, q x = ∑ i, (f i).q (e x i)) := by
  classical
  suffices h : ∀ N : ℕ, ∀ (A : Type u) [AddCommGroup A] [Fintype A] (q : A → QZ),
      Fintype.card A = N → IsFiniteMetricGroup q →
      ∃ (n : ℕ) (f : Fin n → PFMG.{u}) (e : A ≃+ (∀ i, (f i).A)),
        (∀ i j, i ≠ j → (f i).p ≠ (f j).p) ∧
        (∀ i, 1 < Fintype.card (f i).A) ∧
        (∀ x : A, q x = ∑ i, (f i).q (e x i)) from
    h (Fintype.card A) A q rfl hq
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro A _ _ q hcard hq
    by_cases hN1 : N = 1
    · -- trivial group: empty decomposition
      have hcard1 : Fintype.card A = 1 := hcard.trans hN1
      let f : Fin 0 → PFMG.{u} := fun i => i.elim0
      have hsub : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard1)
      let e : A ≃+ (∀ i, (f i).A) :=
        { toFun := fun _ i => i.elim0
          invFun := fun _ => 0
          left_inv := fun x => (hsub.elim x 0).symm
          right_inv := fun y => by funext i; exact i.elim0
          map_add' := fun x y => by funext i; exact i.elim0 }
      refine ⟨0, f, e, ?_, ?_, ?_⟩
      · intro i; exact Fin.elim0 i
      · intro i; exact Fin.elim0 i
      · intro x
        have hx : x = 0 := hsub.elim x 0
        rw [hx, hq.1.map_zero]
        simp
    · -- inductive step: split off one prime component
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
      have hqH : IsFiniteMetricGroup (restrictForm q H) :=
        ⟨isQuadraticForm_restrict hq.1 H,
          isNonDegenerate_restrict_left hq.1 hq.2 hsup horth⟩
      have hqK : IsFiniteMetricGroup (restrictForm q K) :=
        ⟨isQuadraticForm_restrict hq.1 K,
          isNonDegenerate_restrict_right hq.1 hq.2 hsup horth⟩
      -- H is nontrivial
      have hHcard : 2 ≤ Fintype.card H := by
        letI : Fact p.Prime := ⟨hp⟩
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
      -- cardinality of K is smaller than N
      have hcard_eq : Fintype.card A = Fintype.card H * Fintype.card K := by
        rw [← Fintype.card_congr (complAddEquiv H K hsup hdisj).toEquiv, Fintype.card_prod]
      have hKpos : 0 < Fintype.card K := Fintype.card_pos
      have hKlt : Fintype.card K < N := by
        have h1 : 1 * Fintype.card K < Fintype.card H * Fintype.card K :=
          Nat.mul_lt_mul_of_pos_right (by omega : 1 < Fintype.card H) hKpos
        rw [one_mul] at h1
        rw [← hcard, hcard_eq]
        exact h1
      -- package H as a primary finite metric group
      let fH : PFMG.{u} :=
        { p := p
          hp := hp
          A := H
          addGroup := inferInstance
          fintype := inferInstance
          q := restrictForm q H
          hq := hqH
          primary := fun x => by
            obtain ⟨j, hj⟩ := AddCommGroup.mem_primaryComponent.mp x.2
            exact ⟨j, Subtype.ext hj⟩ }
      -- induct on K
      obtain ⟨r, fK, eK, hdistK, hnontrivK, hqKsum⟩ :=
        ih (Fintype.card K) hKlt K (restrictForm q K) rfl hqK
      -- distinctness cross prime: no component of K has prime p
      have hp_ne_fK : ∀ j : Fin r, p ≠ (fK j).p := by
        intro j heq
        -- choose a nonzero element of the component
        have hnt : 1 < Fintype.card (fK j).A := hnontrivK j
        obtain ⟨y, hy⟩ := (fK j).exists_ne_zero_of_one_lt_card hnt
        -- transport to K via eK
        let g : ∀ i : Fin r, (fK i).A := Pi.single j y
        let z : K := eK.symm g
        have hzK : m • z = 0 := by
          apply Subtype.ext
          exact z.2
        have hm_g : m • g = 0 := by
          have h := congrArg eK hzK
          rw [map_nsmul, map_zero] at h
          simpa [z] using h
        have hmy : m • y = 0 := by
          have h := congrFun hm_g j
          simpa [g] using h
        -- and the component is killed by p^k
        obtain ⟨l, hl⟩ := (fK j).primary y
        rw [← heq] at hl
        have hcop' : Nat.Coprime (p ^ l) m := hcop_pm.pow_left l
        exact hy (eq_zero_of_coprime_nsmul_eq_zero hcop' hl hmy)
      -- assemble the decomposition
      let f : Fin (r + 1) → PFMG.{u} := Fin.cons fH fK
      let eHK : A ≃+ H × K := (complAddEquiv H K hsup hdisj).symm
      let e : A ≃+ (∀ i, (f i).A) :=
        eHK.trans ((AddEquiv.prodCongr (AddEquiv.refl H) eK).trans
          (addEquivPiFinSucc (α := fun i : Fin (r + 1) => (f i).A)))
      refine ⟨r + 1, f, e, ?_, ?_, ?_⟩
      · -- pairwise distinct primes
        intro i j hij
        cases i using Fin.cases with
        | zero =>
            cases j using Fin.cases with
            | zero => exact absurd rfl hij
            | succ j' => exact hp_ne_fK j'
        | succ i' =>
            cases j using Fin.cases with
            | zero => exact (hp_ne_fK i').symm
            | succ j' =>
                intro h
                have h' : (fK i').p = (fK j').p := by simpa [f] using h
                exact hdistK i' j' (fun h'' => hij (by rw [h''])) h'
      · -- nontriviality
        intro i
        cases i using Fin.cases with
        | zero => simpa [f, fH] using (show 1 < Fintype.card H by omega)
        | succ j => simpa [f] using hnontrivK j
      · -- form identity
        intro x
        -- decompose x using eHK
        let px := eHK x
        have hxE : px.1.1 + px.2.1 = x := by
          have h := (complAddEquiv H K hsup hdisj).apply_symm_apply x
          change px.1.1 + px.2.1 = x at h
          exact h
        have hqx : q x = q px.1.1 + q px.2.1 := by
          rw [← hxE, hq.1.quad_add px.1.1 px.2.1,
            horth px.1.1 px.1.2 px.2.1 px.2.2, add_zero]
        have hqK' : q px.2.1 = ∑ j : Fin r, (fK j).q (eK px.2 j) :=
          hqKsum px.2
        have hterm0 : (f 0).q (e x 0) = q px.1.1 := rfl
        have hterms : ∀ j : Fin r, (f j.succ).q (e x j.succ) = (fK j).q (eK px.2 j) := by
          intro j; rfl
        rw [hqx, Fin.sum_univ_succ, hqK']
        rfl

end PaperA

namespace PaperA

section PFMGResults

variable {n : ℕ}

/-- The orthogonal-sum form of a family of primary finite metric groups. -/
noncomputable def PFMG.finForm (f : Fin n → PFMG.{u}) : (∀ i, (f i).A) → QZ :=
  finOrth (fun i => (f i).q)

/-- A finite orthogonal sum of primary finite metric groups is a finite metric group. -/
lemma isFiniteMetricGroup_PFMG_finForm (f : Fin n → PFMG.{u}) :
    IsFiniteMetricGroup (PFMG.finForm f) := by
  induction n with
  | zero =>
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · unfold PFMG.finForm finOrth
        simp
      · intro x
        unfold PFMG.finForm finOrth
        simp
      · intro x y z
        unfold PFMG.finForm finOrth
        simp [polar]
      · intro x y z
        unfold PFMG.finForm finOrth
        simp [polar]
      · intro x hx
        funext i
        exact i.elim0
  | succ n ih =>
      have h0 : IsFiniteMetricGroup (f 0).q := (f 0).hq
      have htail : IsFiniteMetricGroup (finOrth (fun j : Fin n => (f j.succ).q)) :=
        ih (fun j => f j.succ)
      have horth : IsFiniteMetricGroup
          (orth (f 0).q (finOrth (fun j : Fin n => (f j.succ).q))) :=
        ⟨isQuadraticForm_orth h0.1 htail.1,
          isNonDegenerate_orth h0.1 htail.1 h0.2 htail.2⟩
      exact isFiniteMetricGroup_of_isometric
        (isometric_symm (isometric_finOrth_succ (f := fun i : Fin (n + 1) => (f i).q))).choose
        (isometric_symm (isometric_finOrth_succ (f := fun i : Fin (n + 1) => (f i).q))).choose_spec
        horth

/-- The Gauss sum of a finite orthogonal sum of primary forms is the product of
the Gauss sums. -/
lemma gaussSum_PFMG_finForm (f : Fin n → PFMG.{u}) :
    gaussSum (PFMG.finForm f) = ∏ i, gaussSum ((f i).q) := by
  induction n with
  | zero =>
      unfold PFMG.finForm finOrth gaussSum
      simp
  | succ n ih =>
      have hiso := isometric_finOrth_succ (f := fun i : Fin (n + 1) => (f i).q)
      obtain ⟨e, he⟩ := isometric_symm hiso
      have h1 : gaussSum (PFMG.finForm f) = gaussSum
          (orth (f 0).q (finOrth (fun j : Fin n => (f j.succ).q))) :=
        gaussSum_congr e he
      have htail : gaussSum (finOrth (fun j : Fin n => (f j.succ).q)) =
          ∏ j : Fin n, gaussSum ((f j.succ).q) := by
        simpa [PFMG.finForm] using ih (fun j => f j.succ)
      rw [h1, gaussSum_orth, htail, Fin.prod_univ_succ]

/-- The normalised Gauss sum of a finite orthogonal sum of primary forms is the
product of the normalised Gauss sums. -/
lemma tau_PFMG_finForm (f : Fin n → PFMG.{u}) :
    tau (PFMG.finForm f) = ∏ i, tau ((f i).q) := by
  induction n with
  | zero =>
      unfold PFMG.finForm finOrth tau gaussSum
      simp
  | succ n ih =>
      have hiso := isometric_finOrth_succ (f := fun i : Fin (n + 1) => (f i).q)
      obtain ⟨e, he⟩ := isometric_symm hiso
      have h1 : tau (PFMG.finForm f) = tau
          (orth (f 0).q (finOrth (fun j : Fin n => (f j.succ).q))) :=
        tau_congr e he
      have htail : tau (finOrth (fun j : Fin n => (f j.succ).q)) =
          ∏ j : Fin n, tau ((f j.succ).q) := by
        simpa [PFMG.finForm] using ih (fun j => f j.succ)
      rw [h1, tau_orth, htail, Fin.prod_univ_succ]

end PFMGResults

section PhaseCalculus

/-- The Gauss-sum phase `c(A,q) ∈ ℤ/8` of a finite metric group. -/
noncomputable def phase {A : Type*} [AddCommGroup A] [Fintype A] (q : A → QZ)
    (hq : IsFiniteMetricGroup q) : ZMod 8 :=
  Classical.choose (hasPhase_exists hq)

lemma hasPhase_phase {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hq : IsFiniteMetricGroup q) : HasPhase q (phase q hq) :=
  Classical.choose_spec (hasPhase_exists hq)

lemma isFiniteMetricGroup_orth {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] {q : A → QZ} {q' : B → QZ}
    (hq : IsFiniteMetricGroup q) (hq' : IsFiniteMetricGroup q') :
    IsFiniteMetricGroup (orth q q') :=
  ⟨isQuadraticForm_orth hq.1 hq'.1, isNonDegenerate_orth hq.1 hq'.1 hq.2 hq'.2⟩

/-- The phase is additive under orthogonal sums. -/
lemma phase_orth {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    {q : A → QZ} {q' : B → QZ} (hq : IsFiniteMetricGroup q) (hq' : IsFiniteMetricGroup q') :
    phase (orth q q') (isFiniteMetricGroup_orth hq hq') = phase q hq + phase q' hq' := by
  apply hasPhase_unique (isFiniteMetricGroup_orth hq hq')
  · exact hasPhase_phase _
  · exact hasPhase_orth (hasPhase_phase hq) (hasPhase_phase hq')

/-- The phase is negated under negation of the form. -/
lemma phase_neg {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hq : IsFiniteMetricGroup q) :
    phase (-q) ⟨isQuadraticForm_negForm hq.1, isNonDegenerate_negForm hq.2⟩ =
      - phase q hq := by
  apply hasPhase_unique ⟨isQuadraticForm_negForm hq.1, isNonDegenerate_negForm hq.2⟩
  · exact hasPhase_phase _
  · exact hasPhase_neg (hasPhase_phase hq)

/-- The phase of a finite orthogonal sum of primary forms is the sum of the phases. -/
lemma phase_PFMG_finForm (f : Fin n → PFMG.{u}) :
    phase (PFMG.finForm f) (isFiniteMetricGroup_PFMG_finForm f) =
      ∑ i, phase ((f i).q) ((f i).hq) := by
  apply hasPhase_unique (isFiniteMetricGroup_PFMG_finForm f)
  · exact hasPhase_phase _
  · exact hasPhase_finOrth_phase (fun i => hasPhase_phase ((f i).hq))

/-- The phase is the sum of the phases of any primary orthogonal decomposition. -/
theorem phase_eq_sum_of_decomposition {A : Type u} [AddCommGroup A] [Fintype A]
    {q : A → QZ} (hq : IsFiniteMetricGroup q)
    {n : ℕ} {f : Fin n → PFMG.{u}} {e : A ≃+ (∀ i, (f i).A)}
    (hqsum : ∀ x : A, q x = ∑ i, (f i).q (e x i)) :
    phase q hq = ∑ i, phase ((f i).q) ((f i).hq) := by
  have hphase1 : HasPhase q (phase q hq) := hasPhase_phase hq
  have hphase2 : HasPhase (PFMG.finForm f) (phase q hq) :=
    hasPhase_congr e (fun x => (hqsum x).symm) hphase1
  have hphase3 : HasPhase (PFMG.finForm f) (∑ i, phase ((f i).q) ((f i).hq)) :=
    hasPhase_finOrth_phase (fun i => hasPhase_phase ((f i).hq))
  exact hasPhase_unique (isFiniteMetricGroup_PFMG_finForm f) hphase2 hphase3

/-- **Primary phase formula:** the phase of a finite metric group is the sum of the
phases of the primary components in its primary orthogonal decomposition. -/
theorem phase_eq_sum_primary {A : Type u} [AddCommGroup A] [Fintype A]
    {q : A → QZ} (hq : IsFiniteMetricGroup q) :
    ∃ (n : ℕ) (f : Fin n → PFMG.{u}) (e : A ≃+ (∀ i, (f i).A)),
      (∀ i j, i ≠ j → (f i).p ≠ (f j).p) ∧
      (∀ i, 1 < Fintype.card (f i).A) ∧
      (∀ x : A, q x = ∑ i, (f i).q (e x i)) ∧
      phase q hq = ∑ i, phase ((f i).q) ((f i).hq) := by
  obtain ⟨n, f, e, h1, h2, h3⟩ := exists_primary_PFMG_decomposition hq
  exact ⟨n, f, e, h1, h2, h3, phase_eq_sum_of_decomposition hq h3⟩

end PhaseCalculus

end PaperA

namespace PaperA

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

end PaperA

namespace PaperA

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

end PaperA

namespace PaperA

section CyclicOddPackaging

lemma isFiniteMetricGroup_cyclicForm_odd (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (u : ℤ) (hu : ¬ (p : ℤ) ∣ u) (hk : 0 < k) :
    IsFiniteMetricGroup (cyclicForm p k u) :=
  ⟨isQuadraticForm_cyclicForm p k hp u, isNonDegenerate_cyclicForm p k hp hp2 u hu hk⟩

end CyclicOddPackaging

section Order12

/-- The order-12 group `ℤ/2 × ℤ/2 × ℤ/3` of Proposition N. -/
abbrev A0 : Type := (ZMod 2 × ZMod 2) × ZMod 3

/-- The quadratic form `(x²+y²)/4 + 2z²/3` on `A0`. -/
noncomputable def qA0 (x : A0) : QZ :=
  ((((((x.1.1.val : ℤ) ^ 2 + (x.1.2.val : ℤ) ^ 2 : ℤ)) : ℝ) / (4 : ℝ)) : QZ) +
    (((((2 * (x.2.val : ℤ) ^ 2 : ℤ)) : ℝ) / (3 : ℝ)) : QZ)

/-- The same form decomposed into the three canonical blocks `C₁(1) ⊕ C₁(1) ⊕ O(3,1,2)`. -/
noncomputable def qA0Blocks : A0 → QZ :=
  orth (orth (Block2.form (.C 1 1)) (Block2.form (.C 1 1))) (cyclicForm 3 1 2)

lemma qA0Blocks_eq_qA0 : qA0Blocks = qA0 := by
  funext x
  unfold qA0Blocks qA0 orth Block2.form cyclicForm
  simp only [pow_one, Nat.cast_ofNat]
  -- combine the two denominator-4 terms
  have h14 : (((((1 * (x.1.1.val : ℤ) ^ 2 : ℤ)) : ℝ) / ((2 : ℝ) ^ (1 + 1))) : QZ) =
      (((((x.1.1.val : ℤ) ^ 2 : ℤ)) : ℝ) / (4 : ℝ) : QZ) := by
    congr 1; norm_num
  have h24 : (((((1 * (x.1.2.val : ℤ) ^ 2 : ℤ)) : ℝ) / ((2 : ℝ) ^ (1 + 1))) : QZ) =
      (((((x.1.2.val : ℤ) ^ 2 : ℤ)) : ℝ) / (4 : ℝ) : QZ) := by
    congr 1; norm_num
  have hcombine : (((((x.1.1.val : ℤ) ^ 2 : ℤ) : ℝ) / (4 : ℝ) : ℝ) : QZ) +
      (((((x.1.2.val : ℤ) ^ 2 : ℤ) : ℝ) / (4 : ℝ) : ℝ) : QZ) =
      ((((((x.1.1.val : ℤ) ^ 2 + (x.1.2.val : ℤ) ^ 2 : ℤ) : ℝ) / (4 : ℝ) : ℝ) : QZ)) := by
    rw [← AddCircle.coe_add]
    congr 1
    push_cast
    ring
  rw [h14, h24, hcombine]

lemma hasPhase_C1_one : HasPhase (Block2.form (.C 1 1)) 1 := by
  have h := hasPhase_C_block 1 (by norm_num) 1 (by norm_num : Odd (1 : ℤ))
  simpa [eps2] using h

lemma hasPhase_O3112 : HasPhase (cyclicForm 3 1 2) 6 := by
  have h := hasPhase_cyclicForm_odd_p3 (p := 3) (m := 0) (u := 2)
    (hp2 := by norm_num) (hu := by decide) (h3 := by norm_num)
  have hleg : legendreSym 3 2 = -1 := by decide
  have hphase : (2 * (legendreSym 3 2 : ZMod 8)) = (6 : ZMod 8) := by
    rw [hleg]; decide
  rw [hphase] at h
  simpa using h

lemma isFiniteMetricGroup_O3112 : IsFiniteMetricGroup (cyclicForm 3 1 2) := by
  apply isFiniteMetricGroup_cyclicForm_odd 3 1 (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)

lemma isFiniteMetricGroup_C1_one : IsFiniteMetricGroup (Block2.form (.C 1 1)) :=
  isFiniteMetricGroup_C_block 1 1 (by norm_num) (by norm_num : Odd (1 : ℤ))

lemma isFiniteMetricGroup_qA0 : IsFiniteMetricGroup qA0 := by
  have hblocks : IsFiniteMetricGroup qA0Blocks :=
    isFiniteMetricGroup_orth
      (isFiniteMetricGroup_orth isFiniteMetricGroup_C1_one isFiniteMetricGroup_C1_one)
      isFiniteMetricGroup_O3112
  rw [qA0Blocks_eq_qA0] at hblocks
  exact hblocks

lemma hasPhase_qA0 : HasPhase qA0 0 := by
  have h2 : HasPhase (orth (Block2.form (.C 1 1)) (Block2.form (.C 1 1))) (1 + 1) :=
    hasPhase_orth hasPhase_C1_one hasPhase_C1_one
  have h3 : HasPhase qA0Blocks ((1 + 1) + 6) :=
    hasPhase_orth h2 hasPhase_O3112
  have h0 : ((1 + 1) + 6 : ZMod 8) = 0 := by decide
  rw [h0] at h3
  rw [qA0Blocks_eq_qA0] at h3
  exact h3

lemma tau_qA0 : tau qA0 = 1 := by
  simpa [HasPhase] using hasPhase_qA0

/-- The order-12 form `A₀` is anisotropic: its only isotropic element is zero. -/
lemma qA0_eq_zero_iff (x : A0) : qA0 x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hden : qA0 x = ((((3 * ((x.1.1.val : ℤ) ^ 2 + (x.1.2.val : ℤ) ^ 2) +
        8 * (x.2.val : ℤ) ^ 2 : ℤ) : ℝ) / 12 : ℝ) : QZ) := by
      unfold qA0
      rw [← AddCircle.coe_add]
      rw [QZ.coe_eq_iff]
      refine ⟨0, ?_⟩
      push_cast
      ring
    rw [hden] at hx
    have h0 : ((((0 : ℤ) : ℝ) / 12 : ℝ) : QZ) = 0 := by simp
    rw [← h0] at hx
    have hdiv : (12 : ℤ) ∣ 3 * ((x.1.1.val : ℤ) ^ 2 + (x.1.2.val : ℤ) ^ 2) +
        8 * (x.2.val : ℤ) ^ 2 := by
      have hz : ((((3 * ((x.1.1.val : ℤ) ^ 2 + (x.1.2.val : ℤ) ^ 2) +
        8 * (x.2.val : ℤ) ^ 2 : ℤ) : ZMod 12) = 0)) := by
        have := (QZ.coe_div_eq_iff (a := 3 * ((x.1.1.val : ℤ) ^ 2 +
          (x.1.2.val : ℤ) ^ 2) + 8 * (x.2.val : ℤ) ^ 2) (b := 0)
          (n := 12) (by norm_num)).mp hx
        exact this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp hz
    have hb1 : x.1.1.val = 0 ∨ x.1.1.val = 1 := by
      have := ZMod.val_lt x.1.1; omega
    have hb2 : x.1.2.val = 0 ∨ x.1.2.val = 1 := by
      have := ZMod.val_lt x.1.2; omega
    have hb3 : x.2.val = 0 ∨ x.2.val = 1 ∨ x.2.val = 2 := by
      have := ZMod.val_lt x.2; omega
    have hzero : x.1.1.val = 0 ∧ x.1.2.val = 0 ∧ x.2.val = 0 := by
      rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2 <;>
        rcases hb3 with h3 | h3 | h3
      · exact ⟨h1, h2, h3⟩
      all_goals exfalso; norm_num [h1, h2, h3] at hdiv
    apply Prod.ext
    · apply Prod.ext
      · exact (ZMod.val_eq_zero x.1.1).mp hzero.1
      · exact (ZMod.val_eq_zero x.1.2).mp hzero.2.1
    · exact (ZMod.val_eq_zero x.2).mp hzero.2.2
  · intro hx
    rw [hx]
    exact isFiniteMetricGroup_qA0.1.map_zero

end Order12

end PaperA

namespace PaperA

section PhaseOfBlocks

lemma phase_E_block (r : ℕ) (hr : 0 < r) :
    phase (Block2.form (.E r)) (isFiniteMetricGroup_E_block r hr) = 0 := by
  apply hasPhase_unique (isFiniteMetricGroup_E_block r hr)
  · exact hasPhase_phase _
  · exact hasPhase_E_block r hr

lemma phase_F_block (r : ℕ) (hr : 0 < r) :
    phase (Block2.form (.F r)) (isFiniteMetricGroup_F_block r hr) = 4 * (r : ZMod 8) := by
  apply hasPhase_unique (isFiniteMetricGroup_F_block r hr)
  · exact hasPhase_phase _
  · exact hasPhase_F_block r hr

lemma phase_C1_one : phase (Block2.form (.C 1 1)) isFiniteMetricGroup_C1_one = 1 := by
  apply hasPhase_unique isFiniteMetricGroup_C1_one
  · exact hasPhase_phase _
  · exact hasPhase_C1_one

end PhaseOfBlocks

section Order12Consequences

lemma card_A0 : Fintype.card A0 = 12 := by
  simp [A0]

lemma phase_qA0 : phase qA0 isFiniteMetricGroup_qA0 = 0 := by
  apply hasPhase_unique isFiniteMetricGroup_qA0
  · exact hasPhase_phase _
  · exact hasPhase_qA0

lemma gaussSum_qA0 : gaussSum qA0 = ((Real.sqrt 12 : ℝ) : ℂ) := by
  have h := tau_qA0
  unfold tau at h
  rw [card_A0] at h
  have hsqrt : ((Real.sqrt (12 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 12 := Real.sqrt_pos.mpr (by norm_num)
    exact_mod_cast this.ne'
  field_simp at h
  simpa using h

/-- `A₀` has no Lagrangian subgroup: it is anisotropic. -/
lemma not_exists_lagrangian_qA0 : ¬ ∃ L : AddSubgroup A0, IsLagrangian qA0 L := by
  rintro ⟨L, hzero, horth, hmax⟩
  have hLbot : L = ⊥ := by
    apply le_antisymm
    · intro x hx
      rw [AddSubgroup.mem_bot]
      exact (qA0_eq_zero_iff x).mp (hzero x hx)
    · exact bot_le
  have hx0 : ∀ x : A0, x = 0 := by
    intro x
    have hmem : x ∈ L := hmax x (fun y hy => by
      rw [hLbot] at hy
      rw [AddSubgroup.mem_bot] at hy
      subst hy
      exact isFiniteMetricGroup_qA0.1.polar_zero_right x)
    rw [hLbot] at hmem
    exact AddSubgroup.mem_bot.mp hmem
  have hne : (((1 : ZMod 2), (0 : ZMod 2)), (0 : ZMod 3)) ≠ (0 : A0) := by
    decide
  exact hne (hx0 _)

end Order12Consequences

end PaperA

namespace PaperA

section CanonicalPrimaryComponent

/-- The restriction of a finite metric form to any primary component (components at
primes not dividing the order are trivial) is again a finite metric form. -/
lemma isFiniteMetricGroup_restrict_primaryComponent {A : Type u} [AddCommGroup A]
    [Fintype A] {q : A → QZ} (hq : IsFiniteMetricGroup q) (p : ℕ) (hp : p.Prime) :
    IsFiniteMetricGroup (restrictForm q (AddCommGroup.primaryComponent A p)) := by
  classical
  refine ⟨isQuadraticForm_restrict hq.1 _, ?_⟩
  set N : ℕ := Fintype.card A
  by_cases hpdvd : p ∣ N
  · set k : ℕ := N.factorization p
    set m : ℕ := N / p ^ k
    have hN0 : N ≠ 0 := Fintype.card_ne_zero
    have hpk_mul : p ^ k * m = N := by
      rw [show k = N.factorization p from rfl, show m = N / p ^ k from rfl]
      exact Nat.ordProj_mul_ordCompl_eq_self N p
    have hcop_pm : Nat.Coprime p m := by
      rw [show m = N / p ^ k from rfl, show k = N.factorization p from rfl]
      exact Nat.coprime_ordCompl hp hN0
    have hcop : Nat.Coprime (p ^ k) m := hcop_pm.pow_left k
    have hk : 0 < k := by
      rw [show k = N.factorization p from rfl]
      exact hp.factorization_pos_of_dvd hN0 hpdvd
    have hcardHK : p ^ k * m = Fintype.card A := by
      rw [← show N = Fintype.card A from rfl]; exact hpk_mul
    let H : AddSubgroup A := AddCommGroup.primaryComponent A p
    let K : AddSubgroup A := kerSmul A m
    have hsup : H ⊔ K = ⊤ := sup_primaryComponent_kerSmul hcop hcardHK
    have horth : ∀ x ∈ H, ∀ y ∈ K, polar q x y = 0 := by
      intro x hx y hy
      exact polar_eq_zero_of_primaryComponent_kerSmul hq.1 hk hcop hx (mem_kerSmul.mp hy)
    exact isNonDegenerate_restrict_left hq.1 hq.2 hsup horth
  · have hHbot : AddCommGroup.primaryComponent A p = ⊥ := by
      rw [AddSubgroup.eq_bot_iff_forall]
      intro x hx
      rw [AddCommGroup.mem_primaryComponent] at hx
      obtain ⟨j, hj⟩ := hx
      have h1 : addOrderOf x ∣ p ^ j := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hj
      have h2 : addOrderOf x ∣ N := addOrderOf_dvd_card
      have hcop : Nat.Coprime (p ^ j) N :=
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpdvd).pow_left j
      have hd : addOrderOf x ∣ 1 := by
        have h := Nat.dvd_gcd h1 h2
        rwa [hcop.gcd_eq_one] at h
      have hx0 := (addOrderOf_dvd_iff_nsmul_eq_zero (x := x) (n := 1)).mp hd
      simpa using hx0
    intro x _
    exact Subtype.ext (AddSubgroup.mem_bot.mp (by rw [← hHbot]; exact x.2))

end CanonicalPrimaryComponent

end PaperA

namespace PaperA

/-- Every admissible Wall–Durfee 2-adic block is a finite metric group. -/
lemma isFiniteMetricGroup_block2_of_valid (b : Block2) (hb : b.Valid) :
    IsFiniteMetricGroup (Block2.form b) := by
  cases b with
  | C r t => exact isFiniteMetricGroup_C_block r t hb.1 hb.2
  | E r => exact isFiniteMetricGroup_E_block r hb
  | F r => exact isFiniteMetricGroup_F_block r hb

/-- Every admissible Wall–Durfee block has a Gauss-sum phase. -/
lemma exists_hasPhase_block2_of_valid (b : Block2) (hb : b.Valid) :
    ∃ c : ZMod 8, HasPhase (Block2.form b) c :=
  hasPhase_exists (isFiniteMetricGroup_block2_of_valid b hb)

end PaperA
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
example : E6G.det = 3 := by decide

set_option maxRecDepth 20000 in
example : E6G * E6adj = 3 • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by decide

set_option maxRecDepth 20000 in
example : E6adj * E6G = 3 • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by decide

end PaperA

namespace PaperA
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

end PaperA

namespace PaperA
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

end PaperA

namespace PaperA

/-- The Gram matrix of `A₁²`. -/
noncomputable def A1sq : EvenGram 2 :=
  (gramPow2 1 (by norm_num)).orth (gramPow2 1 (by norm_num))

/-- The rank-8 even Gram matrix of `A₁² ⊕ E₆`. -/
noncomputable def DE6A1sq : EvenGram 8 := DE6.orth A1sq

lemma DE6_det_natAbs : DE6.G.det.natAbs = 3 := by
  change E6G.det.natAbs = 3
  rw [E6G_det]
  rfl

lemma A1sq_det_natAbs : A1sq.G.det.natAbs = 4 := by
  unfold A1sq
  rw [orth_det_natAbs]
  simp [gramPow2]

lemma DE6A1sq_det_natAbs : DE6A1sq.G.det.natAbs = 12 := by
  unfold DE6A1sq
  rw [orth_det_natAbs, DE6_det_natAbs, A1sq_det_natAbs]

/-- Bridge: the `C₁(1)` block form agrees with the `C 1 1` block as bundled in `FMG2`
(their underlying additive structures are definitionally the same). -/
lemma isometric_C1_block_FMG2 :
    Isometric (Block2.form (.C 1 1)) (FMG2.C 1 1 (by norm_num) (by norm_num)).q := by
  refine ⟨{ toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
            map_add' := fun _ _ => rfl }, ?_⟩
  intro x
  rfl

lemma isometric_disc_A1sq :
    Isometric (discForm A1sq)
      (orth (Block2.form (.C 1 1)) (Block2.form (.C 1 1))) := by
  have h1 : Isometric (discForm (gramPow2 1 (by norm_num : 1 ≤ 1)))
      (Block2.form (.C 1 1)) :=
    isometric_trans (isometric_disc_gramPow2 1 (by norm_num : 1 ≤ 1))
      (isometric_symm isometric_C1_block_FMG2)
  have horth := isometric_disc_orth (gramPow2 1 (by norm_num : 1 ≤ 1))
    (gramPow2 1 (by norm_num : 1 ≤ 1))
  exact isometric_trans horth (isometric_orth_congr h1 h1)

lemma isometric_disc_DE6A1sq :
    Isometric (discForm DE6A1sq)
      (orth (cyclicForm 3 1 2)
        (orth (Block2.form (.C 1 1)) (Block2.form (.C 1 1)))) := by
  have h := isometric_disc_orth DE6 A1sq
  exact isometric_trans h (isometric_orth_congr isometric_disc_DE6 isometric_disc_A1sq)

/-- **Proposition N (positive definite realisation).** The order-12 form
`A₀ = ℤ/2 × ℤ/2 × ℤ/3`, `q = (x²+y²)/4 + 2z²/3`, is the discriminant form of the
rank-8 even lattice `A₁² ⊕ E₆` (Gram matrix block-diagonal of `diag(2,2)` and the
`E₆` Cartan matrix), of determinant `12`. -/
theorem isometric_qA0_discForm_DE6A1sq :
    Isometric qA0 (discForm DE6A1sq) := by
  have hcomm : Isometric
      (orth (orth (Block2.form (.C 1 1)) (Block2.form (.C 1 1))) (cyclicForm 3 1 2))
      (orth (cyclicForm 3 1 2)
        (orth (Block2.form (.C 1 1)) (Block2.form (.C 1 1)))) :=
    isometric_orth_comm _ _
  have hblocks : Isometric qA0Blocks (discForm DE6A1sq) :=
    isometric_trans hcomm (isometric_symm isometric_disc_DE6A1sq)
  rw [← qA0Blocks_eq_qA0]
  exact hblocks

theorem exists_even_lattice_realizing_A0 :
    ∃ D : EvenGram 8, Isometric qA0 (discForm D) :=
  ⟨DE6A1sq, isometric_qA0_discForm_DE6A1sq⟩

end PaperA
namespace PaperA

lemma hasPhase_of_isometric {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    {q : A → QZ} {q' : B → QZ} (h : Isometric q q') {c : ZMod 8}
    (hc : HasPhase q' c) : HasPhase q c := by
  obtain ⟨e, he⟩ := h
  refine hasPhase_congr e.symm (fun y => ?_) hc
  have h1 := he (e.symm y)
  rw [e.apply_symm_apply] at h1
  exact h1.symm

lemma hasPhase_discForm_DE6 : HasPhase (discForm DE6) 6 :=
  hasPhase_of_isometric isometric_disc_DE6 hasPhase_O3112

lemma hasPhase_discForm_A1sq : HasPhase (discForm A1sq) 2 := by
  have horth : HasPhase (orth (Block2.form (.C 1 1)) (Block2.form (.C 1 1))) 2 := by
    have h := hasPhase_orth hasPhase_C1_one hasPhase_C1_one
    have h2 : (1 + 1 : ZMod 8) = 2 := by decide
    rwa [h2] at h
  exact hasPhase_of_isometric isometric_disc_A1sq horth

lemma hasPhase_discForm_DE6A1sq : HasPhase (discForm DE6A1sq) 0 :=
  hasPhase_of_isometric (isometric_symm isometric_qA0_discForm_DE6A1sq) hasPhase_qA0

end PaperA


namespace PaperA

lemma QZ.coe_div_nat_eq {n : ℕ} (hn : n ≠ 0) {A B : ℤ}
    (h : (A : ZMod n) = (B : ZMod n)) :
    ((((A : ℤ) : ℝ) / (n : ℝ) : ℝ) : QZ) =
      ((((B : ℤ) : ℝ) / (n : ℝ) : ℝ) : QZ) := by
  rw [QZ.coe_div_eq_iff hn]
  exact h

/-- The even Gram matrix `[[0, N], [N, 0]]` with `N = 2^r`. -/
noncomputable def DE (r : ℕ) (hr : 0 < r) : EvenGram 2 where
  G := !![0, (2 : ℤ) ^ r; (2 : ℤ) ^ r, 0]
  isSymm := by
    rw [Matrix.IsSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  even_diag := by
    intro i
    fin_cases i <;> simp
  det_ne_zero := by
    rw [Matrix.det_fin_two]
    simp

lemma DE_Ginv (r : ℕ) (hr : 0 < r) :
    (DE r hr).Ginv = !![0, (((2 : ℚ) ^ r)⁻¹); (((2 : ℚ) ^ r)⁻¹), 0] := by
  unfold EvenGram.Ginv EvenGram.Gq DE
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]

lemma DE_det_natAbs (r : ℕ) (hr : 0 < r) :
    (DE r hr).G.det.natAbs = 2 ^ r * 2 ^ r := by
  have hdet : (DE r hr).G.det = -((2 ^ r : ℕ) * (2 ^ r : ℕ) : ℤ) := by
    unfold DE
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, zero_sub]
    push_cast
    ring
  rw [hdet, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]

noncomputable def DEeval (r : ℕ) (hr : 0 < r) :
    discGroup (DE r hr) →+ (ZMod (2 ^ r) × ZMod (2 ^ r)) :=
  QuotientAddGroup.lift (discRel (DE r hr))
    { toFun := fun v : Fin 2 → ℤ =>
        (((v 0 : ℤ) : ZMod (2 ^ r)), ((v 1 : ℤ) : ZMod (2 ^ r)))
      map_zero' := by simp
      map_add' := by intro v w; simp }
    (by
      intro v hv
      obtain ⟨u, hu⟩ := (mem_discRel_iff _ v).mp hv
      have hv0 : v 0 = (2 : ℤ) ^ r * u 1 := by
        have h := congrFun hu 0
        simp [EvenGram.Gmul, DE, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
        exact h.symm
      have hv1 : v 1 = (2 : ℤ) ^ r * u 0 := by
        have h := congrFun hu 1
        simp [EvenGram.Gmul, DE, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
        exact h.symm
      ext
      · change ((v 0 : ℤ) : ZMod (2 ^ r)) = 0
        rw [hv0, Int.cast_mul]
        have h0 : (((2 : ℤ) ^ r : ℤ) : ZMod (2 ^ r)) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact dvd_refl _
        rw [h0, zero_mul]
      · change ((v 1 : ℤ) : ZMod (2 ^ r)) = 0
        rw [hv1, Int.cast_mul]
        have h0 : (((2 : ℤ) ^ r : ℤ) : ZMod (2 ^ r)) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact dvd_refl _
        rw [h0, zero_mul])

@[simp] lemma DEeval_mk (r : ℕ) (hr : 0 < r) (v : Fin 2 → ℤ) :
    DEeval r hr (QuotientAddGroup.mk v) =
      (((v 0 : ℤ) : ZMod (2 ^ r)), ((v 1 : ℤ) : ZMod (2 ^ r))) := rfl

lemma DEeval_surjective (r : ℕ) (hr : 0 < r) : Function.Surjective (DEeval r hr) := by
  intro p
  refine ⟨QuotientAddGroup.mk (fun i : Fin 2 => if i = 0 then (p.1.val : ℤ) else (p.2.val : ℤ)), ?_⟩
  rw [DEeval_mk]
  ext
  · simp [ZMod.natCast_zmod_val]
  · simp [ZMod.natCast_zmod_val]

lemma card_discGroup_DE (r : ℕ) (hr : 0 < r) :
    Fintype.card (discGroup (DE r hr)) = 2 ^ r * 2 ^ r := by
  rw [card_discGroup_fintype, DE_det_natAbs]

lemma DEeval_bijective (r : ℕ) (hr : 0 < r) : Function.Bijective (DEeval r hr) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨DEeval_surjective r hr, ?_⟩
  rw [card_discGroup_DE]
  simp [Fintype.card_prod]

noncomputable def DEequiv (r : ℕ) (hr : 0 < r) :
    discGroup (DE r hr) ≃+ (ZMod (2 ^ r) × ZMod (2 ^ r)) :=
  AddEquiv.ofBijective (DEeval r hr) (DEeval_bijective r hr)

lemma DEquad (r : ℕ) (hr : 0 < r) (v : Fin 2 → ℤ) :
    (DE r hr).qform v = ((v 0 : ℚ) * (v 1 : ℚ)) / ((2 : ℚ) ^ r) := by
  unfold EvenGram.qform EvenGram.bform
  rw [DE_Ginv]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, zq]
  ring

lemma isometric_disc_DE (r : ℕ) (hr : 0 < r) :
    Isometric (discForm (DE r hr)) (Block2.form (.E r)) := by
  refine ⟨DEequiv r hr, ?_⟩
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ v =>
    change Block2.form (.E r) (DEeval r hr (QuotientAddGroup.mk v)) =
      discForm (DE r hr) (QuotientAddGroup.mk v)
    rw [DEeval_mk, discForm_apply, DEquad]
    have hform : ∀ p : ZMod (2 ^ r) × ZMod (2 ^ r),
        Block2.form (.E r) p =
          (((((p.1.val : ℤ) * (p.2.val : ℤ) : ℤ) : ℝ) / ((2 ^ r : ℕ) : ℝ) : ℝ) : QZ) := by
      intro p
      have h : Block2.form (.E r) p =
          (((((p.1.val : ℤ) * (p.2.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ r) : ℝ) : QZ) := rfl
      rw [h, show ((2 : ℝ) ^ r) = ((2 ^ r : ℕ) : ℝ) by push_cast; ring]
    rw [hform]
    have hR : (((((v 0 : ℚ) * (v 1 : ℚ)) / ((2 : ℚ) ^ r) : ℚ) : ℝ) : QZ) =
        (((((v 0 : ℤ) * (v 1 : ℤ) : ℤ) : ℝ) / ((2 ^ r : ℕ) : ℝ) : ℝ) : QZ) := by
      congr 1
      push_cast
      ring
    rw [hR]
    apply QZ.coe_div_nat_eq (n := 2 ^ r) (pow_ne_zero r (by norm_num))
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

end PaperA

namespace PaperA

lemma hasPhase_discForm_DE (r : ℕ) (hr : 0 < r) :
    HasPhase (discForm (DE r hr)) 0 :=
  hasPhase_of_isometric (isometric_disc_DE r hr) (hasPhase_E_block r hr)

theorem exists_even_lattice_realizing_E_block (r : ℕ) (hr : 0 < r) :
    ∃ D : EvenGram 2, Isometric (discForm D) (Block2.form (.E r)) :=
  ⟨DE r hr, isometric_disc_DE r hr⟩

end PaperA

namespace PaperA

open Matrix

lemma E6G_quad_eq (v : Fin 6 → ℚ) :
    (∑ i : Fin 6, ∑ j : Fin 6, v i * (((E6G i j : ℤ) : ℚ) * v j)) =
      2 * (v 0 - v 2 / 2) ^ 2 + 2 * (v 1 - v 3 / 2) ^ 2 +
        (3 / 2 : ℚ) * (v 2 - (2 / 3 : ℚ) * v 3) ^ 2 +
        (5 / 6 : ℚ) * (v 3 - (6 / 5 : ℚ) * v 4) ^ 2 +
        (4 / 5 : ℚ) * (v 4 - (5 / 4 : ℚ) * v 5) ^ 2 +
        (3 / 4 : ℚ) * (v 5) ^ 2 := by
  simp [Fin.sum_univ_six, E6G]
  ring

lemma E6G_quad_pos (v : Fin 6 → ℚ) (hv : v ≠ 0) :
    0 < ∑ i : Fin 6, ∑ j : Fin 6, v i * (((E6G i j : ℤ) : ℚ) * v j) := by
  rw [E6G_quad_eq]
  set z0 : ℚ := v 0 - v 2 / 2
  set z1 : ℚ := v 1 - v 3 / 2
  set z2 : ℚ := v 2 - (2 / 3 : ℚ) * v 3
  set z3 : ℚ := v 3 - (6 / 5 : ℚ) * v 4
  set z4 : ℚ := v 4 - (5 / 4 : ℚ) * v 5
  set z5 : ℚ := v 5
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

end PaperA

namespace PaperA

/-- Positive definiteness of an integer Gram matrix, tested on rational vectors. -/
def PosDefInt {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ v : Fin n → ℚ, v ≠ 0 → 0 < ∑ i, ∑ j, v i * (((G i j : ℤ) : ℚ) * v j)

lemma E6G_posDef : PosDefInt E6G := E6G_quad_pos

lemma gramPow2_one_posDef : PosDefInt (gramPow2 1 (by norm_num)).G := by
  intro v hv
  have hsum : (∑ i : Fin 1, ∑ j : Fin 1, v i *
      ((((gramPow2 1 (by norm_num)).G i j : ℤ) : ℚ) * v j)) = 2 * (v 0) ^ 2 := by
    simp [gramPow2]
    ring
  rw [hsum]
  have hv0 : v 0 ≠ 0 := by
    intro h
    apply hv
    funext i
    fin_cases i
    exact h
  have := sq_pos_of_ne_zero hv0
  nlinarith

lemma quad_orth_dot {n m : ℕ} (D : EvenGram n) (E : EvenGram m)
    (v : Fin (n + m) → ℚ) :
    dotProduct v (((D.orth E).G.map (Int.cast : ℤ → ℚ)).mulVec v) =
      dotProduct (fun i : Fin n => v (finSumFinEquiv (Sum.inl i)))
        (((D.G.map (Int.cast : ℤ → ℚ)).mulVec
          (fun i : Fin n => v (finSumFinEquiv (Sum.inl i))))) +
      dotProduct (fun i : Fin m => v (finSumFinEquiv (Sum.inr i)))
        (((E.G.map (Int.cast : ℤ → ℚ)).mulVec
          (fun i : Fin m => v (finSumFinEquiv (Sum.inr i))))) := by
  set e := (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m))
  have hM : (D.orth E).G.map (Int.cast : ℤ → ℚ) =
      Matrix.reindex e e (Matrix.fromBlocks (D.G.map (Int.cast : ℤ → ℚ))
        (0 : Matrix (Fin n) (Fin m) ℚ) 0 (E.G.map (Int.cast : ℤ → ℚ))) := by
    ext i j
    rcases hi : finSumFinEquiv.symm i with a | a <;>
      rcases hj : finSumFinEquiv.symm j with b | b <;>
      simp [EvenGram.orth, blockDiagMatrix, e, Matrix.reindex_apply, Matrix.map_apply, Matrix.fromBlocks, hi, hj]
  rw [hM, dotProduct_reindex_mulVec, dotProduct_fromBlocks_diag_left]
  congr 1 <;> (congr 1 <;> funext i <;> rfl)

lemma sum_eq_dotProduct {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℚ) :
    (∑ i : Fin n, ∑ j : Fin n, v i * (((G i j : ℤ) : ℚ) * v j)) =
      dotProduct v ((G.map (Int.cast : ℤ → ℚ)).mulVec v) := by
  simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

lemma quad_orth_split {n m : ℕ} (D : EvenGram n) (E : EvenGram m)
    (v : Fin (n + m) → ℚ) :
    (∑ i : Fin (n + m), ∑ j : Fin (n + m), v i *
        ((((D.orth E).G i j : ℤ) : ℚ) * v j)) =
      (∑ i : Fin n, ∑ j : Fin n, v (finSumFinEquiv (Sum.inl i)) *
        (((D.G i j : ℤ) : ℚ) * v (finSumFinEquiv (Sum.inl j)))) +
      (∑ i : Fin m, ∑ j : Fin m, v (finSumFinEquiv (Sum.inr i)) *
        (((E.G i j : ℤ) : ℚ) * v (finSumFinEquiv (Sum.inr j)))) := by
  rw [sum_eq_dotProduct, quad_orth_dot, sum_eq_dotProduct, sum_eq_dotProduct]

lemma orth_posDef {n m : ℕ} (D : EvenGram n) (E : EvenGram m)
    (hD : PosDefInt D.G) (hE : PosDefInt E.G) : PosDefInt (D.orth E).G := by
  intro v hv
  rw [quad_orth_split]
  let vD : Fin n → ℚ := fun i => v (finSumFinEquiv (Sum.inl i))
  let vE : Fin m → ℚ := fun i => v (finSumFinEquiv (Sum.inr i))
  have hDnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, vD i * (((D.G i j : ℤ) : ℚ) * vD j) := by
    by_cases h : vD = 0
    · simp [h]
    · exact le_of_lt (hD vD h)
  have hEnonneg : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, vE i * (((E.G i j : ℤ) : ℚ) * vE j) := by
    by_cases h : vE = 0
    · simp [h]
    · exact le_of_lt (hE vE h)
  have hvne : vD ≠ 0 ∨ vE ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨hD0, hE0⟩ := h
    apply hv
    funext i
    cases hi : finSumFinEquiv.symm i with
    | inl a =>
        have hia : i = finSumFinEquiv (Sum.inl a) := by
          rw [← hi]; simp
        rw [hia]
        simpa [vD] using congrFun hD0 a
    | inr b =>
        have hib : i = finSumFinEquiv (Sum.inr b) := by
          rw [← hi]; simp
        rw [hib]
        simpa [vE] using congrFun hE0 b
  have hD0 : (∑ i : Fin n, ∑ j : Fin n, vD i * (((D.G i j : ℤ) : ℚ) * vD j)) =
      ∑ i : Fin n, ∑ j : Fin n, v (finSumFinEquiv (Sum.inl i)) *
        (((D.G i j : ℤ) : ℚ) * v (finSumFinEquiv (Sum.inl j))) := rfl
  have hE0 : (∑ i : Fin m, ∑ j : Fin m, vE i * (((E.G i j : ℤ) : ℚ) * vE j)) =
      ∑ i : Fin m, ∑ j : Fin m, v (finSumFinEquiv (Sum.inr i)) *
        (((E.G i j : ℤ) : ℚ) * v (finSumFinEquiv (Sum.inr j))) := rfl
  rw [← hD0, ← hE0]
  rcases hvne with h | h
  · have hpos := hD vD h
    linarith
  · have hpos := hE vE h
    linarith

lemma A1sq_posDef : PosDefInt A1sq.G := by
  unfold A1sq
  exact orth_posDef _ _ gramPow2_one_posDef gramPow2_one_posDef

lemma DE6_posDef : PosDefInt DE6.G := by
  change PosDefInt E6G
  exact E6G_posDef

lemma DE6A1sq_posDef : PosDefInt DE6A1sq.G := by
  unfold DE6A1sq
  exact orth_posDef _ _ DE6_posDef A1sq_posDef

theorem exists_positive_definite_gram_realizing_A0 :
    ∃ D : EvenGram 8, PosDefInt D.G ∧ Isometric qA0 (discForm D) :=
  ⟨DE6A1sq, DE6A1sq_posDef, isometric_qA0_discForm_DE6A1sq⟩

end PaperA

namespace PaperA

/-- Bridge between the `C_r(1)` block form on `(Block2.C r 1).group` and the
bundled `FMG2.C r 1` form (definitionally the same additive structure). -/
lemma isometric_C_block_ONE_FMG2 (r : ℕ) (hr : 1 ≤ r) :
    Isometric (Block2.form (.C r 1))
      (FMG2.C r 1 hr (by norm_num : Odd (1 : ℤ))).q := by
  refine ⟨{ toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
            map_add' := fun _ _ => rfl }, ?_⟩
  intro x
  rfl

/-- Every `C_r(1)` block is realised by the rank-one even lattice with Gram matrix
`[2^r]`. -/
theorem isometric_disc_gramPow2_C_block_ONE (r : ℕ) (hr : 1 ≤ r) :
    Isometric (discForm (gramPow2 r hr)) (Block2.form (.C r 1)) :=
  isometric_trans (isometric_disc_gramPow2 r hr)
    (isometric_symm (isometric_C_block_ONE_FMG2 r hr))

theorem exists_even_lattice_realizing_C_block_ONE (r : ℕ) (hr : 1 ≤ r) :
    ∃ D : EvenGram 1, Isometric (discForm D) (Block2.form (.C r 1)) :=
  ⟨gramPow2 r hr, isometric_disc_gramPow2_C_block_ONE r hr⟩

end PaperA

namespace PaperA

#print axioms PaperA.exists_primary_PFMG_decomposition
#print axioms PaperA.isFiniteMetricGroup_PFMG_finForm
#print axioms PaperA.phase_eq_sum_primary
#print axioms PaperA.phase_orth
#print axioms PaperA.phase_neg
#print axioms PaperA.isNonDegenerate_E_block
#print axioms PaperA.isNonDegenerate_F_block
#print axioms PaperA.isFiniteMetricGroup_E_block
#print axioms PaperA.isFiniteMetricGroup_F_block
#print axioms PaperA.hasPhase_qA0
#print axioms PaperA.tau_qA0
#print axioms PaperA.card_A0
#print axioms PaperA.not_exists_lagrangian_qA0
#print axioms PaperA.isometric_disc_DE6
#print axioms PaperA.exists_even_lattice_realizing_A0
#print axioms PaperA.isometric_disc_DE
#print axioms PaperA.exists_even_lattice_realizing_E_block
#print axioms PaperA.exists_positive_definite_gram_realizing_A0
#print axioms PaperA.isometric_disc_gramPow2_C_block_ONE
#print axioms PaperA.exists_even_lattice_realizing_C_block_ONE
#print axioms PaperA.isometric_qA0_discForm_DE6A1sq
#print axioms PaperA.hasPhase_discForm_DE6A1sq

end PaperA

open Matrix

namespace PaperA

/-- The rank-one even lattice with Gram matrix `(w)`, for an even nonzero integer `w`. -/
noncomputable def rankOne (w : ℤ) (hw : Even w) (hne : w ≠ 0) : EvenGram 1 where
  G := Matrix.of (fun _ _ : Fin 1 => w)
  isSymm := by
    rw [Matrix.IsSymm]
    ext i j
    simp
  even_diag := by
    intro i
    simpa only [Matrix.of_apply] using hw
  det_ne_zero := by
    rw [Matrix.det_fin_one]
    simpa only [Matrix.of_apply] using hne

@[simp] lemma rankOne_G (w : ℤ) (hw : Even w) (hne : w ≠ 0) :
    (rankOne w hw hne).G = Matrix.of (fun _ _ : Fin 1 => w) := rfl

lemma rankOne_Gq (w : ℤ) (hw : Even w) (hne : w ≠ 0) :
    (rankOne w hw hne).Gq = Matrix.of (fun _ _ : Fin 1 => (w : ℚ)) := by
  ext i j
  simp [EvenGram.Gq, rankOne]

lemma rankOne_Ginv (w : ℤ) (hw : Even w) (hne : w ≠ 0) :
    (rankOne w hw hne).Ginv = Matrix.of (fun _ _ : Fin 1 => ((w : ℚ))⁻¹) := by
  unfold EvenGram.Ginv
  rw [rankOne_Gq]
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, inv_mul_cancel₀ (by exact_mod_cast hne : (w:ℚ) ≠ 0)]

lemma rankOne_qform (w : ℤ) (hw : Even w) (hne : w ≠ 0) (v : Fin 1 → ℤ) :
    (rankOne w hw hne).qform v = (((v 0 : ℤ) ^ 2 : ℚ) / (2 * (w : ℚ))) := by
  simp only [EvenGram.qform, EvenGram.bform, rankOne_Ginv, Matrix.mulVec, dotProduct,
    Fin.sum_univ_one, Matrix.of_apply, zq_apply]
  ring

lemma diag_Gq {n : ℕ} (w : Fin n → ℤ) (heven : ∀ i, Even (w i)) (hne : ∀ i, w i ≠ 0) :
    (EvenGram.diag w heven hne).Gq = Matrix.diagonal (fun i => (w i : ℚ)) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [EvenGram.Gq, EvenGram.diag]
  · simp [EvenGram.Gq, EvenGram.diag, h]

lemma diag_Ginv {n : ℕ} (w : Fin n → ℤ) (heven : ∀ i, Even (w i)) (hne : ∀ i, w i ≠ 0) :
    (EvenGram.diag w heven hne).Ginv = Matrix.diagonal (fun i => ((w i : ℚ))⁻¹) := by
  unfold EvenGram.Ginv
  rw [diag_Gq]
  apply Matrix.inv_eq_left_inv
  rw [Matrix.diagonal_mul_diagonal]
  have hfun : (fun i => ((w i : ℚ))⁻¹ * (w i : ℚ)) = fun _ => (1 : ℚ) := by
    funext i
    exact inv_mul_cancel₀ (by exact_mod_cast hne i)
  rw [hfun, Matrix.diagonal_one]

lemma diag_qform {n : ℕ} (w : Fin n → ℤ) (heven : ∀ i, Even (w i)) (hne : ∀ i, w i ≠ 0)
    (v : Fin n → ℤ) :
    (EvenGram.diag w heven hne).qform v =
      ∑ i : Fin n, (((v i : ℤ) ^ 2 : ℚ) / (2 * (w i : ℚ))) := by
  rw [EvenGram.qform, EvenGram.bform_eq_sum, diag_Ginv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.diagonal_apply_eq, zq_apply]
    ring
  · intro j _ hj
    have hne : i ≠ j := fun h => hj h.symm
    rw [Matrix.diagonal_apply_ne _ hne]
    simp
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The additive map `ℤⁿ → ∏ i, ℤ/w_i`, `v ↦ (v_i mod w_i)`. -/
noncomputable def diagToPi {n : ℕ} (w : Fin n → ℤ) (heven : ∀ i, Even (w i)) (hne : ∀ i, w i ≠ 0) :
    (Fin n → ℤ) →+ (∀ i : Fin n, discGroup (rankOne (w i) (heven i) (hne i))) where
  toFun v := fun i => QuotientAddGroup.mk (fun _ : Fin 1 => v i)
  map_zero' := by
    funext i
    exact QuotientAddGroup.mk_zero _
  map_add' := by
    intro a b
    funext i
    change QuotientAddGroup.mk (s := discRel (rankOne (w i) (heven i) (hne i))) (fun _ : Fin 1 => (a + b) i)
      = QuotientAddGroup.mk (s := discRel (rankOne (w i) (heven i) (hne i))) (fun _ : Fin 1 => a i)
        + QuotientAddGroup.mk (s := discRel (rankOne (w i) (heven i) (hne i))) (fun _ : Fin 1 => b i)
    rw [show (fun _ : Fin 1 => (a + b) i) = (fun _ : Fin 1 => a i) + (fun _ : Fin 1 => b i) from rfl,
      QuotientAddGroup.mk_add]

@[simp] lemma diagToPi_apply {n : ℕ} (w : Fin n → ℤ) (heven : ∀ i, Even (w i)) (hne : ∀ i, w i ≠ 0)
    (v : Fin n → ℤ) (i : Fin n) :
    diagToPi w heven hne v i =
      QuotientAddGroup.mk (s := discRel (rankOne (w i) (heven i) (hne i))) (fun _ : Fin 1 => v i) :=
  rfl

/-- The additive map `A_{diag w} → ∏ i, A_{⟨w_i⟩}`. -/
noncomputable def diagHom {n : ℕ} (w : Fin n → ℤ) (heven : ∀ i, Even (w i)) (hne : ∀ i, w i ≠ 0) :
    discGroup (EvenGram.diag w heven hne) →+
      (∀ i : Fin n, discGroup (rankOne (w i) (heven i) (hne i))) :=
  QuotientAddGroup.lift (discRel (EvenGram.diag w heven hne)) (diagToPi w heven hne) (by
    intro v hv
    obtain ⟨u, hu⟩ := (mem_discRel_iff _ v).mp hv
    funext i
    rw [Pi.zero_apply, diagToPi_apply, QuotientAddGroup.eq_zero_iff]
    refine (mem_discRel_iff _ (fun _ : Fin 1 => v i)).mpr ⟨fun _ : Fin 1 => u i, ?_⟩
    have h := congrFun hu i
    simp only [EvenGram.diag_G, Matrix.mulVec, dotProduct, Matrix.diagonal_apply] at h
    rw [Finset.sum_eq_single i] at h
    · rw [← h]
      funext j
      simp [Matrix.mulVec, dotProduct]
    · intro k _ hk
      have hki : i ≠ k := fun h' => hk h'.symm
      simp [hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi)

@[simp] lemma diagHom_mk {n : ℕ} (w : Fin n → ℤ) (heven : ∀ i, Even (w i)) (hne : ∀ i, w i ≠ 0)
    (v : Fin n → ℤ) (i : Fin n) :
    diagHom w heven hne (QuotientAddGroup.mk v) i =
      QuotientAddGroup.mk (s := discRel (rankOne (w i) (heven i) (hne i))) (fun _ : Fin 1 => v i) := by
  simp [diagHom, diagToPi]

lemma diagHom_injective {n : ℕ} (w : Fin n → ℤ) (heven : ∀ i, Even (w i)) (hne : ∀ i, w i ≠ 0) :
    Function.Injective (diagHom w heven hne) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | _ v =>
    rw [QuotientAddGroup.eq_zero_iff]
    have hvi : ∀ i, ∃ u : Fin 1 → ℤ,
        (rankOne (w i) (heven i) (hne i)).G.mulVec u = (fun _ : Fin 1 => v i) := by
      intro i
      have h0 : diagHom w heven hne (QuotientAddGroup.mk v) i = 0 := by rw [hx]; rfl
      rw [diagHom_mk, QuotientAddGroup.eq_zero_iff] at h0
      exact (mem_discRel_iff _ _).mp h0
    choose u hu using hvi
    refine (mem_discRel_iff _ v).mpr ⟨fun i => u i 0, ?_⟩
    funext i
    have h := congrFun (hu i) 0
    simp only [rankOne_G, Matrix.mulVec, dotProduct, Matrix.of_apply] at h
    rw [Finset.sum_eq_single (0 : Fin 1)] at h
    · simp only [EvenGram.diag_G, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single i]
      · rw [if_pos rfl]
        exact h
      · intro k _ hk
        have hik : i ≠ k := fun h' => hk h'.symm
        simp [hik]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro k _ hk
      exact absurd (Subsingleton.elim k 0) hk
    · intro h0; exact absurd (Finset.mem_univ (0 : Fin 1)) h0

lemma diagHom_surjective {n : ℕ} (w : Fin n → ℤ) (heven : ∀ i, Even (w i)) (hne : ∀ i, w i ≠ 0) :
    Function.Surjective (diagHom w heven hne) := by
  intro y
  have hy : ∀ i : Fin n, ∃ r : Fin 1 → ℤ,
      QuotientAddGroup.mk (s := discRel (rankOne (w i) (heven i) (hne i))) r = y i :=
    fun i => QuotientAddGroup.mk_surjective (y i)
  choose r hr using hy
  refine ⟨QuotientAddGroup.mk (fun i => r i 0), ?_⟩
  funext i
  rw [diagHom_mk]
  have h : (fun _ : Fin 1 => r i 0) = r i := by
    funext j
    have hj : j = 0 := Subsingleton.elim j 0
    rw [hj]
  rw [h, hr i]

/-- The additive equivalence `A_{diag w} ≃+ ∏ i, A_{⟨w_i⟩}`. -/
noncomputable def diagEquiv {n : ℕ} (w : Fin n → ℤ) (heven : ∀ i, Even (w i)) (hne : ∀ i, w i ≠ 0) :
    discGroup (EvenGram.diag w heven hne) ≃+
      (∀ i : Fin n, discGroup (rankOne (w i) (heven i) (hne i))) :=
  AddEquiv.ofBijective (diagHom w heven hne) ⟨diagHom_injective w heven hne, diagHom_surjective w heven hne⟩

/-- **Diagonal decomposition of the discriminant form.** -/
theorem isometric_disc_diag {n : ℕ} (w : Fin n → ℤ) (heven : ∀ i, Even (w i)) (hne : ∀ i, w i ≠ 0) :
    Isometric (discForm (EvenGram.diag w heven hne))
      (finOrth (fun i : Fin n => discForm (rankOne (w i) (heven i) (hne i)))) := by
  refine ⟨diagEquiv w heven hne, ?_⟩
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ v =>
    have happ : diagEquiv w heven hne (QuotientAddGroup.mk v) =
        fun i => QuotientAddGroup.mk (s := discRel (rankOne (w i) (heven i) (hne i)))
          (fun _ : Fin 1 => v i) := by
      change diagHom w heven hne (QuotientAddGroup.mk v) = _
      funext i
      rw [diagHom_mk]
    rw [happ]
    simp only [finOrth, discForm_apply, rankOne_qform, diag_qform]
    have hsum : ∀ (s : Finset (Fin n)) (f : Fin n → ℚ),
        (∑ i ∈ s, (((f i : ℚ) : ℝ) : QZ)) = (((∑ i ∈ s, f i : ℚ) : ℝ) : QZ) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ih, Finset.sum_insert ha]
        have := ratQZ_add (f a) (∑ i ∈ s, f i)
        simpa [ratQZ] using this
    exact hsum Finset.univ _

end PaperA

namespace PaperA

/-! ### Milgram for the rank-one lattices `⟨2^r⟩` and for diagonals with entries `±2^r` -/

lemma gramPow2_G_diagonal (r : ℕ) (hr : 1 ≤ r) :
    (gramPow2 r hr).G = Matrix.diagonal (fun _ : Fin 1 => (2 : ℤ) ^ r) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [gramPow2, Matrix.diagonal_apply]

lemma gramPow2_signatureMod8 (r : ℕ) (hr : 1 ≤ r) :
    (gramPow2 r hr).signatureMod8 = 1 := by
  rw [EvenGram.signatureMod8, EvenGram.signature_def, gramPow2_G_diagonal, realSignature_diagonal]
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ r := pow_pos (by norm_num) r
  have hpos : {x : Fin 1 | (0 : ℤ) < (2 : ℤ) ^ r}.ncard = 1 := by
    have h : {x : Fin 1 | (0 : ℤ) < (2 : ℤ) ^ r} = Set.univ := by
      ext x
      simp [h2pos]
    rw [h]
    simp
  have hneg : {x : Fin 1 | (2 : ℤ) ^ r < 0}.ncard = 0 := by
    have h : {x : Fin 1 | (2 : ℤ) ^ r < 0} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      omega
    rw [h]
    simp
  rw [hpos, hneg]
  norm_num

theorem hasPhase_discForm_gramPow2 (r : ℕ) (hr : 1 ≤ r) :
    HasPhase (discForm (gramPow2 r hr)) 1 := by
  have h := hasPhase_C_block r hr 1 (by decide)
  have heps : eps2 1 = 0 := by decide
  rw [heps] at h
  have h' : ((1 + 4 * (r : ℤ) * ((0 : ℕ) : ℤ) : ℤ) : ZMod 8) = 1 := by norm_num
  rw [h'] at h
  obtain ⟨e, he⟩ := isometric_disc_gramPow2_C_block_ONE r hr
  exact hasPhase_congr e.symm (fun y => by
    have h2 := he (e.symm y)
    simpa using h2.symm) h

/-- **Milgram for the rank-one lattice `⟨2^r⟩`** (`r ≥ 1`). -/
theorem milgram_gramPow2 (r : ℕ) (hr : 1 ≤ r) :
    HasPhase (discForm (gramPow2 r hr)) (gramPow2 r hr).signatureMod8 := by
  rw [gramPow2_signatureMod8 r hr]
  exact hasPhase_discForm_gramPow2 r hr

/-- The rank-one lattice `⟨w⟩` with `w = ±2^r` has phase `±1 = sgn(w)`. -/
theorem hasPhase_rankOne_two_pow {w : ℤ} (heven : Even w) (hne : w ≠ 0)
    (hw : ∃ r : ℕ, 1 ≤ r ∧ (w = (2 : ℤ) ^ r ∨ w = -((2 : ℤ) ^ r))) :
    HasPhase (discForm (rankOne w heven hne)) (if 0 < w then (1 : ZMod 8) else -1) := by
  obtain ⟨r, hr, h | h⟩ := hw
  · subst h
    rw [if_pos (pow_pos (by norm_num : (0:ℤ) < 2) r)]
    have heq : rankOne ((2 : ℤ) ^ r) heven hne = gramPow2 r hr := rfl
    rw [heq]
    exact hasPhase_discForm_gramPow2 r hr
  · subst h
    rw [if_neg (by have h := pow_pos (by norm_num : (0:ℤ) < 2) r; omega)]
    have heq : rankOne (-((2 : ℤ) ^ r)) heven hne = (gramPow2 r hr).neg := rfl
    rw [heq]
    obtain ⟨e, he⟩ := isometric_disc_neg (gramPow2 r hr)
    exact hasPhase_congr e.symm (fun y => by
      have h2 := he (e.symm y)
      simpa using h2.symm) (hasPhase_neg (hasPhase_discForm_gramPow2 r hr))

/-- **Milgram for diagonal even lattices with entries `±2^r`.** -/
theorem milgram_diag_two_pow {n : ℕ} (w : Fin n → ℤ) (heven : ∀ i, Even (w i)) (hne : ∀ i, w i ≠ 0)
    (hw : ∀ i, ∃ r : ℕ, 1 ≤ r ∧ (w i = (2 : ℤ) ^ r ∨ w i = -((2 : ℤ) ^ r))) :
    HasPhase (discForm (EvenGram.diag w heven hne)) (EvenGram.diag w heven hne).signatureMod8 := by
  have hri : ∀ i : Fin n, HasPhase (discForm (rankOne (w i) (heven i) (hne i)))
      (if 0 < w i then (1 : ZMod 8) else -1) := fun i => hasPhase_rankOne_two_pow (heven i) (hne i) (hw i)
  have hfin := hasPhase_finOrth_phase (f := fun i : Fin n => discForm (rankOne (w i) (heven i) (hne i))) hri
  obtain ⟨e, he⟩ := isometric_disc_diag w heven hne
  have hphase : HasPhase (discForm (EvenGram.diag w heven hne))
      (∑ i : Fin n, if 0 < w i then (1 : ZMod 8) else -1) :=
    hasPhase_congr e.symm (fun y => by
      have h2 := he (e.symm y)
      simpa using h2.symm) hfin
  have hsig : (EvenGram.diag w heven hne).signatureMod8
      = ∑ i : Fin n, if 0 < w i then (1 : ZMod 8) else -1 := by
    rw [EvenGram.signatureMod8, EvenGram.signature_def, EvenGram.diag_G, realSignature_diagonal]
    push_cast
    have hpos : (({i : Fin n | 0 < w i}.ncard : ℕ) : ZMod 8)
        = ∑ i : Fin n, if 0 < w i then (1 : ZMod 8) else 0 := by
      have hcard : {i : Fin n | 0 < w i}.ncard =
          (Finset.univ.filter (fun i : Fin n => 0 < w i)).card := by
        rw [Set.ncard_eq_toFinset_card]
        congr 1
        ext x
        simp
      rw [hcard, Finset.card_eq_sum_ones, Finset.sum_filter]
      simp
    have hneg : (({i : Fin n | w i < 0}.ncard : ℕ) : ZMod 8)
        = ∑ i : Fin n, if w i < 0 then (1 : ZMod 8) else 0 := by
      have hcard : {i : Fin n | w i < 0}.ncard =
          (Finset.univ.filter (fun i : Fin n => w i < 0)).card := by
        rw [Set.ncard_eq_toFinset_card]
        congr 1
        ext x
        simp
      rw [hcard, Finset.card_eq_sum_ones, Finset.sum_filter]
      simp
    rw [hpos, hneg, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases lt_trichotomy (w i) 0 with h | h | h
    · have h1 : ¬ (0 < w i) := by omega
      simp [h, h1]
    · exact absurd h (hne i)
    · have h2 : ¬ (w i < 0) := by omega
      simp [h, h2]
  rw [hsig]
  exact hphase

end PaperA

namespace PaperA

#print axioms PaperA.rankOne
#print axioms PaperA.isometric_disc_diag
#print axioms PaperA.diagEquiv
#print axioms PaperA.milgram_gramPow2
#print axioms PaperA.hasPhase_discForm_gramPow2
#print axioms PaperA.hasPhase_rankOne_two_pow
#print axioms PaperA.milgram_diag_two_pow

end PaperA

/-
  Paper A, §9, Theorem `thm:q5lat` ("Lattice translation"), formalised slice.
-/

open scoped Classical
open Matrix

namespace PaperA

/-- Milgram's congruence for all even lattices: `σ(L) ≡ c(A_L, q_L) (mod 8)`. -/
def MilgramAll : Prop :=
  ∀ (n : ℕ) (D : EvenGram n), HasPhase (discForm D) D.signatureMod8

/-- The phase is invariant under isometries of discriminant forms. -/
lemma hasPhase_discForm_of_isometric {n : ℕ} (D : EvenGram n)
    {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hiso : Isometric (discForm D) q) {c : ZMod 8} (hc : HasPhase q c) :
    HasPhase (discForm D) c := by
  obtain ⟨e, he⟩ := hiso
  refine hasPhase_congr e.symm (fun x => ?_) hc
  have h := he (e.symm x)
  rw [e.apply_symm_apply] at h
  exact h.symm

/-- A lattice isometry `D → E` between even Gram matrices of the same rank: integral
matrices `P, Q` inverse to each other with `Pᵀ E.G P = D.G`. -/
structure LatticeIso {n : ℕ} (D E : EvenGram n) where
  P : Matrix (Fin n) (Fin n) ℤ
  Q : Matrix (Fin n) (Fin n) ℤ
  PQ : P * Q = 1
  QP : Q * P = 1
  form : Pᵀ * E.G * P = D.G

namespace LatticeIso

variable {n : ℕ} {D E F : EvenGram n}

lemma det_ne_zero (h : LatticeIso D E) : h.P.det ≠ 0 := by
  intro hd
  have h1 : h.P.det * h.Q.det = 1 := by
    rw [← Matrix.det_mul, h.PQ, Matrix.det_one]
  rw [hd, zero_mul] at h1
  exact zero_ne_one h1

def refl (D : EvenGram n) : LatticeIso D D :=
  ⟨1, 1, by simp, by simp, by simp⟩

def symm (h : LatticeIso D E) : LatticeIso E D := by
  refine ⟨h.Q, h.P, h.QP, h.PQ, ?_⟩
  calc h.Qᵀ * D.G * h.Q = h.Qᵀ * (h.Pᵀ * E.G * h.P) * h.Q := by rw [h.form]
    _ = (h.P * h.Q)ᵀ * E.G * (h.P * h.Q) := by
          rw [Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
    _ = E.G := by rw [h.PQ]; simp

def trans (h : LatticeIso D E) (k : LatticeIso E F) : LatticeIso D F := by
  refine ⟨k.P * h.P, h.Q * k.Q, ?_, ?_, ?_⟩
  · calc (k.P * h.P) * (h.Q * k.Q) = k.P * (h.P * h.Q) * k.Q := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h.PQ]; simp [k.PQ]
  · calc (h.Q * k.Q) * (k.P * h.P) = h.Q * (k.Q * k.P) * h.P := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [k.QP]; simp [h.QP]
  · calc (k.P * h.P)ᵀ * F.G * (k.P * h.P)
        = h.Pᵀ * (k.Pᵀ * F.G * k.P) * h.P := by
          rw [Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = h.Pᵀ * E.G * h.P := by rw [k.form]
      _ = D.G := h.form

/-- Congruence invariance of the inertia indices. -/
lemma sigPos_eq (h : LatticeIso D E) : D.sigPos = E.sigPos := by
  have h1 := E.sigPos_congruence h.P h.det_ne_zero
  rw [h.form] at h1
  exact h1

lemma sigNeg_eq (h : LatticeIso D E) : D.sigNeg = E.sigNeg := by
  have h1 := E.sigNeg_congruence h.P h.det_ne_zero
  rw [h.form] at h1
  exact h1

/-- The additive map `v ↦ Qᵀ v` on `ℤⁿ`. -/
def vecHom (h : LatticeIso D E) : (Fin n → ℤ) →+ (Fin n → ℤ) where
  toFun := fun v => h.Qᵀ *ᵥ v
  map_zero' := by simp
  map_add' := by intro v w; simp [Matrix.mulVec_add]

lemma Qtranspose_mul_G (h : LatticeIso D E) : h.Qᵀ * D.G = E.G * h.P := by
  calc h.Qᵀ * D.G = h.Qᵀ * (h.Pᵀ * E.G * h.P) := by rw [h.form]
    _ = (h.P * h.Q)ᵀ * E.G * h.P := by
          rw [Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
    _ = E.G * h.P := by rw [h.PQ]; simp

lemma vecHom_mem_discRel (h : LatticeIso D E) {v : Fin n → ℤ} (hv : v ∈ discRel D) :
    h.vecHom v ∈ discRel E := by
  obtain ⟨u, hu⟩ := (mem_discRel_iff D v).mp hv
  rw [mem_discRel_iff]
  refine ⟨h.P *ᵥ u, ?_⟩
  change E.G *ᵥ (h.P *ᵥ u) = h.Qᵀ *ᵥ v
  rw [← hu]
  simp only [Matrix.mulVec_mulVec]
  rw [h.Qtranspose_mul_G]

/-- The inclusion of `discRel D` into the preimage of `discRel E` under `Qᵀ`. -/
lemma vecHom_le_comap (h : LatticeIso D E) :
    discRel D ≤ AddSubgroup.comap h.vecHom (discRel E) :=
  fun v hv => h.vecHom_mem_discRel hv

/-- The discriminant-form homomorphism induced by a lattice isometry. -/
noncomputable def discMapHom (h : LatticeIso D E) : discGroup D →+ discGroup E :=
  QuotientAddGroup.map (discRel D) (discRel E) h.vecHom h.vecHom_le_comap

lemma discMapHom_mk (h : LatticeIso D E) (v : Fin n → ℤ) :
    h.discMapHom (QuotientAddGroup.mk v) = QuotientAddGroup.mk (h.Qᵀ *ᵥ v) := by
  simp only [discMapHom]
  rw [QuotientAddGroup.map_mk]
  rfl

lemma symm_discMapHom_mk (h : LatticeIso D E) (v : Fin n → ℤ) :
    h.symm.discMapHom (QuotientAddGroup.mk v) = QuotientAddGroup.mk (h.Pᵀ *ᵥ v) :=
  h.symm.discMapHom_mk v

/-- The discriminant-form equivalence induced by a lattice isometry. -/
noncomputable def discMapEquiv (h : LatticeIso D E) : discGroup D ≃+ discGroup E where
  toFun := h.discMapHom
  invFun := h.symm.discMapHom
  left_inv := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H v =>
      rw [h.discMapHom_mk, h.symm_discMapHom_mk]
      exact congrArg QuotientAddGroup.mk (by
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, h.QP, Matrix.transpose_one,
          Matrix.one_mulVec])
  right_inv := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H v =>
      rw [h.symm_discMapHom_mk, h.discMapHom_mk]
      exact congrArg QuotientAddGroup.mk (by
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, h.PQ, Matrix.transpose_one,
          Matrix.one_mulVec])
  map_add' := fun x y => map_add h.discMapHom x y

/-- `P` and `Q` viewed over `ℚ`. -/
noncomputable def Pq (h : LatticeIso D E) : Matrix (Fin n) (Fin n) ℚ :=
  h.P.map (Int.castRingHom ℚ)
noncomputable def Qq (h : LatticeIso D E) : Matrix (Fin n) (Fin n) ℚ :=
  h.Q.map (Int.castRingHom ℚ)

lemma Pq_mul_Qq (h : LatticeIso D E) : h.Pq * h.Qq = 1 := by
  have h1 := Matrix.map_mul (L := h.P) (M := h.Q) (f := Int.castRingHom ℚ)
  rw [h.PQ, Matrix.map_one (⇑(Int.castRingHom ℚ)) (by simp) (by simp)] at h1
  simpa [Pq, Qq] using h1.symm

lemma Qq_mul_Pq (h : LatticeIso D E) : h.Qq * h.Pq = 1 := by
  have h1 := Matrix.map_mul (L := h.Q) (M := h.P) (f := Int.castRingHom ℚ)
  rw [h.QP, Matrix.map_one (⇑(Int.castRingHom ℚ)) (by simp) (by simp)] at h1
  simpa [Pq, Qq] using h1.symm

lemma formQ (h : LatticeIso D E) : h.Pqᵀ * E.Gq * h.Pq = D.Gq := by
  have h1 : (h.Pᵀ * E.G * h.P).map (Int.castRingHom ℚ) = h.Pqᵀ * E.Gq * h.Pq := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
    rfl
  rw [h.form] at h1
  exact h1.symm

lemma Ginv_eq (h : LatticeIso D E) : D.Ginv = h.Qq * E.Ginv * h.Qqᵀ := by
  have hmul : D.Gq * (h.Qq * E.Ginv * h.Qqᵀ) = 1 := by
    rw [← h.formQ]
    calc (h.Pqᵀ * E.Gq * h.Pq) * (h.Qq * E.Ginv * h.Qqᵀ)
        = h.Pqᵀ * E.Gq * (h.Pq * h.Qq) * E.Ginv * h.Qqᵀ := by
            simp only [Matrix.mul_assoc]
      _ = h.Pqᵀ * E.Gq * E.Ginv * h.Qqᵀ := by rw [h.Pq_mul_Qq]; simp
      _ = h.Pqᵀ * (E.Gq * E.Ginv) * h.Qqᵀ := by simp only [Matrix.mul_assoc]
      _ = h.Pqᵀ * 1 * h.Qqᵀ := by rw [E.Gq_mul_Ginv]
      _ = h.Pqᵀ * h.Qqᵀ := by simp
      _ = (h.Qq * h.Pq)ᵀ := by rw [Matrix.transpose_mul]
      _ = 1 := by rw [h.Qq_mul_Pq]; simp
  exact Matrix.inv_eq_right_inv hmul

lemma zq_mulVec_transpose (h : LatticeIso D E) (v : Fin n → ℤ) :
    zq (h.Qᵀ *ᵥ v) = h.Qqᵀ *ᵥ zq v := by
  ext i
  have hQ : ∀ j, h.Qq j i = (h.Q j i : ℚ) := fun j => rfl
  simp only [zq_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, hQ]
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Int.cast_mul]

lemma dotProduct_conj (h : LatticeIso D E) (u : Fin n → ℚ) :
    dotProduct (h.Qqᵀ *ᵥ u) (E.Ginv *ᵥ (h.Qqᵀ *ᵥ u))
      = dotProduct u (D.Ginv *ᵥ u) := by
  rw [h.Ginv_eq]
  rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

lemma qform_map (h : LatticeIso D E) (v : Fin n → ℤ) :
    E.qform (h.Qᵀ *ᵥ v) = D.qform v := by
  have hzq := h.zq_mulVec_transpose v
  simp only [EvenGram.qform, EvenGram.bform, hzq, h.dotProduct_conj (zq v)]

theorem discMapEquiv_qform (h : LatticeIso D E) (x : discGroup D) :
    discForm E (h.discMapEquiv x) = discForm D x := by
  induction x using QuotientAddGroup.induction_on with
  | H v =>
    have hmk : h.discMapEquiv (QuotientAddGroup.mk v) = QuotientAddGroup.mk (h.Qᵀ *ᵥ v) :=
      h.discMapHom_mk v
    rw [hmk, discForm_mk, discForm_mk]
    simp only [discFormQ]
    rw [h.qform_map v]

/-- A lattice isometry of even Gram matrices induces an isometry of discriminant forms. -/
theorem isometric_disc_of_latticeIso (h : LatticeIso D E) :
    Isometric (discForm D) (discForm E) :=
  ⟨h.discMapEquiv, h.discMapEquiv_qform⟩

end LatticeIso

/-! ## Theorem q5lat: signature balance, Milgram congruence, Nikulin lifting -/

/-- An anti-isometry `L → -L` forces balanced signature `p = q`. -/
theorem sigPos_eq_sigNeg_of_latticeIso_neg {n : ℕ} {D : EvenGram n}
    (h : LatticeIso D D.neg) : D.sigPos = D.sigNeg := by
  have h1 := h.sigPos_eq
  rwa [EvenGram.sigPos_neg] at h1

/-- Balanced signature gives `signature ≡ 0 (mod 8)`. -/
lemma signatureMod8_eq_zero_of_balanced {n : ℕ} {D : EvenGram n}
    (hbal : D.sigPos = D.sigNeg) : D.signatureMod8 = 0 := by
  have hsig : D.signature = 0 := by
    simp only [EvenGram.signature, realSignature]
    change ((D.sigPos : ℤ) - (D.sigNeg : ℤ)) = 0
    rw [hbal]
    ring
  rw [EvenGram.signatureMod8, hsig]
  simp

/-- Balanced signature forces `c(A) = 0`, given Milgram's congruence. -/
theorem hasPhase_zero_of_latticeIso_neg {n : ℕ} {D : EvenGram n}
    (h : LatticeIso D D.neg)
    (hm : HasPhase (discForm D) D.signatureMod8) : HasPhase (discForm D) 0 := by
  have hbal := sigPos_eq_sigNeg_of_latticeIso_neg h
  have hmod := signatureMod8_eq_zero_of_balanced hbal
  rw [← hmod]
  exact hm

/-- If `c(A) = 4`, no even lattice with discriminant form `A` admits an anti-isometry
(`L ≇ -L`). -/
theorem not_latticeIso_neg_of_hasPhase_four {n : ℕ} (D : EvenGram n)
    (h4 : HasPhase (discForm D) 4)
    (hm : HasPhase (discForm D) D.signatureMod8) : ¬ Nonempty (LatticeIso D D.neg) := by
  rintro ⟨h⟩
  have h0 := hasPhase_zero_of_latticeIso_neg h hm
  have huniq := hasPhase_unique (discForm_isFiniteMetricGroup D) h4 h0
  exact absurd huniq (by decide)

/-- **Theorem q5lat, clause (2)**: if `(A,q)` has phase `4`, no even lattice realising
`(A,q)` admits an anti-isometry. -/
theorem q5lat_no_lift_of_phase_four (hmil : MilgramAll) {n : ℕ} (D : EvenGram n)
    {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hreal : Isometric (discForm D) q) (h4 : HasPhase q 4) :
    ¬ Nonempty (LatticeIso D D.neg) :=
  not_latticeIso_neg_of_hasPhase_four D (hasPhase_discForm_of_isometric D hreal h4) (hmil n D)

/-- Nikulin uniqueness in the indefinite stable range: two even lattices of the same
rank, signature and discriminant form (in the stable range `p, q ≥ 2`) are isometric. -/
def NikulinUnique : Prop :=
  ∀ {n : ℕ} (D E : EvenGram n), 2 ≤ D.sigPos → 2 ≤ D.sigNeg →
    2 ≤ E.sigPos → 2 ≤ E.sigNeg → D.sigPos = E.sigPos → D.sigNeg = E.sigNeg →
    Isometric (discForm D) (discForm E) → Nonempty (LatticeIso D E)

/-- Nikulin surjectivity: every isometry of the discriminant form of `D` is induced by a
lattice automorphism of `D`. -/
def NikulinSurj : Prop :=
  ∀ {n : ℕ} (D : EvenGram n), 2 ≤ D.sigPos → 2 ≤ D.sigNeg →
    ∀ e : discGroup D ≃+ discGroup D,
      (∀ x, discForm D (e x) = discForm D x) →
      ∃ h : LatticeIso D D, h.discMapEquiv = e

/-- **Theorem q5lat, clause (1)**: in the indefinite stable range an anti-isometry of
`A = disc(L)` lifts to an isometry `L → -L` iff `sig(L)` is balanced. -/
theorem q5lat_lift_iff {n : ℕ} (D : EvenGram n) (hN : NikulinUnique)
    (hp : 2 ≤ D.sigPos) (hq : 2 ≤ D.sigNeg) (hbal : D.sigPos = D.sigNeg) :
    Nonempty (LatticeIso D D.neg) ↔ Isometric (discForm D) (fun x => - discForm D x) := by
  constructor
  · rintro ⟨h⟩
    exact Isometric.trans (LatticeIso.isometric_disc_of_latticeIso h) (isometric_disc_neg D)
  · intro hreal
    apply hN D D.neg
    · exact hp
    · exact hq
    · rw [EvenGram.sigPos_neg]; exact hq
    · rw [EvenGram.sigNeg_neg]; exact hp
    · rw [EvenGram.sigPos_neg]; exact hbal
    · rw [EvenGram.sigNeg_neg]; exact hbal.symm
    · exact Isometric.trans hreal (Isometric.symm (isometric_disc_neg D))

/-- **Theorem q5lat, clause (3)**: under Nikulin uniqueness, a non-degenerate splitting
`A_L ≅ B ⊕ C` lifts in high rank to an orthogonal lattice splitting `L ≅ L_B ⊕ L_C`. -/
theorem q5lat_splitting {m n : ℕ} (D : EvenGram m) (E : EvenGram n) (L : EvenGram (m + n))
    (hN : NikulinUnique)
    (hp : 2 ≤ L.sigPos) (hq : 2 ≤ L.sigNeg)
    (hp2 : 2 ≤ (D.orth E).sigPos) (hq2 : 2 ≤ (D.orth E).sigNeg)
    (hsigp : L.sigPos = D.sigPos + E.sigPos) (hsigq : L.sigNeg = D.sigNeg + E.sigNeg)
    (h : Isometric (discForm L) (orth (discForm D) (discForm E))) :
    Nonempty (LatticeIso L (D.orth E)) := by
  apply hN L (D.orth E) hp hq hp2 hq2
  · rw [hsigp, EvenGram.sigPos_orth]
  · rw [hsigq, EvenGram.sigNeg_orth]
  · exact Isometric.trans h (Isometric.symm (isometric_disc_orth D E))

/-- **Theorem q5lat, summand clause**: lifting an anti-isometry to a summand requires
balanced signature and (under Milgram) phase `0`. -/
theorem q5lat_summand_anti {n : ℕ} {D : EvenGram n} (h : LatticeIso D D.neg)
    (hm : HasPhase (discForm D) D.signatureMod8) :
    D.sigPos = D.sigNeg ∧ HasPhase (discForm D) 0 :=
  ⟨sigPos_eq_sigNeg_of_latticeIso_neg h, hasPhase_zero_of_latticeIso_neg h hm⟩

/-! ## Overlattices: evenness and isotropic condensation -/

/-- An overlattice `π⁻¹(B)` is even iff the corresponding subgroup `B ≤ A_D` is
isotropic. -/
theorem overlatSub_even_iff_isotropic {n : ℕ} (D : EvenGram n)
    (B : AddSubgroup (discGroup D)) :
    (∀ v : Fin n → ℤ, v ∈ overlatSub D B → ∃ k : ℤ, D.qform v = k) ↔
      IsIsotropic (discForm D) B := by
  constructor
  · intro heven
    have hq : ∀ x ∈ B, discForm D x = 0 := by
      intro x hx
      obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
      have hv : v ∈ overlatSub D B := by simpa using hx
      obtain ⟨k, hk⟩ := heven v hv
      rw [discForm_mk]
      change ratQZ (D.qform v) = 0
      rw [hk]
      exact ratQZ_int k
    refine ⟨hq, ?_⟩
    intro x hx y hy
    have hxy : discForm D (x + y) = 0 := hq (x + y) (B.add_mem hx hy)
    rw [polar, hq x hx, hq y hy, hxy]
    simp
  · intro hK v hv
    exact overlatSub_isEven (D := D) hK hv

/-- If the preimage of `B` is even then `B` is totally polar-isotropic. -/
theorem overlatSub_eq_bot_of_even {n : ℕ} (D : EvenGram n) (B : AddSubgroup (discGroup D))
    (hnd : ∀ x ∈ B, (∀ y ∈ B, polar (discForm D) x y = 0) → x = 0)
    (heven : ∀ v : Fin n → ℤ, v ∈ overlatSub D B → ∃ k : ℤ, D.qform v = k) :
    B = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  apply hnd x hx
  intro y hy
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [polar_discForm_mk]
  have hv' : v ∈ overlatSub D B := by simpa using hx
  have hw' : w ∈ overlatSub D B := by simpa using hy
  have hvB : QuotientAddGroup.mk v ∈ B := by simpa using hv'
  have hwB : QuotientAddGroup.mk w ∈ B := by simpa using hw'
  have hvw' : v + w ∈ overlatSub D B := by
    rw [mem_overlatSub]
    simpa using B.add_mem hvB hwB
  obtain ⟨k1, hk1⟩ := heven v hv'
  obtain ⟨k2, hk2⟩ := heven w hw'
  obtain ⟨k3, hk3⟩ := heven (v + w) hvw'
  have hb : D.bform v w = ((k3 - k1 - k2 : ℤ) : ℚ) := by
    have h1 := D.qform_add v w
    rw [hk3, hk1, hk2] at h1
    push_cast at h1 ⊢
    linarith
  rw [hb]
  change ratQZ ((k3 - k1 - k2 : ℤ) : ℚ) = 0
  exact ratQZ_int (k3 - k1 - k2)

/-- **Theorem q5lat, overlattice clause**: the preimage of a non-zero non-degenerate
subgroup `B` is not even; even overlattices implement isotropic condensation only. -/
theorem overlatSub_not_even_of_nonDegenerate {n : ℕ} (D : EvenGram n)
    (B : AddSubgroup (discGroup D)) (hB : B ≠ ⊥)
    (hnd : ∀ x ∈ B, (∀ y ∈ B, polar (discForm D) x y = 0) → x = 0) :
    ¬ ∀ v : Fin n → ℤ, v ∈ overlatSub D B → ∃ k : ℤ, D.qform v = k := by
  intro heven
  exact hB (overlatSub_eq_bot_of_even D B hnd heven)

end PaperA

/-! ## Axiom audit -/

#print axioms PaperA.LatticeIso.isometric_disc_of_latticeIso
#print axioms PaperA.sigPos_eq_sigNeg_of_latticeIso_neg
#print axioms PaperA.hasPhase_zero_of_latticeIso_neg
#print axioms PaperA.not_latticeIso_neg_of_hasPhase_four
#print axioms PaperA.q5lat_no_lift_of_phase_four
#print axioms PaperA.q5lat_lift_iff
#print axioms PaperA.q5lat_splitting
#print axioms PaperA.q5lat_summand_anti
#print axioms PaperA.overlatSub_even_iff_isotropic
#print axioms PaperA.overlatSub_not_even_of_nonDegenerate
