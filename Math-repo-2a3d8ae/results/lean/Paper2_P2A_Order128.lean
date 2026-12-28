/-
  Paper 2, §2.1–2.2 (batch P2-A): Theorem 2.2 (minimal failure order 128).

  This file contains:

  * the explicit order-128 data of Theorem 2.2, proved (a verbatim copy of
    `results/lean/PaperA_Q5Min.lean`): the blocks
    `B₁ = C₁(1) ⊕ C₂(3)`, `B₂ = C₁(1) ⊕ C₂(7)`, `C = C₁(1) ⊕ C₃(3)`,
    `C' = C₁(3) ⊕ C₃(1)` and the ambient classes
    `A₊ = C₁(1)² ⊕ C₂(1) ⊕ C₃(1)`, `A₋ = C₁(1)² ⊕ C₂(5) ⊕ C₃(1)`;
    reality of `B₁, B₂, A₊, A₋`, chirality of `C, C'`, the isometries
    `B₁ ⊕ C ≅ B₁ ⊕ C' ≅ A₊`, `B₂ ⊕ C ≅ B₂ ⊕ C' ≅ A₋`, the separations
    `B₁ ≇ B₂`, `C ≇ C'`, `A₊ ≇ A₋`, the Gauss phases, and the subgroup
    formulation (`IsFailureSubgroup`, `failureSubgroup_B1_C_Aplus`, ...);

  * `exists_failure_order128`: a failure exists at order 128 with `|B| = 8`;
  * `four_ordered_types_distinct`: the four ordered pairs are pairwise
    non-isometric;
  * `Theorem22_minimal_failure_order128_statement : Prop`: the full statement
    of Theorem 2.2 (minimality, defects, classification and realisation),
    recorded as a proposition; the minimality and the classification clause
    (no failure of order < 128, and every order-128 failure is isometric to
    one of the four types) are not proved here — they depend on the
    Wall–Durfee classification of finite metric 2-groups and on the block
    criterion (BC′), which are not available in Mathlib.
-/
import Mathlib

set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

open scoped Classical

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
abbrev IsFiniteMetricGroup (q : A → QZ) : Prop :=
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

end IsQuadraticForm

end Quadratic

/-! ## Orthogonal sums -/

/-- Orthogonal sum of two quadratic forms on `A × B`. -/
def orth {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (q₁ : A → QZ) (q₂ : B → QZ) : A × B → QZ :=
  fun p => q₁ p.1 + q₂ p.2

section Orth

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

lemma polar_orth (q₁ : A → QZ) (q₂ : B → QZ) (x z : A × B) :
    polar (orth q₁ q₂) x z = polar q₁ x.1 z.1 + polar q₂ x.2 z.2 := by
  simp only [polar, orth, Prod.fst_add, Prod.snd_add]
  abel

lemma isQuadraticForm_orth {q₁ : A → QZ} {q₂ : B → QZ}
    (h₁ : IsQuadraticForm q₁) (h₂ : IsQuadraticForm q₂) :
    IsQuadraticForm (orth q₁ q₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [orth, h₁.map_zero, h₂.map_zero]
  · intro x
    simp [orth, h₁.map_neg, h₂.map_neg]
  · intro x y z
    simp only [polar_orth, Prod.fst_add, Prod.snd_add, h₁.polar_add_left, h₂.polar_add_left]
    abel
  · intro x y z
    simp only [polar_orth, Prod.fst_add, Prod.snd_add, h₁.polar_add_right, h₂.polar_add_right]
    abel

lemma isNonDegenerate_orth {q₁ : A → QZ} {q₂ : B → QZ}
    (h₁ : IsQuadraticForm q₁) (h₂ : IsQuadraticForm q₂)
    (hnd₁ : IsNonDegenerate q₁) (hnd₂ : IsNonDegenerate q₂) :
    IsNonDegenerate (orth q₁ q₂) := by
  intro x hx
  have hx1 : x.1 = 0 := by
    apply hnd₁ x.1
    intro y
    have h := hx (y, 0)
    rw [polar_orth] at h
    simpa [h₂.polar_zero_right] using h
  have hx2 : x.2 = 0 := by
    apply hnd₂ x.2
    intro y
    have h := hx (0, y)
    rw [polar_orth] at h
    simpa [h₁.polar_zero_right] using h
  exact Prod.ext hx1 hx2

end Orth

/-! ## Rational classes in `ℝ/ℤ` -/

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

lemma QZ.neg_div_two_pow (a : ℤ) (K : ℕ) :
    - ((((a : ℝ) / ((2 : ℝ) ^ K)) : QZ)) =
      ((((-a : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : QZ) := by
  have hR : (((-a : ℤ) : ℝ) / ((2 : ℝ) ^ K)) = - ((a : ℝ) / ((2 : ℝ) ^ K)) := by
    push_cast
    ring
  rw [hR]
  exact (AddCircle.coe_neg (p := (1 : ℝ)) (x := ((a : ℝ) / ((2 : ℝ) ^ K)))).symm

lemma QZ.frac3_add (a b c : ℤ) (K : ℕ) :
    ((((a : ℝ) / ((2 : ℝ) ^ K)) : QZ)) +
        (((((b : ℝ) / ((2 : ℝ) ^ K)) : QZ)) + ((((c : ℝ) / ((2 : ℝ) ^ K)) : QZ)))
      = ((((a + b + c : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : QZ) := by
  rw [QZ.coe_div_add2' (K := K) (A := b) (B := c)]
  rw [QZ.coe_div_add2' (K := K) (A := a) (B := b + c)]
  congr 1
  push_cast
  ring

/-! ## Gauss sums and phases -/

section GaussSum

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- The (unnormalised) Gauss sum `G(q) = ∑_{a ∈ A} exp(2πi q(a))`. -/
noncomputable def gaussSum (q : A → QZ) : ℂ :=
  ∑ a : A, cexp (q a)

/-- The normalised Gauss sum `τ(q) = |A|^{-1/2} ∑_{a ∈ A} exp(2πi q(a))`. -/
noncomputable def tau (q : A → QZ) : ℂ :=
  gaussSum q / (Real.sqrt (Fintype.card A) : ℂ)

lemma gaussSum_orth {B : Type*} [AddCommGroup B] [Fintype B]
    (q₁ : A → QZ) (q₂ : B → QZ) :
    gaussSum (orth q₁ q₂) = gaussSum q₁ * gaussSum q₂ := by
  simp only [gaussSum, orth, cexp_add, Fintype.sum_prod_type, Finset.sum_mul_sum]

lemma tau_orth {B : Type*} [AddCommGroup B] [Fintype B]
    (q₁ : A → QZ) (q₂ : B → QZ) :
    tau (orth q₁ q₂) = tau q₁ * tau q₂ := by
  simp only [tau, gaussSum_orth, Fintype.card_prod]
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  push_cast
  field_simp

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

end GaussSum

/-- `ζ₈ = exp(2πi/8)`. -/
noncomputable def zeta8 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 8)

/-- `c` is a Gauss-sum phase of `q` if `τ(q) = ζ₈^c`. -/
def HasPhase {A : Type*} [AddCommGroup A] [Fintype A] (q : A → QZ) (c : ZMod 8) : Prop :=
  tau q = zeta8 ^ c.val

/-! ## Isometries, anti-isometries and Lagrangians -/

/-- Two forms are isometric if an additive equivalence identifies them. -/
def Isometric {A B : Type*} [AddCommGroup A] [AddCommGroup B] (q : A → QZ) (q' : B → QZ) : Prop :=
  ∃ e : A ≃+ B, ∀ x, q' (e x) = q x

/-- An anti-isometry of a quadratic form: an additive automorphism negating `q`. -/
def IsAntiIsometry {A : Type*} [AddCommGroup A] (q : A → QZ) (e : A ≃+ A) : Prop :=
  ∀ x, q (e x) = - q x

/-- A Lagrangian subgroup: totally isotropic and maximal. -/
def IsLagrangian {A : Type*} [AddCommGroup A] (q : A → QZ) (L : AddSubgroup A) : Prop :=
  (∀ x ∈ L, q x = 0) ∧ (∀ x ∈ L, ∀ y ∈ L, polar q x y = 0) ∧
    (∀ x : A, (∀ y ∈ L, polar q x y = 0) → x ∈ L)

/-! ## The `C_r(t)` blocks -/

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
    IsFiniteMetricGroup (Cform r t) :=
  ⟨isQuadraticForm_C_block r hr t, isNonDegenerate_C_block r t hr ht⟩


/-! ## The three forms of Theorem `thm:q5witt` -/

/-- `B₂ = C₁(1) ⊕ C₂(7)` on `ℤ/2 × ℤ/4`. -/
noncomputable abbrev B2Ty := ZMod 2 × ZMod 4
/-- `C = C₁(1) ⊕ C₃(3)` and its relatives on `ℤ/2 × ℤ/8`. -/
noncomputable abbrev CTy := ZMod 2 × ZMod 8
/-- The ambient group `B₂ × C` (source coordinates). -/
noncomputable abbrev AmbTy := B2Ty × CTy

noncomputable def qB2 : B2Ty → QZ := orth (Cform 1 1) (Cform 2 7)
noncomputable def qC : CTy → QZ := orth (Cform 1 1) (Cform 3 3)
noncomputable def qC' : CTy → QZ := orth (Cform 1 3) (Cform 3 1)

noncomputable def qAmbSrc : AmbTy → QZ := orth qB2 qC
noncomputable def qAmbTgt : AmbTy → QZ := orth qB2 qC'

lemma Cform1_eq_denom8 (t : ℤ) (x : ZMod 2) :
    Cform 1 t x = ((((2 * t * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / 8 : ℝ) : QZ) := by
  rw [Cform, QZ.coe_eq_iff]
  refine ⟨0, ?_⟩
  push_cast
  norm_num
  ring

lemma Cform1_eq_denom16 (t : ℤ) (x : ZMod 2) :
    Cform 1 t x = ((((4 * t * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / 16 : ℝ) : QZ) := by
  rw [Cform, QZ.coe_eq_iff]
  refine ⟨0, ?_⟩
  push_cast
  norm_num
  ring

lemma Cform2_eq_denom8 (t : ℤ) (x : ZMod 4) :
    Cform 2 t x = ((((t * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / 8 : ℝ) : QZ) := by
  rw [Cform]
  norm_num

lemma Cform3_eq_denom16 (t : ℤ) (x : ZMod 8) :
    Cform 3 t x = ((((t * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / 16 : ℝ) : QZ) := by
  rw [Cform]
  norm_num

lemma qB2_formula (x : B2Ty) :
    qB2 x = (((((2 * (x.1.val : ℤ) ^ 2 + 7 * (x.2.val : ℤ) ^ 2 : ℤ) : ℝ) / 8 : ℝ) : QZ)) := by
  simp only [qB2, orth, Cform1_eq_denom8, Cform2_eq_denom8, mul_one]
  rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num]
  rw [← QZ.coe_div_add2' (K := 3) (A := 2 * (x.1.val : ℤ) ^ 2)
    (B := 7 * (x.2.val : ℤ) ^ 2)]

lemma qC_formula (x : CTy) :
    qC x = (((((4 * (x.1.val : ℤ) ^ 2 + 3 * (x.2.val : ℤ) ^ 2 : ℤ) : ℝ) / 16 : ℝ) : QZ)) := by
  simp only [qC, orth, Cform1_eq_denom16, Cform3_eq_denom16, mul_one]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  rw [← QZ.coe_div_add2' (K := 4) (A := 4 * (x.1.val : ℤ) ^ 2)
    (B := 3 * (x.2.val : ℤ) ^ 2)]

lemma qC'_formula (x : CTy) :
    qC' x = (((((12 * (x.1.val : ℤ) ^ 2 + (x.2.val : ℤ) ^ 2 : ℤ) : ℝ) / 16 : ℝ) : QZ)) := by
  simp only [qC', orth, Cform1_eq_denom16, Cform3_eq_denom16, mul_one, one_mul]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  rw [show (4 * 3 : ℤ) = 12 by norm_num]
  rw [← QZ.coe_div_add2' (K := 4) (A := 12 * (x.1.val : ℤ) ^ 2)
    (B := (x.2.val : ℤ) ^ 2)]

lemma isQuadraticForm_qB2 : IsQuadraticForm qB2 :=
  isQuadraticForm_orth (isQuadraticForm_C_block 1 (by norm_num) 1)
    (isQuadraticForm_C_block 2 (by norm_num) 7)

lemma isNonDegenerate_qB2 : IsNonDegenerate qB2 :=
  isNonDegenerate_orth (isQuadraticForm_C_block 1 (by norm_num) 1)
    (isQuadraticForm_C_block 2 (by norm_num) 7)
    (isNonDegenerate_C_block 1 1 (by norm_num) (by decide))
    (isNonDegenerate_C_block 2 7 (by norm_num) (by decide))

lemma isFiniteMetricGroup_qB2 : IsFiniteMetricGroup qB2 :=
  ⟨isQuadraticForm_qB2, isNonDegenerate_qB2⟩

lemma isQuadraticForm_qC : IsQuadraticForm qC :=
  isQuadraticForm_orth (isQuadraticForm_C_block 1 (by norm_num) 1)
    (isQuadraticForm_C_block 3 (by norm_num) 3)

lemma isNonDegenerate_qC : IsNonDegenerate qC :=
  isNonDegenerate_orth (isQuadraticForm_C_block 1 (by norm_num) 1)
    (isQuadraticForm_C_block 3 (by norm_num) 3)
    (isNonDegenerate_C_block 1 1 (by norm_num) (by decide))
    (isNonDegenerate_C_block 3 3 (by norm_num) (by decide))

lemma isFiniteMetricGroup_qC : IsFiniteMetricGroup qC :=
  ⟨isQuadraticForm_qC, isNonDegenerate_qC⟩

lemma isQuadraticForm_qC' : IsQuadraticForm qC' :=
  isQuadraticForm_orth (isQuadraticForm_C_block 1 (by norm_num) 3)
    (isQuadraticForm_C_block 3 (by norm_num) 1)

lemma isNonDegenerate_qC' : IsNonDegenerate qC' :=
  isNonDegenerate_orth (isQuadraticForm_C_block 1 (by norm_num) 3)
    (isQuadraticForm_C_block 3 (by norm_num) 1)
    (isNonDegenerate_C_block 1 3 (by norm_num) (by decide))
    (isNonDegenerate_C_block 3 1 (by norm_num) (by decide))

lemma isFiniteMetricGroup_qC' : IsFiniteMetricGroup qC' :=
  ⟨isQuadraticForm_qC', isNonDegenerate_qC'⟩

/-! ### `B₂` is real -/

def eB2 : B2Ty →+ B2Ty where
  toFun p := (p.1 + (p.2.val : ZMod 2), 2 * (p.1.val : ZMod 4) + p.2)
  map_zero' := by decide
  map_add' := by
    intro p q
    apply Prod.ext
    · dsimp; decide +revert
    · dsimp; decide +revert

noncomputable def eB2Equiv : B2Ty ≃+ B2Ty := AddEquiv.ofBijective eB2 (by decide)

lemma qB2_formula16 (x : B2Ty) :
    qB2 x = (((((2 * (2 * (x.1.val : ℤ) ^ 2 + 7 * (x.2.val : ℤ) ^ 2) : ℤ) : ℝ) / 16 : ℝ) : QZ)) := by
  rw [qB2_formula]
  rw [QZ.coe_eq_iff]
  refine ⟨0, ?_⟩
  push_cast
  ring

theorem B2_real : Isometric qB2 (-qB2) := by
  refine ⟨eB2Equiv, ?_⟩
  intro v
  change - qB2 (eB2Equiv v) = qB2 v
  have he : eB2Equiv v = eB2 v := rfl
  rw [he, qB2_formula (eB2 v), qB2_formula v]
  rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num]
  rw [QZ.neg_div_two_pow]
  rw [QZ.coe_div_two_pow_eq_iff (K := 3)]
  dsimp [eB2]
  decide +revert

/-! ### Value counts and chirality of `C` -/

/-- The fibre-count function `N_q(a) = #{x : q(x) = a/16}`. -/
noncomputable def N_C (a : ℤ) : ℕ :=
  (Finset.univ.filter (fun x : CTy => qC x = ((((a : ℤ) : ℝ) / 16 : ℝ) : QZ))).card

noncomputable def N_C' (a : ℤ) : ℕ :=
  (Finset.univ.filter (fun x : CTy => qC' x = ((((a : ℤ) : ℝ) / 16 : ℝ) : QZ))).card

def numC (x : CTy) : ZMod 16 :=
  ((4 * (x.1.val : ℤ) ^ 2 + 3 * (x.2.val : ℤ) ^ 2 : ℤ) : ZMod 16)

def numC' (x : CTy) : ZMod 16 :=
  ((12 * (x.1.val : ℤ) ^ 2 + (x.2.val : ℤ) ^ 2 : ℤ) : ZMod 16)

lemma qC_eq_iff_num (x : CTy) (a : ℤ) :
    qC x = ((((a : ℤ) : ℝ) / 16 : ℝ) : QZ) ↔ numC x = (a : ZMod 16) := by
  rw [qC_formula]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  rw [QZ.coe_div_two_pow_eq_iff (K := 4)]
  norm_num [numC]

lemma qC'_eq_iff_num (x : CTy) (a : ℤ) :
    qC' x = ((((a : ℤ) : ℝ) / 16 : ℝ) : QZ) ↔ numC' x = (a : ZMod 16) := by
  rw [qC'_formula]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  rw [QZ.coe_div_two_pow_eq_iff (K := 4)]
  norm_num [numC']

lemma N_C_eq (a : ℤ) :
    N_C a = (Finset.univ.filter (fun x : CTy => numC x = (a : ZMod 16))).card := by
  unfold N_C
  congr 1
  apply Finset.filter_congr
  intro x _
  exact qC_eq_iff_num x a

lemma N_C'_eq (a : ℤ) :
    N_C' a = (Finset.univ.filter (fun x : CTy => numC' x = (a : ZMod 16))).card := by
  unfold N_C'
  congr 1
  apply Finset.filter_congr
  intro x _
  exact qC'_eq_iff_num x a

lemma N_C_three : N_C 3 = 2 := by
  rw [N_C_eq]; decide

lemma N_C_thirteen : N_C 13 = 0 := by
  rw [N_C_eq]; decide

lemma N_C'_three : N_C' 3 = 0 := by
  rw [N_C'_eq]; decide

lemma N_C'_thirteen : N_C' 13 = 2 := by
  rw [N_C'_eq]; decide

lemma card_filter_eq_of_isometric {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] {q : A → QZ} {q' : B → QZ} (h : Isometric q q') (a : QZ) :
    (Finset.univ.filter (fun x : A => q x = a)).card =
      (Finset.univ.filter (fun y : B => q' y = a)).card := by
  classical
  obtain ⟨e, he⟩ := h
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, by rw [he x, hx.2]⟩
  · intro x1 x2 _ _ h
    exact e.injective h
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨e.symm y, ?_, by simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h := he (e.symm y)
    simp only [e.apply_symm_apply] at h
    rw [← h]
    exact hy.2

theorem C_chiral : ¬ Isometric qC (-qC) := by
  classical
  intro h
  have hcnt := card_filter_eq_of_isometric h (a := ((((3 : ℤ) : ℝ) / 16 : ℝ) : QZ))
  have hleft : (Finset.univ.filter (fun x : CTy => qC x = ((((3 : ℤ) : ℝ) / 16 : ℝ) : QZ))).card = 2 :=
    N_C_three
  have hright : (Finset.univ.filter (fun y : CTy => (-qC) y = ((((3 : ℤ) : ℝ) / 16 : ℝ) : QZ))).card = 0 := by
    have h13 : - ((((3 : ℤ) : ℝ) / 16 : ℝ) : QZ) = ((((13 : ℤ) : ℝ) / 16 : ℝ) : QZ) := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
      rw [QZ.neg_div_two_pow]
      rw [QZ.coe_eq_iff]
      refine ⟨-1, ?_⟩
      push_cast
      ring
    have hf : (Finset.univ.filter (fun y : CTy => (-qC) y = ((((3 : ℤ) : ℝ) / 16 : ℝ) : QZ)))
        = (Finset.univ.filter (fun y : CTy => qC y = ((((13 : ℤ) : ℝ) / 16 : ℝ) : QZ))) := by
      apply Finset.filter_congr
      intro y _
      simp only [Pi.neg_apply]
      constructor
      · intro hy
        calc qC y = - (- qC y) := by simp
          _ = - ((((3 : ℤ) : ℝ) / 16 : ℝ) : QZ) := by rw [hy]
          _ = ((((13 : ℤ) : ℝ) / 16 : ℝ) : QZ) := h13
      · intro hy
        calc - qC y = - ((((13 : ℤ) : ℝ) / 16 : ℝ) : QZ) := by rw [hy]
          _ = ((((3 : ℤ) : ℝ) / 16 : ℝ) : QZ) := by
            rw [← h13, neg_neg]
    rw [hf]
    exact N_C_thirteen
  rw [hleft, hright] at hcnt
  exact absurd hcnt (by norm_num)

theorem C_not_iso_C' : ¬ Isometric qC qC' := by
  classical
  intro h
  have hcnt := card_filter_eq_of_isometric h (a := ((((3 : ℤ) : ℝ) / 16 : ℝ) : QZ))
  have hleft : (Finset.univ.filter (fun x : CTy => qC x = ((((3 : ℤ) : ℝ) / 16 : ℝ) : QZ))).card = 2 :=
    N_C_three
  have hright : (Finset.univ.filter (fun y : CTy => qC' y = ((((3 : ℤ) : ℝ) / 16 : ℝ) : QZ))).card = 0 :=
    N_C'_three
  rw [hleft, hright] at hcnt
  exact absurd hcnt (by norm_num)

/-! ### `C' ≅ -C` -/

def eC' : CTy →+ CTy where
  toFun p := (p.1 + (p.2.val : ZMod 2), 4 * (p.1.val : ZMod 8) + p.2)
  map_zero' := by decide
  map_add' := by
    intro p q
    apply Prod.ext
    · dsimp; decide +revert
    · dsimp; decide +revert

noncomputable def eC'Equiv : CTy ≃+ CTy := AddEquiv.ofBijective eC' (by decide)

theorem C'_iso_neg_C : Isometric (-qC) qC' := by
  refine ⟨eC'Equiv, ?_⟩
  intro v
  change qC' (eC'Equiv v) = - qC v
  have he : eC'Equiv v = eC' v := rfl
  rw [he, qC'_formula (eC' v), qC_formula v]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  rw [QZ.neg_div_two_pow]
  rw [QZ.coe_div_two_pow_eq_iff (K := 4)]
  dsimp [eC']
  decide +revert

/-! ### The explicit Lagrangian of `C` and the phase `c(C) = 0` -/

lemma polar_qC_formula (x y : CTy) :
    polar qC x y =
      (((((4 * (x.1.val : ℤ) * (y.1.val : ℤ) + 3 * (x.2.val : ℤ) * (y.2.val : ℤ) : ℤ) : ℝ) / 8 : ℝ) : QZ)) := by
  simp only [qC, polar_orth]
  rw [polar_C_block 1 (by norm_num) 1 x.1 y.1, polar_C_block 3 (by norm_num) 3 x.2 y.2]
  have h1 : (((((1 * (x.1.val : ℤ) * (y.1.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ 1)) : QZ))
      = (((((4 * (x.1.val : ℤ) * (y.1.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ 3)) : QZ)) := by
    have hR : (((1 * (x.1.val : ℤ) * (y.1.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ 1))
        = (((4 * (x.1.val : ℤ) * (y.1.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ 3)) := by
      push_cast
      norm_num
      ring
    rw [hR]
  rw [h1, show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← QZ.coe_div_add2' (K := 3)
    (A := 4 * (x.1.val : ℤ) * (y.1.val : ℤ))
    (B := 3 * (x.2.val : ℤ) * (y.2.val : ℤ))]

def lagHomFun (p : CTy) : ZMod 4 :=
  (p.2.val : ZMod 4) - 2 * (p.1.val : ZMod 4)

def lagHom : CTy →+ ZMod 4 where
  toFun := lagHomFun
  map_zero' := by decide
  map_add' := by
    intro p q
    dsimp [lagHomFun]
    decide +revert

/-- The Lagrangian subgroup `L = {(0,0),(0,4),(1,2),(1,6)} ≤ C`. -/
def L : AddSubgroup CTy := lagHom.ker

lemma mem_L_iff (x : CTy) : x ∈ L ↔ lagHom x = 0 :=
  AddMonoidHom.mem_ker

lemma qC_eq_zero_of_mem_L (x : CTy) (hx : x ∈ L) : qC x = 0 := by
  rw [mem_L_iff] at hx
  rw [qC_formula]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  rw [← QZ.coe_div_zero2' (K := 4)]
  rw [QZ.coe_div_two_pow_eq_iff (K := 4)]
  have hchk : ∀ x : CTy, lagHomFun x = 0 →
      (((4 * (x.1.val : ℤ) ^ 2 + 3 * (x.2.val : ℤ) ^ 2 : ℤ) : ZMod (2 ^ 4)) = 0) := by
    decide
  exact hchk x (by simpa [lagHom] using hx)

lemma polar_qC_eq_zero_of_mem_L (x y : CTy) (hx : x ∈ L) (hy : y ∈ L) :
    polar qC x y = 0 := by
  rw [mem_L_iff] at hx hy
  rw [polar_qC_formula]
  rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num]
  rw [← QZ.coe_div_zero2' (K := 3)]
  rw [QZ.coe_div_two_pow_eq_iff (K := 3)]
  have hchk : ∀ x y : CTy, lagHomFun x = 0 → lagHomFun y = 0 →
      (((4 * (x.1.val : ℤ) * (y.1.val : ℤ) + 3 * (x.2.val : ℤ) * (y.2.val : ℤ) : ℤ) : ZMod (2 ^ 3)) = 0) := by
    decide
  exact hchk x y (by simpa [lagHom] using hx) (by simpa [lagHom] using hy)

lemma mem_L_of_polar_eq_zero (x : CTy) (hx : ∀ y ∈ L, polar qC x y = 0) : x ∈ L := by
  rw [mem_L_iff]
  have hchk : ∀ x : CTy, (∀ y : CTy, lagHomFun y = 0 →
      (((4 * (x.1.val : ℤ) * (y.1.val : ℤ) + 3 * (x.2.val : ℤ) * (y.2.val : ℤ) : ℤ) : ZMod (2 ^ 3)) = 0))
      → lagHomFun x = 0 := by
    decide
  apply hchk x
  intro y hy
  have hyL : y ∈ L := by
    rw [mem_L_iff]
    simpa [lagHom] using hy
  have h := hx y hyL
  rw [polar_qC_formula] at h
  rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num] at h
  rw [← QZ.coe_div_zero2' (K := 3)] at h
  exact (QZ.coe_div_two_pow_eq_iff (K := 3)).mp h

theorem isLagrangian_L : IsLagrangian qC L :=
  ⟨qC_eq_zero_of_mem_L, fun x hx y hy => polar_qC_eq_zero_of_mem_L x y hx hy, mem_L_of_polar_eq_zero⟩

lemma L_card : Fintype.card L = 4 := by
  classical
  let s : Finset CTy := {(0, 0), (0, 4), (1, 2), (1, 6)}
  have hs : s.card = 4 := by decide
  have H : ∀ x : CTy, x ∈ s ↔ x ∈ L := by
    intro x
    rw [mem_L_iff]
    change x ∈ s ↔ lagHomFun x = 0
    revert x
    decide
  have hc := Fintype.card_of_subtype (p := fun x : CTy => x ∈ L) s H
  rw [hc, hs]

lemma sum_L_cexp_polar (x : CTy) :
    ∑ l : L, cexp (polar qC x l.1) = if x ∈ L then (Fintype.card L : ℂ) else 0 := by
  classical
  by_cases hx : x ∈ L
  · rw [if_pos hx]
    have h1 : ∀ l : L, cexp (polar qC x l.1) = 1 := by
      intro l
      rw [polar_qC_eq_zero_of_mem_L x l.1 hx l.2, cexp_zero]
    rw [Finset.sum_congr rfl (fun l _ => h1 l)]
    simp [Finset.sum_const, nsmul_eq_mul]
  · rw [if_neg hx]
    let φ : L →+ QZ := {
      toFun := fun l => polar qC x l.1,
      map_zero' := isQuadraticForm_qC.polar_zero_right x,
      map_add' := fun a b => isQuadraticForm_qC.polar_add_right x a.1 b.1 }
    have hφ : φ ≠ 0 := by
      intro h
      apply hx
      apply mem_L_of_polar_eq_zero x
      intro y hy
      have hyL : y ∈ L := hy
      have := DFunLike.congr_fun h ⟨y, hyL⟩
      simpa [φ] using this
    have := sum_cexp_addHom_eq_zero (A := L) hφ
    simpa [φ] using this

lemma qC_quad_add (x l : CTy) (hl : l ∈ L) :
    qC (x + l) = qC x + polar qC x l := by
  have h := isQuadraticForm_qC.quad_add x l
  rw [h, qC_eq_zero_of_mem_L l hl, add_zero]

lemma gaussSum_qC : gaussSum qC = 4 := by
  classical
  have hinner : ∀ x : CTy,
      ∑ l : L, cexp (qC (x + l.1)) = cexp (qC x) * ∑ l : L, cexp (polar qC x l.1) := by
    intro x
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [qC_quad_add x l.1 l.2, cexp_add]
  have hleft : ∑ x : CTy, ∑ l : L, cexp (qC (x + l.1)) =
      (Fintype.card L : ℂ) * gaussSum qC := by
    rw [Finset.sum_comm]
    have hshift : ∀ l : L, ∑ x : CTy, cexp (qC (x + l.1)) = gaussSum qC := by
      intro l
      unfold gaussSum
      exact Equiv.sum_comp (Equiv.addRight l.1) (fun x : CTy => cexp (qC x))
    rw [Finset.sum_congr rfl (fun l _ => hshift l)]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hright : ∑ x : CTy, ∑ l : L, cexp (qC (x + l.1)) = (Fintype.card L : ℂ) ^ 2 := by
    rw [Finset.sum_congr rfl (fun x _ => hinner x)]
    have hterm : ∀ x : CTy,
        cexp (qC x) * ∑ l : L, cexp (polar qC x l.1) =
          if x ∈ L then (Fintype.card L : ℂ) else 0 := by
      intro x
      rw [sum_L_cexp_polar x]
      by_cases hx : x ∈ L
      · rw [if_pos hx, qC_eq_zero_of_mem_L x hx, cexp_zero, one_mul]
      · rw [if_neg hx, mul_zero]
    rw [Finset.sum_congr rfl (fun x _ => hterm x)]
    rw [← Finset.sum_filter]
    have hcard : (Finset.univ.filter (fun x : CTy => x ∈ L)).card = Fintype.card L := by
      rw [← Fintype.card_subtype (p := fun x : CTy => x ∈ L)]
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    ring
  rw [hleft] at hright
  have hcL : (Fintype.card L : ℂ) = 4 := by
    rw [L_card]
    norm_num
  rw [hcL] at hright
  norm_num at hright
  apply mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
  rw [hright]
  norm_num

theorem hasPhase_qC_zero : HasPhase qC 0 := by
  unfold HasPhase tau
  rw [gaussSum_qC]
  have hcard : Fintype.card CTy = 16 := by
    simp [CTy, ZMod.card]
  rw [hcard]
  norm_num

/-! ## The order-128 forms of Theorem `thm:q5min` -/

/-- The flat model `ℤ/2 × ℤ/2 × ℤ/4 × ℤ/8` with coordinates `x₁,x₂,x₃,x₄`. -/
abbrev ATy := ZMod 2 × ZMod 2 × ZMod 4 × ZMod 8

/-- Diagonal form with common denominator `16`: `Σ aᵢ xᵢ² / 16`. -/
noncomputable def flat4 (a1 a2 a3 a4 : ℤ) (x : ATy) : QZ :=
  (((((a1 * (x.1.val : ℤ) ^ 2 + a2 * (x.2.1.val : ℤ) ^ 2 +
      a3 * (x.2.2.1.val : ℤ) ^ 2 + a4 * (x.2.2.2.val : ℤ) ^ 2 : ℤ) : ℝ) / 16 : ℝ) : QZ))

noncomputable def qAp : ATy → QZ := flat4 4 4 2 1
noncomputable def qAm : ATy → QZ := flat4 4 4 10 1
noncomputable def qB1C : ATy → QZ := flat4 4 4 6 3
noncomputable def qB1Cp : ATy → QZ := flat4 4 12 6 1
noncomputable def qB2C : ATy → QZ := flat4 4 4 14 3
noncomputable def qB2Cp : ATy → QZ := flat4 4 12 14 1
noncomputable def qD4R32m : ATy → QZ := flat4 4 12 2 3

/-- `B₁ = C₁(1) ⊕ C₂(3)` on `ℤ/2 × ℤ/4`. -/
noncomputable def qB1 : B2Ty → QZ := orth (Cform 1 1) (Cform 2 3)

lemma qB1_formula (x : B2Ty) :
    qB1 x = (((((4 * (x.1.val : ℤ) ^ 2 + 6 * (x.2.val : ℤ) ^ 2 : ℤ) : ℝ) / 16 : ℝ) : QZ)) := by
  simp only [qB1, orth, Cform1_eq_denom16, Cform2_eq_denom8, mul_one]
  have h2 : ((((3 * (x.2.val : ℤ) ^ 2 : ℤ) : ℝ) / 8 : ℝ) : QZ)
      = (((((6 * (x.2.val : ℤ) ^ 2 : ℤ) : ℝ) / 16 : ℝ) : QZ)) := by
    rw [QZ.coe_eq_iff]
    refine ⟨0, ?_⟩
    push_cast
    ring
  rw [h2]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  rw [← QZ.coe_div_add2' (K := 4) (A := 4 * (x.1.val : ℤ) ^ 2)
    (B := 6 * (x.2.val : ℤ) ^ 2)]

lemma isQuadraticForm_qB1 : IsQuadraticForm qB1 :=
  isQuadraticForm_orth (isQuadraticForm_C_block 1 (by norm_num) 1)
    (isQuadraticForm_C_block 2 (by norm_num) 3)

lemma isNonDegenerate_qB1 : IsNonDegenerate qB1 :=
  isNonDegenerate_orth (isQuadraticForm_C_block 1 (by norm_num) 1)
    (isQuadraticForm_C_block 2 (by norm_num) 3)
    (isNonDegenerate_C_block 1 1 (by norm_num) (by decide))
    (isNonDegenerate_C_block 2 3 (by norm_num) (by decide))

lemma isFiniteMetricGroup_qB1 : IsFiniteMetricGroup qB1 :=
  ⟨isQuadraticForm_qB1, isNonDegenerate_qB1⟩

/-- The anti-isometry of `B₁`, in coordinates `(x₁,x₂) ↦ (x₁+x₂, 2x₁+x₂)`. -/
def eB1 : B2Ty →+ B2Ty where
  toFun p := (p.1 + (p.2.val : ZMod 2), ((2 * (p.1.val : ℤ) + (p.2.val : ℤ) : ℤ) : ZMod 4))
  map_zero' := by decide
  map_add' := by
    intro p q
    apply Prod.ext
    · dsimp; decide +revert
    · dsimp; decide +revert

noncomputable def eB1Equiv : B2Ty ≃+ B2Ty := AddEquiv.ofBijective eB1 (by decide)

theorem B1_real : Isometric qB1 (-qB1) := by
  refine ⟨eB1Equiv, ?_⟩
  intro v
  change - qB1 (eB1Equiv v) = qB1 v
  have he : eB1Equiv v = eB1 v := rfl
  rw [he, qB1_formula (eB1 v), qB1_formula v]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  rw [QZ.neg_div_two_pow]
  rw [QZ.coe_div_two_pow_eq_iff (K := 4)]
  dsimp [eB1]
  decide +revert

/-! ## Gauss-sum phase calculus and small block evaluations -/

lemma gaussSum_neg {A : Type*} [AddCommGroup A] [Fintype A] (q : A → QZ) :
    gaussSum (-q) = star (gaussSum q) := by
  simp only [gaussSum, Pi.neg_apply]
  rw [star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cexp_neg]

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

lemma hasPhase_unique {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hq : IsFiniteMetricGroup q) {c c' : ZMod 8}
    (h : HasPhase q c) (h' : HasPhase q c') : c = c' := by
  have heq : zeta8 ^ c.val = zeta8 ^ c'.val := by
    rw [← h, ← h']
  have hv := zeta8_pow_inj (ZMod.val_lt c) (ZMod.val_lt c') heq
  exact ZMod.val_injective 8 hv

lemma hasPhase_orth {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    {q₁ : A → QZ} {q₂ : B → QZ} {c₁ c₂ : ZMod 8}
    (h₁ : HasPhase q₁ c₁) (h₂ : HasPhase q₂ c₂) :
    HasPhase (orth q₁ q₂) (c₁ + c₂) := by
  rw [HasPhase] at h₁ h₂ ⊢
  rw [tau_orth, h₁, h₂, ← pow_add, ZMod.val_add c₁ c₂]
  exact zeta8_pow_mod (c₁.val + c₂.val)

lemma zeta8_sq : zeta8 ^ 2 = Complex.I := by
  rw [zeta8_pow_eq_exp]
  have h : ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 8) =
      (Real.pi / 2 : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_div_two_mul_I]

lemma zeta8_pow_four : zeta8 ^ 4 = -1 := by
  have h : zeta8 ^ 4 = (zeta8 ^ 2) ^ 2 := by ring
  rw [h, zeta8_sq]
  exact Complex.I_sq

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

lemma tau_neg {A : Type*} [AddCommGroup A] [Fintype A] (q : A → QZ) :
    tau (-q) = star (tau q) := by
  simp only [tau, gaussSum_neg, star_div₀]
  simp

lemma hasPhase_neg {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ} {c : ZMod 8}
    (h : HasPhase q c) : HasPhase (-q) (-c) := by
  rw [HasPhase] at h ⊢
  rw [tau_neg, h]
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

lemma gaussSum_congr {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    (e : A ≃+ B) {q : A → QZ} {q' : B → QZ} (h : ∀ x, q' (e x) = q x) :
    gaussSum q' = gaussSum q := by
  unfold gaussSum
  rw [← Equiv.sum_comp e.toEquiv (fun b => cexp (q' b))]
  exact Finset.sum_congr rfl fun a _ => by
    exact congrArg (fun z => cexp z) (h a)

lemma tau_congr {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    (e : A ≃+ B) {q : A → QZ} {q' : B → QZ} (h : ∀ x, q' (e x) = q x) :
    tau q' = tau q := by
  unfold tau
  rw [gaussSum_congr e h]
  have hcard : Fintype.card B = Fintype.card A := Fintype.card_congr e.symm.toEquiv
  rw [hcard]

lemma hasPhase_congr {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    (e : A ≃+ B) {q : A → QZ} {q' : B → QZ} (h : ∀ x, q' (e x) = q x) {c : ZMod 8}
    (hc : HasPhase q c) : HasPhase q' c := by
  unfold HasPhase at hc ⊢
  rw [tau_congr e h]
  exact hc

lemma isometric_refl {A : Type*} [AddCommGroup A] (q : A → QZ) : Isometric q q :=
  ⟨AddEquiv.refl A, fun _ => rfl⟩

lemma Isometric.symm' {A B : Type*} [AddCommGroup A] [AddCommGroup B] {q : A → QZ} {q' : B → QZ}
    (h : Isometric q q') : Isometric q' q := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun x => ?_⟩
  have hx := he (e.symm x)
  rw [e.apply_symm_apply] at hx
  exact hx.symm

lemma Isometric.trans' {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {q : A → QZ} {q' : B → QZ} {q'' : C → QZ}
    (h1 : Isometric q q') (h2 : Isometric q' q'') : Isometric q q'' := by
  obtain ⟨e1, he1⟩ := h1
  obtain ⟨e2, he2⟩ := h2
  refine ⟨e1.trans e2, fun x => ?_⟩
  change q'' (e2 (e1 x)) = q x
  rw [he2 (e1 x), he1 x]

lemma isometric_neg_neg {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {q : A → QZ} {q' : B → QZ} (h : Isometric (-q) (-q')) : Isometric q q' := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun x => ?_⟩
  have hx := he x
  simp only [Pi.neg_apply] at hx
  exact neg_injective hx

lemma hasPhase_of_isometric {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] {q : A → QZ} {q' : B → QZ} {c : ZMod 8}
    (h : Isometric q q') (hc : HasPhase q c) : HasPhase q' c := by
  obtain ⟨e, he⟩ := h
  exact hasPhase_congr e he hc

/-! ### Small block Gauss sums -/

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

lemma cexp_div_nat (a : ℤ) (n : ℕ) (hn : n ≠ 0) :
    cexp (((a : ℝ) / n : ℝ) : QZ) =
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (n : ℂ)) := by
  rw [cexp, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1
  push_cast
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  field_simp

lemma cexp_int_eq_one (m : ℤ) : cexp ((m : ℝ) : QZ) = 1 := by
  rw [cexp, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have h : (↑(2 * Real.pi / 1 * (m : ℝ)) : ℂ) * Complex.I =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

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

lemma cexp_Cform1 (t : ℤ) (x : ZMod (2^1)) :
    cexp (Cform 1 t x) = Complex.exp (Real.pi * Complex.I * (t * (x.val : ℤ)^2 : ℤ) / 2) := by
  unfold Cform cexp
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1
  push_cast
  norm_num
  ring

lemma gaussSum_C1 (t : ℤ) :
    gaussSum (Cform 1 t) = 1 + Complex.exp (Real.pi * Complex.I * (t : ℂ) / 2) := by
  rw [gaussSum]
  change (∑ x : ZMod 2, cexp (Cform 1 t x)) = _
  rw [sum_ZMod_eq_sum_range 2 (fun x : ZMod 2 => cexp (Cform 1 t x))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h0 : cexp (Cform 1 t ((0:ℕ):ZMod 2)) = 1 := by
    unfold Cform cexp
    simp
  have h1 : cexp (Cform 1 t ((1:ℕ):ZMod 2)) =
      Complex.exp (Real.pi * Complex.I * (t : ℂ) / 2) := by
    rw [cexp_Cform1 t ((1:ℕ):ZMod 2)]
    have hv : ((((1:ℕ):ZMod 2).val : ℤ)) = 1 := by decide
    rw [hv]
    congr 1
    push_cast
    ring
  rw [h0, h1, add_comm]

lemma exp_pi_div_two_mul_I_eq : Complex.exp (Real.pi / 2 * Complex.I) = Complex.I :=
  Complex.exp_pi_div_two_mul_I

lemma tau_C1_one : tau (Cform 1 1) = zeta8 := by
  have htau : tau (Cform 1 1) = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
    rw [tau, gaussSum_C1]
    have hcard : Fintype.card (ZMod (2^1)) = 2 := by
      rw [ZMod.card]; norm_num
    rw [hcard]
    norm_num
    rw [show (Real.pi * Complex.I / 2 : ℂ) = (Real.pi / 2 : ℂ) * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  rw [htau, ← zeta8_eq_one_add_I]

theorem hasPhase_C1_one : HasPhase (Cform 1 1) 1 := by
  unfold HasPhase
  rw [tau_C1_one]
  rw [show ((1 : ZMod 8).val) = 1 by decide, pow_one]

lemma Cform1_three_eq_neg (x : ZMod 2) : Cform 1 3 x = - Cform 1 1 x := by
  simp only [Cform1_eq_denom16]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  rw [QZ.neg_div_two_pow]
  rw [QZ.coe_div_two_pow_eq_iff (K := 4)]
  have hx : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hx x with rfl | rfl <;> decide

theorem hasPhase_C1_three : HasPhase (Cform 1 3) 7 := by
  have h : HasPhase (- Cform 1 1) (-1) := hasPhase_neg hasPhase_C1_one
  have h7 : (-1 : ZMod 8) = 7 := by decide
  rw [h7] at h
  have heq : (- Cform 1 1) = Cform 1 3 := by
    funext x
    rw [Pi.neg_apply, Cform1_three_eq_neg]
  rw [heq] at h
  exact h

lemma cexp_Cform2 (t : ℤ) (x : ZMod (2^2)) :
    cexp (Cform 2 t x) =
      Complex.exp (2 * Real.pi * Complex.I * (t * (x.val : ℤ)^2 : ℤ) / 8) := by
  unfold Cform cexp
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1
  push_cast
  norm_num
  ring

lemma gaussSum_C2 (t : ℤ) (ht : Odd t) :
    gaussSum (Cform 2 t) = 2 * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / 8) := by
  rw [gaussSum]
  change (∑ x : ZMod 4, cexp (Cform 2 t x)) = _
  rw [sum_ZMod_eq_sum_range 4 (fun x : ZMod 4 => cexp (Cform 2 t x))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h0 : cexp (Cform 2 t ((0:ℕ):ZMod 4)) = 1 := by
    unfold Cform cexp
    simp
  have h1 : cexp (Cform 2 t ((1:ℕ):ZMod 4)) =
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / 8) := by
    rw [cexp_Cform2 t ((1:ℕ):ZMod 4)]
    have hv : ((((1:ℕ):ZMod 4).val : ℤ)) = 1 := by decide
    rw [hv]
    congr 1
    push_cast
    ring
  have h2 : cexp (Cform 2 t ((2:ℕ):ZMod 4)) = -1 := by
    rw [cexp_Cform2 t ((2:ℕ):ZMod 4)]
    have hv : ((((2:ℕ):ZMod 4).val : ℤ)) = 2 := by decide
    rw [hv]
    have harg : 2 * Real.pi * Complex.I * ((t * (2:ℤ)^2 : ℤ) : ℂ) / 8 =
        Real.pi * Complex.I * (t : ℂ) := by
      push_cast
      ring
    rw [harg, exp_pi_I_mul_odd_int t ht]
  have h3 : cexp (Cform 2 t ((3:ℕ):ZMod 4)) =
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / 8) := by
    rw [cexp_Cform2 t ((3:ℕ):ZMod 4)]
    have hv : ((((3:ℕ):ZMod 4).val : ℤ)) = 3 := by decide
    rw [hv]
    have harg : 2 * Real.pi * Complex.I * ((t * (3:ℤ)^2 : ℤ) : ℂ) / 8 =
        2 * Real.pi * Complex.I * (t : ℂ) / 8 + (t : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [h0, h1, h2, h3]
  ring

lemma tau_C2 (t : ℤ) (ht : Odd t) :
    tau (Cform 2 t) = zeta8 ^ ((t % 8).toNat) := by
  rw [tau, gaussSum_C2 t ht]
  have hcard : Fintype.card (ZMod (2^2)) = 4 := by rw [ZMod.card]; norm_num
  rw [hcard]
  have hsqrt : (Real.sqrt (4 : ℕ) : ℂ) = 2 := by norm_num
  rw [hsqrt]
  field_simp
  rw [exp_two_pi_I_div_eight_eq_zeta8_pow t]

theorem hasPhase_C2 (t : ℤ) (ht : Odd t) : HasPhase (Cform 2 t) (t : ZMod 8) := by
  unfold HasPhase
  rw [tau_C2 t ht]
  congr 1
  have hval := ZMod.val_intCast (n := 8) t
  have hnn : 0 ≤ t % 8 := Int.emod_nonneg t (by norm_num)
  have hlt : t % 8 < 8 := Int.emod_lt_of_pos t (by norm_num)
  omega

theorem hasPhase_qB1 : HasPhase qB1 4 :=
  hasPhase_orth (hasPhase_C1_one) (hasPhase_C2 3 (by decide))

theorem hasPhase_qB2 : HasPhase qB2 0 :=
  hasPhase_orth (hasPhase_C1_one) (hasPhase_C2 7 (by decide))

theorem hasPhase_qC' : HasPhase qC' 0 := by
  obtain ⟨e, he⟩ := C'_iso_neg_C
  have h : HasPhase (-qC) (-0) := hasPhase_neg hasPhase_qC_zero
  simp only [neg_zero] at h
  exact hasPhase_congr e he h

theorem C'_chiral : ¬ Isometric qC' (-qC') := by
  intro h
  have h1 : Isometric (-qC) (-qC') := Isometric.trans' C'_iso_neg_C h
  exact C_not_iso_C' (isometric_neg_neg h1)

end PaperA


namespace PaperA

/-! ## Explicit linear maps on `ATy` and their equivalences -/

/-- First coordinate linear form with coefficients `a₁,…,a₄`, valued in `ℤ/2`. -/
def lin2 (a1 a2 a3 a4 : ℤ) (x : ATy) : ZMod 2 :=
  (((a1 * (x.1.val : ℤ) + a2 * (x.2.1.val : ℤ) + a3 * (x.2.2.1.val : ℤ) +
      a4 * (x.2.2.2.val : ℤ) : ℤ) : ZMod 2))

/-- Linear form valued in `ℤ/4`. -/
def lin4 (a1 a2 a3 a4 : ℤ) (x : ATy) : ZMod 4 :=
  (((a1 * (x.1.val : ℤ) + a2 * (x.2.1.val : ℤ) + a3 * (x.2.2.1.val : ℤ) +
      a4 * (x.2.2.2.val : ℤ) : ℤ) : ZMod 4))

/-- Linear form valued in `ℤ/8`. -/
def lin8 (a1 a2 a3 a4 : ℤ) (x : ATy) : ZMod 8 :=
  (((a1 * (x.1.val : ℤ) + a2 * (x.2.1.val : ℤ) + a3 * (x.2.2.1.val : ℤ) +
      a4 * (x.2.2.2.val : ℤ) : ℤ) : ZMod 8))

/-! ### Additivity of the linear forms -/

lemma zmod_lin_add {m M : ℕ} [NeZero m] (a : ℤ) (h : (M : ℤ) ∣ a * (m : ℤ))
    (x y : ZMod m) :
    ((a * ((x + y).val : ℤ) : ℤ) : ZMod M) =
      ((a * (x.val : ℤ) : ℤ) : ZMod M) + ((a * (y.val : ℤ) : ℤ) : ZMod M) := by
  rw [← Int.cast_add, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
  have hval : ((x + y).val : ℤ) =
      (x.val : ℤ) + (y.val : ℤ) - (m : ℤ) * (((x.val + y.val) / m : ℕ) : ℤ) := by
    have h1 := ZMod.val_add x y
    have h2 := Nat.div_add_mod (x.val + y.val) m
    have h3 : (x + y).val + m * ((x.val + y.val) / m) = x.val + y.val := by
      rw [h1, add_comm]
      exact h2
    have h4 : ((x + y).val : ℤ) + (m : ℤ) * (((x.val + y.val) / m : ℕ) : ℤ) =
        (x.val : ℤ) + (y.val : ℤ) := by exact_mod_cast h3
    linarith
  rw [hval]
  obtain ⟨t, ht⟩ := h
  have heq : a * (x.val : ℤ) + a * (y.val : ℤ) -
      a * ((x.val : ℤ) + (y.val : ℤ) - (m : ℤ) * (((x.val + y.val) / m : ℕ) : ℤ))
      = (a * (m : ℤ)) * (((x.val + y.val) / m : ℕ) : ℤ) := by ring
  rw [heq]
  exact ⟨t * (((x.val + y.val) / m : ℕ) : ℤ), by rw [ht]; ring⟩

lemma lin_add_general {M : ℕ} (a1 a2 a3 a4 : ℤ)
    (h1 : (M : ℤ) ∣ a1 * 2) (h2 : (M : ℤ) ∣ a2 * 2)
    (h3 : (M : ℤ) ∣ a3 * 4) (h4 : (M : ℤ) ∣ a4 * 8)
    (x y : ATy) :
    (((a1 * ((x + y).1.val : ℤ) + a2 * ((x + y).2.1.val : ℤ) +
        a3 * ((x + y).2.2.1.val : ℤ) + a4 * ((x + y).2.2.2.val : ℤ) : ℤ) : ZMod M))
    = (((a1 * (x.1.val : ℤ) + a2 * (x.2.1.val : ℤ) + a3 * (x.2.2.1.val : ℤ) +
        a4 * (x.2.2.2.val : ℤ) : ℤ) : ZMod M))
      + (((a1 * (y.1.val : ℤ) + a2 * (y.2.1.val : ℤ) + a3 * (y.2.2.1.val : ℤ) +
        a4 * (y.2.2.2.val : ℤ) : ℤ) : ZMod M)) := by
  have e1 := zmod_lin_add (m := 2) (M := M) a1 h1 x.1 y.1
  have e2 := zmod_lin_add (m := 2) (M := M) a2 h2 x.2.1 y.2.1
  have e3 := zmod_lin_add (m := 4) (M := M) a3 h3 x.2.2.1 y.2.2.1
  have e4 := zmod_lin_add (m := 8) (M := M) a4 h4 x.2.2.2 y.2.2.2
  simp only [Prod.fst_add, Prod.snd_add]
  calc
    (((a1 * ((x.1 + y.1).val : ℤ) + a2 * ((x.2.1 + y.2.1).val : ℤ) +
        a3 * ((x.2.2.1 + y.2.2.1).val : ℤ) + a4 * ((x.2.2.2 + y.2.2.2).val : ℤ) : ℤ) : ZMod M))
        = ((a1 * ((x.1 + y.1).val : ℤ) : ℤ) : ZMod M)
          + ((a2 * ((x.2.1 + y.2.1).val : ℤ) : ℤ) : ZMod M)
          + ((a3 * ((x.2.2.1 + y.2.2.1).val : ℤ) : ℤ) : ZMod M)
          + ((a4 * ((x.2.2.2 + y.2.2.2).val : ℤ) : ℤ) : ZMod M) := by push_cast; ring
    _ = (((a1 * (x.1.val : ℤ) : ℤ) : ZMod M) + ((a1 * (y.1.val : ℤ) : ℤ) : ZMod M))
          + (((a2 * (x.2.1.val : ℤ) : ℤ) : ZMod M) + ((a2 * (y.2.1.val : ℤ) : ℤ) : ZMod M))
          + (((a3 * (x.2.2.1.val : ℤ) : ℤ) : ZMod M) + ((a3 * (y.2.2.1.val : ℤ) : ℤ) : ZMod M))
          + (((a4 * (x.2.2.2.val : ℤ) : ℤ) : ZMod M) + ((a4 * (y.2.2.2.val : ℤ) : ℤ) : ZMod M)) := by
        rw [e1, e2, e3, e4]
    _ = (((a1 * (x.1.val : ℤ) + a2 * (x.2.1.val : ℤ) + a3 * (x.2.2.1.val : ℤ) +
        a4 * (x.2.2.2.val : ℤ) : ℤ) : ZMod M))
      + (((a1 * (y.1.val : ℤ) + a2 * (y.2.1.val : ℤ) + a3 * (y.2.2.1.val : ℤ) +
        a4 * (y.2.2.2.val : ℤ) : ℤ) : ZMod M)) := by push_cast; ring

lemma lin2_add (a1 a2 a3 a4 : ℤ) (x y : ATy) :
    lin2 a1 a2 a3 a4 (x + y) = lin2 a1 a2 a3 a4 x + lin2 a1 a2 a3 a4 y := by
  simpa [lin2] using lin_add_general (M := 2) a1 a2 a3 a4
    (⟨a1, by ring⟩) (⟨a2, by ring⟩) (⟨2 * a3, by ring⟩) (⟨4 * a4, by ring⟩) x y

lemma lin4_add (a1 a2 a3 a4 : ℤ) (h1 : (4 : ℤ) ∣ a1 * 2) (h2 : (4 : ℤ) ∣ a2 * 2)
    (x y : ATy) :
    lin4 a1 a2 a3 a4 (x + y) = lin4 a1 a2 a3 a4 x + lin4 a1 a2 a3 a4 y := by
  simpa [lin4] using lin_add_general (M := 4) a1 a2 a3 a4 h1 h2
    (⟨a3, by ring⟩) (⟨2 * a4, by ring⟩) x y

lemma lin8_add (a1 a2 a3 a4 : ℤ) (h1 : (8 : ℤ) ∣ a1 * 2) (h2 : (8 : ℤ) ∣ a2 * 2)
    (h3 : (8 : ℤ) ∣ a3 * 4) (x y : ATy) :
    lin8 a1 a2 a3 a4 (x + y) = lin8 a1 a2 a3 a4 x + lin8 a1 a2 a3 a4 y := by
  simpa [lin8] using lin_add_general (M := 8) a1 a2 a3 a4 h1 h2 h3
    (⟨a4, by ring⟩) x y

/-! ### The identifications `B_i ⊕ C^{(j)} ≅ A_±` -/

def phiB1C (x : ATy) : ATy :=
  (lin2 0 1 0 0 x, lin2 1 0 0 0 x, lin4 0 0 1 1 x, lin8 0 0 2 7 x)

def phiB1Cinv (x : ATy) : ATy :=
  (lin2 0 1 0 0 x, lin2 1 0 0 0 x, lin4 0 0 3 3 x, lin8 0 0 6 5 x)

noncomputable def phiB1CEquiv : ATy ≃+ ATy where
  toFun := phiB1C
  invFun := phiB1Cinv
  left_inv := by intro x; revert x; decide
  right_inv := by intro x; revert x; decide
  map_add' := by
    intro x y
    apply Prod.ext
    · simpa [phiB1C] using lin2_add 0 1 0 0 x y
    · apply Prod.ext
      · simpa [phiB1C] using lin2_add 1 0 0 0 x y
      · apply Prod.ext
        · simpa [phiB1C] using lin4_add 0 0 1 1 (by norm_num) (by norm_num) x y
        · simpa [phiB1C] using lin8_add 0 0 2 7 (by norm_num) (by norm_num) (by norm_num) x y

def phiB1Cp (x : ATy) : ATy :=
  (lin2 0 1 1 0 x, lin2 1 0 0 0 x, lin4 0 2 1 0 x, lin8 0 0 0 1 x)

def phiB1Cpinv (x : ATy) : ATy :=
  (lin2 0 1 0 0 x, lin2 1 0 1 0 x, lin4 2 0 3 0 x, lin8 0 0 0 1 x)

noncomputable def phiB1CpEquiv : ATy ≃+ ATy where
  toFun := phiB1Cp
  invFun := phiB1Cpinv
  left_inv := by intro x; revert x; decide
  right_inv := by intro x; revert x; decide
  map_add' := by
    intro x y
    apply Prod.ext
    · simpa [phiB1Cp] using lin2_add 0 1 1 0 x y
    · apply Prod.ext
      · simpa [phiB1Cp] using lin2_add 1 0 0 0 x y
      · apply Prod.ext
        · simpa [phiB1Cp] using lin4_add 0 2 1 0 (by norm_num) (by norm_num) x y
        · simpa [phiB1Cp] using lin8_add 0 0 0 1 (by norm_num) (by norm_num) (by norm_num) x y

def phiB2C (x : ATy) : ATy :=
  (lin2 0 1 0 0 x, lin2 1 0 0 0 x, lin4 0 0 1 1 x, lin8 0 0 2 3 x)

def phiB2Cinv (x : ATy) : ATy :=
  (lin2 0 1 0 0 x, lin2 1 0 0 0 x, lin4 0 0 3 3 x, lin8 0 0 6 1 x)

noncomputable def phiB2CEquiv : ATy ≃+ ATy where
  toFun := phiB2C
  invFun := phiB2Cinv
  left_inv := by intro x; revert x; decide
  right_inv := by intro x; revert x; decide
  map_add' := by
    intro x y
    apply Prod.ext
    · simpa [phiB2C] using lin2_add 0 1 0 0 x y
    · apply Prod.ext
      · simpa [phiB2C] using lin2_add 1 0 0 0 x y
      · apply Prod.ext
        · simpa [phiB2C] using lin4_add 0 0 1 1 (by norm_num) (by norm_num) x y
        · simpa [phiB2C] using lin8_add 0 0 2 3 (by norm_num) (by norm_num) (by norm_num) x y

def phim (x : ATy) : ATy :=
  (lin2 0 1 1 0 x, lin2 1 0 0 0 x, lin4 0 2 1 1 x, lin8 0 4 2 3 x)

def phiminv (x : ATy) : ATy :=
  (lin2 0 1 0 0 x, lin2 1 0 1 1 x, lin4 2 0 1 1 x, lin8 0 0 6 1 x)

noncomputable def phimEquiv : ATy ≃+ ATy where
  toFun := phim
  invFun := phiminv
  left_inv := by intro x; revert x; decide
  right_inv := by intro x; revert x; decide
  map_add' := by
    intro x y
    apply Prod.ext
    · simpa [phim] using lin2_add 0 1 1 0 x y
    · apply Prod.ext
      · simpa [phim] using lin2_add 1 0 0 0 x y
      · apply Prod.ext
        · simpa [phim] using lin4_add 0 2 1 1 (by norm_num) (by norm_num) x y
        · simpa [phim] using lin8_add 0 4 2 3 (by norm_num) (by norm_num) (by norm_num) x y

/-! ### The anti-isometries of `A_+` and `A_-` -/

def sigAp (x : ATy) : ATy :=
  (lin2 0 1 1 0 x, lin2 1 0 1 1 x, lin4 2 2 1 1 x, lin8 0 4 2 5 x)

def sigApinv (x : ATy) : ATy :=
  (lin2 0 1 1 0 x, lin2 1 0 1 1 x, lin4 2 2 3 3 x, lin8 0 4 6 3 x)

noncomputable def sigApEquiv : ATy ≃+ ATy where
  toFun := sigAp
  invFun := sigApinv
  left_inv := by intro x; revert x; decide
  right_inv := by intro x; revert x; decide
  map_add' := by
    intro x y
    apply Prod.ext
    · simpa [sigAp] using lin2_add 0 1 1 0 x y
    · apply Prod.ext
      · simpa [sigAp] using lin2_add 1 0 1 1 x y
      · apply Prod.ext
        · simpa [sigAp] using lin4_add 2 2 1 1 (by norm_num) (by norm_num) x y
        · simpa [sigAp] using lin8_add 0 4 2 5 (by norm_num) (by norm_num) (by norm_num) x y

def sigAm (x : ATy) : ATy :=
  (lin2 0 1 1 0 x, lin2 1 0 1 1 x, lin4 2 2 1 1 x, lin8 0 4 2 1 x)

def sigAminv (x : ATy) : ATy :=
  (lin2 0 1 1 0 x, lin2 1 0 1 1 x, lin4 2 2 3 3 x, lin8 0 4 6 7 x)

noncomputable def sigAmEquiv : ATy ≃+ ATy where
  toFun := sigAm
  invFun := sigAminv
  left_inv := by intro x; revert x; decide
  right_inv := by intro x; revert x; decide
  map_add' := by
    intro x y
    apply Prod.ext
    · simpa [sigAm] using lin2_add 0 1 1 0 x y
    · apply Prod.ext
      · simpa [sigAm] using lin2_add 1 0 1 1 x y
      · apply Prod.ext
        · simpa [sigAm] using lin4_add 2 2 1 1 (by norm_num) (by norm_num) x y
        · simpa [sigAm] using lin8_add 0 4 2 1 (by norm_num) (by norm_num) (by norm_num) x y

/-! ### Verification of the isometry/anti-isometry equations -/

lemma phiB1C_isometry (x : ATy) : qAp (phiB1C x) = qB1C x := by
  simp only [qAp, qB1C, flat4, phiB1C, lin2, lin4, lin8]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  rw [QZ.coe_div_two_pow_eq_iff (K := 4)]
  revert x
  decide

lemma phiB1Cp_isometry (x : ATy) : qAp (phiB1Cp x) = qB1Cp x := by
  simp only [qAp, qB1Cp, flat4, phiB1Cp, lin2, lin4, lin8]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  rw [QZ.coe_div_two_pow_eq_iff (K := 4)]
  revert x
  decide

lemma phiB1Cp_isometry_am (x : ATy) : qAm (phiB1Cp x) = qB2Cp x := by
  simp only [qAm, qB2Cp, flat4, phiB1Cp, lin2, lin4, lin8]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  rw [QZ.coe_div_two_pow_eq_iff (K := 4)]
  revert x
  decide

lemma phiB2C_isometry (x : ATy) : qAm (phiB2C x) = qB2C x := by
  simp only [qAm, qB2C, flat4, phiB2C, lin2, lin4, lin8]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  rw [QZ.coe_div_two_pow_eq_iff (K := 4)]
  revert x
  decide

lemma phim_isometry (x : ATy) : qAm (phim x) = qD4R32m x := by
  simp only [qAm, qD4R32m, flat4, phim, lin2, lin4, lin8]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  rw [QZ.coe_div_two_pow_eq_iff (K := 4)]
  revert x
  decide

lemma sigAp_anti (x : ATy) : qAp (sigAp x) = - qAp x := by
  simp only [qAp, flat4, sigAp, lin2, lin4, lin8]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  rw [QZ.neg_div_two_pow]
  rw [QZ.coe_div_two_pow_eq_iff (K := 4)]
  revert x
  decide

lemma sigAm_anti (x : ATy) : qAm (sigAm x) = - qAm x := by
  simp only [qAm, flat4, sigAm, lin2, lin4, lin8]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  rw [QZ.neg_div_two_pow]
  rw [QZ.coe_div_two_pow_eq_iff (K := 4)]
  revert x
  decide

theorem isometric_qB1C_qAp : Isometric qB1C qAp :=
  ⟨phiB1CEquiv, fun x => phiB1C_isometry x⟩

theorem isometric_qB1Cp_qAp : Isometric qB1Cp qAp :=
  ⟨phiB1CpEquiv, fun x => phiB1Cp_isometry x⟩

theorem isometric_qB2Cp_qAm : Isometric qB2Cp qAm :=
  ⟨phiB1CpEquiv, fun x => phiB1Cp_isometry_am x⟩

theorem isometric_qB2C_qAm : Isometric qB2C qAm :=
  ⟨phiB2CEquiv, fun x => phiB2C_isometry x⟩

theorem isometric_qD4R32m_qAm : Isometric qD4R32m qAm :=
  ⟨phimEquiv, fun x => phim_isometry x⟩

end PaperA


namespace PaperA

/-! ## Reordering coordinates and the forms `D₄`, `R₃₂` -/

def reorderBC : (B2Ty × CTy) → ATy := fun p => (p.1.1, p.2.1, p.1.2, p.2.2)

def reorderBCinv : ATy → B2Ty × CTy := fun q => ((q.1, q.2.2.1), (q.2.1, q.2.2.2))

noncomputable def reorderBCEquiv : (B2Ty × CTy) ≃+ ATy where
  toFun := reorderBC
  invFun := reorderBCinv
  left_inv := by intro p; rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl
  right_inv := by intro q; rcases q with ⟨a, b, c, d⟩; rfl
  map_add' := by intro p q; rfl

noncomputable abbrev D4Ty := ZMod 2 × ZMod 2
noncomputable abbrev R32Ty := ZMod 4 × ZMod 8

noncomputable def qD4 : D4Ty → QZ := orth (Cform 1 1) (Cform 1 3)
noncomputable def qR32p : R32Ty → QZ := orth (Cform 2 3) (Cform 3 1)
noncomputable def qR32m : R32Ty → QZ := orth (Cform 2 1) (Cform 3 3)

def reorderD4 : (D4Ty × R32Ty) → ATy := fun p => (p.1.1, p.1.2, p.2.1, p.2.2)

def reorderD4inv : ATy → D4Ty × R32Ty := fun q => ((q.1, q.2.1), (q.2.2.1, q.2.2.2))

noncomputable def reorderD4Equiv : (D4Ty × R32Ty) ≃+ ATy where
  toFun := reorderD4
  invFun := reorderD4inv
  left_inv := by intro p; rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl
  right_inv := by intro q; rcases q with ⟨a, b, c, d⟩; rfl
  map_add' := by intro p q; rfl

lemma QZ.div8_to_16 (a : ℤ) :
    ((((a : ℝ) / 8 : ℝ) : QZ)) = ((((2 * a : ℤ) : ℝ) / 16 : ℝ) : QZ) := by
  rw [QZ.coe_eq_iff]
  refine ⟨0, ?_⟩
  push_cast
  ring

lemma QZ.frac4_add (a b c d : ℤ) (K : ℕ) :
    ((((a : ℝ) / ((2 : ℝ) ^ K)) : QZ)) +
        (((((b : ℝ) / ((2 : ℝ) ^ K)) : QZ)) +
          (((((c : ℝ) / ((2 : ℝ) ^ K)) : QZ)) +
            ((((d : ℝ) / ((2 : ℝ) ^ K)) : QZ))))
      = ((((a + b + c + d : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : QZ) := by
  rw [QZ.coe_div_add2' (K := K) (A := c) (B := d)]
  rw [QZ.coe_div_add2' (K := K) (A := b) (B := c + d)]
  rw [QZ.coe_div_add2' (K := K) (A := a) (B := b + (c + d))]
  congr 1
  push_cast
  ring

lemma flat4_reorder_bc (t1 t2 t3 t4 : ℤ) (p : B2Ty × CTy) :
    flat4 (4 * t1) (4 * t2) (2 * t3) t4 (reorderBC p) =
      orth (orth (Cform 1 t1) (Cform 2 t3)) (orth (Cform 1 t2) (Cform 3 t4)) p := by
  simp only [flat4, reorderBC, orth, Cform1_eq_denom16, Cform2_eq_denom8, Cform3_eq_denom16]
  rw [QZ.div8_to_16]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  conv_rhs => rw [add_assoc]
  rw [QZ.frac4_add]
  rw [QZ.coe_div_two_pow_eq_iff (K := 4)]
  push_cast
  ring

lemma flat4_reorder_d4 (t1 t2 t3 t4 : ℤ) (p : D4Ty × R32Ty) :
    flat4 (4 * t1) (4 * t2) (2 * t3) t4 (reorderD4 p) =
      orth (orth (Cform 1 t1) (Cform 1 t2)) (orth (Cform 2 t3) (Cform 3 t4)) p := by
  simp only [flat4, reorderD4, orth, Cform1_eq_denom16, Cform2_eq_denom8, Cform3_eq_denom16]
  rw [QZ.div8_to_16]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  conv_rhs => rw [add_assoc]
  rw [QZ.frac4_add]
  rw [QZ.coe_div_two_pow_eq_iff (K := 4)]
  push_cast
  ring

lemma qB1C_reorder (p : B2Ty × CTy) : qB1C (reorderBC p) = orth qB1 qC p := by
  have h := flat4_reorder_bc 1 1 3 3 p
  simpa [qB1C, qB1, qC] using h

lemma qB1Cp_reorder (p : B2Ty × CTy) : qB1Cp (reorderBC p) = orth qB1 qC' p := by
  have h := flat4_reorder_bc 1 3 3 1 p
  simpa [qB1Cp, qB1, qC'] using h

lemma qB2C_reorder (p : B2Ty × CTy) : qB2C (reorderBC p) = orth qB2 qC p := by
  have h := flat4_reorder_bc 1 1 7 3 p
  simpa [qB2C, qB2, qC] using h

lemma qB2Cp_reorder (p : B2Ty × CTy) : qB2Cp (reorderBC p) = orth qB2 qC' p := by
  have h := flat4_reorder_bc 1 3 7 1 p
  simpa [qB2Cp, qB2, qC'] using h

lemma qD4R32p_reorder (p : D4Ty × R32Ty) :
    qB1Cp (reorderD4 p) = orth qD4 qR32p p := by
  have h := flat4_reorder_d4 1 3 3 1 p
  simpa [qB1Cp, qD4, qR32p] using h

lemma qD4R32m_reorder (p : D4Ty × R32Ty) :
    qD4R32m (reorderD4 p) = orth qD4 qR32m p := by
  have h := flat4_reorder_d4 1 3 1 3 p
  simpa [qD4R32m, qD4, qR32m] using h

theorem isometric_orth_qB1_qC_qB1C : Isometric (orth qB1 qC) qB1C :=
  ⟨reorderBCEquiv, fun p => qB1C_reorder p⟩

theorem isometric_orth_qB1_qC'_qB1Cp : Isometric (orth qB1 qC') qB1Cp :=
  ⟨reorderBCEquiv, fun p => qB1Cp_reorder p⟩

theorem isometric_orth_qB2_qC_qB2C : Isometric (orth qB2 qC) qB2C :=
  ⟨reorderBCEquiv, fun p => qB2C_reorder p⟩

theorem isometric_orth_qB2_qC'_qB2Cp : Isometric (orth qB2 qC') qB2Cp :=
  ⟨reorderBCEquiv, fun p => qB2Cp_reorder p⟩

theorem isometric_orth_qD4_qR32p_qB1Cp : Isometric (orth qD4 qR32p) qB1Cp :=
  ⟨reorderD4Equiv, fun p => qD4R32p_reorder p⟩

theorem isometric_orth_qD4_qR32m_qD4R32m : Isometric (orth qD4 qR32m) qD4R32m :=
  ⟨reorderD4Equiv, fun p => qD4R32m_reorder p⟩

theorem isometric_orth_qB1_qC_qAp : Isometric (orth qB1 qC) qAp :=
  Isometric.trans' isometric_orth_qB1_qC_qB1C isometric_qB1C_qAp

theorem isometric_orth_qB1_qC'_qAp : Isometric (orth qB1 qC') qAp :=
  Isometric.trans' isometric_orth_qB1_qC'_qB1Cp isometric_qB1Cp_qAp

theorem isometric_orth_qB2_qC_qAm : Isometric (orth qB2 qC) qAm :=
  Isometric.trans' isometric_orth_qB2_qC_qB2C isometric_qB2C_qAm

theorem isometric_orth_qB2_qC'_qAm : Isometric (orth qB2 qC') qAm :=
  Isometric.trans' isometric_orth_qB2_qC'_qB2Cp isometric_qB2Cp_qAm

theorem isometric_orth_qD4_qR32p_qAp : Isometric (orth qD4 qR32p) qAp :=
  Isometric.trans' isometric_orth_qD4_qR32p_qB1Cp isometric_qB1Cp_qAp

theorem isometric_orth_qD4_qR32m_qAm : Isometric (orth qD4 qR32m) qAm :=
  Isometric.trans' isometric_orth_qD4_qR32m_qD4R32m isometric_qD4R32m_qAm

end PaperA


namespace PaperA

/-! ## Metric-group and reality properties of the explicit forms -/

lemma isFiniteMetricGroup_orth {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {q₁ : A → QZ} {q₂ : B → QZ} (h₁ : IsFiniteMetricGroup q₁) (h₂ : IsFiniteMetricGroup q₂) :
    IsFiniteMetricGroup (orth q₁ q₂) :=
  ⟨isQuadraticForm_orth h₁.1 h₂.1, isNonDegenerate_orth h₁.1 h₂.1 h₁.2 h₂.2⟩

lemma isQuadraticForm_of_isometric {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {q : A → QZ} {q' : B → QZ} (h : Isometric q q') (hq : IsQuadraticForm q) :
    IsQuadraticForm q' := by
  obtain ⟨e, he⟩ := h
  have hq' : ∀ y : B, q' y = q (e.symm y) := by
    intro y
    have := he (e.symm y)
    simpa using this
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hq' 0]
    have h0 : e.symm 0 = 0 := map_zero e.symm
    rw [h0]
    exact hq.map_zero
  · intro x
    rw [hq' (-x), hq' x]
    have hneg : e.symm (-x) = -(e.symm x) := map_neg e.symm x
    rw [hneg, hq.map_neg]
  · have hp : ∀ u v : B, polar q' u v = polar q (e.symm u) (e.symm v) := by
      intro u v
      simp only [polar, hq', map_add]
    intro x y z
    rw [hp (x + y) z, hp x z, hp y z, map_add]
    exact hq.polar_add_left (e.symm x) (e.symm y) (e.symm z)
  · have hp : ∀ u v : B, polar q' u v = polar q (e.symm u) (e.symm v) := by
      intro u v
      simp only [polar, hq', map_add]
    intro x y z
    rw [hp x (y + z), hp x y, hp x z, map_add]
    exact hq.polar_add_right (e.symm x) (e.symm y) (e.symm z)

lemma isNonDegenerate_of_isometric {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {q : A → QZ} {q' : B → QZ} (h : Isometric q q') (hq : IsNonDegenerate q) :
    IsNonDegenerate q' := by
  obtain ⟨e, he⟩ := h
  have hq' : ∀ y : B, q' y = q (e.symm y) := by
    intro y
    have := he (e.symm y)
    simpa using this
  intro x hx
  have hx' : e.symm x = 0 := by
    apply hq
    intro y
    have h0 := hx (e y)
    have hp : polar q' x (e y) = polar q (e.symm x) y := by
      simp only [polar, hq', map_add, AddEquiv.symm_apply_apply]
    rw [hp] at h0
    exact h0
  have := congrArg e (hx' : e.symm x = 0)
  simpa using this

lemma isFiniteMetricGroup_of_isometric {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {q : A → QZ} {q' : B → QZ} (h : Isometric q q') (hq : IsFiniteMetricGroup q) :
    IsFiniteMetricGroup q' :=
  ⟨isQuadraticForm_of_isometric h hq.1, isNonDegenerate_of_isometric h hq.2⟩

lemma QZ.add_div16 (a b : ℤ) :
    ((((a : ℝ) / 16 : ℝ) : QZ)) + ((((b : ℝ) / 16 : ℝ) : QZ)) =
      ((((a + b : ℤ) : ℝ) / 16 : ℝ) : QZ) := by
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  exact QZ.coe_div_add2' 4 a b

lemma qD4_formula (x : D4Ty) :
    qD4 x = (((((4 * (x.1.val : ℤ) ^ 2 + 12 * (x.2.val : ℤ) ^ 2 : ℤ) : ℝ) / 16 : ℝ) : QZ)) := by
  simp only [qD4, orth, Cform1_eq_denom16]
  rw [QZ.add_div16]
  rw [QZ.coe_eq_iff]
  refine ⟨0, ?_⟩
  push_cast
  ring

lemma qR32p_formula (x : R32Ty) :
    qR32p x = (((((6 * (x.1.val : ℤ) ^ 2 + (x.2.val : ℤ) ^ 2 : ℤ) : ℝ) / 16 : ℝ) : QZ)) := by
  simp only [qR32p, orth, Cform2_eq_denom8, Cform3_eq_denom16]
  rw [QZ.div8_to_16]
  rw [QZ.add_div16]
  rw [QZ.coe_eq_iff]
  refine ⟨0, ?_⟩
  push_cast
  ring

lemma qR32m_formula (x : R32Ty) :
    qR32m x = (((((2 * (x.1.val : ℤ) ^ 2 + 3 * (x.2.val : ℤ) ^ 2 : ℤ) : ℝ) / 16 : ℝ) : QZ)) := by
  simp only [qR32m, orth, Cform2_eq_denom8, Cform3_eq_denom16]
  rw [QZ.div8_to_16]
  rw [QZ.add_div16]
  rw [QZ.coe_eq_iff]
  refine ⟨0, ?_⟩
  push_cast
  ring

lemma isFiniteMetricGroup_qD4 : IsFiniteMetricGroup qD4 :=
  isFiniteMetricGroup_orth (isFiniteMetricGroup_C_block 1 1 (by norm_num) (by decide))
    (isFiniteMetricGroup_C_block 1 3 (by norm_num) (by decide))

lemma isFiniteMetricGroup_qR32p : IsFiniteMetricGroup qR32p :=
  isFiniteMetricGroup_orth (isFiniteMetricGroup_C_block 2 3 (by norm_num) (by decide))
    (isFiniteMetricGroup_C_block 3 1 (by norm_num) (by decide))

lemma isFiniteMetricGroup_qR32m : IsFiniteMetricGroup qR32m :=
  isFiniteMetricGroup_orth (isFiniteMetricGroup_C_block 2 1 (by norm_num) (by decide))
    (isFiniteMetricGroup_C_block 3 3 (by norm_num) (by decide))

lemma isFiniteMetricGroup_qB1C : IsFiniteMetricGroup qB1C :=
  isFiniteMetricGroup_of_isometric isometric_orth_qB1_qC_qB1C
    (isFiniteMetricGroup_orth isFiniteMetricGroup_qB1 isFiniteMetricGroup_qC)

lemma isFiniteMetricGroup_qB1Cp : IsFiniteMetricGroup qB1Cp :=
  isFiniteMetricGroup_of_isometric isometric_orth_qB1_qC'_qB1Cp
    (isFiniteMetricGroup_orth isFiniteMetricGroup_qB1 isFiniteMetricGroup_qC')

lemma isFiniteMetricGroup_qB2C : IsFiniteMetricGroup qB2C :=
  isFiniteMetricGroup_of_isometric isometric_orth_qB2_qC_qB2C
    (isFiniteMetricGroup_orth isFiniteMetricGroup_qB2 isFiniteMetricGroup_qC)

lemma isFiniteMetricGroup_qB2Cp : IsFiniteMetricGroup qB2Cp :=
  isFiniteMetricGroup_of_isometric isometric_orth_qB2_qC'_qB2Cp
    (isFiniteMetricGroup_orth isFiniteMetricGroup_qB2 isFiniteMetricGroup_qC')

lemma isFiniteMetricGroup_qAp : IsFiniteMetricGroup qAp :=
  isFiniteMetricGroup_of_isometric isometric_orth_qB1_qC_qAp
    (isFiniteMetricGroup_orth isFiniteMetricGroup_qB1 isFiniteMetricGroup_qC)

lemma isFiniteMetricGroup_qAm : IsFiniteMetricGroup qAm :=
  isFiniteMetricGroup_of_isometric isometric_orth_qB2_qC_qAm
    (isFiniteMetricGroup_orth isFiniteMetricGroup_qB2 isFiniteMetricGroup_qC)

/-! ### Reality -/

/-- A quadratic form is real if it admits an anti-isometry. -/
def IsReal {A : Type*} [AddCommGroup A] (q : A → QZ) : Prop :=
  ∃ e : A ≃+ A, IsAntiIsometry q e

/-- A quadratic form is metabolic if it admits a Lagrangian subgroup. -/
def IsMetabolic {A : Type*} [AddCommGroup A] (q : A → QZ) : Prop :=
  ∃ L : AddSubgroup A, IsLagrangian q L

lemma isReal_iff_isometric_neg {A : Type*} [AddCommGroup A] (q : A → QZ) :
    IsReal q ↔ Isometric q (-q) := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, fun x => ?_⟩
    simp only [Pi.neg_apply]
    rw [he x, neg_neg]
  · rintro ⟨e, he⟩
    refine ⟨e, fun x => ?_⟩
    have h := he x
    simp only [Pi.neg_apply] at h
    exact neg_eq_iff_eq_neg.mp h

theorem B1_isReal : IsReal qB1 := (isReal_iff_isometric_neg qB1).mpr B1_real

theorem B2_isReal : IsReal qB2 := (isReal_iff_isometric_neg qB2).mpr B2_real

theorem C_not_isReal : ¬ IsReal qC := by
  rw [isReal_iff_isometric_neg]
  exact C_chiral

theorem C'_not_isReal : ¬ IsReal qC' := by
  rw [isReal_iff_isometric_neg]
  exact C'_chiral

def eD4 : D4Ty →+ D4Ty where
  toFun p := (p.2, p.1)
  map_zero' := rfl
  map_add' := by intro p q; rfl

noncomputable def eD4Equiv : D4Ty ≃+ D4Ty := AddEquiv.ofBijective eD4 (by decide)

lemma qD4_anti (x : D4Ty) : qD4 (eD4 x) = - qD4 x := by
  rw [qD4_formula (eD4 x), qD4_formula x]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  rw [QZ.neg_div_two_pow]
  rw [QZ.coe_div_two_pow_eq_iff (K := 4)]
  dsimp [eD4]
  decide +revert

theorem D4_real : IsReal qD4 := ⟨eD4Equiv, fun x => qD4_anti x⟩

def eR32 : R32Ty →+ R32Ty where
  toFun p := ((((p.1.val : ℤ) + (p.2.val : ℤ) : ℤ) : ZMod 4),
              (((2 * (p.1.val : ℤ) + 5 * (p.2.val : ℤ) : ℤ) : ZMod 8)))
  map_zero' := by decide
  map_add' := by
    intro p q
    apply Prod.ext
    · dsimp; decide +revert
    · dsimp; decide +revert

noncomputable def eR32Equiv : R32Ty ≃+ R32Ty := AddEquiv.ofBijective eR32 (by decide)

lemma qR32p_anti (x : R32Ty) : qR32p (eR32 x) = - qR32p x := by
  rw [qR32p_formula (eR32 x), qR32p_formula x]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  rw [QZ.neg_div_two_pow]
  rw [QZ.coe_div_two_pow_eq_iff (K := 4)]
  dsimp [eR32]
  decide +revert

lemma qR32m_anti (x : R32Ty) : qR32m (eR32 x) = - qR32m x := by
  rw [qR32m_formula (eR32 x), qR32m_formula x]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  rw [QZ.neg_div_two_pow]
  rw [QZ.coe_div_two_pow_eq_iff (K := 4)]
  dsimp [eR32]
  decide +revert

theorem R32p_real : IsReal qR32p := ⟨eR32Equiv, fun x => qR32p_anti x⟩

theorem R32m_real : IsReal qR32m := ⟨eR32Equiv, fun x => qR32m_anti x⟩

theorem Aplus_real : IsReal qAp := ⟨sigApEquiv, fun x => sigAp_anti x⟩

theorem Aminus_real : IsReal qAm := ⟨sigAmEquiv, fun x => sigAm_anti x⟩

/-! ### Phases of the ambient forms -/

theorem hasPhase_qB1Cp : HasPhase qB1Cp 4 := by
  have h : HasPhase (orth qB1 qC') (4 + 0) := hasPhase_orth hasPhase_qB1 hasPhase_qC'
  have h4 : (4 + 0 : ZMod 8) = 4 := by decide
  rw [h4] at h
  exact hasPhase_of_isometric isometric_orth_qB1_qC'_qB1Cp h

theorem hasPhase_qB2Cp : HasPhase qB2Cp 0 := by
  have h : HasPhase (orth qB2 qC') (0 + 0) := hasPhase_orth hasPhase_qB2 hasPhase_qC'
  have h0 : (0 + 0 : ZMod 8) = 0 := by decide
  rw [h0] at h
  exact hasPhase_of_isometric isometric_orth_qB2_qC'_qB2Cp h

theorem hasPhase_qAp : HasPhase qAp 4 := by
  have h : HasPhase (orth qB1 qC) (4 + 0) := hasPhase_orth hasPhase_qB1 hasPhase_qC_zero
  have h4 : (4 + 0 : ZMod 8) = 4 := by decide
  rw [h4] at h
  exact hasPhase_of_isometric isometric_orth_qB1_qC_qAp h

theorem hasPhase_qAm : HasPhase qAm 0 := by
  have h : HasPhase (orth qB2 qC) (0 + 0) := hasPhase_orth hasPhase_qB2 hasPhase_qC_zero
  have h0 : (0 + 0 : ZMod 8) = 0 := by decide
  rw [h0] at h
  exact hasPhase_of_isometric isometric_orth_qB2_qC_qAm h

/-! ### Transport of Lagrangians and metabolism -/

lemma polar_neg_apply {A : Type*} [AddCommGroup A] (q : A → QZ) (x y : A) :
    polar (-q) x y = - polar q x y := by
  simp only [polar, Pi.neg_apply]
  abel

lemma isLagrangian_neg {A : Type*} [AddCommGroup A] {q : A → QZ} {L : AddSubgroup A}
    (h : IsLagrangian q L) : IsLagrangian (-q) L := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simpa using h.1 x hx
  · intro x hx y hy
    rw [polar_neg_apply, h.2.1 x hx y hy, neg_zero]
  · intro x hx
    apply h.2.2 x
    intro y hy
    have h0 := hx y hy
    rw [polar_neg_apply] at h0
    exact neg_eq_zero.mp h0

lemma isLagrangian_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) {q : A → QZ} {q' : B → QZ} (he : ∀ x, q' (e x) = q x)
    {L : AddSubgroup A} (hL : IsLagrangian q L) :
    IsLagrangian q' (L.map e.toAddMonoidHom) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    rw [AddSubgroup.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    change q' (e x) = 0
    rw [he x, hL.1 x hx]
  · intro y1 hy1 y2 hy2
    rw [AddSubgroup.mem_map] at hy1 hy2
    obtain ⟨x1, hx1, rfl⟩ := hy1
    obtain ⟨x2, hx2, rfl⟩ := hy2
    change polar q' (e x1) (e x2) = 0
    have hp : polar q' (e x1) (e x2) = polar q x1 x2 := by
      simp only [polar, ← e.map_add, he x1, he x2, he (x1 + x2)]
    rw [hp, hL.2.1 x1 hx1 x2 hx2]
  · intro y hy
    have hmem : e.symm y ∈ L := by
      apply hL.2.2
      intro x hx
      have hy' := hy (e x) (AddSubgroup.mem_map.mpr ⟨x, hx, rfl⟩)
      change polar q' y (e x) = 0 at hy'
      have hp' : polar q' y (e x) = polar q (e.symm y) x := by
        have hyeq : y = e (e.symm y) := (e.apply_symm_apply y).symm
        calc polar q' y (e x) = polar q' (e (e.symm y)) (e x) :=
              congrArg (fun z => polar q' z (e x)) hyeq
          _ = polar q (e.symm y) x := by
              simp only [polar, ← e.map_add, he (e.symm y), he x, he (e.symm y + x)]
      rw [hp'] at hy'
      exact hy'
    exact AddSubgroup.mem_map.mpr ⟨e.symm y, hmem, e.apply_symm_apply y⟩

theorem C_metabolic : IsMetabolic qC := ⟨L, isLagrangian_L⟩

theorem C'_metabolic : IsMetabolic qC' := by
  obtain ⟨e, he⟩ := C'_iso_neg_C
  exact ⟨L.map e.toAddMonoidHom, isLagrangian_map e he (isLagrangian_neg isLagrangian_L)⟩

theorem qAp_not_iso_qAm : ¬ Isometric qAp qAm := by
  intro h
  have h1 : HasPhase qAp 4 := hasPhase_qAp
  have h2 : HasPhase qAp 0 := hasPhase_of_isometric (Isometric.symm' h) hasPhase_qAm
  exact absurd (hasPhase_unique isFiniteMetricGroup_qAp h1 h2) (by decide)

theorem qB1_not_iso_qB2 : ¬ Isometric qB1 qB2 := by
  intro h
  have h1 : HasPhase qB1 4 := hasPhase_qB1
  have h2 : HasPhase qB1 0 := hasPhase_of_isometric (Isometric.symm' h) hasPhase_qB2
  exact absurd (hasPhase_unique isFiniteMetricGroup_qB1 h1 h2) (by decide)

/-! ## Splitting failures at order 128 -/

/-- A non-degenerate splitting failure `A ≅ B ⊕ C`: `A` and `B` are real, `C` is chiral. -/
def SplittingFailure {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Fintype A] [Fintype B] [Fintype C] (qA : A → QZ) (qB : B → QZ) (qC : C → QZ) : Prop :=
  IsFiniteMetricGroup qA ∧ IsFiniteMetricGroup qB ∧ IsFiniteMetricGroup qC ∧
    IsReal qA ∧ IsReal qB ∧ ¬ IsReal qC ∧ Isometric (orth qB qC) qA

theorem failure_B1_C_Aplus : SplittingFailure qAp qB1 qC :=
  ⟨isFiniteMetricGroup_qAp, isFiniteMetricGroup_qB1, isFiniteMetricGroup_qC,
    Aplus_real, B1_isReal, C_not_isReal, isometric_orth_qB1_qC_qAp⟩

theorem failure_B1_C'_Aplus : SplittingFailure qAp qB1 qC' :=
  ⟨isFiniteMetricGroup_qAp, isFiniteMetricGroup_qB1, isFiniteMetricGroup_qC',
    Aplus_real, B1_isReal, C'_not_isReal, isometric_orth_qB1_qC'_qAp⟩

theorem failure_B2_C_Aminus : SplittingFailure qAm qB2 qC :=
  ⟨isFiniteMetricGroup_qAm, isFiniteMetricGroup_qB2, isFiniteMetricGroup_qC,
    Aminus_real, B2_isReal, C_not_isReal, isometric_orth_qB2_qC_qAm⟩

theorem failure_B2_C'_Aminus : SplittingFailure qAm qB2 qC' :=
  ⟨isFiniteMetricGroup_qAm, isFiniteMetricGroup_qB2, isFiniteMetricGroup_qC',
    Aminus_real, B2_isReal, C'_not_isReal, isometric_orth_qB2_qC'_qAm⟩

/-- The bundled data of the four order-128 failures and the ambient classes. -/
theorem q5min_order128_data :
    SplittingFailure qAp qB1 qC ∧ SplittingFailure qAp qB1 qC' ∧
    SplittingFailure qAm qB2 qC ∧ SplittingFailure qAm qB2 qC' ∧
    (¬ Isometric qAp qAm) ∧ HasPhase qAp 4 ∧ HasPhase qAm 0 ∧
    (¬ IsReal qC) ∧ (¬ IsReal qC') ∧ IsMetabolic qC ∧ IsMetabolic qC' ∧
    HasPhase qC 0 ∧ HasPhase qC' 0 ∧
    IsReal qD4 ∧ IsReal qR32p ∧ IsReal qR32m ∧
    Isometric (orth qD4 qR32p) qAp ∧ Isometric (orth qD4 qR32m) qAm ∧
    ¬ Isometric qB1 qB2 :=
  ⟨failure_B1_C_Aplus, failure_B1_C'_Aplus, failure_B2_C_Aminus, failure_B2_C'_Aminus,
    qAp_not_iso_qAm, hasPhase_qAp, hasPhase_qAm,
    C_not_isReal, C'_not_isReal, C_metabolic, C'_metabolic,
    hasPhase_qC_zero, hasPhase_qC', D4_real, R32p_real, R32m_real,
    isometric_orth_qD4_qR32p_qAp, isometric_orth_qD4_qR32m_qAm,
    qB1_not_iso_qB2⟩

end PaperA

namespace PaperA

/-! ## Subgroup formulation of failures -/

lemma IsQuadraticForm.polar_neg_left {A : Type*} [AddCommGroup A] {q : A → QZ}
    (hq : IsQuadraticForm q) (x y : A) : polar q (-x) y = - polar q x y := by
  have h2 : polar q (-x) y + polar q x y = 0 := by
    have h1 := hq.polar_add_left (-x) x y
    rw [neg_add_cancel, hq.polar_zero_left] at h1
    exact h1.symm
  exact eq_neg_of_add_eq_zero_left h2

def IsNonDegenerateOn {A : Type*} [AddCommGroup A] (q : A → QZ) (B : AddSubgroup A) : Prop :=
  ∀ x ∈ B, (∀ y ∈ B, polar q x y = 0) → x = 0

def orthCompl {A : Type*} [AddCommGroup A] (q : A → QZ) (hq : IsQuadraticForm q)
    (B : AddSubgroup A) : AddSubgroup A where
  carrier := {x | ∀ b ∈ B, polar q x b = 0}
  zero_mem' := by intro b _; exact hq.polar_zero_left b
  add_mem' := by
    intro x y hx hy b hb
    rw [hq.polar_add_left, hx b hb, hy b hb, add_zero]
  neg_mem' := by
    intro x hx b hb
    rw [hq.polar_neg_left, hx b hb, neg_zero]

def IsFailureSubgroup {A : Type*} [AddCommGroup A] [Fintype A] (q : A → QZ)
    (hq : IsFiniteMetricGroup q) (B : AddSubgroup A) : Prop :=
  IsNonDegenerateOn q B ∧ IsReal (fun b : B => q b.1) ∧ IsReal q ∧
    ¬ IsReal (fun c : orthCompl q hq.1 B => q c.1)

def fstSub (B C : Type*) [AddCommGroup B] [AddCommGroup C] : AddSubgroup (B × C) where
  carrier := {p | p.2 = 0}
  zero_mem' := rfl
  add_mem' := by
    intro x y hx hy
    change x.2 = 0 at hx
    change y.2 = 0 at hy
    change x.2 + y.2 = 0
    rw [hx, hy, add_zero]
  neg_mem' := by
    intro x hx
    change x.2 = 0 at hx
    change -x.2 = 0
    rw [hx, neg_zero]

def sndSub (B C : Type*) [AddCommGroup B] [AddCommGroup C] : AddSubgroup (B × C) where
  carrier := {p | p.1 = 0}
  zero_mem' := rfl
  add_mem' := by
    intro x y hx hy
    change x.1 = 0 at hx
    change y.1 = 0 at hy
    change x.1 + y.1 = 0
    rw [hx, hy, add_zero]
  neg_mem' := by
    intro x hx
    change x.1 = 0 at hx
    change -x.1 = 0
    rw [hx, neg_zero]

theorem exists_failureSubgroup_of_isometric
    {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Fintype A] [Fintype B] [Fintype C]
    {qA : A → QZ} {qB : B → QZ} {qC : C → QZ}
    (hA : IsFiniteMetricGroup qA) (hB : IsFiniteMetricGroup qB) (hC : IsFiniteMetricGroup qC)
    (hrealA : IsReal qA) (hrealB : IsReal qB) (hchiralC : ¬ IsReal qC)
    (e : B × C ≃+ A) (he : ∀ p, qA (e p) = orth qB qC p) :
    ∃ B' : AddSubgroup A, IsFailureSubgroup qA hA B' ∧ Fintype.card B' = Fintype.card B := by
  classical
  let B0 := fstSub B C
  let C0 := sndSub B C
  let Bsub : AddSubgroup A := B0.map e.toAddMonoidHom
  let Csub : AddSubgroup A := C0.map e.toAddMonoidHom
  have hBsub_mem : ∀ x : A, x ∈ Bsub ↔ ∃ b : B, x = e (b, 0) := by
    intro x
    constructor
    · intro hx
      rw [AddSubgroup.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      have hp2 : p.2 = 0 := hp
      refine ⟨p.1, ?_⟩
      change e p = e (p.1, 0)
      rw [show p = (p.1, 0) from Prod.ext rfl hp2]
    · rintro ⟨b, rfl⟩
      rw [AddSubgroup.mem_map]
      exact ⟨(b, 0), by simp [B0, fstSub], rfl⟩
  have hCsub_mem : ∀ x : A, x ∈ Csub ↔ ∃ c : C, x = e (0, c) := by
    intro x
    constructor
    · intro hx
      rw [AddSubgroup.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      have hp1 : p.1 = 0 := hp
      refine ⟨p.2, ?_⟩
      change e p = e (0, p.2)
      rw [show p = (0, p.2) from Prod.ext hp1 rfl]
    · rintro ⟨c, rfl⟩
      rw [AddSubgroup.mem_map]
      exact ⟨(0, c), by simp [C0, sndSub], rfl⟩
  have hBnd : IsNonDegenerateOn qA Bsub := by
    intro x hx hxorth
    obtain ⟨b, rfl⟩ := (hBsub_mem x).mp hx
    have hb0 : b = 0 := by
      apply hB.2 b
      intro b'
      have hmem : e (b', 0) ∈ Bsub := (hBsub_mem _).mpr ⟨b', rfl⟩
      have h0 := hxorth (e (b', 0)) hmem
      have hp : polar qA (e (b, 0)) (e (b', 0)) = polar qB b b' := by
        have h1 : polar qA (e (b, 0)) (e (b', 0)) =
            polar (orth qB qC) (b, 0) (b', 0) := by
          simp only [polar, ← e.map_add, he (b, 0), he (b', 0), he ((b, 0) + (b', 0))]
        rw [h1, polar_orth, hC.1.polar_zero_left 0, add_zero]
      rwa [hp] at h0
    rw [hb0]
    simp
  let eB : B →+ Bsub :=
    { toFun := fun b => ⟨e (b, 0), (hBsub_mem _).mpr ⟨b, rfl⟩⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := by
        intro b1 b2
        apply Subtype.ext
        change e (b1 + b2, 0) = e (b1, 0) + e (b2, 0)
        have h : ((b1, 0) : B × C) + (b2, 0) = (b1 + b2, 0) := by
          apply Prod.ext <;> simp
        rw [← h]
        exact e.map_add (b1, 0) (b2, 0) }
  have heB_bij : Function.Bijective eB := by
    constructor
    · intro b1 b2 h
      have h' : e (b1, 0) = e (b2, 0) := congrArg Subtype.val h
      have h'' := e.injective h'
      exact (Prod.ext_iff.mp h'').1
    · intro x
      obtain ⟨b, hb⟩ := (hBsub_mem x.1).mp x.2
      refine ⟨b, ?_⟩
      apply Subtype.ext
      exact hb.symm
  let eBEquiv : B ≃+ Bsub := AddEquiv.ofBijective eB heB_bij
  have hqB_eB : ∀ b : B, qA (eBEquiv b).1 = qB b := by
    intro b
    change qA (e (b, 0)) = qB b
    rw [he (b, 0)]
    simp [orth, hC.1.map_zero]
  have hBreal : IsReal (fun x : Bsub => qA x.1) := by
    obtain ⟨σ, hσ⟩ := hrealB
    have hqB_any : ∀ x : Bsub, qA x.1 = qB (eBEquiv.symm x) := by
      intro x
      have := hqB_eB (eBEquiv.symm x)
      simpa using this
    refine ⟨eBEquiv.symm.trans (σ.trans eBEquiv), fun x => ?_⟩
    change qA ((eBEquiv (σ (eBEquiv.symm x))).1) = - qA x.1
    rw [hqB_eB, hσ, ← hqB_any x]
  have hCsub_orth : ∀ x : A, x ∈ orthCompl qA hA.1 Bsub ↔ x ∈ Csub := by
    intro x
    constructor
    · intro hx
      have hxorth : ∀ y ∈ Bsub, polar qA x y = 0 := hx
      have hx1 : (e.symm x).1 = 0 := by
        apply hB.2
        intro b'
        have hmem : e (b', 0) ∈ Bsub := (hBsub_mem _).mpr ⟨b', rfl⟩
        have h0 := hxorth (e (b', 0)) hmem
        have hdec : x = e (e.symm x) := (e.apply_symm_apply x).symm
        rw [hdec] at h0
        have hp : polar qA (e (e.symm x)) (e (b', 0)) = polar qB (e.symm x).1 b' := by
          have h1 : polar qA (e (e.symm x)) (e (b', 0)) =
              polar (orth qB qC) (e.symm x) (b', 0) := by
            simp only [polar, ← e.map_add, he (e.symm x), he (b', 0),
              he (e.symm x + (b', 0))]
          rw [h1, polar_orth]
          simp [hC.1.polar_zero_right]
        rwa [hp] at h0
      have hxpair : e.symm x = (0, (e.symm x).2) := Prod.ext hx1 rfl
      exact (hCsub_mem x).mpr ⟨(e.symm x).2,
        (e.apply_symm_apply x).symm.trans (congrArg e hxpair)⟩
    · intro hx y hy
      obtain ⟨c, rfl⟩ := (hCsub_mem x).mp hx
      obtain ⟨b, rfl⟩ := (hBsub_mem y).mp hy
      have h1 : polar qA (e (0, c)) (e (b, 0)) =
          polar (orth qB qC) (0, c) (b, 0) := by
        simp only [polar, ← e.map_add, he (0, c), he (b, 0), he ((0, c) + (b, 0))]
      rw [h1, polar_orth]
      simp [hB.1.polar_zero_left, hC.1.polar_zero_right]
  let eCfun : C →+ orthCompl qA hA.1 Bsub :=
    { toFun := fun c => ⟨e (0, c), (hCsub_orth _).mpr ((hCsub_mem _).mpr ⟨c, rfl⟩)⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := by
        intro c1 c2
        apply Subtype.ext
        change e (0, c1 + c2) = e (0, c1) + e (0, c2)
        have h : ((0, c1) : B × C) + (0, c2) = (0, c1 + c2) := by
          apply Prod.ext <;> simp
        rw [← h]
        exact e.map_add (0, c1) (0, c2) }
  have heC_bij : Function.Bijective eCfun := by
    constructor
    · intro c1 c2 h
      have h' : e (0, c1) = e (0, c2) := congrArg Subtype.val h
      have h'' := e.injective h'
      exact (Prod.ext_iff.mp h'').2
    · intro x
      have hxC : x.1 ∈ Csub := (hCsub_orth x.1).mp x.2
      obtain ⟨c, hc⟩ := (hCsub_mem x.1).mp hxC
      refine ⟨c, ?_⟩
      apply Subtype.ext
      exact hc.symm
  let eCEquiv : C ≃+ orthCompl qA hA.1 Bsub := AddEquiv.ofBijective eCfun heC_bij
  have hqC_eC : ∀ c : C, qA (eCEquiv c).1 = qC c := by
    intro c
    change qA (e (0, c)) = qC c
    rw [he (0, c)]
    simp [orth, hB.1.map_zero]
  have hCchiral : ¬ IsReal (fun x : orthCompl qA hA.1 Bsub => qA x.1) := by
    intro h
    apply hchiralC
    obtain ⟨σ, hσ⟩ := h
    have hqC_any : ∀ x : orthCompl qA hA.1 Bsub, qC (eCEquiv.symm x) = qA x.1 := by
      intro x
      simpa using (hqC_eC (eCEquiv.symm x)).symm
    refine ⟨eCEquiv.trans (σ.trans eCEquiv.symm), fun c => ?_⟩
    change qC (eCEquiv.symm (σ (eCEquiv c))) = - qC c
    rw [hqC_any (σ (eCEquiv c))]
    have h1 := hσ (eCEquiv c)
    change qA (σ (eCEquiv c)).1 = - qA (eCEquiv c).1 at h1
    rw [h1, ← hqC_eC c]
  refine ⟨Bsub, ⟨hBnd, hBreal, hrealA, hCchiral⟩, ?_⟩
  exact (Fintype.card_congr eBEquiv.toEquiv).symm

theorem failureSubgroup_B1_C_Aplus :
    ∃ B : AddSubgroup ATy, IsFailureSubgroup qAp isFiniteMetricGroup_qAp B ∧ Fintype.card B = 8 := by
  obtain ⟨e, he⟩ := isometric_orth_qB1_qC_qAp
  obtain ⟨B, hB, hcard⟩ := exists_failureSubgroup_of_isometric isFiniteMetricGroup_qAp
    isFiniteMetricGroup_qB1 isFiniteMetricGroup_qC Aplus_real B1_isReal C_not_isReal e he
  refine ⟨B, hB, ?_⟩
  rw [hcard, Fintype.card_prod]
  simp [ZMod.card]

theorem failureSubgroup_B1_C'_Aplus :
    ∃ B : AddSubgroup ATy, IsFailureSubgroup qAp isFiniteMetricGroup_qAp B ∧ Fintype.card B = 8 := by
  obtain ⟨e, he⟩ := isometric_orth_qB1_qC'_qAp
  obtain ⟨B, hB, hcard⟩ := exists_failureSubgroup_of_isometric isFiniteMetricGroup_qAp
    isFiniteMetricGroup_qB1 isFiniteMetricGroup_qC' Aplus_real B1_isReal C'_not_isReal e he
  refine ⟨B, hB, ?_⟩
  rw [hcard, Fintype.card_prod]
  simp [ZMod.card]

theorem failureSubgroup_B2_C_Aminus :
    ∃ B : AddSubgroup ATy, IsFailureSubgroup qAm isFiniteMetricGroup_qAm B ∧ Fintype.card B = 8 := by
  obtain ⟨e, he⟩ := isometric_orth_qB2_qC_qAm
  obtain ⟨B, hB, hcard⟩ := exists_failureSubgroup_of_isometric isFiniteMetricGroup_qAm
    isFiniteMetricGroup_qB2 isFiniteMetricGroup_qC Aminus_real B2_isReal C_not_isReal e he
  refine ⟨B, hB, ?_⟩
  rw [hcard, Fintype.card_prod]
  simp [ZMod.card]

theorem failureSubgroup_B2_C'_Aminus :
    ∃ B : AddSubgroup ATy, IsFailureSubgroup qAm isFiniteMetricGroup_qAm B ∧ Fintype.card B = 8 := by
  obtain ⟨e, he⟩ := isometric_orth_qB2_qC'_qAm
  obtain ⟨B, hB, hcard⟩ := exists_failureSubgroup_of_isometric isFiniteMetricGroup_qAm
    isFiniteMetricGroup_qB2 isFiniteMetricGroup_qC' Aminus_real B2_isReal C'_not_isReal e he
  refine ⟨B, hB, ?_⟩
  rw [hcard, Fintype.card_prod]
  simp [ZMod.card]

theorem q5min_subgroup_failures :
    (∃ B : AddSubgroup ATy, IsFailureSubgroup qAp isFiniteMetricGroup_qAp B ∧ Fintype.card B = 8) ∧
    (∃ B : AddSubgroup ATy, IsFailureSubgroup qAp isFiniteMetricGroup_qAp B ∧ Fintype.card B = 8) ∧
    (∃ B : AddSubgroup ATy, IsFailureSubgroup qAm isFiniteMetricGroup_qAm B ∧ Fintype.card B = 8) ∧
    (∃ B : AddSubgroup ATy, IsFailureSubgroup qAm isFiniteMetricGroup_qAm B ∧ Fintype.card B = 8) :=
  ⟨failureSubgroup_B1_C_Aplus, failureSubgroup_B1_C'_Aplus,
    failureSubgroup_B2_C_Aminus, failureSubgroup_B2_C'_Aminus⟩

end PaperA

#print axioms PaperA.q5min_order128_data
#print axioms PaperA.failure_B1_C_Aplus
#print axioms PaperA.failure_B1_C'_Aplus
#print axioms PaperA.failure_B2_C_Aminus
#print axioms PaperA.failure_B2_C'_Aminus
#print axioms PaperA.Aplus_real
#print axioms PaperA.Aminus_real
#print axioms PaperA.C_chiral
#print axioms PaperA.C'_chiral
#print axioms PaperA.C_metabolic
#print axioms PaperA.C'_metabolic
#print axioms PaperA.hasPhase_qAp
#print axioms PaperA.hasPhase_qAm
#print axioms PaperA.hasPhase_qC_zero
#print axioms PaperA.hasPhase_qC'
#print axioms PaperA.qAp_not_iso_qAm
#print axioms PaperA.qB1_not_iso_qB2
#print axioms PaperA.isometric_orth_qD4_qR32p_qAp
#print axioms PaperA.isometric_orth_qD4_qR32m_qAm
#print axioms PaperA.q5min_subgroup_failures
#print axioms PaperA.exists_failureSubgroup_of_isometric


namespace PaperA

/-! ## Paper 2, Theorem 2.2: failures and their minimal order -/

/-- A *failure*: a non-degenerate subgroup `B ≤ A` of a finite metric group `(A,q)`
such that `A` and `B` are real and `C = B^⊥` is chiral. -/
def IsFailure {A : Type*} [AddCommGroup A] [Fintype A] (q : A → QZ) (hq : IsQuadraticForm q)
    (B : AddSubgroup A) : Prop :=
  IsFiniteMetricGroup q ∧ IsNonDegenerateOn q B ∧ IsReal (fun b : B => q b.1) ∧
    IsReal q ∧ ¬ IsReal (fun c : orthCompl q hq B => q c.1)

lemma isFailure_of_isFailureSubgroup {A : Type*} [AddCommGroup A] [Fintype A]
    {q : A → QZ} {hq : IsFiniteMetricGroup q} {B : AddSubgroup A}
    (h : IsFailureSubgroup q hq B) : IsFailure q hq.1 B :=
  ⟨hq, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Explicit failure at order 128 with `|B| = 8`: the existence half of Theorem 2.2. -/
theorem exists_failure_order128 :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A) (q : A → QZ) (hq : IsQuadraticForm q)
      (B : AddSubgroup A), IsFailure q hq B ∧ Fintype.card A = 128 ∧
        Fintype.card B = 8 := by
  obtain ⟨B, hB, hcard⟩ := failureSubgroup_B1_C_Aplus
  refine ⟨ATy, inferInstance, inferInstance, qAp, isFiniteMetricGroup_qAp.1, B,
    isFailure_of_isFailureSubgroup hB, ?_, hcard⟩
  simp [ATy, ZMod.card]

/-- Isometry of ordered pairs `(B, C)`. -/
def PairIso {B C B' C' : Type*} [AddCommGroup B] [AddCommGroup C] [AddCommGroup B']
    [AddCommGroup C'] (qB : B → QZ) (qC : C → QZ) (qB' : B' → QZ) (qC' : C' → QZ) : Prop :=
  Isometric qB qB' ∧ Isometric qC qC'

/-- The four ordered pairs `(B_i, C_j)` of Theorem 2.2 are pairwise non-isometric. -/
theorem four_ordered_types_distinct :
    ¬ PairIso qB1 qC qB2 qC ∧ ¬ PairIso qB1 qC qB1 qC' ∧
    ¬ PairIso qB1 qC qB2 qC' ∧ ¬ PairIso qB2 qC qB1 qC' ∧
    ¬ PairIso qB2 qC qB2 qC' ∧ ¬ PairIso qB1 qC' qB2 qC' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hB, -⟩; exact qB1_not_iso_qB2 hB
  · rintro ⟨-, hC⟩; exact C_not_iso_C' hC
  · rintro ⟨hB, -⟩; exact qB1_not_iso_qB2 hB
  · rintro ⟨-, hC⟩; exact C_not_iso_C' hC
  · rintro ⟨-, hC⟩; exact C_not_iso_C' hC
  · rintro ⟨hB, -⟩; exact qB1_not_iso_qB2 hB

/-- The explicit order-128 data of Theorem 2.2 (cards, failures, separations, phases). -/
theorem theorem22_explicit_data :
    SplittingFailure qAp qB1 qC ∧ SplittingFailure qAp qB1 qC' ∧
    SplittingFailure qAm qB2 qC ∧ SplittingFailure qAm qB2 qC' ∧
    ¬ Isometric qB1 qB2 ∧ ¬ Isometric qC qC' ∧ ¬ Isometric qAp qAm ∧
    HasPhase qAp 4 ∧ HasPhase qAm 0 ∧
    Fintype.card ATy = 128 ∧ Fintype.card B2Ty = 8 ∧ Fintype.card CTy = 16 := by
  refine ⟨failure_B1_C_Aplus, failure_B1_C'_Aplus, failure_B2_C_Aminus,
    failure_B2_C'_Aminus, qB1_not_iso_qB2, C_not_iso_C', qAp_not_iso_qAm,
    hasPhase_qAp, hasPhase_qAm, ?_, ?_, ?_⟩ <;> simp [ATy, B2Ty, CTy, ZMod.card]

/-- **Theorem 2.2 (minimal failure order 128): full statement as a proposition.**

* every failure has `|A| ≥ 128`, `|B| ≥ 8` and `|C| ≥ 16`;
* at order `128`, `(B, C)` is isometric to one of the four ordered pairs
  `(B₁, C), (B₁, C'), (B₂, C), (B₂, C')` and the ambient form is isometric to
  `A₊` or `A₋`;
* the four ordered pairs are realised by failures and are pairwise
  non-isometric, and `A₊ ≇ A₋`. -/
def Theorem22_minimal_failure_order128_statement : Prop :=
  (∀ {A : Type} [AddCommGroup A] [Fintype A] (q : A → QZ) (hq : IsQuadraticForm q)
      (B : AddSubgroup A), IsFailure q hq B →
      128 ≤ Fintype.card A ∧ 8 ≤ Fintype.card B ∧
        16 ≤ Fintype.card (orthCompl q hq B)) ∧
  (∀ {A : Type} [AddCommGroup A] [Fintype A] (q : A → QZ) (hq : IsQuadraticForm q)
      (B : AddSubgroup A), IsFailure q hq B → Fintype.card A = 128 →
      Fintype.card B = 8 ∧ Fintype.card (orthCompl q hq B) = 16 ∧
      (Isometric (fun b : B => q b.1) qB1 ∨ Isometric (fun b : B => q b.1) qB2) ∧
      (Isometric (fun c : orthCompl q hq B => q c.1) qC ∨
        Isometric (fun c : orthCompl q hq B => q c.1) qC') ∧
      (Isometric q qAp ∨ Isometric q qAm)) ∧
  SplittingFailure qAp qB1 qC ∧ SplittingFailure qAp qB1 qC' ∧
  SplittingFailure qAm qB2 qC ∧ SplittingFailure qAm qB2 qC' ∧
  ¬ PairIso qB1 qC qB2 qC ∧ ¬ PairIso qB1 qC qB1 qC' ∧
  ¬ PairIso qB1 qC qB2 qC' ∧ ¬ PairIso qB2 qC qB1 qC' ∧
  ¬ PairIso qB2 qC qB2 qC' ∧ ¬ PairIso qB1 qC' qB2 qC' ∧
  ¬ Isometric qAp qAm

end PaperA

/-! ## Axiom audit (new declarations) -/

#print axioms PaperA.exists_failure_order128
#print axioms PaperA.four_ordered_types_distinct
#print axioms PaperA.theorem22_explicit_data
#print axioms PaperA.Theorem22_minimal_failure_order128_statement
#print axioms PaperA.q5min_order128_data
#print axioms PaperA.failureSubgroup_B1_C_Aplus


namespace PaperA

/-! ## Orthogonal splitting and the cardinality of `B^⊥` (from `PaperA_Q5CritPrime`) -/

/-! ## The character `x ↦ (y ↦ exp(2πi b(x,y)))` -/

section Characters

variable {A : Type*} [AddCommGroup A]

/-- `AddCircle.toCircle x = 1` iff `x = 0`. -/
lemma toCircle_eq_one_iff (x : QZ) : AddCircle.toCircle x = 1 ↔ x = 0 := by
  constructor
  · intro h
    apply AddCircle.injective_toCircle (by norm_num : (1 : ℝ) ≠ 0)
    rw [h]
    simp
  · rintro rfl
    simp

/-- The character of `B` attached to `a ∈ A` via the polar form. -/
noncomputable def polarChar {q : A → QZ} (hq : IsQuadraticForm q) (B : AddSubgroup A)
    (a : A) : AddChar B ℂ where
  toFun := fun b => ((AddCircle.toCircle (polar q a b.1) : Circle) : ℂ)
  map_zero_eq_one' := by
    simp [hq.polar_zero_right]
  map_add_eq_mul' := by
    intro b₁ b₂
    simp [hq.polar_add_right, AddCircle.toCircle_add, Circle.coe_mul]

lemma polarChar_apply {q : A → QZ} (hq : IsQuadraticForm q) (B : AddSubgroup A) (a : A)
    (b : B) :
    polarChar hq B a b = ((AddCircle.toCircle (polar q a b.1) : Circle) : ℂ) := rfl

lemma polarChar_eq_zero_iff {q : A → QZ} (hq : IsQuadraticForm q) (B : AddSubgroup A) (a : A) :
    polarChar hq B a = 0 ↔ ∀ b ∈ B, polar q a b = 0 := by
  constructor
  · intro h b hb
    have h1 := DFunLike.congr_fun h ⟨b, hb⟩
    rw [polarChar_apply] at h1
    simp only [AddChar.zero_apply] at h1
    have h2 : AddCircle.toCircle (polar q a b) = 1 := by
      apply Subtype.ext
      simpa using h1
    exact (toCircle_eq_one_iff _).mp h2
  · intro h
    ext b
    rw [polarChar_apply]
    have h0 : polar q a b.1 = 0 := h b.1 b.2
    rw [h0]
    simp

/-- The map `a ↦ polarChar q B a` is an additive homomorphism into the dual group. -/
noncomputable def polarCharHom {q : A → QZ} (hq : IsQuadraticForm q) (B : AddSubgroup A) :
    A →+ AddChar B ℂ where
  toFun := polarChar hq B
  map_zero' := by
    ext b
    rw [polarChar_apply]
    simp [hq.polar_zero_left]
  map_add' := by
    intro a₁ a₂
    ext b
    simp [polarChar_apply, hq.polar_add_left, AddCircle.toCircle_add, Circle.coe_mul]

end Characters

section OrthogonalSplitting

variable {A : Type*} [AddCommGroup A]

lemma mem_orthCompl_iff {q : A → QZ} {hq : IsQuadraticForm q} {B : AddSubgroup A} {x : A} :
    x ∈ orthCompl q hq B ↔ ∀ b ∈ B, polar q x b = 0 := Iff.rfl

lemma disjoint_orthCompl {q : A → QZ} (hq : IsQuadraticForm q) {B : AddSubgroup A}
    (hB : IsNonDegenerateOn q B) : Disjoint B (orthCompl q hq B) := by
  rw [disjoint_iff_inf_le]
  intro x hx
  have hxB : x ∈ B := (AddSubgroup.mem_inf.mp hx).1
  have hxC : x ∈ orthCompl q hq B := (AddSubgroup.mem_inf.mp hx).2
  have hzero : x = 0 := by
    apply hB x hxB
    intro y hy
    exact hxC y hy
  exact AddSubgroup.mem_bot.mpr hzero

lemma orth_orthCompl {q : A → QZ} (hq : IsQuadraticForm q) {B : AddSubgroup A} {x y : A}
    (hx : x ∈ B) (hy : y ∈ orthCompl q hq B) : polar q x y = 0 := by
  rw [hq.polar_symm]
  exact hy x hx

/-- **Orthogonal splitting.** If `B ≤ A` is non-degenerate for the polar form, then
`A = B ⊕ B^⊥` and the decomposition is orthogonal. -/
theorem sup_orthCompl {q : A → QZ} (hq : IsQuadraticForm q) [Fintype A] {B : AddSubgroup A}
    (hB : IsNonDegenerateOn q B) :
    B ⊔ orthCompl q hq B = ⊤ := by
  classical
  -- the restriction of `polarCharHom` to `B` is injective
  let res : B →+ AddChar B ℂ := (polarCharHom hq B).comp B.subtype
  have hres_inj : Function.Injective res := by
    intro b₁ b₂ h
    have h1 : res (b₁ - b₂) = 0 := by
      rw [map_sub, h, sub_self]
    have h2 : polarChar hq B (b₁ - b₂).1 = 0 := h1
    have h3 : ∀ y ∈ B, polar q (b₁ - b₂).1 y = 0 := (polarChar_eq_zero_iff hq B _).mp h2
    have hzero : (b₁ - b₂).1 = 0 := hB (b₁ - b₂).1 (b₁ - b₂).2 h3
    have : b₁ - b₂ = 0 := Subtype.ext hzero
    exact sub_eq_zero.mp this
  have hcard : Fintype.card B = Fintype.card (AddChar B ℂ) :=
    (AddChar.card_eq (α := B)).symm
  have hbij : Function.Bijective res :=
    (Fintype.bijective_iff_injective_and_card res).mpr ⟨hres_inj, hcard⟩
  rw [eq_top_iff]
  intro a _
  obtain ⟨b, hb⟩ := hbij.2 (polarChar hq B a)
  have hmem : a - b.1 ∈ orthCompl q hq B := by
    rw [mem_orthCompl_iff]
    intro y hy
    have h1 : polarChar hq B b.1 ⟨y, hy⟩ = polarChar hq B a ⟨y, hy⟩ := by
      have h := congrArg (fun χ : AddChar B ℂ => χ ⟨y, hy⟩) hb
      simpa [res, polarCharHom] using h
    have h2 : AddCircle.toCircle (polar q b.1 y) = AddCircle.toCircle (polar q a y) := by
      apply Subtype.ext
      simpa [polarChar] using h1
    have h3 : polar q b.1 y = polar q a y :=
      AddCircle.injective_toCircle (by norm_num : (1 : ℝ) ≠ 0) h2
    have h4 : polar q (a - b.1) y = polar q a y - polar q b.1 y := by
      rw [sub_eq_add_neg, hq.polar_add_left, hq.polar_neg_left]
      abel
    rw [h4, h3, sub_self]
  have hdecomp : a = b.1 + (a - b.1) := by abel
  rw [hdecomp]
  exact AddSubgroup.mem_sup.mpr ⟨b.1, b.2, a - b.1, hmem, rfl⟩

/-- The additive equivalence `B × B^⊥ ≃+ A`, `(b,c) ↦ b + c`. -/
noncomputable def orthSplitEquiv {q : A → QZ} (hq : IsQuadraticForm q) [Fintype A]
    {B : AddSubgroup A} (hB : IsNonDegenerateOn q B) :
    B × orthCompl q hq B ≃+ A := by
  classical
  let f : B × orthCompl q hq B →+ A :=
    { toFun := fun p => p.1.1 + p.2.1
      map_zero' := by simp
      map_add' := by
        intro p r
        change (p.1.1 + r.1.1) + (p.2.1 + r.2.1) = p.1.1 + p.2.1 + (r.1.1 + r.2.1)
        abel }
  have hf_inj : Function.Injective f := by
    intro p r hpr
    have hmem : p.1.1 - r.1.1 ∈ B := B.sub_mem p.1.2 r.1.2
    have hmem' : p.1.1 - r.1.1 ∈ orthCompl q hq B := by
      have hrw : p.1.1 - r.1.1 = r.2.1 - p.2.1 := by
        have h := hpr
        simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
        have h' := congrArg (fun t => t - r.1.1 - p.2.1) h
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h'
      rw [hrw]
      exact (orthCompl q hq B).sub_mem r.2.2 p.2.2
    have hzero : p.1.1 - r.1.1 = 0 := by
      have h := (disjoint_iff_inf_le.mp (disjoint_orthCompl hq hB))
        (AddSubgroup.mem_inf.mpr ⟨hmem, hmem'⟩)
      exact AddSubgroup.mem_bot.mp h
    have h1 : p.1 = r.1 := by
      apply Subtype.ext
      exact sub_eq_zero.mp hzero
    have h2 : p.2 = r.2 := by
      apply Subtype.ext
      have h := hpr
      simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
      rw [h1] at h
      exact add_left_cancel h
    exact Prod.ext h1 h2
  have hf_surj : Function.Surjective f := by
    intro a
    have ha : a ∈ B ⊔ orthCompl q hq B := by rw [sup_orthCompl hq hB]; trivial
    obtain ⟨x, hx, y, hy, hxy⟩ := AddSubgroup.mem_sup.mp ha
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), hxy⟩
  exact AddEquiv.ofBijective f ⟨hf_inj, hf_surj⟩

lemma q_orthSplitEquiv {q : A → QZ} (hq : IsQuadraticForm q) [Fintype A]
    {B : AddSubgroup A} (hB : IsNonDegenerateOn q B) (p : B × orthCompl q hq B) :
    q (orthSplitEquiv hq hB p) = q p.1.1 + q p.2.1 := by
  change q (p.1.1 + p.2.1) = q p.1.1 + q p.2.1
  rw [hq.quad_add, orth_orthCompl hq p.1.2 p.2.2, add_zero]

end OrthogonalSplitting

/-- **Cardinality of the orthogonal complement.** For a finite metric group `(A,q)` and a
non-degenerate subgroup `B ≤ A`, `|A| = |B| · |B^⊥|`. -/
theorem card_eq_card_mul_card_orthCompl {A : Type*} [AddCommGroup A] [Fintype A]
    {q : A → QZ} (hq : IsFiniteMetricGroup q) {B : AddSubgroup A}
    (hB : IsNonDegenerateOn q B) :
    Fintype.card A = Fintype.card B * Fintype.card (orthCompl q hq.1 B) := by
  have e := orthSplitEquiv (q := q) hq.1 hB
  calc Fintype.card A = Fintype.card (B × orthCompl q hq.1 B) :=
        (Fintype.card_congr e.toEquiv).symm
    _ = Fintype.card B * Fintype.card (orthCompl q hq.1 B) := Fintype.card_prod _ _

/-- **Theorem 2.2, existence half with all three defect orders:** there is a failure at
order `128` with `|B| = 8` and `|C| = 16`. -/
theorem exists_failure_order128_full :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A) (q : A → QZ) (hq : IsQuadraticForm q)
      (B : AddSubgroup A), IsFailure q hq B ∧ Fintype.card A = 128 ∧
        Fintype.card B = 8 ∧ Fintype.card (orthCompl q hq B) = 16 := by
  obtain ⟨B, hB, hcard⟩ := failureSubgroup_B1_C_Aplus
  have hA : Fintype.card ATy = 128 := by simp [ATy, ZMod.card]
  have hC : Fintype.card (orthCompl qAp isFiniteMetricGroup_qAp.1 B) = 16 := by
    have h := card_eq_card_mul_card_orthCompl isFiniteMetricGroup_qAp hB.1
    rw [hA, hcard] at h
    omega
  exact ⟨ATy, inferInstance, inferInstance, qAp, isFiniteMetricGroup_qAp.1, B,
    isFailure_of_isFailureSubgroup hB, hA, hcard, hC⟩

end PaperA

#print axioms PaperA.card_eq_card_mul_card_orthCompl
#print axioms PaperA.exists_failure_order128_full
#print axioms PaperA.orthSplitEquiv
