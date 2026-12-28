/-
  Paper A, §7 "Completeness": non-completeness of the power-of-two sequence.

  The sentence formalised here is the last sentence of §7 ("Completeness"):
  the forms O(3,2,1) and O(3,2,2) on Z/9 (q_u(x) = u x^2 / 9, u = 1,2) are
  non-isometric, metabolic, and have sigma_k = 0 for all k >= 0, i.e. all
  higher Gauss sums tau_{2^k}(q_u) are positive real (in fact equal to 3).

  Self-contained (imports Mathlib only); definitions and proofs reused verbatim
  from the committed PaperA files are marked by their source.
-/
import Mathlib

set_option linter.unusedSectionVars false

open scoped BigOperators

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

end Quadratic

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

/-- Two forms are isometric if an additive equivalence identifies them. -/
def Isometric {A B : Type*} [AddCommGroup A] [AddCommGroup B] (q : A → QZ) (q' : B → QZ) : Prop :=
  ∃ e : A ≃+ B, ∀ x, q' (e x) = q x

/-- A Lagrangian subgroup: totally isotropic and maximal. -/
def IsLagrangian {A : Type*} [AddCommGroup A] (q : A → QZ) (L : AddSubgroup A) : Prop :=
  (∀ x ∈ L, q x = 0) ∧ (∀ x ∈ L, ∀ y ∈ L, polar q x y = 0) ∧
    (∀ x : A, (∀ y ∈ L, polar q x y = 0) → x ∈ L)

/-- A form is metabolic if it admits a Lagrangian subgroup. -/
def Metabolic {A : Type*} [AddCommGroup A] (q : A → QZ) : Prop :=
  ∃ L : AddSubgroup A, IsLagrangian q L

/-- The (unnormalised) Gauss sum `G(q) = ∑_{a ∈ A} exp(2πi q(a))`. -/
noncomputable def gaussSum {A : Type*} [AddCommGroup A] [Fintype A] (q : A → QZ) : ℂ :=
  ∑ a : A, cexp (q a)

/-- The unnormalised higher Gauss sum `τ_{2^k}(q) = ∑_{a∈A} exp(2πi 2^k q(a))`. -/
noncomputable def tau2pow {A : Type*} [AddCommGroup A] [Fintype A] (k : ℕ) (q : A → QZ) : ℂ :=
  ∑ a : A, cexp ((2 ^ k : ℕ) • q a)

/-- `ζ₈ = exp(2πi/8)`. -/
noncomputable def zeta8 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 8)

/-- The phase predicate for a nonzero higher Gauss sum: `τ_{2^k}(q) = R ζ₈^c` with `R > 0`. -/
def HasTau2powPhase {A : Type*} [AddCommGroup A] [Fintype A] (k : ℕ) (q : A → QZ)
    (c : ZMod 8) : Prop :=
  ∃ R : ℝ, 0 < R ∧ tau2pow k q = (R : ℂ) * zeta8 ^ c.val


/-! ### Odd cyclic blocks `O(p,k,u)` and the §7 additivity obstruction -/

/-- The odd cyclic block `O(p,k,u) = (ZMod (p^k), u x² / p^k)` (Paper A §2). -/
noncomputable def Oform (p k : ℕ) (u : ℤ) (x : ZMod (p ^ k)) : QZ :=
  ((((u * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / ((p : ℝ) ^ k)) : QZ)


/-! ## Quadraticity and polar formula of the odd blocks `O(3,k,u)` -/

lemma QZ.coe_div_pow_eq_iff' {p K : ℕ} (hp : p ≠ 0) {a b : ℤ} :
    ((((a : ℝ) / ((p : ℝ) ^ K)) : ℝ) : QZ) = ((((b : ℝ) / ((p : ℝ) ^ K)) : ℝ) : QZ) ↔
      (a : ZMod (p ^ K)) = (b : ZMod (p ^ K)) := by
  have hcast : ((p : ℝ) ^ K) = ((p ^ K : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  exact QZ.coe_div_eq_iff (pow_ne_zero K hp)

lemma QZ.coe_div_three_pow_eq_iff (k : ℕ) {a b : ℤ} :
    ((((a : ℝ) / (((3 : ℕ) : ℝ) ^ k)) : ℝ) : QZ) = ((((b : ℝ) / (((3 : ℕ) : ℝ) ^ k)) : ℝ) : QZ) ↔
      (a : ZMod (3 ^ k)) = (b : ZMod (3 ^ k)) := by
  have hcast : (((3 : ℕ) : ℝ) ^ k) = ((3 ^ k : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  exact QZ.coe_div_eq_iff (pow_ne_zero k (by norm_num))

lemma QZ.coe_div_three_pow_add (k : ℕ) (A B : ℤ) :
    ((((A : ℝ) / (((3 : ℕ) : ℝ) ^ k)) : ℝ) : QZ) + ((((B : ℝ) / (((3 : ℕ) : ℝ) ^ k)) : ℝ) : QZ)
      = ((((A + B : ℤ) : ℝ) / (((3 : ℕ) : ℝ) ^ k)) : ℝ) := by
  rw [← AddCircle.coe_add]
  congr 1
  push_cast
  ring

lemma polar_Oform_three (k : ℕ) (u : ℤ) (x y : ZMod (3 ^ k)) :
    polar (Oform 3 k u) x y =
      ((((2 * u * (x.val : ℤ) * (y.val : ℤ) : ℤ) : ℝ) / (((3 : ℕ) : ℝ) ^ k)) : QZ) := by
  have hN0 : (3 ^ k : ℕ) ≠ 0 := pow_ne_zero k (by norm_num)
  haveI : NeZero (3 ^ k) := ⟨hN0⟩
  have hS0 : (x + y).val = (x.val + y.val) % (3 ^ k) := ZMod.val_add x y
  have hdm : (3 ^ k) * ((x.val + y.val) / (3 ^ k)) + (x.val + y.val) % (3 ^ k)
      = x.val + y.val := Nat.div_add_mod (x.val + y.val) (3 ^ k)
  let m : ℕ := (x.val + y.val) / (3 ^ k)
  have hS : ((x + y).val : ℤ) = (x.val : ℤ) + (y.val : ℤ) - (m : ℤ) * (3 : ℤ) ^ k := by
    have hval : (x + y).val + (3 ^ k) * m = x.val + y.val := by
      rw [hS0]; dsimp [m]; rw [add_comm]; exact hdm
    have hvalZ : ((x + y).val : ℤ) + ((3 ^ k : ℕ) : ℤ) * (m : ℤ) = (x.val : ℤ) + (y.val : ℤ) := by
      exact_mod_cast hval
    push_cast at hvalZ
    linarith
  unfold polar Oform
  rw [← AddCircle.coe_sub, ← AddCircle.coe_sub]
  rw [QZ.coe_eq_iff]
  let M : ℤ := u * ((x.val : ℤ) + (y.val : ℤ)) * (-2 * (m : ℤ))
      + u * (m : ℤ) ^ 2 * (3 : ℤ) ^ k
  refine ⟨M, ?_⟩
  have hkey : u * (((x + y).val : ℤ)) ^ 2 - u * (x.val : ℤ) ^ 2 - u * (y.val : ℤ) ^ 2
      - 2 * u * (x.val : ℤ) * (y.val : ℤ) = M * (3 : ℤ) ^ k := by
    dsimp [M]
    rw [hS]
    ring
  have hkeyR : (u : ℝ) * ((((x + y).val : ℤ) : ℝ)) ^ 2 - (u : ℝ) * (((x.val : ℤ) : ℝ)) ^ 2
      - (u : ℝ) * (((y.val : ℤ) : ℝ)) ^ 2
      - 2 * (u : ℝ) * (((x.val : ℤ) : ℝ)) * (((y.val : ℤ) : ℝ))
      = (M : ℝ) * (((3 : ℕ) : ℝ) ^ k) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) hkey
    push_cast at h
    exact h
  have hDpos : (((3 : ℕ) : ℝ) ^ k) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hDpos]
  push_cast at hkeyR ⊢
  linarith

lemma isQuadraticForm_Oform_three (k : ℕ) (u : ℤ) : IsQuadraticForm (Oform 3 k u) := by
  have hN0 : (3 ^ k : ℕ) ≠ 0 := pow_ne_zero k (by norm_num)
  haveI : NeZero (3 ^ k) := ⟨hN0⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Oform 3 k u 0 = 0
    simp [Oform]
  · intro x
    simp only [Oform]
    rw [QZ.coe_div_three_pow_eq_iff]
    by_cases hx : x = 0
    · simp [hx]
    · have hval : ((-x).val : ℤ) = ((3 ^ k : ℕ) : ℤ) - (x.val : ℤ) := by
        have h := ZMod.neg_val x
        simp only [hx, if_false] at h
        have hxlt : x.val < 3 ^ k := ZMod.val_lt x
        have h2 : ((3 ^ k - x.val : ℕ) : ℤ) = ((3 ^ k : ℕ) : ℤ) - (x.val : ℤ) := by omega
        rw [h, h2]
      have hfac : u * (((3 ^ k : ℕ) : ℤ) - (x.val : ℤ)) ^ 2 - u * (x.val : ℤ) ^ 2
          = ((3 ^ k : ℕ) : ℤ) * (u * (((3 ^ k : ℕ) : ℤ) - 2 * (x.val : ℤ))) := by
        ring
      have hzero : ((u * ((-x).val : ℤ) ^ 2 - u * (x.val : ℤ) ^ 2 : ℤ) : ZMod (3 ^ k)) = 0 := by
        rw [hval, hfac, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact ⟨u * (((3 ^ k : ℕ) : ℤ) - 2 * (x.val : ℤ)), by ring⟩
      have hsub : ((u * ((-x).val : ℤ) ^ 2 : ℤ) : ZMod (3 ^ k)) -
          ((u * (x.val : ℤ) ^ 2 : ℤ) : ZMod (3 ^ k)) = 0 := by
        simpa [Int.cast_sub] using hzero
      exact sub_eq_zero.mp hsub
  · intro x y z
    rw [polar_Oform_three k u (x + y) z, polar_Oform_three k u x z, polar_Oform_three k u y z]
    rw [QZ.coe_div_three_pow_add k (2 * u * (x.val : ℤ) * (z.val : ℤ))
      (2 * u * (y.val : ℤ) * (z.val : ℤ))]
    rw [QZ.coe_div_three_pow_eq_iff]
    push_cast
    have hvaladd : (((x + y).val : ℕ) : ZMod (3 ^ k)) = (x : ZMod (3 ^ k)) + (y : ZMod (3 ^ k)) := by
      rw [ZMod.natCast_zmod_val]
    rw [hvaladd]
    simp only [ZMod.natCast_zmod_val]
    ring
  · intro x y z
    rw [polar_Oform_three k u x (y + z), polar_Oform_three k u x y, polar_Oform_three k u x z]
    rw [QZ.coe_div_three_pow_add k (2 * u * (x.val : ℤ) * (y.val : ℤ))
      (2 * u * (x.val : ℤ) * (z.val : ℤ))]
    rw [QZ.coe_div_three_pow_eq_iff]
    push_cast
    have hvaladd : (((y + z).val : ℕ) : ZMod (3 ^ k)) = (y : ZMod (3 ^ k)) + (z : ZMod (3 ^ k)) := by
      rw [ZMod.natCast_zmod_val]
    rw [hvaladd]
    simp only [ZMod.natCast_zmod_val]
    ring


lemma zmod3_mul_eq_zero : ∀ a b : ZMod 3, a * b = 0 → a = 0 ∨ b = 0 := by decide

/-! ## Non-completeness of the power-of-two sequence: `O(3,2,1)` vs `O(3,2,2)` on `ℤ/9` -/

lemma not_isometric_Oform_321_322 : ¬ Isometric (Oform 3 2 1) (Oform 3 2 2) := by
  rintro ⟨e, he⟩
  have h1 := he 1
  unfold Oform at h1
  have hv1 : ((1 : ZMod 9).val : ℤ) = 1 := by decide
  rw [hv1] at h1
  rw [QZ.coe_div_three_pow_eq_iff] at h1
  have hne : ∀ a : ZMod 9, (2 * a ^ 2 : ZMod 9) ≠ 1 := by decide
  apply hne (e 1)
  simpa [ZMod.natCast_zmod_val] using h1

def L9 : AddSubgroup (ZMod 9) := AddSubgroup.zmultiples (3 : ZMod 9)

lemma L9_mem_iff (x : ZMod 9) : x ∈ L9 ↔ x = 0 ∨ x = 3 ∨ x = 6 := by
  constructor
  · intro hx
    rw [L9, AddSubgroup.mem_zmultiples_iff] at hx
    obtain ⟨n, rfl⟩ := hx
    rw [zsmul_eq_mul]
    have h : ∀ y : ZMod 9, y * 3 = 0 ∨ y * 3 = 3 ∨ y * 3 = 6 := by decide
    exact h (n : ZMod 9)
  · rintro (rfl | rfl | rfl)
    · exact L9.zero_mem
    · exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by decide⟩
    · exact AddSubgroup.mem_zmultiples_iff.mpr ⟨2, by decide⟩

lemma Oform_three_two_vanishes_L9 (u : ℤ) {x : ZMod 9} (hx : x ∈ L9) :
    Oform 3 2 u x = 0 := by
  have hv3 : ((3 : ZMod 9).val : ℤ) = 3 := by decide
  have hv6 : ((6 : ZMod 9).val : ℤ) = 6 := by decide
  rcases (L9_mem_iff x).mp hx with rfl | rfl | rfl
  · simp [Oform]
  · unfold Oform
    rw [hv3]
    rw [show (0 : QZ) = ((((0 : ℤ) : ℝ) / (((3 : ℕ) : ℝ) ^ 2) : ℝ) : QZ) from by simp]
    rw [QZ.coe_div_three_pow_eq_iff]
    have h : ((u * (3 : ℤ) ^ 2 : ℤ) : ZMod 9) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨u, by ring⟩
    simpa using h
  · unfold Oform
    rw [hv6]
    rw [show (0 : QZ) = ((((0 : ℤ) : ℝ) / (((3 : ℕ) : ℝ) ^ 2) : ℝ) : QZ) from by simp]
    rw [QZ.coe_div_three_pow_eq_iff]
    have h : ((u * (6 : ℤ) ^ 2 : ℤ) : ZMod 9) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨4 * u, by ring⟩
    simpa using h

lemma QZ.coe_mul_three_div_nine (a : ℤ) :
    ((((a * 3 : ℤ) : ℝ) / (((3 : ℕ) : ℝ) ^ 2)) : QZ) = ((((a : ℤ) : ℝ) / (((3 : ℕ) : ℝ) ^ 1)) : QZ) := by
  congr 1
  push_cast
  field_simp
  try ring

lemma Oform_three_two_selfOrth (u : ℤ) (hu : (u : ZMod 3) ≠ 0) :
    ∀ x : ZMod 9, (∀ y ∈ L9, polar (Oform 3 2 u) x y = 0) → x ∈ L9 := by
  intro x hx
  have h3 : polar (Oform 3 2 u) x 3 = 0 := hx 3 ((L9_mem_iff 3).mpr (by simp))
  rw [polar_Oform_three 2 u x 3] at h3
  have hv3 : ((3 : ZMod 9).val : ℤ) = 3 := by decide
  rw [hv3] at h3
  have h3' : (((2 * u * (x.val : ℤ) : ℤ) : ZMod 3)) = 0 := by
    have h := h3
    have hconv := QZ.coe_mul_three_div_nine (2 * u * (x.val : ℤ))
    rw [show ((((2 * u * (x.val : ℤ) * 3 : ℤ) : ℝ) / (((3 : ℕ) : ℝ) ^ 2)) : QZ)
        = ((((2 * u * (x.val : ℤ) : ℤ) : ℝ) / (((3 : ℕ) : ℝ) ^ 1)) : QZ) by
      rw [show 2 * u * (x.val : ℤ) * 3 = (2 * u * (x.val : ℤ)) * 3 by ring]
      exact hconv] at h
    rw [show (0 : QZ) = ((((0 : ℤ) : ℝ) / (((3 : ℕ) : ℝ) ^ 1) : ℝ) : QZ) from by simp] at h
    rw [QZ.coe_div_three_pow_eq_iff] at h
    simpa using h
  have h2u : ((2 * u : ℤ) : ZMod 3) ≠ 0 := by
    intro h
    have hmul : ((2 : ℤ) : ZMod 3) * (u : ZMod 3) = 0 := by
      rw [← Int.cast_mul]
      simpa using h
    have h2 : ((2 : ℤ) : ZMod 3) ≠ 0 := by decide
    rcases zmod3_mul_eq_zero _ _ hmul with h' | h'
    · exact h2 h'
    · exact hu h'
  have hx0 : ((x.val : ℤ) : ZMod 3) = 0 := by
    have hmul : ((2 * u : ℤ) : ZMod 3) * ((x.val : ℤ) : ZMod 3) = 0 := by
      rw [← Int.cast_mul]
      simpa using h3'
    rcases zmod3_mul_eq_zero _ _ hmul with h' | h'
    · exact absurd h' h2u
    · exact h'
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx0
  obtain ⟨d, hd⟩ := hx0
  have hxlt : x.val < 9 := x.val_lt
  have hxval : x.val = 0 ∨ x.val = 3 ∨ x.val = 6 := by omega
  rw [L9_mem_iff]
  rcases hxval with h | h | h
  · left; exact ZMod.val_injective 9 (by rw [h]; decide)
  · right; left; exact ZMod.val_injective 9 (by rw [h]; decide)
  · right; right; exact ZMod.val_injective 9 (by rw [h]; decide)

lemma isLagrangian_Oform_321 : IsLagrangian (Oform 3 2 1) L9 :=
  ⟨fun _ hx => Oform_three_two_vanishes_L9 1 hx, fun _ hx _ hy => by
      rw [polar]
      rw [Oform_three_two_vanishes_L9 1 (L9.add_mem hx hy),
        Oform_three_two_vanishes_L9 1 hx, Oform_three_two_vanishes_L9 1 hy]
      simp,
    Oform_three_two_selfOrth 1 (by decide)⟩

lemma isLagrangian_Oform_322 : IsLagrangian (Oform 3 2 2) L9 :=
  ⟨fun _ hx => Oform_three_two_vanishes_L9 2 hx, fun _ hx _ hy => by
      rw [polar]
      rw [Oform_three_two_vanishes_L9 2 (L9.add_mem hx hy),
        Oform_three_two_vanishes_L9 2 hx, Oform_three_two_vanishes_L9 2 hy]
      simp,
    Oform_three_two_selfOrth 2 (by decide)⟩



/-! ## Non-degeneracy and cardinality of `O(3,2,1)` and `O(3,2,2)` -/


lemma zmod3_ne_zero_of_mul {u : ℤ} (hu : (u : ZMod 3) ≠ 0) {c : ℤ}
    (hc : (c : ZMod 3) ≠ 0) : ((c * u : ℤ) : ZMod 3) ≠ 0 := by
  intro h
  have hd : (3 : ℤ) ∣ c * u := (ZMod.intCast_zmod_eq_zero_iff_dvd (c * u) 3).mp h
  rcases Int.prime_three.dvd_mul.mp hd with h' | h'
  · exact hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c 3).mpr h')
  · exact hu ((ZMod.intCast_zmod_eq_zero_iff_dvd u 3).mpr h')

lemma QZ.coe_div_three_eq_zero_iff {a : ℤ} :
    ((((a : ℤ) : ℝ) / 3 : ℝ) : QZ) = 0 ↔ (3 : ℤ) ∣ a := by
  have h0 : ((((0 : ℤ) : ℝ) / 3 : ℝ) : QZ) = 0 := by
    rw [show (0 : QZ) = (((0 : ℝ)) : QZ) from by simp]
    rw [QZ.coe_eq_iff]
    exact ⟨0, by norm_num⟩
  constructor
  · intro h
    have h' : ((((a : ℤ) : ℝ) / 3 : ℝ) : QZ) = ((((0 : ℤ) : ℝ) / 3 : ℝ) : QZ) := by
      rw [h0]; exact h
    have hz := (QZ.coe_div_eq_iff (a := a) (b := 0) (n := 3) (by norm_num)).mp h'
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp hz
  · intro h
    have h' : ((((a : ℤ) : ℝ) / 3 : ℝ) : QZ) = ((((0 : ℤ) : ℝ) / 3 : ℝ) : QZ) :=
      (QZ.coe_div_eq_iff (a := a) (b := 0) (n := 3) (by norm_num)).mpr
        ((ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mpr h)
    rw [h0] at h'
    exact h'

/-- If `x` is orthogonal to all of `ZMod 9` for `O(3,2,u)`, then `x = 0`. -/
lemma isNonDegenerate_Oform_three_two (u : ℤ) (hu : (u : ZMod 3) ≠ 0) :
    IsNonDegenerate (Oform 3 2 u) := by
  intro x hx
  have hxL : x ∈ L9 := Oform_three_two_selfOrth u hu x (fun y _ => hx y)
  have h2u : ((2 : ℤ) : ZMod 3) ≠ 0 := by decide
  rcases (L9_mem_iff x).mp hxL with hx0 | hx3 | hx6
  · exact hx0
  · exfalso
    subst hx3
    have h := hx 1
    rw [polar_Oform_three 2 u 3 1] at h
    have hv1 : ((1 : ZMod 9).val : ℤ) = 1 := by decide
    have hv3 : ((3 : ZMod 9).val : ℤ) = 3 := by decide
    rw [hv3, hv1] at h
    have h' : (((((2 * u) * 3 : ℤ) : ℝ) / (((3 : ℕ) : ℝ) ^ 2)) : QZ) = 0 := by
      simpa [mul_assoc] using h
    rw [QZ.coe_mul_three_div_nine (2 * u)] at h'
    have h'' : ((((2 * u : ℤ) : ℝ) / 3 : ℝ) : QZ) = 0 := by
      simpa using h'
    have hd : (3 : ℤ) ∣ 2 * u := QZ.coe_div_three_eq_zero_iff.mp h''
    exact zmod3_ne_zero_of_mul hu h2u ((ZMod.intCast_zmod_eq_zero_iff_dvd (2 * u) 3).mpr hd)
  · exfalso
    subst hx6
    have h := hx 1
    rw [polar_Oform_three 2 u 6 1] at h
    have hv1 : ((1 : ZMod 9).val : ℤ) = 1 := by decide
    have hv6 : ((6 : ZMod 9).val : ℤ) = 6 := by decide
    rw [hv6, hv1] at h
    have h' : (((((4 * u) * 3 : ℤ) : ℝ) / (((3 : ℕ) : ℝ) ^ 2)) : QZ) = 0 := by
      have hnum : 2 * u * 6 * 1 = (4 * u) * 3 := by ring
      rw [hnum] at h
      exact h
    rw [QZ.coe_mul_three_div_nine (4 * u)] at h'
    have h'' : ((((4 * u : ℤ) : ℝ) / 3 : ℝ) : QZ) = 0 := by
      simpa using h'
    have hd : (3 : ℤ) ∣ 4 * u := QZ.coe_div_three_eq_zero_iff.mp h''
    have h4 : ((4 : ℤ) : ZMod 3) ≠ 0 := by decide
    exact zmod3_ne_zero_of_mul hu h4 ((ZMod.intCast_zmod_eq_zero_iff_dvd (4 * u) 3).mpr hd)

lemma isFiniteMetricGroup_Oform_321 : IsFiniteMetricGroup (Oform 3 2 1) :=
  ⟨isQuadraticForm_Oform_three 2 1, isNonDegenerate_Oform_three_two 1 (by decide)⟩

lemma isFiniteMetricGroup_Oform_322 : IsFiniteMetricGroup (Oform 3 2 2) :=
  ⟨isQuadraticForm_Oform_three 2 2, isNonDegenerate_Oform_three_two 2 (by decide)⟩

lemma card_Oform_three_two : Fintype.card (ZMod (3 ^ 2)) = 9 := by
  rw [ZMod.card]
  norm_num

/-! ## The higher Gauss sums of `O(3,2,1)` and `O(3,2,2)` -/

/-- `ζ₉ = exp(2π i / 9)` in `ℝ/ℤ`-language. -/
noncomputable def zeta9 : ℂ :=
  cexp (((((1 : ℤ) : ℝ) / (((3 : ℕ) : ℝ) ^ 2)) : ℝ) : QZ)

/-- `cexp(m / 9) = ζ₉^m` for every natural number `m`. -/
lemma cexp_div_three_sq_nat (m : ℕ) :
    cexp (((((m : ℤ) : ℝ) / (((3 : ℕ) : ℝ) ^ 2)) : ℝ) : QZ) = zeta9 ^ m := by
  unfold zeta9
  rw [← cexp_nsmul]
  rw [QZ.nsmul_coe_div]
  congr 1
  rw [QZ.coe_eq_iff]
  refine ⟨0, ?_⟩
  push_cast
  field_simp
  ring

lemma zeta9_pow_nine : zeta9 ^ 9 = 1 := by
  rw [← cexp_div_three_sq_nat 9]
  have h : ((((((9 : ℕ) : ℤ) : ℝ) / (((3 : ℕ) : ℝ) ^ 2)) : ℝ) : QZ) = 0 := by
    rw [show (0 : QZ) = (((0 : ℝ)) : QZ) from by simp]
    rw [QZ.coe_eq_iff]
    refine ⟨1, ?_⟩
    norm_num
  rw [h, cexp_zero]

lemma zeta9_pow_nine_mul (c : ℕ) : zeta9 ^ (9 * c) = 1 := by
  rw [pow_mul, zeta9_pow_nine, one_pow]

/-- For `3 ∤ a`, the quadratic Gauss sum `∑_{x ∈ ZMod 9} ζ₉^{a x²}` equals `3`. -/
lemma sum_zmod9_cexp_sq (a : ℕ) (ha : ¬ 3 ∣ a) :
    ∑ x : ZMod 9, zeta9 ^ (a * x.val ^ 2) = 3 := by
  let A : ℂ := zeta9 ^ a
  let B : ℂ := zeta9 ^ (4 * a)
  let C : ℂ := zeta9 ^ (7 * a)
  let η : ℂ := zeta9 ^ (3 * a)
  -- powers of ζ₉ modulo 9
  have h0 : zeta9 ^ (a * 0 ^ 2) = 1 := by simp
  have h1 : zeta9 ^ (a * 1 ^ 2) = A := by dsimp only [A]; norm_num
  have h2 : zeta9 ^ (a * 2 ^ 2) = B := by
    have h : a * 2 ^ 2 = 4 * a := by ring
    rw [h]
  have h3 : zeta9 ^ (a * 3 ^ 2) = 1 := by
    have h : a * 3 ^ 2 = 9 * a := by ring
    rw [h, zeta9_pow_nine_mul a]
  have h4 : zeta9 ^ (a * 4 ^ 2) = C := by
    have h : a * 4 ^ 2 = 7 * a + 9 * a := by ring
    rw [h, pow_add, zeta9_pow_nine_mul a, mul_one]
  have h5 : zeta9 ^ (a * 5 ^ 2) = C := by
    have h : a * 5 ^ 2 = 7 * a + 9 * (2 * a) := by ring
    rw [h, pow_add, zeta9_pow_nine_mul (2 * a), mul_one]
  have h6 : zeta9 ^ (a * 6 ^ 2) = 1 := by
    have h : a * 6 ^ 2 = 9 * (4 * a) := by ring
    rw [h, zeta9_pow_nine_mul (4 * a)]
  have h7 : zeta9 ^ (a * 7 ^ 2) = B := by
    have h : a * 7 ^ 2 = 4 * a + 9 * (5 * a) := by ring
    rw [h, pow_add, zeta9_pow_nine_mul (5 * a), mul_one]
  have h8 : zeta9 ^ (a * 8 ^ 2) = A := by
    have h : a * 8 ^ 2 = a + 9 * (7 * a) := by ring
    rw [h, pow_add, zeta9_pow_nine_mul (7 * a), mul_one]
  -- η is a primitive cube root of unity
  have hη3 : η ^ 3 = 1 := by
    have h : 3 * a * 3 = 9 * a := by ring
    change (zeta9 ^ (3 * a)) ^ 3 = 1
    rw [← pow_mul, h, zeta9_pow_nine_mul a]
  have hηne : η ≠ 1 := by
    intro hη
    apply ha
    have harg : ((((((3 * a : ℕ) : ℤ) : ℝ) / (((3 : ℕ) : ℝ) ^ 2)) : ℝ) : QZ) =
        (((((a : ℤ) : ℝ) / 3 : ℝ) : QZ)) := by
      rw [QZ.coe_eq_iff]
      refine ⟨0, ?_⟩
      push_cast
      field_simp
      ring
    have hc2 : cexp ((((((3 * a : ℕ) : ℤ) : ℝ) / (((3 : ℕ) : ℝ) ^ 2)) : ℝ) : QZ) = 1 := by
      rw [cexp_div_three_sq_nat (3 * a)]
      exact hη
    have hc : cexp (((((a : ℤ) : ℝ) / 3 : ℝ) : QZ)) = 1 := by
      rw [← harg]
      exact hc2
    rw [cexp_eq_one_iff] at hc
    have hz3 := (QZ.coe_div_eq_iff (a := (a : ℤ)) (b := 0) (n := 3) (by norm_num)).mp (by
      simpa using hc)
    have hz3' : (a : ZMod 3) = 0 := by simpa using hz3
    exact (ZMod.natCast_eq_zero_iff a 3).mp hz3'
  have hquad : η ^ 2 + η + 1 = 0 := by
    have hfac : (η - 1) * (η ^ 2 + η + 1) = 0 := by
      calc (η - 1) * (η ^ 2 + η + 1) = η ^ 3 - 1 := by ring
        _ = 0 := by rw [hη3]; norm_num
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd (sub_eq_zero.mp h) hηne
    · exact h
  have hB : B = A * η := by
    have h : 4 * a = a + 3 * a := by ring
    dsimp only [B, A, η]
    rw [h, pow_add]
  have hC : C = A * η ^ 2 := by
    have h : 7 * a = a + (3 * a) * 2 := by ring
    dsimp only [C, A, η]
    rw [h, pow_add, pow_mul]
  have hABC : A + B + C = 0 := by
    rw [hB, hC]
    have h1' : (1 : ℂ) + η + η ^ 2 = 0 := by
      rw [show (1 : ℂ) + η + η ^ 2 = η ^ 2 + η + 1 by ring, hquad]
    calc A + A * η + A * η ^ 2 = A * (1 + η + η ^ 2) := by ring
      _ = 0 := by rw [h1', mul_zero]
  -- expand the sum over ZMod 9 = Fin 9
  have hsum : (∑ x : ZMod 9, zeta9 ^ (a * x.val ^ 2)) =
      ∑ i ∈ Finset.range 9, zeta9 ^ (a * i ^ 2) := by
    change (∑ x : Fin 9, zeta9 ^ (a * x.val ^ 2)) = _
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    rw [dif_pos (Finset.mem_range.mp hi)]
  rw [hsum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  calc (1 + A + B + 1 + C + C + 1 + B + A : ℂ) = 3 + 2 * (A + B + C) := by ring
    _ = 3 := by rw [hABC]; ring

/-- `τ_{2^k}(O(3,2,u)) = 3` for `u = 1, 2` and every `k ≥ 0`. -/
lemma tau2pow_Oform_321_322 (k : ℕ) (u : ℤ) (hu : u = 1 ∨ u = 2) :
    tau2pow k (Oform 3 2 u) = 3 := by
  rcases hu with rfl | rfl
  · have hne : ¬ 3 ∣ 2 ^ k := by
      intro h
      exact absurd (Nat.prime_three.dvd_of_dvd_pow (m := 2) (n := k) h) (by norm_num)
    have hsum := sum_zmod9_cexp_sq (2 ^ k) hne
    unfold tau2pow
    trans ∑ x : ZMod 9, zeta9 ^ ((2 ^ k) * x.val ^ 2)
    · apply Finset.sum_congr rfl
      intro x _
      unfold Oform
      rw [QZ.nsmul_coe_div]
      rw [← cexp_div_three_sq_nat ((2 ^ k) * x.val ^ 2)]
      congr 1
      rw [QZ.coe_eq_iff]
      refine ⟨0, ?_⟩
      push_cast
      field_simp
      ring
    · exact hsum
  · have hne : ¬ 3 ∣ 2 * 2 ^ k := by
      intro h
      rcases Nat.prime_three.dvd_mul.mp h with h2 | h2
      · norm_num at h2
      · exact absurd (Nat.prime_three.dvd_of_dvd_pow (m := 2) (n := k) h2) (by norm_num)
    have hsum := sum_zmod9_cexp_sq (2 * 2 ^ k) hne
    unfold tau2pow
    trans ∑ x : ZMod 9, zeta9 ^ ((2 * 2 ^ k) * x.val ^ 2)
    · apply Finset.sum_congr rfl
      intro x _
      unfold Oform
      rw [QZ.nsmul_coe_div]
      rw [← cexp_div_three_sq_nat ((2 * 2 ^ k) * x.val ^ 2)]
      congr 1
      rw [QZ.coe_eq_iff]
      refine ⟨0, ?_⟩
      push_cast
      field_simp
      ring
    · exact hsum

theorem tau2pow_Oform_321 (k : ℕ) : tau2pow k (Oform 3 2 1) = 3 :=
  tau2pow_Oform_321_322 k 1 (Or.inl rfl)

theorem tau2pow_Oform_322 (k : ℕ) : tau2pow k (Oform 3 2 2) = 3 :=
  tau2pow_Oform_321_322 k 2 (Or.inr rfl)

theorem hasTau2powPhase_Oform_321 (k : ℕ) : HasTau2powPhase k (Oform 3 2 1) 0 := by
  refine ⟨3, by norm_num, ?_⟩
  rw [tau2pow_Oform_321 k]
  simp

theorem hasTau2powPhase_Oform_322 (k : ℕ) : HasTau2powPhase k (Oform 3 2 2) 0 := by
  refine ⟨3, by norm_num, ?_⟩
  rw [tau2pow_Oform_322 k]
  simp

theorem isMetabolic_Oform_321 : Metabolic (Oform 3 2 1) :=
  ⟨L9, isLagrangian_Oform_321⟩

theorem isMetabolic_Oform_322 : Metabolic (Oform 3 2 2) :=
  ⟨L9, isLagrangian_Oform_322⟩

/-- **Paper A §7, Completeness paragraph (non-completeness of the power-of-two
sequence).** `O(3,2,1)` and `O(3,2,2)` on `ℤ/9` are non-isometric metabolic
finite metric groups with `σ_k = 0` for all `k ≥ 0`, i.e. all higher Gauss sums
`τ_{2^k}` are positive real (equal to `3`). -/
theorem completeness_Oform_321_322 :
    (¬ Isometric (Oform 3 2 1) (Oform 3 2 2)) ∧
      IsFiniteMetricGroup (Oform 3 2 1) ∧ IsFiniteMetricGroup (Oform 3 2 2) ∧
      Fintype.card (ZMod (3 ^ 2)) = 9 ∧
      Metabolic (Oform 3 2 1) ∧ Metabolic (Oform 3 2 2) ∧
      (∀ k : ℕ, tau2pow k (Oform 3 2 1) = 3) ∧
      (∀ k : ℕ, tau2pow k (Oform 3 2 2) = 3) ∧
      (∀ k : ℕ, HasTau2powPhase k (Oform 3 2 1) 0) ∧
      (∀ k : ℕ, HasTau2powPhase k (Oform 3 2 2) 0) :=
  ⟨not_isometric_Oform_321_322, isFiniteMetricGroup_Oform_321,
    isFiniteMetricGroup_Oform_322, card_Oform_three_two,
    isMetabolic_Oform_321, isMetabolic_Oform_322,
    tau2pow_Oform_321, tau2pow_Oform_322,
    hasTau2powPhase_Oform_321, hasTau2powPhase_Oform_322⟩

end PaperA

#print axioms PaperA.not_isometric_Oform_321_322
#print axioms PaperA.isFiniteMetricGroup_Oform_321
#print axioms PaperA.isFiniteMetricGroup_Oform_322
#print axioms PaperA.isMetabolic_Oform_321
#print axioms PaperA.isMetabolic_Oform_322
#print axioms PaperA.tau2pow_Oform_321
#print axioms PaperA.tau2pow_Oform_322
#print axioms PaperA.hasTau2powPhase_Oform_321
#print axioms PaperA.hasTau2powPhase_Oform_322
#print axioms PaperA.completeness_Oform_321_322
