/-
  Paper 2 (§3.1–3.2): Anti-involutions for 2-primary finite metric groups.

  This file formalises, in Lean 4 on top of Mathlib only:

  * a self-contained copy of the finite-metric-group API of `PaperA_Core.lean`
    (`QZ = ℝ/ℤ`, `polar`, `IsQuadraticForm`, `IsNonDegenerate`,
    `IsFiniteMetricGroup`, `IsAntiIsometry`, `IsAntiInvolution`);
  * the Wall–Durfee block forms `C_r(t)`, `E_r`, `F_r` on `ℤ/2^r` and
    `(ℤ/2^r)^2`;
  * **Theorem 3.1** (consecutive cyclic exponents): for `r ≥ 2` and odd `a,b`,
    `C_r(a) ⊕ C_{r-1}(b)` admits no anti-involution (complete elementary proof);
  * **Lemma 3.1** (D-system over `ℤ/8`, proved by `decide`);
  * **Theorem 3.2** (E–F and F–F pairs): statement, sufficiency for the
    admitted cases and necessity in the gap regime `r ≥ s+3`;
  * **Corollary 3.3** and **Remark 3.4**: statements and the parts that are
    provable by the above.

  Everything is standalone (`import Mathlib` only).
-/
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

open scoped BigOperators
open Matrix

namespace Paper2AntiInv

/-! ## The value group `ℝ/ℤ` and the exponential map -/

/-- The value group of a quadratic form: `ℝ/ℤ`. -/
abbrev QZ := AddCircle (1 : ℝ)

/-- The canonical character `ℝ/ℤ → ℂ`, `x ↦ exp(2π i x)`. -/
noncomputable def cexp (x : QZ) : ℂ := (AddCircle.toCircle x : ℂ)

@[simp] lemma cexp_zero : cexp 0 = 1 := by simp [cexp]

lemma cexp_add (x y : QZ) : cexp (x + y) = cexp x * cexp y := by
  simp [cexp, AddCircle.toCircle_add]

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


/-! ## Quadratic forms and finite metric groups (Paper A core API) -/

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
  simp only [polar]; abel

lemma polar_symm (h : IsQuadraticForm q) (x y : A) : polar q x y = polar q y x := by
  simp only [polar]; rw [add_comm x y]; abel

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

lemma polar_zsmul_right (h : IsQuadraticForm q) (n : ℤ) (x y : A) :
    polar q x (n • y) = n • polar q x y := by
  rw [h.polar_symm, h.polar_zsmul_left, h.polar_symm]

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
      rw [add_nsmul, add_nsmul, one_nsmul]; abel
    rw [hkey]; congr 1; ring

lemma quad_zsmul (h : IsQuadraticForm q) (n : ℤ) (x : A) :
    q (n • x) = (n : ℤ) ^ 2 • q x := by
  cases n with
  | ofNat n =>
    show q ((n : ℤ) • x) = ((n : ℤ) ^ 2) • q x
    rw [natCast_zsmul, h.quad_nsmul]; norm_cast
  | negSucc n =>
    have h1 : Int.negSucc n • x = -((n + 1 : ℕ) • x) := by rw [negSucc_zsmul]
    rw [h1, h.map_neg, h.quad_nsmul]
    have h2 : (Int.negSucc n) ^ 2 = ((n + 1 : ℕ) ^ 2 : ℕ) := by
      rw [Int.negSucc_eq]; push_cast; ring
    rw [h2, natCast_zsmul]

/-- A quadratic form evaluated on `a • u + b • v`. -/
lemma quad_zsmul_add (h : IsQuadraticForm q) (a b : ℤ) (u v : A) :
    q (a • u + b • v) =
      (a : ℤ) ^ 2 • q u + (b : ℤ) ^ 2 • q v + (a * b) • polar q u v := by
  rw [h.quad_add, h.quad_zsmul, h.quad_zsmul, h.polar_zsmul_left, h.polar_zsmul_right,
    mul_zsmul]

end IsQuadraticForm

end Quadratic

/-! ## Anti-isometries and anti-involutions -/

section Anti

variable {A : Type*} [AddCommGroup A]

/-- An anti-isometry of a quadratic form: an additive automorphism negating `q`. -/
def IsAntiIsometry (q : A → QZ) (e : A ≃+ A) : Prop :=
  ∀ x, q (e x) = - q x

/-- An anti-involution: an anti-isometry that is an involution. -/
def IsAntiInvolution (q : A → QZ) (e : A ≃+ A) : Prop :=
  IsAntiIsometry q e ∧ e.trans e = AddEquiv.refl A

/-- A finite metric group admits an anti-involution. -/
def AdmitsAntiInvolution (q : A → QZ) : Prop :=
  ∃ e : A ≃+ A, IsAntiInvolution q e

lemma IsAntiInvolution.symm_eq {q : A → QZ} {e : A ≃+ A} (h : IsAntiInvolution q e) :
    e.symm = e := by
  ext x
  have hx : e (e x) = x := by
    have := congrArg (fun f : A ≃+ A => f x) h.2
    simpa using this
  exact (AddEquiv.symm_apply_eq e).mpr hx.symm

lemma IsAntiIsometry.symm {q : A → QZ} {e : A ≃+ A} (h : IsAntiIsometry q e) :
    IsAntiIsometry q e.symm := by
  intro x
  have hx := h (e.symm x)
  rw [AddEquiv.apply_symm_apply] at hx
  rw [hx, neg_neg]

/-- An anti-isometry negates the polar form. -/
lemma IsAntiIsometry.polar_eq_neg {q : A → QZ} (hq : IsQuadraticForm q) {e : A ≃+ A}
    (he : IsAntiIsometry q e) (x y : A) :
    polar q (e x) (e y) = - polar q x y := by
  have hxy : q (e x + e y) = - q (x + y) := by
    rw [← map_add]; exact he (x + y)
  unfold polar
  rw [hxy, he x, he y]
  abel

end Anti

/-! ## The `2`-primary Wall–Durfee block forms `C_r(t)`, `E_r`, `F_r` -/

/-- The cyclic block `C_r(t) = (ℤ/2^r, t x² / 2^{r+1})`, `t` odd. -/
noncomputable def Cform (r : ℕ) (t : ℤ) (x : ZMod (2 ^ r)) : QZ :=
  (((t * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1)) : QZ)

/-- The block `E_r = ((ℤ/2^r)^2, x y / 2^r)`. -/
noncomputable def Eform (r : ℕ) (p : ZMod (2 ^ r) × ZMod (2 ^ r)) : QZ :=
  ((((p.1.val : ℤ) * (p.2.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ r) : QZ)

/-- The block `F_r = ((ℤ/2^r)^2, (x² + xy + y²) / 2^r)`. -/
noncomputable def Fform (r : ℕ) (p : ZMod (2 ^ r) × ZMod (2 ^ r)) : QZ :=
  (((((p.1.val : ℤ) ^ 2 + (p.1.val : ℤ) * (p.2.val : ℤ) + (p.2.val : ℤ) ^ 2 : ℤ) : ℝ)
      / ((2 : ℝ) ^ r) : ℝ) : QZ)

/-- The norm form `N(x,y) = x² + xy + y²` of `F_r` on integer representatives. -/
def Nnorm (x y : ℤ) : ℤ := x ^ 2 + x * y + y ^ 2

lemma Nnorm_eq (x y : ℤ) : Nnorm x y = x ^ 2 + x * y + y ^ 2 := rfl

/-- Orthogonal sum of two forms on a product. -/
def orthSum {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (qA : A → QZ) (qB : B → QZ) (p : A × B) : QZ := qA p.1 + qB p.2

infixl:65 " ⊕ᵩ " => orthSum

/-- The consecutive cyclic pair `C_r(a) ⊕ C_{r-1}(b)`. -/
noncomputable def CpairForm (r : ℕ) (a b : ℤ) (p : ZMod (2 ^ r) × ZMod (2 ^ (r - 1))) : QZ :=
  Cform r a p.1 + Cform (r - 1) b p.2

/-! ## Integer-representative evaluation of the block forms -/

/-- Equality in `QZ` of fractions with denominator `2^k`, in congruence form. -/
lemma QZ.coe_div_two_pow_eq_iff (k : ℕ) (a b : ℤ) :
    (((a : ℝ) / ((2 : ℝ) ^ k) : ℝ) : QZ) = (((b : ℝ) / ((2 : ℝ) ^ k) : ℝ) : QZ)
      ↔ (a : ZMod (2 ^ k)) = (b : ZMod (2 ^ k)) := by
  have h2 : ((2 : ℝ) ^ k) = ((2 ^ k : ℕ) : ℝ) := by push_cast; ring
  rw [h2, QZ.coe_eq_iff]
  constructor
  · rintro ⟨m, hm⟩
    have hnR : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
    have hR : (a : ℝ) - (b : ℝ) = (m : ℝ) * ((2 ^ k : ℕ) : ℝ) := by
      field_simp [hnR] at hm; linarith
    have hZ : a - b = m * ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast hR
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
    exact ⟨-m, by linarith⟩
  · intro h
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at h
    obtain ⟨t, ht⟩ := h
    refine ⟨-t, ?_⟩
    have hZ : a - b = (-t) * ((2 ^ k : ℕ) : ℤ) := by
      have : (b : ℤ) - a = ((2 ^ k : ℕ) : ℤ) * t := ht
      linarith
    have hR : (a : ℝ) - (b : ℝ) = ((-t : ℤ) : ℝ) * ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hZ
    have hnR : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hnR]; linarith

/-- If `m ≡ v (mod 2^r)` and `r ≥ 1` then `m² ≡ v² (mod 2^{r+1})`. -/
lemma sq_congr_mod_two_pow {r : ℕ} (hr : 1 ≤ r) {m v : ℤ} (h : (2 : ℤ) ^ r ∣ m - v) :
    (2 : ℤ) ^ (r + 1) ∣ m ^ 2 - v ^ 2 := by
  obtain ⟨k, hk⟩ := h
  have h2 : (2 : ℤ) ∣ m + v := by
    have h2r : (2 : ℤ) ∣ (2 : ℤ) ^ r := by
      refine ⟨2 ^ (r - 1), ?_⟩
      cases r with
      | zero => omega
      | succ n => simp [pow_succ]; ring
    obtain ⟨c, hc⟩ := h2r
    refine ⟨c * k + v, ?_⟩
    have hm : m = v + (2 : ℤ) ^ r * k := by linarith
    rw [hm, hc]; ring
  obtain ⟨c, hc⟩ := h2
  refine ⟨k * c, ?_⟩
  have hfac : m ^ 2 - v ^ 2 = (m - v) * (m + v) := by ring
  rw [hfac, hk, hc, pow_succ]
  ring

/-- Evaluation of `C_r(t)` on an integer representative. -/
lemma Cform_intCast (r : ℕ) (hr : 1 ≤ r) (t m : ℤ) :
    Cform r t ((m : ℤ) : ZMod (2 ^ r)) = (((t * m ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1)) : QZ) := by
  unfold Cform
  rw [QZ.coe_div_two_pow_eq_iff]
  have hv : (((((m : ZMod (2 ^ r)).val : ℕ) : ℤ) : ZMod (2 ^ r))) = (m : ZMod (2 ^ r)) := by
    simpa using (ZMod.natCast_zmod_val (m : ZMod (2 ^ r)))
  have hdvd : (2 : ℤ) ^ r ∣ m - (((m : ZMod (2 ^ r)).val : ℕ) : ℤ) := by
    have h' := (ZMod.intCast_eq_intCast_iff (((m : ZMod (2 ^ r)).val : ℕ) : ℤ) m (2 ^ r)).mp hv
    rw [Int.modEq_iff_dvd] at h'
    simpa using h'
  have hsq := sq_congr_mod_two_pow hr hdvd
  have hsq' : (((2 ^ (r + 1) : ℕ) : ℤ)) ∣ m ^ 2 - (((m : ZMod (2 ^ r)).val : ℕ) : ℤ) ^ 2 := by
    simpa using hsq
  have hgoal : ((t * (((m : ZMod (2 ^ r)).val : ℕ) : ℤ) ^ 2 : ℤ) : ZMod (2 ^ (r + 1)))
      = ((t * m ^ 2 : ℤ) : ZMod (2 ^ (r + 1))) := by
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
    obtain ⟨c, hc⟩ := hsq'
    exact ⟨c * t, by linear_combination t * hc⟩
  simpa using hgoal

/-- Evaluation of `E_r` on integer representatives. -/
lemma Eform_intCast (r : ℕ) (x y : ℤ) :
    Eform r (((x : ℤ) : ZMod (2 ^ r)), ((y : ℤ) : ZMod (2 ^ r))) =
      (((x * y : ℤ) : ℝ) / ((2 : ℝ) ^ r) : QZ) := by
  unfold Eform
  rw [QZ.coe_div_two_pow_eq_iff]
  have hx : (((x : ZMod (2 ^ r)).val : ℕ) : ZMod (2 ^ r)) = (x : ZMod (2 ^ r)) := by simp
  have hy : (((y : ZMod (2 ^ r)).val : ℕ) : ZMod (2 ^ r)) = (y : ZMod (2 ^ r)) := by simp
  have hgoal : (((((x : ZMod (2 ^ r)).val : ℕ) : ℤ) * (((y : ZMod (2 ^ r)).val : ℕ) : ℤ) : ℤ) : ZMod (2 ^ r))
      = ((x * y : ℤ) : ZMod (2 ^ r)) := by
    push_cast
    rw [hx, hy]
  simpa using hgoal

/-- Evaluation of `F_r` on integer representatives. -/
lemma Fform_intCast (r : ℕ) (x y : ℤ) :
    Fform r (((x : ℤ) : ZMod (2 ^ r)), ((y : ℤ) : ZMod (2 ^ r))) =
      (((Nnorm x y : ℤ) : ℝ) / ((2 : ℝ) ^ r) : QZ) := by
  unfold Fform
  rw [QZ.coe_div_two_pow_eq_iff]
  have hx : (((x : ZMod (2 ^ r)).val : ℕ) : ZMod (2 ^ r)) = (x : ZMod (2 ^ r)) := by simp
  have hy : (((y : ZMod (2 ^ r)).val : ℕ) : ZMod (2 ^ r)) = (y : ZMod (2 ^ r)) := by simp
  have hgoal : (((((x : ZMod (2 ^ r)).val : ℕ) : ℤ) ^ 2
        + (((x : ZMod (2 ^ r)).val : ℕ) : ℤ) * (((y : ZMod (2 ^ r)).val : ℕ) : ℤ)
        + (((y : ZMod (2 ^ r)).val : ℕ) : ℤ) ^ 2 : ℤ) : ZMod (2 ^ r))
      = ((Nnorm x y : ℤ) : ZMod (2 ^ r)) := by
    unfold Nnorm
    push_cast
    rw [hx, hy]
  simpa using hgoal

@[simp] lemma Cform_zero (r : ℕ) (t : ℤ) : Cform r t 0 = 0 := by
  unfold Cform; simp

@[simp] lemma Eform_zero (r : ℕ) : Eform r 0 = 0 := by
  unfold Eform; simp

@[simp] lemma Fform_zero (r : ℕ) : Fform r 0 = 0 := by
  unfold Fform; simp


/-! ## Arithmetic and evaluation helpers for the 2-primary blocks -/

/-- Equality in `ZMod n` of integer casts gives a difference divisibility. -/
lemma dvd_sub_of_zmod_eq {n : ℕ} {A B : ℤ} (h : ((A : ℤ) : ZMod n) = ((B : ℤ) : ZMod n)) :
    (n : ℤ) ∣ A - B := by
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at h
  obtain ⟨c, hc⟩ := h
  exact ⟨-c, by linarith⟩

/-- From equality in `QZ` of fractions `A/2^k = B/2^k`, get the difference divisibility. -/
lemma dvd_sub_of_qz_div_eq {k : ℕ} {A B : ℤ}
    (h : (((A : ℝ) / ((2 : ℝ) ^ k) : ℝ) : QZ) = (((B : ℝ) / ((2 : ℝ) ^ k) : ℝ) : QZ)) :
    ((2 ^ k : ℕ) : ℤ) ∣ A - B :=
  dvd_sub_of_zmod_eq ((QZ.coe_div_two_pow_eq_iff k A B).mp h)

lemma QZ.coe_div_add' {n : ℕ} (A B : ℤ) :
    ((((A : ℝ) / n : ℝ) : QZ) + (((B : ℝ) / n : ℝ) : QZ)) = ((((A + B : ℤ) : ℝ) / n : ℝ) : QZ) := by
  rw [← AddCircle.coe_add]
  congr 1
  push_cast
  ring

lemma QZ.coe_div_neg' {n : ℕ} (A : ℤ) :
    - ((((A : ℝ) / n : ℝ) : QZ)) = ((((-A : ℤ) : ℝ) / n : ℝ) : QZ) := by
  rw [← AddCircle.coe_neg]
  congr 1
  push_cast
  ring

lemma QZ.coe_div_add_pow (k : ℕ) (A B : ℤ) :
    ((((A : ℝ) / ((2 : ℝ) ^ k) : ℝ) : QZ) + (((B : ℝ) / ((2 : ℝ) ^ k) : ℝ) : QZ)) =
      ((((A + B : ℤ) : ℝ) / ((2 : ℝ) ^ k) : ℝ) : QZ) := by
  rw [← AddCircle.coe_add]
  congr 1
  push_cast
  ring

lemma QZ.coe_div_neg_pow (k : ℕ) (A : ℤ) :
    - ((((A : ℝ) / ((2 : ℝ) ^ k) : ℝ) : QZ)) =
      ((((-A : ℤ) : ℝ) / ((2 : ℝ) ^ k) : ℝ) : QZ) := by
  rw [← AddCircle.coe_neg]
  congr 1
  push_cast
  ring

/-! ## Polar and negation formulas for the blocks -/

/-- The standard fraction `A / 2^k` in `ℝ/ℤ`. -/
noncomputable def frac (k : ℕ) (A : ℤ) : QZ :=
  (((A : ℝ) / ((2 : ℝ) ^ k) : ℝ) : QZ)

lemma Eform_apply (r : ℕ) (x y : ZMod (2 ^ r)) :
    Eform r (x, y) = frac r (((x.val : ℕ) : ℤ) * ((y.val : ℕ) : ℤ)) := rfl

lemma Fform_apply (r : ℕ) (x y : ZMod (2 ^ r)) :
    Fform r (x, y) = frac r (Nnorm ((x.val : ℕ) : ℤ) ((y.val : ℕ) : ℤ)) := rfl

lemma Cform_apply (r : ℕ) (t : ℤ) (x : ZMod (2 ^ r)) :
    Cform r t x = frac (r + 1) (t * (((x.val : ℕ) : ℤ) ^ 2)) := rfl

lemma frac_def (k : ℕ) (A : ℤ) : frac k A = ((((A : ℝ) / ((2 : ℝ) ^ k) : ℝ) : QZ)) := rfl

lemma frac_add {k : ℕ} (A B : ℤ) : frac k A + frac k B = frac k (A + B) :=
  QZ.coe_div_add_pow k A B

lemma frac_neg {k : ℕ} (A : ℤ) : - frac k A = frac k (-A) :=
  QZ.coe_div_neg_pow k A

lemma frac_eq_iff {k : ℕ} (A B : ℤ) : frac k A = frac k B ↔ ((A : ℤ) : ZMod (2 ^ k)) = ((B : ℤ) : ZMod (2 ^ k)) := by
  unfold frac
  exact QZ.coe_div_two_pow_eq_iff k A B

lemma frac_eq_zero_iff {k : ℕ} (A : ℤ) : frac k A = 0 ↔ ((A : ℤ) : ZMod (2 ^ k)) = 0 := by
  have h : frac k 0 = 0 := by simp [frac]
  rw [← h, frac_eq_iff]
  simp

lemma zmod_val_add (n : ℕ) [NeZero n] (a b : ZMod n) :
    (((a + b).val : ℕ) : ZMod n) = ((a.val : ℕ) : ZMod n) + ((b.val : ℕ) : ZMod n) := by
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

lemma zmod_eq_of_dvd_sub {n : ℕ} {A B : ℤ} (h : (n : ℤ) ∣ A - B) :
    ((A : ℤ) : ZMod n) = ((B : ℤ) : ZMod n) := by
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
  obtain ⟨c, hc⟩ := h
  exact ⟨-c, by linarith⟩

lemma zmod_val_add_of_dvd {n m : ℕ} [NeZero n] (hm : m ∣ n) (a b : ZMod n) :
    (((a + b).val : ℕ) : ZMod m) = ((a.val : ℕ) : ZMod m) + ((b.val : ℕ) : ZMod m) := by
  have h0 : ((((a + b).val : ℕ) : ℤ) : ZMod n) =
      (((((a.val : ℕ) : ℤ) + ((b.val : ℕ) : ℤ)) : ℤ) : ZMod n) := by
    push_cast
    exact zmod_val_add n a b
  have h := dvd_sub_of_zmod_eq h0
  have hm' : (m : ℤ) ∣ (n : ℤ) := by exact_mod_cast hm
  have h' : (m : ℤ) ∣ (((a + b).val : ℕ) : ℤ) - ((((a.val : ℕ) : ℤ) + ((b.val : ℕ) : ℤ)) : ℤ) :=
    dvd_trans hm' h
  have := zmod_eq_of_dvd_sub (n := m) h'
  push_cast at this
  exact this

lemma frac_sub_sub {k : ℕ} (A B C D : ℤ)
    (h : ((A - B - C : ℤ) : ZMod (2 ^ k)) = ((D : ℤ) : ZMod (2 ^ k))) :
    frac k A - frac k B - frac k C = frac k D := by
  rw [sub_eq_add_neg, sub_eq_add_neg, frac_neg, frac_neg, frac_add, frac_add, frac_eq_iff]
  push_cast at h ⊢
  linear_combination h

/-- `E_r` has polar form `(x y' + y x') / 2^r`. -/
lemma polar_Eform (r : ℕ) (p q : ZMod (2 ^ r) × ZMod (2 ^ r)) :
    polar (Eform r) p q =
      frac r (((p.1.val : ℤ) * (q.2.val : ℤ)) + ((p.2.val : ℤ) * (q.1.val : ℤ))) := by
  unfold polar
  rw [Eform_apply, Eform_apply, Eform_apply]
  apply frac_sub_sub
  have h1 := zmod_val_add (2 ^ r) p.1 q.1
  have h2 := zmod_val_add (2 ^ r) p.2 q.2
  simp only [Prod.fst_add, Prod.snd_add]
  push_cast
  rw [h1, h2]
  ring

/-- `F_r` has polar form `(2xx' + xy' + yx' + 2yy') / 2^r`. -/
lemma polar_Fform (r : ℕ) (p q : ZMod (2 ^ r) × ZMod (2 ^ r)) :
    polar (Fform r) p q =
      frac r (2 * ((p.1.val : ℤ) * (q.1.val : ℤ)) + (p.1.val : ℤ) * (q.2.val : ℤ)
        + (p.2.val : ℤ) * (q.1.val : ℤ) + 2 * ((p.2.val : ℤ) * (q.2.val : ℤ))) := by
  unfold polar
  rw [Fform_apply, Fform_apply, Fform_apply]
  apply frac_sub_sub
  have h1 := zmod_val_add (2 ^ r) p.1 q.1
  have h2 := zmod_val_add (2 ^ r) p.2 q.2
  simp only [Prod.fst_add, Prod.snd_add]
  unfold Nnorm
  push_cast
  rw [h1, h2]
  ring

lemma Eform_eq_neg_iff (r : ℕ) (p q : ZMod (2 ^ r) × ZMod (2 ^ r)) :
    Eform r p = - Eform r q ↔
      (((((p.1.val : ℤ) * (p.2.val : ℤ)) + ((q.1.val : ℤ) * (q.2.val : ℤ)) : ℤ) : ZMod (2 ^ r)) = 0) := by
  rw [Eform_apply, Eform_apply, frac_neg, frac_eq_iff]
  push_cast
  rw [eq_neg_iff_add_eq_zero]

lemma Fform_eq_neg_iff (r : ℕ) (p q : ZMod (2 ^ r) × ZMod (2 ^ r)) :
    Fform r p = - Fform r q ↔
      (((Nnorm (p.1.val : ℤ) (p.2.val : ℤ) + Nnorm (q.1.val : ℤ) (q.2.val : ℤ) : ℤ) : ZMod (2 ^ r)) = 0) := by
  rw [Fform_apply, Fform_apply, frac_neg, frac_eq_iff]
  unfold Nnorm
  push_cast
  rw [eq_neg_iff_add_eq_zero]

lemma Cform_eq_neg_iff (r : ℕ) (t : ℤ) (x y : ZMod (2 ^ r)) :
    Cform r t x = - Cform r t y ↔
      (((t * (((x.val : ℤ) ^ 2) + ((y.val : ℤ) ^ 2)) : ℤ) : ZMod (2 ^ (r + 1))) = 0) := by
  rw [Cform_apply, Cform_apply, frac_neg, frac_eq_iff]
  push_cast
  rw [eq_neg_iff_add_eq_zero]
  ring


/-! ## Lemma 3.1: the `D`-system over `ℤ/8` -/

/-- The `D`-system modulo `8`: `D^2 = I` and `Dᵀ G D = -G`, `G = [[2,1],[1,2]]`,
written out in the four entries `p q r s` of `D`. -/
def DSystem8Z (p q r s : ZMod 8) : Prop :=
  p ^ 2 + q * r = 1 ∧ p * q + q * s = 0 ∧ r * p + s * r = 0 ∧ r * q + s ^ 2 = 1 ∧
  2 * (p ^ 2 + p * r + r ^ 2) = -2 ∧
  (2 * p * q + q * r + p * s + 2 * r * s) = -1 ∧
  2 * (q ^ 2 + q * s + s ^ 2) = -2

theorem no_DSystem8Z : ∀ p q r s : ZMod 8, ¬ DSystem8Z p q r s := by
  unfold DSystem8Z
  decide

/-- **Lemma 3.1** (D-system): there is no `D ∈ M_2(ℤ/8)` with `D^2 = I` and
`Dᵀ G D = -G`, where `G = [[2,1],[1,2]]`. -/
def G8mat : Matrix (Fin 2) (Fin 2) (ZMod 8) := !![2, 1; 1, 2]

theorem no_D_matrix8 : ¬ ∃ D : Matrix (Fin 2) (Fin 2) (ZMod 8),
    D * D = 1 ∧ Dᵀ * G8mat * D = -G8mat := by
  rintro ⟨D, hD2, hGD⟩
  have e00 := congr_fun (congr_fun hD2 0) 0
  have e01 := congr_fun (congr_fun hD2 0) 1
  have e10 := congr_fun (congr_fun hD2 1) 0
  have e11 := congr_fun (congr_fun hD2 1) 1
  have g00 := congr_fun (congr_fun hGD 0) 0
  have g01 := congr_fun (congr_fun hGD 0) 1
  have g11 := congr_fun (congr_fun hGD 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, G8mat] at e00 e01 e10 e11 g00 g01 g11
  refine no_DSystem8Z (D 0 0) (D 0 1) (D 1 0) (D 1 1) ?_
  refine ⟨by simpa [pow_two] using e00, e01, by simpa [mul_comm] using e10,
    by simpa [pow_two, mul_comm] using e11, ?_, ?_, ?_⟩
  · ring_nf at g00 ⊢; exact g00
  · ring_nf at g01 ⊢; exact g01
  · ring_nf at g11 ⊢; exact g11

/-! ## Orthogonal sums, anti-involutions, and the `E_r` block -/

/-- Coordinatewise product of two additive automorphisms. -/
def prodEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (eA : A ≃+ A) (eB : B ≃+ B) : (A × B) ≃+ (A × B) where
  toFun := fun x => (eA x.1, eB x.2)
  invFun := fun x => (eA.symm x.1, eB.symm x.2)
  left_inv := by intro x; ext <;> simp
  right_inv := by intro x; ext <;> simp
  map_add' := by intro x y; ext <;> simp

lemma addEquiv_trans_self_apply {A : Type*} [AddCommGroup A] {e : A ≃+ A}
    (h : e.trans e = AddEquiv.refl A) (x : A) : e (e x) = x := by
  have := congrArg (fun f : A ≃+ A => f x) h
  simpa using this

/-- An orthogonal sum of two forms admitting anti-involutions admits one. -/
lemma admitsAntiInvolution_orthSum {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {qA : A → QZ} {qB : B → QZ}
    (hA : AdmitsAntiInvolution qA) (hB : AdmitsAntiInvolution qB) :
    AdmitsAntiInvolution (orthSum qA qB) := by
  obtain ⟨eA, hAanti, hAinv⟩ := hA
  obtain ⟨eB, hBanti, hBinv⟩ := hB
  refine ⟨prodEquiv eA eB, ?_, ?_⟩
  · intro x
    change qA (eA x.1) + qB (eB x.2) = -(qA x.1 + qB x.2)
    rw [hAanti x.1, hBanti x.2]
    abel
  · ext x
    · show eA (eA x.1) = x.1
      exact addEquiv_trans_self_apply hAinv x.1
    · show eB (eB x.2) = x.2
      exact addEquiv_trans_self_apply hBinv x.2

/-- Negation as an additive automorphism. -/
def negEquiv (A : Type*) [AddCommGroup A] : A ≃+ A where
  toFun := fun x => -x
  invFun := fun x => -x
  left_inv := by intro x; simp
  right_inv := by intro x; simp
  map_add' := by intro x y; simp [neg_add, add_comm]

/-- The standard anti-involution of `E_s`, `(x,y) ↦ (x,-y)`. -/
def Eanti (s : ℕ) : (ZMod (2 ^ s) × ZMod (2 ^ s)) ≃+ (ZMod (2 ^ s) × ZMod (2 ^ s)) :=
  prodEquiv (AddEquiv.refl _) (negEquiv _)

lemma zmod_val_neg (n : ℕ) [NeZero n] (a : ZMod n) :
    ((((-a).val : ℕ) : ZMod n)) = - ((a.val : ℕ) : ZMod n) := by
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

lemma Eform_anti (s : ℕ) (x y : ZMod (2 ^ s)) : Eform s (x, -y) = - Eform s (x, y) := by
  rw [Eform_apply, Eform_apply, frac_neg, frac_eq_iff]
  push_cast
  rw [zmod_val_neg]
  ring

theorem E_admitsAntiInvolution (s : ℕ) : AdmitsAntiInvolution (Eform s) := by
  refine ⟨Eanti s, ?_, ?_⟩
  · intro p
    rcases p with ⟨x, y⟩
    exact Eform_anti s x y
  · apply AddEquiv.ext
    intro p
    rcases p with ⟨x, y⟩
    simp [Eanti, prodEquiv, negEquiv]


/-! ## The blocks `F_1` and `F_2` -/

lemma F1_check : ∀ p : ZMod 2 × ZMod 2,
    (((Nnorm (p.1.val : ℤ) (p.2.val : ℤ) + Nnorm (p.1.val : ℤ) (p.2.val : ℤ) : ℤ) : ZMod 2) = 0) := by
  unfold Nnorm
  decide

theorem F1_admitsAntiInvolution : AdmitsAntiInvolution (Fform 1) := by
  refine ⟨AddEquiv.refl _, ?_, ?_⟩
  · intro p
    rw [Fform_eq_neg_iff]
    exact F1_check p
  · apply AddEquiv.ext
    intro p
    rfl

/-- The matrix `[[1,2],[2,3]]` over `ℤ/4`. -/
def F2map (p : ZMod 4 × ZMod 4) : ZMod 4 × ZMod 4 :=
  (p.1 + 2 * p.2, 2 * p.1 + 3 * p.2)

lemma F2map_apply (x y : ZMod 4) : F2map (x, y) = (x + 2 * y, 2 * x + 3 * y) := rfl

lemma F2map_sq (p : ZMod 4 × ZMod 4) : F2map (F2map p) = p := by
  rcases p with ⟨x, y⟩
  have h1 : (5 : ZMod 4) = 1 := by decide
  have h2 : (8 : ZMod 4) = 0 := by decide
  have h3 : (13 : ZMod 4) = 1 := by decide
  simp only [F2map]
  ext
  · ring_nf; rw [show (5 : ZMod 4) = 1 from h1, show (8 : ZMod 4) = 0 from h2]; ring
  · ring_nf; rw [show (8 : ZMod 4) = 0 from h2, show (13 : ZMod 4) = 1 from h3]; ring

def F2equiv : (ZMod 4 × ZMod 4) ≃+ (ZMod 4 × ZMod 4) where
  toFun := F2map
  invFun := F2map
  left_inv := F2map_sq
  right_inv := F2map_sq
  map_add' := by
    intro p q
    rcases p with ⟨x1, y1⟩
    rcases q with ⟨x2, y2⟩
    simp only [F2map, Prod.mk_add_mk]
    ext <;> ring

lemma F2_check : ∀ p : ZMod 4 × ZMod 4,
    (((Nnorm ((F2map p).1.val : ℤ) ((F2map p).2.val : ℤ)
       + Nnorm (p.1.val : ℤ) (p.2.val : ℤ) : ℤ) : ZMod 4) = 0) := by
  unfold Nnorm
  decide

theorem F2_admitsAntiInvolution : AdmitsAntiInvolution (Fform 2) := by
  refine ⟨F2equiv, ?_, ?_⟩
  · intro p
    rw [Fform_eq_neg_iff]
    exact F2_check p
  · apply AddEquiv.ext
    intro p
    exact F2map_sq p


/-! ## The exceptional pair `E_1 ⊕ F_3` -/

lemma four_mul_zmod_val_add (a b : ZMod 2) :
    (4 : ZMod 8) * (((a + b).val : ℕ) : ZMod 8) =
      (4 : ZMod 8) * ((a.val : ℕ) : ZMod 8) + (4 : ZMod 8) * ((b.val : ℕ) : ZMod 8) := by
  have h0 : ((((a + b).val : ℕ) : ℤ) : ZMod 2) =
      (((((a.val : ℕ) : ℤ) + ((b.val : ℕ) : ℤ)) : ℤ) : ZMod 2) := by
    push_cast
    exact zmod_val_add 2 a b
  have h := dvd_sub_of_zmod_eq h0
  obtain ⟨c, hc⟩ := h
  have h8 : (8 : ℤ) ∣ (4 * (((a + b).val : ℕ) : ℤ)) -
      (4 * ((((a.val : ℕ) : ℤ) + ((b.val : ℕ) : ℤ)))) := by
    refine ⟨c, ?_⟩
    push_cast at hc ⊢
    linarith
  have heq : (((4 * (((a + b).val : ℕ) : ℤ)) : ℤ) : ZMod 8) =
      (((4 * ((((a.val : ℕ) : ℤ) + ((b.val : ℕ) : ℤ)))) : ℤ) : ZMod 8) :=
    zmod_eq_of_dvd_sub (n := 8) h8
  push_cast at heq
  simpa [mul_add, add_comm, add_left_comm, add_assoc] using heq

abbrev E1F3Type := (ZMod (2 ^ 1) × ZMod (2 ^ 1)) × (ZMod (2 ^ 3) × ZMod (2 ^ 3))

/-- The explicit anti-involution of `E_1 ⊕ F_3` from the paper:
`σ(e₁) = e₁ + 4f₁`, `σ(e₂) = e₂ + 4f₂`, `σ(f₁) = e₁ + f₁ + 2f₂`, `σ(f₂) = e₂ + 6f₁ + 7f₂`,
written in integer coordinates. -/
def E1F3map (p : E1F3Type) : E1F3Type :=
  let x1 : ℤ := (p.1.1.val : ℤ)
  let x2 : ℤ := (p.1.2.val : ℤ)
  let y1 : ℤ := (p.2.1.val : ℤ)
  let y2 : ℤ := (p.2.2.val : ℤ)
  ( (((x1 + y1 : ℤ) : ZMod (2 ^ 1)), ((x2 + y2 : ℤ) : ZMod (2 ^ 1))),
    (((4 * x1 + y1 + 6 * y2 : ℤ) : ZMod (2 ^ 3)),
     ((4 * x2 + 2 * y1 + 7 * y2 : ℤ) : ZMod (2 ^ 3))) )

lemma E1F3map_add (p q : E1F3Type) : E1F3map (p + q) = E1F3map p + E1F3map q := by
  ext
  · simp only [E1F3map, Prod.fst_add, Prod.snd_add]
    push_cast
    rw [zmod_val_add 2 p.1.1 q.1.1, zmod_val_add_of_dvd (n := 8) (m := 2) (by norm_num) p.2.1 q.2.1]
    ring
  · simp only [E1F3map, Prod.fst_add, Prod.snd_add]
    push_cast
    rw [zmod_val_add 2 p.1.2 q.1.2, zmod_val_add_of_dvd (n := 8) (m := 2) (by norm_num) p.2.2 q.2.2]
    ring
  · simp only [E1F3map, Prod.fst_add, Prod.snd_add]
    push_cast
    rw [four_mul_zmod_val_add p.1.1 q.1.1,
        zmod_val_add 8 p.2.1 q.2.1, zmod_val_add 8 p.2.2 q.2.2]
    ring
  · simp only [E1F3map, Prod.fst_add, Prod.snd_add]
    push_cast
    rw [four_mul_zmod_val_add p.1.2 q.1.2,
        zmod_val_add 8 p.2.1 q.2.1, zmod_val_add 8 p.2.2 q.2.2]
    ring

set_option maxRecDepth 50000 in
lemma E1F3map_sq_all : ∀ p : E1F3Type, E1F3map (E1F3map p) = p := by
  unfold E1F3map
  decide

lemma E1F3map_sq (p : E1F3Type) : E1F3map (E1F3map p) = p := E1F3map_sq_all p

lemma frac_one_eq_frac_three (A : ℤ) : frac 1 A = frac 3 (4 * A) := by
  unfold frac
  congr 1
  push_cast
  ring

/-- The numerator of `E_1 ⊕ F_3` over the common denominator `2^3 = 8`. -/
def E13num (p : E1F3Type) : ℤ :=
  4 * ((p.1.1.val : ℤ) * (p.1.2.val : ℤ)) + Nnorm (p.2.1.val : ℤ) (p.2.2.val : ℤ)

lemma E1F3_q_apply (p : E1F3Type) :
    orthSum (Eform 1) (Fform 3) p = frac 3 (E13num p) := by
  unfold orthSum E13num
  rw [Eform_apply, Fform_apply, frac_one_eq_frac_three, frac_add]

set_option maxRecDepth 50000 in
lemma E1F3_check : ∀ p : E1F3Type,
    (((E13num (E1F3map p) + E13num p : ℤ) : ZMod (2 ^ 3)) = 0) := by
  unfold E13num E1F3map Nnorm
  decide

lemma E1F3_anti (p : E1F3Type) :
    orthSum (Eform 1) (Fform 3) (E1F3map p) = - orthSum (Eform 1) (Fform 3) p := by
  rw [E1F3_q_apply, E1F3_q_apply, frac_neg, frac_eq_iff]
  push_cast
  rw [eq_neg_iff_add_eq_zero]
  have h := E1F3_check p
  push_cast at h
  exact h

def E1F3equiv : E1F3Type ≃+ E1F3Type where
  toFun := E1F3map
  invFun := E1F3map
  left_inv := E1F3map_sq
  right_inv := E1F3map_sq
  map_add' := E1F3map_add

theorem E1F3_admitsAntiInvolution :
    AdmitsAntiInvolution (orthSum (Eform 1) (Fform 3)) := by
  refine ⟨E1F3equiv, ?_, ?_⟩
  · intro p
    exact E1F3_anti p
  · apply AddEquiv.ext
    intro p
    exact E1F3map_sq p



lemma pow_two_eq_mul (k : ℕ) (hk : 1 ≤ k) :
    ((2 ^ k : ℕ) : ℤ) = 2 * ((2 ^ (k - 1) : ℕ) : ℤ) := by
  have h : k = (k - 1) + 1 := by omega
  conv_lhs => rw [h]
  push_cast; ring

lemma exists_y0 (k : ℕ) (hk : 2 ≤ k) : ∃ y : ℤ, ((2 ^ k : ℕ) : ℤ) ∣ y ^ 2 + y + 2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge k 2 with hlt | hge
    · have hk1 : k = 1 := by omega
      subst hk1
      exact ⟨1, by norm_num⟩
    · obtain ⟨y, c, hc⟩ := ih hge
      rcases Int.even_or_odd' c with ⟨c', hc' | hc'⟩
      · refine ⟨y, ?_⟩
        have hpow : ((2 ^ (k + 1) : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) * 2 := by push_cast; ring
        refine ⟨c', ?_⟩
        rw [hpow, hc, hc']; ring
      · refine ⟨y + ((2 ^ k : ℕ) : ℤ), ?_⟩
        have hpow : ((2 ^ (k + 1) : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) * 2 := by push_cast; ring
        have h2k := pow_two_eq_mul k (by omega : 1 ≤ k)
        refine ⟨c' + y + 1 + ((2 ^ (k - 1) : ℕ) : ℤ), ?_⟩
        have hc2 : c = 2 * c' + 1 := hc'
        rw [hc2] at hc
        have expand : (y + ((2 ^ k : ℕ) : ℤ)) ^ 2 + (y + ((2 ^ k : ℕ) : ℤ)) + 2
            = (y ^ 2 + y + 2) + ((2 ^ k : ℕ) : ℤ) * (2 * y + 1) + ((2 ^ k : ℕ) : ℤ) ^ 2 := by ring
        rw [hpow, expand, hc, h2k]
        ring

lemma exists_sqrt_unit (k : ℕ) (hk : 3 ≤ k) (c : ℤ) (hc8 : (8 : ℤ) ∣ c - 1) :
    ∃ u : ℤ, Odd u ∧ ((2 ^ k : ℕ) : ℤ) ∣ u ^ 2 - c := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge k 3 with hlt | hge
    · have hk3 : k = 2 := by omega
      subst hk3
      refine ⟨1, by decide, ?_⟩
      have h : (8 : ℤ) ∣ 1 ^ 2 - c := by
        have := hc8
        obtain ⟨t, ht⟩ := this
        exact ⟨-t, by linarith⟩
      simpa using h
    · obtain ⟨u, huodd, c', hc'⟩ := ih hge
      rcases Int.even_or_odd' c' with ⟨c'', hc'' | hc''⟩
      · refine ⟨u, huodd, ?_⟩
        have hpow : ((2 ^ (k + 1) : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) * 2 := by push_cast; ring
        refine ⟨c'', ?_⟩
        rw [hpow, hc', hc'']; ring
      · obtain ⟨a, ha⟩ := huodd
        refine ⟨u + ((2 ^ (k - 1) : ℕ) : ℤ), ?_, ?_⟩
        · refine ⟨a + ((2 ^ (k - 2) : ℕ) : ℤ), ?_⟩
          have h2 : ((2 ^ (k - 1) : ℕ) : ℤ) = 2 * ((2 ^ (k - 2) : ℕ) : ℤ) := by
            have hk2 : k - 1 = (k - 2) + 1 := by omega
            conv_lhs => rw [hk2]
            push_cast; ring
          rw [h2, ha]; ring
        · have hpow : ((2 ^ (k + 1) : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) * 2 := by push_cast; ring
          have h2k := pow_two_eq_mul k (by omega : 1 ≤ k)
          have h2k2 : ((2 ^ (k - 1) : ℕ) : ℤ) = 2 * ((2 ^ (k - 2) : ℕ) : ℤ) := by
            have h := pow_two_eq_mul (k - 1) (by omega : 1 ≤ k - 1)
            have hk' : k - 1 - 1 = k - 2 := by omega
            rwa [hk'] at h
          have h2k3 : ((2 ^ (k - 2) : ℕ) : ℤ) = 2 * ((2 ^ (k - 3) : ℕ) : ℤ) := by
            have h := pow_two_eq_mul (k - 2) (by omega : 1 ≤ k - 2)
            have hk' : k - 2 - 1 = k - 3 := by omega
            rwa [hk'] at h
          refine ⟨c'' + a + 1 + ((2 ^ (k - 3) : ℕ) : ℤ), ?_⟩
          have hc2 : c' = 2 * c'' + 1 := hc''
          rw [hc2] at hc'
          have expand : (u + ((2 ^ (k - 1) : ℕ) : ℤ)) ^ 2 - c
              = (u ^ 2 - c) + ((2 ^ (k - 1) : ℕ) : ℤ) * (2 * u) + ((2 ^ (k - 1) : ℕ) : ℤ) ^ 2 := by ring
          rw [hpow, expand, hc', h2k, h2k2, h2k3, ha]
          ring

lemma exists_sqrt_neg_five_thirds (k : ℕ) (hk : 3 ≤ k) :
    ∃ w : ℤ, Odd w ∧ ((2 ^ k : ℕ) : ℤ) ∣ 3 * w ^ 2 + 5 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge k 3 with hlt | hge
    · have hk3 : k = 2 := by omega
      subst hk3
      exact ⟨1, by decide, by norm_num⟩
    · obtain ⟨w, hwodd, c, hc⟩ := ih hge
      rcases Int.even_or_odd' c with ⟨c', hc' | hc'⟩
      · refine ⟨w, hwodd, ?_⟩
        have hpow : ((2 ^ (k + 1) : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) * 2 := by push_cast; ring
        refine ⟨c', ?_⟩
        rw [hpow, hc, hc']; ring
      · obtain ⟨a, ha⟩ := hwodd
        refine ⟨w + ((2 ^ (k - 1) : ℕ) : ℤ), ?_, ?_⟩
        · refine ⟨a + ((2 ^ (k - 2) : ℕ) : ℤ), ?_⟩
          have h2 : ((2 ^ (k - 1) : ℕ) : ℤ) = 2 * ((2 ^ (k - 2) : ℕ) : ℤ) := by
            have hk2 : k - 1 = (k - 2) + 1 := by omega
            conv_lhs => rw [hk2]
            push_cast; ring
          rw [h2, ha]; ring
        · have hpow : ((2 ^ (k + 1) : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) * 2 := by push_cast; ring
          have h2k := pow_two_eq_mul k (by omega : 1 ≤ k)
          have h2k2 : ((2 ^ (k - 1) : ℕ) : ℤ) = 2 * ((2 ^ (k - 2) : ℕ) : ℤ) := by
            have h := pow_two_eq_mul (k - 1) (by omega : 1 ≤ k - 1)
            have hk' : k - 1 - 1 = k - 2 := by omega
            rwa [hk'] at h
          have h2k3 : ((2 ^ (k - 2) : ℕ) : ℤ) = 2 * ((2 ^ (k - 3) : ℕ) : ℤ) := by
            have h := pow_two_eq_mul (k - 2) (by omega : 1 ≤ k - 2)
            have hk' : k - 2 - 1 = k - 3 := by omega
            rwa [hk'] at h
          refine ⟨c' + 3 * a + 2 + 3 * ((2 ^ (k - 3) : ℕ) : ℤ), ?_⟩
          have hc2 : c = 2 * c' + 1 := hc'
          rw [hc2] at hc
          have expand : 3 * (w + ((2 ^ (k - 1) : ℕ) : ℤ)) ^ 2 + 5
              = (3 * w ^ 2 + 5) + ((2 ^ (k - 1) : ℕ) : ℤ) * (6 * w)
                + 3 * ((2 ^ (k - 1) : ℕ) : ℤ) ^ 2 := by ring
          rw [hpow, expand, hc, h2k, h2k2, h2k3, ha]
          ring

/-! ## The doubling lemma and the `F_s` anti-isometry -/

lemma admitsAntiInvolution_self_of_antiIsometry {A : Type*} [AddCommGroup A] {q : A → QZ}
    (φ : A ≃+ A) (hφ : IsAntiIsometry q φ) : AdmitsAntiInvolution (orthSum q q) := by
  have hsymm : ∀ y, q (φ.symm y) = - q y := by
    intro y
    have h := hφ (φ.symm y)
    simp only [AddEquiv.apply_symm_apply] at h
    rw [h]; simp
  let e : A × A ≃+ A × A :=
    { toFun := fun p => (φ.symm p.2, φ p.1)
      invFun := fun p => (φ.symm p.2, φ p.1)
      left_inv := by intro p; rcases p with ⟨x, y⟩; simp
      right_inv := by intro p; rcases p with ⟨x, y⟩; simp
      map_add' := by intro p q; ext <;> simp }
  refine ⟨e, ?_, ?_⟩
  · intro p
    rcases p with ⟨x, y⟩
    change q (φ.symm y) + q (φ x) = -(q x + q y)
    rw [hsymm y, hφ x]
    abel
  · apply AddEquiv.ext
    intro p
    rcases p with ⟨x, y⟩
    simp [e]

/-- The matrix `[[1,-y],[y,1+y]]` acting on `(ℤ/2^s)^2`. -/
noncomputable def FsPhiMap (s : ℕ) (y : ℤ) (p : ZMod (2 ^ s) × ZMod (2 ^ s)) :
    ZMod (2 ^ s) × ZMod (2 ^ s) :=
  (p.1 - (y : ZMod (2 ^ s)) * p.2,
    (y : ZMod (2 ^ s)) * p.1 + (1 + (y : ZMod (2 ^ s))) * p.2)

/-- Its inverse matrix `-adj = [[-1-y,-y],[y,-1]]`. -/
noncomputable def FsPhiInv (s : ℕ) (y : ℤ) (p : ZMod (2 ^ s) × ZMod (2 ^ s)) :
    ZMod (2 ^ s) × ZMod (2 ^ s) :=
  (-(1 + (y : ZMod (2 ^ s))) * p.1 - (y : ZMod (2 ^ s)) * p.2,
    (y : ZMod (2 ^ s)) * p.1 - p.2)

lemma Fs_det_eq (s : ℕ) (y : ℤ) (hy : ((2 ^ (s + 1) : ℕ) : ℤ) ∣ y ^ 2 + y + 2) :
    (y : ZMod (2 ^ s)) ^ 2 + (y : ZMod (2 ^ s)) + 1 = -1 := by
  have hdvd : ((2 ^ s : ℕ) : ℤ) ∣ y ^ 2 + y + 2 := by
    have h2 : ((2 ^ s : ℕ) : ℤ) ∣ ((2 ^ (s + 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow 2 (by omega : s ≤ s + 1)
    exact dvd_trans h2 hy
  have h0 : ((y ^ 2 + y + 2 : ℤ) : ZMod (2 ^ s)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hdvd
  push_cast at h0
  linear_combination h0

lemma FsPhi_left_inv (s : ℕ) (y : ℤ) (hy : ((2 ^ (s + 1) : ℕ) : ℤ) ∣ y ^ 2 + y + 2)
    (p : ZMod (2 ^ s) × ZMod (2 ^ s)) : FsPhiMap s y (FsPhiInv s y p) = p := by
  have hdet := Fs_det_eq s y hy
  rcases p with ⟨x, z⟩
  simp only [FsPhiMap, FsPhiInv]
  ext
  · linear_combination (-x) * hdet
  · linear_combination (-z) * hdet

lemma FsPhi_right_inv (s : ℕ) (y : ℤ) (hy : ((2 ^ (s + 1) : ℕ) : ℤ) ∣ y ^ 2 + y + 2)
    (p : ZMod (2 ^ s) × ZMod (2 ^ s)) : FsPhiInv s y (FsPhiMap s y p) = p := by
  have hdet := Fs_det_eq s y hy
  rcases p with ⟨x, z⟩
  simp only [FsPhiMap, FsPhiInv]
  ext
  · linear_combination (-x) * hdet
  · linear_combination (-z) * hdet

lemma FsPhi_add (s : ℕ) (y : ℤ) (p q : ZMod (2 ^ s) × ZMod (2 ^ s)) :
    FsPhiMap s y (p + q) = FsPhiMap s y p + FsPhiMap s y q := by
  rcases p with ⟨x1, z1⟩
  rcases q with ⟨x2, z2⟩
  simp only [FsPhiMap, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
  ext <;> ring

lemma FsPhi_anti (s : ℕ) (y : ℤ) (hy : ((2 ^ (s + 1) : ℕ) : ℤ) ∣ y ^ 2 + y + 2)
    (p : ZMod (2 ^ s) × ZMod (2 ^ s)) :
    Fform s (FsPhiMap s y p) = - Fform s p := by
  have hdet := Fs_det_eq s y hy
  rw [Fform_eq_neg_iff]
  rcases p with ⟨x, z⟩
  have hm1 : (((FsPhiMap s y (x, z)).1.val : ℕ) : ZMod (2 ^ s)) =
      (x : ZMod (2 ^ s)) - (y : ZMod (2 ^ s)) * (z : ZMod (2 ^ s)) := by
    rw [ZMod.natCast_zmod_val]; rfl
  have hm2 : (((FsPhiMap s y (x, z)).2.val : ℕ) : ZMod (2 ^ s)) =
      (y : ZMod (2 ^ s)) * (x : ZMod (2 ^ s)) + (1 + (y : ZMod (2 ^ s))) * (z : ZMod (2 ^ s)) := by
    rw [ZMod.natCast_zmod_val]; rfl
  have key : (((Nnorm ((FsPhiMap s y (x, z)).1.val : ℤ) ((FsPhiMap s y (x, z)).2.val : ℤ)
      + Nnorm (x.val : ℤ) (z.val : ℤ) : ℤ) : ZMod (2 ^ s))) = 0 := by
    push_cast [Nnorm]
    rw [hm1, hm2, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hpoly : ((x : ZMod (2 ^ s)) - (y : ZMod (2 ^ s)) * (z : ZMod (2 ^ s))) ^ 2
        + ((x : ZMod (2 ^ s)) - (y : ZMod (2 ^ s)) * (z : ZMod (2 ^ s)))
          * ((y : ZMod (2 ^ s)) * (x : ZMod (2 ^ s)) + (1 + (y : ZMod (2 ^ s))) * (z : ZMod (2 ^ s)))
        + ((y : ZMod (2 ^ s)) * (x : ZMod (2 ^ s)) + (1 + (y : ZMod (2 ^ s))) * (z : ZMod (2 ^ s))) ^ 2
        + ((x : ZMod (2 ^ s)) ^ 2 + (x : ZMod (2 ^ s)) * (z : ZMod (2 ^ s)) + (z : ZMod (2 ^ s)) ^ 2)
        = (1 + (y : ZMod (2 ^ s)) + (y : ZMod (2 ^ s)) ^ 2 + 1)
          * ((x : ZMod (2 ^ s)) ^ 2 + (x : ZMod (2 ^ s)) * (z : ZMod (2 ^ s)) + (z : ZMod (2 ^ s)) ^ 2) := by ring
    rw [hpoly]
    have h2 : (1 + (y : ZMod (2 ^ s)) + (y : ZMod (2 ^ s)) ^ 2 + 1) = 0 := by
      linear_combination hdet
    rw [h2, zero_mul]
  exact key

theorem Fs_admitsAntiIsometry (s : ℕ) (hs : 1 ≤ s) :
    ∃ φ : (ZMod (2 ^ s) × ZMod (2 ^ s)) ≃+ (ZMod (2 ^ s) × ZMod (2 ^ s)),
      IsAntiIsometry (Fform s) φ := by
  obtain ⟨y, hy⟩ := exists_y0 (s + 1) (by omega)
  let φ : (ZMod (2 ^ s) × ZMod (2 ^ s)) ≃+ (ZMod (2 ^ s) × ZMod (2 ^ s)) :=
    { toFun := FsPhiMap s y
      invFun := FsPhiInv s y
      left_inv := FsPhi_right_inv s y hy
      right_inv := FsPhi_left_inv s y hy
      map_add' := FsPhi_add s y }
  exact ⟨φ, fun p => FsPhi_anti s y hy p⟩

theorem Fs_self_admitsAntiInvolution (s : ℕ) (hs : 1 ≤ s) :
    AdmitsAntiInvolution (orthSum (Fform s) (Fform s)) := by
  obtain ⟨φ, hφ⟩ := Fs_admitsAntiIsometry s hs
  exact admitsAntiInvolution_self_of_antiIsometry φ hφ


lemma QZ.coe_div_two_mul' {k : ℕ} (A : ℤ) :
    ((((A : ℝ) / ((2 : ℝ) ^ k) : ℝ) : QZ)) = ((((2 * A : ℤ) : ℝ) / ((2 : ℝ) ^ (k + 1)) : ℝ) : QZ) := by
  have h : ((A : ℝ) / ((2:ℝ)^k)) = (((2*A : ℤ) : ℝ) / ((2:ℝ)^(k+1))) := by
    push_cast
    field_simp
    ring
  rw [h]

/-- Evaluation of an additive automorphism of `ZMod (2^r) × ZMod (2^(r-1))` on generators. -/
lemma apply_eq_gen {r : ℕ}
    (f : (ZMod (2 ^ r) × ZMod (2 ^ (r - 1))) ≃+
      (ZMod (2 ^ r) × ZMod (2 ^ (r - 1)))) (x : ZMod (2 ^ r)) (y : ZMod (2 ^ (r - 1))) :
    f (x, y) = (x.val : ℤ) • f (1, 0) + (y.val : ℤ) • f (0, 1) := by
  have hxy : (x, y) = (x.val : ℤ) • ((1 : ZMod (2 ^ r)), (0 : ZMod (2 ^ (r - 1))))
      + (y.val : ℤ) • ((0 : ZMod (2 ^ r)), (1 : ZMod (2 ^ (r - 1)))) := by
    ext
    · simp
    · simp
  rw [hxy, map_add, map_zsmul, map_zsmul]

/-- Evaluation of `CpairForm` at an integer pair `(α, β)`. -/
lemma eval_int_pair (r : ℕ) (hr2 : 2 ≤ r) (a b α β : ℤ) :
    CpairForm r a b (((α : ℤ) : ZMod (2 ^ r)), ((β : ℤ) : ZMod (2 ^ (r - 1)))) =
      (((a * α ^ 2 + 2 * b * β ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1)) : QZ) := by
  unfold CpairForm
  rw [Cform_intCast r (by omega) a α, Cform_intCast (r - 1) (by omega) b β]
  have hpow : r - 1 + 1 = r := by omega
  rw [hpow]
  rw [QZ.coe_div_two_mul' (k := r) (A := b * β ^ 2)]
  rw [QZ.coe_div_add_pow]
  congr 2
  ring

lemma eval_e1 (r : ℕ) (hr2 : 2 ≤ r) (a b : ℤ) :
    CpairForm r a b ((1 : ZMod (2 ^ r)), (0 : ZMod (2 ^ (r - 1)))) =
      ((((a : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1))) : QZ) := by
  have h := eval_int_pair r hr2 a b 1 0
  simpa using h

lemma eval_e2 (r : ℕ) (hr2 : 2 ≤ r) (a b : ℤ) :
    CpairForm r a b ((0 : ZMod (2 ^ r)), (1 : ZMod (2 ^ (r - 1)))) =
      ((((b : ℤ) : ℝ) / ((2 : ℝ) ^ r)) : QZ) := by
  have h := eval_int_pair r hr2 a b 0 1
  simp only [Int.cast_zero, Int.cast_one, mul_zero, zero_pow two_ne_zero, mul_one, zero_add,
    Int.cast_mul, Int.cast_ofNat] at h
  rw [h, QZ.coe_div_two_mul' (k := r) (A := b)]
  congr 1
  push_cast
  ring

lemma eval_e1e2 (r : ℕ) (hr2 : 2 ≤ r) (a b : ℤ) :
    CpairForm r a b ((1 : ZMod (2 ^ r)), (1 : ZMod (2 ^ (r - 1)))) =
      ((((a + 2 * b : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1))) : QZ) := by
  have h := eval_int_pair r hr2 a b 1 1
  simpa using h

/-! ### Arithmetic core of the proof of Theorem 3.1 -/

lemma odd_sq_mod_eight {x : ℤ} (hx : Odd x) : (8 : ℤ) ∣ x ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := hx
  have he : Even (k * (k + 1)) := Int.even_mul_succ_self k
  obtain ⟨m, hm⟩ := he
  refine ⟨m, ?_⟩
  have h2 : (2 * k + 1) ^ 2 - 1 = 4 * (k * (k + 1)) := by ring
  rw [h2, hm]; ring

lemma odd_sq_mod_four {x : ℤ} (hx : Odd x) : (4 : ℤ) ∣ x ^ 2 - 1 := by
  obtain ⟨m, hm⟩ := odd_sq_mod_eight hx
  exact ⟨2 * m, by linarith [hm]⟩

lemma step_beta_odd {r : ℕ} (hr : 2 ≤ r) {a b α β : ℤ} (ha : Odd a) (hα : Odd α)
    (hA1 : ((2 ^ (r + 1) : ℕ) : ℤ) ∣ a * (α ^ 2 + 1) + 2 * b * β ^ 2) : Odd β := by
  by_contra hβ
  rw [Int.not_odd_iff_even] at hβ
  obtain ⟨k, hk⟩ := hβ
  have h8 : (8 : ℤ) ∣ a * (α ^ 2 + 1) + 2 * b * β ^ 2 := by
    have hd : (8 : ℤ) ∣ ((2 ^ (r + 1) : ℕ) : ℤ) := by
      have : (8 : ℤ) = ((2 ^ 3 : ℕ) : ℤ) := by norm_num
      rw [this]; exact_mod_cast Nat.pow_dvd_pow 2 (by omega : 3 ≤ r + 1)
    exact dvd_trans hd hA1
  have hα8 : (8 : ℤ) ∣ α ^ 2 - 1 := odd_sq_mod_eight hα
  have hβ8 : (8 : ℤ) ∣ 2 * b * β ^ 2 := by
    refine ⟨b * k ^ 2, ?_⟩
    rw [hk]; ring
  have hdiv : (8 : ℤ) ∣ a * (α ^ 2 - 1) := by
    obtain ⟨m, hm⟩ := hα8
    exact ⟨a * m, by rw [hm]; ring⟩
  have h2a : (8 : ℤ) ∣ 2 * a := by
    have h1 : a * (α ^ 2 + 1) + 2 * b * β ^ 2
        = a * (α ^ 2 - 1) + 2 * a + 2 * b * β ^ 2 := by ring
    rw [h1] at h8
    obtain ⟨m1, hm1⟩ := hdiv
    obtain ⟨m2, hm2⟩ := hβ8
    obtain ⟨m, hm⟩ := h8
    exact ⟨m - m1 - m2, by linarith⟩
  obtain ⟨m, hm⟩ := h2a
  obtain ⟨k2, hk2⟩ := ha
  omega

lemma step_gamma'_odd_ge3 {r : ℕ} (hr : 3 ≤ r) {a b γ' δ : ℤ} (hb : Odd b) (hδ : Odd δ)
    (hA2 : ((2 ^ r : ℕ) : ℤ) ∣ 2 * a * γ' ^ 2 + b * (δ ^ 2 + 1)) : Odd γ' := by
  by_contra hγ'
  rw [Int.not_odd_iff_even] at hγ'
  obtain ⟨k, hk⟩ := hγ'
  have h8 : (8 : ℤ) ∣ 2 * a * γ' ^ 2 + b * (δ ^ 2 + 1) := by
    have hd : (8 : ℤ) ∣ ((2 ^ r : ℕ) : ℤ) := by
      have : (8 : ℤ) = ((2 ^ 3 : ℕ) : ℤ) := by norm_num
      rw [this]; exact_mod_cast Nat.pow_dvd_pow 2 (by omega : 3 ≤ r)
    exact dvd_trans hd hA2
  have hδ8 : (8 : ℤ) ∣ δ ^ 2 - 1 := odd_sq_mod_eight hδ
  have h4 : (4 : ℤ) ∣ a * γ' ^ 2 + b := by
    have h1 : 2 * a * γ' ^ 2 + b * (δ ^ 2 + 1) = 2 * (a * γ' ^ 2 + b) + b * (δ ^ 2 - 1) := by ring
    rw [h1] at h8
    have hb8 : (8 : ℤ) ∣ b * (δ ^ 2 - 1) := by
      obtain ⟨m1, hm1⟩ := hδ8
      exact ⟨b * m1, by rw [hm1]; ring⟩
    obtain ⟨m, hm⟩ := h8
    obtain ⟨m2, hm2⟩ := hb8
    refine ⟨m - m2, ?_⟩
    linarith
  have hγ4 : (4 : ℤ) ∣ a * γ' ^ 2 := by
    refine ⟨a * k ^ 2, ?_⟩
    rw [hk]; ring
  obtain ⟨m, hm⟩ := h4
  obtain ⟨m2, hm2⟩ := hγ4
  obtain ⟨kb, hkb⟩ := hb
  omega

lemma step_gamma'_odd_eq2 {a b α β γ' δ : ℤ} (hb : Odd b) (hα : Odd α) (hβ : Odd β) (hδ : Odd δ)
    (hA3 : (2 : ℤ) ∣ a * α * γ' + b * β * δ) : Odd γ' := by
  by_contra hγ'
  rw [Int.not_odd_iff_even] at hγ'
  have heven : Even (a * α * γ') := by
    obtain ⟨k, hk⟩ := hγ'
    exact ⟨a * α * k, by rw [hk]; ring⟩
  have hodd : Odd (b * β * δ) := (hb.mul hβ).mul hδ
  obtain ⟨m, hm⟩ := hA3
  obtain ⟨k1, hk1⟩ := heven
  obtain ⟨k2, hk2⟩ := hodd
  omega

lemma final_contradiction {r : ℕ} (hr : 2 ≤ r) {α β γ' : ℤ} (hα : Odd α) (hβ : Odd β) (hγ' : Odd γ')
    (hS1 : ((2 ^ r : ℕ) : ℤ) ∣ α ^ 2 + 2 * β * γ' - 1) : False := by
  have h4 : (4 : ℤ) ∣ α ^ 2 + 2 * β * γ' - 1 := by
    have hd : (4 : ℤ) ∣ ((2 ^ r : ℕ) : ℤ) := by
      have : (4 : ℤ) = ((2 ^ 2 : ℕ) : ℤ) := by norm_num
      rw [this]; exact_mod_cast Nat.pow_dvd_pow 2 (by omega : 2 ≤ r)
    exact dvd_trans hd hS1
  have hα4 : (4 : ℤ) ∣ α ^ 2 - 1 := odd_sq_mod_four hα
  have h2 : (4 : ℤ) ∣ 2 * (β * γ') := by
    obtain ⟨m, hm⟩ := h4
    obtain ⟨m2, hm2⟩ := hα4
    refine ⟨m - m2, ?_⟩
    linarith [hm, hm2]
  have hdivide : (2 : ℤ) ∣ β * γ' := by
    obtain ⟨m, hm⟩ := h2
    exact ⟨m, by linarith⟩
  obtain ⟨k, hk⟩ := hdivide
  obtain ⟨kβ, hkβ⟩ := hβ
  obtain ⟨kγ, hkγ⟩ := hγ'
  rw [hkβ, hkγ] at hk
  have hexp : (2 * kβ + 1) * (2 * kγ + 1) = 2 * (2 * kβ * kγ + kβ + kγ) + 1 := by ring
  rw [hexp] at hk
  omega

/-! ## Theorem 3.1: consecutive cyclic exponents -/

/-- **Theorem 3.1** (Paper 2 §3.2): for `r ≥ 2` and odd `a, b`, the form
`C_r(a) ⊕ C_{r-1}(b)` admits no anti-involution. -/
theorem theorem_3_1 (r : ℕ) (hr : 2 ≤ r) (a b : ℤ) (ha : Odd a) (hb : Odd b) :
    ¬ AdmitsAntiInvolution (CpairForm r a b) := by
  rintro ⟨σ, hanti, hinv⟩
  have hr1 : 1 ≤ r := by omega
  have hσ2 : ∀ x, σ (σ x) = x := by
    intro x
    have := congrArg (fun f : (ZMod (2 ^ r) × ZMod (2 ^ (r - 1))) ≃+
      (ZMod (2 ^ r) × ZMod (2 ^ (r - 1))) => f x) hinv
    simpa using this
  let e1 : ZMod (2 ^ r) × ZMod (2 ^ (r - 1)) := (1, 0)
  let e2 : ZMod (2 ^ r) × ZMod (2 ^ (r - 1)) := (0, 1)
  let u := σ e1
  let v := σ e2
  set α : ℤ := ((u.1).val : ℤ)
  set β : ℤ := ((u.2).val : ℤ)
  set γ : ℤ := ((v.1).val : ℤ)
  set δ : ℤ := ((v.2).val : ℤ)
  have hu_coord : u = ((α : ZMod (2 ^ r)), (β : ZMod (2 ^ (r - 1)))) := by
    ext
    · show u.1 = ((α : ℤ) : ZMod (2 ^ r))
      rw [← ZMod.natCast_zmod_val u.1]
      simp [α]
    · show u.2 = ((β : ℤ) : ZMod (2 ^ (r - 1)))
      rw [← ZMod.natCast_zmod_val u.2]
      simp [β]
  have hv_coord : v = ((γ : ZMod (2 ^ r)), (δ : ZMod (2 ^ (r - 1)))) := by
    ext
    · show v.1 = ((γ : ℤ) : ZMod (2 ^ r))
      rw [← ZMod.natCast_zmod_val v.1]
      simp [γ]
    · show v.2 = ((δ : ℤ) : ZMod (2 ^ (r - 1)))
      rw [← ZMod.natCast_zmod_val v.2]
      simp [δ]
  -- γ is even: `2^(r-1) • v = 0`
  have hv_torsion : ((2 ^ (r - 1) : ℕ) : ℤ) • v = 0 := by
    have he2_torsion : ((2 ^ (r - 1) : ℕ) : ℤ) • e2 = 0 := by
      ext
      · show (((2 ^ (r - 1) : ℕ) : ℤ) • (0 : ZMod (2 ^ r))) = 0
        simp
      · show (((2 ^ (r - 1) : ℕ) : ℤ) • (1 : ZMod (2 ^ (r - 1)))) = 0
        rw [zsmul_eq_mul, mul_one]
        have hself : (((2 ^ (r - 1) : ℕ) : ℤ) : ZMod (2 ^ (r - 1))) = 0 := by
          rw [← Int.cast_natCast]
          exact_mod_cast ZMod.natCast_self (2 ^ (r - 1))
        exact hself
    have hv_eq : v = σ e2 := rfl
    rw [hv_eq, ← map_zsmul, he2_torsion, map_zero]
  have hγfirst : ((((2 ^ (r - 1) : ℕ) : ℤ) * γ : ℤ) : ZMod (2 ^ r)) = 0 := by
    have h := congrArg Prod.fst hv_torsion
    rw [hv_coord] at h
    simpa [zsmul_eq_mul] using h
  have hγdvd : ((2 ^ r : ℕ) : ℤ) ∣ ((2 ^ (r - 1) : ℕ) : ℤ) * γ := by
    have h := hγfirst
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    simpa using h
  have hγeven : (2 : ℤ) ∣ γ := by
    have hpow : ((2 ^ r : ℕ) : ℤ) = ((2 ^ (r - 1) : ℕ) : ℤ) * 2 := by
      have hr' : r = (r - 1) + 1 := by omega
      conv_lhs => rw [hr']
      push_cast; ring
    rw [hpow] at hγdvd
    exact (mul_dvd_mul_iff_left (by positivity : ((2 ^ (r - 1) : ℕ) : ℤ) ≠ 0)).mp hγdvd
  obtain ⟨γ', hγ'⟩ := hγeven
  -- equations from `σ u = e1` and `σ v = e2`
  have hσu : σ u = e1 := hσ2 e1
  have hσv : σ v = e2 := hσ2 e2
  have hσu_eq : (α : ℤ) • u + (β : ℤ) • v = e1 := by
    have h := apply_eq_gen σ u.1 u.2
    have hu : (u.1, u.2) = u := rfl
    rw [hu, hσu] at h
    simpa [α, β] using h.symm
  have hσv_eq : (γ : ℤ) • u + (δ : ℤ) • v = e2 := by
    have h := apply_eq_gen σ v.1 v.2
    have hv : (v.1, v.2) = v := rfl
    rw [hv, hσv] at h
    simpa [γ, δ] using h.symm
  -- (S1) and (S4) congruences
  have hS1_z : (((α ^ 2 + β * γ : ℤ)) : ZMod (2 ^ r)) = ((1 : ℤ) : ZMod (2 ^ r)) := by
    have h := congrArg Prod.fst hσu_eq
    rw [hu_coord, hv_coord] at h
    simp at h
    simpa [e1, pow_two] using h
  have hS4_z : (((β * γ + δ ^ 2 : ℤ)) : ZMod (2 ^ (r - 1))) = ((1 : ℤ) : ZMod (2 ^ (r - 1))) := by
    have h := congrArg Prod.snd hσv_eq
    rw [hu_coord, hv_coord] at h
    simp at h
    simpa [e2, pow_two, mul_comm] using h
  -- α odd
  have hαodd : Odd α := by
    have h2dvd : (2 : ℤ) ∣ α ^ 2 + β * γ - 1 := by
      have h : ((2 ^ r : ℕ) : ℤ) ∣ α ^ 2 + β * γ - 1 := dvd_sub_of_zmod_eq hS1_z
      have hd : (2 : ℤ) ∣ ((2 ^ r : ℕ) : ℤ) := by
        have : (2 : ℤ) = ((2 ^ 1 : ℕ) : ℤ) := by norm_num
        rw [this]; exact_mod_cast Nat.pow_dvd_pow 2 (by omega : 1 ≤ r)
      exact dvd_trans hd h
    have hβγ : (2 : ℤ) ∣ β * γ := by
      exact ⟨β * γ', by rw [hγ']; ring⟩
    have h2 : (2 : ℤ) ∣ α ^ 2 - 1 := by
      obtain ⟨c1, hc1⟩ := h2dvd
      obtain ⟨c2, hc2⟩ := hβγ
      exact ⟨c1 - c2, by linarith⟩
    by_contra hcon
    rw [Int.not_odd_iff_even] at hcon
    obtain ⟨k, hk⟩ := hcon
    obtain ⟨c, hc⟩ := h2
    rw [hk] at hc
    have hexp : (k + k) ^ 2 - 1 = 4 * k ^ 2 - 1 := by ring
    rw [hexp] at hc
    omega
  -- δ odd
  have hδodd : Odd δ := by
    have h2dvd : (2 : ℤ) ∣ β * γ + δ ^ 2 - 1 := by
      have h : ((2 ^ (r - 1) : ℕ) : ℤ) ∣ β * γ + δ ^ 2 - 1 := dvd_sub_of_zmod_eq hS4_z
      have hd : (2 : ℤ) ∣ ((2 ^ (r - 1) : ℕ) : ℤ) := by
        have : (2 : ℤ) = ((2 ^ 1 : ℕ) : ℤ) := by norm_num
        rw [this]; exact_mod_cast Nat.pow_dvd_pow 2 (by omega : 1 ≤ r - 1)
      exact dvd_trans hd h
    have hβγ : (2 : ℤ) ∣ β * γ := by
      exact ⟨β * γ', by rw [hγ']; ring⟩
    have h2 : (2 : ℤ) ∣ δ ^ 2 - 1 := by
      obtain ⟨c1, hc1⟩ := h2dvd
      obtain ⟨c2, hc2⟩ := hβγ
      exact ⟨c1 - c2, by linarith⟩
    by_contra hcon
    rw [Int.not_odd_iff_even] at hcon
    obtain ⟨k, hk⟩ := hcon
    obtain ⟨c, hc⟩ := h2
    rw [hk] at hc
    have hexp : (k + k) ^ 2 - 1 = 4 * k ^ 2 - 1 := by ring
    rw [hexp] at hc
    omega
  -- (S1) with γ = 2γ'
  have hS1 : ((2 ^ r : ℕ) : ℤ) ∣ α ^ 2 + 2 * β * γ' - 1 := by
    have h := dvd_sub_of_zmod_eq hS1_z
    have h' : α ^ 2 + β * γ - 1 = α ^ 2 + 2 * β * γ' - 1 := by rw [hγ']; ring
    rwa [h'] at h
  -- (A1) from q(u) = -q(e1)
  have hqu : CpairForm r a b u =
      (((a * α ^ 2 + 2 * b * β ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1)) : QZ) := by
    rw [hu_coord]; exact eval_int_pair r hr a b α β
  have he1q : CpairForm r a b e1 = ((((a : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1))) : QZ) := by
    rw [show e1 = ((1 : ZMod (2 ^ r)), (0 : ZMod (2 ^ (r - 1)))) from rfl]
    exact eval_e1 r hr a b
  have hA1_qz : (((a * α ^ 2 + 2 * b * β ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1)) : QZ)
      = - ((((a : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1))) : QZ) := by
    rw [← hqu, ← he1q]
    exact hanti e1
  have hA1_qz' : (((a * α ^ 2 + 2 * b * β ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1)) : QZ)
      = ((((-a : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1))) : QZ) := by
    rw [hA1_qz]
    have h2 : ((((a : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1)) : ℝ) : QZ)
        = (((a : ℤ) : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ) : QZ) := by
      congr 1; push_cast; ring
    rw [← QZ.coe_div_neg_pow (r + 1) a]
  have hA1 : ((2 ^ (r + 1) : ℕ) : ℤ) ∣ a * (α ^ 2 + 1) + 2 * b * β ^ 2 := by
    have h := dvd_sub_of_qz_div_eq hA1_qz'
    have h' : a * α ^ 2 + 2 * b * β ^ 2 - -a = a * (α ^ 2 + 1) + 2 * b * β ^ 2 := by ring
    rwa [h'] at h
  -- (A2) from q(v) = -q(e2)
  have hqv : CpairForm r a b v =
      (((a * γ ^ 2 + 2 * b * δ ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1)) : QZ) := by
    rw [hv_coord]; exact eval_int_pair r hr a b γ δ
  have he2q : CpairForm r a b e2 = (((2 * b : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1)) : QZ) := by
    rw [show e2 = ((0 : ZMod (2 ^ r)), (1 : ZMod (2 ^ (r - 1)))) from rfl]
    rw [eval_e2 r hr a b, QZ.coe_div_two_mul' (k := r) (A := b)]
  have hA2_qz : (((a * γ ^ 2 + 2 * b * δ ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1)) : QZ)
      = - ((((2 * b : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1))) : QZ) := by
    rw [← hqv, ← he2q]
    exact hanti e2
  have hA2_qz' : (((a * γ ^ 2 + 2 * b * δ ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1)) : QZ)
      = ((((-(2 * b) : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1))) : QZ) := by
    rw [hA2_qz]
    rw [← QZ.coe_div_neg_pow (r + 1) (2 * b)]
  have hA2_big : ((2 ^ (r + 1) : ℕ) : ℤ) ∣ a * γ ^ 2 + 2 * b * δ ^ 2 + 2 * b := by
    have h := dvd_sub_of_qz_div_eq hA2_qz'
    have h' : a * γ ^ 2 + 2 * b * δ ^ 2 - -(2 * b) = a * γ ^ 2 + 2 * b * δ ^ 2 + 2 * b := by ring
    rwa [h'] at h
  have hA2 : ((2 ^ r : ℕ) : ℤ) ∣ 2 * a * γ' ^ 2 + b * (δ ^ 2 + 1) := by
    have hbig : ((2 ^ (r + 1) : ℕ) : ℤ) ∣ 2 * (2 * a * γ' ^ 2 + b * (δ ^ 2 + 1)) := by
      convert hA2_big using 1
      rw [hγ']; ring
    have hcast : ((2 ^ (r + 1) : ℕ) : ℤ) = 2 * ((2 ^ r : ℕ) : ℤ) := by push_cast; ring
    rw [hcast] at hbig
    obtain ⟨c, hc⟩ := hbig
    exact ⟨c, by linarith⟩
  -- (A3) from q(u+v) = -q(e1+e2), subtracting (A1) and 2·(A2)
  have he1e2q : CpairForm r a b (e1 + e2) = ((((a + 2 * b : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1))) : QZ) := by
    have he : e1 + e2 = ((1 : ZMod (2 ^ r)), (1 : ZMod (2 ^ (r - 1)))) := by
      ext <;> simp [e1, e2]
    rw [he]; exact eval_e1e2 r hr a b
  have huv_coord : u + v = ((((α + γ : ℤ) : ZMod (2 ^ r))), (((β + δ : ℤ) : ZMod (2 ^ (r - 1))))) := by
    ext
    · show u.1 + v.1 = ((α + γ : ℤ) : ZMod (2 ^ r))
      rw [hu_coord, hv_coord]; push_cast; ring
    · show u.2 + v.2 = ((β + δ : ℤ) : ZMod (2 ^ (r - 1)))
      rw [hu_coord, hv_coord]; push_cast; ring
  have hq_uv : CpairForm r a b (u + v) =
      (((a * (α + γ) ^ 2 + 2 * b * (β + δ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1)) : QZ) := by
    rw [huv_coord]; exact eval_int_pair r hr a b (α + γ) (β + δ)
  have hA3_qz : (((a * (α + γ) ^ 2 + 2 * b * (β + δ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1)) : QZ)
      = - ((((a + 2 * b : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1))) : QZ) := by
    rw [← hq_uv, ← he1e2q]
    have h := hanti (e1 + e2)
    rwa [map_add] at h
  have hA3_qz' : (((a * (α + γ) ^ 2 + 2 * b * (β + δ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1)) : QZ)
      = ((((-(a + 2 * b) : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1))) : QZ) := by
    rw [hA3_qz]
    rw [← QZ.coe_div_neg_pow (r + 1) (a + 2 * b)]
  have hA3_big : ((2 ^ (r + 1) : ℕ) : ℤ) ∣ a * (α + γ) ^ 2 + 2 * b * (β + δ) ^ 2 + (a + 2 * b) := by
    have h := dvd_sub_of_qz_div_eq hA3_qz'
    have h' : a * (α + γ) ^ 2 + 2 * b * (β + δ) ^ 2 - -(a + 2 * b)
        = a * (α + γ) ^ 2 + 2 * b * (β + δ) ^ 2 + (a + 2 * b) := by ring
    rwa [h'] at h
  have hA2big' : ((2 ^ (r + 1) : ℕ) : ℤ) ∣ 4 * a * γ' ^ 2 + 2 * b * δ ^ 2 + 2 * b := by
    have hbig : ((2 ^ (r + 1) : ℕ) : ℤ) ∣ 2 * (2 * a * γ' ^ 2 + b * (δ ^ 2 + 1)) := by
      have hcast : ((2 ^ (r + 1) : ℕ) : ℤ) = 2 * ((2 ^ r : ℕ) : ℤ) := by push_cast; ring
      rw [hcast]
      exact mul_dvd_mul_left 2 hA2
    convert hbig using 1
    ring
  have hA3 : ((2 ^ (r - 1) : ℕ) : ℤ) ∣ a * α * γ' + b * β * δ := by
    have hcomb : ((2 ^ (r + 1) : ℕ) : ℤ) ∣ 4 * (a * α * γ' + b * β * δ) := by
      have h1 := hA3_big
      have h2 := hA1
      have h3 := hA2big'
      have hsub : a * (α + γ) ^ 2 + 2 * b * (β + δ) ^ 2 + (a + 2 * b)
          - (a * (α ^ 2 + 1) + 2 * b * β ^ 2) - (4 * a * γ' ^ 2 + 2 * b * δ ^ 2 + 2 * b)
          = 4 * (a * α * γ' + b * β * δ) := by rw [hγ']; ring
      obtain ⟨c1, hc1⟩ := h1
      obtain ⟨c2, hc2⟩ := h2
      obtain ⟨c3, hc3⟩ := h3
      exact ⟨c1 - c2 - c3, by linarith [hsub, hc1, hc2, hc3]⟩
    have hpow : ((2 ^ (r + 1) : ℕ) : ℤ) = 4 * ((2 ^ (r - 1) : ℕ) : ℤ) := by
      have hr' : r + 1 = (r - 1) + 2 := by omega
      conv_lhs => rw [hr']
      push_cast; ring
    rw [hpow] at hcomb
    obtain ⟨c, hc⟩ := hcomb
    exact ⟨c, by linarith⟩
  -- arithmetic contradiction
  have hβodd : Odd β := step_beta_odd hr ha hαodd hA1
  have hγ'odd : Odd γ' := by
    rcases eq_or_lt_of_le (by omega : 2 ≤ r) with h | h
    · -- r = 2
      rw [← h] at hA3
      exact step_gamma'_odd_eq2 hb hαodd hβodd hδodd hA3
    · exact step_gamma'_odd_ge3 (by omega) hb hδodd hA2
  exact final_contradiction hr hαodd hβodd hγ'odd hS1


/-! ## The pair forms and the formal statements -/

/-- `E_s ⊕ F_r`. -/
noncomputable def EFpairForm (s r : ℕ)
    (p : (ZMod (2 ^ s) × ZMod (2 ^ s)) × (ZMod (2 ^ r) × ZMod (2 ^ r))) : QZ :=
  Eform s p.1 + Fform r p.2

/-- `F_s ⊕ F_r`. -/
noncomputable def FFpairForm (s r : ℕ)
    (p : (ZMod (2 ^ s) × ZMod (2 ^ s)) × (ZMod (2 ^ r) × ZMod (2 ^ r))) : QZ :=
  Fform s p.1 + Fform r p.2

/-- `C_r(a) ⊕ C_s(b)`. -/
noncomputable def CCpairForm (r s : ℕ) (a b : ℤ) (p : ZMod (2 ^ r) × ZMod (2 ^ s)) : QZ :=
  Cform r a p.1 + Cform s b p.2

/-- `E_s ⊕ E_r`. -/
noncomputable def EEpairForm (s r : ℕ)
    (p : (ZMod (2 ^ s) × ZMod (2 ^ s)) × (ZMod (2 ^ r) × ZMod (2 ^ r))) : QZ :=
  Eform s p.1 + Eform r p.2

/-- **Theorem 3.2** (Paper 2 §3.2): the complete `E`–`F` and `F`–`F` pair criterion. -/
def Theorem32Statement : Prop :=
  (∀ s r : ℕ, 1 ≤ s → 1 ≤ r →
    (AdmitsAntiInvolution (EFpairForm s r) ↔ (r ≤ 2 ∨ (s = 1 ∧ r = 3)))) ∧
  (∀ s r : ℕ, 1 ≤ s → 1 ≤ r → s ≤ r →
    (AdmitsAntiInvolution (FFpairForm s r) ↔ (r = s ∨ r = s + 2 ∨ (s = 1 ∧ r = 2))))

/-- The `F_s ⊕ F_{s+2}` family (the only sufficiency case of Theorem 3.2 not proved here). -/
def FsFs2Statement : Prop :=
  ∀ s : ℕ, 1 ≤ s → AdmitsAntiInvolution (FFpairForm s (s + 2))

/-- **Theorem 3.1** (Paper 2 §3.2): for `r ≥ 2` and odd `a,b`, `C_r(a) ⊕ C_{r-1}(b)`
admits no anti-involution. -/
def Theorem31Statement : Prop :=
  ∀ (r : ℕ), 2 ≤ r → ∀ a b : ℤ, Odd a → Odd b →
    ¬ AdmitsAntiInvolution (CCpairForm r (r - 1) a b)

/-- **Corollary 3.3** (two-block classification), written as the list of all cases for the
explicit Wall–Durfee blocks `C_r(t)`, `E_r`, `F_r`. -/
def Corollary33Statement : Prop :=
  (∀ r : ℕ, 1 ≤ r → AdmitsAntiInvolution (Eform r)) ∧
  (∀ r : ℕ, 1 ≤ r → (AdmitsAntiInvolution (Fform r) ↔ r ≤ 2)) ∧
  (∀ r : ℕ, 1 ≤ r → ∀ a : ℤ, Odd a → ¬ AdmitsAntiInvolution (Cform r a)) ∧
  (∀ r : ℕ, 1 ≤ r → ∀ a b : ℤ, Odd a → Odd b →
    (AdmitsAntiInvolution (CCpairForm r r a b) ↔
      ((r ≤ 2 ∧ (4 : ℤ) ∣ a + b) ∨ (3 ≤ r ∧ (8 : ℤ) ∣ a + b)))) ∧
  (∀ r : ℕ, 2 ≤ r → ∀ a b : ℤ, Odd a → Odd b →
    ¬ AdmitsAntiInvolution (CCpairForm r (r - 1) a b)) ∧
  (∀ r s : ℕ, 1 ≤ s → s + 2 ≤ r → ∀ a b : ℤ, Odd a → Odd b →
    ¬ AdmitsAntiInvolution (CCpairForm r s a b)) ∧
  (∀ s r : ℕ, 1 ≤ s → 1 ≤ r → AdmitsAntiInvolution (EEpairForm s r)) ∧
  (∀ s r : ℕ, 1 ≤ s → 1 ≤ r →
    (AdmitsAntiInvolution (EFpairForm s r) ↔ (r ≤ 2 ∨ (s = 1 ∧ r = 3)))) ∧
  (∀ s r : ℕ, 1 ≤ s → 1 ≤ r → s ≤ r →
    (AdmitsAntiInvolution (FFpairForm s r) ↔ (r = s ∨ r = s + 2 ∨ (s = 1 ∧ r = 2))))

/-- The proved direction of Theorem 3.1, restated with `CCpairForm`. -/
theorem theorem31_proved (r : ℕ) (hr : 2 ≤ r) (a b : ℤ) (ha : Odd a) (hb : Odd b) :
    ¬ AdmitsAntiInvolution (CCpairForm r (r - 1) a b) := by
  have h := theorem_3_1 r hr a b ha hb
  -- `CpairForm r a b` is definitionally `CCpairForm r (r-1) a b`
  exact h

/-- Sufficiency in Theorem 3.2, conditional on the `F_s ⊕ F_{s+2}` family. -/
theorem theorem32_sufficiency (hFs2 : FsFs2Statement) :
    (∀ s r : ℕ, 1 ≤ s → 1 ≤ r → (r ≤ 2 ∨ (s = 1 ∧ r = 3)) →
      AdmitsAntiInvolution (EFpairForm s r)) ∧
    (∀ s r : ℕ, 1 ≤ s → 1 ≤ r → s ≤ r →
      (r = s ∨ r = s + 2 ∨ (s = 1 ∧ r = 2)) →
      AdmitsAntiInvolution (FFpairForm s r)) := by
  constructor
  · intro s r hs hr hcase
    rcases hcase with hr2 | ⟨hs1, hr3⟩
    · rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl
      · exact admitsAntiInvolution_orthSum (E_admitsAntiInvolution s) F1_admitsAntiInvolution
      · exact admitsAntiInvolution_orthSum (E_admitsAntiInvolution s) F2_admitsAntiInvolution
    · subst hs1; subst hr3
      exact E1F3_admitsAntiInvolution
  · intro s r hs hr hsr hcase
    rcases hcase with h1 | h2 | h3
    · rw [h1]
      exact Fs_self_admitsAntiInvolution s hs
    · rw [h2]
      exact hFs2 s hs
    · obtain ⟨hs1, hr2⟩ := h3
      rw [hs1, hr2]
      exact admitsAntiInvolution_orthSum F1_admitsAntiInvolution F2_admitsAntiInvolution

/-- The parts of Corollary 3.3 proved unconditionally here (conditional on `F_s ⊕ F_{s+2}`). -/
theorem corollary33_partial (hFs2 : FsFs2Statement) :
    (∀ r : ℕ, 1 ≤ r → AdmitsAntiInvolution (Eform r)) ∧
    (∀ s r : ℕ, 1 ≤ s → 1 ≤ r → AdmitsAntiInvolution (EEpairForm s r)) ∧
    (∀ s r : ℕ, 1 ≤ s → 1 ≤ r → (r ≤ 2 ∨ (s = 1 ∧ r = 3)) →
      AdmitsAntiInvolution (EFpairForm s r)) ∧
    (∀ s r : ℕ, 1 ≤ s → 1 ≤ r → s ≤ r →
      (r = s ∨ r = s + 2 ∨ (s = 1 ∧ r = 2)) →
      AdmitsAntiInvolution (FFpairForm s r)) ∧
    (AdmitsAntiInvolution (Fform 1)) ∧ (AdmitsAntiInvolution (Fform 2)) := by
  obtain ⟨hEF, hFF⟩ := theorem32_sufficiency hFs2
  exact ⟨fun r hr => E_admitsAntiInvolution r,
    fun s r hs hr => admitsAntiInvolution_orthSum (E_admitsAntiInvolution s) (E_admitsAntiInvolution r),
    hEF, hFF, F1_admitsAntiInvolution, F2_admitsAntiInvolution⟩

/-! ## Remark 3.4: explicit clamping counterexamples -/

/-- The form `C_2(1) ⊕ C_2(3) ⊕ C_4(1) ⊕ C_4(3)` on `(ℤ/4)^2 × (ℤ/16)^2`. -/
noncomputable def A4form (p : (ZMod 4 × ZMod 4) × (ZMod 16 × ZMod 16)) : QZ :=
  Cform 2 1 p.1.1 + Cform 2 3 p.1.2 + Cform 4 1 p.2.1 + Cform 4 3 p.2.2

/-- The reduction `ℤ/16 → ℤ/4`. -/
def red16to4 : ZMod 16 →+* ZMod 4 := ZMod.castHom (by norm_num : 4 ∣ 16) (ZMod 4)

/-- The `×4` embedding `ℤ/4 → ℤ/16`. -/
def lift4to16 (x : ZMod 4) : ZMod 16 := ((4 * (x.val : ℕ) : ℤ) : ZMod 16)

lemma lift4to16_add (a b : ZMod 4) : lift4to16 (a + b) = lift4to16 a + lift4to16 b := by
  unfold lift4to16
  have h0 : ((((a + b).val : ℕ) : ℤ) : ZMod 4) =
      (((((a.val : ℕ) : ℤ) + ((b.val : ℕ) : ℤ)) : ℤ) : ZMod 4) := by
    push_cast
    exact zmod_val_add 4 a b
  have h := dvd_sub_of_zmod_eq h0
  obtain ⟨c, hc⟩ := h
  have h16 : (16 : ℤ) ∣ (4 * (((a + b).val : ℕ) : ℤ)) -
      (4 * ((((a.val : ℕ) : ℤ) + ((b.val : ℕ) : ℤ)))) := by
    refine ⟨c, ?_⟩
    push_cast at hc ⊢
    linarith
  have heq : (((4 * (((a + b).val : ℕ) : ℤ)) : ℤ) : ZMod 16) =
      (((4 * ((((a.val : ℕ) : ℤ) + ((b.val : ℕ) : ℤ)))) : ℤ) : ZMod 16) :=
    zmod_eq_of_dvd_sub (n := 16) h16
  push_cast at heq
  simpa [mul_add, add_comm, add_left_comm, add_assoc] using heq

/-- The explicit anti-involution of `C_2(1)⊕C_2(3)⊕C_4(1)⊕C_4(3)` from Remark 3.4. -/
def A4map (p : (ZMod 4 × ZMod 4) × (ZMod 16 × ZMod 16)) :
    (ZMod 4 × ZMod 4) × (ZMod 16 × ZMod 16) :=
  ( (3 * p.1.2 + 2 * red16to4 p.2.1 + 3 * red16to4 p.2.2,
     3 * p.1.1 + red16to4 p.2.1 + 2 * red16to4 p.2.2),
    (2 * lift4to16 p.1.1 + lift4to16 p.1.2 + 3 * p.2.2,
     3 * lift4to16 p.1.1 + 2 * lift4to16 p.1.2 + 15 * p.2.1) )

lemma A4map_add (p q : (ZMod 4 × ZMod 4) × (ZMod 16 × ZMod 16)) :
    A4map (p + q) = A4map p + A4map q := by
  rcases p with ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩
  rcases q with ⟨⟨x1', x2'⟩, ⟨y1', y2'⟩⟩
  simp only [A4map, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, map_add, lift4to16_add]
  ext <;> ring

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 200000 in
lemma A4map_sq_all : ∀ p : (ZMod 4 × ZMod 4) × (ZMod 16 × ZMod 16),
    A4map (A4map p) = p := by
  unfold A4map red16to4 lift4to16
  decide

/-- Integer numerator of `A4form` over the common denominator `32 = 2^5`. -/
def A4num (p : (ZMod 4 × ZMod 4) × (ZMod 16 × ZMod 16)) : ℤ :=
  4 * ((p.1.1.val : ℤ) ^ 2) + 12 * ((p.1.2.val : ℤ) ^ 2)
    + ((p.2.1.val : ℤ) ^ 2) + 3 * ((p.2.2.val : ℤ) ^ 2)

lemma frac_shift (k d : ℕ) (A : ℤ) : frac k A = frac (k + d) (((2 ^ d : ℕ) : ℤ) * A) := by
  unfold frac
  congr 1
  push_cast
  rw [pow_add]
  field_simp

lemma A4form_eq (p : (ZMod 4 × ZMod 4) × (ZMod 16 × ZMod 16)) :
    A4form p = frac 5 (A4num p) := by
  unfold A4form A4num
  rw [Cform_apply, Cform_apply, Cform_apply, Cform_apply]
  rw [frac_shift 3 2 (1 * ((p.1.1.val : ℤ) ^ 2)),
      frac_shift 3 2 (3 * ((p.1.2.val : ℤ) ^ 2))]
  rw [frac_add, frac_add, frac_add]
  congr 1
  ring

lemma A4_anti_iff (p : (ZMod 4 × ZMod 4) × (ZMod 16 × ZMod 16)) :
    A4form (A4map p) = - A4form p ↔
      (((A4num (A4map p) + A4num p : ℤ) : ZMod (2 ^ 5)) = 0) := by
  rw [A4form_eq, A4form_eq, frac_neg, frac_eq_iff]
  push_cast
  rw [eq_neg_iff_add_eq_zero]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 200000 in
lemma A4_check : ∀ p : (ZMod 4 × ZMod 4) × (ZMod 16 × ZMod 16),
    (((A4num (A4map p) + A4num p : ℤ) : ZMod (2 ^ 5)) = 0) := by
  unfold A4num A4map red16to4 lift4to16
  decide

def A4equiv : ((ZMod 4 × ZMod 4) × (ZMod 16 × ZMod 16)) ≃+
    ((ZMod 4 × ZMod 4) × (ZMod 16 × ZMod 16)) where
  toFun := A4map
  invFun := A4map
  left_inv := A4map_sq_all
  right_inv := A4map_sq_all
  map_add' := A4map_add

theorem A4_admitsAntiInvolution :
    AdmitsAntiInvolution (A4form) := by
  refine ⟨A4equiv, ?_, ?_⟩
  · intro p
    change A4form (A4map p) = - A4form p
    rw [A4_anti_iff]
    exact A4_check p
  · apply AddEquiv.ext
    intro p
    exact A4map_sq_all p

/-- The form `F_2 ⊕ F_4` on `(ℤ/4)^2 × (ℤ/16)^2`. -/
noncomputable def F24form (p : (ZMod 4 × ZMod 4) × (ZMod 16 × ZMod 16)) : QZ :=
  Fform 2 p.1 + Fform 4 p.2

/-- The explicit anti-involution of `F_2 ⊕ F_4` from Remark 3.4. -/
def F24map (p : (ZMod 4 × ZMod 4) × (ZMod 16 × ZMod 16)) :
    (ZMod 4 × ZMod 4) × (ZMod 16 × ZMod 16) :=
  ( (3 * p.1.1 + 2 * p.1.2 + 2 * red16to4 p.2.1 + red16to4 p.2.2,
     2 * p.1.1 + p.1.2 + red16to4 p.2.1 + red16to4 p.2.2),
    (3 * lift4to16 p.1.1 + lift4to16 p.1.2 + 13 * p.2.1 + 2 * p.2.2,
     lift4to16 p.1.1 + 2 * lift4to16 p.1.2 + 14 * p.2.1 + 3 * p.2.2) )

lemma F24map_add (p q : (ZMod 4 × ZMod 4) × (ZMod 16 × ZMod 16)) :
    F24map (p + q) = F24map p + F24map q := by
  rcases p with ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩
  rcases q with ⟨⟨x1', x2'⟩, ⟨y1', y2'⟩⟩
  simp only [F24map, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, map_add, lift4to16_add]
  ext <;> ring

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 200000 in
lemma F24map_sq_all : ∀ p : (ZMod 4 × ZMod 4) × (ZMod 16 × ZMod 16),
    F24map (F24map p) = p := by
  unfold F24map red16to4 lift4to16
  decide

/-- Integer numerator of `F_2 ⊕ F_4` over the common denominator `16 = 2^4`. -/
def F24num (p : (ZMod 4 × ZMod 4) × (ZMod 16 × ZMod 16)) : ℤ :=
  4 * Nnorm (p.1.1.val : ℤ) (p.1.2.val : ℤ)
    + Nnorm (p.2.1.val : ℤ) (p.2.2.val : ℤ)

lemma F24form_eq (p : (ZMod 4 × ZMod 4) × (ZMod 16 × ZMod 16)) :
    F24form p = frac 4 (F24num p) := by
  rcases p with ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩
  unfold F24form F24num
  simp only [Prod.fst, Prod.snd]
  rw [Fform_apply, Fform_apply]
  rw [frac_shift 2 2 (Nnorm (x1.val : ℤ) (x2.val : ℤ))]
  rw [frac_add]
  have h2 : (((2 ^ 2 : ℕ) : ℤ)) = 4 := by norm_num
  rw [h2]

lemma F24_anti_iff (p : (ZMod 4 × ZMod 4) × (ZMod 16 × ZMod 16)) :
    F24form (F24map p) = - F24form p ↔
      (((F24num (F24map p) + F24num p : ℤ) : ZMod (2 ^ 4)) = 0) := by
  rw [F24form_eq, F24form_eq, frac_neg, frac_eq_iff]
  push_cast
  rw [eq_neg_iff_add_eq_zero]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 200000 in
lemma F24_check : ∀ p : (ZMod 4 × ZMod 4) × (ZMod 16 × ZMod 16),
    (((F24num (F24map p) + F24num p : ℤ) : ZMod (2 ^ 4)) = 0) := by
  unfold F24num F24map red16to4 lift4to16 Nnorm
  decide

def F24equiv : ((ZMod 4 × ZMod 4) × (ZMod 16 × ZMod 16)) ≃+
    ((ZMod 4 × ZMod 4) × (ZMod 16 × ZMod 16)) where
  toFun := F24map
  invFun := F24map
  left_inv := F24map_sq_all
  right_inv := F24map_sq_all
  map_add' := F24map_add

theorem F24_admitsAntiInvolution :
    AdmitsAntiInvolution (F24form) := by
  refine ⟨F24equiv, ?_, ?_⟩
  · intro p
    change F24form (F24map p) = - F24form p
    rw [F24_anti_iff]
    exact F24_check p
  · apply AddEquiv.ext
    intro p
    exact F24map_sq_all p

/-- The clamp-to-3 form `C_2(1) ⊕ C_2(3) ⊕ C_3(1) ⊕ C_3(3)`. -/
noncomputable def A3form (p : (ZMod 4 × ZMod 4) × (ZMod 8 × ZMod 8)) : QZ :=
  Cform 2 1 p.1.1 + Cform 2 3 p.1.2 + Cform 3 1 p.2.1 + Cform 3 3 p.2.2

/-- **Remark 3.4** (clamping is invalid): both positive counterexamples together with the
negative assertions for the clamped forms. The two positive assertions are proved
(`A4_admitsAntiInvolution`, `F24_admitsAntiInvolution`); the two negative assertions are
recorded as computational certificates (UNSAT over all matrices; not formalised in Lean). -/
def Remark34Statement : Prop :=
  AdmitsAntiInvolution A4form ∧ ¬ AdmitsAntiInvolution A3form ∧
  AdmitsAntiInvolution F24form ∧ ¬ AdmitsAntiInvolution (FFpairForm 2 3)

theorem remark34_positive :
    AdmitsAntiInvolution A4form ∧ AdmitsAntiInvolution F24form :=
  ⟨A4_admitsAntiInvolution, F24_admitsAntiInvolution⟩

#print axioms Paper2AntiInv.theorem_3_1
#print axioms Paper2AntiInv.no_D_matrix8
#print axioms Paper2AntiInv.E_admitsAntiInvolution
#print axioms Paper2AntiInv.F1_admitsAntiInvolution
#print axioms Paper2AntiInv.F2_admitsAntiInvolution
#print axioms Paper2AntiInv.E1F3_admitsAntiInvolution
#print axioms Paper2AntiInv.Fs_self_admitsAntiInvolution
#print axioms Paper2AntiInv.theorem32_sufficiency
#print axioms Paper2AntiInv.A4_admitsAntiInvolution
#print axioms Paper2AntiInv.F24_admitsAntiInvolution

end Paper2AntiInv





