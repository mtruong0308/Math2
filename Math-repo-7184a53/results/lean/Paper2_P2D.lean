/-
  Paper 2, §3.3–3.5 (batch P2-D): censuses, Theorems 3.5–3.9,
  Observation 3.10 and Theorem 3.11.

  Standalone Lean 4 development (imports Mathlib only).
-/
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false

open scoped BigOperators

namespace Paper2D

/-! ## The value group `ℝ/ℤ` and finite metric groups -/

/-- The value group of a quadratic form: `ℝ/ℤ`. -/
abbrev QZ := AddCircle (1 : ℝ)

/-- The polar form `b(x,y) = q(x+y) - q(x) - q(y)`. -/
def polar {A : Type*} [AddCommGroup A] (q : A → QZ) (x y : A) : QZ :=
  q (x + y) - q x - q y

/-- A quadratic form on an abelian group with values in `ℝ/ℤ`. -/
structure IsQuadraticForm {A : Type*} [AddCommGroup A] (q : A → QZ) : Prop where
  map_zero : q 0 = 0
  map_neg : ∀ x, q (-x) = q x
  polar_add_left : ∀ x y z, polar q (x + y) z = polar q x z + polar q y z
  polar_add_right : ∀ x y z, polar q x (y + z) = polar q x y + polar q x z

/-- Non-degeneracy of the polar form. -/
def IsNonDegenerate {A : Type*} [AddCommGroup A] (q : A → QZ) : Prop :=
  ∀ x : A, (∀ y : A, polar q x y = 0) → x = 0

/-- A finite metric group: a finite abelian group with a non-degenerate quadratic form. -/
def IsFiniteMetricGroup {A : Type*} [AddCommGroup A] (q : A → QZ) : Prop :=
  IsQuadraticForm q ∧ IsNonDegenerate q

namespace IsQuadraticForm

variable {A : Type*} [AddCommGroup A] {q : A → QZ}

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
  | succ n ih => rw [succ_nsmul, h.polar_add_left, ih, succ_nsmul]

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
    rw [natCast_zsmul]
    have : ((n : ℤ) ^ 2) = ((n ^ 2 : ℕ) : ℤ) := by push_cast; ring
    rw [this, natCast_zsmul, h.quad_nsmul]
  | negSucc n =>
    have h1 : Int.negSucc n • x = -((n + 1 : ℕ) • x) := by rw [negSucc_zsmul]
    rw [h1, h.map_neg, h.quad_nsmul]
    have h2 : ((Int.negSucc n) ^ 2 : ℤ) = ((n + 1 : ℕ) ^ 2 : ℤ) := by
      rw [Int.negSucc_eq]; push_cast; ring
    rw [h2]
    exact (natCast_zsmul (q x) ((n + 1) ^ 2)).symm

end IsQuadraticForm

/-! ## Anti-isometries and anti-involutions -/

section Anti

variable {A : Type*} [AddCommGroup A]

/-- An anti-isometry: an additive automorphism negating `q`. -/
def IsAntiIsometry (q : A → QZ) (e : A ≃+ A) : Prop :=
  ∀ x, q (e x) = - q x

/-- An anti-involution: an anti-isometry which is an involution. -/
def IsAntiInvolution (q : A → QZ) (e : A ≃+ A) : Prop :=
  IsAntiIsometry q e ∧ e.trans e = AddEquiv.refl A

/-- `A` admits an anti-involution for `q`. -/
def AdmitsAntiInvolution (q : A → QZ) : Prop :=
  ∃ e : A ≃+ A, IsAntiInvolution q e

lemma IsAntiInvolution.apply_apply {q : A → QZ} {e : A ≃+ A}
    (h : IsAntiInvolution q e) (x : A) : e (e x) = x := by
  have := congrArg (fun f : A ≃+ A => f x) h.2
  simpa using this

lemma IsAntiInvolution.symm_eq {q : A → QZ} {e : A ≃+ A}
    (h : IsAntiInvolution q e) : e.symm = e := by
  ext x
  exact (AddEquiv.symm_apply_eq e).mpr (h.apply_apply x).symm

lemma IsAntiIsometry.symm {q : A → QZ} {e : A ≃+ A}
    (h : IsAntiIsometry q e) : IsAntiIsometry q e.symm := by
  intro x
  have hx := h (e.symm x)
  rw [AddEquiv.apply_symm_apply] at hx
  rw [hx, neg_neg]

lemma IsAntiIsometry.polar_eq_neg {q : A → QZ} (hq : IsQuadraticForm q)
    {e : A ≃+ A} (he : IsAntiIsometry q e) (x y : A) :
    polar q (e x) (e y) = - polar q x y := by
  have hxy : q (e x + e y) = - q (x + y) := by
    rw [← map_add]; exact he (x + y)
  unfold polar
  rw [hxy, he x, he y]
  abel

/- An anti-involution forces the square of the order to be a square?  We record the
basic pointwise negation of the polar form. -/

end Anti

/-! ## Orthogonal sums -/

section OrthSum

/-- Orthogonal sum of two quadratic forms on a product. -/
def orthSum {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (qA : A → QZ) (qB : B → QZ) (p : A × B) : QZ := qA p.1 + qB p.2

infixl:65 " ⊕ᵩ " => orthSum

lemma isQuadraticForm_orthSum {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {qA : A → QZ} {qB : B → QZ}
    (hA : IsQuadraticForm qA) (hB : IsQuadraticForm qB) :
    IsQuadraticForm (qA ⊕ᵩ qB) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [orthSum, hA.map_zero, hB.map_zero]
  · intro x
    simp [orthSum, hA.map_neg, hB.map_neg]
  · intro x y z
    have h : polar (qA ⊕ᵩ qB) (x + y) z
        = polar qA (x.1 + y.1) z.1 + polar qB (x.2 + y.2) z.2 := by
      simp [polar, orthSum]; abel
    rw [h, hA.polar_add_left, hB.polar_add_left]
    simp [polar, orthSum]; abel
  · intro x y z
    have h : polar (qA ⊕ᵩ qB) x (y + z)
        = polar qA x.1 (y.1 + z.1) + polar qB x.2 (y.2 + z.2) := by
      simp [polar, orthSum]; abel
    rw [h, hA.polar_add_right, hB.polar_add_right]
    simp [polar, orthSum]; abel

/-- Doubling/swap lemma: if `φ : (A,qA) → (B,qB)` is an anti-isometry
(`qB (φ x) = -qA x`), then `A ⊕ B` admits the anti-involution
`(x,y) ↦ (φ⁻¹ y, φ x)`. -/
theorem admitsAntiInvolution_orthSum_of_antiIsometry {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] (qA : A → QZ) (qB : B → QZ)
    (φ : A ≃+ B) (hφ : ∀ x, qB (φ x) = - qA x) :
    AdmitsAntiInvolution (qA ⊕ᵩ qB) := by
  let σ : A × B ≃+ A × B :=
    { toFun := fun p => (φ.symm p.2, φ p.1)
      invFun := fun p => (φ.symm p.2, φ p.1)
      left_inv := by intro p; ext <;> simp
      right_inv := by intro p; ext <;> simp
      map_add' := by
        intro p q
        ext <;> simp }
  refine ⟨σ, ?_, ?_⟩
  · intro p
    have h0 := hφ (φ.symm p.2)
    simp only [AddEquiv.apply_symm_apply] at h0
    have h1 : qA (φ.symm p.2) = - qB p.2 := by
      rw [eq_neg_iff_add_eq_zero, add_comm, h0]; abel
    have h2 : qB (φ p.1) = - qA p.1 := hφ p.1
    show qA (φ.symm p.2) + qB (φ p.1) = -(qA p.1 + qB p.2)
    rw [h1, h2]; abel
  · ext p <;> simp [σ]

/-- Special case: `(A,q) ⊕ (A,-q)` always admits the swap anti-involution. -/
theorem admitsAntiInvolution_orthSum_neg {A : Type*} [AddCommGroup A] (q : A → QZ) :
    AdmitsAntiInvolution (q ⊕ᵩ (-q)) :=
  admitsAntiInvolution_orthSum_of_antiIsometry q (-q) (AddEquiv.refl A) (by intro x; rfl)

/-- If `q = -q` pointwise (e.g. a sum of `E₁`/`F₁` blocks), the identity is an
anti-involution. -/
theorem admitsAntiInvolution_of_self_neg {A : Type*} [AddCommGroup A] {q : A → QZ}
    (hq : ∀ x, q x = - q x) : AdmitsAntiInvolution q := by
  refine ⟨AddEquiv.refl A, ?_, ?_⟩
  · intro x
    simpa using hq x
  · rfl

/-- Orthogonal sum of anti-involutions is an anti-involution. -/
theorem admitsAntiInvolution_orthSum {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {qA : A → QZ} {qB : B → QZ}
    (hA : AdmitsAntiInvolution qA) (hB : AdmitsAntiInvolution qB) :
    AdmitsAntiInvolution (qA ⊕ᵩ qB) := by
  obtain ⟨eA, heA⟩ := hA
  obtain ⟨eB, heB⟩ := hB
  refine ⟨AddEquiv.prodCongr eA eB, ?_, ?_⟩
  · intro p
    show qA (eA p.1) + qB (eB p.2) = -(qA p.1 + qB p.2)
    rw [heA.1 p.1, heB.1 p.2]
    abel
  · ext p
    · exact congrArg (fun f : A ≃+ A => f p.1) heA.2
    · exact congrArg (fun f : B ≃+ B => f p.2) heB.2

end OrthSum

/-! ## Arithmetic in `QZ` -/

section QZArith

lemma QZ.coe_eq_iff (a b : ℝ) : ((a : QZ) = (b : QZ)) ↔ ∃ m : ℤ, (m : ℝ) = a - b := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp

/-- Equality in `QZ` of fractions with common denominator `2^k`, in congruence form. -/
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

lemma QZ.coe_div_add {n : ℕ} (A B : ℤ) :
    ((((A : ℝ) / n : ℝ) : QZ) + (((B : ℝ) / n : ℝ) : QZ)) = ((((A + B : ℤ) : ℝ) / n : ℝ) : QZ) := by
  rw [← AddCircle.coe_add]
  congr 1
  push_cast
  ring

lemma QZ.coe_div_pow_add (k : ℕ) (A B : ℤ) :
    ((((A : ℝ) / ((2 : ℝ) ^ k) : ℝ) : QZ) + (((B : ℝ) / ((2 : ℝ) ^ k) : ℝ) : QZ))
      = ((((A + B : ℤ) : ℝ) / ((2 : ℝ) ^ k) : ℝ) : QZ) := by
  rw [← AddCircle.coe_add]
  congr 1
  push_cast
  ring

lemma QZ.coe_div_pow_neg (k : ℕ) (A : ℤ) :
    - ((((A : ℝ) / ((2 : ℝ) ^ k) : ℝ) : QZ)) = ((((-A : ℤ) : ℝ) / ((2 : ℝ) ^ k) : ℝ) : QZ) := by
  rw [← AddCircle.coe_neg]
  congr 1
  push_cast
  ring

lemma QZ.coe_div_neg {n : ℕ} (A : ℤ) :
    - ((((A : ℝ) / n : ℝ) : QZ)) = ((((-A : ℤ) : ℝ) / n : ℝ) : QZ) := by
  rw [← AddCircle.coe_neg]
  congr 1
  push_cast
  ring

lemma QZ.coe_div_zero (n : ℕ) : ((((0 : ℤ) : ℝ) / n : ℝ) : QZ) = 0 := by
  simp

/-- Divisibility criterion for equality of `QZ` fractions. -/
lemma dvd_sub_of_qz_div_eq {k : ℕ} {A B : ℤ}
    (h : (((A : ℝ) / ((2 : ℝ) ^ k) : ℝ) : QZ) = (((B : ℝ) / ((2 : ℝ) ^ k) : ℝ) : QZ)) :
    ((2 ^ k : ℕ) : ℤ) ∣ A - B := by
  have h' := (QZ.coe_div_two_pow_eq_iff k A B).mp h
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at h'
  obtain ⟨c, hc⟩ := h'
  exact ⟨-c, by linarith⟩

lemma eq_of_dvd_sub_qz_div {k : ℕ} {A B : ℤ}
    (h : ((2 ^ k : ℕ) : ℤ) ∣ A - B) :
    (((A : ℝ) / ((2 : ℝ) ^ k) : ℝ) : QZ) = (((B : ℝ) / ((2 : ℝ) ^ k) : ℝ) : QZ) := by
  rw [QZ.coe_div_two_pow_eq_iff]
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
  obtain ⟨c, hc⟩ := h
  exact ⟨-c, by linarith⟩

end QZArith

/-! ## The Wall–Durfee block forms `C_r(t)`, `E_r`, `F_r` -/

section Blocks

/-- The cyclic block `C_r(t) = (ℤ/2^r, t x² / 2^{r+1})` (`t` odd). -/
noncomputable def Cform (r : ℕ) (t : ℤ) (x : ZMod (2 ^ r)) : QZ :=
  (((t * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1)) : QZ)

/-- The block `E_r = ((ℤ/2^r)^2, x y / 2^r)`. -/
noncomputable def Eform (r : ℕ) (p : ZMod (2 ^ r) × ZMod (2 ^ r)) : QZ :=
  ((((p.1.val : ℤ) * (p.2.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ r) : QZ)

/-- The block `F_r = ((ℤ/2^r)^2, (x² + xy + y²) / 2^r)`. -/
noncomputable def Fform (r : ℕ) (p : ZMod (2 ^ r) × ZMod (2 ^ r)) : QZ :=
  (((((p.1.val : ℤ) ^ 2 + (p.1.val : ℤ) * (p.2.val : ℤ) + (p.2.val : ℤ) ^ 2 : ℤ) : ℝ)
      / ((2 : ℝ) ^ r) : ℝ) : QZ)

/-- The norm form `N(x,y) = x² + xy + y²`. -/
def Nnorm (x y : ℤ) : ℤ := x ^ 2 + x * y + y ^ 2

/-- Orthogonal sum of two cyclic blocks `C_r(a) ⊕ C_s(b)`. -/
noncomputable def C2Form (r s : ℕ) (a b : ℤ)
    (p : ZMod (2 ^ r) × ZMod (2 ^ s)) : QZ :=
  Cform r a p.1 + Cform s b p.2

/-- Four-block homogeneous cyclic form `⊕_{i<4} C_r(t_i)`. -/
noncomputable def C4Form (r : ℕ) (t : Fin 4 → ℤ) (x : Fin 4 → ZMod (2 ^ r)) : QZ :=
  ∑ i : Fin 4, Cform r (t i) (x i)

/-- Heisenberg/standard sum of `n` copies of `E_1` and `m` copies of `F_1`. -/
noncomputable def EFsum (n m : ℕ)
    (p : (Fin n → ZMod 2 × ZMod 2) × (Fin m → ZMod 2 × ZMod 2)) : QZ :=
  (∑ i, Eform 1 (p.1 i)) + (∑ j, Fform 1 (p.2 j))

@[simp] lemma Cform_zero (r : ℕ) (t : ℤ) : Cform r t 0 = 0 := by
  unfold Cform; simp

@[simp] lemma Eform_zero (r : ℕ) : Eform r 0 = 0 := by
  unfold Eform; simp

@[simp] lemma Fform_zero (r : ℕ) : Fform r 0 = 0 := by
  unfold Fform; simp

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
  have hx : ((((x : ZMod (2 ^ r)).val : ℤ) : ZMod (2 ^ r))) = (x : ZMod (2 ^ r)) := by
    rw [Int.cast_natCast]
    exact ZMod.natCast_zmod_val (x : ZMod (2 ^ r))
  have hy : ((((y : ZMod (2 ^ r)).val : ℤ) : ZMod (2 ^ r))) = (y : ZMod (2 ^ r)) := by
    rw [Int.cast_natCast]
    exact ZMod.natCast_zmod_val (y : ZMod (2 ^ r))
  have hgoal : ((((x : ZMod (2 ^ r)).val : ℤ) : ZMod (2 ^ r)) * (((y : ZMod (2 ^ r)).val : ℤ) : ZMod (2 ^ r)))
      = ((x * y : ℤ) : ZMod (2 ^ r)) := by
    rw [hx, hy]
    push_cast
    ring
  simpa using hgoal

/-- Evaluation of `F_r` on integer representatives. -/
lemma Fform_intCast (r : ℕ) (x y : ℤ) :
    Fform r (((x : ℤ) : ZMod (2 ^ r)), ((y : ℤ) : ZMod (2 ^ r))) =
      (((Nnorm x y : ℤ) : ℝ) / ((2 : ℝ) ^ r) : QZ) := by
  unfold Fform
  rw [QZ.coe_div_two_pow_eq_iff]
  have hx : ((((x : ZMod (2 ^ r)).val : ℤ) : ZMod (2 ^ r))) = (x : ZMod (2 ^ r)) := by
    rw [Int.cast_natCast]
    exact ZMod.natCast_zmod_val (x : ZMod (2 ^ r))
  have hy : ((((y : ZMod (2 ^ r)).val : ℤ) : ZMod (2 ^ r))) = (y : ZMod (2 ^ r)) := by
    rw [Int.cast_natCast]
    exact ZMod.natCast_zmod_val (y : ZMod (2 ^ r))
  have hgoal :
      ((((x : ZMod (2 ^ r)).val : ℤ) : ZMod (2 ^ r)) ^ 2
        + ((((x : ZMod (2 ^ r)).val : ℤ) : ZMod (2 ^ r)) * (((y : ZMod (2 ^ r)).val : ℤ) : ZMod (2 ^ r)))
        + (((y : ZMod (2 ^ r)).val : ℤ) : ZMod (2 ^ r)) ^ 2)
      = ((Nnorm x y : ℤ) : ZMod (2 ^ r)) := by
    rw [hx, hy]
    unfold Nnorm
    push_cast
    ring
  simpa using hgoal

/-- `C_r(t)` only depends on `t` modulo `2^{r+1}`. -/
lemma Cform_congr_label {r : ℕ} {t t' : ℤ} (h : ((2 ^ (r + 1) : ℕ) : ℤ) ∣ t - t')
    (x : ZMod (2 ^ r)) : Cform r t x = Cform r t' x := by
  unfold Cform
  apply eq_of_dvd_sub_qz_div
  obtain ⟨c, hc⟩ := h
  refine ⟨c * (x.val : ℤ) ^ 2, ?_⟩
  linear_combination (x.val : ℤ) ^ 2 * hc

/-- Scaling the argument of `C_r(t)` by an odd integer scales the label by its square. -/
lemma Cform_mul (r : ℕ) (hr : 1 ≤ r) (t v : ℤ) (x : ZMod (2 ^ r)) :
    Cform r t ((v : ZMod (2 ^ r)) * x) = Cform r (t * v ^ 2) x := by
  have hx : x = (((x.val : ℤ) : ZMod (2 ^ r))) := by
    rw [Int.cast_natCast]
    exact (ZMod.natCast_zmod_val x).symm
  have harg : (v : ZMod (2 ^ r)) * x = (((v * (x.val : ℤ) : ℤ)) : ZMod (2 ^ r)) := by
    conv_lhs => rw [hx]
    push_cast
    ring
  rw [harg, Cform_intCast r hr t (v * (x.val : ℤ))]
  conv_rhs => rw [hx]
  rw [Cform_intCast r hr (t * v ^ 2) (x.val : ℤ)]
  congr 1
  push_cast
  ring

/-! ### Lifting squares modulo powers of two -/

/-- An integer congruent to `1` modulo `8` is odd. -/
lemma odd_of_dvd_sub_one_mod_eight {u : ℤ} (hu : (8 : ℤ) ∣ u - 1) : Odd u := by
  obtain ⟨c, hc⟩ := hu
  refine ⟨4 * c, ?_⟩
  linarith

/-- Every integer `u ≡ 1 (mod 8)` is a square modulo `2^k` for `k ≥ 3`. -/
lemma exists_sq_eq_of_one_mod_eight :
    ∀ k : ℕ, 3 ≤ k → ∀ u : ℤ, (8 : ℤ) ∣ u - 1 →
      ∃ v : ℤ, (2 : ℤ) ^ k ∣ v ^ 2 - u := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
      intro u hu
      refine ⟨1, ?_⟩
      have h8 : (2 : ℤ) ^ 3 = 8 := by norm_num
      rw [h8]
      have := dvd_neg.mpr hu
      simpa using this
  | succ k hk ih =>
      intro u hu
      obtain ⟨v, hv⟩ := ih u hu
      -- v is odd
      have hvodd : Odd v := by
        by_contra h
        rw [Int.not_odd_iff_even] at h
        obtain ⟨w, hw⟩ := h
        have h4v : (4 : ℤ) ∣ v ^ 2 := ⟨w ^ 2, by rw [hw]; ring⟩
        have h4pow : (4 : ℤ) ∣ (2 : ℤ) ^ k := by
          refine ⟨2 ^ (k - 2), ?_⟩
          rw [show (2 : ℤ) ^ k = (2 : ℤ) ^ (2 + (k - 2)) by
            rw [show 2 + (k - 2) = k by omega]]
          rw [pow_add]
          norm_num
        have h4diff : (4 : ℤ) ∣ v ^ 2 - u := dvd_trans h4pow hv
        have h4u : (4 : ℤ) ∣ u := by
          have := dvd_sub h4v h4diff
          simpa using this
        obtain ⟨c, hc⟩ := hu
        obtain ⟨a, ha⟩ := h4u
        omega
      -- write v² - u = 2^k * t
      obtain ⟨t, ht⟩ := hv
      -- choose s ∈ {0,1} with t + s v even
      have hex : ∃ s : ℤ, (s = 0 ∨ s = 1) ∧ (2 : ℤ) ∣ t + s * v := by
        by_cases ht_even : Even t
        · obtain ⟨m, hm⟩ := ht_even
          refine ⟨0, Or.inl rfl, ⟨m, ?_⟩⟩
          rw [hm]; ring
        · have ht_odd : Odd t := Int.not_even_iff_odd.mp ht_even
          obtain ⟨m, hm⟩ := ht_odd
          obtain ⟨n, hn⟩ := hvodd
          refine ⟨1, Or.inr rfl, ⟨m + n + 1, ?_⟩⟩
          rw [hm, hn]; ring
      obtain ⟨s, hs, hm⟩ := hex
      obtain ⟨m, hm⟩ := hm
      refine ⟨v + s * (2 : ℤ) ^ (k - 1), ?_⟩
      have hsq : (v + s * (2 : ℤ) ^ (k - 1)) ^ 2 - u
          = (v ^ 2 - u) + 2 * v * (s * (2 : ℤ) ^ (k - 1)) + (s * (2 : ℤ) ^ (k - 1)) ^ 2 := by
        ring
      have hpowk : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [pow_succ]
        ring
      have hsq' : (v + s * (2 : ℤ) ^ (k - 1)) ^ 2 - u
          = (2 : ℤ) ^ k * (t + s * v) + s ^ 2 * ((2 : ℤ) ^ (k - 1)) ^ 2 := by
        rw [hsq, ht, hpowk]
        ring
      have hpow : (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ k * 2 := by rw [pow_succ]
      have hterm1 : (2 : ℤ) ^ (k + 1) ∣ (2 : ℤ) ^ k * (t + s * v) := by
        rw [hm, hpow]
        exact ⟨m, by ring⟩
      have hterm2 : (2 : ℤ) ^ (k + 1) ∣ s ^ 2 * ((2 : ℤ) ^ (k - 1)) ^ 2 := by
        have h1 : ((2 : ℤ) ^ (k - 1)) ^ 2 = (2 : ℤ) ^ (2 * (k - 1)) := by
          rw [← pow_mul]; congr 1; ring
        rw [h1]
        have hle : k + 1 ≤ 2 * (k - 1) := by omega
        exact dvd_mul_of_dvd_right (pow_dvd_pow (2 : ℤ) hle) (s ^ 2)
      rw [hsq']
      exact dvd_add hterm1 hterm2

/-- An odd `v` from a congruence `v² t' ≡ t (mod 2^n)` with `t,t'` odd. -/
lemma odd_of_dvd_sq_mul_sub {n : ℕ} (hn : 1 ≤ n) {v t t' : ℤ}
    (ht : Odd t) (ht' : Odd t') (h : (2 : ℤ) ^ n ∣ v ^ 2 * t' - t) : Odd v := by
  by_contra hv
  rw [Int.not_odd_iff_even] at hv
  obtain ⟨w, hw⟩ := hv
  have h4v : (2 : ℤ) ∣ v ^ 2 * t' := by
    refine ⟨2 * w ^ 2 * t', ?_⟩
    rw [hw]; ring
  have h2pow : (2 : ℤ) ∣ (2 : ℤ) ^ n := pow_dvd_pow 2 hn
  have h2diff : (2 : ℤ) ∣ v ^ 2 * t' - t := dvd_trans h2pow h
  have h2t : (2 : ℤ) ∣ t := by
    have := dvd_sub h4v h2diff
    simpa using this
  obtain ⟨a, ha⟩ := ht
  obtain ⟨b, hb⟩ := h2t
  omega

/-- If `t ≡ t' (mod 8)` are odd and `k ≥ 3`, there is an odd `v` with
`v² t' ≡ t (mod 2^k)`. -/
lemma exists_sq_mul_congr {k : ℕ} (hk : 3 ≤ k) {t t' : ℤ}
    (ht : Odd t) (ht' : Odd t') (h8 : (8 : ℤ) ∣ t - t') :
    ∃ v : ℤ, Odd v ∧ (2 : ℤ) ^ k ∣ v ^ 2 * t' - t := by
  -- inverse of t' mod 2^k
  have hcop : IsCoprime t' ((2 : ℤ) ^ k) := by
    obtain ⟨m, rfl⟩ := ht'
    apply IsCoprime.pow_right
    refine ⟨1, -m, ?_⟩
    ring
  have hne : NeZero (2 ^ k) := ⟨by positivity⟩
  set w : ℤ := ((((t' : ZMod (2 ^ k))⁻¹).val : ℕ) : ℤ) with hwdef
  have htw : ((t' * w : ℤ) : ZMod (2 ^ k)) = 1 := by
    rw [hwdef]
    simpa using (ZMod.coe_int_mul_val_inv (n := 2 ^ k) (m := t') hcop)
  have htw' : (t' : ZMod (2 ^ k)) * (w : ZMod (2 ^ k)) = 1 := by
    simpa [Int.cast_mul] using htw
  have hdvd_w : ((2 ^ k : ℕ) : ℤ) ∣ t' * w - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [htw']
    ring
  have htw8 : (8 : ℤ) ∣ t' * w - 1 := by
    have h2k8 : (8 : ℤ) ∣ ((2 ^ k : ℕ) : ℤ) := by
      have hcast : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by push_cast; ring
      rw [hcast, show (8 : ℤ) = (2 : ℤ) ^ 3 by norm_num]
      exact pow_dvd_pow (2 : ℤ) hk
    exact dvd_trans h2k8 hdvd_w
  have hu8 : (8 : ℤ) ∣ t * w - 1 := by
    have hdiff : t * w - 1 = (t - t') * w + (t' * w - 1) := by ring
    rw [hdiff]
    exact dvd_add (dvd_mul_of_dvd_left h8 w) htw8
  obtain ⟨v, hv⟩ := exists_sq_eq_of_one_mod_eight k hk (t * w) hu8
  have htwodd : Odd (t * w) := odd_of_dvd_sub_one_mod_eight hu8
  have h1odd : Odd (1 : ℤ) := ⟨0, by norm_num⟩
  have hvodd : Odd v := odd_of_dvd_sq_mul_sub (n := k) (by omega)
    (v := v) (t := t * w) (t' := 1) htwodd h1odd (by simpa using hv)
  refine ⟨v, hvodd, ?_⟩
  have hdecomp : v ^ 2 * t' - t = t' * (v ^ 2 - t * w) + t * (t' * w - 1) := by ring
  rw [hdecomp]
  have hcast : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by push_cast; ring
  have hdvd_w' : (2 : ℤ) ^ k ∣ t' * w - 1 := by
    rw [hcast] at hdvd_w
    exact hdvd_w
  have hA : (2 : ℤ) ^ k ∣ t' * (v ^ 2 - t * w) := by
    rw [mul_comm]; exact dvd_mul_of_dvd_left hv t'
  have hB : (2 : ℤ) ^ k ∣ t * (t' * w - 1) := by
    rw [mul_comm]; exact dvd_mul_of_dvd_left hdvd_w' t
  exact dvd_add hA hB

/-- Isometry of cyclic blocks with labels congruent modulo `8` (for `r ≥ 3`). -/
lemma Cform_isometry_of_congr_mod_eight {r : ℕ} (hr : 3 ≤ r) {t t' : ℤ}
    (ht : Odd t) (ht' : Odd t') (h8 : (8 : ℤ) ∣ t - t') :
    ∃ v : ℤ, Odd v ∧ ∀ x : ZMod (2 ^ r), Cform r t' ((v : ZMod (2 ^ r)) * x) = Cform r t x := by
  obtain ⟨v, hvodd, hv⟩ := exists_sq_mul_congr (k := r + 1) (by omega) ht ht' h8
  refine ⟨v, hvodd, ?_⟩
  intro x
  rw [Cform_mul r (by omega) t' v x]
  apply Cform_congr_label
  have hcast : ((2 ^ (r + 1) : ℕ) : ℤ) = (2 : ℤ) ^ (r + 1) := by push_cast; ring
  rw [hcast]
  have hcomm : t' * v ^ 2 - t = v ^ 2 * t' - t := by ring
  rw [hcomm]
  exact hv

/-! ### The two parametric overlap families (Theorem 3.9) -/

/-- Re-express `C_r(t)` with the common denominator `2^{r+d+1}`. -/
lemma Cform_eq_denom_lift (r d : ℕ) (t : ℤ) (x : ZMod (2 ^ r)) :
    Cform r t x = ((((2 ^ d * t * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ (r + d + 1))) : QZ) := by
  unfold Cform
  have hpow : (2 : ℝ) ^ (r + d + 1) = (2 : ℝ) ^ d * (2 : ℝ) ^ (r + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]
  congr 1
  push_cast
  field_simp
  try ring

/-- Fraction-lifting identity with denominator `2^{r+1}` to `2^{r+d+1}`. -/
lemma QZ.frac_lift (r d : ℕ) (A : ℤ) :
    ((((A : ℝ) / ((2 : ℝ) ^ (r + 1)) : ℝ) : QZ))
      = ((((2 ^ d * A : ℤ) : ℝ) / ((2 : ℝ) ^ (r + d + 1)) : ℝ) : QZ) := by
  have hpow : (2 : ℝ) ^ (r + d + 1) = (2 : ℝ) ^ d * (2 : ℝ) ^ (r + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]
  congr 1
  push_cast
  field_simp
  try ring

/-- `(F0)`: the quadratic-form identity underlying
`C_r(a) ⊕ C_r(b) ≅ C_r(a+4b) ⊕ C_r(4a+bc²)` when `c ≡ -a b^{-1} (mod 2^r)`. -/
lemma overlap_F0_apply {r : ℕ} (hr : 1 ≤ r) {a b c : ℤ}
    (hcross : ((2 ^ r : ℕ) : ℤ) ∣ a + b * c)
    (x y : ZMod (2 ^ r)) :
    Cform r a (x + 2 * y) + Cform r b (2 * x + c * y)
      = Cform r (a + 4 * b) x + Cform r (4 * a + b * c ^ 2) y := by
  set m : ℤ := (x.val : ℤ)
  set n : ℤ := (y.val : ℤ)
  have hx : x = ((m : ℤ) : ZMod (2 ^ r)) := by
    dsimp [m]; rw [Int.cast_natCast]; exact (ZMod.natCast_zmod_val x).symm
  have hy : y = ((n : ℤ) : ZMod (2 ^ r)) := by
    dsimp [n]; rw [Int.cast_natCast]; exact (ZMod.natCast_zmod_val y).symm
  have harg1 : x + 2 * y = (((m + 2 * n : ℤ)) : ZMod (2 ^ r)) := by
    rw [hx, hy]; push_cast; ring
  have harg2 : 2 * x + c * y = (((2 * m + c * n : ℤ)) : ZMod (2 ^ r)) := by
    rw [hx, hy]; push_cast; ring
  rw [harg1, harg2, Cform_intCast r hr a (m + 2 * n), Cform_intCast r hr b (2 * m + c * n),
    hx, hy, Cform_intCast r hr (a + 4 * b) m, Cform_intCast r hr (4 * a + b * c ^ 2) n]
  conv_lhs => rw [QZ.coe_div_pow_add]
  conv_rhs => rw [QZ.coe_div_pow_add]
  apply eq_of_dvd_sub_qz_div
  obtain ⟨t, ht⟩ := hcross
  have hpow : ((2 ^ (r + 1) : ℕ) : ℤ) = 2 * ((2 ^ r : ℕ) : ℤ) := by
    have h1 : ((2 ^ (r + 1) : ℕ) : ℤ) = (2 : ℤ) ^ (r + 1) := by push_cast; ring
    have h2 : ((2 ^ r : ℕ) : ℤ) = (2 : ℤ) ^ r := by push_cast; ring
    rw [h1, h2, pow_succ]; ring
  refine ⟨2 * t * m * n, ?_⟩
  have hdiff : a * (m + 2 * n) ^ 2 + b * (2 * m + c * n) ^ 2
        - ((a + 4 * b) * m ^ 2 + (4 * a + b * c ^ 2) * n ^ 2)
      = 4 * (a + b * c) * m * n := by ring
  rw [hdiff, ht, hpow]
  ring

/-- `(Fd)`: the quadratic-form identity underlying
`C_r(a) ⊕ C_s(b) ≅ C_r(a+2^d b) ⊕ C_s(2^d a+bc²)` for `d = s-r ≥ 1`. -/
lemma overlap_Fd_apply {r d : ℕ} (hr : 1 ≤ r) {a b c : ℤ}
    (hcross : ((2 ^ r : ℕ) : ℤ) ∣ a + b * c)
    (x : ZMod (2 ^ r)) (y : ZMod (2 ^ (r + d))) :
    Cform r a (((x.val + (y.val : ℤ) : ℤ) : ZMod (2 ^ r)))
        + Cform (r + d) b ((((2 ^ d) * (x.val : ℤ) + c * (y.val : ℤ) : ℤ) : ZMod (2 ^ (r + d))))
      = Cform r (a + 2 ^ d * b) x + Cform (r + d) (2 ^ d * a + b * c ^ 2) y := by
  set m : ℤ := (x.val : ℤ)
  set n : ℤ := (y.val : ℤ)
  have hd : 1 ≤ r + d := by omega
  have hx : x = ((m : ℤ) : ZMod (2 ^ r)) := by
    dsimp [m]; rw [Int.cast_natCast]; exact (ZMod.natCast_zmod_val x).symm
  have hy : y = ((n : ℤ) : ZMod (2 ^ (r + d))) := by
    dsimp [n]; rw [Int.cast_natCast]; exact (ZMod.natCast_zmod_val y).symm
  have harg1 : (((x.val + (y.val : ℤ) : ℤ) : ZMod (2 ^ r))) = (((m + n : ℤ)) : ZMod (2 ^ r)) := by
    dsimp [m, n]
  have harg2 : ((((2 ^ d) * (x.val : ℤ) + c * (y.val : ℤ) : ℤ) : ZMod (2 ^ (r + d))))
      = (((2 ^ d * m + c * n : ℤ)) : ZMod (2 ^ (r + d))) := by
    dsimp [m, n]
  rw [harg1, harg2, Cform_intCast r hr a (m + n), Cform_intCast (r + d) hd b (2 ^ d * m + c * n),
    hx, hy, Cform_intCast r hr (a + 2 ^ d * b) m, Cform_intCast (r + d) hd (2 ^ d * a + b * c ^ 2) n]
  rw [QZ.frac_lift r d (a * (m + n) ^ 2), QZ.frac_lift r d ((a + 2 ^ d * b) * m ^ 2)]
  conv_lhs => rw [QZ.coe_div_pow_add]
  conv_rhs => rw [QZ.coe_div_pow_add]
  apply eq_of_dvd_sub_qz_div
  obtain ⟨t, ht⟩ := hcross
  have hpow : ((2 ^ (r + d + 1) : ℕ) : ℤ) = 2 ^ (d + 1) * ((2 ^ r : ℕ) : ℤ) := by
    have h1 : ((2 ^ (r + d + 1) : ℕ) : ℤ) = (2 : ℤ) ^ (r + d + 1) := by push_cast; ring
    have h2 : ((2 ^ r : ℕ) : ℤ) = (2 : ℤ) ^ r := by push_cast; ring
    rw [h1, h2]
    rw [show r + d + 1 = (d + 1) + r by omega, pow_add]
  refine ⟨t * m * n, ?_⟩
  have hdiff : 2 ^ d * (a * (m + n) ^ 2)
        + b * (2 ^ d * m + c * n) ^ 2
        - (2 ^ d * ((a + 2 ^ d * b) * m ^ 2) + (2 ^ d * a + b * c ^ 2) * n ^ 2)
      = 2 ^ (d + 1) * (a + b * c) * m * n := by ring
  rw [hdiff, ht, hpow]
  ring

/-! ### Packaging the overlap identities as isometries -/

/-- An odd integer is coprime to every power of `2`. -/
lemma isCoprime_two_pow_of_odd {u : ℤ} (hu : Odd u) (k : ℕ) :
    IsCoprime u ((2 ^ k : ℕ) : ℤ) := by
  obtain ⟨m, rfl⟩ := hu
  have hcast : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by push_cast; ring
  rw [hcast]
  apply IsCoprime.pow_right
  refine ⟨1, -m, ?_⟩
  ring

/-- Multiplication by the inverse of an odd residue is `1` in `ZMod (2^k)`. -/
lemma odd_mul_inv_eq_one {k : ℕ} {u : ℤ} (hu : Odd u) :
    (u : ZMod (2 ^ k)) * ((u : ZMod (2 ^ k))⁻¹) = 1 := by
  apply ZMod.coe_int_mul_inv_eq_one
  exact isCoprime_two_pow_of_odd hu k

/-- If `a,b` are odd and `2 | a + b c`, then `c` is odd. -/
lemma odd_of_two_dvd_add_mul {a b c : ℤ} (ha : Odd a) (hb : Odd b)
    (h : (2 : ℤ) ∣ a + b * c) : Odd c := by
  have h2 : ((a : ZMod 2) + (b : ZMod 2) * (c : ZMod 2)) = 0 := by
    have hz : (((a + b * c : ℤ)) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (a + b * c) 2).mpr h
    simpa using hz
  have ha2 : (a : ZMod 2) = 1 := ha.intCast_zmod_two
  have hb2 : (b : ZMod 2) = 1 := hb.intCast_zmod_two
  rw [ha2, hb2] at h2
  have hc2 : (c : ZMod 2) = 1 := by
    have h2' : (1 : ZMod 2) + (c : ZMod 2) = 0 := by simpa using h2
    have hsmall : ∀ z : ZMod 2, (1 : ZMod 2) + z = 0 → z = 1 := by decide
    exact hsmall (c : ZMod 2) h2'
  rw [ZMod.intCast_eq_one_iff_odd] at hc2
  exact hc2

/-- The `(F_0)` additive map `(x,y) ↦ (x+2y, 2x+cy)` on `(ℤ/2^r)^2`. -/
noncomputable def overlapF0Hom (r : ℕ) (c : ℤ) :
    (ZMod (2 ^ r) × ZMod (2 ^ r)) →+ (ZMod (2 ^ r) × ZMod (2 ^ r)) where
  toFun p := (p.1 + 2 * p.2, 2 * p.1 + (c : ZMod (2 ^ r)) * p.2)
  map_zero' := by simp
  map_add' := by
    intro p q
    ext <;> simp <;> ring

/-- `(F_0)` as an isometry of forms. -/
theorem overlap_F0_isometry {r : ℕ} (hr : 1 ≤ r) {a b c : ℤ}
    (ha : Odd a) (hb : Odd b) (hcross : ((2 ^ r : ℕ) : ℤ) ∣ a + b * c) :
    ∃ e : (ZMod (2 ^ r) × ZMod (2 ^ r)) ≃+ (ZMod (2 ^ r) × ZMod (2 ^ r)),
      ∀ p, Cform r a (e p).1 + Cform r b (e p).2
        = Cform r (a + 4 * b) p.1 + Cform r (4 * a + b * c ^ 2) p.2 := by
  have hc_odd : Odd c := by
    apply odd_of_two_dvd_add_mul ha hb
    have h2r : (2 : ℤ) ∣ ((2 ^ r : ℕ) : ℤ) := by
      have hr1 : 1 ≤ r := hr
      have hcast : ((2 ^ r : ℕ) : ℤ) = (2 : ℤ) ^ r := by push_cast; ring
      rw [hcast]
      exact pow_dvd_pow 2 hr1
    exact dvd_trans h2r hcross
  have hDodd : Odd (c - 4) := by
    obtain ⟨m, hm⟩ := hc_odd
    exact ⟨m - 2, by linarith⟩
  let w : ZMod (2 ^ r) := (((c - 4 : ℤ) : ZMod (2 ^ r)))⁻¹
  have hwD : (((c - 4 : ℤ) : ZMod (2 ^ r))) * w = 1 :=
    odd_mul_inv_eq_one hDodd
  have hDw : w * (((c - 4 : ℤ) : ZMod (2 ^ r))) = 1 := by
    rw [mul_comm]; exact hwD
  let f := overlapF0Hom r c
  have hinj : Function.Injective f := by
    intro p q hpq
    have h0 : f (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    have hx : (p.1 - q.1) + 2 * (p.2 - q.2) = 0 := congrArg Prod.fst h0
    have hy : 2 * (p.1 - q.1) + (c : ZMod (2 ^ r)) * (p.2 - q.2) = 0 := congrArg Prod.snd h0
    have hD : ((c - 4 : ℤ) : ZMod (2 ^ r)) * (p.2 - q.2) = 0 := by
      have heq : 2 * (p.1 - q.1) + (c : ZMod (2 ^ r)) * (p.2 - q.2)
          - 2 * ((p.1 - q.1) + 2 * (p.2 - q.2))
          = ((c - 4 : ℤ) : ZMod (2 ^ r)) * (p.2 - q.2) := by
        push_cast; ring
      rw [← heq, hy, hx]; ring
    have hy0 : p.2 - q.2 = 0 := by
      calc p.2 - q.2 = 1 * (p.2 - q.2) := by rw [one_mul]
        _ = (w * ((c - 4 : ℤ) : ZMod (2 ^ r))) * (p.2 - q.2) := by rw [hDw]
        _ = w * (((c - 4 : ℤ) : ZMod (2 ^ r)) * (p.2 - q.2)) := by rw [mul_assoc]
        _ = w * 0 := by rw [hD]
        _ = 0 := by rw [mul_zero]
    have hx0 : p.1 - q.1 = 0 := by
      rw [hy0] at hx
      simpa using hx
    exact Prod.ext (sub_eq_zero.mp hx0) (sub_eq_zero.mp hy0)
  let e : (ZMod (2 ^ r) × ZMod (2 ^ r)) ≃+ (ZMod (2 ^ r) × ZMod (2 ^ r)) :=
    AddEquiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  refine ⟨e, ?_⟩
  intro p
  change Cform r a (f p).1 + Cform r b (f p).2
      = Cform r (a + 4 * b) p.1 + Cform r (4 * a + b * c ^ 2) p.2
  exact overlap_F0_apply hr hcross p.1 p.2


/-! ### Mixed-modulus maps for `(Fd)` -/

/-- The difference of representatives in an addition is divisible by the modulus. -/
lemma val_add_sub_dvd (r : ℕ) (x y : ZMod (2 ^ r)) :
    ((2 ^ r : ℕ) : ℤ) ∣ ((x + y).val : ℤ) - ((x.val : ℤ) + (y.val : ℤ)) := by
  have hzero : ((((x + y).val : ℤ) - ((x.val : ℤ) + (y.val : ℤ)) : ℤ) : ZMod (2 ^ r)) = 0 := by
    have hx : (((x.val : ℤ) : ZMod (2 ^ r))) = x := by
      rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val x
    have hy : (((y.val : ℤ) : ZMod (2 ^ r))) = y := by
      rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val y
    have hxy : ((((x + y).val : ℤ) : ZMod (2 ^ r))) = x + y := by
      rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val (x + y)
    rw [Int.cast_sub, Int.cast_add, hxy, hx, hy]
    ring
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ r)).mp hzero

/-- Reduction `ZMod (2^{r+d}) → ZMod (2^r)`. -/
noncomputable def redMod (r d : ℕ) : ZMod (2 ^ (r + d)) →+ ZMod (2 ^ r) where
  toFun y := ((y.val : ℕ) : ZMod (2 ^ r))
  map_zero' := by simp
  map_add' := by
    intro x y
    have hd := val_add_sub_dvd (r + d) x y
    -- project the divisibility by 2^{r+d} to 2^r
    have hd' : ((2 ^ r : ℕ) : ℤ) ∣ ((x + y).val : ℤ) - ((x.val : ℤ) + (y.val : ℤ)) := by
      have hpow : ((2 ^ r : ℕ) : ℤ) ∣ ((2 ^ (r + d) : ℕ) : ℤ) := by
        have h1 : ((2 ^ r : ℕ) : ℤ) = (2 : ℤ) ^ r := by push_cast; ring
        have h2 : ((2 ^ (r + d) : ℕ) : ℤ) = (2 : ℤ) ^ (r + d) := by push_cast; ring
        rw [h1, h2]
        exact pow_dvd_pow 2 (Nat.le_add_right r d)
      exact dvd_trans hpow hd
    have hzero : ((((x + y).val : ℤ) - ((x.val : ℤ) + (y.val : ℤ)) : ℤ) : ZMod (2 ^ r)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ r)).mpr hd'
    have hsub : ((((x + y).val : ℕ) : ZMod (2 ^ r)))
        - ((((x.val : ℕ) : ZMod (2 ^ r))) + (((y.val : ℕ) : ZMod (2 ^ r)))) = 0 := by
      simpa [Int.cast_sub, Int.cast_add, Int.cast_natCast] using hzero
    exact sub_eq_zero.mp hsub

lemma redMod_apply_nat (r d : ℕ) (y : ZMod (2 ^ (r + d))) :
    redMod r d y = ((y.val : ℕ) : ZMod (2 ^ r)) := rfl

lemma redMod_apply (r d : ℕ) (y : ZMod (2 ^ (r + d))) :
    redMod r d y = ((y.val : ℤ) : ZMod (2 ^ r)) := by
  rw [redMod_apply_nat]
  push_cast
  ring

/-- Lifting `ZMod (2^r) → ZMod (2^{r+d})` by multiplication by `2^d`. -/
noncomputable def liftMod (r d : ℕ) : ZMod (2 ^ r) →+ ZMod (2 ^ (r + d)) where
  toFun x := (((2 ^ d * (x.val : ℤ) : ℤ)) : ZMod (2 ^ (r + d)))
  map_zero' := by simp
  map_add' := by
    intro x y
    have hdiffmod : ((((x + y).val : ℤ) - ((x.val : ℤ) + (y.val : ℤ)) : ℤ) : ZMod (2 ^ r)) = 0 := by
      have hx : (((x.val : ℤ) : ZMod (2 ^ r))) = x := by
        rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val x
      have hy : (((y.val : ℤ) : ZMod (2 ^ r))) = y := by
        rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val y
      have hxy : ((((x + y).val : ℤ) : ZMod (2 ^ r))) = x + y := by
        rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val (x + y)
      rw [Int.cast_sub, Int.cast_add, hxy, hx, hy]
      ring
    have hdvd : ((2 ^ r : ℕ) : ℤ) ∣ ((x + y).val : ℤ) - ((x.val : ℤ) + (y.val : ℤ)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ r)).mp hdiffmod
    obtain ⟨t, ht⟩ := hdvd
    rw [show ((((2 ^ d * ((x + y).val : ℤ) : ℤ)) : ZMod (2 ^ (r + d))))
          = (((2 ^ d * (x.val : ℤ) + 2 ^ d * (y.val : ℤ) : ℤ)) : ZMod (2 ^ (r + d))) by
      rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
      have hcast : ((2 ^ (r + d) : ℕ) : ℤ) = (2 : ℤ) ^ d * ((2 ^ r : ℕ) : ℤ) := by
        have h1 : ((2 ^ (r + d) : ℕ) : ℤ) = (2 : ℤ) ^ (r + d) := by push_cast; ring
        have h2 : ((2 ^ r : ℕ) : ℤ) = (2 : ℤ) ^ r := by push_cast; ring
        rw [h1, h2, add_comm r d, pow_add]
      rw [hcast]
      refine ⟨-t, ?_⟩
      have hsub : 2 ^ d * (x.val : ℤ) + 2 ^ d * (y.val : ℤ) - 2 ^ d * ((x + y).val : ℤ)
          = - (2 ^ d * (((x + y).val : ℤ) - ((x.val : ℤ) + (y.val : ℤ)))) := by ring
      rw [hsub, ht]
      ring]
    push_cast
    ring

/-- Lifting a reduced element recovers multiplication by `2^d`. -/
lemma liftMod_redMod (r d : ℕ) (y : ZMod (2 ^ (r + d))) :
    liftMod r d (redMod r d y) = ((2 : ZMod (2 ^ (r + d))) ^ d) * y := by
  have hred : redMod r d y = ((y.val : ℤ) : ZMod (2 ^ r)) := redMod_apply r d y
  have hredval : (((redMod r d y).val : ℤ) : ZMod (2 ^ r)) = ((y.val : ℤ) : ZMod (2 ^ r)) := by
    calc (((redMod r d y).val : ℤ) : ZMod (2 ^ r))
        = redMod r d y := by
          rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val _
      _ = ((y.val : ℤ) : ZMod (2 ^ r)) := hred
  have hdvd : ((2 ^ r : ℕ) : ℤ) ∣ ((redMod r d y).val : ℤ) - (y.val : ℤ) := by
    have hmod := (ZMod.intCast_eq_intCast_iff _ _ (2 ^ r)).mp hredval
    exact Int.modEq_iff_dvd.mp hmod.symm
  obtain ⟨s, hs⟩ := hdvd
  have hL : liftMod r d (redMod r d y)
      = (((2 ^ d * ((redMod r d y).val : ℤ) : ℤ)) : ZMod (2 ^ (r + d))) := rfl
  have hR : ((2 : ZMod (2 ^ (r + d))) ^ d) * y
      = ((((2 ^ d * (y.val : ℤ) : ℤ)) : ℤ) : ZMod (2 ^ (r + d))) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val y]
    push_cast
    ring
  rw [hL, hR, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
  have hcast : ((2 ^ (r + d) : ℕ) : ℤ) = (2 : ℤ) ^ d * ((2 ^ r : ℕ) : ℤ) := by
    have h1 : ((2 ^ (r + d) : ℕ) : ℤ) = (2 : ℤ) ^ (r + d) := by push_cast; ring
    have h2 : ((2 ^ r : ℕ) : ℤ) = (2 : ℤ) ^ r := by push_cast; ring
    rw [h1, h2, add_comm r d, pow_add]
  rw [hcast]
  refine ⟨-s, ?_⟩
  have hsub : 2 ^ d * (y.val : ℤ) - 2 ^ d * ((redMod r d y).val : ℤ)
      = - (2 ^ d * (((redMod r d y).val : ℤ) - (y.val : ℤ))) := by ring
  rw [hsub, hs]
  ring

/-- The `(F_d)` additive map `(x,y) ↦ (x + y, 2^d x + c y)` on
`ZMod (2^r) × ZMod (2^{r+d})`. -/
noncomputable def overlapFdHom (r d : ℕ) (c : ℤ) :
    (ZMod (2 ^ r) × ZMod (2 ^ (r + d))) →+ (ZMod (2 ^ r) × ZMod (2 ^ (r + d))) where
  toFun p := (p.1 + redMod r d p.2, liftMod r d p.1 + (c : ZMod (2 ^ (r + d))) * p.2)
  map_zero' := by simp
  map_add' := by
    intro p q
    ext
    · simp; ring
    · simp; ring

/-- `(F_d)` as an isometry of forms. -/
theorem overlap_Fd_isometry {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) {a b c : ℤ}
    (ha : Odd a) (hb : Odd b) (hcross : ((2 ^ r : ℕ) : ℤ) ∣ a + b * c) :
    ∃ e : (ZMod (2 ^ r) × ZMod (2 ^ (r + d))) ≃+
        (ZMod (2 ^ r) × ZMod (2 ^ (r + d))),
      ∀ p, Cform r a (e p).1 + Cform (r + d) b (e p).2
        = Cform r (a + 2 ^ d * b) p.1 + Cform (r + d) (2 ^ d * a + b * c ^ 2) p.2 := by
  have hc_odd : Odd c := by
    apply odd_of_two_dvd_add_mul ha hb
    have h2r : (2 : ℤ) ∣ ((2 ^ r : ℕ) : ℤ) := by
      have hcast : ((2 ^ r : ℕ) : ℤ) = (2 : ℤ) ^ r := by push_cast; ring
      rw [hcast]
      exact pow_dvd_pow 2 hr
    exact dvd_trans h2r hcross
  have hDodd : Odd (c - 2 ^ d) := by
    obtain ⟨m, hm⟩ := hc_odd
    have h2d : (2 : ℤ) ∣ 2 ^ d := by
      refine ⟨2 ^ (d - 1), ?_⟩
      conv_lhs => rw [show d = (d - 1) + 1 by omega]
      rw [pow_succ]
      ring
    obtain ⟨u, hu⟩ := h2d
    refine ⟨m - u, ?_⟩
    rw [hm, hu]; ring
  let w : ZMod (2 ^ (r + d)) := (((c - 2 ^ d : ℤ) : ZMod (2 ^ (r + d))))⁻¹
  have hDw : w * (((c - 2 ^ d : ℤ) : ZMod (2 ^ (r + d)))) = 1 := by
    rw [mul_comm]
    exact odd_mul_inv_eq_one hDodd
  let f := overlapFdHom r d c
  have hinj : Function.Injective f := by
    intro p q hpq
    have h0 : f (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    have hx : (p.1 - q.1) + redMod r d (p.2 - q.2) = 0 := congrArg Prod.fst h0
    have hy : liftMod r d (p.1 - q.1) + (c : ZMod (2 ^ (r + d))) * (p.2 - q.2) = 0 :=
      congrArg Prod.snd h0
    -- lift the first equation
    have hx' : liftMod r d (p.1 - q.1) + ((2 : ZMod (2 ^ (r + d))) ^ d) * (p.2 - q.2) = 0 := by
      have h := congrArg (liftMod r d) hx
      rw [map_add, map_zero] at h
      -- liftMod (redMod ...) = 2^d * ...
      rw [liftMod_redMod] at h
      exact h
    have hD : (((c - 2 ^ d : ℤ) : ZMod (2 ^ (r + d)))) * (p.2 - q.2) = 0 := by
      have heq : liftMod r d (p.1 - q.1) + (c : ZMod (2 ^ (r + d))) * (p.2 - q.2)
          - (liftMod r d (p.1 - q.1) + ((2 : ZMod (2 ^ (r + d))) ^ d) * (p.2 - q.2))
          = (((c - 2 ^ d : ℤ) : ZMod (2 ^ (r + d)))) * (p.2 - q.2) := by
        push_cast; ring
      rw [← heq, hy, hx']; ring
    have hy0 : p.2 - q.2 = 0 := by
      calc p.2 - q.2 = 1 * (p.2 - q.2) := by rw [one_mul]
        _ = (w * (((c - 2 ^ d : ℤ) : ZMod (2 ^ (r + d))))) * (p.2 - q.2) := by rw [hDw]
        _ = w * ((((c - 2 ^ d : ℤ) : ZMod (2 ^ (r + d)))) * (p.2 - q.2)) := by rw [mul_assoc]
        _ = w * 0 := by rw [hD]
        _ = 0 := by rw [mul_zero]
    have hx0 : p.1 - q.1 = 0 := by
      rw [hy0, map_zero, add_zero] at hx
      exact hx
    exact Prod.ext (sub_eq_zero.mp hx0) (sub_eq_zero.mp hy0)
  let e : (ZMod (2 ^ r) × ZMod (2 ^ (r + d))) ≃+
      (ZMod (2 ^ r) × ZMod (2 ^ (r + d))) :=
    AddEquiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  refine ⟨e, ?_⟩
  intro p
  change Cform r a (f p).1 + Cform (r + d) b (f p).2
      = Cform r (a + 2 ^ d * b) p.1 + Cform (r + d) (2 ^ d * a + b * c ^ 2) p.2
  -- rewrite `f p` in the form used by overlap_Fd_apply
  have h1 : (f p).1 = (((p.1.val + (p.2.val : ℤ) : ℤ) : ZMod (2 ^ r))) := by
    show p.1 + redMod r d p.2 = _
    rw [redMod_apply]
    have hp1 : p.1 = ((p.1.val : ℤ) : ZMod (2 ^ r)) := by
      rw [Int.cast_natCast]; exact (ZMod.natCast_zmod_val p.1).symm
    conv_lhs => rw [hp1]
    push_cast; ring
  have h2 : (f p).2 = ((((2 ^ d) * (p.1.val : ℤ) + c * (p.2.val : ℤ) : ℤ) : ZMod (2 ^ (r + d)))) := by
    show liftMod r d p.1 + (c : ZMod (2 ^ (r + d))) * p.2 = _
    have hp2 : p.2 = ((p.2.val : ℤ) : ZMod (2 ^ (r + d))) := by
      rw [Int.cast_natCast]; exact (ZMod.natCast_zmod_val p.2).symm
    conv_lhs => rw [hp2]
    change (((2 ^ d * (p.1.val : ℤ) : ℤ)) : ZMod (2 ^ (r + d))) + (c : ZMod (2 ^ (r + d))) * ((p.2.val : ℤ) : ZMod (2 ^ (r + d))) = _
    push_cast; ring
  rw [h1, h2]
  exact overlap_Fd_apply hr hcross p.1 p.2


/-! ## Anti-involutions: basic families and the cyclic-pair criterion -/

/-- `C_r(-t) = -C_r(t)`. -/
lemma Cform_neg (r : ℕ) (t : ℤ) (x : ZMod (2 ^ r)) :
    Cform r (-t) x = - Cform r t x := by
  unfold Cform
  rw [QZ.coe_div_pow_neg]
  congr 1
  push_cast
  ring

/-- Multiplication by an odd integer on `ZMod (2^r)` is an additive equivalence. -/
noncomputable def mulAddEquivOfOdd (r : ℕ) {u : ℤ} (hu : Odd u) :
    ZMod (2 ^ r) ≃+ ZMod (2 ^ r) where
  toFun x := (u : ZMod (2 ^ r)) * x
  invFun x := (((u : ZMod (2 ^ r))⁻¹) * x)
  left_inv x := by
    show (((u : ZMod (2 ^ r))⁻¹)) * ((u : ZMod (2 ^ r)) * x) = x
    rw [← mul_assoc, mul_comm ((u : ZMod (2 ^ r))⁻¹) (u : ZMod (2 ^ r)),
      odd_mul_inv_eq_one hu, one_mul]
  right_inv x := by
    show (u : ZMod (2 ^ r)) * (((u : ZMod (2 ^ r))⁻¹) * x) = x
    rw [← mul_assoc, odd_mul_inv_eq_one hu, one_mul]
  map_add' x y := by ring

/-- `E_s` admits the anti-involution `(x,y) ↦ (x,-y)`. -/
lemma Eform_neg_right (s : ℕ) (x y : ZMod (2 ^ s)) :
    Eform s (x, -y) = - Eform s (x, y) := by
  have hx : x = ((x.val : ℤ) : ZMod (2 ^ s)) := by
    rw [Int.cast_natCast]; exact (ZMod.natCast_zmod_val x).symm
  have hy : y = ((y.val : ℤ) : ZMod (2 ^ s)) := by
    rw [Int.cast_natCast]; exact (ZMod.natCast_zmod_val y).symm
  have hny : -y = (((-(y.val : ℤ)) : ℤ) : ZMod (2 ^ s)) := by
    conv_lhs => rw [hy]
    push_cast; ring
  conv_lhs => rw [hx, hny]
  conv_rhs => rw [hx, hy]
  rw [Eform_intCast s (x.val : ℤ) (-(y.val : ℤ)), Eform_intCast s (x.val : ℤ) (y.val : ℤ)]
  rw [QZ.coe_div_pow_neg]
  congr 1
  push_cast
  ring

theorem admitsAntiInvolution_E (s : ℕ) : AdmitsAntiInvolution (Eform s) := by
  let e : (ZMod (2 ^ s) × ZMod (2 ^ s)) ≃+ (ZMod (2 ^ s) × ZMod (2 ^ s)) :=
    { toFun := fun p => (p.1, -p.2)
      invFun := fun p => (p.1, -p.2)
      left_inv := by intro p; ext <;> simp
      right_inv := by intro p; ext <;> simp
      map_add' := by intro p q; ext <;> simp [add_comm, add_left_comm, add_assoc] }
  refine ⟨e, ?_, ?_⟩
  · intro p
    exact Eform_neg_right s p.1 p.2
  · ext p <;> simp [e]

/-- Forms with denominator `2` are two-torsion valued, so `q = -q`. -/
lemma QZ.frac_two_self_neg (A : ℤ) :
    ((((A : ℝ) / (2 : ℝ) : ℝ) : QZ)) = - ((((A : ℝ) / (2 : ℝ) : ℝ) : QZ)) := by
  rw [← AddCircle.coe_neg, QZ.coe_eq_iff]
  refine ⟨A, ?_⟩
  push_cast
  ring

lemma Eform_one_self_neg (p : ZMod 2 × ZMod 2) : Eform 1 p = - Eform 1 p := by
  unfold Eform
  norm_num only [pow_one]
  exact QZ.frac_two_self_neg ((p.1.val : ℤ) * (p.2.val : ℤ))

lemma Fform_one_self_neg (p : ZMod 2 × ZMod 2) : Fform 1 p = - Fform 1 p := by
  unfold Fform
  norm_num only [pow_one]
  exact QZ.frac_two_self_neg ((p.1.val : ℤ) ^ 2 + (p.1.val : ℤ) * (p.2.val : ℤ) + (p.2.val : ℤ) ^ 2)

/-- Any orthogonal sum of `E_1` and `F_1` blocks satisfies `q = -q`. -/
lemma EFsum_self_neg (n m : ℕ) (p : (Fin n → ZMod 2 × ZMod 2) × (Fin m → ZMod 2 × ZMod 2)) :
    EFsum n m p = - EFsum n m p := by
  unfold EFsum
  rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Eform_one_self_neg (p.1 i)
  · exact Finset.sum_congr rfl fun j _ => Fform_one_self_neg (p.2 j)

/-- **Cyclic equal-exponent pairs, sufficiency**: for `R ≥ 3`, odd `a,b`, if
`a+b ≡ 0 (mod 8)`, then `C_R(a) ⊕ C_R(b)` admits an anti-involution. -/
theorem cyclic_pair_admits_of_mod8 {R : ℕ} (hR : 3 ≤ R) {a b : ℤ}
    (ha : Odd a) (hb : Odd b) (h8 : (8 : ℤ) ∣ a + b) :
    AdmitsAntiInvolution (Cform R a ⊕ᵩ Cform R b) := by
  have ha_neg : Odd (-a) := by
    obtain ⟨m, hm⟩ := ha
    exact ⟨-m - 1, by linarith⟩
  have h8' : (8 : ℤ) ∣ (-a) - b := by
    have : -a - b = -(a + b) := by ring
    rw [this]; exact dvd_neg.mpr h8
  obtain ⟨u, huodd, hu⟩ := exists_sq_mul_congr (k := R + 1) (by omega) ha_neg hb h8'
  have hlabel : ((2 ^ (R + 1) : ℕ) : ℤ) ∣ b * u ^ 2 - (-a) := by
    have hcast : ((2 ^ (R + 1) : ℕ) : ℤ) = (2 : ℤ) ^ (R + 1) := by push_cast; ring
    rw [hcast]
    have hcomm : b * u ^ 2 - (-a) = u ^ 2 * b - (-a) := by ring
    rw [hcomm]
    exact hu
  let φ : ZMod (2 ^ R) ≃+ ZMod (2 ^ R) := mulAddEquivOfOdd R huodd
  apply admitsAntiInvolution_orthSum_of_antiIsometry (Cform R a) (Cform R b) φ
  intro x
  change Cform R b ((u : ZMod (2 ^ R)) * x) = - Cform R a x
  rw [Cform_mul R (by omega) b u x]
  rw [show - Cform R a x = Cform R (-a) x from (Cform_neg R a x).symm]
  apply Cform_congr_label
  exact hlabel


/-! ### Form isometries and transfer of anti-involutions -/

/-- Two quadratic forms are isometric. -/
def Isometric {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (qA : A → QZ) (qB : B → QZ) : Prop :=
  ∃ e : A ≃+ B, ∀ x, qB (e x) = qA x

lemma Isometric.refl {A : Type*} [AddCommGroup A] (q : A → QZ) : Isometric q q :=
  ⟨AddEquiv.refl A, fun x => rfl⟩

lemma Isometric.symm {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {qA : A → QZ} {qB : B → QZ} (h : Isometric qA qB) : Isometric qB qA := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun y => ?_⟩
  have := he (e.symm y)
  simpa using this.symm

lemma Isometric.trans {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {qA : A → QZ} {qB : B → QZ} {qC : C → QZ}
    (hAB : Isometric qA qB) (hBC : Isometric qB qC) : Isometric qA qC := by
  obtain ⟨e, he⟩ := hAB
  obtain ⟨f, hf⟩ := hBC
  refine ⟨e.trans f, fun x => ?_⟩
  simp only [AddEquiv.trans_apply]
  rw [hf, he]

theorem AdmitsAntiInvolution.of_isometric {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {qA : A → QZ} {qB : B → QZ} (h : Isometric qA qB)
    (hA : AdmitsAntiInvolution qA) : AdmitsAntiInvolution qB := by
  obtain ⟨e, he⟩ := h
  obtain ⟨σ, hσ1, hσ2⟩ := hA
  have hσinv : ∀ x : A, σ (σ x) = x := by
    intro x
    have := congrArg (fun f : A ≃+ A => f x) hσ2
    simpa using this
  let τ : B ≃+ B := (e.symm.trans σ).trans e
  refine ⟨τ, ?_, ?_⟩
  · intro y
    change qB (e (σ (e.symm y))) = - qB y
    rw [he (σ (e.symm y)), hσ1 (e.symm y)]
    have hback : qB y = qA (e.symm y) := by
      have := he (e.symm y)
      simpa using this
    rw [hback]
  · ext y
    change e (σ (e.symm (e (σ (e.symm y))))) = y
    simp only [AddEquiv.symm_apply_apply]
    rw [hσinv]
    simp

/-- Componentwise isometries of two-block cyclic forms. -/
lemma C2Form_isometric_diag {r s : ℕ} {a a' b b' : ℤ}
    (ha : Isometric (Cform r a) (Cform r a'))
    (hb : Isometric (Cform s b) (Cform s b')) :
    Isometric (C2Form r s a b) (C2Form r s a' b') := by
  obtain ⟨e1, h1⟩ := ha
  obtain ⟨e2, h2⟩ := hb
  refine ⟨AddEquiv.prodCongr e1 e2, ?_⟩
  intro p
  show Cform r a' (e1 p.1) + Cform s b' (e2 p.2) = Cform r a p.1 + Cform s b p.2
  rw [h1, h2]

/-- Swapping the two equal-modulus cyclic summands. -/
lemma C2Form_swap_isometric (r : ℕ) (a b : ℤ) :
    Isometric (C2Form r r a b) (C2Form r r b a) := by
  refine ⟨AddEquiv.prodComm, ?_⟩
  intro p
  show Cform r b p.2 + Cform r a p.1 = Cform r a p.1 + Cform r b p.2
  abel

/-- Diagonal isometry of cyclic blocks with labels congruent modulo `8`. -/
lemma Cform_isometric_of_congr_mod_eight {r : ℕ} (hr : 3 ≤ r) {t t' : ℤ}
    (ht : Odd t) (ht' : Odd t') (h8 : (8 : ℤ) ∣ t - t') :
    Isometric (Cform r t) (Cform r t') := by
  obtain ⟨v, hvodd, hv⟩ := Cform_isometry_of_congr_mod_eight hr ht ht' h8
  refine ⟨mulAddEquivOfOdd r hvodd, ?_⟩
  intro x
  exact hv x

/-- For odd `b`, `a + b c` is divisible by `2^r` for some integer `c`. -/
lemma exists_mul_add_dvd {r : ℕ} {a b : ℤ} (hb : Odd b) :
    ∃ c : ℤ, ((2 ^ r : ℕ) : ℤ) ∣ a + b * c := by
  let binv : ZMod (2 ^ r) := (b : ZMod (2 ^ r))⁻¹
  let c : ℤ := - a * ((binv.val : ℕ) : ℤ)
  refine ⟨c, ?_⟩
  have hbinv : (b : ZMod (2 ^ r)) * binv = 1 := odd_mul_inv_eq_one hb
  have hval : ((binv.val : ℕ) : ZMod (2 ^ r)) = binv := ZMod.natCast_zmod_val binv
  have hzero : (((a + b * c : ℤ)) : ZMod (2 ^ r)) = 0 := by
    have hc : ((c : ℤ) : ZMod (2 ^ r)) = - (a : ZMod (2 ^ r)) * binv := by
      dsimp [c]
      rw [Int.cast_mul, Int.cast_neg, Int.cast_natCast]
      rw [hval]
    rw [Int.cast_add, Int.cast_mul, hc]
    rw [show (b : ZMod (2 ^ r)) * (-(a : ZMod (2 ^ r)) * binv)
        = - (a : ZMod (2 ^ r)) * ((b : ZMod (2 ^ r)) * binv) by ring]
    rw [hbinv]
    ring
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a + b * c) (2 ^ r)).mp hzero


/-- Odd squares are `1` modulo `8`. -/
lemma odd_sq_mod_eight {x : ℤ} (hx : Odd x) : (8 : ℤ) ∣ x ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := hx
  have he : Even (k * (k + 1)) := Int.even_mul_succ_self k
  obtain ⟨m, hm⟩ := he
  refine ⟨m, ?_⟩
  have h2 : (2 * k + 1) ^ 2 - 1 = 4 * (k * (k + 1)) := by ring
  rw [h2, hm]
  ring

/-- Oddness is preserved by `4 + 3 c²` for odd `c`. -/
lemma odd_four_add_three_mul_sq {c : ℤ} (hc : Odd c) : Odd (4 + 3 * c ^ 2) := by
  obtain ⟨k, rfl⟩ := hc
  exact ⟨6 * k ^ 2 + 6 * k + 3, by ring⟩

/-- Oddness is preserved by `20 + 7 c²` for odd `c`. -/
lemma odd_twenty_add_seven_mul_sq {c : ℤ} (hc : Odd c) : Odd (20 + 7 * c ^ 2) := by
  obtain ⟨k, rfl⟩ := hc
  exact ⟨14 * k ^ 2 + 14 * k + 13, by ring⟩

/-- `C_r(1) ⊕ C_r(3) ≅ - (C_r(1) ⊕ C_r(3))` for `r ≥ 3`. -/
theorem C2Form_reality_1_3 {r : ℕ} (hr : 3 ≤ r) :
    Isometric (C2Form r r 1 3) (C2Form r r (-1) (-3)) := by
  obtain ⟨c, hc⟩ := exists_mul_add_dvd (r := r) (a := 1) (b := 3) (by decide)
  have hc_odd : Odd c := by
    apply odd_of_two_dvd_add_mul (by decide : Odd (1 : ℤ)) (by decide : Odd (3 : ℤ))
    have h2r : (2 : ℤ) ∣ ((2 ^ r : ℕ) : ℤ) := by
      have hcast : ((2 ^ r : ℕ) : ℤ) = (2 : ℤ) ^ r := by push_cast; ring
      rw [hcast]; exact pow_dvd_pow 2 (by omega : 1 ≤ r)
    exact dvd_trans h2r hc
  have hc2 : (8 : ℤ) ∣ c ^ 2 - 1 := odd_sq_mod_eight hc_odd
  obtain ⟨e0, he0⟩ := overlap_F0_isometry (by omega : 1 ≤ r) (by decide : Odd (1 : ℤ)) (by decide : Odd (3 : ℤ)) hc
  have hF0 : Isometric (C2Form r r (1 + 4 * 3) (4 * 1 + 3 * c ^ 2)) (C2Form r r 1 3) := ⟨e0, he0⟩
  have hT1 : Isometric (Cform r 13) (Cform r 5) :=
    Cform_isometric_of_congr_mod_eight hr (by decide) (by decide) (by norm_num)
  have hT2 : Isometric (Cform r (4 + 3 * c ^ 2)) (Cform r 7) := by
    apply Cform_isometric_of_congr_mod_eight hr (odd_four_add_three_mul_sq hc_odd) (by decide)
    have hdiff : 4 + 3 * c ^ 2 - 7 = 3 * (c ^ 2 - 1) := by ring
    rw [hdiff]
    exact dvd_mul_of_dvd_right hc2 3
  have hT : Isometric (C2Form r r (1 + 4 * 3) (4 * 1 + 3 * c ^ 2)) (C2Form r r 5 7) :=
    C2Form_isometric_diag hT1 hT2
  have hswap : Isometric (C2Form r r 5 7) (C2Form r r 7 5) := C2Form_swap_isometric r 5 7
  have hT'1 : Isometric (Cform r 7) (Cform r (-1)) :=
    Cform_isometric_of_congr_mod_eight hr (by decide) (by decide) (by norm_num)
  have hT'2 : Isometric (Cform r 5) (Cform r (-3)) :=
    Cform_isometric_of_congr_mod_eight hr (by decide) (by decide) (by norm_num)
  have hT' : Isometric (C2Form r r 7 5) (C2Form r r (-1) (-3)) :=
    C2Form_isometric_diag hT'1 hT'2
  exact (hF0.symm.trans hT).trans (hswap.trans hT')

/-- `C_r(1) ⊕ C_r(7) ≅ - (C_r(1) ⊕ C_r(7))` for `r ≥ 3`. -/
theorem C2Form_reality_1_7 {r : ℕ} (hr : 3 ≤ r) :
    Isometric (C2Form r r 1 7) (C2Form r r (-1) (-7)) := by
  have hswap : Isometric (C2Form r r 1 7) (C2Form r r 7 1) := C2Form_swap_isometric r 1 7
  have h1 : Isometric (Cform r 7) (Cform r (-1)) :=
    Cform_isometric_of_congr_mod_eight hr (by decide) (by decide) (by norm_num)
  have h2 : Isometric (Cform r 1) (Cform r (-7)) :=
    Cform_isometric_of_congr_mod_eight hr (by decide) (by decide) (by norm_num)
  exact hswap.trans (C2Form_isometric_diag h1 h2)

/-- `C_r(3) ⊕ C_r(5) ≅ - (C_r(3) ⊕ C_r(5))` for `r ≥ 3`. -/
theorem C2Form_reality_3_5 {r : ℕ} (hr : 3 ≤ r) :
    Isometric (C2Form r r 3 5) (C2Form r r (-3) (-5)) := by
  have hswap : Isometric (C2Form r r 3 5) (C2Form r r 5 3) := C2Form_swap_isometric r 3 5
  have h1 : Isometric (Cform r 5) (Cform r (-3)) :=
    Cform_isometric_of_congr_mod_eight hr (by decide) (by decide) (by norm_num)
  have h2 : Isometric (Cform r 3) (Cform r (-5)) :=
    Cform_isometric_of_congr_mod_eight hr (by decide) (by decide) (by norm_num)
  exact hswap.trans (C2Form_isometric_diag h1 h2)

/-- `C_r(5) ⊕ C_r(7) ≅ - (C_r(5) ⊕ C_r(7))` for `r ≥ 3`. -/
theorem C2Form_reality_5_7 {r : ℕ} (hr : 3 ≤ r) :
    Isometric (C2Form r r 5 7) (C2Form r r (-5) (-7)) := by
  obtain ⟨c, hc⟩ := exists_mul_add_dvd (r := r) (a := 5) (b := 7) (by decide)
  have hc_odd : Odd c := by
    apply odd_of_two_dvd_add_mul (by decide : Odd (5 : ℤ)) (by decide : Odd (7 : ℤ))
    have h2r : (2 : ℤ) ∣ ((2 ^ r : ℕ) : ℤ) := by
      have hcast : ((2 ^ r : ℕ) : ℤ) = (2 : ℤ) ^ r := by push_cast; ring
      rw [hcast]; exact pow_dvd_pow 2 (by omega : 1 ≤ r)
    exact dvd_trans h2r hc
  have hc2 : (8 : ℤ) ∣ c ^ 2 - 1 := odd_sq_mod_eight hc_odd
  obtain ⟨e0, he0⟩ := overlap_F0_isometry (by omega : 1 ≤ r) (by decide : Odd (5 : ℤ)) (by decide : Odd (7 : ℤ)) hc
  have hF0 : Isometric (C2Form r r (5 + 4 * 7) (4 * 5 + 7 * c ^ 2)) (C2Form r r 5 7) := ⟨e0, he0⟩
  have hT1 : Isometric (Cform r 33) (Cform r 1) :=
    Cform_isometric_of_congr_mod_eight hr (by decide) (by decide) (by norm_num)
  have hT2 : Isometric (Cform r (20 + 7 * c ^ 2)) (Cform r 3) := by
    apply Cform_isometric_of_congr_mod_eight hr (odd_twenty_add_seven_mul_sq hc_odd) (by decide)
    have hdiff : 20 + 7 * c ^ 2 - 3 = 7 * (c ^ 2 - 1) + 24 := by ring
    rw [hdiff]
    exact dvd_add (dvd_mul_of_dvd_right hc2 7) (by norm_num)
  have hT : Isometric (C2Form r r (5 + 4 * 7) (4 * 5 + 7 * c ^ 2)) (C2Form r r 1 3) :=
    C2Form_isometric_diag hT1 hT2
  have hswap : Isometric (C2Form r r 1 3) (C2Form r r 3 1) := C2Form_swap_isometric r 1 3
  have hT'1 : Isometric (Cform r 3) (Cform r (-5)) :=
    Cform_isometric_of_congr_mod_eight hr (by decide) (by decide) (by norm_num)
  have hT'2 : Isometric (Cform r 1) (Cform r (-7)) :=
    Cform_isometric_of_congr_mod_eight hr (by decide) (by decide) (by norm_num)
  have hT' : Isometric (C2Form r r 3 1) (C2Form r r (-5) (-7)) :=
    C2Form_isometric_diag hT'1 hT'2
  exact (hF0.symm.trans hT).trans (hswap.trans hT')


/-! ### Theorem 3.11: sufficiency for the five patterns -/

lemma Isometric.orthSum {A A' B B' : Type*} [AddCommGroup A] [AddCommGroup A']
    [AddCommGroup B] [AddCommGroup B'] {qA : A → QZ} {qA' : A' → QZ}
    {qB : B → QZ} {qB' : B' → QZ}
    (hA : Isometric qA qA') (hB : Isometric qB qB') :
    Isometric (qA ⊕ᵩ qB) (qA' ⊕ᵩ qB') := by
  obtain ⟨e, he⟩ := hA
  obtain ⟨f, hf⟩ := hB
  refine ⟨AddEquiv.prodCongr e f, fun p => ?_⟩
  show qA' (e p.1) + qB' (f p.2) = qA p.1 + qB p.2
  rw [he, hf]

/-- Pointwise negation of `C2Form a b` is `C2Form (-a) (-b)`. -/
lemma C2Form_neg_eq (r : ℕ) (a b : ℤ) :
    (fun p : ZMod (2 ^ r) × ZMod (2 ^ r) => - C2Form r r a b p)
      = C2Form r r (-a) (-b) := by
  funext p
  unfold C2Form
  rw [Cform_neg, Cform_neg]
  abel

/-- If `B ≅ -B`, then `B ⊕ B` admits an anti-involution. -/
theorem admitsAntiInvolution_pair_of_reality {r : ℕ} {a b : ℤ}
    (h : Isometric (C2Form r r a b) (C2Form r r (-a) (-b))) :
    AdmitsAntiInvolution (C2Form r r a b ⊕ᵩ C2Form r r a b) := by
  have hneg : (fun p : ZMod (2 ^ r) × ZMod (2 ^ r) => - C2Form r r a b p)
      = C2Form r r (-a) (-b) := C2Form_neg_eq r a b
  have h' : Isometric (C2Form r r a b) (fun p => - C2Form r r a b p) := by
    rw [hneg]; exact h
  obtain ⟨e, he⟩ := h'
  have hanti : ∀ x, C2Form r r a b (e x) = - C2Form r r a b x := by
    intro x
    have hx := he x
    change - C2Form r r a b (e x) = C2Form r r a b x at hx
    have := congrArg Neg.neg hx
    simpa using this
  exact admitsAntiInvolution_orthSum_of_antiIsometry (C2Form r r a b) (C2Form r r a b) e hanti

/-- Reindexing equivalence `((ℤ/2^r)^2 × (ℤ/2^r)^2) ≃+ (Fin 4 → ℤ/2^r)`. -/
noncomputable def fin4ProdEquiv (N : ℕ) :
    ((ZMod N × ZMod N) × (ZMod N × ZMod N)) ≃+ (Fin 4 → ZMod N) where
  toFun p := ![p.1.1, p.1.2, p.2.1, p.2.2]
  invFun x := ((x 0, x 1), (x 2, x 3))
  left_inv p := by ext <;> simp
  right_inv x := by
    funext i
    fin_cases i <;> simp
  map_add' p q := by
    funext i
    fin_cases i <;> simp

lemma C4Form_comp_fin4ProdEquiv (r : ℕ) (a b c d : ℤ)
    (p : (ZMod (2 ^ r) × ZMod (2 ^ r)) × (ZMod (2 ^ r) × ZMod (2 ^ r))) :
    C4Form r ![a, b, c, d] (fin4ProdEquiv (2 ^ r) p)
      = C2Form r r a b p.1 + C2Form r r c d p.2 := by
  unfold C4Form C2Form
  rw [Fin.sum_univ_four]
  simp [fin4ProdEquiv]
  abel

/-- Coordinate permutation on `Fin 4 → ZMod N`. -/
noncomputable def permFin4 (σ : Equiv.Perm (Fin 4)) (N : ℕ) :
    (Fin 4 → ZMod N) ≃+ (Fin 4 → ZMod N) where
  toFun x i := x (σ.symm i)
  invFun x i := x (σ i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  map_add' x y := by funext i; simp

lemma C4Form_perm_apply (r : ℕ) (t : Fin 4 → ℤ) (σ : Equiv.Perm (Fin 4))
    (x : Fin 4 → ZMod (2 ^ r)) :
    C4Form r t (permFin4 σ (2 ^ r) x) = C4Form r (fun i => t (σ i)) x := by
  unfold C4Form
  have h := Equiv.sum_comp σ.symm (fun j => Cform r (t (σ j)) (x j))
  simpa [permFin4] using h

lemma C4Form_perm_isometric (r : ℕ) (t : Fin 4 → ℤ) (σ : Equiv.Perm (Fin 4)) :
    Isometric (C4Form r (fun i => t (σ i))) (C4Form r t) :=
  ⟨permFin4 σ (2 ^ r), fun x => C4Form_perm_apply r t σ x⟩

/-- Transfer an anti-involution from a product of two `C2` forms to the
corresponding four-block form. -/
theorem admitsAntiInvolution_C4Form_of_prod {r : ℕ} {a b c d : ℤ}
    (h : AdmitsAntiInvolution (C2Form r r a b ⊕ᵩ C2Form r r c d)) :
    AdmitsAntiInvolution (C4Form r ![a, b, c, d]) := by
  apply AdmitsAntiInvolution.of_isometric
    (qA := C2Form r r a b ⊕ᵩ C2Form r r c d) (qB := C4Form r ![a, b, c, d])
  · refine ⟨fin4ProdEquiv (2 ^ r), fun p => ?_⟩
    exact C4Form_comp_fin4ProdEquiv r a b c d p
  · exact h

/-- Pattern `(1,1,3,3)`. -/
theorem C4Form_anti_1133 {r : ℕ} (hr : 3 ≤ r) :
    AdmitsAntiInvolution (C4Form r ![1, 1, 3, 3]) := by
  have hbase : AdmitsAntiInvolution (C4Form r ![1, 3, 1, 3]) := by
    apply admitsAntiInvolution_C4Form_of_prod
    exact admitsAntiInvolution_pair_of_reality (C2Form_reality_1_3 hr)
  have hperm : Isometric (C4Form r ![1, 1, 3, 3]) (C4Form r ![1, 3, 1, 3]) := by
    have h := C4Form_perm_isometric r ![1, 3, 1, 3] (Equiv.swap (1 : Fin 4) (2 : Fin 4))
    have hfun : (fun i : Fin 4 => (![1, 3, 1, 3] : Fin 4 → ℤ) ((Equiv.swap (1 : Fin 4) (2 : Fin 4)) i))
        = ![1, 1, 3, 3] := by
      funext i
      fin_cases i <;> decide
    rw [hfun] at h
    exact h
  exact AdmitsAntiInvolution.of_isometric hperm.symm hbase

/-- Pattern `(1,1,7,7)`. -/
theorem C4Form_anti_1177 {r : ℕ} (hr : 3 ≤ r) :
    AdmitsAntiInvolution (C4Form r ![1, 1, 7, 7]) := by
  have hbase : AdmitsAntiInvolution (C4Form r ![1, 7, 1, 7]) := by
    apply admitsAntiInvolution_C4Form_of_prod
    exact admitsAntiInvolution_pair_of_reality (C2Form_reality_1_7 hr)
  have hperm : Isometric (C4Form r ![1, 1, 7, 7]) (C4Form r ![1, 7, 1, 7]) := by
    have h := C4Form_perm_isometric r ![1, 7, 1, 7] (Equiv.swap (1 : Fin 4) (2 : Fin 4))
    have hfun : (fun i : Fin 4 => (![1, 7, 1, 7] : Fin 4 → ℤ) ((Equiv.swap (1 : Fin 4) (2 : Fin 4)) i))
        = ![1, 1, 7, 7] := by
      funext i
      fin_cases i <;> decide
    rw [hfun] at h
    exact h
  exact AdmitsAntiInvolution.of_isometric hperm.symm hbase

/-- Pattern `(3,3,5,5)`. -/
theorem C4Form_anti_3355 {r : ℕ} (hr : 3 ≤ r) :
    AdmitsAntiInvolution (C4Form r ![3, 3, 5, 5]) := by
  have hbase : AdmitsAntiInvolution (C4Form r ![3, 5, 3, 5]) := by
    apply admitsAntiInvolution_C4Form_of_prod
    exact admitsAntiInvolution_pair_of_reality (C2Form_reality_3_5 hr)
  have hperm : Isometric (C4Form r ![3, 3, 5, 5]) (C4Form r ![3, 5, 3, 5]) := by
    have h := C4Form_perm_isometric r ![3, 5, 3, 5] (Equiv.swap (1 : Fin 4) (2 : Fin 4))
    have hfun : (fun i : Fin 4 => (![3, 5, 3, 5] : Fin 4 → ℤ) ((Equiv.swap (1 : Fin 4) (2 : Fin 4)) i))
        = ![3, 3, 5, 5] := by
      funext i
      fin_cases i <;> decide
    rw [hfun] at h
    exact h
  exact AdmitsAntiInvolution.of_isometric hperm.symm hbase

/-- Pattern `(5,5,7,7)`. -/
theorem C4Form_anti_5577 {r : ℕ} (hr : 3 ≤ r) :
    AdmitsAntiInvolution (C4Form r ![5, 5, 7, 7]) := by
  have hbase : AdmitsAntiInvolution (C4Form r ![5, 7, 5, 7]) := by
    apply admitsAntiInvolution_C4Form_of_prod
    exact admitsAntiInvolution_pair_of_reality (C2Form_reality_5_7 hr)
  have hperm : Isometric (C4Form r ![5, 5, 7, 7]) (C4Form r ![5, 7, 5, 7]) := by
    have h := C4Form_perm_isometric r ![5, 7, 5, 7] (Equiv.swap (1 : Fin 4) (2 : Fin 4))
    have hfun : (fun i : Fin 4 => (![5, 7, 5, 7] : Fin 4 → ℤ) ((Equiv.swap (1 : Fin 4) (2 : Fin 4)) i))
        = ![5, 5, 7, 7] := by
      funext i
      fin_cases i <;> decide
    rw [hfun] at h
    exact h
  exact AdmitsAntiInvolution.of_isometric hperm.symm hbase

/-- `C_r(5) ⊕ C_r(7) ≅ - (C_r(1) ⊕ C_r(3))` for `r ≥ 3`. -/
theorem C2Form_5_7_isometric_neg_1_3 {r : ℕ} (hr : 3 ≤ r) :
    Isometric (C2Form r r 5 7) (C2Form r r (-1) (-3)) := by
  have hswap : Isometric (C2Form r r 5 7) (C2Form r r 7 5) := C2Form_swap_isometric r 5 7
  have h1 : Isometric (Cform r 7) (Cform r (-1)) :=
    Cform_isometric_of_congr_mod_eight hr (by decide) (by decide) (by norm_num)
  have h2 : Isometric (Cform r 5) (Cform r (-3)) :=
    Cform_isometric_of_congr_mod_eight hr (by decide) (by decide) (by norm_num)
  exact hswap.trans (C2Form_isometric_diag h1 h2)

/-- Pattern `(1,3,5,7)`. -/
theorem C4Form_anti_1357 {r : ℕ} (hr : 3 ≤ r) :
    AdmitsAntiInvolution (C4Form r ![1, 3, 5, 7]) := by
  have hprod : Isometric
      (C2Form r r 1 3 ⊕ᵩ C2Form r r 5 7)
      (C2Form r r 1 3 ⊕ᵩ C2Form r r (-1) (-3)) :=
    Isometric.orthSum (Isometric.refl (C2Form r r 1 3)) (C2Form_5_7_isometric_neg_1_3 hr)
  have hneg : (C2Form r r 1 3 ⊕ᵩ C2Form r r (-1) (-3))
      = (C2Form r r 1 3 ⊕ᵩ fun p => - C2Form r r 1 3 p) := by
    rw [C2Form_neg_eq]
  -- transfer the swap anti-involution of B ⊕ (-B)
  have hbase : AdmitsAntiInvolution (C2Form r r 1 3 ⊕ᵩ fun p => - C2Form r r 1 3 p) :=
    admitsAntiInvolution_orthSum_neg (C2Form r r 1 3)
  have hbase' : AdmitsAntiInvolution (C2Form r r 1 3 ⊕ᵩ C2Form r r (-1) (-3)) := by
    rw [hneg]; exact hbase
  have hprodanti : AdmitsAntiInvolution (C2Form r r 1 3 ⊕ᵩ C2Form r r 5 7) :=
    AdmitsAntiInvolution.of_isometric hprod.symm hbase'
  exact admitsAntiInvolution_C4Form_of_prod hprodanti


/-- Pointwise isometry of four-block homogeneous cyclic forms with labels congruent
modulo `8`. -/
lemma C4Form_isometric_of_pointwise {r : ℕ} (hr : 3 ≤ r) {t u : Fin 4 → ℤ}
    (ht : ∀ i, Odd (t i)) (hu : ∀ i, Odd (u i))
    (h : ∀ i, (8 : ℤ) ∣ t i - u i) :
    Isometric (C4Form r t) (C4Form r u) := by
  choose v hvodd hv using fun i =>
    Cform_isometry_of_congr_mod_eight (r := r) hr (ht i) (hu i) (h i)
  let e : (Fin 4 → ZMod (2 ^ r)) ≃+ (Fin 4 → ZMod (2 ^ r)) :=
    AddEquiv.piCongrRight (fun i => mulAddEquivOfOdd r (hvodd i))
  refine ⟨e, fun x => ?_⟩
  unfold C4Form
  apply Finset.sum_congr rfl
  intro i _
  change Cform r (u i) ((v i : ZMod (2 ^ r)) * x i) = Cform r (t i) (x i)
  exact hv i (x i)

/-- The five homogeneous four-block cyclic patterns of Theorem 3.11. -/
def PatternList : List (Fin 4 → ℤ) :=
  [![1, 1, 3, 3], ![1, 1, 7, 7], ![1, 3, 5, 7], ![3, 3, 5, 5], ![5, 5, 7, 7]]

/-- A four-tuple of odd labels whose residue multiset modulo `8` is one of the five
patterns of Theorem 3.11. -/
def GoodPattern (t : Fin 4 → ℤ) : Prop :=
  (∀ i, Odd (t i)) ∧
    ∃ p ∈ PatternList, ∃ σ : Equiv.Perm (Fin 4), ∀ i, (8 : ℤ) ∣ t i - p (σ i)

/-- **Theorem 3.11, sufficiency**: each of the five residue patterns has an anti-involution. -/
theorem theorem_3_11_sufficiency {r : ℕ} (hr : 3 ≤ r) {t : Fin 4 → ℤ}
    (hgood : GoodPattern t) : AdmitsAntiInvolution (C4Form r t) := by
  rcases hgood with ⟨htodd, p, hp, σ, hσ⟩
  have hpodd : ∀ i, Odd (p i) := by
    simp only [PatternList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      (intro i; fin_cases i <;> norm_num)
  have hantiP : AdmitsAntiInvolution (C4Form r p) := by
    simp only [PatternList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact C4Form_anti_1133 hr
    · exact C4Form_anti_1177 hr
    · exact C4Form_anti_1357 hr
    · exact C4Form_anti_3355 hr
    · exact C4Form_anti_5577 hr
  have hiso1 : Isometric (C4Form r t) (C4Form r (fun i => p (σ i))) :=
    C4Form_isometric_of_pointwise hr htodd (fun i => hpodd (σ i)) hσ
  have hiso2 : Isometric (C4Form r (fun i => p (σ i))) (C4Form r p) :=
    C4Form_perm_isometric r p σ
  have hiso : Isometric (C4Form r t) (C4Form r p) := hiso1.trans hiso2
  exact AdmitsAntiInvolution.of_isometric hiso.symm hantiP



/-! ## Theorem 3.5 (sufficiency) and formal statements of Theorems 3.5–3.11 -/

/-- **Theorem 3.5, sufficiency direction**: if `B` is an orthogonal sum of `E_1`/`F_1`
blocks and `a+b ≡ 0 (mod 8)`, then `B ⊕ C_R(a) ⊕ C_R(b)` admits an anti-involution
(for `R ≥ 3`). -/
theorem theorem_3_5_sufficiency {B : Type*} [AddCommGroup B] [Fintype B]
    (qB : B → QZ) (hqB : ∀ x, qB x = - qB x)
    {R : ℕ} (hR : 3 ≤ R) {a b : ℤ} (ha : Odd a) (hb : Odd b)
    (h8 : (8 : ℤ) ∣ a + b) :
    AdmitsAntiInvolution (orthSum qB (C2Form R R a b)) := by
  exact admitsAntiInvolution_orthSum (admitsAntiInvolution_of_self_neg hqB)
    (cyclic_pair_admits_of_mod8 hR ha hb h8)

/-- The same statement for the concrete model `EFsum n m` of a sum of `E_1`/`F_1`
blocks of arbitrary rank. -/
theorem EFsum_theorem_3_5_sufficiency (n m : ℕ) {R : ℕ} (hR : 3 ≤ R)
    {a b : ℤ} (ha : Odd a) (hb : Odd b) (h8 : (8 : ℤ) ∣ a + b) :
    AdmitsAntiInvolution (orthSum (EFsum n m) (C2Form R R a b)) :=
  theorem_3_5_sufficiency (EFsum n m) (EFsum_self_neg n m) hR ha hb h8

/-- `B` is an orthogonal sum of `E_1` and `F_1` blocks (up to isometry). -/
def IsE1F1Sum {B : Type*} [AddCommGroup B] [Fintype B] (qB : B → QZ) : Prop :=
  ∃ (n m : ℕ)
    (e : B ≃+ ((Fin n → ZMod 2 × ZMod 2) × (Fin m → ZMod 2 × ZMod 2))),
    ∀ x, qB x = EFsum n m (e x)

lemma IsE1F1Sum.self_neg {B : Type*} [AddCommGroup B] [Fintype B] {qB : B → QZ}
    (h : IsE1F1Sum qB) : ∀ x, qB x = - qB x := by
  obtain ⟨n, m, e, he⟩ := h
  intro x
  conv_lhs => rw [he x]
  conv_rhs => rw [he x]
  exact EFsum_self_neg n m (e x)

/-- Theorem 3.5, sufficiency direction, for abstract `E_1/F_1` sums. -/
theorem theorem_3_5_sufficiency_of_isE1F1Sum {B : Type*} [AddCommGroup B] [Fintype B]
    {qB : B → QZ} (hB : IsE1F1Sum qB) {R : ℕ} (hR : 3 ≤ R) {a b : ℤ}
    (ha : Odd a) (hb : Odd b) (h8 : (8 : ℤ) ∣ a + b) :
    AdmitsAntiInvolution (orthSum qB (C2Form R R a b)) :=
  theorem_3_5_sufficiency qB hB.self_neg hR ha hb h8

/-- `(B,q)` is real: isometric to `(B,-q)`. -/
def RealForm {B : Type*} [AddCommGroup B] (qB : B → QZ) : Prop :=
  ∃ e : B ≃+ B, ∀ x, qB (e x) = - qB x

/-- The group `B` has exponent dividing `2`. -/
def ExponentTwo (B : Type*) [AddCommGroup B] : Prop :=
  ∀ x : B, (2 : ℕ) • x = 0

/-- `B` has a `C_1` block orthogonal summand (equivalently, a decomposition
`B ≅ C_1(t) ⊕ B'` with `B'` a finite exponent-`2` group). -/
def HasC1Block {B : Type*} [AddCommGroup B] [Fintype B] (qB : B → QZ) : Prop :=
  ∃ (n : ℕ) (q' : (Fin n → ZMod 2) → QZ) (t : ℤ)
    (e : B ≃+ (ZMod 2 × (Fin n → ZMod 2))),
    Odd t ∧ ∀ x, qB x = Cform 1 t (e x).1 + q' (e x).2

/-- Full statement of Theorem 3.5. -/
def Theorem_3_5_statement : Prop :=
  ∀ (B : Type) [AddCommGroup B] [Fintype B] (qB : B → QZ),
    IsE1F1Sum qB → ∀ {R : ℕ} {a b : ℤ}, 3 ≤ R → Odd a → Odd b →
      (AdmitsAntiInvolution (orthSum qB (C2Form R R a b)) ↔ (8 : ℤ) ∣ a + b)

/-- Full statement of Theorem 3.6 (with the hypothesis "`B` real" restored,
as in the source report; the printed paper omits it). -/
def Theorem_3_6_statement : Prop :=
  ∀ (B : Type) [AddCommGroup B] [Fintype B] (qB : B → QZ),
    RealForm qB → ExponentTwo B → ∀ {a b : ℤ}, Odd a → Odd b →
      (8 : ℤ) ∣ a + b - 4 →
      (AdmitsAntiInvolution (orthSum qB (C2Form 3 3 a b)) ↔ HasC1Block qB)

/-- Statement of Theorem 3.7. -/
def Theorem_3_7_statement : Prop :=
  ∀ (B : Type) [AddCommGroup B] [Fintype B] (qB : B → QZ),
    RealForm qB → ExponentTwo B → ∀ {R : ℕ} {a b : ℤ}, 4 ≤ R → Odd a → Odd b →
      (8 : ℤ) ∣ a + b - 4 →
      ¬ AdmitsAntiInvolution (orthSum qB (C2Form R R a b))

/-- Statement of Corollary 3.8 (again with "`B` real" restored). -/
def Corollary_3_8_statement : Prop :=
  ∀ (B : Type) [AddCommGroup B] [Fintype B] (qB : B → QZ),
    RealForm qB → ExponentTwo B → ∀ {R : ℕ} {a b : ℤ}, 3 ≤ R → Odd a → Odd b →
      (AdmitsAntiInvolution (orthSum qB (C2Form R R a b)) ↔
        ((8 : ℤ) ∣ a + b ∨ (R = 3 ∧ (8 : ℤ) ∣ a + b - 4 ∧ HasC1Block qB)))

/-- Existential form of the `(F_0)` overlap family of Theorem 3.9. -/
theorem overlap_F0_isometry_exists {r : ℕ} (hr : 1 ≤ r) {a b : ℤ}
    (ha : Odd a) (hb : Odd b) :
    ∃ c : ℤ, ∃ e : (ZMod (2 ^ r) × ZMod (2 ^ r)) ≃+ (ZMod (2 ^ r) × ZMod (2 ^ r)),
      ∀ p, Cform r a (e p).1 + Cform r b (e p).2
        = Cform r (a + 4 * b) p.1 + Cform r (4 * a + b * c ^ 2) p.2 := by
  obtain ⟨c, hc⟩ := exists_mul_add_dvd (r := r) (a := a) (b := b) hb
  exact ⟨c, overlap_F0_isometry hr ha hb hc⟩

/-- Existential form of the `(F_d)` overlap family of Theorem 3.9. -/
theorem overlap_Fd_isometry_exists {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d)
    {a b : ℤ} (ha : Odd a) (hb : Odd b) :
    ∃ c : ℤ, ∃ e : (ZMod (2 ^ r) × ZMod (2 ^ (r + d))) ≃+
        (ZMod (2 ^ r) × ZMod (2 ^ (r + d))),
      ∀ p, Cform r a (e p).1 + Cform (r + d) b (e p).2
        = Cform r (a + 2 ^ d * b) p.1 + Cform (r + d) (2 ^ d * a + b * c ^ 2) p.2 := by
  obtain ⟨c, hc⟩ := exists_mul_add_dvd (r := r) (a := a) (b := b) hb
  exact ⟨c, overlap_Fd_isometry hr hd ha hb hc⟩

/-- The finite mod-`8` classification underlying the necessity direction of
Theorem 3.11 (recorded here as a proposition; verified as a computational
certificate but not proved in Lean). -/
def Weak8Classification : Prop :=
  ∀ T : Fin 4 → ZMod 8,
    (∀ i, T i = 1 ∨ T i = 3 ∨ T i = 5 ∨ T i = 7) →
    (∃ M : Matrix (Fin 4) (Fin 4) (ZMod 8),
      M * M = 1 ∧ M.transpose * Matrix.diagonal T * M = - Matrix.diagonal T) →
    ∃ p ∈ PatternList, ∃ σ : Equiv.Perm (Fin 4),
      ∀ i, T i = ((p (σ i) : ℤ) : ZMod 8)

/-- Full statement of Theorem 3.11. -/
def Theorem_3_11_statement : Prop :=
  ∀ {r : ℕ}, 3 ≤ r → ∀ t : Fin 4 → ℤ,
    (AdmitsAntiInvolution (C4Form r t) ↔ GoodPattern t)

end Blocks

end Paper2D

#print axioms Paper2D.overlap_F0_isometry
#print axioms Paper2D.overlap_Fd_isometry
#print axioms Paper2D.cyclic_pair_admits_of_mod8
#print axioms Paper2D.theorem_3_5_sufficiency
#print axioms Paper2D.C4Form_anti_1133
#print axioms Paper2D.C4Form_anti_1357
#print axioms Paper2D.theorem_3_11_sufficiency
#print axioms Paper2D.C4Form_anti_1177
#print axioms Paper2D.C4Form_anti_3355
#print axioms Paper2D.C4Form_anti_5577
#print axioms Paper2D.EFsum_theorem_3_5_sufficiency
#print axioms Paper2D.theorem_3_5_sufficiency_of_isE1F1Sum
