/-
  Paper A (§4) boundary clause: explicit determinant boundary bits and the
  boundary clause of Theorem sigspec / Lemma bdsign.

  Self-contained (Mathlib only).  Part 1 is a verbatim copy of the needed
  definitions and lemmas from results/lean/PaperA_Section45Ext.lean and
  results/lean/PaperA_BoundaryBits.lean.  The new material starts at
  "NEW MATERIAL".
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



inductive Block2 where
  | C (r : ℕ) (t : ℤ)
  | E (r : ℕ)
  | F (r : ℕ)
  deriving Repr, DecidableEq

/-- An odd-prime cyclic block `O(p,k,u)` on `Z/p^k`. -/
structure OddBlock where
  p : ℕ
  k : ℕ
  u : ℤ
  deriving Repr, DecidableEq

/-- A finite metric group presented as an orthogonal sum of blocks. -/
structure BlockData where
  b2 : List Block2
  bo : List OddBlock
  deriving Repr, DecidableEq

def Block2.Valid : Block2 → Prop
  | .C r t => 0 < r ∧ t % 2 = 1
  | .E r => 0 < r
  | .F r => 0 < r

/-- Admissibility of an odd block: `p` is an odd prime, `k > 0`, `p ∤ u`. -/
def OddBlock.Valid (b : OddBlock) : Prop :=
  b.p.Prime ∧ b.p % 2 = 1 ∧ 0 < b.k ∧ ¬ (b.p : ℤ) ∣ b.u

def BlockData.Valid (D : BlockData) : Prop :=
  (∀ b ∈ D.b2, b.Valid) ∧ (∀ b ∈ D.bo, b.Valid)

/-! ## Cardinalities and lengths -/

def Block2.card : Block2 → ℕ
  | .C r _ => 2 ^ r
  | .E r => 2 ^ (2 * r)
  | .F r => 2 ^ (2 * r)

def OddBlock.card (b : OddBlock) : ℕ := b.p ^ b.k

def Block2.len : Block2 → ℕ
  | .C _ _ => 1
  | .E _ => 2
  | .F _ => 2

def ell2 (D : BlockData) : ℕ := (D.b2.map Block2.len).sum

/-- `ℓ_p(A)` for an odd prime `p`: number of `O(p,k,u)` blocks. -/
def ellOdd (D : BlockData) (p : ℕ) : ℕ :=
  D.bo.countP (fun b => decide (b.p = p))

/-- `ℓ(A) = max(ℓ_2(A), sup_p ℓ_p(A))`. -/
def ell (D : BlockData) : ℕ :=
  D.bo.foldr (fun b acc => max (ellOdd D b.p) acc) (ell2 D)

/-! ## The character `χ_p` and block phases -/

/-- The Legendre symbol `χ_p(a)`, extended by `0` when `p` is not prime. -/
noncomputable def chi (p : ℕ) (a : ℤ) : ℤ :=
  if h : p.Prime then @legendreSym p ⟨h⟩ a else 0

lemma chi_of_prime {p : ℕ} (hp : p.Prime) (a : ℤ) :
    chi p a = @legendreSym p ⟨hp⟩ a := by
  unfold chi
  rw [dif_pos hp]

lemma chi_mul {p : ℕ} (hp : p.Prime) (a b : ℤ) :
    chi p (a * b) = chi p a * chi p b := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [chi_of_prime hp, chi_of_prime hp, chi_of_prime hp]
  exact legendreSym.mul p a b

lemma chi_one {p : ℕ} (hp : p.Prime) : chi p 1 = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [chi_of_prime hp]
  exact legendreSym.at_one p

lemma chi_sq_one {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    chi p a ^ 2 = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [chi_of_prime hp]
  exact legendreSym.sq_one (p := p) ha

lemma chi_pow {p : ℕ} (hp : p.Prime) (a : ℤ) (n : ℕ) :
    chi p (a ^ n) = (chi p a) ^ n := by
  induction n with
  | zero => simp [chi_one hp]
  | succ n ih =>
      rw [pow_succ, pow_succ, chi_mul hp, ih]

/-- The sign `ε(t) ∈ {0,1}` of Paper A §2, encoded in `ZMod 8`. -/
def epsT (t : ℤ) : ZMod 8 :=
  if (t : ZMod 8) = 1 ∨ (t : ZMod 8) = 7 then 0 else 1

noncomputable def Block2.phase : Block2 → ZMod 8
  | .C r t => (t : ZMod 8) + 4 * (r : ZMod 8) * epsT t
  | .E _ => 0
  | .F r => 4 * (r : ZMod 8)

noncomputable def OddBlock.phase (b : OddBlock) : ZMod 8 :=
  if b.k % 2 = 0 then 0
  else if b.p % 4 = 3 then 2 * (chi b.p b.u : ZMod 8)
  else if chi b.p b.u = 1 then 0 else 4

/-- The phase `c(A,q) ∈ Z/8` read off from the block values of §2. -/
noncomputable def cd (D : BlockData) : ZMod 8 :=
  (D.b2.map Block2.phase).sum + (D.bo.map OddBlock.phase).sum

/-! ## The explicit boundary conditions -/

def cardOdd (D : BlockData) : ℕ :=
  (D.bo.map OddBlock.card).prod

/-- `|A_{p'}|` for an odd prime `p` (all 2-primary and odd blocks of prime ≠ p). -/
def cardNotP (D : BlockData) (p : ℕ) : ℕ :=
  (D.b2.map Block2.card).prod *
    (D.bo.map (fun b => if b.p = p then 1 else b.p ^ b.k)).prod

/-- The product `∏_{O(p,k,u) at p} 2u`. -/
def prodU (D : BlockData) (p : ℕ) : ℤ :=
  (D.bo.map (fun b => if b.p = p then 2 * b.u else 1)).prod

def countC1 (D : BlockData) : ℕ :=
  D.b2.countP (fun b => match b with
    | .C r _ => decide (r = 1)
    | _ => false)

def countE (D : BlockData) : ℕ :=
  D.b2.countP (fun b => match b with
    | .E _ => true
    | _ => false)

def countF (D : BlockData) : ℕ :=
  D.b2.countP (fun b => match b with
    | .F _ => true
    | _ => false)

/-- The `C_r(t)` product over `r ≥ 2` in `U_2(A)`. -/
def prodCt (D : BlockData) : ZMod 8 :=
  (D.b2.map (fun b => match b with
    | .C r t => if 2 ≤ r then (t : ZMod 8) else 1
    | _ => 1)).prod

/-- `U_2(A) = ∏_{C_r(t), r≥2} t · (-1)^{#E} · 3^{#F} (mod 8)`. -/
def U2 (D : BlockData) : ZMod 8 :=
  prodCt D * (-1 : ZMod 8) ^ countE D * (3 : ZMod 8) ^ countF D

/-- The 2-adic determinant condition of §4. -/
def eps2Cond (D : BlockData) : Bool :=
  if ell2 D = ell D ∧ countC1 D = 0 then
    decide ((cardOdd D : ZMod 8) = U2 D ∨ (cardOdd D : ZMod 8) = -U2 D)
  else true

/-- The contribution of one odd block to the odd-prime determinant conditions. -/
noncomputable def oddCondAt (s : ℤ) (D : BlockData) (b : OddBlock) : Bool :=
  if ellOdd D b.p = ell D then
    decide (chi b.p (cardNotP D b.p : ℤ) = chi b.p (s * prodU D b.p))
  else true

/-- The odd-prime determinant conditions for signature sign `σ = s`. -/
noncomputable def epsOddCond (s : ℤ) (D : BlockData) : Bool :=
  D.bo.all (oddCondAt s D)

/-- The boundary bit `ε^σ_ℓ(A)` for `σ = s ∈ {1,-1}`. -/
noncomputable def eps (s : ℤ) (D : BlockData) : Bool :=
  eps2Cond D && epsOddCond s D


end PaperA
/-! ## NEW MATERIAL: the block-sum form and the explicit boundary clause -/

namespace PaperA

/-! ### The finite abelian group and quadratic form attached to block data -/

/-- The underlying group of a 2-adic block: `C_r(t)` on `ℤ/2^r`, `E_r` and `F_r` on
`(ℤ/2^r)^2`. -/
def Block2.group : Block2 → Type
  | .C r _ => ZMod (2 ^ r)
  | .E r => ZMod (2 ^ r) × ZMod (2 ^ r)
  | .F r => ZMod (2 ^ r) × ZMod (2 ^ r)

instance : (b : Block2) → AddCommGroup b.group
  | .C r _ => inferInstanceAs (AddCommGroup (ZMod (2 ^ r)))
  | .E r => inferInstanceAs (AddCommGroup (ZMod (2 ^ r) × ZMod (2 ^ r)))
  | .F r => inferInstanceAs (AddCommGroup (ZMod (2 ^ r) × ZMod (2 ^ r)))

instance : (b : Block2) → Fintype b.group
  | .C r _ => inferInstanceAs (Fintype (ZMod (2 ^ r)))
  | .E r => inferInstanceAs (Fintype (ZMod (2 ^ r) × ZMod (2 ^ r)))
  | .F r => inferInstanceAs (Fintype (ZMod (2 ^ r) × ZMod (2 ^ r)))

/-- The quadratic form of a 2-adic block (Paper A §2): `C_r(t)` is `t x²/2^(r+1)`,
`E_r` is `x y / 2^r`, `F_r` is `(x² + xy + y²)/2^r`. -/
noncomputable def Block2.form : (b : Block2) → b.group → QZ
  | .C r t, x => ((((t * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1))) : QZ)
  | .E r, p => ((((p.1.val : ℤ) * (p.2.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ r) : QZ)
  | .F r, p => (((((p.1.val : ℤ) ^ 2 + (p.1.val : ℤ) * (p.2.val : ℤ) +
      (p.2.val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ r)) : QZ)

/-- The underlying group of an odd block `O(p,k,u)`: `ℤ/p^k`. -/
def OddBlock.group (b : OddBlock) : Type := ZMod (b.p ^ b.k)

instance (b : OddBlock) : AddCommGroup b.group := by
  unfold OddBlock.group
  infer_instance

/-- The quadratic form of an odd block `O(p,k,u)`: `x ↦ u x²/p^k`. -/
noncomputable def OddBlock.form (b : OddBlock) : b.group → QZ :=
  cyclicForm b.p b.k b.u

/-- Underlying group of a list of 2-adic blocks. -/
def List2Group : List Block2 → Type
  | [] => PUnit
  | b :: l => b.group × List2Group l

/-- Additive group structure on a list of 2-adic blocks. -/
def List2Group.addCommGroup : (l : List Block2) → AddCommGroup (List2Group l)
  | [] => inferInstanceAs (AddCommGroup PUnit)
  | b :: l =>
      letI := List2Group.addCommGroup l
      inferInstanceAs (AddCommGroup (b.group × List2Group l))

attribute [instance] List2Group.addCommGroup

/-- Sum of the forms of a list of 2-adic blocks. -/
noncomputable def List2Group.form : (l : List Block2) → List2Group l → QZ
  | [], _ => 0
  | b :: l, x => b.form x.1 + List2Group.form l x.2

/-- Underlying group of a list of odd blocks. -/
def ListOGroup : List OddBlock → Type
  | [] => PUnit
  | b :: l => b.group × ListOGroup l

/-- Additive group structure on a list of odd blocks. -/
def ListOGroup.addCommGroup : (l : List OddBlock) → AddCommGroup (ListOGroup l)
  | [] => inferInstanceAs (AddCommGroup PUnit)
  | b :: l =>
      letI := ListOGroup.addCommGroup l
      inferInstanceAs (AddCommGroup (b.group × ListOGroup l))

attribute [instance] ListOGroup.addCommGroup

/-- Sum of the forms of a list of odd blocks. -/
noncomputable def ListOGroup.form : (l : List OddBlock) → ListOGroup l → QZ
  | [], _ => 0
  | b :: l, x => b.form x.1 + ListOGroup.form l x.2

/-- The finite abelian group presented by block data `D`. -/
def BlockData.group (D : BlockData) : Type := List2Group D.b2 × ListOGroup D.bo

instance (D : BlockData) : AddCommGroup D.group := by
  unfold BlockData.group
  infer_instance

/-- The quadratic form presented by block data `D`: the orthogonal sum of its
blocks. -/
noncomputable def BlockData.form (D : BlockData) : D.group → QZ :=
  fun x => List2Group.form D.b2 x.1 + ListOGroup.form D.bo x.2

/-! ### The explicit realisation predicate and the boundary signs -/

/-- The signature `(tp,tm)` is realised by an even lattice whose discriminant form
is isometric to the block-sum form presented by `D`. -/
def RealisedD (D : BlockData) (tp tm : ℕ) : Prop :=
  ∃ G : EvenGram (tp + tm), G.sigPos = tp ∧ G.sigNeg = tm ∧
    Isometric (discForm G) D.form

/-- The sign `(-1)^k ∈ {1,-1}` attached to the parity of an integer `k`. -/
def signOfInt (k : ℤ) : ℤ := if k % 2 = 0 then 1 else -1

/-- The sign `(-1)^m ∈ {1,-1}` attached to a natural number `m`. -/
def signOfNat (m : ℕ) : ℤ := signOfInt (m : ℤ)

lemma signOfNat_eq_of_zmodTwo {m : ℕ} {k : ℤ}
    (h : ((m : ℤ) : ZMod 2) = (k : ZMod 2)) : signOfNat m = signOfInt k := by
  have h' : (m : ℤ) % 2 = k % 2 := (ZMod.intCast_eq_intCast_iff' (m : ℤ) k 2).mp h
  unfold signOfNat signOfInt
  rw [h']

/-- The active boundary sign `σ_ℓ = (-1)^{(ℓ-c)/2}` attached to block data with
`ℓ = ℓ(A)` and `c = cd D`. -/
noncomputable def sigmaEll (D : BlockData) : ℤ :=
  signOfInt (((ell D : ℤ) - ((cd D).val : ℤ)) / 2)

lemma sigmaEll_eq_one_or_neg_one (D : BlockData) :
    sigmaEll D = 1 ∨ sigmaEll D = -1 := by
  unfold sigmaEll signOfInt
  split_ifs <;> simp

lemma sigmaEll_sq (D : BlockData) : sigmaEll D * sigmaEll D = 1 := by
  rcases sigmaEll_eq_one_or_neg_one D with h | h <;> rw [h] <;> norm_num

/-- **Lemma bdsign (first assertion)**, block-data form: for a boundary signature
`t₊ + t₋ = ℓ(A)` with `t₊ - t₋ ≡ c (mod 8)`, the parity of `t₋` is forced:
`ℓ - c` is even and `(-1)^{t₋} = (-1)^{(ℓ-c)/2} = σ_ℓ`, independently of the
choice of `(t₊, t₋)`. -/
theorem sign_forced {D : BlockData} {tp tm : ℕ}
    (hsum : tp + tm = ell D)
    (hcong : ((tp : ℤ) - (tm : ℤ)) % 8 = ((cd D).val : ℤ) % 8) :
    signOfNat tm = sigmaEll D ∧
      (((ell D : ℤ) - ((cd D).val : ℤ)) % 2 = 0) := by
  have hsumZ : (tp : ℤ) + (tm : ℤ) = (ell D : ℤ) := by exact_mod_cast hsum
  have h := bdsign_active_boundary (tp : ℤ) (tm : ℤ) (ell D : ℤ) ((cd D).val : ℤ)
    (by positivity) (by positivity) hsumZ hcong
  refine ⟨?_, h.1⟩
  apply signOfNat_eq_of_zmodTwo
  simpa using h.2

/-- **Nikulin's existence criterion** (Paper A §4 proof sketch; Nikulin 1980,
Theorem 1.10.1; Brandhorst--Sonel--Veniani, Theorem 3.5) in the explicit
block-data determinant form: a signature `(t₊, t₋)` is realised by an even
lattice with discriminant form presented by `D` iff the signature congruence
`t₊ - t₋ ≡ c (mod 8)` holds and either `t₊ + t₋ > ℓ(A)`, or `t₊ + t₋ = ℓ(A)` and
the explicit boundary bit `ε^{(-1)^{t₋}}_{ℓ(A)}(D)` equals `1`.  This is carried
as an explicit hypothesis (it is not proved here). -/
def NikulinExplicit : Prop :=
  ∀ (D : BlockData), D.Valid → ∀ tp tm : ℕ,
    RealisedD D tp tm ↔
      (((tp : ℤ) - (tm : ℤ)) % 8 = ((cd D).val : ℤ) % 8 ∧
        (ell D < tp + tm ∨
          (tp + tm = ell D ∧ eps (signOfNat tm) D = true)))

/-- The boundary bit as read off at a boundary signature depends on `(t₊, t₋)`
only through the forced sign (Lemma bdsign, first assertion). -/
theorem boundary_bit_sign {D : BlockData} {tp tm : ℕ}
    (hsum : tp + tm = ell D)
    (hcong : ((tp : ℤ) - (tm : ℤ)) % 8 = ((cd D).val : ℤ) % 8) :
    eps (signOfNat tm) D = eps (sigmaEll D) D := by
  rw [(sign_forced hsum hcong).1]

/-- **Theorem sigspec(1)**, explicit form: every signature with `t₊ + t₋ > ℓ(A)`
and `t₊ - t₋ ≡ c (mod 8)` is realised. -/
theorem sigspec_1_explicit (hN : NikulinExplicit) {D : BlockData} (hD : D.Valid)
    {tp tm : ℕ} (hcong : ((tp : ℤ) - (tm : ℤ)) % 8 = ((cd D).val : ℤ) % 8)
    (hgt : ell D < tp + tm) : RealisedD D tp tm :=
  (hN D hD tp tm).mpr ⟨hcong, Or.inl hgt⟩

/-- **Theorem sigspec(2)**, explicit form: no signature with `t₊ + t₋ < ℓ(A)` is
realised. -/
theorem sigspec_2_explicit (hN : NikulinExplicit) {D : BlockData} (hD : D.Valid)
    {tp tm : ℕ} (hlt : tp + tm < ell D) : ¬ RealisedD D tp tm := by
  intro h
  have h' := (hN D hD tp tm).mp h
  rcases h'.2 with hgt | ⟨heq, _⟩ <;> omega

/-- **Lemma bdsign (second assertion) and Theorem sigspec(3)**, explicit form:
for a valid block datum `D` presenting `(A,q)`, with `ℓ(A) = ℓ(D)` and
`c = cd D`, a boundary signature `(t₊, t₋)` (`t₊ + t₋ = ℓ(A)`,
`t₊ - t₋ ≡ c (mod 8)`) is realised by an even lattice with discriminant form
`(A,q)` if and only if the explicit boundary bit `ε^{σ_ℓ}_{ℓ(A)}(D)` equals `1`,
where `σ_ℓ = (-1)^{(ℓ-c)/2}`. -/
theorem bdsign_explicit (hN : NikulinExplicit) {D : BlockData} (hD : D.Valid)
    {tp tm : ℕ} (hsum : tp + tm = ell D)
    (hcong : ((tp : ℤ) - (tm : ℤ)) % 8 = ((cd D).val : ℤ) % 8) :
    RealisedD D tp tm ↔ eps (sigmaEll D) D = true := by
  rw [hN D hD tp tm, (sign_forced hsum hcong).1]
  constructor
  · rintro ⟨_, hlt | ⟨_, heps⟩⟩
    · omega
    · exact heps
  · intro heps
    exact ⟨hcong, Or.inr ⟨hsum, heps⟩⟩

/-- **Theorem sigspec(3)**, explicit boundary clause. -/
theorem sigspec_3_explicit (hN : NikulinExplicit) {D : BlockData} (hD : D.Valid)
    {tp tm : ℕ} (hsum : tp + tm = ell D)
    (hcong : ((tp : ℤ) - (tm : ℤ)) % 8 = ((cd D).val : ℤ) % 8) :
    RealisedD D tp tm ↔ eps (sigmaEll D) D = true :=
  bdsign_explicit hN hD hsum hcong

/-- At rank `ℓ(A)`, all signatures `(t₊, t₋)` with `t₊ + t₋ = ℓ(A)` and
`t₊ - t₋ ≡ c (mod 8)` are simultaneously realised or not: the boundary condition
is independent of the choice of the boundary signature. -/
theorem boundary_realisation_independent (hN : NikulinExplicit) {D : BlockData}
    (hD : D.Valid) {tp tm tp' tm' : ℕ}
    (hsum : tp + tm = ell D) (hsum' : tp' + tm' = ell D)
    (hcong : ((tp : ℤ) - (tm : ℤ)) % 8 = ((cd D).val : ℤ) % 8)
    (hcong' : ((tp' : ℤ) - (tm' : ℤ)) % 8 = ((cd D).val : ℤ) % 8) :
    RealisedD D tp tm ↔ RealisedD D tp' tm' := by
  rw [bdsign_explicit hN hD hsum hcong, bdsign_explicit hN hD hsum' hcong']

/-- For 2-primary block data (`D.bo = []`) the sign `σ` does not enter the
explicit boundary bit: `ε^σ_ℓ(D) = ε^+_ℓ(D) = eps2Cond D` for every `σ`. -/
theorem eps_two_primary {D : BlockData} (hbo : D.bo = []) (s : ℤ) :
    eps s D = eps2Cond D := by
  simp [eps, epsOddCond, hbo]

/-- **Boundary clause, 2-primary case**: if `D` is 2-primary (`D.bo = []`), a
boundary signature at rank `ℓ(A)` is realised iff the single 2-adic determinant
condition `eps2Cond D` holds. -/
theorem bdsign_explicit_two_primary (hN : NikulinExplicit) {D : BlockData}
    (hD : D.Valid) (hbo : D.bo = []) {tp tm : ℕ} (hsum : tp + tm = ell D)
    (hcong : ((tp : ℤ) - (tm : ℤ)) % 8 = ((cd D).val : ℤ) % 8) :
    RealisedD D tp tm ↔ eps2Cond D = true := by
  rw [bdsign_explicit hN hD hsum hcong, eps_two_primary hbo]

private lemma List.all_oddCondAt_congr (D : BlockData) (L : List OddBlock)
    (hval : ∀ b ∈ L, OddBlock.Valid b)
    (h : ∀ b ∈ L, ellOdd D b.p = ell D → chi b.p (-1) = 1) :
    L.all (oddCondAt 1 D) = L.all (oddCondAt (-1) D) := by
  revert h
  induction L with
  | nil => intro h; rfl
  | cons b l ih =>
      intro h
      rw [List.all_cons, List.all_cons, ih (fun c hc => hval c (by simp [hc]))
        (fun c hc => h c (by simp [hc]))]
      have hpt : oddCondAt 1 D b = oddCondAt (-1) D b := by
        by_cases hact : ellOdd D b.p = ell D
        · have hb : chi b.p (-1) = 1 := h b (by simp) hact
          have hp : b.p.Prime := (hval b (by simp)).1
          have h2 : chi b.p ((-1 : ℤ) * prodU D b.p) = chi b.p (prodU D b.p) := by
            rw [chi_mul hp, hb, one_mul]
          simp only [oddCondAt, if_pos hact, h2, one_mul]
        · simp only [oddCondAt, if_neg hact]
      rw [hpt]

/-- The sign `σ` enters the boundary bit `ε^σ` only through the odd-prime
determinant conditions: if every active odd prime `p` (those with
`ℓ_p(A_p) = ℓ(A)`) satisfies `χ_p(-1) = 1` — in particular if all active odd
primes are `≡ 1 (mod 4)` — then `ε^+_ℓ(D) = ε^-_ℓ(D)`. -/
theorem eps_eq_of_chi_neg_one {D : BlockData} (hD : D.Valid)
    (h : ∀ b ∈ D.bo, ellOdd D b.p = ell D → chi b.p (-1) = 1) :
    eps 1 D = eps (-1) D := by
  unfold eps
  have hodd : epsOddCond 1 D = epsOddCond (-1) D := by
    unfold epsOddCond
    exact List.all_oddCondAt_congr D D.bo (fun b hb => hD.2 b hb) h
  rw [hodd]

end PaperA

/-! ## Axiom audit -/

#print axioms PaperA.signOfNat_eq_of_zmodTwo
#print axioms PaperA.sigmaEll_eq_one_or_neg_one
#print axioms PaperA.sigmaEll_sq
#print axioms PaperA.sign_forced
#print axioms PaperA.boundary_bit_sign
#print axioms PaperA.sigspec_1_explicit
#print axioms PaperA.sigspec_2_explicit
#print axioms PaperA.bdsign_explicit
#print axioms PaperA.sigspec_3_explicit
#print axioms PaperA.boundary_realisation_independent
#print axioms PaperA.eps_two_primary
#print axioms PaperA.bdsign_explicit_two_primary
#print axioms PaperA.eps_eq_of_chi_neg_one
