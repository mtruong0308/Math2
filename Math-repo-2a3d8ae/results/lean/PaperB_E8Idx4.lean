import Mathlib

/-!
  Paper B, Theorem `thm:e8idx4` (index-4 sublattices of E8):
  the explicit integral isometry between the two A7 orbit representatives
  `V_4[1,6,7]` and `C_4(22)`.

  The matrices are those computed by the supplementary certificate
  `results/paperB-supplement/smxr6igyz/m1/classes.json` and
  `isometry_pair.json`.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1500000

open Matrix BigOperators

namespace PaperB.E8Idx4

/-- The E8 Gram matrix in a simple-root basis (the E8 Cartan matrix). -/
def E8Gram : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 2,  0, -1,  0,  0,  0,  0,  0;
      0,  2,  0, -1,  0,  0,  0,  0;
     -1,  0,  2, -1,  0,  0,  0,  0;
      0, -1, -1,  2, -1,  0,  0,  0;
      0,  0,  0, -1,  2, -1,  0,  0;
      0,  0,  0,  0, -1,  2, -1,  0;
      0,  0,  0,  0,  0, -1,  2, -1;
      0,  0,  0,  0,  0,  0, -1,  2]

/-- Gram matrix of the representative `V_4[1,6,7]`. -/
def GramV4_167 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 8,  0, -4,  0,  0,  0,  0,  0;
      0,  2,  0, -1,  0,  0,  0,  0;
     -4,  0,  8, -2,  0,  0,  0,  0;
      0, -1, -2,  2, -1,  0,  0,  0;
      0,  0,  0, -1,  2, -1,  0,  0;
      0,  0,  0,  0, -1,  2, -1,  0;
      0,  0,  0,  0,  0, -1,  2, -1;
      0,  0,  0,  0,  0,  0, -1,  2]

/-- Gram matrix of the representative `C_4(22)`. -/
def GramC4_22 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![10,  1, -3,  4, -1,  0,  0,  0;
      1,  2, -1,  2, -1,  0,  0,  0;
     -3, -1,  2, -2,  0,  0,  0,  0;
      4,  2, -2,  8, -2,  0,  0,  0;
     -1, -1,  0, -2,  2, -1,  0,  0;
      0,  0,  0,  0, -1,  2, -1,  0;
      0,  0,  0,  0,  0, -1,  2, -1;
      0,  0,  0,  0,  0,  0, -1,  2]

/-- Hermite-normal-form basis matrix of `L = V_4[1,6,7]` in `E8`. -/
def BasisV4_167 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 0, 0, 0, 0, 0, 0, 0;
      0, 1, 0, 0, 0, 0, 0, 0;
      0, 0, 2, 0, 0, 0, 0, 0;
      0, 0, 0, 1, 0, 0, 0, 0;
      0, 0, 0, 0, 1, 0, 0, 0;
      0, 0, 0, 0, 0, 1, 0, 0;
      0, 0, 0, 0, 0, 0, 1, 0;
      0, 0, 0, 0, 0, 0, 0, 1]

/-- Hermite-normal-form basis matrix of `L = C_4(22)` in `E8`. -/
def BasisC4_22 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 0, 0, 1, 0, 0, 0, 0;
      0, 1, 0, 1, 0, 0, 0, 0;
      0, 0, 1, 0, 0, 0, 0, 0;
      0, 0, 0, 2, 0, 0, 0, 0;
      0, 0, 0, 0, 1, 0, 0, 0;
      0, 0, 0, 0, 0, 1, 0, 0;
      0, 0, 0, 0, 0, 0, 1, 0;
      0, 0, 0, 0, 0, 0, 0, 1]

/-- Explicit integral isometry `Q` from `V_4[1,6,7]` to `C_4(22)`. -/
def Qiso : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 0,  2,  1,  4,  4,  3,  3,  0;
      0,  0,  0,  0,  0, -1,  0,  0;
      0,  0,  0,  0,  0,  0, -1,  0;
      1,  2,  1,  4,  4,  2,  2,  0;
      0,  0,  0,  0, -1,  0,  0,  0;
      0,  0,  0, -1,  0,  0,  0,  0;
      0, -1,  0,  0,  0,  0,  0,  0;
     -1, -2, -2, -5, -4, -3, -2, -1]

/-- Integer inverse of `Qiso`. -/
def QisoInv : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ -1, -1, -1,  1,  0,  0,  0,  0;
       0,  0,  0,  0,  0,  0, -1,  0;
       1,  3,  3,  0,  4,  4,  2,  0;
       0,  0,  0,  0,  0, -1,  0,  0;
       0,  0,  0,  0, -1,  0,  0,  0;
       0, -1,  0,  0,  0,  0,  0,  0;
       0,  0, -1,  0,  0,  0,  0,  0;
      -1, -2, -3, -1, -4, -3, -2, -1]

lemma E8Gram_symm : E8Gramᵀ = E8Gram := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma GramV4_eq_basis : BasisV4_167 * E8Gram * BasisV4_167ᵀ = GramV4_167 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [BasisV4_167, E8Gram, GramV4_167, Matrix.mul_apply, Fin.sum_univ_eight]

lemma GramC4_eq_basis : BasisC4_22 * E8Gram * BasisC4_22ᵀ = GramC4_22 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [BasisC4_22, E8Gram, GramC4_22, Matrix.mul_apply, Fin.sum_univ_eight]

lemma det_BasisV4 : BasisV4_167.det = 4 := by
  rw [Matrix.det_of_isUpperTriangular (M := BasisV4_167)]
  · simp [BasisV4_167, Fin.prod_univ_eight]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [BasisV4_167]

lemma det_BasisC4 : BasisC4_22.det = 4 := by
  rw [Matrix.det_of_isUpperTriangular (M := BasisC4_22)]
  · simp [BasisC4_22, Fin.prod_univ_eight]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [BasisC4_22]

lemma Qiso_mul_inv : Qiso * QisoInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Qiso, QisoInv, Matrix.mul_apply, Fin.sum_univ_eight]

lemma QisoInv_mul : QisoInv * Qiso = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [QisoInv, Qiso, Matrix.mul_apply, Fin.sum_univ_eight]

lemma Qiso_Gram : Qiso * GramV4_167 * Qisoᵀ = GramC4_22 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Qiso, GramV4_167, GramC4_22, Matrix.mul_apply, Fin.sum_univ_eight]

lemma QisoInv_Gram : QisoInv * GramC4_22 * QisoInvᵀ = GramV4_167 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [QisoInv, GramC4_22, GramV4_167, Matrix.mul_apply, Fin.sum_univ_eight]

/-! ## The bilinear form and the explicit lattice isometry -/

/-- The integral bilinear form `xᵀ G y` attached to a Gram matrix. -/
def bilin (G : Matrix (Fin 8) (Fin 8) ℤ) (x y : Fin 8 → ℤ) : ℤ :=
  x ⬝ᵥ (G *ᵥ y)

lemma bilin_add_left (G : Matrix (Fin 8) (Fin 8) ℤ) (x x' y : Fin 8 → ℤ) :
    bilin G (x + x') y = bilin G x y + bilin G x' y := by
  simp [bilin, add_dotProduct]

lemma bilin_add_right (G : Matrix (Fin 8) (Fin 8) ℤ) (x y y' : Fin 8 → ℤ) :
    bilin G x (y + y') = bilin G x y + bilin G x y' := by
  simp [bilin, Matrix.mulVec_add, dotProduct_add]

lemma bilin_zero_left (G : Matrix (Fin 8) (Fin 8) ℤ) (y : Fin 8 → ℤ) :
    bilin G 0 y = 0 := by
  simp [bilin]

lemma bilin_zero_right (G : Matrix (Fin 8) (Fin 8) ℤ) (x : Fin 8 → ℤ) :
    bilin G x 0 = 0 := by
  simp [bilin]

lemma bilin_neg_left (G : Matrix (Fin 8) (Fin 8) ℤ) (x y : Fin 8 → ℤ) :
    bilin G (-x) y = -bilin G x y := by
  simp [bilin, neg_dotProduct]

lemma bilin_neg_right (G : Matrix (Fin 8) (Fin 8) ℤ) (x y : Fin 8 → ℤ) :
    bilin G x (-y) = -bilin G x y := by
  simp [bilin, Matrix.mulVec_neg, dotProduct_neg]

/-- Change of coordinates for the Gram-matrix bilinear form. -/
lemma bilin_mulVec (G : Matrix (Fin 8) (Fin 8) ℤ) (M : Matrix (Fin 8) (Fin 8) ℤ)
    (x y : Fin 8 → ℤ) :
    bilin G (M *ᵥ x) (M *ᵥ y) = bilin (Mᵀ * G * M) x y := by
  calc bilin G (M *ᵥ x) (M *ᵥ y)
      = (M *ᵥ x) ⬝ᵥ ((G * M) *ᵥ y) := by
        rw [bilin, Matrix.mulVec_mulVec]
    _ = ((M *ᵥ x) ᵥ* (G * M)) ⬝ᵥ y := by
        rw [Matrix.dotProduct_mulVec]
    _ = (x ᵥ* (Mᵀ * (G * M))) ⬝ᵥ y := by
        rw [Matrix.vecMul_mulVec]
    _ = (x ᵥ* ((Mᵀ * G) * M)) ⬝ᵥ y := by
        rw [Matrix.mul_assoc]
    _ = x ⬝ᵥ (((Mᵀ * G) * M) *ᵥ y) := by
        rw [Matrix.dotProduct_mulVec]
    _ = bilin (Mᵀ * G * M) x y := by
        rw [bilin]

/-- The explicit additive equivalence of the two lattices, in the bases giving
`GramV4_167` and `GramC4_22`. -/
def a7Equiv : (Fin 8 → ℤ) ≃+ (Fin 8 → ℤ) where
  toFun x := QisoInvᵀ *ᵥ x
  invFun x := Qisoᵀ *ᵥ x
  left_inv := by
    intro x
    change Qisoᵀ *ᵥ (QisoInvᵀ *ᵥ x) = x
    rw [Matrix.mulVec_mulVec]
    have h : Qisoᵀ * QisoInvᵀ = 1 := by
      rw [← Matrix.transpose_mul, QisoInv_mul, Matrix.transpose_one]
    rw [h, Matrix.one_mulVec]
  right_inv := by
    intro x
    change QisoInvᵀ *ᵥ (Qisoᵀ *ᵥ x) = x
    rw [Matrix.mulVec_mulVec]
    have h : QisoInvᵀ * Qisoᵀ = 1 := by
      rw [← Matrix.transpose_mul, Qiso_mul_inv, Matrix.transpose_one]
    rw [h, Matrix.one_mulVec]
  map_add' := by
    intro x y
    simp [Matrix.mulVec_add]

/-- The explicit isometry from `V_4[1,6,7]` to `C_4(22)`. -/
theorem a7Equiv_isometry (x y : Fin 8 → ℤ) :
    bilin GramC4_22 (a7Equiv x) (a7Equiv y) = bilin GramV4_167 x y := by
  change bilin GramC4_22 (QisoInvᵀ *ᵥ x) (QisoInvᵀ *ᵥ y) = bilin GramV4_167 x y
  rw [bilin_mulVec]
  have h : (QisoInvᵀ)ᵀ * GramC4_22 * QisoInvᵀ = GramV4_167 := by
    simpa using QisoInv_Gram
  rw [h]

/-- The lattice `L(V_4[1,6,7])` in E8. -/
def V4Subgroup : AddSubgroup (Fin 8 → ℤ) where
  carrier := {x | (2 : ℤ) ∣ bilin E8Gram x (fun i => if i = 0 then 1 else 0) ∧
                  (2 : ℤ) ∣ bilin E8Gram x (fun i => if i = 1 ∨ i = 2 then 1 else 0)}
  zero_mem' := by simp [bilin]
  add_mem' := by
    intro x y hx hy
    constructor
    · have h := hx.1; have h' := hy.1
      rw [bilin_add_left]
      exact dvd_add h h'
    · have h := hx.2; have h' := hy.2
      rw [bilin_add_left]
      exact dvd_add h h'
  neg_mem' := by
    intro x hx
    constructor
    · rw [bilin_neg_left]; exact dvd_neg.mpr hx.1
    · rw [bilin_neg_left]; exact dvd_neg.mpr hx.2

/-- The lattice `L(C_4(22))` in E8. -/
def C4Subgroup : AddSubgroup (Fin 8 → ℤ) where
  carrier := {x | (4 : ℤ) ∣ bilin E8Gram x
      (fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 1 else 0)}
  zero_mem' := by simp [bilin]
  add_mem' := by
    intro x y hx hy
    change (4 : ℤ) ∣ bilin E8Gram (x + y) _
    rw [bilin_add_left]
    exact dvd_add hx hy
  neg_mem' := by
    intro x hx
    change (4 : ℤ) ∣ bilin E8Gram (-x) _
    rw [bilin_neg_left]
    exact dvd_neg.mpr hx

/-! ## Identification of the two orbit representatives -/

lemma bilin_E8_mask1 (x : Fin 8 → ℤ) :
    bilin E8Gram x (fun i => if i = 0 then (1:ℤ) else 0) = 2*x 0 - x 2 := by
  simp [bilin, E8Gram, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  ring

lemma bilin_E8_mask2 (x : Fin 8 → ℤ) :
    bilin E8Gram x (fun i => if i = 1 ∨ i = 2 then (1:ℤ) else 0) =
      -x 0 + 2*x 1 + 2*x 2 - 2*x 3 := by
  simp [bilin, E8Gram, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  ring

lemma bilin_E8_mask3 (x : Fin 8 → ℤ) :
    bilin E8Gram x (fun i => if i = 0 then (2:ℤ) else if i = 1 then 1 else if i = 2 then 1 else 0) =
      3*x 0 + 2*x 1 - 2*x 3 := by
  simp [bilin, E8Gram, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  ring

lemma mem_V4Subgroup_iff (x : Fin 8 → ℤ) :
    x ∈ V4Subgroup ↔ (2 : ℤ) ∣ x 0 ∧ (2 : ℤ) ∣ x 2 := by
  simp only [V4Subgroup, AddSubgroup.mem_mk, bilin_E8_mask1, bilin_E8_mask2]
  constructor
  · rintro ⟨h0, h1⟩
    constructor
    · rw [Int.dvd_iff_emod_eq_zero] at h1 ⊢
      omega
    · rw [Int.dvd_iff_emod_eq_zero] at h0 ⊢
      omega
  · rintro ⟨h0, h1⟩
    constructor
    · rw [Int.dvd_iff_emod_eq_zero] at h0 h1 ⊢
      omega
    · rw [Int.dvd_iff_emod_eq_zero] at h0 h1 ⊢
      omega

lemma mem_C4Subgroup_iff (x : Fin 8 → ℤ) :
    x ∈ C4Subgroup ↔ (4 : ℤ) ∣ 3*x 0 + 2*x 1 - 2*x 3 := by
  simp [C4Subgroup, bilin_E8_mask3]

/-- The bit-mask subspace `V_4[1,6,7]` is generated by `BasisV4_167`. -/
lemma rowSpanV4_iff (x : Fin 8 → ℤ) :
    (∃ c : Fin 8 → ℤ, BasisV4_167ᵀ *ᵥ c = x) ↔ (2 : ℤ) ∣ x 0 ∧ (2 : ℤ) ∣ x 2 := by
  constructor
  · rintro ⟨c, rfl⟩
    constructor
    · simp [BasisV4_167, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    · simp [BasisV4_167, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  · rintro ⟨h0, h2⟩
    obtain ⟨a, ha⟩ := h0
    obtain ⟨b, hb⟩ := h2
    let c : Fin 8 → ℤ := fun i => if i = 0 then a else if i = 2 then b else x i
    refine ⟨c, ?_⟩
    ext i
    fin_cases i <;> simp [c, BasisV4_167, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, ha, hb]

/-- The base-4 vector `C_4(22)` is generated by `BasisC4_22`. -/
lemma rowSpanC4_iff (x : Fin 8 → ℤ) :
    (∃ c : Fin 8 → ℤ, BasisC4_22ᵀ *ᵥ c = x) ↔ (4 : ℤ) ∣ 3*x 0 + 2*x 1 - 2*x 3 := by
  constructor
  · rintro ⟨c, rfl⟩
    simp [BasisC4_22, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    ring_nf
    exact ⟨c 0 - c 3, by ring⟩
  · intro h
    have hmod : (3*x 0 + 2*x 1 - 2*x 3) % 4 = 0 := Int.emod_eq_zero_of_dvd h
    have hx0mod : x 0 % 2 = 0 := by omega
    have hx0 : (2 : ℤ) ∣ x 0 := Int.dvd_iff_emod_eq_zero.mpr hx0mod
    obtain ⟨a, ha⟩ := hx0
    have hpar : (2 : ℤ) ∣ x 3 - a - x 1 := by
      rw [Int.dvd_iff_emod_eq_zero]
      omega
    obtain ⟨d, hd⟩ := hpar
    let c : Fin 8 → ℤ := fun i =>
      if i = 0 then a else if i = 1 then x 1 else if i = 2 then x 2 else
      if i = 3 then d else x i
    refine ⟨c, ?_⟩
    ext i
    fin_cases i <;>
      simp [c, BasisC4_22, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, ha, hd]
    omega

lemma BasisV4_mulVec_injective :
    Function.Injective (fun c : Fin 8 → ℤ => BasisV4_167ᵀ *ᵥ c) := by
  intro c d h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  have h6 := congrFun h 6
  have h7 := congrFun h 7
  simp [BasisV4_167, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at h0 h1 h2 h3 h4 h5 h6 h7
  ext i
  fin_cases i <;> simp_all <;> omega

lemma BasisC4_mulVec_injective :
    Function.Injective (fun c : Fin 8 → ℤ => BasisC4_22ᵀ *ᵥ c) := by
  intro c d h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  have h6 := congrFun h 6
  have h7 := congrFun h 7
  simp [BasisC4_22, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at h0 h1 h2 h3 h4 h5 h6 h7
  ext i
  fin_cases i <;> simp_all <;> omega

lemma BasisV4_mem (c : Fin 8 → ℤ) : BasisV4_167ᵀ *ᵥ c ∈ V4Subgroup :=
  (mem_V4Subgroup_iff _).mpr ((rowSpanV4_iff _).mp ⟨c, rfl⟩)

lemma BasisC4_mem (c : Fin 8 → ℤ) : BasisC4_22ᵀ *ᵥ c ∈ C4Subgroup :=
  (mem_C4Subgroup_iff _).mpr ((rowSpanC4_iff _).mp ⟨c, rfl⟩)

noncomputable def V4BasisEquiv : (Fin 8 → ℤ) ≃+ V4Subgroup where
  toFun c := ⟨BasisV4_167ᵀ *ᵥ c, BasisV4_mem c⟩
  invFun x := Classical.choose ((rowSpanV4_iff x.1).mpr ((mem_V4Subgroup_iff x.1).mp x.2))
  left_inv c := by
    apply BasisV4_mulVec_injective
    exact Classical.choose_spec ((rowSpanV4_iff (BasisV4_167ᵀ *ᵥ c)).mpr
      ((mem_V4Subgroup_iff (BasisV4_167ᵀ *ᵥ c)).mp (BasisV4_mem c)))
  right_inv x := by
    apply Subtype.ext
    exact Classical.choose_spec ((rowSpanV4_iff x.1).mpr ((mem_V4Subgroup_iff x.1).mp x.2))
  map_add' c d := by
    apply Subtype.ext
    simp [Matrix.mulVec_add]

noncomputable def C4BasisEquiv : (Fin 8 → ℤ) ≃+ C4Subgroup where
  toFun c := ⟨BasisC4_22ᵀ *ᵥ c, BasisC4_mem c⟩
  invFun x := Classical.choose ((rowSpanC4_iff x.1).mpr ((mem_C4Subgroup_iff x.1).mp x.2))
  left_inv c := by
    apply BasisC4_mulVec_injective
    exact Classical.choose_spec ((rowSpanC4_iff (BasisC4_22ᵀ *ᵥ c)).mpr
      ((mem_C4Subgroup_iff (BasisC4_22ᵀ *ᵥ c)).mp (BasisC4_mem c)))
  right_inv x := by
    apply Subtype.ext
    exact Classical.choose_spec ((rowSpanC4_iff x.1).mpr ((mem_C4Subgroup_iff x.1).mp x.2))
  map_add' c d := by
    apply Subtype.ext
    simp [Matrix.mulVec_add]

lemma bilin_basisV4 (c d : Fin 8 → ℤ) :
    bilin E8Gram (BasisV4_167ᵀ *ᵥ c) (BasisV4_167ᵀ *ᵥ d) =
      bilin (BasisV4_167 * E8Gram * BasisV4_167ᵀ) c d := by
  rw [bilin_mulVec]
  simp

lemma bilin_basisC4 (c d : Fin 8 → ℤ) :
    bilin E8Gram (BasisC4_22ᵀ *ᵥ c) (BasisC4_22ᵀ *ᵥ d) =
      bilin (BasisC4_22 * E8Gram * BasisC4_22ᵀ) c d := by
  rw [bilin_mulVec]
  simp

/-- The Gram matrix of `V_4[1,6,7]` in the basis from `BasisV4_167`. -/
lemma bilin_basisV4_eq (c d : Fin 8 → ℤ) :
    bilin E8Gram (BasisV4_167ᵀ *ᵥ c) (BasisV4_167ᵀ *ᵥ d) =
      bilin GramV4_167 c d := by
  rw [bilin_basisV4, GramV4_eq_basis]

/-- The Gram matrix of `C_4(22)` in the basis from `BasisC4_22`. -/
lemma bilin_basisC4_eq (c d : Fin 8 → ℤ) :
    bilin E8Gram (BasisC4_22ᵀ *ᵥ c) (BasisC4_22ᵀ *ᵥ d) =
      bilin GramC4_22 c d := by
  rw [bilin_basisC4, GramC4_eq_basis]

/-- Two sublattices of `E8` are isometric when there is an additive equivalence
preserving the ambient bilinear form. -/
def IsometricSublattices (H1 H2 : AddSubgroup (Fin 8 → ℤ)) : Prop :=
  ∃ e : H1 ≃+ H2, ∀ x y : H1,
    bilin E8Gram (e x : Fin 8 → ℤ) (e y : Fin 8 → ℤ) =
      bilin E8Gram (x : Fin 8 → ℤ) (y : Fin 8 → ℤ)

/-- The two `A_7` orbit representatives of Theorem `thm:e8idx4` are isometric
via the explicit integral matrix `Qiso`, whose inverse `QisoInv` is integral. -/
theorem V4_C4_isometric : IsometricSublattices V4Subgroup C4Subgroup := by
  let e : V4Subgroup ≃+ C4Subgroup :=
    (V4BasisEquiv.symm.trans a7Equiv).trans C4BasisEquiv
  refine ⟨e, ?_⟩
  intro x y
  let c := V4BasisEquiv.symm x
  let d := V4BasisEquiv.symm y
  have hx : (x : Fin 8 → ℤ) = BasisV4_167ᵀ *ᵥ c := by
    have h := V4BasisEquiv.right_inv x
    exact congrArg Subtype.val h.symm
  have hy : (y : Fin 8 → ℤ) = BasisV4_167ᵀ *ᵥ d := by
    have h := V4BasisEquiv.right_inv y
    exact congrArg Subtype.val h.symm
  have he : (e x : Fin 8 → ℤ) = BasisC4_22ᵀ *ᵥ (a7Equiv c) := by
    change (C4BasisEquiv (a7Equiv c) : Fin 8 → ℤ) = _
    rfl
  have hey : (e y : Fin 8 → ℤ) = BasisC4_22ᵀ *ᵥ (a7Equiv d) := by
    change (C4BasisEquiv (a7Equiv d) : Fin 8 → ℤ) = _
    rfl
  rw [hx, hy, he, hey, bilin_basisV4_eq, bilin_basisC4_eq]
  exact a7Equiv_isometry c d

#print axioms PaperB.E8Idx4.E8Gram_symm
#print axioms PaperB.E8Idx4.GramV4_eq_basis
#print axioms PaperB.E8Idx4.GramC4_eq_basis
#print axioms PaperB.E8Idx4.det_BasisV4
#print axioms PaperB.E8Idx4.det_BasisC4
#print axioms PaperB.E8Idx4.Qiso_mul_inv
#print axioms PaperB.E8Idx4.QisoInv_mul
#print axioms PaperB.E8Idx4.Qiso_Gram
#print axioms PaperB.E8Idx4.QisoInv_Gram
#print axioms PaperB.E8Idx4.a7Equiv_isometry
#print axioms PaperB.E8Idx4.mem_V4Subgroup_iff
#print axioms PaperB.E8Idx4.mem_C4Subgroup_iff
#print axioms PaperB.E8Idx4.rowSpanV4_iff
#print axioms PaperB.E8Idx4.rowSpanC4_iff
#print axioms PaperB.E8Idx4.V4BasisEquiv
#print axioms PaperB.E8Idx4.C4BasisEquiv
#print axioms PaperB.E8Idx4.V4_C4_isometric

end PaperB.E8Idx4
