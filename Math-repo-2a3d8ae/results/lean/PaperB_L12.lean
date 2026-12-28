import Mathlib

/-!
  Paper B, Appendix A.2 (`app:small`): the explicit Gram matrix of `L_12`.

  In the basis `(α₁,...,α₁₂,e,w)` of Theorem `thm:a1sq`, the Gram matrix is

      G(L_12) = [[ C(D_12), 0, ε ],
                 [   0ᵀ,    2, 1 ],
                 [   εᵀ,    1, 4 ]]

  where `C(D_12)` is the `D_12` Cartan matrix and `ε = (0,...,0,1)ᵀ`.
  We formalise the explicit certificate of Appendix A.2:
  symmetry, evenness, determinant `4`, positive definiteness, the gluing
  description from `D_12 ⊕ A_1 ⊕ A_1`, the involution `τ₂`, and the
  discriminant form `A_1^2⁻` (values `0, 1/2, 3/4, 3/4`).
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

open Matrix BigOperators

namespace PaperB.L12

/-! ## The matrices -/

/-- The Cartan matrix `C(D_12)` in the simple-root basis
`α_i = e_i - e_{i+1}` (`0 ≤ i ≤ 10`), `α_11 = e_10 + e_11`. -/
def CD12 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![ 2, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
      -1,  2, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0;
       0, -1,  2, -1,  0,  0,  0,  0,  0,  0,  0,  0;
       0,  0, -1,  2, -1,  0,  0,  0,  0,  0,  0,  0;
       0,  0,  0, -1,  2, -1,  0,  0,  0,  0,  0,  0;
       0,  0,  0,  0, -1,  2, -1,  0,  0,  0,  0,  0;
       0,  0,  0,  0,  0, -1,  2, -1,  0,  0,  0,  0;
       0,  0,  0,  0,  0,  0, -1,  2, -1,  0,  0,  0;
       0,  0,  0,  0,  0,  0,  0, -1,  2, -1,  0,  0;
       0,  0,  0,  0,  0,  0,  0,  0, -1,  2, -1, -1;
       0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  2,  0;
       0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  2]

/-- The Gram matrix `G(L_12)` of Appendix A.2 in the basis
`(α₁,...,α₁₂,e,w)`. -/
def GL12 : Matrix (Fin 14) (Fin 14) ℤ :=
  !![ 2, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
      -1,  2, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
       0, -1,  2, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
       0,  0, -1,  2, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0;
       0,  0,  0, -1,  2, -1,  0,  0,  0,  0,  0,  0,  0,  0;
       0,  0,  0,  0, -1,  2, -1,  0,  0,  0,  0,  0,  0,  0;
       0,  0,  0,  0,  0, -1,  2, -1,  0,  0,  0,  0,  0,  0;
       0,  0,  0,  0,  0,  0, -1,  2, -1,  0,  0,  0,  0,  0;
       0,  0,  0,  0,  0,  0,  0, -1,  2, -1,  0,  0,  0,  0;
       0,  0,  0,  0,  0,  0,  0,  0, -1,  2, -1, -1,  0,  0;
       0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  2,  0,  0,  0;
       0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  2,  0,  1;
       0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  2,  1;
       0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  1,  4]

/-- The integral matrix `V` expressing the sum-of-squares decomposition of
the `D_12` quadratic form. -/
def Vmat : Matrix (Fin 12) (Fin 12) ℤ :=
  !![ 1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
     -1,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
      0, -1,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0;
      0,  0, -1,  1,  0,  0,  0,  0,  0,  0,  0,  0;
      0,  0,  0, -1,  1,  0,  0,  0,  0,  0,  0,  0;
      0,  0,  0,  0, -1,  1,  0,  0,  0,  0,  0,  0;
      0,  0,  0,  0,  0, -1,  1,  0,  0,  0,  0,  0;
      0,  0,  0,  0,  0,  0, -1,  1,  0,  0,  0,  0;
      0,  0,  0,  0,  0,  0,  0, -1,  1,  0,  0,  0;
      0,  0,  0,  0,  0,  0,  0,  0, -1,  1,  0,  0;
      0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  1,  1;
      0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  1]

/-- The unimodular column-operation matrix `U = I - E_{10,11}` (upper
triangular with unit diagonal). -/
def Ucol : Matrix (Fin 12) (Fin 12) ℤ :=
  fun i j =>
    if j = 11 then (if i = 11 then 1 else if i = 10 then -1 else 0)
    else if i = j then 1 else 0

/-- The matrix `W = V U`, which is lower triangular with diagonal
`(1,...,1,2)`. -/
def Wmat : Matrix (Fin 12) (Fin 12) ℤ :=
  !![ 1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
     -1,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
      0, -1,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0;
      0,  0, -1,  1,  0,  0,  0,  0,  0,  0,  0,  0;
      0,  0,  0, -1,  1,  0,  0,  0,  0,  0,  0,  0;
      0,  0,  0,  0, -1,  1,  0,  0,  0,  0,  0,  0;
      0,  0,  0,  0,  0, -1,  1,  0,  0,  0,  0,  0;
      0,  0,  0,  0,  0,  0, -1,  1,  0,  0,  0,  0;
      0,  0,  0,  0,  0,  0,  0, -1,  1,  0,  0,  0;
      0,  0,  0,  0,  0,  0,  0,  0, -1,  1,  0,  0;
      0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  1,  0;
      0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  2]

/-- The fixed vector `c = (1,2,3,4,5,6,7,8,9,10,5,6)` of Theorem `thm:a1sq`. -/
def cvec : Fin 12 → ℤ :=
  ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 5, 6]

/-- The vector `s = c/2 = λ_12` of the spinor fundamental weight. -/
def svec : Fin 12 → ℚ := fun i => (cvec i : ℚ) / 2

/-! ## The `D_12` Cartan matrix -/

lemma CD12_symm : CD12ᵀ = CD12 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma CD12_even (i : Fin 12) : Even (CD12 i i) := by
  fin_cases i <;> decide

lemma CD12_eq_Vmat : CD12 = Vmatᵀ * Vmat := by
  decide

lemma Vmat_mul_U : Vmat * Ucol = Wmat := by
  decide

lemma Ucol_isUpper : Ucol.IsUpperTriangular := by
  decide

lemma Ucol_det : Ucol.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (M := Ucol) Ucol_isUpper]
  decide

lemma Wmat_isLower : Wmat.IsLowerTriangular := by
  decide

lemma Wmat_det : Wmat.det = 2 := by
  rw [Matrix.det_of_isLowerTriangular Wmat Wmat_isLower]
  decide

lemma Vmat_det : Vmat.det = 2 := by
  have h := congrArg Matrix.det Vmat_mul_U
  rw [Matrix.det_mul, Ucol_det, Wmat_det] at h
  simpa using h

/-- `det C(D_12) = 4`. -/
lemma CD12_det : CD12.det = 4 := by
  rw [CD12_eq_Vmat, Matrix.det_mul, Matrix.det_transpose]
  norm_num [Vmat_det]

/-- Positivity of the `D_12` quadratic form. -/
lemma CD12_posDef (z : Fin 12 → ℚ) (hz : z ≠ 0) :
    0 < z ⬝ᵥ (CD12.map (Int.castRingHom ℚ) *ᵥ z) := by
  let Vq : Matrix (Fin 12) (Fin 12) ℚ := Vmat.map (Int.castRingHom ℚ)
  have hC : CD12.map (Int.castRingHom ℚ) = Vqᵀ * Vq := by
    have h := congrArg (fun M : Matrix (Fin 12) (Fin 12) ℤ => M.map (Int.castRingHom ℚ))
      CD12_eq_Vmat
    rw [Matrix.map_mul, Matrix.transpose_map] at h
    exact h
  have hquad : z ⬝ᵥ (CD12.map (Int.castRingHom ℚ) *ᵥ z) = (Vq *ᵥ z) ⬝ᵥ (Vq *ᵥ z) := by
    rw [hC]
    calc z ⬝ᵥ ((Vqᵀ * Vq) *ᵥ z)
        = z ⬝ᵥ (Vqᵀ *ᵥ (Vq *ᵥ z)) := by rw [Matrix.mulVec_mulVec]
      _ = (z ᵥ* Vqᵀ) ⬝ᵥ (Vq *ᵥ z) := by rw [Matrix.dotProduct_mulVec]
      _ = (Vq *ᵥ z) ⬝ᵥ (Vq *ᵥ z) := by rw [Matrix.vecMul_transpose]
  rw [hquad]
  have hdet : Vq.det ≠ 0 := by
    have h2 : Vq.det = (2 : ℚ) := by
      have h := RingHom.map_det (Int.castRingHom ℚ) Vmat
      have h' : ((Vmat.det : ℤ) : ℚ) = Vq.det := h
      rw [Vmat_det] at h'
      norm_num at h'
      exact h'.symm
    rw [h2]
    norm_num
  have hunit : IsUnit Vq := (Matrix.isUnit_iff_isUnit_det Vq).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hv : Vq *ᵥ z ≠ 0 := by
    intro h0
    exact hz (Matrix.mulVec_injective_of_isUnit hunit (by simpa using h0))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hpos : 0 < (Vq *ᵥ z) i ^ 2 := sq_pos_of_ne_zero hi
  have hsum : 0 < ∑ i : Fin 12, (Vq *ᵥ z) i ^ 2 :=
    Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨i, Finset.mem_univ i, hpos⟩
  simpa [dotProduct, sq] using hsum

/-! ## The gluing description `L_12 = (D_12 ⊕ A_1 ⊕ A_1) + ℤ w` -/

/-- The Gram matrix of `R = D_12 ⊕ A_1 ⊕ A_1` in the basis
`(α₁,...,α₁₂,e,f)`. -/
def GR : Matrix (Fin 14) (Fin 14) ℤ :=
  fun i j =>
    if hi : i.val < 12 then
      (if hj : j.val < 12 then CD12 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0)
    else if i = j then 2 else 0

/-- `2 Bmat`, with integer entries; the rows are `2α_i`, `2e`, `2w`. -/
def B2 : Matrix (Fin 14) (Fin 14) ℤ :=
  fun i j =>
    if hi : i.val < 12 then (if i = j then 2 else 0)
    else if i.val = 12 then (if j.val = 12 then 2 else 0)
    else if hj : j.val < 12 then cvec ⟨j.val, hj⟩
    else 1

/-- The rational change-of-basis matrix from `(α₁,...,α₁₂,e,f)` to
`(α₁,...,α₁₂,e,w)`: its rows are the new basis vectors in the old basis. -/
def Bmat : Matrix (Fin 14) (Fin 14) ℚ := (1 / 2 : ℚ) • B2.map (Int.castRingHom ℚ)

/-- `2 w = c + e + f` in the basis `(α₁,...,α₁₂,e,f)`. -/
def w2 : Fin 14 → ℤ :=
  fun j => if hj : j.val < 12 then cvec ⟨j.val, hj⟩ else 1

/-- `w = λ_12 + e/2 + f/2` in the basis `(α₁,...,α₁₂,e,f)`. -/
def wvec : Fin 14 → ℚ := fun i => (w2 i : ℚ) / 2

/-- The `2 × 2` diagonal block `diag(2,2)` of `G_R`. -/
def D22int : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; 0, 2]
def D22 : Matrix (Fin 2) (Fin 2) ℚ := D22int.map (Int.castRingHom ℚ)

/-- The matrices `CQ`, `GQ`, `GRQ` over `ℚ`. -/
def CQ : Matrix (Fin 12) (Fin 12) ℚ := CD12.map (Int.castRingHom ℚ)
def GQ : Matrix (Fin 14) (Fin 14) ℚ := GL12.map (Int.castRingHom ℚ)
def GRQ : Matrix (Fin 14) (Fin 14) ℚ := GR.map (Int.castRingHom ℚ)

/-- The equivalence `Fin 14 ≃ Fin 12 ⊕ Fin 2` splitting off the last two
coordinates. -/
def e14Fun (i : Fin 14) : Fin 12 ⊕ Fin 2 :=
  if h : i.val < 12 then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - 12, by omega⟩

def e14Inv (x : Fin 12 ⊕ Fin 2) : Fin 14 :=
  match x with
  | Sum.inl j => ⟨j.val, by omega⟩
  | Sum.inr j => ⟨j.val + 12, by omega⟩

def e14 : Fin 14 ≃ Fin 12 ⊕ Fin 2 where
  toFun := e14Fun
  invFun := e14Inv
  left_inv i := by
    apply Fin.ext
    unfold e14Fun e14Inv
    by_cases h : i.val < 12 <;> simp [h] <;> omega
  right_inv x := by
    rcases x with j | j
    · simp [e14Fun, e14Inv, j.isLt]
    · simp [e14Fun, e14Inv]

/-! ## Scaling and cast lemmas -/

lemma div2_eq_smul {n : ℕ} (v : Fin n → ℤ) :
    (fun i => (v i : ℚ) / 2) = (1 / 2 : ℚ) • (fun i => (v i : ℚ)) := by
  ext i
  simp [div_eq_mul_inv, mul_comm]

lemma dot_smul_smul {n : ℕ} (c : ℚ) (v w : Fin n → ℚ) :
    (c • v) ⬝ᵥ (c • w) = c * c * (v ⬝ᵥ w) := by
  calc (c • v) ⬝ᵥ (c • w)
      = ∑ i, (c * v i) * (c * w i) := by
          simp [dotProduct, Pi.smul_apply, smul_eq_mul]
    _ = ∑ i, c * c * (v i * w i) := by
          refine Finset.sum_congr rfl ?_
          intro i _; ring
    _ = c * c * ∑ i, v i * w i := by rw [Finset.mul_sum]
    _ = c * c * (v ⬝ᵥ w) := by simp [dotProduct]

lemma map_mulVec_int {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) :
    (M.map (Int.castRingHom ℚ)) *ᵥ (fun i => (v i : ℚ)) =
      fun i => ((M *ᵥ v) i : ℚ) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]

lemma dot_cast_int {n : ℕ} (v w : Fin n → ℤ) :
    (fun i => (v i : ℚ)) ⬝ᵥ (fun i => (w i : ℚ)) = ((v ⬝ᵥ w : ℤ) : ℚ) := by
  simp [dotProduct, Int.cast_sum, Int.cast_mul]

/-! ## Identities over `ℤ` and their `ℚ` consequences -/

lemma GRQ_eq_blocks :
    GRQ = (Matrix.fromBlocks CQ 0 0 D22).submatrix e14 e14 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GRQ, GR, CQ, CD12, D22, D22int, e14, e14Fun, Matrix.fromBlocks]

lemma CQ_det : CQ.det = 4 := by
  have h := RingHom.map_det (Int.castRingHom ℚ) CD12
  have h' : ((CD12.det : ℤ) : ℚ) = CQ.det := h
  rw [CD12_det] at h'
  norm_num at h'
  exact h'.symm

lemma GRQ_det : GRQ.det = 16 := by
  rw [GRQ_eq_blocks, Matrix.det_submatrix_equiv_self e14,
    Matrix.det_fromBlocks_zero₂₁]
  simp [CQ_det, D22, D22int, Matrix.det_fin_two]
  norm_num

lemma B2_isLower : B2.IsLowerTriangular := by
  decide

lemma Bmat_isLower : Bmat.IsLowerTriangular := by
  intro i j hij
  have h2 := B2_isLower hij
  unfold Bmat
  simp [Matrix.smul_apply, Matrix.map_apply, h2]

lemma B2_det : B2.det = 2 ^ 13 := by
  rw [Matrix.det_of_isLowerTriangular B2 B2_isLower]
  decide

lemma B2_map_det : (B2.map (Int.castRingHom ℚ)).det = (2 ^ 13 : ℚ) := by
  have h := RingHom.map_det (Int.castRingHom ℚ) B2
  have h' : ((B2.det : ℤ) : ℚ) = (B2.map (Int.castRingHom ℚ)).det := h
  rw [B2_det] at h'
  norm_num at h'
  exact h'.symm

lemma Bmat_det : Bmat.det = 1 / 2 := by
  unfold Bmat
  rw [Matrix.det_smul, B2_map_det]
  simp
  norm_num

def fourGL12 : Matrix (Fin 14) (Fin 14) ℤ := fun i j => 4 * GL12 i j
def fourGL12Q : Matrix (Fin 14) (Fin 14) ℚ := fun i j => 4 * GQ i j

lemma B2_gluing_int : B2 * GR * B2ᵀ = fourGL12 := by
  decide

lemma fourGL12_map : fourGL12.map (Int.castRingHom ℚ) = fourGL12Q := by
  ext i j
  simp [fourGL12, fourGL12Q, GQ, Int.cast_mul]

/-- The explicit gluing identity `G(L_12) = B G(R) Bᵀ`. -/
lemma GL12_eq_gluing : GQ = Bmat * GRQ * Bmatᵀ := by
  have h := congrArg (fun M : Matrix (Fin 14) (Fin 14) ℤ => M.map (Int.castRingHom ℚ))
    B2_gluing_int
  have hmap : B2.map (Int.castRingHom ℚ) * GRQ * (B2.map (Int.castRingHom ℚ))ᵀ =
      fourGL12Q := by
    have h' := h
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, fourGL12_map] at h'
    simpa [GRQ] using h'
  unfold Bmat
  have hscal : ((1 / 2 : ℚ) • B2.map (Int.castRingHom ℚ)) * GRQ *
      (((1 / 2 : ℚ) • B2.map (Int.castRingHom ℚ))ᵀ) =
      (1 / 4 : ℚ) • (B2.map (Int.castRingHom ℚ) * GRQ *
        (B2.map (Int.castRingHom ℚ))ᵀ) := by
    simp [Matrix.transpose_smul, smul_smul]
    norm_num
  rw [hscal, hmap]
  ext i j
  simp only [fourGL12Q, Matrix.smul_apply, smul_eq_mul]
  ring

lemma w2_GR_w2 : w2 ⬝ᵥ (GR *ᵥ w2) = 16 := by
  decide

lemma wvec_sq : wvec ⬝ᵥ (GRQ *ᵥ wvec) = 4 := by
  have hw : wvec = (1 / 2 : ℚ) • (fun i => (w2 i : ℚ)) := div2_eq_smul w2
  rw [hw, Matrix.mulVec_smul, dot_smul_smul]
  have hv : (fun i : Fin 14 => (w2 i : ℚ)) ⬝ᵥ
      (GRQ *ᵥ (fun i => (w2 i : ℚ))) = 16 := by
    rw [show GRQ = GR.map (Int.castRingHom ℚ) from rfl, map_mulVec_int]
    change (fun i => (w2 i : ℚ)) ⬝ᵥ (fun i => ((GR *ᵥ w2) i : ℚ)) = 16
    rw [dot_cast_int, w2_GR_w2]
    norm_num
  rw [hv]
  norm_num

lemma w2_dual :
    GR *ᵥ w2 = fun i : Fin 14 => if i = 11 ∨ i = 12 ∨ i = 13 then 2 else 0 := by
  decide

lemma wvec_dual :
    GRQ *ᵥ wvec = fun i : Fin 14 => if i = 11 ∨ i = 12 ∨ i = 13 then 1 else 0 := by
  have hw : wvec = (1 / 2 : ℚ) • (fun i => (w2 i : ℚ)) := div2_eq_smul w2
  rw [hw, Matrix.mulVec_smul, show GRQ = GR.map (Int.castRingHom ℚ) from rfl,
    map_mulVec_int, w2_dual]
  ext i
  by_cases h : i = 11 ∨ i = 12 ∨ i = 13 <;>
    simp [Pi.smul_apply, smul_eq_mul, h]

lemma CD12_cvec : CD12 *ᵥ cvec = fun i : Fin 12 => if i = 11 then 2 else 0 := by
  decide

lemma Cs_eq :
    CQ *ᵥ svec = fun i : Fin 12 => if i = 11 then 1 else 0 := by
  have hs : svec = (1 / 2 : ℚ) • (fun i => (cvec i : ℚ)) := div2_eq_smul cvec
  rw [hs, show CQ = CD12.map (Int.castRingHom ℚ) from rfl, Matrix.mulVec_smul,
    map_mulVec_int, CD12_cvec]
  ext i
  by_cases h : i = 11 <;> simp [Pi.smul_apply, smul_eq_mul, h]

lemma cvec_eq_two_svec : ∀ i, (cvec i : ℚ) = 2 * svec i := by
  intro i
  simp [svec]
  ring

/-- `det G(L_12) = 4`. -/
lemma GQ_det : GQ.det = 4 := by
  rw [GL12_eq_gluing, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Bmat_det, GRQ_det]
  norm_num

/-- `det G(L_12) = 4`, in integer form. -/
lemma GL12_det : GL12.det = 4 := by
  have h := RingHom.map_det (Int.castRingHom ℚ) GL12
  have h' : ((GL12.det : ℤ) : ℚ) = GQ.det := h
  rw [GQ_det] at h'
  norm_num at h'
  exact_mod_cast h'

/-- Positivity of `G(L_12)`. -/
lemma GQ_posDef (x : Fin 14 → ℚ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (GQ *ᵥ x) := by
  let y : Fin 14 → ℚ := Bmatᵀ *ᵥ x
  have hy : y ≠ 0 := by
    intro h0
    apply hx
    have hdet : Bmatᵀ.det ≠ 0 := by
      rw [Matrix.det_transpose, Bmat_det]
      norm_num
    have hunit : IsUnit Bmatᵀ :=
      (Matrix.isUnit_iff_isUnit_det Bmatᵀ).mpr (isUnit_iff_ne_zero.mpr hdet)
    exact Matrix.mulVec_injective_of_isUnit hunit (by simpa using h0)
  have hxeq : x ⬝ᵥ (GQ *ᵥ x) = y ⬝ᵥ (GRQ *ᵥ y) := by
    rw [GL12_eq_gluing]
    calc x ⬝ᵥ ((Bmat * GRQ * Bmatᵀ) *ᵥ x)
        = x ⬝ᵥ (Bmat *ᵥ (GRQ *ᵥ (Bmatᵀ *ᵥ x))) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = (x ᵥ* Bmat) ⬝ᵥ (GRQ *ᵥ (Bmatᵀ *ᵥ x)) := by rw [Matrix.dotProduct_mulVec]
      _ = (Bmatᵀ *ᵥ x) ⬝ᵥ (GRQ *ᵥ (Bmatᵀ *ᵥ x)) := by
            have hv : x ᵥ* Bmat = Bmatᵀ *ᵥ x := by
              simpa using (Matrix.vecMul_transpose (A := Bmatᵀ) (x := x))
            rw [hv]
  rw [hxeq]
  let z : Fin 12 → ℚ := fun i => y (Fin.castAdd 2 i)
  have hGR : y ⬝ᵥ (GRQ *ᵥ y) = z ⬝ᵥ (CQ *ᵥ z) + 2 * y 12 ^ 2 + 2 * y 13 ^ 2 := by
    simp [GRQ, GR, CQ, CD12, z, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  rw [hGR]
  have hCnonneg : 0 ≤ z ⬝ᵥ (CQ *ᵥ z) := by
    by_cases hz : z = 0
    · simp [hz]
    · exact le_of_lt (CD12_posDef z hz)
  by_cases hz : z = 0
  · have hy12 : y 12 ≠ 0 ∨ y 13 ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hy
      funext i
      fin_cases i
      · simpa [z] using congrFun hz (0 : Fin 12)
      · simpa [z] using congrFun hz (1 : Fin 12)
      · simpa [z] using congrFun hz (2 : Fin 12)
      · simpa [z] using congrFun hz (3 : Fin 12)
      · simpa [z] using congrFun hz (4 : Fin 12)
      · simpa [z] using congrFun hz (5 : Fin 12)
      · simpa [z] using congrFun hz (6 : Fin 12)
      · simpa [z] using congrFun hz (7 : Fin 12)
      · simpa [z] using congrFun hz (8 : Fin 12)
      · simpa [z] using congrFun hz (9 : Fin 12)
      · simpa [z] using congrFun hz (10 : Fin 12)
      · simpa [z] using congrFun hz (11 : Fin 12)
      · exact hcon.1
      · exact hcon.2
    rcases hy12 with h12 | h13
    · have : 0 < 2 * y 12 ^ 2 := by positivity
      rw [hz]; simp at hCnonneg ⊢; nlinarith [sq_nonneg (y 13)]
    · have : 0 < 2 * y 13 ^ 2 := by positivity
      rw [hz]; simp at hCnonneg ⊢; nlinarith [sq_nonneg (y 12)]
  · have hzpos : 0 < z ⬝ᵥ (CQ *ᵥ z) := by
      have := CD12_posDef z hz
      simpa [CQ] using this
    nlinarith [sq_nonneg (y 12), sq_nonneg (y 13)]

/-! ## The involution `τ₂` of Theorem `thm:a1sq` -/

/-- The matrix of `τ₂` in the basis `(α₁,...,α₁₂,e,w)`:
`τ₂(e) = 2w - e - Σ c_i α_i`, `τ₂(w) = w`, `τ₂(α_i) = α_i`. -/
def Mtau : Matrix (Fin 14) (Fin 14) ℤ :=
  fun i j =>
    if hi : i.val < 12 then
      (if i = j then 1 else if j = 12 then -cvec ⟨i.val, hi⟩ else 0)
    else if i.val = 12 then (if j = 12 then -1 else 0)
    else (if j = 12 then 2 else if j = 13 then 1 else 0)

lemma Mtau_sq : Mtau * Mtau = 1 := by
  decide

/-- `τ₂` is an integral isometry of `G(L_12)`. -/
lemma Mtau_isometry : Mtauᵀ * GL12 * Mtau = GL12 := by
  decide

lemma Mtau_apply_w :
    Mtau *ᵥ (fun i : Fin 14 => if i = 13 then (1 : ℤ) else 0) =
      fun i : Fin 14 => if i = 13 then (1 : ℤ) else 0 := by
  decide

/-- `τ₂(e) = 2w - e - Σ c_i α_i` in coordinates. -/
lemma Mtau_apply_e :
    Mtau *ᵥ (fun i : Fin 14 => if i = 12 then (1 : ℤ) else 0) =
      fun i : Fin 14 =>
        if hi : i.val < 12 then -cvec ⟨i.val, hi⟩
        else if i.val = 12 then -1 else 2 := by
  decide

/-! ## The discriminant form `A_L ≅ A_1^2⁻` -/

/-- The dual lattice `L^∨ = {x ∈ ℚ¹⁴ : G x ∈ ℤ¹⁴}` of the lattice with Gram
matrix `G(L_12)`. -/
def IsDual (x : Fin 14 → ℚ) : Prop :=
  ∃ y : Fin 14 → ℤ, GQ *ᵥ x = fun i => (y i : ℚ)

/-- The quadratic form `q_L(x) = x²/2` on `L ⊗ ℚ`. -/
def qform (x : Fin 14 → ℚ) : ℚ :=
  (x ⬝ᵥ (GQ *ᵥ x)) / 2

/-- The two integer vectors spanning `ker(G mod 2)`. -/
def m1 : Fin 14 → ℤ := ![1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0]
def m2 : Fin 14 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0]

/-- The two order-two elements of `A_L`, written as half-integral vectors. -/
def uvec : Fin 14 → ℚ := fun i => (m1 i : ℚ) / 2
def vvec : Fin 14 → ℚ := fun i => (m2 i : ℚ) / 2

/-- The integer vectors `G m₁ / 2` and `G m₂ / 2`. -/
def ym1 : Fin 14 → ℤ := ![1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 0, 1, 1, 1]
def ym2 : Fin 14 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 1]

lemma GL12_m1 : GL12 *ᵥ m1 = fun i => 2 * ym1 i := by decide
lemma GL12_m2 : GL12 *ᵥ m2 = fun i => 2 * ym2 i := by decide

lemma IsDual_uvec : IsDual uvec := by
  refine ⟨ym1, ?_⟩
  have hu : uvec = (1 / 2 : ℚ) • (fun i => (m1 i : ℚ)) := div2_eq_smul m1
  rw [hu, show GQ = GL12.map (Int.castRingHom ℚ) from rfl, Matrix.mulVec_smul,
    map_mulVec_int, GL12_m1]
  ext i
  simp [Pi.smul_apply, smul_eq_mul]

lemma IsDual_vvec : IsDual vvec := by
  refine ⟨ym2, ?_⟩
  have hv : vvec = (1 / 2 : ℚ) • (fun i => (m2 i : ℚ)) := div2_eq_smul m2
  rw [hv, show GQ = GL12.map (Int.castRingHom ℚ) from rfl, Matrix.mulVec_smul,
    map_mulVec_int, GL12_m2]
  ext i
  simp [Pi.smul_apply, smul_eq_mul]

lemma even_iff_mod_two (a : ℤ) : Even a ↔ a % 2 = 0 := by
  rw [even_iff_two_dvd, Int.dvd_iff_emod_eq_zero]

/-- The kernel of `G` modulo `2` is spanned by `m₁` and `m₂`. -/
lemma kernel_mod_two (m : Fin 14 → ℤ)
    (hm : ∀ i, ((GL12 *ᵥ m) i) % 2 = 0) :
    ∀ i, (m i - (m 0 * m1 i + m 10 * m2 i)) % 2 = 0 := by
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  have h3 := hm 3
  have h4 := hm 4
  have h5 := hm 5
  have h6 := hm 6
  have h7 := hm 7
  have h8 := hm 8
  have h9 := hm 9
  have h10 := hm 10
  have h11 := hm 11
  have h12 := hm 12
  have h13 := hm 13
  simp [GL12, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  intro i
  fin_cases i <;> simp [m1, m2] <;> omega

/-- The integer matrix `H = 2 G(L_12)^{-1}`. -/
def Hmat : Matrix (Fin 14) (Fin 14) ℤ :=
  !![ 3,  4,  5,  6,   7,   8,   9,  10,  11,  12,  6,  7,  1,  -2;
      4,  8, 10, 12,  14,  16,  18,  20,  22,  24, 12, 14,  2,  -4;
      5, 10, 15, 18,  21,  24,  27,  30,  33,  36, 18, 21,  3,  -6;
      6, 12, 18, 24,  28,  32,  36,  40,  44,  48, 24, 28,  4,  -8;
      7, 14, 21, 28,  35,  40,  45,  50,  55,  60, 30, 35,  5, -10;
      8, 16, 24, 32,  40,  48,  54,  60,  66,  72, 36, 42,  6, -12;
      9, 18, 27, 36,  45,  54,  63,  70,  77,  84, 42, 49,  7, -14;
     10, 20, 30, 40,  50,  60,  70,  80,  88,  96, 48, 56,  8, -16;
     11, 22, 33, 44,  55,  66,  77,  88,  99, 108, 54, 63,  9, -18;
     12, 24, 36, 48,  60,  72,  84,  96, 108, 120, 60, 70, 10, -20;
      6, 12, 18, 24,  30,  36,  42,  48,  54,  60, 31, 35,  5, -10;
      7, 14, 21, 28,  35,  42,  49,  56,  63,  70, 35, 42,  6, -12;
      1,  2,  3,  4,   5,   6,   7,   8,   9,  10,  5,  6,  2,  -2;
     -2, -4, -6, -8, -10, -12, -14, -16, -18, -20, -10, -12, -2,   4]

def twoI14 : Matrix (Fin 14) (Fin 14) ℤ := fun i j => if i = j then 2 else 0
def twoI14Q : Matrix (Fin 14) (Fin 14) ℚ := fun i j => if i = j then 2 else 0

lemma Hmat_mul_GL12 : Hmat * GL12 = twoI14 := by decide
lemma GL12_mul_Hmat : GL12 * Hmat = twoI14 := by decide

lemma twoI14_map : twoI14.map (Int.castRingHom ℚ) = twoI14Q := by
  ext i j
  simp [twoI14, twoI14Q]

lemma Hq_mul_GQ : Hmat.map (Int.castRingHom ℚ) * GQ = twoI14Q := by
  have h := congrArg (fun M : Matrix (Fin 14) (Fin 14) ℤ => M.map (Int.castRingHom ℚ))
    Hmat_mul_GL12
  have h' := h
  rw [Matrix.map_mul, twoI14_map] at h'
  simpa [GQ] using h'

lemma twoI14Q_eq : twoI14Q = (2 : ℚ) • (1 : Matrix (Fin 14) (Fin 14) ℚ) := by
  ext i j
  simp [twoI14Q, Matrix.one_apply]

/-- Every element of `L^∨` becomes integral after multiplication by `2`. -/
lemma dual_two_smul {x : Fin 14 → ℚ} (hx : IsDual x) :
    ∃ m : Fin 14 → ℤ, ∀ i, x i = (m i : ℚ) / 2 := by
  obtain ⟨y, hy⟩ := hx
  refine ⟨Hmat *ᵥ y, ?_⟩
  have hmap : (Hmat.map (Int.castRingHom ℚ)) *ᵥ (fun i => (y i : ℚ)) =
      fun i => ((Hmat *ᵥ y) i : ℚ) := by
    simpa using map_mulVec_int Hmat y
  have hH : Hmat.map (Int.castRingHom ℚ) * GQ = twoI14Q := Hq_mul_GQ
  have h2 : (2 : ℚ) • x = fun i => ((Hmat *ᵥ y) i : ℚ) := by
    calc (2 : ℚ) • x
        = twoI14Q *ᵥ x := by
            rw [twoI14Q_eq, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (Hmat.map (Int.castRingHom ℚ) * GQ) *ᵥ x := by rw [hH]
      _ = Hmat.map (Int.castRingHom ℚ) *ᵥ (GQ *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = Hmat.map (Int.castRingHom ℚ) *ᵥ (fun i => (y i : ℚ)) := by rw [hy]
      _ = fun i => ((Hmat *ᵥ y) i : ℚ) := hmap
  intro i
  have := congrFun h2 i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  linarith

/-- On `L^∨`, the vector `2x` is an integer vector satisfying `G(2x) ≡ 0 (mod 2)`. -/
lemma dual_decomp {x : Fin 14 → ℚ} (hx : IsDual x) :
    ∃ (m : Fin 14 → ℤ), (∀ i, x i = (m i : ℚ) / 2) ∧
      (∀ i, ((GL12 *ᵥ m) i) % 2 = 0) := by
  obtain ⟨m, hm⟩ := dual_two_smul hx
  refine ⟨m, hm, ?_⟩
  obtain ⟨y, hy⟩ := hx
  intro i
  have hci : ((GL12 *ᵥ m) i : ℚ) = 2 * (y i : ℚ) := by
    have h := congrFun hy i
    have hxvec : x = (1 / 2 : ℚ) • (fun j => (m j : ℚ)) := by
      ext j
      rw [hm j]
      simp [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
    have hGx : (GQ *ᵥ x) i = ((GL12 *ᵥ m) i : ℚ) / 2 := by
      rw [hxvec, show GQ = GL12.map (Int.castRingHom ℚ) from rfl,
        Matrix.mulVec_smul, map_mulVec_int]
      simp [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    rw [hGx] at h
    linarith
  have hInt : (GL12 *ᵥ m) i = 2 * y i := by
    exact_mod_cast hci
  rw [hInt]
  omega

/-- Every element of `L^∨/L` is represented by one of `0, u, v, u+v`. -/
lemma discForm_rep {x : Fin 14 → ℚ} (hx : IsDual x) :
    (∃ k : Fin 14 → ℤ, x = fun i => (k i : ℚ)) ∨
    (∃ k : Fin 14 → ℤ, x - uvec = fun i => (k i : ℚ)) ∨
    (∃ k : Fin 14 → ℤ, x - vvec = fun i => (k i : ℚ)) ∨
    (∃ k : Fin 14 → ℤ, x - (uvec + vvec) = fun i => (k i : ℚ)) := by
  obtain ⟨m, hmx, hm2⟩ := dual_decomp hx
  have hker := kernel_mod_two m hm2
  have hdvd : ∀ i, (2 : ℤ) ∣ (m i - (m 0 * m1 i + m 10 * m2 i)) :=
    fun i => Int.dvd_iff_emod_eq_zero.mpr (hker i)
  choose k hk0 using hdvd
  have hk : ∀ i, m i = m 0 * m1 i + m 10 * m2 i + 2 * k i := by
    intro i; have := hk0 i; omega
  obtain ⟨a, ha | ha⟩ := Int.even_or_odd' (m 0)
  · obtain ⟨b, hb | hb⟩ := Int.even_or_odd' (m 10)
    · left
      refine ⟨fun i => a * m1 i + b * m2 i + k i, ?_⟩
      funext i
      have hki := hk i
      rw [hmx i, hki, ha, hb]
      push_cast
      ring
    · right; right; left
      refine ⟨fun i => a * m1 i + b * m2 i + k i, ?_⟩
      funext i
      simp only [Pi.sub_apply]
      have hki := hk i
      rw [hmx i, hki, ha, hb]
      simp [vvec]
      push_cast
      ring
  · obtain ⟨b, hb | hb⟩ := Int.even_or_odd' (m 10)
    · right; left
      refine ⟨fun i => a * m1 i + b * m2 i + k i, ?_⟩
      funext i
      simp only [Pi.sub_apply]
      have hki := hk i
      rw [hmx i, hki, ha, hb]
      simp [uvec]
      push_cast
      ring
    · right; right; right
      refine ⟨fun i => a * m1 i + b * m2 i + k i, ?_⟩
      funext i
      simp only [Pi.sub_apply, Pi.add_apply]
      have hki := hk i
      rw [hmx i, hki, ha, hb]
      simp [uvec, vvec]
      push_cast
      ring

lemma uvec_not_int : ¬ (∃ k : Fin 14 → ℤ, uvec = fun i => (k i : ℚ)) := by
  rintro ⟨k, hk⟩
  have h := congrFun hk 0
  simp [uvec, m1] at h
  have h2 : ((2 * k 0 : ℤ) : ℚ) = 1 := by push_cast; linarith
  have h3 : (2 * k 0 : ℤ) = 1 := by exact_mod_cast h2
  omega

lemma vvec_not_int : ¬ (∃ k : Fin 14 → ℤ, vvec = fun i => (k i : ℚ)) := by
  rintro ⟨k, hk⟩
  have h := congrFun hk 10
  simp [vvec, m2] at h
  have h2 : ((2 * k 10 : ℤ) : ℚ) = 1 := by push_cast; linarith
  have h3 : (2 * k 10 : ℤ) = 1 := by exact_mod_cast h2
  omega

lemma uv_not_int : ¬ (∃ k : Fin 14 → ℤ, uvec + vvec = fun i => (k i : ℚ)) := by
  rintro ⟨k, hk⟩
  have h := congrFun hk 0
  simp [uvec, vvec, m1, m2] at h
  have h2 : ((2 * k 0 : ℤ) : ℚ) = 1 := by push_cast; linarith
  have h3 : (2 * k 0 : ℤ) = 1 := by exact_mod_cast h2
  omega

lemma m1_dot : m1 ⬝ᵥ (GL12 *ᵥ m1) = 14 := by decide
lemma m2_dot : m2 ⬝ᵥ (GL12 *ᵥ m2) = 6 := by decide
lemma m12_dot : (m1 + m2) ⬝ᵥ (GL12 *ᵥ (m1 + m2)) = 28 := by decide

lemma qform_int_vec (m : Fin 14 → ℤ) :
    qform (fun i => (m i : ℚ) / 2) = ((m ⬝ᵥ (GL12 *ᵥ m) : ℤ) : ℚ) / 8 := by
  have hx : (fun i : Fin 14 => (m i : ℚ) / 2) =
      (1 / 2 : ℚ) • (fun i => (m i : ℚ)) := div2_eq_smul m
  unfold qform
  rw [hx, show GQ = GL12.map (Int.castRingHom ℚ) from rfl, Matrix.mulVec_smul,
    map_mulVec_int, dot_smul_smul]
  have hdot : (fun i : Fin 14 => (m i : ℚ)) ⬝ᵥ
      (fun i => ((GL12 *ᵥ m) i : ℚ)) = ((m ⬝ᵥ (GL12 *ᵥ m) : ℤ) : ℚ) :=
    dot_cast_int m (GL12 *ᵥ m)
  rw [hdot]
  ring

lemma qform_u : qform uvec = 7 / 4 := by
  rw [show uvec = fun i => (m1 i : ℚ) / 2 from rfl, qform_int_vec, m1_dot]
  norm_num

lemma qform_v : qform vvec = 3 / 4 := by
  rw [show vvec = fun i => (m2 i : ℚ) / 2 from rfl, qform_int_vec, m2_dot]
  norm_num

lemma qform_uv : qform (uvec + vvec) = 7 / 2 := by
  have huv : uvec + vvec = fun i => ((m1 + m2) i : ℚ) / 2 := by
    ext i
    simp [uvec, vvec]
    push_cast
    ring
  rw [huv, qform_int_vec, m12_dot]
  norm_num

/-- The discriminant form of `L_12` is `A_1^2⁻`: the four classes of
`A_L = L^∨/L` are represented by `0, u, v, u+v`, all of order `2`, and the
values of `q_L(x) = x²/2 mod 1` are `0, 3/4, 3/4, 1/2` respectively. -/
theorem L12_discForm_A1sqMinus :
    IsDual uvec ∧ IsDual vvec ∧
    ¬ (∃ k : Fin 14 → ℤ, uvec = fun i => (k i : ℚ)) ∧
    ¬ (∃ k : Fin 14 → ℤ, vvec = fun i => (k i : ℚ)) ∧
    ¬ (∃ k : Fin 14 → ℤ, uvec + vvec = fun i => (k i : ℚ)) ∧
    (∀ x : Fin 14 → ℚ, IsDual x →
      (∃ k : Fin 14 → ℤ, x = fun i => (k i : ℚ)) ∨
      (∃ k : Fin 14 → ℤ, x - uvec = fun i => (k i : ℚ)) ∨
      (∃ k : Fin 14 → ℤ, x - vvec = fun i => (k i : ℚ)) ∨
      (∃ k : Fin 14 → ℤ, x - (uvec + vvec) = fun i => (k i : ℚ))) ∧
    (∃ k : ℤ, qform uvec = 3 / 4 + k) ∧
    (∃ k : ℤ, qform vvec = 3 / 4 + k) ∧
    (∃ k : ℤ, qform (uvec + vvec) = 1 / 2 + k) := by
  refine ⟨IsDual_uvec, IsDual_vvec, uvec_not_int, vvec_not_int, uv_not_int, ?_,
    ⟨1, by rw [qform_u]; norm_num⟩,
    ⟨0, by rw [qform_v]; norm_num⟩,
    ⟨3, by rw [qform_uv]; norm_num⟩⟩
  intro x hx
  exact discForm_rep hx

#print axioms PaperB.L12.CD12_det
#print axioms PaperB.L12.GL12_det
#print axioms PaperB.L12.GQ_posDef
#print axioms PaperB.L12.GL12_eq_gluing
#print axioms PaperB.L12.Mtau_sq
#print axioms PaperB.L12.Mtau_isometry
#print axioms PaperB.L12.L12_discForm_A1sqMinus

end PaperB.L12
