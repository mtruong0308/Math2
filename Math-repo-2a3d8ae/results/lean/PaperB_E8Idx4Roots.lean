import Mathlib

/-!
  Paper B, Theorem `thm:e8idx4` (index-4 sublattices of E8), §5.3:
  explicit Gram matrices, positivity, determinant 16, and root count 56
  for the two `A_7` orbit representatives `V_4[1,6,7]` and `C_4(22)`.

  The matrices `E8Gram`, `GramV4_167`, `GramC4_22`, `BasisV4_167`,
  `BasisC4_22`, `Qiso`, `QisoInv` and the elementary identities among them
  are copied from the committed file `results/lean/PaperB_E8Idx4.lean`.

  New results proved here:
  * `E8Gram` is symmetric, even and unimodular (`det = 1`), and positive
    definite;
  * `GramV4_167` and `GramC4_22` are symmetric, even, positive definite,
    of determinant 16, and each has exactly 56 vectors `x` with `xᵀ G x = 2`;
  * the roots of `GramV4_167` are in explicit isometry with the 56 roots
    of the `A_7` Cartan matrix (`rootVec p n`, `p ≠ n : Fin 8`).
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1500000

open Matrix BigOperators

namespace PaperB.E8Idx4Roots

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

lemma E8Gram_symm : E8Gramᵀ = E8Gram := by decide

lemma GramV4_eq_basis : BasisV4_167 * E8Gram * BasisV4_167ᵀ = GramV4_167 := by decide

lemma GramC4_eq_basis : BasisC4_22 * E8Gram * BasisC4_22ᵀ = GramC4_22 := by decide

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

lemma Qiso_mul_inv : Qiso * QisoInv = 1 := by decide

lemma QisoInv_mul : QisoInv * Qiso = 1 := by decide

lemma Qiso_Gram : Qiso * GramV4_167 * Qisoᵀ = GramC4_22 := by decide

lemma QisoInv_Gram : QisoInv * GramC4_22 * QisoInvᵀ = GramV4_167 := by decide

/-! ## The bilinear form and the explicit lattice isometry -/

/-- The integral bilinear form `xᵀ G y` attached to a Gram matrix. -/
def bilin {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) : ℤ :=
  x ⬝ᵥ (G *ᵥ y)

lemma bilin_mulVec {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (M : Matrix (Fin n) (Fin n) ℤ)
    (x y : Fin n → ℤ) :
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

end PaperB.E8Idx4Roots

namespace PaperB.E8Idx4Roots

/-! ## Determinant, symmetry and evenness -/

lemma E8Gram_eq_cartan : E8Gram = CartanMatrix.E₈ := by decide

lemma E8Gram_det : E8Gram.det = 1 := by
  rw [E8Gram_eq_cartan]
  exact CartanMatrix.E₈_det

lemma GramV4_det : GramV4_167.det = 16 := by
  rw [← GramV4_eq_basis, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_BasisV4, E8Gram_det]
  norm_num

lemma GramC4_det : GramC4_22.det = 16 := by
  rw [← GramC4_eq_basis, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_BasisC4, E8Gram_det]
  norm_num

lemma GramV4_symm : GramV4_167ᵀ = GramV4_167 := by decide

lemma GramC4_symm : GramC4_22ᵀ = GramC4_22 := by decide

lemma E8Gram_even_diag : ∀ i, (2 : ℤ) ∣ E8Gram i i := by decide

lemma GramV4_even_diag : ∀ i, (2 : ℤ) ∣ GramV4_167 i i := by decide

lemma GramC4_even_diag : ∀ i, (2 : ℤ) ∣ GramC4_22 i i := by decide

/-! ## The explicit change of basis reducing `GramV4_167` to `A_7` plus one direction -/

/-- The `A_7` Cartan matrix. -/
def A7 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![ 2, -1,  0,  0,  0,  0,  0;
     -1,  2, -1,  0,  0,  0,  0;
      0, -1,  2, -1,  0,  0,  0;
      0,  0, -1,  2, -1,  0,  0;
      0,  0,  0, -1,  2, -1,  0;
      0,  0,  0,  0, -1,  2, -1;
      0,  0,  0,  0,  0, -1,  2]

/-- The `8 × 7` incidence matrix whose columns are `e_i - e_{i+1}`. -/
def D8x7 : Matrix (Fin 8) (Fin 7) ℤ :=
  fun k i => if k = i.castSucc then 1 else if k = i.succ then -1 else 0

/-- A unimodular matrix `P` with `Pᵀ * GramV4_167 * P = H`. -/
def Pmat : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ -1,  0,  0,  0,  0,  0,  0,  0;
      -3,  0,  0,  0,  0,  0,  1,  0;
      -2,  0,  0,  0,  0,  0,  0,  1;
      -6,  0,  0,  0,  0,  1,  0,  0;
      -5,  0,  0,  0,  1,  0,  0,  0;
      -4,  0,  0,  1,  0,  0,  0,  0;
      -3,  0,  1,  0,  0,  0,  0,  0;
      -2,  1,  0,  0,  0,  0,  0,  0]

/-- The inverse of `Pmat`. -/
def PmatInv : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ -1,  0,  0,  0,  0,  0,  0,  0;
      -2,  0,  0,  0,  0,  0,  0,  1;
      -3,  0,  0,  0,  0,  0,  1,  0;
      -4,  0,  0,  0,  0,  1,  0,  0;
      -5,  0,  0,  0,  1,  0,  0,  0;
      -6,  0,  0,  1,  0,  0,  0,  0;
      -3,  1,  0,  0,  0,  0,  0,  0;
      -2,  0,  1,  0,  0,  0,  0,  0]

/-- The image `H` of `GramV4_167` under `Pmat`. -/
def HMat : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 2, -1,  0,  0,  0,  0,  0,  0;
     -1,  2, -1,  0,  0,  0,  0,  0;
      0, -1,  2, -1,  0,  0,  0,  0;
      0,  0, -1,  2, -1,  0,  0,  0;
      0,  0,  0, -1,  2, -1,  0,  0;
      0,  0,  0,  0, -1,  2, -1, -2;
      0,  0,  0,  0,  0, -1,  2,  0;
      0,  0,  0,  0,  0, -2,  0,  8]

/-- The vector `2 A_7^{-1} b` used to complete the square. -/
def Uvec : Fin 7 → ℤ := ![(-1 : ℤ), -2, -3, -4, -5, -6, -3]

lemma Pmat_mul_inv : Pmat * PmatInv = 1 := by decide

lemma PmatInv_mul : PmatInv * Pmat = 1 := by decide

lemma Pmat_Gram_P : Pmatᵀ * GramV4_167 * Pmat = HMat := by decide

end PaperB.E8Idx4Roots

namespace PaperB.E8Idx4Roots

/-! ## The `A_7` quadratic form and its 56 roots -/

/-- The quadratic form of `A_7` written as a sum of eight integer squares. -/
lemma A7_form_eq (z : Fin 7 → ℤ) :
    bilin A7 z z =
      (z 0) ^ 2 + (z 1 - z 0) ^ 2 + (z 2 - z 1) ^ 2 + (z 3 - z 2) ^ 2
        + (z 4 - z 3) ^ 2 + (z 5 - z 4) ^ 2 + (z 6 - z 5) ^ 2 + (z 6) ^ 2 := by
  simp [bilin, A7, Matrix.mulVec, dotProduct, Fin.sum_univ_seven]
  try ring

lemma A7_form_nonneg (z : Fin 7 → ℤ) : 0 ≤ bilin A7 z z := by
  rw [A7_form_eq]
  nlinarith [sq_nonneg (z 0), sq_nonneg (z 1 - z 0), sq_nonneg (z 2 - z 1),
    sq_nonneg (z 3 - z 2), sq_nonneg (z 4 - z 3), sq_nonneg (z 5 - z 4),
    sq_nonneg (z 6 - z 5), sq_nonneg (z 6)]

/-- Difference vector `(z_0, z_1 - z_0, ..., z_6 - z_5, -z_6)` of `z : Fin 7 → ℤ`. -/
def diffZ (z : Fin 7 → ℤ) : Fin 8 → ℤ :=
  fun k => (if h : k.val < 7 then z ⟨k.val, h⟩ else 0)
           - (if h : 0 < k.val then z ⟨k.val - 1, by omega⟩ else 0)

lemma bilin_A7_eq_sum_diffZ (z : Fin 7 → ℤ) :
    bilin A7 z z = ∑ k : Fin 8, (diffZ z k) ^ 2 := by
  rw [A7_form_eq]
  simp [diffZ, Fin.sum_univ_eight]
  try ring

/-- Prefix-sum reconstruction: `z i` is the sum of the first `i+1` entries of `diffZ z`. -/
lemma prefix_diffZ (z : Fin 7 → ℤ) (i : Fin 7) :
    z i = ∑ k : Fin 8, if k.val ≤ i.val then diffZ z k else 0 := by
  fin_cases i <;> simp [diffZ, Fin.sum_univ_eight] <;> ring

lemma int_eq_neg_one_or_zero_or_one_of_sq_le_two {a : ℤ} (h : a ^ 2 ≤ 2) :
    a = -1 ∨ a = 0 ∨ a = 1 := by
  have h1 : a < 2 := by
    by_contra hge
    push_neg at hge
    nlinarith [sq_nonneg (a - 1)]
  have h2 : -2 < a := by
    by_contra hle
    push_neg at hle
    nlinarith [sq_nonneg (a + 1)]
  omega

/-- A vector `d : Fin 8 → ℤ` with entries in `{-1,0,1}`, sum `0` and sum of squares `2`
is of the form `e_p - e_n` with `p ≠ n`. -/
lemma classify_diff (d : Fin 8 → ℤ)
    (hd : ∀ k, d k = -1 ∨ d k = 0 ∨ d k = 1)
    (hsum : ∑ k, d k = 0) (hsq : ∑ k, (d k) ^ 2 = 2) :
    ∃ p n : Fin 8, p ≠ n ∧
      ∀ k, d k = (if k = p then (1 : ℤ) else 0) - (if k = n then (1 : ℤ) else 0) := by
  let P : Finset (Fin 8) := Finset.univ.filter (fun k => d k = 1)
  let N : Finset (Fin 8) := Finset.univ.filter (fun k => d k = -1)
  have hPcard : (P.card : ℤ) = ∑ k : Fin 8, (if d k = 1 then (1 : ℤ) else 0) := by
    dsimp only [P]
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> simp
  have hNcard : (N.card : ℤ) = ∑ k : Fin 8, (if d k = -1 then (1 : ℤ) else 0) := by
    dsimp only [N]
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> simp
  have hsum1 : (∑ k : Fin 8, d k)
      = (∑ k : Fin 8, (if d k = 1 then (1 : ℤ) else 0))
        - (∑ k : Fin 8, (if d k = -1 then (1 : ℤ) else 0)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rcases hd k with h | h | h <;> simp [h]
  have hsq1 : (∑ k : Fin 8, (d k) ^ 2)
      = (∑ k : Fin 8, (if d k = 1 then (1 : ℤ) else 0))
        + (∑ k : Fin 8, (if d k = -1 then (1 : ℤ) else 0)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rcases hd k with h | h | h <;> simp [h]
  have hPN0 : (P.card : ℤ) - (N.card : ℤ) = 0 := by
    rw [hPcard, hNcard, ← hsum1, hsum]
  have hPN2 : (P.card : ℤ) + (N.card : ℤ) = 2 := by
    rw [hPcard, hNcard, ← hsq1, hsq]
  have hP1z : (P.card : ℤ) = 1 := by omega
  have hN1z : (N.card : ℤ) = 1 := by omega
  have hP1 : P.card = 1 := by exact_mod_cast hP1z
  have hN1 : N.card = 1 := by exact_mod_cast hN1z
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hP1
  obtain ⟨n, hn⟩ := Finset.card_eq_one.mp hN1
  have hdp : d p = 1 := by
    have : p ∈ P := by rw [hp]; simp
    simpa [P] using this
  have hdn : d n = -1 := by
    have : n ∈ N := by rw [hn]; simp
    simpa [N] using this
  have hpn : p ≠ n := by
    intro h; subst h; rw [hdp] at hdn; norm_num at hdn
  refine ⟨p, n, hpn, ?_⟩
  intro k
  by_cases hkp : k = p
  · subst hkp
    have hkn : k ≠ n := hpn
    simp [hdp, hkn]
  · by_cases hkn : k = n
    · subst hkn
      simp [hdn, hkp]
    · have hdk0 : d k = 0 := by
        rcases hd k with h | h | h
        · exfalso
          have hk : k ∈ N := by simp [N, h]
          rw [hn] at hk
          exact hkn (Finset.mem_singleton.mp hk)
        · exact h
        · exfalso
          have hk : k ∈ P := by simp [P, h]
          rw [hp] at hk
          exact hkp (Finset.mem_singleton.mp hk)
      simp [hdk0, hkp, hkn]

/-- The 56 vectors `e_p - e_n` (`p ≠ n`) have square norm `2`. -/
lemma sum_sq_singleDiffZ (p n : Fin 8) (hpn : p ≠ n) :
    ∑ k : Fin 8,
      (((if k = p then (1 : ℤ) else 0) - (if k = n then (1 : ℤ) else 0)) ^ 2) = 2 := by
  have hpt : ∀ k : Fin 8,
      (((if k = p then (1 : ℤ) else 0) - (if k = n then (1 : ℤ) else 0)) ^ 2)
        = (if k = p then (1 : ℤ) else 0) + (if k = n then (1 : ℤ) else 0) := by
    intro k
    by_cases hkp : k = p
    · subst hkp
      have hkn : k ≠ n := hpn
      simp [hkn]
    · by_cases hkn : k = n
      · subst hkn
        simp [hkp]
      · simp [hkp, hkn]
  rw [Finset.sum_congr rfl (fun k _ => hpt k), Finset.sum_add_distrib]
  have hsum1 : (∑ k : Fin 8, if k = p then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ p) h
  have hsum2 : (∑ k : Fin 8, if k = n then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ n) h
  rw [hsum1, hsum2]
  norm_num

/-- The root vector attached to an ordered pair `(p, n)` of distinct elements of `Fin 8`. -/
def rootVec (p n : Fin 8) : Fin 7 → ℤ :=
  fun i => ∑ k : Fin 8,
    if k.val ≤ i.val then
      ((if k = p then (1 : ℤ) else 0) - (if k = n then (1 : ℤ) else 0))
    else 0

end PaperB.E8Idx4Roots

namespace PaperB.E8Idx4Roots

/-- The vector `e_p - e_n` in `Fin 8 → ℤ`. -/
def singleDiffZ (p n : Fin 8) : Fin 8 → ℤ :=
  fun k => (if k = p then (1 : ℤ) else 0) - (if k = n then (1 : ℤ) else 0)

lemma sum_singleDiffZ_total (p n : Fin 8) : ∑ k : Fin 8, singleDiffZ p n k = 0 := by
  have hsplit : (∑ k : Fin 8, singleDiffZ p n k)
      = (∑ k : Fin 8, (if k = p then (1 : ℤ) else 0))
        - (∑ k : Fin 8, (if k = n then (1 : ℤ) else 0)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rfl
  have hsum1 : (∑ k : Fin 8, if k = p then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ p) h
  have hsum2 : (∑ k : Fin 8, if k = n then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ n) h
  rw [hsplit, hsum1, hsum2]
  norm_num

lemma prefix_singleDiff_zero (p n : Fin 8) :
    (∑ j : Fin 8, if j.val ≤ 0 then singleDiffZ p n j else 0) = singleDiffZ p n 0 := by
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · simp
  · intro b _ hb
    have hb0 : b.val ≠ 0 := by
      intro h
      exact hb (Fin.ext h)
    simp [Nat.le_zero, hb0]
  · intro h
    exact absurd (Finset.mem_univ (0 : Fin 8)) h

lemma prefix_singleDiff_sub (p n : Fin 8) (k : Fin 8) (hk : 0 < k.val) :
    (∑ j : Fin 8, if j.val ≤ k.val then singleDiffZ p n j else 0)
      - (∑ j : Fin 8, if j.val ≤ k.val - 1 then singleDiffZ p n j else 0)
      = singleDiffZ p n k := by
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single k]
  · have hk1 : ¬ (k.val ≤ k.val - 1) := by omega
    simp [hk1]
  · intro b _ hbk
    by_cases h1 : b.val ≤ k.val - 1
    · have h2 : b.val ≤ k.val := by omega
      simp [h1, h2]
    · by_cases h2 : b.val ≤ k.val
      · have hbval : b.val = k.val := by omega
        exact absurd (Fin.ext hbval) hbk
      · simp [h1, h2]
  · intro h
    exact absurd (Finset.mem_univ k) h

lemma diffZ_rootVec (p n : Fin 8) :
    diffZ (rootVec p n) = singleDiffZ p n := by
  funext k
  fin_cases k
  · simp [diffZ, rootVec, singleDiffZ, Fin.sum_univ_eight]
  · simp [diffZ, rootVec, singleDiffZ, Fin.sum_univ_eight]
  · simp [diffZ, rootVec, singleDiffZ, Fin.sum_univ_eight]
  · simp [diffZ, rootVec, singleDiffZ, Fin.sum_univ_eight]
  · simp [diffZ, rootVec, singleDiffZ, Fin.sum_univ_eight]
  · simp [diffZ, rootVec, singleDiffZ, Fin.sum_univ_eight]
  · simp [diffZ, rootVec, singleDiffZ, Fin.sum_univ_eight]
  · have hsub := prefix_singleDiff_sub p n 7 (by norm_num)
    have hP7 : (∑ j : Fin 8, if j.val ≤ (7 : Fin 8).val then singleDiffZ p n j else 0) = 0 := by
      rw [Finset.sum_congr rfl (fun j _ => if_pos (by have := j.isLt; omega))]
      exact sum_singleDiffZ_total p n
    have hgoal : (0 : ℤ)
        - (∑ j : Fin 8, if j.val ≤ (6 : Fin 8).val then singleDiffZ p n j else 0)
        = singleDiffZ p n 7 := by
      have hsub' : (∑ j : Fin 8, if j.val ≤ (7 : Fin 8).val then singleDiffZ p n j else 0)
          - (∑ j : Fin 8, if j.val ≤ (6 : Fin 8).val then singleDiffZ p n j else 0)
          = singleDiffZ p n 7 := by simpa using hsub
      linarith
    simpa [diffZ, rootVec, singleDiffZ] using hgoal

lemma bilin_A7_rootVec (p n : Fin 8) (hpn : p ≠ n) :
    bilin A7 (rootVec p n) (rootVec p n) = 2 := by
  rw [bilin_A7_eq_sum_diffZ, diffZ_rootVec]
  simpa [singleDiffZ] using sum_sq_singleDiffZ p n hpn

/-- Every norm-2 vector in the `A_7` root lattice is a root vector `rootVec p n`. -/
lemma rootVec_classify (z : Fin 7 → ℤ) (hz : bilin A7 z z = 2) :
    ∃ p n : Fin 8, p ≠ n ∧ z = rootVec p n := by
  have hsq : ∑ k : Fin 8, (diffZ z k) ^ 2 = 2 := by
    rw [← bilin_A7_eq_sum_diffZ, hz]
  have hd2 : ∀ k : Fin 8, (diffZ z k) ^ 2 ≤ 2 := by
    intro k
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => (diffZ z j) ^ 2)
      (Finset.mem_univ k)
    rw [hsq] at hsplit
    have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase k, (diffZ z j) ^ 2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg (diffZ z j))
    linarith
  have hd : ∀ k : Fin 8, diffZ z k = -1 ∨ diffZ z k = 0 ∨ diffZ z k = 1 :=
    fun k => int_eq_neg_one_or_zero_or_one_of_sq_le_two (hd2 k)
  have hsum : ∑ k : Fin 8, diffZ z k = 0 := by
    simp [diffZ, Fin.sum_univ_eight]
    try ring
  obtain ⟨p, n, hpn, hpd⟩ := classify_diff (diffZ z) hd hsum hsq
  refine ⟨p, n, hpn, ?_⟩
  funext i
  rw [prefix_diffZ z i]
  have hcongr : (∑ k : Fin 8, if k.val ≤ i.val then diffZ z k else 0)
      = ∑ k : Fin 8, if k.val ≤ i.val then singleDiffZ p n k else 0 := by
    apply Finset.sum_congr rfl
    intro k _
    have hk := hpd k
    by_cases h : k.val ≤ i.val <;> simp [h, hk, singleDiffZ]
  simpa [rootVec, singleDiffZ] using hcongr

lemma singleDiffZ_injective {p n p' n' : Fin 8} (hpn : p ≠ n) (hp'n' : p' ≠ n')
    (h : singleDiffZ p n = singleDiffZ p' n') : p = p' ∧ n = n' := by
  have hp : p = p' := by
    by_contra hpp
    have hval : singleDiffZ p' n' p = 1 := by
      rw [← congrFun h p]
      simp [singleDiffZ, hpn]
    by_cases h2 : p = n'
    · simp [singleDiffZ, hpp, h2] at hval <;> omega
    · simp [singleDiffZ, hpp, h2] at hval <;> omega
  have hn : n = n' := by
    by_contra hnn
    have hval : singleDiffZ p' n' n = -1 := by
      rw [← congrFun h n]
      simp [singleDiffZ, hpn.symm]
    by_cases h2 : n = p'
    · simp [singleDiffZ, hnn, h2] at hval <;> omega
    · simp [singleDiffZ, hnn, h2] at hval <;> omega
  exact ⟨hp, hn⟩

/-- Bijection between ordered pairs of distinct elements of `Fin 8` and the 56 roots
of the `A_7` Cartan form. -/
def pairToRootA7 : {q : Fin 8 × Fin 8 // q.1 ≠ q.2} → {z : Fin 7 → ℤ // bilin A7 z z = 2} :=
  fun q => ⟨rootVec q.1.1 q.1.2, bilin_A7_rootVec q.1.1 q.1.2 q.2⟩

lemma pairToRootA7_bijective : Function.Bijective pairToRootA7 := by
  constructor
  · rintro ⟨⟨p, n⟩, hpn⟩ ⟨⟨p', n'⟩, hp'n'⟩ h
    have hval : rootVec p n = rootVec p' n' := congrArg Subtype.val h
    have hdiff : singleDiffZ p n = singleDiffZ p' n' := by
      rw [← diffZ_rootVec p n, ← diffZ_rootVec p' n', hval]
    obtain ⟨hp, hn⟩ := singleDiffZ_injective hpn hp'n' hdiff
    subst hp; subst hn; rfl
  · rintro ⟨z, hz⟩
    obtain ⟨p, n, hpn, rfl⟩ := rootVec_classify z hz
    exact ⟨⟨(p, n), hpn⟩, rfl⟩

noncomputable def rootA7Equiv :
    {z : Fin 7 → ℤ // bilin A7 z z = 2} ≃ {q : Fin 8 × Fin 8 // q.1 ≠ q.2} :=
  (Equiv.ofBijective pairToRootA7 pairToRootA7_bijective).symm

lemma card_pairSubtype : Fintype.card {q : Fin 8 × Fin 8 // q.1 ≠ q.2} = 56 := by
  decide

theorem rootCount_A7 : Nat.card {z : Fin 7 → ℤ // bilin A7 z z = 2} = 56 := by
  rw [Nat.card_congr rootA7Equiv, Nat.card_eq_fintype_card, card_pairSubtype]

end PaperB.E8Idx4Roots

namespace PaperB.E8Idx4Roots

/-! ## Reduction of the root count for `HMat` to `A_7` -/

lemma int_eq_neg_one_zero_one_of_sq_le_one {a : ℤ} (h : a ^ 2 ≤ 1) :
    a = -1 ∨ a = 0 ∨ a = 1 := by
  have h1 : a < 2 := by
    by_contra hge
    push_neg at hge
    nlinarith [sq_nonneg (a - 1)]
  have h2 : -2 < a := by
    by_contra hle
    push_neg at hle
    nlinarith [sq_nonneg (a + 1)]
  omega

lemma H_form_eq (y : Fin 8 → ℤ) :
    4 * bilin HMat y y =
      bilin A7
        (fun i : Fin 7 => 2 * y i.castSucc + y 7 * Uvec i)
        (fun i : Fin 7 => 2 * y i.castSucc + y 7 * Uvec i)
      + 8 * (y 7) ^ 2 := by
  simp [bilin, HMat, A7, Uvec, Matrix.mulVec, dotProduct, Fin.sum_univ_seven,
    Fin.sum_univ_eight]
  try ring

lemma A7_zero_iff (z : Fin 7 → ℤ) (h : bilin A7 z z = 0) : z = 0 := by
  rw [A7_form_eq] at h
  have h0 : (z 0) ^ 2 = 0 := by
    have hle : (z 0) ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (z 1 - z 0), sq_nonneg (z 2 - z 1), sq_nonneg (z 3 - z 2),
        sq_nonneg (z 4 - z 3), sq_nonneg (z 5 - z 4), sq_nonneg (z 6 - z 5),
        sq_nonneg (z 6)]
    exact le_antisymm hle (sq_nonneg _)
  have hz0 : z 0 = 0 := by
    have := sq_eq_zero_iff.mp h0
    exact this
  have h1 : (z 1 - z 0) ^ 2 = 0 := by
    have hle : (z 1 - z 0) ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (z 2 - z 1), sq_nonneg (z 3 - z 2), sq_nonneg (z 4 - z 3),
        sq_nonneg (z 5 - z 4), sq_nonneg (z 6 - z 5), sq_nonneg (z 6)]
    exact le_antisymm hle (sq_nonneg _)
  have hz1 : z 1 = 0 := by
    have := sq_eq_zero_iff.mp h1
    omega
  have h2 : (z 2 - z 1) ^ 2 = 0 := by
    have hle : (z 2 - z 1) ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (z 3 - z 2), sq_nonneg (z 4 - z 3), sq_nonneg (z 5 - z 4),
        sq_nonneg (z 6 - z 5), sq_nonneg (z 6)]
    exact le_antisymm hle (sq_nonneg _)
  have hz2 : z 2 = 0 := by
    have := sq_eq_zero_iff.mp h2
    omega
  have h3 : (z 3 - z 2) ^ 2 = 0 := by
    have hle : (z 3 - z 2) ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (z 4 - z 3), sq_nonneg (z 5 - z 4), sq_nonneg (z 6 - z 5),
        sq_nonneg (z 6)]
    exact le_antisymm hle (sq_nonneg _)
  have hz3 : z 3 = 0 := by
    have := sq_eq_zero_iff.mp h3
    omega
  have h4 : (z 4 - z 3) ^ 2 = 0 := by
    have hle : (z 4 - z 3) ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (z 5 - z 4), sq_nonneg (z 6 - z 5), sq_nonneg (z 6)]
    exact le_antisymm hle (sq_nonneg _)
  have hz4 : z 4 = 0 := by
    have := sq_eq_zero_iff.mp h4
    omega
  have h5 : (z 5 - z 4) ^ 2 = 0 := by
    have hle : (z 5 - z 4) ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (z 6 - z 5), sq_nonneg (z 6)]
    exact le_antisymm hle (sq_nonneg _)
  have hz5 : z 5 = 0 := by
    have := sq_eq_zero_iff.mp h5
    omega
  have h6 : (z 6 - z 5) ^ 2 = 0 := by
    have hle : (z 6 - z 5) ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (z 6)]
    exact le_antisymm hle (sq_nonneg _)
  have hz6 : z 6 = 0 := by
    have := sq_eq_zero_iff.mp h6
    omega
  funext i
  fin_cases i <;> simp [hz0, hz1, hz2, hz3, hz4, hz5, hz6]

/-- Insert a seventh-coordinate zero into `Fin 7 → ℤ`. -/
def liftZ (z : Fin 7 → ℤ) : Fin 8 → ℤ :=
  fun i => if h : i.val < 7 then z ⟨i.val, h⟩ else 0

@[simp] lemma liftZ_castSucc (z : Fin 7 → ℤ) (i : Fin 7) : liftZ z i.castSucc = z i := by
  simp [liftZ]

@[simp] lemma liftZ_seven (z : Fin 7 → ℤ) : liftZ z 7 = 0 := by
  simp [liftZ]

lemma H_root_classify (y : Fin 8 → ℤ) (hy : bilin HMat y y = 2) :
    y 7 = 0 ∧ bilin A7 (fun i : Fin 7 => y i.castSucc) (fun i : Fin 7 => y i.castSucc) = 2 := by
  let z : Fin 7 → ℤ := fun i => y i.castSucc
  let k : ℤ := y 7
  let W : Fin 7 → ℤ := fun i => 2 * z i + k * Uvec i
  have hH : 4 * bilin HMat y y = bilin A7 W W + 8 * k ^ 2 := by
    simpa [W, z, k] using H_form_eq y
  rw [hy] at hH
  have hWnonneg : 0 ≤ bilin A7 W W := A7_form_nonneg W
  have hk2 : k ^ 2 ≤ 1 := by linarith
  have hk : k = -1 ∨ k = 0 ∨ k = 1 := int_eq_neg_one_zero_one_of_sq_le_one hk2
  have hk0 : k = 0 := by
    rcases hk with h | h | h
    · have hW0 : bilin A7 W W = 0 := by nlinarith
      have hWz : W = 0 := A7_zero_iff W hW0
      have hcoord := congrFun hWz 0
      simp [W, z, Uvec, h] at hcoord
      omega
    · exact h
    · have hW0 : bilin A7 W W = 0 := by nlinarith
      have hWz : W = 0 := A7_zero_iff W hW0
      have hcoord := congrFun hWz 0
      simp [W, z, Uvec, h] at hcoord
      omega
  have hz2 : bilin A7 z z = 2 := by
    have hW : W = fun i => 2 * z i := by
      funext i; simp [W, hk0]
    rw [hW] at hH
    have h2 : bilin A7 (fun i => 2 * z i) (fun i => 2 * z i) = 4 * bilin A7 z z := by
      simp [bilin, Matrix.mulVec, dotProduct, Fin.sum_univ_seven]
      try ring
    rw [h2] at hH
    rw [hk0] at hH
    norm_num at hH
    linarith
  exact ⟨by simpa [k] using hk0, hz2⟩

noncomputable def rootHEquivRootA7 :
    {y : Fin 8 → ℤ // bilin HMat y y = 2} ≃ {z : Fin 7 → ℤ // bilin A7 z z = 2} where
  toFun y := ⟨fun i : Fin 7 => y.1 i.castSucc, (H_root_classify y.1 y.2).2⟩
  invFun z := ⟨liftZ z.1, by
    have h := H_form_eq (liftZ z.1)
    have h' : 4 * bilin HMat (liftZ z.1) (liftZ z.1) =
        bilin A7 (fun i : Fin 7 => 2 * z.1 i) (fun i : Fin 7 => 2 * z.1 i) := by
      simpa using h
    have h2 : bilin A7 (fun i : Fin 7 => 2 * z.1 i)
        (fun i : Fin 7 => 2 * z.1 i) = 4 * bilin A7 z.1 z.1 := by
      simp [bilin, Matrix.mulVec, dotProduct, Fin.sum_univ_seven]
      try ring
    rw [h2, z.2] at h'
    linarith⟩
  left_inv y := by
    obtain ⟨y7, _⟩ := H_root_classify y.1 y.2
    apply Subtype.ext
    funext i
    by_cases hi : i.val < 7
    · have hcast : (⟨i.val, hi⟩ : Fin 7).castSucc = i := by ext; rfl
      simp [liftZ, hi, hcast]
    · have hi7 : i = 7 := by ext; omega
      subst hi7
      simp [liftZ, y7]
  right_inv z := by
    apply Subtype.ext
    funext i
    simp

/-- Reduction of the `GramV4_167` root count to `HMat`. -/
noncomputable def rootV4EquivRootH :
    {x : Fin 8 → ℤ // bilin GramV4_167 x x = 2} ≃
      {y : Fin 8 → ℤ // bilin HMat y y = 2} where
  toFun x := ⟨PmatInv *ᵥ x.1, by
    have h := bilin_mulVec GramV4_167 Pmat (PmatInv *ᵥ x.1) (PmatInv *ᵥ x.1)
    rw [Pmat_Gram_P] at h
    have hx : Pmat *ᵥ (PmatInv *ᵥ x.1) = x.1 := by
      rw [Matrix.mulVec_mulVec, Pmat_mul_inv, Matrix.one_mulVec]
    rw [hx] at h
    rw [← h]; exact x.2⟩
  invFun y := ⟨Pmat *ᵥ y.1, by
    have h := bilin_mulVec GramV4_167 Pmat y.1 y.1
    rw [Pmat_Gram_P] at h
    rw [h]; exact y.2⟩
  left_inv x := by
    apply Subtype.ext
    change Pmat *ᵥ (PmatInv *ᵥ x.1) = x.1
    rw [Matrix.mulVec_mulVec, Pmat_mul_inv, Matrix.one_mulVec]
  right_inv y := by
    apply Subtype.ext
    change PmatInv *ᵥ (Pmat *ᵥ y.1) = y.1
    rw [Matrix.mulVec_mulVec, PmatInv_mul, Matrix.one_mulVec]

theorem rootCount_GramV4_167 :
    Nat.card {x : Fin 8 → ℤ // bilin GramV4_167 x x = 2} = 56 := by
  rw [Nat.card_congr rootV4EquivRootH, Nat.card_congr rootHEquivRootA7]
  exact rootCount_A7

/-- Reduction of the `GramC4_22` root count to `GramV4_167` via the explicit isometry. -/
noncomputable def rootV4EquivRootC4 :
    {x : Fin 8 → ℤ // bilin GramV4_167 x x = 2} ≃
      {x : Fin 8 → ℤ // bilin GramC4_22 x x = 2} where
  toFun x := ⟨a7Equiv x.1, by
    rw [a7Equiv_isometry]; exact x.2⟩
  invFun x := ⟨a7Equiv.symm x.1, by
    have h := a7Equiv_isometry (a7Equiv.symm x.1) (a7Equiv.symm x.1)
    rw [a7Equiv.apply_symm_apply] at h
    rw [← h]; exact x.2⟩
  left_inv x := by
    apply Subtype.ext
    exact a7Equiv.symm_apply_apply x.1
  right_inv x := by
    apply Subtype.ext
    exact a7Equiv.apply_symm_apply x.1

theorem rootCount_GramC4_22 :
    Nat.card {x : Fin 8 → ℤ // bilin GramC4_22 x x = 2} = 56 := by
  rw [← Nat.card_congr rootV4EquivRootC4]
  exact rootCount_GramV4_167

end PaperB.E8Idx4Roots

namespace PaperB.E8Idx4Roots

/-! ## Positive definiteness of the quadratic forms -/

/-- The real quadratic form attached to an integral Gram matrix. -/
noncomputable def qform {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (G i j : ℝ) * x i * x j

/-- Positive definiteness over `ℝ`. -/
def PosDef (G : Matrix (Fin 8) (Fin 8) ℤ) : Prop :=
  ∀ x : Fin 8 → ℝ, x ≠ 0 → 0 < qform G x

lemma sum_sq_eq_zero_of_sum_eq_zero {n : ℕ} (f : Fin n → ℝ)
    (h : ∑ i, (f i) ^ 2 = 0) : ∀ i, f i = 0 := by
  intro i
  have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin n => (f j) ^ 2)
    (Finset.mem_univ i)
  rw [h] at hsplit
  have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i, (f j) ^ 2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg (f j))
  have hi : (f i) ^ 2 = 0 := by
    have := sq_nonneg (f i)
    linarith
  exact sq_eq_zero_iff.mp hi

lemma qform_A7_eq (z : Fin 7 → ℝ) :
    qform A7 z =
      (z 0) ^ 2 + (z 1 - z 0) ^ 2 + (z 2 - z 1) ^ 2 + (z 3 - z 2) ^ 2
        + (z 4 - z 3) ^ 2 + (z 5 - z 4) ^ 2 + (z 6 - z 5) ^ 2 + (z 6) ^ 2 := by
  simp [qform, A7, Fin.sum_univ_seven]
  try ring

lemma qform_A7_nonneg (z : Fin 7 → ℝ) : 0 ≤ qform A7 z := by
  rw [qform_A7_eq]
  positivity

/-- Sum-of-squares identity for `GramV4_167`: `4 q(x)` is a sum of squares. -/
lemma GramV4_form_eq (x : Fin 8 → ℝ) :
    4 * qform GramV4_167 x =
      (x 2) ^ 2 + (2 * x 7 - x 2) ^ 2 + (2 * x 6 - 2 * x 7 - x 2) ^ 2
        + (2 * x 5 - 2 * x 6 - x 2) ^ 2 + (2 * x 4 - 2 * x 5 - x 2) ^ 2
        + (2 * x 3 - 2 * x 4 - x 2) ^ 2 + (2 * x 1 - 2 * x 3 + 3 * x 2) ^ 2
        + (2 * x 1 - 3 * x 2) ^ 2 + 8 * (-2 * x 0 + x 2) ^ 2 := by
  simp [qform, GramV4_167, Fin.sum_univ_eight]
  try ring

lemma GramV4_posDef : PosDef GramV4_167 := by
  intro x hx
  suffices h : 0 < 4 * qform GramV4_167 x by nlinarith
  rw [GramV4_form_eq]
  -- the right-hand side is a sum of squares, and is nonzero when x ≠ 0
  let f : Fin 8 → ℝ := ![
    x 2, 2 * x 7 - x 2, 2 * x 6 - 2 * x 7 - x 2, 2 * x 5 - 2 * x 6 - x 2,
    2 * x 4 - 2 * x 5 - x 2, 2 * x 3 - 2 * x 4 - x 2,
    2 * x 1 - 2 * x 3 + 3 * x 2, 2 * x 1 - 3 * x 2]
  have hsum : (x 2) ^ 2 + (2 * x 7 - x 2) ^ 2 + (2 * x 6 - 2 * x 7 - x 2) ^ 2
        + (2 * x 5 - 2 * x 6 - x 2) ^ 2 + (2 * x 4 - 2 * x 5 - x 2) ^ 2
        + (2 * x 3 - 2 * x 4 - x 2) ^ 2 + (2 * x 1 - 2 * x 3 + 3 * x 2) ^ 2
        + (2 * x 1 - 3 * x 2) ^ 2
      = ∑ i : Fin 8, (f i) ^ 2 := by
    simp [f, Fin.sum_univ_eight]
    try ring
  rw [hsum]
  have hnonneg : 0 ≤ ∑ i : Fin 8, (f i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (f i))
  have hk_nonneg : 0 ≤ 8 * (-2 * x 0 + x 2) ^ 2 := by positivity
  have hne : (∑ i : Fin 8, (f i) ^ 2) + 8 * (-2 * x 0 + x 2) ^ 2 ≠ 0 := by
    intro hzero
    have hsum0 : ∑ i : Fin 8, (f i) ^ 2 = 0 := by linarith
    have hk0 : 8 * (-2 * x 0 + x 2) ^ 2 = 0 := by linarith
    have hf := sum_sq_eq_zero_of_sum_eq_zero f hsum0
    have hx2 : x 2 = 0 := by simpa [f] using hf 0
    have hx7 : x 7 = 0 := by
      have := hf 1; simp [f, hx2] at this; linarith
    have hx6 : x 6 = 0 := by
      have := hf 2; simp [f, hx2, hx7] at this; linarith
    have hx5 : x 5 = 0 := by
      have := hf 3; simp [f, hx2, hx6] at this; linarith
    have hx4 : x 4 = 0 := by
      have := hf 4; simp [f, hx2, hx5] at this; linarith
    have hx3 : x 3 = 0 := by
      have := hf 5; simp [f, hx2, hx4] at this; linarith
    have hx1 : x 1 = 0 := by
      have := hf 6; simp [f, hx2, hx3] at this; linarith
    have hx0 : x 0 = 0 := by
      have : (-2 * x 0 + x 2) ^ 2 = 0 := by linarith
      have := sq_eq_zero_iff.mp this
      linarith
    apply hx
    funext i
    fin_cases i <;> simp [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7]
  have := lt_of_le_of_ne (by linarith) (Ne.symm hne)
  linarith

end PaperB.E8Idx4Roots

namespace PaperB.E8Idx4Roots

/-! ## Congruence of quadratic forms and positivity of the remaining Gram matrices -/

lemma mapMat_mul (A B : Matrix (Fin 8) (Fin 8) ℤ) :
    (A * B).map (Int.cast : ℤ → ℝ) =
      A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply]
  push_cast
  rfl

lemma mapMat_transpose (A : Matrix (Fin 8) (Fin 8) ℤ) :
    Aᵀ.map (Int.cast : ℤ → ℝ) = (A.map (Int.cast : ℤ → ℝ))ᵀ := by
  ext i j
  rfl

lemma mapMat_one :
    (1 : Matrix (Fin 8) (Fin 8) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma qform_eq_dot (G : Matrix (Fin 8) (Fin 8) ℤ) (x : Fin 8 → ℝ) :
    qform G x = x ⬝ᵥ ((G.map (Int.cast : ℤ → ℝ)) *ᵥ x) := by
  simp only [qform, dotProduct, Matrix.mulVec, Matrix.map_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  try ring

lemma qform_mul (G M : Matrix (Fin 8) (Fin 8) ℤ) (x : Fin 8 → ℝ) :
    qform (Mᵀ * G * M) x = qform G (M.map (Int.cast : ℤ → ℝ) *ᵥ x) := by
  rw [qform_eq_dot, qform_eq_dot]
  have hmap : (Mᵀ * G * M).map (Int.cast : ℤ → ℝ) =
      (M.map (Int.cast : ℤ → ℝ))ᵀ * (G.map (Int.cast : ℤ → ℝ)) *
        M.map (Int.cast : ℤ → ℝ) := by
    rw [mapMat_mul, mapMat_mul, mapMat_transpose]
  rw [hmap]
  set A : Matrix (Fin 8) (Fin 8) ℝ := M.map (Int.cast : ℤ → ℝ)
  calc x ⬝ᵥ ((Aᵀ * (G.map (Int.cast : ℤ → ℝ)) * A) *ᵥ x)
      = x ⬝ᵥ (Aᵀ *ᵥ ((G.map (Int.cast : ℤ → ℝ)) *ᵥ (A *ᵥ x))) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = (x ᵥ* Aᵀ) ⬝ᵥ ((G.map (Int.cast : ℤ → ℝ)) *ᵥ (A *ᵥ x)) := by
        rw [Matrix.dotProduct_mulVec]
    _ = (A *ᵥ x) ⬝ᵥ ((G.map (Int.cast : ℤ → ℝ)) *ᵥ (A *ᵥ x)) := by
        have hvec : x ᵥ* Aᵀ = A *ᵥ x := by
          funext i
          simp only [Matrix.vecMul, Matrix.mulVec, Matrix.transpose_apply]
          exact dotProduct_comm _ _
        rw [hvec]

lemma GramC4_posDef : PosDef GramC4_22 := by
  intro x hx
  have hq : qform GramC4_22 x =
      qform GramV4_167 ((Qiso.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ x) := by
    have h := qform_mul GramV4_167 Qisoᵀ x
    simp only [Matrix.transpose_transpose] at h
    rw [Qiso_Gram] at h
    rw [mapMat_transpose] at h
    exact h
  have hmapQ : (Qiso.map (Int.cast : ℤ → ℝ)) * (QisoInv.map (Int.cast : ℤ → ℝ)) = 1 := by
    rw [← mapMat_mul, Qiso_mul_inv, mapMat_one]
  have hmapQ' : (QisoInv.map (Int.cast : ℤ → ℝ)) * (Qiso.map (Int.cast : ℤ → ℝ)) = 1 := by
    rw [← mapMat_mul, QisoInv_mul, mapMat_one]
  have hne : (Qiso.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ x ≠ 0 := by
    intro hzero
    have hxeq : x = (QisoInv.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ
        ((Qiso.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ x) := by
      rw [Matrix.mulVec_mulVec]
      have hone : (QisoInv.map (Int.cast : ℤ → ℝ))ᵀ *
          (Qiso.map (Int.cast : ℤ → ℝ))ᵀ = 1 := by
        rw [← Matrix.transpose_mul, hmapQ, Matrix.transpose_one]
      rw [hone, Matrix.one_mulVec]
    simp [hzero] at hxeq
    exact hx hxeq
  rw [hq]
  exact GramV4_posDef _ hne

lemma BasisV4_map_transpose_mulVec (x : Fin 8 → ℝ) :
    (BasisV4_167.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ x =
      fun i => if i = 0 ∨ i = 2 then 2 * x i else x i := by
  funext i
  fin_cases i <;>
    simp [BasisV4_167, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
      Fin.sum_univ_eight]

lemma E8Gram_posDef : PosDef E8Gram := by
  have hq : ∀ x : Fin 8 → ℝ,
      qform GramV4_167 x =
        qform E8Gram ((BasisV4_167.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ x) := by
    intro x
    have h := qform_mul E8Gram BasisV4_167ᵀ x
    simp only [Matrix.transpose_transpose] at h
    rw [GramV4_eq_basis] at h
    rw [mapMat_transpose] at h
    exact h
  intro u hu
  let x : Fin 8 → ℝ := fun i => if i = 0 ∨ i = 2 then u i / 2 else u i
  have hBx : (BasisV4_167.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ x = u := by
    rw [BasisV4_map_transpose_mulVec]
    funext i
    fin_cases i <;> simp [x] <;> ring
  have hx0 : x ≠ 0 := by
    intro hx0
    apply hu
    rw [← hBx, hx0]
    simp
  rw [← hBx, ← hq x]
  exact GramV4_posDef x hx0

end PaperB.E8Idx4Roots

#print axioms PaperB.E8Idx4Roots.E8Gram_det
#print axioms PaperB.E8Idx4Roots.GramV4_det
#print axioms PaperB.E8Idx4Roots.GramC4_det
#print axioms PaperB.E8Idx4Roots.E8Gram_posDef
#print axioms PaperB.E8Idx4Roots.GramV4_posDef
#print axioms PaperB.E8Idx4Roots.GramC4_posDef
#print axioms PaperB.E8Idx4Roots.rootCount_A7
#print axioms PaperB.E8Idx4Roots.rootCount_GramV4_167
#print axioms PaperB.E8Idx4Roots.rootCount_GramC4_22
#print axioms PaperB.E8Idx4Roots.H_form_eq
#print axioms PaperB.E8Idx4Roots.GramV4_form_eq
