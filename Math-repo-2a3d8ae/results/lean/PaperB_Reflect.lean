import Mathlib

/-!
  Verified finite-computation engine for Paper B ("Splitting the Aut-lift for even lattices").

  For a symmetric integral Gram matrix `G` of size `n`, we define
  * `qform G v = vᵀ G v`;
  * `rootVecs n B G`: the root vectors of norm `2` in the box `[-B,B]^n`;
  * `autBox n B G`: the candidate isometry matrices, encoded by their columns
    `C : Fin n → Fin n → ℤ` (the `j`-th column is `C j`), whose columns lie in
    the box `[-B,B]^n` and satisfy `qform G (C j) = G j j`, filtered by
    `(ofCols C)ᵀ G (ofCols C) = G`.

  We prove soundness and completeness of these enumerations (under an explicit
  box bound hypothesis), and then certify the root counts and full isometry-group
  orders of the ADE root lattices `A₁`, `A₁²`, `A₂`, `A₁⊕A₂`, `A₃` by kernel
  reduction (`decide`), with no native evaluation.

  These root lattices are the ADE building blocks used throughout Paper B
  (§5.2, §7, §8); the present file is a reusable verified computation layer,
  not a restatement of any numbered theorem of the paper.
-/

open Matrix BigOperators

namespace PaperB.Reflect

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

/-! ## Quadratic forms, the box, and root enumeration -/

/-- The quadratic form `v ↦ vᵀ G v` attached to a Gram matrix `G`. -/
def qform {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) : ℤ :=
  v ⬝ᵥ (G *ᵥ v)

/-- Expansion of `qform` as a double sum. -/
lemma qform_apply {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) :
    qform G v = ∑ i, ∑ j, v i * G i j * v j := by
  simp only [qform, dotProduct, mulVec]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A computable finset of integers in `[-B, B]`. -/
def zBox (B : ℕ) : Finset ℤ :=
  (Finset.range (2 * B + 1)).image (fun k : ℕ => (k : ℤ) - (B : ℤ))

lemma mem_zBox {B : ℕ} {x : ℤ} : x ∈ zBox B ↔ -(B : ℤ) ≤ x ∧ x ≤ B := by
  rw [zBox, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    omega
  · intro hx
    have h1 : 0 ≤ x + B := by omega
    have h2 : ((x + B).toNat : ℤ) = x + B := Int.toNat_of_nonneg h1
    refine ⟨(x + B).toNat, ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    · omega

/-- The integer box `[-B, B]^n`. -/
def intBox (n B : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ : Fin n => zBox B)

@[simp] lemma mem_intBox {n B : ℕ} {v : Fin n → ℤ} :
    v ∈ intBox n B ↔ ∀ i, -(B : ℤ) ≤ v i ∧ v i ≤ B := by
  simp [intBox, mem_zBox]

lemma sq_le_two_int {x : ℤ} (h : x ^ 2 ≤ 2) : -1 ≤ x ∧ x ≤ 1 := by
  constructor
  · by_contra hx
    have hx2 : x ≤ -2 := by omega
    nlinarith [sq_nonneg (x + 2)]
  · by_contra hx
    have hx2 : 2 ≤ x := by omega
    nlinarith [sq_nonneg (x - 2)]

lemma sq_le_four_int {x : ℤ} (h : x ^ 2 ≤ 4) : -2 ≤ x ∧ x ≤ 2 := by
  constructor
  · by_contra hx
    have hx3 : x ≤ -3 := by omega
    nlinarith [sq_nonneg (x + 3)]
  · by_contra hx
    have hx3 : 3 ≤ x := by omega
    nlinarith [sq_nonneg (x - 3)]

/-- Root vectors of norm `2` in the box `[-B,B]^n`. -/
def rootVecs (n B : ℕ) (G : Matrix (Fin n) (Fin n) ℤ) : Finset (Fin n → ℤ) :=
  (intBox n B).filter (fun v => v ≠ 0 ∧ qform G v = 2)

lemma mem_rootVecs {n B : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} {v : Fin n → ℤ} :
    v ∈ rootVecs n B G ↔
      v ≠ 0 ∧ qform G v = 2 ∧ ∀ i, -(B : ℤ) ≤ v i ∧ v i ≤ B := by
  rw [rootVecs, Finset.mem_filter, mem_intBox]
  tauto

theorem rootVecs_sound {n B : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} {v : Fin n → ℤ}
    (hv : v ∈ rootVecs n B G) : v ≠ 0 ∧ qform G v = 2 := by
  have h := mem_rootVecs.mp hv
  exact ⟨h.1, h.2.1⟩

/-- The per-coordinate box bound extracted from a lower bound
`∑ v_i² ≤ 2 · qform G v` on the norm `2` vectors. -/
lemma bound_of_two_mul {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
    (hlb : ∀ v : Fin n → ℤ, (∑ i, (v i) ^ 2) ≤ 2 * qform G v)
    {v : Fin n → ℤ} (hv : qform G v = 2) (i : Fin n) :
    -(2 : ℤ) ≤ v i ∧ v i ≤ 2 := by
  have hsum : (∑ j, (v j) ^ 2) ≤ 4 := by
    have h := hlb v
    omega
  have hsingle : (v i) ^ 2 ≤ 4 := by
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (v j) ^ 2 :=
      fun j _ => sq_nonneg _
    have hle : (v i) ^ 2 ≤ ∑ j, (v j) ^ 2 := by
      simpa using Finset.single_le_sum hnonneg (Finset.mem_univ i)
    omega
  exact sq_le_four_int hsingle

theorem rootVecs_complete {n B : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
    (hbound : ∀ v : Fin n → ℤ, qform G v = 2 → ∀ i, -(B : ℤ) ≤ v i ∧ v i ≤ B)
    {v : Fin n → ℤ} (hv0 : v ≠ 0) (hv : qform G v = 2) : v ∈ rootVecs n B G := by
  rw [mem_rootVecs]
  exact ⟨hv0, hv, hbound v hv⟩

/-! ## Enumeration of isometry matrices -/

/-- Candidate columns: vectors in the box whose norm equals `G j j`. -/
def colVecs (n B : ℕ) (G : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) : Finset (Fin n → ℤ) :=
  (intBox n B).filter (fun v => qform G v = G j j)

/-- Matrices encoded by their columns: `C j` is the `j`-th column. -/
def matBox (n B : ℕ) (G : Matrix (Fin n) (Fin n) ℤ) : Finset (Fin n → Fin n → ℤ) :=
  Fintype.piFinset (fun j : Fin n => colVecs n B G j)

/-- The matrix whose columns are the entries of `C`. -/
def ofCols {n : ℕ} (C : Fin n → Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of (fun i j => C j i)

@[simp] lemma ofCols_apply {n : ℕ} (C : Fin n → Fin n → ℤ) (i j : Fin n) :
    ofCols C i j = C j i := rfl

lemma ofCols_cols {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    ofCols (fun j i => M i j) = M := by
  ext i j
  rfl

/-- The isometry candidates satisfying `(ofCols C)ᵀ G (ofCols C) = G`. -/
def autBox (n B : ℕ) (G : Matrix (Fin n) (Fin n) ℤ) : Finset (Fin n → Fin n → ℤ) :=
  (matBox n B G).filter (fun C => (ofCols C)ᵀ * G * ofCols C = G)

/-- The `j`-th diagonal entry of `Mᵀ G M` is the norm of the `j`-th column of `M`. -/
lemma qform_col {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (M : Matrix (Fin n) (Fin n) ℤ)
    (j : Fin n) :
    qform G (fun i => M i j) = (Mᵀ * G * M) j j := by
  simp only [qform, dotProduct, mulVec, Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Soundness of the isometry enumeration: every member is an isometry. -/
theorem autBox_sound {n B : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
    {C : Fin n → Fin n → ℤ} (hC : C ∈ autBox n B G) :
    (ofCols C)ᵀ * G * ofCols C = G :=
  (Finset.mem_filter.mp hC).2

/-- Completeness of the isometry enumeration under the box bound on norm-`2` vectors
and with all diagonal entries of `G` equal to `2`. -/
theorem autBox_complete {n B : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
    (hdiag : ∀ j, G j j = 2)
    (hbound : ∀ v : Fin n → ℤ, qform G v = 2 → ∀ i, -(B : ℤ) ≤ v i ∧ v i ≤ B)
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : Mᵀ * G * M = G) :
    ∃ C ∈ autBox n B G, ofCols C = M := by
  refine ⟨fun j i => M i j, ?_, ofCols_cols M⟩
  rw [autBox, Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · rw [matBox, Fintype.mem_piFinset]
    intro j
    rw [colVecs, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [mem_intBox]
      refine hbound (fun i => M i j) ?_
      rw [qform_col G M j, hM, hdiag j]
    · rw [qform_col G M j, hM]
  · rw [ofCols_cols, hM]

/-! ## The ADE Gram matrices -/

/-- `A₁`: Gram matrix `(2)`. -/
def GramA1 : Matrix (Fin 1) (Fin 1) ℤ := !![2]

/-- `A₂`: Cartan matrix `[[2,-1],[-1,2]]`. -/
def GramA2 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]

/-- `A₁² = ⟨2⟩ ⊥ ⟨2⟩`. -/
def GramA1sq : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; 0, 2]

/-- `A₃`: Cartan matrix of `A₃`. -/
def GramA3 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2, -1, 0; -1, 2, -1; 0, -1, 2]

/-- `A₁ ⊕ A₂`. -/
def GramA1A2 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2, 0, 0; 0, 2, -1; 0, -1, 2]

/-! ## Diagonal entries and lower bounds `∑ v_i² ≤ 2 · qform G v` -/

lemma A1_diag : ∀ j : Fin 1, GramA1 j j = 2 := by
  intro j; fin_cases j; rfl

lemma A2_diag : ∀ j : Fin 2, GramA2 j j = 2 := by
  intro j; fin_cases j <;> rfl

lemma A1sq_diag : ∀ j : Fin 2, GramA1sq j j = 2 := by
  intro j; fin_cases j <;> rfl

lemma A3_diag : ∀ j : Fin 3, GramA3 j j = 2 := by
  intro j; fin_cases j <;> rfl

lemma A1A2_diag : ∀ j : Fin 3, GramA1A2 j j = 2 := by
  intro j; fin_cases j <;> rfl

lemma qform_A1 (v : Fin 1 → ℤ) : qform GramA1 v = 2 * v 0 ^ 2 := by
  rw [qform_apply]
  simp [GramA1]
  ring

lemma qform_A2 (v : Fin 2 → ℤ) :
    qform GramA2 v = 2 * v 0 ^ 2 - 2 * v 0 * v 1 + 2 * v 1 ^ 2 := by
  rw [qform_apply]
  simp [GramA2, Fin.sum_univ_two]
  ring

lemma qform_A1sq (v : Fin 2 → ℤ) :
    qform GramA1sq v = 2 * v 0 ^ 2 + 2 * v 1 ^ 2 := by
  rw [qform_apply]
  simp [GramA1sq, Fin.sum_univ_two]
  ring

lemma qform_A3 (v : Fin 3 → ℤ) :
    qform GramA3 v =
      2 * v 0 ^ 2 + 2 * v 1 ^ 2 + 2 * v 2 ^ 2 - 2 * v 0 * v 1 - 2 * v 1 * v 2 := by
  rw [qform_apply]
  simp [GramA3, Fin.sum_univ_three]
  ring

lemma qform_A1A2 (v : Fin 3 → ℤ) :
    qform GramA1A2 v =
      2 * v 0 ^ 2 + 2 * v 1 ^ 2 + 2 * v 2 ^ 2 - 2 * v 1 * v 2 := by
  rw [qform_apply]
  simp [GramA1A2, Fin.sum_univ_three]
  ring

lemma A1_lb (v : Fin 1 → ℤ) : (∑ i, (v i) ^ 2) ≤ 2 * qform GramA1 v := by
  rw [qform_A1]
  simp
  nlinarith [sq_nonneg (v 0)]

lemma A2_lb (v : Fin 2 → ℤ) : (∑ i, (v i) ^ 2) ≤ 2 * qform GramA2 v := by
  rw [qform_A2]
  simp [Fin.sum_univ_two]
  nlinarith [sq_nonneg (3 * v 0 - 2 * v 1), sq_nonneg (v 1)]

lemma A1sq_lb (v : Fin 2 → ℤ) : (∑ i, (v i) ^ 2) ≤ 2 * qform GramA1sq v := by
  rw [qform_A1sq]
  simp [Fin.sum_univ_two]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

lemma A3_lb (v : Fin 3 → ℤ) : (∑ i, (v i) ^ 2) ≤ 2 * qform GramA3 v := by
  rw [qform_A3]
  simp [Fin.sum_univ_three]
  nlinarith [sq_nonneg (3 * v 0 - 2 * v 1), sq_nonneg (5 * v 1 - 6 * v 2),
    sq_nonneg (v 2)]

lemma A1A2_lb (v : Fin 3 → ℤ) : (∑ i, (v i) ^ 2) ≤ 2 * qform GramA1A2 v := by
  rw [qform_A1A2]
  simp [Fin.sum_univ_three]
  nlinarith [sq_nonneg (v 0), sq_nonneg (3 * v 1 - 2 * v 2), sq_nonneg (v 2)]

lemma A1_bound {v : Fin 1 → ℤ} (hv : qform GramA1 v = 2) (i : Fin 1) :
    -(2 : ℤ) ≤ v i ∧ v i ≤ 2 :=
  bound_of_two_mul A1_lb hv i

lemma A2_bound {v : Fin 2 → ℤ} (hv : qform GramA2 v = 2) (i : Fin 2) :
    -(2 : ℤ) ≤ v i ∧ v i ≤ 2 :=
  bound_of_two_mul A2_lb hv i

lemma A1sq_bound {v : Fin 2 → ℤ} (hv : qform GramA1sq v = 2) (i : Fin 2) :
    -(2 : ℤ) ≤ v i ∧ v i ≤ 2 :=
  bound_of_two_mul A1sq_lb hv i

lemma A3_bound {v : Fin 3 → ℤ} (hv : qform GramA3 v = 2) (i : Fin 3) :
    -(2 : ℤ) ≤ v i ∧ v i ≤ 2 :=
  bound_of_two_mul A3_lb hv i

lemma A1A2_bound {v : Fin 3 → ℤ} (hv : qform GramA1A2 v = 2) (i : Fin 3) :
    -(2 : ℤ) ≤ v i ∧ v i ≤ 2 :=
  bound_of_two_mul A1A2_lb hv i

/-! ## Kernel-checked certificates (root counts and full isometry orders) -/

theorem card_roots_A1 : (rootVecs 1 2 GramA1).card = 2 := by decide
theorem card_aut_A1 : (autBox 1 2 GramA1).card = 2 := by decide
theorem card_roots_A2 : (rootVecs 2 2 GramA2).card = 6 := by decide
theorem card_aut_A2 : (autBox 2 2 GramA2).card = 12 := by decide
theorem card_roots_A1sq : (rootVecs 2 2 GramA1sq).card = 4 := by decide
theorem card_aut_A1sq : (autBox 2 2 GramA1sq).card = 8 := by decide
theorem card_roots_A3 : (rootVecs 3 2 GramA3).card = 12 := by decide
theorem card_aut_A3 : (autBox 3 2 GramA3).card = 48 := by decide
theorem card_roots_A1A2 : (rootVecs 3 2 GramA1A2).card = 8 := by decide
theorem card_aut_A1A2 : (autBox 3 2 GramA1A2).card = 24 := by decide

end PaperB.Reflect

#print axioms PaperB.Reflect.mem_intBox
#print axioms PaperB.Reflect.mem_zBox
#print axioms PaperB.Reflect.rootVecs_complete
#print axioms PaperB.Reflect.autBox_complete
#print axioms PaperB.Reflect.card_roots_A1
#print axioms PaperB.Reflect.card_aut_A1
#print axioms PaperB.Reflect.card_roots_A2
#print axioms PaperB.Reflect.card_aut_A2
#print axioms PaperB.Reflect.card_roots_A1sq
#print axioms PaperB.Reflect.card_aut_A1sq
#print axioms PaperB.Reflect.card_roots_A3
#print axioms PaperB.Reflect.card_aut_A3
#print axioms PaperB.Reflect.card_roots_A1A2
#print axioms PaperB.Reflect.card_aut_A1A2
