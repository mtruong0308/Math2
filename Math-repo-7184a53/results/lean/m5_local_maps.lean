/-
  m5: local maps and the positivity structural results
  (entanglement paper, §6; channels paper, §2 and Proposition 2.7).

  Everything is in the real symmetric sector and at finite dimension `2` (a
  single `(1,1)` factor) resp. `2 ⊗ 2`.  That is a choice of witness, not a limit
  of Mathlib: `ℂ` does carry a `PartialOrder` under `open scoped ComplexOrder`,
  so `Matrix.PosSemidef` can be stated over `ℂ`.  The papers' matrices here are
  real, so nothing is lost.

  Conventions, transcribed from `results/lean/krein_ppt_witness.lean` (the
  project's house style) and used unchanged throughout:
  * on a `(1,1)` factor `0 : Fin 2` is `+` and `1 : Fin 2` is `−`,
    `eta11 = diag(1,-1)`;
  * on the product, `eta4 p q = eta11 p.1 q.1 * eta11 p.2 q.2` and
    `kron A B p q = A p.1 q.1 * B p.2 q.2`;
  * `partialTransposeB M (a,b) (a',b') = M (a,b') (a',b)`;
  * a Krein state on a `(1,1)` factor is `D ⪰ 0` with `Tr(η D) = 1`, and its
    `D`-picture is `ρ = η D`.

  Contents (the items of the m5 batch):
  1. `ppt_preserved_local_cp` — Lemma 5.6: the partial transpose on `B`
     commutes with left and right multiplication by operators on the `A`
     factor, hence `M` PPT implies `(X⊗1) M (Xᵀ⊗1)` PPT, also for a Kraus sum.
  2. `local_congruence_action` — Lemma 6.2: for a Krein isometry `B` the
     conjugate `A = η B η` is a Krein isometry and `D ↦ (A⊗1)D(Aᵀ⊗1)` maps
     `D ⪰ 0` to `D' ⪰ 0`; `local_map_D_picture` identifies that congruence as
     the `D`-picture of `ρ ↦ B ρ B^#`.
  3. `boost_is_krein_isometry` — Example 6.5: the boost is a Krein isometry,
     its eigenvalues are `c ± s`, and its explicit image of `diag(2,1)`.
  4. `prop_2_7_gap` — channels Proposition 2.7: the `D`-picture of
     `T(ρ) = η ρᵀ η` is the transpose, `Ψ(B) = Bᵀ`.
-/
import Mathlib

open Matrix

set_option maxHeartbeats 1000000

/-! ## 0. Conventions -/

/-- `η` on a factor of signature `(1,1)`: index `0` is `+`, index `1` is `−`. -/
def eta11 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- `η` on the two factors: `η (a,b) (a',b') = eta11 a a' * eta11 b b'`. -/
def eta4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun p q => eta11 p.1 q.1 * eta11 p.2 q.2

/-- The Kronecker product of two single-factor matrices,
`kron A B (a,b) (a',b') = A a a' * B b b'`. -/
def kron (A B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun p q => A p.1 q.1 * B p.2 q.2

/-- Partial transpose on the second factor:
`Mᵀᴮ (a,b) (a',b') = M (a,b') (a',b)`. -/
def partialTransposeB (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun p q => M (p.1, q.2) (q.1, p.2)

/-- A Krein isometry on a `(1,1)` factor: `Bᵀ η B = η` (the paper's
`B^* η B = η`, with `B` real). -/
def IsKreinIsometry (B : Matrix (Fin 2) (Fin 2) ℝ) : Prop := Bᵀ * eta11 * B = eta11

/-- The Krein conjugate `A = η B η` of Lemma 6.2. -/
def kreinConj (B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ := eta11 * B * eta11

/-- The boost `!![c, -s; -s, c]` of Example 6.5. -/
def boost (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![c, -s; -s, c]

/-- The `η`-transpose `ρ ↦ η ρᵀ η` of channels Proposition 2.7. -/
def kreinTranspose (ρ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  eta11 * ρᵀ * eta11

/-- The `D`-picture of a map `T` on `ρ`-matrices: `Ψ(B) = η T(η B)`. -/
def DPicture (T : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ := eta11 * T (eta11 * B)

/-! ## 1. Elementary identities -/

lemma eta11_transpose : eta11ᵀ = eta11 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eta11]

lemma eta11_mul_self : eta11 * eta11 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eta11, Matrix.mul_apply, Fin.sum_univ_two]

lemma eta4_eq_kron : eta4 = kron eta11 eta11 := rfl

lemma kron_transpose (A B : Matrix (Fin 2) (Fin 2) ℝ) : (kron A B)ᵀ = kron Aᵀ Bᵀ := by
  ext p q
  simp [kron, Matrix.transpose_apply]

lemma conjTranspose_eq_transpose_real {m n : Type*} (A : Matrix m n ℝ) : Aᴴ = Aᵀ := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

lemma conjTranspose_kron (A B : Matrix (Fin 2) (Fin 2) ℝ) : (kron A B)ᴴ = kron Aᵀ Bᵀ := by
  rw [conjTranspose_eq_transpose_real, kron_transpose]

lemma kron_mul_kron (A B C D : Matrix (Fin 2) (Fin 2) ℝ) :
    kron A B * kron C D = kron (A * C) (B * D) := by
  ext p q
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kron, Fin.sum_univ_two]
  ring

lemma kron_one_mul_one (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    kron X 1 * kron Y 1 = kron (X * Y) 1 := by
  rw [kron_mul_kron]
  simp

lemma posSemidef_diag2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  have h : (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![a, b] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h]
  refine Matrix.PosSemidef.diagonal ?_
  intro i
  fin_cases i
  · simpa using ha
  · simpa using hb

/-! ## 2. Item 1: the partial-transpose criterion is preserved by local maps
(entanglement paper, Lemma 5.6) -/

/-- Left multiplication by an `A`-local matrix, in coordinates:
`(kron X 1 * M) p q = ∑ a, X p.1 a * M (a, p.2) q`. -/
lemma kron_one_mul_apply (X : Matrix (Fin 2) (Fin 2) ℝ)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) (p q : Fin 2 × Fin 2) :
    (kron X 1 * M) p q = ∑ a, X p.1 a * M (a, p.2) q := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single p.2]
  · simp [kron]
  · intro b _ hb
    have h : ¬ (p.2 = b) := fun h' => hb h'.symm
    simp [kron, h]
  · intro h
    exact absurd (Finset.mem_univ p.2) h

/-- Right multiplication by an `A`-local matrix, in coordinates:
`(M * kron Y 1) p q = ∑ a, M p (a, q.2) * Y a q.1`. -/
lemma mul_kron_one_apply (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (Y : Matrix (Fin 2) (Fin 2) ℝ) (p q : Fin 2 × Fin 2) :
    (M * kron Y 1) p q = ∑ a, M p (a, q.2) * Y a q.1 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single q.2]
  · simp [kron]
  · intro b _ hb
    simp [kron, hb]
  · intro h
    exact absurd (Finset.mem_univ q.2) h

/-- Lemma 5.6, first identity: transposing on `B` commutes with *left*
multiplication by an operator on the `A` factor. -/
theorem ptB_kron_one_mul (X : Matrix (Fin 2) (Fin 2) ℝ)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    partialTransposeB (kron X 1 * M) = kron X 1 * partialTransposeB M := by
  ext p q
  simp only [partialTransposeB, kron_one_mul_apply]

/-- Lemma 5.6, second identity: transposing on `B` commutes with *right*
multiplication by an operator on the `A` factor (no transpose appears on the
local matrix: the partial transpose is an anti-homomorphism only on its own
factor). -/
theorem ptB_mul_kron_one (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (Y : Matrix (Fin 2) (Fin 2) ℝ) :
    partialTransposeB (M * kron Y 1) = partialTransposeB M * kron Y 1 := by
  ext p q
  simp only [partialTransposeB, mul_kron_one_apply]

/-- **Item 1** (entanglement Lemma 5.6, finite form): the partial transpose on
`B` commutes with the local congruence `M ↦ (X⊗1) M (Xᵀ⊗1)`. -/
theorem ppt_preserved_local_cp (X : Matrix (Fin 2) (Fin 2) ℝ)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    partialTransposeB (kron X 1 * M * kron Xᵀ 1) =
      kron X 1 * partialTransposeB M * kron Xᵀ 1 := by
  rw [ptB_mul_kron_one, ptB_kron_one_mul]

/-- **Item 1, consequence**: a PPT matrix stays PPT under a local congruence,
with no trace condition attached. -/
theorem ppt_image_ppt (X : Matrix (Fin 2) (Fin 2) ℝ)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (hM : (partialTransposeB M).PosSemidef) :
    (partialTransposeB (kron X 1 * M * kron Xᵀ 1)).PosSemidef := by
  rw [ppt_preserved_local_cp]
  have hX : (kron X 1)ᴴ = kron Xᵀ 1 := by
    rw [conjTranspose_kron]
    simp
  have h := hM.mul_mul_conjTranspose_same (kron X 1)
  rwa [hX] at h

/-- The partial transpose is additive: it is a linear map of the entries. -/
lemma partialTransposeB_sum {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    partialTransposeB (∑ i ∈ s, f i) = ∑ i ∈ s, partialTransposeB (f i) := by
  ext p q
  simp [partialTransposeB, Matrix.sum_apply]

/-- **Item 1, in the form of Lemma 5.6 proper**: a Kraus sum of local maps on
the `A` factor preserves PPT. -/
theorem ppt_preserved_local_cp_sum {ι : Type*} (s : Finset ι)
    (X : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (hM : (partialTransposeB M).PosSemidef) :
    (partialTransposeB (∑ i ∈ s, kron (X i) 1 * M * kron (X i)ᵀ 1)).PosSemidef := by
  rw [partialTransposeB_sum]
  exact Matrix.posSemidef_sum s fun i _ => ppt_image_ppt (X i) M hM

/-! ## 3. Item 2: local Krein isometries act by congruences
(entanglement paper, Lemma 6.2) -/

lemma kreinConj_transpose (B : Matrix (Fin 2) (Fin 2) ℝ) :
    (kreinConj B)ᵀ = eta11 * Bᵀ * eta11 := by
  simp only [kreinConj, Matrix.transpose_mul, eta11_transpose]
  noncomm_ring

/-- **Item 2, first half** (Lemma 6.2): the Krein conjugate `A = η B η` of a
Krein isometry is again a Krein isometry, `Aᵀ η A = η`. -/
theorem krein_conj_is_isometry (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : IsKreinIsometry B) :
    IsKreinIsometry (kreinConj B) := by
  have hAη : (kreinConj B)ᵀ * eta11 = eta11 * Bᵀ := by
    rw [kreinConj_transpose]
    rw [show eta11 * Bᵀ * eta11 * eta11 = eta11 * Bᵀ * (eta11 * eta11) from by
      noncomm_ring]
    rw [eta11_mul_self, Matrix.mul_one]
  simp only [IsKreinIsometry] at hB ⊢
  rw [hAη]
  simp only [kreinConj]
  rw [show (eta11 * Bᵀ) * (eta11 * B * eta11) = eta11 * (Bᵀ * eta11 * B) * eta11 from by
    noncomm_ring]
  rw [hB, show eta11 * eta11 * eta11 = eta11 from by rw [eta11_mul_self, Matrix.one_mul]]

/-- A congruence `D ↦ (A⊗1) D (Aᵀ⊗1)` by an arbitrary single-factor matrix
preserves positive semidefiniteness: the isometry hypothesis is not needed for
this half of Lemma 6.2. -/
theorem congruence_posSemidef (A : Matrix (Fin 2) (Fin 2) ℝ)
    (D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) (hD : D.PosSemidef) :
    (kron A 1 * D * kron Aᵀ 1).PosSemidef := by
  have hX : (kron A 1)ᴴ = kron Aᵀ 1 := by
    rw [conjTranspose_kron]
    simp
  have h := hD.mul_mul_conjTranspose_same (kron A 1)
  rwa [hX] at h

/-- **Item 2** (Lemma 6.2, both halves): for a Krein isometry `B` the operator
`A = η B η` is a Krein isometry and the `D`-picture action
`D ↦ (A⊗1) D (Aᵀ⊗1)` maps `D ⪰ 0` to `D' ⪰ 0`. -/
theorem local_congruence_action (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : IsKreinIsometry B)
    (D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) (hD : D.PosSemidef) :
    IsKreinIsometry (kreinConj B) ∧
      (kron (kreinConj B) 1 * D * kron (kreinConj B)ᵀ 1).PosSemidef :=
  ⟨krein_conj_is_isometry B hB, congruence_posSemidef (kreinConj B) D hD⟩

/-- Lemma 6.2's computation: the local map `ρ ↦ B ρ B^#`, with the Krein
adjoint `B^# = η Bᵀ η`, has `D`-picture `D ↦ A D Aᵀ` with `A = η B η`, i.e.
`B (η D) (η Bᵀ η) = η ((A) D Aᵀ)`; equivalently `ρ' = η D'`. -/
theorem local_map_D_picture (B D : Matrix (Fin 2) (Fin 2) ℝ) :
    B * (eta11 * D) * (eta11 * Bᵀ * eta11) = eta11 * (kreinConj B * D * (kreinConj B)ᵀ) := by
  have h1 : eta11 * ((eta11 * B * eta11) * D * (eta11 * Bᵀ * eta11)) =
      (eta11 * eta11) * B * eta11 * D * eta11 * Bᵀ * eta11 := by noncomm_ring
  have h2 : B * (eta11 * D) * (eta11 * Bᵀ * eta11) =
      B * eta11 * D * eta11 * Bᵀ * eta11 := by noncomm_ring
  rw [kreinConj_transpose, kreinConj, h1, eta11_mul_self, Matrix.one_mul, h2]

lemma eta4_trace_local_congruence (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : IsKreinIsometry B)
    (D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    Matrix.trace (eta4 * (kron (kreinConj B) 1 * D * kron (kreinConj B)ᵀ 1)) =
      Matrix.trace (eta4 * D) := by
  have hAtA : (kreinConj B)ᵀ * eta11 * kreinConj B = eta11 := krein_conj_is_isometry B hB
  have hkey : kron (kreinConj B)ᵀ 1 * eta4 * kron (kreinConj B) 1 = eta4 := by
    rw [eta4_eq_kron, kron_mul_kron, kron_mul_kron, hAtA]
    simp
  have hCt : (kron (kreinConj B) 1)ᵀ = kron (kreinConj B)ᵀ 1 := by
    rw [kron_transpose]
    simp
  rw [← hCt]
  calc Matrix.trace (eta4 * (kron (kreinConj B) 1 * D * (kron (kreinConj B) 1)ᵀ))
      = Matrix.trace ((kron (kreinConj B) 1 * D * (kron (kreinConj B) 1)ᵀ) * eta4) := by
        rw [Matrix.trace_mul_comm]
    _ = Matrix.trace ((kron (kreinConj B) 1)ᵀ * eta4 * (kron (kreinConj B) 1 * D)) := by
        rw [← Matrix.trace_mul_cycle]
    _ = Matrix.trace (((kron (kreinConj B) 1)ᵀ * eta4 * kron (kreinConj B) 1) * D) := by
        congr 1
        noncomm_ring
    _ = Matrix.trace (eta4 * D) := by rw [hCt, hkey]

/-- **Item 2, capstone**: a local Krein isometry carries Krein states on the
`(1,1)` factor to Krein states — `D' ⪰ 0` and `Tr(η D') = 1`. (The isometry
hypothesis is what keeps the normalisation; the positivity alone would not.) -/
theorem local_congruence_preserves_krein_state (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : IsKreinIsometry B) (D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (hD : D.PosSemidef) (htr : Matrix.trace (eta4 * D) = 1) :
    (kron (kreinConj B) 1 * D * kron (kreinConj B)ᵀ 1).PosSemidef ∧
      Matrix.trace (eta4 * (kron (kreinConj B) 1 * D * kron (kreinConj B)ᵀ 1)) = 1 :=
  ⟨congruence_posSemidef (kreinConj B) D hD, by rw [eta4_trace_local_congruence B hB, htr]⟩

/-! ## 4. Item 3: the boost of Example 6.5 -/

/-- **Item 3, first part** (Example 6.5): every `B = !![c, -s; -s, c]` with
`c² - s² = 1` is a Krein isometry, `Bᵀ η B = η`. -/
theorem boost_is_krein_isometry (c s : ℝ) (h : c ^ 2 - s ^ 2 = 1) :
    IsKreinIsometry (boost c s) := by
  simp only [IsKreinIsometry, boost, eta11]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [h]

/-- **Item 3, second part** (Example 6.5): the characteristic polynomial of the
boost is `(X - (c+s)) (X - (c-s))`, so its eigenvalues are `c ± s` (for
`c² - s² = 1` these are `3` and `1/3` when `c = 5/3`, `s = 4/3`). -/
theorem boost_charpoly (c s : ℝ) (h : c ^ 2 - s ^ 2 = 1) :
    (boost c s).charpoly =
      (Polynomial.X - Polynomial.C (c + s)) * (Polynomial.X - Polynomial.C (c - s)) := by
  have ht : (boost c s).trace = 2 * c := by
    rw [Matrix.trace_fin_two]
    simp [boost]
    ring
  have hd : (boost c s).det = 1 := by
    rw [Matrix.det_fin_two]
    simp [boost]
    nlinarith [h]
  have hprod : (c + s) * (c - s) = 1 := by nlinarith [h]
  have hC : Polynomial.C (2 : ℝ) * Polynomial.C c =
      Polynomial.C (c + s) + Polynomial.C (c - s) := by
    rw [← Polynomial.C_mul, ← Polynomial.C_add]
    congr 1
    ring
  rw [Matrix.charpoly_fin_two, ht, hd, ← hprod]
  simp only [Polynomial.C_mul]
  rw [hC]
  ring

/-- The eigenvalues of the boost are roots of `B - λ • 1` (the form in which the
spectrum is read off in Example 6.5). -/
theorem boost_eigen (c s : ℝ) (h : c ^ 2 - s ^ 2 = 1) :
    (boost c s - (c + s) • 1).det = 0 ∧ (boost c s - (c - s) • 1).det = 0 ∧
      (c + s) * (c - s) = 1 := by
  refine ⟨?_, ?_, by nlinarith [h]⟩
  · rw [Matrix.det_fin_two]
    simp [boost, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  · rw [Matrix.det_fin_two]
    simp [boost, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]

/-- The triple product for a boost: `A = η B η = !![c, s; s, c]`. -/
theorem boost_kreinConj (c s : ℝ) : kreinConj (boost c s) = !![c, s; s, c] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kreinConj, boost, eta11, Matrix.mul_apply, Fin.sum_univ_two]

/-- For the boost `A = η B η` is symmetric, `Aᵀ = A`; this is why the paper may
write the congruence of Example 6.5 as `A D A` rather than `A D Aᵀ`. -/
theorem boost_kreinConj_symm (c s : ℝ) : (kreinConj (boost c s))ᵀ = kreinConj (boost c s) := by
  rw [boost_kreinConj]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]

/-- Example 6.5: `A = η B η` has the *same* spectrum as `B` (both have trace
`2c` and determinant `c² - s²`), so for `c = 5/3, s = 4/3` its eigenvalues are
again `3` and `1/3`. The equality of characteristic polynomials in fact holds
for every `c, s`; the hypothesis `c² - s² = 1` is kept only because the paper's
statement carries it. -/
theorem boost_kreinConj_charpoly (c s : ℝ) (_h : c ^ 2 - s ^ 2 = 1) :
    (kreinConj (boost c s)).charpoly = (boost c s).charpoly := by
  rw [boost_kreinConj, Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, boost]
  simp [Matrix.trace_fin_two, Matrix.det_fin_two]

/-- **Item 3, third part** (Example 6.5, the numbers): with `c = 5/3`,
`s = 4/3` and `D = diag(2,1)`, the `D`-picture congruence sends `D` to
`(1/3) !![22, 20; 20, 19]`. -/
theorem boost_D_action :
    kreinConj (boost (5 / 3) (4 / 3)) * !![(2 : ℝ), 0; 0, 1] *
        (kreinConj (boost (5 / 3) (4 / 3)))ᵀ = (1 / 3 : ℝ) • !![(22 : ℝ), 20; 20, 19] := by
  rw [boost_kreinConj]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul] <;>
    norm_num

/-- Example 6.5: the image is positive semidefinite (and, being a congruence of
`diag(2,1)` by an invertible matrix, positive definite). -/
theorem boost_D_action_posSemidef : ((1 / 3 : ℝ) • !![(22 : ℝ), 20; 20, 19]).PosSemidef := by
  have hD : (!![(2 : ℝ), 0; 0, 1]).PosSemidef := posSemidef_diag2 (by norm_num) (by norm_num)
  have h := hD.mul_mul_conjTranspose_same (kreinConj (boost (5 / 3) (4 / 3)))
  have hA : (kreinConj (boost (5 / 3) (4 / 3)))ᴴ = (kreinConj (boost (5 / 3) (4 / 3)))ᵀ :=
    conjTranspose_eq_transpose_real _
  rw [hA] at h
  rw [← boost_D_action]
  exact h

/-- Example 6.5: the image has determinant `2`. -/
theorem boost_D_action_det : ((1 / 3 : ℝ) • !![(22 : ℝ), 20; 20, 19]).det = 2 := by
  rw [Matrix.det_fin_two]
  simp [Matrix.smul_apply, smul_eq_mul]
  norm_num

/-- Example 6.5: the image has trace `41/3`. -/
theorem boost_D_action_trace : ((1 / 3 : ℝ) • !![(22 : ℝ), 20; 20, 19]).trace = 41 / 3 := by
  rw [Matrix.trace_fin_two]
  simp [Matrix.smul_apply, smul_eq_mul]
  norm_num

/-- Example 6.5's spectrum: `(41 ± √1609)/6` are eigenvalues of the image. -/
theorem boost_D_action_eigen :
    (((1 / 3 : ℝ) • !![(22 : ℝ), 20; 20, 19]) - ((41 + Real.sqrt 1609) / 6) • 1).det = 0 ∧
    (((1 / 3 : ℝ) • !![(22 : ℝ), 20; 20, 19]) - ((41 - Real.sqrt 1609) / 6) • 1).det = 0 := by
  have hs : Real.sqrt 1609 ^ 2 = 1609 := Real.sq_sqrt (by norm_num)
  constructor <;>
  · rw [Matrix.det_fin_two]
    simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    nlinarith [hs]

/-- Example 6.5: the image is still a Krein state on the factor,
`Tr(η A D A) = 1`. -/
theorem boost_D_action_eta_trace :
    Matrix.trace (eta11 * ((1 / 3 : ℝ) • !![(22 : ℝ), 20; 20, 19])) = 1 := by
  rw [Matrix.trace_fin_two]
  simp [eta11, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]
  norm_num

/-! ## 5. Item 4: the transpose map and its `D`-picture
(channels paper, Proposition 2.7) -/

/-- **Item 4** (channels Proposition 2.7): for `T(ρ) = η ρᵀ η` the `D`-picture
`Ψ(B) = η T(η B)` is the transpose, `Ψ(B) = Bᵀ`. -/
theorem prop_2_7_gap (B : Matrix (Fin 2) (Fin 2) ℝ) :
    DPicture kreinTranspose B = Bᵀ := by
  simp only [DPicture, kreinTranspose, Matrix.transpose_mul, eta11_transpose]
  rw [show eta11 * (eta11 * (Bᵀ * eta11) * eta11) = (eta11 * eta11) * Bᵀ * (eta11 * eta11) from by
    noncomm_ring]
  rw [eta11_mul_self, Matrix.one_mul, Matrix.mul_one]

/-- Proposition 2.7, positivity half: `Ψ` is positive, `B ⪰ 0 ⟹ Ψ(B) ⪰ 0`. -/
theorem prop_2_7_positive (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.PosSemidef) :
    (DPicture kreinTranspose B).PosSemidef := by
  rw [prop_2_7_gap]
  exact hB.transpose

/-- Proposition 2.7, `η`-positivity of `T` itself: if `ρ = η D` with `D ⪰ 0`
then `η T(ρ) = Dᵀ ⪰ 0`. -/
theorem prop_2_7_eta_positive (D : Matrix (Fin 2) (Fin 2) ℝ) (hD : D.PosSemidef) :
    (eta11 * kreinTranspose (eta11 * D)).PosSemidef := by
  have h : eta11 * kreinTranspose (eta11 * D) = DPicture kreinTranspose D := rfl
  rw [h, prop_2_7_gap]
  exact hD.transpose

/-! ## 5b. Proposition 2.7, second half: the transpose is positive but not
completely positive -/

/-- The partial transpose on `B` is `id ⊗ (·)ᵀ` on product matrices; this is the
identification `id ⊗ Ψ_T = partialTransposeB` used by Proposition 2.7. -/
lemma ptB_kron (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    partialTransposeB (kron A B) = kron A Bᵀ := by
  ext p q
  simp [partialTransposeB, kron, Matrix.transpose_apply]

/-- The unnormalised maximally entangled vector `Ω(a,b) = [a = b]`. -/
def omega : Fin 2 × Fin 2 → ℝ := fun p => if p.1 = p.2 then 1 else 0

/-- The maximally entangled projection `½ Σ_{i,j} |ii⟩⟨jj| = ½ |Ω⟩⟨Ω|`. -/
noncomputable def bellProj : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  (1 / 2 : ℝ) • Matrix.vecMulVec omega omega

lemma bellProj_apply (p q : Fin 2 × Fin 2) :
    bellProj p q = (1 / 2 : ℝ) * (if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0) := by
  simp only [bellProj, Matrix.smul_apply, Matrix.vecMulVec, Matrix.of_apply, omega,
    smul_eq_mul]
  by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;> simp [hp, hq]

lemma bellProj_posSemidef : bellProj.PosSemidef := by
  have h : bellProj = (1 / 2 : ℝ) • Matrix.vecMulVec omega omega := rfl
  rw [h]
  have hbase : (Matrix.vecMulVec omega omega).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (R := ℝ) omega
  exact Matrix.PosSemidef.smul hbase (by norm_num)

/-- The antisymmetric vector `e₀₁ − e₁₀`: the negative eigenvector of the
partial transpose of the maximally entangled projection. -/
def epsVec : Fin 2 × Fin 2 → ℝ :=
  fun p => if p = ((0, 1) : Fin 2 × Fin 2) then 1
    else if p = ((1, 0) : Fin 2 × Fin 2) then -1 else 0

/-- The quadratic form of `(½|Ω⟩⟨Ω|)^{T_B}` on `e₀₁ − e₁₀` equals `−1`. -/
lemma epsVec_quadform :
    epsVec ⬝ᵥ (partialTransposeB bellProj *ᵥ epsVec) = -1 := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    partialTransposeB, bellProj_apply, epsVec]
  norm_num

/-- **Proposition 2.7, second half** (the Krein gap): `Ψ(B) = Bᵀ` is positive
but not completely positive — the partial transpose of a positive semidefinite
matrix on `2 ⊗ 2` need not be positive semidefinite, the maximally entangled
projection being the witness. Hence `T(ρ) = η ρᵀ η` is `η`-positive and not
`η`-completely positive, and the positivity gap for the indefinite metric is the
ordinary one. -/
theorem prop_2_7_not_completely_positive :
    ∃ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ,
      M.PosSemidef ∧ ¬ (partialTransposeB M).PosSemidef := by
  refine ⟨bellProj, bellProj_posSemidef, ?_⟩
  intro h
  have hnn : 0 ≤ star epsVec ⬝ᵥ (partialTransposeB bellProj *ᵥ epsVec) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 epsVec
  rw [show star epsVec = epsVec from by funext i; simp] at hnn
  rw [epsVec_quadform] at hnn
  norm_num at hnn

/-! ## 6. Axiom audit -/

#print axioms eta11_transpose
#print axioms eta11_mul_self
#print axioms eta4_eq_kron
#print axioms kron_transpose
#print axioms conjTranspose_eq_transpose_real
#print axioms conjTranspose_kron
#print axioms kron_mul_kron
#print axioms kron_one_mul_one
#print axioms posSemidef_diag2
#print axioms kron_one_mul_apply
#print axioms mul_kron_one_apply
#print axioms ptB_kron_one_mul
#print axioms ptB_mul_kron_one
#print axioms ppt_preserved_local_cp
#print axioms ppt_image_ppt
#print axioms partialTransposeB_sum
#print axioms ppt_preserved_local_cp_sum
#print axioms kreinConj_transpose
#print axioms krein_conj_is_isometry
#print axioms congruence_posSemidef
#print axioms local_congruence_action
#print axioms local_map_D_picture
#print axioms eta4_trace_local_congruence
#print axioms local_congruence_preserves_krein_state
#print axioms boost_is_krein_isometry
#print axioms boost_charpoly
#print axioms boost_eigen
#print axioms boost_kreinConj
#print axioms boost_kreinConj_symm
#print axioms boost_kreinConj_charpoly
#print axioms boost_D_action
#print axioms boost_D_action_posSemidef
#print axioms boost_D_action_det
#print axioms boost_D_action_trace
#print axioms boost_D_action_eigen
#print axioms boost_D_action_eta_trace
#print axioms prop_2_7_gap
#print axioms prop_2_7_positive
#print axioms prop_2_7_eta_positive
#print axioms ptB_kron
#print axioms bellProj_apply
#print axioms bellProj_posSemidef
#print axioms epsVec_quadform
#print axioms prop_2_7_not_completely_positive
