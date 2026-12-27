/-
  Machine-checked finite-dimensional core of paper E, Theorem 3.2:
  *PPT is not sufficient for η-separability in 2 ⊗ 2*.

  Everything is stated in the **real symmetric sector**, a choice of witness: `ℂ`
  does carry a `PartialOrder` under `open scoped ComplexOrder`, so
  `Matrix.PosSemidef` can be stated over `ℂ`.  The witness of the paper is a
  diagonal real matrix, so nothing is lost for it.

  Notational conventions (matching the paper): on a single factor of signature
  `(1,1)` the index `0 : Fin 2` is `+` and `1 : Fin 2` is `−`; `η = eta11 ⊗ eta11`
  on the two factors; a *Krein state* satisfies `trace (η * D) = 1`, and on a
  factor of signature `(1,1)` paper E (Corollary 2.3) gives `1 ≤ D_{++}` for such
  a state.  That single-factor bound is a hypothesis of `no_separable_half` and is
  also reproved here (`krein_margin_entry`) so that `no_separable_half_of_krein`
  needs no unproved input.
-/
import Mathlib

open Matrix

/-- `η` on a factor of signature `(1,1)`: index `0` is `+`, index `1` is `−`. -/
def eta11 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- `η` on the two factors: the Kronecker product of `eta11` with itself,
`η (a,b) (a',b') = eta11 a a' * eta11 b b'`. -/
def eta4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun p q => eta11 p.1 q.1 * eta11 p.2 q.2

/-- The Kronecker product of two single-factor matrices,
`kron A B (a,b) (a',b') = A a a' * B b b'`. -/
def kron (A B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun p q => A p.1 q.1 * B p.2 q.2

/-- The diagonal profile of the witness: `1/2` at `(+,+)` and `(−,−)`, `0` elsewhere. -/
noncomputable def dw : Fin 2 × Fin 2 → ℝ :=
  fun p => if p = ((0, 0) : Fin 2 × Fin 2) ∨ p = ((1, 1) : Fin 2 × Fin 2) then 1 / 2 else 0

/-- The diagonal witness `Dw = ½|e₊e₊⟩⟨e₊e₊| + ½|e₋e₋⟩⟨e₋e₋|`. -/
noncomputable def Dw : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := Matrix.diagonal dw

lemma eta11_apply (a a' : Fin 2) :
    eta11 a a' = if a = a' then (if a = 0 then (1 : ℝ) else -1) else 0 := by
  fin_cases a <;> fin_cases a' <;> simp [eta11]

lemma eta4_diag :
    eta4 = Matrix.diagonal (fun p : Fin 2 × Fin 2 => eta11 p.1 p.1 * eta11 p.2 p.2) := by
  ext p q
  rcases p with ⟨a, b⟩
  rcases q with ⟨a', b'⟩
  simp only [eta4, Matrix.diagonal_apply, eta11_apply]
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [h1, h2]

/-- The entries of `Dw`: diagonal, with `1/2` exactly at `(+,+)` and `(−,−)`. -/
lemma Dw_apply (p q : Fin 2 × Fin 2) : Dw p q = if p = q then dw p else 0 := by
  simp [Dw, Matrix.diagonal_apply]

lemma dw_zero_zero : dw ((0, 0) : Fin 2 × Fin 2) = 1 / 2 := by simp [dw]
lemma dw_one_one : dw ((1, 1) : Fin 2 × Fin 2) = 1 / 2 := by simp [dw]
lemma dw_zero_one : dw ((0, 1) : Fin 2 × Fin 2) = 0 := by simp [dw]
lemma dw_one_zero : dw ((1, 0) : Fin 2 × Fin 2) = 0 := by simp [dw]

/-- The witness entry by entry: `1/2` at `(+,+)` and `(−,−)`, `0` at the other two
modes and off the diagonal. -/
theorem Dw_entries :
    Dw ((0, 0) : Fin 2 × Fin 2) ((0, 0) : Fin 2 × Fin 2) = 1 / 2 ∧
    Dw ((1, 1) : Fin 2 × Fin 2) ((1, 1) : Fin 2 × Fin 2) = 1 / 2 ∧
    Dw ((0, 1) : Fin 2 × Fin 2) ((0, 1) : Fin 2 × Fin 2) = 0 ∧
    Dw ((1, 0) : Fin 2 × Fin 2) ((1, 0) : Fin 2 × Fin 2) = 0 ∧
    Dw ((0, 0) : Fin 2 × Fin 2) ((1, 1) : Fin 2 × Fin 2) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Dw, dw]

/-- **Target 1.** The witness is positive semidefinite. -/
theorem Dw_posSemidef : Dw.PosSemidef := by
  rw [Dw]
  apply Matrix.PosSemidef.diagonal
  intro p
  simp only [dw]
  split_ifs <;> norm_num

/-- **Target 2.** The `η`-trace of the witness is `1`: it is a Krein state. -/
theorem Dw_trace_eta : Matrix.trace (eta4 * Dw) = 1 := by
  rw [eta4_diag, Dw, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, eta11, dw]
  norm_num

/-- **Theorem 3.2(i), the second half.** `η` acts as `+1` on `|e₊e₊⟩` and on
`|e₋e₋⟩`, so the state `ρ = η Dw` and its `D`-picture coincide: `D = ηρ = ρ`, which
is what lets the paper write `D` and `ρ` for the same matrix in (i)--(iii). -/
theorem eta4_mul_Dw : eta4 * Dw = Dw := by
  rw [eta4_diag, Dw, Matrix.diagonal_mul_diagonal]
  congr 1
  funext p
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [eta11_apply, dw]

/-- Partial transpose on the second factor:
`Mᵀᴮ (a,b) (a',b') = M (a,b') (a',b)`. -/
def partialTransposeB (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun p q => M (p.1, q.2) (q.1, p.2)

lemma partialTransposeB_involutive (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    partialTransposeB (partialTransposeB M) = M := by
  ext p q
  rcases p with ⟨a, b⟩
  rcases q with ⟨a', b'⟩
  rfl

/-- **Target 3.** The witness is invariant under the partial transpose on `B`. -/
theorem Dw_PPT : partialTransposeB Dw = Dw := by
  ext p q
  rcases p with ⟨a, b⟩
  rcases q with ⟨a', b'⟩
  simp only [partialTransposeB, Dw, Matrix.diagonal_apply, dw]
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;> norm_num

/-- **Target 3, consequence.** The partial transpose is again positive semidefinite. -/
theorem Dw_PPT_posSemidef : (partialTransposeB Dw).PosSemidef := by
  rw [Dw_PPT]
  exact Dw_posSemidef

/-- **Target 4.** The `++` entry of the witness is `1/2`, so it violates the
single-factor margin bound `1 ≤ D_{++}`. -/
theorem Dw_plusplus : Dw ((0, 0) : Fin 2 × Fin 2) ((0, 0) : Fin 2 × Fin 2) = 1 / 2 := by
  simp [Dw, dw]

/-- **Target 4, stated as in the paper.** The witness violates the single-factor
margin bound `1 ≤ D_{++}`. -/
theorem Dw_plusplus_not_margin :
    ¬ (1 ≤ Dw ((0, 0) : Fin 2 × Fin 2) ((0, 0) : Fin 2 × Fin 2)) := by
  rw [Dw_plusplus]
  norm_num

/-- The outer product `|v⟩⟨v|` of a real vector with itself. -/
def outer {α : Type*} (v : α → ℝ) : Matrix α α ℝ := fun i j => v i * v j

/-- Indicator of the mode `(+,+)`. -/
noncomputable def epp : Fin 2 × Fin 2 → ℝ :=
  fun p => if p = ((0, 0) : Fin 2 × Fin 2) then 1 else 0

/-- Indicator of the mode `(−,−)`. -/
noncomputable def emm : Fin 2 × Fin 2 → ℝ :=
  fun p => if p = ((1, 1) : Fin 2 × Fin 2) then 1 else 0

/-- The witness in the paper's own form: `Dw = ½|e₊e₊⟩⟨e₊e₊| + ½|e₋e₋⟩⟨e₋e₋|`. -/
theorem Dw_eq_rank_one :
    Dw = (1 / 2 : ℝ) • outer epp + (1 / 2 : ℝ) • outer emm := by
  ext p q
  rcases p with ⟨a, b⟩
  rcases q with ⟨a', b'⟩
  simp only [Dw, Matrix.diagonal_apply, dw, Matrix.add_apply, Matrix.smul_apply, outer, epp, emm,
    smul_eq_mul]
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;> norm_num

/-! ### Target 5: the capstone — no η-separable decomposition -/

/-- **Target 5, key estimate.** If `D = ∑ i ∈ s, p i • kron (A i) (B i)` is a
convex combination (`p i ≥ 0`, `∑ p i = 1`) of Kronecker products of single-factor
matrices whose `++` entries are `≥ 1` (paper E, Corollary 2.3 for Krein states on
`(1,1)`), then `1 ≤ D_{++}`. -/
theorem separable_entry_lower {ι : Type*} [Fintype ι] (s : Finset ι) (p : ι → ℝ)
    (A B : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1)
    (hA : ∀ i ∈ s, 1 ≤ A i 0 0) (hB : ∀ i ∈ s, 1 ≤ B i 0 0) :
    1 ≤ (∑ i ∈ s, p i • kron (A i) (B i)) ((0, 0) : Fin 2 × Fin 2) ((0, 0) : Fin 2 × Fin 2) := by
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, kron]
  have hterm : ∀ i ∈ s, p i ≤ p i * (A i 0 0 * B i 0 0) := by
    intro i hi
    have h1 := hA i hi
    have h2 := hB i hi
    have h0 := hp i hi
    have hprod : (1 : ℝ) ≤ A i 0 0 * B i 0 0 := by nlinarith
    calc p i = p i * 1 := by ring
      _ ≤ p i * (A i 0 0 * B i 0 0) := mul_le_mul_of_nonneg_left hprod h0
  calc (1 : ℝ) = ∑ i ∈ s, p i := hsum.symm
    _ ≤ ∑ i ∈ s, p i * (A i 0 0 * B i 0 0) := Finset.sum_le_sum hterm

/-- **Target 5, the conclusion.** The diagonal witness admits no η-separable
decomposition: there is no finite convex combination of Kronecker products of
single-factor Krein states (`1 ≤` their `++` entries) that equals `Dw`. -/
theorem no_separable_half {ι : Type*} [Fintype ι] (s : Finset ι) (p : ι → ℝ)
    (A B : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1)
    (hA : ∀ i ∈ s, 1 ≤ A i 0 0) (hB : ∀ i ∈ s, 1 ≤ B i 0 0)
    (hD : Dw = ∑ i ∈ s, p i • kron (A i) (B i)) : False := by
  have h := separable_entry_lower s p A B hp hsum hA hB
  rw [← hD, Dw_plusplus] at h
  norm_num at h

/-- **Target 5, negative existential form.** There is no η-separable decomposition
of the witness at all. -/
theorem Dw_not_separable :
    ∀ (ι : Type) [Fintype ι], ¬ ∃ (s : Finset ι) (p : ι → ℝ) (A B : ι → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i ∈ s, 0 ≤ p i) ∧ (∑ i ∈ s, p i = 1) ∧
      (∀ i ∈ s, 1 ≤ A i 0 0) ∧ (∀ i ∈ s, 1 ≤ B i 0 0) ∧
      Dw = ∑ i ∈ s, p i • kron (A i) (B i) := by
  intro ι _ h
  obtain ⟨s, p, A, B, hp, hsum, hA, hB, hD⟩ := h
  exact no_separable_half s p A B hp hsum hA hB hD

/-! ### A supporting lemma and a self-contained form of the capstone

The single-factor margin bound is the statement of paper E, Corollary 2.3 (and the
target of another member).  It is recorded here with its proof *only* so that the
self-contained capstone below needs no unproved hypothesis. -/

/-- `trace (η * A) = A 0 0 − A 1 1` on a single `(1,1)` factor. -/
lemma trace_eta_mul (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.trace (eta11 * A) = A 0 0 - A 1 1 := by
  simp [Matrix.trace, eta11, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  ring

/-- Paper E, Corollary 2.3 on one `(1,1)` factor: a Krein state has `++` entry `≥ 1`. -/
theorem krein_margin_entry (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosSemidef)
    (htr : Matrix.trace (eta11 * A) = 1) : 1 ≤ A 0 0 := by
  have h11 : 0 ≤ A 1 1 := Matrix.PosSemidef.diag_nonneg hA
  have h := trace_eta_mul A
  linarith

/-- **Target 5, self-contained form.** No convex combination of Kronecker products
of genuine single-factor Krein states equals the witness `Dw`. -/
theorem no_separable_half_of_krein {ι : Type*} [Fintype ι] (s : Finset ι) (p : ι → ℝ)
    (A B : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1)
    (hA : ∀ i ∈ s, (A i).PosSemidef) (htrA : ∀ i ∈ s, Matrix.trace (eta11 * A i) = 1)
    (hB : ∀ i ∈ s, (B i).PosSemidef) (htrB : ∀ i ∈ s, Matrix.trace (eta11 * B i) = 1)
    (hD : Dw = ∑ i ∈ s, p i • kron (A i) (B i)) : False := by
  refine no_separable_half s p A B hp hsum ?_ ?_ hD
  · intro i hi
    exact krein_margin_entry (A i) (hA i hi) (htrA i hi)
  · intro i hi
    exact krein_margin_entry (B i) (hB i hi) (htrB i hi)

/-- Non-vacuity of the capstone's hypothesis class: the product `|+⟩⟨+| ⊗ |+⟩⟨+|` is a
genuine Kronecker product of two single-factor Krein states (each PSD with `η`-trace
`1`), and its `++` entry is `1`, not `1/2`. -/
theorem product_state_instance :
    (!![(1 : ℝ), 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
    Matrix.trace (eta11 * !![(1 : ℝ), 0; 0, 0]) = 1 ∧
    kron !![(1 : ℝ), 0; 0, 0] !![(1 : ℝ), 0; 0, 0]
      ((0, 0) : Fin 2 × Fin 2) ((0, 0) : Fin 2 × Fin 2) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : (!![(1 : ℝ), 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [h]
    exact Matrix.PosSemidef.diagonal (by intro i; fin_cases i <;> simp)
  · simp [Matrix.trace, eta11, Fin.sum_univ_two]
  · simp [kron]

#print axioms eta11_apply
#print axioms eta4_diag
#print axioms Dw_apply
#print axioms Dw_entries
#print axioms Dw_posSemidef
#print axioms Dw_trace_eta
#print axioms partialTransposeB_involutive
#print axioms Dw_PPT
#print axioms Dw_PPT_posSemidef
#print axioms Dw_plusplus
#print axioms Dw_plusplus_not_margin
#print axioms Dw_eq_rank_one
#print axioms separable_entry_lower
#print axioms no_separable_half
#print axioms Dw_not_separable
#print axioms trace_eta_mul
#print axioms krein_margin_entry
#print axioms no_separable_half_of_krein
#print axioms product_state_instance

#print axioms eta4_mul_Dw
