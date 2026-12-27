/-
  Paper E (`krein-entanglement`), §5 (marginals) and §8.1 (the two charges):
  the finite, real, entrywise core of Lemma 5.1, Proposition 5.2 and Lemma 8.2,
  together with Remark 8.3.

  Conventions are copied verbatim from `results/lean/krein_ppt_witness.lean`:
  on a factor of signature `(1,1)` the index `0 : Fin 2` is `+` and `1 : Fin 2`
  is `−`; `eta4 p q = eta11 p.1 q.1 * eta11 p.2 q.2` and
  `kron A B p q = A p.1 q.1 * B p.2 q.2`, so that the composite index
  `p : Fin 2 × Fin 2` reads `(a, b)` with `a` the `A` index and `b` the `B`
  index, and `p = (i,j)` for `i,j : Fin 2`.

  Everything is over `ℝ`.  That is a choice of witness: `ℂ` does carry a
  `PartialOrder` under `open scoped ComplexOrder`, so `Matrix.PosSemidef` can be
  stated over `ℂ`.
-/
import Mathlib

open Matrix
open scoped BigOperators

namespace KreinMarginalCharges

/-! ## The conventions -/

/-- `η` on a factor of signature `(1,1)`: index `0` is `+`, index `1` is `−`. -/
def eta11 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- `η` on the two factors: `η (a,b) (a',b') = eta11 a a' * eta11 b b'`. -/
def eta4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun p q => eta11 p.1 q.1 * eta11 p.2 q.2

/-- The Kronecker product of two single-factor matrices. -/
def kron (A B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun p q => A p.1 q.1 * B p.2 q.2

/-- The **ordinary** partial trace over the second factor: `(Tr_B M) a c = ∑ b, M (a,b) (c,b)`.
This is the reduction of Lemma 5.1, not the `D`-picture one. -/
def partialTraceB (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun a c => ∑ b, M (a, b) (c, b)

/-! ## Bookkeeping for `eta11`

`eta11` is diagonal with entries `±1`; `epsA`, `epsB` are those entries as functions.
-/

/-- The diagonal sign of `eta11`. -/
def epsA : Fin 2 → ℝ := fun a => eta11 a a

lemma epsA_zero : epsA 0 = 1 := rfl
lemma epsA_one : epsA 1 = -1 := rfl

lemma epsA_sq (a : Fin 2) : epsA a * epsA a = 1 := by
  fin_cases a <;> norm_num [epsA, eta11]

lemma epsA_ne_zero (a : Fin 2) : epsA a ≠ 0 := by
  have := epsA_sq a
  intro h
  rw [h] at this
  norm_num at this

/-- `eta11` seen as a diagonal matrix. -/
lemma eta11_apply (a b : Fin 2) : eta11 a b = if a = b then epsA a else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [eta11, epsA]

lemma eta11_eq_diagonal : eta11 = diagonal epsA := by
  ext a b
  rw [eta11_apply, diagonal_apply]

/-- The diagonal of `eta4` as a function of the composite index. -/
def eps : Fin 2 × Fin 2 → ℝ := fun p => eta11 p.1 p.1 * eta11 p.2 p.2

lemma eps_apply (p : Fin 2 × Fin 2) : eps p = epsA p.1 * epsA p.2 := rfl

lemma eps_sq (p : Fin 2 × Fin 2) : eps p * eps p = 1 := by
  rw [eps_apply, mul_mul_mul_comm, epsA_sq, epsA_sq, one_mul]

lemma eps_eq_one_or (p : Fin 2 × Fin 2) : eps p = 1 ∨ eps p = -1 := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> norm_num [eps, epsA, eta11]

lemma eta4_eq_diagonal : eta4 = diagonal eps := by
  ext p q
  rw [eta4, diagonal_apply]
  by_cases hp : p = q
  · subst hp
    rw [if_pos rfl]
    rfl
  · rw [if_neg hp]
    rcases p with ⟨a, b⟩
    rcases q with ⟨a', b'⟩
    simp only [Prod.mk.injEq] at hp
    by_cases h1 : a = a'
    · have h2 : b ≠ b' := by
        intro h; exact hp ⟨h1, h⟩
      simp [eta11_apply, h1, h2]
    · simp [eta11_apply, h1]

lemma eta4_mul_apply (D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) (p q : Fin 2 × Fin 2) :
    (eta4 * D) p q = eps p * D p q := by
  rw [eta4_eq_diagonal, diagonal_mul]

lemma partialTraceB_eta4_apply (D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) (a c : Fin 2) :
    partialTraceB (eta4 * D) a c = ∑ b, epsA a * epsA b * D (a, b) (c, b) := by
  simp only [partialTraceB, eta4_mul_apply, eps_apply]

/-- Right multiplication and left multiplication by `eta11` on a `2 × 2` matrix:
`eta11 * X * eta11` is `X` with the row-`a` and column-`c` entries rescaled by the
diagonal signs of `eta11`. -/
lemma eta11_mul (Y : Matrix (Fin 2) (Fin 2) ℝ) : eta11 * Y = fun a c => epsA a * Y a c := by
  ext a c
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · rfl
  · intro i _ hia
    rw [eta11_apply, if_neg (Ne.symm hia), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ a) h

lemma mul_eta11 (Y : Matrix (Fin 2) (Fin 2) ℝ) : Y * eta11 = fun a c => Y a c * epsA c := by
  ext a c
  rw [Matrix.mul_apply, Finset.sum_eq_single c]
  · rfl
  · intro i _ hic
    rw [eta11_apply, if_neg hic, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ c) h

lemma eta11_mul_mul (X : Matrix (Fin 2) (Fin 2) ℝ) :
    eta11 * X * eta11 = fun a c => epsA a * X a c * epsA c := by
  rw [eta11_mul X]
  exact mul_eta11 (Y := fun a c => epsA a * X a c)

lemma eta11_mul_eta11 : eta11 * eta11 = 1 := by
  ext a c
  fin_cases a <;> fin_cases c <;> simp [Matrix.mul_apply, eta11, Fin.sum_univ_two]

/-! ## Lemma 5.1: the ordinary partial trace is Krein-self-adjoint -/

/-- **Lemma 5.1, first half.** If `ρ = eta4 * D` with `D` symmetric, then the ordinary
partial trace `ρ_A = Tr_B ρ` satisfies `η_A ρ_A^T η_A = ρ_A`, i.e. `ρ_A^{#_A} = ρ_A`
(real matrices: `#` is transpose conjugated by `η`). -/
theorem partial_trace_krein_selfadjoint (D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (hD : Dᵀ = D) :
    eta11 * (partialTraceB (eta4 * D))ᵀ * eta11 = partialTraceB (eta4 * D) := by
  have hsymm : ∀ p q : Fin 2 × Fin 2, D p q = D q p := by
    intro p q
    have h := congrFun (congrFun hD p) q
    simp only [Matrix.transpose_apply] at h
    exact h.symm
  rw [eta11_mul_mul]
  ext a c
  have hinner : (partialTraceB (eta4 * D))ᵀ a c = ∑ b, epsA c * epsA b * D (a, b) (c, b) := by
    rw [Matrix.transpose_apply, partialTraceB_eta4_apply]
    exact Finset.sum_congr rfl (fun b _ => by rw [hsymm (c, b) (a, b)])
  rw [hinner, partialTraceB_eta4_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  calc epsA a * (epsA c * epsA b * D (a, b) (c, b)) * epsA c
      = epsA a * epsA b * D (a, b) (c, b) * (epsA c * epsA c) := by ring
    _ = epsA a * epsA b * D (a, b) (c, b) := by rw [epsA_sq]; ring

/-- **Lemma 5.1, second half.** The ordinary partial trace preserves the trace:
`Tr (Tr_B ρ) = Tr ρ`. No hypothesis on `D` is needed; symmetry is not used. -/
theorem partial_trace_trace (D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    Matrix.trace (partialTraceB (eta4 * D)) = Matrix.trace (eta4 * D) := by
  rw [Matrix.trace, Matrix.trace, Fintype.sum_prod_type]
  rfl

/-- **Lemma 5.1, as stated in the paper:** for a Krein state (`Tr (η D) = 1`) the
ordinary partial trace is again normalised, `Tr ρ_A = 1`. -/
theorem partial_trace_trace_one (D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (h : Matrix.trace (eta4 * D) = 1) :
    Matrix.trace (partialTraceB (eta4 * D)) = 1 := by
  rw [partial_trace_trace, h]

/-! ## Proposition 5.2: the marginal of a separable state

The paper computes `Tr_B ρ = ∑ i p i • η_A D_A^i Tr(η_B D_B^i) = ∑ i p i • η_A D_A^i`.
Note carefully that the hypothesis that makes the `B` factor disappear is
`Tr(η_B D_B^i) = 1` (the Krein normalisation), **not** `Tr D_B^i = 1`: the ordinary
trace of a `D`-picture of a Krein state is `1 + 2 (D_B^i)_{−−} ≥ 1`, and equals `1` only
when the `B` factor is supported in the positive subspace.  Both statements are proved:
`partialTraceB_separable` is the literal `Tr D_B^i = 1` form, and
`marginal_of_separable` is the paper's computation.
-/

lemma partialTraceB_zero : partialTraceB (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) = 0 := by
  ext a c
  simp [partialTraceB]

lemma partialTraceB_add (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    partialTraceB (M + N) = partialTraceB M + partialTraceB N := by
  ext a c
  simp [partialTraceB, Finset.sum_add_distrib]

lemma partialTraceB_smul (r : ℝ) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    partialTraceB (r • M) = r • partialTraceB M := by
  ext a c
  simp only [partialTraceB, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]

lemma partialTraceB_finset_sum {ι : Type*} :
    ∀ (s : Finset ι) (w : ι → ℝ) (M : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ),
      partialTraceB (∑ i ∈ s, w i • M i) = ∑ i ∈ s, w i • partialTraceB (M i) := by
  classical
  intro s
  induction s using Finset.induction with
  | empty => intro w M; simp [partialTraceB_zero]
  | insert a s ha ih =>
      intro w M
      rw [Finset.sum_insert ha, Finset.sum_insert ha, partialTraceB_add, partialTraceB_smul, ih]

/-- The ordinary partial trace of a Kronecker product: the `B` factor contracts to its
trace and the `A` factor survives. -/
lemma partialTraceB_kron (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    partialTraceB (kron A B) = Matrix.trace B • A := by
  ext a c
  simp only [partialTraceB, kron, Matrix.smul_apply, Matrix.trace, Matrix.diag_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun b _ => mul_comm _ _)

/-- `η` is diagonal, so it passes through the Kronecker product: `η_A η_B · (A ⊗ B)` is
`(η_A A) ⊗ (η_B B)`. -/
lemma eta4_mul_kron (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    eta4 * kron A B = kron (eta11 * A) (eta11 * B) := by
  rw [eta4_eq_diagonal]
  ext p q
  rw [Matrix.diagonal_mul]
  simp only [kron, eta11_mul, eps_apply]
  ring

/-- `η` distributes over a weighted sum of matrices. -/
lemma eta4_mul_finset_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (M : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    eta4 * (∑ i ∈ s, w i • M i) = ∑ i ∈ s, w i • (eta4 * M i) := by
  rw [Matrix.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [Matrix.mul_smul])

/-- **Lemma 5.1 / Proposition 5.2, the key computation.** For one atom,
`Tr_B (η (A ⊗ B)) = Tr(η_B B) • (η_A A)`: the `B` factor contracts against `η_B`, which
is the step that makes the Krein normalisation — and not the ordinary one — the relevant
hypothesis. -/
lemma partialTraceB_eta4_kron (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    partialTraceB (eta4 * kron A B) = Matrix.trace (eta11 * B) • (eta11 * A) := by
  rw [eta4_mul_kron, partialTraceB_kron]

/-- **Item 2, the literal statement.** If every `B i` has ordinary trace `1`, then the
ordinary partial trace of `∑ i, w i • A i ⊗ B i` is `∑ i, w i • A i`. -/
theorem partialTraceB_separable {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (A B : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (hB : ∀ i ∈ s, Matrix.trace (B i) = 1) :
    partialTraceB (∑ i ∈ s, w i • kron (A i) (B i)) = ∑ i ∈ s, w i • A i := by
  rw [partialTraceB_finset_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [partialTraceB_kron, hB i hi, one_smul]

/-- **Proposition 5.2, as the paper proves it.** If every `B i` is a Krein state on its
factor (`Tr(η_B B i) = 1`), then the ordinary partial trace of the genuine state
`ρ = η D`, `D = ∑ i, w i • A i ⊗ B i`, is `∑ i, w i • η_A A i` — a weighted sum of
Krein states of the `A` factor. -/
theorem marginal_of_separable {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (A B : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (hB : ∀ i ∈ s, Matrix.trace (eta11 * B i) = 1) :
    partialTraceB (eta4 * (∑ i ∈ s, w i • kron (A i) (B i)))
      = ∑ i ∈ s, w i • (eta11 * A i) := by
  rw [eta4_mul_finset_sum, partialTraceB_finset_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [partialTraceB_eta4_kron, hB i hi, one_smul]


/-! ## §8.1: the two charges

Definition 8.1 of the paper reads

  `μ(ρ) = Tr((η_A ⊗ 1) D)`,   `M_A(ρ) = Tr_B((1 ⊗ η_B) D)`,   with `ρ = η D`.

Written out entrywise on `Fin 2 × Fin 2` — index `p = (a,b)`, `a` the `A` index and `b`
the `B` index, with `(+,+) = (0,0)`, `(+,-) = (0,1)`, `(-,+) = (1,0)`, `(-,-) = (1,1)`
exactly as in `results/lean/krein_ppt_witness.lean` — these read

  `μ(D)     = ∑ (a,b), η₁₁(a,a) * D (a,b) (a,b)`,
  `M_A(D) a c = ∑ b,     η₁₁(b,b) * D (a,b) (c,b)`.

The sign on `μ` sits on the **A** index and the sign on `M_A` sits on the **B** index.  The
`η₁₁(b,b)` in `M_A` is not decoration: the plain partial trace `Tr_B D`, which is
`M_A(D) a c = ∑ b, D (a,b) (c,b)`, returns `diag(2,1)` at `D₁` and `diag(2,3)` at `D₂`,
whereas the paper's charge returns `diag(0,-1)` and `diag(2,1)`.  Only the `η_B`-weighted
version reproduces Remark 8.3, so the sign convention is pinned down by that computation.
(`MA_eq_partialTrace` below checks the definition against the paper's partial-trace form.)
-/

/-- Definition 8.1, the scalar charge `μ(D) = Tr((η_A ⊗ 1) D)`. -/
def mu (D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) : ℝ :=
  ∑ p : Fin 2 × Fin 2, eta11 p.1 p.1 * D p p

/-- Definition 8.1, the operator charge `M_A(D) = Tr_B((1 ⊗ η_B) D)`. -/
def MA (D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun a c => ∑ b, eta11 b b * D (a, b) (c, b)

lemma kron_eta11_one :
    kron eta11 (1 : Matrix (Fin 2) (Fin 2) ℝ) = diagonal (fun p : Fin 2 × Fin 2 => epsA p.1) := by
  ext p q
  rw [kron, Matrix.one_apply, diagonal_apply]
  by_cases h : p = q
  · subst h
    simp [eta11_apply]
  · rw [if_neg h]
    rcases p with ⟨a, b⟩
    rcases q with ⟨a', b'⟩
    simp only [Prod.mk.injEq] at h
    by_cases h1 : a = a'
    · have h2 : b ≠ b' := fun hh => h ⟨h1, hh⟩
      simp [h1, h2]
    · simp [eta11_apply, h1]

lemma kron_one_eta11 :
    kron (1 : Matrix (Fin 2) (Fin 2) ℝ) eta11 = diagonal (fun p : Fin 2 × Fin 2 => epsA p.2) := by
  ext p q
  rw [kron, Matrix.one_apply, diagonal_apply]
  by_cases h : p = q
  · subst h
    simp [eta11_apply]
  · rw [if_neg h]
    rcases p with ⟨a, b⟩
    rcases q with ⟨a', b'⟩
    simp only [Prod.mk.injEq] at h
    by_cases h2 : b = b'
    · have h1 : a ≠ a' := fun hh => h ⟨hh, h2⟩
      simp [eta11_apply, h1, h2]
    · rw [eta11_apply, if_neg h2]
      simp

lemma trace_diagonal_mul (d : Fin 2 × Fin 2 → ℝ)
    (D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    Matrix.trace (diagonal d * D) = ∑ p, d p * D p p := by
  simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]

/-- The scalar charge really is `Tr((η_A ⊗ 1) D)`. -/
lemma mu_eq_trace (D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    mu D = Matrix.trace (kron eta11 (1 : Matrix (Fin 2) (Fin 2) ℝ) * D) := by
  rw [kron_eta11_one, trace_diagonal_mul]
  rfl

/-- The operator charge really is the partial trace of `(1 ⊗ η_B) D`. -/
lemma MA_eq_partialTrace (D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    MA D = partialTraceB (kron (1 : Matrix (Fin 2) (Fin 2) ℝ) eta11 * D) := by
  rw [kron_one_eta11]
  ext a c
  simp only [MA, partialTraceB, Matrix.diagonal_mul]
  rfl

/-- On a diagonal matrix the scalar charge is the `η_A`-weighted sum of the profile. -/
lemma mu_diagonal (d : Fin 2 × Fin 2 → ℝ) :
    mu (diagonal d) = ∑ p, epsA p.1 * d p := by
  simp only [mu, Matrix.diagonal_apply, if_true]
  rfl

/-- On a diagonal matrix the operator charge is again diagonal, and its `(a,a)` entry is
the `η_B`-weighted sum of the profile along the row `a`. -/
lemma MA_diagonal (d : Fin 2 × Fin 2 → ℝ) (a c : Fin 2) :
    MA (diagonal d) a c = if a = c then ∑ b, epsA b * d (a, b) else 0 := by
  by_cases h : a = c
  · subst h
    simp only [MA, Matrix.diagonal_apply, if_true]
    rfl
  · have hne : ∀ b : Fin 2, ¬ ((a, b) = (c, b)) := by
      intro b hh
      exact h (by simpa using congrArg Prod.fst hh)
    simp [MA, Matrix.diagonal_apply, h, hne]

/-! ### Remark 8.3: the two diagonal states -/

/-- The diagonal profile in the paper's basis order `e₊e₊, e₊e₋, e₋e₊, e₋e₋`. -/
def profile (d00 d01 d10 d11 : ℝ) : Fin 2 × Fin 2 → ℝ :=
  fun p => if p.1 = 0 then (if p.2 = 0 then d00 else d01) else (if p.2 = 0 then d10 else d11)

/-- Remark 8.3, first state: `D₁ = diag(1,1,0,1)`. -/
def D1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := diagonal (profile 1 1 0 1)

/-- Remark 8.3, second state: `D₂ = diag(2,0,2,1)`. -/
def D2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := diagonal (profile 2 0 2 1)

lemma profile_apply (d00 d01 d10 d11 : ℝ) (p : Fin 2 × Fin 2) :
    profile d00 d01 d10 d11 p
      = if p = ((0, 0) : Fin 2 × Fin 2) then d00
        else if p = ((0, 1) : Fin 2 × Fin 2) then d01
        else if p = ((1, 0) : Fin 2 × Fin 2) then d10 else d11 := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [profile]

lemma D1_posSemidef : D1.PosSemidef := by
  rw [D1]
  apply Matrix.PosSemidef.diagonal
  intro p
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> norm_num [profile]

lemma D2_posSemidef : D2.PosSemidef := by
  rw [D2]
  apply Matrix.PosSemidef.diagonal
  intro p
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> norm_num [profile]

/-- `μ(D₁) = 1`: the scalar charge passes. -/
theorem mu_D1 : mu D1 = 1 := by
  rw [D1, mu_diagonal, Fintype.sum_prod_type]
  simp only [profile, Fin.sum_univ_two]
  norm_num [epsA, eta11]

/-- `μ(D₂) = -1`: the scalar charge detects. -/
theorem mu_D2 : mu D2 = -1 := by
  rw [D2, mu_diagonal, Fintype.sum_prod_type]
  simp only [profile, Fin.sum_univ_two]
  norm_num [epsA, eta11]

/-- `M_A(D₁) = diag(0,-1)`: the operator charge detects. -/
theorem MA_D1 : MA D1 = !![0, 0; 0, -1] := by
  ext a c
  rw [D1, MA_diagonal]
  fin_cases a <;> fin_cases c <;>
    simp only [profile, Fin.sum_univ_two, if_true, epsA, eta11] <;> norm_num

/-- `M_A(D₂) = diag(2,1)`: the operator charge passes. -/
theorem MA_D2 : MA D2 = !![2, 0; 0, 1] := by
  ext a c
  rw [D2, MA_diagonal]
  fin_cases a <;> fin_cases c <;>
    simp only [profile, Fin.sum_univ_two, if_true, epsA, eta11] <;> norm_num

/-- `diag(0,-1)` is not positive semidefinite. -/
theorem MA_D1_not_posSemidef : ¬ (MA D1).PosSemidef := by
  intro h
  have h1 := Matrix.PosSemidef.diag_nonneg h (i := (1 : Fin 2))
  rw [MA_D1] at h1
  norm_num at h1

/-- `diag(2,1)` is positive semidefinite. -/
theorem MA_D2_posSemidef : (MA D2).PosSemidef := by
  rw [MA_D2]
  have h : (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) = diagonal ![2, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h]
  exact Matrix.PosSemidef.diagonal (by intro i; fin_cases i <;> simp)

/-! ## Lemma 8.2: the charges are non-negative on the separable set -/

lemma trace_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix.trace A = A 0 0 + A 1 1 := by
  simp [Matrix.trace, Fin.sum_univ_two]

lemma trace_fin_two_sum (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix.trace A = ∑ i, A i i := by
  rw [trace_fin_two, Fin.sum_univ_two]

/-- `Tr(η B) = B_{++} - B_{−−}` on one factor. -/
lemma trace_eta11_mul (B : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.trace (eta11 * B) = B 0 0 - B 1 1 := by
  rw [trace_fin_two, eta11_mul]
  norm_num [epsA, eta11]
  ring

/-- `Tr(η B) = ∑ b, η₁₁(b,b) B b b`, the form used against the charges. -/
lemma trace_eta11_mul_sum (B : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.trace (eta11 * B) = ∑ b, epsA b * B b b := by
  rw [trace_fin_two, eta11_mul, Fin.sum_univ_two]

/-- A Krein state on one `(1,1)` factor has ordinary trace `1 + 2 B_{−−} ≥ 1`. -/
lemma one_le_trace_of_krein (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.PosSemidef)
    (htr : Matrix.trace (eta11 * B) = 1) : 1 ≤ Matrix.trace B := by
  have heta : Matrix.trace (eta11 * B) = B 0 0 - B 1 1 := trace_eta11_mul B
  have htrB : Matrix.trace B = B 0 0 + B 1 1 := trace_fin_two B
  have h11 : 0 ≤ B 1 1 := Matrix.PosSemidef.diag_nonneg hB
  linarith

/-- The scalar charge of a Kronecker product: the `A` factor is normalised, the `B`
factor contributes its ordinary trace. -/
lemma mu_kron (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    mu (kron A B) = Matrix.trace (eta11 * A) * Matrix.trace B := by
  rw [trace_eta11_mul_sum, trace_fin_two_sum]
  rw [mu, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  simp only [kron, epsA]
  ring

/-- The operator charge of a Kronecker product: the `B` factor is normalised, the `A`
factor survives. -/
lemma MA_kron (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    MA (kron A B) = Matrix.trace (eta11 * B) • A := by
  ext a c
  simp only [MA, kron, Matrix.smul_apply, smul_eq_mul]
  rw [trace_eta11_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  simp only [epsA]
  ring

lemma mu_zero : mu (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) = 0 := by
  simp [mu]

lemma MA_zero : MA (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) = 0 := by
  ext a c
  simp [MA]


/-- The trace of a square matrix as the sum of its diagonal entries, for any index type. -/
lemma trace_apply_sum {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    Matrix.trace A = ∑ i, A i i := by
  simp [Matrix.trace, Matrix.diag]

/-- `Tr(η D)` for a diagonal `D`. -/
lemma trace_eta4_diagonal (d : Fin 2 × Fin 2 → ℝ) :
    Matrix.trace (eta4 * diagonal d) = ∑ p, eps p * d p := by
  rw [trace_apply_sum]
  exact Finset.sum_congr rfl (fun p _ => by rw [eta4_mul_apply, diagonal_apply_eq])

/-- `D₁ = diag(1,1,0,1)` is a Krein state: `Tr(η D₁) = 1`. -/
theorem D1_trace_eta : Matrix.trace (eta4 * D1) = 1 := by
  rw [D1, trace_eta4_diagonal, Fintype.sum_prod_type]
  simp only [profile, Fin.sum_univ_two]
  norm_num [eps, epsA, eta11]

/-- `D₂ = diag(2,0,2,1)` is a Krein state: `Tr(η D₂) = 1`. -/
theorem D2_trace_eta : Matrix.trace (eta4 * D2) = 1 := by
  rw [D2, trace_eta4_diagonal, Fintype.sum_prod_type]
  simp only [profile, Fin.sum_univ_two]
  norm_num [eps, epsA, eta11]

/-! ### Which sign convention is the right one

`partialTraceB D` is the **plain** partial trace.  With it the two states of Remark 8.3
would give `diag(2,1)` and `diag(2,3)` — both positive semidefinite — so the plain
reduction separates nothing.  The paper's `M_A` carries the extra `η₁₁(b,b)`, and only that
reproduces `diag(0,-1)` and `diag(2,1)`.  This is checked below so that the remark is not
just prose.
-/

lemma partialTraceB_diagonal (d : Fin 2 × Fin 2 → ℝ) (a c : Fin 2) :
    partialTraceB (diagonal d) a c = if a = c then ∑ b, d (a, b) else 0 := by
  by_cases h : a = c
  · subst h
    simp only [partialTraceB, diagonal_apply, if_true]
  · have hne : ∀ b : Fin 2, ¬ ((a, b) = (c, b)) := by
      intro b hh
      exact h (by simpa using congrArg Prod.fst hh)
    simp [partialTraceB, diagonal_apply, h, hne]

/-- The plain partial trace of `D₁`, for comparison with `M_A(D₁) = diag(0,-1)`. -/
theorem partialTraceB_D1 : partialTraceB D1 = !![2, 0; 0, 1] := by
  ext a c
  rw [D1, partialTraceB_diagonal]
  fin_cases a <;> fin_cases c <;>
    simp only [profile, Fin.sum_univ_two, if_true, eq_self_iff_true] <;> norm_num

/-- The plain partial trace of `D₂`, for comparison with `M_A(D₂) = diag(2,1)`. -/
theorem partialTraceB_D2 : partialTraceB D2 = !![2, 0; 0, 3] := by
  ext a c
  rw [D2, partialTraceB_diagonal]
  fin_cases a <;> fin_cases c <;>
    simp only [profile, Fin.sum_univ_two, if_true, eq_self_iff_true] <;> norm_num

/-! ### `μ` is not `Tr M_A`

Remark 8.3 also says that `μ` is not the trace of `M_A`.  The two states separate the two
functionals: `μ(D₁) = 1` but `Tr M_A(D₁) = -1`, and `μ(D₂) = -1` but `Tr M_A(D₂) = 3`. -/

theorem trace_MA_D1 : Matrix.trace (MA D1) = -1 := by
  rw [MA_D1, trace_fin_two]
  norm_num

theorem trace_MA_D2 : Matrix.trace (MA D2) = 3 := by
  rw [MA_D2, trace_fin_two]
  norm_num

/-- `μ` and `Tr ∘ M_A` are different functionals. -/
theorem mu_not_trace_MA : mu D1 ≠ Matrix.trace (MA D1) := by
  rw [mu_D1, trace_MA_D1]
  norm_num

/-- A vector on which `M_A(D₁) = diag(0,-1)` has strictly negative expectation: the
operator charge detects the state. -/
theorem MA_D1_negative_direction : ∃ v : Fin 2 → ℝ, v ⬝ᵥ (MA D1).mulVec v < 0 := by
  refine ⟨![0, 1], ?_⟩
  rw [MA_D1]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]

lemma mu_add (D E : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    mu (D + E) = mu D + mu E := by
  simp only [mu, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma mu_smul (r : ℝ) (D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    mu (r • D) = r * mu D := by
  simp only [mu, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun p _ => by ring)

lemma MA_add (D E : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    MA (D + E) = MA D + MA E := by
  ext a c
  simp only [MA, Matrix.add_apply, mul_add, Finset.sum_add_distrib, Matrix.add_apply]

lemma MA_smul (r : ℝ) (D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    MA (r • D) = r • MA D := by
  ext a c
  simp only [MA, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun b _ => by ring)

lemma mu_finset_sum {ι : Type*} :
    ∀ (s : Finset ι) (w : ι → ℝ) (D : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ),
      mu (∑ i ∈ s, w i • D i) = ∑ i ∈ s, w i * mu (D i) := by
  classical
  intro s
  induction s using Finset.induction with
  | empty => intro w D; simp [mu_zero]
  | insert a s ha ih =>
      intro w D
      rw [Finset.sum_insert ha, Finset.sum_insert ha, mu_add, mu_smul, ih]

lemma MA_finset_sum {ι : Type*} :
    ∀ (s : Finset ι) (w : ι → ℝ) (D : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ),
      MA (∑ i ∈ s, w i • D i) = ∑ i ∈ s, w i • MA (D i) := by
  classical
  intro s
  induction s using Finset.induction with
  | empty => intro w D; simp [MA_zero]
  | insert a s ha ih =>
      intro w D
      rw [Finset.sum_insert ha, Finset.sum_insert ha, MA_add, MA_smul, ih]

/-- A non-negative weighted sum of positive semidefinite `2 × 2` matrices is positive
semidefinite. -/
lemma posSemidef_finset_sum {ι : Type*} :
    ∀ (s : Finset ι) (w : ι → ℝ) (A : ι → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, (A i).PosSemidef) →
      (∑ i ∈ s, w i • A i).PosSemidef := by
  classical
  intro s
  induction s using Finset.induction with
  | empty => intro w A _ _; simp [Matrix.PosSemidef.zero]
  | insert a s ha ih =>
      intro w A hw hA
      rw [Finset.sum_insert ha]
      exact Matrix.PosSemidef.add
        ((hA a (Finset.mem_insert_self a s)).smul (hw a (Finset.mem_insert_self a s)))
        (ih w A (fun i hi => hw i (Finset.mem_insert_of_mem hi))
          (fun i hi => hA i (Finset.mem_insert_of_mem hi)))


/-- **Proposition 5.2, conclusion.** The `D`-picture marginal `Tr_B D` of a separable
`D = ∑ i, w i • A i ⊗ B i` (all factors positive semidefinite) is positive semidefinite:
it is `∑ i, (w i Tr B i) • A i`. So the `D`-picture marginal stays inside the cone, which
is the contrast the paper draws with the ordinary marginal. -/
theorem partialTraceB_separable_posSemidef {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (A B : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hA : ∀ i ∈ s, (A i).PosSemidef)
    (hB : ∀ i ∈ s, (B i).PosSemidef) :
    (partialTraceB (∑ i ∈ s, w i • kron (A i) (B i))).PosSemidef := by
  rw [partialTraceB_finset_sum]
  have h : (∑ i ∈ s, w i • partialTraceB (kron (A i) (B i)))
      = ∑ i ∈ s, (w i * Matrix.trace (B i)) • A i := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [partialTraceB_kron, smul_smul]
  rw [h]
  exact posSemidef_finset_sum s (fun i => w i * Matrix.trace (B i)) A
    (fun i hi => mul_nonneg (hw i hi) (Matrix.PosSemidef.trace_nonneg (hB i hi))) hA


/-! ### The `D`-picture marginal of **any** state is positive semidefinite

Corollary 5.4 of the paper says that the `D`-picture marginal `Tr_B D` is "positive
semidefinite by construction".  This is not a fact about separable states only: `Tr_B` is a
sum of two compressions `E_bᵀ D E_b`, one per value of the `B` index, and a compression of a
positive semidefinite matrix is positive semidefinite.  (`E_b` embeds `K_A` as the `A`-slice
at `b`.)  The separable case is `partialTraceB_separable_posSemidef` above.
-/

/-- The `b`-th slice embedding `K_A → K_A ⊗ K_B`, `E_b p a = [p = (a,b)]`. -/
def blockE (b : Fin 2) : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ := fun p a => if p = (a, b) then 1 else 0

lemma transpose_blockE_mul (D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) (b a : Fin 2)
    (q : Fin 2 × Fin 2) : ((blockE b)ᵀ * D) a q = D (a, b) q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (a, b)]
  · simp [blockE]
  · intro p _ hp
    simp only [Matrix.transpose_apply, blockE, if_neg hp, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ (a, b)) h

lemma mul_blockE (X : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ) (b a c : Fin 2) :
    (X * blockE b) a c = X a (c, b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (c, b)]
  · simp [blockE]
  · intro q _ hq
    simp only [blockE, if_neg hq, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ (c, b)) h

/-- The partial trace is the sum of the two slice compressions of `D`. -/
lemma partialTraceB_eq_sum_conj (D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    partialTraceB D = ∑ b : Fin 2, (blockE b)ᵀ * D * blockE b := by
  ext a c
  simp only [partialTraceB, Matrix.sum_apply, Fin.sum_univ_two]
  rw [mul_blockE, transpose_blockE_mul, mul_blockE, transpose_blockE_mul]

/-- **Corollary 5.4's "by construction".** The `D`-picture marginal of every positive
semidefinite `D` is positive semidefinite — no separability, symmetry or normalisation
hypothesis needed. -/
theorem partialTraceB_posSemidef (D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (hD : D.PosSemidef) : (partialTraceB D).PosSemidef := by
  rw [partialTraceB_eq_sum_conj, Fin.sum_univ_two]
  exact Matrix.PosSemidef.add
    (Matrix.PosSemidef.conjTranspose_mul_mul_same hD (blockE 0))
    (Matrix.PosSemidef.conjTranspose_mul_mul_same hD (blockE 1))

/-- `Tr(η (∑ i, w i • A i)) = ∑ i, w i Tr(η A i)`. -/
lemma trace_eta11_finset_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (A : ι → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.trace (eta11 * (∑ i ∈ s, w i • A i))
      = ∑ i ∈ s, w i * Matrix.trace (eta11 * A i) := by
  have hexp : ∀ b : Fin 2, (∑ i ∈ s, w i • A i) b b = ∑ i ∈ s, w i * A i b b := by
    intro b
    simp [Matrix.sum_apply, Matrix.smul_apply]
  rw [trace_eta11_mul_sum]
  simp only [hexp]
  have h1 : ∀ b : Fin 2, epsA b * ∑ i ∈ s, w i * A i b b
      = ∑ i ∈ s, epsA b * (w i * A i b b) := by
    intro b
    rw [Finset.mul_sum]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [trace_eta11_mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun b _ => by ring)

/-- **Proposition 5.2, full conclusion.** The ordinary marginal of an `η`-separable state
is again a Krein state: `Tr_B ρ = η_A D_A` with `D_A = ∑ i, w i • A i ⪰ 0` and
`Tr(η_A D_A) = 1`. -/
theorem marginal_of_separable_is_krein {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (A B : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hA : ∀ i ∈ s, (A i).PosSemidef) (htrA : ∀ i ∈ s, Matrix.trace (eta11 * A i) = 1)
    (hB : ∀ i ∈ s, Matrix.trace (eta11 * B i) = 1) :
    ((∑ i ∈ s, w i • A i).PosSemidef) ∧
      (Matrix.trace (eta11 * (∑ i ∈ s, w i • A i)) = 1) ∧
      partialTraceB (eta4 * (∑ i ∈ s, w i • kron (A i) (B i)))
        = eta11 * (∑ i ∈ s, w i • A i) := by
  refine ⟨posSemidef_finset_sum s w A hw hA, ?_, ?_⟩
  · rw [trace_eta11_finset_sum, ← hsum]
    exact Finset.sum_congr rfl (fun i hi => by rw [htrA i hi, mul_one])
  · rw [marginal_of_separable s w A B hB, Matrix.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => (Matrix.mul_smul eta11 (w i) (A i)).symm)

/-- **Lemma 8.2.** For a convex combination of products of Krein states,
`μ ≥ 1` and `M_A ⪰ 0` — indeed `M_A` is exactly the weighted sum `∑ i, w i • A i`, which
also exhibits it as the marginal `D`-picture of the `A` side. -/
theorem charges_nonneg_separable {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (A B : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hA : ∀ i ∈ s, (A i).PosSemidef) (htrA : ∀ i ∈ s, Matrix.trace (eta11 * A i) = 1)
    (hB : ∀ i ∈ s, (B i).PosSemidef) (htrB : ∀ i ∈ s, Matrix.trace (eta11 * B i) = 1) :
    (1 ≤ mu (∑ i ∈ s, w i • kron (A i) (B i))) ∧
      (MA (∑ i ∈ s, w i • kron (A i) (B i)) = ∑ i ∈ s, w i • A i) ∧
      ((∑ i ∈ s, w i • A i).PosSemidef) := by
  have hmu : mu (∑ i ∈ s, w i • kron (A i) (B i)) = ∑ i ∈ s, w i * Matrix.trace (B i) := by
    rw [mu_finset_sum]
    exact Finset.sum_congr rfl (fun i hi => by rw [mu_kron, htrA i hi, one_mul])
  have hMA : MA (∑ i ∈ s, w i • kron (A i) (B i)) = ∑ i ∈ s, w i • A i := by
    rw [MA_finset_sum]
    exact Finset.sum_congr rfl (fun i hi => by rw [MA_kron, htrB i hi, one_smul])
  refine ⟨?_, hMA, hMA ▸ posSemidef_finset_sum s w A hw hA⟩
  rw [hmu, ← hsum]
  refine Finset.sum_le_sum (fun i hi => ?_)
  have h1 : 1 ≤ Matrix.trace (B i) :=
    one_le_trace_of_krein (B i) (hB i hi) (htrB i hi)
  calc w i = w i * 1 := by ring
    _ ≤ w i * Matrix.trace (B i) := by
        exact mul_le_mul_of_nonneg_left h1 (hw i hi)


/-- Non-vacuity of Lemma 8.2, and the sharpness of the bound `μ ≥ 1` that the paper notes:
the product of two `|+⟩⟨+|`-type Krein states (`B` supported in the positive subspace, so
`Tr B = 1`) has `μ = 1` and `M_A = |+⟩⟨+|`. -/
theorem charges_instance :
    mu (kron !![(1 : ℝ), 0; 0, 0] !![(1 : ℝ), 0; 0, 0]) = 1 ∧
      MA (kron !![(1 : ℝ), 0; 0, 0] !![(1 : ℝ), 0; 0, 0]) = !![(1 : ℝ), 0; 0, 0] := by
  have h1 : Matrix.trace (eta11 * !![(1 : ℝ), 0; 0, 0]) = 1 := by
    rw [trace_fin_two]
    norm_num [eta11]
  have h2 : Matrix.trace (!![(1 : ℝ), 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [trace_fin_two]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [mu_kron, h1, h2, one_mul]
  · rw [MA_kron, h1, one_smul]

end KreinMarginalCharges

#print axioms KreinMarginalCharges.partial_trace_krein_selfadjoint
#print axioms KreinMarginalCharges.partial_trace_trace
#print axioms KreinMarginalCharges.partial_trace_trace_one
#print axioms KreinMarginalCharges.partialTraceB_kron
#print axioms KreinMarginalCharges.eta4_mul_kron
#print axioms KreinMarginalCharges.partialTraceB_eta4_kron
#print axioms KreinMarginalCharges.partialTraceB_separable
#print axioms KreinMarginalCharges.marginal_of_separable
#print axioms KreinMarginalCharges.mu_eq_trace
#print axioms KreinMarginalCharges.MA_eq_partialTrace
#print axioms KreinMarginalCharges.mu_D1
#print axioms KreinMarginalCharges.mu_D2
#print axioms KreinMarginalCharges.MA_D1
#print axioms KreinMarginalCharges.MA_D2
#print axioms KreinMarginalCharges.MA_D1_not_posSemidef
#print axioms KreinMarginalCharges.MA_D2_posSemidef
#print axioms KreinMarginalCharges.mu_kron
#print axioms KreinMarginalCharges.MA_kron
#print axioms KreinMarginalCharges.charges_nonneg_separable
#print axioms KreinMarginalCharges.D1_trace_eta
#print axioms KreinMarginalCharges.D2_trace_eta
#print axioms KreinMarginalCharges.partialTraceB_D1
#print axioms KreinMarginalCharges.partialTraceB_D2
#print axioms KreinMarginalCharges.trace_MA_D1
#print axioms KreinMarginalCharges.trace_MA_D2
#print axioms KreinMarginalCharges.mu_not_trace_MA
#print axioms KreinMarginalCharges.MA_D1_negative_direction
#print axioms KreinMarginalCharges.partialTraceB_separable_posSemidef
#print axioms KreinMarginalCharges.trace_eta11_finset_sum
#print axioms KreinMarginalCharges.marginal_of_separable_is_krein
#print axioms KreinMarginalCharges.partialTraceB_eq_sum_conj
#print axioms KreinMarginalCharges.partialTraceB_posSemidef
#print axioms KreinMarginalCharges.charges_instance

