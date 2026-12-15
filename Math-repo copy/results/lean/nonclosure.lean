/-
  Machine-checked finite-dimensional core of paper E (Krein-space entanglement),
  Theorems 4.5 and Corollary 4.6 / Corollary 4.8:

  **the η-separable set is not closed, so no continuous entanglement measure is
  faithful.**

  The paper's Theorem 4.5 states that for `0 < ε ≤ (√5 − 1)/2` the state
  `ρ_ε = η D_ε` with `D_ε = diag(3 + 2ε, 2 + ε, 1 + ε, 1)` is a convex combination
  of two product atoms,

      ρ_ε = p · ρ¹_A ⊗ ρ¹_B + (1 − p) · ρ²_A ⊗ ρ²_B,      p = ε(1 + ε),

  with `ρ¹_A = η diag(1 + 1/(1+ε), 1/(1+ε))`, `ρ¹_B = η diag(1 + 1/ε, 1/ε)`,
  `ρ²_A = ρ²_B = diag(1,0)`.  Corollary 4.6 observes that `ρ_ε → ρ₀` as `ε ↓ 0`
  while `ρ₀` is entangled (Theorem 4.4, formalised elsewhere), and Corollary 4.8
  concludes that a continuous `M` vanishing on the η-separable states vanishes at
  the entangled point `ρ₀`.

  This file formalises exactly that chain, except that the topological step is
  replaced by the explicit `ε`-bounds the argument actually uses (the task
  specifies this: filters are not needed, a Lipschitz bound is).

  * §1  conventions: `eta11`, `eta4`, `kron`, `Dmat` (verbatim from
        `results/lean/krein_ppt_witness.lean` and `results/lean/moment_identities.lean`).
  * §2  the single-factor Krein states `η · diag(1+t, t)`.
  * §3  the family `Deps ε` and its `κ`-normalisation.
  * §4  (item m2.1) `eps_state_separable`: the explicit convex decomposition,
        both in the `D`-picture and in the paper's `ρ`-picture, together with the
        four scalar identities of the paper's display and the convexity of `p`.
  * §5  (item m2.2) the explicit bound `|Deps ε − Deps 0| ≤ 21ε`.
  * §6  (item m2.3) `no_continuity_no_faithful`: the abstract Lipschitz lemma and
        its matrix form, plus a version where the Lipschitz bound is taken with
        respect to an explicit entrywise norm.
  * §7  why the decomposition has to degenerate: the second factor's `++` entry
        is `1 + 1/ε`, which is unbounded.

  Everything is stated over `ℝ`, a choice of witness rather than a limit of Mathlib:
  `ℂ` does carry a `PartialOrder` under `open scoped ComplexOrder`, so
  `Matrix.PosSemidef` can be stated over `ℂ`.  The paper's atoms are real
  symmetric diagonal matrices, so nothing is lost.

  Do not redo (assigned to the first swarm / other members): Lemma 1.3 of the
  channels paper, Theorem 4.3 of this paper, Theorem 7.4 of the tower, Corollary
  14.6, channels Theorem 3.1(iii), and paper E's Theorem 4.4
  (`D = diag(3,2,1,1)` is η-entangled) and Corollary 4.2 (the moment
  inequalities).  This file uses Theorem 4.4 only as an *external* input: the
  "faithful" half of Corollary 4.8 needs it, and it is not reproved here.
-/
import Mathlib

open Matrix

namespace KreinNonClosure

/-! ## §1. Conventions

`η` on a `(1,1)` factor has index `0 : Fin 2` equal to `+` and `1 : Fin 2` equal
to `−`.  On the two factors `eta4 p q = eta11 p.1 q.1 * eta11 p.2 q.2`, and
`kron A B` is the Kronecker product `kron A B (a,b) (a',b') = A a a' * B b b'`.
These are verbatim the definitions of `results/lean/krein_ppt_witness.lean`. -/

/-- `η` on a factor of signature `(1,1)`: index `0` is `+`, index `1` is `−`. -/
def eta11 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- `η` on the two factors, `η (a,b) (a',b') = eta11 a a' * eta11 b b'`. -/
def eta4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun p q => eta11 p.1 q.1 * eta11 p.2 q.2

/-- The Kronecker product `kron A B (a,b) (a',b') = A a a' * B b b'`. -/
def kron (A B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun p q => A p.1 q.1 * B p.2 q.2

/-- The `D`-picture of the one-mode atom with occupation `t ≥ 0`: `diag(1+t, t)`. -/
def Dmat (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 + t, 0; 0, t]

/-- A product atom in the `ρ`-picture: `(η D) ⊗ (η D')`.  Its `D`-picture is
`kron (Dmat t) (Dmat t')`, which is what §4 decomposes. -/
def atom (t t' : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  kron (eta11 * Dmat t) (eta11 * Dmat t')

/-! ## §2. The single-factor atoms are genuine Krein states -/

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

/-- `eta4` is definitionally the Kronecker product of `eta11` with itself. -/
lemma eta4_eq_kron : eta4 = kron eta11 eta11 := rfl

/-- The mixed-product property of the Kronecker product. -/
theorem kron_mul_kron (A A' B B' : Matrix (Fin 2) (Fin 2) ℝ) :
    kron (A * A') (B * B') = kron A B * kron A' B' := by
  ext p q
  simp only [kron, Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_prod_type]
  ring

/-- `η * diag(1+t, t) = diag(1+t, -t)`: the `+` mode keeps its weight, the `−` mode flips. -/
theorem eta_mul_Dmat (t : ℝ) : eta11 * Dmat t = !![1 + t, 0; 0, -t] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eta11, Dmat, Matrix.mul_apply, Fin.sum_univ_two]

/-- The Krein normalisation of a single-factor atom: `Tr(η · diag(1+t,t)) = 1` for all `t`. -/
theorem trace_eta_Dmat (t : ℝ) : Matrix.trace (eta11 * Dmat t) = 1 := by
  simp [Matrix.trace, Fin.sum_univ_two, eta_mul_Dmat]

/-- `diag(1+t, t)` is positive semidefinite for `t ≥ 0`. -/
theorem Dmat_posSemidef (t : ℝ) (ht : 0 ≤ t) : (Dmat t).PosSemidef := by
  have h : Dmat t = Matrix.diagonal ![1 + t, t] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Dmat]
  rw [h]
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> simp <;> linarith

/-- **A single-factor atom is a Krein state**: `diag(1+t,t) ⪰ 0` and `Tr(η diag(1+t,t)) = 1`
for every `t ≥ 0`.  This is the paper's "each displayed factor has the form
`η X diag(1+t,t)` with `t ≥ 0`, hence is a Krein state". -/
theorem Dmat_krein_state (t : ℝ) (ht : 0 ≤ t) :
    (Dmat t).PosSemidef ∧ Matrix.trace (eta11 * Dmat t) = 1 :=
  ⟨Dmat_posSemidef t ht, trace_eta_Dmat t⟩

/-! ## §3. The one-parameter family `D_ε = diag(3+2ε, 2+ε, 1+ε, 1)`

The index order on `Fin 2 × Fin 2` is `(+,+), (+,−), (−,+), (−,−)`, i.e. the paper's
`λ₁, λ₂, λ₃, λ₄`. -/

/-- The diagonal profile of `D_ε`. -/
def dvec (ε : ℝ) : Fin 2 × Fin 2 → ℝ := fun p =>
  if p.1 = 0 then (if p.2 = 0 then 3 + 2 * ε else 2 + ε) else (if p.2 = 0 then 1 + ε else 1)

/-- The `D`-picture of the family of Theorem 4.5: `D_ε = diag(3+2ε, 2+ε, 1+ε, 1)`. -/
def Deps (ε : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := Matrix.diagonal (dvec ε)

/-- `D₀ = diag(3,2,1,1)`, the `D`-picture of the limit state `ρ₀`. -/
def Dzero : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := Deps 0

/-- The paper's display order `(+,+), (+,−), (−,+), (−,−)` as a `Fin 4` indexing. -/
def idx : Fin 4 → Fin 2 × Fin 2
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (1, 0)
  | 3 => (1, 1)

theorem Deps_entries (ε : ℝ) :
    Deps ε ((0, 0) : Fin 2 × Fin 2) ((0, 0) : Fin 2 × Fin 2) = 3 + 2 * ε ∧
    Deps ε ((0, 1) : Fin 2 × Fin 2) ((0, 1) : Fin 2 × Fin 2) = 2 + ε ∧
    Deps ε ((1, 0) : Fin 2 × Fin 2) ((1, 0) : Fin 2 × Fin 2) = 1 + ε ∧
    Deps ε ((1, 1) : Fin 2 × Fin 2) ((1, 1) : Fin 2 × Fin 2) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Deps, dvec]

/-- `D_ε ⪰ 0` for `ε ≥ 0`. -/
theorem Deps_posSemidef (ε : ℝ) (hε : 0 ≤ ε) : (Deps ε).PosSemidef := by
  rw [Deps]
  apply Matrix.PosSemidef.diagonal
  intro p
  obtain ⟨a, b⟩ := p
  fin_cases a <;> fin_cases b <;> simp [dvec] <;> linarith

/-- **Every `D_ε` is `κ`-normalised**: `Tr(η D_ε) = 1`, for every real `ε`.  So the
whole family, including the endpoint `ε = 0`, lives in the Krein *state space*: the
non-closure of Corollary 4.6 happens inside the state space, not at its boundary. -/
theorem trace_eta4_Deps (ε : ℝ) : Matrix.trace (eta4 * Deps ε) = 1 := by
  rw [eta4_diag, Deps, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, eta11, dvec]
  norm_num
  ring

/-- `D_ε` is a Krein state for every `ε ≥ 0`. -/
theorem Deps_krein_state (ε : ℝ) (hε : 0 ≤ ε) :
    (Deps ε).PosSemidef ∧ Matrix.trace (eta4 * Deps ε) = 1 :=
  ⟨Deps_posSemidef ε hε, trace_eta4_Deps ε⟩

/-! ## §4. (item m2.1) Theorem 4.5: `ρ_ε` is a convex combination of two product atoms -/

/-- The weight `p = ε(1+ε)` of the first atom is nonnegative. -/
theorem eps_weight_nonneg (ε : ℝ) (hε : 0 < ε) : 0 ≤ ε * (1 + ε) := by nlinarith

/-- The bound `ε(1+ε) ≤ 1` (i.e. `ε ≤ (√5−1)/2`) is exactly `p ≤ 1`, so `p` and
`1 − p` are genuine convex weights. -/
theorem eps_weight_le_one (ε : ℝ) (hε : 0 < ε) (hb : ε * (1 + ε) ≤ 1) :
    0 ≤ ε * (1 + ε) ∧ ε * (1 + ε) ≤ 1 :=
  ⟨eps_weight_nonneg ε hε, hb⟩

/-- **Theorem 4.5, `D`-picture.**  For `ε > 0`,

`D_ε = ε(1+ε) • diag(1 + 1/(1+ε), 1/(1+ε)) ⊗ diag(1 + 1/ε, 1/ε) + (1 − ε(1+ε)) • diag(1,0) ⊗ diag(1,0)`.

The value of `ε` matters only through `ε > 0`: the identity is an algebraic one in `ε`,
and the hypothesis `ε(1+ε) ≤ 1` enters only for the *convexity* of the weights
(`eps_weight_le_one`). -/
theorem eps_state_separable (ε : ℝ) (hε : 0 < ε) :
    Deps ε = (ε * (1 + ε)) • kron (Dmat (1 / (1 + ε))) (Dmat (1 / ε))
      + (1 - ε * (1 + ε)) • kron (Dmat 0) (Dmat 0) := by
  have hε0 : ε ≠ 0 := ne_of_gt hε
  have h1ε : (1 + ε) ≠ 0 := by positivity
  ext p q
  rcases p with ⟨a, b⟩
  rcases q with ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp only [Deps, dvec, kron, Dmat, Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul] <;>
    norm_num <;> field_simp <;> ring

/-- **Theorem 4.5 in the paper's own (`ρ`-)picture**:

`ρ_ε = η D_ε = p · ρ¹_A ⊗ ρ¹_B + (1 − p) · ρ²_A ⊗ ρ²_B` with
`ρ¹_A = η diag(1 + 1/(1+ε), 1/(1+ε))`, `ρ¹_B = η diag(1 + 1/ε, 1/ε)`,
`ρ²_A = ρ²_B = η diag(1,0) = diag(1,0)`. -/
theorem eps_state_separable_rho (ε : ℝ) (hε : 0 < ε) :
    eta4 * Deps ε = (ε * (1 + ε)) • atom (1 / (1 + ε)) (1 / ε)
      + (1 - ε * (1 + ε)) • atom 0 0 := by
  rw [eps_state_separable ε hε, eta4_eq_kron, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    ← kron_mul_kron, ← kron_mul_kron]
  rfl

/-- The second atom really is `diag(1,0) ⊗ diag(1,0)`, as the paper writes it: with
`t = t' = 0` the two factors are `η · diag(1,0) = diag(1,0)`. -/
theorem atom_zero : atom 0 0 = kron !![(1 : ℝ), 0; 0, 0] !![(1 : ℝ), 0; 0, 0] := by
  ext p q
  rcases p with ⟨a, b⟩
  rcases q with ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    norm_num [atom, kron, eta11, Dmat, Matrix.mul_apply, Fin.sum_univ_two]

/-- Entries of one product atom, in the paper's display order: the diagonal of
`atom t t'` is `((1+t)(1+t'), -(1+t)t', -t(1+t'), t t')` (paper E, Lemma 4.1;
already machine-checked as `MomentIdentities.atom_diagonal` in
`results/lean/moment_identities.lean` — re-stated here only because this file has
`import Mathlib` only and cannot import it). -/
theorem atom_pp (t t' : ℝ) :
    atom t t' ((0, 0) : Fin 2 × Fin 2) ((0, 0) : Fin 2 × Fin 2) = (1 + t) * (1 + t') := by
  simp [atom, kron, eta_mul_Dmat]

theorem atom_pm (t t' : ℝ) :
    atom t t' ((0, 1) : Fin 2 × Fin 2) ((0, 1) : Fin 2 × Fin 2) = -((1 + t) * t') := by
  simp [atom, kron, eta_mul_Dmat]

theorem atom_mp (t t' : ℝ) :
    atom t t' ((1, 0) : Fin 2 × Fin 2) ((1, 0) : Fin 2 × Fin 2) = -(t * (1 + t')) := by
  simp [atom, kron, eta_mul_Dmat]

theorem atom_mm (t t' : ℝ) :
    atom t t' ((1, 1) : Fin 2 × Fin 2) ((1, 1) : Fin 2 × Fin 2) = t * t' := by
  simp [atom, kron, eta_mul_Dmat]

/-- **The paper's display, first half.**  With `b = 1/(1+ε)` and `b' = 1/ε`, the
diagonal of `ρ¹_A ⊗ ρ¹_B` is
`((2+ε)/ε, −(2+ε)/(ε(1+ε)), −1/ε, 1/(ε(1+ε)))`. -/
theorem eps_atom_diagonal (ε : ℝ) (hε : 0 < ε) :
    atom (1 / (1 + ε)) (1 / ε) ((0, 0) : Fin 2 × Fin 2) ((0, 0) : Fin 2 × Fin 2)
        = (2 + ε) / ε ∧
    atom (1 / (1 + ε)) (1 / ε) ((0, 1) : Fin 2 × Fin 2) ((0, 1) : Fin 2 × Fin 2)
        = -((2 + ε) / (ε * (1 + ε))) ∧
    atom (1 / (1 + ε)) (1 / ε) ((1, 0) : Fin 2 × Fin 2) ((1, 0) : Fin 2 × Fin 2)
        = -(1 / ε) ∧
    atom (1 / (1 + ε)) (1 / ε) ((1, 1) : Fin 2 × Fin 2) ((1, 1) : Fin 2 × Fin 2)
        = 1 / (ε * (1 + ε)) := by
  have hε0 : ε ≠ 0 := ne_of_gt hε
  have h1ε : (1 + ε) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [atom_pp]; field_simp; ring
  · rw [atom_pm]; field_simp; ring
  · rw [atom_mp]; field_simp; ring
  · rw [atom_mm]; field_simp

/-- **The paper's display, second half (the four scalar identities).**

`p(2+ε)/ε + (1−p) = 3+2ε`, `−p(2+ε)/(ε(1+ε)) = −(2+ε)`, `−p/ε = −(1+ε)`,
`p/(ε(1+ε)) = 1`, for `p = ε(1+ε)`.  These are literally the numbers the paper
prints after "Multiplying by `p = ε(1+ε)` and adding". -/
theorem eps_display (ε : ℝ) (hε : 0 < ε) :
    ε * (1 + ε) * ((2 + ε) / ε) + (1 - ε * (1 + ε)) = 3 + 2 * ε ∧
    -(ε * (1 + ε) * ((2 + ε) / (ε * (1 + ε)))) = -(2 + ε) ∧
    -(ε * (1 + ε) * (1 / ε)) = -(1 + ε) ∧
    ε * (1 + ε) * (1 / (ε * (1 + ε))) = 1 := by
  have hε0 : ε ≠ 0 := ne_of_gt hε
  have h1ε : (1 + ε) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals field_simp <;> ring

/-- **The display, assembled**: the diagonal of `ρ_ε = η D_ε` is
`(3+2ε, −(2+ε), −(1+ε), 1)`.  This is the paper's "which is `ρ_ε`". -/
theorem rho_diagonal_entries (ε : ℝ) (hε : 0 < ε) :
    (eta4 * Deps ε) ((0, 0) : Fin 2 × Fin 2) ((0, 0) : Fin 2 × Fin 2) = 3 + 2 * ε ∧
    (eta4 * Deps ε) ((0, 1) : Fin 2 × Fin 2) ((0, 1) : Fin 2 × Fin 2) = -(2 + ε) ∧
    (eta4 * Deps ε) ((1, 0) : Fin 2 × Fin 2) ((1, 0) : Fin 2 × Fin 2) = -(1 + ε) ∧
    (eta4 * Deps ε) ((1, 1) : Fin 2 × Fin 2) ((1, 1) : Fin 2 × Fin 2) = 1 := by
  have hε0 : ε ≠ 0 := ne_of_gt hε
  have h1ε : (1 + ε) ≠ 0 := by positivity
  have h := eps_state_separable_rho ε hε
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [h] <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, atom_pp, atom_pm, atom_mp,
      atom_mm] <;>
    field_simp <;> ring

/-- **Both atoms of the decomposition are products of genuine Krein states**, i.e. the
decomposition of Theorem 4.5 really is an η-separable one: `ρ¹_A`, `ρ¹_B`, `ρ²_A = ρ²_B`
are `η · diag(1+t,t)` with `t = 1/(1+ε)`, `1/ε`, `0 ≥ 0`. -/
theorem eps_atoms_are_krein_states (ε : ℝ) (hε : 0 < ε) :
    (Dmat (1 / (1 + ε))).PosSemidef ∧ Matrix.trace (eta11 * Dmat (1 / (1 + ε))) = 1 ∧
    (Dmat (1 / ε)).PosSemidef ∧ Matrix.trace (eta11 * Dmat (1 / ε)) = 1 ∧
    (Dmat 0).PosSemidef ∧ Matrix.trace (eta11 * Dmat 0) = 1 := by
  have h1 : 0 ≤ 1 / (1 + ε) := by positivity
  have h2 : 0 ≤ 1 / ε := by positivity
  exact ⟨(Dmat_krein_state _ h1).1, (Dmat_krein_state _ h1).2,
    (Dmat_krein_state _ h2).1, (Dmat_krein_state _ h2).2,
    (Dmat_krein_state 0 le_rfl).1, (Dmat_krein_state 0 le_rfl).2⟩

/-- **Item m2.1, assembled.**  For `0 < ε` with `ε(1+ε) ≤ 1` the state `ρ_ε = η D_ε` is a
*convex* combination of two products of single-factor Krein states. -/
theorem eps_state_separable_convex (ε : ℝ) (hε : 0 < ε) (hb : ε * (1 + ε) ≤ 1) :
    eta4 * Deps ε = (ε * (1 + ε)) • atom (1 / (1 + ε)) (1 / ε)
        + (1 - ε * (1 + ε)) • atom 0 0 ∧
    0 ≤ ε * (1 + ε) ∧ ε * (1 + ε) ≤ 1 ∧
    (Dmat (1 / (1 + ε))).PosSemidef ∧ Matrix.trace (eta11 * Dmat (1 / (1 + ε))) = 1 ∧
    (Dmat (1 / ε)).PosSemidef ∧ Matrix.trace (eta11 * Dmat (1 / ε)) = 1 ∧
    (Dmat 0).PosSemidef ∧ Matrix.trace (eta11 * Dmat 0) = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := eps_atoms_are_krein_states ε hε
  exact ⟨eps_state_separable_rho ε hε, eps_weight_nonneg ε hε, hb, h1, h2, h3, h4, h5, h6⟩

/-- **"η-separable", for this batch.**  A `ρ`-picture state is η-separable if it is a
finite convex combination of products `(η A) ⊗ (η B)` of genuine single-factor Krein
states — the paper's definition, specialised to two atoms (which is all Theorem 4.5 and
Remark 3.4 need; the general finite case is `results/lean/krein_ppt_witness.lean`'s
`separable_entry_lower`). -/
def IsEtaSeparable (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) : Prop :=
  ∃ (w : Fin 2 → ℝ) (A B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
    (∀ i, (A i).PosSemidef ∧ Matrix.trace (eta11 * A i) = 1) ∧
    (∀ i, (B i).PosSemidef ∧ Matrix.trace (eta11 * B i) = 1) ∧
    ρ = ∑ i, w i • kron (eta11 * A i) (eta11 * B i)

/-- **Theorem 4.5 as a separability statement**: for `0 < ε` with `ε(1+ε) ≤ 1` the
`ρ`-picture state `ρ_ε = η D_ε` *is* η-separable, with the explicit two atoms and
weights. -/
theorem eps_isEtaSeparable (ε : ℝ) (hε : 0 < ε) (hb : ε * (1 + ε) ≤ 1) :
    IsEtaSeparable (eta4 * Deps ε) := by
  refine ⟨![ε * (1 + ε), 1 - ε * (1 + ε)],
    ![Dmat (1 / (1 + ε)), Dmat 0], ![Dmat (1 / ε), Dmat 0], ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa using eps_weight_nonneg ε hε
    · simpa using (by linarith : (0 : ℝ) ≤ 1 - ε * (1 + ε))
  · simp [Fin.sum_univ_two]
  · intro i
    fin_cases i
    · exact Dmat_krein_state _ (by positivity)
    · exact Dmat_krein_state 0 le_rfl
  · intro i
    fin_cases i
    · exact Dmat_krein_state _ (by positivity)
    · exact Dmat_krein_state 0 le_rfl
  · rw [Fin.sum_univ_two, eps_state_separable_rho ε hε]
    rfl

/-! ## §5. (item m2.2) `D_ε → D₀` with an explicit bound -/

theorem eps_entry_diff_pp (ε : ℝ) :
    Deps ε ((0, 0) : Fin 2 × Fin 2) ((0, 0) : Fin 2 × Fin 2)
      - Deps 0 ((0, 0) : Fin 2 × Fin 2) ((0, 0) : Fin 2 × Fin 2) = 2 * ε := by
  simp [Deps, dvec]

theorem eps_entry_diff_pm (ε : ℝ) :
    Deps ε ((0, 1) : Fin 2 × Fin 2) ((0, 1) : Fin 2 × Fin 2)
      - Deps 0 ((0, 1) : Fin 2 × Fin 2) ((0, 1) : Fin 2 × Fin 2) = ε := by
  simp [Deps, dvec]

theorem eps_entry_diff_mp (ε : ℝ) :
    Deps ε ((1, 0) : Fin 2 × Fin 2) ((1, 0) : Fin 2 × Fin 2)
      - Deps 0 ((1, 0) : Fin 2 × Fin 2) ((1, 0) : Fin 2 × Fin 2) = ε := by
  simp [Deps, dvec]

theorem eps_entry_diff_mm (ε : ℝ) :
    Deps ε ((1, 1) : Fin 2 × Fin 2) ((1, 1) : Fin 2 × Fin 2)
      - Deps 0 ((1, 1) : Fin 2 × Fin 2) ((1, 1) : Fin 2 × Fin 2) = 0 := by
  simp [Deps, dvec]

lemma Deps_diag_entry (ε : ℝ) (p : Fin 2 × Fin 2) : Deps ε p p = dvec ε p := by
  simp [Deps]

lemma abs_dvec_diff (ε : ℝ) (hε : 0 < ε) (p : Fin 2 × Fin 2) :
    |dvec ε p - dvec 0 p| ≤ 2 * ε := by
  obtain ⟨a, b⟩ := p
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp only [dvec, ha, hb, if_true, if_false] <;>
    rw [abs_le] <;> constructor <;> linarith

/-- The diagonal entries of `D_ε` are within `2ε` of those of `D₀` (the exact
differences are `2ε, ε, ε, 0`). -/
theorem dist_le_two_eps (ε : ℝ) (hε : 0 < ε) (p : Fin 2 × Fin 2) :
    |Deps ε p p - Deps 0 p p| ≤ 2 * ε := by
  rw [Deps_diag_entry, Deps_diag_entry]
  exact abs_dvec_diff ε hε p

/-- **Item m2.2 (`limit_of_separable_is_3211`).**  For every `ε > 0` and every one of
the four diagonal entries, `|D_ε − D₀| ≤ 21 ε`.  Stated for all `p : Fin 2 × Fin 2`,
which is exactly the four diagonal entries; `limit_of_separable_is_3211_idx` gives the
paper's order.  A bound, not a filter limit: this is what Corollary 4.6's argument uses,
and it is *uniform* in `p`. -/
theorem limit_of_separable_is_3211 (ε : ℝ) (hε : 0 < ε) (p : Fin 2 × Fin 2) :
    |Deps ε p p - Deps 0 p p| ≤ 21 * ε :=
  le_trans (dist_le_two_eps ε hε p) (by linarith)

/-- **Item m2.2 in the paper's display order** `λ₁, λ₂, λ₃, λ₄`. -/
theorem limit_of_separable_is_3211_idx (ε : ℝ) (hε : 0 < ε) (j : Fin 4) :
    |Deps ε (idx j) (idx j) - Deps 0 (idx j) (idx j)| ≤ 21 * ε :=
  limit_of_separable_is_3211 ε hε (idx j)

/-- `D₀ = diag(3,2,1,1)` entry by entry. -/
theorem Dzero_entries :
    Dzero ((0, 0) : Fin 2 × Fin 2) ((0, 0) : Fin 2 × Fin 2) = 3 ∧
    Dzero ((0, 1) : Fin 2 × Fin 2) ((0, 1) : Fin 2 × Fin 2) = 2 ∧
    Dzero ((1, 0) : Fin 2 × Fin 2) ((1, 0) : Fin 2 × Fin 2) = 1 ∧
    Dzero ((1, 1) : Fin 2 × Fin 2) ((1, 1) : Fin 2 × Fin 2) = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := Deps_entries 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Dzero] using h1
  · simpa [Dzero] using h2
  · simpa [Dzero] using h3
  · simpa [Dzero] using h4

/-- **The limit `D₀ = diag(3,2,1,1)` is itself a Krein state** — so Corollary 4.6 is
a statement about the state space, not about its closure. -/
theorem Dzero_krein_state : Dzero.PosSemidef ∧ Matrix.trace (eta4 * Dzero) = 1 := by
  have h := Deps_krein_state 0 le_rfl
  exact ⟨by simpa [Dzero] using h.1, by simpa [Dzero] using h.2⟩

/-! ## §6. (item m2.3) `no_continuity_no_faithful`

The paper's Corollary 4.8: a continuous `M` vanishing on every η-separable state
vanishes at `ρ₀`, which is entangled.  The topological step is
`M(ρ₀) = lim_{ε↓0} M(ρ_ε) = 0`.  We replace the limit by the explicit bound of §5,
which is all the argument uses.  `eq_zero_of_lipschitz_vanishing` is the purely
analytic core; the matrix statements below are its instantiations. -/

/-- **The analytic core of Corollary 4.8.**  Let `f : ℝ → ℝ` vanish on `(0, ε₀]` and
satisfy `|f ε − f 0| ≤ C ε` there.  Then `f 0 = 0`.  (No filters, no topology: the
`ε`-bound alone forces the value at the limit point.) -/
theorem eq_zero_of_lipschitz_vanishing (f : ℝ → ℝ) (C ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hvan : ∀ ε, 0 < ε → ε ≤ ε₀ → f ε = 0)
    (hlip : ∀ ε, 0 < ε → ε ≤ ε₀ → |f ε - f 0| ≤ C * ε) : f 0 = 0 := by
  have key : ∀ ε, 0 < ε → ε ≤ ε₀ → |f 0| ≤ C * ε := by
    intro ε h1 h2
    have h := hlip ε h1 h2
    rw [hvan ε h1 h2, zero_sub, abs_neg] at h
    exact h
  by_cases hz : f 0 = 0
  · exact hz
  have ha : 0 < |f 0| := abs_pos.mpr hz
  by_cases hC : C ≤ 0
  · have h1 : |f 0| ≤ C * min ε₀ 1 := key _ (lt_min hε₀ one_pos) (min_le_left _ _)
    have h3 : (0 : ℝ) ≤ min ε₀ 1 := (lt_min hε₀ one_pos).le
    nlinarith
  · have hCpos : 0 < C := not_le.mp hC
    have h1 : |f 0| ≤ C * min ε₀ (|f 0| / (2 * C)) :=
      key _ (lt_min hε₀ (by positivity)) (min_le_left _ _)
    have h2 : C * min ε₀ (|f 0| / (2 * C)) ≤ C * (|f 0| / (2 * C)) := by
      have h4 : (0 : ℝ) < |f 0| / (2 * C) := by positivity
      have h5 : min ε₀ (|f 0| / (2 * C)) ≤ |f 0| / (2 * C) := min_le_right _ _
      nlinarith
    have h3 : C * (|f 0| / (2 * C)) = |f 0| / 2 := by
      field_simp
    linarith

/-- **Item m2.3 (`no_continuity_no_faithful`), matrix form.**  If `M` vanishes on all
the states `D_ε` for `ε ∈ (0, ε₀]` and is `ε`-continuous at `D₀` in the sense
`|M(D_ε) − M(D₀)| ≤ C ε`, then `M(D₀) = 0`.

Together with Theorem 4.4 (`D₀ = diag(3,2,1,1)` is entangled) this is Corollary 4.8:
a continuous `M` that vanishes on the η-separable states cannot be faithful.  The
entangled-ness of `D₀` is *not* reproved here (it is another member's item; see
`results/lean/moment_identities.lean` and Theorem 4.4 of the paper). -/
theorem no_continuity_no_faithful (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ → ℝ)
    (C ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hvan : ∀ ε, 0 < ε → ε ≤ ε₀ → M (Deps ε) = 0)
    (hcont : ∀ ε, 0 < ε → ε ≤ ε₀ → |M (Deps ε) - M (Deps 0)| ≤ C * ε) :
    M (Deps 0) = 0 :=
  eq_zero_of_lipschitz_vanishing (fun ε => M (Deps ε)) C ε₀ hε₀ hvan hcont

/-- **Corollary 4.8 with "vanishes on every η-separable state" literally as the
hypothesis.**  If `M` vanishes on every η-separable `ρ`, and `M` is `ε`-continuous at
`ρ₀` along the family `ρ_ε` in the sense `|M(ρ_ε) − M(ρ₀)| ≤ C ε`, and every
`ε ∈ (0, ε₀]` satisfies `ε(1+ε) ≤ 1`, then `M(ρ₀) = 0`.

`ρ₀` is entangled by Theorem 4.4 of the paper, so this says: no continuous `M` that
vanishes on the η-separable states is faithful.  Theorem 4.4 itself is another
member's item and is not reproved here. -/
theorem no_continuity_no_faithful_of_separable
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ → ℝ) (C ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hbound : ∀ ε, 0 < ε → ε ≤ ε₀ → ε * (1 + ε) ≤ 1)
    (hsep : ∀ ρ, IsEtaSeparable ρ → M ρ = 0)
    (hcont : ∀ ε, 0 < ε → ε ≤ ε₀ →
      |M (eta4 * Deps ε) - M (eta4 * Deps 0)| ≤ C * ε) :
    M (eta4 * Deps 0) = 0 := by
  refine eq_zero_of_lipschitz_vanishing (fun ε => M (eta4 * Deps ε)) C ε₀ hε₀ ?_ hcont
  intro ε h1 h2
  exact hsep _ (eps_isEtaSeparable ε h1 (hbound ε h1 h2))

/-- The entrywise `ℓ¹` distance between two `2 × 2`-by-`2 × 2` matrices. -/
def matDist (X Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) : ℝ := ∑ p, ∑ q, |X p q - Y p q|

lemma diagDiff (ε : ℝ) (p q : Fin 2 × Fin 2) :
    Deps ε p q - Deps 0 p q = if p = q then (dvec ε p - dvec 0 p) else 0 := by
  by_cases h : p = q <;> simp [Deps, h]

lemma matDist_Deps (ε : ℝ) :
    matDist (Deps ε) (Deps 0) = ∑ p : Fin 2 × Fin 2, |dvec ε p - dvec 0 p| := by
  simp only [matDist, diagDiff]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [Ne.symm hq]
  · intro h
    exact absurd (Finset.mem_univ p) h

lemma sum_abs_dvec (ε : ℝ) (hε : 0 < ε) :
    (∑ p : Fin 2 × Fin 2, |dvec ε p - dvec 0 p|) = 4 * ε := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, dvec]
  norm_num
  rw [abs_of_pos hε]
  ring

/-- The exact entrywise `ℓ¹` distance from `D_ε` to `D₀` is `4ε`. -/
theorem matDist_Deps_eq (ε : ℝ) (hε : 0 < ε) : matDist (Deps ε) (Deps 0) = 4 * ε := by
  rw [matDist_Deps, sum_abs_dvec ε hε]

theorem matDist_Deps_le (ε : ℝ) (hε : 0 < ε) : matDist (Deps ε) (Deps 0) ≤ 21 * ε := by
  rw [matDist_Deps_eq ε hε]; linarith

/-- **Item m2.3 with an honest Lipschitz hypothesis.**  If `M` is Lipschitz with
constant `L ≥ 0` with respect to the explicit entrywise distance `matDist` (so `M` is
continuous in the strongest sense one could ask for), and `M` vanishes on the
η-separable family `D_ε`, then `M(D₀) = 0`.  The `ε`-bound of §5 enters through
`matDist (D_ε) (D₀) = 4ε ≤ 21ε`. -/
theorem no_continuity_no_faithful_of_lipschitz
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ → ℝ) (L ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hL : 0 ≤ L)
    (hvan : ∀ ε, 0 < ε → ε ≤ ε₀ → M (Deps ε) = 0)
    (hM : ∀ X Y, |M X - M Y| ≤ L * matDist X Y) : M (Deps 0) = 0 := by
  refine no_continuity_no_faithful M (21 * L) ε₀ hε₀ hvan ?_
  intro ε h1 h2
  refine le_trans (hM (Deps ε) (Deps 0)) ?_
  have h := matDist_Deps_le ε h1
  nlinarith

/-- **Corollary 4.6, filter-free.**  Let `S` be any set of `4 × 4` matrices — morally the
set of states admitting an η-separable decomposition — that contains the whole family
`D_ε`, `ε ∈ (0, ε₀]`, but not the limit `D₀`.  Then `S` is not closed in the entrywise
metric `matDist`: for every `δ > 0` there is a point of `S` within `δ` of `D₀`.  This is
"the closure of the η-separable set contains a state that is not η-separable", with the
limit expressed by an explicit `ε`-bound instead of a topology.

The hypothesis `Deps 0 ∉ S` is Theorem 4.4 of the paper (that `diag(3,2,1,1)` is
η-entangled), which is another member's item and is *not* proved here. -/
theorem not_closed_core (S : Set (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ))
    (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hS : ∀ ε, 0 < ε → ε ≤ ε₀ → Deps ε ∈ S)
    (h0 : Deps 0 ∉ S) :
    ∃ X, X ∉ S ∧ ∀ δ, 0 < δ → ∃ Y ∈ S, matDist Y X < δ := by
  refine ⟨Deps 0, h0, fun δ hδ => ?_⟩
  refine ⟨Deps (min ε₀ (δ / 8)), hS _ (by positivity) (min_le_left _ _), ?_⟩
  rw [matDist_Deps_eq _ (by positivity)]
  have hle : min ε₀ (δ / 8) ≤ δ / 8 := min_le_right _ _
  linarith

/-! ## §7. The singularity: why the decomposition cannot be continuous at `ε = 0`

The weight `p = ε(1+ε)` tends to `0` as `ε ↓ 0`, so the first atom has to carry the
whole limit; and its `B`-factor is `diag(1 + 1/ε, 1/ε)`, whose `++` entry diverges.
This is the mechanism of the non-closure: no *fixed* separable decomposition survives
the limit. -/

/-- The `++` entry of the second factor of the first atom, `1 + 1/ε`. -/
theorem eps_second_factor_entry (ε : ℝ) : Dmat (1 / ε) 0 0 = 1 + 1 / ε := by
  simp [Dmat]

/-- **The `B`-factor is unbounded**: for every bound `N` there is `ε ∈ (0,1]` whose
second factor has `++` entry `≥ N`.  Hence there is no bound on the single-factor
states occurring in the decompositions `D_ε = p·A_ε ⊗ B_ε + (1−p)·A₀ ⊗ B₀` as `ε ↓ 0`. -/
theorem atom_factor_unbounded (N : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ N ≤ Dmat (1 / ε) 0 0 := by
  refine ⟨1 / (|N| + 2), by positivity, ?_, ?_⟩
  · rw [div_le_one (by positivity)]; linarith [abs_nonneg N]
  · have h2 : Dmat (1 / (1 / (|N| + 2))) 0 0 = 1 + |N| + 2 := by
      simp [Dmat]
      field_simp; ring
    rw [h2]
    linarith [le_abs_self N]

end KreinNonClosure

namespace KreinNonClosure

#print axioms eta11_apply
#print axioms eta4_diag
#print axioms eta4_eq_kron
#print axioms kron_mul_kron
#print axioms eta_mul_Dmat
#print axioms trace_eta_Dmat
#print axioms Dmat_posSemidef
#print axioms Dmat_krein_state
#print axioms Deps_entries
#print axioms Deps_posSemidef
#print axioms trace_eta4_Deps
#print axioms Deps_krein_state
#print axioms eps_weight_nonneg
#print axioms eps_weight_le_one
#print axioms eps_state_separable
#print axioms eps_state_separable_rho
#print axioms atom_zero
#print axioms atom_pp
#print axioms atom_pm
#print axioms atom_mp
#print axioms atom_mm
#print axioms eps_atom_diagonal
#print axioms eps_display
#print axioms rho_diagonal_entries
#print axioms eps_atoms_are_krein_states
#print axioms eps_state_separable_convex
#print axioms eps_entry_diff_pp
#print axioms eps_entry_diff_pm
#print axioms eps_entry_diff_mp
#print axioms eps_entry_diff_mm
#print axioms Deps_diag_entry
#print axioms abs_dvec_diff
#print axioms dist_le_two_eps
#print axioms limit_of_separable_is_3211
#print axioms limit_of_separable_is_3211_idx
#print axioms Dzero_entries
#print axioms Dzero_krein_state
#print axioms eq_zero_of_lipschitz_vanishing
#print axioms no_continuity_no_faithful
#print axioms IsEtaSeparable
#print axioms eps_isEtaSeparable
#print axioms no_continuity_no_faithful_of_separable
#print axioms matDist
#print axioms diagDiff
#print axioms matDist_Deps
#print axioms sum_abs_dvec
#print axioms matDist_Deps_eq
#print axioms matDist_Deps_le
#print axioms no_continuity_no_faithful_of_lipschitz
#print axioms eps_second_factor_entry
#print axioms not_closed_core
#print axioms atom_factor_unbounded

end KreinNonClosure
