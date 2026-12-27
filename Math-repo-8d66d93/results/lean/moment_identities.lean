/-
  Machine-checked finite-dimensional core of paper E, Corollary 4.2:
  the *corrected* moment identities.

  The paper printed `λ₂ = -Σ p b'` and `λ₃ = -Σ p b`.  The correct identities are

      λ₁ = Σ p (1+b)(1+b'),   λ₂ = -Σ p (1+b)b',
      λ₃ = -Σ p b(1+b'),      λ₄ =  Σ p b b',

  i.e. the middle two entries carry an extra factor `(1+b)`, respectively `(1+b')`.
  The two printed identities are *false*; see `printed_lambda2_false` and
  `printed_lambda3_false`, which refute them with the single atom `b = b' = 1`.

  Conventions (matching the paper).  A one-mode `D`-picture is
  `A = diag(1+t, t)` with occupation `t ≥ 0` (`Dmat t`); on a factor of signature
  `(1,1)` the index `0 : Fin 2` is `+` and `1 : Fin 2` is `−`, and `η = diag(1,-1)`
  (`eta11`).  The two-mode object is indexed by `Fin 2 × Fin 2`, ordered
  `(+,+), (+,−), (−,+), (−,−)`, which correspond to `λ₁, λ₂, λ₃, λ₄`; `idx` records the
  correspondence.  The Kronecker product is `kron A B (a,c) (b,d) = A a b * B c d`, and
  a product atom is `atom t t' = (η_A A) ⊗ (η_B B)`: note `atom t t'` is definitionally
  `kron (η * Dmat t) (η * Dmat t')`, and `atom_eq_eta_kron` identifies it with
  `kron η η * kron (Dmat t) (Dmat t')`.

  Everything is stated over `ℝ`, a choice of witness rather than a limit of Mathlib:
  `ℂ` does carry a `PartialOrder` under `open scoped ComplexOrder`, so
  `Matrix.PosSemidef` can be stated over `ℂ`.  The paper's atoms are real symmetric
  diagonal matrices, so nothing is lost.  No order-theoretic hypothesis on matrices is
  used below beyond the nonnegativity of `b`, `b'` and of the weights `p`.

  Contents.
  * `eta_mul_Dmat`         : `η * diag(1+t,t) = diag(1+t,-t)`.
  * `atom_pp`, `atom_pm`, `atom_mp`, `atom_mm`, `atom_diagonal` :
        the diagonal of one product atom is `((1+t)(1+t'), -(1+t)t', -t(1+t'), t t')`.
  * `atom_mp_add_mm`       : on one atom, `λ₃ + λ₄ = -t`; `atom_pm_add_mm`: `λ₂ + λ₄ = -t'`.
  * `printed_lambda2_false`, `printed_lambda3_false` :
        the printed identities `λ₂ = -t'`, `λ₃ = -t` fail already for `t = t' = 1`.
  * `kron_mul_kron`, `atom_eq_eta_kron` : `atom t t' = (η⊗η)(D⊗D')`.
  * `lam_apply`, `lam_pp`, `lam_pm`, `lam_mp`, `lam_mm`, `lam_vec` :
        the diagonal of a convex combination of atoms, in vector form.
  * `lam_mp_add_lam_mm`    : `λ₃ + λ₄ = -Σ p b` for the combination;
    `lam_pm_add_lam_mm`    : `λ₂ + λ₄ = -Σ p b'` — this is why the printed forms look right.
  * `lam_pp_ge_one`        : `1 ≤ λ₁` (the margin, from `Σ p = 1` and `b, b' ≥ 0`);
    `lam_pp_sub_one`       : exactly `λ₁ - 1 = Σ p (b + b' + b b')`.
  * `lam_pm_nonpos`, `lam_mm_nonneg`, `lam_mp_add_lam_mm_nonpos` : signs.
  * `moment_consequences`  : the bundle `λ₁ ≥ 1`, `λ₂ ≤ 0`, `λ₃+λ₄ = -Σ p b ≤ 0`, `λ₄ ≥ 0`.
  * `two_atom_check`       : a concrete two-atom combination, `λ = (5, -3, -2, 1)`.
-/
import Mathlib

namespace MomentIdentities

open Matrix

/-- `η` on a factor of signature `(1,1)`: index `0` is `+`, index `1` is `−`. -/
def eta11 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- The `D`-picture of a one-mode atom: `A = diag(1+t, t)`. -/
def Dmat (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 + t, 0; 0, t]

/-- The Kronecker product, `kron A B (a,c) (b,d) = A a b * B c d`. -/
def kron (A B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun p q => A p.1 q.1 * B p.2 q.2

/-- The product atom `(η_A A) ⊗ (η_B B)` with `A = diag(1+t,t)`, `B = diag(1+t',t')`. -/
def atom (t t' : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  kron (eta11 * Dmat t) (eta11 * Dmat t')

/-- The mixed-product property of the Kronecker product. -/
theorem kron_mul_kron (A A' B B' : Matrix (Fin 2) (Fin 2) ℝ) :
    kron (A * A') (B * B') = kron A B * kron A' B' := by
  ext p q
  simp only [kron, Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_prod_type]
  ring

/-- `atom t t' = (η ⊗ η) * (D ⊗ D')`: the atom is the `η`-signed `D`-picture on each factor. -/
theorem atom_eq_eta_kron (t t' : ℝ) :
    atom t t' = kron eta11 eta11 * kron (Dmat t) (Dmat t') := by
  rw [← kron_mul_kron]
  rfl

/-- (1) `η * diag(1+t, t) = diag(1+t, -t)`: the `+` mode keeps its weight, the `−` mode
changes sign. -/
theorem eta_mul_Dmat (t : ℝ) : eta11 * Dmat t = !![1 + t, 0; 0, -t] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eta11, Dmat, Matrix.mul_apply, Fin.sum_univ_two]

/-- `λ₁`-entry of one product atom: `(+,+)` is `(1+t)(1+t')`. -/
theorem atom_pp (t t' : ℝ) :
    atom t t' ((0, 0) : Fin 2 × Fin 2) ((0, 0) : Fin 2 × Fin 2) = (1 + t) * (1 + t') := by
  simp [atom, kron, eta_mul_Dmat]

/-- `λ₂`-entry of one product atom: `(+,−)` is `-(1+t)t'`, *not* `-t'`. -/
theorem atom_pm (t t' : ℝ) :
    atom t t' ((0, 1) : Fin 2 × Fin 2) ((0, 1) : Fin 2 × Fin 2) = -((1 + t) * t') := by
  simp [atom, kron, eta_mul_Dmat]

/-- `λ₃`-entry of one product atom: `(−,+)` is `-t(1+t')`, *not* `-t`. -/
theorem atom_mp (t t' : ℝ) :
    atom t t' ((1, 0) : Fin 2 × Fin 2) ((1, 0) : Fin 2 × Fin 2) = -(t * (1 + t')) := by
  simp [atom, kron, eta_mul_Dmat]

/-- `λ₄`-entry of one product atom: `(−,−)` is `t t'`. -/
theorem atom_mm (t t' : ℝ) :
    atom t t' ((1, 1) : Fin 2 × Fin 2) ((1, 1) : Fin 2 × Fin 2) = t * t' := by
  simp [atom, kron, eta_mul_Dmat]

/-- (1) **The diagonal of one product atom**, in the paper's display order
`(+,+), (+,−), (−,+), (−,−)`:
`((1+t)(1+t'), -(1+t)t', -t(1+t'), t t')`.  The two middle entries carry the factors
`1+t`, respectively `1+t'`, that the printed identities dropped. -/
theorem atom_diagonal (t t' : ℝ) :
    atom t t' ((0, 0) : Fin 2 × Fin 2) ((0, 0) : Fin 2 × Fin 2) = (1 + t) * (1 + t') ∧
    atom t t' ((0, 1) : Fin 2 × Fin 2) ((0, 1) : Fin 2 × Fin 2) = -((1 + t) * t') ∧
    atom t t' ((1, 0) : Fin 2 × Fin 2) ((1, 0) : Fin 2 × Fin 2) = -(t * (1 + t')) ∧
    atom t t' ((1, 1) : Fin 2 × Fin 2) ((1, 1) : Fin 2 × Fin 2) = t * t' :=
  ⟨atom_pp t t', atom_pm t t', atom_mp t t', atom_mm t t'⟩

/-- On a single atom, `λ₃ + λ₄ = -t`: the `t(1+t')` and `t t'` terms combine. -/
theorem atom_mp_add_mm (t t' : ℝ) :
    atom t t' ((1, 0) : Fin 2 × Fin 2) ((1, 0) : Fin 2 × Fin 2) +
      atom t t' ((1, 1) : Fin 2 × Fin 2) ((1, 1) : Fin 2 × Fin 2) = -t := by
  rw [atom_mp, atom_mm]
  ring

/-- On a single atom, `λ₂ + λ₄ = -t'`: the corrected `λ₂` plus `λ₄` reproduces the value the
printed identity assigned to `λ₂` alone. -/
theorem atom_pm_add_mm (t t' : ℝ) :
    atom t t' ((0, 1) : Fin 2 × Fin 2) ((0, 1) : Fin 2 × Fin 2) +
      atom t t' ((1, 1) : Fin 2 × Fin 2) ((1, 1) : Fin 2 × Fin 2) = -t' := by
  rw [atom_pm, atom_mm]
  ring

/-- **The printed identity `λ₂ = -Σ p b'` is false.**  For the single unit-weight atom
`t = t' = 1` the true `λ₂`-entry is `-2`, while `-t'` is `-1`. -/
theorem printed_lambda2_false :
    ¬ (∀ t t' : ℝ, 0 ≤ t → 0 ≤ t' →
        atom t t' ((0, 1) : Fin 2 × Fin 2) ((0, 1) : Fin 2 × Fin 2) = -t') := by
  intro h
  have := h 1 1 (by norm_num) (by norm_num)
  rw [atom_pm] at this
  norm_num at this

/-- **The printed identity `λ₃ = -Σ p b` is false.**  For the single unit-weight atom
`t = t' = 1` the true `λ₃`-entry is `-2`, while `-t` is `-1`. -/
theorem printed_lambda3_false :
    ¬ (∀ t t' : ℝ, 0 ≤ t → 0 ≤ t' →
        atom t t' ((1, 0) : Fin 2 × Fin 2) ((1, 0) : Fin 2 × Fin 2) = -t) := by
  intro h
  have := h 1 1 (by norm_num) (by norm_num)
  rw [atom_mp] at this
  norm_num at this

variable {ι : Type*} [Fintype ι]

/-- The convex combination `Σ p i • atom (b i) (b' i)` of product atoms. -/
noncomputable def combined (p b b' : ι → ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  ∑ i, p i • atom (b i) (b' i)

/-- `λ j` is the `j`-th diagonal entry of the combined matrix: `λ₁, …, λ₄` in the paper's
numbering for `j = (+,+), (+,−), (−,+), (−,−)`. -/
noncomputable def lam (p b b' : ι → ℝ) (j : Fin 2 × Fin 2) : ℝ := combined p b b' j j

/-- The order in which the diagonal is displayed: `(+,+), (+,−), (−,+), (−,−)`. -/
def idx : Fin 4 → Fin 2 × Fin 2 := ![(0, 0), (0, 1), (1, 0), (1, 1)]

/-- The diagonal of the convex combination, entrywise. -/
theorem lam_apply (p b b' : ι → ℝ) (j : Fin 2 × Fin 2) :
    lam p b b' j = ∑ i, p i * atom (b i) (b' i) j j := by
  simp [lam, combined, Matrix.sum_apply, Matrix.smul_apply]

/-- `λ₁ = Σ p (1+b)(1+b')`. -/
theorem lam_pp (p b b' : ι → ℝ) :
    lam p b b' (0, 0) = ∑ i, p i * ((1 + b i) * (1 + b' i)) := by
  rw [lam_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [atom_pp]

/-- `λ₂ = -Σ p (1+b)b'` (the corrected identity; the printed `-Σ p b'` is refuted by
`printed_lambda2_false`). -/
theorem lam_pm (p b b' : ι → ℝ) :
    lam p b b' (0, 1) = -∑ i, p i * ((1 + b i) * b' i) := by
  rw [lam_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [atom_pm]; ring

/-- `λ₃ = -Σ p b(1+b')` (the corrected identity; the printed `-Σ p b` is refuted by
`printed_lambda3_false`). -/
theorem lam_mp (p b b' : ι → ℝ) :
    lam p b b' (1, 0) = -∑ i, p i * (b i * (1 + b' i)) := by
  rw [lam_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [atom_mp]; ring

/-- `λ₄ = Σ p b b'`. -/
theorem lam_mm (p b b' : ι → ℝ) :
    lam p b b' (1, 1) = ∑ i, p i * (b i * b' i) := by
  rw [lam_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [atom_mm]

/-- **The corrected moment identities** in the paper's vector form:
`(λ₁, λ₂, λ₃, λ₄) = (Σ p(1+b)(1+b'), -Σ p(1+b)b', -Σ p b(1+b'), Σ p b b')`. -/
theorem lam_vec (p b b' : ι → ℝ) :
    (fun j : Fin 4 => lam p b b' (idx j)) =
      ![∑ i, p i * ((1 + b i) * (1 + b' i)),
        -∑ i, p i * ((1 + b i) * b' i),
        -∑ i, p i * (b i * (1 + b' i)),
        ∑ i, p i * (b i * b' i)] := by
  funext j
  fin_cases j <;> simp [idx, lam_pp, lam_pm, lam_mp, lam_mm]

/-- `λ₃ + λ₄ = -Σ p b` for a convex combination: this is the identity the margin argument
needs, and it is *independent* of the `b'`. -/
theorem lam_mp_add_lam_mm (p b b' : ι → ℝ) :
    lam p b b' (1, 0) + lam p b b' (1, 1) = -∑ i, p i * b i := by
  rw [lam_mp, lam_mm, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **The margin**: `1 ≤ λ₁` for any convex combination of atoms with nonnegative
occupations. -/
theorem lam_pp_ge_one (p b b' : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hb : ∀ i, 0 ≤ b i) (hb' : ∀ i, 0 ≤ b' i) : 1 ≤ lam p b b' (0, 0) := by
  rw [lam_pp]
  calc (1 : ℝ) = ∑ i, p i := hsum.symm
    _ ≤ ∑ i, p i * ((1 + b i) * (1 + b' i)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : (1 : ℝ) ≤ (1 + b i) * (1 + b' i) := by
          nlinarith [hb i, hb' i, mul_nonneg (hb i) (hb' i)]
        calc p i = p i * 1 := by ring
          _ ≤ p i * ((1 + b i) * (1 + b' i)) := mul_le_mul_of_nonneg_left h1 (hp i)

/-- **Why the printed forms look right**: `λ₂ + λ₄ = -Σ p b'` and `λ₃ + λ₄ = -Σ p b`, so the
printed `λ₂`, `λ₃` are the *pairs* `(λ₂,λ₄)`, `(λ₃,λ₄)`, not the individual entries.  This is
the corrected `λ₂ + λ₄ = -Σ p b'`. -/
theorem lam_pm_add_lam_mm (p b b' : ι → ℝ) :
    lam p b b' (0, 1) + lam p b b' (1, 1) = -∑ i, p i * b' i := by
  rw [lam_pm, lam_mm, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **The margin, exactly**: `λ₁ - 1 = Σ p (b + b' + b b')`.  Hence `λ₁ ≥ 1` whenever the
weights and occupations are nonnegative, and `λ₁ = 1` only if every occupied mode vanishes. -/
theorem lam_pp_sub_one (p b b' : ι → ℝ) (hsum : ∑ i, p i = 1) :
    lam p b b' (0, 0) - 1 = ∑ i, p i * (b i + b' i + b i * b' i) := by
  rw [lam_pp]
  calc ∑ i, p i * ((1 + b i) * (1 + b' i)) - 1
      = ∑ i, p i * ((1 + b i) * (1 + b' i)) - ∑ i, p i := by rw [hsum]
    _ = ∑ i, p i * (b i + b' i + b i * b' i) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring

/-- `λ₂ ≤ 0`. -/
theorem lam_pm_nonpos (p b b' : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hb : ∀ i, 0 ≤ b i)
    (hb' : ∀ i, 0 ≤ b' i) : lam p b b' (0, 1) ≤ 0 := by
  rw [lam_pm]
  have h : 0 ≤ ∑ i, p i * ((1 + b i) * b' i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (mul_nonneg (by linarith [hb i]) (hb' i))
  linarith

/-- `0 ≤ λ₄`. -/
theorem lam_mm_nonneg (p b b' : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hb : ∀ i, 0 ≤ b i)
    (hb' : ∀ i, 0 ≤ b' i) : 0 ≤ lam p b b' (1, 1) := by
  rw [lam_mm]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (mul_nonneg (hb i) (hb' i))

/-- `λ₃ + λ₄ = -Σ p b ≤ 0`: the corrected identity plus nonnegativity of the occupations
and the weights. -/
theorem lam_mp_add_lam_mm_nonpos (p b b' : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hb : ∀ i, 0 ≤ b i) :
    lam p b b' (1, 0) + lam p b b' (1, 1) ≤ 0 := by
  rw [lam_mp_add_lam_mm]
  have h : 0 ≤ ∑ i, p i * b i := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hb i)
  linarith

/-- **The moment inequalities imply the margin**: for a convex combination of atoms with
nonnegative occupations, `λ₁ ≥ 1`, `λ₂ ≤ 0`, `λ₃ + λ₄ = -Σ p b ≤ 0` and `λ₄ ≥ 0`. -/
theorem moment_consequences (p b b' : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hb : ∀ i, 0 ≤ b i) (hb' : ∀ i, 0 ≤ b' i) :
    1 ≤ lam p b b' (0, 0) ∧ lam p b b' (0, 1) ≤ 0 ∧
      lam p b b' (1, 0) + lam p b b' (1, 1) = -∑ i, p i * b i ∧
      lam p b b' (1, 0) + lam p b b' (1, 1) ≤ 0 ∧ 0 ≤ lam p b b' (1, 1) :=
  ⟨lam_pp_ge_one p b b' hp hsum hb hb', lam_pm_nonpos p b b' hp hb hb',
    lam_mp_add_lam_mm p b b', lam_mp_add_lam_mm_nonpos p b b' hp hb,
    lam_mm_nonneg p b b' hp hb hb'⟩

/-- A concrete two-atom check: weights `(1/2, 1/2)`, occupations `b = (0, 2)`,
`b' = (3, 1)`.  Then `λ = (5, -3, -2, 1)`, and `λ₃ + λ₄ = -1 = -Σ p b`.  (The printed
`λ₂` would be `-Σ p b' = -2`, and the printed `λ₃` would be `-Σ p b = -1`; the true values
are `-3` and `-2`.) -/
theorem two_atom_check :
    lam (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![0, 2] ![3, 1] (0, 0) = 5 ∧
      lam (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![0, 2] ![3, 1] (0, 1) = -3 ∧
      lam (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![0, 2] ![3, 1] (1, 0) = -2 ∧
      lam (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![0, 2] ![3, 1] (1, 0) +
        lam (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![0, 2] ![3, 1] (1, 1) = -1 ∧
      lam (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![0, 2] ![3, 1] (1, 1) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [lam, combined, atom, kron, eta11, Dmat, Matrix.sum_apply, Matrix.smul_apply,
      Fin.sum_univ_two]

end MomentIdentities

#print axioms MomentIdentities.kron_mul_kron
#print axioms MomentIdentities.atom_eq_eta_kron
#print axioms MomentIdentities.eta_mul_Dmat
#print axioms MomentIdentities.atom_pp
#print axioms MomentIdentities.atom_pm
#print axioms MomentIdentities.atom_mp
#print axioms MomentIdentities.atom_mm
#print axioms MomentIdentities.atom_diagonal
#print axioms MomentIdentities.atom_mp_add_mm
#print axioms MomentIdentities.atom_pm_add_mm
#print axioms MomentIdentities.printed_lambda2_false
#print axioms MomentIdentities.printed_lambda3_false
#print axioms MomentIdentities.lam_apply
#print axioms MomentIdentities.lam_pp
#print axioms MomentIdentities.lam_pm
#print axioms MomentIdentities.lam_mp
#print axioms MomentIdentities.lam_mm
#print axioms MomentIdentities.lam_vec
#print axioms MomentIdentities.lam_mp_add_lam_mm
#print axioms MomentIdentities.lam_pm_add_lam_mm
#print axioms MomentIdentities.lam_pp_ge_one
#print axioms MomentIdentities.lam_pp_sub_one
#print axioms MomentIdentities.lam_pm_nonpos
#print axioms MomentIdentities.lam_mm_nonneg
#print axioms MomentIdentities.lam_mp_add_lam_mm_nonpos
#print axioms MomentIdentities.moment_consequences
#print axioms MomentIdentities.two_atom_check
