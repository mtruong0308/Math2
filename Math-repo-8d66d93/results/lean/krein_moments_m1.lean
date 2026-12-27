/-
  Machine-checked finite-dimensional core of paper E (Krein entanglement), §4:
  the **moment-inequality chain**.

  * `sepDiag_iff_moments` — Theorem 4.3, the criterion is exact in the classical
    (diagonal) sector.
  * `not_sepDiag_3211` — Theorem 4.4, `diag(3,2,1,1)` is a Krein state that is
    *not* a convex combination of products of single-factor Krein states.

  ## Conventions

  On a factor of signature `(1,1)` the index `0 : Fin 2` is `+` and `1 : Fin 2` is
  `−`; `η = eta11 = diag(1,-1)`; on the two factors `eta4 p q = eta11 p.1 q.1 *
  eta11 p.2 q.2`, and `kron A B p q = A p.1 q.1 * B p.2 q.2` (both exactly as in
  `results/lean/krein_ppt_witness.lean`).  Two pictures are in play and this file
  keeps them apart:

  * **ρ-picture.** A product atom is `rhoAtom x y = kron (η · Dmat x) (η · Dmat y)`
    with `Dmat t = diag(1+t,t)`: this is `ρ_A ⊗ ρ_B` for the single-factor Krein
    states `ρ_A = η D_A`.  It is *definitionally* the `atom` of
    `results/lean/moment_identities.lean`, whose diagonal in the basis
    `(+,+), (+,−), (−,+), (−,−)` is `((1+x)(1+y), −(1+x)y, −x(1+y), xy)` — this is
    item 1 of the batch, already proved there as `MomentIdentities.atom_diagonal`
    (and with *no* sign hypothesis on `x`, `y`), so it is **not** re-derived here.
    `rhoAtom_eq` below records only the dictionary
    `rhoAtom x y = eta4 * DAtom x y`, i.e. `kron (ηA)(ηB) = (η⊗η) kron A B`.

  * **D-picture.** `DAtom x y = kron (Dmat x) (Dmat y)` and `atomDiag x y p =
    DAtom x y p p`; with `uvec t = ![1+t, t]`,
    `atomDiag x y (a,b) = uvec x a * uvec y b`, so the diagonal is
    `((1+x)(1+y), (1+x)y, x(1+y), xy)` — the ρ-picture numbers of item 1 with `η`
    applied (`η` acts by `+1` on the `(+,+)` and `(−,−)` modes and by `−1` on the
    two mixed modes).

  A *diagonal* state is `D = diag(d)` and `ρ = η D`; separability, i.e.
  `ρ = Σᵢ wᵢ ρ_A^i ⊗ ρ_B^i` with `ρ_A^i = η Aᵢ`, `ρ_B^i = η Bᵢ`, is by
  `rhoAtom_eq` and `η² = 1` the same statement as `D = Σᵢ wᵢ kron Aᵢ Bᵢ` with
  `Aᵢ, Bᵢ` the single-factor **D-pictures** (`IsKreinState`: PSD with `η`-trace 1).
  That is `SepMatrix d`; `SepDiag d` is the diagonal-atom version
  (`Aᵢ = Dmat (x i)`, `Bᵢ = Dmat (y i)`), and `sepMatrix_iff_sepDiag` proves the two
  equivalent.  The **literal ρ-picture form** of the batch statement — atoms
  `kron (η · Dmat x) (η · Dmat y)`, i.e. exactly item 1's `atom x y` — is `SepRho`,
  and `sepRho_iff_sepDiag` proves it equivalent to `SepDiag` (via `kron_eta11` and
  `eta4_mul_eta4 : (η⊗η)² = 1`).  The criterion is therefore available in all four
  forms: `sepDiag_iff_moments`, `sepMatrix_iff_moments`, `sepDiag_iff_lambda`
  (the paper's `λ`-coordinates: `λ₂ + λ₄ ≤ 0`, `λ₃ + λ₄ ≤ 0`), and through
  `sepRho_iff_sepDiag` for `SepRho`.

  Everything is over `ℝ`.  That is a choice of witness: `ℂ` does carry a `PartialOrder`
  under `open scoped ComplexOrder`, so `Matrix.PosSemidef` can be stated over `ℂ`.
  Every matrix in the paper's §4 is real diagonal, so nothing is lost.
-/
import Mathlib

namespace M1

open Matrix

/-! ### Conventions -/

/-- `η` on a factor of signature `(1,1)`: index `0` is `+`, index `1` is `−`. -/
def eta11 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- `η` on the two factors, `η (a,b) (a',b') = eta11 a a' * eta11 b b'`. -/
def eta4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun p q => eta11 p.1 q.1 * eta11 p.2 q.2

/-- Kronecker product, `kron A B (a,c) (b,d) = A a b * B c d`. -/
def kron (A B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun p q => A p.1 q.1 * B p.2 q.2

/-- The `D`-picture of a single-factor Krein state with occupation `t ≥ 0`:
`Dmat t = diag(1+t, t)`. -/
def Dmat (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 + t, 0; 0, t]

/-- The diagonal of `Dmat t` as a function. -/
def uvec (t : ℝ) : Fin 2 → ℝ := ![1 + t, t]

/-- The `D`-picture product atom `D_A ⊗ D_B` with `D_A = Dmat x`, `D_B = Dmat y`. -/
def DAtom (x y : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := kron (Dmat x) (Dmat y)

/-- The diagonal of the `D`-picture product atom, in the order `(+,+), (+,−), (−,+), (−,−)`:
`((1+x)(1+y), (1+x)y, x(1+y), xy)`. -/
def atomDiag (x y : ℝ) : Fin 2 × Fin 2 → ℝ := fun p => uvec x p.1 * uvec y p.2

/-- The ρ-picture product atom `ρ_A ⊗ ρ_B = kron (η D_A) (η D_B)`.  Definitionally the
`atom` of `results/lean/moment_identities.lean`. -/
def rhoAtom (x y : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  kron (eta11 * Dmat x) (eta11 * Dmat y)

/-! ### Elementary identities -/

lemma eta11_apply (a a' : Fin 2) :
    eta11 a a' = if a = a' then (if a = 0 then (1 : ℝ) else -1) else 0 := by
  fin_cases a <;> fin_cases a' <;> simp [eta11]

lemma eta4_diag :
    eta4 = Matrix.diagonal (fun p : Fin 2 × Fin 2 => eta11 p.1 p.1 * eta11 p.2 p.2) := by
  ext p q
  rcases p with ⟨a, b⟩
  rcases q with ⟨a', b'⟩
  simp only [eta4, Matrix.diagonal_apply, eta11_apply]
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [h1, h2, Prod.ext_iff]

/-- The mixed-product property of the Kronecker product. -/
lemma kron_mul_kron (A A' B B' : Matrix (Fin 2) (Fin 2) ℝ) :
    kron (A * A') (B * B') = kron A B * kron A' B' := by
  ext p q
  simp only [kron, Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_prod_type]
  ring

/-- `kron (η A) (η B) = (η ⊗ η) (kron A B)`: the ρ-picture atom is `η ⊗ η` applied to the
`D`-picture atom.  This is the dictionary between the two pictures (item 1's `atom` and
`DAtom`). -/
lemma kron_eta11 (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    kron (eta11 * A) (eta11 * B) = eta4 * kron A B := by
  rw [kron_mul_kron]
  rfl

/-- Dictionary: `rhoAtom x y = eta4 * DAtom x y`. -/
lemma rhoAtom_eq (x y : ℝ) : rhoAtom x y = eta4 * DAtom x y := kron_eta11 _ _

lemma Dmat_eq_diagonal (t : ℝ) : Dmat t = Matrix.diagonal (uvec t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Dmat, uvec]

lemma kron_diagonal (u v : Fin 2 → ℝ) :
    kron (Matrix.diagonal u) (Matrix.diagonal v) =
      Matrix.diagonal (fun p : Fin 2 × Fin 2 => u p.1 * v p.2) := by
  ext p q
  simp only [kron, Matrix.diagonal_apply]
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp [h1, h2, Prod.ext_iff]

/-- `DAtom x y` is the diagonal matrix with diagonal `atomDiag x y`. -/
lemma DAtom_eq_diagonal (x y : ℝ) : DAtom x y = Matrix.diagonal (atomDiag x y) := by
  rw [DAtom, Dmat_eq_diagonal, Dmat_eq_diagonal, kron_diagonal]
  rfl

/-- The four diagonal entries of the `D`-picture atom. -/
lemma atomDiag_pp (x y : ℝ) : atomDiag x y ((0, 0) : Fin 2 × Fin 2) = (1 + x) * (1 + y) := by
  simp [atomDiag, uvec]

lemma atomDiag_pm (x y : ℝ) : atomDiag x y ((0, 1) : Fin 2 × Fin 2) = (1 + x) * y := by
  simp [atomDiag, uvec]

lemma atomDiag_mp (x y : ℝ) : atomDiag x y ((1, 0) : Fin 2 × Fin 2) = x * (1 + y) := by
  simp [atomDiag, uvec]

lemma atomDiag_mm (x y : ℝ) : atomDiag x y ((1, 1) : Fin 2 × Fin 2) = x * y := by
  simp [atomDiag, uvec]

/-- The diagonal entry of the `D`-picture atom at any mode. -/
lemma DAtom_apply_self (x y : ℝ) (p : Fin 2 × Fin 2) : DAtom x y p p = atomDiag x y p := by
  rw [DAtom_eq_diagonal, Matrix.diagonal_apply, if_pos rfl]

/-! ### Single-factor Krein states

A single-factor Krein state in the `D`-picture is PSD with `η`-trace `1`
(paper E, §2).  For such a `2 × 2` real matrix the `+` diagonal entry is
`1 +` the `−` entry, which is all the moment chain uses. -/

/-- A Krein state on a `(1,1)` factor, in the `D`-picture. -/
def IsKreinState (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  A.PosSemidef ∧ Matrix.trace (eta11 * A) = 1

lemma trace_eta11_mul (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.trace (eta11 * A) = A 0 0 - A 1 1 := by
  simp [Matrix.trace, eta11, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  ring

/-- Paper E, §4 (and Corollary 2.3), on one factor: `A 0 0 = 1 + A 1 1 ≥ 1`. -/
lemma krein_diag_entry (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsKreinState A) :
    A 0 0 = 1 + A 1 1 ∧ 0 ≤ A 1 1 := by
  have h := trace_eta11_mul A
  have h11 : 0 ≤ A 1 1 := Matrix.PosSemidef.diag_nonneg hA.1
  rw [hA.2] at h
  exact ⟨by linarith, h11⟩

lemma Dmat_isKreinState (t : ℝ) (ht : 0 ≤ t) : IsKreinState (Dmat t) := by
  constructor
  · have h : Dmat t = Matrix.diagonal (uvec t) := Dmat_eq_diagonal t
    rw [h]
    refine Matrix.PosSemidef.diagonal ?_
    intro i
    fin_cases i <;> simp [uvec] <;> linarith
  · simp [trace_eta11_mul, Dmat]

/-! ### The separability predicates -/

/-- `SepDiag d`: the diagonal `D`-picture with profile `d` is a convex combination of
products of **diagonal** single-factor Krein states — the classical sector. -/
def SepDiag (d : Fin 2 × Fin 2 → ℝ) : Prop :=
  ∃ (n : ℕ) (w x y : Fin n → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ y i) ∧
      d = ∑ i, w i • atomDiag (x i) (y i)

/-- `SepMatrix d`: the diagonal `D`-picture matrix `diag d` is a convex combination of
products of **arbitrary** single-factor Krein states.  This is the faithful reading of
"`ρ = η diag d` is `η`-separable", see the module docstring. -/
def SepMatrix (d : Fin 2 × Fin 2 → ℝ) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (A B : Fin n → Matrix (Fin 2) (Fin 2) ℝ),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∀ i, IsKreinState (A i)) ∧ (∀ i, IsKreinState (B i)) ∧
        Matrix.diagonal d = ∑ i, w i • kron (A i) (B i)

/-! ### Necessity: the moment inequalities (paper E, Corollary 4.2 and Theorem 4.3 ⟹) -/

/-- Diagonal entry of a matrix written as a weighted sum. -/
lemma diag_entry_of_sum {n : ℕ} (d : Fin 2 × Fin 2 → ℝ) (w : Fin n → ℝ)
    (M : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) (p : Fin 2 × Fin 2)
    (h : Matrix.diagonal d = ∑ i, w i • M i) : d p = ∑ i, w i * M i p p := by
  have h' := congrFun (congrFun h p) p
  simpa [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h'

/-- **The moment inequalities are necessary (paper E, Corollary 4.2).**  If `diag d` is a
convex combination of products of single-factor Krein states then
`d(1,1) ≤ d(0,1)`, `d(1,1) ≤ d(1,0)`, `0 ≤ d(1,1)` and both inequalities are strict when
`0 < d(1,1)`.  Nothing is assumed about the signs of the entries of `d`. -/
theorem moments_of_sepMatrix (d : Fin 2 × Fin 2 → ℝ) (h : SepMatrix d) :
    d (1, 1) ≤ d (0, 1) ∧ d (1, 1) ≤ d (1, 0) ∧
      (0 < d (1, 1) → d (1, 1) < d (0, 1) ∧ d (1, 1) < d (1, 0)) := by
  obtain ⟨n, w, A, B, hw, hws, hA, hB, hD⟩ := h
  have e00 := diag_entry_of_sum d w (fun i => kron (A i) (B i)) (0, 0) hD
  have e01 := diag_entry_of_sum d w (fun i => kron (A i) (B i)) (0, 1) hD
  have e10 := diag_entry_of_sum d w (fun i => kron (A i) (B i)) (1, 0) hD
  have e11 := diag_entry_of_sum d w (fun i => kron (A i) (B i)) (1, 1) hD
  simp only [kron] at e00 e01 e10 e11
  have hA11 : ∀ i, 0 ≤ A i 1 1 := fun i => (krein_diag_entry (A i) (hA i)).2
  have hB11 : ∀ i, 0 ≤ B i 1 1 := fun i => (krein_diag_entry (B i) (hB i)).2
  have hA00 : ∀ i, A i 0 0 = 1 + A i 1 1 := fun i => (krein_diag_entry (A i) (hA i)).1
  have hB00 : ∀ i, B i 0 0 = 1 + B i 1 1 := fun i => (krein_diag_entry (B i) (hB i)).1
  have hd2 : d (0, 1) - d (1, 1) = ∑ i, w i * B i 1 1 := by
    rw [e01, e11, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hA00 i]; ring
  have hd3 : d (1, 0) - d (1, 1) = ∑ i, w i * A i 1 1 := by
    rw [e10, e11, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hB00 i]; ring
  have hn2 : 0 ≤ ∑ i, w i * B i 1 1 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hB11 i)
  have hn3 : 0 ≤ ∑ i, w i * A i 1 1 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hA11 i)
  have hnn : ∀ i, 0 ≤ w i * (A i 1 1 * B i 1 1) := fun i =>
    mul_nonneg (hw i) (mul_nonneg (hA11 i) (hB11 i))
  have hpos : ∀ i, 0 < w i * (A i 1 1 * B i 1 1) → 0 < w i * B i 1 1 := by
    intro i hi
    have hcom : w i * (A i 1 1 * B i 1 1) = (w i * B i 1 1) * A i 1 1 := by ring
    rw [hcom] at hi
    by_contra hle
    push Not at hle
    exact absurd hi (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hle (hA11 i)))
  have hpos' : ∀ i, 0 < w i * (A i 1 1 * B i 1 1) → 0 < w i * A i 1 1 := by
    intro i hi
    have hcom : w i * (A i 1 1 * B i 1 1) = (w i * A i 1 1) * B i 1 1 := by ring
    rw [hcom] at hi
    by_contra hle
    push Not at hle
    exact absurd hi (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hle (hB11 i)))
  refine ⟨by linarith, by linarith, fun hlast => ?_⟩
  have hex : ∃ i, 0 < w i * (A i 1 1 * B i 1 1) := by
    by_contra hcon
    push Not at hcon
    have h0 : ∑ i, w i * (A i 1 1 * B i 1 1) = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (hcon i) (hnn i)
    rw [e11] at hlast
    linarith
  obtain ⟨i, hi⟩ := hex
  have hs2 : 0 < ∑ j, w j * B j 1 1 :=
    lt_of_lt_of_le (hpos i hi)
      (Finset.single_le_sum (fun j _ => mul_nonneg (hw j) (hB11 j)) (Finset.mem_univ i))
  have hs3 : 0 < ∑ j, w j * A j 1 1 :=
    lt_of_lt_of_le (hpos' i hi)
      (Finset.single_le_sum (fun j _ => mul_nonneg (hw j) (hA11 j)) (Finset.mem_univ i))
  exact ⟨by linarith, by linarith⟩

/-! ### The two predicates agree -/

/-- `Matrix.diagonal` is additive over a weighted sum of diagonal profiles. -/
lemma diagonal_sum_smul {ι : Type*} (s : Finset ι) (w : ι → ℝ) (f : ι → Fin 2 × Fin 2 → ℝ) :
    Matrix.diagonal (∑ i ∈ s, w i • f i) = ∑ i ∈ s, w i • Matrix.diagonal (f i) := by
  ext p q
  by_cases h : p = q <;> simp [Matrix.sum_apply, Finset.sum_apply, h]

/-- Every `b`-th diagonal entry of a single-factor Krein state is the `b`-th entry of its
occupation vector: `A b b = uvec (A 1 1) b`, i.e. `A = diag(1+t, t)` with `t = A 1 1 ≥ 0`. -/
lemma krein_diag_form (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsKreinState A) :
    ∀ b : Fin 2, A b b = uvec (A 1 1) b := by
  have h00 : A 0 0 = 1 + A 1 1 := (krein_diag_entry A hA).1
  intro b
  fin_cases b
  · simpa [uvec] using h00
  · simp [uvec]

/-- `SepDiag` implies `SepMatrix`: take the diagonal single-factor states as they are. -/
lemma sepMatrix_of_sepDiag {d : Fin 2 × Fin 2 → ℝ} (h : SepDiag d) : SepMatrix d := by
  obtain ⟨n, w, x, y, hw, hws, hx, hy, hd⟩ := h
  refine ⟨n, w, fun i => Dmat (x i), fun i => Dmat (y i), hw, hws,
    fun i => Dmat_isKreinState (x i) (hx i), fun i => Dmat_isKreinState (y i) (hy i), ?_⟩
  have h1 : Matrix.diagonal d = Matrix.diagonal (∑ i, w i • atomDiag (x i) (y i)) := by rw [hd]
  rw [h1]
  have h2 : Matrix.diagonal (∑ i, w i • atomDiag (x i) (y i))
      = ∑ i, w i • Matrix.diagonal (atomDiag (x i) (y i)) := by
    rw [diagonal_sum_smul]
  rw [h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← DAtom_eq_diagonal]
  rfl

/-- `SepMatrix` implies `SepDiag`: only the diagonals of the two factor states matter. -/
lemma sepDiag_of_sepMatrix {d : Fin 2 × Fin 2 → ℝ} (h : SepMatrix d) : SepDiag d := by
  obtain ⟨n, w, A, B, hw, hws, hA, hB, hD⟩ := h
  refine ⟨n, w, fun i => A i 1 1, fun i => B i 1 1, hw, hws,
    fun i => (krein_diag_entry (A i) (hA i)).2, fun i => (krein_diag_entry (B i) (hB i)).2, ?_⟩
  funext p
  rw [diag_entry_of_sum d w (fun i => kron (A i) (B i)) p hD]
  simp only [kron, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, atomDiag]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [krein_diag_form (A i) (hA i) p.1, krein_diag_form (B i) (hB i) p.2]

/-- The two separability predicates agree: in the diagonal sector only the diagonals of the
two factor states matter — this is paper E, Lemma 4.1. -/
theorem sepMatrix_iff_sepDiag (d : Fin 2 × Fin 2 → ℝ) : SepMatrix d ↔ SepDiag d :=
  ⟨sepDiag_of_sepMatrix, sepMatrix_of_sepDiag⟩

/-- **The moment inequalities are necessary**, diagonal-atom form. -/
theorem moments_of_sepDiag (d : Fin 2 × Fin 2 → ℝ) (h : SepDiag d) :
    d (1, 1) ≤ d (0, 1) ∧ d (1, 1) ≤ d (1, 0) ∧
      (0 < d (1, 1) → d (1, 1) < d (0, 1) ∧ d (1, 1) < d (1, 0)) :=
  moments_of_sepMatrix d (sepMatrix_of_sepDiag h)

/-! ### Sufficiency: the three-case construction (paper E, Theorem 4.3 ⟸)

Given `A = d_{−+} − d_{−−}`, `B = d_{+-} − d_{−−}`, `C = d_{−−}` with `A, B, C ≥ 0`
and `C > 0 ⟹ A, B > 0`, we need weights and occupations with `Σ w x = A`,
`Σ w y = B`, `Σ w x y = C`; then the four diagonal entries follow.  The paper's
three cases are `C = 0`; `C > 0` with `k = C/(AB) ≥ 1`; `C > 0` with `k < 1`. -/

/-- The diagonal profile (in the `D`-picture, order `(+,+), (+,−), (−,+), (−,−)`) of a
convex combination of atoms with moment data `Σ w = 1`, `Σ w x = A`, `Σ w y = B`,
`Σ w x y = C`. -/
def dvec (A B C : ℝ) (p : Fin 2 × Fin 2) : ℝ :=
  if p = ((0, 0) : Fin 2 × Fin 2) then 1 + A + B + C
  else if p = ((0, 1) : Fin 2 × Fin 2) then B + C
  else if p = ((1, 0) : Fin 2 × Fin 2) then A + C
  else C

lemma dvec_pp (A B C : ℝ) : dvec A B C ((0, 0) : Fin 2 × Fin 2) = 1 + A + B + C := by
  simp [dvec]

lemma dvec_pm (A B C : ℝ) : dvec A B C ((0, 1) : Fin 2 × Fin 2) = B + C := by
  simp [dvec]

lemma dvec_mp (A B C : ℝ) : dvec A B C ((1, 0) : Fin 2 × Fin 2) = A + C := by
  simp [dvec]

lemma dvec_mm (A B C : ℝ) : dvec A B C ((1, 1) : Fin 2 × Fin 2) = C := by
  simp [dvec]

/-- The `(+,+)` sum: `Σ w (1+x)(1+y) = Σ w + Σ w x + Σ w y + Σ w x y`. -/
lemma sum_atom_pp {n : ℕ} (w x y : Fin n → ℝ) :
    ∑ i, w i * ((1 + x i) * (1 + y i)) =
      ∑ i, w i + ∑ i, w i * x i + ∑ i, w i * y i + ∑ i, w i * (x i * y i) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma sum_atom_pm {n : ℕ} (w x y : Fin n → ℝ) :
    ∑ i, w i * ((1 + x i) * y i) = ∑ i, w i * y i + ∑ i, w i * (x i * y i) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma sum_atom_mp {n : ℕ} (w x y : Fin n → ℝ) :
    ∑ i, w i * (x i * (1 + y i)) = ∑ i, w i * x i + ∑ i, w i * (x i * y i) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The atom diagonal of any convex combination is `dvec` of its moment data — this is where
`Σ w = 1` enters, so that the `(+,+)` entry is `1 + A + B + C`. -/
lemma dvec_eq_sum {n : ℕ} (w x y : Fin n → ℝ) (A B C : ℝ) (hws : ∑ i, w i = 1)
    (h1 : ∑ i, w i * x i = A) (h2 : ∑ i, w i * y i = B) (h3 : ∑ i, w i * (x i * y i) = C) :
    dvec A B C = ∑ i, w i • atomDiag (x i) (y i) := by
  funext p
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b
  · show dvec A B C ((0, 0) : Fin 2 × Fin 2) =
      (∑ i, w i • atomDiag (x i) (y i)) ((0, 0) : Fin 2 × Fin 2)
    rw [dvec_pp]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, atomDiag_pp]
    rw [sum_atom_pp, hws, h1, h2, h3]
  · show dvec A B C ((0, 1) : Fin 2 × Fin 2) =
      (∑ i, w i • atomDiag (x i) (y i)) ((0, 1) : Fin 2 × Fin 2)
    rw [dvec_pm]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, atomDiag_pm]
    rw [sum_atom_pm, h2, h3]
  · show dvec A B C ((1, 0) : Fin 2 × Fin 2) =
      (∑ i, w i • atomDiag (x i) (y i)) ((1, 0) : Fin 2 × Fin 2)
    rw [dvec_mp]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, atomDiag_mp]
    rw [sum_atom_mp, h1, h3]
  · show dvec A B C ((1, 1) : Fin 2 × Fin 2) =
      (∑ i, w i • atomDiag (x i) (y i)) ((1, 1) : Fin 2 × Fin 2)
    rw [dvec_mm]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, atomDiag_mm]
    rw [h3]

/-- `d` is `dvec` of its own moment data, using `Tr(ηD) = 1` in the form
`d_{++} = 1 + d_{+-} + d_{−+} − d_{−−}`. -/
lemma dvec_eq_of_trace (d : Fin 2 × Fin 2 → ℝ)
    (htr : d (0, 0) = 1 + d (0, 1) + d (1, 0) - d (1, 1)) :
    d = dvec (d (1, 0) - d (1, 1)) (d (0, 1) - d (1, 1)) (d (1, 1)) := by
  funext p
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b
  · show d ((0, 0) : Fin 2 × Fin 2) =
      dvec (d (1, 0) - d (1, 1)) (d (0, 1) - d (1, 1)) (d (1, 1)) ((0, 0) : Fin 2 × Fin 2)
    rw [dvec_pp]
    linarith
  · show d ((0, 1) : Fin 2 × Fin 2) =
      dvec (d (1, 0) - d (1, 1)) (d (0, 1) - d (1, 1)) (d (1, 1)) ((0, 1) : Fin 2 × Fin 2)
    rw [dvec_pm]
    ring
  · show d ((1, 0) : Fin 2 × Fin 2) =
      dvec (d (1, 0) - d (1, 1)) (d (0, 1) - d (1, 1)) (d (1, 1)) ((1, 0) : Fin 2 × Fin 2)
    rw [dvec_mp]
    ring
  · show d ((1, 1) : Fin 2 × Fin 2) =
      dvec (d (1, 0) - d (1, 1)) (d (0, 1) - d (1, 1)) (d (1, 1)) ((1, 1) : Fin 2 × Fin 2)
    rw [dvec_mm]

/-- A three-entry vector, `v3 a b c = ![a,b,c]`.  (The `![·]` list notation does not reduce
at `2 : Fin 3` under `simp only`, so the third case of the construction uses this form.) -/
def v3 (a b c : ℝ) : Fin 3 → ℝ := fun i => if (i : ℕ) = 0 then a else if (i : ℕ) = 1 then b else c

lemma v3_0 (a b c : ℝ) : v3 a b c 0 = a := by simp [v3]
lemma v3_1 (a b c : ℝ) : v3 a b c 1 = b := by simp [v3]
lemma v3_2 (a b c : ℝ) : v3 a b c 2 = c := by simp [v3]

/-- **The three-case construction.**  For `A, B, C ≥ 0` with `C > 0 ⟹ A, B > 0` there are
weights `w ≥ 0` summing to `1` and occupations `x, y ≥ 0` with the moment data `A`, `B`, `C`.
The three cases are the paper's: `C = 0` (two atoms of weight `1/2`), `C > 0` with
`k = C/(AB) ≥ 1` (the atom `(Ak, Bk)` and the vacuum), `C > 0` with `k < 1` (the atom `(A,B)`
and the two `1/2`-weighted atoms `(2A,0)`, `(0,2B)`). -/
lemma exists_atoms (A B C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hAB : 0 < C → 0 < A ∧ 0 < B) :
    ∃ (n : ℕ) (w x y : Fin n → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ y i) ∧
        (∑ i, w i * x i = A) ∧ (∑ i, w i * y i = B) ∧
          (∑ i, w i * (x i * y i) = C) := by
  rcases eq_or_lt_of_le hC with hC0 | hCpos
  · refine ⟨2, ![1 / 2, 1 / 2], ![2 * A, 0], ![0, 2 * B], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num
    · simp [Fin.sum_univ_two] <;> norm_num
    · intro i; fin_cases i <;> simp <;> linarith
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_two]
    · simp [Fin.sum_univ_two]
    · simp [Fin.sum_univ_two, ← hC0]
  · have hApos : 0 < A := (hAB hCpos).1
    have hBpos : 0 < B := (hAB hCpos).2
    have hABpos : 0 < A * B := mul_pos hApos hBpos
    have hABne : A * B ≠ 0 := ne_of_gt hABpos
    set k : ℝ := C / (A * B) with hk
    have hkpos : 0 < k := by rw [hk]; exact div_pos hCpos hABpos
    have hkne : k ≠ 0 := ne_of_gt hkpos
    have hkAB : k * (A * B) = C := by rw [hk]; exact div_mul_cancel₀ C hABne
    rcases le_or_gt 1 k with hk1 | hk1
    · refine ⟨2, ![1 / k, 1 - 1 / k], ![A * k, 0], ![B * k, 0], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        fin_cases i
        · simpa using (one_div_pos.mpr hkpos).le
        · have h : 1 / k ≤ 1 := by rw [div_le_iff₀ hkpos]; linarith
          simpa using sub_nonneg.mpr h
      · simp [Fin.sum_univ_two]
      · intro i
        fin_cases i
        · simpa using mul_nonneg hA hkpos.le
        · simp
      · intro i
        fin_cases i
        · simpa using mul_nonneg hB hkpos.le
        · simp
      · simp [Fin.sum_univ_two]
        field_simp
      · simp [Fin.sum_univ_two]
        field_simp
      · simp only [Fin.sum_univ_two]
        have hstep : 1 / k * ((A * k) * (B * k)) = A * B * k := by field_simp
        rw [show (![1 / k, 1 - 1 / k] : Fin 2 → ℝ) 0 * ((![A * k, 0] : Fin 2 → ℝ) 0 *
            (![B * k, 0] : Fin 2 → ℝ) 0) + (![1 / k, 1 - 1 / k] : Fin 2 → ℝ) 1 *
            ((![A * k, 0] : Fin 2 → ℝ) 1 * (![B * k, 0] : Fin 2 → ℝ) 1)
          = 1 / k * ((A * k) * (B * k)) from by norm_num]
        rw [hstep]
        linarith [hkAB]
    · have hk0 : 0 ≤ 1 - k := by linarith
      refine ⟨3, v3 k ((1 - k) / 2) ((1 - k) / 2), v3 A (2 * A) 0, v3 B 0 (2 * B),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp [v3] <;> linarith
      · simp [Fin.sum_univ_three, v3]; ring
      · intro i; fin_cases i <;> simp [v3] <;> linarith
      · intro i; fin_cases i <;> simp [v3] <;> linarith
      · simp [Fin.sum_univ_three, v3]; ring
      · simp [Fin.sum_univ_three, v3]; ring
      · simp [Fin.sum_univ_three, v3]
        linarith [hkAB]

/-- **Theorem 4.3 ⟸ (the paper's sufficiency).**  A diagonal `D`-picture with
`Tr(ηD) = 1`, nonnegative entries and `d_{+-} ≥ d_{−−}`, `d_{−+} ≥ d_{−−}`, strictly so
when `d_{−−} > 0`, is a convex combination of products of diagonal single-factor Krein
states. -/
theorem sepDiag_of_moments (d : Fin 2 × Fin 2 → ℝ) (hd : ∀ p, 0 ≤ d p)
    (htr : d (0, 0) = 1 + d (0, 1) + d (1, 0) - d (1, 1))
    (h2 : d (1, 1) ≤ d (0, 1)) (h3 : d (1, 1) ≤ d (1, 0))
    (hs : 0 < d (1, 1) → d (1, 1) < d (0, 1) ∧ d (1, 1) < d (1, 0)) : SepDiag d := by
  have hC : 0 ≤ d (1, 1) := hd (1, 1)
  have hA : 0 ≤ d (1, 0) - d (1, 1) := by linarith
  have hB : 0 ≤ d (0, 1) - d (1, 1) := by linarith
  have hAB : 0 < d (1, 1) → 0 < d (1, 0) - d (1, 1) ∧ 0 < d (0, 1) - d (1, 1) := fun hp =>
    ⟨by linarith [(hs hp).2], by linarith [(hs hp).1]⟩
  obtain ⟨n, w, x, y, hw, hws, hx, hy, h1, h2', h3'⟩ :=
    exists_atoms (d (1, 0) - d (1, 1)) (d (0, 1) - d (1, 1)) (d (1, 1)) hA hB hC hAB
  refine ⟨n, w, x, y, hw, hws, hx, hy, ?_⟩
  rw [dvec_eq_of_trace d htr]
  exact dvec_eq_sum w x y _ _ _ hws h1 h2' h3'

/-- **Theorem 4.3: the criterion is exact in the classical sector.**

For a diagonal `D`-picture `D = diag(d_{++}, d_{+-}, d_{−+}, d_{−−}) ≥ 0` with
`Tr(ηD) = 1` (i.e. `d_{++} = 1 + d_{+-} + d_{−+} − d_{−−}`), the state `ρ = ηD` is
`η`-separable — a convex combination of products of single-factor Krein states — **if and
only if** `d_{+-} ≥ d_{−−}`, `d_{−+} ≥ d_{−−}` and both inequalities are strict when
`d_{−−} > 0`. -/
theorem sepDiag_iff_moments (d : Fin 2 × Fin 2 → ℝ) (hd : ∀ p, 0 ≤ d p)
    (htr : d (0, 0) = 1 + d (0, 1) + d (1, 0) - d (1, 1)) :
    SepDiag d ↔ d (1, 1) ≤ d (0, 1) ∧ d (1, 1) ≤ d (1, 0) ∧
      (0 < d (1, 1) → d (1, 1) < d (0, 1) ∧ d (1, 1) < d (1, 0)) :=
  ⟨moments_of_sepDiag d, fun ⟨h2, h3, hs⟩ => sepDiag_of_moments d hd htr h2 h3 hs⟩

/-- **Theorem 4.3, matrix form**: the same criterion for `SepMatrix`, i.e. for `ρ = η diag d`
being a convex combination of products of arbitrary (not necessarily diagonal) single-factor
Krein states. -/
theorem sepMatrix_iff_moments (d : Fin 2 × Fin 2 → ℝ) (hd : ∀ p, 0 ≤ d p)
    (htr : d (0, 0) = 1 + d (0, 1) + d (1, 0) - d (1, 1)) :
    SepMatrix d ↔ d (1, 1) ≤ d (0, 1) ∧ d (1, 1) ≤ d (1, 0) ∧
      (0 < d (1, 1) → d (1, 1) < d (0, 1) ∧ d (1, 1) < d (1, 0)) := by
  rw [sepMatrix_iff_sepDiag]
  exact sepDiag_iff_moments d hd htr

/-! ### Theorem 4.4: `diag(3,2,1,1)` is a Krein state and is entangled -/

/-- The diagonal profile of `D = diag(3,2,1,1)` in the order `(+,+), (+,−), (−,+), (−,−)`. -/
def d3211 (p : Fin 2 × Fin 2) : ℝ :=
  if p = ((0, 0) : Fin 2 × Fin 2) then 3
  else if p = ((0, 1) : Fin 2 × Fin 2) then 2
  else if p = ((1, 0) : Fin 2 × Fin 2) then 1
  else 1

lemma d3211_pp : d3211 ((0, 0) : Fin 2 × Fin 2) = 3 := by simp [d3211]
lemma d3211_pm : d3211 ((0, 1) : Fin 2 × Fin 2) = 2 := by simp [d3211]
lemma d3211_mp : d3211 ((1, 0) : Fin 2 × Fin 2) = 1 := by simp [d3211]
lemma d3211_mm : d3211 ((1, 1) : Fin 2 × Fin 2) = 1 := by simp [d3211]

/-- The `D`-picture of the state of Theorem 4.4: `diag(3,2,1,1)`. -/
noncomputable def D3211 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := Matrix.diagonal d3211

/-- The four entries of `D3211`. -/
lemma D3211_entries :
    D3211 ((0, 0) : Fin 2 × Fin 2) ((0, 0) : Fin 2 × Fin 2) = 3 ∧
    D3211 ((0, 1) : Fin 2 × Fin 2) ((0, 1) : Fin 2 × Fin 2) = 2 ∧
    D3211 ((1, 0) : Fin 2 × Fin 2) ((1, 0) : Fin 2 × Fin 2) = 1 ∧
    D3211 ((1, 1) : Fin 2 × Fin 2) ((1, 1) : Fin 2 × Fin 2) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [D3211, d3211_pp, d3211_pm, d3211_mp, d3211_mm]

/-- `diag(3,2,1,1)` is positive semidefinite. -/
theorem D3211_posSemidef : D3211.PosSemidef := by
  rw [D3211]
  refine Matrix.PosSemidef.diagonal ?_
  intro p
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [d3211]

/-- `Tr(η D) = 1` for `D = diag(3,2,1,1)`: it is a Krein state. -/
theorem D3211_trace_eta : Matrix.trace (eta4 * D3211) = 1 := by
  have h : eta4 * D3211 = Matrix.diagonal
      (fun p : Fin 2 × Fin 2 => eta11 p.1 p.1 * eta11 p.2 p.2 * d3211 p) := by
    rw [eta4_diag, D3211, Matrix.diagonal_mul_diagonal]
  rw [h, Matrix.trace_diagonal, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, eta11, d3211, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.of_apply]
  norm_num

/-- **Theorem 4.4.**  `D = diag(3,2,1,1)` is a Krein state (PSD with `Tr(ηD) = 1`) whose
state `ρ = ηD` admits **no** decomposition as a convex combination of products of
single-factor Krein states.  The failure is the strictness clause: `d_{−+} = d_{−−} = 1 > 0`,
i.e. in the paper's `λ`-coordinates `λ₃ + λ₄ = 0` while `λ₄ = 1 ≠ 0`. -/
theorem diag_3211_entangled :
    D3211.PosSemidef ∧ Matrix.trace (eta4 * D3211) = 1 ∧
      ¬ SepMatrix d3211 ∧ ¬ SepDiag d3211 := by
  refine ⟨D3211_posSemidef, D3211_trace_eta, ?_, ?_⟩
  · intro hsep
    have h := moments_of_sepMatrix d3211 hsep
    rw [d3211_pm, d3211_mp, d3211_mm] at h
    obtain ⟨-, -, hs⟩ := h
    have := (hs (by norm_num : (0 : ℝ) < 1)).2
    norm_num at this
  · intro hsep
    have h := moments_of_sepDiag d3211 hsep
    rw [d3211_pm, d3211_mp, d3211_mm] at h
    obtain ⟨-, -, hs⟩ := h
    have := (hs (by norm_num : (0 : ℝ) < 1)).2
    norm_num at this

/-- The paper's own route to Theorem 4.4: in the `λ`-coordinates
`(λ₁,λ₂,λ₃,λ₄) = (d_{++}, −d_{+-}, −d_{−+}, d_{−−})`, the state `diag(3,2,1,1)` has
`λ₃ + λ₄ = 0` while `λ₄ = 1 ≠ 0`, which Corollary 4.2 forbids. -/
theorem moment_violation_3211 :
    -(d3211 ((1, 0) : Fin 2 × Fin 2)) + d3211 ((1, 1) : Fin 2 × Fin 2) = 0 ∧
      d3211 ((1, 1) : Fin 2 × Fin 2) ≠ 0 := by
  rw [d3211_mp, d3211_mm]
  norm_num

/-- `Tr(η · diag d) = d_{++} − d_{+-} − d_{−+} + d_{−−}`: the hypothesis
`d_{++} = 1 + d_{+-} + d_{−+} − d_{−−}` used throughout is exactly `Tr(ηD) = 1`. -/
theorem trace_eta4_diagonal (d : Fin 2 × Fin 2 → ℝ) :
    Matrix.trace (eta4 * Matrix.diagonal d) =
      d (0, 0) - d (0, 1) - d (1, 0) + d (1, 1) := by
  have h : eta4 * Matrix.diagonal d = Matrix.diagonal
      (fun p : Fin 2 × Fin 2 => eta11 p.1 p.1 * eta11 p.2 p.2 * d p) := by
    rw [eta4_diag, Matrix.diagonal_mul_diagonal]
  rw [h, Matrix.trace_diagonal, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, eta11, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
  ring

/-- **Theorem 4.3 in the paper's own `λ`-coordinates.**  For `ρ = ηD` diagonal with
`λ = (λ₁,λ₂,λ₃,λ₄) = (d_{++}, −d_{+-}, −d_{−+}, d_{−−})` the criterion reads
`λ₂ + λ₄ ≤ 0`, `λ₃ + λ₄ ≤ 0`, both strict when `λ₄ > 0`. -/
theorem sepDiag_iff_lambda (d : Fin 2 × Fin 2 → ℝ) (hd : ∀ p, 0 ≤ d p)
    (htr : d (0, 0) = 1 + d (0, 1) + d (1, 0) - d (1, 1)) :
    SepDiag d ↔ -d (0, 1) + d (1, 1) ≤ 0 ∧ -d (1, 0) + d (1, 1) ≤ 0 ∧
      (0 < d (1, 1) → -d (0, 1) + d (1, 1) < 0 ∧ -d (1, 0) + d (1, 1) < 0) := by
  rw [sepDiag_iff_moments d hd htr]
  constructor
  · rintro ⟨h2, h3, hs⟩
    exact ⟨by linarith, by linarith,
      fun hp => ⟨by linarith [(hs hp).1], by linarith [(hs hp).2]⟩⟩
  · rintro ⟨h2, h3, hs⟩
    exact ⟨by linarith, by linarith,
      fun hp => ⟨by linarith [(hs hp).1], by linarith [(hs hp).2]⟩⟩

/-- Non-vacuity: the vacuum product `Dmat 0 ⊗ Dmat 0 = diag(1,0,0,0)` is separable. -/
theorem sepDiag_vacuum : SepDiag (atomDiag 0 0) := by
  refine ⟨1, fun _ => 1, fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; norm_num
  · simp
  · intro i; norm_num
  · intro i; norm_num
  · funext p
    simp

/-- Consistency check: the criterion accepts every product atom `x, y ≥ 0`, *with* the
strictness clause when `xy > 0`. -/
theorem moments_atom (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    atomDiag x y (1, 1) ≤ atomDiag x y (0, 1) ∧
      atomDiag x y (1, 1) ≤ atomDiag x y (1, 0) ∧
      (0 < atomDiag x y (1, 1) →
        atomDiag x y (1, 1) < atomDiag x y (0, 1) ∧
          atomDiag x y (1, 1) < atomDiag x y (1, 0)) := by
  rw [atomDiag_pm, atomDiag_mp, atomDiag_mm]
  refine ⟨by nlinarith, by nlinarith, fun hp => ⟨by nlinarith, by nlinarith⟩⟩

/-- The ρ-picture atom's diagonal (item 1's four numbers) obtained from the `D`-picture ones by
applying `η`: `((1+x)(1+y), −(1+x)y, −x(1+y), xy)`.  This is the sign check that the two
pictures are kept apart correctly; item 1 itself is `MomentIdentities.atom_diagonal` in
`results/lean/moment_identities.lean` and is not re-proved here. -/
theorem rhoAtom_diag (x y : ℝ) :
    rhoAtom x y ((0, 0) : Fin 2 × Fin 2) ((0, 0) : Fin 2 × Fin 2) = (1 + x) * (1 + y) ∧
    rhoAtom x y ((0, 1) : Fin 2 × Fin 2) ((0, 1) : Fin 2 × Fin 2) = -((1 + x) * y) ∧
    rhoAtom x y ((1, 0) : Fin 2 × Fin 2) ((1, 0) : Fin 2 × Fin 2) = -(x * (1 + y)) ∧
    rhoAtom x y ((1, 1) : Fin 2 × Fin 2) ((1, 1) : Fin 2 × Fin 2) = x * y := by
  have h1 : rhoAtom x y = Matrix.diagonal
      (fun p : Fin 2 × Fin 2 => eta11 p.1 p.1 * eta11 p.2 p.2 * atomDiag x y p) := by
    rw [rhoAtom_eq, eta4_diag, DAtom_eq_diagonal, Matrix.diagonal_mul_diagonal]
  have key : ∀ p : Fin 2 × Fin 2, rhoAtom x y p p =
      eta11 p.1 p.1 * eta11 p.2 p.2 * atomDiag x y p := by
    intro p
    rw [h1, Matrix.diagonal_apply, if_pos rfl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [key]; simp [eta11, atomDiag_pp]
  · rw [key]; simp [eta11, atomDiag_pm]
  · rw [key]; simp [eta11, atomDiag_mp]
  · rw [key]; simp [eta11, atomDiag_mm]

/-- `η ⊗ η` is an involution: `(η ⊗ η)² = 1` (needed to pass between the `ρ`- and `D`-pictures,
since `ρ = η D ⟺ D = η ρ`). -/
lemma eta4_mul_eta4 : eta4 * eta4 = 1 := by
  ext p q
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [eta4, eta11, Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_prod_type]

/-- `Matrix.diagonal` is injective. -/
lemma diagonal_injective {u v : Fin 2 × Fin 2 → ℝ}
    (h : Matrix.diagonal u = Matrix.diagonal v) : u = v := by
  funext p
  have h' := congrFun (congrFun h p) p
  simpa [Matrix.diagonal_apply] using h'

/-- **The literal form of the batch statement.**  `SepRho d` says that `ρ = η diag d` is a convex
combination of atoms `kron (η · Dmat x) (η · Dmat y)` with `x, y ≥ 0`: products of single-factor
Krein states `η · diag(1+t,t) = diag(1+t, −t)`, i.e. `ρ_A ⊗ ρ_B` in the paper's ρ-picture.
This is the form in which item 1 (`atom_diagonal_eps`) computes diagonals. -/
def SepRho (d : Fin 2 × Fin 2 → ℝ) : Prop :=
  ∃ (n : ℕ) (w x y : Fin n → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ y i) ∧
      eta4 * Matrix.diagonal d = ∑ i, w i • rhoAtom (x i) (y i)

/-- The ρ-picture and the `D`-picture of separability in the diagonal sector agree, because
`kron (ηA)(ηB) = (η⊗η) kron A B` (`kron_eta11`) and `(η⊗η)² = 1`. -/
theorem sepRho_iff_sepDiag (d : Fin 2 × Fin 2 → ℝ) : SepRho d ↔ SepDiag d := by
  constructor
  · rintro ⟨n, w, x, y, hw, hws, hx, hy, hρ⟩
    refine ⟨n, w, x, y, hw, hws, hx, hy, diagonal_injective ?_⟩
    have hstep : ∑ i, w i • rhoAtom (x i) (y i)
        = eta4 * ∑ i, w i • Matrix.diagonal (atomDiag (x i) (y i)) := by
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, ← DAtom_eq_diagonal, ← rhoAtom_eq]
    rw [hstep] at hρ
    have h2 : Matrix.diagonal d = ∑ i, w i • Matrix.diagonal (atomDiag (x i) (y i)) := by
      have h3 := congrArg (fun M => eta4 * M) hρ
      simp only [← Matrix.mul_assoc, eta4_mul_eta4, Matrix.one_mul] at h3
      exact h3
    rw [h2, diagonal_sum_smul]
  · rintro ⟨n, w, x, y, hw, hws, hx, hy, hd⟩
    refine ⟨n, w, x, y, hw, hws, hx, hy, ?_⟩
    rw [hd, diagonal_sum_smul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, ← DAtom_eq_diagonal, ← rhoAtom_eq]

/-- The hypothesis `∀ p, 0 ≤ d p` used in the criterion is exactly `diag d ⪰ 0`, i.e. the paper's
`D ≥ 0`. -/
lemma posSemidef_diagonal_iff (d : Fin 2 × Fin 2 → ℝ) :
    (Matrix.diagonal d).PosSemidef ↔ ∀ p, 0 ≤ d p := by
  constructor
  · intro h p
    have h' := Matrix.PosSemidef.diag_nonneg h (i := p)
    simpa [Matrix.diagonal_apply] using h'
  · intro h
    exact Matrix.PosSemidef.diagonal h

end M1

/-! ### Axiom audit -/

#print axioms M1.kron_eta11
#print axioms M1.rhoAtom_eq
#print axioms M1.DAtom_eq_diagonal
#print axioms M1.atomDiag_pp
#print axioms M1.trace_eta11_mul
#print axioms M1.krein_diag_entry
#print axioms M1.krein_diag_form
#print axioms M1.Dmat_isKreinState
#print axioms M1.diag_entry_of_sum
#print axioms M1.moments_of_sepMatrix
#print axioms M1.sepDiag_of_sepMatrix
#print axioms M1.sepMatrix_of_sepDiag
#print axioms M1.sepMatrix_iff_sepDiag
#print axioms M1.moments_of_sepDiag
#print axioms M1.dvec_eq_sum
#print axioms M1.dvec_eq_of_trace
#print axioms M1.exists_atoms
#print axioms M1.sepDiag_of_moments
#print axioms M1.sepDiag_iff_moments
#print axioms M1.sepMatrix_iff_moments
#print axioms M1.posSemidef_diagonal_iff
#print axioms M1.eta4_mul_eta4
#print axioms M1.diagonal_injective
#print axioms M1.sepRho_iff_sepDiag
#print axioms M1.rhoAtom_diag
#print axioms M1.trace_eta4_diagonal
#print axioms M1.sepDiag_iff_lambda
#print axioms M1.sepDiag_vacuum
#print axioms M1.moments_atom
#print axioms M1.D3211_posSemidef
#print axioms M1.D3211_trace_eta
#print axioms M1.diag_3211_entangled
#print axioms M1.moment_violation_3211
