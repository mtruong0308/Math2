import Mathlib

/-!
# Paper E, §2 and §4: the margin's failure on the product, and the exact criterion
in the classical (diagonal) sector

This file machine-checks, over `ℝ`:

* Remark 2.5: the operator inequality `D ≥ η` of a `(1,1)` Krein state fails on the
  *product* of two `(1,1)` factors: `D = |e₋e₋⟩⟨e₋e₋|` on `Fin 2 × Fin 2` has
  `D ⪰ 0`, `Tr(η D) = 1` and `D₊₊ = 0`.
* Theorem 4.3 (printed `thm:criterion`): for `D = diag(d)` diagonal with `Tr(η D) = 1`,
  the state `ρ = η D` is `η`-separable iff `d₊₋ ≥ d₋₋`, `d₋₊ ≥ d₋₋`, and both are
  strict when `d₋₋ > 0`.
* Theorem 4.4: `diag(3,2,1,1)` is `η`-entangled (the failure of the strict inequality).
* Theorem 4.5: `diag(3+2ε, 2+ε, 1+ε, 1)` is `η`-separable for `0 < ε` with
  `ε (1+ε) ≤ 1`, by an explicit two-atom decomposition.

Conventions.  `Fin 2 × Fin 2` is ordered `(+,+), (+,−), (−,+), (−,−)`; `η = diag(1,-1)`
on a factor and `η ⊗ η` on the product.  `D` is the `D`-picture, `ρ = η D`.
Everything is real here, which is a choice of witness: `ℂ` does carry a `PartialOrder`
under `open scoped ComplexOrder`, so `Matrix.PosSemidef` can be stated over `ℂ` --- the last
section of this file does exactly that.  All witnesses used here are real.
-/

namespace KreinEntanglement

open Matrix

/-! ## The Krein background symmetry -/

/-- `η` on a factor of signature `(1,1)`: index `0` is `+`, index `1` is `−`. -/
def eta2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- The diagonal of `η` as a function. -/
def e2 : Fin 2 → ℝ := ![1, -1]

theorem eta2_eq_diagonal : eta2 = diagonal e2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eta2, e2, Matrix.diagonal]

/-- The Kronecker product on `Fin 2 × Fin 2`: `kron A B (a,c) (b,d) = A a b * B c d`. -/
def kron (A B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun p q => A p.1 q.1 * B p.2 q.2

theorem kron_mul_kron (A A' B B' : Matrix (Fin 2) (Fin 2) ℝ) :
    kron (A * A') (B * B') = kron A B * kron A' B' := by
  ext p q
  simp only [kron, Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_prod_type]
  ring

theorem kron_diagonal (a b : Fin 2 → ℝ) :
    kron (diagonal a) (diagonal b) = diagonal (fun j : Fin 2 × Fin 2 => a j.1 * b j.2) := by
  ext p q
  simp only [kron, Matrix.diagonal]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2, Prod.ext_iff]

/-- `η ⊗ η` on the product of two `(1,1)` factors. -/
def eta4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := kron eta2 eta2

/-- The diagonal of `η ⊗ η` as a function: `+1` on `(+,+)` and `(−,−)`, `−1` elsewhere. -/
def e4 : Fin 2 × Fin 2 → ℝ := fun j => e2 j.1 * e2 j.2

theorem eta4_eq_diagonal : eta4 = diagonal e4 := by
  rw [eta4, eta2_eq_diagonal, kron_diagonal]
  rfl

/-- Multiplication by `η ⊗ η` on the left rescales a diagonal matrix entrywise by `e4`. -/
theorem eta4_mul_diagonal (d : Fin 2 × Fin 2 → ℝ) :
    eta4 * diagonal d = diagonal (fun j => e4 j * d j) := by
  rw [eta4_eq_diagonal, diagonal_mul_diagonal]

end KreinEntanglement

namespace KreinEntanglement

open Matrix

/-! ## One-mode Krein states and product atoms -/

/-- The occupation numbers of a one-mode Krein state `D = diag(1+x, x)`. -/
def occ (x : ℝ) : Fin 2 → ℝ := ![1 + x, x]

/-- The `D`-picture of a one-mode Krein state with occupation `x`: `diag(1+x, x)`. -/
def DA (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := diagonal (occ x)

/-- The product of two one-mode Krein states, in `ρ`-language: `(η A) ⊗ (η B)`. -/
def atom (x y : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  kron (eta2 * DA x) (eta2 * DA y)

/-- The diagonal of the atom `(η A) ⊗ (η B)`. -/
def atomDiag (x y : ℝ) : Fin 2 × Fin 2 → ℝ :=
  fun j => (e2 j.1 * occ x j.1) * (e2 j.2 * occ y j.2)

theorem eta2_mul_DA (x : ℝ) : eta2 * DA x = diagonal (fun i => e2 i * occ x i) := by
  rw [eta2_eq_diagonal, DA, diagonal_mul_diagonal]

theorem atom_eq_diagonal (x y : ℝ) : atom x y = diagonal (atomDiag x y) := by
  rw [atom, eta2_mul_DA, eta2_mul_DA, kron_diagonal]
  rfl

/-- `(+,+)`-entry of one product atom: `(1+x)(1+y)`. -/
theorem atom_pp (x y : ℝ) :
    atom x y ((0, 0) : Fin 2 × Fin 2) ((0, 0) : Fin 2 × Fin 2) = (1 + x) * (1 + y) := by
  rw [atom_eq_diagonal, diagonal_apply_eq]
  simp [atomDiag, e2, occ]

/-- `(+,−)`-entry of one product atom: `-(1+x)y`. -/
theorem atom_pm (x y : ℝ) :
    atom x y ((0, 1) : Fin 2 × Fin 2) ((0, 1) : Fin 2 × Fin 2) = -((1 + x) * y) := by
  rw [atom_eq_diagonal, diagonal_apply_eq]
  simp [atomDiag, e2, occ]

/-- `(−,+)`-entry of one product atom: `-x(1+y)`. -/
theorem atom_mp (x y : ℝ) :
    atom x y ((1, 0) : Fin 2 × Fin 2) ((1, 0) : Fin 2 × Fin 2) = -(x * (1 + y)) := by
  rw [atom_eq_diagonal, diagonal_apply_eq]
  simp [atomDiag, e2, occ]

/-- `(−,−)`-entry of one product atom: `xy`. -/
theorem atom_mm (x y : ℝ) :
    atom x y ((1, 1) : Fin 2 × Fin 2) ((1, 1) : Fin 2 × Fin 2) = x * y := by
  rw [atom_eq_diagonal, diagonal_apply_eq]
  simp [atomDiag, e2, occ]

/-- **The diagonal of one product atom**, in the paper's order
`(+,+), (+,−), (−,+), (−,−)`: `((1+x)(1+y), -(1+x)y, -x(1+y), xy)`. -/
theorem atom_diagonal (x y : ℝ) :
    atom x y ((0, 0) : Fin 2 × Fin 2) ((0, 0) : Fin 2 × Fin 2) = (1 + x) * (1 + y) ∧
    atom x y ((0, 1) : Fin 2 × Fin 2) ((0, 1) : Fin 2 × Fin 2) = -((1 + x) * y) ∧
    atom x y ((1, 0) : Fin 2 × Fin 2) ((1, 0) : Fin 2 × Fin 2) = -(x * (1 + y)) ∧
    atom x y ((1, 1) : Fin 2 × Fin 2) ((1, 1) : Fin 2 × Fin 2) = x * y :=
  ⟨atom_pp x y, atom_pm x y, atom_mp x y, atom_mm x y⟩

theorem smul_diagonal (p : ℝ) (u : Fin 2 × Fin 2 → ℝ) :
    p • diagonal u = diagonal (fun j => p * u j) := by
  ext j k
  by_cases h : j = k <;> simp [h, Matrix.smul_apply]

theorem sum_diagonal {ι : Type*} [Fintype ι] (u : ι → Fin 2 × Fin 2 → ℝ) :
    (∑ i, diagonal (u i)) = diagonal (fun j => ∑ i, u i j) := by
  ext j k
  by_cases h : j = k <;> simp [h, Matrix.sum_apply]

/-- A convex combination of product atoms is diagonal, with the summed diagonal. -/
theorem sum_smul_atom {ι : Type*} [Fintype ι] (p x y : ι → ℝ) :
    (∑ i, p i • atom (x i) (y i)) =
      diagonal (fun j => ∑ i, p i * atomDiag (x i) (y i) j) := by
  simp only [atom_eq_diagonal, smul_diagonal, sum_diagonal]

theorem sum_pp {ι : Type*} [Fintype ι] (p x y : ι → ℝ) :
    (∑ i, p i • atom (x i) (y i)) ((0, 0) : Fin 2 × Fin 2) ((0, 0) : Fin 2 × Fin 2)
      = ∑ i, p i * ((1 + x i) * (1 + y i)) := by
  rw [sum_smul_atom, diagonal_apply_eq]
  exact Finset.sum_congr rfl fun i _ => by simp [atomDiag, e2, occ]

theorem sum_pm {ι : Type*} [Fintype ι] (p x y : ι → ℝ) :
    (∑ i, p i • atom (x i) (y i)) ((0, 1) : Fin 2 × Fin 2) ((0, 1) : Fin 2 × Fin 2)
      = -∑ i, p i * ((1 + x i) * y i) := by
  rw [sum_smul_atom, diagonal_apply_eq, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp [atomDiag, e2, occ]

theorem sum_mp {ι : Type*} [Fintype ι] (p x y : ι → ℝ) :
    (∑ i, p i • atom (x i) (y i)) ((1, 0) : Fin 2 × Fin 2) ((1, 0) : Fin 2 × Fin 2)
      = -∑ i, p i * (x i * (1 + y i)) := by
  rw [sum_smul_atom, diagonal_apply_eq, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp [atomDiag, e2, occ]

theorem sum_mm {ι : Type*} [Fintype ι] (p x y : ι → ℝ) :
    (∑ i, p i • atom (x i) (y i)) ((1, 1) : Fin 2 × Fin 2) ((1, 1) : Fin 2 × Fin 2)
      = ∑ i, p i * (x i * y i) := by
  rw [sum_smul_atom, diagonal_apply_eq]
  exact Finset.sum_congr rfl fun i _ => by simp [atomDiag, e2, occ]

end KreinEntanglement

namespace KreinEntanglement

open Matrix

/-! ## Krein states and `η`-separability -/

/-- A Krein state on one `(1,1)` factor: a positive semidefinite `D` with `Tr(η D) = 1`. -/
def IsKreinState2 (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  A.PosSemidef ∧ Matrix.trace (eta2 * A) = 1

/-- `M` is `η`-separable if it is a convex combination of products `(η A) ⊗ (η B)` of Krein
states on the two `(1,1)` factors (paper E, Definition 1.3, in the `ρ`-picture). -/
def EtaSeparable (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (A B : ι → Matrix (Fin 2) (Fin 2) ℝ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (∀ i, IsKreinState2 (A i)) ∧ (∀ i, IsKreinState2 (B i)) ∧
      M = ∑ i, p i • kron (eta2 * A i) (eta2 * B i)

/-- `Tr(η A) = A₊₊ - A₋₋` on a `(1,1)` factor. -/
theorem trace_eta2_mul (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.trace (eta2 * A) = A 0 0 - A 1 1 := by
  have h0 : (eta2 * A) 0 0 = A 0 0 := by simp [eta2, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : (eta2 * A) 1 1 = -A 1 1 := by simp [eta2, Matrix.mul_apply, Fin.sum_univ_two]
  rw [Matrix.trace_fin_two, h0, h1]
  ring

/-- A Krein state on a `(1,1)` factor has `A₊₊ = A₋₋ + 1`: its trace in the Krein sense is one. -/
theorem kreinState_00 {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsKreinState2 A) :
    A 0 0 = A 1 1 + 1 := by
  have h := trace_eta2_mul A
  have := hA.2
  linarith

/-- The `(0,0)` entry of `η A`. -/
theorem eta2_mul_apply_00 (A : Matrix (Fin 2) (Fin 2) ℝ) : (eta2 * A) 0 0 = A 0 0 := by
  simp [eta2, Matrix.mul_apply, Fin.sum_univ_two]

/-- The `(1,1)` entry of `η A`. -/
theorem eta2_mul_apply_11 (A : Matrix (Fin 2) (Fin 2) ℝ) : (eta2 * A) 1 1 = -A 1 1 := by
  simp [eta2, Matrix.mul_apply, Fin.sum_univ_two]

/-- Entrywise form of a finite sum of scaled matrices. -/
theorem sum_smul_apply {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (M : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) (j k : Fin 2 × Fin 2) :
    (∑ i, p i • M i) j k = ∑ i, p i * M i j k := by
  simp [Matrix.sum_apply, Matrix.smul_apply]

/-- **Necessity half of Theorem 4.3** (`cor:moments` in these coordinates): an `η`-separable
state with diagonal `D`-picture `d` satisfies `d₊₋ ≥ d₋₋`, `d₋₊ ≥ d₋₋`, strictly when
`d₋₋ > 0`. -/
theorem criterion_necessity {d : Fin 2 × Fin 2 → ℝ}
    (h : EtaSeparable (eta4 * diagonal d)) :
    d (0, 1) ≥ d (1, 1) ∧ d (1, 0) ≥ d (1, 1) ∧
      (0 < d (1, 1) → d (0, 1) > d (1, 1) ∧ d (1, 0) > d (1, 1)) := by
  obtain ⟨ι, hι, p, A, B, hp, hsum, hA, hB, hM⟩ := h
  -- the three diagonal entries of the decomposition
  have h01 : d (0, 1) = ∑ i, p i * ((1 + A i 1 1) * (B i 1 1)) := by
    have hL : (eta4 * diagonal d) (0, 1) (0, 1) = -d (0, 1) := by
      rw [eta4_mul_diagonal, diagonal_apply_eq]
      simp [e4, e2]
    have hR : (∑ i, p i • kron (eta2 * A i) (eta2 * B i)) (0, 1) (0, 1)
        = -∑ i, p i * ((1 + A i 1 1) * (B i 1 1)) := by
      rw [sum_smul_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [kron, eta2_mul_apply_00, eta2_mul_apply_11, kreinState_00 (hA i)]
        ring
    have hentry := congrFun (congrFun hM ((0, 1) : Fin 2 × Fin 2)) ((0, 1) : Fin 2 × Fin 2)
    rw [hL, hR] at hentry
    linarith
  have h10 : d (1, 0) = ∑ i, p i * ((A i 1 1) * (1 + B i 1 1)) := by
    have hL : (eta4 * diagonal d) (1, 0) (1, 0) = -d (1, 0) := by
      rw [eta4_mul_diagonal, diagonal_apply_eq]
      simp [e4, e2]
    have hR : (∑ i, p i • kron (eta2 * A i) (eta2 * B i)) (1, 0) (1, 0)
        = -∑ i, p i * ((A i 1 1) * (1 + B i 1 1)) := by
      rw [sum_smul_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [kron, eta2_mul_apply_00, eta2_mul_apply_11, kreinState_00 (hB i)]
        ring
    have hentry := congrFun (congrFun hM ((1, 0) : Fin 2 × Fin 2)) ((1, 0) : Fin 2 × Fin 2)
    rw [hL, hR] at hentry
    linarith
  have h11 : d (1, 1) = ∑ i, p i * (A i 1 1 * B i 1 1) := by
    have hL : (eta4 * diagonal d) (1, 1) (1, 1) = d (1, 1) := by
      rw [eta4_mul_diagonal, diagonal_apply_eq]
      simp [e4, e2]
    have hR : (∑ i, p i • kron (eta2 * A i) (eta2 * B i)) (1, 1) (1, 1)
        = ∑ i, p i * (A i 1 1 * B i 1 1) := by
      rw [sum_smul_apply]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [kron, eta2_mul_apply_11]
        ring
    have hentry := congrFun (congrFun hM ((1, 1) : Fin 2 × Fin 2)) ((1, 1) : Fin 2 × Fin 2)
    rw [hL, hR] at hentry
    exact hentry
  have hx : ∀ i, 0 ≤ A i 1 1 := fun i => (hA i).1.diag_nonneg
  have hy : ∀ i, 0 ≤ B i 1 1 := fun i => (hB i).1.diag_nonneg
  have hdiff1 : d (0, 1) - d (1, 1) = ∑ i, p i * (B i 1 1) := by
    rw [h01, h11, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hdiff2 : d (1, 0) - d (1, 1) = ∑ i, p i * (A i 1 1) := by
    rw [h10, h11, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hnn1 : 0 ≤ ∑ i, p i * (B i 1 1) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hy i)
  have hnn2 : 0 ≤ ∑ i, p i * (A i 1 1) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hx i)
  have hnn3 : 0 ≤ ∑ i, p i * (A i 1 1 * B i 1 1) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (mul_nonneg (hx i) (hy i))
  refine ⟨by linarith, by linarith, ?_⟩
  intro hC
  have hpos : 0 < ∑ i, p i * (A i 1 1 * B i 1 1) := by rw [← h11]; exact hC
  rw [Finset.sum_pos_iff_of_nonneg (fun i _ => mul_nonneg (hp i) (mul_nonneg (hx i) (hy i)))]
    at hpos
  obtain ⟨i, _, hi⟩ := hpos
  have hpi : 0 < p i := by
    rcases (mul_pos_iff.mp hi) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1
    · exact absurd h2 (not_lt.mpr (mul_nonneg (hx i) (hy i)))
  have hxy : 0 < A i 1 1 * B i 1 1 := by
    rcases (mul_pos_iff.mp hi) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact absurd h1 (not_lt.mpr (hp i))
  have hAx : 0 < A i 1 1 := by
    rcases (mul_pos_iff.mp hxy) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1
    · exact absurd h2 (not_lt.mpr (hy i))
  have hBy : 0 < B i 1 1 := by
    rcases (mul_pos_iff.mp hxy) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact absurd h1 (not_lt.mpr (hx i))
  constructor
  · have hle : p i * (B i 1 1) ≤ ∑ j, p j * (B j 1 1) :=
      Finset.single_le_sum (f := fun j => p j * (B j 1 1)) (fun j _ => mul_nonneg (hp j) (hy j))
        (Finset.mem_univ i)
    have : 0 < p i * (B i 1 1) := mul_pos hpi hBy
    linarith
  · have hle : p i * (A i 1 1) ≤ ∑ j, p j * (A j 1 1) :=
      Finset.single_le_sum (f := fun j => p j * (A j 1 1)) (fun j _ => mul_nonneg (hp j) (hx j))
        (Finset.mem_univ i)
    have : 0 < p i * (A i 1 1) := mul_pos hpi hAx
    linarith

end KreinEntanglement

namespace KreinEntanglement

open Matrix

/-! ## The three-case construction behind Theorem 4.3 -/

/-- Pointwise nonnegativity of a three-vector. -/
theorem vec3_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∀ i : Fin 3, 0 ≤ ![a, b, c] i := by
  intro i
  fin_cases i <;> simp [ha, hb, hc]

/-- **The arithmetic of Theorem 4.3's sufficiency.**  Given moments `A, B, C ≥ 0` with `C > 0`
forcing `A, B > 0`, there are three atoms (weights and occupations) with `Σ p = 1`,
`Σ p x = A`, `Σ p y = B`, `Σ p (xy) = C`.  The three cases are the paper's: `C = 0`,
`k = C/(AB) ≥ 1`, and `k < 1`. -/
theorem exists_moment_data {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : 0 < C → 0 < A ∧ 0 < B) :
    ∃ (p x y : Fin 3 → ℝ), (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, 0 ≤ x i) ∧
      (∀ i, 0 ≤ y i) ∧ (∑ i, p i * x i = A) ∧ (∑ i, p i * y i = B) ∧
      (∑ i, p i * (x i * y i) = C) := by
  by_cases hC0 : C = 0
  · subst hC0
    refine ⟨![1 / 2, 1 / 2, 0], ![2 * A, 0, 0], ![0, 2 * B, 0], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact vec3_nonneg (by norm_num) (by norm_num) (by norm_num)
    · simp [Fin.sum_univ_three] <;> norm_num
    · exact vec3_nonneg (by positivity) (by norm_num) (by norm_num)
    · exact vec3_nonneg (by norm_num) (by positivity) (by norm_num)
    · simp [Fin.sum_univ_three] <;> ring
    · simp [Fin.sum_univ_three] <;> ring
    · simp [Fin.sum_univ_three]
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    obtain ⟨hApos, hBpos⟩ := h hCpos
    have hAB : 0 < A * B := mul_pos hApos hBpos
    have hkpos : 0 < C / (A * B) := div_pos hCpos hAB
    have hkAB : C / (A * B) * (A * B) = C := by field_simp
    by_cases hk1 : 1 ≤ C / (A * B)
    · have hk1' : 1 / (C / (A * B)) ≤ 1 := by rw [div_le_one hkpos]; exact hk1
      refine ⟨![1 / (C / (A * B)), 1 - 1 / (C / (A * B)), 0],
        ![A * (C / (A * B)), 0, 0], ![B * (C / (A * B)), 0, 0], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact vec3_nonneg (by positivity) (by linarith) (by norm_num)
      · simp [Fin.sum_univ_three] <;> ring
      · exact vec3_nonneg (by positivity) (by norm_num) (by norm_num)
      · exact vec3_nonneg (by positivity) (by norm_num) (by norm_num)
      · simp [Fin.sum_univ_three] <;> field_simp
      · simp [Fin.sum_univ_three] <;> field_simp
      · simp [Fin.sum_univ_three] <;> field_simp <;> linear_combination hkAB
    · push_neg at hk1
      refine ⟨![C / (A * B), (1 - C / (A * B)) / 2, (1 - C / (A * B)) / 2],
        ![A, 2 * A, 0], ![B, 0, 2 * B], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact vec3_nonneg (by positivity) (by linarith) (by linarith)
      · simp [Fin.sum_univ_three] <;> ring
      · exact vec3_nonneg (by positivity) (by positivity) (by norm_num)
      · exact vec3_nonneg (by positivity) (by norm_num) (by positivity)
      · simp [Fin.sum_univ_three] <;> ring
      · simp [Fin.sum_univ_three] <;> ring
      · simp [Fin.sum_univ_three] <;> linear_combination hkAB

end KreinEntanglement

namespace KreinEntanglement

open Matrix

/-! ## The one-mode Krein states `diag(1+t,t)` -/

theorem DA_posSemidef {t : ℝ} (ht : 0 ≤ t) : (DA t).PosSemidef := by
  rw [DA, Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> simp [occ] <;> linarith

theorem DA_trace (t : ℝ) : Matrix.trace (eta2 * DA t) = 1 := by
  rw [trace_eta2_mul, DA, diagonal_apply_eq, diagonal_apply_eq]
  simp [occ]

theorem DA_isKreinState {t : ℝ} (ht : 0 ≤ t) : IsKreinState2 (DA t) :=
  ⟨DA_posSemidef ht, DA_trace t⟩

/-! ## Entry computations for the diagonal of a product atom -/

theorem atomDiag_pp (x y : ℝ) : atomDiag x y ((0, 0) : Fin 2 × Fin 2) = (1 + x) * (1 + y) := by
  simp [atomDiag, e2, occ]

theorem atomDiag_pm (x y : ℝ) : atomDiag x y ((0, 1) : Fin 2 × Fin 2) = -((1 + x) * y) := by
  simp [atomDiag, e2, occ]

theorem atomDiag_mp (x y : ℝ) : atomDiag x y ((1, 0) : Fin 2 × Fin 2) = -(x * (1 + y)) := by
  simp [atomDiag, e2, occ]

theorem atomDiag_mm (x y : ℝ) : atomDiag x y ((1, 1) : Fin 2 × Fin 2) = x * y := by
  simp [atomDiag, e2, occ]

theorem e4_pp : e4 ((0, 0) : Fin 2 × Fin 2) = 1 := by simp [e4, e2]
theorem e4_pm : e4 ((0, 1) : Fin 2 × Fin 2) = -1 := by simp [e4, e2]
theorem e4_mp : e4 ((1, 0) : Fin 2 × Fin 2) = -1 := by simp [e4, e2]
theorem e4_mm : e4 ((1, 1) : Fin 2 × Fin 2) = 1 := by simp [e4, e2]

/-- **Sufficiency half of Theorem 4.3**: the three moment inequalities produce an explicit
`η`-separable decomposition. -/
theorem criterion_sufficiency {d : Fin 2 × Fin 2 → ℝ}
    (hd : (diagonal d).PosSemidef)
    (htr : d (0, 0) - d (0, 1) - d (1, 0) + d (1, 1) = 1)
    (h1 : d (1, 1) ≤ d (0, 1)) (h2 : d (1, 1) ≤ d (1, 0))
    (h3 : 0 < d (1, 1) → d (1, 1) < d (0, 1) ∧ d (1, 1) < d (1, 0)) :
    EtaSeparable (eta4 * diagonal d) := by
  have hC : 0 ≤ d (1, 1) := (Matrix.posSemidef_diagonal_iff.mp hd) (1, 1)
  obtain ⟨p, x, y, hp, hsum, hx, hy, hpx, hpy, hpxy⟩ :=
    exists_moment_data (A := d (1, 0) - d (1, 1)) (B := d (0, 1) - d (1, 1)) (C := d (1, 1))
      (by linarith) (by linarith) hC
      (fun hc => ⟨by linarith [(h3 hc).2], by linarith [(h3 hc).1]⟩)
  -- the four diagonal entries of the assembled state
  have e00 : ∑ i, p i * ((1 + x i) * (1 + y i)) = d (0, 0) := by
    have h : ∀ i, p i * ((1 + x i) * (1 + y i))
        = p i + p i * x i + p i * y i + p i * (x i * y i) := by intro i; ring
    simp only [h, Finset.sum_add_distrib, hsum, hpx, hpy, hpxy]
    linarith
  have e01 : ∑ i, p i * ((1 + x i) * y i) = d (0, 1) := by
    have h : ∀ i, p i * ((1 + x i) * y i) = p i * y i + p i * (x i * y i) := by
      intro i; ring
    simp only [h, Finset.sum_add_distrib, hpy, hpxy]
    linarith
  have e10 : ∑ i, p i * (x i * (1 + y i)) = d (1, 0) := by
    have h : ∀ i, p i * (x i * (1 + y i)) = p i * x i + p i * (x i * y i) := by
      intro i; ring
    simp only [h, Finset.sum_add_distrib, hpx, hpxy]
    linarith
  have e11 : ∑ i, p i * (x i * y i) = d (1, 1) := by
    rw [hpxy]
  refine ⟨Fin 3, inferInstance, p, fun i => DA (x i), fun i => DA (y i), hp, hsum,
    fun i => DA_isKreinState (hx i), fun i => DA_isKreinState (hy i), ?_⟩
  show eta4 * diagonal d = ∑ i, p i • atom (x i) (y i)
  rw [eta4_mul_diagonal, sum_smul_atom, diagonal_injective.eq_iff]
  funext j
  obtain ⟨j1, j2⟩ := j
  fin_cases j1 <;> fin_cases j2 <;>
    simp [e4, e2, atomDiag, occ, e00, e01, e10, e11]

end KreinEntanglement

namespace KreinEntanglement

open Matrix

/-! ## Theorem 4.3: the criterion is exact in the classical sector -/

/-- **Theorem 4.3** (printed `thm:criterion`): for a diagonal `D`-picture `d` with
`Tr(η D) = d₊₊ - d₊₋ - d₋₊ + d₋₋ = 1`, the state `ρ = η D` is `η`-separable iff
`d₊₋ ≥ d₋₋`, `d₋₊ ≥ d₋₋`, and both are strict when `d₋₋ > 0`. -/
theorem diag_criterion (d : Fin 2 × Fin 2 → ℝ)
    (hd : (diagonal d).PosSemidef)
    (htr : d (0, 0) - d (0, 1) - d (1, 0) + d (1, 1) = 1) :
    EtaSeparable (eta4 * diagonal d) ↔
      (d (1, 1) ≤ d (0, 1) ∧ d (1, 1) ≤ d (1, 0) ∧
        (0 < d (1, 1) → d (1, 1) < d (0, 1) ∧ d (1, 1) < d (1, 0))) :=
  ⟨criterion_necessity, fun h => criterion_sufficiency hd htr h.1 h.2.1 h.2.2⟩

/-! ## Theorem 4.4: `diag(3,2,1,1)` is `η`-entangled -/

/-- The diagonal function of `D = diag(3,2,1,1)`. -/
def dExample : Fin 2 × Fin 2 → ℝ :=
  fun j => if j = ((0, 0) : Fin 2 × Fin 2) then 3
    else if j = ((0, 1) : Fin 2 × Fin 2) then 2
    else if j = ((1, 0) : Fin 2 × Fin 2) then 1 else 1

theorem dExample_pp : dExample ((0, 0) : Fin 2 × Fin 2) = 3 := by simp [dExample]
theorem dExample_pm : dExample ((0, 1) : Fin 2 × Fin 2) = 2 := by simp [dExample]
theorem dExample_mp : dExample ((1, 0) : Fin 2 × Fin 2) = 1 := by simp [dExample]
theorem dExample_mm : dExample ((1, 1) : Fin 2 × Fin 2) = 1 := by simp [dExample]

theorem dExample_posSemidef : (diagonal dExample).PosSemidef := by
  rw [Matrix.posSemidef_diagonal_iff]
  intro j
  obtain ⟨j1, j2⟩ := j
  fin_cases j1 <;> fin_cases j2 <;> simp [dExample]

theorem dExample_trace :
    dExample (0, 0) - dExample (0, 1) - dExample (1, 0) + dExample (1, 1) = 1 := by
  rw [dExample_pp, dExample_pm, dExample_mp, dExample_mm]
  norm_num

theorem dExample_separable_iff :
    EtaSeparable (eta4 * diagonal dExample) ↔
      (dExample (1, 1) ≤ dExample (0, 1) ∧ dExample (1, 1) ≤ dExample (1, 0) ∧
        (0 < dExample (1, 1) → dExample (1, 1) < dExample (0, 1) ∧
          dExample (1, 1) < dExample (1, 0))) :=
  diag_criterion dExample dExample_posSemidef dExample_trace

/-- **Theorem 4.4**: `diag(3,2,1,1)` is `η`-entangled.  The failure is the equality
`d₋₊ = d₋₋ = 1`: the hypotenuse of the criterion is attained, which Theorem 4.3 forbids
whenever `d₋₋ > 0`. -/
theorem diagentangled : ¬ EtaSeparable (eta4 * diagonal dExample) := by
  intro h
  have hc := dExample_separable_iff.mp h
  obtain ⟨h1, h2, h3⟩ := hc
  have hstrict := h3 (by rw [dExample_mm]; norm_num)
  rw [dExample_mm, dExample_mp] at hstrict
  exact lt_irrefl (1 : ℝ) hstrict.2

/-! ## Theorem 4.5: the explicit `ε`-family is `η`-separable -/

/-- The diagonal function of `D_ε = diag(3+2ε, 2+ε, 1+ε, 1)`. -/
def dEps (ε : ℝ) : Fin 2 × Fin 2 → ℝ :=
  fun j => if j = ((0, 0) : Fin 2 × Fin 2) then 3 + 2 * ε
    else if j = ((0, 1) : Fin 2 × Fin 2) then 2 + ε
    else if j = ((1, 0) : Fin 2 × Fin 2) then 1 + ε else 1

theorem dEps_pp (ε : ℝ) : dEps ε ((0, 0) : Fin 2 × Fin 2) = 3 + 2 * ε := by simp [dEps]
theorem dEps_pm (ε : ℝ) : dEps ε ((0, 1) : Fin 2 × Fin 2) = 2 + ε := by simp [dEps]
theorem dEps_mp (ε : ℝ) : dEps ε ((1, 0) : Fin 2 × Fin 2) = 1 + ε := by simp [dEps]
theorem dEps_mm (ε : ℝ) : dEps ε ((1, 1) : Fin 2 × Fin 2) = 1 := by simp [dEps]

theorem dEps_posSemidef {ε : ℝ} (hε : 0 ≤ ε) : (diagonal (dEps ε)).PosSemidef := by
  rw [Matrix.posSemidef_diagonal_iff]
  intro j
  obtain ⟨j1, j2⟩ := j
  fin_cases j1 <;> fin_cases j2 <;> simp [dEps] <;> linarith

theorem dEps_trace (ε : ℝ) :
    dEps ε (0, 0) - dEps ε (0, 1) - dEps ε (1, 0) + dEps ε (1, 1) = 1 := by
  rw [dEps_pp, dEps_pm, dEps_mp, dEps_mm]
  ring

/-- **Theorem 4.5**, in the form `ε(1+ε) ≤ 1`: `D_ε = diag(3+2ε, 2+ε, 1+ε, 1)` is
`η`-separable.  The decomposition produced is the paper's two-atom one, the weights and
occupations being the `k ≥ 1` branch of the sufficiency construction. -/
theorem separable_dEps {ε : ℝ} (hε : 0 < ε) :
    EtaSeparable (eta4 * diagonal (dEps ε)) := by
  rw [diag_criterion (dEps ε) (dEps_posSemidef hε.le) (dEps_trace ε)]
  refine ⟨by rw [dEps_pm, dEps_mm]; linarith, by rw [dEps_mp, dEps_mm]; linarith, ?_⟩
  intro _
  constructor
  · rw [dEps_pm, dEps_mm]; linarith
  · rw [dEps_mp, dEps_mm]; linarith

/-- `ε ≤ (√5 − 1)/2` with `ε > 0` implies `ε(1+ε) ≤ 1`: the bound in Theorem 4.5 is exactly
`p = ε(1+ε) ≤ 1`. -/
theorem p_le_one_of_golden {ε : ℝ} (hε : 0 < ε) (h : ε ≤ (Real.sqrt 5 - 1) / 2) :
    ε * (1 + ε) ≤ 1 := by
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := by
    rw [← sq]; exact Real.sq_sqrt (by norm_num)
  have h1 : 2 * ε + 1 ≤ Real.sqrt 5 := by linarith
  have h2 : 0 ≤ 2 * ε + 1 := by linarith
  have h3 : (2 * ε + 1) * (2 * ε + 1) ≤ Real.sqrt 5 * Real.sqrt 5 :=
    mul_self_le_mul_self h2 h1
  nlinarith

/-- **Theorem 4.5** in the paper's range `0 < ε ≤ (√5−1)/2`. -/
theorem separable_dEps_golden {ε : ℝ} (hε : 0 < ε) (_h : ε ≤ (Real.sqrt 5 - 1) / 2) :
    EtaSeparable (eta4 * diagonal (dEps ε)) :=
  separable_dEps hε

/-- The two statements of Theorems 4.4 and 4.5 together: the family `ρ_ε` is `η`-separable for
every `ε` in `(0, (√5−1)/2]`, while its `ε = 0` member `diag(3,2,1,1)` is `η`-entangled.
This is the algebraic content of the failure of closedness (Corollary 4.6). -/
theorem separable_family_entangled_limit :
    ¬ EtaSeparable (eta4 * diagonal (dEps 0)) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ (Real.sqrt 5 - 1) / 2 →
        EtaSeparable (eta4 * diagonal (dEps ε)) := by
  have h0 : dEps 0 = dExample := by
    funext j
    obtain ⟨j1, j2⟩ := j
    fin_cases j1 <;> fin_cases j2 <;> simp [dEps, dExample]
  refine ⟨?_, fun ε hε h => separable_dEps_golden hε h⟩
  rw [h0]
  exact diagentangled

end KreinEntanglement

namespace KreinEntanglement

open Matrix

/-! ## Remark 2.5: the operator inequality fails on the product -/

/-- The `D`-picture `|e₋e₋⟩⟨e₋e₋|` of the ghost product state on `Fin 2 × Fin 2`. -/
def ghostProduct : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  diagonal (fun j => if j = ((1, 1) : Fin 2 × Fin 2) then 1 else 0)

/-- It is literally the product of the two ghost one-mode `D`-pictures `diag(0,1)`. -/
theorem ghostProduct_eq_kron :
    ghostProduct = kron (diagonal ![0, 1]) (diagonal ![0, 1]) := by
  rw [ghostProduct, kron_diagonal]
  congr 1
  funext j
  obtain ⟨j1, j2⟩ := j
  fin_cases j1 <;> fin_cases j2 <;> simp

theorem ghostProduct_posSemidef : ghostProduct.PosSemidef := by
  rw [ghostProduct, Matrix.posSemidef_diagonal_iff]
  intro j
  by_cases h : j = ((1, 1) : Fin 2 × Fin 2) <;> simp [h]

theorem trace_diagonal4 (u : Fin 2 × Fin 2 → ℝ) : Matrix.trace (diagonal u) = ∑ j, u j := by
  simp [Matrix.trace, Matrix.diagonal]

theorem ghostProduct_trace : Matrix.trace (eta4 * ghostProduct) = 1 := by
  rw [ghostProduct, eta4_mul_diagonal, trace_diagonal4]
  rw [Finset.sum_eq_single ((1, 1) : Fin 2 × Fin 2)]
  · simp [e4, e2]
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem ghostProduct_entry :
    ghostProduct ((0, 0) : Fin 2 × Fin 2) ((0, 0) : Fin 2 × Fin 2) = 0 := by
  simp [ghostProduct, Matrix.diagonal]

/-- **Remark 2.5**: the operator inequality `D ≥ η` of a `(1,1)` Krein state fails on the
product of two `(1,1)` factors.  `D = |e₋e₋⟩⟨e₋e₋|` is positive semidefinite with
`Tr(η D) = 1` — a Krein state — yet its `++`-entry is `0`, not `≥ 1`.  The Krein trace is
`1` because `(−1)·(−1) = +1` on the ghost-ghost direction, so positivity of `D` and the
normalisation do not force a large `++`-entry on the product. -/
theorem margin_fails_on_product :
    ghostProduct.PosSemidef ∧ Matrix.trace (eta4 * ghostProduct) = 1 ∧
      ghostProduct ((0, 0) : Fin 2 × Fin 2) ((0, 0) : Fin 2 × Fin 2) = 0 ∧
      ¬ (1 ≤ ghostProduct ((0, 0) : Fin 2 × Fin 2) ((0, 0) : Fin 2 × Fin 2)) := by
  refine ⟨ghostProduct_posSemidef, ghostProduct_trace, ghostProduct_entry, ?_⟩
  rw [ghostProduct_entry]
  norm_num

end KreinEntanglement

/-! ## Axiom audits -/

#print axioms KreinEntanglement.eta2_eq_diagonal
#print axioms KreinEntanglement.kron_mul_kron
#print axioms KreinEntanglement.kron_diagonal
#print axioms KreinEntanglement.eta4_eq_diagonal
#print axioms KreinEntanglement.eta4_mul_diagonal
#print axioms KreinEntanglement.eta2_mul_DA
#print axioms KreinEntanglement.atom_eq_diagonal
#print axioms KreinEntanglement.atom_pp
#print axioms KreinEntanglement.atom_pm
#print axioms KreinEntanglement.atom_mp
#print axioms KreinEntanglement.atom_mm
#print axioms KreinEntanglement.atom_diagonal
#print axioms KreinEntanglement.smul_diagonal
#print axioms KreinEntanglement.sum_diagonal
#print axioms KreinEntanglement.sum_smul_atom
#print axioms KreinEntanglement.sum_pp
#print axioms KreinEntanglement.sum_pm
#print axioms KreinEntanglement.sum_mp
#print axioms KreinEntanglement.sum_mm
#print axioms KreinEntanglement.trace_eta2_mul
#print axioms KreinEntanglement.kreinState_00
#print axioms KreinEntanglement.sum_smul_apply
#print axioms KreinEntanglement.criterion_necessity
#print axioms KreinEntanglement.vec3_nonneg
#print axioms KreinEntanglement.exists_moment_data
#print axioms KreinEntanglement.DA_posSemidef
#print axioms KreinEntanglement.DA_trace
#print axioms KreinEntanglement.DA_isKreinState
#print axioms KreinEntanglement.atomDiag_pp
#print axioms KreinEntanglement.atomDiag_pm
#print axioms KreinEntanglement.atomDiag_mp
#print axioms KreinEntanglement.atomDiag_mm
#print axioms KreinEntanglement.criterion_sufficiency
#print axioms KreinEntanglement.diag_criterion
#print axioms KreinEntanglement.dExample_pp
#print axioms KreinEntanglement.dExample_posSemidef
#print axioms KreinEntanglement.dExample_trace
#print axioms KreinEntanglement.dExample_separable_iff
#print axioms KreinEntanglement.diagentangled
#print axioms KreinEntanglement.dEps_pp
#print axioms KreinEntanglement.dEps_posSemidef
#print axioms KreinEntanglement.dEps_trace
#print axioms KreinEntanglement.separable_dEps
#print axioms KreinEntanglement.p_le_one_of_golden
#print axioms KreinEntanglement.separable_dEps_golden
#print axioms KreinEntanglement.separable_family_entangled_limit
#print axioms KreinEntanglement.ghostProduct_eq_kron
#print axioms KreinEntanglement.ghostProduct_posSemidef
#print axioms KreinEntanglement.trace_diagonal4
#print axioms KreinEntanglement.ghostProduct_trace
#print axioms KreinEntanglement.ghostProduct_entry
#print axioms KreinEntanglement.margin_fails_on_product

namespace KreinEntanglement

open scoped ComplexOrder

/-! ## A correction to the papers' scope note: the margin over `ℂ`

The papers state that "this version of Mathlib gives `ℂ` no `PartialOrder` instance, so
`Matrix.PosSemidef` cannot be stated over `ℂ` at all".  That is not true of the Mathlib in
this environment: `Complex.partialOrder` exists (`Mathlib/Analysis/Complex/Order.lean`) and,
under `open scoped ComplexOrder`, `ℂ` is a `StarOrderedRing`, so `Matrix.PosSemidef` states
and behaves over `ℂ` exactly as over `ℝ` (`xᴴ M x ≥ 0` means "a nonnegative real").  The two
lemmas below are paper E's Lemma 2.2 in its complex form; they are the reason the
real-sector restriction in the companion files is a choice of the witnesses, not a
limitation of the library. -/

/-- `η = diag(1,-1)` over `ℂ`. -/
def eta2C : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- `Tr(η D) = D₊₊ - D₋₋` over `ℂ`. -/
theorem trace_eta2C_mul (D : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (eta2C * D) = D 0 0 - D 1 1 := by
  have h0 : (eta2C * D) 0 0 = D 0 0 := by
    simp [eta2C, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : (eta2C * D) 1 1 = -D 1 1 := by
    simp [eta2C, Matrix.mul_apply, Fin.sum_univ_two]
  rw [Matrix.trace_fin_two, h0, h1]
  ring

/-- **Lemma 2.2 over `ℂ`**: every Krein state on a complex `(1,1)` factor satisfies
`D₊₊ ≥ 1`.  This is the statement the papers confine to the real sector. -/
theorem krein_margin_entry_complex (D : Matrix (Fin 2) (Fin 2) ℂ) (hD : D.PosSemidef)
    (htr : Matrix.trace (eta2C * D) = 1) : (1 : ℂ) ≤ D 0 0 := by
  have h11 : 0 ≤ D 1 1 := hD.diag_nonneg
  have htr' : D 0 0 - D 1 1 = 1 := by rw [← trace_eta2C_mul]; exact htr
  have hre : (D 0 0).re - (D 1 1).re = 1 := by
    have := congrArg Complex.re htr'
    simpa using this
  have h11re : 0 ≤ (D 1 1).re := (Complex.nonneg_iff.mp h11).1
  have h00im : (D 0 0).im = 0 := by
    have h := hD.isHermitian.apply (0 : Fin 2) (0 : Fin 2)
    have h' := congrArg Complex.im h
    simp at h'
    linarith
  rw [Complex.le_def]
  constructor
  · show (1 : ℂ).re ≤ (D 0 0).re
    simp only [Complex.one_re]
    linarith
  · show (1 : ℂ).im = (D 0 0).im
    simp [h00im]

end KreinEntanglement

#print axioms KreinEntanglement.trace_eta2C_mul
#print axioms KreinEntanglement.krein_margin_entry_complex

namespace KreinEntanglement

/-- **Lemma 2.1** (`lem:kronecker`) in the `2 ⊗ 2` sector: the `ρ`-picture product of two
one-factor `D`-pictures is `η` applied to the `D`-picture product,
`(η A) ⊗ (η B) = (η ⊗ η) (A ⊗ B)`.  Hence a convex combination of products in `ρ`-language
is `η` applied to the corresponding convex combination of `D`-picture products. -/
theorem lem21_kron (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    kron (eta2 * A) (eta2 * B) = eta4 * kron A B := by
  rw [eta4, kron_mul_kron]

end KreinEntanglement

#print axioms KreinEntanglement.lem21_kron
