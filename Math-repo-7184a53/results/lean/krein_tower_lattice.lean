/-
  m4 — the lattice criterion and the (1,1) signature
  Paper P ("Krein structures on an indefinite-mass Kaluza-Klein tower"),
  Theorems 7.2 and 7.3, and §3 / Proposition 3.2.

  Formalisation sector: real symmetric matrices.  In this Mathlib version `ℂ` carries no
  `PartialOrder` instance, so `Matrix.PosSemidef` and `Matrix.PosDef` cannot even be
  *stated* over `ℂ`; every witness in the paper is real, so the statements below are the
  real ones.  See REPORT.md.

  Contents:
    Qmat D      = !![1, 0; 0, -D]      the form Q(n) = n₄² − D n₀² in coordinates (n₄, n₀)
    Amat a c D  = !![a, D*c; c, a]      the paper's test matrix
    Qform D n   = n₀² − D n₁²           the same form as a quadratic form on vectors
    hypMat b    = !![0, b; b, 0]        the Gram matrix of Prop. 3.2 (b = −2iκ·vol, real)

  Theorem 7.2 is proved twice: on the paper's ansatz `A = Amat a c D` (`lattice_criterion`)
  and in full, for an arbitrary `A` of `GL₂(ℤ)` (`lattice_criterion_gl2`), whose `⟹` half reads `a`, `c`
  off the first column of `A` (`lattice_criterion_general_int`).

  Every theorem is closed and audited with `#print axioms` at the end of this file.
  Axioms used: propext, Classical.choice, Quot.sound — nothing else.
-/
import Mathlib

open Matrix

/-! ### Definitions -/

/-- The form `Q(n) = n₄² − D n₀²` in the coordinates `(n₄, n₀)`. -/
def Qmat (D : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -D]

/-- The paper's test matrix `A = !![a, D c; c, a]`. -/
def Amat (a c D : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, D * c; c, a]

/-- The quadratic form `Q(n) = n₀² − D n₁²` on vectors, i.e. `Qmat D` read as a form.
This is the paper's `Q(n₄, n₀) = n₄² − D n₀²` with `n₀ = n 0`, `n₁ = n 1`. -/
def Qform (D : ℝ) (n : Fin 2 → ℝ) : ℝ := n 0 ^ 2 - D * n 1 ^ 2

/-- The Hermitian matrix `!![0, b; b, 0]` of paper P, Proposition 3.2
(real form of `[[0, −2iκ],[2iκ, 0]] · vol`). -/
def hypMat (b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, b; b, 0]

/-! ### The elementary matrix computations (paper P, Theorem 7.2) -/

/-- `Aᵀ Q A` entry by entry: the `(1,1)` entry is `a² − D c²`, the `(1,2)` entry is
`a D c − D a c = 0`, and the `(2,2)` entry is `D (D c² − a²)`. -/
theorem amat_transpose_mul_qmat (a c D : ℝ) :
    (Amat a c D)ᵀ * Qmat D * Amat a c D
      = !![a ^ 2 - D * c ^ 2, 0; 0, D * (D * c ^ 2 - a ^ 2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Amat, Qmat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;> ring

/-- `− Q = !![−1, 0; 0, D]`. -/
theorem neg_qmat (D : ℝ) : (-Qmat D : Matrix (Fin 2) (Fin 2) ℝ) = !![(-1 : ℝ), 0; 0, D] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Qmat]

/-- Reading `Qmat D` as a quadratic form: `Q(M n) = nᵀ (Mᵀ Q M) n`.  This is what makes
the matrix identity `Aᵀ Q A = − Q` the same statement as `Q ∘ A = − Q`. -/
theorem qform_mulVec (D : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (n : Fin 2 → ℝ) :
    Qform D (M *ᵥ n) = star n ⬝ᵥ (Mᵀ * Qmat D * M) *ᵥ n := by
  simp [Qform, Qmat, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two,
    Matrix.transpose_apply]
  ring

/-- **Paper P, Theorem 7.2 (algebraic half).**  The matrix `A = Amat a c D` satisfies
`Aᵀ Q A = − Q` (i.e. `Q ∘ A = − Q`) if and only if the negative Pell equation
`a² − D c² = −1` is soluble.  No integrality condition is imposed here: `a`, `c`, `D` are
real.  (The integral form, for the same shape of `A`, is `lattice_criterion_int` below.) -/
theorem lattice_criterion (a c D : ℝ) :
    (Amat a c D)ᵀ * Qmat D * Amat a c D = -Qmat D ↔ a ^ 2 - D * c ^ 2 = -1 := by
  constructor
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    rw [amat_transpose_mul_qmat, neg_qmat] at h00
    simpa using h00
  · intro h
    have h' : D * c ^ 2 - a ^ 2 = 1 := by linarith
    rw [amat_transpose_mul_qmat, neg_qmat]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h, h']

/-- The same criterion read as an identity of *quadratic forms*: `Q(A n) = − Q(n)` for all
vectors `n`, which is the paper's own wording `Q ∘ A = − Q`.  The forward direction only
needs the single test vector `n = (1,0)`, which returns `a² − D c² = −1` verbatim. -/
theorem lattice_criterion_form (a c D : ℝ) :
    (∀ n : Fin 2 → ℝ, Qform D (Amat a c D *ᵥ n) = -Qform D n) ↔ a ^ 2 - D * c ^ 2 = -1 := by
  constructor
  · intro h
    have h0 := h (![1, 0] : Fin 2 → ℝ)
    simp [Qform, Amat, Matrix.mulVec] at h0
    linarith
  · intro h n
    rw [qform_mulVec, (lattice_criterion a c D).mpr h]
    simp [Qform, Qmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- **The general `(0,0)` entry, for an arbitrary real `A`**: `(Aᵀ Q A)₀₀ = a² − D c²` where
`a = A 0 0` and `c = A 1 0` are the first column of `A`.  The ansatz version
`amat_transpose_mul_qmat` is the special case `A = Amat a c D`; this one needs no shape. -/
theorem transpose_mul_qmat_apply_zero_zero_real (A : Matrix (Fin 2) (Fin 2) ℝ) (D : ℝ) :
    (Aᵀ * Qmat D * A) 0 0 = (A 0 0) ^ 2 - D * (A 1 0) ^ 2 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Qmat]
  ring

/-- **The `⟹` half of Theorem 7.2, real form**: for an *arbitrary* `A`, `Q ∘ A = − Q` forces
the negative Pell equation, with `a`, `c` read off the first column of `A`. -/
theorem lattice_criterion_general_real (A : Matrix (Fin 2) (Fin 2) ℝ) (D : ℝ)
    (h : Aᵀ * Qmat D * A = -Qmat D) : (A 0 0) ^ 2 - D * (A 1 0) ^ 2 = -1 := by
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  rw [transpose_mul_qmat_apply_zero_zero_real, neg_qmat] at h00
  simpa using h00

/-- **Paper P, Theorem 7.3.**  `det A = a² − D c²`. -/
theorem det_lattice (a c D : ℝ) : (Amat a c D).det = a ^ 2 - D * c ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [Amat]
  ring

/-- Consequence for the group: any `A` with `Q ∘ A = − Q` has `det A = −1`, so it sits in
the `det = −1` coset of `SL₂` (integrality of `a`, `c` still not assumed). -/
theorem lattice_det_of_criterion (a c D : ℝ)
    (h : (Amat a c D)ᵀ * Qmat D * Amat a c D = -Qmat D) : (Amat a c D).det = -1 := by
  rw [det_lattice, (lattice_criterion a c D).mp h]

/-- **Paper P, Theorem 7.2, real form (existential over all of `GL₂`)**:
some invertible real `A` satisfies `Q ∘ A = − Q` if and only if `a² − D c² = −1` has a real
solution.  The `⟹` direction uses `lattice_criterion_general_real` (an arbitrary `A`, first
column); the `⟸` direction uses the ansatz `A = Amat a c D` of `lattice_criterion`. -/
theorem lattice_criterion_gl2_real (D : ℝ) :
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.det ≠ 0 ∧ Aᵀ * Qmat D * A = -Qmat D) ↔
      ∃ a c : ℝ, a ^ 2 - D * c ^ 2 = -1 := by
  constructor
  · rintro ⟨A, -, hA⟩
    exact ⟨A 0 0, A 1 0, lattice_criterion_general_real A D hA⟩
  · rintro ⟨a, c, h⟩
    exact ⟨Amat a c D, by rw [det_lattice, h]; norm_num, (lattice_criterion a c D).mpr h⟩

/-- Non-vacuity: at `D = 2` the choice `a = 1`, `c = 1` solves `a² − D c² = −1`, so the
matrix `!![1, 2; 1, 1]` really does satisfy `Q ∘ A = − Q`. -/
theorem pell_witness_two : (Amat 1 1 2)ᵀ * Qmat 2 * Amat 1 1 2 = -Qmat 2 := by
  rw [lattice_criterion]
  norm_num

/-! ### Over `ℤ`: the negative Pell solution really is an element of `GL₂(ℤ)` -/

/-- Integer version of `Qmat`. -/
def QmatZ (D : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -D]

/-- Integer version of `Amat`. -/
def AmatZ (a c D : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![a, D * c; c, a]

theorem amat_transpose_mul_qmat_int (a c D : ℤ) :
    (AmatZ a c D)ᵀ * QmatZ D * AmatZ a c D
      = !![a ^ 2 - D * c ^ 2, 0; 0, D * (D * c ^ 2 - a ^ 2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [AmatZ, QmatZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;> ring

theorem neg_qmat_int (D : ℤ) :
    (-QmatZ D : Matrix (Fin 2) (Fin 2) ℤ) = !![(-1 : ℤ), 0; 0, D] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [QmatZ]

/-- **Paper P, Theorem 7.2, integral form for the paper's shape of `A`:** for `a c D : ℤ`,
`Aᵀ Q A = − Q` iff `a² − D c² = −1`. -/
theorem lattice_criterion_int (a c D : ℤ) :
    (AmatZ a c D)ᵀ * QmatZ D * AmatZ a c D = -QmatZ D ↔ a ^ 2 - D * c ^ 2 = -1 := by
  constructor
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
    rw [amat_transpose_mul_qmat_int, neg_qmat_int] at h00
    simpa using h00
  · intro h
    have h' : D * c ^ 2 - a ^ 2 = 1 := by linarith
    have h2 : D * (D * c ^ 2 - a ^ 2) = D := by rw [h']; ring
    rw [amat_transpose_mul_qmat_int, neg_qmat_int]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h, h2]

theorem det_lattice_int (a c D : ℤ) : (AmatZ a c D).det = a ^ 2 - D * c ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [AmatZ]
  ring

/-- A negative-Pell solution gives a genuine unit of the matrix ring over `ℤ`, i.e. an
element of `GL₂(ℤ)` — indeed with `det = −1`, so in the `det = −1` coset of `SL₂(ℤ)`. -/
theorem pell_gives_gl2 (a c D : ℤ) (h : a ^ 2 - D * c ^ 2 = -1) :
    (AmatZ a c D)ᵀ * QmatZ D * AmatZ a c D = -QmatZ D ∧ IsUnit (AmatZ a c D) := by
  refine ⟨(lattice_criterion_int a c D).mpr h, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, det_lattice_int, h]
  exact isUnit_one.neg

/-- **The general `(0,0)` entry over `ℤ`, for an arbitrary `A`**:
`(Aᵀ Q A)₀₀ = a² − D c²` with `a = A 0 0`, `c = A 1 0`. -/
theorem transpose_mul_qmat_apply_zero_zero (A : Matrix (Fin 2) (Fin 2) ℤ) (D : ℤ) :
    (Aᵀ * QmatZ D * A) 0 0 = (A 0 0) ^ 2 - D * (A 1 0) ^ 2 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, QmatZ]
  ring

/-- **The `⟹` half of Theorem 7.2 over `ℤ`, for an arbitrary `A`**: `Q ∘ A = − Q` forces
`a² − D c² = −1` with `a`, `c` the first column of `A`.  No invertibility is needed. -/
theorem lattice_criterion_general_int (A : Matrix (Fin 2) (Fin 2) ℤ) (D : ℤ)
    (h : Aᵀ * QmatZ D * A = -QmatZ D) : (A 0 0) ^ 2 - D * (A 1 0) ^ 2 = -1 := by
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
  rw [transpose_mul_qmat_apply_zero_zero, neg_qmat_int] at h00
  simpa using h00

/-- **Paper P, Theorem 7.2, in full.**  There exists `A ∈ GL₂(ℤ)` — encoded as
`IsUnit A.det`, equivalent to invertibility of `A` over `ℤ` by
`Matrix.isUnit_iff_isUnit_det` — with `Q ∘ A = − Q` if and only if the negative Pell
equation `a² − D c² = −1` is soluble over `ℤ`.  No ansatz on `A` is assumed: the `⟹`
direction reads `a`, `c` off the first column of an arbitrary `A`
(`lattice_criterion_general_int`), the `⟸` direction uses `A = AmatZ a c D`
(`lattice_criterion_int`, `pell_gives_gl2`). -/
theorem lattice_criterion_gl2 (D : ℤ) :
    (∃ A : Matrix (Fin 2) (Fin 2) ℤ, IsUnit A.det ∧ Aᵀ * QmatZ D * A = -QmatZ D) ↔
      ∃ a c : ℤ, a ^ 2 - D * c ^ 2 = -1 := by
  constructor
  · rintro ⟨A, -, hA⟩
    exact ⟨A 0 0, A 1 0, lattice_criterion_general_int A D hA⟩
  · rintro ⟨a, c, h⟩
    exact ⟨AmatZ a c D, by rw [det_lattice_int, h]; exact isUnit_one.neg,
      (lattice_criterion_int a c D).mpr h⟩

/-! ### The (1,1) signature (paper P, §3, Proposition 3.2) -/

/-- The quadratic form of `!![0, b; b, 0]` at the vector `(1, 1)` is `2b`. -/
theorem qform_hypMat_ones (b : ℝ) :
    star (fun _ : Fin 2 => (1 : ℝ)) ⬝ᵥ hypMat b *ᵥ (fun _ : Fin 2 => (1 : ℝ)) = 2 * b := by
  simp [hypMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The quadratic form of `!![0, b; b, 0]` at the vector `(1, −1)` is `−2b`. -/
theorem qform_hypMat_one_neg (b : ℝ) :
    star (![1, -1] : Fin 2 → ℝ) ⬝ᵥ hypMat b *ᵥ (![1, -1] : Fin 2 → ℝ) = -2 * b := by
  simp [hypMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The quadratic form of `−M` is the negative of that of `M`. -/
theorem qform_neg (M : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    star x ⬝ᵥ (-M) *ᵥ x = -(star x ⬝ᵥ M *ᵥ x) := by
  rw [Matrix.neg_mulVec, dotProduct_neg]

/-- `!![0, b; b, 0]` is not positive semidefinite for `b ≠ 0`: `(1,1)` gives `2b` and
`(1,−1)` gives `−2b`, so a nonnegative quadratic form would force `b = 0`. -/
theorem hypMat_not_posSemidef (b : ℝ) (hb : b ≠ 0) : ¬(hypMat b).PosSemidef := by
  intro h
  have h1 := Matrix.PosSemidef.dotProduct_mulVec_nonneg h (fun _ : Fin 2 => (1 : ℝ))
  have h2 := Matrix.PosSemidef.dotProduct_mulVec_nonneg h (![1, -1] : Fin 2 → ℝ)
  rw [qform_hypMat_ones] at h1
  rw [qform_hypMat_one_neg] at h2
  have hb0 : b = 0 := by linarith
  exact hb hb0

/-- The same for `− !![0, b; b, 0]`. -/
theorem neg_hypMat_not_posSemidef (b : ℝ) (hb : b ≠ 0) : ¬(-(hypMat b)).PosSemidef := by
  intro h
  have h1 := Matrix.PosSemidef.dotProduct_mulVec_nonneg h (fun _ : Fin 2 => (1 : ℝ))
  have h2 := Matrix.PosSemidef.dotProduct_mulVec_nonneg h (![1, -1] : Fin 2 → ℝ)
  rw [qform_neg, qform_hypMat_ones] at h1
  rw [qform_neg, qform_hypMat_one_neg] at h2
  have hb0 : b = 0 := by linarith
  exact hb hb0

/-- **Paper P, Proposition 3.2.**  For `b ≠ 0` the Hermitian matrix `!![0, b; b, 0]` is
*indefinite*: neither it nor its negative is positive semidefinite.  (Over `ℂ` this matrix
is `[[0, −2iκ],[2iκ, 0]] · vol`; the real statement is the one formalised.) -/
theorem signature_one_one (b : ℝ) (hb : b ≠ 0) :
    ¬(hypMat b).PosSemidef ∧ ¬(-(hypMat b)).PosSemidef :=
  ⟨hypMat_not_posSemidef b hb, neg_hypMat_not_posSemidef b hb⟩

/-- Explicit vectors with positive and negative quadratic form: `(1,1)` gives `2b` and
`(1,−1)` gives `−2b`, so one of them is positive and the other negative. -/
theorem signature_one_one_vectors (b : ℝ) (hb : b ≠ 0) :
    (∃ v : Fin 2 → ℝ, 0 < star v ⬝ᵥ hypMat b *ᵥ v) ∧
      ∃ w : Fin 2 → ℝ, star w ⬝ᵥ hypMat b *ᵥ w < 0 := by
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · have hv : 0 < star (![1, -1] : Fin 2 → ℝ) ⬝ᵥ hypMat b *ᵥ (![1, -1] : Fin 2 → ℝ) := by
      rw [qform_hypMat_one_neg]; linarith
    have hw : star (fun _ : Fin 2 => (1 : ℝ)) ⬝ᵥ hypMat b *ᵥ (fun _ : Fin 2 => (1 : ℝ)) < 0 := by
      rw [qform_hypMat_ones]; linarith
    exact ⟨⟨![1, -1], hv⟩, (fun _ : Fin 2 => (1 : ℝ)), hw⟩
  · have hv : 0 < star (fun _ : Fin 2 => (1 : ℝ)) ⬝ᵥ hypMat b *ᵥ (fun _ : Fin 2 => (1 : ℝ)) := by
      rw [qform_hypMat_ones]; linarith
    have hw : star (![1, -1] : Fin 2 → ℝ) ⬝ᵥ hypMat b *ᵥ (![1, -1] : Fin 2 → ℝ) < 0 := by
      rw [qform_hypMat_one_neg]; linarith
    exact ⟨⟨(fun _ : Fin 2 => (1 : ℝ)), hv⟩, ![1, -1], hw⟩

/-! ### Explicit eigen-data: the signature really is (1,1) -/

/-- `!![0, b; b, 0]` acts on `(1,1)` by the eigenvalue `b`. -/
theorem hypMat_eigen_ones (b : ℝ) :
    hypMat b *ᵥ (![1, 1] : Fin 2 → ℝ) = b • (![1, 1] : Fin 2 → ℝ) := by
  funext i
  fin_cases i <;> simp [hypMat, Matrix.mulVec]

/-- `!![0, b; b, 0]` acts on `(1,−1)` by the eigenvalue `−b`. -/
theorem hypMat_eigen_one_neg (b : ℝ) :
    hypMat b *ᵥ (![1, -1] : Fin 2 → ℝ) = (-b) • (![1, -1] : Fin 2 → ℝ) := by
  funext i
  fin_cases i <;> simp [hypMat, Matrix.mulVec]

/-- **Signature (1,1), eigenvalue form (paper P, Proposition 3.2).**  For `b ≠ 0` the
eigenvalues of `!![0, b; b, 0]` are `b` (on `(1,1)`) and `−b` (on `(1,−1)`), and they have
opposite signs: one positive direction, one negative direction. -/
theorem signature_one_one_eigen (b : ℝ) (hb : b ≠ 0) :
    hypMat b *ᵥ (![1, 1] : Fin 2 → ℝ) = b • (![1, 1] : Fin 2 → ℝ) ∧
      hypMat b *ᵥ (![1, -1] : Fin 2 → ℝ) = (-b) • (![1, -1] : Fin 2 → ℝ) ∧ b * (-b) < 0 :=
  ⟨hypMat_eigen_ones b, hypMat_eigen_one_neg b, by nlinarith [sq_pos_of_ne_zero hb]⟩

/-- `Qmat D` acts on the `n₄` axis by the eigenvalue `1`. -/
theorem qmat_eigen_zero (D : ℝ) :
    Qmat D *ᵥ (![1, 0] : Fin 2 → ℝ) = (![1, 0] : Fin 2 → ℝ) := by
  funext i
  fin_cases i <;> simp [Qmat, Matrix.mulVec]

/-- `Qmat D` acts on the `n₀` axis by the eigenvalue `−D`. -/
theorem qmat_eigen_one (D : ℝ) :
    Qmat D *ᵥ (![0, 1] : Fin 2 → ℝ) = (-D) • (![0, 1] : Fin 2 → ℝ) := by
  funext i
  fin_cases i <;> simp [Qmat, Matrix.mulVec]

/-- **Q has signature (1,1) for `D > 0`** (paper P, §3: the KK tower's form
`n₄² − D n₀²`), in eigenvalue form: eigenvalues `1` on `(1,0)` and `−D < 0` on `(0,1)`. -/
theorem qmat_signature_one_one (D : ℝ) (hD : 0 < D) :
    Qmat D *ᵥ (![1, 0] : Fin 2 → ℝ) = (![1, 0] : Fin 2 → ℝ) ∧
      Qmat D *ᵥ (![0, 1] : Fin 2 → ℝ) = (-D) • (![0, 1] : Fin 2 → ℝ) ∧ (0 : ℝ) < 1 ∧ -D < 0 :=
  ⟨qmat_eigen_zero D, qmat_eigen_one D, one_pos, by linarith⟩

/-- `det !![0, b; b, 0] = − b²`. -/
theorem hypMat_det (b : ℝ) : (hypMat b).det = -b ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [hypMat]
  ring

/-- **Sanity statement (paper P, §3).**  For `b ≠ 0` the determinant of `!![0, b; b, 0]`
is `−b² < 0`: the form is nondegenerate but has no positive-definite sign, so
`!![0, b; b, 0]` is not positive definite. -/
theorem no_regular_metric (b : ℝ) (hb : b ≠ 0) :
    (hypMat b).det = -b ^ 2 ∧ (hypMat b).det < 0 ∧ ¬(hypMat b).PosDef := by
  have hsq : 0 < b ^ 2 := by positivity
  refine ⟨hypMat_det b, ?_, ?_⟩
  · rw [hypMat_det b]; linarith
  · intro hpd
    have := Matrix.PosDef.det_pos hpd
    rw [hypMat_det b] at this
    linarith

/-! ### Axiom audit (verbatim output reproduced in REPORT.md) -/

#print axioms amat_transpose_mul_qmat
#print axioms qform_mulVec
#print axioms neg_qmat
#print axioms lattice_criterion
#print axioms transpose_mul_qmat_apply_zero_zero_real
#print axioms lattice_criterion_general_real
#print axioms lattice_criterion_form
#print axioms det_lattice
#print axioms lattice_det_of_criterion
#print axioms lattice_criterion_gl2_real
#print axioms pell_witness_two
#print axioms amat_transpose_mul_qmat_int
#print axioms neg_qmat_int
#print axioms lattice_criterion_int
#print axioms det_lattice_int
#print axioms pell_gives_gl2
#print axioms transpose_mul_qmat_apply_zero_zero
#print axioms lattice_criterion_general_int
#print axioms lattice_criterion_gl2
#print axioms qform_hypMat_ones
#print axioms qform_hypMat_one_neg
#print axioms qform_neg
#print axioms hypMat_not_posSemidef
#print axioms neg_hypMat_not_posSemidef
#print axioms signature_one_one
#print axioms signature_one_one_vectors
#print axioms hypMat_eigen_ones
#print axioms hypMat_eigen_one_neg
#print axioms signature_one_one_eigen
#print axioms qmat_eigen_zero
#print axioms qmat_eigen_one
#print axioms qmat_signature_one_one
#print axioms hypMat_det
#print axioms no_regular_metric
