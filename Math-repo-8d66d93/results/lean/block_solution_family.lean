import Mathlib

/-!
# The block solution family (paper P, Proposition 11.1)

Paper P's Proposition 11.1 describes the Hermitian matrices `η` that are self-adjoint with
respect to the indefinite form of the tachyonic `2 × 2` block.  The block is written there as a
*real* matrix `T` and the condition is `η T = -Tᵀ η` (self-adjointness of `η` for the Krein
form `T`); here we take the paper's own complex form `H = i T`, so that the condition reads
`η * H = Hᴴ * η`, and we prove:

* `admiss_iff` : for a Hermitian `η`, `η * H = Hᴴ * η` holds **iff** `η` is a real linear
  combination `r • diag(a, 1) + β • !![0, I; -I, 0]` of the two generators.
  (`admiss_iff'` states the same with the matrix literals written out verbatim.)
* `det_of_admissible` : on that family, `det η = a r² - β²`.
* `det_neg` : if `a < 0` and `η ≠ 0`, then `det η` is a *negative real* (in particular
  `η` is invertible).  This is the consequence the paper uses.
* `admiss_iff_transpose` : the bridge to the paper's real form: `η * H = Hᴴ * η` iff
  `η * T = -Tᵀ * η`, where `H = I • T` and `T = !![0, 1; -a, 0]` is real.
* `etaOf_inj` : the parametrisation is injective, so the solution set is exactly a real
  two-dimensional subspace — the paper's "solution family".

Formalisation notes.

* No `Matrix.PosSemidef` is stated here: the matrices are complex and what is proved is a
  signature statement.  (`ℂ` does carry a `PartialOrder` under `open scoped ComplexOrder`, so
  it *could* be stated over `ℂ`; this file does not need it.)  The only order-theoretic
  statement is `det_neg`, which is stated as `∃ t : ℝ, t < 0 ∧ det η = ↑t`.
* The work is entrywise: `η` is destructured with `Matrix.IsHermitian.apply` into
  `η 0 0`, `η 0 1`, `η 1 0 = conj (η 0 1)`, `η 1 1` with real diagonals; the two matrix
  equations reduce to `η 0 0 = a · η 1 1` and `η 1 0 = -η 0 1`, and the latter says exactly
  that `η 0 1` is purely imaginary.
* The `#print axioms` output for every theorem below is exactly
  `[propext, Classical.choice, Quot.sound]`.
-/

open Matrix

namespace BlockSolution

/-! ### The block and the two generators -/

/-- The paper's tachyonic block in the form `H = i T`. -/
noncomputable def H (a : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, Complex.I; -(Complex.I * (a : ℂ)), 0]

/-- The paper's real block `T`, with `H = i T`. -/
def T (a : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -(a : ℂ), 0]

/-- The `r`-generator: `diag(a, 1)`. -/
def diagA (a : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ), 0; 0, 1]

/-- The `β`-generator: `!![0, I; -I, 0]`. -/
def J : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; -Complex.I, 0]

/-- The solution family in explicit entry form, `r • diag(a,1) + β • !![0,I;-I,0]`. -/
def etaOf (a r β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((r * a : ℝ) : ℂ), (β : ℂ) * Complex.I; -((β : ℂ) * Complex.I), ((r : ℝ) : ℂ)]

@[simp] lemma etaOf_apply_00 (a r β : ℝ) : etaOf a r β 0 0 = ((r * a : ℝ) : ℂ) := rfl
@[simp] lemma etaOf_apply_01 (a r β : ℝ) : etaOf a r β 0 1 = (β : ℂ) * Complex.I := rfl
@[simp] lemma etaOf_apply_10 (a r β : ℝ) : etaOf a r β 1 0 = -((β : ℂ) * Complex.I) := rfl
@[simp] lemma etaOf_apply_11 (a r β : ℝ) : etaOf a r β 1 1 = ((r : ℝ) : ℂ) := rfl

/-- The `r • diag(a,1) + β • J` is the explicit matrix `etaOf a r β`. -/
lemma smul_eq_explicit (a r β : ℝ) : r • diagA a + β • J = etaOf a r β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagA, J, etaOf, Matrix.add_apply, Complex.real_smul]

/-! ### The conjugate transpose of the block -/

lemma H_conjTranspose (a : ℝ) : (H a)ᴴ = !![0, Complex.I * (a : ℂ); -Complex.I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H, Matrix.conjTranspose_apply, Complex.conj_I]

/-! ### The solution family: generators are Hermitian and admissible -/

lemma etaOf_isHermitian (a r β : ℝ) : (etaOf a r β).IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [etaOf, Complex.conj_I]

lemma etaOf_mul_H (a r β : ℝ) : etaOf a r β * H a = (H a)ᴴ * etaOf a r β := by
  rw [H_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [etaOf, H, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **The `⇐` half of Proposition 11.1.**  Every real linear combination of the two
generators is admissible. -/
theorem smul_add_admissible (a r β : ℝ) :
    (r • diagA a + β • J) * H a = (H a)ᴴ * (r • diagA a + β • J) := by
  rw [smul_eq_explicit]
  exact etaOf_mul_H a r β

/-- **The `⇐` half of Proposition 11.1.**  Every real linear combination of the two
generators is Hermitian. -/
theorem smul_add_isHermitian (a r β : ℝ) : (r • diagA a + β • J).IsHermitian := by
  rw [smul_eq_explicit]
  exact etaOf_isHermitian a r β

/-! ### The determinant on the family -/

lemma det_etaOf (a r β : ℝ) : (etaOf a r β).det = ((r ^ 2 * a - β ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [etaOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val']
  have h1 : ((β : ℂ) * Complex.I) * (-((β : ℂ) * Complex.I))
      = -(((β : ℂ) * (β : ℂ)) * (Complex.I * Complex.I)) := by ring
  rw [h1, Complex.I_mul_I]
  push_cast
  ring

/-- **The determinant formula of Proposition 11.1**: on the family,
`det η = a r² - β²`. -/
theorem det_smul_add (a r β : ℝ) :
    (r • diagA a + β • J).det = ((a * r ^ 2 - β ^ 2 : ℝ) : ℂ) := by
  rw [smul_eq_explicit, det_etaOf]
  push_cast
  ring

/-! ### Proposition 11.1: the solution family is exactly this two-parameter family -/

/-- **Paper P, Proposition 11.1.**  A Hermitian `2 × 2` complex matrix `η` is self-adjoint for
the block, `η * H = Hᴴ * η`, exactly when it is a real linear combination of `diag(a,1)` and
`!![0, I; -I, 0]`. -/
theorem admiss_iff (a : ℝ) (η : Matrix (Fin 2) (Fin 2) ℂ) (hη : η.IsHermitian) :
    η * H a = (H a)ᴴ * η ↔ ∃ r β : ℝ, η = r • diagA a + β • J := by
  constructor
  · intro h
    -- the `(0,1)` entry:  `η 0 0 * I = (I * a) * η 1 1`, hence `η 0 0 = a * η 1 1`
    have h01 : η 0 0 * Complex.I = (Complex.I * (a : ℂ)) * η 1 1 := by
      have hh := h
      rw [H_conjTranspose a] at hh
      have hloc : (η * H a) 0 1 =
          ((!![0, Complex.I * (a : ℂ); -Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ) * η) 0 1 :=
        congrArg (fun M => M 0 1) hh
      simpa [Matrix.mul_apply, Fin.sum_univ_two, H] using hloc
    have h00raw : η 0 0 = (a : ℂ) * η 1 1 := by
      have h' : η 0 0 * Complex.I = ((a : ℂ) * η 1 1) * Complex.I := by
        rw [h01]; ring
      exact mul_right_cancel₀ Complex.I_ne_zero h'
    -- the `(1,1)` entry:  `η 1 0 * I = (-I) * η 0 1`, hence `η 1 0 = -η 0 1`
    have h11 : η 1 0 * Complex.I = (-Complex.I) * η 0 1 := by
      have hh := h
      rw [H_conjTranspose a] at hh
      have hloc : (η * H a) 1 1 =
          ((!![0, Complex.I * (a : ℂ); -Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ) * η) 1 1 :=
        congrArg (fun M => M 1 1) hh
      simpa [Matrix.mul_apply, Fin.sum_univ_two, H] using hloc
    have h10raw : η 1 0 = -η 0 1 := by
      have h' : η 1 0 * Complex.I = (-η 0 1) * Complex.I := by
        rw [h11]; ring
      exact mul_right_cancel₀ Complex.I_ne_zero h'
    -- Hermitian input: the diagonal is real and `η 1 0 = conj (η 0 1)`
    have hconj11 : (starRingEnd ℂ) (η 1 1) = η 1 1 := hη.apply 1 1
    have hconj10 : (starRingEnd ℂ) (η 1 0) = η 0 1 := hη.apply 0 1
    have him11 : (η 1 1).im = 0 := by
      have h' := congrArg Complex.im hconj11
      simp only [Complex.conj_im] at h'
      linarith
    have hs : η 1 1 = (((η 1 1).re : ℝ) : ℂ) := by
      rw [← Complex.re_add_im (η 1 1), him11]
      simp
    have hqneg : (starRingEnd ℂ) (η 0 1) = -(η 0 1) := by
      have h1 : (starRingEnd ℂ) (-(η 0 1)) = η 0 1 := by
        rw [← h10raw]; exact hconj10
      rw [map_neg] at h1
      have h2 := congrArg Neg.neg h1
      simpa using h2
    have hre01 : (η 0 1).re = 0 := by
      have h' := congrArg Complex.re hqneg
      simp only [Complex.conj_re, Complex.neg_re] at h'
      linarith
    have hq : η 0 1 = (((η 0 1).im : ℝ) : ℂ) * Complex.I := by
      rw [← Complex.re_add_im (η 0 1), hre01]
      simp
    -- assemble
    have h00 : η 0 0 = etaOf a (η 1 1).re (η 0 1).im 0 0 := by
      rw [h00raw]
      conv_lhs => rw [hs]
      rw [etaOf_apply_00]
      push_cast
      ring
    have h10 : η 1 0 = etaOf a (η 1 1).re (η 0 1).im 1 0 := by
      rw [h10raw]
      conv_lhs => rw [hq]
      rw [etaOf_apply_10]
    refine ⟨(η 1 1).re, (η 0 1).im, ?_⟩
    rw [smul_eq_explicit]
    ext i j
    fin_cases i <;> fin_cases j
    · exact h00
    · exact hq
    · exact h10
    · exact hs
  · rintro ⟨r, β, rfl⟩
    exact smul_add_admissible a r β

/-- Proposition 11.1 with the matrix literals written out verbatim. -/
theorem admiss_iff' (a : ℝ) (η : Matrix (Fin 2) (Fin 2) ℂ) (hη : η.IsHermitian) :
    η * !![0, Complex.I; -(Complex.I * (a : ℂ)), 0]
        = (!![0, Complex.I; -(Complex.I * (a : ℂ)), 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * η ↔
      ∃ r β : ℝ,
        η = r • !![(a : ℂ), 0; 0, 1] + β • !![0, Complex.I; -Complex.I, 0] := by
  simpa [H, diagA, J] using admiss_iff a η hη

/-- **Proposition 11.1, determinant form.**  An admissible Hermitian `η` lies in the family and
its determinant is `a r² - β²`. -/
theorem det_of_admissible (a : ℝ) {η : Matrix (Fin 2) (Fin 2) ℂ} (hη : η.IsHermitian)
    (hadm : η * H a = (H a)ᴴ * η) :
    ∃ r β : ℝ, η = r • diagA a + β • J ∧ η.det = ((a * r ^ 2 - β ^ 2 : ℝ) : ℂ) := by
  obtain ⟨r, β, hrfl⟩ := (admiss_iff a η hη).mp hadm
  exact ⟨r, β, hrfl, by rw [hrfl, det_smul_add]⟩

/-- **The consequence used by the paper.**  For `a < 0`, every nonzero admissible Hermitian `η`
has a *strictly negative real* determinant. -/
theorem det_neg {a : ℝ} (ha : a < 0) {η : Matrix (Fin 2) (Fin 2) ℂ} (hη : η.IsHermitian)
    (hadm : η * H a = (H a)ᴴ * η) (hne : η ≠ 0) :
    ∃ t : ℝ, t < 0 ∧ η.det = (t : ℂ) := by
  obtain ⟨r, β, rfl⟩ := (admiss_iff a η hη).mp hadm
  have hne' : r ≠ 0 ∨ β ≠ 0 := by
    by_contra hc
    simp only [not_or, not_ne_iff] at hc
    apply hne
    rw [smul_eq_explicit, hc.1, hc.2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [etaOf]
  refine ⟨a * r ^ 2 - β ^ 2, ?_, ?_⟩
  · rcases eq_or_ne r 0 with hr | hr
    · subst hr
      have hb : β ≠ 0 := by
        rcases hne' with h | h
        · exact absurd rfl h
        · exact h
      nlinarith [sq_pos_of_ne_zero hb]
    · nlinarith [mul_pos (neg_pos.mpr ha) (sq_pos_of_ne_zero hr), sq_nonneg β]
  · rw [smul_eq_explicit, det_etaOf]
    push_cast
    ring

/-- Hence a nonzero admissible Hermitian `η` for `a < 0` is invertible. -/
theorem det_ne_zero {a : ℝ} (ha : a < 0) {η : Matrix (Fin 2) (Fin 2) ℂ} (hη : η.IsHermitian)
    (hadm : η * H a = (H a)ᴴ * η) (hne : η ≠ 0) : η.det ≠ 0 := by
  obtain ⟨t, ht, hdet⟩ := det_neg ha hη hadm hne
  rw [hdet]
  exact_mod_cast ne_of_lt ht

/-! ### Which `a` make `diag(1,-1)` self-adjoint

`diag(1,-1)` is an indefinite form of negative index `1`, but it is self-adjoint for the block
only when `a = -1`.  For general `a < 0` the index-`1` element of the family is `diag(a,1)`
(`diagA a`), whose negative direction is the first coordinate because `a < 0`. -/

/-- `!![1, 0; 0, -1]` is admissible for the block `H a` **exactly when `a = -1`**. -/
theorem diag_one_neg_one_admissible_iff (a : ℝ) :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) * H a =
        (H a)ᴴ * !![1, 0; 0, -1] ↔ a = -1 := by
  have hη : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := by
    rw [Matrix.IsHermitian.ext_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  constructor
  · intro h
    obtain ⟨r, β, hrfl⟩ := (admiss_iff a _ hη).mp h
    rw [smul_eq_explicit] at hrfl
    have h11 : ((-1 : ℝ) : ℂ) = ((r : ℝ) : ℂ) := by
      simpa [etaOf] using congrFun (congrFun hrfl 1) 1
    have hr : r = -1 := by exact_mod_cast h11.symm
    have h00 : ((1 : ℝ) : ℂ) = ((r * a : ℝ) : ℂ) := by
      simpa [etaOf] using congrFun (congrFun hrfl 0) 0
    have h1 : (1 : ℝ) = r * a := by exact_mod_cast h00
    rw [hr] at h1
    linarith
  · intro ha
    subst ha
    have hE : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) =
        (-1 : ℝ) • diagA (-1) + (0 : ℝ) • J := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [diagA, J, Matrix.add_apply]
    rw [hE]
    exact smul_add_admissible (-1) (-1) 0

/-! ### The bridge to the paper's real block `T` -/

lemma H_eq_I_smul_T (a : ℝ) : H a = Complex.I • T a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H, T, Matrix.smul_apply]

lemma T_conjTranspose (a : ℝ) : (T a)ᴴ = (T a)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [T, Matrix.conjTranspose_apply, Matrix.transpose_apply]

lemma H_conjTranspose' (a : ℝ) : (H a)ᴴ = -Complex.I • (T a)ᵀ := by
  rw [H_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [T, Matrix.transpose_apply, Matrix.smul_apply]

/-- **The admissibility condition in the paper's real form.**  With `H = i T` and `T` real,
`η * H = Hᴴ * η` is the same condition as `η * T = -Tᵀ * η`. -/
theorem admiss_iff_transpose (a : ℝ) (η : Matrix (Fin 2) (Fin 2) ℂ) :
    η * H a = (H a)ᴴ * η ↔ η * T a = -((T a)ᵀ) * η := by
  rw [H_conjTranspose' a, H_eq_I_smul_T a, Matrix.mul_smul, smul_mul, neg_smul]
  constructor
  · intro h
    have h' := congrArg (fun M => (Complex.I)⁻¹ • M) h
    simpa [smul_smul, inv_mul_cancel₀ Complex.I_ne_zero] using h'
  · intro h
    rw [h, neg_mul, smul_neg]

/-- Proposition 11.1 in the paper's real form. -/
theorem admiss_iff_transpose' (a : ℝ) (η : Matrix (Fin 2) (Fin 2) ℂ) (hη : η.IsHermitian) :
    η * T a = -((T a)ᵀ) * η ↔ ∃ r β : ℝ, η = r • diagA a + β • J := by
  rw [← admiss_iff_transpose a η]
  exact admiss_iff a η hη

/-! ### The two generators -/

lemma diagA_isHermitian (a : ℝ) : (diagA a).IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [diagA]

lemma J_isHermitian : (J : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [J, Complex.conj_I]

/-- `diag(a,1)` is admissible. -/
lemma diagA_admissible (a : ℝ) : diagA a * H a = (H a)ᴴ * diagA a := by
  have h := etaOf_mul_H a 1 0
  rwa [show etaOf a 1 0 = diagA a by rw [← smul_eq_explicit]; simp] at h

/-- `!![0, I; -I, 0]` is admissible. -/
lemma J_admissible (a : ℝ) : J * H a = (H a)ᴴ * J := by
  have h := etaOf_mul_H a 0 1
  rwa [show etaOf a 0 1 = J by rw [← smul_eq_explicit]; simp] at h

lemma det_diagA (a : ℝ) : (diagA a).det = (a : ℂ) := by
  rw [Matrix.det_fin_two]
  simp [diagA]

lemma det_J : (J : Matrix (Fin 2) (Fin 2) ℂ).det = -1 := by
  rw [Matrix.det_fin_two]
  simp [J, Complex.I_mul_I]

/-- The parametrisation is injective: two parameters give the same matrix only if they agree. -/
lemma etaOf_inj {a r r' β β' : ℝ} (h : etaOf a r β = etaOf a r' β') :
    r = r' ∧ β = β' := by
  have h11 := congrFun (congrFun h 1) 1
  have h01 := congrFun (congrFun h 0) 1
  simp only [etaOf_apply_11, Complex.ofReal_inj] at h11
  refine ⟨h11, ?_⟩
  have h' : (β : ℂ) * Complex.I = (β' : ℂ) * Complex.I := h01
  have := mul_right_cancel₀ Complex.I_ne_zero h'
  exact_mod_cast this

/-- Only `r = β = 0` gives the zero matrix, so `η ≠ 0` is exactly `(r, β) ≠ (0, 0)`. -/
theorem etaOf_eq_zero_iff (a r β : ℝ) : etaOf a r β = 0 ↔ r = 0 ∧ β = 0 := by
  constructor
  · intro h
    refine etaOf_inj (a := a) ?_
    rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [etaOf]
  · rintro ⟨rfl, rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [etaOf]

end BlockSolution

#print axioms BlockSolution.diag_one_neg_one_admissible_iff
#print axioms BlockSolution.admiss_iff
#print axioms BlockSolution.admiss_iff'
#print axioms BlockSolution.det_of_admissible
#print axioms BlockSolution.det_neg
#print axioms BlockSolution.det_ne_zero
#print axioms BlockSolution.admiss_iff_transpose
#print axioms BlockSolution.admiss_iff_transpose'
#print axioms BlockSolution.smul_add_admissible
#print axioms BlockSolution.smul_add_isHermitian
#print axioms BlockSolution.det_smul_add
#print axioms BlockSolution.etaOf_inj
#print axioms BlockSolution.etaOf_eq_zero_iff
#print axioms BlockSolution.diagA_admissible
#print axioms BlockSolution.J_admissible
