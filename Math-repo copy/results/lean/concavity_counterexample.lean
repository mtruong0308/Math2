import Mathlib

set_option linter.unnecessarySeqFocus false

/-!
# Paper C, Remark 4.4: the entropy is *not* concave on the Krein state space

The paper claims that the entropy `S` is concave on the whole state space of a Krein factor of
signature `(1,1)`.  The corrected statement (Remark 4.4) is that it is not, and the
counterexample is the pair of `D`-pictures

`D₁ = !![2, 1; 1, 1]`,  `D₂ = !![3, 2; 2, 2]`

with `η = diag(1,-1)`.  Both are positive semidefinite and both are Krein states,
`trace (η * Dᵢ) = 1`.  The entropy of a state is defined from the eigenvalues `pᵢ` of the
*normalised* matrix `D / trace D` (ordinary trace), `S(D) = -Σᵢ pᵢ log pᵢ`.

The point of the counterexample is that `D ↦ D / trace D` is not affine, so the ordinary
von Neumann entropy of the normalised matrix need not be concave in `D`.  Concretely the file
proves

`S (D₁) = binEntropy ((3 + √5)/6)`, `S (D₂) = binEntropy ((5 + √17)/10)`,
`S ((D₁+D₂)/2) = binEntropy ((4 + √10)/8)`

(the three eigenvalue pairs of the normalised matrices `D₁/3`, `D₂/5`, `(D₁+D₂)/8` are the two
roots of `x² - x + 1/9`, `x² - x + 2/25`, `x² - x + 3/32` respectively) and then the strict
numerical inequality

`S ((D₁+D₂)/2) < (S (D₁) + S (D₂)) / 2`,

which is exactly the failure of concavity.  The numerical inequality is transcendental
(logarithms of quadratic irrationals); it is proved rigorously here by bracketing the three
larger eigenvalues by rationals of six decimal places, using monotonicity of the binary entropy,
and then bounding the logarithms at those rationals with the truncated `artanh` series
(`Real.sum_range_le_log_div`, `Real.log_div_le_sum_range_add`) plus Mathlib's nine-digit bounds
`Real.log_two_gt_d9`, `Real.log_two_lt_d9`.

Formalisation note.  Everything is stated over `ℝ`.  That is a choice of witness, not a limit
of Mathlib: `ℂ` does carry a `PartialOrder` under `open scoped ComplexOrder`, so
`Matrix.PosSemidef` can be stated over `ℂ`.  The paper's witnesses are real symmetric, so
nothing is lost.

Axioms: the file contains no unfinished proofs and no kernel-bypassing evaluation; each result
in it depends only on `propext`, `Classical.choice` and `Quot.sound` (checked by the
`#print axioms` commands at the end of the file).
-/

namespace KreinEntropy

open Matrix

noncomputable section

/-! ## 1.  The two states and their normalisations -/

/-- `η = diag(1,-1)` on a factor of signature `(1,1)`. -/
def eta : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- Paper C, Remark 4.4: the first `D`-picture of the counterexample. -/
def D1 : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 1]

/-- Paper C, Remark 4.4: the second `D`-picture of the counterexample. -/
def D2 : Matrix (Fin 2) (Fin 2) ℝ := !![3, 2; 2, 2]

/-- The midpoint `(D₁ + D₂)/2` of the two `D`-pictures. -/
def Dmid : Matrix (Fin 2) (Fin 2) ℝ := !![5 / 2, 3 / 2; 3 / 2, 3 / 2]

/-- `D₁` normalised by its ordinary trace `3`. -/
def rho1 : Matrix (Fin 2) (Fin 2) ℝ := (3 : ℝ)⁻¹ • D1

/-- `D₂` normalised by its ordinary trace `5`. -/
def rho2 : Matrix (Fin 2) (Fin 2) ℝ := (5 : ℝ)⁻¹ • D2

/-- The midpoint normalised by its ordinary trace `4`. -/
def rhoM : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ)⁻¹ • Dmid

/-! ### 2a.  The normalised matrices in explicit form -/

theorem rho1_eq : rho1 = !![(2 : ℝ) / 3, 1 / 3; 1 / 3, 1 / 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rho1, D1, Matrix.smul_apply] <;> norm_num

theorem rho2_eq : rho2 = !![(3 : ℝ) / 5, 2 / 5; 2 / 5, 2 / 5] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rho2, D2, Matrix.smul_apply] <;> norm_num

theorem rhoM_eq : rhoM = !![(5 : ℝ) / 8, 3 / 8; 3 / 8, 3 / 8] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rhoM, Dmid, Matrix.smul_apply] <;> norm_num

/-! ## 2.  Positive semidefiniteness and the Krein traces -/

/-- Completing the square: a real symmetric `2 × 2` matrix whose quadratic form is nonnegative
is positive semidefinite. -/
theorem posSemidef_fin_two_of_quadratic {a b c d : ℝ} (hbc : b = c)
    (h : ∀ x y : ℝ, 0 ≤ x * (a * x + b * y) + y * (c * x + d * y)) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [Matrix.IsHermitian.ext_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hbc]
  · intro v
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    exact h (v 0) (v 1)

/-- `D₁ = !![2,1;1,1]` is positive semidefinite: `2x² + 2xy + y² = x² + (x+y)²`. -/
theorem D1_posSemidef : D1.PosSemidef := by
  have h : ∀ x y : ℝ, 0 ≤ x * (2 * x + 1 * y) + y * (1 * x + 1 * y) := by
    intro x y
    nlinarith [sq_nonneg (x + y), sq_nonneg x]
  exact posSemidef_fin_two_of_quadratic rfl h

/-- `D₂ = !![3,2;2,2]` is positive semidefinite: `3x² + 4xy + 2y² = x² + 2(x+y)²`. -/
theorem D2_posSemidef : D2.PosSemidef := by
  have h : ∀ x y : ℝ, 0 ≤ x * (3 * x + 2 * y) + y * (2 * x + 2 * y) := by
    intro x y
    nlinarith [sq_nonneg (x + y), sq_nonneg x]
  exact posSemidef_fin_two_of_quadratic rfl h

/-- The midpoint is positive semidefinite (convexity of the positive semidefinite cone), stated
for the concrete matrix: `(5/2)x² + 3xy + (3/2)y² = (5/2)(x + 3y/5)² + (3/10)y²`. -/
theorem Dmid_posSemidef : Dmid.PosSemidef := by
  have h : ∀ x y : ℝ, 0 ≤ x * (5 / 2 * x + 3 / 2 * y) + y * (3 / 2 * x + 3 / 2 * y) := by
    intro x y
    nlinarith [sq_nonneg (5 * x + 3 * y), sq_nonneg y]
  exact posSemidef_fin_two_of_quadratic rfl h

/-- `Dmid` really is the midpoint of `D₁` and `D₂`. -/
theorem Dmid_eq : Dmid = (2 : ℝ)⁻¹ • (D1 + D2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Dmid, D1, D2, Matrix.smul_apply] <;> norm_num

/-- The Krein trace `trace (η * D) = D 0 0 - D 1 1` on a factor of signature `(1,1)`. -/
theorem trace_eta_mul (D : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.trace (eta * D) = D 0 0 - D 1 1 := by
  have h0 : (eta * D) 0 0 = D 0 0 := by
    simp [eta, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : (eta * D) 1 1 = -D 1 1 := by
    simp [eta, Matrix.mul_apply, Fin.sum_univ_two]
  rw [Matrix.trace_fin_two, h0, h1]
  ring

/-- `D₁` is a Krein state: `trace (η * D₁) = 1`. -/
theorem trace_eta_D1 : Matrix.trace (eta * D1) = 1 := by
  rw [trace_eta_mul]; norm_num [D1]

/-- `D₂` is a Krein state: `trace (η * D₂) = 1`. -/
theorem trace_eta_D2 : Matrix.trace (eta * D2) = 1 := by
  rw [trace_eta_mul]; norm_num [D2]

/-- The midpoint is a Krein state: `trace (η * Dmid) = 1` (the Krein state space is convex). -/
theorem trace_eta_Dmid : Matrix.trace (eta * Dmid) = 1 := by
  rw [trace_eta_mul]; norm_num [Dmid]

/-- The ordinary trace of `D₁`, i.e. the normalisation used in `S(D₁)`. -/
theorem trace_D1 : Matrix.trace D1 = 3 := by
  rw [Matrix.trace_fin_two]; norm_num [D1]

/-- The ordinary trace of `D₂`, i.e. the normalisation used in `S(D₂)`. -/
theorem trace_D2 : Matrix.trace D2 = 5 := by
  rw [Matrix.trace_fin_two]; norm_num [D2]

/-- The ordinary trace of the midpoint, i.e. the normalisation used in `S((D₁+D₂)/2)`. -/
theorem trace_Dmid : Matrix.trace Dmid = 4 := by
  rw [Matrix.trace_fin_two]; norm_num [Dmid]

/-! ## 3.  The spectra of the three normalised matrices

The normalised matrices are
`D₁/3 = !![2/3, 1/3; 1/3, 1/3]`, `D₂/5 = !![3/5, 2/5; 2/5, 2/5]`,
`(D₁+D₂)/8 = !![5/8, 3/8; 3/8, 3/8]`; all have trace `1`, and their determinants are
`1/9`, `2/25`, `3/32`.  Hence their eigenvalues are the two roots of
`x² - x + 1/9`, `x² - x + 2/25`, `x² - x + 3/32` respectively. -/

/-- The larger eigenvalue of `D₁/3`, `(3 + √5)/6`. -/
def lamP : ℝ := (3 + Real.sqrt 5) / 6

/-- The smaller eigenvalue of `D₁/3`, `(3 - √5)/6`. -/
def lamM : ℝ := (3 - Real.sqrt 5) / 6

/-- The larger eigenvalue of `D₂/5`, `(5 + √17)/10`. -/
def muP : ℝ := (5 + Real.sqrt 17) / 10

/-- The smaller eigenvalue of `D₂/5`, `(5 - √17)/10`. -/
def muM : ℝ := (5 - Real.sqrt 17) / 10

/-- The larger eigenvalue of the normalised midpoint, `(4 + √10)/8`. -/
def nuP : ℝ := (4 + Real.sqrt 10) / 8

/-- The smaller eigenvalue of the normalised midpoint, `(4 - √10)/8`. -/
def nuM : ℝ := (4 - Real.sqrt 10) / 8

theorem trace_rho1 : Matrix.trace rho1 = 1 := by
  rw [rho1_eq, Matrix.trace_fin_two]
  norm_num

theorem trace_rho2 : Matrix.trace rho2 = 1 := by
  rw [rho2_eq, Matrix.trace_fin_two]
  norm_num

theorem trace_rhoM : Matrix.trace rhoM = 1 := by
  rw [rhoM_eq, Matrix.trace_fin_two]
  norm_num

theorem det_rho1 : rho1.det = 1 / 9 := by
  rw [rho1_eq, Matrix.det_fin_two]
  norm_num

theorem det_rho2 : rho2.det = 2 / 25 := by
  rw [rho2_eq, Matrix.det_fin_two]
  norm_num

theorem det_rhoM : rhoM.det = 3 / 32 := by
  rw [rhoM_eq, Matrix.det_fin_two]
  norm_num

/-- Characteristic polynomial of `D₁/3`: `det (D₁/3 - x) = x² - x + 1/9`. -/
theorem charpoly_rho1 (x : ℝ) : (rho1 - x • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det
    = x ^ 2 - x + 1 / 9 := by
  have h : (!![(2 : ℝ) / 3, 1 / 3; 1 / 3, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ)
      - x • 1 = !![2 / 3 - x, 1 / 3; 1 / 3, 1 / 3 - x] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.sub_apply, Matrix.smul_apply]
  rw [rho1_eq, h, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

/-- Characteristic polynomial of `D₂/5`: `det (D₂/5 - x) = x² - x + 2/25`. -/
theorem charpoly_rho2 (x : ℝ) : (rho2 - x • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det
    = x ^ 2 - x + 2 / 25 := by
  have h : (!![(3 : ℝ) / 5, 2 / 5; 2 / 5, 2 / 5] : Matrix (Fin 2) (Fin 2) ℝ)
      - x • 1 = !![3 / 5 - x, 2 / 5; 2 / 5, 2 / 5 - x] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.sub_apply, Matrix.smul_apply]
  rw [rho2_eq, h, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

/-- Characteristic polynomial of `(D₁+D₂)/8`: `det (· - x) = x² - x + 3/32`. -/
theorem charpoly_rhoM (x : ℝ) : (rhoM - x • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det
    = x ^ 2 - x + 3 / 32 := by
  have h : (!![(5 : ℝ) / 8, 3 / 8; 3 / 8, 3 / 8] : Matrix (Fin 2) (Fin 2) ℝ)
      - x • 1 = !![5 / 8 - x, 3 / 8; 3 / 8, 3 / 8 - x] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.sub_apply, Matrix.smul_apply]
  rw [rhoM_eq, h, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

/-- The roots of `x² - x + 1/9` are the eigenvalues of `D₁/3`. -/
theorem roots_rho1 (x : ℝ) : x ^ 2 - x + 1 / 9 = 0 ↔ x = lamP ∨ x = lamM := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    have key : (6 * x - 3) ^ 2 = Real.sqrt 5 ^ 2 := by rw [h5]; nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp key with h' | h'
    · left; simp only [lamP]; linarith
    · right; simp only [lamM]; linarith
  · rintro (rfl | rfl) <;> simp only [lamP, lamM] <;> nlinarith [h5]

/-- The roots of `x² - x + 2/25` are the eigenvalues of `D₂/5`. -/
theorem roots_rho2 (x : ℝ) : x ^ 2 - x + 2 / 25 = 0 ↔ x = muP ∨ x = muM := by
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    have key : (10 * x - 5) ^ 2 = Real.sqrt 17 ^ 2 := by
      rw [h17]; nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp key with h' | h'
    · left; simp only [muP]; linarith
    · right; simp only [muM]; linarith
  · rintro (rfl | rfl) <;> simp only [muP, muM] <;> nlinarith [h17]

/-- The roots of `x² - x + 3/32` are the eigenvalues of the normalised midpoint. -/
theorem roots_rhoM (x : ℝ) : x ^ 2 - x + 3 / 32 = 0 ↔ x = nuP ∨ x = nuM := by
  have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    have key : (8 * x - 4) ^ 2 = Real.sqrt 10 ^ 2 := by rw [h10]; nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp key with h' | h'
    · left; simp only [nuP]; linarith
    · right; simp only [nuM]; linarith
  · rintro (rfl | rfl) <;> simp only [nuP, nuM] <;> nlinarith [h10]

/-- The spectrum statement in terms of the characteristic polynomial. -/
theorem spectrum_rho1 (x : ℝ) :
    (rho1 - x • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ↔ x = lamP ∨ x = lamM := by
  rw [charpoly_rho1]
  exact roots_rho1 x

theorem spectrum_rho2 (x : ℝ) :
    (rho2 - x • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ↔ x = muP ∨ x = muM := by
  rw [charpoly_rho2]
  exact roots_rho2 x

theorem spectrum_rhoM (x : ℝ) :
    (rhoM - x • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ↔ x = nuP ∨ x = nuM := by
  rw [charpoly_rhoM]
  exact roots_rhoM x

/-! ## 4.  The eigenvalues are attained: explicit eigenvectors -/

theorem eigenvector_rho1 :
    rho1 *ᵥ ![(1 : ℝ), (Real.sqrt 5 - 1) / 2] = lamP • ![(1 : ℝ), (Real.sqrt 5 - 1) / 2] := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [rho1_eq]
  funext i
  fin_cases i <;>
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, lamP]
    nlinarith [h5]

theorem eigenvector_rho2 :
    rho2 *ᵥ ![(1 : ℝ), (Real.sqrt 17 - 1) / 4] = muP • ![(1 : ℝ), (Real.sqrt 17 - 1) / 4] := by
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  rw [rho2_eq]
  funext i
  fin_cases i <;>
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, muP]
    nlinarith [h17]

theorem eigenvector_rhoM :
    rhoM *ᵥ ![(1 : ℝ), (Real.sqrt 10 - 1) / 3] = nuP • ![(1 : ℝ), (Real.sqrt 10 - 1) / 3] := by
  have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  rw [rhoM_eq]
  funext i
  fin_cases i <;>
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, nuP]
    nlinarith [h10]


theorem eigenvector_rho1_min :
    rho1 *ᵥ ![(1 : ℝ), -(Real.sqrt 5 + 1) / 2] = lamM • ![(1 : ℝ), -(Real.sqrt 5 + 1) / 2] := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [rho1_eq]
  funext i
  fin_cases i <;>
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, lamM]
    nlinarith [h5]

theorem eigenvector_rho2_min :
    rho2 *ᵥ ![(1 : ℝ), -(Real.sqrt 17 + 1) / 4] = muM • ![(1 : ℝ), -(Real.sqrt 17 + 1) / 4] := by
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  rw [rho2_eq]
  funext i
  fin_cases i <;>
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, muM]
    nlinarith [h17]

theorem eigenvector_rhoM_min :
    rhoM *ᵥ ![(1 : ℝ), -(Real.sqrt 10 + 1) / 3] = nuM • ![(1 : ℝ), -(Real.sqrt 10 + 1) / 3] := by
  have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  rw [rhoM_eq]
  funext i
  fin_cases i <;>
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, nuM]
    nlinarith [h10]

/-! ### 4a.  The mechanism: normalisation by the ordinary trace is not affine

`D / trace D` is not an affine map, so the entropy of the normalised matrix is not concave in
`D`; concretely the normalised midpoint of `D₁` and `D₂` is not the midpoint of their
normalisations (both sides have trace one, so this is not a bookkeeping artefact). -/

theorem normalisation_not_affine : rhoM ≠ (2 : ℝ)⁻¹ • (rho1 + rho2) := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  rw [rhoM_eq, Matrix.smul_apply, Matrix.add_apply, rho1_eq, rho2_eq] at h00
  norm_num at h00

/-! ## 5.  The trace identity for the eigenvalues and the position of the spectra -/

theorem lamP_add_lamM : lamP + lamM = 1 := by
  simp only [lamP, lamM]; ring

theorem muP_add_muM : muP + muM = 1 := by
  simp only [muP, muM]; ring

theorem nuP_add_nuM : nuP + nuM = 1 := by
  simp only [nuP, nuM]; ring

theorem lamP_mul_lamM : lamP * lamM = 1 / 9 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [lamP, lamM]
  field_simp
  nlinarith [h5]

theorem muP_mul_muM : muP * muM = 2 / 25 := by
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  simp only [muP, muM]
  field_simp
  nlinarith [h17]

theorem nuP_mul_nuM : nuP * nuM = 3 / 32 := by
  have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  simp only [nuP, nuM]
  field_simp
  nlinarith [h10]

/-- All three spectra are strictly inside `(1/2, 1)`; this is what makes `binEntropy` decreasing
on them and gives the positivity needed for the logarithms. -/
theorem lamP_bounds : (2 : ℝ)⁻¹ < lamP ∧ lamP < 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  constructor <;> simp only [lamP] <;> nlinarith

theorem muP_bounds : (2 : ℝ)⁻¹ < muP ∧ muP < 1 := by
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have h0 : (0 : ℝ) ≤ Real.sqrt 17 := Real.sqrt_nonneg 17
  constructor <;> simp only [muP] <;> nlinarith

theorem nuP_bounds : (2 : ℝ)⁻¹ < nuP ∧ nuP < 1 := by
  have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h0 : (0 : ℝ) ≤ Real.sqrt 10 := Real.sqrt_nonneg 10
  constructor <;> simp only [nuP] <;> nlinarith

/-- The three larger eigenvalues are pairwise distinct: the three spectra differ.  (This is the
algebraic content of the counterexample: the printed identity relating the margin spectra
would force two of these numbers to coincide.) -/
theorem spectra_distinct_1 : lamP ≠ muP := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have h0 : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h0' : (0 : ℝ) ≤ Real.sqrt 17 := Real.sqrt_nonneg 17
  simp only [lamP, muP]
  intro h
  nlinarith [h5, h17]

theorem spectra_distinct_2 : lamP ≠ nuP := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h0 : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h0' : (0 : ℝ) ≤ Real.sqrt 10 := Real.sqrt_nonneg 10
  simp only [lamP, nuP]
  intro h
  nlinarith [h5, h10]

theorem spectra_distinct_3 : muP ≠ nuP := by
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h0 : (0 : ℝ) ≤ Real.sqrt 17 := Real.sqrt_nonneg 17
  have h0' : (0 : ℝ) ≤ Real.sqrt 10 := Real.sqrt_nonneg 10
  simp only [muP, nuP]
  intro h
  nlinarith [h17, h10]

/-! ## 6.  The entropy of a pair of eigenvalues -/

/-- The entropy `-Σᵢ pᵢ log pᵢ` of a two-point probability vector. -/
noncomputable def S2 (a b : ℝ) : ℝ := -(a * Real.log a + b * Real.log b)

/-- For a normalised pair `b = 1 - a` this is Mathlib's binary entropy. -/
theorem S2_eq_binEntropy {a b : ℝ} (h : b = 1 - a) : S2 a b = Real.binEntropy a := by
  rw [h]
  simp only [S2, Real.binEntropy, Real.log_inv]
  ring


/-- The normalised matrix `D / trace D` has characteristic polynomial
`x² - x + det D / (trace D)²`.  This is what justifies the closed form `Smat` below: the
eigenvalues of `D / trace D` are the two roots of that quadratic, i.e. `p` and `1 - p` with
`p = (1 + √(1 - 4 det D / (trace D)²))/2`. -/
theorem charpoly_normalised (D : Matrix (Fin 2) (Fin 2) ℝ) (hD : Matrix.trace D ≠ 0) (x : ℝ) :
    ((Matrix.trace D)⁻¹ • D - x • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det
      = x ^ 2 - x + D.det / (Matrix.trace D) ^ 2 := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, D = !![a, b; c, d] :=
    ⟨D 0 0, D 0 1, D 1 0, D 1 1, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  have hsum : a + d ≠ 0 := by
    intro h; exact hD (by simp [Matrix.trace_fin_two, h])
  have h2 : a * d * 2 + a ^ 2 + d ^ 2 ≠ 0 := by
    have hh : a * d * 2 + a ^ 2 + d ^ 2 = (a + d) ^ 2 := by ring
    rw [hh]; exact pow_ne_zero 2 hsum
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.one_apply, smul_eq_mul]
  norm_num
  field_simp
  ring

/-- **The paper's entropy of a real symmetric `2 × 2` matrix, in closed form.**  `D / trace D` has
trace one and determinant `det D / (trace D)²`, so its eigenvalues are the two roots of
`x² - x + det D / (trace D)²`, namely `p` and `1 - p` with
`p = (1 + √(1 - 4 det D / (trace D)²))/2`; the paper's entropy is `S(D) = -p log p -
(1-p) log (1-p) = S2 p (1-p)`. -/
noncomputable def Smat (D : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  S2 ((1 + Real.sqrt (1 - 4 * D.det / (Matrix.trace D) ^ 2)) / 2)
    (1 - (1 + Real.sqrt (1 - 4 * D.det / (Matrix.trace D) ^ 2)) / 2)

/-- The square root appearing in `Smat` is the modulus of the difference of the normalised
eigenvalues. -/
theorem sqrt_one_sub_four_det_div_trace_sq {D : Matrix (Fin 2) (Fin 2) ℝ} {ρ : ℝ}
    (h : 4 * D.det / (Matrix.trace D) ^ 2 = 1 - ρ ^ 2) (hρ : 0 ≤ ρ) :
    Real.sqrt (1 - 4 * D.det / (Matrix.trace D) ^ 2) = ρ := by
  rw [h, show (1 : ℝ) - (1 - ρ ^ 2) = ρ ^ 2 by ring, Real.sqrt_sq hρ]

/-- `S (D₁)` is the binary entropy of `(3 + √5)/6`, the larger eigenvalue of `D₁/3`. -/
theorem Smat_D1 : Smat D1 = S2 lamP lamM := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hdet : D1.det = 1 := by rw [Matrix.det_fin_two]; norm_num [D1]
  have hsq : 4 * D1.det / (Matrix.trace D1) ^ 2 = 1 - (Real.sqrt 5 / 3) ^ 2 := by
    rw [hdet, trace_D1]
    nlinarith [h5]
  have hρ : (0 : ℝ) ≤ Real.sqrt 5 / 3 := by positivity
  have hp : (1 + Real.sqrt (1 - 4 * D1.det / (Matrix.trace D1) ^ 2)) / 2 = lamP := by
    rw [sqrt_one_sub_four_det_div_trace_sq hsq hρ]
    simp only [lamP]; ring
  simp only [Smat, hp]
  rw [show (1 : ℝ) - lamP = lamM by linarith [lamP_add_lamM]]

/-- `S (D₂)` is the binary entropy of `(5 + √17)/10`, the larger eigenvalue of `D₂/5`. -/
theorem Smat_D2 : Smat D2 = S2 muP muM := by
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hdet : D2.det = 2 := by rw [Matrix.det_fin_two]; norm_num [D2]
  have hsq : 4 * D2.det / (Matrix.trace D2) ^ 2 = 1 - (Real.sqrt 17 / 5) ^ 2 := by
    rw [hdet, trace_D2]
    nlinarith [h17]
  have hρ : (0 : ℝ) ≤ Real.sqrt 17 / 5 := by positivity
  have hp : (1 + Real.sqrt (1 - 4 * D2.det / (Matrix.trace D2) ^ 2)) / 2 = muP := by
    rw [sqrt_one_sub_four_det_div_trace_sq hsq hρ]
    simp only [muP]; ring
  simp only [Smat, hp]
  rw [show (1 : ℝ) - muP = muM by linarith [muP_add_muM]]

/-- `S ((D₁+D₂)/2)` is the binary entropy of `(4 + √10)/8`, the larger eigenvalue of the
normalised midpoint. -/
theorem Smat_Dmid : Smat Dmid = S2 nuP nuM := by
  have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hdet : Dmid.det = 3 / 2 := by rw [Matrix.det_fin_two]; norm_num [Dmid]
  have hsq : 4 * Dmid.det / (Matrix.trace Dmid) ^ 2 = 1 - (Real.sqrt 10 / 4) ^ 2 := by
    rw [hdet, trace_Dmid]
    nlinarith [h10]
  have hρ : (0 : ℝ) ≤ Real.sqrt 10 / 4 := by positivity
  have hp : (1 + Real.sqrt (1 - 4 * Dmid.det / (Matrix.trace Dmid) ^ 2)) / 2 = nuP := by
    rw [sqrt_one_sub_four_det_div_trace_sq hsq hρ]
    simp only [nuP]; ring
  simp only [Smat, hp]
  rw [show (1 : ℝ) - nuP = nuM by linarith [nuP_add_nuM]]

/-! ## 7.  Two-sided bounds for the logarithms, from the truncated `artanh` series -/

/-- Two-sided bounds for `Real.log ζ`, `1 ≤ ζ ≤ 2`, from the truncated series
`log ζ = 2 ∑_{i<n} x^{2i+1}/(2i+1) + O(x^{2n+1})` with `x = (ζ-1)/(ζ+1)`. -/
theorem log_bounds_of_zeta {ζ : ℝ} (h1 : 1 ≤ ζ) (_h2 : ζ ≤ 2) (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, ((ζ - 1) / (ζ + 1)) ^ (2 * i + 1) / (2 * i + 1)) ≤ Real.log ζ ∧
      Real.log ζ ≤
        2 * (∑ i ∈ Finset.range n, ((ζ - 1) / (ζ + 1)) ^ (2 * i + 1) / (2 * i + 1)) +
          2 * (((ζ - 1) / (ζ + 1)) ^ (2 * n + 1) / (1 - ((ζ - 1) / (ζ + 1)) ^ 2)) := by
  have hζ : (0 : ℝ) < ζ + 1 := by linarith
  have hx0 : 0 ≤ (ζ - 1) / (ζ + 1) := div_nonneg (by linarith) hζ.le
  have hx1 : (ζ - 1) / (ζ + 1) < 1 := by
    rw [div_lt_one hζ]; linarith
  have hid : (1 + (ζ - 1) / (ζ + 1)) / (1 - (ζ - 1) / (ζ + 1)) = ζ := by
    field_simp
    ring
  constructor
  · have h := Real.sum_range_le_log_div hx0 hx1 n
    rw [hid] at h
    linarith
  · have h := Real.log_div_le_sum_range_add hx0 hx1 n
    rw [hid] at h
    linarith

/-- `Real.log 0.895284` to seven decimal places, from the truncated `artanh` series at
`ζ = 250000/223821`. -/
theorem log_0895284_bounds :
    (-0.1106143 : ℝ) ≤ Real.log 0.895284 ∧ Real.log 0.895284 ≤ (-0.1106142 : ℝ) := by
  have hz := log_bounds_of_zeta (ζ := (250000 / 223821 : ℝ)) (by norm_num) (by norm_num) 5
  have hS : (0.1106142 : ℝ) ≤ 2 * (∑ i ∈ Finset.range 5, (((250000 : ℝ) / 223821 - 1) / ((250000 : ℝ) / 223821 + 1)) ^ (2 * i + 1) / (2 * i + 1)) := by
    norm_num [Finset.sum_range_succ]
  have hE : 2 * (∑ i ∈ Finset.range 5, (((250000 : ℝ) / 223821 - 1) / ((250000 : ℝ) / 223821 + 1)) ^ (2 * i + 1) / (2 * i + 1)) + 2 * ((((250000 : ℝ) / 223821 - 1) / ((250000 : ℝ) / 223821 + 1)) ^ (2 * 5 + 1) / (1 - (((250000 : ℝ) / 223821 - 1) / ((250000 : ℝ) / 223821 + 1)) ^ 2)) ≤ (0.1106143 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hr : Real.log (0.895284 : ℝ) = -Real.log (250000 / 223821 : ℝ) := by
    have h : (0.895284 : ℝ) = (250000 / 223821 : ℝ)⁻¹ := by norm_num
    rw [h, Real.log_inv]
  rw [hr]
  constructor <;> linarith [hz.1, hz.2]

/-- `Real.log 0.104716` to seven decimal places, from the truncated `artanh` series at
`ζ = 31250/26179`. -/
theorem log_0104716_bounds :
    (-2.2565035 : ℝ) ≤ Real.log 0.104716 ∧ Real.log 0.104716 ≤ (-2.2565033 : ℝ) := by
  have hz := log_bounds_of_zeta (ζ := (31250 / 26179 : ℝ)) (by norm_num) (by norm_num) 5
  have h2lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h2hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hS : (0.1770618 : ℝ) ≤ 2 * (∑ i ∈ Finset.range 5, (((31250 : ℝ) / 26179 - 1) / ((31250 : ℝ) / 26179 + 1)) ^ (2 * i + 1) / (2 * i + 1)) := by
    norm_num [Finset.sum_range_succ]
  have hE : 2 * (∑ i ∈ Finset.range 5, (((31250 : ℝ) / 26179 - 1) / ((31250 : ℝ) / 26179 + 1)) ^ (2 * i + 1) / (2 * i + 1)) + 2 * ((((31250 : ℝ) / 26179 - 1) / ((31250 : ℝ) / 26179 + 1)) ^ (2 * 5 + 1) / (1 - (((31250 : ℝ) / 26179 - 1) / ((31250 : ℝ) / 26179 + 1)) ^ 2)) ≤ (0.1770619 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hr : Real.log (0.104716 : ℝ) = -(3 * Real.log 2 + Real.log (31250 / 26179 : ℝ)) := by
    have h : (0.104716 : ℝ) = ((31250 / 26179 : ℝ) * 2 ^ 3)⁻¹ := by norm_num
    rw [h, Real.log_inv, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    ring
  rw [hr]
  constructor <;> linarith [hz.1, hz.2, h2lo, h2hi]

/-- `Real.log 0.872678` to seven decimal places, from the truncated `artanh` series at
`ζ = 500000/436339`. -/
theorem log_0872678_bounds :
    (-0.1361887 : ℝ) ≤ Real.log 0.872678 ∧ Real.log 0.872678 ≤ (-0.1361886 : ℝ) := by
  have hz := log_bounds_of_zeta (ζ := (500000 / 436339 : ℝ)) (by norm_num) (by norm_num) 5
  have hS : (0.1361886 : ℝ) ≤ 2 * (∑ i ∈ Finset.range 5, (((500000 : ℝ) / 436339 - 1) / ((500000 : ℝ) / 436339 + 1)) ^ (2 * i + 1) / (2 * i + 1)) := by
    norm_num [Finset.sum_range_succ]
  have hE : 2 * (∑ i ∈ Finset.range 5, (((500000 : ℝ) / 436339 - 1) / ((500000 : ℝ) / 436339 + 1)) ^ (2 * i + 1) / (2 * i + 1)) + 2 * ((((500000 : ℝ) / 436339 - 1) / ((500000 : ℝ) / 436339 + 1)) ^ (2 * 5 + 1) / (1 - (((500000 : ℝ) / 436339 - 1) / ((500000 : ℝ) / 436339 + 1)) ^ 2)) ≤ (0.1361887 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hr : Real.log (0.872678 : ℝ) = -Real.log (500000 / 436339 : ℝ) := by
    have h : (0.872678 : ℝ) = (500000 / 436339 : ℝ)⁻¹ := by norm_num
    rw [h, Real.log_inv]
  rw [hr]
  constructor <;> linarith [hz.1, hz.2]

/-- `Real.log 0.127322` to seven decimal places, from the truncated `artanh` series at
`ζ = 125000/63661`. -/
theorem log_0127322_bounds :
    (-2.0610448 : ℝ) ≤ Real.log 0.127322 ∧ Real.log 0.127322 ≤ (-2.061035 : ℝ) := by
  have hz := log_bounds_of_zeta (ζ := (125000 / 63661 : ℝ)) (by norm_num) (by norm_num) 5
  have h2lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h2hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hS : (0.6747407 : ℝ) ≤ 2 * (∑ i ∈ Finset.range 5, (((125000 : ℝ) / 63661 - 1) / ((125000 : ℝ) / 63661 + 1)) ^ (2 * i + 1) / (2 * i + 1)) := by
    norm_num [Finset.sum_range_succ]
  have hE : 2 * (∑ i ∈ Finset.range 5, (((125000 : ℝ) / 63661 - 1) / ((125000 : ℝ) / 63661 + 1)) ^ (2 * i + 1) / (2 * i + 1)) + 2 * ((((125000 : ℝ) / 63661 - 1) / ((125000 : ℝ) / 63661 + 1)) ^ (2 * 5 + 1) / (1 - (((125000 : ℝ) / 63661 - 1) / ((125000 : ℝ) / 63661 + 1)) ^ 2)) ≤ (0.6747504 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hr : Real.log (0.127322 : ℝ) = -(2 * Real.log 2 + Real.log (125000 / 63661 : ℝ)) := by
    have h : (0.127322 : ℝ) = ((125000 / 63661 : ℝ) * 2 ^ 2)⁻¹ := by norm_num
    rw [h, Real.log_inv, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    ring
  rw [hr]
  constructor <;> linarith [hz.1, hz.2, h2lo, h2hi]

/-- `Real.log 0.912311` to seven decimal places, from the truncated `artanh` series at
`ζ = 1000000/912311`. -/
theorem log_0912311_bounds :
    (-0.0917744 : ℝ) ≤ Real.log 0.912311 ∧ Real.log 0.912311 ≤ (-0.0917743 : ℝ) := by
  have hz := log_bounds_of_zeta (ζ := (1000000 / 912311 : ℝ)) (by norm_num) (by norm_num) 5
  have hS : (0.0917743 : ℝ) ≤ 2 * (∑ i ∈ Finset.range 5, (((1000000 : ℝ) / 912311 - 1) / ((1000000 : ℝ) / 912311 + 1)) ^ (2 * i + 1) / (2 * i + 1)) := by
    norm_num [Finset.sum_range_succ]
  have hE : 2 * (∑ i ∈ Finset.range 5, (((1000000 : ℝ) / 912311 - 1) / ((1000000 : ℝ) / 912311 + 1)) ^ (2 * i + 1) / (2 * i + 1)) + 2 * ((((1000000 : ℝ) / 912311 - 1) / ((1000000 : ℝ) / 912311 + 1)) ^ (2 * 5 + 1) / (1 - (((1000000 : ℝ) / 912311 - 1) / ((1000000 : ℝ) / 912311 + 1)) ^ 2)) ≤ (0.0917744 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hr : Real.log (0.912311 : ℝ) = -Real.log (1000000 / 912311 : ℝ) := by
    have h : (0.912311 : ℝ) = (1000000 / 912311 : ℝ)⁻¹ := by norm_num
    rw [h, Real.log_inv]
  rw [hr]
  constructor <;> linarith [hz.1, hz.2]

/-- `Real.log 0.087689` to seven decimal places, from the truncated `artanh` series at
`ζ = 125000/87689`. -/
theorem log_0087689_bounds :
    (-2.4339589 : ℝ) ≤ Real.log 0.087689 ∧ Real.log 0.087689 ≤ (-2.4339587 : ℝ) := by
  have hz := log_bounds_of_zeta (ζ := (125000 / 87689 : ℝ)) (by norm_num) (by norm_num) 5
  have h2lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h2hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hS : (0.3545172 : ℝ) ≤ 2 * (∑ i ∈ Finset.range 5, (((125000 : ℝ) / 87689 - 1) / ((125000 : ℝ) / 87689 + 1)) ^ (2 * i + 1) / (2 * i + 1)) := by
    norm_num [Finset.sum_range_succ]
  have hE : 2 * (∑ i ∈ Finset.range 5, (((125000 : ℝ) / 87689 - 1) / ((125000 : ℝ) / 87689 + 1)) ^ (2 * i + 1) / (2 * i + 1)) + 2 * ((((125000 : ℝ) / 87689 - 1) / ((125000 : ℝ) / 87689 + 1)) ^ (2 * 5 + 1) / (1 - (((125000 : ℝ) / 87689 - 1) / ((125000 : ℝ) / 87689 + 1)) ^ 2)) ≤ (0.3545173 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hr : Real.log (0.087689 : ℝ) = -(3 * Real.log 2 + Real.log (125000 / 87689 : ℝ)) := by
    have h : (0.087689 : ℝ) = ((125000 / 87689 : ℝ) * 2 ^ 3)⁻¹ := by norm_num
    rw [h, Real.log_inv, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    ring
  rw [hr]
  constructor <;> linarith [hz.1, hz.2, h2lo, h2hi]


/-! ## 8.  The binary entropy at the three rational comparison points -/

theorem binEntropy_0895284_le : Real.binEntropy (0.895284 : ℝ) ≤ (0.3353233 : ℝ) := by
  have h1 := log_0895284_bounds
  have h2 := log_0104716_bounds
  simp only [Real.binEntropy, Real.log_inv]
  linarith [h1.1, h2.1]

theorem binEntropy_0872678_ge : (0.3812638 : ℝ) ≤ Real.binEntropy (0.872678 : ℝ) := by
  have h1 := log_0872678_bounds
  have h2 := log_0127322_bounds
  simp only [Real.binEntropy, Real.log_inv]
  linarith [h1.2, h2.2]

theorem binEntropy_0912311_ge : (0.2971581 : ℝ) ≤ Real.binEntropy (0.912311 : ℝ) := by
  have h1 := log_0912311_bounds
  have h2 := log_0087689_bounds
  simp only [Real.binEntropy, Real.log_inv]
  linarith [h1.2, h2.2]

/-! ## 9.  Transfer to the eigenvalues, and the failure of concavity -/

theorem binEntropy_nuP_le : Real.binEntropy nuP ≤ Real.binEntropy (0.895284 : ℝ) := by
  have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h0 : (0 : ℝ) ≤ Real.sqrt 10 := Real.sqrt_nonneg 10
  refine Real.binEntropy_strictAntiOn.antitoneOn ?_ ?_ ?_
  · norm_num
  · exact ⟨nuP_bounds.1.le, nuP_bounds.2.le⟩
  · simp only [nuP]; nlinarith

theorem binEntropy_lamP_ge : Real.binEntropy (0.872678 : ℝ) ≤ Real.binEntropy lamP := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  refine Real.binEntropy_strictAntiOn.antitoneOn ?_ ?_ ?_
  · exact ⟨lamP_bounds.1.le, lamP_bounds.2.le⟩
  · norm_num
  · simp only [lamP]; nlinarith

theorem binEntropy_muP_ge : Real.binEntropy (0.912311 : ℝ) ≤ Real.binEntropy muP := by
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have h0 : (0 : ℝ) ≤ Real.sqrt 17 := Real.sqrt_nonneg 17
  refine Real.binEntropy_strictAntiOn.antitoneOn ?_ ?_ ?_
  · exact ⟨muP_bounds.1.le, muP_bounds.2.le⟩
  · norm_num
  · simp only [muP]; nlinarith

/-- The entropy of `D₁` (the binary entropy of the larger eigenvalue `(3+√5)/6` of `D₁/3`). -/
theorem S2_D1 : S2 lamP lamM = Real.binEntropy lamP :=
  S2_eq_binEntropy (by linarith [lamP_add_lamM])

/-- The entropy of `D₂` (the binary entropy of the larger eigenvalue `(5+√17)/10` of `D₂/5`). -/
theorem S2_D2 : S2 muP muM = Real.binEntropy muP :=
  S2_eq_binEntropy (by linarith [muP_add_muM])

/-- The entropy of the midpoint `(D₁+D₂)/2` (the binary entropy of the larger eigenvalue
`(4+√10)/8` of the normalised midpoint). -/
theorem S2_mid : S2 nuP nuM = Real.binEntropy nuP :=
  S2_eq_binEntropy (by linarith [nuP_add_nuM])

/-- **Paper C, Remark 4.4: the entropy is not concave.**  Strictly:

`S ((D₁+D₂)/2) < (S D₁ + S D₂)/2`. -/
theorem entropy_strictly_subadditive :
    S2 nuP nuM < (S2 lamP lamM + S2 muP muM) / 2 := by
  rw [S2_D1, S2_D2, S2_mid]
  linarith [binEntropy_nuP_le, binEntropy_0895284_le, binEntropy_lamP_ge, binEntropy_0872678_ge,
    binEntropy_muP_ge, binEntropy_0912311_ge]

/-- **The counterexample of paper C, Remark 4.4, in one statement.**  `D₁` and `D₂` are positive
semidefinite and satisfy `trace (η * Dᵢ) = 1`; their midpoint is the positive semidefinite Krein
state `(D₁+D₂)/2`; and the entropy fails concavity along the segment. -/
theorem concavity_counterexample :
    D1.PosSemidef ∧ D2.PosSemidef ∧ Matrix.trace (eta * D1) = 1 ∧
      Matrix.trace (eta * D2) = 1 ∧ Dmid = (2 : ℝ)⁻¹ • (D1 + D2) ∧
        Dmid.PosSemidef ∧ Matrix.trace (eta * Dmid) = 1 ∧
          S2 nuP nuM < (S2 lamP lamM + S2 muP muM) / 2 :=
  ⟨D1_posSemidef, D2_posSemidef, trace_eta_D1, trace_eta_D2, Dmid_eq, Dmid_posSemidef,
    trace_eta_Dmid, entropy_strictly_subadditive⟩

/-- **Paper C, Remark 4.4, in the paper's own terms.**  With the entropy
`S (D) = -Σᵢ pᵢ log pᵢ` of the eigenvalues of `D / trace D`, the two Krein states
`D₁ = !![2,1;1,1]` and `D₂ = !![3,2;2,2]` satisfy

`S ((D₁+D₂)/2) < (S D₁ + S D₂)/2`,

so `S` is not concave on the state space. -/
theorem paper_entropy_not_concave : Smat Dmid < (Smat D1 + Smat D2) / 2 := by
  rw [Smat_D1, Smat_D2, Smat_Dmid]
  exact entropy_strictly_subadditive

/-- **The paper's claim, formally negated.**  The state space of a Krein factor of signature
`(1,1)` is `{D | D.PosSemidef ∧ trace (η * D) = 1}`; the entropy `S = Smat` is *not* concave on it
(along the segment `D₁ — D₂` it is strictly convex). -/
theorem Smat_not_concaveOn :
    ¬ ConcaveOn ℝ {D : Matrix (Fin 2) (Fin 2) ℝ | D.PosSemidef ∧ Matrix.trace (eta * D) = 1}
        Smat := by
  intro h
  obtain ⟨_, hconc⟩ := h
  have h1 : D1 ∈ {D : Matrix (Fin 2) (Fin 2) ℝ | D.PosSemidef ∧ Matrix.trace (eta * D) = 1} :=
    ⟨D1_posSemidef, trace_eta_D1⟩
  have h2 : D2 ∈ {D : Matrix (Fin 2) (Fin 2) ℝ | D.PosSemidef ∧ Matrix.trace (eta * D) = 1} :=
    ⟨D2_posSemidef, trace_eta_D2⟩
  have key := hconc (a := (2 : ℝ)⁻¹) (b := (2 : ℝ)⁻¹) h1 h2 (by norm_num) (by norm_num)
    (by norm_num)
  simp only [smul_eq_mul] at key
  have hm : ((2 : ℝ)⁻¹) • D1 + ((2 : ℝ)⁻¹) • D2 = Dmid := by
    rw [Dmid_eq, smul_add]
  rw [hm] at key
  linarith [paper_entropy_not_concave, key]


#print axioms charpoly_normalised
#print axioms Smat
#print axioms sqrt_one_sub_four_det_div_trace_sq
#print axioms Smat_D1
#print axioms Smat_D2
#print axioms Smat_Dmid
#print axioms paper_entropy_not_concave
#print axioms Smat_not_concaveOn
#print axioms log_bounds_of_zeta
#print axioms log_0895284_bounds
#print axioms log_0104716_bounds
#print axioms log_0872678_bounds
#print axioms log_0127322_bounds
#print axioms log_0912311_bounds
#print axioms log_0087689_bounds
#print axioms binEntropy_0895284_le
#print axioms binEntropy_0872678_ge
#print axioms binEntropy_0912311_ge
#print axioms binEntropy_nuP_le
#print axioms binEntropy_lamP_ge
#print axioms binEntropy_muP_ge
#print axioms S2_D1
#print axioms S2_D2
#print axioms S2_mid
#print axioms entropy_strictly_subadditive
#print axioms concavity_counterexample

#print axioms posSemidef_fin_two_of_quadratic
#print axioms D1_posSemidef
#print axioms D2_posSemidef
#print axioms Dmid_posSemidef
#print axioms Dmid_eq
#print axioms trace_eta_mul
#print axioms trace_eta_D1
#print axioms trace_eta_D2
#print axioms trace_eta_Dmid
#print axioms trace_D1
#print axioms trace_D2
#print axioms trace_Dmid
#print axioms rho1_eq
#print axioms rho2_eq
#print axioms rhoM_eq
#print axioms trace_rho1
#print axioms trace_rho2
#print axioms trace_rhoM
#print axioms det_rho1
#print axioms det_rho2
#print axioms det_rhoM
#print axioms charpoly_rho1
#print axioms charpoly_rho2
#print axioms charpoly_rhoM
#print axioms roots_rho1
#print axioms roots_rho2
#print axioms roots_rhoM
#print axioms spectrum_rho1
#print axioms spectrum_rho2
#print axioms spectrum_rhoM
#print axioms eigenvector_rho1
#print axioms eigenvector_rho2
#print axioms eigenvector_rhoM
#print axioms eigenvector_rho1_min
#print axioms eigenvector_rho2_min
#print axioms eigenvector_rhoM_min
#print axioms normalisation_not_affine
#print axioms lamP_add_lamM
#print axioms muP_add_muM
#print axioms nuP_add_nuM
#print axioms lamP_mul_lamM
#print axioms muP_mul_muM
#print axioms nuP_mul_nuM
#print axioms lamP_bounds
#print axioms muP_bounds
#print axioms nuP_bounds
#print axioms spectra_distinct_1
#print axioms spectra_distinct_2
#print axioms spectra_distinct_3
#print axioms S2_eq_binEntropy

end

end KreinEntropy
