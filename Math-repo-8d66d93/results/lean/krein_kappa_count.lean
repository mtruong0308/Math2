/-
  Machine-checked finite-dimensional core of the corrected κ-count (papers P and E).

  The printed claim.  "An η-self-adjoint operator in a space of negative index κ has at most κ
  non-real eigenvalues."  This is false already on a single 2×2 tachyonic block: the block has one
  negative direction (κ = 1) and two non-real eigenvalues `± i κ`.  What is true, and what the
  corrected papers now state, is the count of conjugate *pairs*: at most κ non-real eigenvalues with
  positive imaginary part, i.e. at most κ pairs.  On the block the pair `{i κ, -i κ}` contributes
  exactly one eigenvalue with positive imaginary part, so the corrected bound is sharp at κ = 1.

  This file formalises the counterexample.  With `a : ℝ`, `a < 0`, `κ = Real.sqrt (-a)` (so
  `a = -κ²`, `κ > 0`), the block is `H = !![0, I; -I*a, 0]` (the paper's `H = iT`,
  `T = !![0, 1; -a, 0]`) and the admissible Krein forms are parametrised in paper P, Prop. 11.1.
  We prove:

  * `etaP = diag(1,-1)` (the form printed in the papers) is Hermitian, has determinant `-1`,
    has negative index one, and is admissible **exactly at `a = -1`** (`etaP_admissible_iff`);
    at general `a < 0` the admissible diagonal form is `etaK κ = diag(-κ², 1)` (also Hermitian,
    determinant `-κ²`, negative index one, admissible for every `κ`).
  * the eigenvalues of `H` are exactly `± i κ`:
      - `H *ᵥ ![1, κ] = (I*κ) • ![1, κ]`     and      `H *ᵥ ![1, -κ] = (-(I*κ)) • ![1, -κ]`,
      - every eigenvalue of `H` over `ℂ` is `i κ` or `-i κ` (`H_eigen_classification`),
        via `H² = -κ² • 1` and `H.det = κ²`, `H.trace = 0`;
      - `i κ` and `-i κ` are both non-real (`I_mul_kappa_notReal`).
  * **Erratum.**  The printed eigenvector `(1, -i κ)` is *not* an eigenvector of `H`; the paper's
    own formula `v = (1, -i λ)` with `λ = i κ` gives `(1, κ)`.  We prove both the corrected identity
    and the falsity of the printed one, and record what the printed vector really does
    (`H_mulVec_printed_vector`): `H (1, -i κ) = κ (1, i κ)`.
  * the counterexample: for every `κ > 0` there is an η-self-adjoint `H` on `ℂ²` with η Hermitian
    of negative index one having two distinct non-real eigenvalues `± i κ`, which are a conjugate
    pair; in particular the printed "at most κ non-real eigenvalues" fails at κ = 1
    (`kappa_count_false`), while the corrected "at most κ pairs" holds with equality.

  Everything is stated over `ℂ`; no order on `ℂ` is used, so `Matrix.PosSemidef` does not appear.
-/
import Mathlib

open Matrix Complex

noncomputable section

namespace KreinKappa

/-! ## Two elementary complex identities -/

lemma I_mul_I_mul (x : ℂ) : I * (I * x) = -x := by
  rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]

lemma I_mul_mul_I (x : ℂ) : I * x * I = -x := by
  have h : I * x * I = (I * I) * x := by ring
  rw [h, Complex.I_mul_I, neg_one_mul]

/-! ## The matrices

`etaP` is the Krein form printed in the papers (`diag(1,-1)` on a factor of signature `(1,1)`);
`etaK κ = diag(-κ², 1)` is the admissible diagonal form at `a = -κ²`; `Hblk a` is the block
`H = !![0, I; -I*a, 0]`, i.e. `i` times the paper's `T = !![0, 1; -a, 0]`. -/

/-- The printed Krein form on a factor of signature `(1,1)`: index `0` is `+`, index `1` is `−`. -/
def etaP : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The block-diagonal admissible form at `a = -κ²`: `diag(-κ², 1)`. -/
def etaK (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(-((κ : ℂ) ^ 2)), 0; 0, 1]

/-- The tachyonic block `H = i T = !![0, I; -I*a, 0]`. -/
def Hblk (a : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, I; -(I * (a : ℂ)), 0]

/-! ## `η` has negative index one

For a Hermitian `2 × 2` matrix, "negative index one" means: there is a basis of eigenvectors with
one negative and one positive eigenvalue (Sylvester's law of inertia).  We use that, explicitly, as
the definition; nothing about `ℂ` as an ordered field is needed. -/

/-- `η` has negative index one: it acts as a negative real number on one direction and as a positive
real number on an independent one. -/
def NegIndexOne (η : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ (u v : Fin 2 → ℂ) (μ ν : ℝ), μ < 0 ∧ 0 < ν ∧
    (∀ s t : ℂ, s • u + t • v = 0 → s = 0 ∧ t = 0) ∧
    η *ᵥ u = (μ : ℂ) • u ∧ η *ᵥ v = (ν : ℂ) • v

/-! ## The printed form `diag(1,-1)` -/

theorem etaP_isHermitian : etaP.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [etaP]

theorem etaP_det : etaP.det = -1 := by
  rw [Matrix.det_fin_two]
  norm_num [etaP]

theorem etaP_trace : etaP.trace = 0 := by
  rw [Matrix.trace_fin_two]
  norm_num [etaP]

/-- `diag(1,-1)` has negative index one: `-1` on `e₁`, `+1` on `e₀`. -/
theorem etaP_negIndexOne : NegIndexOne etaP := by
  refine ⟨![0, 1], ![1, 0], -1, 1, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro s t hst
    have h0 := congrFun hst 0
    have h1 := congrFun hst 1
    simp at h0 h1
    exact ⟨h1, h0⟩
  · ext i
    fin_cases i <;> simp [etaP, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i
    fin_cases i <;> simp [etaP, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **The printed form is admissible exactly at `a = -1`.**  For the block
`H = !![0, I; -I*a, 0]` one has `η H = Hᴴ η` with `η = diag(1,-1)` iff `a = -1`.
(Erratum: the papers state admissibility for `diag(1,-1)` at general `a`; at general `a` the
admissible diagonal form is `diag(a,1)` — see `etaK`.) -/
theorem etaP_admissible_iff (a : ℝ) :
    (etaP * Hblk a = (Hblk a)ᴴ * etaP) ↔ a = -1 := by
  constructor
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [etaP, Hblk, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.conj_I] at h01
    have him := congrArg Complex.im h01
    simp [Complex.mul_im, Complex.I_re, Complex.I_im] at him
    linarith
  · rintro rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [etaP, Hblk, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Complex.conj_I]

/-- At `a = -1` the printed form is admissible (the case the counterexample uses). -/
theorem etaP_admissible : etaP * Hblk (-1) = (Hblk (-1))ᴴ * etaP :=
  (etaP_admissible_iff (-1)).mpr rfl

/-! ## The admissible diagonal form at `a = -κ²` -/

theorem etaK_isHermitian (κ : ℝ) : (etaK κ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [etaK]

theorem etaK_det (κ : ℝ) : (etaK κ).det = -((κ : ℂ) ^ 2) := by
  rw [Matrix.det_fin_two]
  simp [etaK]

/-- `etaK κ = diag(-κ², 1)` is admissible for the block at `a = -κ²`, for every real `κ`. -/
theorem etaK_admissible (κ : ℝ) :
    etaK κ * Hblk (-(κ ^ 2)) = (Hblk (-(κ ^ 2)))ᴴ * etaK κ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [etaK, Hblk, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.conj_I]
  all_goals ring

/-- `diag(-κ², 1)` has negative index one for `κ ≠ 0`: `-κ²` on `e₀`, `+1` on `e₁`. -/
theorem etaK_negIndexOne (κ : ℝ) (hκ : κ ≠ 0) : NegIndexOne (etaK κ) := by
  refine ⟨![1, 0], ![0, 1], -(κ ^ 2), 1, ?_, by norm_num, ?_, ?_, ?_⟩
  · have : (0 : ℝ) < κ ^ 2 := by positivity
    linarith
  · intro s t hst
    have h0 := congrFun hst 0
    have h1 := congrFun hst 1
    simp at h0 h1
    exact ⟨h0, h1⟩
  · ext i
    fin_cases i <;> simp [etaK, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i
    fin_cases i <;> simp [etaK, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ## The eigenvalues of the block are `± i κ`

Erratum.  The printed eigenvector is `(1, -i κ)`.  The paper's own formula is `v = (1, -i λ)` with
`λ = i κ`, which is `(1, κ)`; the printed vector is not an eigenvector of `H`
(`printed_vector_not_eigenvector`).  The correct eigenpairs are `(i κ, (1, κ))` and
`(-i κ, (1, -κ))`. -/

/-- The determinant of the block is `κ²`. -/
theorem H_det (κ : ℝ) : (Hblk (-(κ ^ 2))).det = (κ : ℂ) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [Hblk, I_mul_I_mul]

/-- The trace of the block vanishes. -/
theorem H_trace (κ : ℝ) : (Hblk (-(κ ^ 2))).trace = 0 := by
  rw [Matrix.trace_fin_two]
  simp [Hblk]

/-- `H² = -κ²`, the algebraic form of `σ(H) = {± i κ}`. -/
theorem H_sq (κ : ℝ) :
    Hblk (-(κ ^ 2)) * Hblk (-(κ ^ 2)) = (-((κ : ℂ) ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Hblk, Matrix.mul_apply, Fin.sum_univ_two, I_mul_I_mul, I_mul_mul_I]

/-- `(1, κ)` is an eigenvector of `H` with eigenvalue `i κ`.  (The correct form of the printed
`(1, -i κ)`.) -/
theorem H_mulVec_eigen_pos (κ : ℝ) :
    Hblk (-(κ ^ 2)) *ᵥ ![1, (κ : ℂ)] = (I * (κ : ℂ)) • ![1, (κ : ℂ)] := by
  ext i
  fin_cases i <;> simp [Hblk, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- `(1, -κ)` is an eigenvector of `H` with eigenvalue `-i κ`. -/
theorem H_mulVec_eigen_neg (κ : ℝ) :
    Hblk (-(κ ^ 2)) *ᵥ ![1, -(κ : ℂ)] = (-(I * (κ : ℂ))) • ![1, -(κ : ℂ)] := by
  ext i
  fin_cases i <;> simp [Hblk, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- What the printed vector `(1, -i κ)` really does: `H (1, -i κ) = κ (1, i κ)`.  It is an
eigenvector of `H²`, not of `H`. -/
theorem H_mulVec_printed_vector (κ : ℝ) :
    Hblk (-(κ ^ 2)) *ᵥ ![1, -(I * (κ : ℂ))] = (κ : ℂ) • ![1, I * (κ : ℂ)] := by
  ext i
  fin_cases i <;>
    simp [Hblk, Matrix.mulVec, dotProduct, Fin.sum_univ_two, I_mul_I_mul]
  ring

/-- **Erratum.**  The printed vector `(1, -i κ)` is not an eigenvector of `H` at `i κ`. -/
theorem printed_vector_not_eigenvector (κ : ℝ) (hκ : 0 < κ) :
    Hblk (-(κ ^ 2)) *ᵥ ![1, -(I * (κ : ℂ))] ≠ (I * (κ : ℂ)) • ![1, -(I * (κ : ℂ))] := by
  intro h
  have h0 := congrFun h 0
  simp [Hblk, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  have him := congrArg Complex.im h0
  simp [Complex.mul_im, Complex.I_re, Complex.I_im] at him
  linarith

/-- **The spectrum of the block is `{i κ, -i κ}`.**  Every eigenvalue of `H` over `ℂ` is one of the
two exhibited ones. -/
theorem H_eigen_classification (κ : ℝ) {l : ℂ} {v : Fin 2 → ℂ} (hv : v ≠ 0)
    (h : Hblk (-(κ ^ 2)) *ᵥ v = l • v) : l = I * (κ : ℂ) ∨ l = -(I * (κ : ℂ)) := by
  have hleft : Hblk (-(κ ^ 2)) *ᵥ (Hblk (-(κ ^ 2)) *ᵥ v) = (-((κ : ℂ) ^ 2)) • v := by
    rw [Matrix.mulVec_mulVec, H_sq, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hright : Hblk (-(κ ^ 2)) *ᵥ (Hblk (-(κ ^ 2)) *ᵥ v) = (l * l) • v := by
    rw [h, Matrix.mulVec_smul, h, smul_smul]
  have h3 : (l ^ 2 - -((κ : ℂ) ^ 2)) • v = 0 := by
    rw [sub_smul, pow_two, ← hright, ← hleft, sub_self]
  have h4 : l ^ 2 - -((κ : ℂ) ^ 2) = 0 := by
    rcases smul_eq_zero.mp h3 with hh | hh
    · exact hh
    · exact absurd hh hv
  have hI : (I * (κ : ℂ)) * (I * (κ : ℂ)) = -((κ : ℂ) ^ 2) := by
    have h1 : (I * (κ : ℂ)) * (I * (κ : ℂ)) = (I * I) * ((κ : ℂ) * (κ : ℂ)) := by ring
    rw [h1, Complex.I_mul_I]
    ring
  have hfac : (l - I * (κ : ℂ)) * (l + I * (κ : ℂ)) = 0 := by
    have h1 : (l - I * (κ : ℂ)) * (l + I * (κ : ℂ)) =
        l ^ 2 - (I * (κ : ℂ)) * (I * (κ : ℂ)) := by ring
    rw [h1, hI]
    simpa using h4
  rcases mul_eq_zero.mp hfac with hh | hh
  · exact Or.inl (sub_eq_zero.mp hh)
  · exact Or.inr (by linear_combination hh)

/-- The two eigenvalues are distinct and both non-real. -/
theorem eigenvalues_distinct (κ : ℝ) (hκ : 0 < κ) : I * (κ : ℂ) ≠ -(I * (κ : ℂ)) := by
  intro h
  have him := congrArg Complex.im h
  simp [Complex.mul_im, Complex.I_re, Complex.I_im] at him
  linarith

theorem I_mul_kappa_im (κ : ℝ) : (I * (κ : ℂ)).im = κ := by
  simp [Complex.mul_im, Complex.I_re, Complex.I_im]

theorem neg_I_mul_kappa_im (κ : ℝ) : (-(I * (κ : ℂ))).im = -κ := by
  simp [Complex.mul_im, Complex.I_re, Complex.I_im]

/-- `i κ` is non-real for `κ > 0`. -/
theorem I_mul_kappa_notReal (κ : ℝ) (hκ : 0 < κ) :
    (I * (κ : ℂ)) ∉ Set.range ((↑) : ℝ → ℂ) := by
  rintro ⟨r, hr⟩
  have him := congrArg Complex.im hr
  simp [Complex.mul_im, Complex.I_re, Complex.I_im] at him
  linarith

/-- `-i κ` is non-real for `κ > 0`. -/
theorem neg_I_mul_kappa_notReal (κ : ℝ) (hκ : 0 < κ) :
    (-(I * (κ : ℂ))) ∉ Set.range ((↑) : ℝ → ℂ) := by
  rintro ⟨r, hr⟩
  have him := congrArg Complex.im hr
  simp [Complex.mul_im, Complex.I_re, Complex.I_im] at him
  linarith

/-- The two non-real eigenvalues are a conjugate pair. -/
theorem I_mul_kappa_conj (κ : ℝ) : star (I * (κ : ℂ)) = -(I * (κ : ℂ)) := by
  simp [Complex.conj_I]

/-! ## The counterexample -/

/-- `l` is a non-real eigenvalue of `H`: it is not a real number and it has a non-zero eigenvector. -/
def IsNonRealEigenvalue (H : Matrix (Fin 2) (Fin 2) ℂ) (l : ℂ) : Prop :=
  (∀ r : ℝ, (r : ℂ) ≠ l) ∧ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ H *ᵥ v = l • v

/-- The block at `a = -κ²` has the two distinct non-real eigenvalues `± i κ`. -/
theorem two_nonreal_eigenvalues (κ : ℝ) (hκ : 0 < κ) :
    IsNonRealEigenvalue (Hblk (-(κ ^ 2))) (I * (κ : ℂ)) ∧
      IsNonRealEigenvalue (Hblk (-(κ ^ 2))) (-(I * (κ : ℂ))) ∧
      I * (κ : ℂ) ≠ -(I * (κ : ℂ)) := by
  have hne : ∀ r : ℝ, (r : ℂ) ≠ I * (κ : ℂ) := by
    intro r hr
    exact I_mul_kappa_notReal κ hκ ⟨r, hr⟩
  have hne' : ∀ r : ℝ, (r : ℂ) ≠ -(I * (κ : ℂ)) := by
    intro r hr
    exact neg_I_mul_kappa_notReal κ hκ ⟨r, hr⟩
  have hv : (![1, (κ : ℂ)] : Fin 2 → ℂ) ≠ 0 := by
    intro h
    have h0 := congrFun h 1
    simp at h0
    linarith
  have hw : (![1, -(κ : ℂ)] : Fin 2 → ℂ) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp at h0
  exact ⟨⟨hne, ![1, (κ : ℂ)], hv, H_mulVec_eigen_pos κ⟩,
    ⟨hne', ![1, -(κ : ℂ)], hw, H_mulVec_eigen_neg κ⟩,
    eigenvalues_distinct κ hκ⟩

/-- **The printed κ-count is false.**  For every `κ > 0` there is a `2 × 2` complex matrix `H`,
η-self-adjoint for a Hermitian η of negative index one, with two *distinct* non-real eigenvalues
`i κ` and `-i κ`.  With `κ = 1` this is the tachyonic block: negative index one, two non-real
eigenvalues, so the printed bound "at most κ non-real eigenvalues" fails at κ = 1 already. -/
theorem kappa_count_false (κ : ℝ) (hκ : 0 < κ) :
    ∃ (H η : Matrix (Fin 2) (Fin 2) ℂ),
      η.IsHermitian ∧ η * H = Hᴴ * η ∧ NegIndexOne η ∧
        IsNonRealEigenvalue H (I * (κ : ℂ)) ∧
        IsNonRealEigenvalue H (-(I * (κ : ℂ))) ∧
        I * (κ : ℂ) ≠ -(I * (κ : ℂ)) := by
  refine ⟨Hblk (-(κ ^ 2)), etaK κ, etaK_isHermitian κ, etaK_admissible κ,
    etaK_negIndexOne κ (ne_of_gt hκ), ?_⟩
  exact two_nonreal_eigenvalues κ hκ

/-- **The printed form `η = diag(1,-1)` at `a = -1`.**  Negative index one, determinant `-1`, and
the block has the two non-real eigenvalues `i` and `-i`; they are a conjugate pair, of which exactly
one has positive imaginary part. -/
theorem kappa_one_printed :
    etaP.IsHermitian ∧ etaP * Hblk (-1) = (Hblk (-1))ᴴ * etaP ∧ NegIndexOne etaP ∧
      etaP.det = -1 ∧ etaP.trace = 0 ∧
      Hblk (-1) *ᵥ ![1, (1 : ℂ)] = I • ![1, (1 : ℂ)] ∧
      Hblk (-1) *ᵥ ![1, (-1 : ℂ)] = (-I) • ![1, (-1 : ℂ)] ∧
      (I : ℂ) ≠ -I ∧ (∀ r : ℝ, (r : ℂ) ≠ I) ∧ (∀ r : ℝ, (r : ℂ) ≠ (-I)) ∧
      (I : ℂ).im = 1 ∧ ((-I : ℂ)).im = -1 ∧ star (I : ℂ) = -I := by
  have hpos : Hblk (-1) *ᵥ ![1, (1 : ℂ)] = I • ![1, (1 : ℂ)] := by
    simpa using H_mulVec_eigen_pos 1
  have hneg : Hblk (-1) *ᵥ ![1, (-1 : ℂ)] = (-I) • ![1, (-1 : ℂ)] := by
    simpa using H_mulVec_eigen_neg 1
  have hI : ∀ r : ℝ, (r : ℂ) ≠ I := by
    intro r hr
    exact I_mul_kappa_notReal 1 (by norm_num) ⟨r, by simpa using hr⟩
  have hI' : ∀ r : ℝ, (r : ℂ) ≠ (-I : ℂ) := by
    intro r hr
    exact neg_I_mul_kappa_notReal 1 (by norm_num) ⟨r, by simpa using hr⟩
  refine ⟨etaP_isHermitian, etaP_admissible, etaP_negIndexOne, etaP_det, etaP_trace,
    hpos, hneg, ?_, hI, hI', Complex.I_im, ?_, Complex.conj_I⟩
  · intro h
    have him := congrArg Complex.im h
    simp [Complex.I_im] at him
    norm_num at him
  · simp [Complex.I_im]

/-- The corrected count, on the same block: the two non-real eigenvalues are conjugates and exactly
one has positive imaginary part, so they form a single pair.  This is the reading under which the
paper's bound survives: at most κ *pairs*, and the bound is attained at κ = 1. -/
theorem corrected_count_pair (κ : ℝ) (hκ : 0 < κ) :
    star (I * (κ : ℂ)) = -(I * (κ : ℂ)) ∧
      0 < (I * (κ : ℂ)).im ∧ (-(I * (κ : ℂ))).im < 0 := by
  refine ⟨I_mul_kappa_conj κ, ?_, ?_⟩
  · rw [I_mul_kappa_im]; exact hκ
  · rw [neg_I_mul_kappa_im]; linarith


/-- For `a ≠ -1` the printed form `diag(1,-1)` is not admissible for the block. -/
theorem etaP_not_admissible_of_ne (a : ℝ) (ha : a ≠ -1) :
    etaP * Hblk a ≠ (Hblk a)ᴴ * etaP := by
  intro h
  exact ha ((etaP_admissible_iff a).mp h)

/-- **The printed κ-count is false**, stated as the refutation of the claim itself: it is not true
that an η-self-adjoint operator whose η has negative index one has at most one non-real eigenvalue
(i.e. that its non-real eigenvalues are all equal). -/
theorem printed_count_claim_false :
    ¬ (∀ (H η : Matrix (Fin 2) (Fin 2) ℂ), η.IsHermitian → η * H = Hᴴ * η → NegIndexOne η →
        ∀ l l' : ℂ, IsNonRealEigenvalue H l → IsNonRealEigenvalue H l' → l = l') := by
  intro hclaim
  obtain ⟨H, η, hHerm, hadm, hneg, h1, h2, hne⟩ := kappa_count_false 1 (by norm_num)
  exact hne (hclaim H η hHerm hadm hneg (I * ((1 : ℝ) : ℂ)) (-(I * ((1 : ℝ) : ℂ))) h1 h2)

/-- **The counterexample in the paper's parametrisation.**  For `a < 0` with `κ = √(-a)` the block
`H = !![0, I; -I*a, 0]` is η-self-adjoint for the Hermitian `η = diag(-κ², 1)`, which has negative
index one (so `κ = 1` in the paper's normalisation) and determinant `-κ²`, negative as a real
number; `H` has the two distinct non-real eigenvalues `± i κ`. -/
theorem kappa_count_false_sqrt (a : ℝ) (ha : a < 0) :
    (etaK (Real.sqrt (-a))).IsHermitian ∧
      etaK (Real.sqrt (-a)) * Hblk a = (Hblk a)ᴴ * etaK (Real.sqrt (-a)) ∧
      NegIndexOne (etaK (Real.sqrt (-a))) ∧
      (etaK (Real.sqrt (-a))).det = -((Real.sqrt (-a) : ℂ) ^ 2) ∧
      IsNonRealEigenvalue (Hblk a) (I * (Real.sqrt (-a) : ℂ)) ∧
      IsNonRealEigenvalue (Hblk a) (-(I * (Real.sqrt (-a) : ℂ))) ∧
      I * (Real.sqrt (-a) : ℂ) ≠ -(I * (Real.sqrt (-a) : ℂ)) := by
  have hna : (0 : ℝ) < -a := neg_pos.mpr ha
  have hκ : 0 < Real.sqrt (-a) := Real.sqrt_pos.mpr hna
  have hsq : -((Real.sqrt (-a)) ^ 2) = a := by
    rw [Real.sq_sqrt (le_of_lt hna)]
    ring
  have hH : Hblk a = Hblk (-((Real.sqrt (-a)) ^ 2)) := by rw [hsq]
  rw [hH]
  exact ⟨etaK_isHermitian _, etaK_admissible _, etaK_negIndexOne _ (ne_of_gt hκ), etaK_det _,
    (two_nonreal_eigenvalues _ hκ).1, (two_nonreal_eigenvalues _ hκ).2.1,
    (two_nonreal_eigenvalues _ hκ).2.2⟩

end KreinKappa


/-! ## Axiom audit -/

#print axioms KreinKappa.I_mul_I_mul
#print axioms KreinKappa.I_mul_mul_I
#print axioms KreinKappa.etaP_isHermitian
#print axioms KreinKappa.etaP_det
#print axioms KreinKappa.etaP_trace
#print axioms KreinKappa.etaP_negIndexOne
#print axioms KreinKappa.etaP_admissible_iff
#print axioms KreinKappa.etaP_admissible
#print axioms KreinKappa.etaP_not_admissible_of_ne
#print axioms KreinKappa.etaK_isHermitian
#print axioms KreinKappa.etaK_det
#print axioms KreinKappa.etaK_admissible
#print axioms KreinKappa.etaK_negIndexOne
#print axioms KreinKappa.H_det
#print axioms KreinKappa.H_trace
#print axioms KreinKappa.H_sq
#print axioms KreinKappa.H_mulVec_eigen_pos
#print axioms KreinKappa.H_mulVec_eigen_neg
#print axioms KreinKappa.H_mulVec_printed_vector
#print axioms KreinKappa.printed_vector_not_eigenvector
#print axioms KreinKappa.H_eigen_classification
#print axioms KreinKappa.eigenvalues_distinct
#print axioms KreinKappa.I_mul_kappa_im
#print axioms KreinKappa.neg_I_mul_kappa_im
#print axioms KreinKappa.I_mul_kappa_notReal
#print axioms KreinKappa.neg_I_mul_kappa_notReal
#print axioms KreinKappa.I_mul_kappa_conj
#print axioms KreinKappa.two_nonreal_eigenvalues
#print axioms KreinKappa.kappa_count_false
#print axioms KreinKappa.kappa_count_false_sqrt
#print axioms KreinKappa.kappa_one_printed
#print axioms KreinKappa.corrected_count_pair
#print axioms KreinKappa.printed_count_claim_false
