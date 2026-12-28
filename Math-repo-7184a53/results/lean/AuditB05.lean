/-
  AuditB05.lean  --  independent sharpness / boundary audit for the B05-04 block
  (member m4, swarm smy6knuxp, direction d5).

  This file does NOT reprove the headline results of B05-04; it formalises the
  algebraic statements, boundary cases and counterexamples that test the
  hypotheses of those results:

  * `B0504_thm1_*`      : abstract finite-dimensional form of Theorem 1
                          (D self-adjoint, R self-adjoint involution, R D R = -D).
  * `finite_witten_index` and `finite_equivariant_witten_index` :
                          finite-dimensional diagonal/permutation model behind
                          Theorem 2 and Corollary 3: supertrace = 1, and equals
                          the equivariant supertrace = 1.
  * `even_obstruction_abstract` : the linear-algebra mechanism of Proposition 9
                          (an R-fixed vector in a simple nonzero eigenspace of Q^2
                          cannot occur for an R-odd Q).
  * `B0504_truncation_*` : explicit 3-mode truncation (|n| <= 1) computations:
                          - heat supertrace = 1 (Theorem 2 truncation),
                          - equivariant supertrace = 1 (Corollary 3 truncation),
                          - odd deformation by sin x keeps an even zero mode
                            (Theorem 6 truncation) and kernel is exactly 1-dim,
                          - gauge equivalence of Theorem 7(i) FAILS after the
                            symmetric 3-mode truncation: trace of square differs;
                          - non-odd (even) deformation destroys the kernel and
                            changes the index from 1 to 0 (sharpness of Theorem 6).
  * `B0504_selfadjoint_*` : counterexamples showing self-adjointness assumptions
                          in Theorem 1 (R self-adjoint) and Theorem 2 / spectral
                          pairing (D self-adjoint) are necessary.
  * `B0504_c2_vanishes_iff` : Theorem 7(ii) coefficient c2(s)=0 iff s=1, s>0.

  Everything is self-contained (`import Mathlib` only), no forbidden placeholders and no extra axioms.
-/

import Mathlib

set_option maxHeartbeats 800000
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Matrix Complex

noncomputable section

namespace AuditB05

/-! ## 1. Abstract superalgebra: Theorem 1 in finite dimension -/

section AbstractSuperalgebra

variable {n : ℕ} (D R : Matrix (Fin n) (Fin n) ℂ)

/-- Second real supercharge `Q2 = i R D` of Theorem 1. -/
def Q2 : Matrix (Fin n) (Fin n) ℂ := Complex.I • (R * D)

/-- Complex supercharge `Q = (1 - R) D / sqrt 2` of Theorem 1. -/
def Qc : Matrix (Fin n) (Fin n) ℂ := ((Real.sqrt 2 : ℂ)⁻¹) • ((1 - R) * D)

/-- Formal adjoint of `Qc`: `Q* = (1 + R) D / sqrt 2`. -/
def QcStar : Matrix (Fin n) (Fin n) ℂ := ((Real.sqrt 2 : ℂ)⁻¹) • ((1 + R) * D)

lemma DR_of (hR2 : R * R = 1) (hRD : R * D * R = -D) : D * R = -(R * D) := by
  have h : R * D = -D * R := by
    have := congrArg (fun X => X * R) hRD
    simpa [Matrix.mul_assoc, hR2] using this
  rw [h]; simp

/-- `Q2` is self-adjoint whenever `D`, `R` are self-adjoint, `R^2 = 1`, `R D R = -D`. -/
lemma Q2_hermitian (hD : D.conjTranspose = D) (hR : R.conjTranspose = R)
    (hR2 : R * R = 1) (hRD : R * D * R = -D) :
    (Q2 D R).conjTranspose = Q2 D R := by
  have hDR := DR_of D R hR2 hRD
  simp [Q2, hD, hR, hDR, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul]

/-- `R D + D R = 0`. -/
lemma R_Q1_anticomm (hR2 : R * R = 1) (hRD : R * D * R = -D) :
    R * D + D * R = 0 := by
  have hDR := DR_of D R hR2 hRD
  rw [hDR]; simp

/-- `{Q1, Q2} = D Q2 + Q2 D = 0`. -/
lemma Q1_Q2_anticomm (hR2 : R * R = 1) (hRD : R * D * R = -D) :
    D * (Q2 D R) + (Q2 D R) * D = 0 := by
  have hDR := DR_of D R hR2 hRD
  unfold Q2
  rw [Matrix.mul_smul, Matrix.smul_mul]
  have h : D * (R * D) = -((R * D) * D) := by
    rw [← Matrix.mul_assoc, hDR, Matrix.neg_mul]
  rw [h]
  simp

/-- `Q2^2 = D^2 = H`. -/
lemma Q2_sq (hR2 : R * R = 1) (hRD : R * D * R = -D) :
    (Q2 D R) * (Q2 D R) = D * D := by
  unfold Q2
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
  rw [show (R * D) * (R * D) = (R * D * R) * D from (Matrix.mul_assoc (R * D) R D).symm]
  rw [hRD]
  simp

/-- `{Q2, R} = 0`. -/
lemma R_Q2_anticomm (hR2 : R * R = 1) (hRD : R * D * R = -D) :
    R * (Q2 D R) + (Q2 D R) * R = 0 := by
  unfold Q2
  rw [Matrix.mul_smul, Matrix.smul_mul]
  have h1 : R * (R * D) = D := by rw [← Matrix.mul_assoc, hR2, Matrix.one_mul]
  have h2 : (R * D) * R = -D := hRD
  rw [h1, h2]
  simp

/-- `(1 - R) D = D (1 + R)`. -/
lemma D_one_sub_R (hR2 : R * R = 1) (hRD : R * D * R = -D) :
    (1 - R) * D = D * (1 + R) := by
  have hDR := DR_of D R hR2 hRD
  rw [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hDR]
  abel

/-- `D (1 - R) = (1 + R) D`. -/
lemma D_mul_one_sub_R (hR2 : R * R = 1) (hRD : R * D * R = -D) :
    D * (1 - R) = (1 + R) * D := by
  have hDR := DR_of D R hR2 hRD
  rw [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hDR]
  abel

lemma one_sub_R_sq (hR2 : R * R = 1) :
    (1 - R) * (1 - R) = (2 : ℂ) • (1 - R) := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, hR2, two_smul]
  abel

lemma one_add_R_sq (hR2 : R * R = 1) :
    (1 + R) * (1 + R) = (2 : ℂ) • (1 + R) := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, hR2, two_smul]
  abel

lemma one_sub_R_mul_one_add_R (hR2 : R * R = 1) :
    (1 - R) * (1 + R) = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hR2]
  abel

/-- `Q^2 = 0`. -/
lemma Qc_sq (hR2 : R * R = 1) (hRD : R * D * R = -D) :
    (Qc D R) * (Qc D R) = 0 := by
  unfold Qc
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h2 := D_mul_one_sub_R D R hR2 hRD
  have hsub := one_sub_R_mul_one_add_R R hR2
  have hAA : ((1 - R) * D) * ((1 - R) * D) = 0 := by
    calc ((1 - R) * D) * ((1 - R) * D)
        = (1 - R) * (D * ((1 - R) * D)) := by rw [Matrix.mul_assoc]
      _ = (1 - R) * ((D * (1 - R)) * D) := by rw [← Matrix.mul_assoc D (1 - R) D]
      _ = (1 - R) * (((1 + R) * D) * D) := by rw [h2]
      _ = ((1 - R) * (1 + R)) * (D * D) := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [hsub]; simp
  rw [hAA]
  simp

/-- The formal adjoint as an explicit matrix: `Q* = (1 + R) D / sqrt 2`. -/
lemma Qc_conjTranspose (hD : D.conjTranspose = D) (hR : R.conjTranspose = R)
    (hR2 : R * R = 1) (hRD : R * D * R = -D) :
    (Qc D R).conjTranspose = QcStar D R := by
  unfold Qc QcStar
  have h1 : ((1 - R) * D).conjTranspose = D * (1 - R) := by
    simp [Matrix.conjTranspose_mul, hD, hR]
  have h2 : D * (1 - R) = (1 + R) * D := D_mul_one_sub_R D R hR2 hRD
  rw [Matrix.conjTranspose_smul, h1, h2]
  congr 1
  simp

/-- Scalar bookkeeping: `(1/2) • (2 • X) = X` for a complex matrix `X`. -/
lemma half_smul_two_smul {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    ((2 : ℂ)⁻¹) • ((2 : ℂ) • X) = X := by
  rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← map_mul]
  norm_num

/-- `{Q, Q*} = Q Q* + Q* Q = 2H = 2 D^2`. -/
lemma Qc_anticomm (hR2 : R * R = 1) (hRD : R * D * R = -D) :
    (Qc D R) * (QcStar D R) + (QcStar D R) * (Qc D R) = (2 : ℂ) • (D * D) := by
  have hsqrt : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = ((2 : ℂ)⁻¹) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hA : ((1 - R) * D) * ((1 + R) * D) = (1 - R) * (1 - R) * (D * D) := by
    have h := D_one_sub_R D R hR2 hRD
    calc ((1 - R) * D) * ((1 + R) * D)
        = (1 - R) * (D * ((1 + R) * D)) := by rw [Matrix.mul_assoc]
      _ = (1 - R) * (((1 - R) * D) * D) := by rw [← Matrix.mul_assoc D (1 + R) D, h]
      _ = (1 - R) * (1 - R) * (D * D) := by simp [Matrix.mul_assoc]
  have hB : ((1 + R) * D) * ((1 - R) * D) = (1 + R) * (1 + R) * (D * D) := by
    have h := D_mul_one_sub_R D R hR2 hRD
    calc ((1 + R) * D) * ((1 - R) * D)
        = (1 + R) * (D * ((1 - R) * D)) := by rw [Matrix.mul_assoc]
      _ = (1 + R) * (((1 + R) * D) * D) := by rw [← Matrix.mul_assoc D (1 - R) D, h]
      _ = (1 + R) * (1 + R) * (D * D) := by simp [Matrix.mul_assoc]
  unfold Qc QcStar
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul]
  rw [smul_smul, smul_smul, hsqrt, hA, hB, one_sub_R_sq R hR2, one_add_R_sq R hR2]
  simp only [Matrix.smul_mul]
  rw [half_smul_two_smul ((1 - R) * (D * D)), half_smul_two_smul ((1 + R) * (D * D))]
  rw [← Matrix.add_mul]
  have hsum : (1 - R) + (1 + R) = (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [two_smul]
    abel
  rw [hsum, Matrix.smul_mul]
  simp

/-- `[Q, H] = 0` where `H = D^2` (i.e. `Qc D^2 = D^2 Qc`). -/
lemma Qc_comm_H (hR2 : R * R = 1) (hRD : R * D * R = -D) :
    (Qc D R) * (D * D) = (D * D) * (Qc D R) := by
  have hD1 : D * (1 - R) = (1 + R) * D := D_mul_one_sub_R D R hR2 hRD
  have hD2 : D * (1 + R) = (1 - R) * D := (D_one_sub_R D R hR2 hRD).symm
  have hcomm : (D * D) * (1 - R) = (1 - R) * (D * D) := by
    calc (D * D) * (1 - R) = D * (D * (1 - R)) := Matrix.mul_assoc D D (1 - R)
      _ = D * ((1 + R) * D) := by rw [hD1]
      _ = (D * (1 + R)) * D := (Matrix.mul_assoc D (1 + R) D).symm
      _ = ((1 - R) * D) * D := by rw [hD2]
      _ = (1 - R) * (D * D) := Matrix.mul_assoc (1 - R) D D
  unfold Qc
  rw [Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  calc ((1 - R) * D) * (D * D) = (1 - R) * (D * (D * D)) := by rw [Matrix.mul_assoc]
    _ = (1 - R) * ((D * D) * D) := by rw [Matrix.mul_assoc D D D]
    _ = ((1 - R) * (D * D)) * D := (Matrix.mul_assoc (1 - R) (D * D) D).symm
    _ = ((D * D) * (1 - R)) * D := by rw [hcomm]
    _ = (D * D) * ((1 - R) * D) := Matrix.mul_assoc (D * D) (1 - R) D


/-- Theorem 2 parity pairing (abstract): if `D v = lam v`, then
`D (R v) = (-lam) (R v)`; nonzero eigenvalues pair with opposite parity. -/
lemma odd_symmetry_eigen_pair (hR2 : R * R = 1) (hRD : R * D * R = -D)
    (v : Fin n → ℂ) (lam : ℂ) (hv : D *ᵥ v = lam • v) :
    D *ᵥ (R *ᵥ v) = (-lam) • (R *ᵥ v) := by
  have hDR := DR_of D R hR2 hRD
  calc D *ᵥ (R *ᵥ v) = (D * R) *ᵥ v := Matrix.mulVec_mulVec v D R
    _ = (-(R * D)) *ᵥ v := by rw [hDR]
    _ = -(R *ᵥ (D *ᵥ v)) := by rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec]
    _ = -(R *ᵥ (lam • v)) := by rw [hv]
    _ = -(lam • (R *ᵥ v)) := by rw [Matrix.mulVec_smul]
    _ = (-lam) • (R *ᵥ v) := by rw [neg_smul]

/-- Theorem 6 algebra (abstract): an odd deformation `D -> D + M`
(`M` self-adjoint, `R M R = -M`) remains `R`-odd, so the whole Theorem 1
superalgebra applies with `D + M` in place of `D`. -/
lemma odd_deformation_algebra {n : ℕ} (D M R : Matrix (Fin n) (Fin n) ℂ)
    (hD : D.conjTranspose = D) (hM : M.conjTranspose = M)
    (hR : R.conjTranspose = R) (hR2 : R * R = 1)
    (hRD : R * D * R = -D) (hRM : R * M * R = -M) :
    (D + M).conjTranspose = D + M ∧
      R * (D + M) * R = -(D + M) ∧
      (Q2 (D + M) R).conjTranspose = Q2 (D + M) R ∧
      (Qc (D + M) R) * (Qc (D + M) R) = 0 ∧
      (Qc (D + M) R) * (QcStar (D + M) R) + (QcStar (D + M) R) * (Qc (D + M) R)
        = (2 : ℂ) • ((D + M) * (D + M)) := by
  have hsum : (D + M).conjTranspose = D + M := by
    rw [Matrix.conjTranspose_add, hD, hM]
  have hodd : R * (D + M) * R = -(D + M) := by
    rw [Matrix.mul_add, Matrix.add_mul, hRD, hRM]
    abel
  refine ⟨hsum, hodd, ?_, ?_, ?_⟩
  · exact Q2_hermitian (D + M) R hsum hR hR2 hodd
  · exact Qc_sq (D + M) R hR2 hodd
  · exact Qc_anticomm (D + M) R hR2 hodd


end AbstractSuperalgebra

/-! ## 2. Finite-dimensional parity pairing / Witten index (Theorem 2, Corollary 3) -/

section FiniteWittenIndex

/-- Permutation matrix of the involution `r`: `P_{ij} = 1` if `i = r j`. -/
def permMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if i = r j then 1 else 0

lemma trace_perm_mul_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ι) (f : ι → ℂ) :
    (permMatrix r * Matrix.diagonal f).trace = ∑ i, if i = r i then f i else 0 := by
  simp [Matrix.trace, Matrix.diagonal, permMatrix, Matrix.mul_apply]

lemma trace_perm_mul_diag_mul_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ι) (u f : ι → ℂ) :
    (permMatrix r * Matrix.diagonal u * Matrix.diagonal f).trace
      = ∑ i, if i = r i then u i * f i else 0 := by
  rw [Matrix.mul_assoc, diagonal_mul_diagonal]
  exact trace_perm_mul_diag r (fun i => u i * f i)

lemma sum_fixed_i0 {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ι} {i0 : ι}
    (hfix : ∀ i, r i = i → i = i0) (hr0 : r i0 = i0) (f : ι → ℂ) (h0 : f i0 = 1) :
    (∑ i, if i = r i then f i else 0) = 1 := by
  rw [Finset.sum_eq_single i0]
  · rw [if_pos hr0.symm]
    exact h0
  · intro i _ hi
    have hri : r i ≠ i := fun h => hi (hfix i h)
    rw [if_neg (by intro h; exact hri h.symm)]
  · intro h; simp at h

/-- If `r` is an involution with unique fixed point `i0` and `μ (r i) = - μ i`, then
the finite-dimensional `R`-weighted heat trace is `1` (Theorem 2 finite-dimensional form). -/
theorem finite_witten_index {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ι) (μ : ι → ℂ) (β : ℝ) (i0 : ι)
    (hr0 : r i0 = i0)
    (hfix : ∀ i, r i = i → i = i0)
    (hμ0 : μ i0 = 0)
    (_hanti : ∀ i, μ (r i) = - μ i) :
    (permMatrix r * Matrix.diagonal (fun i => Complex.exp (-(β:ℂ) * (μ i)^2))).trace = 1 := by
  rw [trace_perm_mul_diag]
  apply sum_fixed_i0 hfix hr0
  simp [hμ0]

/-- Equivariant version: `Tr(R U_θ e^{-β H}) = 1` (Corollary 3 finite-dimensional form),
where `u i = e^{i θ_i}` is a diagonal unitary with `u i0 = 1`. -/
theorem finite_equivariant_witten_index {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ι) (μ u : ι → ℂ) (β : ℝ) (i0 : ι)
    (hr0 : r i0 = i0)
    (hfix : ∀ i, r i = i → i = i0)
    (hμ0 : μ i0 = 0) (hu0 : u i0 = 1)
    (_hanti : ∀ i, μ (r i) = - μ i) :
    (permMatrix r * Matrix.diagonal u *
      Matrix.diagonal (fun i => Complex.exp (-(β:ℂ) * (μ i)^2))).trace = 1 := by
  rw [trace_perm_mul_diag_mul_diag]
  apply sum_fixed_i0 hfix hr0
  simp [hμ0, hu0]

end FiniteWittenIndex

/-! ## 3. Abstract even-cycle obstruction mechanism (Proposition 9) -/

section EvenObstruction

/-- Linear-algebra mechanism of Proposition 9: if `v` is a nonzero `R`-fixed vector
with `A v = lam v`, `lam ≠ 0`, the `lam`-eigenspace of `A` is spanned by `v`, and
`Q^2 = A`, `R Q R = -Q`, then no such `Q` exists (self-adjointness is not even needed). -/
lemma even_obstruction_abstract {n : ℕ} (A Q R : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ)
    (hv : v ≠ 0) (lam : ℂ) (hlam : lam ≠ 0)
    (hQ2 : Q * Q = A) (hRQR : R * Q * R = -Q)
    (hRv : R *ᵥ v = v) (hAv : A *ᵥ v = lam • v)
    (hsimple : ∀ w : Fin n → ℂ, A *ᵥ w = lam • w → ∃ c : ℂ, w = c • v) : False := by
  have hAQ : A * Q = Q * A := by
    calc A * Q = (Q * Q) * Q := by rw [hQ2]
      _ = Q * (Q * Q) := Matrix.mul_assoc Q Q Q
      _ = Q * A := by rw [hQ2]
  have hAQeig : A *ᵥ (Q *ᵥ v) = lam • (Q *ᵥ v) := by
    calc A *ᵥ (Q *ᵥ v) = (A * Q) *ᵥ v := Matrix.mulVec_mulVec v A Q
      _ = (Q * A) *ᵥ v := by rw [hAQ]
      _ = Q *ᵥ (A *ᵥ v) := (Matrix.mulVec_mulVec v Q A).symm
      _ = Q *ᵥ (lam • v) := by rw [hAv]
      _ = lam • (Q *ᵥ v) := Matrix.mulVec_smul Q lam v
  obtain ⟨c, hc⟩ := hsimple (Q *ᵥ v) hAQeig
  have hL : (R * Q * R) *ᵥ v = R *ᵥ (Q *ᵥ v) := by
    calc (R * Q * R) *ᵥ v = (R * Q) *ᵥ (R *ᵥ v) := (Matrix.mulVec_mulVec v (R * Q) R).symm
      _ = (R * Q) *ᵥ v := by rw [hRv]
      _ = R *ᵥ (Q *ᵥ v) := (Matrix.mulVec_mulVec v R Q).symm
  have h2 : (R * Q * R) *ᵥ v = -(c • v) := by
    rw [hRQR, Matrix.neg_mulVec, hc]
  have hcvv : c • v = -(c • v) := by
    rw [hL, hc, Matrix.mulVec_smul, hRv] at h2
    exact h2
  have hex : ∃ i, v i ≠ 0 := by
    by_contra h
    apply hv
    ext i
    by_contra hi
    exact h ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hex
  have hcoef : c * v i = -(c * v i) := by
    have := congrFun hcvv i
    simpa [Pi.smul_apply, smul_eq_mul] using this
  have hc0 : c = 0 := by
    have h2c : (2 : ℂ) * (c * v i) = 0 := by linear_combination hcoef
    have hcv0 : c * v i = 0 := by
      rcases mul_eq_zero.mp h2c with h2 | h
      · norm_num at h2
      · exact h
    exact (mul_eq_zero.mp hcv0).resolve_right hi
  have hQv : Q *ᵥ v = 0 := by rw [hc, hc0, zero_smul]
  have hAv0 : A *ᵥ v = 0 := by
    calc A *ᵥ v = (Q * Q) *ᵥ v := by rw [hQ2]
      _ = Q *ᵥ (Q *ᵥ v) := (Matrix.mulVec_mulVec v Q Q).symm
      _ = 0 := by rw [hQv, Matrix.mulVec_zero]
  have hlamv : lam • v = 0 := by rw [← hAv, hAv0]
  have : lam * v i = 0 := by
    have := congrFun hlamv i
    simpa [Pi.smul_apply, smul_eq_mul] using this
  exact (mul_eq_zero.mp this).elim (fun h => hlam h) (fun h => hi h)

/-- Concrete `N = 2` even-cycle obstruction at `s = 1`: `L_2` in the Fourier basis is
`diag(0,4)`, the mode `k = 1 = N/2` is `R`-fixed, and no `Q` (even non-self-adjoint)
satisfies `Q^2 = L_2`, `R Q R = -Q`. -/
theorem even_cycle_N2_obstruction (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (hQ2 : Q * Q = !![0, 0; 0, 4]) (hRQR : (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) * Q * 1 = -Q) :
    False := by
  have hR : (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hR] at hRQR
  have hQeq : Q = -Q := by simpa using hRQR
  have hQzero : Q = 0 := by
    ext i j
    have hij := congrFun (congrFun hQeq i) j
    simp only [Matrix.neg_apply] at hij
    have h2 : (2 : ℂ) * Q i j = 0 := by linear_combination hij
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [hQzero] at hQ2
  have hzero : (!![0, 0; 0, 4] : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by simpa using hQ2.symm
  have h := congrFun (congrFun hzero 1) 1
  simp at h


end EvenObstruction

/-! ## 4. Explicit three-mode truncation of the circle model (modes `-1, 0, 1`)

In the ordered basis `(e_{-1}, e_0, e_1)`:
* `D3 = diag(-1, 0, 1)` is the `s = 1` Dirac operator `D_1`;
* `R3` swaps `e_{-1}` and `e_1`, fixes `e_0`;
* `Msin3` is the multiplication by `sin x` compressed to these three modes;
* `Qsin3 = D3 + Msin3` is the odd deformation `Q_{1,1,f}` with `f = sin x`.
-/

section ThreeModeModel

def D3 : Matrix (Fin 3) (Fin 3) ℂ := !![ -1, 0, 0; 0, 0, 0; 0, 0, 1 ]
def R3 : Matrix (Fin 3) (Fin 3) ℂ := !![ 0, 0, 1; 0, 1, 0; 1, 0, 0 ]
def Msin3 : Matrix (Fin 3) (Fin 3) ℂ := !![ 0, I/2, 0; -I/2, 0, I/2; 0, -I/2, 0 ]
def Qsin3 : Matrix (Fin 3) (Fin 3) ℂ := D3 + Msin3
def v0 : Fin 3 → ℂ := ![ I/2, 1, I/2 ]
def heat3 (β : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![ Complex.exp (-(β:ℂ)), 0, 0; 0, 1, 0; 0, 0, Complex.exp (-(β:ℂ)) ]
def rot3 (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![ Complex.exp (-(θ:ℂ) * I), 0, 0; 0, 1, 0; 0, 0, Complex.exp ((θ:ℂ) * I) ]

lemma D3_hermitian : D3.conjTranspose = D3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [D3]

lemma R3_hermitian : R3.conjTranspose = R3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [R3]

lemma R3_sq : R3 * R3 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [R3, Matrix.mul_apply, Fin.sum_univ_three]

lemma R3_D3_R3 : R3 * D3 * R3 = -D3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [R3, D3, Matrix.mul_apply, Fin.sum_univ_three]

lemma Msin3_hermitian : Msin3.conjTranspose = Msin3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Msin3]

lemma R3_Msin3_R3 : R3 * Msin3 * R3 = -Msin3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [R3, Msin3, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma Qsin3_hermitian : Qsin3.conjTranspose = Qsin3 := by
  simp [Qsin3, D3_hermitian, Msin3_hermitian, Matrix.conjTranspose_add]

lemma R3_Qsin3_R3 : R3 * Qsin3 * R3 = -Qsin3 := by
  simp only [Qsin3, Matrix.mul_add, Matrix.add_mul, R3_D3_R3, R3_Msin3_R3]
  abel

/-- The explicit even zero mode of the truncated odd deformation `D_1 + sin x`. -/
lemma Qsin3_v0_zero : Qsin3 *ᵥ v0 = 0 := by
  ext i; fin_cases i <;>
    simp [Qsin3, D3, Msin3, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    norm_num [Complex.ext_iff]

lemma R3_v0_fixed : R3 *ᵥ v0 = v0 := by
  ext i; fin_cases i <;> simp [R3, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Kernel of the truncated odd deformation is exactly the line of the even zero mode. -/
lemma Qsin3_ker_eq_span : ∀ v : Fin 3 → ℂ, Qsin3 *ᵥ v = 0 → ∃ c : ℂ, v = c • v0 := by
  intro v hv
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  have h2 := congrFun hv 2
  simp [Qsin3, D3, Msin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
  have hv0 : v 0 = (I/2) * v 1 := by linear_combination -h0
  have hv2 : v 2 = (I/2) * v 1 := by linear_combination h2
  refine ⟨v 1, ?_⟩
  ext i; fin_cases i
  · simp [v0, hv0, mul_comm]
  · simp [v0]
  · simp [v0, hv2, mul_comm]

/-- Truncated Theorem 2: the `R`-weighted heat trace equals 1 for all `β`. -/
theorem B0504_trunc_heat_trace (β : ℝ) : (R3 * heat3 β).trace = 1 := by
  simp [R3, heat3, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]

/-- Truncated Corollary 3: the equivariant `R U_θ`-weighted heat trace equals 1. -/
theorem B0504_trunc_equivariant_trace (β θ : ℝ) :
    (R3 * rot3 θ * heat3 β).trace = 1 := by
  simp [R3, rot3, heat3, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]

/-- The non-odd perturbation `Q = D_1 + (1/2) I` (i.e. `f = 1/2`, not odd) is invertible:
`det = -3/8`. Hence the kernel and the graded index jump from `1` to `0`. -/
def Qhalf : Matrix (Fin 3) (Fin 3) ℂ := D3 + (1/2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)

lemma Qhalf_det : Qhalf.det = -3/8 := by
  simp [Qhalf, D3, Matrix.det_fin_three]
  norm_num

lemma Qhalf_ker_trivial : ∀ v : Fin 3 → ℂ, Qhalf *ᵥ v = 0 → v = 0 := by
  intro v hv
  apply Matrix.eq_zero_of_mulVec_eq_zero
  · rw [Qhalf_det]; norm_num
  · exact hv

/-- Trace invariance under conjugation by a matrix with `Uᴴ U = 1`. -/
lemma trace_conj3 (U A : Matrix (Fin 3) (Fin 3) ℂ) (h : U.conjTranspose * U = 1) :
    (U.conjTranspose * A * U).trace = A.trace := by
  have hUU : U * U.conjTranspose = 1 := mul_eq_one_comm.mp h
  calc (U.conjTranspose * A * U).trace
      = (U * (U.conjTranspose * A)).trace := by
          rw [show U.conjTranspose * A * U = (U.conjTranspose * A) * U from rfl]
          exact Matrix.trace_mul_comm (U.conjTranspose * A) U
    _ = ((U * U.conjTranspose) * A).trace := by simp only [Matrix.mul_assoc]
    _ = A.trace := by rw [hUU]; simp

lemma Qsin3_sq_trace : (Qsin3 * Qsin3).trace = 3 := by
  simp [Qsin3, D3, Msin3, Matrix.trace, Fin.sum_univ_three]
  norm_num [Complex.ext_iff]

lemma D3_sq_trace : (D3 * D3).trace = 2 := by
  simp [D3, Matrix.trace, Fin.sum_univ_three]
  norm_num

/-- Sharpness of Theorem 7(i) under finite truncation: the gauge-transformed operator
`e^{iφ} D e^{-iφ}` (`φ = cos x`, `f = sin x`) truncated to modes `|n| <= 1` is NOT
unitarily equivalent to the truncated `D_1`, because `Tr(Q^2) = 3 ≠ 2 = Tr(D_1^2)`. -/
theorem B0504_truncation_breaks_gauge :
    ¬ ∃ U : Matrix (Fin 3) (Fin 3) ℂ,
      U.conjTranspose * U = 1 ∧ U.conjTranspose * Qsin3 * U = D3 := by
  rintro ⟨U, hU, hEq⟩
  have hUU : U * U.conjTranspose = 1 := mul_eq_one_comm.mp hU
  have htr : (Qsin3 * Qsin3).trace = (D3 * D3).trace := by
    have h1 : D3 * D3 = U.conjTranspose * (Qsin3 * Qsin3) * U := by
      rw [← hEq]
      calc (U.conjTranspose * Qsin3 * U) * (U.conjTranspose * Qsin3 * U)
          = U.conjTranspose * Qsin3 * (U * U.conjTranspose) * Qsin3 * U := by
              simp [Matrix.mul_assoc]
        _ = U.conjTranspose * Qsin3 * Qsin3 * U := by rw [hUU]; simp
        _ = U.conjTranspose * (Qsin3 * Qsin3) * U := by simp [Matrix.mul_assoc]
    rw [h1, trace_conj3 U (Qsin3 * Qsin3) hU]
  rw [Qsin3_sq_trace, D3_sq_trace] at htr
  norm_num at htr

/-- Odd-cycle boundary check (`N = 3`, `s = 1`): in the Fourier modes `(e_2, e_0, e_1)`
the cycle Laplacian is `diag(3,0,3)` and `Q3 = diag(sqrt 3, 0, -sqrt 3)` is a
self-adjoint `R3`-odd square root of it. Compare `even_cycle_N2_obstruction`. -/
theorem odd_cycle_N3_instance :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℂ,
      Q.conjTranspose = Q ∧ Q * Q = !![3, 0, 0; 0, 0, 0; 0, 0, 3] ∧
        R3 * Q * R3 = -Q := by
  let Q : Matrix (Fin 3) (Fin 3) ℂ :=
    !![(Real.sqrt 3 : ℂ), 0, 0; 0, 0, 0; 0, 0, -(Real.sqrt 3 : ℂ)]
  refine ⟨Q, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num [Complex.ext_iff]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, R3, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

end ThreeModeModel

/-! ## 5. Self-adjointness hypotheses are necessary

* Without self-adjointness of `D`, the spectral pairing and the supertrace identity
  `Tr(R e^{-β D^2}) = 1` fail: `D = [[0,1],[0,0]]` is nilpotent, `R = diag(1,-1)`
  gives `R D R = -D`, the kernel is purely even (index 1), yet `Tr(R) = 0`.
* Without self-adjointness of `R`, the Theorem 1 statement that `Q2 = i R D` is
  self-adjoint fails: `D = diag(1,-1)`, `R = [[0,2],[1/2,0]]` has `R^2 = 1`, `R D R = -D`.
-/

section SelfAdjointness

def R2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
def A2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

lemma R2_sq : R2 * R2 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [R2]
lemma R2_hermitian : R2.conjTranspose = R2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [R2]
lemma R2_A2_R2 : R2 * A2 * R2 = -A2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [R2, A2, Matrix.mul_apply, Fin.sum_univ_two]
lemma A2_sq_zero : A2 * A2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [A2, Matrix.mul_apply, Fin.sum_univ_two]
lemma A2_not_hermitian : A2.conjTranspose ≠ A2 := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [A2] at this
lemma A2_ker_span : ∀ v : Fin 2 → ℂ, A2 *ᵥ v = 0 → ∃ c : ℂ, v = c • ![1, 0] := by
  intro v hv
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  simp [A2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  refine ⟨v 0, ?_⟩
  ext i; fin_cases i <;> simp [h0]
lemma R2_fix_e0 : R2 *ᵥ ![1, 0] = ![1, 0] := by
  ext i; fin_cases i <;> simp [R2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
lemma R2_trace_zero : R2.trace = 0 := by
  simp [R2, Matrix.trace, Fin.sum_univ_two]

/-- Supertrace cancellation fails without self-adjointness of `D`:
`A2` is nilpotent, so `e^{-β A2^2} = 1` in the finite model and `Tr(R2 · 1) = 0`,
while `ker A2 = ℂ e_0` is purely even (graded index 1). -/
theorem B0504_selfadjoint_needed_supertrace :
    A2.conjTranspose ≠ A2 ∧ R2 * A2 * R2 = -A2 ∧ R2 * R2 = 1 ∧
      R2.conjTranspose = R2 ∧ R2.trace = 0 ∧
      (∀ v : Fin 2 → ℂ, A2 *ᵥ v = 0 → ∃ c : ℂ, v = c • ![1, 0]) :=
  ⟨A2_not_hermitian, R2_A2_R2, R2_sq, R2_hermitian, R2_trace_zero, A2_ker_span⟩

def Rbad : Matrix (Fin 2) (Fin 2) ℂ := !![0, 2; 1/2, 0]
def D2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

lemma Rbad_sq : Rbad * Rbad = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Rbad, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
lemma Rbad_D2_Rbad : Rbad * D2 * Rbad = -D2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Rbad, D2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
lemma Rbad_not_hermitian : Rbad.conjTranspose ≠ Rbad := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [Rbad] at this
  norm_num at this
lemma D2_hermitian : D2.conjTranspose = D2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [D2]

/-- Theorem 1 fails without self-adjointness of `R`: `D2` and `Rbad` satisfy all other
hypotheses (`D` self-adjoint, `R^2 = 1`, `R D R = -D`), but `Q2 = i Rbad D2` is not
self-adjoint. -/
theorem B0504_selfadjoint_R_needed :
    D2.conjTranspose = D2 ∧ Rbad * Rbad = 1 ∧ Rbad * D2 * Rbad = -D2 ∧
      Rbad.conjTranspose ≠ Rbad ∧
      (Complex.I • (Rbad * D2)).conjTranspose ≠ Complex.I • (Rbad * D2) := by
  refine ⟨D2_hermitian, Rbad_sq, Rbad_D2_Rbad, Rbad_not_hermitian, ?_⟩
  intro h
  have := congrFun (congrFun h 0) 1
  simp [Rbad, D2, Matrix.mul_apply, Fin.sum_univ_two] at this
  norm_num at this

end SelfAdjointness

/-! ## 6. Theorem 7(ii): the second-order coefficient vanishes iff `s = 1` -/

section C2Coefficient

/-- For `s > 0`, `c_2(s) = (2^s - 2)/(2(2^s - 1))` vanishes if and only if `s = 1`. -/
theorem B0504_c2_vanishes_iff (s : ℝ) (hs : 0 < s) :
    ((2:ℝ) ^ s - 2) / (2 * ((2:ℝ) ^ s - 1)) = 0 ↔ s = 1 := by
  have hden : (2:ℝ)^s - 1 ≠ 0 := by
    have hlt : (2:ℝ) ^ (0:ℝ) < (2:ℝ) ^ s :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hs
    rw [Real.rpow_zero] at hlt
    linarith
  constructor
  · intro h
    have hnum : (2:ℝ)^s - 2 = 0 := by
      field_simp at h
      simpa using h
    have h' : (2:ℝ)^s = 2 := by linarith
    have h'' : (2:ℝ)^s = (2:ℝ) ^ (1:ℝ) := by rwa [Real.rpow_one]
    exact (Real.rpow_right_inj (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≠ 1)).mp h''
  · rintro rfl
    rw [Real.rpow_one]
    norm_num

end C2Coefficient

end AuditB05

/-! ## Axiom audit (`#print axioms`) -/

#print axioms AuditB05.Q2_hermitian
#print axioms AuditB05.odd_symmetry_eigen_pair
#print axioms AuditB05.odd_deformation_algebra
#print axioms AuditB05.R_Q1_anticomm
#print axioms AuditB05.Q1_Q2_anticomm
#print axioms AuditB05.Q2_sq
#print axioms AuditB05.R_Q2_anticomm
#print axioms AuditB05.Qc_sq
#print axioms AuditB05.Qc_conjTranspose
#print axioms AuditB05.Qc_anticomm
#print axioms AuditB05.Qc_comm_H
#print axioms AuditB05.finite_witten_index
#print axioms AuditB05.finite_equivariant_witten_index
#print axioms AuditB05.even_obstruction_abstract
#print axioms AuditB05.even_cycle_N2_obstruction
#print axioms AuditB05.odd_cycle_N3_instance
#print axioms AuditB05.B0504_trunc_heat_trace
#print axioms AuditB05.B0504_trunc_equivariant_trace
#print axioms AuditB05.Qsin3_ker_eq_span
#print axioms AuditB05.Qhalf_det
#print axioms AuditB05.Qhalf_ker_trivial
#print axioms AuditB05.B0504_truncation_breaks_gauge
#print axioms AuditB05.B0504_selfadjoint_needed_supertrace
#print axioms AuditB05.B0504_selfadjoint_R_needed
#print axioms AuditB05.B0504_c2_vanishes_iff
