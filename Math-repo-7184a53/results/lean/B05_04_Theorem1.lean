import Mathlib

noncomputable section
open Complex

set_option maxHeartbeats 800000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace B0504Abstract

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def Q1 {n : ℕ} (D : Mat n) : Mat n := D
def Q2 {n : ℕ} (D R : Mat n) : Mat n := Complex.I • (R * D)
def H {n : ℕ} (D : Mat n) : Mat n := D * D
def s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
def Qc {n : ℕ} (D R : Mat n) : Mat n := (s2 : ℂ)⁻¹ • (Q1 D + Complex.I • Q2 D R)

lemma hermitian_iff_star {n : ℕ} (A : Mat n) :
    A.IsHermitian ↔ star A = A := by
  unfold Matrix.IsHermitian
  rw [Matrix.star_eq_conjTranspose]

lemma s2_sq : (s2 : ℂ) * s2 = 2 := by
  dsimp [s2]
  norm_cast
  exact Real.mul_self_sqrt (by norm_num)

lemma s2_ne_zero : (s2 : ℂ) ≠ 0 := by
  dsimp [s2]
  have h : Real.sqrt 2 ≠ 0 := by positivity
  exact_mod_cast h

lemma inv_s2_sq : ((s2 : ℂ)⁻¹) * ((s2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have h2 : (s2 : ℂ) * s2 = 2 := s2_sq
  field_simp [s2_ne_zero]
  rw [sq, ← h2]

/-- Abstract finite-dimensional form of B05-04 Theorem 1. -/
theorem theorem1_abstract (n : ℕ) (D R : Mat n)
    (hD : D.IsHermitian) (hR : R.IsHermitian)
    (hR2 : R * R = 1) (hRDR : R * D * R = -D) :
    (Q1 D).IsHermitian ∧ (Q2 D R).IsHermitian ∧
    Qc D R = ((s2 : ℂ)⁻¹) • ((1 - R) * D) ∧
    Q1 D * Q2 D R + Q2 D R * Q1 D = 0 ∧
    Q1 D * Q1 D = H D ∧ Q2 D R * Q2 D R = H D ∧
    (Q1 D * R + R * Q1 D = 0) ∧ (Q2 D R * R + R * Q2 D R = 0) ∧
    (Q1 D * H D = H D * Q1 D) ∧ (Q2 D R * H D = H D * Q2 D R) ∧
    Qc D R * Qc D R = 0 ∧
    (Qc D R * star (Qc D R) + star (Qc D R) * Qc D R = (2 : ℂ) • H D) ∧
    (Qc D R * H D = H D * Qc D R) := by
  have hDs : star D = D := (hermitian_iff_star D).mp hD
  have hRs : star R = R := (hermitian_iff_star R).mp hR
  have hDR : D * R = -(R * D) := by
    calc D * R = (R * R) * (D * R) := by rw [hR2]; simp
      _ = R * (R * D * R) := by noncomm_ring
      _ = R * (-D) := by rw [hRDR]
      _ = -(R * D) := by rw [Matrix.mul_neg]
  have hRD : R * D = -(D * R) := by rw [hDR]; simp
  have hRDsq : R * D * R * D = -(D * D) := by
    rw [show R * D * R * D = (R * D * R) * D by noncomm_ring, hRDR, Matrix.neg_mul]
  have hstarRD : star (R * D) = -(R * D) := by
    rw [star_mul, hDs, hRs, hDR]
  -- Hermitian
  have hQ1H : (Q1 D).IsHermitian := by
    dsimp [Q1]; exact hD
  have hQ2H : (Q2 D R).IsHermitian := by
    rw [hermitian_iff_star]
    dsimp [Q2]
    rw [StarModule.star_smul, Complex.star_def, Complex.conj_I, hstarRD]
    simp only [neg_smul, smul_neg]
    rw [neg_neg]
  -- anticommutator Q1 Q2
  have hanti12 : Q1 D * Q2 D R + Q2 D R * Q1 D = 0 := by
    dsimp [Q1, Q2]
    rw [mul_smul_comm, Matrix.smul_mul, ← smul_add]
    have h0 : D * (R * D) + R * D * D = 0 := by
      rw [show D * (R * D) = (D * R) * D by noncomm_ring, hDR, Matrix.neg_mul]
      simp
    rw [h0, smul_zero]
  -- squares
  have hQ1sq : Q1 D * Q1 D = H D := by dsimp [Q1, H]
  have hQ2sq : Q2 D R * Q2 D R = H D := by
    dsimp [Q2, H]
    rw [Matrix.smul_mul, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul]
    rw [show (R * D) * (R * D) = R * D * R * D by noncomm_ring, hRDsq, neg_neg]
  -- anticommutation with R
  have hanti1R : Q1 D * R + R * Q1 D = 0 := by
    dsimp [Q1]; rw [hDR]; simp
  have hanti2R : Q2 D R * R + R * Q2 D R = 0 := by
    dsimp [Q2]
    rw [Matrix.smul_mul, mul_smul_comm, ← smul_add]
    have h0 : (R * D) * R + R * (R * D) = 0 := by
      have h1 : (R * D) * R = -D := by simpa [Matrix.mul_assoc] using hRDR
      have h2 : R * (R * D) = D := by rw [← Matrix.mul_assoc, hR2, Matrix.one_mul]
      rw [h1, h2]; simp
    rw [h0, smul_zero]
  -- commutation with H
  have hcomm1H : Q1 D * H D = H D * Q1 D := by dsimp [Q1, H]; noncomm_ring
  have hD2R : D * D * R = R * (D * D) := by
    calc D * D * R = D * (D * R) := by noncomm_ring
      _ = D * (-(R * D)) := by rw [hDR]
      _ = -(D * R * D) := by rw [Matrix.mul_neg]; noncomm_ring
      _ = -((-(R * D)) * D) := by rw [hDR]
      _ = R * (D * D) := by rw [Matrix.neg_mul]; noncomm_ring
  have hcomm2H : Q2 D R * H D = H D * Q2 D R := by
    dsimp [Q2, H]
    rw [Matrix.smul_mul, mul_smul_comm]
    congr 1
    calc (R * D) * (D * D) = R * (D * D * D) := by noncomm_ring
      _ = (R * (D * D)) * D := by noncomm_ring
      _ = (D * D * R) * D := by rw [hD2R]
      _ = (D * D) * (R * D) := by noncomm_ring
  -- complex supercharge: form and adjoint
  have hsubmul : (1 - R) * D = D - R * D := by
    rw [Matrix.sub_mul, Matrix.one_mul]
  have hQc_form : Qc D R = ((s2 : ℂ)⁻¹) • ((1 - R) * D) := by
    dsimp [Qc, Q1, Q2]
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, ← sub_eq_add_neg, ← hsubmul]
  have hD1mR : D * (1 - R) = (1 + R) * D := by
    calc D * (1 - R) = D - D * R := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = D + R * D := by rw [hDR, sub_neg_eq_add]
      _ = 1 * D + R * D := by rw [Matrix.one_mul]
      _ = (1 + R) * D := by rw [Matrix.add_mul]
  have hD1pR : D * (1 + R) = (1 - R) * D := by
    calc D * (1 + R) = D + D * R := by rw [Matrix.mul_add, Matrix.mul_one]
      _ = D + -(R * D) := by rw [hDR]
      _ = D - R * D := by rw [sub_eq_add_neg]
      _ = 1 * D - R * D := by rw [Matrix.one_mul]
      _ = (1 - R) * D := by rw [Matrix.sub_mul]
  have hstar1mR : star (1 - R) = 1 - R := by
    rw [star_sub, star_one, hRs]
  have hstarQc : star (Qc D R) =
      ((s2 : ℂ)⁻¹) • ((1 + R) * D) := by
    rw [hQc_form, StarModule.star_smul]
    have hstar_inv : star ((s2 : ℂ)⁻¹) = (s2 : ℂ)⁻¹ := by
      rw [Complex.star_def]
      have hreal : ((s2 : ℂ)⁻¹) = (((s2.re)⁻¹ : ℝ) : ℂ) := by
        dsimp [s2]
        rw [← Complex.ofReal_inv]
      rw [hreal, Complex.conj_ofReal]
    rw [hstar_inv]
    congr 1
    rw [star_mul, hDs, hstar1mR, hD1mR]
  -- Qc^2 = 0
  have hA_sq : ((1 - R) * D) * ((1 - R) * D) = 0 := by
    calc ((1 - R) * D) * ((1 - R) * D)
        = (1 - R) * (D * (1 - R)) * D := by noncomm_ring
      _ = (1 - R) * ((1 + R) * D) * D := by rw [hD1mR]
      _ = ((1 - R) * (1 + R)) * (D * D) := by noncomm_ring
      _ = 0 := by
          have h : (1 - R) * (1 + R) = 0 := by
            calc (1 - R) * (1 + R) = 1 - R * R := by noncomm_ring
              _ = 0 := by rw [hR2]; simp
          rw [h, Matrix.zero_mul]
  have hQc_sq : Qc D R * Qc D R = 0 := by
    rw [hQc_form]
    rw [Matrix.smul_mul, mul_smul_comm, smul_smul, hA_sq, smul_zero]
  -- Qc * star Qc + star Qc * Qc = 2 H
  have hAB : ((1 - R) * D) * ((1 + R) * D) = (2 : ℂ) • ((1 - R) * (D * D)) := by
    calc ((1 - R) * D) * ((1 + R) * D)
        = (1 - R) * (D * (1 + R)) * D := by noncomm_ring
      _ = (1 - R) * ((1 - R) * D) * D := by rw [hD1pR]
      _ = ((1 - R) * (1 - R)) * (D * D) := by noncomm_ring
      _ = (2 : ℂ) • ((1 - R) * (D * D)) := by
          have h : (1 - R) * (1 - R) = (2 : ℂ) • (1 - R) := by
            rw [two_smul]
            calc (1 - R) * (1 - R) = 1 - R - R + R * R := by noncomm_ring
              _ = 1 - R - R + 1 := by rw [hR2]
              _ = (1 - R) + (1 - R) := by abel
          rw [h, Matrix.smul_mul]
  have hBA : ((1 + R) * D) * ((1 - R) * D) = (2 : ℂ) • ((1 + R) * (D * D)) := by
    calc ((1 + R) * D) * ((1 - R) * D)
        = (1 + R) * (D * (1 - R)) * D := by noncomm_ring
      _ = (1 + R) * ((1 + R) * D) * D := by rw [hD1mR]
      _ = ((1 + R) * (1 + R)) * (D * D) := by noncomm_ring
      _ = (2 : ℂ) • ((1 + R) * (D * D)) := by
          have h : (1 + R) * (1 + R) = (2 : ℂ) • (1 + R) := by
            rw [two_smul]
            calc (1 + R) * (1 + R) = 1 + R + R + R * R := by noncomm_ring
              _ = 1 + R + R + 1 := by rw [hR2]
              _ = (1 + R) + (1 + R) := by abel
          rw [h, Matrix.smul_mul]
  have hQc_cross : Qc D R * star (Qc D R) = (1 - R) * (D * D) := by
    rw [hstarQc, hQc_form]
    rw [Matrix.smul_mul, mul_smul_comm, smul_smul, inv_s2_sq, hAB, smul_smul]
    rw [show ((1 / 2 : ℂ) * 2) = 1 by norm_num, one_smul]
  have hQc_cross' : star (Qc D R) * Qc D R = (1 + R) * (D * D) := by
    rw [hstarQc, hQc_form]
    rw [Matrix.smul_mul, mul_smul_comm, smul_smul, inv_s2_sq, hBA, smul_smul]
    rw [show ((1 / 2 : ℂ) * 2) = 1 by norm_num, one_smul]
  have hQc_anti : Qc D R * star (Qc D R) + star (Qc D R) * Qc D R =
      (2 : ℂ) • H D := by
    rw [hQc_cross, hQc_cross']
    dsimp [H]
    rw [← Matrix.add_mul]
    have hsum : (1 - R) + (1 + R) = (2 : ℂ) • (1 : Mat n) := by
      rw [two_smul]
      abel
    rw [hsum, Matrix.smul_mul, Matrix.one_mul]
  -- Qc commutes with H
  have hAD2 : ((1 - R) * (D * D)) = (D * D) * (1 - R) := by
    calc (1 - R) * (D * D) = 1 * (D * D) - R * (D * D) := by rw [Matrix.sub_mul]
      _ = D * D - R * (D * D) := by rw [Matrix.one_mul]
      _ = D * D - D * D * R := by rw [show R * (D * D) = D * D * R from hD2R.symm]
      _ = (D * D) * (1 - R) := by rw [Matrix.mul_sub, Matrix.mul_one]
  have hQc_commH : Qc D R * H D = H D * Qc D R := by
    rw [hQc_form]
    dsimp [H]
    rw [Matrix.smul_mul, mul_smul_comm]
    congr 1
    calc ((1 - R) * D) * (D * D)
        = ((1 - R) * (D * D)) * D := by noncomm_ring
      _ = ((D * D) * (1 - R)) * D := by rw [hAD2]
      _ = (D * D) * ((1 - R) * D) := by noncomm_ring
  exact ⟨hQ1H, hQ2H, hQc_form, hanti12, hQ1sq, hQ2sq, hanti1R, hanti2R, hcomm1H, hcomm2H,
    hQc_sq, hQc_anti, hQc_commH⟩

end B0504Abstract

#print axioms B0504Abstract.theorem1_abstract
