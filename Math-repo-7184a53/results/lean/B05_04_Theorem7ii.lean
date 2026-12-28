/-
  B05_04 Theorem 7(ii): finite Kato second-order computation on modes -2..2.

  We model the five Fourier modes e_{-2},...,e_2, with D_s = diag(sgn(n)|n|^s),
  multiplication by sin x truncated to these modes, and compute the second-order
  Kato effective operator on P = span{e_{-1},e_1}. It equals
  c_2(s) P with c_2(s) = (2^s - 2)/(2(2^s - 1)); c_2(s)=0 iff s=1.
-/
import Mathlib

noncomputable section
open Complex Real Matrix

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace B0504Kato

abbrev M5 := Matrix (Fin 5) (Fin 5) ℂ

/-- Multiplication by `sin x` on the five Fourier modes `e_{-2},...,e_2`. -/
def Smat : M5 := fun i j =>
  if i.val = j.val + 1 then (2 * Complex.I)⁻¹
  else if i.val + 1 = j.val then -((2 * Complex.I)⁻¹)
  else 0

/-- The diagonal operator `D_s` on modes `-2,...,2` (truncated to the five modes). -/
def Dmat (s : ℝ) : M5 :=
  Matrix.diagonal ![ -(((2 : ℝ) ^ s : ℝ) : ℂ), -1, 0, 1, (((2 : ℝ) ^ s : ℝ) : ℂ) ]

/-- Projection onto the two-dimensional resonant subspace `span{e_{-1}, e_1}`. -/
def Pmat : M5 := Matrix.diagonal ![0, 1, 0, 1, 0]

/-- Truncated `H_0 = D_s^2`, diagonal with eigenvalues `0, 1, 4^s`. -/
def H0 (s : ℝ) : M5 := Dmat s * Dmat s

/-- First-order perturbation `H_1 = {D_s, M_{sin x}}`. -/
def H1 (s : ℝ) : M5 := Dmat s * Smat + Smat * Dmat s

/-- Second-order perturbation `H_2 = M_{sin^2 x}`. -/
def H2 : M5 := Smat * Smat

/-- `Q (H_0 - 1)^{-1} Q` as a diagonal matrix on modes `-2,...,2`. -/
def Gmat (s : ℝ) : M5 :=
  Matrix.diagonal ![ ((((4 : ℝ) ^ s - 1 : ℝ) : ℂ))⁻¹, 0, -1, 0,
    ((((4 : ℝ) ^ s - 1 : ℝ) : ℂ))⁻¹ ]

/-- Second-order Kato effective operator `P H_2 P - P H_1 Q (H_0 - 1)^{-1} Q H_1 P`. -/
def Heff (s : ℝ) : M5 :=
  Pmat * H2 * Pmat - Pmat * H1 s * Gmat s * H1 s * Pmat

lemma two_rpow_sq (s : ℝ) : ((2 : ℝ) ^ s) ^ 2 = (4 : ℝ) ^ s := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h1 : (4 : ℝ) ^ s = ((2 : ℝ) ^ (2 : ℝ)) ^ s := by
    congr 1
    norm_num
  rw [h1, ← Real.rpow_mul h2.le (2 : ℝ) s]
  rw [show (2 : ℝ) * s = s + s by ring]
  rw [Real.rpow_add h2 s s]
  ring

lemma one_lt_two_rpow (s : ℝ) (hs : 0 < s) : (1 : ℝ) < (2 : ℝ) ^ s := by
  simpa using (Real.rpow_lt_rpow_left_iff (x := 2) (y := 0) (z := s) (by norm_num)).mpr hs

/-- The Kato second-order effective operator is scalar on the resonant subspace,
with coefficient `c_2(s) = (2^s - 2)/(2(2^s - 1))`. -/
theorem kato_second_order (s : ℝ) (hs : 0 < s) :
    Heff s = (((((2 : ℝ) ^ s - 2) / (2 * ((2 : ℝ) ^ s - 1)) : ℝ)) : ℂ) • Pmat := by
  have h2s : (1 : ℝ) < (2 : ℝ) ^ s := one_lt_two_rpow s hs
  have hden : (2 : ℝ) * ((2 : ℝ) ^ s - 1) ≠ 0 := by nlinarith
  have h4 : (4 : ℝ) ^ s = ((2 : ℝ) ^ s) ^ 2 := (two_rpow_sq s).symm
  have hq1C' : -1 + (((2 : ℝ) ^ s : ℝ) : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.neg_re, Complex.one_re, Complex.ofReal_re,
      Complex.zero_re] at hre
    linarith
  have hqplus : (((2 : ℝ) ^ s : ℝ) : ℂ) + 1 ≠ 0 := by
    have hcast : ((((2 : ℝ) ^ s + 1 : ℝ) : ℂ)) ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      nlinarith
    simpa using hcast
  have hq2C' : -1 + (((2 : ℝ) ^ s : ℝ) : ℂ) ^ 2 ≠ 0 := by
    have hfac : -1 + (((2 : ℝ) ^ s : ℝ) : ℂ) ^ 2 =
        (-1 + (((2 : ℝ) ^ s : ℝ) : ℂ)) * (1 + (((2 : ℝ) ^ s : ℝ) : ℂ)) := by ring
    rw [hfac]
    exact mul_ne_zero hq1C' (by simpa [add_comm] using hqplus)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Heff, Pmat, H2, H1, Gmat, Dmat, Smat, Matrix.mul_apply, Fin.sum_univ_five,
      Matrix.diagonal_apply, h4]
  all_goals
    field_simp
    simp [Complex.I_sq]
    have hsub1 : (((2 : ℝ) ^ s : ℝ) : ℂ) - 1 ≠ 0 := by
      simpa [sub_eq_add_neg, add_comm] using hq1C'
    have hsub2 : (((2 : ℝ) ^ s : ℝ) : ℂ) ^ 2 - 1 ≠ 0 := by
      intro h
      apply hq2C'
      simpa [sub_eq_add_neg, add_comm] using h
    field_simp [hsub1, hsub2]
    ring

/-- The Kato coefficient `c_2(s) = (2^s - 2)/(2(2^s - 1))` vanishes iff `s = 1`. -/
theorem kato_coefficient_vanish_iff (s : ℝ) (hs : 0 < s) :
    (((2 : ℝ) ^ s - 2) / (2 * ((2 : ℝ) ^ s - 1))) = 0 ↔ s = 1 := by
  have h2s : (1 : ℝ) < (2 : ℝ) ^ s := one_lt_two_rpow s hs
  have hden : (2 : ℝ) * ((2 : ℝ) ^ s - 1) ≠ 0 := by nlinarith
  constructor
  · intro h
    have hnum : (2 : ℝ) ^ s - 2 = 0 := by
      have hd := (div_eq_zero_iff).mp h
      rcases hd with h | h
      · exact h
      · exact absurd h hden
    have h2eq : (2 : ℝ) ^ s = 2 := by linarith
    by_contra hs1
    rcases lt_or_gt_of_ne hs1 with hlt | hgt
    · have hlt' := (Real.rpow_lt_rpow_left_iff (x := 2) (y := s) (z := 1)
        (by norm_num)).mpr hlt
      rw [Real.rpow_one] at hlt'
      linarith
    · have hgt' := (Real.rpow_lt_rpow_left_iff (x := 2) (y := 1) (z := s)
        (by norm_num)).mpr hgt
      rw [Real.rpow_one] at hgt'
      linarith
  · intro h
    subst h
    norm_num

end B0504Kato

namespace B0504Kato

/-- `Gmat s` is the inverse of `H_0 s - 1` on the complement of the resonant
subspace `P = span{e_{-1}, e_1}`. -/
lemma H0_sub_one_mul_G (s : ℝ) (hs : 0 < s) :
    (H0 s - 1) * Gmat s = 1 - Pmat := by
  have h2s : (1 : ℝ) < (2 : ℝ) ^ s := one_lt_two_rpow s hs
  have h4pos : (1 : ℝ) < (4 : ℝ) ^ s := by
    rw [← two_rpow_sq s]; nlinarith
  have hq2c : -1 + (((2 : ℝ) ^ s : ℝ) : ℂ) ^ 2 ≠ 0 := by
    have hreal : ((2 : ℝ) ^ s) ^ 2 - 1 ≠ 0 := by nlinarith
    have hcast := Complex.ofReal_ne_zero.mpr hreal
    intro h
    apply hcast
    push_cast
    linear_combination h
  have h4 : (4 : ℝ) ^ s = ((2 : ℝ) ^ s) ^ 2 := (two_rpow_sq s).symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H0, Dmat, Gmat, Pmat, Matrix.mul_apply, Fin.sum_univ_five,
      Matrix.diagonal_apply, h4]
  all_goals
    set q : ℂ := (((2 : ℝ) ^ s : ℝ) : ℂ)
    have hq2' : q ^ 2 - 1 ≠ 0 := by
      intro h; apply hq2c; dsimp [q]; linear_combination h
    have hqmul : q * q = q ^ 2 := by ring
    rw [hqmul]
    first
    | rw [mul_inv_cancel₀ hq2']
    | rw [inv_mul_cancel₀ hq2']

lemma G_mul_H0_sub_one (s : ℝ) (hs : 0 < s) :
    Gmat s * (H0 s - 1) = 1 - Pmat := by
  have h2s : (1 : ℝ) < (2 : ℝ) ^ s := one_lt_two_rpow s hs
  have h4pos : (1 : ℝ) < (4 : ℝ) ^ s := by
    rw [← two_rpow_sq s]; nlinarith
  have hq2c : -1 + (((2 : ℝ) ^ s : ℝ) : ℂ) ^ 2 ≠ 0 := by
    have hreal : ((2 : ℝ) ^ s) ^ 2 - 1 ≠ 0 := by nlinarith
    have hcast := Complex.ofReal_ne_zero.mpr hreal
    intro h
    apply hcast
    push_cast
    linear_combination h
  have h4 : (4 : ℝ) ^ s = ((2 : ℝ) ^ s) ^ 2 := (two_rpow_sq s).symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H0, Dmat, Gmat, Pmat, Matrix.mul_apply, Fin.sum_univ_five,
      Matrix.diagonal_apply, h4]
  all_goals
    set q : ℂ := (((2 : ℝ) ^ s : ℝ) : ℂ)
    have hq2' : q ^ 2 - 1 ≠ 0 := by
      intro h; apply hq2c; dsimp [q]; linear_combination h
    have hqmul : q * q = q ^ 2 := by ring
    rw [hqmul]
    first
    | rw [mul_inv_cancel₀ hq2']
    | rw [inv_mul_cancel₀ hq2']

end B0504Kato
#print axioms B0504Kato.kato_second_order
#print axioms B0504Kato.kato_coefficient_vanish_iff
