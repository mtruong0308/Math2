/-
Kaluza–Klein §2.3: the Gaussian proper-time integral used in the proof of
Theorem 2.8 (the massless Casimir energy).

The note `kk-classical-reduction.md` (proof of Theorem 3.2) uses

  ∫_0^∞ (ds / s) s^{-D/2} exp(-w² L² / (4 s))
      = Γ(D/2) (4 / (w² L²))^{D/2}      (w ≠ 0, D > 0).

We prove the equivalent form `s ^ (-D/2 - 1)` and the `ds/s * s^(-D/2)` form.
-/

import Mathlib

namespace KKGaussianIntegral

open Real Set MeasureTheory

/-- The proper-time integral `∫ x^{-ν-1} exp(-1/x) dx = Γ(ν)` on `(0, ∞)`,
obtained from the substitution `y = 1/x` and Mathlib's Gamma integral. -/
lemma integral_inv_power_exp_inv {ν : ℝ} (hν : 0 < ν) :
    ∫ x in Ioi (0 : ℝ), x ^ (-ν - 1) * Real.exp (-1 / x) = Real.Gamma ν := by
  have h := integral_comp_rpow_Ioi (g := fun y : ℝ => Real.exp (-y) * y ^ (ν - 1))
    (p := (-1 : ℝ)) (by norm_num)
  rw [Real.Gamma_eq_integral hν, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [mem_Ioi] at hx
  simp only [abs_neg, abs_one, one_mul, smul_eq_mul]
  rw [show (-1 : ℝ) - 1 = -2 by norm_num]
  rw [Real.rpow_neg_one]
  rw [show (-1 : ℝ) / x = -x⁻¹ by field_simp]
  rw [show x⁻¹ = x ^ (-1 : ℝ) by rw [Real.rpow_neg_one]]
  rw [← Real.rpow_mul hx.le]
  rw [show (-1 : ℝ) * (ν - 1) = -(ν - 1) by ring]
  have hpow : x ^ (-2 : ℝ) * x ^ (-(ν - 1)) = x ^ (-ν - 1) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  rw [← hpow]
  ring

/-- Rescaling `integral_inv_power_exp_inv`: for `a > 0`,
`∫ s^{-ν-1} exp(-a/s) ds = Γ(ν) a^{-ν}` on `(0, ∞)`. -/
lemma integral_rpow_neg_exp_neg_div {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    ∫ s in Ioi (0 : ℝ), s ^ (-ν - 1) * Real.exp (-a / s) = Real.Gamma ν * a ^ (-ν) := by
  have hbase := integral_inv_power_exp_inv hν
  let g : ℝ → ℝ := fun s => s ^ (-ν - 1) * Real.exp (-a / s)
  let f : ℝ → ℝ := fun x => x ^ (-ν - 1) * Real.exp (-1 / x)
  have hscale := integral_comp_mul_left_Ioi (g := g) (a := (0 : ℝ)) (b := a) ha
  rw [mul_zero] at hscale
  have hcongr : ∫ x in Ioi (0 : ℝ), g (a * x) = a ^ (-ν - 1) * ∫ x in Ioi (0 : ℝ), f x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [mem_Ioi] at hx
    simp only [g, f]
    have hx' : 0 < a * x := mul_pos ha hx
    rw [Real.mul_rpow ha.le hx.le]
    have : -a / (a * x) = -1 / x := by field_simp
    rw [this]
    ring
  calc ∫ s in Ioi (0 : ℝ), g s
      = a * ∫ x in Ioi (0 : ℝ), g (a * x) := by
          rw [hscale, smul_eq_mul]
          field_simp
    _ = a * (a ^ (-ν - 1) * ∫ x in Ioi (0 : ℝ), f x) := by rw [hcongr]
    _ = Real.Gamma ν * a ^ (-ν) := by
          rw [hbase]
          have haν : a ^ (-ν - 1) = a ^ (-ν) * a⁻¹ := by
            rw [show (-ν - 1 : ℝ) = -ν + (-1) by ring, Real.rpow_add ha, Real.rpow_neg_one]
          rw [haν]
          field_simp

/-- The Gaussian proper-time integral in the form used in the proof of Theorem 2.8:
`∫_0^∞ s^{-D/2-1} exp(-w²L²/(4s)) ds = Γ(D/2) (4/(w²L²))^{D/2}` for `w ≠ 0`. -/
lemma integral_mellin_gaussian {D w L : ℝ} (hD : 0 < D) (hw : w ≠ 0) (hL : 0 < L) :
    ∫ s in Ioi (0 : ℝ), s ^ (-D / 2 - 1) * Real.exp (-w ^ 2 * L ^ 2 / (4 * s))
      = Real.Gamma (D / 2) * (4 / (w ^ 2 * L ^ 2)) ^ (D / 2) := by
  have hν : 0 < D / 2 := by positivity
  have ha : 0 < w ^ 2 * L ^ 2 / 4 := by positivity
  have h := integral_rpow_neg_exp_neg_div hν ha
  have hcongr : ∫ s in Ioi (0 : ℝ), s ^ (-D / 2 - 1) * Real.exp (-w ^ 2 * L ^ 2 / (4 * s))
      = ∫ s in Ioi (0 : ℝ), s ^ (-(D / 2) - 1) * Real.exp (-(w ^ 2 * L ^ 2 / 4) / s) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [mem_Ioi] at hs
    have h1 : (-D / 2 - 1 : ℝ) = -(D / 2) - 1 := by ring
    have h2 : -w ^ 2 * L ^ 2 / (4 * s) = -(w ^ 2 * L ^ 2 / 4) / s := by
      field_simp
    rw [h1, h2]
  rw [hcongr, h]
  congr 1
  have hbase : w ^ 2 * L ^ 2 / 4 = (4 / (w ^ 2 * L ^ 2))⁻¹ := by
    field_simp
  rw [hbase, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
  congr 1
  ring

/-- The same identity written with `ds/s · s^{-D/2}` as in the note. -/
lemma integral_mellin_gaussian' {D w L : ℝ} (hD : 0 < D) (hw : w ≠ 0) (hL : 0 < L) :
    ∫ s in Ioi (0 : ℝ), s⁻¹ * s ^ (-D / 2) * Real.exp (-w ^ 2 * L ^ 2 / (4 * s))
      = Real.Gamma (D / 2) * (4 / (w ^ 2 * L ^ 2)) ^ (D / 2) := by
  have h := integral_mellin_gaussian hD hw hL
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  rw [mem_Ioi] at hs
  rw [show s⁻¹ = s ^ (-1 : ℝ) by rw [Real.rpow_neg_one], ← Real.rpow_add hs]
  congr 2
  ring

end KKGaussianIntegral

#print axioms KKGaussianIntegral.integral_inv_power_exp_inv
#print axioms KKGaussianIntegral.integral_rpow_neg_exp_neg_div
#print axioms KKGaussianIntegral.integral_mellin_gaussian
#print axioms KKGaussianIntegral.integral_mellin_gaussian'
