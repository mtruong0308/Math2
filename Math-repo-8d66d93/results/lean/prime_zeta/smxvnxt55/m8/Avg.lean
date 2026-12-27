import Mathlib
open Complex Filter Topology MeasureTheory

namespace KKPrimeZeta

/-- The mean value of `e^{i μ t}` over `[-T,T]` tends to `1` if `μ = 0` and to `0`
otherwise. -/
lemma tendsto_avg_exp_I_mul (μ : ℝ) :
    Tendsto (fun T : ℝ => (1 / (2 * (T : ℂ))) *
      ∫ t in (-T)..T, Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ)))
      atTop (𝓝 (if μ = 0 then 1 else 0)) := by
  by_cases hμ : μ = 0
  · subst hμ
    rw [if_pos rfl]
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with T hT
    have hint : (∫ t in (-T)..T, Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (t : ℂ)))
        = (2 * (T : ℂ)) := by
      have h1 : ∀ t : ℝ, Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (t : ℂ)) = 1 := by
        intro t; simp
      simp only [h1]
      rw [intervalIntegral.integral_const]
      simp
      ring
    rw [hint]
    have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT
    have h2' : (2 : ℂ) ≠ 0 := by norm_num
    exact (div_mul_cancel₀ (1 : ℂ) (mul_ne_zero h2' hT')).symm
  · rw [if_neg hμ]
    have hc : Complex.I * (μ : ℂ) ≠ 0 := by simp [hμ]
    have hnorm_exp : ∀ x : ℝ, ‖Complex.exp (Complex.I * (μ : ℂ) * (x : ℂ))‖ = 1 := by
      intro x
      rw [Complex.norm_exp]
      have h1 : Complex.I * (μ : ℂ) * (x : ℂ) = (((μ * x : ℝ)) : ℂ) * Complex.I := by
        rw [Complex.ofReal_mul]; ring
      rw [h1, Complex.re_ofReal_mul, Complex.I_re, mul_zero, Real.exp_zero]
    have hbound : ∀ T : ℝ, 0 < T →
        ‖(1 / (2 * (T : ℂ))) *
          ∫ t in (-T)..T, Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ))‖ ≤ 1 / (|μ| * T) := by
      intro T hT
      have hInt : (∫ t in (-T)..T, Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ)))
          = (Complex.exp (Complex.I * (μ : ℂ) * (T : ℂ)) -
             Complex.exp (Complex.I * (μ : ℂ) * ((-T : ℝ) : ℂ))) / (Complex.I * (μ : ℂ)) := by
        simpa using integral_exp_mul_complex (a := -T) (b := T) (c := Complex.I * (μ : ℂ)) hc
      rw [hInt]
      have hnormT : ‖(T : ℂ)‖ = T := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
      have hnorm2T : ‖(2 * (T : ℂ))‖ = 2 * T := by
        rw [norm_mul, hnormT]; norm_num
      have hnormI : ‖Complex.I * (μ : ℂ)‖ = |μ| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hnorm1 : ‖(1 / (2 * (T : ℂ)))‖ = 1 / (2 * T) := by
        rw [norm_div, norm_one, hnorm2T]
      have hnum : ‖Complex.exp (Complex.I * (μ : ℂ) * (T : ℂ)) -
          Complex.exp (Complex.I * (μ : ℂ) * ((-T : ℝ) : ℂ))‖ ≤ 2 := by
        calc ‖Complex.exp (Complex.I * (μ : ℂ) * (T : ℂ)) -
              Complex.exp (Complex.I * (μ : ℂ) * ((-T : ℝ) : ℂ))‖
            ≤ ‖Complex.exp (Complex.I * (μ : ℂ) * (T : ℂ))‖ +
              ‖Complex.exp (Complex.I * (μ : ℂ) * ((-T : ℝ) : ℂ))‖ := norm_sub_le _ _
          _ = 2 := by rw [hnorm_exp, hnorm_exp]; norm_num
      have hμpos : 0 < |μ| := abs_pos.mpr hμ
      calc ‖(1 / (2 * (T : ℂ))) *
            ((Complex.exp (Complex.I * (μ : ℂ) * (T : ℂ)) -
              Complex.exp (Complex.I * (μ : ℂ) * ((-T : ℝ) : ℂ))) / (Complex.I * (μ : ℂ)))‖
          = ‖(1 / (2 * (T : ℂ)))‖ *
              ‖(Complex.exp (Complex.I * (μ : ℂ) * (T : ℂ)) -
                Complex.exp (Complex.I * (μ : ℂ) * ((-T : ℝ) : ℂ))) / (Complex.I * (μ : ℂ))‖ := by
            rw [norm_mul]
        _ = (1 / (2 * T)) * (‖Complex.exp (Complex.I * (μ : ℂ) * (T : ℂ)) -
                Complex.exp (Complex.I * (μ : ℂ) * ((-T : ℝ) : ℂ))‖ / |μ|) := by
            rw [hnorm1, norm_div, hnormI]
        _ ≤ (1 / (2 * T)) * (2 / |μ|) := by gcongr
        _ = 1 / (|μ| * T) := by ring_nf
    have hzero : Tendsto (fun T : ℝ => 1 / (|μ| * T)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun T : ℝ => (|μ| * T)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (abs_pos.mpr hμ) tendsto_id)
      refine hinv.congr (fun T => ?_)
      rw [one_div]
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact hbound T hT

end KKPrimeZeta
