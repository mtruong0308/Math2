import ZSBound

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators ContDiff
open Classical

namespace WeilZeroSum

open WeilEF WeilContour WeilCritLineRe WeilZeroConv

/-! ## Elementary estimates for the zero-sum bound -/

lemma abs_im_sub_le_norm_sub (s ρ : ℂ) : |s.im - ρ.im| ≤ ‖s - ρ‖ := by
  have h := Complex.abs_im_le_norm (s - ρ)
  simpa [Complex.sub_im] using h

lemma abs_im_add_le_norm_sub_one_sub (s ρ : ℂ) : |s.im + ρ.im| ≤ ‖s - (1 - ρ)‖ := by
  have h := Complex.abs_im_le_norm (s - (1 - ρ))
  have him : (s - (1 - ρ)).im = s.im + ρ.im := by simp
  simpa [him] using h

lemma two_mul_abs_im_le_norm_two_mul_sub_one (s : ℂ) : 2 * |s.im| ≤ ‖2 * s - 1‖ := by
  have hsq : ‖2 * s - 1‖ ^ 2 = (2 * s.re - 1) ^ 2 + (2 * s.im) ^ 2 := by
    have hre : (2 * s - 1).re = 2 * s.re - 1 := by simp
    have him : (2 * s - 1).im = 2 * s.im := by simp
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    ring
  have hnn : 0 ≤ ‖2 * s - 1‖ := norm_nonneg _
  have h1 : (2 * |s.im|) ^ 2 ≤ ‖2 * s - 1‖ ^ 2 := by
    rw [hsq]
    have h2 : (2 * |s.im|) ^ 2 = (2 * s.im) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
    rw [h2]
    nlinarith [sq_nonneg (2 * s.re - 1)]
  nlinarith [abs_nonneg s.im]

lemma norm_le_abs_im_add_one {s : ℂ} (hre1 : 1 / 2 ≤ s.re) (hre2 : s.re ≤ 2)
    (hT : 2 ≤ |s.im|) : ‖s‖ ≤ |s.im| + 1 := by
  have hsq : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have himsq : s.im ^ 2 = |s.im| ^ 2 := by rw [sq_abs]
  have hre_sq : s.re ^ 2 ≤ 4 := by
    have h1 : |s.re| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    nlinarith [sq_abs s.re]
  have h1 : ‖s‖ ^ 2 ≤ (|s.im| + 1) ^ 2 := by
    rw [hsq, himsq]; nlinarith [abs_nonneg s.im]
  have h2 : 0 ≤ |s.im| + 1 := by positivity
  nlinarith [norm_nonneg s]

lemma norm_sub_one_sub_ge (s ρ : ℂ) (hT : 2 ≤ |s.im|) (h1 : ‖s - ρ‖ ≤ 1) :
    |s.im| ≤ ‖s - (1 - ρ)‖ := by
  have hid : s - (1 - ρ) = (2 * s - 1) - (s - ρ) := by ring
  have hsplit : 2 * s - 1 = (s - ρ) + ((2 * s - 1) - (s - ρ)) := by ring
  have htri : ‖2 * s - 1‖ ≤ ‖s - ρ‖ + ‖(2 * s - 1) - (s - ρ)‖ := by
    conv_lhs => rw [hsplit]
    exact norm_add_le _ _
  have h2 := two_mul_abs_im_le_norm_two_mul_sub_one s
  rw [hid]
  linarith

lemma norm_sub_ge_of_norm_one_sub_le (s ρ : ℂ) (hT : 2 ≤ |s.im|)
    (h1 : ‖s - (1 - ρ)‖ ≤ 1) : |s.im| ≤ ‖s - ρ‖ := by
  have h2 := two_mul_abs_im_le_norm_two_mul_sub_one s
  have hsum : 2 * s - 1 = (s - ρ) + (s - (1 - ρ)) := by ring
  have htri : ‖2 * s - 1‖ ≤ ‖s - ρ‖ + ‖s - (1 - ρ)‖ := by
    conv_lhs => rw [hsum]
    exact norm_add_le _ _
  linarith

lemma denom_eq (s ρ : ℂ) : s * (s - 1) + ρ * (1 - ρ) = (s - ρ) * (s - (1 - ρ)) := by ring

lemma norm_zeroMult (ρ : ℂ) : ‖zeroMult ρ‖ = (analyticOrderNatAt riemannZeta ρ : ℝ) := by
  unfold zeroMult
  rw [Complex.norm_natCast]

end WeilZeroSum
