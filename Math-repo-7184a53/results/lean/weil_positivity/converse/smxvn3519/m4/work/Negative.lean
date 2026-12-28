import TestFunction

open Real Filter MeasureTheory Complex
open scoped Topology Convolution ContDiff

open Classical

namespace WeilCV

open WeilEF

/-! ## Continuity of `J` at `0` -/

lemma integrable_bump_complex : Integrable (fun v : ℝ => (bump v : ℂ)) := by
  have h := integrable_J_integrand 0
  simpa using h

lemma norm_J_sub_J0_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖J z - J 0‖ ≤ 2 * ‖z‖ * bumpIntegral := by
  have h0 : J 0 = ∫ v : ℝ, (bump v : ℂ) := by
    rw [J_zero, bumpIntegral]
    exact (integral_ofReal (f := bump) (μ := volume)).symm
  have hEq : J z - J 0 = ∫ v : ℝ, (bump v : ℂ) * (Complex.exp (z * v) - 1) := by
    rw [J, h0, ← integral_sub (integrable_J_integrand z) integrable_bump_complex]
    congr 1 with v
    ring
  rw [hEq]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hbound : ∀ v : ℝ, ‖(bump v : ℂ) * (Complex.exp (z * v) - 1)‖ ≤ (2 * ‖z‖) * bump v := by
    intro v
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bump_nonneg v)]
    by_cases hv : |v| ≤ 1
    · have hzv : ‖z * (v : ℂ)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖z‖ * |v| ≤ ‖z‖ * 1 := by gcongr
          _ = ‖z‖ := by ring
          _ ≤ 1 := hz
      have h1 := Complex.norm_exp_sub_one_le hzv
      have h2 : ‖z * (v : ℂ)‖ = ‖z‖ * |v| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h3 : ‖Complex.exp (z * v) - 1‖ ≤ 2 * (‖z‖ * |v|) := by
        rw [← h2]; exact h1
      calc bump v * ‖Complex.exp (z * v) - 1‖ ≤ bump v * (2 * (‖z‖ * |v|)) :=
            mul_le_mul_of_nonneg_left h3 (bump_nonneg v)
        _ ≤ bump v * (2 * ‖z‖) := by
            apply mul_le_mul_of_nonneg_left _ (bump_nonneg v)
            have hzv1 : ‖z‖ * |v| ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg z)
            linarith
        _ = 2 * ‖z‖ * bump v := by ring
    · push Not at hv
      rw [bump_eq_zero (le_of_lt hv)]
      simp
  have hint : Integrable (fun v : ℝ => (bump v : ℂ) * (Complex.exp (z * v) - 1)) := by
    have h := (integrable_J_integrand z).sub integrable_bump_complex
    refine h.congr ?_
    filter_upwards with v
    simp only [Pi.sub_apply]
    ring
  calc ∫ v : ℝ, ‖(bump v : ℂ) * (Complex.exp (z * v) - 1)‖ ≤ ∫ v : ℝ, (2 * ‖z‖) * bump v :=
        integral_mono hint.norm ((bumpIntegrable).const_mul (2 * ‖z‖)) hbound
    _ = 2 * ‖z‖ * bumpIntegral := by
        rw [integral_const_mul]
        rfl

lemma tendsto_J_mul (w : ℂ) : Tendsto (fun ε : ℝ => J (ε * w)) (𝓝[>] (0:ℝ)) (𝓝 (J 0)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
    (continuous_id.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hlin : Tendsto (fun ε : ℝ => 2 * ‖w‖ * bumpIntegral * ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := hid.const_mul (2 * ‖w‖ * bumpIntegral)
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  refine squeeze_zero_norm' ?_ hlin
  have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε * ‖w‖ ≤ 1 := by
    have h : Tendsto (fun ε : ℝ => ε * ‖w‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have h := hid.mul_const ‖w‖
      simpa using h
    exact h.eventually (eventually_le_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [hev, self_mem_nhdsWithin] with ε hε hεpos
  have hnorm : ‖(ε : ℂ) * w‖ = ε * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hεpos]
  have h := norm_J_sub_J0_le (z := (ε : ℂ) * w) (by rw [hnorm]; exact hε)
  rw [hnorm] at h
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

end WeilCV
