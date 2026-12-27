import weil_explicit_formula
import Contour

open Real Filter MeasureTheory Complex
open scoped Topology ContDiff

open Classical

set_option maxHeartbeats 1000000

namespace WeilAudit

open WeilEF WeilContour

/-! ## Part 1: an even test function with `Φ` nonzero at a prescribed critical-line point -/

/-- Standard smooth bump supported in `(-2, 2)` and equal to `1` on `[-1, 1]`. -/
noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

lemma bump_apply_zero : bump 0 = 1 := by
  have h := bump.one_of_mem_closedBall (x := (0 : ℝ)) (by simpa using bump.rIn_pos.le)
  simpa using h

lemma bump_even : Function.Even bump := fun x => bump.neg x

/-- The test function `u ↦ bump(u) * cos(t₀ u)` used to force `Φ(1/2 + i t₀) ≠ 0`. -/
noncomputable def cosTest (t0 : ℝ) : ℝ → ℝ := fun u => bump u * Real.cos (t0 * u)

lemma cosTest_contDiff (t0 : ℝ) : ContDiff ℝ ∞ (cosTest t0) := by
  unfold cosTest
  exact bump.contDiff.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

lemma cosTest_hasCompactSupport (t0 : ℝ) : HasCompactSupport (cosTest t0) := by
  unfold cosTest
  exact bump.hasCompactSupport.mul_right

lemma cosTest_even (t0 : ℝ) : Function.Even (cosTest t0) := by
  intro u
  unfold cosTest
  rw [bump_even u]
  congr 1
  rw [mul_neg, Real.cos_neg]

lemma cosTest_evenRealTest (t0 : ℝ) : EvenRealTest (cosTest t0) :=
  ⟨cosTest_contDiff t0, cosTest_hasCompactSupport t0, cosTest_even t0⟩

/-- The cosine transform of `cosTest t0` at `t0` equals `∫ bump(u) cos²(t0 u) du`. -/
lemma cosTest_cos_eq (t0 : ℝ) :
    (fun u : ℝ => cosTest t0 u * Real.cos (t0 * u)) =
      fun u : ℝ => bump u * (Real.cos (t0 * u)) ^ 2 := by
  ext u
  unfold cosTest
  ring

lemma integral_cosTest_mul_cos_pos (t0 : ℝ) :
    0 < ∫ u : ℝ, cosTest t0 u * Real.cos (t0 * u) := by
  rw [cosTest_cos_eq t0]
  have hcont : Continuous (fun u : ℝ => bump u * (Real.cos (t0 * u)) ^ 2) :=
    bump.continuous.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2)
  have hcs : HasCompactSupport (fun u : ℝ => bump u * (Real.cos (t0 * u)) ^ 2) :=
    bump.hasCompactSupport.mul_right
  have hnonneg : 0 ≤ fun u : ℝ => bump u * (Real.cos (t0 * u)) ^ 2 := by
    intro u
    exact mul_nonneg bump.nonneg (sq_nonneg _)
  have hpos : (fun u : ℝ => bump u * (Real.cos (t0 * u)) ^ 2) 0 ≠ 0 := by
    simp [bump_apply_zero]
  exact hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hcs hnonneg hpos

/-- At any point `1/2 + i t₀` of the critical line there is an even real test function
`g` with `Φ_g(1/2 + i t₀) ≠ 0`. -/
theorem exists_Phi_ne_zero_critical_line (t0 : ℝ) :
    ∃ g : ℝ → ℝ, EvenRealTest g ∧ Phi g (1 / 2 + Complex.I * t0) ≠ 0 := by
  refine ⟨cosTest t0, cosTest_evenRealTest t0, ?_⟩
  rw [Phi_critical_line (cosTest_evenRealTest t0) t0]
  have hpos := integral_cosTest_mul_cos_pos t0
  have hne : (∫ u : ℝ, cosTest t0 u * Real.cos (t0 * u)) ≠ 0 := ne_of_gt hpos
  exact Complex.ofReal_ne_zero.mpr hne

end WeilAudit
