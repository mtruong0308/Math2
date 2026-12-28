import Main

open Real Filter MeasureTheory Complex
open scoped Topology Convolution ContDiff

open Classical

namespace WeilCV

open WeilEF

/-! ## The four-point orbit of a zero and its contribution to `Q_T` -/

/-- The four-point orbit of `ρ` under the symmetries `z ↦ conj z` and `z ↦ 1 - z`. -/
noncomputable def orbit (ρ : ℂ) : Finset ℂ :=
  {ρ, starRingEnd ℂ ρ, 1 - ρ, 1 - starRingEnd ℂ ρ}

lemma mem_orbit {ρ z : ℂ} :
    z ∈ orbit ρ ↔ z = ρ ∨ z = starRingEnd ℂ ρ ∨ z = 1 - ρ ∨ z = 1 - starRingEnd ℂ ρ := by
  simp [orbit]

lemma orbit_sum {f : ℝ → ℝ} (hf : EvenRealTest f) {ρ : ℂ} (hre : ρ.re ≠ 1 / 2) (him : ρ.im ≠ 0) :
    ∑ z ∈ orbit ρ, (Phi f z) ^ 2 = ((4 * ((Phi f ρ) ^ 2).re : ℝ) : ℂ) := by
  have hne1 : ρ ≠ starRingEnd ℂ ρ := by
    intro h
    apply him
    have := congrArg Complex.im h
    simp only [Complex.conj_im] at this
    linarith
  have hne2 : ρ ≠ 1 - ρ := by
    intro h
    apply hre
    have := congrArg Complex.re h
    simp at this
    linarith
  have hne3 : ρ ≠ 1 - starRingEnd ℂ ρ := by
    intro h
    apply hre
    have := congrArg Complex.re h
    simp at this
    linarith
  have hne4 : starRingEnd ℂ ρ ≠ 1 - ρ := by
    intro h
    apply hre
    have := congrArg Complex.re h
    simp at this
    linarith
  have hne5 : (1 - ρ) ≠ 1 - starRingEnd ℂ ρ := by
    intro h
    apply him
    have := congrArg Complex.im h
    simp at this
    linarith
  have hne6 : starRingEnd ℂ ρ ≠ 1 - starRingEnd ℂ ρ := by
    intro h
    apply hre
    have := congrArg Complex.re h
    simp at this
    linarith
  have hc : Phi f (starRingEnd ℂ ρ) = starRingEnd ℂ (Phi f ρ) := (Phi_conj f ρ).symm
  have h1 : Phi f (1 - ρ) = Phi f ρ := Phi_one_sub f hf.even ρ
  have h2 : Phi f (1 - starRingEnd ℂ ρ) = starRingEnd ℂ (Phi f ρ) := by
    rw [Phi_one_sub f hf.even, hc]
  have hsum : ∑ z ∈ orbit ρ, (Phi f z) ^ 2
      = (Phi f ρ) ^ 2 + (starRingEnd ℂ (Phi f ρ)) ^ 2
        + (Phi f ρ) ^ 2 + (starRingEnd ℂ (Phi f ρ)) ^ 2 := by
    rw [orbit]
    rw [Finset.sum_insert (by simp [hne1, hne2, hne3]), Finset.sum_insert (by simp [hne4, hne6]),
      Finset.sum_insert (by simp [hne5]), Finset.sum_singleton]
    rw [h1, h2, hc]
    ring
  rw [hsum]
  have hconjsq : (starRingEnd ℂ (Phi f ρ)) ^ 2 = starRingEnd ℂ ((Phi f ρ) ^ 2) := by
    rw [map_pow]
  rw [hconjsq]
  have hz : (Phi f ρ) ^ 2 + starRingEnd ℂ ((Phi f ρ) ^ 2) = ((2 * ((Phi f ρ) ^ 2).re : ℝ) : ℂ) :=
    Complex.add_conj ((Phi f ρ) ^ 2)
  have : (Phi f ρ) ^ 2 + starRingEnd ℂ ((Phi f ρ) ^ 2) + (Phi f ρ) ^ 2
      + starRingEnd ℂ ((Phi f ρ) ^ 2)
      = 2 * ((Phi f ρ) ^ 2 + starRingEnd ℂ ((Phi f ρ) ^ 2)) := by ring
  rw [this, hz]
  push_cast
  ring

lemma orbit_subset_zeroSet {ρ : ℂ} (hρ : NontrivialZero ρ) {T : ℝ} (hT : ‖ρ‖ + 1 ≤ T) :
    orbit ρ ⊆ zeroSet T := by
  intro z hz
  rw [mem_orbit] at hz
  rw [mem_zeroSet]
  have hnρ : ‖ρ‖ ≤ T := by linarith
  have hn1 : ‖(1 : ℂ)‖ = 1 := by simp
  rcases hz with rfl | rfl | rfl | rfl
  · exact ⟨by simpa [Metric.mem_closedBall] using hnρ, hρ⟩
  · refine ⟨?_, hρ.conj⟩
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_conj]
    exact hnρ
  · refine ⟨?_, hρ.one_sub⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖1 - ρ‖ ≤ ‖(1 : ℂ)‖ + ‖ρ‖ := norm_sub_le _ _
      _ = 1 + ‖ρ‖ := by rw [hn1]
      _ ≤ T := by linarith
  · refine ⟨?_, hρ.conj.one_sub⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖1 - starRingEnd ℂ ρ‖ ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ ρ‖ := norm_sub_le _ _
      _ = 1 + ‖ρ‖ := by rw [hn1, Complex.norm_conj]
      _ ≤ T := by linarith

/-- **Orbit decomposition of the truncated Weil sum**: for `T ≥ ‖ρ‖ + 1` the four-point orbit
`{ρ, conj ρ, 1 - ρ, 1 - conj ρ}` of a zero `ρ` off the critical line contributes exactly
`4 Re (Φ_f(ρ)²)` to `Re Q_T(f)`. -/
theorem re_Qtrunc_eq_orbit_add {f : ℝ → ℝ} (hf : EvenRealTest f) {ρ : ℂ} (hρ : NontrivialZero ρ)
    (hre : ρ.re ≠ 1 / 2) (him : ρ.im ≠ 0) {T : ℝ} (hT : ‖ρ‖ + 1 ≤ T) :
    (Qtrunc f T).re = 4 * ((Phi f ρ) ^ 2).re
      + ∑ z ∈ (zeroSet T).filter (fun z => z ∉ orbit ρ), ((Phi f z) ^ 2).re := by
  have hsub := orbit_subset_zeroSet hρ hT
  have hsplit : ∑ z ∈ zeroSet T, (Phi f z) ^ 2
      = ∑ z ∈ orbit ρ, (Phi f z) ^ 2
        + ∑ z ∈ (zeroSet T).filter (fun z => z ∉ orbit ρ), (Phi f z) ^ 2 := by
    have h := Finset.sum_filter_add_sum_filter_not (s := zeroSet T) (p := fun z => z ∈ orbit ρ)
      (f := fun z => (Phi f z) ^ 2)
    have h2 : (zeroSet T).filter (fun z => z ∈ orbit ρ) = orbit ρ := by
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    rw [h2] at h
    rw [← h]
  have hQ : Qtrunc f T = ∑ z ∈ orbit ρ, (Phi f z) ^ 2
      + ∑ z ∈ (zeroSet T).filter (fun z => z ∉ orbit ρ), (Phi f z) ^ 2 := hsplit
  rw [hQ, orbit_sum hf hre him]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_sum]

/-- If `f` isolates the orbit of `ρ` inside the ball of radius `T` (i.e. `Φ_f` vanishes at all
other zeros in `zeroSet T`), then `Re Q_T(f)` is exactly the orbit contribution
`4 Re (Φ_f(ρ)²)`. -/
theorem re_Qtrunc_eq_four_mul_of_isolated {f : ℝ → ℝ} (hf : EvenRealTest f) {ρ : ℂ}
    (hρ : NontrivialZero ρ) (hre : ρ.re ≠ 1 / 2) (him : ρ.im ≠ 0) {T : ℝ} (hT : ‖ρ‖ + 1 ≤ T)
    (hiso : ∀ z ∈ zeroSet T, z ∉ orbit ρ → Phi f z = 0) :
    (Qtrunc f T).re = 4 * ((Phi f ρ) ^ 2).re := by
  rw [re_Qtrunc_eq_orbit_add hf hρ hre him hT]
  have hzero : ∑ z ∈ (zeroSet T).filter (fun z => z ∉ orbit ρ), ((Phi f z) ^ 2).re = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    rw [Finset.mem_filter] at hz
    rw [hiso z hz.1 hz.2]
    simp
  rw [hzero, add_zero]

end WeilCV
