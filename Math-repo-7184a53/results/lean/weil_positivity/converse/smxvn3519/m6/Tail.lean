import Reduction

open Real Filter MeasureTheory Complex
open scoped Topology ContDiff

open Classical

namespace WeilEF

/-- **Tail-domination hypothesis** (zero side): every off-line zero `ρ₀` admits an even
real test function whose own contribution `Re(Φ(ρ₀)^2)` is negative and dominates the
real part of the sum of all other zero contributions. -/
def TailDomination : Prop :=
  ∀ ρ₀ : ℂ, NontrivialZero ρ₀ → ρ₀.re ≠ 1 / 2 → ρ₀.im ≠ 0 →
    ∃ (f : ℝ → ℝ) (S : ℝ), EvenRealTest f ∧
      ((Phi f ρ₀) ^ 2).re < 0 ∧
      Tendsto (fun T : ℝ => ∑ ρ ∈ (zeroSet T).erase ρ₀, ((Phi f ρ) ^ 2).re)
        atTop (𝓝 S) ∧
      S < -(((Phi f ρ₀) ^ 2).re)

theorem detection_of_tailDomination (h : TailDomination) : DetectionHypothesis := by
  intro ρ₀ hρ hre him
  obtain ⟨f, S, hf, hneg, htend, hS⟩ := h ρ₀ hρ hre him
  -- for large `T`, the zero `ρ₀` belongs to `zeroSet T`
  have hev : ∀ᶠ T : ℝ in atTop, ρ₀ ∈ zeroSet T := by
    filter_upwards [eventually_ge_atTop ‖ρ₀‖] with T hT
    rw [mem_zeroSet]
    refine ⟨?_, hρ⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hT
  have hsum : ∀ᶠ T : ℝ in atTop,
      (Qtrunc f T).re = ((Phi f ρ₀) ^ 2).re +
        ∑ ρ ∈ (zeroSet T).erase ρ₀, ((Phi f ρ) ^ 2).re := by
    filter_upwards [hev] with T hmem
    rw [Qtrunc, ← Complex.re_sum]
    have hsplit := Finset.add_sum_erase (zeroSet T) (fun ρ => (Phi f ρ) ^ 2) hmem
    have hre := congrArg Complex.re hsplit
    rw [← hre, Complex.add_re, Complex.re_sum]
  have hlim : Tendsto (fun T : ℝ => (Qtrunc f T).re) atTop
      (𝓝 (((Phi f ρ₀) ^ 2).re + S)) := by
    have h1 : Tendsto (fun T : ℝ => ((Phi f ρ₀) ^ 2).re +
        ∑ ρ ∈ (zeroSet T).erase ρ₀, ((Phi f ρ) ^ 2).re) atTop
        (𝓝 (((Phi f ρ₀) ^ 2).re + S)) :=
      tendsto_const_nhds.add htend
    exact h1.congr' (hsum.mono fun _ hT => hT.symm)
  exact ⟨f, ((Phi f ρ₀) ^ 2).re + S, hf, hlim, by linarith⟩

theorem weilConverse_of_tailDomination (hreal : NoRealNontrivialZero)
    (h : TailDomination) : WeilConverse :=
  weilConverse_of_detection (detection_of_tailDomination h) hreal

end WeilEF
