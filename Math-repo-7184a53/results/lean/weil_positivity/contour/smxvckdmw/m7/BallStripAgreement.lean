import Contour
import ZeroCounting

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilBallStrip

open WeilEF WeilContour

/-- For `T ≥ 0`, every nontrivial zero with `|ρ| ≤ T` lies in the horizontal strip
`|Im ρ| ≤ T`. -/
lemma zeroSet_subset_stripSet {T : ℝ} (hT : 0 ≤ T) :
    zeroSet T ⊆ stripSet T := by
  intro ρ hρ
  rw [mem_stripSet]
  rw [mem_zeroSet] at hρ
  obtain ⟨hball, hnontriv⟩ := hρ
  have hnorm : ‖ρ‖ ≤ T := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hball
  exact ⟨(Complex.abs_im_le_norm ρ).trans hnorm, hnontriv⟩

/-- Quantitative bound for the discrepancy between the strip truncation and the ball
truncation of the zero sum: it is `O(log T / T)`. -/
lemma norm_stripSub_ball_le {g : ℝ → ℝ} (hg : EvenRealTest g)
    {Cf C0 : ℝ} (hCf : 0 ≤ Cf) (hC0 : 0 ≤ C0)
    (hCfbound : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → ‖Phi g s‖ ≤ Cf / (1 + s.im ^ 2))
    (hNbound : ∀ T : ℝ, 2 ≤ T → ((zeroSet T).card : ℝ) ≤ C0 * T * Real.log T)
    {T : ℝ} (hT : 2 ≤ T) :
    ‖(∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ)‖
      ≤ 16 * Cf * C0 * (Real.log T / T) := by
  set S : Finset ℂ := stripSet T \ zeroSet T with hSdef
  have hsub : zeroSet T ⊆ stripSet T := zeroSet_subset_stripSet (by linarith)
  have hdiff : (∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ)
      = ∑ ρ ∈ S, Phi g ρ := by
    rw [hSdef, ← Finset.sum_sdiff hsub]
    simp
  rw [hdiff]
  have hTpos : 0 < T := by linarith
  have hT2pos : 0 < T ^ 2 := by positivity
  -- Bound each term in the difference set.
  have hterm : ∀ ρ ∈ S, ‖Phi g ρ‖ ≤ 4 * Cf / T ^ 2 := by
    intro ρ hρ
    rw [hSdef, Finset.mem_sdiff] at hρ
    obtain ⟨hρstrip, hρnotzero⟩ := hρ
    rw [mem_stripSet] at hρstrip
    obtain ⟨himabs, hnontriv⟩ := hρstrip
    have hre0 : 0 < ρ.re := WeilZeroConv.nontrivialZero_re_pos hnontriv
    have hre1 : ρ.re < 1 := WeilZeroConv.nontrivialZero_re_lt_one hnontriv
    have hnorm_gt : T < ‖ρ‖ := by
      by_contra hle
      push Not at hle
      apply hρnotzero
      rw [mem_zeroSet]
      refine ⟨?_, hnontriv⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hle
    have hsq_gt : T ^ 2 < ‖ρ‖ ^ 2 := by
      exact pow_lt_pow_left₀ hnorm_gt (by linarith) (by norm_num)
    have hre_sq_le : ρ.re ^ 2 ≤ 1 := by
      have hx : (0 : ℝ) ≤ ρ.re * (1 - ρ.re) :=
        mul_nonneg hre0.le (by linarith)
      nlinarith
    have him_sq : T ^ 2 - 1 < ρ.im ^ 2 := by
      have h := Complex.sq_norm_sub_sq_re ρ
      nlinarith
    have hquarter : T ^ 2 / 4 ≤ 1 + ρ.im ^ 2 := by
      nlinarith
    have hCfρ : ‖Phi g ρ‖ ≤ Cf / (1 + ρ.im ^ 2) :=
      hCfbound ρ hre0.le hre1.le
    have hpos1 : 0 < 1 + ρ.im ^ 2 := by positivity
    have hpos2 : 0 < T ^ 2 := hT2pos
    have hcross : Cf * T ^ 2 ≤ (4 * Cf) * (1 + ρ.im ^ 2) := by
      have h4 := mul_le_mul_of_nonneg_left hquarter (by positivity : (0 : ℝ) ≤ 4)
      have h5 := mul_le_mul_of_nonneg_left h4 hCf
      linarith
    calc ‖Phi g ρ‖ ≤ Cf / (1 + ρ.im ^ 2) := hCfρ
      _ ≤ 4 * Cf / T ^ 2 := by
          rw [div_le_div_iff₀ hpos1 hpos2]
          linarith
  -- Bound the sum by the cardinality bound.
  have hsum : ∑ ρ ∈ S, ‖Phi g ρ‖ ≤ (S.card : ℝ) * (4 * Cf / T ^ 2) := by
    calc ∑ ρ ∈ S, ‖Phi g ρ‖ ≤ ∑ _ρ ∈ S, (4 * Cf / T ^ 2) :=
          Finset.sum_le_sum (fun ρ hρ => hterm ρ hρ)
      _ = (S.card : ℝ) * (4 * Cf / T ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hSsub : S ⊆ zeroSet (T + 2) := by
    intro ρ hρ
    rw [hSdef, Finset.mem_sdiff] at hρ
    have hstrip := hρ.1
    rw [stripSet, Finset.mem_filter] at hstrip
    exact hstrip.1
  have hcard_le : ((S.card : ℝ)) ≤ ((zeroSet (T + 2)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hSsub
  have hcard : ((S.card : ℝ)) ≤ C0 * (T + 2) * Real.log (T + 2) := by
    refine hcard_le.trans ?_
    exact hNbound (T + 2) (by linarith)
  have hSbound : ∑ ρ ∈ S, ‖Phi g ρ‖ ≤ 16 * Cf * C0 * (Real.log T / T) := by
    have h1 : ∑ ρ ∈ S, ‖Phi g ρ‖
        ≤ (C0 * (T + 2) * Real.log (T + 2)) * (4 * Cf / T ^ 2) := by
      refine hsum.trans ?_
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    refine h1.trans ?_
    have hlog_nonneg : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
    have hlogT_nonneg : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have hle_lin : T + 2 ≤ 2 * T := by linarith
    have hle_log : Real.log (T + 2) ≤ 2 * Real.log T := by
      have hsq : T + 2 ≤ T ^ 2 := by nlinarith
      have h := Real.log_le_log (by linarith : (0 : ℝ) < T + 2) hsq
      rwa [Real.log_pow] at h
    have hprod : (T + 2) * Real.log (T + 2) ≤ (2 * T) * (2 * Real.log T) := by
      exact mul_le_mul hle_lin hle_log hlog_nonneg (by linarith)
    have hprod' : (T + 2) * Real.log (T + 2) ≤ 4 * (T * Real.log T) := by
      linarith [show (2 * T) * (2 * Real.log T) = 4 * (T * Real.log T) by ring]
    have hmain : 4 * Cf * C0 * ((T + 2) * Real.log (T + 2))
        ≤ 4 * Cf * C0 * (4 * (T * Real.log T)) := by
      exact mul_le_mul_of_nonneg_left hprod' (by positivity)
    have hTne : T ≠ 0 := ne_of_gt hTpos
    calc (C0 * (T + 2) * Real.log (T + 2)) * (4 * Cf / T ^ 2)
        = 4 * Cf * C0 * ((T + 2) * Real.log (T + 2)) / T ^ 2 := by ring
      _ ≤ 4 * Cf * C0 * (4 * (T * Real.log T)) / T ^ 2 := by
          exact div_le_div_of_nonneg_right hmain (by positivity)
      _ = 16 * Cf * C0 * (Real.log T / T) := by
          field_simp [hTne]
          ring
  exact (norm_sum_le _ _).trans hSbound

/-- **Ball–strip agreement from zero counting**: the Riemann–von Mangoldt bound
`N(T) = O(T log T)` implies that the strip truncation and the ball truncation of the
zero sum agree asymptotically, namely `WeilContour.BallStripAgreement`. -/
theorem ballStripAgreement_of_zeroCounting (hN : WeilZeroConv.ZeroCountingBound) :
    WeilContour.BallStripAgreement := by
  intro g hg
  obtain ⟨Cf, hCfnn, hCf⟩ := WeilZeroConv.norm_Phi_le hg
  obtain ⟨C0, hC0pos, hN⟩ := hN
  have hloglim : Tendsto (fun T : ℝ => Real.log T / T) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hlim : Tendsto (fun T : ℝ => 16 * Cf * C0 * (Real.log T / T)) atTop (𝓝 0) := by
    simpa using hloglim.const_mul (16 * Cf * C0)
  have hnormlim : Tendsto (fun T : ℝ =>
      ‖(∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ)‖) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with T _
      exact norm_nonneg _
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
      exact norm_stripSub_ball_le hg hCfnn hC0pos.le hCf hN hT
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnormlim

/-- Conditional form of Weil's explicit formula (3.1): all four named hypotheses of
`Contour.lean` reduce to three named contour hypotheses plus `ZeroCountingBound`. -/
theorem explicitFormula31_of_zeroCounting_of_hypotheses
    (hN : WeilZeroConv.ZeroCountingBound)
    (hMP : WeilContour.MellinPerron) (hCS : WeilContour.ContourShiftStrip)
    (hCI : WeilContour.CritLineIntegrable) :
    WeilEF.ExplicitFormula31 :=
  WeilContour.explicitFormula31_of_hypotheses hMP hCS
    (ballStripAgreement_of_zeroCounting hN) hCI

/-- Same statement in the `ExplicitFormula` normal form. -/
theorem explicitFormula_of_zeroCounting_of_hypotheses
    (hN : WeilZeroConv.ZeroCountingBound)
    (hMP : WeilContour.MellinPerron) (hCS : WeilContour.ContourShiftStrip)
    (hCI : WeilContour.CritLineIntegrable) :
    WeilEF.ExplicitFormula :=
  WeilEF.explicitFormula31_iff.mp
    (explicitFormula31_of_zeroCounting_of_hypotheses hN hMP hCS hCI)

end WeilBallStrip
