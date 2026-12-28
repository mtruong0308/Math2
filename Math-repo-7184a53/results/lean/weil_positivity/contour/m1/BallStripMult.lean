import BallStripAgreement
import MultBasic

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilCritLineRe

open WeilEF WeilContour

/-- Quantitative multiplicity-weighted strip/ball discrepancy bound. -/
lemma norm_stripSub_ball_mult_le {g : ℝ → ℝ} (hg : EvenRealTest g)
    {Cf C0 : ℝ} (hCf : 0 ≤ Cf) (hC0 : 0 ≤ C0)
    (hCfbound : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → ‖Phi g s‖ ≤ Cf / (1 + s.im ^ 2))
    (hNbound : ∀ T : ℝ, 2 ≤ T →
      ((∑ ρ ∈ zeroSet T, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤
        C0 * T * Real.log T)
    {T : ℝ} (hT : 2 ≤ T) :
    ‖(∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) -
        (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ)‖
      ≤ 16 * Cf * C0 * (Real.log T / T) := by
  set S : Finset ℂ := stripSet T \ zeroSet T with hSdef
  have hsub : zeroSet T ⊆ stripSet T := WeilBallStrip.zeroSet_subset_stripSet (by linarith)
  have hdiff : (∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) -
        (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ) = ∑ ρ ∈ S, zeroMult ρ * Phi g ρ := by
    rw [hSdef, ← Finset.sum_sdiff hsub]
    simp
  rw [hdiff]
  have hTpos : 0 < T := by linarith
  have hT2pos : 0 < T ^ 2 := by positivity
  have hterm : ∀ ρ ∈ S, ‖zeroMult ρ * Phi g ρ‖ ≤
      (analyticOrderNatAt riemannZeta ρ : ℝ) * (4 * Cf / T ^ 2) := by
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
    have hPhiBound : ‖Phi g ρ‖ ≤ 4 * Cf / T ^ 2 := by
      calc ‖Phi g ρ‖ ≤ Cf / (1 + ρ.im ^ 2) := hCfρ
        _ ≤ 4 * Cf / T ^ 2 := by
            rw [div_le_div_iff₀ hpos1 hpos2]
            linarith
    calc ‖zeroMult ρ * Phi g ρ‖ = ‖zeroMult ρ‖ * ‖Phi g ρ‖ := norm_mul _ _
      _ = (analyticOrderNatAt riemannZeta ρ : ℝ) * ‖Phi g ρ‖ := by
          simp [zeroMult, Complex.norm_real, Real.norm_eq_abs, Nat.cast_nonneg]
      _ ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) * (4 * Cf / T ^ 2) :=
          mul_le_mul_of_nonneg_left hPhiBound (Nat.cast_nonneg _)
  have hsum : ∑ ρ ∈ S, ‖zeroMult ρ * Phi g ρ‖ ≤
      (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) * (4 * Cf / T ^ 2) := by
    calc ∑ ρ ∈ S, ‖zeroMult ρ * Phi g ρ‖
        ≤ ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) * (4 * Cf / T ^ 2) :=
          Finset.sum_le_sum (fun ρ hρ => hterm ρ hρ)
      _ = (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) * (4 * Cf / T ^ 2) := by
          rw [Finset.sum_mul]
  have hSsub : S ⊆ zeroSet (T + 2) := by
    intro ρ hρ
    rw [hSdef, Finset.mem_sdiff] at hρ
    have hstrip := hρ.1
    rw [stripSet, Finset.mem_filter] at hstrip
    exact hstrip.1
  have hw_le : (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
      ∑ ρ ∈ zeroSet (T + 2), (analyticOrderNatAt riemannZeta ρ : ℝ) := by
    have h1 : (∑ ρ ∈ S, analyticOrderNatAt riemannZeta ρ) ≤
        ∑ ρ ∈ zeroSet (T + 2), analyticOrderNatAt riemannZeta ρ :=
      Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun _ _ _ => Nat.zero_le _)
    exact_mod_cast h1
  have hw_bound : (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
      C0 * (T + 2) * Real.log (T + 2) := by
    refine hw_le.trans ?_
    have hcast : ((∑ ρ ∈ zeroSet (T + 2), analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) =
        ∑ ρ ∈ zeroSet (T + 2), (analyticOrderNatAt riemannZeta ρ : ℝ) := by
      push_cast
      rfl
    rw [← hcast]
    exact hNbound (T + 2) (by linarith)
  have hSbound : ∑ ρ ∈ S, ‖zeroMult ρ * Phi g ρ‖ ≤
      16 * Cf * C0 * (Real.log T / T) := by
    have h1 : ∑ ρ ∈ S, ‖zeroMult ρ * Phi g ρ‖
        ≤ (C0 * (T + 2) * Real.log (T + 2)) * (4 * Cf / T ^ 2) := by
      refine hsum.trans ?_
      exact mul_le_mul_of_nonneg_right hw_bound (by positivity)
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

/-- Multiplicity-weighted ball/strip agreement from the multiplicity-weighted zero-counting
bound. -/
theorem ballStripAgreementMult_of_multZeroCounting (hN : MultZeroCountingBound) :
    BallStripAgreementMult := by
  intro g hg
  obtain ⟨Cf, hCfnn, hCf⟩ := WeilZeroConv.norm_Phi_le hg
  obtain ⟨C0, hC0pos, hN⟩ := hN
  have hloglim : Tendsto (fun T : ℝ => Real.log T / T) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hlim : Tendsto (fun T : ℝ => 16 * Cf * C0 * (Real.log T / T)) atTop (𝓝 0) := by
    simpa using hloglim.const_mul (16 * Cf * C0)
  have hnormlim : Tendsto (fun T : ℝ =>
      ‖(∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) -
        (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ)‖) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with T _
      exact norm_nonneg _
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
      exact norm_stripSub_ball_mult_le hg hCfnn hC0pos.le hCf hN hT
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnormlim

/-- Under simplicity of zeros, multiplicity-weighted ball/strip agreement follows from
`ZeroCountingBound`. -/
theorem ballStripAgreementMult_of_zeroCounting_of_simple
    (hN : WeilZeroConv.ZeroCountingBound) (hS : SimpleNontrivialZeros) :
    BallStripAgreementMult :=
  ballStripAgreementMult_of_multZeroCounting (multZeroCountingBound_of_zeroCounting_of_simple hN hS)

end WeilCritLineRe
