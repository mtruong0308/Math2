import Mathlib
import WeilEFBase
import ZeroCounting
import ZeroStructure
import XiBasic
import XiGrowth

open Real MeasureTheory Filter Complex
open scoped Topology

open Classical

namespace TargetA

open XiBasic

lemma xi_eq_zero_iff_nontrivialZero {ρ : ℂ} :
    XiBasic.xi ρ = 0 ↔ WeilEF.NontrivialZero ρ := by
  rw [XiBasic.xi_eq_zero_iff]
  constructor
  · rintro ⟨hz, hpos, hlt⟩
    refine ⟨mem_riemannZetaZeros.mpr hz, ?_, ?_⟩
    · intro h; rw [h] at hlt; simp at hlt
    · rintro ⟨n, rfl⟩
      have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      rw [hre] at hpos
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
  · intro h
    exact ⟨h.zeta_eq_zero, WeilZeroConv.nontrivialZero_re_pos h,
      WeilZeroConv.nontrivialZero_re_lt_one h⟩

lemma divisor_xi_eq {T : ℝ} (hT : 0 ≤ T) {ρ : ℂ}
    (hρ : ρ ∈ WeilEF.zeroSet T) :
    MeromorphicOn.divisor XiBasic.xi (Metric.closedBall (0:ℂ) |T|) ρ =
      (analyticOrderNatAt XiBasic.xi ρ : ℤ) := by
  rw [WeilEF.mem_zeroSet] at hρ
  have hρball : ρ ∈ Metric.closedBall (0:ℂ) T := hρ.1
  have hρmem : ρ ∈ Metric.closedBall (0:ℂ) |T| := by
    rw [Metric.mem_closedBall, dist_zero_right] at hρball ⊢
    rw [abs_of_nonneg hT]
    exact hρball
  have hf : AnalyticOnNhd ℂ XiBasic.xi (Metric.closedBall (0:ℂ) |T|) :=
    XiBasic.analyticOnNhd_xi.mono (Set.subset_univ _)
  have hzero : XiBasic.xi ρ = 0 := (xi_eq_zero_iff_nontrivialZero).mpr hρ.2
  have hat : AnalyticAt ℂ XiBasic.xi ρ := XiBasic.differentiable_xi.analyticAt ρ
  have hne0 : analyticOrderAt XiBasic.xi ρ ≠ 0 :=
    analyticOrderAt_ne_zero.mpr ⟨hat, hzero⟩
  have hnetop : analyticOrderAt XiBasic.xi ρ ≠ ⊤ := by
    intro htop
    have hev : XiBasic.xi =ᶠ[𝓝 ρ] 0 := analyticOrderAt_eq_top.mp htop
    have hzeroall := XiBasic.analyticOnNhd_xi.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ ρ) hev
    have h0 := hzeroall (Set.mem_univ (0:ℂ))
    rw [XiBasic.xi_zero] at h0
    norm_num at h0
  have hord : analyticOrderAt XiBasic.xi ρ = (analyticOrderNatAt XiBasic.xi ρ : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt hnetop).symm
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hρmem, hord]
  simp

lemma divisor_xi_nat_ne_zero {T : ℝ} (hT : 0 ≤ T) {ρ : ℂ}
    (hρ : ρ ∈ WeilEF.zeroSet T) : analyticOrderNatAt XiBasic.xi ρ ≠ 0 := by
  rw [WeilEF.mem_zeroSet] at hρ
  have hzero : XiBasic.xi ρ = 0 := (xi_eq_zero_iff_nontrivialZero).mpr hρ.2
  have hat : AnalyticAt ℂ XiBasic.xi ρ := XiBasic.differentiable_xi.analyticAt ρ
  intro h
  have hne0 : analyticOrderAt XiBasic.xi ρ ≠ 0 :=
    analyticOrderAt_ne_zero.mpr ⟨hat, hzero⟩
  apply hne0
  have hnetop : analyticOrderAt XiBasic.xi ρ ≠ ⊤ := by
    intro htop
    have hev : XiBasic.xi =ᶠ[𝓝 ρ] 0 := analyticOrderAt_eq_top.mp htop
    have hzeroall := XiBasic.analyticOnNhd_xi.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ ρ) hev
    have h0 := hzeroall (Set.mem_univ (0:ℂ))
    rw [XiBasic.xi_zero] at h0
    norm_num at h0
  rw [(Nat.cast_analyticOrderNatAt hnetop).symm, h]
  rfl

lemma one_le_divisor_xi {T : ℝ} (hT : 0 ≤ T) {ρ : ℂ}
    (hρ : ρ ∈ WeilEF.zeroSet T) :
    (1 : ℤ) ≤ MeromorphicOn.divisor XiBasic.xi (Metric.closedBall (0:ℂ) |T|) ρ := by
  rw [divisor_xi_eq hT hρ]
  have hn := divisor_xi_nat_ne_zero hT hρ
  have hn1 : 1 ≤ analyticOrderNatAt XiBasic.xi ρ := Nat.one_le_iff_ne_zero.mpr hn
  exact_mod_cast hn1

theorem zeroCountingBound : WeilZeroConv.ZeroCountingBound := by
  obtain ⟨C0, hC0, hbound⟩ := XiBasic.exists_xi_bound
  have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨(12 * C0 + 1) / Real.log 2 + 1, by positivity, fun T hT => ?_⟩
  have hTpos : 0 < T := by linarith
  have hTnonneg : 0 ≤ T := by linarith
  have hrpos : 0 < |T| := by rw [abs_of_pos hTpos]; linarith
  have hrltR : |T| < |2 * T| := by
    rw [abs_of_pos (by linarith : (0:ℝ) < 2 * T), abs_of_pos hTpos]
    linarith
  set M : ℝ := Real.exp (C0 * (2 * T + 3) * Real.log (2 * T + 3)) with hM
  have hM1 : 1 ≤ M := by
    apply Real.one_le_exp
    apply mul_nonneg
    · apply mul_nonneg hC0.le (by linarith)
    · apply Real.log_nonneg; linarith
  have hf : AnalyticOnNhd ℂ XiBasic.xi (Metric.closedBall (0:ℂ) |2 * T|) :=
    XiBasic.analyticOnNhd_xi.mono (Set.subset_univ _)
  have hf0 : XiBasic.xi 0 ≠ 0 := by rw [XiBasic.xi_zero]; norm_num
  have hfb : ∀ z ∈ Metric.sphere (0:ℂ) |2 * T|, ‖XiBasic.xi z‖ ≤ M := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have h2T : |2 * T| = 2 * T := abs_of_pos (by linarith)
    rw [h2T] at hz
    have h2 : 2 ≤ ‖z‖ := by rw [hz]; linarith
    have h := hbound z h2
    rwa [hz] at h
  have hjensen := AnalyticOnNhd.sum_divisor_le (c := (0:ℂ)) (r := T) (R := 2 * T) (M := M)
    (f := XiBasic.xi) (by rw [abs_of_pos hTpos]; linarith) hrltR hM1 hf hf0 hfb
  have hxi0 : ‖XiBasic.xi 0‖ = 1 / 2 := by rw [XiBasic.xi_zero]; norm_num
  set U : Set ℂ := Metric.closedBall (0:ℂ) |T| with hU
  have hfU : AnalyticOnNhd ℂ XiBasic.xi U :=
    XiBasic.analyticOnNhd_xi.mono (Set.subset_univ _)
  have hfin : (Function.support (fun u => MeromorphicOn.divisor XiBasic.xi U u)).Finite :=
    hfU.meromorphicOn.divisor_support_finite_of_subset (isCompact_closedBall (0:ℂ) |T|) (subset_refl U)
  have hdivnonneg : ∀ u, 0 ≤ MeromorphicOn.divisor XiBasic.xi U u :=
    fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfU u
  have hsum_eq : ∑ᶠ u, MeromorphicOn.divisor XiBasic.xi U u =
      ∑ u ∈ hfin.toFinset, MeromorphicOn.divisor XiBasic.xi U u := by
    apply finsum_eq_sum_of_support_subset
    intro x hx
    exact hfin.mem_toFinset.mpr hx
  have hSsub : WeilEF.zeroSet T ⊆ hfin.toFinset := by
    intro ρ hρ
    rw [Set.Finite.mem_toFinset]
    rw [Function.mem_support]
    have h1 := one_le_divisor_xi hTnonneg hρ
    exact ne_of_gt h1
  have hsum_ge : ((WeilEF.zeroSet T).card : ℤ) ≤
      ∑ u ∈ hfin.toFinset, MeromorphicOn.divisor XiBasic.xi U u := by
    have h1 : ∑ ρ ∈ WeilEF.zeroSet T, (1:ℤ) ≤
        ∑ ρ ∈ WeilEF.zeroSet T, MeromorphicOn.divisor XiBasic.xi U ρ :=
      Finset.sum_le_sum (fun ρ hρ => one_le_divisor_xi hTnonneg hρ)
    have h2 : ∑ ρ ∈ WeilEF.zeroSet T, MeromorphicOn.divisor XiBasic.xi U ρ ≤
        ∑ u ∈ hfin.toFinset, MeromorphicOn.divisor XiBasic.xi U u := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hSsub
      intro u _ _
      exact hdivnonneg u
    simpa using h1.trans h2
  have hcard_le : ((WeilEF.zeroSet T).card : ℝ) ≤
      ((∑ᶠ u, MeromorphicOn.divisor XiBasic.xi U u : ℤ) : ℝ) := by
    have h := hsum_ge
    rw [← hsum_eq] at h
    exact_mod_cast h
  have hle : ((WeilEF.zeroSet T).card : ℝ) ≤
      Real.log (M / ‖XiBasic.xi 0‖) / Real.log ((2 * T) / T) := hcard_le.trans hjensen
  rw [hxi0, show (2 * T) / T = 2 by field_simp] at hle
  have hlog2M : Real.log (2 * M) = Real.log 2 + C0 * (2 * T + 3) * Real.log (2 * T + 3) := by
    rw [hM, Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
  have hlog2 : Real.log (M / (1/2)) = Real.log (2 * M) := by
    congr 1; field_simp
  have hlogT : Real.log 2 ≤ Real.log T := Real.log_le_log zero_lt_two hT
  have hlogTnonneg : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hbound_num : Real.log 2 + C0 * (2 * T + 3) * Real.log (2 * T + 3) ≤
      (12 * C0 + 1) * T * Real.log T := by
    have h1 : 2 * T + 3 ≤ 4 * T := by linarith
    have h2 : Real.log (2 * T + 3) ≤ 3 * Real.log T := by
      calc Real.log (2 * T + 3) ≤ Real.log (4 * T) := Real.log_le_log (by linarith) h1
        _ = Real.log 4 + Real.log T := Real.log_mul (by norm_num) (by positivity)
        _ = 2 * Real.log 2 + Real.log T := by
            rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        _ ≤ 3 * Real.log T := by linarith
    have h3 : C0 * (2 * T + 3) * Real.log (2 * T + 3) ≤
        C0 * (4 * T) * (3 * Real.log T) := by
      apply mul_le_mul _ h2 (Real.log_nonneg (by linarith)) (by positivity)
      exact mul_le_mul_of_nonneg_left h1 hC0.le
    have h4 : Real.log 2 ≤ T * Real.log T := by
      have hTlog : Real.log T ≤ T * Real.log T :=
        le_mul_of_one_le_left hlogTnonneg (by linarith)
      linarith
    nlinarith [h3, h4, hC0, hlogTnonneg]
  have hTlog_nonneg : 0 ≤ T * Real.log T := mul_nonneg (by linarith) hlogTnonneg
  calc ((WeilEF.zeroSet T).card : ℝ)
      ≤ Real.log (M / (1 / 2)) / Real.log 2 := hle
    _ = Real.log (2 * M) / Real.log 2 := by rw [hlog2]
    _ ≤ ((12 * C0 + 1) / Real.log 2) * (T * Real.log T) := by
        rw [div_le_iff₀ hlog2pos]
        rw [hlog2M]
        calc Real.log 2 + C0 * (2 * T + 3) * Real.log (2 * T + 3)
            ≤ (12 * C0 + 1) * T * Real.log T := hbound_num
          _ = ((12 * C0 + 1) / Real.log 2) * (T * Real.log T) * Real.log 2 := by
              field_simp
    _ ≤ ((12 * C0 + 1) / Real.log 2 + 1) * T * Real.log T := by
        nlinarith [hTlog_nonneg]

theorem weilConvergence : WeilEF.WeilConvergence :=
  WeilZeroConv.weilConvergence_of_zeroCounting zeroCountingBound

end TargetA
