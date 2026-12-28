import Mathlib
import TargetA

open Real MeasureTheory Filter Complex
open scoped Topology

open Classical

namespace TargetA

open XiBasic

lemma analyticOrderNatAt_xi_eq_zeta {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    analyticOrderNatAt XiBasic.xi ρ = analyticOrderNatAt riemannZeta ρ := by
  have hρ0 : ρ ≠ 0 := by
    intro h; rw [h] at h0; simp at h0
  have hρ1 : ρ ≠ 1 := by
    intro h; rw [h] at h1; simp at h1
  have hGamma_an : AnalyticAt ℂ Gammaℝ ρ := by
    rw [analyticAt_iff_eventually_differentiableAt]
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds h0] with z hz
    show DifferentiableAt ℂ (fun s : ℂ => (π : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)) z
    apply DifferentiableAt.mul
    · exact (differentiableAt_id.neg.div_const (2 : ℂ)).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    · have hnot : ∀ m : ℕ, z / 2 ≠ -(m : ℂ) := by
        intro m hm
        have hre := congrArg Complex.re hm
        simp at hre
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      exact (Complex.differentiableAt_Gamma (z / 2) hnot).comp z (by fun_prop)
  have hf_an : AnalyticAt ℂ (fun z : ℂ => (1 / 2) * z * (z - 1) * Gammaℝ z) ρ := by
    have hp : AnalyticAt ℂ (fun z : ℂ => (1 / 2) * z * (z - 1)) ρ := by fun_prop
    exact hp.mul hGamma_an
  have hfne : (1 / 2 : ℂ) * ρ * (ρ - 1) * Gammaℝ ρ ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · apply mul_ne_zero (by norm_num) hρ0
      · simpa using sub_ne_zero.mpr hρ1
    · exact Gammaℝ_ne_zero_of_re_pos h0
  have hzeta_an : AnalyticAt ℂ riemannZeta ρ := by
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_ne.mem_nhds hρ1] with z hz
    exact differentiableAt_riemannZeta hz
  have hord_f : analyticOrderAt (fun z : ℂ => (1 / 2) * z * (z - 1) * Gammaℝ z) ρ = 0 :=
    (hf_an.analyticOrderAt_eq_zero).mpr hfne
  have hev : XiBasic.xi =ᶠ[𝓝 ρ]
      (fun z => ((1 / 2) * z * (z - 1) * Gammaℝ z) * riemannZeta z) := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds h0,
      isOpen_ne.mem_nhds hρ0, isOpen_ne.mem_nhds hρ1] with z hzpos hz0 hz1
    have hzpos' : 0 < z.re := hzpos
    rw [XiBasic.xi_eq_mul_GammaR_zeta hz0 hz1 hzpos']
    ring
  have hord_eq : analyticOrderAt XiBasic.xi ρ = analyticOrderAt riemannZeta ρ := by
    rw [analyticOrderAt_congr hev]
    change analyticOrderAt ((fun z : ℂ => (1 / 2) * z * (z - 1) * Gammaℝ z) * riemannZeta) ρ = _
    rw [analyticOrderAt_mul hf_an hzeta_an, hord_f, zero_add]
  simp [analyticOrderNatAt, hord_eq]

theorem exists_multiplicity_zeroCountingBound :
    ∃ C > 0, ∀ T : ℝ, 2 ≤ T →
      (∑ ρ ∈ WeilEF.zeroSet T, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
        C * T * Real.log T := by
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
    exact ne_of_gt (one_le_divisor_xi hTnonneg hρ)
  have hsum_mult : ∑ ρ ∈ WeilEF.zeroSet T, (analyticOrderNatAt riemannZeta ρ : ℤ) ≤
      ∑ u ∈ hfin.toFinset, MeromorphicOn.divisor XiBasic.xi U u := by
    have h1 : ∑ ρ ∈ WeilEF.zeroSet T, (analyticOrderNatAt riemannZeta ρ : ℤ) =
        ∑ ρ ∈ WeilEF.zeroSet T, MeromorphicOn.divisor XiBasic.xi U ρ := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      have hρ' := hρ
      rw [WeilEF.mem_zeroSet] at hρ'
      have hpos : 0 < ρ.re := WeilZeroConv.nontrivialZero_re_pos hρ'.2
      have hlt : ρ.re < 1 := WeilZeroConv.nontrivialZero_re_lt_one hρ'.2
      rw [← analyticOrderNatAt_xi_eq_zeta hpos hlt]
      exact (divisor_xi_eq hTnonneg hρ).symm
    rw [h1]
    apply Finset.sum_le_sum_of_subset_of_nonneg hSsub
    intro u _ _
    exact hdivnonneg u
  have hsum_ge : (∑ ρ ∈ WeilEF.zeroSet T, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
      ((∑ᶠ u, MeromorphicOn.divisor XiBasic.xi U u : ℤ) : ℝ) := by
    have h := hsum_mult
    rw [← hsum_eq] at h
    exact_mod_cast h
  have hle : (∑ ρ ∈ WeilEF.zeroSet T, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
      Real.log (M / ‖XiBasic.xi 0‖) / Real.log ((2 * T) / T) := hsum_ge.trans hjensen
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
  calc (∑ ρ ∈ WeilEF.zeroSet T, (analyticOrderNatAt riemannZeta ρ : ℝ))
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

end TargetA
