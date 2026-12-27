import Mathlib
import weil_explicit_formula
import ZeroCounting
import Growth
import ZeroCountingProof

open Real Filter MeasureTheory Complex
open scoped Topology
open WeilEF

namespace ZC

lemma xiF_eq_mul_zeta_eventually {ρ : ℂ} (hρpos : 0 < ρ.re) (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    xiF =ᶠ[𝓝 ρ] fun z => (z * (z - 1) * z.Gammaℝ) * riemannZeta z := by
  have hre : ∀ᶠ z in 𝓝 ρ, 0 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hρpos
  have hne0 : ∀ᶠ z in 𝓝 ρ, z ≠ 0 := eventually_ne_nhds hρ0
  have hne1 : ∀ᶠ z in 𝓝 ρ, z ≠ 1 := eventually_ne_nhds hρ1
  filter_upwards [hre, hne0, hne1] with z hzre hz0 hz1
  have hΓ : z.Gammaℝ ≠ 0 := Gammaℝ_ne_zero_of_re_pos hzre
  -- xiF z = z(z-1)*Λ(z)
  have hxi : xiF z = z * (z - 1) * completedRiemannZeta z := by
    unfold xiF
    have heq := completedRiemannZeta_eq z
    have h1m : (1 : ℂ) - z ≠ 0 := by
      intro h; apply hz1; linear_combination -h
    field_simp [hz0, h1m] at heq ⊢
    linear_combination heq
  rw [hxi]
  have hdef := riemannZeta_def_of_ne_zero hz0
  rw [hdef]
  field_simp [hΓ]

lemma analyticOrderAt_xiF_eq_zeta {ρ : ℂ} (hρpos : 0 < ρ.re) (hρlt : ρ.re < 1) :
    analyticOrderAt xiF ρ = analyticOrderAt riemannZeta ρ := by
  have hρ0 : ρ ≠ 0 := by intro h; rw [h] at hρpos; simp at hρpos
  have hρ1 : ρ ≠ 1 := by intro h; rw [h] at hρlt; simp at hρlt
  have hev := xiF_eq_mul_zeta_eventually hρpos hρ0 hρ1
  have hΓana : AnalyticAt ℂ (fun z : ℂ => z.Gammaℝ) ρ := by
    have hΓdiffOn : DifferentiableOn ℂ (fun z : ℂ => z.Gammaℝ) {z : ℂ | 0 < z.re} := by
      intro z hz
      have hzre : 0 < z.re := Set.mem_setOf.mp hz
      have hinv : DifferentiableAt ℂ (fun z : ℂ => (z.Gammaℝ)⁻¹) z :=
        differentiable_Gammaℝ_inv.differentiableAt
      have hne : (z.Gammaℝ)⁻¹ ≠ 0 := inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hzre)
      have := hinv.inv hne
      have h2 : DifferentiableAt ℂ (fun z : ℂ => z.Gammaℝ) z := by
        simpa [Pi.inv_def, inv_inv] using this
      exact h2.differentiableWithinAt
    exact hΓdiffOn.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hρpos)
  have hana : AnalyticAt ℂ (fun z : ℂ => z * (z - 1) * z.Gammaℝ) ρ := by
    have h1 : AnalyticAt ℂ (fun z : ℂ => z * (z - 1)) ρ := by fun_prop
    exact h1.mul hΓana
  have hζana : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ (by simp [hρ1])
  have hval : (ρ * (ρ - 1) * ρ.Gammaℝ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (Gammaℝ_ne_zero_of_re_pos hρpos)
    · exact hρ0
    · intro h; apply hρ1; linear_combination h
  have hord0 : analyticOrderAt (fun z : ℂ => z * (z - 1) * z.Gammaℝ) ρ = 0 :=
    (AnalyticAt.analyticOrderAt_eq_zero hana).mpr hval
  rw [analyticOrderAt_congr hev]
  change analyticOrderAt ((fun z : ℂ => z * (z - 1) * z.Gammaℝ) * riemannZeta) ρ = analyticOrderAt riemannZeta ρ
  rw [analyticOrderAt_mul hana hζana, hord0, zero_add]

lemma divisor_xiF_eq_mult {ρ : ℂ} {r : ℝ} (hρpos : 0 < ρ.re) (hρlt : ρ.re < 1)
    (hρmem : ρ ∈ Metric.closedBall (0:ℂ) r) :
    (MeromorphicOn.divisor xiF (Metric.closedBall 0 r)) ρ
      = (analyticOrderNatAt riemannZeta ρ : ℤ) := by
  have hρ0 : ρ ≠ 0 := by intro h; rw [h] at hρpos; simp at hρpos
  have hρ1 : ρ ≠ 1 := by intro h; rw [h] at hρlt; simp at hρlt
  have hdiff : Differentiable ℂ xiF := xiF_differentiable
  have hana : AnalyticOnNhd ℂ xiF (Metric.closedBall 0 r) := fun w _ => hdiff.analyticAt w
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hana hρmem]
  have hordeq := analyticOrderAt_xiF_eq_zeta hρpos hρlt
  have htop : analyticOrderAt xiF ρ ≠ ⊤ := by
    rw [hordeq]
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1:ℂ)).isPreconnected
    have hEqOn := analyticOn_riemannZeta.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hconn (by simp [hρ1]) htop
    have h2 : riemannZeta 2 = 0 := hEqOn (by simp)
    exact (riemannZeta_ne_zero_of_one_le_re (by norm_num : (1:ℝ) ≤ 2)) h2
  have hcast : analyticOrderAt xiF ρ = ((analyticOrderNatAt xiF ρ : ℕ) : ℕ∞) :=
    (ENat.natCast_toNat htop).symm
  have hnat : analyticOrderNatAt xiF ρ = analyticOrderNatAt riemannZeta ρ := by
    simp only [analyticOrderNatAt, hordeq]
  rw [hcast, ENat.map_natCast, WithTop.untop₀_coe, hnat]

/-- Multiplicity-weighted Riemann–von Mangoldt bound for `zeroSet T`. -/
def MultZeroCountingBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    ((∑ ρ ∈ WeilEF.zeroSet T, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤ C * T * Real.log T

theorem multZeroCountingBound : MultZeroCountingBound := by
  obtain ⟨Cg, hCgpos, hCg⟩ := xiF_bound
  refine ⟨9 * Cg / Real.log 2 + 1, by
    have : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    positivity, ?_⟩
  intro T hT
  have hTpos : 0 < T := by linarith
  set r : ℝ := T + 1 with hrdef
  set R : ℝ := 2 * (T + 1) with hRdef
  have hrpos : 0 < r := by rw [hrdef]; linarith
  have hRpos : 0 < R := by rw [hRdef]; positivity
  have hrR : r < R := by rw [hRdef, hrdef]; linarith
  have hdiff : Differentiable ℂ xiF := xiF_differentiable
  have hanaR : AnalyticOnNhd ℂ xiF (Metric.closedBall 0 |R|) := by
    intro z _; exact hdiff.analyticAt z
  have hxi0 : xiF 0 ≠ 0 := by rw [xiF_zero]; norm_num
  have hM1 : 1 ≤ Real.exp (Cg * R * Real.log R) := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have h1 : 0 ≤ Cg := hCgpos.le
    have h2 : 0 ≤ R := hRpos.le
    have h3 : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
    positivity
  have hsphere : ∀ z ∈ Metric.sphere (0:ℂ) |R|, ‖xiF z‖ ≤ Real.exp (Cg * R * Real.log R) := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hzR : ‖z‖ = R := by rw [hz, abs_of_pos hRpos]
    have hz2 : 2 ≤ ‖z‖ := by rw [hzR]; linarith
    have h := hCg z hz2
    rwa [hzR] at h
  have hjensen := AnalyticOnNhd.sum_divisor_le (c := (0:ℂ)) (r := r) (R := R)
    (M := Real.exp (Cg * R * Real.log R)) (f := xiF)
    (by rw [abs_of_pos hrpos]; exact hrpos)
    (by rw [abs_of_pos hrpos, abs_of_pos hRpos]; exact hrR)
    hM1 hanaR hxi0 hsphere
  have hlog2pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hratio : R / r = 2 := by
    rw [hRdef, hrdef]
    field_simp [show (T:ℝ) + 1 ≠ 0 by linarith]
  have hlogratio : Real.log (R / r) = Real.log 2 := by rw [hratio]
  have hRHS : Real.log (Real.exp (Cg * R * Real.log R) / ‖xiF 0‖) / Real.log (R / r)
      = Cg * R * Real.log R / Real.log 2 := by
    rw [xiF_zero, norm_one, div_one, Real.log_exp, hlogratio]
  have hjensen' : ((∑ᶠ u, (MeromorphicOn.divisor xiF (Metric.closedBall 0 |r|)) u : ℤ) : ℝ)
      ≤ Cg * R * Real.log R / Real.log 2 := by
    rw [← hRHS]
    exact hjensen
  set D : ℂ → ℤ := fun u => (MeromorphicOn.divisor xiF (Metric.closedBall 0 |r|)) u with hDdef
  have hDnn : ∀ u : ℂ, 0 ≤ D u := by
    intro u
    exact (MeromorphicOn.AnalyticOnNhd.divisor_nonneg
      (f := xiF) (U := Metric.closedBall 0 |r|)
      (fun w _ => hdiff.analyticAt w)) u
  have hDfin : Function.HasFiniteSupport D := by
    have h := (Function.locallyFinsuppWithin.finiteSupport
      (MeromorphicOn.divisor xiF (Metric.closedBall 0 |r|)) (isCompact_closedBall 0 |r|))
    exact h
  set g : ℂ → ℤ := fun u => if u ∈ WeilEF.zeroSet T then
      (analyticOrderNatAt riemannZeta u : ℤ) else 0 with hgdef
  have hgfin : Function.HasFiniteSupport g := by
    refine (WeilEF.zeroSet T).finite_toSet.subset ?_
    intro u hu
    simp only [Function.mem_support, ne_eq] at hu
    by_contra hnot
    have hnot' : u ∉ WeilEF.zeroSet T := by simpa using hnot
    exact hu (by simp [g, hnot'])
  have hle : g ≤ D := by
    intro u
    by_cases hu : u ∈ WeilEF.zeroSet T
    · simp only [g, if_pos hu]
      have hu' := WeilEF.mem_zeroSet.mp hu
      have hρpos : 0 < u.re := WeilZeroConv.nontrivialZero_re_pos hu'.2
      have hρlt : u.re < 1 := WeilZeroConv.nontrivialZero_re_lt_one hu'.2
      have huball : u ∈ Metric.closedBall 0 |r| := by
        have hball : ‖u‖ ≤ T := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hu'.1
        rw [Metric.mem_closedBall, dist_zero_right]
        have hr : |r| = r := abs_of_pos hrpos
        rw [hr, hrdef]
        linarith
      have := divisor_xiF_eq_mult hρpos hρlt huball
      rw [hDdef]
      exact le_of_eq this.symm
    · simp only [g, if_neg hu]
      exact hDnn u
  have hsum_le : ∑ᶠ u : ℂ, g u ≤ ∑ᶠ u : ℂ, D u :=
    finsum_le_finsum' hgfin hDfin hle
  have hgfinsum : ∑ᶠ u : ℂ, g u = ((∑ ρ ∈ WeilEF.zeroSet T, analyticOrderNatAt riemannZeta ρ : ℕ) : ℤ) := by
    have hsupp : Function.support g ⊆ ↑(WeilEF.zeroSet T) := by
      intro u hu
      simp only [Function.mem_support, ne_eq] at hu
      by_contra hnot
      have hnot' : u ∉ WeilEF.zeroSet T := by simpa using hnot
      exact hu (by simp [g, hnot'])
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    simp [g]
  have hcard_le : ((∑ ρ ∈ WeilEF.zeroSet T, analyticOrderNatAt riemannZeta ρ : ℕ) : ℤ)
      ≤ ∑ᶠ u : ℂ, D u := by
    rw [← hgfinsum]
    exact hsum_le
  have hcard_le_real : ((∑ ρ ∈ WeilEF.zeroSet T, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ)
      ≤ ((∑ᶠ u : ℂ, D u : ℤ) : ℝ) := by
    exact_mod_cast hcard_le
  have hfinal : Cg * R * Real.log R / Real.log 2 ≤ (9 * Cg / Real.log 2 + 1) * T * Real.log T := by
    have hT2 : (2:ℝ) ≤ T := hT
    have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
    have hRle : R ≤ 3 * T := by rw [hRdef]; linarith
    have hlogRle : Real.log R ≤ 3 * Real.log T := by
      calc Real.log R ≤ Real.log (3 * T) := Real.log_le_log (by linarith) hRle
        _ = Real.log 3 + Real.log T := Real.log_mul (by norm_num) (by linarith)
        _ ≤ 2 * Real.log T + Real.log T := by
            have hlog2le : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT2
            have hlog3 : Real.log 3 ≤ 2 * Real.log T := by
              have hl : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
              have h4 : Real.log 4 = 2 * Real.log 2 := by
                rw [show (4:ℝ) = 2 ^ (2:ℕ) by norm_num, Real.log_pow]; norm_num
              linarith
            linarith
        _ = 3 * Real.log T := by ring
    have hRlog : R * Real.log R ≤ 9 * T * Real.log T := by
      have h3 : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
      have h4 : 0 ≤ 3 * T := by positivity
      calc R * Real.log R ≤ (3 * T) * (3 * Real.log T) := mul_le_mul hRle hlogRle h3 h4
        _ = 9 * T * Real.log T := by ring
    have hCgnn : 0 ≤ Cg := hCgpos.le
    have h1 : Cg * R * Real.log R ≤ Cg * (9 * T * Real.log T) := by
      have := mul_le_mul_of_nonneg_left hRlog hCgnn
      linarith
    have h2 : Cg * R * Real.log R / Real.log 2 ≤ 9 * Cg / Real.log 2 * T * Real.log T := by
      rw [div_le_iff₀ hlog2pos]
      have hrhs : 9 * Cg / Real.log 2 * T * Real.log T * Real.log 2 = 9 * Cg * T * Real.log T := by
        field_simp [hlog2pos.ne']
      rw [hrhs]
      have h1' : Cg * R * Real.log R ≤ 9 * Cg * T * Real.log T := by
        have := h1
        linarith
      exact h1'
    have h3 : 0 ≤ 9 * Cg / Real.log 2 * T * Real.log T := by positivity
    have h4 : 0 ≤ T * Real.log T := by positivity
    nlinarith [h2, h3, h4]
  calc ((∑ ρ ∈ WeilEF.zeroSet T, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ)
      ≤ ((∑ᶠ u : ℂ, D u : ℤ) : ℝ) := hcard_le_real
    _ ≤ Cg * R * Real.log R / Real.log 2 := hjensen'
    _ ≤ (9 * Cg / Real.log 2 + 1) * T * Real.log T := hfinal

end ZC
