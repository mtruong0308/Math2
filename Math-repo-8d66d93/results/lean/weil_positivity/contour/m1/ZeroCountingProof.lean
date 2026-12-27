import Mathlib
import weil_explicit_formula
import ZeroCounting
import Growth

open Real Filter MeasureTheory Complex
open scoped Topology
open WeilEF

namespace ZC

lemma xiF_differentiable : Differentiable ℂ xiF := by
  unfold xiF
  have h : Differentiable ℂ completedRiemannZeta₀ := differentiable_completedZeta₀
  fun_prop

lemma xiF_zero : xiF 0 = 1 := by
  simp [xiF]

lemma xiF_one : xiF 1 = 1 := by
  simp [xiF]

lemma xiF_eq_zero {ρ : ℂ} (h0 : ρ ≠ 0) (h1 : ρ ≠ 1)
    (hΛ : completedRiemannZeta ρ = 0) : xiF ρ = 0 := by
  unfold xiF
  have hΛ0 : completedRiemannZeta₀ ρ = 1 / ρ + 1 / (1 - ρ) := by
    have heq := completedRiemannZeta_eq ρ
    rw [hΛ] at heq
    linear_combination -heq
  rw [hΛ0]
  have h1m : (1 : ℂ) - ρ ≠ 0 := by
    intro h; apply h1; linear_combination -h
  field_simp [h0, h1m]
  ring

lemma xiF_eq_zero_of_nontrivialZero {ρ : ℂ} (h : NontrivialZero ρ) : xiF ρ = 0 := by
  have hrepos : 0 < ρ.re := WeilZeroConv.nontrivialZero_re_pos h
  have hrelt : ρ.re < 1 := WeilZeroConv.nontrivialZero_re_lt_one h
  have h0 : ρ ≠ 0 := by
    intro hρ; rw [hρ] at hrepos; simp at hrepos
  have h1 : ρ ≠ 1 := by
    intro hρ; rw [hρ] at hrelt; simp at hrelt
  have hΛ : completedRiemannZeta ρ = 0 := by
    have hΓ : ρ.Gammaℝ ≠ 0 := Gammaℝ_ne_zero_of_re_pos hrepos
    have hζ : riemannZeta ρ = 0 := h.zeta_eq_zero
    have hdef := riemannZeta_def_of_ne_zero h0
    rw [hζ] at hdef
    exact (div_eq_zero_iff.mp hdef.symm).resolve_right hΓ
  exact xiF_eq_zero h0 h1 hΛ

lemma divisor_pos_at_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) {z : ℂ} {r : ℝ}
    (hz : f z = 0) (hzmem : z ∈ Metric.closedBall 0 r) :
    (1 : ℤ) ≤ MeromorphicOn.divisor f (Metric.closedBall 0 r) z := by
  have hana : AnalyticOnNhd ℂ f (Metric.closedBall 0 r) := fun w _ => hf.analyticAt w
  have hord0 : analyticOrderAt f z ≠ 0 := by
    intro h
    have hne : f z ≠ 0 := (AnalyticAt.analyticOrderAt_eq_zero (hf.analyticAt z)).mp h
    exact hne hz
  have hordtop : analyticOrderAt f z ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have hEqOn := (analyticOnNhd_univ_iff_differentiable.mpr hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ z) htop
    have : f 0 = 0 := hEqOn (Set.mem_univ 0)
    exact h0 this
  let n := analyticOrderAt f z
  have hn : n = (n.toNat : ℕ∞) := (ENat.natCast_toNat hordtop).symm
  have hnpos : 1 ≤ n.toNat := by
    by_contra h
    push Not at h
    have hzero : n.toNat = 0 := by omega
    apply hord0
    change n = 0
    rw [hn, hzero]
    simp
  have hord_eq : analyticOrderAt f z = ((n.toNat : ℕ) : ℕ∞) := hn
  have hdiv := MeromorphicOn.AnalyticOnNhd.divisor_apply hana hzmem
  rw [hdiv, hord_eq, ENat.map_natCast, WithTop.untop₀_coe]
  exact_mod_cast hnpos

theorem zeroCountingBound : WeilZeroConv.ZeroCountingBound := by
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
    have hzR : ‖z‖ = R := by
      rw [hz, abs_of_pos hRpos]
    have hz2 : 2 ≤ ‖z‖ := by rw [hzR]; linarith
    have h := hCg z hz2
    rwa [hzR] at h
  have hjensen := AnalyticOnNhd.sum_divisor_le (c := (0:ℂ)) (r := r) (R := R)
    (M := Real.exp (Cg * R * Real.log R)) (f := xiF)
    (by rw [abs_of_pos hrpos]; exact hrpos)
    (by rw [abs_of_pos hrpos, abs_of_pos hRpos]; exact hrR)
    hM1 hanaR hxi0 hsphere
  -- simplify the right-hand side of Jensen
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
  -- lower bound the divisor sum by the number of zeros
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
  have hgfin : Function.HasFiniteSupport (fun u : ℂ => if u ∈ WeilEF.zeroSet T then (1:ℤ) else 0) := by
    refine (WeilEF.zeroSet T).finite_toSet.subset ?_
    intro u hu
    simpa using hu
  have hle : (fun u : ℂ => if u ∈ WeilEF.zeroSet T then (1:ℤ) else 0) ≤ D := by
    intro u
    by_cases hu : u ∈ WeilEF.zeroSet T
    · simp only [if_pos hu]
      have huball : u ∈ Metric.closedBall 0 |r| := by
        rw [WeilEF.mem_zeroSet] at hu
        obtain ⟨hball, hnt⟩ := hu
        rw [Metric.mem_closedBall, dist_zero_right] at hball ⊢
        have : ‖u‖ ≤ T := hball
        have hr : |r| = r := abs_of_pos hrpos
        rw [hr, hrdef]
        linarith
      exact divisor_pos_at_zero hdiff hxi0 (xiF_eq_zero_of_nontrivialZero (WeilEF.mem_zeroSet.mp hu).2) huball
    · simp only [if_neg hu]
      exact hDnn u
  have hsum_le : ∑ᶠ u : ℂ, (fun u : ℂ => if u ∈ WeilEF.zeroSet T then (1:ℤ) else 0) u
      ≤ ∑ᶠ u : ℂ, D u := by
    exact finsum_le_finsum' hgfin hDfin hle
  have hgfinsum : ∑ᶠ u : ℂ, (fun u : ℂ => if u ∈ WeilEF.zeroSet T then (1:ℤ) else 0) u
      = ((WeilEF.zeroSet T).card : ℤ) := by
    have hsupp : Function.support (fun u : ℂ => if u ∈ WeilEF.zeroSet T then (1:ℤ) else 0)
        ⊆ ↑(WeilEF.zeroSet T) := by
      intro u hu
      simp only [Function.mem_support, ne_eq] at hu
      simpa using hu
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    simp
  have hcard_le : ((WeilEF.zeroSet T).card : ℤ) ≤ ∑ᶠ u : ℂ, D u := by
    rw [← hgfinsum]
    exact hsum_le
  have hcard_le_real : ((WeilEF.zeroSet T).card : ℝ) ≤ ((∑ᶠ u : ℂ, D u : ℤ) : ℝ) := by
    exact_mod_cast hcard_le
  -- final arithmetic
  have hfinal : Cg * R * Real.log R / Real.log 2 ≤ (9 * Cg / Real.log 2 + 1) * T * Real.log T := by
    have hT2 : (2:ℝ) ≤ T := hT
    have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
    have hRle : R ≤ 3 * T := by rw [hRdef]; linarith
    have hlogRle : Real.log R ≤ 3 * Real.log T := by
      have h1 : R ≤ 3 * T := hRle
      calc Real.log R ≤ Real.log (3 * T) := Real.log_le_log (by linarith) h1
        _ = Real.log 3 + Real.log T := Real.log_mul (by norm_num) (by linarith)
        _ ≤ 2 * Real.log T + Real.log T := by
            have hlog2le : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT2
            have hlog3 : Real.log 3 ≤ 2 * Real.log T := by
              have h3le : (3:ℝ) ≤ (2:ℝ) * 2 := by norm_num
              -- log 3 ≤ log 4 = 2 log 2 ≤ 2 log T
              have hl : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
              have h4 : Real.log 4 = 2 * Real.log 2 := by
                rw [show (4:ℝ) = 2 ^ (2:ℕ) by norm_num, Real.log_pow]; norm_num
              linarith
            linarith
        _ = 3 * Real.log T := by ring
    have hRlog : R * Real.log R ≤ 9 * T * Real.log T := by
      have h1 : R ≤ 3 * T := hRle
      have h2 : Real.log R ≤ 3 * Real.log T := hlogRle
      have h3 : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
      have h4 : 0 ≤ 3 * T := by positivity
      calc R * Real.log R ≤ (3 * T) * (3 * Real.log T) := mul_le_mul h1 h2 h3 h4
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
  calc ((WeilEF.zeroSet T).card : ℝ)
      ≤ ((∑ᶠ u : ℂ, D u : ℤ) : ℝ) := hcard_le_real
    _ ≤ Cg * R * Real.log R / Real.log 2 := hjensen'
    _ ≤ (9 * Cg / Real.log 2 + 1) * T * Real.log T := hfinal

end ZC
