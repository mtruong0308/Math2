import Mathlib
import weil_explicit_formula
import ZeroCounting
import Growth
import ZeroCountingProof

open Real Filter MeasureTheory Complex
open scoped Topology
open WeilEF

namespace WeilMultZC

/-! ## Multiplicity-weighted Riemann–von Mangoldt count from m1's `ZC` development -/

/-- `xiF s = s (s-1) completedRiemannZeta s` away from `0` and `1`. -/
lemma xiF_eq_mul_completed {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    ZC.xiF s = s * (s - 1) * completedRiemannZeta s := by
  unfold ZC.xiF
  rw [completedRiemannZeta_eq s]
  have h1s : (1 : ℂ) - s ≠ 0 := by
    intro h
    apply h1
    linear_combination -h
  field_simp [h0, h1s]
  ring

lemma analyticAt_GammaR {ρ : ℂ} (hρ : 0 < ρ.re) : AnalyticAt ℂ Gammaℝ ρ := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have hre : ∀ᶠ z : ℂ in 𝓝 ρ, 0 < z.re :=
    (Complex.continuous_re.continuousAt (x := ρ)).eventually (Ioi_mem_nhds hρ)
  filter_upwards [hre] with z hz
  have hπ : (↑Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz2 : ∀ m : ℕ, z / 2 ≠ -↑m := by
    intro m hm
    have := congrArg Complex.re hm
    simp at this
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  rw [show Gammaℝ = fun z : ℂ => (↑Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) from rfl]
  exact ((by fun_prop : DifferentiableAt ℂ (fun z : ℂ => -z / 2) z).const_cpow (Or.inl hπ)).mul
    ((Complex.differentiableAt_Gamma (z / 2) hz2).comp z (by fun_prop))

/-- Away from `1`, the analytic order of vanishing of `ζ` is finite. -/
lemma analyticOrderAt_riemannZeta_ne_top {z : ℂ} (hz : z ≠ 1) :
    analyticOrderAt riemannZeta z ≠ ⊤ := by
  have hpre : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hzmem : z ∈ ({1}ᶜ : Set ℂ) := by simpa using hz
  refine analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected hpre h2 hzmem ?_
  have h2an : AnalyticAt ℂ riemannZeta (2 : ℂ) := analyticOn_riemannZeta 2 h2
  rw [h2an.analyticOrderAt_eq_zero.mpr (riemannZeta_ne_zero_of_one_le_re (by simp))]
  exact ENat.zero_ne_top

/-- Local factorization of `ζ` at a nontrivial zero. -/
lemma zetaZeroMult_spec {ρ : ℂ} (hρ : NontrivialZero ρ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
      ∀ᶠ z in 𝓝 ρ, riemannZeta z = (z - ρ) ^ (analyticOrderNatAt riemannZeta ρ) * g z := by
  have hne1 : ρ ≠ 1 := hρ.2.1
  have haz : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ (by simpa using hne1)
  have hcast : analyticOrderAt riemannZeta ρ = (analyticOrderNatAt riemannZeta ρ : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt (analyticOrderAt_riemannZeta_ne_top hne1)).symm
  obtain ⟨g, hg_an, hg_ne, hg_eq⟩ := (haz.analyticOrderAt_eq_natCast).mp hcast
  refine ⟨g, hg_an, hg_ne, ?_⟩
  filter_upwards [hg_eq] with z hz
  simpa [smul_eq_mul] using hz

/-- At a nontrivial zero `ρ`, the multiplicity of `ρ` as a zero of `ζ` equals the
multiplicity of `ρ` as a zero of the entire function `xiF`. -/
lemma analyticOrderAt_xiF_eq {ρ : ℂ} (hρ : NontrivialZero ρ) :
    analyticOrderAt ZC.xiF ρ = (analyticOrderNatAt riemannZeta ρ : ℕ∞) := by
  have hrepos : 0 < ρ.re := WeilZeroConv.nontrivialZero_re_pos hρ
  have hrelt : ρ.re < 1 := WeilZeroConv.nontrivialZero_re_lt_one hρ
  have hρ0 : ρ ≠ 0 := by intro h; rw [h] at hrepos; simp at hrepos
  have hρ1 : ρ ≠ 1 := by intro h; rw [h] at hrelt; simp at hrelt
  obtain ⟨g, hg_an, hg_ne, hg_eq⟩ := zetaZeroMult_spec hρ
  have hΓan : AnalyticAt ℂ Gammaℝ ρ := analyticAt_GammaR hrepos
  have hΓne : Gammaℝ ρ ≠ 0 := Gammaℝ_ne_zero_of_re_pos hrepos
  -- the factor `h z = z (z-1) Γℝ z g z` is analytic and nonzero at `ρ`
  let h : ℂ → ℂ := fun z => z * (z - 1) * Gammaℝ z * g z
  have hh_an : AnalyticAt ℂ h ρ := by
    unfold h
    have h1 : AnalyticAt ℂ (fun z : ℂ => z) ρ := analyticAt_id
    have h2 : AnalyticAt ℂ (fun z : ℂ => z - 1) ρ := analyticAt_id.sub analyticAt_const
    exact ((h1.mul h2).mul hΓan).mul hg_an
  have hh_ne : h ρ ≠ 0 := by
    unfold h
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hρ0 (sub_ne_zero.mpr hρ1)) hΓne) hg_ne
  have hlocal : ∀ᶠ z in 𝓝 ρ, ZC.xiF z = (z - ρ) ^ (analyticOrderNatAt riemannZeta ρ) * h z := by
    have hne0 : ∀ᶠ z : ℂ in 𝓝 ρ, z ≠ 0 := isOpen_ne.mem_nhds hρ0
    have hne1 : ∀ᶠ z : ℂ in 𝓝 ρ, z ≠ 1 := isOpen_ne.mem_nhds hρ1
    have hrez : ∀ᶠ z : ℂ in 𝓝 ρ, 0 < z.re :=
      (Complex.continuous_re.continuousAt (x := ρ)).eventually (Ioi_mem_nhds hrepos)
    filter_upwards [hg_eq, hne0, hne1, hrez] with z hz hz0 hz1 hzre
    rw [xiF_eq_mul_completed hz0 hz1]
    have hdef := riemannZeta_def_of_ne_zero hz0
    -- Λ z = Γℝ z * ζ z
    have hΛ : completedRiemannZeta z = Gammaℝ z * riemannZeta z := by
      rw [hdef]
      field_simp [Gammaℝ_ne_zero_of_re_pos hzre]
    rw [hΛ, hz]
    unfold h
    ring
  have hxiF_an : AnalyticAt ℂ ZC.xiF ρ := Differentiable.analyticAt ZC.xiF_differentiable ρ
  exact (hxiF_an.analyticOrderAt_eq_natCast).mpr ⟨h, hh_an, hh_ne, hlocal⟩

end WeilMultZC

namespace WeilMultZC

/-- At a nontrivial zero, the divisor of `xiF` on any ball containing it equals the
multiplicity of `ρ` as a zero of `ζ`. -/
lemma divisor_xiF_eq {r : ℝ} {ρ : ℂ} (hρ : NontrivialZero ρ)
    (hρball : ρ ∈ Metric.closedBall 0 |r|) :
    MeromorphicOn.divisor ZC.xiF (Metric.closedBall 0 |r|) ρ =
      (analyticOrderNatAt riemannZeta ρ : ℤ) := by
  have hana : AnalyticOnNhd ℂ ZC.xiF (Metric.closedBall 0 |r|) :=
    fun w _ => Differentiable.analyticAt ZC.xiF_differentiable w
  have hdiv := MeromorphicOn.AnalyticOnNhd.divisor_apply hana hρball
  rw [hdiv, analyticOrderAt_xiF_eq hρ]
  rw [ENat.map_natCast, WithTop.untop₀_coe]

/-- Multiplicity-weighted Riemann–von Mangoldt zero-counting bound: the sum of the
multiplicities of the nontrivial zeros in the closed ball `|ρ| ≤ T` is `O(T log T)`. -/
def MultZeroCountingBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    ((∑ ρ ∈ WeilEF.zeroSet T, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤
      C * T * Real.log T

theorem multZeroCountingBound : MultZeroCountingBound := by
  obtain ⟨Cg, hCgpos, hCg⟩ := ZC.xiF_bound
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
  have hdiff : Differentiable ℂ ZC.xiF := ZC.xiF_differentiable
  have hanaR : AnalyticOnNhd ℂ ZC.xiF (Metric.closedBall 0 |R|) := by
    intro z _; exact Differentiable.analyticAt hdiff z
  have hxi0 : ZC.xiF 0 ≠ 0 := by rw [ZC.xiF_zero]; norm_num
  have hM1 : 1 ≤ Real.exp (Cg * R * Real.log R) := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have h1 : 0 ≤ Cg := hCgpos.le
    have h2 : 0 ≤ R := hRpos.le
    have h3 : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
    positivity
  have hsphere : ∀ z ∈ Metric.sphere (0:ℂ) |R|, ‖ZC.xiF z‖ ≤ Real.exp (Cg * R * Real.log R) := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hzR : ‖z‖ = R := by
      rw [hz, abs_of_pos hRpos]
    have hz2 : 2 ≤ ‖z‖ := by rw [hzR]; linarith
    have h := hCg z hz2
    rwa [hzR] at h
  have hjensen := AnalyticOnNhd.sum_divisor_le (c := (0:ℂ)) (r := r) (R := R)
    (M := Real.exp (Cg * R * Real.log R)) (f := ZC.xiF)
    (by rw [abs_of_pos hrpos]; exact hrpos)
    (by rw [abs_of_pos hrpos, abs_of_pos hRpos]; exact hrR)
    hM1 hanaR hxi0 hsphere
  -- simplify the right-hand side of Jensen
  have hlog2pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hratio : R / r = 2 := by
    rw [hRdef, hrdef]
    field_simp [show (T:ℝ) + 1 ≠ 0 by linarith]
  have hlogratio : Real.log (R / r) = Real.log 2 := by rw [hratio]
  have hRHS : Real.log (Real.exp (Cg * R * Real.log R) / ‖ZC.xiF 0‖) / Real.log (R / r)
      = Cg * R * Real.log R / Real.log 2 := by
    rw [ZC.xiF_zero, norm_one, div_one, Real.log_exp, hlogratio]
  have hjensen' : ((∑ᶠ u, (MeromorphicOn.divisor ZC.xiF (Metric.closedBall 0 |r|)) u : ℤ) : ℝ)
      ≤ Cg * R * Real.log R / Real.log 2 := by
    rw [← hRHS]
    exact hjensen
  -- lower bound the divisor sum by the multiplicity-weighted sum over `zeroSet T`
  set D : ℂ → ℤ := fun u => (MeromorphicOn.divisor ZC.xiF (Metric.closedBall 0 |r|)) u with hDdef
  have hDnn : ∀ u : ℂ, 0 ≤ D u := by
    intro u
    exact (MeromorphicOn.AnalyticOnNhd.divisor_nonneg
      (f := ZC.xiF) (U := Metric.closedBall 0 |r|)
      (fun w _ => Differentiable.analyticAt hdiff w)) u
  have hDfin : Function.HasFiniteSupport D := by
    have h := (Function.locallyFinsuppWithin.finiteSupport
      (MeromorphicOn.divisor ZC.xiF (Metric.closedBall 0 |r|)) (isCompact_closedBall 0 |r|))
    exact h
  set w : ℂ → ℤ := fun u => if u ∈ WeilEF.zeroSet T then
      (analyticOrderNatAt riemannZeta u : ℤ) else 0 with hwdef
  have hwfin : Function.HasFiniteSupport w := by
    refine (WeilEF.zeroSet T).finite_toSet.subset ?_
    intro u hu
    by_contra hnot
    have hmem : u ∉ WeilEF.zeroSet T := by simpa using hnot
    have hzero : w u = 0 := by simp [w, hmem]
    exact hu hzero
  have hle : w ≤ D := by
    intro u
    by_cases hu : u ∈ WeilEF.zeroSet T
    · simp only [w, if_pos hu]
      have huball : u ∈ Metric.closedBall 0 |r| := by
        rw [WeilEF.mem_zeroSet] at hu
        obtain ⟨hball, hnt⟩ := hu
        rw [Metric.mem_closedBall, dist_zero_right] at hball ⊢
        have : ‖u‖ ≤ T := hball
        have hr : |r| = r := abs_of_pos hrpos
        rw [hr, hrdef]
        linarith
      exact le_of_eq (divisor_xiF_eq (WeilEF.mem_zeroSet.mp hu).2 huball).symm
    · simp only [w, if_neg hu]
      exact hDnn u
  have hsum_le : ∑ᶠ u : ℂ, w u ≤ ∑ᶠ u : ℂ, D u :=
    finsum_le_finsum' hwfin hDfin hle
  have hw_finsum : ∑ᶠ u : ℂ, w u =
      ((∑ u ∈ WeilEF.zeroSet T, analyticOrderNatAt riemannZeta u : ℕ) : ℤ) := by
    have hsupp : Function.support w ⊆ ↑(WeilEF.zeroSet T) := by
      intro u hu
      by_contra hnot
      have hmem : u ∉ WeilEF.zeroSet T := by simpa using hnot
      have hzero : w u = 0 := by simp [w, hmem]
      exact hu hzero
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    push_cast
    refine Finset.sum_congr rfl ?_
    intro u hu
    simp [w, hu]
  have hsum_le_real : ((∑ u ∈ WeilEF.zeroSet T, analyticOrderNatAt riemannZeta u : ℕ) : ℝ)
      ≤ ((∑ᶠ u : ℂ, D u : ℤ) : ℝ) := by
    have h1 : ∑ u ∈ WeilEF.zeroSet T, analyticOrderNatAt riemannZeta u ≤ ∑ᶠ u : ℂ, D u := by
      rw [← hw_finsum]
      exact hsum_le
    exact_mod_cast h1
  -- final arithmetic (same as in `ZC.zeroCountingBound`)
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
  calc ((∑ ρ ∈ WeilEF.zeroSet T, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ)
      ≤ ((∑ᶠ u : ℂ, D u : ℤ) : ℝ) := hsum_le_real
    _ ≤ Cg * R * Real.log R / Real.log 2 := hjensen'
    _ ≤ (9 * Cg / Real.log 2 + 1) * T * Real.log T := hfinal

end WeilMultZC
