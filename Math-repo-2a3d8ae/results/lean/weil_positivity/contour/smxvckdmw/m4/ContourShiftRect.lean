import Contour
import RectResidue
import ZetaLocal
import WeilZeroConv

open MeasureTheory Complex Real Filter
open scoped Topology Interval ContDiff
open Set Filter

set_option maxHeartbeats 1200000

namespace WeilContourShift

open WeilEF WeilContour RectTest ZetaLocal WeilZeroConv

noncomputable def zeroMult (ρ : ℂ) : ℕ := analyticOrderNatAt riemannZeta ρ

noncomputable def rectZeros (a b T : ℝ) : Finset ℂ :=
  (zeroSet (|a| + |b| + |T| + 2)).filter
    (fun ρ => a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T)

noncomputable def rectResidue (g : ℝ → ℝ) (p : ℂ) : ℂ :=
  if p = 1 then Phi g 1 else -((zeroMult p : ℕ) : ℂ) * Phi g p

lemma analyticAt_logDeriv {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hne : f z ≠ 0) :
    AnalyticAt ℂ (logDeriv f) z := by
  have h1 : AnalyticAt ℂ (deriv f) z := hf.deriv
  have h2 : AnalyticAt ℂ (fun w => deriv f w / f w) z := h1.div hf hne
  convert h2 using 1
  ext w
  simp [logDeriv]

lemma eventually_norm_le_of_continuousAt {f : ℂ → ℂ} {p : ℂ} (h : ContinuousAt f p) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 p, ‖f z‖ ≤ C := by
  rcases Metric.continuousAt_iff.mp h 1 zero_lt_one with ⟨δ, hδ, hbd⟩
  refine ⟨‖f p‖ + 1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds p hδ] with z hz
  have hdist : dist (f z) (f p) < 1 := hbd hz
  rw [dist_eq_norm] at hdist
  calc ‖f z‖ = ‖(f z - f p) + f p‖ := by ring_nf
    _ ≤ ‖f z - f p‖ + ‖f p‖ := norm_add_le _ _
    _ ≤ 1 + ‖f p‖ := by linarith
    _ = ‖f p‖ + 1 := by ring

lemma Phi_slope_bound {g : ℝ → ℝ} (hg : EvenRealTest g) (p : ℂ) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] p, ‖(Phi g z - Phi g p) / (z - p)‖ ≤ C := by
  have hdiff : DifferentiableAt ℂ (fun w => Phi g w) p := Phi_differentiable hg p
  have hcont : ContinuousAt (dslope (fun w => Phi g w) p) p :=
    continuousAt_dslope_same.2 hdiff
  obtain ⟨C, hC⟩ := eventually_norm_le_of_continuousAt hcont
  refine ⟨C, ?_⟩
  filter_upwards [hC.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzp
  have hsl : (Phi g z - Phi g p) / (z - p) = dslope (fun w => Phi g w) p z := by
    rw [dslope_of_ne _ hzp]
    simp [slope, div_eq_mul_inv, mul_comm]
  rwa [hsl]

lemma local_bound_at_zero {g : ℝ → ℝ} (hg : EvenRealTest g) {p : ℂ}
    (hp1 : p ≠ 1) (hζ : riemannZeta p = 0) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] p,
      ‖(-logDeriv riemannZeta z) * Phi g z +
        ((analyticOrderNatAt riemannZeta p : ℕ) : ℂ) * Phi g p / (z - p)‖ ≤ C := by
  obtain ⟨u, hu, hune, hfac⟩ := ZetaLocal.riemannZeta_local_factor' hp1
  have hlog := ZetaLocal.logDeriv_eventuallyEq_of_factor (f := riemannZeta) (u := u)
    (z0 := p) (m := analyticOrderNatAt riemannZeta p) hfac hu hune
  obtain ⟨C1, hC1⟩ := Phi_slope_bound hg p
  have hlogu : AnalyticAt ℂ (logDeriv u) p := analyticAt_logDeriv hu hune
  have hprodcont : ContinuousAt (fun z : ℂ => (logDeriv u z) * Phi g z) p :=
    hlogu.continuousAt.mul (Phi_differentiable hg p).continuousAt
  obtain ⟨C2, hC2⟩ := eventually_norm_le_of_continuousAt hprodcont
  refine ⟨((analyticOrderNatAt riemannZeta p : ℕ) : ℝ) * (max C1 0) + (max C2 0), ?_⟩
  filter_upwards [hlog, hC1, hC2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with z hz hz1 hz2 hzp
  have hEq : (-logDeriv riemannZeta z) * Phi g z +
        ((analyticOrderNatAt riemannZeta p : ℕ) : ℂ) * Phi g p / (z - p)
      = -((analyticOrderNatAt riemannZeta p : ℕ) : ℂ) * ((Phi g z - Phi g p) / (z - p)) -
          (logDeriv u z) * Phi g z := by
    rw [hz]
    have hzne : z - p ≠ 0 := sub_ne_zero.mpr hzp
    field_simp [hzne]
    ring
  rw [hEq]
  have hmn : (0 : ℝ) ≤ ((analyticOrderNatAt riemannZeta p : ℕ) : ℝ) := Nat.cast_nonneg _
  calc ‖-((analyticOrderNatAt riemannZeta p : ℕ) : ℂ) * ((Phi g z - Phi g p) / (z - p)) -
          (logDeriv u z) * Phi g z‖
      ≤ ‖((analyticOrderNatAt riemannZeta p : ℕ) : ℂ) * ((Phi g z - Phi g p) / (z - p))‖ +
          ‖(logDeriv u z) * Phi g z‖ := by
        simpa [neg_mul, norm_neg] using norm_sub_le
          (-(((analyticOrderNatAt riemannZeta p : ℕ) : ℂ) * ((Phi g z - Phi g p) / (z - p))))
          ((logDeriv u z) * Phi g z)
    _ = ((analyticOrderNatAt riemannZeta p : ℕ) : ℝ) *
          ‖(Phi g z - Phi g p) / (z - p)‖ + ‖(logDeriv u z) * Phi g z‖ := by
        rw [norm_mul, Complex.norm_natCast]
    _ ≤ ((analyticOrderNatAt riemannZeta p : ℕ) : ℝ) * (max C1 0) + max C2 0 := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (le_trans hz1 (le_max_left C1 0)) hmn
        · exact le_trans hz2 (le_max_left C2 0)

lemma local_bound_at_one {g : ℝ → ℝ} (hg : EvenRealTest g) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] (1 : ℂ),
      ‖(-logDeriv riemannZeta z) * Phi g z - Phi g 1 / (z - 1)‖ ≤ C := by
  have hlog := ZetaLocal.neg_logDeriv_zeta_eventuallyEq_one
  obtain ⟨C1, hC1⟩ := Phi_slope_bound hg 1
  have hv := ZetaLocal.analyticAt_zetaAtOneFactor
  have hvne : ZetaLocal.zetaAtOneFactor 1 ≠ 0 := by
    rw [ZetaLocal.zetaAtOneFactor_one]; norm_num
  have hlogv : AnalyticAt ℂ (logDeriv ZetaLocal.zetaAtOneFactor) 1 := analyticAt_logDeriv hv hvne
  have hprodcont : ContinuousAt
      (fun z : ℂ => (logDeriv ZetaLocal.zetaAtOneFactor z) * Phi g z) 1 :=
    hlogv.continuousAt.mul (Phi_differentiable hg 1).continuousAt
  obtain ⟨C2, hC2⟩ := eventually_norm_le_of_continuousAt hprodcont
  refine ⟨max C1 0 + max C2 0, ?_⟩
  filter_upwards [hlog, hC1, hC2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with z hz hz1 hz2 hzne
  have hEq : (-logDeriv riemannZeta z) * Phi g z - Phi g 1 / (z - 1)
      = (Phi g z - Phi g 1) / (z - 1) -
          (logDeriv ZetaLocal.zetaAtOneFactor z) * Phi g z := by
    rw [hz]
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hzne
    field_simp [hz1']
    ring
  rw [hEq]
  calc ‖(Phi g z - Phi g 1) / (z - 1) -
          (logDeriv ZetaLocal.zetaAtOneFactor z) * Phi g z‖
      ≤ ‖(Phi g z - Phi g 1) / (z - 1)‖ +
          ‖(logDeriv ZetaLocal.zetaAtOneFactor z) * Phi g z‖ := norm_sub_le _ _
    _ ≤ max C1 0 + max C2 0 := by
        exact add_le_add (le_trans hz1 (le_max_left C1 0)) (le_trans hz2 (le_max_left C2 0))



lemma eventually_norm_finset_sum_le {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    {l : Filter ℂ} (h : ∀ q ∈ S, ∃ C : ℝ, ∀ᶠ z in l, ‖f q z‖ ≤ C) :
    ∃ C : ℝ, ∀ᶠ z in l, ‖∑ q ∈ S, f q z‖ ≤ C := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨0, ?_⟩
      filter_upwards with z
      simp
  | insert q S hqS ih =>
      have hq := h q (Finset.mem_insert_self q S)
      have hS : ∀ r ∈ S, ∃ C : ℝ, ∀ᶠ z in l, ‖f r z‖ ≤ C :=
        fun r hr => h r (Finset.mem_insert_of_mem hr)
      obtain ⟨Cq, hCq⟩ := hq
      obtain ⟨CS, hCS⟩ := ih hS
      refine ⟨max Cq 0 + max CS 0, ?_⟩
      filter_upwards [hCq, hCS] with z hzq hzs
      rw [Finset.sum_insert hqS]
      calc ‖f q z + ∑ r ∈ S, f r z‖ ≤ ‖f q z‖ + ‖∑ r ∈ S, f r z‖ := norm_add_le _ _
        _ ≤ max Cq 0 + max CS 0 := by
            apply add_le_add
            · exact le_trans hzq (le_max_left Cq 0)
            · exact le_trans hzs (le_max_left CS 0)

lemma one_not_mem_rectZeros (a b T : ℝ) : (1 : ℂ) ∉ rectZeros a b T := by
  intro h
  rw [rectZeros, Finset.mem_filter] at h
  have hz := (mem_zeroSet.mp h.1).2.zeta_eq_zero
  exact riemannZeta_one_ne_zero hz

lemma mem_openRect_of_mem_rectZeros {a b T : ℝ} {r : ℂ} (h : r ∈ rectZeros a b T) :
    r ∈ openRect a b T := by
  rw [rectZeros, Finset.mem_filter] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

lemma zeta_zero_of_mem_rectZeros {a b T : ℝ} {r : ℂ} (h : r ∈ rectZeros a b T) :
    riemannZeta r = 0 := by
  rw [rectZeros, Finset.mem_filter] at h
  exact (mem_zeroSet.mp h.1).2.zeta_eq_zero

lemma local_bound_f {g : ℝ → ℝ} (hg : EvenRealTest g) {a b T : ℝ} (ha : 0 < a) (hT : 0 < T)
    {p : ℂ} (hp : p ∈ insert (1 : ℂ) (rectZeros a b T)) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] p,
      ‖(-logDeriv riemannZeta z) * Phi g z -
        ∑ q ∈ insert (1 : ℂ) (rectZeros a b T), rectResidue g q / (z - q)‖ ≤ C := by
  classical
  by_cases hp1 : p = 1
  · subst hp1
    obtain ⟨C1, hC1⟩ := local_bound_at_one hg
    have h1not : (1 : ℂ) ∉ rectZeros a b T := one_not_mem_rectZeros a b T
    have hsum : ∃ C2 : ℝ, ∀ᶠ z in 𝓝[≠] (1 : ℂ),
        ‖∑ q ∈ rectZeros a b T, rectResidue g q / (z - q)‖ ≤ C2 := by
      apply eventually_norm_finset_sum_le (l := 𝓝[≠] (1 : ℂ))
      intro q hq
      have hq1 : q ≠ 1 := fun h => h1not (h ▸ hq)
      have hcont : ContinuousAt (fun z : ℂ => rectResidue g q / (z - q)) 1 := by
        have hlin : ContinuousAt (fun z : ℂ => z - q) 1 :=
          continuousAt_id.sub continuousAt_const
        exact continuousAt_const.div hlin (sub_ne_zero.mpr (Ne.symm hq1))
      obtain ⟨Cq, hCq⟩ := eventually_norm_le_of_continuousAt hcont
      exact ⟨Cq, hCq.filter_mono nhdsWithin_le_nhds⟩
    obtain ⟨C2, hC2⟩ := hsum
    refine ⟨max C1 0 + max C2 0, ?_⟩
    filter_upwards [hC1, hC2, self_mem_nhdsWithin] with z hz1 hz2 hzne
    have hsplit : (∑ q ∈ insert (1 : ℂ) (rectZeros a b T), rectResidue g q / (z - q))
        = Phi g 1 / (z - 1) + ∑ q ∈ rectZeros a b T, rectResidue g q / (z - q) := by
      rw [Finset.sum_insert h1not]
      simp [rectResidue]
    rw [hsplit]
    have halg : (-logDeriv riemannZeta z) * Phi g z -
          (Phi g 1 / (z - 1) + ∑ q ∈ rectZeros a b T, rectResidue g q / (z - q))
        = ((-logDeriv riemannZeta z) * Phi g z - Phi g 1 / (z - 1)) -
          ∑ q ∈ rectZeros a b T, rectResidue g q / (z - q) := by ring
    rw [halg]
    calc ‖((-logDeriv riemannZeta z) * Phi g z - Phi g 1 / (z - 1)) -
          ∑ q ∈ rectZeros a b T, rectResidue g q / (z - q)‖
        ≤ ‖(-logDeriv riemannZeta z) * Phi g z - Phi g 1 / (z - 1)‖ +
            ‖∑ q ∈ rectZeros a b T, rectResidue g q / (z - q)‖ := norm_sub_le _ _
      _ ≤ max C1 0 + max C2 0 := by
          apply add_le_add
          · exact le_trans hz1 (le_max_left C1 0)
          · exact le_trans hz2 (le_max_left C2 0)
  · have hpR : p ∈ rectZeros a b T := by
      rcases Finset.mem_insert.mp hp with h | h
      · exact absurd h hp1
      · exact h
    have hpopen := mem_openRect_of_mem_rectZeros hpR
    have hζp : riemannZeta p = 0 := zeta_zero_of_mem_rectZeros hpR
    obtain ⟨C1, hC1⟩ := local_bound_at_zero hg hp1 hζp
    -- bound the remaining sum over S.erase p
    have hsum : ∃ C2 : ℝ, ∀ᶠ z in 𝓝[≠] p,
        ‖∑ q ∈ (insert (1 : ℂ) (rectZeros a b T)).erase p,
          rectResidue g q / (z - q)‖ ≤ C2 := by
      apply eventually_norm_finset_sum_le (l := 𝓝[≠] p)
      intro q hq
      have hqne : q ≠ p := (Finset.mem_erase.mp hq).1
      have hcont : ContinuousAt (fun z : ℂ => rectResidue g q / (z - q)) p := by
        have hlin : ContinuousAt (fun z : ℂ => z - q) p :=
          continuousAt_id.sub continuousAt_const
        exact continuousAt_const.div hlin (sub_ne_zero.mpr (Ne.symm hqne))
      obtain ⟨Cq, hCq⟩ := eventually_norm_le_of_continuousAt hcont
      exact ⟨Cq, hCq.filter_mono nhdsWithin_le_nhds⟩
    obtain ⟨C2, hC2⟩ := hsum
    refine ⟨max C1 0 + max C2 0, ?_⟩
    filter_upwards [hC1, hC2, self_mem_nhdsWithin] with z hz1 hz2 hzne
    have hpeme : p ∈ insert (1 : ℂ) (rectZeros a b T) := Finset.mem_insert_of_mem hpR
    have hsplit : (∑ q ∈ insert (1 : ℂ) (rectZeros a b T), rectResidue g q / (z - q))
        = rectResidue g p / (z - p) +
            ∑ q ∈ (insert (1 : ℂ) (rectZeros a b T)).erase p, rectResidue g q / (z - q) := by
      conv_lhs => rw [← Finset.insert_erase hpeme]
      rw [Finset.sum_insert (Finset.notMem_erase p _)]
    rw [hsplit]
    have hcp : rectResidue g p = -((analyticOrderNatAt riemannZeta p : ℕ) : ℂ) * Phi g p := by
      simp [rectResidue, zeroMult, hp1]
    rw [hcp]
    have halg : (-logDeriv riemannZeta z) * Phi g z -
          (-((analyticOrderNatAt riemannZeta p : ℕ) : ℂ) * Phi g p / (z - p) +
            ∑ q ∈ (insert (1 : ℂ) (rectZeros a b T)).erase p,
              rectResidue g q / (z - q))
        = ((-logDeriv riemannZeta z) * Phi g z +
              ((analyticOrderNatAt riemannZeta p : ℕ) : ℂ) * Phi g p / (z - p)) -
            ∑ q ∈ (insert (1 : ℂ) (rectZeros a b T)).erase p,
              rectResidue g q / (z - q) := by ring
    rw [halg]
    calc ‖((-logDeriv riemannZeta z) * Phi g z +
              ((analyticOrderNatAt riemannZeta p : ℕ) : ℂ) * Phi g p / (z - p)) -
            ∑ q ∈ (insert (1 : ℂ) (rectZeros a b T)).erase p,
              rectResidue g q / (z - q)‖
        ≤ ‖(-logDeriv riemannZeta z) * Phi g z +
              ((analyticOrderNatAt riemannZeta p : ℕ) : ℂ) * Phi g p / (z - p)‖ +
            ‖∑ q ∈ (insert (1 : ℂ) (rectZeros a b T)).erase p,
              rectResidue g q / (z - q)‖ := norm_sub_le _ _
      _ ≤ max C1 0 + max C2 0 := by
          apply add_le_add
          · exact le_trans hz1 (le_max_left C1 0)
          · exact le_trans hz2 (le_max_left C2 0)


lemma zeta_zero_mem_rectZeros {a b T : ℝ} {ρ : ℂ} (ha : 0 < a) (hT : 0 < T)
    (hρ : ρ ∈ openRect a b T) (hζ : riemannZeta ρ = 0) : ρ ∈ rectZeros a b T := by
  rw [rectZeros, Finset.mem_filter]
  refine ⟨?_, hρ.1, hρ.2.1, hρ.2.2.1, hρ.2.2.2⟩
  rw [mem_zeroSet]
  constructor
  · rw [Metric.mem_closedBall, dist_zero_right]
    have hre0 : 0 < ρ.re := lt_trans ha hρ.1
    have hre1 : ρ.re < 1 := by
      by_contra hle
      push_neg at hle
      exact riemannZeta_ne_zero_of_one_le_re hle hζ
    have hreabs : |ρ.re| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have himabs : |ρ.im| ≤ T := by
      rw [abs_le]; constructor <;> linarith [hρ.2.2.1, hρ.2.2.2]
    have hnorm : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := by
      calc ‖ρ‖ = ‖(ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
        _ ≤ ‖(ρ.re : ℂ)‖ + ‖(ρ.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |ρ.re| + |ρ.im| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
    have hre_ab : |a| ≥ 0 := abs_nonneg a
    have hb_abs : |b| ≥ 0 := abs_nonneg b
    have hre_le : |ρ.re| ≤ |a| + |b| := by
      have h1 : |ρ.re| ≤ max |a| |b| := by
        rw [abs_le]
        constructor
        · have h := neg_abs_le a
          have h' : |a| ≤ max |a| |b| := le_max_left _ _
          linarith [hρ.1]
        · have h := le_abs_self b
          have h' : |b| ≤ max |a| |b| := le_max_right _ _
          linarith [hρ.2.1]
      have h2 : max |a| |b| ≤ |a| + |b| :=
        max_le (by linarith [abs_nonneg b]) (by linarith [abs_nonneg a])
      linarith
    have him_le : |ρ.im| ≤ |T| := by
      have : |T| = T := abs_of_pos hT
      linarith
    have hR : |a| + |b| + |T| + 2 = |a| + |b| + |T| + 2 := rfl
    nlinarith [hnorm, hre_le, him_le]
  · refine ⟨hζ, ?_, ?_⟩
    · intro h1
      rw [h1] at hζ
      exact riemannZeta_one_ne_zero hζ
    · rintro ⟨n, hn⟩
      have hre : ρ.re = -((2 * n + 2 : ℕ) : ℝ) := by
        rw [hn]
        simp
        ring
      have hpos : 0 < ρ.re := lt_trans ha hρ.1
      have : ((2 * n + 2 : ℕ) : ℝ) > 0 := by positivity
      linarith

lemma S_subset_openRect {a b T : ℝ} (ha1 : a < 1) (hb1 : 1 < b) (hT : 0 < T) :
    ∀ p ∈ insert (1 : ℂ) (rectZeros a b T), p ∈ openRect a b T := by
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hpR
  · refine ⟨ha1, hb1, ?_, ?_⟩ <;> simp <;> linarith
  · exact mem_openRect_of_mem_rectZeros hpR

lemma zeta_ne_zero_of_mem_closedRect_notMem_S {a b T : ℝ} (ha : 0 < a) (hT : 0 < T)
    (hbound : ∀ ρ ∈ closedRect a b T,
      (ρ.re = a ∨ ρ.re = b ∨ ρ.im = -T ∨ ρ.im = T) → riemannZeta ρ ≠ 0)
    {p : ℂ} (hp : p ∈ closedRect a b T)
    (hpS : p ∉ insert (1 : ℂ) (rectZeros a b T)) : riemannZeta p ≠ 0 := by
  by_cases hbd : p.re = a ∨ p.re = b ∨ p.im = -T ∨ p.im = T
  · exact hbound p hp hbd
  · intro hζ
    simp only [not_or] at hbd
    rcases hp with ⟨h1, h2, h3, h4⟩
    have hpopen : p ∈ openRect a b T := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact lt_of_le_of_ne h1 (Ne.symm hbd.1)
      · exact lt_of_le_of_ne h2 hbd.2.1
      · exact lt_of_le_of_ne h3 (fun h => hbd.2.2.1 h.symm)
      · exact lt_of_le_of_ne h4 hbd.2.2.2
    exact hpS (Finset.mem_insert_of_mem (zeta_zero_mem_rectZeros ha hT hpopen hζ))

lemma differentiableAt_F_off_S {g : ℝ → ℝ} (hg : EvenRealTest g) {a b T : ℝ}
    (ha : 0 < a) (hT : 0 < T) {p : ℂ} (hp : p ∈ openRect a b T)
    (hpS : p ∉ insert (1 : ℂ) (rectZeros a b T)) :
    DifferentiableAt ℂ (fun s => (-logDeriv riemannZeta s) * Phi g s) p := by
  have hp1 : p ≠ 1 := by
    intro h; apply hpS; rw [h]; simp
  have hζ : riemannZeta p ≠ 0 := by
    intro h0
    exact hpS (Finset.mem_insert_of_mem (zeta_zero_mem_rectZeros ha hT hp h0))
  have hzan : AnalyticAt ℂ riemannZeta p := analyticOn_riemannZeta p hp1
  have hlog : AnalyticAt ℂ (logDeriv riemannZeta) p := analyticAt_logDeriv hzan hζ
  have hPhi : DifferentiableAt ℂ (fun s => Phi g s) p := Phi_differentiable hg p
  exact (hlog.differentiableAt.neg).mul hPhi

lemma differentiableOn_f {g : ℝ → ℝ} (hg : EvenRealTest g) {a b T : ℝ}
    (ha : 0 < a) (hT : 0 < T) :
    DifferentiableOn ℂ
      (fun s => (-logDeriv riemannZeta s) * Phi g s -
        ∑ q ∈ insert (1 : ℂ) (rectZeros a b T), rectResidue g q / (s - q))
      (openRect a b T \ ((insert (1 : ℂ) (rectZeros a b T) : Finset ℂ) : Set ℂ)) := by
  intro z hz
  rw [Set.mem_sdiff] at hz
  obtain ⟨hzU, hzS⟩ := hz
  have hzs : z ∉ insert (1 : ℂ) (rectZeros a b T) := hzS
  have hF := differentiableAt_F_off_S hg ha hT hzU hzs
  have hsum : DifferentiableAt ℂ
      (fun s => ∑ q ∈ insert (1 : ℂ) (rectZeros a b T), rectResidue g q / (s - q)) z := by
    classical
    refine DifferentiableAt.fun_sum ?_
    intro q hq
    have hzq : z - q ≠ 0 := by
      intro h0
      apply hzs
      have : z = q := sub_eq_zero.mp h0
      rw [this]; exact hq
    have hlin : DifferentiableAt ℂ (fun s : ℂ => s - q) z :=
      differentiableAt_id.sub_const q
    exact (differentiableAt_const _).div hlin hzq
  exact (hF.sub hsum).differentiableWithinAt


lemma continuousAt_f_of_mem_closedRect_notMem {g : ℝ → ℝ} (hg : EvenRealTest g)
    {a b T : ℝ} (ha : 0 < a) (hT : 0 < T)
    (hbound : ∀ ρ ∈ closedRect a b T,
      (ρ.re = a ∨ ρ.re = b ∨ ρ.im = -T ∨ ρ.im = T) → riemannZeta ρ ≠ 0)
    {p : ℂ} (hp : p ∈ closedRect a b T) (hpS : p ∉ insert (1 : ℂ) (rectZeros a b T)) :
    ContinuousAt (fun s => (-logDeriv riemannZeta s) * Phi g s -
      ∑ q ∈ insert (1 : ℂ) (rectZeros a b T), rectResidue g q / (s - q)) p := by
  have hζ : riemannZeta p ≠ 0 :=
    zeta_ne_zero_of_mem_closedRect_notMem_S ha hT hbound hp hpS
  have hp1 : p ≠ 1 := by
    intro h; apply hpS; rw [h]; simp
  have hzan : AnalyticAt ℂ riemannZeta p := analyticOn_riemannZeta p hp1
  have hlog : AnalyticAt ℂ (logDeriv riemannZeta) p := analyticAt_logDeriv hzan hζ
  have hF : DifferentiableAt ℂ (fun s => (-logDeriv riemannZeta s) * Phi g s) p :=
    (hlog.differentiableAt.neg).mul (Phi_differentiable hg p)
  have hsum : DifferentiableAt ℂ
      (fun s => ∑ q ∈ insert (1 : ℂ) (rectZeros a b T), rectResidue g q / (s - q)) p := by
    classical
    refine DifferentiableAt.fun_sum ?_
    intro q hq
    have hpq : p - q ≠ 0 := by
      intro h0
      apply hpS
      have : p = q := sub_eq_zero.mp h0
      rw [this]; exact hq
    exact (differentiableAt_const _).div (differentiableAt_id.sub_const q) hpq
  exact (hF.sub hsum).continuousAt

lemma integral_vertical_eq_lineIntegralTrunc (g : ℝ → ℝ) (c T : ℝ) :
    (∫ y in (-T)..T,
      (-logDeriv riemannZeta ((c : ℂ) + (y : ℂ) * I)) *
        Phi g ((c : ℂ) + (y : ℂ) * I))
      = 2 * (Real.pi : ℂ) * lineIntegralTrunc g c T := by
  have hcongr : (∫ y in (-T)..T,
      (-logDeriv riemannZeta ((c : ℂ) + (y : ℂ) * I)) *
        Phi g ((c : ℂ) + (y : ℂ) * I))
      = ∫ y in (-T)..T,
          (-logDeriv riemannZeta ((c : ℂ) + Complex.I * (y : ℂ))) *
            Phi g ((c : ℂ) + Complex.I * (y : ℂ)) := by
    apply intervalIntegral.integral_congr
    intro y _
    beta_reduce
    have h1 : (c : ℂ) + (y : ℂ) * I = (c : ℂ) + Complex.I * (y : ℂ) := by ring
    rw [h1]
  rw [hcongr]
  unfold lineIntegralTrunc
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have h : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero two_ne_zero h
  have hcoef : 2 * (Real.pi : ℂ) * (1 / (2 * (Real.pi : ℂ))) = 1 := by
    field_simp [hpi]
  rw [← mul_assoc, hcoef, one_mul]


theorem contour_identity_rect {g : ℝ → ℝ} (hg : EvenRealTest g) {a b T : ℝ}
    (ha : 1 / 2 < a) (ha1 : a < 1) (hb1 : 1 < b) (hT : 0 < T)
    (hbound : ∀ ρ ∈ closedRect a b T,
      (ρ.re = a ∨ ρ.re = b ∨ ρ.im = -T ∨ ρ.im = T) → riemannZeta ρ ≠ 0) :
    lineIntegralTrunc g b T - lineIntegralTrunc g a T =
      Phi g 1 - ∑ ρ ∈ rectZeros a b T, ((zeroMult ρ : ℕ) : ℂ) * Phi g ρ
        - (1 / (2 * (Real.pi : ℂ) * I)) *
            ((∫ x in a..b, (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) *
                Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * I))
              - (∫ x in a..b, (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
                Phi g ((x : ℂ) + (T : ℂ) * I))) := by
  let S : Finset ℂ := insert (1 : ℂ) (rectZeros a b T)
  let F : ℂ → ℂ := fun s => (-logDeriv riemannZeta s) * Phi g s
  let f : ℂ → ℂ := fun s => F s - ∑ q ∈ S, rectResidue g q / (s - q)
  have ha0 : 0 < a := by linarith
  have hab : a < b := by linarith
  have hSU : ∀ p ∈ S, p ∈ openRect a b T := S_subset_openRect ha1 hb1 hT
  have hdiff : DifferentiableOn ℂ f (openRect a b T \ (S : Set ℂ)) :=
    differentiableOn_f hg ha0 hT
  have hbdd : ∀ p ∈ S, ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] p, ‖f z‖ ≤ C :=
    fun p hp => local_bound_f hg ha0 hT hp
  obtain ⟨H, hHdiff, hHeq⟩ :=
    RectTest.exists_extension_finset (isOpen_openRect a b T) S hSU hdiff hbdd
  have Hcont : ContinuousOn H (closedRect a b T) := by
    intro p hp
    by_cases hpS : p ∈ S
    · have hpU : p ∈ openRect a b T := hSU p hpS
      exact (hHdiff.differentiableAt ((isOpen_openRect a b T).mem_nhds hpU)).continuousAt.continuousWithinAt
    · have hcontf : ContinuousAt f p := by
        simpa [S, f, F] using
          continuousAt_f_of_mem_closedRect_notMem (g := g) hg ha0 hT hbound hp (by simpa [S] using hpS)
      have heq : f =ᶠ[𝓝 p] H := by
        have hopen : IsOpen ((S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
        have hpnot : p ∈ (S : Set ℂ)ᶜ := by simpa using hpS
        filter_upwards [hopen.mem_nhds hpnot] with z hz
        have hzS : z ∉ S := by simpa using hz
        exact (hHeq z hzS).symm
      exact (hcontf.congr heq).continuousWithinAt
  have HF : ∀ s ∈ closedRect a b T, s ∉ S → F s = H s + ∑ q ∈ S, rectResidue g q / (s - q) := by
    intro s hs hsS
    rw [hHeq s hsS]
    simp only [f]
    ring
  have hres := RectTest.rectBoundary_eq_sum_residues F H hab hT S (rectResidue g) hSU Hcont hHdiff HF
  have hsumS : (∑ q ∈ S, rectResidue g q) =
      Phi g 1 - ∑ ρ ∈ rectZeros a b T, ((zeroMult ρ : ℕ) : ℂ) * Phi g ρ := by
    have h1not := one_not_mem_rectZeros a b T
    rw [show S = insert (1 : ℂ) (rectZeros a b T) from rfl, Finset.sum_insert h1not]
    have hres1 : rectResidue g 1 = Phi g 1 := by simp [rectResidue]
    have hresR : ∀ q ∈ rectZeros a b T,
        rectResidue g q = -(((zeroMult q : ℕ) : ℂ) * Phi g q) := by
      intro q hq
      have hq1 : q ≠ 1 := fun h => h1not (h ▸ hq)
      simp [rectResidue, hq1]
    rw [hres1, Finset.sum_congr rfl hresR, Finset.sum_neg_distrib]
    ring
  have hright : (∫ y in (-T)..T, F ((b : ℂ) + (y : ℂ) * I)) =
      2 * (Real.pi : ℂ) * lineIntegralTrunc g b T := by
    simpa [F] using integral_vertical_eq_lineIntegralTrunc g b T
  have hleft : (∫ y in (-T)..T, F ((a : ℂ) + (y : ℂ) * I)) =
      2 * (Real.pi : ℂ) * lineIntegralTrunc g a T := by
    simpa [F] using integral_vertical_eq_lineIntegralTrunc g a T
  have hrb : RectTest.rectBoundary F a b T =
      (∫ x in a..b, F ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ x in a..b, F ((x : ℂ) + (T : ℂ) * I))
      + I * (∫ y in (-T)..T, F ((b : ℂ) + (y : ℂ) * I))
      - I * (∫ y in (-T)..T, F ((a : ℂ) + (y : ℂ) * I)) := rfl
  rw [hrb, hright, hleft, hsumS] at hres
  have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  set B : ℂ := ∫ x in a..b, F ((x : ℂ) + ((-T : ℝ) : ℂ) * I)
  set U : ℂ := ∫ x in a..b, F ((x : ℂ) + (T : ℂ) * I)
  have hEq : (B - U) + 2 * (Real.pi : ℂ) * I *
      (lineIntegralTrunc g b T - lineIntegralTrunc g a T)
      = 2 * (Real.pi : ℂ) * I *
        (Phi g 1 - ∑ ρ ∈ rectZeros a b T, ((zeroMult ρ : ℕ) : ℂ) * Phi g ρ) := by
    have := hres
    change (B - U) + I * (2 * (Real.pi : ℂ) * lineIntegralTrunc g b T) -
      I * (2 * (Real.pi : ℂ) * lineIntegralTrunc g a T) =
      2 * (Real.pi : ℂ) * I *
        (Phi g 1 - ∑ ρ ∈ rectZeros a b T, ((zeroMult ρ : ℕ) : ℂ) * Phi g ρ) at this
    linear_combination this
  have hdiv := congrArg (fun w : ℂ => w / (2 * (Real.pi : ℂ) * I)) hEq
  rw [add_div, mul_div_cancel_left₀ _ h2piI, mul_div_cancel_left₀ _ h2piI] at hdiv
  have hcorr : (B - U) / (2 * (Real.pi : ℂ) * I) =
      (1 / (2 * (Real.pi : ℂ) * I)) * (B - U) := by ring
  rw [hcorr] at hdiv
  linear_combination hdiv


lemma exists_Phi_decay_strip {g : ℝ → ℝ} (hg : EvenRealTest g) {a b : ℝ} (ha : 1 / 2 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖Phi g s‖ ≤ C / (1 + s.im ^ 2) := by
  obtain ⟨R, hR0, hR⟩ := hg.exists_support_radius
  have hcs2 : HasCompactSupport (deriv (deriv g)) := hg.compact_support.deriv.deriv
  have hcont2 : Continuous (deriv (deriv g)) := by
    have h' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg.contDiff).2
    exact (contDiff_infty_iff_deriv.mp h').2.continuous
  let M0 : ℝ := ∫ u : ℝ, ‖deriv (deriv g) u‖
  have hM0nn : 0 ≤ M0 := integral_nonneg (fun u => norm_nonneg _)
  have hInt2 : Integrable (fun u : ℝ => ‖deriv (deriv g) u‖) :=
    (hcont2.integrable_of_hasCompactSupport hcs2).norm
  obtain ⟨R2, hR20, hR2⟩ := WeilZeroConv.exists_support_radius_complex
    (fun u : ℝ => ((deriv (deriv g) u : ℝ) : ℂ)) (WeilZeroConv.hasCompactSupport_ofReal_comp hcs2)
  have hR2' : ∀ u : ℝ, R2 < |u| → deriv (deriv g) u = 0 := by
    intro u hu
    exact_mod_cast hR2 u hu
  let M : ℝ := max |a - 1 / 2| |b - 1 / 2|
  have hMnn : 0 ≤ M := by positivity
  let E : ℝ := Real.exp (M * R2)
  have hEnn : 0 ≤ E := (Real.exp_pos _).le
  let C : ℝ := 2 * E * M0 * (1 + 1 / (a - 1 / 2) ^ 2)
  have hCnn : 0 ≤ C := by positivity
  refine ⟨C, hCnn, fun s hs0 hs1 => ?_⟩
  have hre : 0 < (s - 1 / 2).re := by simp; linarith
  have ha0 : s - 1 / 2 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have h2ibp := WeilZeroConv.Phi_two_ibp g hg.contDiff hg.compact_support (s - 1 / 2) ha0
  have hbound : ∀ u : ℝ,
      ‖((deriv (deriv g) u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u)‖ ≤ E * ‖deriv (deriv g) u‖ := by
    intro u
    by_cases hu : deriv (deriv g) u = 0
    · simp [hu]
    · have huR : |u| ≤ R2 := not_lt.mp (fun hgt => hu (hR2' u hgt))
      have hre_le : ((s - 1 / 2) * (u : ℂ)).re ≤ M * R2 := by
        rw [Complex.mul_re]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re,
          Complex.div_ofNat_im, mul_zero, sub_zero]
        have h1 : |s.re - 1 / 2| ≤ M := by
          rw [abs_le]
          constructor
          · have h2 : |a - 1 / 2| ≤ M := le_max_left _ _
            have h3 : -(a - 1 / 2) ≤ |a - 1 / 2| := by
              have := abs_nonneg (a - 1 / 2)
              linarith
            linarith [hs0]
          · have h2 : |b - 1 / 2| ≤ M := le_max_right _ _
            have h3 : b - 1 / 2 ≤ |b - 1 / 2| := le_abs_self _
            linarith [hs1]
        have h2 : |(s.re - 1 / 2) * u| ≤ M * R2 := by
          rw [abs_mul]
          exact mul_le_mul h1 huR (abs_nonneg _) hMnn
        have h3 : (s.re - 1 / 2) * u ≤ |(s.re - 1 / 2) * u| := le_abs_self _
        exact le_trans h3 h2
      have hexp : ‖Complex.exp ((s - 1 / 2) * u)‖ ≤ E := by
        rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hre_le
      calc ‖((deriv (deriv g) u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u)‖
          = ‖((deriv (deriv g) u : ℝ) : ℂ)‖ * ‖Complex.exp ((s - 1 / 2) * u)‖ := norm_mul _ _
        _ = ‖deriv (deriv g) u‖ * ‖Complex.exp ((s - 1 / 2) * u)‖ := by rw [Complex.norm_real]
        _ ≤ ‖deriv (deriv g) u‖ * E := mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
        _ = E * ‖deriv (deriv g) u‖ := by ring
  have hint_bound : Integrable (fun u : ℝ => E * ‖deriv (deriv g) u‖) := hInt2.const_mul E
  have hnorm_int : ‖∫ u : ℝ, ((deriv (deriv g) u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u)‖ ≤ E * M0 := by
    calc ‖∫ u : ℝ, ((deriv (deriv g) u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u)‖
        ≤ ∫ u : ℝ, ‖((deriv (deriv g) u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, E * ‖deriv (deriv g) u‖ :=
          integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _)) hint_bound
            (Eventually.of_forall hbound)
      _ = E * M0 := by rw [integral_const_mul]
  have hsqpos : 0 < ‖s - 1 / 2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha0)
  have hPhi_norm : ‖Phi g s‖ ≤ E * M0 / ‖s - 1 / 2‖ ^ 2 := by
    unfold Phi
    rw [h2ibp]
    rw [norm_mul, norm_inv, norm_pow]
    calc (‖s - 1 / 2‖ ^ 2)⁻¹ *
          ‖∫ u : ℝ, ((deriv (deriv g) u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u)‖
        ≤ (‖s - 1 / 2‖ ^ 2)⁻¹ * (E * M0) :=
          mul_le_mul_of_nonneg_left hnorm_int (by positivity)
      _ = E * M0 / ‖s - 1 / 2‖ ^ 2 := by field_simp
  have hnorm_sq : ‖s - 1 / 2‖ ^ 2 = (s.re - 1 / 2) ^ 2 + s.im ^ 2 := by
    have hre' : (s - 1 / 2).re = s.re - 1 / 2 := by simp
    have him' : (s - 1 / 2).im = s.im := by simp
    rw [Complex.sq_norm, Complex.normSq_apply, hre', him']
    ring
  have hapos : 0 < a - 1 / 2 := by linarith
  by_cases him : |s.im| ≤ 1
  · have h1 : 1 / (1 + s.im ^ 2) ≥ 1 / 2 := by
      rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [sq_abs s.im, abs_le.mp him]
    have hsq : (a - 1 / 2) ^ 2 ≤ ‖s - 1 / 2‖ ^ 2 := by
      rw [hnorm_sq]
      have hle : a - 1 / 2 ≤ s.re - 1 / 2 := by linarith
      nlinarith [sq_nonneg s.im]
    have h2 : ‖Phi g s‖ ≤ E * M0 / (a - 1 / 2) ^ 2 := by
      refine le_trans hPhi_norm ?_
      exact div_le_div_of_nonneg_left (mul_nonneg hEnn hM0nn) (by positivity) hsq
    have hCge : E * M0 / (a - 1 / 2) ^ 2 ≤ C / (1 + s.im ^ 2) := by
      have hCeq : C / 2 = E * M0 * (1 + 1 / (a - 1 / 2) ^ 2) := by
        dsimp [C]; ring
      have hdenpos : 0 < 1 + s.im ^ 2 := by positivity
      calc E * M0 / (a - 1 / 2) ^ 2 ≤ C / 2 := by
            rw [hCeq]
            have hpos : 0 < (a - 1 / 2) ^ 2 := by positivity
            rw [div_le_iff₀ hpos]
            have hmulq : (1 + 1 / (a - 1 / 2) ^ 2) * (a - 1 / 2) ^ 2
                = (a - 1 / 2) ^ 2 + 1 := by
              rw [add_mul, one_mul, one_div_mul_cancel (ne_of_gt hpos)]
            rw [mul_assoc, hmulq]
            nlinarith [mul_nonneg (mul_nonneg hEnn hM0nn) hpos.le]
        _ ≤ C / (1 + s.im ^ 2) := by
            calc C / 2 = C * (1 / 2) := by ring
              _ ≤ C * (1 / (1 + s.im ^ 2)) := mul_le_mul_of_nonneg_left h1 hCnn
              _ = C / (1 + s.im ^ 2) := by ring
    exact le_trans h2 hCge
  · push_neg at him
    have hsq_ge : s.im ^ 2 ≤ ‖s - 1 / 2‖ ^ 2 := by
      rw [hnorm_sq]; nlinarith [sq_nonneg (s.re - 1 / 2)]
    have himpos : 0 < s.im ^ 2 := by
      nlinarith [sq_abs s.im, him]
    have h1 : E * M0 / ‖s - 1 / 2‖ ^ 2 ≤ E * M0 / s.im ^ 2 :=
      div_le_div_of_nonneg_left (mul_nonneg hEnn hM0nn) himpos hsq_ge
    have h2 : E * M0 / s.im ^ 2 ≤ E * M0 / ((1 + s.im ^ 2) / 2) := by
      apply div_le_div_of_nonneg_left (mul_nonneg hEnn hM0nn) (by positivity)
      nlinarith [sq_abs s.im, him]
    have hCge : 2 * (E * M0) ≤ C := by
      have hfac : 1 ≤ 1 + 1 / (a - 1 / 2) ^ 2 := by
        have : 0 ≤ 1 / (a - 1 / 2) ^ 2 := by positivity
        linarith
      have hEM : 0 ≤ E * M0 := mul_nonneg hEnn hM0nn
      calc 2 * (E * M0) = 2 * (E * M0) * 1 := by ring
        _ ≤ 2 * (E * M0) * (1 + 1 / (a - 1 / 2) ^ 2) := by
            exact mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = C := by dsimp [C]; ring
    have h3 : E * M0 / s.im ^ 2 ≤ C / (1 + s.im ^ 2) := by
      calc E * M0 / s.im ^ 2 ≤ E * M0 / ((1 + s.im ^ 2) / 2) := h2
        _ = 2 * (E * M0) / (1 + s.im ^ 2) := by
            have hd : 1 + s.im ^ 2 ≠ 0 := by positivity
            field_simp [hd]
        _ ≤ C / (1 + s.im ^ 2) := by
            exact div_le_div_of_nonneg_right hCge (by positivity)
    exact le_trans (le_trans hPhi_norm h1) h3

/-- Explicit horizontal growth hypothesis on `ζ'/ζ` in the closed strip `a ≤ Re s ≤ b`:
polynomial growth `‖ζ'/ζ(σ ± iT)‖ ≤ C T^A` with `A < 1`. -/
def HorizontalGrowthBound (a b : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℝ, A < 1 ∧
    ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, a ≤ σ → σ ≤ b →
      ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖ ≤ C * T ^ A ∧
      ‖logDeriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ C * T ^ A

lemma norm_horizontal_integral_le {g : ℝ → ℝ} (hg : EvenRealTest g)
    {a b D Y Cg : ℝ} (hab : a ≤ b) (hD : 0 ≤ D) (hCg : 0 ≤ Cg)
    (hPhi : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖Phi g s‖ ≤ Cg / (1 + s.im ^ 2))
    (hlog : ∀ σ : ℝ, a ≤ σ → σ ≤ b →
      ‖logDeriv riemannZeta ((σ : ℂ) + (Y : ℂ) * I)‖ ≤ D) :
    ‖∫ x in a..b,
      (-logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I)) *
        Phi g ((x : ℂ) + (Y : ℂ) * I)‖
      ≤ (b - a) * D * Cg / (1 + Y ^ 2) := by
  have hden : 0 < 1 + Y ^ 2 := by positivity
  have hbound : ∀ x ∈ Ι a b,
      ‖(-logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I)) *
        Phi g ((x : ℂ) + (Y : ℂ) * I)‖ ≤ D * Cg / (1 + Y ^ 2) := by
    intro x hx
    rw [uIoc_of_le hab] at hx
    have hxI : a ≤ x ∧ x ≤ b := ⟨le_of_lt hx.1, hx.2⟩
    have him : (((x : ℂ) + (Y : ℂ) * I).im) = Y := by simp
    have hre : (((x : ℂ) + (Y : ℂ) * I).re) = x := by simp
    calc ‖(-logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I)) *
          Phi g ((x : ℂ) + (Y : ℂ) * I)‖
        = ‖logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I)‖ *
            ‖Phi g ((x : ℂ) + (Y : ℂ) * I)‖ := by rw [norm_mul, norm_neg]
      _ ≤ D * (Cg / (1 + Y ^ 2)) := by
          apply mul_le_mul
          · exact hlog x hxI.1 hxI.2
          · have := hPhi ((x : ℂ) + (Y : ℂ) * I) (by simpa [hre] using hxI.1) (by simpa [hre] using hxI.2)
            simpa [him] using this
          · positivity
          · exact hD
      _ = D * Cg / (1 + Y ^ 2) := by ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have habs : |b - a| = b - a := abs_of_nonneg (by linarith)
  rw [habs] at h
  calc ‖∫ x in a..b,
        (-logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I)) *
          Phi g ((x : ℂ) + (Y : ℂ) * I)‖
      ≤ (D * Cg / (1 + Y ^ 2)) * (b - a) := h
    _ = (b - a) * D * Cg / (1 + Y ^ 2) := by ring

lemma tendsto_horizontal_correction {g : ℝ → ℝ} (hg : EvenRealTest g) {a b : ℝ}
    (ha : 1 / 2 < a) (hab : a ≤ b) (hG : HorizontalGrowthBound a b) :
    Tendsto (fun T : ℝ =>
      (∫ x in a..b,
        (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) *
          Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ x in a..b,
        (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
          Phi g ((x : ℂ) + (T : ℂ) * I)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, A, hA, hbound⟩ := hG
  obtain ⟨Cg, hCg, hPhi⟩ := exists_Phi_decay_strip hg (b := b) ha
  let M : ℝ := 2 * (b - a) * C * Cg
  have hM : 0 ≤ M := by
    have : 0 ≤ b - a := by linarith
    positivity
  have hlim : Tendsto (fun T : ℝ => M * T ^ (A - 2)) atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop (y := 2 - A) (by linarith)).const_mul M
    have hEq : (fun T : ℝ => M * T ^ (-(2 - A))) = fun T : ℝ => M * T ^ (A - 2) := by
      funext T; ring_nf
    rw [hEq] at hpow
    simpa using hpow
  refine squeeze_zero_norm' (a := fun T : ℝ => M * T ^ (A - 2)) ?_ hlim
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
  have hT0 : 0 ≤ T := by linarith
  have hTA : 0 ≤ T ^ A := Real.rpow_nonneg hT0 A
  have hbound_plus := norm_horizontal_integral_le (g := g) hg (a := a) (b := b)
    (D := C * T ^ A) (Y := T) (Cg := Cg) hab (mul_nonneg hC hTA) hCg hPhi
    (fun σ hσ1 hσ2 => (hbound T hT σ hσ1 hσ2).1)
  have hbound_minus := norm_horizontal_integral_le (g := g) hg (a := a) (b := b)
    (D := C * T ^ A) (Y := -T) (Cg := Cg) hab (mul_nonneg hC hTA) hCg hPhi
    (fun σ hσ1 hσ2 => by
      have := (hbound T hT σ hσ1 hσ2).2
      simpa using this)
  have hsum : ‖(∫ x in a..b,
        (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) *
          Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ x in a..b,
        (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
          Phi g ((x : ℂ) + (T : ℂ) * I))‖
      ≤ ((b - a) * (C * T ^ A) * Cg / (1 + (-T) ^ 2)) +
        ((b - a) * (C * T ^ A) * Cg / (1 + T ^ 2)) :=
    le_trans (norm_sub_le _ _) (add_le_add hbound_minus hbound_plus)
  have hle2 : ((b - a) * (C * T ^ A) * Cg / (1 + (-T) ^ 2)) +
        ((b - a) * (C * T ^ A) * Cg / (1 + T ^ 2))
      = M * (T ^ A / (1 + T ^ 2)) := by
    have hsq : (-T) ^ 2 = T ^ 2 := by ring
    rw [hsq]
    dsimp [M]
    ring
  have hfrac : T ^ A / (1 + T ^ 2) ≤ T ^ (A - 2) := by
    have hposT : 0 < T := by linarith
    have h1 : T ^ A / (1 + T ^ 2) ≤ T ^ A / T ^ 2 := by
      apply div_le_div_of_nonneg_left hTA (by positivity)
      nlinarith [sq_nonneg T]
    have h2 : T ^ A / T ^ 2 = T ^ (A - 2) := by
      rw [← Real.rpow_natCast T 2]
      exact (Real.rpow_sub hposT A 2).symm
    linarith
  calc ‖(∫ x in a..b,
        (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) *
          Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ x in a..b,
        (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
          Phi g ((x : ℂ) + (T : ℂ) * I))‖
      ≤ ((b - a) * (C * T ^ A) * Cg / (1 + (-T) ^ 2)) +
        ((b - a) * (C * T ^ A) * Cg / (1 + T ^ 2)) := hsum
    _ = M * (T ^ A / (1 + T ^ 2)) := hle2
    _ ≤ M * T ^ (A - 2) := mul_le_mul_of_nonneg_left hfrac hM

end WeilContourShift

