import Mathlib
import TargetAMultiplicity

open Real MeasureTheory Filter Complex
open scoped Topology BigOperators

open Classical

namespace TargetA

open WeilZeroConv
open WeilEF

lemma im_lower_of_mem_annulus {k : ℕ} (hk : 1 ≤ k) {ρ : ℂ}
    (hρ : ρ ∈ WeilEF.zeroSet ((2:ℝ)^(k+1)))
    (hnot : ρ ∉ WeilEF.zeroSet ((2:ℝ)^k)) :
    (2:ℝ)^k / 2 ≤ |ρ.im| := by
  rw [WeilEF.mem_zeroSet] at hρ
  have hball : ρ ∈ Metric.closedBall (0:ℂ) ((2:ℝ)^(k+1)) := hρ.1
  have hnorm_le : ‖ρ‖ ≤ (2:ℝ)^(k+1) := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hball
  have hnorm_gt : (2:ℝ)^k < ‖ρ‖ := by
    by_contra hle
    push Not at hle
    apply hnot
    rw [WeilEF.mem_zeroSet]
    refine ⟨?_, hρ.2⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hle
  have hre0 : 0 ≤ ρ.re := (nontrivialZero_re_pos hρ.2).le
  have hre1 : ρ.re ≤ 1 := (nontrivialZero_re_lt_one hρ.2).le
  have hre_abs : |ρ.re| ≤ 1 := by rw [abs_of_nonneg hre0]; exact hre1
  have htri : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im ρ
  have hB2 : (2:ℝ) ≤ (2:ℝ)^k := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
    simpa using h
  have h1 : |ρ.im| ≥ ‖ρ‖ - |ρ.re| := by linarith
  nlinarith

lemma add_one_div_two_pow_le (k : ℕ) (hk : 1 ≤ k) :
    ((k : ℝ) + 1) / (2:ℝ)^k ≤ 2 * (3/4:ℝ)^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2k : (2:ℝ)^(k+1) = 2 * (2:ℝ)^k := by rw [pow_succ]; ring
    have h34 : (3/4:ℝ)^(k+1) = (3/4) * (3/4:ℝ)^k := by rw [pow_succ]; ring
    have hkpos : (0:ℝ) < (k : ℝ) + 1 := by positivity
    rw [h2k, h34]
    have h2 : ((k : ℝ) + 2) / (2 * ((k : ℝ) + 1)) ≤ 3/4 := by
      rw [div_le_iff₀ (by positivity)]
      have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have h3 : ((k : ℝ) + 2) / (2 * (2:ℝ)^k) =
        (((k : ℝ) + 1) / (2:ℝ)^k) * (((k : ℝ) + 2) / (2 * ((k : ℝ) + 1))) := by
      field_simp
    have hkcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    rw [hkcast, h3]
    calc (((k : ℝ) + 1) / (2:ℝ)^k) * (((k : ℝ) + 2) / (2 * ((k : ℝ) + 1)))
        ≤ (2 * (3/4:ℝ)^k) * (3/4) := by
          apply mul_le_mul ih h2 (by positivity) (by positivity)
      _ = 2 * ((3/4) * (3/4:ℝ)^k) := by ring

lemma norm_weighted_sum_sub_le_dyadic {g : ℝ → ℝ} (hg : EvenRealTest g) (w : ℂ → ℂ)
    {Cf C0 : ℝ} (hCfnn : 0 ≤ Cf) (hC0 : 0 ≤ C0)
    (hCf : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → ‖Phi g s‖ ≤ Cf / (1 + s.im ^ 2))
    (hw : ∀ T : ℝ, 2 ≤ T → ∑ ρ ∈ WeilEF.zeroSet T, ‖w ρ‖ ≤ C0 * T * Real.log T)
    {k : ℕ} (hk : 1 ≤ k) {T : ℝ}
    (hT1 : (2:ℝ)^k ≤ T) (hT2 : T ≤ (2:ℝ)^(k+1)) :
    ‖(∑ ρ ∈ WeilEF.zeroSet T, w ρ * Phi g ρ) -
        (∑ ρ ∈ WeilEF.zeroSet ((2:ℝ)^k), w ρ * Phi g ρ)‖ ≤
      16 * Cf * C0 * (3/4)^k := by
  set B : ℝ := (2:ℝ)^k with hBdef
  have hBpos : 0 < B := by positivity
  have hB2 : (2:ℝ) ≤ B := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
    simpa [hBdef] using h
  have hB' : (2:ℝ)^(k+1) = 2 * B := by rw [hBdef, pow_succ]; ring
  have hTge2 : 2 ≤ T := le_trans hB2 hT1
  have hsub : WeilEF.zeroSet B ⊆ WeilEF.zeroSet T := zeroSet_mono hT1
  have hdiff : (∑ ρ ∈ WeilEF.zeroSet T, w ρ * Phi g ρ) -
        (∑ ρ ∈ WeilEF.zeroSet B, w ρ * Phi g ρ) =
      ∑ ρ ∈ WeilEF.zeroSet T \ WeilEF.zeroSet B, w ρ * Phi g ρ := by
    rw [← Finset.sum_sdiff hsub]; ring
  rw [hdiff]
  refine (norm_sum_le _ _).trans ?_
  have hpt : ∀ ρ ∈ WeilEF.zeroSet T \ WeilEF.zeroSet B,
      ‖w ρ * Phi g ρ‖ ≤ ‖w ρ‖ * (4 * Cf / B^2) := by
    intro ρ hρ
    rw [Finset.mem_sdiff] at hρ
    obtain ⟨hρT, hρnot⟩ := hρ
    obtain ⟨hballT, hρzero⟩ := mem_zeroSet.mp hρT
    have hnormT : ‖ρ‖ ≤ T := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hballT
    have hnorm_gt : B < ‖ρ‖ := by
      by_contra hle
      push Not at hle
      apply hρnot
      rw [WeilEF.mem_zeroSet]
      refine ⟨?_, hρzero⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hle
    have hre0 : 0 ≤ ρ.re := (nontrivialZero_re_pos hρzero).le
    have hre1 : ρ.re ≤ 1 := (nontrivialZero_re_lt_one hρzero).le
    have hre_abs : |ρ.re| ≤ 1 := by rw [abs_of_nonneg hre0]; exact hre1
    have htri : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im ρ
    have him : B / 2 ≤ |ρ.im| := by linarith [htri]
    have him_sq : B^2 / 4 ≤ ρ.im^2 := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ B / 2) him 2
      rw [sq_abs] at h
      nlinarith
    have h1 : 1 + ρ.im^2 ≥ B^2 / 4 := by linarith
    have hwgt : 1 / (1 + ρ.im^2) ≤ 4 / B^2 := by
      calc 1 / (1 + ρ.im^2) ≤ 1 / (B^2 / 4) := by
            apply one_div_le_one_div_of_le (by positivity) h1
        _ = 4 / B^2 := by field_simp
    have hPhi := hCf ρ hre0 hre1
    have hnormPhi : ‖Phi g ρ‖ ≤ 4 * Cf / B^2 := by
      calc ‖Phi g ρ‖ ≤ Cf / (1 + ρ.im^2) := hPhi
        _ = Cf * (1 / (1 + ρ.im^2)) := by rw [mul_one_div]
        _ ≤ Cf * (4 / B^2) := by gcongr
        _ = 4 * Cf / B^2 := by ring
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hnormPhi (norm_nonneg _)
  have hsum_le : ∑ ρ ∈ WeilEF.zeroSet T \ WeilEF.zeroSet B, ‖w ρ * Phi g ρ‖ ≤
      (∑ ρ ∈ WeilEF.zeroSet T \ WeilEF.zeroSet B, ‖w ρ‖) * (4 * Cf / B^2) := by
    calc ∑ ρ ∈ WeilEF.zeroSet T \ WeilEF.zeroSet B, ‖w ρ * Phi g ρ‖
        ≤ ∑ ρ ∈ WeilEF.zeroSet T \ WeilEF.zeroSet B, ‖w ρ‖ * (4 * Cf / B^2) :=
          Finset.sum_le_sum hpt
      _ = (∑ ρ ∈ WeilEF.zeroSet T \ WeilEF.zeroSet B, ‖w ρ‖) * (4 * Cf / B^2) := by
          rw [Finset.sum_mul]
  have hsum_w : ∑ ρ ∈ WeilEF.zeroSet T \ WeilEF.zeroSet B, ‖w ρ‖ ≤
      ∑ ρ ∈ WeilEF.zeroSet T, ‖w ρ‖ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset)
    intro x _ _
    exact norm_nonneg _
  have hwT := hw T hTge2
  have hlogT : Real.log T ≤ (k : ℝ) + 1 := by
    have hlogT2 : Real.log T ≤ Real.log ((2:ℝ)^(k+1)) :=
      Real.log_le_log (by linarith) hT2
    have h2 : Real.log ((2:ℝ)^(k+1)) = ((k : ℝ) + 1) * Real.log 2 := by
      rw [Real.log_pow]; push_cast; ring
    have hlog2le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      linarith
    rw [h2] at hlogT2
    nlinarith [show (0:ℝ) ≤ (k : ℝ) + 1 by positivity]
  have hTB' : T ≤ 2 * B := by rw [← hB']; exact hT2
  have hsum_bound : (∑ ρ ∈ WeilEF.zeroSet T \ WeilEF.zeroSet B, ‖w ρ‖) ≤
      C0 * (2 * B) * ((k : ℝ) + 1) := by
    calc ∑ ρ ∈ WeilEF.zeroSet T \ WeilEF.zeroSet B, ‖w ρ‖
        ≤ ∑ ρ ∈ WeilEF.zeroSet T, ‖w ρ‖ := hsum_w
      _ ≤ C0 * T * Real.log T := hwT
      _ ≤ C0 * (2 * B) * ((k : ℝ) + 1) := by
          have hTnn : 0 ≤ T := by linarith
          have hlogTnn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
          have h1 : T * Real.log T ≤ (2 * B) * ((k : ℝ) + 1) := by
            apply mul_le_mul hTB' hlogT hlogTnn (by positivity)
          calc C0 * T * Real.log T = C0 * (T * Real.log T) := by ring
            _ ≤ C0 * ((2 * B) * ((k : ℝ) + 1)) := by gcongr
            _ = C0 * (2 * B) * ((k : ℝ) + 1) := by ring
  have hconst : 0 ≤ 4 * Cf / B^2 := by positivity
  calc ∑ ρ ∈ WeilEF.zeroSet T \ WeilEF.zeroSet B, ‖w ρ * Phi g ρ‖
      ≤ (∑ ρ ∈ WeilEF.zeroSet T \ WeilEF.zeroSet B, ‖w ρ‖) * (4 * Cf / B^2) := hsum_le
    _ ≤ (C0 * (2 * B) * ((k : ℝ) + 1)) * (4 * Cf / B^2) := by
        apply mul_le_mul_of_nonneg_right hsum_bound hconst
    _ = 8 * Cf * C0 * (((k : ℝ) + 1) / B) := by
        field_simp [hBpos.ne']
        ring
    _ ≤ 8 * Cf * C0 * (2 * (3/4)^k) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hBdef]
        exact add_one_div_two_pow_le k hk
    _ = 16 * Cf * C0 * (3/4)^k := by ring

theorem exists_tendsto_weighted_zeroSum {g : ℝ → ℝ} (hg : EvenRealTest g) (w : ℂ → ℂ)
    {Cf C0 : ℝ} (hCfnn : 0 ≤ Cf) (hC0 : 0 ≤ C0)
    (hCf : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → ‖Phi g s‖ ≤ Cf / (1 + s.im ^ 2))
    (hw : ∀ T : ℝ, 2 ≤ T → ∑ ρ ∈ WeilEF.zeroSet T, ‖w ρ‖ ≤ C0 * T * Real.log T) :
    ∃ L : ℂ, Tendsto (fun T : ℝ => ∑ ρ ∈ WeilEF.zeroSet T, w ρ * Phi g ρ) atTop (𝓝 L) := by
  have hcau : CauchySeq (fun n : ℕ =>
      ∑ ρ ∈ WeilEF.zeroSet ((2:ℝ)^(n+1)), w ρ * Phi g ρ) := by
    refine cauchySeq_of_le_geometric (C := 16 * Cf * C0) (r := 3/4) (by norm_num) ?_
    intro n
    have h := norm_weighted_sum_sub_le_dyadic hg w hCfnn hC0 hCf hw (k := n+1) (by omega)
      (T := (2:ℝ)^(n+2)) (by apply pow_le_pow_right₀ (by norm_num); omega) (le_refl _)
    have hdist : dist (∑ ρ ∈ WeilEF.zeroSet ((2:ℝ)^(n+1)), w ρ * Phi g ρ)
        (∑ ρ ∈ WeilEF.zeroSet ((2:ℝ)^(n+2)), w ρ * Phi g ρ) =
        ‖(∑ ρ ∈ WeilEF.zeroSet ((2:ℝ)^(n+2)), w ρ * Phi g ρ) -
          (∑ ρ ∈ WeilEF.zeroSet ((2:ℝ)^(n+1)), w ρ * Phi g ρ)‖ := by
      rw [dist_eq_norm, norm_sub_rev]
    rw [hdist]
    calc ‖(∑ ρ ∈ WeilEF.zeroSet ((2:ℝ)^(n+2)), w ρ * Phi g ρ) -
          (∑ ρ ∈ WeilEF.zeroSet ((2:ℝ)^(n+1)), w ρ * Phi g ρ)‖
        ≤ 16 * Cf * C0 * (3/4)^(n+1) := h
      _ ≤ 16 * Cf * C0 * (3/4)^n := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [pow_succ]
          have hnn : (0:ℝ) ≤ (3/4)^n := by positivity
          nlinarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨L, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M1, hM1⟩ := (Metric.tendsto_atTop.mp hL) (ε/2) (by linarith)
  have hgeom : Tendsto (fun k : ℕ => (16 * Cf * C0) * (3/4)^k) atTop (𝓝 0) := by
    have hbase : Tendsto (fun k : ℕ => ((3/4:ℝ))^k) atTop (𝓝 0) := by
      apply tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      norm_num
    simpa using hbase.const_mul (16 * Cf * C0)
  obtain ⟨M2, hM2⟩ := (Metric.tendsto_atTop.mp hgeom) (ε/2) (by linarith)
  let K := max (max M1 M2) 1
  refine ⟨(2:ℝ)^(K+1), ?_⟩
  intro T hT
  have hTge2 : 2 ≤ T := by
    have h1 : (2:ℝ)^1 ≤ (2:ℝ)^(K+1) := by
      apply pow_le_pow_right₀ (by norm_num); omega
    simp at h1
    linarith
  obtain ⟨m, hm1, hm2⟩ := exists_dyadic_interval hTge2
  have hmK : K ≤ m := by
    by_contra hlt
    push Not at hlt
    have h1 : T < (2:ℝ)^(m+2) := hm2
    have h2 : (2:ℝ)^(m+2) ≤ (2:ℝ)^(K+1) := by
      apply pow_le_pow_right₀ (by norm_num); omega
    linarith
  have hM1le : M1 ≤ m :=
    le_trans (le_max_left M1 M2) (le_trans (le_max_left (max M1 M2) 1) hmK)
  have hM2le : M2 ≤ m :=
    le_trans (le_max_right M1 M2) (le_trans (le_max_left (max M1 M2) 1) hmK)
  have hdiff := norm_weighted_sum_sub_le_dyadic hg w hCfnn hC0 hCf hw (k := m+1) (by omega)
    (T := T) hm1 (le_of_lt hm2)
  have hdist1 : dist (∑ ρ ∈ WeilEF.zeroSet T, w ρ * Phi g ρ)
      (∑ ρ ∈ WeilEF.zeroSet ((2:ℝ)^(m+1)), w ρ * Phi g ρ) < ε/2 := by
    rw [dist_eq_norm]
    have hstep : (16 * Cf * C0) * (3/4)^(m+1) ≤ (16 * Cf * C0) * (3/4)^m := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [pow_succ]
      have hnn : (0:ℝ) ≤ (3/4)^m := by positivity
      nlinarith
    have hlt := hM2 m hM2le
    have hval : dist ((16 * Cf * C0) * (3/4)^m) 0 = (16 * Cf * C0) * (3/4)^m := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    rw [hval] at hlt
    exact lt_of_le_of_lt (le_trans hdiff hstep) hlt
  have hdist2 : dist (∑ ρ ∈ WeilEF.zeroSet ((2:ℝ)^(m+1)), w ρ * Phi g ρ) L < ε/2 :=
    hM1 m hM1le
  exact dist_lt_of_dist_lt_half hdist1 hdist2

theorem exists_tendsto_zeroSum {g : ℝ → ℝ} (hg : EvenRealTest g) :
    ∃ L : ℂ, Tendsto (fun T : ℝ => ∑ ρ ∈ WeilEF.zeroSet T, Phi g ρ) atTop (𝓝 L) := by
  obtain ⟨Cf, hCfnn, hCf⟩ := norm_Phi_le hg
  obtain ⟨C0, hC0pos, hN⟩ := zeroCountingBound
  obtain ⟨L, hL⟩ := exists_tendsto_weighted_zeroSum hg (fun _ => 1) hCfnn hC0pos.le hCf (by
    intro T hT
    have h := hN T hT
    simpa using h)
  refine ⟨L, ?_⟩
  refine hL.congr (fun T => ?_)
  simp

theorem exists_tendsto_multiplicity_zeroSum {g : ℝ → ℝ} (hg : EvenRealTest g) :
    ∃ L : ℂ, Tendsto (fun T : ℝ =>
      ∑ ρ ∈ WeilEF.zeroSet T, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * Phi g ρ)
      atTop (𝓝 L) := by
  obtain ⟨Cf, hCfnn, hCf⟩ := norm_Phi_le hg
  obtain ⟨C0, hC0pos, hN⟩ := exists_multiplicity_zeroCountingBound
  have hbound : ∀ T : ℝ, 2 ≤ T →
      ∑ ρ ∈ WeilEF.zeroSet T, ‖((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ)‖ ≤
        C0 * T * Real.log T := by
    intro T hT
    have h := hN T hT
    have hnorm : ∀ ρ : ℂ, ‖((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ)‖ =
        (analyticOrderNatAt riemannZeta ρ : ℝ) := by
      intro ρ; rw [Complex.norm_natCast]
    simpa [hnorm] using h
  exact exists_tendsto_weighted_zeroSum hg
    (fun ρ : ℂ => ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ)) hCfnn hC0pos.le hCf hbound

end TargetA
