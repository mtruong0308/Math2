import Mathlib
import WeilZeroConv

set_option maxHeartbeats 800000

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators ContDiff

open Classical

namespace WeilZeroConv

open WeilEF

/-! ## 2. Zero-counting hypothesis and convergence of the truncated zero sum -/

/-- The Riemann–von Mangoldt upper bound `N(T) = O(T log T)` for the number of
nontrivial zeros in the closed ball `|ρ| ≤ T`. -/
def ZeroCountingBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    ((WeilEF.zeroSet T).card : ℝ) ≤ C * T * Real.log T

lemma nontrivialZero_re_lt_one {ρ : ℂ} (h : WeilEF.NontrivialZero ρ) : ρ.re < 1 := by
  by_contra hle
  push Not at hle
  exact riemannZeta_ne_zero_of_one_le_re hle h.zeta_eq_zero

lemma nontrivialZero_re_pos {ρ : ℂ} (h : WeilEF.NontrivialZero ρ) : 0 < ρ.re := by
  by_contra hle
  push Not at hle
  have hz : riemannZeta (1 - ρ) = 0 := h.one_sub.zeta_eq_zero
  have hre : 1 ≤ (1 - ρ).re := by
    simp
    linarith
  exact riemannZeta_ne_zero_of_one_le_re hre hz

lemma zeroSet_mono {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) : WeilEF.zeroSet T₁ ⊆ WeilEF.zeroSet T₂ := by
  intro ρ hρ
  rw [WeilEF.mem_zeroSet] at hρ ⊢
  exact ⟨Metric.closedBall_subset_closedBall h hρ.1, hρ.2⟩

lemma card_zeroSet_pow_le {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hN : ∀ T : ℝ, 2 ≤ T → ((WeilEF.zeroSet T).card : ℝ) ≤ C0 * T * Real.log T)
    {k : ℕ} (hk : 1 ≤ k) :
    ((WeilEF.zeroSet ((2:ℝ)^(k+1))).card : ℝ) ≤ 2 * C0 * (k + 1) * (2:ℝ)^k := by
  have hT : 2 ≤ (2:ℝ)^(k+1) := by
    have h1 : (2:ℝ)^1 ≤ (2:ℝ)^(k+1) := by
      apply pow_le_pow_right₀ (by norm_num) (by omega)
    simpa using h1
  have h1 := hN ((2:ℝ)^(k+1)) hT
  have hlog : Real.log ((2:ℝ)^(k+1)) ≤ ((k : ℝ) + 1) := by
    rw [Real.log_pow]
    push_cast
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      linarith
    have hk1 : (0:ℝ) ≤ ((k : ℝ) + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hlog2 hk1]
  have hpow : ((2:ℝ)^(k+1)) = 2 * (2:ℝ)^k := by
    rw [pow_succ]; ring
  calc ((WeilEF.zeroSet ((2:ℝ)^(k+1))).card : ℝ)
      ≤ C0 * (2:ℝ)^(k+1) * Real.log ((2:ℝ)^(k+1)) := h1
    _ ≤ C0 * (2:ℝ)^(k+1) * ((k : ℝ) + 1) := by
        apply mul_le_mul_of_nonneg_left hlog
        have : (0:ℝ) ≤ (2:ℝ)^(k+1) := by positivity
        positivity
    _ = 2 * C0 * ((k : ℝ) + 1) * (2:ℝ)^k := by
        rw [hpow]; ring


lemma two_pow_eq_two_mul {k : ℕ} (hk : 1 ≤ k) :
    (2:ℝ)^k = 2 * (2:ℝ)^(k-1) := by
  have hk' : k = (k - 1) + 1 := by omega
  conv_lhs => rw [hk']
  rw [pow_succ]
  ring

lemma one_le_two_pow (k : ℕ) : (1:ℝ) ≤ (2:ℝ)^k := by
  have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.zero_le k)
  simpa using this

lemma nat_add_one_le_two_pow (k : ℕ) : (k : ℝ) + 1 ≤ (2:ℝ)^k := by
  have h : k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt k.lt_two_pow_self
  exact_mod_cast h

/-- The key dyadic-annulus bound: for `k ≥ 1` and `2^k ≤ T ≤ 2^{k+1}`, the difference
of the ball-truncated zero sums is bounded by a constant times `4^{-k}`. -/
lemma norm_Qtrunc_sub_le {f : ℝ → ℝ} (hf : EvenRealTest f)
    {Cf C0 : ℝ} (hCfnn : 0 ≤ Cf) (hC0 : 0 ≤ C0)
    (hCf : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → ‖Phi f s‖ ≤ Cf / (1 + s.im ^ 2))
    (hN : ∀ T : ℝ, 2 ≤ T → ((zeroSet T).card : ℝ) ≤ C0 * T * Real.log T)
    {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (hT : (2:ℝ)^k ≤ T) (hT' : T ≤ (2:ℝ)^(k+1)) :
    ‖Qtrunc f T - Qtrunc f ((2:ℝ)^k)‖ ≤ 32 * Cf^2 * C0 * (1/4)^k := by
  set B : ℝ := (2:ℝ)^k with hBdef
  have hBpos : 0 < B := by positivity
  have hsub : zeroSet B ⊆ zeroSet T := zeroSet_mono hT
  have hQ : Qtrunc f T - Qtrunc f B = ∑ ρ ∈ zeroSet T \ zeroSet B, (Phi f ρ)^2 := by
    rw [Qtrunc, Qtrunc, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
  rw [hQ]
  refine (norm_sum_le _ _).trans ?_
  have hpt : ∀ ρ ∈ zeroSet T \ zeroSet B,
      ‖(Phi f ρ)^2‖ ≤ Cf^2 * (16 / B^4) := by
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
      rw [mem_zeroSet]
      refine ⟨?_, hρzero⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hle
    have hre0 : 0 ≤ ρ.re := (nontrivialZero_re_pos hρzero).le
    have hre1 : ρ.re ≤ 1 := (nontrivialZero_re_lt_one hρzero).le
    -- lower bound on `|Im ρ|`
    set X : ℝ := (2:ℝ)^(k-1) with hXdef
    have hB2 : B = 2 * X := two_pow_eq_two_mul hk
    have hX1 : (1:ℝ) ≤ X := one_le_two_pow (k-1)
    have him : X ≤ |ρ.im| := by
      have hnorm_le : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im ρ
      have hre_abs : |ρ.re| ≤ 1 := by
        rw [abs_of_nonneg hre0]; exact hre1
      linarith
    have him_sq : X^2 ≤ ρ.im^2 := by
      rw [← sq_abs ρ.im]
      exact pow_le_pow_left₀ (by positivity) him 2
    have hweight : 1 / (1 + ρ.im^2)^2 ≤ 16 / B^4 := by
      have h1 : 1 / (1 + ρ.im^2)^2 ≤ 1 / X^4 := by
        rw [one_div, one_div]
        apply inv_anti₀ (by positivity)
        have hX2 : X^2 ≤ 1 + ρ.im^2 := by nlinarith
        have := pow_le_pow_left₀ (by positivity) hX2 2
        calc X^4 = (X^2)^2 := by ring
          _ ≤ (1 + ρ.im^2)^2 := this
      calc 1 / (1 + ρ.im^2)^2 ≤ 1 / X^4 := h1
        _ = 16 / B^4 := by
            rw [hB2]
            field_simp
            ring
    have hPhi := hCf ρ hre0 hre1
    rw [norm_pow]
    have hsq : ‖Phi f ρ‖^2 ≤ (Cf / (1 + ρ.im^2))^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hPhi 2
    refine hsq.trans ?_
    rw [div_pow]
    have hmul := mul_le_mul_of_nonneg_left hweight (sq_nonneg Cf)
    calc Cf ^ 2 / (1 + ρ.im ^ 2) ^ 2 = Cf ^ 2 * (1 / (1 + ρ.im ^ 2) ^ 2) := by
          rw [div_eq_mul_inv, one_div]
      _ ≤ Cf ^ 2 * (16 / B ^ 4) := hmul
  have hsum : ∑ ρ ∈ zeroSet T \ zeroSet B, ‖(Phi f ρ)^2‖ ≤
      ((zeroSet T \ zeroSet B).card : ℝ) * (Cf^2 * (16 / B^4)) := by
    calc ∑ ρ ∈ zeroSet T \ zeroSet B, ‖(Phi f ρ)^2‖ ≤ ∑ ρ ∈ zeroSet T \ zeroSet B, (Cf^2 * (16 / B^4)) :=
          Finset.sum_le_sum (fun ρ hρ => hpt ρ hρ)
      _ = ((zeroSet T \ zeroSet B).card : ℝ) * (Cf^2 * (16 / B^4)) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hbound1 : ‖∑ ρ ∈ zeroSet T \ zeroSet B, (Phi f ρ)^2‖ ≤ ((zeroSet T \ zeroSet B).card : ℝ) * (Cf^2 * (16 / B^4)) :=
    le_trans (norm_sum_le _ _) hsum
  have hDsub : zeroSet T \ zeroSet B ⊆ zeroSet ((2:ℝ)^(k+1)) := by
    intro ρ hρ
    rw [Finset.mem_sdiff] at hρ
    exact zeroSet_mono hT' hρ.1
  have hcardD : (((zeroSet T \ zeroSet B).card : ℝ)) ≤
      ((zeroSet ((2:ℝ)^(k+1))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hDsub
  have hcard := card_zeroSet_pow_le hC0 hN hk
  have hBpow : (2:ℝ)^(k+1) = 2 * B := by
    rw [hBdef, pow_succ]; ring
  have hDcard : (((zeroSet T \ zeroSet B).card : ℝ)) ≤ 2 * C0 * ((k : ℝ) + 1) * B := by
    refine hcardD.trans ?_
    simpa [hBpow, hBdef] using hcard
  have hmul : (((zeroSet T \ zeroSet B).card : ℝ)) * (Cf^2 * (16 / B^4))
      ≤ (2 * C0 * ((k : ℝ) + 1) * B) * (Cf^2 * (16 / B^4)) := by
    exact mul_le_mul_of_nonneg_right hDcard (by positivity)
  have hBne : B ≠ 0 := by positivity
  have hstep : (2 * C0 * ((k : ℝ) + 1) * B) * (Cf^2 * (16 / B^4))
      = 32 * Cf^2 * C0 * (((k : ℝ) + 1) / B^3) := by
    field_simp [hBne]
    ring
  have hk_le : ((k : ℝ) + 1) / B^3 ≤ (1/4)^k := by
    have hk1 : ((k : ℝ) + 1) ≤ B := by
      rw [hBdef]; exact nat_add_one_le_two_pow k
    have hB2eq : B^2 = (4:ℝ)^k := by
      rw [hBdef, ← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    calc ((k : ℝ) + 1) / B^3 ≤ B / B^3 := by
          apply div_le_div_of_nonneg_right hk1 (by positivity)
      _ = 1 / B^2 := by field_simp [hBne]
      _ = (1/4)^k := by
          rw [hB2eq, one_div, ← inv_pow]
          norm_num
  have hConst : 0 ≤ 32 * Cf^2 * C0 := by positivity
  have hfinal : (2 * C0 * ((k : ℝ) + 1) * B) * (Cf^2 * (16 / B^4))
      ≤ 32 * Cf^2 * C0 * (1/4)^k := by
    rw [hstep]
    exact mul_le_mul_of_nonneg_left hk_le hConst
  exact le_trans hsum (le_trans hmul hfinal)


lemma exists_dyadic_interval {T : ℝ} (hT : 2 ≤ T) :
    ∃ m : ℕ, (2:ℝ)^(m+1) ≤ T ∧ T < (2:ℝ)^(m+2) := by
  have hne : {n : ℕ | T < (2:ℝ)^n}.Nonempty := by
    obtain ⟨n, hn⟩ := exists_nat_gt T
    refine ⟨n, ?_⟩
    have h2n : (n : ℝ) ≤ (2:ℝ)^n := by
      exact_mod_cast Nat.le_of_lt n.lt_two_pow_self
    exact lt_of_lt_of_le hn h2n
  let n := Nat.find hne
  have hn : T < (2:ℝ)^n := Nat.find_spec hne
  have hn2 : 2 ≤ n := by
    by_contra h
    push Not at h
    interval_cases n
    · simp at hn; linarith
    · simp at hn; linarith
  refine ⟨n - 2, ?_, ?_⟩
  · have hmin : ¬ T < (2:ℝ)^(n - 1) := Nat.find_min hne (by omega)
    push Not at hmin
    have : n - 2 + 1 = n - 1 := by omega
    rw [this]; exact hmin
  · have : n - 2 + 2 = n := by omega
    rw [this]; exact hn

lemma cauchySeq_Qtrunc_pow {f : ℝ → ℝ} (hf : EvenRealTest f) (hN : ZeroCountingBound) :
    CauchySeq (fun n : ℕ => Qtrunc f ((2:ℝ)^(n+1))) := by
  obtain ⟨Cf, hCfnn, hCf⟩ := norm_Phi_le hf
  obtain ⟨C0, hC0pos, hN⟩ := hN
  refine cauchySeq_of_le_geometric (C := 32 * Cf^2 * C0) (r := 1/4) (by norm_num) ?_
  intro n
  have h := norm_Qtrunc_sub_le hf hCfnn hC0pos.le hCf hN (k := n+1) (by omega)
    (T := (2:ℝ)^((n+1)+1)) (by apply pow_le_pow_right₀ (by norm_num); omega) (le_refl _)
  have hpowle : (1/4:ℝ)^(n+1) ≤ (1/4)^n := by
    rw [pow_succ]
    have hnn : (0:ℝ) ≤ (1/4)^n := by positivity
    nlinarith
  calc dist (Qtrunc f ((2:ℝ)^(n+1))) (Qtrunc f ((2:ℝ)^((n+1)+1)))
      = ‖Qtrunc f ((2:ℝ)^((n+1)+1)) - Qtrunc f ((2:ℝ)^(n+1))‖ := by
        rw [dist_eq_norm, norm_sub_rev]
    _ ≤ (32 * Cf^2 * C0) * (1/4)^(n+1) := h
    _ ≤ (32 * Cf^2 * C0) * (1/4)^n := by
        apply mul_le_mul_of_nonneg_left hpowle (by positivity)

lemma dist_lt_of_dist_lt_half {a b c : ℂ} {ε : ℝ}
    (h1 : dist a b < ε/2) (h2 : dist b c < ε/2) : dist a c < ε := by
  have h := dist_triangle a b c
  have h' := add_lt_add h1 h2
  have hε : ε/2 + ε/2 = ε := by ring
  rw [hε] at h'
  exact lt_of_le_of_lt h h'

theorem tendsto_Qtrunc {f : ℝ → ℝ} (hf : EvenRealTest f) (hN : ZeroCountingBound) :
    ∃ L : ℂ, Tendsto (fun T : ℝ => Qtrunc f T) atTop (𝓝 L) := by
  obtain ⟨Cf, hCfnn, hCf⟩ := norm_Phi_le hf
  obtain ⟨C0, hC0pos, hN⟩ := hN
  have hcau := cauchySeq_Qtrunc_pow hf ⟨C0, hC0pos, hN⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨L, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M1, hM1⟩ := (Metric.tendsto_atTop.mp hL) (ε/2) (by linarith)
  have hgeom : Tendsto (fun k : ℕ => (32 * Cf^2 * C0) * (1/4)^k) atTop (𝓝 0) := by
    have hbase : Tendsto (fun k : ℕ => (1/4:ℝ)^k) atTop (𝓝 0) := by
      apply tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      norm_num
    simpa using hbase.const_mul (32 * Cf^2 * C0)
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
      apply pow_le_pow_right₀ (by norm_num)
      omega
    linarith
  have hM1le : M1 ≤ m :=
    le_trans (le_max_left M1 M2) (le_trans (le_max_left (max M1 M2) 1) hmK)
  have hM2le : M2 ≤ m :=
    le_trans (le_max_right M1 M2) (le_trans (le_max_left (max M1 M2) 1) hmK)
  have hdiff := norm_Qtrunc_sub_le hf hCfnn hC0pos.le hCf hN (k := m+1) (by omega) (T := T) hm1 (le_of_lt hm2)
  have hdist1 : dist (Qtrunc f T) (Qtrunc f ((2:ℝ)^(m+1))) < ε/2 := by
    rw [dist_eq_norm]
    have hstep : (32 * Cf^2 * C0) * (1/4)^(m+1) ≤ (32 * Cf^2 * C0) * (1/4)^m := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [pow_succ]
      have hnn : (0:ℝ) ≤ (1/4)^m := by positivity
      nlinarith
    have hlt := hM2 m hM2le
    have hval : dist ((32 * Cf^2 * C0) * (1/4)^m) 0 = (32 * Cf^2 * C0) * (1/4)^m := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    rw [hval] at hlt
    exact lt_of_le_of_lt (le_trans hdiff hstep) hlt
  have hdist2 : dist (Qtrunc f ((2:ℝ)^(m+1))) L < ε/2 := hM1 m hM1le
  exact dist_lt_of_dist_lt_half hdist1 hdist2

/-- **Weil convergence from zero counting**: the Riemann–von Mangoldt bound
`N(T) = O(T log T)` implies convergence of the ball-truncated zero sums
`Q_T(f) = Σ_{|ρ| ≤ T} Φ_f(ρ)^2` for every even real `C_c^∞` test function. -/
theorem weilConvergence_of_zeroCounting (hN : ZeroCountingBound) :
    WeilEF.WeilConvergence := by
  intro f hf
  obtain ⟨L, hL⟩ := tendsto_Qtrunc hf hN
  refine ⟨L.re, ?_⟩
  unfold WeilEF.IsWeilLimit
  have hre : Tendsto (fun T : ℝ => (Qtrunc f T).re) atTop (𝓝 L.re) := by
    have h := (Complex.reCLM.continuous.tendsto L).comp hL
    simpa [Function.comp_def, Complex.reCLM_apply] using h
  exact hre

end WeilZeroConv
