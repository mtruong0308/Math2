import ArchRe2
import CorrectedReductionMult
import BallStripMult
import TargetA
import TargetAMultiplicity

set_option maxHeartbeats 1600000

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators ContDiff

open Classical

namespace WeilHadamard

open WeilEF WeilZeroConv WeilCritLineRe WeilContour

/-! ## Multiplicity-weighted summability of the zero sum -/

lemma mult_shell_sum_le {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hN : ∀ T : ℝ, 2 ≤ T →
      (∑ ρ ∈ zeroSet T, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ C0 * T * Real.log T)
    {k : ℕ} (hk : 1 ≤ k) :
    ∑ ρ ∈ zeroSet ((2 : ℝ) ^ (k + 1)) \ zeroSet ((2 : ℝ) ^ k),
        (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2
      ≤ 2 * C0 * ((k : ℝ) + 1) / (2 : ℝ) ^ k := by
  set B : ℝ := (2 : ℝ) ^ k with hBdef
  have hBpos : 0 < B := by positivity
  have hpoint : ∀ ρ ∈ zeroSet ((2 : ℝ) ^ (k + 1)) \ zeroSet ((2 : ℝ) ^ k),
      (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2
        ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) * (1 / B ^ 2) := by
    intro ρ hρ
    rw [Finset.mem_sdiff] at hρ
    have hgt : B < ‖ρ‖ := by
      by_contra hle
      push Not at hle
      apply hρ.2
      rw [mem_zeroSet]
      refine ⟨?_, (mem_zeroSet.mp hρ.1).2⟩
      simpa [Metric.mem_closedBall, dist_zero_right, hBdef] using hle
    have hpos : 0 < ‖ρ‖ := by linarith
    have hmnn : 0 ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) := by positivity
    rw [div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ hmnn
    apply one_div_le_one_div_of_le (by positivity) (by nlinarith)
  calc ∑ ρ ∈ zeroSet ((2 : ℝ) ^ (k + 1)) \ zeroSet ((2 : ℝ) ^ k),
        (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2
      ≤ ∑ ρ ∈ zeroSet ((2 : ℝ) ^ (k + 1)) \ zeroSet ((2 : ℝ) ^ k),
          (analyticOrderNatAt riemannZeta ρ : ℝ) * (1 / B ^ 2) :=
        Finset.sum_le_sum hpoint
    _ = (∑ ρ ∈ zeroSet ((2 : ℝ) ^ (k + 1)) \ zeroSet ((2 : ℝ) ^ k),
          (analyticOrderNatAt riemannZeta ρ : ℝ)) * (1 / B ^ 2) := by
        rw [Finset.sum_mul]
    _ ≤ (∑ ρ ∈ zeroSet ((2 : ℝ) ^ (k + 1)),
          (analyticOrderNatAt riemannZeta ρ : ℝ)) * (1 / B ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        intro x _ _; positivity
    _ ≤ (C0 * (2 : ℝ) ^ (k + 1) * Real.log ((2 : ℝ) ^ (k + 1))) * (1 / B ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply hN
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ (k + 1) := by
              apply pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ 2 * C0 * ((k : ℝ) + 1) / (2 : ℝ) ^ k := by
        have hlog : Real.log ((2 : ℝ) ^ (k + 1)) = ((k : ℝ) + 1) * Real.log 2 := by
          rw [Real.log_pow]; push_cast; ring
        have hlog2le : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        have h2k : (0 : ℝ) < 2 ^ k := by positivity
        have hknn : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
        rw [hlog]
        have hstep : C0 * 2 ^ (k + 1) * (((k : ℝ) + 1) * Real.log 2) * (1 / B ^ 2)
            = C0 * ((k : ℝ) + 1) * Real.log 2 * (2 ^ (k + 1) / B ^ 2) := by ring
        rw [hstep]
        have hratio : 2 ^ (k + 1) / B ^ 2 = 2 / 2 ^ k := by
          rw [hBdef, pow_succ, sq]
          field_simp [h2k.ne']
        rw [hratio]
        calc C0 * ((k : ℝ) + 1) * Real.log 2 * (2 / 2 ^ k)
            ≤ C0 * ((k : ℝ) + 1) * 1 * (2 / 2 ^ k) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact mul_le_mul_of_nonneg_left hlog2le (by positivity)
          _ = 2 * C0 * ((k : ℝ) + 1) / 2 ^ k := by ring

lemma sum_zeroSet_mult_pow_le {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hN : ∀ T : ℝ, 2 ≤ T →
      (∑ ρ ∈ zeroSet T, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ C0 * T * Real.log T)
    (n : ℕ) :
    ∑ ρ ∈ zeroSet ((2 : ℝ) ^ (n + 1)), (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2
      ≤ (∑ ρ ∈ zeroSet 2, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2)
        + 2 * C0 * ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + 1) / (2 : ℝ) ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsub : zeroSet ((2 : ℝ) ^ (n + 1)) ⊆ zeroSet ((2 : ℝ) ^ (n + 2)) := by
      apply zeroSet_mono
      apply pow_le_pow_right₀ (by norm_num) (by omega)
    have hsplit : ∑ ρ ∈ zeroSet ((2 : ℝ) ^ (n + 2)),
          (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2
        = ∑ ρ ∈ zeroSet ((2 : ℝ) ^ (n + 1)),
              (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2
          + ∑ ρ ∈ zeroSet ((2 : ℝ) ^ (n + 2)) \ zeroSet ((2 : ℝ) ^ (n + 1)),
              (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2 := by
      rw [← Finset.sum_sdiff hsub]
      ring
    have hpow : n + 2 = (n + 1) + 1 := by omega
    have hIcc : ∑ k ∈ Finset.Icc 1 (n + 1), ((k : ℝ) + 1) / (2 : ℝ) ^ k
        = (∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + 1) / (2 : ℝ) ^ k)
          + ((↑(n + 1) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) := by
      rw [Finset.sum_Icc_succ_top (by omega)]
    have hshell : ∑ ρ ∈ zeroSet ((2 : ℝ) ^ (n + 2)) \ zeroSet ((2 : ℝ) ^ (n + 1)),
          (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2
        ≤ 2 * C0 * ((↑(n + 1) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) := by
      have h := mult_shell_sum_le hC0 hN (k := n + 1) (by omega)
      rwa [← hpow] at h
    calc ∑ ρ ∈ zeroSet ((2 : ℝ) ^ (n + 2)),
          (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2
        = ∑ ρ ∈ zeroSet ((2 : ℝ) ^ (n + 1)),
              (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2
          + ∑ ρ ∈ zeroSet ((2 : ℝ) ^ (n + 2)) \ zeroSet ((2 : ℝ) ^ (n + 1)),
              (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2 := hsplit
      _ ≤ ((∑ ρ ∈ zeroSet 2, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2)
            + 2 * C0 * ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + 1) / (2 : ℝ) ^ k)
          + 2 * C0 * ((↑(n + 1) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) :=
          add_le_add ih hshell
      _ = (∑ ρ ∈ zeroSet 2, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2)
            + 2 * C0 * ∑ k ∈ Finset.Icc 1 (n + 1), ((k : ℝ) + 1) / (2 : ℝ) ^ k := by
          rw [hIcc]
          ring

lemma sum_inv_sq_zeroSet_mult_le
    (hN : ∃ C0 : ℝ, 0 < C0 ∧ ∀ T : ℝ, 2 ≤ T →
      (∑ ρ ∈ zeroSet T, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ C0 * T * Real.log T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℝ, 2 ≤ T →
      ∑ ρ ∈ zeroSet T, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2 ≤ K := by
  obtain ⟨C0, hC0pos, hN⟩ := hN
  let K0 : ℝ := ∑ ρ ∈ zeroSet 2, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2
  have hK0nn : 0 ≤ K0 := by
    apply Finset.sum_nonneg
    intro ρ _
    positivity
  refine ⟨K0 + 6 * C0, by positivity, fun T hT => ?_⟩
  obtain ⟨m, hm1, hm2⟩ := exists_dyadic_interval hT
  have hTle : T ≤ (2 : ℝ) ^ (m + 2) := le_of_lt hm2
  have hsub : zeroSet T ⊆ zeroSet ((2 : ℝ) ^ (m + 2)) := zeroSet_mono hTle
  have hsum_le : ∑ ρ ∈ zeroSet T, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2
      ≤ ∑ ρ ∈ zeroSet ((2 : ℝ) ^ (m + 2)),
          (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro ρ _ _
    positivity
  have hpow := sum_zeroSet_mult_pow_le hC0pos.le hN (m + 1)
  have hgeom := geom_weight_sum_le (m + 1)
  have hC0nn : 0 ≤ 2 * C0 := by positivity
  calc ∑ ρ ∈ zeroSet T, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2
      ≤ ∑ ρ ∈ zeroSet ((2 : ℝ) ^ (m + 2)),
          (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2 := hsum_le
    _ ≤ K0 + 2 * C0 * ∑ k ∈ Finset.Icc 1 (m + 1), ((k : ℝ) + 1) / (2 : ℝ) ^ k := hpow
    _ ≤ K0 + 2 * C0 * 3 := by
        have hmul : 2 * C0 * (∑ k ∈ Finset.Icc 1 (m + 1), ((k : ℝ) + 1) / (2 : ℝ) ^ k)
            ≤ 2 * C0 * 3 := mul_le_mul_of_nonneg_left hgeom hC0nn
        linarith
    _ = K0 + 6 * C0 := by ring

/-- Summability of `m_ρ / |ρ|^2` over the nontrivial zeros, from the
multiplicity-weighted zero counting bound. -/
lemma summable_mult_inv_norm_sq_zeros
    (hN : ∃ C0 : ℝ, 0 < C0 ∧ ∀ T : ℝ, 2 ≤ T →
      (∑ ρ ∈ zeroSet T, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ C0 * T * Real.log T) :
    Summable (fun ρ : ℂ => if NontrivialZero ρ then
      ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / ‖ρ‖ ^ 2 else 0) := by
  obtain ⟨K, hKnn, hK⟩ := sum_inv_sq_zeroSet_mult_le hN
  apply summable_of_sum_le (c := K)
  · intro ρ
    dsimp only
    split_ifs <;> positivity
  · intro u
    let U : Finset ℂ := u.filter (fun ρ => NontrivialZero ρ)
    have hsum_eq : ∑ ρ ∈ u, (if NontrivialZero ρ then
        ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / ‖ρ‖ ^ 2 else 0)
        = ∑ ρ ∈ U, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / ‖ρ‖ ^ 2 := by
      rw [Finset.sum_filter]
    rw [hsum_eq]
    let T : ℝ := max 2 (∑ ρ ∈ U, ‖ρ‖)
    have hT : 2 ≤ T := le_max_left _ _
    have hUsub : U ⊆ zeroSet T := by
      intro ρ hρU
      have hρ := Finset.mem_filter.mp hρU
      rw [mem_zeroSet]
      refine ⟨?_, hρ.2⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hle : ‖ρ‖ ≤ ∑ σ ∈ U, ‖σ‖ :=
        Finset.single_le_sum (fun σ _ => norm_nonneg σ) hρU
      exact hle.trans (le_max_right _ _)
    have hcast : ∑ ρ ∈ U, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / ‖ρ‖ ^ 2
        = ∑ ρ ∈ U, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro ρ _
      push_cast
      ring
    rw [hcast]
    calc ∑ ρ ∈ U, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2
        ≤ ∑ ρ ∈ zeroSet T, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hUsub
          intro ρ _ _
          positivity
      _ ≤ K := hK T hT

lemma summable_mult_inv_one_add_norm_sq_zeros
    (hN : ∃ C0 : ℝ, 0 < C0 ∧ ∀ T : ℝ, 2 ≤ T →
      (∑ ρ ∈ zeroSet T, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ C0 * T * Real.log T) :
    Summable (fun ρ : ℂ => if NontrivialZero ρ then
      ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / (1 + ‖ρ‖ ^ 2) else 0) := by
  have hbase := summable_mult_inv_norm_sq_zeros hN
  refine Summable.of_nonneg_of_le
    (f := fun ρ : ℂ => if NontrivialZero ρ then
      ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / ‖ρ‖ ^ 2 else 0)
    (g := fun ρ : ℂ => if NontrivialZero ρ then
      ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / (1 + ‖ρ‖ ^ 2) else 0) ?_ ?_ hbase
  · intro ρ; split_ifs <;> positivity
  · intro ρ
    by_cases h : NontrivialZero ρ
    · simp only [h, if_true]
      have hne := nontrivialZero_ne_zero h
      have hpos : 0 < ‖ρ‖ ^ 2 := by positivity
      have hmnn : 0 ≤ ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) := by positivity
      apply div_le_div_of_nonneg_left hmnn (by positivity) (by nlinarith [sq_nonneg ‖ρ‖])
    · simp [h]

/-- Multiplicity-weighted summability of `Φ_g(ρ)` over the nontrivial zeros. -/
lemma summable_zeroMult_Phi {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Summable (fun ρ : ℂ => if NontrivialZero ρ then
      (analyticOrderNatAt riemannZeta ρ : ℂ) * Phi g ρ else 0) := by
  obtain ⟨C0, hC0pos, hN⟩ := TargetA.exists_multiplicity_zeroCountingBound
  obtain ⟨Cf, hCfnn, hCf⟩ := norm_Phi_le hg
  apply Summable.of_norm_bounded
    (g := fun ρ : ℂ => (2 * Cf) * (if NontrivialZero ρ then
      ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / (1 + ‖ρ‖ ^ 2) else 0))
  · exact (summable_mult_inv_one_add_norm_sq_zeros ⟨C0, hC0pos, hN⟩).mul_left (2 * Cf)
  · intro ρ
    by_cases h : NontrivialZero ρ
    · simp only [h, if_true]
      have hb := norm_Phi_le_zeroSet hg hCfnn hCf h
      rw [norm_mul, Complex.norm_natCast]
      calc ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) * ‖Phi g ρ‖
          ≤ ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) * (2 * Cf / (1 + ‖ρ‖ ^ 2)) := by
            gcongr
        _ = (2 * Cf) * (((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / (1 + ‖ρ‖ ^ 2)) := by
            ring
    · simp [h]

lemma tendsto_sum_zeroSet_mult_Phi {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Tendsto (fun T : ℝ => ∑ ρ ∈ zeroSet T,
      (analyticOrderNatAt riemannZeta ρ : ℂ) * Phi g ρ) atTop
      (𝓝 (∑' ρ : ℂ, if NontrivialZero ρ then
        (analyticOrderNatAt riemannZeta ρ : ℂ) * Phi g ρ else 0)) := by
  have hf := summable_zeroMult_Phi hg
  refine (tendsto_sum_zeroSet_of_summable hf ?_).congr ?_
  · intro ρ hρ; simp [hρ]
  · intro T
    apply Finset.sum_congr rfl
    intro ρ hρ
    rw [if_pos (mem_zeroSet.mp hρ).2]

/-! ## From the Hadamard integral identity to the explicit formula (with multiplicity) -/

/-- The multiplicity-corrected explicit formula (3.1) from the Hadamard-product integral
identity `HadamardIntegralIdentity`; all other inputs are discharged unconditionally
(`MellinPerronAt2`, `ArchimedeanRe2Limit`, multiplicity zero counting). -/
theorem explicitFormula31Mult_of_hadamard (hHad : HadamardIntegralIdentity) :
    ExplicitFormula31Mult := by
  intro g hg
  let TsumMult : ℂ := ∑' ρ : ℂ, if NontrivialZero ρ then
    (analyticOrderNatAt riemannZeta ρ : ℂ) * Phi g ρ else 0
  have hL1 : Tendsto (fun T : ℝ => lineIntegralTrunc g 2 T) atTop
      (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ)) := by
    have h := WeilMP.mellinPerron g hg 2 (by norm_num)
    exact h
  have hE1 := tendsto_E1 (g := g) hg
  have hE2 := archimedeanRe2Limit g hg
  have hHad' := hHad g hg
  have hCombined : Tendsto (fun T : ℝ =>
      ((1 / (2 * Real.pi)) * (∫ t in (-T)..T,
        ((1 : ℂ) / (2 + Complex.I * (t : ℂ)) +
          (1 : ℂ) / (2 + Complex.I * (t : ℂ) - 1)) * Phi g (2 + Complex.I * (t : ℂ))))
      + ((1 / (2 * Real.pi)) * (∫ t in (-T)..T,
        (-(1 / 2 : ℂ) * Complex.log (↑Real.pi) +
          (1 / 2 : ℂ) * Complex.digamma ((2 + Complex.I * (t : ℂ)) / 2)) *
            Phi g (2 + Complex.I * (t : ℂ))))
      - ((1 / (2 * Real.pi)) * (∫ t in (-T)..T,
        logDeriv xi (2 + Complex.I * (t : ℂ)) * Phi g (2 + Complex.I * (t : ℂ)))))
      atTop (𝓝 (Phi g 1 + (1 / 2 : ℂ) * (archIntegral g : ℂ) - (1 / 2 : ℂ) * TsumMult)) := by
    exact (hE1.add hE2).sub hHad'
  have hL2 : Tendsto (fun T : ℝ => lineIntegralTrunc g 2 T) atTop
      (𝓝 (Phi g 1 + (1 / 2 : ℂ) * (archIntegral g : ℂ) - (1 / 2 : ℂ) * TsumMult)) := by
    refine hCombined.congr ?_
    intro T
    exact (lineIntegralTrunc_eq_parts hg T).symm
  have heq : ((primeSumGen g / 2 : ℝ) : ℂ) =
      Phi g 1 + (1 / 2 : ℂ) * (archIntegral g : ℂ) - (1 / 2 : ℂ) * TsumMult :=
    tendsto_nhds_unique hL1 hL2
  have hlim_sum := tendsto_sum_zeroSet_mult_Phi hg
  have hlim_zero : Tendsto (fun T : ℝ => zeroSide31Mult g T) atTop
      (𝓝 ((2 : ℂ) * Phi g 1 - TsumMult)) := by
    have h2 : Tendsto (fun T : ℝ => (2 : ℂ) * Phi g 1 -
        ∑ ρ ∈ zeroSet T, (analyticOrderNatAt riemannZeta ρ : ℂ) * Phi g ρ)
        atTop (𝓝 ((2 : ℂ) * Phi g 1 - TsumMult)) :=
      tendsto_const_nhds.sub hlim_sum
    refine h2.congr ?_
    intro T
    simp only [zeroSide31Mult, zeroMult]
    rw [Phi_one_eq_Phi_zero g hg.even]
    ring
  have hval : (2 : ℂ) * Phi g 1 - TsumMult = ((primeSumGen g - archIntegral g : ℝ) : ℂ) := by
    have h := congrArg (fun z : ℂ => 2 * z) heq
    have hp : ((2 : ℂ) * ((primeSumGen g / 2 : ℝ) : ℂ)) = (primeSumGen g : ℂ) := by
      push_cast; ring
    rw [hp] at h
    have h' : (primeSumGen g : ℂ) = 2 * Phi g 1 + (archIntegral g : ℂ) - TsumMult := by
      calc (primeSumGen g : ℂ)
          = 2 * (Phi g 1 + (1 / 2 : ℂ) * (archIntegral g : ℂ) - (1 / 2 : ℂ) * TsumMult) := h
        _ = 2 * Phi g 1 + (archIntegral g : ℂ) - TsumMult := by ring
    push_cast
    rw [h']
    ring
  rw [← hval]
  exact hlim_zero

/-- Every multiplicity-weighted zero-counting bound (in particular the unconditional one)
gives the multiplicity-weighted ball/strip agreement. -/
lemma ballStripAgreementMult_unconditional : BallStripAgreementMult :=
  ballStripAgreementMult_of_multZeroCounting (by
    obtain ⟨C, hC, h⟩ := TargetA.exists_multiplicity_zeroCountingBound
    refine ⟨C, hC, fun T hT => ?_⟩
    have h' := h T hT
    simpa only [Nat.cast_sum] using h')

/-- **The multiplicity-corrected contour shift from the multiplicity-corrected explicit
formula**: uses the unconditional `MellinPerron`, `tendsto_two_mul_critLineRePartial`
and ball/strip agreement. -/
theorem contourShiftMult_of_explicitFormula31Mult (hEF : ExplicitFormula31Mult) :
    ContourShiftMult := by
  intro g hg c hc
  have hMP : MellinPerron := WeilMP.mellinPerron
  have hBSg := ballStripAgreementMult_unconditional g hg
  have hCritReal := tendsto_two_mul_critLineRePartial hg
  have hCrit : Tendsto (fun T : ℝ => 2 * (critLineRePartial g T : ℂ)) atTop
      (𝓝 ((archIntegral g : ℝ) : ℂ)) := by
    have h := (Complex.continuous_ofReal.tendsto (archIntegral g)).comp hCritReal
    simpa [Function.comp_def, Complex.ofReal_mul, Complex.ofReal_ofNat] using h
  have hL2 : Tendsto (fun T : ℝ => lineIntegralTrunc g 2 T) atTop
      (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ)) := hMP g hg 2 (by norm_num)
  have hEFg := hEF g hg
  have hZeq : ∀ T : ℝ, zeroSide31Mult g T =
      2 * lineIntegralTrunc g 2 T - 2 * (critLineRePartial g T : ℂ)
        - 2 * (lineIntegralTrunc g 2 T
            - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
            - (critLineRePartial g T : ℂ))
        + ((∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) -
            (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ)) := by
    intro T
    have hw := sum_strip_weighted_mult g hg T
    simp only [zeroSide31Mult]
    rw [← Phi_one_eq_Phi_zero g hg.even]
    rw [hw]
    ring
  have hE2lim : Tendsto (fun T : ℝ =>
      lineIntegralTrunc g 2 T
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
        - (critLineRePartial g T : ℂ)) atTop (𝓝 0) := by
    have hEq : ∀ T : ℝ,
        lineIntegralTrunc g 2 T
          - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
          - (critLineRePartial g T : ℂ)
        = ((2 * lineIntegralTrunc g 2 T - 2 * (critLineRePartial g T : ℂ))
            + ((∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) -
                (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ))
            - zeroSide31Mult g T) / 2 := by
      intro T
      rw [hZeq T]
      ring
    have hlim : Tendsto (fun T : ℝ =>
        ((2 * lineIntegralTrunc g 2 T - 2 * (critLineRePartial g T : ℂ))
            + ((∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) -
                (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ))
            - zeroSide31Mult g T) / 2) atTop
        (𝓝 (((2 * ((primeSumGen g / 2 : ℝ) : ℂ) - ((archIntegral g : ℝ) : ℂ)) + 0
            - ((primeSumGen g - archIntegral g : ℝ) : ℂ)) / 2)) := by
      have h1 : Tendsto (fun T : ℝ => 2 * lineIntegralTrunc g 2 T) atTop
          (𝓝 (2 * ((primeSumGen g / 2 : ℝ) : ℂ))) := hL2.const_mul 2
      exact (((h1.sub hCrit).add hBSg).sub hEFg).div_const 2
    have hzero : ((2 * ((primeSumGen g / 2 : ℝ) : ℂ) - ((archIntegral g : ℝ) : ℂ)) + 0
            - ((primeSumGen g - archIntegral g : ℝ) : ℂ)) / 2 = 0 := by
      push_cast; ring
    rw [hzero] at hlim
    exact hlim.congr (fun T => (hEq T).symm)
  have hZlim : Tendsto (fun T : ℝ =>
      (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
        + (critLineRePartial g T : ℂ)) atTop (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ)) := by
    have h := hL2.sub hE2lim
    have h' : Tendsto (fun T : ℝ => lineIntegralTrunc g 2 T -
        (lineIntegralTrunc g 2 T
          - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
          - (critLineRePartial g T : ℂ))) atTop
        (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ)) := by
      simpa using h
    refine h'.congr ?_
    intro T
    ring
  have hLc : Tendsto (fun T : ℝ => lineIntegralTrunc g c T) atTop
      (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ)) := hMP g hg c hc
  have hfinal : Tendsto (fun T : ℝ => lineIntegralTrunc g c T -
      ((Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
        + (critLineRePartial g T : ℂ))) atTop (𝓝 0) := by
    have h := hLc.sub hZlim
    simpa using h
  refine hfinal.congr ?_
  intro T
  simp only [WeilHadamard.lineIntegralTrunc, WeilContour.lineIntegralTrunc]
  ring

theorem contourShiftMult_of_hadamard (hHad : HadamardIntegralIdentity) : ContourShiftMult :=
  contourShiftMult_of_explicitFormula31Mult (explicitFormula31Mult_of_hadamard hHad)

theorem contourShiftReal_of_hadamard_simple (hHad : HadamardIntegralIdentity)
    (hS : SimpleNontrivialZeros) : ContourShiftReal :=
  contourShiftReal_of_mult hS (contourShiftMult_of_hadamard hHad)

theorem explicitFormula31_of_hadamard_simple (hHad : HadamardIntegralIdentity)
    (hS : SimpleNontrivialZeros) : WeilEF.ExplicitFormula31 :=
  explicitFormula31_of_zeroCounting_contourReal TargetA.zeroCountingBound
    (contourShiftReal_of_hadamard_simple hHad hS)

theorem explicitFormula_of_hadamard_simple (hHad : HadamardIntegralIdentity)
    (hS : SimpleNontrivialZeros) : WeilEF.ExplicitFormula :=
  explicitFormula31_iff.mp (explicitFormula31_of_hadamard_simple hHad hS)

/-- Conversely, the multiplicity-corrected explicit formula implies the Hadamard-product
integral identity (so the two are equivalent modulo the unconditional inputs). -/
theorem hadamardIntegralIdentity_of_explicitFormula31Mult (hEF : ExplicitFormula31Mult) :
    HadamardIntegralIdentity := by
  intro g hg
  let TsumMult : ℂ := ∑' ρ : ℂ, if NontrivialZero ρ then
    (analyticOrderNatAt riemannZeta ρ : ℂ) * Phi g ρ else 0
  have hlim_sum := tendsto_sum_zeroSet_mult_Phi hg
  have hEFg := hEF g hg
  have hTsum : TsumMult = 2 * Phi g 1 - (primeSumGen g : ℂ) + (archIntegral g : ℂ) := by
    have h2 : Tendsto (fun T : ℝ => (2 : ℂ) * Phi g 1 -
        ∑ ρ ∈ zeroSet T, (analyticOrderNatAt riemannZeta ρ : ℂ) * Phi g ρ)
        atTop (𝓝 ((2 : ℂ) * Phi g 1 - TsumMult)) :=
      tendsto_const_nhds.sub hlim_sum
    have h3 : Tendsto (fun T : ℝ => (2 : ℂ) * Phi g 1 -
        ∑ ρ ∈ zeroSet T, (analyticOrderNatAt riemannZeta ρ : ℂ) * Phi g ρ)
        atTop (𝓝 (((primeSumGen g - archIntegral g : ℝ) : ℂ))) := by
      refine hEFg.congr ?_
      intro T
      simp only [zeroSide31Mult, zeroMult]
      rw [Phi_one_eq_Phi_zero g hg.even]
      ring
    have huniq := tendsto_nhds_unique h2 h3
    have h4 : (2 : ℂ) * Phi g 1 - TsumMult =
        (primeSumGen g : ℂ) - (archIntegral g : ℂ) := by
      rw [huniq]
      push_cast
      ring
    linear_combination -h4
  have hE1 := tendsto_E1 (g := g) hg
  have hE2 := archimedeanRe2Limit g hg
  have hL2 : Tendsto (fun T : ℝ => lineIntegralTrunc g 2 T) atTop
      (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ)) := by
    have h := WeilMP.mellinPerron g hg 2 (by norm_num)
    exact h
  have hE3 : Tendsto (fun T : ℝ => (1 / (2 * Real.pi)) * (∫ t in (-T)..T,
      logDeriv xi (2 + Complex.I * (t : ℂ)) * Phi g (2 + Complex.I * (t : ℂ))))
      atTop (𝓝 ((1 / 2 : ℂ) * TsumMult)) := by
    have hcomb := (hE1.add hE2).sub hL2
    have hlim : (Phi g 1 + (1 / 2 : ℂ) * (archIntegral g : ℂ) -
        ((primeSumGen g / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) * TsumMult := by
      rw [hTsum]
      push_cast
      ring
    rw [hlim] at hcomb
    refine hcomb.congr ?_
    intro T
    have hparts := lineIntegralTrunc_eq_parts hg T
    rw [hparts]
    ring
  simpa [TsumMult] using hE3

theorem hadamardIntegralIdentity_iff_explicitFormula31Mult :
    HadamardIntegralIdentity ↔ ExplicitFormula31Mult :=
  ⟨explicitFormula31Mult_of_hadamard, hadamardIntegralIdentity_of_explicitFormula31Mult⟩

theorem explicitFormula31Mult_of_contourShiftMult (hCS : ContourShiftMult) :
    ExplicitFormula31Mult :=
  explicitFormula31Mult_of_mellinPerron_contourMult_ballStripMult
    WeilMP.mellinPerron hCS ballStripAgreementMult_unconditional

theorem contourShiftMult_iff_hadamardIntegralIdentity :
    ContourShiftMult ↔ HadamardIntegralIdentity :=
  ⟨fun h => hadamardIntegralIdentity_of_explicitFormula31Mult
      (explicitFormula31Mult_of_contourShiftMult h),
   contourShiftMult_of_hadamard⟩

end WeilHadamard
