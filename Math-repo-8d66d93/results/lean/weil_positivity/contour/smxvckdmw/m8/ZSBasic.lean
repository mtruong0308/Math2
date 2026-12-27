import Summability
import AutomaticLimit
import VerticalLine
import MainTheorem

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators ContDiff
open Classical

namespace WeilZeroSum

open WeilEF WeilContour WeilCritLineRe WeilZeroConv

/-- Multiplicity-weighted zero-counting bound in real-valued sum form. -/
lemma exists_mult_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (∑ ρ ∈ zeroSet T, (analyticOrderNatAt riemannZeta ρ : ℝ))
        ≤ C * T * Real.log T := by
  obtain ⟨C, hC, h⟩ := WeilCritLineRe.multZeroCountingBound_unconditional
  refine ⟨C, hC, fun T hT => ?_⟩
  have h' := h T hT
  simpa only [Nat.cast_sum] using h'

/-- Summability of the multiplicity-weighted inverse-square zero series. -/
theorem summable_zeroMult_inv_norm_sq :
    Summable (fun ρ : ℂ =>
      if NontrivialZero ρ then (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2 else 0) := by
  obtain ⟨C0, hC0pos, hN⟩ := exists_mult_sum_bound
  have hC0 : 0 ≤ C0 := hC0pos.le
  set g : ℂ → ℝ := fun ρ =>
    if NontrivialZero ρ then (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2 else 0 with hgdef
  have hgnn : ∀ ρ, 0 ≤ g ρ := by
    intro ρ
    simp only [g]
    split_ifs <;> positivity
  have hshell : ∀ k : ℕ, 1 ≤ k →
      ∑ ρ ∈ zeroSet ((2:ℝ)^(k+1)) \ zeroSet ((2:ℝ)^k), g ρ
        ≤ 2 * C0 * Real.log 2 * ((k:ℝ) + 1) / 2 ^ k := by
    intro k hk
    set B : ℝ := (2:ℝ)^k with hBdef
    have hB2 : 0 < B := by positivity
    have hpoint : ∀ ρ ∈ zeroSet ((2:ℝ)^(k+1)) \ zeroSet ((2:ℝ)^k),
        g ρ ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) / B ^ 2 := by
      intro ρ hρ
      rw [Finset.mem_sdiff] at hρ
      have hnt : NontrivialZero ρ := (mem_zeroSet.mp hρ.1).2
      have hgt : B < ‖ρ‖ := by
        by_contra hle
        push Not at hle
        apply hρ.2
        rw [mem_zeroSet]
        refine ⟨?_, hnt⟩
        simpa [Metric.mem_closedBall, dist_zero_right, hBdef] using hle
      have hpos : 0 < ‖ρ‖ := by linarith
      have hg : g ρ = (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2 := by
        simp [g, hnt]
      rw [hg]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by nlinarith)
    calc ∑ ρ ∈ zeroSet ((2:ℝ)^(k+1)) \ zeroSet ((2:ℝ)^k), g ρ
        ≤ ∑ ρ ∈ zeroSet ((2:ℝ)^(k+1)) \ zeroSet ((2:ℝ)^k),
            (analyticOrderNatAt riemannZeta ρ : ℝ) / B ^ 2 :=
          Finset.sum_le_sum (fun ρ hρ => hpoint ρ hρ)
      _ = (∑ ρ ∈ zeroSet ((2:ℝ)^(k+1)) \ zeroSet ((2:ℝ)^k),
            (analyticOrderNatAt riemannZeta ρ : ℝ)) / B ^ 2 := by
          rw [Finset.sum_div]
      _ ≤ (∑ ρ ∈ zeroSet ((2:ℝ)^(k+1)),
            (analyticOrderNatAt riemannZeta ρ : ℝ)) / B ^ 2 := by
          apply div_le_div_of_nonneg_right ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            (fun ρ _ _ => Nat.cast_nonneg _)
      _ ≤ (C0 * (2:ℝ)^(k+1) * Real.log ((2:ℝ)^(k+1))) / B ^ 2 := by
          apply div_le_div_of_nonneg_right (hN _ (by
            have h1 : (1:ℝ) ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
            have : (2:ℝ) ≤ (2:ℝ)^(k+1) := by rw [pow_succ]; nlinarith
            linarith)) (by positivity)
      _ = 2 * C0 * Real.log 2 * ((k:ℝ) + 1) / 2 ^ k := by
          rw [Real.log_pow]
          rw [hBdef]
          have h2k : (2:ℝ)^k ≠ 0 := by positivity
          have h2k1 : (2:ℝ)^(k+1) = 2 * (2:ℝ)^k := by rw [pow_succ]; ring
          rw [h2k1]
          push_cast
          field_simp [h2k]
  have hpow : ∀ n : ℕ,
      ∑ ρ ∈ zeroSet ((2:ℝ)^(n+1)), g ρ
        ≤ (∑ ρ ∈ zeroSet 2, g ρ)
          + ∑ k ∈ Finset.Icc 1 n, (2 * C0 * Real.log 2 * ((k:ℝ) + 1) / 2 ^ k) := by
    intro n
    induction n with
    | zero =>
      have hI : Finset.Icc 1 0 = (∅ : Finset ℕ) := by ext; simp
      simp
    | succ n ih =>
      have hsub : zeroSet ((2:ℝ)^(n+1)) ⊆ zeroSet ((2:ℝ)^(n+2)) := by
        apply zeroSet_mono
        apply pow_le_pow_right₀ (by norm_num) (by omega)
      have hsplit : ∑ ρ ∈ zeroSet ((2:ℝ)^(n+2)), g ρ
          = ∑ ρ ∈ zeroSet ((2:ℝ)^(n+1)), g ρ
            + ∑ ρ ∈ zeroSet ((2:ℝ)^(n+2)) \ zeroSet ((2:ℝ)^(n+1)), g ρ := by
        rw [← Finset.sum_sdiff hsub]
        ring
      have hpow' : n + 2 = (n + 1) + 1 := by omega
      have hIcc : (∑ k ∈ Finset.Icc 1 (n + 1), (2 * C0 * Real.log 2 * ((k:ℝ) + 1) / 2 ^ k))
          = (∑ k ∈ Finset.Icc 1 n, (2 * C0 * Real.log 2 * ((k:ℝ) + 1) / 2 ^ k))
            + 2 * C0 * Real.log 2 * ((↑(n + 1) : ℝ) + 1) / 2 ^ (n + 1) := by
        rw [Finset.sum_Icc_succ_top (by omega)]
      have hshell' := hshell (n + 1) (by omega)
      rw [← hpow'] at hshell'
      calc ∑ ρ ∈ zeroSet ((2:ℝ)^(n+2)), g ρ
          = ∑ ρ ∈ zeroSet ((2:ℝ)^(n+1)), g ρ
            + ∑ ρ ∈ zeroSet ((2:ℝ)^(n+2)) \ zeroSet ((2:ℝ)^(n+1)), g ρ := hsplit
        _ ≤ ((∑ ρ ∈ zeroSet 2, g ρ)
              + ∑ k ∈ Finset.Icc 1 n, (2 * C0 * Real.log 2 * ((k:ℝ) + 1) / 2 ^ k))
            + 2 * C0 * Real.log 2 * ((↑(n + 1) : ℝ) + 1) / 2 ^ (n + 1) := by
            exact add_le_add ih hshell'
        _ = (∑ ρ ∈ zeroSet 2, g ρ)
              + ∑ k ∈ Finset.Icc 1 (n + 1), (2 * C0 * Real.log 2 * ((k:ℝ) + 1) / 2 ^ k) := by
            rw [hIcc]
            ring
  apply summable_of_sum_le (c := (∑ ρ ∈ zeroSet 2, g ρ) + 2 * C0 * Real.log 2 * 3)
  · intro ρ
    exact hgnn ρ
  · intro u
    let U : Finset ℂ := u.filter (fun ρ => NontrivialZero ρ)
    have hsum_eq : ∑ ρ ∈ u, g ρ = ∑ ρ ∈ U, g ρ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro ρ _
      simp only [g]
      split_ifs <;> simp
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
    obtain ⟨m, hm1, hm2⟩ := exists_dyadic_interval hT
    have hTle : T ≤ (2:ℝ)^(m+2) := le_of_lt hm2
    have hsub2 : zeroSet T ⊆ zeroSet ((2:ℝ)^(m+2)) := zeroSet_mono hTle
    have hsum_le : ∑ ρ ∈ U, g ρ ≤ ∑ ρ ∈ zeroSet ((2:ℝ)^(m+2)), g ρ :=
      Finset.sum_le_sum_of_subset_of_nonneg (hUsub.trans hsub2) (fun ρ _ _ => hgnn ρ)
    have hgeom := WeilHadamard.geom_weight_sum_le (m + 1)
    have hpow' := hpow (m + 1)
    have hsumfact : ∑ k ∈ Finset.Icc 1 (m + 1), (2 * C0 * Real.log 2 * ((k:ℝ) + 1) / 2 ^ k)
        = 2 * C0 * Real.log 2 * (∑ k ∈ Finset.Icc 1 (m + 1), ((k:ℝ) + 1) / 2 ^ k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    have hmul : ∑ k ∈ Finset.Icc 1 (m + 1), (2 * C0 * Real.log 2 * ((k:ℝ) + 1) / 2 ^ k)
        ≤ 2 * C0 * Real.log 2 * 3 := by
      rw [hsumfact]
      apply mul_le_mul_of_nonneg_left hgeom
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity
    linarith

end WeilZeroSum
