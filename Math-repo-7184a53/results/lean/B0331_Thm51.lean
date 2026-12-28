/-
  ==============================================================================
  B03-31, Theorem 5.1 (fractional Lambert expansion): formalizable part
  ==============================================================================

  Paper (results/funnel_tier1/NEW_THEOREMS.tex, B03-31 section), Theorem 5.1:
  with Q = e^{-π/t} ∈ (0,1) and Θ the Jacobi theta series,
      ϑ(x,t) = t^{-1/2} Θ(x,Q),
      log Θ(x,Q) = log(Q²;Q²)_∞ + 2 Σ_{k≥1} (-1)^{k-1}/k · Q^k/(1-Q^{2k}) · cos(2πkx),
      L_s log ϑ(x,t) = 2(2π)^s Σ_{k≥1} (-1)^{k-1} k^{s-1} Q^k/(1-Q^{2k}) cos(2πkx),
  at x = 0 a fractional Lambert series with divisor-sum coefficients, and at s = 1
      L_1 log ϑ(0,t) = 4π Σ_{j≥0} Q^{2j+1}/(1+Q^{2j+1}),
  equivalently
      Σ_{k≥1} (-1)^{k-1} Q^k/(1-Q^{2k}) = Σ_{j≥0} Q^{2j+1}/(1+Q^{2j+1}).       (★)

  FORMALIZED HERE: the resummation identity (★) (the `s = 1` clause of Theorem 5.1),
  for every Q : ℂ with ‖Q‖ < 1.  This is a pure rearrangement of absolutely
  convergent geometric series (four-line proof in the paper: expand
  1/(1+Q^{2j+1}) = Σ_{k≥1} (-1)^{k-1} Q^{(2j+1)k} and interchange the two sums).

  NOT formalized: the Jacobi triple product, the Poisson summation
  ϑ(x,t) = t^{-1/2}Θ(x,Q), the fractional multiplier L_s and the theta function
  identities; also the divisor-sum coefficient form and the s = 2 local expression.
  (Mathlib has no Jacobi triple product and no theory of ϑ.)
  ==============================================================================
-/

import Mathlib

set_option maxHeartbeats 800000

noncomputable section

namespace B0331

open scoped BigOperators

/-- Expand `Q^m/(1 - Q^(2m))` as the geometric series `Σ_j Q^{m(2j+1)}` (`m ≥ 1`). -/
lemma tsum_pow_mul_odd (Q : ℂ) (hQ : ‖Q‖ < 1) {m : ℕ} (hm : 1 ≤ m) :
    ∑' j : ℕ, Q ^ (m * (2 * j + 1)) = Q ^ m / (1 - Q ^ (2 * m)) := by
  have hnorm : ‖Q ^ (2 * m)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg Q) hQ (by omega)
  have hterm : ∀ j : ℕ, Q ^ (m * (2 * j + 1)) = Q ^ m * (Q ^ (2 * m)) ^ j := by
    intro j
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm, div_eq_mul_inv]

/-- Expand `a/(1 + a)` as `Σ_k (-1)^k a^{k+1}` for `‖a‖ < 1`. -/
lemma tsum_alternating_geom (a : ℂ) (ha : ‖a‖ < 1) :
    ∑' k : ℕ, (-1 : ℂ) ^ k * a ^ (k + 1) = a / (1 + a) := by
  have hterm : ∀ k : ℕ, (-1 : ℂ) ^ k * a ^ (k + 1) = a * (-a) ^ k := by
    intro k
    rw [neg_pow, pow_succ]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by rwa [norm_neg]), div_eq_mul_inv]
  congr 2
  ring

/-- The double-summed kernel `F_Q(k,j) = (-1)^k Q^{(k+1)(2j+1)}`. -/
def lambertKernel (Q : ℂ) (k j : ℕ) : ℂ := (-1 : ℂ) ^ k * Q ^ ((k + 1) * (2 * j + 1))

lemma summable_lambertKernel (Q : ℂ) (hQ : ‖Q‖ < 1) :
    Summable (Function.uncurry (lambertKernel Q)) := by
  apply Summable.of_norm
  have hr0 : 0 ≤ ‖Q‖ := norm_nonneg Q
  have hgeo1 : Summable (fun k : ℕ => ‖Q‖ ^ (k + 1)) := by
    have h := (summable_geometric_of_lt_one hr0 hQ).mul_left ‖Q‖
    simpa [pow_succ, mul_comm] using h
  have hgeo2 : Summable (fun j : ℕ => ‖Q‖ ^ j) := summable_geometric_of_lt_one hr0 hQ
  have hmaj : Summable (fun p : ℕ × ℕ => ‖Q‖ ^ (p.1 + 1) * ‖Q‖ ^ p.2) :=
    Summable.mul_of_nonneg hgeo1 hgeo2 (fun k => pow_nonneg hr0 _)
      (fun j => pow_nonneg hr0 _)
  refine Summable.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => ?_) hmaj
  obtain ⟨k, j⟩ := p
  simp only [Function.uncurry_apply_pair, lambertKernel, norm_mul, norm_pow]
  rw [norm_neg, norm_one, one_pow, one_mul]
  have hle : k + 1 + j ≤ (k + 1) * (2 * j + 1) := by nlinarith
  calc ‖Q‖ ^ ((k + 1) * (2 * j + 1))
      ≤ ‖Q‖ ^ (k + 1 + j) := pow_le_pow_of_le_one hr0 (le_of_lt hQ) hle
    _ = ‖Q‖ ^ (k + 1) * ‖Q‖ ^ j := pow_add _ _ _

/-- Theorem 5.1, `s = 1` clause: for `Q : ℂ` with `‖Q‖ < 1`,
    `Σ_{m≥1} (-1)^{m-1} Q^m/(1-Q^{2m}) = Σ_{j≥0} Q^{2j+1}/(1+Q^{2j+1})`. -/
theorem lambert_resummation (Q : ℂ) (hQ : ‖Q‖ < 1) :
    (∑' k : ℕ, (-1 : ℂ) ^ k * Q ^ (k + 1) / (1 - Q ^ (2 * (k + 1))))
      = ∑' j : ℕ, Q ^ (2 * j + 1) / (1 + Q ^ (2 * j + 1)) := by
  have hA : (∑' k : ℕ, (-1 : ℂ) ^ k * Q ^ (k + 1) / (1 - Q ^ (2 * (k + 1))))
      = ∑' k : ℕ, ∑' j : ℕ, lambertKernel Q k j := by
    apply tsum_congr
    intro k
    have hm : 1 ≤ k + 1 := by omega
    rw [mul_div_assoc, ← tsum_pow_mul_odd Q hQ hm]
    simp only [lambertKernel]
    rw [tsum_mul_left]
  have hB : (∑' j : ℕ, Q ^ (2 * j + 1) / (1 + Q ^ (2 * j + 1)))
      = ∑' j : ℕ, ∑' k : ℕ, lambertKernel Q k j := by
    apply tsum_congr
    intro j
    have ha : ‖Q ^ (2 * j + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg Q) hQ (by omega)
    rw [← tsum_alternating_geom (Q ^ (2 * j + 1)) ha]
    apply tsum_congr
    intro k
    simp only [lambertKernel]
    rw [← pow_mul]
    congr 2
    ring
  have hsumm : Summable (Function.uncurry (lambertKernel Q)) := summable_lambertKernel Q hQ
  rw [hA, hB]
  exact (Summable.tsum_comm hsumm).symm

#print axioms B0331.tsum_pow_mul_odd
#print axioms B0331.tsum_alternating_geom
#print axioms B0331.summable_lambertKernel
#print axioms B0331.lambert_resummation

end B0331
