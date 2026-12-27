import Base
import Shell

set_option maxHeartbeats 800000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

namespace T7
open TwistedTorus TwistedOpen3

noncomputable def CesaroG (S : TwistedOpen3.Setup) (ε : ℤ × ℤ → ℝ) (K : ℕ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, S.G ε k

lemma SigmaEps_eq_CesaroG (S : TwistedOpen3.Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) (K : ℕ) :
    S.SigmaEps ε K = S.Delta⁻¹ * CesaroG S ε K := by
  have hsumG : ∀ k ∈ Finset.range K, Summable (fun d : {d : ℤ × ℤ // S.Reduced d} =>
      S.w d.1 * S.g ε d.1 k) := fun k _ => S.summable_G_term hε k
  have hmid : (∑' d : {d : ℤ × ℤ // S.Reduced d},
        S.w d.1 * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, S.g ε d.1 k))
      = (K : ℝ)⁻¹ * (∑' d : {d : ℤ × ℤ // S.Reduced d},
          ∑ k ∈ Finset.range K, S.w d.1 * S.g ε d.1 k) := by
    have hsum : Summable (fun d : {d : ℤ × ℤ // S.Reduced d} =>
        ∑ k ∈ Finset.range K, S.w d.1 * S.g ε d.1 k) :=
      summable_sum hsumG
    have h1 : (∑' d : {d : ℤ × ℤ // S.Reduced d},
        S.w d.1 * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, S.g ε d.1 k))
        = ∑' d : {d : ℤ × ℤ // S.Reduced d},
          (K : ℝ)⁻¹ * (∑ k ∈ Finset.range K, S.w d.1 * S.g ε d.1 k) := by
      refine tsum_congr (fun d => ?_)
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    rw [h1]
    exact Summable.tsum_mul_left (a := (K : ℝ)⁻¹) hsum
  have hexch : (∑' d : {d : ℤ × ℤ // S.Reduced d},
        ∑ k ∈ Finset.range K, S.w d.1 * S.g ε d.1 k)
      = ∑ k ∈ Finset.range K, S.G ε k := by
    rw [Summable.tsum_finsetSum hsumG]
    rfl
  unfold TwistedOpen3.Setup.SigmaEps CesaroG TwistedOpen3.Setup.c
  rw [hmid, hexch]

lemma bounded_of_torus (θ : Torus) : IsBoundedTwist (varepsilonTorus θ) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact abs_varepsilonTorus_le_one θ n

lemma B_eq_CesaroG (P : PellData) (θ : Torus) (K : ℕ) :
    B P K θ = CesaroG (setupOfPell P) (varepsilonTorus θ) K := by
  let S := setupOfPell P
  have hε := bounded_of_torus θ
  have h1 : Sigma P (varepsilonTorus θ) K = S.SigmaEps (varepsilonTorus θ) K :=
    Sigma_eq_SigmaEps P (varepsilonTorus θ) K
  have h2 : S.SigmaEps (varepsilonTorus θ) K = S.Delta⁻¹ * CesaroG S (varepsilonTorus θ) K :=
    SigmaEps_eq_CesaroG S hε K
  have h3 : Sigma P (varepsilonTorus θ) K = (P.Delta)⁻¹ * B P K θ :=
    Sigma_varepsilonTorus_eq P θ K
  rw [setup_Delta] at h2
  have hΔ : (P.Delta)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (Delta_pos P))
  -- h1 : Sigma = S.SigmaEps, h2, h3
  have : (P.Delta)⁻¹ * B P K θ = (P.Delta)⁻¹ * CesaroG S (varepsilonTorus θ) K := by
    rw [← h3, h1, h2]
  exact mul_left_cancel₀ hΔ this

end T7
