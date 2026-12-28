import Amp2
import TwistedDefs

set_option maxHeartbeats 800000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

namespace T7
open TwistedTorus TwistedOpen3

lemma setup_Phi_eq (P : PellData) (T : ℝ) (ε : ℤ × ℤ → ℝ) :
    (setupOfPell P).Phi T ε = TwistedOpen.Phi P.r T ε := by
  unfold TwistedOpen3.Setup.Phi TwistedOpen.Phi
  refine tsum_congr (fun n => ?_)
  have hch : (setupOfPell P).chamber n ↔ TwistedOpen.Chamber P.r n := by
    rw [setup_chamber]; rfl
  have hrap : (setupOfPell P).rap n = TwistedOpen.vartheta P.r n := by
    rw [setup_rap]; rfl
  have hQ : (setupOfPell P).Qr n = TwistedOpen.Q P.r n := by
    rw [setup_Qr]; unfold TwistedOpen.Q; rw [P.r_sq]
  by_cases hn : (setupOfPell P).chamber n ∧ |(setupOfPell P).rap n| < T
  · have hn' : TwistedOpen.Chamber P.r n ∧ |TwistedOpen.vartheta P.r n| < T := by
      exact ⟨hch.mp hn.1, by rw [← hrap]; exact hn.2⟩
    rw [if_pos hn, if_pos hn', hQ]
    have hz : (TwistedOpen.Q P.r n) ^ (-3 : ℤ) =
        (TwistedOpen.Q P.r n)⁻¹ ^ 3 := by
      rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, inv_pow]
    rw [hz]
  · have hn' : ¬(TwistedOpen.Chamber P.r n ∧ |TwistedOpen.vartheta P.r n| < T) := by
      intro h
      exact hn ⟨hch.mpr h.1, by rw [hrap]; exact h.2⟩
    rw [if_neg hn, if_neg hn']

lemma amplitude_iff_CesaroG (S : TwistedOpen3.Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) (L : ℝ) :
    Tendsto (fun T : ℝ => S.Phi T ε / T) atTop (𝓝 L) ↔
      Tendsto (CesaroG S ε) atTop (𝓝 (L * S.Delta)) := by
  constructor
  · exact tendsto_CesaroG_of_amplitude S hε
  · intro hC
    have h := tendsto_amplitude_of_CesaroG S hε hC
    have hΔ : S.Delta ≠ 0 := ne_of_gt S.Delta_pos
    have : L * S.Delta / S.Delta = L := by field_simp
    simpa [this] using h

lemma TwistedOpen_S_iff (P : PellData) (ε : ℤ × ℤ → ℝ) :
    ε ∈ TwistedOpen.S P.r ↔
      ∃ L : ℝ, Tendsto (fun T : ℝ => (setupOfPell P).Phi T ε / T) atTop (𝓝 L) := by
  have hEq : (fun T : ℝ => (setupOfPell P).Phi T ε / T) =
      (fun T : ℝ => TwistedOpen.Phi P.r T ε / T) := by
    funext T; rw [setup_Phi_eq]
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨L, ?_⟩
    rw [hEq]
    simpa only [TwistedOpen.HasAmplitude, TwistedOpen.normStair, TwistedOpen.Phi] using hL
  · rintro ⟨L, hL⟩
    refine ⟨L, ?_⟩
    rw [hEq] at hL
    simpa only [TwistedOpen.HasAmplitude, TwistedOpen.normStair, TwistedOpen.Phi] using hL

end T7
