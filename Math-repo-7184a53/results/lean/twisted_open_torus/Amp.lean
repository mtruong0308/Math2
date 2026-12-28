import Next

set_option maxHeartbeats 800000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

namespace T7
open TwistedTorus TwistedOpen3

lemma Nshell_mul_Delta (S : TwistedOpen3.Setup) {K : ℕ} (hK : 1 ≤ K) :
    S.Nshell ((K : ℝ) * S.Delta) = K := by
  have hT : 0 < (K : ℝ) * S.Delta := by
    have hK0 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    exact mul_pos hK0 S.Delta_pos
  obtain ⟨hlo, hhi⟩ := S.Nshell_spec hT
  have h1 : ((S.Nshell ((K : ℝ) * S.Delta) : ℕ) : ℝ) ≤ (K : ℝ) := by
    have h := mul_le_mul_iff_of_pos_right S.Delta_pos |>.mp hlo
    exact h
  have h2 : (K : ℝ) ≤ ((S.Nshell ((K : ℝ) * S.Delta) : ℕ) : ℝ) := by
    have h := mul_lt_mul_iff_of_pos_right S.Delta_pos |>.mp hhi
    have h2n : K < S.Nshell ((K : ℝ) * S.Delta) + 1 := by exact_mod_cast h
    have : K ≤ S.Nshell ((K : ℝ) * S.Delta) := by omega
    exact_mod_cast this
  exact_mod_cast le_antisymm h1 h2

lemma tendsto_mul_Delta_atTop (S : TwistedOpen3.Setup) :
    Tendsto (fun K : ℕ => (K : ℝ) * S.Delta) atTop atTop :=
  Filter.Tendsto.atTop_mul_const S.Delta_pos
    (tendsto_natCast_atTop_atTop (R := ℝ))

lemma tendsto_CesaroG_of_amplitude (S : TwistedOpen3.Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) {L : ℝ}
    (h : Tendsto (fun T : ℝ => S.Phi T ε / T) atTop (𝓝 L)) :
    Tendsto (CesaroG S ε) atTop (𝓝 (L * S.Delta)) := by
  have hphiK : Tendsto (fun K : ℕ => S.Phi ((K : ℝ) * S.Delta) ε / (K : ℝ))
      atTop (𝓝 (L * S.Delta)) := by
    have hm := (h.comp (tendsto_mul_Delta_atTop S)).mul_const S.Delta
    refine hm.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with K hK
    have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
    simp only [Function.comp_apply]
    field_simp [hK0, S.Delta_pos.ne']
  let err : ℕ → ℝ := fun K =>
    S.Phi ((K : ℝ) * S.Delta) ε - TwistedOpen3.Setup.axis ε -
      ∑ k ∈ Finset.range K, S.G ε k
  let C : ℝ := normInf ε * (2 * TwistedOpen3.Setup.Z6 * S.W)
  have hC : 0 ≤ C := by
    apply mul_nonneg (normInf_nonneg hε)
    have hZ : (0:ℝ) < TwistedOpen3.Setup.Z6 := TwistedOpen3.Setup.Z6_pos
    have hW := S.W_pos
    positivity
  have herr : Tendsto (fun K : ℕ => err K / (K : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun K : ℕ => C / (K : ℝ)) ?_
      (tendsto_const_div_atTop_nhds_zero_nat C)
    filter_upwards [Filter.eventually_ge_atTop 1] with K hK
    have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hT : 0 < (K : ℝ) * S.Delta := mul_pos hKposR S.Delta_pos
    have hb := shell_bound S hε hT
    rw [Nshell_mul_Delta S hK] at hb
    have hb' : |err K| ≤ C := by simpa only [err, C] using hb
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hKposR]
    exact div_le_div_of_nonneg_right hb' hKposR.le
  have haxis : Tendsto (fun K : ℕ => TwistedOpen3.Setup.axis ε / (K : ℝ))
      atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hcomb : Tendsto (fun K : ℕ =>
      S.Phi ((K : ℝ) * S.Delta) ε / (K : ℝ) -
        TwistedOpen3.Setup.axis ε / (K : ℝ) - err K / (K : ℝ))
      atTop (𝓝 (L * S.Delta)) := by
    have := (hphiK.sub haxis).sub herr
    simpa using this
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with K hK
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  unfold CesaroG
  simp only [err]
  field_simp [hK0]
  ring

end T7
