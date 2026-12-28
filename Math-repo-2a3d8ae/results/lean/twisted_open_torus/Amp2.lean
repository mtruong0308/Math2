import Amp

set_option maxHeartbeats 800000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

namespace T7
open TwistedTorus TwistedOpen3

lemma tendsto_const_div_atTop_real (c : ℝ) :
    Tendsto (fun T : ℝ => c / T) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

lemma Nshell_tendsto_atTop (S : TwistedOpen3.Setup) :
    Tendsto (fun T : ℝ => S.Nshell T) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  filter_upwards [Filter.eventually_ge_atTop (max (M : ℝ) 0 * S.Delta + 1)] with T hT
  have hTpos : 0 < T := by
    have hM0 : (0 : ℝ) ≤ (max (M : ℝ) 0) := le_max_right _ _
    have := mul_nonneg hM0 S.Delta_pos.le
    linarith
  obtain ⟨hlo, hhi⟩ := S.Nshell_spec hTpos
  have hMle : (M : ℝ) * S.Delta < T := by
    have h1 : (M : ℝ) ≤ max (M : ℝ) 0 := le_max_left _ _
    have h2 : 0 < S.Delta := S.Delta_pos
    nlinarith
  have hlt : (M : ℝ) < ((S.Nshell T : ℕ) : ℝ) + 1 := by
    have := mul_lt_mul_iff_of_pos_right S.Delta_pos |>.mp (lt_trans hMle hhi)
    exact this
  have hMn : M < S.Nshell T + 1 := by exact_mod_cast hlt
  omega

lemma Nshell_div_tendsto (S : TwistedOpen3.Setup) :
    Tendsto (fun T : ℝ => (S.Nshell T : ℝ) / T) atTop (𝓝 S.Delta⁻¹) := by
  have hlow : Tendsto (fun T : ℝ => S.Delta⁻¹ - 1 / T) atTop (𝓝 S.Delta⁻¹) := by
    have := (tendsto_const_nhds (x := S.Delta⁻¹)).sub (tendsto_const_div_atTop_real 1)
    simpa using this
  have hup : Tendsto (fun T : ℝ => S.Delta⁻¹) atTop (𝓝 S.Delta⁻¹) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    obtain ⟨hlo, hhi⟩ := S.Nshell_spec hT
    have hlt1 : T / S.Delta - 1 < (S.Nshell T : ℝ) := by
      have h := (div_lt_iff₀ S.Delta_pos).mpr hhi
      linarith
    have hdiv := div_lt_div_of_pos_right hlt1 hT
    have hleft : (T / S.Delta - 1) / T = S.Delta⁻¹ - 1 / T := by
      field_simp [hT.ne', S.Delta_pos.ne']
    rw [hleft] at hdiv
    exact hdiv.le
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    obtain ⟨hlo, hhi⟩ := S.Nshell_spec hT
    have hN : (S.Nshell T : ℝ) ≤ T / S.Delta := (le_div_iff₀ S.Delta_pos).mpr hlo
    calc (S.Nshell T : ℝ) / T ≤ (T / S.Delta) / T :=
          div_le_div_of_nonneg_right hN hT.le
      _ = S.Delta⁻¹ := by
          field_simp [hT.ne', S.Delta_pos.ne']

lemma tendsto_amplitude_of_CesaroG (S : TwistedOpen3.Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) {C : ℝ}
    (h : Tendsto (CesaroG S ε) atTop (𝓝 C)) :
    Tendsto (fun T : ℝ => S.Phi T ε / T) atTop (𝓝 (C / S.Delta)) := by
  have hNtop := Nshell_tendsto_atTop S
  have hNT := Nshell_div_tendsto S
  have hCG_N : Tendsto (fun T : ℝ => CesaroG S ε (S.Nshell T)) atTop (𝓝 C) :=
    h.comp hNtop
  have hprod : Tendsto (fun T : ℝ =>
      ((S.Nshell T : ℝ) / T) * CesaroG S ε (S.Nshell T))
      atTop (𝓝 (C / S.Delta)) := by
    have hp := hNT.mul hCG_N
    have heq : S.Delta⁻¹ * C = C / S.Delta := by
      rw [div_eq_mul_inv, mul_comm]
    rwa [heq] at hp
  have haxis : Tendsto (fun T : ℝ => TwistedOpen3.Setup.axis ε / T)
      atTop (𝓝 0) := tendsto_const_div_atTop_real _
  let Cerr : ℝ := normInf ε * (2 * TwistedOpen3.Setup.Z6 * S.W)
  have hCerr : 0 ≤ Cerr := by
    apply mul_nonneg (normInf_nonneg hε)
    have hZ : (0:ℝ) < TwistedOpen3.Setup.Z6 := TwistedOpen3.Setup.Z6_pos
    have hW := S.W_pos
    positivity
  let err : ℝ → ℝ := fun T =>
    S.Phi T ε - TwistedOpen3.Setup.axis ε -
      ∑ k ∈ Finset.range (S.Nshell T), S.G ε k
  have herr : Tendsto (fun T : ℝ => err T / T) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun T : ℝ => Cerr / T) ?_
      (tendsto_const_div_atTop_real Cerr)
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    have hb := shell_bound S hε hT
    have hb' : |err T| ≤ Cerr := by simpa only [err, Cerr] using hb
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hT]
    exact div_le_div_of_nonneg_right hb' hT.le
  have hcomb : Tendsto (fun T : ℝ =>
      TwistedOpen3.Setup.axis ε / T +
        ((S.Nshell T : ℝ) / T) * CesaroG S ε (S.Nshell T) + err T / T)
      atTop (𝓝 (C / S.Delta)) := by
    have := (haxis.add hprod).add herr
    simpa using this
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
  have hsum_eq : (∑ k ∈ Finset.range (S.Nshell T), S.G ε k)
      = (S.Nshell T : ℝ) * CesaroG S ε (S.Nshell T) := by
    by_cases hN0 : S.Nshell T = 0
    · rw [hN0]
      simp [CesaroG]
    · have hNr : ((S.Nshell T : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast hN0
      unfold CesaroG
      field_simp [hNr]
  simp only [err]
  rw [hsum_eq]
  field_simp [hT.ne']
  ring

end T7
