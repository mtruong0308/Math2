import Main
import HorizontalEdge

/-!
# The missing arithmetic input, named exactly

Titchmarsh's classical partial-fraction expansion of `ζ'/ζ` (Theory of the Riemann
Zeta-Function, Theorem 3.11) is the arithmetic input that Mathlib does not have
(Hadamard factorization of the completed zeta function).  This file states it as a
precise `Prop`, `WeilSharp.PartialFractionBound`, and proves that it implies the
good-height growth bound `WeilSharp.GoodHeightGrowthBound` (using the unconditional
multiplicity-weighted Riemann–von Mangoldt zero count of the repo), and hence the
contour shift and Weil's explicit formula.
-/

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilSharp

open WeilEF WeilContour WeilCritLineRe

/-- Titchmarsh's partial-fraction expansion of `ζ'/ζ` on the critical strip, with
multiplicity-weighted zeros in the unit window around the height `T`:
`ζ'/ζ(s) = Σ_{|Im ρ - T| ≤ 1} m_ρ/(s - ρ) + O((log T)^B)`. -/
def PartialFractionBound : Prop :=
  ∀ c : ℝ, 1 < c → ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ c →
      ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I) -
        ∑ ρ ∈ (WeilEF.zeroSet (T + 2)).filter (fun ρ => |ρ.im - T| ≤ 1),
          zeroMult ρ / (((σ : ℂ) + (T : ℂ) * Complex.I) - ρ)‖
        ≤ C * (Real.log (T + 2)) ^ B

/-- Auxiliary: `|T - |x|| ≤ |T - x|` for `T ≥ 0`. -/
lemma abs_sub_abs_le_abs_sub_of_nonneg {T x : ℝ} (hT : 0 ≤ T) :
    |T - (|x|)| ≤ |T - x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · have hx' : |x| = -x := abs_of_nonpos (by linarith)
    rw [hx']
    have h1 : |T - x| = T - x := abs_of_nonneg (by linarith)
    rw [h1]
    rw [show T - -x = T + x by ring]
    have h2 : |T + x| ≤ T + |x| := by
      simpa [abs_of_nonneg hT] using abs_add_le T x
    rw [hx'] at h2
    linarith

/-- **The bridge**: Titchmarsh's partial-fraction expansion implies the good-height
polynomial growth bound for `ζ'/ζ`. -/
theorem goodHeightGrowthBound_of_partialFractionBound
    (hPF : PartialFractionBound) : WeilSharp.GoodHeightGrowthBound := by
  intro c hc
  obtain ⟨B, hB, C, hC, hbound⟩ := hPF c hc
  obtain ⟨Cm, hCmpos, hCm⟩ := WeilCritLineRe.multZeroCountingBound_unconditional
  have hCmn : 0 ≤ Cm := hCmpos.le
  refine ⟨4 * Cm + C * 2 ^ B + 1, by positivity, B + 4, fun T hT hgood σ hσ1 hσ2 => ?_⟩
  have hT2 : 2 ≤ T := hT
  have hTpos : 0 < T := by linarith
  set s : ℂ := (σ : ℂ) + (T : ℂ) * Complex.I with hs
  set S := (WeilEF.zeroSet (T + 2)).filter (fun ρ => |ρ.im - T| ≤ 1) with hS
  -- bound on the multiplicity count in the unit window
  have hSsub : S ⊆ WeilEF.zeroSet (T + 2) := Finset.filter_subset _ _
  have hcard : ((∑ ρ ∈ S, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ)
      ≤ 4 * Cm * T ^ 2 := by
    have h1 : ((∑ ρ ∈ S, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ)
        ≤ ((∑ ρ ∈ WeilEF.zeroSet (T + 2), analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) := by
      exact_mod_cast Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun _ _ _ => Nat.zero_le _)
    have h2 := hCm (T + 2) (by linarith)
    have hlog : Real.log (T + 2) ≤ 2 * Real.log T := by
      have h1 : T + 2 ≤ 2 * T := by linarith
      have h2 : Real.log (T + 2) ≤ Real.log (2 * T) :=
        Real.log_le_log (by linarith) h1
      have h3 : Real.log (2 * T) = Real.log 2 + Real.log T :=
        Real.log_mul (by norm_num) (by positivity)
      have h4 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT2
      linarith
    have h3 : Cm * (T + 2) * Real.log (T + 2) ≤ Cm * (2 * T) * (2 * Real.log T) := by
      have hT2le : T + 2 ≤ 2 * T := by linarith
      have hlognn : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
      have hprod : (T + 2) * Real.log (T + 2) ≤ (2 * T) * (2 * Real.log T) := by
        apply mul_le_mul hT2le hlog (by linarith) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hprod hCmn]
    have h4 : Cm * (2 * T) * (2 * Real.log T) ≤ Cm * (2 * T) * (2 * T) := by
      apply mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hlogT : Real.log T ≤ T := Real.log_le_self (by linarith)
      nlinarith
    have h5 : Cm * (2 * T) * (2 * T) = 4 * Cm * T ^ 2 := by ring
    linarith
  -- bound on the sum term
  have hsum_bound : ‖∑ ρ ∈ S, zeroMult ρ / (s - ρ)‖ ≤ 4 * Cm * T ^ 4 := by
    have hterm : ∀ ρ ∈ S, ‖zeroMult ρ / (s - ρ)‖ ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) * T ^ 2 := by
      intro ρ hρ
      have hρS := (Finset.mem_filter.mp hρ)
      have hρzero := (WeilEF.mem_zeroSet.mp hρS.1).2
      have hρim : |ρ.im - T| ≤ 1 := hρS.2
      have hgoodρ := hgood ρ hρzero
      have hsep : 1 / T ^ 2 ≤ |T - (|ρ.im|)| := hgoodρ
      have hins : |T - (|ρ.im|)| ≤ |T - ρ.im| := abs_sub_abs_le_abs_sub_of_nonneg hTpos.le
      have hden : 1 / T ^ 2 ≤ ‖s - ρ‖ := by
        have him : |(s - ρ).im| ≤ ‖s - ρ‖ := Complex.abs_im_le_norm (s - ρ)
        have hsim' : (s - ρ).im = T - ρ.im := by simp [hs]
        rw [hsim'] at him
        calc 1 / T ^ 2 ≤ |T - (|ρ.im|)| := hsep
          _ ≤ |T - ρ.im| := hins
          _ ≤ ‖s - ρ‖ := him
      have hne : s - ρ ≠ 0 := by
        intro hzero
        rw [hzero, norm_zero] at hden
        have : (0 : ℝ) < 1 / T ^ 2 := by positivity
        linarith
      have hnorm_zm : ‖zeroMult ρ‖ = (analyticOrderNatAt riemannZeta ρ : ℝ) := by
        simp [zeroMult]
      calc ‖zeroMult ρ / (s - ρ)‖
          = ‖zeroMult ρ‖ / ‖s - ρ‖ := by rw [norm_div]
        _ ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 / T ^ 2) := by
            rw [hnorm_zm]
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden
        _ = (analyticOrderNatAt riemannZeta ρ : ℝ) * T ^ 2 := by
            field_simp
    have h1 : ‖∑ ρ ∈ S, zeroMult ρ / (s - ρ)‖
        ≤ ∑ ρ ∈ S, ‖zeroMult ρ / (s - ρ)‖ := norm_sum_le _ _
    have h2 : ∑ ρ ∈ S, ‖zeroMult ρ / (s - ρ)‖
        ≤ ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) * T ^ 2 :=
      Finset.sum_le_sum hterm
    have h3 : ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) * T ^ 2
        = ((∑ ρ ∈ S, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) * T ^ 2 := by
      rw [← Finset.sum_mul]
      congr 1
      push_cast
      rfl
    have h4 : ((∑ ρ ∈ S, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) * T ^ 2
        ≤ (4 * Cm * T ^ 2) * T ^ 2 :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    have h5 : (4 * Cm * T ^ 2) * T ^ 2 = 4 * Cm * T ^ 4 := by ring
    linarith
  -- error term
  have herr_bound : ‖logDeriv riemannZeta s -
      ∑ ρ ∈ S, zeroMult ρ / (s - ρ)‖ ≤ C * (Real.log (T + 2)) ^ B := by
    have := hbound T hT2 σ hσ1 hσ2
    simpa [hs, hS] using this
  -- combine
  have herr_poly : C * (Real.log (T + 2)) ^ B ≤ C * 2 ^ B * T ^ (B + 4) := by
    have hlogpos : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
    have hlogle : Real.log (T + 2) ≤ 2 * T := by
      have h1 : Real.log (T + 2) ≤ T + 2 := Real.log_le_self (by linarith)
      linarith
    have hpow : (Real.log (T + 2)) ^ B ≤ (2 * T) ^ B :=
      Real.rpow_le_rpow hlogpos hlogle hB
    have h2 : (2 * T) ^ B = 2 ^ B * T ^ B := by
      rw [Real.mul_rpow (by norm_num) hTpos.le]
    have h3 : T ^ B ≤ T ^ (B + 4) := by
      apply Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ T)
      linarith
    have h4 : 2 ^ B * T ^ B ≤ 2 ^ B * T ^ (B + 4) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    calc C * (Real.log (T + 2)) ^ B ≤ C * (2 * T) ^ B :=
          mul_le_mul_of_nonneg_left hpow hC
      _ = C * (2 ^ B * T ^ B) := by rw [h2]
      _ ≤ C * (2 ^ B * T ^ (B + 4)) := by
          exact mul_le_mul_of_nonneg_left h4 hC
      _ = C * 2 ^ B * T ^ (B + 4) := by ring
  have hsum_poly : 4 * Cm * T ^ 4 ≤ 4 * Cm * T ^ (B + 4) := by
    have hT1 : (1 : ℝ) ≤ T := by linarith
    have h45 : T ^ (4 : ℝ) ≤ T ^ (B + 4) :=
      Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
    have h45' : T ^ 4 ≤ T ^ (B + 4) := by
      simpa [Real.rpow_natCast] using h45
    exact mul_le_mul_of_nonneg_left h45' (by positivity)
  have hfinal : ‖logDeriv riemannZeta s‖ ≤ (4 * Cm + C * 2 ^ B) * T ^ (B + 4) := by
    have hsplit : logDeriv riemannZeta s =
        (logDeriv riemannZeta s - ∑ ρ ∈ S, zeroMult ρ / (s - ρ)) +
          ∑ ρ ∈ S, zeroMult ρ / (s - ρ) := by ring
    have h1 := norm_add_le (logDeriv riemannZeta s - ∑ ρ ∈ S, zeroMult ρ / (s - ρ))
      (∑ ρ ∈ S, zeroMult ρ / (s - ρ))
    rw [← hsplit] at h1
    have h2 : C * (Real.log (T + 2)) ^ B + 4 * Cm * T ^ 4 ≤
        C * 2 ^ B * T ^ (B + 4) + 4 * Cm * T ^ (B + 4) := by linarith
    have h3 : C * 2 ^ B * T ^ (B + 4) + 4 * Cm * T ^ (B + 4)
        = (4 * Cm + C * 2 ^ B) * T ^ (B + 4) := by ring
    linarith
  have hmain : ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖
      ≤ (4 * Cm + C * 2 ^ B + 1) * T ^ (B + 4) := by
    have hTnn : 0 ≤ T ^ (B + 4) := Real.rpow_nonneg hTpos.le _
    have hle : (4 * Cm + C * 2 ^ B) * T ^ (B + 4)
        ≤ (4 * Cm + C * 2 ^ B + 1) * T ^ (B + 4) := by
      apply mul_le_mul_of_nonneg_right (by linarith) hTnn
    have hs' : (σ : ℂ) + (T : ℂ) * Complex.I = s := rfl
    rw [hs']
    linarith
  refine ⟨hmain, ?_⟩
  rw [← WeilFourier.norm_logDeriv_riemannZeta_conj_arg σ T]
  exact hmain

/-- **Final conditional chain**: Titchmarsh's partial-fraction expansion implies
Titchmarsh's good-height bound, which implies the multiplicity-corrected contour shift
and (with simplicity) Weil's explicit formula. -/
theorem contourShiftMult_of_partialFractionBound (hPF : PartialFractionBound) :
    WeilCritLineRe.ContourShiftMult :=
  WeilSharp.contourShiftMult_of_goodHeight (goodHeightGrowthBound_of_partialFractionBound hPF)

theorem explicitFormula31Mult_of_partialFractionBound (hPF : PartialFractionBound) :
    WeilCritLineRe.ExplicitFormula31Mult :=
  WeilSharp.explicitFormula31Mult_of_goodHeight (goodHeightGrowthBound_of_partialFractionBound hPF)

theorem explicitFormula31_of_partialFractionBound_simple (hPF : PartialFractionBound)
    (hS : WeilCritLineRe.SimpleNontrivialZeros) : WeilEF.ExplicitFormula31 :=
  WeilSharp.explicitFormula31_of_goodHeight_and_simple
    (goodHeightGrowthBound_of_partialFractionBound hPF) hS

end WeilSharp
