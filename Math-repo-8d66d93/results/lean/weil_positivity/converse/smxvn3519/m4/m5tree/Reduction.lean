import Mathlib
import GoodHeightSeq
import MainTheorem
import AutomaticLimit
import HorizontalEdge

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

open WeilEF WeilContour WeilCritLineRe

namespace GoodHeight

set_option maxHeartbeats 1000000

/-- Along a sequence of heights `T n → ∞` where `‖ζ'/ζ‖ ≤ C (T n)^A` on the strip
`1/2 ≤ Re ≤ c`, the upper horizontal integral vanishes. -/
lemma tendsto_horizontal_plus_seq {g : ℝ → ℝ} (hg : EvenRealTest g)
    {c C A : ℝ} (hc : 1 < c) (hC : 0 ≤ C)
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) (hT16 : ∀ n : ℕ, 16 ≤ T n)
    (hlog : ∀ n : ℕ, ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ c →
      ‖logDeriv riemannZeta ((σ : ℂ) + (T n : ℂ) * Complex.I)‖ ≤ C * (T n) ^ A) :
    Tendsto (fun n : ℕ =>
      ∫ x in (1 / 2 : ℝ)..c,
        (-logDeriv riemannZeta ((x : ℂ) + (T n : ℂ) * Complex.I)) *
          Phi g ((x : ℂ) + (T n : ℂ) * Complex.I)) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_nat_gt A
  obtain ⟨Cg, hCgnn, hCg⟩ := WeilFourier.exists_Phi_decay_strip_pow hg (1 / 2) c (N + 1)
  let M : ℝ := C * Cg * (c - 1 / 2)
  have hMnn : 0 ≤ M := by
    have : 0 ≤ c - 1 / 2 := by linarith
    dsimp [M]; positivity
  have hcast : A < ((N + 1 : ℕ) : ℝ) := by
    have h1 : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    linarith
  have hpowlim : Tendsto (fun n : ℕ => M * (T n) ^ (A - ((N + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hexp : 0 < ((N + 1 : ℕ) : ℝ) - A := by linarith
    have hbase : Tendsto (fun x : ℝ => x ^ (-(((N + 1 : ℕ) : ℝ) - A))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hexp
    have hbase' : Tendsto (fun x : ℝ => x ^ (A - ((N + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have heq : (fun x : ℝ => x ^ (A - ((N + 1 : ℕ) : ℝ))) =
          fun x : ℝ => x ^ (-(((N + 1 : ℕ) : ℝ) - A)) := by
        funext x; congr 1; ring
      rw [heq]; exact hbase
    have hcomp : Tendsto (fun n : ℕ => (T n) ^ (A - ((N + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
      hbase'.comp hT
    have h := hcomp.const_mul M
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have hbound : ∀ n : ℕ,
      ‖∫ x in (1 / 2 : ℝ)..c,
        (-logDeriv riemannZeta ((x : ℂ) + (T n : ℂ) * Complex.I)) *
          Phi g ((x : ℂ) + (T n : ℂ) * Complex.I)‖ ≤
      M * (T n) ^ (A - ((N + 1 : ℕ) : ℝ)) := by
    intro n
    have hTn_pos : 0 < T n := by linarith [hT16 n]
    have hpoint : ∀ x ∈ Set.uIoc (1 / 2 : ℝ) c,
        ‖(-logDeriv riemannZeta ((x : ℂ) + (T n : ℂ) * Complex.I)) *
          Phi g ((x : ℂ) + (T n : ℂ) * Complex.I)‖ ≤
        C * (T n) ^ A * (Cg / (1 + T n) ^ (N + 1)) := by
      intro x hx
      rw [Set.uIoc_of_le (by linarith : (1 / 2 : ℝ) ≤ c)] at hx
      have hσ1 : 1 / 2 ≤ x := le_of_lt hx.1
      have hσ2 : x ≤ c := hx.2
      rw [norm_mul, norm_neg]
      have h1 := hlog n x hσ1 hσ2
      have hre : ((x : ℂ) + (T n : ℂ) * Complex.I).re = x := by simp
      have h2 := hCg ((x : ℂ) + (T n : ℂ) * Complex.I)
        (by rw [hre]; exact hσ1) (by rw [hre]; exact hσ2)
      have him : ((x : ℂ) + (T n : ℂ) * Complex.I).im = T n := by simp
      rw [him] at h2
      have hTabs : |T n| = T n := abs_of_pos hTn_pos
      rw [hTabs] at h2
      exact mul_le_mul h1 h2 (norm_nonneg _)
        (mul_nonneg hC (Real.rpow_nonneg (le_of_lt hTn_pos) _))
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (1 / 2 : ℝ)) (b := c) (C := C * (T n) ^ A * (Cg / (1 + T n) ^ (N + 1))) hpoint
    have habs : |c - 1 / 2| = c - 1 / 2 := abs_of_pos (by linarith)
    calc ‖∫ x in (1 / 2 : ℝ)..c,
          (-logDeriv riemannZeta ((x : ℂ) + (T n : ℂ) * Complex.I)) *
            Phi g ((x : ℂ) + (T n : ℂ) * Complex.I)‖
        ≤ C * (T n) ^ A * (Cg / (1 + T n) ^ (N + 1)) * |c - 1 / 2| := hint
      _ ≤ M * (T n) ^ (A - ((N + 1 : ℕ) : ℝ)) := by
          rw [habs]
          have h1 : C * (T n) ^ A * (Cg / (1 + T n) ^ (N + 1)) * (c - 1 / 2) =
              M * ((T n) ^ A / (1 + T n) ^ (N + 1)) := by
            dsimp [M]; field_simp
          rw [h1]
          have hden : (T n) ^ (N + 1) ≤ (1 + T n) ^ (N + 1) := by
            apply pow_le_pow_left₀ (le_of_lt hTn_pos) (by linarith)
          have hfrac : (T n) ^ A / (1 + T n) ^ (N + 1) ≤
              (T n) ^ A / (T n) ^ (N + 1) := by
            apply div_le_div_of_nonneg_left
              (Real.rpow_nonneg (le_of_lt hTn_pos) A)
              (pow_pos hTn_pos (N + 1)) hden
          have heq : (T n) ^ A / (T n) ^ (N + 1) =
              (T n) ^ (A - ((N + 1 : ℕ) : ℝ)) := by
            rw [Real.rpow_sub hTn_pos A ((N + 1 : ℕ) : ℝ), Real.rpow_natCast]
          rw [heq] at hfrac
          exact mul_le_mul_of_nonneg_left hfrac hMnn
  exact squeeze_zero_norm' (a := fun n : ℕ => M * (T n) ^ (A - ((N + 1 : ℕ) : ℝ)))
    (Eventually.of_forall hbound) hpowlim


/-- **The good-height sequence closes the contour shift**: the polynomial bound for `ζ'/ζ`
at the good heights produced by `exists_good_height_seq` implies `ContourShiftMult`. -/
theorem contourShiftMult_of_good_heights : WeilCritLineRe.ContourShiftMult := by
  obtain ⟨γ, hγ0, hγle, T, hT_tend, hT16, hgood⟩ := exists_good_height_seq
  intro g hg c hc
  let E : ℝ → ℂ := fun t =>
      lineIntegralTrunc g c t
        - (Phi g 1 - ∑ ρ ∈ stripSet t,
            WeilCritLineRe.zeroMult ρ * zeroWeight ρ * Phi g ρ)
        - (critLineRePartial g t : ℂ)
  obtain ⟨L, hL⟩ := WeilCritLineRe.exists_tendsto_contourErrorMult hg c hc
  obtain ⟨C, hCpos, A, hAnn, hlog⟩ := logDeriv_bound_of_good hγ0 hγle c hc
  have hplus : Tendsto (fun n : ℕ =>
      ∫ x in (1 / 2 : ℝ)..c,
        (-logDeriv riemannZeta ((x : ℂ) + (T n : ℂ) * Complex.I)) *
          Phi g ((x : ℂ) + (T n : ℂ) * Complex.I)) atTop (𝓝 0) := by
    apply tendsto_horizontal_plus_seq hg hc hCpos.le hT_tend hT16
    intro n σ hσ0 hσc
    exact hlog (T n) (hT16 n) (hgood n) σ hσ0 hσc
  have hminus : Tendsto (fun n : ℕ =>
      ∫ x in (1 / 2 : ℝ)..c,
        (-logDeriv riemannZeta ((x : ℂ) + ((-T n : ℝ) : ℂ) * Complex.I)) *
          Phi g ((x : ℂ) + ((-T n : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
    have hconj : Tendsto (fun n : ℕ =>
        starRingEnd ℂ (∫ x in (1 / 2 : ℝ)..c,
          (-logDeriv riemannZeta ((x : ℂ) + (T n : ℂ) * Complex.I)) *
            Phi g ((x : ℂ) + (T n : ℂ) * Complex.I))) atTop (𝓝 0) := by
      have h := (Complex.continuous_conj.tendsto (0 : ℂ)).comp hplus
      simpa only [Function.comp_def, map_zero] using h
    refine hconj.congr ?_
    intro n
    exact (WeilFourier.horizontal_minus_eq_conj_plus g
      (by linarith : (1 / 2 : ℝ) ≤ c)).symm
  have hEseq : Tendsto (fun n : ℕ => E (T n)) atTop (𝓝 0) := by
    have hEq : ∀ n : ℕ, E (T n) =
        -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          ((∫ x in (1 / 2 : ℝ)..c,
              (-logDeriv riemannZeta ((x : ℂ) + ((-T n : ℝ) : ℂ) * Complex.I)) *
                Phi g ((x : ℂ) + ((-T n : ℝ) : ℂ) * Complex.I)) -
            (∫ x in (1 / 2 : ℝ)..c,
              (-logDeriv riemannZeta ((x : ℂ) + (T n : ℂ) * Complex.I)) *
                Phi g ((x : ℂ) + (T n : ℂ) * Complex.I))) := by
      intro n
      have hTpos : 0 < T n := by linarith [hT16 n]
      have hgheight : ∀ ρ : ℂ, WeilEF.NontrivialZero ρ → |ρ.im| ≠ T n := by
        intro ρ hρ him
        have hdist := hgood n ρ hρ
        have hηpos : 0 < γ / Real.log (T n + 2) := by
          apply div_pos hγ0
          apply Real.log_pos
          linarith [hT16 n]
        have hzero : abs (T n - abs ρ.im) = 0 := by
          rw [him, sub_self, abs_zero]
        linarith
      have h := WeilCSM.contour_identity_half (g := g) hg hc hTpos hgheight
      simpa [E, WeilCSM.Flit] using h
    have hlim : Tendsto (fun n : ℕ =>
        -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          ((∫ x in (1 / 2 : ℝ)..c,
              (-logDeriv riemannZeta ((x : ℂ) + ((-T n : ℝ) : ℂ) * Complex.I)) *
                Phi g ((x : ℂ) + ((-T n : ℝ) : ℂ) * Complex.I)) -
            (∫ x in (1 / 2 : ℝ)..c,
              (-logDeriv riemannZeta ((x : ℂ) + (T n : ℂ) * Complex.I)) *
                Phi g ((x : ℂ) + (T n : ℂ) * Complex.I)))) atTop (𝓝 0) := by
      have h := (hminus.sub hplus).const_mul (-(1 / (2 * (Real.pi : ℂ) * Complex.I)))
      simpa [mul_zero] using h
    exact hlim.congr (fun n => (hEq n).symm)
  have hLseq : Tendsto (fun n : ℕ => E (T n)) atTop (𝓝 L) := by
    simpa [E, Function.comp_def] using hL.comp hT_tend
  have hL0 : L = 0 := tendsto_nhds_unique hLseq hEseq
  simpa [E, hL0] using hL


/-- **Unconditional multiplicity-weighted explicit formula**: the good-height bound closes
`ContourShiftMult`, hence `ExplicitFormula31Mult`. -/
theorem explicitFormula31Mult_unconditional : WeilCritLineRe.ExplicitFormula31Mult :=
  WeilCritLineRe.contourShiftMult_iff_explicitFormula31Mult.mp contourShiftMult_of_good_heights

/-- Symmetrised unconditional multiplicity-weighted explicit formula. -/
theorem explicitFormulaMult_unconditional : WeilCritLineRe.ExplicitFormulaMult :=
  WeilCritLineRe.explicitFormula31Mult_iff.mp explicitFormula31Mult_unconditional

/-- The distinct-zero explicit formula `ExplicitFormula31`, conditional only on simplicity of
the nontrivial zeros (no analytic growth hypothesis remains). -/
theorem explicitFormula31_of_simple_unconditional
    (hS : WeilCritLineRe.SimpleNontrivialZeros) : WeilEF.ExplicitFormula31 :=
  WeilCritLineRe.explicitFormula31_of_zeroCounting_contourMult_simple
    WeilCritLineRe.zeroCountingBound_unconditional hS contourShiftMult_of_good_heights

end GoodHeight
