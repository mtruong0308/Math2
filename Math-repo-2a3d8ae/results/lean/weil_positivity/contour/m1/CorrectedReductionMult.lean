import CorrectedReduction
import MultOneSub
import BallStripMult
import MellinPerron

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilCritLineRe

open WeilEF WeilContour

/-- Multiplicity-weighted zero side of (3.1): `Φ(1) + Φ(0) - Σ_ρ m_ρ Φ(ρ)`. -/
noncomputable def zeroSide31Mult (g : ℝ → ℝ) (T : ℝ) : ℂ :=
  Phi g 1 + Phi g 0 - ∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ

/-- Multiplicity-weighted explicit formula in the unsymmetrised form (3.1). -/
def ExplicitFormula31Mult : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g →
    Tendsto (fun T : ℝ => zeroSide31Mult g T) atTop
      (𝓝 ((primeSumGen g - archIntegral g : ℝ) : ℂ))

/-- Multiplicity-weighted zero side of (3.2). -/
noncomputable def zeroSideMult (g : ℝ → ℝ) (T : ℝ) : ℂ :=
  2 * Phi g 1 - ∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ

/-- Multiplicity-weighted explicit formula in the symmetrised form (3.2). -/
def ExplicitFormulaMult : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g →
    Tendsto (fun T : ℝ => zeroSideMult g T) atTop
      (𝓝 ((primeSum g - archIntegral g : ℝ) : ℂ))

/-- (3.1) and (3.2) remain equivalent with multiplicities. -/
theorem explicitFormula31Mult_iff : ExplicitFormula31Mult ↔ ExplicitFormulaMult := by
  have hzero : ∀ (g : ℝ → ℝ), EvenRealTest g → ∀ T,
      zeroSide31Mult g T = zeroSideMult g T := by
    intro g hg T
    simp only [zeroSide31Mult, zeroSideMult]
    rw [Phi_one_eq_Phi_zero g hg.even]
    ring
  have hprime : ∀ (g : ℝ → ℝ), EvenRealTest g → primeSumGen g = primeSum g := by
    intro g hg
    simp only [primeSumGen, primeSum]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [hg.even (Real.log n)]
    ring
  constructor
  · intro h g hg
    have h0 := h g hg
    have hz : (fun T : ℝ => zeroSide31Mult g T) = fun T => zeroSideMult g T :=
      funext (hzero g hg)
    rw [hz, hprime g hg] at h0
    exact h0
  · intro h g hg
    have h0 := h g hg
    have hz : (fun T : ℝ => zeroSide31Mult g T) = fun T => zeroSideMult g T :=
      funext (hzero g hg)
    rw [hz, hprime g hg]
    exact h0

/-- Multiplicity-corrected reduction of Weil's explicit formula: Mellin–Perron + the
multiplicity-corrected contour shift + multiplicity-weighted ball/strip agreement imply
`ExplicitFormula31Mult`. -/
theorem explicitFormula31Mult_of_mellinPerron_contourMult_ballStripMult
    (hMP : MellinPerron) (hCS : ContourShiftMult) (hBS : BallStripAgreementMult) :
    ExplicitFormula31Mult := by
  intro g hg
  have hL_lim : Tendsto (fun T : ℝ => lineIntegralTrunc g 2 T) atTop
      (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ)) := hMP g hg 2 (by norm_num)
  have herr_lim : Tendsto (fun T : ℝ =>
      lineIntegralTrunc g 2 T
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
        - (critLineRePartial g T : ℂ)) atTop (𝓝 0) := hCS g hg 2 (by norm_num)
  have hBSg : Tendsto (fun T : ℝ =>
      (∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) -
        (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ)) atTop (𝓝 0) := hBS g hg
  have hCritReal : Tendsto (fun T : ℝ => 2 * critLineRePartial g T) atTop
      (𝓝 (archIntegral g)) := tendsto_two_mul_critLineRePartial hg
  have hCrit : Tendsto (fun T : ℝ => 2 * (critLineRePartial g T : ℂ)) atTop
      (𝓝 ((archIntegral g : ℝ) : ℂ)) := by
    have h := (Complex.continuous_ofReal.tendsto (archIntegral g)).comp hCritReal
    simpa [Function.comp_def, Complex.ofReal_mul, Complex.ofReal_ofNat] using h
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
  have hlim : Tendsto (fun T : ℝ =>
      2 * lineIntegralTrunc g 2 T - 2 * (critLineRePartial g T : ℂ)
        - 2 * (lineIntegralTrunc g 2 T
            - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
            - (critLineRePartial g T : ℂ))
        + ((∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) -
            (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ)))
      atTop (𝓝 (2 * ((primeSumGen g / 2 : ℝ) : ℂ) - ((archIntegral g : ℝ) : ℂ))) := by
    have h1 : Tendsto (fun T : ℝ => 2 * lineIntegralTrunc g 2 T) atTop
        (𝓝 (2 * ((primeSumGen g / 2 : ℝ) : ℂ))) := hL_lim.const_mul 2
    have h3 : Tendsto (fun T : ℝ => 2 * (lineIntegralTrunc g 2 T
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
        - (critLineRePartial g T : ℂ))) atTop (𝓝 (2 * 0)) := herr_lim.const_mul 2
    have h4 := ((h1.sub hCrit).sub h3).add hBSg
    simpa using h4
  have hlimZ : Tendsto (fun T : ℝ => zeroSide31Mult g T) atTop
      (𝓝 (2 * ((primeSumGen g / 2 : ℝ) : ℂ) - ((archIntegral g : ℝ) : ℂ))) :=
    hlim.congr (fun T => (hZeq T).symm)
  have hval : 2 * ((primeSumGen g / 2 : ℝ) : ℂ) - ((archIntegral g : ℝ) : ℂ) =
      ((primeSumGen g - archIntegral g : ℝ) : ℂ) := by
    push_cast
    ring
  rwa [hval] at hlimZ

/-- The multiplicity-corrected reduction with `MellinPerron` and the multiplicity-weighted
ball/strip agreement discharged. -/
theorem explicitFormula31Mult_of_multZeroCounting_contourMult
    (hN : MultZeroCountingBound) (hCS : ContourShiftMult) :
    ExplicitFormula31Mult :=
  explicitFormula31Mult_of_mellinPerron_contourMult_ballStripMult
    WeilMP.mellinPerron hCS (ballStripAgreementMult_of_multZeroCounting hN)

/-- Simplicity of zeros identifies the multiplicity-weighted and literal explicit formulas. -/
theorem explicitFormula31_iff_mult_of_simple (hS : SimpleNontrivialZeros) :
    ExplicitFormula31Mult ↔ ExplicitFormula31 := by
  have hsum : ∀ (g : ℝ → ℝ) (T : ℝ),
      (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ) = ∑ ρ ∈ zeroSet T, Phi g ρ := by
    intro g T
    refine Finset.sum_congr rfl ?_
    intro ρ hρ
    have hN : NontrivialZero ρ := (mem_zeroSet.mp hρ).2
    have hm : zeroMult ρ = 1 := by simp [zeroMult, hS ρ hN]
    rw [hm, one_mul]
  constructor
  · intro hM g hg
    have h0 := hM g hg
    refine h0.congr ?_
    intro T
    simp only [zeroSide31Mult, zeroSide31, hsum g T]
  · intro hL g hg
    have h0 := hL g hg
    refine h0.congr ?_
    intro T
    simp only [zeroSide31Mult, zeroSide31, hsum g T]

/-- The multiplicity-corrected theorem specialised to `ZeroCountingBound` under simplicity. -/
theorem explicitFormula31Mult_of_zeroCounting_contourMult_simple
    (hN : WeilZeroConv.ZeroCountingBound) (hS : SimpleNontrivialZeros)
    (hCS : ContourShiftMult) :
    ExplicitFormula31Mult :=
  explicitFormula31Mult_of_multZeroCounting_contourMult
    (multZeroCountingBound_of_zeroCounting_of_simple hN hS) hCS

/-- Literal `ExplicitFormula31` from the multiplicity-corrected explicit formula under
simplicity of zeros. -/
theorem explicitFormula31_of_mult_of_simple
    (hS : SimpleNontrivialZeros) (hM : ExplicitFormula31Mult) :
    ExplicitFormula31 :=
  (explicitFormula31_iff_mult_of_simple hS).mp hM

/-- Literal `ExplicitFormula` from the multiplicity-corrected explicit formula under
simplicity of zeros. -/
theorem explicitFormula_of_mult_of_simple
    (hS : SimpleNontrivialZeros) (hM : ExplicitFormulaMult) :
    ExplicitFormula :=
  explicitFormula31_iff.mp ((explicitFormula31_iff_mult_of_simple hS).mp
    (explicitFormula31Mult_iff.mpr hM))

end WeilCritLineRe
