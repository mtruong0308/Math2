import CritLineRe
import BallStripAgreement
import MellinPerron
import MultBasic

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilCritLineRe

open WeilEF WeilContour

/-- Corrected contour shift: the same rectangle identity as `ContourShiftStrip`, but with
the real-part critical-line truncation `critLineRePartial` in place of the ill-posed
`critLinePartial` (which is non-integrable across critical-line zeros). -/
def ContourShiftReal : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
    Tendsto (fun T : ℝ =>
      lineIntegralTrunc g c T
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
        - (critLineRePartial g T : ℂ)) atTop (𝓝 0)

/-- Corrected reduction of Weil's explicit formula (3.1): Mellin–Perron + the corrected
contour shift + ball/strip agreement imply `ExplicitFormula31`, with no use of the false
integrability hypothesis `CritLineIntegrable`. -/
theorem explicitFormula31_of_mellinPerron_contourReal_ballStrip
    (hMP : MellinPerron) (hCS : ContourShiftReal) (hBS : BallStripAgreement) :
    ExplicitFormula31 := by
  intro g hg
  have hL_lim : Tendsto (fun T : ℝ => lineIntegralTrunc g 2 T) atTop
      (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ)) := hMP g hg 2 (by norm_num)
  have herr_lim : Tendsto (fun T : ℝ =>
      lineIntegralTrunc g 2 T
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
        - (critLineRePartial g T : ℂ)) atTop (𝓝 0) := hCS g hg 2 (by norm_num)
  have hBSg : Tendsto (fun T : ℝ =>
      (∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ)) atTop (𝓝 0) := hBS g hg
  have hCritReal : Tendsto (fun T : ℝ => 2 * critLineRePartial g T) atTop
      (𝓝 (archIntegral g)) := tendsto_two_mul_critLineRePartial hg
  have hCrit : Tendsto (fun T : ℝ => 2 * (critLineRePartial g T : ℂ)) atTop
      (𝓝 ((archIntegral g : ℝ) : ℂ)) := by
    have h := (Complex.continuous_ofReal.tendsto (archIntegral g)).comp hCritReal
    simpa [Function.comp_def, Complex.ofReal_mul, Complex.ofReal_ofNat] using h
  have hZeq : ∀ T : ℝ, zeroSide31 g T =
      2 * lineIntegralTrunc g 2 T - 2 * (critLineRePartial g T : ℂ)
        - 2 * (lineIntegralTrunc g 2 T
            - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
            - (critLineRePartial g T : ℂ))
        + ((∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ)) := by
    intro T
    have hw := sum_strip_weighted g hg T
    simp only [zeroSide31]
    rw [← Phi_one_eq_Phi_zero g hg.even]
    rw [hw]
    ring
  have hlim : Tendsto (fun T : ℝ =>
      2 * lineIntegralTrunc g 2 T - 2 * (critLineRePartial g T : ℂ)
        - 2 * (lineIntegralTrunc g 2 T
            - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
            - (critLineRePartial g T : ℂ))
        + ((∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ)))
      atTop (𝓝 (2 * ((primeSumGen g / 2 : ℝ) : ℂ) - ((archIntegral g : ℝ) : ℂ))) := by
    have h1 : Tendsto (fun T : ℝ => 2 * lineIntegralTrunc g 2 T) atTop
        (𝓝 (2 * ((primeSumGen g / 2 : ℝ) : ℂ))) := hL_lim.const_mul 2
    have h3 : Tendsto (fun T : ℝ => 2 * (lineIntegralTrunc g 2 T
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
        - (critLineRePartial g T : ℂ))) atTop (𝓝 (2 * 0)) := herr_lim.const_mul 2
    have h4 := ((h1.sub hCrit).sub h3).add hBSg
    simpa using h4
  have hlimZ : Tendsto (fun T : ℝ => zeroSide31 g T) atTop
      (𝓝 (2 * ((primeSumGen g / 2 : ℝ) : ℂ) - ((archIntegral g : ℝ) : ℂ))) :=
    hlim.congr (fun T => (hZeq T).symm)
  have hval : 2 * ((primeSumGen g / 2 : ℝ) : ℂ) - ((archIntegral g : ℝ) : ℂ) =
      ((primeSumGen g - archIntegral g : ℝ) : ℂ) := by
    push_cast
    ring
  rwa [hval] at hlimZ

/-- The corrected reduction with the ball/strip agreement discharged by `ZeroCountingBound`. -/
theorem explicitFormula31_of_zeroCounting_mellinPerron_contourReal
    (hN : WeilZeroConv.ZeroCountingBound)
    (hMP : MellinPerron) (hCS : ContourShiftReal) :
    ExplicitFormula31 :=
  explicitFormula31_of_mellinPerron_contourReal_ballStrip hMP hCS
    (WeilBallStrip.ballStripAgreement_of_zeroCounting hN)

/-- Same statement in the `ExplicitFormula` normal form. -/
theorem explicitFormula_of_zeroCounting_mellinPerron_contourReal
    (hN : WeilZeroConv.ZeroCountingBound)
    (hMP : MellinPerron) (hCS : ContourShiftReal) :
    ExplicitFormula :=
  explicitFormula31_iff.mp
    (explicitFormula31_of_zeroCounting_mellinPerron_contourReal hN hMP hCS)

/-- The corrected reduction with both `MellinPerron` (proved unconditionally by `WEILMP`,
copied from member m7) and `BallStripAgreement` (proved from `ZeroCountingBound`)
discharged. -/
theorem explicitFormula31_of_zeroCounting_contourReal
    (hN : WeilZeroConv.ZeroCountingBound)
    (hCS : ContourShiftReal) :
    ExplicitFormula31 :=
  explicitFormula31_of_zeroCounting_mellinPerron_contourReal hN WeilMP.mellinPerron hCS

/-- Same statement in the `ExplicitFormula` normal form. -/
theorem explicitFormula_of_zeroCounting_contourReal
    (hN : WeilZeroConv.ZeroCountingBound)
    (hCS : ContourShiftReal) :
    ExplicitFormula :=
  explicitFormula31_iff.mp (explicitFormula31_of_zeroCounting_contourReal hN hCS)


/-- Multiplicity-corrected contour shift: the residue theorem produces `∑ m_ρ w_ρ Φ(ρ)`
with `m_ρ = analyticOrderNatAt riemannZeta ρ`, not the distinct-zero sum. -/
def ContourShiftMult : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
    Tendsto (fun T : ℝ =>
      lineIntegralTrunc g c T
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
        - (critLineRePartial g T : ℂ)) atTop (𝓝 0)

/-- Under simplicity of zeros, the multiplicity-corrected contour shift is exactly
`ContourShiftReal`. -/
lemma contourShiftReal_of_mult (hS : SimpleNontrivialZeros) (h : ContourShiftMult) :
    ContourShiftReal := by
  intro g hg c hc
  have hg' := h g hg c hc
  refine hg'.congr ?_
  intro T
  have hsum : (∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) =
      ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ := by
    refine Finset.sum_congr rfl ?_
    intro ρ hρ
    have hN : WeilEF.NontrivialZero ρ := (mem_stripSet.mp hρ).2
    have hm : zeroMult ρ = 1 := by
      simp [zeroMult, hS ρ hN]
    rw [hm, one_mul]
  rw [hsum]

/-- Literal `ExplicitFormula31` from `ZeroCountingBound`, a multiplicity-corrected contour
shift, and simplicity of all nontrivial zeros. -/
theorem explicitFormula31_of_zeroCounting_contourMult_simple
    (hN : WeilZeroConv.ZeroCountingBound)
    (hS : SimpleNontrivialZeros) (hCM : ContourShiftMult) :
    ExplicitFormula31 :=
  explicitFormula31_of_zeroCounting_contourReal hN (contourShiftReal_of_mult hS hCM)

/-- Same statement in the `ExplicitFormula` normal form. -/
theorem explicitFormula_of_zeroCounting_contourMult_simple
    (hN : WeilZeroConv.ZeroCountingBound)
    (hS : SimpleNontrivialZeros) (hCM : ContourShiftMult) :
    ExplicitFormula :=
  explicitFormula31_iff.mp
    (explicitFormula31_of_zeroCounting_contourMult_simple hN hS hCM)

end WeilCritLineRe
