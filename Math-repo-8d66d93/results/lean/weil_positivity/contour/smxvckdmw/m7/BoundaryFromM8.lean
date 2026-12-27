import CondAssembly
import BoundaryFinal

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilCritLineRe

open WeilEF WeilContour

/-- The local critical-line boundary limit `CriticalLineBoundaryLimit` follows from m8's
fixed-height complex boundary theorem `WeilCSM.tendsto_lineIntegralTrunc_half` by taking
real parts and reparametrising `a = 1/2 + ε`. -/
theorem criticalLineBoundaryLimit_proved : CriticalLineBoundaryLimit := by
  intro g hg T hT hTgood
  have hgood : ∀ ρ : ℂ, NontrivialZero ρ → |ρ.im| ≠ T := by
    intro ρ hρ h
    exact hTgood ⟨ρ, hρ, h⟩
  have hhalf := WeilCSM.tendsto_lineIntegralTrunc_half (g := g) hg hT hgood
  have hshift : Tendsto (fun ε : ℝ => (1 / 2 : ℝ) + ε) (𝓝[>] (0 : ℝ))
      (𝓝[>] (1 / 2 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun ε : ℝ => (1 / 2 : ℝ) + ε) 0 := by fun_prop
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      show (1 / 2 : ℝ) < 1 / 2 + ε
      linarith [show (0 : ℝ) < ε from hε]
  have hcomp := hhalf.comp hshift
  have hre := (Complex.continuous_re.tendsto _).comp hcomp
  have hlim_eq :
      (critLineRePartial g T -
          (1 / 2) * ∑ ρ ∈ WeilCSM.critZeros T, zeroMult ρ * Phi g ρ).re =
        critLineRePartial g T -
          (1 / 2) * (∑ ρ ∈ (stripSet T).filter (fun ρ => ρ.re = 1 / 2),
            zeroMult ρ * Phi g ρ).re := by
    rw [Complex.sub_re, Complex.mul_re]
    simp [WeilCSM.critZeros, Complex.ofReal_re]
  have hre' : Tendsto (fun ε : ℝ => (lineIntegralTrunc g (1 / 2 + ε) T).re)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((critLineRePartial g T -
        (1 / 2) * ∑ ρ ∈ WeilCSM.critZeros T, zeroMult ρ * Phi g ρ).re)) := by
    simpa [Function.comp_def] using hre
  have hlim_eq' := hlim_eq.symm
  simp only [WeilCSM.critZeros] at hlim_eq'
  rw [hlim_eq']
  exact hre'

/-- **Multiplicity-corrected contour shift from the horizontal growth bound alone**
(using m8's boundary limit theorem). -/
theorem contourShiftMult_of_horizontalGrowthBoundStrip
    (hG : HorizontalGrowthBoundStrip) : ContourShiftMult :=
  contourShiftMult_of_horizontalGrowthBoundStrip_and_boundaryLimit hG
    criticalLineBoundaryLimit_proved

/-- The multiplicity-weighted explicit formula from the horizontal growth bound. -/
theorem explicitFormula31Mult_of_horizontalGrowthBoundStrip
    (hG : HorizontalGrowthBoundStrip) : ExplicitFormula31Mult :=
  contourShiftMult_iff_explicitFormula31Mult.mp
    (contourShiftMult_of_horizontalGrowthBoundStrip hG)

/-- The literal contour shift from the horizontal growth bound and simplicity of zeros. -/
theorem contourShiftReal_of_horizontalGrowthBoundStrip_and_simple
    (hG : HorizontalGrowthBoundStrip) (hS : SimpleNontrivialZeros) : ContourShiftReal :=
  contourShiftReal_of_mult hS (contourShiftMult_of_horizontalGrowthBoundStrip hG)

end WeilCritLineRe
