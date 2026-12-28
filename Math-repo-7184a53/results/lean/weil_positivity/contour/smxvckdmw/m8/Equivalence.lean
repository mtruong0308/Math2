import FinalAssembly
import CorrectedReductionMult
import MultOneSub

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilCritLineRe

open WeilEF WeilContour

/-- The multiplicity-corrected contour shift follows from the multiplicity-weighted
explicit formula: this is the converse of
`explicitFormula31Mult_of_multZeroCounting_contourMult`.  Combined with the latter it
identifies `ContourShiftMult` exactly with `ExplicitFormula31Mult`. -/
theorem contourShiftMult_of_explicitFormula31Mult
    (hEF : ExplicitFormula31Mult) : ContourShiftMult := by
  intro g hg c hc
  have hP : Tendsto (fun T : ℝ => lineIntegralTrunc g c T) atTop
      (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ)) := WeilMP.mellinPerron g hg c hc
  have hC2 : Tendsto (fun T : ℝ => 2 * (critLineRePartial g T : ℂ)) atTop
      (𝓝 ((archIntegral g : ℝ) : ℂ)) := by
    have h := (Complex.continuous_ofReal.tendsto (archIntegral g)).comp
      (tendsto_two_mul_critLineRePartial hg)
    simpa [Function.comp_def, Complex.ofReal_mul, Complex.ofReal_ofNat] using h
  have hC : Tendsto (fun T : ℝ => (critLineRePartial g T : ℂ)) atTop
      (𝓝 (((archIntegral g / 2 : ℝ) : ℂ))) := by
    have h := hC2.const_mul (1 / 2 : ℂ)
    have hval : (1 / 2 : ℂ) * ((archIntegral g : ℝ) : ℂ) =
        ((archIntegral g / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hval] at h
    refine h.congr ?_
    intro T
    push_cast
    ring
  have hZ : Tendsto (fun T : ℝ => zeroSide31Mult g T) atTop
      (𝓝 ((primeSumGen g - archIntegral g : ℝ) : ℂ)) := hEF g hg
  have hzw : ∀ T : ℝ, zeroSide31Mult g T =
      2 * Phi g 1 - ∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ := by
    intro T
    simp only [zeroSide31Mult]
    rw [Phi_one_eq_Phi_zero g hg.even]
    ring
  have hSball : Tendsto (fun T : ℝ => ∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ) atTop
      (𝓝 (2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ))) := by
    have hconst : Tendsto (fun _ : ℝ => 2 * Phi g 1) atTop (𝓝 (2 * Phi g 1)) :=
      tendsto_const_nhds
    have h := hconst.sub hZ
    refine h.congr ?_
    intro T
    rw [hzw T]
    ring
  have hBS : Tendsto (fun T : ℝ => (∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) -
      (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ)) atTop (𝓝 0) :=
    ballStripAgreementMult_of_multZeroCounting multZeroCountingBound_unconditional g hg
  have hSstr : Tendsto (fun T : ℝ => ∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) atTop
      (𝓝 (2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ))) := by
    have h := hSball.add hBS
    rw [add_zero] at h
    refine h.congr ?_
    intro T
    ring
  have hSw : Tendsto (fun T : ℝ =>
      ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) atTop
      (𝓝 ((1 / 2 : ℂ) *
        (2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ)))) := by
    have h := hSstr.const_mul (1 / 2 : ℂ)
    refine h.congr ?_
    intro T
    rw [sum_strip_weighted_mult g hg T]
  have hconst1 : Tendsto (fun _ : ℝ => Phi g 1) atTop (𝓝 (Phi g 1)) :=
    tendsto_const_nhds
  have h1 := (hP.sub hconst1).add hSw
  have h2 := h1.sub hC
  have hzero : ((primeSumGen g / 2 : ℝ) : ℂ) - Phi g 1 +
      (1 / 2 : ℂ) * (2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ)) -
      ((archIntegral g / 2 : ℝ) : ℂ) = 0 := by
    push_cast
    ring
  rw [hzero] at h2
  refine h2.congr ?_
  intro T
  ring

/-- The literal contour shift follows from the (distinct-zero) explicit formula. -/
theorem contourShiftReal_of_explicitFormula31
    (hEF : ExplicitFormula31) : ContourShiftReal := by
  intro g hg c hc
  have hP : Tendsto (fun T : ℝ => lineIntegralTrunc g c T) atTop
      (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ)) := WeilMP.mellinPerron g hg c hc
  have hC2 : Tendsto (fun T : ℝ => 2 * (critLineRePartial g T : ℂ)) atTop
      (𝓝 ((archIntegral g : ℝ) : ℂ)) := by
    have h := (Complex.continuous_ofReal.tendsto (archIntegral g)).comp
      (tendsto_two_mul_critLineRePartial hg)
    simpa [Function.comp_def, Complex.ofReal_mul, Complex.ofReal_ofNat] using h
  have hC : Tendsto (fun T : ℝ => (critLineRePartial g T : ℂ)) atTop
      (𝓝 (((archIntegral g / 2 : ℝ) : ℂ))) := by
    have h := hC2.const_mul (1 / 2 : ℂ)
    have hval : (1 / 2 : ℂ) * ((archIntegral g : ℝ) : ℂ) =
        ((archIntegral g / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hval] at h
    refine h.congr ?_
    intro T
    push_cast
    ring
  have hZ : Tendsto (fun T : ℝ => zeroSide31 g T) atTop
      (𝓝 ((primeSumGen g - archIntegral g : ℝ) : ℂ)) := hEF g hg
  have hzw : ∀ T : ℝ, zeroSide31 g T =
      2 * Phi g 1 - ∑ ρ ∈ zeroSet T, Phi g ρ := by
    intro T
    simp only [zeroSide31]
    rw [← Phi_one_eq_Phi_zero g hg.even]
    ring
  have hSball : Tendsto (fun T : ℝ => ∑ ρ ∈ zeroSet T, Phi g ρ) atTop
      (𝓝 (2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ))) := by
    have hconst : Tendsto (fun _ : ℝ => 2 * Phi g 1) atTop (𝓝 (2 * Phi g 1)) :=
      tendsto_const_nhds
    have h := hconst.sub hZ
    refine h.congr ?_
    intro T
    rw [hzw T]
    ring
  have hBS : Tendsto (fun T : ℝ => (∑ ρ ∈ stripSet T, Phi g ρ) -
      (∑ ρ ∈ zeroSet T, Phi g ρ)) atTop (𝓝 0) :=
    WeilBallStrip.ballStripAgreement_of_zeroCounting TargetA.zeroCountingBound g hg
  have hSstr : Tendsto (fun T : ℝ => ∑ ρ ∈ stripSet T, Phi g ρ) atTop
      (𝓝 (2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ))) := by
    have h := hSball.add hBS
    rw [add_zero] at h
    refine h.congr ?_
    intro T
    ring
  have hSw : Tendsto (fun T : ℝ =>
      ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ) atTop
      (𝓝 ((1 / 2 : ℂ) *
        (2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ)))) := by
    have h := hSstr.const_mul (1 / 2 : ℂ)
    refine h.congr ?_
    intro T
    rw [sum_strip_weighted g hg T]
  have hconst1 : Tendsto (fun _ : ℝ => Phi g 1) atTop (𝓝 (Phi g 1)) :=
    tendsto_const_nhds
  have h1 := (hP.sub hconst1).add hSw
  have h2 := h1.sub hC
  have hzero : ((primeSumGen g / 2 : ℝ) : ℂ) - Phi g 1 +
      (1 / 2 : ℂ) * (2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ)) -
      ((archIntegral g / 2 : ℝ) : ℂ) = 0 := by
    push_cast
    ring
  rw [hzero] at h2
  refine h2.congr ?_
  intro T
  ring

/-- `ContourShiftMult` is exactly the multiplicity-weighted explicit formula. -/
theorem contourShiftMult_iff_explicitFormula31Mult :
    ContourShiftMult ↔ ExplicitFormula31Mult :=
  ⟨fun h => explicitFormula31Mult_of_multZeroCounting_contourMult
      multZeroCountingBound_unconditional h,
   contourShiftMult_of_explicitFormula31Mult⟩

/-- `ContourShiftReal` is exactly the distinct-zero explicit formula. -/
theorem contourShiftReal_iff_explicitFormula31 :
    ContourShiftReal ↔ ExplicitFormula31 :=
  ⟨fun h => explicitFormula31_of_contourReal h,
   contourShiftReal_of_explicitFormula31⟩

/-- The zero-sum value forced by the multiplicity-corrected contour shift. -/
theorem tendsto_zeroSum_of_contourShiftMult
    (hCM : ContourShiftMult) {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Tendsto (fun T : ℝ => ∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ) atTop
      (𝓝 (2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ))) := by
  have h := (contourShiftMult_iff_explicitFormula31Mult.mp hCM) g hg
  have hzw : ∀ T : ℝ, zeroSide31Mult g T =
      2 * Phi g 1 - ∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ := by
    intro T
    simp only [zeroSide31Mult]
    rw [Phi_one_eq_Phi_zero g hg.even]
    ring
  have hconst : Tendsto (fun _ : ℝ => 2 * Phi g 1) atTop (𝓝 (2 * Phi g 1)) :=
    tendsto_const_nhds
  have h' := hconst.sub h
  refine h'.congr ?_
  intro T
  rw [hzw T]
  ring

/-- The zero-sum value forced by the literal contour shift. -/
theorem tendsto_zeroSum_of_contourShiftReal
    (hCS : ContourShiftReal) {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Tendsto (fun T : ℝ => ∑ ρ ∈ zeroSet T, Phi g ρ) atTop
      (𝓝 (2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ))) := by
  have h := (contourShiftReal_iff_explicitFormula31.mp hCS) g hg
  have hzw : ∀ T : ℝ, zeroSide31 g T = 2 * Phi g 1 - ∑ ρ ∈ zeroSet T, Phi g ρ := by
    intro T
    simp only [zeroSide31]
    rw [← Phi_one_eq_Phi_zero g hg.even]
    ring
  have hconst : Tendsto (fun _ : ℝ => 2 * Phi g 1) atTop (𝓝 (2 * Phi g 1)) :=
    tendsto_const_nhds
  have h' := hconst.sub h
  refine h'.congr ?_
  intro T
  rw [hzw T]
  ring


end WeilCritLineRe
