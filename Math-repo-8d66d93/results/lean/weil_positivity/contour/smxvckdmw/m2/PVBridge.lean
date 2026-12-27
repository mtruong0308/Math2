import CritLineRe
import CritLineFix
import CorrectedReductionMult
import FinalAssembly

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilCritLineRe

open WeilEF WeilContour

/-! ## The critical-line bridge

`critLineRePartial` (real part of the truncated critical-line integral, `CritLineRe.lean`)
and `critLinePV` (symmetric principal-value real integral, `CritLineFix.lean`) are the
same function of `T`, not merely asymptotically equivalent.  Consequently the two forms
of the corrected contour shift (`ContourShiftReal` and `WeilCritLine.ContourShiftStripPV`)
are equivalent, and the literal/multiplicity-corrected contour shifts are equivalent to
the corresponding explicit formulas. -/

/-- Pointwise real-integral form of `critLineRePartial`: the integrand is a.e. equal to
`ψ_R(t) φ_g(t)` by (3.5) and `Φ_g(1/2+it) = φ_g(t)`. -/
lemma critLineRePartial_eq_integral_psiR {g : ℝ → ℝ} (hg : EvenRealTest g) (T : ℝ) :
    critLineRePartial g T =
      (1 / (2 * Real.pi)) * ∫ t in (-T)..T,
        WeilCritLine.psiR t * WeilCritLine.phi g t := by
  unfold critLineRePartial
  congr 1
  have hΦ : ∀ t : ℝ, Phi g (1 / 2 + Complex.I * t) =
      ((∫ u : ℝ, g u * Real.cos (t * u) : ℝ) : ℂ) := fun t => Phi_critical_line hg t
  have hae : (fun t : ℝ =>
      ((-logDeriv riemannZeta (1 / 2 + Complex.I * t)) *
        Phi g (1 / 2 + Complex.I * t)).re)
      =ᵐ[volume] fun t : ℝ => WeilCritLine.psiR t * WeilCritLine.phi g t := by
    filter_upwards [WeilContour.ae_re_neg_logDeriv_zeta_critical_line] with t ht
    rw [hΦ t]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [ht]
    simp only [WeilCritLine.psiR, WeilCritLine.phi]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hae] with t ht _
  exact ht

/-- **Bridge identity**: `critLineRePartial g T = critLinePV g T` as complex numbers. -/
lemma critLineRePartial_cast_eq_critLinePV {g : ℝ → ℝ} (hg : EvenRealTest g) (T : ℝ) :
    (critLineRePartial g T : ℂ) = WeilCritLine.critLinePV g T := by
  rw [critLineRePartial_eq_integral_psiR hg T]
  unfold WeilCritLine.critLinePV
  push_cast
  ring

/-- The real part of `critLinePV` is `critLineRePartial`. -/
lemma critLineRePartial_eq_re_critLinePV {g : ℝ → ℝ} (hg : EvenRealTest g) (T : ℝ) :
    critLineRePartial g T = (WeilCritLine.critLinePV g T).re := by
  have h := critLineRePartial_cast_eq_critLinePV hg T
  rw [← h]
  simp

/-- **Equivalence of the two corrected contour shifts**: the real-part form
`ContourShiftReal` is equivalent to the symmetric principal-value form
`WeilCritLine.ContourShiftStripPV` of m8's `CritLineFix.lean`. -/
theorem contourShiftReal_iff_contourShiftStripPV :
    ContourShiftReal ↔ WeilCritLine.ContourShiftStripPV := by
  unfold ContourShiftReal WeilCritLine.ContourShiftStripPV
  constructor
  · intro h g hg c hc
    have h' := h g hg c hc
    simpa only [critLineRePartial_cast_eq_critLinePV hg] using h'
  · intro h g hg c hc
    have h' := h g hg c hc
    simpa only [critLineRePartial_cast_eq_critLinePV hg] using h'

/-- Transfer: the PV contour shift proves the real-part contour shift. -/
theorem contourShiftReal_of_contourShiftStripPV
    (h : WeilCritLine.ContourShiftStripPV) : ContourShiftReal :=
  contourShiftReal_iff_contourShiftStripPV.mpr h

/-- Transfer: the real-part contour shift proves the PV contour shift. -/
theorem contourShiftStripPV_of_contourShiftReal
    (h : ContourShiftReal) : WeilCritLine.ContourShiftStripPV :=
  contourShiftReal_iff_contourShiftStripPV.mp h

/-- Multiplicity-corrected contour shift in symmetric principal-value form. -/
def ContourShiftMultPV : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
    Tendsto (fun T : ℝ =>
      lineIntegralTrunc g c T
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
        - WeilCritLine.critLinePV g T) atTop (𝓝 0)

/-- Multiplicity-corrected transferred to the PV critical-line term. -/
theorem contourShiftMult_iff_contourShiftMultPV :
    ContourShiftMult ↔ ContourShiftMultPV := by
  unfold ContourShiftMult ContourShiftMultPV
  constructor
  · intro h g hg c hc
    have h' := h g hg c hc
    simpa only [critLineRePartial_cast_eq_critLinePV hg] using h'
  · intro h g hg c hc
    have h' := h g hg c hc
    simpa only [critLineRePartial_cast_eq_critLinePV hg] using h'

/-! ## Converse implications: explicit formula implies contour shift -/

/-- Complex limit of `critLineRePartial` from `tendsto_two_mul_critLineRePartial`. -/
lemma tendsto_critLineRePartial_cast {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Tendsto (fun T : ℝ => (critLineRePartial g T : ℂ)) atTop
      (𝓝 (((archIntegral g / 2 : ℝ)) : ℂ)) := by
  have h1 : Tendsto (fun T : ℝ => (1 / 2 : ℝ) * (2 * critLineRePartial g T)) atTop
      (𝓝 ((1 / 2 : ℝ) * archIntegral g)) :=
    (tendsto_two_mul_critLineRePartial hg).const_mul (1 / 2 : ℝ)
  have h2 : Tendsto (fun T : ℝ => critLineRePartial g T) atTop (𝓝 (archIntegral g / 2)) := by
    have hfun : (fun T : ℝ => (1 / 2 : ℝ) * (2 * critLineRePartial g T)) =
        fun T : ℝ => critLineRePartial g T := by
      funext T; ring
    rw [hfun] at h1
    simpa [div_eq_mul_inv, mul_comm] using h1
  exact (Complex.continuous_ofReal.tendsto _).comp h2

/-- **Converse 1 (real)**: Weil's explicit formula implies the corrected contour shift. -/
theorem contourShiftReal_of_explicitFormula31 (hEF : ExplicitFormula31) : ContourShiftReal := by
  intro g hg c hc
  have hMP : Tendsto (fun T : ℝ => lineIntegralTrunc g c T) atTop
      (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ)) :=
    WeilMP.mellinPerron g hg c hc
  have hEFg : Tendsto (fun T : ℝ => zeroSide31 g T) atTop
      (𝓝 ((primeSumGen g - archIntegral g : ℝ) : ℂ)) := hEF g hg
  have hBS : Tendsto (fun T : ℝ =>
      (∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ)) atTop (𝓝 0) :=
    ballStripAgreement_unconditional g hg
  have hCrit := tendsto_critLineRePartial_cast (g := g) hg
  have hEq : ∀ T : ℝ,
      lineIntegralTrunc g c T
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
        - (critLineRePartial g T : ℂ)
      = lineIntegralTrunc g c T - (1 / 2 : ℂ) * zeroSide31 g T
        + (1 / 2 : ℂ) * ((∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ))
        - (critLineRePartial g T : ℂ) := by
    intro T
    have hw := sum_strip_weighted g hg T
    have hp := Phi_one_eq_Phi_zero g hg.even
    simp only [zeroSide31]
    rw [hw, hp]
    ring
  have hlim : Tendsto (fun T : ℝ =>
      lineIntegralTrunc g c T - (1 / 2 : ℂ) * zeroSide31 g T
        + (1 / 2 : ℂ) * ((∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ))
        - (critLineRePartial g T : ℂ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => lineIntegralTrunc g c T) atTop
        (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ)) := hMP
    have h2 : Tendsto (fun T : ℝ => (1 / 2 : ℂ) * zeroSide31 g T) atTop
        (𝓝 ((1 / 2 : ℂ) * ((primeSumGen g - archIntegral g : ℝ) : ℂ))) :=
      hEFg.const_mul (1 / 2 : ℂ)
    have h3 : Tendsto (fun T : ℝ => (1 / 2 : ℂ) *
        ((∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ))) atTop
        (𝓝 ((1 / 2 : ℂ) * 0)) := hBS.const_mul (1 / 2 : ℂ)
    have h4 := ((h1.sub h2).add h3).sub hCrit
    convert h4 using 1
    push_cast
    ring
  exact hlim.congr (fun T => (hEq T).symm)

/-- **Equivalence 1 (real)**: the corrected contour shift is equivalent to Weil's
explicit formula `ExplicitFormula31`. -/
theorem contourShiftReal_iff_explicitFormula31 :
    ContourShiftReal ↔ WeilEF.ExplicitFormula31 :=
  ⟨explicitFormula31_of_contourReal, contourShiftReal_of_explicitFormula31⟩

/-- **Equivalence 1' (symmetrised form)**: equivalent to `WeilEF.ExplicitFormula`. -/
theorem contourShiftReal_iff_explicitFormula :
    ContourShiftReal ↔ WeilEF.ExplicitFormula :=
  contourShiftReal_iff_explicitFormula31.trans explicitFormula31_iff

/-- **Converse 2 (multiplicity-corrected)**: the multiplicity-weighted explicit formula
implies the multiplicity-corrected contour shift. -/
theorem contourShiftMult_of_explicitFormula31Mult (hEF : ExplicitFormula31Mult) :
    ContourShiftMult := by
  intro g hg c hc
  have hMP : Tendsto (fun T : ℝ => lineIntegralTrunc g c T) atTop
      (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ)) :=
    WeilMP.mellinPerron g hg c hc
  have hEFg : Tendsto (fun T : ℝ => zeroSide31Mult g T) atTop
      (𝓝 ((primeSumGen g - archIntegral g : ℝ) : ℂ)) := hEF g hg
  have hBS : Tendsto (fun T : ℝ =>
      (∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) -
        (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ)) atTop (𝓝 0) :=
    ballStripAgreementMult_unconditional g hg
  have hCrit := tendsto_critLineRePartial_cast (g := g) hg
  have hEq : ∀ T : ℝ,
      lineIntegralTrunc g c T
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
        - (critLineRePartial g T : ℂ)
      = lineIntegralTrunc g c T - (1 / 2 : ℂ) * zeroSide31Mult g T
        + (1 / 2 : ℂ) * ((∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) -
            (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ))
        - (critLineRePartial g T : ℂ) := by
    intro T
    have hw := sum_strip_weighted_mult g hg T
    have hp := Phi_one_eq_Phi_zero g hg.even
    simp only [zeroSide31Mult]
    rw [hw, hp]
    ring
  have hlim : Tendsto (fun T : ℝ =>
      lineIntegralTrunc g c T - (1 / 2 : ℂ) * zeroSide31Mult g T
        + (1 / 2 : ℂ) * ((∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) -
            (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ))
        - (critLineRePartial g T : ℂ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => lineIntegralTrunc g c T) atTop
        (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ)) := hMP
    have h2 : Tendsto (fun T : ℝ => (1 / 2 : ℂ) * zeroSide31Mult g T) atTop
        (𝓝 ((1 / 2 : ℂ) * ((primeSumGen g - archIntegral g : ℝ) : ℂ))) :=
      hEFg.const_mul (1 / 2 : ℂ)
    have h3 : Tendsto (fun T : ℝ => (1 / 2 : ℂ) *
        ((∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) -
          (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ))) atTop
        (𝓝 ((1 / 2 : ℂ) * 0)) := hBS.const_mul (1 / 2 : ℂ)
    have h4 := ((h1.sub h2).add h3).sub hCrit
    convert h4 using 1
    push_cast
    ring
  exact hlim.congr (fun T => (hEq T).symm)

/-- **Equivalence 2 (multiplicity-corrected)**: `ContourShiftMult` is equivalent to the
multiplicity-weighted explicit formula `ExplicitFormula31Mult`. -/
theorem contourShiftMult_iff_explicitFormula31Mult :
    ContourShiftMult ↔ ExplicitFormula31Mult :=
  ⟨explicitFormula31Mult_of_multZeroCounting_contourMult multZeroCountingBound_unconditional,
    contourShiftMult_of_explicitFormula31Mult⟩

/-- **Equivalence 2' (symmetrised multiplicity form)**: equivalent to `ExplicitFormulaMult`. -/
theorem contourShiftMult_iff_explicitFormulaMult :
    ContourShiftMult ↔ ExplicitFormulaMult :=
  contourShiftMult_iff_explicitFormula31Mult.trans explicitFormula31Mult_iff

/-- The multiplicity-corrected PV contour shift is equivalent to `ExplicitFormula31Mult`. -/
theorem contourShiftMultPV_iff_explicitFormula31Mult :
    ContourShiftMultPV ↔ ExplicitFormula31Mult :=
  contourShiftMult_iff_contourShiftMultPV.symm.trans contourShiftMult_iff_explicitFormula31Mult

/-! ## Unconditional reductions in either formulation -/

/-- Unconditional reduction from the PV contour shift (via m8's `explicitFormula31_of_hypotheses'`). -/
theorem explicitFormula31_of_contourShiftStripPV (hPV : WeilCritLine.ContourShiftStripPV) :
    WeilEF.ExplicitFormula31 :=
  WeilCritLine.explicitFormula31_of_hypotheses'
    WeilMP.mellinPerron hPV ballStripAgreement_unconditional

/-- Unconditional reduction from the multiplicity-corrected PV contour shift. -/
theorem explicitFormula31Mult_of_contourShiftMultPV (hPV : ContourShiftMultPV) :
    ExplicitFormula31Mult :=
  explicitFormula31Mult_of_multZeroCounting_contourMult multZeroCountingBound_unconditional
    (contourShiftMult_iff_contourShiftMultPV.mpr hPV)

end WeilCritLineRe
