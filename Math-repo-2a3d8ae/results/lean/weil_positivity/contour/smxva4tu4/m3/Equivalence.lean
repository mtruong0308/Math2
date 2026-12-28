import CorrectedReduction
import CorrectedReductionMult
import BallStripMult
import Audit4_Simplicity
import FinalAssembly

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilCritLineRe

open WeilEF WeilContour

/-! ## The contour defects

The only difference between `ContourShiftReal` and `ContourShiftMult` is a weighted
multiplicity-defect zero sum.  We isolate the two defects and show that the contour
shift is *equivalent* to the corresponding form of the explicit formula. -/

/-- The non-multiplicity contour defect at `(g, c, T)`. -/
noncomputable def contourDefectReal (g : ℝ → ℝ) (c T : ℝ) : ℂ :=
  lineIntegralTrunc g c T
    - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
    - (critLineRePartial g T : ℂ)

/-- The multiplicity-corrected contour defect at `(g, c, T)`. -/
noncomputable def contourDefectMult (g : ℝ → ℝ) (c T : ℝ) : ℂ :=
  lineIntegralTrunc g c T
    - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
    - (critLineRePartial g T : ℂ)

/-- The weighted multiplicity defect of the strip zero sum. -/
noncomputable def stripMultDefect (g : ℝ → ℝ) (T : ℝ) : ℂ :=
  ∑ ρ ∈ stripSet T, (zeroMult ρ - 1) * zeroWeight ρ * Phi g ρ

/-- The (unweighted) multiplicity defect of the ball zero sum; definitionally the
`WeilAudit.multiplicityDefect` of the previous round. -/
noncomputable def ballMultDefect (g : ℝ → ℝ) (T : ℝ) : ℂ :=
  ∑ ρ ∈ zeroSet T, (zeroMult ρ - 1) * Phi g ρ

lemma contourDefectMult_eq_contourDefectReal_add_defect (g : ℝ → ℝ) (c T : ℝ) :
    contourDefectMult g c T = contourDefectReal g c T + stripMultDefect g T := by
  have h : (∑ ρ ∈ stripSet T, (zeroMult ρ - 1) * zeroWeight ρ * Phi g ρ) =
      (∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
        ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro ρ _
    ring
  unfold contourDefectMult contourDefectReal stripMultDefect
  rw [h]
  ring

lemma contourDefectReal_eq_contourDefectMult_sub_defect (g : ℝ → ℝ) (c T : ℝ) :
    contourDefectReal g c T = contourDefectMult g c T - stripMultDefect g T := by
  rw [contourDefectMult_eq_contourDefectReal_add_defect]
  ring

/-- The algebraic identity behind the reduction: the literal zero side is the
line integral minus the real critical-line integral minus twice the real defect,
plus the ball/strip discrepancy. -/
lemma zeroSide31_eq_of_contourDefectReal (g : ℝ → ℝ) (hg : EvenRealTest g) (T : ℝ) :
    zeroSide31 g T =
      2 * lineIntegralTrunc g 2 T - 2 * (critLineRePartial g T : ℂ)
        - 2 * contourDefectReal g 2 T
        + ((∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ)) := by
  have hw := sum_strip_weighted g hg T
  simp only [zeroSide31, contourDefectReal]
  rw [← Phi_one_eq_Phi_zero g hg.even]
  rw [hw]
  ring

/-- The multiplicity-corrected analogue of `zeroSide31_eq_of_contourDefectReal`. -/
lemma zeroSide31Mult_eq_of_contourDefectMult (g : ℝ → ℝ) (hg : EvenRealTest g) (T : ℝ) :
    zeroSide31Mult g T =
      2 * lineIntegralTrunc g 2 T - 2 * (critLineRePartial g T : ℂ)
        - 2 * contourDefectMult g 2 T
        + ((∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) -
           (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ)) := by
  have hw := sum_strip_weighted_mult g hg T
  simp only [zeroSide31Mult, contourDefectMult]
  rw [← Phi_one_eq_Phi_zero g hg.even]
  rw [hw]
  ring

/-! ## Convergence of the critical-line and horizontal pieces -/

lemma tendsto_two_mul_critLineRePartial_complex {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Tendsto (fun T : ℝ => 2 * (critLineRePartial g T : ℂ)) atTop
      (𝓝 ((archIntegral g : ℝ) : ℂ)) := by
  have h := (Complex.continuous_ofReal.tendsto (archIntegral g)).comp
    (tendsto_two_mul_critLineRePartial hg)
  simpa [Function.comp_def, Complex.ofReal_mul, Complex.ofReal_ofNat] using h

lemma lineIntegralTrunc_sub_tendsto_zero {g : ℝ → ℝ} (hg : EvenRealTest g) {c c' : ℝ}
    (hc : 1 < c) (hc' : 1 < c') :
    Tendsto (fun T : ℝ => lineIntegralTrunc g c T - lineIntegralTrunc g c' T)
      atTop (𝓝 0) := by
  have h1 := WeilMP.mellinPerron g hg c hc
  have h2 := WeilMP.mellinPerron g hg c' hc'
  simpa using h1.sub h2

/-! ## The contour shift at `c = 2` and for general `c > 1` -/

lemma contourDefectReal_tendsto_of_explicitFormula31
    (hEF : ExplicitFormula31) {g : ℝ → ℝ} (hg : EvenRealTest g)
    {c : ℝ} (hc : 1 < c) :
    Tendsto (fun T : ℝ => contourDefectReal g c T) atTop (𝓝 0) := by
  have h2 : Tendsto (fun T : ℝ => contourDefectReal g 2 T) atTop (𝓝 0) := by
    have hL : Tendsto (fun T : ℝ => 2 * lineIntegralTrunc g 2 T) atTop
        (𝓝 (2 * ((primeSumGen g / 2 : ℝ) : ℂ))) :=
      (WeilMP.mellinPerron g hg 2 (by norm_num)).const_mul 2
    have hC := tendsto_two_mul_critLineRePartial_complex hg
    have hZ : Tendsto (fun T : ℝ => zeroSide31 g T) atTop
        (𝓝 ((primeSumGen g - archIntegral g : ℝ) : ℂ)) := hEF g hg
    have hBS : Tendsto (fun T : ℝ =>
        (∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ)) atTop (𝓝 0) :=
      WeilBallStrip.ballStripAgreement_of_zeroCounting TargetA.zeroCountingBound g hg
    have hcomb : Tendsto (fun T : ℝ =>
        2 * lineIntegralTrunc g 2 T - 2 * (critLineRePartial g T : ℂ)
          - zeroSide31 g T
          + ((∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ)))
        atTop (𝓝 (2 * ((primeSumGen g / 2 : ℝ) : ℂ) - ((archIntegral g : ℝ) : ℂ)
          - ((primeSumGen g - archIntegral g : ℝ) : ℂ) + 0)) :=
      ((hL.sub hC).sub hZ).add hBS
    have hlim0 : Tendsto (fun T : ℝ =>
        2 * lineIntegralTrunc g 2 T - 2 * (critLineRePartial g T : ℂ)
          - zeroSide31 g T
          + ((∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ)))
        atTop (𝓝 0) := by
      have hval : 2 * ((primeSumGen g / 2 : ℝ) : ℂ) - ((archIntegral g : ℝ) : ℂ)
          - ((primeSumGen g - archIntegral g : ℝ) : ℂ) + 0 = 0 := by
        push_cast
        ring
      rwa [hval] at hcomb
    have hfun : (fun T : ℝ =>
        2 * lineIntegralTrunc g 2 T - 2 * (critLineRePartial g T : ℂ)
          - zeroSide31 g T
          + ((∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ)))
        = fun T : ℝ => 2 * contourDefectReal g 2 T := by
      funext T
      rw [zeroSide31_eq_of_contourDefectReal g hg T]
      ring
    rw [hfun] at hlim0
    have h := hlim0.const_mul (1 / 2 : ℂ)
    simpa [mul_assoc] using h
  have hdiff := lineIntegralTrunc_sub_tendsto_zero hg (c := c) (c' := 2) hc (by norm_num)
  have heq : ∀ T : ℝ, contourDefectReal g c T =
      contourDefectReal g 2 T + (lineIntegralTrunc g c T - lineIntegralTrunc g 2 T) := by
    intro T
    unfold contourDefectReal
    ring
  have hlim : Tendsto (fun T : ℝ => contourDefectReal g 2 T +
      (lineIntegralTrunc g c T - lineIntegralTrunc g 2 T)) atTop (𝓝 0) := by
    simpa using h2.add hdiff
  exact hlim.congr (fun T => (heq T).symm)

lemma contourDefectMult_tendsto_of_explicitFormula31Mult
    (hEF : ExplicitFormula31Mult) {g : ℝ → ℝ} (hg : EvenRealTest g)
    {c : ℝ} (hc : 1 < c) :
    Tendsto (fun T : ℝ => contourDefectMult g c T) atTop (𝓝 0) := by
  have h2 : Tendsto (fun T : ℝ => contourDefectMult g 2 T) atTop (𝓝 0) := by
    have hL : Tendsto (fun T : ℝ => 2 * lineIntegralTrunc g 2 T) atTop
        (𝓝 (2 * ((primeSumGen g / 2 : ℝ) : ℂ))) :=
      (WeilMP.mellinPerron g hg 2 (by norm_num)).const_mul 2
    have hC := tendsto_two_mul_critLineRePartial_complex hg
    have hZ : Tendsto (fun T : ℝ => zeroSide31Mult g T) atTop
        (𝓝 ((primeSumGen g - archIntegral g : ℝ) : ℂ)) := hEF g hg
    have hBS : Tendsto (fun T : ℝ =>
        (∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) -
          (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ)) atTop (𝓝 0) :=
      ballStripAgreementMult_unconditional g hg
    have hcomb : Tendsto (fun T : ℝ =>
        2 * lineIntegralTrunc g 2 T - 2 * (critLineRePartial g T : ℂ)
          - zeroSide31Mult g T
          + ((∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) -
             (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ)))
        atTop (𝓝 (2 * ((primeSumGen g / 2 : ℝ) : ℂ) - ((archIntegral g : ℝ) : ℂ)
          - ((primeSumGen g - archIntegral g : ℝ) : ℂ) + 0)) :=
      ((hL.sub hC).sub hZ).add hBS
    have hlim0 : Tendsto (fun T : ℝ =>
        2 * lineIntegralTrunc g 2 T - 2 * (critLineRePartial g T : ℂ)
          - zeroSide31Mult g T
          + ((∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) -
             (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ)))
        atTop (𝓝 0) := by
      have hval : 2 * ((primeSumGen g / 2 : ℝ) : ℂ) - ((archIntegral g : ℝ) : ℂ)
          - ((primeSumGen g - archIntegral g : ℝ) : ℂ) + 0 = 0 := by
        push_cast
        ring
      rwa [hval] at hcomb
    have hfun : (fun T : ℝ =>
        2 * lineIntegralTrunc g 2 T - 2 * (critLineRePartial g T : ℂ)
          - zeroSide31Mult g T
          + ((∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) -
             (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ)))
        = fun T : ℝ => 2 * contourDefectMult g 2 T := by
      funext T
      rw [zeroSide31Mult_eq_of_contourDefectMult g hg T]
      ring
    rw [hfun] at hlim0
    have h := hlim0.const_mul (1 / 2 : ℂ)
    simpa [mul_assoc] using h
  have hdiff := lineIntegralTrunc_sub_tendsto_zero hg (c := c) (c' := 2) hc (by norm_num)
  have heq : ∀ T : ℝ, contourDefectMult g c T =
      contourDefectMult g 2 T + (lineIntegralTrunc g c T - lineIntegralTrunc g 2 T) := by
    intro T
    unfold contourDefectMult
    ring
  have hlim : Tendsto (fun T : ℝ => contourDefectMult g 2 T +
      (lineIntegralTrunc g c T - lineIntegralTrunc g 2 T)) atTop (𝓝 0) := by
    simpa using h2.add hdiff
  exact hlim.congr (fun T => (heq T).symm)

/-! ## Equivalences between the contour shifts and the explicit formulas -/

/-- **The corrected contour shift is equivalent to the literal explicit formula (3.1).**
(The forward direction is the existing reduction; the converse is the algebraic identity
`zeroSide31_eq_of_contourDefectReal` plus Mellin–Perron and ball/strip agreement.) -/
theorem contourShiftReal_iff_explicitFormula31 :
    ContourShiftReal ↔ WeilEF.ExplicitFormula31 := by
  constructor
  · intro hCS
    exact explicitFormula31_of_zeroCounting_contourReal TargetA.zeroCountingBound hCS
  · intro hEF g hg c hc
    exact contourDefectReal_tendsto_of_explicitFormula31 hEF hg hc

/-- **The multiplicity-corrected contour shift is equivalent to the multiplicity-corrected
explicit formula.** -/
theorem contourShiftMult_iff_explicitFormula31Mult :
    ContourShiftMult ↔ ExplicitFormula31Mult := by
  constructor
  · intro hCM
    exact explicitFormula31Mult_of_multZeroCounting_contourMult
      multZeroCountingBound_unconditional hCM
  · intro hEF g hg c hc
    exact contourDefectMult_tendsto_of_explicitFormula31Mult hEF hg hc

end WeilCritLineRe
