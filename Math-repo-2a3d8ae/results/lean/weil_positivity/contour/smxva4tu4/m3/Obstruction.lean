import Equivalence
import GeneralStripWeight

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilCritLineRe

open WeilEF WeilContour

/-! ## The weighted multiplicity defect and the obstruction to `ContourShiftReal` -/

/-- The weighted multiplicity defect of the strip zero sum vanishes at every even
real test function.  This is the exact analytic missing ingredient which separates
`ContourShiftMult` from `ContourShiftReal`. -/
def StripMultDefectVanishes : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g →
    Tendsto (fun T : ℝ => stripMultDefect g T) atTop (𝓝 0)

/-- Any two of `ContourShiftReal`, `ContourShiftMult`, `StripMultDefectVanishes`
imply the third. -/
theorem contourShiftMult_of_contourReal_of_defect
    (hCS : ContourShiftReal) (hD : StripMultDefectVanishes) : ContourShiftMult := by
  intro g hg c hc
  have hR := hCS g hg c hc
  have hDg := hD g hg
  have hsum : Tendsto (fun T : ℝ => contourDefectReal g c T + stripMultDefect g T)
      atTop (𝓝 (0 + 0)) := hR.add hDg
  have hfun : (fun T : ℝ => contourDefectReal g c T + stripMultDefect g T) =
      fun T : ℝ => contourDefectMult g c T := by
    funext T
    exact (contourDefectMult_eq_contourDefectReal_add_defect g c T).symm
  rw [hfun] at hsum
  simpa [contourDefectMult] using hsum

theorem contourShiftReal_of_contourMult_of_defect
    (hCM : ContourShiftMult) (hD : StripMultDefectVanishes) : ContourShiftReal := by
  intro g hg c hc
  have hM := hCM g hg c hc
  have hDg := hD g hg
  have hsub : Tendsto (fun T : ℝ => contourDefectMult g c T - stripMultDefect g T)
      atTop (𝓝 (0 - 0)) := hM.sub hDg
  have hfun : (fun T : ℝ => contourDefectMult g c T - stripMultDefect g T) =
      fun T : ℝ => contourDefectReal g c T := by
    funext T
    rw [contourDefectMult_eq_contourDefectReal_add_defect]
    ring
  rw [hfun] at hsub
  simpa [contourDefectReal] using hsub

theorem stripMultDefectVanishes_of_contourReal_of_contourMult
    (hCS : ContourShiftReal) (hCM : ContourShiftMult) : StripMultDefectVanishes := by
  intro g hg
  have hR := hCS g hg 2 (by norm_num)
  have hM := hCM g hg 2 (by norm_num)
  have hsub : Tendsto (fun T : ℝ => contourDefectMult g 2 T - contourDefectReal g 2 T)
      atTop (𝓝 (0 - 0)) := hM.sub hR
  have hfun : (fun T : ℝ => contourDefectMult g 2 T - contourDefectReal g 2 T) =
      fun T : ℝ => stripMultDefect g T := by
    funext T
    rw [contourDefectMult_eq_contourDefectReal_add_defect]
    ring
  rw [hfun] at hsub
  simpa using hsub

/-- Step 2: the weighted strip defect is half the weighted strip multiplicity sum minus
half the plain strip sum. -/
lemma stripMultDefect_eq_half (g : ℝ → ℝ) (hg : EvenRealTest g) (T : ℝ) :
    stripMultDefect g T =
      (1 / 2) * ((∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) -
                 (∑ ρ ∈ stripSet T, Phi g ρ)) := by
  have h := sum_strip_weighted_of_one_sub_invariant (T := T)
    (w := fun ρ : ℂ => zeroMult ρ - 1)
    (by
      intro ρ hρ
      have hnt : NontrivialZero ρ := (mem_stripSet.mp hρ).2
      unfold zeroMult
      rw [analyticOrderNatAt_riemannZeta_one_sub hnt])
    g hg
  simp only [stripMultDefect]
  rw [h, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro ρ _
  ring

/-- Step 3: the weighted strip defect equals half the ball multiplicity defect up to
`o(1)` (ball/strip agreement for both the weighted and the plain zero sums). -/
lemma stripMultDefect_sub_half_ballMultDefect_tendsto_zero
    {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Tendsto (fun T : ℝ => stripMultDefect g T - (1 / 2) * ballMultDefect g T)
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℝ =>
      (∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) -
        (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ)) atTop (𝓝 0) :=
    ballStripAgreementMult_unconditional g hg
  have h2 : Tendsto (fun T : ℝ =>
      (∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ)) atTop (𝓝 0) :=
    ballStripAgreement_unconditional g hg
  have h3 : Tendsto (fun T : ℝ =>
      ((∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) -
        (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ)) -
      ((∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ)))
      atTop (𝓝 0) := by
    simpa using h1.sub h2
  have h4 := h3.const_mul (1 / 2 : ℂ)
  have hfun : (fun T : ℝ => (1 / 2 : ℂ) *
      (((∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) -
        (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ)) -
      ((∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ))))
      = fun T : ℝ => stripMultDefect g T - (1 / 2) * ballMultDefect g T := by
    funext T
    have hB : (∑ ρ ∈ zeroSet T, (zeroMult ρ - 1) * Phi g ρ) =
        (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ) -
          (∑ ρ ∈ zeroSet T, Phi g ρ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro ρ _
      ring
    rw [stripMultDefect_eq_half g hg T]
    simp only [ballMultDefect]
    rw [hB]
    ring
  rw [hfun] at h4
  simpa using h4

lemma ballMultDefect_eq_weilAudit (g : ℝ → ℝ) (T : ℝ) :
    ballMultDefect g T = WeilAudit.multiplicityDefect g T := rfl

lemma stripMultDefectVanishes_of_simple (hS : SimpleNontrivialZeros) :
    StripMultDefectVanishes := by
  intro g hg
  have hzero : ∀ T : ℝ, stripMultDefect g T = 0 := by
    intro T
    refine Finset.sum_eq_zero ?_
    intro ρ hρ
    have hN : WeilEF.NontrivialZero ρ := (mem_stripSet.mp hρ).2
    have hm : zeroMult ρ = 1 := by simp [zeroMult, hS ρ hN]
    rw [hm]
    ring
  have hfun : (fun T : ℝ => stripMultDefect g T) = fun _ : ℝ => (0 : ℂ) :=
    funext hzero
  rw [hfun]
  exact tendsto_const_nhds

/-- **Under RH the weighted multiplicity defect vanishes exactly when all nontrivial
zeros are simple.**  (The non-trivial direction uses the `convSelf f` positivity of the
previous round: a multiple zero on the critical line produces a positive defect.) -/
theorem stripMultDefectVanishes_iff_simple_of_RH (hRH : RiemannHypothesis) :
    StripMultDefectVanishes ↔ SimpleNontrivialZeros := by
  constructor
  · intro hD
    by_contra hns
    unfold SimpleNontrivialZeros at hns
    push Not at hns
    obtain ⟨ρ0, hρ0, hne⟩ := hns
    have hpos : 0 < analyticOrderNatAt riemannZeta ρ0 := by
      simpa [WeilAudit.zetaZeroMult] using WeilAudit.zetaZeroMult_pos hρ0
    have hmul : 2 ≤ analyticOrderNatAt riemannZeta ρ0 := by omega
    have hre : ρ0.re = 1 / 2 := hRH ρ0 hρ0.1 hρ0.2.2 hρ0.2.1
    have hρ0eq : ρ0 = 1 / 2 + Complex.I * (ρ0.im : ℂ) := by
      calc ρ0 = (ρ0.re : ℂ) + (ρ0.im : ℂ) * Complex.I := (Complex.re_add_im ρ0).symm
        _ = (1 / 2 : ℂ) + Complex.I * (ρ0.im : ℂ) := by rw [hre]; push_cast; ring
    obtain ⟨f, hf, hΦf⟩ := WeilAudit.exists_Phi_ne_zero_critical_line ρ0.im
    have hΦ : Phi f ρ0 ≠ 0 := by rwa [hρ0eq]
    have hg : EvenRealTest (convSelf f) := convSelf_evenRealTest hf
    have hDg := hD (convSelf f) hg
    have hdiff := stripMultDefect_sub_half_ballMultDefect_tendsto_zero
      (g := convSelf f) hg
    have hhalf : Tendsto (fun T : ℝ => (1 / 2 : ℂ) * ballMultDefect (convSelf f) T)
        atTop (𝓝 0) := by
      have h := hDg.sub hdiff
      have hfun : (fun T : ℝ => stripMultDefect (convSelf f) T -
          (stripMultDefect (convSelf f) T - (1 / 2) * ballMultDefect (convSelf f) T)) =
          fun T : ℝ => (1 / 2 : ℂ) * ballMultDefect (convSelf f) T := by
        funext T
        ring
      rw [hfun] at h
      simpa using h
    have hball : Tendsto (fun T : ℝ => ballMultDefect (convSelf f) T) atTop (𝓝 0) := by
      have h := hhalf.const_mul (2 : ℂ)
      simpa [mul_assoc] using h
    have hball' : Tendsto (fun T : ℝ => WeilAudit.multiplicityDefect (convSelf f) T)
        atTop (𝓝 0) := by
      simpa [ballMultDefect_eq_weilAudit] using hball
    exact WeilAudit.not_tendsto_multiplicityDefect_convSelf_of_RH hRH hρ0 hmul hf hΦ hball'
  · intro hS
    exact stripMultDefectVanishes_of_simple hS

theorem contourShiftReal_iff_contourMult_of_simple (hS : SimpleNontrivialZeros) :
    ContourShiftReal ↔ ContourShiftMult :=
  ⟨fun hCS => contourShiftMult_of_contourReal_of_defect hCS
      (stripMultDefectVanishes_of_simple hS),
   fun hCM => contourShiftReal_of_contourMult_of_defect hCM
      (stripMultDefectVanishes_of_simple hS)⟩

theorem contourShiftReal_iff_contourMult_of_defect (hD : StripMultDefectVanishes) :
    ContourShiftReal ↔ ContourShiftMult := by
  constructor
  · intro hCS
    exact contourShiftMult_of_contourReal_of_defect hCS hD
  · intro hCM
    exact contourShiftReal_of_contourMult_of_defect hCM hD

/-! ## Simplicity only on the closed right half-plane -/

/-- Only zeros with `Re ρ ≥ 1/2` carry nonzero residue weight in `ContourShiftReal`. -/
def SimpleOnRight : Prop :=
  ∀ ρ : ℂ, WeilEF.NontrivialZero ρ → 1 / 2 ≤ ρ.re →
    analyticOrderNatAt riemannZeta ρ = 1

lemma simpleNontrivialZeros_of_simpleOnRight (h : SimpleOnRight) :
    SimpleNontrivialZeros := by
  intro ρ hρ
  by_cases hre : 1 / 2 ≤ ρ.re
  · exact h ρ hρ hre
  · push Not at hre
    have h1 : WeilEF.NontrivialZero (1 - ρ) := hρ.one_sub
    have h2 : 1 / 2 ≤ (1 - ρ).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith
    have h3 := h (1 - ρ) h1 h2
    rwa [analyticOrderNatAt_riemannZeta_one_sub hρ] at h3

theorem simpleOnRight_of_simpleNontrivialZeros (h : SimpleNontrivialZeros) :
    SimpleOnRight :=
  fun ρ hρ _ => h ρ hρ

theorem simpleOnRight_iff_simpleNontrivialZeros :
    SimpleOnRight ↔ SimpleNontrivialZeros :=
  ⟨simpleNontrivialZeros_of_simpleOnRight, simpleOnRight_of_simpleNontrivialZeros⟩

theorem contourShiftReal_of_mult_of_simpleOnRight (hS : SimpleOnRight)
    (h : ContourShiftMult) : ContourShiftReal :=
  contourShiftReal_of_mult (simpleNontrivialZeros_of_simpleOnRight hS) h

/-! ## The multiplicity audit transported to the contour shift -/

lemma explicitFormula31Mult_weilAudit_iff :
    ExplicitFormula31Mult ↔ WeilAudit.ExplicitFormula31Mult := by
  constructor
  · intro h g hg
    simpa [ExplicitFormula31Mult, zeroSide31Mult, WeilAudit.ExplicitFormula31Mult,
      WeilAudit.zeroSide31Mult, zeroMult, WeilAudit.zetaZeroMult] using h g hg
  · intro h g hg
    simpa [ExplicitFormula31Mult, zeroSide31Mult, WeilAudit.ExplicitFormula31Mult,
      WeilAudit.zeroSide31Mult, zeroMult, WeilAudit.zetaZeroMult] using h g hg

lemma simpleNontrivialZeros_iff_weilAudit :
    SimpleNontrivialZeros ↔ WeilAudit.SimpleNontrivialZeros := by
  unfold SimpleNontrivialZeros WeilAudit.SimpleNontrivialZeros WeilAudit.zetaZeroMult
  rfl

/-- **The exact obstruction**: `ContourShiftReal` together with the multiplicity-corrected
`ContourShiftMult` forces all nontrivial zeros of `ζ` to be simple (under RH). -/
theorem simpleNontrivialZeros_of_contourReal_of_contourMult_of_RH
    (hCS : ContourShiftReal) (hCM : ContourShiftMult) (hRH : RiemannHypothesis) :
    SimpleNontrivialZeros := by
  have hEF : WeilEF.ExplicitFormula31 := contourShiftReal_iff_explicitFormula31.mp hCS
  have hEFM : ExplicitFormula31Mult := contourShiftMult_iff_explicitFormula31Mult.mp hCM
  have hEFM' : WeilAudit.ExplicitFormula31Mult := explicitFormula31Mult_weilAudit_iff.mp hEFM
  exact simpleNontrivialZeros_iff_weilAudit.mpr
    (WeilAudit.simple_zeros_of_explicitFormula31_of_mult_of_RH hEFM' hEF hRH)

/-- **Under RH and the multiplicity-corrected contour shift, the corrected contour
shift is equivalent to simplicity of all nontrivial zeros of `ζ`.**  Hence
`ContourShiftReal` cannot be proved unconditionally without proving that all zeros of
`ζ` are simple (under RH). -/
theorem contourShiftReal_iff_simpleNontrivialZeros_of_contourMult_of_RH
    (hCM : ContourShiftMult) (hRH : RiemannHypothesis) :
    ContourShiftReal ↔ SimpleNontrivialZeros := by
  constructor
  · intro hCS
    exact simpleNontrivialZeros_of_contourReal_of_contourMult_of_RH hCS hCM hRH
  · intro hS
    exact contourShiftReal_of_mult hS hCM

/-- **Refutation of `ContourShiftReal` from a hypothetical multiple zero**:
under RH, given `ContourShiftMult`, a zero of multiplicity at least `2` refutes
the literal distinct-zero contour shift. -/
theorem not_contourShiftReal_of_multipleZero_of_RH
    (hCM : ContourShiftMult) (hRH : RiemannHypothesis) {ρ0 : ℂ}
    (hρ0 : WeilEF.NontrivialZero ρ0)
    (hmul : 2 ≤ analyticOrderNatAt riemannZeta ρ0) :
    ¬ ContourShiftReal := by
  intro hCS
  have hS := simpleNontrivialZeros_of_contourReal_of_contourMult_of_RH hCS hCM hRH
  have h1 := hS ρ0 hρ0
  omega

/-! ## Refinements: normal forms and simplicity on the right half-plane -/

theorem contourShiftReal_iff_explicitFormula :
    ContourShiftReal ↔ WeilEF.ExplicitFormula :=
  contourShiftReal_iff_explicitFormula31.trans WeilEF.explicitFormula31_iff

theorem contourShiftMult_iff_explicitFormulaMult :
    ContourShiftMult ↔ ExplicitFormulaMult :=
  contourShiftMult_iff_explicitFormula31Mult.trans explicitFormula31Mult_iff

/-- Under simplicity of the zeros with `Re ρ ≥ 1/2`, the multiplicity-weighted strip
sum equals the distinct-zero strip sum (terms with `Re ρ < 1/2` have zero residue
weight). -/
lemma sum_strip_eq_of_simpleOnRight {g : ℝ → ℝ} (hS : SimpleOnRight) (T : ℝ) :
    ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ =
      ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ := by
  refine Finset.sum_congr rfl ?_
  intro ρ hρ
  have hnt : WeilEF.NontrivialZero ρ := (mem_stripSet.mp hρ).2
  by_cases hlt : 1 / 2 < ρ.re
  · have hm : zeroMult ρ = 1 := by simp [zeroMult, hS ρ hnt hlt.le]
    rw [hm, one_mul]
  · by_cases heq : ρ.re = 1 / 2
    · have hm : zeroMult ρ = 1 := by simp [zeroMult, hS ρ hnt heq.ge]
      rw [hm, one_mul]
    · have hw : zeroWeight ρ = 0 := by
        rw [zeroWeight, if_neg hlt, if_neg heq]
      rw [hw]
      ring

theorem contourDefectMult_eq_contourDefectReal_of_simpleOnRight {g : ℝ → ℝ}
    (hS : SimpleOnRight) (c T : ℝ) :
    contourDefectMult g c T = contourDefectReal g c T := by
  unfold contourDefectMult contourDefectReal
  rw [sum_strip_eq_of_simpleOnRight hS T]

theorem contourShiftReal_iff_contourMult_of_simpleOnRight (hS : SimpleOnRight) :
    ContourShiftReal ↔ ContourShiftMult := by
  constructor
  · intro hCS g hg c hc
    have h := hCS g hg c hc
    refine h.congr (fun T => ?_)
    exact (contourDefectMult_eq_contourDefectReal_of_simpleOnRight hS c T).symm
  · intro hCM g hg c hc
    have h := hCM g hg c hc
    refine h.congr (fun T => ?_)
    exact contourDefectMult_eq_contourDefectReal_of_simpleOnRight hS c T

/-- Given the literal explicit formula (3.1), vanishing of the weighted multiplicity
defect is equivalent to the multiplicity-corrected explicit formula. -/
theorem stripMultDefectVanishes_iff_of_explicitFormula31
    (hEF : WeilEF.ExplicitFormula31) :
    StripMultDefectVanishes ↔ ExplicitFormula31Mult := by
  have hCS : ContourShiftReal := contourShiftReal_iff_explicitFormula31.mpr hEF
  constructor
  · intro hD
    exact contourShiftMult_iff_explicitFormula31Mult.mp
      (contourShiftMult_of_contourReal_of_defect hCS hD)
  · intro hEFM
    exact stripMultDefectVanishes_of_contourReal_of_contourMult hCS
      (contourShiftMult_iff_explicitFormula31Mult.mpr hEFM)

/-- **Summary of the equivalence/obstruction analysis.** -/
theorem master_equivalences :
    (ContourShiftReal ↔ WeilEF.ExplicitFormula31) ∧
    (ContourShiftMult ↔ ExplicitFormula31Mult) ∧
    (SimpleNontrivialZeros → (ContourShiftReal ↔ ContourShiftMult)) ∧
    (RiemannHypothesis → ContourShiftMult →
      (ContourShiftReal ↔ SimpleNontrivialZeros)) :=
  ⟨contourShiftReal_iff_explicitFormula31,
   contourShiftMult_iff_explicitFormula31Mult,
   contourShiftReal_iff_contourMult_of_simple,
   fun hRH hCM => contourShiftReal_iff_simpleNontrivialZeros_of_contourMult_of_RH hCM hRH⟩

/-! ## Only the single line `Re s = 2` is needed -/

theorem contourShiftReal_iff_at_two :
    ContourShiftReal ↔ ∀ g : ℝ → ℝ, EvenRealTest g →
      Tendsto (fun T : ℝ => contourDefectReal g 2 T) atTop (𝓝 0) := by
  constructor
  · intro h g hg
    exact h g hg 2 (by norm_num)
  · intro h g hg c hc
    have h2 := h g hg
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

theorem contourShiftMult_iff_at_two :
    ContourShiftMult ↔ ∀ g : ℝ → ℝ, EvenRealTest g →
      Tendsto (fun T : ℝ => contourDefectMult g 2 T) atTop (𝓝 0) := by
  constructor
  · intro h g hg
    exact h g hg 2 (by norm_num)
  · intro h g hg c hc
    have h2 := h g hg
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

end WeilCritLineRe



