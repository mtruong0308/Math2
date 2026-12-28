import PVBridge

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilCritLineRe

open WeilEF WeilContour

/-- Under absence of zeros on the critical line, the literal complex critical-line
truncation `critLinePartial` equals the real-part truncation `critLineRePartial` (the
imaginary part is an odd function integrated symmetrically). -/
lemma critLinePartial_eq_critLineRePartial_cast_of_no_critical_zero
    {g : ℝ → ℝ} (hg : EvenRealTest g)
    (hno : ∀ t : ℝ, riemannZeta (1 / 2 + Complex.I * t) ≠ 0)
    {T : ℝ} (hT : 0 ≤ T) :
    critLinePartial g T = (critLineRePartial g T : ℂ) := by
  set a : ℝ → ℂ := fun t => -logDeriv riemannZeta (1 / 2 + Complex.I * (t : ℂ)) with ha_def
  set φ : ℝ → ℝ := fun t => ∫ u : ℝ, g u * Real.cos (t * u) with hφ_def
  set F : ℝ → ℂ := fun t => a t * Phi g (1 / 2 + Complex.I * (t : ℂ)) with hF_def
  have hΦ : ∀ t : ℝ, Phi g (1 / 2 + Complex.I * (t : ℂ)) = (φ t : ℂ) := fun t =>
    Phi_critical_line hg t
  -- continuity of `a` on the line (no zeros there)
  have ha_cont : Continuous a := by
    rw [continuous_iff_continuousAt]
    intro t
    have hz : riemannZeta (1 / 2 + Complex.I * (t : ℂ)) ≠ 0 := hno t
    have hne1 : (1 / 2 + Complex.I * (t : ℂ)) ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
    have han : AnalyticAt ℂ riemannZeta (1 / 2 + Complex.I * (t : ℂ)) :=
      analyticOn_riemannZeta (1 / 2 + Complex.I * (t : ℂ)) (by simpa using hne1)
    have hderiv : AnalyticAt ℂ (deriv riemannZeta) (1 / 2 + Complex.I * (t : ℂ)) := han.deriv
    have hlog : AnalyticAt ℂ (logDeriv riemannZeta) (1 / 2 + Complex.I * (t : ℂ)) :=
      hderiv.div han hz
    have hlin : ContinuousAt (fun t : ℝ => (1 / 2 : ℂ) + Complex.I * (t : ℂ)) t := by fun_prop
    have hcomp : ContinuousAt (fun t : ℝ => logDeriv riemannZeta (1 / 2 + Complex.I * (t : ℂ))) t :=
      hlog.continuousAt.comp (g := logDeriv riemannZeta)
        (f := fun t : ℝ => (1 / 2 : ℂ) + Complex.I * (t : ℂ)) hlin
    exact hcomp.neg
  have hF_cont : Continuous F := by
    have hΦdiff : Continuous (fun t : ℝ => Phi g (1 / 2 + Complex.I * (t : ℂ))) :=
      (Phi_differentiable hg).continuous.comp (by fun_prop)
    exact ha_cont.mul hΦdiff
  have hF_int : Integrable F (volume.restrict (Set.Ioc (-T) T)) :=
    hF_cont.integrableOn_Ioc
  -- real part identity
  have hRe : ∫ x in (-T)..T, (F x).re = (2 * Real.pi) * critLineRePartial g T := by
    rw [critLineRePartial]
    have hfun : (fun t : ℝ => (F t).re) =
        fun t : ℝ => ((-logDeriv riemannZeta (1 / 2 + Complex.I * t)) *
          Phi g (1 / 2 + Complex.I * t)).re := by
      funext t; simp [hF_def, ha_def]
    rw [hfun]
    field_simp
  -- imaginary part is odd
  have hφ_even : ∀ t : ℝ, φ (-t) = φ t := by
    intro t
    have h1 : Phi g (1 / 2 + Complex.I * ((-t : ℝ) : ℂ)) =
        Phi g (1 / 2 + Complex.I * (t : ℂ)) := by
      simpa only [Complex.ofReal_neg] using Phi_critical_line_neg hg t
    rw [hΦ (-t), hΦ t] at h1
    exact_mod_cast h1
  have hodd : ∀ t : ℝ, (F (-t)).im = - (F t).im := by
    intro t
    have him : (a (-t)).im = - (a t).im := by
      simp only [ha_def]
      simpa only [Complex.ofReal_neg] using
        WeilContour.im_neg_logDeriv_zeta_critical_line_odd t
    simp only [hF_def, hΦ, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add]
    rw [hφ_even t]
    rw [him]
    ring
  have hIm : ∫ x in (-T)..T, (F x).im = 0 := by
    have hneg := intervalIntegral.integral_comp_neg (f := fun x : ℝ => (F x).im)
      (a := -T) (b := T)
    simp only [neg_neg] at hneg
    have hcongr : ∫ x in (-T)..T, (F (-x)).im = ∫ x in (-T)..T, -((F x).im) :=
      intervalIntegral.integral_congr (fun x _ => hodd x)
    rw [hcongr, intervalIntegral.integral_neg] at hneg
    linarith
  -- decompose the complex integral into real and imaginary parts
  have hdecomp : (∫ x in (-T)..T, F x) =
      ((∫ x in (-T)..T, (F x).re : ℝ) : ℂ) +
        ((∫ x in (-T)..T, (F x).im : ℝ) : ℂ) * Complex.I := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    exact (setIntegral_re_add_im (μ := volume) (i := Set.Ioc (-T) T) hF_int).symm
  -- finally unfold and compute
  unfold critLinePartial
  have hcast : ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ x in (-T)..T, F x) =
      (critLineRePartial g T : ℂ) := by
    rw [hdecomp, hRe, hIm]
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_mul]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
  simpa only [hF_def, ha_def, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_one] using hcast

/-- Under absence of critical-line zeros, the literal contour shift `ContourShiftStrip`
is equivalent to the corrected contour shift `ContourShiftReal`. -/
theorem contourShiftStrip_iff_contourShiftReal_of_no_critical_zero
    (hno : ∀ t : ℝ, riemannZeta (1 / 2 + Complex.I * t) ≠ 0) :
    ContourShiftStrip ↔ ContourShiftReal := by
  unfold ContourShiftStrip ContourShiftReal
  constructor
  · intro h g hg c hc
    have h' := h g hg c hc
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [critLinePartial_eq_critLineRePartial_cast_of_no_critical_zero hg hno hT]
  · intro h g hg c hc
    have h' := h g hg c hc
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [critLinePartial_eq_critLineRePartial_cast_of_no_critical_zero hg hno hT]

/-- Under absence of critical-line zeros, the literal contour shift is equivalent to the
explicit formula. -/
theorem contourShiftStrip_iff_explicitFormula31_of_no_critical_zero
    (hno : ∀ t : ℝ, riemannZeta (1 / 2 + Complex.I * t) ≠ 0) :
    ContourShiftStrip ↔ WeilEF.ExplicitFormula31 :=
  (contourShiftStrip_iff_contourShiftReal_of_no_critical_zero hno).trans
    contourShiftReal_iff_explicitFormula31

/-- Under simplicity of zeros, the literal and multiplicity-corrected contour shifts are
the same statement. -/
theorem contourShiftReal_iff_contourShiftMult_of_simple (hS : SimpleNontrivialZeros) :
    ContourShiftReal ↔ ContourShiftMult := by
  constructor
  · intro h g hg c hc
    have h' := h g hg c hc
    refine h'.congr (fun T => ?_)
    have hsum : (∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) =
        ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ := by
      refine Finset.sum_congr rfl ?_
      intro ρ hρ
      have hN : WeilEF.NontrivialZero ρ := (mem_stripSet.mp hρ).2
      have hm : zeroMult ρ = 1 := by
        simp [zeroMult, hS ρ hN]
      rw [hm, one_mul]
    rw [hsum]
  · intro h
    exact contourShiftReal_of_mult hS h

end WeilCritLineRe
