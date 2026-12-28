import RealPartReduction
import ContourShiftRect
import HeightReduction

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilCritLineRe

open WeilEF WeilContour

/-! ## Auxiliary analytic lemmas for the conditional multiplicity-corrected contour shift -/

/-- Polynomial decay of `Φ_g` on the full strip `1/2 ≤ Re s ≤ c` (combining
`norm_Phi_le` on `[1/2,1]` with `exists_Phi_decay_strip` on `[1,c]`). -/
lemma exists_Phi_decay_strip_half {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ c →
      ‖Phi g s‖ ≤ C / (1 + s.im ^ 2) := by
  obtain ⟨C1, hC1nn, hC1⟩ := WeilZeroConv.norm_Phi_le hg
  obtain ⟨C2, hC2nn, hC2⟩ := WeilContourShift.exists_Phi_decay_strip (g := g) hg
    (a := 1) (b := c) (by norm_num)
  refine ⟨max C1 C2, le_max_of_le_left hC1nn, fun s hre1 hrec => ?_⟩
  rcases le_or_gt s.re 1 with hle | hgt
  · exact le_trans (hC1 s (by linarith) hle)
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact le_trans (hC2 s (le_of_lt hgt) hrec)
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Horizontal-edge vanishing on `1/2 ≤ σ ≤ c` from a growth bound on `ζ'/ζ`. -/
lemma tendsto_horizontal_correction_half {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ}
    (hc : 1 < c) (hG : WeilContourShift.HorizontalGrowthBound (1 / 2) c) :
    Tendsto (fun T : ℝ =>
      (∫ x in (1 / 2)..c,
        (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) *
          Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ x in (1 / 2)..c,
        (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
          Phi g ((x : ℂ) + (T : ℂ) * I)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, A, hA, hbound⟩ := hG
  obtain ⟨Cg, hCg, hPhi⟩ := exists_Phi_decay_strip_half (g := g) hg hc
  let M : ℝ := 2 * (c - 1 / 2) * C * Cg
  have hM : 0 ≤ M := by
    have : 0 ≤ c - 1 / 2 := by linarith
    positivity
  have hlim : Tendsto (fun T : ℝ => M * T ^ (A - 2)) atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop (y := 2 - A) (by linarith)).const_mul M
    have hEq : (fun T : ℝ => M * T ^ (-(2 - A))) = fun T : ℝ => M * T ^ (A - 2) := by
      funext T; ring_nf
    rw [hEq] at hpow
    simpa using hpow
  refine squeeze_zero_norm' (a := fun T : ℝ => M * T ^ (A - 2)) ?_ hlim
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
  have hT0 : 0 ≤ T := by linarith
  have hTA : 0 ≤ T ^ A := Real.rpow_nonneg hT0 A
  have hbound_plus := WeilContourShift.norm_horizontal_integral_le (g := g) hg
    (a := 1 / 2) (b := c) (D := C * T ^ A) (Y := T) (Cg := Cg)
    (by linarith) (mul_nonneg hC hTA) hCg hPhi
    (fun σ hσ1 hσ2 => (hbound T hT σ hσ1 hσ2).1)
  have hbound_minus := WeilContourShift.norm_horizontal_integral_le (g := g) hg
    (a := 1 / 2) (b := c) (D := C * T ^ A) (Y := -T) (Cg := Cg)
    (by linarith) (mul_nonneg hC hTA) hCg hPhi
    (fun σ hσ1 hσ2 => by
      have := (hbound T hT σ hσ1 hσ2).2
      simpa using this)
  have hsum : ‖(∫ x in (1 / 2)..c,
        (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) *
          Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ x in (1 / 2)..c,
        (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
          Phi g ((x : ℂ) + (T : ℂ) * I))‖
      ≤ ((c - 1 / 2) * (C * T ^ A) * Cg / (1 + (-T) ^ 2)) +
        ((c - 1 / 2) * (C * T ^ A) * Cg / (1 + T ^ 2)) :=
    le_trans (norm_sub_le _ _) (add_le_add hbound_minus hbound_plus)
  have hle2 : ((c - 1 / 2) * (C * T ^ A) * Cg / (1 + (-T) ^ 2)) +
        ((c - 1 / 2) * (C * T ^ A) * Cg / (1 + T ^ 2))
      = M * (T ^ A / (1 + T ^ 2)) := by
    have hsq : (-T) ^ 2 = T ^ 2 := by ring
    rw [hsq]
    dsimp [M]
    ring
  have hfrac : T ^ A / (1 + T ^ 2) ≤ T ^ (A - 2) := by
    have hposT : 0 < T := by linarith
    have h1 : T ^ A / (1 + T ^ 2) ≤ T ^ A / T ^ 2 := by
      apply div_le_div_of_nonneg_left hTA (by positivity)
      nlinarith [sq_nonneg T]
    have h2 : T ^ A / T ^ 2 = T ^ (A - 2) := by
      rw [← Real.rpow_natCast T 2]
      exact (Real.rpow_sub hposT A 2).symm
    linarith
  calc ‖(∫ x in (1 / 2)..c,
        (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) *
          Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ x in (1 / 2)..c,
        (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
          Phi g ((x : ℂ) + (T : ℂ) * I))‖
      ≤ ((c - 1 / 2) * (C * T ^ A) * Cg / (1 + (-T) ^ 2)) +
        ((c - 1 / 2) * (C * T ^ A) * Cg / (1 + T ^ 2)) := hsum
    _ = M * (T ^ A / (1 + T ^ 2)) := hle2
    _ ≤ M * T ^ (A - 2) := mul_le_mul_of_nonneg_left hfrac hM

lemma integral_conj_interval (f : ℝ → ℂ) (a b : ℝ) :
    ∫ x in a..b, starRingEnd ℂ (f x) = starRingEnd ℂ (∫ x in a..b, f x) := by
  rcases le_total a b with hab | hab
  · rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact integral_conj (μ := volume.restrict (Set.Ioc a b)) (𝕜 := ℂ) (f := f)
  · rw [intervalIntegral.integral_of_ge hab, intervalIntegral.integral_of_ge hab, map_neg]
    have h := integral_conj (μ := volume.restrict (Set.Ioc b a)) (𝕜 := ℂ) (f := f)
    rw [← h]

/-- For `c > 1`, the truncated line integral `lineIntegralTrunc g c T` is real
(conjugation symmetry of the vertical line and `Φ`). -/
lemma lineIntegralTrunc_im_zero {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c)
    (T : ℝ) : (lineIntegralTrunc g c T).im = 0 := by
  set F : ℝ → ℂ := fun t => (-logDeriv riemannZeta ((c : ℂ) + Complex.I * (t : ℂ))) *
    Phi g ((c : ℂ) + Complex.I * (t : ℂ)) with hF_def
  have hζ : ∀ t : ℝ, riemannZeta ((c : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := fun t =>
    riemannZeta_ne_zero_of_one_le_re (by simpa using hc.le)
  have hlog_cont : Continuous (fun t : ℝ => logDeriv riemannZeta ((c : ℂ) + Complex.I * (t : ℂ))) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hz := hζ t
    have hne1 : ((c : ℂ) + Complex.I * (t : ℂ)) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have han : AnalyticAt ℂ riemannZeta ((c : ℂ) + Complex.I * (t : ℂ)) :=
      analyticOn_riemannZeta _ (by simpa using hne1)
    have hlog : AnalyticAt ℂ (logDeriv riemannZeta) ((c : ℂ) + Complex.I * (t : ℂ)) :=
      han.deriv.div han hz
    have hlin : ContinuousAt (fun t : ℝ => (c : ℂ) + Complex.I * (t : ℂ)) t := by fun_prop
    exact hlog.continuousAt.comp (g := logDeriv riemannZeta)
      (f := fun t : ℝ => (c : ℂ) + Complex.I * (t : ℂ)) hlin
  have hF_cont : Continuous F :=
    (hlog_cont.neg).mul ((Phi_differentiable hg).continuous.comp (by fun_prop))
  have hconj : ∀ t : ℝ, F (-t) = starRingEnd ℂ (F t) := by
    intro t
    have hz := hζ t
    have h1 : starRingEnd ℂ (logDeriv riemannZeta ((c : ℂ) + Complex.I * (t : ℂ))) =
        logDeriv riemannZeta ((c : ℂ) + Complex.I * ((-t : ℝ) : ℂ)) := by
      have hc' : starRingEnd ℂ ((c : ℂ) + Complex.I * (t : ℂ)) =
          (c : ℂ) + Complex.I * ((-t : ℝ) : ℂ) := by
        simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
        ring
      rw [← hc']
      exact (WeilContour.logDeriv_riemannZeta_conj hz).symm
    simp only [hF_def, map_mul, map_neg, h1, Phi_conj]
    have hc2 : (c : ℂ) + Complex.I * ((-t : ℝ) : ℂ) = (c : ℂ) + Complex.I * (-(t : ℂ)) := by
      simp
    rw [hc2]
    simp
  have hInt_eq : ∫ t in (-T)..T, F t = ∫ t in (-T)..T, F (-t) := by
    rw [intervalIntegral.integral_comp_neg (f := F) (a := -T) (b := T)]
    simp
  have hconjInt : ∫ t in (-T)..T, F (-t) = starRingEnd ℂ (∫ t in (-T)..T, F t) := by
    have h1 : (fun t : ℝ => F (-t)) = fun t => starRingEnd ℂ (F t) := funext hconj
    rw [h1]
    exact integral_conj_interval F (-T) T
  have hreal : starRingEnd ℂ (∫ t in (-T)..T, F t) = ∫ t in (-T)..T, F t := by
    rw [← hconjInt, hInt_eq]
  have him : (∫ t in (-T)..T, F t).im = 0 := Complex.conj_eq_iff_im.mp hreal
  have hlin : lineIntegralTrunc g c T = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t in (-T)..T, F t := by
    simp only [lineIntegralTrunc, hF_def]
    push_cast
    ring
  rw [hlin]
  simp [Complex.mul_im, him]

end WeilCritLineRe
