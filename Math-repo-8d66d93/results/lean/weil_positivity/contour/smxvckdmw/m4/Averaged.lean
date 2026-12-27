import BoundaryFromM8
import HorizontalEdge

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators ENNReal

open Classical

namespace WeilAveraged

open WeilEF WeilContour WeilCritLineRe

/-! ## Fixed-height identity without the growth hypothesis -/

/-- **Fixed-height real identity** (growth-free form): for a non-exceptional height `T > 0`,
the real part of the multiplicity-corrected contour-shift error equals minus the real part
of the horizontal correction `hcorrHalf`. -/
lemma contourErrMult_re_eq_neg_hcorr
    (hB : CriticalLineBoundaryLimit)
    {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c) {T : ℝ} (hT : 0 < T)
    (hTgood : ¬ WeilHeight.ExceptionalHeight T) :
    (WeilHeight.contourErrMult g c T).re = -(hcorrHalf g c T).re := by
  set S := stripSet T
  set A := S.filter (fun ρ : ℂ => 1 / 2 < ρ.re)
  set C := S.filter (fun ρ : ℂ => ρ.re = 1 / 2)
  obtain ⟨δ, hδpos, hδ⟩ := exists_gap_stripSet T
  let δ' : ℝ := min δ (1 / 2)
  have hδ'pos : 0 < δ' := lt_min hδpos (by norm_num)
  have hpw : ∀ ε : ℝ, 0 < ε → ε < δ' →
      (lineIntegralTrunc g c T).re - (lineIntegralTrunc g (1 / 2 + ε) T).re =
        (Phi g 1).re - (∑ ρ ∈ A, zeroMult ρ * Phi g ρ).re
          - (hcorrAt g (1 / 2 + ε) c T).re := by
    intro ε hε0 hεδ'
    have hε1 : ε < 1 / 2 := lt_of_lt_of_le hεδ' (min_le_right _ _)
    have hεδ : ∀ ρ ∈ stripSet T, 1 / 2 < ρ.re → 1 / 2 + ε < ρ.re := by
      intro ρ hρ hgt
      have h := hδ ρ hρ hgt
      have hle : ε < δ := lt_of_lt_of_le hεδ' (min_le_left _ _)
      linarith
    have hbound : ∀ ρ ∈ RectTest.closedRect (1 / 2 + ε) c T,
        (ρ.re = 1 / 2 + ε ∨ ρ.re = c ∨ ρ.im = -T ∨ ρ.im = T) → riemannZeta ρ ≠ 0 := fun ρ hρ hb => zeta_ne_zero_closedRect_boundary hc hT hTgood hε0 hε1 hεδ hρ hb
    have hrect := WeilContourShift.contour_identity_rect (g := g) hg
      (a := 1 / 2 + ε) (b := c) (T := T) (by linarith) (by linarith) hc hT hbound
    have hsum : (∑ ρ ∈ WeilContourShift.rectZeros (1 / 2 + ε) c T,
        ((WeilContourShift.zeroMult ρ : ℕ) : ℂ) * Phi g ρ) =
        ∑ ρ ∈ A, zeroMult ρ * Phi g ρ := by
      rw [rectZeros_eq_gtZeros hc hT hTgood hε0 hε1 hεδ]
      refine Finset.sum_congr rfl ?_
      intro ρ hρ
      simp [WeilContourShift.zeroMult, zeroMult]
    rw [hsum] at hrect
    have hre := congrArg Complex.re hrect
    simpa only [hcorrAt, Complex.sub_re, Complex.ofReal_re] using hre
  have hshift : Tendsto (fun ε : ℝ => (1 / 2 : ℝ) + ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (1 / 2 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun ε : ℝ => (1 / 2 : ℝ) + ε) 0 := by fun_prop
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      show (1 / 2 : ℝ) < 1 / 2 + ε
      linarith [show (0 : ℝ) < ε from hε]
  have hBlim := hB g hg T hT hTgood
  have hcorrlim := (tendsto_hcorrAt hg hc hT hTgood).comp hshift
  have hcorrRe : Tendsto (fun ε : ℝ => (hcorrAt g (1 / 2 + ε) c T).re)
      (𝓝[>] (0 : ℝ)) (𝓝 ((hcorrHalf g c T).re)) :=
    (Complex.continuous_re.tendsto _).comp hcorrlim
  have hLHS : Tendsto (fun ε : ℝ =>
      (lineIntegralTrunc g c T).re - (lineIntegralTrunc g (1 / 2 + ε) T).re)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((lineIntegralTrunc g c T).re
        - (critLineRePartial g T
          - (1 / 2) * (∑ ρ ∈ C, zeroMult ρ * Phi g ρ).re))) :=
    tendsto_const_nhds.sub hBlim
  have hRHS : Tendsto (fun ε : ℝ =>
      (Phi g 1).re - (∑ ρ ∈ A, zeroMult ρ * Phi g ρ).re
        - (hcorrAt g (1 / 2 + ε) c T).re)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((Phi g 1).re - (∑ ρ ∈ A, zeroMult ρ * Phi g ρ).re
        - (hcorrHalf g c T).re)) :=
    (tendsto_const_nhds.sub tendsto_const_nhds).sub hcorrRe
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < δ' := by
    have hball : Metric.ball (0 : ℝ) δ' ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hδ'pos
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with ε hε hgt
    have hgt' : (0 : ℝ) < ε := hgt
    refine ⟨hgt', ?_⟩
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hgt'] using hε
  have hEqLim : (lineIntegralTrunc g c T).re
        - (critLineRePartial g T
          - (1 / 2) * (∑ ρ ∈ C, zeroMult ρ * Phi g ρ).re) =
      (Phi g 1).re - (∑ ρ ∈ A, zeroMult ρ * Phi g ρ).re
        - (hcorrHalf g c T).re := by
    apply tendsto_nhds_unique hLHS
    refine hRHS.congr' ?_
    filter_upwards [hev] with ε hε
    exact (hpw ε hε.1 hε.2).symm
  have hw := sum_strip_weighted_eq_gt_add_half_crit g hg T
  unfold WeilHeight.contourErrMult
  have hsumre : (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ).re =
      (Phi g 1).re - ((∑ ρ ∈ A, zeroMult ρ * Phi g ρ).re
        + (1 / 2) * (∑ ρ ∈ C, zeroMult ρ * Phi g ρ).re) := by
    rw [Complex.sub_re, hw, Complex.add_re, Complex.mul_re]
    norm_num
    dsimp only [A, C, S]
  have hsumre' : (Phi g 1).re -
        (∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ).re =
      (Phi g 1).re - ((∑ ρ ∈ A, zeroMult ρ * Phi g ρ).re
        + (1 / 2) * (∑ ρ ∈ C, zeroMult ρ * Phi g ρ).re) := by
    rw [← Complex.sub_re, hsumre]
  simp only [Complex.sub_re, Complex.ofReal_re]
  rw [hsumre']
  linarith [hEqLim]

/-- The multiplicity-corrected contour shift error is real for even real test functions. -/
lemma contourErrMult_im_zero {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c) (T : ℝ) :
    (WeilHeight.contourErrMult g c T).im = 0 := by
  unfold WeilHeight.contourErrMult
  have hL := lineIntegralTrunc_im_zero hg hc T
  have hsum : (∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ).im = 0 :=
    Complex.conj_eq_iff_im.mp (sum_strip_mult_conj g T)
  have hPhi : (Phi g 1).im = 0 := Phi_one_im g
  simp [Complex.sub_im, Complex.ofReal_im, hL, hsum, hPhi]

end WeilAveraged

namespace WeilAveraged

open WeilEF WeilContour WeilCritLineRe

/-- Quantitative approximate Lipschitz bound in the height variable for `contourErrMult`:
uniformly for `T, T' ≥ 2` with `|T - T'| ≤ 1`, the error changes by at most
`K |T - T'| + KZ · (T+3) log(T+3) / (1 + (T-2)^2)`. -/
lemma exists_contourErrMult_approx_lipschitz {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ}
    (hc : 1 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ KZ : ℝ, 0 ≤ KZ ∧
      ∀ T T' : ℝ, 2 ≤ T → 2 ≤ T' → |T - T'| ≤ 1 →
        ‖WeilHeight.contourErrMult g c T - WeilHeight.contourErrMult g c T'‖ ≤
          K * |T - T'| + KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)) := by
  obtain ⟨KF, hKFnn, hKF⟩ := WeilHeight.exists_lineIntegralTrunc_lipschitz hg hc
  obtain ⟨KC, hKCnn, hKC⟩ := WeilHeight.exists_critLineRePartial_lipschitz hg
  obtain ⟨KZ, hKZnn, hKZ⟩ := WeilHeight.norm_strip_mult_sub_le hg
  refine ⟨KF + KC + 1, by positivity, KZ, hKZnn, fun T T' hT hT' hd => ?_⟩
  have hEeq : WeilHeight.contourErrMult g c T - WeilHeight.contourErrMult g c T' =
      (lineIntegralTrunc g c T - lineIntegralTrunc g c T')
        + ((∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
            (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ))
        - ((critLineRePartial g T : ℂ) - (critLineRePartial g T' : ℂ)) := by
    simp only [WeilHeight.contourErrMult]; ring
  have hbF : ‖lineIntegralTrunc g c T - lineIntegralTrunc g c T'‖ ≤ KF * |T - T'| := hKF T T'
  have hbC : ‖(critLineRePartial g T : ℂ) - (critLineRePartial g T' : ℂ)‖ ≤ KC * |T - T'| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hKC T T'
  have hbZ : ‖(∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
      (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ)‖ ≤
      KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)) := by
    have h := hKZ T T' hT hT' hd
    have hstep : (T + 3) * Real.log (T + 3) / (1 + (T - 1) ^ 2) ≤
        (T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2) := by
      apply div_le_div_of_nonneg_left
        (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) (by positivity)
      nlinarith
    have h' : KZ * (T + 3) * Real.log (T + 3) / (1 + (T - 1) ^ 2) =
        KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 1) ^ 2)) := by ring
    rw [h'] at h
    exact le_trans h (mul_le_mul_of_nonneg_left hstep hKZnn)
  have hnorm : ‖(lineIntegralTrunc g c T - lineIntegralTrunc g c T')
        + ((∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
            (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ))
        - ((critLineRePartial g T : ℂ) - (critLineRePartial g T' : ℂ))‖ ≤
      KF * |T - T'| + KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)) +
        KC * |T - T'| := by
    have h1 := norm_sub_le ((lineIntegralTrunc g c T - lineIntegralTrunc g c T')
        + ((∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
            (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ)))
        ((critLineRePartial g T : ℂ) - (critLineRePartial g T' : ℂ))
    have h2 := norm_add_le (lineIntegralTrunc g c T - lineIntegralTrunc g c T')
        ((∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
            (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ))
    linarith
  rw [hEeq]
  calc ‖(lineIntegralTrunc g c T - lineIntegralTrunc g c T')
        + ((∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
            (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ))
        - ((critLineRePartial g T : ℂ) - (critLineRePartial g T' : ℂ))‖
      ≤ KF * |T - T'| + KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)) +
          KC * |T - T'| := hnorm
    _ ≤ (KF + KC + 1) * |T - T'| + KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)) := by
        nlinarith [abs_nonneg (T - T')]

end WeilAveraged

namespace WeilAveraged

open WeilEF WeilContour WeilCritLineRe

/-- Continuity of `ζ'/ζ` on a horizontal segment whenever `ζ` does not vanish there
(and the segment avoids the pole `s = 1`). -/
lemma continuousOn_logDeriv_horizontal {a b Y : ℝ} (hY : Y ≠ 0)
    (hno : ∀ x ∈ Set.Icc a b, riemannZeta ((x : ℂ) + (Y : ℂ) * I) ≠ 0) :
    ContinuousOn (fun x : ℝ => logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I))
      (Set.Icc a b) := by
  intro x hx
  set z : ℂ := (x : ℂ) + (Y : ℂ) * I
  have hz : riemannZeta z ≠ 0 := hno x hx
  have hne1 : z ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    simp [z] at this
    exact hY this
  have han : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z (by simpa using hne1)
  have hlog : AnalyticAt ℂ (logDeriv riemannZeta) z := by
    change AnalyticAt ℂ (fun w => deriv riemannZeta w / riemannZeta w) z
    exact han.deriv.div han hz
  have hlin : ContinuousAt (fun x : ℝ => (x : ℂ) + (Y : ℂ) * I) x := by fun_prop
  have hcomp : ContinuousAt (fun x : ℝ => logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I)) x :=
    ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + (Y : ℂ) * I)
      (g := logDeriv riemannZeta) hlog.continuousAt hlin
  exact hcomp.continuousWithinAt

/-- Integrated horizontal-edge bound: if `ζ` has no zero on the horizontal segment
`a ≤ Re s ≤ b`, `Im s = Y`, then the horizontal integral of `(-ζ'/ζ) Φ_g` is bounded by
`(Cg/(1+Y²)) ∫ ‖ζ'/ζ‖` where `‖Φ_g‖ ≤ Cg/(1+Im²)`. -/
lemma norm_horizontal_integral_le_integral_good {g : ℝ → ℝ} (hg : EvenRealTest g)
    {a b Cg Y : ℝ} {N : ℕ} (hab : a ≤ b) (hCg : 0 ≤ Cg) (hY : Y ≠ 0)
    (hPhi : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖Phi g s‖ ≤ Cg / (1 + |s.im|) ^ N)
    (hno : ∀ x ∈ Set.Icc a b, riemannZeta ((x : ℂ) + (Y : ℂ) * I) ≠ 0) :
    ‖∫ x in a..b, (-logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I)) *
        Phi g ((x : ℂ) + (Y : ℂ) * I)‖
      ≤ Cg / (1 + |Y|) ^ N * ∫ x in a..b, ‖logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I)‖ := by
  set F : ℝ → ℂ := fun x =>
    (-logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I)) *
      Phi g ((x : ℂ) + (Y : ℂ) * I) with hFdef
  have hcst : 0 ≤ Cg / (1 + |Y|) ^ N := by positivity
  have hlog_cont : ContinuousOn (fun x : ℝ => logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I))
      (Set.Icc a b) := continuousOn_logDeriv_horizontal hY hno
  have hPhi_cont : Continuous (fun x : ℝ => Phi g ((x : ℂ) + (Y : ℂ) * I)) :=
    (Phi_differentiable hg).continuous.comp (by fun_prop)
  have hF_cont : ContinuousOn F (Set.Icc a b) := by
    exact (hlog_cont.neg).mul hPhi_cont.continuousOn
  have hnormF_cont : ContinuousOn (fun x => ‖F x‖) (Set.Icc a b) := hF_cont.norm
  have hnorm_cont : ContinuousOn
      (fun x : ℝ => ‖logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I)‖) (Set.Icc a b) :=
    hlog_cont.norm
  have hconst_cont : ContinuousOn (fun _ : ℝ => Cg / (1 + |Y|) ^ N) (Set.Icc a b) :=
    continuousOn_const
  have hrhs_cont : ContinuousOn
      (fun x : ℝ => (Cg / (1 + |Y|) ^ N) * ‖logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I)‖)
      (Set.Icc a b) := hconst_cont.mul hnorm_cont
  have hint1 : IntervalIntegrable (fun x => ‖F x‖) volume a b :=
    (by rwa [Set.uIcc_of_le hab] : ContinuousOn (fun x => ‖F x‖) (Set.uIcc a b)).intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun x : ℝ => (Cg / (1 + |Y|) ^ N) * ‖logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I)‖)
      volume a b :=
    (by rwa [Set.uIcc_of_le hab] : ContinuousOn
      (fun x : ℝ => (Cg / (1 + |Y|) ^ N) * ‖logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I)‖)
      (Set.uIcc a b)).intervalIntegrable
  have hpt : ∀ x ∈ Set.Icc a b,
      ‖F x‖ ≤ (Cg / (1 + |Y|) ^ N) * ‖logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I)‖ := by
    intro x hx
    have hre : (((x : ℂ) + (Y : ℂ) * I).re) = x := by simp
    have him : (((x : ℂ) + (Y : ℂ) * I).im) = Y := by simp
    have hphi := hPhi ((x : ℂ) + (Y : ℂ) * I) (by simpa [hre] using hx.1)
      (by simpa [hre] using hx.2)
    have hphi' : ‖Phi g ((x : ℂ) + (Y : ℂ) * I)‖ ≤ Cg / (1 + |Y|) ^ N := by
      simpa [him] using hphi
    calc ‖F x‖
        = ‖logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I)‖ *
            ‖Phi g ((x : ℂ) + (Y : ℂ) * I)‖ := by
          simp only [hFdef, norm_mul, norm_neg]
      _ ≤ ‖logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I)‖ * (Cg / (1 + |Y|) ^ N) :=
          mul_le_mul_of_nonneg_left hphi' (norm_nonneg _)
      _ = (Cg / (1 + |Y|) ^ N) * ‖logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I)‖ := by ring
  have hmono : (∫ x in a..b, ‖F x‖) ≤
      ∫ x in a..b, (Cg / (1 + |Y|) ^ N) * ‖logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I)‖ :=
    intervalIntegral.integral_mono_on hab hint1 hint2 hpt
  have h1 : ‖∫ x in a..b, F x‖ ≤ ∫ x in a..b, ‖F x‖ :=
    intervalIntegral.norm_integral_le_integral_norm hab
  have h2 : (∫ x in a..b,
      (Cg / (1 + |Y|) ^ N) * ‖logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I)‖)
      = Cg / (1 + |Y|) ^ N * ∫ x in a..b, ‖logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I)‖ :=
    intervalIntegral.integral_const_mul (Cg / (1 + |Y|) ^ N) _
  calc ‖∫ x in a..b, F x‖
      ≤ ∫ x in a..b, ‖F x‖ := h1
    _ ≤ ∫ x in a..b,
          (Cg / (1 + |Y|) ^ N) * ‖logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I)‖ := hmono
    _ = Cg / (1 + |Y|) ^ N * ∫ x in a..b,
          ‖logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I)‖ := h2

/-- The horizontal correction at a non-exceptional height `T > 0` is bounded by the
`L¹` norm in `σ` of `ζ'/ζ` on the upper horizontal line times `Cg/(1+T²)`. -/
lemma norm_hcorrHalf_le_integral {g : ℝ → ℝ} (hg : EvenRealTest g) {c Cg T : ℝ} {N : ℕ}
    (hc : 1 < c) (hCg : 0 ≤ Cg)
    (hPhi : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ c → ‖Phi g s‖ ≤ Cg / (1 + |s.im|) ^ N)
    (hT : 0 < T) (hgood : ¬ WeilHeight.ExceptionalHeight T) :
    ‖hcorrHalf g c T‖ ≤ (Cg / (1 + |T|) ^ N) *
      ∫ x in (1 / 2 : ℝ)..c, ‖logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)‖ := by
  have hab : (1 / 2 : ℝ) ≤ c := by linarith
  obtain ⟨hno_plus, hno_minus⟩ :=
    WeilCritLineRe.riemannZeta_ne_zero_on_horizontal_of_good hc hT hgood
  have hbound_plus := norm_horizontal_integral_le_integral_good hg (a := 1 / 2) (b := c)
    (Cg := Cg) (Y := T) hab hCg (by linarith) hPhi hno_plus
  have hbound_minus0 := norm_horizontal_integral_le_integral_good hg (a := 1 / 2) (b := c)
    (Cg := Cg) (Y := -T) hab hCg (by linarith) hPhi hno_minus
  have habs : |-T| = |T| := by rw [abs_neg]
  have hnorm_eq : (∫ x in (1 / 2 : ℝ)..c,
        ‖logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖)
      = ∫ x in (1 / 2 : ℝ)..c, ‖logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)‖ := by
    apply intervalIntegral.integral_congr
    intro x _
    exact (WeilFourier.norm_logDeriv_riemannZeta_conj_arg x T).symm
  have hbound_minus : ‖∫ x in (1 / 2 : ℝ)..c,
        (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) *
          Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖
      ≤ Cg / (1 + |T|) ^ N *
        ∫ x in (1 / 2 : ℝ)..c, ‖logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)‖ := by
    have := hbound_minus0
    rw [habs, hnorm_eq] at this
    exact this
  set J : ℝ := ∫ x in (1 / 2 : ℝ)..c, ‖logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * Complex.I)‖ with hJdef
  have hJ_nonneg : 0 ≤ J :=
    intervalIntegral.integral_nonneg hab (fun x _ => norm_nonneg _)
  have hcoef : ‖(1 / (2 * (Real.pi : ℂ) * Complex.I))‖ ≤ 1 / 2 := by
    have hnorm : ‖(1 / (2 * (Real.pi : ℂ) * Complex.I))‖ = 1 / (2 * Real.pi) := by
      have hI : ‖(Complex.I : ℂ)‖ = 1 := Complex.norm_I
      have hpi : ‖(Real.pi : ℂ)‖ = Real.pi := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      simp only [norm_div, norm_one, norm_mul, hI, hpi, h2, mul_one]
    rw [hnorm, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Real.pi_gt_three]
  have hsum : ‖(∫ x in (1 / 2 : ℝ)..c,
        (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) *
          Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
      (∫ x in (1 / 2 : ℝ)..c,
        (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * Complex.I)) *
          Phi g ((x : ℂ) + (T : ℂ) * Complex.I))‖
      ≤ 2 * (Cg / (1 + |T|) ^ N) * J := by
    calc _ ≤ ‖∫ x in (1 / 2 : ℝ)..c,
          (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) *
            Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ +
          ‖∫ x in (1 / 2 : ℝ)..c,
            (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * Complex.I)) *
              Phi g ((x : ℂ) + (T : ℂ) * Complex.I)‖ := norm_sub_le _ _
      _ ≤ Cg / (1 + |T|) ^ N * J + Cg / (1 + |T|) ^ N * J := add_le_add hbound_minus hbound_plus
      _ = 2 * (Cg / (1 + |T|) ^ N) * J := by ring
  have hfactor_nonneg : 0 ≤ 2 * (Cg / (1 + |T|) ^ N) * J := by positivity
  calc ‖hcorrHalf g c T‖
      = ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          ((∫ x in (1 / 2 : ℝ)..c,
            (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) *
              Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
          (∫ x in (1 / 2 : ℝ)..c,
            (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * Complex.I)) *
              Phi g ((x : ℂ) + (T : ℂ) * Complex.I)))‖ := by
        simp only [hcorrHalf, hcorrAt, norm_mul]
    _ ≤ (1 / 2) * (2 * (Cg / (1 + |T|) ^ N) * J) := by
        rw [norm_mul]
        exact mul_le_mul hcoef hsum (norm_nonneg _) (by norm_num)
    _ = (Cg / (1 + |T|) ^ N) * J := by ring

end WeilAveraged

namespace WeilAveraged

open WeilEF WeilContour WeilCritLineRe

/-- The set of exceptional heights is countable (indeed locally finite). -/
lemma countable_exceptionalHeight :
    {T : ℝ | WeilHeight.ExceptionalHeight T}.Countable := by
  have hsub : {T : ℝ | WeilHeight.ExceptionalHeight T} ⊆
      ⋃ n : ℕ, (fun ρ : ℂ => |ρ.im|) '' ((WeilEF.zeroSet ((n : ℝ) + 3) : Finset ℂ) : Set ℂ) := by
    intro T hT
    obtain ⟨ρ, hρ, him⟩ := hT
    obtain ⟨n, hn⟩ := exists_nat_gt T
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    refine ⟨ρ, ?_, him⟩
    rw [Finset.mem_coe, WeilEF.mem_zeroSet]
    refine ⟨?_, hρ⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hre0 := ZetaZeroStructure.NontrivialZero.re_pos hρ
    have hre1 := ZetaZeroStructure.NontrivialZero.re_lt_one hρ
    have habsre : |ρ.re| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hnorm : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := by
      calc ‖ρ‖ = ‖(ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
        _ ≤ ‖(ρ.re : ℂ)‖ + ‖(ρ.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |ρ.re| + |ρ.im| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
    have hTle : T < (n : ℝ) := hn
    calc ‖ρ‖ ≤ |ρ.re| + |ρ.im| := hnorm
      _ ≤ 1 + T := by rw [him]; linarith
      _ ≤ (n : ℝ) + 3 := by linarith
  refine Set.Countable.mono hsub ?_
  apply Set.countable_iUnion
  intro n
  exact ((WeilEF.zeroSet ((n : ℝ) + 3)).finite_toSet.image (fun ρ : ℂ => |ρ.im|)).countable

/-- The zero sum over `stripSet T` is locally constant at every non-exceptional height. -/
lemma zeroSum_eventually_const (g : ℝ → ℝ) {T0 : ℝ}
    (hT0 : ¬ WeilHeight.ExceptionalHeight T0) :
    ∃ ε > 0, ∀ T : ℝ, |T - T0| < ε →
      (∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) =
      (∑ ρ ∈ stripSet T0, zeroMult ρ * zeroWeight ρ * Phi g ρ) := by
  let S : Finset ℂ := WeilEF.zeroSet (|T0| + 3)
  have hSpos : ∀ ρ ∈ S, 0 < abs (|ρ.im| - T0) := by
    intro ρ hρ
    have hρN : WeilEF.NontrivialZero ρ := (WeilEF.mem_zeroSet.mp hρ).2
    have hne : |ρ.im| ≠ T0 := by
      intro h
      exact hT0 ⟨ρ, hρN, h⟩
    exact abs_pos.mpr (sub_ne_zero.mpr hne)
  have hδ : ∃ ε > 0, ∀ ρ ∈ S, ε ≤ abs (|ρ.im| - T0) := by
    by_cases hS : S.Nonempty
    · obtain ⟨ρ0, hρ0, hmin⟩ := S.exists_min_image (fun ρ : ℂ => abs (|ρ.im| - T0)) hS
      refine ⟨abs (|ρ0.im| - T0), hSpos ρ0 hρ0, fun ρ hρ => ?_⟩
      exact hmin ρ hρ
    · refine ⟨1, zero_lt_one, fun ρ hρ => ?_⟩
      exact absurd ⟨ρ, hρ⟩ hS
  obtain ⟨ε, hεpos, hεmin⟩ := hδ
  refine ⟨min ε 1, lt_min hεpos zero_lt_one, fun T hT => ?_⟩
  have hTε : |T - T0| < ε := lt_of_lt_of_le hT (min_le_left _ _)
  have hT1 : |T - T0| < 1 := lt_of_lt_of_le hT (min_le_right _ _)
  have hmemS : ∀ T' : ℝ, |T' - T0| < 1 → ∀ ρ ∈ stripSet T', ρ ∈ S := by
    intro T' hT' ρ hρ
    rw [mem_stripSet] at hρ
    rw [WeilEF.mem_zeroSet]
    refine ⟨?_, hρ.2⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hre0 := ZetaZeroStructure.NontrivialZero.re_pos hρ.2
    have hre1 := ZetaZeroStructure.NontrivialZero.re_lt_one hρ.2
    have habsre : |ρ.re| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hnorm : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := by
      calc ‖ρ‖ = ‖(ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
        _ ≤ ‖(ρ.re : ℂ)‖ + ‖(ρ.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |ρ.re| + |ρ.im| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
    have hT'le : T' ≤ |T0| + 1 := by
      have h1 := le_abs_self (T' - T0)
      have h2 := le_abs_self T0
      linarith [show T' = T0 + (T' - T0) by ring]
    have himle : |ρ.im| ≤ |T0| + 1 := le_trans hρ.1 hT'le
    calc ‖ρ‖ ≤ |ρ.re| + |ρ.im| := hnorm
      _ ≤ 1 + (|T0| + 1) := by linarith
      _ ≤ |T0| + 3 := by linarith
  have hfilter : ∀ ρ ∈ S, (|ρ.im| ≤ T ↔ |ρ.im| ≤ T0) := by
    intro ρ hρ
    have hδle := hεmin ρ hρ
    have hlt : |T - T0| < abs (|ρ.im| - T0) := lt_of_lt_of_le hTε hδle
    constructor
    · intro hle
      by_contra hgt
      push Not at hgt
      have hdiff : 0 < |ρ.im| - T0 := by linarith
      rw [abs_of_pos hdiff] at hlt
      have h1 : T ≤ T0 + |T - T0| := by
        have := le_abs_self (T - T0); linarith
      linarith
    · intro hle
      rcases le_or_gt |ρ.im| T0 with hcase | hcase
      · have hpos := hSpos ρ hρ
        have habs : abs (|ρ.im| - T0) = T0 - |ρ.im| := by
          rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
        have hdiff : 0 < T0 - |ρ.im| := by linarith
        rw [habs] at hlt
        have h1 : T0 - |T - T0| ≤ T := by
          have := neg_abs_le (T - T0); linarith
        linarith
      · have hdiff : 0 < |ρ.im| - T0 := by linarith
        have habs : abs (|ρ.im| - T0) = |ρ.im| - T0 := abs_of_pos hdiff
        rw [habs] at hlt
        have h1 : T ≤ T0 + |T - T0| := by
          have := le_abs_self (T - T0); linarith
        linarith
  have hset : stripSet T = stripSet T0 := by
    ext ρ
    constructor
    · intro hρ
      rw [mem_stripSet] at hρ
      have hρS : ρ ∈ S := hmemS T hT1 ρ (mem_stripSet.mpr hρ)
      rw [mem_stripSet]
      exact ⟨(hfilter ρ hρS).mp hρ.1, hρ.2⟩
    · intro hρ
      rw [mem_stripSet] at hρ
      have hρS : ρ ∈ S := hmemS T0 (by simp) ρ (mem_stripSet.mpr hρ)
      rw [mem_stripSet]
      exact ⟨(hfilter ρ hρS).mpr hρ.1, hρ.2⟩
  rw [hset]

/-- `lineIntegralTrunc` is continuous in the height variable. -/
lemma continuous_lineIntegralTrunc {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c) :
    Continuous (fun T : ℝ => lineIntegralTrunc g c T) := by
  obtain ⟨K, hKnn, hK⟩ := WeilHeight.exists_lineIntegralTrunc_lipschitz hg hc
  rw [Metric.continuous_iff]
  intro T ε hε
  refine ⟨ε / (K + 1), by positivity, fun T' hT' => ?_⟩
  have h := hK T T'
  rw [Real.dist_eq] at hT'
  rw [dist_eq_norm, norm_sub_rev]
  have hlt : K * |T - T'| < ε := by
    have h1 : |T' - T| < ε / (K + 1) := hT'
    have h2 : |T - T'| < ε / (K + 1) := by rwa [abs_sub_comm]
    have hK1 : 0 < K + 1 := by positivity
    calc K * |T - T'| ≤ (K + 1) * |T - T'| := by nlinarith [abs_nonneg (T - T')]
      _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left h2 hK1
      _ = ε := by field_simp
  linarith

/-- `critLineRePartial`, viewed as a complex-valued function, is continuous in the height. -/
lemma continuous_critLineRePartial_complex {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Continuous (fun T : ℝ => (critLineRePartial g T : ℂ)) := by
  obtain ⟨K, hKnn, hK⟩ := WeilHeight.exists_critLineRePartial_lipschitz hg
  rw [Metric.continuous_iff]
  intro T ε hε
  refine ⟨ε / (K + 1), by positivity, fun T' hT' => ?_⟩
  have h := hK T T'
  rw [Real.dist_eq] at hT'
  rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  have h2 : |T - T'| < ε / (K + 1) := by rwa [abs_sub_comm]
  have hK1 : 0 < K + 1 := by positivity
  have hlt : K * |T - T'| < ε := by
    calc K * |T - T'| ≤ (K + 1) * |T - T'| := by nlinarith [abs_nonneg (T - T')]
      _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left h2 hK1
      _ = ε := by field_simp
  linarith

/-- `contourErrMult` is continuous at every non-exceptional height. -/
lemma continuousAt_contourErrMult_of_not_exceptional {g : ℝ → ℝ} (hg : EvenRealTest g)
    {c : ℝ} (hc : 1 < c) {T0 : ℝ} (hT0 : ¬ WeilHeight.ExceptionalHeight T0) :
    ContinuousAt (fun T : ℝ => WeilHeight.contourErrMult g c T) T0 := by
  have hl : Continuous (fun T : ℝ => lineIntegralTrunc g c T) := continuous_lineIntegralTrunc hg hc
  have hcr : Continuous (fun T : ℝ => (critLineRePartial g T : ℂ)) :=
    continuous_critLineRePartial_complex hg
  have hzs : ContinuousAt
      (fun T : ℝ => ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) T0 := by
    obtain ⟨ε, hε, heq⟩ := zeroSum_eventually_const (g := g) (T0 := T0) hT0
    have hev : (fun T : ℝ => ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
        =ᶠ[𝓝 T0] (fun _ : ℝ => ∑ ρ ∈ stripSet T0, zeroMult ρ * zeroWeight ρ * Phi g ρ) := by
      filter_upwards [Metric.ball_mem_nhds T0 hε] with T hT
      exact heq T (by simpa [Metric.mem_ball, Real.dist_eq] using hT)
    exact continuousAt_const.congr hev.symm
  have hEeq : (fun T : ℝ => WeilHeight.contourErrMult g c T) =
      fun T : ℝ => lineIntegralTrunc g c T -
        (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
        (critLineRePartial g T : ℂ) := by
    funext T; simp [WeilHeight.contourErrMult]
  rw [hEeq]
  exact (hl.continuousAt.sub (continuousAt_const.sub hzs)).sub hcr.continuousAt

/-- `contourErrMult` is Borel measurable in the height variable. -/
lemma measurable_contourErrMult {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c) :
    Measurable (fun T : ℝ => WeilHeight.contourErrMult g c T) := by
  apply measurable_of_countable_not_continuousAt
  have hsub : {T : ℝ | ¬ ContinuousAt (fun T : ℝ => WeilHeight.contourErrMult g c T) T} ⊆
      {T : ℝ | WeilHeight.ExceptionalHeight T} := by
    intro T hT
    by_contra hE
    exact hT (continuousAt_contourErrMult_of_not_exceptional hg hc hE)
  exact countable_exceptionalHeight.mono hsub

end WeilAveraged

namespace WeilAveraged

open WeilEF WeilContour WeilCritLineRe

/-- The `L¹` norm in `σ` of `ζ'/ζ(σ + it)` on the vertical segment `1/2 ≤ σ ≤ c`,
as an `ℝ≥0∞`-valued function of the height `t`. -/
noncomputable def slabL (c : ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ‖logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I)‖
    ∂(volume.restrict (Set.Ioc (1 / 2 : ℝ) c))

/-- **Local averaged `L¹` bound for `ζ'/ζ`** on horizontal strips: for every `c > 1` there
are `C ≥ 0` and a polynomial exponent `A` such that for all `T ≥ 2` and all `δ ∈ (0,1]`,
the slab average of `|ζ'/ζ|` over `[T, T+δ] × [1/2, c]` is at most `C T^A` per unit
height, i.e. the slab integral is at most `C δ T^A`. -/
def LocalAverageLogDerivBound : Prop :=
  ∀ c : ℝ, 1 < c → ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℝ,
    ∀ T : ℝ, 2 ≤ T → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (∫⁻ t, slabL c t ∂(volume.restrict (Set.Ioc T (T + δ))))
        ≤ ENNReal.ofReal (C * δ * T ^ A)

/-- At a non-exceptional height `t > 0`, the `lintegral` `slabL c t` is the `ofReal` of the
ordinary Bochner integral of `‖ζ'/ζ‖` along the vertical segment. -/
lemma slabL_eq_ofReal_integral {c t : ℝ} (hc : 1 < c) (ht : 0 < t)
    (hgood : ¬ WeilHeight.ExceptionalHeight t) :
    slabL c t = ENNReal.ofReal
      (∫ x in (1 / 2 : ℝ)..c, ‖logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I)‖) := by
  have hab : (1 / 2 : ℝ) ≤ c := by linarith
  have hno := (WeilCritLineRe.riemannZeta_ne_zero_on_horizontal_of_good hc ht hgood).1
  have hcont : ContinuousOn
      (fun x : ℝ => ‖logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I)‖) (Set.Icc (1 / 2) c) :=
    (continuousOn_logDeriv_horizontal (by linarith) hno).norm
  have hintOn : Integrable
      (fun x : ℝ => ‖logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I)‖)
      (volume.restrict (Set.Ioc (1 / 2) c)) := by
    have hIcc : IntegrableOn
        (fun x : ℝ => ‖logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I)‖)
        (Set.Icc (1 / 2) c) volume := hcont.integrableOn_Icc
    exact hIcc.mono_set Set.Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (1 / 2) c)]
      (fun x : ℝ => ‖logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I)‖) :=
    Filter.Eventually.of_forall (fun _ => norm_nonneg _)
  have hof := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hintOn hnn
  rw [intervalIntegral.integral_of_le hab]
  exact hof.symm

/-- Pointwise comparison between the contour-shift error `contourErrMult` and `slabL`. -/
lemma ofReal_norm_contourErrMult_le {g : ℝ → ℝ} (hg : EvenRealTest g) {c Cg t : ℝ} {N : ℕ}
    (hc : 1 < c) (hCg : 0 ≤ Cg)
    (hPhi : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ c → ‖Phi g s‖ ≤ Cg / (1 + |s.im|) ^ N)
    (ht : 0 < t) (hgood : ¬ WeilHeight.ExceptionalHeight t) :
    ENNReal.ofReal ‖WeilHeight.contourErrMult g c t‖
      ≤ ENNReal.ofReal (Cg / (1 + |t|) ^ N) * slabL c t := by
  have hre := contourErrMult_re_eq_neg_hcorr criticalLineBoundaryLimit_proved hg hc ht hgood
  have him := contourErrMult_im_zero hg hc t
  have hnorm : ‖WeilHeight.contourErrMult g c t‖ = |(WeilHeight.contourErrMult g c t).re| :=
    WeilCritLineRe.norm_eq_abs_re_of_im_zero him
  have h1 : ‖WeilHeight.contourErrMult g c t‖ ≤ ‖hcorrHalf g c t‖ := by
    rw [hnorm, hre, abs_neg]
    exact Complex.abs_re_le_norm _
  have h2 := norm_hcorrHalf_le_integral hg hc hCg hPhi ht hgood
  have h3 : ‖WeilHeight.contourErrMult g c t‖ ≤
      (Cg / (1 + |t|) ^ N) *
        ∫ x in (1 / 2 : ℝ)..c, ‖logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I)‖ :=
    le_trans h1 h2
  have h4 := ENNReal.ofReal_le_ofReal h3
  have hnonneg : 0 ≤ Cg / (1 + |t|) ^ N := by positivity
  rw [ENNReal.ofReal_mul hnonneg] at h4
  rwa [slabL_eq_ofReal_integral hc ht hgood]

end WeilAveraged

namespace WeilAveraged

open WeilEF WeilContour WeilCritLineRe

/-- Integrating the pointwise comparison over a slab `[T, T+δ]` gives an `L¹` bound for
the contour-shift error in terms of the slab `L¹` norm of `ζ'/ζ`. -/
lemma lintegral_contourErrMult_le_slab {g : ℝ → ℝ} (hg : EvenRealTest g)
    {c Cg T δ : ℝ} {N : ℕ} (hc : 1 < c) (hCg : 0 ≤ Cg)
    (hPhi : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ c → ‖Phi g s‖ ≤ Cg / (1 + |s.im|) ^ N)
    (hT : 2 ≤ T) (_hδ : 0 < δ) :
    (∫⁻ t, ENNReal.ofReal ‖WeilHeight.contourErrMult g c t‖
        ∂(volume.restrict (Set.Ioc T (T + δ))))
      ≤ ENNReal.ofReal (Cg / (1 + |T|) ^ N) *
        (∫⁻ t, slabL c t ∂(volume.restrict (Set.Ioc T (T + δ)))) := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc T (T + δ)) with hμdef
  have hvolnull : volume {t : ℝ | WeilHeight.ExceptionalHeight t} = 0 :=
    countable_exceptionalHeight.measure_zero volume
  have hvolae : ∀ᵐ t : ℝ ∂volume, ¬ WeilHeight.ExceptionalHeight t := by
    rw [MeasureTheory.ae_iff]
    simpa using hvolnull
  have hae : ∀ᵐ t : ℝ ∂μ, ¬ WeilHeight.ExceptionalHeight t := by
    rw [hμdef, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hvolae] with t ht _
    exact ht
  have hmem : ∀ᵐ t : ℝ ∂μ, t ∈ Set.Ioc T (T + δ) := by
    rw [hμdef]
    exact MeasureTheory.ae_restrict_mem measurableSet_Ioc
  have hpt : ∀ᵐ t : ℝ ∂μ,
      ENNReal.ofReal ‖WeilHeight.contourErrMult g c t‖ ≤
        ENNReal.ofReal (Cg / (1 + |T|) ^ N) * slabL c t := by
    filter_upwards [hae, hmem] with t hgood ht
    have htpos : 0 < t := by linarith [ht.1, hT]
    have hbase := ofReal_norm_contourErrMult_le hg hc hCg hPhi htpos hgood
    have hfrac : Cg / (1 + |t|) ^ N ≤ Cg / (1 + |T|) ^ N := by
      apply div_le_div_of_nonneg_left hCg (by positivity)
      have htabs : |t| = t := abs_of_pos htpos
      have hTabs : |T| = T := abs_of_pos (by linarith)
      rw [htabs, hTabs]
      exact pow_le_pow_left₀ (by positivity) (by linarith [ht.1]) N
    have hmul : ENNReal.ofReal (Cg / (1 + |t|) ^ N) * slabL c t ≤
        ENNReal.ofReal (Cg / (1 + |T|) ^ N) * slabL c t := by
      gcongr
    exact le_trans hbase hmul
  have hlin := MeasureTheory.lintegral_mono_ae (μ := μ) hpt
  have hpull : (∫⁻ t, ENNReal.ofReal (Cg / (1 + |T|) ^ N) * slabL c t ∂μ) =
      ENNReal.ofReal (Cg / (1 + |T|) ^ N) * (∫⁻ t, slabL c t ∂μ) :=
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rwa [hpull] at hlin

end WeilAveraged

namespace WeilAveraged

open WeilEF WeilContour WeilCritLineRe

/-- **First-moment extraction**: if the `lintegral` of `‖f‖` over a slab `[T, T+δ]`
is at most `K δ T^B`, then some point of the slab satisfies `‖f t‖ ≤ K T^B`. -/
lemma exists_small_norm_of_lintegral_bound {f : ℝ → ℂ} (hmeas : Measurable f)
    {K B T δ : ℝ} (hK : 0 ≤ K) (hT : 2 ≤ T) (hδ : 0 < δ) (_hδ1 : δ ≤ 1)
    (hbound : (∫⁻ t, ENNReal.ofReal ‖f t‖ ∂(volume.restrict (Set.Ioc T (T + δ))))
        ≤ ENNReal.ofReal (K * δ * T ^ B)) :
    ∃ t ∈ Set.Ioc T (T + δ), ‖f t‖ ≤ K * T ^ B := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc T (T + δ)) with hμdef
  have hTpos : 0 < T := by linarith
  have hfin : IsFiniteMeasure μ := by
    rw [hμdef, isFiniteMeasure_restrict, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  haveI : IsFiniteMeasure μ := hfin
  have hδpos : 0 < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
  have hμne : μ ≠ 0 := by
    intro h0
    have hu : μ Set.univ = 0 := by rw [h0]; simp
    rw [hμdef, Measure.restrict_apply_univ, Real.volume_Ioc] at hu
    have hu' : ENNReal.ofReal δ = 0 := by
      simpa [show T + δ - T = δ by ring] using hu
    exact (ne_of_gt hδpos) hu'
  have hN : μ (Set.Ioc T (T + δ))ᶜ = 0 := by
    rw [hμdef, Measure.restrict_apply (measurableSet_Ioc.compl)]
    simp
  have hfmeas : Measurable (fun t : ℝ => ENNReal.ofReal ‖f t‖) :=
    ENNReal.measurable_ofReal.comp hmeas.norm
  obtain ⟨x, hxN, hxle⟩ :=
    MeasureTheory.exists_notMem_null_le_laverage (μ := μ) hμne hfmeas.aemeasurable hN
  have hxmem : x ∈ Set.Ioc T (T + δ) := by
    by_contra hx
    exact hxN hx
  have hXnn : 0 ≤ K * T ^ (B) := by
    have : 0 ≤ T ^ (B) := Real.rpow_nonneg (le_of_lt hTpos) _
    positivity
  have hδeq : K * δ * T ^ (B) = δ * (K * T ^ (B)) := by ring
  have hlaverage : (⨍⁻ t, ENNReal.ofReal ‖f t‖ ∂μ) ≤ ENNReal.ofReal (K * T ^ (B)) := by
    calc (⨍⁻ t, ENNReal.ofReal ‖f t‖ ∂μ)
        = (ENNReal.ofReal δ)⁻¹ * (∫⁻ t, ENNReal.ofReal ‖f t‖ ∂μ) := by
          rw [MeasureTheory.laverage, lintegral_smul_measure]
          simp [hμdef, Real.volume_Ioc]
      _ ≤ (ENNReal.ofReal δ)⁻¹ * ENNReal.ofReal (K * δ * T ^ (B)) := by
          gcongr
      _ = (ENNReal.ofReal δ)⁻¹ *
            (ENNReal.ofReal δ * ENNReal.ofReal (K * T ^ (B))) := by
          rw [hδeq, ENNReal.ofReal_mul (le_of_lt hδ)]
      _ = ENNReal.ofReal (K * T ^ (B)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ne_of_gt hδpos) ENNReal.ofReal_ne_top,
            one_mul]
  have hfinal : ENNReal.ofReal ‖f x‖ ≤ ENNReal.ofReal (K * T ^ (B)) :=
    le_trans hxle hlaverage
  exact ⟨x, hxmem, (ENNReal.ofReal_le_ofReal_iff hXnn).mp hfinal⟩

end WeilAveraged

namespace WeilAveraged

open WeilEF WeilContour WeilCritLineRe

/-- **Main averaged reduction**: the local averaged `L¹` bound `LocalAverageLogDerivBound`
for `ζ'/ζ` implies convergence to zero of the multiplicity-corrected contour-shift error
at all heights, i.e. `ContourShiftMult`. -/
theorem tendsto_contourErrMult_of_localAverageLogDerivBound
    (h : LocalAverageLogDerivBound) {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c) :
    Tendsto (fun T : ℝ => WeilHeight.contourErrMult g c T) atTop (𝓝 0) := by
  obtain ⟨C, hC, A, hbound⟩ := h c hc
  obtain ⟨n, hnA⟩ := exists_nat_gt A
  let N : ℕ := n + 1
  have hAN : A < (N : ℝ) := by
    have h1 : (n : ℝ) < (N : ℝ) := by
      dsimp [N]; push_cast; linarith
    linarith
  obtain ⟨Cg, hCg, hPhi⟩ :=
    WeilFourier.exists_Phi_decay_strip_pow (g := g) hg (1 / 2) c N
  obtain ⟨K, hK, KZ, hKZ, hLip⟩ := exists_contourErrMult_approx_lipschitz hg hc
  set K0 : ℝ := Cg * C with hK0def
  have hK0 : 0 ≤ K0 := by positivity
  have hslab : ∀ T : ℝ, 2 ≤ T → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (∫⁻ t, ENNReal.ofReal ‖WeilHeight.contourErrMult g c t‖
          ∂(volume.restrict (Set.Ioc T (T + δ))))
        ≤ ENNReal.ofReal (K0 * δ * T ^ (A - (N : ℝ))) := by
    intro T hT δ hδ hδ1
    have h1 := lintegral_contourErrMult_le_slab (g := g) (N := N) hg hc hCg hPhi hT hδ
    have h2 := hbound T hT δ hδ hδ1
    have h3 : ENNReal.ofReal (Cg / (1 + |T|) ^ N) *
          (∫⁻ t, slabL c t ∂(volume.restrict (Set.Ioc T (T + δ))))
        ≤ ENNReal.ofReal (Cg / (1 + |T|) ^ N) *
            ENNReal.ofReal (C * δ * T ^ A) := by
      gcongr
    refine le_trans h1 (le_trans h3 ?_)
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Cg / (1 + |T|) ^ N)]
    apply ENNReal.ofReal_le_ofReal
    have hTpos : 0 < T := by linarith
    have hTabs : |T| = T := abs_of_pos hTpos
    rw [hTabs]
    have hCgCδ : 0 ≤ Cg * C * δ := by positivity
    have hTA : 0 ≤ T ^ A := Real.rpow_nonneg (le_of_lt hTpos) A
    have hstep1 : (Cg / (1 + T) ^ N) * (C * δ * T ^ A) =
        (Cg * C * δ) * (T ^ A / (1 + T) ^ N) := by ring
    rw [hstep1]
    have hstep2 : T ^ A / (1 + T) ^ N ≤ T ^ A / T ^ N := by
      apply div_le_div_of_nonneg_left hTA (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith) N
    have hstep3 : (Cg * C * δ) * (T ^ A / T ^ N) = K0 * δ * T ^ (A - (N : ℝ)) := by
      have hTN : T ^ N = T ^ ((N : ℕ) : ℝ) := by simp
      rw [hTN, hK0def, Real.rpow_sub hTpos A (N : ℝ)]
    calc (Cg * C * δ) * (T ^ A / (1 + T) ^ N)
        ≤ (Cg * C * δ) * (T ^ A / T ^ N) := mul_le_mul_of_nonneg_left hstep2 hCgCδ
      _ = K0 * δ * T ^ (A - (N : ℝ)) := hstep3
  have hpoint : ∀ T : ℝ, 2 ≤ T → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ t ∈ Set.Ioc T (T + δ),
        ‖WeilHeight.contourErrMult g c t‖ ≤ K0 * T ^ (A - (N : ℝ)) := by
    intro T hT δ hδ hδ1
    exact exists_small_norm_of_lintegral_bound (measurable_contourErrMult hg hc) hK0 hT hδ hδ1
      (hslab T hT δ hδ hδ1)
  have hpowlim : Tendsto (fun T : ℝ => K0 * T ^ (A - (N : ℝ))) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (y := (N : ℝ) - A)
      (by linarith : 0 < (N : ℝ) - A)).const_mul K0
    have heq : (fun T : ℝ => K0 * T ^ (-((N : ℝ) - A))) =
        fun T : ℝ => K0 * T ^ (A - (N : ℝ)) := by
      funext T; congr 1; ring
    rw [heq] at h1
    simpa using h1
  have hZlim : Tendsto
      (fun T : ℝ => KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2))) atTop (𝓝 0) := by
    have h1 := WeilHeight.tendsto_poly_log_div_quad.const_mul KZ
    simpa [mul_assoc] using h1
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hpowlim) (ε / 4) hε4
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp hZlim) (ε / 4) hε4
  set δ : ℝ := min 1 (ε / (4 * (K + 1))) with hδdef
  have hδpos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδle : δ ≤ 1 := min_le_left _ _
  have hδK : K * δ < ε / 4 := by
    have hle : δ ≤ ε / (4 * (K + 1)) := min_le_right _ _
    have hKpos : 0 < K + 1 := by positivity
    have h1 : K * δ ≤ K * (ε / (4 * (K + 1))) := mul_le_mul_of_nonneg_left hle hK
    have h2 : K * (ε / (4 * (K + 1))) < ε / 4 := by
      have h3 : K / (K + 1) < 1 := by
        rw [div_lt_one hKpos]; linarith
      have h4 : K * (ε / (4 * (K + 1))) = (K / (K + 1)) * (ε / 4) := by
        field_simp [ne_of_gt hKpos]
      rw [h4]
      nlinarith [h3, hε4]
    linarith
  filter_upwards [eventually_ge_atTop (max N1 (max N2 2))] with T hT
  have hT1 : N1 ≤ T := le_trans (le_max_left _ _) hT
  have hT2 : N2 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT3 : (2 : ℝ) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hKsmall : K0 * T ^ (A - (N : ℝ)) < ε / 4 := by
    have h := hN1 T hT1
    rw [Real.dist_eq, sub_zero] at h
    have hnn : 0 ≤ K0 * T ^ (A - (N : ℝ)) := by
      have : 0 ≤ T ^ (A - (N : ℝ)) := Real.rpow_nonneg (by linarith) _
      positivity
    rwa [abs_of_nonneg hnn] at h
  have hZsmall : KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)) < ε / 4 := by
    have h := hN2 T hT2
    rw [Real.dist_eq, sub_zero] at h
    have hnn : 0 ≤ KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)) := by
      have hlog : 0 ≤ Real.log (T + 3) := Real.log_nonneg (by linarith)
      have hnum : 0 ≤ (T + 3) * Real.log (T + 3) := mul_nonneg (by linarith) hlog
      have hden : 0 < 1 + (T - 2) ^ 2 := by positivity
      exact mul_nonneg hKZ (div_nonneg hnum (le_of_lt hden))
    rwa [abs_of_nonneg hnn] at h
  obtain ⟨t, ht, hEt⟩ := hpoint T hT3 δ hδpos hδle
  have hEt_small : ‖WeilHeight.contourErrMult g c t‖ < ε / 2 := by
    have : K0 * T ^ (A - (N : ℝ)) < ε / 4 := hKsmall
    linarith
  have ht2 : 2 ≤ t := by linarith [ht.1]
  have hTt_abs : |T - t| ≤ δ := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2]
  have hTt_abs1 : |T - t| ≤ 1 := le_trans hTt_abs hδle
  have hclose : ‖WeilHeight.contourErrMult g c T - WeilHeight.contourErrMult g c t‖ < ε / 2 := by
    have hlip := hLip T t hT3 ht2 hTt_abs1
    have hKpart : K * |T - t| ≤ K * δ := mul_le_mul_of_nonneg_left hTt_abs hK
    linarith
  calc dist (WeilHeight.contourErrMult g c T) 0
      = ‖WeilHeight.contourErrMult g c T‖ := dist_zero_right _
    _ = ‖(WeilHeight.contourErrMult g c T - WeilHeight.contourErrMult g c t)
          + WeilHeight.contourErrMult g c t‖ := by ring_nf
    _ ≤ ‖WeilHeight.contourErrMult g c T - WeilHeight.contourErrMult g c t‖ +
          ‖WeilHeight.contourErrMult g c t‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-- The local averaged `L¹` bound implies the multiplicity-corrected contour shift. -/
theorem contourShiftMult_of_localAverageLogDerivBound (h : LocalAverageLogDerivBound) :
    WeilCritLineRe.ContourShiftMult := by
  intro g hg c hc
  simpa [WeilHeight.contourErrMult] using
    tendsto_contourErrMult_of_localAverageLogDerivBound h hg hc

end WeilAveraged

namespace WeilAveraged

open WeilEF WeilContour WeilCritLineRe

/-- The multiplicity-weighted explicit formula from the local averaged `L¹` bound. -/
theorem explicitFormula31Mult_of_localAverageLogDerivBound
    (h : LocalAverageLogDerivBound) : WeilCritLineRe.ExplicitFormula31Mult :=
  WeilCritLineRe.contourShiftMult_iff_explicitFormula31Mult.mp
    (contourShiftMult_of_localAverageLogDerivBound h)

/-- The literal contour shift (under simplicity of zeros) from the local averaged bound. -/
theorem contourShiftReal_of_localAverageLogDerivBound_and_simple
    (h : LocalAverageLogDerivBound) (hS : WeilCritLineRe.SimpleNontrivialZeros) :
    WeilCritLineRe.ContourShiftReal :=
  WeilCritLineRe.contourShiftReal_of_mult hS
    (contourShiftMult_of_localAverageLogDerivBound h)

end WeilAveraged
