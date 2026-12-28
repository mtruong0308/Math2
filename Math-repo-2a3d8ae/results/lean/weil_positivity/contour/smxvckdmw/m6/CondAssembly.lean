import CondBoundary

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilCritLineRe

open WeilEF WeilContour

/-! ## Named analytic hypotheses -/

/-- Polynomial growth bound for `ζ'/ζ` on non-exceptional horizontal lines `Im s = ±T`
in the strip `1/2 ≤ Re s ≤ c`.  (At a zero ordinate `T = |Im ρ|` the function `ζ'/ζ` is
unbounded near the zero, which is why heights `T` carrying a zero are excluded; the
exceptional heights are removed by the gluing theorem `WeilHeight.tendsto_contourErrMult_of_generic`.) -/
def HorizontalGrowthBoundStrip : Prop :=
  ∀ c : ℝ, 1 < c → ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℝ, A < 1 ∧
    ∀ T : ℝ, 2 ≤ T → ¬ WeilHeight.ExceptionalHeight T → ∀ σ : ℝ,
      1 / 2 ≤ σ → σ ≤ c →
        ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖ ≤ C * T ^ A ∧
        ‖logDeriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ C * T ^ A

/-- The local critical-line boundary limit: as `ε → 0+`, the real part of the truncated
line integral at `Re s = 1/2 + ε` tends to `critLineRePartial` minus half the
multiplicity-weighted sum over critical-line zeros. -/
def CriticalLineBoundaryLimit : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g → ∀ T : ℝ, 0 < T → ¬ WeilHeight.ExceptionalHeight T →
    Tendsto (fun ε : ℝ => (lineIntegralTrunc g (1 / 2 + ε) T).re) (𝓝[>] (0 : ℝ))
      (𝓝 (critLineRePartial g T
        - (1 / 2) * (∑ ρ ∈ (stripSet T).filter (fun ρ => ρ.re = 1 / 2),
            zeroMult ρ * Phi g ρ).re))

lemma norm_eq_abs_re_of_im_zero {z : ℂ} (h : z.im = 0) : ‖z‖ = |z.re| := by
  have hz : z = (z.re : ℂ) := Complex.ext rfl (by simp [h])
  rw [hz, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]

/-! ## Parameter continuity and the conditional multiplicity-corrected contour shift -/

/-- Intervals `[a,c]` shrink continuously to `[a₀,c]` as `a → a₀+`. -/
lemma tendsto_intervalIntegral_left {F : ℝ → ℂ} {a0 c : ℝ} (hac : a0 < c)
    (hcont : ContinuousOn F (Set.Icc a0 c)) :
    Tendsto (fun a : ℝ => ∫ x in a..c, F x) (𝓝[>] a0) (𝓝 (∫ x in a0..c, F x)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hMnn : 0 ≤ M := le_trans (norm_nonneg _) (hM a0 ⟨le_rfl, hac.le⟩)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min (ε / (M + 1)) (c - a0), lt_min (by positivity) (by linarith), ?_⟩
  intro a ha hdist
  have ha0 : a0 < a := ha
  have hdist' : |a - a0| < c - a0 := lt_of_lt_of_le hdist (min_le_right _ _)
  have hltc : a < c := by
    rw [abs_lt] at hdist'; linarith
  have hdistε : |a - a0| < ε / (M + 1) := lt_of_lt_of_le hdist (min_le_left _ _)
  have hcont_aa0 : ContinuousOn F (Set.uIcc a0 a) := by
    rw [Set.uIcc_of_le ha0.le]
    exact hcont.mono (by intro x hx; exact ⟨hx.1, le_trans hx.2 hltc.le⟩)
  have hcont_ac : ContinuousOn F (Set.uIcc a c) := by
    rw [Set.uIcc_of_le hltc.le]
    exact hcont.mono (by intro x hx; exact ⟨le_trans ha0.le hx.1, hx.2⟩)
  have hint1 : IntervalIntegrable F volume a0 a := hcont_aa0.intervalIntegrable
  have hint2 : IntervalIntegrable F volume a c := hcont_ac.intervalIntegrable
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hdiff : (∫ x in a..c, F x) - (∫ x in a0..c, F x) = -(∫ x in a0..a, F x) := by
    linear_combination hadd
  have hbound : ‖∫ x in a0..a, F x‖ ≤ M * |a - a0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro x hx
    rw [Set.uIoc_of_le ha0.le] at hx
    exact hM x ⟨hx.1.le, le_trans hx.2 hltc.le⟩
  have hlt : M * |a - a0| < ε := by
    by_cases hM0 : M = 0
    · subst hM0; simpa using hε
    · have hMpos : 0 < M := lt_of_le_of_ne hMnn (Ne.symm hM0)
      have h1 : M * |a - a0| ≤ M * (ε / (M + 1)) :=
        mul_le_mul_of_nonneg_left hdistε.le hMnn
      have h2 : M * (ε / (M + 1)) < ε := by
        have hpos : 0 < M + 1 := by positivity
        rw [← mul_div_assoc, div_lt_iff₀ hpos]
        nlinarith
      linarith
  calc dist (∫ x in a..c, F x) (∫ x in a0..c, F x)
      = ‖(∫ x in a..c, F x) - (∫ x in a0..c, F x)‖ := dist_eq_norm _ _
    _ = ‖∫ x in a0..a, F x‖ := by rw [hdiff]; simp
    _ ≤ M * |a - a0| := hbound
    _ < ε := hlt


/-- Continuity of the horizontal-line integrand when `ζ` does not vanish on the segment. -/
lemma continuousOn_horizontal_F {g : ℝ → ℝ} (hg : EvenRealTest g) {c Y : ℝ} (hc : 1 < c)
    (hY : Y ≠ 0)
    (hno : ∀ x ∈ Set.Icc (1 / 2 : ℝ) c,
      riemannZeta ((x : ℂ) + (Y : ℂ) * I) ≠ 0) :
    ContinuousOn (fun x : ℝ =>
      (-logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I)) *
        Phi g ((x : ℂ) + (Y : ℂ) * I)) (Set.Icc (1 / 2) c) := by
  intro x hx
  have hz : riemannZeta ((x : ℂ) + (Y : ℂ) * I) ≠ 0 := hno x hx
  have hne1 : ((x : ℂ) + (Y : ℂ) * I) ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact hY this
  have han : AnalyticAt ℂ riemannZeta ((x : ℂ) + (Y : ℂ) * I) :=
    analyticOn_riemannZeta _ (by simpa using hne1)
  have hlog : AnalyticAt ℂ (logDeriv riemannZeta) ((x : ℂ) + (Y : ℂ) * I) :=
    han.deriv.div han hz
  have hlin : ContinuousAt (fun x : ℝ => (x : ℂ) + (Y : ℂ) * I) x := by fun_prop
  have h1 : ContinuousAt (fun x : ℝ => logDeriv riemannZeta ((x : ℂ) + (Y : ℂ) * I)) x :=
    hlog.continuousAt.comp (g := logDeriv riemannZeta)
      (f := fun x : ℝ => (x : ℂ) + (Y : ℂ) * I) hlin
  have h2 : ContinuousAt (fun x : ℝ => Phi g ((x : ℂ) + (Y : ℂ) * I)) x :=
    (Phi_differentiable hg).continuous.continuousAt.comp hlin
  exact (h1.neg.mul h2).continuousWithinAt

/-- Nonvanishing of `ζ` on the horizontal lines `Re ∈ [1/2,c]`, `Im = ±T` for
non-exceptional `T`. -/
lemma riemannZeta_ne_zero_on_horizontal_of_good {c T : ℝ} (hc : 1 < c) (hT : 0 < T)
    (hTgood : ¬ WeilHeight.ExceptionalHeight T) :
    (∀ x ∈ Set.Icc (1 / 2 : ℝ) c, riemannZeta ((x : ℂ) + (T : ℂ) * I) ≠ 0) ∧
    (∀ x ∈ Set.Icc (1 / 2 : ℝ) c, riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * I) ≠ 0) := by
  have one : ∀ (x Y : ℝ), (1 / 2 : ℝ) ≤ x → x ≤ c → |Y| = T →
      riemannZeta ((x : ℂ) + (Y : ℂ) * I) ≠ 0 := by
    intro x Y hx1 hx2 hY hζ
    have him : ((x : ℂ) + (Y : ℂ) * I).im = Y := by simp
    have hre : ((x : ℂ) + (Y : ℂ) * I).re = x := by simp
    by_cases hx : 1 ≤ x
    · exact riemannZeta_ne_zero_of_one_le_re (by simpa [hre] using hx) hζ
    · push Not at hx
      have hnt : NontrivialZero ((x : ℂ) + (Y : ℂ) * I) :=
        nontrivialZero_of_zeta_eq_zero_of_re_pos_lt_one hζ (by simpa [hre] using (by linarith : 0 < x))
          (by simpa [hre] using hx)
      exact hTgood ⟨_, hnt, by rw [him]; exact hY⟩
  refine ⟨fun x hx => one x T hx.1 hx.2 (abs_of_pos hT), fun x hx => ?_⟩
  refine one x (-T) hx.1 hx.2 ?_
  rw [abs_neg, abs_of_pos hT]

lemma tendsto_horizontal_integral_top {g : ℝ → ℝ} (hg : EvenRealTest g) {c T : ℝ}
    (hc : 1 < c) (hT : 0 < T) (hTgood : ¬ WeilHeight.ExceptionalHeight T) :
    Tendsto (fun a : ℝ =>
      ∫ x in a..c,
        (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
          Phi g ((x : ℂ) + (T : ℂ) * I))
      (𝓝[>] (1 / 2 : ℝ))
      (𝓝 (∫ x in (1 / 2)..c,
        (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
          Phi g ((x : ℂ) + (T : ℂ) * I))) :=
  tendsto_intervalIntegral_left (by linarith [hc])
    (continuousOn_horizontal_F hg hc (by linarith : T ≠ 0)
      (riemannZeta_ne_zero_on_horizontal_of_good hc hT hTgood).1)

lemma tendsto_horizontal_integral_bot {g : ℝ → ℝ} (hg : EvenRealTest g) {c T : ℝ}
    (hc : 1 < c) (hT : 0 < T) (hTgood : ¬ WeilHeight.ExceptionalHeight T) :
    Tendsto (fun a : ℝ =>
      ∫ x in a..c,
        (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) *
          Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * I))
      (𝓝[>] (1 / 2 : ℝ))
      (𝓝 (∫ x in (1 / 2)..c,
        (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) *
          Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * I))) :=
  tendsto_intervalIntegral_left (by linarith [hc])
    (continuousOn_horizontal_F hg hc (by linarith : (-T : ℝ) ≠ 0)
      (riemannZeta_ne_zero_on_horizontal_of_good hc hT hTgood).2)

/-- Horizontal correction term on `[a,c] × {±T}` divided by `2πi`. -/
noncomputable def hcorrAt (g : ℝ → ℝ) (a c T : ℝ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ) * I)) *
    ((∫ x in a..c,
        (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) *
          Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ x in a..c,
        (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
          Phi g ((x : ℂ) + (T : ℂ) * I)))

/-- Horizontal correction term on `[1/2,c] × {±T}`. -/
noncomputable def hcorrHalf (g : ℝ → ℝ) (c T : ℝ) : ℂ := hcorrAt g (1 / 2) c T

lemma tendsto_hcorrAt {g : ℝ → ℝ} (hg : EvenRealTest g) {c T : ℝ}
    (hc : 1 < c) (hT : 0 < T) (hTgood : ¬ WeilHeight.ExceptionalHeight T) :
    Tendsto (fun a : ℝ => hcorrAt g a c T) (𝓝[>] (1 / 2 : ℝ))
      (𝓝 (hcorrHalf g c T)) := by
  have hb := tendsto_horizontal_integral_bot hg hc hT hTgood
  have ht := tendsto_horizontal_integral_top hg hc hT hTgood
  have h := (hb.sub ht).const_mul (1 / (2 * (Real.pi : ℂ) * I))
  simpa [hcorrAt, hcorrHalf] using h


/-- **Fixed-height real identity**: for a non-exceptional height `T > 0`, the real part of
the multiplicity-corrected contour-shift error equals minus the real part of the
horizontal correction `hcorrHalf`. -/
lemma contourErrMult_re_eq_neg_hcorr
    (hG : HorizontalGrowthBoundStrip) (hB : CriticalLineBoundaryLimit)
    {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c) {T : ℝ} (hT : 0 < T)
    (hTgood : ¬ WeilHeight.ExceptionalHeight T) :
    (WeilHeight.contourErrMult g c T).re = -(hcorrHalf g c T).re := by
  set S := stripSet T
  set A := S.filter (fun ρ : ℂ => 1 / 2 < ρ.re)
  set C := S.filter (fun ρ : ℂ => ρ.re = 1 / 2)
  obtain ⟨δ, hδpos, hδ⟩ := exists_gap_stripSet T
  let δ' : ℝ := min δ (1 / 2)
  have hδ'pos : 0 < δ' := lt_min hδpos (by norm_num)
  -- pointwise rectangle identity for all small positive epsilon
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
        (ρ.re = 1 / 2 + ε ∨ ρ.re = c ∨ ρ.im = -T ∨ ρ.im = T) → riemannZeta ρ ≠ 0 :=
      fun ρ hρ hb => zeta_ne_zero_closedRect_boundary hc hT hTgood hε0 hε1 hεδ hρ hb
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
  -- the shift ε ↦ 1/2 + ε tends to 1/2 from the right
  have hshift : Tendsto (fun ε : ℝ => (1 / 2 : ℝ) + ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (1 / 2 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun ε : ℝ => (1 / 2 : ℝ) + ε) 0 := by fun_prop
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      show (1 / 2 : ℝ) < 1 / 2 + ε
      linarith [show (0 : ℝ) < ε from hε]
  -- limits of both sides as ε → 0+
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
  -- weight symmetrisation and algebra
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

/-- Quantitative horizontal correction bound from `HorizontalGrowthBoundStrip` at
non-exceptional heights: there are `M ≥ 0` and `A < 1` with
`‖hcorrHalf g c T‖ ≤ M * T^(A-2)` for `T ≥ 2` non-exceptional. -/
lemma exists_hcorrHalf_bound_good {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c)
    (hG : HorizontalGrowthBoundStrip) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ A : ℝ, A < 1 ∧ ∀ T : ℝ, 2 ≤ T →
      ¬ WeilHeight.ExceptionalHeight T → ‖hcorrHalf g c T‖ ≤ M * T ^ (A - 2) := by
  obtain ⟨C, hC, A, hA, hbound⟩ := hG c hc
  obtain ⟨Cg, hCg, hPhi⟩ := exists_Phi_decay_strip_half (g := g) hg hc
  refine ⟨2 * (c - 1 / 2) * C * Cg, ?_, A, hA, fun T hT hTgood => ?_⟩
  · have : 0 ≤ c - 1 / 2 := by linarith
    positivity
  · have hT0 : 0 ≤ T := by linarith
    have hTA : 0 ≤ T ^ A := Real.rpow_nonneg hT0 A
    have hbound_plus := WeilContourShift.norm_horizontal_integral_le (g := g) hg
      (a := 1 / 2) (b := c) (D := C * T ^ A) (Y := T) (Cg := Cg)
      (by linarith) (mul_nonneg hC hTA) hCg hPhi
      (fun σ hσ1 hσ2 => (hbound T hT hTgood σ hσ1 hσ2).1)
    have hbound_minus := WeilContourShift.norm_horizontal_integral_le (g := g) hg
      (a := 1 / 2) (b := c) (D := C * T ^ A) (Y := -T) (Cg := Cg)
      (by linarith) (mul_nonneg hC hTA) hCg hPhi
      (fun σ hσ1 hσ2 => by
        have := (hbound T hT hTgood σ hσ1 hσ2).2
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
    have hcoef : ‖(1 / (2 * (Real.pi : ℂ) * I))‖ ≤ 1 := by
      have hnorm : ‖(1 / (2 * (Real.pi : ℂ) * I))‖ = 1 / (2 * Real.pi) := by
        rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
          abs_of_pos Real.pi_pos]
      rw [hnorm, div_le_one (by positivity)]
      linarith [Real.pi_gt_three]
    calc ‖hcorrHalf g c T‖
        = ‖(1 / (2 * (Real.pi : ℂ) * I))‖ *
            ‖(∫ x in (1 / 2)..c,
                (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) *
                  Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
              (∫ x in (1 / 2)..c,
                (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
                  Phi g ((x : ℂ) + (T : ℂ) * I))‖ := by
            simp only [hcorrHalf, hcorrAt, norm_mul]
        _ ≤ 1 * (((c - 1 / 2) * (C * T ^ A) * Cg / (1 + (-T) ^ 2)) +
              ((c - 1 / 2) * (C * T ^ A) * Cg / (1 + T ^ 2))) :=
            mul_le_mul hcoef hsum (norm_nonneg _) zero_le_one
        _ = 2 * (c - 1 / 2) * C * Cg * (T ^ A / (1 + T ^ 2)) := by
            have hsq : (-T) ^ 2 = T ^ 2 := by ring
            rw [hsq]; ring
        _ ≤ 2 * (c - 1 / 2) * C * Cg * T ^ (A - 2) := by
            have hMnn : 0 ≤ 2 * (c - 1 / 2) * C * Cg := by
              have : 0 ≤ c - 1 / 2 := by linarith
              positivity
            apply mul_le_mul_of_nonneg_left ?_ hMnn
            have hposT : 0 < T := by linarith
            have h1 : T ^ A / (1 + T ^ 2) ≤ T ^ A / T ^ 2 := by
              apply div_le_div_of_nonneg_left hTA (by positivity)
              nlinarith [sq_nonneg T]
            have h2 : T ^ A / T ^ 2 = T ^ (A - 2) := by
              rw [← Real.rpow_natCast T 2]
              exact (Real.rpow_sub hposT A 2).symm
            linarith

/-- **Conditional multiplicity-corrected contour shift**: a horizontal growth bound for
`ζ'/ζ` on the strip `1/2 ≤ Re s ≤ c` together with the local critical-line boundary limit
implies `ContourShiftMult`. -/
theorem contourShiftMult_of_horizontalGrowthBoundStrip_and_boundaryLimit
    (hG : HorizontalGrowthBoundStrip) (hB : CriticalLineBoundaryLimit) :
    ContourShiftMult := by
  intro g hg c hc
  obtain ⟨M, hMnn, A, hA, hbound⟩ := exists_hcorrHalf_bound_good (g := g) hg hc hG
  have herr : Tendsto (fun T : ℝ => M * T ^ (A - 2)) atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop (y := 2 - A) (by linarith)).const_mul M
    have hEq : (fun T : ℝ => M * T ^ (-(2 - A))) = fun T : ℝ => M * T ^ (A - 2) := by
      funext T; ring_nf
    rw [hEq] at hpow
    simpa using hpow
  have hgen : ∀ᶠ T in atTop, ¬ WeilHeight.ExceptionalHeight T →
      ‖WeilHeight.contourErrMult g c T‖ ≤ M * T ^ (A - 2) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT hTgood
    have hTpos : 0 < T := by linarith
    have hre := contourErrMult_re_eq_neg_hcorr hG hB hg hc hTpos hTgood
    have him := contourErrMult_im_zero hg hc T
    have hnorm : ‖WeilHeight.contourErrMult g c T‖ =
        |(WeilHeight.contourErrMult g c T).re| := norm_eq_abs_re_of_im_zero him
    rw [hnorm, hre, abs_neg]
    exact le_trans (Complex.abs_re_le_norm _) (hbound T hT hTgood)
  have htend := WeilHeight.tendsto_contourErrMult_of_generic hg hc herr hgen
  simpa [WeilHeight.contourErrMult] using htend

end WeilCritLineRe
