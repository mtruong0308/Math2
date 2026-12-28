import RightStrip
import BoundaryFromM8
import HorizontalEdge

/-!
# Integrated (true) horizontal-edge formulation and its reduction to `ContourShiftMult`

The pointwise bound on `ζ'/ζ` is false near any zero ordinate.  We replace it by the
*integrated* horizontal-edge vanishing statement on the critical part of the strip

  `1/2 ≤ Re s ≤ 1 + 1 / (2 log T)`,

the right sub-strip `1 + 1/(2 log T) ≤ Re s ≤ c` being bounded unconditionally in
`RightStrip.lean`.  We prove that this integrated formulation implies the full
horizontal-edge vanishing and `ContourShiftMult`.
-/

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilZeroFree

open WeilEF

/-- **Corrected (integrated) good-height formulation**: horizontal-edge vanishing on the
critical part `1/2 ≤ Re s ≤ 1 + 1/(2 log T)` of the strip. -/
def LeftHorizontalEdgeVanishing : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
    Tendsto (fun T : ℝ => ∫ x in (1 / 2)..(1 + 1 / (2 * Real.log T)),
      (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
        Phi g ((x : ℂ) + (T : ℂ) * I)) atTop (𝓝 0)

/-- The same statement for the reflected height `-T`. -/
def LeftHorizontalEdgeVanishingMinus : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
    Tendsto (fun T : ℝ => ∫ x in (1 / 2)..(1 + 1 / (2 * Real.log T)),
      (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) *
        Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) atTop (𝓝 0)

end WeilZeroFree

namespace WeilCritLineRe

open WeilEF WeilContour

/-- **Fixed-height real identity** without any growth hypothesis: for non-exceptional `T > 0`
the real part of the multiplicity-corrected contour-shift error equals minus the real part
of the horizontal correction `hcorrHalf`.  (This is the same proof as
`WeilCritLineRe.contourErrMult_re_eq_neg_hcorr`, with the unused growth hypothesis removed.) -/
lemma contourErrMult_re_eq_neg_hcorr'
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

/-- The horizontal correction `hcorrHalf` is bounded by the integrated left-edge term and the
unconditional right-substrip contribution. -/
lemma exists_hcorrHalf_bound_integrated
    {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ¬ WeilHeight.ExceptionalHeight T →
      ‖hcorrHalf g c T‖ ≤
        2 * ‖∫ x in (1 / 2)..(1 + 1 / (2 * Real.log T)),
          (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
            Phi g ((x : ℂ) + (T : ℂ) * I)‖
        + C * T ^ (1 / 2 : ℝ) / (1 + T ^ 2) := by
  obtain ⟨Cg, hCgnn, hPhi⟩ := exists_Phi_decay_strip_half (g := g) hg hc
  refine ⟨64 * c * WeilZeroFree.chebC * Cg, ?_, ?_⟩
  · have hc0 := WeilZeroFree.chebC_pos
    positivity
  -- eventually `1 + 1/(2 log T) ≤ c` and `T ≥ 2`
  have hLimev : ∀ᶠ T : ℝ in atTop, 2 ≤ T ∧ 1 + 1 / (2 * Real.log T) ≤ c := by
    have hloglim : Tendsto (fun T : ℝ => Real.log T) atTop atTop := Real.tendsto_log_atTop
    have hcpos : 0 < c - 1 := by linarith
    have hev : ∀ᶠ T : ℝ in atTop, 1 / (2 * (c - 1)) ≤ Real.log T :=
      (tendsto_atTop.mp hloglim) _ 
    have hev2 : ∀ᶠ T : ℝ in atTop, 2 ≤ T := eventually_ge_atTop 2
    filter_upwards [hev, hev2] with T hTlog hT2
    refine ⟨hT2, ?_⟩
    have hlogpos : 0 < Real.log T := Real.log_pos (by linarith)
    have h1 : 1 / (2 * Real.log T) ≤ c - 1 := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * Real.log T)]
      have hmul := mul_le_mul_of_nonneg_left hTlog (by positivity : 0 ≤ 2 * (c - 1))
      have hl : 2 * (c - 1) * (1 / (2 * (c - 1))) = 1 := by field_simp
      rw [hl] at hmul
      have h2 : (1 : ℝ) ≤ Real.log T * (2 * (c - 1)) := by linarith
      nlinarith
    linarith
  filter_upwards [hLimev] with T hT hTgood
  obtain ⟨hT2, hTc⟩ := hT
  have hTpos : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  set aT : ℝ := 1 + 1 / (2 * Real.log T) with haTdef
  have haT_ge : (1 / 2 : ℝ) ≤ aT := by
    rw [haTdef]
    have : 0 < 1 / (2 * Real.log T) := by positivity
    linarith
  -- continuity of the integrand on `[1/2,c]` at non-exceptional height
  have hno : ∀ x ∈ Set.Icc (1 / 2 : ℝ) c,
      riemannZeta ((x : ℂ) + (T : ℂ) * I) ≠ 0 :=
    (riemannZeta_ne_zero_on_horizontal_of_good hc hTpos hTgood).1
  have hcont : ContinuousOn (fun x : ℝ =>
      (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
        Phi g ((x : ℂ) + (T : ℂ) * I)) (Set.Icc (1 / 2) c) :=
    continuousOn_horizontal_F hg hc (by linarith : T ≠ 0) hno
  have hcont_left : ContinuousOn (fun x : ℝ =>
      (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
        Phi g ((x : ℂ) + (T : ℂ) * I)) (Set.Icc (1 / 2) aT) :=
    hcont.mono (fun x hx => ⟨hx.1, le_trans hx.2 hTc⟩)
  have hcont_right : ContinuousOn (fun x : ℝ =>
      (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
        Phi g ((x : ℂ) + (T : ℂ) * I)) (Set.Icc aT c) :=
    hcont.mono (fun x hx => ⟨le_trans haT_ge hx.1, hx.2⟩)
  have hint_left : IntervalIntegrable (fun x : ℝ =>
      (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
        Phi g ((x : ℂ) + (T : ℂ) * I)) volume (1 / 2) aT := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith : (1 / 2 : ℝ) ≤ aT)]
    exact hcont_left
  have hint_right : IntervalIntegrable (fun x : ℝ =>
      (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
        Phi g ((x : ℂ) + (T : ℂ) * I)) volume aT c := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hTc]
    exact hcont_right
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_left hint_right
  -- right bound
  have hright_bound : ‖∫ x in aT..c,
        (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
          Phi g ((x : ℂ) + (T : ℂ) * I)‖
      ≤ (c - aT) * (32 * WeilZeroFree.chebC * T ^ (1 / 2 : ℝ)) * Cg / (1 + T ^ 2) := by
    apply WeilContourShift.norm_horizontal_integral_le (g := g) hg
      (a := aT) (b := c) (D := 32 * WeilZeroFree.chebC * T ^ (1 / 2 : ℝ)) (Y := T) (Cg := Cg)
      hTc (by
        have hc0 := WeilZeroFree.chebC_pos
        positivity) hCgnn
    · intro s hs0 hs1
      exact hPhi s (le_trans haT_ge hs0) hs1
    · intro σ hσ1 hσ2
      exact WeilZeroFree.norm_logDeriv_le_right hT2 (by rw [haTdef] at hσ1; exact hσ1)
  have hc_le : (c - aT) ≤ c := by linarith [haT_ge]
  have hright_bound2 : ‖∫ x in aT..c,
        (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
          Phi g ((x : ℂ) + (T : ℂ) * I)‖
      ≤ c * (32 * WeilZeroFree.chebC) * Cg * T ^ (1 / 2 : ℝ) / (1 + T ^ 2) := by
    refine le_trans hright_bound ?_
    have hDnn : 0 ≤ 32 * WeilZeroFree.chebC * T ^ (1 / 2 : ℝ) := by
      have := WeilZeroFree.chebC_pos; positivity
    have hstep : (c - aT) * (32 * WeilZeroFree.chebC * T ^ (1 / 2 : ℝ)) * Cg / (1 + T ^ 2)
        ≤ c * (32 * WeilZeroFree.chebC * T ^ (1 / 2 : ℝ)) * Cg / (1 + T ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hCgnn
      exact mul_le_mul_of_nonneg_right hc_le hDnn
    calc (c - aT) * (32 * WeilZeroFree.chebC * T ^ (1 / 2 : ℝ)) * Cg / (1 + T ^ 2)
        ≤ c * (32 * WeilZeroFree.chebC * T ^ (1 / 2 : ℝ)) * Cg / (1 + T ^ 2) := hstep
      _ = c * (32 * WeilZeroFree.chebC) * Cg * T ^ (1 / 2 : ℝ) / (1 + T ^ 2) := by ring
  have htop_bound : ‖∫ x in (1 / 2)..c,
        (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
          Phi g ((x : ℂ) + (T : ℂ) * I)‖
      ≤ ‖∫ x in (1 / 2)..aT,
            (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
              Phi g ((x : ℂ) + (T : ℂ) * I)‖
        + c * (32 * WeilZeroFree.chebC) * Cg * T ^ (1 / 2 : ℝ) / (1 + T ^ 2) := by
    rw [← hsplit]
    refine le_trans (norm_add_le _ _) ?_
    exact add_le_add le_rfl hright_bound2
  -- conjugate symmetry of the bottom edge
  have hbot_eq : (∫ x in (1 / 2)..c,
        (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) *
          Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * I))
      = starRingEnd ℂ (∫ x in (1 / 2)..c,
        (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
          Phi g ((x : ℂ) + (T : ℂ) * I)) :=
    WeilFourier.horizontal_minus_eq_conj_plus g (by linarith : (1 / 2 : ℝ) ≤ c)
  have hnorm_bot : ‖∫ x in (1 / 2)..c,
        (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) *
          Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖
      = ‖∫ x in (1 / 2)..c,
        (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
          Phi g ((x : ℂ) + (T : ℂ) * I)‖ := by
    rw [hbot_eq, norm_conj]
  -- estimate `hcorrHalf`
  have hcoef : ‖(1 / (2 * (Real.pi : ℂ) * I))‖ ≤ 1 := by
    have hnorm : ‖(1 / (2 * (Real.pi : ℂ) * I))‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        abs_of_pos Real.pi_pos]
    rw [hnorm, div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  have hhcorr : ‖hcorrHalf g c T‖
      ≤ 2 * ‖∫ x in (1 / 2)..c,
        (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
          Phi g ((x : ℂ) + (T : ℂ) * I)‖ := by
    have h1 : ‖hcorrHalf g c T‖
        ≤ ‖(1 / (2 * (Real.pi : ℂ) * I))‖ *
            (‖∫ x in (1 / 2)..c,
              (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) *
                Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖
             + ‖∫ x in (1 / 2)..c,
              (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
                Phi g ((x : ℂ) + (T : ℂ) * I)‖) := by
      have hEq : hcorrHalf g c T = (1 / (2 * (Real.pi : ℂ) * I)) *
          ((∫ x in (1 / 2)..c,
              (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) *
                Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
            (∫ x in (1 / 2)..c,
              (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
                Phi g ((x : ℂ) + (T : ℂ) * I))) := rfl
      rw [hEq, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact norm_sub_le _ _
    rw [hnorm_bot] at h1
    refine le_trans h1 ?_
    have h2 : ‖(1 / (2 * (Real.pi : ℂ) * I))‖ *
        (‖∫ x in (1 / 2)..c,
          (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
            Phi g ((x : ℂ) + (T : ℂ) * I)‖ +
         ‖∫ x in (1 / 2)..c,
          (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
            Phi g ((x : ℂ) + (T : ℂ) * I)‖)
        ≤ 1 * (2 * ‖∫ x in (1 / 2)..c,
          (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
            Phi g ((x : ℂ) + (T : ℂ) * I)‖) := by
      rw [← two_mul]
      exact mul_le_mul hcoef le_rfl (by positivity) zero_le_one
    linarith
  refine le_trans hhcorr ?_
  -- `2 ‖top‖ ≤ 2 ‖left‖ + 2 * R`, and `2 * c * 32 * chebC * Cg = 64 * c * chebC * Cg`
  have hRnonneg : 0 ≤ c * (32 * WeilZeroFree.chebC) * Cg * T ^ (1 / 2 : ℝ) / (1 + T ^ 2) := by
    have := WeilZeroFree.chebC_pos
    positivity
  have h2top := htop_bound
  have hmul := mul_le_mul_of_nonneg_left h2top (by norm_num : (0 : ℝ) ≤ 2)
  calc 2 * ‖∫ x in (1 / 2)..c, _‖
      ≤ 2 * (‖∫ x in (1 / 2)..aT, _‖
          + c * (32 * WeilZeroFree.chebC) * Cg * T ^ (1 / 2 : ℝ) / (1 + T ^ 2)) := hmul
    _ = 2 * ‖∫ x in (1 / 2)..aT, _‖
          + 2 * (c * (32 * WeilZeroFree.chebC) * Cg * T ^ (1 / 2 : ℝ) / (1 + T ^ 2)) := by ring
    _ ≤ 2 * ‖∫ x in (1 / 2)..aT, _‖
          + (64 * c * WeilZeroFree.chebC * Cg) * T ^ (1 / 2 : ℝ) / (1 + T ^ 2) := by
        have heq : 2 * (c * (32 * WeilZeroFree.chebC) * Cg * T ^ (1 / 2 : ℝ) / (1 + T ^ 2))
            = (64 * c * WeilZeroFree.chebC * Cg) * T ^ (1 / 2 : ℝ) / (1 + T ^ 2) := by ring
        linarith

/-- **Integrated formulation implies `ContourShiftMult`**: the horizontal-edge vanishing on
the critical part `1/2 ≤ σ ≤ 1 + 1/(2 log T)` plus the unconditional right-substrip bound
give the multiplicity-corrected contour shift. -/
theorem contourShiftMult_of_leftHorizontalEdgeVanishing
    (hL : WeilZeroFree.LeftHorizontalEdgeVanishing) : ContourShiftMult := by
  intro g hg c hc
  have hB : CriticalLineBoundaryLimit := criticalLineBoundaryLimit_proved
  obtain ⟨C, hCnn, hbound⟩ := exists_hcorrHalf_bound_integrated (g := g) hg hc
  -- the error majorant tends to zero
  let err : ℝ → ℝ := fun T =>
    2 * ‖∫ x in (1 / 2)..(1 + 1 / (2 * Real.log T)),
      (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
        Phi g ((x : ℂ) + (T : ℂ) * I)‖
    + C * T ^ (1 / 2 : ℝ) / (1 + T ^ 2)
  have herr : Tendsto err atTop (𝓝 0) := by
    have hleft : Tendsto (fun T : ℝ =>
        2 * ‖∫ x in (1 / 2)..(1 + 1 / (2 * Real.log T)),
          (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
            Phi g ((x : ℂ) + (T : ℂ) * I)‖) atTop (𝓝 0) := by
      have hnorm := (hL g hg c hc).norm
      have h0 : (0 : ℝ) = ‖(0 : ℂ)‖ := by simp
      rw [h0]
      simpa [Function.comp_def, Real.norm_eq_abs] using hnorm.const_mul 2
    have hright : Tendsto (fun T : ℝ =>
        C * T ^ (1 / 2 : ℝ) / (1 + T ^ 2)) atTop (𝓝 0) := by
      have hmaj : Tendsto (fun T : ℝ => C * T ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
        have h := (tendsto_rpow_neg_atTop (y := (3 / 2 : ℝ)) (by norm_num)).const_mul C
        simpa [neg_neg] using h
      refine squeeze_zero' ?_ ?_ hmaj
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
        have := WeilZeroFree.chebC_pos
        have hC : 0 ≤ C := hCnn
        positivity
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
        have hTpos : 0 < T := by linarith
        have hle : T ^ (1 / 2 : ℝ) / (1 + T ^ 2) ≤ T ^ (-(3 / 2 : ℝ)) := by
          have hden : T ^ 2 ≤ 1 + T ^ 2 := by nlinarith [sq_nonneg T]
          have hdiv : T ^ (1 / 2 : ℝ) / (1 + T ^ 2) ≤ T ^ (1 / 2 : ℝ) / T ^ 2 := by
            apply div_le_div_of_nonneg_left (Real.rpow_nonneg (le_of_lt hTpos) _) (by positivity) hden
          have heq : T ^ (1 / 2 : ℝ) / T ^ 2 = T ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_natCast T 2, ← Real.rpow_sub hTpos]
            congr 1
            ring
          linarith
        have := mul_le_mul_of_nonneg_left hle hCnn
        simpa [mul_div_assoc, mul_comm, mul_left_comm] using this
    simpa [err] using hleft.add hright
  -- bound at non-exceptional heights
  have hgen : ∀ᶠ T : ℝ in atTop, ¬ WeilHeight.ExceptionalHeight T →
      ‖WeilHeight.contourErrMult g c T‖ ≤ err T := by
    filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with T hb hT1 hTgood
    have hTpos : 0 < T := by linarith
    have hre := contourErrMult_re_eq_neg_hcorr' hB hg hc hTpos hTgood
    have him := contourErrMult_im_zero hg hc T
    have hnorm : ‖WeilHeight.contourErrMult g c T‖ = |(WeilHeight.contourErrMult g c T).re| :=
      norm_eq_abs_re_of_im_zero him
    rw [hnorm, hre, abs_neg]
    exact le_trans (Complex.abs_re_le_norm _) (hb hTgood)
  have htend := WeilHeight.tendsto_contourErrMult_of_generic hg hc herr hgen
  simpa [WeilHeight.contourErrMult] using htend

/-- **Pointwise version on the reduced strip**: polynomial growth of `ζ'/ζ` only on
`1/2 ≤ σ ≤ 1 + 1/(2 log T)` at non-exceptional heights `T ≥ 2`.  (Note: like the literal
`HorizontalGrowthBoundStrip`, this pointwise statement is still expected to fail near a
non-exceptional height close to a zero ordinate; the integrated formulation
`LeftHorizontalEdgeVanishing` above avoids this.) -/
def LeftStripGrowthBound : Prop :=
  ∀ c : ℝ, 1 < c → ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℝ, A < 1 ∧
    ∀ T : ℝ, 2 ≤ T → ¬ WeilHeight.ExceptionalHeight T → ∀ σ : ℝ,
      1 / 2 ≤ σ → σ ≤ 1 + 1 / (2 * Real.log T) →
        ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖ ≤ C * T ^ A

/-- The reduced pointwise strip bound implies the original `HorizontalGrowthBoundStrip`,
using the unconditional right-substrip bound `RightStrip.norm_logDeriv_le_right`. -/
theorem horizontalGrowthBoundStrip_of_leftStripGrowthBound
    (hL : LeftStripGrowthBound) : HorizontalGrowthBoundStrip := by
  intro c hc
  obtain ⟨C1, hC1nn, A1, hA1, h1⟩ := hL c hc
  let A : ℝ := max A1 (1 / 2)
  have hA : A < 1 := max_lt hA1 (by norm_num)
  let C : ℝ := max C1 (32 * WeilZeroFree.chebC)
  have hCnn : 0 ≤ C := by
    refine le_trans hC1nn (le_max_left _ _)
  refine ⟨C, hCnn, A, hA, fun T hT hTgood σ hσ1 hσc => ?_⟩
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hplus : ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖ ≤ C * T ^ A := by
    by_cases hsplit : σ ≤ 1 + 1 / (2 * Real.log T)
    · have hb := h1 T hT hTgood σ hσ1 hsplit
      have hTA1 : T ^ A1 ≤ T ^ A := by
        apply Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ T)
        exact le_max_left _ _
      calc ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖ ≤ C1 * T ^ A1 := hb
        _ ≤ C * T ^ A1 := mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg (by linarith) _)
        _ ≤ C * T ^ A := mul_le_mul_of_nonneg_left hTA1 hCnn
    · push_neg at hsplit
      have hb := WeilZeroFree.norm_logDeriv_le_right hT (le_of_lt hsplit)
      have hTA : (1 / 2 : ℝ) ≤ A := le_max_right _ _
      have hpow : T ^ (1 / 2 : ℝ) ≤ T ^ A :=
        Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ T) hTA
      calc ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖
          ≤ 32 * WeilZeroFree.chebC * T ^ (1 / 2 : ℝ) := hb
        _ ≤ C * T ^ A := by
            apply mul_le_mul
            · exact le_max_right _ _
            · exact hpow
            · exact Real.rpow_nonneg (by linarith) _
            · have := WeilZeroFree.chebC_pos; positivity
  refine ⟨hplus, ?_⟩
  have hconj := WeilFourier.norm_logDeriv_riemannZeta_conj_arg σ T
  rw [hconj] at hplus
  exact hplus

theorem contourShiftMult_of_leftStripGrowthBound
    (hL : LeftStripGrowthBound) : ContourShiftMult :=
  contourShiftMult_of_horizontalGrowthBoundStrip
    (horizontalGrowthBoundStrip_of_leftStripGrowthBound hL)

theorem explicitFormula31Mult_of_leftStripGrowthBound
    (hL : LeftStripGrowthBound) : ExplicitFormula31Mult :=
  contourShiftMult_iff_explicitFormula31Mult.mp (contourShiftMult_of_leftStripGrowthBound hL)

theorem contourShiftReal_of_leftStripGrowthBound_and_simple
    (hL : LeftStripGrowthBound) (hS : SimpleNontrivialZeros) : ContourShiftReal :=
  contourShiftReal_of_mult hS (contourShiftMult_of_leftStripGrowthBound hL)

theorem explicitFormula31Mult_of_leftHorizontalEdgeVanishing
    (hL : WeilZeroFree.LeftHorizontalEdgeVanishing) : ExplicitFormula31Mult :=
  contourShiftMult_iff_explicitFormula31Mult.mp
    (contourShiftMult_of_leftHorizontalEdgeVanishing hL)

theorem contourShiftReal_of_leftHorizontalEdgeVanishing_and_simple
    (hL : WeilZeroFree.LeftHorizontalEdgeVanishing) (hS : SimpleNontrivialZeros) :
    ContourShiftReal :=
  contourShiftReal_of_mult hS (contourShiftMult_of_leftHorizontalEdgeVanishing hL)

theorem explicitFormula31_of_leftHorizontalEdgeVanishing_and_simple
    (hL : WeilZeroFree.LeftHorizontalEdgeVanishing) (hS : SimpleNontrivialZeros) :
    WeilEF.ExplicitFormula31 :=
  explicitFormula31_of_contourMult_simple hS
    (contourShiftMult_of_leftHorizontalEdgeVanishing hL)


end WeilCritLineRe
