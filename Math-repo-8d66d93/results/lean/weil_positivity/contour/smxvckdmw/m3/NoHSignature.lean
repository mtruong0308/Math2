import CondAssembly

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilCritLineRe

open WeilEF WeilContour

/-- **Fixed-height real identity**: for a non-exceptional height `T > 0`, the real part of
the multiplicity-corrected contour-shift error equals minus the real part of the
horizontal correction `hcorrHalf`. -/
lemma contourErrMult_re_eq_neg_hcorr_noHSig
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

end WeilCritLineRe
