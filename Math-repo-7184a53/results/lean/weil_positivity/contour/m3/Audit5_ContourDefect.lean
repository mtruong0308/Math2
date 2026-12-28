import Audit4_Simplicity

open Real Filter MeasureTheory Complex
open scoped Topology ContDiff

open Classical

namespace WeilAudit

open WeilEF WeilContour

section ContourShiftDefect

/-- Under `MellinPerron`, `ContourShiftStrip` and `BallStripAgreement`, a critical-line
zero `ρ₀ = 1/2 + i t₀` with `Φ_g(ρ₀) ≠ 0` forces the literal zero side `zeroSide31 g T`
to converge to `primeSumGen g` — NOT to `primeSumGen g - archIntegral g` as
`ExplicitFormula31` asserts. This is because `critLinePartial g T` is the junk value `0`
for `T > |t₀|`, so the literal `ContourShiftStrip` loses the archimedean term. -/
theorem tendsto_zeroSide31_of_critical_zero_of_hypotheses
    (hMP : WeilContour.MellinPerron) (hCS : WeilContour.ContourShiftStrip)
    (hBS : WeilContour.BallStripAgreement)
    {t0 : ℝ} (hζ : riemannZeta (1 / 2 + Complex.I * t0) = 0)
    {g : ℝ → ℝ} (hg : EvenRealTest g)
    (hΦ : Phi g (1 / 2 + Complex.I * t0) ≠ 0) :
    Tendsto (fun T : ℝ => zeroSide31 g T) atTop (𝓝 ((primeSumGen g : ℝ) : ℂ)) := by
  set P : ℂ := ((primeSumGen g / 2 : ℝ) : ℂ) with hPdef
  -- `critLinePartial g T = 0` eventually
  have hcrit0 : ∀ᶠ T : ℝ in atTop, critLinePartial g T = 0 := by
    refine eventually_atTop.mpr ⟨|t0| + 1, fun T hT => ?_⟩
    exact critLinePartial_eq_zero_of_critical_zero hζ hg hΦ (by linarith)
  -- Mellin–Perron limit of the right vertical edge
  have hL : Tendsto (fun T : ℝ => lineIntegralTrunc g 2 T) atTop (𝓝 P) :=
    hMP g hg 2 (by norm_num)
  -- the contour-shift error tends to 0
  have hCSg := hCS g hg 2 (by norm_num)
  -- on the eventual set, `critLinePartial = 0`, so the contour shift says
  -- `lineIntegralTrunc - (Φ 1 - W) → 0`
  set W : ℝ → ℂ := fun T => ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ with hWdef
  have heq : (fun T : ℝ => lineIntegralTrunc g 2 T - (Phi g 1 - W T) - critLinePartial g T)
      =ᶠ[atTop] fun T : ℝ => lineIntegralTrunc g 2 T - (Phi g 1 - W T) := by
    filter_upwards [hcrit0] with T hT
    rw [hT]
    ring
  have hCS0 : Tendsto (fun T : ℝ => lineIntegralTrunc g 2 T - (Phi g 1 - W T))
      atTop (𝓝 0) := hCSg.congr' heq
  -- subtract: `Φ 1 - W → P`
  have hPhiW : Tendsto (fun T : ℝ => Phi g 1 - W T) atTop (𝓝 P) := by
    have h := hL.sub hCS0
    have hfun : (fun T : ℝ => lineIntegralTrunc g 2 T -
        (lineIntegralTrunc g 2 T - (Phi g 1 - W T))) = fun T : ℝ => Phi g 1 - W T := by
      funext T; ring
    rw [hfun] at h
    simpa using h
  -- hence `W → Φ 1 - P`
  have hW : Tendsto W atTop (𝓝 (Phi g 1 - P)) := by
    have h := (tendsto_const_nhds (x := Phi g 1)).sub hPhiW
    have hfun : (fun T : ℝ => Phi g 1 - (Phi g 1 - W T)) = W := by
      funext T; ring
    rwa [hfun] at h
  -- `sum_strip_weighted`: `W = (1/2) * ∑ stripSet Φ`
  set S : ℝ → ℂ := fun T => ∑ ρ ∈ stripSet T, Phi g ρ with hSdef
  have hS : Tendsto S atTop (𝓝 (2 * (Phi g 1 - P))) := by
    have hfun : W = fun T => (1 / 2 : ℂ) * S T := by
      funext T
      exact sum_strip_weighted g hg T
    rw [hfun] at hW
    have h2 := hW.const_mul (2 : ℂ)
    have hfun2 : (fun T : ℝ => (2 : ℂ) * ((1 / 2 : ℂ) * S T)) = S := by
      funext T; ring
    rw [hfun2] at h2
    simpa [mul_comm, mul_left_comm, mul_assoc] using h2
  -- `BallStripAgreement`: `S - Z → 0`, so `Z → 2(Φ 1 - P)`
  set Z : ℝ → ℂ := fun T => ∑ ρ ∈ zeroSet T, Phi g ρ with hZdef
  have hBSg := hBS g hg
  have hZ : Tendsto Z atTop (𝓝 (2 * (Phi g 1 - P))) := by
    have h := hS.sub hBSg
    have hfun : (fun T : ℝ => S T - (S T - Z T)) = Z := by
      funext T; ring
    rw [hfun] at h
    simpa using h
  -- `zeroSide31 g T = 2 Φ 1 - Z T`
  have hzero : ∀ T : ℝ, zeroSide31 g T = 2 * Phi g 1 - Z T := by
    intro T
    unfold zeroSide31
    rw [Phi_one_eq_Phi_zero g hg.even]
    ring
  have hlim : Tendsto (fun T : ℝ => 2 * Phi g 1 - Z T) atTop
      (𝓝 (2 * Phi g 1 - 2 * (Phi g 1 - P))) :=
    (tendsto_const_nhds (x := 2 * Phi g 1)).sub hZ
  have hval : 2 * Phi g 1 - 2 * (Phi g 1 - P) = ((primeSumGen g : ℝ) : ℂ) := by
    rw [hPdef]
    push_cast
    ring
  rw [hval] at hlim
  exact hlim.congr (fun T => (hzero T).symm)

/-- Consequently, if the literal `ExplicitFormula31` also held with a nonzero
archimedean integral, we would get a contradiction. -/
theorem not_explicitFormula31_of_critical_zero_of_hypotheses
    (hMP : WeilContour.MellinPerron) (hCS : WeilContour.ContourShiftStrip)
    (hBS : WeilContour.BallStripAgreement) (hEF : ExplicitFormula31)
    {t0 : ℝ} (hζ : riemannZeta (1 / 2 + Complex.I * t0) = 0)
    {g : ℝ → ℝ} (hg : EvenRealTest g)
    (hΦ : Phi g (1 / 2 + Complex.I * t0) ≠ 0)
    (harch : archIntegral g ≠ 0) : False := by
  have h1 := tendsto_zeroSide31_of_critical_zero_of_hypotheses hMP hCS hBS hζ hg hΦ
  have h2 := hEF g hg
  have heq : ((primeSumGen g : ℝ) : ℂ) =
      ((primeSumGen g - archIntegral g : ℝ) : ℂ) :=
    tendsto_nhds_unique h1 h2
  have hcast : ((archIntegral g : ℝ) : ℂ) = 0 := by
    have := congrArg (fun z : ℂ => z - ((primeSumGen g : ℝ) : ℂ)) heq
    simpa [sub_eq_add_neg] using this.symm
  exact harch (Complex.ofReal_eq_zero.mp hcast)

end ContourShiftDefect

end WeilAudit
