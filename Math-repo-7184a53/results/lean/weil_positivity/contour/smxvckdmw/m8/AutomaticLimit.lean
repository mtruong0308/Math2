import Equivalence
import ZeroSumConvergence

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilCritLineRe

open WeilEF WeilContour

/-- The archimedean real-part truncation, complexified, tends to half the archimedean
integral. -/
lemma tendsto_critLineRePartial_complex {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Tendsto (fun T : ℝ => (critLineRePartial g T : ℂ)) atTop
      (𝓝 (((archIntegral g / 2 : ℝ) : ℂ))) := by
  have hC2 : Tendsto (fun T : ℝ => 2 * (critLineRePartial g T : ℂ)) atTop
      (𝓝 ((archIntegral g : ℝ) : ℂ)) := by
    have h := (Complex.continuous_ofReal.tendsto (archIntegral g)).comp
      (tendsto_two_mul_critLineRePartial hg)
    simpa [Function.comp_def, Complex.ofReal_mul, Complex.ofReal_ofNat] using h
  have h := hC2.const_mul (1 / 2 : ℂ)
  have hval : (1 / 2 : ℂ) * ((archIntegral g : ℝ) : ℂ) =
      ((archIntegral g / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hval] at h
  refine h.congr ?_
  intro T
  push_cast
  ring

/-- The value of the truncated prime-power sum at `c > 1`: `primeSumGen g / 2` written as
an absolutely convergent Dirichlet series. -/
lemma primeSumGen_eq_two_mul_tsum {g : ℝ → ℝ} (hg : EvenRealTest g) :
    primeSumGen g = 2 * ∑' n : ℕ,
      ArithmeticFunction.vonMangoldt n / Real.sqrt n * g (Real.log n) := by
  simp only [primeSumGen]
  have hfun : (fun n : ℕ => ArithmeticFunction.vonMangoldt n / Real.sqrt n *
        (g (Real.log n) + g (-Real.log n))) =
      fun n : ℕ => 2 * (ArithmeticFunction.vonMangoldt n / Real.sqrt n * g (Real.log n)) := by
    funext n
    rw [hg.even (Real.log n)]
    ring
  rw [hfun]
  exact tsum_mul_left

/-- **Mellin–Perron in Dirichlet-series form**: for every `c > 1`,
`lineIntegralTrunc g c T → ∑_{n≥1} Λ(n)/√n · g(log n)`. -/
theorem tendsto_lineIntegralTrunc_eq_tsum {g : ℝ → ℝ} (hg : EvenRealTest g)
    {c : ℝ} (hc : 1 < c) :
    Tendsto (fun T : ℝ => lineIntegralTrunc g c T) atTop
      (𝓝 (((∑' n : ℕ,
        ArithmeticFunction.vonMangoldt n / Real.sqrt n * g (Real.log n)) : ℝ) : ℂ)) := by
  have h := WeilMP.mellinPerron g hg c hc
  have hval : ((primeSumGen g / 2 : ℝ) : ℂ) =
      ((∑' n : ℕ,
        ArithmeticFunction.vonMangoldt n / Real.sqrt n * g (Real.log n)) : ℝ) := by
    congr 1
    rw [primeSumGen_eq_two_mul_tsum hg]
    ring
  rwa [hval] at h

/-- The multiplicity-corrected contour error `E_mult(T)` has a limit for every test
function and every `c > 1`; `ContourShiftMult` states that this limit is `0`. -/
theorem exists_tendsto_contourErrorMult {g : ℝ → ℝ} (hg : EvenRealTest g)
    (c : ℝ) (hc : 1 < c) :
    ∃ L : ℂ, Tendsto (fun T : ℝ =>
      lineIntegralTrunc g c T
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
        - (critLineRePartial g T : ℂ)) atTop (𝓝 L) := by
  obtain ⟨L0, hL0⟩ := TargetA.exists_tendsto_multiplicity_zeroSum hg
  have hL0' : Tendsto (fun T : ℝ =>
      ∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ) atTop (𝓝 L0) := by
    simpa [zeroMult] using hL0
  have hP : Tendsto (fun T : ℝ => lineIntegralTrunc g c T) atTop
      (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ)) := WeilMP.mellinPerron g hg c hc
  have hC := tendsto_critLineRePartial_complex hg
  have hBS := ballStripAgreementMult_of_multZeroCounting
    multZeroCountingBound_unconditional g hg
  have hSstr : Tendsto (fun T : ℝ => ∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) atTop
      (𝓝 L0) := by
    have h := hL0'.add hBS
    rw [add_zero] at h
    refine h.congr ?_
    intro T
    ring
  have hSw : Tendsto (fun T : ℝ =>
      ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) atTop
      (𝓝 ((1 / 2 : ℂ) * L0)) := by
    have h := hSstr.const_mul (1 / 2 : ℂ)
    refine h.congr ?_
    intro T
    rw [sum_strip_weighted_mult g hg T]
  have hconst : Tendsto (fun _ : ℝ => Phi g 1) atTop (𝓝 (Phi g 1)) := tendsto_const_nhds
  have h1 := (hP.sub hconst).add hSw
  have h2 := h1.sub hC
  refine ⟨((primeSumGen g / 2 : ℝ) : ℂ) - Phi g 1 + (1 / 2 : ℂ) * L0 -
      ((archIntegral g / 2 : ℝ) : ℂ), ?_⟩
  refine h2.congr ?_
  intro T
  ring

/-- The literal contour error `E_real(T)` has a limit for every test function and every
`c > 1`; `ContourShiftReal` states that this limit is `0`. -/
theorem exists_tendsto_contourErrorReal {g : ℝ → ℝ} (hg : EvenRealTest g)
    (c : ℝ) (hc : 1 < c) :
    ∃ L : ℂ, Tendsto (fun T : ℝ =>
      lineIntegralTrunc g c T
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
        - (critLineRePartial g T : ℂ)) atTop (𝓝 L) := by
  obtain ⟨L0, hL0⟩ := TargetA.exists_tendsto_zeroSum hg
  have hP : Tendsto (fun T : ℝ => lineIntegralTrunc g c T) atTop
      (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ)) := WeilMP.mellinPerron g hg c hc
  have hC := tendsto_critLineRePartial_complex hg
  have hBS := WeilBallStrip.ballStripAgreement_of_zeroCounting
    TargetA.zeroCountingBound g hg
  have hSstr : Tendsto (fun T : ℝ => ∑ ρ ∈ stripSet T, Phi g ρ) atTop
      (𝓝 L0) := by
    have h := hL0.add hBS
    rw [add_zero] at h
    refine h.congr ?_
    intro T
    ring
  have hSw : Tendsto (fun T : ℝ =>
      ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ) atTop
      (𝓝 ((1 / 2 : ℂ) * L0)) := by
    have h := hSstr.const_mul (1 / 2 : ℂ)
    refine h.congr ?_
    intro T
    rw [sum_strip_weighted g hg T]
  have hconst : Tendsto (fun _ : ℝ => Phi g 1) atTop (𝓝 (Phi g 1)) := tendsto_const_nhds
  have h1 := (hP.sub hconst).add hSw
  have h2 := h1.sub hC
  refine ⟨((primeSumGen g / 2 : ℝ) : ℂ) - Phi g 1 + (1 / 2 : ℂ) * L0 -
      ((archIntegral g / 2 : ℝ) : ℂ), ?_⟩
  refine h2.congr ?_
  intro T
  ring

/-- Pointwise in `(g, c)`, vanishing of the multiplicity-corrected contour error is
equivalent to the zero sum converging to its explicit-formula value. -/
theorem tendsto_contourErrorMult_zero_iff_zeroSum
    {g : ℝ → ℝ} (hg : EvenRealTest g) (c : ℝ) (hc : 1 < c) :
    Tendsto (fun T : ℝ =>
      lineIntegralTrunc g c T
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
        - (critLineRePartial g T : ℂ)) atTop (𝓝 0) ↔
    Tendsto (fun T : ℝ => ∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ) atTop
      (𝓝 (2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ))) := by
  constructor
  · intro hE
    have hP : Tendsto (fun T : ℝ => lineIntegralTrunc g c T) atTop
        (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ)) := WeilMP.mellinPerron g hg c hc
    have hC := tendsto_critLineRePartial_complex hg
    have hBS := ballStripAgreementMult_of_multZeroCounting
      multZeroCountingBound_unconditional g hg
    have hzero_eq : ∀ T : ℝ, zeroSide31Mult g T =
        2 * lineIntegralTrunc g c T - 2 * (critLineRePartial g T : ℂ)
          - 2 * (lineIntegralTrunc g c T
              - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
              - (critLineRePartial g T : ℂ))
          + ((∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) -
              (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ)) := by
      intro T
      have hw := sum_strip_weighted_mult g hg T
      simp only [zeroSide31Mult]
      rw [← Phi_one_eq_Phi_zero g hg.even]
      rw [hw]
      ring
    have hlim := ((hP.const_mul 2).sub (hC.const_mul 2)).sub (hE.const_mul 2) |>.add hBS
    have hval : 2 * ((primeSumGen g / 2 : ℝ) : ℂ) -
        2 * ((archIntegral g / 2 : ℝ) : ℂ) - 2 * 0 + 0 =
        ((primeSumGen g - archIntegral g : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hval] at hlim
    have hZ : Tendsto (fun T : ℝ => zeroSide31Mult g T) atTop
        (𝓝 ((primeSumGen g - archIntegral g : ℝ) : ℂ)) :=
      hlim.congr (fun T => (hzero_eq T).symm)
    have hconst : Tendsto (fun _ : ℝ => 2 * Phi g 1) atTop (𝓝 (2 * Phi g 1)) :=
      tendsto_const_nhds
    have hZw : ∀ T : ℝ, zeroSide31Mult g T =
        2 * Phi g 1 - ∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ := by
      intro T
      simp only [zeroSide31Mult]
      rw [Phi_one_eq_Phi_zero g hg.even]
      ring
    have h := hconst.sub hZ
    refine h.congr ?_
    intro T
    rw [hZw T]
    ring
  · intro hZ
    have hP : Tendsto (fun T : ℝ => lineIntegralTrunc g c T) atTop
        (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ)) := WeilMP.mellinPerron g hg c hc
    have hC := tendsto_critLineRePartial_complex hg
    have hBS := ballStripAgreementMult_of_multZeroCounting
      multZeroCountingBound_unconditional g hg
    have hSstr : Tendsto (fun T : ℝ => ∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) atTop
        (𝓝 (2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ))) := by
      have h := hZ.add hBS
      rw [add_zero] at h
      refine h.congr ?_
      intro T
      ring
    have hSw : Tendsto (fun T : ℝ =>
        ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) atTop
        (𝓝 ((1 / 2 : ℂ) *
          (2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ)))) := by
      have h := hSstr.const_mul (1 / 2 : ℂ)
      refine h.congr ?_
      intro T
      rw [sum_strip_weighted_mult g hg T]
    have hconst : Tendsto (fun _ : ℝ => Phi g 1) atTop (𝓝 (Phi g 1)) := tendsto_const_nhds
    have h1 := (hP.sub hconst).add hSw
    have h2 := h1.sub hC
    have hzero : ((primeSumGen g / 2 : ℝ) : ℂ) - Phi g 1 +
        (1 / 2 : ℂ) * (2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ)) -
        ((archIntegral g / 2 : ℝ) : ℂ) = 0 := by
      push_cast
      ring
    rw [hzero] at h2
    refine h2.congr ?_
    intro T
    ring

/-- Pointwise in `(g, c)`, vanishing of the literal contour error is equivalent to the
distinct-zero sum converging to its explicit-formula value. -/
theorem tendsto_contourErrorReal_zero_iff_zeroSum
    {g : ℝ → ℝ} (hg : EvenRealTest g) (c : ℝ) (hc : 1 < c) :
    Tendsto (fun T : ℝ =>
      lineIntegralTrunc g c T
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
        - (critLineRePartial g T : ℂ)) atTop (𝓝 0) ↔
    Tendsto (fun T : ℝ => ∑ ρ ∈ zeroSet T, Phi g ρ) atTop
      (𝓝 (2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ))) := by
  constructor
  · intro hE
    have hP : Tendsto (fun T : ℝ => lineIntegralTrunc g c T) atTop
        (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ)) := WeilMP.mellinPerron g hg c hc
    have hC := tendsto_critLineRePartial_complex hg
    have hBS := WeilBallStrip.ballStripAgreement_of_zeroCounting
      TargetA.zeroCountingBound g hg
    have hzero_eq : ∀ T : ℝ, zeroSide31 g T =
        2 * lineIntegralTrunc g c T - 2 * (critLineRePartial g T : ℂ)
          - 2 * (lineIntegralTrunc g c T
              - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
              - (critLineRePartial g T : ℂ))
          + ((∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ)) := by
      intro T
      have hw := sum_strip_weighted g hg T
      simp only [zeroSide31]
      rw [← Phi_one_eq_Phi_zero g hg.even]
      rw [hw]
      ring
    have hlim := ((hP.const_mul 2).sub (hC.const_mul 2)).sub (hE.const_mul 2) |>.add hBS
    have hval : 2 * ((primeSumGen g / 2 : ℝ) : ℂ) -
        2 * ((archIntegral g / 2 : ℝ) : ℂ) - 2 * 0 + 0 =
        ((primeSumGen g - archIntegral g : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hval] at hlim
    have hZ : Tendsto (fun T : ℝ => zeroSide31 g T) atTop
        (𝓝 ((primeSumGen g - archIntegral g : ℝ) : ℂ)) :=
      hlim.congr (fun T => (hzero_eq T).symm)
    have hconst : Tendsto (fun _ : ℝ => 2 * Phi g 1) atTop (𝓝 (2 * Phi g 1)) :=
      tendsto_const_nhds
    have hZw : ∀ T : ℝ, zeroSide31 g T =
        2 * Phi g 1 - ∑ ρ ∈ zeroSet T, Phi g ρ := by
      intro T
      simp only [zeroSide31]
      rw [← Phi_one_eq_Phi_zero g hg.even]
      ring
    have h := hconst.sub hZ
    refine h.congr ?_
    intro T
    rw [hZw T]
    ring
  · intro hZ
    have hP : Tendsto (fun T : ℝ => lineIntegralTrunc g c T) atTop
        (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ)) := WeilMP.mellinPerron g hg c hc
    have hC := tendsto_critLineRePartial_complex hg
    have hBS := WeilBallStrip.ballStripAgreement_of_zeroCounting
      TargetA.zeroCountingBound g hg
    have hSstr : Tendsto (fun T : ℝ => ∑ ρ ∈ stripSet T, Phi g ρ) atTop
        (𝓝 (2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ))) := by
      have h := hZ.add hBS
      rw [add_zero] at h
      refine h.congr ?_
      intro T
      ring
    have hSw : Tendsto (fun T : ℝ =>
        ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ) atTop
        (𝓝 ((1 / 2 : ℂ) *
          (2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ)))) := by
      have h := hSstr.const_mul (1 / 2 : ℂ)
      refine h.congr ?_
      intro T
      rw [sum_strip_weighted g hg T]
    have hconst : Tendsto (fun _ : ℝ => Phi g 1) atTop (𝓝 (Phi g 1)) := tendsto_const_nhds
    have h1 := (hP.sub hconst).add hSw
    have h2 := h1.sub hC
    have hzero : ((primeSumGen g / 2 : ℝ) : ℂ) - Phi g 1 +
        (1 / 2 : ℂ) * (2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ)) -
        ((archIntegral g / 2 : ℝ) : ℂ) = 0 := by
      push_cast
      ring
    rw [hzero] at h2
    refine h2.congr ?_
    intro T
    ring

end WeilCritLineRe
