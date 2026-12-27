import Audit3_Multiplicity

open Real Filter MeasureTheory Complex
open scoped Topology ContDiff

open Classical

namespace WeilAudit

open WeilEF WeilContour

section SimplcityAudit

/-- Under RH, the multiplicity defect of `g = f * f` is a nonnegative real number,
explicitly `Σ_ρ (m_ρ - 1) (∫ f(u) cos((Im ρ) u) du)^2`. -/
lemma multiplicityDefect_convSelf_eq_of_RH (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (hf : EvenRealTest f) (T : ℝ) :
    multiplicityDefect (convSelf f) T =
      Complex.ofReal (∑ ρ ∈ zeroSet T, ((zetaZeroMult ρ : ℝ) - 1) *
        (∫ u : ℝ, f u * Real.cos (ρ.im * u)) ^ 2) := by
  unfold multiplicityDefect
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl ?_
  intro ρ hρ
  rw [mem_zeroSet] at hρ
  rw [Phi_convSelf hf ρ, Phi_sq_eq_of_RH hRH hf hρ.2]
  have hm : ((zetaZeroMult ρ : ℂ) - 1) =
      Complex.ofReal ((zetaZeroMult ρ : ℝ) - 1) := by
    push_cast
    ring
  rw [hm, ← Complex.ofReal_mul]

/-- Under RH the multiplicity defect of `convSelf f` is nonnegative. -/
lemma multiplicityDefect_convSelf_re_nonneg_of_RH (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (hf : EvenRealTest f) (T : ℝ) :
    0 ≤ (multiplicityDefect (convSelf f) T).re := by
  rw [multiplicityDefect_convSelf_eq_of_RH hRH hf T, Complex.ofReal_re]
  refine Finset.sum_nonneg ?_
  intro ρ hρ
  rw [mem_zeroSet] at hρ
  have hm : (0 : ℝ) ≤ (zetaZeroMult ρ : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (zetaZeroMult ρ : ℝ) := by
      exact_mod_cast zetaZeroMult_pos hρ.2
    linarith
  exact mul_nonneg hm (sq_nonneg _)

/-- **Key audit**: assuming RH, if `ρ₀` is a zero of multiplicity at least `2` and
`Φ_f(ρ₀) ≠ 0`, then the multiplicity defect of `convSelf f` does not tend to `0`. -/
theorem not_tendsto_multiplicityDefect_convSelf_of_RH
    (hRH : RiemannHypothesis) {ρ0 : ℂ} (hρ0 : NontrivialZero ρ0)
    (hmul : 2 ≤ zetaZeroMult ρ0) {f : ℝ → ℝ} (hf : EvenRealTest f)
    (hΦ : Phi f ρ0 ≠ 0) :
    ¬ Tendsto (fun T : ℝ => multiplicityDefect (convSelf f) T) atTop (𝓝 0) := by
  intro hlim
  have hre : ρ0.re = 1 / 2 := hRH ρ0 hρ0.1 hρ0.2.2 hρ0.2.1
  have hρ0eq : ρ0 = 1 / 2 + Complex.I * (ρ0.im : ℂ) := by
    calc ρ0 = (ρ0.re : ℂ) + (ρ0.im : ℂ) * Complex.I := (Complex.re_add_im ρ0).symm
      _ = (1 / 2 : ℂ) + Complex.I * (ρ0.im : ℂ) := by rw [hre]; push_cast; ring
  have hΦreal : Phi f ρ0 = Complex.ofReal (∫ u : ℝ, f u * Real.cos (ρ0.im * u)) := by
    have h := Phi_critical_line hf ρ0.im
    rwa [← hρ0eq] at h
  have hint_ne : (∫ u : ℝ, f u * Real.cos (ρ0.im * u)) ≠ 0 := by
    intro h
    apply hΦ
    rw [hΦreal, h, Complex.ofReal_zero]
  set c : ℝ := ((zetaZeroMult ρ0 : ℝ) - 1) *
      (∫ u : ℝ, f u * Real.cos (ρ0.im * u)) ^ 2 with hcdef
  have hm1 : (0 : ℝ) < (zetaZeroMult ρ0 : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (zetaZeroMult ρ0 : ℝ) := by exact_mod_cast hmul
    linarith
  have hcpos : 0 < c := by
    rw [hcdef]
    exact mul_pos hm1 (sq_pos_of_ne_zero hint_ne)
  have hev : ∀ᶠ T : ℝ in atTop,
      ‖multiplicityDefect (convSelf f) T‖ < c / 2 := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (c / 2) (by positivity)
    refine eventually_atTop.mpr ⟨N, fun T hT => ?_⟩
    have := hN T hT
    simpa [dist_zero_right] using this
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp hev
  set T : ℝ := max T0 ‖ρ0‖ with hTdef
  have hTge : ‖ρ0‖ ≤ T := le_max_right _ _
  have hT0le : T0 ≤ T := le_max_left _ _
  have hmem : ρ0 ∈ zeroSet T := by
    rw [mem_zeroSet]
    refine ⟨?_, hρ0⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hTge
  have hnonneg : ∀ ρ ∈ zeroSet T, 0 ≤ ((zetaZeroMult ρ : ℝ) - 1) *
      (∫ u : ℝ, f u * Real.cos (ρ.im * u)) ^ 2 := by
    intro ρ hρ
    rw [mem_zeroSet] at hρ
    have hm : (0 : ℝ) ≤ (zetaZeroMult ρ : ℝ) - 1 := by
      have h1 : (1 : ℝ) ≤ (zetaZeroMult ρ : ℝ) := by
        exact_mod_cast zetaZeroMult_pos hρ.2
      linarith
    exact mul_nonneg hm (sq_nonneg _)
  have hsum_ge : c ≤ ∑ ρ ∈ zeroSet T, ((zetaZeroMult ρ : ℝ) - 1) *
      (∫ u : ℝ, f u * Real.cos (ρ.im * u)) ^ 2 := by
    have hsingle := Finset.single_le_sum hnonneg hmem
    simpa [hcdef] using hsingle
  have hRe_ge : c ≤ (multiplicityDefect (convSelf f) T).re := by
    rw [multiplicityDefect_convSelf_eq_of_RH hRH hf T, Complex.ofReal_re]
    exact hsum_ge
  have hsmall : ‖multiplicityDefect (convSelf f) T‖ < c / 2 := hT0 T hT0le
  have hRe_le : (multiplicityDefect (convSelf f) T).re ≤
      ‖multiplicityDefect (convSelf f) T‖ := Complex.re_le_norm _
  linarith

/-- **Main multiplicity audit**: the multiplicity-corrected explicit formula and the
literal distinct-zero explicit formula together imply, under RH, that every nontrivial
zero is simple. Since simplicity of the zeros of `ζ` is a well-known open problem
(even under RH), the literal target `WeilEF.ExplicitFormula31` cannot be expected to
be unconditionally provable without also proving simplicity (modulo the classically
true multiplicity-corrected formula). -/
theorem simple_zeros_of_explicitFormula31_of_mult_of_RH
    (hMult : ExplicitFormula31Mult) (h : ExplicitFormula31)
    (hRH : RiemannHypothesis) :
    ∀ ρ : ℂ, NontrivialZero ρ → zetaZeroMult ρ = 1 := by
  intro ρ0 hρ0
  by_contra hne
  have hmul : 2 ≤ zetaZeroMult ρ0 := by
    have hpos := zetaZeroMult_pos hρ0
    omega
  have hre : ρ0.re = 1 / 2 := hRH ρ0 hρ0.1 hρ0.2.2 hρ0.2.1
  have hρ0eq : ρ0 = 1 / 2 + Complex.I * (ρ0.im : ℂ) := by
    calc ρ0 = (ρ0.re : ℂ) + (ρ0.im : ℂ) * Complex.I := (Complex.re_add_im ρ0).symm
      _ = (1 / 2 : ℂ) + Complex.I * (ρ0.im : ℂ) := by rw [hre]; push_cast; ring
  obtain ⟨f, hf, hΦ⟩ := exists_Phi_ne_zero_critical_line (ρ0.im)
  have hΦ' : Phi f ρ0 ≠ 0 := by
    rwa [hρ0eq]
  have hdef : Tendsto (fun T : ℝ => multiplicityDefect (convSelf f) T) atTop (𝓝 0) := by
    have h1 := h (convSelf f) (convSelf_evenRealTest hf)
    have h2 := hMult (convSelf f) (convSelf_evenRealTest hf)
    have hfun : (fun T : ℝ => multiplicityDefect (convSelf f) T) =
        fun T : ℝ => zeroSide31 (convSelf f) T - zeroSide31Mult (convSelf f) T := by
      funext T
      rw [zeroSide31Mult_eq_zeroSide31_sub_defect]
      ring
    rw [hfun]
    simpa using h1.sub h2
  exact not_tendsto_multiplicityDefect_convSelf_of_RH hRH hρ0 hmul hf hΦ' hdef

/-- Under simplicity, the literal target and the multiplicity-corrected target are
equivalent. -/
theorem explicitFormula31_iff_mult_of_simple
    (hsimple : ∀ ρ : ℂ, NontrivialZero ρ → zetaZeroMult ρ = 1) :
    ExplicitFormula31 ↔ ExplicitFormula31Mult :=
  ⟨fun h => explicitFormula31Mult_of_simple h hsimple,
   fun h => explicitFormula31_of_simple_of_mult h hsimple⟩

end SimplcityAudit

end WeilAudit

namespace WeilAudit

open WeilEF WeilContour

/-- Under RH, given the multiplicity-corrected explicit formula, the literal distinct-zero
explicit formula is equivalent to simplicity of all nontrivial zeros. -/
theorem explicitFormula31_iff_simple_of_mult_of_RH
    (hMult : ExplicitFormula31Mult) (hRH : RiemannHypothesis) :
    ExplicitFormula31 ↔ SimpleNontrivialZeros :=
  ⟨fun h => simple_zeros_of_explicitFormula31_of_mult_of_RH hMult h hRH,
   fun hsimple => explicitFormula31_of_simple_of_mult hMult hsimple⟩

/-- Contrapositive form: assuming the multiplicity-corrected explicit formula and RH,
a multiple zero of `ζ` would refute the literal distinct-zero explicit formula. -/
theorem not_explicitFormula31_of_multipleZero_of_RH
    (hMult : ExplicitFormula31Mult) (hRH : RiemannHypothesis)
    {ρ0 : ℂ} (hρ0 : NontrivialZero ρ0) (hmul : 2 ≤ zetaZeroMult ρ0) :
    ¬ ExplicitFormula31 := by
  intro hEF
  have hsimple := simple_zeros_of_explicitFormula31_of_mult_of_RH hMult hEF hRH ρ0 hρ0
  omega

end WeilAudit
