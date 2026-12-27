import PositiveDefinite

open Real Filter MeasureTheory Complex
open scoped Topology Convolution ContDiff

open Classical

namespace WeilCV

open WeilEF

/-! ## The Weil functional `Λ` in geometric form -/

/-- The Weil functional in its explicit geometric form:
`Λ h = 2 Re Φ_h(1) − primeSum h + archIntegral h`.  By `Lambda_eq_tendsto_mult` it equals the
limit of the multiplicity-weighted zero sums `∑_{ρ ∈ zeroSet T} m_ρ Φ_h(ρ)`. -/
noncomputable def Lambda (h : ℝ → ℝ) : ℝ :=
  2 * (Phi h 1).re - primeSum h + archIntegral h

/-- The explicit formula (in its unconditional multiplicity-weighted form) identifies `Λ` as
the limit of the zero sums `∑_{ρ ∈ zeroSet T} m_ρ Φ_h(ρ)`. -/
theorem Lambda_eq_tendsto_mult {h : ℝ → ℝ} (hh : EvenRealTest h) :
    Tendsto (fun T : ℝ => (∑ ρ ∈ zeroSet T, WeilCritLineRe.zeroMult ρ * Phi h ρ).re) atTop
      (𝓝 (Lambda h)) := by
  have hEF := GoodHeight.explicitFormula31Mult_unconditional h hh
  have hzw : ∀ T : ℝ, WeilCritLineRe.zeroSide31Mult h T
      = Phi h 1 + Phi h 0 - ∑ ρ ∈ zeroSet T, WeilCritLineRe.zeroMult ρ * Phi h ρ := by
    intro T; simp only [WeilCritLineRe.zeroSide31Mult]
  have hsum : Tendsto (fun T : ℝ => ∑ ρ ∈ zeroSet T, WeilCritLineRe.zeroMult ρ * Phi h ρ)
      atTop (𝓝 (Phi h 1 + Phi h 0 - ((primeSumGen h - archIntegral h : ℝ) : ℂ))) := by
    have hconst : Tendsto (fun _ : ℝ => Phi h 1 + Phi h 0) atTop (𝓝 (Phi h 1 + Phi h 0)) :=
      tendsto_const_nhds
    have h := hconst.sub hEF
    refine h.congr (fun T => ?_)
    rw [hzw T]
    ring
  have hre := (Complex.continuous_re.tendsto _).comp hsum
  have hval : (Phi h 1 + Phi h 0 - ((primeSumGen h - archIntegral h : ℝ) : ℂ)).re
      = Lambda h := by
    rw [Complex.sub_re, Complex.add_re, Complex.ofReal_re, primeSumGen_eq_primeSum hh]
    have h10 : (Phi h 0).re = (Phi h 1).re := by rw [← Phi_one_eq_Phi_zero h hh.even]
    rw [h10]
    simp only [Lambda]
    ring
  rwa [hval] at hre

/-- The multiplicity-weighted zero sum `∑ m_ρ Φ_h(ρ)²` of `h` equals `Λ (convSelf h)`. -/
theorem Lambda_convSelf_geometric {h : ℝ → ℝ} (hh : EvenRealTest h) {L : ℝ} (hL : 0 < L)
    (hsupp : ∀ u : ℝ, L < |u| → h u = 0) :
    Lambda (convSelf h) = geometricSide h L := by
  have hlim := tendsto_re_QmultTrunc_geometric hh hL hsupp
  have hlim2 := Lambda_eq_tendsto_mult (convSelf_evenRealTest hh)
  have heq : (fun T : ℝ =>
        (∑ ρ ∈ zeroSet T, WeilCritLineRe.zeroMult ρ * Phi (convSelf h) ρ).re)
      = fun T : ℝ => (QmultTrunc h T).re := by
    funext T
    simp only [QmultTrunc]
    congr 1
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    rw [Phi_convSelf hh ρ]
  rw [heq] at hlim2
  exact tendsto_nhds_unique hlim2 hlim

/-- With simple zeros, `Λ (convSelf h) = WeilQ h`. -/
theorem Lambda_convSelf_eq_WeilQ_of_simple (hS : WeilCritLineRe.SimpleNontrivialZeros)
    {h : ℝ → ℝ} (hh : EvenRealTest h) : Lambda (convSelf h) = WeilQ h := by
  obtain ⟨R, hR0, hR⟩ := hh.exists_support_radius
  have hL : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsupp : ∀ u : ℝ, max R 1 < |u| → h u = 0 :=
    fun u hu => hR u (lt_of_le_of_lt (le_max_left R 1) hu)
  rw [Lambda_convSelf_geometric hh hL hsupp, weilQ_eq_geometric_of_simple hS hh hL hsupp]

/-- The Fourier transform `ĝ_h(t) = Φ_h(1/2 + i t)` of an even real test function is real. -/
lemma Phi_half_line_real {h : ℝ → ℝ} (hh : EvenRealTest h) (t : ℝ) :
    Phi h (1 / 2 + Complex.I * t)
      = ((Phi h (1 / 2 + Complex.I * t)).re : ℂ) := by
  rw [Phi_critical_line hh t]
  simp

/-- The Fourier transform of a convolution square `convSelf h` is nonnegative everywhere. -/
lemma Phi_convSelf_half_line_nonneg {h : ℝ → ℝ} (hh : EvenRealTest h) (t : ℝ) :
    0 ≤ (Phi (convSelf h) (1 / 2 + Complex.I * t)).re := by
  rw [Phi_convSelf hh, Phi_critical_line hh t]
  simp only [← Complex.ofReal_pow, Complex.ofReal_re]
  exact sq_nonneg _

/-! ## The Bochner–Schwartz hypothesis `HBS` -/

/-- **Bochner–Schwartz hypothesis `HBS`.**

`HBS` consists of three clauses:

1. *Representation*: the Weil functional `Λ` is represented by a positive (locally finite)
   measure `μ` on the real line in the frequency variable,
   `Λ h = ∫ t, Φ_h(1/2 + i t) dμ(t)` for every even real test function `h`;
2. *Identification with the zero distribution* (the explicit formula in its unconditional
   multiplicity-weighted form): for every `h`, `Λ h` is the limit of the zero sums
   `∑_{ρ ∈ zeroSet T} m_ρ Φ_h(ρ)`;
3. *Separation of an off-line zero*: if `ρ` is a zero with `Re ρ ≠ 1/2` then some even real
   test function `g` has nonnegative Fourier transform `Φ_g(1/2 + i ·) ≥ 0` on `ℝ` and
   `Λ g < 0` (so the zero distribution cannot be a positive measure on the line). -/
def HBS : Prop :=
  (∃ μ : Measure ℝ, (∀ K : Set ℝ, IsCompact K → μ K < ⊤) ∧
      ∀ h : ℝ → ℝ, EvenRealTest h →
        Integrable (fun t : ℝ => (Phi h (1 / 2 + Complex.I * t)).re) μ ∧
        Lambda h = ∫ t : ℝ, (Phi h (1 / 2 + Complex.I * t)).re ∂μ)
  ∧ (∀ h : ℝ → ℝ, EvenRealTest h →
        Tendsto (fun T : ℝ => (∑ ρ ∈ zeroSet T, WeilCritLineRe.zeroMult ρ * Phi h ρ).re)
          atTop (𝓝 (Lambda h)))
  ∧ (∀ ρ : ℂ, NontrivialZero ρ → ρ.re ≠ 1 / 2 →
      ∃ g : ℝ → ℝ, EvenRealTest g ∧
        (∀ t : ℝ, 0 ≤ (Phi g (1 / 2 + Complex.I * t)).re) ∧ Lambda g < 0)

/-- **`HBS` implies Weil's converse.**  Under the Bochner–Schwartz representation of `Λ` by a
positive measure on `ℝ`, the separation clause contradicts the representation: a test
function with `Φ_g(1/2 + i ·) ≥ 0` has `∫ Φ_g(1/2 + it) dμ ≥ 0`, so it cannot have
`Λ g < 0`. -/
theorem weilConverse_of_HBS (h : HBS) : WeilConverse := by
  intro _hpos
  by_contra hRH
  obtain ⟨ρ, hρ, hre⟩ := exists_offline_zero_of_not_RH hRH
  obtain ⟨μ, -, hμ⟩ := h.1
  obtain ⟨g, hg, hnonneg, hneg⟩ := h.2.2 ρ hρ hre
  obtain ⟨hint, hval⟩ := hμ g hg
  have hposint : 0 ≤ ∫ t : ℝ, (Phi g (1 / 2 + Complex.I * t)).re ∂μ :=
    integral_nonneg hnonneg
  linarith

/-- The separation clause of `HBS` follows from the existence of a negative value of the
multiplicity-weighted Weil form `Λ (convSelf h)`: the convolution square `convSelf h` has
nonnegative Fourier transform. -/
theorem separation_of_negative_convSelf
    (h : ∃ g : ℝ → ℝ, EvenRealTest g ∧ Lambda (convSelf g) < 0) :
    ∀ ρ : ℂ, NontrivialZero ρ → ρ.re ≠ 1 / 2 →
      ∃ g : ℝ → ℝ, EvenRealTest g ∧
        (∀ t : ℝ, 0 ≤ (Phi g (1 / 2 + Complex.I * t)).re) ∧ Lambda g < 0 := by
  obtain ⟨g, hg, hneg⟩ := h
  intro ρ _hρ _hre
  exact ⟨convSelf g, convSelf_evenRealTest hg, fun t => Phi_convSelf_half_line_nonneg hg t, hneg⟩

/-- **`HBS` implies Weil positivity** (assuming simple zeros to pass from the
multiplicity-weighted form to `WeilQ`): the representing measure is positive. -/
theorem weilPositivity_of_HBS (hS : WeilCritLineRe.SimpleNontrivialZeros) (h : HBS) :
    WeilPositivity := by
  intro f L hf hL
  have hfL : WeilQ f = L := WeilQ_eq_of_tendsto hL
  rw [← hfL]
  rw [← Lambda_convSelf_eq_WeilQ_of_simple hS hf]
  obtain ⟨μ, -, hμ⟩ := h.1
  obtain ⟨hint, hval⟩ := hμ (convSelf f) (convSelf_evenRealTest hf)
  rw [hval]
  exact integral_nonneg (fun t => Phi_convSelf_half_line_nonneg hf t)

end WeilCV
