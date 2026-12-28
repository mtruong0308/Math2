import Orbit
import ArchUnconditional

open Real Filter MeasureTheory Complex
open scoped Topology Convolution ContDiff

open Classical

namespace WeilCV

open WeilEF

/-! ## From a failure of RH to an off-line zero -/

/-- If the Riemann hypothesis fails, there is a nontrivial zero off the critical line. -/
lemma exists_offline_zero_of_not_RH (h : ¬ RiemannHypothesis) :
    ∃ ρ : ℂ, NontrivialZero ρ ∧ ρ.re ≠ 1 / 2 := by
  by_contra hcon
  push Not at hcon
  apply h
  intro s hs htriv hone
  by_contra hre
  exact hre (hcon s ⟨(mem_riemannZetaZeros).mpr hs, hone, htriv⟩)

/-! ## The multiplicity-weighted Weil sum and its unconditional geometric value -/

/-- The multiplicity-weighted truncated Weil sum
`Q_T^mult(f) = ∑_{ρ ∈ zeroSet T} m_ρ Φ_f(ρ)²`. -/
noncomputable def QmultTrunc (f : ℝ → ℝ) (T : ℝ) : ℂ :=
  ∑ ρ ∈ zeroSet T, WeilCritLineRe.zeroMult ρ * (Phi f ρ) ^ 2

lemma primeSumGen_eq_primeSum {g : ℝ → ℝ} (hg : EvenRealTest g) :
    primeSumGen g = primeSum g := by
  simp only [primeSumGen, primeSum]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [hg.even (Real.log n)]
  ring

/-- **The prime-only formula (4.7) in the multiplicity-corrected form, unconditionally**: for
every even real test function `f` supported in `[-L, L]`, the multiplicity-weighted truncated
zero sum converges to the geometric side `geometricSide f L`. -/
theorem tendsto_re_QmultTrunc_geometric {f : ℝ → ℝ} (hf : EvenRealTest f) {L : ℝ} (hL : 0 < L)
    (hsupp : ∀ u : ℝ, L < |u| → f u = 0) :
    Tendsto (fun T : ℝ => (QmultTrunc f T).re) atTop (𝓝 (geometricSide f L)) := by
  have hg : EvenRealTest (convSelf f) := convSelf_evenRealTest hf
  have hEF := GoodHeight.explicitFormula31Mult_unconditional (convSelf f) hg
  have hzero : ∀ T : ℝ, WeilCritLineRe.zeroSide31Mult (convSelf f) T
      = 2 * (Phi f 1) ^ 2 - QmultTrunc f T := by
    intro T
    simp only [WeilCritLineRe.zeroSide31Mult, QmultTrunc]
    have hsum : ∑ ρ ∈ zeroSet T,
        WeilCritLineRe.zeroMult ρ * Phi (convSelf f) ρ
        = ∑ ρ ∈ zeroSet T, WeilCritLineRe.zeroMult ρ * (Phi f ρ) ^ 2 := by
      refine Finset.sum_congr rfl (fun ρ _ => ?_)
      rw [Phi_convSelf hf ρ]
    rw [hsum, Phi_convSelf hf 1, Phi_convSelf hf 0, Phi_one_eq_Phi_zero f hf.even]
    ring
  have hQlim : Tendsto (fun T : ℝ => QmultTrunc f T) atTop
      (𝓝 (2 * (Phi f 1) ^ 2 -
        ((primeSumGen (convSelf f) - archIntegral (convSelf f) : ℝ) : ℂ))) := by
    have hconst : Tendsto (fun _ : ℝ => (2 * (Phi f 1) ^ 2 : ℂ)) atTop
        (𝓝 (2 * (Phi f 1) ^ 2 : ℂ)) := tendsto_const_nhds
    have h := hconst.sub hEF
    refine h.congr (fun T => ?_)
    rw [hzero T]
    ring
  have hre := (Complex.continuous_re.tendsto _).comp hQlim
  have hval : (2 * (Phi f 1) ^ 2 -
      ((primeSumGen (convSelf f) - archIntegral (convSelf f) : ℝ) : ℂ)).re
      = geometricSide f L := by
    have h1 : (2 * (Phi f 1) ^ 2).re = 2 * (Phi f 1).re ^ 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Phi_one_sq_re]
    rw [Complex.sub_re, Complex.ofReal_re, h1, primeSumGen_eq_primeSum hg,
      WeilArch.archimedeanIdentity f L hf hL hsupp]
    simp only [geometricSide]
    ring
  rwa [hval] at hre

/-! ## Reductions of Weil's converse -/

/-- **Reduction of Weil's converse to eventual negativity of the truncated sums**: if for every
zero `ρ` off the critical line there is an even real test function `f` whose truncated Weil sum
is eventually `≤ -c` for some `c > 0`, then Weil positivity implies RH. -/
theorem weilConverse_of_eventually_negative
    (H : ∀ ρ : ℂ, NontrivialZero ρ → ρ.re ≠ 1 / 2 →
      ∃ (f : ℝ → ℝ) (c : ℝ), EvenRealTest f ∧ 0 < c ∧
        ∀ᶠ T : ℝ in atTop, (Qtrunc f T).re ≤ -c) :
    WeilConverse := by
  intro hpos
  by_contra hRH
  obtain ⟨ρ, hρ, hre⟩ := exists_offline_zero_of_not_RH hRH
  obtain ⟨f, c, hf, hc, hev⟩ := H ρ hρ hre
  obtain ⟨L, hL⟩ := WeilCritLineRe.weilConvergence_unconditional f hf
  have hle : L ≤ -c := le_of_tendsto_of_tendsto hL tendsto_const_nhds hev
  have hposL : 0 ≤ L := hpos f L hf hL
  linarith

/-- **Reduction of Weil's converse to negativity of the prime-only geometric side**, assuming
simplicity of the nontrivial zeros: if every zero off the critical line has an even real test
function supported in `[-L, L]` with `geometricSide f L < 0`, then Weil positivity implies RH. -/
theorem weilConverse_of_simple_of_geometricSide_neg
    (hS : WeilCritLineRe.SimpleNontrivialZeros)
    (H : ∀ ρ : ℂ, NontrivialZero ρ → ρ.re ≠ 1 / 2 →
      ∃ (f : ℝ → ℝ) (L : ℝ), EvenRealTest f ∧ 0 < L ∧
        (∀ u : ℝ, L < |u| → f u = 0) ∧ geometricSide f L < 0) :
    WeilConverse := by
  intro hpos
  by_contra hRH
  obtain ⟨ρ, hρ, hre⟩ := exists_offline_zero_of_not_RH hRH
  obtain ⟨f, L, hf, hLpos, hsupp, hneg⟩ := H ρ hρ hre
  have hEF : ExplicitFormula :=
    WeilEF.explicitFormula31_iff.mp (GoodHeight.explicitFormula31_of_simple_unconditional hS)
  have hconv : WeilConvergence := WeilCritLineRe.weilConvergence_unconditional
  have hQ : WeilQ f = geometricSide f L :=
    WeilArch.weilQ_eq_geometric_unconditional hEF hconv hf hLpos hsupp
  obtain ⟨L', hL'⟩ := hconv f hf
  have hposL' : 0 ≤ L' := hpos f L' hf hL'
  rw [WeilQ_eq_of_tendsto hL'] at hQ
  linarith

/-- **Orbit-domination reduction**: if for every zero off the critical line (with nonzero
imaginary part) there is an even real test function `f` whose truncated Weil sum is eventually
dominated by the contribution `4 Re (Φ_f(ρ)²) < 0` of the four-point orbit
`{ρ, conj ρ, 1 - ρ, 1 - conj ρ}`, then Weil positivity implies RH.  (The hypothesis `hnoReal`
— that there are no real zeros in the critical strip, i.e. `ζ(s) ≠ 0` for `s ∈ (0,1)` — is a
classical theorem.) -/
theorem weilConverse_of_orbit_domination
    (hnoReal : ∀ ρ : ℂ, NontrivialZero ρ → ρ.im = 0 → ρ.re = 1 / 2)
    (H : ∀ ρ : ℂ, NontrivialZero ρ → ρ.re ≠ 1 / 2 → ρ.im ≠ 0 →
      ∃ (f : ℝ → ℝ), EvenRealTest f ∧ (Phi f ρ ^ 2).re < 0 ∧
        ∀ᶠ T : ℝ in atTop, (Qtrunc f T).re ≤ 4 * ((Phi f ρ) ^ 2).re) :
    WeilConverse := by
  apply weilConverse_of_eventually_negative
  intro ρ hρ hre
  have him : ρ.im ≠ 0 := by
    intro h
    exact hre (hnoReal ρ hρ h)
  obtain ⟨f, hf, hneg, hdom⟩ := H ρ hρ hre him
  refine ⟨f, -4 * ((Phi f ρ) ^ 2).re, hf, by linarith, ?_⟩
  filter_upwards [hdom] with T hT
  linarith

/-- The orbit contribution of an off-line zero can be made negative by an explicit even real
test function. -/
theorem exists_negative_orbit_contribution {ρ : ℂ} (hρ : NontrivialZero ρ)
    (hre : ρ.re ≠ 1 / 2) (him : ρ.im ≠ 0) :
    ∃ f : ℝ → ℝ, EvenRealTest f ∧ 4 * ((Phi f ρ) ^ 2).re < 0 := by
  obtain ⟨f, hf, hneg⟩ := exists_negative_contribution hρ hre him
  exact ⟨f, hf, by linarith⟩

/-- Under RH every summand of the multiplicity-weighted Weil sum has nonnegative real part. -/
lemma re_QmultTrunc_nonneg_of_RH (hRH : RiemannHypothesis) {f : ℝ → ℝ} (hf : EvenRealTest f)
    (T : ℝ) : 0 ≤ (QmultTrunc f T).re := by
  rw [QmultTrunc, Complex.re_sum]
  refine Finset.sum_nonneg (fun ρ hρ => ?_)
  rw [mem_zeroSet] at hρ
  have hsq := Phi_sq_eq_of_RH hRH hf hρ.2
  have h1 : (WeilCritLineRe.zeroMult ρ * (Phi f ρ) ^ 2).re
      = (analyticOrderNatAt riemannZeta ρ : ℝ) *
          (∫ u : ℝ, f u * Real.cos (ρ.im * u)) ^ 2 := by
    rw [hsq, show WeilCritLineRe.zeroMult ρ = ((analyticOrderNatAt riemannZeta ρ : ℝ) : ℂ) by
      simp [WeilCritLineRe.zeroMult], ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [h1]
  positivity

/-- **Easy direction of the prime-only criterion, unconditionally**: RH implies that the
geometric side `geometricSide f L` is nonnegative for every even real test function `f`
supported in `[-L, L]`.  (This removes the `ExplicitFormula` hypothesis from
`WeilEF.geometricSide_nonneg_of_RH` by using the multiplicity-weighted formula
`tendsto_re_QmultTrunc_geometric`.) -/
theorem geometricPositivity_of_RH (hRH : RiemannHypothesis) : GeometricPositivity := by
  intro f L hf hL hsupp
  have hlim := tendsto_re_QmultTrunc_geometric hf hL hsupp
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall (fun T => re_QmultTrunc_nonneg_of_RH hRH hf T))

/-- **Reduction with the explicit two-bump family**: it suffices to prove that for each zero `ρ`
off the critical line there is a width `ε > 0` for which the truncated Weil sum of
`twoBump ε (π/(2|Im ρ|))` is eventually dominated by the orbit contribution
`4 Re (Φ_f(ρ)²) < 0`. -/
theorem weilConverse_of_twoBump_domination
    (hnoReal : ∀ ρ : ℂ, NontrivialZero ρ → ρ.im = 0 → ρ.re = 1 / 2)
    (H : ∀ ρ : ℂ, NontrivialZero ρ → ρ.re ≠ 1 / 2 → ρ.im ≠ 0 →
      ∃ ε : ℝ, 0 < ε ∧
        (Phi (twoBump ε (Real.pi / (2 * |ρ.im|))) ρ ^ 2).re < 0 ∧
        ∀ᶠ T : ℝ in atTop,
          (Qtrunc (twoBump ε (Real.pi / (2 * |ρ.im|))) T).re ≤
            4 * ((Phi (twoBump ε (Real.pi / (2 * |ρ.im|))) ρ) ^ 2).re) :
    WeilConverse := by
  apply weilConverse_of_orbit_domination hnoReal
  intro ρ hρ hre him
  obtain ⟨ε, hε, hneg, hdom⟩ := H ρ hρ hre him
  exact ⟨twoBump ε (Real.pi / (2 * |ρ.im|)),
    twoBump_evenRealTest hε (by have h : 0 < |ρ.im| := abs_pos.mpr him; positivity), hneg, hdom⟩

/-- With simple zeros the multiplicity-weighted sum is the ordinary one. -/
lemma QmultTrunc_eq_Qtrunc_of_simple (hS : WeilCritLineRe.SimpleNontrivialZeros)
    (f : ℝ → ℝ) (T : ℝ) : QmultTrunc f T = Qtrunc f T := by
  unfold QmultTrunc Qtrunc
  refine Finset.sum_congr rfl (fun ρ hρ => ?_)
  rw [mem_zeroSet] at hρ
  simp [WeilCritLineRe.zeroMult, hS ρ hρ.2]

/-- **The prime-only formula (4.7) in the distinct-zero form, under simplicity of the zeros**:
if all nontrivial zeros are simple, then `WeilQ f = geometricSide f L` for every even real test
function `f` supported in `[-L, L]`. -/
theorem weilQ_eq_geometric_of_simple (hS : WeilCritLineRe.SimpleNontrivialZeros)
    {f : ℝ → ℝ} (hf : EvenRealTest f) {L : ℝ} (hL : 0 < L)
    (hsupp : ∀ u : ℝ, L < |u| → f u = 0) :
    WeilQ f = geometricSide f L := by
  obtain ⟨L', hL'⟩ := WeilCritLineRe.weilConvergence_unconditional f hf
  rw [WeilQ_eq_of_tendsto hL']
  have hlim := tendsto_re_QmultTrunc_geometric hf hL hsupp
  have hlim2 : Tendsto (fun T : ℝ => (Qtrunc f T).re) atTop (𝓝 (geometricSide f L)) := by
    refine hlim.congr (fun T => ?_)
    rw [QmultTrunc_eq_Qtrunc_of_simple hS]
  exact tendsto_nhds_unique hL' hlim2

/-- **Reduction of Weil's converse to negative values of the Weil quadratic form**
`WeilQ f = lim_T Re Q_T(f)`. -/
theorem weilConverse_of_exists_negative_WeilQ
    (H : ∀ ρ : ℂ, NontrivialZero ρ → ρ.re ≠ 1 / 2 →
      ∃ f : ℝ → ℝ, EvenRealTest f ∧ WeilQ f < 0) :
    WeilConverse := by
  intro hpos
  by_contra hRH
  obtain ⟨ρ, hρ, hre⟩ := exists_offline_zero_of_not_RH hRH
  obtain ⟨f, hf, hneg⟩ := H ρ hρ hre
  obtain ⟨L, hL⟩ := WeilCritLineRe.weilConvergence_unconditional f hf
  have hposL : 0 ≤ L := hpos f L hf hL
  rw [WeilQ_eq_of_tendsto hL] at hneg
  linarith

/-- **Consequence of Weil positivity**: once `Re (Φ_f(ρ)²) < 0` at an off-line zero `ρ`, the
truncated sums `Re Q_T(f)` cannot be eventually dominated by the orbit contribution
`4 Re (Φ_f(ρ)²)`.  Equivalently, this is the negation of the hypothesis of
`weilConverse_of_orbit_domination` for a single `f`. -/
theorem not_eventually_le_orbit_of_weilPositivity (hpos : WeilPositivity) {ρ : ℂ}
    (hρ : NontrivialZero ρ) (hre : ρ.re ≠ 1 / 2) (him : ρ.im ≠ 0) {f : ℝ → ℝ}
    (hf : EvenRealTest f) (hneg : (Phi f ρ ^ 2).re < 0) :
    ¬ ∀ᶠ T : ℝ in atTop, (Qtrunc f T).re ≤ 4 * ((Phi f ρ) ^ 2).re := by
  intro hdom
  obtain ⟨L, hL⟩ := WeilCritLineRe.weilConvergence_unconditional f hf
  have hle : L ≤ 4 * ((Phi f ρ) ^ 2).re := le_of_tendsto_of_tendsto hL tendsto_const_nhds hdom
  have hposL : 0 ≤ L := hpos f L hf hL
  linarith

end WeilCV
