import Detection

open Real Filter MeasureTheory Complex
open scoped Topology ContDiff

open Classical

namespace WeilEF

/-! ## Exact reductions of `WeilConverse` -/

/-- `¬ RiemannHypothesis` is equivalent to the existence of a nontrivial zero with
real part different from `1/2`. -/
lemma not_riemannHypothesis_iff :
    ¬ RiemannHypothesis ↔ ∃ ρ : ℂ, NontrivialZero ρ ∧ ρ.re ≠ 1 / 2 := by
  constructor
  · intro h
    unfold RiemannHypothesis at h
    push Not at h
    obtain ⟨s, hs0, htriv, hs1, hre⟩ := h
    exact ⟨s, ⟨mem_riemannZetaZeros.mpr hs0, hs1, fun ⟨n, hn⟩ => htriv n hn⟩, hre⟩
  · rintro ⟨ρ, hρ, hre⟩ hRH
    exact hre (hRH ρ hρ.zeta_eq_zero hρ.not_trivial hρ.ne_one)

/-- The (classically true) statement that no nontrivial zero is real. It is only used to
convert "off the critical line" into "with nonzero imaginary part", which is the case in
which the single-zero detector applies. -/
def NoRealNontrivialZero : Prop :=
  ∀ ρ : ℂ, NontrivialZero ρ → ρ.im ≠ 0

lemma offLineZero_of_not_RH (hreal : NoRealNontrivialZero)
    (h : ¬ RiemannHypothesis) :
    ∃ ρ : ℂ, NontrivialZero ρ ∧ ρ.re ≠ 1 / 2 ∧ ρ.im ≠ 0 := by
  obtain ⟨ρ, hρ, hre⟩ := not_riemannHypothesis_iff.mp h
  exact ⟨ρ, hρ, hre, hreal ρ hρ⟩

/-- **Zero-side detection hypothesis**: every nontrivial zero off the critical line is
detected by an even real test function whose limiting zero sum has negative real part. -/
def DetectionHypothesis : Prop :=
  ∀ ρ : ℂ, NontrivialZero ρ → ρ.re ≠ 1 / 2 → ρ.im ≠ 0 →
    ∃ (f : ℝ → ℝ) (L : ℝ), EvenRealTest f ∧ IsWeilLimit f L ∧ L < 0

/-- **Geometric-side detection hypothesis**: every nontrivial zero off the critical line
is detected by an even real test function supported in `[-L, L]` whose explicit
prime/archimedean geometric side (4.7) is negative. -/
def GeometricDetection : Prop :=
  ∀ ρ : ℂ, NontrivialZero ρ → ρ.re ≠ 1 / 2 → ρ.im ≠ 0 →
    ∃ (f : ℝ → ℝ) (L : ℝ), EvenRealTest f ∧ 0 < L ∧
      (∀ u : ℝ, L < |u| → f u = 0) ∧ geometricSide f L < 0

/-- The explicit formula identifies the limiting real part of the zero sum with the
geometric side, without needing a prior convergence hypothesis. -/
theorem isWeilLimit_geometricSide (hEF : ExplicitFormula) (hArch : ArchimedeanIdentity)
    {f : ℝ → ℝ} (hf : EvenRealTest f) {L : ℝ} (hL : 0 < L)
    (hsupp : ∀ u : ℝ, L < |u| → f u = 0) :
    IsWeilLimit f (geometricSide f L) := by
  have hf_conv : EvenRealTest (convSelf f) := convSelf_evenRealTest hf
  have hEF' := hEF (convSelf f) hf_conv
  have hreal : Tendsto (fun T : ℝ => (zeroSide (convSelf f) T).re) atTop
      (𝓝 (primeSum (convSelf f) - archIntegral (convSelf f))) := by
    have h := (Complex.reCLM.continuous.tendsto
      ((primeSum (convSelf f) - archIntegral (convSelf f) : ℝ) : ℂ)).comp hEF'
    simpa [Function.comp_def, Complex.reCLM_apply] using h
  have hrewrite : ∀ T : ℝ, (Qtrunc f T).re =
      2 * ((Phi f 1) ^ 2).re - (zeroSide (convSelf f) T).re := by
    intro T
    rw [zeroSide_convSelf hf T]
    simp
  have hlim : Tendsto (fun T : ℝ => (Qtrunc f T).re) atTop
      (𝓝 (2 * ((Phi f 1) ^ 2).re -
        (primeSum (convSelf f) - archIntegral (convSelf f)))) := by
    have h2 : Tendsto (fun T : ℝ =>
        2 * ((Phi f 1) ^ 2).re - (zeroSide (convSelf f) T).re) atTop
        (𝓝 (2 * ((Phi f 1) ^ 2).re -
          (primeSum (convSelf f) - archIntegral (convSelf f)))) :=
      tendsto_const_nhds.sub hreal
    exact h2.congr (fun T => (hrewrite T).symm)
  have hval : 2 * ((Phi f 1) ^ 2).re -
        (primeSum (convSelf f) - archIntegral (convSelf f)) = geometricSide f L := by
    rw [hArch f L hf hL hsupp, Phi_one_sq_re f]
    simp only [geometricSide]
    ring
  rw [← hval]
  exact hlim

theorem detection_of_geometricDetection (hEF : ExplicitFormula) (hArch : ArchimedeanIdentity)
    (hgeo : GeometricDetection) : DetectionHypothesis := by
  intro ρ hρ hre him
  obtain ⟨f, L, hf, hL, hsupp, hneg⟩ := hgeo ρ hρ hre him
  exact ⟨f, geometricSide f L, hf, isWeilLimit_geometricSide hEF hArch hf hL hsupp, hneg⟩

theorem geometricDetection_of_detection (hEF : ExplicitFormula) (hArch : ArchimedeanIdentity)
    (hdet : DetectionHypothesis) : GeometricDetection := by
  intro ρ hρ hre him
  obtain ⟨f, L₀, hf, hLlim, hLneg⟩ := hdet ρ hρ hre him
  obtain ⟨R, hR0, hR⟩ := hf.exists_support_radius
  set L : ℝ := max R 1 with hLdef
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsupp : ∀ u : ℝ, L < |u| → f u = 0 := by
    intro u hu
    exact hR u (lt_of_le_of_lt (le_max_left R 1) hu)
  have hlim : IsWeilLimit f (geometricSide f L) :=
    isWeilLimit_geometricSide hEF hArch hf hLpos hsupp
  have heq : geometricSide f L = L₀ := tendsto_nhds_unique hlim hLlim
  exact ⟨f, L, hf, hLpos, hsupp, by rw [heq]; exact hLneg⟩

theorem detection_of_weilConverse (hconv : WeilConverse) : DetectionHypothesis := by
  intro ρ hρ hre him
  have hnotRH : ¬ RiemannHypothesis := by
    intro hRH
    exact hre (hRH ρ hρ.zeta_eq_zero hρ.not_trivial hρ.ne_one)
  have hnotpos : ¬ WeilPositivity := fun hp => hnotRH (hconv hp)
  unfold WeilPositivity at hnotpos
  push Not at hnotpos
  obtain ⟨f, L, hf, hL, hneg⟩ := hnotpos
  exact ⟨f, L, hf, hL, hneg⟩

theorem weilConverse_of_detection (hdet : DetectionHypothesis)
    (hreal : NoRealNontrivialZero) : WeilConverse := by
  intro hpos
  by_contra hnotRH
  obtain ⟨ρ, hρ, hre, him⟩ := offLineZero_of_not_RH hreal hnotRH
  obtain ⟨f, L, hf, hL, hneg⟩ := hdet ρ hρ hre him
  exact (not_le.mpr hneg) (hpos f L hf hL)

theorem weilConverse_iff_detection (hreal : NoRealNontrivialZero) :
    WeilConverse ↔ DetectionHypothesis :=
  ⟨fun h => detection_of_weilConverse h, fun h => weilConverse_of_detection h hreal⟩

theorem weilConverse_iff_geometricDetection (hEF : ExplicitFormula) (hArch : ArchimedeanIdentity)
    (hreal : NoRealNontrivialZero) :
    WeilConverse ↔ GeometricDetection := by
  constructor
  · intro h
    exact geometricDetection_of_detection hEF hArch (detection_of_weilConverse h)
  · intro hgeo
    exact weilConverse_of_detection (detection_of_geometricDetection hEF hArch hgeo) hreal

/-- Geometric-side detection directly implies Weil's converse. -/
theorem weilConverse_of_geometricDetection (hEF : ExplicitFormula) (hArch : ArchimedeanIdentity)
    (hreal : NoRealNontrivialZero) (hgeo : GeometricDetection) : WeilConverse :=
  (weilConverse_iff_geometricDetection hEF hArch hreal).mpr hgeo

/-- A single symmetric orbit of an off-line zero can already be made strictly negative:
there is an even real test function with orbit sum `-4`. -/
theorem exists_orbit_sum_neg {ρ : ℂ} (hre : ρ.re ≠ 1 / 2) (him : ρ.im ≠ 0) :
    ∃ f : ℝ → ℝ, EvenRealTest f ∧
      (Phi f ρ) ^ 2 + (Phi f (1 - ρ)) ^ 2 + (Phi f (starRingEnd ℂ ρ)) ^ 2
        + (Phi f (1 - starRingEnd ℂ ρ)) ^ 2 = -4 := by
  have hzre : (ρ - 1 / 2).re ≠ 0 := by
    rw [Complex.sub_re]
    have hhalf : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    rw [hhalf]
    intro h
    apply hre
    linarith
  have hzim : (ρ - 1 / 2).im ≠ 0 := by
    simpa [Complex.sub_im] using him
  obtain ⟨f, hf, hPhi⟩ := exists_test_Phi_eq_I hzre hzim
  refine ⟨f, hf, ?_⟩
  have hρ : (1 / 2 : ℂ) + (ρ - 1 / 2) = ρ := by ring
  have hPhiρ : Phi f ρ = Complex.I := by rw [← hρ]; exact hPhi
  have hsq := sum_four_Phi_sq hf ρ
  rw [hsq, hPhiρ]
  norm_num

end WeilEF
