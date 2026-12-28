import PVBridge

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilCritLineRe

open WeilEF WeilContour

/-! ## Conjugation symmetry and the real-part reduction

For even real test functions, the zero sums over `stripSet T` are real (zeros pair under
conjugation and `Φ(conj ρ) = conj Φ(ρ)`; multiplicities are conjugation-invariant).
Consequently the imaginary part of the contour-shift expression is just the imaginary
part of `lineIntegralTrunc`, which tends to `0` unconditionally by Mellin–Perron.  Hence
`ContourShiftReal` (resp. `ContourShiftMult`) is equivalent to its real-part form. -/

/-- Conjugation preserves the vertical strip truncation. -/
lemma stripSet_conj {T : ℝ} {ρ : ℂ} (h : ρ ∈ stripSet T) :
    (starRingEnd ℂ ρ) ∈ stripSet T := by
  rw [mem_stripSet] at h ⊢
  refine ⟨?_, h.2.conj⟩
  rw [Complex.conj_im, abs_neg]
  exact h.1

/-- The weight `zeroWeight` is conjugation-invariant. -/
lemma zeroWeight_conj (ρ : ℂ) : zeroWeight (starRingEnd ℂ ρ) = zeroWeight ρ := by
  simp [zeroWeight]

/-- `zeroWeight` takes real values. -/
lemma zeroWeight_conj_self (ρ : ℂ) : starRingEnd ℂ (zeroWeight ρ) = zeroWeight ρ := by
  unfold zeroWeight
  split_ifs <;> simp [Complex.conj_ofNat]

/-- The weighted distinct-zero sum over `stripSet T` is real. -/
lemma sum_strip_conj (g : ℝ → ℝ) (T : ℝ) :
    starRingEnd ℂ (∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ) =
      ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ := by
  rw [map_sum]
  refine Finset.sum_bij (fun ρ _ => starRingEnd ℂ ρ) ?_ ?_ ?_ ?_
  · intro ρ hρ
    exact stripSet_conj hρ
  · intro a _ b _ h
    have := congrArg (starRingEnd ℂ) h
    simpa using this
  · intro b hb
    refine ⟨starRingEnd ℂ b, stripSet_conj hb, ?_⟩
    simp
  · intro ρ hρ
    rw [map_mul, zeroWeight_conj_self, Phi_conj, zeroWeight_conj]

/-- Multiplicity of a nontrivial zero is invariant under conjugation. -/
lemma analyticOrderNatAt_riemannZeta_conj {ρ : ℂ} (hρ : NontrivialZero ρ) :
    analyticOrderNatAt riemannZeta (starRingEnd ℂ ρ) =
      analyticOrderNatAt riemannZeta ρ := by
  set m := analyticOrderNatAt riemannZeta ρ
  obtain ⟨u, hu_an, hu_ne, hu_eq⟩ := riemannZeta_local_factor hρ
  have hρc : NontrivialZero (starRingEnd ℂ ρ) := hρ.conj
  have hne1c : starRingEnd ℂ ρ ≠ 1 := hρc.ne_one
  have hzan : AnalyticAt ℂ riemannZeta (starRingEnd ℂ ρ) :=
    analyticOn_riemannZeta (starRingEnd ℂ ρ) (by simpa using hne1c)
  let v : ℂ → ℂ := starRingEnd ℂ ∘ u ∘ starRingEnd ℂ
  have hcont : Tendsto (starRingEnd ℂ) (𝓝 (starRingEnd ℂ ρ)) (𝓝 ρ) := by
    have hc : Continuous (starRingEnd ℂ) := Complex.continuous_conj
    simpa using hc.tendsto (starRingEnd ℂ ρ)
  have hv_an : AnalyticAt ℂ v (starRingEnd ℂ ρ) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    have hu_ev : ∀ᶠ w in 𝓝 ρ, DifferentiableAt ℂ u w :=
      Complex.analyticAt_iff_eventually_differentiableAt.mp hu_an
    filter_upwards [hcont.eventually hu_ev] with w hw
    have hdiff := hw.conj_conj
    simpa only [v, Function.comp_apply, starRingEnd_self_apply] using hdiff
  have hv_ne : v (starRingEnd ℂ ρ) ≠ 0 := by
    simp [v, hu_ne]
  have hlocal : ∀ᶠ w in 𝓝 (starRingEnd ℂ ρ),
      riemannZeta w = (w - starRingEnd ℂ ρ) ^ m * v w := by
    filter_upwards [hcont.eventually hu_eq] with w hw
    calc riemannZeta w
        = starRingEnd ℂ (riemannZeta (starRingEnd ℂ w)) := by
            simp [riemannZeta_conj]
      _ = starRingEnd ℂ ((starRingEnd ℂ w - ρ) ^ m * u (starRingEnd ℂ w)) := by rw [hw]
      _ = (w - starRingEnd ℂ ρ) ^ m * v w := by
            simp [v, map_mul, map_pow, map_sub]
  have hord : analyticOrderAt riemannZeta (starRingEnd ℂ ρ) = (m : ℕ∞) := by
    rw [hzan.analyticOrderAt_eq_natCast]
    exact ⟨v, hv_an, hv_ne, hlocal⟩
  have hne_top : analyticOrderAt riemannZeta (starRingEnd ℂ ρ) ≠ ⊤ := by
    rw [hord]; simp
  have hcast : (analyticOrderNatAt riemannZeta (starRingEnd ℂ ρ) : ℕ∞) = (m : ℕ∞) := by
    rw [Nat.cast_analyticOrderNatAt hne_top]
    exact hord
  exact Nat.cast_injective hcast

/-- `zeroMult` is conjugation-invariant at nontrivial zeros. -/
lemma zeroMult_conj {ρ : ℂ} (hρ : NontrivialZero ρ) :
    zeroMult (starRingEnd ℂ ρ) = zeroMult ρ := by
  simp [zeroMult, analyticOrderNatAt_riemannZeta_conj hρ]

/-- `zeroMult` takes real values. -/
lemma zeroMult_conj_self (ρ : ℂ) : starRingEnd ℂ (zeroMult ρ) = zeroMult ρ := by
  simp [zeroMult]

/-- The multiplicity-weighted zero sum over `stripSet T` is real. -/
lemma sum_strip_mult_conj (g : ℝ → ℝ) (T : ℝ) :
    starRingEnd ℂ (∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) =
      ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ := by
  rw [map_sum]
  refine Finset.sum_bij (fun ρ _ => starRingEnd ℂ ρ) ?_ ?_ ?_ ?_
  · intro ρ hρ
    exact stripSet_conj hρ
  · intro a _ b _ h
    have := congrArg (starRingEnd ℂ) h
    simpa using this
  · intro b hb
    refine ⟨starRingEnd ℂ b, stripSet_conj hb, ?_⟩
    simp
  · intro ρ hρ
    have hnt : NontrivialZero ρ := (mem_stripSet.mp hρ).2
    rw [map_mul, map_mul, zeroMult_conj_self, zeroWeight_conj_self, Phi_conj,
      zeroMult_conj hnt, zeroWeight_conj ρ]

/-- A complex sequence tends to `0` iff its real part does, provided its imaginary part
already tends to `0`. -/
lemma tendsto_zero_iff_re_of_im_tendsto_zero {ι : Type*} {l : Filter ι} {f : ι → ℂ}
    (him : Tendsto (fun x => (f x).im) l (𝓝 0)) :
    Tendsto f l (𝓝 0) ↔ Tendsto (fun x => (f x).re) l (𝓝 0) := by
  constructor
  · intro h
    have h' := (Complex.continuous_re.tendsto (0 : ℂ)).comp h
    simpa [Function.comp_def] using h'
  · intro hre
    rw [Metric.tendsto_nhds] at hre him ⊢
    intro ε hε
    filter_upwards [hre (ε / 2) (by linarith), him (ε / 2) (by linarith)] with x hx1 hx2
    rw [Complex.dist_eq]
    have hx1' : |(f x).re| < ε / 2 := by simpa [Real.dist_eq] using hx1
    have hx2' : |(f x).im| < ε / 2 := by simpa [Real.dist_eq] using hx2
    calc ‖f x - 0‖ = ‖f x‖ := by simp
      _ ≤ |(f x).re| + |(f x).im| := Complex.norm_le_abs_re_add_abs_im _
      _ < ε := by linarith

/-- The imaginary part of `lineIntegralTrunc` tends to `0` unconditionally (its limit is
the real number `primeSumGen g / 2`). -/
lemma im_lineIntegralTrunc_tendsto_zero {g : ℝ → ℝ} (hg : EvenRealTest g)
    {c : ℝ} (hc : 1 < c) :
    Tendsto (fun T : ℝ => (lineIntegralTrunc g c T).im) atTop (𝓝 0) := by
  have h := (Complex.continuous_im.tendsto ((primeSumGen g / 2 : ℝ) : ℂ)).comp
    (WeilMP.mellinPerron g hg c hc)
  simpa [Function.comp_def] using h

/-- The imaginary part of the real-part contour-shift expression tends to `0`. -/
lemma im_contourShiftRealTerm_tendsto_zero {g : ℝ → ℝ} (hg : EvenRealTest g)
    {c : ℝ} (hc : 1 < c) :
    Tendsto (fun T : ℝ =>
      (lineIntegralTrunc g c T
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
        - (critLineRePartial g T : ℂ)).im) atTop (𝓝 0) := by
  have himL := im_lineIntegralTrunc_tendsto_zero hg hc
  refine himL.congr (fun T => ?_)
  have hsum : (∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ).im = 0 :=
    Complex.conj_eq_iff_im.mp (sum_strip_conj g T)
  have hPhi : (Phi g 1).im = 0 := Phi_one_im g
  simp [Complex.sub_im, hsum, hPhi]

/-- Real-part form of the corrected contour shift. -/
def ContourShiftRealRe : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
    Tendsto (fun T : ℝ =>
      (lineIntegralTrunc g c T).re
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ).re
        - critLineRePartial g T) atTop (𝓝 0)

/-- **Real-part reduction (distinct zeros)**: the complex contour shift is equivalent to
its real part; the imaginary part is automatic from Mellin–Perron and conjugation
symmetry. -/
theorem contourShiftReal_iff_re : ContourShiftReal ↔ ContourShiftRealRe := by
  unfold ContourShiftReal ContourShiftRealRe
  constructor
  · intro h g hg c hc
    have him := im_contourShiftRealTerm_tendsto_zero hg hc
    have hre := (tendsto_zero_iff_re_of_im_tendsto_zero him).mp (h g hg c hc)
    refine hre.congr (fun T => ?_)
    simp [Complex.sub_re]
  · intro h g hg c hc
    have him := im_contourShiftRealTerm_tendsto_zero hg hc
    refine (tendsto_zero_iff_re_of_im_tendsto_zero him).mpr ?_
    refine (h g hg c hc).congr (fun T => ?_)
    simp [Complex.sub_re]

/-- Real-part form of the multiplicity-corrected contour shift. -/
def ContourShiftMultRe : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
    Tendsto (fun T : ℝ =>
      (lineIntegralTrunc g c T).re
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ).re
        - critLineRePartial g T) atTop (𝓝 0)

/-- The imaginary part of the multiplicity-corrected contour-shift expression tends to
`0`. -/
lemma im_contourShiftMultTerm_tendsto_zero {g : ℝ → ℝ} (hg : EvenRealTest g)
    {c : ℝ} (hc : 1 < c) :
    Tendsto (fun T : ℝ =>
      (lineIntegralTrunc g c T
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
        - (critLineRePartial g T : ℂ)).im) atTop (𝓝 0) := by
  have himL := im_lineIntegralTrunc_tendsto_zero hg hc
  refine himL.congr (fun T => ?_)
  have hsum : (∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ).im = 0 :=
    Complex.conj_eq_iff_im.mp (sum_strip_mult_conj g T)
  have hPhi : (Phi g 1).im = 0 := Phi_one_im g
  simp [Complex.sub_im, hsum, hPhi]

/-- **Real-part reduction (multiplicity-corrected)**. -/
theorem contourShiftMult_iff_re : ContourShiftMult ↔ ContourShiftMultRe := by
  unfold ContourShiftMult ContourShiftMultRe
  constructor
  · intro h g hg c hc
    have him := im_contourShiftMultTerm_tendsto_zero hg hc
    have hre := (tendsto_zero_iff_re_of_im_tendsto_zero him).mp (h g hg c hc)
    refine hre.congr (fun T => ?_)
    simp [Complex.sub_re]
  · intro h g hg c hc
    have him := im_contourShiftMultTerm_tendsto_zero hg hc
    refine (tendsto_zero_iff_re_of_im_tendsto_zero him).mpr ?_
    refine (h g hg c hc).congr (fun T => ?_)
    simp [Complex.sub_re]

end WeilCritLineRe
