import FinalAssembly
import CorrectedReductionMult
import Xi
import Summability

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilCritLineRe

open WeilEF WeilContour

/-! ## Part 1. Conjugation symmetry and reality of the `Re s = c` integral -/

/-- Conjugation of the integrand of `lineIntegralTrunc` is reflection `t ↦ -t`. -/
lemma lineIntegralTrunc_integrand_conj {g : ℝ → ℝ} (hg : EvenRealTest g)
    {c : ℝ} (hc : 1 < c) (t : ℝ) :
    starRingEnd ℂ ((-logDeriv riemannZeta (c + Complex.I * (t : ℂ))) *
        Phi g (c + Complex.I * (t : ℂ)))
      = (-logDeriv riemannZeta (c + Complex.I * ((-t : ℝ) : ℂ))) *
        Phi g (c + Complex.I * ((-t : ℝ) : ℂ)) := by
  have hz : riemannZeta (c + Complex.I * (t : ℂ)) ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_le_re
    have hre : (c + Complex.I * (t : ℂ)).re = c := by simp
    rw [hre]
    linarith
  have hlog := logDeriv_riemannZeta_conj (z := c + Complex.I * (t : ℂ)) hz
  have hcarg : starRingEnd ℂ (c + Complex.I * (t : ℂ)) = c + Complex.I * ((-t : ℝ) : ℂ) := by
    simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  rw [map_mul, map_neg, hlog.symm, Phi_conj, hcarg]

/-- The truncated `Re s = c` line integral is real for even real test functions. -/
lemma lineIntegralTrunc_conj {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c) (T : ℝ) :
    starRingEnd ℂ (lineIntegralTrunc g c T) = lineIntegralTrunc g c T := by
  unfold lineIntegralTrunc
  rw [map_mul]
  have hconst : starRingEnd ℂ ((1 : ℂ) / (2 * (Real.pi : ℂ))) =
      (1 : ℂ) / (2 * (Real.pi : ℂ)) := by
    have hreal : ((1 : ℂ) / (2 * (Real.pi : ℂ))) =
        (((1 : ℝ) / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
    rw [hreal, Complex.conj_ofReal]
  rw [hconst]
  congr 1
  have h1 : starRingEnd ℂ (∫ t in (-T)..T,
      (-logDeriv riemannZeta (c + Complex.I * (t : ℂ))) * Phi g (c + Complex.I * (t : ℂ)))
      = ∫ t in (-T)..T, starRingEnd ℂ
        ((-logDeriv riemannZeta (c + Complex.I * (t : ℂ))) * Phi g (c + Complex.I * (t : ℂ))) := by
    rw [← intervalIntegral.intervalIntegral_conj]
  rw [h1]
  have h2 : (fun t : ℝ => starRingEnd ℂ
        ((-logDeriv riemannZeta (c + Complex.I * (t : ℂ))) * Phi g (c + Complex.I * (t : ℂ))))
      = fun t : ℝ => (-logDeriv riemannZeta (c + Complex.I * ((-t : ℝ) : ℂ))) *
          Phi g (c + Complex.I * ((-t : ℝ) : ℂ)) := by
    funext t
    exact lineIntegralTrunc_integrand_conj hg hc t
  rw [h2]
  have hneg := intervalIntegral.integral_comp_neg (f := fun s : ℝ =>
    (-logDeriv riemannZeta (c + Complex.I * (s : ℂ))) * Phi g (c + Complex.I * (s : ℂ)))
    (a := -T) (b := T)
  simpa [Complex.ofReal_neg] using hneg

/-- The `Re s = c` integral has zero imaginary part. -/
lemma lineIntegralTrunc_im_eq_zero {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c)
    (T : ℝ) : (lineIntegralTrunc g c T).im = 0 :=
  Complex.conj_eq_iff_im.mp (lineIntegralTrunc_conj hg hc T)

/-- The `Re s = c` integral equals its real part. -/
lemma lineIntegralTrunc_eq_re {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c)
    (T : ℝ) : lineIntegralTrunc g c T = ((lineIntegralTrunc g c T).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [lineIntegralTrunc_im_eq_zero hg hc T]

/-! ## Part 2. Reflection symmetry of the strip zero sums -/

/-- The strip truncation is invariant under complex conjugation. -/
lemma stripSet_conj {T : ℝ} {ρ : ℂ} (h : ρ ∈ stripSet T) : starRingEnd ℂ ρ ∈ stripSet T := by
  rw [mem_stripSet] at h ⊢
  refine ⟨?_, h.2.conj⟩
  simpa [Complex.conj_im] using h.1

/-- The ball truncation is invariant under complex conjugation. -/
lemma zeroSet_conj {T : ℝ} {ρ : ℂ} (h : ρ ∈ zeroSet T) : starRingEnd ℂ ρ ∈ zeroSet T := by
  rw [mem_zeroSet] at h ⊢
  refine ⟨?_, h.2.conj⟩
  simpa [Metric.mem_closedBall, Complex.norm_conj] using h.1

/-- The residue weight is invariant under complex conjugation. -/
lemma zeroWeight_conj (ρ : ℂ) : zeroWeight (starRingEnd ℂ ρ) = zeroWeight ρ := by
  simp [zeroWeight, Complex.conj_re]

lemma zeroWeight_conj_apply (ρ : ℂ) : starRingEnd ℂ (zeroWeight ρ) = zeroWeight ρ := by
  unfold zeroWeight
  split_ifs
  · rw [map_one]
  · have hreal : ((1 : ℂ) / 2) = (((1 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hreal, Complex.conj_ofReal]
  · rw [map_zero]

/-- Multiplicity of a nontrivial zero is invariant under complex conjugation. -/
lemma analyticOrderNatAt_riemannZeta_conj {ρ : ℂ} (hρ : NontrivialZero ρ) :
    analyticOrderNatAt riemannZeta (starRingEnd ℂ ρ) = analyticOrderNatAt riemannZeta ρ := by
  -- conjugating a local analytic factorization transports it to the conjugate point
  obtain ⟨u, hu_an, hu_ne, hu_eq⟩ := riemannZeta_local_factor hρ
  set m : ℕ := analyticOrderNatAt riemannZeta ρ
  let v : ℂ → ℂ := fun w => starRingEnd ℂ (u (starRingEnd ℂ w))
  have hconj_deriv : ∀ {f : ℂ → ℂ} {z d : ℂ}, HasDerivAt f d z →
      HasDerivAt (fun w => starRingEnd ℂ (f (starRingEnd ℂ w))) (starRingEnd ℂ d)
        (starRingEnd ℂ z) := by
    intro f z d h
    rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
    have hconjmap : Tendsto (fun t : ℂ => starRingEnd ℂ t) (𝓝[≠] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using (Complex.continuous_conj.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa [Set.mem_compl_iff] using ht
    have hcomp := (Complex.continuous_conj.tendsto d).comp (h.comp hconjmap)
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_def, map_smul, map_sub, map_inv₀, Complex.conj_conj, map_add,
      map_mul, smul_eq_mul]
  have hv_an : AnalyticAt ℂ v (starRingEnd ℂ ρ) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    have hu_ev : ∀ᶠ z in 𝓝 ρ, DifferentiableAt ℂ u z :=
      Complex.analyticAt_iff_eventually_differentiableAt.mp hu_an
    have hcont : Tendsto (fun w : ℂ => starRingEnd ℂ w) (𝓝 (starRingEnd ℂ ρ)) (𝓝 ρ) := by
      simpa using (Complex.continuous_conj.tendsto (starRingEnd ℂ ρ))
    filter_upwards [hcont.eventually hu_ev] with w hw
    have hd := hconj_deriv (z := starRingEnd ℂ w) (d := deriv u (starRingEnd ℂ w))
      hw.hasDerivAt
    have hd' : HasDerivAt v (starRingEnd ℂ (deriv u (starRingEnd ℂ w))) w := by
      simpa [v, Complex.conj_conj] using hd
    exact hd'.differentiableAt
  have hv_ne : v (starRingEnd ℂ ρ) ≠ 0 := by
    simpa [v, Complex.conj_conj] using (map_ne_zero (starRingEnd ℂ)).mpr hu_ne
  have hev : ∀ᶠ w in 𝓝 (starRingEnd ℂ ρ),
      riemannZeta w = (w - starRingEnd ℂ ρ) ^ m • v w := by
    have hcont : Tendsto (fun w : ℂ => starRingEnd ℂ w) (𝓝 (starRingEnd ℂ ρ)) (𝓝 ρ) := by
      simpa using (Complex.continuous_conj.tendsto (starRingEnd ℂ ρ))
    filter_upwards [hcont.eventually hu_eq] with w hw
    have h := congrArg (starRingEnd ℂ) hw
    simp only [map_mul, map_pow, map_sub, Complex.conj_conj, v, smul_eq_mul] at h ⊢
    simpa [m] using h
  have hρ'_ne1 : starRingEnd ℂ ρ ≠ 1 := by
    intro h
    apply hρ.ne_one
    have := congrArg (starRingEnd ℂ) h
    simpa using this
  have hρ'_ne1' : starRingEnd ℂ ρ ≠ 1 := hρ'_ne1
  have haz : AnalyticAt ℂ riemannZeta (starRingEnd ℂ ρ) :=
    analyticOn_riemannZeta (starRingEnd ℂ ρ) (by simpa using hρ'_ne1')
  have hnetop : analyticOrderAt riemannZeta (starRingEnd ℂ ρ) ≠ ⊤ :=
    analyticOrderAt_riemannZeta_ne_top hρ'_ne1'
  rw [haz.analyticOrderNatAt_eq_iff hnetop]
  exact ⟨v, hv_an, hv_ne, hev⟩

/-- Multiplicity is invariant under complex conjugation. -/
lemma zeroMult_conj {ρ : ℂ} (hρ : NontrivialZero ρ) :
    zeroMult (starRingEnd ℂ ρ) = zeroMult ρ := by
  unfold zeroMult
  rw [analyticOrderNatAt_riemannZeta_conj hρ]

lemma zeroMult_conj_apply (ρ : ℂ) : starRingEnd ℂ (zeroMult ρ) = zeroMult ρ := by
  unfold zeroMult
  simp

/-- The weighted strip zero sum is real. -/
lemma sum_strip_weighted_conj (g : ℝ → ℝ) (hg : EvenRealTest g) (T : ℝ) :
    starRingEnd ℂ (∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
      = ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ := by
  rw [map_sum]
  have hbij : ∑ ρ ∈ stripSet T, starRingEnd ℂ (zeroWeight ρ * Phi g ρ)
      = ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ := by
    refine Finset.sum_bij (fun ρ _ => starRingEnd ℂ ρ) ?_ ?_ ?_ ?_
    · intro ρ hρ
      exact stripSet_conj hρ
    · intro a _ b _ hab
      have := congrArg (starRingEnd ℂ) hab
      simpa using this
    · intro b hb
      refine ⟨starRingEnd ℂ b, stripSet_conj hb, ?_⟩
      simp
    · intro ρ _
      rw [map_mul, zeroWeight_conj_apply, Phi_conj, zeroWeight_conj]
  exact hbij

/-- The multiplicity-weighted strip zero sum is real. -/
lemma sum_strip_weighted_mult_conj (g : ℝ → ℝ) (hg : EvenRealTest g) (T : ℝ) :
    starRingEnd ℂ (∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
      = ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ := by
  rw [map_sum]
  have hbij : ∑ ρ ∈ stripSet T, starRingEnd ℂ (zeroMult ρ * zeroWeight ρ * Phi g ρ)
      = ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ := by
    refine Finset.sum_bij (fun ρ _ => starRingEnd ℂ ρ) ?_ ?_ ?_ ?_
    · intro ρ hρ
      exact stripSet_conj hρ
    · intro a _ b _ hab
      have := congrArg (starRingEnd ℂ) hab
      simpa using this
    · intro b hb
      refine ⟨starRingEnd ℂ b, stripSet_conj hb, ?_⟩
      simp
    · intro ρ hρ
      have hnt : NontrivialZero ρ := (mem_stripSet.mp hρ).2
      rw [map_mul, map_mul, zeroMult_conj_apply, zeroWeight_conj_apply, Phi_conj,
        zeroMult_conj hnt, zeroWeight_conj]
  exact hbij

/-- The weighted ball zero sum is real. -/
lemma sum_zeroSet_conj (g : ℝ → ℝ) (T : ℝ) :
    starRingEnd ℂ (∑ ρ ∈ zeroSet T, Phi g ρ) = ∑ ρ ∈ zeroSet T, Phi g ρ := by
  rw [map_sum]
  refine Finset.sum_bij (fun ρ _ => starRingEnd ℂ ρ) ?_ ?_ ?_ ?_
  · intro ρ hρ
    exact zeroSet_conj hρ
  · intro a _ b _ hab
    have := congrArg (starRingEnd ℂ) hab
    simpa using this
  · intro b hb
    refine ⟨starRingEnd ℂ b, zeroSet_conj hb, ?_⟩
    simp
  · intro ρ _
    rw [Phi_conj]

lemma sum_zeroSet_zeroMult_conj (g : ℝ → ℝ) (T : ℝ) :
    starRingEnd ℂ (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ)
      = ∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ := by
  rw [map_sum]
  refine Finset.sum_bij (fun ρ _ => starRingEnd ℂ ρ) ?_ ?_ ?_ ?_
  · intro ρ hρ
    exact zeroSet_conj hρ
  · intro a _ b _ hab
    have := congrArg (starRingEnd ℂ) hab
    simpa using this
  · intro b hb
    refine ⟨starRingEnd ℂ b, zeroSet_conj hb, ?_⟩
    simp
  · intro ρ hρ
    have hnt : NontrivialZero ρ := (mem_zeroSet.mp hρ).2
    rw [map_mul, zeroMult_conj_apply, Phi_conj, zeroMult_conj hnt]

/-- `Φ_g(1)` is real. -/
lemma Phi_one_conj (g : ℝ → ℝ) : starRingEnd ℂ (Phi g 1) = Phi g 1 :=
  Complex.conj_eq_iff_im.mpr (Phi_one_im g)

lemma Phi_zero_conj (g : ℝ → ℝ) : starRingEnd ℂ (Phi g 0) = Phi g 0 :=
  Complex.conj_eq_iff_im.mpr (Phi_zero_im g)

/-! ## Part 3. Reality of the contour defects -/

/-- The non-multiplicity contour defect at `(g, c, T)`. -/
noncomputable def realContourDefect (g : ℝ → ℝ) (c T : ℝ) : ℂ :=
  lineIntegralTrunc g c T
    - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
    - (critLineRePartial g T : ℂ)

/-- The multiplicity-corrected contour defect at `(g, c, T)`. -/
noncomputable def multContourDefect (g : ℝ → ℝ) (c T : ℝ) : ℂ :=
  lineIntegralTrunc g c T
    - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
    - (critLineRePartial g T : ℂ)

lemma realContourDefect_conj {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c)
    (T : ℝ) : starRingEnd ℂ (realContourDefect g c T) = realContourDefect g c T := by
  unfold realContourDefect
  simp only [map_sub, map_add]
  rw [lineIntegralTrunc_conj hg hc T, Phi_one_conj, sum_strip_weighted_conj g hg T,
    Complex.conj_ofReal]

lemma multContourDefect_conj {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c)
    (T : ℝ) : starRingEnd ℂ (multContourDefect g c T) = multContourDefect g c T := by
  unfold multContourDefect
  simp only [map_sub, map_add]
  rw [lineIntegralTrunc_conj hg hc T, Phi_one_conj, sum_strip_weighted_mult_conj g hg T,
    Complex.conj_ofReal]

lemma realContourDefect_im_eq_zero {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c)
    (T : ℝ) : (realContourDefect g c T).im = 0 :=
  Complex.conj_eq_iff_im.mp (realContourDefect_conj hg hc T)

lemma multContourDefect_im_eq_zero {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c)
    (T : ℝ) : (multContourDefect g c T).im = 0 :=
  Complex.conj_eq_iff_im.mp (multContourDefect_conj hg hc T)

/-- The complex target is equivalent to its real part. -/
theorem contourShiftReal_iff_re :
    ContourShiftReal ↔
      ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
        Tendsto (fun T : ℝ => (realContourDefect g c T).re) atTop (𝓝 0) := by
  constructor
  · intro h g hg c hc
    have h' := h g hg c hc
    have := (Complex.continuous_re.tendsto (0 : ℂ)).comp h'
    simpa [realContourDefect, Function.comp_def] using this
  · intro h g hg c hc
    have hre := h g hg c hc
    have hcast : Tendsto (fun T : ℝ => ((realContourDefect g c T).re : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      have := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hre
      simpa [Function.comp_def] using this
    have hEq : (fun T : ℝ => ((realContourDefect g c T).re : ℂ)) =
        fun T : ℝ => realContourDefect g c T := by
      funext T
      apply Complex.ext
      · simp
      · simp [realContourDefect_im_eq_zero hg hc T]
    rw [hEq] at hcast
    exact hcast

theorem contourShiftMult_iff_re :
    ContourShiftMult ↔
      ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
        Tendsto (fun T : ℝ => (multContourDefect g c T).re) atTop (𝓝 0) := by
  constructor
  · intro h g hg c hc
    have h' := h g hg c hc
    have := (Complex.continuous_re.tendsto (0 : ℂ)).comp h'
    simpa [multContourDefect, Function.comp_def] using this
  · intro h g hg c hc
    have hre := h g hg c hc
    have hcast : Tendsto (fun T : ℝ => ((multContourDefect g c T).re : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      have := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hre
      simpa [Function.comp_def] using this
    have hEq : (fun T : ℝ => ((multContourDefect g c T).re : ℂ)) =
        fun T : ℝ => multContourDefect g c T := by
      funext T
      apply Complex.ext
      · simp
      · simp [multContourDefect_im_eq_zero hg hc T]
    rw [hEq] at hcast
    exact hcast

/-! ## Part 4. Symmetric (`1/2`-weighted) formulations of the contour shifts -/

/-- The strip zero sum with every zero weighted by `1/2` (the reflection-symmetric
normal form). -/
noncomputable def symContourDefect (g : ℝ → ℝ) (c T : ℝ) : ℂ :=
  lineIntegralTrunc g c T
    - (Phi g 1 - (1 / 2) * ∑ ρ ∈ stripSet T, Phi g ρ)
    - (critLineRePartial g T : ℂ)

noncomputable def symMultContourDefect (g : ℝ → ℝ) (c T : ℝ) : ℂ :=
  lineIntegralTrunc g c T
    - (Phi g 1 - (1 / 2) * ∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ)
    - (critLineRePartial g T : ℂ)

/-- Symmetric (`1/2` on every zero) form of the corrected contour shift. -/
def ContourShiftSym : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
    Tendsto (fun T : ℝ => symContourDefect g c T) atTop (𝓝 0)

/-- Multiplicity-corrected symmetric (`1/2` on every zero) form. -/
def ContourShiftSymMult : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
    Tendsto (fun T : ℝ => symMultContourDefect g c T) atTop (𝓝 0)

lemma symContourDefect_eq (g : ℝ → ℝ) (hg : EvenRealTest g) (c T : ℝ) :
    symContourDefect g c T = realContourDefect g c T := by
  unfold symContourDefect realContourDefect
  rw [sum_strip_weighted g hg T]

lemma symMultContourDefect_eq (g : ℝ → ℝ) (hg : EvenRealTest g) (c T : ℝ) :
    symMultContourDefect g c T = multContourDefect g c T := by
  unfold symMultContourDefect multContourDefect
  rw [sum_strip_weighted_mult g hg T]

theorem contourShiftReal_iff_sym : ContourShiftReal ↔ ContourShiftSym := by
  constructor
  · intro h g hg c hc
    refine (h g hg c hc).congr ?_
    intro T
    exact (symContourDefect_eq g hg c T).symm
  · intro h g hg c hc
    refine (h g hg c hc).congr ?_
    intro T
    exact symContourDefect_eq g hg c T

theorem contourShiftMult_iff_sym : ContourShiftMult ↔ ContourShiftSymMult := by
  constructor
  · intro h g hg c hc
    refine (h g hg c hc).congr ?_
    intro T
    exact (symMultContourDefect_eq g hg c T).symm
  · intro h g hg c hc
    refine (h g hg c hc).congr ?_
    intro T
    exact symMultContourDefect_eq g hg c T

/-- The symmetric defect is real. -/
lemma symContourDefect_conj {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c) (T : ℝ) :
    starRingEnd ℂ (symContourDefect g c T) = symContourDefect g c T := by
  rw [symContourDefect_eq g hg c T]
  exact realContourDefect_conj hg hc T

lemma symMultContourDefect_conj {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c)
    (T : ℝ) : starRingEnd ℂ (symMultContourDefect g c T) = symMultContourDefect g c T := by
  rw [symMultContourDefect_eq g hg c T]
  exact multContourDefect_conj hg hc T

/-! ## Part 5. Absolute convergence of the zero series and the `tsum` value form -/

/-- Dyadic shell bound for the multiplicity-weighted `1/(1+|ρ|²)` series. -/
lemma mult_shell_sum_le {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hN : ∀ T : ℝ, 2 ≤ T →
      ((∑ ρ ∈ zeroSet T, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤ C0 * T * Real.log T)
    {k : ℕ} (hk : 1 ≤ k) :
    ∑ ρ ∈ zeroSet ((2:ℝ)^(k+1)) \ zeroSet ((2:ℝ)^k),
      (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2)
      ≤ 2 * C0 * ((k : ℝ) + 1) / (2:ℝ)^k := by
  set B : ℝ := (2:ℝ)^k with hBdef
  have hBpos : 0 < B := by positivity
  have hpoint : ∀ ρ ∈ zeroSet ((2:ℝ)^(k+1)) \ zeroSet ((2:ℝ)^k),
      (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2) ≤
        (analyticOrderNatAt riemannZeta ρ : ℝ) / B ^ 2 := by
    intro ρ hρ
    rw [Finset.mem_sdiff] at hρ
    have hgt : B < ‖ρ‖ := by
      by_contra hle
      push Not at hle
      apply hρ.2
      rw [mem_zeroSet]
      refine ⟨?_, (mem_zeroSet.mp hρ.1).2⟩
      simpa [Metric.mem_closedBall, dist_zero_right, hBdef] using hle
    have h1 : (0:ℝ) ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) := Nat.cast_nonneg _
    have h2 : B ^ 2 ≤ 1 + ‖ρ‖ ^ 2 := by nlinarith [norm_nonneg ρ]
    exact div_le_div_of_nonneg_left h1 (by positivity) h2
  have hsum : ∑ ρ ∈ zeroSet ((2:ℝ)^(k+1)) \ zeroSet ((2:ℝ)^k),
        (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2)
      ≤ (∑ ρ ∈ zeroSet ((2:ℝ)^(k+1)) \ zeroSet ((2:ℝ)^k),
          (analyticOrderNatAt riemannZeta ρ : ℝ)) / B ^ 2 := by
    calc ∑ ρ ∈ zeroSet ((2:ℝ)^(k+1)) \ zeroSet ((2:ℝ)^k),
          (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2)
        ≤ ∑ ρ ∈ zeroSet ((2:ℝ)^(k+1)) \ zeroSet ((2:ℝ)^k),
            (analyticOrderNatAt riemannZeta ρ : ℝ) / B ^ 2 :=
          Finset.sum_le_sum hpoint
      _ = (∑ ρ ∈ zeroSet ((2:ℝ)^(k+1)) \ zeroSet ((2:ℝ)^k),
            (analyticOrderNatAt riemannZeta ρ : ℝ)) / B ^ 2 := by
          rw [Finset.sum_div]
  have hmono : (∑ ρ ∈ zeroSet ((2:ℝ)^(k+1)) \ zeroSet ((2:ℝ)^k),
        (analyticOrderNatAt riemannZeta ρ : ℝ))
      ≤ ∑ ρ ∈ zeroSet ((2:ℝ)^(k+1)), (analyticOrderNatAt riemannZeta ρ : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
  have hT : 2 ≤ (2:ℝ)^(k+1) := by
    have h1 : (2:ℝ)^1 ≤ (2:ℝ)^(k+1) := by
      apply pow_le_pow_right₀ (by norm_num) (by omega)
    simpa using h1
  have hNk := hN ((2:ℝ)^(k+1)) hT
  have hNk' : (∑ ρ ∈ zeroSet ((2:ℝ)^(k+1)), (analyticOrderNatAt riemannZeta ρ : ℝ))
      ≤ C0 * (2:ℝ)^(k+1) * Real.log ((2:ℝ)^(k+1)) := by
    simpa only [Nat.cast_sum] using hNk
  have hlog : Real.log ((2:ℝ)^(k+1)) ≤ ((k : ℝ) + 1) := by
    rw [Real.log_pow]
    push_cast
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      linarith
    have hk1 : (0:ℝ) ≤ (k : ℝ) + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hlog2 hk1]
  have hpow : (2:ℝ)^(k+1) = 2 * B := by rw [hBdef, pow_succ]; ring
  calc ∑ ρ ∈ zeroSet ((2:ℝ)^(k+1)) \ zeroSet ((2:ℝ)^k),
        (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2)
      ≤ (∑ ρ ∈ zeroSet ((2:ℝ)^(k+1)) \ zeroSet ((2:ℝ)^k),
          (analyticOrderNatAt riemannZeta ρ : ℝ)) / B ^ 2 := hsum
    _ ≤ (∑ ρ ∈ zeroSet ((2:ℝ)^(k+1)),
          (analyticOrderNatAt riemannZeta ρ : ℝ)) / B ^ 2 :=
        div_le_div_of_nonneg_right hmono (by positivity)
    _ ≤ (C0 * (2:ℝ)^(k+1) * Real.log ((2:ℝ)^(k+1))) / B ^ 2 :=
        div_le_div_of_nonneg_right hNk' (by positivity)
    _ ≤ (C0 * (2:ℝ)^(k+1) * ((k : ℝ) + 1)) / B ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 2 * C0 * ((k : ℝ) + 1) / B := by
        rw [hpow]; field_simp [hBpos.ne']
    _ = 2 * C0 * ((k : ℝ) + 1) / (2:ℝ)^k := by rw [hBdef]

/-- Partial sum bound for the multiplicity-weighted `1/(1+|ρ|²)` series on dyadic balls. -/
lemma mult_zeroSet_pow_le {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hN : ∀ T : ℝ, 2 ≤ T →
      ((∑ ρ ∈ zeroSet T, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤ C0 * T * Real.log T)
    (n : ℕ) :
    ∑ ρ ∈ zeroSet ((2:ℝ)^(n+1)), (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2)
      ≤ (∑ ρ ∈ zeroSet 2, (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2))
        + 2 * C0 * ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + 1) / (2:ℝ)^k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsub : zeroSet ((2:ℝ)^(n+1)) ⊆ zeroSet ((2:ℝ)^(n+2)) := by
      apply WeilZeroConv.zeroSet_mono
      apply pow_le_pow_right₀ (by norm_num) (by omega)
    have hsplit : ∑ ρ ∈ zeroSet ((2:ℝ)^(n+2)),
          (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2)
        = ∑ ρ ∈ zeroSet ((2:ℝ)^(n+1)),
            (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2)
          + ∑ ρ ∈ zeroSet ((2:ℝ)^(n+2)) \ zeroSet ((2:ℝ)^(n+1)),
              (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2) := by
      rw [← Finset.sum_sdiff hsub]
      ring
    have hpow : n + 2 = (n + 1) + 1 := by omega
    have hIcc : ∑ k ∈ Finset.Icc 1 (n + 1), ((k : ℝ) + 1) / (2:ℝ)^k
        = (∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + 1) / (2:ℝ)^k)
          + ((↑(n + 1) : ℝ) + 1) / (2:ℝ)^(n + 1) := by
      rw [Finset.sum_Icc_succ_top (by omega)]
    have hshell : ∑ ρ ∈ zeroSet ((2:ℝ)^(n+2)) \ zeroSet ((2:ℝ)^(n+1)),
        (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2)
        ≤ 2 * C0 * ((↑(n + 1) : ℝ) + 1) / (2:ℝ)^(n + 1) := by
      have h := mult_shell_sum_le hC0 hN (k := n + 1) (by omega)
      rwa [← hpow] at h
    calc ∑ ρ ∈ zeroSet ((2:ℝ)^(n+2)),
          (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2)
        = ∑ ρ ∈ zeroSet ((2:ℝ)^(n+1)),
              (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2)
            + ∑ ρ ∈ zeroSet ((2:ℝ)^(n+2)) \ zeroSet ((2:ℝ)^(n+1)),
                (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2) := hsplit
      _ ≤ ((∑ ρ ∈ zeroSet 2,
              (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2))
            + 2 * C0 * ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + 1) / (2:ℝ)^k)
          + 2 * C0 * ((↑(n + 1) : ℝ) + 1) / (2:ℝ)^(n + 1) := by
          exact add_le_add ih hshell
      _ = (∑ ρ ∈ zeroSet 2,
              (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2))
            + 2 * C0 * ∑ k ∈ Finset.Icc 1 (n + 1), ((k : ℝ) + 1) / (2:ℝ)^k := by
          rw [hIcc]
          ring

/-- Uniform bound for `∑_{|ρ|≤T} m_ρ/(1+|ρ|²)` from the multiplicity zero counting. -/
lemma mult_zeroSet_inv_le (hZC : MultZeroCountingBound) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℝ, 2 ≤ T →
      ∑ ρ ∈ zeroSet T, (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2) ≤ K := by
  obtain ⟨C0, hC0pos, hN⟩ := hZC
  let K0 : ℝ := ∑ ρ ∈ zeroSet 2,
    (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2)
  have hK0nn : 0 ≤ K0 := Finset.sum_nonneg (fun ρ _ => by positivity)
  refine ⟨K0 + 6 * C0, by positivity, fun T hT => ?_⟩
  obtain ⟨m, hm1, hm2⟩ := WeilZeroConv.exists_dyadic_interval hT
  have hTle : T ≤ (2:ℝ)^(m+2) := le_of_lt hm2
  have hsub : zeroSet T ⊆ zeroSet ((2:ℝ)^(m+2)) := WeilZeroConv.zeroSet_mono hTle
  have hsum_le : ∑ ρ ∈ zeroSet T,
        (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2)
      ≤ ∑ ρ ∈ zeroSet ((2:ℝ)^(m+2)),
          (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ρ _ _ => by positivity)
  have hpow := mult_zeroSet_pow_le hC0pos.le hN (m + 1)
  have hgeom := WeilHadamard.geom_weight_sum_le (m + 1)
  have hC0nn : 0 ≤ 2 * C0 := by positivity
  calc ∑ ρ ∈ zeroSet T, (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2)
      ≤ ∑ ρ ∈ zeroSet ((2:ℝ)^(m+2)),
          (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2) := hsum_le
    _ ≤ K0 + 2 * C0 * ∑ k ∈ Finset.Icc 1 (m + 1), ((k : ℝ) + 1) / (2:ℝ)^k := hpow
    _ ≤ K0 + 2 * C0 * 3 := by
        have hmul : 2 * C0 * (∑ k ∈ Finset.Icc 1 (m + 1),
            ((k : ℝ) + 1) / (2:ℝ)^k) ≤ 2 * C0 * 3 :=
          mul_le_mul_of_nonneg_left hgeom hC0nn
        linarith
    _ = K0 + 6 * C0 := by ring

/-- Summability of `m_ρ/(1+|ρ|²)` over all nontrivial zeros, unconditionally. -/
lemma summable_mult_weight_zeroSet (hZC : MultZeroCountingBound) :
    Summable (fun ρ : ℂ => if NontrivialZero ρ then
      (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2) else 0) := by
  obtain ⟨K, hKnn, hK⟩ := mult_zeroSet_inv_le hZC
  apply summable_of_sum_le (c := K)
  · intro ρ
    dsimp only
    split_ifs <;> positivity
  · intro u
    let U : Finset ℂ := u.filter (fun ρ => NontrivialZero ρ)
    have hsum_eq : ∑ ρ ∈ u, (if NontrivialZero ρ then
          (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2) else 0)
        = ∑ ρ ∈ U, (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2) := by
      rw [Finset.sum_filter]
    rw [hsum_eq]
    let T : ℝ := max 2 (∑ ρ ∈ U, ‖ρ‖)
    have hT : 2 ≤ T := le_max_left _ _
    have hUsub : U ⊆ zeroSet T := by
      intro ρ hρU
      have hρ := Finset.mem_filter.mp hρU
      rw [mem_zeroSet]
      refine ⟨?_, hρ.2⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hle : ‖ρ‖ ≤ ∑ σ ∈ U, ‖σ‖ :=
        Finset.single_le_sum (fun σ _ => norm_nonneg σ) hρU
      exact hle.trans (le_max_right _ _)
    calc ∑ ρ ∈ U, (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2)
        ≤ ∑ ρ ∈ zeroSet T, (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hUsub (fun ρ _ _ => by positivity)
      _ ≤ K := hK T hT

/-- The multiplicity-weighted zero series is absolutely summable. -/
lemma summable_zero_Phi_mult {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Summable (fun ρ : ℂ => if NontrivialZero ρ then zeroMult ρ * Phi g ρ else 0) := by
  obtain ⟨Cf, hCfnn, hCf⟩ := WeilZeroConv.norm_Phi_le hg
  have hwt := summable_mult_weight_zeroSet multZeroCountingBound_unconditional
  refine Summable.of_norm_bounded
    (g := fun ρ : ℂ => (2 * Cf) * (if NontrivialZero ρ then
      (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2) else 0))
    (hwt.mul_left (2 * Cf)) ?_
  intro ρ
  by_cases h : NontrivialZero ρ
  · simp only [h, if_true]
    have hPhi := WeilHadamard.norm_Phi_le_zeroSet hg hCfnn hCf h
    have hmnn : (0:ℝ) ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) := Nat.cast_nonneg _
    calc ‖zeroMult ρ * Phi g ρ‖
        = (analyticOrderNatAt riemannZeta ρ : ℝ) * ‖Phi g ρ‖ := by
          rw [norm_mul]
          congr 1
          simp [zeroMult, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) * (2 * Cf / (1 + ‖ρ‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hPhi hmnn
      _ = (2 * Cf) * ((analyticOrderNatAt riemannZeta ρ : ℝ) / (1 + ‖ρ‖ ^ 2)) := by ring
  · simp [h]

/-- The distinct-zero series `∑_ρ Φ_g(ρ)` converges to its `tsum`. -/
lemma tendsto_sum_zeroSet_Phi {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Tendsto (fun T : ℝ => ∑ ρ ∈ zeroSet T, Phi g ρ) atTop
      (𝓝 (∑' ρ : ℂ, if NontrivialZero ρ then Phi g ρ else 0)) := by
  have hsum := WeilHadamard.summable_zero_Phi hg TargetA.zeroCountingBound
  have h := WeilHadamard.tendsto_sum_zeroSet_of_summable
    (f := fun ρ : ℂ => if NontrivialZero ρ then Phi g ρ else 0)
    hsum (fun ρ hρ => by simp [hρ])
  refine h.congr ?_
  intro T
  refine Finset.sum_congr rfl ?_
  intro ρ hρ
  simp [(mem_zeroSet.mp hρ).2]

/-- The multiplicity-weighted zero series converges to its `tsum`. -/
lemma tendsto_sum_zeroSet_Phi_mult {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Tendsto (fun T : ℝ => ∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ) atTop
      (𝓝 (∑' ρ : ℂ, if NontrivialZero ρ then zeroMult ρ * Phi g ρ else 0)) := by
  have hsum := summable_zero_Phi_mult hg
  have h := WeilHadamard.tendsto_sum_zeroSet_of_summable
    (f := fun ρ : ℂ => if NontrivialZero ρ then zeroMult ρ * Phi g ρ else 0)
    hsum (fun ρ hρ => by simp [hρ])
  refine h.congr ?_
  intro T
  refine Finset.sum_congr rfl ?_
  intro ρ hρ
  simp [(mem_zeroSet.mp hρ).2]

/-- The strip-truncated distinct-zero sum converges to the same `tsum`. -/
lemma tendsto_sum_stripSet_Phi {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Tendsto (fun T : ℝ => ∑ ρ ∈ stripSet T, Phi g ρ) atTop
      (𝓝 (∑' ρ : ℂ, if NontrivialZero ρ then Phi g ρ else 0)) := by
  have hball := tendsto_sum_zeroSet_Phi hg
  have hbs := WeilBallStrip.ballStripAgreement_of_zeroCounting TargetA.zeroCountingBound g hg
  have h := hbs.add hball
  have hfun : (fun T : ℝ =>
      ((∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ)) +
        (∑ ρ ∈ zeroSet T, Phi g ρ)) = fun T : ℝ => ∑ ρ ∈ stripSet T, Phi g ρ := by
    funext T; ring
  rw [hfun] at h
  simpa using h

/-- The strip-truncated multiplicity-weighted zero sum converges to the same `tsum`. -/
lemma tendsto_sum_stripSet_Phi_mult {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Tendsto (fun T : ℝ => ∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) atTop
      (𝓝 (∑' ρ : ℂ, if NontrivialZero ρ then zeroMult ρ * Phi g ρ else 0)) := by
  have hball := tendsto_sum_zeroSet_Phi_mult hg
  have hbs := ballStripAgreementMult_unconditional g hg
  have h := hbs.add hball
  have hfun : (fun T : ℝ =>
      ((∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) -
          (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ)) +
        (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ)) =
      fun T : ℝ => ∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ := by
    funext T; ring
  rw [hfun] at h
  simpa using h

/-- The absolutely convergent distinct-zero series. -/
noncomputable def zeroTsum (g : ℝ → ℝ) : ℂ :=
  ∑' ρ : ℂ, if NontrivialZero ρ then Phi g ρ else 0

/-- The absolutely convergent multiplicity-weighted zero series. -/
noncomputable def zeroTsumMult (g : ℝ → ℝ) : ℂ :=
  ∑' ρ : ℂ, if NontrivialZero ρ then zeroMult ρ * Phi g ρ else 0

/-- The right-hand side of the explicit formula: `2Φ(1) - (primeSumGen - archIntegral)`. -/
noncomputable def explicitTarget (g : ℝ → ℝ) : ℂ :=
  2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ)

/-- **Absolute-series form of the corrected contour shift**: the target is equivalent to
the value identity for the absolutely convergent zero series. -/
theorem contourShiftReal_iff_zeroTsum_eq :
    ContourShiftReal ↔ ∀ g : ℝ → ℝ, EvenRealTest g → zeroTsum g = explicitTarget g := by
  constructor
  · intro hCS g hg
    have hEF : ExplicitFormula31 := explicitFormula31_of_contourReal hCS
    have h1 := hEF g hg
    have h2 := tendsto_sum_zeroSet_Phi hg
    have h3 : Tendsto (fun T : ℝ => ∑ ρ ∈ zeroSet T, Phi g ρ) atTop
        (𝓝 (explicitTarget g)) := by
      have hsub := (tendsto_const_nhds (x := (2 : ℂ) * Phi g 1)).sub h1
      refine hsub.congr ?_
      intro T
      unfold zeroSide31
      rw [Phi_one_eq_Phi_zero g hg.even]
      ring
    exact tendsto_nhds_unique h2 h3
  · intro h g hg c hc
    have hL : Tendsto (fun T : ℝ => lineIntegralTrunc g c T) atTop
        (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ)) := WeilMP.mellinPerron g hg c hc
    have hC_real : Tendsto (fun T : ℝ => critLineRePartial g T) atTop
        (𝓝 (archIntegral g / 2)) := by
      have h' := (tendsto_two_mul_critLineRePartial hg).const_mul (1 / 2 : ℝ)
      have hfun : (fun T : ℝ => (1 / 2 : ℝ) * (2 * critLineRePartial g T)) =
          fun T : ℝ => critLineRePartial g T := by
        funext T; ring
      have hval : (1 / 2 : ℝ) * archIntegral g = archIntegral g / 2 := by ring
      rwa [hfun, hval] at h'
    have hC : Tendsto (fun T : ℝ => (critLineRePartial g T : ℂ)) atTop
        (𝓝 ((archIntegral g / 2 : ℝ) : ℂ)) := by
      have := (Complex.continuous_ofReal.tendsto (archIntegral g / 2)).comp hC_real
      simpa [Function.comp_def] using this
    have hS : Tendsto (fun T : ℝ => ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ) atTop
        (𝓝 ((1 / 2 : ℂ) * zeroTsum g)) := by
      have hstrip := (tendsto_sum_stripSet_Phi hg).const_mul (1 / 2 : ℂ)
      refine hstrip.congr ?_
      intro T
      exact (sum_strip_weighted g hg T).symm
    have hlim : Tendsto (fun T : ℝ =>
        lineIntegralTrunc g c T - Phi g 1 + (∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
          - (critLineRePartial g T : ℂ)) atTop
        (𝓝 (((primeSumGen g / 2 : ℝ) : ℂ) - Phi g 1 + ((1 / 2 : ℂ) * zeroTsum g)
          - ((archIntegral g / 2 : ℝ) : ℂ))) :=
      ((hL.sub (tendsto_const_nhds (x := Phi g 1))).add hS).sub hC
    have hval : ((primeSumGen g / 2 : ℝ) : ℂ) - Phi g 1 + ((1 / 2 : ℂ) * zeroTsum g)
        - ((archIntegral g / 2 : ℝ) : ℂ) = 0 := by
      rw [h g hg]
      unfold explicitTarget
      push_cast
      ring
    rw [hval] at hlim
    refine hlim.congr ?_
    intro T
    ring

/-- **Absolute-series form of the multiplicity-corrected contour shift**. -/
theorem contourShiftMult_iff_zeroTsumMult_eq :
    ContourShiftMult ↔
      ∀ g : ℝ → ℝ, EvenRealTest g → zeroTsumMult g = explicitTarget g := by
  constructor
  · intro hCM g hg
    have hEF : ExplicitFormula31Mult :=
      explicitFormula31Mult_of_multZeroCounting_contourMult
        multZeroCountingBound_unconditional hCM
    have h1 := hEF g hg
    have h2 := tendsto_sum_zeroSet_Phi_mult hg
    have h3 : Tendsto (fun T : ℝ => ∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ) atTop
        (𝓝 (explicitTarget g)) := by
      have hsub := (tendsto_const_nhds (x := (2 : ℂ) * Phi g 1)).sub h1
      refine hsub.congr ?_
      intro T
      unfold zeroSide31Mult
      rw [Phi_one_eq_Phi_zero g hg.even]
      ring
    exact tendsto_nhds_unique h2 h3
  · intro h g hg c hc
    have hL : Tendsto (fun T : ℝ => lineIntegralTrunc g c T) atTop
        (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ)) := WeilMP.mellinPerron g hg c hc
    have hC_real : Tendsto (fun T : ℝ => critLineRePartial g T) atTop
        (𝓝 (archIntegral g / 2)) := by
      have h' := (tendsto_two_mul_critLineRePartial hg).const_mul (1 / 2 : ℝ)
      have hfun : (fun T : ℝ => (1 / 2 : ℝ) * (2 * critLineRePartial g T)) =
          fun T : ℝ => critLineRePartial g T := by
        funext T; ring
      have hval : (1 / 2 : ℝ) * archIntegral g = archIntegral g / 2 := by ring
      rwa [hfun, hval] at h'
    have hC : Tendsto (fun T : ℝ => (critLineRePartial g T : ℂ)) atTop
        (𝓝 ((archIntegral g / 2 : ℝ) : ℂ)) := by
      have := (Complex.continuous_ofReal.tendsto (archIntegral g / 2)).comp hC_real
      simpa [Function.comp_def] using this
    have hS : Tendsto (fun T : ℝ =>
        ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) atTop
        (𝓝 ((1 / 2 : ℂ) * zeroTsumMult g)) := by
      have hstrip := (tendsto_sum_stripSet_Phi_mult hg).const_mul (1 / 2 : ℂ)
      refine hstrip.congr ?_
      intro T
      exact (sum_strip_weighted_mult g hg T).symm
    have hlim : Tendsto (fun T : ℝ =>
        lineIntegralTrunc g c T - Phi g 1
          + (∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
          - (critLineRePartial g T : ℂ)) atTop
        (𝓝 (((primeSumGen g / 2 : ℝ) : ℂ) - Phi g 1
          + ((1 / 2 : ℂ) * zeroTsumMult g) - ((archIntegral g / 2 : ℝ) : ℂ))) :=
      ((hL.sub (tendsto_const_nhds (x := Phi g 1))).add hS).sub hC
    have hval : ((primeSumGen g / 2 : ℝ) : ℂ) - Phi g 1 + ((1 / 2 : ℂ) * zeroTsumMult g)
        - ((archIntegral g / 2 : ℝ) : ℂ) = 0 := by
      rw [h g hg]
      unfold explicitTarget
      push_cast
      ring
    rw [hval] at hlim
    refine hlim.congr ?_
    intro T
    ring

/-! ## Part 6. Reality of the explicit formula zero sides and the multiplicity defect -/

lemma zeroSide31_conj (g : ℝ → ℝ) (hg : EvenRealTest g) (T : ℝ) :
    starRingEnd ℂ (zeroSide31 g T) = zeroSide31 g T := by
  unfold zeroSide31
  simp only [map_sub, map_add]
  rw [Phi_one_conj, Phi_zero_conj, sum_zeroSet_conj g T]

lemma zeroSide31Mult_conj (g : ℝ → ℝ) (T : ℝ) :
    starRingEnd ℂ (zeroSide31Mult g T) = zeroSide31Mult g T := by
  unfold zeroSide31Mult
  simp only [map_sub, map_add]
  rw [Phi_one_conj, Phi_zero_conj, sum_zeroSet_zeroMult_conj g T]

/-- The explicit formula is equivalent to its real-part form. -/
theorem explicitFormula31_iff_re :
    ExplicitFormula31 ↔ ∀ g : ℝ → ℝ, EvenRealTest g →
      Tendsto (fun T : ℝ => (zeroSide31 g T).re) atTop
        (𝓝 (primeSumGen g - archIntegral g)) := by
  constructor
  · intro h g hg
    have h' := h g hg
    have := (Complex.continuous_re.tendsto ((primeSumGen g - archIntegral g : ℝ) : ℂ)).comp h'
    simpa [Function.comp_def] using this
  · intro h g hg
    have hre := h g hg
    have hcast : Tendsto (fun T : ℝ => ((zeroSide31 g T).re : ℂ)) atTop
        (𝓝 (((primeSumGen g - archIntegral g : ℝ) : ℂ))) := by
      have := (Complex.continuous_ofReal.tendsto (primeSumGen g - archIntegral g)).comp hre
      simpa [Function.comp_def] using this
    have hEq : (fun T : ℝ => ((zeroSide31 g T).re : ℂ)) = fun T => zeroSide31 g T := by
      funext T
      apply Complex.ext
      · simp
      · simp [Complex.conj_eq_iff_im.mp (zeroSide31_conj g hg T)]
    rwa [hEq] at hcast

theorem explicitFormula31Mult_iff_re :
    ExplicitFormula31Mult ↔ ∀ g : ℝ → ℝ, EvenRealTest g →
      Tendsto (fun T : ℝ => (zeroSide31Mult g T).re) atTop
        (𝓝 (primeSumGen g - archIntegral g)) := by
  constructor
  · intro h g hg
    have h' := h g hg
    have := (Complex.continuous_re.tendsto ((primeSumGen g - archIntegral g : ℝ) : ℂ)).comp h'
    simpa [Function.comp_def] using this
  · intro h g hg
    have hre := h g hg
    have hcast : Tendsto (fun T : ℝ => ((zeroSide31Mult g T).re : ℂ)) atTop
        (𝓝 (((primeSumGen g - archIntegral g : ℝ) : ℂ))) := by
      have := (Complex.continuous_ofReal.tendsto (primeSumGen g - archIntegral g)).comp hre
      simpa [Function.comp_def] using this
    have hEq : (fun T : ℝ => ((zeroSide31Mult g T).re : ℂ)) = fun T => zeroSide31Mult g T := by
      funext T
      apply Complex.ext
      · simp
      · simp [Complex.conj_eq_iff_im.mp (zeroSide31Mult_conj g T)]
    rwa [hEq] at hcast

/-- The absolutely convergent multiplicity-defect series `∑_ρ (m_ρ - 1) Φ_g(ρ)`. -/
noncomputable def defectTsum (g : ℝ → ℝ) : ℂ :=
  ∑' ρ : ℂ, if NontrivialZero ρ then (zeroMult ρ - 1) * Phi g ρ else 0

lemma summable_zero_Phi_defect (g : ℝ → ℝ) (hg : EvenRealTest g) :
    Summable (fun ρ : ℂ => if NontrivialZero ρ then (zeroMult ρ - 1) * Phi g ρ else 0) := by
  have h1 := summable_zero_Phi_mult hg
  have h2 := WeilHadamard.summable_zero_Phi hg TargetA.zeroCountingBound
  have hsub := h1.sub h2
  refine hsub.congr ?_
  intro ρ
  by_cases h : NontrivialZero ρ <;> simp [h, sub_mul]

lemma defectTsum_eq_sub (g : ℝ → ℝ) (hg : EvenRealTest g) :
    defectTsum g = zeroTsumMult g - zeroTsum g := by
  unfold defectTsum zeroTsumMult zeroTsum
  have h1 := summable_zero_Phi_mult hg
  have h2 := WeilHadamard.summable_zero_Phi hg TargetA.zeroCountingBound
  rw [← h1.tsum_sub h2]
  congr 1 with ρ
  by_cases h : NontrivialZero ρ <;> simp [h, sub_mul]

/-- Conjugation symmetry of the zero `tsum`. -/
lemma zeroTsum_conj (g : ℝ → ℝ) :
    starRingEnd ℂ (zeroTsum g) = zeroTsum g := by
  let e : ℂ ≃ ℂ :=
    { toFun := starRingEnd ℂ
      invFun := starRingEnd ℂ
      left_inv := by intro x; simp
      right_inv := by intro x; simp }
  have hreindex : ∑' ρ : ℂ, (starRingEnd ℂ)
        (if NontrivialZero ρ then Phi g ρ else 0)
      = ∑' ρ : ℂ, (if NontrivialZero ρ then Phi g ρ else 0) := by
    calc ∑' ρ : ℂ, (starRingEnd ℂ) (if NontrivialZero ρ then Phi g ρ else 0)
        = ∑' ρ : ℂ, (if NontrivialZero (e ρ) then Phi g (e ρ) else 0) := by
            refine tsum_congr ?_
            intro ρ
            by_cases h : NontrivialZero ρ
            · simp only [h, if_true, e, Equiv.coe_fn_mk]
              rw [Phi_conj]
              have hc : NontrivialZero (starRingEnd ℂ ρ) := h.conj
              simp [hc]
            · simp only [h, if_false, map_zero]
              have hc : ¬ NontrivialZero (e ρ) := by
                intro hh
                have h2 : NontrivialZero (starRingEnd ℂ (e ρ)) := hh.conj
                have : starRingEnd ℂ (e ρ) = ρ := by simp [e]
                rw [this] at h2
                exact h h2
              simp [hc]
      _ = ∑' ρ : ℂ, (if NontrivialZero ρ then Phi g ρ else 0) :=
        Equiv.tsum_eq e (fun ρ : ℂ => if NontrivialZero ρ then Phi g ρ else 0)
  unfold zeroTsum
  rw [Complex.conj_tsum]
  exact hreindex

lemma zeroTsumMult_conj (g : ℝ → ℝ) :
    starRingEnd ℂ (zeroTsumMult g) = zeroTsumMult g := by
  let e : ℂ ≃ ℂ :=
    { toFun := starRingEnd ℂ
      invFun := starRingEnd ℂ
      left_inv := by intro x; simp
      right_inv := by intro x; simp }
  have hreindex : ∑' ρ : ℂ, (starRingEnd ℂ)
        (if NontrivialZero ρ then zeroMult ρ * Phi g ρ else 0)
      = ∑' ρ : ℂ, (if NontrivialZero ρ then zeroMult ρ * Phi g ρ else 0) := by
    calc ∑' ρ : ℂ, (starRingEnd ℂ)
          (if NontrivialZero ρ then zeroMult ρ * Phi g ρ else 0)
        = ∑' ρ : ℂ, (if NontrivialZero (e ρ) then zeroMult (e ρ) * Phi g (e ρ) else 0) := by
            refine tsum_congr ?_
            intro ρ
            by_cases h : NontrivialZero ρ
            · simp only [h, if_true, e, Equiv.coe_fn_mk]
              rw [map_mul, zeroMult_conj_apply, Phi_conj, zeroMult_conj h]
              have hc : NontrivialZero (starRingEnd ℂ ρ) := h.conj
              simp [hc]
            · simp only [h, if_false, map_zero]
              have hc : ¬ NontrivialZero (e ρ) := by
                intro hh
                have h2 : NontrivialZero (starRingEnd ℂ (e ρ)) := hh.conj
                have : starRingEnd ℂ (e ρ) = ρ := by simp [e]
                rw [this] at h2
                exact h h2
              simp [hc]
      _ = ∑' ρ : ℂ, (if NontrivialZero ρ then zeroMult ρ * Phi g ρ else 0) :=
        Equiv.tsum_eq e (fun ρ : ℂ => if NontrivialZero ρ then zeroMult ρ * Phi g ρ else 0)
  unfold zeroTsumMult
  rw [Complex.conj_tsum]
  exact hreindex

lemma defectTsum_conj (g : ℝ → ℝ) (hg : EvenRealTest g) :
    starRingEnd ℂ (defectTsum g) = defectTsum g := by
  rw [defectTsum_eq_sub g hg]
  simp only [map_sub, zeroTsumMult_conj, zeroTsum_conj]

/-- Under `ContourShiftReal`, `ContourShiftMult` is equivalent to the vanishing of the
multiplicity defect series. -/
theorem contourShiftMult_iff_of_contourShiftReal (h : ContourShiftReal) :
    ContourShiftMult ↔ ∀ g : ℝ → ℝ, EvenRealTest g → defectTsum g = 0 := by
  have hV : ∀ g : ℝ → ℝ, EvenRealTest g → zeroTsum g = explicitTarget g :=
    contourShiftReal_iff_zeroTsum_eq.mp h
  constructor
  · intro hM g hg
    have hM' := contourShiftMult_iff_zeroTsumMult_eq.mp hM g hg
    rw [defectTsum_eq_sub g hg, hM', hV g hg, sub_self]
  · intro hD
    rw [contourShiftMult_iff_zeroTsumMult_eq]
    intro g hg
    have hsum : zeroTsumMult g = zeroTsum g + defectTsum g := by
      rw [defectTsum_eq_sub g hg]; ring
    rw [hsum, hV g hg, hD g hg, add_zero]

/-- Under `ContourShiftMult`, `ContourShiftReal` is equivalent to the vanishing of the
multiplicity defect series. -/
theorem contourShiftReal_iff_of_contourShiftMult (h : ContourShiftMult) :
    ContourShiftReal ↔ ∀ g : ℝ → ℝ, EvenRealTest g → defectTsum g = 0 := by
  have hV : ∀ g : ℝ → ℝ, EvenRealTest g → zeroTsumMult g = explicitTarget g :=
    contourShiftMult_iff_zeroTsumMult_eq.mp h
  constructor
  · intro hR g hg
    have hR' := contourShiftReal_iff_zeroTsum_eq.mp hR g hg
    have hsum : zeroTsumMult g = zeroTsum g + defectTsum g := by
      rw [defectTsum_eq_sub g hg]; ring
    have h1 := hV g hg
    rw [hsum, hR'] at h1
    exact add_left_cancel (by rw [h1, add_zero])
  · intro hD
    rw [contourShiftReal_iff_zeroTsum_eq]
    intro g hg
    have hsum : zeroTsumMult g = zeroTsum g + defectTsum g := by
      rw [defectTsum_eq_sub g hg]; ring
    have h1 := hV g hg
    rw [hsum, hD g hg, add_zero] at h1
    exact h1

theorem contourShiftReal_and_mult_iff :
    (ContourShiftReal ∧ ContourShiftMult) ↔
      (ContourShiftReal ∧ ∀ g : ℝ → ℝ, EvenRealTest g → defectTsum g = 0) :=
  ⟨fun h => ⟨h.1, (contourShiftMult_iff_of_contourShiftReal h.1).mp h.2⟩,
   fun h => ⟨h.1, (contourShiftMult_iff_of_contourShiftReal h.1).mpr h.2⟩⟩

/-! ## Part 7. Reflection pairing of the zero series: half-plane form -/

/-- Reflection pairing for an absolutely summable series supported on the nontrivial
zeros and invariant under `ρ ↦ 1 - ρ`: the total sum is twice the right half-plane sum
plus the critical-line sum. -/
lemma tsum_reflection_pair {f : ℂ → ℂ} (hf : Summable f)
    (hzero : ∀ ρ : ℂ, ¬ NontrivialZero ρ → f ρ = 0)
    (hone : ∀ ρ : ℂ, NontrivialZero ρ → f (1 - ρ) = f ρ) :
    (∑' ρ : ℂ, f ρ) =
      2 * (∑' ρ : ℂ, if NontrivialZero ρ ∧ 1 / 2 < ρ.re then f ρ else 0)
        + (∑' ρ : ℂ, if NontrivialZero ρ ∧ ρ.re = 1 / 2 then f ρ else 0) := by
  set A : Set ℂ := {ρ : ℂ | NontrivialZero ρ ∧ 1 / 2 < ρ.re} with hA
  set C : Set ℂ := {ρ : ℂ | NontrivialZero ρ ∧ ρ.re = 1 / 2} with hC
  set D : Set ℂ := {ρ : ℂ | NontrivialZero ρ ∧ ρ.re < 1 / 2} with hD
  have hsumA : Summable (A.indicator f) := hf.indicator A
  have hsumC : Summable (C.indicator f) := hf.indicator C
  have hsumD : Summable (D.indicator f) := hf.indicator D
  have hpoint : ∀ ρ : ℂ, f ρ = A.indicator f ρ + C.indicator f ρ + D.indicator f ρ := by
    intro ρ
    by_cases hN : NontrivialZero ρ
    · rcases lt_trichotomy ρ.re (1 / 2) with hlt | heq | hgt
      · have hDmem : ρ ∈ D := ⟨hN, hlt⟩
        have hAn : ρ ∉ A := by rintro ⟨_, h⟩; linarith
        have hCn : ρ ∉ C := by rintro ⟨_, h⟩; linarith
        simp [Set.indicator, hDmem, hAn, hCn]
      · have hCmem : ρ ∈ C := ⟨hN, heq⟩
        have hAn : ρ ∉ A := by rintro ⟨_, h⟩; linarith
        have hDn : ρ ∉ D := by rintro ⟨_, h⟩; linarith
        simp [Set.indicator, hCmem, hAn, hDn]
      · have hAmem : ρ ∈ A := ⟨hN, hgt⟩
        have hCn : ρ ∉ C := by rintro ⟨_, h⟩; linarith
        have hDn : ρ ∉ D := by rintro ⟨_, h⟩; linarith
        simp [Set.indicator, hAmem, hCn, hDn]
    · have hAn : ρ ∉ A := fun h => hN h.1
      have hCn : ρ ∉ C := fun h => hN h.1
      have hDn : ρ ∉ D := fun h => hN h.1
      simp [Set.indicator, hAn, hCn, hDn, hzero ρ hN]
  have htsum_split : (∑' ρ : ℂ, f ρ) =
      (∑' ρ : ℂ, A.indicator f ρ) + (∑' ρ : ℂ, C.indicator f ρ)
        + (∑' ρ : ℂ, D.indicator f ρ) := by
    calc (∑' ρ : ℂ, f ρ)
        = ∑' ρ : ℂ, (A.indicator f ρ + C.indicator f ρ + D.indicator f ρ) :=
          tsum_congr (fun ρ => hpoint ρ)
      _ = (∑' ρ : ℂ, (A.indicator f + C.indicator f) ρ) + ∑' ρ : ℂ, D.indicator f ρ :=
          (hsumA.add hsumC).tsum_add hsumD
      _ = ((∑' ρ : ℂ, A.indicator f ρ) + (∑' ρ : ℂ, C.indicator f ρ))
            + (∑' ρ : ℂ, D.indicator f ρ) := by
          simp only [Pi.add_apply]
          rw [hsumA.tsum_add hsumC]
  have hAeq : (∑' ρ : ℂ, A.indicator f ρ) = ∑' x : A, f x := (tsum_subtype A f).symm
  have hCeq : (∑' ρ : ℂ, C.indicator f ρ) = ∑' x : C, f x := (tsum_subtype C f).symm
  have hDeq : (∑' ρ : ℂ, D.indicator f ρ) = ∑' x : D, f x := (tsum_subtype D f).symm
  let e : D ≃ A :=
    { toFun := fun d => ⟨1 - (d : ℂ), by
        have hd : NontrivialZero (d : ℂ) ∧ (d : ℂ).re < 1 / 2 := d.2
        refine ⟨hd.1.one_sub, ?_⟩
        simp only [Complex.sub_re, Complex.one_re]
        linarith [hd.2]⟩
      invFun := fun a => ⟨1 - (a : ℂ), by
        have ha : NontrivialZero (a : ℂ) ∧ 1 / 2 < (a : ℂ).re := a.2
        refine ⟨ha.1.one_sub, ?_⟩
        simp only [Complex.sub_re, Complex.one_re]
        linarith [ha.2]⟩
      left_inv := by intro d; apply Subtype.ext; simp
      right_inv := by intro a; apply Subtype.ext; simp }
  have hDA : (∑' x : D, f x) = ∑' x : A, f x := by
    have h := Equiv.tsum_eq e (fun a : A => f (a : ℂ))
    calc (∑' x : D, f x) = ∑' c : D, f ((e c : A) : ℂ) := by
          refine tsum_congr ?_
          intro d
          change f (d : ℂ) = f ((e d : A) : ℂ)
          have he : ((e d : A) : ℂ) = 1 - (d : ℂ) := rfl
          rw [he]
          exact (hone (d : ℂ) d.2.1).symm
      _ = ∑' b : A, f (b : ℂ) := h
  have hAif : (∑' ρ : ℂ, if NontrivialZero ρ ∧ 1 / 2 < ρ.re then f ρ else 0)
      = ∑' x : A, f x := by
    rw [← hAeq]
    refine tsum_congr ?_
    intro ρ
    have hmem : ρ ∈ A ↔ (NontrivialZero ρ ∧ 1 / 2 < ρ.re) := by simp [hA]
    by_cases h : ρ ∈ A
    · have hcond : NontrivialZero ρ ∧ (1 / 2 : ℝ) < ρ.re := hmem.mp h
      rw [if_pos hcond, Set.indicator_of_mem h f]
    · have hcond : ¬ (NontrivialZero ρ ∧ (1 / 2 : ℝ) < ρ.re) := by rwa [← hmem]
      rw [if_neg hcond, Set.indicator_of_notMem h f]
  have hCif : (∑' ρ : ℂ, if NontrivialZero ρ ∧ ρ.re = 1 / 2 then f ρ else 0)
      = ∑' x : C, f x := by
    rw [← hCeq]
    refine tsum_congr ?_
    intro ρ
    have hmem : ρ ∈ C ↔ (NontrivialZero ρ ∧ ρ.re = 1 / 2) := by simp [hC]
    by_cases h : ρ ∈ C
    · have hcond : NontrivialZero ρ ∧ ρ.re = (1 / 2 : ℝ) := hmem.mp h
      rw [if_pos hcond, Set.indicator_of_mem h f]
    · have hcond : ¬ (NontrivialZero ρ ∧ ρ.re = (1 / 2 : ℝ)) := by rwa [← hmem]
      rw [if_neg hcond, Set.indicator_of_notMem h f]
  rw [htsum_split, hAeq, hCeq, hDeq, hDA, hAif, hCif]
  ring

/-- The right half-plane zero series `∑_{Re ρ > 1/2} Φ_g(ρ)`. -/
noncomputable def zeroTsumRight (g : ℝ → ℝ) : ℂ :=
  ∑' ρ : ℂ, if NontrivialZero ρ ∧ 1 / 2 < ρ.re then Phi g ρ else 0

/-- The critical-line zero series `∑_{Re ρ = 1/2} Φ_g(ρ)`. -/
noncomputable def zeroTsumCrit (g : ℝ → ℝ) : ℂ :=
  ∑' ρ : ℂ, if NontrivialZero ρ ∧ ρ.re = 1 / 2 then Phi g ρ else 0

/-- Reflection pairing for the distinct-zero series. -/
theorem zeroTsum_eq_reflection (g : ℝ → ℝ) (hg : EvenRealTest g) :
    zeroTsum g = 2 * zeroTsumRight g + zeroTsumCrit g := by
  have hsum : Summable (fun ρ : ℂ => if NontrivialZero ρ then Phi g ρ else 0) :=
    WeilHadamard.summable_zero_Phi hg TargetA.zeroCountingBound
  have hzero : ∀ ρ : ℂ, ¬ NontrivialZero ρ →
      (if NontrivialZero ρ then Phi g ρ else 0) = 0 := fun ρ hρ => by simp [hρ]
  have hone : ∀ ρ : ℂ, NontrivialZero ρ →
      (if NontrivialZero (1 - ρ) then Phi g (1 - ρ) else 0) =
        (if NontrivialZero ρ then Phi g ρ else 0) := by
    intro ρ hρ
    have h1 : NontrivialZero (1 - ρ) := hρ.one_sub
    simp only [h1, hρ, if_true]
    rw [Phi_one_sub g hg.even]
  have hpair := tsum_reflection_pair hsum hzero hone
  have hRhalf : (∑' ρ : ℂ, if NontrivialZero ρ ∧ 1 / 2 < ρ.re then
        (if NontrivialZero ρ then Phi g ρ else 0) else 0)
      = ∑' ρ : ℂ, if NontrivialZero ρ ∧ 1 / 2 < ρ.re then Phi g ρ else 0 := by
    refine tsum_congr ?_
    intro ρ
    by_cases hN : NontrivialZero ρ
    · by_cases hre : (1 / 2 : ℝ) < ρ.re <;> simp [hN, hre]
    · simp [hN]
  have hCcrit : (∑' ρ : ℂ, if NontrivialZero ρ ∧ ρ.re = 1 / 2 then
        (if NontrivialZero ρ then Phi g ρ else 0) else 0)
      = ∑' ρ : ℂ, if NontrivialZero ρ ∧ ρ.re = 1 / 2 then Phi g ρ else 0 := by
    refine tsum_congr ?_
    intro ρ
    by_cases hN : NontrivialZero ρ
    · by_cases hre : ρ.re = (1 / 2 : ℝ) <;> simp [hN, hre]
    · simp [hN]
  unfold zeroTsum zeroTsumRight zeroTsumCrit
  rw [hpair, hRhalf, hCcrit]

/-- The multiplicity-weighted version of the reflection pairing. -/
theorem zeroTsumMult_eq_reflection (g : ℝ → ℝ) (hg : EvenRealTest g) :
    zeroTsumMult g =
      2 * (∑' ρ : ℂ, if NontrivialZero ρ ∧ 1 / 2 < ρ.re then zeroMult ρ * Phi g ρ else 0)
        + (∑' ρ : ℂ, if NontrivialZero ρ ∧ ρ.re = 1 / 2 then zeroMult ρ * Phi g ρ else 0) := by
  have hsum : Summable (fun ρ : ℂ =>
      if NontrivialZero ρ then zeroMult ρ * Phi g ρ else 0) := summable_zero_Phi_mult hg
  have hzero : ∀ ρ : ℂ, ¬ NontrivialZero ρ →
      (if NontrivialZero ρ then zeroMult ρ * Phi g ρ else 0) = 0 := fun ρ hρ => by simp [hρ]
  have hone : ∀ ρ : ℂ, NontrivialZero ρ →
      (if NontrivialZero (1 - ρ) then zeroMult (1 - ρ) * Phi g (1 - ρ) else 0) =
        (if NontrivialZero ρ then zeroMult ρ * Phi g ρ else 0) := by
    intro ρ hρ
    have h1 : NontrivialZero (1 - ρ) := hρ.one_sub
    simp only [h1, hρ, if_true]
    rw [Phi_one_sub g hg.even]
    congr 1
    unfold zeroMult
    rw [analyticOrderNatAt_riemannZeta_one_sub hρ]
  have hpair := tsum_reflection_pair hsum hzero hone
  have hRhalf : (∑' ρ : ℂ, if NontrivialZero ρ ∧ 1 / 2 < ρ.re then
        (if NontrivialZero ρ then zeroMult ρ * Phi g ρ else 0) else 0)
      = ∑' ρ : ℂ, if NontrivialZero ρ ∧ 1 / 2 < ρ.re then
          zeroMult ρ * Phi g ρ else 0 := by
    refine tsum_congr ?_
    intro ρ
    by_cases hN : NontrivialZero ρ
    · by_cases hre : (1 / 2 : ℝ) < ρ.re <;> simp [hN, hre]
    · simp [hN]
  have hCcrit : (∑' ρ : ℂ, if NontrivialZero ρ ∧ ρ.re = 1 / 2 then
        (if NontrivialZero ρ then zeroMult ρ * Phi g ρ else 0) else 0)
      = ∑' ρ : ℂ, if NontrivialZero ρ ∧ ρ.re = 1 / 2 then
          zeroMult ρ * Phi g ρ else 0 := by
    refine tsum_congr ?_
    intro ρ
    by_cases hN : NontrivialZero ρ
    · by_cases hre : ρ.re = (1 / 2 : ℝ) <;> simp [hN, hre]
    · simp [hN]
  unfold zeroTsumMult
  rw [hpair, hRhalf, hCcrit]

/-- **Half-plane form of the corrected contour shift**: the target is equivalent to the
value identity for the series over `Re ρ > 1/2` with weight `1` and the critical-line
series with weight `1/2`. -/
theorem contourShiftReal_iff_halfPlane :
    ContourShiftReal ↔
      ∀ g : ℝ → ℝ, EvenRealTest g →
        zeroTsumRight g + (1 / 2) * zeroTsumCrit g = (1 / 2) * explicitTarget g := by
  rw [contourShiftReal_iff_zeroTsum_eq]
  constructor
  · intro h g hg
    have h1 := h g hg
    rw [zeroTsum_eq_reflection g hg] at h1
    calc zeroTsumRight g + (1 / 2) * zeroTsumCrit g
        = (1 / 2) * (2 * zeroTsumRight g + zeroTsumCrit g) := by ring
      _ = (1 / 2) * explicitTarget g := by rw [h1]
  · intro h g hg
    have h1 := h g hg
    rw [zeroTsum_eq_reflection g hg]
    calc 2 * zeroTsumRight g + zeroTsumCrit g
        = 2 * (zeroTsumRight g + (1 / 2) * zeroTsumCrit g) := by ring
      _ = 2 * ((1 / 2) * explicitTarget g) := by rw [h1]
      _ = explicitTarget g := by ring

/-! ## Part 8. Named missing ingredient: the absolute zero-series value identity -/

/-- The single missing identity in absolute-series form: the value of the absolutely
convergent distinct-zero series `∑_ρ Φ_g(ρ)` equals the right-hand side of (3.1). -/
def ZeroSumValueIdentity : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g → zeroTsum g = explicitTarget g

/-- The multiplicity-corrected absolute zero-series value identity. -/
def ZeroSumValueIdentityMult : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g → zeroTsumMult g = explicitTarget g

theorem contourShiftReal_of_zeroSumValueIdentity (h : ZeroSumValueIdentity) :
    ContourShiftReal :=
  contourShiftReal_iff_zeroTsum_eq.mpr h

theorem zeroSumValueIdentity_of_contourShiftReal (h : ContourShiftReal) :
    ZeroSumValueIdentity :=
  contourShiftReal_iff_zeroTsum_eq.mp h

theorem contourShiftMult_of_zeroSumValueIdentityMult (h : ZeroSumValueIdentityMult) :
    ContourShiftMult :=
  contourShiftMult_iff_zeroTsumMult_eq.mpr h

theorem zeroSumValueIdentityMult_of_contourShiftMult (h : ContourShiftMult) :
    ZeroSumValueIdentityMult :=
  contourShiftMult_iff_zeroTsumMult_eq.mp h

theorem zeroSumValueIdentity_iff_contourShiftReal :
    ZeroSumValueIdentity ↔ ContourShiftReal :=
  ⟨contourShiftReal_of_zeroSumValueIdentity, zeroSumValueIdentity_of_contourShiftReal⟩

theorem zeroSumValueIdentityMult_iff_contourShiftMult :
    ZeroSumValueIdentityMult ↔ ContourShiftMult :=
  ⟨contourShiftMult_of_zeroSumValueIdentityMult, zeroSumValueIdentityMult_of_contourShiftMult⟩

/-- The half-plane version of the missing identity. -/
def ZeroSumValueIdentityHalfPlane : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g →
    zeroTsumRight g + (1 / 2) * zeroTsumCrit g = (1 / 2) * explicitTarget g

theorem zeroSumValueIdentityHalfPlane_iff_contourShiftReal :
    ZeroSumValueIdentityHalfPlane ↔ ContourShiftReal :=
  contourShiftReal_iff_halfPlane.symm

/-! ## Part 9. The weighted zero series as an absolutely convergent `tsum` -/

/-- The actual weighted zero series appearing in `ContourShiftReal`. -/
noncomputable def zeroTsumWeighted (g : ℝ → ℝ) : ℂ :=
  ∑' ρ : ℂ, if NontrivialZero ρ then zeroWeight ρ * Phi g ρ else 0

/-- The multiplicity-weighted zero series appearing in `ContourShiftMult`. -/
noncomputable def zeroTsumWeightedMult (g : ℝ → ℝ) : ℂ :=
  ∑' ρ : ℂ, if NontrivialZero ρ then zeroMult ρ * zeroWeight ρ * Phi g ρ else 0

lemma norm_zeroWeight_le_one (ρ : ℂ) : ‖zeroWeight ρ‖ ≤ 1 := by
  unfold zeroWeight
  split_ifs
  · simp
  · norm_num
  · simp

lemma summable_zero_Phi_weighted {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Summable (fun ρ : ℂ => if NontrivialZero ρ then zeroWeight ρ * Phi g ρ else 0) := by
  have hbase := (WeilHadamard.summable_zero_Phi hg TargetA.zeroCountingBound).norm
  refine Summable.of_norm_bounded hbase ?_
  intro ρ
  by_cases h : NontrivialZero ρ
  · simp only [h, if_true]
    calc ‖zeroWeight ρ * Phi g ρ‖ = ‖zeroWeight ρ‖ * ‖Phi g ρ‖ := norm_mul _ _
      _ ≤ 1 * ‖Phi g ρ‖ :=
          mul_le_mul_of_nonneg_right (norm_zeroWeight_le_one ρ) (norm_nonneg _)
      _ = ‖Phi g ρ‖ := one_mul _
  · simp [h]

lemma summable_zero_Phi_weightedMult {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Summable (fun ρ : ℂ =>
      if NontrivialZero ρ then zeroMult ρ * zeroWeight ρ * Phi g ρ else 0) := by
  have hbase := (summable_zero_Phi_mult hg).norm
  refine Summable.of_norm_bounded hbase ?_
  intro ρ
  by_cases h : NontrivialZero ρ
  · simp only [h, if_true]
    rw [show zeroMult ρ * zeroWeight ρ * Phi g ρ = zeroWeight ρ * (zeroMult ρ * Phi g ρ) by ring,
      norm_mul]
    calc ‖zeroWeight ρ‖ * ‖zeroMult ρ * Phi g ρ‖ ≤ 1 * ‖zeroMult ρ * Phi g ρ‖ :=
          mul_le_mul_of_nonneg_right (norm_zeroWeight_le_one ρ) (norm_nonneg _)
      _ = ‖zeroMult ρ * Phi g ρ‖ := one_mul _
  · simp [h]

lemma summable_zero_Phi_right {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Summable (fun ρ : ℂ =>
      if NontrivialZero ρ ∧ (1 / 2 : ℝ) < ρ.re then Phi g ρ else 0) := by
  have hbase := (WeilHadamard.summable_zero_Phi hg TargetA.zeroCountingBound).norm
  refine Summable.of_norm_bounded hbase ?_
  intro ρ
  by_cases h : NontrivialZero ρ ∧ (2⁻¹ : ℝ) < ρ.re
  · simp [h.1, h.2]
  · simp [h]

lemma summable_zero_Phi_crit {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Summable (fun ρ : ℂ =>
      if NontrivialZero ρ ∧ ρ.re = (1 / 2 : ℝ) then Phi g ρ else 0) := by
  have hbase := (WeilHadamard.summable_zero_Phi hg TargetA.zeroCountingBound).norm
  refine Summable.of_norm_bounded hbase ?_
  intro ρ
  by_cases h : NontrivialZero ρ ∧ ρ.re = (2⁻¹ : ℝ)
  · simp [h.1, h.2]
  · simp [h]

lemma summable_zero_Phi_right_mult {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Summable (fun ρ : ℂ => if NontrivialZero ρ ∧ (1 / 2 : ℝ) < ρ.re then
      zeroMult ρ * Phi g ρ else 0) := by
  have hbase := (summable_zero_Phi_mult hg).norm
  refine Summable.of_norm_bounded hbase ?_
  intro ρ
  by_cases h : NontrivialZero ρ ∧ (2⁻¹ : ℝ) < ρ.re
  · simp [h.1, h.2]
  · simp [h]

lemma summable_zero_Phi_crit_mult {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Summable (fun ρ : ℂ => if NontrivialZero ρ ∧ ρ.re = (1 / 2 : ℝ) then
      zeroMult ρ * Phi g ρ else 0) := by
  have hbase := (summable_zero_Phi_mult hg).norm
  refine Summable.of_norm_bounded hbase ?_
  intro ρ
  by_cases h : NontrivialZero ρ ∧ ρ.re = (2⁻¹ : ℝ)
  · simp [h.1, h.2]
  · simp [h]

/-- The weighted zero series is the right half-plane series plus half the critical-line
series. -/
lemma zeroTsumWeighted_eq_reflection (g : ℝ → ℝ) (hg : EvenRealTest g) :
    zeroTsumWeighted g = zeroTsumRight g + (1 / 2) * zeroTsumCrit g := by
  have hR := summable_zero_Phi_right hg
  have hC := summable_zero_Phi_crit hg
  have hpoint : ∀ ρ : ℂ,
      (if NontrivialZero ρ then zeroWeight ρ * Phi g ρ else 0)
        = (if NontrivialZero ρ ∧ (1 / 2 : ℝ) < ρ.re then Phi g ρ else 0)
          + (1 / 2 : ℂ) *
              (if NontrivialZero ρ ∧ ρ.re = (1 / 2 : ℝ) then Phi g ρ else 0) := by
    intro ρ
    by_cases hN : NontrivialZero ρ
    · rcases lt_trichotomy ρ.re (2⁻¹ : ℝ) with hlt | heq | hgt
      · have h1 : ¬ (2⁻¹ : ℝ) < ρ.re := by linarith
        have h2 : ρ.re ≠ (2⁻¹ : ℝ) := by linarith
        simp [zeroWeight, hN, h1, h2]
      · have h1 : ¬ (2⁻¹ : ℝ) < ρ.re := by linarith
        simp [zeroWeight, hN, h1, heq]
      · have h2 : ρ.re ≠ (2⁻¹ : ℝ) := by linarith
        simp [zeroWeight, hN, hgt, h2]
    · simp [hN]
  calc zeroTsumWeighted g
      = ∑' ρ : ℂ,
          ((if NontrivialZero ρ ∧ (1 / 2 : ℝ) < ρ.re then Phi g ρ else 0)
            + (1 / 2 : ℂ) *
                (if NontrivialZero ρ ∧ ρ.re = (1 / 2 : ℝ) then Phi g ρ else 0)) := by
        unfold zeroTsumWeighted
        exact tsum_congr hpoint
    _ = (∑' ρ : ℂ, if NontrivialZero ρ ∧ (1 / 2 : ℝ) < ρ.re then Phi g ρ else 0)
          + (1 / 2 : ℂ) *
              (∑' ρ : ℂ, if NontrivialZero ρ ∧ ρ.re = (1 / 2 : ℝ) then Phi g ρ else 0) := by
        rw [hR.tsum_add (hC.mul_left (1 / 2 : ℂ)), tsum_mul_left]
    _ = zeroTsumRight g + (1 / 2) * zeroTsumCrit g := rfl

/-- The multiplicity-weighted zero series is the right half-plane series plus half the
critical-line series. -/
lemma zeroTsumWeightedMult_eq_reflection (g : ℝ → ℝ) (hg : EvenRealTest g) :
    zeroTsumWeightedMult g =
      (∑' ρ : ℂ, if NontrivialZero ρ ∧ (1 / 2 : ℝ) < ρ.re then zeroMult ρ * Phi g ρ else 0)
        + (1 / 2 : ℂ) *
            (∑' ρ : ℂ, if NontrivialZero ρ ∧ ρ.re = (1 / 2 : ℝ) then
              zeroMult ρ * Phi g ρ else 0) := by
  have hR := summable_zero_Phi_right_mult hg
  have hC := summable_zero_Phi_crit_mult hg
  have hpoint : ∀ ρ : ℂ,
      (if NontrivialZero ρ then zeroMult ρ * zeroWeight ρ * Phi g ρ else 0)
        = (if NontrivialZero ρ ∧ (1 / 2 : ℝ) < ρ.re then zeroMult ρ * Phi g ρ else 0)
          + (1 / 2 : ℂ) *
              (if NontrivialZero ρ ∧ ρ.re = (1 / 2 : ℝ) then zeroMult ρ * Phi g ρ else 0) := by
    intro ρ
    by_cases hN : NontrivialZero ρ
    · rcases lt_trichotomy ρ.re (2⁻¹ : ℝ) with hlt | heq | hgt
      · have h1 : ¬ (2⁻¹ : ℝ) < ρ.re := by linarith
        have h2 : ρ.re ≠ (2⁻¹ : ℝ) := by linarith
        simp [zeroWeight, hN, h1, h2]
      · have h1 : ¬ (2⁻¹ : ℝ) < ρ.re := by linarith
        simp [zeroWeight, hN, h1, heq]
        ring
      · have h2 : ρ.re ≠ (2⁻¹ : ℝ) := by linarith
        simp [zeroWeight, hN, hgt, h2]
    · simp [hN]
  calc zeroTsumWeightedMult g
      = ∑' ρ : ℂ,
          ((if NontrivialZero ρ ∧ (1 / 2 : ℝ) < ρ.re then zeroMult ρ * Phi g ρ else 0)
            + (1 / 2 : ℂ) *
                (if NontrivialZero ρ ∧ ρ.re = (1 / 2 : ℝ) then
                  zeroMult ρ * Phi g ρ else 0)) := by
        unfold zeroTsumWeightedMult
        exact tsum_congr hpoint
    _ = (∑' ρ : ℂ, if NontrivialZero ρ ∧ (1 / 2 : ℝ) < ρ.re then
            zeroMult ρ * Phi g ρ else 0)
          + (1 / 2 : ℂ) *
              (∑' ρ : ℂ, if NontrivialZero ρ ∧ ρ.re = (1 / 2 : ℝ) then
                zeroMult ρ * Phi g ρ else 0) := by
        rw [hR.tsum_add (hC.mul_left (1 / 2 : ℂ)), tsum_mul_left]

/-- **Weighted-`tsum` form of the corrected contour shift**: the target's truncated
weighted zero sum converges absolutely, and the contour shift is equivalent to the value
identity for its `tsum`. -/
theorem contourShiftReal_iff_weightedTsum :
    ContourShiftReal ↔
      ∀ g : ℝ → ℝ, EvenRealTest g → zeroTsumWeighted g = (1 / 2) * explicitTarget g := by
  rw [contourShiftReal_iff_zeroTsum_eq]
  constructor
  · intro h g hg
    have h1 := h g hg
    rw [zeroTsum_eq_reflection g hg] at h1
    rw [zeroTsumWeighted_eq_reflection g hg]
    calc zeroTsumRight g + (1 / 2) * zeroTsumCrit g
        = (1 / 2) * (2 * zeroTsumRight g + zeroTsumCrit g) := by ring
      _ = (1 / 2) * explicitTarget g := by rw [h1]
  · intro h g hg
    have h1 := h g hg
    rw [zeroTsumWeighted_eq_reflection g hg] at h1
    rw [zeroTsum_eq_reflection g hg]
    calc 2 * zeroTsumRight g + zeroTsumCrit g
        = 2 * (zeroTsumRight g + (1 / 2) * zeroTsumCrit g) := by ring
      _ = 2 * ((1 / 2) * explicitTarget g) := by rw [h1]
      _ = explicitTarget g := by ring

theorem contourShiftMult_iff_weightedTsumMult :
    ContourShiftMult ↔
      ∀ g : ℝ → ℝ, EvenRealTest g → zeroTsumWeightedMult g = (1 / 2) * explicitTarget g := by
  rw [contourShiftMult_iff_zeroTsumMult_eq]
  constructor
  · intro h g hg
    have h1 := h g hg
    rw [zeroTsumMult_eq_reflection g hg] at h1
    rw [zeroTsumWeightedMult_eq_reflection g hg]
    -- h1 : 2 * right_m + crit_m = explicitTarget
    calc (∑' ρ : ℂ, if NontrivialZero ρ ∧ (1 / 2 : ℝ) < ρ.re then
            zeroMult ρ * Phi g ρ else 0)
          + (1 / 2 : ℂ) *
              (∑' ρ : ℂ, if NontrivialZero ρ ∧ ρ.re = (1 / 2 : ℝ) then
                zeroMult ρ * Phi g ρ else 0)
        = (1 / 2 : ℂ) * (2 * (∑' ρ : ℂ, if NontrivialZero ρ ∧ (1 / 2 : ℝ) < ρ.re then
              zeroMult ρ * Phi g ρ else 0)
            + (∑' ρ : ℂ, if NontrivialZero ρ ∧ ρ.re = (1 / 2 : ℝ) then
              zeroMult ρ * Phi g ρ else 0)) := by ring
      _ = (1 / 2) * explicitTarget g := by rw [h1]
  · intro h g hg
    have h1 := h g hg
    rw [zeroTsumWeightedMult_eq_reflection g hg] at h1
    rw [zeroTsumMult_eq_reflection g hg]
    calc 2 * (∑' ρ : ℂ, if NontrivialZero ρ ∧ (1 / 2 : ℝ) < ρ.re then
              zeroMult ρ * Phi g ρ else 0)
          + (∑' ρ : ℂ, if NontrivialZero ρ ∧ ρ.re = (1 / 2 : ℝ) then
              zeroMult ρ * Phi g ρ else 0)
        = 2 * ((∑' ρ : ℂ, if NontrivialZero ρ ∧ (1 / 2 : ℝ) < ρ.re then
              zeroMult ρ * Phi g ρ else 0)
            + (1 / 2 : ℂ) *
                (∑' ρ : ℂ, if NontrivialZero ρ ∧ ρ.re = (1 / 2 : ℝ) then
                  zeroMult ρ * Phi g ρ else 0)) := by ring
      _ = 2 * ((1 / 2) * explicitTarget g) := by rw [h1]
      _ = explicitTarget g := by ring

/-- The multiplicity-weighted right half-plane zero series. -/
noncomputable def zeroTsumMultRight (g : ℝ → ℝ) : ℂ :=
  ∑' ρ : ℂ, if NontrivialZero ρ ∧ (1 / 2 : ℝ) < ρ.re then zeroMult ρ * Phi g ρ else 0

/-- The multiplicity-weighted critical-line zero series. -/
noncomputable def zeroTsumMultCrit (g : ℝ → ℝ) : ℂ :=
  ∑' ρ : ℂ, if NontrivialZero ρ ∧ ρ.re = (1 / 2 : ℝ) then zeroMult ρ * Phi g ρ else 0

/-- **Half-plane form of the multiplicity-corrected contour shift**. -/
theorem contourShiftMult_iff_halfPlaneMult :
    ContourShiftMult ↔
      ∀ g : ℝ → ℝ, EvenRealTest g →
        zeroTsumMultRight g + (1 / 2) * zeroTsumMultCrit g =
          (1 / 2) * explicitTarget g := by
  rw [contourShiftMult_iff_zeroTsumMult_eq]
  constructor
  · intro h g hg
    have h1 := h g hg
    rw [zeroTsumMult_eq_reflection g hg] at h1
    have h2 : zeroTsumMultRight g + (1 / 2) * zeroTsumMultCrit g =
        (1 / 2) * (2 * (∑' ρ : ℂ, if NontrivialZero ρ ∧ (1 / 2 : ℝ) < ρ.re then
              zeroMult ρ * Phi g ρ else 0)
          + (∑' ρ : ℂ, if NontrivialZero ρ ∧ ρ.re = (1 / 2 : ℝ) then
              zeroMult ρ * Phi g ρ else 0)) := by
      unfold zeroTsumMultRight zeroTsumMultCrit
      ring
    rw [h2, h1]
  · intro h g hg
    have h1 := h g hg
    rw [zeroTsumMult_eq_reflection g hg]
    have h2 : 2 * (∑' ρ : ℂ, if NontrivialZero ρ ∧ (1 / 2 : ℝ) < ρ.re then
              zeroMult ρ * Phi g ρ else 0)
          + (∑' ρ : ℂ, if NontrivialZero ρ ∧ ρ.re = (1 / 2 : ℝ) then
              zeroMult ρ * Phi g ρ else 0)
        = 2 * (zeroTsumMultRight g + (1 / 2) * zeroTsumMultCrit g) := by
      unfold zeroTsumMultRight zeroTsumMultCrit
      ring
    rw [h2, h1]
    ring

/-- The absolute zero-series value identity is exactly the explicit formula (3.1). -/
theorem zeroSumValueIdentity_iff_explicitFormula31 :
    ZeroSumValueIdentity ↔ ExplicitFormula31 := by
  constructor
  · intro h g hg
    have hlimZ := tendsto_sum_zeroSet_Phi hg
    have hlimZ' : Tendsto (fun T : ℝ => ∑ ρ ∈ zeroSet T, Phi g ρ) atTop (𝓝 (zeroTsum g)) :=
      hlimZ
    have hval : zeroTsum g = explicitTarget g := h g hg
    rw [hval] at hlimZ'
    have h0 := (tendsto_const_nhds (x := (2 : ℂ) * Phi g 1)).sub hlimZ'
    have heq : 2 * Phi g 1 - explicitTarget g =
        ((primeSumGen g - archIntegral g : ℝ) : ℂ) := by
      unfold explicitTarget
      ring
    rw [heq] at h0
    refine h0.congr ?_
    intro T
    unfold zeroSide31
    rw [Phi_one_eq_Phi_zero g hg.even]
    ring
  · intro hEF g hg
    have h1 := hEF g hg
    have h2 := tendsto_sum_zeroSet_Phi hg
    have h3 : Tendsto (fun T : ℝ => ∑ ρ ∈ zeroSet T, Phi g ρ) atTop
        (𝓝 (explicitTarget g)) := by
      have hsub := (tendsto_const_nhds (x := (2 : ℂ) * Phi g 1)).sub h1
      have heq : 2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ) =
          explicitTarget g := by
        unfold explicitTarget
        ring
      rw [heq] at hsub
      refine hsub.congr ?_
      intro T
      unfold zeroSide31
      rw [Phi_one_eq_Phi_zero g hg.even]
      ring
    exact tendsto_nhds_unique h2 h3

/-- The multiplicity-corrected absolute value identity is exactly (3.1) with multiplicities. -/
theorem zeroSumValueIdentityMult_iff_explicitFormula31Mult :
    ZeroSumValueIdentityMult ↔ ExplicitFormula31Mult := by
  constructor
  · intro h g hg
    have hlimZ := tendsto_sum_zeroSet_Phi_mult hg
    have hlimZ' : Tendsto (fun T : ℝ => ∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ) atTop
        (𝓝 (zeroTsumMult g)) := hlimZ
    have hval : zeroTsumMult g = explicitTarget g := h g hg
    rw [hval] at hlimZ'
    have h0 := (tendsto_const_nhds (x := (2 : ℂ) * Phi g 1)).sub hlimZ'
    have heq : 2 * Phi g 1 - explicitTarget g =
        ((primeSumGen g - archIntegral g : ℝ) : ℂ) := by
      unfold explicitTarget
      ring
    rw [heq] at h0
    refine h0.congr ?_
    intro T
    unfold zeroSide31Mult
    rw [Phi_one_eq_Phi_zero g hg.even]
    ring
  · intro hEF g hg
    have h1 := hEF g hg
    have h2 := tendsto_sum_zeroSet_Phi_mult hg
    have h3 : Tendsto (fun T : ℝ => ∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ) atTop
        (𝓝 (explicitTarget g)) := by
      have hsub := (tendsto_const_nhds (x := (2 : ℂ) * Phi g 1)).sub h1
      have heq : 2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ) =
          explicitTarget g := by
        unfold explicitTarget
        ring
      rw [heq] at hsub
      refine hsub.congr ?_
      intro T
      unfold zeroSide31Mult
      rw [Phi_one_eq_Phi_zero g hg.even]
      ring
    exact tendsto_nhds_unique h2 h3

end WeilCritLineRe
