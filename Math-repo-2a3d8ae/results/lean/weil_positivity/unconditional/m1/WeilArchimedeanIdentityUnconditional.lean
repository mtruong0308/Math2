import Mathlib


open Real Filter MeasureTheory Complex
open scoped Topology Convolution ContDiff

open Classical

namespace WeilEF

/-! ## Test functions and transforms -/

structure EvenRealTest (f : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ f
  compact_support : HasCompactSupport f
  even : Function.Even f

namespace EvenRealTest

lemma continuous {f : ℝ → ℝ} (hf : EvenRealTest f) : Continuous f :=
  hf.contDiff.continuous

lemma integrable {f : ℝ → ℝ} (hf : EvenRealTest f) : Integrable f :=
  hf.continuous.integrable_of_hasCompactSupport hf.compact_support

/-- A compactly supported function vanishes outside a closed interval `[-R, R]`. -/
lemma exists_support_radius {f : ℝ → ℝ} (hf : EvenRealTest f) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ u : ℝ, R < |u| → f u = 0 := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
    hf.compact_support.isCompact.isBounded
  refine ⟨max R 0, le_max_right _ _, fun u hu => ?_⟩
  by_contra h
  have hu' : u ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport f h)
  rw [Metric.mem_closedBall, dist_zero_right] at hu'
  have : |u| ≤ R := by simpa [Real.norm_eq_abs] using hu'
  linarith [le_max_left R 0]

end EvenRealTest

/-- The Fourier transform `f̂(z) = ∫_ℝ f(u) e^{i z u} du`, entire in `z`. -/
noncomputable def fhat (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ u : ℝ, (f u : ℂ) * Complex.exp (Complex.I * z * u)

/-- The Mellin transform `Φ(s) = ∫_ℝ f(u) e^{(s-1/2)u} du = f̂((s-1/2)/i)` of the
note (kk-weil-explicit-formula.md §1). -/
noncomputable def Phi (f : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ u : ℝ, (f u : ℂ) * Complex.exp ((s - 1 / 2) * u)

lemma integrable_Phi_integrand {f : ℝ → ℝ} (hf : EvenRealTest f) (s : ℂ) :
    Integrable (fun u : ℝ => (f u : ℂ) * Complex.exp ((s - 1 / 2) * u)) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact (Complex.continuous_ofReal.comp hf.continuous).mul (by fun_prop)
  · have h1 : HasCompactSupport (fun u : ℝ => (f u : ℂ)) :=
      HasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) hf.compact_support (by simp)
    exact h1.mul_right (f' := fun u : ℝ => Complex.exp ((s - 1 / 2) * u))

/-- The normalisation relation of the note: `Φ(s) = f̂((s-1/2)/i)`. -/
theorem Phi_eq_fhat (f : ℝ → ℝ) (s : ℂ) :
    Phi f s = fhat f ((s - 1 / 2) / Complex.I) := by
  simp only [Phi, fhat]
  congr 1 with u
  congr 1
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]

/-- Conjugation symmetry of `Φ`: for real-valued `f`, `conj (Φ f s) = Φ f (conj s)`. -/
theorem Phi_conj (f : ℝ → ℝ) (s : ℂ) :
    starRingEnd ℂ (Phi f s) = Phi f (starRingEnd ℂ s) := by
  simp only [Phi]
  rw [← integral_conj]
  congr 1 with u
  simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
  congr 1
  rw [map_sub]
  simp [Complex.conj_ofNat]

/-- Evenness of `f` gives the functional-equation symmetry `Φ(1 - s) = Φ(s)`. -/
theorem Phi_one_sub (f : ℝ → ℝ) (hf : Function.Even f) (s : ℂ) :
    Phi f (1 - s) = Phi f s := by
  simp only [Phi]
  have h : (fun u : ℝ => (f u : ℂ) * Complex.exp ((1 - s - 1 / 2) * u))
      = fun u : ℝ => (f (-u) : ℂ) * Complex.exp ((s - 1 / 2) * (-u)) := by
    ext u
    rw [hf u]
    congr 2
    ring
  rw [h]
  simpa using (integral_neg_eq_self (fun u : ℝ => (f u : ℂ) * Complex.exp ((s - 1 / 2) * u)) volume)

/-- The two pole terms of the explicit formula coincide for even `f`: `Φ(1) = Φ(0)`. -/
theorem Phi_one_eq_Phi_zero (f : ℝ → ℝ) (hf : Function.Even f) :
    Phi f 1 = Phi f 0 := by
  have h := Phi_one_sub f hf 0
  simpa using h

/-- On the critical line `s = 1/2 + iγ`, `Φ` is the real cosine transform
`F(γ) = ∫ f(u) cos(γu) du`. -/
theorem Phi_critical_line {f : ℝ → ℝ} (hf : EvenRealTest f) (γ : ℝ) :
    Phi f (1 / 2 + Complex.I * γ) =
      Complex.ofReal (∫ u : ℝ, f u * Real.cos (γ * u)) := by
  have hconj : starRingEnd ℂ (Phi f (1 / 2 + Complex.I * γ))
      = Phi f (1 / 2 + Complex.I * γ) := by
    rw [Phi_conj]
    have hc : starRingEnd ℂ (1 / 2 + Complex.I * γ) = 1 - (1 / 2 + Complex.I * γ) := by
      simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_I,
        Complex.conj_ofReal]
      ring
    rw [hc]
    exact Phi_one_sub f hf.even _
  have him : (Phi f (1 / 2 + Complex.I * γ)).im = 0 := Complex.conj_eq_iff_im.mp hconj
  have hint : Integrable (fun u : ℝ =>
      (f u : ℂ) * Complex.exp ((1 / 2 + Complex.I * γ - 1 / 2) * u)) := by
    simpa using integrable_Phi_integrand hf (1 / 2 + Complex.I * γ)
  have hre : (Phi f (1 / 2 + Complex.I * γ)).re
      = ∫ u : ℝ, f u * Real.cos (γ * u) := by
    simp only [Phi]
    change Complex.reCLM (∫ u : ℝ,
      (f u : ℂ) * Complex.exp ((1 / 2 + Complex.I * γ - 1 / 2) * u)) = _
    rw [← Complex.reCLM.integral_comp_comm hint]
    congr 1 with u
    have hexp : (1 / 2 + Complex.I * γ - 1 / 2) * u =
        Complex.ofReal (γ * u) * Complex.I := by
      rw [Complex.ofReal_mul]
      ring
    rw [hexp, Complex.exp_ofReal_mul_I]
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul,
      mul_one, sub_self]
  apply Complex.ext
  · rw [Complex.ofReal_re, hre]
  · rw [Complex.ofReal_im, him]

/-- `Φ` is even around `1/2` on the critical line: `Φ(1/2 - iγ) = Φ(1/2 + iγ)`. -/
theorem Phi_critical_line_neg {f : ℝ → ℝ} (hf : EvenRealTest f) (γ : ℝ) :
    Phi f (1 / 2 + Complex.I * (-γ)) = Phi f (1 / 2 + Complex.I * γ) := by
  have h := Phi_one_sub f hf.even (1 / 2 + Complex.I * γ)
  have hc : (1 : ℂ) - (1 / 2 + Complex.I * γ) = 1 / 2 + Complex.I * (-γ) := by ring
  rw [hc] at h
  exact h

/-- For even real `f`, `Φ f 1` is real. -/
theorem Phi_one_im (f : ℝ → ℝ) : (Phi f 1).im = 0 := by
  have h : starRingEnd ℂ (Phi f 1) = Phi f 1 := by
    rw [Phi_conj]
    simp
  exact Complex.conj_eq_iff_im.mp h

/-- For even real `f`, `Φ f 0` is real. -/
theorem Phi_zero_im (f : ℝ → ℝ) : (Phi f 0).im = 0 := by
  have h : starRingEnd ℂ (Phi f 0) = Phi f 0 := by
    rw [Phi_conj]
    simp
  exact Complex.conj_eq_iff_im.mp h

/-! ## Entireness of `Φ` -/

lemma hasDerivAt_Phi {f : ℝ → ℝ} (hf : EvenRealTest f) (s : ℂ) :
    HasDerivAt (fun w : ℂ => Phi f w)
      (∫ u : ℝ, (f u : ℂ) * (u * Complex.exp ((s - 1 / 2) * u))) s := by
  obtain ⟨R, hR0, hR⟩ := hf.exists_support_radius
  set B : ℝ := R * Real.exp ((‖s‖ + 3 / 2) * R) with hBdef
  set F : ℂ → ℝ → ℂ := fun w u => (f u : ℂ) * Complex.exp ((w - 1 / 2) * u) with hF
  set F' : ℂ → ℝ → ℂ := fun w u => (f u : ℂ) * (u * Complex.exp ((w - 1 / 2) * u)) with hF'
  have hmeas : ∀ w : ℂ, AEStronglyMeasurable (F w) volume := fun w =>
    ((Complex.continuous_ofReal.comp hf.continuous).mul (by fun_prop)).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (F' s) volume := by
    have h1 : Continuous (fun u : ℝ => (f u : ℂ)) := Complex.continuous_ofReal.comp hf.continuous
    have h2 : Continuous (fun u : ℝ => Complex.exp ((s - 1 / 2) * (u : ℂ))) := by fun_prop
    exact (h1.mul (continuous_ofReal.mul h2)).aestronglyMeasurable
  have hbound : ∀ᵐ u : ℝ ∂volume, ∀ w ∈ Metric.ball s 1, ‖F' w u‖ ≤ B * ‖f u‖ := by
    filter_upwards with u
    intro w hw
    by_cases hu : f u = 0
    · simp [F', hu]
    · have huR : |u| ≤ R := not_lt.mp (fun h => hu (hR u h))
      have hw1 : ‖w‖ ≤ ‖s‖ + 1 := by
        have hws : ‖w - s‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        calc ‖w‖ = ‖(w - s) + s‖ := by ring_nf
          _ ≤ ‖w - s‖ + ‖s‖ := norm_add_le _ _
          _ ≤ 1 + ‖s‖ := by linarith
          _ = ‖s‖ + 1 := by ring
      have hre_upper : ((w - 1 / 2) * (u : ℂ)).re ≤ (‖s‖ + 3 / 2) * R := by
        rw [Complex.mul_re]
        simp only [Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero]
        calc (w - 1 / 2).re * u ≤ |(w - 1 / 2).re * u| := le_abs_self _
          _ = |(w - 1 / 2).re| * |u| := abs_mul _ _
          _ ≤ ‖w - 1 / 2‖ * R := by
              exact mul_le_mul (Complex.abs_re_le_norm _) huR (abs_nonneg _) (norm_nonneg _)
          _ ≤ (‖s‖ + 3 / 2) * R := by
              have h2 : ‖w - (1 / 2 : ℂ)‖ ≤ ‖w‖ + ‖(1 / 2 : ℂ)‖ := norm_sub_le _ _
              have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
              have : ‖w - 1 / 2‖ ≤ ‖s‖ + 3 / 2 := by linarith
              exact mul_le_mul_of_nonneg_right this hR0
      have hexp : ‖Complex.exp ((w - 1 / 2) * u)‖ ≤ Real.exp ((‖s‖ + 3 / 2) * R) := by
        rw [Complex.norm_exp]
        exact Real.exp_le_exp.mpr hre_upper
      calc ‖F' w u‖ = ‖(f u : ℂ)‖ * (‖(u : ℂ)‖ * ‖Complex.exp ((w - 1 / 2) * u)‖) := by
              simp only [F', norm_mul]
        _ = ‖f u‖ * (|u| * ‖Complex.exp ((w - 1 / 2) * u)‖) := by
              simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖f u‖ * (R * Real.exp ((‖s‖ + 3 / 2) * R)) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul huR hexp (norm_nonneg _) hR0) (norm_nonneg _)
        _ = B * ‖f u‖ := by rw [hBdef]; ring
  have hint_bound : Integrable (fun u : ℝ => B * ‖f u‖) volume :=
    hf.integrable.norm.const_mul B
  have hdiff : ∀ᵐ u : ℝ ∂volume, ∀ w ∈ Metric.ball s 1,
      HasDerivAt (fun z : ℂ => F z u) (F' w u) w := by
    filter_upwards with u
    intro w _
    have h1 : HasDerivAt (fun z : ℂ => (z - 1 / 2) * (u : ℂ)) (u : ℂ) w := by
      have h := ((hasDerivAt_id w).sub_const (1 / 2)).mul_const (u : ℂ)
      simpa using h
    have h2 : HasDerivAt (fun z : ℂ => Complex.exp ((z - 1 / 2) * u))
        (Complex.exp ((w - 1 / 2) * u) * u) w := h1.cexp
    have h3 : HasDerivAt (fun z : ℂ => (f u : ℂ) * Complex.exp ((z - 1 / 2) * u))
        ((f u : ℂ) * (Complex.exp ((w - 1 / 2) * u) * u)) w := h2.const_mul _
    convert h3 using 1
    simp [F', mul_comm, mul_left_comm]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (𝕜 := ℂ) (E := ℂ)
    (F := F) (F' := F') (s := Metric.ball s 1) (x₀ := s) (bound := fun u => B * ‖f u‖)
    (Metric.ball_mem_nhds s zero_lt_one)
    (Eventually.of_forall hmeas) (by simpa [F] using integrable_Phi_integrand hf s)
    hmeas' hbound hint_bound hdiff
  simpa [F, F', Phi] using key.2

/-- `Φ` is an entire function of `s`. -/
theorem Phi_differentiable {f : ℝ → ℝ} (hf : EvenRealTest f) :
    Differentiable ℂ (fun s : ℂ => Phi f s) :=
  fun s => (hasDerivAt_Phi hf s).differentiableAt

/-! ## Convolution and `Φ(f * f) = Φ(f)^2` -/

/-- The convolution `(f * f)(u) = ∫_ℝ f(x) f(u - x) dx` of the note (4.1) (for even real
`f`, `g = f * f = f * f̃`). -/
noncomputable def convSelf (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ x : ℝ, f x * f (u - x)

lemma convSelf_even {f : ℝ → ℝ} (hf : EvenRealTest f) : Function.Even (convSelf f) := by
  intro u
  simp only [convSelf]
  have h : (fun x : ℝ => f x * f (-u - x)) = fun x : ℝ => f (-x) * f (u - (-x)) := by
    ext x
    rw [hf.even x, (hf.even (-u - x)).symm]
    ring_nf
  rw [h]
  exact integral_neg_eq_self (fun x : ℝ => f x * f (u - x)) volume

lemma integrable_conv_integrand {f : ℝ → ℝ} (hf : EvenRealTest f) (s : ℂ) :
    Integrable (fun p : ℝ × ℝ => (f p.1 : ℂ) * (f (p.2 - p.1) : ℂ) *
      Complex.exp ((s - 1 / 2) * p.2)) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · have hcont : Continuous (fun p : ℝ × ℝ =>
        ((f p.1 : ℂ) * (f (p.2 - p.1) : ℂ)) *
          Complex.exp ((s - 1 / 2) * p.2)) := by
      have h1 : Continuous (fun p : ℝ × ℝ => (f p.1 : ℂ)) :=
        Complex.continuous_ofReal.comp (hf.continuous.comp continuous_fst)
      have h2 : Continuous (fun p : ℝ × ℝ => (f (p.2 - p.1) : ℂ)) :=
        Complex.continuous_ofReal.comp (hf.continuous.comp (continuous_snd.sub continuous_fst))
      exact (h1.mul h2).mul (by fun_prop)
    simpa [mul_assoc] using hcont
  · -- compact support in the product
    obtain ⟨R, hR0, hR⟩ := hf.exists_support_radius
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℝ × ℝ) (max 1 (2 * R))) ?_
    intro p hp
    have hp1 : (f p.1 : ℂ) ≠ 0 := by
      intro h; exact hp (by simp [h])
    have hp2 : (f (p.2 - p.1) : ℂ) ≠ 0 := by
      intro h; exact hp (by simp [h])
    have h1 : |p.1| ≤ R := not_lt.mp (fun h => hp1 (by simp [hR p.1 h]))
    have h2 : |p.2 - p.1| ≤ R := not_lt.mp (fun h => hp2 (by simp [hR (p.2 - p.1) h]))
    have h3 : |p.2| ≤ 2 * R := by
      calc |p.2| = |(p.2 - p.1) + p.1| := by ring_nf
        _ ≤ |p.2 - p.1| + |p.1| := abs_add_le _ _
        _ ≤ 2 * R := by linarith
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    simp only [Real.norm_eq_abs]
    have hmax : 2 * R ≤ max 1 (2 * R) := le_max_right _ _
    have hRle : R ≤ max 1 (2 * R) := by linarith
    exact max_le (h1.trans hRle) (h3.trans hmax)

lemma integrable_convSelf_factor {f : ℝ → ℝ} (hf : EvenRealTest f) (u : ℝ) :
    Integrable (fun x : ℝ => f x * f (u - x)) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact hf.continuous.mul (hf.continuous.comp (continuous_const.sub continuous_id))
  · obtain ⟨R, hR0, hR⟩ := hf.exists_support_radius
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℝ) R) ?_
    intro x hx
    have hx1 : f x ≠ 0 := by
      intro h; exact hx (by simp [h])
    have : |x| ≤ R := not_lt.mp (fun h => hx1 (hR x h))
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact this

/-- For an even real test function `f`, `Φ(f * f)(s) = Φ(f)(s)^2` (the `g = f * f`,
`ĝ(z) = F(z)^2` identity of the note (4.1)). -/
theorem Phi_convSelf {f : ℝ → ℝ} (hf : EvenRealTest f) (s : ℂ) :
    Phi (convSelf f) s = (Phi f s) ^ 2 := by
  set a : ℂ := s - 1 / 2 with ha
  have hint : Integrable (fun p : ℝ × ℝ =>
      (f p.1 : ℂ) * (f (p.2 - p.1) : ℂ) * Complex.exp (a * p.2)) volume := by
    simpa [a] using integrable_conv_integrand hf s
  -- Step 1: unfold `convSelf` inside `Phi`
  have step1 : Phi (convSelf f) s =
      ∫ u : ℝ, ∫ x : ℝ, (f x : ℂ) * (f (u - x) : ℂ) * Complex.exp (a * u) := by
    simp only [Phi, convSelf]
    congr 1 with u
    have hcomp := Complex.ofRealCLM.integral_comp_comm (integrable_convSelf_factor hf u)
    -- hcomp : ∫ x, ↑(f x * f (u - x)) = ↑(∫ x, f x * f (u - x))
    rw [← Complex.ofRealCLM_apply (∫ x : ℝ, f x * f (u - x)), ← hcomp]
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul]
    rw [integral_mul_const]
  -- Step 2: Fubini
  have step2 : (∫ u : ℝ, ∫ x : ℝ, (f x : ℂ) * (f (u - x) : ℂ) * Complex.exp (a * u)) =
      ∫ x : ℝ, ∫ u : ℝ, (f x : ℂ) * (f (u - x) : ℂ) * Complex.exp (a * u) := by
    have hint' : Integrable (Function.uncurry (fun x u : ℝ =>
        (f x : ℂ) * (f (u - x) : ℂ) * Complex.exp (a * u))) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hint
    exact (integral_integral_swap (μ := volume) (ν := volume)
      (f := fun x u : ℝ => (f x : ℂ) * (f (u - x) : ℂ) * Complex.exp (a * u)) hint').symm
  -- Step 3: inner integral by translation invariance
  have step3 : ∀ x : ℝ,
      ∫ u : ℝ, (f x : ℂ) * (f (u - x) : ℂ) * Complex.exp (a * u)
        = (f x : ℂ) * Complex.exp (a * x) * Phi f s := by
    intro x
    have h_exp : ∀ u : ℝ, Complex.exp (a * u) =
        Complex.exp (a * x) * Complex.exp (a * (u - x)) := by
      intro u
      rw [← Complex.exp_add]
      congr 1
      ring
    have h1 : (fun u : ℝ => (f x : ℂ) * (f (u - x) : ℂ) * Complex.exp (a * u))
        = fun u : ℝ => ((f x : ℂ) * Complex.exp (a * x)) *
            ((f (u - x) : ℂ) * Complex.exp (a * (u - x))) := by
      ext u
      rw [h_exp u]
      ring
    rw [h1, integral_const_mul]
    congr 1
    have htrans := integral_add_left_eq_self (μ := volume)
      (fun v : ℝ => (f v : ℂ) * Complex.exp (a * v)) (-x)
    simpa [Phi, a, add_comm, sub_eq_add_neg] using htrans
  calc Phi (convSelf f) s
      = ∫ u : ℝ, ∫ x : ℝ, (f x : ℂ) * (f (u - x) : ℂ) * Complex.exp (a * u) := step1
    _ = ∫ x : ℝ, ∫ u : ℝ, (f x : ℂ) * (f (u - x) : ℂ) * Complex.exp (a * u) := step2
    _ = ∫ x : ℝ, (f x : ℂ) * Complex.exp (a * x) * Phi f s := by
          congr 1 with x
          exact step3 x
    _ = (∫ x : ℝ, (f x : ℂ) * Complex.exp (a * x)) * Phi f s := by
          rw [integral_mul_const]
    _ = (Phi f s) ^ 2 := by
          have : (∫ x : ℝ, (f x : ℂ) * Complex.exp (a * x)) = Phi f s := by
            simp [Phi, a]
          rw [this, sq]

/-! ## Nontrivial zeros, zero symmetry, and the truncated Weil sum -/

/-- The nontrivial zeros of `ζ`: zeros other than `s = 1` and the trivial zeros
`-2, -4, -6, …`.  (Mathlib's `riemannZetaZeros` includes the trivial zeros.) -/
def NontrivialZero (ρ : ℂ) : Prop :=
  ρ ∈ riemannZetaZeros ∧ ρ ≠ 1 ∧ ¬ ∃ n : ℕ, ρ = -2 * (n + 1)

lemma NontrivialZero.zeta_eq_zero {ρ : ℂ} (h : NontrivialZero ρ) : riemannZeta ρ = 0 :=
  mem_riemannZetaZeros.mp h.1

lemma NontrivialZero.ne_one {ρ : ℂ} (h : NontrivialZero ρ) : ρ ≠ 1 := h.2.1

lemma NontrivialZero.not_trivial {ρ : ℂ} (h : NontrivialZero ρ) :
    ¬ ∃ n : ℕ, ρ = -2 * (n + 1) := h.2.2

/-- Conjugation symmetry of the nontrivial zeros (from `ζ(conj s) = conj ζ(s)`). -/
lemma NontrivialZero.conj {ρ : ℂ} (h : NontrivialZero ρ) :
    NontrivialZero (starRingEnd ℂ ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_riemannZetaZeros, riemannZeta_conj, h.zeta_eq_zero, map_zero]
  · intro hc
    apply h.2.1
    have := congrArg (starRingEnd ℂ) hc
    simpa using this
  · rintro ⟨n, hn⟩
    apply h.2.2
    refine ⟨n, ?_⟩
    have hreal : starRingEnd ℂ ρ = ((-2 * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
      rw [hn]; push_cast; ring
    calc ρ = starRingEnd ℂ (starRingEnd ℂ ρ) := by simp
      _ = starRingEnd ℂ ((-2 * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by rw [hreal]
      _ = ((-2 * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := Complex.conj_ofReal _
      _ = -2 * ((n : ℂ) + 1) := by push_cast; ring

/-- `ζ(-k) ≠ 0` for odd `k`: the zeros of `ζ` at non-positive integers are exactly the
trivial zeros `-2, -4, …`.  Proved from the functional equation `riemannZeta_one_sub`
(the factors `(2π)^{-s}`, `Γ(s)`, `cos(πs/2)` and `ζ(s)` are all nonzero at `s = k+1`). -/
lemma riemannZeta_neg_odd_ne_zero {k : ℕ} (hk : Odd k) : riemannZeta (-(k : ℂ)) ≠ 0 := by
  obtain ⟨m, hm⟩ := hk
  have hk_eq : k = 2 * m + 1 := by omega
  subst hk_eq
  set s : ℂ := ((2 * m + 1 : ℕ) : ℂ) + 1 with hsdef
  have hs_neg : ∀ n : ℕ, s ≠ -(n : ℂ) := by
    intro n hn
    have hre := congrArg Complex.re hn
    have hs_re : s.re = (2 * m + 2 : ℝ) := by simp [s]; ring
    rw [hs_re] at hre
    simp at hre
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hs_one : s ≠ 1 := by
    intro hn
    have hre := congrArg Complex.re hn
    have hs_re : s.re = (2 * m + 2 : ℝ) := by simp [s]; ring
    rw [hs_re] at hre
    simp at hre
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hfe := riemannZeta_one_sub (s := s) hs_neg hs_one
  have harg : (1 : ℂ) - s = -((2 * m + 1 : ℕ) : ℂ) := by
    simp [s]
  rw [harg] at hfe
  rw [hfe]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
  · norm_num
  · rw [Complex.cpow_ne_zero_iff]
    left
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  · exact Complex.Gamma_ne_zero hs_neg
  · -- cos(π s / 2) ≠ 0
    have hs_eq : s = ((2 * (m + 1) : ℕ) : ℂ) := by
      simp [s]; ring
    rw [hs_eq]
    have harg2 : (↑Real.pi * ((2 * (m + 1) : ℕ) : ℂ) / 2) =
        Complex.ofReal (Real.pi * ((m + 1 : ℕ) : ℝ)) := by
      push_cast; ring
    rw [harg2, ← Complex.ofReal_cos]
    simp only [Complex.ofReal_ne_zero]
    have harg3 : Real.pi * ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * Real.pi := by ring
    rw [harg3, Real.cos_nat_mul_pi]
    exact pow_ne_zero _ (by norm_num)
  · exact riemannZeta_ne_zero_of_one_lt_re (by simp [s]; positivity)

/-- A nontrivial zero is not a non-positive integer. -/
lemma NontrivialZero.ne_neg_nat {ρ : ℂ} (h : NontrivialZero ρ) : ∀ n : ℕ, ρ ≠ -(n : ℂ) := by
  intro n hn
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | hnodd
  · rcases m with _ | m
    · have hρ0 : ρ = 0 := by
        have : n = 0 := by omega
        rw [this] at hn
        simpa using hn
      rw [hρ0] at h
      have := h.zeta_eq_zero
      simp [riemannZeta_zero] at this
    · apply h.2.2
      refine ⟨m, ?_⟩
      rw [hn]
      have hmn : n = 2 * (m + 1) := by omega
      rw [hmn]
      push_cast
      ring
  · have hz := riemannZeta_neg_odd_ne_zero hnodd
    apply hz
    rw [← hn]
    exact h.zeta_eq_zero

/-- Functional-equation symmetry of the nontrivial zeros: `ρ ↦ 1 - ρ`. -/
lemma NontrivialZero.one_sub {ρ : ℂ} (h : NontrivialZero ρ) : NontrivialZero (1 - ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_riemannZetaZeros]
    have hfe := riemannZeta_one_sub (s := ρ) h.ne_neg_nat h.2.1
    rw [h.zeta_eq_zero, mul_zero] at hfe
    exact hfe
  · intro hc
    apply h.ne_neg_nat 0
    have h2 : -ρ = 0 := by
      have := congrArg (fun z : ℂ => z - 1) hc
      simpa using this
    simpa using neg_eq_zero.mp h2
  · rintro ⟨n, hn⟩
    have hre : ρ = ((2 * n + 3 : ℕ) : ℂ) := by
      have := hn
      push_cast at this ⊢
      linear_combination -this
    have hlt : 1 < ρ.re := by
      rw [hre]
      simp
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    exact riemannZeta_ne_zero_of_one_lt_re hlt h.zeta_eq_zero

/-- The zeros of `ζ` in the closed disc of radius `T`; finite because the disc is compact
and the zero set is discrete (`IsCompact.inter_riemannZetaZeros_finite`). -/
noncomputable def zerosInBall (T : ℝ) : Finset ℂ :=
  ((isCompact_closedBall (0 : ℂ) T).inter_riemannZetaZeros_finite).toFinset

lemma mem_zerosInBall {T : ℝ} {ρ : ℂ} :
    ρ ∈ zerosInBall T ↔ ρ ∈ Metric.closedBall (0 : ℂ) T ∧ riemannZeta ρ = 0 := by
  simp only [zerosInBall, Set.Finite.mem_toFinset, Set.mem_inter_iff, mem_riemannZetaZeros]

/-- The nontrivial zeros in the closed ball of radius `T`. -/
noncomputable def zeroSet (T : ℝ) : Finset ℂ :=
  (zerosInBall T).filter (fun ρ => NontrivialZero ρ)

lemma mem_zeroSet {T : ℝ} {ρ : ℂ} :
    ρ ∈ zeroSet T ↔ ρ ∈ Metric.closedBall (0 : ℂ) T ∧ NontrivialZero ρ := by
  simp only [zeroSet, Finset.mem_filter, mem_zerosInBall]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.zeta_eq_zero⟩, h3⟩

/-- Conjugation invariance of the zeros in a closed ball. -/
lemma zerosInBall_conj {T : ℝ} {ρ : ℂ} (h : ρ ∈ zerosInBall T) :
    starRingEnd ℂ ρ ∈ zerosInBall T := by
  rw [mem_zerosInBall] at h ⊢
  refine ⟨?_, ?_⟩
  · simpa [Metric.mem_closedBall, Complex.norm_conj] using h.1
  · rw [riemannZeta_conj, h.2, map_zero]

/-- The symmetric truncation of the Weil quadratic form:
`Q_T(f) = ∑_{ρ nontrivial, |ρ| ≤ T} Φ(ρ)^2`. -/
noncomputable def Qtrunc (f : ℝ → ℝ) (T : ℝ) : ℂ :=
  ∑ ρ ∈ zeroSet T, (Phi f ρ) ^ 2

/-- Under RH, each summand of `Qtrunc` is the square of the real number
`F(γ) = ∫ f(u) cos(γu) du`, where `ρ = 1/2 + iγ`. -/
theorem Phi_sq_eq_of_RH (hRH : RiemannHypothesis) {f : ℝ → ℝ} (hf : EvenRealTest f)
    {ρ : ℂ} (hρ : NontrivialZero ρ) :
    (Phi f ρ) ^ 2 = Complex.ofReal ((∫ u : ℝ, f u * Real.cos (ρ.im * u)) ^ 2) := by
  have hre : ρ.re = 1 / 2 := hRH ρ hρ.1 hρ.2.2 hρ.2.1
  have hρeq : ρ = 1 / 2 + Complex.I * (ρ.im : ℂ) := by
    calc ρ = (ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I := (Complex.re_add_im ρ).symm
      _ = (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I := by rw [hre]; norm_num
      _ = 1 / 2 + Complex.I * (ρ.im : ℂ) := by ring
  calc (Phi f ρ) ^ 2 = (Phi f (1 / 2 + Complex.I * (ρ.im : ℂ))) ^ 2 := by
        conv_lhs => rw [hρeq]
    _ = (Complex.ofReal (∫ u : ℝ, f u * Real.cos (ρ.im * u))) ^ 2 := by
        rw [Phi_critical_line hf ρ.im]
    _ = Complex.ofReal ((∫ u : ℝ, f u * Real.cos (ρ.im * u)) ^ 2) := by
        rw [Complex.ofReal_pow]

/-- Under RH every truncated sum has nonnegative real part. -/
theorem re_Qtrunc_nonneg_of_RH (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (hf : EvenRealTest f) (T : ℝ) :
    0 ≤ (Qtrunc f T).re := by
  rw [Qtrunc, Complex.re_sum]
  refine Finset.sum_nonneg ?_
  intro ρ hρ
  rw [zeroSet, Finset.mem_filter] at hρ
  rw [Phi_sq_eq_of_RH hRH hf hρ.2, Complex.ofReal_re]
  exact sq_nonneg _

/-- Under RH every truncated sum is real (`Im = 0`). -/
theorem im_Qtrunc_eq_zero_of_RH (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (hf : EvenRealTest f) (T : ℝ) :
    (Qtrunc f T).im = 0 := by
  rw [Qtrunc, Complex.im_sum]
  refine Finset.sum_eq_zero ?_
  intro ρ hρ
  rw [zeroSet, Finset.mem_filter] at hρ
  rw [Phi_sq_eq_of_RH hRH hf hρ.2, Complex.ofReal_im]

/-- Monotonicity of the truncated real parts under RH. -/
theorem Qtrunc_re_mono_of_RH (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (hf : EvenRealTest f) {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) :
    (Qtrunc f T₁).re ≤ (Qtrunc f T₂).re := by
  rw [Qtrunc, Qtrunc, Complex.re_sum, Complex.re_sum]
  have hsub : zeroSet T₁ ⊆ zeroSet T₂ := by
    intro ρ hρ
    rw [mem_zeroSet] at hρ ⊢
    exact ⟨Metric.closedBall_subset_closedBall h hρ.1, hρ.2⟩
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
  intro ρ hρ _
  rw [zeroSet, Finset.mem_filter] at hρ
  rw [Phi_sq_eq_of_RH hRH hf hρ.2, Complex.ofReal_re]
  exact sq_nonneg _

/-! ## Conjugation pairing: `Q_T(f) = 2 Σ_{γ>0} F(γ)^2` (note (4.2)) -/

/-- Combinatorial lemma: a conjugation-invariant finite sum over a set containing at most
one real point (`1/2`) splits into twice the upper half-plane sum plus the real point. -/
lemma sum_conj_pairing (S : Finset ℂ) (g : ℂ → ℂ)
    (hS : ∀ ρ ∈ S, starRingEnd ℂ ρ ∈ S)
    (hconj : ∀ ρ ∈ S, g (starRingEnd ℂ ρ) = g ρ)
    (hax : ∀ ρ ∈ S, ρ.im = 0 → ρ = 1 / 2) :
    ∑ ρ ∈ S, g ρ =
      2 * ∑ ρ ∈ S.filter (fun ρ => 0 < ρ.im), g ρ
        + (if (1 / 2 : ℂ) ∈ S then g (1 / 2) else 0) := by
  set A := S.filter (fun ρ : ℂ => 0 < ρ.im) with hA
  set B := S.filter (fun ρ : ℂ => ρ.im < 0) with hB
  set C := S.filter (fun ρ : ℂ => ρ.im = 0) with hC
  -- split S into A and the complement of A, then the complement into B and C
  have h1 : ∑ ρ ∈ S, g ρ = ∑ ρ ∈ A, g ρ
      + ∑ ρ ∈ S.filter (fun ρ : ℂ => ¬ 0 < ρ.im), g ρ :=
    (Finset.sum_filter_add_sum_filter_not S (fun ρ : ℂ => 0 < ρ.im) g).symm
  have hsplit : ∑ ρ ∈ S.filter (fun ρ : ℂ => ¬ 0 < ρ.im), g ρ
      = ∑ ρ ∈ B, g ρ + ∑ ρ ∈ C, g ρ := by
    rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun ρ : ℂ => ¬ 0 < ρ.im))
      (fun ρ : ℂ => ρ.im = 0) g]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext ρ
      rw [Finset.mem_filter, Finset.mem_filter, hB, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hρS, hnotpos⟩, hne⟩
        exact ⟨hρS, lt_of_le_of_ne (le_of_not_gt hnotpos) hne⟩
      · rintro ⟨hρS, hneg⟩
        exact ⟨⟨hρS, not_lt.mpr (le_of_lt hneg)⟩, ne_of_lt hneg⟩
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext ρ
      rw [Finset.mem_filter, Finset.mem_filter, hC, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hρS, _⟩, hzero⟩; exact ⟨hρS, hzero⟩
      · rintro ⟨hρS, hzero⟩
        exact ⟨⟨hρS, by rw [hzero]; simp⟩, hzero⟩
  -- conjugation is a bijection B → A
  have hBA : ∑ ρ ∈ B, g ρ = ∑ ρ ∈ A, g ρ := by
    refine Finset.sum_bij (fun ρ _ => (starRingEnd ℂ) ρ) ?_ ?_ ?_ ?_
    · intro ρ hρ
      rw [hB, Finset.mem_filter] at hρ
      rw [hA, Finset.mem_filter]
      exact ⟨hS ρ hρ.1, by rw [Complex.conj_im]; linarith [hρ.2]⟩
    · intro ρ₁ _ ρ₂ _ heq
      have := congrArg (starRingEnd ℂ) heq
      simpa using this
    · intro b hb
      rw [hA, Finset.mem_filter] at hb
      refine ⟨starRingEnd ℂ b, ?_, ?_⟩
      · rw [hB, Finset.mem_filter]
        exact ⟨hS b hb.1, by rw [Complex.conj_im]; linarith [hb.2]⟩
      · simp
    · intro ρ hρ
      rw [hB, Finset.mem_filter] at hρ
      exact (hconj ρ hρ.1).symm
  -- C is empty or `{1/2}`
  have hCeq : C = if (1 / 2 : ℂ) ∈ S then {(1 / 2 : ℂ)} else ∅ := by
    ext ρ
    rw [hC, Finset.mem_filter]
    by_cases h12 : (1 / 2 : ℂ) ∈ S
    · rw [if_pos h12]
      simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨hρS, him⟩
        exact hax ρ hρS him
      · rintro rfl
        exact ⟨h12, by simp⟩
    · rw [if_neg h12]
      simp only [Finset.notMem_empty, iff_false]
      rintro ⟨hρS, him⟩
      exact h12 (by rw [← hax ρ hρS him]; exact hρS)
  have hCsum : ∑ ρ ∈ C, g ρ = if (1 / 2 : ℂ) ∈ S then g (1 / 2) else 0 := by
    rw [hCeq]
    split_ifs <;> simp
  calc ∑ ρ ∈ S, g ρ
      = ∑ ρ ∈ A, g ρ + ∑ ρ ∈ S.filter (fun ρ : ℂ => ¬ 0 < ρ.im), g ρ := h1
    _ = ∑ ρ ∈ A, g ρ + (∑ ρ ∈ B, g ρ + ∑ ρ ∈ C, g ρ) := by rw [hsplit]
    _ = ∑ ρ ∈ A, g ρ + (∑ ρ ∈ A, g ρ + ∑ ρ ∈ C, g ρ) := by rw [hBA]
    _ = 2 * ∑ ρ ∈ A, g ρ + ∑ ρ ∈ C, g ρ := by ring
    _ = 2 * ∑ ρ ∈ A, g ρ + (if (1 / 2 : ℂ) ∈ S then g (1 / 2) else 0) := by rw [hCsum]

/-- **Conjugation pairing under RH** (note (4.2)): the truncated zero sum equals twice
the sum over zeros with positive imaginary part, plus the contribution of a zero at
`ρ = 1/2` (`γ = 0`) if present — a single square `F(0)^2 = (∫ f)^2`. -/
theorem Qtrunc_pairing_of_RH (hRH : RiemannHypothesis) {f : ℝ → ℝ} (hf : EvenRealTest f)
    (T : ℝ) :
    Qtrunc f T =
      2 * ∑ ρ ∈ (zeroSet T).filter (fun ρ => 0 < ρ.im), (Phi f ρ) ^ 2
        + (if (1 / 2 : ℂ) ∈ zeroSet T then (Phi f (1 / 2)) ^ 2 else 0) := by
  have hS : ∀ ρ ∈ zeroSet T, starRingEnd ℂ ρ ∈ zeroSet T := by
    intro ρ hρ
    rw [mem_zeroSet] at hρ ⊢
    refine ⟨?_, hρ.2.conj⟩
    simpa [Metric.mem_closedBall, Complex.norm_conj] using hρ.1
  have hconj : ∀ ρ ∈ zeroSet T, (Phi f (starRingEnd ℂ ρ)) ^ 2 = (Phi f ρ) ^ 2 := by
    intro ρ hρ
    rw [mem_zeroSet] at hρ
    have hre := hRH ρ hρ.2.1 hρ.2.2.2 hρ.2.2.1
    have hconjeq : starRingEnd ℂ ρ = 1 - ρ := by
      apply Complex.ext
      · simp [hre]; norm_num
      · simp
    rw [hconjeq, Phi_one_sub f hf.even ρ]
  have hax : ∀ ρ ∈ zeroSet T, ρ.im = 0 → ρ = 1 / 2 := by
    intro ρ hρ him
    rw [mem_zeroSet] at hρ
    have hre := hRH ρ hρ.2.1 hρ.2.2.2 hρ.2.2.1
    exact Complex.ext (by simp [hre]) (by simp [him])
  exact sum_conj_pairing (zeroSet T) (fun ρ => (Phi f ρ) ^ 2) hS hconj hax

/-- The `γ = 0` term is a single square `F(0)^2 = (∫ f)^2`. -/
theorem Phi_half_eq (hf : EvenRealTest f) :
    Phi f (1 / 2) = Complex.ofReal (∫ u : ℝ, f u) := by
  have h := Phi_critical_line hf 0
  simpa [mul_zero, Real.cos_zero] using h

/-- Under RH, the real part of the truncated Weil sum is twice the sum of the squares
`F(γ)^2` over positive ordinates of zeros in the ball, plus `F(0)^2` if `ρ = 1/2` is a
zero in the ball. -/
theorem re_Qtrunc_eq_of_RH (hRH : RiemannHypothesis) {f : ℝ → ℝ} (hf : EvenRealTest f)
    (T : ℝ) :
    (Qtrunc f T).re =
      2 * ∑ ρ ∈ (zeroSet T).filter (fun ρ => 0 < ρ.im),
            (∫ u : ℝ, f u * Real.cos (ρ.im * u)) ^ 2
        + (if (1 / 2 : ℂ) ∈ zeroSet T then (∫ u : ℝ, f u) ^ 2 else 0) := by
  have h2re : ((2 : ℂ)).re = 2 := by norm_num
  have h2im : ((2 : ℂ)).im = 0 := by norm_num
  rw [Qtrunc_pairing_of_RH hRH hf T, Complex.add_re, Complex.mul_re, h2re, h2im,
    zero_mul, sub_zero]
  congr 1
  · congr 1
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl ?_
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    rw [mem_zeroSet] at hρ
    rw [Phi_sq_eq_of_RH hRH hf hρ.1.2, Complex.ofReal_re]
  · split_ifs with h
    · rw [Phi_half_eq hf, ← Complex.ofReal_pow, Complex.ofReal_re]
    · simp

/-! ## The symmetric limit, Weil positivity and Weil's criterion -/

/-- `WeilSum f L` says that the symmetric truncations `Qtrunc f T` converge to `L`
as `T → ∞` (the explicit summability convention for the zero sum (4.1)). -/
def WeilSum (f : ℝ → ℝ) (L : ℂ) : Prop :=
  Tendsto (fun T : ℝ => Qtrunc f T) atTop (𝓝 L)

/-- **Easy direction of Weil's criterion** (note (4.2)): under RH, every symmetric
limit of `Qtrunc f T` is a nonnegative real number. -/
theorem RH_implies_WeilSum_nonneg (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (hf : EvenRealTest f) {L : ℂ} (hL : WeilSum f L) :
    L.im = 0 ∧ 0 ≤ L.re := by
  have hre : Tendsto (fun T : ℝ => (Qtrunc f T).re) atTop (𝓝 L.re) :=
    Complex.reCLM.continuous.tendsto L |>.comp hL
  have him : Tendsto (fun T : ℝ => (Qtrunc f T).im) atTop (𝓝 L.im) :=
    Complex.imCLM.continuous.tendsto L |>.comp hL
  have hzero : (fun T : ℝ => (Qtrunc f T).im) =ᶠ[atTop] fun _ => (0 : ℝ) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T _
    exact im_Qtrunc_eq_zero_of_RH hRH hf T
  have him0 : L.im = 0 := by
    have h0 : Tendsto (fun T : ℝ => (Qtrunc f T).im) atTop (𝓝 (0 : ℝ)) :=
      Tendsto.congr' hzero.symm tendsto_const_nhds
    exact tendsto_nhds_unique him h0
  refine ⟨him0, ?_⟩
  refine ge_of_tendsto hre ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T _
  exact re_Qtrunc_nonneg_of_RH hRH hf T

/-- Convergence of the real parts alone. -/
def IsWeilLimit (f : ℝ → ℝ) (L : ℝ) : Prop :=
  Tendsto (fun T : ℝ => (Qtrunc f T).re) atTop (𝓝 L)

/-- Under RH, real convergence of the truncations upgrades to complex convergence. -/
lemma weilSum_of_isWeilLimit (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (hf : EvenRealTest f) {L : ℝ} (hL : IsWeilLimit f L) :
    WeilSum f (L : ℂ) := by
  unfold WeilSum
  have him0 : Tendsto (fun T : ℝ => (Qtrunc f T).im) atTop (𝓝 (0 : ℝ)) := by
    have hzero : (fun T : ℝ => (Qtrunc f T).im) =ᶠ[atTop] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T _
      exact im_Qtrunc_eq_zero_of_RH hRH hf T
    exact Tendsto.congr' hzero.symm tendsto_const_nhds
  have hprod : Tendsto (fun T : ℝ => ((Qtrunc f T).re, (Qtrunc f T).im)) atTop
      (𝓝 (L, 0)) := hL.prodMk_nhds him0
  have hcont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
    fun_prop
  have hcomp := (hcont.tendsto (L, (0 : ℝ))).comp hprod
  simp only [Function.comp_def] at hcomp
  have hval : ((L : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = (L : ℂ) := by simp
  rw [hval] at hcomp
  exact Tendsto.congr (fun T => Complex.re_add_im (Qtrunc f T)) hcomp

/-- The precise form of Weil positivity: every symmetric limiting value `L` of the
truncated zero sum `Q_T(f)` is nonnegative. -/
def WeilPositivity : Prop :=
  ∀ (f : ℝ → ℝ) (L : ℝ), EvenRealTest f → IsWeilLimit f L → 0 ≤ L

/-- **Easy direction of Weil's criterion**, limit form (note (4.2)). -/
theorem weilPositivity_of_RH (hRH : RiemannHypothesis) : WeilPositivity := by
  intro f L hf hL
  exact (RH_implies_WeilSum_nonneg hRH hf (weilSum_of_isWeilLimit hRH hf hL)).2

/-- The Weil quadratic form `Q(f)` as a total real-valued function: the value of the
symmetric zero sum when it converges, and `0` otherwise. -/
noncomputable def WeilQ (f : ℝ → ℝ) : ℝ :=
  if h : ∃ L : ℝ, IsWeilLimit f L then Classical.choose h else 0

lemma WeilQ_eq_of_tendsto {f : ℝ → ℝ} {L : ℝ} (h : IsWeilLimit f L) : WeilQ f = L := by
  unfold WeilQ
  rw [dif_pos ⟨L, h⟩]
  exact tendsto_nhds_unique (Classical.choose_spec ⟨L, h⟩) h

/-- Convergence of the symmetric zero sum for every even real test function.
(For `f ∈ C_c^∞` this is a consequence of absolute convergence of the zero sum;
it is isolated as a hypothesis, not proved in this file.) -/
def WeilConvergence : Prop :=
  ∀ f : ℝ → ℝ, EvenRealTest f → ∃ L : ℝ, IsWeilLimit f L

/-- The Weil positivity statement in the form `∀ f even real, 0 ≤ Q(f)`. -/
def WeilPositivityQ : Prop :=
  ∀ f : ℝ → ℝ, EvenRealTest f → 0 ≤ WeilQ f

theorem weilQ_nonneg_of_WeilPositivity (hconv : WeilConvergence)
    (hpos : WeilPositivity) : WeilPositivityQ := by
  intro f hf
  obtain ⟨L, hL⟩ := hconv f hf
  rw [WeilQ_eq_of_tendsto hL]
  exact hpos f L hf hL

/-- **Weil's criterion, forward direction** (proved): RH implies `Q(f) ≥ 0` for every
even real test function. -/
theorem weil_criterion_mp (hRH : RiemannHypothesis) : WeilPositivityQ := by
  intro f hf
  unfold WeilQ
  by_cases h : ∃ L : ℝ, IsWeilLimit f L
  · rw [dif_pos h]
    exact weilPositivity_of_RH hRH f (Classical.choose h) hf (Classical.choose_spec h)
  · rw [dif_neg h]

/-- **Weil's converse (1952)** — the deep direction: positivity of `Q(f)` for every even
real test function implies the Riemann hypothesis.  This is *not* proved here; it is
isolated as an explicit named hypothesis. -/
def WeilConverse : Prop :=
  WeilPositivity → RiemannHypothesis

/-- **Weil's criterion** (conditional on the converse):
`RH ↔ ∀ f, ∀ L, (symmetric zero sum converges to L) → 0 ≤ L`. -/
theorem weil_criterion_of_converse (hconv : WeilConverse) :
    RiemannHypothesis ↔ WeilPositivity :=
  ⟨weilPositivity_of_RH, hconv⟩

/-- **Weil's criterion in the `Q(f)` form**, conditional on the converse and on
convergence of the zero sums for all even real test functions. -/
theorem weil_criterion_Q_of_converse (hconv : WeilConverse) (hlim : WeilConvergence) :
    RiemannHypothesis ↔ WeilPositivityQ := by
  constructor
  · exact weil_criterion_mp
  · intro hQ
    apply hconv
    intro f L hf hL
    obtain ⟨L', hL'⟩ := hlim f hf
    have h1 : WeilQ f = L := WeilQ_eq_of_tendsto hL
    have h2 : WeilQ f = L' := WeilQ_eq_of_tendsto hL'
    rw [← h1]
    exact hQ f hf

/-! ## The test function `g = f * f` and the explicit formula hypothesis -/

/-- For an even real test function `f`, the convolution `g = f * f` is again an even
real `C^∞` function with compact support. -/
lemma convSelf_contDiff {f : ℝ → ℝ} (hf : EvenRealTest f) : ContDiff ℝ ∞ (convSelf f) := by
  have h : convSelf f = f ⋆ f := by
    ext u
    rw [convolution_def]
    simp [convSelf, smul_eq_mul]
  rw [h]
  exact hf.compact_support.contDiff_convolution_right
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
    hf.continuous.locallyIntegrable hf.contDiff

lemma convSelf_hasCompactSupport {f : ℝ → ℝ} (hf : EvenRealTest f) :
    HasCompactSupport (convSelf f) := by
  obtain ⟨R, hR0, hR⟩ := hf.exists_support_radius
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℝ) (2 * R)) ?_
  intro u hu
  by_contra hmem
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
  simp only [not_le] at hmem
  apply hu
  have hzero : (fun x : ℝ => f x * f (u - x)) = fun _ => 0 := by
    ext x
    by_cases hx : |x| ≤ R
    · have hux : R < |u - x| := by
        have h1 : |u| ≤ |x| + |u - x| := by
          calc |u| = |x + (u - x)| := by ring_nf
            _ ≤ |x| + |u - x| := abs_add_le _ _
        linarith
      rw [hR (u - x) hux, mul_zero]
    · rw [hR x (not_le.mp hx), zero_mul]
  simp [convSelf, hzero]

lemma convSelf_evenRealTest {f : ℝ → ℝ} (hf : EvenRealTest f) :
    EvenRealTest (convSelf f) :=
  ⟨convSelf_contDiff hf, convSelf_hasCompactSupport hf, convSelf_even hf⟩

/-- The prime-power sum `2 Σ_{n≥1} Λ(n)/√n · g(log n)` on the right of (3.2). -/
noncomputable def primeSum (g : ℝ → ℝ) : ℝ :=
  2 * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n * g (Real.log n)

/-- The archimedean integral
`(1/2π) ∫_ℝ φ(t) [−log π + Re ψ(1/4 + it/2)] dt` of (3.2), where
`φ(t) = Φ_g(1/2 + it) = ∫ g(u) cos(tu) du`, and `ψ = Complex.digamma` is the
digamma function (`ψ = Γ'/Γ`). -/
noncomputable def archIntegral (g : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ t : ℝ,
    (∫ u : ℝ, g u * Real.cos (t * u)) *
      (-Real.log Real.pi + (Complex.digamma (1 / 4 + Complex.I * t / 2)).re)

/-- The zero side of (3.2) at truncation `T`: `2Φ(1) − Σ_{|ρ|≤T, ρ≠1} Φ(ρ)`. -/
noncomputable def zeroSide (g : ℝ → ℝ) (T : ℝ) : ℂ :=
  2 * Phi g 1 - ∑ ρ ∈ zeroSet T, Phi g ρ

/-- **Weil's explicit formula, even form (3.2)**, as a named hypothesis:
`2Φ(1) − Σ_ρ Φ(ρ) = 2 Σ_{n≥1} Λ(n)/√n · g(log n) − (1/2π)∫ φ(t)[−log π + Re ψ(1/4+it/2)]dt`.
The zero sum is truncated by the closed ball `|ρ| ≤ T` (see report for the comparison
with the note's vertical truncation `|γ| ≤ T`). -/
def ExplicitFormula : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g →
    Tendsto (fun T : ℝ => zeroSide g T) atTop (𝓝 ((primeSum g - archIntegral g : ℝ) : ℂ))

/-- The unsymmetrised form (3.1) of the explicit formula:
`Φ(1) + Φ(0) − Σ_ρ Φ(ρ) = Σ_n Λ(n)/√n (g(log n) + g(−log n)) − (1/2π)∫ φ(t)[−log π + Re ψ(1/4+it/2)]dt`. -/
noncomputable def primeSumGen (g : ℝ → ℝ) : ℝ :=
  ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n *
    (g (Real.log n) + g (-Real.log n))

noncomputable def zeroSide31 (g : ℝ → ℝ) (T : ℝ) : ℂ :=
  Phi g 1 + Phi g 0 - ∑ ρ ∈ zeroSet T, Phi g ρ

def ExplicitFormula31 : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g →
    Tendsto (fun T : ℝ => zeroSide31 g T) atTop (𝓝 ((primeSumGen g - archIntegral g : ℝ) : ℂ))

/-- (3.1) and (3.2) are equivalent for even real test functions. -/
theorem explicitFormula31_iff : ExplicitFormula31 ↔ ExplicitFormula := by
  have hzero : ∀ (g : ℝ → ℝ), EvenRealTest g → ∀ T,
      zeroSide31 g T = zeroSide g T := by
    intro g hg T
    simp only [zeroSide31, zeroSide]
    rw [Phi_one_eq_Phi_zero g hg.even]
    ring
  have hprime : ∀ (g : ℝ → ℝ), EvenRealTest g → primeSumGen g = primeSum g := by
    intro g hg
    simp only [primeSumGen, primeSum]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [hg.even (Real.log n)]
    ring
  constructor
  · intro h g hg
    have h0 := h g hg
    have hz : (fun T : ℝ => zeroSide31 g T) = fun T => zeroSide g T :=
      funext (hzero g hg)
    rw [hz, hprime g hg] at h0
    exact h0
  · intro h g hg
    have h0 := h g hg
    have hz : (fun T : ℝ => zeroSide31 g T) = fun T => zeroSide g T :=
      funext (hzero g hg)
    rw [hz, hprime g hg]
    exact h0

/-- The explicit formula gives the convolution identity `Φ_{f*f}(ρ) = Φ_f(ρ)^2` on the
zero side: `zeroSide (f*f) T = 2 Φ_f(1)^2 − Qtrunc f T`. -/
theorem zeroSide_convSelf {f : ℝ → ℝ} (hf : EvenRealTest f) (T : ℝ) :
    zeroSide (convSelf f) T = 2 * (Phi f 1) ^ 2 - Qtrunc f T := by
  simp only [zeroSide, Qtrunc]
  congr 1
  · rw [Phi_convSelf hf 1]
  · refine Finset.sum_congr rfl ?_
    intro ρ _
    exact Phi_convSelf hf ρ

lemma Phi_one_sq_re (f : ℝ → ℝ) :
    ((Phi f 1) ^ 2).re = (Phi f 1).re ^ 2 := by
  have hre : Phi f 1 = Complex.ofReal (Phi f 1).re := by
    apply Complex.ext <;> simp [Phi_one_im f]
  have hsq : (Phi f 1) ^ 2 = Complex.ofReal ((Phi f 1).re ^ 2) := by
    conv_lhs => rw [hre]
    rw [← Complex.ofReal_pow]
  rw [hsq, Complex.ofReal_re]

/-- The `x`-space expression on the right of the archimedean identity (4.3):
`−(γ+logπ+log(1−e^{−4L})) g(0) + ∫_0^{2L} 2[e^{−2x}g(0)−e^{−x/2}g(x)]/(1−e^{−2x}) dx`. -/
noncomputable def archX (g : ℝ → ℝ) (L : ℝ) : ℝ :=
  - (Real.eulerMascheroniConstant + Real.log Real.pi +
      Real.log (1 - Real.exp (-4 * L))) * g 0
    + ∫ x in Set.Icc (0 : ℝ) (2 * L),
        2 * (Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x) /
          (1 - Real.exp (-2 * x))

/-- The right-hand side of the prime-only formula (4.7):
`2F(i/2)^2 − (γ+logπ+log(1−e^{−4L}))g(0) + ∫_0^{2L} 2[e^{−2x}g(0)−e^{−x/2}g(x)]/(1−e^{−2x}) dx
 − 2Σ_{n≥2} Λ(n)/√n · g(log n)` with `g = f * f`. -/
noncomputable def geometricSide (f : ℝ → ℝ) (L : ℝ) : ℝ :=
  2 * (Phi f 1).re ^ 2 + archX (convSelf f) L - primeSum (convSelf f)

/-- The exact archimedean identity (4.3)/(4.6) of the note, in the form needed for
(4.7) (test function `g = f * f` with `supp f ⊆ [-L, L]`). -/
def ArchimedeanIdentity : Prop :=
  ∀ (f : ℝ → ℝ) (L : ℝ), EvenRealTest f → 0 < L →
    (∀ u : ℝ, L < |u| → f u = 0) →
    archIntegral (convSelf f) = archX (convSelf f) L

/-- **Prime-only formula (4.7)**, conditional on the explicit formula (3.2), convergence
of the zero sum, and the archimedean identity (4.3): for every even real `f` supported
in `[-L, L]`,
`Q(f) = 2F(i/2)^2 − (γ+logπ+log(1−e^{−4L}))g(0) + ∫_0^{2L} 2[e^{−2x}g(0)−e^{−x/2}g(x)]/(1−e^{−2x}) dx
 − 2Σ_{n≥2} Λ(n)/√n · g(log n)`, with `g = f * f`. -/
theorem weilQ_eq_geometric (hEF : ExplicitFormula) (hconv : WeilConvergence)
    (hArch : ArchimedeanIdentity) {f : ℝ → ℝ} (hf : EvenRealTest f)
    {L : ℝ} (hL : 0 < L) (hsupp : ∀ u : ℝ, L < |u| → f u = 0) :
    WeilQ f = geometricSide f L := by
  obtain ⟨M, hM⟩ := hconv f hf
  have hf_conv : EvenRealTest (convSelf f) := convSelf_evenRealTest hf
  have hEF' := hEF (convSelf f) hf_conv
  -- the real parts of the zero side converge to `primeSum - archIntegral`
  have hreal : Tendsto (fun T : ℝ => (zeroSide (convSelf f) T).re) atTop
      (𝓝 (primeSum (convSelf f) - archIntegral (convSelf f))) := by
    have h := (Complex.reCLM.continuous.tendsto
      ((primeSum (convSelf f) - archIntegral (convSelf f) : ℝ) : ℂ)).comp hEF'
    simpa [Function.comp_def, Complex.reCLM_apply] using h
  -- rewrite the real part of `zeroSide` in terms of `Qtrunc`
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
  have hval : M = 2 * ((Phi f 1) ^ 2).re -
      (primeSum (convSelf f) - archIntegral (convSelf f)) :=
    tendsto_nhds_unique hM hlim
  rw [WeilQ_eq_of_tendsto hM, hval, hArch f L hf hL hsupp, Phi_one_sq_re f]
  simp only [geometricSide]
  ring

/-- The prime-side positivity statement: the right-hand side of (4.7) is nonnegative
for every even real test function supported in `[-L, L]`. -/
def GeometricPositivity : Prop :=
  ∀ (f : ℝ → ℝ) (L : ℝ), EvenRealTest f → 0 < L →
    (∀ u : ℝ, L < |u| → f u = 0) → 0 ≤ geometricSide f L

/-- **Weil's criterion in the prime-only form (4.7)**, conditional on the explicit
formula (3.2), convergence of the zero sum, the archimedean identity (4.3), and Weil's
converse (1952): `RH ↔ ∀ f, (4.7) RHS ≥ 0`. -/
theorem weil_criterion_geometric (hEF : ExplicitFormula) (hconv : WeilConvergence)
    (hArch : ArchimedeanIdentity) (hconverse : WeilConverse) :
    RiemannHypothesis ↔ GeometricPositivity := by
  constructor
  · intro hRH f L hf hL hsupp
    rw [← weilQ_eq_geometric hEF hconv hArch hf hL hsupp]
    exact weil_criterion_mp hRH f hf
  · intro hpos
    apply hconverse
    intro f Lf hf hLf
    obtain ⟨R, hR0, hR⟩ := hf.exists_support_radius
    have hLpos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hsupp : ∀ u : ℝ, max R 1 < |u| → f u = 0 := by
      intro u hu
      exact hR u (lt_of_le_of_lt (le_max_left _ _) hu)
    have hWeil : WeilQ f = geometricSide f (max R 1) :=
      weilQ_eq_geometric hEF hconv hArch hf hLpos hsupp
    have hQ : WeilQ f = Lf := WeilQ_eq_of_tendsto hLf
    rw [← hQ, hWeil]
    exact hpos f (max R 1) hf hLpos hsupp

/-! ## Normalisation cross-checks and supplementary lemmas -/

/-- `Φ(0) = f̂(i/2)` (the pole term `2F(i/2)^2` of (4.7) is `2Φ(0)^2 = 2Φ(1)^2`). -/
lemma Phi_zero_eq_fhat (f : ℝ → ℝ) : Phi f 0 = fhat f (Complex.I / 2) := by
  rw [Phi_eq_fhat]
  congr 1
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  rw [Complex.I_sq]
  ring

/-- The Fourier transform of an even function is even: `f̂(-z) = f̂(z)`. -/
lemma fhat_neg {f : ℝ → ℝ} (hf : Function.Even f) (z : ℂ) : fhat f (-z) = fhat f z := by
  simp only [fhat]
  have h : (fun u : ℝ => (f u : ℂ) * Complex.exp (Complex.I * (-z) * u))
      = fun u : ℝ => (f (-u) : ℂ) * Complex.exp (Complex.I * z * (-u)) := by
    ext u
    rw [hf u]
    congr 2
    ring
  rw [h]
  simpa using (integral_neg_eq_self
    (fun u : ℝ => (f u : ℂ) * Complex.exp (Complex.I * z * u)) volume)

/-- `Φ(1) = f̂(i/2)` for even `f` (so the pole term `2Φ(1)^2 = 2F(i/2)^2` of (4.7)). -/
lemma Phi_one_eq_fhat {f : ℝ → ℝ} (hf : Function.Even f) :
    Phi f 1 = fhat f (Complex.I / 2) := by
  rw [Phi_eq_fhat]
  have h1 : ((1 : ℂ) - 1 / 2) / Complex.I = -(Complex.I / 2) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    rw [Complex.I_sq]
    ring
  rw [h1, fhat_neg hf]

/-- `Q_T(f)` in terms of the Fourier transform `F = f̂`:
`Q_T(f) = ∑_{ρ ∈ zeroSet T} F((ρ - 1/2)/i)^2`, matching (4.1). -/
theorem Qtrunc_eq_fhat_sum (f : ℝ → ℝ) (T : ℝ) :
    Qtrunc f T = ∑ ρ ∈ zeroSet T, (fhat f ((ρ - 1 / 2) / Complex.I)) ^ 2 := by
  simp only [Qtrunc, Phi_eq_fhat]

/-- The archimedean integral of (3.2) written with `Φ` on the critical line:
`archIntegral g = (1/2π) ∫ φ(t)[−log π + Re ψ(1/4+it/2)] dt` with
`φ(t) = Φ_g(1/2 + it)`. -/
lemma archIntegral_eq_Phi {g : ℝ → ℝ} (hg : EvenRealTest g) :
    archIntegral g =
      (1 / (2 * Real.pi)) * ∫ t : ℝ,
        (Phi g (1 / 2 + Complex.I * t)).re *
          (-Real.log Real.pi + (Complex.digamma (1 / 4 + Complex.I * t / 2)).re) := by
  simp only [archIntegral]
  congr 1
  congr 1 with t
  rw [Phi_critical_line hg t, Complex.ofReal_re]

/-- The prime-power sum is a finite sum (its terms vanish for `n > exp R` when
`g` is supported in `[-R, R]`). -/
lemma summable_primeSum {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / Real.sqrt n * g (Real.log n)) := by
  obtain ⟨R, hR0, hR⟩ := hg.exists_support_radius
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, g (Real.log n) = 0 := by
    filter_upwards [hlog.eventually (eventually_gt_atTop (max R 0))] with n hn
    apply hR
    have hn' : R < Real.log (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
    have hn0 : 0 < Real.log (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
    rwa [abs_of_pos hn0]
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine summable_of_ne_finset_zero (s := Finset.range N) ?_
  intro n hn
  have hge : N ≤ n := by
    by_contra h
    exact hn (Finset.mem_range.mpr (by omega))
  rw [hN n hge]
  ring

/-- **RH implies the prime-side positivity of (4.7)**, conditional on the explicit
formula (3.2), convergence, and the archimedean identity (4.3). -/
theorem geometricSide_nonneg_of_RH (hEF : ExplicitFormula) (hconv : WeilConvergence)
    (hArch : ArchimedeanIdentity) (hRH : RiemannHypothesis) {f : ℝ → ℝ}
    (hf : EvenRealTest f) {L : ℝ} (hL : 0 < L) (hsupp : ∀ u : ℝ, L < |u| → f u = 0) :
    0 ≤ geometricSide f L := by
  rw [← weilQ_eq_geometric hEF hconv hArch hf hL hsupp]
  exact weil_criterion_mp hRH f hf

/-- Under convergence, the limit form `WeilPositivity` and the `Q(f)` form
`WeilPositivityQ` agree. -/
theorem weilPositivityQ_iff_weilPositivity (hconv : WeilConvergence) :
    WeilPositivityQ ↔ WeilPositivity := by
  constructor
  · intro hQ f L hf hL
    rw [← WeilQ_eq_of_tendsto hL]
    exact hQ f hf
  · intro hpos
    exact weilQ_nonneg_of_WeilPositivity hconv hpos

/-- Under the explicit formula (3.2), convergence of the zero sum, and the archimedean
identity (4.3), the zero-side Weil positivity (4.8) is equivalent to positivity of the
prime-only expression (4.7). -/
theorem weilPositivityQ_iff_geometric (hEF : ExplicitFormula) (hconv : WeilConvergence)
    (hArch : ArchimedeanIdentity) :
    WeilPositivityQ ↔ GeometricPositivity := by
  constructor
  · intro hQ f L hf hL hsupp
    rw [← weilQ_eq_geometric hEF hconv hArch hf hL hsupp]
    exact hQ f hf
  · intro hpos f hf
    obtain ⟨R, hR0, hR⟩ := hf.exists_support_radius
    have hLpos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hsupp : ∀ u : ℝ, max R 1 < |u| → f u = 0 := by
      intro u hu
      exact hR u (lt_of_le_of_lt (le_max_left _ _) hu)
    rw [weilQ_eq_geometric hEF hconv hArch hf hLpos hsupp]
    exact hpos f (max R 1) hf hLpos hsupp

end WeilEF

/-! ## Axiom audit -/

#print axioms WeilEF.Phi_eq_fhat
#print axioms WeilEF.Phi_conj
#print axioms WeilEF.Phi_one_sub
#print axioms WeilEF.Phi_one_eq_Phi_zero
#print axioms WeilEF.Phi_critical_line
#print axioms WeilEF.Phi_critical_line_neg
#print axioms WeilEF.Phi_one_im
#print axioms WeilEF.Phi_zero_im
#print axioms WeilEF.hasDerivAt_Phi
#print axioms WeilEF.Phi_differentiable
#print axioms WeilEF.convSelf_even
#print axioms WeilEF.Phi_convSelf
#print axioms WeilEF.NontrivialZero.conj
#print axioms WeilEF.riemannZeta_neg_odd_ne_zero
#print axioms WeilEF.NontrivialZero.ne_neg_nat
#print axioms WeilEF.NontrivialZero.one_sub
#print axioms WeilEF.mem_zerosInBall
#print axioms WeilEF.mem_zeroSet
#print axioms WeilEF.zerosInBall_conj
#print axioms WeilEF.Phi_sq_eq_of_RH
#print axioms WeilEF.re_Qtrunc_nonneg_of_RH
#print axioms WeilEF.im_Qtrunc_eq_zero_of_RH
#print axioms WeilEF.Qtrunc_re_mono_of_RH
#print axioms WeilEF.sum_conj_pairing
#print axioms WeilEF.Qtrunc_pairing_of_RH
#print axioms WeilEF.Phi_half_eq
#print axioms WeilEF.re_Qtrunc_eq_of_RH
#print axioms WeilEF.RH_implies_WeilSum_nonneg
#print axioms WeilEF.weilSum_of_isWeilLimit
#print axioms WeilEF.weilPositivity_of_RH
#print axioms WeilEF.WeilQ_eq_of_tendsto
#print axioms WeilEF.weilQ_nonneg_of_WeilPositivity
#print axioms WeilEF.weil_criterion_mp
#print axioms WeilEF.weil_criterion_of_converse
#print axioms WeilEF.weil_criterion_Q_of_converse
#print axioms WeilEF.convSelf_contDiff
#print axioms WeilEF.convSelf_hasCompactSupport
#print axioms WeilEF.convSelf_evenRealTest
#print axioms WeilEF.explicitFormula31_iff
#print axioms WeilEF.zeroSide_convSelf
#print axioms WeilEF.Phi_one_sq_re
#print axioms WeilEF.weilQ_eq_geometric
#print axioms WeilEF.weil_criterion_geometric
#print axioms WeilEF.Phi_zero_eq_fhat
#print axioms WeilEF.Phi_one_eq_fhat
#print axioms WeilEF.fhat_neg
#print axioms WeilEF.Qtrunc_eq_fhat_sum
#print axioms WeilEF.archIntegral_eq_Phi
#print axioms WeilEF.summable_primeSum
#print axioms WeilEF.geometricSide_nonneg_of_RH
#print axioms WeilEF.weilPositivityQ_iff_weilPositivity
#print axioms WeilEF.weilPositivityQ_iff_geometric


open Real MeasureTheory Filter
open scoped Topology FourierTransform ContDiff

namespace Arch

noncomputable def fhat (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ u : ℝ, (f u : ℂ) * Complex.exp (Complex.I * z * u)

lemma fhat_conj (f : ℝ → ℝ) (z : ℂ) :
    starRingEnd ℂ (fhat f z) = fhat f (-starRingEnd ℂ z) := by
  simp only [fhat]
  rw [← integral_conj]
  congr 1 with u
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring_nf

lemma fhat_neg (f : ℝ → ℝ) (z : ℂ) :
    fhat f (-z) = ∫ u : ℝ, (f (-u) : ℂ) * Complex.exp (Complex.I * z * u) := by
  simp only [fhat]
  simpa using (integral_neg_eq_self (fun u : ℝ => (f u : ℂ) * Complex.exp (Complex.I * (-z) * u)) volume).symm

lemma fhat_eq_of_even {f : ℝ → ℝ} (hf : Function.Even f) (z : ℂ) : fhat f (-z) = fhat f z := by
  rw [fhat_neg]
  simp only [fhat]
  congr 1 with u
  rw [hf u]

lemma fhat_conj_eq_of_even {f : ℝ → ℝ} (hf : Function.Even f) (t : ℝ) :
    starRingEnd ℂ (fhat f (t : ℂ)) = fhat f (t : ℂ) := by
  rw [fhat_conj]
  simpa using fhat_eq_of_even hf (t : ℂ)

lemma fhat_real_of_even {f : ℝ → ℝ} (hf : Function.Even f) (t : ℝ) :
    fhat f (t : ℂ) = ((fhat f (t : ℂ)).re : ℂ) := by
  have h3 : starRingEnd ℂ (fhat f (t : ℂ)) = fhat f (t : ℂ) := fhat_conj_eq_of_even hf t
  exact (Complex.conj_eq_iff_re.mp h3).symm

lemma fhat_im_eq_zero {f : ℝ → ℝ} (hf : Function.Even f) (t : ℝ) :
    (fhat f (t : ℂ)).im = 0 := by
  have h := fhat_real_of_even hf t
  rw [h]
  simp

lemma exp_I_mul_ofReal (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

lemma integral_mul_sin_eq_zero {f : ℝ → ℝ} (hf : Function.Even f) (t : ℝ) :
    ∫ u : ℝ, f u * Real.sin (t * u) = 0 := by
  let F : ℝ → ℝ := fun u => f u * Real.sin (t * u)
  have hodd : ∀ u : ℝ, F (-u) = - F u := by
    intro u
    simp only [F]
    rw [hf u]
    have : t * -u = -(t*u) := by ring
    rw [this, Real.sin_neg]
    ring
  have h := integral_neg_eq_self F volume
  have h2 : ∫ u : ℝ, F (-u) = - ∫ u : ℝ, F u := by
    simp_rw [hodd]
    rw [integral_neg]
  rw [h2] at h
  linarith

/-- For even real `f`, `fhat f t` is the real cosine transform. -/
lemma fhat_eq_cos {f : ℝ → ℝ} (hcont : Continuous f) (hcomp : HasCompactSupport f)
    (hf : Function.Even f) (t : ℝ) :
    fhat f (t : ℂ) = ((∫ u : ℝ, f u * Real.cos (t * u)) : ℂ) := by
  have h1 : ∀ u : ℝ, Complex.exp (Complex.I * (t:ℂ) * u) =
      (Real.cos (t*u) : ℂ) + Complex.I * (Real.sin (t*u) : ℂ) := by
    intro u
    rw [mul_assoc, ← Complex.ofReal_mul, exp_I_mul_ofReal]
  have hcompC : HasCompactSupport (fun u : ℝ => (f u : ℂ)) :=
    hcomp.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  have hint1 : Integrable (fun u : ℝ => (f u : ℂ) * (Real.cos (t*u) : ℂ)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (Complex.continuous_ofReal.comp hcont).mul (by fun_prop)
    · exact hcompC.mul_right (f' := fun u : ℝ => (Real.cos (t*u) : ℂ))
  have hint2 : Integrable (fun u : ℝ => (f u : ℂ) * (Complex.I * (Real.sin (t*u) : ℂ))) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (Complex.continuous_ofReal.comp hcont).mul (by fun_prop)
    · exact hcompC.mul_right (f' := fun u : ℝ => Complex.I * (Real.sin (t*u) : ℂ))
  simp only [fhat]
  simp_rw [h1, mul_add]
  rw [integral_add hint1 hint2]
  have hsin : ∫ u : ℝ, (f u : ℂ) * (Complex.I * (Real.sin (t*u) : ℂ)) = 0 := by
    have : (fun u : ℝ => (f u : ℂ) * (Complex.I * (Real.sin (t*u) : ℂ)))
        = fun u => Complex.I * ((f u * Real.sin (t*u) : ℝ) : ℂ) := by
      ext u; push_cast; ring
    rw [this, integral_const_mul]
    have hI : (∫ a : ℝ, (↑(f a * Real.sin (t*a)) : ℂ)) = ↑(∫ a : ℝ, f a * Real.sin (t*a)) :=
      integral_ofReal (𝕜 := ℂ)
    rw [hI, integral_mul_sin_eq_zero hf t]
    simp
  rw [hsin, add_zero]

lemma fhat_eq_fourier (g : ℝ → ℝ) (t : ℝ) :
    fhat g (t : ℂ) = 𝓕 (fun x : ℝ => (g x : ℂ)) (-(t / (2 * π)) : ℝ) := by
  simp only [fhat]
  rw [fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  rw [RCLike.inner_apply, smul_eq_mul]
  simp only [starRingEnd_apply, star_trivial]
  have h : (-2 * π * (-(t / (2 * π)) * x) : ℝ) = x * t := by
    field_simp
  have hex : (↑(-2 * π * (-(t / (2 * π)) * x) : ℝ) : ℂ) * Complex.I =
      Complex.I * (t : ℂ) * x := by
    rw [h]; push_cast; ring
  rw [hex]
  ring

/-- Fourier inversion in the note's convention: for real `g ∈ C_c^∞`,
`(1/2π) ∫ t, fhat g t · e^{-i t x} dt = g x`. -/
theorem fourier_inversion_complex {g : ℝ → ℝ} (hcont : Continuous g)
    (hcd : ContDiff ℝ ∞ g) (hcomp : HasCompactSupport g) (x : ℝ) :
    (1 / (2 * π)) * ∫ t : ℝ, Complex.exp (-Complex.I * x * t) * fhat g (t : ℂ) = (g x : ℂ) := by
  let gC : ℝ → ℂ := fun x => (g x : ℂ)
  have hcontC : Continuous gC := Complex.continuous_ofReal.comp hcont
  have hcdC : ContDiff ℝ ∞ gC := Complex.ofRealCLM.contDiff.comp hcd
  have hcompC : HasCompactSupport gC := hcomp.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  let gS : SchwartzMap ℝ ℂ := hcompC.toSchwartzMap hcdC
  have hgS : ⇑gS = gC := rfl
  have hint_g : Integrable gC := by
    rw [← hgS]; exact gS.integrable (μ := volume)
  have hint_F : Integrable (𝓕 gC) := by
    have hF : 𝓕 gC = ⇑(𝓕 gS : SchwartzMap ℝ ℂ) := by
      rw [← hgS, SchwartzMap.fourier_coe]
    rw [hF]; exact (𝓕 gS : SchwartzMap ℝ ℂ).integrable (μ := volume)
  have hinv := Continuous.fourierInv_fourier_eq (f := gC) hcontC hint_g hint_F
  have hx : 𝓕⁻ (𝓕 gC) x = (g x : ℂ) := by
    simpa [gC] using congrFun hinv x
  rw [← hx, fourierInv_eq]
  let H : ℝ → ℂ := fun v => Complex.exp (2 * π * Complex.I * (v : ℂ) * x) * 𝓕 gC v
  have hRH : (∫ v : ℝ, 𝐞 (inner ℝ v x) • 𝓕 gC v) = ∫ v : ℝ, H v := by
    apply integral_congr_ae
    filter_upwards with v
    simp only [H, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, RCLike.inner_apply,
      starRingEnd_apply, star_trivial]
    congr 2
    push_cast
    ring
  rw [hRH]
  have hcomp_smul := MeasureTheory.Measure.integral_comp_smul volume H (-(1 / (2 * π)) : ℝ)
  have h2 : (∫ v : ℝ, H v) = ((1 / (2 * π) : ℝ) : ℂ) * ∫ t : ℝ, H (-(1 / (2 * π)) • t) := by
    rw [hcomp_smul, Module.finrank_self, pow_one]
    have hval : |((-(1 / (2 * π)) : ℝ))⁻¹| = 2 * π := by
      rw [one_div, inv_neg, inv_inv, abs_neg, abs_of_pos (by positivity)]
    rw [hval]
    simp only [Complex.real_smul]
    push_cast
    have hπ : (2 * π : ℂ) ≠ 0 := by
      have : (2 * π : ℝ) ≠ 0 := by positivity
      exact_mod_cast this
    field_simp
  rw [h2]
  have hH : ∀ t : ℝ, H (-(1 / (2 * π)) • t) =
      Complex.exp (-Complex.I * x * t) * fhat g (t : ℂ) := by
    intro t
    simp only [H, smul_eq_mul]
    change Complex.exp (2 * π * Complex.I * ((-(1 / (2 * π)) * t : ℝ) : ℂ) * x) *
        𝓕 (fun x : ℝ => (g x : ℂ)) (-(1 / (2 * π)) * t) =
      Complex.exp (-Complex.I * x * t) * fhat g (t : ℂ)
    rw [fhat_eq_fourier]
    have harg : (-(1 / (2 * π)) * t : ℝ) = -(t / (2 * π)) := by ring
    rw [harg]
    congr 1
    congr 1
    push_cast
    field_simp
  simp_rw [hH]
  congr 1
  push_cast
  ring

/-- Integrability of `fhat g` for `g ∈ C_c^∞`. -/
lemma integrable_fhat {g : ℝ → ℝ} (hcont : Continuous g) (hcd : ContDiff ℝ ∞ g)
    (hcomp : HasCompactSupport g) : Integrable (fun t : ℝ => fhat g (t : ℂ)) := by
  let gC : ℝ → ℂ := fun x => (g x : ℂ)
  have hcompC : HasCompactSupport gC := hcomp.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  have hcdC : ContDiff ℝ ∞ gC := Complex.ofRealCLM.contDiff.comp hcd
  let gS : SchwartzMap ℝ ℂ := hcompC.toSchwartzMap hcdC
  have hgS : ⇑gS = gC := rfl
  have hint_F : Integrable (𝓕 gC) := by
    have hF : 𝓕 gC = ⇑(𝓕 gS : SchwartzMap ℝ ℂ) := by
      rw [← hgS, SchwartzMap.fourier_coe]
    rw [hF]; exact (𝓕 gS : SchwartzMap ℝ ℂ).integrable (μ := volume)
  have hR : (-(1 / (2 * π)) : ℝ) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have h1 : Integrable (fun t : ℝ => 𝓕 gC ((-(1 / (2 * π)) : ℝ) * t)) :=
    hint_F.comp_mul_left' hR
  refine h1.congr ?_
  filter_upwards with t
  change 𝓕 (fun x : ℝ => (g x : ℂ)) (-(1 / (2 * π)) * t) = fhat g (t : ℂ)
  rw [fhat_eq_fourier]
  congr 1
  ring

/-- Cosine Fourier inversion for even real `g ∈ C_c^∞`:
`(1/2π) ∫ t, ĝ(t) cos(t x) dt = g x`. -/
theorem fourier_inversion_cos {g : ℝ → ℝ} (hcont : Continuous g) (hcd : ContDiff ℝ ∞ g)
    (hcomp : HasCompactSupport g) (heven : Function.Even g) (x : ℝ) :
    (1 / (2 * π)) * ∫ t : ℝ, (fhat g (t : ℂ)).re * Real.cos (t * x) = g x := by
  have hc := fourier_inversion_complex hcont hcd hcomp x
  have hint := integrable_fhat hcont hcd hcomp
  have hint2 : Integrable (fun t : ℝ => Complex.exp (-Complex.I * x * t) * fhat g (t : ℂ)) := by
    refine hint.mono ?_ ?_
    · exact ((by fun_prop : Continuous fun t : ℝ => Complex.exp (-Complex.I * x * t))).aestronglyMeasurable.mul hint.aestronglyMeasurable
    · filter_upwards with t
      rw [norm_mul]
      have hexp : (-Complex.I * x * t : ℂ) = (-(x * t) : ℝ) * Complex.I := by push_cast; ring
      rw [hexp, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hre := congrArg Complex.re hc
  rw [Complex.ofReal_re] at hre
  have h1 : ((1 / (2 * π) : ℂ) * ∫ t : ℝ, Complex.exp (-Complex.I * x * t) * fhat g (t : ℂ)).re
      = (1 / (2 * π)) * ∫ t : ℝ, (fhat g (t : ℂ)).re * Real.cos (t * x) := by
    have hc' : (1 / (2 * π) : ℂ) = ((1 / (2 * π) : ℝ) : ℂ) := by push_cast; ring
    rw [hc', Complex.re_ofReal_mul]
    congr 1
    have hRe : (∫ t : ℝ, Complex.exp (-Complex.I * x * t) * fhat g (t : ℂ)).re
        = ∫ t : ℝ, (Complex.exp (-Complex.I * x * t) * fhat g (t : ℂ)).re :=
      (integral_re hint2).symm
    rw [hRe]
    apply integral_congr_ae
    filter_upwards with t
    have him := fhat_im_eq_zero heven t
    have hexp : (-Complex.I * x * t : ℂ) = (-(x * t) : ℝ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    simp only [him, mul_zero, sub_zero]
    rw [Real.cos_neg]
    ring
  rw [h1] at hre
  exact hre

/-- Special case `x = 0`: `(1/2π) ∫ t, ĝ(t) dt = g(0)`. -/
theorem fourier_inversion_cos_zero {g : ℝ → ℝ} (hcont : Continuous g) (hcd : ContDiff ℝ ∞ g)
    (hcomp : HasCompactSupport g) (heven : Function.Even g) :
    (1 / (2 * π)) * ∫ t : ℝ, (fhat g (t : ℂ)).re = g 0 := by
  simpa using fourier_inversion_cos hcont hcd hcomp heven 0




lemma exp_neg_deriv (z : ℝ) : deriv (fun z : ℝ => Real.exp (-z)) z = -Real.exp (-z) := by
  have h : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-z)) z := by
    have h : HasDerivAt (fun z : ℝ => -z) (-1) z := (hasDerivAt_id z).neg
    have h2 := h.exp
    convert h2 using 1
    ring
  exact h.deriv

lemma exp_neg_sub_exp_neg_abs_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-y) - Real.exp (-x)| ≤ |y - x| := by
  have hdiff : ∀ z ∈ Set.Ici (0:ℝ), DifferentiableAt ℝ (fun z : ℝ => Real.exp (-z)) z := by
    intro z hz
    have h : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-z)) z := by
      have h : HasDerivAt (fun z : ℝ => -z) (-1) z := (hasDerivAt_id z).neg
      have h2 := h.exp
      convert h2 using 1
      ring
    exact h.differentiableAt
  have hbound : ∀ z ∈ Set.Ici (0:ℝ), ‖deriv (fun z : ℝ => Real.exp (-z)) z‖ ≤ (1:ℝ) := by
    intro z hz
    rw [exp_neg_deriv]
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ici.mp hz])
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun z : ℝ => Real.exp (-z))
    (s := Set.Ici (0:ℝ)) (C := (1:ℝ)) hdiff hbound (convex_Ici 0) hx hy
  simpa [Real.norm_eq_abs] using h

lemma one_sub_cos_le_sq_div_two (y : ℝ) : 1 - Real.cos y ≤ y^2 / 2 := by
  have h : 1 - Real.cos y = 2 * (Real.sin (y/2))^2 := by
    have h2 : Real.cos (y/2)^2 + Real.sin (y/2)^2 = 1 := Real.cos_sq_add_sin_sq (y/2)
    have h3 := Real.cos_two_mul (y/2)
    rw [show 2 * (y/2) = y by ring] at h3
    nlinarith [h3, h2]
  rw [h]
  have hsin : |Real.sin (y/2)| ≤ |y/2| := Real.abs_sin_le_abs
  have hsq : (Real.sin (y/2))^2 ≤ (y/2)^2 := by
    have := sq_le_sq.mpr hsin
    simpa [sq_abs] using this
  nlinarith [hsq]

lemma one_sub_exp_neg_ge {x : ℝ} (hx : 0 ≤ x) : 2*x/(1+2*x) ≤ 1 - Real.exp (-2*x) := by
  have h1 : 1 + 2*x ≤ Real.exp (2*x) := by
    simpa [add_comm] using Real.add_one_le_exp (2*x)
  have hpos : 0 < 1 + 2*x := by linarith
  have h2 : Real.exp (-2*x) ≤ 1 / (1 + 2*x) := by
    rw [show (-2*x : ℝ) = -(2*x) by ring, Real.exp_neg]
    simpa only [one_div] using inv_anti₀ hpos h1
  have h3 : 1 - 1/(1+2*x) = 2*x/(1+2*x) := by
    field_simp
    ring
  linarith

lemma K_abs_le (t x : ℝ) (hx : 0 < x) :
    |2 * (Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)) / (1 - Real.exp (-2*x))|
      ≤ 100 * (1 + t^2) * Real.exp (-x/2) := by
  have hexp_pos : 0 < Real.exp (-x/2) := Real.exp_pos _
  have hden_pos : 0 < 1 - Real.exp (-2*x) := by
    have := one_sub_exp_neg_ge (x := x) hx.le
    have : 0 < 2*x/(1+2*x) := by positivity
    linarith
  have hnum : |Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)|
      ≤ (3/2)*x + t^2 * x^2 := by
    calc |Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)|
        = |(Real.exp (-2*x) - Real.exp (-x/2)) + Real.exp (-x/2) * (1 - Real.cos (t*x))| := by
            congr 1; ring
      _ ≤ |Real.exp (-2*x) - Real.exp (-x/2)| + |Real.exp (-x/2) * (1 - Real.cos (t*x))| := abs_add_le _ _
      _ ≤ (3/2)*x + t^2 * x^2 := by
          have h1 : |Real.exp (-2*x) - Real.exp (-x/2)| ≤ (3/2)*x := by
            have h := exp_neg_sub_exp_neg_abs_le (x := x/2) (y := 2*x) (by positivity) (by positivity)
            have h2 : 2*x - x/2 = (3/2)*x := by ring
            rw [h2, abs_of_nonneg (by positivity : (0:ℝ) ≤ (3/2)*x)] at h
            convert h using 2 <;> ring
          have h2 : |Real.exp (-x/2) * (1 - Real.cos (t*x))| ≤ t^2 * x^2 := by
            rw [abs_mul, abs_of_pos hexp_pos]
            have hcos : 0 ≤ 1 - Real.cos (t*x) := by linarith [Real.cos_le_one (t*x)]
            rw [abs_of_nonneg hcos]
            have hle := one_sub_cos_le_sq_div_two (t*x)
            have hexp_le : Real.exp (-x/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have hml := mul_le_mul hexp_le hle (by linarith [Real.cos_le_one (t*x)])
              (by norm_num : (0:ℝ) ≤ 1)
            nlinarith
          linarith
  have hdenge : 2 * |Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)| / (1 - Real.exp (-2*x))
      = 2 * (|Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)| / (1 - Real.exp (-2*x))) := by ring
  rw [abs_div, abs_mul, abs_of_pos hden_pos, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  by_cases hx1 : x ≤ 1
  · have hden_ge : (2/3)*x ≤ 1 - Real.exp (-2*x) := by
      have h := one_sub_exp_neg_ge hx.le
      have : (2/3)*x ≤ 2*x/(1+2*x) := by
        rw [le_div_iff₀ (by positivity : (0:ℝ) < 1+2*x)]
        nlinarith
      linarith
    have hcore : 2 * |Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)| / (1 - Real.exp (-2*x))
        ≤ (3/2) * (3 + 2*t^2) := by
      rw [div_le_iff₀ hden_pos]
      have hb : 2 * |Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)| ≤ 3*x + 2*t^2*x^2 := by
        linarith
      calc 2 * |Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)|
          ≤ 3*x + 2*t^2*x^2 := hb
        _ = x * (3 + 2*t^2*x) := by ring
        _ ≤ x * (3 + 2*t^2) := by
            apply mul_le_mul_of_nonneg_left _ hx.le
            nlinarith [sq_nonneg t, hx1]
        _ ≤ ((3/2)*(3+2*t^2)) * (1 - Real.exp (-2*x)) := by
            have hpos : 0 ≤ (3/2)*(3+2*t^2) := by positivity
            have h := mul_le_mul_of_nonneg_left hden_ge hpos
            nlinarith [h]
    have hexp_ge : (1/2:ℝ) ≤ Real.exp (-x/2) := by
      have h : Real.exp (-1/2) ≤ Real.exp (-x/2) := by
        apply Real.exp_le_exp.mpr; linarith
      have h2 : (1/2:ℝ) ≤ Real.exp (-1/2) := by
        have h3 := Real.add_one_le_exp (-(1/2))
        linarith
      linarith
    calc 2 * |Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)| / (1 - Real.exp (-2*x))
        ≤ (3/2) * (3 + 2*t^2) := hcore
      _ ≤ 100 * (1 + t^2) * Real.exp (-x/2) := by
          have ht : 0 ≤ t^2 := sq_nonneg t
          nlinarith
  · push Not at hx1
    have hden_ge : (1/2:ℝ) ≤ 1 - Real.exp (-2*x) := by
      have h1 : Real.exp (-2*x) ≤ Real.exp (-2) := by
        apply Real.exp_le_exp.mpr; linarith
      have h2 : Real.exp (-2) ≤ 1/2 := by
        have h3 : (2:ℝ) ≤ Real.exp 2 := by
          have := Real.add_one_le_exp (2:ℝ); linarith
        rw [show (-2:ℝ) = -(2:ℝ) by norm_num, Real.exp_neg]
        have h4 := inv_anti₀ (by norm_num : (0:ℝ) < 2) h3
        simpa [one_div] using h4
      linarith
    have hnum2 : |Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)| ≤ 2 * Real.exp (-x/2) := by
      calc |Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)|
          ≤ |Real.exp (-2*x)| + |Real.exp (-x/2) * Real.cos (t*x)| := abs_sub _ _
        _ ≤ Real.exp (-x/2) + Real.exp (-x/2) := by
            have h1 : |Real.exp (-2*x)| = Real.exp (-2*x) := abs_of_pos (Real.exp_pos _)
            have h2 : |Real.exp (-x/2) * Real.cos (t*x)| = Real.exp (-x/2) * |Real.cos (t*x)| := by
              rw [abs_mul, abs_of_pos hexp_pos]
            rw [h1, h2]
            have hcosle : |Real.cos (t*x)| ≤ 1 := Real.abs_cos_le_one (t*x)
            have hexp_le : Real.exp (-2*x) ≤ Real.exp (-x/2) := by
              apply Real.exp_le_exp.mpr; linarith
            nlinarith [mul_le_mul_of_nonneg_left hcosle hexp_pos.le]
        _ = 2 * Real.exp (-x/2) := by ring
    have hcore : 2 * |Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)| / (1 - Real.exp (-2*x))
        ≤ 8 * Real.exp (-x/2) := by
      rw [div_le_iff₀ hden_pos]
      nlinarith [hnum2, hexp_pos, hden_ge]
    calc 2 * |Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)| / (1 - Real.exp (-2*x))
        ≤ 8 * Real.exp (-x/2) := hcore
      _ ≤ 100 * (1 + t^2) * Real.exp (-x/2) := by
          have ht : 0 ≤ t^2 := sq_nonneg t
          nlinarith [hexp_pos]



/-- The archimedean kernel `2(e^{-2x} - e^{-x/2} cos(tx))/(1 - e^{-2x})` of (4.5). -/
noncomputable def archK (t x : ℝ) : ℝ :=
  2 * (Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)) / (1 - Real.exp (-2*x))

/-- The Gauss integral representation of the digamma function along `Re s = 1/4`
(the identity (4.5) of the note), including integrability of the kernel. -/
def GaussDigammaIntegral : Prop :=
  ∀ t : ℝ, Integrable (fun x : ℝ => archK t x) (volume.restrict (Set.Ioi (0:ℝ))) ∧
    (Complex.digamma (1/4 + (t/2 : ℂ) * Complex.I)).re =
      -Real.eulerMascheroniConstant + ∫ x : ℝ in Set.Ioi (0:ℝ), archK t x

lemma archK_eq (t x : ℝ) :
    archK t x = 2 * (Real.exp (-2*x) - Real.exp (-x/2) * Real.cos (t*x)) / (1 - Real.exp (-2*x)) := rfl

lemma archK_abs_le (t x : ℝ) (hx : 0 < x) :
    |archK t x| ≤ 100 * (1 + t^2) * Real.exp (-x/2) :=
  K_abs_le t x hx

/-- `(1+t^2) ‖fhat g t‖` is integrable for `g ∈ C_c^∞`. -/
lemma integrable_fhat_norm_pow2 {g : ℝ → ℝ} (hcont : Continuous g) (hcd : ContDiff ℝ ∞ g)
    (hcomp : HasCompactSupport g) :
    Integrable (fun t : ℝ => (1 + t^2) * ‖fhat g (t : ℂ)‖) := by
  let gC : ℝ → ℂ := fun x => (g x : ℂ)
  have hcompC : HasCompactSupport gC := hcomp.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  have hcdC : ContDiff ℝ ∞ gC := Complex.ofRealCLM.contDiff.comp hcd
  let gS : SchwartzMap ℝ ℂ := hcompC.toSchwartzMap hcdC
  have hgS : ⇑gS = gC := rfl
  have hint_F : Integrable (𝓕 gC) := by
    have hF : 𝓕 gC = ⇑(𝓕 gS : SchwartzMap ℝ ℂ) := by
      rw [← hgS, SchwartzMap.fourier_coe]
    rw [hF]; exact (𝓕 gS : SchwartzMap ℝ ℂ).integrable (μ := volume)
  have hF2 : Integrable (fun v : ℝ => ‖v‖^2 * ‖𝓕 gC v‖) := by
    have h := (𝓕 gS : SchwartzMap ℝ ℂ).integrable_pow_mul (μ := volume) 2
    refine h.congr ?_
    filter_upwards with v
    rw [SchwartzMap.fourier_coe, hgS]
  let c : ℝ := -(1 / (2 * π))
  have hc : c ≠ 0 := neg_ne_zero.mpr (by positivity)
  have h1 : Integrable (fun t : ℝ => ‖c * t‖^2 * ‖𝓕 gC (c * t)‖) := hF2.comp_mul_left' hc
  have h2 : Integrable (fun t : ℝ => ‖𝓕 gC (c * t)‖) := hint_F.norm.comp_mul_left' hc
  have hcomb : Integrable (fun t : ℝ => ‖𝓕 gC (c * t)‖ + (1 / c^2) * (‖c * t‖^2 * ‖𝓕 gC (c * t)‖)) :=
    h2.add (h1.const_mul (1 / c^2))
  refine hcomb.congr ?_
  filter_upwards with t
  have hft : fhat g (t : ℂ) = 𝓕 gC (c * t) := by
    rw [fhat_eq_fourier]
    change 𝓕 gC (-(t / (2 * π))) = 𝓕 gC (c * t)
    congr 1
    simp only [c]
    ring
  rw [hft]
  have hc2 : c^2 ≠ 0 := pow_ne_zero 2 hc
  have ht2 : ‖c * t‖^2 = c^2 * t^2 := by
    rw [norm_mul, Real.norm_eq_abs, mul_pow, sq_abs, Real.norm_eq_abs, sq_abs]
  rw [ht2]
  field_simp [hc2]

end Arch


open Real MeasureTheory Filter
open scoped Topology FourierTransform ContDiff

set_option maxHeartbeats 800000

noncomputable section

namespace WeilArch

open WeilEF Arch

/-- If `f` is supported in `[-L,L]`, then `g = f * f` is supported in `[-2L,2L]`. -/
lemma convSelf_support {f : ℝ → ℝ} {L : ℝ} (hsupp : ∀ u : ℝ, L < |u| → f u = 0)
    {u : ℝ} (hu : 2 * L < |u|) : WeilEF.convSelf f u = 0 := by
  simp only [WeilEF.convSelf]
  have hzero : (fun x : ℝ => f x * f (u - x)) = fun _ => 0 := by
    ext x
    by_cases hx : |x| ≤ L
    · have hux : L < |u - x| := by
        have h1 : |u| ≤ |x| + |u - x| := by
          calc |u| = |x + (u - x)| := by ring_nf
            _ ≤ |x| + |u - x| := abs_add_le _ _
        linarith
      rw [hsupp (u - x) hux, mul_zero]
    · rw [hsupp x (not_le.mp hx), zero_mul]
  simp [hzero]

lemma fhat_arch_eq_weil (f : ℝ → ℝ) (z : ℂ) :
    Arch.fhat f z = WeilEF.fhat f z := rfl

/-- The cosine transform appearing in `archIntegral` is the real part of `fhat`. -/
lemma cosine_transform_eq_re_fhat {g : ℝ → ℝ} (hg : EvenRealTest g) (t : ℝ) :
    (∫ u : ℝ, g u * Real.cos (t * u)) = (Arch.fhat g (t : ℂ)).re := by
  have h := Arch.fhat_eq_cos hg.continuous hg.compact_support hg.even t
  have hreal : Integrable (fun u : ℝ => g u * Real.cos (t * u)) := by
    refine hg.integrable.mul_bdd (c := 1) (by fun_prop : Continuous fun u : ℝ => Real.cos (t * u)).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hcomplex : Integrable (fun u : ℝ => ((g u * Real.cos (t * u) : ℝ) : ℂ)) := hreal.ofReal
  have hre := Complex.reCLM.integral_comp_comm hcomplex
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  have hcongr : (∫ u : ℝ, (g u : ℂ) * (Real.cos (t * u) : ℂ)) =
      ∫ u : ℝ, ((g u * Real.cos (t * u) : ℝ) : ℂ) := by
    apply integral_congr_ae
    filter_upwards with u
    push_cast
    ring
  rw [h, hcongr, hre]

/-- Integrability of the cosine transform `t ↦ ∫ g(u) cos(tu) du`. -/
lemma integrable_cosine_transform {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Integrable (fun t : ℝ => ∫ u : ℝ, g u * Real.cos (t * u)) := by
  have hf : Integrable (fun t : ℝ => Arch.fhat g (t : ℂ)) :=
    Arch.integrable_fhat hg.continuous hg.contDiff hg.compact_support
  have hre : Integrable (fun t : ℝ => (Arch.fhat g (t : ℂ)).re) :=
    Complex.reCLM.integrable_comp hf
  refine hre.congr ?_
  filter_upwards with t
  exact (cosine_transform_eq_re_fhat hg t).symm

/-- The Gauss representation of the digamma function in real-part form (4.5).
Integrability of `archK t` on `(0,∞)` is proved unconditionally in `integrable_archK`,
so it is not included in this hypothesis. -/
def GaussDigamma : Prop :=
  ∀ t : ℝ,
    (Complex.digamma (1 / 4 + (t / 2 : ℂ) * Complex.I)).re =
      -Real.eulerMascheroniConstant +
        ∫ x : ℝ in Set.Ioi (0 : ℝ), Arch.archK t x

/-- Convert the `digamma` argument to the one in `archIntegral`. -/
lemma digamma_repr_of_gauss (hG : GaussDigamma) (t : ℝ) :
    (Complex.digamma (1 / 4 + Complex.I * (t : ℂ) / 2)).re =
      -Real.eulerMascheroniConstant +
        ∫ x : ℝ in Set.Ioi (0 : ℝ), Arch.archK t x := by
  have h := hG t
  have harg : (1 / 4 + (t / 2 : ℂ) * Complex.I) =
      (1 / 4 + Complex.I * (t : ℂ) / 2) := by
    ring
  rwa [harg] at h



/-- Positivity of `1 - exp(-2x)` for `x > 0`. -/
lemma den_pos {x : ℝ} (hx : 0 < x) : 0 < 1 - Real.exp (-2 * x) := by
  have h := Arch.one_sub_exp_neg_ge hx.le
  have h2 : 0 < 2 * x / (1 + 2 * x) := by positivity
  linarith

/-- The archimedean kernel as a difference of a constant and a cosine term in `t`. -/
lemma archK_eq_sub (t x : ℝ) (hx : 0 < x) :
    Arch.archK t x =
      (2 * Real.exp (-2 * x) / (1 - Real.exp (-2 * x))) -
      (2 * Real.exp (-x / 2) / (1 - Real.exp (-2 * x))) * Real.cos (t * x) := by
  have hden : 1 - Real.exp (-2 * x) ≠ 0 := (ne_of_gt (den_pos hx))
  simp only [Arch.archK]
  field_simp [hden]


lemma continuous_fhat_real {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Continuous (fun t : ℝ => Arch.fhat g (t : ℂ)) := by
  let F : ℝ → ℝ → ℂ := fun t u => (g u : ℂ) * Complex.exp (Complex.I * (t : ℂ) * u)
  have hF : Continuous (fun t : ℝ => ∫ u : ℝ, F t u) := by
    refine continuous_of_dominated (bound := fun u : ℝ => ‖g u‖) ?_ ?_ hg.integrable.norm ?_
    · intro t
      have hcont_u : Continuous fun u : ℝ => F t u := by
        simp only [F]
        exact (Complex.continuous_ofReal.comp hg.continuous).mul (by fun_prop)
      exact hcont_u.aestronglyMeasurable
    · intro t
      filter_upwards with u
      have hexp : Complex.I * (t : ℂ) * u = ((t * u : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      simp only [F, norm_mul, Complex.norm_real, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact le_rfl
    · filter_upwards with u
      simp only [F]
      exact continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))
  refine hF.congr ?_
  intro t
  simp only [F, Arch.fhat]

lemma continuous_phi {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Continuous (fun t : ℝ => (Arch.fhat g (t : ℂ)).re) :=
  Complex.continuous_re.comp (continuous_fhat_real hg)

lemma continuousOn_archK :
    ContinuousOn (fun p : ℝ × ℝ => Arch.archK p.1 p.2)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  intro p hp
  have hx : 0 < p.2 := hp.2
  have hnum : ContinuousAt
      (fun q : ℝ × ℝ => 2 * (Real.exp (-2 * q.2) - Real.exp (-q.2 / 2) * Real.cos (q.1 * q.2))) p := by
    fun_prop
  have hden : ContinuousAt (fun q : ℝ × ℝ => 1 - Real.exp (-2 * q.2)) p := by
    fun_prop
  have hdiv : ContinuousAt (fun q : ℝ × ℝ =>
      2 * (Real.exp (-2 * q.2) - Real.exp (-q.2 / 2) * Real.cos (q.1 * q.2)) /
        (1 - Real.exp (-2 * q.2))) p :=
    hnum.div hden (ne_of_gt (den_pos hx))
  simpa only [Arch.archK] using hdiv.continuousWithinAt


/-- Joint integrability of the `t`- and `x`-integrand in (4.6). -/
lemma integrable_archK_mul_phi {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Integrable (Function.uncurry fun (t : ℝ) (x : ℝ) =>
        (Arch.fhat g (t : ℂ)).re * Arch.archK t x)
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
  have hprod_eq : (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) =
      ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
        (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
    simpa using (Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (s := Set.univ) (t := Set.Ioi (0 : ℝ)))
  rw [hprod_eq]
  have hS : MeasurableSet ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ioi
  have ht : Integrable (fun t : ℝ => (1 + t ^ 2) * ‖Arch.fhat g (t : ℂ)‖) volume :=
    Arch.integrable_fhat_norm_pow2 hg.continuous hg.contDiff hg.compact_support
  have hx : Integrable (fun x : ℝ => Real.exp (-x / 2)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h := exp_neg_integrableOn_Ioi (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num)
    refine h.congr ?_
    filter_upwards with x
    congr 1
    ring
  have hbound0 : Integrable (fun p : ℝ × ℝ =>
      ((1 + p.1 ^ 2) * ‖Arch.fhat g (p.1 : ℂ)‖) * Real.exp (-p.2 / 2))
      ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))) := by
    rw [← hprod_eq]
    exact ht.mul_prod hx
  have hbound : Integrable (fun p : ℝ × ℝ =>
      100 * (((1 + p.1 ^ 2) * ‖Arch.fhat g (p.1 : ℂ)‖) * Real.exp (-p.2 / 2)))
      ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))) :=
    hbound0.const_mul 100
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun (t : ℝ) (x : ℝ) => (Arch.fhat g (t : ℂ)).re * Arch.archK t x)
      ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ hS
    exact ((continuous_phi hg).comp continuous_fst).continuousOn.mul continuousOn_archK
  refine Integrable.mono' hbound hmeas ?_
  filter_upwards [ae_restrict_mem hS] with p hp
  have hxpos : 0 < p.2 := hp.2
  have hphi_le : |(Arch.fhat g (p.1 : ℂ)).re| ≤ ‖Arch.fhat g (p.1 : ℂ)‖ :=
    Complex.abs_re_le_norm _
  have harch := Arch.archK_abs_le p.1 p.2 hxpos
  change ‖(Arch.fhat g (p.1 : ℂ)).re * Arch.archK p.1 p.2‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |(Arch.fhat g (p.1 : ℂ)).re| * |Arch.archK p.1 p.2|
        ≤ ‖Arch.fhat g (p.1 : ℂ)‖ * (100 * (1 + p.1 ^ 2) * Real.exp (-p.2 / 2)) :=
          mul_le_mul hphi_le harch (abs_nonneg _) (norm_nonneg _)
    _ = 100 * (((1 + p.1 ^ 2) * ‖Arch.fhat g (p.1 : ℂ)‖) * Real.exp (-p.2 / 2)) := by
          ring


/-- The `t`-integration in (4.6): the Fourier inversion formula evaluates the inner
integral to `2π` times the `x`-space kernel. -/
lemma integral_cosine_mul_archK {g : ℝ → ℝ} (hg : EvenRealTest g) {x : ℝ} (hx : 0 < x) :
    ∫ t : ℝ, (∫ u : ℝ, g u * Real.cos (t * u)) * Arch.archK t x =
      2 * Real.pi *
        (2 * (Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x) /
          (1 - Real.exp (-2 * x))) := by
  let phi : ℝ → ℝ := fun t => ∫ u : ℝ, g u * Real.cos (t * u)
  let A : ℝ := 2 * Real.exp (-2 * x) / (1 - Real.exp (-2 * x))
  let B : ℝ := 2 * Real.exp (-x / 2) / (1 - Real.exp (-2 * x))
  have hphi_int : Integrable phi := integrable_cosine_transform hg
  have hphi_cos_int : Integrable (fun t : ℝ => phi t * Real.cos (t * x)) := by
    refine hphi_int.mul_bdd (c := 1)
      (by fun_prop : Continuous fun t : ℝ => Real.cos (t * x)).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hphi_eq_fhat : phi = fun t : ℝ => (Arch.fhat g (t : ℂ)).re := by
    ext t
    exact cosine_transform_eq_re_fhat hg t
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hzero := Arch.fourier_inversion_cos_zero hg.continuous hg.contDiff hg.compact_support hg.even
  have hcos := Arch.fourier_inversion_cos hg.continuous hg.contDiff hg.compact_support hg.even x
  have hcancel : ∀ y : ℝ, (2 * Real.pi) * ((1 / (2 * Real.pi)) * y) = y := by
    intro y
    have h : (2 * Real.pi) * (1 / (2 * Real.pi)) = 1 := by
      field_simp [h2pi]
    rw [← mul_assoc, h, one_mul]
  have hint_phi : ∫ t : ℝ, phi t = 2 * Real.pi * g 0 := by
    rw [hphi_eq_fhat]
    calc
      ∫ t : ℝ, (Arch.fhat g (t : ℂ)).re =
          (2 * Real.pi) * ((1 / (2 * Real.pi)) *
            ∫ t : ℝ, (Arch.fhat g (t : ℂ)).re) := (hcancel _).symm
      _ = 2 * Real.pi * g 0 := by rw [hzero]
  have hint_cos : ∫ t : ℝ, phi t * Real.cos (t * x) = 2 * Real.pi * g x := by
    rw [hphi_eq_fhat]
    calc
      ∫ t : ℝ, (Arch.fhat g (t : ℂ)).re * Real.cos (t * x) =
          (2 * Real.pi) * ((1 / (2 * Real.pi)) *
            ∫ t : ℝ, (Arch.fhat g (t : ℂ)).re * Real.cos (t * x)) := (hcancel _).symm
      _ = 2 * Real.pi * g x := by rw [hcos]
  have hden : 1 - Real.exp (-2 * x) ≠ 0 := ne_of_gt (den_pos hx)
  have hK_eq : (fun t : ℝ => phi t * Arch.archK t x) =
      fun t : ℝ => A * phi t - B * (phi t * Real.cos (t * x)) := by
    ext t
    simp only [A, B]
    rw [archK_eq_sub t x hx]
    ring
  have hsub : ∫ t : ℝ, phi t * Arch.archK t x =
      ∫ t : ℝ, (A * phi t - B * (phi t * Real.cos (t * x))) := by
    rw [hK_eq]
  rw [hsub]
  rw [integral_sub (hphi_int.const_mul A) (hphi_cos_int.const_mul B)]
  rw [integral_const_mul, integral_const_mul]
  rw [hint_phi, hint_cos]
  simp only [A, B]
  field_simp [hden]

/-- Fubini and Fourier inversion evaluate the double archimedean integral (4.6). -/
lemma integral_archK_swap {g : ℝ → ℝ} (hg : EvenRealTest g) :
    ∫ t : ℝ, (Arch.fhat g (t : ℂ)).re *
        (∫ x : ℝ in Set.Ioi (0 : ℝ), Arch.archK t x)
      = 2 * Real.pi * ∫ x : ℝ in Set.Ioi (0 : ℝ),
          2 * (Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x) /
            (1 - Real.exp (-2 * x)) := by
  have hjoint := integrable_archK_mul_phi hg
  have hswap := integral_integral_swap (μ := volume)
    (ν := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))
    (f := fun (t : ℝ) (x : ℝ) => (Arch.fhat g (t : ℂ)).re * Arch.archK t x) hjoint
  calc
    ∫ t : ℝ, (Arch.fhat g (t : ℂ)).re *
        (∫ x : ℝ in Set.Ioi (0 : ℝ), Arch.archK t x)
        = ∫ t : ℝ, ∫ x : ℝ in Set.Ioi (0 : ℝ),
            (Arch.fhat g (t : ℂ)).re * Arch.archK t x := by
          apply integral_congr_ae
          filter_upwards with t
          rw [integral_const_mul]
    _ = ∫ x : ℝ in Set.Ioi (0 : ℝ), ∫ t : ℝ,
          (Arch.fhat g (t : ℂ)).re * Arch.archK t x := hswap
    _ = ∫ x : ℝ in Set.Ioi (0 : ℝ), 2 * Real.pi *
          (2 * (Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x) /
            (1 - Real.exp (-2 * x))) := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hxpos : 0 < x := hx
          rw [← integral_cosine_mul_archK hg hxpos]
          apply integral_congr_ae
          filter_upwards with t
          rw [cosine_transform_eq_re_fhat hg t]
    _ = 2 * Real.pi * ∫ x : ℝ in Set.Ioi (0 : ℝ),
          2 * (Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x) /
            (1 - Real.exp (-2 * x)) := by
          rw [integral_const_mul]


/-- The `x`-space integrand on the right of (4.3). -/
noncomputable def archXKernel (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * (Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x) /
    (1 - Real.exp (-2 * x))

lemma integrable_exp_neg_half :
    Integrable (fun x : ℝ => Real.exp (-x / 2)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have h := exp_neg_integrableOn_Ioi (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num)
  refine h.congr ?_
  filter_upwards with x
  congr 1
  ring

/-- Integrability of the kernel `archK t` on `(0,∞)`, unconditionally. -/
lemma integrable_archK (t : ℝ) :
    Integrable (fun x : ℝ => Arch.archK t x) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hbound : Integrable (fun x : ℝ => 100 * (1 + t ^ 2) * Real.exp (-x / 2))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    integrable_exp_neg_half.const_mul _
  have hmeas : AEStronglyMeasurable (fun x : ℝ => Arch.archK t x)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro x hx
    have hxpos : 0 < x := hx
    have hnum : ContinuousAt
        (fun y : ℝ => 2 * (Real.exp (-2 * y) - Real.exp (-y / 2) * Real.cos (t * y))) x := by
      fun_prop
    have hden : ContinuousAt (fun y : ℝ => 1 - Real.exp (-2 * y)) x := by fun_prop
    have hdiv : ContinuousAt (fun y : ℝ =>
        2 * (Real.exp (-2 * y) - Real.exp (-y / 2) * Real.cos (t * y)) /
          (1 - Real.exp (-2 * y))) x :=
      hnum.div hden (ne_of_gt (den_pos hxpos))
    simpa only [Arch.archK] using hdiv.continuousWithinAt
  refine hbound.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs]
  exact Arch.archK_abs_le t x hx

lemma gaussDigamma_iff_arch : GaussDigamma ↔ Arch.GaussDigammaIntegral := by
  constructor
  · intro h t
    exact ⟨integrable_archK t, h t⟩
  · intro h t
    exact (h t).2


lemma continuousOn_archXKernel {g : ℝ → ℝ} (hg : Continuous g) :
    ContinuousOn (fun x : ℝ => archXKernel g x) (Set.Ioi (0 : ℝ)) := by
  intro x hx
  have hxpos : 0 < x := hx
  have hexp1 : ContinuousAt (fun y : ℝ => Real.exp (-2 * y)) x :=
    (by fun_prop : Continuous fun y : ℝ => Real.exp (-2 * y)).continuousAt
  have hexp2 : ContinuousAt (fun y : ℝ => Real.exp (-y / 2)) x :=
    (by fun_prop : Continuous fun y : ℝ => Real.exp (-y / 2)).continuousAt
  have hg_at : ContinuousAt g x := hg.continuousAt
  have hnum : ContinuousAt
      (fun y : ℝ => 2 * (Real.exp (-2 * y) * g 0 - Real.exp (-y / 2) * g y)) x := by
    exact continuousAt_const.mul
      ((hexp1.mul continuousAt_const).sub (hexp2.mul hg_at))
  have hden : ContinuousAt (fun y : ℝ => 1 - Real.exp (-2 * y)) x :=
    continuousAt_const.sub hexp1
  have hdiv : ContinuousAt (fun y : ℝ =>
      2 * (Real.exp (-2 * y) * g 0 - Real.exp (-y / 2) * g y) /
        (1 - Real.exp (-2 * y))) x :=
    hnum.div hden (ne_of_gt (den_pos hxpos))
  simpa only [archXKernel] using hdiv.continuousWithinAt


/-- Near `x = 0`, the `x`-space kernel is bounded (using differentiability of `g`). -/
lemma archXKernel_near_zero_bound {g : ℝ → ℝ} (hg : EvenRealTest g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → x ≤ 1 → |archXKernel g x| ≤ C := by
  obtain ⟨M0, hM0⟩ := hg.compact_support.exists_bound_of_continuous hg.continuous
  have hM0_nonneg : 0 ≤ M0 := le_trans (norm_nonneg (g 0)) (hM0 0)
  have hderiv_cont : Continuous (deriv g) := hg.contDiff.continuous_deriv (by simp)
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hderiv_cont.continuousOn
  have hM1_nonneg : 0 ≤ M1 := le_trans (norm_nonneg (deriv g 0)) (hM1 0 (by simp))
  let C : ℝ := 3 * M1 + 5 * M0 + 1
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    linarith
  · intro x hx hx1
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hx, hx1⟩
    have hgdiff : |g x - g 0| ≤ M1 * x := by
      have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
        (f := g) (C := M1) (x := 0) (y := x)
        (fun y _ => (hg.contDiff.differentiable (by simp)) y) hM1 (by simp) hx_mem
      simpa [Real.norm_eq_abs, abs_of_nonneg (le_of_lt hx)] using h
    have hexpdiff : |Real.exp (-2 * x) - Real.exp (-x / 2)| ≤ (3 / 2) * x := by
      have h := Arch.exp_neg_sub_exp_neg_abs_le (x := x / 2) (y := 2 * x)
        (by positivity) (by positivity)
      have h2 : 2 * x - x / 2 = (3 / 2) * x := by ring
      rw [h2, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (3 / 2) * x)] at h
      convert h using 2 <;> ring
    have hE1_le : |Real.exp (-2 * x)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith)
    have hnum : |Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x| ≤
        (M1 + (3 / 2) * M0) * x := by
      have hsplit : Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x =
          Real.exp (-2 * x) * (g 0 - g x) +
            (Real.exp (-2 * x) - Real.exp (-x / 2)) * g x := by ring
      rw [hsplit]
      calc
        |Real.exp (-2 * x) * (g 0 - g x) +
            (Real.exp (-2 * x) - Real.exp (-x / 2)) * g x|
            ≤ |Real.exp (-2 * x) * (g 0 - g x)| +
              |(Real.exp (-2 * x) - Real.exp (-x / 2)) * g x| := abs_add_le _ _
        _ ≤ 1 * (M1 * x) + ((3 / 2) * x) * M0 := by
            apply add_le_add
            · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul (Real.exp_le_one_iff.mpr (by linarith))
                (by rwa [abs_sub_comm] at hgdiff)
                (abs_nonneg _) (by norm_num)
            · rw [abs_mul]
              exact mul_le_mul hexpdiff (by simpa [Real.norm_eq_abs] using hM0 x)
                (abs_nonneg _) (by positivity)
        _ = (M1 + (3 / 2) * M0) * x := by ring
    have hden_ge : (2 / 3) * x ≤ 1 - Real.exp (-2 * x) := by
      have h := Arch.one_sub_exp_neg_ge (x := x) (le_of_lt hx)
      have hxle : (2 / 3) * x ≤ 2 * x / (1 + 2 * x) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + 2 * x)]
        nlinarith
      linarith
    have hden_pos : 0 < 1 - Real.exp (-2 * x) := den_pos hx
    have hF : |archXKernel g x| ≤ C := by
      simp only [archXKernel]
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hden_pos]
      have hnum2 : 2 * |Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x| ≤
          (2 * M1 + 3 * M0) * x := by
        have := hnum
        nlinarith
      rw [div_le_iff₀ hden_pos]
      have hconst : 2 * M1 + 3 * M0 ≤ (2 / 3) * C := by
        dsimp [C]
        nlinarith [hM0_nonneg, hM1_nonneg]
      calc
        2 * |Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x|
            ≤ (2 * M1 + 3 * M0) * x := hnum2
        _ ≤ ((2 / 3) * C) * x :=
            mul_le_mul_of_nonneg_right hconst (le_of_lt hx)
        _ = C * ((2 / 3) * x) := by ring
        _ ≤ C * (1 - Real.exp (-2 * x)) := by
            exact mul_le_mul_of_nonneg_left hden_ge (by dsimp [C]; linarith)
    exact hF

/-- For large `x`, the `x`-space kernel decays like `exp(-x/2)`. -/
lemma archXKernel_tail_bound {g : ℝ → ℝ} (hg : EvenRealTest g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      |archXKernel g x| ≤ C * Real.exp (-x / 2) := by
  obtain ⟨M0, hM0⟩ := hg.compact_support.exists_bound_of_continuous hg.continuous
  have hM0_nonneg : 0 ≤ M0 := le_trans (norm_nonneg (g 0)) (hM0 0)
  have hD0_pos : 0 < 1 - Real.exp (-2) := by
    have h := Arch.one_sub_exp_neg_ge (x := (1 : ℝ)) (by norm_num)
    have h2 : 0 < 2 * (1 : ℝ) / (1 + 2 * (1 : ℝ)) := by norm_num
    linarith
  let C : ℝ := 4 * M0 / (1 - Real.exp (-2))
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    exact div_nonneg (by nlinarith [hM0_nonneg]) (le_of_lt hD0_pos)
  · intro x hx1
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hD_pos : 0 < 1 - Real.exp (-2 * x) := den_pos hxpos
    have hD_ge : 1 - Real.exp (-2) ≤ 1 - Real.exp (-2 * x) := by
      have : Real.exp (-2 * x) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hE_le : Real.exp (-2 * x) ≤ Real.exp (-x / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hgx_abs : |g x| ≤ M0 := by simpa [Real.norm_eq_abs] using hM0 x
    have hg0_abs : |g 0| ≤ M0 := by simpa [Real.norm_eq_abs] using hM0 0
    have hnum_abs : |2 * (Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x)| ≤
        4 * M0 * Real.exp (-x / 2) := by
      have hsplit : Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x =
          Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x := rfl
      have h1 : |Real.exp (-2 * x) * g 0| ≤ Real.exp (-x / 2) * M0 := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul hE_le hg0_abs (abs_nonneg _) (Real.exp_pos _).le
      have h2 : |Real.exp (-x / 2) * g x| ≤ Real.exp (-x / 2) * M0 := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul le_rfl hgx_abs (abs_nonneg _) (Real.exp_pos _).le
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsum : |Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x| ≤
          2 * (Real.exp (-x / 2) * M0) := by
        calc
          |Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x|
              = |Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x| := rfl
          _ ≤ |Real.exp (-2 * x) * g 0| + |Real.exp (-x / 2) * g x| := abs_sub _ _
          _ ≤ Real.exp (-x / 2) * M0 + Real.exp (-x / 2) * M0 := add_le_add h1 h2
          _ = 2 * (Real.exp (-x / 2) * M0) := by ring
      calc
        2 * |Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x|
            ≤ 2 * (2 * (Real.exp (-x / 2) * M0)) := by nlinarith
        _ = 4 * M0 * Real.exp (-x / 2) := by ring
    have hF : |archXKernel g x| ≤ C * Real.exp (-x / 2) := by
      simp only [archXKernel]
      rw [abs_div, abs_of_pos hD_pos]
      have hdiv : |2 * (Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x)| /
          (1 - Real.exp (-2 * x)) ≤
          (4 * M0 * Real.exp (-x / 2)) / (1 - Real.exp (-2 * x)) :=
        div_le_div_of_nonneg_right hnum_abs (le_of_lt hD_pos)
      refine le_trans hdiv ?_
      have hnonneg : 0 ≤ 4 * M0 * Real.exp (-x / 2) := by positivity
      have hstep := div_le_div_of_nonneg_left hnonneg hD0_pos hD_ge
      refine le_trans hstep ?_
      dsimp [C]
      field_simp [ne_of_gt hD0_pos]
      exact le_rfl
    exact hF

/-- Global integrability of the `x`-space kernel on `(0,∞)`. -/
lemma integrable_archXKernel {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Integrable (fun x : ℝ => archXKernel g x) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  obtain ⟨C1, hC1_nonneg, hC1⟩ := archXKernel_near_zero_bound hg
  obtain ⟨C2, hC2_nonneg, hC2⟩ := archXKernel_tail_bound hg
  have hnear : IntegrableOn (fun x : ℝ => archXKernel g x) (Set.Ioc (0 : ℝ) 1) := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ => archXKernel g x)
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      exact (continuousOn_archXKernel hg.continuous).mono (fun x hx => hx.1)
    refine Integrable.of_bound hmeas C1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs]
    exact hC1 x hx.1 hx.2
  have htail : IntegrableOn (fun x : ℝ => archXKernel g x) (Set.Ioi (1 : ℝ)) := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ => archXKernel g x)
        (volume.restrict (Set.Ioi (1 : ℝ))) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (continuousOn_archXKernel hg.continuous).mono
        (fun x hx => Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp hx)))
    have hexp : Integrable (fun x : ℝ => C2 * Real.exp (-x / 2))
        (volume.restrict (Set.Ioi (1 : ℝ))) := by
      have h := exp_neg_integrableOn_Ioi (a := (1 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num)
      have h' : Integrable (fun x : ℝ => Real.exp (-x / 2))
          (volume.restrict (Set.Ioi (1 : ℝ))) := by
        refine h.congr ?_
        filter_upwards with x
        congr 1
        ring
      exact h'.const_mul C2
    refine Integrable.mono' hexp hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs]
    exact hC2 x (le_of_lt hx)
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]
  exact IntegrableOn.union hnear htail


lemma integrable_phi {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Integrable (fun t : ℝ => (Arch.fhat g (t : ℂ)).re) := by
  have hf : Integrable (fun t : ℝ => Arch.fhat g (t : ℂ)) :=
    Arch.integrable_fhat hg.continuous hg.contDiff hg.compact_support
  exact Complex.reCLM.integrable_comp hf

lemma integral_phi_eq_two_pi_g0 {g : ℝ → ℝ} (hg : EvenRealTest g) :
    ∫ t : ℝ, (Arch.fhat g (t : ℂ)).re = 2 * Real.pi * g 0 := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hzero := Arch.fourier_inversion_cos_zero hg.continuous hg.contDiff hg.compact_support hg.even
  have hcancel : ∀ y : ℝ, (2 * Real.pi) * ((1 / (2 * Real.pi)) * y) = y := by
    intro y
    have h : (2 * Real.pi) * (1 / (2 * Real.pi)) = 1 := by
      field_simp [h2pi]
    rw [← mul_assoc, h, one_mul]
  calc
    ∫ t : ℝ, (Arch.fhat g (t : ℂ)).re =
        (2 * Real.pi) * ((1 / (2 * Real.pi)) *
          ∫ t : ℝ, (Arch.fhat g (t : ℂ)).re) := (hcancel _).symm
    _ = 2 * Real.pi * g 0 := by rw [hzero]

lemma integrable_phi_mul_archK_inner {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Integrable (fun t : ℝ => (Arch.fhat g (t : ℂ)).re *
      (∫ x : ℝ in Set.Ioi (0 : ℝ), Arch.archK t x)) volume := by
  have hjoint := integrable_archK_mul_phi hg
  have hleft := hjoint.integral_prod_left
  refine hleft.congr ?_
  filter_upwards with t
  change ∫ y : ℝ in Set.Ioi (0 : ℝ),
      (Arch.fhat g (t : ℂ)).re * Arch.archK t y =
    (Arch.fhat g (t : ℂ)).re *
      ∫ x : ℝ in Set.Ioi (0 : ℝ), Arch.archK t x
  rw [integral_const_mul]

/-- Under the Gauss representation hypothesis, the archimedean integral (4.3) is the
`t`-integral of the `x`-kernel, and Fubini/Fourier inversion evaluates it. -/
lemma archIntegral_eq_gauss_eval {g : ℝ → ℝ} (hg : EvenRealTest g) (hG : GaussDigamma) :
    archIntegral g = (-Real.log Real.pi - Real.eulerMascheroniConstant) * g 0 +
      ∫ x : ℝ in Set.Ioi (0 : ℝ), archXKernel g x := by
  have hphi_int : Integrable (fun t : ℝ => (Arch.fhat g (t : ℂ)).re) := integrable_phi hg
  have hprod_int : Integrable (fun t : ℝ => (Arch.fhat g (t : ℂ)).re *
      (∫ x : ℝ in Set.Ioi (0 : ℝ), Arch.archK t x)) volume :=
    integrable_phi_mul_archK_inner hg
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  -- Rewrite the integrand using the Gauss representation.
  have hrewrite : archIntegral g =
      (1 / (2 * Real.pi)) * ∫ t : ℝ, (Arch.fhat g (t : ℂ)).re *
        (-Real.log Real.pi + (-Real.eulerMascheroniConstant +
          ∫ x : ℝ in Set.Ioi (0 : ℝ), Arch.archK t x)) := by
    simp only [archIntegral]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    rw [cosine_transform_eq_re_fhat hg t]
    rw [digamma_repr_of_gauss hG t]
  rw [hrewrite]
  have hlin : ∫ t : ℝ, (Arch.fhat g (t : ℂ)).re *
        (-Real.log Real.pi + (-Real.eulerMascheroniConstant +
          ∫ x : ℝ in Set.Ioi (0 : ℝ), Arch.archK t x)) =
      ((-Real.log Real.pi - Real.eulerMascheroniConstant) *
          (∫ t : ℝ, (Arch.fhat g (t : ℂ)).re)) +
        (∫ t : ℝ, (Arch.fhat g (t : ℂ)).re *
          (∫ x : ℝ in Set.Ioi (0 : ℝ), Arch.archK t x)) := by
    have hpoint : (fun t : ℝ => (Arch.fhat g (t : ℂ)).re *
        (-Real.log Real.pi + (-Real.eulerMascheroniConstant +
          ∫ x : ℝ in Set.Ioi (0 : ℝ), Arch.archK t x))) =
        fun t : ℝ => (-Real.log Real.pi - Real.eulerMascheroniConstant) *
            (Arch.fhat g (t : ℂ)).re +
          (Arch.fhat g (t : ℂ)).re *
            (∫ x : ℝ in Set.Ioi (0 : ℝ), Arch.archK t x) := by
      ext t
      ring
    rw [hpoint, integral_add (hphi_int.const_mul _) hprod_int, integral_const_mul]
  rw [hlin]
  have hphi := integral_phi_eq_two_pi_g0 hg
  have hswap := integral_archK_swap hg
  rw [hphi, hswap]
  simp only [archXKernel]
  field_simp [h2pi]

/-- Evaluation of the elementary tail integral
`∫_a^∞ 2 e^{-2x}/(1 - e^{-2x}) dx = -log(1 - e^{-2a})`. -/
lemma integral_tail_kernel {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ in Set.Ioi a, 2 * Real.exp (-2 * x) / (1 - Real.exp (-2 * x)) =
      -Real.log (1 - Real.exp (-2 * a)) := by
  let f : ℝ → ℝ := fun x => Real.log (1 - Real.exp (-2 * x))
  let f' : ℝ → ℝ := fun x => 2 * Real.exp (-2 * x) / (1 - Real.exp (-2 * x))
  have hderiv : ∀ x ∈ Set.Ici a, HasDerivAt f (f' x) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx
    have h1 : HasDerivAt (fun y : ℝ => Real.exp (-2 * y))
        (-(2 * Real.exp (-2 * x))) x := by
      have hlin : HasDerivAt (fun y : ℝ => -2 * y) (-2) x := by
        simpa using ((hasDerivAt_id x).const_mul (-2 : ℝ))
      convert hlin.exp using 1
      ring
    have hinner : HasDerivAt (fun y : ℝ => 1 - Real.exp (-2 * y))
        (2 * Real.exp (-2 * x)) x := by
      simpa using h1.const_sub (1 : ℝ)
    have hlog := hinner.log (ne_of_gt (den_pos hxpos))
    simpa [f, f'] using hlog
  have hint : IntegrableOn f' (Set.Ioi a) := by
    have hbase : IntegrableOn (fun x : ℝ => Real.exp (-2 * x)) (Set.Ioi a) := by
      have h := exp_neg_integrableOn_Ioi (a := a) (b := (2 : ℝ)) (by norm_num)
      refine h.congr ?_
      filter_upwards with x
      congr 1
    have hbound : IntegrableOn
        (fun x : ℝ => (2 / (1 - Real.exp (-2 * a))) * Real.exp (-2 * x)) (Set.Ioi a) :=
      hbase.const_mul _
    have hD0_pos : 0 < 1 - Real.exp (-2 * a) := den_pos ha
    have hmeas : AEStronglyMeasurable f' (volume.restrict (Set.Ioi a)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro x hx
      have hxpos : 0 < x := lt_trans ha hx
      have hnum : ContinuousAt (fun y : ℝ => 2 * Real.exp (-2 * y)) x :=
        (by fun_prop : Continuous fun y : ℝ => 2 * Real.exp (-2 * y)).continuousAt
      have hden : ContinuousAt (fun y : ℝ => 1 - Real.exp (-2 * y)) x :=
        (by fun_prop : Continuous fun y : ℝ => 1 - Real.exp (-2 * y)).continuousAt
      have hdiv : ContinuousAt (fun y : ℝ =>
          2 * Real.exp (-2 * y) / (1 - Real.exp (-2 * y))) x :=
        hnum.div hden (ne_of_gt (den_pos hxpos))
      simpa only [f'] using hdiv.continuousWithinAt
    refine hbound.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxpos : 0 < x := lt_trans ha hx
    have hD_pos : 0 < 1 - Real.exp (-2 * x) := den_pos hxpos
    have hD_ge : 1 - Real.exp (-2 * a) ≤ 1 - Real.exp (-2 * x) := by
      have : Real.exp (-2 * x) ≤ Real.exp (-2 * a) :=
        Real.exp_le_exp.mpr (by linarith [Set.mem_Ioi.mp hx])
      linarith
    have hposnum : 0 < 2 * Real.exp (-2 * x) := by positivity
    simp only [f']
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hposnum, abs_of_pos hD_pos]
    calc
      2 * Real.exp (-2 * x) / (1 - Real.exp (-2 * x))
          ≤ 2 * Real.exp (-2 * x) / (1 - Real.exp (-2 * a)) :=
            div_le_div_of_nonneg_left (le_of_lt hposnum) hD0_pos hD_ge
      _ = (2 / (1 - Real.exp (-2 * a))) * Real.exp (-2 * x) := by ring
  have hlim : Tendsto f atTop (𝓝 0) := by
    have hlin : Tendsto (fun x : ℝ => -2 * x) atTop atBot := by
      simpa using (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
    have hexp0 : Tendsto (fun x : ℝ => Real.exp (-2 * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlin
    have h1 : Tendsto (fun x : ℝ => 1 - Real.exp (-2 * x)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub hexp0)
    have hlog := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h1
    simpa [f, Real.log_one, Function.comp_def] using hlog
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (f := f) (f' := f')
    (a := a) hderiv hint hlim
  simpa [f, f'] using h

/-- Tail evaluation for the `x`-space kernel when `g` is supported in `[-2L,2L]`. -/
lemma integral_archXKernel_tail {g : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hsupp : ∀ u : ℝ, 2 * L < |u| → g u = 0) :
    ∫ x : ℝ in Set.Ioi (2 * L), archXKernel g x =
      -Real.log (1 - Real.exp (-4 * L)) * g 0 := by
  have hpt : ∀ x ∈ Set.Ioi (2 * L), archXKernel g x =
      g 0 * (2 * Real.exp (-2 * x) / (1 - Real.exp (-2 * x))) := by
    intro x hx
    have hx2 : 2 * L < x := Set.mem_Ioi.mp hx
    have hxpos : 0 < x := lt_trans (by linarith) hx2
    have hgx : g x = 0 := hsupp x (by rwa [abs_of_pos hxpos])
    simp only [archXKernel, hgx]
    ring
  calc
    ∫ x : ℝ in Set.Ioi (2 * L), archXKernel g x =
        ∫ x : ℝ in Set.Ioi (2 * L),
          g 0 * (2 * Real.exp (-2 * x) / (1 - Real.exp (-2 * x))) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro x hx
          exact hpt x hx
    _ = g 0 * ∫ x : ℝ in Set.Ioi (2 * L),
          2 * Real.exp (-2 * x) / (1 - Real.exp (-2 * x)) := by
          rw [integral_const_mul]
    _ = g 0 * (-Real.log (1 - Real.exp (-2 * (2 * L)))) := by
          rw [integral_tail_kernel (by positivity : 0 < 2 * L)]
    _ = -Real.log (1 - Real.exp (-4 * L)) * g 0 := by
          rw [show -2 * (2 * L) = -4 * L by ring]
          ring


/-- Split the `x`-integral over `(0,∞)` at `2L`. -/
lemma integral_archXKernel_split {g : ℝ → ℝ} (hg : EvenRealTest g) {L : ℝ} (hL : 0 < L) :
    ∫ x : ℝ in Set.Ioi (0 : ℝ), archXKernel g x =
      (∫ x : ℝ in Set.Icc (0 : ℝ) (2 * L), archXKernel g x) +
        ∫ x : ℝ in Set.Ioi (2 * L), archXKernel g x := by
  have hint : Integrable (fun x : ℝ => archXKernel g x)
      (volume.restrict (Set.Ioi (0 : ℝ))) := integrable_archXKernel hg
  have hIoc : IntegrableOn (fun x : ℝ => archXKernel g x) (Set.Ioc (0 : ℝ) (2 * L)) :=
    hint.mono_measure (Measure.restrict_mono (fun x hx => hx.1) le_rfl)
  have hInt : IntervalIntegrable (fun x : ℝ => archXKernel g x) volume (0 : ℝ) (2 * L) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ 2 * L)).2 hIoc
  have htail : IntegrableOn (fun x : ℝ => archXKernel g x) (Set.Ioi (2 * L)) :=
    hint.mono_measure (Measure.restrict_mono (fun x hx => by
      have hx2 : 2 * L < x := Set.mem_Ioi.mp hx
      exact Set.mem_Ioi.mpr (lt_trans (by linarith) hx2)) le_rfl)
  have hsplit := intervalIntegral.integral_interval_add_Ioi' hInt htail
  calc
    ∫ x : ℝ in Set.Ioi (0 : ℝ), archXKernel g x =
        (∫ x : ℝ in (0 : ℝ)..(2 * L), archXKernel g x) +
          ∫ x : ℝ in Set.Ioi (2 * L), archXKernel g x := hsplit.symm
    _ = (∫ x : ℝ in Set.Ioc (0 : ℝ) (2 * L), archXKernel g x) +
          ∫ x : ℝ in Set.Ioi (2 * L), archXKernel g x := by
          rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * L)]
    _ = (∫ x : ℝ in Set.Icc (0 : ℝ) (2 * L), archXKernel g x) +
          ∫ x : ℝ in Set.Ioi (2 * L), archXKernel g x := by
          rw [integral_Icc_eq_integral_Ioc]

/-- The general form of the archimedean identity (4.3) for every even real `C^∞`
test function `g` supported in `[-2L,2L]`, conditional on the Gauss representation (4.5). -/
theorem archimedeanIdentity_general (hG : GaussDigamma) {g : ℝ → ℝ} (hg : EvenRealTest g)
    {L : ℝ} (hL : 0 < L) (hsupp : ∀ u : ℝ, 2 * L < |u| → g u = 0) :
    archIntegral g = archX g L := by
  have heval := archIntegral_eq_gauss_eval hg hG
  have hsplit := integral_archXKernel_split hg hL
  have htail := integral_archXKernel_tail (g := g) hL hsupp
  rw [heval, hsplit, htail]
  simp only [archX, archXKernel]
  ring

/-- The archimedean identity (4.3) for `g = f * f` with `supp f ⊆ [-L,L]`,
conditional on the Gauss representation (4.5). -/
theorem archimedeanIdentity_from_gauss (hG : GaussDigamma) :
    WeilEF.ArchimedeanIdentity := by
  intro f L hf hL hsupp
  have hg : EvenRealTest (WeilEF.convSelf f) := WeilEF.convSelf_evenRealTest hf
  have hsuppg : ∀ u : ℝ, 2 * L < |u| → WeilEF.convSelf f u = 0 :=
    fun u hu => convSelf_support hsupp hu
  exact archimedeanIdentity_general hG hg hL hsuppg

theorem archimedeanIdentity_general_arch (hG : Arch.GaussDigammaIntegral)
    {g : ℝ → ℝ} (hg : EvenRealTest g) {L : ℝ} (hL : 0 < L)
    (hsupp : ∀ u : ℝ, 2 * L < |u| → g u = 0) :
    archIntegral g = archX g L :=
  archimedeanIdentity_general (gaussDigamma_iff_arch.mpr hG) hg hL hsupp

theorem archimedeanIdentity_from_arch_gauss (hG : Arch.GaussDigammaIntegral) :
    WeilEF.ArchimedeanIdentity :=
  archimedeanIdentity_from_gauss (gaussDigamma_iff_arch.mpr hG)


theorem weilQ_eq_geometric_of_gauss (hEF : ExplicitFormula) (hconv : WeilConvergence)
    (hG : Arch.GaussDigammaIntegral) {f : ℝ → ℝ} (hf : EvenRealTest f) {L : ℝ} (hL : 0 < L)
    (hsupp : ∀ u : ℝ, L < |u| → f u = 0) :
    WeilQ f = geometricSide f L :=
  WeilEF.weilQ_eq_geometric hEF hconv (archimedeanIdentity_from_arch_gauss hG) hf hL hsupp

theorem weil_criterion_geometric_of_gauss (hEF : ExplicitFormula) (hconv : WeilConvergence)
    (hG : Arch.GaussDigammaIntegral) (hconverse : WeilConverse) :
    RiemannHypothesis ↔ GeometricPositivity :=
  WeilEF.weil_criterion_geometric hEF hconv (archimedeanIdentity_from_arch_gauss hG) hconverse

end WeilArch


#print axioms WeilArch.gaussDigamma_iff_arch
#print axioms WeilArch.archIntegral_eq_gauss_eval
#print axioms WeilArch.archimedeanIdentity_general
#print axioms WeilArch.archimedeanIdentity_from_gauss
#print axioms WeilArch.archimedeanIdentity_general_arch
#print axioms WeilArch.archimedeanIdentity_from_arch_gauss
#print axioms WeilArch.weilQ_eq_geometric_of_gauss
#print axioms WeilArch.weil_criterion_geometric_of_gauss


open Complex Filter Set MeasureTheory Topology
open scoped ComplexConjugate Real

namespace GaussConvex

noncomputable section

local notation "γ" => Real.eulerMascheroniConstant

/-! ## Part 1: the real digamma function via convexity of `log ∘ Gamma` -/

/-- `log (Real.Gamma x)` on `(0, ∞)`. -/
def logGammaR (x : ℝ) : ℝ := Real.log (Real.Gamma x)

lemma differentiableAt_realGamma {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ Real.Gamma x :=
  Real.differentiableAt_Gamma (fun m => by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith [neg_nonpos.mpr hm])

lemma differentiableAt_logGammaR {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ logGammaR x :=
  (differentiableAt_realGamma hx).log (Real.Gamma_pos_of_pos hx).ne'

/-- The logarithmic derivative of `Real.Gamma` on `(0, ∞)`. -/
def psiR (x : ℝ) : ℝ := deriv logGammaR x

lemma psiR_eq_deriv_div {x : ℝ} (hx : 0 < x) :
    psiR x = deriv Real.Gamma x / Real.Gamma x := by
  rw [psiR]
  exact deriv.log (differentiableAt_realGamma hx) (Real.Gamma_pos_of_pos hx).ne'

lemma psiR_add_one {x : ℝ} (hx : 0 < x) : psiR (x + 1) = psiR x + 1 / x := by
  have heq : (fun y : ℝ => logGammaR (y + 1)) =ᶠ[𝓝 x] fun y => Real.log y + logGammaR y := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    simp only [logGammaR]
    rw [Real.Gamma_add_one hy.ne', Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne']
  have h1 : deriv (fun y : ℝ => logGammaR (y + 1)) x = psiR (x + 1) := by
    rw [deriv_comp_add_const]; rfl
  have h2 : deriv (fun y : ℝ => Real.log y + logGammaR y) x = 1 / x + psiR x := by
    change deriv (Real.log + logGammaR) x = 1 / x + psiR x
    rw [deriv_add (Real.differentiableAt_log hx.ne') (differentiableAt_logGammaR hx),
      Real.deriv_log]
    simp only [psiR]
    rw [one_div]
  rw [← h1, heq.deriv_eq, h2]
  ring

lemma psiR_one : psiR 1 = -γ := by
  rw [psiR_eq_deriv_div zero_lt_one]
  have h := Real.deriv_Gamma_nat 0
  norm_num at h
  rw [h, Real.Gamma_one]
  simp

lemma psiR_add_gamma_eq_sum (n : ℕ) :
    psiR ((n : ℝ) + 1) + γ = ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) := by
  induction n with
  | zero => simp [psiR_one]
  | succ n ih =>
      have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hcast : ((n + 1 : ℕ) : ℝ) + 1 = ((n : ℝ) + 1) + 1 := by push_cast; ring
      rw [hcast, psiR_add_one hx, Finset.sum_range_succ, ← ih]
      ring

lemma psiR_add_nat_eq_sum (x : ℝ) (hx : 0 < x) (n : ℕ) :
    psiR (x + n) = psiR x + ∑ k ∈ Finset.range n, 1 / (x + (k : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hx' : (0 : ℝ) < x + (n : ℝ) := by positivity
      have hcast : x + ((n + 1 : ℕ) : ℝ) = (x + (n : ℝ)) + 1 := by push_cast; ring
      rw [hcast, psiR_add_one hx', ih, Finset.sum_range_succ]
      ring

lemma monotoneOn_psiR : MonotoneOn psiR (Set.Ioi (0 : ℝ)) := by
  have h := Real.convexOn_log_Gamma.monotoneOn_deriv
    (fun x hx => differentiableAt_logGammaR hx)
  convert h using 1
  ext x
  rfl

/-- The derivative at positive integers: `ψ(n+1) = H_n - γ`. -/
lemma psiR_nat_add_one (n : ℕ) : psiR ((n : ℝ) + 1) = (harmonic n : ℝ) - γ := by
  have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [psiR_eq_deriv_div hx]
  have hd : deriv Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) * (-γ + (harmonic n : ℝ)) := by
    simpa using Real.deriv_Gamma_nat n
  have hG : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := by
    simpa using Real.Gamma_nat_eq_factorial n
  rw [hd, hG]
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Squeezing `ψ(n+x) - ψ(n) → 0` using monotonicity of `ψ`. -/
lemma tendsto_psiR_add_sub (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => psiR (x + n) - psiR (n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, x ≤ (M : ℝ) := ⟨⌈x⌉₊, Nat.le_ceil x⟩
  have hupper : Tendsto (fun n : ℕ => (M : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (M : ℝ)
    simpa [div_eq_mul_inv, mul_comm] using h
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have hnx : (0 : ℝ) < x + (n : ℝ) := by linarith
    have hle : psiR (n : ℝ) ≤ psiR (x + (n : ℝ)) :=
      monotoneOn_psiR hnpos hnx (by linarith)
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have hnx : (0 : ℝ) < x + (n : ℝ) := by linarith
    have hMbound : psiR (x + (n : ℝ)) - psiR (n : ℝ) ≤
        ∑ k ∈ Finset.range M, 1 / ((n : ℝ) + (k : ℝ)) := by
      have hEq : psiR ((n : ℝ) + (M : ℝ)) - psiR (n : ℝ) =
          ∑ k ∈ Finset.range M, 1 / ((n : ℝ) + (k : ℝ)) := by
        rw [psiR_add_nat_eq_sum (n : ℝ) hnpos M]
        ring
      have hstep : x + (n : ℝ) ≤ (n : ℝ) + (M : ℝ) := by linarith
      have hmono : psiR (x + (n : ℝ)) ≤ psiR ((n : ℝ) + (M : ℝ)) :=
        monotoneOn_psiR hnx (by simp only [Set.mem_Ioi]; positivity) hstep
      linarith [hEq]
    calc psiR (x + (n : ℝ)) - psiR (n : ℝ)
        ≤ ∑ k ∈ Finset.range M, 1 / ((n : ℝ) + (k : ℝ)) := hMbound
      _ ≤ ∑ _k ∈ Finset.range M, 1 / (n : ℝ) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hle : (n : ℝ) ≤ (n : ℝ) + (k : ℝ) := by linarith
          exact one_div_le_one_div_of_le hnpos hle
      _ = (M : ℝ) / (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp

/-- The partial sums `∑_{k<n} (1/(k+1) - 1/(x+k))` converge to `ψ(x) + γ`. -/
lemma tendsto_partial_sums (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) - 1 / (x + (k : ℝ))))
      atTop (𝓝 (psiR x + γ)) := by
  have hsq := tendsto_psiR_add_sub x hx
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ) - (psiR (x + (n : ℝ)) - psiR (n : ℝ)))
      atTop (𝓝 0) := by
    simpa using hinv.sub hsq
  have hcongr : (fun n : ℕ => ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) - 1 / (x + (k : ℝ))) -
      (psiR x + γ)) =ᶠ[atTop]
      fun n : ℕ => (1 : ℝ) / (n : ℝ) - (psiR (x + (n : ℝ)) - psiR (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsum := psiR_add_nat_eq_sum x hx n
    have hA := psiR_add_gamma_eq_sum n
    have hstep : psiR ((n : ℝ) + 1) = psiR (n : ℝ) + 1 / (n : ℝ) := psiR_add_one hnpos
    rw [Finset.sum_sub_distrib, ← hA, hsum, hstep]
    ring
  have h2 : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
      (1 / ((k : ℝ) + 1) - 1 / (x + (k : ℝ))) - (psiR x + γ)) atTop (𝓝 0) :=
    hlim.congr' hcongr.symm
  simpa using h2.add_const (psiR x + γ)


/-! ## Part 2: the real x-space integral -/

lemma den_pos (u : ℝ) (hu : 0 < u) : 0 < 1 - Real.exp (-2 * u) := by
  have h : Real.exp (-2 * u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

lemma one_sub_exp_neg_two_ge {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    (2 / 3) * u ≤ 1 - Real.exp (-2 * u) := by
  have h1 : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
  have hpos : 0 < 1 + 2 * u := by linarith
  have h2 : Real.exp (-2 * u) ≤ 1 / (1 + 2 * u) := by
    rw [show (-2 * u : ℝ) = -(2 * u) by ring, Real.exp_neg]
    simpa [one_div] using inv_anti₀ hpos h1
  have h3 : 1 - 1 / (1 + 2 * u) = 2 * u / (1 + 2 * u) := by
    field_simp
    ring
  have h4 : (2 / 3) * u ≤ 2 * u / (1 + 2 * u) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  linarith

lemma one_sub_exp_neg_two_ge' {u : ℝ} (hu : 1 ≤ u) :
    1 - Real.exp (-2) ≤ 1 - Real.exp (-2 * u) := by
  have h : Real.exp (-2 * u) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
  linarith

lemma abs_exp_sub_exp_le_of_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := Real.exp) (s := Set.Iic (0 : ℝ)) (C := 1)
    (fun x _ => Real.differentiableAt_exp)
    (fun x hx => by
      rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
      exact Real.exp_le_one_iff.mpr hx)
    (convex_Iic (0 : ℝ)) ha hb
  simpa [Real.norm_eq_abs, abs_sub_comm] using h

/-- The real integrand in the `u`-variable. -/
def Kr (x u : ℝ) : ℝ := 2 * (Real.exp (-2 * u) - Real.exp (-2 * x * u)) / (1 - Real.exp (-2 * u))

/-- The real `u`-space integral. -/
def Fr (x : ℝ) : ℝ := ∫ u in Set.Ioi (0 : ℝ), Kr x u

lemma exp_neg_two_lt_one {u : ℝ} (hu : 0 < u) : Real.exp (-2 * u) < 1 :=
  Real.exp_lt_one_iff.mpr (by linarith)

lemma abs_Kr_le (x u : ℝ) (hx : 0 < x) (hu : 0 < u) :
    |Kr x u| ≤ max (6 * |x - 1| * Real.exp (2 * min 1 x)) (4 / (1 - Real.exp (-2)))
      * Real.exp (-(2 * min 1 x) * u) := by
  set c : ℝ := 2 * min 1 x with hcdef
  have hc : 0 < c := by rw [hcdef]; positivity
  have hden : 0 < 1 - Real.exp (-2 * u) := den_pos u hu
  have h1 : |Real.exp (-2 * u) - Real.exp (-2 * x * u)| ≤ 2 * u * |x - 1| := by
    have h := abs_exp_sub_exp_le_of_nonpos (a := -2 * u) (b := -2 * x * u)
      (by linarith) (by nlinarith)
    rw [show -2 * u - -2 * x * u = 2 * u * (x - 1) by ring,
      abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * u)] at h
    exact h
  have hKr : |Kr x u| = 2 * |Real.exp (-2 * u) - Real.exp (-2 * x * u)| /
      (1 - Real.exp (-2 * u)) := by
    rw [Kr, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hden]
  rcases le_or_gt u 1 with hu1 | hu1
  · have hdenge : (2 / 3) * u ≤ 1 - Real.exp (-2 * u) := one_sub_exp_neg_two_ge hu hu1
    have hbound : |Kr x u| ≤ 6 * |x - 1| := by
      rw [hKr, div_le_iff₀ hden]
      have h2 : 2 * |Real.exp (-2 * u) - Real.exp (-2 * x * u)| ≤ 4 * u * |x - 1| := by linarith
      calc 2 * |Real.exp (-2 * u) - Real.exp (-2 * x * u)|
          ≤ 4 * u * |x - 1| := h2
        _ = (6 * |x - 1|) * ((2 / 3) * u) := by ring
        _ ≤ (6 * |x - 1|) * (1 - Real.exp (-2 * u)) :=
            mul_le_mul_of_nonneg_left hdenge (by positivity)
    have hle1 : 6 * |x - 1| ≤ (max (6 * |x - 1| * Real.exp c) (4 / (1 - Real.exp (-2)))) *
        Real.exp (-c * u) := by
      have hpos1 : 0 ≤ 6 * |x - 1| := by positivity
      have hexp : (1 : ℝ) ≤ Real.exp c * Real.exp (-c * u) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      have hstep : 6 * |x - 1| ≤ 6 * |x - 1| * Real.exp c * Real.exp (-c * u) := by
        have := mul_le_mul_of_nonneg_left hexp hpos1
        nlinarith [this]
      have hbase : 6 * |x - 1| * Real.exp c ≤ max (6 * |x - 1| * Real.exp c) (4 / (1 - Real.exp (-2))) :=
        le_max_left _ _
      have := mul_le_mul_of_nonneg_right hbase (le_of_lt (Real.exp_pos (-c * u)))
      linarith
    calc |Kr x u| ≤ 6 * |x - 1| := hbound
      _ ≤ _ := hle1
  · have hu1' : 1 ≤ u := le_of_lt hu1
    have hdenge : 1 - Real.exp (-2) ≤ 1 - Real.exp (-2 * u) := one_sub_exp_neg_two_ge' hu1'
    have hden0 : 0 < 1 - Real.exp (-2) := by
      have : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    have hsumexp : Real.exp (-2 * u) + Real.exp (-2 * x * u) ≤ 2 * Real.exp (-c * u) := by
      have hxle : x ≤ 1 ∨ 1 ≤ x := le_total x 1
      rcases hxle with hxl | hxl
      · have hc : c = 2 * x := by rw [hcdef, min_eq_right hxl]
        have hE2 : Real.exp (-2 * x * u) = Real.exp (-c * u) := by rw [hc]; ring
        have hE1 : Real.exp (-2 * u) ≤ Real.exp (-c * u) := by
          apply Real.exp_le_exp.mpr
          rw [hc]; nlinarith
        rw [hE2]; linarith
      · have hc : c = 2 := by rw [hcdef, min_eq_left hxl]; norm_num
        have hE1 : Real.exp (-2 * u) = Real.exp (-c * u) := by rw [hc]
        have hE2 : Real.exp (-2 * x * u) ≤ Real.exp (-c * u) := by
          apply Real.exp_le_exp.mpr
          rw [hc]; nlinarith
        rw [hE1]; linarith
    have hbound : |Kr x u| ≤ 4 / (1 - Real.exp (-2)) * Real.exp (-c * u) := by
      have habs : |Real.exp (-2 * u) - Real.exp (-2 * x * u)| ≤
          Real.exp (-2 * u) + Real.exp (-2 * x * u) := by
        have h := abs_sub (Real.exp (-2 * u)) (Real.exp (-2 * x * u))
        rwa [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at h
      have hnum : 2 * |Real.exp (-2 * u) - Real.exp (-2 * x * u)| ≤ 4 * Real.exp (-c * u) := by
        linarith
      have h2 : 2 * |Real.exp (-2 * u) - Real.exp (-2 * x * u)| / (1 - Real.exp (-2 * u))
          ≤ 4 * Real.exp (-c * u) / (1 - Real.exp (-2 * u)) :=
        div_le_div_of_nonneg_right hnum hden.le
      have h3 : 4 * Real.exp (-c * u) / (1 - Real.exp (-2 * u))
          ≤ 4 * Real.exp (-c * u) / (1 - Real.exp (-2)) :=
        div_le_div_of_nonneg_left (by positivity) hden0 hdenge
      calc |Kr x u| = 2 * |Real.exp (-2 * u) - Real.exp (-2 * x * u)| / (1 - Real.exp (-2 * u)) := hKr
        _ ≤ 4 * Real.exp (-c * u) / (1 - Real.exp (-2 * u)) := h2
        _ ≤ 4 * Real.exp (-c * u) / (1 - Real.exp (-2)) := h3
        _ = 4 / (1 - Real.exp (-2)) * Real.exp (-c * u) := by ring
    calc |Kr x u| ≤ 4 / (1 - Real.exp (-2)) * Real.exp (-c * u) := hbound
      _ ≤ max (6 * |x - 1| * Real.exp c) (4 / (1 - Real.exp (-2))) * Real.exp (-c * u) := by
          apply mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt (Real.exp_pos _))

lemma integrableOn_Kr (x : ℝ) (hx : 0 < x) :
    Integrable (Kr x) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  set c : ℝ := 2 * min 1 x with hcdef
  have hc : 0 < c := by rw [hcdef]; positivity
  let C : ℝ := max (6 * |x - 1| * Real.exp c) (4 / (1 - Real.exp (-2)))
  have hC : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  have hint : Integrable (fun u : ℝ => C * Real.exp (-c * u)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h := integrableOn_exp_mul_Ioi (a := -c) (by linarith) (0 : ℝ)
    have h2 : Integrable (fun u : ℝ => Real.exp ((-c) * u)) (volume.restrict (Set.Ioi (0 : ℝ))) := h
    simpa [mul_comm] using h2.const_mul C
  have hmeas : AEStronglyMeasurable (Kr x) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u hu
    have hden : 1 - Real.exp (-2 * u) ≠ 0 := ne_of_gt (den_pos u hu)
    have hcont : ContinuousAt (fun v : ℝ => 2 * (Real.exp (-2 * v) - Real.exp (-2 * x * v)) /
        (1 - Real.exp (-2 * v))) u := by
      fun_prop
    exact hcont.continuousWithinAt
  refine Integrable.mono' hint hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs]
  exact abs_Kr_le x u hx hu

lemma geom_sum_sub (r s : ℝ) (n : ℕ) (hr : r ≠ 1) :
    ∑ k ∈ Finset.range n, 2 * (r ^ (k + 1) - s * r ^ k)
      = 2 * (r - s) * (1 - r ^ n) / (1 - r) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      field_simp [hr]
      ring_nf

lemma partial_sum_eq (x u : ℝ) (hu : 0 < u) (n : ℕ) :
    ∑ k ∈ Finset.range n,
        2 * (Real.exp (-2 * ((k : ℝ) + 1) * u) - Real.exp (-2 * (x + (k : ℝ)) * u))
      = 2 * (Real.exp (-2 * u) - Real.exp (-2 * x * u)) *
          (1 - (Real.exp (-2 * u)) ^ n) / (1 - Real.exp (-2 * u)) := by
  set r : ℝ := Real.exp (-2 * u) with hrdef
  set s : ℝ := Real.exp (-2 * x * u) with hsdef
  have hr : r ≠ 1 := by rw [hrdef]; exact ne_of_lt (exp_neg_two_lt_one hu)
  have hsum : ∑ k ∈ Finset.range n,
        2 * (Real.exp (-2 * ((k : ℝ) + 1) * u) - Real.exp (-2 * (x + (k : ℝ)) * u))
      = ∑ k ∈ Finset.range n, 2 * (r ^ (k + 1) - s * r ^ k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have e1 : Real.exp (-2 * ((k : ℝ) + 1) * u) = r ^ (k + 1) := by
      rw [hrdef, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have e2 : Real.exp (-2 * (x + (k : ℝ)) * u) = s * r ^ k := by
      rw [hsdef, hrdef, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    rw [e1, e2]
  rw [hsum, geom_sum_sub r s n hr]

lemma tendsto_integral_partial_sums (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => ∫ u in Set.Ioi (0 : ℝ),
        ∑ k ∈ Finset.range n,
          2 * (Real.exp (-2 * ((k : ℝ) + 1) * u) - Real.exp (-2 * (x + (k : ℝ)) * u)))
      atTop (𝓝 (Fr x)) := by
  have hKr := integrableOn_Kr x hx
  refine tendsto_integral_of_dominated_convergence (fun u => |Kr x u|) ?_ hKr.norm ?_ ?_
  · intro n
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    apply continuousOn_finsetSum
    intro k hk
    have hcont : Continuous (fun u : ℝ => 2 * (Real.exp (-2 * ((k : ℝ) + 1) * u) -
        Real.exp (-2 * (x + (k : ℝ)) * u))) := by fun_prop
    exact hcont.continuousOn
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [partial_sum_eq x u hu n]
    have hden : 0 < 1 - Real.exp (-2 * u) := den_pos u hu
    have hr0 : 0 < Real.exp (-2 * u) := Real.exp_pos _
    have hr1 : Real.exp (-2 * u) ≤ 1 := le_of_lt (exp_neg_two_lt_one hu)
    have hpow1 : (Real.exp (-2 * u)) ^ n ≤ 1 := pow_le_one₀ hr0.le hr1
    have hpow0 : 0 ≤ (Real.exp (-2 * u)) ^ n := by positivity
    have h1 : |1 - (Real.exp (-2 * u)) ^ n| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hKrval : |Kr x u| =
        2 * |Real.exp (-2 * u) - Real.exp (-2 * x * u)| / (1 - Real.exp (-2 * u)) := by
      rw [Kr, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hden]
    rw [Real.norm_eq_abs, hKrval, abs_div, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hden]
    apply div_le_div_of_nonneg_right _ hden.le
    nlinarith [abs_nonneg (Real.exp (-2 * u) - Real.exp (-2 * x * u))]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hr : |Real.exp (-2 * u)| < 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact exp_neg_two_lt_one hu
    have hpow : Tendsto (fun n : ℕ => (Real.exp (-2 * u)) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr
    have hnum : Tendsto (fun n : ℕ => 2 * (Real.exp (-2 * u) - Real.exp (-2 * x * u)) *
        (1 - (Real.exp (-2 * u)) ^ n)) atTop
        (𝓝 (2 * (Real.exp (-2 * u) - Real.exp (-2 * x * u)) * (1 - 0))) := by
      have hc1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have h := (hc1.sub hpow).const_mul
        (2 * (Real.exp (-2 * u) - Real.exp (-2 * x * u)))
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    have hden : (1 : ℝ) - Real.exp (-2 * u) ≠ 0 := ne_of_gt (den_pos u hu)
    have hlim : Tendsto (fun n : ℕ => 2 * (Real.exp (-2 * u) - Real.exp (-2 * x * u)) *
        (1 - (Real.exp (-2 * u)) ^ n) / (1 - Real.exp (-2 * u))) atTop (𝓝 (Kr x u)) := by
      have h := hnum.div_const (1 - Real.exp (-2 * u))
      simpa [Kr] using h
    refine hlim.congr' ?_
    filter_upwards with n
    exact (partial_sum_eq x u hu n).symm

lemma integral_two_exp_neg (a : ℝ) (ha : 0 < a) :
    ∫ u in Set.Ioi (0 : ℝ), 2 * Real.exp (-2 * a * u) = 1 / a := by
  have h := integral_exp_mul_Ioi (a := -(2 * a)) (by linarith : -(2 * a) < 0) (0 : ℝ)
  have hfun : (fun u : ℝ => 2 * Real.exp (-2 * a * u)) =
      fun u : ℝ => 2 * Real.exp ((-(2 * a)) * u) := by
    ext u
    ring_nf
  rw [hfun, integral_const_mul, h]
  simp only [mul_zero, Real.exp_zero]
  have ha' : a ≠ 0 := ne_of_gt ha
  field_simp

lemma integrableOn_two_exp_neg (a : ℝ) (ha : 0 < a) :
    Integrable (fun u : ℝ => 2 * Real.exp (-2 * a * u)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have h := integrableOn_exp_mul_Ioi (a := -(2 * a)) (by linarith : -(2 * a) < 0) (0 : ℝ)
  have h2 : Integrable (fun u : ℝ => 2 * Real.exp ((-(2 * a)) * u)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    h.const_mul 2
  refine h2.congr ?_
  filter_upwards with u
  ring_nf

lemma integral_partial_sum (x : ℝ) (hx : 0 < x) (n : ℕ) :
    ∫ u in Set.Ioi (0 : ℝ),
        ∑ k ∈ Finset.range n,
          2 * (Real.exp (-2 * ((k : ℝ) + 1) * u) - Real.exp (-2 * (x + (k : ℝ)) * u))
      = ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) - 1 / (x + (k : ℝ))) := by
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k hk
    have ha1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have ha2 : (0 : ℝ) < x + (k : ℝ) := by positivity
    rw [show (fun u : ℝ => 2 * (Real.exp (-2 * ((k : ℝ) + 1) * u) -
          Real.exp (-2 * (x + (k : ℝ)) * u)))
        = fun u : ℝ => 2 * Real.exp (-2 * ((k : ℝ) + 1) * u) -
            2 * Real.exp (-2 * (x + (k : ℝ)) * u) by ext u; ring]
    rw [integral_sub (integrableOn_two_exp_neg ((k : ℝ) + 1) ha1)
      (integrableOn_two_exp_neg (x + (k : ℝ)) ha2),
      integral_two_exp_neg ((k : ℝ) + 1) ha1, integral_two_exp_neg (x + (k : ℝ)) ha2]
  · intro k hk
    have ha1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have ha2 : (0 : ℝ) < x + (k : ℝ) := by positivity
    have h := (integrableOn_two_exp_neg ((k : ℝ) + 1) ha1).sub
      (integrableOn_two_exp_neg (x + (k : ℝ)) ha2)
    refine h.congr ?_
    filter_upwards with u
    simp only [Pi.sub_apply]
    ring

lemma Fr_eq (x : ℝ) (hx : 0 < x) : Fr x = psiR x + γ := by
  have h1 := tendsto_integral_partial_sums x hx
  have h2 : (fun n : ℕ => ∫ u in Set.Ioi (0 : ℝ),
        ∑ k ∈ Finset.range n,
          2 * (Real.exp (-2 * ((k : ℝ) + 1) * u) - Real.exp (-2 * (x + (k : ℝ)) * u)))
      = fun n : ℕ => ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) - 1 / (x + (k : ℝ))) := by
    ext n
    exact integral_partial_sum x hx n
  rw [h2] at h1
  exact tendsto_nhds_unique h1 (tendsto_partial_sums x hx)


/-! ## Part 3: the complex `u`-space integral and its holomorphy -/

/-- Complex integrand in the `u`-variable. -/
def Kc (z : ℂ) (u : ℝ) : ℂ :=
  2 * (Complex.exp ((-2 : ℂ) * (u : ℂ)) - Complex.exp ((-2 : ℂ) * z * (u : ℂ))) /
    (1 - Complex.exp ((-2 : ℂ) * (u : ℂ)))

/-- Derivative of `Kc` in `z`. -/
def KcD (z : ℂ) (u : ℝ) : ℂ :=
  4 * (u : ℂ) * Complex.exp ((-2 : ℂ) * z * (u : ℂ)) /
    (1 - Complex.exp ((-2 : ℂ) * (u : ℂ)))

/-- The complex `u`-space integral. -/
def Fc (z : ℂ) : ℂ := ∫ u in Set.Ioi (0 : ℝ), Kc z u

lemma exp_neg_two_mul_ofReal (u : ℝ) :
    Complex.exp ((-2 : ℂ) * (u : ℂ)) = ↑(Real.exp (-2 * u)) := by
  rw [show (-2 : ℂ) * (u : ℂ) = ↑(-2 * u) by push_cast; ring, Complex.ofReal_exp]

lemma norm_one_sub_exp_neg_two_mul (u : ℝ) (hu : 0 < u) :
    ‖1 - Complex.exp ((-2 : ℂ) * (u : ℂ))‖ = 1 - Real.exp (-2 * u) := by
  rw [exp_neg_two_mul_ofReal,
    show (1 : ℂ) - ↑(Real.exp (-2 * u)) = ↑(1 - Real.exp (-2 * u)) by push_cast; ring]
  exact Complex.norm_of_nonneg (den_pos u hu).le

lemma ne_one_sub_exp_neg_two_mul (u : ℝ) (hu : 0 < u) :
    1 - Complex.exp ((-2 : ℂ) * (u : ℂ)) ≠ 0 := by
  rw [exp_neg_two_mul_ofReal]
  have hpos : (1 - Real.exp (-2 * u) : ℝ) ≠ 0 := ne_of_gt (den_pos u hu)
  exact_mod_cast hpos

lemma norm_exp_neg_two_mul (z : ℂ) (u : ℝ) :
    ‖Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖ = Real.exp (-2 * z.re * u) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

lemma norm_one_sub_exp_le (w : ℂ) : ‖1 - Complex.exp w‖ ≤ 2 * ‖w‖ * Real.exp ‖w‖ := by
  by_cases h : ‖w‖ ≤ 1
  · have h1 := Complex.norm_exp_sub_one_sub_id_le h
    have h2 : ‖1 - Complex.exp w‖ ≤ ‖w‖ ^ 2 + ‖w‖ := by
      have hsplit : 1 - Complex.exp w = -(Complex.exp w - 1 - w) - w := by ring
      rw [hsplit]
      calc ‖-(Complex.exp w - 1 - w) - w‖ ≤ ‖-(Complex.exp w - 1 - w)‖ + ‖w‖ := norm_sub_le _ _
        _ = ‖Complex.exp w - 1 - w‖ + ‖w‖ := by rw [norm_neg]
        _ ≤ ‖w‖ ^ 2 + ‖w‖ := by linarith
    have h3 : ‖w‖ ^ 2 + ‖w‖ ≤ 2 * ‖w‖ * Real.exp ‖w‖ := by
      have he : 1 + ‖w‖ ≤ Real.exp ‖w‖ := by linarith [Real.add_one_le_exp ‖w‖]
      have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
      nlinarith [mul_le_mul_of_nonneg_left he hw0]
    linarith
  · push_neg at h
    have h2 : ‖1 - Complex.exp w‖ ≤ 1 + Real.exp ‖w‖ := by
      have hnorm : ‖Complex.exp w‖ ≤ Real.exp ‖w‖ := by
        rw [Complex.norm_exp]
        exact Real.exp_le_exp.mpr (Complex.re_le_norm w)
      calc ‖1 - Complex.exp w‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp w‖ := norm_sub_le _ _
        _ ≤ 1 + Real.exp ‖w‖ := by rw [norm_one]; linarith
    have hnormw : 2 ≤ 2 * ‖w‖ := by linarith
    have hexp : 1 ≤ Real.exp ‖w‖ := Real.one_le_exp (norm_nonneg w)
    have hle : 2 * Real.exp ‖w‖ ≤ 2 * ‖w‖ * Real.exp ‖w‖ := by
      have := mul_le_mul_of_nonneg_right hnormw (Real.exp_pos ‖w‖).le
      linarith
    linarith

lemma norm_Kc_le (z : ℂ) (hz : 0 < z.re) (u : ℝ) (hu : 0 < u) :
    ‖Kc z u‖ ≤ max (12 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖) * Real.exp (2 * min 1 z.re))
      (4 / (1 - Real.exp (-2))) * Real.exp (-(2 * min 1 z.re) * u) := by
  set c : ℝ := 2 * min 1 z.re with hcdef
  have hc : 0 < c := by rw [hcdef]; exact mul_pos two_pos (lt_min zero_lt_one hz)
  have hdenC : ‖1 - Complex.exp ((-2 : ℂ) * (u : ℂ))‖ = 1 - Real.exp (-2 * u) :=
    norm_one_sub_exp_neg_two_mul u hu
  have hdenpos : 0 < 1 - Real.exp (-2 * u) := den_pos u hu
  have hKc : ‖Kc z u‖ = 2 * ‖Complex.exp ((-2 : ℂ) * (u : ℂ)) -
      Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖ / (1 - Real.exp (-2 * u)) := by
    rw [Kc, norm_div, norm_mul, Complex.norm_ofNat, hdenC]
  rcases le_or_gt u 1 with hu1 | hu1
  · have hdiff : ‖Complex.exp ((-2 : ℂ) * (u : ℂ)) - Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖
        ≤ 4 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖) * u := by
      have hB : Complex.exp ((-2 : ℂ) * z * (u : ℂ)) =
          Complex.exp ((-2 : ℂ) * (u : ℂ)) * Complex.exp ((-2 : ℂ) * (u : ℂ) * (z - 1)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      have hA : ‖Complex.exp ((-2 : ℂ) * (u : ℂ))‖ = Real.exp (-2 * u) := by
        rw [Complex.norm_exp]; simp
      have hw : ‖(-2 : ℂ) * (u : ℂ) * (z - 1)‖ = 2 * ‖z - 1‖ * u := by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hu]
        ring
      have hwle : ‖(-2 : ℂ) * (u : ℂ) * (z - 1)‖ ≤ 2 * ‖z - 1‖ := by
        rw [hw]; nlinarith [norm_nonneg (z - 1), hu1]
      have h1 : ‖Complex.exp ((-2 : ℂ) * (u : ℂ)) - Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖
          = ‖Complex.exp ((-2 : ℂ) * (u : ℂ)) *
              (1 - Complex.exp ((-2 : ℂ) * (u : ℂ) * (z - 1)))‖ := by
        rw [hB]; ring_nf
      rw [h1, norm_mul]
      calc ‖Complex.exp ((-2 : ℂ) * (u : ℂ))‖ *
            ‖1 - Complex.exp ((-2 : ℂ) * (u : ℂ) * (z - 1))‖
          ≤ 1 * (2 * ‖(-2 : ℂ) * (u : ℂ) * (z - 1)‖ *
              Real.exp ‖(-2 : ℂ) * (u : ℂ) * (z - 1)‖) := by
            apply mul_le_mul (by rw [hA]; exact Real.exp_le_one_iff.mpr (by linarith))
              (norm_one_sub_exp_le _) (norm_nonneg _) (by norm_num)
        _ ≤ 1 * (2 * (2 * ‖z - 1‖ * u) * Real.exp (2 * ‖z - 1‖)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul (by rw [hw]) (Real.exp_le_exp.mpr hwle)
              (Real.exp_pos _).le (by positivity)
        _ = 4 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖) * u := by ring
    have hbound : ‖Kc z u‖ ≤ 12 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖) := by
      rw [hKc, div_le_iff₀ hdenpos]
      have hdenge := one_sub_exp_neg_two_ge hu hu1
      calc 2 * ‖Complex.exp ((-2 : ℂ) * (u : ℂ)) - Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖
          ≤ 2 * (4 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖) * u) := by linarith
        _ = (12 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖)) * ((2 / 3) * u) := by ring
        _ ≤ (12 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖)) * (1 - Real.exp (-2 * u)) :=
              mul_le_mul_of_nonneg_left hdenge (by positivity)
    have hle1 : 12 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖) ≤
        max (12 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖) * Real.exp c) (4 / (1 - Real.exp (-2))) *
          Real.exp (-c * u) := by
      have hexp : (1 : ℝ) ≤ Real.exp c * Real.exp (-c * u) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      have hbase : 12 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖) * Real.exp c ≤
          max (12 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖) * Real.exp c) (4 / (1 - Real.exp (-2))) :=
        le_max_left _ _
      calc 12 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖)
          ≤ 12 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖) * (Real.exp c * Real.exp (-c * u)) := by
              have hA0 : (0 : ℝ) ≤ 12 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖) := by positivity
              have := mul_le_mul_of_nonneg_left hexp hA0
              linarith
        _ = (12 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖) * Real.exp c) * Real.exp (-c * u) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hbase (le_of_lt (Real.exp_pos _))
    linarith
  · have hu1' : 1 ≤ u := le_of_lt hu1
    have hdenge : 1 - Real.exp (-2) ≤ 1 - Real.exp (-2 * u) := one_sub_exp_neg_two_ge' hu1'
    have hden0 : 0 < 1 - Real.exp (-2) := by
      have : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    have hsumexp : Real.exp (-2 * u) + Real.exp (-2 * z.re * u) ≤ 2 * Real.exp (-c * u) := by
      rcases le_total z.re 1 with hzl | hzl
      · have hc : c = 2 * z.re := by rw [hcdef, min_eq_right hzl]
        have hE2 : Real.exp (-2 * z.re * u) = Real.exp (-c * u) := by rw [hc]; ring
        have hE1 : Real.exp (-2 * u) ≤ Real.exp (-c * u) := by
          apply Real.exp_le_exp.mpr; rw [hc]; nlinarith
        rw [hE2]; linarith
      · have hc : c = 2 := by rw [hcdef, min_eq_left hzl]; norm_num
        have hE1 : Real.exp (-2 * u) = Real.exp (-c * u) := by rw [hc]
        have hE2 : Real.exp (-2 * z.re * u) ≤ Real.exp (-c * u) := by
          apply Real.exp_le_exp.mpr; rw [hc]; nlinarith
        rw [hE1]; linarith
    have hnum : 2 * ‖Complex.exp ((-2 : ℂ) * (u : ℂ)) - Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖
        ≤ 4 * Real.exp (-c * u) := by
      have h1 : ‖Complex.exp ((-2 : ℂ) * (u : ℂ))‖ = Real.exp (-2 * u) := by
        rw [Complex.norm_exp]; simp
      have h2 : ‖Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖ = Real.exp (-2 * z.re * u) :=
        norm_exp_neg_two_mul z u
      have h3 : ‖Complex.exp ((-2 : ℂ) * (u : ℂ)) - Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖
          ≤ Real.exp (-2 * u) + Real.exp (-2 * z.re * u) := by
        calc ‖Complex.exp ((-2 : ℂ) * (u : ℂ)) - Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖
            ≤ ‖Complex.exp ((-2 : ℂ) * (u : ℂ))‖ + ‖Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖ :=
              norm_sub_le _ _
          _ = Real.exp (-2 * u) + Real.exp (-2 * z.re * u) := by rw [h1, h2]
      linarith
    have h2 : 2 * ‖Complex.exp ((-2 : ℂ) * (u : ℂ)) - Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖ /
        (1 - Real.exp (-2 * u)) ≤ 4 * Real.exp (-c * u) / (1 - Real.exp (-2 * u)) :=
      div_le_div_of_nonneg_right hnum hdenpos.le
    have h3 : 4 * Real.exp (-c * u) / (1 - Real.exp (-2 * u))
        ≤ 4 * Real.exp (-c * u) / (1 - Real.exp (-2)) :=
      div_le_div_of_nonneg_left (by positivity) hden0 hdenge
    calc ‖Kc z u‖ = 2 * ‖Complex.exp ((-2 : ℂ) * (u : ℂ)) -
          Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖ / (1 - Real.exp (-2 * u)) := hKc
      _ ≤ 4 * Real.exp (-c * u) / (1 - Real.exp (-2 * u)) := h2
      _ ≤ 4 * Real.exp (-c * u) / (1 - Real.exp (-2)) := h3
      _ = 4 / (1 - Real.exp (-2)) * Real.exp (-c * u) := by ring
      _ ≤ max (12 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖) * Real.exp (2 * min 1 z.re))
          (4 / (1 - Real.exp (-2))) * Real.exp (-c * u) := by
          apply mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt (Real.exp_pos _))

lemma Kc_continuousOn (z : ℂ) :
    ContinuousOn (fun u : ℝ => Kc z u) (Set.Ioi (0 : ℝ)) := by
  intro u hu
  have hden : 1 - Complex.exp ((-2 : ℂ) * (u : ℂ)) ≠ 0 := ne_one_sub_exp_neg_two_mul u hu
  have hA : ContinuousAt (fun v : ℝ =>
      2 * (Complex.exp ((-2 : ℂ) * (v : ℂ)) - Complex.exp ((-2 : ℂ) * z * (v : ℂ)))) u := by
    fun_prop
  have hB : ContinuousAt (fun v : ℝ => 1 - Complex.exp ((-2 : ℂ) * (v : ℂ))) u := by
    fun_prop
  exact (hA.div hB hden).continuousWithinAt

lemma integrableOn_Kc (z : ℂ) (hz : 0 < z.re) :
    Integrable (Kc z) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  set c : ℝ := 2 * min 1 z.re with hcdef
  have hc : 0 < c := by rw [hcdef]; exact mul_pos two_pos (lt_min zero_lt_one hz)
  let C : ℝ := max (12 * ‖z - 1‖ * Real.exp (2 * ‖z - 1‖) * Real.exp c) (4 / (1 - Real.exp (-2)))
  have hint : Integrable (fun u : ℝ => C * Real.exp (-c * u)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h := integrableOn_exp_mul_Ioi (a := -c) (by linarith) (0 : ℝ)
    have h2 : Integrable (fun u : ℝ => Real.exp ((-c) * u)) (volume.restrict (Set.Ioi (0 : ℝ))) := h
    simpa [mul_comm] using h2.const_mul C
  have hmeas : AEStronglyMeasurable (Kc z) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (Kc_continuousOn z).aestronglyMeasurable measurableSet_Ioi
  refine Integrable.mono' hint hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact norm_Kc_le z hz u hu

lemma u_div_one_sub_exp_neg_two_le (u : ℝ) (hu : 0 < u) :
    u / (1 - Real.exp (-2 * u)) ≤ 16 * (1 + u) := by
  rcases le_or_gt u 1 with hu1 | hu1
  · have hdenge := one_sub_exp_neg_two_ge hu hu1
    have hden := den_pos u hu
    rw [div_le_iff₀ hden]
    nlinarith
  · have hdenge := one_sub_exp_neg_two_ge' (le_of_lt hu1)
    have hden0 : 0 < 1 - Real.exp (-2) := by
      have : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    have h1 : u / (1 - Real.exp (-2 * u)) ≤ u / (1 - Real.exp (-2)) :=
      div_le_div_of_nonneg_left hu.le hden0 hdenge
    have h2 : u / (1 - Real.exp (-2)) ≤ 2 * u := by
      rw [div_le_iff₀ hden0]
      have : Real.exp (-2) ≤ 1 / 2 := by
        have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
        have hpos : 0 < Real.exp 2 := Real.exp_pos 2
        rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.exp_neg, inv_eq_one_div]
        exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) (by linarith)).trans (by norm_num)
      nlinarith
    nlinarith

lemma integrableOn_u_mul_exp_div (a : ℝ) (ha : 0 < a) :
    Integrable (fun u : ℝ => u * Real.exp (-a * u) / (1 - Real.exp (-2 * u)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  let bound : ℝ → ℝ := fun u => 16 * (Real.exp (-a * u) + u * Real.exp (-a * u))
  have hbound : Integrable bound (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h1 : Integrable (fun u : ℝ => Real.exp (-a * u)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
      integrableOn_exp_mul_Ioi (a := -a) (by linarith) (0 : ℝ)
    have h2 : Integrable (fun u : ℝ => u * Real.exp (-a * u))
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1 : ℝ)) (p := (1 : ℝ)) (b := a)
        (by norm_num) zero_lt_one ha
      simpa [IntegrableOn] using h
    have := (h1.add h2).const_mul 16
    simpa [bound, add_mul] using this
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ => u * Real.exp (-a * u) / (1 - Real.exp (-2 * u)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u hu
    have hden : 1 - Real.exp (-2 * u) ≠ 0 := ne_of_gt (den_pos u hu)
    have hA : ContinuousAt (fun v : ℝ => v * Real.exp (-a * v)) u := by fun_prop
    have hB : ContinuousAt (fun v : ℝ => 1 - Real.exp (-2 * v)) u := by fun_prop
    exact (hA.div hB hden).continuousWithinAt
  refine Integrable.mono' hbound hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hden := den_pos u hu
  have hle := u_div_one_sub_exp_neg_two_le u hu
  have hexp : 0 ≤ Real.exp (-a * u) := (Real.exp_pos _).le
  have hnonneg : 0 ≤ u * Real.exp (-a * u) / (1 - Real.exp (-2 * u)) :=
    div_nonneg (mul_nonneg hu.le hexp) hden.le
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  calc u * Real.exp (-a * u) / (1 - Real.exp (-2 * u))
      = (u / (1 - Real.exp (-2 * u))) * Real.exp (-a * u) := by ring
    _ ≤ (16 * (1 + u)) * Real.exp (-a * u) := mul_le_mul_of_nonneg_right hle hexp
    _ = bound u := by simp [bound]; ring

lemma KcD_continuousOn (z : ℂ) :
    ContinuousOn (KcD z) (Set.Ioi (0 : ℝ)) := by
  intro u hu
  have hden : 1 - Complex.exp ((-2 : ℂ) * (u : ℂ)) ≠ 0 := ne_one_sub_exp_neg_two_mul u hu
  have hA : ContinuousAt (fun v : ℝ =>
      4 * (v : ℂ) * Complex.exp ((-2 : ℂ) * z * (v : ℂ))) u := by
    fun_prop
  have hB : ContinuousAt (fun v : ℝ => 1 - Complex.exp ((-2 : ℂ) * (v : ℂ))) u := by
    fun_prop
  exact (hA.div hB hden).continuousWithinAt

lemma integrableOn_KcD (z : ℂ) (hz : 0 < z.re) :
    Integrable (KcD z) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hbase := integrableOn_u_mul_exp_div z.re hz
  have hbound_int : Integrable
      (fun u : ℝ => (4 : ℝ) * (u * Real.exp (-z.re * u) / (1 - Real.exp (-2 * u))))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hbase.const_mul 4
  have hmeas : AEStronglyMeasurable (KcD z) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (KcD_continuousOn z).aestronglyMeasurable measurableSet_Ioi
  refine Integrable.mono' hbound_int hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  have hdenC := norm_one_sub_exp_neg_two_mul u hu0
  have hdenpos := den_pos u hu0
  have hnormK : ‖KcD z u‖ = 4 * u * Real.exp (-2 * z.re * u) / (1 - Real.exp (-2 * u)) := by
    simp only [KcD, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hu0, hdenC, norm_exp_neg_two_mul]
  rw [hnormK]
  have hyp : Real.exp (-2 * z.re * u) ≤ Real.exp (-z.re * u) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_pos hz hu0]
  calc 4 * u * Real.exp (-2 * z.re * u) / (1 - Real.exp (-2 * u))
      = 4 * (u * (Real.exp (-2 * z.re * u) / (1 - Real.exp (-2 * u)))) := by ring
    _ ≤ 4 * (u * (Real.exp (-z.re * u) / (1 - Real.exp (-2 * u)))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hyp hdenpos.le) hu0.le
    _ = 4 * (u * Real.exp (-z.re * u) / (1 - Real.exp (-2 * u))) := by ring

lemma Kc_hasDerivAt (z : ℂ) (u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun w : ℂ => Kc w u) (KcD z u) z := by
  have hden : 1 - Complex.exp ((-2 : ℂ) * (u : ℂ)) ≠ 0 := ne_one_sub_exp_neg_two_mul u hu
  have hlin : HasDerivAt (fun w : ℂ => (-2 : ℂ) * w * (u : ℂ)) ((-2 : ℂ) * (u : ℂ)) z := by
    have h := ((hasDerivAt_id z).const_mul (-2 : ℂ)).mul_const (u : ℂ)
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have hexp : HasDerivAt (fun w : ℂ => Complex.exp ((-2 : ℂ) * w * (u : ℂ)))
      (Complex.exp ((-2 : ℂ) * z * (u : ℂ)) * ((-2 : ℂ) * (u : ℂ))) z := hlin.cexp
  have hconst : HasDerivAt (fun _ : ℂ => Complex.exp ((-2 : ℂ) * (u : ℂ))) 0 z :=
    hasDerivAt_const _ _
  have hnum := (hconst.sub hexp).const_mul (2 : ℂ)
  have hdiv := hnum.div_const (1 - Complex.exp ((-2 : ℂ) * (u : ℂ)))
  have hval : 2 * (0 - Complex.exp ((-2 : ℂ) * z * (u : ℂ)) * ((-2 : ℂ) * (u : ℂ))) /
      (1 - Complex.exp ((-2 : ℂ) * (u : ℂ))) = KcD z u := by
    simp only [KcD]
    ring_nf
  exact hdiv.congr_deriv hval

lemma Fc_hasDerivAt (z : ℂ) (hz : 0 < z.re) :
    HasDerivAt Fc (∫ u in Set.Ioi (0 : ℝ), KcD z u) z := by
  let s : Set ℂ := {w : ℂ | z.re / 2 < w.re}
  have hs_open : IsOpen s := isOpen_lt continuous_const continuous_re
  have hs_mem : s ∈ 𝓝 z := hs_open.mem_nhds (by simp [s]; linarith)
  have hF_meas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (Kc w) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards [hs_mem] with w hw
    have hwr : 0 < w.re := by simp [s] at hw; linarith
    exact (integrableOn_Kc w hwr).aestronglyMeasurable
  have hF_int : Integrable (Kc z) (volume.restrict (Set.Ioi (0 : ℝ))) := integrableOn_Kc z hz
  have hF'_meas : AEStronglyMeasurable (KcD z) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (integrableOn_KcD z hz).aestronglyMeasurable
  let bound : ℝ → ℝ := fun u => 4 * (u * Real.exp (-z.re * u) / (1 - Real.exp (-2 * u)))
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (integrableOn_u_mul_exp_div z.re hz).const_mul 4
  have h_bound : ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ w ∈ s, ‖KcD w u‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu w hw
    have hu0 : 0 < u := hu
    have hdenC := norm_one_sub_exp_neg_two_mul u hu0
    have hdenpos := den_pos u hu0
    have hwr : z.re / 2 < w.re := hw
    have hnormK : ‖KcD w u‖ = 4 * u * Real.exp (-2 * w.re * u) / (1 - Real.exp (-2 * u)) := by
      simp only [KcD, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hu0, hdenC, norm_exp_neg_two_mul]
    rw [hnormK]
    have hyp : Real.exp (-2 * w.re * u) ≤ Real.exp (-z.re * u) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_pos hu0 (by linarith : 0 < 2 * w.re - z.re)]
    calc 4 * u * Real.exp (-2 * w.re * u) / (1 - Real.exp (-2 * u))
        = 4 * (u * (Real.exp (-2 * w.re * u) / (1 - Real.exp (-2 * u)))) := by ring
      _ ≤ 4 * (u * (Real.exp (-z.re * u) / (1 - Real.exp (-2 * u)))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hyp hdenpos.le) hu0.le
      _ = bound u := by simp [bound]; ring
  have h_diff : ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ w ∈ s, HasDerivAt (fun w : ℂ => Kc w u) (KcD w u) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu w hw
    exact Kc_hasDerivAt w u hu
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (u : ℝ) => Kc w u) (F' := fun (w : ℂ) (u : ℝ) => KcD w u)
    (μ := volume.restrict (Set.Ioi (0 : ℝ))) (bound := bound)
    hs_mem hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2

lemma Kc_ofReal (x u : ℝ) : Kc (x : ℂ) u = (Kr x u : ℂ) := by
  simp only [Kc, Kr]
  have h1 : Complex.exp ((-2 : ℂ) * (u : ℂ)) = ↑(Real.exp (-2 * u)) :=
    exp_neg_two_mul_ofReal u
  have h2 : Complex.exp ((-2 : ℂ) * (x : ℂ) * (u : ℂ)) = ↑(Real.exp (-2 * x * u)) := by
    rw [show (-2 : ℂ) * (x : ℂ) * (u : ℂ) = ↑(-2 * x * u) by push_cast; ring, Complex.ofReal_exp]
  rw [h1, h2]
  push_cast
  ring

lemma Fc_ofReal (x : ℝ) : Fc (x : ℂ) = (Fr x : ℂ) := by
  rw [Fc, Fr]
  have h : (fun u : ℝ => Kc (x : ℂ) u) = fun u : ℝ => (Kr x u : ℂ) := by
    ext u
    exact Kc_ofReal x u
  rw [h]
  exact integral_ofReal


/-! ## Part 4: compatibility, identity theorem, and the final real-part statement -/

lemma digamma_real_eq (x : ℝ) (hx : 0 < x) :
    deriv Real.Gamma x / Real.Gamma x = Fr x - γ := by
  rw [← psiR_eq_deriv_div hx, Fr_eq x hx]
  ring

lemma digamma_ofReal (x : ℝ) (hx : 0 < x) :
    Complex.digamma (x : ℂ) = ↑(deriv Real.Gamma x / Real.Gamma x) := by
  have hne : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg Complex.re hm
    simp at hre
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hneR : ∀ m : ℕ, x ≠ -(m : ℝ) := by
    intro m hm
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hCderiv : HasDerivAt (fun y : ℝ => Complex.Gamma (y : ℂ))
      (deriv Complex.Gamma (x : ℂ)) x :=
    (Complex.differentiableAt_Gamma (x : ℂ) hne).hasDerivAt.comp_ofReal
  have hRderiv : HasDerivAt (fun y : ℝ => (Real.Gamma y : ℂ)) (↑(deriv Real.Gamma x)) x :=
    (Real.differentiableAt_Gamma hneR).hasDerivAt.ofReal_comp
  have hRderiv' : HasDerivAt (fun y : ℝ => Complex.Gamma (y : ℂ))
      (↑(deriv Real.Gamma x)) x := by
    have hfun : (fun y : ℝ => Complex.Gamma (y : ℂ)) = fun y : ℝ => (Real.Gamma y : ℂ) := by
      ext y
      exact Complex.Gamma_ofReal y
    rwa [hfun]
  have hderiv_eq : deriv Complex.Gamma (x : ℂ) = ↑(deriv Real.Gamma x) :=
    hCderiv.unique hRderiv'
  rw [Complex.digamma_def, logDeriv_apply, hderiv_eq, Complex.Gamma_ofReal]
  push_cast
  ring

lemma digamma_pos_real (x : ℝ) (hx : 0 < x) :
    Complex.digamma (x : ℂ) = -(γ : ℂ) + Fc (x : ℂ) := by
  rw [digamma_ofReal x hx, digamma_real_eq x hx, Fc_ofReal]
  push_cast
  ring

/-- The open right half-plane. -/
def U : Set ℂ := {z : ℂ | 0 < z.re}

lemma isOpen_U : IsOpen U := isOpen_lt continuous_const continuous_re

lemma preconnected_U : IsPreconnected U := (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected

lemma Fc_differentiableOn : DifferentiableOn ℂ Fc U :=
  fun z hz => (Fc_hasDerivAt z hz).differentiableAt.differentiableWithinAt

lemma digamma_differentiableOn : DifferentiableOn ℂ Complex.digamma U := by
  have hGamma_diffOn : DifferentiableOn ℂ Complex.Gamma U := by
    intro z hz
    apply (Complex.differentiableAt_Gamma z ?_).differentiableWithinAt
    intro m hm
    have hzre : 0 < z.re := hz
    have hre := congrArg Complex.re hm
    simp at hre
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hderiv_diffOn : DifferentiableOn ℂ (deriv Complex.Gamma) U :=
    hGamma_diffOn.deriv isOpen_U
  intro z hz
  have hGamma_diff : DifferentiableAt ℂ Complex.Gamma z :=
    hGamma_diffOn.differentiableAt (isOpen_U.mem_nhds hz)
  have hderiv_diff : DifferentiableAt ℂ (deriv Complex.Gamma) z :=
    hderiv_diffOn.differentiableAt (isOpen_U.mem_nhds hz)
  have hGamma_ne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hz
  have hquot : DifferentiableAt ℂ (fun w => deriv Complex.Gamma w / Complex.Gamma w) z :=
    hderiv_diff.div hGamma_diff hGamma_ne
  have hfun : Complex.digamma = fun w => deriv Complex.Gamma w / Complex.Gamma w := by
    ext w
    rw [Complex.digamma_def, logDeriv_apply]
  rw [hfun]
  exact hquot.differentiableWithinAt

/-- The complex Gauss representation for `Re z > 0`. -/
lemma complex_gauss_identity (z : ℂ) (hz : 0 < z.re) :
    Complex.digamma z = -(γ : ℂ) + Fc z := by
  let f : ℂ → ℂ := Complex.digamma
  let g : ℂ → ℂ := fun z => -(γ : ℂ) + Fc z
  have hf : AnalyticOnNhd ℂ f U := digamma_differentiableOn.analyticOnNhd isOpen_U
  have hg_diff : DifferentiableOn ℂ g U := by
    intro z hz
    exact ((differentiableAt_const _).add (Fc_hasDerivAt z hz).differentiableAt).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ g U := hg_diff.analyticOnNhd isOpen_U
  have heq_pos : ∀ x : ℝ, 0 < x → f (x : ℂ) = g (x : ℂ) := by
    intro x hx
    simpa [f, g] using digamma_pos_real x hx
  have hclosure : (1 : ℂ) ∈ closure ({z : ℂ | f z = g z} \ {1}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨((1 + ε / 2 : ℝ) : ℂ), ?_, ?_⟩
    · constructor
      · exact heq_pos (1 + ε / 2) (by linarith)
      · simp only [Set.mem_singleton_iff]
        intro h
        have hre := congrArg Complex.re h
        norm_num at hre
        linarith
    · rw [dist_eq_norm]
      have hsub : (1 : ℂ) - ((1 + ε / 2 : ℝ) : ℂ) = -((ε / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hsub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
  have h1U : (1 : ℂ) ∈ U := by simp [U]
  have hEqOn := AnalyticOnNhd.eqOn_of_preconnected_of_mem_closure hf hg
    preconnected_U h1U hclosure
  have hzU : z ∈ U := hz
  simpa [f, g] using hEqOn hzU

lemma Kc_re_eq_archK (t u : ℝ) :
    (Kc ((1 / 4 : ℂ) + (t / 2 : ℂ) * Complex.I) u).re =
      2 * (Real.exp (-2 * u) - Real.exp (-u / 2) * Real.cos (t * u)) /
        (1 - Real.exp (-2 * u)) := by
  set z : ℂ := (1 / 4 : ℂ) + (t / 2 : ℂ) * Complex.I with hzdef
  have hexp_arg : (-2 : ℂ) * z * (u : ℂ) =
      ((-u / 2 : ℝ) : ℂ) + ((-(t * u) : ℝ) : ℂ) * Complex.I := by
    rw [hzdef]
    push_cast
    ring
  have hden : (1 : ℂ) - Complex.exp ((-2 : ℂ) * (u : ℂ)) = ↑(1 - Real.exp (-2 * u)) := by
    rw [exp_neg_two_mul_ofReal u]
    push_cast
    ring
  have hA : (Complex.exp ((-2 : ℂ) * (u : ℂ))).re = Real.exp (-2 * u) := by
    rw [Complex.exp_re]
    congr 1
    simp [Complex.mul_re]
  have hB : (Complex.exp ((-2 : ℂ) * z * (u : ℂ))).re =
      Real.exp (-u / 2) * Real.cos (t * u) := by
    rw [hexp_arg, Complex.exp_re]
    simp [Real.cos_neg]
  simp only [Kc]
  rw [hden, Complex.div_ofReal_re, Complex.mul_re, Complex.sub_re, hA, hB]
  norm_num

lemma Fc_re_eq_archK (t : ℝ) :
    (Fc ((1 / 4 : ℂ) + (t / 2 : ℂ) * Complex.I)).re =
      ∫ u in Set.Ioi (0 : ℝ),
        2 * (Real.exp (-2 * u) - Real.exp (-u / 2) * Real.cos (t * u)) /
          (1 - Real.exp (-2 * u)) := by
  set z : ℂ := (1 / 4 : ℂ) + (t / 2 : ℂ) * Complex.I with hzdef
  have hz : 0 < z.re := by rw [hzdef]; simp
  have hint : IntegrableOn (Kc z) (Set.Ioi (0 : ℝ)) := integrableOn_Kc z hz
  change Complex.reCLM (Fc z) = _
  rw [Fc, ← Complex.reCLM.integral_comp_comm hint]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  simp only [Complex.reCLM_apply]
  exact Kc_re_eq_archK t u

/-- **Gauss's digamma representation** in the real-part form needed for the archimedean
identity (4.3). -/
theorem gaussDigamma :
    ∀ t : ℝ, (Complex.digamma (1 / 4 + (t / 2 : ℂ) * Complex.I)).re =
      -Real.eulerMascheroniConstant +
        ∫ u in Set.Ioi (0 : ℝ),
          2 * (Real.exp (-2 * u) - Real.exp (-u / 2) * Real.cos (t * u)) /
            (1 - Real.exp (-2 * u)) := by
  intro t
  set z : ℂ := (1 / 4 : ℂ) + (t / 2 : ℂ) * Complex.I with hzdef
  have hz : 0 < z.re := by rw [hzdef]; simp
  have h := congrArg Complex.re (complex_gauss_identity z hz)
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at h
  rw [Fc_re_eq_archK t] at h
  exact h

end

end GaussConvex

#print axioms GaussConvex.gaussDigamma
#print axioms GaussConvex.complex_gauss_identity
#print axioms GaussConvex.Fr_eq


namespace WeilArch

open WeilEF Arch

/-- **Gauss's digamma representation** (4.5), proved unconditionally. -/
theorem gaussDigamma : WeilArch.GaussDigamma := by
  intro t
  exact GaussConvex.gaussDigamma t

/-- The archimedean integral representation of the digamma function including integrability. -/
theorem archGaussDigammaIntegral : Arch.GaussDigammaIntegral :=
  WeilArch.gaussDigamma_iff_arch.mp gaussDigamma

/-- The x-space archimedean identity (4.3) of the Weil explicit formula, unconditional. -/
theorem archimedeanIdentity : WeilEF.ArchimedeanIdentity :=
  WeilArch.archimedeanIdentity_from_gauss gaussDigamma

/-- The general form of the archimedean identity (4.3) for every even smooth compactly supported
test function, unconditional. -/
theorem archimedeanIdentity_general_unconditional {g : ℝ → ℝ} (hg : EvenRealTest g) {L : ℝ}
    (hL : 0 < L) (hsupp : ∀ u : ℝ, 2 * L < |u| → g u = 0) :
    archIntegral g = archX g L :=
  WeilArch.archimedeanIdentity_general gaussDigamma hg hL hsupp

theorem weilQ_eq_geometric_unconditional (hEF : ExplicitFormula) (hconv : WeilConvergence)
    {f : ℝ → ℝ} (hf : EvenRealTest f) {L : ℝ} (hL : 0 < L)
    (hsupp : ∀ u : ℝ, L < |u| → f u = 0) :
    WeilQ f = geometricSide f L :=
  WeilEF.weilQ_eq_geometric hEF hconv (archimedeanIdentity_from_arch_gauss archGaussDigammaIntegral)
    hf hL hsupp

theorem weil_criterion_geometric_unconditional (hEF : ExplicitFormula) (hconv : WeilConvergence)
    (hconverse : WeilConverse) :
    RiemannHypothesis ↔ GeometricPositivity :=
  WeilEF.weil_criterion_geometric hEF hconv
    (archimedeanIdentity_from_arch_gauss archGaussDigammaIntegral) hconverse

end WeilArch

#print axioms WeilArch.gaussDigamma
#print axioms WeilArch.archGaussDigammaIntegral
#print axioms WeilArch.archimedeanIdentity
#print axioms WeilArch.archimedeanIdentity_general_unconditional
#print axioms WeilArch.weilQ_eq_geometric_unconditional
#print axioms WeilArch.weil_criterion_geometric_unconditional
