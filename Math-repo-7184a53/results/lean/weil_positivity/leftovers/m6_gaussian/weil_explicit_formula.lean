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
