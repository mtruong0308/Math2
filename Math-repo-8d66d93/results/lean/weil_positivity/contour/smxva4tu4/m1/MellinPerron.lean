import Contour

open Real Filter MeasureTheory Complex
open scoped Topology FourierTransform ContDiff

namespace WeilMP

open WeilEF WeilContour

/-! ## Part 1: decay of `Φ f` on vertical lines `Re s = c > 1/2` -/

lemma deriv_ofReal_complex (f : ℝ → ℝ) (hf : Differentiable ℝ f) (x : ℝ) :
    deriv (fun y : ℝ => (f y : ℂ)) x = ((deriv f x : ℝ) : ℂ) := by
  have h1 : HasDerivAt f (deriv f x) x := (hf x).hasDerivAt
  have h2 := h1.ofReal_comp
  exact h2.deriv

lemma ibp_exp (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g)
    (a : ℂ) (ha : a ≠ 0) :
    ∫ x : ℝ, g x * Complex.exp (a * x)
      = - (1 / a) * ∫ x : ℝ, deriv g x * Complex.exp (a * x) := by
  let v : ℝ → ℂ := fun x => Complex.exp (a * x) / a
  let v' : ℝ → ℂ := fun x => Complex.exp (a * x)
  have hgdiff : Differentiable ℝ g := hg.differentiable (by simp)
  have hu : ∀ x ∈ tsupport v, HasDerivAt g (deriv g x) x := fun x _ => (hgdiff x).hasDerivAt
  have hv : ∀ x ∈ tsupport g, HasDerivAt v (v' x) x := by
    intro x _
    have hlin : HasDerivAt (fun y : ℝ => a * (y : ℂ)) a x := by
      simpa using (hasDerivAt_id (x : ℂ)).const_mul a |> fun h => h.comp_ofReal
    have hexp : HasDerivAt (fun y : ℝ => Complex.exp (a * (y : ℂ)))
        (Complex.exp (a * x) * a) x := (Complex.hasDerivAt_exp (a * x)).comp x hlin
    have := hexp.div_const a
    simpa [v, v', mul_comm, mul_left_comm, mul_assoc, ha] using this
  have hcont_exp : Continuous (fun x : ℝ => Complex.exp (a * x)) := by fun_prop
  have hcont_v : Continuous v := by fun_prop
  have hcont_g' : Continuous (deriv g) := (contDiff_infty_iff_deriv.mp hg).2.continuous
  have huv' : Integrable (g * v') := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact hg.continuous.mul hcont_exp
    · exact hgs.mul_right
  have hu'v : Integrable (deriv g * v) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact hcont_g'.mul hcont_v
    · exact hgs.deriv.mul_right
  have huv : Integrable (g * v) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact hg.continuous.mul hcont_v
    · exact hgs.mul_right
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv huv' hu'v huv
  calc ∫ x : ℝ, g x * Complex.exp (a * x)
      = ∫ x : ℝ, g x * v' x := rfl
    _ = - ∫ x : ℝ, deriv g x * v x := h
    _ = - (1 / a) * ∫ x : ℝ, deriv g x * Complex.exp (a * x) := by
        rw [show (fun x : ℝ => deriv g x * v x) = fun x => (1 / a) * (deriv g x * Complex.exp (a * x)) by
          funext x; simp [v]; ring]
        rw [integral_const_mul]
        ring

lemma contDiff_ofReal_comp {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun y : ℝ => (f y : ℂ)) := by
  simpa [Function.comp_def] using (Complex.ofRealCLM.contDiff (n := ∞)).comp hf

lemma hasCompactSupport_ofReal_comp {f : ℝ → ℝ} (hfs : HasCompactSupport f) :
    HasCompactSupport (fun y : ℝ => (f y : ℂ)) := by
  simpa [Function.comp_def] using hfs.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)

lemma Phi_two_ibp (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hfs : HasCompactSupport f)
    (a : ℂ) (ha : a ≠ 0) :
    ∫ u : ℝ, (f u : ℂ) * Complex.exp (a * u)
      = (a ^ 2)⁻¹ * ∫ u : ℝ, ((deriv (deriv f) u : ℝ) : ℂ) * Complex.exp (a * u) := by
  have hfdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hf'diff : Differentiable ℝ (deriv f) := hf'.differentiable (by simp)
  have h1 := ibp_exp (fun y : ℝ => (f y : ℂ)) (contDiff_ofReal_comp hf)
    (hasCompactSupport_ofReal_comp hfs) a ha
  have hderiv1 : ∀ x : ℝ, deriv (fun y : ℝ => (f y : ℂ)) x = ((deriv f x : ℝ) : ℂ) :=
    fun x => deriv_ofReal_complex f hfdiff x
  simp only [hderiv1] at h1
  have h2 := ibp_exp (fun y : ℝ => ((deriv f y : ℝ) : ℂ)) (contDiff_ofReal_comp hf')
    (hasCompactSupport_ofReal_comp hfs.deriv) a ha
  have hderiv2 : ∀ x : ℝ, deriv (fun y : ℝ => ((deriv f y : ℝ) : ℂ)) x
      = ((deriv (deriv f) x : ℝ) : ℂ) :=
    fun x => deriv_ofReal_complex (deriv f) hf'diff x
  simp only [hderiv2] at h2
  rw [h1, h2]
  field_simp [ha]

lemma exists_support_radius_complex (g : ℝ → ℂ) (hg : HasCompactSupport g) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ u : ℝ, R < |u| → g u = 0 := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
    hg.isCompact.isBounded
  refine ⟨max R 0, le_max_right _ _, fun u hu => ?_⟩
  by_contra h
  have hu' : u ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport g h)
  rw [Metric.mem_closedBall, dist_zero_right] at hu'
  have : |u| ≤ R := by simpa [Real.norm_eq_abs] using hu'
  linarith [le_max_left R 0]

/-- For `c > 1/2`, `Φ f (c + i t)` decays like `1/(1+t²)`. -/
lemma norm_Phi_le_vertical {f : ℝ → ℝ} (hf : EvenRealTest f) {c : ℝ} (hc : 1 / 2 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖Phi f (c + Complex.I * t)‖ ≤ C / (1 + t ^ 2) := by
  have hcs2 : HasCompactSupport (deriv (deriv f)) := hf.compact_support.deriv.deriv
  obtain ⟨R2, hR20, hR2⟩ := exists_support_radius_complex
    (fun u : ℝ => ((deriv (deriv f) u : ℝ) : ℂ)) (hasCompactSupport_ofReal_comp hcs2)
  have hcont2 : Continuous (deriv (deriv f)) := by
    have h' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf.contDiff).2
    exact (contDiff_infty_iff_deriv.mp h').2.continuous
  let M : ℝ := ∫ u : ℝ, ‖deriv (deriv f) u‖
  have hMnn : 0 ≤ M := integral_nonneg (fun u => norm_nonneg _)
  have hInt : Integrable (fun u : ℝ => ‖deriv (deriv f) u‖) :=
    (hcont2.integrable_of_hasCompactSupport hcs2).norm
  let δ : ℝ := c - 1 / 2
  have hδ : 0 < δ := by simp [δ]; linarith
  let E : ℝ := Real.exp (|c - 1 / 2| * R2)
  have hEnn : 0 ≤ E := (Real.exp_pos _).le
  let m : ℝ := min (1 : ℝ) (δ ^ 2)
  have hmpos : 0 < m := lt_min zero_lt_one (by positivity)
  let C : ℝ := E * M / m
  have hCnn : 0 ≤ C := div_nonneg (mul_nonneg hEnn hMnn) hmpos.le
  refine ⟨C, hCnn, fun t => ?_⟩
  set a : ℂ := (c - 1 / 2 : ℂ) + Complex.I * t
  have ha : a ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [a, δ] at this
    linarith
  have hPhi : Phi f (c + Complex.I * t)
      = (a ^ 2)⁻¹ * ∫ u : ℝ, ((deriv (deriv f) u : ℝ) : ℂ) * Complex.exp (a * u) := by
    have harg : c + Complex.I * t - 1 / 2 = a := by simp [a]; ring
    have h3 : Phi f (c + Complex.I * t)
        = ∫ u : ℝ, (f u : ℂ) * Complex.exp (a * u) := by
      simp only [Phi]
      congr 1 with u
      rw [harg]
    exact h3.trans (Phi_two_ibp f hf.contDiff hf.compact_support a ha)
  rw [hPhi]
  have hnorm1 : ‖(a ^ 2)⁻¹‖ = (1 / (δ ^ 2 + t ^ 2)) := by
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
    rw [norm_inv, norm_pow]
    have hanorm : ‖a‖ = Real.sqrt (δ ^ 2 + t ^ 2) := by
      have haeq : a = (δ : ℂ) + (t : ℂ) * Complex.I := by simp [a, δ]; ring
      rw [haeq, Complex.norm_add_mul_I]
    rw [hanorm, Real.sq_sqrt (by positivity)]
    field_simp
  have hbound_int : ‖∫ u : ℝ, ((deriv (deriv f) u : ℝ) : ℂ) * Complex.exp (a * u)‖ ≤ E * M := by
    have h1 : ‖∫ u : ℝ, ((deriv (deriv f) u : ℝ) : ℂ) * Complex.exp (a * u)‖
        ≤ ∫ u : ℝ, ‖((deriv (deriv f) u : ℝ) : ℂ) * Complex.exp (a * u)‖ :=
      norm_integral_le_integral_norm _
    have h2 : ∀ u : ℝ, ‖((deriv (deriv f) u : ℝ) : ℂ) * Complex.exp (a * u)‖
        ≤ E * ‖deriv (deriv f) u‖ := by
      intro u
      by_cases hu : deriv (deriv f) u = 0
      · simp [hu]
      · have huR : |u| ≤ R2 := by
          by_contra hgt
          have hz := hR2 u (not_le.mp hgt)
          exact hu (by exact_mod_cast hz)
        rw [norm_mul, Complex.norm_real, Complex.norm_exp]
        have hre : (a * (u : ℂ)).re = δ * u := by simp [a, δ, Complex.mul_re]
        rw [hre]
        have hexp : Real.exp (δ * u) ≤ E := by
          apply Real.exp_le_exp.mpr
          calc δ * u ≤ |δ * u| := le_abs_self _
            _ = |δ| * |u| := abs_mul _ _
            _ ≤ |δ| * R2 := mul_le_mul_of_nonneg_left huR (abs_nonneg δ)
            _ = |c - 1 / 2| * R2 := rfl
        calc ‖deriv (deriv f) u‖ * Real.exp (δ * u)
            ≤ ‖deriv (deriv f) u‖ * E := mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
          _ = E * ‖deriv (deriv f) u‖ := by ring
    have h3 : ∫ u : ℝ, ‖((deriv (deriv f) u : ℝ) : ℂ) * Complex.exp (a * u)‖
        ≤ ∫ u : ℝ, E * ‖deriv (deriv f) u‖ :=
      integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
        (hInt.const_mul E) (Eventually.of_forall h2)
    have h4 : ∫ u : ℝ, E * ‖deriv (deriv f) u‖ = E * M := by
      rw [integral_const_mul]
    linarith
  have hEMnn : 0 ≤ E * M := mul_nonneg hEnn hMnn
  have hmul : m * (1 + t ^ 2) ≤ δ ^ 2 + t ^ 2 := by
    have h1 : m ≤ 1 := min_le_left _ _
    have h2 : m ≤ δ ^ 2 := min_le_right _ _
    nlinarith [sq_nonneg t]
  calc ‖(a ^ 2)⁻¹ * ∫ u : ℝ, ((deriv (deriv f) u : ℝ) : ℂ) * Complex.exp (a * u)‖
      = ‖(a ^ 2)⁻¹‖ * ‖∫ u : ℝ, ((deriv (deriv f) u : ℝ) : ℂ) * Complex.exp (a * u)‖ :=
        norm_mul _ _
    _ ≤ (1 / (δ ^ 2 + t ^ 2)) * (E * M) := by
        rw [hnorm1]
        exact mul_le_mul_of_nonneg_left hbound_int (by positivity)
    _ = E * M / (δ ^ 2 + t ^ 2) := by ring
    _ ≤ C / (1 + t ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        rw [div_mul_eq_mul_div]
        rw [le_div_iff₀ hmpos]
        have hkey : E * M * (m * (1 + t ^ 2)) ≤ E * M * (δ ^ 2 + t ^ 2) :=
          mul_le_mul_of_nonneg_left hmul hEMnn
        nlinarith [hkey]

/-! ## Part 2: Fourier inversion for `∫_t ∫_v G(v) e^{i t v}` -/

open scoped RealInnerProductSpace

lemma integrable_fourier_of_contDiff_compact (G : ℝ → ℂ)
    (hGc : ContDiff ℝ ∞ G) (hGs : HasCompactSupport G) :
    Integrable (𝓕 G) volume := by
  have hGint : Integrable G volume := hGc.continuous.integrable_of_hasCompactSupport hGs
  have hGd : Differentiable ℝ G := hGc.differentiable (by simp)
  have hG1c : ContDiff ℝ ∞ (deriv G) := (contDiff_infty_iff_deriv.mp hGc).2
  have hG1d : Differentiable ℝ (deriv G) := hG1c.differentiable (by simp)
  have hG1s : HasCompactSupport (deriv G) := hGs.deriv
  have hG1int : Integrable (deriv G) volume :=
    hG1c.continuous.integrable_of_hasCompactSupport hG1s
  have hG2c : ContDiff ℝ ∞ (deriv (deriv G)) := (contDiff_infty_iff_deriv.mp hG1c).2
  have hG2s : HasCompactSupport (deriv (deriv G)) := hGs.deriv.deriv
  have hG2int : Integrable (deriv (deriv G)) volume :=
    hG2c.continuous.integrable_of_hasCompactSupport hG2s
  have hder1 : 𝓕 (deriv G) = fun x : ℝ => (2 * (π : ℂ) * Complex.I * (x : ℂ)) • (𝓕 G x) :=
    Real.fourier_deriv hGint hGd hG1int
  have hder2 : 𝓕 (deriv (deriv G)) =
      fun x : ℝ => (2 * (π : ℂ) * Complex.I * (x : ℂ)) • (𝓕 (deriv G) x) :=
    Real.fourier_deriv hG1int hG1d hG2int
  have hFcont : Continuous (𝓕 G) := by
    have h := VectorFourier.fourierIntegral_continuous (e := Real.fourierChar) (μ := volume)
      (L := innerₗ ℝ) Real.continuous_fourierChar (innerSL ℝ).continuous₂ hGint
    convert h using 1
    ext w
    rw [Real.fourier_eq]
    rfl
  let B0 : ℝ := ∫ v : ℝ, ‖G v‖
  let B2 : ℝ := ∫ v : ℝ, ‖deriv (deriv G) v‖
  have hB0nn : 0 ≤ B0 := integral_nonneg (fun _ => norm_nonneg _)
  have hB2nn : 0 ≤ B2 := integral_nonneg (fun _ => norm_nonneg _)
  let C : ℝ := 2 * (B0 + B2 + 1)
  have hCnn : 0 ≤ C := by positivity
  have hbound : ∀ x : ℝ, ‖𝓕 G x‖ ≤ C * (1 + x ^ 2)⁻¹ := by
    intro x
    by_cases hx : |x| ≤ 1
    · have h1 : ‖𝓕 G x‖ ≤ B0 := by
        rw [Real.fourier_real_eq_integral_exp_smul]
        refine (norm_integral_le_integral_norm _).trans ?_
        have heq : (fun v : ℝ => ‖Complex.exp (↑(-2 * π * v * x) * Complex.I) • G v‖)
            = fun v : ℝ => ‖G v‖ := by
          funext v
          rw [norm_smul, Complex.norm_exp]
          have hre : (↑(-2 * π * v * x) * Complex.I).re = 0 := by simp
          rw [hre, Real.exp_zero, one_mul]
        rw [heq]
      have hx2 : x ^ 2 ≤ 1 := by
        have := sq_abs x
        nlinarith [abs_nonneg x, sq_nonneg x]
      have h2 : (1 : ℝ) ≤ 2 * (1 + x ^ 2)⁻¹ := by
        have h3 : (1 + x ^ 2) ≤ 2 := by linarith
        have h4 : (1 / 2 : ℝ) ≤ (1 + x ^ 2)⁻¹ := by
          rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
          exact (inv_le_inv₀ (by norm_num) (by positivity)).mpr (by linarith)
        linarith
      have hB0C : B0 ≤ C / 2 := by
        simp only [C]
        nlinarith [hB2nn, hB0nn]
      have hC2 : C * (1 + x ^ 2)⁻¹ ≥ C / 2 := by
        have := mul_le_mul_of_nonneg_left h2 hCnn
        have heq2 : C * (2 * (1 + x ^ 2)⁻¹) = 2 * (C * (1 + x ^ 2)⁻¹) := by ring
        rw [heq2] at this
        linarith
      linarith
    · have hx1 : 1 < |x| := not_le.mp hx
      have hxne : x ≠ 0 := by
        intro h; rw [h] at hx1; simp at hx1; linarith
      have hcne : (2 * (π : ℂ) * Complex.I * (x : ℂ)) ^ 2 ≠ 0 := by
        apply pow_ne_zero 2
        apply mul_ne_zero _ (Complex.ofReal_ne_zero.mpr hxne)
        exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hcomb : ((2 * (π : ℂ) * Complex.I * (x : ℂ)) ^ 2) • (𝓕 G x)
          = 𝓕 (deriv (deriv G)) x := by
        rw [hder2]
        simp only
        rw [hder1]
        simp only
        rw [smul_smul, sq]
      have hval : 𝓕 G x = ((2 * (π : ℂ) * Complex.I * (x : ℂ)) ^ 2)⁻¹ •
          𝓕 (deriv (deriv G)) x := by
        rw [← hcomb, smul_smul, inv_mul_cancel₀ hcne, one_smul]
      have hnormc : ‖2 * (π : ℂ) * Complex.I * (x : ℂ)‖ = 2 * π * |x| := by
        rw [norm_mul, norm_mul, norm_mul]
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le]
      have h1 : ‖𝓕 G x‖ ≤ B2 / (2 * π * |x|) ^ 2 := by
        rw [hval, norm_smul, norm_inv, norm_pow, hnormc]
        have h2 : ‖𝓕 (deriv (deriv G)) x‖ ≤ B2 := by
          rw [Real.fourier_real_eq_integral_exp_smul]
          refine (norm_integral_le_integral_norm _).trans ?_
          have heq : (fun v : ℝ => ‖Complex.exp (↑(-2 * π * v * x) * Complex.I) • deriv (deriv G) v‖)
              = fun v : ℝ => ‖deriv (deriv G) v‖ := by
            funext v
            rw [norm_smul, Complex.norm_exp]
            have hre : (↑(-2 * π * v * x) * Complex.I).re = 0 := by simp
            rw [hre, Real.exp_zero, one_mul]
          rw [heq]
        have hpos : 0 < (2 * π * |x|) ^ 2 := by positivity
        calc ((2 * π * |x|) ^ 2)⁻¹ * ‖𝓕 (deriv (deriv G)) x‖
            = ‖𝓕 (deriv (deriv G)) x‖ / (2 * π * |x|) ^ 2 := by
              rw [div_eq_mul_inv, mul_comm]
          _ ≤ B2 / (2 * π * |x|) ^ 2 := div_le_div_of_nonneg_right h2 hpos.le
      have hx2pos : 0 < x ^ 2 := by positivity
      have hden : x ^ 2 ≤ (2 * π * |x|) ^ 2 := by
        have h2π4 : (1 : ℝ) ≤ 4 * π ^ 2 := by nlinarith [Real.pi_gt_three]
        have heq : (2 * π * |x|) ^ 2 = 4 * π ^ 2 * x ^ 2 := by
          rw [mul_pow, mul_pow, sq_abs]; ring
        rw [heq]
        nlinarith [sq_nonneg x]
      have hbound2 : B2 / (2 * π * |x|) ^ 2 ≤ C * (1 + x ^ 2)⁻¹ := by
        have hle : B2 / (2 * π * |x|) ^ 2 ≤ B2 / x ^ 2 :=
          div_le_div_of_nonneg_left hB2nn hx2pos hden
        have hle2 : B2 / x ^ 2 ≤ C / (1 + x ^ 2) := by
          rw [div_le_div_iff₀ hx2pos (by positivity)]
          have hx1' : 1 < x ^ 2 := by
            have := sq_abs x
            rw [← this]
            nlinarith [abs_nonneg x]
          simp only [C]
          nlinarith [hB0nn, hB2nn, sq_nonneg x, hx1']
        rw [show C * (1 + x ^ 2)⁻¹ = C / (1 + x ^ 2) by rw [← div_eq_mul_inv]]
        linarith
      calc ‖𝓕 G x‖ ≤ B2 / (2 * π * |x|) ^ 2 := h1
        _ ≤ C * (1 + x ^ 2)⁻¹ := hbound2
  have hIntBound : Integrable (fun x : ℝ => C * (1 + x ^ 2)⁻¹) volume :=
    (integrable_inv_one_add_sq).const_mul C
  have hFmeas : AEStronglyMeasurable (𝓕 G) volume := hFcont.aestronglyMeasurable
  refine Integrable.mono' hIntBound hFmeas (Eventually.of_forall fun x => ?_)
  simpa [mul_comm] using hbound x

/-- Fourier-inversion identity: for smooth compactly supported `G : ℝ → ℂ`,
`∫_t ∫_v G(v) e^{i t v} dv dt = 2π G(0)`. -/
lemma integral_exp_I_mul (G : ℝ → ℂ) (hGc : ContDiff ℝ ∞ G) (hGs : HasCompactSupport G) :
    ∫ t : ℝ, (∫ v : ℝ, G v * Complex.exp (Complex.I * t * v)) = 2 * Real.pi * G 0 := by
  have hGint : Integrable G volume := hGc.continuous.integrable_of_hasCompactSupport hGs
  have hFTint : Integrable (𝓕 G) volume := integrable_fourier_of_contDiff_compact G hGc hGs
  have hInv := Continuous.fourierInv_fourier_eq hGc.continuous hGint hFTint
  have hInv0 : 𝓕⁻ (𝓕 G) 0 = G 0 := congrFun hInv 0
  have hIntF : ∫ w : ℝ, 𝓕 G w = G 0 := by
    rw [Real.fourierInv_eq_fourier_neg, neg_zero, Real.fourier_real_eq_integral_exp_smul] at hInv0
    simpa using hInv0
  have hH : (fun t : ℝ => ∫ v : ℝ, G v * Complex.exp (Complex.I * t * v))
      = fun t : ℝ => 𝓕 G (-t / (2 * π)) := by
    funext t
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr 1 with v
    rw [smul_eq_mul]
    have harg : (↑(-2 * π * v * (-t / (2 * π))) : ℂ) * Complex.I
        = Complex.I * (t : ℂ) * (v : ℂ) := by
      have hreal : (-2 * π * v * (-t / (2 * π))) = v * t := by
        field_simp [Real.pi_ne_zero]
      rw [hreal]
      push_cast
      ring
    rw [harg, mul_comm]
  rw [hH]
  have hcomp := Measure.integral_comp_mul_left
    (fun u : ℝ => 𝓕 G (-u / (2 * π))) (-(2 * π))
  have hcomp' : ∫ x : ℝ, 𝓕 G x
      = |(-(2 * π))⁻¹| • ∫ y : ℝ, 𝓕 G (-y / (2 * π)) := by
    rw [← hcomp]
    congr 1 with x
    have : (-(2 * π)) * x = -(2 * π * x) := by ring
    rw [this]
    congr 1
    field_simp [Real.pi_ne_zero]
  have hcoef : |(-(2 * π))⁻¹| = (2 * π)⁻¹ := by
    rw [inv_neg, abs_neg, abs_of_pos (by positivity)]
  rw [hcoef] at hcomp'
  have hmul := congrArg (fun z : ℂ => (2 * Real.pi : ℝ) • z) hcomp'
  simp only [smul_smul] at hmul
  have hcoef2 : (2 * Real.pi : ℝ) * (2 * Real.pi)⁻¹ = 1 := by
    field_simp [Real.pi_ne_zero]
  rw [hcoef2, one_smul] at hmul
  -- hmul : (2π) • ∫ x, 𝓕 G x = ∫ y, 𝓕 G (-y/(2π))
  rw [← hmul, Complex.real_smul, hIntF]
  push_cast
  ring

/-- Shifted Fourier-inversion identity:
`∫_t ∫_v G(v) e^{i t (v - x)} dv dt = 2π G(x)`. -/
lemma integral_exp_I_mul_sub (G : ℝ → ℂ) (hGc : ContDiff ℝ ∞ G) (hGs : HasCompactSupport G)
    (x : ℝ) :
    ∫ t : ℝ, (∫ v : ℝ, G v * Complex.exp (Complex.I * t * (v - x)))
      = 2 * Real.pi * G x := by
  let Gx : ℝ → ℂ := fun v => G (v + x)
  have hGxc : ContDiff ℝ ∞ Gx := by
    exact hGc.comp (contDiff_id.add contDiff_const)
  have hGxs : HasCompactSupport Gx := by
    simpa [Gx, Function.comp_def] using hGs.comp_homeomorph (Homeomorph.addRight x)
  have hx := integral_exp_I_mul Gx hGxc hGxs
  have hshift : ∀ t : ℝ, (∫ v : ℝ, Gx v * Complex.exp (Complex.I * t * v))
      = ∫ v : ℝ, G v * Complex.exp (Complex.I * t * (v - x)) := by
    intro t
    have hf : (fun v : ℝ => Gx v * Complex.exp (Complex.I * t * v))
        = fun v : ℝ => (fun u : ℝ => G u * Complex.exp (Complex.I * t * (u - x))) (v + x) := by
      funext v
      simp only [Gx]
      congr 2
      push_cast
      ring
    rw [hf]
    exact integral_add_right_eq_self (fun u : ℝ => G u * Complex.exp (Complex.I * t * (u - x))) x
  simp only [hshift] at hx
  simpa [Gx] using hx

/-! ## Part 3: Evaluation of the individual `n`-th term integral -/

lemma vonMangoldt_zero : ArithmeticFunction.vonMangoldt 0 = 0 := by
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff]
  exact not_isPrimePow_zero

lemma complex_log_natCast (n : ℕ) : Complex.log (n : ℂ) = (Real.log n : ℂ) :=
  (Complex.ofReal_log (x := (n : ℝ)) (Nat.cast_nonneg n)).symm

lemma natCast_cpow_neg_of_ne_zero {n : ℕ} (hn : n ≠ 0) (c t : ℝ) :
    (n : ℂ) ^ (-((c : ℂ) + Complex.I * (t : ℂ)))
      = (n : ℂ) ^ (-(c : ℂ)) * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ))) := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hsplit : -((c : ℂ) + Complex.I * (t : ℂ)) = -(c : ℂ) + -(Complex.I * (t : ℂ)) := by ring
  rw [hsplit, Complex.cpow_add _ _ hnC]
  congr 1
  rw [Complex.cpow_def_of_ne_zero hnC]
  congr 1
  rw [complex_log_natCast n]
  ring

/-- The `n`-th term of the Dirichlet series integrated against `Φ`. -/
lemma integral_term_mul_Phi {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c) (n : ℕ) :
    ∫ t : ℝ, LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))
        (c + Complex.I * t) n * Phi g (c + Complex.I * t)
      = 2 * Real.pi * ((ArithmeticFunction.vonMangoldt n : ℂ) / (Real.sqrt n : ℂ)) *
          (g (Real.log n) : ℂ) := by
  by_cases hn : n = 0
  · subst n
    simp only [LSeries.term_zero, zero_mul, integral_zero]
    simp [vonMangoldt_zero]
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    let F : ℝ → ℂ := fun u => (g u : ℂ) * Complex.exp (((c - 1 / 2 : ℝ) : ℂ) * (u : ℂ))
    have hFc : ContDiff ℝ ∞ F := by
      have hlin : ContDiff ℝ ∞ (fun u : ℝ => (((c - 1 / 2 : ℝ) : ℂ) * (u : ℂ))) :=
        (contDiff_const (c := ((c - 1 / 2 : ℝ) : ℂ))).mul Complex.ofRealCLM.contDiff
      exact (contDiff_ofReal_comp hg.contDiff).mul hlin.cexp
    have hFs : HasCompactSupport F := by
      obtain ⟨R, hR0, hR⟩ := hg.exists_support_radius
      apply HasCompactSupport.of_support_subset_isCompact (K := Metric.closedBall (0 : ℝ) R)
        (isCompact_closedBall (0 : ℝ) R)
      intro u hu
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      push Not at hgt
      exact hu (by simp [F, hR u hgt])
    have hpoint : ∀ t : ℝ,
        LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))
            (c + Complex.I * t) n * Phi g (c + Complex.I * t)
          = (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(c : ℂ)) *
              ∫ u : ℝ, F u * Complex.exp (Complex.I * (t : ℂ) * ((u : ℂ) - (Real.log n : ℂ))) := by
      intro t
      have hf0 : (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) 0 = 0 := by
        simp [vonMangoldt_zero]
      have hPhi : Phi g (c + Complex.I * t)
          = ∫ u : ℝ, F u * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) := by
        simp only [Phi, F]
        congr 1 with u
        have hexp : (c + Complex.I * t - 1 / 2) * (u : ℂ)
            = ((c - 1 / 2 : ℝ) : ℂ) * (u : ℂ) + Complex.I * (t : ℂ) * (u : ℂ) := by
          push_cast
          ring
        rw [hexp, Complex.exp_add, ← mul_assoc]
      calc LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))
              (c + Complex.I * t) n * Phi g (c + Complex.I * t)
          = ((ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(c : ℂ)) *
                Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) *
              (∫ u : ℝ, F u * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) := by
              rw [LSeries.term_def₀ hf0, natCast_cpow_neg_of_ne_zero hn, hPhi]
              ring
        _ = (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(c : ℂ)) *
              ∫ u : ℝ, F u * Complex.exp (Complex.I * (t : ℂ) * ((u : ℂ) - (Real.log n : ℂ))) := by
              conv_lhs => rw [← integral_const_mul]
              conv_rhs => rw [← integral_const_mul]
              congr 1 with u
              have hexp : Complex.exp (Complex.I * (t : ℂ) * ((u : ℂ) - (Real.log n : ℂ)))
                  = Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ))) *
                    Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) := by
                rw [← Complex.exp_add]
                congr 1
                ring
              rw [hexp]
              ring
    simp_rw [hpoint]
    have hconst : ∫ t : ℝ,
          (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(c : ℂ)) *
            (∫ u : ℝ, F u * Complex.exp (Complex.I * (t : ℂ) * ((u : ℂ) - (Real.log n : ℂ))))
        = (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(c : ℂ)) *
            ∫ t : ℝ,
              (∫ u : ℝ, F u * Complex.exp (Complex.I * (t : ℂ) * ((u : ℂ) - (Real.log n : ℂ)))) := by
      rw [integral_const_mul]
    rw [hconst, integral_exp_I_mul_sub F hFc hFs (Real.log n)]
    -- simplify the constants
    have hsqrt : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) = Complex.exp ((Real.log n : ℂ) / 2) := by
      have h1 : Real.sqrt (n : ℝ) = Real.exp (Real.log (n : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnpos]
        congr 1
        ring
      rw [h1, Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    have hcpow : (n : ℂ) ^ (-(c : ℂ)) = Complex.exp (-(c * (Real.log n : ℂ))) := by
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), complex_log_natCast n]
      congr 1
      ring
    have hprod : (n : ℂ) ^ (-(c : ℂ)) * Complex.exp (((c - 1 / 2 : ℝ) : ℂ) * (Real.log n : ℂ))
        = ((Real.sqrt (n : ℝ) : ℝ) : ℂ)⁻¹ := by
      rw [hcpow]
      rw [← Complex.exp_add]
      rw [show -(c * (Real.log n : ℂ)) + (((c - 1 / 2 : ℝ) : ℂ) * (Real.log n : ℂ))
          = -((Real.log n : ℂ) / 2) by push_cast; ring]
      rw [Complex.exp_neg, hsqrt]
    simp only [F] at *
    -- now finish by algebra
    have hglog : ((g (Real.log n) : ℂ)) = (g (Real.log n) : ℂ) := rfl
    calc (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(c : ℂ)) *
            (2 * ↑Real.pi * (↑(g (Real.log n)) * Complex.exp (((c - 1 / 2 : ℝ) : ℂ) * (Real.log n : ℂ))))
        = 2 * ↑Real.pi * ((ArithmeticFunction.vonMangoldt n : ℂ) *
            ((n : ℂ) ^ (-(c : ℂ)) * Complex.exp (((c - 1 / 2 : ℝ) : ℂ) * (Real.log n : ℂ)))) *
              (g (Real.log n) : ℂ) := by ring
      _ = 2 * ↑Real.pi * ((ArithmeticFunction.vonMangoldt n : ℂ) /
              ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) * (g (Real.log n) : ℂ) := by
            rw [hprod]
            ring

/-! ## Part 4: Summation and proof of `MellinPerron` -/

local notation "fΛ" => fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)

lemma norm_term_add_I_mul (c t : ℝ) (n : ℕ) :
    ‖LSeries.term fΛ (c + Complex.I * t) n‖ = ‖LSeries.term fΛ (c : ℂ) n‖ := by
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  simp [Complex.add_re]

lemma continuous_term_add_I_mul (s0 : ℂ) (n : ℕ) :
    Continuous (fun t : ℝ => LSeries.term fΛ (s0 + Complex.I * t) n) := by
  by_cases hn : n = 0
  · simp [hn, LSeries.term]
    exact continuous_const
  · have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hfun : (fun t : ℝ => LSeries.term fΛ (s0 + Complex.I * t) n)
        = fun t : ℝ => fΛ n / (n : ℂ) ^ (s0 + Complex.I * t) := by
      funext t; rw [LSeries.term_of_ne_zero hn]
    rw [hfun]
    refine continuous_const.div ?_ ?_
    · simp_rw [Complex.cpow_def_of_ne_zero hne]
      fun_prop
    · intro t
      rw [Complex.cpow_def_of_ne_zero hne]
      exact Complex.exp_ne_zero _

lemma summable_primeSumGen {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / Real.sqrt n *
      (g (Real.log n) + g (-Real.log n))) := by
  have h := (summable_primeSum hg).mul_left 2
  refine h.congr ?_
  intro n
  rw [hg.even (Real.log n)]
  ring

lemma tsum_complex_eq_primeSumGen_half {g : ℝ → ℝ} (hg : EvenRealTest g) :
    (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℂ) / (Real.sqrt n : ℂ)) *
        (g (Real.log n) : ℂ)) = ((primeSumGen g / 2 : ℝ) : ℂ) := by
  let r : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n / Real.sqrt n * g (Real.log n)
  have hr : Summable r := summable_primeSum hg
  have hcomplex : (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℂ) / (Real.sqrt n : ℂ)) *
        (g (Real.log n) : ℂ)) = ∑' n : ℕ, ((r n : ℝ) : ℂ) := by
    apply tsum_congr
    intro n
    simp only [r]
    push_cast
    ring
  rw [hcomplex, ← Complex.ofReal_tsum]
  congr 1
  have hpg : primeSumGen g = ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n *
      (g (Real.log n) + g (-Real.log n)) := rfl
  rw [hpg]
  have hpg2 : (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n *
      (g (Real.log n) + g (-Real.log n))) = 2 * ∑' n : ℕ, r n := by
    have hcongr : (fun n : ℕ => ArithmeticFunction.vonMangoldt n / Real.sqrt n *
        (g (Real.log n) + g (-Real.log n))) = fun n => (2 : ℝ) * r n := by
      funext n
      simp only [r]
      rw [hg.even (Real.log n)]
      ring
    rw [hcongr, tsum_mul_left]
  rw [hpg2]
  ring

lemma neg_logDeriv_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    -logDeriv riemannZeta s = ∑' n : ℕ, LSeries.term fΛ s n := by
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  rw [logDeriv_apply]
  change -(deriv riemannZeta s / riemannZeta s) = LSeries fΛ s
  rw [hL, neg_div]

theorem mellinPerron : MellinPerron := by
  intro g hg c hc
  have hc12 : 1 / 2 < c := by linarith
  obtain ⟨C, hCnn, hCbound⟩ := norm_Phi_le_vertical hg hc12
  have hsumΛ : ∀ t : ℝ, LSeriesSummable fΛ ((c : ℂ) + Complex.I * t) := by
    intro t
    apply ArithmeticFunction.LSeriesSummable_vonMangoldt
    simpa [Complex.add_re] using hc
  have hsumΛc : LSeriesSummable fΛ (c : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc)
  let a : ℕ → ℝ := fun n => ‖LSeries.term fΛ (c : ℂ) n‖
  have ha_sum : Summable a := hsumΛc.norm
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n => norm_nonneg _
  let A : ℝ := ∑' n, a n
  have hAnn : 0 ≤ A := tsum_nonneg ha_nonneg
  let F : ℕ → ℝ → ℂ := fun n t =>
    LSeries.term fΛ (c + Complex.I * t) n * Phi g (c + Complex.I * t)
  have hPhi_cont : Continuous (fun t : ℝ => Phi g (c + Complex.I * t)) :=
    (Phi_differentiable hg).continuous.comp (by fun_prop)
  have hterm_cont : ∀ n, Continuous (fun t : ℝ => LSeries.term fΛ (c + Complex.I * t) n) :=
    fun n => continuous_term_add_I_mul (c : ℂ) n
  have hF_cont : ∀ n, Continuous (F n) := fun n => (hterm_cont n).mul hPhi_cont
  have hnorm_term : ∀ (n : ℕ) (t : ℝ), ‖LSeries.term fΛ (c + Complex.I * t) n‖ = a n :=
    fun n t => norm_term_add_I_mul c t n
  have hF_bound : ∀ n t, ‖F n t‖ ≤ a n * (C / (1 + t ^ 2)) := by
    intro n t
    simp only [F, norm_mul, hnorm_term n t]
    exact mul_le_mul_of_nonneg_left (hCbound t) (ha_nonneg n)
  have hmaj_int_gen : ∀ r : ℝ, Integrable (fun t : ℝ => r * (C / (1 + t ^ 2))) volume := by
    intro r
    have h := ((integrable_inv_one_add_sq).const_mul C).const_mul r
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
  have hmaj_int : ∀ n, Integrable (fun t : ℝ => a n * (C / (1 + t ^ 2))) volume :=
    fun n => hmaj_int_gen (a n)
  have hF_int : ∀ n, Integrable (F n) volume := by
    intro n
    refine Integrable.mono' (hmaj_int n) (hF_cont n).aestronglyMeasurable
      (Eventually.of_forall fun t => hF_bound n t)
  have hint_norm_sum : Summable (fun n : ℕ => ∫ t : ℝ, ‖F n t‖) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg (F n t))
      (fun n => ?_) (ha_sum.mul_right (C * Real.pi))
    have h1 : ∫ t : ℝ, ‖F n t‖ ≤ ∫ t : ℝ, a n * (C / (1 + t ^ 2)) :=
      integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg (F n t))
        (hmaj_int n) (Eventually.of_forall fun t => hF_bound n t)
    have h2 : ∫ t : ℝ, a n * (C / (1 + t ^ 2)) = a n * (C * Real.pi) := by
      rw [show (fun t : ℝ => a n * (C / (1 + t ^ 2))) =
          fun t : ℝ => (a n * C) * (1 + t ^ 2)⁻¹ by
        funext t
        rw [div_eq_mul_inv]
        ring]
      rw [integral_const_mul, integral_univ_inv_one_add_sq]
      ring
    linarith
  have hInter := integral_tsum_of_summable_integral_norm (μ := volume) (F := F) hF_int hint_norm_sum
  have htsum_eq : ∀ t : ℝ, (∑' n, F n t) =
      (-logDeriv riemannZeta (c + Complex.I * t)) * Phi g (c + Complex.I * t) := by
    intro t
    have hs := hsumΛ t
    have h1 : (∑' n, F n t) =
        (∑' n, LSeries.term fΛ (c + Complex.I * t) n) * Phi g (c + Complex.I * t) := by
      simp only [F]
      exact tsum_mul_right
    rw [h1]
    have hL : LSeries fΛ (c + Complex.I * t) =
        - deriv riemannZeta (c + Complex.I * t) / riemannZeta (c + Complex.I * t) := by
      apply ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
      simpa [Complex.add_re] using hc
    rw [show (∑' n, LSeries.term fΛ (c + Complex.I * t) n) =
        LSeries fΛ (c + Complex.I * t) from rfl, hL, logDeriv_apply]
    ring
  let H : ℝ → ℂ := fun t =>
    (-logDeriv riemannZeta (c + Complex.I * t)) * Phi g (c + Complex.I * t)
  have hH_eq : H = fun t : ℝ => ∑' n, F n t := by
    funext t
    exact (htsum_eq t).symm
  have hH_bound : ∀ t : ℝ, ‖H t‖ ≤ A * (C / (1 + t ^ 2)) := by
    intro t
    have hs := hsumΛ t
    have h1 : ‖∑' n, LSeries.term fΛ (c + Complex.I * t) n‖ ≤
        ∑' n, ‖LSeries.term fΛ (c + Complex.I * t) n‖ :=
      norm_tsum_le_tsum_norm hs.norm
    have h2 : (∑' n, ‖LSeries.term fΛ (c + Complex.I * t) n‖) = A := by
      apply tsum_congr
      intro n
      exact hnorm_term n t
    have h3 : ‖H t‖ = ‖∑' n, LSeries.term fΛ (c + Complex.I * t) n‖ *
        ‖Phi g (c + Complex.I * t)‖ := by
      simp only [H, norm_mul]
      rw [neg_logDeriv_eq_tsum (s := (c : ℂ) + Complex.I * t) (by simpa [Complex.add_re] using hc)]
    rw [h3]
    calc ‖∑' n, LSeries.term fΛ (c + Complex.I * t) n‖ * ‖Phi g (c + Complex.I * t)‖
        ≤ (∑' n, ‖LSeries.term fΛ (c + Complex.I * t) n‖) * ‖Phi g (c + Complex.I * t)‖ := by
          exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ A * (C / (1 + t ^ 2)) := by
          rw [h2]
          exact mul_le_mul_of_nonneg_left (hCbound t) hAnn
  have hH_meas : AEStronglyMeasurable H volume := by
    rw [hH_eq]
    have hae : AEMeasurable (fun t : ℝ => ∑' n, F n t) volume := by
      exact AEMeasurable.tsum (μ := volume) (f := fun n t => F n t)
        (fun n => (hF_cont n).aestronglyMeasurable.aemeasurable)
    exact hae.aestronglyMeasurable
  have hH_int : Integrable H volume := by
    refine Integrable.mono' (hmaj_int_gen A) hH_meas (Eventually.of_forall fun t => ?_)
    simpa [mul_comm] using hH_bound t
  have htend_int : Tendsto (fun T : ℝ => ∫ t in (-T)..T, H t) atTop
      (𝓝 (∫ t : ℝ, H t)) :=
    intervalIntegral_tendsto_integral hH_int tendsto_neg_atTop_atBot tendsto_id
  have htend_line : Tendsto (fun T : ℝ => lineIntegralTrunc g c T) atTop
      (𝓝 ((1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, H t)) := by
    have h := htend_int.const_mul (1 / (2 * (Real.pi : ℂ)))
    simpa [lineIntegralTrunc, H, div_eq_mul_inv, mul_assoc] using h
  have hEach : ∀ n : ℕ, ∫ t : ℝ, F n t =
      2 * (Real.pi : ℂ) *
        ((ArithmeticFunction.vonMangoldt n : ℂ) / (Real.sqrt n : ℂ)) * (g (Real.log n) : ℂ) := by
    intro n
    exact integral_term_mul_Phi hg hc n
  have hSumInt : ∫ t : ℝ, H t =
      2 * (Real.pi : ℂ) * ∑' n : ℕ,
        ((ArithmeticFunction.vonMangoldt n : ℂ) / (Real.sqrt n : ℂ)) * (g (Real.log n) : ℂ) := by
    rw [hH_eq, ← hInter]
    have hcongr : (fun n : ℕ => ∫ t : ℝ, F n t) =
        fun n : ℕ => 2 * (Real.pi : ℂ) *
          (((ArithmeticFunction.vonMangoldt n : ℂ) / (Real.sqrt n : ℂ)) * (g (Real.log n) : ℂ)) := by
      funext n
      rw [hEach n]
      ring
    rw [hcongr, tsum_mul_left]
  have hpiC : (2 * (Real.pi : ℂ)) ≠ 0 := by
    apply mul_ne_zero (by norm_num)
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hval : (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, H t = ((primeSumGen g / 2 : ℝ) : ℂ) := by
    rw [hSumInt, ← mul_assoc, one_div_mul_cancel hpiC, one_mul]
    exact tsum_complex_eq_primeSumGen_half hg
  rwa [hval] at htend_line

#print axioms WeilMP.mellinPerron
#check (WeilMP.mellinPerron : WeilContour.MellinPerron)
