import WeilEFBase

open Real Filter MeasureTheory Complex
open scoped Topology ContDiff FourierTransform

open Classical

namespace WeilEF

/-! ## The continuous vertical-line model

The zero sum of Weil's criterion sums over a *discrete* multiset of zeros. This file
records an explicit continuous model showing that positivity alone does not force the
"zeros" onto the critical line: if one replaces the zero multiset by the full vertical
line `Re s = σ` with Lebesgue measure, then for every even real test function `f`

  `∫_t (Φ_f(σ + i t))^2 dt = 2π ∫_u f(u)^2 du ≥ 0`

for every `σ : ℝ`, including `σ ≠ 1/2`. Thus any proof of `WeilConverse` must use
discreteness/arithmetic of the zeta zeros, not merely symmetry and positivity. -/

/-- The modulated real-line kernel `u ↦ f(u) exp((σ - 1/2) u)` whose Fourier transform
is `t ↦ Φ_f(σ + i t)`. -/
noncomputable def lineKernel (σ : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℂ :=
  (f u : ℂ) * Complex.exp (((σ : ℂ) - 1 / 2) * (u : ℂ))

lemma lineKernel_contDiff (σ : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (lineKernel σ f) := by
  unfold lineKernel
  have h1 : ContDiff ℝ ∞ (fun u : ℝ => (f u : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hlin : ContDiff ℝ ∞ (fun u : ℝ => (((σ : ℂ) - 1 / 2) * (u : ℂ))) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  exact h1.mul hlin.cexp

lemma lineKernel_hasCompactSupport (σ : ℝ) {f : ℝ → ℝ} (hs : HasCompactSupport f) :
    HasCompactSupport (lineKernel σ f) := by
  unfold lineKernel
  have h1 : HasCompactSupport (fun u : ℝ => (f u : ℂ)) :=
    HasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) hs (by simp)
  exact h1.mul_right (f' := fun u : ℝ => Complex.exp (((σ : ℂ) - 1 / 2) * (u : ℂ)))

lemma lineKernel_integrable (σ : ℝ) {f : ℝ → ℝ} (hf : EvenRealTest f) :
    Integrable (lineKernel σ f) :=
  (lineKernel_contDiff σ hf.contDiff).continuous.integrable_of_hasCompactSupport
    (lineKernel_hasCompactSupport σ hf.compact_support)

/-- `Φ_f(σ + i t)` is the Fourier transform of `lineKernel σ f` at `-t/(2π)`. -/
lemma Phi_eq_fourier_lineKernel (σ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    Phi f ((σ : ℂ) + Complex.I * t) = 𝓕 (lineKernel σ f) (-t / (2 * Real.pi)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold Phi lineKernel
  congr 1 with u
  simp only [smul_eq_mul]
  have hexp : Complex.exp (↑(-2 * Real.pi * u * (-t / (2 * Real.pi))) * Complex.I) *
        Complex.exp (((σ : ℂ) - 1 / 2) * (u : ℂ))
      = Complex.exp (((σ : ℂ) + Complex.I * t - 1 / 2) * (u : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  rw [← hexp]
  ring

/-- The Schwartz-space version of `lineKernel σ f`. -/
noncomputable def lineKernelSchwartz (σ : ℝ) {f : ℝ → ℝ} (hf : EvenRealTest f) :
    SchwartzMap ℝ ℂ :=
  (lineKernel_hasCompactSupport σ hf.compact_support).toSchwartzMap
    (lineKernel_contDiff σ hf.contDiff)

lemma lineKernelSchwartz_coe (σ : ℝ) {f : ℝ → ℝ} (hf : EvenRealTest f) :
    ⇑(lineKernelSchwartz σ hf) = lineKernel σ f := rfl

/-- `∫ (𝓕 lineKernel)^2 = ∫ lineKernel(u) lineKernel(-u)` via Schwartz-space Fourier
self-adjointness and Fourier inversion. -/
lemma integral_lineKernel_fourier_sq (σ : ℝ) {f : ℝ → ℝ} (hf : EvenRealTest f) :
    (∫ ξ : ℝ, (𝓕 (lineKernel σ f) ξ) * (𝓕 (lineKernel σ f) ξ))
      = ∫ u : ℝ, lineKernel σ f u * lineKernel σ f (-u) := by
  let h : SchwartzMap ℝ ℂ := lineKernelSchwartz σ hf
  let hF : SchwartzMap ℝ ℂ := (𝓕 h : SchwartzMap ℝ ℂ)
  have hcoe : ⇑h = lineKernel σ f := rfl
  have hfourier : ⇑(hF : SchwartzMap ℝ ℂ) = 𝓕 (lineKernel σ f) := by
    have h1 : ⇑((𝓕 h : SchwartzMap ℝ ℂ)) = 𝓕 (h : ℝ → ℂ) := by
      rw [SchwartzMap.fourier_coe]
    simpa only [hF, hcoe] using h1
  have hkey := SchwartzMap.integral_fourier_mul_eq h hF
  have hFF : ∀ x : ℝ, ((𝓕 hF : SchwartzMap ℝ ℂ) : ℝ → ℂ) x = h (-x) := by
    intro x
    have hpair : (𝓕⁻ hF) = h := FourierPair.fourierInv_fourier_eq h
    have h1 : (𝓕⁻ hF) (-x) = h (-x) := by rw [hpair]
    have h2 : (𝓕⁻ hF) (-x) = ((𝓕 hF : SchwartzMap ℝ ℂ) : ℝ → ℂ) x := by
      have hcoeeq : (𝓕⁻ hF) = 𝓕⁻ (hF : ℝ → ℂ) := SchwartzMap.fourierInv_coe hF
      rw [hcoeeq, Real.fourierInv_eq_fourier_neg, neg_neg]
      exact (congrFun (SchwartzMap.fourier_coe hF) x).symm
    exact h2.symm.trans h1
  have hstep1 : (∫ ξ : ℝ, (𝓕 (lineKernel σ f) ξ) * (𝓕 (lineKernel σ f) ξ))
      = ∫ ξ : ℝ, ((𝓕 h : SchwartzMap ℝ ℂ) : ℝ → ℂ) ξ * hF ξ := by
    congr 1 with ξ
  have hstep2 : (∫ ξ : ℝ, ((𝓕 h : SchwartzMap ℝ ℂ) : ℝ → ℂ) ξ * hF ξ)
      = ∫ x : ℝ, h x * ((𝓕 hF : SchwartzMap ℝ ℂ) : ℝ → ℂ) x := hkey
  have hstep3 : (∫ x : ℝ, h x * ((𝓕 hF : SchwartzMap ℝ ℂ) : ℝ → ℂ) x)
      = ∫ x : ℝ, h x * h (-x) := by
    congr 1 with x
    rw [hFF x]
  have hstep4 : (∫ x : ℝ, h x * h (-x))
      = ∫ u : ℝ, lineKernel σ f u * lineKernel σ f (-u) := by
    congr 1 with u
  exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

/-- Evaluation of the kernel product: `lineKernel σ f u * lineKernel σ f (-u) = f(u)^2`. -/
lemma lineKernel_mul_neg (σ : ℝ) {f : ℝ → ℝ} (hf : EvenRealTest f) (u : ℝ) :
    lineKernel σ f u * lineKernel σ f (-u) = (((f u) ^ 2 : ℝ) : ℂ) := by
  unfold lineKernel
  rw [hf.even u]
  set e : ℂ := Complex.exp (((σ : ℂ) - 1 / 2) * (u : ℂ)) with he
  have hneg : (((σ : ℂ) - 1 / 2) * ((-u : ℝ) : ℂ))
      = -(((σ : ℂ) - 1 / 2) * (u : ℂ)) := by
    push_cast; ring
  rw [hneg, Complex.exp_neg]
  have hfu : ((f u : ℝ) : ℂ) * (f u : ℂ) = (((f u) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  calc (f u : ℂ) * e * ((f u : ℂ) * e⁻¹)
      = ((f u : ℂ) * (f u : ℂ)) * (e * e⁻¹) := by ring
    _ = ((f u : ℂ) * (f u : ℂ)) * 1 := by rw [mul_inv_cancel₀ (Complex.exp_ne_zero _)]
    _ = (((f u) ^ 2 : ℝ) : ℂ) := by rw [mul_one, hfu]

/-- **Continuous-line model identity**: for every `σ` (in particular `σ ≠ 1/2`),
`∫_t (Φ_f(σ + i t))^2 dt = 2π ∫_u f(u)^2 du ≥ 0`. -/
theorem continuousLine_model (σ : ℝ) {f : ℝ → ℝ} (hf : EvenRealTest f) :
    (∫ t : ℝ, (Phi f ((σ : ℂ) + Complex.I * t)) ^ 2)
      = ((2 * Real.pi * ∫ u : ℝ, (f u) ^ 2 : ℝ) : ℂ) := by
  have hrew : (fun t : ℝ => (Phi f ((σ : ℂ) + Complex.I * t)) ^ 2)
      = fun t : ℝ => (𝓕 (lineKernel σ f) (-t / (2 * Real.pi))) ^ 2 := by
    ext t
    rw [Phi_eq_fourier_lineKernel]
  rw [hrew]
  -- change of variables t = -(2π) ξ
  have hchange : (∫ t : ℝ, (𝓕 (lineKernel σ f) (-t / (2 * Real.pi))) ^ 2)
      = (2 * Real.pi : ℝ) • ∫ ξ : ℝ, (𝓕 (lineKernel σ f) ξ) ^ 2 := by
    let g : ℝ → ℂ := fun t => (𝓕 (lineKernel σ f) (-t / (2 * Real.pi))) ^ 2
    have h := MeasureTheory.Measure.integral_comp_mul_left g (-(2 * Real.pi))
    have hg : ∀ x : ℝ, g ((-(2 * Real.pi)) * x) = (𝓕 (lineKernel σ f) x) ^ 2 := by
      intro x
      simp only [g]
      have hx : (-((-(2 * Real.pi)) * x) / (2 * Real.pi)) = x := by
        field_simp
      rw [hx]
    have h2 : (∫ x : ℝ, g ((-(2 * Real.pi)) * x))
        = ∫ x : ℝ, (𝓕 (lineKernel σ f) x) ^ 2 := by
      congr 1 with x
      exact hg x
    rw [h2] at h
    have hpi2 : (0 : ℝ) < 2 * Real.pi := by positivity
    have habs : |((-(2 * Real.pi))⁻¹ : ℝ)| = (2 * Real.pi)⁻¹ := by
      rw [abs_inv, abs_neg, abs_of_pos hpi2]
    rw [habs] at h
    -- h : ∫ x, (𝓕 ... x)^2 = (2π)⁻¹ • ∫ y, g y
    calc (∫ t : ℝ, g t)
        = (2 * Real.pi : ℝ) • ((2 * Real.pi)⁻¹ • ∫ t : ℝ, g t) := by
          rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hpi2), one_smul]
      _ = (2 * Real.pi : ℝ) • ∫ ξ : ℝ, (𝓕 (lineKernel σ f) ξ) ^ 2 := by
          rw [← h]
  rw [hchange]
  have hsq := integral_lineKernel_fourier_sq σ hf
  have hsq' : (∫ ξ : ℝ, (𝓕 (lineKernel σ f) ξ) ^ 2)
      = ((∫ u : ℝ, (f u) ^ 2 : ℝ) : ℂ) := by
    have hsq2 : (∫ ξ : ℝ, (𝓕 (lineKernel σ f) ξ) ^ 2)
        = ∫ ξ : ℝ, (𝓕 (lineKernel σ f) ξ) * (𝓕 (lineKernel σ f) ξ) := by
      congr 1 with ξ
      rw [sq]
    rw [hsq2, hsq]
    have hpt : (fun u : ℝ => lineKernel σ f u * lineKernel σ f (-u))
        = fun u : ℝ => (((f u) ^ 2 : ℝ) : ℂ) := by
      ext u
      exact lineKernel_mul_neg σ hf u
    rw [hpt]
    exact integral_ofReal
  rw [Complex.real_smul, hsq']
  push_cast
  ring

/-- Real-part form of the continuous-line model: positivity holds even for an off-line
vertical line. -/
theorem continuousLine_model_nonneg (σ : ℝ) {f : ℝ → ℝ} (hf : EvenRealTest f) :
    0 ≤ (∫ t : ℝ, (Phi f ((σ : ℂ) + Complex.I * t)) ^ 2).re := by
  rw [continuousLine_model σ hf]
  simp only [Complex.ofReal_re]
  have : 0 ≤ ∫ u : ℝ, (f u) ^ 2 := integral_nonneg (fun u => sq_nonneg (f u))
  positivity

/-- The positivity property of the continuous vertical-line model at height `σ`. -/
def ContinuousLineModelPositivity (σ : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, EvenRealTest f →
    0 ≤ (∫ t : ℝ, (Phi f ((σ : ℂ) + Complex.I * t)) ^ 2).re

/-- Every continuous vertical line, including an off-critical-line one (`σ ≠ 1/2`),
satisfies the Weil positivity inequality. -/
theorem continuousLineModel_positivity (σ : ℝ) : ContinuousLineModelPositivity σ :=
  fun _ hf => continuousLine_model_nonneg σ hf

end WeilEF
