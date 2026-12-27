import Converse

open Real Filter MeasureTheory Complex
open scoped Topology Convolution ContDiff

open Classical

namespace WeilCV

open WeilEF

/-! ## Closure properties of `EvenRealTest` -/

lemma test_zero : EvenRealTest (fun _ : ℝ => (0 : ℝ)) :=
  ⟨contDiff_const, HasCompactSupport.zero, fun u => rfl⟩

lemma test_add {f g : ℝ → ℝ} (hf : EvenRealTest f) (hg : EvenRealTest g) :
    EvenRealTest (fun u => f u + g u) :=
  ⟨hf.contDiff.add hg.contDiff, hf.compact_support.add hg.compact_support,
    fun u => by simp [hf.even u, hg.even u]⟩

lemma test_sub {f g : ℝ → ℝ} (hf : EvenRealTest f) (hg : EvenRealTest g) :
    EvenRealTest (fun u => f u - g u) :=
  ⟨hf.contDiff.sub hg.contDiff, hf.compact_support.sub hg.compact_support,
    fun u => by simp [hf.even u, hg.even u]⟩

lemma test_neg {f : ℝ → ℝ} (hf : EvenRealTest f) :
    EvenRealTest (fun u => -f u) :=
  ⟨hf.contDiff.neg, hf.compact_support.neg, fun u => by simp [hf.even u]⟩

lemma test_const_mul (c : ℝ) {f : ℝ → ℝ} (hf : EvenRealTest f) :
    EvenRealTest (fun u => c * f u) :=
  ⟨contDiff_const.mul hf.contDiff, hf.compact_support.comp_left (by simp),
    fun u => by simp [hf.even u]⟩

/-! ## Linearity of `Φ` and algebra of `Q_T` and `WeilQ` -/

lemma Phi_zero (s : ℂ) : Phi (fun _ : ℝ => (0 : ℝ)) s = 0 := by
  simp [Phi]

lemma Phi_neg {f : ℝ → ℝ} (hf : EvenRealTest f) (s : ℂ) :
    Phi (fun u => -f u) s = -Phi f s := by
  simp only [Phi]
  have h : (fun u : ℝ => ((-f u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u))
      = fun u : ℝ => -((f u : ℂ) * Complex.exp ((s - 1 / 2) * u)) := by
    ext u; push_cast; ring
  rw [h, integral_neg]

lemma Phi_const_mul (c : ℝ) {f : ℝ → ℝ} (hf : EvenRealTest f) (s : ℂ) :
    Phi (fun u => c * f u) s = (c : ℂ) * Phi f s := by
  simp only [Phi]
  have h : (fun u : ℝ => ((c * f u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u))
      = fun u : ℝ => (c : ℂ) * ((f u : ℂ) * Complex.exp ((s - 1 / 2) * u)) := by
    ext u; push_cast; ring
  rw [h, integral_const_mul]

lemma Phi_add {f g : ℝ → ℝ} (hf : EvenRealTest f) (hg : EvenRealTest g) (s : ℂ) :
    Phi (fun u => f u + g u) s = Phi f s + Phi g s := by
  simp only [Phi]
  have h : (fun u : ℝ => ((f u + g u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u))
      = fun u : ℝ => (f u : ℂ) * Complex.exp ((s - 1 / 2) * u)
          + (g u : ℂ) * Complex.exp ((s - 1 / 2) * u) := by
    ext u; push_cast; ring
  rw [h, integral_add (integrable_Phi_integrand hf s) (integrable_Phi_integrand hg s)]

lemma Phi_sub {f g : ℝ → ℝ} (hf : EvenRealTest f) (hg : EvenRealTest g) (s : ℂ) :
    Phi (fun u => f u - g u) s = Phi f s - Phi g s := by
  simp only [Phi]
  have h : (fun u : ℝ => ((f u - g u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u))
      = fun u : ℝ => (f u : ℂ) * Complex.exp ((s - 1 / 2) * u)
          - (g u : ℂ) * Complex.exp ((s - 1 / 2) * u) := by
    ext u; push_cast; ring
  rw [h, integral_sub (integrable_Phi_integrand hf s) (integrable_Phi_integrand hg s)]

lemma Qtrunc_zero (T : ℝ) : Qtrunc (fun _ : ℝ => (0 : ℝ)) T = 0 := by
  simp [Qtrunc, Phi_zero]

lemma Qtrunc_neg {f : ℝ → ℝ} (hf : EvenRealTest f) (T : ℝ) :
    Qtrunc (fun u => -f u) T = Qtrunc f T := by
  simp only [Qtrunc, Phi_neg hf]
  congr 1 with ρ
  ring

lemma Qtrunc_const_mul (c : ℝ) {f : ℝ → ℝ} (hf : EvenRealTest f) (T : ℝ) :
    Qtrunc (fun u => c * f u) T = (c : ℂ) ^ 2 * Qtrunc f T := by
  simp only [Qtrunc, Phi_const_mul c hf]
  rw [Finset.mul_sum]
  congr 1 with ρ
  ring

lemma Qtrunc_polarized {f g : ℝ → ℝ} (hf : EvenRealTest f) (hg : EvenRealTest g) (T : ℝ) :
    Qtrunc (fun u => f u + g u) T - Qtrunc (fun u => f u - g u) T
      = 4 * ∑ ρ ∈ zeroSet T, Phi f ρ * Phi g ρ := by
  simp only [Qtrunc]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1 with ρ
  rw [Phi_add hf hg, Phi_sub hf hg]
  ring

lemma WeilQ_zero : WeilQ (fun _ : ℝ => (0 : ℝ)) = 0 := by
  have h : IsWeilLimit (fun _ : ℝ => (0 : ℝ)) 0 := by
    simp only [IsWeilLimit, Qtrunc_zero, Complex.zero_re]
    exact tendsto_const_nhds
  rw [WeilQ_eq_of_tendsto h]

lemma WeilQ_neg {f : ℝ → ℝ} (hf : EvenRealTest f) : WeilQ (fun u => -f u) = WeilQ f := by
  obtain ⟨L, hL⟩ := WeilCritLineRe.weilConvergence_unconditional f hf
  have hL' : IsWeilLimit (fun u => -f u) L := by
    simp only [IsWeilLimit] at hL ⊢
    refine hL.congr (fun T => ?_)
    rw [Qtrunc_neg hf]
  rw [WeilQ_eq_of_tendsto hL', WeilQ_eq_of_tendsto hL]

lemma WeilQ_const_mul (c : ℝ) {f : ℝ → ℝ} (hf : EvenRealTest f) :
    WeilQ (fun u => c * f u) = c ^ 2 * WeilQ f := by
  obtain ⟨L, hL⟩ := WeilCritLineRe.weilConvergence_unconditional f hf
  have hL' : IsWeilLimit (fun u => c * f u) (c ^ 2 * L) := by
    simp only [IsWeilLimit] at hL ⊢
    have h1 : Tendsto (fun T : ℝ => (Qtrunc (fun u => c * f u) T).re) atTop
        (𝓝 (c ^ 2 * L)) := by
      have hmul : Tendsto (fun T : ℝ => c ^ 2 * (Qtrunc f T).re) atTop (𝓝 (c ^ 2 * L)) :=
        hL.const_mul (c ^ 2)
      refine hmul.congr (fun T => ?_)
      rw [Qtrunc_const_mul c hf T]
      have hc : (c : ℂ) ^ 2 = ((c ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hc, Complex.re_ofReal_mul]
    exact h1
  rw [WeilQ_eq_of_tendsto hL', WeilQ_eq_of_tendsto hL]

/-! ## The polarized Weil form `B`, positive semidefiniteness and Cauchy–Schwarz -/

/-- The polarized Weil form `B f g = (WeilQ (f + g) - WeilQ (f - g)) / 4`. -/
noncomputable def B (f g : ℝ → ℝ) : ℝ :=
  (WeilQ (fun u => f u + g u) - WeilQ (fun u => f u - g u)) / 4

/-- `B f g` is the limit of the polarized truncated zero sums
`∑_{ρ ∈ zeroSet T} Φ_f(ρ) Φ_g(ρ)`. -/
theorem B_eq_tendsto {f g : ℝ → ℝ} (hf : EvenRealTest f) (hg : EvenRealTest g) :
    Tendsto (fun T : ℝ => (∑ ρ ∈ zeroSet T, Phi f ρ * Phi g ρ).re) atTop (𝓝 (B f g)) := by
  obtain ⟨L₁, hL₁⟩ := WeilCritLineRe.weilConvergence_unconditional (fun u => f u + g u) (test_add hf hg)
  obtain ⟨L₂, hL₂⟩ := WeilCritLineRe.weilConvergence_unconditional (fun u => f u - g u) (test_sub hf hg)
  have h4 : Tendsto (fun T : ℝ =>
      4 * (∑ ρ ∈ zeroSet T, Phi f ρ * Phi g ρ).re) atTop (𝓝 (L₁ - L₂)) := by
    have h := hL₁.sub hL₂
    refine h.congr (fun T => ?_)
    have hp := Qtrunc_polarized hf hg T
    have hre : (4 * (∑ ρ ∈ zeroSet T, Phi f ρ * Phi g ρ).re : ℝ)
        = (4 * ∑ ρ ∈ zeroSet T, Phi f ρ * Phi g ρ : ℂ).re := by
      rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    rw [hre, ← hp, Complex.sub_re]
  have hdiv : Tendsto (fun T : ℝ =>
      (4 * (∑ ρ ∈ zeroSet T, Phi f ρ * Phi g ρ).re) / 4) atTop (𝓝 ((L₁ - L₂) / 4)) :=
    h4.div_const 4
  have hL : B f g = (L₁ - L₂) / 4 := by
    rw [B, WeilQ_eq_of_tendsto hL₁, WeilQ_eq_of_tendsto hL₂]
  rw [hL]
  refine hdiv.congr (fun T => ?_)
  ring

theorem B_self {f : ℝ → ℝ} (hf : EvenRealTest f) : B f f = WeilQ f := by
  unfold B
  have h2 : (fun u : ℝ => f u + f u) = fun u => (2 : ℝ) * f u := by ext u; ring
  have h0 : (fun u : ℝ => f u - f u) = fun _ => (0 : ℝ) := by ext u; ring
  rw [h2, h0, WeilQ_const_mul 2 hf, WeilQ_zero]
  norm_num

theorem B_symm {f g : ℝ → ℝ} (hf : EvenRealTest f) (hg : EvenRealTest g) :
    B f g = B g f := by
  unfold B
  have h1 : (fun u : ℝ => f u + g u) = fun u => g u + f u := by ext u; ring
  have h2 : (fun u : ℝ => f u - g u) = fun u => -(g u - f u) := by ext u; ring
  rw [h1, h2, WeilQ_neg (test_sub hg hf)]

theorem B_add_left {f₁ f₂ g : ℝ → ℝ} (hf₁ : EvenRealTest f₁) (hf₂ : EvenRealTest f₂)
    (hg : EvenRealTest g) : B (fun u => f₁ u + f₂ u) g = B f₁ g + B f₂ g := by
  have h1 := B_eq_tendsto (test_add hf₁ hf₂) hg
  have h2 := B_eq_tendsto hf₁ hg
  have h3 := B_eq_tendsto hf₂ hg
  have hsum : Tendsto (fun T : ℝ => (∑ ρ ∈ zeroSet T, Phi f₁ ρ * Phi g ρ).re
      + (∑ ρ ∈ zeroSet T, Phi f₂ ρ * Phi g ρ).re) atTop (𝓝 (B f₁ g + B f₂ g)) := h2.add h3
  refine tendsto_nhds_unique h1 (hsum.congr (fun T => ?_))
  rw [← Complex.add_re, ← Finset.sum_add_distrib, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun ρ _ => ?_)
  rw [Phi_add hf₁ hf₂, add_mul, Complex.add_re]

theorem B_add_right (f : ℝ → ℝ) {g₁ g₂ : ℝ → ℝ} (hg₁ : EvenRealTest g₁) (hg₂ : EvenRealTest g₂)
    (hf : EvenRealTest f) : B f (fun u => g₁ u + g₂ u) = B f g₁ + B f g₂ := by
  rw [B_symm hf (test_add hg₁ hg₂), B_add_left hg₁ hg₂ hf, B_symm hg₁ hf, B_symm hg₂ hf]

theorem B_smul_left (c : ℝ) {f g : ℝ → ℝ} (hf : EvenRealTest f) (hg : EvenRealTest g) :
    B (fun u => c * f u) g = c * B f g := by
  have h1 := B_eq_tendsto (test_const_mul c hf) hg
  have h2 := B_eq_tendsto hf hg
  have hmul : Tendsto (fun T : ℝ => c * (∑ ρ ∈ zeroSet T, Phi f ρ * Phi g ρ).re) atTop
      (𝓝 (c * B f g)) := h2.const_mul c
  refine tendsto_nhds_unique h1 (hmul.congr (fun T => ?_))
  have : (∑ ρ ∈ zeroSet T, Phi (fun u => c * f u) ρ * Phi g ρ).re
      = c * (∑ ρ ∈ zeroSet T, Phi f ρ * Phi g ρ).re := by
    have hre : (∑ ρ ∈ zeroSet T, Phi (fun u => c * f u) ρ * Phi g ρ)
        = (c : ℂ) * ∑ ρ ∈ zeroSet T, Phi f ρ * Phi g ρ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ρ _ => ?_)
      rw [Phi_const_mul c hf]
      ring
    rw [hre]
    exact Complex.re_ofReal_mul c _
  exact this.symm

theorem B_nonneg {f : ℝ → ℝ} (hpos : WeilPositivity) (hf : EvenRealTest f) : 0 ≤ B f f := by
  rw [B_self hf]
  obtain ⟨L, hL⟩ := WeilCritLineRe.weilConvergence_unconditional f hf
  rw [WeilQ_eq_of_tendsto hL]
  exact hpos f L hf hL

theorem B_smul_right (c : ℝ) {f g : ℝ → ℝ} (hf : EvenRealTest f) (hg : EvenRealTest g) :
    B f (fun u => c * g u) = c * B f g := by
  rw [B_symm hf (test_const_mul c hg), B_smul_left c hg hf, B_symm hf hg]

/-- The quadratic expansion of `B` along the line `f + t g`. -/
theorem B_quadratic (f g : ℝ → ℝ) (hf : EvenRealTest f) (hg : EvenRealTest g) (t : ℝ) :
    B (fun u => f u + t * g u) (fun u => f u + t * g u)
      = B f f + 2 * t * B f g + t ^ 2 * B g g := by
  have hA : B (fun u => f u + t * g u) (fun u => f u + t * g u)
      = B f (fun u => f u + t * g u) + B (fun u => t * g u) (fun u => f u + t * g u) :=
    B_add_left hf (test_const_mul t hg) (test_add hf (test_const_mul t hg))
  have hB : B f (fun u => f u + t * g u) = B f f + B f (fun u => t * g u) :=
    B_add_right f hf (test_const_mul t hg) hf
  have hC : B f (fun u => t * g u) = t * B f g := B_smul_right t hf hg
  have hD : B (fun u => t * g u) (fun u => f u + t * g u)
      = t * B g (fun u => f u + t * g u) :=
    B_smul_left t hg (test_add hf (test_const_mul t hg))
  have hE : B g (fun u => f u + t * g u) = B g f + B g (fun u => t * g u) :=
    B_add_right g hf (test_const_mul t hg) hg
  have hF : B g (fun u => t * g u) = t * B g g := B_smul_right t hg hg
  have hG : B g f = B f g := B_symm hg hf
  rw [hA, hB, hC, hD, hE, hF, hG]
  ring

/-- **Cauchy–Schwarz inequality** for the polarized Weil form under Weil positivity. -/
theorem B_cauchy_schwarz {f g : ℝ → ℝ} (hpos : WeilPositivity) (hf : EvenRealTest f)
    (hg : EvenRealTest g) : B f g ^ 2 ≤ B f f * B g g := by
  have hquad : ∀ t : ℝ, 0 ≤ B f f + 2 * t * B f g + t ^ 2 * B g g := by
    intro t
    rw [← B_quadratic f g hf hg t]
    exact B_nonneg hpos (test_add hf (test_const_mul t hg))
  have hff : 0 ≤ B f f := B_nonneg hpos hf
  have hgg : 0 ≤ B g g := B_nonneg hpos hg
  by_cases h0 : B g g = 0
  · have hfg : B f g = 0 := by
      by_contra hne
      have h := hquad (-(B f f + 1) / (2 * B f g))
      have hmul : 2 * (-(B f f + 1) / (2 * B f g)) * B f g = -(B f f + 1) := by
        field_simp
      rw [hmul, h0] at h
      linarith
    rw [hfg, h0]
    norm_num
  · have hggpos : 0 < B g g := lt_of_le_of_ne hgg (Ne.symm h0)
    have h := hquad (-B f g / B g g)
    have he : B f f + 2 * (-B f g / B g g) * B f g + (-B f g / B g g) ^ 2 * B g g
        = B f f - B f g ^ 2 / B g g := by
      field_simp
      ring
    rw [he] at h
    have h2 : B f g ^ 2 / B g g ≤ B f f := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt hggpos)
    rw [div_mul_cancel₀ _ (ne_of_gt hggpos)] at h3
    linarith [h3]

/-- Vectors of zero `B`-norm are orthogonal to everything (the null space of the form). -/
theorem B_eq_zero_of_self_eq_zero {f g : ℝ → ℝ} (hpos : WeilPositivity) (hf : EvenRealTest f)
    (hg : EvenRealTest g) (h : B g g = 0) : B f g = 0 := by
  have hcs := B_cauchy_schwarz hpos hf hg
  rw [h, mul_zero] at hcs
  nlinarith [sq_nonneg (B f g)]

/-- Triangle inequality for the seminorm `f ↦ √(B f f)`. -/
theorem sqrt_B_triangle {f g : ℝ → ℝ} (hpos : WeilPositivity) (hf : EvenRealTest f)
    (hg : EvenRealTest g) :
    Real.sqrt (B (fun u => f u + g u) (fun u => f u + g u))
      ≤ Real.sqrt (B f f) + Real.sqrt (B g g) := by
  have hff : 0 ≤ B f f := B_nonneg hpos hf
  have hgg : 0 ≤ B g g := B_nonneg hpos hg
  have hcs := B_cauchy_schwarz hpos hf hg
  have hsum : B (fun u => f u + g u) (fun u => f u + g u) = B f f + 2 * B f g + B g g := by
    have h := B_quadratic f g hf hg 1
    simpa using h
  have hfg_le : B f g ≤ Real.sqrt (B f f * B g g) := by
    have h1 : B f g ≤ |B f g| := le_abs_self _
    have h2 : |B f g| = Real.sqrt ((B f g) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    have h3 : Real.sqrt ((B f g) ^ 2) ≤ Real.sqrt (B f f * B g g) := Real.sqrt_le_sqrt hcs
    linarith
  have hsq : (Real.sqrt (B f f) + Real.sqrt (B g g)) ^ 2
      = B f f + B g g + 2 * Real.sqrt (B f f * B g g) := by
    rw [add_sq, Real.sq_sqrt hff, Real.sq_sqrt hgg, Real.sqrt_mul hff]
    ring
  have hle : B (fun u => f u + g u) (fun u => f u + g u)
      ≤ (Real.sqrt (B f f) + Real.sqrt (B g g)) ^ 2 := by
    rw [hsum, hsq]
    linarith
  calc Real.sqrt (B (fun u => f u + g u) (fun u => f u + g u))
      ≤ Real.sqrt ((Real.sqrt (B f f) + Real.sqrt (B g g)) ^ 2) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt (B f f) + Real.sqrt (B g g) := by
        rw [Real.sqrt_sq (by positivity)]

/-- Homogeneity of the `B`-seminorm. -/
theorem sqrt_B_const_mul (c : ℝ) {f : ℝ → ℝ} (hf : EvenRealTest f) :
    Real.sqrt (B (fun u => c * f u) (fun u => c * f u)) = |c| * Real.sqrt (B f f) := by
  have h : B (fun u => c * f u) (fun u => c * f u) = c ^ 2 * B f f := by
    rw [B_self (test_const_mul c hf), B_self hf, WeilQ_const_mul c hf]
  rw [h]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]

/-- A convolution square `convSelf g` is an even real test function and its Weil value is
nonnegative under Weil positivity. -/
theorem B_convSelf_nonneg {g : ℝ → ℝ} (hpos : WeilPositivity) (hg : EvenRealTest g) :
    0 ≤ B (convSelf g) (convSelf g) :=
  B_nonneg hpos (convSelf_evenRealTest hg)

/-- Under Weil positivity every convolution square has nonnegative Weil value. -/
theorem WeilQ_convSelf_nonneg {g : ℝ → ℝ} (hpos : WeilPositivity) (hg : EvenRealTest g) :
    0 ≤ WeilQ (convSelf g) := by
  rw [← B_self (convSelf_evenRealTest hg)]
  exact B_convSelf_nonneg hpos hg

end WeilCV
