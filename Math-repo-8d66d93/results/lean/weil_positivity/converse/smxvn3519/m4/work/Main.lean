import Negative

open Real Filter MeasureTheory Complex
open scoped Topology Convolution ContDiff

open Classical

namespace WeilCV

open WeilEF

/-- The key trigonometric computation: with `u₀ = π/(2|γ|)` and `x = (δ + iγ) u₀`, the real
part of `(e^x + e^{-x})²` equals `2 - 2 cosh (2 δ u₀)`. -/
lemma re_sq_exp_add_exp_neg (δ γ u₀ : ℝ) (hγ : γ ≠ 0) (hu₀ : u₀ = Real.pi / (2 * |γ|)) :
    ((Complex.exp (((δ : ℂ) + (γ : ℂ) * Complex.I) * u₀) +
      Complex.exp (-(((δ : ℂ) + (γ : ℂ) * Complex.I) * u₀))) ^ 2).re
      = 2 - 2 * Real.cosh (2 * δ * u₀) := by
  set x : ℂ := ((δ : ℂ) + (γ : ℂ) * Complex.I) * u₀ with hx
  have hγu : γ * u₀ = Real.pi / 2 ∨ γ * u₀ = -Real.pi / 2 := by
    rw [hu₀]
    rcases lt_or_gt_of_ne hγ with h | h
    · right
      rw [abs_of_neg h]
      field_simp
    · left
      rw [abs_of_pos h]
      field_simp
  have h2γu : (2 : ℝ) * γ * u₀ = Real.pi ∨ (2 : ℝ) * γ * u₀ = -Real.pi := by
    rcases hγu with h | h
    · left; rw [show (2 : ℝ) * γ * u₀ = 2 * (γ * u₀) by ring, h]; ring
    · right; rw [show (2 : ℝ) * γ * u₀ = 2 * (γ * u₀) by ring, h]; ring
  have h2x : (2 : ℂ) * x = ((2 * δ * u₀ : ℝ) : ℂ) + ((2 * γ * u₀ : ℝ) : ℂ) * Complex.I := by
    rw [hx]; push_cast; ring
  have hexp2 : Complex.exp (2 * x) = -((Real.exp (2 * δ * u₀) : ℝ) : ℂ) := by
    rw [h2x, Complex.exp_add]
    have hlast : Complex.exp (((2 * γ * u₀ : ℝ) : ℂ) * Complex.I) = -1 := by
      rcases h2γu with h | h
      · rw [h]; exact Complex.exp_pi_mul_I
      · rw [h]; push_cast
        simpa [neg_mul] using Complex.exp_neg_pi_mul_I
    rw [hlast, mul_neg_one, Complex.ofReal_exp]
  have hexpneg2 : Complex.exp (-(2 * x)) = -((Real.exp (-(2 * δ * u₀)) : ℝ) : ℂ) := by
    have h : -(2 * x) = ((-(2 * δ * u₀) : ℝ) : ℂ) + ((-(2 * γ * u₀) : ℝ) : ℂ) * Complex.I := by
      rw [h2x]; push_cast; ring
    rw [h, Complex.exp_add]
    have hlast : Complex.exp (((-(2 * γ * u₀) : ℝ) : ℂ) * Complex.I) = -1 := by
      rcases h2γu with h | h
      · rw [h]; push_cast
        simpa [neg_mul] using Complex.exp_neg_pi_mul_I
      · rw [h]; push_cast
        simpa using Complex.exp_pi_mul_I
    rw [hlast, mul_neg_one, Complex.ofReal_exp]
  have hexpand : (Complex.exp x + Complex.exp (-x)) ^ 2
      = Complex.exp (2 * x) + 2 + Complex.exp (-(2 * x)) := by
    have h1 : Complex.exp (-x) = (Complex.exp x)⁻¹ := Complex.exp_neg x
    have h2 : Complex.exp (2 * x) = Complex.exp x ^ 2 := by
      rw [show (2 : ℂ) * x = x + x by ring, Complex.exp_add]; ring
    have h3 : Complex.exp (-(2 * x)) = (Complex.exp x ^ 2)⁻¹ := by
      rw [Complex.exp_neg, h2]
    rw [h1, h2, h3]
    have hne : Complex.exp x ≠ 0 := Complex.exp_ne_zero x
    field_simp
    ring
  rw [hexpand, hexp2, hexpneg2]
  have hfinal : -((Real.exp (2 * δ * u₀) : ℝ) : ℂ) + 2 +
      -((Real.exp (-(2 * δ * u₀)) : ℝ) : ℂ) = ((2 - 2 * Real.cosh (2 * δ * u₀) : ℝ) : ℂ) := by
    rw [Real.cosh_eq]
    push_cast
    ring
  rw [hfinal, Complex.ofReal_re]

/-- **Explicit two-bump test function with negative contribution at an off-line zero.** If `ρ₀`
is a nontrivial zero of `ζ` with `Re ρ₀ ≠ 1/2` and `Im ρ₀ ≠ 0`, then for the two-bump family
`twoBump ε u₀` with `u₀ = π/(2|Im ρ₀|)` there is a width `ε > 0` with `Re (Φ_f(ρ₀)²) < 0`. -/
theorem exists_twoBump_negative_contribution {ρ₀ : ℂ} (hρ : NontrivialZero ρ₀)
    (hre : ρ₀.re ≠ 1 / 2) (him : ρ₀.im ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ (Phi (twoBump ε (Real.pi / (2 * |ρ₀.im|))) ρ₀ ^ 2).re < 0 := by
  set δ : ℝ := ρ₀.re - 1 / 2 with hδdef
  set γ : ℝ := ρ₀.im with hγdef
  have hδ : δ ≠ 0 := by
    rw [hδdef]
    intro h
    exact hre (by linarith)
  have hγ : γ ≠ 0 := by simpa [hγdef] using him
  set w : ℂ := ρ₀ - 1 / 2 with hwdef
  have hw : w = (δ : ℂ) + (γ : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [w, δ, γ]
  set u₀ : ℝ := Real.pi / (2 * |γ|) with hu₀def
  have hu₀pos : 0 < u₀ := by
    rw [hu₀def]
    have : 0 < |γ| := abs_pos.mpr hγ
    positivity
  set A : ℂ := Complex.exp (w * u₀) + Complex.exp (-(w * u₀)) with hAdef
  have hA2 : (A ^ 2).re = 2 - 2 * Real.cosh (2 * δ * u₀) := by
    have h := re_sq_exp_add_exp_neg δ γ u₀ hγ hu₀def
    rw [← hw] at h
    exact h
  have hA2neg : (A ^ 2).re < 0 := by
    rw [hA2]
    have h1 : 1 < Real.cosh (2 * δ * u₀) := by
      rw [Real.one_lt_cosh]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hδ) (ne_of_gt hu₀pos)
    linarith
  have hAne : A ≠ 0 := by
    intro h0
    rw [h0] at hA2neg
    simp at hA2neg
  have hJ : Tendsto (fun ε : ℝ => J (ε * w)) (𝓝[>] (0:ℝ)) (𝓝 (J 0)) := tendsto_J_mul w
  have hlim : Tendsto (fun ε : ℝ => (A ^ 2 * (J (ε * w)) ^ 2).re) (𝓝[>] (0:ℝ))
      (𝓝 ((A ^ 2).re * bumpIntegral ^ 2)) := by
    have hsq : Tendsto (fun ε : ℝ => (J (ε * w)) ^ 2) (𝓝[>] (0:ℝ)) (𝓝 ((J 0) ^ 2)) :=
      hJ.pow 2
    have hprod : Tendsto (fun ε : ℝ => A ^ 2 * (J (ε * w)) ^ 2) (𝓝[>] (0:ℝ))
        (𝓝 (A ^ 2 * (J 0) ^ 2)) := tendsto_const_nhds.mul hsq
    have hre := (Complex.continuous_re.tendsto _).comp hprod
    have hval : (A ^ 2 * (J 0) ^ 2).re = (A ^ 2).re * bumpIntegral ^ 2 := by
      rw [J_zero, ← Complex.ofReal_pow, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rwa [hval] at hre
  have hvalneg : (A ^ 2).re * bumpIntegral ^ 2 < 0 := by
    have h1 : (A ^ 2).re < 0 := hA2neg
    have h2 : (0 : ℝ) < bumpIntegral ^ 2 := pow_pos bumpIntegral_pos 2
    exact mul_neg_of_neg_of_pos h1 h2
  have hev : ∀ᶠ (ε : ℝ) in 𝓝[>] (0:ℝ), (A ^ 2 * (J (ε * w)) ^ 2).re < 0 :=
    hlim.eventually (eventually_lt_nhds (α := ℝ) hvalneg)
  have hex : ∃ ε : ℝ, (A ^ 2 * (J (ε * w)) ^ 2).re < 0 ∧ 0 < ε :=
    Filter.Eventually.exists (hev.and self_mem_nhdsWithin)
  obtain ⟨ε, hεneg, hεpos⟩ := hex
  refine ⟨ε, hεpos, ?_⟩
  have hΦ : Phi (twoBump ε u₀) ρ₀ = (ε : ℂ) * A * J (ε * w) := by
    rw [Phi_twoBump hεpos ρ₀, ← hwdef, hAdef]
  rw [hΦ]
  have hsq : ((ε : ℂ) * A * J (ε * w)) ^ 2 = ((ε ^ 2 : ℝ) : ℂ) * (A ^ 2 * (J (ε * w)) ^ 2) := by
    push_cast
    ring
  rw [hsq, Complex.re_ofReal_mul]
  exact mul_neg_of_pos_of_neg (pow_pos hεpos 2) hεneg

/-- **Existence of an even real test function with negative contribution at an off-line zero.**
If `ρ₀` is a nontrivial zero of `ζ` with `Re ρ₀ ≠ 1/2` and `Im ρ₀ ≠ 0`, then some even real
`C^∞` compactly supported test function `f` has `Re (Φ_f(ρ₀)²) < 0`. -/
theorem exists_negative_contribution {ρ₀ : ℂ} (hρ : NontrivialZero ρ₀) (hre : ρ₀.re ≠ 1 / 2)
    (him : ρ₀.im ≠ 0) :
    ∃ f : ℝ → ℝ, EvenRealTest f ∧ (Phi f ρ₀ ^ 2).re < 0 := by
  obtain ⟨ε, hεpos, hneg⟩ := exists_twoBump_negative_contribution hρ hre him
  exact ⟨twoBump ε (Real.pi / (2 * |ρ₀.im|)),
    twoBump_evenRealTest hεpos (by have h : 0 < |ρ₀.im| := abs_pos.mpr him; positivity), hneg⟩

end WeilCV
