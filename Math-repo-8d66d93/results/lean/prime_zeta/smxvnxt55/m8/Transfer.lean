import BohrAP

open Complex Filter Topology MeasureTheory

namespace KKPrimeZeta

lemma norm_exp_I_mul (lam t : ℝ) :
    ‖Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have h1 : Complex.I * (lam : ℂ) * (t : ℂ) = (((lam * t : ℝ)) : ℂ) * Complex.I := by
    rw [Complex.ofReal_mul]; ring
  rw [h1, Complex.re_ofReal_mul, Complex.I_re, mul_zero, Real.exp_zero]

/-- Bohr coefficients pass to uniform limits: if `F N → f` uniformly and all sufficiently
large `N` have the same Bohr coefficient `c` at frequency `lam`, then `f` does too. -/
lemma hasBohrCoeff_of_tendstoUniformly {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ} {lam : ℝ} {c : ℂ}
    (hF : TendstoUniformly F f atTop)
    (hcontF : ∀ N, Continuous (F N)) (hcontf : Continuous f)
    (hcoeff : ∀ᶠ N : ℕ in atTop, HasBohrCoeff (F N) lam c) :
    HasBohrCoeff f lam c := by
  unfold HasBohrCoeff at hcoeff ⊢
  rw [Metric.tendsto_atTop]
  intro eps heps
  rw [Filter.eventually_atTop] at hcoeff
  obtain ⟨N₂, hN₂⟩ := hcoeff
  have hunif := (Metric.tendstoUniformly_iff.mp hF) (eps / 4) (by positivity)
  rw [Filter.eventually_atTop] at hunif
  obtain ⟨N₁, hN₁⟩ := hunif
  let N := max N₁ N₂
  have hNunif : ∀ x : ℝ, ‖f x - F N x‖ ≤ eps / 4 := by
    intro x
    have h := hN₁ N (le_max_left _ _) x
    rw [dist_eq_norm] at h
    exact le_of_lt h
  have hcoeffN := hN₂ N (le_max_right _ _)
  rw [Metric.tendsto_atTop] at hcoeffN
  obtain ⟨T₀, hT₀⟩ := hcoeffN (eps / 2) (by positivity)
  refine ⟨max T₀ 1, fun T hT => ?_⟩
  have hTge : T ≥ T₀ := le_of_max_le_left hT
  have hT1 : 1 ≤ T := le_of_max_le_right hT
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hcont_e : Continuous (fun t : ℝ => Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) := by
    fun_prop
  let e : ℝ → ℂ := fun t => Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))
  let a : ℂ := 1 / (2 * (T : ℂ))
  let A : ℂ := a * ∫ t in (-T)..T, f t * e t
  let B : ℂ := a * ∫ t in (-T)..T, F N t * e t
  let C : ℂ := a * ∫ t in (-T)..T, (f t - F N t) * e t
  have hAB : A - B = C := by
    have heq : (fun t : ℝ => (f t - F N t) * e t)
        = fun t : ℝ => f t * e t - F N t * e t := by
      funext t; ring
    have hsub := intervalIntegral.integral_sub (a := -T) (b := T)
      (f := fun t : ℝ => f t * e t) (g := fun t : ℝ => F N t * e t)
      ((hcontf.mul hcont_e).intervalIntegrable (μ := volume) (-T) T)
      (((hcontF N).mul hcont_e).intervalIntegrable (μ := volume) (-T) T)
    have hInt : (∫ t in (-T)..T, (f t - F N t) * e t)
        = (∫ t in (-T)..T, f t * e t) - ∫ t in (-T)..T, F N t * e t := by
      rw [heq, hsub]
    simp only [A, B, C, a]
    rw [hInt]
    ring
  have hC : ‖C‖ < eps / 2 := by
    have hbound : ∀ t ∈ Set.uIoc (-T) T, ‖(f t - F N t) * e t‖ ≤ eps / 4 := by
      intro t ht
      have he : ‖e t‖ = 1 := norm_exp_I_mul lam t
      rw [norm_mul, he, mul_one]
      exact hNunif t
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    have hlen : |T - (-T)| = 2 * T := by
      rw [show T - (-T) = 2 * T by ring, abs_of_pos (by positivity)]
    rw [hlen] at hint
    have hnorm1 : ‖a‖ = 1 / (2 * T) := by
      simp only [a, norm_div, norm_one, norm_mul]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      have hTnorm : ‖(T : ℂ)‖ = T := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hTpos]
      rw [h2, hTnorm]
    simp only [C]
    calc ‖a * ∫ t in (-T)..T, (f t - F N t) * e t‖
        = ‖a‖ * ‖∫ t in (-T)..T, (f t - F N t) * e t‖ := norm_mul _ _
      _ ≤ (1 / (2 * T)) * ((eps / 4) * (2 * T)) := by
          rw [hnorm1]
          exact mul_le_mul_of_nonneg_left hint (by positivity)
      _ = eps / 4 := by
          rw [mul_comm (eps / 4), ← mul_assoc]
          have h2T : (2 * T : ℝ) ≠ 0 := by positivity
          rw [one_div, inv_mul_cancel₀ h2T, one_mul]
      _ < eps / 2 := by linarith
  have h1 : dist A B < eps / 2 := by
    rw [dist_eq_norm, hAB]
    exact hC
  have h2 : dist B c < eps / 2 := by
    have h := hT₀ T hTge
    simpa [B, a, e] using h
  have hfinal : dist A c < eps :=
    lt_of_le_of_lt (dist_triangle A B c) (by linarith)
  simpa [A, a, e] using hfinal

end KKPrimeZeta
