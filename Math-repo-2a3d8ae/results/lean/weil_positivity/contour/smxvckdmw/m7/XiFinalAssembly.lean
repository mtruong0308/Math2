import ZetaLogDeriv
import GoodHeight
import XiBound

open Real Filter MeasureTheory Complex Metric
open scoped Topology

open Classical

namespace WeilXiBound

/-- **Good-height growth bound** from the two analytic inputs: the lower bound for `‖ξ‖`
off the zeros, and the digamma growth bound. -/
theorem goodHeightGrowthBound_of (h1 : XiLogNormLowerBound) (h2 : DigammaGrowthBound) :
    WeilCritLineRe.GoodHeightGrowthBound := by
  intro c hc
  obtain ⟨Cxi, hCxi, hloc⟩ := local_xi_logDeriv_bound h1
  obtain ⟨Cd, hCd, hdig⟩ := h2 (c / 2)
  refine ⟨Cxi * (c + 1) ^ 6 + Cd + 4, by positivity, 6, fun T hT hgood σ hσ1 hσ2 => ?_⟩
  have hTpos : 0 < T := by linarith
  have hdist : ∀ τ : ℝ, |τ| = T → ∀ ρ : ℂ, XiBasic.xi ρ = 0 →
      ‖(σ : ℂ) + (τ : ℂ) * I‖ ^ (-2 : ℝ) ≤ ‖((σ : ℂ) + (τ : ℂ) * I) - ρ‖ := by
    intro τ hτ ρ hρ
    have hρ' : WeilEF.NontrivialZero ρ := TargetA.xi_eq_zero_iff_nontrivialZero.mp hρ
    have hdist1 : 1 / T ^ 2 ≤ |T - (|ρ.im|)| := hgood ρ hρ'
    have h2 : |T - (|ρ.im|)| ≤ |τ - ρ.im| := by
      rw [← hτ]
      exact abs_abs_sub_abs_le_abs_sub τ ρ.im
    have h3 : |τ - ρ.im| = |(((σ : ℂ) + (τ : ℂ) * I) - ρ).im| := by simp
    have h4 : |(((σ : ℂ) + (τ : ℂ) * I) - ρ).im| ≤ ‖((σ : ℂ) + (τ : ℂ) * I) - ρ‖ :=
      Complex.abs_im_le_norm _
    have hnorm_ge : |τ| ≤ ‖(σ : ℂ) + (τ : ℂ) * I‖ := by
      have hh := Complex.abs_im_le_norm ((σ : ℂ) + (τ : ℂ) * I)
      simpa using hh
    have hinv : ‖(σ : ℂ) + (τ : ℂ) * I‖ ^ (-2 : ℝ) ≤ 1 / T ^ 2 := by
      rw [Real.rpow_neg (norm_nonneg _), ← one_div]
      have hsq : T ^ 2 ≤ ‖(σ : ℂ) + (τ : ℂ) * I‖ ^ 2 := by
        have hge : T ≤ ‖(σ : ℂ) + (τ : ℂ) * I‖ := by rw [← hτ]; exact hnorm_ge
        nlinarith [hge, hTpos.le]
      rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      exact one_div_le_one_div_of_le (by positivity) hsq
    linarith
  have hbound : ∀ τ : ℝ, |τ| = T →
      ‖logDeriv riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
        (Cxi * (c + 1) ^ 6 + Cd + 4) * T ^ (6:ℝ) := by
    intro τ hτ
    set s : ℂ := (σ : ℂ) + (τ : ℂ) * I with hsdef
    have hsre : s.re = σ := by simp [hsdef]
    have hsim : s.im = τ := by simp [hsdef]
    have hs0 : 0 < s.re := by rw [hsre]; linarith
    have hs1 : s ≠ 1 := by
      intro h
      have h1 := congrArg Complex.im h
      rw [hsim] at h1
      simp at h1
      have h2 : |τ| = 0 := by rw [h1, abs_zero]
      linarith [hτ, hT]
    have hnorm_ge : T ≤ ‖s‖ := by
      have h := Complex.abs_im_le_norm s
      rw [hsim] at h
      calc T = |τ| := hτ.symm
        _ ≤ ‖s‖ := h
    have hsnorm3 : 3 ≤ ‖s‖ := by linarith
    have hζ : riemannZeta s ≠ 0 := by
      intro hz
      by_cases hσlt : σ < 1
      · have hnt : WeilEF.NontrivialZero s := by
          refine ⟨mem_riemannZetaZeros.mpr hz, hs1, ?_⟩
          rintro ⟨n, hn⟩
          have hre := congrArg Complex.re hn
          rw [hsre] at hre
          have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
          simp at hre
          linarith
        have hg := hgood s hnt
        have himeq : |s.im| = T := by rw [hsim, hτ]
        rw [himeq] at hg
        have hzero : |T - T| = 0 := by simp
        rw [hzero] at hg
        have : (0:ℝ) < 1 / T ^ 2 := by positivity
        linarith
      · push Not at hσlt
        exact riemannZeta_ne_zero_of_one_le_re (by rw [hsre]; exact hσlt) hz
    have hdist_s : ∀ ρ : ℂ, XiBasic.xi ρ = 0 → ‖s‖ ^ (-2 : ℝ) ≤ ‖s - ρ‖ := by
      intro ρ hρ
      have := hdist τ hτ ρ hρ
      simpa [hsdef] using this
    have hloc_s := hloc s hsnorm3 hdist_s
    have hlog := logDeriv_zeta_eq hs0 hs1 hζ
    rw [hlog]
    have hnorm_s : ‖s‖ ≤ (c + 1) * T := by
      calc ‖s‖ ≤ ‖(σ : ℂ)‖ + ‖(τ : ℂ) * I‖ := norm_add_le _ _
        _ = |σ| + |τ| := by simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ c + T := by
            rw [abs_of_pos (by linarith : 0 < σ), hτ]
            linarith
        _ ≤ (c + 1) * T := by nlinarith
    have hpow : ‖s‖ ^ 6 ≤ ((c + 1) * T) ^ 6 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_s 6
    have hlocb : ‖logDeriv XiBasic.xi s‖ ≤ Cxi * (c + 1) ^ 6 * T ^ 6 := by
      refine le_trans hloc_s ?_
      calc Cxi * ‖s‖ ^ 6 ≤ Cxi * ((c + 1) * T) ^ 6 :=
            mul_le_mul_of_nonneg_left hpow hCxi
        _ = Cxi * (c + 1) ^ 6 * T ^ 6 := by ring
    have hdig_s : ‖Complex.digamma (s / 2)‖ ≤ Cd * (1 + |s.im| / 2) := by
      have hre2 : (s / 2).re = s.re / 2 := by simp
      have him2 : (s / 2).im = s.im / 2 := by simp
      have h1 : 1 / 4 ≤ (s / 2).re := by rw [hre2, hsre]; linarith
      have h2 : (s / 2).re ≤ c / 2 := by rw [hre2, hsre]; linarith
      have := hdig (s / 2) h1 h2
      rw [him2, abs_div] at this
      simpa using this
    have hGbound : ‖logDeriv Gammaℝ s‖ ≤ Cd * T + 2 := by
      rw [logDeriv_GammaR_eq s hs0]
      have h1 : ‖-(1 / 2) * (Real.log Real.pi : ℂ) + (1 / 2) * Complex.digamma (s / 2)‖ ≤
          ‖-(1 / 2) * (Real.log Real.pi : ℂ)‖ + ‖(1 / 2) * Complex.digamma (s / 2)‖ :=
        norm_add_le _ _
      have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      have h2 : ‖-(1 / 2) * (Real.log Real.pi : ℂ)‖ = |Real.log Real.pi| / 2 := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, h12]
        ring
      have h3 : ‖(1 / 2 : ℂ) * Complex.digamma (s / 2)‖ = ‖Complex.digamma (s / 2)‖ / 2 := by
        rw [norm_mul, h12]
        ring
      have h4 : |Real.log Real.pi| ≤ 4 := by
        have hpos : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.two_le_pi])
        rw [abs_of_pos hpos]
        have := Real.log_le_sub_one_of_pos Real.pi_pos
        have hpi : Real.pi < 4 := by linarith [Real.pi_lt_four]
        linarith
      have h5 : 1 + |s.im| / 2 ≤ T := by
        rw [hsim, hτ]
        have := abs_nonneg τ
        have hT2 : (2:ℝ) ≤ T := by linarith
        rw [← hτ]
        nlinarith
      calc ‖-(1 / 2) * (Real.log Real.pi : ℂ) + (1 / 2) * Complex.digamma (s / 2)‖
          ≤ ‖-(1 / 2) * (Real.log Real.pi : ℂ)‖ + ‖(1 / 2) * Complex.digamma (s / 2)‖ := h1
        _ = |Real.log Real.pi| / 2 + ‖Complex.digamma (s / 2)‖ / 2 := by rw [h2, h3]
        _ ≤ 2 + Cd * T / 2 := by
            have hCdT : ‖Complex.digamma (s / 2)‖ / 2 ≤ Cd * T / 2 := by
              have h1 : ‖Complex.digamma (s / 2)‖ ≤ Cd * T := by
                refine le_trans hdig_s ?_
                exact mul_le_mul_of_nonneg_left h5 hCd
              linarith
            linarith
        _ ≤ Cd * T + 2 := by
            have hT2 : (2:ℝ) ≤ T := by linarith
            nlinarith [hCd, hT2]
    have h1s : ‖(1 / s : ℂ)‖ ≤ 1 := by
      rw [norm_div, norm_one]
      have hle : 1 ≤ ‖s‖ := by linarith
      simpa using inv_le_one_of_one_le₀ hle
    have h1s' : ‖(1 / (s - 1) : ℂ)‖ ≤ 1 := by
      rw [norm_div, norm_one]
      have hge : 1 ≤ ‖s - 1‖ := by
        have h := norm_sub_norm_le s 1
        simp at h
        linarith
      simpa using inv_le_one_of_one_le₀ hge
    have htri := norm_sub_le (logDeriv XiBasic.xi s - 1 / s - 1 / (s - 1)) (logDeriv Gammaℝ s)
    have htri2 := norm_sub_le (logDeriv XiBasic.xi s - 1 / s) (1 / (s - 1))
    have htri3 := norm_sub_le (logDeriv XiBasic.xi s) (1 / s)
    have hT6 : (1:ℝ) ≤ T ^ 6 := one_le_pow₀ (by linarith)
    have hT6geT : T ≤ T ^ 6 := by
      calc T = T * 1 := by ring
        _ ≤ T * T ^ 5 := by
            exact mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith : (1:ℝ) ≤ T)) (by linarith)
        _ = T ^ 6 := by ring
    calc ‖logDeriv XiBasic.xi s - 1 / s - 1 / (s - 1) - logDeriv Gammaℝ s‖
        ≤ ‖logDeriv XiBasic.xi s - 1 / s - 1 / (s - 1)‖ + ‖logDeriv Gammaℝ s‖ := htri
      _ ≤ ‖logDeriv XiBasic.xi s - 1 / s‖ + ‖1 / (s - 1)‖ + ‖logDeriv Gammaℝ s‖ := by
          linarith [htri2]
      _ ≤ ‖logDeriv XiBasic.xi s‖ + ‖1 / s‖ + ‖1 / (s - 1)‖ + ‖logDeriv Gammaℝ s‖ := by
          linarith [htri3]
      _ ≤ Cxi * (c + 1) ^ 6 * T ^ 6 + 1 + 1 + (Cd * T + 2) := by
          linarith [hlocb, h1s, h1s', hGbound]
      _ ≤ (Cxi * (c + 1) ^ 6 + Cd + 4) * T ^ (6:ℝ) := by
          have h6 : T ^ (6:ℝ) = T ^ 6 := by
            rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, Real.rpow_natCast]
          rw [h6]
          have hc1 : (0:ℝ) ≤ (c + 1) ^ 6 := by positivity
          nlinarith [hT6, hT6geT, hCxi, hc1]
  constructor
  · exact hbound T (abs_of_pos hTpos)
  · have := hbound (-T) (by rw [abs_neg, abs_of_pos hTpos])
    simpa using this

end WeilXiBound
