import Mathlib
import XiBasic
import XiBound
import GoodHeight

open Real Filter MeasureTheory Complex Metric
open scoped Topology

open Classical

namespace WeilXiBound

/-! ## The logarithmic derivative of `Γ_ℝ` -/

lemma GammaR_eq_exp_mul (s : ℂ) :
    Gammaℝ s = Complex.exp (-(s / 2) * (Real.log Real.pi : ℂ)) * Complex.Gamma (s / 2) := by
  rw [Gammaℝ_def, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
    ← Complex.ofReal_log Real.pi_pos.le]
  congr 1
  push_cast
  ring

lemma hasDerivAt_GammaR {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt Gammaℝ
      (Complex.exp (-(s / 2) * (Real.log Real.pi : ℂ)) * (-(1 / 2) * (Real.log Real.pi : ℂ)) * Complex.Gamma (s / 2)
        + Complex.exp (-(s / 2) * (Real.log Real.pi : ℂ)) * (Complex.Gamma (s / 2) * Complex.digamma (s / 2) * (1 / 2))) s := by
  have hnot : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg Complex.re hm
    simp at hre
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hd1 : HasDerivAt (fun z : ℂ => Complex.exp (-(z / 2) * (Real.log Real.pi : ℂ)))
      (Complex.exp (-(s / 2) * (Real.log Real.pi : ℂ)) * (-(1 / 2) * (Real.log Real.pi : ℂ))) s := by
    have h2 : HasDerivAt (fun z : ℂ => z / 2) (1 / 2) s := by
      simpa using (hasDerivAt_id s).div_const 2
    have h3 := (h2.neg).mul_const (Real.log Real.pi : ℂ)
    simpa using h3.cexp
  have hdG : HasDerivAt (fun z : ℂ => Complex.Gamma (z / 2))
      (Complex.Gamma (s / 2) * Complex.digamma (s / 2) * (1 / 2)) s := by
    have h2 : HasDerivAt (fun z : ℂ => z / 2) (1 / 2) s := by
      simpa using (hasDerivAt_id s).div_const 2
    have hGd : DifferentiableAt ℂ Complex.Gamma (s / 2) := Complex.differentiableAt_Gamma _ hnot
    have hcomp : HasDerivAt (fun z : ℂ => Complex.Gamma (z / 2)) (deriv Complex.Gamma (s / 2) * (1 / 2)) s :=
      hGd.hasDerivAt.comp s h2
    have hdg : Complex.digamma (s / 2) = deriv Complex.Gamma (s / 2) / Complex.Gamma (s / 2) := by
      rw [Complex.digamma_def, logDeriv_apply]
    have hG : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero hnot
    rw [hdg]
    convert hcomp using 1
    field_simp [hG]
  have h := hd1.mul hdG
  have hfun : Gammaℝ = ((fun z : ℂ => Complex.exp (-(z / 2) * (Real.log Real.pi : ℂ))) *
      (fun z : ℂ => Complex.Gamma (z / 2))) := by
    funext z
    exact GammaR_eq_exp_mul z
  rw [← hfun] at h
  exact h

lemma logDeriv_GammaR_eq (s : ℂ) (hs : 0 < s.re) :
    logDeriv Gammaℝ s = -(1 / 2) * (Real.log Real.pi : ℂ) + (1 / 2) * Complex.digamma (s / 2) := by
  have hnot : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg Complex.re hm
    simp at hre
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hG : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero hnot
  have hexp : Complex.exp (-(s / 2) * (Real.log Real.pi : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  rw [logDeriv_apply, (hasDerivAt_GammaR hs).deriv, GammaR_eq_exp_mul s]
  field_simp [hexp, hG]

/-- The digamma growth bound: `‖ψ(s)‖ ≤ C (1 + |Im s|)` on vertical strips in `Re s ≥ 1/4`. -/
def DigammaGrowthBound : Prop :=
  ∀ K : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ K →
    ‖Complex.digamma s‖ ≤ C * (1 + |s.im|)

/-! ## `ζ'/ζ` from `ξ'/ξ` -/

theorem logDeriv_zeta_eq {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    logDeriv riemannZeta s =
      logDeriv XiBasic.xi s - 1 / s - 1 / (s - 1) - logDeriv Gammaℝ s := by
  have hs_0 : s ≠ 0 := by intro h; rw [h] at hs0; simp at hs0
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs0
  have hGd : DifferentiableAt ℂ Gammaℝ s := (hasDerivAt_GammaR hs0).differentiableAt
  have hζd : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hξlog : logDeriv XiBasic.xi =ᶠ[𝓝 s]
      logDeriv (fun z : ℂ => ((1 / 2 : ℂ) * (z * (z - 1)) * Gammaℝ z) * riemannZeta z) := by
    apply logDeriv_congr_nhds
    filter_upwards [isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds hs0,
      isOpen_compl_singleton.mem_nhds hs1] with z hz hz1
    have hz0 : 0 < z.re := hz
    have hz_0 : z ≠ 0 := by intro h; rw [h] at hz0; simp at hz0
    rw [XiBasic.xi_eq_mul_GammaR_zeta hz_0 hz1 hz0]
    ring
  have hF1 : DifferentiableAt ℂ (fun z : ℂ => (1 / 2 : ℂ) * (z * (z - 1))) s := by fun_prop
  have hF1ne : (1 / 2 : ℂ) * (s * (s - 1)) ≠ 0 := by
    apply mul_ne_zero (by norm_num)
    exact mul_ne_zero hs_0 (sub_ne_zero.mpr hs1)
  have hFne : (1 / 2 : ℂ) * (s * (s - 1)) * Gammaℝ s ≠ 0 := mul_ne_zero hF1ne hG
  have hFd : DifferentiableAt ℂ (fun z : ℂ => (1 / 2 : ℂ) * (z * (z - 1)) * Gammaℝ z) s :=
    hF1.mul hGd
  have hlog := logDeriv_mul (x := s) (f := fun z : ℂ => (1 / 2 : ℂ) * (z * (z - 1)) * Gammaℝ z)
    (g := riemannZeta) hFne hζ hFd hζd
  have hlog2 := logDeriv_mul (x := s) (f := fun z : ℂ => (1 / 2 : ℂ) * (z * (z - 1)))
    (g := Gammaℝ) hF1ne hG hF1 hGd
  have hlog3 : logDeriv (fun z : ℂ => (1 / 2 : ℂ) * (z * (z - 1))) s = 1 / s + 1 / (s - 1) := by
    have h4 := logDeriv_const_mul (x := s) (f := fun z : ℂ => z * (z - 1)) (a := (1 / 2 : ℂ)) (by norm_num)
    rw [h4]
    have hmul := logDeriv_mul (x := s) (f := fun z : ℂ => z) (g := fun z : ℂ => z - 1)
      hs_0 (sub_ne_zero.mpr hs1) differentiableAt_id (by fun_prop)
    have h5 : logDeriv (fun z : ℂ => z) s = 1 / s := by simp
    have h6 : logDeriv (fun z : ℂ => z - 1) s = 1 / (s - 1) := by
      simp [logDeriv_apply]
    rw [hmul, h5, h6]
  have hmain : logDeriv (fun z : ℂ => ((1 / 2 : ℂ) * (z * (z - 1)) * Gammaℝ z) * riemannZeta z) s
      = (1 / s + 1 / (s - 1) + logDeriv Gammaℝ s) + logDeriv riemannZeta s := by
    rw [hlog, hlog2, hlog3]
  rw [hξlog.eq_of_nhds, hmain]
  ring

end WeilXiBound
