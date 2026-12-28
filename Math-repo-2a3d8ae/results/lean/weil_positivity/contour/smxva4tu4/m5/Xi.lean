import ZeroCounting

set_option maxHeartbeats 800000

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators ContDiff

open Classical

namespace WeilHadamard

open WeilEF

/-! ## The completed xi function and its basic properties -/

/-- The completed Riemann xi function
`ξ(s) = (1/2) s (s - 1) π^{-s/2} Γ(s/2) ζ(s)`, written in terms of the entire
function `completedRiemannZeta₀`. -/
noncomputable def xi (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (s * (s - 1) * completedRiemannZeta₀ s) + 1 / 2

lemma xi_differentiable : Differentiable ℂ xi := by
  unfold xi
  have h1 : Differentiable ℂ (fun s : ℂ => s * (s - 1) * completedRiemannZeta₀ s) := by
    exact (differentiable_id.mul (differentiable_id.sub (differentiable_const 1))).mul
      differentiable_completedZeta₀
  exact (h1.const_mul (1 / 2)).add_const (1 / 2)

lemma xi_zero : xi 0 = 1 / 2 := by
  simp [xi]

lemma xi_one : xi 1 = 1 / 2 := by
  simp [xi]

lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

lemma xi_eq_mul_completed {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xi s = (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta s := by
  unfold xi
  rw [completedRiemannZeta_eq]
  field_simp [hs0, hs1]
  ring

lemma xi_eq_zeta_mul {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hre : 0 < s.re) :
    xi s = (1 / 2 : ℂ) * s * (s - 1) * (riemannZeta s * Gammaℝ s) := by
  rw [xi_eq_mul_completed hs0 hs1]
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hre
  have hζ := riemannZeta_def_of_ne_zero (s := s) hs0
  have : completedRiemannZeta s = riemannZeta s * Gammaℝ s := by
    rw [hζ]
    field_simp [hG]
  rw [this]

lemma xi_eq_zeta_mul_GammaR {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hre : 0 < s.re) :
    xi s = (1 / 2 : ℂ) * s * (s - 1) *
      ((↑Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * riemannZeta s) := by
  rw [xi_eq_zeta_mul hs0 hs1 hre, Gammaℝ_def]
  ring

/-- The zeros of `ξ` are exactly the nontrivial zeros of `ζ`. -/
theorem xi_eq_zero_iff_nontrivialZero (ρ : ℂ) :
    xi ρ = 0 ↔ NontrivialZero ρ := by
  constructor
  · intro hxi
    have hρ0 : ρ ≠ 0 := by
      intro h; rw [h, xi_zero] at hxi; norm_num at hxi
    have hρ1 : ρ ≠ 1 := by
      intro h; rw [h, xi_one] at hxi; norm_num at hxi
    have hre_pos : 0 < ρ.re := by
      by_contra hle
      push Not at hle
      have hσ : (1 - ρ) ≠ 0 ∧ (1 - ρ) ≠ 1 := by
        constructor
        · intro h; apply hρ1; linear_combination -h
        · intro h; apply hρ0; linear_combination -h
      have hσre : 0 < (1 - ρ).re := by simp; linarith
      have hζσ : riemannZeta (1 - ρ) ≠ 0 := by
        apply riemannZeta_ne_zero_of_one_le_re
        simp; linarith
      have hxiσ : xi (1 - ρ) ≠ 0 := by
        rw [xi_eq_zeta_mul hσ.1 hσ.2 hσre]
        have : (riemannZeta (1 - ρ) * Gammaℝ (1 - ρ)) ≠ 0 :=
          mul_ne_zero hζσ (Gammaℝ_ne_zero_of_re_pos hσre)
        have hfac : (1 / 2 : ℂ) * (1 - ρ) * ((1 - ρ) - 1) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero (by norm_num) hσ.1) ?_
          intro h; apply hρ0; linear_combination -h
        exact mul_ne_zero hfac this
      exact hxiσ (by rw [xi_one_sub]; exact hxi)
    have hre_lt : ρ.re < 1 := by
      by_contra hle
      push Not at hle
      have hρre : 0 < ρ.re := by linarith
      have hζρ : riemannZeta ρ ≠ 0 := riemannZeta_ne_zero_of_one_le_re hle
      rw [xi_eq_zeta_mul hρ0 hρ1 hρre] at hxi
      have hG := Gammaℝ_ne_zero_of_re_pos hρre
      have hfac : (1 / 2 : ℂ) * ρ * (ρ - 1) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (by norm_num) hρ0) ?_
        intro h; apply hρ1; linear_combination h
      exact mul_ne_zero hfac (mul_ne_zero hζρ hG) hxi
    refine ⟨?_, hρ1, ?_⟩
    · rw [mem_riemannZetaZeros]
      rw [xi_eq_zeta_mul hρ0 hρ1 hre_pos] at hxi
      have hfac : (1 / 2 : ℂ) * ρ * (ρ - 1) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (by norm_num) hρ0) ?_
        intro h; apply hρ1; linear_combination h
      rcases mul_eq_zero.mp hxi with h | h
      · exact absurd h hfac
      · rcases mul_eq_zero.mp h with h | h
        · exact h
        · exact absurd h (Gammaℝ_ne_zero_of_re_pos hre_pos)
    · rintro ⟨n, hn⟩
      have hre : ρ.re = -2 * ((n : ℝ) + 1) := by
        rw [hn]; simp
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
  · intro hρ
    have hre0 : 0 < ρ.re := WeilZeroConv.nontrivialZero_re_pos hρ
    have hre1 : ρ.re < 1 := WeilZeroConv.nontrivialZero_re_lt_one hρ
    have hρ0 : ρ ≠ 0 := by intro h; rw [h] at hre0; simp at hre0
    have hρ1 : ρ ≠ 1 := hρ.ne_one
    rw [xi_eq_zeta_mul hρ0 hρ1 hre0, hρ.zeta_eq_zero]
    simp

end WeilHadamard

namespace WeilHadamard

open WeilEF

lemma differentiableAt_GammaR {s : ℂ} (hre : 0 < s.re) : DifferentiableAt ℂ Gammaℝ s := by
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (↑Real.pi : ℂ) ^ (-z / 2)) s := by
    have hlin : DifferentiableAt ℂ (fun z : ℂ => -z / 2) s :=
      differentiableAt_id.neg.div_const 2
    exact hlin.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hgam : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s := by
    have hlin : DifferentiableAt ℂ (fun z : ℂ => z / 2) s := differentiableAt_id.div_const 2
    have hg : DifferentiableAt ℂ Complex.Gamma (s / 2) := by
      apply Complex.differentiableAt_Gamma
      intro m hm
      have hre' := congrArg Complex.re hm
      simp at hre'
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    exact hg.comp s hlin
  change DifferentiableAt ℂ (fun z : ℂ => (↑Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2)) s
  exact hpow.mul hgam

lemma analyticAt_GammaR {s : ℂ} (hre : 0 < s.re) : AnalyticAt ℂ Gammaℝ s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ Gammaℝ {z : ℂ | 0 < z.re} :=
    fun z hz => (differentiableAt_GammaR hz).differentiableWithinAt
  exact hdiff.analyticAt (hopen.mem_nhds hre)

/-- The analytic order of vanishing of `xi` at a nontrivial zero equals that of `ζ`. -/
theorem analyticOrderAt_xi_eq (ρ : ℂ) (hρ : NontrivialZero ρ) :
    analyticOrderAt xi ρ = analyticOrderAt riemannZeta ρ := by
  have hre0 : 0 < ρ.re := WeilZeroConv.nontrivialZero_re_pos hρ
  have hre1 : ρ.re < 1 := WeilZeroConv.nontrivialZero_re_lt_one hρ
  have hρ0 : ρ ≠ 0 := by intro h; rw [h] at hre0; simp at hre0
  have hρ1 : ρ ≠ 1 := hρ.ne_one
  let F : ℂ → ℂ := fun s => (1 / 2 : ℂ) * s * (s - 1) * Gammaℝ s
  have hF : AnalyticAt ℂ F ρ := by
    have h1 : AnalyticAt ℂ (fun s : ℂ => (1 / 2 : ℂ) * s) ρ :=
      (analyticAt_const.mul analyticAt_id)
    have h2 : AnalyticAt ℂ (fun s : ℂ => s - 1) ρ := analyticAt_id.sub analyticAt_const
    have h3 : AnalyticAt ℂ Gammaℝ ρ := analyticAt_GammaR hre0
    exact (h1.mul h2).mul h3
  have hFne : F ρ ≠ 0 := by
    simp only [F]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hρ0) ?_) ?_
    · intro h; apply hρ1; linear_combination h
    · exact Gammaℝ_ne_zero_of_re_pos hre0
  have hζ : AnalyticAt ℂ riemannZeta ρ := by
    have hdiff : DifferentiableOn ℂ riemannZeta {1}ᶜ := differentiableOn_riemannZeta
    exact hdiff.analyticAt ((isOpen_compl_singleton).mem_nhds (by simpa using hρ1))
  have heq : xi =ᶠ[𝓝 ρ] (fun s => F s * riemannZeta s) := by
    have hpos : ∀ᶠ s in 𝓝 ρ, 0 < s.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre0
    have hne0 : ∀ᶠ s in 𝓝 ρ, s ≠ 0 := by
      have : {0}ᶜ ∈ 𝓝 ρ := (isOpen_compl_singleton).mem_nhds (by simpa using hρ0)
      filter_upwards [this] with s hs
      simpa using hs
    have hne1 : ∀ᶠ s in 𝓝 ρ, s ≠ 1 := by
      have : {1}ᶜ ∈ 𝓝 ρ := (isOpen_compl_singleton).mem_nhds (by simpa using hρ1)
      filter_upwards [this] with s hs
      simpa using hs
    filter_upwards [hpos, hne0, hne1] with s hs h0 h1
    rw [xi_eq_zeta_mul h0 h1 hs]
    simp only [F]
    ring
  rw [analyticOrderAt_congr heq]
  change analyticOrderAt (F * riemannZeta) ρ = analyticOrderAt riemannZeta ρ
  rw [analyticOrderAt_mul hF hζ]
  have hFzero : analyticOrderAt F ρ = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hFne)
  rw [hFzero, zero_add]

lemma analyticOrderNatAt_xi_eq (ρ : ℂ) (hρ : NontrivialZero ρ) :
    analyticOrderNatAt xi ρ = analyticOrderNatAt riemannZeta ρ := by
  simp [analyticOrderNatAt, analyticOrderAt_xi_eq ρ hρ]

/-! ## Logarithmic derivative identity relating `ξ` and `ζ` -/

lemma logDeriv_exp_comp {g : ℂ → ℂ} {s : ℂ} (hg : DifferentiableAt ℂ g s) :
    logDeriv (fun z : ℂ => Complex.exp (g z)) s = deriv g s := by
  rw [logDeriv_apply]
  have hder : deriv (fun z : ℂ => Complex.exp (g z)) s = Complex.exp (g s) * deriv g s := by
    have hcomp := deriv_comp s (Complex.differentiableAt_exp) hg
    rw [show (fun z : ℂ => Complex.exp (g z)) = Complex.exp ∘ g from rfl, hcomp]
    rw [show deriv Complex.exp (g s) = Complex.exp (g s) from (Complex.hasDerivAt_exp (g s)).deriv]
  rw [hder]
  field_simp [Complex.exp_ne_zero]

lemma logDeriv_cpow_pi (s : ℂ) :
    logDeriv (fun z : ℂ => (↑Real.pi : ℂ) ^ (-z / 2)) s =
      -(1 / 2 : ℂ) * Complex.log (↑Real.pi) := by
  have hfun : (fun z : ℂ => (↑Real.pi : ℂ) ^ (-z / 2))
      = fun z => Complex.exp ((-z / 2) * Complex.log (↑Real.pi)) := by
    funext z
    have hpi : (↑Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [Complex.cpow_def_of_ne_zero hpi]
    congr 1
    ring
  have hg : DifferentiableAt ℂ (fun z : ℂ => (-z / 2) * Complex.log (↑Real.pi)) s := by
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (-z / 2)) s :=
      differentiableAt_id.neg.div_const 2
    exact h1.mul_const _
  rw [hfun, logDeriv_exp_comp hg]
  have hd : HasDerivAt (fun z : ℂ => (-z / 2) * Complex.log (↑Real.pi))
      (-(1 / 2 : ℂ) * Complex.log (↑Real.pi)) s := by
    have h1 : HasDerivAt (fun z : ℂ => (-z / 2)) (-(1 / 2 : ℂ)) s := by
      have h0 : HasDerivAt (fun z : ℂ => -z / 2) ((-1 : ℂ) / 2) s := by
        simpa using (hasDerivAt_id s).neg.div_const (2 : ℂ)
      have heq : ((-1 : ℂ) / 2) = -(1 / 2 : ℂ) := by norm_num
      rwa [heq] at h0
    have h2 := h1.mul_const (Complex.log (↑Real.pi))
    simpa using h2
  exact hd.deriv

lemma logDeriv_sub_one (s : ℂ) : logDeriv (fun z : ℂ => z - 1) s = 1 / (s - 1) := by
  rw [logDeriv_apply]
  have hd : HasDerivAt (fun z : ℂ => z - 1) 1 s := by
    simpa using (hasDerivAt_id s).sub_const (1 : ℂ)
  rw [hd.deriv]

lemma logDeriv_Gamma_comp {s : ℂ} (hs : ∀ m : ℕ, s / 2 ≠ -(m : ℂ)) :
    logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) s = (1 / 2 : ℂ) * Complex.digamma (s / 2) := by
  have hlin : DifferentiableAt ℂ (fun z : ℂ => z / 2) s := differentiableAt_id.div_const 2
  have hgam : DifferentiableAt ℂ Complex.Gamma (s / 2) := Complex.differentiableAt_Gamma (s / 2) hs
  have hcomp := logDeriv_comp (f := Complex.Gamma) (g := fun z : ℂ => z / 2) (x := s) hgam hlin
  rw [show logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) s
      = logDeriv (Complex.Gamma ∘ fun z : ℂ => z / 2) s from rfl, hcomp]
  have hd : deriv (fun z : ℂ => z / 2) s = 1 / 2 := by
    have h0 : HasDerivAt (fun z : ℂ => z / 2) ((1 : ℂ) / 2) s := by
      simpa using (hasDerivAt_id s).div_const (2 : ℂ)
    simpa using h0.deriv
  rw [hd, Complex.digamma_def, logDeriv_apply]
  ring

lemma logDeriv_xi_eq {s : ℂ} (hre : 1 < s.re) :
    logDeriv xi s = 1 / s + 1 / (s - 1) - (1 / 2 : ℂ) * Complex.log (↑Real.pi)
      + (1 / 2 : ℂ) * Complex.digamma (s / 2) + logDeriv riemannZeta s := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hre; simp only [Complex.zero_re] at hre; linarith
  have hs1 : s ≠ 1 := by intro h; rw [h] at hre; simp only [Complex.one_re] at hre; linarith
  have hre0 : 0 < s.re := by linarith
  -- eventual equality with the product form
  let G : ℂ → ℂ := fun z => (1 / 2 : ℂ) * z * (z - 1) *
    ((↑Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) * riemannZeta z)
  have heq : xi =ᶠ[𝓝 s] G := by
    have hpos : ∀ᶠ z in 𝓝 s, 0 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre0
    have hne0 : ∀ᶠ z in 𝓝 s, z ≠ 0 := by
      have : {0}ᶜ ∈ 𝓝 s := (isOpen_compl_singleton).mem_nhds (by simpa using hs0)
      filter_upwards [this] with z hz; simpa using hz
    have hne1 : ∀ᶠ z in 𝓝 s, z ≠ 1 := by
      have : {1}ᶜ ∈ 𝓝 s := (isOpen_compl_singleton).mem_nhds (by simpa using hs1)
      filter_upwards [this] with z hz; simpa using hz
    filter_upwards [hpos, hne0, hne1] with z hz h0 h1
    exact xi_eq_zeta_mul_GammaR h0 h1 hz
  have hcongr := (logDeriv_congr_nhds heq).eq_of_nhds
  rw [hcongr]
  -- factor G
  let f1 : ℂ → ℂ := fun z => (1 / 2 : ℂ) * z
  let f2 : ℂ → ℂ := fun z => z - 1
  let f3 : ℂ → ℂ := fun z => (↑Real.pi : ℂ) ^ (-z / 2)
  let f4 : ℂ → ℂ := fun z => Complex.Gamma (z / 2)
  let f5 : ℂ → ℂ := fun z => riemannZeta z
  have hG : G = fun z => f1 z * (f2 z * (f3 z * (f4 z * f5 z))) := by
    funext z; simp only [G, f1, f2, f3, f4, f5]; ring
  rw [hG]
  have hf1 : f1 s ≠ 0 := by simp only [f1]; exact mul_ne_zero (by norm_num) hs0
  have hf2 : f2 s ≠ 0 := by simp only [f2]; exact sub_ne_zero.mpr hs1
  have hf3 : f3 s ≠ 0 := by
    simp only [f3]
    have hpi : (↑Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    -- cpow is nonzero
    have h := Complex.cpow_def_of_ne_zero hpi (-s / 2)
    rw [h]
    exact Complex.exp_ne_zero _
  have hf4 : f4 s ≠ 0 := by
    simp only [f4]
    apply Complex.Gamma_ne_zero
    intro m hm
    have h := congrArg Complex.re hm
    simp at h
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hf5 : f5 s ≠ 0 := by
    simp only [f5]
    exact riemannZeta_ne_zero_of_one_lt_re hre
  have hd1 : DifferentiableAt ℂ f1 s := by
    simp only [f1]; exact (differentiableAt_const _).mul differentiableAt_id
  have hd2 : DifferentiableAt ℂ f2 s := by
    simp only [f2]; exact differentiableAt_id.sub (differentiableAt_const _)
  have hd3 : DifferentiableAt ℂ f3 s := by
    simp only [f3]
    exact (differentiableAt_id.neg.div_const 2).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hd4 : DifferentiableAt ℂ f4 s := by
    simp only [f4]
    have hg : DifferentiableAt ℂ Complex.Gamma (s / 2) := by
      apply Complex.differentiableAt_Gamma
      intro m hm
      have h := congrArg Complex.re hm
      simp at h
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    exact hg.comp s (differentiableAt_id.div_const 2)
  have hd5 : DifferentiableAt ℂ f5 s := by
    simp only [f5]
    exact differentiableAt_riemannZeta hs1
  -- iterated logDeriv_mul
  rw [logDeriv_mul (f := f1) (g := fun z => f2 z * (f3 z * (f4 z * f5 z))) s hf1
      (mul_ne_zero hf2 (mul_ne_zero hf3 (mul_ne_zero hf4 hf5))) hd1
      (hd2.mul (hd3.mul (hd4.mul hd5)))]
  rw [logDeriv_mul (f := f2) (g := fun z => f3 z * (f4 z * f5 z)) s hf2
      (mul_ne_zero hf3 (mul_ne_zero hf4 hf5)) hd2 (hd3.mul (hd4.mul hd5))]
  rw [logDeriv_mul (f := f3) (g := fun z => f4 z * f5 z) s hf3
      (mul_ne_zero hf4 hf5) hd3 (hd4.mul hd5)]
  rw [logDeriv_mul (f := f4) (g := f5) s hf4 hf5 hd4 hd5]
  -- evaluate each logDeriv
  have e1 : logDeriv f1 s = 1 / s := by
    simp only [f1]
    have : (fun z : ℂ => (1 / 2 : ℂ) * z) = (fun z => (1 / 2 : ℂ) * id z) := rfl
    rw [this, logDeriv_const_mul s (1 / 2 : ℂ) (by norm_num)]
    simp
  have e2 : logDeriv f2 s = 1 / (s - 1) := logDeriv_sub_one s
  have e3 : logDeriv f3 s = -(1 / 2 : ℂ) * Complex.log (↑Real.pi) := logDeriv_cpow_pi s
  have e4 : logDeriv f4 s = (1 / 2 : ℂ) * Complex.digamma (s / 2) := by
    apply logDeriv_Gamma_comp
    intro m hm
    have h := congrArg Complex.re hm
    simp at h
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have e5 : logDeriv f5 s = logDeriv riemannZeta s := rfl
  rw [e1, e2, e3, e4, e5]
  ring

end WeilHadamard
