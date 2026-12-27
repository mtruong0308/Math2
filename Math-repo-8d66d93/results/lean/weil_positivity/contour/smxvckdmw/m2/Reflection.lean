import DigammaBound
import VerticalLine

open Complex Real Filter MeasureTheory
open scoped Topology BigOperators ContDiff

namespace WeilReflect

open WeilEF WeilContour WeilCritLineRe

noncomputable section

/-! ## The functional-equation identity for `ζ'/ζ` -/

lemma logDeriv_one_sub_zeta (w : ℂ) (hm : w.im ≠ 0) :
    logDeriv (fun z : ℂ => riemannZeta (1 - z)) w = - logDeriv riemannZeta (1 - w) := by
  have hw0 : w ≠ 0 := by
    intro h; exact hm (by simp [h])
  have hne1 : 1 - w ≠ 1 := by
    intro h; apply hw0; linear_combination -h
  have hdiff : DifferentiableAt ℂ riemannZeta (1 - w) := differentiableAt_riemannZeta hne1
  have hg : DifferentiableAt ℂ (fun z : ℂ => 1 - z) w := by fun_prop
  have hcomp := logDeriv_comp (f := riemannZeta) (g := fun z : ℂ => 1 - z) (x := w) hdiff hg
  have hderiv : deriv (fun z : ℂ => 1 - z) w = -1 := by
    have h : HasDerivAt (fun z : ℂ => 1 - z) (-1) w := by
      simpa using (hasDerivAt_id w).const_sub (1 : ℂ)
    exact h.deriv
  change logDeriv (riemannZeta ∘ fun z : ℂ => 1 - z) w = - logDeriv riemannZeta (1 - w)
  rw [hcomp, hderiv]
  ring

lemma logDeriv_cpow_neg_two_pi (w : ℂ) :
    logDeriv (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) w = -(Real.log (2 * Real.pi) : ℂ) := by
  set c : ℂ := 2 * (Real.pi : ℂ) with hcdef
  have hc : c ≠ 0 := by
    dsimp [c]
    have : (0 : ℝ) < 2 * Real.pi := by positivity
    exact_mod_cast ne_of_gt this
  have hfun : (fun z : ℂ => c ^ (-z)) = fun z : ℂ => Complex.exp ((Complex.log c) * (-z)) := by
    funext z
    rw [Complex.cpow_def_of_ne_zero hc]
  have hderiv : HasDerivAt (fun z : ℂ => Complex.exp ((Complex.log c) * (-z)))
      (Complex.exp ((Complex.log c) * (-w)) * ((Complex.log c) * (-1))) w := by
    have hlin : HasDerivAt (fun z : ℂ => (Complex.log c) * (-z)) ((Complex.log c) * (-1)) w := by
      have h1 : HasDerivAt (fun z : ℂ => -z) (-1) w := by
        simpa using hasDerivAt_neg' w
      exact h1.const_mul (Complex.log c)
    exact hlin.cexp
  have hclog : Complex.log c = (Real.log (2 * Real.pi) : ℂ) := by
    dsimp [c]
    have hpos : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.ofReal_log hpos]
  rw [logDeriv_apply, hfun, hderiv.deriv, Complex.cpow_def_of_ne_zero hc, hclog]
  have hexp : Complex.exp ((Real.log (2 * Real.pi) : ℂ) * (-w)) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hexp]

lemma logDeriv_cos_pi_div_two (w : ℂ) (hcos : Complex.cos ((Real.pi : ℂ) * w / 2) ≠ 0) :
    logDeriv (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2)) w =
      -((Real.pi / 2 : ℝ) : ℂ) * Complex.tan ((Real.pi : ℂ) * w / 2) := by
  have hlin : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * z / 2) ((Real.pi : ℂ) / 2) w := by
    have h1 : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * z) (Real.pi : ℂ) w := by
      simpa using (hasDerivAt_id w).const_mul (Real.pi : ℂ)
    simpa using h1.div_const 2
  have hcosderiv : HasDerivAt (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2))
      (-Complex.sin ((Real.pi : ℂ) * w / 2) * ((Real.pi : ℂ) / 2)) w :=
    (Complex.hasDerivAt_cos _).comp w hlin
  rw [logDeriv_apply, hcosderiv.deriv]
  rw [Complex.tan_eq_sin_div_cos]
  have hpi : ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 := by push_cast; ring
  rw [hpi]
  field_simp [hcos]

lemma cos_pi_mul_ne_zero_of_im_ne_zero {w : ℂ} (hm : w.im ≠ 0) :
    Complex.cos ((Real.pi : ℂ) * w / 2) ≠ 0 := by
  intro hzero
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hzero
  have hw : w = ((2 * k + 1 : ℤ) : ℂ) := by
    have hpi0 : (Real.pi : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero]
    have h1 : (Real.pi : ℂ) * w = (2 * k + 1) * (Real.pi : ℂ) := by
      have := congrArg (fun z : ℂ => z * 2) hk
      field_simp [hpi0] at this
      ring_nf at this ⊢
      rw [this]; ring
    have h2 : w * (Real.pi : ℂ) = ((2 * k + 1 : ℤ) : ℂ) * (Real.pi : ℂ) := by
      rw [mul_comm, h1]
      push_cast
      ring
    exact mul_right_cancel₀ hpi0 h2
  have him : w.im = 0 := by rw [hw]; simp
  exact hm him

/-- Functional-equation identity for the log derivative at `1 - w`. -/
lemma logDeriv_riemannZeta_one_sub {w : ℂ} (hm : w.im ≠ 0) (hζ : riemannZeta w ≠ 0) :
    logDeriv riemannZeta (1 - w) =
      (Real.log (2 * Real.pi) : ℂ) - Complex.digamma w
        + ((Real.pi / 2 : ℝ) : ℂ) * Complex.tan ((Real.pi : ℂ) * w / 2)
        - logDeriv riemannZeta w := by
  have hw0 : w ≠ 0 := by intro h; exact hm (by simp [h])
  -- eventually equality from the functional equation
  have hevent : (fun z : ℂ => riemannZeta (1 - z)) =ᶠ[𝓝 w]
      fun z : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z
        * Complex.cos ((Real.pi : ℂ) * z / 2) * riemannZeta z := by
    have hopen : {z : ℂ | z.im ≠ 0} ∈ 𝓝 w := by
      exact (isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds hm
    filter_upwards [hopen] with z hz
    have hzint : ∀ n : ℕ, z ≠ -(n : ℂ) := by
      intro n h
      apply hz
      rw [h]
      simp
    have hzne1 : z ≠ 1 := by
      intro h
      apply hz
      rw [h]
      simp
    simpa [mul_assoc] using riemannZeta_one_sub (s := z) hzint hzne1
  have hlogEq := (logDeriv_congr_nhds hevent).self_of_nhds
  -- nonzero conditions at w
  have hGamma : Complex.Gamma w ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro n h
    apply hm
    rw [h]
    simp
  have hcos : Complex.cos ((Real.pi : ℂ) * w / 2) ≠ 0 := cos_pi_mul_ne_zero_of_im_ne_zero hm
  have hcpow : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by
      have : (0 : ℝ) < 2 * Real.pi := by positivity
      exact_mod_cast ne_of_gt this)]
    exact Complex.exp_ne_zero _
  -- differentiability of the factors
  have hdiff_cpow : DifferentiableAt ℂ (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) w := by
    have h : (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) =
        fun z : ℂ => Complex.exp ((Complex.log (2 * (Real.pi : ℂ))) * (-z)) := by
      funext z
      rw [Complex.cpow_def_of_ne_zero (by
        have : (0 : ℝ) < 2 * Real.pi := by positivity
        exact_mod_cast ne_of_gt this)]
    rw [h]
    fun_prop
  have hdiff_Gamma : DifferentiableAt ℂ Complex.Gamma w := by
    apply Complex.differentiableAt_Gamma
    intro n h
    apply hm
    rw [h]
    simp
  have hdiff_cos : DifferentiableAt ℂ (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2)) w := by
    fun_prop
  have hdiff_zeta : DifferentiableAt ℂ riemannZeta w := by
    apply differentiableAt_riemannZeta
    intro h
    apply hm
    rw [h]
    simp
  -- compute logDeriv of the product
  have hconst2 : (2 : ℂ) ≠ 0 := by norm_num
  have hprod1 : logDeriv (fun z : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-z)) w =
      logDeriv (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) w := by
    have := logDeriv_const_mul (f := fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) w (2 : ℂ) hconst2
    simpa [mul_comm] using this
  have hprod2 : logDeriv (fun z : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z) w =
      logDeriv (fun z : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-z)) w + logDeriv Complex.Gamma w := by
    have := logDeriv_mul (f := fun z : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-z)) (g := Complex.Gamma)
      w (by simpa [mul_comm] using mul_ne_zero hconst2 hcpow) hGamma
      (hdiff_cpow.const_mul 2) hdiff_Gamma
    simpa [mul_assoc] using this
  have hprod3 : logDeriv (fun z : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z
        * Complex.cos ((Real.pi : ℂ) * z / 2)) w =
      logDeriv (fun z : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z) w
        + logDeriv (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2)) w := by
    have hne : 2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w ≠ 0 :=
      mul_ne_zero (mul_ne_zero hconst2 hcpow) hGamma
    have := logDeriv_mul (f := fun z : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z)
      (g := fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2)) w hne hcos
      ((hdiff_cpow.const_mul 2).mul hdiff_Gamma) hdiff_cos
    simpa [mul_assoc] using this
  have hprod4 : logDeriv (fun z : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z
        * Complex.cos ((Real.pi : ℂ) * z / 2) * riemannZeta z) w =
      logDeriv (fun z : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z
        * Complex.cos ((Real.pi : ℂ) * z / 2)) w + logDeriv riemannZeta w := by
    have hne : 2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w
        * Complex.cos ((Real.pi : ℂ) * w / 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hconst2 hcpow) hGamma) hcos
    have := logDeriv_mul (f := fun z : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z
        * Complex.cos ((Real.pi : ℂ) * z / 2)) (g := riemannZeta) w hne hζ
      (((hdiff_cpow.const_mul 2).mul hdiff_Gamma).mul hdiff_cos) hdiff_zeta
    simpa [mul_assoc] using this
  have hL : logDeriv riemannZeta (1 - w) = - logDeriv (fun z : ℂ => riemannZeta (1 - z)) w := by
    rw [logDeriv_one_sub_zeta w hm]; ring
  rw [hL, hlogEq]
  rw [hprod4, hprod3, hprod2, hprod1]
  rw [logDeriv_cpow_neg_two_pi, logDeriv_cos_pi_div_two w hcos]
  have hdig : logDeriv Complex.Gamma w = Complex.digamma w := rfl
  rw [hdig]
  ring

lemma riemannZeta_one_sub_ne_zero {s : ℂ} (hm : s.im ≠ 0) (hζ : riemannZeta s ≠ 0) :
    riemannZeta (1 - s) ≠ 0 := by
  intro hzero
  apply hζ
  have hwim : (1 - s).im ≠ 0 := by simpa using hm
  have hwint : ∀ n : ℕ, (1 - s) ≠ -(n : ℂ) := by
    intro n h
    apply hwim
    rw [h]
    simp
  have hwne1 : (1 - s) ≠ 1 := by
    intro h
    apply hm
    have := congrArg Complex.im h
    simpa using this
  have hfe := riemannZeta_one_sub (s := 1 - s) hwint hwne1
  rw [show 1 - (1 - s) = s by ring, hzero, mul_zero] at hfe
  exact hfe

lemma tan_pi_one_sub_eq_cot (s : ℂ) :
    Complex.tan ((Real.pi : ℂ) * (1 - s) / 2) = Complex.cot ((Real.pi : ℂ) * s / 2) := by
  have harg : (Real.pi : ℂ) * (1 - s) / 2 = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * s / 2 := by
    ring
  rw [harg, Complex.tan_eq_sin_div_cos, Complex.sin_pi_div_two_sub, Complex.cos_pi_div_two_sub,
    Complex.cot_eq_cos_div_sin]

/-- Reflection identity for `ζ'/ζ`:
`ζ'/ζ(s) = χ'/χ(s) - ζ'/ζ(1-s)` for `Im s ≠ 0` and `ζ(s) ≠ 0`. -/
theorem logDeriv_riemannZeta_reflection {s : ℂ} (hm : s.im ≠ 0) (hζ : riemannZeta s ≠ 0) :
    logDeriv riemannZeta s = chiLogDeriv s - logDeriv riemannZeta (1 - s) := by
  have hm' : (1 - s).im ≠ 0 := by simpa using hm
  have hζ' := riemannZeta_one_sub_ne_zero hm hζ
  have hid := logDeriv_riemannZeta_one_sub (w := 1 - s) hm' hζ'
  rw [show 1 - (1 - s) = s by ring, tan_pi_one_sub_eq_cot] at hid
  rw [chiLogDeriv, hid]

/-- Unconditional polynomial bound for `ζ'/ζ` on the reflected left half-strip
`1-c ≤ Re s ≤ -ε` at heights `|Im s| ≥ 2`. -/
theorem exists_norm_logDeriv_left_le {c ε : ℝ} (hc : 1 < c) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ |T| → ∀ σ : ℝ, 1 - c ≤ σ → σ ≤ -ε →
      ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ C * Real.sqrt |T| := by
  obtain ⟨Cχ, hCχnn, hCχ⟩ := norm_chiLogDeriv_le (a := 1 - c) (b := -ε)
  obtain ⟨B, hBnn, hB⟩ :=
    WeilCritLineDV.exists_norm_logDeriv_riemannZeta_le (c0 := 1 + ε / 2) (by linarith)
  refine ⟨Cχ + B, by positivity, ?_⟩
  intro T hT σ hσ1 hσ2
  set s : ℂ := (σ : ℂ) + (T : ℂ) * Complex.I with hsdef
  have hsim : s.im = T := by simp [hsdef]
  have hsre : s.re = σ := by simp [hsdef]
  have hs_im : s.im ≠ 0 := by
    rw [hsim]
    intro h
    have : |T| = 0 := by simp [h]
    linarith
  have hre_nonpos : s.re ≤ 0 := by rw [hsre]; linarith
  have hs_ne_zero : riemannZeta s ≠ 0 := by
    apply ZetaZeroStructure.riemannZeta_ne_zero_of_re_nonpos hre_nonpos
    rintro ⟨n, hn⟩
    have h0 : s.im = 0 := by
      rw [hn]
      simp
    exact hs_im h0
  have hrefl := logDeriv_riemannZeta_reflection hs_im hs_ne_zero
  have hchi : ‖chiLogDeriv s‖ ≤ Cχ * Real.sqrt |T| := by
    rw [hsdef]
    exact hCχ T hT σ hσ1 hσ2
  have hright : ‖logDeriv riemannZeta (1 - s)‖ ≤ B := by
    apply hB
    have harg : (1 - s).re = 1 - σ := by simp [hsre]
    rw [harg]
    linarith
  have hsqrt_ge_one : 1 ≤ Real.sqrt |T| := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  rw [hrefl]
  calc ‖chiLogDeriv s - logDeriv riemannZeta (1 - s)‖
      ≤ ‖chiLogDeriv s‖ + ‖logDeriv riemannZeta (1 - s)‖ := norm_sub_le _ _
    _ ≤ Cχ * Real.sqrt |T| + B := add_le_add hchi hright
    _ ≤ (Cχ + B) * Real.sqrt |T| := by
        have hB' : B ≤ B * Real.sqrt |T| := by
          have : 0 ≤ B := hBnn
          nlinarith [hsqrt_ge_one]
        nlinarith [hCχnn, hBnn, hsqrt_ge_one]
