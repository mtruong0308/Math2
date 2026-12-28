import weil_explicit_formula

open Real MeasureTheory Filter Complex
open scoped Topology
open WeilEF

namespace WeilContour

/-! ## Part 1: conjugation symmetry and the functional-equation identity (3.5) -/

lemma GammaR_conj (s : ℂ) : Gammaℝ (starRingEnd ℂ s) = starRingEnd ℂ (Gammaℝ s) := by
  have harg : (↑Real.pi : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Ne.symm Real.pi_ne_zero
  have hcp : (↑Real.pi : ℂ) ^ starRingEnd ℂ (-s / 2) =
      starRingEnd ℂ ((↑Real.pi : ℂ) ^ (-s / 2)) := by
    have := Complex.cpow_conj (↑Real.pi : ℂ) (-s / 2) harg
    simpa [Complex.conj_ofReal] using this
  simp only [Gammaℝ_def, map_mul]
  have harg' : -(starRingEnd ℂ s) / 2 = starRingEnd ℂ (-s / 2) := by
    simp only [map_neg, map_div₀, map_ofNat]
  rw [harg', hcp]
  congr 1
  have hgam : (starRingEnd ℂ s) / 2 = starRingEnd ℂ (s / 2) := by
    simp only [map_div₀, map_ofNat]
  rw [hgam, Complex.Gamma_conj]

lemma completedRiemannZeta_conj {s : ℂ} (hs : 0 < s.re) :
    starRingEnd ℂ (completedRiemannZeta s) = completedRiemannZeta (starRingEnd ℂ s) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hcsre : 0 < (starRingEnd ℂ s).re := by simpa using hs
  have hcs0 : starRingEnd ℂ s ≠ 0 := by
    intro h; rw [h] at hcsre; simp at hcsre
  have hg : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have hgc : Gammaℝ (starRingEnd ℂ s) ≠ 0 := Gammaℝ_ne_zero_of_re_pos hcsre
  have h1 := riemannZeta_def_of_ne_zero hs0
  have h2 := riemannZeta_def_of_ne_zero hcs0
  calc starRingEnd ℂ (completedRiemannZeta s)
      = starRingEnd ℂ (riemannZeta s * Gammaℝ s) := by
        rw [h1]; field_simp
    _ = starRingEnd ℂ (riemannZeta s) * starRingEnd ℂ (Gammaℝ s) := by rw [map_mul]
    _ = riemannZeta (starRingEnd ℂ s) * Gammaℝ (starRingEnd ℂ s) := by
        rw [← riemannZeta_conj, GammaR_conj]
    _ = completedRiemannZeta (starRingEnd ℂ s) := by
        rw [h2]; field_simp

/-- The completed zeta function is real on the critical line. -/
lemma completedRiemannZeta_crit_real (t : ℝ) :
    starRingEnd ℂ (completedRiemannZeta (1 / 2 + Complex.I * t)) =
      completedRiemannZeta (1 / 2 + Complex.I * t) := by
  have hre : 0 < (1 / 2 + Complex.I * (t : ℂ)).re := by simp
  rw [completedRiemannZeta_conj hre]
  have hc : starRingEnd ℂ (1 / 2 + Complex.I * (t : ℂ)) = 1 - (1 / 2 + Complex.I * t) := by
    simp only [map_add, map_div₀, map_one, map_ofNat, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  rw [hc, completedRiemannZeta_one_sub]

/-- Derivative of `t ↦ Λ(1/2 + i t)` is `i Λ'(1/2 + i t)`. -/
lemma hasDerivAt_completedRiemannZeta_crit (t : ℝ) :
    HasDerivAt (fun t : ℝ => completedRiemannZeta (1 / 2 + Complex.I * t))
      (Complex.I * deriv completedRiemannZeta (1 / 2 + Complex.I * t)) t := by
  have hlin : HasDerivAt (fun t : ℝ => (1 / 2 : ℂ) + Complex.I * t) Complex.I t := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
      exact Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) (Complex.I * 1) t :=
      h1.const_mul Complex.I
    have h3 : HasDerivAt (fun t : ℝ => (1 / 2 : ℂ) + Complex.I * (t : ℂ))
        (0 + Complex.I * 1) t := (hasDerivAt_const t (1 / 2 : ℂ)).add h2
    simpa using h3
  have hdiff : HasDerivAt completedRiemannZeta
      (deriv completedRiemannZeta (1 / 2 + Complex.I * t)) (1 / 2 + Complex.I * t) := by
    have hne0 : (1 / 2 + Complex.I * (t : ℂ)) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    have hne1 : (1 / 2 + Complex.I * (t : ℂ)) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this
    exact (differentiableAt_completedZeta hne0 hne1).hasDerivAt
  have hcomp := hdiff.comp t hlin
  simpa only [Function.comp_def, mul_comm] using hcomp

/-- `Re (Λ'/Λ) = 0` on the critical line. -/
lemma re_logDeriv_completedRiemannZeta_crit (t : ℝ) :
    (logDeriv completedRiemannZeta (1 / 2 + Complex.I * t)).re = 0 := by
  set s : ℂ := 1 / 2 + Complex.I * t with hs
  have hγ : HasDerivAt (fun t : ℝ => completedRiemannZeta (1 / 2 + Complex.I * t))
      (Complex.I * deriv completedRiemannZeta s) t := by
    simpa [hs] using hasDerivAt_completedRiemannZeta_crit t
  -- `Im ∘ γ` is identically zero; differentiate
  have hγim : ∀ t : ℝ, (completedRiemannZeta (1 / 2 + Complex.I * t)).im = 0 := by
    intro t
    exact Complex.conj_eq_iff_im.mp (completedRiemannZeta_crit_real t)
  have himfun : HasDerivAt (fun t : ℝ => (completedRiemannZeta (1 / 2 + Complex.I * t)).im)
      (Complex.imCLM (Complex.I * deriv completedRiemannZeta s)) t := by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hγ
    simpa [Function.comp_def] using h
  have hzero : HasDerivAt (fun t : ℝ => (completedRiemannZeta (1 / 2 + Complex.I * t)).im)
      (0 : ℝ) t := by
    have h : (fun t : ℝ => (completedRiemannZeta (1 / 2 + Complex.I * t)).im) = fun _ => 0 :=
      funext hγim
    rw [h]
    exact hasDerivAt_const t (0 : ℝ)
  have him0 : Complex.imCLM (Complex.I * deriv completedRiemannZeta s) = 0 :=
    himfun.unique hzero
  have hΛ'im : (deriv completedRiemannZeta s).re = 0 := by
    have h1 : Complex.imCLM (Complex.I * deriv completedRiemannZeta s) =
        (deriv completedRiemannZeta s).re := by
      simp [Complex.mul_im, Complex.imCLM_apply]
    rw [← h1, him0]
  have hΛreal : (completedRiemannZeta s).im = 0 := by
    have := Complex.conj_eq_iff_im.mp (completedRiemannZeta_crit_real t)
    simpa [hs] using this
  rw [logDeriv_apply]
  set a := deriv completedRiemannZeta s
  set b := completedRiemannZeta s
  have ha : a.re = 0 := hΛ'im
  have hb : b.im = 0 := hΛreal
  rw [Complex.div_re]
  simp [ha, hb]

/-- `Gammaℝ` is differentiable wherever it is nonzero. -/
lemma differentiableAt_GammaR {s : ℂ} (hg : Gammaℝ s ≠ 0) : DifferentiableAt ℂ Gammaℝ s := by
  have hπ : (↑Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs2 : ∀ m : ℕ, s / 2 ≠ -↑m := by
    intro m hm
    apply hg
    rw [Gammaℝ_eq_zero_iff]
    refine ⟨m, ?_⟩
    have h1 : s = 2 * (s / 2) := by ring
    rw [h1, hm]; ring
  rw [show Gammaℝ = fun z : ℂ => (↑Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) from rfl]
  exact ((by fun_prop : DifferentiableAt ℂ (fun z : ℂ => -z / 2) s).const_cpow (Or.inl hπ)).mul
    ((Complex.differentiableAt_Gamma (s / 2) hs2).comp s (by fun_prop))

/-- Logarithmic derivative of `Gammaℝ` in terms of the digamma function. -/
lemma logDeriv_GammaR {s : ℂ} (hg : Gammaℝ s ≠ 0) :
    logDeriv Gammaℝ s = -(1 / 2) * Complex.log (Real.pi : ℂ) +
      (1 / 2) * Complex.digamma (s / 2) := by
  have hπ : (↑Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs2 : ∀ m : ℕ, s / 2 ≠ -↑m := by
    intro m hm
    apply hg
    rw [Gammaℝ_eq_zero_iff]
    refine ⟨m, ?_⟩
    have h1 : s = 2 * (s / 2) := by ring
    rw [h1, hm]; ring
  have hA : (fun z : ℂ => (↑Real.pi : ℂ) ^ (-z / 2)) s ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff]; exact Or.inl hπ
  have hB : Complex.Gamma (s / 2) ≠ 0 := by
    intro h
    apply hg
    rw [Gammaℝ_def, h, mul_zero]
  have hA_diff : DifferentiableAt ℂ (fun z : ℂ => (↑Real.pi : ℂ) ^ (-z / 2)) s :=
    (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => -z / 2) s).const_cpow (Or.inl hπ)
  have hB_diff : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s :=
    (Complex.differentiableAt_Gamma (s / 2) hs2).comp s (by fun_prop)
  rw [show Gammaℝ = fun z : ℂ => (↑Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) from rfl]
  rw [logDeriv_mul s hA hB hA_diff hB_diff]
  have hderiv_neg : deriv (fun z : ℂ => -z / 2) s = -(1 / 2) := by
    have h : HasDerivAt (fun z : ℂ => -z / 2) ((-1) / 2) s := by
      have h1 : HasDerivAt (fun z : ℂ => z) 1 s := hasDerivAt_id s
      have h2 : HasDerivAt (fun z : ℂ => -z) (-1) s := h1.neg
      exact h2.div_const 2
    rw [h.deriv]
    norm_num
  have hA_log : logDeriv (fun z : ℂ => (↑Real.pi : ℂ) ^ (-z / 2)) s =
      -(1 / 2) * Complex.log (↑Real.pi : ℂ) := by
    rw [logDeriv_apply, Complex.deriv_const_cpow (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => -z / 2) s)]
    rw [hderiv_neg]
    field_simp [hA]
  have hB_log : logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) s =
      (1 / 2) * Complex.digamma (s / 2) := by
    have hderiv_half : deriv (fun z : ℂ => z / 2) s = (1 / 2) := by
      have h : HasDerivAt (fun z : ℂ => z / 2) ((1 : ℂ) / 2) s :=
        (hasDerivAt_id s).div_const 2
      simpa using h.deriv
    have hcomp := logDeriv_comp (f := Complex.Gamma) (g := fun z : ℂ => z / 2)
      (Complex.differentiableAt_Gamma (s / 2) hs2)
      (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => z / 2) s)
    rw [show (fun z : ℂ => Complex.Gamma (z / 2)) = Complex.Gamma ∘ (fun z => z / 2) from rfl]
    rw [hcomp, hderiv_half, Complex.digamma_def]
    ring
  rw [hA_log, hB_log]

/-- **Equation (3.5)**: on the critical line,
`Re (-ζ'/ζ(1/2 + it)) = -1/2 log π + 1/2 Re ψ(1/4 + it/2)`. -/
theorem re_neg_logDeriv_zeta_critical_line (t : ℝ)
    (hζ : riemannZeta (1 / 2 + Complex.I * t) ≠ 0) :
    (-logDeriv riemannZeta (1 / 2 + Complex.I * t)).re =
      -(1 / 2) * Real.log Real.pi +
        (1 / 2) * (Complex.digamma (1 / 4 + Complex.I * t / 2)).re := by
  set s : ℂ := 1 / 2 + Complex.I * t with hs
  have hs0 : s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hs] at this
  have hs1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [hs] at this
  have hGre : 0 < s.re := by simp [hs]
  have hΓ : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hGre
  have hΛ : completedRiemannZeta s ≠ 0 := by
    intro h
    apply hζ
    rw [riemannZeta_def_of_ne_zero hs0, h, zero_div]
  have hζcongr : riemannZeta =ᶠ[𝓝 s] fun z => completedRiemannZeta z / Gammaℝ z := by
    filter_upwards [isOpen_ne.mem_nhds hs0] with z hz
    exact riemannZeta_def_of_ne_zero hz
  have hlogζ : logDeriv riemannZeta s = logDeriv completedRiemannZeta s - logDeriv Gammaℝ s := by
    rw [(logDeriv_congr_nhds hζcongr).eq_of_nhds]
    exact logDeriv_div s hΛ hΓ (differentiableAt_completedZeta hs0 hs1)
      (differentiableAt_GammaR hΓ)
  rw [hlogζ]
  have hcrit : (logDeriv completedRiemannZeta s).re = 0 := by
    simpa [hs] using re_logDeriv_completedRiemannZeta_crit t
  rw [logDeriv_GammaR hΓ]
  have hs2 : s / 2 = 1 / 4 + Complex.I * t / 2 := by
    simp only [hs]; ring
  rw [hs2]
  have h12re : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  have h12im : ((1 / 2 : ℂ)).im = 0 := by norm_num
  have hlogpi_im : (Complex.log (↑Real.pi : ℂ)).im = 0 := by
    rw [Complex.log_im, Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
  simp only [Complex.neg_re, Complex.sub_re, Complex.add_re, Complex.mul_re,
    Complex.neg_im, hcrit, h12re, h12im, hlogpi_im, Complex.log_ofReal_re]
  ring

/-! ## Part 2: oddness of the imaginary part and the integral identity (3.6) -/

/-- The zeros of `ζ` on the critical line form a countable set. -/
lemma countable_riemannZeta_crit_zeros :
    Set.Countable {t : ℝ | riemannZeta (1 / 2 + Complex.I * t) = 0} := by
  have hfin : ∀ n : ℕ,
      Set.Finite {t : ℝ | riemannZeta (1 / 2 + Complex.I * t) = 0 ∧ |t| ≤ (n : ℝ)} := by
    intro n
    let f : ℝ → ℂ := fun t => (1 / 2 : ℂ) + Complex.I * (t : ℂ)
    have hinj : Function.Injective f := by
      intro a b hab
      have := congrArg Complex.im hab
      simpa [f] using this
    have hf : (Metric.closedBall (0 : ℂ) ((n : ℝ) + 1) ∩ riemannZetaZeros).Finite :=
      (isCompact_closedBall (0 : ℂ) ((n : ℝ) + 1)).inter_riemannZetaZeros_finite
    refine (hf.preimage hinj.injOn).subset ?_
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht
    simp only [Set.mem_preimage, Set.mem_inter_iff, mem_riemannZetaZeros,
      Metric.mem_closedBall, dist_zero_right]
    refine ⟨?_, ht.1⟩
    have h1 : ‖f t‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖Complex.I * (t : ℂ)‖ := norm_add_le _ _
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have h3 : ‖Complex.I * (t : ℂ)‖ = |t| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [h2, h3] at h1
    linarith [ht.2]
  have hunion : {t : ℝ | riemannZeta (1 / 2 + Complex.I * t) = 0} =
      ⋃ n : ℕ, {t : ℝ | riemannZeta (1 / 2 + Complex.I * t) = 0 ∧ |t| ≤ (n : ℝ)} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_gt |t|
      exact ⟨n, h, le_of_lt hn⟩
    · rintro ⟨n, h, _⟩; exact h
  rw [hunion]
  exact Set.countable_iUnion (fun n => (hfin n).countable)

lemma volume_riemannZeta_crit_zeros :
    volume {t : ℝ | riemannZeta (1 / 2 + Complex.I * t) = 0} = 0 :=
  countable_riemannZeta_crit_zeros.measure_zero volume

/-- Equation (3.5) holds almost everywhere on the critical line. -/
lemma ae_re_neg_logDeriv_zeta_critical_line :
    ∀ᵐ t : ℝ ∂volume,
      (-logDeriv riemannZeta (1 / 2 + Complex.I * t)).re =
        -(1 / 2) * Real.log Real.pi +
          (1 / 2) * (Complex.digamma (1 / 4 + Complex.I * t / 2)).re := by
  rw [ae_iff]
  refine measure_mono_null ?_ volume_riemannZeta_crit_zeros
  intro t ht
  by_contra hne
  exact ht (re_neg_logDeriv_zeta_critical_line t hne)

/-- Conjugation symmetry of `ζ'`. -/
lemma deriv_riemannZeta_conj (z : ℂ) :
    deriv riemannZeta (starRingEnd ℂ z) = starRingEnd ℂ (deriv riemannZeta z) := by
  have hfun : (starRingEnd ℂ) ∘ riemannZeta ∘ (starRingEnd ℂ) = riemannZeta := by
    funext w
    simp only [Function.comp_apply]
    rw [riemannZeta_conj, Complex.conj_conj]
  have h := congrFun (deriv_conj_conj (f := riemannZeta)) z
  rw [hfun] at h
  have h2 := congrArg (starRingEnd ℂ) h
  simpa using h2.symm

/-- Conjugation symmetry of `ζ'/ζ`. -/
lemma logDeriv_riemannZeta_conj {z : ℂ} (hζ : riemannZeta z ≠ 0) :
    logDeriv riemannZeta (starRingEnd ℂ z) = starRingEnd ℂ (logDeriv riemannZeta z) := by
  rw [logDeriv_apply, logDeriv_apply, deriv_riemannZeta_conj, riemannZeta_conj]
  simp only [map_div₀]

/-- The imaginary part of `-ζ'/ζ(1/2 + it)` is odd in `t`. -/
theorem im_neg_logDeriv_zeta_critical_line_odd (t : ℝ) :
    (-logDeriv riemannZeta (1 / 2 + Complex.I * (-(t : ℂ)))).im =
      -(-logDeriv riemannZeta (1 / 2 + Complex.I * (t : ℂ))).im := by
  have hc : (1 / 2 + Complex.I * (-(t : ℂ))) =
      starRingEnd ℂ (1 / 2 + Complex.I * (t : ℂ)) := by
    simp only [map_add, map_div₀, map_one, map_ofNat, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  by_cases hζ : riemannZeta (1 / 2 + Complex.I * t) = 0
  · have hζ' : riemannZeta (1 / 2 + Complex.I * (-(t : ℂ))) = 0 := by
      rw [hc, riemannZeta_conj, hζ, map_zero]
    rw [logDeriv_apply, logDeriv_apply, hζ, hζ']
    simp
  · rw [hc, logDeriv_riemannZeta_conj hζ]
    simp [Complex.neg_im]

/-- The critical-line integral `(1/2πi) ∫_{(1/2)} (-ζ'/ζ)(s) Φ(s) ds`, written as a
real integral over `t` via `s = 1/2 + it`. -/
noncomputable def critLineIntegral (g : ℝ → ℝ) : ℂ :=
  (1 / (2 * Real.pi)) * ∫ t : ℝ,
    (-logDeriv riemannZeta (1 / 2 + Complex.I * t)) * Phi g (1 / 2 + Complex.I * t)

/-- **Equation (3.6)**: for an even real test function `g`, if the critical-line
integrand is integrable then `2 · (1/2πi)∫_{(1/2)} = archIntegral g`. -/
theorem two_mul_critLineIntegral_eq_archIntegral {g : ℝ → ℝ} (hg : EvenRealTest g)
    (hint : Integrable (fun t : ℝ =>
      (-logDeriv riemannZeta (1 / 2 + Complex.I * t)) * Phi g (1 / 2 + Complex.I * t))) :
    2 * critLineIntegral g = (archIntegral g : ℂ) := by
  set a : ℝ → ℂ := fun t => -logDeriv riemannZeta (1 / 2 + Complex.I * t) with ha_def
  set φ : ℝ → ℝ := fun t => ∫ u : ℝ, g u * Real.cos (t * u) with hφ_def
  have hΦ : ∀ t : ℝ, Phi g (1 / 2 + Complex.I * (t : ℂ)) = (φ t : ℂ) := fun t =>
    Phi_critical_line hg t
  have hφ_even : ∀ t : ℝ, φ (-t) = φ t := by
    intro t
    have h := Phi_critical_line_neg hg t
    have h2 : Phi g (1 / 2 + Complex.I * ((-t : ℝ) : ℂ)) =
        Phi g (1 / 2 + Complex.I * (t : ℂ)) := by
      simpa only [Complex.ofReal_neg] using h
    rw [hΦ (-t), hΦ t] at h2
    exact Complex.ofReal_injective h2
  have hF_re : ∀ t : ℝ,
      ((a t) * Phi g (1 / 2 + Complex.I * (t : ℂ))).re = (a t).re * φ t := by
    intro t; rw [hΦ]; simp [Complex.mul_re]
  have hF_im : ∀ t : ℝ,
      ((a t) * Phi g (1 / 2 + Complex.I * (t : ℂ))).im = (a t).im * φ t := by
    intro t; rw [hΦ]; simp [Complex.mul_im]
  have hodd : ∀ t : ℝ,
      ((a (-t)) * Phi g (1 / 2 + Complex.I * ((-t : ℝ) : ℂ))).im =
        -(((a t) * Phi g (1 / 2 + Complex.I * (t : ℂ))).im) := by
    intro t
    have h1 := hF_im (-t)
    have h2 := hF_im t
    have h3 := im_neg_logDeriv_zeta_critical_line_odd t
    simp only [ha_def, Complex.ofReal_neg] at h1 h3 ⊢
    rw [h1, h2, hφ_even t, h3]
    ring
  have him_int_zero :
      ∫ t : ℝ, ((a t) * Phi g (1 / 2 + Complex.I * (t : ℂ))).im = 0 := by
    have h := integral_neg_eq_self
      (fun t : ℝ => ((a t) * Phi g (1 / 2 + Complex.I * (t : ℂ))).im) volume
    have h2 : ∫ t : ℝ, ((a (-t)) * Phi g (1 / 2 + Complex.I * ((-t : ℝ) : ℂ))).im =
        -∫ t : ℝ, ((a t) * Phi g (1 / 2 + Complex.I * (t : ℂ))).im := by
      simp_rw [hodd]
      rw [integral_neg]
    rw [h2] at h
    linarith
  have hre_eq : (fun t : ℝ => ((a t) * Phi g (1 / 2 + Complex.I * (t : ℂ))).re) =ᵐ[volume]
      fun t : ℝ => φ t * (-(1 / 2) * Real.log Real.pi +
        (1 / 2) * (Complex.digamma (1 / 4 + Complex.I * t / 2)).re) := by
    filter_upwards [ae_re_neg_logDeriv_zeta_critical_line] with t ht
    rw [hF_re]
    simp only [ha_def]
    rw [ht]
    ring
  have hint' : Integrable (fun t : ℝ => (a t) * Phi g (1 / 2 + Complex.I * (t : ℂ))) := by
    simpa [ha_def] using hint
  have hInt_re : (∫ t : ℝ, (a t) * Phi g (1 / 2 + Complex.I * (t : ℂ))).re =
      ∫ t : ℝ, ((a t) * Phi g (1 / 2 + Complex.I * (t : ℂ))).re := by
    have := Complex.reCLM.integral_comp_comm hint'
    simpa using this.symm
  have hInt_im : (∫ t : ℝ, (a t) * Phi g (1 / 2 + Complex.I * (t : ℂ))).im =
      ∫ t : ℝ, ((a t) * Phi g (1 / 2 + Complex.I * (t : ℂ))).im := by
    have := Complex.imCLM.integral_comp_comm hint'
    simpa using this.symm
  have hInt_eq : ∫ t : ℝ, (a t) * Phi g (1 / 2 + Complex.I * (t : ℂ)) =
      ((∫ t : ℝ, ((a t) * Phi g (1 / 2 + Complex.I * (t : ℂ))).re : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, hInt_re]
    · rw [Complex.ofReal_im, hInt_im, him_int_zero]
  have hReInt : ∫ t : ℝ, ((a t) * Phi g (1 / 2 + Complex.I * (t : ℂ))).re =
      ∫ t : ℝ, φ t * (-(1 / 2) * Real.log Real.pi +
        (1 / 2) * (Complex.digamma (1 / 4 + Complex.I * t / 2)).re) :=
    integral_congr_ae hre_eq
  -- relate the two integrals by a factor of 2
  have hI2 : (∫ t : ℝ, φ t * (-Real.log Real.pi +
        (Complex.digamma (1 / 4 + Complex.I * t / 2)).re)) =
      2 * ∫ t : ℝ, φ t * (-(1 / 2) * Real.log Real.pi +
        (1 / 2) * (Complex.digamma (1 / 4 + Complex.I * t / 2)).re) := by
    have heq : ∀ t : ℝ, φ t * (-Real.log Real.pi +
          (Complex.digamma (1 / 4 + Complex.I * t / 2)).re) =
        2 * (φ t * (-(1 / 2) * Real.log Real.pi +
          (1 / 2) * (Complex.digamma (1 / 4 + Complex.I * t / 2)).re)) := by
      intro t; ring
    simp_rw [heq]
    rw [integral_const_mul]
  have harch : archIntegral g = (1 / (2 * Real.pi)) *
      ∫ t : ℝ, φ t * (-Real.log Real.pi +
        (Complex.digamma (1 / 4 + Complex.I * t / 2)).re) := by
    simp only [archIntegral, hφ_def]
  have hcrit : critLineIntegral g = (1 / (2 * Real.pi)) *
      ∫ t : ℝ, (a t) * Phi g (1 / 2 + Complex.I * (t : ℂ)) := by
    simp only [critLineIntegral, ha_def]
  rw [hcrit, hInt_eq, hReInt, harch, hI2]
  push_cast
  ring

/-! ## Part 3: the contour-shift layer and the implication to `ExplicitFormula31` -/

/-- Nontrivial zeros lie in the open critical strip. -/
lemma NontrivialZero.re_lt_one {ρ : ℂ} (h : WeilEF.NontrivialZero ρ) : ρ.re < 1 := by
  by_contra hle
  push_neg at hle
  exact riemannZeta_ne_zero_of_one_le_re hle h.zeta_eq_zero

lemma NontrivialZero.re_pos {ρ : ℂ} (h : WeilEF.NontrivialZero ρ) : 0 < ρ.re := by
  by_contra hle
  push_neg at hle
  have hs : 1 ≤ (1 - ρ).re := by simp; linarith
  have hζs : riemannZeta (1 - ρ) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs
  have hfe := riemannZeta_one_sub (s := ρ) h.ne_neg_nat h.ne_one
  rw [h.zeta_eq_zero, mul_zero] at hfe
  exact hζs hfe

/-- The vertical-strip truncation of the zero set: nontrivial zeros with `|Im ρ| ≤ T`. -/
noncomputable def stripSet (T : ℝ) : Finset ℂ :=
  (zeroSet (T + 2)).filter (fun ρ => |ρ.im| ≤ T)

lemma mem_stripSet {T : ℝ} {ρ : ℂ} :
    ρ ∈ stripSet T ↔ |ρ.im| ≤ T ∧ WeilEF.NontrivialZero ρ := by
  constructor
  · intro h
    rw [stripSet, Finset.mem_filter] at h
    exact ⟨h.2, (mem_zeroSet.mp h.1).2⟩
  · rintro ⟨hT, h⟩
    rw [stripSet, Finset.mem_filter]
    refine ⟨mem_zeroSet.mpr ⟨?_, h⟩, hT⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hre1 : ρ.re < 1 := NontrivialZero.re_lt_one h
    have hre0 : ρ.re > 0 := NontrivialZero.re_pos h
    have h1 : |ρ.re| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have h2 : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := by
      calc ‖ρ‖ = ‖(ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
        _ ≤ ‖(ρ.re : ℂ)‖ + ‖(ρ.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |ρ.re| + |ρ.im| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
    linarith

lemma stripSet_one_sub {T : ℝ} {ρ : ℂ} (h : ρ ∈ stripSet T) : (1 - ρ) ∈ stripSet T := by
  rw [mem_stripSet] at h ⊢
  refine ⟨?_, h.2.one_sub⟩
  rw [Complex.sub_im, Complex.one_im, zero_sub, abs_neg]
  exact h.1

/-- The residue weight `1` on `Re ρ > 1/2`, `1/2` on `Re ρ = 1/2`, `0` on `Re ρ < 1/2`
(the symmetric prescription of (3.4)). -/
noncomputable def zeroWeight (ρ : ℂ) : ℂ :=
  if 1 / 2 < ρ.re then 1 else if ρ.re = 1 / 2 then 1 / 2 else 0

/-- For a reflection-invariant truncation, the weighted zero sum is half the unweighted
sum; this is where `ρ ↦ 1 - ρ` and `Φ(1 - s) = Φ(s)` enter (3.4) → (3.1). -/
lemma sum_strip_weighted (g : ℝ → ℝ) (hg : EvenRealTest g) (T : ℝ) :
    ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ =
      (1 / 2) * ∑ ρ ∈ stripSet T, Phi g ρ := by
  set S := stripSet T
  set A := S.filter (fun ρ : ℂ => 1 / 2 < ρ.re)
  set B := S.filter (fun ρ : ℂ => ρ.re < 1 / 2)
  set C := S.filter (fun ρ : ℂ => ρ.re = 1 / 2)
  -- split `S` into `A` and its complement, then the complement into `B` and `C`
  have hsplit1 : ∑ ρ ∈ S, zeroWeight ρ * Phi g ρ =
      ∑ ρ ∈ A, zeroWeight ρ * Phi g ρ +
        ∑ ρ ∈ S.filter (fun ρ : ℂ => ¬ 1 / 2 < ρ.re), zeroWeight ρ * Phi g ρ :=
    (Finset.sum_filter_add_sum_filter_not S (fun ρ : ℂ => 1 / 2 < ρ.re)
      (fun ρ => zeroWeight ρ * Phi g ρ)).symm
  have hsplit2 : ∑ ρ ∈ S.filter (fun ρ : ℂ => ¬ 1 / 2 < ρ.re), zeroWeight ρ * Phi g ρ =
      ∑ ρ ∈ C, zeroWeight ρ * Phi g ρ +
        ∑ ρ ∈ B, zeroWeight ρ * Phi g ρ := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (S.filter (fun ρ : ℂ => ¬ 1 / 2 < ρ.re)) (fun ρ : ℂ => ρ.re = 1 / 2)
      (fun ρ => zeroWeight ρ * Phi g ρ)]
    congr 1
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext ρ
      simp only [Finset.mem_filter, C]
      constructor
      · rintro ⟨⟨hρS, _⟩, hre⟩; exact ⟨hρS, hre⟩
      · rintro ⟨hρS, hre⟩; exact ⟨⟨hρS, by rw [hre]; simp⟩, hre⟩
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext ρ
      simp only [Finset.mem_filter, B]
      constructor
      · rintro ⟨⟨hρS, hnot⟩, hne⟩
        exact ⟨hρS, lt_of_le_of_ne (le_of_not_gt hnot) hne⟩
      · rintro ⟨hρS, hlt⟩
        exact ⟨⟨hρS, not_lt.mpr (le_of_lt hlt)⟩, ne_of_lt hlt⟩
  -- evaluate the weight on `A`, `B`, `C`
  have hA : ∑ ρ ∈ A, zeroWeight ρ * Phi g ρ = ∑ ρ ∈ A, Phi g ρ := by
    refine Finset.sum_congr rfl ?_
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    have h : 1 / 2 < ρ.re := hρ.2
    rw [zeroWeight, if_pos h]
    simp
  have hB : ∑ ρ ∈ B, zeroWeight ρ * Phi g ρ = 0 := by
    refine Finset.sum_eq_zero ?_
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    have hnot : ¬ 1 / 2 < ρ.re := not_lt.mpr (le_of_lt hρ.2)
    have hne : ρ.re ≠ 1 / 2 := ne_of_lt hρ.2
    rw [zeroWeight, if_neg hnot, if_neg hne]
    simp
  have hC : ∑ ρ ∈ C, zeroWeight ρ * Phi g ρ = (1 / 2) * ∑ ρ ∈ C, Phi g ρ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    have hnot : ¬ 1 / 2 < ρ.re := by rw [hρ.2]; simp
    rw [zeroWeight, if_neg hnot, if_pos hρ.2]
  -- `ρ ↦ 1 - ρ` is a bijection `A → B` preserving `Φ`
  have hAB : ∑ ρ ∈ A, Phi g ρ = ∑ ρ ∈ B, Phi g ρ := by
    refine Finset.sum_bij (fun ρ _ => 1 - ρ) ?_ ?_ ?_ ?_
    · intro ρ hρ
      rw [Finset.mem_filter] at hρ
      rw [Finset.mem_filter]
      refine ⟨stripSet_one_sub hρ.1, ?_⟩
      rw [Complex.sub_re, Complex.one_re]
      linarith [hρ.2]
    · intro ρ₁ _ ρ₂ _ heq
      have := congrArg (fun z : ℂ => 1 - z) heq
      simpa using this
    · intro b hb
      rw [Finset.mem_filter] at hb
      refine ⟨1 - b, ?_, by ring⟩
      rw [Finset.mem_filter]
      refine ⟨stripSet_one_sub hb.1, ?_⟩
      rw [Complex.sub_re, Complex.one_re]
      linarith [hb.2]
    · intro ρ hρ
      rw [Finset.mem_filter] at hρ
      rw [Phi_one_sub g hg.even]
  -- assemble: `∑_S Φ = ∑_A Φ + ∑_C Φ + ∑_B Φ = 2 ∑_A Φ + ∑_C Φ`
  have hS : ∑ ρ ∈ S, Phi g ρ = ∑ ρ ∈ A, Phi g ρ + ∑ ρ ∈ C, Phi g ρ + ∑ ρ ∈ B, Phi g ρ := by
    have h1 : ∑ ρ ∈ S, Phi g ρ =
        ∑ ρ ∈ A, Phi g ρ +
          ∑ ρ ∈ S.filter (fun ρ : ℂ => ¬ 1 / 2 < ρ.re), Phi g ρ :=
      (Finset.sum_filter_add_sum_filter_not S (fun ρ : ℂ => 1 / 2 < ρ.re)
        (fun ρ => Phi g ρ)).symm
    have h2 : ∑ ρ ∈ S.filter (fun ρ : ℂ => ¬ 1 / 2 < ρ.re), Phi g ρ =
        ∑ ρ ∈ C, Phi g ρ + ∑ ρ ∈ B, Phi g ρ := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (S.filter (fun ρ : ℂ => ¬ 1 / 2 < ρ.re)) (fun ρ : ℂ => ρ.re = 1 / 2)
        (fun ρ => Phi g ρ)]
      congr 1
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext ρ; simp only [Finset.mem_filter, C]
        constructor
        · rintro ⟨⟨hρS, _⟩, hre⟩; exact ⟨hρS, hre⟩
        · rintro ⟨hρS, hre⟩; exact ⟨⟨hρS, by rw [hre]; simp⟩, hre⟩
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext ρ; simp only [Finset.mem_filter, B]
        constructor
        · rintro ⟨⟨hρS, hnot⟩, hne⟩
          exact ⟨hρS, lt_of_le_of_ne (le_of_not_gt hnot) hne⟩
        · rintro ⟨hρS, hlt⟩
          exact ⟨⟨hρS, not_lt.mpr (le_of_lt hlt)⟩, ne_of_lt hlt⟩
    rw [h1, h2]
    ring
  calc ∑ ρ ∈ S, zeroWeight ρ * Phi g ρ
      = ∑ ρ ∈ A, zeroWeight ρ * Phi g ρ +
          ∑ ρ ∈ S.filter (fun ρ : ℂ => ¬ 1 / 2 < ρ.re), zeroWeight ρ * Phi g ρ := hsplit1
    _ = ∑ ρ ∈ A, zeroWeight ρ * Phi g ρ +
          (∑ ρ ∈ C, zeroWeight ρ * Phi g ρ + ∑ ρ ∈ B, zeroWeight ρ * Phi g ρ) := by
        rw [hsplit2]
    _ = ∑ ρ ∈ A, Phi g ρ + ((1 / 2) * ∑ ρ ∈ C, Phi g ρ + 0) := by
        rw [hA, hC, hB]
    _ = (1 / 2) * ∑ ρ ∈ S, Phi g ρ := by
        rw [hS, hAB]
        ring

/-- Truncated vertical-line integral `(1/2π) ∫_{-T}^{T} (-ζ'/ζ)(c+it) Φ(c+it) dt`. -/
noncomputable def lineIntegralTrunc (g : ℝ → ℝ) (c T : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) * ∫ t in (-T)..T,
    (-logDeriv riemannZeta (c + Complex.I * t)) * Phi g (c + Complex.I * t)

/-- Truncated critical-line integral `(1/2π) ∫_{-T}^{T} (-ζ'/ζ)(1/2+it) Φ(1/2+it) dt`. -/
noncomputable def critLinePartial (g : ℝ → ℝ) (T : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) * ∫ t in (-T)..T,
    (-logDeriv riemannZeta (1 / 2 + Complex.I * t)) * Phi g (1 / 2 + Complex.I * t)

/-- **Mellin–Perron (3.3)**, truncated form: for `c > 1`,
`∑_{n≥1} Λ(n) n^{-1/2} g(log n) = (1/2πi) ∫_{(c)} (-ζ'/ζ)(s) Φ(s) ds`. -/
def MellinPerron : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
    Tendsto (fun T : ℝ => lineIntegralTrunc g c T) atTop
      (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ))

/-- **Contour shift (3.4)**, strip-truncated form: the line `Re s = c` (`c > 1`) equals
the residue at `s = 1`, minus the weighted zero terms in the strip `|Im ρ| ≤ T`, plus the
critical-line integral, up to `o(1)` as `T → ∞`. -/
def ContourShiftStrip : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
    Tendsto (fun T : ℝ =>
      lineIntegralTrunc g c T
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
        - critLinePartial g T) atTop (𝓝 0)

/-- Agreement of the ball truncation `zeroSet T` and the vertical-strip truncation
`stripSet T` for the zero sum. (Provable from rapid decay of `Φ` and a polynomial
zero-counting bound; isolated here as a named hypothesis.) -/
def BallStripAgreement : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g →
    Tendsto (fun T : ℝ =>
      (∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ)) atTop (𝓝 0)

/-- Integrability of the critical-line integrand (polynomial growth of `ζ'/ζ` on
`Re s = 1/2` against the rapid decay of `Φ`). -/
def CritLineIntegrable : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g →
    Integrable (fun t : ℝ =>
      (-logDeriv riemannZeta (1 / 2 + Complex.I * t)) * Phi g (1 / 2 + Complex.I * t))

/-- From integrability, the truncated critical-line integrals converge to the full one. -/
lemma tendsto_critLinePartial (hCI : CritLineIntegrable) {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Tendsto (fun T : ℝ => critLinePartial g T) atTop (𝓝 (critLineIntegral g)) := by
  have hint : Integrable (fun t : ℝ =>
      (-logDeriv riemannZeta (1 / 2 + Complex.I * t)) * Phi g (1 / 2 + Complex.I * t)) :=
    hCI g hg
  have h := intervalIntegral_tendsto_integral (μ := volume) hint
    (a := fun T : ℝ => -T) (b := fun T : ℝ => T)
    tendsto_neg_atTop_atBot tendsto_id
  have h2 : Tendsto (fun T : ℝ => (1 / (2 * (Real.pi : ℂ))) *
      ∫ t in (-T)..T,
        (-logDeriv riemannZeta (1 / 2 + Complex.I * t)) * Phi g (1 / 2 + Complex.I * t))
      atTop (𝓝 ((1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ, (-logDeriv riemannZeta (1 / 2 + Complex.I * t)) * Phi g (1 / 2 + Complex.I * t))) :=
    h.const_mul (1 / (2 * (Real.pi : ℂ)))
  simpa only [critLinePartial, critLineIntegral] using h2

/-- **Main implication**: Mellin–Perron (3.3) + the contour shift (3.4) + agreement of
truncations + integrability of the critical-line integrand imply Weil's explicit formula
(3.1), `WeilEF.ExplicitFormula31`. -/
theorem explicitFormula31_of_hypotheses
    (hMP : MellinPerron) (hCS : ContourShiftStrip)
    (hBS : BallStripAgreement) (hCI : CritLineIntegrable) :
    ExplicitFormula31 := by
  intro g hg
  have hL_lim : Tendsto (fun T : ℝ => lineIntegralTrunc g 2 T) atTop
      (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ)) := hMP g hg 2 (by norm_num)
  have herr_lim : Tendsto (fun T : ℝ =>
      lineIntegralTrunc g 2 T
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
        - critLinePartial g T) atTop (𝓝 0) := hCS g hg 2 (by norm_num)
  have hBSg : Tendsto (fun T : ℝ =>
      (∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ)) atTop (𝓝 0) := hBS g hg
  have hCrit_lim : Tendsto (fun T : ℝ => critLinePartial g T) atTop
      (𝓝 (critLineIntegral g)) := tendsto_critLinePartial hCI hg
  have h36 : 2 * critLineIntegral g = (archIntegral g : ℂ) :=
    two_mul_critLineIntegral_eq_archIntegral hg (hCI g hg)
  -- pointwise identity rewriting `zeroSide31` in terms of the contour pieces
  have hZeq : ∀ T : ℝ, zeroSide31 g T =
      2 * lineIntegralTrunc g 2 T - 2 * critLinePartial g T
        - 2 * (lineIntegralTrunc g 2 T
            - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
            - critLinePartial g T)
        + ((∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ)) := by
    intro T
    have hw := sum_strip_weighted g hg T
    simp only [zeroSide31]
    rw [← Phi_one_eq_Phi_zero g hg.even]
    rw [hw]
    ring
  -- limit of the right-hand side
  have hlim : Tendsto (fun T : ℝ =>
      2 * lineIntegralTrunc g 2 T - 2 * critLinePartial g T
        - 2 * (lineIntegralTrunc g 2 T
            - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
            - critLinePartial g T)
        + ((∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ)))
      atTop (𝓝 (2 * ((primeSumGen g / 2 : ℝ) : ℂ) - 2 * critLineIntegral g)) := by
    have h1 : Tendsto (fun T : ℝ => 2 * lineIntegralTrunc g 2 T) atTop
        (𝓝 (2 * ((primeSumGen g / 2 : ℝ) : ℂ))) := hL_lim.const_mul 2
    have h2 : Tendsto (fun T : ℝ => 2 * critLinePartial g T) atTop
        (𝓝 (2 * critLineIntegral g)) := hCrit_lim.const_mul 2
    have h3 : Tendsto (fun T : ℝ => 2 * (lineIntegralTrunc g 2 T
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
        - critLinePartial g T)) atTop (𝓝 (2 * 0)) := herr_lim.const_mul 2
    have h4 := ((h1.sub h2).sub h3).add hBSg
    simpa using h4
  have hlimZ : Tendsto (fun T : ℝ => zeroSide31 g T) atTop
      (𝓝 (2 * ((primeSumGen g / 2 : ℝ) : ℂ) - 2 * critLineIntegral g)) :=
    hlim.congr (fun T => (hZeq T).symm)
  have hval : 2 * ((primeSumGen g / 2 : ℝ) : ℂ) - 2 * critLineIntegral g =
      ((primeSumGen g - archIntegral g : ℝ) : ℂ) := by
    push_cast
    rw [← h36]
    ring
  rwa [hval] at hlimZ

end WeilContour
