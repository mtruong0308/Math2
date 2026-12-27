import WeilEFBase
import WeilZeroConv

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators ContDiff

open Classical

namespace WeilFourier

open WeilEF

/-- Crude uniform bound for the Laplace transform of a compactly supported continuous
complex function on a vertical strip. -/
lemma exists_norm_laplace_le_on_strip {φ : ℝ → ℂ} (hcont : Continuous φ)
    (hcs : HasCompactSupport φ) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖∫ u : ℝ, φ u * Complex.exp ((s - 1 / 2) * u)‖ ≤ C := by
  obtain ⟨R, hR0, hR⟩ := WeilZeroConv.exists_support_radius_complex φ hcs
  let M : ℝ := max |a - 1 / 2| |b - 1 / 2|
  have hMnn : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  let L : ℝ := ∫ u : ℝ, ‖φ u‖
  have hLnn : 0 ≤ L := integral_nonneg (fun u => norm_nonneg _)
  refine ⟨Real.exp (M * R) * L, mul_nonneg (Real.exp_pos _).le hLnn, ?_⟩
  intro s hs0 hs1
  have hM : |s.re - 1 / 2| ≤ M := by
    have ha : -(M) ≤ a - 1 / 2 := by
      have h1 := neg_abs_le (a - 1 / 2)
      have h2 := le_max_left |a - 1 / 2| |b - 1 / 2|
      linarith
    have hb : b - 1 / 2 ≤ M := by
      have h1 := le_abs_self (b - 1 / 2)
      have h2 := le_max_right |a - 1 / 2| |b - 1 / 2|
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hpt : ∀ u : ℝ, ‖φ u * Complex.exp ((s - 1 / 2) * u)‖ ≤
      Real.exp (M * R) * ‖φ u‖ := by
    intro u
    by_cases hu : |u| ≤ R
    · rw [norm_mul]
      have hexp : ‖Complex.exp ((s - 1 / 2) * u)‖ = Real.exp ((s.re - 1 / 2) * u) := by
        rw [Complex.norm_exp]
        congr 1
        simp [Complex.mul_re]
      rw [hexp]
      have h1 : (s.re - 1 / 2) * u ≤ M * R := by
        calc (s.re - 1 / 2) * u ≤ |(s.re - 1 / 2) * u| := le_abs_self _
          _ = |s.re - 1 / 2| * |u| := abs_mul _ _
          _ ≤ M * R := mul_le_mul hM hu (abs_nonneg u) hMnn
      calc ‖φ u‖ * Real.exp ((s.re - 1 / 2) * u)
          ≤ ‖φ u‖ * Real.exp (M * R) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (norm_nonneg _)
        _ = Real.exp (M * R) * ‖φ u‖ := by ring
    · have hφu : φ u = 0 := hR u (lt_of_not_ge hu)
      rw [hφu]
      simp
  have hint_norm : Integrable (fun u : ℝ => ‖φ u * Complex.exp ((s - 1 / 2) * u)‖) := by
    have hcont' : Continuous (fun u : ℝ => φ u * Complex.exp ((s - 1 / 2) * u)) :=
      hcont.mul (by fun_prop)
    have hcs' : HasCompactSupport (fun u : ℝ => φ u * Complex.exp ((s - 1 / 2) * u)) :=
      hcs.mul_right
    exact (hcont'.integrable_of_hasCompactSupport hcs').norm
  have hint : Integrable (fun u : ℝ => ‖φ u‖) :=
    (hcont.integrable_of_hasCompactSupport hcs).norm
  calc ‖∫ u : ℝ, φ u * Complex.exp ((s - 1 / 2) * u)‖
      ≤ ∫ u : ℝ, ‖φ u * Complex.exp ((s - 1 / 2) * u)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, Real.exp (M * R) * ‖φ u‖ := by
        apply integral_mono_ae hint_norm (hint.const_mul _)
        filter_upwards with u
        exact hpt u
    _ = Real.exp (M * R) * L := by rw [integral_const_mul]

/-- Integration by parts: `(s-1/2) ∫ φ(u) e^{(s-1/2)u} du = -∫ φ'(u) e^{(s-1/2)u} du`
for a compactly supported `C^1` function `φ`. -/
lemma laplace_deriv_ibp {φ : ℝ → ℂ} (hφ : Differentiable ℝ φ)
    (hφ' : Continuous (deriv φ)) (hφc : HasCompactSupport φ) (s : ℂ) :
    (s - 1 / 2) * (∫ u : ℝ, φ u * Complex.exp ((s - 1 / 2) * u)) =
      - ∫ u : ℝ, deriv φ u * Complex.exp ((s - 1 / 2) * u) := by
  let v : ℝ → ℂ := fun u => Complex.exp ((s - 1 / 2) * u)
  let v' : ℝ → ℂ := fun u => (s - 1 / 2) * Complex.exp ((s - 1 / 2) * u)
  have hv : ∀ x : ℝ, HasDerivAt v (v' x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => (s - 1 / 2) * (y : ℂ)) (s - 1 / 2) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt.const_mul (s - 1 / 2))
    simpa [v, v', mul_comm] using h1.cexp
  have hu : ∀ x : ℝ, HasDerivAt φ (deriv φ x) x := fun x => (hφ x).hasDerivAt
  have hint1 : Integrable (φ * v') := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact hφ.continuous.mul (by fun_prop)
    · exact hφc.mul_right
  have hint2 : Integrable (deriv φ * v) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact hφ'.mul (by fun_prop)
    · exact hφc.deriv.mul_right
  have hint3 : Integrable (φ * v) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact hφ.continuous.mul (by fun_prop)
    · exact hφc.mul_right
  have h := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := φ) (v := v) (u' := deriv φ) (v' := v')
    (fun x _ => hu x) (fun x _ => hv x) hint1 hint2 hint3
  have hL : ∫ x : ℝ, φ x * v' x =
      (s - 1 / 2) * ∫ x : ℝ, φ x * Complex.exp ((s - 1 / 2) * x) := by
    have hfun : (fun x : ℝ => φ x * v' x) =
        fun x : ℝ => (s - 1 / 2) * (φ x * Complex.exp ((s - 1 / 2) * x)) := by
      ext x
      simp [v']
      ring
    rw [hfun, integral_const_mul]
  have hR : ∫ x : ℝ, deriv φ x * v x =
      ∫ x : ℝ, deriv φ x * Complex.exp ((s - 1 / 2) * x) := rfl
  rw [hL, hR] at h
  exact h

/-- Iterated integration by parts for the Mellin transform `Φ`. -/
lemma laplace_iteratedDeriv_eq {g : ℝ → ℝ} (hg : EvenRealTest g) (n : ℕ) (s : ℂ) :
    (s - 1 / 2) ^ n * (∫ u : ℝ, (g u : ℂ) * Complex.exp ((s - 1 / 2) * u)) =
      (-1 : ℂ) ^ n * ∫ u : ℝ,
        iteratedDeriv n (fun u : ℝ => (g u : ℂ)) u * Complex.exp ((s - 1 / 2) * u) := by
  let F : ℝ → ℂ := fun u => (g u : ℂ)
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hg.contDiff
  have hFc : HasCompactSupport F :=
    HasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) hg.compact_support (by simp)
  have hcont_iter : ∀ m : ℕ, Continuous (iteratedDeriv m F) :=
    fun m => hF.continuous_iteratedDeriv m (WithTop.coe_le_coe.mpr le_top)
  have hdiff_iter : ∀ m : ℕ, Differentiable ℝ (iteratedDeriv m F) :=
    fun m => hF.differentiable_iteratedDeriv m (WithTop.coe_lt_coe.mpr (by simp))
  have hcs_iter : ∀ m : ℕ, HasCompactSupport (iteratedDeriv m F) := by
    intro m
    induction m with
    | zero => simpa [F] using hFc
    | succ m ih =>
        rw [iteratedDeriv_succ]
        exact ih.deriv
  induction n with
  | zero =>
      simp [F]
  | succ n ih =>
      have hcont_n : Continuous (deriv (iteratedDeriv n F)) := by
        rw [← iteratedDeriv_succ]
        exact hcont_iter (n + 1)
      have hibp := laplace_deriv_ibp (φ := iteratedDeriv n F) (hdiff_iter n) hcont_n
        (hcs_iter n) s
      calc (s - 1 / 2) ^ (n + 1) * (∫ u : ℝ, (g u : ℂ) * Complex.exp ((s - 1 / 2) * u))
          = (s - 1 / 2) * ((s - 1 / 2) ^ n *
              (∫ u : ℝ, (g u : ℂ) * Complex.exp ((s - 1 / 2) * u))) := by ring
        _ = (s - 1 / 2) * ((-1 : ℂ) ^ n * ∫ u : ℝ,
              iteratedDeriv n F u * Complex.exp ((s - 1 / 2) * u)) := by rw [ih]
        _ = (-1 : ℂ) ^ n * ((s - 1 / 2) * ∫ u : ℝ,
              iteratedDeriv n F u * Complex.exp ((s - 1 / 2) * u)) := by ring
        _ = (-1 : ℂ) ^ n * (- ∫ u : ℝ,
              deriv (iteratedDeriv n F) u * Complex.exp ((s - 1 / 2) * u)) := by rw [hibp]
        _ = (-1 : ℂ) ^ (n + 1) * ∫ u : ℝ,
              iteratedDeriv (n + 1) F u * Complex.exp ((s - 1 / 2) * u) := by
            rw [iteratedDeriv_succ]
            ring

/-- **Arbitrary-order vertical decay of `Φ` on vertical strips**: for every `n`, `Φ g`
is `O((1+|Im s|)^{-n})` uniformly on the strip `a ≤ Re s ≤ b`. -/
theorem exists_Phi_decay_strip_pow {g : ℝ → ℝ} (hg : EvenRealTest g) (a b : ℝ) :
    ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖Phi g s‖ ≤ C / (1 + |s.im|) ^ n := by
  let F : ℝ → ℂ := fun u => (g u : ℂ)
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hg.contDiff
  have hFc : HasCompactSupport F :=
    HasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) hg.compact_support (by simp)
  have hcont_iter : ∀ m : ℕ, Continuous (iteratedDeriv m F) :=
    fun m => hF.continuous_iteratedDeriv m (WithTop.coe_le_coe.mpr le_top)
  have hcs_iter : ∀ m : ℕ, HasCompactSupport (iteratedDeriv m F) := by
    intro m
    induction m with
    | zero => simpa [F] using hFc
    | succ m ih =>
        rw [iteratedDeriv_succ]
        exact ih.deriv
  -- crude bound on the strip
  obtain ⟨C0, hC0nn, hC0⟩ :=
    exists_norm_laplace_le_on_strip (φ := F) (Complex.continuous_ofReal.comp hg.continuous) hFc a b
  have hC0' : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖Phi g s‖ ≤ C0 := by
    intro s hs0 hs1
    exact hC0 s hs0 hs1
  intro n
  -- bound for the n-th derivative term
  obtain ⟨Cn, hCnnn, hCn⟩ :=
    exists_norm_laplace_le_on_strip (φ := iteratedDeriv n F) (hcont_iter n) (hcs_iter n) a b
  refine ⟨(2 : ℝ) ^ n * max C0 Cn, by positivity, ?_⟩
  intro s hs0 hs1
  have hden : (0 : ℝ) < 1 + |s.im| := by positivity
  by_cases him : |s.im| ≤ 1
  · have h1 : ‖Phi g s‖ ≤ C0 := hC0' s hs0 hs1
    have h2 : C0 ≤ max C0 Cn := le_max_left _ _
    have h3 : (1 + |s.im|) ^ n ≤ (2 : ℝ) ^ n := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    have h4 : C0 ≤ (2 : ℝ) ^ n * max C0 Cn := by
      calc C0 = 1 * C0 := (one_mul C0).symm
        _ ≤ (2 : ℝ) ^ n * max C0 Cn := by
          apply mul_le_mul (one_le_pow₀ (by norm_num)) (le_max_left _ _) hC0nn
          positivity
    calc ‖Phi g s‖ ≤ C0 := h1
      _ ≤ ((2 : ℝ) ^ n * max C0 Cn) / (1 + |s.im|) ^ n := by
        have hpos : 0 < (1 + |s.im|) ^ n := by positivity
        rw [le_div_iff₀ hpos]
        calc C0 * (1 + |s.im|) ^ n ≤ C0 * (2 : ℝ) ^ n :=
              mul_le_mul_of_nonneg_left h3 hC0nn
          _ ≤ ((2 : ℝ) ^ n * max C0 Cn) := by
              calc C0 * (2 : ℝ) ^ n = (2 : ℝ) ^ n * C0 := by ring
                _ ≤ (2 : ℝ) ^ n * max C0 Cn :=
                    mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  · push_neg at him
    -- `|s.im| > 1`, so `|s - 1/2| ≥ |s.im| ≥ 1` and we can divide by `(s-1/2)^n`
    have hc_ge : |s.im| ≤ ‖s - 1 / 2‖ := by
      have hre : (s - 1 / 2).re = s.re - 1 / 2 := by simp
      have him' : (s - 1 / 2).im = s.im := by simp
      calc |s.im| = |(s - 1 / 2).im| := by rw [him']
        _ = ‖(s - 1 / 2).im * Complex.I‖ := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ ‖s - 1 / 2‖ := by
            simpa [him'] using Complex.abs_im_le_norm (s - 1 / 2)
    have hc_pos : 0 < ‖s - 1 / 2‖ := lt_of_lt_of_le (by linarith) hc_ge
    have hc0 : s - 1 / 2 ≠ 0 := by
      intro h
      rw [h, norm_zero] at hc_pos
      exact lt_irrefl 0 hc_pos
    have hiter := laplace_iteratedDeriv_eq hg n s
    -- rewrite Phi and isolate the integral of the n-th derivative
    have hPhi : Phi g s = ∫ u : ℝ, (g u : ℂ) * Complex.exp ((s - 1 / 2) * u) := rfl
    have hbound_int : ‖∫ u : ℝ, iteratedDeriv n F u * Complex.exp ((s - 1 / 2) * u)‖ ≤ Cn :=
      hCn s hs0 hs1
    have hpow_norm : ‖(s - 1 / 2) ^ n‖ = ‖s - 1 / 2‖ ^ n := norm_pow _ _
    have hlead : (s - 1 / 2) ^ n ≠ 0 := pow_ne_zero n hc0
    have hnormeq : ‖(s - 1 / 2) ^ n * Phi g s‖ =
        ‖∫ u : ℝ, iteratedDeriv n F u * Complex.exp ((s - 1 / 2) * u)‖ := by
      have := hiter
      rw [← hPhi] at this
      have hneg : ‖(-1 : ℂ) ^ n‖ = 1 := by simp
      calc ‖(s - 1 / 2) ^ n * Phi g s‖
          = ‖(-1 : ℂ) ^ n * ∫ u : ℝ,
              iteratedDeriv n F u * Complex.exp ((s - 1 / 2) * u)‖ := by rw [this]
        _ = 1 * ‖∫ u : ℝ,
              iteratedDeriv n F u * Complex.exp ((s - 1 / 2) * u)‖ := by
            rw [norm_mul, hneg]
        _ = _ := one_mul _
    have hPhi_le : ‖Phi g s‖ ≤ Cn / ‖s - 1 / 2‖ ^ n := by
      have h1 : ‖(s - 1 / 2) ^ n‖ * ‖Phi g s‖ ≤ Cn := by
        rw [← norm_mul]
        calc ‖(s - 1 / 2) ^ n * Phi g s‖
            = ‖∫ u : ℝ, iteratedDeriv n F u * Complex.exp ((s - 1 / 2) * u)‖ := hnormeq
          _ ≤ Cn := hbound_int
      have h2 : 0 < ‖s - 1 / 2‖ ^ n := pow_pos hc_pos n
      rw [norm_pow] at h1
      exact (le_div_iff₀ h2).mpr (by simpa [mul_comm] using h1)
    have hstep : Cn / ‖s - 1 / 2‖ ^ n ≤ Cn / |s.im| ^ n := by
      apply div_le_div_of_nonneg_left hCnnn (by positivity)
      exact pow_le_pow_left₀ (abs_nonneg _) hc_ge n
    have hstep2 : Cn / |s.im| ^ n ≤ ((2 : ℝ) ^ n * max C0 Cn) / (1 + |s.im|) ^ n := by
      have hpos_im : 0 < |s.im| := by linarith
      have hfrac : 1 / |s.im| ^ n ≤ (2 : ℝ) ^ n / (1 + |s.im|) ^ n := by
        rw [div_le_div_iff₀ (pow_pos hpos_im n) (by positivity)]
        calc 1 * (1 + |s.im|) ^ n = (1 + |s.im|) ^ n := one_mul _
          _ ≤ (2 * |s.im|) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
          _ = (2 : ℝ) ^ n * |s.im| ^ n := by rw [mul_pow]
      calc Cn / |s.im| ^ n = Cn * (1 / |s.im| ^ n) := by ring
        _ ≤ Cn * ((2 : ℝ) ^ n / (1 + |s.im|) ^ n) :=
            mul_le_mul_of_nonneg_left hfrac hCnnn
        _ = (Cn * (2 : ℝ) ^ n) / (1 + |s.im|) ^ n := by ring
        _ ≤ (((2 : ℝ) ^ n * max C0 Cn)) / (1 + |s.im|) ^ n := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            calc Cn * (2 : ℝ) ^ n = (2 : ℝ) ^ n * Cn := by ring
              _ ≤ (2 : ℝ) ^ n * max C0 Cn :=
                  mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    calc ‖Phi g s‖ ≤ Cn / ‖s - 1 / 2‖ ^ n := hPhi_le
      _ ≤ Cn / |s.im| ^ n := hstep
      _ ≤ ((2 : ℝ) ^ n * max C0 Cn) / (1 + |s.im|) ^ n := hstep2

/-- Horizontal-edge vanishing from a polynomial growth bound on `ζ'/ζ` on the closed
strip `a ≤ Re s ≤ b`, along any height function `Y` with `|Y T| → ∞`: any exponent `A`
works thanks to arbitrary-order decay of `Φ`. -/
theorem tendsto_horizontal_of_poly_bound_gen {g : ℝ → ℝ} (hg : EvenRealTest g)
    {a b C A : ℝ} (hab : a ≤ b) (hC : 0 ≤ C) {Y : ℝ → ℝ}
    (hY : Tendsto (fun T => |Y T|) atTop atTop)
    (hlog : ∀ T : ℝ, 2 ≤ |Y T| → ∀ σ : ℝ, a ≤ σ → σ ≤ b →
      ‖logDeriv riemannZeta ((σ : ℂ) + (Y T : ℂ) * I)‖ ≤ C * |Y T| ^ A) :
    Tendsto (fun T : ℝ => ∫ x in a..b,
      (-logDeriv riemannZeta ((x : ℂ) + (Y T : ℂ) * I)) *
        Phi g ((x : ℂ) + (Y T : ℂ) * I)) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_nat_gt A
  obtain ⟨Cg, hCgnn, hCg⟩ := exists_Phi_decay_strip_pow hg a b (N + 1)
  let M : ℝ := C * Cg * (1 + |b - a|)
  have hMnn : 0 ≤ M := by
    have : 0 ≤ 1 + |b - a| := by positivity
    exact mul_nonneg (mul_nonneg hC hCgnn) this
  have hpowlim : Tendsto (fun T : ℝ => M * |Y T| ^ (A - ((N + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hexp : 0 < ((N + 1 : ℕ) : ℝ) - A := by
      have hcast : A < ((N + 1 : ℕ) : ℝ) := by
        have h1 : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
        linarith
      linarith
    have h := (tendsto_rpow_neg_atTop hexp).comp hY
    have h2 := h.const_mul M
    simp only [Function.comp_def] at h2
    have hfun : (fun T : ℝ => M * |Y T| ^ (-(((N + 1 : ℕ) : ℝ) - A))) =
        fun T : ℝ => M * |Y T| ^ (A - ((N + 1 : ℕ) : ℝ)) := by
      funext T
      congr 1
      ring
    rw [hfun] at h2
    simpa using h2
  refine squeeze_zero_norm' (a := fun T : ℝ => M * |Y T| ^ (A - ((N + 1 : ℕ) : ℝ))) ?_ hpowlim
  filter_upwards [hY.eventually (eventually_ge_atTop (2 : ℝ))] with T hT
  have hTabs : 2 ≤ |Y T| := hT
  have hbound : ∀ x ∈ Set.uIoc a b,
      ‖(-logDeriv riemannZeta ((x : ℂ) + (Y T : ℂ) * I)) *
        Phi g ((x : ℂ) + (Y T : ℂ) * I)‖ ≤
        (C * Cg) * |Y T| ^ (A - ((N + 1 : ℕ) : ℝ)) := by
    intro x hx
    have hxI : a ≤ x ∧ x ≤ b := by
      have := (Set.uIoc_of_le hab) ▸ hx
      exact ⟨le_of_lt this.1, this.2⟩
    have hre : (((x : ℂ) + (Y T : ℂ) * I).re) = x := by simp
    have him : (((x : ℂ) + (Y T : ℂ) * I).im) = Y T := by simp
    rw [norm_mul, norm_neg]
    have h1 : ‖logDeriv riemannZeta ((x : ℂ) + (Y T : ℂ) * I)‖ ≤ C * |Y T| ^ A :=
      hlog T hTabs x hxI.1 hxI.2
    have h2 : ‖Phi g ((x : ℂ) + (Y T : ℂ) * I)‖ ≤ Cg / (1 + |Y T|) ^ (N + 1) := by
      have h := hCg ((x : ℂ) + (Y T : ℂ) * I) (by simpa [hre] using hxI.1)
        (by simpa [hre] using hxI.2)
      simpa [him] using h
    have h3 : Cg / (1 + |Y T|) ^ (N + 1) ≤ Cg / |Y T| ^ (N + 1) := by
      apply div_le_div_of_nonneg_left hCgnn (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have hYpos : 0 < |Y T| := by linarith
    have hYA : 0 ≤ |Y T| ^ A := Real.rpow_nonneg (le_of_lt hYpos) A
    calc ‖logDeriv riemannZeta ((x : ℂ) + (Y T : ℂ) * I)‖ *
          ‖Phi g ((x : ℂ) + (Y T : ℂ) * I)‖
        ≤ (C * |Y T| ^ A) * (Cg / |Y T| ^ (N + 1)) := by
          apply mul_le_mul h1 (le_trans h2 h3) (norm_nonneg _)
            (mul_nonneg hC hYA)
      _ = (C * Cg) * (|Y T| ^ A / |Y T| ^ (N + 1)) := by ring
      _ ≤ (C * Cg) * |Y T| ^ (A - ((N + 1 : ℕ) : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC hCgnn)
          have h1 : |Y T| ^ (A - ((N + 1 : ℕ) : ℝ)) =
              |Y T| ^ A / |Y T| ^ ((N + 1 : ℕ) : ℝ) := Real.rpow_sub hYpos A _
          rw [h1, Real.rpow_natCast]
  calc ‖∫ x in a..b, (-logDeriv riemannZeta ((x : ℂ) + (Y T : ℂ) * I)) *
        Phi g ((x : ℂ) + (Y T : ℂ) * I)‖
      ≤ ((C * Cg) * |Y T| ^ (A - ((N + 1 : ℕ) : ℝ))) * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ ≤ ((C * Cg) * |Y T| ^ (A - ((N + 1 : ℕ) : ℝ))) * (1 + |b - a|) := by
        apply mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (b - a)])
        exact mul_nonneg (mul_nonneg hC hCgnn) (Real.rpow_nonneg (by positivity) _)
    _ = M * |Y T| ^ (A - ((N + 1 : ℕ) : ℝ)) := by
        dsimp [M]
        ring

/-- The `+T` horizontal edge vanishes under a polynomial growth bound on `ζ'/ζ`. -/
theorem tendsto_horizontal_plus_of_poly_bound {g : ℝ → ℝ} (hg : EvenRealTest g)
    {a b C A : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hlog : ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, a ≤ σ → σ ≤ b →
      ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖ ≤ C * T ^ A) :
    Tendsto (fun T : ℝ => ∫ x in a..b,
      (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) *
        Phi g ((x : ℂ) + (T : ℂ) * I)) atTop (𝓝 0) := by
  have hY : Tendsto (fun T : ℝ => |max T 0|) atTop atTop := by
    have heq : (fun T : ℝ => |max T 0|) = fun T : ℝ => max T 0 := by
      funext T
      rw [abs_of_nonneg (le_max_right T 0)]
    rw [heq]
    exact tendsto_atTop_mono (fun T => le_max_left T (0:ℝ)) tendsto_id
  have h := tendsto_horizontal_of_poly_bound_gen (Y := fun T : ℝ => max T 0)
    (A := A) hg hab hC hY ?_
  · -- eventually `max T 0 = T`
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    simp [max_eq_left hT]
  · intro T hT σ hσ1 hσ2
    have habs : |max T 0| = max T 0 := abs_of_nonneg (le_max_right T 0)
    have hmax2 : 2 ≤ max T 0 := by simpa [habs] using hT
    have hT2 : 2 ≤ T := by
      by_cases hT0 : T ≤ 0
      · have hzero : max T 0 = 0 := max_eq_right hT0
        linarith
      · have hpos : 0 ≤ T := le_of_lt (lt_of_not_ge hT0)
        have hmax : max T 0 = T := max_eq_left hpos
        linarith
    have hmax : max T 0 = T := max_eq_left (by linarith)
    rw [hmax, abs_of_nonneg (by linarith : (0:ℝ) ≤ T)]
    exact hlog T hT2 σ hσ1 hσ2

/-- The `-T` horizontal edge vanishes under the analogous polynomial growth bound. -/
theorem tendsto_horizontal_minus_of_poly_bound {g : ℝ → ℝ} (hg : EvenRealTest g)
    {a b C A : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hlog : ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, a ≤ σ → σ ≤ b →
      ‖logDeriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ C * T ^ A) :
    Tendsto (fun T : ℝ => ∫ x in a..b,
      (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) *
        Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
  have hY : Tendsto (fun T : ℝ => |(-(max T 0) : ℝ)|) atTop atTop := by
    have heq : (fun T : ℝ => |(-(max T 0) : ℝ)|) = fun T : ℝ => max T 0 := by
      funext T
      rw [abs_neg, abs_of_nonneg (le_max_right T 0)]
    rw [heq]
    exact tendsto_atTop_mono (fun T => le_max_left T (0:ℝ)) tendsto_id
  have h := tendsto_horizontal_of_poly_bound_gen (Y := fun T : ℝ => -(max T 0))
    (A := A) hg hab hC hY ?_
  · refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    simp [max_eq_left hT]
  · intro T hT σ hσ1 hσ2
    have habs : |(-(max T 0) : ℝ)| = max T 0 := by
      rw [abs_neg, abs_of_nonneg (le_max_right T 0)]
    have hmax2 : 2 ≤ max T 0 := by simpa [habs] using hT
    have hT2 : 2 ≤ T := by
      by_cases hT0 : T ≤ 0
      · have hzero : max T 0 = 0 := max_eq_right hT0
        linarith
      · have hpos : 0 ≤ T := le_of_lt (lt_of_not_ge hT0)
        have hmax : max T 0 = T := max_eq_left hpos
        linarith
    have hmax : max T 0 = T := max_eq_left (by linarith)
    rw [hmax, abs_neg, abs_of_nonneg (by linarith : (0:ℝ) ≤ T)]
    exact hlog T hT2 σ hσ1 hσ2

end WeilFourier
