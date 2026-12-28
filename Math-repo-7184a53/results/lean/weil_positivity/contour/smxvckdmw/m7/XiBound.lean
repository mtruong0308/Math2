import Mathlib
import XiBasic
import XiGrowth
import TargetA
import TargetAMultiplicity

open Real Filter MeasureTheory Complex Metric
open scoped Topology

open Classical

namespace WeilXiBound

/-! ## Holomorphic logarithm on a ball and the Borel–Carathéodory derivative bound -/

/-- A zero-free holomorphic function on a ball has a holomorphic logarithm. -/
lemma exists_differentiable_log_on_ball {g : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball c r)) (hne : ∀ z ∈ ball c r, g z ≠ 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c r) ∧
      (∀ z ∈ ball c r, Complex.exp (h z) = g z) ∧
      ∀ z ∈ ball c r, (h z).re = Real.log ‖g z‖ := by
  have hopen : IsOpen (ball c r) := isOpen_ball
  have hderiv : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball c r) := by
    intro z hz
    have hdg : DifferentiableAt ℂ g z := hg.differentiableAt (hopen.mem_nhds hz)
    have h1 : DifferentiableAt ℂ (deriv g) z :=
      (hg.deriv isOpen_ball).differentiableAt (hopen.mem_nhds hz)
    exact (h1.div hdg (hne z hz)).differentiableWithinAt
  obtain ⟨H, hH⟩ := DifferentiableOn.isExactOn_ball hderiv
  set F : ℂ → ℂ := fun z => g z * Complex.exp (-H z) with hFdef
  have hHdiff : DifferentiableOn ℂ H (ball c r) :=
    fun z hz => (hH z hz).differentiableAt.differentiableWithinAt
  have hFdiff : DifferentiableOn ℂ F (ball c r) := by
    intro z hz
    have h1 : DifferentiableAt ℂ (fun z => Complex.exp (-H z)) z :=
      (hHdiff.differentiableAt (hopen.mem_nhds hz)).neg.cexp
    exact (hg z hz).mul h1.differentiableWithinAt
  have hFderiv0 : ∀ z ∈ ball c r, deriv F z = 0 := by
    intro z hz
    have hdg : HasDerivAt g (deriv g z) z :=
      (hg.differentiableAt (hopen.mem_nhds hz)).hasDerivAt
    have hdH : HasDerivAt H (deriv g z / g z) z := hH z hz
    have hdexp : HasDerivAt (fun z => Complex.exp (-H z))
        (Complex.exp (-H z) * (-(deriv g z / g z))) z := by
      have h1 : HasDerivAt (fun z => -H z) (-(deriv g z / g z)) z := hdH.neg
      simpa using h1.cexp
    have hdF : HasDerivAt F
        (deriv g z * Complex.exp (-H z) + g z * (Complex.exp (-H z) * (-(deriv g z / g z)))) z :=
      hdg.mul hdexp
    rw [hdF.deriv]
    field_simp [hne z hz]
    ring
  have hFconst : ∀ z ∈ ball c r, F z = F c := by
    intro z hz
    exact hopen.is_const_of_deriv_eq_zero isPreconnected_ball hFdiff hFderiv0 hz (mem_ball_self hr)
  have hgc : g c ≠ 0 := hne c (mem_ball_self hr)
  have hgz : ∀ z ∈ ball c r, g z = g c * Complex.exp (H z - H c) := by
    intro z hz
    have hFz := hFconst z hz
    simp only [hFdef] at hFz
    have hexp : Complex.exp (H z - H c) = Complex.exp (H z) * Complex.exp (-H c) := by
      rw [← Complex.exp_add, sub_eq_add_neg]
    have hz1 : g z = (g z * Complex.exp (-H z)) * Complex.exp (H z) := by
      rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    rw [hz1, hFz, mul_assoc]
    congr 1
    rw [mul_comm, ← Complex.exp_add, sub_eq_add_neg]
  have hexp_eq : ∀ z ∈ ball c r, Complex.exp (H z - H c + Complex.log (g c)) = g z := by
    intro z hz
    rw [Complex.exp_add, Complex.exp_log hgc, hgz z hz]
    ring
  refine ⟨fun z => H z - H c + Complex.log (g c), ?_, hexp_eq, ?_⟩
  · intro z hz
    exact ((hHdiff z hz).sub (differentiableAt_const _).differentiableWithinAt).add
      (differentiableWithinAt_const _)
  · intro z hz
    have h1 : ‖g z‖ = Real.exp ((H z - H c + Complex.log (g c)).re) := by
      rw [← hexp_eq z hz, Complex.norm_exp]
    rw [h1, Real.log_exp]


/-- If `exp ∘ h = g` on a ball and both are differentiable, then `logDeriv g = deriv h`. -/
lemma logDeriv_eq_deriv_of_exp {g h : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hdiff : DifferentiableOn ℂ h (ball c r)) (hg : DifferentiableOn ℂ g (ball c r))
    (hexp : ∀ z ∈ ball c r, Complex.exp (h z) = g z) :
    logDeriv g c = deriv h c := by
  have hc : c ∈ ball c r := mem_ball_self hr
  have hdh : HasDerivAt h (deriv h c) c :=
    (hdiff.differentiableAt (isOpen_ball.mem_nhds hc)).hasDerivAt
  have hcomp : HasDerivAt (fun z => Complex.exp (h z)) (Complex.exp (h c) * deriv h c) c :=
    hdh.cexp
  have heq : (fun z => Complex.exp (h z)) =ᶠ[𝓝 c] g := by
    filter_upwards [isOpen_ball.mem_nhds hc] with z hz using hexp z hz
  have hderiv : deriv g c = Complex.exp (h c) * deriv h c := by
    rw [← heq.deriv_eq]
    exact hcomp.deriv
  have hgc : g c ≠ 0 := by rw [← hexp c hc]; exact Complex.exp_ne_zero _
  rw [logDeriv_apply, hderiv, hexp c hc]
  field_simp [Complex.exp_ne_zero]

/-- **Borel–Carathéodory derivative bound**: if `g` is holomorphic and zero-free on the ball
`ball c r` and `‖g‖ ≤ M` there, then `‖g'/g(c)‖ ≤ 2 (log M − log ‖g c‖ + 1) / r`. -/
lemma norm_logDeriv_le_of_ball {g : ℂ → ℂ} {c : ℂ} {r M : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball c r)) (hne : ∀ z ∈ ball c r, g z ≠ 0)
    (hb : ∀ z ∈ ball c r, ‖g z‖ ≤ M) (hM : 0 < M) :
    ‖logDeriv g c‖ ≤ 2 * (Real.log M - Real.log ‖g c‖ + 1) / r := by
  obtain ⟨h, hdiff, hexp, hre⟩ := exists_differentiable_log_on_ball hr hg hne
  have hc : c ∈ ball c r := mem_ball_self hr
  set G : ℂ → ℂ := fun w => h (c + w) - h c with hGdef
  have hGdiff : DifferentiableOn ℂ G (ball 0 r) := by
    intro w hw
    have hcw : c + w ∈ ball c r := by
      rw [Metric.mem_ball] at hw ⊢
      simpa [dist_eq_norm, add_sub_cancel_left] using hw
    have h1 : DifferentiableAt ℂ (fun w : ℂ => h (c + w)) w :=
      (hdiff.differentiableAt (isOpen_ball.mem_nhds hcw)).comp w (by fun_prop)
    exact (h1.sub (differentiableAt_const _)).differentiableWithinAt
  have hGre : ∀ w ∈ ball 0 r, (G w).re ≤ Real.log M - Real.log ‖g c‖ := by
    intro w hw
    have hcw : c + w ∈ ball c r := by
      rw [Metric.mem_ball] at hw ⊢
      simpa [dist_eq_norm, add_sub_cancel_left] using hw
    have h1 : Real.log ‖g (c + w)‖ ≤ Real.log M :=
      Real.log_le_log (norm_pos_iff.mpr (hne _ hcw)) (hb _ hcw)
    simp only [hGdef, Complex.sub_re, hre _ hcw, hre c hc]
    linarith
  set M' : ℝ := Real.log M - Real.log ‖g c‖ + 1 with hM'def
  have hM'pos : 0 < M' := by
    have h1 : Real.log ‖g c‖ ≤ Real.log M :=
      Real.log_le_log (norm_pos_iff.mpr (hne c hc)) (hb c hc)
    simp only [hM'def]; linarith
  have hG0' : G 0 = 0 := by simp [hGdef]
  have hBC : ∀ w ∈ ball 0 r, ‖G w‖ ≤ 2 * M' * ‖w‖ / (r - ‖w‖) := by
    intro w hw
    have h := Complex.borelCaratheodory_zero (f := G) (R := r) (M := M') hM'pos hGdiff
      (fun z hz => by
        have hz' := hGre z hz
        simp only [Set.mem_setOf_eq]
        linarith) hr hw hG0'
    simpa [hG0'] using h
  -- derivative at 0 via the slope
  have hh : HasDerivAt h (deriv h c) c :=
    (hdiff.differentiableAt (isOpen_ball.mem_nhds hc)).hasDerivAt
  have hcomp : HasDerivAt (fun w : ℂ => h (c + w)) (deriv h c) 0 := by
    have h1 : HasDerivAt (fun w : ℂ => c + w) 1 0 := by
      simpa using (hasDerivAt_id (0:ℂ)).const_add c
    have hh' : HasDerivAt h (deriv h c) (c + 0) := by simpa using hh
    have h2 := hh'.comp (0:ℂ) h1
    simpa [Function.comp_def] using h2
  have hG0 : HasDerivAt G (deriv h c) 0 := by
    simpa [hGdef] using hcomp.sub_const (h c)
  have hslope : Tendsto (slope G 0) (𝓝[≠] (0:ℂ)) (𝓝 (deriv h c)) := hG0.tendsto_slope
  have hlim : Tendsto (fun w : ℂ => ‖slope G 0 w‖) (𝓝[≠] (0:ℂ)) (𝓝 ‖deriv h c‖) :=
    (continuous_norm.tendsto _).comp hslope
  have hlim3 : Tendsto (fun w : ℂ => 2 * M' / (r - ‖w‖)) (𝓝[≠] (0:ℂ)) (𝓝 (2 * M' / r)) := by
    have h0 : Tendsto (fun w : ℂ => w) (𝓝[≠] (0:ℂ)) (𝓝 0) := nhdsWithin_le_nhds
    have h1 : Tendsto (fun w : ℂ => ‖w‖) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
      have h1 := h0.norm
      simpa only [norm_zero] using h1
    have h2 : Tendsto (fun w : ℂ => r - ‖w‖) (𝓝[≠] (0:ℂ)) (𝓝 r) := by
      simpa using tendsto_const_nhds.sub h1
    exact tendsto_const_nhds.div h2 (by simpa using hr.ne')
  have hev : ∀ᶠ w in 𝓝[≠] (0:ℂ), ‖slope G 0 w‖ ≤ 2 * M' / (r - ‖w‖) := by
    have hball : ball (0:ℂ) r ∈ 𝓝[≠] (0:ℂ) :=
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hr))
    filter_upwards [hball, self_mem_nhdsWithin] with w hw hwne
    have hGw := hBC w hw
    have hsl : slope G 0 w = G w / w := by
      rw [slope_def_field, hG0', sub_zero, sub_zero, div_eq_inv_mul]
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hwne
    rw [hsl, norm_div]
    have h1 : ‖G w‖ / ‖w‖ ≤ (2 * M' * ‖w‖ / (r - ‖w‖)) / ‖w‖ := by gcongr
    have h2 : (2 * M' * ‖w‖ / (r - ‖w‖)) / ‖w‖ = 2 * M' / (r - ‖w‖) := by
      field_simp
    linarith
  have hbound : ‖deriv h c‖ ≤ 2 * M' / r := le_of_tendsto_of_tendsto hlim hlim3 hev
  have hlog := logDeriv_eq_deriv_of_exp hr hdiff hg hexp
  rw [hlog]
  exact hbound


/-! ## Jensen lower bound for `ξ` -/

/-- The lower bound for `‖ξ c‖` at distance at least `‖c‖^{-2}` from the zeros of `ξ`. -/
def XiLogNormLowerBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℂ, 3 ≤ ‖c‖ →
    (∀ ρ : ℂ, XiBasic.xi ρ = 0 → ‖c‖ ^ (-2 : ℝ) ≤ ‖c - ρ‖) →
    -C * ‖c‖ ^ 3 ≤ Real.log ‖XiBasic.xi c‖

/-- The local log-derivative bound for `ξ`: at distance `‖c‖^{-2}` from the zeros of `ξ`,
`‖ξ'/ξ(c)‖ ≤ C ‖c‖^6`. -/
theorem local_xi_logDeriv_bound (hlow : XiLogNormLowerBound) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℂ, 3 ≤ ‖c‖ →
      (∀ ρ : ℂ, XiBasic.xi ρ = 0 → ‖c‖ ^ (-2 : ℝ) ≤ ‖c - ρ‖) →
        ‖logDeriv XiBasic.xi c‖ ≤ C * ‖c‖ ^ 6 := by
  obtain ⟨CJ, hCJ, hJ⟩ := hlow
  obtain ⟨C0, hC0pos, hxi⟩ := XiBasic.exists_xi_bound
  have hC0nn : 0 ≤ C0 := hC0pos.le
  refine ⟨4 * (9 * C0 + CJ + 1) + 1, by positivity, fun c hc hdist => ?_⟩
  set T := ‖c‖ with hTdef
  have hT3 : 3 ≤ T := hc
  have hTpos : 0 < T := by linarith
  have hcne : XiBasic.xi c ≠ 0 := by
    intro h
    have h1 := hdist c h
    have h2 : ‖c - c‖ = 0 := by simp
    rw [h2] at h1
    have h3 : 0 < T ^ (-2 : ℝ) := Real.rpow_pos_of_pos hTpos _
    linarith
  -- radius
  set r : ℝ := T ^ (-2 : ℝ) / 2 with hrdef
  have hrpos : 0 < r := by positivity
  have hrle1 : r ≤ 1 := by
    rw [hrdef, Real.rpow_neg hTpos.le, show T ^ (2:ℝ) = T ^ 2 by norm_num [Real.rpow_natCast]]
    have h1 : (T ^ 2)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      nlinarith
    linarith
  -- zero-free on the ball
  have hne : ∀ z ∈ ball c r, XiBasic.xi z ≠ 0 := by
    intro z hz hzero
    have h1 : T ^ (-2 : ℝ) ≤ ‖c - z‖ := hdist z hzero
    rw [Metric.mem_ball, dist_eq_norm] at hz
    rw [norm_sub_rev] at h1
    linarith
  -- upper bound M on the ball
  set M : ℝ := Real.exp (C0 * (T + 4) * Real.log (T + 4)) with hMdef
  have hMpos : 0 < M := Real.exp_pos _
  have hb : ∀ z ∈ ball c r, ‖XiBasic.xi z‖ ≤ M := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hzle : ‖z‖ ≤ T + 1 := by
      have h := norm_add_le (z - c) c
      have h2 : (z - c) + c = z := by ring
      rw [h2] at h
      have h3 : ‖z - c‖ ≤ 1 := by
        have : ‖z - c‖ < r := hz
        linarith
      linarith
    have hz2 : 2 ≤ ‖z‖ := by
      have h := norm_add_le z (c - z)
      have h2 : z + (c - z) = c := by ring
      rw [h2] at h
      have h3 : ‖c - z‖ = ‖z - c‖ := norm_sub_rev c z
      rw [h3] at h
      have h4 : ‖z - c‖ ≤ 1 := by
        have : ‖z - c‖ < r := hz
        linarith
      linarith
    have h1 : ‖XiBasic.xi z‖ ≤ Real.exp (C0 * (‖z‖ + 3) * Real.log (‖z‖ + 3)) := hxi z hz2
    have h4 : ‖z‖ + 3 ≤ T + 4 := by linarith
    have h5 : Real.log (‖z‖ + 3) ≤ Real.log (T + 4) := Real.log_le_log (by linarith) h4
    have h6 : C0 * (‖z‖ + 3) * Real.log (‖z‖ + 3) ≤ C0 * (T + 4) * Real.log (T + 4) := by
      have h7 : (‖z‖ + 3) * Real.log (‖z‖ + 3) ≤ (T + 4) * Real.log (T + 4) :=
        mul_le_mul h4 h5 (Real.log_nonneg (by linarith)) (by linarith)
      have h8 := mul_le_mul_of_nonneg_left h7 hC0nn
      linarith
    calc ‖XiBasic.xi z‖
        ≤ Real.exp (C0 * (‖z‖ + 3) * Real.log (‖z‖ + 3)) := h1
      _ ≤ Real.exp (C0 * (T + 4) * Real.log (T + 4)) := Real.exp_le_exp.mpr h6
  -- BC bound
  have hbc := norm_logDeriv_le_of_ball (g := XiBasic.xi) (c := c) (r := r) (M := M) hrpos
    (XiBasic.differentiable_xi.differentiableOn) hne hb hMpos
  -- lower bound on log ‖ξ c‖
  have hlowc := hJ c hc hdist
  have hlogM : Real.log M = C0 * (T + 4) * Real.log (T + 4) := by
    rw [hMdef, Real.log_exp]
  -- numerator bound
  have hnum : Real.log M - Real.log ‖XiBasic.xi c‖ + 1 ≤ (9 * C0 + CJ + 1) * T ^ 3 := by
    have h1 : -Real.log ‖XiBasic.xi c‖ ≤ CJ * T ^ 3 := by linarith
    have h2 : C0 * (T + 4) * Real.log (T + 4) ≤ 9 * C0 * T ^ 3 := by
      have h1 : T + 4 ≤ 3 * T := by linarith
      have h2 : Real.log (T + 4) ≤ T + 4 := by
        have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < T + 4)
        linarith
      have h3 : (T + 4) * Real.log (T + 4) ≤ (3 * T) * (3 * T) :=
        mul_le_mul h1 (le_trans h2 (by linarith)) (Real.log_nonneg (by linarith)) (by linarith)
      have h4 := mul_le_mul_of_nonneg_left h3 hC0nn
      have h5 : C0 * ((3 * T) * (3 * T)) = 9 * C0 * T ^ 2 := by ring
      have h6 : T ^ 2 ≤ T ^ 3 := by
        have : (1:ℝ) ≤ T := by linarith
        calc T ^ 2 = T ^ 2 * 1 := by ring
          _ ≤ T ^ 2 * T := by gcongr
          _ = T ^ 3 := by ring
      nlinarith [h4]
    have hT1 : (1:ℝ) ≤ T := by linarith
    have hT3nn : (0:ℝ) ≤ T ^ 3 := by positivity
    have hT3ge1 : (1:ℝ) ≤ T ^ 3 := one_le_pow₀ hT1
    have hJnn : 0 ≤ CJ * T ^ 3 := mul_nonneg hCJ hT3nn
    rw [hlogM]
    linarith
  have hrval : 1 / r = 2 * T ^ 2 := by
    rw [hrdef, Real.rpow_neg hTpos.le, show T ^ (2:ℝ) = T ^ 2 by norm_num [Real.rpow_natCast]]
    have hT2 : T ^ 2 ≠ 0 := by positivity
    field_simp
  have hfinal : 2 * (Real.log M - Real.log ‖XiBasic.xi c‖ + 1) / r ≤
      (4 * (9 * C0 + CJ + 1) + 1) * T ^ 6 := by
    rw [show 2 * (Real.log M - Real.log ‖XiBasic.xi c‖ + 1) / r =
        2 * (Real.log M - Real.log ‖XiBasic.xi c‖ + 1) * (1 / r) by ring, hrval]
    set D := 9 * C0 + CJ + 1 with hDdef
    have hDnn : 0 ≤ D := by positivity
    have hnum0 : 0 ≤ Real.log M - Real.log ‖XiBasic.xi c‖ + 1 := by
      have h1 : ‖XiBasic.xi c‖ ≤ M := by
        refine le_trans (hxi c (by linarith)) (Real.exp_le_exp.mpr ?_)
        have hA : ‖c‖ + 3 ≤ T + 4 := by rw [hTdef]; linarith
        have hB : Real.log (‖c‖ + 3) ≤ Real.log (T + 4) := Real.log_le_log (by linarith) hA
        have hC := mul_le_mul hA hB (Real.log_nonneg (by linarith)) (by linarith)
        have hD := mul_le_mul_of_nonneg_left hC hC0nn
        simpa [mul_assoc] using hD
      have h2 : Real.log ‖XiBasic.xi c‖ ≤ Real.log M := Real.log_le_log (norm_pos_iff.mpr hcne) h1
      linarith
    have hnumD : Real.log M - Real.log ‖XiBasic.xi c‖ + 1 ≤ D * T ^ 3 := by
      rw [hDdef]; exact hnum
    calc 2 * (Real.log M - Real.log ‖XiBasic.xi c‖ + 1) * (2 * T ^ 2)
        = 4 * T ^ 2 * (Real.log M - Real.log ‖XiBasic.xi c‖ + 1) := by ring
      _ ≤ 4 * T ^ 2 * (D * T ^ 3) := mul_le_mul_of_nonneg_left hnumD (by positivity)
      _ = 4 * D * T ^ 5 := by ring
      _ ≤ 4 * D * T ^ 6 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hT1 : (1:ℝ) ≤ T := by linarith
          calc T ^ 5 = T ^ 5 * 1 := by ring
            _ ≤ T ^ 5 * T := by
                exact mul_le_mul_of_nonneg_left hT1 (by positivity)
            _ = T ^ 6 := by ring
      _ ≤ (4 * D + 1) * T ^ 6 := by
          have hT6nn : 0 ≤ T ^ 6 := by positivity
          nlinarith
  calc ‖logDeriv XiBasic.xi c‖
      ≤ 2 * (Real.log M - Real.log ‖XiBasic.xi c‖ + 1) / r := hbc
    _ ≤ (4 * (9 * C0 + CJ + 1) + 1) * T ^ 6 := hfinal

end WeilXiBound
