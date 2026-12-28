import MainResults

open Complex Real Filter MeasureTheory
open scoped Topology BigOperators ContDiff

namespace WeilReflect

open WeilEF WeilContour WeilCritLineRe

noncomputable section

/-- The top horizontal edge integral `∫_a^b (-ζ'/ζ)(x+iT) Φ_g(x+iT) dx`. -/
noncomputable def topEdge (g : ℝ → ℝ) (a b T : ℝ) : ℂ :=
  ∫ x in a..b, (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * Complex.I)) *
    Phi g ((x : ℂ) + (T : ℂ) * Complex.I)

/-- The `χ'/χ` horizontal edge integral. -/
noncomputable def chiEdge (g : ℝ → ℝ) (a b T : ℝ) : ℂ :=
  ∫ x in a..b, chiLogDeriv ((x : ℂ) + (T : ℂ) * Complex.I) *
    Phi g ((x : ℂ) + (T : ℂ) * Complex.I)

/-- Unconditional vanishing of the horizontal edge on a left strip `a ≤ Re s ≤ b < 0`. -/
theorem tendsto_topEdge_left {g : ℝ → ℝ} (hg : EvenRealTest g) {a b : ℝ}
    (hab : a ≤ b) (hb : b < 0) :
    Tendsto (fun T : ℝ => topEdge g a b T) atTop (𝓝 0) := by
  have ha : a < 0 := lt_of_le_of_lt hab hb
  have hc : 1 < 1 - a := by linarith
  have hε : 0 < -b / 2 := by linarith
  obtain ⟨C, hCnn, hbound⟩ := exists_norm_logDeriv_left_le (c := 1 - a) (ε := -b / 2) hc hε
  have hY : Tendsto (fun T : ℝ => |T|) atTop atTop :=
    tendsto_atTop_mono (fun T : ℝ => le_abs_self T) tendsto_id
  have h := WeilFourier.tendsto_horizontal_of_poly_bound_gen (g := g) hg
    (a := a) (b := b) (C := C) (A := (1 / 2 : ℝ)) hab hCnn (Y := fun T : ℝ => T) hY ?_
  · refine h.congr (fun T => ?_)
    simp [topEdge]
  · intro T hT σ hσ1 hσ2
    have hb1 := hbound T (by simpa using hT) σ (by linarith) (by linarith)
    simpa [Real.sqrt_eq_rpow] using hb1

/-- Unconditional vanishing of the reflected horizontal edge on a left strip. -/
theorem tendsto_topEdge_left_minus {g : ℝ → ℝ} (hg : EvenRealTest g) {a b : ℝ}
    (hab : a ≤ b) (hb : b < 0) :
    Tendsto (fun T : ℝ => ∫ x in a..b,
      (-logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) *
        Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
  have ha : a < 0 := lt_of_le_of_lt hab hb
  have hc : 1 < 1 - a := by linarith
  have hε : 0 < -b / 2 := by linarith
  obtain ⟨C, hCnn, hbound⟩ := exists_norm_logDeriv_left_le (c := 1 - a) (ε := -b / 2) hc hε
  have hY : Tendsto (fun T : ℝ => |(-T : ℝ)|) atTop atTop := by
    have heq : (fun T : ℝ => |(-T : ℝ)|) = fun T : ℝ => |T| := by
      funext T; rw [abs_neg]
    rw [heq]
    exact tendsto_atTop_mono (fun T : ℝ => le_abs_self T) tendsto_id
  have h := WeilFourier.tendsto_horizontal_of_poly_bound_gen (g := g) hg
    (a := a) (b := b) (C := C) (A := (1 / 2 : ℝ)) hab hCnn (Y := fun T : ℝ => -T) hY ?_
  · refine h.congr (fun T => ?_)
    rfl
  · intro T hT σ hσ1 hσ2
    have hb1 := hbound (-T) (by simpa using hT) σ (by linarith) (by linarith)
    simpa [Real.sqrt_eq_rpow] using hb1

/-- Unconditional vanishing of the `χ'/χ` horizontal edge integral on any strip. -/
theorem tendsto_chiEdge_zero {g : ℝ → ℝ} (hg : EvenRealTest g) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun T : ℝ => chiEdge g a b T) atTop (𝓝 0) := by
  obtain ⟨C, hCnn, hbound⟩ := norm_chiLogDeriv_le (a := a) (b := b)
  obtain ⟨Cg, hCgnn, hCg⟩ := WeilFourier.exists_Phi_decay_strip_pow hg a b 3
  have hlim : Tendsto (fun T : ℝ => (C * Cg * (1 + |b - a|)) * (1 / T ^ 2)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := C * Cg * (1 + |b - a|))).mul
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0) |>.comp
        (tendsto_id : Tendsto (fun T : ℝ => T) atTop atTop)))
    simpa [one_div] using h
  refine squeeze_zero_norm' (a := fun T : ℝ => (C * Cg * (1 + |b - a|)) * (1 / T ^ 2)) ?_ hlim
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
  have hTpos : 0 < T := by linarith
  have hpt : ∀ x ∈ Set.uIoc a b,
      ‖chiLogDeriv ((x : ℂ) + (T : ℂ) * Complex.I) *
        Phi g ((x : ℂ) + (T : ℂ) * Complex.I)‖ ≤
        C * Real.sqrt |T| * (Cg / (1 + |T|) ^ 3) := by
    intro x hx
    rw [norm_mul]
    have hxI : a ≤ x ∧ x ≤ b := by
      have := (Set.uIoc_of_le hab) ▸ hx
      exact ⟨le_of_lt this.1, this.2⟩
    have h1 := hbound T (by simpa [abs_of_pos hTpos] using hT) x hxI.1 hxI.2
    have h2 := hCg ((x : ℂ) + (T : ℂ) * Complex.I) (by simpa using hxI.1) (by simpa using hxI.2)
    have h3 : |((x : ℂ) + (T : ℂ) * Complex.I).im| = |T| := by simp
    have h2' : ‖Phi g ((x : ℂ) + (T : ℂ) * Complex.I)‖ ≤ Cg / (1 + |T|) ^ 3 := by
      simpa [h3] using h2
    exact mul_le_mul h1 h2' (norm_nonneg _) (mul_nonneg hCnn (Real.sqrt_nonneg _))
  have hint : ‖chiEdge g a b T‖ ≤
      (C * Real.sqrt |T| * (Cg / (1 + |T|) ^ 3)) * |b - a| := by
    rw [chiEdge]
    exact intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hTabs : |T| = T := abs_of_pos hTpos
  have hsqrt_le : Real.sqrt T ≤ T := by
    rw [Real.sqrt_le_iff]
    constructor <;> nlinarith
  have hstep : C * Real.sqrt T * (Cg / (1 + T) ^ 3) * |b - a| ≤
      (C * Cg * (1 + |b - a|)) * (1 / T ^ 2) := by
    have hpos : 0 ≤ C * Cg := mul_nonneg hCnn hCgnn
    have hmono : T ^ 3 ≤ (1 + T) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hfrac2 : C * Cg * T / (1 + T) ^ 3 ≤ C * Cg * (1 / T ^ 2) := by
      have h1 : C * Cg * T / (1 + T) ^ 3 ≤ C * Cg * T / T ^ 3 := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity) hmono
      have h2 : C * Cg * T / T ^ 3 = C * Cg * (1 / T ^ 2) := by
        have hTne : T ≠ 0 := ne_of_gt hTpos
        field_simp [hTne]
      exact le_trans h1 (le_of_eq h2)
    have hsqrt_step : C * Real.sqrt T * (Cg / (1 + T) ^ 3) ≤ C * Cg * (1 / T ^ 2) := by
      calc C * Real.sqrt T * (Cg / (1 + T) ^ 3)
          = (C * Cg * Real.sqrt T) / (1 + T) ^ 3 := by ring
        _ ≤ (C * Cg * T) / (1 + T) ^ 3 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hsqrt_le hpos
        _ ≤ C * Cg * (1 / T ^ 2) := hfrac2
    calc C * Real.sqrt T * (Cg / (1 + T) ^ 3) * |b - a|
        ≤ (C * Cg * (1 / T ^ 2)) * |b - a| := by
          exact mul_le_mul_of_nonneg_right hsqrt_step (abs_nonneg _)
      _ ≤ (C * Cg * (1 / T ^ 2)) * (1 + |b - a|) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [abs_nonneg (b - a)]
      _ = (C * Cg * (1 + |b - a|)) * (1 / T ^ 2) := by ring
  rw [hTabs] at hint
  exact le_trans hint hstep

lemma F_conj (g : ℝ → ℝ) (z : ℂ) (hζ : riemannZeta z ≠ 0) :
    (-logDeriv riemannZeta (starRingEnd ℂ z)) * Phi g (starRingEnd ℂ z) =
      starRingEnd ℂ ((-logDeriv riemannZeta z) * Phi g z) := by
  have hζc : riemannZeta (starRingEnd ℂ z) ≠ 0 := by
    intro h
    apply hζ
    have := congrArg (starRingEnd ℂ) h
    simpa [riemannZeta_conj] using this
  rw [WeilContour.logDeriv_riemannZeta_conj hζ]
  simp [map_mul, map_neg, WeilEF.Phi_conj]

/-- Pointwise reflection identity for the integrand `F(s) = (-ζ'/ζ)(s) Φ_g(s)`. -/
lemma integrand_reflection {g : ℝ → ℝ} (hg : EvenRealTest g) {s : ℂ}
    (hsim : s.im ≠ 0) (hζ : riemannZeta s ≠ 0) :
    (-logDeriv riemannZeta s) * Phi g s
        + (-logDeriv riemannZeta (1 - s)) * Phi g (1 - s)
      = - chiLogDeriv s * Phi g s := by
  have hrefl := logDeriv_riemannZeta_reflection hsim hζ
  have hPhi := WeilEF.Phi_one_sub g hg.even s
  have hζ1 : riemannZeta (1 - s) ≠ 0 := riemannZeta_one_sub_ne_zero hsim hζ
  -- algebraic rearrangement
  rw [hrefl, hPhi]
  ring

/-- **Reflection identity for horizontal edges** (at non-exceptional heights):
the top edge over `[a,b]` plus the conjugate of the top edge over the reflected
interval `[1-b, 1-a]` equals minus the explicit `χ'/χ` edge. -/
theorem topEdge_add_conj_reflected {g : ℝ → ℝ} (hg : EvenRealTest g) {a b T : ℝ}
    (hab : a ≤ b) (hT : 0 < T) (hgood : ¬ WeilHeight.ExceptionalHeight T) :
    topEdge g a b T + starRingEnd ℂ (topEdge g (1 - b) (1 - a) T) =
      - chiEdge g a b T := by
  have hTabs : |T| = T := abs_of_pos hT
  -- pointwise identity on the interval
  have hpt : ∀ x : ℝ,
      (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * Complex.I)) *
          Phi g ((x : ℂ) + (T : ℂ) * Complex.I)
        + (-logDeriv riemannZeta (1 - ((x : ℂ) + (T : ℂ) * Complex.I))) *
          Phi g (1 - ((x : ℂ) + (T : ℂ) * Complex.I))
        = - chiLogDeriv ((x : ℂ) + (T : ℂ) * Complex.I) *
          Phi g ((x : ℂ) + (T : ℂ) * Complex.I) := by
    intro x
    apply integrand_reflection hg
    · simp [hT.ne']
    · apply zeta_ne_zero_of_not_exceptional (x := x) (y := T) (T := T)
        (by rw [abs_of_pos hT]) hT hgood
  -- rewrite the second term via conjugation and reflection
  have hconj : ∀ x : ℝ,
      (-logDeriv riemannZeta (1 - ((x : ℂ) + (T : ℂ) * Complex.I))) *
          Phi g (1 - ((x : ℂ) + (T : ℂ) * Complex.I))
        = starRingEnd ℂ ((-logDeriv riemannZeta (((1 - x : ℝ) : ℂ) + (T : ℂ) * Complex.I)) *
            Phi g (((1 - x : ℝ) : ℂ) + (T : ℂ) * Complex.I)) := by
    intro x
    have harg1 : 1 - ((x : ℂ) + (T : ℂ) * Complex.I) =
        ((1 - x : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hζ1 : riemannZeta (1 - ((x : ℂ) + (T : ℂ) * Complex.I)) ≠ 0 := by
      rw [harg1]
      exact zeta_ne_zero_of_not_exceptional (x := 1 - x) (y := -T) (T := T)
        (by rw [abs_neg, abs_of_pos hT]) hT hgood
    have harg : 1 - ((x : ℂ) + (T : ℂ) * Complex.I) =
        starRingEnd ℂ (((1 - x : ℝ) : ℂ) + (T : ℂ) * Complex.I) := by
      simp [map_add, map_mul, Complex.conj_I]
      ring
    rw [harg]
    have hζ2 : riemannZeta (((1 - x : ℝ) : ℂ) + (T : ℂ) * Complex.I) ≠ 0 := by
      apply zeta_ne_zero_of_not_exceptional (x := 1 - x) (y := T) (T := T)
        (by rw [abs_of_pos hT]) hT hgood
    exact F_conj g _ hζ2
  -- integrability of the pieces
  have hcont1 : Continuous (fun x : ℝ =>
      (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * Complex.I)) *
        Phi g ((x : ℂ) + (T : ℂ) * Complex.I)) := by
    have hlin : Continuous (fun x : ℝ => (x : ℂ) + (T : ℂ) * Complex.I) := by fun_prop
    have hne1 : ∀ x : ℝ, ((x : ℂ) + (T : ℂ) * Complex.I) ≠ 1 := by
      intro x h
      have := congrArg Complex.im h
      simp at this
      linarith
    have hζne : ∀ x : ℝ, riemannZeta ((x : ℂ) + (T : ℂ) * Complex.I) ≠ 0 := fun x =>
      zeta_ne_zero_of_not_exceptional (x := x) (y := T) (T := T)
        (by rw [abs_of_pos hT]) hT hgood
    have hlog : Continuous (fun x : ℝ => logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * Complex.I)) := by
      rw [continuous_iff_continuousAt]
      intro x
      have hanal : AnalyticAt ℂ riemannZeta ((x : ℂ) + (T : ℂ) * Complex.I) :=
        analyticOn_riemannZeta _ (by simpa using hne1 x)
      have hlogA : AnalyticAt ℂ (logDeriv riemannZeta) ((x : ℂ) + (T : ℂ) * Complex.I) :=
        hanal.deriv.div hanal (hζne x)
      exact hlogA.continuousAt.comp (x := x)
        (f := fun y : ℝ => (y : ℂ) + (T : ℂ) * Complex.I) hlin.continuousAt
    have hPhi : Continuous (fun x : ℝ => Phi g ((x : ℂ) + (T : ℂ) * Complex.I)) :=
      (Phi_differentiable hg).continuous.comp hlin
    exact (hlog.neg).mul hPhi
  have hcont2 : Continuous (fun x : ℝ =>
      1 - ((x : ℂ) + (T : ℂ) * Complex.I)) := by fun_prop
  have hint1 : IntervalIntegrable (fun x : ℝ =>
      (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * Complex.I)) *
        Phi g ((x : ℂ) + (T : ℂ) * Complex.I)) volume a b :=
    hcont1.intervalIntegrable a b
  -- integrate the pointwise identity
  have hIntEq : (∫ x in a..b,
      ((-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * Complex.I)) *
          Phi g ((x : ℂ) + (T : ℂ) * Complex.I)
        + (-logDeriv riemannZeta (1 - ((x : ℂ) + (T : ℂ) * Complex.I))) *
          Phi g (1 - ((x : ℂ) + (T : ℂ) * Complex.I))))
      = - chiEdge g a b T := by
    rw [chiEdge]
    rw [intervalIntegral.integral_congr (fun x _ => hpt x)]
    rw [← intervalIntegral.integral_neg]
    congr 1
    ext x
    ring
  -- second piece is conjugate of the reflected edge
  have hSecond : (∫ x in a..b,
      (-logDeriv riemannZeta (1 - ((x : ℂ) + (T : ℂ) * Complex.I))) *
        Phi g (1 - ((x : ℂ) + (T : ℂ) * Complex.I)))
      = starRingEnd ℂ (topEdge g (1 - b) (1 - a) T) := by
    have hcont_ref : Continuous (fun y : ℝ =>
        (-logDeriv riemannZeta ((y : ℂ) + (T : ℂ) * Complex.I)) *
          Phi g ((y : ℂ) + (T : ℂ) * Complex.I)) := hcont1
    have h1 : (∫ x in a..b,
        (-logDeriv riemannZeta (1 - ((x : ℂ) + (T : ℂ) * Complex.I))) *
          Phi g (1 - ((x : ℂ) + (T : ℂ) * Complex.I)))
        = ∫ x in a..b, starRingEnd ℂ
            ((-logDeriv riemannZeta (((1 - x : ℝ) : ℂ) + (T : ℂ) * Complex.I)) *
              Phi g (((1 - x : ℝ) : ℂ) + (T : ℂ) * Complex.I)) := by
      exact intervalIntegral.integral_congr (fun x _ => hconj x)
    rw [h1]
    have h2 : (∫ x in a..b, starRingEnd ℂ
            ((-logDeriv riemannZeta (((1 - x : ℝ) : ℂ) + (T : ℂ) * Complex.I)) *
              Phi g (((1 - x : ℝ) : ℂ) + (T : ℂ) * Complex.I)))
        = starRingEnd ℂ (∫ x in a..b,
            (-logDeriv riemannZeta (((1 - x : ℝ) : ℂ) + (T : ℂ) * Complex.I)) *
              Phi g (((1 - x : ℝ) : ℂ) + (T : ℂ) * Complex.I)) := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      exact integral_conj
    rw [h2]
    congr 1
    have hcomp := intervalIntegral.integral_comp_sub_left
      (f := fun y : ℝ => (-logDeriv riemannZeta ((y : ℂ) + (T : ℂ) * Complex.I)) *
        Phi g ((y : ℂ) + (T : ℂ) * Complex.I)) (a := a) (b := b) (d := 1)
    simpa [topEdge] using hcomp
  -- combine
  have hsum : topEdge g a b T + starRingEnd ℂ (topEdge g (1 - b) (1 - a) T)
      = ∫ x in a..b,
        ((-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * Complex.I)) *
            Phi g ((x : ℂ) + (T : ℂ) * Complex.I)
          + (-logDeriv riemannZeta (1 - ((x : ℂ) + (T : ℂ) * Complex.I))) *
            Phi g (1 - ((x : ℂ) + (T : ℂ) * Complex.I))) := by
    rw [← hSecond]
    rw [topEdge]
    have hint2 : IntervalIntegrable (fun x : ℝ =>
        (-logDeriv riemannZeta (1 - ((x : ℂ) + (T : ℂ) * Complex.I))) *
          Phi g (1 - ((x : ℂ) + (T : ℂ) * Complex.I))) volume a b := by
      have hcont : Continuous (fun x : ℝ =>
          1 - ((x : ℂ) + (T : ℂ) * Complex.I)) := by fun_prop
      -- continuity of the second factor
      have hcont2' : Continuous (fun x : ℝ =>
          (-logDeriv riemannZeta (1 - ((x : ℂ) + (T : ℂ) * Complex.I))) *
            Phi g (1 - ((x : ℂ) + (T : ℂ) * Complex.I))) := by
        have hlin : Continuous (fun x : ℝ => 1 - ((x : ℂ) + (T : ℂ) * Complex.I)) := by fun_prop
        have hne1 : ∀ x : ℝ, 1 - ((x : ℂ) + (T : ℂ) * Complex.I) ≠ 1 := by
          intro x h
          have := congrArg Complex.im h
          simp at this
          linarith
        have hζne : ∀ x : ℝ, riemannZeta (1 - ((x : ℂ) + (T : ℂ) * Complex.I)) ≠ 0 := by
          intro x
          have harg1 : 1 - ((x : ℂ) + (T : ℂ) * Complex.I) =
              ((1 - x : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg1]
          exact zeta_ne_zero_of_not_exceptional (x := 1 - x) (y := -T) (T := T)
            (by rw [abs_neg, abs_of_pos hT]) hT hgood
        have hlog : Continuous (fun x : ℝ =>
            logDeriv riemannZeta (1 - ((x : ℂ) + (T : ℂ) * Complex.I))) := by
          rw [continuous_iff_continuousAt]
          intro x
          have hanal : AnalyticAt ℂ riemannZeta (1 - ((x : ℂ) + (T : ℂ) * Complex.I)) :=
            analyticOn_riemannZeta _ (by simpa using hne1 x)
          have hlogA : AnalyticAt ℂ (logDeriv riemannZeta)
              (1 - ((x : ℂ) + (T : ℂ) * Complex.I)) :=
            hanal.deriv.div hanal (hζne x)
          exact hlogA.continuousAt.comp (x := x)
            (f := fun y : ℝ => 1 - ((y : ℂ) + (T : ℂ) * Complex.I)) hlin.continuousAt
        have hPhi : Continuous (fun x : ℝ =>
            Phi g (1 - ((x : ℂ) + (T : ℂ) * Complex.I))) :=
          (Phi_differentiable hg).continuous.comp hlin
        exact (hlog.neg).mul hPhi
      exact hcont2'.intervalIntegrable a b
    rw [intervalIntegral.integral_add hint1 hint2]
  rw [hsum, hIntEq]

/-- Along non-exceptional heights, the top edge over `[a,b]` plus the conjugate of
the reflected top edge over `[1-b,1-a]` tends to zero. -/
theorem tendsto_topEdge_add_conj_reflected {g : ℝ → ℝ} (hg : EvenRealTest g) {a b : ℝ}
    (hab : a ≤ b) :
    Tendsto (fun T : ℝ => topEdge g a b T + starRingEnd ℂ (topEdge g (1 - b) (1 - a) T))
      (atTop ⊓ Filter.principal {T : ℝ | ¬ WeilHeight.ExceptionalHeight T}) (𝓝 0) := by
  have hchi : Tendsto (fun T : ℝ => chiEdge g a b T)
      (atTop ⊓ Filter.principal {T : ℝ | ¬ WeilHeight.ExceptionalHeight T}) (𝓝 0) :=
    (tendsto_chiEdge_zero hg hab).mono_left inf_le_left
  have hneg : Tendsto (fun T : ℝ => - chiEdge g a b T)
      (atTop ⊓ Filter.principal {T : ℝ | ¬ WeilHeight.ExceptionalHeight T}) (𝓝 0) := by
    simpa using hchi.neg
  refine hneg.congr' ?_
  have hge : ∀ᶠ T : ℝ in (atTop ⊓ Filter.principal {T : ℝ | ¬ WeilHeight.ExceptionalHeight T}),
      2 ≤ T := Filter.Eventually.filter_mono inf_le_left (eventually_ge_atTop 2)
  have hgood : ∀ᶠ T : ℝ in (atTop ⊓ Filter.principal {T : ℝ | ¬ WeilHeight.ExceptionalHeight T}),
      ¬ WeilHeight.ExceptionalHeight T := by
    have hmem : {T : ℝ | ¬ WeilHeight.ExceptionalHeight T} ∈
        Filter.principal {T : ℝ | ¬ WeilHeight.ExceptionalHeight T} := by simp
    exact Filter.Eventually.filter_mono inf_le_right hmem
  filter_upwards [hge, hgood] with T hT hgT
  have hpos : 0 < T := by linarith
  have hid := topEdge_add_conj_reflected hg hab hpos hgT
  rw [hid]

/-- **Reflection of horizontal-edge vanishing**: along non-exceptional heights the top
edge over `[a,b]` vanishes iff the top edge over the reflected interval `[1-b,1-a]`
vanishes. -/
theorem tendsto_topEdge_iff_reflected {g : ℝ → ℝ} (hg : EvenRealTest g) {a b : ℝ}
    (hab : a ≤ b) :
    Tendsto (fun T : ℝ => topEdge g a b T)
        (atTop ⊓ Filter.principal {T : ℝ | ¬ WeilHeight.ExceptionalHeight T}) (𝓝 0)
      ↔ Tendsto (fun T : ℝ => topEdge g (1 - b) (1 - a) T)
        (atTop ⊓ Filter.principal {T : ℝ | ¬ WeilHeight.ExceptionalHeight T}) (𝓝 0) := by
  have hsum := tendsto_topEdge_add_conj_reflected hg hab
  constructor
  · intro hA
    have hB := hsum.sub hA
    have hB0 : Tendsto (fun T : ℝ =>
        (topEdge g a b T + starRingEnd ℂ (topEdge g (1 - b) (1 - a) T)) - topEdge g a b T)
        (atTop ⊓ Filter.principal {T : ℝ | ¬ WeilHeight.ExceptionalHeight T}) (𝓝 0) := by
      simpa using hB
    have hB' : Tendsto (fun T : ℝ => starRingEnd ℂ (topEdge g (1 - b) (1 - a) T))
        (atTop ⊓ Filter.principal {T : ℝ | ¬ WeilHeight.ExceptionalHeight T}) (𝓝 0) := by
      refine Tendsto.congr (fun T => ?_) hB0
      ring
    have h := (Complex.continuous_conj.tendsto (0 : ℂ)).comp hB'
    simpa [Function.comp_def] using h
  · intro hB
    have hconj : Tendsto (fun T : ℝ => starRingEnd ℂ (topEdge g (1 - b) (1 - a) T))
        (atTop ⊓ Filter.principal {T : ℝ | ¬ WeilHeight.ExceptionalHeight T}) (𝓝 0) := by
      have h := (Complex.continuous_conj.tendsto (0 : ℂ)).comp hB
      simpa [Function.comp_def] using h
    have h := hsum.sub hconj
    have h0 : Tendsto (fun T : ℝ =>
        (topEdge g a b T + starRingEnd ℂ (topEdge g (1 - b) (1 - a) T)) -
          starRingEnd ℂ (topEdge g (1 - b) (1 - a) T))
        (atTop ⊓ Filter.principal {T : ℝ | ¬ WeilHeight.ExceptionalHeight T}) (𝓝 0) := by
      simpa using h
    refine Tendsto.congr (fun T => ?_) h0
    ring

/-- Unconditional real-part vanishing on any symmetric strip `[-ε, 1+ε]` (the
imaginary part is the contour-shift error). -/
theorem tendsto_topEdge_re_symmetric {g : ℝ → ℝ} (hg : EvenRealTest g) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℝ => (topEdge g (-ε) (1 + ε) T).re)
      (atTop ⊓ Filter.principal {T : ℝ | ¬ WeilHeight.ExceptionalHeight T}) (𝓝 0) := by
  have hs := tendsto_topEdge_add_conj_reflected hg (a := -ε) (b := 1 + ε) (by linarith)
  have heqfun : (fun T : ℝ => topEdge g (-ε) (1 + ε) T +
        starRingEnd ℂ (topEdge g (1 - (1 + ε)) (1 - (-ε)) T))
      = fun T : ℝ => topEdge g (-ε) (1 + ε) T +
        starRingEnd ℂ (topEdge g (-ε) (1 + ε) T) := by
    funext T
    rw [show 1 - (1 + ε) = -ε by ring, show 1 - (-ε) = 1 + ε by ring]
  rw [heqfun] at hs
  have hre : Tendsto (fun T : ℝ =>
      (topEdge g (-ε) (1 + ε) T + starRingEnd ℂ (topEdge g (-ε) (1 + ε) T)).re)
      (atTop ⊓ Filter.principal {T : ℝ | ¬ WeilHeight.ExceptionalHeight T}) (𝓝 0) := by
    have h := (Complex.continuous_re.tendsto (0 : ℂ)).comp hs
    simpa [Function.comp_def] using h
  have heq2 : (fun T : ℝ => (topEdge g (-ε) (1 + ε) T).re) =
      fun T : ℝ => (1 / 2 : ℝ) *
        (topEdge g (-ε) (1 + ε) T + starRingEnd ℂ (topEdge g (-ε) (1 + ε) T)).re := by
    funext T
    simp [Complex.add_re]
    ring
  rw [heq2]
  simpa using hre.const_mul (1 / 2 : ℝ)

/-- Simplicity plus the reflected-strip bound gives the explicit formula (3.1). -/
theorem explicitFormula31_of_reflectedStripGrowth_simple (h : ReflectedStripGrowth)
    (hS : WeilCritLineRe.SimpleNontrivialZeros) : WeilEF.ExplicitFormula31 :=
  WeilCritLineRe.explicitFormula31_of_contourMult_simple hS
    (contourShiftMult_of_reflectedStripGrowth h)

/-- Same in the `ExplicitFormula` normal form. -/
theorem explicitFormula_of_reflectedStripGrowth_simple (h : ReflectedStripGrowth)
    (hS : WeilCritLineRe.SimpleNontrivialZeros) : WeilEF.ExplicitFormula :=
  WeilCritLineRe.explicitFormula_of_contourMult_simple hS
    (contourShiftMult_of_reflectedStripGrowth h)

end

end WeilReflect
