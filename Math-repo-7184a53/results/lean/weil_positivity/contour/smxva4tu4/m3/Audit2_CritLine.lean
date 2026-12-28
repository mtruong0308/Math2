import Audit1_TestFunction

open Real Filter MeasureTheory Complex
open scoped Topology ContDiff

open Classical

namespace WeilAudit

open WeilEF WeilContour

section Multiplicity

/-- `ζ` is analytic at every point other than the pole `1`. -/
lemma analyticAt_riemannZeta_of_ne_one {z : ℂ} (hz : z ≠ 1) :
    AnalyticAt ℂ riemannZeta z :=
  analyticOn_riemannZeta z (by simpa using hz)

/-- Away from `1`, the analytic order of vanishing of `ζ` is finite. -/
lemma analyticOrderAt_riemannZeta_ne_top {z : ℂ} (hz : z ≠ 1) :
    analyticOrderAt riemannZeta z ≠ ⊤ := by
  have hpre : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hzmem : z ∈ ({1}ᶜ : Set ℂ) := by simpa using hz
  refine analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected hpre h2 hzmem ?_
  have h2an : AnalyticAt ℂ riemannZeta (2 : ℂ) := analyticOn_riemannZeta 2 h2
  rw [h2an.analyticOrderAt_eq_zero.mpr (riemannZeta_ne_zero_of_one_le_re (by simp))]
  exact ENat.zero_ne_top

/-- The multiplicity of `ρ` as a zero of `ζ` (order of vanishing). -/
noncomputable def zetaZeroMult (ρ : ℂ) : ℕ :=
  analyticOrderNatAt riemannZeta ρ

lemma zetaZeroMult_cast_analyticOrderAt {ρ : ℂ} (hρ : ρ ≠ 1) :
    (zetaZeroMult ρ : ℕ∞) = analyticOrderAt riemannZeta ρ :=
  Nat.cast_analyticOrderNatAt (analyticOrderAt_riemannZeta_ne_top hρ)

/-- A nontrivial zero has positive multiplicity. -/
lemma zetaZeroMult_pos {ρ : ℂ} (hρ : NontrivialZero ρ) : 0 < zetaZeroMult ρ := by
  have hne1 : ρ ≠ 1 := hρ.2.1
  have haz : AnalyticAt ℂ riemannZeta ρ := analyticAt_riemannZeta_of_ne_one hne1
  have hord : analyticOrderAt riemannZeta ρ ≠ 0 :=
    analyticOrderAt_ne_zero.mpr ⟨haz, hρ.zeta_eq_zero⟩
  rw [Nat.pos_iff_ne_zero]
  intro h0
  apply hord
  rw [← zetaZeroMult_cast_analyticOrderAt hne1, h0]
  simp

/-- Local factorization of `ζ` at a nontrivial zero. -/
lemma zetaZeroMult_spec {ρ : ℂ} (hρ : NontrivialZero ρ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
      ∀ᶠ z in 𝓝 ρ, riemannZeta z = (z - ρ) ^ (zetaZeroMult ρ) * g z := by
  have hne1 : ρ ≠ 1 := hρ.2.1
  have haz : AnalyticAt ℂ riemannZeta ρ := analyticAt_riemannZeta_of_ne_one hne1
  have hcast : analyticOrderAt riemannZeta ρ = (zetaZeroMult ρ : ℕ∞) :=
    (zetaZeroMult_cast_analyticOrderAt hne1).symm
  obtain ⟨g, hg_an, hg_ne, hg_eq⟩ := (haz.analyticOrderAt_eq_natCast).mp hcast
  refine ⟨g, hg_an, hg_ne, ?_⟩
  filter_upwards [hg_eq] with z hz
  simpa [smul_eq_mul] using hz

/-- Near a nontrivial zero `ρ`, the logarithmic derivative of `ζ` differs from
`m / (z - ρ)` by a bounded quantity. -/
lemma eventually_norm_logDeriv_sub_center_le {ρ : ℂ} (hρ : NontrivialZero ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝[≠] ρ,
      ‖logDeriv riemannZeta z - (zetaZeroMult ρ : ℂ) / (z - ρ)‖ ≤ C := by
  obtain ⟨g, hg_an, hg_ne, hg_eq⟩ := zetaZeroMult_spec hρ
  have hg_cont : ContinuousAt g ρ := hg_an.continuousAt
  have hgd_cont : ContinuousAt (deriv g) ρ := hg_an.deriv.continuousAt
  have hg_diff_ev : ∀ᶠ z in 𝓝 ρ, DifferentiableAt ℂ g z :=
    Complex.analyticAt_iff_eventually_differentiableAt.mp hg_an
  have hgpos : 0 < ‖g ρ‖ := norm_pos_iff.mpr hg_ne
  have hg_lower : ∀ᶠ z in 𝓝 ρ, ‖g ρ‖ / 2 ≤ ‖g z‖ := by
    have hcont : Tendsto (fun z => ‖g z‖) (𝓝 ρ) (𝓝 ‖g ρ‖) := hg_cont.norm
    exact (hcont.eventually (Ioi_mem_nhds (by linarith : ‖g ρ‖ / 2 < ‖g ρ‖))).mono
      (fun z hz => le_of_lt hz)
  have hgd_upper : ∀ᶠ z in 𝓝 ρ, ‖deriv g z‖ ≤ ‖deriv g ρ‖ + 1 := by
    have hcont : Tendsto (fun z => ‖deriv g z‖) (𝓝 ρ) (𝓝 ‖deriv g ρ‖) := hgd_cont.norm
    exact (hcont.eventually (Iio_mem_nhds (by linarith : ‖deriv g ρ‖ < ‖deriv g ρ‖ + 1))).mono
      (fun z hz => le_of_lt hz)
  -- rewrite `logDeriv ζ` on the punctured neighbourhood
  have hlogeq : logDeriv riemannZeta =ᶠ[𝓝[≠] ρ]
      logDeriv (fun w : ℂ => (w - ρ) ^ (zetaZeroMult ρ) * g w) :=
    logDeriv_congr_nhdsNE (hg_eq.filter_mono nhdsWithin_le_nhds)
  refine ⟨(‖deriv g ρ‖ + 1) / (‖g ρ‖ / 2), by positivity, ?_⟩
  filter_upwards [hlogeq, hg_diff_ev.filter_mono nhdsWithin_le_nhds,
    hg_lower.filter_mono nhdsWithin_le_nhds, hgd_upper.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz_eq hg_diff_z hg_low hgd_up hz_ne
  have hgz_pos : 0 < ‖g z‖ := by linarith
  have hgz_ne : g z ≠ 0 := norm_pos_iff.mp hgz_pos
  have hzρ : z - ρ ≠ 0 := sub_ne_zero.mpr hz_ne
  have hval : logDeriv riemannZeta z =
      (zetaZeroMult ρ : ℂ) / (z - ρ) + deriv g z / g z := by
    rw [hz_eq]
    rw [logDeriv_mul (f := fun w : ℂ => (w - ρ) ^ (zetaZeroMult ρ)) (g := g) z
      (pow_ne_zero _ hzρ) hgz_ne ((differentiableAt_id.sub_const ρ).pow (zetaZeroMult ρ)) hg_diff_z]
    have h1 : logDeriv (fun w : ℂ => (w - ρ) ^ (zetaZeroMult ρ)) z =
        (zetaZeroMult ρ : ℂ) * (1 / (z - ρ)) := by
      rw [logDeriv_fun_pow (f := fun w : ℂ => w - ρ) (by fun_prop)
        (zetaZeroMult ρ)]
      have h2 : logDeriv (fun w : ℂ => w - ρ) z = 1 / (z - ρ) := by
        rw [logDeriv_apply]
        simp
      rw [h2]
    rw [h1, logDeriv_apply]
    ring
  rw [hval]
  have hsub : (zetaZeroMult ρ : ℂ) / (z - ρ) + deriv g z / g z -
      (zetaZeroMult ρ : ℂ) / (z - ρ) = deriv g z / g z := by ring
  rw [hsub, norm_div]
  gcongr

/-- Non-integrability of the critical-line integrand at a critical-line zero. -/
lemma critLine_bigO_of_critical_zero {t0 : ℝ}
    (hζ : riemannZeta (1 / 2 + Complex.I * t0) = 0) {g : ℝ → ℝ} (hg : EvenRealTest g)
    (hΦ : Phi g (1 / 2 + Complex.I * t0) ≠ 0) :
    (fun t : ℝ => (t - t0)⁻¹) =O[𝓝[≠] t0]
      (fun t : ℝ => (-logDeriv riemannZeta (1 / 2 + Complex.I * t)) *
        Phi g (1 / 2 + Complex.I * t)) := by
  set ρ0 : ℂ := 1 / 2 + Complex.I * t0 with hρ0def
  have hρ : NontrivialZero ρ0 := by
    refine ⟨mem_riemannZetaZeros.mpr (by simpa [ρ0] using hζ), ?_, ?_⟩
    · intro h
      have hre := congrArg Complex.re h
      simp [hρ0def] at hre
    · rintro ⟨n, hn⟩
      have hre := congrArg Complex.re hn
      simp [hρ0def] at hre
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
  obtain ⟨C, hC0, hC⟩ := eventually_norm_logDeriv_sub_center_le hρ
  have hm_pos : 0 < zetaZeroMult ρ0 := zetaZeroMult_pos hρ
  have hm_ge : (1 : ℝ) ≤ (zetaZeroMult ρ0 : ℝ) := by exact_mod_cast hm_pos
  set u : ℝ → ℂ := fun t : ℝ => (1 / 2 : ℂ) + Complex.I * t with hudef
  have hu_cont : Continuous u := by fun_prop
  have hu_t0 : u t0 = ρ0 := rfl
  have hmap : Tendsto u (𝓝[≠] t0) (𝓝[≠] ρ0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h : Tendsto u (𝓝 t0) (𝓝 ρ0) := by
        simpa [hu_t0] using hu_cont.continuousAt.tendsto (x := t0)
      exact h.mono_left (nhdsWithin_le_nhds (s := ({t0}ᶜ : Set ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht ⊢
      intro h
      apply ht
      have := congrArg Complex.im h
      simpa [u, hρ0def] using this
  have hCcomp : ∀ᶠ t in 𝓝[≠] t0,
      ‖logDeriv riemannZeta (u t) - (zetaZeroMult ρ0 : ℂ) / (u t - ρ0)‖ ≤ C :=
    hmap.eventually hC
  have hΦcont : Continuous (fun t : ℝ => ‖Phi g (u t)‖) :=
    ((Phi_differentiable hg).continuous.norm).comp hu_cont
  have hΦevent : ∀ᶠ t in 𝓝[≠] t0, ‖Phi g ρ0‖ / 2 ≤ ‖Phi g (u t)‖ := by
    have hpos : 0 < ‖Phi g ρ0‖ := norm_pos_iff.mpr hΦ
    have hcont_at : ContinuousAt (fun t : ℝ => ‖Phi g (u t)‖) t0 := hΦcont.continuousAt
    have htend : Tendsto (fun t : ℝ => ‖Phi g (u t)‖) (𝓝 t0) (𝓝 ‖Phi g ρ0‖) := by
      simpa [hu_t0] using hcont_at.tendsto
    exact (htend.eventually (Ioi_mem_nhds (by linarith : ‖Phi g ρ0‖ / 2 < ‖Phi g ρ0‖))).filter_mono
      nhdsWithin_le_nhds |>.mono (fun t ht => le_of_lt ht)
  have hδ : 0 < 1 / (2 * (C + 1)) := by positivity
  have hball : ∀ᶠ t in 𝓝[≠] t0, |t - t0| < 1 / (2 * (C + 1)) := by
    have hmem : Metric.ball t0 (1 / (2 * (C + 1))) ∈ 𝓝[≠] t0 :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds t0 hδ)
    filter_upwards [hmem] with t ht
    simpa [Metric.mem_ball, Real.dist_eq] using ht
  have hbig : ∀ᶠ t in 𝓝[≠] t0,
      ‖(t - t0)⁻¹‖ ≤ (4 / ‖Phi g ρ0‖) *
        ‖(-logDeriv riemannZeta (u t)) * Phi g (u t)‖ := by
    filter_upwards [hCcomp, hΦevent, hball, self_mem_nhdsWithin] with t hCt hΦt hbt ht_ne
    have hz_ne : u t ≠ ρ0 := by
      intro h
      apply ht_ne
      have := congrArg Complex.im h
      simpa [u, hρ0def] using this
    have hsub : u t - ρ0 = Complex.I * ((t - t0 : ℝ) : ℂ) := by
      simp [u, hρ0def]
      ring
    have hnorm_sub : ‖u t - ρ0‖ = |t - t0| := by
      rw [hsub]
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsub_bound : ‖logDeriv riemannZeta (u t) - (zetaZeroMult ρ0 : ℂ) / (u t - ρ0)‖ ≤ C := hCt
    have hlower1 : ‖logDeriv riemannZeta (u t)‖ ≥
        ‖(zetaZeroMult ρ0 : ℂ) / (u t - ρ0)‖ - C := by
      have htri : ‖(zetaZeroMult ρ0 : ℂ) / (u t - ρ0)‖ ≤
          ‖logDeriv riemannZeta (u t)‖ + C := by
        calc ‖(zetaZeroMult ρ0 : ℂ) / (u t - ρ0)‖
            = ‖logDeriv riemannZeta (u t) -
                (logDeriv riemannZeta (u t) - (zetaZeroMult ρ0 : ℂ) / (u t - ρ0))‖ := by
                congr 1; ring
          _ ≤ ‖logDeriv riemannZeta (u t)‖ +
                ‖logDeriv riemannZeta (u t) - (zetaZeroMult ρ0 : ℂ) / (u t - ρ0)‖ :=
                norm_sub_le _ _
          _ ≤ ‖logDeriv riemannZeta (u t)‖ + C := by linarith [hsub_bound]
      linarith
    have hquot_norm : ‖(zetaZeroMult ρ0 : ℂ) / (u t - ρ0)‖ =
        (zetaZeroMult ρ0 : ℝ) / |t - t0| := by
      rw [norm_div, hnorm_sub]
      congr 1
      simp
    have ht_abs_pos : 0 < |t - t0| := abs_pos.mpr (sub_ne_zero.mpr ht_ne)
    have hlower2 : (1 : ℝ) / (2 * |t - t0|) ≤ ‖logDeriv riemannZeta (u t)‖ := by
      rw [hquot_norm] at hlower1
      have h1 : (1 : ℝ) / |t - t0| ≤ (zetaZeroMult ρ0 : ℝ) / |t - t0| := by
        gcongr
      have h2 : (1 : ℝ) / (2 * |t - t0|) ≤ 1 / |t - t0| - C := by
        rw [div_le_iff₀ (by positivity)]
        have h3 : 2 * |t - t0| * C ≤ 1 := by
          have hc1 : 0 < C + 1 := by linarith
          have hlt : |t - t0| * (2 * (C + 1)) < 1 := by
            calc |t - t0| * (2 * (C + 1)) < (1 / (2 * (C + 1))) * (2 * (C + 1)) := by
                  apply mul_lt_mul_of_pos_right hbt (by positivity)
              _ = 1 := by field_simp
          nlinarith [abs_nonneg (t - t0)]
        have hexp : (1 / |t - t0| - C) * (2 * |t - t0|) = 2 - 2 * |t - t0| * C := by
          field_simp [ht_abs_pos.ne']
        rw [hexp]
        linarith
      linarith
    have hΦpos : 0 < ‖Phi g ρ0‖ := norm_pos_iff.mpr hΦ
    have hprod : ‖(-logDeriv riemannZeta (u t)) * Phi g (u t)‖ =
        ‖logDeriv riemannZeta (u t)‖ * ‖Phi g (u t)‖ := by
      rw [norm_mul, norm_neg]
    rw [hprod]
    have hLHS : ‖(t - t0)⁻¹‖ = 1 / |t - t0| := by
      rw [norm_inv, Real.norm_eq_abs, one_div]
    rw [hLHS]
    have hfinal : (1 : ℝ) / |t - t0| ≤
        (4 / ‖Phi g ρ0‖) * (‖logDeriv riemannZeta (u t)‖ * ‖Phi g (u t)‖) := by
      have h1 : ‖logDeriv riemannZeta (u t)‖ * ‖Phi g (u t)‖ ≥
          (1 / (2 * |t - t0|)) * (‖Phi g ρ0‖ / 2) := by
        apply mul_le_mul hlower2 hΦt (by positivity)
        positivity
      have h2 : (4 / ‖Phi g ρ0‖) * ((1 / (2 * |t - t0|)) * (‖Phi g ρ0‖ / 2)) =
          1 / |t - t0| := by
        field_simp [hΦpos.ne', (abs_pos.mpr (sub_ne_zero.mpr ht_ne)).ne']
        ring
      calc (1 : ℝ) / |t - t0| = (4 / ‖Phi g ρ0‖) * ((1 / (2 * |t - t0|)) * (‖Phi g ρ0‖ / 2)) := h2.symm
        _ ≤ (4 / ‖Phi g ρ0‖) * (‖logDeriv riemannZeta (u t)‖ * ‖Phi g (u t)‖) := by
            apply mul_le_mul_of_nonneg_left h1 (by positivity)
    exact hfinal
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 / ‖Phi g ρ0‖, ?_⟩
  simpa [u] using hbig


theorem not_integrable_critLine_of_critical_zero {t0 : ℝ}
    (hζ : riemannZeta (1 / 2 + Complex.I * t0) = 0) {g : ℝ → ℝ} (hg : EvenRealTest g)
    (hΦ : Phi g (1 / 2 + Complex.I * t0) ≠ 0) :
    ¬ Integrable (fun t : ℝ =>
      (-logDeriv riemannZeta (1 / 2 + Complex.I * t)) * Phi g (1 / 2 + Complex.I * t)) := by
  have hbigO := critLine_bigO_of_critical_zero hζ hg hΦ
  have hnotint : ¬ IntervalIntegrable (fun t : ℝ =>
      (-logDeriv riemannZeta (1 / 2 + Complex.I * t)) * Phi g (1 / 2 + Complex.I * t))
      volume t0 (t0 + 1) := by
    refine not_intervalIntegrable_of_sub_inv_isBigO_punctured hbigO (by linarith) ?_
    simp [Set.uIcc]
  intro hint
  exact hnotint hint.intervalIntegrable



/-- The critical-line integrand is not interval-integrable on any non-trivial interval
containing a critical-line zero with `Φ_g ≠ 0`. -/
lemma not_intervalIntegrable_critLine_of_critical_zero {t0 : ℝ}
    (hζ : riemannZeta (1 / 2 + Complex.I * t0) = 0) {g : ℝ → ℝ} (hg : EvenRealTest g)
    (hΦ : Phi g (1 / 2 + Complex.I * t0) ≠ 0) {a b : ℝ} (hne : a ≠ b)
    (hc : t0 ∈ Set.uIcc a b) :
    ¬ IntervalIntegrable (fun t : ℝ =>
      (-logDeriv riemannZeta (1 / 2 + Complex.I * t)) * Phi g (1 / 2 + Complex.I * t))
      volume a b :=
  not_intervalIntegrable_of_sub_inv_isBigO_punctured
    (critLine_bigO_of_critical_zero hζ hg hΦ) hne hc

/-- At a critical-line zero with `Φ_g ≠ 0`, the truncated critical-line integral
`critLinePartial g T` is a junk value `0` for every `T > |t0|` (the integrand is not
Lebesgue integrable on `(-T, T)`). -/
lemma critLinePartial_eq_zero_of_critical_zero {t0 : ℝ}
    (hζ : riemannZeta (1 / 2 + Complex.I * t0) = 0) {g : ℝ → ℝ} (hg : EvenRealTest g)
    (hΦ : Phi g (1 / 2 + Complex.I * t0) ≠ 0) {T : ℝ} (hT : |t0| < T) :
    critLinePartial g T = 0 := by
  have hnot : ¬ IntervalIntegrable (fun t : ℝ =>
      (-logDeriv riemannZeta (1 / 2 + Complex.I * t)) * Phi g (1 / 2 + Complex.I * t))
      volume (-T) T := by
    refine not_intervalIntegrable_critLine_of_critical_zero hζ hg hΦ
      (by linarith [abs_nonneg t0] : -T ≠ T) ?_
    rw [Set.uIcc_of_le (by linarith [abs_nonneg t0] : -T ≤ T)]
    rw [Set.mem_Icc]
    constructor <;> linarith [neg_abs_le t0, le_abs_self t0, abs_nonneg t0]
  unfold critLinePartial
  rw [intervalIntegral.integral_undef hnot]
  simp

/-- **Audit theorem**: `CritLineIntegrable` forces `ζ` to have no zeros on the critical line. -/
theorem critLineIntegrable_imp_no_critical_zero (hCI : WeilContour.CritLineIntegrable) :
    ∀ t : ℝ, riemannZeta (1 / 2 + Complex.I * t) ≠ 0 := by
  intro t0 ht0
  obtain ⟨g, hg, hΦ⟩ := exists_Phi_ne_zero_critical_line t0
  exact not_integrable_critLine_of_critical_zero ht0 hg hΦ (hCI g hg)

/-- The explicit-route hypothesis `CritLineIntegrable` is incompatible with `RiemannHypothesis`
unless there are no nontrivial zeros at all: under RH, `zeroSet T` is empty. -/
theorem zeroSet_eq_empty_of_critLineIntegrable_of_RH
    (hCI : WeilContour.CritLineIntegrable) (hRH : RiemannHypothesis) (T : ℝ) :
    zeroSet T = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ρ hρ
  rw [mem_zeroSet] at hρ
  obtain ⟨-, hnz⟩ := hρ
  have hre : ρ.re = 1 / 2 := hRH ρ hnz.1 hnz.2.2 hnz.2.1
  have him : ρ = 1 / 2 + Complex.I * ρ.im := by
    calc ρ = (ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I := (Complex.re_add_im ρ).symm
      _ = (1 / 2 : ℂ) + Complex.I * (ρ.im : ℂ) := by rw [hre]; push_cast; ring
  have hzero : riemannZeta (1 / 2 + Complex.I * ρ.im) = 0 := by
    rw [← him]; exact hnz.zeta_eq_zero
  exact critLineIntegrable_imp_no_critical_zero hCI ρ.im hzero

end Multiplicity

end WeilAudit
