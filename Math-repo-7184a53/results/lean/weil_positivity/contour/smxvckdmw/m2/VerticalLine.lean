import CorrectedReduction

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators ContDiff

open Classical

namespace WeilCritLineDV

open WeilCritLineRe WeilEF WeilContour

/-! ## A uniform bound on `‖ζ'/ζ‖` on a right half-plane `Re s ≥ c₀ > 1` -/

/-- On any half-plane `Re s ≥ c₀` with `c₀ > 1`, the logarithmic derivative of `ζ` is
uniformly bounded.  This is the elementary Dirichlet-series bound
`‖ζ'/ζ(s)‖ ≤ ∑' n, ‖Λ(n) n^{-c₀}‖`. -/
theorem exists_norm_logDeriv_riemannZeta_le {c0 : ℝ} (hc0 : 1 < c0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, c0 ≤ s.re → ‖logDeriv riemannZeta s‖ ≤ B := by
  set fΛ : ℕ → ℂ := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) with hfΛ
  have hsum0 : LSeriesSummable fΛ (c0 : ℂ) := by
    apply ArithmeticFunction.LSeriesSummable_vonMangoldt
    simpa using hc0
  have hBnn : 0 ≤ ∑' n : ℕ, ‖LSeries.term fΛ (c0 : ℂ) n‖ :=
    tsum_nonneg (fun n => norm_nonneg _)
  refine ⟨∑' n : ℕ, ‖LSeries.term fΛ (c0 : ℂ) n‖, hBnn, ?_⟩
  intro s hs
  have hs1 : 1 < s.re := lt_of_lt_of_le hc0 hs
  have hsums : LSeriesSummable fΛ s :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs1
  have hneg : -logDeriv riemannZeta s = ∑' n : ℕ, LSeries.term fΛ s n :=
    WeilMP.neg_logDeriv_eq_tsum hs1
  have hnorm : ‖logDeriv riemannZeta s‖ = ‖∑' n : ℕ, LSeries.term fΛ s n‖ := by
    rw [← hneg, norm_neg]
  rw [hnorm]
  refine (norm_tsum_le_tsum_norm hsums.norm).trans ?_
  refine Summable.tsum_le_tsum (f := fun n : ℕ => ‖LSeries.term fΛ s n‖)
    (g := fun n : ℕ => ‖LSeries.term fΛ (c0 : ℂ) n‖) (fun n => ?_)
    (by simpa using hsums.norm) (by simpa using hsum0.norm)
  -- `‖term fΛ s n‖ ≤ ‖term fΛ c₀ n‖` since `c₀ ≤ s.re`
  exact LSeries.norm_term_le_of_re_le_re fΛ hs n

/-! ## Uniform decay of `Φ_g` on a vertical strip -/

/-- Uniform decay `‖Φ_g(s)‖ ≤ C / (1 + (Im s)^2)` on `a ≤ Re s ≤ b` when `a > 1/2`.
(Adapted from the m2 draft `ContourShift.lean`.) -/
theorem exists_Phi_decay_strip {g : ℝ → ℝ} (hg : EvenRealTest g) {a b : ℝ}
    (ha : 1 / 2 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖Phi g s‖ ≤ C / (1 + s.im ^ 2) := by
  obtain ⟨R, hR0, hR⟩ := hg.exists_support_radius
  have hcs2 : HasCompactSupport (deriv (deriv g)) := hg.compact_support.deriv.deriv
  have hcont2 : Continuous (deriv (deriv g)) := by
    have h' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg.contDiff).2
    exact (contDiff_infty_iff_deriv.mp h').2.continuous
  let M0 : ℝ := ∫ u : ℝ, ‖deriv (deriv g) u‖
  have hM0nn : 0 ≤ M0 := integral_nonneg (fun u => norm_nonneg _)
  have hInt2 : Integrable (fun u : ℝ => ‖deriv (deriv g) u‖) :=
    (hcont2.integrable_of_hasCompactSupport hcs2).norm
  obtain ⟨R2, hR20, hR2⟩ := WeilZeroConv.exists_support_radius_complex
    (fun u : ℝ => ((deriv (deriv g) u : ℝ) : ℂ)) (WeilZeroConv.hasCompactSupport_ofReal_comp hcs2)
  have hR2' : ∀ u : ℝ, R2 < |u| → deriv (deriv g) u = 0 := by
    intro u hu
    exact_mod_cast hR2 u hu
  let M : ℝ := max |a - 1 / 2| |b - 1 / 2|
  have hMnn : 0 ≤ M := by positivity
  let E : ℝ := Real.exp (M * R2)
  have hEnn : 0 ≤ E := (Real.exp_pos _).le
  let C : ℝ := 2 * E * M0 * (1 + 1 / (a - 1 / 2) ^ 2)
  have hCnn : 0 ≤ C := by positivity
  refine ⟨C, hCnn, fun s hs0 hs1 => ?_⟩
  have hre : 0 < (s - 1 / 2).re := by simp; linarith
  have ha0 : s - 1 / 2 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have h2ibp := WeilZeroConv.Phi_two_ibp g hg.contDiff hg.compact_support (s - 1 / 2) ha0
  have hbound : ∀ u : ℝ,
      ‖((deriv (deriv g) u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u)‖ ≤ E * ‖deriv (deriv g) u‖ := by
    intro u
    by_cases hu : deriv (deriv g) u = 0
    · simp [hu]
    · have huR : |u| ≤ R2 := not_lt.mp (fun hgt => hu (hR2' u hgt))
      have hre_le : ((s - 1 / 2) * (u : ℂ)).re ≤ M * R2 := by
        rw [Complex.mul_re]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re,
          Complex.div_ofNat_im, mul_zero, sub_zero]
        have h1 : |s.re - 1 / 2| ≤ M := by
          rw [abs_le]
          constructor
          · have h2 : |a - 1 / 2| ≤ M := le_max_left _ _
            have h3 : -(a - 1 / 2) ≤ |a - 1 / 2| := by
              have := abs_nonneg (a - 1 / 2)
              linarith
            linarith [hs0]
          · have h2 : |b - 1 / 2| ≤ M := le_max_right _ _
            have h3 : b - 1 / 2 ≤ |b - 1 / 2| := le_abs_self _
            linarith
        have h2 : |(s.re - 1 / 2) * u| ≤ M * R2 := by
          rw [abs_mul]
          exact mul_le_mul h1 huR (abs_nonneg _) hMnn
        have h3 : (s.re - 1 / 2) * u ≤ |(s.re - 1 / 2) * u| := le_abs_self _
        exact le_trans h3 h2
      have hexp : ‖Complex.exp ((s - 1 / 2) * u)‖ ≤ E := by
        rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hre_le
      calc ‖((deriv (deriv g) u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u)‖
          = ‖((deriv (deriv g) u : ℝ) : ℂ)‖ * ‖Complex.exp ((s - 1 / 2) * u)‖ := norm_mul _ _
        _ = ‖deriv (deriv g) u‖ * ‖Complex.exp ((s - 1 / 2) * u)‖ := by rw [Complex.norm_real]
        _ ≤ ‖deriv (deriv g) u‖ * E := mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
        _ = E * ‖deriv (deriv g) u‖ := by ring
  have hint_bound : Integrable (fun u : ℝ => E * ‖deriv (deriv g) u‖) := hInt2.const_mul E
  have hnorm_int : ‖∫ u : ℝ, ((deriv (deriv g) u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u)‖ ≤ E * M0 := by
    calc ‖∫ u : ℝ, ((deriv (deriv g) u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u)‖
        ≤ ∫ u : ℝ, ‖((deriv (deriv g) u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, E * ‖deriv (deriv g) u‖ :=
          integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _)) hint_bound
            (Eventually.of_forall hbound)
      _ = E * M0 := by rw [integral_const_mul]
  have hsqpos : 0 < ‖s - 1 / 2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha0)
  have hPhi_norm : ‖Phi g s‖ ≤ E * M0 / ‖s - 1 / 2‖ ^ 2 := by
    unfold Phi
    rw [h2ibp]
    rw [norm_mul, norm_inv, norm_pow]
    calc (‖s - 1 / 2‖ ^ 2)⁻¹ *
          ‖∫ u : ℝ, ((deriv (deriv g) u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u)‖
        ≤ (‖s - 1 / 2‖ ^ 2)⁻¹ * (E * M0) :=
          mul_le_mul_of_nonneg_left hnorm_int (by positivity)
      _ = E * M0 / ‖s - 1 / 2‖ ^ 2 := by field_simp
  have hnorm_sq : ‖s - 1 / 2‖ ^ 2 = (s.re - 1 / 2) ^ 2 + s.im ^ 2 := by
    have hre' : (s - 1 / 2).re = s.re - 1 / 2 := by simp
    have him' : (s - 1 / 2).im = s.im := by simp
    rw [Complex.sq_norm, Complex.normSq_apply, hre', him']
    ring
  have hapos : 0 < a - 1 / 2 := by linarith
  by_cases him : |s.im| ≤ 1
  · have h1 : 1 / (1 + s.im ^ 2) ≥ 1 / 2 := by
      rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [sq_abs s.im, abs_le.mp him]
    have hsq : (a - 1 / 2) ^ 2 ≤ ‖s - 1 / 2‖ ^ 2 := by
      rw [hnorm_sq]
      have hle : a - 1 / 2 ≤ s.re - 1 / 2 := by linarith
      nlinarith [sq_nonneg s.im]
    have h2 : ‖Phi g s‖ ≤ E * M0 / (a - 1 / 2) ^ 2 := by
      refine le_trans hPhi_norm ?_
      exact div_le_div_of_nonneg_left (mul_nonneg hEnn hM0nn) (by positivity) hsq
    have hCge : E * M0 / (a - 1 / 2) ^ 2 ≤ C / (1 + s.im ^ 2) := by
      have hCeq : C / 2 = E * M0 * (1 + 1 / (a - 1 / 2) ^ 2) := by
        dsimp [C]; ring
      have hdenpos : 0 < 1 + s.im ^ 2 := by positivity
      calc E * M0 / (a - 1 / 2) ^ 2 ≤ C / 2 := by
            rw [hCeq]
            have hpos : 0 < (a - 1 / 2) ^ 2 := by positivity
            rw [div_le_iff₀ hpos]
            have hmulq : (1 + 1 / (a - 1 / 2) ^ 2) * (a - 1 / 2) ^ 2
                = (a - 1 / 2) ^ 2 + 1 := by
              rw [add_mul, one_mul, one_div_mul_cancel (ne_of_gt hpos)]
            rw [mul_assoc, hmulq]
            nlinarith [mul_nonneg (mul_nonneg hEnn hM0nn) hpos.le]
        _ ≤ C / (1 + s.im ^ 2) := by
            calc C / 2 = C * (1 / 2) := by ring
              _ ≤ C * (1 / (1 + s.im ^ 2)) := mul_le_mul_of_nonneg_left h1 hCnn
              _ = C / (1 + s.im ^ 2) := by ring
    exact le_trans h2 hCge
  · push_neg at him
    have hsq_ge : s.im ^ 2 ≤ ‖s - 1 / 2‖ ^ 2 := by
      rw [hnorm_sq]; nlinarith [sq_nonneg (s.re - 1 / 2)]
    have himpos : 0 < s.im ^ 2 := by
      nlinarith [sq_abs s.im, him]
    have h1 : E * M0 / ‖s - 1 / 2‖ ^ 2 ≤ E * M0 / s.im ^ 2 :=
      div_le_div_of_nonneg_left (mul_nonneg hEnn hM0nn) himpos hsq_ge
    have h2 : E * M0 / s.im ^ 2 ≤ E * M0 / ((1 + s.im ^ 2) / 2) := by
      apply div_le_div_of_nonneg_left (mul_nonneg hEnn hM0nn) (by positivity)
      nlinarith [sq_abs s.im, him]
    have hCge : 2 * (E * M0) ≤ C := by
      have hfac : 1 ≤ 1 + 1 / (a - 1 / 2) ^ 2 := by
        have : 0 ≤ 1 / (a - 1 / 2) ^ 2 := by positivity
        linarith
      have hEM : 0 ≤ E * M0 := mul_nonneg hEnn hM0nn
      calc 2 * (E * M0) = 2 * (E * M0) * 1 := by ring
        _ ≤ 2 * (E * M0) * (1 + 1 / (a - 1 / 2) ^ 2) := by
            exact mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = C := by dsimp [C]; ring
    have h3 : E * M0 / s.im ^ 2 ≤ C / (1 + s.im ^ 2) := by
      calc E * M0 / s.im ^ 2 ≤ E * M0 / ((1 + s.im ^ 2) / 2) := h2
        _ = 2 * (E * M0) / (1 + s.im ^ 2) := by
            have hd : 1 + s.im ^ 2 ≠ 0 := by positivity
            field_simp [hd]
        _ ≤ C / (1 + s.im ^ 2) := by
            exact div_le_div_of_nonneg_right hCge (by positivity)
    exact le_trans (le_trans hPhi_norm h1) h3


/-! ## Vertical-line invariance via Cauchy–Goursat -/

/-- The holomorphic integrand `F(s) = (-ζ'/ζ)(s) · Φ_g(s)` on `Re s > 1`. -/
noncomputable def F (g : ℝ → ℝ) (s : ℂ) : ℂ :=
  (-logDeriv riemannZeta s) * Phi g s

lemma differentiableAt_F {g : ℝ → ℝ} (hg : EvenRealTest g) {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ (F g) s := by
  have hne1 : s ≠ 1 := by
    intro h
    rw [h] at hs
    simp at hs
  have hζa : AnalyticAt ℂ riemannZeta s := by
    have hopen : IsOpen (({1} : Set ℂ)ᶜ) := isOpen_compl_singleton
    refine DifferentiableOn.analyticAt (s := ({1} : Set ℂ)ᶜ) ?_ (hopen.mem_nhds hne1)
    intro z hz
    have hz1 : z ≠ 1 := by simpa using hz
    exact (differentiableAt_riemannZeta hz1).differentiableWithinAt
  have hζ0 : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hquot : AnalyticAt ℂ (deriv riemannZeta / riemannZeta) s :=
    hζa.deriv.div hζa hζ0
  have hlog : DifferentiableAt ℂ (fun s : ℂ => logDeriv riemannZeta s) s := by
    have heq : (fun z : ℂ => logDeriv riemannZeta z) = (deriv riemannZeta / riemannZeta) := by
      funext z; rw [Pi.div_apply, logDeriv_apply]
    rw [heq]
    exact hquot.differentiableAt
  have hPhi : DifferentiableAt ℂ (fun s : ℂ => Phi g s) s := Phi_differentiable hg s
  have h3 : DifferentiableAt ℂ (fun s : ℂ => (-logDeriv riemannZeta s) * Phi g s) s :=
    hlog.neg.mul hPhi
  change DifferentiableAt ℂ (fun s : ℂ => (-logDeriv riemannZeta s) * Phi g s) s
  exact h3

lemma vertical_eq_lineIntegralTrunc (g : ℝ → ℝ) (c T : ℝ) :
    ∫ y in (-T)..T, F g ((c : ℂ) + (y : ℂ) * I) =
      2 * (Real.pi : ℂ) * lineIntegralTrunc g c T := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hpi
  have hint : ∫ y in (-T)..T, F g ((c : ℂ) + (y : ℂ) * I) =
      ∫ t in (-T)..T,
        (-logDeriv riemannZeta (c + Complex.I * t)) * Phi g (c + Complex.I * t) := by
    apply intervalIntegral.integral_congr
    intro y _
    simp only [F]
    congr 1 <;> ring
  rw [hint, lineIntegralTrunc]
  have hcancel : (2 * (Real.pi : ℂ)) * (1 / (2 * (Real.pi : ℂ))) = 1 := by
    field_simp
  rw [← mul_assoc, hcancel, one_mul]

/-- **Cauchy–Goursat identity on the rectangle `[c1,c2] × [-T,T]`** (with `1 < c1 ≤ c2`):
the difference of the two vertical integrals equals the integral over the horizontal edges. -/
lemma lineIntegralTrunc_sub_eq_integral {g : ℝ → ℝ} (hg : EvenRealTest g)
    {c1 c2 T : ℝ} (hc1 : 1 < c1) (hc12 : c1 ≤ c2) :
    lineIntegralTrunc g c2 T - lineIntegralTrunc g c1 T =
      (1 / (2 * (Real.pi : ℂ) * I)) *
        ∫ x in c1..c2,
          (F g ((x : ℂ) + (T : ℂ) * I) - F g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) := by
  have hdiff : DifferentiableOn ℂ (F g) (Complex.Rectangle ⟨c1, -T⟩ ⟨c2, T⟩) := by
    intro s hs
    rw [Complex.Rectangle, mem_reProdIm, Set.uIcc_of_le hc12] at hs
    have hsre : c1 ≤ s.re := hs.1.1
    exact (differentiableAt_F hg (lt_of_lt_of_le hc1 hsre)).differentiableWithinAt
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (F g)
    ⟨c1, -T⟩ ⟨c2, T⟩ hdiff
  -- Simplify the rectangle boundary expression
  have hzre : ((⟨c1, -T⟩ : ℂ)).re = c1 := rfl
  have hzim : ((⟨c1, -T⟩ : ℂ)).im = -T := rfl
  have hwre : ((⟨c2, T⟩ : ℂ)).re = c2 := rfl
  have hwim : ((⟨c2, T⟩ : ℂ)).im = T := rfl
  rw [hzre, hzim, hwre, hwim] at hrect
  have hC1 : ∫ y in (-T)..T, F g ((c1 : ℂ) + (y : ℂ) * I) =
      2 * (Real.pi : ℂ) * lineIntegralTrunc g c1 T := vertical_eq_lineIntegralTrunc g c1 T
  have hC2 : ∫ y in (-T)..T, F g ((c2 : ℂ) + (y : ℂ) * I) =
      2 * (Real.pi : ℂ) * lineIntegralTrunc g c2 T := vertical_eq_lineIntegralTrunc g c2 T
  rw [hC1, hC2] at hrect
  -- hrect : (A - B) + I • (2π • L2) - I • (2π • L1) = 0
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  have hAB : (∫ x in c1..c2, F g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ x in c1..c2, F g ((x : ℂ) + (T : ℂ) * I)) +
      I * (2 * (Real.pi : ℂ) * lineIntegralTrunc g c2 T) -
      I * (2 * (Real.pi : ℂ) * lineIntegralTrunc g c1 T) = 0 := by
    simpa [smul_eq_mul] using hrect
  have hsub : (∫ x in c1..c2, (F g ((x : ℂ) + (T : ℂ) * I) -
        F g ((x : ℂ) + ((-T : ℝ) : ℂ) * I))) =
      (∫ x in c1..c2, F g ((x : ℂ) + (T : ℂ) * I)) -
        (∫ x in c1..c2, F g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) := by
    have hcont1 : ContinuousOn (fun x : ℝ => F g ((x : ℂ) + (T : ℂ) * I))
        (Set.uIcc c1 c2) := by
      intro x hx
      rw [Set.uIcc_of_le hc12] at hx
      have hFd : DifferentiableAt ℂ (F g) ((x : ℂ) + (T : ℂ) * I) := by
        apply differentiableAt_F hg
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        simp_all
        linarith [hx.1]
      have hlin : ContinuousAt (fun x : ℝ => ((x : ℂ) + (T : ℂ) * I)) x := by fun_prop
      exact (ContinuousAt.comp (f := fun x : ℝ => ((x : ℂ) + (T : ℂ) * I))
        (g := F g) hFd.continuousAt hlin).continuousWithinAt
    have hcont2 : ContinuousOn (fun x : ℝ => F g ((x : ℂ) + ((-T : ℝ) : ℂ) * I))
        (Set.uIcc c1 c2) := by
      intro x hx
      rw [Set.uIcc_of_le hc12] at hx
      have hFd : DifferentiableAt ℂ (F g) ((x : ℂ) + ((-T : ℝ) : ℂ) * I) := by
        apply differentiableAt_F hg
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        simp_all
        linarith [hx.1]
      have hlin : ContinuousAt (fun x : ℝ => ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) x := by fun_prop
      exact (ContinuousAt.comp (f := fun x : ℝ => ((x : ℂ) + ((-T : ℝ) : ℂ) * I))
        (g := F g) hFd.continuousAt hlin).continuousWithinAt
    exact intervalIntegral.integral_sub (hcont1.intervalIntegrable)
      (hcont2.intervalIntegrable)
  have hEq : (2 * (Real.pi : ℂ) * I) * (lineIntegralTrunc g c2 T - lineIntegralTrunc g c1 T) =
      ∫ x in c1..c2, (F g ((x : ℂ) + (T : ℂ) * I) - F g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) := by
    rw [hsub]
    linear_combination hAB
  rw [← hEq]
  field_simp [h2piI]


/-! ## Vanishing of the vertical-line difference -/

lemma norm_coef_one_div_two_pi_I :
    ‖(1 : ℂ) / (2 * (Real.pi : ℂ) * I)‖ = 1 / (2 * Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hpi' : ‖(Real.pi : ℂ)‖ = Real.pi := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
  rw [h2, hpi']

/-- Quantitative Cauchy–Goursat bound with explicit constants: for `1 < c1 ≤ c2`,
`‖lineIntegralTrunc g c2 T - lineIntegralTrunc g c1 T‖ ≤ B·Cg·(c2-c1)/(π(1+T²))`. -/
lemma norm_lineIntegralTrunc_sub_le_const {g : ℝ → ℝ} (hg : EvenRealTest g)
    {B Cg c1 c2 T : ℝ} (hBnn : 0 ≤ B) (hCgnn : 0 ≤ Cg)
    (hc1 : 1 < c1) (hc12 : c1 ≤ c2)
    (hB : ∀ s : ℂ, c1 ≤ s.re → ‖logDeriv riemannZeta s‖ ≤ B)
    (hCg : ∀ s : ℂ, c1 ≤ s.re → s.re ≤ c2 → ‖Phi g s‖ ≤ Cg / (1 + s.im ^ 2)) :
    ‖lineIntegralTrunc g c2 T - lineIntegralTrunc g c1 T‖ ≤
      (B * Cg * (c2 - c1) / Real.pi) / (1 + T ^ 2) := by
  have hInt : ‖∫ x in c1..c2, (F g ((x : ℂ) + (T : ℂ) * I) -
      F g ((x : ℂ) + ((-T : ℝ) : ℂ) * I))‖ ≤
      (2 * B * Cg / (1 + T ^ 2)) * (c2 - c1) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := c1) (b := c2)
      (C := 2 * B * Cg / (1 + T ^ 2))
      (f := fun x : ℝ => F g ((x : ℂ) + (T : ℂ) * I) -
        F g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) ?_
    · rwa [abs_of_nonneg (by linarith : 0 ≤ c2 - c1)] at hb
    intro x hx
    rw [Set.uIoc_of_le hc12] at hx
    have hx1 : c1 ≤ x := le_of_lt hx.1
    have hx2 : x ≤ c2 := hx.2
    have hre1 : c1 ≤ (((x : ℂ) + (T : ℂ) * I)).re := by simp [hx1]
    have hre2 : (((x : ℂ) + (T : ℂ) * I)).re ≤ c2 := by simp [hx2]
    have hre1' : c1 ≤ (((x : ℂ) + ((-T : ℝ) : ℂ) * I)).re := by simp [hx1]
    have hre2' : (((x : ℂ) + ((-T : ℝ) : ℂ) * I)).re ≤ c2 := by simp [hx2]
    have him1 : (((x : ℂ) + (T : ℂ) * I)).im = T := by simp
    have him1' : (((x : ℂ) + ((-T : ℝ) : ℂ) * I)).im = -T := by simp
    have hF1 : ‖F g ((x : ℂ) + (T : ℂ) * I)‖ ≤ B * Cg / (1 + T ^ 2) := by
      rw [F, norm_mul, norm_neg]
      calc ‖logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)‖ *
            ‖Phi g ((x : ℂ) + (T : ℂ) * I)‖
          ≤ B * (Cg / (1 + T ^ 2)) := by
            apply mul_le_mul (hB _ hre1) ?_ (norm_nonneg _) hBnn
            simpa [him1] using hCg _ hre1 hre2
        _ = B * Cg / (1 + T ^ 2) := by ring
    have hF2 : ‖F g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ B * Cg / (1 + T ^ 2) := by
      rw [F, norm_mul, norm_neg]
      calc ‖logDeriv riemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖ *
            ‖Phi g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖
          ≤ B * (Cg / (1 + T ^ 2)) := by
            apply mul_le_mul (hB _ hre1') ?_ (norm_nonneg _) hBnn
            have hsq : (-T) ^ 2 = T ^ 2 := by ring
            simpa [him1', hsq] using hCg _ hre1' hre2'
        _ = B * Cg / (1 + T ^ 2) := by ring
    calc ‖F g ((x : ℂ) + (T : ℂ) * I) - F g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖
        ≤ ‖F g ((x : ℂ) + (T : ℂ) * I)‖ + ‖F g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖ :=
          norm_sub_le _ _
      _ ≤ B * Cg / (1 + T ^ 2) + B * Cg / (1 + T ^ 2) := add_le_add hF1 hF2
      _ = 2 * B * Cg / (1 + T ^ 2) := by ring
  rw [lineIntegralTrunc_sub_eq_integral hg hc1 hc12]
  calc ‖((1 : ℂ) / (2 * (Real.pi : ℂ) * I)) *
        ∫ x in c1..c2, (F g ((x : ℂ) + (T : ℂ) * I) -
          F g ((x : ℂ) + ((-T : ℝ) : ℂ) * I))‖
      = ‖(1 : ℂ) / (2 * (Real.pi : ℂ) * I)‖ *
          ‖∫ x in c1..c2, (F g ((x : ℂ) + (T : ℂ) * I) -
            F g ((x : ℂ) + ((-T : ℝ) : ℂ) * I))‖ := norm_mul _ _
    _ ≤ (1 / (2 * Real.pi)) * ((2 * B * Cg / (1 + T ^ 2)) * (c2 - c1)) := by
        rw [norm_coef_one_div_two_pi_I]
        exact mul_le_mul_of_nonneg_left hInt (by positivity)
    _ = (B * Cg * (c2 - c1) / Real.pi) / (1 + T ^ 2) := by
        field_simp

/-- The vertical-line truncations at `1 < c1 ≤ c2` have the same limit. -/
theorem tendsto_lineIntegralTrunc_sub_of_le {g : ℝ → ℝ} (hg : EvenRealTest g)
    {c1 c2 : ℝ} (hc1 : 1 < c1) (hc12 : c1 ≤ c2) :
    Tendsto (fun T : ℝ => lineIntegralTrunc g c2 T - lineIntegralTrunc g c1 T)
      atTop (𝓝 0) := by
  obtain ⟨B, hBnn, hB⟩ := exists_norm_logDeriv_riemannZeta_le hc1
  obtain ⟨Cg, hCgnn, hCg⟩ := exists_Phi_decay_strip hg (a := c1) (b := c2) (by linarith)
  let K : ℝ := B * Cg * (c2 - c1) / Real.pi
  have hsq : Tendsto (fun T : ℝ => 1 + T ^ 2) atTop atTop := by
    have h1 : Tendsto (fun T : ℝ => T ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
    have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    exact hconst.add_atTop h1
  have hKlim : Tendsto (fun T : ℝ => K / (1 + T ^ 2)) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds hsq
  refine squeeze_zero_norm' (a := fun T : ℝ => K / (1 + T ^ 2)) ?_ hKlim
  filter_upwards with T
  exact norm_lineIntegralTrunc_sub_le_const hg hBnn hCgnn hc1 hc12 hB hCg

/-- **The vertical-line truncations at different abscissae `c1, c2 > 1` have the same
limit**: their difference tends to `0` as `T → ∞`. -/
theorem tendsto_lineIntegralTrunc_sub {g : ℝ → ℝ} (hg : EvenRealTest g)
    {c1 c2 : ℝ} (hc1 : 1 < c1) (hc2 : 1 < c2) :
    Tendsto (fun T : ℝ => lineIntegralTrunc g c2 T - lineIntegralTrunc g c1 T)
      atTop (𝓝 0) := by
  rcases le_total c1 c2 with h | h
  · exact tendsto_lineIntegralTrunc_sub_of_le hg hc1 h
  · have h' := tendsto_lineIntegralTrunc_sub_of_le hg hc2 h
    have hneg : Tendsto (fun T : ℝ => -(lineIntegralTrunc g c1 T - lineIntegralTrunc g c2 T))
        atTop (𝓝 0) := by simpa using h'.neg
    refine hneg.congr (fun T => ?_)
    ring

/-- The `c`-difference of the *full contour-shift error* is the `c`-difference of the
vertical integral, hence tends to `0`. -/
lemma contourShiftError_sub_eq {g : ℝ → ℝ} (c1 c2 T : ℝ) :
    (lineIntegralTrunc g c2 T
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
        - (critLineRePartial g T : ℂ))
      - (lineIntegralTrunc g c1 T
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
        - (critLineRePartial g T : ℂ))
      = lineIntegralTrunc g c2 T - lineIntegralTrunc g c1 T := by
  ring

/-- Error term at a fixed abscissa `c` (multiplicity-weighted contour shift). -/
noncomputable def contourShiftMultError (g : ℝ → ℝ) (c T : ℝ) : ℂ :=
  lineIntegralTrunc g c T
    - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
    - (critLineRePartial g T : ℂ)

/-- Error term at a fixed abscissa `c` (distinct-zero contour shift). -/
noncomputable def contourShiftRealError (g : ℝ → ℝ) (c T : ℝ) : ℂ :=
  lineIntegralTrunc g c T
    - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
    - (critLineRePartial g T : ℂ)

/-- **The multiplicity-corrected contour shift at one abscissa implies it at every
abscissa `c > 1`** (and at `c = 2`). -/
theorem contourShiftMult_of_at_two
    (h : ∀ g : ℝ → ℝ, EvenRealTest g →
      Tendsto (fun T : ℝ => contourShiftMultError g 2 T) atTop (𝓝 0)) :
    ContourShiftMult := by
  intro g hg c hc
  have h2 := h g hg
  have hdiff := tendsto_lineIntegralTrunc_sub hg (by norm_num : (1 : ℝ) < 2) hc
  have hlim : Tendsto (fun T : ℝ => contourShiftMultError g 2 T +
      (lineIntegralTrunc g c T - lineIntegralTrunc g 2 T)) atTop (𝓝 0) := by
    simpa using h2.add hdiff
  exact Tendsto.congr (fun T => by simp only [contourShiftMultError]; ring) hlim

theorem contourShiftMult_to_at_two (h : ContourShiftMult) :
    ∀ g : ℝ → ℝ, EvenRealTest g →
      Tendsto (fun T : ℝ => contourShiftMultError g 2 T) atTop (𝓝 0) := by
  intro g hg
  exact h g hg 2 (by norm_num)

/-- `ContourShiftMult` is equivalent to its single-abscissa form at `c = 2`. -/
theorem contourShiftMult_iff_at_two :
    ContourShiftMult ↔
      ∀ g : ℝ → ℝ, EvenRealTest g →
        Tendsto (fun T : ℝ => contourShiftMultError g 2 T) atTop (𝓝 0) :=
  ⟨contourShiftMult_to_at_two, contourShiftMult_of_at_two⟩

/-- `ContourShiftReal` is equivalent to its single-abscissa form at `c = 2`. -/
theorem contourShiftReal_iff_at_two :
    ContourShiftReal ↔
      ∀ g : ℝ → ℝ, EvenRealTest g →
        Tendsto (fun T : ℝ => contourShiftRealError g 2 T) atTop (𝓝 0) := by
  constructor
  · intro h g hg
    exact h g hg 2 (by norm_num)
  · intro h g hg c hc
    have h2 := h g hg
    have hdiff := tendsto_lineIntegralTrunc_sub hg (by norm_num : (1 : ℝ) < 2) hc
    have hlim : Tendsto (fun T : ℝ => contourShiftRealError g 2 T +
        (lineIntegralTrunc g c T - lineIntegralTrunc g 2 T)) atTop (𝓝 0) := by
      simpa using h2.add hdiff
    exact Tendsto.congr (fun T => by simp only [contourShiftRealError]; ring) hlim

/-- General two-abscissa form: the contour shift at `c1 > 1` is equivalent to the one at
`c2 > 1`. -/
theorem contourShiftMult_at_iff {c1 c2 : ℝ} (hc1 : 1 < c1) (hc2 : 1 < c2) :
    (∀ g : ℝ → ℝ, EvenRealTest g →
        Tendsto (fun T : ℝ => contourShiftMultError g c1 T) atTop (𝓝 0)) ↔
      (∀ g : ℝ → ℝ, EvenRealTest g →
        Tendsto (fun T : ℝ => contourShiftMultError g c2 T) atTop (𝓝 0)) := by
  constructor
  · intro h g hg
    have h1 := h g hg
    have hdiff := tendsto_lineIntegralTrunc_sub hg hc1 hc2
    have hlim : Tendsto (fun T : ℝ => contourShiftMultError g c1 T +
        (lineIntegralTrunc g c2 T - lineIntegralTrunc g c1 T)) atTop (𝓝 0) := by
      simpa using h1.add hdiff
    exact Tendsto.congr (fun T => by simp only [contourShiftMultError]; ring) hlim
  · intro h g hg
    have h2 := h g hg
    have hdiff := tendsto_lineIntegralTrunc_sub hg hc2 hc1
    have hlim : Tendsto (fun T : ℝ => contourShiftMultError g c2 T +
        (lineIntegralTrunc g c1 T - lineIntegralTrunc g c2 T)) atTop (𝓝 0) := by
      simpa using h2.add hdiff
    exact Tendsto.congr (fun T => by simp only [contourShiftMultError]; ring) hlim

theorem contourShiftReal_at_iff {c1 c2 : ℝ} (hc1 : 1 < c1) (hc2 : 1 < c2) :
    (∀ g : ℝ → ℝ, EvenRealTest g →
        Tendsto (fun T : ℝ => contourShiftRealError g c1 T) atTop (𝓝 0)) ↔
      (∀ g : ℝ → ℝ, EvenRealTest g →
        Tendsto (fun T : ℝ => contourShiftRealError g c2 T) atTop (𝓝 0)) := by
  constructor
  · intro h g hg
    have h1 := h g hg
    have hdiff := tendsto_lineIntegralTrunc_sub hg hc1 hc2
    have hlim : Tendsto (fun T : ℝ => contourShiftRealError g c1 T +
        (lineIntegralTrunc g c2 T - lineIntegralTrunc g c1 T)) atTop (𝓝 0) := by
      simpa using h1.add hdiff
    exact Tendsto.congr (fun T => by simp only [contourShiftRealError]; ring) hlim
  · intro h g hg
    have h2 := h g hg
    have hdiff := tendsto_lineIntegralTrunc_sub hg hc2 hc1
    have hlim : Tendsto (fun T : ℝ => contourShiftRealError g c2 T +
        (lineIntegralTrunc g c1 T - lineIntegralTrunc g c2 T)) atTop (𝓝 0) := by
      simpa using h2.add hdiff
    exact Tendsto.congr (fun T => by simp only [contourShiftRealError]; ring) hlim

/-- If the vertical-line limits exist at one abscissa `c0 > 1`, they exist at every
abscissa `c > 1` with the same limit. -/
theorem tendsto_lineIntegralTrunc_congr {g : ℝ → ℝ} (hg : EvenRealTest g)
    {c1 c2 : ℝ} (hc1 : 1 < c1) (hc2 : 1 < c2) {L : ℂ}
    (h : Tendsto (fun T : ℝ => lineIntegralTrunc g c1 T) atTop (𝓝 L)) :
    Tendsto (fun T : ℝ => lineIntegralTrunc g c2 T) atTop (𝓝 L) := by
  have hdiff := tendsto_lineIntegralTrunc_sub hg hc1 hc2
  have hlim : Tendsto (fun T : ℝ => lineIntegralTrunc g c1 T +
      (lineIntegralTrunc g c2 T - lineIntegralTrunc g c1 T)) atTop (𝓝 L) := by
    simpa using h.add hdiff
  exact Tendsto.congr (fun T => by ring) hlim


/-! ## The `c`-derivative formula -/

/-- The horizontal integrand `H_T(c) = (1/(2πi))·(F(c+iT) − F(c−iT))`. -/
noncomputable def horizontalIntegrand (g : ℝ → ℝ) (T c : ℝ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ) * I)) *
    (F g ((c : ℂ) + (T : ℂ) * I) - F g ((c : ℂ) + ((-T : ℝ) : ℂ) * I))

lemma continuousAt_horizontalIntegrand {g : ℝ → ℝ} (hg : EvenRealTest g)
    {T c : ℝ} (hc : 1 < c) :
    ContinuousAt (fun c : ℝ => horizontalIntegrand g T c) c := by
  have h1 : ContinuousAt (fun c : ℝ => F g ((c : ℂ) + (T : ℂ) * I)) c := by
    have hlin : ContinuousAt (fun c : ℝ => ((c : ℂ) + (T : ℂ) * I)) c := by fun_prop
    exact ContinuousAt.comp (f := fun c : ℝ => ((c : ℂ) + (T : ℂ) * I))
      (g := F g) (differentiableAt_F hg (by simp [hc])).continuousAt hlin
  have h2 : ContinuousAt (fun c : ℝ => F g ((c : ℂ) + ((-T : ℝ) : ℂ) * I)) c := by
    have hlin : ContinuousAt (fun c : ℝ => ((c : ℂ) + ((-T : ℝ) : ℂ) * I)) c := by fun_prop
    exact ContinuousAt.comp (f := fun c : ℝ => ((c : ℂ) + ((-T : ℝ) : ℂ) * I))
      (g := F g) (differentiableAt_F hg (by simp [hc])).continuousAt hlin
  exact continuousAt_const.mul (h1.sub h2)

/-- **`c`-derivative of the truncated vertical-line integral**: for `c > 1`,
`d/dc lineIntegralTrunc g c T = (1/(2πi))·(F(c+iT) − F(c−iT))`. -/
theorem hasDerivAt_lineIntegralTrunc {g : ℝ → ℝ} (hg : EvenRealTest g)
    {c T : ℝ} (hc : 1 < c) :
    HasDerivAt (fun c : ℝ => lineIntegralTrunc g c T)
      (horizontalIntegrand g T c) c := by
  -- `Φ(u) = ∫ x in c..u, horizontalIntegrand g T x` has derivative `horizontalIntegrand g T c`.
  have hcont : ContinuousAt (fun x : ℝ => horizontalIntegrand g T x) c :=
    continuousAt_horizontalIntegrand hg hc
  have hFTC : HasDerivAt (fun u : ℝ => ∫ x in c..u, horizontalIntegrand g T x)
      (horizontalIntegrand g T c) c := by
    have hint : IntervalIntegrable (fun x : ℝ => horizontalIntegrand g T x) volume c c :=
      IntervalIntegrable.refl
    have hmeas : StronglyMeasurableAtFilter (fun x : ℝ => horizontalIntegrand g T x)
        (𝓝 c) volume :=
      ContinuousAt.stronglyMeasurableAtFilter (s := Set.Ioi (1 : ℝ)) isOpen_Ioi
        (fun x hx => continuousAt_horizontalIntegrand hg hx) c hc
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
  -- near `c`, `lineIntegralTrunc g · T` equals a constant plus the integral
  have heq : (fun u : ℝ => lineIntegralTrunc g u T) =ᶠ[𝓝 c]
      fun u : ℝ => lineIntegralTrunc g c T + ∫ x in c..u, horizontalIntegrand g T x := by
    have hmem : Set.Ioi (1 : ℝ) ∈ 𝓝 c := isOpen_Ioi.mem_nhds hc
    filter_upwards [hmem] with u hu
    have huc : 1 < u := hu
    rcases le_total c u with hle | hle
    · have h := lineIntegralTrunc_sub_eq_integral hg (T := T) hc hle
      have h' : lineIntegralTrunc g u T - lineIntegralTrunc g c T =
          ∫ x in c..u, horizontalIntegrand g T x := by
        simpa [horizontalIntegrand] using h
      rw [← h']
      ring
    · have h := lineIntegralTrunc_sub_eq_integral hg (T := T) huc hle
      have h' : lineIntegralTrunc g c T - lineIntegralTrunc g u T =
          ∫ x in u..c, horizontalIntegrand g T x := by
        simpa [horizontalIntegrand] using h
      have h2 : ∫ x in c..u, horizontalIntegrand g T x =
          -(∫ x in u..c, horizontalIntegrand g T x) := by
        rw [intervalIntegral.integral_symm]
      rw [h2, ← h']
      ring
  exact (hFTC.const_add (lineIntegralTrunc g c T)).congr_of_eventuallyEq heq

/-- **`c`-derivative of the contour-shift error** is the same horizontal integrand. -/
theorem hasDerivAt_contourShiftMultError {g : ℝ → ℝ} (hg : EvenRealTest g)
    {c T : ℝ} (hc : 1 < c) :
    HasDerivAt (fun c : ℝ => contourShiftMultError g c T)
      (horizontalIntegrand g T c) c := by
  have h := hasDerivAt_lineIntegralTrunc hg (T := T) hc
  have hcst : (fun c : ℝ => contourShiftMultError g c T) =
      fun c : ℝ => (fun c' : ℝ => lineIntegralTrunc g c' T) c +
        (-(Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
          - (critLineRePartial g T : ℂ)) := by
    funext c; simp [contourShiftMultError]; ring
  rw [hcst]
  exact h.add_const _

/-- **`c`-derivative of the distinct-zero contour-shift error**. -/
theorem hasDerivAt_contourShiftRealError {g : ℝ → ℝ} (hg : EvenRealTest g)
    {c T : ℝ} (hc : 1 < c) :
    HasDerivAt (fun c : ℝ => contourShiftRealError g c T)
      (horizontalIntegrand g T c) c := by
  have h := hasDerivAt_lineIntegralTrunc hg (T := T) hc
  have hcst : (fun c : ℝ => contourShiftRealError g c T) =
      fun c : ℝ => (fun c' : ℝ => lineIntegralTrunc g c' T) c +
        (-(Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
          - (critLineRePartial g T : ℂ)) := by
    funext c; simp [contourShiftRealError]; ring
  rw [hcst]
  exact h.add_const _



/-! ## Equivalence with convergence of the weighted zero sums -/

/-- The complex form of the critical-line limit: `critLineRePartial g T → archIntegral g / 2`. -/
lemma tendsto_critLineRePartial_complex {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Tendsto (fun T : ℝ => (critLineRePartial g T : ℂ)) atTop
      (𝓝 (((archIntegral g / 2 : ℝ) : ℂ))) := by
  have hC : Tendsto (fun T : ℝ => 2 * critLineRePartial g T) atTop (𝓝 (archIntegral g)) :=
    tendsto_two_mul_critLineRePartial hg
  have hOf : Tendsto (fun T : ℝ => ((2 * critLineRePartial g T : ℝ) : ℂ)) atTop
      (𝓝 ((archIntegral g : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto (archIntegral g)).comp hC
  have h2 := hOf.div_const 2
  have hlim_eq : ((archIntegral g : ℝ) : ℂ) / 2 = ((archIntegral g / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hlim_eq] at h2
  refine Tendsto.congr (fun T => ?_) h2
  push_cast; ring

/-- Limiting constant of the weighted zero sums: `Φ(1) + arch/2 − primeSum/2`. -/
noncomputable def zeroSumLimit (g : ℝ → ℝ) : ℂ :=
  Phi g 1 + ((archIntegral g / 2 : ℝ) : ℂ) - ((primeSumGen g / 2 : ℝ) : ℂ)

/-- At any fixed abscissa `c > 1`, the multiplicity-corrected contour shift is equivalent
to convergence of the multiplicity-weighted zero sum to `zeroSumLimit g`. -/
theorem contourShiftMult_iff_zeroSum :
    ContourShiftMult ↔ ∀ g : ℝ → ℝ, EvenRealTest g →
      Tendsto (fun T : ℝ => ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
        atTop (𝓝 (zeroSumLimit g)) := by
  constructor
  · intro h g hg
    have hQ := h g hg 2 (by norm_num)
    have hL := WeilMP.mellinPerron g hg 2 (by norm_num)
    have hCritC := tendsto_critLineRePartial_complex hg
    have hfun : (fun T : ℝ => ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) =
        fun T : ℝ => contourShiftMultError g 2 T + Phi g 1 + (critLineRePartial g T : ℂ) -
          lineIntegralTrunc g 2 T := by
      funext T
      simp only [contourShiftMultError]
      ring
    rw [hfun]
    have h1 : Tendsto (fun T : ℝ => contourShiftMultError g 2 T + Phi g 1 +
        (critLineRePartial g T : ℂ)) atTop
        (𝓝 (0 + Phi g 1 + ((archIntegral g / 2 : ℝ) : ℂ))) :=
      (hQ.add_const (Phi g 1)).add hCritC
    have h2 := h1.sub hL
    have hlim_eq : (0 + Phi g 1 + ((archIntegral g / 2 : ℝ) : ℂ)) -
        ((primeSumGen g / 2 : ℝ) : ℂ) = zeroSumLimit g := by
      simp only [zeroSumLimit]; ring
    rw [hlim_eq] at h2
    simpa [sub_eq_add_neg, add_assoc] using h2
  · intro h g hg c hc
    change Tendsto (fun T : ℝ => contourShiftMultError g c T) atTop (𝓝 0)
    have hsum := h g hg
    have hL := WeilMP.mellinPerron g hg c hc
    have hCritC := tendsto_critLineRePartial_complex hg
    have hfun : (fun T : ℝ => contourShiftMultError g c T) =
        fun T : ℝ => lineIntegralTrunc g c T - Phi g 1 +
          (∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
          (critLineRePartial g T : ℂ) := by
      funext T
      simp only [contourShiftMultError]
      ring
    rw [hfun]
    have h1 : Tendsto (fun T : ℝ => lineIntegralTrunc g c T - Phi g 1 +
        (∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)) atTop
        (𝓝 (((primeSumGen g / 2 : ℝ) : ℂ) - Phi g 1 + zeroSumLimit g)) :=
      (hL.sub_const (Phi g 1)).add hsum
    have h2 := h1.sub hCritC
    have hzero : ((primeSumGen g / 2 : ℝ) : ℂ) - Phi g 1 + zeroSumLimit g -
        ((archIntegral g / 2 : ℝ) : ℂ) = 0 := by
      simp only [zeroSumLimit]; ring
    rw [hzero] at h2
    exact h2

/-- At any fixed abscissa `c > 1`, the distinct-zero contour shift is equivalent to
convergence of the weighted zero sum to `zeroSumLimit g`. -/
theorem contourShiftReal_iff_zeroSum :
    ContourShiftReal ↔ ∀ g : ℝ → ℝ, EvenRealTest g →
      Tendsto (fun T : ℝ => ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
        atTop (𝓝 (zeroSumLimit g)) := by
  constructor
  · intro h g hg
    have hQ := h g hg 2 (by norm_num)
    have hL := WeilMP.mellinPerron g hg 2 (by norm_num)
    have hCritC := tendsto_critLineRePartial_complex hg
    have hfun : (fun T : ℝ => ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ) =
        fun T : ℝ => contourShiftRealError g 2 T + Phi g 1 + (critLineRePartial g T : ℂ) -
          lineIntegralTrunc g 2 T := by
      funext T
      simp only [contourShiftRealError]
      ring
    rw [hfun]
    have h1 : Tendsto (fun T : ℝ => contourShiftRealError g 2 T + Phi g 1 +
        (critLineRePartial g T : ℂ)) atTop
        (𝓝 (0 + Phi g 1 + ((archIntegral g / 2 : ℝ) : ℂ))) :=
      (hQ.add_const (Phi g 1)).add hCritC
    have h2 := h1.sub hL
    have hlim_eq : (0 + Phi g 1 + ((archIntegral g / 2 : ℝ) : ℂ)) -
        ((primeSumGen g / 2 : ℝ) : ℂ) = zeroSumLimit g := by
      simp only [zeroSumLimit]; ring
    rw [hlim_eq] at h2
    simpa [sub_eq_add_neg, add_assoc] using h2
  · intro h g hg c hc
    change Tendsto (fun T : ℝ => contourShiftRealError g c T) atTop (𝓝 0)
    have hsum := h g hg
    have hL := WeilMP.mellinPerron g hg c hc
    have hCritC := tendsto_critLineRePartial_complex hg
    have hfun : (fun T : ℝ => contourShiftRealError g c T) =
        fun T : ℝ => lineIntegralTrunc g c T - Phi g 1 +
          (∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ) -
          (critLineRePartial g T : ℂ) := by
      funext T
      simp only [contourShiftRealError]
      ring
    rw [hfun]
    have h1 : Tendsto (fun T : ℝ => lineIntegralTrunc g c T - Phi g 1 +
        (∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)) atTop
        (𝓝 (((primeSumGen g / 2 : ℝ) : ℂ) - Phi g 1 + zeroSumLimit g)) :=
      (hL.sub_const (Phi g 1)).add hsum
    have h2 := h1.sub hCritC
    have hzero : ((primeSumGen g / 2 : ℝ) : ℂ) - Phi g 1 + zeroSumLimit g -
        ((archIntegral g / 2 : ℝ) : ℂ) = 0 := by
      simp only [zeroSumLimit]; ring
    rw [hzero] at h2
    exact h2



/-- Quantitative `c`-independence of the multiplicity-corrected contour-shift error:
for `1 < c1 ≤ c2` it is `O(1/(1+T²))`. -/
lemma norm_contourShiftMultError_sub_le {g : ℝ → ℝ} (hg : EvenRealTest g)
    {c1 c2 T : ℝ} (hc1 : 1 < c1) (hc12 : c1 ≤ c2) :
    ∃ K : ℝ, 0 ≤ K ∧
      ‖contourShiftMultError g c2 T - contourShiftMultError g c1 T‖ ≤ K / (1 + T ^ 2) := by
  obtain ⟨B, hBnn, hB⟩ := exists_norm_logDeriv_riemannZeta_le hc1
  obtain ⟨Cg, hCgnn, hCg⟩ := exists_Phi_decay_strip hg (a := c1) (b := c2) (by linarith)
  refine ⟨B * Cg * (c2 - c1) / Real.pi, by positivity, ?_⟩
  have h := norm_lineIntegralTrunc_sub_le_const hg (T := T) hBnn hCgnn hc1 hc12 hB hCg
  have heq : contourShiftMultError g c2 T - contourShiftMultError g c1 T =
      lineIntegralTrunc g c2 T - lineIntegralTrunc g c1 T := by
    simp only [contourShiftMultError]
    ring
  rwa [heq]

/-- Quantitative `c`-independence of the distinct-zero contour-shift error. -/
lemma norm_contourShiftRealError_sub_le {g : ℝ → ℝ} (hg : EvenRealTest g)
    {c1 c2 T : ℝ} (hc1 : 1 < c1) (hc12 : c1 ≤ c2) :
    ∃ K : ℝ, 0 ≤ K ∧
      ‖contourShiftRealError g c2 T - contourShiftRealError g c1 T‖ ≤ K / (1 + T ^ 2) := by
  obtain ⟨B, hBnn, hB⟩ := exists_norm_logDeriv_riemannZeta_le hc1
  obtain ⟨Cg, hCgnn, hCg⟩ := exists_Phi_decay_strip hg (a := c1) (b := c2) (by linarith)
  refine ⟨B * Cg * (c2 - c1) / Real.pi, by positivity, ?_⟩
  have h := norm_lineIntegralTrunc_sub_le_const hg (T := T) hBnn hCgnn hc1 hc12 hB hCg
  have heq : contourShiftRealError g c2 T - contourShiftRealError g c1 T =
      lineIntegralTrunc g c2 T - lineIntegralTrunc g c1 T := by
    simp only [contourShiftRealError]
    ring
  rwa [heq]



/-- Norm bound for the horizontal integrand (the `c`-derivative of the vertical-line
integral) on a strip `c1 ≤ Re s ≤ c2` with `1 < c1`: it is `O(1/(1+T²))`. -/
lemma norm_horizontalIntegrand_le {g : ℝ → ℝ} (hg : EvenRealTest g)
    {B Cg c1 c2 T c : ℝ} (hBnn : 0 ≤ B) (hCgnn : 0 ≤ Cg)
    (hc1 : 1 < c1) (hc12 : c1 ≤ c2)
    (hB : ∀ s : ℂ, c1 ≤ s.re → ‖logDeriv riemannZeta s‖ ≤ B)
    (hCg : ∀ s : ℂ, c1 ≤ s.re → s.re ≤ c2 → ‖Phi g s‖ ≤ Cg / (1 + s.im ^ 2))
    (hc1le : c1 ≤ c) (hcle : c ≤ c2) :
    ‖horizontalIntegrand g T c‖ ≤ (B * Cg / Real.pi) / (1 + T ^ 2) := by
  have hre1 : c1 ≤ (((c : ℂ) + (T : ℂ) * I)).re := by simp [hc1le]
  have hre2 : (((c : ℂ) + (T : ℂ) * I)).re ≤ c2 := by simp [hcle]
  have hre1' : c1 ≤ (((c : ℂ) + ((-T : ℝ) : ℂ) * I)).re := by simp [hc1le]
  have hre2' : (((c : ℂ) + ((-T : ℝ) : ℂ) * I)).re ≤ c2 := by simp [hcle]
  have him1 : (((c : ℂ) + (T : ℂ) * I)).im = T := by simp
  have him1' : (((c : ℂ) + ((-T : ℝ) : ℂ) * I)).im = -T := by simp
  have hF1 : ‖F g ((c : ℂ) + (T : ℂ) * I)‖ ≤ B * Cg / (1 + T ^ 2) := by
    rw [F, norm_mul, norm_neg]
    calc ‖logDeriv riemannZeta ((c : ℂ) + (T : ℂ) * I)‖ *
          ‖Phi g ((c : ℂ) + (T : ℂ) * I)‖
        ≤ B * (Cg / (1 + T ^ 2)) := by
          apply mul_le_mul (hB _ hre1) ?_ (norm_nonneg _) hBnn
          simpa [him1] using hCg _ hre1 hre2
      _ = B * Cg / (1 + T ^ 2) := by ring
  have hF2 : ‖F g ((c : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ B * Cg / (1 + T ^ 2) := by
    rw [F, norm_mul, norm_neg]
    calc ‖logDeriv riemannZeta ((c : ℂ) + ((-T : ℝ) : ℂ) * I)‖ *
          ‖Phi g ((c : ℂ) + ((-T : ℝ) : ℂ) * I)‖
        ≤ B * (Cg / (1 + T ^ 2)) := by
          apply mul_le_mul (hB _ hre1') ?_ (norm_nonneg _) hBnn
          have hsq : (-T) ^ 2 = T ^ 2 := by ring
          simpa [him1', hsq] using hCg _ hre1' hre2'
      _ = B * Cg / (1 + T ^ 2) := by ring
  have hcoef : ‖(1 : ℂ) / (2 * (Real.pi : ℂ) * I)‖ = 1 / (2 * Real.pi) :=
    norm_coef_one_div_two_pi_I
  rw [horizontalIntegrand, norm_mul, hcoef]
  calc (1 / (2 * Real.pi)) * ‖F g ((c : ℂ) + (T : ℂ) * I) -
          F g ((c : ℂ) + ((-T : ℝ) : ℂ) * I)‖
      ≤ (1 / (2 * Real.pi)) * (B * Cg / (1 + T ^ 2) + B * Cg / (1 + T ^ 2)) := by
        apply mul_le_mul_of_nonneg_left (norm_sub_le _ _ |>.trans (add_le_add hF1 hF2))
          (by positivity)
    _ = (B * Cg / Real.pi) / (1 + T ^ 2) := by
        field_simp
        ring



/-- Literal explicit formula from the single-line (`c = 2`) multiplicity-corrected contour
shift and simplicity of the zeros. -/
theorem explicitFormula31_of_at_two_mult_simple
    (hN : WeilZeroConv.ZeroCountingBound) (hS : SimpleNontrivialZeros)
    (hAT : ∀ g : ℝ → ℝ, EvenRealTest g →
      Tendsto (fun T : ℝ => contourShiftMultError g 2 T) atTop (𝓝 0)) :
    ExplicitFormula31 :=
  explicitFormula31_of_zeroCounting_contourMult_simple hN hS
    (contourShiftMult_of_at_two hAT)

/-- Literal explicit formula from the single-line (`c = 2`) distinct-zero contour shift. -/
theorem explicitFormula31_of_at_two_real
    (hN : WeilZeroConv.ZeroCountingBound)
    (hAT : ∀ g : ℝ → ℝ, EvenRealTest g →
      Tendsto (fun T : ℝ => contourShiftRealError g 2 T) atTop (𝓝 0)) :
    ExplicitFormula31 :=
  explicitFormula31_of_zeroCounting_contourReal hN (contourShiftReal_iff_at_two.mpr hAT)



/-! ## Named single-line forms and master equivalences -/

/-- The multiplicity-corrected contour shift restricted to the single line `c = 2`. -/
def ContourShiftMultAtTwo : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g →
    Tendsto (fun T : ℝ => contourShiftMultError g 2 T) atTop (𝓝 0)

/-- The distinct-zero contour shift restricted to the single line `c = 2`. -/
def ContourShiftRealAtTwo : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g →
    Tendsto (fun T : ℝ => contourShiftRealError g 2 T) atTop (𝓝 0)

/-- Convergence of the multiplicity-weighted zero sums to `zeroSumLimit`. -/
def ZeroSumConverges : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g →
    Tendsto (fun T : ℝ => ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
      atTop (𝓝 (zeroSumLimit g))

/-- Convergence of the distinct-zero weighted zero sums to `zeroSumLimit`. -/
def ZeroSumRealConverges : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g →
    Tendsto (fun T : ℝ => ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
      atTop (𝓝 (zeroSumLimit g))

theorem master_equivalences :
    (ContourShiftMult ↔ ContourShiftMultAtTwo) ∧
    (ContourShiftMult ↔ ZeroSumConverges) ∧
    (ContourShiftReal ↔ ContourShiftRealAtTwo) ∧
    (ContourShiftReal ↔ ZeroSumRealConverges) :=
  ⟨contourShiftMult_iff_at_two, contourShiftMult_iff_zeroSum,
    contourShiftReal_iff_at_two, contourShiftReal_iff_zeroSum⟩


end WeilCritLineDV
