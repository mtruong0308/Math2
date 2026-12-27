import Assembly
import CorrectedReductionMult
import TargetAMultiplicity

open MeasureTheory Complex Real Filter
open scoped Topology BigOperators ContDiff
open Classical

namespace WeilCSM
open WeilEF WeilContour WeilCritLineRe

/-- Bound on the difference of real-part critical-line truncations for `T'` in a
`1/T²`-neighbourhood of `T`. -/
lemma abs_critLineRePartial_sub_le {g : ℝ → ℝ} (hg : EvenRealTest g) {T T' : ℝ}
    (hT : 3 ≤ T) (hT' : |T' - T| ≤ 1 / T ^ 2) :
    |critLineRePartial g T - critLineRePartial g T'| ≤
      (1 / (2 * Real.pi)) *
        ((∫ t in (T-1)..(T+1), ‖(Flit g ((1 / 2 : ℂ) + Complex.I * (t : ℂ))).re‖) +
         (∫ t in (-(T+1))..(-(T-1)), ‖(Flit g ((1 / 2 : ℂ) + Complex.I * (t : ℂ))).re‖)) := by
  set f : ℝ → ℝ := fun t => (Flit g ((1 / 2 : ℂ) + Complex.I * (t : ℂ))).re with hfdef
  have hf : Integrable f volume := integrable_re_Flit_crit hg
  have hfn : Integrable (fun t : ℝ => ‖f t‖) volume := hf.norm
  have hInt : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => hf.intervalIntegrable
  have hTpos : 0 < T := by linarith
  have hT2 : (1 : ℝ) ≤ T ^ 2 := by nlinarith
  have hT'abs := abs_le.mp hT'
  have hT'lo : T - 1 ≤ T' := by
    have h1 : 1 / T ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hT2
    linarith
  have hT'hi : T' ≤ T + 1 := by
    have h1 : 1 / T ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hT2
    linarith
  have hcrit : ∀ S : ℝ, critLineRePartial g S =
      (1 / (2 * Real.pi)) * ∫ t in (-S)..S, f t := fun S => rfl
  rw [hcrit T, hcrit T']
  rw [← mul_sub, abs_mul]
  have hπpos : 0 < 1 / (2 * Real.pi) := by positivity
  rw [abs_of_pos hπpos]
  apply mul_le_mul_of_nonneg_left _ (le_of_lt hπpos)
  have hmono : ∀ a b cc d : ℝ, cc ≤ a → a ≤ b → b ≤ d →
      ∫ x in a..b, ‖f x‖ ≤ ∫ x in cc..d, ‖f x‖ := by
    intro a b cc d hca hab hbd
    exact intervalIntegral.integral_mono_interval hca hab hbd
      (Filter.Eventually.of_forall (fun x => norm_nonneg (f x))) hfn.intervalIntegrable
  have hbound_le : ∀ a b : ℝ, a ≤ b → ‖∫ x in a..b, f x‖ ≤ ∫ x in a..b, ‖f x‖ :=
    fun a b hab => intervalIntegral.norm_integral_le_integral_norm hab
  rcases le_total T T' with hle | hle
  · have hb1 : ‖∫ x in (-T')..(-T), f x‖ ≤ ∫ x in (-(T+1))..(-(T-1)), ‖f x‖ := by
      refine le_trans (hbound_le _ _ (by linarith)) ?_
      exact hmono (-T') (-T) (-(T+1)) (-(T-1)) (by linarith) (by linarith) (by linarith)
    have hb2 : ‖∫ x in T..T', f x‖ ≤ ∫ x in (T-1)..(T+1), ‖f x‖ := by
      refine le_trans (hbound_le _ _ (by linarith)) ?_
      exact hmono T T' (T-1) (T+1) (by linarith) (by linarith) (by linarith)
    have hsplit : ∫ t in (-T')..T', f t =
        (∫ t in (-T')..(-T), f t) + (∫ t in (-T)..T, f t) + (∫ t in T..T', f t) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hInt (-T') (-T)) (hInt (-T) T)
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hInt (-T') T) (hInt T T')
      rw [← h2, ← h1]
    have hEq : (∫ t in (-T)..T, f t) - ∫ t in (-T')..T', f t =
        -((∫ t in (-T')..(-T), f t) + (∫ t in T..T', f t)) := by
      rw [hsplit]; ring
    rw [hEq, abs_neg]
    calc |(∫ t in (-T')..(-T), f t) + (∫ t in T..T', f t)|
        ≤ |∫ t in (-T')..(-T), f t| + |∫ t in T..T', f t| := abs_add_le _ _
      _ = ‖∫ t in (-T')..(-T), f t‖ + ‖∫ t in T..T', f t‖ := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (∫ t in (-(T+1))..(-(T-1)), ‖f t‖) + (∫ t in (T-1)..(T+1), ‖f t‖) :=
          add_le_add hb1 hb2
      _ = (∫ t in (T-1)..(T+1), ‖f t‖) + (∫ t in (-(T+1))..(-(T-1)), ‖f t‖) := by ring
  · have hb3 : ‖∫ x in (-T)..(-T'), f x‖ ≤ ∫ x in (-(T+1))..(-(T-1)), ‖f x‖ := by
      refine le_trans (hbound_le _ _ (by linarith)) ?_
      exact hmono (-T) (-T') (-(T+1)) (-(T-1)) (by linarith) (by linarith) (by linarith)
    have hb4 : ‖∫ x in T'..T, f x‖ ≤ ∫ x in (T-1)..(T+1), ‖f x‖ := by
      refine le_trans (hbound_le _ _ (by linarith)) ?_
      exact hmono T' T (T-1) (T+1) (by linarith) (by linarith) (by linarith)
    have hsplit : ∫ t in (-T)..T, f t =
        (∫ t in (-T)..(-T'), f t) + (∫ t in (-T')..T', f t) + (∫ t in T'..T, f t) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hInt (-T) (-T')) (hInt (-T') T')
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hInt (-T) T') (hInt T' T)
      rw [← h2, ← h1]
    have hEq : (∫ t in (-T)..T, f t) - ∫ t in (-T')..T', f t =
        (∫ t in (-T)..(-T'), f t) + (∫ t in T'..T, f t) := by
      rw [hsplit]; ring
    rw [hEq]
    calc |(∫ t in (-T)..(-T'), f t) + (∫ t in T'..T, f t)|
        ≤ |∫ t in (-T)..(-T'), f t| + |∫ t in T'..T, f t| := abs_add_le _ _
      _ = ‖∫ t in (-T)..(-T'), f t‖ + ‖∫ t in T'..T, f t‖ := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (∫ t in (-(T+1))..(-(T-1)), ‖f t‖) + (∫ t in (T-1)..(T+1), ‖f t‖) :=
          add_le_add hb3 hb4
      _ = (∫ t in (T-1)..(T+1), ‖f t‖) + (∫ t in (-(T+1))..(-(T-1)), ‖f t‖) := by ring

/-- Bound on the difference of the vertical truncations at `c > 1`. -/
lemma lineIntegralTrunc_diff_bound {g : ℝ → ℝ} (hg : EvenRealTest g) {c C A Cg : ℝ}
    (hc : 1 < c) (hC : 0 ≤ C) (hA : A < 2) (hCg : 0 ≤ Cg)
    (hbound : ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ c →
      ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ C * T ^ A ∧
      ‖logDeriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤ C * T ^ A)
    (hPhi : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ c → ‖Phi g s‖ ≤ Cg / (1 + s.im ^ 2))
    {T T' : ℝ} (hT : 3 ≤ T) (hT' : |T' - T| ≤ 1 / T ^ 2) :
    ‖lineIntegralTrunc g c T - lineIntegralTrunc g c T'‖ ≤
      (1 / (2 * Real.pi)) *
        (4 * (C * (T + 1) ^ (max A 0) * Cg / (1 + (T - 1) ^ 2))) := by
  set h : ℝ → ℂ := fun t => Flit g ((c : ℂ) + Complex.I * (t : ℂ)) with hhdef
  have hline : ∀ s : ℝ, lineIntegralTrunc g c s =
      (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-s)..s, h t := by
    intro s
    rw [lineIntegralTrunc]
    rfl
  rw [hline T, hline T', ← mul_sub, norm_mul]
  have hcoef : ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hcoef]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  -- apply the general annulus bound
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hT2 : (1 : ℝ) ≤ T ^ 2 := by nlinarith
  have hT'1 : |T' - T| ≤ 1 := by
    have h1 : 1 / T ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hT2
    linarith
  have hM0 : 0 ≤ C * (T + 1) ^ (max A 0) * Cg / (1 + (T - 1) ^ 2) := by positivity
  have hcont : Continuous h := by
    refine continuous_iff_continuousAt.mpr (fun t => ?_)
    have hz1 : (c : ℂ) + Complex.I * (t : ℂ) ≠ 1 := by
      intro hEq
      have hre := congrArg Complex.re hEq
      simp at hre
      linarith
    have hζ : riemannZeta ((c : ℂ) + Complex.I * (t : ℂ)) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by simp; linarith) (s := (c : ℂ) + Complex.I * (t : ℂ))
    have hca : ContinuousAt (fun t : ℝ => (c : ℂ) + Complex.I * (t : ℂ)) t := by fun_prop
    have := ContinuousAt.comp (g := Flit g) (f := fun t : ℝ => (c : ℂ) + Complex.I * (t : ℂ))
      (continuousAt_Flit hg hz1 hζ) hca
    simpa [h, Function.comp_def] using this
  have hann : ∀ t : ℝ, T - 1 ≤ |t| → |t| ≤ T + 1 →
      ‖h t‖ ≤ C * (T + 1) ^ (max A 0) * Cg / (1 + (T - 1) ^ 2) := by
    intro t ht1 ht2
    have htge2 : 2 ≤ |t| := by linarith
    have hlogd : ‖logDeriv riemannZeta ((c : ℂ) + Complex.I * (t : ℂ))‖ ≤
        C * (T + 1) ^ (max A 0) := by
      have hτ : |t| ^ A ≤ (T + 1) ^ (max A 0) := by
        rcases le_total 0 A with hA0 | hA0
        · rw [max_eq_left hA0]
          exact Real.rpow_le_rpow (abs_nonneg t) ht2 hA0
        · rw [max_eq_right hA0, Real.rpow_zero]
          exact Real.rpow_le_one_of_one_le_of_nonpos (x := |t|) (z := A) (by linarith [htge2]) hA0
      have hbd := hbound |t| htge2 c (by linarith) (le_refl c)
      by_cases ht : 0 ≤ t
      · have htabs : |t| = t := abs_of_nonneg ht
        have hEqarg : ((c : ℂ) + Complex.I * (t : ℂ)) =
            ((c : ℂ) + ((|t| : ℝ) : ℂ) * Complex.I) := by
          rw [htabs]; ring
        rw [hEqarg]
        exact le_trans hbd.1 (mul_le_mul_of_nonneg_left hτ hC)
      · push_neg at ht
        have htabs : |t| = -t := abs_of_neg ht
        have hEqarg : ((c : ℂ) + Complex.I * (t : ℂ)) =
            ((c : ℂ) + ((-|t| : ℝ) : ℂ) * Complex.I) := by
          rw [htabs]; push_cast; ring
        rw [hEqarg]
        exact le_trans hbd.2 (mul_le_mul_of_nonneg_left hτ hC)
    have hΦb := hPhi ((c : ℂ) + Complex.I * (t : ℂ))
      (by rw [show ((c : ℂ) + Complex.I * (t : ℂ)).re = c by simp]; linarith)
      (by rw [show ((c : ℂ) + Complex.I * (t : ℂ)).re = c by simp])
    have hPhi_le : ‖Phi g ((c : ℂ) + Complex.I * (t : ℂ))‖ ≤
        Cg / (1 + (T - 1) ^ 2) := by
      refine le_trans hΦb ?_
      apply div_le_div_of_nonneg_left hCg (by positivity) ?_
      have hsq : (T - 1) ^ 2 ≤ t ^ 2 := by
        have := sq_abs t
        nlinarith [abs_nonneg t]
      have him : ((c : ℂ) + Complex.I * (t : ℂ)).im = t := by simp
      rw [him]
      nlinarith
    calc ‖h t‖ = ‖logDeriv riemannZeta ((c : ℂ) + Complex.I * (t : ℂ))‖ *
          ‖Phi g ((c : ℂ) + Complex.I * (t : ℂ))‖ := by
          simp only [h, Flit, norm_mul, norm_neg]
      _ ≤ (C * (T + 1) ^ (max A 0)) * (Cg / (1 + (T - 1) ^ 2)) :=
          mul_le_mul hlogd hPhi_le (norm_nonneg _) (by positivity)
      _ = C * (T + 1) ^ (max A 0) * Cg / (1 + (T - 1) ^ 2) := by ring
  exact norm_symIntervalIntegral_diff_le hcont hT1 hM0 hT'1 hann

lemma tendsto_rpow_mul_inv_one_add_sq_sub {A : ℝ} (hA : A < 2) :
    Tendsto (fun T : ℝ => (T + 1) ^ (max A 0) / (1 + (T - 1) ^ 2)) atTop (𝓝 0) := by
  have hA' : max A 0 < 2 := max_lt hA (by norm_num)
  have hA'0 : 0 ≤ max A 0 := le_max_right A 0
  have hposlim : Tendsto (fun T : ℝ => 8 * T ^ (max A 0 - 2)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (y := 2 - max A 0) (by linarith)).const_mul 8
    have hEq : (fun T : ℝ => 8 * T ^ (-(2 - max A 0))) =
        fun T : ℝ => 8 * T ^ (max A 0 - 2) := by
      funext T; congr 1; ring
    rw [hEq] at this
    simpa using this
  refine squeeze_zero_norm' (a := fun T : ℝ => 8 * T ^ (max A 0 - 2)) ?_ hposlim
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
  have hTpos : 0 < T := by linarith
  have hnn : 0 ≤ (T + 1) ^ (max A 0) / (1 + (T - 1) ^ 2) :=
    div_nonneg (Real.rpow_nonneg (by linarith) _) (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hnum : (T + 1) ^ (max A 0) ≤ 4 * T ^ (max A 0) := by
    have h1 : T + 1 ≤ 2 * T := by linarith
    have h2 : (T + 1) ^ (max A 0) ≤ (2 * T) ^ (max A 0) :=
      Real.rpow_le_rpow (by linarith) h1 hA'0
    have h3 : (2 * T) ^ (max A 0) = (2 : ℝ) ^ (max A 0) * T ^ (max A 0) :=
      Real.mul_rpow (by norm_num) (by linarith)
    have h4 : (2 : ℝ) ^ (max A 0) ≤ 4 := by
      calc (2 : ℝ) ^ (max A 0) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hA')
        _ = 4 := by rw [Real.rpow_two]; norm_num
    rw [h3] at h2
    calc (T + 1) ^ (max A 0) ≤ (2 : ℝ) ^ (max A 0) * T ^ (max A 0) := h2
      _ ≤ 4 * T ^ (max A 0) :=
          mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg (by linarith) _)
  have hden : T ^ 2 / 2 ≤ 1 + (T - 1) ^ 2 := by nlinarith
  calc (T + 1) ^ (max A 0) / (1 + (T - 1) ^ 2)
      ≤ (4 * T ^ (max A 0)) / (1 + (T - 1) ^ 2) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (4 * T ^ (max A 0)) / (T ^ 2 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = 8 * (T ^ (max A 0) / T ^ 2) := by ring
    _ = 8 * T ^ (max A 0 - 2) := by
        congr 1
        rw [← Real.rpow_two (x := T), ← Real.rpow_sub hTpos]

lemma tendsto_log_mul_inv_one_add_sq_sub :
    Tendsto (fun T : ℝ => (T + 2) * Real.log (T + 2) / (1 + (T - 1) ^ 2)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun T : ℝ => 8 * Real.sqrt 2 * T ^ (-(1/2 : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (y := (1/2 : ℝ)) (by norm_num)).const_mul (8 * Real.sqrt 2)
    simpa using this
  refine squeeze_zero_norm' (a := fun T : ℝ => 8 * Real.sqrt 2 * T ^ (-(1/2 : ℝ))) ?_ hlim
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
  have hTpos : 0 < T := by linarith
  have hnn : 0 ≤ (T + 2) * Real.log (T + 2) / (1 + (T - 1) ^ 2) := by
    apply div_nonneg
    · apply mul_nonneg (by linarith)
      exact Real.log_nonneg (by linarith)
    · positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hlog : Real.log (T + 2) ≤ 2 * (T + 2) ^ (1/2 : ℝ) := by
    have h := Real.log_le_rpow_div (x := T + 2) (ε := (1/2 : ℝ)) (by linarith) (by norm_num)
    have h2 : (T + 2) ^ (1/2 : ℝ) / (1/2 : ℝ) = 2 * (T + 2) ^ (1/2 : ℝ) := by ring
    linarith
  have hden : T ^ 2 / 2 ≤ 1 + (T - 1) ^ 2 := by nlinarith
  have hnum : (T + 2) * Real.log (T + 2) ≤ 4 * Real.sqrt 2 * T ^ (3/2 : ℝ) := by
    have hmul : (T + 2) * Real.log (T + 2) ≤ 2 * (T + 2) ^ (3/2 : ℝ) := by
      calc (T + 2) * Real.log (T + 2) ≤ (T + 2) * (2 * (T + 2) ^ (1/2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog (by linarith)
        _ = 2 * ((T + 2) ^ (1 : ℝ) * (T + 2) ^ (1/2 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 2 * (T + 2) ^ (3/2 : ℝ) := by
            rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num,
              Real.rpow_add (x := T + 2) (y := 1) (z := 1/2) (by linarith)]
    have hmono : (T + 2) ^ (3/2 : ℝ) ≤ (2 * T) ^ (3/2 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have hsplit : (2 * T) ^ (3/2 : ℝ) = (2 : ℝ) ^ (3/2 : ℝ) * T ^ (3/2 : ℝ) :=
      Real.mul_rpow (by norm_num) (by linarith)
    have h23 : (2 : ℝ) ^ (3/2 : ℝ) = 2 * Real.sqrt 2 := by
      rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num,
        Real.rpow_add (x := (2 : ℝ)) (y := 1) (z := 1/2) (by norm_num),
        Real.rpow_one, Real.sqrt_eq_rpow]
    calc (T + 2) * Real.log (T + 2) ≤ 2 * (T + 2) ^ (3/2 : ℝ) := hmul
      _ ≤ 2 * (2 * T) ^ (3/2 : ℝ) := by linarith
      _ = 2 * ((2 : ℝ) ^ (3/2 : ℝ) * T ^ (3/2 : ℝ)) := by rw [hsplit]
      _ = 4 * Real.sqrt 2 * T ^ (3/2 : ℝ) := by rw [h23]; ring
  calc (T + 2) * Real.log (T + 2) / (1 + (T - 1) ^ 2)
      ≤ (4 * Real.sqrt 2 * T ^ (3/2 : ℝ)) / (1 + (T - 1) ^ 2) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (4 * Real.sqrt 2 * T ^ (3/2 : ℝ)) / (T ^ 2 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = 8 * Real.sqrt 2 * T ^ (-(1/2 : ℝ)) := by
        have hT2 : (T : ℝ) ^ 2 = T ^ (2 : ℝ) := (Real.rpow_two T).symm
        rw [hT2]
        have hEq : 4 * Real.sqrt 2 * T ^ (3/2 : ℝ) / (T ^ (2:ℝ) / 2) =
            8 * Real.sqrt 2 * (T ^ (3/2 : ℝ) / T ^ (2:ℝ)) := by ring
        rw [hEq, ← Real.rpow_sub hTpos]
        have h3 : (3/2 : ℝ) - 2 = -(1/2 : ℝ) := by norm_num
        rw [h3]

/-- **Main theorem**: polynomial growth of `ζ'/ζ` on the strip `1/2 ≤ Re s ≤ c` implies the
multiplicity-corrected contour shift `ContourShiftMult`. -/
theorem contourShiftMult_of_horizontalGrowthBound
    (hG : ∀ c : ℝ, 1 < c → HorizontalGrowthBound (1 / 2) c) :
    ContourShiftMult := by
  intro g hg c hc
  let D : ℝ → ℂ := fun T => lineIntegralTrunc g c T
      - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
      - (critLineRePartial g T : ℂ)
  change Tendsto D atTop (𝓝 0)
  obtain ⟨C, hC, A, hA, hbound⟩ := hG c hc
  obtain ⟨Cg, hCg, hPhi⟩ := exists_Phi_decay_strip_half hg c
  have hNZC : MultZeroCountingBound := by
    obtain ⟨Cz, hCzpos, hCz⟩ := TargetA.exists_multiplicity_zeroCountingBound
    refine ⟨Cz, hCzpos, fun T hT => ?_⟩
    have h := hCz T hT
    simpa only [Nat.cast_sum] using h
  obtain ⟨C0, hC00, hC0⟩ := zeroSum_diff_bound hg hNZC
  have hhor := tendsto_horizontal_half hg hc (hG c hc)
  -- the three difference bounds tend to zero
  have hb1 : Tendsto (fun T : ℝ => (1 / (2 * Real.pi)) *
      (4 * (C * (T + 1) ^ (max A 0) * Cg / (1 + (T - 1) ^ 2)))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_inv_one_add_sq_sub hA).const_mul
      ((1 / (2 * Real.pi)) * (4 * C * Cg))
    have h' : Tendsto (fun T : ℝ => ((1 / (2 * Real.pi)) * (4 * C * Cg)) *
        ((T + 1) ^ (max A 0) / (1 + (T - 1) ^ 2))) atTop (𝓝 0) := by
      simpa using h
    refine h'.congr' (Filter.Eventually.of_forall (fun T => ?_))
    ring
  have hb2 : Tendsto (fun T : ℝ => C0 *
      ((T + 2) * Real.log (T + 2) / (1 + (T - 1) ^ 2))) atTop (𝓝 0) := by
    have h := tendsto_log_mul_inv_one_add_sq_sub.const_mul C0
    simpa using h
  have hb3 : Tendsto (fun T : ℝ => (1 / (2 * Real.pi)) *
      ((∫ t in (T-1)..(T+1), ‖(Flit g ((1 / 2 : ℂ) + Complex.I * (t : ℂ))).re‖) +
       (∫ t in (-(T+1))..(-(T-1)), ‖(Flit g ((1 / 2 : ℂ) + Complex.I * (t : ℂ))).re‖)))
      atTop (𝓝 0) := by
    set f : ℝ → ℝ := fun t => (Flit g ((1 / 2 : ℂ) + Complex.I * (t : ℂ))).re with hfdef
    have hf : Integrable f volume := integrable_re_Flit_crit hg
    have hfn : Integrable (fun t : ℝ => ‖f t‖) volume := hf.norm
    have hpos : Tendsto (fun T : ℝ => ∫ t in (T-1)..(T+1), ‖f t‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ => ∫ t in Set.Ioi (T-1), ‖f t‖) atTop (𝓝 0) :=
        tendsto_integral_Ioi_zero (f := fun t : ℝ => ‖f t‖) (μ := volume) (l := atTop)
          (b := fun T : ℝ => T - 1) (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)
      have h2 : Tendsto (fun T : ℝ => ∫ t in Set.Ioi (T+1), ‖f t‖) atTop (𝓝 0) :=
        tendsto_integral_Ioi_zero (f := fun t : ℝ => ‖f t‖) (μ := volume) (l := atTop)
          (b := fun T : ℝ => T + 1) (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)
      have hsub : Tendsto (fun T : ℝ => (∫ t in Set.Ioi (T-1), ‖f t‖) -
          ∫ t in Set.Ioi (T+1), ‖f t‖) atTop (𝓝 0) := by
        simpa using h1.sub h2
      refine hsub.congr' (Filter.Eventually.of_forall (fun T => ?_))
      exact intervalIntegral.integral_Ioi_sub_Ioi (f := fun t : ℝ => ‖f t‖) (μ := volume)
        (a := T-1) (b := T+1) hfn.integrableOn (by linarith)
    have hneg : Tendsto (fun T : ℝ => ∫ t in (-(T+1))..(-(T-1)), ‖f t‖) atTop (𝓝 0) := by
      have hgint : Integrable (fun s : ℝ => ‖f (-s)‖) volume := by
        simpa using hfn.comp_neg
      have h1 : Tendsto (fun T : ℝ => ∫ t in Set.Ioi (T-1), ‖f (-t)‖) atTop (𝓝 0) :=
        tendsto_integral_Ioi_zero (f := fun t : ℝ => ‖f (-t)‖) (μ := volume) (l := atTop)
          (b := fun T : ℝ => T - 1) (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)
      have h2 : Tendsto (fun T : ℝ => ∫ t in Set.Ioi (T+1), ‖f (-t)‖) atTop (𝓝 0) :=
        tendsto_integral_Ioi_zero (f := fun t : ℝ => ‖f (-t)‖) (μ := volume) (l := atTop)
          (b := fun T : ℝ => T + 1) (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)
      have hsub : Tendsto (fun T : ℝ => (∫ t in Set.Ioi (T-1), ‖f (-t)‖) -
          ∫ t in Set.Ioi (T+1), ‖f (-t)‖) atTop (𝓝 0) := by
        simpa using h1.sub h2
      refine hsub.congr' (Filter.Eventually.of_forall (fun T => ?_))
      rw [intervalIntegral.integral_Ioi_sub_Ioi (f := fun t : ℝ => ‖f (-t)‖) (μ := volume)
        (a := T-1) (b := T+1) hgint.integrableOn (by linarith)]
      exact intervalIntegral.integral_comp_neg (f := fun t : ℝ => ‖f t‖) (a := T-1) (b := T+1)
    have hsum : Tendsto (fun T : ℝ => (∫ t in (T-1)..(T+1), ‖f t‖) +
        ∫ t in (-(T+1))..(-(T-1)), ‖f t‖) atTop (𝓝 0) := by
      simpa using hpos.add hneg
    have h := hsum.const_mul (1 / (2 * Real.pi))
    simpa [hfdef] using h
  -- the main estimate
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendsto_atTop] at hb1 hb2 hb3 hhor
  obtain ⟨Nb1, hNb1⟩ := hb1 (ε / 6) (by positivity)
  obtain ⟨Nb2, hNb2⟩ := hb2 (ε / 6) (by positivity)
  obtain ⟨Nb3, hNb3⟩ := hb3 (ε / 6) (by positivity)
  obtain ⟨N1, hN1⟩ := hhor (ε / 2 * (2 * Real.pi)) (by positivity)
  have hgood_small : ∀ᶠ T : ℝ in atTop,
      T > 0 → (∀ ρ : ℂ, NontrivialZero ρ → |ρ.im| ≠ T) → ‖D T‖ < ε / 2 := by
    filter_upwards [eventually_ge_atTop (max N1 3)] with T hT hTpos hgoodT
    have hT3 : 3 ≤ T := le_trans (le_max_right _ _) hT
    have hTN : N1 ≤ T := le_trans (le_max_left _ _) hT
    have hsmall := hN1 T hTN
    rw [dist_zero_right] at hsmall
    have hsmall' : ‖(∫ x in (1 / 2)..c, Flit g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ x in (1 / 2)..c, Flit g ((x : ℂ) + (T : ℂ) * Complex.I))‖ <
        ε / 2 * (2 * Real.pi) := hsmall
    have hD := contour_identity_half hg hc hTpos hgoodT
    have hD' : D T = -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ((∫ x in (1 / 2)..c, Flit g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
         (∫ x in (1 / 2)..c, Flit g ((x : ℂ) + (T : ℂ) * Complex.I))) := by
      simpa [D] using hD
    rw [hD']
    have hnorm : ‖-(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ((∫ x in (1 / 2)..c, Flit g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
         (∫ x in (1 / 2)..c, Flit g ((x : ℂ) + (T : ℂ) * Complex.I)))‖ =
        (1 / (2 * Real.pi)) *
          ‖(∫ x in (1 / 2)..c, Flit g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
           (∫ x in (1 / 2)..c, Flit g ((x : ℂ) + (T : ℂ) * Complex.I))‖ := by
      rw [norm_mul, norm_neg]
      have hc : ‖(1 / (2 * (Real.pi : ℂ) * Complex.I))‖ = 1 / (2 * Real.pi) := by
        rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
      rw [hc]
    rw [hnorm]
    have hstep := mul_lt_mul_of_pos_left hsmall' (by positivity : (0:ℝ) < 1 / (2 * Real.pi))
    have hEq : (1 / (2 * Real.pi)) * (ε / 2 * (2 * Real.pi)) = ε / 2 := by
      field_simp
    linarith
  rw [Filter.eventually_atTop] at hgood_small
  obtain ⟨N0, hN0⟩ := hgood_small
  have hAll : ∀ᶠ T : ℝ in atTop, (3 ≤ T) ∧ (N0 + 1 ≤ T) ∧ (Nb1 + 1 ≤ T) ∧
      (Nb2 + 1 ≤ T) ∧ (Nb3 + 1 ≤ T) := by
    filter_upwards [eventually_ge_atTop (3:ℝ), eventually_ge_atTop (N0 + 1),
      eventually_ge_atTop (Nb1 + 1), eventually_ge_atTop (Nb2 + 1),
      eventually_ge_atTop (Nb3 + 1)] with T h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  rw [Filter.eventually_atTop] at hAll
  obtain ⟨N, hN⟩ := hAll
  refine ⟨N, fun T hT => ?_⟩
  obtain ⟨hT3, hTN0, hTNb1, hTNb2, hTNb3⟩ := hN T hT
  have hTpos : 0 < T := by linarith
  obtain ⟨T', hT'lo, hT'hi, hT'2, hT'good⟩ := exists_good_near hT3
  have hT'near : |T' - T| ≤ 1 / T ^ 2 := by
    rw [abs_le]; constructor <;> linarith
  have hT'pos : 0 < T' := by linarith
  have hT'ge : N0 ≤ T' := by
    have hT2 : (1:ℝ) ≤ T^2 := by nlinarith
    have h1 : 1 / T^2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hT2
    linarith
  have hsmall' : ‖D T'‖ < ε / 2 := hN0 T' hT'ge hT'pos hT'good
  have hDT : D T - D T' = (lineIntegralTrunc g c T - lineIntegralTrunc g c T')
      + ((∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
         (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ))
      - ((critLineRePartial g T : ℂ) - (critLineRePartial g T' : ℂ)) := by
    simp only [D]; ring
  have hL := lineIntegralTrunc_diff_bound hg hc hC hA hCg hbound hPhi hT3 hT'near
  have hZ := hC0 T T' hT3 hT'near
  have hCcrit := abs_critLineRePartial_sub_le hg hT3 hT'near
  have hsmallL : ‖lineIntegralTrunc g c T - lineIntegralTrunc g c T'‖ < ε / 6 := by
    have hb := hNb1 T (by linarith)
    rw [dist_zero_right, Real.norm_eq_abs] at hb
    have hnn : 0 ≤ (1 / (2 * Real.pi)) *
        (4 * (C * (T + 1) ^ (max A 0) * Cg / (1 + (T - 1) ^ 2))) := by positivity
    rw [abs_of_nonneg hnn] at hb
    exact lt_of_le_of_lt hL hb
  have hsmallZ : ‖(∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
      (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ)‖ < ε / 6 := by
    have hb := hNb2 T (by linarith)
    rw [dist_zero_right, Real.norm_eq_abs] at hb
    have hnn : 0 ≤ C0 * ((T + 2) * Real.log (T + 2) / (1 + (T - 1) ^ 2)) := by
      apply mul_nonneg hC00
      apply div_nonneg
      · apply mul_nonneg (by linarith)
        exact Real.log_nonneg (by linarith)
      · positivity
    rw [abs_of_nonneg hnn] at hb
    have hZ' : ‖(∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
        (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ)‖ ≤
        C0 * ((T + 2) * Real.log (T + 2) / (1 + (T - 1) ^ 2)) := by
      rw [mul_div_assoc] at hZ
      exact hZ
    exact lt_of_le_of_lt hZ' hb
  have hsmallC : ‖(critLineRePartial g T : ℂ) - (critLineRePartial g T' : ℂ)‖ < ε / 6 := by
    have hb := hNb3 T (by linarith)
    rw [dist_zero_right, Real.norm_eq_abs] at hb
    have hnn : 0 ≤ (1 / (2 * Real.pi)) *
        ((∫ t in (T-1)..(T+1), ‖(Flit g ((1 / 2 : ℂ) + Complex.I * (t : ℂ))).re‖) +
         (∫ t in (-(T+1))..(-(T-1)), ‖(Flit g ((1 / 2 : ℂ) + Complex.I * (t : ℂ))).re‖)) := by
      apply mul_nonneg (by positivity)
      apply add_nonneg
      · exact intervalIntegral.integral_nonneg (by linarith) (fun u _ => norm_nonneg _)
      · exact intervalIntegral.integral_nonneg (by linarith) (fun u _ => norm_nonneg _)
    rw [abs_of_nonneg hnn] at hb
    have hnorm : ‖(critLineRePartial g T : ℂ) - (critLineRePartial g T' : ℂ)‖ =
        |critLineRePartial g T - critLineRePartial g T'| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    exact lt_of_le_of_lt hCcrit hb
  have hdiff : ‖D T - D T'‖ < ε / 2 := by
    rw [hDT]
    have htri : ‖(lineIntegralTrunc g c T - lineIntegralTrunc g c T')
        + ((∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
           (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ))
        - ((critLineRePartial g T : ℂ) - (critLineRePartial g T' : ℂ))‖ ≤
        ‖lineIntegralTrunc g c T - lineIntegralTrunc g c T'‖ +
        ‖(∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
           (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ)‖ +
        ‖(critLineRePartial g T : ℂ) - (critLineRePartial g T' : ℂ)‖ := by
      calc ‖(lineIntegralTrunc g c T - lineIntegralTrunc g c T')
            + ((∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
               (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ))
            - ((critLineRePartial g T : ℂ) - (critLineRePartial g T' : ℂ))‖
          ≤ ‖(lineIntegralTrunc g c T - lineIntegralTrunc g c T')
              + ((∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
                 (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ))‖
            + ‖(critLineRePartial g T : ℂ) - (critLineRePartial g T' : ℂ)‖ := norm_sub_le _ _
        _ ≤ ‖lineIntegralTrunc g c T - lineIntegralTrunc g c T'‖
              + ‖(∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
                 (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ)‖
              + ‖(critLineRePartial g T : ℂ) - (critLineRePartial g T' : ℂ)‖ := by
            linarith [norm_add_le (lineIntegralTrunc g c T - lineIntegralTrunc g c T')
              ((∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
                 (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ))]
    linarith
  have hfinal : ‖D T‖ ≤ ‖D T'‖ + ‖D T - D T'‖ := by
    calc ‖D T‖ = ‖(D T - D T') + D T'‖ := by ring_nf
      _ ≤ ‖D T - D T'‖ + ‖D T'‖ := norm_add_le _ _
      _ = ‖D T'‖ + ‖D T - D T'‖ := by ring
  have hfin : ‖D T‖ < ε := by linarith
  simpa using hfin

/-- The single remaining analytic hypothesis: polynomial growth of `ζ'/ζ` on every vertical
strip `1/2 ≤ Re s ≤ c`. -/
def HorizontalGrowthHalf : Prop :=
  ∀ c : ℝ, 1 < c → HorizontalGrowthBound (1 / 2) c

/-- Unconditional multiplicity-weighted zero counting bound. -/
theorem multZeroCountingBound_unconditional : MultZeroCountingBound := by
  obtain ⟨Cz, hCzpos, hCz⟩ := TargetA.exists_multiplicity_zeroCountingBound
  refine ⟨Cz, hCzpos, fun T hT => ?_⟩
  have h := hCz T hT
  simpa only [Nat.cast_sum] using h

/-- **Weil's explicit formula with multiplicities** from the horizontal growth bound. -/
theorem explicitFormula31Mult_of_horizontalGrowthBound
    (hG : HorizontalGrowthHalf) : ExplicitFormula31Mult :=
  explicitFormula31Mult_of_multZeroCounting_contourMult multZeroCountingBound_unconditional
    (contourShiftMult_of_horizontalGrowthBound hG)

/-- The real-part contour shift under simplicity of the zeros and horizontal growth. -/
theorem contourShiftReal_of_horizontalGrowthBound_simple
    (hG : HorizontalGrowthHalf) (hS : SimpleNontrivialZeros) : ContourShiftReal :=
  contourShiftReal_of_mult hS (contourShiftMult_of_horizontalGrowthBound hG)

/-- **Weil's explicit formula (3.1)** from the horizontal growth bound and simplicity of the
nontrivial zeros. -/
theorem explicitFormula31_of_horizontalGrowthBound_simple
    (hG : HorizontalGrowthHalf) (hS : SimpleNontrivialZeros) :
    WeilEF.ExplicitFormula31 :=
  explicitFormula31_of_zeroCounting_contourMult_simple TargetA.zeroCountingBound hS
    (contourShiftMult_of_horizontalGrowthBound hG)

/-- Literal form `ExplicitFormula`. -/
theorem explicitFormula_of_horizontalGrowthBound_simple
    (hG : HorizontalGrowthHalf) (hS : SimpleNontrivialZeros) :
    WeilEF.ExplicitFormula :=
  explicitFormula31_iff.mp (explicitFormula31_of_horizontalGrowthBound_simple hG hS)

end WeilCSM
