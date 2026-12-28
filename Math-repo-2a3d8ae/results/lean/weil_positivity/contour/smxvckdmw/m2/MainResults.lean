import Reflection
import FourierDecay

open Complex Real Filter MeasureTheory
open scoped Topology BigOperators ContDiff

namespace WeilReflect

open WeilEF WeilContour WeilCritLineRe

noncomputable section

lemma zeta_ne_zero_of_not_exceptional {x y T : ℝ} (hy : |y| = T) (hT : 0 < T)
    (hgood : ¬ WeilHeight.ExceptionalHeight T) :
    riemannZeta ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
  intro hζ
  set s : ℂ := (x : ℂ) + (y : ℂ) * Complex.I with hsdef
  have him : s.im = y := by simp [hsdef]
  have hre : s.re = x := by simp [hsdef]
  rcases ZetaZeroStructure.zeta_eq_zero_imp_trivial_or_strip s hζ with ⟨n, hn⟩ | ⟨hre0, hre1⟩
  · have him0 : s.im = 0 := by
      rw [hn]; simp
    rw [him] at him0
    have : |y| = 0 := by simp [him0]
    linarith
  · have hnt : WeilEF.NontrivialZero s := by
      refine ⟨?_, ?_, ?_⟩
      · exact mem_riemannZetaZeros.mpr hζ
      · intro h
        rw [h] at hre1
        simp at hre1
      · rintro ⟨n, hn⟩
        rw [hn] at hre0
        have : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
        rw [this] at hre0
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
    exact hgood ⟨s, hnt, by rw [him]; exact hy⟩

/-- Polynomial growth bound on the reflected half-strip `-1/4 ≤ Re s ≤ 1/2`
(equivalently, by the functional equation, on `1/2 ≤ Re s ≤ 5/4`). -/
def ReflectedStripGrowth : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℝ, A < 1 ∧
    ∀ T : ℝ, 2 ≤ T → ¬ WeilHeight.ExceptionalHeight T → ∀ σ : ℝ,
      -(1 / 4 : ℝ) ≤ σ → σ ≤ 1 / 2 →
        ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ C * T ^ A ∧
        ‖logDeriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤ C * T ^ A

lemma one_le_rpow_of_one_le {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) : 1 ≤ x ^ a := by
  rw [Real.rpow_def_of_pos (by linarith : 0 < x)]
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  exact mul_nonneg (Real.log_nonneg hx) ha

lemma rpow_le_rpow_of_one_le {x a b : ℝ} (hx : 1 ≤ x) (hab : a ≤ b) :
    x ^ a ≤ x ^ b := by
  have hxpos : 0 < x := by linarith
  rw [Real.rpow_def_of_pos hxpos, Real.rpow_def_of_pos hxpos]
  apply Real.exp_le_exp.mpr
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  nlinarith

/-- Any polynomial bound on the reflected strip `-1/4 ≤ Re s ≤ 1/2` gives the
literal strip bound `1/2 ≤ Re s ≤ c` at non-exceptional heights. -/
theorem horizontalGrowthBoundStrip_of_reflectedStripGrowth
    (h : ReflectedStripGrowth) : WeilCritLineRe.HorizontalGrowthBoundStrip := by
  intro c hc
  obtain ⟨C0, hC0nn, A0, hA0, hbound0⟩ := h
  obtain ⟨B, hBnn, hB⟩ :=
    WeilCritLineDV.exists_norm_logDeriv_riemannZeta_le (c0 := 5 / 4) (by norm_num)
  obtain ⟨Cχ, hCχnn, hCχ⟩ := norm_chiLogDeriv_le (a := 1 / 2) (b := 5 / 4)
  set A : ℝ := max A0 (1 / 2) with hAdef
  have hA1 : A < 1 := max_lt hA0 (by norm_num)
  have hA_half : (1 / 2 : ℝ) ≤ A := le_max_right _ _
  have hA0le : A0 ≤ A := le_max_left _ _
  refine ⟨Cχ + C0 + B, by positivity, A, hA1, ?_⟩
  intro T hT hgood σ hσ1 hσc
  have hTpos : 0 < T := by linarith
  -- helper for the middle strip `1/2 ≤ σ ≤ 5/4`
  have hmid : ∀ (τ : ℝ), 1 / 2 ≤ τ → τ ≤ 5 / 4 →
      ‖logDeriv riemannZeta ((τ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ (Cχ + C0) * T ^ A ∧
      ‖logDeriv riemannZeta ((τ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤ (Cχ + C0) * T ^ A := by
    intro τ hτ1 hτ2
    have hTge1 : (1 : ℝ) ≤ T := by linarith
    have hTA : T ^ A = T ^ A := rfl
    have hχsqrt : Real.sqrt |T| = Real.sqrt T := by rw [abs_of_pos hTpos]
    have hχbound : ‖chiLogDeriv ((τ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ Cχ * T ^ A := by
      have h1 := hCχ T (by simpa [abs_of_pos hTpos] using hT) τ hτ1 hτ2
      have h2 : Real.sqrt |T| = T ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, abs_of_pos hTpos]
      have h3 : T ^ (1 / 2 : ℝ) ≤ T ^ A := rpow_le_rpow_of_one_le hTge1 hA_half
      calc ‖chiLogDeriv ((τ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ Cχ * Real.sqrt |T| := h1
        _ = Cχ * T ^ (1 / 2 : ℝ) := by rw [h2]
        _ ≤ Cχ * T ^ A := by
            exact mul_le_mul_of_nonneg_left h3 hCχnn
    -- positive height
    have hplus : ‖logDeriv riemannZeta ((τ : ℂ) + (T : ℂ) * Complex.I)‖ ≤
        (Cχ + C0) * T ^ A := by
      have hζne : riemannZeta ((τ : ℂ) + (T : ℂ) * Complex.I) ≠ 0 :=
        zeta_ne_zero_of_not_exceptional (x := τ) (y := T) (T := T)
          (by rw [abs_of_pos hTpos]) hTpos hgood
      have hrefl := logDeriv_riemannZeta_reflection (s := (τ : ℂ) + (T : ℂ) * Complex.I)
        (by simp; linarith) hζne
      have hTsq : |T| = T := abs_of_pos hTpos
      have hback := (hbound0 T hT hgood (1 - τ) (by linarith) (by linarith)).2
      -- hback is the bound at `(1-τ) + (-T) I`
      have harg : 1 - ((τ : ℂ) + (T : ℂ) * Complex.I) =
          ((1 - τ : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hback' : ‖logDeriv riemannZeta (1 - ((τ : ℂ) + (T : ℂ) * Complex.I))‖ ≤ C0 * T ^ A := by
        rw [harg]
        have hb := hbound0 T hT hgood (1 - τ) (by linarith) (by linarith)
        refine le_trans hb.2 ?_
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_one_le hTge1 hA0le) hC0nn
      calc ‖logDeriv riemannZeta ((τ : ℂ) + (T : ℂ) * Complex.I)‖
          = ‖chiLogDeriv ((τ : ℂ) + (T : ℂ) * Complex.I)
              - logDeriv riemannZeta (1 - ((τ : ℂ) + (T : ℂ) * Complex.I))‖ := by rw [hrefl]
        _ ≤ ‖chiLogDeriv ((τ : ℂ) + (T : ℂ) * Complex.I)‖
              + ‖logDeriv riemannZeta (1 - ((τ : ℂ) + (T : ℂ) * Complex.I))‖ := norm_sub_le _ _
        _ ≤ Cχ * T ^ A + C0 * T ^ A := add_le_add hχbound hback'
        _ = (Cχ + C0) * T ^ A := by ring
    -- negative height
    have hminus : ‖logDeriv riemannZeta ((τ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤
        (Cχ + C0) * T ^ A := by
      have hζne : riemannZeta ((τ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) ≠ 0 :=
        zeta_ne_zero_of_not_exceptional (x := τ) (y := -T) (T := T)
          (by rw [abs_neg, abs_of_pos hTpos]) hTpos hgood
      have hrefl := logDeriv_riemannZeta_reflection
        (s := (τ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
        (by simp; linarith) hζne
      have hχb : ‖chiLogDeriv ((τ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤ Cχ * T ^ A := by
        have h1 := hCχ (-T) (by rw [abs_neg, abs_of_pos hTpos]; linarith) τ hτ1 hτ2
        have h2 : Real.sqrt |(-T)| = T ^ (1 / 2 : ℝ) := by
          rw [abs_neg, Real.sqrt_eq_rpow, abs_of_pos hTpos]
        have h3 : T ^ (1 / 2 : ℝ) ≤ T ^ A := rpow_le_rpow_of_one_le hTge1 hA_half
        calc ‖chiLogDeriv ((τ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤ Cχ * Real.sqrt |(-T)| := h1
          _ = Cχ * T ^ (1 / 2 : ℝ) := by rw [h2]
          _ ≤ Cχ * T ^ A := mul_le_mul_of_nonneg_left h3 hCχnn
      have harg : 1 - ((τ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) =
          ((1 - τ : ℝ) : ℂ) + (T : ℂ) * Complex.I := by
        push_cast; ring
      have hback : ‖logDeriv riemannZeta (1 - ((τ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))‖ ≤ C0 * T ^ A := by
        rw [harg]
        have hb := hbound0 T hT hgood (1 - τ) (by linarith) (by linarith)
        refine le_trans hb.1 ?_
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_one_le hTge1 hA0le) hC0nn
      calc ‖logDeriv riemannZeta ((τ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖
          = ‖chiLogDeriv ((τ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
              - logDeriv riemannZeta (1 - ((τ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))‖ := by rw [hrefl]
        _ ≤ ‖chiLogDeriv ((τ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖
              + ‖logDeriv riemannZeta (1 - ((τ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))‖ := norm_sub_le _ _
        _ ≤ Cχ * T ^ A + C0 * T ^ A := add_le_add hχb hback
        _ = (Cχ + C0) * T ^ A := by ring
    exact ⟨hplus, hminus⟩
  -- split at `σ = 5/4`
  by_cases hσmid : σ ≤ 5 / 4
  · have h := hmid σ hσ1 hσmid
    refine ⟨?_, ?_⟩
    · calc ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖
          ≤ (Cχ + C0) * T ^ A := h.1
        _ ≤ (Cχ + C0 + B) * T ^ A := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) A)
            linarith [hBnn]
    · calc ‖logDeriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖
          ≤ (Cχ + C0) * T ^ A := h.2
        _ ≤ (Cχ + C0 + B) * T ^ A := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) A)
            linarith [hBnn]
  · push Not at hσmid
    have hTa : 1 ≤ T ^ A := one_le_rpow_of_one_le (by linarith) (by linarith)
    refine ⟨?_, ?_⟩
    · have hb := hB ((σ : ℂ) + (T : ℂ) * Complex.I) (by simp; linarith)
      calc ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ B := hb
        _ ≤ (Cχ + C0 + B) * T ^ A := by
            have : 0 ≤ Cχ + C0 := by positivity
            nlinarith
    · have hb := hB ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) (by simp; linarith)
      calc ‖logDeriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤ B := hb
        _ ≤ (Cχ + C0 + B) * T ^ A := by
            have : 0 ≤ Cχ + C0 := by positivity
            nlinarith

/-- Conversely, the strip bound reflects to the left half-strip. -/
theorem reflectedStripGrowth_of_horizontalGrowthBoundStrip
    (h : WeilCritLineRe.HorizontalGrowthBoundStrip) : ReflectedStripGrowth := by
  obtain ⟨C0, hC0nn, A0, hA0, hbound0⟩ := h (5 / 4) (by norm_num)
  obtain ⟨Cχ, hCχnn, hCχ⟩ := norm_chiLogDeriv_le (a := -(1 / 4 : ℝ)) (b := 1 / 2)
  set A : ℝ := max A0 (1 / 2) with hAdef
  have hA1 : A < 1 := max_lt hA0 (by norm_num)
  have hA_half : (1 / 2 : ℝ) ≤ A := le_max_right _ _
  have hA0le : A0 ≤ A := le_max_left _ _
  refine ⟨Cχ + C0, by positivity, A, hA1, ?_⟩
  intro T hT hgood σ hσ1 hσ2
  have hTpos : 0 < T := by linarith
  have hTge1 : (1 : ℝ) ≤ T := by linarith
  have hTsq : |T| = T := abs_of_pos hTpos
  have hmid : ∀ (τ : ℝ), -(1 / 4 : ℝ) ≤ τ → τ ≤ 1 / 2 →
      ‖logDeriv riemannZeta ((τ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ (Cχ + C0) * T ^ A ∧
      ‖logDeriv riemannZeta ((τ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤ (Cχ + C0) * T ^ A := by
    intro τ hτ1 hτ2
    have hτ'1 : (1 / 2 : ℝ) ≤ 1 - τ := by linarith
    have hτ'2 : 1 - τ ≤ 5 / 4 := by linarith
    -- positive height
    have hplus : ‖logDeriv riemannZeta ((τ : ℂ) + (T : ℂ) * Complex.I)‖ ≤
        (Cχ + C0) * T ^ A := by
      have hζne : riemannZeta ((τ : ℂ) + (T : ℂ) * Complex.I) ≠ 0 :=
        zeta_ne_zero_of_not_exceptional (x := τ) (y := T) (T := T)
          (by rw [abs_of_pos hTpos]) hTpos hgood
      have hrefl := logDeriv_riemannZeta_reflection (s := (τ : ℂ) + (T : ℂ) * Complex.I)
        (by simp; linarith) hζne
      have hχb : ‖chiLogDeriv ((τ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ Cχ * T ^ A := by
        have h1 := hCχ T (by simpa [abs_of_pos hTpos] using hT) τ hτ1 hτ2
        have h2 : Real.sqrt |T| = T ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, abs_of_pos hTpos]
        have h3 : T ^ (1 / 2 : ℝ) ≤ T ^ A := rpow_le_rpow_of_one_le hTge1 hA_half
        calc ‖chiLogDeriv ((τ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ Cχ * Real.sqrt |T| := h1
          _ = Cχ * T ^ (1 / 2 : ℝ) := by rw [h2]
          _ ≤ Cχ * T ^ A := mul_le_mul_of_nonneg_left h3 hCχnn
      have harg : 1 - ((τ : ℂ) + (T : ℂ) * Complex.I) =
          ((1 - τ : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have hback : ‖logDeriv riemannZeta (1 - ((τ : ℂ) + (T : ℂ) * Complex.I))‖ ≤ C0 * T ^ A := by
        rw [harg]
        have hb := hbound0 T hT hgood (1 - τ) hτ'1 hτ'2
        refine le_trans hb.2 ?_
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_one_le hTge1 hA0le) hC0nn
      calc ‖logDeriv riemannZeta ((τ : ℂ) + (T : ℂ) * Complex.I)‖
          = ‖chiLogDeriv ((τ : ℂ) + (T : ℂ) * Complex.I)
              - logDeriv riemannZeta (1 - ((τ : ℂ) + (T : ℂ) * Complex.I))‖ := by rw [hrefl]
        _ ≤ ‖chiLogDeriv ((τ : ℂ) + (T : ℂ) * Complex.I)‖
              + ‖logDeriv riemannZeta (1 - ((τ : ℂ) + (T : ℂ) * Complex.I))‖ := norm_sub_le _ _
        _ ≤ Cχ * T ^ A + C0 * T ^ A := add_le_add hχb hback
        _ = (Cχ + C0) * T ^ A := by ring
    -- negative height
    have hminus : ‖logDeriv riemannZeta ((τ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤
        (Cχ + C0) * T ^ A := by
      have hζne : riemannZeta ((τ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) ≠ 0 :=
        zeta_ne_zero_of_not_exceptional (x := τ) (y := -T) (T := T)
          (by rw [abs_neg, abs_of_pos hTpos]) hTpos hgood
      have hrefl := logDeriv_riemannZeta_reflection
        (s := (τ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
        (by simp; linarith) hζne
      have hχb : ‖chiLogDeriv ((τ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤ Cχ * T ^ A := by
        have h1 := hCχ (-T) (by rw [abs_neg, abs_of_pos hTpos]; linarith) τ hτ1 hτ2
        have h2 : Real.sqrt |(-T)| = T ^ (1 / 2 : ℝ) := by
          rw [abs_neg, Real.sqrt_eq_rpow, abs_of_pos hTpos]
        have h3 : T ^ (1 / 2 : ℝ) ≤ T ^ A := rpow_le_rpow_of_one_le hTge1 hA_half
        calc ‖chiLogDeriv ((τ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤ Cχ * Real.sqrt |(-T)| := h1
          _ = Cχ * T ^ (1 / 2 : ℝ) := by rw [h2]
          _ ≤ Cχ * T ^ A := mul_le_mul_of_nonneg_left h3 hCχnn
      have harg : 1 - ((τ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) =
          ((1 - τ : ℝ) : ℂ) + (T : ℂ) * Complex.I := by push_cast; ring
      have hback : ‖logDeriv riemannZeta (1 - ((τ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))‖ ≤ C0 * T ^ A := by
        rw [harg]
        have hb := hbound0 T hT hgood (1 - τ) hτ'1 hτ'2
        refine le_trans hb.1 ?_
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_one_le hTge1 hA0le) hC0nn
      calc ‖logDeriv riemannZeta ((τ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖
          = ‖chiLogDeriv ((τ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
              - logDeriv riemannZeta (1 - ((τ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))‖ := by rw [hrefl]
        _ ≤ ‖chiLogDeriv ((τ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖
              + ‖logDeriv riemannZeta (1 - ((τ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))‖ := norm_sub_le _ _
        _ ≤ Cχ * T ^ A + C0 * T ^ A := add_le_add hχb hback
        _ = (Cχ + C0) * T ^ A := by ring
    exact ⟨hplus, hminus⟩
  exact hmid σ hσ1 hσ2

theorem reflectedStripGrowth_iff_horizontalGrowthBoundStrip :
    ReflectedStripGrowth ↔ WeilCritLineRe.HorizontalGrowthBoundStrip :=
  ⟨horizontalGrowthBoundStrip_of_reflectedStripGrowth,
    reflectedStripGrowth_of_horizontalGrowthBoundStrip⟩

/-- The reflected half-strip bound implies the multiplicity-corrected contour shift. -/
theorem contourShiftMult_of_reflectedStripGrowth (h : ReflectedStripGrowth) :
    WeilCritLineRe.ContourShiftMult :=
  WeilCritLineRe.contourShiftMult_of_horizontalGrowthBoundStrip
    (horizontalGrowthBoundStrip_of_reflectedStripGrowth h)

theorem explicitFormula31Mult_of_reflectedStripGrowth (h : ReflectedStripGrowth) :
    WeilCritLineRe.ExplicitFormula31Mult :=
  WeilCritLineRe.explicitFormula31Mult_of_horizontalGrowthBoundStrip
    (horizontalGrowthBoundStrip_of_reflectedStripGrowth h)

theorem contourShiftReal_of_reflectedStripGrowth_and_simple (h : ReflectedStripGrowth)
    (hS : WeilCritLineRe.SimpleNontrivialZeros) : WeilCritLineRe.ContourShiftReal :=
  WeilCritLineRe.contourShiftReal_of_horizontalGrowthBoundStrip_and_simple
    (horizontalGrowthBoundStrip_of_reflectedStripGrowth h) hS

end

end WeilReflect
