import Contour
import GaussDigammaProof

open Real MeasureTheory Filter Complex Set
open scoped Topology
open WeilEF

namespace WeilCritLine

lemma abs_one_sub_cos_le_rpow (θ : ℝ) : |1 - Real.cos θ| ≤ 2 * |θ| ^ ((1 : ℝ) / 8) := by
  have h0 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  rw [abs_of_nonneg h0]
  by_cases h : |θ| ≤ 1
  · have hcos := Real.one_sub_sq_div_two_le_cos (x := θ)
    have hsq : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by linarith
    have hpow : θ ^ 2 ≤ |θ| ^ ((1 : ℝ) / 8) := by
      calc θ ^ 2 = |θ| ^ 2 := (sq_abs θ).symm
        _ ≤ |θ| ^ ((1 : ℝ) / 8) := by
          rcases eq_or_lt_of_le (abs_nonneg θ) with hθ | hθ
          · rw [← hθ]; simp
          · have h1 : |θ| ^ 2 = |θ| ^ ((1 : ℝ) / 8) * |θ| ^ ((15 : ℝ) / 8) := by
              rw [← Real.rpow_add hθ]
              norm_num
            rw [h1]
            have hle1 : |θ| ^ ((15 : ℝ) / 8) ≤ 1 :=
              Real.rpow_le_one (le_of_lt hθ) h (by norm_num)
            have hnn : 0 ≤ |θ| ^ ((1 : ℝ) / 8) := Real.rpow_nonneg (abs_nonneg θ) _
            nlinarith
    have hpos : 0 ≤ |θ| ^ ((1 : ℝ) / 8) := Real.rpow_nonneg (abs_nonneg θ) _
    nlinarith
  · push Not at h
    have hge1 : 1 ≤ |θ| ^ ((1 : ℝ) / 8) := by
      have := Real.one_le_rpow (le_of_lt h) (by norm_num : (0:ℝ) ≤ 1/8)
      simpa using this
    have hcos1 := Real.cos_le_one θ
    have hcos2 := Real.neg_one_le_cos θ
    have hpos : 0 ≤ |θ| ^ ((1 : ℝ) / 8) := Real.rpow_nonneg (abs_nonneg θ) _
    linarith

lemma integrableOn_one_sub_rpow {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun x : ℝ => (1 - x) ^ r) (Ioo (0:ℝ) 1) := by
  have h : IntegrableOn (fun x : ℝ => x ^ r) (Ioo (0:ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hr
  have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) 1
  have hme : MeasurableEmbedding (fun x : ℝ => 1 - x) :=
    (MeasurableEquiv.subLeft (1:ℝ)).measurableEmbedding
  have hiff := hmp.integrableOn_comp_preimage hme (f := fun x : ℝ => x ^ r) (s := Ioo (0:ℝ) 1)
  have hpre : (fun x : ℝ => 1 - x) ⁻¹' Ioo (0:ℝ) 1 = Ioo (0:ℝ) 1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
  rw [hpre] at hiff
  simpa [Function.comp_def] using hiff.mpr h

lemma integrableOn_rpow_mul_one_sub :
    IntegrableOn (fun x : ℝ => x ^ ((-7:ℝ)/8) * (1 - x) ^ ((-7:ℝ)/8)) (Ioo (0:ℝ) 1) := by
  have h1 : IntegrableOn (fun x : ℝ => x ^ ((-7:ℝ)/8)) (Ioo (0:ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
  have h2 : IntegrableOn (fun x : ℝ => (1 - x) ^ ((-7:ℝ)/8)) (Ioo (0:ℝ) 1) :=
    integrableOn_one_sub_rpow (by norm_num)
  have hsum : IntegrableOn
      (fun x : ℝ => (2:ℝ) ^ ((7:ℝ)/8) * (x ^ ((-7:ℝ)/8) + (1 - x) ^ ((-7:ℝ)/8)))
      (Ioo (0:ℝ) 1) :=
    (h1.add h2).const_mul _
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => x ^ ((-7:ℝ)/8) * (1 - x) ^ ((-7:ℝ)/8)) (volume.restrict (Ioo (0:ℝ) 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    exact ((Real.continuousAt_rpow_const x _ (Or.inl (ne_of_gt hx0))).mul
      ((Real.continuousAt_rpow_const (1 - x) _ (Or.inl hx1)).comp
        (continuousAt_const.sub continuousAt_id))).continuousWithinAt
  refine hsum.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have hb1 : 0 ≤ x ^ ((-7:ℝ)/8) := Real.rpow_nonneg (le_of_lt hx0) _
  have hb2 : 0 ≤ (1 - x) ^ ((-7:ℝ)/8) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb1 hb2)]
  have hhalf : ((1:ℝ)/2) ^ ((-7:ℝ)/8) = (2:ℝ) ^ ((7:ℝ)/8) := by
    rw [show (1:ℝ)/2 = (2:ℝ) ^ (-1:ℝ) by rw [Real.rpow_neg_one]; norm_num]
    rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    norm_num
  have hBpos : 0 ≤ (2:ℝ) ^ ((7:ℝ)/8) := Real.rpow_nonneg (by norm_num) _
  rcases le_total x (1/2) with hxhalf | hxhalf
  · have hle : (1 - x) ^ ((-7:ℝ)/8) ≤ (2:ℝ) ^ ((7:ℝ)/8) := by
      rw [← hhalf]
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by norm_num)
    nlinarith [hb1, hb2, hle, hBpos]
  · have hle : x ^ ((-7:ℝ)/8) ≤ (2:ℝ) ^ ((7:ℝ)/8) := by
      rw [← hhalf]
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by norm_num)
    nlinarith [hb1, hb2, hle, hBpos]

lemma integrableOn_abs_one_sub_rpow :
    IntegrableOn (fun x : ℝ => |1 - x ^ ((-3:ℝ)/4)| / (1 - x)) (Ioo (0:ℝ) 1) := by
  have hr : IntegrableOn (fun x : ℝ => x ^ ((-3:ℝ)/4)) (Ioo (0:ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => |1 - x ^ ((-3:ℝ)/4)| / (1 - x)) (volume.restrict (Ioo (0:ℝ) 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have hc : ContinuousAt (fun y : ℝ => y ^ ((-3:ℝ)/4)) x :=
      Real.continuousAt_rpow_const x _ (Or.inl (ne_of_gt hx0))
    exact ((continuousAt_const.sub hc).abs.div (continuousAt_const.sub continuousAt_id) hx1).continuousWithinAt
  refine hr.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have hp : 0 < x ^ ((-3:ℝ)/4) := Real.rpow_pos_of_pos hx0 _
  have hq : 0 < x ^ ((3:ℝ)/4) := Real.rpow_pos_of_pos hx0 _
  have hone : 1 ≤ x ^ ((-3:ℝ)/4) := by
    have := Real.rpow_le_rpow_of_exponent_ge hx0 (le_of_lt hx1) (by norm_num : (-3:ℝ)/4 ≤ 0)
    simpa using this
  have hmul : x ^ ((-3:ℝ)/4) * x ^ ((3:ℝ)/4) = 1 := by
    rw [← Real.rpow_add hx0]; norm_num
  have hx_le : x ≤ x ^ ((3:ℝ)/4) := by
    have := Real.rpow_le_rpow_of_exponent_ge hx0 (le_of_lt hx1) (by norm_num : (3:ℝ)/4 ≤ 1)
    simpa using this
  have h1 : |1 - x ^ ((-3:ℝ)/4)| = x ^ ((-3:ℝ)/4) - 1 := by
    rw [abs_of_nonpos (by linarith)]
    ring
  have h2 : x ^ ((-3:ℝ)/4) - 1 = x ^ ((-3:ℝ)/4) * (1 - x ^ ((3:ℝ)/4)) := by
    rw [mul_sub, mul_one, hmul]
  have h3 : x ^ ((-3:ℝ)/4) * (1 - x ^ ((3:ℝ)/4)) ≤ x ^ ((-3:ℝ)/4) * (1 - x) := by
    apply mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hp)
  have hpos1 : 0 < 1 - x := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ |1 - x ^ ((-3:ℝ)/4)| / (1 - x))]
  rw [div_le_iff₀ hpos1, h1]
  linarith [h2, h3]

end WeilCritLine

namespace WeilCritLine

lemma abs_A_le (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    |(1 - x ^ ((-3:ℝ)/4)) / (1 - x)| ≤ x ^ ((-3:ℝ)/4) := by
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have hp : 0 < x ^ ((-3:ℝ)/4) := Real.rpow_pos_of_pos hx0 _
  have hone : 1 ≤ x ^ ((-3:ℝ)/4) := by
    have := Real.rpow_le_rpow_of_exponent_ge hx0 (le_of_lt hx1) (by norm_num : (-3:ℝ)/4 ≤ 0)
    simpa using this
  have hmul : x ^ ((-3:ℝ)/4) * x ^ ((3:ℝ)/4) = 1 := by
    rw [← Real.rpow_add hx0]; norm_num
  have hx_le : x ≤ x ^ ((3:ℝ)/4) := by
    have := Real.rpow_le_rpow_of_exponent_ge hx0 (le_of_lt hx1) (by norm_num : (3:ℝ)/4 ≤ 1)
    simpa using this
  have h1 : |1 - x ^ ((-3:ℝ)/4)| = x ^ ((-3:ℝ)/4) - 1 := by
    rw [abs_of_nonpos (by linarith)]
    ring
  have h2 : x ^ ((-3:ℝ)/4) - 1 = x ^ ((-3:ℝ)/4) * (1 - x ^ ((3:ℝ)/4)) := by
    rw [mul_sub, mul_one, hmul]
  have h3 : x ^ ((-3:ℝ)/4) * (1 - x ^ ((3:ℝ)/4)) ≤ x ^ ((-3:ℝ)/4) * (1 - x) :=
    mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hp)
  have hpos1 : 0 < 1 - x := by linarith
  rw [abs_div, abs_of_pos hpos1, h1, div_le_iff₀ hpos1]
  linarith [h2, h3]

lemma integrableOn_A :
    IntegrableOn (fun x : ℝ => (1 - x ^ ((-3:ℝ)/4)) / (1 - x)) (Ioo (0:ℝ) 1) := by
  have hr : IntegrableOn (fun x : ℝ => x ^ ((-3:ℝ)/4)) (Ioo (0:ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => (1 - x ^ ((-3:ℝ)/4)) / (1 - x)) (volume.restrict (Ioo (0:ℝ) 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have hc : ContinuousAt (fun y : ℝ => y ^ ((-3:ℝ)/4)) x :=
      Real.continuousAt_rpow_const x _ (Or.inl (ne_of_gt hx0))
    exact ((continuousAt_const.sub hc).div (continuousAt_const.sub continuousAt_id) hx1).continuousWithinAt
  refine hr.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs]
  exact abs_A_le x hx

lemma integral_A_le_four :
    |∫ x in Ioo (0:ℝ) 1, (1 - x ^ ((-3:ℝ)/4)) / (1 - x)| ≤ 4 := by
  have hr : IntegrableOn (fun x : ℝ => x ^ ((-3:ℝ)/4)) (Ioo (0:ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
  have h1 : |∫ x in Ioo (0:ℝ) 1, (1 - x ^ ((-3:ℝ)/4)) / (1 - x)|
      ≤ ∫ x in Ioo (0:ℝ) 1, |(1 - x ^ ((-3:ℝ)/4)) / (1 - x)| := by
    have := norm_integral_le_integral_norm
      (fun x : ℝ => (1 - x ^ ((-3:ℝ)/4)) / (1 - x))
      (μ := volume.restrict (Ioo (0:ℝ) 1))
    simpa [Real.norm_eq_abs, abs_div] using this
  have h2 : ∫ x in Ioo (0:ℝ) 1, |(1 - x ^ ((-3:ℝ)/4)) / (1 - x)| ≤ ∫ x in Ioo (0:ℝ) 1, x ^ ((-3:ℝ)/4) := by
    refine integral_mono_ae (integrableOn_A.abs) hr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact abs_A_le x hx
  have h3 : ∫ x in Ioo (0:ℝ) 1, x ^ ((-3:ℝ)/4) = 4 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ) < (-3:ℝ)/4))]
    norm_num
  linarith

end WeilCritLine

namespace WeilCritLine

lemma abs_B_le (t : ℝ) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    |x ^ ((-3:ℝ)/4) * (1 - Real.cos ((t / 2) * Real.log x)) / (1 - x)|
      ≤ (2 * |t| ^ ((1:ℝ)/8)) * (x ^ ((-7:ℝ)/8) * (1 - x) ^ ((-7:ℝ)/8)) := by
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have h1x : 0 < 1 - x := by linarith
  have hlog : |Real.log x| ≤ (1 - x) / x := by
    have hl0 : Real.log x ≤ 0 := Real.log_nonpos (le_of_lt hx0) (le_of_lt hx1)
    have h2 : -Real.log x = Real.log x⁻¹ := by rw [Real.log_inv]
    have h3 : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [abs_of_nonpos hl0, h2]
    calc Real.log x⁻¹ ≤ x⁻¹ - 1 := h3
      _ = (1 - x) / x := by field_simp
  have hx34 : 0 < x ^ ((-3:ℝ)/4) := Real.rpow_pos_of_pos hx0 _
  rw [abs_div, abs_mul, abs_of_pos hx34, abs_of_pos h1x]
  have hcos := abs_one_sub_cos_le_rpow ((t / 2) * Real.log x)
  have hpow_eq : |(t / 2) * Real.log x| ^ ((1:ℝ)/8) =
      |t / 2| ^ ((1:ℝ)/8) * |Real.log x| ^ ((1:ℝ)/8) := by
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hlogpow : |Real.log x| ^ ((1:ℝ)/8) ≤ ((1 - x) / x) ^ ((1:ℝ)/8) :=
    Real.rpow_le_rpow (abs_nonneg _) hlog (by norm_num)
  have hdiv : ((1 - x) / x) ^ ((1:ℝ)/8) = (1 - x) ^ ((1:ℝ)/8) / x ^ ((1:ℝ)/8) :=
    Real.div_rpow (le_of_lt h1x) (le_of_lt hx0) _
  have htx : |t / 2| ^ ((1:ℝ)/8) ≤ |t| ^ ((1:ℝ)/8) := by
    apply Real.rpow_le_rpow (abs_nonneg _) _ (by norm_num)
    rw [abs_div, abs_two]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    linarith [abs_nonneg t]
  have hxp : x ^ ((-3:ℝ)/4) * (x ^ ((1:ℝ)/8))⁻¹ = x ^ ((-7:ℝ)/8) := by
    rw [← Real.rpow_neg (le_of_lt hx0), ← Real.rpow_add hx0]; norm_num
  have h1xp : (1 - x) ^ ((1:ℝ)/8) * (1 - x)⁻¹ = (1 - x) ^ ((-7:ℝ)/8) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add h1x]; norm_num
  calc x ^ ((-3:ℝ)/4) * |1 - Real.cos ((t / 2) * Real.log x)| / (1 - x)
      ≤ x ^ ((-3:ℝ)/4) * (2 * |(t / 2) * Real.log x| ^ ((1:ℝ)/8)) / (1 - x) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt h1x)
        exact mul_le_mul_of_nonneg_left hcos (le_of_lt hx34)
    _ = x ^ ((-3:ℝ)/4) * (2 * (|t / 2| ^ ((1:ℝ)/8) * |Real.log x| ^ ((1:ℝ)/8))) / (1 - x) := by
        rw [hpow_eq]
    _ ≤ x ^ ((-3:ℝ)/4) * (2 * (|t| ^ ((1:ℝ)/8) * ((1 - x) / x) ^ ((1:ℝ)/8))) / (1 - x) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt h1x)
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hx34)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul htx hlogpow (Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg (abs_nonneg _) _)
    _ = (2 * |t| ^ ((1:ℝ)/8)) * (x ^ ((-7:ℝ)/8) * (1 - x) ^ ((-7:ℝ)/8)) := by
        rw [hdiv]
        rw [show x ^ ((-3:ℝ)/4) * (2 * (|t| ^ ((1:ℝ)/8) * ((1 - x) ^ ((1:ℝ)/8) / x ^ ((1:ℝ)/8)))) / (1 - x)
            = 2 * |t| ^ ((1:ℝ)/8) * (x ^ ((-3:ℝ)/4) * (x ^ ((1:ℝ)/8))⁻¹)
                * ((1 - x) ^ ((1:ℝ)/8) * (1 - x)⁻¹) by
              field_simp]
        rw [hxp, h1xp]
        ring

end WeilCritLine

namespace WeilCritLine

lemma digamma_re_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      |(Complex.digamma (1 / 4 + Complex.I * (t : ℂ) / 2)).re| ≤
        C * (1 + |t| ^ ((1 : ℝ) / 8)) := by
  set CB : ℝ := ∫ x in Ioo (0:ℝ) 1, x ^ ((-7:ℝ)/8) * (1 - x) ^ ((-7:ℝ)/8) with hCBdef
  have hCBnn : 0 ≤ CB := by
    rw [hCBdef]
    exact setIntegral_nonneg measurableSet_Ioo (fun x hx =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt hx.1) _) (Real.rpow_nonneg (by linarith [hx.2]) _))
  refine ⟨Real.eulerMascheroniConstant + 4 + 2 * CB + 1,
    by linarith [Real.one_half_lt_eulerMascheroniConstant, hCBnn], fun t => ?_⟩
  set s : ℂ := 1 / 4 + Complex.I * (t : ℂ) / 2 with hsdef
  have hsre : s.re = 1 / 4 := by simp [s]
  have hsim : s.im = t / 2 := by simp [s]
  have hsrepos : 0 < s.re := by rw [hsre]; norm_num
  have hdig := GaussProof.digamma_re_eq_integral (s := s) hsrepos
  set A : ℝ → ℝ := fun x => (1 - x ^ ((-3:ℝ)/4)) / (1 - x) with hAdef
  set B : ℝ → ℝ := fun x => x ^ ((-3:ℝ)/4) * (1 - Real.cos ((t / 2) * Real.log x)) / (1 - x) with hBdef
  have hF : ∀ x ∈ Ioo (0:ℝ) 1,
      (1 - x ^ (s.re - 1) * Real.cos (s.im * Real.log x)) / (1 - x) = A x + B x := by
    intro x hx
    rw [hAdef, hBdef]
    rw [hsre, hsim]
    rw [show (1 / 4 : ℝ) - 1 = (-3:ℝ)/4 by norm_num]
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    field_simp
    ring
  have hAint : IntegrableOn A (Ioo (0:ℝ) 1) := by
    rw [hAdef]; exact integrableOn_A
  have hBint : IntegrableOn B (Ioo (0:ℝ) 1) := by
    have hdom : IntegrableOn
        (fun x : ℝ => (2 * |t| ^ ((1:ℝ)/8)) * (x ^ ((-7:ℝ)/8) * (1 - x) ^ ((-7:ℝ)/8)))
        (Ioo (0:ℝ) 1) :=
      integrableOn_rpow_mul_one_sub.const_mul _
    have hmeas : AEStronglyMeasurable B (volume.restrict (Ioo (0:ℝ) 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      intro x hx
      have hx0 : 0 < x := hx.1
      have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
      have hc1 : ContinuousAt (fun y : ℝ => y ^ ((-3:ℝ)/4)) x :=
        Real.continuousAt_rpow_const x _ (Or.inl (ne_of_gt hx0))
      have hlogc : ContinuousAt (fun y : ℝ => Real.log y) x := Real.continuousAt_log (ne_of_gt hx0)
      have hcosc : ContinuousAt (fun y : ℝ => 1 - Real.cos ((t / 2) * Real.log y)) x := by
        exact continuousAt_const.sub (Real.continuous_cos.continuousAt.comp (continuousAt_const.mul hlogc))
      exact ((hc1.mul hcosc).div (continuousAt_const.sub continuousAt_id) hx1).continuousWithinAt
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs]
    exact abs_B_le t x hx
  have hIntF : ∫ x in Ioo (0:ℝ) 1, (1 - x ^ (s.re - 1) * Real.cos (s.im * Real.log x)) / (1 - x)
      = (∫ x in Ioo (0:ℝ) 1, A x) + ∫ x in Ioo (0:ℝ) 1, B x := by
    rw [setIntegral_congr_fun measurableSet_Ioo hF, integral_add hAint hBint]
  have hBbound : |∫ x in Ioo (0:ℝ) 1, B x| ≤ 2 * |t| ^ ((1:ℝ)/8) * CB := by
    have h1 : |∫ x in Ioo (0:ℝ) 1, B x| ≤ ∫ x in Ioo (0:ℝ) 1, |B x| := by
      have := norm_integral_le_integral_norm (fun x : ℝ => B x)
        (μ := volume.restrict (Ioo (0:ℝ) 1))
      simpa [Real.norm_eq_abs, abs_div] using this
    have h2 : ∫ x in Ioo (0:ℝ) 1, |B x| ≤
        ∫ x in Ioo (0:ℝ) 1, (2 * |t| ^ ((1:ℝ)/8)) * (x ^ ((-7:ℝ)/8) * (1 - x) ^ ((-7:ℝ)/8)) := by
      refine integral_mono_ae hBint.abs (integrableOn_rpow_mul_one_sub.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact abs_B_le t x hx
    have h3 : ∫ x in Ioo (0:ℝ) 1, (2 * |t| ^ ((1:ℝ)/8)) * (x ^ ((-7:ℝ)/8) * (1 - x) ^ ((-7:ℝ)/8))
        = 2 * |t| ^ ((1:ℝ)/8) * CB := by
      rw [hCBdef, integral_const_mul]
    linarith
  have hAbound : |∫ x in Ioo (0:ℝ) 1, A x| ≤ 4 := by
    rw [hAdef]; exact integral_A_le_four
  show |(Complex.digamma s).re| ≤ (Real.eulerMascheroniConstant + 4 + 2 * CB + 1) * (1 + |t| ^ ((1:ℝ)/8))
  rw [hdig, hIntF]
  have htri : |-(Real.eulerMascheroniConstant) +
      ((∫ x in Ioo (0:ℝ) 1, A x) + ∫ x in Ioo (0:ℝ) 1, B x)|
      ≤ Real.eulerMascheroniConstant + 4 + 2 * |t| ^ ((1:ℝ)/8) * CB := by
    have h1 : |-(Real.eulerMascheroniConstant) +
        ((∫ x in Ioo (0:ℝ) 1, A x) + ∫ x in Ioo (0:ℝ) 1, B x)|
        ≤ |-(Real.eulerMascheroniConstant)| +
          |(∫ x in Ioo (0:ℝ) 1, A x) + ∫ x in Ioo (0:ℝ) 1, B x| := abs_add_le _ _
    have h2 : |-(Real.eulerMascheroniConstant)| = Real.eulerMascheroniConstant := by
      rw [abs_neg, abs_of_nonneg (le_of_lt (by linarith [Real.one_half_lt_eulerMascheroniConstant]))]
    have h3 : |(∫ x in Ioo (0:ℝ) 1, A x) + ∫ x in Ioo (0:ℝ) 1, B x|
        ≤ |∫ x in Ioo (0:ℝ) 1, A x| + |∫ x in Ioo (0:ℝ) 1, B x| :=
          abs_add_le (∫ x in Ioo (0:ℝ) 1, A x) (∫ x in Ioo (0:ℝ) 1, B x)
    linarith [hBbound]
  have hpos : 0 ≤ |t| ^ ((1:ℝ)/8) := Real.rpow_nonneg (abs_nonneg t) _
  have hC2 : 0 ≤ 2 * CB := by linarith
  calc |-(Real.eulerMascheroniConstant) +
        ((∫ x in Ioo (0:ℝ) 1, A x) + ∫ x in Ioo (0:ℝ) 1, B x)|
      ≤ Real.eulerMascheroniConstant + 4 + 2 * |t| ^ ((1:ℝ)/8) * CB := htri
    _ ≤ (Real.eulerMascheroniConstant + 4 + 2 * CB + 1) * (1 + |t| ^ ((1:ℝ)/8)) := by
        nlinarith [Real.one_half_lt_eulerMascheroniConstant, hCBnn, hpos]

end WeilCritLine
