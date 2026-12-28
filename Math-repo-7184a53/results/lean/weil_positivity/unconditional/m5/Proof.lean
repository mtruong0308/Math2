import Base

open MeasureTheory Set Filter Real Complex Topology
open scoped intervalIntegral

noncomputable section

namespace GaussProof

lemma den_pos (u : ℝ) (hu : 0 < u) : 0 < 1 - Real.exp (-2 * u) := by
  have h1 : Real.exp (-2 * u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

lemma u_div_one_sub_exp_neg_two_le (u : ℝ) (hu : 0 < u) :
    u / (1 - Real.exp (-2 * u)) ≤ 16 * (1 + u) := by
  have hden : 0 < 1 - Real.exp (-2 * u) := den_pos u hu
  by_cases hle : u ≤ 1
  · have hlin : 1 + 2 * u ≤ Real.exp (2 * u) := by
      have := Real.add_one_le_exp (2 * u)
      linarith
    have hpos : 0 < Real.exp (-2 * u) := Real.exp_pos _
    have h2 : 2 * u * Real.exp (-2 * u) ≤ 1 - Real.exp (-2 * u) := by
      have hm := mul_le_mul_of_nonneg_right hlin hpos.le
      have he : Real.exp (2 * u) * Real.exp (-2 * u) = 1 := by
        rw [← Real.exp_add, show 2 * u + (-2 * u) = 0 by ring, Real.exp_zero]
      nlinarith [hm, he]
    have hdiv : u / (1 - Real.exp (-2 * u)) ≤ Real.exp (2 * u) / 2 := by
      rw [div_le_iff₀ hden]
      have h3 : (Real.exp (2 * u) / 2) * (2 * u * Real.exp (-2 * u)) ≤
          (Real.exp (2 * u) / 2) * (1 - Real.exp (-2 * u)) := by
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      have he2 : (Real.exp (2 * u) / 2) * (2 * u * Real.exp (-2 * u)) = u := by
        have he : Real.exp (2 * u) * Real.exp (-2 * u) = 1 := by
          rw [← Real.exp_add, show 2 * u + (-2 * u) = 0 by ring, Real.exp_zero]
        nlinarith [he]
      linarith
    have hexp_le : Real.exp (2 * u) ≤ 16 := by
      have h1 : Real.exp (2 * u) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp 2 ≤ 16 := by
        have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]
          norm_num
        have h4 := Real.exp_one_lt_three
        have h5 : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
        nlinarith
      linarith
    have hposu : 0 < 1 + u := by linarith
    nlinarith [hdiv, hexp_le, hposu]
  · have hu1 : 1 ≤ u := le_of_lt (not_le.mp hle)
    have hexpneg2 : Real.exp (-2) ≤ 1 / 2 := by
      have h3 : (3 : ℝ) ≤ Real.exp 2 := by
        have := Real.add_one_le_exp 2
        norm_num at this ⊢
        linarith
      have h4 : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
      calc Real.exp (-2) = 1 / Real.exp 2 := by rw [Real.exp_neg, one_div]
        _ ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
        _ ≤ 1 / 2 := by norm_num
    have hexp_le : Real.exp (-2 * u) ≤ 1 / 2 := by
      have h := Real.exp_le_exp.mpr (show -2 * u ≤ -2 by linarith)
      linarith
    have hden_ge : 1 / 2 ≤ 1 - Real.exp (-2 * u) := by linarith
    have : u / (1 - Real.exp (-2 * u)) ≤ u / (1 / 2) := by
      exact div_le_div_of_nonneg_left hu.le (by norm_num) hden_ge
    have hu' : u / (1 / 2) = 2 * u := by ring
    rw [hu'] at this
    nlinarith

lemma integrableOn_exp_neg_mul (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => Real.exp (-a * u)) (Set.Ioi 0) := by
  have := integrableOn_exp_mul_Ioi (a := -a) (by linarith) (0 : ℝ)
  simpa [neg_mul] using this

lemma integrableOn_u_mul_exp_neg_mul (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => u * Real.exp (-a * u)) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1 : ℝ)) (p := (1 : ℝ)) (b := a)
    (by norm_num) zero_lt_one ha
  simpa using h

lemma integrableOn_u_mul_exp_div (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => u * Real.exp (-a * u) / (1 - Real.exp (-2 * u))) (Set.Ioi 0) := by
  let bound : ℝ → ℝ := fun u => 16 * (Real.exp (-a * u) + u * Real.exp (-a * u))
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) := by
    have h1 := integrableOn_exp_neg_mul a ha
    have h2 := integrableOn_u_mul_exp_neg_mul a ha
    simpa [bound, add_mul] using (h1.add h2).const_mul 16
  have hmeas : AEStronglyMeasurable (fun u : ℝ => u * Real.exp (-a * u) / (1 - Real.exp (-2 * u)))
      (volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u hu
    have hden : 1 - Real.exp (-2 * u) ≠ 0 := ne_of_gt (den_pos u hu)
    exact (continuousAt_id.mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt)).div
      ((continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt)
      hden |>.continuousWithinAt
  refine Integrable.mono' hbound_int hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hden : 0 < 1 - Real.exp (-2 * u) := den_pos u hu
  have hle := u_div_one_sub_exp_neg_two_le u hu
  have hexp : 0 ≤ Real.exp (-a * u) := (Real.exp_pos _).le
  have hnonneg : 0 ≤ u * Real.exp (-a * u) / (1 - Real.exp (-2 * u)) :=
    div_nonneg (mul_nonneg hu.le hexp) hden.le
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  calc u * Real.exp (-a * u) / (1 - Real.exp (-2 * u))
      = (u / (1 - Real.exp (-2 * u))) * Real.exp (-a * u) := by ring
    _ ≤ (16 * (1 + u)) * Real.exp (-a * u) := by
        exact mul_le_mul_of_nonneg_right hle hexp
    _ = bound u := by simp [bound]; ring

open Complex

/-- Complex integrand for the Gauss representation, in the `u = 2x` variable. -/
noncomputable def Kc (z : ℂ) (u : ℝ) : ℂ :=
  2 * (Complex.exp ((-2 : ℂ) * (u : ℂ)) - Complex.exp ((-2 : ℂ) * z * (u : ℂ))) /
    (1 - Complex.exp ((-2 : ℂ) * (u : ℂ)))

/-- Complex version of the Gauss integral. -/
noncomputable def Fc (z : ℂ) : ℂ := ∫ u in Set.Ioi (0 : ℝ), Kc z u

/-- Real integrand for the Gauss representation. -/
noncomputable def Kr (x u : ℝ) : ℝ :=
  2 * (Real.exp (-2 * u) - Real.exp (-2 * x * u)) / (1 - Real.exp (-2 * u))

/-- Real version of the Gauss integral. -/
noncomputable def Fr (x : ℝ) : ℝ := ∫ u in Set.Ioi (0 : ℝ), Kr x u

lemma exp_sub_exp_bound (z : ℂ) (hz : 0 < z.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 < u →
      ‖Complex.exp ((-2 : ℂ) * (u : ℂ)) - Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖ ≤
        C * (u * Real.exp (-2 * min 1 z.re * u)) := by
  let δ : ℝ := min 1 z.re
  have hδ : 0 < δ := lt_min zero_lt_one hz
  refine ⟨4 * (‖z‖ + 1), by positivity, ?_⟩
  intro u hu
  let w : ℂ := (-2 : ℂ) * (u : ℂ) * (z - 1)
  have hw : (-2 : ℂ) * z * (u : ℂ) = (-2 : ℂ) * (u : ℂ) + w := by
    simp only [w]; ring
  have hdiff : Complex.exp ((-2 : ℂ) * (u : ℂ)) - Complex.exp ((-2 : ℂ) * z * (u : ℂ)) =
      Complex.exp ((-2 : ℂ) * (u : ℂ)) * (1 - Complex.exp w) := by
    rw [hw, Complex.exp_add]; ring
  have hnorm_exp : ‖Complex.exp ((-2 : ℂ) * (u : ℂ))‖ = Real.exp (-2 * u) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re]
  have hnorm_exp_z : ‖Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖ = Real.exp (-2 * z.re * u) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  by_cases hcase : ‖w‖ ≤ 1
  · rw [hdiff, norm_mul, hnorm_exp]
    have h1 : ‖Complex.exp w - 1‖ ≤ 2 * ‖w‖ := Complex.norm_exp_sub_one_le hcase
    have h2 : ‖1 - Complex.exp w‖ ≤ 2 * ‖w‖ := by
      rw [show (1 : ℂ) - Complex.exp w = -(Complex.exp w - 1) by ring, norm_neg]
      exact h1
    have hwle : ‖w‖ = 2 * u * ‖z - 1‖ := by
      simp [w, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
    have hz1 : ‖z - 1‖ ≤ ‖z‖ + 1 := by
      calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le z 1
        _ = ‖z‖ + 1 := by simp
    have hle1 : Real.exp (-2 * u) ≤ Real.exp (-2 * δ * u) := by
      apply Real.exp_le_exp.mpr
      have hδ1 : δ ≤ 1 := min_le_left _ _
      nlinarith
    calc Real.exp (-2 * u) * ‖1 - Complex.exp w‖
        ≤ Real.exp (-2 * u) * (2 * ‖w‖) := by
          exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = Real.exp (-2 * u) * (4 * u * ‖z - 1‖) := by rw [hwle]; ring
      _ ≤ Real.exp (-2 * δ * u) * (4 * u * (‖z‖ + 1)) := by
          have hnonneg : 0 ≤ 4 * u * ‖z - 1‖ := by positivity
          have h := mul_le_mul hle1 (mul_le_mul_of_nonneg_left hz1 (by positivity)) hnonneg
            (Real.exp_pos (-2 * δ * u)).le
          ring_nf at h ⊢
          exact h
      _ = 4 * (‖z‖ + 1) * (u * Real.exp (-2 * δ * u)) := by ring
  · have hcase' : 1 < ‖w‖ := lt_of_not_ge hcase
    have h1 : ‖Complex.exp ((-2 : ℂ) * (u : ℂ)) - Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖ ≤
        Real.exp (-2 * u) + Real.exp (-2 * z.re * u) := by
      calc ‖Complex.exp ((-2 : ℂ) * (u : ℂ)) - Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖
          ≤ ‖Complex.exp ((-2 : ℂ) * (u : ℂ))‖ + ‖Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖ :=
            norm_sub_le _ _
        _ = Real.exp (-2 * u) + Real.exp (-2 * z.re * u) := by rw [hnorm_exp, hnorm_exp_z]
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδz : δ ≤ z.re := min_le_right _ _
    have he1 : Real.exp (-2 * u) ≤ Real.exp (-2 * δ * u) := by
      apply Real.exp_le_exp.mpr; nlinarith
    have he2 : Real.exp (-2 * z.re * u) ≤ Real.exp (-2 * δ * u) := by
      apply Real.exp_le_exp.mpr; nlinarith
    have hwgt : 1 < 2 * u * ‖z - 1‖ := by
      have h := hcase'
      simp [w, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu] at h
      exact h
    have hz1 : ‖z - 1‖ ≤ ‖z‖ + 1 := by
      calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le z 1
        _ = ‖z‖ + 1 := by simp
    have huple : 2 ≤ 4 * u * (‖z‖ + 1) := by
      have : 2 * u * ‖z - 1‖ ≤ 2 * u * (‖z‖ + 1) := by
        exact mul_le_mul_of_nonneg_left hz1 (by positivity)
      nlinarith
    calc ‖Complex.exp ((-2 : ℂ) * (u : ℂ)) - Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖
        ≤ Real.exp (-2 * u) + Real.exp (-2 * z.re * u) := h1
      _ ≤ 2 * Real.exp (-2 * δ * u) := by linarith
      _ ≤ (4 * u * (‖z‖ + 1)) * Real.exp (-2 * δ * u) := by
          exact mul_le_mul_of_nonneg_right huple (Real.exp_pos _).le
      _ = 4 * (‖z‖ + 1) * (u * Real.exp (-2 * δ * u)) := by ring

lemma integrableOn_Kc (z : ℂ) (hz : 0 < z.re) :
    IntegrableOn (Kc z) (Set.Ioi (0 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := exp_sub_exp_bound z hz
  let a : ℝ := 2 * min 1 z.re
  have ha : 0 < a := by
    have := lt_min zero_lt_one hz
    positivity
  have hbase := integrableOn_u_mul_exp_div a ha
  have hbound_int : IntegrableOn (fun u : ℝ => (2 * C) * (u * Real.exp (-a * u) / (1 - Real.exp (-2 * u))))
      (Set.Ioi 0) := hbase.const_mul (2 * C)
  have hmeas : AEStronglyMeasurable (Kc z) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u hu
    have hden : 1 - Complex.exp ((-2 : ℂ) * (u : ℂ)) ≠ 0 := by
      have hreal : Complex.exp ((-2 : ℂ) * (u : ℂ)) = (Real.exp (-2 * u) : ℂ) := by
        rw [show (-2 : ℂ) * (u : ℂ) = ↑(-2 * u) by push_cast; ring]
        exact (Complex.ofReal_exp (-2 * u)).symm
      rw [hreal]
      have hpos : (1 - Real.exp (-2 * u) : ℝ) ≠ 0 := ne_of_gt (den_pos u hu)
      exact_mod_cast hpos
    have h1 : ContinuousAt (fun u : ℝ => Complex.exp ((-2 : ℂ) * (u : ℂ))) u := by fun_prop
    have h2 : ContinuousAt (fun u : ℝ => Complex.exp ((-2 : ℂ) * z * (u : ℂ))) u := by fun_prop
    exact ((continuousAt_const.mul (h1.sub h2)).div
      ((continuousAt_const.sub h1)) hden).continuousWithinAt
  refine Integrable.mono' hbound_int hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hden : 0 < 1 - Real.exp (-2 * u) := den_pos u hu
  have hdenC : ‖1 - Complex.exp ((-2 : ℂ) * (u : ℂ))‖ = 1 - Real.exp (-2 * u) := by
    have hreal : Complex.exp ((-2 : ℂ) * (u : ℂ)) = (Real.exp (-2 * u) : ℂ) := by
      rw [show (-2 : ℂ) * (u : ℂ) = ↑(-2 * u) by norm_num]
      exact (Complex.ofReal_exp (-2 * u)).symm
    rw [hreal, show (1 : ℂ) - ↑(Real.exp (-2 * u)) = ↑(1 - Real.exp (-2 * u)) by norm_num]
    exact Complex.norm_of_nonneg hden.le
  have hbd := hC u hu
  have hnormK : ‖Kc z u‖ =
      2 * ‖Complex.exp ((-2 : ℂ) * (u : ℂ)) - Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖ /
        (1 - Real.exp (-2 * u)) := by
    simp only [Kc, norm_div, norm_mul, Complex.norm_ofNat, hdenC]
  rw [hnormK]
  have hnum := mul_le_mul_of_nonneg_left hbd (show (0:ℝ) ≤ 2 by norm_num)
  have : 2 * (C * (u * Real.exp (-2 * min 1 z.re * u))) / (1 - Real.exp (-2 * u)) =
      2 * C * (u * Real.exp (-a * u) / (1 - Real.exp (-2 * u))) := by
    simp only [a]; ring
  rw [← this]
  exact div_le_div_of_nonneg_right hnum hden.le

lemma Kc_ofReal (x : ℝ) (u : ℝ) :
    Kc (x : ℂ) u = (Kr x u : ℂ) := by
  simp only [Kc, Kr]
  have h1 : Complex.exp ((-2 : ℂ) * (u : ℂ)) = (Real.exp (-2 * u) : ℂ) := by
    rw [show (-2 : ℂ) * (u : ℂ) = ↑(-2 * u) by norm_num]
    exact (Complex.ofReal_exp (-2 * u)).symm
  have h2 : Complex.exp ((-2 : ℂ) * (x : ℂ) * (u : ℂ)) = (Real.exp (-2 * x * u) : ℂ) := by
    rw [show (-2 : ℂ) * (x : ℂ) * (u : ℂ) = ↑(-2 * x * u) by push_cast; ring]
    exact (Complex.ofReal_exp (-2 * x * u)).symm
  rw [h1, h2]
  push_cast
  ring

lemma integrableOn_Kr (x : ℝ) (hx : 0 < x) :
    IntegrableOn (Kr x) (Set.Ioi (0 : ℝ)) := by
  have hC := integrableOn_Kc (x : ℂ) (by simpa using hx)
  have hre : IntegrableOn (fun u : ℝ => (Kc (x : ℂ) u).re) (Set.Ioi 0) :=
    Complex.reCLM.integrable_comp hC
  refine hre.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Kc_ofReal]
  simp

/-- The derivative of `Kc z u` with respect to `z`. -/
noncomputable def KcD (z : ℂ) (u : ℝ) : ℂ :=
  4 * (u : ℂ) * Complex.exp ((-2 : ℂ) * z * (u : ℂ)) /
    (1 - Complex.exp ((-2 : ℂ) * (u : ℂ)))

lemma exp_neg_two_mul_ofReal (u : ℝ) :
    Complex.exp ((-2 : ℂ) * (u : ℂ)) = (Real.exp (-2 * u) : ℂ) := by
  rw [show (-2 : ℂ) * (u : ℂ) = ↑(-2 * u) by push_cast; ring]
  exact (Complex.ofReal_exp (-2 * u)).symm

lemma norm_one_sub_exp_neg_two_mul (u : ℝ) (hu : 0 < u) :
    ‖1 - Complex.exp ((-2 : ℂ) * (u : ℂ))‖ = 1 - Real.exp (-2 * u) := by
  rw [exp_neg_two_mul_ofReal,
    show (1 : ℂ) - ↑(Real.exp (-2 * u)) = ↑(1 - Real.exp (-2 * u)) by push_cast; ring]
  exact Complex.norm_of_nonneg (den_pos u hu).le

lemma ne_one_sub_exp_neg_two_mul (u : ℝ) (hu : 0 < u) :
    1 - Complex.exp ((-2 : ℂ) * (u : ℂ)) ≠ 0 := by
  rw [exp_neg_two_mul_ofReal]
  have hpos : (1 - Real.exp (-2 * u) : ℝ) ≠ 0 := ne_of_gt (den_pos u hu)
  exact_mod_cast hpos

lemma norm_exp_neg_two_mul (z : ℂ) (u : ℝ) :
    ‖Complex.exp ((-2 : ℂ) * z * (u : ℂ))‖ = Real.exp (-2 * z.re * u) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

lemma KcD_continuousOn (z : ℂ) :
    ContinuousOn (KcD z) (Set.Ioi (0 : ℝ)) := by
  have hcont1 : Continuous (fun u : ℝ => (u : ℂ)) := Complex.continuous_ofReal
  have hcont2 : Continuous (fun u : ℝ => Complex.exp ((-2 : ℂ) * (u : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul hcont1)
  have hcont3 : Continuous (fun u : ℝ => Complex.exp ((-2 : ℂ) * z * (u : ℂ))) :=
    Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul hcont1)
  refine ContinuousOn.div ?_ ?_ ?_
  · exact ((continuous_const.mul hcont1).mul hcont3).continuousOn
  · exact (continuous_const.sub hcont2).continuousOn
  · intro u hu
    exact ne_one_sub_exp_neg_two_mul u hu

lemma Kc_hasDerivAt (z : ℂ) (u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun w : ℂ => Kc w u) (KcD z u) z := by
  have hden : 1 - Complex.exp ((-2 : ℂ) * (u : ℂ)) ≠ 0 := ne_one_sub_exp_neg_two_mul u hu
  have hlin : HasDerivAt (fun w : ℂ => (-2 : ℂ) * w * (u : ℂ)) ((-2 : ℂ) * (u : ℂ)) z := by
    have h := ((hasDerivAt_id z).const_mul (-2 : ℂ)).mul_const (u : ℂ)
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have hexp : HasDerivAt (fun w : ℂ => Complex.exp ((-2 : ℂ) * w * (u : ℂ)))
      (((-2 : ℂ) * (u : ℂ)) * Complex.exp ((-2 : ℂ) * z * (u : ℂ))) z := by
    simpa [mul_comm] using hlin.cexp
  have hconst : HasDerivAt (fun _ : ℂ => Complex.exp ((-2 : ℂ) * (u : ℂ))) 0 z :=
    hasDerivAt_const _ _
  have hnum := hconst.sub hexp
  have hnum2 := hnum.const_mul (2 : ℂ)
  have hdiv := hnum2.div_const (1 - Complex.exp ((-2 : ℂ) * (u : ℂ)))
  have hdiv' : HasDerivAt
      (fun x : ℂ => 2 * (Complex.exp ((-2 : ℂ) * (u : ℂ)) - Complex.exp ((-2 : ℂ) * x * (u : ℂ))) /
        (1 - Complex.exp ((-2 : ℂ) * (u : ℂ))))
      (2 * (0 - (-2 : ℂ) * (u : ℂ) * Complex.exp ((-2 : ℂ) * z * (u : ℂ))) /
        (1 - Complex.exp ((-2 : ℂ) * (u : ℂ)))) z := by
    simpa using hdiv
  have hK : (fun w : ℂ => Kc w u) =
      fun x : ℂ => 2 * (Complex.exp ((-2 : ℂ) * (u : ℂ)) - Complex.exp ((-2 : ℂ) * x * (u : ℂ))) /
        (1 - Complex.exp ((-2 : ℂ) * (u : ℂ))) := by
    ext x; rfl
  rw [hK]
  refine hdiv'.congr_deriv ?_
  simp only [KcD]
  ring

lemma integrableOn_KcD (z : ℂ) (hz : 0 < z.re) :
    IntegrableOn (KcD z) (Set.Ioi (0 : ℝ)) := by
  have hbase := integrableOn_u_mul_exp_div z.re hz
  have hbound_int : IntegrableOn (fun u : ℝ =>
      (4 : ℝ) * (u * Real.exp (-z.re * u) / (1 - Real.exp (-2 * u)))) (Set.Ioi 0) :=
    hbase.const_mul 4
  have hmeas : AEStronglyMeasurable (KcD z) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (KcD_continuousOn z).aestronglyMeasurable measurableSet_Ioi
  refine Integrable.mono' hbound_int hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  have hden : 0 < 1 - Real.exp (-2 * u) := den_pos u hu0
  have hdenC := norm_one_sub_exp_neg_two_mul u hu0
  have hnormexp := norm_exp_neg_two_mul z u
  have hnormK : ‖KcD z u‖ =
      4 * u * Real.exp (-2 * z.re * u) / (1 - Real.exp (-2 * u)) := by
    simp only [KcD, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hu0, hdenC, hnormexp]
  rw [hnormK]
  have hyp : Real.exp (-2 * z.re * u) ≤ Real.exp (-z.re * u) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_pos hz hu0]
  have hdivle : Real.exp (-2 * z.re * u) / (1 - Real.exp (-2 * u)) ≤
      Real.exp (-z.re * u) / (1 - Real.exp (-2 * u)) :=
    div_le_div_of_nonneg_right hyp hden.le
  calc 4 * u * Real.exp (-2 * z.re * u) / (1 - Real.exp (-2 * u))
      = 4 * (u * (Real.exp (-2 * z.re * u) / (1 - Real.exp (-2 * u)))) := by ring
    _ ≤ 4 * (u * (Real.exp (-z.re * u) / (1 - Real.exp (-2 * u)))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdivle hu0.le) (by norm_num)
    _ = 4 * (u * Real.exp (-z.re * u) / (1 - Real.exp (-2 * u))) := by ring

lemma Fc_hasDerivAt (z : ℂ) (hz : 0 < z.re) :
    HasDerivAt Fc (∫ u in Set.Ioi (0 : ℝ), KcD z u) z := by
  let s : Set ℂ := {w : ℂ | z.re / 2 < w.re}
  have hs_open : IsOpen s := isOpen_lt continuous_const continuous_re
  have hs_mem : s ∈ 𝓝 z := hs_open.mem_nhds (by simp [s]; linarith)
  have hF_meas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (Kc w) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards [hs_mem] with w hw
    have hwr : 0 < w.re := by simp [s] at hw; linarith
    exact (integrableOn_Kc w hwr).aestronglyMeasurable
  have hF_int : Integrable (Kc z) (volume.restrict (Set.Ioi (0 : ℝ))) := integrableOn_Kc z hz
  have hF'_meas : AEStronglyMeasurable (KcD z) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (integrableOn_KcD z hz).aestronglyMeasurable
  let bound : ℝ → ℝ := fun u => 4 * (u * Real.exp (-z.re * u) / (1 - Real.exp (-2 * u)))
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (integrableOn_u_mul_exp_div z.re hz).const_mul 4
  have h_bound : ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ w ∈ s, ‖KcD w u‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu w hw
    have hu0 : 0 < u := hu
    have hden : 0 < 1 - Real.exp (-2 * u) := den_pos u hu0
    have hdenC := norm_one_sub_exp_neg_two_mul u hu0
    have hnormexp := norm_exp_neg_two_mul w u
    have hwr : z.re / 2 < w.re := hw
    have hnormK : ‖KcD w u‖ =
        4 * u * Real.exp (-2 * w.re * u) / (1 - Real.exp (-2 * u)) := by
      simp only [KcD, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hu0, hdenC, hnormexp]
    rw [hnormK]
    have h2 : z.re < 2 * w.re := by linarith
    have h3 : z.re * u < 2 * w.re * u := mul_lt_mul_of_pos_right h2 hu0
    have hyp : Real.exp (-2 * w.re * u) ≤ Real.exp (-z.re * u) := by
      apply Real.exp_le_exp.mpr
      linarith
    have hdivle : Real.exp (-2 * w.re * u) / (1 - Real.exp (-2 * u)) ≤
        Real.exp (-z.re * u) / (1 - Real.exp (-2 * u)) :=
      div_le_div_of_nonneg_right hyp hden.le
    simp only [bound]
    calc 4 * u * Real.exp (-2 * w.re * u) / (1 - Real.exp (-2 * u))
        = 4 * (u * (Real.exp (-2 * w.re * u) / (1 - Real.exp (-2 * u)))) := by ring
      _ ≤ 4 * (u * (Real.exp (-z.re * u) / (1 - Real.exp (-2 * u)))) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdivle hu0.le) (by norm_num)
      _ = 4 * (u * Real.exp (-z.re * u) / (1 - Real.exp (-2 * u))) := by ring
  have h_diff : ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ w ∈ s, HasDerivAt (fun w : ℂ => Kc w u) (KcD w u) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu w hw
    exact Kc_hasDerivAt w u hu
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (u : ℝ) => Kc w u) (F' := fun (w : ℂ) (u : ℝ) => KcD w u)
    (μ := volume.restrict (Set.Ioi (0 : ℝ))) (bound := bound)
    hs_mem hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2

lemma Fc_ofReal (x : ℝ) : Fc (x : ℂ) = (Fr x : ℂ) := by
  rw [Fc, Fr]
  have h : (fun u : ℝ => Kc (x : ℂ) u) = fun u : ℝ => (Kr x u : ℂ) := by
    ext u
    exact Kc_ofReal x u
  rw [h]
  exact integral_ofReal (μ := volume.restrict (Set.Ioi (0 : ℝ))) (𝕜 := ℂ) (f := Kr x)

lemma Fr_hasDerivAt (x : ℝ) (hx : 0 < x) :
    HasDerivAt Fr (deriv Fc (x : ℂ)).re x := by
  have hFcd : DifferentiableAt ℂ Fc (x : ℂ) :=
    (Fc_hasDerivAt (x : ℂ) (by simpa using hx)).differentiableAt
  have h := (hFcd.hasDerivAt).real_of_complex
  have hfun : (fun y : ℝ => (Fc (y : ℂ)).re) = Fr := by
    ext y
    rw [Fc_ofReal]
    simp
  simpa [hfun] using h

lemma Fr_continuousOn : ContinuousOn Fr (Set.Ioi (0 : ℝ)) := by
  intro x hx
  exact (Fr_hasDerivAt x hx).continuousAt.continuousWithinAt

lemma integral_exp_neg_two_mul (x : ℝ) (hx : 0 < x) :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-2 * x * u) = 1 / (2 * x) := by
  have h := integral_exp_mul_Ioi (a := -2 * x) (by linarith) (0 : ℝ)
  have h' : ∫ u in Set.Ioi (0 : ℝ), Real.exp ((-2 * x) * u) = 1 / (2 * x) := by
    rw [h]
    simp only [mul_zero, Real.exp_zero]
    field_simp
  simpa [mul_assoc, neg_mul] using h'

lemma Fr_add_one_sub (x : ℝ) (hx : 0 < x) : Fr (x + 1) - Fr x = 1 / x := by
  have hint1 : IntegrableOn (Kr (x + 1)) (Set.Ioi (0 : ℝ)) := integrableOn_Kr (x + 1) (by linarith)
  have hint0 : IntegrableOn (Kr x) (Set.Ioi (0 : ℝ)) := integrableOn_Kr x hx
  have h1 : Fr (x + 1) - Fr x = ∫ u in Set.Ioi (0 : ℝ), (Kr (x + 1) u - Kr x u) := by
    rw [Fr, Fr, ← integral_sub hint1 hint0]
  have hcongr : (fun u : ℝ => Kr (x + 1) u - Kr x u) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun u : ℝ => 2 * Real.exp (-2 * x * u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    have hden : 1 - Real.exp (-2 * u) ≠ 0 := ne_of_gt (den_pos u hu0)
    have hexp : Real.exp (-2 * (x + 1) * u) = Real.exp (-2 * x * u) * Real.exp (-2 * u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hstep : Kr (x + 1) u - Kr x u =
        (2 * (Real.exp (-2 * u) - Real.exp (-2 * x * u) * Real.exp (-2 * u)) -
            2 * (Real.exp (-2 * u) - Real.exp (-2 * x * u))) / (1 - Real.exp (-2 * u)) := by
      simp only [Kr, hexp]
      rw [sub_div]
    have hnum : (2 * (Real.exp (-2 * u) - Real.exp (-2 * x * u) * Real.exp (-2 * u)) -
        2 * (Real.exp (-2 * u) - Real.exp (-2 * x * u))) =
        2 * Real.exp (-2 * x * u) * (1 - Real.exp (-2 * u)) := by ring
    rw [hstep, hnum, mul_div_assoc, div_self hden, mul_one]
  calc Fr (x + 1) - Fr x
      = ∫ u in Set.Ioi (0 : ℝ), (Kr (x + 1) u - Kr x u) := h1
    _ = ∫ u in Set.Ioi (0 : ℝ), 2 * Real.exp (-2 * x * u) := integral_congr_ae hcongr
    _ = 2 * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-2 * x * u) := integral_const_mul _ _
    _ = 2 * (1 / (2 * x)) := by rw [integral_exp_neg_two_mul x hx]
    _ = 1 / x := by field_simp

lemma Fr_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : Fr x ≤ Fr y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hy : 0 < y := lt_trans hx hlt
    have hintx : IntegrableOn (Kr x) (Set.Ioi (0 : ℝ)) := integrableOn_Kr x hx
    have hinty : IntegrableOn (Kr y) (Set.Ioi (0 : ℝ)) := integrableOn_Kr y hy
    have hsub : Fr y - Fr x = ∫ u in Set.Ioi (0 : ℝ), (Kr y u - Kr x u) := by
      rw [Fr, Fr, ← integral_sub hinty hintx]
    have hnonneg : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), (Kr y u - Kr x u) := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      have hden : 0 < 1 - Real.exp (-2 * u) := den_pos u hu0
      have hexp : Real.exp (-2 * y * u) ≤ Real.exp (-2 * x * u) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      have heq : Kr y u - Kr x u =
          2 * (Real.exp (-2 * x * u) - Real.exp (-2 * y * u)) / (1 - Real.exp (-2 * u)) := by
        simp only [Kr]
        field_simp [ne_of_gt hden]
        ring
      rw [heq]
      exact div_nonneg (mul_nonneg (by norm_num) (by linarith)) hden.le
    linarith

lemma Fr_intervalIntegrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable Fr volume a b := by
  have hsub : uIcc a b ⊆ Set.Ioi (0 : ℝ) := by
    intro x hx
    rw [uIcc] at hx
    exact lt_of_lt_of_le (lt_min ha hb) hx.1
  exact (Fr_continuousOn.mono hsub).intervalIntegrable

noncomputable def G (x : ℝ) : ℝ := ∫ t in (1 : ℝ)..x, Fr t

noncomputable def C0 : ℝ := ∫ t in (1 : ℝ)..2, Fr t

lemma G_hasDerivAt (x : ℝ) (hx : 0 < x) : HasDerivAt G (Fr x) x := by
  have hint : IntervalIntegrable Fr volume (1 : ℝ) x := Fr_intervalIntegrable zero_lt_one hx
  have hcont : ContinuousAt Fr x := Fr_continuousOn.continuousAt (isOpen_Ioi.mem_nhds hx)
  have hsm : StronglyMeasurableAtFilter Fr (𝓝 x) volume :=
    ContinuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioi Fr_continuousOn x hx
  exact intervalIntegral.integral_hasDerivAt_right hint hsm hcont

noncomputable def H (x : ℝ) : ℝ := C0 * (1 - x) + G x

lemma H_hasDerivAt (x : ℝ) (hx : 0 < x) : HasDerivAt H (Fr x - C0) x := by
  have hlin : HasDerivAt (fun x : ℝ => C0 * (1 - x)) (-C0) x := by
    have h0 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1) x := (hasDerivAt_id x).const_sub (1 : ℝ)
    have h1 : HasDerivAt (fun x : ℝ => C0 * (1 - x)) (C0 * (-1)) x := h0.const_mul C0
    have h2 : C0 * (-1) = -C0 := by ring
    rwa [h2] at h1
  have h := hlin.add (G_hasDerivAt x hx)
  have h' : HasDerivAt (fun x : ℝ => C0 * (1 - x) + G x) (Fr x - C0) x := by
    refine h.congr_deriv ?_
    ring
  change HasDerivAt (fun x : ℝ => C0 * (1 - x) + G x) (Fr x - C0) x
  exact h'

noncomputable def Qfun (x : ℝ) : ℝ := ∫ t in x..(x + 1), Fr t

lemma Qfun_eq_G_sub (x : ℝ) (hx : 0 < x) : Qfun x = G (x + 1) - G x := by
  rw [Qfun, G, G]
  have h1 : IntervalIntegrable Fr volume (1 : ℝ) (x + 1) :=
    Fr_intervalIntegrable zero_lt_one (by linarith)
  have h2 : IntervalIntegrable Fr volume (1 : ℝ) x := Fr_intervalIntegrable zero_lt_one hx
  exact (intervalIntegral.integral_interval_sub_left h1 h2).symm

lemma Qfun_hasDerivAt (x : ℝ) (hx : 0 < x) : HasDerivAt Qfun (Fr (x + 1) - Fr x) x := by
  have hG1 : HasDerivAt (fun y : ℝ => G (y + 1)) (Fr (x + 1)) x := by
    have hcomp := (G_hasDerivAt (x + 1) (by linarith)).comp x
      ((hasDerivAt_id x).add_const (1 : ℝ))
    simpa [Function.comp_def] using hcomp
  have h := hG1.sub (G_hasDerivAt x hx)
  have heq : Qfun =ᶠ[𝓝 x] fun y : ℝ => G (y + 1) - G y := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact Qfun_eq_G_sub y hy
  exact h.congr_of_eventuallyEq heq

lemma Qfun_eq_C0_add_log (x : ℝ) (hx : 0 < x) : Qfun x = C0 + Real.log x := by
  let R : ℝ → ℝ := fun y => Qfun y - Real.log y - C0
  have hQderiv : ∀ y : ℝ, 0 < y → HasDerivAt Qfun (1 / y) y := by
    intro y hy
    exact (Qfun_hasDerivAt y hy).congr_deriv (Fr_add_one_sub y hy)
  have hRdiff : DifferentiableOn ℝ R (Set.Ioi (0 : ℝ)) := by
    intro y hy
    have hy0 : 0 < y := hy
    have hlog : HasDerivAt Real.log (1 / y) y := by simpa [one_div] using Real.hasDerivAt_log (ne_of_gt hy0)
    exact ((hQderiv y hy0).sub hlog).sub_const C0 |>.differentiableAt.differentiableWithinAt
  have hRderiv : Set.EqOn (deriv R) 0 (Set.Ioi (0 : ℝ)) := by
    intro y hy
    have hy0 : 0 < y := hy
    have hlog : HasDerivAt Real.log (1 / y) y := by simpa [one_div] using Real.hasDerivAt_log (ne_of_gt hy0)
    have h := (hQderiv y hy0).sub hlog |>.sub_const C0
    have h' : deriv R y = 0 := by
      simpa [R] using h.deriv
    exact h'
  have hconst := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hRdiff hRderiv
    (x := x) hx (y := 1) (by norm_num)
  have hR1 : R 1 = 0 := by
    simp only [R, Qfun]
    norm_num
    simp [C0]
  rw [hR1] at hconst
  simp only [R] at hconst
  linarith

noncomputable def K2 (x : ℝ) : ℝ := Real.exp (H x)

lemma K2_add_one {y : ℝ} (hy : 0 < y) : K2 (y + 1) = y * K2 y := by
  have hQ := Qfun_eq_C0_add_log y hy
  have hsplit : (∫ t in (1 : ℝ)..(y + 1), Fr t) =
      (∫ t in (1 : ℝ)..y, Fr t) + ∫ t in y..(y + 1), Fr t := by
    have h1 : IntervalIntegrable Fr volume (1 : ℝ) y := Fr_intervalIntegrable zero_lt_one hy
    have h2 : IntervalIntegrable Fr volume y (y + 1) := Fr_intervalIntegrable hy (by linarith)
    exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have hH : H (y + 1) = H y + Real.log y := by
    simp only [H, G]
    rw [hsplit]
    simp only [Qfun] at hQ
    linarith
  simp only [K2, hH, Real.exp_add, Real.exp_log hy]
  ring

lemma K2_pos {y : ℝ} (_hy : 0 < y) : 0 < K2 y := Real.exp_pos _

lemma K2_one : K2 1 = 1 := by
  simp [K2, H, G]

lemma H_convexOn : ConvexOn ℝ (Set.Ioi (0 : ℝ)) H := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi (0 : ℝ)) ?_ ?_ ?_
  · intro x hx
    exact (H_hasDerivAt x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro x hx
    exact (H_hasDerivAt x hx).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Ioi] at hx hy
    rw [(H_hasDerivAt x hx).deriv, (H_hasDerivAt y hy).deriv]
    exact sub_le_sub_right (Fr_mono hx hxy) C0

lemma K2_eq_Gamma : Set.EqOn K2 Real.Gamma (Set.Ioi (0 : ℝ)) := by
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (Real.log ∘ K2) := by
    refine H_convexOn.congr ?_
    intro x hx
    simp [K2, Real.log_exp]
  exact Real.eq_Gamma_of_log_convex hconv (fun {y} hy => K2_add_one hy)
    (fun {y} hy => K2_pos hy) K2_one

lemma deriv_Gamma_div_eq_Fr_sub_C0 (x : ℝ) (hx : 0 < x) :
    deriv Real.Gamma x / Real.Gamma x = Fr x - C0 := by
  have hxmem : x ∈ Set.Ioi (0 : ℝ) := hx
  have hev : (Real.log ∘ K2) =ᶠ[𝓝 x] (Real.log ∘ Real.Gamma) := by
    filter_upwards [isOpen_Ioi.mem_nhds hxmem] with y hy
    simp [Function.comp_apply, K2_eq_Gamma hy]
  have h1 : deriv (Real.log ∘ K2) x = Fr x - C0 := by
    have hfun : (Real.log ∘ K2) = H := by
      ext y
      simp [K2, Real.log_exp]
    rw [hfun]
    exact (H_hasDerivAt x hx).deriv
  have hGamma_ne : Real.Gamma x ≠ 0 := by
    apply Real.Gamma_ne_zero
    intro m hm
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hGamma_diff : DifferentiableAt ℝ Real.Gamma x := by
    apply Real.differentiableAt_Gamma
    intro m hm
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have h2 : deriv (Real.log ∘ Real.Gamma) x = deriv Real.Gamma x / Real.Gamma x := by
    have h := hGamma_diff.hasDerivAt.log hGamma_ne
    simpa [Function.comp_def] using h.deriv
  rw [← h2, ← h1]
  exact hev.deriv_eq.symm

lemma C0_eq_euler : C0 = Real.eulerMascheroniConstant := by
  have h := deriv_Gamma_div_eq_Fr_sub_C0 1 zero_lt_one
  rw [Real.hasDerivAt_Gamma_one.deriv, Real.Gamma_one, div_one] at h
  have hFr1 : Fr 1 = 0 := by
    simp [Fr, Kr]
  rw [hFr1] at h
  linarith

lemma digamma_real_eq (x : ℝ) (hx : 0 < x) :
    deriv Real.Gamma x / Real.Gamma x = Fr x - Real.eulerMascheroniConstant := by
  rw [deriv_Gamma_div_eq_Fr_sub_C0 x hx, C0_eq_euler]

lemma digamma_ofReal (x : ℝ) (hx : 0 < x) :
    Complex.digamma (x : ℂ) = ↑(deriv Real.Gamma x / Real.Gamma x) := by
  have hne : ∀ m : ℕ, (x : ℂ) ≠ -m := by
    intro m hm
    have hre := congrArg Complex.re hm
    simp at hre
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hneR : ∀ m : ℕ, x ≠ -m := by
    intro m hm
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hCderiv : HasDerivAt (fun y : ℝ => Complex.Gamma (y : ℂ)) (deriv Complex.Gamma (x : ℂ)) x :=
    (Complex.differentiableAt_Gamma (x : ℂ) hne).hasDerivAt.comp_ofReal
  have hRderiv : HasDerivAt (fun y : ℝ => (Real.Gamma y : ℂ)) (↑(deriv Real.Gamma x)) x :=
    (Real.differentiableAt_Gamma hneR).hasDerivAt.ofReal_comp
  have hRderiv' : HasDerivAt (fun y : ℝ => Complex.Gamma (y : ℂ)) (↑(deriv Real.Gamma x)) x := by
    have hfun : (fun y : ℝ => Complex.Gamma (y : ℂ)) = fun y : ℝ => (Real.Gamma y : ℂ) := by
      ext y
      exact Complex.Gamma_ofReal y
    rwa [hfun]
  have hderiv_eq : deriv Complex.Gamma (x : ℂ) = ↑(deriv Real.Gamma x) :=
    hCderiv.unique hRderiv'
  rw [Complex.digamma_def, logDeriv_apply, hderiv_eq, Complex.Gamma_ofReal]
  push_cast
  ring

lemma digamma_pos_real (x : ℝ) (hx : 0 < x) :
    Complex.digamma (x : ℂ) =
      -(Real.eulerMascheroniConstant : ℂ) + Fc (x : ℂ) := by
  rw [digamma_ofReal x hx, digamma_real_eq x hx, Fc_ofReal]
  push_cast
  ring

def U : Set ℂ := {z : ℂ | 0 < z.re}

lemma isOpen_U : IsOpen U := isOpen_lt continuous_const continuous_re

lemma preconnected_U : IsPreconnected U := (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected

lemma Fc_differentiableOn : DifferentiableOn ℂ Fc U := by
  intro z hz
  exact (Fc_hasDerivAt z hz).differentiableAt.differentiableWithinAt

lemma digamma_differentiableOn : DifferentiableOn ℂ Complex.digamma U := by
  have hGamma_diffOn : DifferentiableOn ℂ Complex.Gamma U := by
    intro z hz
    apply (Complex.differentiableAt_Gamma z ?_).differentiableWithinAt
    intro m hm
    have hzre : 0 < z.re := hz
    have hre := congrArg Complex.re hm
    simp at hre
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hderiv_diffOn : DifferentiableOn ℂ (deriv Complex.Gamma) U :=
    hGamma_diffOn.deriv isOpen_U
  intro z hz
  have hGamma_diff : DifferentiableAt ℂ Complex.Gamma z := hGamma_diffOn.differentiableAt (isOpen_U.mem_nhds hz)
  have hderiv_diff : DifferentiableAt ℂ (deriv Complex.Gamma) z :=
    hderiv_diffOn.differentiableAt (isOpen_U.mem_nhds hz)
  have hGamma_ne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hz
  have hquot : DifferentiableAt ℂ (fun w => deriv Complex.Gamma w / Complex.Gamma w) z :=
    hderiv_diff.div hGamma_diff hGamma_ne
  have hfun : Complex.digamma = fun w => deriv Complex.Gamma w / Complex.Gamma w := by
    ext w
    rw [Complex.digamma_def, logDeriv_apply]
  rw [hfun]
  exact hquot.differentiableWithinAt

lemma complex_gauss_identity (z : ℂ) (hz : 0 < z.re) :
    Complex.digamma z = -(Real.eulerMascheroniConstant : ℂ) + Fc z := by
  let f : ℂ → ℂ := Complex.digamma
  let g : ℂ → ℂ := fun z => -(Real.eulerMascheroniConstant : ℂ) + Fc z
  have hf : AnalyticOnNhd ℂ f U := digamma_differentiableOn.analyticOnNhd isOpen_U
  have hg_diff : DifferentiableOn ℂ g U := by
    intro z hz
    exact ((differentiableAt_const _).add (Fc_hasDerivAt z hz).differentiableAt).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ g U := hg_diff.analyticOnNhd isOpen_U
  have heq_pos : ∀ x : ℝ, 0 < x → f (x : ℂ) = g (x : ℂ) := by
    intro x hx
    simpa [f, g] using digamma_pos_real x hx
  have hclosure : (1 : ℂ) ∈ closure ({z : ℂ | f z = g z} \ {1}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨((1 + ε / 2 : ℝ) : ℂ), ?_, ?_⟩
    · constructor
      · exact heq_pos (1 + ε / 2) (by linarith)
      · simp only [Set.mem_singleton_iff]
        intro h
        have hre := congrArg Complex.re h
        norm_num at hre
        linarith
    · rw [dist_eq_norm]
      have hsub : (1 : ℂ) - ((1 + ε / 2 : ℝ) : ℂ) = -((ε / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hsub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
  have h1U : (1 : ℂ) ∈ U := by simp [U]
  have hEqOn := AnalyticOnNhd.eqOn_of_preconnected_of_mem_closure hf hg
    preconnected_U h1U hclosure
  have hzU : z ∈ U := hz
  simpa [f, g] using hEqOn hzU

lemma Kc_re_eq_archK (t u : ℝ) :
    (Kc ((1 / 4 : ℂ) + (t / 2 : ℂ) * Complex.I) u).re =
      2 * (Real.exp (-2 * u) - Real.exp (-u / 2) * Real.cos (t * u)) /
        (1 - Real.exp (-2 * u)) := by
  set z : ℂ := (1 / 4 : ℂ) + (t / 2 : ℂ) * Complex.I with hzdef
  have hexp_arg : (-2 : ℂ) * z * (u : ℂ) =
      ((-u / 2 : ℝ) : ℂ) + ((-(t * u) : ℝ) : ℂ) * Complex.I := by
    rw [hzdef]
    push_cast
    ring
  have hden : (1 : ℂ) - Complex.exp ((-2 : ℂ) * (u : ℂ)) =
      ↑(1 - Real.exp (-2 * u)) := by
    rw [exp_neg_two_mul_ofReal]
    push_cast
    ring
  have hA : (Complex.exp ((-2 : ℂ) * (u : ℂ))).re = Real.exp (-2 * u) := by
    rw [Complex.exp_re]
    simp
  have hB : (Complex.exp ((-2 : ℂ) * z * (u : ℂ))).re =
      Real.exp (-u / 2) * Real.cos (t * u) := by
    rw [hexp_arg, Complex.exp_re]
    simp [Real.cos_neg]
  simp only [Kc]
  rw [hden, Complex.div_ofReal_re, Complex.mul_re, Complex.sub_re, hA, hB]
  norm_num

lemma Fc_re_eq_archK (t : ℝ) :
    (Fc ((1 / 4 : ℂ) + (t / 2 : ℂ) * Complex.I)).re =
      ∫ u in Set.Ioi (0 : ℝ), Arch.archK t u := by
  set z : ℂ := (1 / 4 : ℂ) + (t / 2 : ℂ) * Complex.I with hzdef
  have hz : 0 < z.re := by
    rw [hzdef]
    simp
  have hint : IntegrableOn (Kc z) (Set.Ioi (0 : ℝ)) := integrableOn_Kc z hz
  change Complex.reCLM (Fc z) = _
  rw [Fc, ← Complex.reCLM.integral_comp_comm hint]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  simp only [Complex.reCLM_apply]
  exact Kc_re_eq_archK t u

theorem gaussDigamma_unconditional : WeilArch.GaussDigamma := by
  intro t
  set z : ℂ := (1 / 4 : ℂ) + (t / 2 : ℂ) * Complex.I with hzdef
  have hz : 0 < z.re := by
    rw [hzdef]
    simp
  have h := congrArg Complex.re (complex_gauss_identity z hz)
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at h
  rw [show z = (1 / 4 : ℂ) + (t / 2 : ℂ) * Complex.I from hzdef] at h
  rw [Fc_re_eq_archK t] at h
  exact h

theorem archimedeanIdentity_unconditional : WeilEF.ArchimedeanIdentity :=
  WeilArch.archimedeanIdentity_from_gauss gaussDigamma_unconditional

theorem archimedeanIdentity_general_unconditional {g : ℝ → ℝ} (hg : WeilEF.EvenRealTest g)
    {L : ℝ} (hL : 0 < L) (hsupp : ∀ u : ℝ, 2 * L < |u| → g u = 0) :
    WeilEF.archIntegral g = WeilEF.archX g L :=
  WeilArch.archimedeanIdentity_general gaussDigamma_unconditional hg hL hsupp

#print axioms GaussProof.digamma_ofReal
#print axioms GaussProof.complex_gauss_identity
#print axioms GaussProof.gaussDigamma_unconditional
#print axioms GaussProof.archimedeanIdentity_unconditional
#print axioms GaussProof.archimedeanIdentity_general_unconditional

end GaussProof
