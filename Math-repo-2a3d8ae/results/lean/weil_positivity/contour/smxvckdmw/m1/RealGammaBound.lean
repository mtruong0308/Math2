import Mathlib
open Real Filter MeasureTheory Complex
open scoped Topology

namespace ZC

lemma Gamma_le_one_Icc {σ : ℝ} (h1 : 1 ≤ σ) (h2 : σ ≤ 2) : Real.Gamma σ ≤ 1 := by
  rcases eq_or_lt_of_le h1 with h | h
  · rw [← h]; simp
  rcases eq_or_lt_of_le h2 with h' | h'
  · rw [h']; simp
  have ha : 0 < 2 - σ := by linarith
  have hb : 0 < σ - 1 := by linarith
  have hab : (2 - σ) + (σ - 1) = 1 := by ring
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := 1) (t := 2)
    (a := 2 - σ) (b := σ - 1) one_pos two_pos ha hb hab
  have harg : (2 - σ) * 1 + (σ - 1) * 2 = σ := by ring
  rw [harg] at h
  simp only [Real.Gamma_one, Real.Gamma_two, one_rpow, mul_one] at h
  exact h

lemma Gamma_le_two_mul_rpow_self {σ : ℝ} (hσ : 1 ≤ σ) : Real.Gamma σ ≤ 2 * σ ^ σ := by
  have hσpos : 0 < σ := by linarith
  rw [Real.Gamma_eq_integral hσpos]
  have hInt := Real.GammaIntegral_convergent hσpos
  have hInt1 : IntegrableOn (fun x : ℝ => rexp (-x) * x ^ (σ - 1)) (Set.Ioc 0 σ) :=
    hInt.mono_set Set.Ioc_subset_Ioi_self
  have hInt2 : IntegrableOn (fun x : ℝ => rexp (-x) * x ^ (σ - 1)) (Set.Ioi σ) :=
    hInt.mono_set (Set.Ioi_subset_Ioi hσpos.le)
  have hsplit : (∫ x in Set.Ioi 0, rexp (-x) * x ^ (σ - 1))
      = (∫ x in Set.Ioc 0 σ, rexp (-x) * x ^ (σ - 1))
        + (∫ x in Set.Ioi σ, rexp (-x) * x ^ (σ - 1)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hσpos.le]
    rw [setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi hInt1 hInt2]
  have hA : ∫ x in Set.Ioc 0 σ, rexp (-x) * x ^ (σ - 1) ≤ σ ^ σ := by
    have hle : ∫ x in Set.Ioc 0 σ, rexp (-x) * x ^ (σ - 1)
        ≤ ∫ x in Set.Ioc 0 σ, x ^ (σ - 1) := by
      apply setIntegral_mono_on hInt1 ?_ measurableSet_Ioc ?_
      · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hσpos.le]
        exact intervalIntegral.intervalIntegrable_rpow (Or.inl (by linarith))
      · intro x hx
        rw [Set.mem_Ioc] at hx
        have hxpos : 0 < x := hx.1
        have hxp : 0 ≤ x ^ (σ - 1) := Real.rpow_nonneg hxpos.le _
        have hexp : rexp (-x) ≤ 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (by linarith [hxpos])
        nlinarith
    have hval : ∫ x in Set.Ioc 0 σ, x ^ (σ - 1) = σ ^ (σ - 1) := by
      rw [← intervalIntegral.integral_of_le hσpos.le]
      rw [integral_rpow (Or.inl (by linarith))]
      have h1 : (σ - 1) + 1 = σ := by ring
      rw [h1, Real.zero_rpow hσpos.ne', sub_zero]
      rw [Real.rpow_sub hσpos σ 1, Real.rpow_one]
    have hle2 : σ ^ (σ - 1) ≤ σ ^ σ := by
      have hpowpos : 0 ≤ σ ^ (σ - 1) := Real.rpow_nonneg hσpos.le _
      calc σ ^ (σ - 1) = σ ^ (σ - 1) * 1 := (mul_one _).symm
        _ ≤ σ ^ (σ - 1) * σ := mul_le_mul_of_nonneg_left hσ hpowpos
        _ = σ ^ (σ - 1) * σ ^ (1:ℝ) := by rw [Real.rpow_one]
        _ = σ ^ σ := by
            rw [← Real.rpow_add hσpos (σ - 1) 1, show σ - 1 + 1 = σ by ring]
    linarith
  have hB : ∫ x in Set.Ioi σ, rexp (-x) * x ^ (σ - 1) ≤ σ ^ σ * rexp (-σ) := by
    have hsub := integral_comp_mul_left_Ioi' (fun x : ℝ => rexp (-x) * x ^ (σ - 1)) (a := 1) hσpos
    rw [mul_one] at hsub
    rw [← hsub]
    rw [smul_eq_mul]
    have hcongr : ∫ y in Set.Ioi 1, rexp (-(σ * y)) * (σ * y) ^ (σ - 1)
        = σ ^ (σ - 1) * ∫ y in Set.Ioi 1, rexp (-(σ * y)) * y ^ (σ - 1) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      rw [Set.mem_Ioi] at hy
      dsimp only
      rw [Real.mul_rpow hσpos.le (by linarith : (0:ℝ) ≤ y)]
      ring
    have hJ : ∫ y in Set.Ioi 1, rexp (-(σ * y)) * y ^ (σ - 1) ≤ rexp (-σ) := by
      have hvalg : (fun y : ℝ => rexp (-σ) * rexp (-(y - 1)))
          = fun y => (rexp (-σ) * rexp 1) * rexp (-y) := by
        funext y
        rw [show rexp (-σ) * rexp (-(y - 1)) = rexp (-σ + -(y - 1)) by rw [Real.exp_add]]
        rw [show (rexp (-σ) * rexp 1) * rexp (-y) = rexp (-σ + 1 + -y) by rw [Real.exp_add, Real.exp_add]]
        congr 1
        ring
      have hg_int : IntegrableOn (fun y : ℝ => rexp (-σ) * rexp (-(y - 1))) (Set.Ioi 1) := by
        rw [hvalg]
        exact (integrableOn_exp_neg_Ioi 1).const_mul _
      have hf_meas : AEStronglyMeasurable (fun y : ℝ => rexp (-(σ * y)) * y ^ (σ - 1))
          (volume.restrict (Set.Ioi 1)) := by
        have hcont : ContinuousOn (fun y : ℝ => rexp (-(σ * y)) * y ^ (σ - 1)) (Set.Ioi 1) := by
          apply ContinuousOn.mul
          · exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id).neg
          · intro y hy
            exact (Real.continuousAt_rpow_const y (σ - 1) (Or.inl (by linarith [Set.mem_Ioi.mp hy] : y ≠ 0))).continuousWithinAt
        exact hcont.aestronglyMeasurable measurableSet_Ioi
      have hpoint : ∀ y : ℝ, 1 < y →
          ‖rexp (-(σ * y)) * y ^ (σ - 1)‖ ≤ rexp (-σ) * rexp (-(y - 1)) := by
        intro y hy
        have hypos : 0 < y := by linarith
        have hnonneg : 0 ≤ rexp (-(σ * y)) * y ^ (σ - 1) :=
          mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hypos.le _)
        rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
        have hlog : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hypos
        have hpow : y ^ (σ - 1) ≤ rexp ((σ - 1) * (y - 1)) := by
          rw [Real.rpow_def_of_pos hypos]
          exact Real.exp_le_exp.mpr (by nlinarith)
        have h1 : rexp (-(σ * y)) * y ^ (σ - 1) ≤ rexp (-(σ * y)) * rexp ((σ - 1) * (y - 1)) :=
          mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
        have h2 : rexp (-(σ * y)) * rexp ((σ - 1) * (y - 1)) = rexp (-σ) * rexp (-(y - 1)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        linarith
      have hf_int : IntegrableOn (fun y : ℝ => rexp (-(σ * y)) * y ^ (σ - 1)) (Set.Ioi 1) := by
        refine Integrable.mono' hg_int hf_meas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        rw [Set.mem_Ioi] at hy
        exact hpoint y hy
      have hbound : ∫ y in Set.Ioi 1, rexp (-(σ * y)) * y ^ (σ - 1)
          ≤ ∫ y in Set.Ioi 1, rexp (-σ) * rexp (-(y - 1)) := by
        apply setIntegral_mono_on hf_int hg_int measurableSet_Ioi
        intro y hy
        rw [Set.mem_Ioi] at hy
        have hypos : 0 < y := by linarith
        have hlog : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hypos
        have hpow : y ^ (σ - 1) ≤ rexp ((σ - 1) * (y - 1)) := by
          rw [Real.rpow_def_of_pos hypos]
          exact Real.exp_le_exp.mpr (by nlinarith)
        have h1 : rexp (-(σ * y)) * y ^ (σ - 1) ≤ rexp (-(σ * y)) * rexp ((σ - 1) * (y - 1)) :=
          mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
        have h2 : rexp (-(σ * y)) * rexp ((σ - 1) * (y - 1)) = rexp (-σ) * rexp (-(y - 1)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        linarith
      have hval : ∫ y in Set.Ioi 1, rexp (-σ) * rexp (-(y - 1)) = rexp (-σ) := by
        rw [hvalg, integral_const_mul, integral_exp_neg_Ioi]
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
        simp
      linarith
    have hσpow_nonneg : 0 ≤ σ ^ (σ - 1) := Real.rpow_nonneg hσpos.le _
    calc σ * ∫ y in Set.Ioi 1, rexp (-(σ * y)) * (σ * y) ^ (σ - 1)
        = σ * (σ ^ (σ - 1) * ∫ y in Set.Ioi 1, rexp (-(σ * y)) * y ^ (σ - 1)) := by
          rw [hcongr]
      _ ≤ σ * (σ ^ (σ - 1) * rexp (-σ)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ hσpow_nonneg) hσpos.le
      _ = σ ^ σ * rexp (-σ) := by
          have hm : σ * σ ^ (σ - 1) = σ ^ σ := by
            calc σ * σ ^ (σ - 1) = σ ^ (1:ℝ) * σ ^ (σ - 1) := by rw [Real.rpow_one]
              _ = σ ^ ((1:ℝ) + (σ - 1)) := (Real.rpow_add hσpos 1 (σ - 1)).symm
              _ = σ ^ σ := by congr 1; ring
          rw [← mul_assoc, hm]
  calc (∫ x in Set.Ioi 0, rexp (-x) * x ^ (σ - 1))
      = (∫ x in Set.Ioc 0 σ, rexp (-x) * x ^ (σ - 1))
        + (∫ x in Set.Ioi σ, rexp (-x) * x ^ (σ - 1)) := hsplit
    _ ≤ σ ^ σ + σ ^ σ * rexp (-σ) := add_le_add hA hB
    _ ≤ σ ^ σ + σ ^ σ * 1 := by
        have : rexp (-σ) ≤ 1 := by
          rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
        have hσpow : 0 ≤ σ ^ σ := Real.rpow_nonneg hσpos.le _
        nlinarith
    _ = 2 * σ ^ σ := by ring

lemma Gamma_le_exp_mul_log :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 1 ≤ σ → Real.Gamma σ ≤ Real.exp (C * σ * Real.log σ) := by
  refine ⟨1 + Real.log 2, by positivity, ?_⟩
  intro σ hσ
  by_cases h2 : σ ≤ 2
  · have h1 := Gamma_le_one_Icc hσ h2
    have hnn : 0 ≤ σ * Real.log σ :=
      mul_nonneg (by linarith) (Real.log_nonneg hσ)
    have hexp : 1 ≤ Real.exp ((1 + Real.log 2) * σ * Real.log σ) := by
      calc (1:ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp ((1 + Real.log 2) * σ * Real.log σ) := by
            apply Real.exp_le_exp.mpr
            nlinarith [Real.log_two_gt_d9, hnn]
    linarith
  · push Not at h2
    have h1 := Gamma_le_two_mul_rpow_self (by linarith : 1 ≤ σ)
    have hpow : σ ^ σ = Real.exp (σ * Real.log σ) := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < σ)]
      congr 1
      ring
    rw [hpow] at h1
    have hlog2 : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogσ : Real.log 2 ≤ Real.log σ := Real.log_le_log (by norm_num) (by linarith)
    have hge1 : 1 ≤ σ * Real.log σ := by
      have hmul : σ * Real.log 2 ≤ σ * Real.log σ :=
        mul_le_mul_of_nonneg_left hlogσ (by linarith)
      have h2le : 2 * ((1:ℝ)/2) ≤ 2 * Real.log 2 := by linarith
      nlinarith
    have hstep : 2 * Real.exp (σ * Real.log σ) ≤ Real.exp ((1 + Real.log 2) * σ * Real.log σ) := by
      calc 2 * Real.exp (σ * Real.log σ)
          = Real.exp (Real.log 2) * Real.exp (σ * Real.log σ) := by
              rw [Real.exp_log (by norm_num : (0:ℝ) < 2)]
        _ = Real.exp (Real.log 2 + σ * Real.log σ) := by rw [← Real.exp_add]
        _ ≤ Real.exp ((1 + Real.log 2) * σ * Real.log σ) := by
              apply Real.exp_le_exp.mpr
              nlinarith [hge1, Real.log_two_gt_d9]
    exact le_trans h1 hstep

end ZC
