import Mathlib
import weil_explicit_formula
import ZetaGrowth

open Real Filter MeasureTheory Complex
open scoped Topology

namespace ZC

lemma completedRiemannZeta₀_eq_half_mellin (s : ℂ) :
    completedRiemannZeta₀ s = (1 / 2) * mellin P.f_modif (s / 2) := by
  simp [completedRiemannZeta₀, HurwitzZeta.completedHurwitzZetaEven₀, WeakFEPair.Λ₀, P]
  ring

lemma half_le_log_of_two_le_norm {s : ℂ} (hs : 2 ≤ ‖s‖) : (1/2:ℝ) ≤ Real.log ‖s‖ := by
  have h2 : (2:ℝ) ≤ ‖s‖ := hs
  have := Real.log_le_log (by norm_num : (0:ℝ) < 2) h2
  linarith [Real.log_two_gt_d9]

lemma completedRiemannZeta₀_bound_re_nonneg :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 0 ≤ s.re →
      ‖completedRiemannZeta₀ s‖ ≤ Real.exp (C * (‖s‖ + 2) * Real.log (‖s‖ + 2)) := by
  obtain ⟨K, hKpos, hK⟩ := mellin_bound_uniform
  refine ⟨K + 1, by linarith, ?_⟩
  intro s hsre
  rw [completedRiemannZeta₀_eq_half_mellin]
  have hmellin := hK (s / 2) (by simp; linarith)
  calc ‖(1 / 2 : ℂ) * mellin P.f_modif (s / 2)‖
      = (1 / 2) * ‖mellin P.f_modif (s / 2)‖ := by
          rw [norm_mul]
          norm_num
    _ ≤ (1 / 2) * Real.exp (K * ((s / 2).re + 2) * Real.log ((s / 2).re + 2)) := by
          exact mul_le_mul_of_nonneg_left hmellin (by norm_num)
    _ ≤ Real.exp (K * ((s / 2).re + 2) * Real.log ((s / 2).re + 2)) := by
          have := Real.exp_pos (K * ((s / 2).re + 2) * Real.log ((s / 2).re + 2))
          linarith
    _ ≤ Real.exp ((K + 1) * (‖s‖ + 2) * Real.log (‖s‖ + 2)) := by
          apply Real.exp_le_exp.mpr
          have hrew : (s / 2).re = s.re / 2 := by simp
          rw [hrew]
          have hsr : s.re / 2 ≤ ‖s‖ := by
            have h1 : s.re ≤ ‖s‖ := Complex.re_le_norm s
            linarith
          have h0 : 0 ≤ s.re / 2 := by linarith
          have h2 : 0 ≤ ‖s‖ := norm_nonneg s
          have hA : s.re / 2 + 2 ≤ ‖s‖ + 2 := by linarith
          have hlogA : Real.log (s.re / 2 + 2) ≤ Real.log (‖s‖ + 2) :=
            Real.log_le_log (by linarith) hA
          have hnonneg1 : 0 ≤ s.re / 2 + 2 := by linarith
          have hnonneg2 : 0 ≤ Real.log (s.re / 2 + 2) := Real.log_nonneg (by linarith)
          have hprod : (s.re / 2 + 2) * Real.log (s.re / 2 + 2) ≤ (‖s‖ + 2) * Real.log (‖s‖ + 2) := by
            nlinarith
          have hKpos' : 0 ≤ K := hKpos.le
          have hnn : 0 ≤ (‖s‖ + 2) * Real.log (‖s‖ + 2) := by
            apply mul_nonneg (by linarith)
            exact Real.log_nonneg (by linarith)
          nlinarith

lemma completedRiemannZeta₀_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ,
      ‖completedRiemannZeta₀ s‖ ≤ Real.exp (C * (‖s‖ + 2) * Real.log (‖s‖ + 2)) := by
  obtain ⟨C, hCpos, hC⟩ := completedRiemannZeta₀_bound_re_nonneg
  refine ⟨4 * C + 2, by positivity, ?_⟩
  intro s
  by_cases hs : 0 ≤ s.re
  · refine le_trans (hC s hs) ?_
    apply Real.exp_le_exp.mpr
    have hn : 0 ≤ ‖s‖ := norm_nonneg s
    have h1 : (‖s‖ + 2) * Real.log (‖s‖ + 2) ≤ 4 * (‖s‖ + 2) * Real.log (‖s‖ + 2) := by
      have hnn : 0 ≤ (‖s‖ + 2) * Real.log (‖s‖ + 2) := by
        apply mul_nonneg (by linarith)
        exact Real.log_nonneg (by linarith)
      nlinarith
    have hCpos' : 0 ≤ C := hCpos.le
    nlinarith
  · push Not at hs
    have hfe : completedRiemannZeta₀ s = completedRiemannZeta₀ (1 - s) := by
      rw [completedRiemannZeta₀_one_sub]
    rw [hfe]
    have hre : 0 ≤ (1 - s).re := by simp; linarith
    have h := hC (1 - s) hre
    refine le_trans h ?_
    apply Real.exp_le_exp.mpr
    have hn : 0 ≤ ‖s‖ := norm_nonneg s
    have hnorm : ‖1 - s‖ ≤ ‖s‖ + 1 := by
      calc ‖1 - s‖ ≤ ‖(1:ℂ)‖ + ‖s‖ := norm_sub_le 1 s
        _ = ‖s‖ + 1 := by simp [add_comm]
    have hA : ‖1 - s‖ + 2 ≤ ‖s‖ + 3 := by linarith
    have hlogA : Real.log (‖1 - s‖ + 2) ≤ Real.log (‖s‖ + 3) :=
      Real.log_le_log (by have := norm_nonneg (1 - s); linarith) hA
    have hlog3 : Real.log (‖s‖ + 3) ≤ 2 * Real.log (‖s‖ + 2) := by
      have h1 : ‖s‖ + 3 ≤ 2 * (‖s‖ + 2) := by linarith
      calc Real.log (‖s‖ + 3) ≤ Real.log (2 * (‖s‖ + 2)) :=
            Real.log_le_log (by linarith) h1
        _ = Real.log 2 + Real.log (‖s‖ + 2) :=
            Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by linarith : ‖s‖ + 2 ≠ 0)
        _ ≤ Real.log (‖s‖ + 2) + Real.log (‖s‖ + 2) := by
            have h := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : (2:ℝ) ≤ ‖s‖ + 2)
            linarith
        _ = 2 * Real.log (‖s‖ + 2) := by ring
    have hprod : (‖1 - s‖ + 2) * Real.log (‖1 - s‖ + 2) ≤ 2 * (‖s‖ + 3) * Real.log (‖s‖ + 2) := by
      have hnn2 : 0 ≤ Real.log (‖1 - s‖ + 2) := Real.log_nonneg (by have := norm_nonneg (1 - s); linarith)
      have hn3 : 0 ≤ ‖s‖ + 3 := by linarith
      have h1 := mul_le_mul hA hlogA hnn2 hn3
      have h2 : (‖s‖ + 3) * Real.log (‖s‖ + 2) ≥ 0 :=
        mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
      nlinarith
    have hfin : (‖1 - s‖ + 2) * Real.log (‖1 - s‖ + 2) ≤ 4 * (‖s‖ + 2) * Real.log (‖s‖ + 2) := by
      have hle : ‖s‖ + 3 ≤ 2 * (‖s‖ + 2) := by linarith
      have hnnlog : 0 ≤ Real.log (‖s‖ + 2) := Real.log_nonneg (by linarith)
      calc (‖1 - s‖ + 2) * Real.log (‖1 - s‖ + 2)
          ≤ 2 * (‖s‖ + 3) * Real.log (‖s‖ + 2) := hprod
        _ ≤ 2 * (2 * (‖s‖ + 2)) * Real.log (‖s‖ + 2) := by
            have := mul_le_mul_of_nonneg_right hle (by positivity : (0:ℝ) ≤ 2 * Real.log (‖s‖ + 2))
            nlinarith
        _ = 4 * (‖s‖ + 2) * Real.log (‖s‖ + 2) := by ring
    have hCpos' : 0 ≤ C := hCpos.le
    have hlog2nn : 0 ≤ Real.log (‖s‖ + 2) := Real.log_nonneg (by linarith)
    nlinarith

noncomputable def xiF (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

lemma xiF_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ ‖s‖ → ‖xiF s‖ ≤ Real.exp (C * ‖s‖ * Real.log ‖s‖) := by
  obtain ⟨C0, hC0pos, hC0⟩ := completedRiemannZeta₀_bound
  refine ⟨4 * C0 + 4, by positivity, ?_⟩
  intro s hs
  have hn : 2 ≤ ‖s‖ := hs
  have hn00 : 0 ≤ ‖s‖ := by linarith
  have hlognn : 0 ≤ Real.log ‖s‖ := Real.log_nonneg (by linarith)
  have hlog1 : (1/2:ℝ) ≤ Real.log ‖s‖ := half_le_log_of_two_le_norm hn
  have hxnn : 0 ≤ ‖s‖ * Real.log ‖s‖ := mul_nonneg hn00 hlognn
  -- bound on Λ₀
  have hΛ := hC0 s
  have hstep1 : (‖s‖ + 2) * Real.log (‖s‖ + 2) ≤ 4 * (‖s‖ * Real.log ‖s‖) := by
    have hA : ‖s‖ + 2 ≤ 2 * ‖s‖ := by linarith
    have hB : Real.log (‖s‖ + 2) ≤ 2 * Real.log ‖s‖ := by
      have h1 : ‖s‖ + 2 ≤ 2 * ‖s‖ := by linarith
      calc Real.log (‖s‖ + 2) ≤ Real.log (2 * ‖s‖) := Real.log_le_log (by linarith) h1
        _ = Real.log 2 + Real.log ‖s‖ :=
            Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by linarith : ‖s‖ ≠ 0)
        _ ≤ Real.log ‖s‖ + Real.log ‖s‖ := by
            have h := Real.log_le_log (by norm_num : (0:ℝ) < 2) hn
            linarith
        _ = 2 * Real.log ‖s‖ := by ring
    have hnn2 : 0 ≤ Real.log (‖s‖ + 2) := Real.log_nonneg (by linarith)
    calc (‖s‖ + 2) * Real.log (‖s‖ + 2) ≤ (2 * ‖s‖) * (2 * Real.log ‖s‖) :=
          mul_le_mul hA hB hnn2 (by linarith)
      _ = 4 * (‖s‖ * Real.log ‖s‖) := by ring
  have hΛb : ‖completedRiemannZeta₀ s‖ ≤ Real.exp ((4 * C0) * ‖s‖ * Real.log ‖s‖) := by
    refine le_trans hΛ ?_
    apply Real.exp_le_exp.mpr
    have hC0nn : 0 ≤ C0 := hC0pos.le
    rw [mul_assoc]
    calc C0 * ((‖s‖ + 2) * Real.log (‖s‖ + 2))
        ≤ C0 * (4 * (‖s‖ * Real.log ‖s‖)) := mul_le_mul_of_nonneg_left hstep1 hC0nn
      _ = 4 * C0 * ‖s‖ * Real.log ‖s‖ := by ring
  -- algebra majorant
  have hnorm_sub : ‖s - 1‖ ≤ ‖s‖ + 1 := by
    calc ‖s - 1‖ ≤ ‖s‖ + ‖(1:ℂ)‖ := norm_sub_le s 1
      _ = ‖s‖ + 1 := by simp
  have hpref : ‖s * (s - 1)‖ ≤ 2 * ‖s‖ ^ 2 := by
    rw [norm_mul]
    have h1 : ‖s‖ * ‖s - 1‖ ≤ ‖s‖ * (‖s‖ + 1) :=
      mul_le_mul_of_nonneg_left hnorm_sub hn00
    have h2 : ‖s‖ * (‖s‖ + 1) ≤ ‖s‖ * (2 * ‖s‖) := by
      apply mul_le_mul_of_nonneg_left _ hn00
      linarith
    nlinarith [sq_nonneg ‖s‖]
  have h2pow : 2 * ‖s‖ ^ 2 ≤ Real.exp (3 * ‖s‖ * Real.log ‖s‖) := by
    have hsq : ‖s‖ ^ 2 = Real.exp (2 * Real.log ‖s‖) := by
      rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.exp_nat_mul,
        Real.exp_log (by linarith : (0:ℝ) < ‖s‖)]
    have h2 : (2:ℝ) ≤ Real.exp (‖s‖ * Real.log ‖s‖) := by
      calc (2:ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
        _ ≤ Real.exp (‖s‖ * Real.log ‖s‖) := by
            apply Real.exp_le_exp.mpr
            have : (1:ℝ) ≤ ‖s‖ * Real.log ‖s‖ := by
              have := mul_le_mul hn hlog1 (by norm_num) hn00
              norm_num at this
              exact this
            linarith
    calc 2 * ‖s‖ ^ 2 ≤ Real.exp (‖s‖ * Real.log ‖s‖) * Real.exp (2 * Real.log ‖s‖) := by
          rw [hsq]
          exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (‖s‖ * Real.log ‖s‖ + 2 * Real.log ‖s‖) := by rw [← Real.exp_add]
      _ ≤ Real.exp (3 * ‖s‖ * Real.log ‖s‖) := by
          apply Real.exp_le_exp.mpr
          have : 2 * Real.log ‖s‖ ≤ 2 * (‖s‖ * Real.log ‖s‖) := by
            have := mul_le_mul_of_nonneg_left (by linarith : (1:ℝ) ≤ ‖s‖) hlognn
            nlinarith
          nlinarith
  have hprod : ‖s * (s - 1)‖ * ‖completedRiemannZeta₀ s‖
      ≤ Real.exp ((4 * C0 + 3) * ‖s‖ * Real.log ‖s‖) := by
    calc ‖s * (s - 1)‖ * ‖completedRiemannZeta₀ s‖
        ≤ (2 * ‖s‖ ^ 2) * Real.exp ((4 * C0) * ‖s‖ * Real.log ‖s‖) :=
            mul_le_mul hpref hΛb (norm_nonneg _) (by positivity)
      _ ≤ Real.exp (3 * ‖s‖ * Real.log ‖s‖) * Real.exp ((4 * C0) * ‖s‖ * Real.log ‖s‖) :=
            mul_le_mul_of_nonneg_right h2pow (Real.exp_pos _).le
      _ = Real.exp ((4 * C0 + 3) * ‖s‖ * Real.log ‖s‖) := by
            rw [← Real.exp_add]
            congr 1
            ring
  have hxi : xiF s = s * (s - 1) * completedRiemannZeta₀ s + 1 := rfl
  have htri : ‖xiF s‖ ≤ ‖s * (s - 1)‖ * ‖completedRiemannZeta₀ s‖ + 1 := by
    rw [hxi]
    calc ‖s * (s - 1) * completedRiemannZeta₀ s + 1‖
        ≤ ‖s * (s - 1) * completedRiemannZeta₀ s‖ + ‖(1:ℂ)‖ := norm_add_le _ _
      _ = ‖s * (s - 1)‖ * ‖completedRiemannZeta₀ s‖ + 1 := by
          rw [norm_mul, norm_one]
  have h1le : (1:ℝ) ≤ Real.exp ((4 * C0 + 3) * ‖s‖ * Real.log ‖s‖) := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have : 0 ≤ 4 * C0 + 3 := by positivity
    positivity
  have hE2 : (2:ℝ) ≤ Real.exp (‖s‖ * Real.log ‖s‖) := by
    calc (2:ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
      _ ≤ Real.exp (‖s‖ * Real.log ‖s‖) := by
          apply Real.exp_le_exp.mpr
          have : (1:ℝ) ≤ ‖s‖ * Real.log ‖s‖ := by
            have := mul_le_mul hn hlog1 (by norm_num) hn00
            norm_num at this
            exact this
          linarith
  have hbig : ‖s * (s - 1)‖ * ‖completedRiemannZeta₀ s‖ + 1
      ≤ Real.exp ((4 * C0 + 4) * ‖s‖ * Real.log ‖s‖) := by
    have hsplit : (4 * C0 + 4) * ‖s‖ * Real.log ‖s‖
        = (4 * C0 + 3) * ‖s‖ * Real.log ‖s‖ + ‖s‖ * Real.log ‖s‖ := by ring
    rw [hsplit, Real.exp_add]
    have hE1 : (1:ℝ) ≤ Real.exp ((4 * C0 + 3) * ‖s‖ * Real.log ‖s‖) := h1le
    have hA : (0:ℝ) ≤ Real.exp ((4 * C0 + 3) * ‖s‖ * Real.log ‖s‖) := Real.exp_pos _ |>.le
    have hB : (0:ℝ) ≤ Real.exp (‖s‖ * Real.log ‖s‖) := Real.exp_pos _ |>.le
    have hmul : 2 * Real.exp ((4 * C0 + 3) * ‖s‖ * Real.log ‖s‖)
        ≤ Real.exp ((4 * C0 + 3) * ‖s‖ * Real.log ‖s‖) * Real.exp (‖s‖ * Real.log ‖s‖) := by
      nlinarith
    linarith [hprod, hmul]
  exact le_trans htri hbig

end ZC
