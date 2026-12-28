import Mathlib
import XiBasic
import LambdaBound

open Real MeasureTheory Filter Complex
open scoped Topology

open Classical

namespace XiBasic

open XiGrowthAux

lemma completedRiemannZeta₀_eq_Lambda0 (s : ℂ) :
    completedRiemannZeta₀ s = P.Λ₀ (s / 2) / 2 := rfl

theorem exists_completedRiemannZeta₀_bound :
    ∃ C > 0, ∀ s : ℂ,
      ‖completedRiemannZeta₀ s‖ ≤
        Real.exp (C * (‖s‖ + 3) * Real.log (‖s‖ + 3)) := by
  obtain ⟨C, hC, hbound⟩ := XiGrowthAux.exists_Lambda0_bound
  refine ⟨C, hC, fun s => ?_⟩
  have h := hbound (s / 2)
  have hre : |(s / 2).re| ≤ ‖s‖ := by
    rw [show (s / 2).re = s.re / 2 by simp, abs_div]
    have h1 : |s.re| ≤ ‖s‖ := Complex.abs_re_le_norm s
    norm_num
    have h0 : 0 ≤ ‖s‖ := norm_nonneg s
    linarith
  have hle1 : |(s / 2).re| + 3 ≤ ‖s‖ + 3 := by linarith
  have hlog : Real.log (|(s / 2).re| + 3) ≤ Real.log (‖s‖ + 3) := by
    apply Real.log_le_log (by have := abs_nonneg (s / 2).re; linarith) hle1
  have hA : C * (|(s / 2).re| + 3) * Real.log (|(s / 2).re| + 3) ≤
      C * (‖s‖ + 3) * Real.log (‖s‖ + 3) := by
    have h1 : 0 ≤ Real.log (|(s / 2).re| + 3) :=
      Real.log_nonneg (by have := abs_nonneg (s / 2).re; linarith)
    have h2 : (|(s / 2).re| + 3) * Real.log (|(s / 2).re| + 3) ≤
        (‖s‖ + 3) * Real.log (‖s‖ + 3) :=
      mul_le_mul hle1 hlog h1 (by positivity)
    calc C * (|(s / 2).re| + 3) * Real.log (|(s / 2).re| + 3)
        = C * ((|(s / 2).re| + 3) * Real.log (|(s / 2).re| + 3)) := by ring
      _ ≤ C * ((‖s‖ + 3) * Real.log (‖s‖ + 3)) := by gcongr
      _ = C * (‖s‖ + 3) * Real.log (‖s‖ + 3) := by ring
  calc ‖completedRiemannZeta₀ s‖ = ‖P.Λ₀ (s / 2) / 2‖ := by
        rw [completedRiemannZeta₀_eq_Lambda0]
    _ = ‖P.Λ₀ (s / 2)‖ / 2 := by rw [norm_div]; norm_num
    _ ≤ Real.exp (C * (|(s / 2).re| + 3) * Real.log (|(s / 2).re| + 3)) / 2 := by gcongr
    _ ≤ Real.exp (C * (‖s‖ + 3) * Real.log (‖s‖ + 3)) := by
        have h1 := Real.exp_le_exp.mpr hA
        have h2 : (1 : ℝ) ≤ Real.exp (C * (‖s‖ + 3) * Real.log (‖s‖ + 3)) := by
          apply Real.one_le_exp
          apply mul_nonneg
          · apply mul_nonneg hC.le (by positivity)
          · apply Real.log_nonneg
            have := norm_nonneg s
            linarith
        have h3 : Real.exp (C * (|(s / 2).re| + 3) * Real.log (|(s / 2).re| + 3)) / 2 ≤
            Real.exp (C * (‖s‖ + 3) * Real.log (‖s‖ + 3)) := by
          have := h1
          linarith [Real.exp_pos (C * (|(s / 2).re| + 3) * Real.log (|(s / 2).re| + 3))]
        exact h3

theorem exists_xi_bound :
    ∃ C > 0, ∀ s : ℂ, 2 ≤ ‖s‖ →
      ‖xi s‖ ≤ Real.exp (C * (‖s‖ + 3) * Real.log (‖s‖ + 3)) := by
  obtain ⟨C0, hC0, hbound⟩ := exists_completedRiemannZeta₀_bound
  refine ⟨C0 + 1, by positivity, fun s hs => ?_⟩
  set R : ℝ := ‖s‖ with hRdef
  have hR2 : 2 ≤ R := hs
  have hcomp := hbound s
  have hxi : xi s = (1 / 2) * (s * (s - 1) * completedRiemannZeta₀ s + 1) := rfl
  have hnorm1 : ‖s * (s - 1) * completedRiemannZeta₀ s + 1‖ ≤
      R * (R + 1) * ‖completedRiemannZeta₀ s‖ + 1 := by
    have h1 : ‖s * (s - 1) * completedRiemannZeta₀ s‖ =
        ‖s‖ * ‖s - 1‖ * ‖completedRiemannZeta₀ s‖ := by
      rw [norm_mul, norm_mul]
    have h2 : ‖s - 1‖ ≤ R + 1 := by
      have := norm_sub_le s 1
      simp at this
      linarith
    calc ‖s * (s - 1) * completedRiemannZeta₀ s + 1‖
        ≤ ‖s * (s - 1) * completedRiemannZeta₀ s‖ + ‖(1:ℂ)‖ := norm_add_le _ _
      _ = R * ‖s - 1‖ * ‖completedRiemannZeta₀ s‖ + 1 := by rw [h1, norm_one]
      _ ≤ R * (R + 1) * ‖completedRiemannZeta₀ s‖ + 1 := by
          have hRR : R * ‖s - 1‖ * ‖completedRiemannZeta₀ s‖ ≤
              R * (R + 1) * ‖completedRiemannZeta₀ s‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            exact mul_le_mul_of_nonneg_left h2 (by positivity)
          linarith
  have hineq : ‖xi s‖ ≤ (1 / 2) * (R * (R + 1) *
      Real.exp (C0 * (R + 3) * Real.log (R + 3)) + 1) := by
    calc ‖xi s‖ = ‖(1 / 2 : ℂ) * (s * (s - 1) * completedRiemannZeta₀ s + 1)‖ := by
          rw [hxi]
      _ = (1 / 2) * ‖s * (s - 1) * completedRiemannZeta₀ s + 1‖ := by
          rw [norm_mul]; norm_num
      _ ≤ (1 / 2) * (R * (R + 1) * ‖completedRiemannZeta₀ s‖ + 1) := by
          gcongr
      _ ≤ (1 / 2) * (R * (R + 1) * Real.exp (C0 * (R + 3) * Real.log (R + 3)) + 1) := by
          gcongr
  set B : ℝ := (R + 3) * Real.log (R + 3) with hB
  have hBpos : 0 < B := by
    have : 0 < Real.log (R + 3) := Real.log_pos (by linarith)
    positivity
  have hRfac : R * (R + 1) + 1 ≤ (R + 3) ^ 2 := by nlinarith
  have hRfac2 : R * (R + 1) + 1 ≤ Real.exp B := by
    have h1 : (R + 3) ^ 2 = Real.exp (2 * Real.log (R + 3)) := by
      have h2eq : (2 : ℝ) * Real.log (R + 3) = ((2 : ℕ) : ℝ) * Real.log (R + 3) := by
        norm_num
      rw [h2eq, Real.exp_nat_mul, Real.exp_log (by positivity)]
    have h2 : 2 * Real.log (R + 3) ≤ B := by
      rw [hB]
      have hlog : 0 ≤ Real.log (R + 3) := Real.log_nonneg (by linarith)
      nlinarith
    calc R * (R + 1) + 1 ≤ (R + 3) ^ 2 := hRfac
      _ = Real.exp (2 * Real.log (R + 3)) := h1
      _ ≤ Real.exp B := Real.exp_le_exp.mpr h2
  have hfinal : (1 / 2) * (R * (R + 1) * Real.exp (C0 * B) + 1) ≤
      Real.exp ((C0 + 1) * B) := by
    have hE : 1 ≤ Real.exp (C0 * B) := by
      apply Real.one_le_exp; positivity
    have hE2 : 1 ≤ Real.exp ((C0 + 1) * B) := by
      apply Real.one_le_exp; positivity
    have hK : R * (R + 1) * Real.exp (C0 * B) + 1 ≤
        (R * (R + 1) + 1) * Real.exp (C0 * B) := by
      have h1 : 1 ≤ Real.exp (C0 * B) := hE
      nlinarith [mul_nonneg (by positivity : 0 ≤ R * (R + 1)) (by linarith : 0 ≤ Real.exp (C0 * B) - 1)]
    have hK2 : (R * (R + 1) + 1) * Real.exp (C0 * B) ≤
        Real.exp B * Real.exp (C0 * B) := by
      apply mul_le_mul_of_nonneg_right hRfac2 (Real.exp_nonneg _)
    have hK3 : Real.exp B * Real.exp (C0 * B) = Real.exp ((C0 + 1) * B) := by
      rw [← Real.exp_add]; congr 1; ring
    have hhalf : (1 / 2) * (R * (R + 1) * Real.exp (C0 * B) + 1) ≤
        R * (R + 1) * Real.exp (C0 * B) + 1 := by
      have hpos : 0 ≤ R * (R + 1) * Real.exp (C0 * B) + 1 := by positivity
      linarith
    calc (1 / 2) * (R * (R + 1) * Real.exp (C0 * B) + 1)
        ≤ R * (R + 1) * Real.exp (C0 * B) + 1 := hhalf
      _ ≤ (R * (R + 1) + 1) * Real.exp (C0 * B) := hK
      _ ≤ Real.exp B * Real.exp (C0 * B) := hK2
      _ = Real.exp ((C0 + 1) * B) := hK3
  have hineqB : ‖xi s‖ ≤ (1 / 2) * (R * (R + 1) * Real.exp (C0 * B) + 1) := by
    have heq : C0 * (R + 3) * Real.log (R + 3) = C0 * B := by rw [hB]; ring
    rwa [heq] at hineq
  calc ‖xi s‖ ≤ (1 / 2) * (R * (R + 1) * Real.exp (C0 * B) + 1) := hineqB
    _ ≤ Real.exp ((C0 + 1) * B) := hfinal
    _ = Real.exp ((C0 + 1) * (‖s‖ + 3) * Real.log (‖s‖ + 3)) := by
        rw [hB, hRdef]; congr 1; ring

end XiBasic
