import Mathlib
import GammaBound
import RealGammaBound
import XiGrowth

open Real Filter MeasureTheory Complex
open scoped Topology

namespace ZetaStripGrowth

/-! ## Elementary trigonometric and Gamma bounds -/

lemma norm_sin_le_exp (z : ℂ) : ‖Complex.sin z‖ ≤ 2 * Real.exp |z.im| := by
  rw [Complex.sin_eq]
  have hsin : Complex.sin (z.re : ℂ) = (Real.sin z.re : ℂ) := (Complex.ofReal_sin z.re).symm
  have hcos : Complex.cos (z.re : ℂ) = (Real.cos z.re : ℂ) := (Complex.ofReal_cos z.re).symm
  have hsinh : Complex.sinh (z.im : ℂ) = (Real.sinh z.im : ℂ) := (Complex.ofReal_sinh z.im).symm
  have hcosh : Complex.cosh (z.im : ℂ) = (Real.cosh z.im : ℂ) := (Complex.ofReal_cosh z.im).symm
  rw [hsin, hcos, hsinh, hcosh]
  have htri := norm_add_le ((Real.sin z.re : ℂ) * (Real.cosh z.im : ℂ))
    ((Real.cos z.re : ℂ) * (Real.sinh z.im : ℂ) * Complex.I)
  have hcoshpos : 0 < Real.cosh z.im := Real.cosh_pos z.im
  have hsinh_le : |Real.sinh z.im| ≤ Real.cosh z.im := by
    rw [Real.abs_sinh, ← Real.cosh_abs z.im]
    exact le_of_lt (Real.sinh_lt_cosh |z.im|)
  calc ‖(Real.sin z.re : ℂ) * (Real.cosh z.im : ℂ) +
        (Real.cos z.re : ℂ) * (Real.sinh z.im : ℂ) * Complex.I‖
      ≤ ‖(Real.sin z.re : ℂ) * (Real.cosh z.im : ℂ)‖ +
          ‖(Real.cos z.re : ℂ) * (Real.sinh z.im : ℂ) * Complex.I‖ := htri
    _ = |Real.sin z.re| * |Real.cosh z.im| + |Real.cos z.re| * |Real.sinh z.im| := by
        rw [norm_mul, norm_mul, norm_mul]
        simp only [Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    _ ≤ 1 * Real.cosh z.im + 1 * Real.cosh z.im := by
        have h1 : |Real.sin z.re| ≤ 1 := Real.abs_sin_le_one _
        have h2 : |Real.cos z.re| ≤ 1 := Real.abs_cos_le_one _
        have h3 : |Real.cosh z.im| = Real.cosh z.im := abs_of_pos hcoshpos
        rw [h3]
        nlinarith [hcoshpos, hsinh_le, abs_nonneg (Real.sinh z.im)]
    _ = 2 * Real.cosh z.im := by ring
    _ ≤ 2 * Real.exp |z.im| := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [Real.cosh_eq]
        have h1 : Real.exp z.im ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (le_abs_self _)
        have h2 : Real.exp (-z.im) ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (neg_le_abs _)
        have hpos := Real.exp_pos |z.im|
        linarith

lemma norm_cos_le_exp (z : ℂ) : ‖Complex.cos z‖ ≤ 2 * Real.exp |z.im| := by
  have h := norm_sin_le_exp (z + (Real.pi / 2 : ℂ))
  have hsin : Complex.sin (z + (Real.pi / 2 : ℂ)) = Complex.cos z := by
    rw [Complex.sin_add]
    simp [Complex.sin_pi_div_two, Complex.cos_pi_div_two]
  rw [hsin] at h
  have him : (z + (Real.pi / 2 : ℂ)).im = z.im := by simp
  simpa [him] using h

/-- Integral bound: `‖Γ(w)‖ ≤ Γ(Re w)` for `Re w > 0`. -/
lemma norm_Gamma_le_Gamma_re {w : ℂ} (hw : 0 < w.re) :
    ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := by
  rw [Complex.Gamma_eq_integral hw, Complex.GammaIntegral, Real.Gamma_eq_integral hw]
  calc ‖∫ x : ℝ in Set.Ioi 0, ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (w - 1)‖
      ≤ ∫ x : ℝ in Set.Ioi 0, ‖((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (w - 1)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x : ℝ in Set.Ioi 0, Real.exp (-x) * x ^ (w.re - 1) := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
        have hxpos : (0 : ℝ) < x := Set.mem_Ioi.mp hx
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-x)),
          Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
        simp

/-- `‖Γ(y + iU)‖ ≤ 2` for `0 ≤ y ≤ 1`, `|U| ≥ 1/2`. -/
lemma norm_Gamma_le_two_of_re_mem {y U : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hU : 1 / 2 ≤ |U|) :
    ‖Complex.Gamma ((y : ℂ) + (U : ℂ) * Complex.I)‖ ≤ 2 := by
  by_cases hy : y = 0
  · subst hy
    simp only [Complex.ofReal_zero, zero_add]
    have hz : (U : ℂ) * Complex.I ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      have hU0 : U = 0 := by simpa using this
      rw [hU0] at hU
      norm_num at hU
    have hrec := Complex.Gamma_add_one ((U : ℂ) * Complex.I) hz
    have h2 : Complex.Gamma ((U : ℂ) * Complex.I) =
        Complex.Gamma (1 + (U : ℂ) * Complex.I) / ((U : ℂ) * Complex.I) := by
      rw [show (1 : ℂ) + (U : ℂ) * Complex.I = ((U : ℂ) * Complex.I) + 1 by ring, hrec]
      rw [mul_div_cancel_left₀ _ hz]
    rw [h2, norm_div]
    have hnum : ‖Complex.Gamma (1 + (U : ℂ) * Complex.I)‖ ≤ 1 := by
      have h := norm_Gamma_le_Gamma_re (w := 1 + (U : ℂ) * Complex.I) (by simp)
      have hΓ : Real.Gamma (1 + (U : ℂ) * Complex.I).re ≤ 1 := by
        apply ZC.Gamma_le_one_Icc <;> simp
      simpa using le_trans h hΓ
    have hden : (1 / 2 : ℝ) ≤ ‖(U : ℂ) * Complex.I‖ := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hU
    calc ‖Complex.Gamma (1 + (U : ℂ) * Complex.I)‖ / ‖(U : ℂ) * Complex.I‖
        ≤ 1 / ‖(U : ℂ) * Complex.I‖ := by gcongr
      _ ≤ 1 / (1 / 2) := by gcongr
      _ = 2 := by norm_num
  · have hypos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy)
    by_cases hge : (1 / 2 : ℝ) ≤ y
    · have h := norm_Gamma_le_Gamma_re (w := (y : ℂ) + (U : ℂ) * Complex.I)
        (by simpa using hypos)
      have hΓ : Real.Gamma ((y : ℂ) + (U : ℂ) * Complex.I).re ≤ 2 := by
        have hre : ((y : ℂ) + (U : ℂ) * Complex.I).re = y := by simp
        rw [hre]
        have hr := Real.Gamma_add_one (s := y) (by linarith)
        have hΓ1 : Real.Gamma (y + 1) ≤ 1 := ZC.Gamma_le_one_Icc (by linarith) (by linarith)
        rw [hr] at hΓ1
        nlinarith [hΓ1, hypos, hge]
      exact le_trans h hΓ
    · push Not at hge
      have hz : (y : ℂ) + (U : ℂ) * Complex.I ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        simp at this
        linarith
      have hrec := Complex.Gamma_add_one ((y : ℂ) + (U : ℂ) * Complex.I) hz
      have h2 : Complex.Gamma ((y : ℂ) + (U : ℂ) * Complex.I) =
          Complex.Gamma (1 + ((y : ℂ) + (U : ℂ) * Complex.I)) /
            ((y : ℂ) + (U : ℂ) * Complex.I) := by
        rw [show (1 : ℂ) + ((y : ℂ) + (U : ℂ) * Complex.I) =
            ((y : ℂ) + (U : ℂ) * Complex.I) + 1 by ring, hrec]
        rw [mul_div_cancel_left₀ _ hz]
      rw [h2, norm_div]
      have hnum : ‖Complex.Gamma (1 + ((y : ℂ) + (U : ℂ) * Complex.I))‖ ≤ 1 := by
        have h := norm_Gamma_le_Gamma_re (w := 1 + ((y : ℂ) + (U : ℂ) * Complex.I))
          (by simp; linarith)
        have hΓ : Real.Gamma (1 + ((y : ℂ) + (U : ℂ) * Complex.I)).re ≤ 1 := by
          have hre : (1 + ((y : ℂ) + (U : ℂ) * Complex.I)).re = 1 + y := by simp
          rw [hre]
          apply ZC.Gamma_le_one_Icc <;> linarith
        simpa using le_trans h hΓ
      have hden : (1 / 2 : ℝ) ≤ ‖(y : ℂ) + (U : ℂ) * Complex.I‖ := by
        have := Complex.abs_im_le_norm ((y : ℂ) + (U : ℂ) * Complex.I)
        simp at this
        linarith
      calc ‖Complex.Gamma (1 + ((y : ℂ) + (U : ℂ) * Complex.I))‖ /
            ‖(y : ℂ) + (U : ℂ) * Complex.I‖
          ≤ 1 / ‖(y : ℂ) + (U : ℂ) * Complex.I‖ := by gcongr
        _ ≤ 1 / (1 / 2) := by gcongr
        _ = 2 := by norm_num

/-- Lower bound for `Γ(b + iU)`, `0 < b ≤ 1`, `|U| ≥ 1/2`, from the reflection formula. -/
lemma Gamma_lower_bound {b U : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (hU : 1 / 2 ≤ |U|) :
    (1 / 2) * Real.exp (-(Real.pi * |U|)) ≤
      ‖Complex.Gamma ((b : ℂ) + (U : ℂ) * Complex.I)‖ := by
  set z : ℂ := (b : ℂ) + (U : ℂ) * Complex.I with hz
  have hzre : z.re = b := by simp [hz]
  have hzim : z.im = U := by simp [hz]
  have hrefl := Complex.Gamma_mul_Gamma_one_sub z
  have hsin : ‖Complex.sin ((Real.pi : ℂ) * z)‖ ≤ 2 * Real.exp (Real.pi * |U|) := by
    have h := norm_sin_le_exp ((Real.pi : ℂ) * z)
    have him : ((Real.pi : ℂ) * z).im = Real.pi * U := by
      simp [Complex.mul_im, hzim]
    rw [him] at h
    refine le_trans h ?_
    have : |Real.pi * U| = Real.pi * |U| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
    rw [this]
  have hsinzero : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := by
    intro h
    rw [Complex.sin_eq_zero_iff] at h
    obtain ⟨k, hk⟩ := h
    have hπne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    have hk' : z = (k : ℂ) := by
      have := hk
      field_simp [hπne] at this
      exact this
    have him0 : z.im = 0 := by rw [hk']; simp
    rw [hzim] at him0
    rw [him0] at hU
    norm_num at hU
  have hG1 : ‖Complex.Gamma (1 - z)‖ ≤ 2 := by
    have h1sub : (1 - z) = (((1 - b : ℝ)) : ℂ) + (((-U : ℝ)) : ℂ) * Complex.I := by
      simp only [hz]; push_cast; ring
    rw [h1sub]
    apply norm_Gamma_le_two_of_re_mem (y := 1 - b) (U := -U) (by linarith) (by linarith)
    simpa using hU
  have hG1ne : Complex.Gamma (1 - z) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro m hm
    have hre := congrArg Complex.re hm
    have hre1 : (1 - z).re = 1 - b := by simp [hzre]
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    have : (m : ℝ) = 0 := by
      have hge : 0 ≤ 1 - b := by linarith
      have : (1 - b) + (m : ℝ) = 0 := by linarith
      have hm0 : (m : ℝ) = 0 := by linarith
      exact hm0
    have hm0 : m = 0 := by exact_mod_cast this
    subst hm0
    have him := congrArg Complex.im hm
    have him1 : (1 - z).im = -U := by simp [hzim]
    simp only [Complex.neg_im, Complex.natCast_im, him1] at him
    have hU0 : U = 0 := by linarith
    rw [hU0] at hU
    norm_num at hU
  have hG1pos : 0 < ‖Complex.Gamma (1 - z)‖ := norm_pos_iff.mpr hG1ne
  have hnormeq : ‖Complex.Gamma z‖ * ‖Complex.Gamma (1 - z)‖ =
      Real.pi / ‖Complex.sin ((Real.pi : ℂ) * z)‖ := by
    have h := congrArg norm hrefl
    simpa [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos] using h
  have hsinpos : 0 < ‖Complex.sin ((Real.pi : ℂ) * z)‖ := norm_pos_iff.mpr hsinzero
  have hprod : Real.pi / (2 * Real.exp (Real.pi * |U|)) ≤
      ‖Complex.Gamma z‖ * ‖Complex.Gamma (1 - z)‖ := by
    rw [hnormeq]
    exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by positivity) hsin
  have hdiv1 : Real.pi / (2 * Real.exp (Real.pi * |U|)) / ‖Complex.Gamma (1 - z)‖ ≤
      ‖Complex.Gamma z‖ := by
    have h := div_le_div_of_nonneg_right hprod (le_of_lt hG1pos)
    have hsimp : ‖Complex.Gamma z‖ * ‖Complex.Gamma (1 - z)‖ / ‖Complex.Gamma (1 - z)‖ =
        ‖Complex.Gamma z‖ := by
      field_simp [hG1pos.ne']
    rwa [hsimp] at h
  have hdiv2 : Real.pi / (2 * Real.exp (Real.pi * |U|)) / 2 ≤
      Real.pi / (2 * Real.exp (Real.pi * |U|)) / ‖Complex.Gamma (1 - z)‖ := by
    exact div_le_div_of_nonneg_left (by positivity) hG1pos hG1
  refine le_trans ?_ (le_trans hdiv2 hdiv1)
  have h1 : Real.pi / (2 * Real.exp (Real.pi * |U|)) / 2 =
      (Real.pi / 4) * Real.exp (-(Real.pi * |U|)) := by
    rw [Real.exp_neg]
    field_simp
    ring
  rw [h1]
  have hπ4 : (1 / 2 : ℝ) ≤ Real.pi / 4 := by linarith [Real.pi_gt_three]
  have hexp : 0 ≤ Real.exp (-(Real.pi * |U|)) := Real.exp_nonneg _
  nlinarith


/-! ## The values of `ζ` on the line `Re s = 2` -/

lemma sum_range_inv_add_two_sq_le (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 ≤ 3 / 4 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    norm_num
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Finset.sum_range_succ']
    rw [show (1 : ℝ) / (((0 : ℕ) + 2 : ℕ) : ℝ) ^ 2 = 1 / 4 by norm_num]
    have htel := Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) M
    have hstep : ∑ k ∈ Finset.range M, (1 : ℝ) / (((k + 1) + 2 : ℕ) : ℝ) ^ 2 ≤
        ∑ k ∈ Finset.range M, ((1 : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hk3 : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) := by positivity
      have hkn : (((k + 1) + 2 : ℕ) : ℝ) = ((k + 3 : ℕ) : ℝ) := by push_cast; ring
      rw [hkn]
      have h1 : (1 : ℝ) / (((k + 3 : ℕ) : ℝ) ^ 2) ≤
          1 / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have : ((k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith
      have h2 : (1 : ℝ) / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)) =
          1 / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ) := by
        field_simp [hk2.ne', hk3.ne']
        push_cast
        ring
      linarith
    have hsum : ∑ k ∈ Finset.range M, ((1 : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ)) =
        1 / 2 - 1 / ((M + 2 : ℕ) : ℝ) := by
      have hterm : ∀ k : ℕ, ((1 : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ)) =
          ((1 : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 1 + 2 : ℕ) : ℝ)) := by
        intro k
        rw [show k + 1 + 2 = k + 3 by omega]
      rw [show ∑ k ∈ Finset.range M, ((1 : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ)) =
          ∑ k ∈ Finset.range M, ((1 : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 1 + 2 : ℕ) : ℝ)) from
        Finset.sum_congr rfl (fun k hk => hterm k)]
      rw [htel]
      norm_num
    have hnonneg : (0 : ℝ) ≤ 1 / ((M + 2 : ℕ) : ℝ) := by positivity
    have h1 := hstep
    have h2 := hsum
    linarith

lemma tsum_inv_add_two_sq_le :
    (∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) ≤ 3 / 4 := by
  apply Real.tsum_le_of_sum_le (c := 3 / 4)
  · intro n
    positivity
  · intro s
    set N := s.sup id + 1 with hN
    have hsub : s ⊆ Finset.range N := by
      intro n hn
      rw [Finset.mem_range]
      have hle : n ≤ s.sup id := Finset.le_sup (f := id) hn
      omega
    have hle : ∑ n ∈ s, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 ≤
        ∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi hni => by positivity)
    exact le_trans hle (sum_range_inv_add_two_sq_le N)

/-- `‖ζ(2 + iT)‖ ∈ [1/4, 2]`. -/
lemma zeta_two_add_mul_I_bounds (T : ℝ) :
    (1 / 4 : ℝ) ≤ ‖riemannZeta ((2 : ℂ) + (T : ℂ) * Complex.I)‖ ∧
      ‖riemannZeta ((2 : ℂ) + (T : ℂ) * Complex.I)‖ ≤ 2 := by
  set s : ℂ := (2 : ℂ) + (T : ℂ) * Complex.I with hs
  have hs1 : 1 < s.re := by simp [hs]
  have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow (s := s) hs1
  let f : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) ^ s
  have hfnorm : ∀ n, ‖f n‖ = (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    intro n
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hcast : (n : ℂ) + 1 = (((n + 1 : ℕ)) : ℂ) := by push_cast; ring
    simp only [f, norm_div, norm_one, hcast]
    have h1 : ‖(((n + 1 : ℕ) : ℂ)) ^ s‖ = (((n + 1 : ℕ) : ℝ)) ^ s.re :=
      Complex.norm_cpow_eq_rpow_re_of_pos hpos s
    rw [h1]
    have hsre : s.re = 2 := by simp [hs]
    rw [hsre]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hreal_summ : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num : (1 : ℕ) < 2)
    have h' := (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr h
    simpa [Nat.cast_add, Nat.cast_one] using h'
  have hsumm : Summable f := by
    refine Summable.of_norm_bounded hreal_summ (fun n => ?_)
    rw [hfnorm]
  have hsplit : riemannZeta s - 1 = ∑' n : ℕ, f (n + 1) := by
    rw [hzeta]
    have h0 : f 0 = 1 := by simp [f]
    have hsum := hsumm.tsum_eq_zero_add
    rw [hsum, h0]
    ring
  have hnorm : ‖riemannZeta s - 1‖ ≤ ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 := by
    rw [hsplit]
    have hsumm1 : Summable (fun n : ℕ => f (n + 1)) :=
      hsumm.comp_injective Nat.succ_injective
    calc ‖∑' n : ℕ, f (n + 1)‖ ≤ ∑' n : ℕ, ‖f (n + 1)‖ :=
          norm_tsum_le_tsum_norm hsumm1.norm
      _ = ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 := by
          apply tsum_congr
          intro n
          rw [hfnorm (n + 1)]
  have hbd : ‖riemannZeta s - 1‖ ≤ 3 / 4 := le_trans hnorm tsum_inv_add_two_sq_le
  constructor
  · have h := abs_norm_sub_norm_le (riemannZeta s) (1 : ℂ)
    rw [norm_one] at h
    have := (abs_le.mp h).1
    linarith
  · have htri := norm_add_le (riemannZeta s - 1) (1 : ℂ)
    have heq : riemannZeta s = (riemannZeta s - 1) + 1 := by ring
    rw [heq]
    calc ‖(riemannZeta s - 1) + 1‖ ≤ ‖riemannZeta s - 1‖ + ‖(1 : ℂ)‖ := htri
      _ ≤ 3 / 4 + 1 := by rw [norm_one]; linarith
      _ ≤ 2 := by norm_num

/-- Bound for `ζ(-1 + iT)` from the functional equation. -/
lemma zeta_neg_one_add_mul_I_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ,
      ‖riemannZeta ((-1 : ℂ) + (T : ℂ) * Complex.I)‖ ≤ C * (1 + T ^ 2) := by
  refine ⟨2 * Real.exp 1 * Real.pi ^ 2 + 20 * Real.exp (Real.pi / 2) + 20, by positivity, fun T => ?_⟩
  set s : ℂ := (2 : ℂ) + ((-T : ℝ) : ℂ) * Complex.I with hs
  have hsne1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [hs] at this
  have hsneg : ∀ n : ℕ, s ≠ -n := by
    intro n h
    have := congrArg Complex.re h
    simp [hs] at this
    have hn : (0 : ℝ) ≤ n := by positivity
    linarith
  have hfe := riemannZeta_one_sub hsneg hsne1
  have h1s : (1 - s) = (-1 : ℂ) + (T : ℂ) * Complex.I := by
    simp only [hs]; push_cast; ring
  rw [← h1s, hfe]
  have hsre : s.re = 2 := by simp [hs]
  have hsim : s.im = -T := by simp [hs]
  have hpref : ‖(2 : ℂ) * ((2 * (Real.pi : ℂ)) ^ (-s))‖ ≤ 1 := by
    rw [norm_mul]
    have hbase : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    have hre : (-s).re = -2 := by simp [hsre]
    rw [hre, show (2 * Real.pi) ^ (-2 : ℝ) = 1 / (2 * Real.pi) ^ 2 by
      rw [Real.rpow_neg (by positivity), Real.rpow_two]; simp [one_div]]
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
    rw [show (2 : ℝ) * (1 / (2 * Real.pi) ^ 2) = 2 / (2 * Real.pi) ^ 2 by ring,
      div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hcos : ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ ≤ 2 * Real.exp (Real.pi * |T| / 2) := by
    have h := norm_cos_le_exp ((Real.pi : ℂ) * s / 2)
    have him : ((Real.pi : ℂ) * s / 2).im = -(Real.pi * T / 2) := by
      simp [Complex.mul_im, Complex.div_ofNat_im, hsim]; ring
    rw [him] at h
    refine le_trans h ?_
    have : |-(Real.pi * T / 2)| = Real.pi * |T| / 2 := by
      rw [abs_neg, abs_div, abs_mul, abs_of_pos Real.pi_pos]
      ring
    rw [this]
  have hζ : ‖riemannZeta s‖ ≤ 2 := by
    have h := zeta_two_add_mul_I_bounds (-T)
    exact h.2
  have hsplitnorm : ‖(2 : ℂ) * ((2 * (Real.pi : ℂ)) ^ (-s)) * Complex.Gamma s *
        Complex.cos ((Real.pi : ℂ) * s / 2) * riemannZeta s‖ =
      ‖(2 : ℂ) * ((2 * (Real.pi : ℂ)) ^ (-s))‖ * ‖Complex.Gamma s‖ *
        ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ * ‖riemannZeta s‖ := by
    simp only [norm_mul]
  rw [hsplitnorm]
  by_cases hT : 1 ≤ |T|
  · have hΓ0 := GammaVertical.norm_Gamma_vertical_le_abs (a := 2) (T := -T)
      (by norm_num) (by simpa using hT)
    have hΓs : ‖Complex.Gamma s‖ ≤ Real.exp 1 * (Real.pi * |T| / 2) ^ 2 *
        Real.exp (-(Real.pi * |T| / 2)) := by
      have habs : |(-T : ℝ)| = |T| := abs_neg T
      simpa [hs, habs, Real.Gamma_two] using hΓ0
    have hexpc : Real.exp (-(Real.pi * |T| / 2)) * Real.exp (Real.pi * |T| / 2) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      simp
    set P : ℝ := (Real.pi * |T| / 2) ^ 2 with hP
    have hPnn : 0 ≤ P := by positivity
    have hbig : ‖(2 : ℂ) * ((2 * (Real.pi : ℂ)) ^ (-s))‖ * ‖Complex.Gamma s‖ *
        ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ * ‖riemannZeta s‖ ≤
        1 * (Real.exp 1 * P * Real.exp (-(Real.pi * |T| / 2))) *
          (2 * Real.exp (Real.pi * |T| / 2)) * 2 := by
      have h1 : 0 ≤ ‖Complex.Gamma s‖ := norm_nonneg _
      have h2 : 0 ≤ ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ := norm_nonneg _
      have h3 : 0 ≤ ‖riemannZeta s‖ := norm_nonneg _
      calc ‖(2 : ℂ) * ((2 * (Real.pi : ℂ)) ^ (-s))‖ * ‖Complex.Gamma s‖ *
            ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ * ‖riemannZeta s‖
          ≤ 1 * ‖Complex.Gamma s‖ * ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ * ‖riemannZeta s‖ := by
              gcongr
        _ ≤ 1 * (Real.exp 1 * P * Real.exp (-(Real.pi * |T| / 2))) *
              ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ * ‖riemannZeta s‖ := by gcongr
        _ ≤ 1 * (Real.exp 1 * P * Real.exp (-(Real.pi * |T| / 2))) *
              (2 * Real.exp (Real.pi * |T| / 2)) * ‖riemannZeta s‖ := by gcongr
        _ ≤ 1 * (Real.exp 1 * P * Real.exp (-(Real.pi * |T| / 2))) *
              (2 * Real.exp (Real.pi * |T| / 2)) * 2 := by gcongr
    refine le_trans hbig ?_
    have hrew : 1 * (Real.exp 1 * P * Real.exp (-(Real.pi * |T| / 2))) *
        (2 * Real.exp (Real.pi * |T| / 2)) * 2 =
        4 * Real.exp 1 * P * (Real.exp (-(Real.pi * |T| / 2)) * Real.exp (Real.pi * |T| / 2)) := by
      ring
    rw [hrew, hexpc, mul_one]
    have hsq : P = Real.pi ^ 2 * T ^ 2 / 4 := by
      rw [hP]
      rw [div_pow, mul_pow, sq_abs]
      norm_num
    rw [hsq]
    have hT2 : 0 ≤ T ^ 2 := sq_nonneg T
    have he1 : 0 < Real.exp 1 := Real.exp_pos 1
    have he2 : 0 < Real.exp (Real.pi / 2) := Real.exp_pos _
    nlinarith [Real.pi_gt_three, hT2, he1, he2]
  · push Not at hT
    have hΓ : ‖Complex.Gamma s‖ ≤ 1 := by
      have h := norm_Gamma_le_Gamma_re (w := s) (by simp [hsre])
      have hΓ2 : Real.Gamma s.re ≤ 1 := by
        rw [hsre]
        simp
      exact le_trans h hΓ2
    have hcos' : ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ ≤ 2 * Real.exp (Real.pi / 2) := by
      refine le_trans hcos ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      have : |T| ≤ 1 := le_of_lt hT
      nlinarith [Real.pi_pos]
    have hnormle : ‖(2 : ℂ) * ((2 * (Real.pi : ℂ)) ^ (-s))‖ * ‖Complex.Gamma s‖ *
        ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ * ‖riemannZeta s‖ ≤
        1 * 1 * (2 * Real.exp (Real.pi / 2)) * 2 := by
      have h1 : ‖(2 : ℂ) * ((2 * (Real.pi : ℂ)) ^ (-s))‖ ≤ 1 := hpref
      have h2 : 0 ≤ ‖Complex.Gamma s‖ := norm_nonneg _
      have h3 : 0 ≤ ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ := norm_nonneg _
      have h4 : 0 ≤ ‖riemannZeta s‖ := norm_nonneg _
      exact mul_le_mul (mul_le_mul (mul_le_mul h1 hΓ h2 (by norm_num)) hcos' h3 (by positivity))
        hζ h4 (by positivity)
    have hfinal : 1 * 1 * (2 * Real.exp (Real.pi / 2)) * 2 ≤
        (2 * Real.exp 1 * Real.pi ^ 2 + 20 * Real.exp (Real.pi / 2) + 20) * (1 + T ^ 2) := by
      have hC : 1 * 1 * (2 * Real.exp (Real.pi / 2)) * 2 ≤
          2 * Real.exp 1 * Real.pi ^ 2 + 20 * Real.exp (Real.pi / 2) + 20 := by
        have he1 := Real.exp_pos 1
        have he2 := Real.exp_pos (Real.pi / 2)
        nlinarith [Real.pi_gt_three]
      have hC0 : 0 < 2 * Real.exp 1 * Real.pi ^ 2 + 20 * Real.exp (Real.pi / 2) + 20 := by positivity
      have h1T : 1 ≤ 1 + T ^ 2 := by nlinarith [sq_nonneg T]
      exact le_trans hC (le_mul_of_one_le_right hC0.le h1T)
    exact le_trans hnormle hfinal


/-! ## Series bounds on the right of `Re s = 1` and crude growth on `[-1, 2]` -/

lemma summable_inv_add_one_sq :
    Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num : (1 : ℕ) < 2)
  have h' := (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr h
  simpa [Nat.cast_add, Nat.cast_one] using h'

lemma tsum_inv_add_one_sq_le :
    (∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 7 / 4 := by
  rw [summable_inv_add_one_sq.tsum_eq_zero_add]
  have h0 : (1 : ℝ) / ((0 + 1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
  rw [h0]
  have hshift : (∑' n : ℕ, (1 : ℝ) / (((n + 1) + 1 : ℕ) : ℝ) ^ 2) =
      ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 := by
    apply tsum_congr
    intro n
    have h : n + 1 + 1 = n + 2 := by omega
    rw [h]
  rw [hshift]
  linarith [tsum_inv_add_two_sq_le]

/-- For `Re s ≥ 2`, `‖ζ s‖ ≤ 2` (dominated by the convergent series). -/
lemma zeta_re_ge_two_bound {s : ℂ} (hs : 2 ≤ s.re) : ‖riemannZeta s‖ ≤ 2 := by
  have hs1 : 1 < s.re := by linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
  have hnorm : ∀ n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ =
      (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ s.re := by
    intro n
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hcast : (n : ℂ) + 1 = (((n + 1 : ℕ)) : ℂ) := by push_cast; ring
    rw [norm_div, norm_one, hcast]
    have hbase_eq : (((n + 1 : ℕ) : ℂ)) = ((((n + 1 : ℕ) : ℝ)) : ℂ) := by push_cast; rfl
    rw [hbase_eq, Complex.norm_cpow_eq_rpow_re_of_pos hpos s]
  have hle : ∀ n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ ≤
      (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    intro n
    rw [hnorm n]
    have hbase : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.zero_le n]
    have hpow : (((n + 1 : ℕ) : ℝ)) ^ (2 : ℝ) ≤ (((n + 1 : ℕ) : ℝ)) ^ s.re :=
      Real.rpow_le_rpow_of_exponent_le hbase hs
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
  have hsummC : Summable (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) ^ s) :=
    Summable.of_norm_bounded summable_inv_add_one_sq hle
  have hsumm_norm : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖) := hsummC.norm
  calc ‖∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ s‖
      ≤ ∑' n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ := norm_tsum_le_tsum_norm hsumm_norm
    _ ≤ ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
        apply Summable.tsum_le_tsum hle hsumm_norm
        simpa using summable_inv_add_one_sq
    _ ≤ 7 / 4 := tsum_inv_add_one_sq_le
    _ ≤ 2 := by norm_num

/-- Elementary bound: `C (t+5) log(t+5) ≤ B exp(t/2)` for `t ≥ 1`. -/
lemma poly_log_le_exp_half (C : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 ≤ t →
      C * (t + 5) * Real.log (t + 5) ≤ B * Real.exp (t / 2) := by
  refine ⟨|C| * 200 + 1, by positivity, fun t ht => ?_⟩
  have hlog : Real.log (t + 5) ≤ t + 5 := Real.log_le_self (by linarith)
  have hexp : t ≤ 4 * Real.exp (t / 4) := by
    have := Real.add_one_le_exp (t / 4)
    nlinarith
  have ht3 : t + 3 ≤ 7 * Real.exp (t / 4) := by
    have h1 : (1 : ℝ) ≤ Real.exp (t / 4) := by
      rw [← Real.exp_zero, Real.exp_le_exp]
      linarith
    linarith
  have hsq : (t + 5) * (t + 5) ≤ 196 * Real.exp (t / 2) := by
    have h1 : (t + 5) ≤ 14 * Real.exp (t / 4) := by linarith
    have h2 : (t + 5) * (t + 5) ≤ (14 * Real.exp (t / 4)) * (14 * Real.exp (t / 4)) :=
      mul_le_mul h1 h1 (by linarith) (by positivity)
    have h3 : (14 * Real.exp (t / 4)) * (14 * Real.exp (t / 4)) =
        196 * Real.exp (t / 2) := by
      have := Real.exp_add (t / 4) (t / 4)
      have hsum : t / 4 + t / 4 = t / 2 := by ring
      rw [hsum] at this
      rw [this]
      ring
    linarith
  have hprod : (t + 5) * Real.log (t + 5) ≤ 196 * Real.exp (t / 2) := by
    calc (t + 5) * Real.log (t + 5) ≤ (t + 5) * (t + 5) := by
          apply mul_le_mul_of_nonneg_left hlog (by linarith)
      _ ≤ 196 * Real.exp (t / 2) := hsq
  have hprodnn : 0 ≤ (t + 5) * Real.log (t + 5) := by
    apply mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  by_cases hC : 0 ≤ C
  · have h1 : C * ((t + 5) * Real.log (t + 5)) ≤ C * (196 * Real.exp (t / 2)) :=
      mul_le_mul_of_nonneg_left hprod hC
    have h2 : C * (196 * Real.exp (t / 2)) ≤ (|C| * 200 + 1) * Real.exp (t / 2) := by
      rw [abs_of_nonneg hC]
      have := Real.exp_pos (t / 2)
      nlinarith
    have h3 : C * ((t + 5) * Real.log (t + 5)) = C * (t + 5) * Real.log (t + 5) := by ring
    rw [← h3]
    exact le_trans h1 h2
  · have hClt : C < 0 := not_le.mp hC
    have hle : C * (t + 5) * Real.log (t + 5) ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg
      · exact mul_nonpos_of_nonpos_of_nonneg hClt.le (by linarith)
      · exact Real.log_nonneg (by linarith)
    have hpos : 0 ≤ (|C| * 200 + 1) * Real.exp (t / 2) := by positivity
    linarith

/-- Exponential growth of `ζ` on the right half `0 < Re s ≤ 2`. -/
lemma zeta_growth_re_pos_half :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, 0 < s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ Real.exp (B * Real.exp (|s.im| / 2)) := by
  obtain ⟨C0, hC0pos, hΛ⟩ := XiBasic.exists_completedRiemannZeta₀_bound
  obtain ⟨B1, hB1nn, hB1⟩ := poly_log_le_exp_half C0
  refine ⟨B1 + 20, by positivity, fun s hσ hre2 him => ?_⟩
  set t := |s.im| with htdef
  have ht : 1 ≤ t := him
  have hexp1 : 1 ≤ Real.exp (t / 2) := by
    rw [← Real.exp_zero, Real.exp_le_exp]; linarith
  have ht_le_exp : t ≤ 4 * Real.exp (t / 2) := by
    have := Real.add_one_le_exp (t / 2)
    nlinarith
  have hlogbig : Real.log (6 * Real.pi) ≤ 3 := by
    rw [← Real.log_exp 3]
    apply Real.log_le_log (by positivity)
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 7
    have hcalc : (19 : ℝ) ≤ ∑ i ∈ Finset.range 7, (3 : ℝ) ^ i / (i.factorial : ℝ) := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    have hπ : 6 * Real.pi ≤ 19 := by nlinarith [Real.pi_lt_d2]
    linarith
  have hconst : ∀ K : ℝ, 1 ≤ K → K ≤ 7 → K ≤ Real.exp (2 * Real.exp (t / 2)) := by
    intro K hK1 hK7
    have hKpos : 0 < K := by linarith
    have hl : Real.log K ≤ Real.log (6 * Real.pi) := by
      apply Real.log_le_log hKpos
      nlinarith [Real.pi_gt_three]
    calc K = Real.exp (Real.log K) := (Real.exp_log hKpos).symm
      _ ≤ Real.exp (Real.log (6 * Real.pi)) := Real.exp_le_exp.mpr hl
      _ ≤ Real.exp 3 := Real.exp_le_exp.mpr hlogbig
      _ ≤ Real.exp (2 * Real.exp (t / 2)) := by
          apply Real.exp_le_exp.mpr
          have := Real.add_one_le_exp (t / 2)
          linarith
  have hsne0 : s ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [riemannZeta_eq_completedRiemannZeta₀ hsne0, norm_div]
  have hnorm_le : ‖s‖ + 3 ≤ t + 5 := by
    have h1 : ‖s‖ ≤ |s.re| + |s.im| := by
      calc ‖s‖ = ‖(s.re : ℂ) + (s.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
        _ ≤ ‖(s.re : ℂ)‖ + ‖(s.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |s.re| + |s.im| := by simp [Complex.norm_real, Real.norm_eq_abs]
    have h2 : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, hre2⟩
    rw [htdef] at *
    linarith
  have hlog_le : Real.log (‖s‖ + 3) ≤ Real.log (t + 5) :=
    Real.log_le_log (by positivity) hnorm_le
  have hΛs : ‖completedRiemannZeta₀ s‖ ≤ Real.exp (B1 * Real.exp (t / 2)) := by
    refine le_trans (hΛ s) (Real.exp_le_exp.mpr ?_)
    have := hB1 t ht
    have hprod : C0 * (‖s‖ + 3) * Real.log (‖s‖ + 3) ≤ C0 * (t + 5) * Real.log (t + 5) := by
      have hC0 := hC0pos.le
      have h1 : (‖s‖ + 3) * Real.log (‖s‖ + 3) ≤ (t + 5) * Real.log (t + 5) := by
        apply mul_le_mul hnorm_le hlog_le (Real.log_nonneg (by linarith [norm_nonneg s])) (by linarith)
      nlinarith
    linarith
  have hnum : ‖completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)‖ ≤
      Real.exp ((B1 + 4) * Real.exp (t / 2)) := by
    have hs1 : 1 ≤ ‖s‖ := by
      have := Complex.abs_im_le_norm s
      simpa [htdef] using le_trans ht this
    have hs2 : 1 ≤ ‖1 - s‖ := by
      have him' : (1 - s).im = -s.im := by simp
      have := Complex.abs_im_le_norm (1 - s)
      have h2 : |s.im| ≤ ‖1 - s‖ := by simpa [him', abs_neg] using this
      rw [← htdef] at h2
      exact le_trans ht h2
    have hsub : ‖completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)‖ ≤
        ‖completedRiemannZeta₀ s‖ + 1 / ‖s‖ + 1 / ‖1 - s‖ := by
      calc ‖completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)‖
          ≤ ‖completedRiemannZeta₀ s - 1 / s‖ + ‖1 / (1 - s)‖ := norm_sub_le _ _
        _ ≤ ‖completedRiemannZeta₀ s‖ + ‖1 / s‖ + ‖1 / (1 - s)‖ := by
            have := norm_sub_le (completedRiemannZeta₀ s) (1 / s)
            linarith [norm_nonneg (1 / (1 - s))]
        _ = ‖completedRiemannZeta₀ s‖ + 1 / ‖s‖ + 1 / ‖1 - s‖ := by
            rw [norm_div, norm_one, norm_div, norm_one]
    have h1s : 1 / ‖s‖ ≤ 1 := by rw [div_le_one (by linarith)]; exact hs1
    have h1s' : 1 / ‖1 - s‖ ≤ 1 := by rw [div_le_one (by linarith)]; exact hs2
    have hE2 : 3 ≤ Real.exp (2 * Real.exp (t / 2)) := hconst 3 (by norm_num) (by norm_num)
    have hExpLe : Real.exp (B1 * Real.exp (t / 2)) ≤
        Real.exp ((B1 + 2) * Real.exp (t / 2)) := by
      apply Real.exp_le_exp.mpr
      have := Real.exp_pos (t / 2)
      nlinarith
    have hE1 : (1 : ℝ) ≤ Real.exp ((B1 + 2) * Real.exp (t / 2)) := by
      rw [← Real.exp_zero, Real.exp_le_exp]; positivity
    have hstep : ‖completedRiemannZeta₀ s‖ + 1 / ‖s‖ + 1 / ‖1 - s‖ ≤
        3 * Real.exp ((B1 + 2) * Real.exp (t / 2)) := by linarith
    have hmul : 3 * Real.exp ((B1 + 2) * Real.exp (t / 2)) ≤
        Real.exp (2 * Real.exp (t / 2)) * Real.exp ((B1 + 2) * Real.exp (t / 2)) :=
      mul_le_mul_of_nonneg_right hE2 (Real.exp_nonneg _)
    calc ‖completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)‖
        ≤ ‖completedRiemannZeta₀ s‖ + 1 / ‖s‖ + 1 / ‖1 - s‖ := hsub
      _ ≤ 3 * Real.exp ((B1 + 2) * Real.exp (t / 2)) := hstep
      _ ≤ Real.exp (2 * Real.exp (t / 2)) * Real.exp ((B1 + 2) * Real.exp (t / 2)) := hmul
      _ = Real.exp ((B1 + 4) * Real.exp (t / 2)) := by
          rw [← Real.exp_add]; ring_nf
  have hden : (1 / (2 * Real.pi)) * Real.exp (-(2 * Real.exp (t / 2))) ≤
      ‖(Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)‖ := by
    rw [norm_mul]
    have hπ : ‖(Real.pi : ℂ) ^ (-s / 2)‖ = Real.pi ^ (-(s.re) / 2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (x := Real.pi) Real.pi_pos (-s / 2)]
      simp
    have hπ1 : (1 : ℝ) / Real.pi ≤ Real.pi ^ (-(s.re) / 2) := by
      have hge : Real.pi ^ (-1 : ℝ) ≤ Real.pi ^ (-(s.re) / 2) := by
        apply Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three])
        linarith
      simpa [Real.rpow_neg_one] using hge
    have hΓ : (1 / 2) * Real.exp (-(2 * Real.exp (t / 2))) ≤ ‖Complex.Gamma (s / 2)‖ := by
      have h := Gamma_lower_bound (b := s.re / 2) (U := s.im / 2)
        (by linarith) (by linarith) (by
          have hdiv : |s.im / 2| = t / 2 := by
            rw [abs_div, htdef]; norm_num
          rw [hdiv]; linarith)
      have hs2eq : s / 2 = ((s.re / 2 : ℝ) : ℂ) + ((s.im / 2 : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [← hs2eq] at h
      refine le_trans ?_ h
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      have hdiv : |s.im / 2| = t / 2 := by rw [abs_div, htdef]; norm_num
      rw [hdiv]
      have hpiExp : Real.pi * (t / 2) ≤ 2 * Real.exp (t / 2) := by
        have h2 : Real.pi * (t / 2) ≤ 2 * t := by nlinarith [Real.pi_lt_four]
        have h3 : t ≤ Real.exp (t / 2) := by
          have hsum := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ t / 2) 3
          simp [Finset.sum_range_succ, Nat.factorial] at hsum
          nlinarith
        linarith
      linarith [hpiExp]
    calc (1 / (2 * Real.pi)) * Real.exp (-(2 * Real.exp (t / 2)))
        = (1 / Real.pi) * ((1 / 2) * Real.exp (-(2 * Real.exp (t / 2)))) := by ring
      _ ≤ Real.pi ^ (-(s.re) / 2) * ‖Complex.Gamma (s / 2)‖ := by
          apply mul_le_mul hπ1 hΓ (by positivity) (by positivity)
      _ = ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Complex.Gamma (s / 2)‖ := by rw [hπ]
  have hdenpos : 0 < ‖(Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)‖ := by
    have h1 := hden
    have h2 := Real.exp_pos (-(2 * Real.exp (t / 2)))
    have h3 : (0 : ℝ) < (1 / (2 * Real.pi)) * Real.exp (-(2 * Real.exp (t / 2))) := by positivity
    linarith
  have hinv : 1 / ‖(Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)‖ ≤
      (2 * Real.pi) * Real.exp (2 * Real.exp (t / 2)) := by
    have h1 := hden
    have h2 : (0 : ℝ) < (1 / (2 * Real.pi)) * Real.exp (-(2 * Real.exp (t / 2))) := by positivity
    have h3 : 1 / ‖(Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)‖ ≤
        1 / ((1 / (2 * Real.pi)) * Real.exp (-(2 * Real.exp (t / 2)))) :=
      one_div_le_one_div_of_le h2 h1
    refine le_trans h3 ?_
    have hne : Real.exp (-(2 * Real.exp (t / 2))) ≠ 0 := Real.exp_ne_zero _
    field_simp [hne]
    rw [← Real.exp_add]
    ring_nf
    simp
  have hprodbound : ‖completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)‖ /
        ‖(Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)‖ ≤
        Real.exp ((B1 + 4) * Real.exp (t / 2)) *
          ((2 * Real.pi) * Real.exp (2 * Real.exp (t / 2))) := by
    rw [div_eq_mul_inv]
    have hinv' : ‖(Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)‖⁻¹ ≤
        (2 * Real.pi) * Real.exp (2 * Real.exp (t / 2)) := by
      simpa [one_div] using hinv
    exact mul_le_mul hnum hinv' (by positivity) (Real.exp_nonneg _)
  refine le_trans hprodbound ?_
  have h2π : 2 * Real.pi ≤ Real.exp (2 * Real.exp (t / 2)) := by
    apply hconst (2 * Real.pi) (by linarith [Real.pi_gt_three])
      (by nlinarith [Real.pi_lt_d2])
  calc Real.exp ((B1 + 4) * Real.exp (t / 2)) *
        ((2 * Real.pi) * Real.exp (2 * Real.exp (t / 2)))
      ≤ Real.exp ((B1 + 4) * Real.exp (t / 2)) *
          (Real.exp (2 * Real.exp (t / 2)) * Real.exp (2 * Real.exp (t / 2))) := by
        gcongr
    _ = Real.exp ((B1 + 8) * Real.exp (t / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp ((B1 + 20) * Real.exp (t / 2)) := by
        apply Real.exp_le_exp.mpr
        have := Real.exp_pos (t / 2)
        nlinarith

/-- Crude double-exponential growth of `ζ` on the strip `-1 ≤ Re s ≤ 2`. -/
lemma zeta_crude_growth :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ Real.exp (B * Real.exp (|s.im| / 2)) := by
  obtain ⟨Bp, hBpnn, hBp⟩ := zeta_growth_re_pos_half
  refine ⟨Bp + 20, by positivity, fun s hre1 hre2 him => ?_⟩
  by_cases hσ : 0 < s.re
  · exact le_trans (hBp s hσ hre2 him) (by
      apply Real.exp_le_exp.mpr
      have := Real.exp_pos (|s.im| / 2)
      nlinarith)
  · push Not at hσ
    set s' : ℂ := 1 - s with hs'
    have hs're1 : 1 ≤ s'.re := by simp [hs']; linarith
    have hs're2 : s'.re ≤ 2 := by simp [hs']; linarith
    have hs'im : |s'.im| = |s.im| := by
      have : s'.im = -s.im := by simp [hs']
      rw [this, abs_neg]
    have hs'ne1 : s' ≠ 1 := by
      intro h
      have him1 := congrArg Complex.im h
      simp [hs'] at him1
      have h0 : |s.im| = 0 := by rw [him1]; simp
      linarith
    have hs'neg : ∀ n : ℕ, s' ≠ -n := by
      intro n h
      have hre := congrArg Complex.re h
      simp [hs'] at hre
      have : (0 : ℝ) ≤ n := by positivity
      linarith
    have hfe := riemannZeta_one_sub hs'neg hs'ne1
    have h1s : 1 - s' = s := by simp [hs']
    rw [h1s] at hfe
    rw [hfe]
    simp only [norm_mul]
    set t := |s.im| with htdef
    have ht : 1 ≤ t := him
    have hexp1 : 1 ≤ Real.exp (t / 2) := by
      rw [← Real.exp_zero, Real.exp_le_exp]; linarith
    have hpref : ‖(2 : ℂ) * ((2 * (Real.pi : ℂ)) ^ (-s'))‖ ≤ 1 := by
      rw [norm_mul]
      have hbase : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
      rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos (x := 2 * Real.pi) (by positivity) (-s')]
      have hre : (-s').re = -(s'.re) := by simp
      rw [hre]
      have hge : (2 * Real.pi) ^ (-(s'.re)) ≤ (2 * Real.pi) ^ (-1 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three])
        linarith
      have h2 : (2 * Real.pi) ^ (-1 : ℝ) = 1 / (2 * Real.pi) := by
        rw [Real.rpow_neg_one]; simp [one_div]
      rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
      calc 2 * (2 * Real.pi) ^ (-(s'.re))
          ≤ 2 * (2 * Real.pi) ^ (-1 : ℝ) := by
            apply mul_le_mul_of_nonneg_left hge (by norm_num)
        _ = 2 / (2 * Real.pi) := by rw [h2]; ring
        _ ≤ 1 := by
            rw [div_le_one (by positivity)]
            linarith [Real.pi_gt_three]
    have hΓ : ‖Complex.Gamma s'‖ ≤ 1 := by
      have h := norm_Gamma_le_Gamma_re (w := s') (by linarith [hs're1])
      have hΓ2 : Real.Gamma s'.re ≤ 1 := ZC.Gamma_le_one_Icc hs're1 hs're2
      exact le_trans h hΓ2
    have hcos : ‖Complex.cos ((Real.pi : ℂ) * s' / 2)‖ ≤ Real.exp (12 * Real.exp (t / 2)) := by
      have h := norm_cos_le_exp ((Real.pi : ℂ) * s' / 2)
      have himarg : ((Real.pi : ℂ) * s' / 2).im = Real.pi * (-s.im) / 2 := by
        simp [Complex.mul_im, Complex.div_ofNat_im, hs']
      rw [himarg] at h
      refine le_trans h ?_
      have habsarg : |Real.pi * -s.im / 2| = Real.pi * |s'.im| / 2 := by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_neg, hs'im, ← htdef]
        norm_num
      rw [habsarg]
      have h2 : 2 * Real.exp (Real.pi * |s'.im| / 2) ≤ Real.exp (12 * Real.exp (t / 2)) := by
        rw [show 2 * Real.exp (Real.pi * |s'.im| / 2) =
            Real.exp (Real.log 2 + Real.pi * |s'.im| / 2) by
          rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)]]
        rw [Real.exp_le_exp]
        have habs : |s'.im| = t := by rw [hs'im, htdef]
        rw [habs]
        have h1 : Real.pi * t / 2 ≤ 2 * t := by nlinarith [Real.pi_lt_four]
        have hle : t ≤ 4 * Real.exp (t / 2) := by
          have := Real.add_one_le_exp (t / 2); nlinarith
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith
        have hexp1' : 1 ≤ Real.exp (t / 2) := hexp1
        linarith
      exact h2
    have hζ' : ‖riemannZeta s'‖ ≤ Real.exp (Bp * Real.exp (t / 2)) := by
      have h := hBp s' (by linarith) hs're2 (by rw [hs'im, htdef]; exact ht)
      simpa [hs'im] using h
    have hconst1 : (1 : ℝ) ≤ Real.exp (2 * Real.exp (t / 2)) := by
      rw [← Real.exp_zero, Real.exp_le_exp]; positivity
    have hpref2 : ‖(2 : ℂ)‖ * ‖((2 * (Real.pi : ℂ)) ^ (-s'))‖ ≤ 1 := by
      rw [← norm_mul]
      exact hpref
    have hE12 : 0 ≤ Real.exp (12 * Real.exp (t / 2)) := Real.exp_nonneg _
    have hEB : 0 ≤ Real.exp (Bp * Real.exp (t / 2)) := Real.exp_nonneg _
    calc ‖(2 : ℂ)‖ * ‖((2 * (Real.pi : ℂ)) ^ (-s'))‖ * ‖Complex.Gamma s'‖ *
          ‖Complex.cos ((Real.pi : ℂ) * s' / 2)‖ * ‖riemannZeta s'‖
        ≤ 1 * 1 * Real.exp (12 * Real.exp (t / 2)) * Real.exp (Bp * Real.exp (t / 2)) := by
          gcongr
      _ = Real.exp (12 * Real.exp (t / 2)) * Real.exp (Bp * Real.exp (t / 2)) := by ring
      _ ≤ Real.exp (2 * Real.exp (t / 2)) * Real.exp (12 * Real.exp (t / 2)) *
            Real.exp (Bp * Real.exp (t / 2)) := by
          have h := hconst1
          have hmulnn : 0 ≤ Real.exp (12 * Real.exp (t / 2)) * Real.exp (Bp * Real.exp (t / 2)) :=
            mul_nonneg hE12 hEB
          nlinarith [Real.exp_pos (2 * Real.exp (t / 2)), hmulnn]
      _ = Real.exp ((Bp + 14) * Real.exp (t / 2)) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((Bp + 20) * Real.exp (t / 2)) := by
          apply Real.exp_le_exp.mpr
          have := Real.exp_pos (t / 2)
          nlinarith

end ZetaStripGrowth
