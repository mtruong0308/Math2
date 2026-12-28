import MellinPerron

/-!
# The classical 3-4-1 inequality for `ζ'/ζ` on `Re s > 1`

This file proves, from the von Mangoldt Dirichlet series for `-ζ'/ζ` on `Re s > 1`
(`WeilMP.neg_logDeriv_eq_tsum`), the elementary trigonometric inequality

  `0 ≤ Re(3 (-ζ'/ζ)(σ) + 4 (-ζ'/ζ)(σ + i t) + (-ζ'/ζ)(σ + 2 i t))`   (σ > 1)

together with its immediate half-plane consequences.
-/

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilZeroFree

open WeilEF

/-- The von Mangoldt weights as complex numbers. -/
noncomputable def fΛ : ℕ → ℂ := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)

lemma neg_logDeriv_eq_tsum_fΛ {s : ℂ} (hs : 1 < s.re) :
    -logDeriv riemannZeta s = ∑' n : ℕ, LSeries.term fΛ s n :=
  WeilMP.neg_logDeriv_eq_tsum hs

lemma vonMangoldt_zero : ArithmeticFunction.vonMangoldt 0 = 0 :=
  WeilMP.vonMangoldt_zero

/-- Real part of the `n`-th Dirichlet term of `-ζ'/ζ(σ + i t)`. -/
lemma re_term_fΛ (n : ℕ) (σ t : ℝ) :
    (LSeries.term fΛ ((σ : ℂ) + (t : ℂ) * I) n).re
      = (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ) *
          Real.cos (t * Real.log n) := by
  by_cases hn : n = 0
  · subst hn
    simp [LSeries.term]
  · have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [LSeries.term_of_ne_zero hn]
    simp only [fΛ]
    rw [Complex.cpow_def_of_ne_zero hnC, WeilMP.complex_log_natCast n]
    rw [div_eq_mul_inv, ← Complex.exp_neg]
    have harg : -((Real.log n : ℂ) * ((σ : ℂ) + (t : ℂ) * I))
        = (Real.log n : ℂ) * -((σ : ℂ) + (t : ℂ) * I) := by ring
    rw [harg]
    have hargre : (((Real.log n : ℂ) * -((σ : ℂ) + (t : ℂ) * I))).re
        = -(σ * Real.log n) := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_one,
        zero_add, add_zero, mul_zero, sub_zero]
      ring
    have hargim : (((Real.log n : ℂ) * -((σ : ℂ) + (t : ℂ) * I))).im
        = -(t * Real.log n) := by
      simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_one,
        zero_add, add_zero, mul_zero, sub_zero]
      ring
    have hexp : Real.exp (-(σ * Real.log n)) = (n : ℝ) ^ (-σ) := by
      rw [Real.rpow_def_of_pos hnpos]
      congr 1
      ring
    have hre_exp : (Complex.exp ((Real.log n : ℂ) * -((σ : ℂ) + (t : ℂ) * I))).re
        = (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n) := by
      rw [Complex.exp_re, hargre, hargim, Real.cos_neg, hexp]
    rw [Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre_exp]
    ring

/-- The 3-4-1 trigonometric identity. -/
lemma three_add_four_cos_add_cos_two (x : ℝ) :
    3 + 4 * Real.cos x + Real.cos (2 * x) = 2 * (1 + Real.cos x) ^ 2 := by
  have h := Real.cos_two_mul x
  nlinarith

lemma re_three_linear (x y z : ℂ) :
    (3 * x + 4 * y + z).re = 3 * x.re + 4 * y.re + z.re := by
  simp [Complex.add_re, Complex.mul_re]

/-- Summability of the von Mangoldt Dirichlet series on `Re s > 1`. -/
lemma summable_term_fΛ {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => LSeries.term fΛ s n) := by
  have h := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  change Summable (fun n : ℕ => LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) s n) at h
  exact h

/-- **The 3-4-1 inequality** on `Re s > 1`:
`0 ≤ Re(3 (-ζ'/ζ)(σ) + 4 (-ζ'/ζ)(σ + i t) + (-ζ'/ζ)(σ + 2 i t))`. -/
theorem three_four_one {σ t : ℝ} (hσ : 1 < σ) :
    0 ≤ (3 * (-logDeriv riemannZeta (σ : ℂ))
      + 4 * (-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I))
      + (-logDeriv riemannZeta ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I))).re := by
  have hσ1 : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hσ2 : 1 < ((σ : ℂ) + (t : ℂ) * I).re := by simpa using hσ
  have hσ3 : 1 < ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I).re := by simpa using hσ
  have hA := neg_logDeriv_eq_tsum_fΛ hσ1
  have hB := neg_logDeriv_eq_tsum_fΛ hσ2
  have hC := neg_logDeriv_eq_tsum_fΛ hσ3
  have sA := summable_term_fΛ hσ1
  have sB := summable_term_fΛ hσ2
  have sC := summable_term_fΛ hσ3
  let a : ℕ → ℂ := fun n => LSeries.term fΛ (σ : ℂ) n
  let b : ℕ → ℂ := fun n => LSeries.term fΛ ((σ : ℂ) + (t : ℂ) * I) n
  let c : ℕ → ℂ := fun n => LSeries.term fΛ ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) n
  have hsA : Summable a := sA
  have hsB : Summable b := sB
  have hsC : Summable c := sC
  have hcomb : 3 * (-logDeriv riemannZeta (σ : ℂ))
      + 4 * (-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I))
      + (-logDeriv riemannZeta ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I))
      = ∑' n : ℕ, (3 * a n + 4 * b n + c n) := by
    rw [hA, hB, hC]
    have h1 : 3 * ∑' n, a n = ∑' n, 3 * a n := tsum_mul_left.symm
    have h2 : 4 * ∑' n, b n = ∑' n, 4 * b n := tsum_mul_left.symm
    rw [h1, h2]
    rw [← (hsA.mul_left 3).tsum_add (hsB.mul_left 4)]
    rw [← ((hsA.mul_left 3).add (hsB.mul_left 4)).tsum_add hsC]
  have hsum : Summable (fun n : ℕ => 3 * a n + 4 * b n + c n) :=
    ((hsA.mul_left 3).add (hsB.mul_left 4)).add hsC
  rw [hcomb, Complex.re_tsum hsum]
  refine tsum_nonneg fun n => ?_
  have hre : (3 * a n + 4 * b n + c n).re
      = (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ) *
          (3 + 4 * Real.cos (t * Real.log n)
            + Real.cos (2 * (t * Real.log n))) := by
    rw [re_three_linear]
    have ha : (a n).re = (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ) := by
      simp only [a]
      simpa using re_term_fΛ n σ 0
    have hb : (b n).re = (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ) *
        Real.cos (t * Real.log n) := by
      simp only [b]
      exact re_term_fΛ n σ t
    have hc : (c n).re = (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ) *
        Real.cos (2 * t * Real.log n) := by
      simp only [c]
      exact re_term_fΛ n σ (2 * t)
    rw [ha, hb, hc]
    rw [show 2 * t * Real.log n = 2 * (t * Real.log n) from by ring]
    ring
  rw [hre]
  have hcos := three_add_four_cos_add_cos_two (t * Real.log n)
  have hnonneg : 0 ≤ 3 + 4 * Real.cos (t * Real.log n)
      + Real.cos (2 * (t * Real.log n)) := by
    rw [hcos]
    nlinarith [sq_nonneg (1 + Real.cos (t * Real.log n))]
  have hpow : 0 ≤ (n : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hΛ : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) :=
    ArithmeticFunction.vonMangoldt_nonneg
  exact mul_nonneg (mul_nonneg hΛ hpow) hnonneg

/-- `‖logDeriv ζ(σ+i t)‖` is bounded by the positive Dirichlet sum `∑ Λ(n)n^{-σ}`. -/
lemma norm_logDeriv_le_sum {σ t : ℝ} (hσ : 1 < σ) :
    ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ) := by
  have hs : 1 < (((σ : ℂ) + (t : ℂ) * I)).re := by simpa using hσ
  have hsum := summable_term_fΛ hs
  have hF := neg_logDeriv_eq_tsum_fΛ hs
  calc ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖
      = ‖∑' n : ℕ, LSeries.term fΛ ((σ : ℂ) + (t : ℂ) * I) n‖ := by
        rw [← hF, norm_neg]
    _ ≤ ∑' n : ℕ, ‖LSeries.term fΛ ((σ : ℂ) + (t : ℂ) * I) n‖ :=
        norm_tsum_le_tsum_norm hsum.norm
    _ = ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ) := by
        apply tsum_congr
        intro n
        rw [LSeries.norm_term_eq]
        by_cases hn : n = 0
        · simp [hn]
        · rw [if_neg hn]
          simp [fΛ, Complex.norm_real, Real.norm_eq_abs,
            ArithmeticFunction.vonMangoldt_nonneg, abs_of_nonneg, Complex.add_re,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
          rw [Real.rpow_neg (Nat.cast_nonneg n) σ, div_eq_mul_inv]

/-- The real part of `-ζ'/ζ(σ)` equals the positive Dirichlet sum `∑ Λ(n)n^{-σ}`. -/
lemma re_neg_logDeriv_eq_sum {σ : ℝ} (hσ : 1 < σ) :
    (-logDeriv riemannZeta (σ : ℂ)).re =
      ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ) := by
  have hs : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hsum := summable_term_fΛ hs
  rw [neg_logDeriv_eq_tsum_fΛ hs, Complex.re_tsum hsum]
  apply tsum_congr
  intro n
  have h := re_term_fΛ n σ 0
  have harg : ((σ : ℂ) + ((0 : ℝ) : ℂ) * I) = (σ : ℂ) := by simp
  rw [harg] at h
  simpa using h

/-- **Half-plane consequence of 3-4-1**: for `σ > 1` and any `t`,
`Re ζ'/ζ(σ + i t) ≤ Re(-ζ'/ζ(σ))`. -/
theorem re_logDeriv_le_neg_logDeriv_re {σ t : ℝ} (hσ : 1 < σ) :
    (logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re ≤
      (-logDeriv riemannZeta (σ : ℂ)).re := by
  have h := three_four_one (σ := σ) (t := t) hσ
  set A : ℝ := (-logDeriv riemannZeta (σ : ℂ)).re with hAdef
  set B : ℝ := (-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re with hBdef
  set C : ℝ := (-logDeriv riemannZeta ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re with hCdef
  have hre : (3 * (-logDeriv riemannZeta (σ : ℂ))
      + 4 * (-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I))
      + (-logDeriv riemannZeta ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I))).re
      = 3 * A + 4 * B + C := by
    rw [re_three_linear]
  rw [hre] at h
  have hCnorm : ‖(-logDeriv riemannZeta ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I))‖
      ≤ ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ) := by
    simpa using norm_logDeriv_le_sum (σ := σ) (t := 2 * t) hσ
  have hAsum : A = ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ) :=
    re_neg_logDeriv_eq_sum hσ
  have hCle : C ≤ A := by
    rw [hCdef]
    calc (-logDeriv riemannZeta ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re
        ≤ ‖(-logDeriv riemannZeta ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I))‖ :=
          Complex.re_le_norm _
      _ ≤ _ := hCnorm
      _ = A := hAsum.symm
  have hB : -A ≤ B := by
    have h1 : -‖(-logDeriv riemannZeta ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I))‖ ≤ C := by
      rw [hCdef]
      linarith [abs_re_le_norm (-logDeriv riemannZeta ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)),
        neg_abs_le (-logDeriv riemannZeta ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re]
    linarith
  have hfinal : (logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re = -B := by
    simp [hBdef]
  rw [hfinal, hAdef]
  linarith

end WeilZeroFree
