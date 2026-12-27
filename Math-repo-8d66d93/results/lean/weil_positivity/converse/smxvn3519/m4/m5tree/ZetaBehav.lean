import Mathlib
import WeilEFBase
import XiGrowth
import MellinPerron

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

set_option maxHeartbeats 1000000

namespace GoodHeight

/-! ## Elementary bounds for `Γ` -/

lemma norm_sin_le_exp_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have h2 : (2 : ℂ) * Complex.sin z = (Complex.exp (-(z * Complex.I)) - Complex.exp (z * Complex.I)) * Complex.I := by
    have h := Complex.two_sin z
    rw [show -(z * Complex.I) = -z * Complex.I by ring]
    exact h
  have hI : ‖Complex.I‖ = 1 := Complex.norm_I
  have h1 : ‖Complex.exp (-(z * Complex.I))‖ = Real.exp z.im := by
    rw [Complex.norm_exp]; congr 1; simp
  have h2' : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp]; congr 1; simp
  have hnorm : 2 * ‖Complex.sin z‖ ≤ Real.exp z.im + Real.exp (-z.im) := by
    have h := congrArg norm h2
    rw [norm_mul, norm_mul, hI, mul_one] at h
    have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2n] at h
    have hsub : ‖Complex.exp (-(z * Complex.I)) - Complex.exp (z * Complex.I)‖ ≤
        ‖Complex.exp (-(z * Complex.I))‖ + ‖Complex.exp (z * Complex.I)‖ := norm_sub_le _ _
    rw [h1, h2'] at hsub
    linarith
  have hle : Real.exp z.im + Real.exp (-z.im) ≤ 2 * Real.exp |z.im| := by
    have hA : Real.exp z.im ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (le_abs_self z.im)
    have hB : Real.exp (-z.im) ≤ Real.exp |z.im| := by
      apply Real.exp_le_exp.mpr
      have := neg_le_abs z.im
      simpa [abs_abs] using this
    linarith
  have hnonneg : 0 ≤ ‖Complex.sin z‖ := norm_nonneg _
  linarith

lemma Gamma_norm_le_Gamma_re {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz]
  let F : ℝ → ℂ := fun t => Complex.exp (-(t : ℂ)) * (t : ℂ) ^ (z - 1)
  have hInt : IntegrableOn F (Set.Ioi (0:ℝ)) := by
    have h := Complex.GammaIntegral_convergent hz
    simpa [F, Complex.GammaIntegral] using h
  have h1 := norm_integral_le_integral_norm (μ := (volume : Measure ℝ).restrict (Set.Ioi (0:ℝ))) (f := F)
  have h2 : ∫ t : ℝ in Set.Ioi (0:ℝ), ‖F t‖ =
      ∫ t : ℝ in Set.Ioi (0:ℝ), Real.exp (-t) * t ^ (z.re - 1) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : (0:ℝ) < t := by simpa [Set.mem_Ioi] using ht
    simp only [F]
    rw [norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos ht']
    have h1 : (-(t : ℂ)).re = -t := by simp
    have h2 : ((z - 1).re) = z.re - 1 := by simp
    rw [h1, h2]
  have h3 : ‖Complex.GammaIntegral z‖ ≤
      ∫ t : ℝ in Set.Ioi (0:ℝ), Real.exp (-t) * t ^ (z.re - 1) := by
    calc ‖Complex.GammaIntegral z‖ ≤ ∫ t : ℝ in Set.Ioi (0:ℝ), ‖F t‖ := by
          simpa [F, Complex.GammaIntegral] using h1
      _ = ∫ t : ℝ in Set.Ioi (0:ℝ), Real.exp (-t) * t ^ (z.re - 1) := h2
  rwa [Real.Gamma_eq_integral hz]

lemma exists_Gamma_bound_Icc (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x → x ≤ K → Real.Gamma x ≤ C := by
  have hcont : ContinuousOn Real.Gamma (Set.Icc (3:ℝ) K) := by
    intro x hx
    have hd : DifferentiableAt ℝ Real.Gamma x := Real.differentiableAt_Gamma (s := x) (by
      intro m
      have hm : (0:ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith [hx.1])
    exact hd.continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max C 1, by positivity, fun x hx1 hx2 => ?_⟩
  have h := hC x ⟨hx1, hx2⟩
  have hnn : 0 ≤ Real.Gamma x := le_of_lt (Real.Gamma_pos_of_pos (by linarith : 0 < x))
  have h1 : ‖Real.Gamma x‖ = Real.Gamma x := by
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  rw [h1] at h
  exact le_trans h (le_max_left _ _)

lemma Gamma_add_nat_mul (s : ℂ) (K : ℕ) (h : ∀ j : ℕ, j < K → s + (j : ℂ) ≠ 0) :
    Complex.Gamma (s + (K : ℂ)) = (∏ j ∈ Finset.range K, (s + (j : ℂ))) * Complex.Gamma s := by
  induction K with
  | zero => simp
  | succ K ih =>
      have hK : ∀ j : ℕ, j < K → s + (j : ℂ) ≠ 0 := fun j hj => h j (by omega)
      have hlast : s + (K : ℂ) ≠ 0 := h K (by omega)
      have heq : s + ((K + 1 : ℕ) : ℂ) = (s + (K : ℂ)) + 1 := by push_cast; ring
      rw [heq, Complex.Gamma_add_one _ hlast, ih hK]
      rw [Finset.prod_range_succ]
      ring

/-- Lower bound for `‖Γ z‖` on the vertical strip `1 ≤ Re z ≤ B`, `|Im z| ≥ 1/2`. -/
lemma Gamma_lower_bound_strip (B : ℝ) (hB : 1 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, 1 ≤ z.re → z.re ≤ B → (1/2 : ℝ) ≤ |z.im| →
      c * Real.exp (-Real.pi * |z.im|) ≤ ‖Complex.Gamma z‖ := by
  obtain ⟨K, hK⟩ := exists_nat_ge (B + 2)
  obtain ⟨C0, hC0pos, hC0⟩ := exists_Gamma_bound_Icc K
  refine ⟨Real.pi / (C0 * (2 : ℝ) ^ K), by positivity, fun z hz1 hz2 hzim => ?_⟩
  set s : ℂ := 1 - z with hs
  have hfactor : ∀ j : ℕ, j < K → s + (j : ℂ) ≠ 0 := by
    intro j hj heq
    have him : (s + (j : ℂ)).im = 0 := by rw [heq]; simp
    have him2 : (s + (j : ℂ)).im = -z.im := by simp [hs]
    have hz0 : z.im = 0 := by linarith
    rw [hz0] at hzim
    norm_num at hzim
  have hrec := Gamma_add_nat_mul s K hfactor
  have hre : (s + (K : ℂ)).re = 1 - z.re + K := by simp [hs]
  have hre_lo : 3 ≤ (s + (K : ℂ)).re := by rw [hre]; linarith
  have hre_hi : (s + (K : ℂ)).re ≤ K := by rw [hre]; linarith
  have hre_pos : 0 < (s + (K : ℂ)).re := by linarith
  have hUpper : ‖Complex.Gamma (s + (K : ℂ))‖ ≤ C0 := by
    calc ‖Complex.Gamma (s + (K : ℂ))‖
        ≤ Real.Gamma (s + (K : ℂ)).re := Gamma_norm_le_Gamma_re hre_pos
      _ ≤ C0 := hC0 _ hre_lo hre_hi
  set P : ℝ := ∏ j ∈ Finset.range K, ‖s + (j : ℂ)‖
  have hPge : ((1/2 : ℝ) ^ K) ≤ P := by
    calc ((1/2 : ℝ) ^ K) = ∏ j ∈ Finset.range K, (1/2 : ℝ) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ j ∈ Finset.range K, ‖s + (j : ℂ)‖ := by
          apply Finset.prod_le_prod
          · intro j hj; norm_num
          · intro j hj
            rw [Finset.mem_range] at hj
            have him_j : (s + (j : ℂ)).im = -z.im := by simp [hs]
            have h1 : |z.im| ≤ ‖s + (j : ℂ)‖ := by
              calc |z.im| = |(s + (j : ℂ)).im| := by rw [him_j, abs_neg]
                _ ≤ ‖s + (j : ℂ)‖ := Complex.abs_im_le_norm _
            linarith [hzim]
  have hprod_norm : ‖∏ j ∈ Finset.range K, (s + (j : ℂ))‖ = P := by
    rw [norm_prod]
  have hGammas : ‖Complex.Gamma s‖ ≤ C0 * (2 : ℝ) ^ K := by
    have h1 : ‖Complex.Gamma (s + (K : ℂ))‖ = P * ‖Complex.Gamma s‖ := by
      rw [hrec, norm_mul, hprod_norm]
    have hpowP : (1 : ℝ) ≤ (2 : ℝ) ^ K * P := by
      have hmul := mul_le_mul_of_nonneg_left hPge (by positivity : (0:ℝ) ≤ (2 : ℝ) ^ K)
      have hone : (2 : ℝ) ^ K * (1/2 : ℝ) ^ K = 1 := by
        rw [← mul_pow]; norm_num
      linarith
    have h2 : ‖Complex.Gamma s‖ ≤ (2 : ℝ) ^ K * ‖Complex.Gamma (s + (K : ℂ))‖ := by
      calc ‖Complex.Gamma s‖ = 1 * ‖Complex.Gamma s‖ := (one_mul _).symm
        _ ≤ ((2 : ℝ) ^ K * P) * ‖Complex.Gamma s‖ :=
              mul_le_mul_of_nonneg_right hpowP (norm_nonneg _)
        _ = (2 : ℝ) ^ K * (P * ‖Complex.Gamma s‖) := by ring
        _ = (2 : ℝ) ^ K * ‖Complex.Gamma (s + (K : ℂ))‖ := by rw [h1]
    have h3 := mul_le_mul_of_nonneg_left hUpper (by positivity : (0:ℝ) ≤ (2 : ℝ) ^ K)
    nlinarith
  have hrefl := Complex.Gamma_mul_Gamma_one_sub z
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := by
    intro hsin0
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hsin0
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hz : z = (k : ℂ) := by
      have := congrArg (fun w => w / (Real.pi : ℂ)) hk
      field_simp [hpi] at this
      exact this
    have him0 : z.im = 0 := by rw [hz]; simp
    rw [him0] at hzim
    norm_num at hzim
  have hmul : Complex.Gamma z * Complex.Gamma (1 - z) * Complex.sin ((Real.pi : ℂ) * z) = Real.pi := by
    rw [hrefl]
    field_simp [hsin_ne]
  have hnorm := congrArg norm hmul
  have hsin_le : ‖Complex.sin ((Real.pi : ℂ) * z)‖ ≤ Real.exp (Real.pi * |z.im|) := by
    have h := norm_sin_le_exp_im ((Real.pi : ℂ) * z)
    have harg : (((Real.pi : ℂ) * z).im) = Real.pi * z.im := by simp
    rw [harg] at h
    have habs : |Real.pi * z.im| = Real.pi * |z.im| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
    simpa [habs] using h
  have hpi_eq : ‖(Real.pi : ℂ)‖ = Real.pi := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hpi_eq] at hnorm
  have hnorm' : Real.pi = ‖Complex.Gamma z‖ * ‖Complex.Gamma s‖ *
      ‖Complex.sin ((Real.pi : ℂ) * z)‖ := by
    have h1z : (1 - z) = s := rfl
    have hnorms : ‖Complex.Gamma z * Complex.Gamma s * Complex.sin ((Real.pi : ℂ) * z)‖ = Real.pi := by
      rw [← h1z]; exact hnorm
    exact hnorms.symm.trans (by simp only [norm_mul])
  have hle : Real.pi ≤ ‖Complex.Gamma z‖ * (C0 * (2 : ℝ) ^ K) *
      Real.exp (Real.pi * |z.im|) := by
    calc Real.pi = ‖Complex.Gamma z‖ * ‖Complex.Gamma s‖ *
          ‖Complex.sin ((Real.pi : ℂ) * z)‖ := hnorm'
      _ ≤ ‖Complex.Gamma z‖ * (C0 * (2 : ℝ) ^ K) *
            Real.exp (Real.pi * |z.im|) := by
          have hsn := mul_le_mul_of_nonneg_left hsin_le
            (mul_nonneg (norm_nonneg (Complex.Gamma z)) (norm_nonneg (Complex.Gamma s)))
          have hprod_le : ‖Complex.Gamma z‖ * ‖Complex.Gamma s‖ ≤
              ‖Complex.Gamma z‖ * (C0 * (2 : ℝ) ^ K) :=
            mul_le_mul_of_nonneg_left hGammas (norm_nonneg _)
          have := mul_le_mul hprod_le hsin_le (norm_nonneg _) (by positivity)
          linarith
  have hC2pos : 0 < C0 * (2 : ℝ) ^ K := by positivity
  have hexp_pos : 0 < Real.exp (Real.pi * |z.im|) := Real.exp_pos _
  have h1 : Real.pi / (C0 * (2 : ℝ) ^ K * Real.exp (Real.pi * |z.im|)) ≤
      ‖Complex.Gamma z‖ := by
    rw [div_le_iff₀ (by positivity)]
    have hmul2 : ‖Complex.Gamma z‖ * (C0 * (2 : ℝ) ^ K * Real.exp (Real.pi * |z.im|)) =
        ‖Complex.Gamma z‖ * (C0 * (2 : ℝ) ^ K) * Real.exp (Real.pi * |z.im|) := by ring
    linarith
  have h2 : Real.pi / (C0 * (2 : ℝ) ^ K) * Real.exp (-Real.pi * |z.im|) =
      Real.pi / (C0 * (2 : ℝ) ^ K * Real.exp (Real.pi * |z.im|)) := by
    rw [show -Real.pi * |z.im| = -(Real.pi * |z.im|) by ring, Real.exp_neg]
    field_simp
  rwa [h2]

end GoodHeight

namespace GoodHeight

/-- Upper bound `‖ζ s‖ ≤ exp(C (‖s‖+3) log(‖s‖+3))` in a fixed vertical strip
`0 ≤ Re s ≤ B` away from the real axis (`1 ≤ |Im s|`). -/
lemma zeta_upper_exp (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 0 ≤ s.re → s.re ≤ B → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ Real.exp (C * (‖s‖ + 3) * Real.log (‖s‖ + 3)) := by
  obtain ⟨CΛ, hCΛpos, hΛ⟩ := XiBasic.exists_completedRiemannZeta₀_bound
  obtain ⟨cΓ, hcΓpos, hΓ⟩ := Gamma_lower_bound_strip (B / 2 + 1) (by linarith)
  let D : ℝ := 2 * Real.pi ^ (-B / 2) * cΓ
  have hDpos : 0 < D := by
    have hpi : (0 : ℝ) < Real.pi ^ (-B / 2) := Real.rpow_pos_of_pos Real.pi_pos _
    positivity
  let cD : ℝ := max 0 (-Real.log D) / (3 * Real.log 3)
  have hlog3pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hcDnonneg : 0 ≤ cD := by dsimp [cD]; positivity
  let C : ℝ := CΛ + 2 + Real.pi / 2 + cD + 1
  have hCpos : 0 < C := by
    have h2 : 0 < Real.pi / 2 := by positivity
    dsimp [C]; linarith
  refine ⟨C, hCpos, fun s hs0 hsB hsim => ?_⟩
  set R : ℝ := ‖s‖ + 3 with hRdef
  set L : ℝ := R * Real.log R with hLdef
  have hR3 : 3 ≤ R := by rw [hRdef]; linarith [norm_nonneg s]
  have hRpos : 0 < R := by linarith
  have hlogR_ge1 : 1 ≤ Real.log R := by
    have hlog3_ge1 : 1 ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 3)]
      exact Real.exp_one_lt_three.le
    exact le_trans hlog3_ge1 (Real.log_le_log (by norm_num) hR3)
  have hL_ge_R : R ≤ L := by
    rw [hLdef]
    calc R = R * 1 := (mul_one R).symm
      _ ≤ R * Real.log R := mul_le_mul_of_nonneg_left hlogR_ge1 hRpos.le
  have hL_ge3log3 : 3 * Real.log 3 ≤ L := by
    have hlogR_ge : Real.log 3 ≤ Real.log R := Real.log_le_log (by norm_num) hR3
    calc 3 * Real.log 3 ≤ R * Real.log 3 := by nlinarith [hR3, hlog3pos]
      _ ≤ R * Real.log R := mul_le_mul_of_nonneg_left hlogR_ge hRpos.le
  have hLpos : 0 < L := by linarith [hlog3pos]
  have hexpL_ge_R : R ≤ Real.exp L := by
    calc R ≤ L := hL_ge_R
      _ ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hexpL_ge_2R : 2 * R ≤ Real.exp L := by
    exact le_trans (Real.two_mul_le_exp (x := R)) (Real.exp_le_exp.mpr hL_ge_R)
  have hexpL_ge_two : (2:ℝ) ≤ Real.exp L := by
    linarith [Real.add_one_le_exp L, hL_ge_R]
  -- lower bound for the denominator
  have hz_re : (s / 2 + 1).re = s.re / 2 + 1 := by simp
  have hz_im : |(s / 2 + 1).im| = |s.im| / 2 := by
    have : (s / 2 + 1).im = s.im / 2 := by simp
    rw [this, abs_div]
    norm_num
  have hGamma := hΓ (s / 2 + 1) (by rw [hz_re]; linarith [hs0]) (by rw [hz_re]; linarith [hsB])
    (by rw [hz_im]; linarith [hsim])
  have hGamma' : cΓ * Real.exp (-Real.pi * |s.im| / 2) ≤ ‖Complex.Gamma (s / 2 + 1)‖ := by
    have h := hGamma
    rw [hz_im] at h
    convert h using 2 <;> ring
  have hden_eq : ‖(2 : ℂ) * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2 + 1)‖ =
      2 * ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Complex.Gamma (s / 2 + 1)‖ := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
  have hpi_norm : ‖(Real.pi : ℂ) ^ (-s / 2)‖ = Real.pi ^ (-s.re / 2) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    congr 1; simp
  have hpi_ge : Real.pi ^ (-B / 2) ≤ Real.pi ^ (-s.re / 2) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three])
    linarith
  have hden_lower : D * Real.exp (-Real.pi * |s.im| / 2) ≤
      ‖(2 : ℂ) * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2 + 1)‖ := by
    rw [hden_eq, hpi_norm]
    have h2 : 2 * Real.pi ^ (-B / 2) * cΓ * Real.exp (-Real.pi * |s.im| / 2) ≤
        2 * Real.pi ^ (-s.re / 2) * ‖Complex.Gamma (s / 2 + 1)‖ := by
      have h1' : 2 * Real.pi ^ (-B / 2) * (cΓ * Real.exp (-Real.pi * |s.im| / 2)) ≤
          2 * Real.pi ^ (-s.re / 2) * ‖Complex.Gamma (s / 2 + 1)‖ := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hpi_ge (by norm_num)
        · exact hGamma'
        · exact mul_nonneg hcΓpos.le (Real.exp_pos _).le
        · positivity
      linarith [h1']
    simpa [D, mul_assoc] using h2
  -- upper bound for the numerator
  have hΛL : ‖completedRiemannZeta₀ s‖ ≤ Real.exp (CΛ * L) := by
    have h := hΛ s
    have heq : CΛ * (‖s‖ + 3) * Real.log (‖s‖ + 3) = CΛ * L := by rw [hLdef, hRdef]; ring
    rwa [heq] at h
  have hEge : 1 ≤ Real.exp (CΛ * L) := Real.one_le_exp (by positivity)
  have hs_norm_le : ‖s‖ ≤ R := by rw [hRdef]; linarith
  have h1s_ge : (1:ℝ) ≤ ‖1 - s‖ := by
    have h1 : |s.im| ≤ ‖1 - s‖ := by
      have him : (1 - s).im = -s.im := by simp
      calc |s.im| = |(1 - s).im| := by rw [him, abs_neg]
        _ ≤ ‖1 - s‖ := Complex.abs_im_le_norm _
    linarith [hsim]
  have hquot : ‖s / (1 - s)‖ ≤ R := by
    rw [norm_div]
    have hpos : 0 < ‖1 - s‖ := by linarith
    calc ‖s‖ / ‖1 - s‖ ≤ ‖s‖ / 1 := by
          apply div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one h1s_ge
      _ = ‖s‖ := by ring
      _ ≤ R := hs_norm_le
  have hnum1 : ‖s * completedRiemannZeta₀ s - 1 - s / (1 - s)‖ ≤
      ‖s * completedRiemannZeta₀ s - 1‖ + ‖s / (1 - s)‖ := norm_sub_le _ _
  have hnum2 : ‖s * completedRiemannZeta₀ s - 1‖ ≤ ‖s * completedRiemannZeta₀ s‖ + 1 := by
    have h := norm_sub_le (s * completedRiemannZeta₀ s) 1
    rw [norm_one] at h
    exact h
  have hnum : ‖s * completedRiemannZeta₀ s - 1 - s / (1 - s)‖ ≤ Real.exp ((CΛ + 2) * L) := by
    have hA : ‖s * completedRiemannZeta₀ s‖ ≤ R * Real.exp (CΛ * L) := by
      rw [norm_mul]
      exact mul_le_mul hs_norm_le hΛL (norm_nonneg _) hRpos.le
    have hB : ‖s * completedRiemannZeta₀ s - 1 - s / (1 - s)‖ ≤
        R * Real.exp (CΛ * L) + 1 + R := by
      have := hnum1
      have := hnum2
      linarith
    have hC : R * Real.exp (CΛ * L) + 1 + R ≤ Real.exp ((CΛ + 2) * L) := by
      have hE : (0:ℝ) ≤ Real.exp (CΛ * L) := (Real.exp_pos _).le
      have hE1 : (1:ℝ) ≤ Real.exp (CΛ * L) := hEge
      have hR1 : (1:ℝ) ≤ R := by linarith
      have hstep1 : R * Real.exp (CΛ * L) + 1 + R ≤ 3 * R * Real.exp (CΛ * L) := by
        have hRE : R ≤ R * Real.exp (CΛ * L) := by
          calc R = R * 1 := (mul_one R).symm
            _ ≤ R * Real.exp (CΛ * L) := mul_le_mul_of_nonneg_left hE1 hRpos.le
        have h1E : (1:ℝ) ≤ Real.exp (CΛ * L) := hE1
        nlinarith
      have hstep2 : 3 * R ≤ 2 * Real.exp L := by linarith [hexpL_ge_2R]
      have hstep3 : 3 * R * Real.exp (CΛ * L) ≤ 2 * Real.exp L * Real.exp (CΛ * L) := by
        apply mul_le_mul_of_nonneg_right hstep2 hE
      have hstep4 : 2 * Real.exp L * Real.exp (CΛ * L) ≤
          Real.exp L * Real.exp L * Real.exp (CΛ * L) := by
        have h2e : (2:ℝ) ≤ Real.exp L := hexpL_ge_two
        have hprod : 2 * Real.exp L ≤ Real.exp L * Real.exp L :=
          mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
      have hstep5 : Real.exp L * Real.exp L * Real.exp (CΛ * L) = Real.exp ((CΛ + 2) * L) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      linarith [hstep1, hstep3, hstep4, hstep5]
    exact le_trans hB hC
  -- put numerator and denominator together
  have hζeq := riemannZeta_eq_mul_completedRiemannZeta₀ s
  have hζnorm : ‖riemannZeta s‖ ≤ Real.exp ((CΛ + 2) * L) /
      (D * Real.exp (-Real.pi * |s.im| / 2)) := by
    rw [hζeq, norm_div]
    have h1 : ‖s * completedRiemannZeta₀ s - 1 - s / (1 - s)‖ /
        ‖(2 : ℂ) * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2 + 1)‖ ≤
        Real.exp ((CΛ + 2) * L) /
        ‖(2 : ℂ) * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2 + 1)‖ :=
      div_le_div_of_nonneg_right hnum (norm_nonneg _)
    have h2 : Real.exp ((CΛ + 2) * L) /
        ‖(2 : ℂ) * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2 + 1)‖ ≤
        Real.exp ((CΛ + 2) * L) / (D * Real.exp (-Real.pi * |s.im| / 2)) := by
      apply div_le_div_of_nonneg_left (Real.exp_pos _).le
      · positivity
      · exact hden_lower
    exact le_trans h1 h2
  have hDinv : D⁻¹ ≤ Real.exp (cD * L) := by
    by_cases hD1 : 1 ≤ D
    · have hinv : D⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (by positivity)]; exact hD1
      have hexp : (1:ℝ) ≤ Real.exp (cD * L) := Real.one_le_exp (by positivity)
      linarith
    · push Not at hD1
      have hcD_ge : -Real.log D ≤ cD * L := by
        have hmax : -Real.log D ≤ max 0 (-Real.log D) := le_max_right _ _
        have hmul : cD * (3 * Real.log 3) = max 0 (-Real.log D) := by
          dsimp [cD]
          field_simp [ne_of_gt hlog3pos]
        calc -Real.log D ≤ max 0 (-Real.log D) := hmax
          _ = cD * (3 * Real.log 3) := hmul.symm
          _ ≤ cD * L := mul_le_mul_of_nonneg_left hL_ge3log3 hcDnonneg
      have h := Real.exp_le_exp.mpr hcD_ge
      rw [Real.exp_neg, Real.exp_log hDpos] at h
      exact h
  have hζnorm' : ‖riemannZeta s‖ ≤ Real.exp (C * L) := by
    have hexp_ne : Real.exp (-Real.pi * |s.im| / 2) ≠ 0 := Real.exp_ne_zero _
    have hrew : Real.exp ((CΛ + 2) * L) / (D * Real.exp (-Real.pi * |s.im| / 2)) =
        D⁻¹ * Real.exp ((CΛ + 2) * L + Real.pi * |s.im| / 2) := by
      have h1 : (Real.exp (-Real.pi * |s.im| / 2))⁻¹ = Real.exp (Real.pi * |s.im| / 2) := by
        rw [← Real.exp_neg]
        congr 1; ring
      rw [div_eq_mul_inv, mul_inv_rev, h1]
      rw [show Real.exp ((CΛ + 2) * L) * (Real.exp (Real.pi * |s.im| / 2) * D⁻¹)
          = (Real.exp ((CΛ + 2) * L) * Real.exp (Real.pi * |s.im| / 2)) * D⁻¹ by ring]
      rw [← Real.exp_add]
      ring
    rw [hrew] at hζnorm
    have himR : |s.im| ≤ R := le_trans (Complex.abs_im_le_norm s) hs_norm_le
    have him_le : Real.pi * |s.im| / 2 ≤ (Real.pi / 2) * L := by
      nlinarith [Real.pi_pos, hL_ge_R]
    have hexp_bound : Real.exp ((CΛ + 2) * L + Real.pi * |s.im| / 2) ≤
        Real.exp ((CΛ + 2 + Real.pi / 2) * L) := by
      apply Real.exp_le_exp.mpr
      nlinarith [him_le]
    have hmul := mul_le_mul hDinv hexp_bound (Real.exp_pos _).le (Real.exp_pos _).le
    have hval : Real.exp (cD * L) * Real.exp ((CΛ + 2 + Real.pi / 2) * L) =
        Real.exp ((cD + (CΛ + 2 + Real.pi / 2)) * L) := by
      rw [← Real.exp_add]; congr 1; ring
    have hleC : cD + (CΛ + 2 + Real.pi / 2) ≤ C := by
      dsimp [C]; linarith
    have hexpC : Real.exp ((cD + (CΛ + 2 + Real.pi / 2)) * L) ≤ Real.exp (C * L) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right hleC hLpos.le
    calc ‖riemannZeta s‖
        ≤ D⁻¹ * Real.exp ((CΛ + 2) * L + Real.pi * |s.im| / 2) := hζnorm
      _ ≤ Real.exp (cD * L) * Real.exp ((CΛ + 2 + Real.pi / 2) * L) := hmul
      _ = Real.exp ((cD + (CΛ + 2 + Real.pi / 2)) * L) := hval
      _ ≤ Real.exp (C * L) := hexpC
  have hCL : C * L = C * (‖s‖ + 3) * Real.log (‖s‖ + 3) := by
    show C * (R * Real.log R) = C * (‖s‖ + 3) * Real.log (‖s‖ + 3)
    rw [show R = ‖s‖ + 3 from hRdef]
    ring
  have h := hζnorm'
  rw [hCL] at h
  exact h

lemma zeta_at_two_lower_aux (t : ℝ) :
    (2 - Real.pi^2/6) ≤ ‖riemannZeta ((2:ℂ) + (t:ℂ)*Complex.I)‖ := by
  set s : ℂ := 2 + (t:ℂ)*Complex.I with hsdef
  have hsre : s.re = 2 := by simp [s]
  have hs1 : 1 < s.re := by rw [hsre]; norm_num
  have hζ := zeta_eq_tsum_one_div_nat_add_one_cpow (s := s) hs1
  have hbase : Summable (fun n : ℕ => 1 / ((n : ℂ)) ^ s) :=
    Complex.summable_one_div_nat_cpow.mpr hs1
  have hsum1 : Summable (fun n : ℕ => 1 / (((n : ℂ) + 1) ^ s)) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => 1 / ((n : ℂ)) ^ s) 1).mpr hbase
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hsplit : (∑' n : ℕ, 1 / (((n : ℂ) + 1) ^ s)) = 1 + ∑' n : ℕ, 1 / (((n : ℂ) + 2) ^ s) := by
    rw [hsum1.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, one_cpow, div_one]
    congr 1
    apply tsum_congr; intro n
    have hcast : (((n + 1 : ℕ) : ℂ) + 1) = (n : ℂ) + 2 := by push_cast; ring
    rw [hcast]
  have hreal : Summable (fun n : ℕ => (1:ℝ)/((n:ℝ)+2)^2) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => (1:ℝ)/(n:ℝ)^2) 2).mpr
      ((summable_one_div_nat_pow (p:=2)).mpr (by norm_num))
    simpa [Nat.cast_add, Nat.cast_ofNat] using h
  have htail_norm : (∑' n : ℕ, ‖1 / (((n : ℂ) + 2) ^ s)‖) = (∑' n : ℕ, (1:ℝ)/((n:ℝ)+2)^2) := by
    apply tsum_congr; intro n
    have hcast : ((n : ℂ) + 2) = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [norm_div, norm_one, hcast, Complex.norm_natCast_cpow_of_pos (by positivity : (0:ℕ) < n+2), hsre]
    rw [Real.rpow_two]
    push_cast
    rfl
  have hnormsum : Summable (fun n : ℕ => ‖1 / (((n : ℂ) + 2) ^ s)‖) := by
    refine hreal.congr (fun n => ?_)
    have hcast : ((n : ℂ) + 2) = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [norm_div, norm_one, hcast, Complex.norm_natCast_cpow_of_pos (by positivity : (0:ℕ) < n+2), hsre]
    rw [Real.rpow_two]
    push_cast
    rfl
  have htail_real : (∑' n : ℕ, (1:ℝ)/((n:ℝ)+2)^2) = Real.pi^2/6 - 1 := by
    have hsum0 : Summable (fun n : ℕ => (1:ℝ)/(n:ℝ)^2) := (summable_one_div_nat_pow (p:=2)).mpr (by norm_num)
    have hsum1r : Summable (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)^2) := by
      have h := (summable_nat_add_iff (f := fun n : ℕ => (1:ℝ)/(n:ℝ)^2) 1).mpr hsum0
      simpa [Nat.cast_add, Nat.cast_one] using h
    have hsplit1r : (∑' n : ℕ, (1:ℝ)/((n:ℝ)+1)^2) = 1 + ∑' n : ℕ, (1:ℝ)/((n:ℝ)+2)^2 := by
      rw [hsum1r.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_add, one_pow, div_one]
      congr 1
      apply tsum_congr
      intro n
      have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
      rw [hcast]
    have hsplit0 : (∑' n : ℕ, (1:ℝ)/(n:ℝ)^2) = 1 + ∑' n : ℕ, (1:ℝ)/((n:ℝ)+2)^2 := by
      rw [hsum0.tsum_eq_zero_add]
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
        zero_add]
      have hshift : (∑' b : ℕ, (1:ℝ)/(((b + 1 : ℕ) : ℝ))^2) =
          (∑' n : ℕ, (1:ℝ)/((n:ℝ)+1)^2) := by
        apply tsum_congr; intro n; push_cast; ring
      rw [hshift, hsplit1r]
    have hzeta2 : (∑' n : ℕ, (1:ℝ)/(n:ℝ)^2) = Real.pi^2/6 := by
      simpa using hasSum_zeta_two.tsum_eq
    rw [← hzeta2, hsplit0]
    ring
  have hbound : ‖∑' n : ℕ, 1 / (((n : ℂ) + 2) ^ s)‖ ≤ Real.pi^2/6 - 1 := by
    calc ‖∑' n : ℕ, 1 / (((n : ℂ) + 2) ^ s)‖ ≤ ∑' n : ℕ, ‖1 / (((n : ℂ) + 2) ^ s)‖ :=
          norm_tsum_le_tsum_norm hnormsum
      _ = ∑' n : ℕ, (1:ℝ)/((n:ℝ)+2)^2 := htail_norm
      _ = Real.pi^2/6 - 1 := htail_real
  have hζeq : riemannZeta s = 1 + ∑' n : ℕ, 1 / (((n : ℂ) + 2) ^ s) := by
    rw [hζ, hsplit]
  have hpi2 : Real.pi^2/6 < 2 := by
    have h := Real.pi_lt_d2
    have h2 : Real.pi^2 < (3.15:ℝ)^2 := by nlinarith [Real.pi_pos]
    norm_num at h2 ⊢
    linarith
  have htri : (1:ℝ) ≤ ‖riemannZeta s‖ + ‖∑' n : ℕ, 1 / (((n : ℂ) + 2) ^ s)‖ := by
    have hsub := norm_sub_le (riemannZeta s) (∑' n : ℕ, 1 / (((n : ℂ) + 2) ^ s))
    have heqsub : riemannZeta s - (∑' n : ℕ, 1 / (((n : ℂ) + 2) ^ s)) = 1 := by
      rw [hζeq]; ring
    rw [heqsub, norm_one] at hsub
    exact hsub
  have hnorm : (2 - Real.pi^2/6) ≤ ‖riemannZeta s‖ := by
    linarith [htri, hbound]
  simpa [s] using hnorm

end GoodHeight
