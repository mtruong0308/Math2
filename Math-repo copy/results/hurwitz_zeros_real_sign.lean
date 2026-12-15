import Mathlib

/-!
# `ζ(t) ≠ 0` for real `t` with `0 < t < 1`

Route: theta/Mellin ("completed zeta") representation.  The completed zeta function
`Λ₀ = completedRiemannZeta₀` is, by Mathlib's definition, the Mellin transform of the
modified even theta kernel.  We bound that integral crudely on the vertical line
`Re s = t/2` with `0 < t < 1`, and deduce `‖Λ₀ t‖ ≤ 4 < 1/t + 1/(1-t)`, whence the
numerator in Mathlib's explicit formula for `ζ` is nonzero.
-/

open MeasureTheory Set Filter Real HurwitzKernelBounds HurwitzZeta
open scoped Topology Real

noncomputable section

namespace ZetaRealSign

/-! ### An exponential bound -/

lemma exp_neg_le_two_div_sq {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 2 / y ^ 2 := by
  have hquad : 1 + y + y ^ 2 / 2 ≤ Real.exp y := Real.quadratic_le_exp_of_nonneg hy.le
  have hexp : Real.exp (-y) = 1 / Real.exp y := by rw [Real.exp_neg, one_div]
  rw [hexp]
  have h1 : (0 : ℝ) < y ^ 2 / 2 := by positivity
  have h2 : 1 / Real.exp y ≤ 1 / (y ^ 2 / 2) := one_div_le_one_div_of_le h1 (by linarith)
  refine h2.trans_eq ?_
  field_simp

/-! ### Bound on the even theta kernel -/

/-- For `u ≥ 1` the even theta kernel differs from `1` by at most `8/(π²u²)`. -/
lemma evenKernel_zero_sub_one_le {u : ℝ} (hu : 1 ≤ u) :
    ‖evenKernel (0 : UnitAddCircle) u - 1‖ ≤ 8 / (Real.pi ^ 2 * u ^ 2) := by
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hu
  have hFI : evenKernel (0 : UnitAddCircle) u = F_int 0 ((0 : ℝ) : UnitAddCircle) u := by
    rw [F_int, Function.Periodic.lift_coe]
    refine ((hasSum_int_evenKernel (a := 0) hu0).tsum_eq).symm.trans (tsum_congr fun n => ?_)
    simp [f_int]
  have hsplit : F_int 0 ((0 : ℝ) : UnitAddCircle) u = F_nat 0 0 u + F_nat 0 1 u := by
    have h := F_int_eq_of_mem_Icc 0 (a := (0 : ℝ)) ⟨le_rfl, zero_le_one⟩ hu0
    simpa using h
  have h1 : ‖F_nat 0 0 u - 1‖ ≤ rexp (-π * u) / (1 - rexp (-π * u)) := F_nat_zero_zero_sub_le hu0
  have h2 : ‖F_nat 0 1 u‖ ≤ rexp (-π * u) / (1 - rexp (-π * u)) := by
    have := F_nat_zero_le (a := (1 : ℝ)) zero_le_one hu0
    simpa using this
  have hexp : rexp (-π * u) ≤ 1 / 2 := by
    have hle : rexp (-π * u) ≤ rexp (-1) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_gt_three, hu]
    have h2' : rexp (-1 : ℝ) ≤ 1 / 2 := by
      have h2e : (2 : ℝ) ≤ rexp 1 := by
        have := Real.add_one_le_exp 1
        linarith
      rw [Real.exp_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      exact (inv_le_inv₀ (Real.exp_pos 1) (by norm_num)).mpr h2e
    linarith
  have hden : (0 : ℝ) < 1 - rexp (-π * u) := by
    have := Real.exp_pos (-π * u)
    linarith
  have hq : rexp (-π * u) / (1 - rexp (-π * u)) ≤ 2 * rexp (-π * u) := by
    rw [div_le_iff₀ hden]
    nlinarith [Real.exp_pos (-π * u)]
  have hexpb : rexp (-π * u) ≤ 2 / (Real.pi * u) ^ 2 := by
    have h := exp_neg_le_two_div_sq (y := Real.pi * u) (by positivity)
    simpa [neg_mul] using h
  have hfin : 4 * rexp (-π * u) ≤ 8 / (Real.pi ^ 2 * u ^ 2) := by
    have hsq : (Real.pi * u) ^ 2 = Real.pi ^ 2 * u ^ 2 := by ring
    have h4 : 4 * rexp (-π * u) ≤ 4 * (2 / (Real.pi * u) ^ 2) := by linarith
    rw [hsq] at h4
    calc 4 * rexp (-π * u) ≤ 4 * (2 / (Real.pi ^ 2 * u ^ 2)) := h4
      _ = 8 / (Real.pi ^ 2 * u ^ 2) := by ring
  rw [hFI, hsplit]
  have htri : ‖F_nat 0 0 u + F_nat 0 1 u - 1‖ ≤ ‖F_nat 0 0 u - 1‖ + ‖F_nat 0 1 u‖ := by
    have heq : F_nat 0 0 u + F_nat 0 1 u - 1 = (F_nat 0 0 u - 1) + F_nat 0 1 u := by ring
    rw [heq]
    exact norm_add_le _ _
  linarith

/-! ### The modified kernel of the functional-equation pair -/

lemma f_modif_eq_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif x
      = (↑(evenKernel (0 : UnitAddCircle) x) : ℂ) - (↑(x ^ (-(1 / 2) : ℝ)) : ℂ) := by
  rw [WeakFEPair.f_modif, Pi.add_apply,
    indicator_of_notMem (show x ∉ Ioi (1 : ℝ) from not_lt.mpr hx1.le), zero_add,
    indicator_of_mem (show x ∈ Ioo (0 : ℝ) 1 from ⟨hx0, hx1⟩)]
  simp [hurwitzEvenFEPair]

lemma f_modif_eq_gt_one {x : ℝ} (hx1 : 1 < x) :
    (hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif x
      = (↑(evenKernel (0 : UnitAddCircle) x) : ℂ) - 1 := by
  rw [WeakFEPair.f_modif, Pi.add_apply,
    indicator_of_mem (show x ∈ Ioi (1 : ℝ) from hx1),
    indicator_of_notMem (show x ∉ Ioo (0 : ℝ) 1 from fun h => absurd h.2 (not_lt.mpr hx1.le)),
    add_zero]
  simp [hurwitzEvenFEPair]

lemma norm_f_modif_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ‖(hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif x‖
      ≤ 8 / Real.pi ^ 2 * x ^ (3 / 2 : ℝ) := by
  have hnn : ‖(hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif x‖
      = |evenKernel (0 : UnitAddCircle) x - x ^ (-(1 / 2) : ℝ)| := by
    rw [f_modif_eq_lt_one hx0 hx1, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hnn]
  have hFE : evenKernel (0 : UnitAddCircle) x - x ^ (-(1 / 2) : ℝ)
      = (x ^ (1 / 2 : ℝ))⁻¹ * (evenKernel (0 : UnitAddCircle) (1 / x) - 1) := by
    have hf : evenKernel (0 : UnitAddCircle) x
        = 1 / x ^ (1 / 2 : ℝ) * evenKernel (0 : UnitAddCircle) (1 / x) := by
      rw [evenKernel_functional_equation, ← evenKernel_eq_cosKernel_of_zero]
    rw [hf, Real.rpow_neg hx0.le, one_div]
    ring
  rw [hFE, abs_mul]
  have hxp : (0 : ℝ) < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hinv : |(x ^ (1 / 2 : ℝ))⁻¹| = (x ^ (1 / 2 : ℝ))⁻¹ := abs_of_pos (inv_pos.mpr hxp)
  rw [hinv]
  have h1x : (1 : ℝ) ≤ 1 / x := by
    rw [le_div_iff₀ hx0]
    linarith
  have hE : |evenKernel (0 : UnitAddCircle) (1 / x) - 1| ≤ 8 / (Real.pi ^ 2 * (1 / x) ^ 2) := by
    rw [← Real.norm_eq_abs]
    exact evenKernel_zero_sub_one_le h1x
  have hstep : (x ^ (1 / 2 : ℝ))⁻¹ * |evenKernel (0 : UnitAddCircle) (1 / x) - 1|
      ≤ (x ^ (1 / 2 : ℝ))⁻¹ * (8 / (Real.pi ^ 2 * (1 / x) ^ 2)) :=
    mul_le_mul_of_nonneg_left hE (le_of_lt (inv_pos.mpr hxp))
  refine hstep.trans_eq ?_
  have hsq : Real.pi ^ 2 * (1 / x) ^ 2 = Real.pi ^ 2 / x ^ 2 := by
    field_simp
  rw [hsq]
  have hkey : x ^ 2 = x ^ (1 / 2 : ℝ) * x ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hx0]
    norm_num
  have hxpne : x ^ (1 / 2 : ℝ) ≠ 0 := ne_of_gt hxp
  have hp2 : Real.pi ^ 2 ≠ 0 := by positivity
  field_simp
  exact hkey

lemma norm_f_modif_gt_one {x : ℝ} (hx1 : 1 < x) :
    ‖(hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif x‖
      ≤ 8 / Real.pi ^ 2 * x ^ (-2 : ℝ) := by
  have hx0 : (0 : ℝ) < x := lt_trans one_pos hx1
  have hnn : ‖(hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif x‖
      = |evenKernel (0 : UnitAddCircle) x - 1| := by
    rw [f_modif_eq_gt_one hx1, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  rw [hnn]
  have hE : |evenKernel (0 : UnitAddCircle) x - 1| ≤ 8 / (Real.pi ^ 2 * x ^ 2) := by
    rw [← Real.norm_eq_abs]
    exact evenKernel_zero_sub_one_le hx1.le
  refine hE.trans_eq ?_
  have hrw : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_two]
  rw [hrw]
  field_simp

/-! ### The pointwise bound for the Mellin integrand -/

lemma norm_cpow_smul_f_modif_lt_one {t x : ℝ} (h0 : 0 < t) (hx0 : 0 < x) (hx1 : x < 1) :
    ‖(x : ℂ) ^ ((t : ℂ) / 2 - 1) • (hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif x‖
      ≤ 8 / Real.pi ^ 2 := by
  rw [norm_smul]
  have hc : ‖(x : ℂ) ^ ((t : ℂ) / 2 - 1)‖ = x ^ (t / 2 - 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp
  rw [hc]
  have hfm := norm_f_modif_lt_one hx0 hx1
  have hxp : (0 : ℝ) < x ^ (t / 2 - 1) := Real.rpow_pos_of_pos hx0 _
  have hstep : x ^ (t / 2 - 1) * ‖(hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif x‖
      ≤ x ^ (t / 2 - 1) * (8 / Real.pi ^ 2 * x ^ (3 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_left hfm hxp.le
  refine hstep.trans ?_
  have hprod : x ^ (t / 2 - 1) * x ^ (3 / 2 : ℝ) = x ^ ((t / 2 - 1) + 3 / 2) :=
    (Real.rpow_add hx0 _ _).symm
  have hle1 : x ^ ((t / 2 - 1) + 3 / 2) ≤ 1 :=
    Real.rpow_le_one hx0.le hx1.le (by linarith)
  have h8 : (0 : ℝ) < 8 / Real.pi ^ 2 := by positivity
  calc x ^ (t / 2 - 1) * (8 / Real.pi ^ 2 * x ^ (3 / 2 : ℝ))
      = 8 / Real.pi ^ 2 * (x ^ (t / 2 - 1) * x ^ (3 / 2 : ℝ)) := by ring
    _ = 8 / Real.pi ^ 2 * x ^ ((t / 2 - 1) + 3 / 2) := by rw [hprod]
    _ ≤ 8 / Real.pi ^ 2 * 1 := mul_le_mul_of_nonneg_left hle1 h8.le
    _ = 8 / Real.pi ^ 2 := by ring

lemma norm_cpow_smul_f_modif_le_one {t x : ℝ} (h0 : 0 < t) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ‖(x : ℂ) ^ ((t : ℂ) / 2 - 1) • (hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif x‖
      ≤ 8 / Real.pi ^ 2 := by
  rcases lt_or_eq_of_le hx1 with h | rfl
  · exact norm_cpow_smul_f_modif_lt_one h0 hx0 h
  · have hz : (hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif 1 = 0 := by
      rw [WeakFEPair.f_modif, Pi.add_apply, indicator_of_notMem (by simp),
        indicator_of_notMem (by simp), add_zero]
    rw [hz, smul_zero, norm_zero]
    positivity

lemma norm_cpow_smul_f_modif_gt_one {t : ℝ} (ht : t < 1) {x : ℝ} (hx1 : 1 < x) :
    ‖(x : ℂ) ^ ((t : ℂ) / 2 - 1) • (hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif x‖
      ≤ 8 / Real.pi ^ 2 * x ^ (-2 : ℝ) := by
  have hx0 : (0 : ℝ) < x := lt_trans one_pos hx1
  rw [norm_smul]
  have hc : ‖(x : ℂ) ^ ((t : ℂ) / 2 - 1)‖ = x ^ (t / 2 - 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp
  rw [hc]
  have hfm := norm_f_modif_gt_one hx1
  have hxp : (0 : ℝ) < x ^ (t / 2 - 1) := Real.rpow_pos_of_pos hx0 _
  have hstep : x ^ (t / 2 - 1) * ‖(hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif x‖
      ≤ x ^ (t / 2 - 1) * (8 / Real.pi ^ 2 * x ^ (-2 : ℝ)) :=
    mul_le_mul_of_nonneg_left hfm hxp.le
  refine hstep.trans ?_
  have hprod : x ^ (t / 2 - 1) * x ^ (-2 : ℝ) = x ^ ((t / 2 - 1) + (-2)) :=
    (Real.rpow_add hx0 _ _).symm
  calc x ^ (t / 2 - 1) * (8 / Real.pi ^ 2 * x ^ (-2 : ℝ))
      = 8 / Real.pi ^ 2 * (x ^ (t / 2 - 1) * x ^ (-2 : ℝ)) := by ring
    _ = 8 / Real.pi ^ 2 * x ^ ((t / 2 - 1) + (-2)) := by rw [hprod]
    _ ≤ 8 / Real.pi ^ 2 * x ^ (-2 : ℝ) := by
        have hle := Real.rpow_le_rpow_of_exponent_le hx1.le
          (show (t / 2 - 1) + (-2) ≤ -2 by linarith)
        have h8 : (0 : ℝ) < 8 / Real.pi ^ 2 := by positivity
        nlinarith

/-! ### Bound for the completed zeta on the interval -/

theorem norm_completedRiemannZeta₀_le {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ‖completedRiemannZeta₀ (t : ℂ)‖ ≤ 8 / Real.pi ^ 2 := by
  have hΛ₀ : completedRiemannZeta₀ (t : ℂ)
      = mellin (hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif ((t : ℂ) / 2) / 2 := rfl
  have hP : IsStrongFEPair (hurwitzEvenFEPair (0 : UnitAddCircle)).toStrongFEPair :=
    WeakFEPair.isStrongFEPair_toStrongFEPair _
  have hre1 : ((t : ℂ) / 2).re = t / 2 := by simp
  have hconv : MellinConvergent (hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif
      ((t : ℂ) / 2) := by
    refine mellinConvergent_of_isBigO_rpow (a := 1) (b := -1) (WeakFEPair.hf_modif_int _)
      ?_ ?_ ?_ ?_
    · simpa [WeakFEPair.toStrongFEPair] using hP.hf_top (-1)
    · rw [hre1]; linarith
    · simpa [WeakFEPair.toStrongFEPair] using hP.hf_zero 1
    · rw [hre1]; linarith
  set F : ℝ → ℂ := fun x =>
    (x : ℂ) ^ ((t : ℂ) / 2 - 1) • (hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif x with hF
  have hint0 : IntegrableOn F (Ioi (0 : ℝ)) := hconv
  have hint1 : IntegrableOn F (Ioi (1 : ℝ)) := hint0.mono_set (Ioi_subset_Ioi zero_le_one)
  have hsplit : (∫ x in (0 : ℝ)..1, F x) + (∫ x in Ioi (1 : ℝ), F x)
      = ∫ x in Ioi (0 : ℝ), F x :=
    intervalIntegral.integral_interval_add_Ioi hint0 hint1
  have hA : ‖∫ x in (0 : ℝ)..1, F x‖ ≤ 8 / Real.pi ^ 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := 8 / Real.pi ^ 2) (f := F) ?_
    · simpa using h
    · intro x hx
      rw [uIoc_of_le zero_le_one] at hx
      exact norm_cpow_smul_f_modif_le_one h0 hx.1 hx.2
  have hB : ‖∫ x in Ioi (1 : ℝ), F x‖ ≤ 8 / Real.pi ^ 2 := by
    have hg : IntegrableOn (fun x : ℝ => 8 / Real.pi ^ 2 * x ^ (-2 : ℝ)) (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) one_pos).const_mul _
    have hnorm : IntegrableOn (fun x : ℝ => ‖F x‖) (Ioi (1 : ℝ)) := hint1.norm
    have hmono : ∫ x in Ioi (1 : ℝ), ‖F x‖
        ≤ ∫ x in Ioi (1 : ℝ), 8 / Real.pi ^ 2 * x ^ (-2 : ℝ) := by
      apply setIntegral_mono_on hnorm hg measurableSet_Ioi
      intro x hx
      exact norm_cpow_smul_f_modif_gt_one h1 hx
    calc ‖∫ x in Ioi (1 : ℝ), F x‖
        ≤ ∫ x in Ioi (1 : ℝ), ‖F x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioi (1 : ℝ), 8 / Real.pi ^ 2 * x ^ (-2 : ℝ) := hmono
      _ = 8 / Real.pi ^ 2 * ∫ x in Ioi (1 : ℝ), x ^ (-2 : ℝ) := integral_const_mul _ _
      _ = 8 / Real.pi ^ 2 * 1 := by
          rw [integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) one_pos]
          norm_num
      _ = 8 / Real.pi ^ 2 := by ring
  have hmellin : ‖mellin (hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif ((t : ℂ) / 2)‖
      ≤ 16 / Real.pi ^ 2 := by
    have hsum : mellin (hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif ((t : ℂ) / 2)
        = (∫ x in (0 : ℝ)..1, F x) + (∫ x in Ioi (1 : ℝ), F x) := by
      rw [hsplit]
      rfl
    rw [hsum]
    calc ‖(∫ x in (0 : ℝ)..1, F x) + (∫ x in Ioi (1 : ℝ), F x)‖
        ≤ ‖∫ x in (0 : ℝ)..1, F x‖ + ‖∫ x in Ioi (1 : ℝ), F x‖ := norm_add_le _ _
      _ ≤ 8 / Real.pi ^ 2 + 8 / Real.pi ^ 2 := by linarith
      _ = 16 / Real.pi ^ 2 := by ring
  have h2c : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hΛ₀, norm_div, h2c]
  have hpi := Real.pi_gt_three
  have hpos : (0 : ℝ) < Real.pi ^ 2 := by positivity
  have hhalf : ‖mellin (hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif ((t : ℂ) / 2)‖ / 2
      ≤ 8 / Real.pi ^ 2 := by
    have h := hmellin
    have e : (16 / Real.pi ^ 2) / 2 = 8 / Real.pi ^ 2 := by ring
    calc ‖mellin (hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif ((t : ℂ) / 2)‖ / 2
        ≤ (16 / Real.pi ^ 2) / 2 := by linarith
      _ = 8 / Real.pi ^ 2 := e
  exact hhalf

/-! ### Nonvanishing of `ζ` on `(0,1)` -/

theorem riemannZeta_ofReal_ne_zero {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    riemannZeta (t : ℂ) ≠ 0 := by
  have ht : (t : ℂ) ≠ 0 := by
    simpa using ne_of_gt h0
  rw [riemannZeta_eq_completedRiemannZeta₀ ht]
  apply div_ne_zero
  · intro hnum
    have hre := congrArg Complex.re hnum
    have h1t : ((1 : ℂ) / (t : ℂ)).re = 1 / t := by
      have h : ((1 : ℂ) / (t : ℂ)) = ↑((1 : ℝ) / t) := by push_cast; ring
      rw [h, Complex.ofReal_re]
    have h2t : ((1 : ℂ) / (1 - (t : ℂ))).re = 1 / (1 - t) := by
      have h : ((1 : ℂ) / (1 - (t : ℂ))) = ↑((1 : ℝ) / (1 - t)) := by push_cast; ring
      rw [h, Complex.ofReal_re]
    simp only [Complex.sub_re, Complex.zero_re] at hre
    rw [h1t, h2t] at hre
    have hb : (completedRiemannZeta₀ (t : ℂ)).re ≤ 8 / Real.pi ^ 2 :=
      (Complex.re_le_norm _).trans (norm_completedRiemannZeta₀_le h0 h1)
    have hgap : (4 : ℝ) ≤ 1 / t + 1 / (1 - t) := by
      have ht1 : (0 : ℝ) < 1 - t := by linarith
      have hprod : t * (1 - t) ≤ 1 / 4 := by
        nlinarith [sq_nonneg (2 * t - 1)]
      have hpp : (0 : ℝ) < t * (1 - t) := mul_pos h0 ht1
      have heq : 1 / t + 1 / (1 - t) = 1 / (t * (1 - t)) := by
        field_simp
        ring
      rw [heq, le_div_iff₀ hpp]
      nlinarith
    have h8 : 8 / Real.pi ^ 2 < 4 := by
      have hpi := Real.pi_gt_three
      have hpos : (0 : ℝ) < Real.pi ^ 2 := by positivity
      rw [div_lt_iff₀ hpos]
      nlinarith
    linarith
  · refine mul_ne_zero ?_ ?_
    · intro h
      rw [Complex.cpow_eq_zero_iff] at h
      exact (by simp [Real.pi_ne_zero] : (↑Real.pi : ℂ) ≠ 0) h.1
    · apply Complex.Gamma_ne_zero_of_re_pos
      have hre2 : ((t : ℂ) / 2).re = t / 2 := by simp
      rw [hre2]
      linarith

end ZetaRealSign

/-- Root-level form of the main theorem, with exactly the statement needed as `h01` in
`results/hurwitz_zeros_trivial_mult.lean`. -/
theorem riemannZeta_ofReal_ne_zero {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    riemannZeta (t : ℂ) ≠ 0 :=
  ZetaRealSign.riemannZeta_ofReal_ne_zero h0 h1

end

#check @ZetaRealSign.riemannZeta_ofReal_ne_zero
#check @ZetaRealSign.norm_completedRiemannZeta₀_le
#print axioms ZetaRealSign.riemannZeta_ofReal_ne_zero
#print axioms riemannZeta_ofReal_ne_zero
