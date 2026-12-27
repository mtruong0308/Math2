/-
  The real axis, closed.

  ζ has no zeros in the open unit interval, hence every real zero of ζ in the window is one of
  −2, −4, …, −12.

  Part 1 is `.ultramath/smxicy92b/m3/zeta_sign.lean`: Riemann's theta/Mellin estimate
  ‖completedRiemannZeta₀ t‖ ≤ 8/π² on (0,1), which excludes Λ₀ t = 1/(t(1−t)) ≥ 4, so ζ(t) ≠ 0.
  Part 2 is `.ultramath/smxic509i/m5/trivial_zero_multiplicity.lean`, which had the real-axis
  classification conditional on exactly this statement; the last theorem below is that
  classification with the condition discharged.
-/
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

/-
# The multiplicity of the six trivial zeros of `ζ` in the window `W`, and the real zeros of `ζ`

Swarm `smxic509i`, member `m5`.  Running direction: `Z 1 = 18` inside Lean, decomposed into a
proved part and one numerical hypothesis.

The counting function is `Z a = ∑ᶠ z, (MeromorphicOn.divisor (ZetaA a) W z).toNat`, so a zero
contributes its **multiplicity**.  This file proves the multiplicity half of the trivial zeros,
which the earlier components of the project did not have:

* `meromorphicOrderAt_riemannZeta_neg_two_mul_succ` :
  `meromorphicOrderAt riemannZeta (-(2 * (n+1))) = 1` for every `n : ℕ` — each of
  `-2, -4, ..., -12` is a **simple** zero of `ζ`, which is what `Z 1` needs.
* `divisor_riemannZeta_neg_two_mul_succ` : the divisor of `ζ` on `W` at `-2(n+1)` is `1`.
* `trivialZeros_sum_toNat` : the six trivial zeros contribute exactly `6` to `Z 1`, i.e.
  `∑ z ∈ {-2,-4,...,-12}, (divisor ζ W z).toNat = 6`.

It also pushes the real-axis classification as far as it goes without new analysis: for real
`x ∈ W` with `x ≤ 0` or `1 ≤ x`, `ζ(x) = 0 ↔ x ∈ {-2,-4,...,-12}`; the full classification
follows from the single analytic hypothesis that `ζ` has no zero on `(0, 1)`.

## Provenance of copied material

`import Mathlib` only; no `sorry`, no `admit`, no new `axiom`.

Part 1 below is copied **verbatim** from the project file `results/hurwitz_zeros_stability.lean`,
lines 572–926 (the component `HurwitzTrivialZeros`, member m3 of an earlier swarm): it gives
`hurwitzZeta_one`, `riemannZeta_neg_two_mul_nat`, `riemannZeta_zero_ne_zero`, the window `window`,
the finset `trivialZeros = {-2,-4,-6,-8,-10,-12}`, `neg_two_mul_mem_window_iff`,
`riemannZeta_ofReal_eq_zero_iff` (real `x < 0`) and
`riemannZeta_ofReal_eq_zero_and_mem_window_iff` (real `x < 0`, inside the window).
The window `W` (Part 2, §1) is copied verbatim from the same file, line 1342.
Everything in Part 2, §2–§6 is new.

Compile: `lean trivial_zero_multiplicity.lean` (about 3 s warm, 25 s cold for `import Mathlib`).
-/

open Complex


/-! ## Part 1 — copied verbatim from `results/hurwitz_zeros_stability.lean`, lines 572–926 -/

open HurwitzZeta Set Real

namespace HurwitzTrivialZeros

/-! ## 1. `a = 1` is the point `0` of `ℝ/ℤ`, so `ζ(s,1) = ζ(s)` -/

lemma one_eq_zero_unitAddCircle : ((1 : ℝ) : UnitAddCircle) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨1, by norm_num⟩

/-- The identity `ζ(s,1) = ζ(s)`: in `UnitAddCircle = ℝ/ℤ` the point `1` is `0`. -/
theorem hurwitzZeta_one : hurwitzZeta ((1 : ℝ) : UnitAddCircle) = riemannZeta := by
  rw [one_eq_zero_unitAddCircle, hurwitzZeta_zero]

theorem hurwitzZeta_one_apply (s : ℂ) :
    hurwitzZeta ((1 : ℝ) : UnitAddCircle) s = riemannZeta s := by
  rw [hurwitzZeta_one]

theorem hurwitzZeta_zero_apply (s : ℂ) : hurwitzZeta (0 : UnitAddCircle) s = riemannZeta s := by
  rw [hurwitzZeta_zero]

/-! ## 2. `ζ` vanishes at every negative even integer -/

/-- `ζ(-2n) = 0` for `n ≥ 1`. -/
theorem riemannZeta_neg_two_mul_nat {n : ℕ} (hn : n ≠ 0) :
    riemannZeta (-(2 * (n : ℂ))) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h : -(2 * ((m + 1 : ℕ) : ℂ)) = -(2 : ℂ) * ((m : ℂ) + 1) := by
    push_cast; ring
  rw [h]
  exact riemannZeta_neg_two_mul_nat_add_one m

/-- The same statement in Mathlib's exact shape `-2 * (n + 1)`. -/
theorem riemannZeta_neg_two_mul_nat' (m : ℕ) :
    riemannZeta (-(2 * ((m + 1 : ℕ) : ℂ))) = 0 :=
  riemannZeta_neg_two_mul_nat (Nat.succ_ne_zero m)

/-- `ζ(-2n, 0) = 0` for `n ≥ 1`: the trivial zeros are zeros of `ζ(s,0) = ζ(s)`. -/
theorem hurwitzZeta_zero_neg_two_mul_nat {n : ℕ} (hn : n ≠ 0) :
    hurwitzZeta (0 : UnitAddCircle) (-(2 * (n : ℂ))) = 0 := by
  rw [hurwitzZeta_zero]
  exact riemannZeta_neg_two_mul_nat hn

/-- `ζ(-2n, 1) = 0` for `n ≥ 1`, at the true right end of the ladder. -/
theorem hurwitzZeta_one_neg_two_mul_nat {n : ℕ} (hn : n ≠ 0) :
    hurwitzZeta ((1 : ℝ) : UnitAddCircle) (-(2 * (n : ℂ))) = 0 := by
  rw [hurwitzZeta_one]
  exact riemannZeta_neg_two_mul_nat hn

/-! ## 3. `ζ(0) ≠ 0` -/

theorem riemannZeta_zero_ne_zero : riemannZeta 0 ≠ 0 := by
  rw [riemannZeta_zero]
  norm_num

theorem hurwitzZeta_zero_zero : hurwitzZeta (0 : UnitAddCircle) 0 = -1 / 2 := by
  rw [hurwitzZeta_zero, riemannZeta_zero]

/-! ## 4. The window `W'` and the six trivial zeros in it -/

/-- The window of the stability theorem, `W' = [-25/2, 5/2] × [-79/2, 79/2]`. -/
def window : Set ℂ :=
  {z | z.re ∈ Icc (-(25 / 2) : ℝ) (5 / 2) ∧ z.im ∈ Icc (-(79 / 2) : ℝ) (79 / 2)}

theorem mem_window_iff {z : ℂ} :
    z ∈ window ↔ z.re ∈ Icc (-(25 / 2) : ℝ) (5 / 2) ∧ z.im ∈ Icc (-(79 / 2) : ℝ) (79 / 2) :=
  Iff.rfl

theorem ofReal_mem_window_iff (x : ℝ) :
    (x : ℂ) ∈ window ↔ x ∈ Icc (-(25 / 2) : ℝ) (5 / 2) := by
  simp only [mem_window_iff, Complex.ofReal_re, Complex.ofReal_im, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, h2⟩, ⟨by norm_num, by norm_num⟩⟩

/-- A trivial zero `-2n` (`n ≥ 1`) lies in `W'` exactly when `n ≤ 6`, i.e. exactly for
`-2, -4, ..., -12` (`-14 < -25/2`). -/
theorem neg_two_mul_mem_window_iff {n : ℕ} (hn : n ≠ 0) :
    (-(2 * (n : ℂ))) ∈ window ↔ n ≤ 6 := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  rw [mem_window_iff]
  have hre : (-(2 * (n : ℂ))).re = -(2 * (n : ℝ)) := by simp
  have him : (-(2 * (n : ℂ))).im = 0 := by simp
  rw [hre, him, mem_Icc, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩
    have h3 : (n : ℝ) < 7 := by linarith
    have : n < 7 := by exact_mod_cast h3
    omega
  · intro h
    have h6 : (n : ℝ) ≤ 6 := by exact_mod_cast h
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩

/-- The six trivial zeros of `ζ` in the window, as an explicit finite set. -/
noncomputable def trivialZeros : Finset ℂ := {(-2 : ℂ), -4, -6, -8, -10, -12}

theorem riemannZeta_neg_two : riemannZeta (-2) = 0 := by
  have h := riemannZeta_neg_two_mul_nat_add_one 0
  norm_num at h
  exact h

theorem riemannZeta_neg_four : riemannZeta (-4) = 0 := by
  have h := riemannZeta_neg_two_mul_nat_add_one 1
  norm_num at h
  exact h

theorem riemannZeta_neg_six : riemannZeta (-6) = 0 := by
  have h := riemannZeta_neg_two_mul_nat_add_one 2
  norm_num at h
  exact h

theorem riemannZeta_neg_eight : riemannZeta (-8) = 0 := by
  have h := riemannZeta_neg_two_mul_nat_add_one 3
  norm_num at h
  exact h

theorem riemannZeta_neg_ten : riemannZeta (-10) = 0 := by
  have h := riemannZeta_neg_two_mul_nat_add_one 4
  norm_num at h
  exact h

theorem riemannZeta_neg_twelve : riemannZeta (-12) = 0 := by
  have h := riemannZeta_neg_two_mul_nat_add_one 5
  norm_num at h
  exact h

/-- Every one of the six points is a zero of `ζ`. -/
theorem riemannZeta_of_mem_trivialZeros :
    ∀ z ∈ trivialZeros, riemannZeta z = 0 := by
  intro z hz
  simp only [trivialZeros, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact riemannZeta_neg_two
  · exact riemannZeta_neg_four
  · exact riemannZeta_neg_six
  · exact riemannZeta_neg_eight
  · exact riemannZeta_neg_ten
  · exact riemannZeta_neg_twelve

/-- Every one of the six points is a zero of `ζ(s,1)` as well. -/
theorem hurwitzZeta_one_of_mem_trivialZeros :
    ∀ z ∈ trivialZeros, hurwitzZeta ((1 : ℝ) : UnitAddCircle) z = 0 := by
  intro z hz
  rw [hurwitzZeta_one]
  exact riemannZeta_of_mem_trivialZeros z hz

/-- All six trivial zeros lie in the window `W'`. -/
theorem trivialZeros_subset_window : ∀ z ∈ trivialZeros, z ∈ window := by
  intro z hz
  simp only [trivialZeros, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [window] <;> norm_num

/-- There are exactly six of them: the zero count at `a = 1` contributes `6` trivial zeros
(the other twelve zeros in `W'` are the six conjugate pairs of nontrivial zeros). -/
theorem trivialZeros_card : trivialZeros.card = 6 := by
  simp [trivialZeros]

/-- `-2m = -2n` implies `m = n`: the six points are distinct. -/
theorem neg_two_mul_inj {m n : ℕ} (h : -(2 * (m : ℂ)) = -(2 * (n : ℂ))) : m = n := by
  have h2 : (2 * (m : ℂ)) = 2 * (n : ℂ) := neg_injective h
  have h3 : (m : ℂ) = (n : ℂ) := mul_left_cancel₀ (by norm_num) h2
  exact Nat.cast_injective h3

/-- `-2n` belongs to the explicit list exactly for `n = 1, ..., 6`. -/
theorem neg_two_mul_mem_trivialZeros_iff {n : ℕ} (hn : n ≠ 0) :
    (-(2 * (n : ℂ))) ∈ trivialZeros ↔ n ≤ 6 := by
  constructor
  · intro h
    simp only [trivialZeros, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h | h
    · have h' : -(2 * (n : ℂ)) = -(2 * ((1 : ℕ) : ℂ)) := by rw [h]; norm_num
      have : n = 1 := neg_two_mul_inj h'; omega
    · have h' : -(2 * (n : ℂ)) = -(2 * ((2 : ℕ) : ℂ)) := by rw [h]; norm_num
      have : n = 2 := neg_two_mul_inj h'; omega
    · have h' : -(2 * (n : ℂ)) = -(2 * ((3 : ℕ) : ℂ)) := by rw [h]; norm_num
      have : n = 3 := neg_two_mul_inj h'; omega
    · have h' : -(2 * (n : ℂ)) = -(2 * ((4 : ℕ) : ℂ)) := by rw [h]; norm_num
      have : n = 4 := neg_two_mul_inj h'; omega
    · have h' : -(2 * (n : ℂ)) = -(2 * ((5 : ℕ) : ℂ)) := by rw [h]; norm_num
      have : n = 5 := neg_two_mul_inj h'; omega
    · have h' : -(2 * (n : ℂ)) = -(2 * ((6 : ℕ) : ℂ)) := by rw [h]; norm_num
      have : n = 6 := neg_two_mul_inj h'; omega
  · intro h6
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    interval_cases n <;> norm_num [trivialZeros]

/-- The trivial zeros of `ζ` in `W'` are exactly the six listed points: a point of the form
`-2n`, `n ≥ 1`, lies in `W'` and is a zero precisely when it is one of `-2, ..., -12`. -/
theorem trivialZeros_eq_window_filter :
    ∀ n : ℕ, n ≠ 0 → ((-(2 * (n : ℂ))) ∈ trivialZeros ↔
      ((-(2 * (n : ℂ))) ∈ window ∧ riemannZeta (-(2 * (n : ℂ))) = 0)) := by
  intro n hn
  rw [neg_two_mul_mem_window_iff hn, neg_two_mul_mem_trivialZeros_iff hn]
  exact ⟨fun h => ⟨h, riemannZeta_neg_two_mul_nat hn⟩, fun h => h.1⟩

/-! ## 5. The real zeros of `ζ` are exactly the negative even integers

This is what makes the "six trivial zeros" count at `a = 1` complete: `ζ(x)` for real `x < 0`
vanishes precisely at `x = -2, -4, ...`.  It follows from the functional equation
`riemannZeta_one_sub`, `Gamma_ne_zero` and `riemannZeta_ne_zero_of_one_le_re`: at `s = 1 - x`,
`ζ(x) = 2 (2π)^{-s} Γ(s) cos(πs/2) ζ(s)`, and everything except `cos(πs/2)` is nonzero. -/

lemma prod_five_eq_zero_iff (a b c d e : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (he : e ≠ 0) : (a * b * c * d * e = 0 ↔ d = 0) := by
  rw [mul_eq_zero, mul_eq_zero, mul_eq_zero, mul_eq_zero]
  simp [ha, hb, hc, he]

/-- For real `x < 0`, `ζ(x) = 0` **iff** `x = -2n` with `n ≥ 1`. -/
theorem riemannZeta_ofReal_eq_zero_iff {x : ℝ} (hx : x < 0) :
    riemannZeta (x : ℂ) = 0 ↔ ∃ n : ℕ, x = -(2 * ((n + 1 : ℕ) : ℝ)) := by
  set y : ℝ := 1 - x with hy
  have hy1 : 1 < y := by rw [hy]; linarith
  have hy0 : 0 < y := by linarith
  have hs1 : ∀ n : ℕ, (y : ℂ) ≠ -(n : ℂ) := by
    intro n h
    have h' : y = -(n : ℝ) := by exact_mod_cast h
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hs2 : (y : ℂ) ≠ 1 := by
    intro h
    have h' : y = 1 := by exact_mod_cast h
    linarith
  have hfe := riemannZeta_one_sub (s := (y : ℂ)) hs1 hs2
  have harg : (1 : ℂ) - (y : ℂ) = (x : ℂ) := by rw [hy]; push_cast; ring
  rw [harg] at hfe
  have h2π : (2 * (π : ℂ)) ≠ 0 := by
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero (by norm_num) hπ
  have hc : (2 * (π : ℂ)) ^ (-(y : ℂ)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h2π]
    exact Complex.exp_ne_zero _
  have hΓ : Complex.Gamma (y : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hy0)
  have hζ : riemannZeta (y : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simpa using le_of_lt hy1)
  have hcos : Complex.cos (π * (y : ℂ) / 2) = 0 ↔ Real.cos (π * y / 2) = 0 := by
    have harg2 : π * (y : ℂ) / 2 = ((π * y / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [harg2, ← Complex.ofReal_cos, Complex.ofReal_eq_zero]
  constructor
  · intro hzero
    have hcos0 : Complex.cos (π * (y : ℂ) / 2) = 0 := by
      rw [hfe, prod_five_eq_zero_iff 2 ((2 * (π : ℂ)) ^ (-(y : ℂ))) (Complex.Gamma (y : ℂ))
        (Complex.cos (π * (y : ℂ) / 2)) (riemannZeta (y : ℂ)) (by norm_num) hc hΓ hζ] at hzero
      exact hzero
    rw [hcos, Real.cos_eq_zero_iff] at hcos0
    obtain ⟨k, hk⟩ := hcos0
    have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    have hyk : y = 2 * (k : ℝ) + 1 := by
      have h2 : π * y = (2 * (k : ℝ) + 1) * π := by
        field_simp at hk ⊢
        linarith
      exact mul_left_cancel₀ hπ (by linarith)
    have hx2 : x = -(2 * (k : ℝ)) := by rw [hy] at hyk; linarith
    have hkpos : 0 < k := by
      have h1 : (0 : ℝ) < 2 * (k : ℝ) := by linarith
      have h2 : (0 : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast h2
    obtain ⟨n, hn⟩ : ∃ n : ℕ, k = (n : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
    refine ⟨n, ?_⟩
    rw [hx2, hn]
    push_cast
    ring
  · rintro ⟨n, rfl⟩
    have h := riemannZeta_neg_two_mul_nat (n := n + 1) (Nat.succ_ne_zero n)
    have hcast : ((-(2 * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) = -(2 * ((n + 1 : ℕ) : ℂ)) := by
      push_cast; ring
    rw [hcast]
    exact h

/-- The zeros of `ζ` on the negative real axis *inside* the window are exactly the six
trivial zeros `-2, -4, ..., -12`. -/
theorem riemannZeta_ofReal_eq_zero_and_mem_window_iff {x : ℝ} (hx : x < 0) :
    (riemannZeta (x : ℂ) = 0 ∧ (x : ℂ) ∈ window) ↔ (x : ℂ) ∈ trivialZeros := by
  constructor
  · rintro ⟨hz, hw⟩
    obtain ⟨n, hn⟩ := (riemannZeta_ofReal_eq_zero_iff hx).mp hz
    have hcast : (x : ℂ) = -(2 * ((n + 1 : ℕ) : ℂ)) := by rw [hn]; push_cast; ring
    have hw' : (-(2 * ((n + 1 : ℕ) : ℂ))) ∈ window := by rw [← hcast]; exact hw
    have h6 : n + 1 ≤ 6 := (neg_two_mul_mem_window_iff (Nat.succ_ne_zero n)).mp hw'
    rw [hcast, neg_two_mul_mem_trivialZeros_iff (Nat.succ_ne_zero n)]
    exact h6
  · intro h
    exact ⟨riemannZeta_of_mem_trivialZeros x h, trivialZeros_subset_window x h⟩

/-- The zeros of the Hurwitz function at `a = 1` are exactly the zeros of `ζ`. -/
theorem hurwitzZeta_one_eq_zero_iff (s : ℂ) :
    hurwitzZeta ((1 : ℝ) : UnitAddCircle) s = 0 ↔ riemannZeta s = 0 := by
  rw [hurwitzZeta_one]

/-- Summary for the `a = 1` base case: the six trivial zeros are zeros of `ζ(·,1)` and lie in
the window `W'` of the stability theorem. -/
theorem six_trivial_zeros_in_window :
    ∀ z ∈ trivialZeros, hurwitzZeta ((1 : ℝ) : UnitAddCircle) z = 0 ∧ z ∈ window :=
  fun _ hz => ⟨hurwitzZeta_one_of_mem_trivialZeros _ hz, trivialZeros_subset_window _ hz⟩

/-! ## 6. The negative odd integers are not zeros

Complement to §4: the functional-equation classification also shows that the *other* six
integers of the window's real axis, `-1, -3, ..., -11`, are **not** zeros. -/

theorem riemannZeta_neg_odd_ne_zero (n : ℕ) :
    riemannZeta ((-(2 * (n : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by
  intro h
  have hx : (-(2 * (n : ℝ) + 1) : ℝ) < 0 := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  obtain ⟨m, hm⟩ := (riemannZeta_ofReal_eq_zero_iff hx).mp h
  have h2 : (2 * (n : ℝ) + 1) = 2 * ((m + 1 : ℕ) : ℝ) := by linarith
  have h3 : 2 * n + 1 = 2 * (m + 1) := by exact_mod_cast h2
  omega

theorem riemannZeta_neg_one_ne_zero : riemannZeta (-1 : ℂ) ≠ 0 := by
  have h := riemannZeta_neg_odd_ne_zero 0
  convert h using 2
  norm_num

theorem riemannZeta_neg_three_ne_zero : riemannZeta (-3 : ℂ) ≠ 0 := by
  have h := riemannZeta_neg_odd_ne_zero 1
  convert h using 2
  norm_num

theorem riemannZeta_neg_five_ne_zero : riemannZeta (-5 : ℂ) ≠ 0 := by
  have h := riemannZeta_neg_odd_ne_zero 2
  convert h using 2
  norm_num

theorem riemannZeta_neg_seven_ne_zero : riemannZeta (-7 : ℂ) ≠ 0 := by
  have h := riemannZeta_neg_odd_ne_zero 3
  convert h using 2
  norm_num

theorem riemannZeta_neg_nine_ne_zero : riemannZeta (-9 : ℂ) ≠ 0 := by
  have h := riemannZeta_neg_odd_ne_zero 4
  convert h using 2
  norm_num

theorem riemannZeta_neg_eleven_ne_zero : riemannZeta (-11 : ℂ) ≠ 0 := by
  have h := riemannZeta_neg_odd_ne_zero 5
  convert h using 2
  norm_num

/-- The finite check on the negative real axis inside `W'`: `-2, -4, ..., -12` are zeros and
`-1, -3, ..., -11` are not. -/
theorem real_axis_finite_check :
    (∀ z ∈ trivialZeros, riemannZeta z = 0) ∧
      (riemannZeta (-1) ≠ 0 ∧ riemannZeta (-3) ≠ 0 ∧ riemannZeta (-5) ≠ 0 ∧
        riemannZeta (-7) ≠ 0 ∧ riemannZeta (-9) ≠ 0 ∧ riemannZeta (-11) ≠ 0) :=
  ⟨riemannZeta_of_mem_trivialZeros, riemannZeta_neg_one_ne_zero, riemannZeta_neg_three_ne_zero,
    riemannZeta_neg_five_ne_zero, riemannZeta_neg_seven_ne_zero,
    riemannZeta_neg_nine_ne_zero, riemannZeta_neg_eleven_ne_zero⟩

end HurwitzTrivialZeros


/-! ## Part 2 — the trivial zeros are simple, and the real zeros in the window -/

open Filter Topology Set Real HurwitzZeta

namespace HurwitzTrivialZeroMult

/-! ### 1. The window `W` -/

/-- Copied verbatim from `results/hurwitz_zeros_stability.lean`, line 1342. -/
def W : Set ℂ := {s | s.re ∈ Icc (-25 / 2 : ℝ) (5 / 2) ∧ s.im ∈ Icc (-79 / 2 : ℝ) (79 / 2)}

/-- The window `W'` of Part 1 is the window `W`. -/
theorem window_eq_W : HurwitzTrivialZeros.window = W := by
  ext z
  simp only [HurwitzTrivialZeros.window, W, Set.mem_setOf_eq, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨by linarith, h2⟩, ⟨by linarith, h4⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨by linarith, h2⟩, ⟨by linarith, h4⟩⟩

/-! ### 2. Two trigonometric values

`cos (π s / 2)` has a simple zero at every odd integer; the functional equation
`ζ(1-s) = 2 (2π)^{-s} Γ(s) cos (πs/2) ζ(s)` puts the *odd integer* at `s = 1 + 2(n+1)`, i.e. the
simple zero of `ζ` at `-2(n+1)` is exactly the simple zero of `cos (π (1-s) / 2) = sin (π s / 2)`. -/

theorem cos_pi_mul (m : ℕ) : Complex.cos (-(((m : ℕ) : ℂ) * (Real.pi : ℂ))) = (-1 : ℂ) ^ m := by
  have h1 : -(((m : ℕ) : ℂ) * (Real.pi : ℂ)) = ((-(((m : ℝ) * Real.pi)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, ← Complex.ofReal_cos, Real.cos_neg, Real.cos_nat_mul_pi]
  push_cast; ring

theorem sin_pi_mul (m : ℕ) : Complex.sin (-(((m : ℕ) : ℂ) * (Real.pi : ℂ))) = 0 := by
  have h1 : -(((m : ℕ) : ℂ) * (Real.pi : ℂ)) = ((-(((m : ℝ) * Real.pi)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, ← Complex.ofReal_sin, Real.sin_neg, Real.sin_nat_mul_pi, neg_zero, Complex.ofReal_zero]

/-- `sin (π s / 2)` has a simple zero at `-2(n+1)`. -/
theorem meromorphicOrderAt_sin_half_pi (n : ℕ) :
    meromorphicOrderAt (fun s : ℂ => Complex.sin ((Real.pi : ℂ) * s / 2))
      (-(2 * ((n + 1 : ℕ) : ℂ))) = 1 := by
  set s₀ : ℂ := -(2 * ((n + 1 : ℕ) : ℂ)) with hs₀
  have harg : (Real.pi : ℂ) * s₀ / 2 = -(((n + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) := by
    rw [hs₀]; push_cast; ring
  have hana : AnalyticAt ℂ (fun s : ℂ => Complex.sin ((Real.pi : ℂ) * s / 2)) s₀ :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (Filter.Eventually.of_forall fun s => by fun_prop)
  have hval : Complex.sin ((Real.pi : ℂ) * s₀ / 2) = 0 := by
    rw [harg, sin_pi_mul]
  have hcosval : Complex.cos ((Real.pi : ℂ) * s₀ / 2) = (-1 : ℂ) ^ (n + 1) := by
    rw [harg, cos_pi_mul]
  have hderiv : deriv (fun s : ℂ => Complex.sin ((Real.pi : ℂ) * s / 2)) s₀ ≠ 0 := by
    have hlin : HasDerivAt (fun s : ℂ => (Real.pi : ℂ) * s / 2) ((Real.pi : ℂ) / 2) s₀ := by
      have h0 : HasDerivAt (fun s : ℂ => ((Real.pi : ℂ) / 2) * s) ((Real.pi : ℂ) / 2) s₀ := by
        simpa using (hasDerivAt_id s₀).const_mul ((Real.pi : ℂ) / 2)
      refine (h0.congr_of_eventuallyEq ?_).congr_deriv (by ring)
      filter_upwards with s
      ring
    have hcomp : HasDerivAt (fun s : ℂ => Complex.sin ((Real.pi : ℂ) * s / 2))
        (Complex.cos ((Real.pi : ℂ) * s₀ / 2) * ((Real.pi : ℂ) / 2)) s₀ := by
      have h := (Complex.hasDerivAt_sin ((Real.pi : ℂ) * s₀ / 2)).comp s₀ hlin
      simpa [Function.comp_def] using h
    rw [hcomp.deriv, hcosval]
    have hpi : (Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast Real.pi_ne_zero
    refine mul_ne_zero ?_ (div_ne_zero hpi (by norm_num))
    exact pow_ne_zero _ (by norm_num)
  have h := AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hana hval hderiv
  rw [hana.meromorphicOrderAt_eq, h]
  rfl

/-- The cos factor of the functional equation is `sin (π s / 2)`. -/
theorem cos_one_sub_eq_sin (s : ℂ) :
    Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) = Complex.sin ((Real.pi : ℂ) * s / 2) := by
  have harg : (Real.pi : ℂ) * (1 - s) / 2 = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * s / 2 := by ring
  rw [harg, Complex.cos_sub, Complex.cos_pi_div_two, Complex.sin_pi_div_two, zero_mul, one_mul]
  ring

/-! ### 3. Two analyticity helpers -/

theorem analyticAt_Gamma_of_re_pos {w : ℂ} (hw : 0 < w.re) : AnalyticAt ℂ Complex.Gamma w := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [Complex.continuous_re.continuousAt (isOpen_Ioi.mem_nhds hw)] with z hz
  have hz0 : 0 < z.re := hz
  exact Complex.differentiableAt_Gamma z (fun m => by
    intro h
    have h1 : z.re = -(m : ℝ) := by rw [h]; simp
    have h2 : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
    linarith)

theorem analyticAt_riemannZeta_of_ne {w : ℂ} (hw : w ≠ 1) : AnalyticAt ℂ riemannZeta w := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [eventually_ne_nhds hw] with z hz
  exact differentiableAt_riemannZeta hz

/-! ### 4. `ζ` has a simple zero at every negative even integer

This is the multiplicity half of the six-trivial-zeros count: `Z` sums divisor values, so what is
needed is that the order of vanishing at `-2, -4, ..., -12` is exactly `1`. -/

/-- **`ζ` has a simple zero at every negative even integer.** -/
theorem meromorphicOrderAt_riemannZeta_neg_two_mul_succ (n : ℕ) :
    meromorphicOrderAt riemannZeta (-(2 * ((n + 1 : ℕ) : ℂ))) = 1 := by
  set s₀ : ℂ := -(2 * ((n + 1 : ℕ) : ℂ)) with hs₀
  have hs₀neg : s₀.re < 0 := by
    rw [hs₀]
    have h2 : (-(2 * ((n + 1 : ℕ) : ℂ))).re = -(2 * ((n + 1 : ℕ) : ℝ)) := by
      push_cast
      simp
    rw [h2]
    have h3 : (0:ℝ) < ((n + 1 : ℕ) : ℝ) := by
      have h4 : (0:ℕ) < n + 1 := Nat.succ_pos n
      exact_mod_cast h4
    linarith
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hbase : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hpi
  -- `{Re s < 0}` is a punctured neighbourhood of `s₀`
  have hnb : {s : ℂ | s.re < 0} ∈ 𝓝[≠] s₀ :=
    nhdsWithin_le_nhds
      ((isOpen_lt continuous_re continuous_const).mem_nhds (by simpa using hs₀neg))
  -- the functional equation, as an `EventuallyEq` of functions
  have hfe : riemannZeta =ᶠ[𝓝[≠] s₀]
      (fun s : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Complex.Gamma (1 - s)
        * Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) * riemannZeta (1 - s)) := by
    filter_upwards [hnb] with s hsre
    have hnat : ∀ m : ℕ, (1 - s) ≠ -(m : ℂ) := by
      intro m hm
      have h1 : (1 - s).re = -(m : ℝ) := by rw [hm]; simp
      have h2 : (1 - s).re = 1 - s.re := by simp
      have h3 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      rw [h2] at h1; linarith
    have hs1 : (1 - s) ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have key := riemannZeta_one_sub (s := 1 - s) hnat hs1
    have h1s : (1 : ℂ) - (1 - s) = s := by ring
    rw [h1s] at key
    exact key
  -- analyticity of the individual factors
  have hA : AnalyticAt ℂ (fun s : ℂ => (2 * (Real.pi : ℂ)) ^ (-(1 - s))) s₀ := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards with s
    exact ((differentiableAt_const (c := (1 : ℂ))).sub differentiableAt_id).neg.const_cpow
      (Or.inl hbase)
  have hA0 : (2 * (Real.pi : ℂ)) ^ (-(1 - s₀)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hbase]
    exact Complex.exp_ne_zero _
  have hB : AnalyticAt ℂ (fun s : ℂ => Complex.Gamma (1 - s)) s₀ := by
    have hpos : 0 < (1 - s₀).re := by
      have h2 : (1 - s₀).re = 1 - s₀.re := by simp
      rw [h2]; linarith
    have h := (analyticAt_Gamma_of_re_pos hpos).comp
      (by fun_prop : AnalyticAt ℂ (fun s : ℂ => 1 - s) s₀)
    simpa [Function.comp_def] using h
  have hB0 : Complex.Gamma (1 - s₀) ≠ 0 := by
    refine Complex.Gamma_ne_zero_of_re_pos ?_
    have h2 : (1 - s₀).re = 1 - s₀.re := by simp
    rw [h2]; linarith
  have hD : AnalyticAt ℂ (fun s : ℂ => riemannZeta (1 - s)) s₀ := by
    have hne : (1 - s₀) ≠ 1 := by
      intro h
      have h2 : (1 - s₀).re = 1 - s₀.re := by simp
      have h3 : (1 - s₀).re = 1 := by rw [h]; simp
      rw [h2] at h3
      linarith
    have h := (analyticAt_riemannZeta_of_ne hne).comp
      (by fun_prop : AnalyticAt ℂ (fun s : ℂ => 1 - s) s₀)
    simpa [Function.comp_def] using h
  have hD0 : riemannZeta (1 - s₀) ≠ 0 := by
    refine riemannZeta_ne_zero_of_one_le_re ?_
    have h2 : (1 - s₀).re = 1 - s₀.re := by simp
    rw [h2]; linarith
  -- the analytic, nonvanishing part
  have hGana : AnalyticAt ℂ
      (fun s : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Complex.Gamma (1 - s)
        * riemannZeta (1 - s)) s₀ :=
    ((analyticAt_const.mul hA).mul hB).mul hD
  have hG0 : 2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s₀)) * Complex.Gamma (1 - s₀)
      * riemannZeta (1 - s₀) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hA0) hB0) hD0
  have hGorder : meromorphicOrderAt
      (fun s : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Complex.Gamma (1 - s)
        * riemannZeta (1 - s)) s₀ = 0 := by
    rw [hGana.meromorphicOrderAt_eq, hGana.analyticOrderAt_eq_zero.mpr hG0]
    simp
  -- the cos factor has order `1`
  have hCana : AnalyticAt ℂ (fun s : ℂ => Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)) s₀ :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (Filter.Eventually.of_forall fun s => by fun_prop)
  have hC : meromorphicOrderAt (fun s : ℂ => Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)) s₀ = 1 := by
    rw [meromorphicOrderAt_congr (Filter.Eventually.of_forall fun s => cos_one_sub_eq_sin s)]
    exact meromorphicOrderAt_sin_half_pi n
  -- multiply
  rw [meromorphicOrderAt_congr hfe]
  have hperm : (fun s : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Complex.Gamma (1 - s)
        * Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) * riemannZeta (1 - s))
      =ᶠ[𝓝[≠] s₀] ((fun s : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Complex.Gamma (1 - s)
        * riemannZeta (1 - s)) * (fun s : ℂ => Complex.cos ((Real.pi : ℂ) * (1 - s) / 2))) := by
    filter_upwards with s
    simp [Pi.mul_apply]
    ring
  rw [meromorphicOrderAt_congr hperm,
    meromorphicOrderAt_mul hGana.meromorphicAt hCana.meromorphicAt, hGorder, hC]
  simp

/-! ### 5. The divisor of `ζ` on `W` at the trivial zeros, and their total contribution `6`

`MeromorphicOn.divisor f U z` is `(meromorphicOrderAt f z).untop₀` when `f` is meromorphic on `U`
and `z ∈ U`.  The hypothesis `MeromorphicOn riemannZeta W` is available in the project file
`results/hurwitz_zeros_concrete_basecounts.lean` (`HurwitzConcreteBaseCounts.meromorphicOn_riemannZeta`);
it is not reproved here. -/

/-- Every negative even integer `-2(n+1)` with `n + 1 ≤ 6` lies in the window; in fact every
`-2(n+1)` does, which is all that is used. -/
theorem neg_two_mul_succ_mem_W {n : ℕ} (hn : n ≤ 5) : -(2 * ((n + 1 : ℕ) : ℂ)) ∈ W := by
  have hcast : -(2 * ((n + 1 : ℕ) : ℂ)) = ((-(2 * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, W]
  simp only [Set.mem_setOf_eq, Complex.ofReal_re, Complex.ofReal_im]
  have h6 : ((n + 1 : ℕ) : ℝ) ≤ 6 := by
    have h : n + 1 ≤ 6 := by omega
    exact_mod_cast h
  exact ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩

theorem divisor_riemannZeta_neg_two_mul_succ (hmero : MeromorphicOn riemannZeta W) (n : ℕ)
    (hW : -(2 * ((n + 1 : ℕ) : ℂ)) ∈ W) :
    MeromorphicOn.divisor riemannZeta W (-(2 * ((n + 1 : ℕ) : ℂ))) = 1 := by
  rw [MeromorphicOn.divisor_apply hmero hW, meromorphicOrderAt_riemannZeta_neg_two_mul_succ n]
  rfl

/-- **The six trivial zeros contribute exactly `6` to `Z 1`.** -/
theorem trivialZeros_sum_toNat (hmero : MeromorphicOn riemannZeta W) :
    ∑ z ∈ HurwitzTrivialZeros.trivialZeros,
      (MeromorphicOn.divisor riemannZeta W z).toNat = 6 := by
  have key : ∀ n : ℕ, n ≤ 5 →
      MeromorphicOn.divisor riemannZeta W (-(2 * ((n + 1 : ℕ) : ℂ))) = 1 := by
    intro n hn
    exact divisor_riemannZeta_neg_two_mul_succ hmero n (neg_two_mul_succ_mem_W hn)
  have h2 : MeromorphicOn.divisor riemannZeta W (-2) = 1 := by
    have h := key 0 (by norm_num)
    convert h using 2
    push_cast
    norm_num
  have h4 : MeromorphicOn.divisor riemannZeta W (-4) = 1 := by
    have h := key 1 (by norm_num)
    convert h using 2
    push_cast
    norm_num
  have h6 : MeromorphicOn.divisor riemannZeta W (-6) = 1 := by
    have h := key 2 (by norm_num)
    convert h using 2
    push_cast
    norm_num
  have h8 : MeromorphicOn.divisor riemannZeta W (-8) = 1 := by
    have h := key 3 (by norm_num)
    convert h using 2
    push_cast
    norm_num
  have h10 : MeromorphicOn.divisor riemannZeta W (-10) = 1 := by
    have h := key 4 (by norm_num)
    convert h using 2
    push_cast
    norm_num
  have h12 : MeromorphicOn.divisor riemannZeta W (-12) = 1 := by
    have h := key 5 (by norm_num)
    convert h using 2
    push_cast
    norm_num
  rw [HurwitzTrivialZeros.trivialZeros]
  simp [h2, h4, h6, h8, h10, h12]

/-! ### 6. The real zeros of `ζ` in the window

Part 1 already proves the classification on the *negative* real axis.  Here it is extended to
`x ≤ 0` and `1 ≤ x`, and the remaining interval `(0, 1)` is isolated as one explicit hypothesis
(the open sub-piece of the plan: it needs the alternating-series/Dirichlet-eta representation of
`ζ` on `0 < Re s < 1`, which Mathlib does not have). -/

theorem zero_not_mem_trivialZeros : (0 : ℂ) ∉ HurwitzTrivialZeros.trivialZeros := by
  norm_num [HurwitzTrivialZeros.trivialZeros]

/-- A trivial zero has strictly negative real part. -/
theorem re_neg_of_mem_trivialZeros {z : ℂ} (hz : z ∈ HurwitzTrivialZeros.trivialZeros) :
    z.re < 0 := by
  simp only [HurwitzTrivialZeros.trivialZeros, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The real zeros of `ζ` in the window with `x ≤ 0` are exactly the six trivial zeros. -/
theorem riemannZeta_ofReal_eq_zero_and_mem_window_iff_of_le_zero {x : ℝ} (hx : x ≤ 0) :
    (riemannZeta (x : ℂ) = 0 ∧ (x : ℂ) ∈ HurwitzTrivialZeros.window) ↔
      (x : ℂ) ∈ HurwitzTrivialZeros.trivialZeros := by
  rcases lt_or_eq_of_le hx with h | h
  · exact HurwitzTrivialZeros.riemannZeta_ofReal_eq_zero_and_mem_window_iff h
  · subst h
    constructor
    · rintro ⟨hz, -⟩
      exact absurd (by simpa using hz) HurwitzTrivialZeros.riemannZeta_zero_ne_zero
    · intro hmem
      exact absurd hmem zero_not_mem_trivialZeros

/-- The real zeros of `ζ` in the window with `1 ≤ x`: there are none. -/
theorem riemannZeta_ofReal_eq_zero_and_mem_window_iff_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    (riemannZeta (x : ℂ) = 0 ∧ (x : ℂ) ∈ HurwitzTrivialZeros.window) ↔
      (x : ℂ) ∈ HurwitzTrivialZeros.trivialZeros := by
  have hne : riemannZeta (x : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simpa using hx)
  constructor
  · rintro ⟨hz, -⟩
    exact absurd hz hne
  · intro hmem
    have hlt := re_neg_of_mem_trivialZeros hmem
    have hre : (x : ℂ).re = x := rfl
    rw [hre] at hlt
    linarith

/-- **The real zeros of `ζ` in the window are exactly `-2, -4, ..., -12`**, given the one analytic
hypothesis that `ζ` has no zero on the open interval `(0, 1)`. -/
theorem riemannZeta_ofReal_eq_zero_and_mem_window_iff_of_hyp {x : ℝ}
    (h01 : ∀ t : ℝ, 0 < t → t < 1 → riemannZeta (t : ℂ) ≠ 0) :
    (riemannZeta (x : ℂ) = 0 ∧ (x : ℂ) ∈ HurwitzTrivialZeros.window) ↔
      (x : ℂ) ∈ HurwitzTrivialZeros.trivialZeros := by
  by_cases h : x ≤ 0
  · exact riemannZeta_ofReal_eq_zero_and_mem_window_iff_of_le_zero h
  have h0 : 0 < x := not_le.mp h
  by_cases h1 : x < 1
  · constructor
    · rintro ⟨hz, -⟩
      exact absurd hz (h01 x h0 h1)
    · intro hmem
      have hlt := re_neg_of_mem_trivialZeros hmem
      have hre : (x : ℂ).re = x := rfl
      rw [hre] at hlt
      linarith
  · have h1' : 1 ≤ x := not_lt.mp h1
    exact riemannZeta_ofReal_eq_zero_and_mem_window_iff_of_one_le h1'

/-! ### 7. Axiom audit -/

#print axioms HurwitzTrivialZeroMult.meromorphicOrderAt_sin_half_pi
#print axioms HurwitzTrivialZeroMult.meromorphicOrderAt_riemannZeta_neg_two_mul_succ
#print axioms HurwitzTrivialZeroMult.divisor_riemannZeta_neg_two_mul_succ
#print axioms HurwitzTrivialZeroMult.trivialZeros_sum_toNat
#print axioms HurwitzTrivialZeroMult.riemannZeta_ofReal_eq_zero_and_mem_window_iff_of_hyp

end HurwitzTrivialZeroMult

/-- **The real-axis classification, unconditional.** Every real zero of ζ in the window is one of
−2, −4, …, −12. -/
theorem riemannZeta_ofReal_eq_zero_and_mem_window_iff :
    ∀ x : ℝ, (riemannZeta (x : ℂ) = 0 ∧ (x : ℂ) ∈ HurwitzTrivialZeros.window) ↔
      (x : ℂ) ∈ HurwitzTrivialZeros.trivialZeros :=
  fun x => HurwitzTrivialZeroMult.riemannZeta_ofReal_eq_zero_and_mem_window_iff_of_hyp
    (fun t h0 h1 => riemannZeta_ofReal_ne_zero h0 h1)

#print axioms riemannZeta_ofReal_eq_zero_and_mem_window_iff
