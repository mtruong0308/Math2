import Mathlib

/-!
# Kaluza–Klein tower partition function, Dedekind eta and modularity (paper §2.3, Prop. 2.10)

This file formalises Proposition 2.10 (note Prop. 3.4):
* `qPochInv q = ∏_{k≥1} (1 - q^k)^{-1}`,
* `etaI y = e^{-π y/12} / qPochInv (e^{-2π y})` is the Dedekind eta on the imaginary axis,
* `Ztower β R = (qPochInv (e^{-β/R}))^2 = ∏_{k∈ℤ, k≠0} (1 - e^{-β|k|/R})^{-1}`,
* `Ztower β R = e^{-β/(12R)} / η(iβ/(2πR))^2`,
* the modular transformation `η(iy) = √(1/y) η(i/y)` gives the exact high-temperature form.
-/

open Complex Real
open scoped ModularForm

namespace KK

noncomputable section

/-- The inverse q-Pochhammer product `∏_{k≥1} (1 - q^k)^{-1}`. -/
noncomputable def qPochInv (q : ℝ) : ℝ :=
  ∏' k : ℕ, (1 - q ^ (k + 1))⁻¹

/-- Dedekind eta on the imaginary axis: `η(iy) = e^{-πy/12} ∏_{k≥1} (1 - e^{-2πyk})`. -/
noncomputable def etaI (y : ℝ) : ℝ :=
  Real.exp (-π * y / 12) / qPochInv (Real.exp (-2 * π * y))

/-- The momentum-tower partition function `Z_tower(β)` with `m_k = |k|/R`. -/
noncomputable def Ztower (β R : ℝ) : ℝ :=
  (qPochInv (Real.exp (-(β / R)))) ^ 2

section qPochhammer

lemma summable_pow_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun k : ℕ => q ^ (k + 1) := by
  simpa using (summable_nat_add_iff (f := fun k : ℕ => q ^ k) 1).mpr
    (summable_geometric_of_lt_one hq0 hq1)

lemma multipliable_one_sub_pow_real {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Multipliable fun k : ℕ => 1 - q ^ (k + 1) := by
  apply multipliable_one_add_of_summable
  convert summable_pow_mul hq0 hq1 using 1
  ext k
  rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (pow_nonneg hq0 _)]

lemma one_sub_pow_tprod_ne_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∏' k : ℕ, (1 - q ^ (k + 1)) ≠ 0 := by
  have h := tprod_one_add_ne_zero_of_summable (R := ℝ)
    (f := fun k : ℕ => -(q ^ (k + 1))) ?_ ?_
  · simpa [sub_eq_add_neg] using h
  · intro k
    have hpow : q ^ (k + 1) < 1 := pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero k)
    have hnonneg : 0 ≤ q ^ (k + 1) := pow_nonneg hq0 _
    linarith
  · convert summable_pow_mul hq0 hq1 using 1
    ext k
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (pow_nonneg hq0 _)]

lemma qPochInv_eq_inv_tprod {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    qPochInv q = (∏' k : ℕ, (1 - q ^ (k + 1)))⁻¹ := by
  rw [qPochInv]
  exact (multipliable_one_sub_pow_real hq0 hq1).tprod_inv₀
    (one_sub_pow_tprod_ne_zero hq0 hq1)

lemma qPochInv_ne_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    qPochInv q ≠ 0 := by
  rw [qPochInv_eq_inv_tprod hq0 hq1]
  exact inv_ne_zero (one_sub_pow_tprod_ne_zero hq0 hq1)

lemma qPochInv_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : 0 < qPochInv q := by
  rw [qPochInv_eq_inv_tprod hq0 hq1]
  apply inv_pos.mpr
  -- product of positive factors
  have h1 : 0 ≤ ∏' k : ℕ, (1 - q ^ (k + 1)) := by
    apply tprod_nonneg
    intro k
    have hpow : q ^ (k + 1) < 1 := pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero k)
    linarith [pow_nonneg hq0 (k + 1)]
  exact lt_of_le_of_ne h1 (Ne.symm (one_sub_pow_tprod_ne_zero hq0 hq1))

end qPochhammer

section eta

lemma qParam_one_imag (y : ℝ) :
    Function.Periodic.qParam 1 (Complex.I * (y : ℂ)) = (Real.exp (-2 * π * y) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

lemma qParam_24_imag (y : ℝ) :
    Function.Periodic.qParam 24 (Complex.I * (y : ℂ)) = (Real.exp (-π * y / 12) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

lemma ofReal_prod_one_sub_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Complex.ofReal (∏' k : ℕ, (1 - q ^ (k + 1))) =
      ∏' k : ℕ, Complex.ofReal (1 - q ^ (k + 1)) := by
  exact (multipliable_one_sub_pow_real hq0 hq1).map_tprod
    Complex.ofRealHom Complex.continuous_ofReal

lemma ofReal_etaI {y : ℝ} (hy : 0 < y) :
    (etaI y : ℂ) = ModularForm.eta (Complex.I * (y : ℂ)) := by
  set q : ℝ := Real.exp (-2 * π * y) with hqdef
  have hq0 : 0 ≤ q := le_of_lt (Real.exp_pos _)
  have hq1 : q < 1 := by
    rw [hqdef, Real.exp_lt_one_iff]
    have : 0 < 2 * π * y := by positivity
    linarith
  have hq1eq : Function.Periodic.qParam 1 (Complex.I * (y : ℂ)) = (q : ℂ) := by
    rw [hqdef]
    exact qParam_one_imag y
  have hprod : ∏' n : ℕ, (1 - ModularForm.eta_q n (Complex.I * (y : ℂ))) =
      Complex.ofReal (∏' k : ℕ, (1 - q ^ (k + 1))) := by
    rw [ofReal_prod_one_sub_pow hq0 hq1]
    congr 1 with n
    rw [ModularForm.eta_q, hq1eq]
    push_cast
    ring
  rw [etaI, ModularForm.eta, qParam_24_imag, hprod]
  rw [Complex.ofReal_div, Complex.ofReal_exp, qPochInv_eq_inv_tprod hq0 hq1,
    Complex.ofReal_inv]
  rw [div_inv_eq_mul]

end eta

end

end KK

namespace KK

noncomputable section

section etaModular

lemma eta_comp_eqOn_apply {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ModularForm.eta (-1 / z) =
      (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt z * ModularForm.eta z) := by
  have h := ModularForm.eta_comp_eq_csqrt_I_inv hz
  simpa [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] using h

lemma sqrt_I_mul_ofReal (y : ℝ) (hy : 0 < y) :
    Complex.sqrt (Complex.I * (y : ℂ)) = (Real.sqrt y : ℂ) * Complex.sqrt Complex.I := by
  rw [Complex.sqrt_eq_real_add_ite]
  have hnorm : ‖Complex.I * (y : ℂ)‖ = y := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
  have hre : (Complex.I * (y : ℂ)).re = 0 := by simp [Complex.mul_re]
  have him : (Complex.I * (y : ℂ)).im = y := by simp [Complex.mul_im]
  rw [hnorm, hre, him]
  simp only [add_zero, sub_zero]
  have hpos : (0:ℝ) ≤ y := le_of_lt hy
  simp only [hpos, ↓reduceIte, one_mul]
  rw [Complex.sqrt_I]
  rw [Real.sqrt_div hy.le]
  rw [div_eq_mul_inv]
  push_cast
  rw [Real.sqrt_inv]
  rw [Complex.ofReal_inv]
  ring

lemma sqrt_I_ne_zero : Complex.sqrt Complex.I ≠ 0 := by
  rw [Complex.sqrt_I]
  intro h
  have hre := congrArg Complex.re h
  simp [Complex.mul_re] at hre

lemma eta_imaginary_modular (y : ℝ) (hy : 0 < y) :
    ModularForm.eta (Complex.I * (y : ℂ)) =
      (Real.sqrt (1 / y) : ℂ) * ModularForm.eta (Complex.I * ((1 / y : ℝ) : ℂ)) := by
  have hz : Complex.I * (y : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by
    rw [UpperHalfPlane.upperHalfPlaneSet]
    simp [Complex.mul_im]
    exact hy
  have h := eta_comp_eqOn_apply hz
  have hneg : (-1 : ℂ) / (Complex.I * (y : ℂ)) = Complex.I * ((1 / y : ℝ) : ℂ) := by
    have hyc : (y : ℂ) * ((1 / y : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_one_div_cancel hy.ne', Complex.ofReal_one]
    field_simp [Complex.I_ne_zero, hy.ne']
    rw [Complex.I_sq, mul_assoc, hyc, mul_one]
  rw [hneg, sqrt_I_mul_ofReal y hy] at h
  have h' : ModularForm.eta (Complex.I * ((1 / y : ℝ) : ℂ)) =
      (Real.sqrt y : ℂ) * ModularForm.eta (Complex.I * (y : ℂ)) := by
    rw [h]
    field_simp [sqrt_I_ne_zero]
  rw [h']
  have hsqrty : (Real.sqrt y : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hy).ne'
  field_simp [hsqrty]
  rw [show Real.sqrt (1 / y) = (Real.sqrt y)⁻¹ by
    rw [show (1 / y : ℝ) = y⁻¹ by field_simp, Real.sqrt_inv]]
  rw [Complex.ofReal_inv, mul_assoc, inv_mul_cancel₀ hsqrty, mul_one]

lemma etaI_modular (y : ℝ) (hy : 0 < y) :
    etaI y = Real.sqrt (1 / y) * etaI (1 / y) := by
  have h := eta_imaginary_modular y hy
  rw [← ofReal_etaI hy, ← ofReal_etaI (one_div_pos.mpr hy)] at h
  exact_mod_cast h

end etaModular

section tower

lemma Ztower_eq_etaI (β R : ℝ) (hβ : 0 < β) (hR : 0 < R) :
    Ztower β R = Real.exp (-β / (12 * R)) / (etaI (β / (2 * π * R))) ^ 2 := by
  rw [Ztower, etaI]
  have hq : 0 < Real.exp (-(β / R)) := Real.exp_pos _
  have hq1 : Real.exp (-(β / R)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < β / R := div_pos hβ hR
    linarith
  have hexp1 : -π * (β / (2 * π * R)) / 12 = -(β / (24 * R)) := by
    field_simp
    ring
  have hexp2 : -2 * π * (β / (2 * π * R)) = -(β / R) := by
    field_simp
  have hsq : (Real.exp (-(β / (24 * R)))) ^ 2 = Real.exp (-(β / (12 * R))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring_nf
  have hP : qPochInv (Real.exp (-(β / R))) ≠ 0 :=
    qPochInv_ne_zero (le_of_lt hq) hq1
  rw [hexp1, hexp2, div_pow, hsq]
  field_simp [hP, Real.exp_ne_zero]

lemma Ztower_eq_high_temp (β R : ℝ) (hβ : 0 < β) (hR : 0 < R) :
    Ztower β R = (β / (2 * π * R)) *
      Real.exp (π ^ 2 * R / (3 * β) - β / (12 * R)) *
      (qPochInv (Real.exp (-4 * π ^ 2 * R / β))) ^ 2 := by
  rw [Ztower_eq_etaI β R hβ hR]
  set y : ℝ := β / (2 * π * R) with hydef
  have hy : 0 < y := by
    rw [hydef]
    positivity
  have hmod := etaI_modular y hy
  have hsq : (etaI y) ^ 2 = (1 / y) * (etaI (1 / y)) ^ 2 := by
    rw [hmod, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 / y)]
  rw [hsq]
  have hyinv : (1 / y) = 2 * π * R / β := by
    rw [hydef]
    field_simp
  rw [hyinv]
  unfold etaI
  have hqeq : -2 * π * (2 * π * R / β) = -(4 * π ^ 2 * R / β) := by ring
  rw [hqeq]
  rw [div_pow]
  have hexp : (Real.exp (-π * (2 * π * R / β) / 12)) ^ 2 =
      Real.exp (-(π ^ 2 * R / (3 * β))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
    ring
  rw [hexp]
  have hP : qPochInv (Real.exp (-4 * π ^ 2 * R / β)) ≠ 0 := by
    apply qPochInv_ne_zero
    · positivity
    · apply Real.exp_lt_one_iff.mpr
      have hneg : -4 * π ^ 2 * R / β = -(4 * π ^ 2 * R / β) := by ring
      rw [hneg]
      have hpos : 0 < 4 * π ^ 2 * R / β := by positivity
      linarith
  rw [hydef]
  field_simp [hP, Real.exp_ne_zero]
  have hexp_add : Real.exp (-(R * π ^ 2 / (β * 3))) *
      Real.exp ((12 * R ^ 2 * π ^ 2 - β ^ 2 * 3) / (β * 12 * R * 3)) =
      Real.exp (-(β / (12 * R))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [show Real.exp (-(R * π ^ 2 / (β * 3))) *
        qPochInv (Real.exp (-(R * π ^ 2 * 4 / β))) ^ 2 *
        Real.exp ((12 * R ^ 2 * π ^ 2 - β ^ 2 * 3) / (β * 12 * R * 3))
      = (Real.exp (-(R * π ^ 2 / (β * 3))) *
          Real.exp ((12 * R ^ 2 * π ^ 2 - β ^ 2 * 3) / (β * 12 * R * 3))) *
        qPochInv (Real.exp (-(R * π ^ 2 * 4 / β))) ^ 2 by ring]
  rw [hexp_add]

end tower

end

end KK

namespace KK

noncomputable section

section intProd

lemma multipliable_inv_one_sub_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Multipliable fun k : ℕ => (1 - q ^ (k + 1))⁻¹ :=
  (multipliable_one_sub_pow_real hq0 hq1).inv₀ (one_sub_pow_tprod_ne_zero hq0 hq1)

/-- The product over nonzero integer momenta equals the square of the positive-mode product. -/
lemma Ztower_eq_int_prod (β R : ℝ) (hβ : 0 < β) (hR : 0 < R) :
    Ztower β R =
      ∏' k : ℤ, if k = 0 then 1
        else (1 - (Real.exp (-(β / R))) ^ k.natAbs)⁻¹ := by
  set q : ℝ := Real.exp (-(β / R)) with hqdef
  have hq0 : 0 ≤ q := le_of_lt (Real.exp_pos _)
  have hq1 : q < 1 := by
    rw [hqdef, Real.exp_lt_one_iff]
    have : 0 < β / R := div_pos hβ hR
    linarith
  let f : ℤ → ℝ := fun k => if k = 0 then 1 else (1 - q ^ k.natAbs)⁻¹
  have hfpos : Multipliable fun n : ℕ => f (n + 1) := by
    have h := multipliable_inv_one_sub_pow hq0 hq1
    convert h using 1
    ext n
    have hn1 : (↑n + 1 : ℤ) ≠ 0 := by omega
    have hna : (↑n + 1 : ℤ).natAbs = n + 1 := by
      rw [show (↑n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    change (if (↑n + 1 : ℤ) = 0 then 1 else (1 - q ^ (↑n + 1 : ℤ).natAbs)⁻¹) = _
    rw [if_neg hn1, hna]
  have hfneg : Multipliable fun n : ℕ => f (-(n + 1)) := by
    have h := multipliable_inv_one_sub_pow hq0 hq1
    convert h using 1
    ext n
    have hn1 : (-(↑n + 1 : ℤ)) ≠ 0 := by omega
    have hna : (-(↑n + 1 : ℤ)).natAbs = n + 1 := by
      rw [show (-(↑n + 1 : ℤ)) = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_neg, Int.natAbs_natCast]
    change (if (-(↑n + 1 : ℤ)) = 0 then 1 else (1 - q ^ (-(↑n + 1 : ℤ)).natAbs)⁻¹) = _
    rw [if_neg hn1, hna]
  have hf : Multipliable f := Multipliable.of_add_one_of_neg_add_one hfpos hfneg
  have hprod := tprod_of_add_one_of_neg_add_one hfpos hfneg
  -- (∏' n, f (n+1)) * f 0 * (∏' n, f (-(n+1))) = ∏' k, f k
  change Ztower β R = ∏' k : ℤ, f k
  rw [hprod]
  have hpos : (∏' n : ℕ, f (n + 1)) = qPochInv q := by
    rw [qPochInv]
    congr 1 with n
  have hneg : (∏' n : ℕ, f (-(n + 1))) = qPochInv q := by
    rw [qPochInv]
    congr 1 with n
  rw [hpos, hneg]
  simp only [f, ↓reduceIte]
  rw [Ztower, hqdef]
  ring

end intProd

end

end KK

open Real Complex

namespace KK

noncomputable section

lemma summable_log_inv_one_sub_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun k : ℕ => Real.log ((1 - q ^ (k + 1))⁻¹) := by
  have hsum : Summable fun k : ℕ => -(q ^ (k + 1)) := (summable_pow_mul hq0 hq1).neg
  have h := Real.summable_log_one_add_of_summable hsum
  have h2 := h.neg
  refine h2.congr fun k => ?_
  rw [Real.log_inv]
  simp only [sub_eq_add_neg]

lemma log_qPochInv_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Real.log (qPochInv q) = ∑' k : ℕ, Real.log ((1 - q ^ (k + 1))⁻¹) := by
  have hpos : ∀ k : ℕ, 0 < (1 - q ^ (k + 1))⁻¹ := by
    intro k
    have hpow : q ^ (k + 1) < 1 := pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero k)
    have hpos1 : 0 < 1 - q ^ (k + 1) := by linarith [pow_nonneg hq0 (k + 1)]
    positivity
  have hsum := summable_log_inv_one_sub_pow hq0 hq1
  have ht := Real.rexp_tsum_eq_tprod hpos hsum
  have hqP : qPochInv q = Real.exp (∑' k : ℕ, Real.log ((1 - q ^ (k + 1))⁻¹)) := by
    simpa [qPochInv] using ht.symm
  rw [hqP, Real.log_exp]

lemma log_qPochInv_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 ≤ Real.log (qPochInv q) := by
  rw [log_qPochInv_eq hq0 hq1]
  apply tsum_nonneg
  intro k
  have hpow : q ^ (k + 1) < 1 := pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero k)
  have hpos1 : 0 < 1 - q ^ (k + 1) := by linarith [pow_nonneg hq0 (k + 1)]
  have hle1 : 1 - q ^ (k + 1) ≤ 1 := by linarith [pow_nonneg hq0 (k + 1)]
  rw [Real.log_inv]
  have := Real.log_nonpos hpos1.le hle1
  linarith

lemma log_qPochInv_exp_neg_le (x : ℝ) (hx : 0 < x) :
    Real.log (qPochInv (Real.exp (-x))) ≤
      Real.exp (-x) / (1 - Real.exp (-x)) ^ 2 := by
  set r := Real.exp (-x) with hr
  have hr0 : 0 ≤ r := le_of_lt (Real.exp_pos _)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [log_qPochInv_eq hr0 hr1]
  have hterm : ∀ k : ℕ, Real.log ((1 - r ^ (k + 1))⁻¹) ≤
      r / (1 - r) * r ^ k := by
    intro k
    have hpow_nonneg : 0 ≤ r ^ (k + 1) := pow_nonneg hr0 _
    have hpow_lt : r ^ (k + 1) < 1 := pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero k)
    have hpos1 : 0 < 1 - r ^ (k + 1) := by linarith
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos1)
    have hpow_le : r ^ (k + 1) ≤ r := by
      have hk1 : r ^ k ≤ 1 := pow_le_one₀ hr0 hr1.le
      rw [pow_succ]
      nlinarith [pow_nonneg hr0 k]
    have hge : 1 - r ≤ 1 - r ^ (k + 1) := by linarith
    have hfrac : r ^ (k + 1) / (1 - r ^ (k + 1)) ≤ r ^ (k + 1) / (1 - r) := by
      rw [div_le_div_iff₀ hpos1 (by linarith : 0 < 1 - r)]
      nlinarith [pow_nonneg hr0 (k + 1), pow_nonneg hr0 1]
    have heq : (1 - r ^ (k + 1))⁻¹ - 1 = r ^ (k + 1) / (1 - r ^ (k + 1)) := by
      field_simp [ne_of_gt hpos1]
      ring
    calc Real.log ((1 - r ^ (k + 1))⁻¹) ≤ (1 - r ^ (k + 1))⁻¹ - 1 := hlog
      _ = r ^ (k + 1) / (1 - r ^ (k + 1)) := heq
      _ ≤ r ^ (k + 1) / (1 - r) := hfrac
      _ = r / (1 - r) * r ^ k := by
        field_simp [show (1 - r) ≠ 0 by linarith]
        ring
  have hsumlog := summable_log_inv_one_sub_pow hr0 hr1
  have hsumgeom : Summable fun k : ℕ => r / (1 - r) * r ^ k :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  calc ∑' k : ℕ, Real.log ((1 - r ^ (k + 1))⁻¹)
      ≤ ∑' k : ℕ, r / (1 - r) * r ^ k := Summable.tsum_le_tsum hterm hsumlog hsumgeom
    _ = r / (1 - r) * ∑' k : ℕ, r ^ k := tsum_mul_left
    _ = r / (1 - r) * (1 - r)⁻¹ := by rw [tsum_geometric_of_lt_one hr0 hr1]
    _ = r / (1 - r) ^ 2 := by
      field_simp [show (1 - r) ≠ 0 by linarith]

end

end KK

namespace KK

noncomputable section

lemma Ztower_log_eq (β R : ℝ) (hβ : 0 < β) (hR : 0 < R) :
    Real.log (Ztower β R) =
      Real.log (β / (2 * π * R)) + (π ^ 2 * R / (3 * β) - β / (12 * R))
        + 2 * Real.log (qPochInv (Real.exp (-4 * π ^ 2 * R / β))) := by
  rw [Ztower_eq_high_temp β R hβ hR]
  have hA : 0 < β / (2 * π * R) := by positivity
  have hP : 0 < qPochInv (Real.exp (-4 * π ^ 2 * R / β)) := by
    apply qPochInv_pos
    · positivity
    · apply Real.exp_lt_one_iff.mpr
      have hpos : 0 < 4 * π ^ 2 * R / β := by positivity
      have hneg : -4 * π ^ 2 * R / β = -(4 * π ^ 2 * R / β) := by ring
      rw [hneg]
      linarith
  have hExp : 0 < Real.exp (π ^ 2 * R / (3 * β) - β / (12 * R)) := Real.exp_pos _
  rw [Real.log_mul (mul_ne_zero hA.ne' hExp.ne') (pow_ne_zero 2 hP.ne'),
    Real.log_mul hA.ne' hExp.ne', Real.log_exp, Real.log_pow]
  ring

theorem Ztower_log_asymptotic (R : ℝ) (hR : 0 < R) :
    (fun β : ℝ => Real.log (Ztower β R) -
        (π ^ 2 * R / (3 * β) - β / (12 * R) + Real.log (β / (2 * π * R))))
      =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun β : ℝ => Real.exp (-4 * π ^ 2 * R / β)) := by
  refine Asymptotics.IsBigO.of_bound (2 * ((1 - Real.exp (-1))⁻¹) ^ 2) ?_
  have hmem : Set.Ioo (0 : ℝ) (4 * π ^ 2 * R) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
    apply Ioo_mem_nhdsGT
    positivity
  filter_upwards [hmem] with β hβ
  rcases hβ with ⟨hβ0, hβle⟩
  set x : ℝ := 4 * π ^ 2 * R / β with hxdef
  have hxpos : 0 < x := by
    rw [hxdef]; positivity
  have hxge : 1 ≤ x := by
    rw [hxdef, le_div_iff₀ hβ0]
    linarith
  have hr0 : 0 ≤ Real.exp (-x) := le_of_lt (Real.exp_pos _)
  have hr1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hPpos : 0 < qPochInv (Real.exp (-x)) := qPochInv_pos hr0 hr1
  have hlog_nonneg : 0 ≤ Real.log (qPochInv (Real.exp (-x))) :=
    log_qPochInv_nonneg hr0 hr1
  have hlog_le : Real.log (qPochInv (Real.exp (-x))) ≤
      Real.exp (-x) / (1 - Real.exp (-x)) ^ 2 :=
    log_qPochInv_exp_neg_le x hxpos
  -- bound the denominator
  have hexp_le : Real.exp (-x) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have hden_pos : 0 < 1 - Real.exp (-1) := by
    have := Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)
    linarith
  have hden_le : 1 - Real.exp (-1) ≤ 1 - Real.exp (-x) := by linarith
  have hden_x_pos : 0 < 1 - Real.exp (-x) := by linarith
  have hinv_le : (1 - Real.exp (-x))⁻¹ ≤ (1 - Real.exp (-1))⁻¹ :=
    inv_anti₀ hden_pos hden_le
  have hinv_sq_le : ((1 - Real.exp (-x))⁻¹) ^ 2 ≤ ((1 - Real.exp (-1))⁻¹) ^ 2 := by
    have h1 : 0 ≤ (1 - Real.exp (-x))⁻¹ := inv_nonneg.mpr hden_x_pos.le
    have h2 : (1 - Real.exp (-x))⁻¹ ≤ (1 - Real.exp (-1))⁻¹ := hinv_le
    have h3 : 0 ≤ (1 - Real.exp (-1))⁻¹ := inv_nonneg.mpr hden_pos.le
    calc ((1 - Real.exp (-x))⁻¹) ^ 2 = ((1 - Real.exp (-x))⁻¹) ^ 2 := by ring
      _ ≤ ((1 - Real.exp (-1))⁻¹) ^ 2 := by
        exact pow_le_pow_left₀ h1 h2 2
      _ = ((1 - Real.exp (-1))⁻¹) ^ 2 := by ring
  have hbound : Real.log (qPochInv (Real.exp (-x))) ≤
      ((1 - Real.exp (-1))⁻¹) ^ 2 * Real.exp (-x) := by
    calc Real.log (qPochInv (Real.exp (-x)))
        ≤ Real.exp (-x) / (1 - Real.exp (-x)) ^ 2 := hlog_le
      _ = Real.exp (-x) * ((1 - Real.exp (-x))⁻¹) ^ 2 := by rw [div_eq_mul_inv, inv_pow]
      _ ≤ Real.exp (-x) * ((1 - Real.exp (-1))⁻¹) ^ 2 := by
        exact mul_le_mul_of_nonneg_left hinv_sq_le hr0
      _ = ((1 - Real.exp (-1))⁻¹) ^ 2 * Real.exp (-x) := by ring
  have hf : Real.log (Ztower β R) -
        (π ^ 2 * R / (3 * β) - β / (12 * R) + Real.log (β / (2 * π * R)))
      = 2 * Real.log (qPochInv (Real.exp (-x))) := by
    rw [Ztower_log_eq β R hβ0 hR]
    rw [hxdef]
    ring_nf
  rw [hf, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ 2 * Real.log (qPochInv (Real.exp (-x)))),
    abs_of_pos (Real.exp_pos _)]
  rw [show -4 * π ^ 2 * R / β = -x by rw [hxdef]; ring]
  calc 2 * Real.log (qPochInv (Real.exp (-x)))
      ≤ 2 * (((1 - Real.exp (-1))⁻¹) ^ 2 * Real.exp (-x)) := by linarith
    _ = 2 * ((1 - Real.exp (-1))⁻¹) ^ 2 * Real.exp (-x) := by ring

end

end KK

namespace KK

noncomputable section

/-- Paper (3.5) in complex form: `Z_tower(β) = e^{−β/(12R)} / η(iβ/(2πR))²`. -/
theorem Ztower_eq_eta_complex (β R : ℝ) (hβ : 0 < β) (hR : 0 < R) :
    (Ztower β R : ℂ) =
      Complex.exp (-(β : ℂ) / (12 * (R : ℂ))) /
        (ModularForm.eta (Complex.I * ((β / (2 * π * R) : ℝ) : ℂ))) ^ 2 := by
  have hy : 0 < β / (2 * π * R) := by positivity
  rw [Ztower_eq_etaI β R hβ hR, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_exp,
    ← ofReal_etaI hy]
  congr 2
  push_cast
  ring_nf

/-- Paper (3.5) with the `k = 0` factor omitted and `e^{−β|k|/R}` written explicitly. -/
theorem Ztower_eq_int_prod' (β R : ℝ) (hβ : 0 < β) (hR : 0 < R) :
    Ztower β R =
      ∏' k : ℤ, if k = 0 then 1
        else (1 - Real.exp (-(β / R) * (k.natAbs : ℝ)))⁻¹ := by
  rw [Ztower_eq_int_prod β R hβ hR]
  congr 1 with k
  split_ifs with hk
  · rfl
  · congr 1
    rw [← Real.exp_nat_mul]
    congr 1
    ring_nf

end

end KK


/-!
# T-duality with winding and SL(2,ℤ) on T² (paper §2.3, Prop. 2.11; note Prop. 3.5)

This file formalises:
* (i) the circle mass formula `m²_{k,w} = k²/R² + w² R²/α'^2` and its invariance under
  `R ↦ α'/R`, `k ↔ w`;
* (ii) invariance of the KK mass `nᵀ γ⁻¹ n` under `γ ↦ Mᵀ γ M`, `n ↦ Mᵀ n` for `det M = 1`;
* the parametrisation `γ̄ = (1/τ₂) !![1, τ₁; τ₁, |τ|²]` of symmetric positive-definite
  unimodular metrics, and the trace identity
  `(1/4) Tr(γ̄⁻¹ dγ̄)² = (dτ₁² + dτ₂²)/(2 τ₂²)`;
* invariance of the metric `(dτ₁² + dτ₂²)/(2 τ₂²)` under the Möbius action
  `τ ↦ (aτ+b)/(cτ+d)` for `ad − bc = 1`.
-/

open Matrix Complex

namespace KK

noncomputable section

/-! ## (i) Circle with momentum and winding -/

/-- Mass squared of a state with momentum `k` and winding `w` on a circle of radius `R`. -/
noncomputable def m2Winding (R α' : ℝ) (k w : ℤ) : ℝ :=
  (k : ℝ) ^ 2 / R ^ 2 + (w : ℝ) ^ 2 * R ^ 2 / α' ^ 2

/-- T-duality `R ↦ α'/R`, `k ↔ w` leaves the mass squared invariant. -/
theorem m2Winding_tdual (R α' : ℝ) (hR : 0 < R) (hα' : 0 < α') (k w : ℤ) :
    m2Winding (α' / R) α' w k = m2Winding R α' k w := by
  unfold m2Winding
  field_simp [hR.ne', hα'.ne']
  ring

/-! ## (ii) SL(2,ℤ) invariance of the KK mass on T² -/

/-- `M (Mᵀ γ M)⁻¹ Mᵀ = γ⁻¹` when `det M = 1`. -/
lemma matrix_inv_conj (M γ : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det = 1) :
    M * (Mᵀ * γ * M)⁻¹ * Mᵀ = γ⁻¹ := by
  have hMunit : IsUnit M.det := by
    rw [hM]; exact isUnit_one
  have hA : (Mᵀ * γ * M)⁻¹ = M⁻¹ * γ⁻¹ * (Mᵀ)⁻¹ := by
    rw [Matrix.mul_assoc, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  rw [hA]
  have h1 : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hMunit
  have h2 : (Mᵀ)⁻¹ * Mᵀ = 1 := by
    rw [← Matrix.transpose_nonsing_inv, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv M hMunit, Matrix.transpose_one]
  calc M * (M⁻¹ * γ⁻¹ * (Mᵀ)⁻¹) * Mᵀ
      = (M * M⁻¹) * γ⁻¹ * ((Mᵀ)⁻¹ * Mᵀ) := by noncomm_ring
    _ = γ⁻¹ := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

/-- The KK mass `nᵀ γ⁻¹ n` is invariant under `γ ↦ Mᵀ γ M`, `n ↦ Mᵀ n` when `det M = 1`. -/
theorem sl2_mass_invariant (M γ : Matrix (Fin 2) (Fin 2) ℝ) (n : Fin 2 → ℝ)
    (hM : M.det = 1) :
    (Mᵀ *ᵥ n) ⬝ᵥ ((Mᵀ * γ * M)⁻¹ *ᵥ (Mᵀ *ᵥ n)) = n ⬝ᵥ (γ⁻¹ *ᵥ n) := by
  have hkey : ∀ w : Fin 2 → ℝ, (Mᵀ *ᵥ n) ⬝ᵥ w = n ⬝ᵥ (M *ᵥ w) := by
    intro w
    rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec]
  rw [hkey]
  have hvec : M *ᵥ ((Mᵀ * γ * M)⁻¹ *ᵥ (Mᵀ *ᵥ n))
      = (M * (Mᵀ * γ * M)⁻¹ * Mᵀ) *ᵥ n := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hvec, matrix_inv_conj M γ hM]

/-! ## Modular parameter and the trace metric (3.9) -/

/-- The unimodular symmetric metric `γ̄(τ₁, τ₂) = (1/τ₂) [[1, τ₁], [τ₁, |τ|²]]`. -/
noncomputable def gammaBar (τ₁ τ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / τ₂, τ₁ / τ₂; τ₁ / τ₂, (τ₁ ^ 2 + τ₂ ^ 2) / τ₂]

/-- The inverse matrix `γ̄⁻¹` (valid when `τ₂ ≠ 0`). -/
noncomputable def gammaBarInv (τ₁ τ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(τ₁ ^ 2 + τ₂ ^ 2) / τ₂, -τ₁ / τ₂; -τ₁ / τ₂, 1 / τ₂]

/-- The differential `dγ̄` for `dτ₁, dτ₂`. -/
noncomputable def dgammaBar (τ₁ τ₂ dτ₁ dτ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![ -dτ₂ / τ₂ ^ 2, dτ₁ / τ₂ - τ₁ * dτ₂ / τ₂ ^ 2;
      dτ₁ / τ₂ - τ₁ * dτ₂ / τ₂ ^ 2,
      2 * τ₁ * dτ₁ / τ₂ + (1 - τ₁ ^ 2 / τ₂ ^ 2) * dτ₂]

lemma gammaBar_det (τ₁ τ₂ : ℝ) (hτ₂ : τ₂ ≠ 0) :
    (gammaBar τ₁ τ₂).det = 1 := by
  simp [gammaBar, Matrix.det_fin_two]
  field_simp [hτ₂]
  ring

lemma gammaBar_symm (τ₁ τ₂ : ℝ) : (gammaBar τ₁ τ₂)ᵀ = gammaBar τ₁ τ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gammaBar]

lemma gammaBar_mul_inv (τ₁ τ₂ : ℝ) (hτ₂ : τ₂ ≠ 0) :
    gammaBar τ₁ τ₂ * gammaBarInv τ₁ τ₂ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gammaBar, gammaBarInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hτ₂] <;> ring

lemma gammaBar_inv (τ₁ τ₂ : ℝ) (hτ₂ : τ₂ ≠ 0) :
    (gammaBar τ₁ τ₂)⁻¹ = gammaBarInv τ₁ τ₂ :=
  Matrix.inv_eq_right_inv (gammaBar_mul_inv τ₁ τ₂ hτ₂)

/-- The quadratic form of `γ̄(τ₁,τ₂)` is positive definite for `τ₂ > 0`. -/
lemma gammaBar_dotProduct_pos (τ₁ τ₂ : ℝ) (hτ₂ : 0 < τ₂) (x : Fin 2 → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (gammaBar τ₁ τ₂ *ᵥ x) := by
  have hform : x ⬝ᵥ (gammaBar τ₁ τ₂ *ᵥ x) =
      ((x 0 + τ₁ * x 1) ^ 2 + τ₂ ^ 2 * (x 1) ^ 2) / τ₂ := by
    simp [gammaBar, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    field_simp
    ring
  rw [hform]
  apply div_pos _ hτ₂
  rcases eq_or_ne (x 1) 0 with h1 | h1
  · have h0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      ext i
      fin_cases i <;> simp [h0, h1]
    rw [h1]
    simpa using sq_pos_of_ne_zero h0
  · have hsq : 0 < τ₂ ^ 2 * (x 1) ^ 2 := by positivity
    nlinarith [sq_nonneg (x 0 + τ₁ * x 1)]

/-- Every symmetric matrix with determinant `1` and positive `(0,0)` entry is `γ̄(τ₁,τ₂)`. -/
lemma gammaBar_param (γ : Matrix (Fin 2) (Fin 2) ℝ)
    (hsymm : γᵀ = γ) (hdet : γ.det = 1) (ha : 0 < γ 0 0) :
    ∃ τ₁ τ₂ : ℝ, 0 < τ₂ ∧ γ = gammaBar τ₁ τ₂ := by
  have h10 : γ 1 0 = γ 0 1 := by
    have := congrFun (congrFun hsymm 0) 1
    simpa using this
  have hdet' : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet
  refine ⟨γ 0 1 / γ 0 0, 1 / γ 0 0, by positivity, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gammaBar, h10]
  all_goals field_simp [ha.ne']
  all_goals try ring_nf
  rw [h10] at hdet'
  linarith

/-- Equation (3.9): `(1/4) Tr(γ̄⁻¹ dγ̄)² = (dτ₁² + dτ₂²)/(2 τ₂²)`. -/
theorem trace_metric_gammaBar (τ₁ τ₂ dτ₁ dτ₂ : ℝ) (hτ₂ : τ₂ ≠ 0) :
    (1 / 4) * Matrix.trace ((gammaBar τ₁ τ₂)⁻¹ * dgammaBar τ₁ τ₂ dτ₁ dτ₂ *
        (gammaBar τ₁ τ₂)⁻¹ * dgammaBar τ₁ τ₂ dτ₁ dτ₂)
      = (dτ₁ ^ 2 + dτ₂ ^ 2) / (2 * τ₂ ^ 2) := by
  rw [gammaBar_inv τ₁ τ₂ hτ₂]
  simp [gammaBarInv, dgammaBar, Matrix.trace, Fin.sum_univ_two]
  field_simp [hτ₂]
  ring

/-! ## Möbius invariance of the modular metric -/

/-- The conformal metric on the upper half-plane, written on tangent vectors `v : ℂ`. -/
noncomputable def tauMetric (τ v : ℂ) : ℝ := ‖v‖ ^ 2 / (2 * τ.im ^ 2)

lemma tauMetric_eq_real (τ₁ τ₂ dτ₁ dτ₂ : ℝ) :
    tauMetric (τ₁ + τ₂ * I) (dτ₁ + dτ₂ * I) =
      (dτ₁ ^ 2 + dτ₂ ^ 2) / (2 * τ₂ ^ 2) := by
  unfold tauMetric
  have him : (τ₁ + τ₂ * I).im = τ₂ := by simp
  rw [him]
  have hnorm : ‖(dτ₁ : ℂ) + dτ₂ * I‖ ^ 2 = dτ₁ ^ 2 + dτ₂ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    ring
  rw [hnorm]

/-- Imaginary part of a Möbius transformation with `ad − bc = 1`. -/
lemma im_moebius (a b c d : ℝ) (hdet : a * d - b * c = 1)
    (τ : ℂ) (hden : c * τ + d ≠ 0) :
    ((a * τ + b) / (c * τ + d)).im = τ.im / Complex.normSq (c * τ + d) := by
  rw [Complex.div_im]
  have hns : Complex.normSq (c * τ + d) ≠ 0 := (Complex.normSq_pos.mpr hden).ne'
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  field_simp [hns]
  linear_combination τ.im * hdet

/-- `τ ↦ (aτ+b)/(cτ+d)` is conformal for the metric `‖dτ‖²/(2 (Im τ)²)`. -/
theorem tauMetric_moebius_invariant (a b c d : ℝ) (hdet : a * d - b * c = 1)
    (τ v : ℂ) (hτ : τ.im ≠ 0) (hden : c * τ + d ≠ 0) :
    tauMetric ((a * τ + b) / (c * τ + d)) ((1 / (c * τ + d) ^ 2) * v) = tauMetric τ v := by
  unfold tauMetric
  rw [im_moebius a b c d hdet τ hden]
  have hns : Complex.normSq (c * τ + d) ≠ 0 := (Complex.normSq_pos.mpr hden).ne'
  rw [norm_mul, norm_div, norm_one, norm_pow]
  have hns' : ‖c * τ + d‖ ^ 2 = Complex.normSq (c * τ + d) :=
    (Complex.normSq_eq_norm_sq _).symm
  rw [hns']
  field_simp [hns, hτ]

end

end KK

namespace KK

noncomputable section

/-- Injectivity of the modular parametrisation on the upper half-plane. -/
lemma gammaBar_injective {τ₁ τ₂ σ₁ σ₂ : ℝ} (hτ₂ : 0 < τ₂) (hσ₂ : 0 < σ₂)
    (h : gammaBar τ₁ τ₂ = gammaBar σ₁ σ₂) : τ₁ = σ₁ ∧ τ₂ = σ₂ := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp [gammaBar] at h00 h01
  subst h00
  exact ⟨by field_simp [hτ₂.ne'] at h01; linarith, rfl⟩

/-- The action `γ ↦ Mᵀ γ M` of `M = !![a,b;c,d]` with `det M = 1` on `γ̄(τ)` is
`γ̄(τ')` with `τ' = (d τ + b)/(c τ + a)` (the transpose-inverse convention; replacing
`M` by `!![d,b;c,a]` gives the paper's `τ ↦ (aτ+b)/(cτ+d)`). -/
theorem gammaBar_SL2_action (a b c d τ₁ τ₂ : ℝ) (hdet : a * d - b * c = 1)
    (hτ₂ : τ₂ ≠ 0) (hden : c * (τ₁ + τ₂ * Complex.I) + a ≠ 0) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, d]
    let τ : ℂ := τ₁ + τ₂ * Complex.I
    let τ' : ℂ := (d * τ + b) / (c * τ + a)
    Mᵀ * gammaBar τ₁ τ₂ * M = gammaBar τ'.re τ'.im := by
  intro M τ τ'
  set D : ℝ := Complex.normSq (c * τ + a) with hDdef
  have hD : D ≠ 0 := by
    rw [hDdef]
    exact (Complex.normSq_pos.mpr hden).ne'
  have hDexp : c * τ₁ * a * 2 + c ^ 2 * τ₁ ^ 2 + c ^ 2 * τ₂ ^ 2 + a ^ 2 ≠ 0 := by
    have hns : Complex.normSq (c * (τ₁ + τ₂ * I) + a) ≠ 0 :=
      (Complex.normSq_pos.mpr hden).ne'
    convert hns using 1
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  have him' : τ'.im = τ₂ / D := by
    rw [hDdef]
    simp only [τ', τ]
    rw [Complex.div_im]
    simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
    have hD' : (c * τ₁ + a) * (c * τ₁ + a) + c * τ₂ * (c * τ₂) ≠ 0 := by
      have hns : Complex.normSq (c * (τ₁ + τ₂ * I) + a) ≠ 0 :=
        (Complex.normSq_pos.mpr hden).ne'
      convert hns using 1
      simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    field_simp [hD', hDexp]
    field_simp [hD', hDexp]
    have hEq : d * (c * τ₁ + a) - c * (d * τ₁ + b) = 1 := by
      linear_combination hdet
    rw [hEq]
  have hre' : τ'.re = ((d * τ₁ + b) * (c * τ₁ + a) + d * c * τ₂ ^ 2) / D := by
    rw [hDdef]
    simp only [τ', τ]
    rw [Complex.div_re]
    simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
    field_simp [hDexp]
  have hDval : D = c * τ₁ * a * 2 + c ^ 2 * τ₁ ^ 2 + c ^ 2 * τ₂ ^ 2 + a ^ 2 := by
    rw [hDdef]
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, τ]
    ring
  have hτ'im_ne : τ'.im ≠ 0 := by
    rw [him']
    exact div_ne_zero hτ₂ hD
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M, gammaBar, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [him']
    field_simp [hτ₂, hD]
    rw [hDval]
    ring_nf
  · rw [hre', him']
    field_simp [hτ₂, hD]
    ring
  · rw [hre', him']
    field_simp [hτ₂, hD]
    ring
  · rw [hre', him']
    field_simp [hτ₂, hD]
    rw [hDval]
    linear_combination τ₂ ^ 2 * (a * d - b * c + 1) * hdet

end

end KK

namespace KK

noncomputable section

/-- `SL(2,ℤ)` form of `sl2_mass_invariant`: for an integer matrix `M` with `det M = 1`
(embedded in `M₂(ℝ)`), the KK mass `nᵀ γ⁻¹ n` is invariant under `γ ↦ Mᵀ γ M`, `n ↦ Mᵀ n`. -/
theorem sl2Z_mass_invariant (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det = 1)
    (γ : Matrix (Fin 2) (Fin 2) ℝ) (n : Fin 2 → ℝ) :
    let MR : Matrix (Fin 2) (Fin 2) ℝ := M.map (fun z : ℤ => (z : ℝ))
    (MRᵀ *ᵥ n) ⬝ᵥ ((MRᵀ * γ * MR)⁻¹ *ᵥ (MRᵀ *ᵥ n)) = n ⬝ᵥ (γ⁻¹ *ᵥ n) := by
  intro MR
  apply sl2_mass_invariant MR γ n
  have h := RingHom.map_det (Int.castRingHom ℝ) M
  have hMR : MR = (Int.castRingHom ℝ).mapMatrix M := by
    ext i j
    rfl
  rw [hMR, ← h, hM]
  simp

/-- Every positive-definite symmetric unimodular `2 × 2` matrix is `γ̄(τ₁, τ₂)` with `τ₂ > 0`. -/
theorem gammaBar_param_of_posdef (γ : Matrix (Fin 2) (Fin 2) ℝ) (hsymm : γᵀ = γ)
    (hdet : γ.det = 1) (hpos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (γ *ᵥ x)) :
    ∃ τ₁ τ₂ : ℝ, 0 < τ₂ ∧ γ = gammaBar τ₁ τ₂ := by
  apply gammaBar_param γ hsymm hdet
  have h := hpos ![1, 0] (by intro h; simp at h)
  simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h

end

end KK


/-!
# Timelike circle and Wick rotation (paper §2.3, Prop. 2.12; note §4, Prop. 4.1)

The curvature identity (4.1) is the `ε = -1` case of the KK Ricci identity (Lemma 2.1),
formalised in the Ricci-identity file.  Here we formalise the spectral and sign consequences:
* the mode `e^{ikθ}` on the circle is periodic, has Laplacian eigenvalue `−k²`, and therefore
  the KK tower mass is `m_k² = m_0² + ε k²/R²` (`ε = +1` spacelike, `ε = −1` timelike);
* for `ε = −1`, every nonzero KK level is tachyonic when `m_0 = 0`;
* the Maxwell coefficient `−ε/4` changes sign (ghost vector) for `ε = −1`;
* Wick rotation `R = −iβ`, `z = i w` maps the timelike tower to the Euclidean Matsubara
  tower `m_k² = m_0² + k²/β²` and `−(i w)² = w²`.
-/

open Complex Real

namespace KK

noncomputable section

/-- KK tower mass squared with signature parameter `ε`: `m_k² = m_0² + ε (k/R)²`. -/
noncomputable def kkMassSq (ε m0 : ℝ) (k : ℤ) (R : ℝ) : ℝ :=
  m0 ^ 2 + ε * ((k : ℝ) / R) ^ 2

/-- Spacelike circle (`ε = +1`): `m_k² = m_0² + k²/R²`. -/
theorem kkMassSq_spacelike (m0 : ℝ) (k : ℤ) (R : ℝ) :
    kkMassSq 1 m0 k R = m0 ^ 2 + (k : ℝ) ^ 2 / R ^ 2 := by
  unfold kkMassSq
  ring

/-- Timelike circle (`ε = −1`): `m_k² = m_0² − k²/R²`. -/
theorem kkMassSq_timelike (m0 : ℝ) (k : ℤ) (R : ℝ) :
    kkMassSq (-1) m0 k R = m0 ^ 2 - (k : ℝ) ^ 2 / R ^ 2 := by
  unfold kkMassSq
  ring

/-- Massless timelike tower: `m_k² = −k²/R²`. -/
theorem kkMassSq_timelike_zero (k : ℤ) (R : ℝ) :
    kkMassSq (-1) 0 k R = -((k : ℝ) ^ 2 / R ^ 2) := by
  unfold kkMassSq
  ring

/-- Every nonzero level of the massless timelike tower is tachyonic. -/
theorem kkMassSq_timelike_neg (k : ℤ) (hk : k ≠ 0) (R : ℝ) (hR : R ≠ 0) :
    kkMassSq (-1) 0 k R < 0 := by
  rw [kkMassSq_timelike_zero]
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_ne_zero hk'
  have hR2 : 0 < R ^ 2 := sq_pos_of_ne_zero hR
  have hpos : 0 < (k : ℝ) ^ 2 / R ^ 2 := div_pos hk2 hR2
  linarith

/-! ## Circle mode and Laplacian eigenvalue -/

/-- The KK mode `e^{ikθ}` on the unit circle (period `2π`). -/
noncomputable def circleMode (k : ℤ) (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))

lemma circleMode_periodic (k : ℤ) (θ : ℝ) :
    circleMode k (θ + 2 * π) = circleMode k θ := by
  unfold circleMode
  rw [show Complex.I * (k : ℂ) * ((θ + 2 * π : ℝ) : ℂ)
      = Complex.I * (k : ℂ) * (θ : ℂ) + (k : ℂ) * (2 * π * Complex.I) by
        push_cast; ring]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma hasDerivAt_circleMode (k : ℤ) (θ : ℝ) :
    HasDerivAt (circleMode k) (Complex.I * (k : ℂ) * circleMode k θ) θ := by
  unfold circleMode
  have hlinC : HasDerivAt (fun z : ℂ => Complex.I * (k : ℂ) * z)
      (Complex.I * (k : ℂ)) (θ : ℂ) := by
    simpa using (hasDerivAt_id (θ : ℂ)).const_mul (Complex.I * (k : ℂ))
  have hlin : HasDerivAt (fun θ : ℝ => Complex.I * (k : ℂ) * (θ : ℂ))
      (Complex.I * (k : ℂ)) θ := hlinC.comp_ofReal
  simpa [mul_comm, mul_left_comm, mul_assoc] using hlin.cexp

lemma deriv_circleMode (k : ℤ) (θ : ℝ) :
    deriv (circleMode k) θ = Complex.I * (k : ℂ) * circleMode k θ :=
  (hasDerivAt_circleMode k θ).deriv

/-- `∂_θ² e^{ikθ} = −k² e^{ikθ}`. -/
lemma deriv2_circleMode (k : ℤ) (θ : ℝ) :
    deriv (deriv (circleMode k)) θ = -((k : ℂ) ^ 2) * circleMode k θ := by
  have h : deriv (circleMode k) = fun θ => Complex.I * (k : ℂ) * circleMode k θ := by
    ext θ; exact deriv_circleMode k θ
  rw [h]
  have h2 : HasDerivAt (fun θ => Complex.I * (k : ℂ) * circleMode k θ)
      (Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * circleMode k θ)) θ :=
    (hasDerivAt_circleMode k θ).const_mul (Complex.I * (k : ℂ))
  rw [h2.deriv]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The timelike-circle fibre operator `−e^{−2σ} R^{−2} ∂_θ²` acts on `e^{ikθ}` by
`+e^{−2σ} k²/R²`. -/
lemma timelike_fibre_laplacian (k : ℤ) (R σ θ : ℝ) :
    (-(Complex.exp (-2 * (σ : ℂ)) / (R : ℂ) ^ 2)) * deriv (deriv (circleMode k)) θ
      = (Complex.exp (-2 * (σ : ℂ)) * ((k : ℂ) ^ 2) / (R : ℂ) ^ 2) * circleMode k θ := by
  rw [deriv2_circleMode]
  ring

/-- The spacelike-circle fibre operator `+e^{−2σ} R^{−2} ∂_θ²` acts on `e^{ikθ}` by
`−e^{−2σ} k²/R²`. -/
lemma spacelike_fibre_laplacian (k : ℤ) (R σ θ : ℝ) :
    ((Complex.exp (-2 * (σ : ℂ)) / (R : ℂ) ^ 2)) * deriv (deriv (circleMode k)) θ
      = -(Complex.exp (-2 * (σ : ℂ)) * ((k : ℂ) ^ 2) / (R : ℂ) ^ 2) * circleMode k θ := by
  rw [deriv2_circleMode]
  ring

/-! ## Maxwell sign and Wick rotation -/

/-- Coefficient of `e^{2σ} F_{μν}F^{μν}` in the reduced Ricci scalar. -/
noncomputable def maxwellCoeff (ε : ℝ) : ℝ := -ε / 4

lemma maxwellCoeff_timelike : maxwellCoeff (-1) = 1 / 4 := by
  norm_num [maxwellCoeff]

lemma maxwellCoeff_spacelike : maxwellCoeff 1 = -1 / 4 := by
  norm_num [maxwellCoeff]

/-- Complexified mass formula: substituting `R = −iβ` into the timelike tower
`m_0² − k²/R²` gives the Euclidean Matsubara tower `m_0² + k²/β²`. -/
lemma wickRotation_massSq (m0 : ℂ) (k : ℤ) (β : ℂ) (hβ : β ≠ 0) :
    m0 ^ 2 + (-1 : ℂ) * ((k : ℂ) / (-Complex.I * β)) ^ 2 = m0 ^ 2 + ((k : ℂ) / β) ^ 2 := by
  field_simp [hβ, Complex.I_ne_zero]
  rw [Complex.I_sq]
  ring

/-- Wick rotation of the fibre direction: `−(i w)² = w²`, i.e. `z = i w` turns the
timelike fibre `−dz²` into the Euclidean `+dw²`. -/
lemma wickRotation_fibre_sign (w : ℂ) :
    -((Complex.I * w) ^ 2) = w ^ 2 := by
  rw [mul_pow, Complex.I_sq]
  ring

end

end KK


/-!
# Thermal circle, Stefan–Boltzmann and thermal–spatial symmetry (paper §2.3, Thm 2.9; note Thm 3.3)

We define the Casimir coefficient
`C_D = −Γ(D/2) ζ(D) / π^{D/2}`
(with `ζ` the real part of Mathlib's complex `riemannZeta`) and the free-energy and
`log Z` densities on `ℝ^{D−1} × S¹_β`.  We prove:
* `F/V_{D−1} = C_D T^D` with `T = 1/β` (Stefan–Boltzmann);
* `log Z / V_{D−1} = Γ(D/2) ζ(D) / π^{D/2} · T^{D−1}`;
* the thermodynamic relation `log Z/V = −β F/V`;
* the two-circle one-loop effective action `Γ(β,L)` (Poisson-resummed form) is symmetric
  in `β` and `L`, hence `β F(β,L) = L F(L,β)` for `F = Γ/β`.
-/

open Real

namespace KK

noncomputable section

/-- The real Riemann zeta function on the real axis, as the real part of Mathlib's
complex `riemannZeta`. -/
noncomputable def realZeta (s : ℝ) : ℝ := (riemannZeta (s : ℂ)).re

/-- The Casimir coefficient `C_D = −Γ(D/2) ζ(D) / π^{D/2}` (Theorem 2.8). -/
noncomputable def casimirCoeff (D : ℝ) : ℝ :=
  -Real.Gamma (D / 2) * realZeta D / Real.pi ^ (D / 2)

/-- Free-energy density `F / V_{D−1}` on the thermal circle of circumference `β`. -/
noncomputable def thermalFreeEnergyDensity (D β : ℝ) : ℝ :=
  casimirCoeff D * (1 / β) ^ D

/-- `log Z / V_{D−1}` on the thermal circle at temperature `T`. -/
noncomputable def thermalLogZOverV (D T : ℝ) : ℝ :=
  Real.Gamma (D / 2) * realZeta D / Real.pi ^ (D / 2) * T ^ (D - 1)

/-- Theorem 2.9: Stefan–Boltzmann law `F/V_{D−1} = C_D T^D` with `T = 1/β`. -/
theorem thermal_freeEnergy (D T : ℝ) (hT : 0 < T) :
    thermalFreeEnergyDensity D (1 / T) = casimirCoeff D * T ^ D := by
  unfold thermalFreeEnergyDensity
  field_simp [hT.ne']

/-- Theorem 2.9: `log Z / V_{D−1} = Γ(D/2) ζ(D) / π^{D/2} · T^{D−1}`. -/
theorem thermal_logZ (D T : ℝ) (hT : 0 < T) :
    thermalLogZOverV D T = -(1 / T) * thermalFreeEnergyDensity D (1 / T) := by
  unfold thermalLogZOverV thermalFreeEnergyDensity casimirCoeff
  field_simp [hT.ne']
  have hpow : T ^ (D - 1) * T = T ^ D := by
    have h := (Real.rpow_add hT (D - 1) 1).symm
    rw [Real.rpow_one] at h
    rw [show (D - 1) + 1 = D by ring] at h
    exact h
  linear_combination (Real.Gamma (D / 2) * realZeta D) * hpow

/-- The Poisson-resummed two-circle Epstein sum over nonzero winding pairs. -/
noncomputable def epstein2 (D β L : ℝ) : ℝ :=
  ∑' w : ℤ × ℤ,
    if w = (0, 0) then 0
    else (((w.1 : ℝ) ^ 2 * β ^ 2 + (w.2 : ℝ) ^ 2 * L ^ 2) ^ (-(D / 2)))

/-- Permutation symmetry of the two-circle Epstein sum in `β ↔ L`. -/
theorem epstein2_swap (D β L : ℝ) : epstein2 D L β = epstein2 D β L := by
  unfold epstein2
  let f : ℤ × ℤ → ℝ := fun w =>
    if w = (0, 0) then 0
    else (((w.1 : ℝ) ^ 2 * β ^ 2 + (w.2 : ℝ) ^ 2 * L ^ 2) ^ (-(D / 2)))
  have hfun : (fun c : ℤ × ℤ => f (Equiv.prodComm ℤ ℤ c)) =
      (fun w : ℤ × ℤ => if w = (0, 0) then 0
        else (((w.1 : ℝ) ^ 2 * L ^ 2 + (w.2 : ℝ) ^ 2 * β ^ 2) ^ (-(D / 2)))) := by
    funext c
    rcases c with ⟨m, n⟩
    simp only [f, Equiv.prodComm_apply, Prod.swap_prod_mk]
    by_cases hm : m = 0 <;> by_cases hn : n = 0
    · simp [hm, hn]
    · simp [hm, hn]
    · simp [hm, hn]
    · simp [hm, hn]
      rw [add_comm]
  rw [← hfun]
  exact Equiv.tsum_eq (Equiv.prodComm ℤ ℤ) f

/-- One-loop effective action per volume `V_{D−2}` on `ℝ^{D−2} × S¹_β × S¹_L`,
in the Poisson-resummed representation. -/
noncomputable def twoCircleGamma (D β L : ℝ) : ℝ :=
  (1 / 2) * β * L * Real.pi ^ (-(D / 2)) * Real.Gamma (D / 2) * epstein2 D β L

/-- Free energy per volume `V_{D−2}`, `F = Γ/β`. -/
noncomputable def twoCircleFreeEnergy (D β L : ℝ) : ℝ :=
  twoCircleGamma D β L / β

lemma twoCircleGamma_swap (D β L : ℝ) : twoCircleGamma D L β = twoCircleGamma D β L := by
  unfold twoCircleGamma
  rw [epstein2_swap]
  ring

/-- Theorem 2.9: thermal–spatial symmetry `β F(β,L) = L F(L,β)`. -/
theorem thermal_spatial_symmetry (D β L : ℝ) (hβ : β ≠ 0) (hL : L ≠ 0) :
    β * twoCircleFreeEnergy D β L = L * twoCircleFreeEnergy D L β := by
  unfold twoCircleFreeEnergy
  rw [mul_div_cancel₀ _ hβ, mul_div_cancel₀ _ hL, twoCircleGamma_swap]

end

end KK

