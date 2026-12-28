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
