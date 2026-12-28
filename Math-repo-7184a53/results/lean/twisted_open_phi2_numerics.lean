import Mathlib

open scoped BigOperators Topology goldenRatio
open Filter MeasureTheory

namespace TwistedOpen

/-- The quadratic character `χ₅` of conductor `5` on `ℕ`. -/
def chi5 (n : ℕ) : ℤ :=
  if n % 5 = 1 ∨ n % 5 = 4 then 1
  else if n % 5 = 2 ∨ n % 5 = 3 then -1
  else 0

/-- The untwisted amplitude at `φ` (Theorem 7.2). -/
noncomputable def aEtaPhi : ℝ :=
  (riemannZeta 3).re * (LSeries (fun n : ℕ => (chi5 n : ℂ)) 3).re / Real.log φ

namespace T8

noncomputable section

/-! ## Basic properties of `χ₅` -/

lemma chi5_zero : chi5 0 = 0 := by norm_num [chi5]

lemma chi5_one : chi5 1 = 1 := by norm_num [chi5]

lemma abs_chi5_le_one (n : ℕ) : |(chi5 n : ℝ)| ≤ 1 := by
  unfold chi5
  split_ifs <;> norm_num

lemma chi5_cases (n : ℕ) : chi5 n = -1 ∨ chi5 n = 0 ∨ chi5 n = 1 := by
  unfold chi5
  split_ifs <;> simp

lemma chi5_five_mul_add (m j : ℕ) : chi5 (5 * m + j) = chi5 j := by
  unfold chi5
  have h : (5 * m + j) % 5 = j % 5 := by omega
  rw [h]

lemma chi5_five_mul_add_one (m : ℕ) : chi5 (5 * m + 1) = 1 := by
  rw [chi5_five_mul_add]; norm_num [chi5]

lemma chi5_five_mul_add_two (m : ℕ) : chi5 (5 * m + 2) = -1 := by
  rw [chi5_five_mul_add]; norm_num [chi5]

lemma chi5_five_mul_add_three (m : ℕ) : chi5 (5 * m + 3) = -1 := by
  rw [chi5_five_mul_add]; norm_num [chi5]

lemma chi5_five_mul_add_four (m : ℕ) : chi5 (5 * m + 4) = 1 := by
  rw [chi5_five_mul_add]; norm_num [chi5]

lemma chi5_five_mul_add_five (m : ℕ) : chi5 (5 * m + 5) = 0 := by
  have h := chi5_five_mul_add m 5
  simpa [chi5] using h

/-! ## The real series for `ζ(3)` and `L(3, χ₅)` -/

lemma cpow_neg_three_re (n : ℕ) :
    (((n : ℂ) ^ (-(3 : ℂ))).re) = ((n : ℝ)⁻¹) ^ 3 := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hnat : (↑n : ℂ) = ((n : ℝ) : ℂ) := by push_cast; ring
    have h3 : (3 : ℂ) = ((3 : ℕ) : ℂ) := by norm_num
    rw [Complex.cpow_neg, h3, Complex.cpow_natCast, hnat, ← Complex.ofReal_pow,
      ← Complex.ofReal_inv, Complex.ofReal_re, inv_pow]

lemma cpow_three_inv_re (n : ℕ) :
    (((n : ℂ) ^ (3 : ℂ))⁻¹).re = ((n : ℝ)⁻¹) ^ 3 := by
  rw [← Complex.cpow_neg]
  exact cpow_neg_three_re n

lemma riemannZeta_three_re :
    (riemannZeta 3).re = ∑' n : ℕ, ((n : ℝ)⁻¹) ^ 3 := by
  rw [← LSeries_one_eq_riemannZeta (s := 3) (by norm_num)]
  have hsumm : LSeriesSummable (1 : ℕ → ℂ) 3 :=
    LSeriesSummable_one_iff.mpr (by norm_num)
  rw [LSeries, Complex.re_tsum hsumm]
  apply tsum_congr
  intro n
  rw [LSeries.term_of_ne_zero' (s := 3) (by norm_num) 1 n]
  simp only [Pi.one_apply, one_div]
  exact cpow_three_inv_re n

lemma LSeries_chi5_three_re :
    (LSeries (fun n : ℕ => (chi5 n : ℂ)) 3).re =
      ∑' n : ℕ, (chi5 n : ℝ) * ((n : ℝ)⁻¹) ^ 3 := by
  have hf0 : (fun n : ℕ => (chi5 n : ℂ)) 0 = 0 := by simp [chi5_zero]
  have hsumm : LSeriesSummable (fun n : ℕ => (chi5 n : ℂ)) 3 := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) ?_ (s := 3) (by norm_num)
    intro n hn
    rw [Complex.norm_intCast]
    exact abs_chi5_le_one n
  rw [LSeries, Complex.re_tsum hsumm]
  apply tsum_congr
  intro n
  rw [LSeries.term_def₀ hf0 3 n]
  have hcast : (chi5 n : ℂ) = ((chi5 n : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.re_ofReal_mul, cpow_neg_three_re]

/-! ## A rigorous decimal enclosure for `log φ` -/

lemma sqrt5_bounds :
    (2236067977499789 / 10^15 : ℝ) < Real.sqrt 5 ∧
      Real.sqrt 5 < (2236067977499790 / 10^15 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

lemma ratio_lt_ratio {x y : ℝ} (hxy : x < y) (hy1 : y < 1) :
    (1 + x) / (1 - x) < (1 + y) / (1 - y) := by
  have hx1 : x < 1 := by linarith
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma phi_eq_ratio_sqrt5 :
    Real.goldenRatio = (1 + (Real.sqrt 5 - 2)) / (1 - (Real.sqrt 5 - 2)) := by
  have h5 : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have h3 : 3 - Real.sqrt 5 ≠ 0 := by
    have : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  change (1 + Real.sqrt 5) / 2 = (1 + (Real.sqrt 5 - 2)) / (1 - (Real.sqrt 5 - 2))
  have hnum : 1 + (Real.sqrt 5 - 2) = Real.sqrt 5 - 1 := by ring
  have hden : 1 - (Real.sqrt 5 - 2) = 3 - Real.sqrt 5 := by ring
  rw [hnum, hden, div_eq_div_iff (by norm_num : (2 : ℝ) ≠ 0) h3]
  nlinarith [h5]

lemma log_phi_bounds :
    (481211825059 / 10^12 : ℝ) < Real.log Real.goldenRatio ∧
      Real.log Real.goldenRatio < (481211825061 / 10^12 : ℝ) := by
  let xl : ℝ := 236067977499789 / 10^15
  let xh : ℝ := 236067977499790 / 10^15
  have hxl0 : 0 ≤ xl := by norm_num [xl]
  have hxl1 : xl < 1 := by norm_num [xl]
  have hxh0 : 0 ≤ xh := by norm_num [xh]
  have hxh1 : xh < 1 := by norm_num [xh]
  have hs := sqrt5_bounds
  have hxlx : xl < Real.sqrt 5 - 2 := by
    dsimp [xl]; linarith [hs.1]
  have hxxh : Real.sqrt 5 - 2 < xh := by
    dsimp [xh]; linarith [hs.2]
  have hx1 : Real.sqrt 5 - 2 < 1 := by
    have : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hratio_low : (1 + xl) / (1 - xl) < Real.goldenRatio := by
    rw [phi_eq_ratio_sqrt5]
    exact ratio_lt_ratio hxlx hx1
  have hratio_hi : Real.goldenRatio < (1 + xh) / (1 - xh) := by
    rw [phi_eq_ratio_sqrt5]
    exact ratio_lt_ratio hxxh hxh1
  have hlog_lo : (1/2 : ℝ) * Real.log ((1 + xl) / (1 - xl)) <
      (1/2 : ℝ) * Real.log Real.goldenRatio := by
    apply mul_lt_mul_of_pos_left
    · exact Real.log_lt_log (by positivity) hratio_low
    · norm_num
  have hlog_hi : (1/2 : ℝ) * Real.log Real.goldenRatio <
      (1/2 : ℝ) * Real.log ((1 + xh) / (1 - xh)) := by
    apply mul_lt_mul_of_pos_left
    · exact Real.log_lt_log (by positivity) hratio_hi
    · norm_num
  have hser_low := Real.sum_range_le_log_div hxl0 hxl1 10
  have hser_hi := Real.log_div_le_sum_range_add hxh0 hxh1 10
  have hsum_low_num : (481211825059 / 10^12 : ℝ) <
      2 * (∑ i ∈ Finset.range 10, xl ^ (2 * i + 1) / (2 * i + 1)) := by
    norm_num [xl, Finset.sum_range_succ]
  have hsum_hi_num : 2 * ((∑ i ∈ Finset.range 10, xh ^ (2 * i + 1) / (2 * i + 1)) +
      xh ^ (2 * 10 + 1) / (1 - xh ^ 2)) < (481211825061 / 10^12 : ℝ) := by
    norm_num [xh, Finset.sum_range_succ]
  constructor
  · calc (481211825059 / 10^12 : ℝ)
        < 2 * (∑ i ∈ Finset.range 10, xl ^ (2 * i + 1) / (2 * i + 1)) := hsum_low_num
      _ ≤ 2 * (1 / 2 * Real.log ((1 + xl) / (1 - xl))) := by linarith [hser_low]
      _ = Real.log ((1 + xl) / (1 - xl)) := by ring
      _ < Real.log Real.goldenRatio := by linarith [hlog_lo]
  · calc Real.log Real.goldenRatio
        < Real.log ((1 + xh) / (1 - xh)) := by linarith [hlog_hi]
      _ ≤ 2 * ((∑ i ∈ Finset.range 10, xh ^ (2 * i + 1) / (2 * i + 1)) +
          xh ^ (2 * 10 + 1) / (1 - xh ^ 2)) := by linarith [hser_hi]
      _ < (481211825061 / 10^12 : ℝ) := hsum_hi_num

/-! ## Fixed-point finite sums -/

def Knum : ℕ := 1000000000000000000

def zetaFloor (n : ℕ) : ℕ := Knum / (n + 1)^3
def zetaFloorSum (N : ℕ) : ℕ := ∑ n ∈ Finset.range N, zetaFloor n

def chiFloor (n : ℕ) : ℤ := chi5 (n + 1) * (Knum / (n + 1)^3 : ℤ)
def chiFloorSum (N : ℕ) : ℤ := ∑ n ∈ Finset.range N, chiFloor n

def Szeta (N : ℕ) : ℝ := ∑ n ∈ Finset.range N, ((((n + 1 : ℕ) : ℝ)⁻¹)^3)
def Schi (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, ((chi5 (n + 1) : ℝ) * ((((n + 1 : ℕ) : ℝ)⁻¹)^3))

lemma floor_div_cube_bounds {K m : ℕ} (hK : 0 < K) (hm : 0 < m) :
    (((K / m^3 : ℕ) : ℝ) / K) ≤ ((m : ℝ)⁻¹)^3 ∧
      ((m : ℝ)⁻¹)^3 ≤ (((K / m^3 + 1 : ℕ) : ℝ) / K) := by
  set q : ℕ := K / m^3
  set r : ℕ := K % m^3
  have hm3 : 0 < m^3 := pow_pos hm 3
  have hdiv : m^3 * q + r = K := by
    simpa [q, r, Nat.mul_comm] using Nat.div_add_mod K (m^3)
  have hr : r < m^3 := Nat.mod_lt K hm3
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hm0 : (0 : ℝ) < (m : ℝ)^3 := by positivity
  have hcast : (K : ℝ) = (m : ℝ)^3 * (q : ℝ) + (r : ℝ) := by
    exact_mod_cast hdiv.symm
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hrlt : (r : ℝ) < (m : ℝ)^3 := by exact_mod_cast hr
  have hqeq : ((m : ℝ)⁻¹)^3 * (K : ℝ) = (K : ℝ) / (m : ℝ)^3 := by
    field_simp [ne_of_gt hm0]
  constructor
  · rw [div_le_iff₀ hK0, hqeq, le_div_iff₀ hm0]
    nlinarith
  · rw [le_div_iff₀ hK0, hqeq, div_le_iff₀ hm0]
    have hq1 : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := by norm_num
    rw [hq1]
    nlinarith

lemma chi_term_abs_bound {K m : ℕ} (hK : 0 < K) (hm : 0 < m) :
    |((chi5 m : ℝ) * ((m : ℝ)⁻¹)^3) -
      (((chi5 m * (K / m^3 : ℕ) : ℤ) : ℝ) / K)| ≤ 1 / K := by
  have hb := floor_div_cube_bounds hK hm
  set q : ℕ := K / m^3
  have hd0 : 0 ≤ ((m : ℝ)⁻¹)^3 - (q : ℝ) / K := by linarith [hb.1]
  have hd1 : ((m : ℝ)⁻¹)^3 - (q : ℝ) / K ≤ 1 / K := by
    have : (q : ℝ) / K + 1 / K = ((q + 1 : ℕ) : ℝ) / K := by
      push_cast; ring
    linarith [hb.2]
  have hdabs : |((m : ℝ)⁻¹)^3 - (q : ℝ) / K| ≤ 1 / K := by
    rw [abs_of_nonneg hd0]; exact hd1
  have h1 : ((chi5 m : ℝ) * ((m : ℝ)⁻¹)^3) -
      (((chi5 m * q : ℤ) : ℝ) / K) =
      (chi5 m : ℝ) * (((m : ℝ)⁻¹)^3 - (q : ℝ) / K) := by
    push_cast; ring
  rw [h1, abs_mul]
  have ha : |(chi5 m : ℝ)| ≤ 1 := abs_chi5_le_one m
  calc |(chi5 m : ℝ)| * |((m : ℝ)⁻¹)^3 - (q : ℝ) / K|
      ≤ 1 * (1 / (K : ℝ)) := mul_le_mul ha hdabs (abs_nonneg _) zero_le_one
    _ = 1 / (K : ℝ) := by ring

lemma zeta_partial_bounds (N : ℕ) :
    ((zetaFloorSum N : ℕ) : ℝ) / Knum ≤ Szeta N ∧
      Szeta N ≤ (((zetaFloorSum N + N : ℕ) : ℝ) / Knum) := by
  have hK : 0 < Knum := by norm_num [Knum]
  constructor
  · unfold Szeta zetaFloorSum
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum ?_
    intro n hn
    have hb := (floor_div_cube_bounds (K := Knum) (m := n + 1) hK (Nat.succ_pos n)).1
    simpa [zetaFloor] using hb
  · unfold Szeta
    have hterm : ∀ n ∈ Finset.range N,
        ((((n + 1 : ℕ) : ℝ)⁻¹)^3) ≤ (((zetaFloor n : ℝ) + 1) / Knum) := by
      intro n hn
      have hb := (floor_div_cube_bounds (K := Knum) (m := n + 1) hK (Nat.succ_pos n)).2
      have hq : (((zetaFloor n + 1 : ℕ) : ℝ) / Knum) =
          (((zetaFloor n : ℝ) + 1) / Knum) := by
        push_cast [zetaFloor]; ring
      rw [← hq]
      simpa [zetaFloor] using hb
    calc ∑ n ∈ Finset.range N, ((((n + 1 : ℕ) : ℝ)⁻¹)^3)
        ≤ ∑ n ∈ Finset.range N, (((zetaFloor n : ℝ) + 1) / Knum) :=
          Finset.sum_le_sum hterm
      _ = (((zetaFloorSum N + N : ℕ) : ℝ) / Knum) := by
          unfold zetaFloorSum
          rw [Nat.cast_add, Nat.cast_sum]
          simp [Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_div]
          ring

lemma chi_partial_abs_bound (N : ℕ) :
    |Schi N - ((chiFloorSum N : ℤ) : ℝ) / Knum| ≤ (N : ℝ) / Knum := by
  have hK : 0 < Knum := by norm_num [Knum]
  unfold Schi chiFloorSum
  have hsum : ((∑ n ∈ Finset.range N, chiFloor n : ℤ) : ℝ) / Knum =
      ∑ n ∈ Finset.range N, (((chiFloor n : ℤ) : ℝ) / Knum) := by
    rw [Int.cast_sum, Finset.sum_div]
  rw [hsum]
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc ∑ n ∈ Finset.range N, |((chi5 (n + 1) : ℝ) * ((((n + 1 : ℕ) : ℝ)⁻¹)^3)) -
        (((chiFloor n : ℤ) : ℝ) / Knum)|
      ≤ ∑ n ∈ Finset.range N, (1 / (Knum : ℝ)) := by
        refine Finset.sum_le_sum ?_
        intro n hn
        unfold chiFloor
        have hb := chi_term_abs_bound (K := Knum) (m := n + 1) hK (Nat.succ_pos n)
        simpa [zetaFloor] using hb
    _ = (N : ℝ) / Knum := by
        simp [Finset.sum_const, nsmul_eq_mul]
        field_simp

set_option maxRecDepth 300000 in
theorem zetaFloorSum_10000 : zetaFloorSum 10000 = 1202056898160089273 := by
  decide

set_option maxRecDepth 300000 in
theorem chiFloorSum_10000 : chiFloorSum 10000 = 854824766648542934 := by
  decide

/-! ## Tail estimates for `ζ(3)` -/

lemma summable_inv_cube : Summable (fun n : ℕ => (((n : ℝ)^3)⁻¹)) := by
  exact (Real.summable_nat_pow_inv (p := 3)).mpr (by norm_num : 1 < 3)

lemma summable_inv_cube' : Summable (fun n : ℕ => ((n : ℝ)⁻¹)^3) := by
  refine summable_inv_cube.congr ?_
  intro n
  rw [inv_pow]

lemma antitoneOn_inv_cube {N : ℕ} (hN : 1 ≤ N) :
    AntitoneOn (fun x : ℝ => (x^3)⁻¹) (Set.Ici (N : ℝ)) := by
  intro x hx y hy hxy
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hx0 : 0 < x := lt_of_lt_of_le hNpos hx
  have hpow : x^3 ≤ y^3 := pow_le_pow_left₀ hx0.le hxy 3
  exact inv_anti₀ (by positivity : 0 < x^3) hpow

lemma integral_inv_cube_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ x : ℝ in Set.Ioi c, (x^3)⁻¹ = 1 / (2 * c^2) := by
  have hcongr : ∫ x : ℝ in Set.Ioi c, (x^3)⁻¹ = ∫ x : ℝ in Set.Ioi c, x ^ (-3 : ℝ) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hxpos : 0 < x := hc.trans hx
    change (x^3)⁻¹ = x ^ (-3 : ℝ)
    simp [Real.rpow_neg hxpos.le (3 : ℝ)]
  rw [hcongr, integral_Ioi_rpow_of_lt (a := -3) (by norm_num) hc]
  rw [show (-3 : ℝ) + 1 = -(2 : ℝ) by norm_num, Real.rpow_neg hc.le (2 : ℝ)]
  have hc2 : c^2 ≠ 0 := pow_ne_zero 2 hc.ne'
  field_simp [hc2]
  norm_num

lemma integrableOn_inv_cube_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => (x^3)⁻¹) (Set.Ioi c) := by
  have h : IntegrableOn (fun x : ℝ => x ^ (-3 : ℝ)) (Set.Ioi c) :=
    integrableOn_Ioi_rpow_of_lt (a := -3) (by norm_num) hc
  refine h.congr_fun ?_ measurableSet_Ioi
  intro x hx
  have hxpos : 0 < x := hc.trans hx
  change x ^ (-3 : ℝ) = (x^3)⁻¹
  simp [Real.rpow_neg hxpos.le (3 : ℝ)]

lemma zeta_tail_upper (N : ℕ) (hN : 1 ≤ N) :
    (∑' k : ℕ, ((((k + N + 1 : ℕ) : ℝ)⁻¹)^3)) ≤ 1 / (2 * (N : ℝ)^2) := by
  let f : ℝ → ℝ := fun x => (x^3)⁻¹
  have hanti : AntitoneOn f (Set.Ici (N : ℝ)) := by
    simpa [f] using antitoneOn_inv_cube hN
  have hint : IntegrableOn f (Set.Ioi (N : ℝ)) := by
    simpa [f] using integrableOn_inv_cube_Ioi
      (c := (N : ℝ)) (by exact_mod_cast (show 0 < N by omega))
  have hnonneg : ∀ t ∈ Set.Ioi (N : ℝ), 0 ≤ f t := by
    intro t ht
    have ht0 : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg N) ht
    simp [f, inv_nonneg, pow_nonneg ht0.le]
  have h := AntitoneOn.tsum_comp_add_le_integral (f := f) N hanti hint hnonneg
  have hintval := integral_inv_cube_Ioi (c := (N : ℝ))
    (by exact_mod_cast (show 0 < N by omega))
  calc (∑' k : ℕ, ((((k + N + 1 : ℕ) : ℝ)⁻¹)^3))
      = ∑' k : ℕ, f (k + N + 1 : ℕ) := by
        apply tsum_congr; intro k; simp [f, inv_pow]
    _ ≤ ∫ x : ℝ in Set.Ioi (N : ℝ), f x := h
    _ = 1 / (2 * (N : ℝ)^2) := by simpa [f] using hintval

lemma zeta_tail_lower (N : ℕ) :
    (1 / (2 * ((N : ℝ) + 1)^2)) ≤
      (∑' k : ℕ, ((((k + N + 1 : ℕ) : ℝ)⁻¹)^3)) := by
  let f : ℝ → ℝ := fun x => (x^3)⁻¹
  have hanti : AntitoneOn f (Set.Ici ((N + 1 : ℕ) : ℝ)) := by
    simpa [Nat.cast_add, Nat.cast_one, f] using antitoneOn_inv_cube (N := N + 1) (by omega)
  have hsumm : Summable (fun n : ℕ => f n) := by
    simpa [f] using summable_inv_cube
  have hnonneg : ∀ t ∈ Set.Ioi (((N + 1 : ℕ) : ℝ)), 0 ≤ f t := by
    intro t ht
    have ht0 : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg (N+1)) ht
    simp [f, inv_nonneg, pow_nonneg ht0.le]
  have h := AntitoneOn.integral_le_tsum_comp_add (f := f) (N := N + 1) hanti hsumm hnonneg
  have hint := integral_inv_cube_Ioi (c := ((N + 1 : ℕ) : ℝ)) (by positivity)
  calc (1 / (2 * ((N : ℝ) + 1)^2))
      = ∫ x : ℝ in Set.Ioi (((N + 1 : ℕ) : ℝ)), f x := by
        rw [show (((N + 1 : ℕ) : ℝ)) = (N : ℝ) + 1 by push_cast; ring]
        simpa [f] using hint.symm
    _ ≤ ∑' n : ℕ, f (n + (N + 1) : ℕ) := h
    _ = (∑' k : ℕ, ((((k + N + 1 : ℕ) : ℝ)⁻¹)^3)) := by
        apply tsum_congr; intro k
        have : (k + (N + 1) : ℕ) = k + N + 1 := by omega
        rw [this]; simp [f, inv_pow]

lemma tsum_zeta_split (N : ℕ) :
    (∑' n : ℕ, ((n : ℝ)⁻¹)^3) =
      (∑ n ∈ Finset.range N, ((((n + 1 : ℕ) : ℝ)⁻¹)^3)) +
        ∑' k : ℕ, ((((k + N + 1 : ℕ) : ℝ)⁻¹)^3) := by
  let g : ℕ → ℝ := fun n => ((n : ℝ)⁻¹)^3
  have hsumm : Summable g := by simpa [g] using summable_inv_cube'
  have h := hsumm.sum_add_tsum_nat_add (N + 1)
  rw [← h]
  congr 1
  rw [Finset.sum_range_succ']
  simp [g]


/-! ## Block estimates for the `L(3, χ₅)` series -/

noncomputable def lterm (n : ℕ) : ℝ :=
  (chi5 n : ℝ) * ((n : ℝ)⁻¹)^3

noncomputable def Lblock (k : ℕ) : ℝ :=
  (((5 * k + 1 : ℕ) : ℝ)⁻¹)^3 - (((5 * k + 2 : ℕ) : ℝ)⁻¹)^3 -
    (((5 * k + 3 : ℕ) : ℝ)⁻¹)^3 + (((5 * k + 4 : ℕ) : ℝ)⁻¹)^3

lemma Lblock_nonneg (k : ℕ) : 0 ≤ Lblock k := by
  unfold Lblock
  push_cast
  field_simp
  ring_nf
  positivity

lemma inv_cube_diff_le {a : ℝ} (ha : 0 < a) :
    (a ^ 3)⁻¹ - ((a + 1) ^ 3)⁻¹ ≤ 3 / a ^ 4 := by
  have ha1 : 0 < a + 1 := by linarith
  field_simp
  ring_nf
  nlinarith [sq_nonneg a]

lemma Lblock_le {k : ℕ} (hk : 1 ≤ k) :
    Lblock k ≤ 3 / (625 * (k : ℝ)^4) := by
  let a : ℝ := (5 * k + 1 : ℕ)
  have ha : 0 < a := by dsimp [a]; positivity
  have h1 : ((5 * k + 1 : ℕ) : ℝ) = a := rfl
  have h2 : ((5 * k + 2 : ℕ) : ℝ) = a + 1 := by dsimp [a]; push_cast; ring
  have h3 : ((5 * k + 3 : ℕ) : ℝ) = a + 2 := by dsimp [a]; push_cast; ring
  have h4 : ((5 * k + 4 : ℕ) : ℝ) = a + 3 := by dsimp [a]; push_cast; ring
  have hrew : Lblock k = (a^3)⁻¹ - ((a+1)^3)⁻¹ - ((a+2)^3)⁻¹ + ((a+3)^3)⁻¹ := by
    unfold Lblock
    rw [h1, h2, h3, h4]
    simp_rw [inv_pow]
  have hle1 : Lblock k ≤ (a^3)⁻¹ - ((a+1)^3)⁻¹ := by
    rw [hrew]
    have hdiff : 0 ≤ ((a+2)^3)⁻¹ - ((a+3)^3)⁻¹ := by
      apply sub_nonneg.mpr
      apply inv_anti₀ (by positivity : 0 < (a+2)^3)
      exact pow_le_pow_left₀ (by positivity) (by linarith) 3
    linarith
  have hle2 : (a^3)⁻¹ - ((a+1)^3)⁻¹ ≤ 3 / a^4 := inv_cube_diff_le ha
  have hle3 : 3 / a^4 ≤ 3 / (625 * (k:ℝ)^4) := by
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
    have ha5 : a = 5 * (k : ℝ) + 1 := by dsimp [a]; push_cast; ring
    have h5k : (0 : ℝ) < 5 * k := by positivity
    have hbase : 5 * (k : ℝ) ≤ a := by rw [ha5]; linarith
    have hpow : (5 * (k : ℝ))^4 ≤ a^4 := pow_le_pow_left₀ h5k.le hbase 4
    have hpos5k : 0 < (5 * (k:ℝ))^4 := by positivity
    have hinv : 1 / a^4 ≤ 1 / (5 * (k:ℝ))^4 := one_div_le_one_div_of_le hpos5k hpow
    calc 3 / a^4 = 3 * (1 / a^4) := by ring
      _ ≤ 3 * (1 / (5 * (k:ℝ))^4) := by nlinarith
      _ = 3 / (625 * (k:ℝ)^4) := by
        field_simp [show (k:ℝ) ≠ 0 by positivity]
        ring
  exact le_trans hle1 (le_trans hle2 hle3)

lemma block_sum_eq (k : ℕ) :
    (∑ r ∈ Finset.range 5, lterm (5*k + 1 + r)) = Lblock k := by
  unfold lterm Lblock
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [show 5*k+1+0 = 5*k+1 by omega, show 5*k+1+1 = 5*k+2 by omega,
      show 5*k+1+2 = 5*k+3 by omega, show 5*k+1+3 = 5*k+4 by omega,
      show 5*k+1+4 = 5*k+5 by omega]
  rw [chi5_five_mul_add_one, chi5_five_mul_add_two, chi5_five_mul_add_three,
      chi5_five_mul_add_four, chi5_five_mul_add_five]
  norm_num
  ring

lemma tail_block_sum (J : ℕ) :
    (∑ j ∈ Finset.range (5 * J), lterm (j + 10001)) =
      ∑ k ∈ Finset.range J, Lblock (2000 + k) := by
  induction J with
  | zero => simp
  | succ J ih =>
      rw [show 5 * (J + 1) = 5 * J + 5 by ring, Finset.sum_range_add, ih]
      conv_rhs => rw [Finset.sum_range_succ]
      congr 1
      calc (∑ x ∈ Finset.range 5, lterm (5 * J + x + 10001))
          = ∑ x ∈ Finset.range 5, lterm (5 * (2000 + J) + 1 + x) := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            congr 1
            omega
        _ = Lblock (2000 + J) := block_sum_eq (2000 + J)

lemma inv_four_le_telescope (m : ℕ) (hm : 1 ≤ m) :
    (1 : ℝ) / (((m + 1 : ℕ) : ℝ)^4) ≤
      (1 / 3 : ℝ) * ((((m : ℕ) : ℝ)⁻¹)^3 - ((((m + 1 : ℕ) : ℝ)⁻¹)^3)) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hm1pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  push_cast
  field_simp
  ring_nf
  nlinarith [sq_nonneg (m : ℝ)]

lemma sum_inv_four_le (K J : ℕ) (hK : 2 ≤ K) :
    (∑ k ∈ Finset.range J, (1 : ℝ) / (((K + k : ℕ) : ℝ)^4)) ≤
      1 / (3 * (((K - 1 : ℕ) : ℝ)^3)) := by
  let f : ℕ → ℝ := fun i => (((K - 1 + i : ℕ) : ℝ)⁻¹)^3
  have hterm : ∀ k ∈ Finset.range J,
      (1 : ℝ) / (((K + k : ℕ) : ℝ)^4) ≤ (1/3) * (f k - f (k+1)) := by
    intro k hk
    have hm : 1 ≤ K - 1 + k := by omega
    have h := inv_four_le_telescope (m := K - 1 + k) hm
    have harg : K - 1 + k + 1 = K + k := by omega
    have harg2 : K - 1 + (k + 1) = K + k := by omega
    rw [harg] at h
    dsimp [f]
    rw [harg2]
    exact h
  calc (∑ k ∈ Finset.range J, (1 : ℝ) / (((K + k : ℕ) : ℝ)^4))
      ≤ ∑ k ∈ Finset.range J, (1/3) * (f k - f (k+1)) := Finset.sum_le_sum hterm
    _ = (1/3) * ∑ k ∈ Finset.range J, (f k - f (k+1)) := by rw [Finset.mul_sum]
    _ = (1/3) * (f 0 - f J) := by rw [Finset.sum_range_sub']
    _ ≤ 1 / (3 * (((K - 1 : ℕ) : ℝ)^3)) := by
      have hK1 : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < K - 1 by omega)
      have hfJ : 0 ≤ f J := by dsimp [f]; positivity
      have hf0 : f 0 = (((K - 1 : ℕ) : ℝ)⁻¹)^3 := by dsimp [f]
      rw [hf0]
      have h1 : (1/3 : ℝ) * (f J) ≥ 0 := by positivity
      have : (1/3 : ℝ) * ((((K - 1 : ℕ) : ℝ)⁻¹)^3 - f J) ≤
          (1/3 : ℝ) * ((((K - 1 : ℕ) : ℝ)⁻¹)^3) := by nlinarith
      calc (1/3 : ℝ) * ((((K - 1 : ℕ) : ℝ)⁻¹)^3 - f J)
          ≤ (1/3 : ℝ) * ((((K - 1 : ℕ) : ℝ)⁻¹)^3) := this
        _ = 1 / (3 * (((K - 1 : ℕ) : ℝ)^3)) := by
          field_simp [ne_of_gt hK1]

/-! ## Summability and tail bound for the `L(3, χ₅)` series -/

lemma summable_abs_lterm : Summable (fun n : ℕ => |lterm n|) := by
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) ?_ summable_inv_cube'
  intro n
  unfold lterm
  have ht : 0 ≤ ((n : ℝ)⁻¹)^3 := by positivity
  rw [abs_mul, abs_of_nonneg ht]
  calc |(chi5 n : ℝ)| * ((n : ℝ)⁻¹)^3
      ≤ 1 * ((n : ℝ)⁻¹)^3 := mul_le_mul_of_nonneg_right (abs_chi5_le_one n) ht
    _ = ((n : ℝ)⁻¹)^3 := one_mul _

lemma summable_lterm : Summable lterm := by
  refine Summable.of_norm_bounded (g := fun n => |lterm n|) summable_abs_lterm ?_
  intro n
  rw [Real.norm_eq_abs]

lemma Lseries_split (N : ℕ) :
    (∑' n : ℕ, lterm n) =
      Schi N + ∑' j : ℕ, lterm (j + N + 1) := by
  have hsumm : Summable lterm := summable_lterm
  have h := hsumm.sum_add_tsum_nat_add (N + 1)
  rw [← h]
  congr 1
  rw [Finset.sum_range_succ']
  simp [Schi, lterm, chi5_zero]

lemma tail_lterm_bounds :
    0 ≤ (∑' j : ℕ, lterm (j + 10001)) ∧
      (∑' j : ℕ, lterm (j + 10001)) ≤ 1 / (625 * (1999 : ℝ)^3) := by
  have hsummShift : Summable (fun j : ℕ => lterm (j + 10001)) :=
    (summable_nat_add_iff 10001).mpr summable_lterm
  have hlim0 := hsummShift.hasSum.tendsto_sum_nat
  have h5mul : Tendsto (fun J : ℕ => 5 * J) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b, fun J hJ => by omega⟩
  have hcomp := hlim0.comp h5mul
  have hlim : Tendsto (fun J : ℕ => ∑ k ∈ Finset.range J, Lblock (2000 + k))
      atTop (𝓝 (∑' j : ℕ, lterm (j + 10001))) := by
    convert hcomp using 1
    ext J
    exact (tail_block_sum J).symm
  constructor
  · refine ge_of_tendsto hlim ?_
    exact Eventually.of_forall fun J =>
      Finset.sum_nonneg fun k hk => Lblock_nonneg (2000 + k)
  · refine le_of_tendsto hlim ?_
    refine Eventually.of_forall ?_
    intro J
    calc (∑ k ∈ Finset.range J, Lblock (2000 + k))
        ≤ ∑ k ∈ Finset.range J, (3 / (625 * (((2000 + k : ℕ) : ℝ)^4))) := by
          refine Finset.sum_le_sum ?_
          intro k hk
          exact Lblock_le (k := 2000 + k) (by omega)
      _ = (3 / 625) * ∑ k ∈ Finset.range J,
            (1 : ℝ) / (((2000 + k : ℕ) : ℝ)^4) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro k hk
          field_simp
      _ ≤ (3 / 625) * (1 / (3 * ((1999 : ℝ)^3))) := by
          have hsum := sum_inv_four_le 2000 J (by norm_num)
          exact mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = 1 / (625 * (1999 : ℝ)^3) := by
          field_simp


/-! ## Assembling the decimal enclosure -/

lemma zeta_bounds_10000 :
    ((1202056898160089273 : ℝ) / Knum) + 1 / (2 * ((10000 : ℝ) + 1)^2) ≤
        (riemannZeta 3).re ∧
      (riemannZeta 3).re ≤
        (((1202056898160089273 + 10000 : ℕ) : ℝ) / Knum) +
          1 / (2 * (10000 : ℝ)^2) := by
  have hQ := zetaFloorSum_10000
  have hpart := zeta_partial_bounds 10000
  rw [hQ] at hpart
  have htail_lo := zeta_tail_lower 10000
  have htail_hi := zeta_tail_upper 10000 (by norm_num)
  have hsplit := tsum_zeta_split 10000
  rw [← riemannZeta_three_re] at hsplit
  rw [hsplit]
  constructor
  · have hlo : ((1202056898160089273 : ℝ) / Knum) ≤ Szeta 10000 := by
      simpa using hpart.1
    have htl : 1 / (2 * ((10000 : ℝ) + 1)^2) ≤
        ∑' k : ℕ, ((((k + 10000 + 1 : ℕ) : ℝ)⁻¹)^3) := htail_lo
    exact add_le_add hlo htl
  · have hhi : Szeta 10000 ≤
        (((1202056898160089273 + 10000 : ℕ) : ℝ) / Knum) := by
      simpa using hpart.2
    have hth : (∑' k : ℕ, ((((k + 10000 + 1 : ℕ) : ℝ)⁻¹)^3)) ≤
        1 / (2 * (10000 : ℝ)^2) := htail_hi
    exact add_le_add hhi hth

lemma Lseries_bounds_10000 :
    (((854824766648542934 - 10000 : ℤ) : ℝ) / Knum) ≤
        ∑' n : ℕ, lterm n ∧
      (∑' n : ℕ, lterm n) ≤
        (((854824766648542934 + 10000 : ℤ) : ℝ) / Knum) +
          1 / (625 * (1999 : ℝ)^3) := by
  have habs := chi_partial_abs_bound 10000
  rw [chiFloorSum_10000] at habs
  have hlow := (abs_le.mp habs).1
  have hupp := (abs_le.mp habs).2
  have hS_low : ((854824766648542934 : ℤ) : ℝ) / Knum - (10000 : ℝ) / Knum ≤
      Schi 10000 := by linarith
  have hS_upp : Schi 10000 ≤
      ((854824766648542934 : ℤ) : ℝ) / Knum + (10000 : ℝ) / Knum := by linarith
  have htail := tail_lterm_bounds
  have hsplit := Lseries_split 10000
  constructor
  · calc (((854824766648542934 - 10000 : ℤ) : ℝ) / Knum)
        = ((854824766648542934 : ℤ) : ℝ) / Knum - (10000 : ℝ) / Knum := by
          push_cast
          ring
      _ ≤ Schi 10000 := hS_low
      _ ≤ Schi 10000 + (∑' j : ℕ, lterm (j + 10000 + 1)) :=
          le_add_of_nonneg_right htail.1
      _ = ∑' n : ℕ, lterm n := hsplit.symm
  · calc (∑' n : ℕ, lterm n)
        = Schi 10000 + (∑' j : ℕ, lterm (j + 10000 + 1)) := hsplit
      _ ≤ (((854824766648542934 : ℤ) : ℝ) / Knum + (10000 : ℝ) / Knum) +
            1 / (625 * (1999 : ℝ)^3) :=
          add_le_add hS_upp htail.2
      _ = (((854824766648542934 + 10000 : ℤ) : ℝ) / Knum) +
            1 / (625 * (1999 : ℝ)^3) := by
          push_cast
          ring

end

end T8

end TwistedOpen

namespace TwistedOpen

/-- Rigorous decimal enclosure for `aEtaPhi = ζ(3)L(3,χ₅)/log φ`. -/
theorem aEtaPhi_bounds :
    (21353340840 / 10^10 : ℝ) < aEtaPhi ∧
      aEtaPhi < (21353340842 / 10^10 : ℝ) := by
  have hzeta := T8.zeta_bounds_10000
  have hLraw := T8.Lseries_bounds_10000
  have hLre : (((854824766648542934 - 10000 : ℤ) : ℝ) / T8.Knum) ≤
      (LSeries (fun n : ℕ => (chi5 n : ℂ)) 3).re ∧
      (LSeries (fun n : ℕ => (chi5 n : ℂ)) 3).re ≤
      (((854824766648542934 + 10000 : ℤ) : ℝ) / T8.Knum) +
        1 / (625 * (1999 : ℝ)^3) := by
    rw [T8.LSeries_chi5_three_re]
    simpa [T8.lterm] using hLraw
  have hlog := T8.log_phi_bounds
  let zlo : ℝ := (1202056898160089273 / 1000000000000000000 : ℝ) +
    1 / (2 * ((10000 : ℝ) + 1)^2)
  let zhi : ℝ := ((1202056898160089273 + 10000 : ℕ) : ℝ) / 1000000000000000000 +
    1 / (2 * (10000 : ℝ)^2)
  let llo : ℝ := ((854824766648542934 - 10000 : ℤ) : ℝ) / 1000000000000000000
  let lhi : ℝ := ((854824766648542934 + 10000 : ℤ) : ℝ) / 1000000000000000000 +
    1 / (625 * (1999 : ℝ)^3)
  let loglo : ℝ := 481211825059 / 10^12
  let loghi : ℝ := 481211825061 / 10^12
  have hzlo : zlo ≤ (riemannZeta 3).re := by
    simpa [zlo, T8.Knum] using hzeta.1
  have hzhi : (riemannZeta 3).re ≤ zhi := by
    simpa [zhi, T8.Knum] using hzeta.2
  have hl_lo : llo ≤ (LSeries (fun n : ℕ => (chi5 n : ℂ)) 3).re := by
    simpa [llo, T8.Knum] using hLre.1
  have hl_hi : (LSeries (fun n : ℕ => (chi5 n : ℂ)) 3).re ≤ lhi := by
    simpa [lhi, T8.Knum] using hLre.2
  have hloglo : loglo < Real.log φ := by simpa [loglo] using hlog.1
  have hloghi : Real.log φ < loghi := by simpa [loghi] using hlog.2
  have hzlo_pos : 0 < zlo := by norm_num [zlo]
  have hl_lo_pos : 0 < llo := by norm_num [llo]
  have hloglo_pos : 0 < loglo := by norm_num [loglo]
  have hzpos : 0 < (riemannZeta 3).re := lt_of_lt_of_le hzlo_pos hzlo
  have hlpos : 0 < (LSeries (fun n : ℕ => (chi5 n : ℂ)) 3).re :=
    lt_of_lt_of_le hl_lo_pos hl_lo
  have hlogpos : 0 < Real.log φ := lt_of_lt_of_le hloglo_pos (le_of_lt hloglo)
  have hprod_lo : zlo * llo ≤ (riemannZeta 3).re *
      (LSeries (fun n : ℕ => (chi5 n : ℂ)) 3).re :=
    mul_le_mul hzlo hl_lo (le_of_lt hl_lo_pos) (le_of_lt hzpos)
  have hzhi_pos : 0 < zhi := by norm_num [zhi]
  have hprod_hi : (riemannZeta 3).re *
      (LSeries (fun n : ℕ => (chi5 n : ℂ)) 3).re ≤ zhi * lhi :=
    mul_le_mul hzhi hl_hi (le_of_lt hlpos) (le_of_lt hzhi_pos)
  have hlhi_pos : 0 < lhi := by norm_num [lhi]
  have hratio_lo : zlo * llo / loghi ≤
      (riemannZeta 3).re * (LSeries (fun n : ℕ => (chi5 n : ℂ)) 3).re /
        Real.log φ := by
    have hden : Real.log φ ≤ loghi := le_of_lt hloghi
    have hnum_nonneg : 0 ≤ zlo * llo := mul_nonneg (le_of_lt hzlo_pos) (le_of_lt hl_lo_pos)
    have h1 : zlo * llo / loghi ≤ zlo * llo / Real.log φ :=
      div_le_div_of_nonneg_left hnum_nonneg hlogpos hden
    have h2 : zlo * llo / Real.log φ ≤
        (riemannZeta 3).re * (LSeries (fun n : ℕ => (chi5 n : ℂ)) 3).re /
          Real.log φ :=
      div_le_div_of_nonneg_right hprod_lo (le_of_lt hlogpos)
    exact le_trans h1 h2
  have hratio_hi : (riemannZeta 3).re *
        (LSeries (fun n : ℕ => (chi5 n : ℂ)) 3).re / Real.log φ ≤
      zhi * lhi / loglo := by
    have hden : loglo ≤ Real.log φ := le_of_lt hloglo
    have hnum_nonneg : 0 ≤ (riemannZeta 3).re *
        (LSeries (fun n : ℕ => (chi5 n : ℂ)) 3).re :=
      mul_nonneg (le_of_lt hzpos) (le_of_lt hlpos)
    have h1 : (riemannZeta 3).re *
          (LSeries (fun n : ℕ => (chi5 n : ℂ)) 3).re / Real.log φ ≤
        (riemannZeta 3).re *
          (LSeries (fun n : ℕ => (chi5 n : ℂ)) 3).re / loglo :=
      div_le_div_of_nonneg_left hnum_nonneg hloglo_pos hden
    have h2 : (riemannZeta 3).re *
          (LSeries (fun n : ℕ => (chi5 n : ℂ)) 3).re / loglo ≤
        zhi * lhi / loglo :=
      div_le_div_of_nonneg_right hprod_hi (le_of_lt hloglo_pos)
    exact le_trans h1 h2
  have hlo_num : (21353340840 / 10^10 : ℝ) < zlo * llo / loghi := by
    norm_num [zlo, llo, loghi]
  have hhi_num : zhi * lhi / loglo < (21353340842 / 10^10 : ℝ) := by
    norm_num [zhi, lhi, loglo]
  constructor
  · have := hlo_num
    have h := hratio_lo
    unfold aEtaPhi
    linarith
  · have := hhi_num
    have h := hratio_hi
    unfold aEtaPhi
    linarith

/-- Equivalent absolute-value form of the decimal enclosure. -/
theorem aEtaPhi_abs_bound :
    |aEtaPhi - (21353340841 / 10^10 : ℝ)| < (1 / 10^10 : ℝ) := by
  have h := aEtaPhi_bounds
  rw [abs_lt]
  constructor <;> norm_num at h ⊢ <;> linarith

end TwistedOpen
