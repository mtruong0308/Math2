/-
  Step 5 of Theorem 13.1 of `results/tex/rapidity.tex` (`thm:amplitude`),
  equation (12.7):

      sum_{d in D} N(d)^{-3} = sum_{N>=1} N^{-3} * sum_{e | N} chi5(e) = zeta(3) * L(3, chi5).

  The paper separates two inputs:
  * the *geometric* input (12.6)  `#{d in D : N(d) = N} = sum_{e | N} chi5(e)`,
    which identifies the elements of the fundamental domain of norm `N` with the
    integral ideals of `Q(sqrt 5)` of norm `N` (class number one);
  * the *analytic* input (12.7) itself: the arithmetic function `N |-> sum_{e|N} chi5(e)`
    has `L`-series `L(chi5, s) * zeta(s)`; at `s = 3` this is `zeta(3) L(3, chi5)`.

  This file formalises the analytic half.  `chi5` is defined explicitly (Section 1),
  its `L`-series and that of `1` are identified with the real series `sum chi5(n) n^-3`
  and `sum n^-3` (Sections 3-4), and `LSeries_convolution'` together with
  `LSeries_one_eq_riemannZeta` at `s = 3` gives

      L (chi5 * 1) 3 = L chi5 3 * riemannZeta 3,

  which is (12.7) with the left side expanded (Section 5), and its real form
  `hasSum_fibreCount_w`.

  The geometric input (12.6) is *not* proved here (it is the object of the other
  directions); `REPORT.md` states exactly how it composes with `hasSum_fibreCount_w`.
-/
import Mathlib

open scoped LSeries.notation
open LSeries

namespace GoldenStep5

/-! ## 1. The quadratic character of conductor 5 -/

/-- The paper's `chi5`: the quadratic character of conductor `5`, read on `Nat`.
`chi5(n) = 1` for `n = +-1 (5)`, `-1` for `n = +-2 (5)`, `0` for `5 | n`. -/
def chi5 (n : ℕ) : ℤ :=
  if n % 5 = 1 ∨ n % 5 = 4 then 1 else if n % 5 = 2 ∨ n % 5 = 3 then -1 else 0

/-- `chi5` only depends on `n` mod `5`. -/
theorem chi5_eq_chi5_mod (n : ℕ) : chi5 n = chi5 (n % 5) := by
  unfold chi5
  rw [Nat.mod_mod]

/-- `chi5(n) = 0` exactly for the multiples of `5`. -/
theorem chi5_eq_zero_iff (n : ℕ) : chi5 n = 0 ↔ 5 ∣ n := by
  rw [chi5_eq_chi5_mod, Nat.dvd_iff_mod_eq_zero]
  have h : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
  interval_cases n % 5 <;> simp [chi5]

theorem chi5_one : chi5 1 = 1 := by
  unfold chi5
  norm_num

/-- `chi5` is completely multiplicative: this is what makes `L(3, chi5)` a Dirichlet
`L`-value with an Euler product. -/
theorem chi5_mul (m n : ℕ) : chi5 (m * n) = chi5 m * chi5 n := by
  have ha : m % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hb : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
  rw [chi5_eq_chi5_mod (m * n), chi5_eq_chi5_mod m, chi5_eq_chi5_mod n, Nat.mul_mod,
    ← chi5_eq_chi5_mod]
  interval_cases hm : m % 5 <;> interval_cases hn : n % 5 <;> simp [chi5]

/-- `chi5` takes the values `0, +-1`; in particular it is bounded by `1`. -/
theorem chi5_eq_or (n : ℕ) : chi5 n = 0 ∨ chi5 n = 1 ∨ chi5 n = -1 := by
  have h : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
  rw [chi5_eq_chi5_mod]
  interval_cases n % 5 <;> simp [chi5]

theorem abs_chi5_le_one (n : ℕ) : |(chi5 n : ℝ)| ≤ 1 := by
  rcases chi5_eq_or n with h | h | h <;> simp [h]

theorem chi5_sq (n : ℕ) : chi5 n * chi5 n = if 5 ∣ n then 0 else 1 := by
  by_cases h : 5 ∣ n
  · rw [if_pos h, (chi5_eq_zero_iff n).2 h, mul_zero]
  · rw [if_neg h]
    rcases chi5_eq_or n with h0 | h1 | hm1
    · exact absurd ((chi5_eq_zero_iff n).1 h0) h
    · rw [h1, mul_one]
    · rw [hm1]; norm_num

/-- The character is non-principal at `5`: `chi5(5) = 0`. -/
theorem chi5_five : chi5 5 = 0 := (chi5_eq_zero_iff 5).2 dvd_rfl

/-! ## 2. The arithmetic function `N |-> sum_{e | N} chi5(e)` of (12.6)-(12.7) -/

/-- The right side of the paper's (12.6), as a function of the norm `N`. -/
def fibreCount (N : ℕ) : ℤ := ∑ e ∈ N.divisors, chi5 e

/-- The same function, read in `ℝ` (the weight `N^-3` lives there). -/
noncomputable def fibreCountR (N : ℕ) : ℝ := (fibreCount N : ℝ)

theorem fibreCount_one : fibreCount 1 = 1 := by
  simp [fibreCount, chi5]

theorem fibreCountR_eq (N : ℕ) : fibreCountR N = ∑ e ∈ N.divisors, (chi5 e : ℝ) := by
  simp [fibreCountR, fibreCount]

/-! ## 3. The weight `N |-> N^-3` and summability -/

/-- The paper's weight `N^-3`, written as `((N : ℝ)^3)^-1`. -/
noncomputable def w (n : ℕ) : ℝ := ((n : ℝ) ^ 3)⁻¹

/-- The paper's character, as a complex sequence (the input of an `L`-series). -/
def chi5C : ℕ → ℂ := fun n => (chi5 n : ℂ)

theorem norm_chi5C_le_one (n : ℕ) : ‖chi5C n‖ ≤ 1 := by
  have h := abs_chi5_le_one n
  rw [chi5C, Complex.norm_intCast]
  exact h

/-- `sum n^-3` converges (the `p`-series at `p = 3`). -/
theorem summable_w : Summable w :=
  (Real.summable_nat_pow_inv (p := 3)).mpr (by norm_num)

/-- `sum chi5(n) n^-3` converges, by comparison with `sum n^-3`. -/
theorem summable_chi5_w : Summable (fun n : ℕ => (chi5 n : ℝ) * w n) := by
  refine Summable.of_norm_bounded (g := w) summable_w (fun n => ?_)
  have h1 : (0 : ℝ) ≤ w n := by unfold w; positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
  calc |(chi5 n : ℝ)| * w n ≤ 1 * w n := mul_le_mul_of_nonneg_right (abs_chi5_le_one n) h1
    _ = w n := one_mul _

/-- The `L`-value `L(3, chi5) = sum chi5(n) n^-3`. -/
noncomputable def Lchi5 : ℝ := ∑' n : ℕ, (chi5 n : ℝ) * w n

/-- `zeta(3) = sum n^-3`. -/
noncomputable def Lzeta3 : ℝ := ∑' n : ℕ, w n

/-- **`L(chi5, 3)` is summable at `s = 3`** in the `LSeries` sense. -/
theorem LSeriesSummable_chi5C : LSeriesSummable chi5C (3 : ℂ) := by
  refine LSeriesSummable_of_abscissaOfAbsConv_lt_re (s := (3 : ℂ)) ?_
  have hbdd : ∃ C, ∀ n ≠ 0, ‖chi5C n‖ ≤ C := ⟨1, fun n _ => norm_chi5C_le_one n⟩
  have hab : LSeries.abscissaOfAbsConv chi5C ≤ ((1 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_le_const hbdd
  have h3 : ((3 : ℂ).re : EReal) = ((3 : ℝ) : EReal) := by norm_num
  rw [h3]
  exact lt_of_le_of_lt hab (EReal.coe_lt_coe_iff.mpr (by norm_num))

theorem LSeriesSummable_one : LSeriesSummable (1 : ℕ → ℂ) (3 : ℂ) :=
  LSeriesSummable_one_iff.mpr (by norm_num)

/-! ## 4. Term computations: the `L`-series of `chi5`, of `1`, and of `chi5 * 1` -/

/-- The complex power at the natural number `3` is the natural power (the
`L`-series term is written with a complex exponent). -/
theorem cpow_three (x : ℂ) : x ^ (3 : ℂ) = x ^ 3 := by
  rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]

theorem term_chi5C (n : ℕ) : LSeries.term chi5C (3 : ℂ) n = ((chi5 n : ℝ) * w n : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero, w, chi5]
  · rw [LSeries.term_of_ne_zero hn]
    simp only [chi5C, w]
    push_cast
    rw [div_eq_mul_inv, cpow_three]

/-- The single-cast form of `term_chi5C` (the form `Complex.hasSum_ofReal` expects). -/
theorem term_chi5C' (n : ℕ) :
    LSeries.term chi5C (3 : ℂ) n = ((((chi5 n : ℝ) * w n : ℝ)) : ℂ) := by
  rw [term_chi5C, Complex.ofReal_mul]

theorem term_one (n : ℕ) : LSeries.term (1 : ℕ → ℂ) (3 : ℂ) n = ((w n : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero, w]
  · rw [LSeries.term_of_ne_zero hn]
    simp only [Pi.one_apply, w]
    push_cast
    rw [div_eq_mul_inv, one_mul, cpow_three]

/-- The Dirichlet convolution `chi5 * 1` evaluated at `N` is the paper's divisor sum. -/
theorem convolution_chi5C_one (N : ℕ) :
    (chi5C ⍟ (1 : ℕ → ℂ)) N = ((fibreCountR N : ℝ) : ℂ) := by
  simp only [LSeries.convolution_def, chi5C, Pi.one_apply, mul_one]
  rw [Nat.sum_divisorsAntidiagonal (f := fun a _ => ((chi5 a : ℤ) : ℂ)), fibreCountR_eq]
  push_cast
  rfl

theorem term_convolution_chi5C_one (N : ℕ) :
    LSeries.term (chi5C ⍟ (1 : ℕ → ℂ)) (3 : ℂ) N
      = ((fibreCountR N : ℝ) * w N : ℂ) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [LSeries.term_zero, fibreCount, fibreCountR, w]
  · rw [LSeries.term_of_ne_zero hN, convolution_chi5C_one]
    simp only [w]
    push_cast
    rw [div_eq_mul_inv, cpow_three]

/-- The single-cast form of `term_convolution_chi5C_one`. -/
theorem term_convolution_chi5C_one' (N : ℕ) :
    LSeries.term (chi5C ⍟ (1 : ℕ → ℂ)) (3 : ℂ) N
      = ((((fibreCountR N : ℝ) * w N : ℝ)) : ℂ) := by
  rw [term_convolution_chi5C_one, Complex.ofReal_mul]

/-! ## 5. (12.7): `L(chi5 * 1, 3) = zeta(3) L(chi5, 3)` -/

/-- The complex form of the paper's (12.7): the `L`-series of the divisor sum
`N |-> sum_{e | N} chi5(e)` is the product of `L(chi5, .)` and `zeta`. -/
theorem LSeries_chi5_convolution :
    LSeries (chi5C ⍟ (1 : ℕ → ℂ)) (3 : ℂ) = LSeries chi5C (3 : ℂ) * riemannZeta 3 := by
  rw [LSeries_convolution' LSeriesSummable_chi5C LSeriesSummable_one,
    LSeries_one_eq_riemannZeta (by norm_num)]

/-- The real value `L(chi5,3)` is the complex `L`-series at `s = 3`. -/
theorem LSeries_chi5C_eq : LSeries chi5C (3 : ℂ) = ((Lchi5 : ℝ) : ℂ) := by
  have h : HasSum (LSeries.term chi5C (3 : ℂ)) (LSeries chi5C (3 : ℂ)) :=
    LSeriesSummable_chi5C.LSeriesHasSum
  rw [show LSeries.term chi5C (3 : ℂ)
      = fun n : ℕ => ((((chi5 n : ℝ) * w n : ℝ)) : ℂ) from funext fun n => term_chi5C' n] at h
  have hreal : HasSum (fun n : ℕ => (chi5 n : ℝ) * w n) Lchi5 := summable_chi5_w.hasSum
  exact ((Complex.hasSum_ofReal.mpr hreal).unique h).symm

/-- `L(1, 3) = zeta(3)` on the real side. -/
theorem LSeries_one_eq : LSeries (1 : ℕ → ℂ) (3 : ℂ) = ((Lzeta3 : ℝ) : ℂ) := by
  have h : HasSum (LSeries.term (1 : ℕ → ℂ) (3 : ℂ)) (LSeries (1 : ℕ → ℂ) (3 : ℂ)) :=
    LSeriesSummable_one.LSeriesHasSum
  rw [show LSeries.term (1 : ℕ → ℂ) (3 : ℂ) = fun n : ℕ => (((w n : ℝ)) : ℂ)
      from funext fun n => term_one n] at h
  have hreal : HasSum w Lzeta3 := summable_w.hasSum
  exact ((Complex.hasSum_ofReal.mpr hreal).unique h).symm

theorem riemannZeta_three : riemannZeta (3 : ℂ) = ((Lzeta3 : ℝ) : ℂ) := by
  rw [← LSeries_one_eq_riemannZeta (by norm_num : (1 : ℝ) < (3 : ℂ).re)]
  exact LSeries_one_eq

/-- **Equation (12.7) of the paper, as a real statement**: the divisor sum of `chi5`
weighted by `N^-3` sums to `zeta(3) L(3, chi5)`. -/
theorem hasSum_fibreCount_w :
    HasSum (fun N : ℕ => (fibreCountR N : ℝ) * w N) (Lchi5 * Lzeta3) := by
  have h : HasSum (LSeries.term (chi5C ⍟ (1 : ℕ → ℂ)) (3 : ℂ))
      ((Lchi5 : ℂ) * (Lzeta3 : ℂ)) := by
    have h0 : HasSum (LSeries.term (chi5C ⍟ (1 : ℕ → ℂ)) (3 : ℂ))
        (LSeries (chi5C ⍟ (1 : ℕ → ℂ)) (3 : ℂ)) :=
      (LSeriesSummable_chi5C.convolution LSeriesSummable_one).LSeriesHasSum
    rw [LSeries_chi5_convolution, LSeries_chi5C_eq, riemannZeta_three] at h0
    exact h0
  rw [show LSeries.term (chi5C ⍟ (1 : ℕ → ℂ)) (3 : ℂ)
      = fun N : ℕ => ((((fibreCountR N : ℝ) * w N : ℝ)) : ℂ)
      from funext fun N => term_convolution_chi5C_one' N] at h
  rw [← Complex.ofReal_mul] at h
  exact Complex.hasSum_ofReal.mp h

/-- Equation (12.7) in `tsum` form. -/
theorem tsum_fibreCount_w :
    ∑' N : ℕ, (fibreCountR N : ℝ) * w N = Lchi5 * Lzeta3 :=
  hasSum_fibreCount_w.tsum_eq

/-- Equation (12.7) with the paper's own spelling `sum_{e|N} chi5(e)` and `N^-3`. -/
theorem tsum_divisorSum_inv_cube :
    ∑' N : ℕ, (∑ e ∈ N.divisors, (chi5 e : ℝ)) * w N = Lchi5 * Lzeta3 := by
  rw [← tsum_fibreCount_w]
  exact tsum_congr fun N => by rw [fibreCountR_eq]


/-! ## 6. The fundamental domain `D`, and (12.7) with the sum over `D`

`Fund` and `Nform` are copied verbatim from `results/lean/amplitude_phi.lean`, as
are the two lemmas `Fund.q_sq_le` and `Fund.fibre_finite`.
-/

/-- The fundamental domain `D = {q >= 1, p >= 2q}` of the paper. -/
def Fund (v : ℤ × ℤ) : Prop := 1 ≤ v.2 ∧ 2 * v.2 ≤ v.1

/-- The norm form `N(p,q) = p^2 - pq - q^2` of `Z[phi]`. -/
def Nform (v : ℤ × ℤ) : ℤ := v.1 ^ 2 - v.1 * v.2 - v.2 ^ 2

/-- A reduced pair of norm `N` has `q^2 <= N`. -/
theorem Fund.q_sq_le {d : ℤ × ℤ} (hd : Fund d) {N : ℤ} (hN : Nform d = N) : d.2 ^ 2 ≤ N := by
  obtain ⟨hq, hpq⟩ := hd
  have hfac : Nform d - d.2 ^ 2 = (d.1 - 2 * d.2) * (d.1 + d.2) := by
    simp only [Nform]; ring
  rw [hN] at hfac
  have h1 : 0 ≤ d.1 - 2 * d.2 := by omega
  have h2 : 0 ≤ d.1 + d.2 := by omega
  have h3 : 0 ≤ (d.1 - 2 * d.2) * (d.1 + d.2) := mul_nonneg h1 h2
  linarith [hfac, h3]

/-- The fibre of the norm over a value `N` in the fundamental domain is finite. -/
theorem Fund.fibre_finite (N : ℤ) :
    {d : ℤ × ℤ | Fund d ∧ Nform d = N}.Finite := by
  refine Set.Finite.subset
    ((Finset.Icc (-(4 * N)) (4 * N)).finite_toSet.prod (Finset.Icc (1 : ℤ) N).finite_toSet)
    ?_
  rintro ⟨p, q⟩ ⟨hd, hN⟩
  obtain ⟨hq1, hpq⟩ := hd
  have hq2 : q ^ 2 ≤ N := Fund.q_sq_le ⟨hq1, hpq⟩ hN
  have hfac : 4 * N - p ^ 2 = (p - 2 * q) * (3 * p + 2 * q) := by
    rw [← hN]
    simp only [Nform]
    ring
  have h1 : 0 ≤ p - 2 * q := by omega
  have h2 : 0 ≤ 3 * p + 2 * q := by omega
  have h3 : 0 ≤ (p - 2 * q) * (3 * p + 2 * q) := mul_nonneg h1 h2
  have hp4 : p ^ 2 ≤ 4 * N := by linarith
  have hp2 : 2 ≤ p := by omega
  have hqN : q ≤ N := by nlinarith
  have hpN : p ≤ 4 * N := by nlinarith
  simp only [Set.mem_prod, Finset.mem_coe, Finset.mem_Icc]
  constructor
  · constructor <;> omega
  · exact ⟨hq1, hqN⟩

/-- On the fundamental domain the norm is at least `1`. -/
theorem Fund.one_le_Nform {d : ℤ × ℤ} (hd : Fund d) : 1 ≤ Nform d := by
  have h1 : d.2 ^ 2 ≤ Nform d := Fund.q_sq_le hd rfl
  have h2 : 1 ≤ d.2 := hd.1
  nlinarith

/-- The fibre of the norm over `N`, as a set. -/
def fib (N : ℕ) : Set (ℤ × ℤ) := {d : ℤ × ℤ | Fund d ∧ Nform d = (N : ℤ)}

theorem fib_finite (N : ℕ) : (fib N).Finite := Fund.fibre_finite (N : ℤ)

/-- **The fibre sum**: on the fibre over `N` the weight is the constant `N^-3`. -/
theorem tsum_fib (N : ℕ) :
    ∑' d : {d : ℤ × ℤ // Fund d ∧ Nform d = (N : ℤ)}, ((Nform (d : ℤ × ℤ) : ℝ) ^ 3)⁻¹
      = (Nat.card {d : ℤ × ℤ // Fund d ∧ Nform d = (N : ℤ)} : ℝ) * w N := by
  have hfin : (fib N).Finite := fib_finite N
  haveI hFt : Fintype {d : ℤ × ℤ // Fund d ∧ Nform d = (N : ℤ)} := hfin.fintype
  rw [tsum_fintype]
  have hconst : ∀ d : {d : ℤ × ℤ // Fund d ∧ Nform d = (N : ℤ)},
      ((Nform (d : ℤ × ℤ) : ℝ) ^ 3)⁻¹ = ((N : ℝ) ^ 3)⁻¹ := by
    intro d
    rw [d.2.2]
    push_cast
    rfl
  trans ∑ _d : {d : ℤ × ℤ // Fund d ∧ Nform d = (N : ℤ)}, ((N : ℝ) ^ 3)⁻¹
  · exact Finset.sum_congr rfl fun d _ => hconst d
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, w, Nat.card_eq_fintype_card]

/-- The map from the disjoint union of the norm fibres to the fundamental domain is
a bijection (Step 5's "`D` is a fundamental domain for the unit group"). -/
noncomputable def fibEquiv :
    (Σ N : ℕ, {d : ℤ × ℤ // Fund d ∧ Nform d = (N : ℤ)}) ≃ {d : ℤ × ℤ // Fund d} where
  toFun s := ⟨s.2.1, s.2.2.1⟩
  invFun d := ⟨(Nform d.1).toNat, ⟨d, by
    refine ⟨d.2, ?_⟩
    have h1 := Fund.one_le_Nform d.2
    omega⟩⟩
  left_inv := by
    rintro ⟨N, ⟨d, hd, hN⟩⟩
    have hN' : (Nform d).toNat = N := by
      have h1 : Nform d = (N : ℤ) := hN
      have h2 := Fund.one_le_Nform hd
      omega
    subst hN'
    simp
  right_inv := by
    intro d
    rfl

/-- The sum over the fundamental domain, reindexed by the norm fibres. -/
theorem sum_over_D_eq_sum_fib
    (hsumm : Summable (fun d : {d : ℤ × ℤ // Fund d} => ((Nform (d : ℤ × ℤ) : ℝ) ^ 3)⁻¹)) :
    ∑' d : {d : ℤ × ℤ // Fund d}, ((Nform (d : ℤ × ℤ) : ℝ) ^ 3)⁻¹
      = ∑' N : ℕ, (Nat.card {d : ℤ × ℤ // Fund d ∧ Nform d = (N : ℤ)} : ℝ) * w N := by
  have hsumm' : Summable (fun p : (Σ N : ℕ, {d : ℤ × ℤ // Fund d ∧ Nform d = (N : ℤ)}) =>
      ((Nform (p.2.1 : ℤ × ℤ) : ℝ) ^ 3)⁻¹) :=
    fibEquiv.summable_iff.mpr hsumm
  rw [← fibEquiv.tsum_eq (fun d : {d : ℤ × ℤ // Fund d} => ((Nform (d : ℤ × ℤ) : ℝ) ^ 3)⁻¹)]
  simp only [fibEquiv, Equiv.coe_fn_mk]
  rw [Summable.tsum_sigma hsumm']
  exact tsum_congr fun N => tsum_fib N

/-- **Equation (12.7) of the paper, with the sum over the fundamental domain `D`**:
given Step 5's geometric input (12.6) `#{d in D : N(d) = N} = sum_{e | N} chi5(e)`
and the convergence of the weighted sum over `D` (Step 4 / A2),
`sum_{d in D} N(d)^-3 = zeta(3) L(3, chi5)`. -/
theorem sum_over_D_inv_cube
    (hcard : ∀ N : ℕ, (Nat.card {d : ℤ × ℤ // Fund d ∧ Nform d = (N : ℤ)} : ℝ) = fibreCountR N)
    (hsumm : Summable (fun d : {d : ℤ × ℤ // Fund d} => ((Nform (d : ℤ × ℤ) : ℝ) ^ 3)⁻¹)) :
    ∑' d : {d : ℤ × ℤ // Fund d}, ((Nform (d : ℤ × ℤ) : ℝ) ^ 3)⁻¹ = Lchi5 * Lzeta3 := by
  rw [sum_over_D_eq_sum_fib hsumm]
  rw [show (∑' N : ℕ, (Nat.card {d : ℤ × ℤ // Fund d ∧ Nform d = (N : ℤ)} : ℝ) * w N)
      = ∑' N : ℕ, fibreCountR N * w N from tsum_congr fun N => by rw [hcard N]]
  exact tsum_fibreCount_w


/-! ## 7. The arithmetic constant of Theorem 13.1, with (12.7) substituted -/

section Constant

open scoped goldenRatio

theorem sq5 : Real.sqrt 5 ^ 2 = 5 := by
  rw [sq]; exact Real.mul_self_sqrt (by norm_num)

theorem sqrt5_ne_zero : (Real.sqrt 5 : ℝ) ≠ 0 :=
  ne_of_gt (Real.sqrt_pos.2 (by norm_num))

theorem phi_ne_zero : (φ : ℝ) ≠ 0 := Real.goldenRatio_ne_zero

/-- The arithmetic reduction of Theorem 13.1, copied verbatim from
`results/lean/amplitude_phi.lean` (`amplitude_constant`):
`(2φ/√5)^{-3}·(2/(2 log φ)) = 5√5/(8φ³ log φ)`. -/
theorem amplitude_constant :
    (2 * φ / Real.sqrt 5)⁻¹ ^ 3 * (2 / (2 * Real.log φ))
      = 5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) := by
  have hp : (φ : ℝ) ≠ 0 := phi_ne_zero
  have hs : (Real.sqrt 5 : ℝ) ≠ 0 := sqrt5_ne_zero
  have hl : Real.log φ ≠ 0 := ne_of_gt (Real.log_pos Real.one_lt_goldenRatio)
  rw [inv_div]
  field_simp
  nlinarith [sq5]

/-- **Theorem 13.1's constant with (12.7) substituted**: the coefficient of `T` in
`Φ(T)` is `(2/(2 log φ))·(2φ/√5)^{-3}·ζ(3)L(3,χ₅) = 5√5/(8φ³ log φ)·ζ(3)L(3,χ₅)`,
which is the printed `(5√5/(8φ³ log φ))ζ(3)L(3,χ₅)` of the theorem. -/
theorem amplitude_constant_chi5 :
    (2 / (2 * Real.log φ)) * ((2 * φ / Real.sqrt 5)⁻¹ ^ 3 * (Lchi5 * Lzeta3))
      = 5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) * (Lchi5 * Lzeta3) := by
  rw [← mul_assoc, mul_comm (2 / (2 * Real.log φ)), amplitude_constant]

end Constant

end GoldenStep5

#print axioms GoldenStep5.chi5_eq_zero_iff
#print axioms GoldenStep5.chi5_mul
#print axioms GoldenStep5.chi5_sq
#print axioms GoldenStep5.summable_chi5_w
#print axioms GoldenStep5.LSeriesSummable_chi5C
#print axioms GoldenStep5.term_chi5C
#print axioms GoldenStep5.convolution_chi5C_one
#print axioms GoldenStep5.LSeries_chi5_convolution
#print axioms GoldenStep5.LSeries_chi5C_eq
#print axioms GoldenStep5.riemannZeta_three
#print axioms GoldenStep5.hasSum_fibreCount_w
#print axioms GoldenStep5.tsum_divisorSum_inv_cube
#print axioms GoldenStep5.Fund.q_sq_le
#print axioms GoldenStep5.Fund.fibre_finite
#print axioms GoldenStep5.Fund.one_le_Nform
#print axioms GoldenStep5.tsum_fib
#print axioms GoldenStep5.sum_over_D_eq_sum_fib
#print axioms GoldenStep5.sum_over_D_inv_cube
#print axioms GoldenStep5.amplitude_constant
#print axioms GoldenStep5.amplitude_constant_chi5
