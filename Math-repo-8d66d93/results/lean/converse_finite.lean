/-
  Proposition 3.1 of `results/tex/rapidity.tex` (`prop:converse`): the finite arithmetic.

  The printed statement is

      P⁺_D - P⁻_D ≥ 2 - ζ_{O_D}(3)/ζ(6) ≥ 2 - ζ(3)ζ(2)/ζ(6) = 0.0564036… > 0,

  hence `P⁺_D ≠ P⁻_D`, for `D > 1` squarefree with every unit of `ℤ[√D]` of norm `+1`.

  What is formalised here is the whole arithmetic content of the proof, namely

  * `ζ(2) = π²/6`, `ζ(4) = π⁴/90`, `ζ(6) = π⁶/945` (from `hasSum_zeta_two`,
    `hasSum_zeta_four`, `hasSum_zeta_nat`),
  * a rigorous bracket on `ζ(3)` from the first ten terms and a telescoping tail
    (`Z_three_bounds`), and the resulting explicit bound
    `2 - ζ(3)ζ(2)/ζ(6) > 0.056` (`two_sub_zeta_ratio_gt`),
  * the `σ`-count in its summed form `∑_n σ(n)/n³ = ζ(2)ζ(3)`
    (`tsum_sigma_div_cube`), i.e. the "Bounding the order zeta" line of the proof,
  * the Hermite-normal-form parameter count `#{(a,b,d) : a d = n, 0 ≤ b < d} = σ(n)`
    (`hnf_card_eq_sigma`),
  * the two `2`-adic local factors `1 + q + 2q² = 37/32` and `1 - q + 2q² = 29/32`
    at `q = 2⁻³` (`local_factor_inert`, `local_factor_split`),
  * the logical skeleton of the argument (`separation_of_parts`, `separation_ne`), whose two
    remaining hypotheses are exactly the two steps that are *not* formalised here: the orbit of
    `(1,0)` giving `P⁺_D ≥ 1`, and the primitive-pair/principal-ideal decomposition
    `P⁺_D + P⁻_D ≤ ζ_{O_D}(3)/ζ(6)`, together with `ζ_{O_D}(3) ≤ ζ(3)ζ(2)` (which needs
    "the ideals of `O_D` of norm `n` are index-`n` sublattices, and there are `σ(n)` of them").

  See `REPORT.md` for what is missing and the greps that establish the absence.
-/
import Mathlib

open Finset Filter Topology Real
open scoped ArithmeticFunction.sigma

namespace ConverseD

/-! ## 1. Euler's zeta series and the values at `2, 4, 6` -/

/-- Euler's series value `ζ(k) = ∑'_{n≥1} n^{-k}` (the `n = 0` term vanishes for `k ≥ 1`). -/
noncomputable def Z (k : ℕ) : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ k

theorem Z_two : Z 2 = π ^ 2 / 6 := by
  have h : Z 2 = ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := rfl
  rw [h]
  exact hasSum_zeta_two.tsum_eq

theorem Z_four : Z 4 = π ^ 4 / 90 := by
  have h : Z 4 = ∑' n : ℕ, 1 / (n : ℝ) ^ 4 := rfl
  rw [h]
  exact hasSum_zeta_four.tsum_eq

/-- `ζ(6) = π⁶/945`, from Mathlib's `hasSum_zeta_nat` at `k = 3` and `bernoulli 6 = 1/42`. -/
theorem Z_six : Z 6 = π ^ 6 / 945 := by
  have h := hasSum_zeta_nat (k := 3) (by norm_num)
  have hb : bernoulli 6 = 1 / 42 := by decide +kernel
  have h' : Z 6 = (-1 : ℝ) ^ (3 + 1) * 2 ^ (2 * 3 - 1) * π ^ (2 * 3) *
      ((bernoulli (2 * 3) : ℚ) : ℝ) / ((Nat.factorial (2 * 3) : ℕ) : ℝ) := h.tsum_eq
  rw [hb] at h'
  norm_num at h'
  calc Z 6 = 32 * π ^ 6 * (1 / 42) / 720 := h'
    _ = π ^ 6 / 945 := by field_simp; ring

/-! ## 2. A rigorous bracket on `ζ(3)` -/

/-- `n^{-3}` is dominated by the telescoping difference `2/(2n-1)^2 - 2/(2n+1)^2`. -/
theorem inv_cube_le_tel (m : ℝ) (hm : 1 ≤ m) :
    1 / m ^ 3 ≤ 2 / (2 * m - 1) ^ 2 - 2 / (2 * m + 1) ^ 2 := by
  have hm0 : (0:ℝ) < m := by linarith
  have h1 : (0:ℝ) < 2 * m - 1 := by linarith
  have h2 : (0:ℝ) < 2 * m + 1 := by linarith
  have hkey : 2 / (2 * m - 1) ^ 2 - 2 / (2 * m + 1) ^ 2
      = 16 * m / ((2 * m - 1) ^ 2 * (2 * m + 1) ^ 2) := by
    field_simp
    ring
  rw [hkey, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (4 * m ^ 2 - 1), sq_nonneg m]

/-- Telescoping identity for the majorant (step `2` in the index). -/
theorem tel_sq (a : ℝ) (ha : 0 < a) (M : ℕ) :
    (∑ i ∈ Finset.range M, (2 / (2 * (i : ℝ) + a) ^ 2 - 2 / (2 * ((i : ℝ) + 1) + a) ^ 2))
      = 2 / a ^ 2 - 2 / (2 * (M : ℝ) + a) ^ 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : (0:ℝ) < 2 * (M : ℝ) + a := by linarith
    have h2 : (0:ℝ) < 2 * ((M : ℝ) + 1) + a := by linarith
    field_simp
    ring

/-- Tail bound for `ζ(3)`: `∑_{n ≥ t} n^{-3} ≤ 2/(2t-1)^2`. -/
theorem Z_tail_le (t : ℕ) (ht : 1 ≤ t) :
    (∑' i : ℕ, 1 / ((i : ℝ) + (t : ℝ)) ^ 3) ≤ 2 / (2 * (t : ℝ) - 1) ^ 2 := by
  have ht1 : (1:ℝ) ≤ (t:ℝ) := by exact_mod_cast ht
  have ha : (0:ℝ) < 2 * (t:ℝ) - 1 := by linarith
  refine Real.tsum_le_of_sum_range_le (fun i => by positivity) (c := 2 / (2 * (t:ℝ) - 1) ^ 2) ?_
  intro M
  have step : ∀ i : ℕ, 1 / ((i : ℝ) + (t : ℝ)) ^ 3 ≤
      2 / (2 * (i : ℝ) + (2 * (t:ℝ) - 1)) ^ 2
        - 2 / (2 * ((i : ℝ) + 1) + (2 * (t:ℝ) - 1)) ^ 2 := by
    intro i
    have hgt : (1:ℝ) ≤ (i:ℝ) + (t:ℝ) := by
      have : (0:ℝ) ≤ (i:ℝ) := by positivity
      linarith
    have h := inv_cube_le_tel ((i:ℝ) + (t:ℝ)) hgt
    have e1 : 2 * ((i:ℝ) + (t:ℝ)) - 1 = 2 * (i : ℝ) + (2 * (t:ℝ) - 1) := by ring
    have e2 : 2 * ((i:ℝ) + (t:ℝ)) + 1 = 2 * ((i : ℝ) + 1) + (2 * (t:ℝ) - 1) := by ring
    rw [e1, e2] at h
    exact h
  calc (∑ i ∈ Finset.range M, 1 / ((i : ℝ) + (t : ℝ)) ^ 3)
      ≤ ∑ i ∈ Finset.range M, (2 / (2 * (i : ℝ) + (2 * (t:ℝ) - 1)) ^ 2
          - 2 / (2 * ((i : ℝ) + 1) + (2 * (t:ℝ) - 1)) ^ 2) :=
        Finset.sum_le_sum (fun i _ => step i)
    _ = 2 / (2 * (t:ℝ) - 1) ^ 2 - 2 / (2 * (M : ℝ) + (2 * (t:ℝ) - 1)) ^ 2 :=
        tel_sq (2 * (t:ℝ) - 1) ha M
    _ ≤ 2 / (2 * (t:ℝ) - 1) ^ 2 := by
        have : (0:ℝ) ≤ 2 / (2 * (M : ℝ) + (2 * (t:ℝ) - 1)) ^ 2 := by positivity
        linarith

/-- The split of `Z 3` at the tenth term. -/
theorem Z_three_split :
    Z 3 = (∑ i ∈ Finset.range 10, 1 / (i : ℝ) ^ 3)
      + ∑' i : ℕ, 1 / ((i : ℝ) + ((10:ℕ):ℝ)) ^ 3 := by
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 3) :=
    (Real.summable_one_div_nat_pow).mpr (by norm_num)
  have hsplit := hsum.sum_add_tsum_nat_add 10
  have hcast : ∀ i : ℕ, ((i + 10 : ℕ) : ℝ) = (i : ℝ) + ((10:ℕ):ℝ) := by
    intro i; push_cast; ring
  have hcongr : (∑' i : ℕ, 1 / (((i + 10 : ℕ) : ℝ)) ^ 3)
      = ∑' i : ℕ, 1 / ((i : ℝ) + ((10:ℕ):ℝ)) ^ 3 :=
    tsum_congr (fun i => by rw [hcast i])
  unfold Z
  rw [← hsplit, hcongr]

theorem Z_three_partial_bounds :
    (1.196 : ℝ) ≤ (∑ i ∈ Finset.range 10, 1 / (i : ℝ) ^ 3)
      ∧ (∑ i ∈ Finset.range 10, 1 / (i : ℝ) ^ 3) ≤ (1.1966 : ℝ) := by
  constructor
  · norm_num [Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ]

/-- Rigorous two-sided bracket on `ζ(3)`: the first ten terms plus the telescoping tail. -/
theorem Z_three_bounds : (1.196 : ℝ) < Z 3 ∧ Z 3 ≤ (1.2021 : ℝ) := by
  have htail := Z_tail_le 10 (by norm_num)
  have h2 : (2:ℝ) / (2 * ((10:ℕ):ℝ) - 1) ^ 2 = 2/361 := by norm_num
  rw [h2] at htail
  obtain ⟨hlo, hhi⟩ := Z_three_partial_bounds
  have htnn : (0:ℝ) ≤ ∑' i : ℕ, 1 / ((i : ℝ) + ((10:ℕ):ℝ)) ^ 3 := by positivity
  constructor
  · rw [Z_three_split]; linarith
  · rw [Z_three_split]; linarith

/-! ## 3. The numeric inequality `2 - ζ(3)ζ(2)/ζ(6) > 0.056` -/

/-- `ζ(2)/ζ(6) = 945/(6π^4)`. -/
theorem Z_two_div_Z_six : Z 2 / Z 6 = 945 / (6 * π ^ 4) := by
  rw [Z_two, Z_six]
  have hp : (π : ℝ) ≠ 0 := pi_ne_zero
  field_simp

/-- `π^4 > 97.409`. -/
theorem pi_pow_four_gt : (97.409 : ℝ) < π ^ 4 := by
  have h1 : (3.141592 : ℝ) < π := pi_gt_d6
  have h2 : (3.141592 : ℝ) ^ 4 < π ^ 4 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : (4:ℕ) ≠ 0)
  have h3 : (97.409 : ℝ) < (3.141592 : ℝ) ^ 4 := by norm_num
  linarith

theorem zeta_ratio_le :
    Z 3 * Z 2 / Z 6 ≤ (1.2021 : ℝ) * (945 / (6 * 97.409)) := by
  have h3 : Z 3 ≤ (1.2021 : ℝ) := Z_three_bounds.2
  have hrat : Z 3 * Z 2 / Z 6 = Z 3 * (945 / (6 * π ^ 4)) := by
    rw [mul_div_assoc, Z_two_div_Z_six]
  rw [hrat]
  have hbound : 945 / (6 * π ^ 4) ≤ 945 / (6 * 97.409) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    nlinarith [pi_pow_four_gt]
  have hpos : (0:ℝ) ≤ 945 / (6 * π ^ 4) := by positivity
  exact mul_le_mul h3 hbound hpos (by norm_num)

/-- **The numeric inequality of Proposition 3.1**, explicit form:
`2 - ζ(3)ζ(2)/ζ(6) > 0.056`. -/
theorem two_sub_zeta_ratio_gt : (0.056 : ℝ) < 2 - Z 3 * Z 2 / Z 6 := by
  have hnum : (1.2021 : ℝ) * (945 / (6 * 97.409)) < (1.944 : ℝ) := by norm_num
  linarith [zeta_ratio_le, hnum]

/-- `ζ(3)ζ(2) < 2ζ(6)`. -/
theorem zeta_ratio_lt_two : Z 3 * Z 2 / Z 6 < 2 := by
  linarith [two_sub_zeta_ratio_gt]

/-- The paper's form: `2 - ζ(3)ζ(2)/ζ(6) > 0`. -/
theorem two_sub_zeta_ratio_pos : 0 < 2 - Z 3 * Z 2 / Z 6 := by
  linarith [two_sub_zeta_ratio_gt]

/-! ## 4. The `σ`-count: `∑_n σ(n)/n³ = ζ(2)ζ(3)` -/

theorem summable_inv_sq_pnat : Summable (fun d : ℕ+ => 1 / ((d : ℕ) : ℝ) ^ 2) := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
  exact h.subtype (fun n : ℕ => 0 < n)

theorem summable_inv_cube_pnat : Summable (fun e : ℕ+ => 1 / ((e : ℕ) : ℝ) ^ 3) := by
  have h := (Real.summable_one_div_nat_pow (p := 3)).mpr (by norm_num)
  exact h.subtype (fun n : ℕ => 0 < n)

/-- The summand attached to the pair `(d,e)` with `d * e = n`. -/
noncomputable def Fpair : ℕ+ × ℕ+ → ℝ :=
  fun p => (1 / ((p.1 : ℕ) : ℝ) ^ 2) * (1 / ((p.2 : ℕ) : ℝ) ^ 3)

theorem summable_Fpair : Summable Fpair :=
  (summable_inv_sq_pnat.mul_of_nonneg summable_inv_cube_pnat
    (fun _ => by positivity) (fun _ => by positivity))

/-- The same summand, seen on the disjoint union of the divisor antidiagonals. -/
noncomputable def Fsig : (Σ n : ℕ+, ↥((n : ℕ).divisorsAntidiagonal)) → ℝ :=
  fun p => (1 / ((p.2.1.1 : ℕ) : ℝ) ^ 2) * (1 / ((p.2.1.2 : ℕ) : ℝ) ^ 3)

theorem Fpair_comp : Fpair ∘ (⇑sigmaAntidiagonalEquivProd) = Fsig := rfl

theorem summable_Fsig : Summable Fsig := by
  rw [← Fpair_comp]
  exact (sigmaAntidiagonalEquivProd.summable_iff (f := Fpair)).mpr summable_Fpair

/-- The per-`n` identity: the antidiagonal sum is `σ(n)/n^3`. -/
theorem Fsig_term (n : ℕ+) :
    (∑' c : ↥((n : ℕ).divisorsAntidiagonal), Fsig ⟨n, c⟩)
      = ((ArithmeticFunction.sigma 1 (n : ℕ) : ℕ) : ℝ) / (((n : ℕ) : ℝ)) ^ 3 := by
  rw [tsum_fintype]
  simp only [Fsig]
  rw [Finset.sum_coe_sort ((n : ℕ).divisorsAntidiagonal)
    (fun x : ℕ × ℕ => (1 / ((x.1 : ℕ) : ℝ) ^ 2) * (1 / ((x.2 : ℕ) : ℝ) ^ 3))]
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (1 / ((a : ℝ)) ^ 2) * (1 / ((b : ℝ)) ^ 3))]
  rw [ArithmeticFunction.sigma_apply]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro d hd
  have hdvd : d ∣ (n : ℕ) := Nat.dvd_of_mem_divisors hd
  have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pos_of_mem_divisors hd)
  have hdm : ((n : ℕ) : ℝ) = (d : ℝ) * (((n : ℕ) / d : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  rw [hdm]
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
  field_simp

/-- **The order-zeta step**: `∑_n σ(n)/n³ = ζ(2)ζ(3)`. -/
theorem tsum_sigma_div_cube :
    (∑' n : ℕ+, ((ArithmeticFunction.sigma 1 (n : ℕ) : ℕ) : ℝ) / (((n : ℕ) : ℝ)) ^ 3)
      = (∑' d : ℕ+, 1 / ((d : ℕ) : ℝ) ^ 2) * (∑' e : ℕ+, 1 / ((e : ℕ) : ℝ) ^ 3) := by
  have h1 : (∑' p, Fsig p)
      = ∑' n : ℕ+, ((ArithmeticFunction.sigma 1 (n : ℕ) : ℕ) : ℝ) / (((n : ℕ) : ℝ)) ^ 3 := by
    rw [summable_Fsig.tsum_sigma]
    exact tsum_congr Fsig_term
  have h2 : (∑' p, Fsig p)
      = (∑' d : ℕ+, 1 / ((d : ℕ) : ℝ) ^ 2) * (∑' e : ℕ+, 1 / ((e : ℕ) : ℝ) ^ 3) := by
    rw [← Fpair_comp]
    rw [show (∑' p, (Fpair ∘ ⇑sigmaAntidiagonalEquivProd) p) = ∑' b, Fpair b from
      sigmaAntidiagonalEquivProd.tsum_eq Fpair]
    rw [summable_Fpair.tsum_prod]
    simp only [Fpair, tsum_mul_left, tsum_mul_right]
  rw [← h1, h2]

/-- The `ℕ+`-sums are the `ℕ`-sums: `∑_{n≥1} n^{-k} = ζ(k)`. -/
theorem tsum_pnat_eq (k : ℕ) (hk : 1 ≤ k) :
    (∑' d : ℕ+, 1 / ((d : ℕ) : ℝ) ^ k) = Z k := by
  have hk0 : k ≠ 0 := by omega
  have hsupp : Function.support (fun n : ℕ => 1 / (n : ℝ) ^ k) ⊆ {n : ℕ | 0 < n} := by
    intro n hn
    by_contra h
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h
    subst hn0
    simp [zero_pow hk0] at hn
  have h := tsum_subtype_eq_of_support_subset (f := fun n : ℕ => 1 / (n : ℝ) ^ k)
    (s := {n : ℕ | 0 < n}) hsupp
  unfold Z
  exact h

/-- **The `σ`-count in summed form**: `∑_n σ(n)/n³ = ζ(2)ζ(3)`, written over `ℕ`. -/
theorem sigma_series_eq_zeta :
    (∑' n : ℕ, ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) / (n : ℝ) ^ 3) = Z 2 * Z 3 := by
  have hbridge : (∑' n : ℕ+, ((ArithmeticFunction.sigma 1 (n : ℕ) : ℕ) : ℝ) / (((n : ℕ) : ℝ)) ^ 3)
      = ∑' n : ℕ, ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) / (n : ℝ) ^ 3 := by
    have hsupp : Function.support
        (fun n : ℕ => ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) / (n : ℝ) ^ 3) ⊆ {n : ℕ | 0 < n} := by
      intro n hn
      by_contra h
      have hn0 : n = 0 := Nat.eq_zero_of_not_pos h
      subst hn0
      simp at hn
    exact tsum_subtype_eq_of_support_subset (f := fun n : ℕ =>
      ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) / (n : ℝ) ^ 3) (s := {n : ℕ | 0 < n}) hsupp
  rw [← hbridge, tsum_sigma_div_cube, tsum_pnat_eq 2 (by norm_num),
    tsum_pnat_eq 3 (by norm_num)]

/-- The `σ`-series is summable: it is the diagonal of the summable double series `Fpair`. -/
theorem summable_sigma_series_pnat :
    Summable (fun n : ℕ+ => ((ArithmeticFunction.sigma 1 (n : ℕ) : ℕ) : ℝ) /
      (((n : ℕ) : ℝ)) ^ 3) := by
  have hnn : ∀ p : (Σ n : ℕ+, ↥((n : ℕ).divisorsAntidiagonal)), 0 ≤ Fsig p := by
    intro p
    simp only [Fsig]
    positivity
  have h := (summable_sigma_of_nonneg hnn).mp summable_Fsig
  exact h.2.congr (fun n => Fsig_term n)

theorem summable_sigma_series :
    Summable (fun n : ℕ => ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) / (n : ℝ) ^ 3) := by
  have key : Summable (fun k : ℕ => ((ArithmeticFunction.sigma 1 (k + 1) : ℕ) : ℝ) /
      (((⟨k + 1, Nat.succ_pos k⟩ : ℕ+) : ℕ) : ℝ) ^ 3) := by
    have h := (Equiv.pnatEquivNat.symm.summable_iff
      (f := fun n : ℕ+ => ((ArithmeticFunction.sigma 1 (n : ℕ) : ℕ) : ℝ) /
        (((n : ℕ) : ℝ)) ^ 3)).mpr summable_sigma_series_pnat
    exact h
  have h2 : Summable (fun k : ℕ => ((ArithmeticFunction.sigma 1 (k + 1) : ℕ) : ℝ) /
      ((k : ℝ) + 1) ^ 3) := key.congr (fun k => by norm_num)
  have h3 : Summable (fun k : ℕ => ((ArithmeticFunction.sigma 1 (k + 1) : ℕ) : ℝ) /
      (((k + 1 : ℕ) : ℝ)) ^ 3) := h2.congr (fun k => by push_cast; ring_nf)
  exact (summable_nat_add_iff 1).mp h3

theorem summable_of_le_sigma (c : ℕ → ℕ) (h : ∀ n, c n ≤ ArithmeticFunction.sigma 1 n) :
    Summable (fun n : ℕ => (c n : ℝ) / (n : ℝ) ^ 3) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) summable_sigma_series
  exact div_le_div_of_nonneg_right (by exact_mod_cast h n) (by positivity)

/-- **`ζ_{O_D}(3) ≤ ζ(3)ζ(2)` from the `σ`-count.**  If `c n` is the number of ideals of `O_D` of
norm `n`, then `c n ≤ σ(n)` (the ideals of norm `n` are index-`n` sublattices of `ℤ[√D]`, and
there are `σ(n)` of those — `hnf_card_eq_sigma` plus the missing sublattice bijection), and the
order zeta is dominated termwise. -/
theorem order_zeta_le (c : ℕ → ℕ) (h : ∀ n, c n ≤ ArithmeticFunction.sigma 1 n) :
    (∑' n : ℕ, (c n : ℝ) / (n : ℝ) ^ 3) ≤ Z 2 * Z 3 := by
  rw [← sigma_series_eq_zeta]
  refine Summable.tsum_le_tsum (fun n => ?_) (summable_of_le_sigma c h) summable_sigma_series
  exact div_le_div_of_nonneg_right (by exact_mod_cast h n) (by positivity)

/-! ## 5. The Hermite-normal-form count `#{a d = n, 0 ≤ b < d} = σ(n)` -/

/-- The `b`-th Hermite-normal-form triple with column `d`. -/
def hnfFun (n d b : ℕ) : ℕ × ℕ × ℕ := (n / d, b, d)

/-- Hermite-normal-form data of determinant `n`: the triples `(a,b,d)` with `a*d = n`, `0 ≤ b < d`. -/
def hnfSet (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (n.divisors).biUnion (fun d => (Finset.range d).image (hnfFun n d))

theorem hnfFun_inj (n d : ℕ) : Function.Injective (hnfFun n d) := by
  intro b1 b2 h
  have := congrArg (fun q : ℕ × ℕ × ℕ => q.2.1) h
  simpa [hnfFun] using this

theorem mem_hnfSet {n : ℕ} (hn : 0 < n) {p : ℕ × ℕ × ℕ} :
    p ∈ hnfSet n ↔ p.1 * p.2.2 = n ∧ p.2.1 < p.2.2 := by
  constructor
  · intro hp
    simp only [hnfSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hp
    obtain ⟨d, hd, b, hb, rfl⟩ := hp
    exact ⟨Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd), hb⟩
  · rintro ⟨hmul, hlt⟩
    have hdpos : 0 < p.2.2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
    have hdvd : p.2.2 ∣ n := ⟨p.1, by rw [mul_comm]; exact hmul.symm⟩
    have hdiv : n / p.2.2 = p.1 := by
      rw [← hmul]
      exact Nat.mul_div_cancel p.1 hdpos
    refine Finset.mem_biUnion.mpr ⟨p.2.2, Nat.mem_divisors.mpr ⟨hdvd, hn.ne'⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨p.2.1, Finset.mem_range.mpr hlt, ?_⟩
    simp only [hnfFun, hdiv]

/-- **The index count**: there are `σ(n) = ∑_{d | n} d` Hermite-normal-form data of
determinant `n`. -/
theorem card_hnfSet (n : ℕ) : (hnfSet n).card = ∑ d ∈ n.divisors, d := by
  rw [hnfSet, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.card_image_of_injective _ (hnfFun_inj n d), Finset.card_range]
  · intro d hd d' hd' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_image, Finset.mem_range] at hp hp'
    obtain ⟨b, hb, rfl⟩ := hp
    obtain ⟨b', hb', hbp⟩ := hp'
    exact hne (by simpa [hnfFun] using (congrArg (fun q : ℕ × ℕ × ℕ => q.2.2) hbp).symm)

theorem hnf_card_eq_sigma (n : ℕ) :
    (hnfSet n).card = ArithmeticFunction.sigma 1 n := by
  rw [card_hnfSet, ArithmeticFunction.sigma_apply]
  simp

/-! ## 6. The two `2`-adic local factors -/

/-- `q = 2^{-3}`. -/
def q2 : ℚ := (2 : ℚ)⁻¹ ^ 3

theorem q2_val : q2 = 1 / 8 := by norm_num [q2]

/-- The `2`-adic factor when `2` is inert (`D ≡ 5 mod 8`): `1 + q + 2q^2 = 37/32`. -/
theorem local_factor_inert : (1 : ℚ) + q2 + 2 * q2 ^ 2 = 37 / 32 := by
  simp only [q2]; norm_num

/-- The `2`-adic factor when `2` splits (`D ≡ 1 mod 8`): `1 - q + 2q^2 = 29/32`. -/
theorem local_factor_split : (1 : ℚ) - q2 + 2 * q2 ^ 2 = 29 / 32 := by
  simp only [q2]; norm_num

/-- The maximal-order case (`D ≡ 2,3 mod 4`): the factor is `1`. -/
theorem local_factor_one : (1 : ℚ) * 1 = 1 := by norm_num

/-- The ratio of the two `2`-adic factors is `37/29`. -/
theorem local_factor_ratio : (1 + q2 + 2 * q2 ^ 2) / (1 - q2 + 2 * q2 ^ 2) = 37 / 29 := by
  simp only [q2]; norm_num

/-! ## 7. The logical skeleton of Proposition 3.1 -/

/-- **The separation inequality.**  If the positive part `P⁺` of the primitive-ideal mass is at
least `1` (the orbit of `(1,0)`, which is a unit of norm `+1` throughout), the total mass is at
most `ζ_{O_D}(3)/ζ(6)`, and `ζ_{O_D}(3) ≤ ζ(3)ζ(2)`, then `P⁺ - P⁻ ≥ 2 - ζ(3)ζ(2)/ζ(6)`.

The hypothesis `zO ≤ Z 2 * Z 3` is supplied by `sigma_series_eq_zeta` together with the
(not formalised) statement that the ideals of `O_D` of norm `n` are index-`n` sublattices, of
which there are `σ(n)`. -/
theorem separation_of_parts (Pp Pm zO : ℝ) (h1 : 1 ≤ Pp)
    (hmass : Pp + Pm ≤ zO / Z 6) (hzO : zO ≤ Z 2 * Z 3) :
    2 - Z 3 * Z 2 / Z 6 ≤ Pp - Pm := by
  have hZ6 : (0:ℝ) < Z 6 := by
    have := Z_three_bounds.1
    have hsix : (0:ℝ) < Z 6 := by
      rw [Z_six]; positivity
    exact hsix
  have hstep : zO / Z 6 ≤ (Z 2 * Z 3) / Z 6 :=
    div_le_div_of_nonneg_right hzO hZ6.le
  have : Pp - Pm = 2 * Pp - (Pp + Pm) := by ring
  rw [this]
  have h2 : 2 * Pp ≥ 2 * (1:ℝ) := by linarith
  have : (Z 2 * Z 3) / Z 6 = Z 3 * Z 2 / Z 6 := by ring
  linarith

/-- **Proposition 3.1's conclusion, conditional on the two missing steps**: `P⁺_D ≠ P⁻_D`. -/
theorem separation_ne (Pp Pm zO : ℝ) (h1 : 1 ≤ Pp)
    (hmass : Pp + Pm ≤ zO / Z 6) (hzO : zO ≤ Z 2 * Z 3) : Pp ≠ Pm := by
  have h := separation_of_parts Pp Pm zO h1 hmass hzO
  intro heq
  rw [heq] at h
  linarith [two_sub_zeta_ratio_gt]

/-- **The other direction of Proposition 3.1** (the easy one): a weight-preserving bijection
between the two sign classes — for instance `α ↦ ε₀ α` when a unit `ε₀` of norm `-1` exists —
forces the two parts to be equal. -/
theorem parts_eq_of_weight_preserving {α β : Type*} [Fintype α] [Fintype β]
    (w : α → ℝ) (v : β → ℝ) (e : α ≃ β) (h : ∀ a, w a = v (e a)) :
    ∑ a, w a = ∑ b, v b := by
  rw [← Equiv.sum_comp e v]
  exact Finset.sum_congr rfl (fun a _ => h a)

/-- **Proposition 3.1, assembled.**  Let `c n` bound from above the number of ideals of `O_D` of
norm `n` (for `O_D = ℤ[√D]` one takes `c n = σ(n)`, using `hnf_card_eq_sigma` and the missing
sublattice bijection), let `P⁺` be at least `1` (the orbit of `(1,0)`) and `P⁺ + P⁻` at most
`ζ_{O_D}(3)/ζ(6)`.  Then `P⁺ - P⁻ ≥ 2 - ζ(3)ζ(2)/ζ(6) > 0.056`, and in particular `P⁺ ≠ P⁻`. -/
theorem prop_converse_conditional (Pp Pm : ℝ) (c : ℕ → ℕ)
    (hcount : ∀ n, c n ≤ ArithmeticFunction.sigma 1 n)
    (h1 : 1 ≤ Pp) (hmass : Pp + Pm ≤ (∑' n : ℕ, (c n : ℝ) / (n : ℝ) ^ 3) / Z 6) :
    2 - Z 3 * Z 2 / Z 6 ≤ Pp - Pm ∧ Pp ≠ Pm := by
  have hzO : (∑' n : ℕ, (c n : ℝ) / (n : ℝ) ^ 3) ≤ Z 2 * Z 3 := order_zeta_le c hcount
  exact ⟨separation_of_parts Pp Pm _ h1 hmass hzO, separation_ne Pp Pm _ h1 hmass hzO⟩

end ConverseD

#print axioms ConverseD.Z_three_bounds
#print axioms ConverseD.two_sub_zeta_ratio_gt
#print axioms ConverseD.zeta_ratio_lt_two
#print axioms ConverseD.two_sub_zeta_ratio_pos
#print axioms ConverseD.tsum_sigma_div_cube
#print axioms ConverseD.sigma_series_eq_zeta
#print axioms ConverseD.hnf_card_eq_sigma
#print axioms ConverseD.local_factor_inert
#print axioms ConverseD.local_factor_split
#print axioms ConverseD.order_zeta_le
#print axioms ConverseD.separation_of_parts
#print axioms ConverseD.separation_ne
#print axioms ConverseD.parts_eq_of_weight_preserving
#print axioms ConverseD.prop_converse_conditional
#print axioms ConverseD.Z_two
#print axioms ConverseD.Z_four
#print axioms ConverseD.Z_six
#print axioms ConverseD.inv_cube_le_tel
#print axioms ConverseD.tel_sq
#print axioms ConverseD.Z_tail_le
#print axioms ConverseD.Z_three_split
#print axioms ConverseD.Z_three_partial_bounds
#print axioms ConverseD.Z_two_div_Z_six
#print axioms ConverseD.pi_pow_four_gt
#print axioms ConverseD.zeta_ratio_le
#print axioms ConverseD.q2_val
#print axioms ConverseD.local_factor_one
#print axioms ConverseD.local_factor_ratio
#print axioms ConverseD.summable_inv_sq_pnat
#print axioms ConverseD.summable_inv_cube_pnat
#print axioms ConverseD.summable_Fpair
#print axioms ConverseD.Fpair_comp
#print axioms ConverseD.summable_Fsig
#print axioms ConverseD.Fsig_term
#print axioms ConverseD.tsum_pnat_eq
#print axioms ConverseD.summable_sigma_series_pnat
#print axioms ConverseD.summable_sigma_series
#print axioms ConverseD.summable_of_le_sigma
#print axioms ConverseD.hnfFun_inj
#print axioms ConverseD.mem_hnfSet
#print axioms ConverseD.card_hnfSet
