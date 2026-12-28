import Mathlib

open Finset Filter Topology Real
open scoped ArithmeticFunction.sigma

namespace OrderZeta

/-
# Job B3: the order `ℤ[√D]`, its ideal norm, and the count behind Proposition 3.1

Source: `results/tex/rapidity.tex`, `prop:converse` (Proposition 3.1), the step
"Bounding the order zeta": *the ideals of `O_D` of norm `n` are sublattices of index `n` of the
lattice `ℤ[√D]`, and there are `σ(n)` of those*.

What this file proves (theorem-by-theorem accounting in `REPORT.md`):

* the dictionary `ℤ[√D] ≃+ ℤ²` and the definition of the **ideal norm**
  `N𝔞 = [O_D : 𝔞]` as a lattice index (`zEquiv`, `idealLattice`, `idealNorm`);
* the **injection** ideals ↪ index-`n` lattices (`idealLattice_injective`), the true content of
  the paper's sentence;
* the **count** `#{𝔞 : N𝔞 = n} ≤ σ(n)` (`card_ideals_le_sigma`), conditional
  on the Hermite-normal-form surjectivity for sublattices of `ℤ²` (Job B2, member `d3`),
  which is the one input not formalised in this file;
* `ζ_{O_D}(3) ≤ ζ(2)ζ(3) < 2ζ(6)` (`orderZeta_le`, `orderZeta_lt_two_zeta_six`) and
  hence Proposition 3.1's separation with its order-zeta input supplied (`prop_converse_of_hnf`);
* the **verdict** that the paper's equality reading is false (`paper_lattice_ideal_claim_false`):
  at `D = 2`, `n = 2` the sublattice `a ≡ b (mod 2)` has index `2` and is not an ideal, so only
  the upper bound is available --- and the upper bound is all the proof of Proposition 3.1 uses.

Sections 1--6 are copied verbatim from `results/lean/converse_finite.lean` (namespace `ConverseD`),
which cannot be imported; they are the arithmetic of `ζ` and `σ` used below.  The new material is
§7--§10.
-/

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



/-!
## 7. The order `ℤ[√D]`, its ideals, and their norm as a lattice index  (new: Job B3)
-/

/-- `ℤ[√D]` is `ℤ²` as an abelian group: `a + b√D ↦ (a, b)`. -/
def zEquiv (D : ℤ) : Zsqrtd D ≃+ ℤ × ℤ where
  toFun z := (z.re, z.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv z := by ext <;> rfl
  right_inv p := by ext <;> rfl
  map_add' z w := by ext <;> simp

/-- The `ℤ`-lattice underlying an ideal of `ℤ[√D]`, as a subgroup of `ℤ × ℤ`. -/
def idealLattice (D : ℤ) (I : Ideal (Zsqrtd D)) : AddSubgroup (ℤ × ℤ) :=
  I.toAddSubgroup.map (zEquiv D).toAddMonoidHom

/-- The **norm of an ideal** of `ℤ[√D]`: its index `[O_D : I]` as a `ℤ`-sublattice.  This is the
order-ideal norm `N𝔞` of the paper (`rapidity.tex`, proof of `prop:converse`), *not* Mathlib's
`Ideal.absNorm`, which only exists for Dedekind domains. -/
noncomputable def idealNorm (D : ℤ) (I : Ideal (Zsqrtd D)) : ℕ := (idealLattice D I).index

/-- The `ℤ`-span of `(a, b)` and `(0, d)`: the lattice in Hermite normal form. -/
def hnfMap (a b d : ℤ) : (ℤ × ℤ) →+ (ℤ × ℤ) where
  toFun v := (v.1 * a, v.1 * b + v.2 * d)
  map_zero' := by simp
  map_add' v w := by
    simp only [Prod.fst_add, Prod.snd_add, add_mul]
    ext <;> simp <;> ring

/-- The lattice with basis `(a, b)`, `(0, d)`. -/
def hnfSub (a b d : ℤ) : AddSubgroup (ℤ × ℤ) := (hnfMap a b d).range

/-- Membership in the HNF lattice: `(a,b)` and `(0,d)` span it.  (This is the bridge to any
"basis `((a,b),(0,d))`" phrasing of the Hermite-normal-form statement.) -/
theorem mem_hnfSub_iff (a b d : ℤ) (v : ℤ × ℤ) :
    v ∈ hnfSub a b d ↔ ∃ m n : ℤ, v = (m * a, m * b + n * d) := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.1, w.2, rfl⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨(m, n), rfl⟩

/-- **An ideal is determined by its underlying lattice.**  This is the easy half of the
ideal/lattice dictionary (`I ↦ I` as a subset is injective, and `zEquiv` is a bijection), and it is
what makes the paper's count an *upper* bound. -/
theorem idealLattice_injective (D : ℤ) : Function.Injective (idealLattice D) := by
  intro I J h
  simp only [idealLattice] at h
  have h2 : I.toAddSubgroup = J.toAddSubgroup :=
    AddSubgroup.map_injective (zEquiv D).injective h
  exact (Submodule.toAddSubgroup_inj (p := I) (p' := J)).mp h2

/-- The paper's sentence, read literally: *the ideals of `O_D` of norm `n` are the index-`n`
sublattices of the lattice `ℤ[√D]`*.  Section 10 shows this is **false** as stated; the true
statements are `idealLattice_injective` and the count `card_ideals_le_sigma`. -/
def PaperLatticeIdealClaim (D : ℤ) (n : ℕ) : Prop :=
  ∀ S : AddSubgroup (ℤ × ℤ), S.index = n → ∃ I : Ideal (Zsqrtd D), idealLattice D I = S

/-- **The count `#{ideals of norm n} ≤ σ(n)`**, conditional on the Hermite-normal-form
surjectivity for sublattices of `ℤ²` (Job B2, member `d3`):

`hHNF`: every additive subgroup of `ℤ²` of index `n` is the lattice `((a,b),(0,d))` for a triple
`(a,b,d) ∈ hnfSet n`, i.e. `a d = n` and `0 ≤ b < d`.

Given that, the (unconditionally injective) map `I ↦` its lattice lands in the `σ(n)` HNF data, so
the fibre has at most `σ(n)` elements.  This is the input the paper's `Bounding the order zeta`
step actually needs; the equality form is false, see §10. -/
theorem card_ideals_le_sigma (D : ℤ) (n : ℕ) (_hn : 0 < n)
    (hHNF : ∀ S : AddSubgroup (ℤ × ℤ), S.index = n →
      ∃ t ∈ hnfSet n, S = hnfSub (t.1 : ℤ) (t.2.1 : ℤ) (t.2.2 : ℤ)) :
    Nat.card { I : Ideal (Zsqrtd D) // idealNorm D I = n } ≤ ArithmeticFunction.sigma 1 n := by
  classical
  set f : { I : Ideal (Zsqrtd D) // idealNorm D I = n } → ↥(hnfSet n) := fun I =>
    ⟨Classical.choose (hHNF (idealLattice D I.1) I.2),
      (Classical.choose_spec (hHNF (idealLattice D I.1) I.2)).1⟩ with hf
  have hf_inj : Function.Injective f := by
    intro I J hIJ
    have hchoose : (Classical.choose (hHNF (idealLattice D I.1) I.2))
        = (Classical.choose (hHNF (idealLattice D J.1) J.2)) := congrArg Subtype.val hIJ
    have hI := (Classical.choose_spec (hHNF (idealLattice D I.1) I.2)).2
    have hJ := (Classical.choose_spec (hHNF (idealLattice D J.1) J.2)).2
    have hlat : idealLattice D I.1 = idealLattice D J.1 := by rw [hI, hJ, hchoose]
    exact Subtype.ext (idealLattice_injective D hlat)
  have h1 : Nat.card { I : Ideal (Zsqrtd D) // idealNorm D I = n } ≤ Nat.card ↥(hnfSet n) :=
    Nat.card_le_card_of_injective f hf_inj
  have h2 : Nat.card ↥(hnfSet n) = ArithmeticFunction.sigma 1 n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, hnf_card_eq_sigma]
  omega

/-!
## 8. The order zeta `ζ_{O_D}(3)` and the bound `ζ_{O_D}(3) ≤ ζ(2)ζ(3)`  (new: Job B3)
-/

/-- The number of ideals of `ℤ[√D]` of norm `n`. -/
noncomputable def idealCount (D : ℤ) (n : ℕ) : ℕ :=
  Nat.card { I : Ideal (Zsqrtd D) // idealNorm D I = n }

/-- The same count with its `n = 0` value set to `0`, so that the termwise `σ`-bound holds at
every `n` (only the zero ideal has infinite index, and its weight `0⁻³ = 0` vanishes anyway). -/
noncomputable def idealCountFun (D : ℤ) (n : ℕ) : ℕ := if n = 0 then 0 else idealCount D n

theorem idealCountFun_le_sigma (D : ℤ)
    (hHNF : ∀ n : ℕ, 0 < n → ∀ S : AddSubgroup (ℤ × ℤ), S.index = n →
      ∃ t ∈ hnfSet n, S = hnfSub (t.1 : ℤ) (t.2.1 : ℤ) (t.2.2 : ℤ)) :
    ∀ n, idealCountFun D n ≤ ArithmeticFunction.sigma 1 n := by
  intro n
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp [idealCountFun]
  · have hne : n ≠ 0 := h.ne'
    simp only [idealCountFun, if_neg hne]
    exact card_ideals_le_sigma D n h (hHNF n h)

/-- `ζ_{O_D}(3) = ∑_{𝔞} N𝔞^{-3}`, written as the norm-fibre sum
`∑_n #{𝔞 : N𝔞 = n} · n^{-3}` (the `n = 0` term is `0`). -/
noncomputable def orderZeta (D : ℤ) : ℝ :=
  ∑' n : ℕ, (idealCountFun D n : ℝ) / (n : ℝ) ^ 3

/-- The fibre form and the plain form of the order zeta agree (the `n = 0` term vanishes). -/
theorem orderZeta_eq_idealCount (D : ℤ) :
    orderZeta D = ∑' n : ℕ, (idealCount D n : ℝ) / (n : ℝ) ^ 3 := by
  refine tsum_congr (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp [idealCountFun]
  · simp only [idealCountFun, if_neg h.ne']

/-- **`ζ_{O_D}(3) ≤ ζ(2)ζ(3)`** — the paper's `Bounding the order zeta` display
`ζ_{O_D}(3) ≤ ∑_n σ(n)/n³ = ζ(3)ζ(2)`, with the count taken from §7. -/
theorem orderZeta_le (D : ℤ)
    (hHNF : ∀ n : ℕ, 0 < n → ∀ S : AddSubgroup (ℤ × ℤ), S.index = n →
      ∃ t ∈ hnfSet n, S = hnfSub (t.1 : ℤ) (t.2.1 : ℤ) (t.2.2 : ℤ)) :
    orderZeta D ≤ Z 2 * Z 3 :=
  order_zeta_le (idealCountFun D) (idealCountFun_le_sigma D hHNF)

/-- **`ζ_{O_D}(3) < 2ζ(6)`**: the strict inequality the separation argument needs. -/
theorem orderZeta_lt_two_zeta_six (D : ℤ)
    (hHNF : ∀ n : ℕ, 0 < n → ∀ S : AddSubgroup (ℤ × ℤ), S.index = n →
      ∃ t ∈ hnfSet n, S = hnfSub (t.1 : ℤ) (t.2.1 : ℤ) (t.2.2 : ℤ)) :
    orderZeta D < 2 * Z 6 := by
  have hZ6 : (0 : ℝ) < Z 6 := by
    rw [Z_six]; positivity
  have h1 : orderZeta D ≤ Z 2 * Z 3 := orderZeta_le D hHNF
  have h2 : Z 2 * Z 3 = Z 3 * Z 2 := by ring
  have h3 : Z 3 * Z 2 / Z 6 < 2 := zeta_ratio_lt_two
  rw [h2] at h1
  calc orderZeta D ≤ Z 3 * Z 2 := h1
    _ = (Z 3 * Z 2 / Z 6) * Z 6 := by field_simp
    _ < 2 * Z 6 := by
        have h4 := mul_lt_mul_of_pos_right h3 hZ6
        linarith [h4]

/-!
## 9. Proposition 3.1 with the order-zeta input supplied  (new: Job B3)
-/

/-- **Proposition 3.1's separation, with the order-zeta input supplied.**  The hypotheses are the
paper's two structural steps (`P⁺_D ≥ 1` from the orbit of `(1,0)`, and
`P⁺_D + P⁻_D ≤ ζ_{O_D}(3)/ζ(6)`), plus the HNF surjectivity of Job B2.  The conclusion is the
printed `P⁺_D - P⁻_D ≥ 2 - ζ(3)ζ(2)/ζ(6)`, hence `P⁺_D ≠ P⁻_D`. -/
theorem prop_converse_of_hnf (D : ℤ)
    (hHNF : ∀ n : ℕ, 0 < n → ∀ S : AddSubgroup (ℤ × ℤ), S.index = n →
      ∃ t ∈ hnfSet n, S = hnfSub (t.1 : ℤ) (t.2.1 : ℤ) (t.2.2 : ℤ))
    (Pp Pm : ℝ) (h1 : 1 ≤ Pp) (hmass : Pp + Pm ≤ orderZeta D / Z 6) :
    2 - Z 3 * Z 2 / Z 6 ≤ Pp - Pm ∧ Pp ≠ Pm :=
  prop_converse_conditional Pp Pm (idealCountFun D) (idealCountFun_le_sigma D hHNF) h1 hmass

/-- The same with the paper's explicit numerical margin `0.0564036…`. -/
theorem prop_converse_of_hnf_gt (D : ℤ)
    (hHNF : ∀ n : ℕ, 0 < n → ∀ S : AddSubgroup (ℤ × ℤ), S.index = n →
      ∃ t ∈ hnfSet n, S = hnfSub (t.1 : ℤ) (t.2.1 : ℤ) (t.2.2 : ℤ))
    (Pp Pm : ℝ) (h1 : 1 ≤ Pp) (hmass : Pp + Pm ≤ orderZeta D / Z 6) :
    (0.056 : ℝ) < Pp - Pm ∧ Pp ≠ Pm := by
  obtain ⟨hge, hne⟩ := prop_converse_of_hnf D hHNF Pp Pm h1 hmass
  exact ⟨lt_of_lt_of_le two_sub_zeta_ratio_gt hge, hne⟩

/-!
## 10. Verdict: the equality `#{ideals of norm n} = σ(n)` is false; only `≤` holds

For `D = 2`, `n = 2` the sublattice `{(a,b) : a ≡ b (mod 2)}` of `ℤ[√2]` has index `2`, but it is
not the underlying lattice of an ideal: it contains `1 + √2`, whose square `3 + 2√2` is not in it.
So the paper's literal sentence ("the ideals of `O_D` of norm `n` *are* the index-`n`
sublattices") is false, while `idealLattice_injective` and `card_ideals_le_sigma` are the true
statements it needs.  The ideal `(√2) = {a + b√2 : a even}` does have index `2`, matching
`N(√2) = 2`.
-/

theorem index_map_addEquiv {G H : Type*} [AddGroup G] [AddGroup H]
    (e : G ≃+ H) (S : AddSubgroup G) : (S.map e.toAddMonoidHom).index = S.index :=
  AddSubgroup.index_map_equiv S e

/-- The additive hom `a + b√2 ↦ (a - b) mod 2` on `ℤ[√2]`. -/
def diffHom : Zsqrtd 2 →+ ZMod 2 where
  toFun z := (z.re : ZMod 2) - (z.im : ZMod 2)
  map_zero' := by simp
  map_add' z w := by
    simp only [Zsqrtd.re_add, Zsqrtd.im_add, Int.cast_add]
    ring

/-- The index-`2` sublattice `{(a,b) : a ≡ b (mod 2)}` of `ℤ[√2]`. -/
def altLattice : AddSubgroup (Zsqrtd 2) := diffHom.ker

theorem diffHom_surjective : Function.Surjective diffHom := by
  intro c
  exact ⟨⟨(c.val : ℤ), 0⟩, by simp [diffHom]⟩

theorem altLattice_index : altLattice.index = 2 := by
  rw [altLattice, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr diffHom_surjective,
    Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]
  exact ZMod.card 2

theorem one_add_sqrtTwo_mem : (1 + Zsqrtd.sqrtd : Zsqrtd 2) ∈ altLattice := by
  simp [altLattice, diffHom]

theorem sq_one_add_sqrtTwo_not_mem :
    (1 + Zsqrtd.sqrtd : Zsqrtd 2) * (1 + Zsqrtd.sqrtd) ∉ altLattice := by
  simp only [altLattice, AddMonoidHom.mem_ker, diffHom, Zsqrtd.re_mul, Zsqrtd.im_mul]
  norm_num

/-- **The index-`2` sublattice `{(a,b) : a ≡ b (mod 2)}` of `ℤ[√2]` is not an ideal.** -/
theorem altLattice_not_ideal : ¬ ∃ I : Ideal (Zsqrtd 2), I.toAddSubgroup = altLattice := by
  rintro ⟨I, hI⟩
  have hmem : (1 + Zsqrtd.sqrtd : Zsqrtd 2) ∈ I := by
    rw [← Submodule.mem_toAddSubgroup, hI]
    exact one_add_sqrtTwo_mem
  have hsq := I.mul_mem_right ((1 + Zsqrtd.sqrtd : Zsqrtd 2)) hmem
  refine sq_one_add_sqrtTwo_not_mem ?_
  rw [← hI, Submodule.mem_toAddSubgroup]
  exact hsq

/-- **The paper's literal claim fails already at `D = 2`, `n = 2`.** -/
theorem paper_lattice_ideal_claim_false : ¬ PaperLatticeIdealClaim 2 2 := by
  intro h
  have hidx : (altLattice.map (zEquiv 2).toAddMonoidHom).index = 2 := by
    rw [index_map_addEquiv]
    exact altLattice_index
  obtain ⟨I, hI⟩ := h _ hidx
  refine altLattice_not_ideal ⟨I, ?_⟩
  exact AddSubgroup.map_injective (zEquiv 2).injective hI

/-- The additive hom `a + b√2 ↦ a mod 2` on `ℤ[√2]`. -/
def reHom : Zsqrtd 2 →+ ZMod 2 where
  toFun z := (z.re : ZMod 2)
  map_zero' := by simp
  map_add' z w := by simp

theorem reHom_surjective : Function.Surjective reHom := by
  intro c
  exact ⟨⟨(c.val : ℤ), 0⟩, by simp [reHom]⟩

/-- `√2` divides `z = a + b√2` exactly when `a` is even. -/
theorem sqrtd_dvd_iff (z : Zsqrtd 2) : (Zsqrtd.sqrtd : Zsqrtd 2) ∣ z ↔ (z.re : ZMod 2) = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    have h : (Zsqrtd.sqrtd * w).re = 2 * w.im := by simp [Zsqrtd.re_mul]
    rw [h, Int.cast_mul]
    have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
    rw [h2, zero_mul]
  · intro hz
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.re 2).mp hz
    refine ⟨Zsqrtd.sqrtd * (k : Zsqrtd 2) + (z.im : Zsqrtd 2), ?_⟩
    cases z with
    | mk re im =>
      simp only at hk ⊢
      rw [hk]
      ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.dmuld] <;> ring

/-- The ideal `(√2) = 2ℤ + √2ℤ = {a + b√2 : a even}` of `ℤ[√2]` is the kernel of `reHom`. -/
theorem span_sqrtTwo_toAddSubgroup :
    (Ideal.span {(Zsqrtd.sqrtd : Zsqrtd 2)}).toAddSubgroup = reHom.ker := by
  ext z
  rw [Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton, AddMonoidHom.mem_ker]
  exact sqrtd_dvd_iff z

/-- **A genuine ideal of norm `2`**: `(√2)` has index `2` in `ℤ[√2]`, matching `N(√2) = 2`. -/
theorem span_sqrtTwo_index :
    (Ideal.span {(Zsqrtd.sqrtd : Zsqrtd 2)}).toAddSubgroup.index = 2 := by
  rw [span_sqrtTwo_toAddSubgroup, AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.mpr reHom_surjective,
    Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]
  exact ZMod.card 2


/-- The lattice `{(x,y) : x ≡ y (mod 2)}`, as a subgroup of `ℤ × ℤ`. -/
def altLatZ : AddSubgroup (ℤ × ℤ) := altLattice.map (zEquiv 2).toAddMonoidHom

/-- `(x, y) ↦ x - y` modulo `2`, as an additive hom on `ℤ × ℤ`. -/
def diffHomZ : (ℤ × ℤ) →+ ZMod 2 where
  toFun v := (v.1 : ZMod 2) - (v.2 : ZMod 2)
  map_zero' := by simp
  map_add' v w := by
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring

theorem altLatZ_eq_ker : altLatZ = diffHomZ.ker := by
  rw [altLatZ, show altLattice = diffHom.ker from rfl]
  ext v
  simp only [AddSubgroup.mem_map, AddMonoidHom.mem_ker]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa [diffHom, diffHomZ, zEquiv] using ha
  · intro hv
    exact ⟨⟨v.1, v.2⟩, by simpa [diffHom, diffHomZ, zEquiv] using hv, rfl⟩

/-- The `a ≡ b (mod 2)` lattice is the HNF lattice of the triple `(1,1,2)`. -/
theorem altLatZ_eq_hnfSub : altLatZ = hnfSub 1 1 2 := by
  rw [altLatZ_eq_ker]
  ext v
  rw [AddMonoidHom.mem_ker, mem_hnfSub_iff]
  constructor
  · intro hv
    have hdvd : (2 : ℤ) ∣ v.1 - v.2 := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd (v.1 - v.2) 2).mp ?_
      simpa [diffHomZ, Int.cast_sub] using hv
    obtain ⟨n, hn⟩ := hdvd
    refine ⟨v.1, -n, ?_⟩
    refine Prod.ext ?_ ?_
    · ring
    · linarith [hn]
  · rintro ⟨m, n, rfl⟩
    have h2 : (2 : ZMod 2) = 0 := by decide
    show ((m * 1 : ℤ) : ZMod 2) - ((m * 1 + n * 2 : ℤ) : ZMod 2) = 0
    push_cast
    rw [h2, mul_zero]
    ring

/-- `σ(2) = 3`. -/
theorem sigma_one_two : ArithmeticFunction.sigma 1 2 = 3 := by
  rw [ArithmeticFunction.sigma_apply]
  decide

/-- **The count at `D = 2`, `n = 2` is strictly below `σ(2)`**, given the HNF surjectivity of Job
B2 at `n = 2`: since the sublattice `a ≡ b (mod 2)` has index `2` and is not an ideal, at most two
of the three index-`2` sublattices can be ideals.  This is the quantitative form of
`paper_lattice_ideal_claim_false`. -/
theorem card_ideals_two_le_two
    (hHNF2 : ∀ S : AddSubgroup (ℤ × ℤ), S.index = 2 →
      ∃ t ∈ hnfSet 2, S = hnfSub (t.1 : ℤ) (t.2.1 : ℤ) (t.2.2 : ℤ)) :
    Nat.card { I : Ideal (Zsqrtd 2) // idealNorm 2 I = 2 } ≤ 2 := by
  classical
  have hmem : (1, 1, 2) ∈ hnfSet 2 := by
    rw [mem_hnfSet (by norm_num)]
    norm_num
  set f : { I : Ideal (Zsqrtd 2) // idealNorm 2 I = 2 } → ↥((hnfSet 2).erase (1, 1, 2)) :=
    fun I => ⟨Classical.choose (hHNF2 (idealLattice 2 I.1) I.2), by
      refine Finset.mem_erase.mpr ⟨?_, (Classical.choose_spec (hHNF2 (idealLattice 2 I.1) I.2)).1⟩
      intro hEq
      have hlat : idealLattice 2 I.1 = altLatZ := by
        rw [(Classical.choose_spec (hHNF2 (idealLattice 2 I.1) I.2)).2, hEq, altLatZ_eq_hnfSub]
        norm_num
      have hsub : I.1.toAddSubgroup = altLattice := by
        have h2 : I.1.toAddSubgroup.map (zEquiv 2).toAddMonoidHom
            = altLattice.map (zEquiv 2).toAddMonoidHom := hlat
        exact AddSubgroup.map_injective (zEquiv 2).injective h2
      exact altLattice_not_ideal ⟨I.1, hsub⟩⟩ with hf
  have hf_inj : Function.Injective f := by
    intro I J hIJ
    have hchoose : (Classical.choose (hHNF2 (idealLattice 2 I.1) I.2))
        = (Classical.choose (hHNF2 (idealLattice 2 J.1) J.2)) := congrArg Subtype.val hIJ
    have hI := (Classical.choose_spec (hHNF2 (idealLattice 2 I.1) I.2)).2
    have hJ := (Classical.choose_spec (hHNF2 (idealLattice 2 J.1) J.2)).2
    have hlat : idealLattice 2 I.1 = idealLattice 2 J.1 := by rw [hI, hJ, hchoose]
    exact Subtype.ext (idealLattice_injective 2 hlat)
  have h1 : Nat.card { I : Ideal (Zsqrtd 2) // idealNorm 2 I = 2 }
      ≤ Nat.card ↥((hnfSet 2).erase (1, 1, 2)) := Nat.card_le_card_of_injective f hf_inj
  have h2 : ((hnfSet 2).erase (1, 1, 2)).card = 2 := by
    rw [Finset.card_erase_of_mem hmem, hnf_card_eq_sigma, sigma_one_two]
  have h3 : Nat.card ↥((hnfSet 2).erase (1, 1, 2)) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, h2]
  omega

/-- **The strict inequality**: `#{ideals of norm 2 in ℤ[√2]} < σ(2) = 3`. -/
theorem idealCount_two_lt_sigma
    (hHNF2 : ∀ S : AddSubgroup (ℤ × ℤ), S.index = 2 →
      ∃ t ∈ hnfSet 2, S = hnfSub (t.1 : ℤ) (t.2.1 : ℤ) (t.2.2 : ℤ)) :
    idealCount 2 2 < ArithmeticFunction.sigma 1 2 := by
  have h := card_ideals_two_le_two hHNF2
  have h2 : ArithmeticFunction.sigma 1 2 = 3 := sigma_one_two
  show Nat.card { I : Ideal (Zsqrtd 2) // idealNorm 2 I = 2 } < 3
  omega

end OrderZeta

#print axioms OrderZeta.mem_hnfSub_iff
#print axioms OrderZeta.idealLattice_injective
#print axioms OrderZeta.card_ideals_le_sigma
#print axioms OrderZeta.idealCountFun_le_sigma
#print axioms OrderZeta.orderZeta_eq_idealCount
#print axioms OrderZeta.orderZeta_le
#print axioms OrderZeta.orderZeta_lt_two_zeta_six
#print axioms OrderZeta.prop_converse_of_hnf
#print axioms OrderZeta.prop_converse_of_hnf_gt
#print axioms OrderZeta.index_map_addEquiv
#print axioms OrderZeta.altLattice_index
#print axioms OrderZeta.altLattice_not_ideal
#print axioms OrderZeta.paper_lattice_ideal_claim_false
#print axioms OrderZeta.span_sqrtTwo_index
#print axioms OrderZeta.altLatZ_eq_hnfSub
#print axioms OrderZeta.sigma_one_two
#print axioms OrderZeta.card_ideals_two_le_two
#print axioms OrderZeta.idealCount_two_lt_sigma
#print axioms OrderZeta.sqrtd_dvd_iff
#print axioms OrderZeta.hnf_card_eq_sigma
#print axioms OrderZeta.sigma_series_eq_zeta
#print axioms OrderZeta.tsum_sigma_div_cube
#print axioms OrderZeta.zeta_ratio_lt_two
#print axioms OrderZeta.two_sub_zeta_ratio_gt
#print axioms OrderZeta.order_zeta_le
#print axioms OrderZeta.prop_converse_conditional
#print axioms OrderZeta.separation_of_parts
#print axioms OrderZeta.separation_ne
#print axioms OrderZeta.Z_six
#print axioms OrderZeta.Z_three_bounds