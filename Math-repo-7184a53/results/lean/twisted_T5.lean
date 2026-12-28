import Mathlib

/-!
# The strict subcone bound (`prop:subcone` of the twisted-amplitude note) — PARTIAL

This file does NOT yet prove Proposition `prop:subcone` of `results/tex/twisted.tex`.
It is the unfinished work of the member assigned target T5; the orchestrator repaired the last
case so that the file compiles and added this header. What is here and what is missing:

PROVED (all `sorry`-free, standard axioms):

* `dec`, `enc`, `dec_enc` — a parametrisation of the strict subcone `k |n0| < n4` by
  `Idx = ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ))` (axis, positive rows, negative rows), with the inverse law;
* `major`, `abs_Q_inv_le_major` — the pointwise bound `|Q_r(n)^{-3}| ≤ major (enc n)` for
  `n` in the subcone: `(j+1)^{-6}` on the axis and
  `(((k-r)L + j)((k+r)L + j))^{-3}` on the rows, `L = p+1` (`row_pointwise`,
  `inv_cube_mul_le`);
* `tele_step`, `tele_sum`, `tsum_cube_shift_le`, `tsum_cube_le`, `summable_cube_shift` — the
  telescoped row bound `∑_j (u+j)^{-3} ≤ u^{-3} + ½ u^{-2}`, giving
  `row_bound : ∑_j ((u+j)(v+j))^{-3} ≤ ½ u^{-3} v^{-2}` for `0 < u` and `u + 2 ≤ v`;
* `Z`, `riemannZeta_re_eq_Z` — the real series `∑ (j+1)^{-m}` is `(riemannZeta m).re`.

MISSING (the reason the proposition is not claimed):

1. the assembly `∑_{n ∈ cone k} |Q_r(n)^{-3}| ≤ ∑_{c : Idx} major c`;
2. the evaluation of `∑_{c : Idx} major c` as `ζ(6) + 2 ∑_{L ≥ 1} ∑_j ((k-r)L + j)^{-3}((k+r)L + j)^{-3}`;
3. the last inequality. `row_bound` needs `v - u = 2 r L ≥ 2`, i.e. `r L ≥ 1`; for the finitely
   many rows `L < 1/r` it does not apply, and the crude bound `v^{-3}(u^{-3} + ½u^{-2})` is
   larger than the target `½ u^{-3} v^{-2}` precisely when `v < u + 2`. So the exact constant
   `ζ(5)/((k-r)^3 (k+r)^2)` of the note needs a sharper treatment of those rows; nothing in
   this file proves it.

HYPOTHESIS TO ADD WHEN THIS IS RESUMED. Target T5 was briefed for `k > r > 0`, and as stated there
the bound is false: the referee's item 6 of the twisted-amplitude audit showed that for r < 0.9623...
it fails (r = 0.9, k = 0.999999: the diagonal n_4 = |n_0| alone contributes 2 zeta(6)(1-r^2)^{-3} =
296.64 against the bound's excess 287.25). The paper's Proposition prop:subcone now reads
`k > r >= 1` and has a new proof for r >= 1. Every lemma in this file assumes only `r < k`, so
nothing proved here is affected; the final theorem, when it is built, must be stated with
`k > r >= 1`.

Written by the member assigned T5 in swarm `smxo2eb10` (run ended at its step budget); the two
errors left in `abs_Q_dec_le_major` were repaired by the orchestrator, which also wrote this
header. Not a verified deliverable of the swarm.
-/

open scoped BigOperators

namespace TwistedSubcone

/-! ## The quadratic form and the strict subcone -/

/-- `Q_r(n) = n₄² - r² n₀²` on the lattice `ℤ² = (n₄, n₀)`. -/
def Q (r : ℝ) (n : ℤ × ℤ) : ℝ := (n.1 : ℝ) ^ 2 - r ^ 2 * (n.2 : ℝ) ^ 2

/-- The strict subcone `n₄ > k |n₀|`. -/
def cone (k : ℝ) : Set (ℤ × ℤ) := {n | k * |(n.2 : ℝ)| < (n.1 : ℝ)}

@[simp] lemma mem_cone {k : ℝ} {n : ℤ × ℤ} : n ∈ cone k ↔ k * |(n.2 : ℝ)| < (n.1 : ℝ) := Iff.rfl

/-! ## Two elementary analytic inputs -/

/-- Telescoping step: `(w+1)^{-3} ≤ ½(w^{-2} - (w+1)^{-2})` for `w > 0`. -/
lemma tele_step (w : ℝ) (hw : 0 < w) :
    (w + 1)⁻¹ ^ 3 ≤ (1 / 2) * (w⁻¹ ^ 2 - (w + 1)⁻¹ ^ 2) := by
  have hw1 : 0 < w + 1 := by linarith
  rw [← sub_nonneg]
  have key : (1 / 2) * (w⁻¹ ^ 2 - (w + 1)⁻¹ ^ 2) - (w + 1)⁻¹ ^ 3
      = (3 * w + 1) / (2 * w ^ 2 * (w + 1) ^ 3) := by
    field_simp
    ring
  rw [key]
  positivity

/-- Finite telescoped form: `∑_{j<N} (u+j+1)^{-3} ≤ ½ u^{-2}` for `u > 0`. -/
lemma tele_sum (u : ℝ) (hu : 0 < u) (N : ℕ) :
    ∑ j ∈ Finset.range N, (u + j + 1)⁻¹ ^ 3 ≤ (1 / 2) * u⁻¹ ^ 2 := by
  have h : ∑ j ∈ Finset.range N, (u + j + 1)⁻¹ ^ 3 ≤
      ∑ j ∈ Finset.range N, (1 / 2) * ((u + j)⁻¹ ^ 2 - (u + j + 1)⁻¹ ^ 2) := by
    refine Finset.sum_le_sum ?_
    intro j _
    have hj' : (0 : ℝ) < u + j := by positivity
    have := tele_step (u + j) hj'
    simpa [add_assoc] using this
  refine le_trans h ?_
  rw [← Finset.mul_sum]
  have htel : ∑ j ∈ Finset.range N, ((u + j)⁻¹ ^ 2 - (u + j + 1)⁻¹ ^ 2) =
      u⁻¹ ^ 2 - (u + N)⁻¹ ^ 2 := by
    have h0 := Finset.sum_range_sub (fun j : ℕ => (u + j)⁻¹ ^ 2) N
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] at h0
    have h0' : ∑ j ∈ Finset.range N, ((u + j + 1)⁻¹ ^ 2 - (u + j)⁻¹ ^ 2) =
        (u + N)⁻¹ ^ 2 - u⁻¹ ^ 2 := by simpa [add_assoc] using h0
    have h1 : ∑ j ∈ Finset.range N, ((u + j)⁻¹ ^ 2 - (u + j + 1)⁻¹ ^ 2) =
        - ∑ j ∈ Finset.range N, ((u + j + 1)⁻¹ ^ 2 - (u + j)⁻¹ ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [h1, h0']
    ring
  rw [htel]
  have : (0 : ℝ) ≤ (u + N)⁻¹ ^ 2 := by positivity
  linarith

/-- The telescoped series bound: `∑_{j≥0} (u+j+1)^{-3} ≤ ½ u^{-2}` for `u > 0`. -/
lemma tsum_cube_shift_le (u : ℝ) (hu : 0 < u) :
    ∑' j : ℕ, (u + j + 1)⁻¹ ^ 3 ≤ (1 / 2) * u⁻¹ ^ 2 := by
  refine Real.tsum_le_of_sum_range_le (fun j => by positivity) (fun N => ?_)
  exact tele_sum u hu N

/-- The two-term telescoped bound at `u`: `∑_{j≥0} (u+j)^{-3} ≤ u^{-3} + ½ u^{-2}`. -/
lemma tsum_cube_le (u : ℝ) (hu : 0 < u) :
    ∑' j : ℕ, (u + j)⁻¹ ^ 3 ≤ u⁻¹ ^ 3 + (1 / 2) * u⁻¹ ^ 2 := by
  have hsum_shift : Summable (fun j : ℕ => (u + (j : ℝ) + 1)⁻¹ ^ 3) := by
    have hsum : Summable (fun j : ℕ => (((j : ℝ) + 1) ^ 3)⁻¹) := by
      have h1 : Summable (fun j : ℕ => ((((j + 1 : ℕ)) : ℝ) ^ 3)⁻¹) := by
        have := (Real.summable_nat_pow_inv (p := 3)).mpr (by norm_num : 1 < 3)
        exact this.comp_injective Nat.succ_injective
      simpa using h1
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hsum
    have h1 : (0 : ℝ) < u := hu
    have h2 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hbase : (0:ℝ) < (j : ℝ) + 1 := by positivity
    have hle : ((j : ℝ) + 1) ≤ u + (j : ℝ) + 1 := by linarith
    rw [inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (le_of_lt hbase) hle 3)
  have hsum_all : Summable (fun j : ℕ => (u + (j : ℝ))⁻¹ ^ 3) := by
    rw [← summable_nat_add_iff 1]
    simpa [add_assoc, Nat.cast_add, Nat.cast_one] using hsum_shift
  have hsplit := hsum_all.tsum_eq_zero_add
  have hcast : (∑' n : ℕ, (u + ((n + 1 : ℕ) : ℝ))⁻¹ ^ 3) = ∑' n : ℕ, (u + (n : ℝ) + 1)⁻¹ ^ 3 := by
    refine tsum_congr (fun n => ?_)
    push_cast
    ring_nf
  rw [hsplit, hcast]
  simp only [Nat.cast_zero, add_zero]
  have := tsum_cube_shift_le u hu
  linarith

/-! ## `ζ(5)` and `ζ(6)` as real series -/

/-- The real series `Z m = ∑_{j≥0} (j+1)^{-m}`. -/
noncomputable def Z (m : ℕ) : ℝ := ∑' j : ℕ, (((j : ℝ) + 1) ^ m)⁻¹

lemma Z_eq_tsum_inv_pow (m : ℕ) : Z m = ∑' j : ℕ, ((j : ℝ) + 1)⁻¹ ^ m := by
  simp [Z, inv_pow]

/-- `Z m` is the real part of `riemannZeta m` for `m > 1`. -/
lemma riemannZeta_re_eq_Z (m : ℕ) (hm : 1 < m) : (riemannZeta (m : ℂ)).re = Z m := by
  rw [zeta_nat_eq_tsum_of_gt_one hm]
  have hC : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ m) := by
    have h := (Complex.summable_one_div_nat_cpow (p := (m : ℂ))).mpr (by simpa using hm)
    simpa using h
  rw [hC.tsum_eq_zero_add]
  have hC' : Summable (fun n : ℕ => (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ m) :=
    hC.comp_injective Nat.succ_injective
  have hzero : (1 : ℂ) / ((0 : ℕ) : ℂ) ^ m = 0 := by
    simp [zero_pow (by omega : m ≠ 0)]
  rw [hzero, zero_add]
  rw [Complex.re_tsum hC']
  refine tsum_congr (fun n => ?_)
  have hcp : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; ring
  rw [hcp]
  have : (1 : ℂ) / ((n : ℂ) + 1) ^ m = (((((n : ℝ) + 1) ^ m)⁻¹ : ℝ) : ℂ) := by
    push_cast
    simp
  rw [this, Complex.ofReal_re]

/-! ## Summability of the shifted cube series -/

lemma summable_cube_shift (u : ℝ) (hu : 0 < u) :
    Summable (fun j : ℕ => (u + (j : ℝ))⁻¹ ^ 3) := by
  have hsum_shift : Summable (fun j : ℕ => (u + (j : ℝ) + 1)⁻¹ ^ 3) := by
    have hsum : Summable (fun j : ℕ => (((j : ℝ) + 1) ^ 3)⁻¹) := by
      have h1 : Summable (fun j : ℕ => ((((j + 1 : ℕ)) : ℝ) ^ 3)⁻¹) := by
        have := (Real.summable_nat_pow_inv (p := 3)).mpr (by norm_num : 1 < 3)
        exact this.comp_injective Nat.succ_injective
      simpa using h1
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hsum
    have hbase : (0:ℝ) < (j : ℝ) + 1 := by positivity
    have hle : ((j : ℝ) + 1) ≤ u + (j : ℝ) + 1 := by linarith
    rw [inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (le_of_lt hbase) hle 3)
  have h' : Summable (fun n : ℕ => (u + ((n + 1 : ℕ) : ℝ))⁻¹ ^ 3) := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hsum_shift
  exact (summable_nat_add_iff 1).mp h'

/-! ## One row of the cone -/

/-- Row bound: for `0 < u` and `u + 2 ≤ v`,
`∑_{j≥0} ((u+j)(v+j))^{-3} ≤ ½ u^{-3} v^{-2}`. -/
lemma row_bound (u v : ℝ) (hu : 0 < u) (huv : u + 2 ≤ v) :
    ∑' j : ℕ, (((u + (j : ℝ)) * (v + (j : ℝ))) ^ 3)⁻¹ ≤ (1 / 2) * u⁻¹ ^ 3 * v⁻¹ ^ 2 := by
  have hv : 0 < v := by linarith
  have hsum_u : Summable (fun j : ℕ => (u + (j : ℝ))⁻¹ ^ 3) := summable_cube_shift u hu
  have hmaj : Summable (fun j : ℕ => v⁻¹ ^ 3 * (u + (j : ℝ))⁻¹ ^ 3) := hsum_u.mul_left _
  have hpoint : ∀ j : ℕ, (((u + (j : ℝ)) * (v + (j : ℝ))) ^ 3)⁻¹ ≤
      v⁻¹ ^ 3 * (u + (j : ℝ))⁻¹ ^ 3 := by
    intro j
    have h1 : 0 < u + (j : ℝ) := by positivity
    have h2 : 0 < v + (j : ℝ) := by positivity
    have hstep : (v + (j : ℝ))⁻¹ ^ 3 ≤ (v ^ 3)⁻¹ := by
      rw [inv_pow]
      apply inv_anti₀ (by positivity)
      exact pow_le_pow_left₀ (le_of_lt hv) (by linarith) 3
    have heq1 : (((u + (j : ℝ)) * (v + (j : ℝ))) ^ 3)⁻¹ = (u + (j : ℝ))⁻¹ ^ 3 * (v + (j : ℝ))⁻¹ ^ 3 := by
      rw [mul_pow, mul_inv, inv_pow, inv_pow]
    have heq2 : v⁻¹ ^ 3 * (u + (j : ℝ))⁻¹ ^ 3 = (u + (j : ℝ))⁻¹ ^ 3 * (v ^ 3)⁻¹ := by
      rw [inv_pow]; ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_left hstep (by positivity)
  have hsum_l : Summable (fun j : ℕ => (((u + (j : ℝ)) * (v + (j : ℝ))) ^ 3)⁻¹) :=
    Summable.of_nonneg_of_le (fun j => by positivity) hpoint hmaj
  have h1 : ∑' j : ℕ, (((u + (j : ℝ)) * (v + (j : ℝ))) ^ 3)⁻¹ ≤
      ∑' j : ℕ, v⁻¹ ^ 3 * (u + (j : ℝ))⁻¹ ^ 3 :=
    Summable.tsum_le_tsum hpoint hsum_l hmaj
  have h2 : ∑' j : ℕ, v⁻¹ ^ 3 * (u + (j : ℝ))⁻¹ ^ 3 = v⁻¹ ^ 3 * ∑' j : ℕ, (u + (j : ℝ))⁻¹ ^ 3 :=
    tsum_mul_left
  rw [h2] at h1
  have h3 : ∑' j : ℕ, (u + (j : ℝ))⁻¹ ^ 3 ≤ u⁻¹ ^ 3 + (1 / 2) * u⁻¹ ^ 2 := tsum_cube_le u hu
  have h4 : v⁻¹ ^ 3 * ∑' j : ℕ, (u + (j : ℝ))⁻¹ ^ 3 ≤ v⁻¹ ^ 3 * (u⁻¹ ^ 3 + (1 / 2) * u⁻¹ ^ 2) := by
    apply mul_le_mul_of_nonneg_left h3 (by positivity)
  refine le_trans h1 (le_trans h4 ?_)
  rw [← sub_nonneg]
  have key : (1 / 2) * u⁻¹ ^ 3 * v⁻¹ ^ 2 - v⁻¹ ^ 3 * (u⁻¹ ^ 3 + (1 / 2) * u⁻¹ ^ 2)
      = (v - u - 2) / (2 * u ^ 3 * v ^ 3) := by
    field_simp
    ring
  rw [key]
  have : (0:ℝ) ≤ v - u - 2 := by linarith
  positivity

/-! ## Parametrising the strict subcone by `ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ)` -/

/-- Index type: the axis `n₀ = 0`, the positive rows, and the negative rows. -/
abbrev Idx := ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ))

/-- Decoding an index to a lattice point. -/
noncomputable def dec (k : ℝ) : Idx → ℤ × ℤ
  | Sum.inl j => ((j : ℤ) + 1, 0)
  | Sum.inr (Sum.inl (p, j)) =>
      (⌊k * (((p + 1 : ℕ)) : ℝ)⌋ + 1 + (j : ℤ), (p : ℤ) + 1)
  | Sum.inr (Sum.inr (p, j)) =>
      (⌊k * (((p + 1 : ℕ)) : ℝ)⌋ + 1 + (j : ℤ), -((p : ℤ) + 1))

/-- Encoding a lattice point of the subcone. -/
noncomputable def enc (k : ℝ) (n : ℤ × ℤ) : Idx :=
  if n.2 = 0 then Sum.inl (n.1 - 1).toNat
  else if 0 < n.2 then
    Sum.inr (Sum.inl ((n.2 - 1).toNat, (n.1 - ⌊k * (n.2 : ℝ)⌋ - 1).toNat))
  else
    Sum.inr (Sum.inr (((-n.2) - 1).toNat, (n.1 - ⌊k * ((-n.2 : ℤ) : ℝ)⌋ - 1).toNat))

lemma floor_lt_of_cone {k : ℝ} {n : ℤ × ℤ} (hn : n ∈ cone k) :
    ⌊k * |(n.2 : ℝ)|⌋ < n.1 := by
  have hcone : k * |(n.2 : ℝ)| < (n.1 : ℝ) := hn
  have h1 : (⌊k * |(n.2 : ℝ)|⌋ : ℝ) ≤ k * |(n.2 : ℝ)| := Int.floor_le _
  have h2 : (⌊k * |(n.2 : ℝ)|⌋ : ℝ) < (n.1 : ℝ) := lt_of_le_of_lt h1 hcone
  exact_mod_cast h2

lemma int_toNat_cast {a : ℤ} (ha : 0 ≤ a) : (((a.toNat : ℕ)) : ℝ) = (a : ℝ) := by
  have hA : ((a.toNat : ℤ)) = a := Int.toNat_of_nonneg ha
  exact_mod_cast hA

lemma int_toNat_cast_add_one {a : ℤ} (ha : 0 ≤ a) :
    (((a.toNat : ℕ)) : ℝ) + 1 = (a : ℝ) + 1 := by
  rw [int_toNat_cast ha]

lemma int_toNat_add_one_cast {a : ℤ} (ha : 0 ≤ a) : (((a.toNat + 1 : ℕ)) : ℝ) = (a : ℝ) + 1 := by
  push_cast
  exact int_toNat_cast_add_one ha

lemma dec_enc {k : ℝ} (hk : 0 ≤ k) {n : ℤ × ℤ} (hn : n ∈ cone k) :
    dec k (enc k n) = n := by
  have hcone : k * |(n.2 : ℝ)| < (n.1 : ℝ) := hn
  have h1pos : (0:ℤ) < n.1 := by
    have hk0 : (0:ℝ) ≤ k * |(n.2 : ℝ)| := by
      have := abs_nonneg (n.2 : ℝ); positivity
    have : (0:ℝ) < (n.1 : ℝ) := lt_of_le_of_lt hk0 hcone
    exact_mod_cast this
  have hfl := floor_lt_of_cone hn
  by_cases h0 : n.2 = 0
  · have habs : |(n.2 : ℝ)| = 0 := by simp [h0]
    rw [habs, mul_zero] at hfl
    have hsub : (0:ℤ) ≤ n.1 - 1 := by omega
    simp only [enc, if_pos h0, dec]
    push_cast
    rw [Int.toNat_of_nonneg hsub]
    apply Prod.ext <;> (dsimp; omega)
  · by_cases hpos : 0 < n.2
    · have habs : |(n.2 : ℝ)| = (n.2 : ℝ) := abs_of_pos (by exact_mod_cast hpos)
      rw [habs] at hfl hcone
      have hsub2 : (0:ℤ) ≤ n.2 - 1 := by omega
      have hsub4 : (0:ℤ) ≤ n.1 - ⌊k * (n.2 : ℝ)⌋ - 1 := by omega
      simp only [enc, if_neg h0, if_pos hpos, dec, Nat.cast_add, Nat.cast_one]
      rw [Int.toNat_of_nonneg hsub2, Int.toNat_of_nonneg hsub4]
      rw [int_toNat_cast (a := n.2 - 1) hsub2]
      have harg : ((n.2 - 1 : ℤ) : ℝ) + 1 = (n.2 : ℝ) := by push_cast; ring
      rw [harg]
      apply Prod.ext
      · dsimp; ring
      · dsimp; ring
    · have hneg : n.2 < 0 := by omega
      have habs : |(n.2 : ℝ)| = ((-n.2 : ℤ) : ℝ) := by
        rw [abs_of_neg (by exact_mod_cast hneg)]
        simp
      rw [habs] at hfl hcone
      have hsub3 : (0:ℤ) ≤ (-n.2) - 1 := by omega
      have hsub4 : (0:ℤ) ≤ n.1 - ⌊k * ((-n.2 : ℤ) : ℝ)⌋ - 1 := by omega
      have hnpos : ¬ ((0:ℤ) < n.2) := by omega
      have hcast : (((-n.2 : ℤ)) : ℝ) = -(n.2 : ℝ) := by push_cast; ring
      have hsub4' : (0:ℤ) ≤ n.1 - ⌊k * (-(n.2 : ℝ))⌋ - 1 := by
        rwa [hcast] at hsub4
      simp only [enc, if_neg h0, if_neg hnpos, dec, Nat.cast_add, Nat.cast_one]
      rw [hcast, Int.toNat_of_nonneg hsub3, Int.toNat_of_nonneg hsub4']
      rw [int_toNat_cast (a := -n.2 - 1) hsub3]
      have harg : (((-n.2 - 1 : ℤ)) : ℝ) + 1 = (-(n.2 : ℝ)) := by push_cast; ring
      rw [harg]
      apply Prod.ext
      · dsimp; ring
      · dsimp; ring

/-! ## The majorant on `Idx` -/

/-- The majorant: on the axis `((j+1)^{-6})`, on each row `((u_p + j)(v_p + j))^{-3}`. -/
noncomputable def major (r k : ℝ) : Idx → ℝ
  | Sum.inl j => (((j : ℝ) + 1) ^ 6)⁻¹
  | Sum.inr (Sum.inl (p, j)) =>
      ((((k - r) * ((p : ℝ) + 1) + (j : ℝ)) * ((k + r) * ((p : ℝ) + 1) + (j : ℝ))) ^ 3)⁻¹
  | Sum.inr (Sum.inr (p, j)) =>
      ((((k - r) * ((p : ℝ) + 1) + (j : ℝ)) * ((k + r) * ((p : ℝ) + 1) + (j : ℝ))) ^ 3)⁻¹

lemma inv_cube_mul_le {a A b B : ℝ} (ha : 0 < a) (hAa : A ≤ a) (hA : 0 < A) (hb : 0 < b)
    (hBb : B ≤ b) (hB : 0 < B) :
    |((a * b) ^ 3)⁻¹| ≤ ((A * B) ^ 3)⁻¹ := by
  have hle : A * B ≤ a * b := mul_le_mul hAa hBb (le_of_lt hB) (le_of_lt ha)
  have hpos : 0 < a * b := mul_pos ha hb
  rw [abs_of_pos (inv_pos.mpr (pow_pos hpos 3))]
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_left₀ (by positivity) hle 3

/-- Pointwise bound of a row point: with `L = (p:ℤ)+1 > 0`, `m = ⌊kL⌋ + 1 + j`,
one has `|Q_r(m,L)^{-3}| ≤ ((k-r)L + j)((k+r)L + j))^{-3}`. -/
lemma row_pointwise (r k : ℝ) (hr : 0 ≤ r) (hkr : r < k) (p j : ℕ) :
    |(Q r (⌊k * (((p : ℤ) : ℝ) + 1)⌋ + 1 + (j : ℤ), (p : ℤ) + 1) ^ 3)⁻¹| ≤
      ((((k - r) * ((p : ℝ) + 1) + (j : ℝ)) * ((k + r) * ((p : ℝ) + 1) + (j : ℝ))) ^ 3)⁻¹ := by
  set L : ℝ := ((p : ℤ) : ℝ) + 1 with hL
  have hpc : ((p : ℝ) + 1) = L := by rw [hL]; push_cast; ring
  have hLpos : 0 < L := by rw [hL]; push_cast; positivity
  set m : ℝ := ((⌊k * L⌋ : ℤ) : ℝ) + 1 + (j : ℝ) with hm
  have hmm : (((⌊k * L⌋ + 1 + (j : ℤ) : ℤ)) : ℝ) = m := by rw [hm]; push_cast; ring
  have hll : ((((p : ℤ) + 1 : ℤ)) : ℝ) = L := by rw [hL]; push_cast; ring
  have hfl : k * L < ((⌊k * L⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have hj : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
  have hA : (k - r) * L + (j:ℝ) ≤ m - r * L := by
    rw [hm]; nlinarith
  have hB : (k + r) * L + (j:ℝ) ≤ m + r * L := by
    rw [hm]; nlinarith
  have ha : 0 < m - r * L := by
    have h1 : 0 < (k - r) * L := mul_pos (by linarith) hLpos
    linarith
  have hb : 0 < m + r * L := by
    have h1 : 0 < (k + r) * L := mul_pos (by linarith) hLpos
    linarith
  have hQ : Q r (⌊k * L⌋ + 1 + (j : ℤ), (p : ℤ) + 1) = (m - r*L) * (m + r*L) := by
    rw [Q, hmm, hll]; ring
  have hApos : 0 < (k - r) * L + (j:ℝ) := by
    have h1 : 0 < (k - r) * L := mul_pos (by linarith) hLpos
    linarith
  have hBpos : 0 < (k + r) * L + (j:ℝ) := by
    have h1 : 0 < (k + r) * L := mul_pos (by linarith) hLpos
    linarith
  have hmain := inv_cube_mul_le ha hA hApos hb hB hBpos
  rw [← hQ] at hmain
  rw [hpc]
  exact hmain

/-- Pointwise bound of the majorant along the code of a cone point. -/
lemma abs_Q_dec_le_major (r k : ℝ) (hr : 0 ≤ r) (hkr : r < k) (c : Idx) :
    |(Q r (dec k c) ^ 3)⁻¹| ≤ major r k c := by
  match c with
  | Sum.inl j =>
      have hQ : Q r (dec k (Sum.inl j)) = ((j : ℝ) + 1) ^ 2 := by
        simp only [dec, Q]
        push_cast
        ring
      rw [hQ]
      have hpos : 0 < (((j : ℝ) + 1) ^ 2) := by positivity
      rw [abs_of_pos (inv_pos.mpr (pow_pos hpos 3))]
      have hc : ((((j : ℝ) + 1) ^ 2) ^ 3) = ((j : ℝ) + 1) ^ 6 := by ring
      simp only [major]
      rw [hc]
  | Sum.inr (Sum.inl (p, j)) =>
      have hp : (((p + 1 : ℕ)) : ℝ) = ((p : ℤ) : ℝ) + 1 := by push_cast; ring
      simp only [dec, major]
      rw [hp]
      exact row_pointwise r k hr hkr p j
  | Sum.inr (Sum.inr (p, j)) =>
      have hp : (((p + 1 : ℕ)) : ℝ) = ((p : ℤ) : ℝ) + 1 := by push_cast; ring
      have hQ : Q r (⌊k * (((p + 1 : ℕ)) : ℝ)⌋ + 1 + (j : ℤ), -((p : ℤ) + 1)) =
          Q r (⌊k * (((p + 1 : ℕ)) : ℝ)⌋ + 1 + (j : ℤ), (p : ℤ) + 1) := by
        simp only [Q]
        push_cast
        ring
      simp only [dec, major]
      rw [hQ, hp]
      exact row_pointwise r k hr hkr p j

lemma abs_Q_inv_le_major (r k : ℝ) (hk : 0 ≤ k) (hr : 0 ≤ r) (hkr : r < k) {n : ℤ × ℤ}
    (hn : n ∈ cone k) :
    |(Q r n ^ 3)⁻¹| ≤ major r k (enc k n) := by
  conv_lhs => rw [← dec_enc hk hn]
  exact abs_Q_dec_le_major r k hr hkr (enc k n)
