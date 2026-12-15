import Mathlib

/-!
# T3 — the multiples law behind `thm:q6`, and the `q = 3` ray average

The twisted-amplitude note (`results/tex/twisted.tex`) uses two elementary analytic facts:

* `thm:q6`: the class `(0,0) mod q` carries exactly `q⁻⁶` of the ladder weight. The proof is
  "`∑_{q ∣ m} m⁻⁶ = q⁻⁶ ζ(6)`": a lattice point of positive norm is uniquely `n = m d` with `d`
  primitive, the ladder of `md` has weight `m⁻⁶` times that of `d`, a primitive `d` is not
  `(0,0) mod q`, so `md ≡ (0,0) mod q` iff `q ∣ m`.
* `thm:fouratom`: the `1/64` atom is the even-ray mass `∑_{m even} m⁻⁶ = 2⁻⁶ ζ(6)`.

and, in the companion note (`results/tex/twisted-open.tex`, Remark after `thm:defect`), the
`q = 3` ray average of the twist `ε*(n) = 2·1_{3 ∣ n₄} − 1`:
`c = ζ(6)⁻¹ ∑_m m⁻⁶ ε(mx)` equals `1` when `3 ∣ x` and `−727/729` otherwise.

This file proves all of it over `ℝ` as an honest `tsum`:

* `summable_pow6_inv`, `tsum_pow6_inv_pos` : `∑_{m≥1} m⁻⁶` converges and is positive;
* `tsum_dvd_indicator` : the reindexing `∑_{q ∣ m} f m = ∑_j f (q j)` for **arbitrary** `f`
  (no summability hypothesis: `tsum` of a divergent series is `0` on both sides);
* `multiples_law` : `∑_{q ∣ m} m⁻⁶ = q⁻⁶ · ∑_m m⁻⁶` for every `q ≥ 1`;
* `multiples_law_pos` : the same with the paper's restriction `m ≥ 1` written out;
* `even_ray_law` : `q = 2`, i.e. `∑_{m even} m⁻⁶ = 2⁻⁶ ∑_m m⁻⁶ = (1/64) ∑_m m⁻⁶`;
* `ray_average`, `ray_average_normalised` : the `q = 3` ray average of `ε*`.

Everything is indexed by `ℕ`, where the `m = 0` term is `0` (`(0:ℝ)⁻⁶ = 0`), so the `ℕ`-sums are
literally the sums over `m ≥ 1`; `multiples_law_pos` and `ray_average_pos` display the `m ≥ 1`
form explicitly.
-/

namespace TwistedAmplitude

/-! ## 1. The `p`-series at `p = 6` -/

/-- `∑_{m ≥ 1} m⁻⁶` converges (Mathlib's `p`-series test at `p = 6`, in the exponent `-6` form). -/
theorem summable_pow6_inv : Summable (fun m : ℕ => (m : ℝ) ^ (-6 : ℤ)) := by
  have h : Summable (fun m : ℕ => ((m : ℝ) ^ 6)⁻¹) :=
    (Real.summable_nat_pow_inv (p := 6)).mpr (by norm_num)
  exact h.congr (fun m => by
    rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast])

/-- `∑_{m ≥ 1} m⁻⁶ ≥ 1`: the term `m = 1` already contributes `1`. -/
theorem one_le_tsum_pow6_inv : 1 ≤ ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) := by
  have h := Summable.sum_le_tsum (f := fun m : ℕ => (m : ℝ) ^ (-6 : ℤ)) {1}
    (fun i hi => by positivity) summable_pow6_inv
  simpa using h

theorem tsum_pow6_inv_pos : (0 : ℝ) < ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) :=
  lt_of_lt_of_le one_pos one_le_tsum_pow6_inv

theorem tsum_pow6_inv_ne_zero : (∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ)) ≠ 0 :=
  ne_of_gt tsum_pow6_inv_pos

/-- A `ℕ`-sum restricted to `m ≥ 1` is the unrestricted `ℕ`-sum when the `m = 0` term vanishes. -/
theorem tsum_eq_tsum_of_zero_eq_zero {f : ℕ → ℝ} (h0 : f 0 = 0) :
    (∑' m : ℕ, if 1 ≤ m then f m else 0) = ∑' m : ℕ, f m := by
  refine tsum_congr (fun m => ?_)
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; rw [if_neg (by norm_num : ¬ (1 : ℕ) ≤ 0), h0]
  · exact if_pos hm

/-! ## 2. The divisibility reindexing, for an arbitrary summand -/

/-- `ℕ ≃ {m | q ∣ m}`, `j ↦ q * j`, for `q > 0`. -/
def dvdEquiv (q : ℕ) (hq : 0 < q) : ℕ ≃ ↥{m : ℕ | q ∣ m} where
  toFun j := ⟨q * j, dvd_mul_right q j⟩
  invFun m := m.1 / q
  left_inv j := by
    show q * j / q = j
    exact Nat.mul_div_cancel_left j hq
  right_inv m := by
    apply Subtype.ext
    show q * (m.1 / q) = m.1
    exact Nat.mul_div_cancel' m.2

/-- **The divisibility reindexing.** For `q > 0` and any `f : ℕ → ℝ`,
`∑_{m : q ∣ m} f m = ∑_j f (q * j)`. No summability hypothesis is needed: both sides are `0`
when the series diverges, and `j ↦ q * j` is a bijection onto the multiples of `q`. -/
theorem tsum_dvd_indicator (q : ℕ) (hq : 0 < q) (f : ℕ → ℝ) :
    (∑' m : ℕ, if q ∣ m then f m else 0) = ∑' j : ℕ, f (q * j) := by
  have hset : (∑' m : ℕ, if q ∣ m then f m else 0)
      = ∑' m : ↥{m : ℕ | q ∣ m}, f (m : ℕ) := by
    rw [tsum_subtype (s := {m : ℕ | q ∣ m}) (f := f)]
    exact tsum_congr (fun m => by simp [Set.indicator_apply])
  rw [hset, ← Equiv.tsum_eq (dvdEquiv q hq) (fun b => f (b : ℕ))]
  exact tsum_congr (fun j => rfl)

/-! ## 3. The multiples law `∑_{q ∣ m} m⁻⁶ = q⁻⁶ ζ(6)` -/

/-- **The multiples law of `thm:q6`.** For every `q ≥ 1`,
`∑_{m : q ∣ m} m⁻⁶ = q⁻⁶ · ∑_{m ≥ 1} m⁻⁶` over `ℝ`. -/
theorem multiples_law (q : ℕ) (hq : 0 < q) :
    (∑' m : ℕ, if q ∣ m then (m : ℝ) ^ (-6 : ℤ) else 0)
      = (q : ℝ) ^ (-6 : ℤ) * ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) := by
  rw [tsum_dvd_indicator q hq]
  have hpoint : ∀ j : ℕ,
      ((q * j : ℕ) : ℝ) ^ (-6 : ℤ) = (q : ℝ) ^ (-6 : ℤ) * ((j : ℝ) ^ (-6 : ℤ)) := by
    intro j
    rw [Nat.cast_mul, mul_zpow]
  calc (∑' j : ℕ, ((q * j : ℕ) : ℝ) ^ (-6 : ℤ))
      = ∑' j : ℕ, (q : ℝ) ^ (-6 : ℤ) * ((j : ℝ) ^ (-6 : ℤ)) := tsum_congr hpoint
    _ = (q : ℝ) ^ (-6 : ℤ) * ∑' j : ℕ, ((j : ℝ) ^ (-6 : ℤ)) := tsum_mul_left

/-- **The multiples law, with the paper's restriction `m ≥ 1` written out.** -/
theorem multiples_law_pos (q : ℕ) (hq : 0 < q) :
    (∑' m : ℕ, if 1 ≤ m ∧ q ∣ m then (m : ℝ) ^ (-6 : ℤ) else 0)
      = (q : ℝ) ^ (-6 : ℤ) * ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) := by
  rw [← multiples_law q hq]
  refine tsum_congr (fun m => ?_)
  by_cases h1 : 1 ≤ m
  · by_cases h2 : q ∣ m
    · rw [if_pos ⟨h1, h2⟩, if_pos h2]
    · rw [if_neg (fun h => h2 h.2), if_neg h2]
  · rw [if_neg (fun h => h1 h.1)]
    rcases Nat.eq_zero_of_not_pos h1 with rfl
    simp

/-- **The even-ray mass of `thm:fouratom`**: `∑_{m even} m⁻⁶ = 2⁻⁶ ζ(6) = (1/64) ζ(6)`. -/
theorem even_ray_law :
    (∑' m : ℕ, if 2 ∣ m then (m : ℝ) ^ (-6 : ℤ) else 0)
      = (1 / 64) * ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) := by
  rw [multiples_law 2 (by norm_num)]
  norm_num

/-- The even-ray mass in the form `2⁻⁶` (this is the `q = 2` case of `multiples_law`). -/
theorem even_ray_law_pow :
    (∑' m : ℕ, if 2 ∣ m then (m : ℝ) ^ (-6 : ℤ) else 0)
      = (2 : ℝ) ^ (-6 : ℤ) * ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) :=
  multiples_law 2 (by norm_num)

/-- The even-ray mass over `m ≥ 1`, the way the note phrases it. -/
theorem even_ray_law_pos :
    (∑' m : ℕ, if 1 ≤ m ∧ 2 ∣ m then (m : ℝ) ^ (-6 : ℤ) else 0)
      = (1 / 64) * ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) := by
  rw [multiples_law_pos 2 (by norm_num)]
  norm_num

/-! ## 4. The `q = 3` ray average of the twist `ε*(n) = 2·1_{3 ∣ n₄} − 1` -/

/-- The twist of the note, as a function of the fourth coordinate:
`ε*(n) = 2·1_{3 ∣ n₄} − 1`. It is even in `n₄`, so reading it on `x = |n₄| : ℕ` loses nothing. -/
def twist (x : ℕ) : ℝ := 2 * (if 3 ∣ x then (1 : ℝ) else 0) - 1

theorem twist_of_dvd {x : ℕ} (h : 3 ∣ x) : twist x = 1 := by
  rw [twist, if_pos h]; norm_num

theorem twist_of_not_dvd {x : ℕ} (h : ¬ 3 ∣ x) : twist x = -1 := by
  rw [twist, if_neg h]; norm_num

/-- `−727/729` is `2·3⁻⁶ − 1`: the value the companion note records for `c` off the multiples
of `3`. -/
theorem two_mul_pow3_neg_six_sub_one : 2 * (3 : ℝ) ^ (-6 : ℤ) - 1 = -727 / 729 := by
  norm_num

/-- **The `q = 3` ray average.** For a ray through a direction whose fourth coordinate is `x > 0`,
the `m⁻⁶`-weighted sum of the twist is `1` if `3 ∣ x` and `2·3⁻⁶ − 1` if `3 ∤ x`, times `ζ(6)`. -/
theorem ray_average (x : ℕ) (_hx : 0 < x) :
    (∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) * twist (m * x))
      = (if 3 ∣ x then 1 else 2 * (3 : ℝ) ^ (-6 : ℤ) - 1)
        * ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) := by
  have hf : Summable (fun m : ℕ => (m : ℝ) ^ (-6 : ℤ)) := summable_pow6_inv
  have hg : Summable (fun m : ℕ => if 3 ∣ m then (m : ℝ) ^ (-6 : ℤ) else 0) :=
    Summable.of_nonneg_of_le (fun m => by positivity)
      (fun m => by split_ifs <;> simp) hf
  by_cases h3 : 3 ∣ x
  · -- every element of the ray is a multiple of `3`, so the twist is `1` all along it
    rw [if_pos h3]
    have hpt : ∀ m : ℕ, (m : ℝ) ^ (-6 : ℤ) * twist (m * x) = (m : ℝ) ^ (-6 : ℤ) := by
      intro m
      rw [twist_of_dvd (h3.mul_left m), mul_one]
    rw [tsum_congr hpt, one_mul]
  · -- off the multiples of `3`, `3 ∣ m * x ↔ 3 ∣ m`
    rw [if_neg h3]
    have hmul : ∀ m : ℕ, (3 ∣ m * x) ↔ (3 ∣ m) := by
      intro m
      rw [Nat.prime_three.dvd_mul, or_iff_left_iff_imp]
      exact fun h => absurd h h3
    have hpt : ∀ m : ℕ, (m : ℝ) ^ (-6 : ℤ) * twist (m * x)
        = 2 * (if 3 ∣ m then (m : ℝ) ^ (-6 : ℤ) else 0) - (m : ℝ) ^ (-6 : ℤ) := by
      intro m
      rw [twist, if_congr (hmul m) rfl rfl]
      by_cases hm : 3 ∣ m
      · rw [if_pos hm, if_pos hm]; ring
      · rw [if_neg hm, if_neg hm]; ring
    calc (∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) * twist (m * x))
        = ∑' m : ℕ, (2 * (if 3 ∣ m then (m : ℝ) ^ (-6 : ℤ) else 0)
            - (m : ℝ) ^ (-6 : ℤ)) := tsum_congr hpt
      _ = (∑' m : ℕ, 2 * (if 3 ∣ m then (m : ℝ) ^ (-6 : ℤ) else 0))
            - ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) :=
          Summable.tsum_sub (hg.mul_left 2) hf
      _ = 2 * (∑' m : ℕ, if 3 ∣ m then (m : ℝ) ^ (-6 : ℤ) else 0)
            - ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) := by rw [tsum_mul_left]
      _ = 2 * ((3 : ℝ) ^ (-6 : ℤ) * ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ))
            - ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) := by
          rw [multiples_law 3 (by norm_num)]; norm_num
      _ = (2 * (3 : ℝ) ^ (-6 : ℤ) - 1) * ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) := by ring

/-- **The normalised `q = 3` ray average**, i.e. the note's `c = ζ(6)⁻¹ ∑_m m⁻⁶ ε(mx)`:
it equals `1` when `3 ∣ x` and `−727/729` otherwise. -/
theorem ray_average_normalised (x : ℕ) (hx : 0 < x) :
    (∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) * twist (m * x))
        / (∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ))
      = if 3 ∣ x then 1 else -727 / 729 := by
  rw [ray_average x hx]
  by_cases h3 : 3 ∣ x
  · simp only [if_pos h3, one_mul]
    exact div_self tsum_pow6_inv_ne_zero
  · simp only [if_neg h3, two_mul_pow3_neg_six_sub_one]
    exact mul_div_cancel_right₀ _ tsum_pow6_inv_ne_zero

/-- The normalised `q = 3` ray average in the literal form `2·3⁻⁶ − 1` off the multiples of `3`. -/
theorem ray_average_normalised_pow (x : ℕ) (hx : 0 < x) :
    (∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) * twist (m * x))
        / (∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ))
      = if 3 ∣ x then 1 else 2 * (3 : ℝ) ^ (-6 : ℤ) - 1 := by
  rw [ray_average_normalised x hx]
  by_cases h3 : 3 ∣ x
  · rw [if_pos h3, if_pos h3]
  · rw [if_neg h3, if_neg h3]
    exact two_mul_pow3_neg_six_sub_one.symm

/-- The `m ≥ 1` form of the ray average, as in the note's `∑_m m⁻⁶ ε(m x)`. -/
theorem ray_average_pos (x : ℕ) (hx : 0 < x) :
    (∑' m : ℕ, if 1 ≤ m then (m : ℝ) ^ (-6 : ℤ) * twist (m * x) else 0)
      = (if 3 ∣ x then 1 else 2 * (3 : ℝ) ^ (-6 : ℤ) - 1)
        * ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) := by
  rw [← ray_average x hx]
  exact tsum_eq_tsum_of_zero_eq_zero (f := fun m => (m : ℝ) ^ (-6 : ℤ) * twist (m * x))
    (by simp [twist])

/-! ## 5. The twist on `ℤ²` and the ray average along a ray -/

/-- The twist of the note on `ℤ²`: `ε(n) = 2·1_{3 ∣ n₄} − 1`. It is `{±1}`-valued. -/
def twistZ (n : ℤ × ℤ) : ℝ := 2 * (if (3 : ℤ) ∣ n.1 then (1 : ℝ) else 0) - 1

theorem twistZ_val (n : ℤ × ℤ) : twistZ n = 1 ∨ twistZ n = -1 := by
  by_cases h : (3 : ℤ) ∣ n.1
  · left; rw [twistZ, if_pos h]; norm_num
  · right; rw [twistZ, if_neg h]; norm_num

/-- `ε(n)` depends on `n₄` only through `|n₄|`. -/
theorem twistZ_apply (n : ℤ × ℤ) : twistZ n = twist n.1.natAbs := by
  have h : ((3 : ℤ) ∣ n.1) ↔ (3 : ℕ) ∣ n.1.natAbs := by
    simpa using (Int.natCast_dvd (n := n.1) (m := 3))
  unfold twistZ twist
  by_cases hc : (3 : ℤ) ∣ n.1
  · rw [if_pos hc, if_pos (h.mp hc)]
  · rw [if_neg hc, if_neg (fun h' => hc (h.mpr h'))]

/-- The normalised ray average of a twist `w : ℤ² → ℝ` along the ray `{m·d : m ≥ 1}` through a
direction `d ∈ ℤ²`: `ζ(6)⁻¹ ∑_{m ≥ 1} m⁻⁶ w(m d)`. -/
noncomputable def rayAverage (w : ℤ × ℤ → ℝ) (d : ℤ × ℤ) : ℝ :=
  (∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) * w ((m : ℤ) * d.1, (m : ℤ) * d.2))
    / (∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ))

/-- **The `q = 3` ray average on `ℤ²`.** The normalised ray average of
`ε(n) = 2·1_{3 ∣ n₄} − 1` along the ray through `d`, with `d₄ ≠ 0`, is `1` when `3 ∣ d₄` and
`2·3⁻⁶ − 1 = −727/729` otherwise. -/
theorem rayAverage_twistZ (d : ℤ × ℤ) (hd : d.1 ≠ 0) :
    rayAverage twistZ d = if (3 : ℤ) ∣ d.1 then 1 else 2 * (3 : ℝ) ^ (-6 : ℤ) - 1 := by
  have hx : 0 < d.1.natAbs := Int.natAbs_pos.mpr hd
  have hsum : (∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) * twistZ ((m : ℤ) * d.1, (m : ℤ) * d.2))
      = ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) * twist (m * d.1.natAbs) := by
    refine tsum_congr (fun m => ?_)
    rw [twistZ_apply, Int.natAbs_mul, Int.natAbs_natCast]
  have h : ((3 : ℤ) ∣ d.1) ↔ (3 : ℕ) ∣ d.1.natAbs := by
    simpa using (Int.natCast_dvd (n := d.1) (m := 3))
  rw [rayAverage, hsum, ray_average_normalised_pow _ hx]
  by_cases hc : (3 : ℤ) ∣ d.1
  · rw [if_pos hc, if_pos (h.mp hc)]
  · rw [if_neg hc, if_neg (fun h' => hc (h.mpr h'))]

end TwistedAmplitude

/-! ## Statement audit -/

section Audit

open TwistedAmplitude

#check @TwistedAmplitude.summable_pow6_inv
#check @TwistedAmplitude.tsum_pow6_inv_pos
#check @TwistedAmplitude.tsum_dvd_indicator
#check @TwistedAmplitude.multiples_law
#check @TwistedAmplitude.multiples_law_pos
#check @TwistedAmplitude.even_ray_law
#check @TwistedAmplitude.even_ray_law_pow
#check @TwistedAmplitude.even_ray_law_pos
#check @TwistedAmplitude.ray_average
#check @TwistedAmplitude.ray_average_normalised
#check @TwistedAmplitude.ray_average_normalised_pow
#check @TwistedAmplitude.ray_average_pos
#check @TwistedAmplitude.twistZ
#check @TwistedAmplitude.twistZ_val
#check @TwistedAmplitude.rayAverage
#check @TwistedAmplitude.rayAverage_twistZ

#print axioms TwistedAmplitude.summable_pow6_inv
#print axioms TwistedAmplitude.tsum_pow6_inv_pos
#print axioms TwistedAmplitude.tsum_dvd_indicator
#print axioms TwistedAmplitude.multiples_law
#print axioms TwistedAmplitude.multiples_law_pos
#print axioms TwistedAmplitude.even_ray_law
#print axioms TwistedAmplitude.even_ray_law_pow
#print axioms TwistedAmplitude.even_ray_law_pos
#print axioms TwistedAmplitude.ray_average
#print axioms TwistedAmplitude.ray_average_normalised
#print axioms TwistedAmplitude.ray_average_normalised_pow
#print axioms TwistedAmplitude.ray_average_pos
#print axioms TwistedAmplitude.twistZ_val
#print axioms TwistedAmplitude.rayAverage_twistZ

end Audit
