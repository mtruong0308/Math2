# T3 report — the multiples law behind `thm:q6`, and the `q = 3` ray average

**Deliverable** `results/lean/twisted_T3.lean`
**Target** T3 (the multiples law that `thm:q6` rests on, over the reals as a `tsum`).

**Status: complete.** All three parts of T3 are formalised at the paper's strength, with no
weaker substitute, no `sorry`, no `admit`, and no new `axiom`.

## Verification

Run from the project root (Mathlib prebuilt, `LEAN_PATH` already set):

```
$ lean results/lean/twisted_T3.lean   # exit 0, ~2.7 s
```

`#print axioms` for every main theorem gives only `[propext, Classical.choice, Quot.sound]`
(see the `Audit` section at the end of the file; the full transcript of the run is reproduced in
`.ultramath/smxo2eb10/m4/check_from_root.txt`).

## What is proved, and where it is in the paper

Notation: `ζ₆ = ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ)`, the real series `∑_{m≥1} m⁻⁶` the note calls
`ζ(6)`.

| Paper | Lean name | Statement |
|---|---|---|
| `thm:q6` proof, the arithmetic step `∑_{q∣m} m⁻⁶ = q⁻⁶ ζ(6)` | `multiples_law` | `∀ q ≥ 1, (∑' m, if q ∣ m then (m:ℝ)⁻⁶ else 0) = (q:ℝ)⁻⁶ * ζ₆` |
| same, with the paper's `m ≥ 1` restriction written out | `multiples_law_pos` | `∑' m, (if 1 ≤ m ∧ q ∣ m then (m:ℝ)⁻⁶ else 0) = (q:ℝ)⁻⁶ * ζ₆` |
| `thm:fouratom`, the `1/64` atom: `∑_{m even} m⁻⁶ = 2⁻⁶ ζ(6)` | `even_ray_law_pow`, `even_ray_law`, `even_ray_law_pos` | `∑' m, (if 2 ∣ m then (m:ℝ)⁻⁶ else 0) = (2:ℝ)⁻⁶ * ζ₆ = (1/64) * ζ₆` |
| `q = 3` ray average of `ε*(n) = 2·1_{3∣n₄} − 1`: `1` if `3 ∣ x`, else `2·3⁻⁶ − 1` | `ray_average_normalised_pow` (and `ray_average_normalised` with `−727/729`) | `(∑' m, (m:ℝ)⁻⁶ * twist (m*x)) / ζ₆ = if 3 ∣ x then 1 else 2·3⁻⁶ − 1` for `x : ℕ`, `x > 0` |
| the un-normalised form | `ray_average` | `∑' m, (m:ℝ)⁻⁶ * twist (m*x) = (if 3 ∣ x then 1 else 2·3⁻⁶ − 1) * ζ₆` |
| the same for the twist on `ℤ²` along a ray | `rayAverage_twistZ` | for `d : ℤ × ℤ` with `d₁ ≠ 0`: `rayAverage twistZ d = if (3:ℤ) ∣ d₁ then 1 else 2·3⁻⁶ − 1` |
| the exact rational `−727/729` quoted in `twisted-open.tex` | `two_mul_pow3_neg_six_sub_one` | `2·3⁻⁶ − 1 = −727/729` |
| the twist is `{±1}`-valued | `twistZ_val` | `twistZ n = 1 ∨ twistZ n = -1` |

Supporting lemmas (reusable; see the board post):

* `summable_pow6_inv : Summable (fun m : ℕ => (m:ℝ)^(-6:ℤ))` (Mathlib `p`-series at `p = 6`);
* `tsum_pow6_inv_pos`, `tsum_pow6_inv_ne_zero`, `one_le_tsum_pow6_inv : 1 ≤ ζ₆`;
* `tsum_eq_tsum_of_zero_eq_zero : f 0 = 0 → ∑' m, (if 1 ≤ m then f m else 0) = ∑' m, f m`;
* **`tsum_dvd_indicator`** — the divisibility reindexing in its sharp form: for `q > 0` and an
  **arbitrary** `f : ℕ → ℝ`,
  `(∑' m : ℕ, if q ∣ m then f m else 0) = ∑' j : ℕ, f (q * j)`.
  No summability hypothesis is needed: `Equiv.tsum_eq` along the bijection
  `j ↦ q * j : ℕ ≃ {m // q ∣ m}` shows both sides are `0` when the series diverges;
  `dvdEquiv` is that equivalence.

## Proof structure

* `multiples_law`: `tsum_dvd_indicator` reindexes the sum over multiples of `q` as
  `∑_j (q j)⁻⁶`; `Nat.cast_mul` and `mul_zpow` rewrite each term as `q⁻⁶ · j⁻⁶`; `tsum_mul_left`
  pulls `q⁻⁶` out of the `tsum`. No absolute-convergence input is needed at this step.
* `even_ray_law`: the `q = 2` case, with `(2 : ℝ)^(-6 : ℤ) = 1/64` by `norm_num`.
* `ray_average`: split on `3 ∣ x`.
  - If `3 ∣ x`, then `3 ∣ m*x` for every `m`, `twist (m*x) = 1` identically on the ray, and the
    sum is `ζ₆`.
  - If `3 ∤ x`, then `3` is prime so `3 ∣ m*x ↔ 3 ∣ m` (`Nat.prime_three.dvd_mul`); the summand
    becomes `2·(if 3 ∣ m then m⁻⁶ else 0) − m⁻⁶`, whose `tsum` is
    `2·(3⁻⁶ ζ₆) − ζ₆ = (2·3⁻⁶ − 1) ζ₆` by `Summable.tsum_sub`, `tsum_mul_left` and `multiples_law`
    at `q = 3`.
  Dividing by `ζ₆` (which is `≠ 0` since `ζ₆ ≥ 1` from the `m = 1` term) gives the normalised
  identity; `2·3⁻⁶ − 1 = −727/729` is the value the companion note (`twisted-open.tex`, Remark
  after `thm:defect`) records for `c`.
* `rayAverage_twistZ`: `ε(n) = 2·1_{3∣n₄} − 1` is even in `n₄` and depends on `n₄` through
  `|n₄|` (`Int.natCast_dvd`), and `((m : ℤ) * d₁).natAbs = m * d₁.natAbs`
  (`Int.natAbs_mul`, `Int.natAbs_natCast`), so the `ℤ²` ray average is the `ℕ` ray average at
  `x = d₁.natAbs`; `d₁ ≠ 0` gives `x > 0`.

## Fidelity notes (no weakening)

1. **Indexing.** Every sum is indexed by `ℕ` with the `m = 0` term equal to `0`
   (`(0 : ℝ) ^ (-6 : ℤ) = 0`), so the `ℕ`-sums are literally the sums over `m ≥ 1` of the paper.
   The `m ≥ 1` wording is nevertheless displayed as its own theorem in each case
   (`multiples_law_pos`, `even_ray_law_pos`, `ray_average_pos`), and
   `tsum_eq_tsum_of_zero_eq_zero` is the general lemma that converts between the two.
2. **`ζ(6)`.** The note's `ζ(6)` is the real series `∑_{m≥1} m⁻⁶`, and that is exactly what the
   file uses; no identification with Mathlib's complex `riemannZeta 6` is needed or claimed.
3. **The twist.** `ε(n) = 2·1_{3∣n₄} − 1` is formalised on `ℤ²` as `twistZ`, is shown `{±1}`-valued
   (`twistZ_val`), and the ray average `rayAverage` is exactly `ζ(6)⁻¹ ∑_{m≥1} m⁻⁶ w(m·d)`. The
   `ℕ`-indexed version (`twist`, `ray_average…`) is the same function read on `|n₄|`.
4. **Scope.** `thm:q6` itself is a statement about ladder weights `w_O`; the ladder decomposition
   and the weight normalisation are other targets. What T3 asks for — and what is proved here — is
   the arithmetic input of its proof, `∑_{q∣m} m⁻⁶ = q⁻⁶ ζ(6)`, plus its `q = 2` (even-ray) and
   `q = 3` (ray-average) consequences.
