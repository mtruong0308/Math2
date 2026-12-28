# Direction report — m1 (Poisson identity and Gaussian sums, paper §2.3)

**Files.** `PoissonKK.lean` (Proposition 2.7 and Gaussian-lattice corollaries),
`KKGaussianIntegral.lean` (the Gaussian proper-time integral used in the proof of
Theorem 2.8), `axioms_poisson.txt`, `axioms_gaussian.txt` (verbatim `#print axioms`
output). All files compile standalone with `lean` and contain no `sorry`,
`admit`, `native_decide` or `axiom`.

**Rebuild.**
```bash
cd .ultramath/smxvng0hs/m1
LEAN_PATH="$PWD:$LEAN_PATH" lean PoissonKK.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean KKGaussianIntegral.lean
```
(No local imports are used; `lean PoissonKK.lean` also works directly once the
directory is on `LEAN_PATH`.)

## 1. Main statement: Proposition 2.7 of the paper / Proposition 3.1 of the note

`KKPoisson.poisson_gaussian_fin`:

```lean
theorem poisson_gaussian_fin (n : ℕ) (s : ℝ) (hs : 0 < s) (L : Fin n → ℝ)
    (hL : ∀ a, 0 < L a) :
    (∑' k : Fin n → ℤ, Real.exp (-s * ∑ a : Fin n, (2 * Real.pi * (k a : ℝ) / L a) ^ 2))
      = (∏ a, L a) / (4 * Real.pi * s) ^ ((n : ℝ) / 2) *
        (∑' w : Fin n → ℤ, Real.exp (-∑ a : Fin n, (w a : ℝ) ^ 2 * (L a) ^ 2 / (4 * s)))
```

This is exactly, with `∑_{k ∈ ℤⁿ}` represented by `∑' k : Fin n → ℤ` and
`V_n = ∏ a, L a`:

$$
\sum_{k\in\mathbb Z^n}e^{-s\sum_a(2\pi k_a/L_a)^2}
=\frac{V_n}{(4\pi s)^{n/2}}\sum_{w\in\mathbb Z^n}e^{-\sum_a w_a^2L_a^2/(4s)}.
$$

The paper states `n ≥ 1`; the Lean theorem holds for every `n : ℕ` (including `n = 0`).

### Associated proved facts

* `KKPoisson.poisson_gaussian_fin_aux` — simultaneous induction proving summability of
  both Gaussian sums and the identity:
  `Summable (k ↦ exp (-s ∑ a, (2π k_a / L_a)^2))`, `Summable (w ↦ exp (-∑ a, w_a^2 L_a^2 / (4s)))`,
  and the identity.
* `KKPoisson.poisson_gaussian_one` — the `n = 1` case with `ℤ` indexing:
  ```lean
  (∑' k : ℤ, Real.exp (-s * (2 * Real.pi * (k : ℝ) / L) ^ 2))
    = L / (4 * Real.pi * s) ^ (1 / 2 : ℝ) *
      (∑' w : ℤ, Real.exp (-(w : ℝ) ^ 2 * L ^ 2 / (4 * s)))
  ```
* `KKPoisson.poisson_gaussian_one_sqrt` — the same identity in the
  `L / (2 * Real.sqrt (π * s))` normalisation of the note's proof (from
  `∏_a L_a/(2√(πs))`).
* `KKPoisson.poisson_gaussian_two` — explicit `n = 2` form with a pair of circles,
  summed over `ℤ × ℤ`:
  ```lean
  (∑' k : ℤ × ℤ, Real.exp (-s * ((2 * Real.pi * (k.1 : ℝ) / L₁) ^ 2 +
      (2 * Real.pi * (k.2 : ℝ) / L₂) ^ 2)))
    = L₁ * L₂ / (4 * Real.pi * s) *
      (∑' w : ℤ × ℤ, Real.exp (-((w.1 : ℝ) ^ 2 * L₁ ^ 2 +
        (w.2 : ℝ) ^ 2 * L₂ ^ 2) / (4 * s)))
  ```
* `KKPoisson.poisson_gaussian_uniform` — the equal-length case `L_a = L`:
  ```lean
  (∑' k : Fin n → ℤ, Real.exp (-s * ∑ a : Fin n, (2 * Real.pi * (k a : ℝ) / L) ^ 2))
    = L ^ n / (4 * Real.pi * s) ^ ((n : ℝ) / 2) *
      (∑' w : Fin n → ℤ, Real.exp (-(L ^ 2 / (4 * s)) * ∑ a : Fin n, (w a : ℝ) ^ 2))
  ```
* `KKPoisson.theta_transform_fin` — the self-dual `n`-dimensional theta
  transformation (all `L_a = 1`, `s = t/(4π)`):
  ```lean
  (∑' k : Fin n → ℤ, Real.exp (-Real.pi * t * ∑ a : Fin n, (k a : ℝ) ^ 2))
    = t ^ (-(n : ℝ) / 2) *
      (∑' w : Fin n → ℤ, Real.exp (-Real.pi / t * ∑ a : Fin n, (w a : ℝ) ^ 2))
  ```
* `KKPoisson.one_loop_poisson_step` — the Poisson step of the proof of Theorem 2.8:
  ```lean
  V * (4 * Real.pi * s) ^ (-(D - 1) / 2) *
      (∑' k : ℤ, Real.exp (-s * (2 * Real.pi * (k : ℝ) / L) ^ 2))
    = V * L * (4 * Real.pi * s) ^ (-D / 2) *
      (∑' w : ℤ, Real.exp (-(w : ℝ) ^ 2 * L ^ 2 / (4 * s)))
  ```
  with `hs : 0 < s`, `hL : 0 < L`.
* `KKPoisson.summable_exp_neg_sq_int` — summability of `k ↦ exp (-c k²)` on `ℤ`
  for `c > 0`.
* `KKPoisson.tsum_fin_succ_factor` — splitting a factorised sum over
  `Fin (n+1) → ℤ` into a product of a sum over `ℤ` and a sum over `Fin n → ℤ`.

## 2. Gaussian proper-time integral (proof of Theorem 2.8)

In `KKGaussianIntegral.lean`:

* `KKGaussianIntegral.integral_mellin_gaussian` — for `D > 0`, `w ≠ 0`, `L > 0`:
  ```lean
  ∫ s in Ioi (0 : ℝ), s ^ (-D / 2 - 1) * Real.exp (-w ^ 2 * L ^ 2 / (4 * s))
    = Real.Gamma (D / 2) * (4 / (w ^ 2 * L ^ 2)) ^ (D / 2)
  ```
* `KKGaussianIntegral.integral_mellin_gaussian'` — the `ds/s · s^{-D/2}` form:
  ```lean
  ∫ s in Ioi (0 : ℝ), s⁻¹ * s ^ (-D / 2) * Real.exp (-w ^ 2 * L ^ 2 / (4 * s))
    = Real.Gamma (D / 2) * (4 / (w ^ 2 * L ^ 2)) ^ (D / 2)
  ```
  which is the identity displayed in the note's proof of Theorem 3.2:
  $\int_0^\infty \frac{ds}{s} s^{-D/2}e^{-w^2L^2/(4s)}
   =\Gamma(D/2)(4/(w^2L^2))^{D/2}$.
* `KKGaussianIntegral.integral_rpow_neg_exp_neg_div` — for `ν > 0`, `a > 0`,
  `∫ s in Ioi 0, s ^ (-ν - 1) * exp (-a / s) = Γ(ν) * a ^ (-ν)`.
* `KKGaussianIntegral.integral_inv_power_exp_inv` — the `a = 1` case.

## 3. Proof outline

1. `Real.tsum_exp_neg_mul_int_sq` (Mathlib's 1-D Gaussian Poisson summation)
   gives `poisson_gaussian_one` after the substitution `a = 4πs/L²`.
2. The `n`-dimensional identity is proved by induction on `n`. The step splits
   `Fin (n+1) → ℤ ≃ ℤ × (Fin n → ℤ)` with `Fin.consEquiv`, factors the
   summand with `Fin.sum_univ_succ` and `Real.exp_add`, and applies
   `tsum_mul_tsum_of_summable_norm` (summability from
   `Summable.mul_of_nonneg` and `summable_exp_neg_sq_int`).
3. The Mellin identity is proved by the substitutions `y = 1/x`
   (`MeasureTheory.integral_comp_rpow_Ioi` at `p = -1`) and `s = a x`
   (`MeasureTheory.integral_comp_mul_left_Ioi`), with
   `Real.Gamma_eq_integral`.

## 4. Axiom transcript

```
'KKPoisson.poisson_gaussian_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKPoisson.poisson_gaussian_one_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKPoisson.poisson_gaussian_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKPoisson.poisson_gaussian_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKPoisson.theta_transform_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKPoisson.summable_exp_neg_sq_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKPoisson.tsum_fin_succ_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKPoisson.poisson_gaussian_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKPoisson.one_loop_poisson_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKGaussianIntegral.integral_inv_power_exp_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKGaussianIntegral.integral_rpow_neg_exp_neg_div' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKGaussianIntegral.integral_mellin_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKGaussianIntegral.integral_mellin_gaussian'' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All axiom sets are contained in `[propext, Classical.choice, Quot.sound]`.
