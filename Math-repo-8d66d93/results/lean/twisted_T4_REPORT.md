# T4 report — the `√2` arithmetic

**Deliverable** `results/lean/twisted_T4.lean` (byte-identical copy at
`results/lean/twisted_t4.lean`; working copy in `.ultramath/smxo2eb10/m3/twisted_t4.lean`).
**Target** T4 (the `√2` arithmetic: the Pell points `n_k = (P_k, Q_k)` with
`P_k + Q_k√2 = (3 + 2√2)^{k+1}`, `P_k² − 2Q_k² = 1`, the equal-weight reduced
directions `(3,1)`, `(5,3)` with `N_2 = 7`, and the block law for
`b_k = (−1)^{⌊log₂(k+1)⌋}`).

**Status: complete.** Everything listed in T4 is formalised at the paper's strength,
with no `sorry`, no `admit`, no new `axiom`, and no weaker substitute.

## Verification

Run from the project root (Mathlib prebuilt, `LEAN_PATH` already set):

```
$ lean results/lean/twisted_T4.lean     # exit 0, ~5 s warm, no warnings
```

The axiom audit is the `#print axioms` block at the end of the file; every entry is
one of `[propext]`, `[propext, Quot.sound]`, `[propext, Classical.choice, Quot.sound]`.
Nothing else is used.

## What is proved

All in `namespace TwistedSqrt2`, file `results/lean/twisted_T4.lean`.

### 1. The Pell points `n_k = (P_k, Q_k)`

`3 + 2√2` is represented as `u : ℤ√(2) := ⟨3, 2⟩` in Mathlib's `Zsqrtd 2 = ℤ[√2]`, and

```lean
def P (k : ℕ) : ℤ := (u ^ (k + 1)).re
def Q (k : ℕ) : ℤ := (u ^ (k + 1)).im
```

so `P_k + Q_k√2` *is* `(3 + 2√2)^{k+1}` in `ℤ[√2]` by construction.

| Lean name | Statement |
|---|---|
| `norm_u` | `Zsqrtd.norm u = 1` (`9 − 2·4 = 1`) |
| `P_zero`, `Q_zero`, `P_one`, `Q_one` | `P 0 = 3`, `Q 0 = 2`, `P 1 = 17`, `Q 1 = 12` |
| `u_mul` | `u * ⟨a,b⟩ = ⟨3a+4b, 2a+3b⟩` |
| `P_succ`, `Q_succ` | `P (k+1) = 3 * P k + 4 * Q k`, `Q (k+1) = 2 * P k + 3 * Q k` |
| `P_pos_and_Q_pos` | `0 < P k ∧ 0 < Q k` |
| **`pell`** | **`P k ^ 2 - 2 * Q k ^ 2 = 1`** for every `k : ℕ` |
| `N2_pell` | `N2 (P k) (Q k) = 1` |

`pell` is *not* proved by an induction on the recursion: it comes from multiplicativity
of the norm, `Zsqrtd.norm_pow` + `norm_u`, i.e. from `N(3 + 2√2) = 1` and
`N(z^n) = N(z)^n`, then reading off `Zsqrtd.norm_def`
(`re * re − 2 * im * im = 1`). Target T4 asks for `P_k^2 − 2Q_k^2 = 1` for every
`k ≥ 0`; that is `pell`.

### 2. The defining real identity

`real_form` states exactly the paper's definition, over `ℝ`:

```lean
theorem real_form (k : ℕ) :
    (P k : ℝ) + (Q k : ℝ) * Real.sqrt 2 = (3 + 2 * Real.sqrt 2) ^ (k + 1)
```

Proved by exhibiting the ring homomorphism `toRealHom : ℤ√(2) →+* ℝ`,
`a + b√2 ↦ a + b√2` (`toReal_mul` uses `Real.sqrt 2 ^ 2 = 2`, `sqrt2_sq`) and applying
`map_pow`. `real_rec` records the recursion in the form the note uses,
`P_{k+1} + Q_{k+1}√2 = (P_k + Q_k√2)(3 + 2√2)`.

### 3. The two equal-weight reduced directions

```lean
def N2 (x y : ℤ) : ℤ := x ^ 2 - 2 * y ^ 2

theorem N2_three_one  : N2 3 1 = 7      -- (3,1)
theorem N2_five_three : N2 5 3 = 7      -- (5,3)
theorem weight_three_one_eq_weight_five_three :
    ((N2 3 1 : ℤ) : ℝ) ^ (-3 : ℤ) = ((N2 5 3 : ℤ) : ℝ) ^ (-3 : ℤ)
```

"The same invariant `7` and hence the same weight": the weight attached to a reduced
direction in the note's jump formula `J_O = 2ζ(6) N_O^{-3}` is `N_O^{-3}`, and
`weight_three_one_eq_weight_five_three` is precisely that equality of weights. `N2` is
the paper's `N_2(x,y) = x² − 2y²`.

### 4. The block law for `b_k = (−1)^{⌊log₂(k+1)⌋}`

This is what the proof of Theorem `thm:false` uses ("the block means of `b` have
`liminf −1/3` and `limsup +1/3`"). The floor of the real base-2 log is `Nat.log2`:

```lean
theorem nat_log2_eq_floor_logb (n : ℕ) : (Nat.log2 n : ℝ) = ⌊Real.logb 2 (n : ℝ)⌋
def b (k : ℕ) : ℤ := (-1 : ℤ) ^ (Nat.log2 (k + 1))
```

Block structure and exact sums (all in `ℤ`, no asymptotics):

| Lean name | Statement |
|---|---|
| `b_eq_pm_one` | `b k = 1 ∨ b k = -1` (`ε` is `±1`-valued, hence bounded) |
| `b_block` | `2^j ≤ k+1 < 2^(j+1) → b k = (-1)^j` (blocks of constant sign) |
| `sum_block` | `∑ t < 2^j, b (2^j − 1 + t) = (-1)^j · 2^j` (block sum; block length `2^j`) |
| `sum_geom_block` | `3 * ∑ j < J, (-1)^j 2^j = 1 − (−2)^J` |
| `sum_range_block` | `∑ k < 2^J − 1, b k = ∑ j < J, (-1)^j 2^j` |
| **`sum_range_pow_two_sub_one`** | **`3 * ∑ k < 2^J − 1, b k = 1 − (−2)^J`** (the note's `(1 − (−2)^J)/3`) |
| `three_mul_sum_range` | exact `3 * ∑ k < K, b k` for every `K ≥ 1` (`J = Nat.log2 (K+1)`, `t = K − (2^J − 1)`) |
| `sum_sub_one_pow_two_sub_one` | `3 * ∑ k < 2^J − 1, (b k − 1) = 1 − (−2)^J − 3(2^J − 1)` |
| `sum_sub_one_three`, `two_mul_sum_sub_one_three` | `∑ k<3, (b k − 1) = −4`, `2·∑ k<3, (b k − 1) = −8` (the two numbers the note reports) |

The running mean `mean K = (1/K) ∑_{k<K} b_k` (as a real number, `K ≥ 1`) satisfies the
sharp bound `mean_bound`:

```lean
theorem mean_bound (K : ℕ) (hK : 1 ≤ K) :
    (-1/3 : ℝ) ≤ mean K ∧
      mean K ≤ 1/3 + 2 / (3 * ((2 ^ Jof K - 1 : ℕ) : ℝ))     -- Jof K = Nat.log2 (K + 1)
```

with equality at the block boundaries in both directions:

```lean
theorem mean_pow_two_sub_one_even (m : ℕ) (hm : 1 ≤ m) : mean (2 ^ (2*m) - 1) = -1/3
theorem mean_pow_two_sub_one_odd (m : ℕ) :
    mean (2 ^ (2*m+1) - 1) = 1/3 + 2 / (3 * ((2 ^ (2*m+1) - 1 : ℕ) : ℝ))
```

and therefore, with `Filter.limsup` / `Filter.liminf` on `ℕ → ℝ` at `atTop`:

```lean
theorem running_mean_limsup : limsup mean atTop = 1/3
theorem running_mean_liminf : liminf mean atTop = -1/3
```

which is the note's statement in full, proved via `Filter.limsup_le_iff`,
`Filter.le_limsup_iff`, `Filter.liminf_le_iff`, `Filter.le_liminf_iff` from
`mean_upper_eventually`, `mean_lower_eventually`, `frequently_gt_mean`,
`frequently_lt_mean`.

## One precision point

The figure caption says the doubling blocks keep the running means "inside
`[−1/3, 1/3]`". Literally that is not exact: `mean 1 = 1`, `mean 7 = 3/7`, and at
every odd block boundary `K = 2^J − 1` with `J` odd the exact value is
`1/3 + 2/(3(2^J − 1)) > 1/3` (`mean_pow_two_sub_one_odd`); at even `J` it is exactly
`−1/3` (`mean_pow_two_sub_one_even`). What is true, and what the proof of Theorem
`thm:false` actually uses, is the asymptotic statement `liminf = −1/3`,
`limsup = +1/3`, which is what is formalised here; the sharp pointwise bound proved is
`−1/3 ≤ mean K ≤ 1/3 + 2/(3(2^{⌊log₂(K+1)⌋} − 1))` (`mean_bound`). No statement in the
Lean file is weaker than the paper's theorem statement.

## Not part of T4

The analytic half of Theorem `thm:false` — that the twist `ε` (equal to `b_k` on
`n = (±P_k, ±Q_k)` and `1` elsewhere) is invariant under `n ↦ −n` and `σ`, that
`Φ_ε − Φ_1 = 2 ∑_{k : P_k ≤ Λ} (b_k − 1)` identically, and the resulting values
`a_η(√2) − 8/(3 log(3+2√2))` and `a_η(√2) − 4/(3 log(3+2√2))` of
`liminf`/`limsup` of `Φ_𝒞(log Λ; ε)/log Λ` — requires the cone sum `Φ_𝒞` and the
amplitude `a_η` defined in the note, which are not part of T4 (they are the subject of
the surrounding targets, e.g. the subcone bound of T5). The T4 targets as listed are
the arithmetic one: `P_k² − 2Q_k² = 1`, `N_2(3,1) = N_2(5,3) = 7`, and the block law for
`b_k`, all of which are proved here.
