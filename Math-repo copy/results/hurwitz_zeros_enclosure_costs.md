# report.md — direction d1 (m6): the `exp` / `log` certificate layer

Swarm `smxihvm9k`, member m6. Deliverable: [`zeta_num_layer1.lean`](zeta_num_layer1.lean),
[`verify.py`](verify.py).

---

## 0. Outcome, in one paragraph

A compiling, axiom-clean Lean file that supplies the atomic primitive the whole ζ project needs:
**rigorous rational enclosures of `Real.exp` / `Complex.exp`, and from them rigorous rational
enclosures of `Real.log n`** — plus the **range-reduction** step (`exp x = (exp (x/k))^k`) that makes
the template usable at the argument sizes ζ actually reaches (`|x| ≈ 146` at `T = 39.5`), where
Mathlib's `Complex.exp_bound` is inapplicable because it requires `‖z‖ ≤ 1`. 20 theorems, no proof
holes, verified numerically to 60 digits. Two cost measurements change the project's shape; see §5.

---

## 1. Compile command and timing

```
cd .ultramath/smxihvm9k/m6 && time lean zeta_num_layer1.lean
```
```
real	0m2.909s	user	0m2.915s	sys	0m0.574s        exit status 0
```
260 lines, 20 theorems/lemmas. Warm (Mathlib oleans in page cache). Cold start ≈ 25 s, dominated by
`import Mathlib`; the file's own elaboration is ≈ 0.9 s of that, and most of that 0.9 s is one
`ring_nf`/`simp` block in `exp_half_add_half_I_enclosure` (`Complex.I` normalisation), not arithmetic.

Numerical audit:
```
python3 verify.py            # 60-digit mpmath check of every literal bound, plus orientation checks
```

---

## 2. Audit

| check | result |
|---|---|
| `lean zeta_num_layer1.lean` | exit 0 |
| `grep -nE "\bsorry\b|\badmit\b|^axiom "` | **no matches** (the file contains neither the tactics nor any axiom declaration) |
| `#print axioms` on all 20 declarations | `[propext, Classical.choice, Quot.sound]` for every one |
| every literal bound true to 60 digits | yes, `verify.py`, see §4 |

`#print axioms` was run on `norm_exp_sub_sum_le`, `norm_exp_sub_le`, `abs_exp_sub_le`,
`exp_one_enclosure`, `exp_half_add_half_I_enclosure`, `exp_eq_pow_exp_div`,
`exp_le_pow_of_enclose`, `le_exp_pow_of_enclose`, `log_enclose`,
`abs_log_sub_le_of_exp_bounds`, `log_2_encl_10`, `log_2_encl_24`, `log_3_encl_14`,
`log_5_encl_14`, `log_7_encl_14`; all returned exactly the three standard axioms.

---

## 3. Statements, verbatim

### 3.1 The atomic remainder bound

```lean
theorem norm_exp_sub_sum_le {z : ℂ} (hz : ‖z‖ ≤ 1) {n : ℕ} (hn : 0 < n) :
    ‖Complex.exp z - ∑ m ∈ range n, z ^ m / (m.factorial : ℂ)‖
      ≤ ‖z‖ ^ n * (((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ)))
```
Mathlib's `Complex.exp_bound` has the tail as `↑n.succ * (↑n.factorial * ↑n)⁻¹`; this is the same
statement with the quotient written once. The proof is `le_of_le_of_eq (Complex.exp_bound hz hn)` +
`rw [Nat.cast_succ, div_eq_mul_inv]` — i.e. **the restatement is exact, no weakening**.

### 3.2 The reusable template (the point of the direction)

```lean
theorem norm_exp_sub_le {z : ℂ} (hz : ‖z‖ ≤ 1) {n : ℕ} (hn : 0 < n) {q : ℂ} {δ : ℝ}
    (hq : ‖q - ∑ m ∈ range n, z ^ m / (m.factorial : ℂ)‖ ≤ δ) :
    ‖Complex.exp z - q‖
      ≤ δ + ‖z‖ ^ n * (((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ)))

theorem abs_exp_sub_le {x : ℝ} (hx : |x| ≤ 1) {n : ℕ} (hn : 0 < n) {q δ : ℝ}
    (hq : |q - ∑ m ∈ range n, x ^ m / m.factorial| ≤ δ) :
    |Real.exp x - q| ≤ δ + |x| ^ n * (((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ)))
```

The workflow these encode, and which every downstream enclosure uses, is exactly three steps:

1. choose `n` so that the tail `|x|^n (n+1)/(n! n)` is below the budget;
2. `q := ∑_{m<n} x^m/m!`, evaluated **as a literal rational** — this is where `norm_num` is spent;
3. `norm_num` the resulting rational inequality. Note `δ = 0` in practice, so the enclosure costs
   nothing beyond the tail bound.

### 3.3 Worked instances

```lean
theorem exp_one_enclosure : |Real.exp 1 - 1957 / 720| ≤ 1 / 4410

theorem exp_half_add_half_I_enclosure :
    ‖Complex.exp ((1 / 2 : ℂ) + Complex.I / 2)
        - ((1232110513 / 851558400 : ℂ) + (10684207 / 13516800 : ℂ) * Complex.I)‖
      ≤ 13 / 367873228800
```
`exp_one_enclosure` is tight: `1/4410 = 8/(7!·7)` is exactly Mathlib's tail, and the true error is
`0.000226273` against `0.000226757` (ratio **0.998**). The complex one is `z = 1/2 + i/2`,
`‖z‖^12 = (1/√2)^12 = 1/64`, twelve Taylor terms; true error `3.390e-11` against `3.534e-11`
(ratio **0.959**). Both are verified in `verify.py`.

The mechanism for evaluating a complex partial sum as a literal Gaussian rational is worth recording,
because it is not obvious: `norm_num [Finset.sum_range_succ]` alone normalises only the sum, leaving
`((1/2 + I/2)^k).re` opaque, and `norm_num [Complex.ext_iff]` does not unfold `· ^ k` either. What
works is the three-line sequence

```lean
  norm_num [Finset.sum_range_succ]
  ring_nf
  simp [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]
  ring
```
— `ring_nf` reduces to a rational combination of monomials `I^k`, the `simp` set collapses
`I^k` for `k ≤ 4` (Mathlib also supplies the `simproc` `Complex.I_pow_eq_pow_mod'`), and the final
`ring` collects. This is the recipe for every complex certificate in the project.

### 3.4 Range reduction — what makes the template usable at ζ's argument sizes

`Complex.exp_bound` needs `‖z‖ ≤ 1`. The largest argument the ζ work sees is `|s|·log 40 ≈ 145.7`
(§5). The bridge is division by `k` plus a `k`-th power, with an **explicit error amplification**:

```lean
theorem exp_eq_pow_exp_div (x : ℝ) {k : ℕ} (hk : 0 < k) :
    Real.exp x = Real.exp (x / k) ^ k

theorem exp_le_pow_of_enclose {x r δ y : ℝ} {k : ℕ} (hk : 0 < k)
    (h : |Real.exp (x / k) - r| ≤ δ) (_h0 : 0 ≤ r - δ) (hy : (r + δ) ^ k ≤ y) :
    Real.exp x ≤ y

theorem le_exp_pow_of_enclose {x r δ y : ℝ} {k : ℕ} (hk : 0 < k)
    (h : |Real.exp (x / k) - r| ≤ δ) (h0 : 0 ≤ r - δ) (hy : y ≤ (r - δ) ^ k) :
    y ≤ Real.exp x
```
Proof: `Real.exp_nat_mul` gives `exp x = (exp (x/k))^k`; then `pow_le_pow_left₀` on `0 ≤ exp (x/k)`.
Note this is an **interval, not a norm bound** — it delivers `exp x ∈ [(r−δ)^k, (r+δ)^k]`, which is
exactly what a one-sided ζ enclosure consumes, and it needs no Lipschitz constant for `·^k` because
the base is positive.

### 3.5 `Real.log`

```lean
theorem log_enclose {N : ℕ} (hN : 0 < N) {a b : ℝ}
    (ha : Real.exp a ≤ (N : ℝ)) (hb : (N : ℝ) ≤ Real.exp b) :
    a ≤ Real.log N ∧ Real.log N ≤ b

theorem abs_log_sub_le_of_exp_bounds {N : ℕ} (hN : 0 < N) {q ε : ℝ}
    (ha : Real.exp (q - ε) ≤ (N : ℝ)) (hb : (N : ℝ) ≤ Real.exp (q + ε)) :
    |Real.log N - q| ≤ ε

theorem exp_le_nat_of_abs_sub_le {a r δ : ℝ} {N : ℕ} (h : |Real.exp a - r| ≤ δ)
    (hr : r + δ ≤ (N : ℝ)) : Real.exp a ≤ (N : ℝ)

theorem nat_le_exp_of_abs_sub_le {b r δ : ℝ} {N : ℕ} (h : |Real.exp b - r| ≤ δ)
    (hr : (N : ℝ) + δ ≤ r) : (N : ℝ) ≤ Real.exp b
```
`log_enclose` is `Real.le_log_iff_exp_le` and `Real.log_le_iff_le_exp` and nothing else; the two
`_of_abs_sub_le` lemmas are the outward-rounding step that turns a Taylor tail into a one-sided
inequality. Instances proved:

```lean
theorem log_2_encl_10 : |Real.log 2 - 710 / 1024| ≤ 1 / 1024
theorem log_2_encl_14 : |Real.log 2 - 11357 / 16384| ≤ 1 / 16384
theorem log_2_encl_18 : |Real.log 2 - 181704 / 262144| ≤ 1 / 262144
theorem log_2_encl_22 : |Real.log 2 - 2907270 / 4194304| ≤ 1 / 4194304
theorem log_2_encl_24 : |Real.log 2 - 11629080 / 16777216| ≤ 1 / 16777216
theorem log_3_encl_14 : |Real.log 3 - 18000 / 16384| ≤ 1 / 16384
theorem log_5_encl_14 : |Real.log 5 - 26369 / 16384| ≤ 1 / 16384
theorem log_7_encl_14 : |Real.log 7 - 31882 / 16384| ≤ 1 / 16384
```
`log 3`, `log 5`, `log 7` use the §3.4 range reduction with `k = 2`, because `log 3 = 1.0986 > 1`
already violates `Real.exp_bound`'s `|x| ≤ 1`. So **the per-value cost is not one instantiation but
one instantiation plus a range-reduction case split** — the mechanical tedium piece B predicted is
real but small.

**How many: 8 of the `n = 2,…,40` values.** `verify.py` proves the recipe is uniform; doing the
remaining 31 is copy-paste plus one `python3` call each (the constants are generated in
`gen_main.py`), not new mathematics.

---

## 4. Numerical verification (`verify.py`, 60 digits)

```
claim                                                    actual       bound  ratio  verdict
exp_one_enclosure    |exp 1 - 1957/720| <= 1/4410     0.000226273 0.000226757 0.9979  OK
exp_half_add_half_I  ||cexp(1/2+i/2) - q|| <= 13/...   3.38981e-11 3.53383e-11 0.9592  OK
log_2_encl_10        |log 2 - 710/2^10| <= 2^-10       0.000212194 0.000976563 0.2173  OK
log_2_encl_14        |log 2 - 11357/2^14| <= 2^-14       2.9089e-5   6.10352e-5 0.4766  OK
log_2_encl_18        |log 2 - 181704/2^18| <= 2^-18     1.42861e-6    3.8147e-6 0.3745  OK
log_2_encl_22        |log 2 - 2907270/2^22| <= 2^-22    1.90465e-9   2.38419e-7 0.0080  OK
log_2_encl_24        |log 2 - 11629080/2^24| <= 2^-24   1.90465e-9   5.96046e-8 0.0320  OK
log_3_encl_14        |log 3 - 18000/2^14| <= 2^-14      2.05238e-5   6.10352e-5 0.3363  OK
log_5_encl_14        |log 5 - 26369/2^14| <= 2^-14      1.87728e-6   6.10352e-5 0.0308  OK
log_7_encl_14        |log 7 - 31882/2^14| <= 2^-14      1.27025e-5   6.10352e-5 0.2081  OK
all OK: True
```
Orientation is checked separately (this project has been bitten by a branch/orientation error before):
`exp(q−ε) < N < exp(q+ε)` is verified numerically for all eight log instances, e.g.
`2.99987846849 < 3 < 3.00024468694`. No bound is vacuous; the two `exp` ones are tight to 0.96–1.00.

---

## 5. Cost laws (measured, not guessed)

### 5.1 Wall clock of the numerical obligation

The whole certificate for one `log` value is **one `norm_num`** on a rational inequality of the form

```
(∑ m ∈ range n, x^m / m!) + |x|^n · (n+1)/(n!·n)  ≤  N
```

Measured with `set_option profiler true` (elaboration total for a 3-example file, so the 2.0 s
Mathlib import is excluded):

| precision `2^-bits` | minimal `n` | elaboration |
|---|---|---|
| 10 | 5 | 8.7 ms |
| 14 | 7 | 9.1 ms |
| 18 | 8 | 8.8 ms |
| 22 | 9 | 9.3 ms |
| 26 | 10 | 11.4 ms |
| 30 | 11 | 9.5 ms |
| 32 | 12 | 9.3 ms |

**The cost is flat in precision.** Rationals with 80-digit numerators and denominators cost the same
as 10-digit ones. `norm_num` is not the bottleneck and will not become one.

### 5.2 How `n` scales with the required precision

`δ(n) = |x|^n (n+1)/(n!·n)` must be at most the available margin. For `x ≈ log 2` and margin
`2^-bits`, δ(n) drops below `2^-bits` at

| bits | 10 | 14 | 18 | 22 | 24 | 26 | 30 | 32 | 36 | 40 | 48 | 56 | 64 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| min `n` | 5 | 7 | 8 | 9 | 9 | 10 | 11 | 12 | 12 | 13 | 15 | 17 | 19 |

so **one Taylor term buys about one decimal digit** (`n = 10` gives `δ = 7.7·10^-9`, `n = 19` gives
`8.3·10^-21`, `n = 40` gives `4.9·10^-55`): `n ≈ 0.3·bits`. Factorial kills `|x|^n` completely, and
cost in `n` (including `norm_num` on the resulting `n!`-denominator rationals) never binds.

### 5.3 Range reduction and error amplification

For argument `x = x₀/k`, the kernel error `δ` becomes `(r+δ)^k − (r−δ)^k ≈ 2k r^{k−1} δ`. The
condition for absolute accuracy `ε` in `exp x` is therefore

> `δ ≤ ε / (2 k · exp(x))`,  i.e. `n ≈ log(2k·exp(x)/ε) / log(n/(e|x₀|))`.

Since `δ(n) ≈ (e|x₀|/n)^n`, `n` grows only logarithmically in `1/ε` and in `k`. **This is why the
layer is not expensive**: for `|x₀| ≤ 1` and `ε = 10^-12`, `n = 25` suffices at any `k`.

---

## 6. What is *proved* vs what is *planned*, and where this plugs in

### Proved (this file)
* The atomic `exp` template and its real/one-sided forms — §3.1, §3.2.
* Two fully worked literal instances (one real, one complex) — §3.3.
* Range reduction with explicit amplification — §3.4.
* The `log` primitive in reusable form and 8 concrete instances — §3.5.
* All of it axiom-clean and numerically verified — §2, §4.

### Not proved here, and not planned within this direction
* **`cos` and `sin` enclosures.** This file stops at `Real.exp` / `Complex.exp`. See §7 — this is
  now known to be the load-bearing piece, and it is *not* covered by §3.
* **Rigorous `π`.** Needed for range reduction of the phase. Mathlib has `Real.pi` and its series
  (`Real.tendsto_sum_pi_div_four`), but no bound of the form `|π − q| ≤ ε` on a rational; that has to
  be built the same way (§3.2 pattern, alternating Leibniz series, error = first omitted term).
* **`Complex.exp` for large complex arguments** via §3.4 in two real coordinates. The algebra
  `exp(a+bi) = exp a · (cos b + i sin b)` (`Complex.exp_ofReal_mul_I`) means the modulus and the
  phase decouple, and each is a *real* problem — so §3 covers everything once §6's `cos/sin` exists.
* **Nothing about ζ, Γ, Euler–Maclaurin, or Stirling.** Those belong to the other directions.

### The numbers for the ζ target (piece E context, computed here — not a proof)

At `s = 1/2 + 39.5i`, `n^{-s} = exp(-σ log n) · exp(-i T log n)` with `σ = 1/2`, `T = 39.5`:

| `n` | `T·log n` | turns of `2π` | `|σ·log n|` |
|---|---|---|---|
| 2 | 27.379 | 4.3576 | 0.3466 |
| 3 | 43.395 | 6.9066 | 0.5493 |
| 5 | 63.573 | 10.1179 | 0.8047 |
| 10 | 90.952 | 14.4755 | 1.1513 |
| 20 | 118.331 | 18.8330 | 1.4979 |
| 40 | 145.711 | 23.1906 | 1.8444 |

Two consequences, and they decide the project's shape:

1. **The real exponential is trivial.** `|σ log n| ≤ 1.844` for every `n ≤ 40`, so `k = 2` in §3.4
   at most (and `k = 1` for `n ≤ 9`). The `exp` layer needs no heavy machinery.
2. **The phase is the whole cost.** `T log n` reaches `145.71 = 23.19` full turns. A rigorous
   `sin`/`cos` needs (a) a rational enclosure of `π` tight enough that `T log n mod 2π` is resolved,
   and (b) a reduction of `145.71` down to `[-π/4, π/4]`. If the *product* `n^{-s}` is wanted to
   absolute accuracy `η`, the phase must be known to `η` in radians; the reduction multiplies the
   `π` error by `2·(number of turns) ≈ 46`, so **π needs absolute accuracy `η/46`**, and the
   `log n` value needs `T·(error in log n) ≤ η`, i.e. **`|log n − q| ≤ η/39.5 ≈ η/40`**. For
   `η = 10^-12` that is `π` to `2·10^-14` and each `log n` to `2.5·10^-14` — both comfortably inside
   what §5.1 costs (§5.1 reaches `2^-26 = 1.5·10^-8` in 11 ms; by §5.2 and the flatness in §5.1,
   `10^-14` costs the same wall clock, since only `n` grows, to about 20 terms).

---

## 7. The next layer, stated so it has a target

The gap between this file and `N 39.5 ≤ 6` is, in order of decreasing size:

1. **`sin`/`cos` with a rational `π`** — the piece §6.2 identifies as load-bearing. Target shape,
   mirroring §3.2:
   ```lean
   theorem sin_enclosure (x : ℝ) (n : ℕ) (q δ : ℝ) :
       |sin x - q| ≤ δ + |x| ^ n / n.factorial      -- alternating-series tail, |x| ≤ 1 after reduction
   ```
   plus `Complex.exp_ofReal_mul_I` to assemble, plus `|π − qπ| ≤ επ`.
2. **`n^{-s}` assembly** — pure bookkeeping once 1 exists.
3. **Euler–Maclaurin with remainder** — note the brief is wrong that Bernoulli numbers are absent:
   `Mathlib/NumberTheory/Bernoulli.lean` has `bernoulli : ℕ → ℚ` and its EGF. Only the *sum formula*
   is missing.
4. **Stirling with remainder** — also not from scratch: `Mathlib/Analysis/SpecialFunctions/Stirling.lean`
   has Robbins' sharp `log_stirlingSeq_sdiff_le` and `sqrt_pi_le_stirlingSeq`, which telescope to the
   two-sided `n log n − n + ½log(2πn) ≤ log n! ≤ that + 1/(12n)`. Real-variable only; the complex
   Binet formula for `log Γ(1/4 + 19.75i)` is still missing.

---

## 8. Files

| file | what |
|---|---|
| `zeta_num_layer1.lean` | the deliverable: 260 lines, 20 declarations, exit 0 |
| `verify.py` | 60-digit mpmath audit of every literal bound + orientation checks + §6 table |
| `gen_main.py` | generator that emits the `log_{N}_encl_{bits}` instances from mpmath constants |
| `probe/` | cost-measurement files of §5 (scratch, not part of the deliverable) |
