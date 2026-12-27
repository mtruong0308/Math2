# `N 39.5 = 6`: error budget, cost model, and the two corrections to the plan

Member **m1**, direction **d2** (piece **E** of the brief, with piece **D**'s cost comparison and
piece **C**'s numeric half folded in). Swarm `smxihvm9k`.

Deliverables in this directory:

| file | what it is |
|---|---|
| `budget.lean` | 260 lines, `import Mathlib`, **exit 0**, no `sorry`/`admit`/`axiom`, `#print axioms` = `[propext, Classical.choice, Quot.sound]` on all 12 theorems. The budget arithmetic, machine-checked. |
| `report.md` | this document: the design, every constant, what is proved vs planned. |
| `verify.py` | recomputes **every** number below with mpmath and asserts it. `python3 verify.py` → 20 s, `FAILURES: none`, exit 0. |
| `emcost.py` | the Euler–Maclaurin `(N,K)` uniform-bound table. |

```
$ cd .ultramath/smxihvm9k/m1 && /usr/bin/time lean budget.lean
exit 0 ; REAL 2.53 s ; 0 warnings, 0 errors ; 12 × "[propext, Classical.choice, Quot.sound]"
$ python3 verify.py
FAILURES: none
```

---

## §0. Executive summary

Four findings; one of them changes the rectangle, one changes a formula, two decide the plan.

**F1 (must fix before any contour count).** The rectangle `∂([−1,2] × [0,39.5])` of the brief
passes **through the pole `s = 1`**: `s = 1` lies in the relative interior of its bottom side. So
`rectArgumentPrinciple`'s hypothesis `∀ p ∈ rectBoundary, meromorphicOrderAt f p = 0` **fails for
`f = ζ`**; the theorem cannot be applied. Fix (better than shifting the rectangle, and it needs no
extra strip lemma): apply the argument principle to

$$f(s) = (s-1)\,\zeta(s).$$

`f` is entire, `f(1) = 1 ≠ 0`, and `Zeros f = Zeros ζ`, so `divSum f (openRect …)` is *exactly*
the zero count, with no pole term and nothing on the boundary. Bonus, verified: `f` maps the whole
bottom side **[−1,2] onto the positive real axis** (`f(−1) = 1/6, f(0) = 1/2, f(1) = 1, f(2) = ζ(2)`),
so the bottom side has **argument variation exactly `0`** and needs no samples at all.
Cost of the fix: a `meromorphicOrderAt … 1 = 0` lemma in Lean, not a change of plan.

**F2 (numeric trap, already bitten the project once).** The Stirling remainder bound must be

$$\bigl|R_K(z)\bigr| \le \frac{|B_{2K+2}|}{(2K+2)(2K+1)\,|z|^{2K+1}}\sec^{2K+2}\!\left(\tfrac{\arg z}{2}\right),$$

with `|z|^{2K+1}` — the power of the **first omitted term** — and **not** `|z|^{2K+2}`. With
`|z|^{2K+2}` the bound is **false** at the exact point this project needs, `z = 1/4 + 19.75i`:
bound `7.12·10⁻⁸` < actual remainder `3.61·10⁻⁷` at `K = 1` (and `1.03·10⁻¹⁰ < 2.65·10⁻¹⁰` at
`K = 2`, `3.91·10⁻¹³ < 5.09·10⁻¹³` at `K = 3`). With `|z|^{2K+1}` the bound holds in all three
cases with a factor ≈ 4–15 to spare. `verify.py` checks both forms and records the second as an
expected failure. The same "first omitted term" rule is what makes the **Euler–Maclaurin** bound in
the brief correct (`N^{−Re s −2K −1}` = `N^{−(σ + (2K+1))}`); that one I checked empirically and it
is fine (actual/bound ≈ 1/3 in all ten test cases).

**F3 (piece D: η is dead, quantitatively).** For `η` and `s = 1/2+39.5i`, the pairwise form
`Σ_k [(2k+1)^{−s} − (2k+2)^{−s}]` has observed error `0.354/√K` (`0.011179` at `K = 10³`,
`0.0035355` at `10⁴`, `0.001118` at `10⁵` — exactly `K^{−1/2}`) and a rigorous absolute-value floor
of `28.3/√K`. Six digits therefore needs **`1.25·10¹¹` terms observed, `8.0·10¹⁴` rigorously**
(`budget.lean`, `eta_tail_floor`). Euler–Maclaurin needs **25 terms**. η is worse by 10–13 orders of
magnitude and is not pursued; it *is* usable for one point at 1–2 digits (`K ≈ 20–100`), which
matters only for the RvM route (§1).

**F4 (the decision).** **Both** routes to `N 39.5 = 6` need an argument-principle count; the RvM
route also needs Stirling-with-remainder for `Γ` in a sector (absent from Mathlib) and the winding
number `k = 6`. The **direct contour count on `[-1,2] × [0,39.5]` is the cheaper route**, at a price
of ~130 ζ-enclosures to 3 significant digits = ~3.5·10³ `exp`/`log` pairs in total. RvM stays the
right long-term investment (uniform in `T`), but it is not a shortcut for this target. Numbers in §5.

---

## §1. Route (i): Riemann–von Mangoldt — what precision each slot needs

### 1.1 The exact values (40 digits, `verify.py`)

| quantity | value |
|---|---|
| `ζ(1/2 + 39.5i)` | `1.5519078058227866344324902824966… − 0.76644014896550948707814534241… i` |
| `\|ζ(1/2+39.5i)\|` | `1.7308519115510628798385971668…` |
| `arg ζ(1/2+39.5i)` | `−0.4587313048158003391360265175535…` rad |
| `arg ζ / π` | `−0.1460187094248591915166422142585818…` |
| `θ(39.5)` | `16.166694572764766531449243433951013…` |
| `θ(39.5)/π` | `5.1460187094248591915166422142585818…` |
| **sum** | **`5.0000000000000000000000000000000000…`** |

The sum is exactly 5, and that is not a coincidence: it is `N 39.5 − 1 = 5` read through
`N = θ/π + 1 + arg ζ/π`. `budget.lean` proves the corresponding rational identity
(`thetaOverPi_add_argOverPi : thetaOverPi + argOverPi = 5`) for the two 19-digit rationals, so the
two "1 %" windows of `results/hurwitz_zeros_rvm_reduction.lean` are consistent to 19 digits.

### 1.2 The margins (these are the whole budget)

Required (`HurwitzRvM.ThetaBound`, `HurwitzRvM.ArgBound`), with the true value and the two margins:

| slot | window | true | margin below | margin above |
|---|---|---|---|---|
| `θ/π` | `(5.1, 5.2)` | `5.14601870942485919…` | `0.0460187` | `0.0539813` |
| `arg ζ/π` | `(−0.2, −0.1)` | `−0.14601870942485919…` | `0.0539813` | `0.0460187` |

In radians: `θ(39.5)` needs `±0.145` rad and `arg ζ(1/2+39.5i)` needs `±0.145` rad. Since
`|ζ| = 1.73`, the latter means **`ζ` to `±0.25` absolute — one significant digit**. These are
*one-sided* needs (`θ/π < 5.2` = `θ < 16.336`, slack `0.169`; `arg ζ/π < −0.1` = `arg ζ < −0.3142`,
slack `0.145`), so a crude but *directed* enclosure suffices.

**Sharper, and the form to implement:** `budget.lean` proves

* `rhs_slot : |a − θ/π| ≤ εa → |b − arg/π| ≤ εb → εa + εb < 1/10 → a + 1 + b ∈ (5.9, 6.1)`
* `count_eq_six_of_budget :` … `+ (n:ℝ) = a + 1 + b → n = 6`

i.e. **the total budget is `0.1` in `θ/π + arg/π`, split any way you like.** The real limit is
`0.0539813` (the smaller of the two margins), so `0.05` each is safe and `0.0539` is the edge.

### 1.3 What Stirling-with-remainder must deliver

`θ(39.5) = Im log Γ(1/4+19.75i) − (39.5/2) log π`, and the *branch* is the whole difficulty:
`log_principal Γ(1/4+19.75i) = 38.7751098182904… = 12π + 1.0759979752129…`, so
`k = 6` and `θ(39.5) + 19.75 log π = 38.7751098182904…`. Hence:

* **The Stirling series itself is trivially cheap.** With `|z| = 19.75158222`, `arg z = 1.558139`
  (i.e. `sec(arg z / 2) = 1.4053476`), the correct remainder bound gives
  `K = 1 → 1.4·10⁻⁶`, `K = 2 → 2.0·10⁻⁹`, `K = 3 → 7.7·10⁻¹²`. Needed: `1.5·10⁻¹`. So `K = 1`
  suffices with five orders of margin. **Stirling is not the bottleneck.**
* **The bottleneck is the winding number `k = 6`.** `θ/π ∈ (5.1,5.2)` cannot be proved from any
  principal-branch formula: one must know that `T ↦ Im log Γ(1/4+iT/2)` winds 6 times about `0` on
  `T ∈ [0,39.5]`. Total variation of `arg Γ(1/4+iy/2)` on that interval: **`41.54` rad**, with
  `max |d/dy arg| = 2.094`. A "π/3 per step" subdivision therefore needs **`≈ 40` samples**
  (80 with a factor-2 margin), each of `Im log Γ` to `≈ 0.04` rad (2 digits). Cost of one sample:
  `K = 1` Stirling = one `log`, one `exp`, two complex multiplications.
* **The formalisation cost is elsewhere.** RvM at a fixed `T` is Backlund's theorem, i.e. an
  argument-principle count of `ξ` on rectangles `[−1,2] × [0,T]` with `ξ`-asymptotics — itself a
  contour count plus Stirling. So the RvM route does **not** avoid the work of §2; it replaces one
  rectangle by a theory.

**Verdict for (i):** numerically the cheapest possible target (1 ζ value to 1 digit, 1 Γ value to
5 digits, 40–80 Γ values to 2 digits); formally the most expensive, because it needs
`Stirling-with-remainder for Γ in a sector` (absent) **and** Backlund.

---

## §2. Route (ii): the direct contour count

### 2.1 The rectangle, and the pole on its boundary (F1)

`rectArgumentPrinciple` (`results/hurwitz_zeros_rectap.lean`, line 1030) needs

```
hzx : z₁.re < z₂.re,  hzy : z₁.im < z₂.im,
hf  : MeromorphicOn f (closedRect z₁ z₂),
hb  : ∀ p ∈ rectBoundary z₁ z₂, meromorphicOrderAt f p = 0
```

and returns `bdry (logDeriv f) z₁ z₂ = 2πi · divSum f (openRect z₁ z₂)`.

For `f = ζ`, `z₁ = −1`, `z₂ = 2 + 39.5i`: the boundary contains `s = 1` (bottom side, `s = 1 + 0i`),
where `meromorphicOrderAt ζ 1 = −1 ≠ 0`. **`hb` fails; the theorem does not apply.** Shifting the
bottom side to `im = c > 0` moves this obligation into an extra "no zeros in `0 < im ≤ c`" lemma.
That is not expensive in accuracy — on `[−1,2]×[0,1]` the minimum is again `1/12`, at the *same*
exact corner `(−1,0)` — but it turns a one-dimensional segment argument into a two-dimensional
non-vanishing problem over the whole strip, and it must also exclude `Re ∉ (−1,2)`, i.e. invoke the
functional equation. The `(s−1)ζ` device avoids all of it.

The fix is free: **take `f(s) = (s−1)ζ(s)`.** Then

* `f` is entire (`ζ`'s only singularity is `1/(s−1)`), with `f(1) = 1`;
* `Zeros f = Zeros ζ` (the factor `(s−1)` is non-zero off `s = 1`, where `f(1) = 1 ≠ 0`);
* `divSum f (openRect …)` = number of zeros of `ζ` in `(−1,2) × (0,39.5)`, counted with multiplicity;
* `hb` holds at `p = 1` (order `0`), and everywhere else on the boundary it holds as soon as
  `ζ(p) ≠ 0`.

Since every zero of `ζ` with `0 < Im < 39.5` has `0 < Re < 1` (Mathlib: `riemannZeta_ne_zero_of_one_le_re`
for `Re ≥ 1`; for `Re < 0` the functional equation `riemannZeta_one_sub` gives zeros only at the
negative even integers, `Im = 0`), the count is **exactly `N 39.5`**. No second rectangle, no strip
lemma, no Rouché discs needed for this target.

Two further Lean-side facts, both available:

* the branch-free statement `bdry (logDeriv f) = 12πi·6` is what has to be proved; the *value* of
  `f` at the corner `s = −1` is **exact**: `f(−1) = (−2)·(−1/12) = 1/6`, from
  `riemannZeta_neg_nat_eq_bernoulli'` + `bernoulli'_two`. `budget.lean` proves
  `riemannZeta_neg_one : riemannZeta (−1) = −1/12` and `f_corner : … = 1/6`.
* verified numerically at 30 digits: `∮ f'/f = 37.6991…i = 12πi` (`verify.py`), i.e. `divSum = 6`.

### 2.2 `min |ζ|` on the boundary, and `min |f|`

Per side of `∂([−1,2]×[0,39.5])` (6001-point scan, `verify.py`):

| side | `min \|ζ\|` | `min \|f\|` | `max \|f\|` |
|---|---|---|---|
| bottom `Im = 0`, `Re ∈ [−1,2]` | **`1/12`** at `s = −1` | `1/6` (exact) | `1.6449341` (`= ζ(2)`) |
| right `Re = 2` | `0.68940` at `Im ≈ 14.03` | `1.6449341` at `s = 2` | `47.826` |
| top `Im = 39.5` | `0.97609` at `Re = 2` | `38.5679` | `608.71` |
| left `Re = −1` | `0.11540` at `Im = 1` | `1/6` at `s = −1` | `647.77` |

$$\boxed{\min_{\partial R}|\zeta| = \tfrac{1}{12}\ \text{at } s = -1,\qquad \min_{\partial R}|f| = \tfrac16\ \text{at } s=-1.}$$

Note the near-zero of `ζ` at `(−1,0)` is the *only* tight point, it is a corner, and its value is
known **exactly** (`ζ(−1) = −1/12`), so the tightest sample costs nothing. This also shows the flat
warning "`min |ζ|` on the boundary" is a warning about a corner, not about the shape of `ζ` near the
critical strip.

Second exact fact: **`f` is positive real on the whole bottom side** (`f(−1)=1/6, f(0)=1/2,
f(0.5)=0.73018, f(1)=1, f(1.5)=1.30619, f(2)=1.64493`; 4001-point check in `verify.py`). Hence, by
connectedness and non-vanishing, `arg f ≡ 0` on the bottom side: **the bottom side contributes zero
argument variation and zero winding ambiguity**, and its integral is the plain real number
`log(f(2)/f(−1)) = log(ζ(2)·6) = 2.28946`.

### 2.3 The argument-variation budget and the sample count

| side | `∫ \|f'/f\| dt` (modulus variation) | total argument variation `∫ \|Im(f'/f · γ')\| dt` |
|---|---|---|
| bottom | 2.289 | `0` (exact) |
| right | 9.443 | `5.9749` |
| top | 2.844 | `0.5132` |
| left | 45.805 | `42.2194` |
| **total** | **`46.26`** | **`48.71` rad = 7.75 turns** |

The net must be `12π = 37.699`, so the surplus variation is 11.0 rad. The left side alone carries
`42.2` of the `48.7`; it is where every sample goes.

Sample counts from three criteria:

* (a) increments `< π` each: `48.71/π ≈ 15.5` → 16 samples (not usable alone: no margin);
* (b) increments `< π/3` each: `48.71/(π/3) ≈ 46.5` → **47 samples**;
* (c) disc criterion `∫_step |f'/f| ≤ 1/2` (image of the sub-arc inside the disc of radius
  `|c|/2` about the midpoint, which gives `arg` variation `< π/3` *and* non-vanishing *and* a
  modulus lower bound in one statement): `2·46.26 ≈ 93` → **93 samples**.

**Design point: 130 samples** (`1.4×` margin on (c)); the `budget.lean` constants use 130.

### 2.4 The per-sample tolerance

If each of `N` samples has absolute error `ε` and `|f| ≥ 1/6` on the boundary, the argument
error acquired is `≤ Σ ε/|f| = 6Nε`. With `N = 130`:

$$\varepsilon \;<\; \frac{\pi}{2\cdot 6\cdot 130} \;=\; 2.01\cdot 10^{-3}.$$

Take **`ε = 1/500 = 2·10⁻³`**. `budget.lean` proves the two arithmetic facts this rests on:

* `contour_accumulation_budget : 130 * 6 * (1/500) < π/2`  (`1.56 < 1.5708`, factor-2 margin
  against the `π` that would merely suffice);
* `contour_accumulation_budget' : 130 * (1/500) / (1/6) < π`  (`1.56 < 3.1416`).

In ζ terms: `2·10⁻³` absolute at `|ζ| = 1.73` is **2.5 digits**; at the tight corner
`|f| = 1/6`, `2·10⁻³` is `1.2 %` of `|f|`.

### 2.5 The three atoms the sub-arc certificate needs (all in `budget.lean`)

* `re_pos_of_norm_sub_le : 0 < c.re → ‖w − c‖ ≤ c.re/2 → 0 < w.re`  (half-plane atom);
* `norm_ge_half_of_norm_sub_le : ‖w − c‖ ≤ ‖c‖/2 → ‖c‖/2 ≤ ‖w‖`  (modulus atom);
* `ne_zero_of_norm_sub_le : c ≠ 0 → ‖w − c‖ ≤ ‖c‖/2 → w ≠ 0`  (non-vanishing atom);

The general direction `φ` reduces to the first by multiplying by `exp(−iφ)`.

**Derivative bounds are free.** The Euler–Maclaurin bound of §3 is an *explicit function of
`Re s`, of `|s|`, of `N`, of `K`* — it holds uniformly on any rectangle (verified: the maximum over
`[−1,2]×[0,39.5]` is attained at the corner `(−1, 39.5)` and equals `6.807·10⁻⁴` for `(N,K)=(21,4)`).
So a bound on `|f|` over a disc of radius `ρ` around a sample point costs **zero ζ evaluations**, and
Cauchy's estimate turns it into `|f'| ≤ M(ρ)/ρ`. There is no separate derivative-bound problem.

### 2.6 Total cost of route (ii)

| item | count |
|---|---|
| boundary samples (`ζ` at 2.5 digits) | 130 |
| per sample, `(N,K) = (21,4)`: `log`s / `exp`s | 21 / 21 |
| per sample, complex multiplications (rising factorials `1+3+5+7 = 16`, powers, sums) | ≈ 45 |
| **total** | **≈ 2.7·10³ `log`s + 2.7·10³ `exp`s (4 digits each) + ≈ 6·10³ complex multiplications** |
| derivative bounds | 0 extra |
| extra theory needed in Lean | Euler–Maclaurin for ζ (§3) + the sub-arc argument bookkeeping |

---

## §3. Euler–Maclaurin: the `(N,K)` numbers (piece C's numeric half)

The statement to prove (exactly as `budget.lean`'s `EulerMaclaurinZeta`, statement only):

$$\zeta(s)=\sum_{n=1}^{N-1}\frac{1}{n^{s}}+\frac{1}{2N^{s}}+\frac{N^{1-s}}{s-1}+\sum_{k=1}^{K}\frac{B_{2k}}{(2k)!}(s)_{2k-1}N^{-s-2k+1}+R_K,$$

$$\bigl|R_K\bigr|\le\frac{|B_{2K+2}|}{(2K+2)!}\,\bigl|(s)_{2K+2}\bigr|\,\frac{N^{-\sigma-2K-1}}{\sigma+2K+1},\qquad (s)_m=\prod_{j<m}(s+j).$$

**Empirically confirmed** (`verify.py`; `dps = 200` to beat the cancellation): actual `|R_K|` ≤ bound
in all ten `(N,K)` tried, ratio ≈ `1/3` — so the sign convention on the correction terms above is
right (a sign slip would show as actual ≈ 2× the first omitted term). Note the exponent `N^{−σ−(2K+1)}`
matches the first omitted term `k = K+1` — the same "first omitted term" rule as F2.

Chosen `(N,K)`, uniform over the whole rectangle `[−1,2] × [0, 39.5]`:

Cost metric: one ζ evaluation at `(N,K)` costs `N` `log`s + `N` `exp`s (`N−1` for `n^{−s}`, one for
`N^{−s}`; `N^{1−s}` and all `N^{−s−2k+1}` are then free powers), `Σ_{k≤K}(2k−1) = K²` complex
multiplications for the rising factorials, and `N+K` additions — i.e. **cost `N+K+K²`**. Minimising
that subject to a uniform bound over `[−1,2]×[0,39.5]`:

| target accuracy | `(N,K)` | uniform bound | cost `N+K+K²` |
|---|---|---|---|
| `10⁻³` (the contour count; §2.4 needs `2·10⁻³`) | **(21, 4)** | `6.807·10⁻⁴` | 41 |
| `10⁻⁶` (six digits) | **(32, 5)** | `7.639·10⁻⁷` | 62 |
| `10⁻⁶`, cheaper in multiplications, dearer in `exp` | (24, 6) | `8.418·10⁻⁷` | 66 |
| `10⁻⁹` | **(43, 6)** | `7.690·10⁻¹⁰` | 85 |
| six digits at `s = 1/2+39.5i` only (small `N`) | (10, 16) | `8.731·10⁻⁷` | 282 |

The bound is worst at the **corner `(−1, 39.5)`** (largest `|s|`, smallest `σ`), not on the critical
line: at `s = 1/2+39.5i` alone `(10,16)` gives `8.7·10⁻⁷` at 4.5× the cost of `(32,5)` for the same
accuracy uniformly. **Use `(32,5)` (or `(24,6)`) for anything that must be uniformly 6-digit on the
rectangle; use `(21,4)` inside the contour count.**

Operation count for `(N,K)`: `N` `log`s, `N` `exp`s, `K²` complex multiplications, `N+K` additions.
`(32,5)`: 32+32, 25, 37. `(21,4)`: 21+21, 16, 25.

### Which Mathlib lemmas supply each ingredient (checked by grep, not from memory)

| ingredient | status |
|---|---|
| `(n:ℂ)^(-s)` (`cpow`) | present, used by `zeta_eq_tsum_one_div_nat_cpow` |
| Bernoulli numbers `bernoulli : ℕ → ℚ` | present, `Mathlib/NumberTheory/Bernoulli.lean`; values `bernoulli_two`, `bernoulli'_four`, … |
| Bernoulli **polynomials** (needed for the proof, not the statement) | present, `Mathlib/NumberTheory/BernoulliPolynomials.lean`: `Polynomial.bernoulli`, `bernoulli_eval_zero`, `bernoulli_eval_one`, `derivative_bernoulli`, `derivative_bernoulli_add_one` — this is the standard EM proof route |
| `Nat.factorial` | present |
| rising factorial `(s)_m` | **absent as a named object**; a literal `∏ j ∈ Finset.range m, (s + j)` (as in `emSum`) |
| Bernoulli growth `\|B_{2k}\|/(2k)! ≤ 2/(2π)^{2k}` | **absent.** Provable from `riemannZeta_two_mul_nat` + `\|ζ(2k)\| < 2` (the series `Σ_{n≥2} n^{−2k} < 1`); this is a *missing lemma to write*, ~20 lines |
| Euler–Maclaurin itself | **absent** (`grep -ri "euler.maclaurin" Mathlib` → no hits). The main new theorem. |
| `Complex.exp`/`Real.log` Taylor bounds | present (`Complex.exp_bound`, `exp_bound'`), m6's direction |
| periodic Bernoulli `B̃_k`, fractional part | absent; must be defined for the integral form of `R_K` |

---

## §4. The η route: numbers, and why it loses

`s = 1/2 + 39.5i`, `η(s) = Σ_{k≥0}[(2k+1)^{−s} − (2k+2)^{−s}]`, `η(s) = (1−2^{1−s})ζ(s)`:

| `K` terms | observed error | `·√K` |
|---|---|---|
| `10³` | `1.1179·10⁻²` | `0.35353` |
| `10⁴` | `3.5355·10⁻³` | `0.35355` |
| `10⁵` | `1.1180·10⁻³` | `0.35355` |

Exactly `K^{−1/2}`, constant `0.354` (the term directions rotate, so the sum behaves like a random
walk on `|term_k| ≈ |s|(2k)^{−3/2}`; the *rigorous* absolute-value floor is
`|s|·2^{−3/2}·2·K^{−1/2} = 28.28·K^{−1/2}` — 80× more pessimistic, and no cancellation-aware bound
is cheap). Consequences:

| digits needed | terms, observed | terms, rigorous floor | Euler–Maclaurin |
|---|---|---|---|
| 1 | `≈ 16` | `8·10⁴` | 5 |
| 3 | `≈ 1.3·10⁵` | `8·10⁸` | 9 |
| 6 | `1.25·10¹¹` | `8.0·10¹⁴` | 25 |

`budget.lean` proves the floor: `eta_tail_floor : 28.3/√K ≤ 10⁻⁶ → 800 890 000 000 000 ≤ K`.
Additionally η needs `Re s > 0`, so it cannot touch the left side `Re = −1` of the contour at all
(that side would need the functional equation, i.e. `Γ`). **η loses by 10–13 orders of magnitude,
and is unusable for the contour route (130 points × 10⁵ terms = 1.3·10⁷ term evaluations).**

Its one legitimate use: a **single** ζ value at 1–2 digits (`K ≈ 20–100`) — which is all the RvM
route's `ArgBound` needs (`±0.25` absolute; η with 100 terms gives `0.035`, and a *directed* bound
would need the rigorous form). Worth remembering as a way to avoid Euler–Maclaurin entirely for the
RvM route; irrelevant once EM exists.

---

## §5. The comparison, and the decision

| | route (i) RvM | route (ii) contour count |
|---|---|---|
| ζ values | **1** (to 1 digit) | **130** (to 2.5 digits) |
| Γ values | 1 (to 5 digits) + **40–80** for the winding `k = 6` | **0** |
| needs Stirling for `Γ` in a sector | **yes** (absent from Mathlib) | no |
| needs Euler–Maclaurin for ζ | no (η at 1–2 digits suffices) | **yes** |
| needs Backlund / `ξ` theory | **yes** (a second contour count) | no — uses `rectArgumentPrinciple` as is |
| extra lemmas | Stirling, winding number, ξ-asymptotics, Backlund, branch bookkeeping | `meromorphicOrderAt ((·−1)ζ) 1 = 0`, sub-arc bookkeeping |
| numerical cost | ~100 special-function evaluations | ~3.5·10³ `exp`/`log` pairs |
| output | `N T` for all `T` (reusable) | `N 39.5 = 6` (one point) |

**Decision.** For `N 39.5 = 6`, route (ii) is cheaper, because route (i) *contains* route (ii)'s
work (Backlund is an argument-principle count) plus Stirling plus a branch computation, and its only
numerical saving — 130 ζ values → 1 — is worth ~3·10³ `exp`/`log` pairs, i.e. minutes. Route (ii)
also delivers the *lower* bound at the same time (`divSum = 6` is two-sided), making the six Rouché
discs unnecessary for this target.

But Euler–Maclaurin is on the critical path of route (ii) and is the foundation for everything later,
so the project's shape should be:

1. `Complex.exp_bound` atom + rational-enclosure wrapper (m6's direction, d1);
2. **Euler–Maclaurin for ζ with the bound of §3** — the single most valuable theorem; the numbers
   above say `(32,5)` (cost 62) or `(24,6)` (cost 66) buys 6 digits uniformly on the whole rectangle;
3. the subgroup `f = (s−1)ζ` and `meromorphicOrderAt f 1 = 0` (F1);
4. the sub-arc bookkeeping and the 130-sample count → `N 39.5 = 6`;
5. RvM + Stirling later, when something needs `N T` for other `T` (and note it then needs `k`
   as a function of `T`, i.e. the winding number integral, which is exactly the `Im log Γ` variation
   computed in §1.3).

---

## §6. Audit (my part of piece F)

1. **Euler–Maclaurin: absent from Mathlib.** `grep -ri "euler.maclaurin\|eulermaclaurin" Mathlib`
   → no hits. Confirmed, as the brief said.
2. **Stirling: the brief is half wrong, and the half that is wrong matters.**
   `Mathlib/Analysis/SpecialFunctions/Stirling.lean` **does** contain Stirling's formula with
   explicit error: `stirlingSeq`, `log_stirlingSeq_sdiff_le` (Robbins' sharp stepwise bound),
   `tendsto_stirlingSeq_sqrt_pi`, `factorial_isEquivalent_stirling`, `sqrt_pi_le_stirlingSeq`. It is
   **factorial-only and real**. What is absent is the **complex `Γ` in a sector**, and no file in
   `Mathlib/Analysis/SpecialFunctions/Gamma/` mentions Stirling. So `log Γ(1/4+19.75i)` needs new
   work — but see §1.3: the series is trivial, the branch is the cost.
3. **The Stirling power trap** (F2): recorded in `verify.py` as three expected failures of the
   `|z|^{−(2K+2)}` form at the project's own point. **Do not copy a Stirling bound without testing it
   at `z = 1/4+19.75i`**; the near-`π/2` argument (`arg z = 1.5581`) makes the `sec` factor large
   enough that the wrong power is undetectable at `K ≥ 4` but fatal at `K = 1`.
4. **The EM bound in the brief is correct**, including its exponent. Verified against exact values
   at ten `(N,K)` pairs.
5. **The project's own constants are right.** `θ/π = 5.146018709424859…` and
   `arg/π = −0.146018709424859…` in `results/hurwitz_zeros_rvm_reduction.lean` are the true values to
   19 digits, and their sum being exactly 5 is `N 39.5 = 6` — *not* a copy-paste artefact and *not*
   an independent check of RvM (both numbers come from the same source: `θ` and `ζ` at `T = 39.5`).
   The file's branch claim `k = 6` is also correct (`12π + 1.0759979752129`).
6. **The zero ordinates** (for the record): `14.1347251, 21.0220396, 25.0108576, 30.4248761,
   32.9350616, 37.5861782, 40.9187190`; `ρ₆ < 39.5 < ρ₇`, so the rectangle contains exactly the six
   known zeros — consistent with `∮ f'/f = 12πi` measured to `10⁻⁵`.
7. **A strictness bug I hit and fixed in my own statement**, worth flagging because the same shape
   recurs: `εa + εb ≤ 1/10` does **not** give `a + 1 + b ∈ (5.9,6.1)`; the inequality must be strict
   (`rhs_slot` now takes `εa + εb < 1/10`). Any "budget" theorem stated with `≤` at the boundary is
   silently vacuous at the endpoint.

---

## §7. What `budget.lean` proves (verbatim statements)

All 12 theorems: axioms `[propext, Classical.choice, Quot.sound]`; `lean budget.lean` exit 0 in 2.53 s
(warm; Mathlib import dominates).

```lean
theorem riemannZeta_neg_one : riemannZeta (-1) = -1 / 12
theorem f_corner : ((-1 : ℂ) - 1) * riemannZeta (-1) = 1 / 6
theorem thetaOverPi_add_argOverPi : thetaOverPi + argOverPi = 5
theorem rhs_slot {a b εa εb : ℝ}
    (ha : |a - (thetaOverPi : ℝ)| ≤ εa) (hb : |b - (argOverPi : ℝ)| ≤ εb)
    (hε : εa + εb < 1 / 10) : a + 1 + b ∈ Set.Ioo (5.9 : ℝ) 6.1
theorem nat_eq_six_of_mem_Ioo {n : ℕ} (h : (n : ℝ) ∈ Set.Ioo (5.9 : ℝ) 6.1) : n = 6
theorem count_eq_six_of_budget {a b εa εb : ℝ} {n : ℕ}
    (ha : |a - (thetaOverPi : ℝ)| ≤ εa) (hb : |b - (argOverPi : ℝ)| ≤ εb)
    (hε : εa + εb < 1 / 10) (hrvm : (n : ℝ) = a + 1 + b) : n = 6
theorem re_pos_of_norm_sub_le {c w : ℂ} (hc : 0 < c.re) (h : ‖w - c‖ ≤ c.re / 2) : 0 < w.re
theorem norm_ge_half_of_norm_sub_le {c w : ℂ} (h : ‖w - c‖ ≤ ‖c‖ / 2) : ‖c‖ / 2 ≤ ‖w‖
theorem ne_zero_of_norm_sub_le {c w : ℂ} (hc : c ≠ 0) (h : ‖w - c‖ ≤ ‖c‖ / 2) : w ≠ 0
theorem contour_accumulation_budget : (130 : ℝ) * 6 * (1 / 500) < Real.pi / 2
theorem contour_accumulation_budget' : (130 : ℝ) * (1 / 500) / (1 / 6) < Real.pi
theorem eta_tail_floor {K : ℕ} (hK : 1 ≤ K)
    (h : (283 / 10 : ℝ) / Real.sqrt K ≤ 1 / 1000000) : 800890000000000 ≤ K
```

plus, as **data/statement only** (no proof attempted, by design):

```lean
def openRect / closedRect / divSum      -- copied verbatim from hurwitz_zeros_rectap.lean 365, 368, 373
def R : Set ℂ := closedRect (-1) (2 + 39.5 * Complex.I)
def emSum (s : ℂ) (N K : ℕ) : ℂ        -- the Euler–Maclaurin partial sum, rising factorial inline
def EulerMaclaurinZeta : Prop           -- §3 statement with the remainder bound
def ContourEMChoice : ℕ × ℕ := (21, 4)
def SixDigitEMChoice : ℕ × ℕ := (24, 6)
```

### Proved vs planned

* **Proved:** `ζ(−1) = −1/12` and the corner value `1/6`; the two 19-digit rationals and their
  sum; the RvM tolerance budget and the `ℕ`-pinning; the three geometric sub-arc atoms; the
  accumulation budget (`1.56 < π/2`); the η floor (`8.0·10¹⁴` terms).
* **Stated, not proved:** `EulerMaclaurinZeta` (piece C's theorem), and every fact about `ζ` other
  than `ζ(−1)`: the corner minima, `f > 0` on the bottom side, the argument variations, `∮ f'/f = 12πi`.
  Those are *numerical* claims verified in `verify.py`, not theorems.
* **Not attempted, deliberately:** Stirling for `Γ`, the winding number `k = 6`, Backlund/RvM. §1
  says what they would cost.

---

## §8. What I could not verify, and the next steps

Not verified (and not claimed):

* any rigorous *enclosure* of `ζ` or `Γ` — every ζ/Γ number here is mpmath at 30–200 digits, not an
  interval computation. The budget only says *how accurate* the enclosures must be;
* the claim that `meromorphicOrderAt ((·−1)ζ) 1 = 0` is easy in Lean: I checked the mathematics and
  that `riemannZeta_residue_one`/`completedRiemannZeta₀` are available, but I did **not** write the
  proof, and Mathlib has no `meromorphicOrderAt riemannZeta 1 = -1`, so it is real work
  (order of `Λ₀ − 1/s − 1/(1−s)` at `1`, divided by a non-vanishing `Gammaℝ`);
* the exact constant in the sub-arc certificate in Lean form (the `arcsin(r/|c|)` argument bound): I
  proved only its norm half (`norm_ge_half_of_norm_sub_le`), not `|Δarg| ≤ π/3`.

Ordered next steps, with the numbers this run fixes:

1. Euler–Maclaurin `(32,5)` (or `(24,6)`), uniform bound `< 8.5·10⁻⁷` over `[-1,2]×[0,39.5]` (§3);
2. the six geometric/budget atoms are already proved (`budget.lean`) — cite them;
3. `f = (s−1)ζ`, `meromorphicOrderAt f 1 = 0`, boundary `≠ 0` (F1);
4. 130 samples on `∂R`, tolerance `1/500`, bottom side free (§2.3–2.5);
5. sub-arc bookkeeping → `∮ f'/f = 12πi` → `N 39.5 = 6`;
6. only then RvM + Stirling for `Γ` (need `θ/π` to `±0.05` and `k = 6` via `41.54` rad of `Im log Γ`
   variation over `40`–`80` samples).

---

## §9. Reproduction

```bash
cd .ultramath/smxihvm9k/m1
lean budget.lean     # exit 0, ~2.5 s warm, no warnings; #print axioms all clean
python3 verify.py    # every constant in this report; FAILURES: none; exit 0 (~20 s)
python3 emcost.py    # the (N,K) uniform-bound table
```

`verify.py` is the only source of the numbers in §1, §2.2, §2.3, §4, §6; if a number here disagrees
with `verify.py`, `verify.py` is right and this document is stale.
