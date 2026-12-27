# Formalisation report — §3 prime zeta function (direction d1)

**Member:** m1 (swarm `smxvnxt55`).
**Directory:** `.ultramath/smxvnxt55/m1/`.

This submission formalises the base layer of §3 of the KK deep-dive paper
(`results/tex/kk-deep-dive-paper.tex`, §3; note
`results/kk-prime-zeta-value-distribution.md`, R1–R9):

1. the definition of the prime zeta function `P(s) = ∑_p p^{-s}` and its
   real-variable version `P(σ) = ∑_p p^{-σ}` on `Re s > 1`;
2. the Möbius–log representation, paper eq. (2.11) / `eq:mobius`, in both
   complex and real form;
3. the zero-free half-plane of Theorem 3.3: `P(s) ≠ 0` for `Re s ≥ σ_*`,
   where `σ_*` is the unique root of `P(σ) = 2^{1-σ}`.

Everything compiles with `lean` (Lean 4.33.1, prebuilt Mathlib), contains no
`sorry`/`admit`/`native_decide`/`axiom`, and every `#print axioms` output is
contained in `[propext, Classical.choice, Quot.sound]`.

## Files

| file | content |
|---|---|
| `PrimeZeta/Defs.lean` | `P`, `Preal`, absolute convergence on `Re s > 1`, relation `P(σ) = ↑(P(σ))`, positivity, strict anti-motonicity, continuity, limit `P(σ) → 0` at `+∞`, holomorphy of `P` on `Re s > 1` (`differentiableAt_P`, `differentiableOn_P`, `analyticOn_P`) |
| `PrimeZeta/MobiusLog.lean` | holomorphic branch `logZeta s = ∑_p -log(1 - p^{-s})`, `exp_logZeta`, the identity `log ζ(s) = ∑_{k≥1} P(ks)/k`, the one-variable Möbius inversion, and the Möbius–log representation `P(s) = ∑_{k≥1} (μ(k)/k) log ζ(ks)` |
| `PrimeZeta/ZeroFree.lean` | threshold `h(σ) = 2^{σ-1} P(σ)`, limits at `1⁺` and `+∞`, existence/uniqueness of `σ_*`, the pointwise bound `|P(s) − 2^{−s}| ≤ P(σ) − 2^{−σ}`, the boundary case `Re s = σ_*`, and the zero-free half-plane `primeZeta_ne_zero_of_sigmaStar_le` |
| `PrimeZeta/RealForm.lean` | real-variable forms `log ζ(σ) = ∑ P(kσ)/k`, `P(σ) = ∑ (μ(k)/k) log ζ(kσ)`, and bounds `logZeta_norm_le`, `Preal_mul_succ_le` |
| `PrimeZeta.lean` | master import + `#print axioms` transcript |
| `REPORT.md` | this report |

## Conventions (exact statements)

All definitions are in namespace `PrimeZeta`:

```lean
noncomputable def P (s : ℂ) : ℂ := ∑' p : Nat.Primes, ((p : ℕ) : ℂ) ^ (-s)
noncomputable def Preal (σ : ℝ) : ℝ := ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ)
```

The paper's `log ζ(s)` for complex `s` is a holomorphic branch on `Re s > 1`.
The principal branch `Complex.log ∘ riemannZeta` is **not** holomorphic on the
whole half-plane (ζ takes negative real values there), so we use the branch
defined by the Euler product:

```lean
noncomputable def logZeta (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-s))
```

which satisfies `exp_logZeta : Complex.exp (logZeta s) = riemannZeta s` for
`1 < s.re`, and agrees with `Real.log (riemannZeta (σ:ℂ)).re` on the real
axis (`logZeta_ofReal`).

## Statements proved

### Paper eq. (2.11) / `eq:mobius`

```lean
-- PrimeZeta/MobiusLog.lean
theorem logZeta_eq_tsum_P {s : ℂ} (hs : 1 < s.re) :
    logZeta s = ∑' n : ℕ, P ((n + 1) * s) / (n + 1)

theorem P_eq_tsum_moebius_mul_logZeta {s : ℂ} (hs : 1 < s.re) :
    P s = ∑' k : ℕ, (moebius (k + 1) : ℂ) / (k + 1) * logZeta ((k + 1) * s)
```

(With the index `k+1` because the sum starts at `k = 1`; equivalently
`∑_{k≥1} P(ks)/k` and `∑_{k≥1} (μ(k)/k) log ζ(ks)`.)

Real forms (`PrimeZeta/RealForm.lean`):

```lean
theorem log_riemannZeta_real_eq_tsum_Preal {σ : ℝ} (hσ : 1 < σ) :
    Real.log (riemannZeta (σ : ℂ)).re = ∑' n : ℕ, Preal ((n + 1) * σ) / (n + 1)

theorem Preal_eq_tsum_moebius_mul_log_zeta {σ : ℝ} (hσ : 1 < σ) :
    Preal σ = ∑' k : ℕ, (ArithmeticFunction.moebius (k + 1) : ℝ) / (k + 1) *
      Real.log (riemannZeta (((k + 1) * σ : ℝ) : ℂ)).re
```

Proof outline: `Complex.hasSum_taylorSeries_neg_log'` expands
`-log(1 − p^{-s})`; the double series is absolutely summable by
`‖p^{-s}‖ ≤ 1/2`; `Summable.tsum_comm` swaps the sums.  Möbius inversion is
proved through the one-variable identity

```lean
theorem moebius_log_one_sub (x : ℂ) (hx : ‖x‖ < 1) :
    ∑' k : ℕ, (moebius (k + 1) : ℂ) / (k + 1) * (-Complex.log (1 - x ^ (k + 1))) = x
```

using the reindexing bijection between `ℕ × ℕ` and antidiagonal divisor pairs
(`fiberEquiv`, `tsum_tsum_succ_eq_tsum_divisors`) and
`sum_moebius_divisors : ∑ d ∈ n.divisors, (μ d : ℂ) = if n = 1 then 1 else 0`.

### Theorem 3.3 — zero-free half-plane

```lean
-- PrimeZeta/ZeroFree.lean
lemma Preal_sigmaStar : Preal sigmaStar = (2 : ℝ) ^ (1 - sigmaStar)
lemma sigmaStar_unique {σ : ℝ} (hσ : 1 < σ) (heq : Preal σ = (2 : ℝ) ^ (1 - σ)) :
    σ = sigmaStar
lemma abs_P_sub_two_cpow_le {s : ℂ} (hs : 1 < s.re) :
    ‖P s - (2 : ℂ) ^ (-s)‖ ≤ Preal s.re - (2 : ℝ) ^ (-s.re)
theorem primeZeta_ne_zero_of_sigmaStar_le {s : ℂ} (hs : sigmaStar ≤ s.re) : P s ≠ 0
```

Here `sigmaStar` is defined from `exists_unique_sigmaStar` via
`Classical.choose`; it satisfies `1 < sigmaStar` (`sigmaStar_gt_one`).
The proof follows the paper: for `σ > 1` we have
`h(σ) = 2^{σ-1} P(σ) = (1/2) ∑_p (2/p)^σ`; the series representation shows
`h` is strictly decreasing, continuous, `h → +∞` as `σ ↓ 1` and `h → 1/2`
as `σ → ∞`.  Hence there is a unique `σ_*` with `h(σ_*) = 1`, i.e.
`P(σ_*) = 2^{1-σ_*}`.  For `Re s > σ_*` the triangle inequality gives
`|P(s)| ≥ 2^{1-σ} − P(σ) > 0`.  The boundary case `Re s = σ_*` is proved by
the equality case of the triangle inequality: if `P(s) = 0`, then all
`p^{-s}` (`p ≥ 3`) have the same argument, which for the primes `3, 5, 7`
implies `s.im * log(5/3) ∈ 2πℤ` and `s.im * log(7/3) ∈ 2πℤ`; a nonzero
imaginary part would give a rational relation between `log(5/3)` and
`log(7/3)`, contradicted by unique factorisation
(`log_relation_int`).  The real case is excluded by `P(σ) > 0`.

Additional real-analysis lemmas used: `Preal_tendsto_nhdsGT_one`
(`P(σ) → +∞` as `σ ↓ 1`) and `hSeries_tendsto_atTop`, `h_tendsto_atTop`.

## Axiom transcript

Command: `LEAN_PATH="$PWD:$LEAN_PATH" lean PrimeZeta.lean` (exit 0). Output:

```
'PrimeZeta.P_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimeZeta.Preal_strictAntiOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimeZeta.logZeta_eq_tsum_P' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimeZeta.P_eq_tsum_moebius_mul_logZeta' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimeZeta.log_riemannZeta_real_eq_tsum_Preal' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimeZeta.Preal_eq_tsum_moebius_mul_log_zeta' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimeZeta.Preal_sigmaStar' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimeZeta.sigmaStar_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimeZeta.abs_P_sub_two_cpow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimeZeta.primeZeta_ne_zero_of_sigmaStar_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Rebuild commands

From `.ultramath/smxvnxt55/m1/`:

```bash
LEAN_PATH="$PWD:$LEAN_PATH" lean -o PrimeZeta/Defs.olean PrimeZeta/Defs.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o PrimeZeta/MobiusLog.olean PrimeZeta/MobiusLog.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o PrimeZeta/ZeroFree.olean PrimeZeta/ZeroFree.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o PrimeZeta/RealForm.olean PrimeZeta/RealForm.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean PrimeZeta.lean
```

Audit:

```bash
grep -rnE "sorry|admit|native_decide|^axiom" PrimeZeta/*.lean PrimeZeta.lean
```

(no matches)

## Limitations / not formalised in this submission

* The numerical decimal expansion `σ_* = 1.77954465354699411644589878696…`
  and rigorous interval bounds for `σ_*` are not proved here; only its
  existence and uniqueness as the root of `P(σ) = 2^{1-σ}`.
* Prop. 3.1 (singular expansions at `1/k` and `ρ/k`), Theorem 3.2 (moments,
  Steinhaus law, annulus, spikes), the zero count of Theorem 3.3, and the
  autocorrelation/spectral measure are not part of direction d1.
* The real partition of `σ_*` uses `Classical.choose`; no computable
  definition or numeric evaluation is provided.
