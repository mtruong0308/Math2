# Swarm smxvnxt55 — member m5 — direction d4

## Autocorrelation / spectral measure of the prime zeta function, and the prime-restricted KK tower identities (§2.4, §3)

**Deliverable.** `PrimeZetaAutocorrelation.lean` (self-contained, only `import Mathlib`).
Every headline statement below is proved unconditionally; the file contains no
`sorry`, `admit`, `native_decide` or declared `axiom`.

### Rebuild / verification command

From the repository root:

```bash
cd .ultramath/smxvnxt55/m5
LEAN_PATH="$PWD:$LEAN_PATH" lean PrimeZetaAutocorrelation.lean
```

Observed result: **exit 0** (Lean 4.33.1, Mathlib prebuilt on `LEAN_PATH`).
The file ends with `#print axioms` commands; their complete output is reproduced below.

### Axiom transcript (verbatim output of `lean PrimeZetaAutocorrelation.lean`)

```
'PrimeZetaSwarm.primeZeta_autocorrelation' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimeZetaSwarm.spectralMeasure_fourier' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimeZetaSwarm.spectralMeasure_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimeZetaSwarm.spectralMeasure_isFiniteMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimeZetaSwarm.spectralMeasure_eq_zero_of_forall_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimeZetaSwarm.spectralMeasure_real_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimeZetaSwarm.autocorrelation_positive_definite' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimeZetaSwarm.Zp_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimeZetaSwarm.Zp_eq'' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimeZetaSwarm.Zp_eq_naive' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimeZetaSwarm.summable_Zp'' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimeZetaSwarm.windingPrimeSum_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimeZetaSwarm.windingFullSum_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimeZetaSwarm.windingPrime_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimeZetaSwarm.windingPrime_ratio_zeta' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimeZetaSwarm.windingPrime_casimir_contrast' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimeZetaSwarm.zetaReal_eq_riemannZeta_re' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Every line is contained in `[propext, Classical.choice, Quot.sound]`.

### Definitions introduced

* `PrimeZetaSwarm.primeZeta : ℂ → ℂ` — the prime zeta function
  `P(s) = ∑_p p^{-s}`, implemented as
  `∑' n : ℕ, if n.Prime then (n : ℂ) ^ (-s) else 0` (the `tsum` has the usual
  value `0` outside `Re s > 1`; on `Re s > 1` it is absolutely convergent by
  `summable_primeZeta`).  `primeZeta_eq_tsum_subtype` identifies it with the
  sum over the subtype `{n : ℕ | n.Prime}`.
* `PrimeZetaSwarm.primeZetaReal : ℝ → ℝ` — the real series
  `P(σ) = ∑_p p^{-σ}`.
* `PrimeZetaSwarm.spectralMeasure (σ : ℝ) : Measure ℝ` — the atomic measure
  `μ_σ = ∑_p p^{-2σ} δ_{log p}` on `ℝ`, indexed over `ℕ` with zero weight off
  the primes:
  `Measure.sum fun n => ENNReal.ofReal (if n.Prime then (n:ℝ)^{-(2σ)} else 0) • δ_{log n}`.
* `PrimeZetaSwarm.Zp (R : ℝ) (s : ℂ) : ℂ` — the prime-restricted spectral zeta
  `Z_p(s) = ∑_{n ∈ ℤ, |n| prime} (n²/R²)^{-s}` (written with the real base
  `|n|²/R² = n²/R²`).
* `PrimeZetaSwarm.windingPrimeSum`, `windingFullSum`, `zetaReal` — the
  prime-restricted winding sum, the full winding sum and the real zeta series.
* `PrimeZetaSwarm.corr`, `corrTrunc` — the autocorrelation function and its
  prime truncations used in the proof.

---

## Statement-by-statement comparison with the paper / note

### §3, final paragraph (note R9, eq. (2.9)): autocorrelation

**Paper / note statement.**

\[
\lim_{T\to\infty}\frac1{2T}\int_{-T}^{T}P(\sigma+i(t+\tau))\,\overline{P(\sigma+it)}\,dt
= \sum_p p^{-2\sigma}e^{-i\tau\log p}=P(2\sigma+i\tau),\qquad \sigma>1,\ \tau\in\mathbb R.
\]

The note adds: equivalently, the spectral measure of `t ↦ P(σ+it)` is the purely
atomic measure `μ_σ = ∑_p p^{-2σ} δ_{log p}` on `ℝ`, of total mass `P(2σ)`.

**Lean statement** (`PrimeZetaAutocorrelation.lean`, line 748):

```lean
theorem primeZeta_autocorrelation (σ τ : ℝ) (hσ : 1 < σ) :
    Tendsto (fun T : ℝ => (1 / (2 * T)) • ∫ t in (-T)..T,
      primeZeta ((σ : ℂ) + Complex.I * ((t + τ : ℝ) : ℂ)) *
        (starRingEnd ℂ) (primeZeta ((σ : ℂ) + Complex.I * (t : ℂ))))
      atTop (𝓝 (primeZeta (((2 * σ : ℝ) : ℂ) + Complex.I * (τ : ℂ))))
```

Here `starRingEnd ℂ` is complex conjugation and `∫ t in (-T)..T` is the
interval (Bochner) integral; the statement is literally the display above.

**Proof shape.**  (i) exact integration of `e^{iλt}`:
`integral_exp_I_linear` gives `∫_{-T}^T e^{iλt} dt = 2T` for `λ = 0` and
`(e^{iλT}-e^{-iλT})/(iλ)` otherwise; (ii) for a fixed cutoff `N`, the
truncated product is a finite double sum (`truncP_mul_conj_eq`,
`integral_truncP_mul_conj`), and termwise `T → ∞` (`tendsto_scaled_integral_truncP_term`,
`tendsto_scaled_integral_truncP`) leaves the diagonal `∑_{p<N} p^{-2σ}e^{-iτ log p}`;
the off-diagonal frequencies vanish because for distinct primes `p ≠ q`,
`log q - log p ≠ 0` (injectivity of `Real.log` on `(0,∞)`; equivalently unique
factorisation); (iii) the uniform tail estimate
`dist_corr_corrTrunc_le` (`≤ 2 P(σ) tail_N + tail_N²`) and
`tendsto_tailPrimeZetaReal` let `N → ∞`, and
`diagSum_eq_truncP`/`tendsto_truncP` identify the diagonal limit with
`P(2σ+iτ)`.

### Spectral measure (paper §3 final paragraph; note R9)

**Lean statements.**

* Definition (line 826):
  ```lean
  noncomputable def spectralMeasure (σ : ℝ) : Measure ℝ :=
    Measure.sum fun n : ℕ =>
      ENNReal.ofReal (if n.Prime then (n : ℝ) ^ (-(2 * σ)) else 0) •
        Measure.dirac (Real.log (n : ℝ))
  ```
* Fourier transform (line 864):
  ```lean
  lemma spectralMeasure_fourier (σ τ : ℝ) (hσ : 1 < σ) :
      ∫ x : ℝ, Complex.exp (((-(τ * x)) : ℝ) * Complex.I) ∂(spectralMeasure σ) =
        primeZeta (((2 * σ : ℝ) : ℂ) + Complex.I * (τ : ℂ))
  ```
  i.e. `∫ e^{-iτx} dμ_σ(x) = P(2σ+iτ)`.
* Total mass / finiteness (lines 840, 858, 1255):
  ```lean
  lemma spectralMeasure_univ (σ : ℝ) (hσ : 1 < σ) :
      spectralMeasure σ Set.univ = ENNReal.ofReal (primeZetaReal (2 * σ))
  lemma spectralMeasure_isFiniteMeasure (σ : ℝ) (hσ : 1 < σ) :
      IsFiniteMeasure (spectralMeasure σ)
  lemma spectralMeasure_real_univ (σ : ℝ) (hσ : 1 < σ) :
      (spectralMeasure σ).real Set.univ = primeZetaReal (2 * σ)
  ```
* Pure atomicity (line 1240):
  ```lean
  lemma spectralMeasure_eq_zero_of_forall_not_mem (σ : ℝ) {s : Set ℝ}
      (hs : ∀ n : ℕ, n.Prime → Real.log (n : ℝ) ∉ s) :
      spectralMeasure σ s = 0
  ```
* Positive definiteness of the autocorrelation (line 1263):
  ```lean
  theorem autocorrelation_positive_definite (σ : ℝ) (hσ : 1 < σ)
      {ι : Type*} [Fintype ι] (τ : ι → ℝ) (c : ι → ℂ) :
      0 ≤ (∑ i : ι, ∑ j : ι,
        c i * (starRingEnd ℂ) (c j) *
          primeZeta (((2 * σ : ℝ) : ℂ) + Complex.I * ((τ i - τ j : ℝ) : ℂ))).re
  ```
  proved by rewriting the double sum as
  `∫ |∑_i c_i e^{-iτ_i x}|² dμ_σ(x) ≥ 0`.

### §2.4, Proposition 2.13 (prime spectral zeta)

**Paper statement.**

\[
Z_p(s):=\sum_{\substack{n\in\mathbb Z\\ |n|\ \mathrm{prime}}}\Big(\frac{n^2}{R^2}\Big)^{-s}
=2R^{2s}P(2s),\qquad \Re s>\tfrac12,
\]
absolutely convergent for `Re s > 1/2`.

**Lean statements** (lines 947, 980, 1020, 1032):

```lean
noncomputable def Zp (R : ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℤ, if n.natAbs.Prime then
    ((((n.natAbs : ℝ) ^ 2 / R ^ 2 : ℝ)) : ℂ) ^ (-s) else 0

theorem Zp_eq (R : ℝ) (hR : 0 < R) (s : ℂ) (hs : 1 < (2 * s).re) :
    Zp R s = 2 * (R : ℂ) ^ (2 * s) * primeZeta (2 * s)

theorem Zp_eq' (R : ℝ) (hR : 0 < R) (s : ℂ) (hs : (1 / 2 : ℝ) < s.re) :
    Zp R s = 2 * (R : ℂ) ^ (2 * s) * primeZeta (2 * s)

lemma summable_Zp' (R : ℝ) (hR : 0 < R) (s : ℂ) (hs : (1 / 2 : ℝ) < s.re) :
    Summable fun n : ℤ => if n.natAbs.Prime then
      ((((n.natAbs : ℝ) ^ 2 / R ^ 2 : ℝ)) : ℂ) ^ (-s) else 0
```

`Zp_eq'` is the literal `Re s > 1/2` form; `summable_Zp'` is absolute
convergence.  `Zp_eq_naive` proves that the definition of `Zp` agrees with the
literal complex summand `((n : ℂ)^2 / (R : ℂ)^2)^(-s)`; the base uses
`|n|² = n²`, so it is exactly `(n²/R²)^{-s}`.

### §2.4, Proposition 2.15 (winding-prime contrast)

**Paper statement.**

\[
\sum_{\substack{w\in\mathbb Z\\ |w|\ \mathrm{prime}}}|wL|^{-D}=\frac{2P(D)}{L^D},
\qquad
\frac{E_{\mathrm{Cas}}^{\mathrm{wind}}}{V_{D-2}}
=C_D\,\frac{P(D)}{\zeta(D)}\,L^{-(D-1)},
\]
finite for `D > 1`; the proof uses `∑_{w≠0}|wL|^{-D} = 2ζ(D)L^{-D}`.

**Lean statements** (lines 1114, 1151, 1193, 1204, 1224, 1231):

```lean
theorem windingPrimeSum_eq (D L : ℝ) (hD : 1 < D) (hL : 0 < L) :
    windingPrimeSum D L = 2 * primeZetaReal D / L ^ D

theorem windingFullSum_eq (D L : ℝ) (hD : 1 < D) (hL : 0 < L) :
    windingFullSum D L = 2 * zetaReal D / L ^ D

lemma zetaReal_eq_riemannZeta_re (D : ℝ) (hD : 1 < D) :
    zetaReal D = (riemannZeta (D : ℂ)).re

theorem windingPrime_ratio (D L : ℝ) (hD : 1 < D) (hL : 0 < L) :
    windingPrimeSum D L / windingFullSum D L = primeZetaReal D / zetaReal D

theorem windingPrime_ratio_zeta (D L : ℝ) (hD : 1 < D) (hL : 0 < L) :
    windingPrimeSum D L / windingFullSum D L = primeZetaReal D / (riemannZeta (D : ℂ)).re

theorem windingPrime_casimir_contrast (C D L : ℝ) (hD : 1 < D) (hL : 0 < L) :
    (C * L ^ (-(D - 1))) * (windingPrimeSum D L / windingFullSum D L) =
      C * (primeZetaReal D / (riemannZeta (D : ℂ)).re) * L ^ (-(D - 1))
```

The last line is the paper's Casimir contrast: if the full massless Casimir
energy per transverse volume is `C L^{-(D-1)}`, the prime-winding restriction
multiplies it by `P(D)/ζ(D)`, giving `C (P(D)/ζ(D)) L^{-(D-1)}`.
`windingFullSum` is `∑' w : ℤ, |wL|^{-D}` (the `w=0` term is `0` for `D>0`),
and `zetaReal D = ∑_{n≥1} n^{-D}` is identified with `(riemannZeta D).re`.

### Definition of `P` and summability (problem item 0, definition part)

`primeZeta` is `∑_p p^{-s}`; absolute convergence for `Re s > 1` is
`summable_primeZeta` / `summable_norm_cpow_prime`, and
`primeZeta_eq_tsum_subtype` gives the paper's `∑_p` notation.
The Möbius–log identity `P(s) = Σ_{k≥1} (μ(k)/k) log ζ(ks)` is **not** proved
here: it belongs to direction d1 (member m1).

---

## Scope / what is NOT in this file

This file covers direction d4 only: the autocorrelation/spectral-measure block
of §3 and the two §2.4 propositions (2.13, 2.15).  It does **not** prove:

* the Möbius–log representation (eq. (2.11)) — direction d1;
* Proposition 3.1 (singular expansions at `1/k` and `ρ/k`) — direction d5;
* Theorem 3.2(1)–(3),(5) (almost periodicity, Kronecker density, annulus,
  Steinhaus law, moments, spikes) — directions d2/d3/d6/d7/d8;
* Theorem 3.3 (zero-free half-plane and the four numerical zeros) — d1/d6;
* Theorem 2.14 (Estermann natural boundary at `Re s = 0`) — not formalised.

No `sorry`, `admit`, `native_decide` or `axiom` occurs in the deliverable file.

## Main internal lemmas (proof map)

* `integral_exp_I_linear`, `tendsto_scaled_integral_exp_zero`,
  `tendsto_scaled_integral_exp_ne_zero` — exact integral and limit for `e^{iλt}`.
* `truncP_eq_sum_exp`, `conj_truncP_eq_sum_exp`, `truncP_mul_conj_eq`,
  `integral_truncP_mul_conj`, `tendsto_scaled_integral_truncP` — finite-prime
  truncation of the autocorrelation and its `T → ∞` limit.
* `norm_primeZeta_sub_truncP_le`, `tendsto_tailPrimeZetaReal`,
  `continuous_primeZeta_vertical`, `dist_corr_corrTrunc_le` — uniform tails and
  continuity, giving the `N → ∞` passage.
* `diagSum_eq_truncP` — diagonal sum equals `truncP N (2σ+iτ)`.
* `spectralMeasure_fourier` — Fourier transform of `μ_σ`.
* `cpow_sq_div_eq`, `summable_Zp`, `Zp_eq` — Prop. 2.13.
* `windingPrimeSum_eq`, `windingFullSum_eq`, `zetaReal_eq_riemannZeta_re`,
  `windingPrime_ratio_zeta`, `windingPrime_casimir_contrast` — Prop. 2.15.
