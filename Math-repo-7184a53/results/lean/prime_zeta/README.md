# The prime zeta function — swarm `smxvnxt55`

Folded 20 December 2026 from `.ultramath/smxvnxt55/` (three accepted directions:
m1, m5, m8; five directions — m7 moments, m2 range closure, m6 singular expansions,
m3 zeros, m4 Steinhaus smoothness — ended without a solution and are not folded).
Every file compiles with `lean File.lean` (exit 0), contains no `sorry`, `admit`,
`native_decide` or `axiom`, and every `#print axioms` line is contained in
`[propext, Classical.choice, Quot.sound]`.  Each member directory carries its own
`REPORT.md`.

| dir | direction | files |
|---|---|---|
| `smxvnxt55/m1/` | prime zeta base layer: definition, Möbius–log (2.11), zero-free half-plane (Thm 3.3) | `PrimeZeta.lean`, package `PrimeZeta/{Defs,MobiusLog,ZeroFree,RealForm}.lean` (namespace `PrimeZeta`) |
| `smxvnxt55/m5/` | autocorrelation / spectral measure, Props 2.13 and 2.15 | `PrimeZetaAutocorrelation.lean` (namespace `PrimeZetaSwarm`) |
| `smxvnxt55/m8/` | Bohr almost periodicity and spectrum (Thm 3.2(1)), mean square | `Basic.lean`, `Avg.lean`, `BohrAP.lean`, `Transfer.lean`, `PrimeAP.lean`, `LogIndependence.lean`, `MeanSquare.lean`, `Main.lean` (namespace `KKPrimeZeta`) |

## What is proved

* **m1 — base layer and zero-free half-plane.**  `PrimeZeta.P s = ∑' p : Nat.Primes,
  p^{−s}` with `analyticOn_P : AnalyticOn ℂ P {s | 1 < Re s}` and `P_ofReal`;
  `logZeta s = Σ_p −log(1 − p^{−s})` with `exp_logZeta : exp(logZeta s) = riemannZeta s`
  (the Euler-product branch: `Complex.log ∘ ζ` is not holomorphic on `Re s > 1`);
  `logZeta_eq_tsum_P : logZeta s = Σ_n P((n+1)s)/(n+1)`;
  `P_eq_tsum_moebius_mul_logZeta : P s = Σ_k μ(k+1)/(k+1) · logZeta((k+1)s)` for
  `1 < Re s` (eq. (2.11)) and the real forms `log_riemannZeta_real_eq_tsum_Preal`,
  `Preal_eq_tsum_moebius_mul_log_zeta`; `sigmaStar` with `sigmaStar_gt_one`,
  `Preal_sigmaStar : P(σ*) = 2^{1−σ*}`, `sigmaStar_unique`;
  `abs_P_sub_two_cpow_le : ‖P s − 2^{−s}‖ ≤ P(σ) − 2^{−σ}`; and
  `primeZeta_ne_zero_of_sigmaStar_le : σ* ≤ Re s → P s ≠ 0` (the boundary case
  `Re s = σ*` via equality in the triangle inequality at p = 3, 5, 7 and log-independence
  of 5/3, 7/3).  `σ*` is noncomputable (`Classical.choose`); no decimal value or interval
  bound is claimed.
* **m5 — autocorrelation and spectral measure.**
  `primeZeta_autocorrelation : 1 < σ → Tendsto (fun T => (1/(2T)) • ∫ t in (-T)..T,
  P(σ+i(t+τ)) conj(P(σ+it))) atTop (𝓝 (P(2σ+iτ)))`;
  `spectralMeasure σ = Σ_p p^{−2σ} δ_{log p}` with
  `spectralMeasure_fourier : ∫ e^{−iτx} dμ_σ = P(2σ+iτ)`, `spectralMeasure_univ`
  (total mass `P(2σ)`), finiteness, pure atomicity, `autocorrelation_positive_definite`;
  `Zp_eq' : Zp R s = 2 R^{2s} P(2s)` for `Re s > 1/2` with `summable_Zp'`;
  `windingPrimeSum_eq`, `windingFullSum_eq`, `windingPrime_ratio_zeta`,
  `windingPrime_casimir_contrast` (Props 2.13, 2.15).
* **m8 — Bohr almost periodicity.**  `theorem_3_2_part1_full : 1 < σ →
  BohrAlmostPeriodic (primeZetaLine σ) ∧ (∀ p, HasBohrCoeff (primeZetaLine σ) (log p)
  (p^{−σ})) ∧ (∀ λ ∉ {log p}, HasBohrCoeff (primeZetaLine σ) λ 0) ∧
  BohrSpectrum (primeZetaLine σ) = {log p} ∧ LinearIndependent ℚ (fun p ↦ log p)`;
  `tendstoUniformly_primeZetaLine` (Weierstrass truncations), `bohrSpectrumMinus_primeZetaLine`
  (`{−log p}` under the note's literal `e^{−iλt}` convention),
  `tendsto_meanSquare_primeZetaLine : (1/T) ∫_0^T ‖P(σ+it)‖² → Σ_p p^{−2σ}`.

## Caveats and conventions

* `log ζ` is the Euler-product branch `logZeta`; the principal `Complex.log ∘ ζ` is not
  holomorphic on `Re s > 1`.
* Sign convention: the note's R2(b) integral with `e^{−iλt}` gives the spectrum
  `{−log p}`; the paper's Theorem 3.2(1) states `{log p}`.  Both are formalised.
* `Zp` is defined through `|n|²/R² = n²/R²`; `Zp_eq_naive` records agreement with the
  literal summand `((n : ℂ)²/(R : ℂ)²)^{−s}`.
* Not formalised in this round: the Möbius–log identity is m1's; Prop. 3.1, parts
  (2)–(5) of Thm 3.2, the four-zero count of Thm 3.3 and the Estermann boundary are not.
