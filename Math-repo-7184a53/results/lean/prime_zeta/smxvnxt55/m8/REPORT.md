# REPORT — Direction d7 (member m8, swarm smxvnxt55)

## Scope and result

**Paper §3, Theorem 3.2(1)** (and note `results/kk-prime-zeta-value-distribution.md`
R1, R2(a),(b), plus the mean-square consequence of R2(c)):

> For `σ > 1`, `t ↦ P(σ + i t)` (where `P(s) = ∑_p p^{-s}`) is Bohr almost periodic
> with spectrum `{log p}`; the numbers `log p` are `ℚ`-linearly independent.

Everything is formalised in Lean 4.33.1 against Mathlib, with no `sorry`, `admit`,
`native_decide`, or `axiom` declarations; all `#print axioms` outputs are contained in
`[propext, Classical.choice, Quot.sound]`.

## Definitions introduced (all explicit)

* `KKPrimeZeta.primeZeta (s : ℂ) : ℂ := ∑' p : Nat.Primes, Complex.exp (-s * (Real.log (p : ℝ) : ℂ))`
  — the prime zeta function `P(s) = Σ_p p^{-s}` (`Basic.lean`).
* `KKPrimeZeta.primeZetaLine (σ t : ℝ) : ℂ := primeZeta ((σ : ℂ) + Complex.I * (t : ℂ))`
  — the vertical-line function `t ↦ P(σ + i t)` (`Basic.lean`).
* `KKPrimeZeta.IsTrigPoly (T : ℝ → ℂ) : Prop` — finite complex linear combination of
  `t ↦ exp(i ω t)` with real frequencies (`BohrAP.lean`).
* `KKPrimeZeta.BohrAlmostPeriodic (f : ℝ → ℂ) : Prop :=
  ∀ ε > 0, ∃ T, IsTrigPoly T ∧ ∀ t, ‖f t - T t‖ < ε`
  — exactly the uniform-approximation definition used in note R2(a) (`BohrAP.lean`).
* `KKPrimeZeta.HasBohrCoeff (f : ℝ → ℂ) (lam : ℝ) (c : ℂ) : Prop` —
  `Tendsto (fun T => (1/(2T)) ∫_{-T}^{T} f(t) exp(i lam t) dt) atTop (𝓝 c)`
  (`BohrAP.lean`). `KKPrimeZeta.BohrSpectrum f := {lam | ∃ c ≠ 0, HasBohrCoeff f lam c}`.
  The `+i lam t` convention is chosen so that `P(σ+it) = Σ_p p^{-σ} e^{-it log p}` has
  coefficient `p^{-σ}` at `lam = log p` (paper wording `{log p}`); see sign remark below.

## Main formalised statements

`Main.lean`:

```lean
theorem theorem_3_2_part1_full (σ : ℝ) (hσ : 1 < σ) :
    BohrAlmostPeriodic (primeZetaLine σ) ∧
    (∀ p : Nat.Primes,
      HasBohrCoeff (primeZetaLine σ) (Real.log (p : ℝ)) ((((p : ℝ) ^ (-σ) : ℝ) : ℂ))) ∧
    (∀ lam : ℝ, (∀ p : Nat.Primes, lam ≠ Real.log (p : ℝ)) →
      HasBohrCoeff (primeZetaLine σ) lam 0) ∧
    BohrSpectrum (primeZetaLine σ) = {lam : ℝ | ∃ p : Nat.Primes, lam = Real.log (p : ℝ)} ∧
    LinearIndependent ℚ (fun p : Nat.Primes => (Real.log (p : ℝ) : ℝ))
```

Supporting theorems (names are in namespace `KKPrimeZeta`):

* `tendstoUniformly_primeZetaLine (σ : ℝ) (hσ : 1 < σ) :
  TendstoUniformly (fun N t => primeZetaLinePartial σ N t) (fun t => primeZetaLine σ t) atTop`
  — uniform convergence of the finite prime truncations on the vertical line
  (Weierstrass M-test), `Basic.lean`.
* `bohrAlmostPeriodic_primeZetaLine (σ : ℝ) (hσ : 1 < σ) :
  BohrAlmostPeriodic (primeZetaLine σ)` — `PrimeAP.lean`.
* `hasBohrCoeff_primeZetaLine_at_log` and `hasBohrCoeff_primeZetaLine_of_not_log`
  — the coefficients `p^{-σ}` at `log p` and `0` at every other frequency
  (`PrimeAP.lean`; in particular the constant term is `0`).
* `bohrSpectrum_primeZetaLine (σ : ℝ) (hσ : 1 < σ) :
  BohrSpectrum (primeZetaLine σ) = {lam | ∃ p : Nat.Primes, lam = Real.log (p : ℝ)}`
  — `PrimeAP.lean`.
* `log_primes_linearIndependent :
  LinearIndependent ℚ (fun p : Nat.Primes => (Real.log (p : ℝ) : ℝ))`
  — `LogIndependence.lean`; also `log_primes_int_relation_zero`,
  `log_primes_rat_relation_zero`, and `log_primes_int_combination_eq` (unique integer
  coefficients for integer combinations of `log p`).
* `bohrSpectrumMinus_primeZetaLine` — the same spectrum under the note's literal
  `e^{-i lam t}` integral convention: it equals `{-log p : p prime}` (`PrimeAP.lean`).

### Sign convention remark (note R2(b))

The note's R2(b) writes the Bohr coefficient as
`lim_T (1/2T) ∫_{-T}^T f_σ(t) e^{-iλt} dt`. With `f_σ(t) = P(σ+it) = Σ_p p^{-σ} e^{-it log p}`
this coefficient is nonzero at `λ = -log p` (not `+log p`), with value `p^{-σ}`.
The paper's Theorem 3.2(1) only states the spectrum as `{log p}`. We formalise both:
the `+i λ t` convention gives `BohrSpectrum = {log p}` (`bohrSpectrum_primeZetaLine`),
and the literal `e^{-i λ t}` convention gives `{-log p}` (`bohrSpectrumMinus_primeZetaLine`).

### Bonus: mean square (R2(c) consequence)

`MeanSquare.lean` proves the finite-truncation limit
`tendsto_finite_meanSquare`
and, passing to the limit using uniform convergence,

```lean
theorem tendsto_meanSquare_primeZetaLine (σ : ℝ) (hσ : 1 < σ) :
    Tendsto (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T, ‖primeZetaLine σ t‖ ^ 2)
      atTop (𝓝 (∑' p : Nat.Primes, primeAmp (2 * σ) p))
```

with `primeAmp_tsum_eq_re_primeZeta` identifying `∑'_p p^{-2σ}` with `P(2σ)` (real part).
The exact finite-`T` off-diagonal formula (2.1) of the note is not formalised.

## Not included in this direction

* Density of the flow `t ↦ (p^{-it})_p` in `∏_p S¹` (Kronecker) is the parallel
  direction d3 (member m2; see `.ultramath/smxvnxt55/m2/Kronecker.lean` on the board).
  We prove the `ℚ`-linear independence hypothesis of Kronecker's theorem.
* Steinhaus law distribution, moments, zero-free half-plane, zeros, singular expansions
  are other directions on the board.

## Files (all in this directory)

| file | content |
|---|---|
| `Basic.lean` | `P(s)`, vertical-line functions, summability, finite truncations, uniform convergence, tail bound |
| `Avg.lean` | mean values `(1/2T) ∫_{-T}^T e^{i μ t} dt → δ_{μ,0}` |
| `BohrAP.lean` | trigonometric polynomials, Bohr coefficients, spectrum, Bohr almost periodicity, linearity/averaging lemmas |
| `Transfer.lean` | Bohr coefficients pass to uniform limits |
| `PrimeAP.lean` | trigonometric-polynomial approximation of prime truncations, coefficient computation, main Theorem 3.2(1) results, minus-convention spectrum |
| `LogIndependence.lean` | `ℚ`-linear independence of `{log p}`, integer/ration relation and uniqueness |
| `MeanSquare.lean` | finite truncation and infinite mean-square limit `→ P(2σ)` |
| `Main.lean` | package theorem + `#print axioms` transcript |

## Rebuild command (from this directory)

```bash
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -o Basic.olean Basic.lean
lean -o Avg.olean Avg.lean
lean -o BohrAP.olean BohrAP.lean
lean -o Transfer.olean Transfer.lean
lean -o PrimeAP.olean PrimeAP.lean
lean -o LogIndependence.olean LogIndependence.lean
lean -o MeanSquare.olean MeanSquare.lean
lean -o Main.olean Main.lean
```

Verification run: `lean File.lean` exits `0` (empty output) for each of
`Basic`, `Avg`, `BohrAP`, `Transfer`, `PrimeAP`, `LogIndependence`, `MeanSquare`;
`lean Main.lean` exits `0` and prints the axiom transcript below.

## Axiom transcript (`lean Main.lean`)

```
'KKPrimeZeta.theorem_3_2_part1_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKPrimeZeta.bohrAlmostPeriodic_primeZetaLine' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKPrimeZeta.bohrSpectrum_primeZetaLine' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKPrimeZeta.hasBohrCoeff_primeZetaLine_at_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKPrimeZeta.log_primes_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKPrimeZeta.tendstoUniformly_primeZetaLine' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKPrimeZeta.tendsto_meanSquare_primeZetaLine' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKPrimeZeta.tendsto_finite_meanSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKPrimeZeta.bohrSpectrumMinus_primeZetaLine' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKPrimeZeta.log_primes_int_combination_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```
