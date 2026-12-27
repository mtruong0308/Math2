# REPORT — unconditional proof of `WeilArch.GaussDigamma`

## Outcome

`WeilArch.GaussDigamma` is proved **unconditionally** (no remaining hypothesis),
hence so are:

* `Arch.GaussDigammaIntegral` (the version including integrability of `archK`),
* `WeilEF.ArchimedeanIdentity` (the archimedean identity (4.3)),
* `WeilArch.archimedeanIdentity_general` (the `x`-space identity (4.3) for
  compactly supported even test functions).

The final theorems are in namespace `WeilArch`:

```lean
theorem gaussDigamma_proved : WeilArch.GaussDigamma
theorem archimedeanIdentity_unconditional : WeilEF.ArchimedeanIdentity
theorem gaussDigammaIntegral_proved : Arch.GaussDigammaIntegral
theorem archimedeanIdentity_general_unconditional {g : ℝ → ℝ} (hg : WeilEF.EvenRealTest g)
    {L : ℝ} (hL : 0 < L) (hsupp : ∀ u : ℝ, 2 * L < |u| → g u = 0) :
    WeilEF.archIntegral g = WeilEF.archX g L
```

`WeilArch.GaussDigamma` is exactly the target statement:

```lean
∀ t : ℝ,
  (Complex.digamma (1 / 4 + (t / 2 : ℂ) * Complex.I)).re =
    -Real.eulerMascheroniConstant +
      ∫ x : ℝ in Set.Ioi (0 : ℝ), Arch.archK t x
```

Thus the archimedean identity (4.3) of `results/kk-weil-explicit-formula.md`
(R5 Lemma 4.1) and `results/lean/weil_positivity/leftovers/m3_archimedean/WeilArchimedeanIdentity.lean`
is unconditional.

## Files

* `Gauss.lean` — the proof, `import Base`; namespaces `GaussProof` and `WeilArch`.
* `Base.lean` — verbatim copy of
  `results/lean/weil_positivity/leftovers/m3_archimedean/WeilArchimedeanIdentity.lean`
  (the repository is read-only; the copy is only used to provide `Base.olean` on `LEAN_PATH`).
* `Base.olean` — compiled copy of `Base.lean`.
* `GaussDigammaUnconditional.lean` — single-file standalone version: the text of
  `Base.lean` followed by the text of `Gauss.lean` (with `import Base` removed).
  It contains the target definitions and the complete proof in one file.

No `sorry`, `admit`, `native_decide` or user `axiom` occurs in any file.

## Rebuild commands

Standalone (only Mathlib on `LEAN_PATH`; exit 0):

```bash
cd .ultramath/smxv6hr2s/m4
timeout 600 lean GaussDigammaUnconditional.lean
```

Modular (exit 0):

```bash
cd .ultramath/smxv6hr2s/m4
lean -o Base.olean Base.lean
LEAN_PATH="$PWD:$LEAN_PATH" timeout 300 lean Gauss.lean
```

Observed: both commands exit 0. The standalone run takes about 22 s.

## Axioms output

Tail of `lean Gauss.lean` (modular file):

```
'WeilArch.gaussDigamma_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilArch.archimedeanIdentity_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilArch.gaussDigammaIntegral_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilArch.archimedeanIdentity_general_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The standalone file prints the same four lines with `choice` in place of
`Classical.choice` (identical axiom set):
`[propext, choice, Quot.sound]`.

## Proof outline

### 1. Complex digamma series representation

For `0 < z.re`,

```lean
Complex.digamma z = -(Real.eulerMascheroniConstant : ℂ) +
  ∑' j : ℕ, (((j : ℂ) + 1)⁻¹ - (z + (j : ℂ))⁻¹)
```

(`GaussProof.digamma_eq_series`).  Proof:

* Euler's limit formula `Complex.GammaSeq_eq_approx_Gamma_integral` writes
  `GammaSeq z n = ∫ x in 0..n, (1 - x/n)^n x^(z-1)`.
  Comparing with `Complex.Gamma_eq_integral` and using dominated convergence
  (`tendsto_integral_gammaSeqFactor_bound`, `norm_GammaSeq_sub_Gamma_le`) gives
  local uniform convergence `GammaSeq n → Gamma` on the right half-plane
  (`GammaSeq_tendstoLocallyUniformlyOn`).
* `Complex.logDeriv_tendsto` then gives
  `logDeriv (GammaSeq · n) z → digamma z`.
* For `n ≠ 0`, `logDeriv_GammaSeq` computes
  `logDeriv (GammaSeq · n) z = log n - ∑_{j=0}^n 1/(z+j)`.
* Writing `∑_{j=0}^n 1/(z+j)` via `1/(j+1) - (1/(j+1) - 1/(z+j))` and
  using `Real.tendsto_harmonic_sub_log` yields the series
  (`tendsto_log_sub_harmonic_complex`, `sum_range_inv_nat_cast`).
* `summable_digammaSeries` proves summability of the series by comparison
  with `∑ 1/j²`.

### 2. Complex archimedean kernel and geometric expansion

Let `Zt t = 1/4 + (t/2 : ℂ) * Complex.I` and define

```lean
archComplexK t x = 2 * (exp (-2 x) - exp (-2 (Zt t) x)) / (1 - exp (-2 x)).
```

Then

```lean
∫ x in Ioi 0, archComplexK t x =
  ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (Zt t + (n : ℂ))⁻¹)
```

(`integral_archComplexK_eq_tsum`).  Proof: expand
`1/(1 - exp (-2x)) = ∑ exp (-2nx)`, compute each term with
`integral_exp_mul_complex_Ioi`, and interchange summation/integration by
dominated convergence (`tendsto_integral_sum_Gterm`) using
`‖archComplexK t x‖ ≤ (3 + 2|t|)(x + 1/2) exp(-x/2)`.

Taking real parts uses `archComplexK_re`:
`(archComplexK t x).re = Arch.archK t x` for `x > 0`.

### 3. Assembly

Take real parts in `digamma_eq_series (Zt t)` (`simp` with
`Complex.add_re`, `Complex.ofReal_re`), identify the resulting real part of
the series with the complex integral via `integral_archComplexK_eq_tsum t`,
and commute `re` with the integral (`Complex.reCLM.integral_comp_comm`) using
`archComplexK_re` pointwise; this proves `WeilArch.gaussDigamma_proved`.
The corollaries follow immediately from
`WeilArch.archimedeanIdentity_from_gauss`, `WeilArch.gaussDigamma_iff_arch`
and `WeilArch.archimedeanIdentity_general`.

## Theorems/lemmas in `Gauss.lean`

Namespace `GaussProof`:

* `gammaSeqFactor` (def), `measurable_gammaSeqFactor`, `continuous_gammaSeqFactor`
* `GammaSeq_eq_integral_Ioi`, `Gamma_eq_integral_Ioi`
* `abs_gammaSeqFactor_sub_exp_le`, `tendsto_gammaSeqFactor`,
  `tendsto_integral_gammaSeqFactor_bound`
* `abs_gammaSeqFactor_le_one`, `rpow_sub_one_le_add_of_le`,
  `norm_GammaSeq_sub_Gamma_le`
* `differentiableOn_GammaSeq`, `GammaSeq_tendstoLocallyUniformlyOn`
* `logDeriv_const_cpow`, `logDeriv_add_const`, `logDeriv_GammaSeq`
* `GammaSeq_logDeriv_tendsto_digamma`
* `summable_digammaSeries`, `sum_range_inv_nat_cast`,
  `tendsto_log_sub_harmonic_real`, `tendsto_log_sub_harmonic_complex`,
  `digamma_eq_series`
* `Zt` (def), `Zt_re`, `Zt_re_pos`, `two_mul_Zt`, `exp_neg_two_Zt_mul`,
  `exp_neg_two_mul_eq`, `norm_exp_neg_two_mul_sub_exp_neg_two_Zt_mul`
* `Gterm` (def), `archComplexK` (def), `integral_exp_factor`,
  `integral_Gterm`, `sum_Gterm_eq`, `norm_geom_sum_le`,
  `norm_archComplexK_le`, `norm_sum_Gterm_le`, `integrable_Gterm`,
  `tendsto_sum_Gterm`, `integrable_bound_arch`,
  `tendsto_integral_sum_Gterm`, `integral_archComplexK_eq_tsum`,
  `archComplexK_re`, `integrable_archComplexK`

Namespace `WeilArch`:

* `gaussDigamma_proved : WeilArch.GaussDigamma`
* `archimedeanIdentity_unconditional : WeilEF.ArchimedeanIdentity`
* `gaussDigammaIntegral_proved : Arch.GaussDigammaIntegral`
* `archimedeanIdentity_general_unconditional` (as above)

## Hypotheses

None.  Every theorem above is proved in Lean from Mathlib and the definitions
in `Base.lean`; the only axioms are Lean's standard `[propext, Classical.choice, Quot.sound]`.
