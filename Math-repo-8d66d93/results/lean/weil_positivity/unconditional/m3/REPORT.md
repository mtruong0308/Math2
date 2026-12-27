# m3 — Gauss's digamma representation via the Beta pole (unconditional)

## Outcome

`WeilArch.GaussDigamma` is proved **unconditionally** (no hypotheses), and therefore so are
`Arch.GaussDigammaIntegral`, `WeilEF.ArchimedeanIdentity` (the x-space archimedean identity
(4.3)/(4.5) of the Weil explicit formula), and the unconditional forms of the prime-only
formula and the Weil criterion recorded in `WeilArchimedeanIdentity.lean`.

No `sorry`, `admit`, `native_decide`, or new `axiom` occurs in any deliverable file.

## Files

* `GaussBeta.lean` — standalone (`import Mathlib` only): the whole proof of Gauss's
  representation and its real form at `z = 1/4 + i t/2`. Compiles with `lean GaussBeta.lean`.
* `GaussDigamma.lean` — standalone (`import Mathlib` only): `GaussBeta.lean`, followed by the
  read-only target file `WeilArchimedeanIdentity.lean` (copied verbatim here so that the final
  file has no local imports), followed by the assembly theorems that discharge `GaussDigamma`.
  Compiles with `lean GaussDigamma.lean`.
* `WeilArchimedeanIdentity.lean` — verbatim copy of
  `results/lean/weil_positivity/leftovers/m3_archimedean/WeilArchimedeanIdentity.lean`, used to
  build `GaussDigamma.lean`.
* `GaussDigammaGaussian.lean` — standalone (`import Mathlib` only): the read-only sources
  `weil_explicit_formula.lean` and `leftovers/m6_gaussian/GaussianWeil.lean` concatenated
  with `GaussBeta.lean` and a short assembly. It proves `GaussianWeil.GaussDigammaCosine`
  (the same (4.5) statement in the m6 Gaussian file) and discharges it in
  `GaussianWeil.archIntegral_gauss`, `GaussianWeil.gaussianExplicitFormula_iff_archXFull`,
  and `GaussianWeil.tendsto_Qtrunc_gauss`. Compiles with `lean GaussDigammaGaussian.lean`.

## Rebuild

```
cd <repo>/.ultramath/smxv6hr2s/m3
lean GaussBeta.lean             # exit 0
lean GaussDigamma.lean          # exit 0
lean GaussDigammaGaussian.lean  # exit 0
```

No `LEAN_PATH` extension is needed: all three files import only Mathlib.

## Proof idea (Beta-function / pole comparison)

For `z : ℂ` with `0 < Re z`:

1. `tendsto_Gamma_sub_inv`: `Γ(w) - 1/w → -γ` as `w → 0` (from
   `Complex.hasDerivAt_Gamma_one` and `Γ(w+1) = w Γ(w)`).
2. `hasDerivAt_h`: for `h(w) = Γ(z) Γ(w+1) / Γ(z+w)`, `h(0) = 1` and
   `h'(0) = -γ - ψ(z)`. Hence, using `Γ(w) = Γ(w+1)/w` and the Beta–Gamma relation
   `Beta(z,w) = Γ(z)Γ(w)/Γ(z+w)`,
   `Beta(z,w) - 1/w = (h(w)-1)/w → -γ - ψ(z)` as `w → 0`
   (`tendsto_beta_sub_inv_complex`, `tendsto_beta_sub_inv_real`).
3. `betaIntegral_sub_inv_eq_integral`: for `Re w > 0`,
   `Beta(z,w) - 1/w = ∫_0^1 (x^(z-1) - 1) (1-x)^(w-1) dx`.
4. `tendsto_betaIntegral_diff`: dominated convergence as `w = ε → 0+` gives
   `Beta(z,w) - 1/w → ∫_0^1 (x^(z-1) - 1)/(1-x) dx = -∫_0^1 (1 - x^(z-1))/(1-x) dx`.
   The dominating function is `M (x^(Re z - 1) + 1)` (`norm_integrand_le`,
   `integrableOn_bound`), integrable on `(0,1)` because `Re z > 0`.
5. `gauss_digamma_complex`:
   `ψ(z) = -γ + ∫_0^1 (1 - x^(z-1))/(1-x) dx` for every `0 < Re z`.
6. `gaussDigamma_real`: taking real parts at `z = 1/4 + i t/2`
   (`re_cpow_fourth`, `intervalIntegrable_gaussIntegrand`, `re_gaussIntegrand_eq`) and
   substituting `x = exp (-2u)` (`integral_Ioo_zero_one_eq_Ioi`) yields
   `Re ψ(1/4 + i t/2) = -γ + ∫_0^∞ 2(e^(-2u) - e^(-u/2) cos(tu))/(1 - e^(-2u)) du`,
   i.e. exactly `WeilArch.GaussDigamma`.

## Theorems in `GaussBeta.lean`

All are proved (no hypotheses beyond the displayed ones).

| Name | Statement / role |
|---|---|
| `GaussBeta.tendsto_Gamma_sub_inv` | `Γ(w) - 1/w → -γ` as `w → 0` |
| `GaussBeta.hasDerivAt_h` | derivative at `0` of `w ↦ Γ z · Γ(w+1)/Γ(z+w)` is `-γ - ψ(z)` |
| `GaussBeta.tendsto_beta_sub_inv_complex` | `Γ z Γ w / Γ(z+w) - 1/w → -γ - ψ(z)` as `w → 0` |
| `GaussBeta.tendsto_beta_sub_inv_real` | same limit along positive real `w = ε` |
| `GaussBeta.betaIntegral_sub_inv_eq_integral` | `β(z,w) - 1/w = ∫_0^1 (x^(z-1)-1)(1-x)^(w-1) dx` |
| `GaussBeta.norm_cpow_sub_one_le_linear` | `‖x^(z-1) - 1‖ ≤ C (1-x)` on `[1/2,1)` |
| `GaussBeta.norm_cpow_sub_one_le` | `‖x^(z-1) - 1‖ ≤ x^(Re z - 1) + 1` |
| `GaussBeta.norm_integrand_le` | uniform bound `M (x^(Re z - 1)+1)` for the DCT integrand |
| `GaussBeta.integrableOn_bound` | the dominating function is integrable on `(0,1)` |
| `GaussBeta.tendsto_integrand_pointwise` | pointwise limit of the DCT integrand as `ε → 0+` |
| `GaussBeta.continuousOn_integrand` | continuity of the DCT integrand on `(0,1)` |
| `GaussBeta.tendsto_betaIntegral_diff` | DCT limit `∫_0^1 (x^(z-1)-1)(1-x)^(ε-1) dx → ∫_0^1 (x^(z-1)-1)/(1-x) dx` |
| `GaussBeta.gauss_digamma_complex` | **complex Gauss representation** for `0 < Re z` |
| `GaussBeta.re_cpow_ofReal` | `Re(s^w) = s^(Re w) cos((Im w) log s)` for `s > 0` |
| `GaussBeta.re_cpow_fourth` | `Re(s^(1/4+it/2-1)) = s^(-3/4) cos((t/2) log s)` |
| `GaussBeta.intervalIntegrable_gaussIntegrand` | integrability of `(1 - x^(z-1))/(1-x)` on `(0,1)` |
| `GaussBeta.re_gaussIntegrand_eq` | real part of the Gauss integrand at `z = 1/4+it/2` |
| `GaussBeta.integral_Ioo_zero_one_eq_Ioi` | change of variables `s = exp(-2x)` |
| `GaussBeta.gaussDigamma_real` | **real-part Gauss representation** at `z = 1/4 + i t/2` |

## Assembly theorems in `GaussDigamma.lean`

These are proved without any hypothesis (aside from the displayed mathematical hypotheses):

| Name | Statement |
|---|---|
| `GaussBeta.gaussDigamma_holds` | `WeilArch.GaussDigamma` |
| `GaussBeta.archGaussDigammaIntegral_holds` | `Arch.GaussDigammaIntegral` |
| `GaussBeta.archimedeanIdentity_holds` | `WeilEF.ArchimedeanIdentity` |
| `GaussBeta.archimedeanIdentity_general_unconditional` | (4.3) for every even real smooth `g` supported in `[-2L,2L]`, `L > 0` |
| `GaussBeta.archimedeanIdentity_from_arch_gauss_unconditional` | `WeilEF.ArchimedeanIdentity` from `Arch.GaussDigammaIntegral` |
| `GaussBeta.weilQ_eq_geometric_of_gauss_unconditional` | `WeilQ f = geometricSide f L` under `ExplicitFormula` and `WeilConvergence` |
| `GaussBeta.weil_criterion_geometric_of_gauss_unconditional` | `RiemannHypothesis ↔ GeometricPositivity` under `ExplicitFormula`, `WeilConvergence`, `WeilConverse` |

The theorems of the copied `WeilArchimedeanIdentity.lean` that still carry `(hG : GaussDigamma)`
are kept as in the original file; they are superseded by the unconditional versions above.

## Gaussian (m6) corollaries in `GaussDigammaGaussian.lean`

All proved without the `GaussDigammaCosine` hypothesis (and all with axioms
`[propext, choice, Quot.sound]`):

| Name | Statement |
|---|---|
| `GaussBeta.gaussDigammaCosine_holds` | `GaussianWeil.GaussDigammaCosine` |
| `GaussBeta.archIntegral_gauss_unconditional` | `archIntegral (gauss a) = archXFull (gauss a)` for `a > 0` |
| `GaussBeta.gaussianExplicitFormula_iff_archXFull_unconditional` | Gaussian explicit formula in `x`-space form, `a > 0` |
| `GaussBeta.tendsto_Qtrunc_gauss_unconditional` | zero-side convergence `Qtrunc (gauss (2a)) T → gaussianGeometricSide (2a)` |

`GaussDigammaGaussian.lean` also contains the 69 `#print axioms` lines from
`WeilArchimedeanIdentity.lean` and the 4 lines for its own theorems; every one is a subset of
`[propext, choice, Quot.sound]`.

## Axioms

Every `#print axioms` line in `GaussDigamma.lean` (69 lines: the 60 from the target file plus
the 9 for the new theorems) reports a subset of

```
[propext, choice, Quot.sound]
```

In particular:

```
'GaussBeta.gauss_digamma_complex' depends on axioms: [propext, choice, Quot.sound]
'GaussBeta.gaussDigamma_real' depends on axioms: [propext, choice, Quot.sound]
'GaussBeta.gaussDigamma_holds' depends on axioms: [propext, choice, Quot.sound]
'GaussBeta.archGaussDigammaIntegral_holds' depends on axioms: [propext, choice, Quot.sound]
'GaussBeta.archimedeanIdentity_holds' depends on axioms: [propext, choice, Quot.sound]
'GaussBeta.archimedeanIdentity_general_unconditional' depends on axioms: [propext, choice, Quot.sound]
'GaussBeta.archimedeanIdentity_from_arch_gauss_unconditional' depends on axioms: [propext, choice, Quot.sound]
'GaussBeta.weilQ_eq_geometric_of_gauss_unconditional' depends on axioms: [propext, choice, Quot.sound]
'GaussBeta.weil_criterion_geometric_of_gauss_unconditional' depends on axioms: [propext, choice, Quot.sound]
```



## Full `#print axioms` output

From `lean GaussDigamma.lean`:

```
'WeilEF.Phi_eq_fhat' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Phi_conj' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Phi_one_sub' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Phi_one_eq_Phi_zero' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Phi_critical_line' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Phi_critical_line_neg' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Phi_one_im' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Phi_zero_im' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.hasDerivAt_Phi' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Phi_differentiable' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.convSelf_even' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Phi_convSelf' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.NontrivialZero.conj' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.riemannZeta_neg_odd_ne_zero' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.NontrivialZero.ne_neg_nat' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.NontrivialZero.one_sub' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.mem_zerosInBall' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.mem_zeroSet' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.zerosInBall_conj' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Phi_sq_eq_of_RH' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.re_Qtrunc_nonneg_of_RH' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.im_Qtrunc_eq_zero_of_RH' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Qtrunc_re_mono_of_RH' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.sum_conj_pairing' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Qtrunc_pairing_of_RH' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Phi_half_eq' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.re_Qtrunc_eq_of_RH' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.RH_implies_WeilSum_nonneg' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.weilSum_of_isWeilLimit' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.weilPositivity_of_RH' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.WeilQ_eq_of_tendsto' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.weilQ_nonneg_of_WeilPositivity' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.weil_criterion_mp' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.weil_criterion_of_converse' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.weil_criterion_Q_of_converse' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.convSelf_contDiff' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.convSelf_hasCompactSupport' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.convSelf_evenRealTest' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.explicitFormula31_iff' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.zeroSide_convSelf' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Phi_one_sq_re' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.weilQ_eq_geometric' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.weil_criterion_geometric' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Phi_zero_eq_fhat' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Phi_one_eq_fhat' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.fhat_neg' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Qtrunc_eq_fhat_sum' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.archIntegral_eq_Phi' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.summable_primeSum' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.geometricSide_nonneg_of_RH' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.weilPositivityQ_iff_weilPositivity' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.weilPositivityQ_iff_geometric' depends on axioms: [propext, choice, Quot.sound]
'WeilArch.gaussDigamma_iff_arch' depends on axioms: [propext, choice, Quot.sound]
'WeilArch.archIntegral_eq_gauss_eval' depends on axioms: [propext, choice, Quot.sound]
'WeilArch.archimedeanIdentity_general' depends on axioms: [propext, choice, Quot.sound]
'WeilArch.archimedeanIdentity_from_gauss' depends on axioms: [propext, choice, Quot.sound]
'WeilArch.archimedeanIdentity_general_arch' depends on axioms: [propext, choice, Quot.sound]
'WeilArch.archimedeanIdentity_from_arch_gauss' depends on axioms: [propext, choice, Quot.sound]
'WeilArch.weilQ_eq_geometric_of_gauss' depends on axioms: [propext, choice, Quot.sound]
'WeilArch.weil_criterion_geometric_of_gauss' depends on axioms: [propext, choice, Quot.sound]
'GaussBeta.gauss_digamma_complex' depends on axioms: [propext, choice, Quot.sound]
'GaussBeta.gaussDigamma_real' depends on axioms: [propext, choice, Quot.sound]
'GaussBeta.gaussDigamma_holds' depends on axioms: [propext, choice, Quot.sound]
'GaussBeta.archGaussDigammaIntegral_holds' depends on axioms: [propext, choice, Quot.sound]
'GaussBeta.archimedeanIdentity_holds' depends on axioms: [propext, choice, Quot.sound]
'GaussBeta.archimedeanIdentity_general_unconditional' depends on axioms: [propext, choice, Quot.sound]
'GaussBeta.archimedeanIdentity_from_arch_gauss_unconditional' depends on axioms: [propext, choice, Quot.sound]
'GaussBeta.weilQ_eq_geometric_of_gauss_unconditional' depends on axioms: [propext, choice, Quot.sound]
'GaussBeta.weil_criterion_geometric_of_gauss_unconditional' depends on axioms: [propext, choice, Quot.sound]
```

From `lean GaussDigammaGaussian.lean`:

```
'WeilEF.Phi_eq_fhat' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Phi_conj' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Phi_one_sub' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Phi_one_eq_Phi_zero' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Phi_critical_line' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Phi_critical_line_neg' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Phi_one_im' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Phi_zero_im' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.hasDerivAt_Phi' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Phi_differentiable' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.convSelf_even' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Phi_convSelf' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.NontrivialZero.conj' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.riemannZeta_neg_odd_ne_zero' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.NontrivialZero.ne_neg_nat' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.NontrivialZero.one_sub' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.mem_zerosInBall' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.mem_zeroSet' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.zerosInBall_conj' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Phi_sq_eq_of_RH' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.re_Qtrunc_nonneg_of_RH' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.im_Qtrunc_eq_zero_of_RH' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Qtrunc_re_mono_of_RH' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.sum_conj_pairing' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Qtrunc_pairing_of_RH' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Phi_half_eq' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.re_Qtrunc_eq_of_RH' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.RH_implies_WeilSum_nonneg' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.weilSum_of_isWeilLimit' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.weilPositivity_of_RH' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.WeilQ_eq_of_tendsto' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.weilQ_nonneg_of_WeilPositivity' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.weil_criterion_mp' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.weil_criterion_of_converse' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.weil_criterion_Q_of_converse' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.convSelf_contDiff' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.convSelf_hasCompactSupport' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.convSelf_evenRealTest' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.explicitFormula31_iff' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.zeroSide_convSelf' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Phi_one_sq_re' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.weilQ_eq_geometric' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.weil_criterion_geometric' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Phi_zero_eq_fhat' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Phi_one_eq_fhat' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.fhat_neg' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.Qtrunc_eq_fhat_sum' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.archIntegral_eq_Phi' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.summable_primeSum' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.geometricSide_nonneg_of_RH' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.weilPositivityQ_iff_weilPositivity' depends on axioms: [propext, choice, Quot.sound]
'WeilEF.weilPositivityQ_iff_geometric' depends on axioms: [propext, choice, Quot.sound]
'GaussianWeil.fhat_gauss' depends on axioms: [propext, choice, Quot.sound]
'GaussianWeil.integral_gauss_cos' depends on axioms: [propext, choice, Quot.sound]
'GaussianWeil.Phi_gauss' depends on axioms: [propext, choice, Quot.sound]
'GaussianWeil.archK_abs_le' depends on axioms: [propext, choice, Quot.sound]
'GaussianWeil.integrable_archK' depends on axioms: [propext, choice, Quot.sound]
'GaussianWeil.integral_phi_eq' depends on axioms: [propext, choice, Quot.sound]
'GaussianWeil.integral_phi_cos' depends on axioms: [propext, choice, Quot.sound]
'GaussianWeil.integral_archK_phi' depends on axioms: [propext, choice, Quot.sound]
'GaussianWeil.integrable_phi_archK' depends on axioms: [propext, choice, Quot.sound]
'GaussianWeil.archIntegral_gauss' depends on axioms: [propext, choice, Quot.sound]
'GaussianWeil.summable_vonMangoldt_gauss' depends on axioms: [propext, choice, Quot.sound]
'GaussianWeil.convSelf_gauss' depends on axioms: [propext, choice, Quot.sound]
'GaussianWeil.Phi_convSelf_gauss' depends on axioms: [propext, choice, Quot.sound]
'GaussianWeil.gaussianGeometricSide_eq' depends on axioms: [propext, choice, Quot.sound]
'GaussianWeil.gaussianExplicitFormula31_iff' depends on axioms: [propext, choice, Quot.sound]
'GaussianWeil.gaussianExplicitFormula_iff_archXFull' depends on axioms: [propext, choice, Quot.sound]
'GaussianWeil.tendsto_Qtrunc_gauss' depends on axioms: [propext, choice, Quot.sound]
'GaussBeta.gaussDigammaCosine_holds' depends on axioms: [propext, choice, Quot.sound]
'GaussBeta.archIntegral_gauss_unconditional' depends on axioms: [propext, choice, Quot.sound]
'GaussBeta.gaussianExplicitFormula_iff_archXFull_unconditional' depends on axioms: [propext, choice, Quot.sound]
'GaussBeta.tendsto_Qtrunc_gauss_unconditional' depends on axioms: [propext, choice, Quot.sound]
```

## Honest scope

* No unproved hypothesis is used anywhere: `GaussDigamma` is a theorem.
* The result is for the exact statements in the repository's
  `WeilArchimedeanIdentity.lean`; no change was made to the repository outside this directory.
