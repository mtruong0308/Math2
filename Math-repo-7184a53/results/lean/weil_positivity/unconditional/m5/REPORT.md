# REPORT — Unconditional proof of `WeilArch.GaussDigamma`

## Outcome

`WeilArch.GaussDigamma` is proved **unconditionally** (no remaining hypothesis):

```lean
theorem GaussProof.gaussDigamma_unconditional : WeilArch.GaussDigamma
```

Consequently:

```lean
theorem GaussProof.archimedeanIdentity_unconditional : WeilEF.ArchimedeanIdentity
theorem GaussProof.archimedeanIdentity_general_unconditional
    {g : ℝ → ℝ} (hg : WeilEF.EvenRealTest g) {L : ℝ} (hL : 0 < L)
    (hsupp : ∀ u : ℝ, 2 * L < |u| → g u = 0) :
    WeilEF.archIntegral g = WeilEF.archX g L
```

The last two are obtained by applying the target file's
`WeilArch.archimedeanIdentity_from_gauss` and `WeilArch.archimedeanIdentity_general`
to `gaussDigamma_unconditional`.

## Files

* `GaussDigammaProof.lean` — **self-contained** file: the target definitions (copied
  verbatim from `results/lean/weil_positivity/leftovers/m3_archimedean/WeilArchimedeanIdentity.lean`)
  plus the full proof in `namespace GaussProof`. Only `import Mathlib`.
* `Base.lean` — verbatim copy of the target file as a module (`import Mathlib` only).
* `Proof.lean` — modular proof file (`import Base`); this is the source concatenated
  with `Base.lean` to form `GaussDigammaProof.lean`.

No `sorry`, `admit`, `native_decide`, or `axiom` occurs in `Proof.lean` or
`GaussDigammaProof.lean` (or in the copied target file).

## Rebuild commands (verified exit code 0)

Standalone:

```bash
lean GaussDigammaProof.lean
# real ~9.6s ; exit 0
```

Modular:

```bash
lean -o Base.olean Base.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean Proof.lean
# exit 0
```

## Axiom check (exact output)

```
'GaussProof.digamma_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound]
'GaussProof.complex_gauss_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'GaussProof.gaussDigamma_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'GaussProof.archimedeanIdentity_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'GaussProof.archimedeanIdentity_general_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Every `#print axioms` line is contained in
`[propext, Classical.choice, Quot.sound]`.

## Proof outline (Bohr–Mollerup / log-convexity route, `d6`)

For `u > 0` set
`Kc z u = 2 (e^{-2u} - e^{-2 z u}) / (1 - e^{-2u})`,
`Fc z = ∫_{u>0} Kc z u`,
`Kr x u = 2 (e^{-2u} - e^{-2 x u}) / (1 - e^{-2u})`,
`Fr x = ∫_{u>0} Kr x u`.

1. **Complex analyticity.** For `Re z > 0`, `Kc z` is integrable on `(0,∞)`
   (`integrableOn_Kc`, via a uniform bound `exp_sub_exp_bound`). Differentiating under
   the integral gives `Fc_hasDerivAt : HasDerivAt Fc (∫ KcD z u) z`, hence
   `Fc_differentiableOn` on `U = {z : ℂ | 0 < z.re}`.
2. **Real recurrence and monotonicity.** For `x > 0`:
   `Fr_add_one_sub : Fr (x+1) - Fr x = 1/x` (pointwise cancellation followed by
   `∫_0^∞ 2 e^{-2xu} du = 1/x`), and `Fr_mono : x ≤ y → Fr x ≤ Fr y`
   (pointwise comparison `e^{-2yu} ≤ e^{-2xu}`).
3. **Bohr–Mollerup.** Put `G x = ∫_1^x Fr`, `C0 = ∫_1^2 Fr`,
   `H x = C0 (1-x) + G x`, `K2 x = exp (H x)`. Then:
   * `Qfun x = ∫_x^{x+1} Fr = G(x+1) - G x` has derivative
     `Fr(x+1) - Fr x = 1/x`, so `Qfun_eq_C0_add_log : Qfun x = C0 + log x`.
   * Hence `K2_add_one : K2(y+1) = y * K2 y` for `y > 0`.
   * `K2(1) = 1`, `K2 > 0`.
   * `H_convexOn : ConvexOn ℝ (Ioi 0) H` because `H' = Fr - C0` is nondecreasing;
     since `log ∘ K2 = H`, Mathlib's `Real.eq_Gamma_of_log_convex` gives
     `K2_eq_Gamma : EqOn K2 Real.Gamma (Ioi 0)`.
4. **Identification of the constant.** Differentiating `log ∘ K2 = H = log ∘ Γ`
   gives `deriv_Gamma_div_eq_Fr_sub_C0 : deriv Γ x / Γ x = Fr x - C0`.
   At `x = 1`, using `Real.hasDerivAt_Gamma_one` (`deriv Γ 1 = -γ`) and `Fr 1 = 0`,
   obtain `C0_eq_euler : C0 = Real.eulerMascheroniConstant`.
   Thus `digamma_real_eq : deriv Γ x / Γ x = Fr x - γ` for real `x > 0`.
5. **Complex Gauss representation by identity theorem.** For real `x > 0`,
   `digamma_ofReal` identifies `Complex.digamma (x:ℂ)` with
   `deriv Γ x / Γ x`, and `Fc_ofReal` gives `Fc (x:ℂ) = ↑(Fr x)`; hence
   `digamma_pos_real` gives the identity on positive reals. Both `Complex.digamma`
   and `Fc` are holomorphic on `U` (`digamma_differentiableOn`,
   `Fc_differentiableOn`), and `U` is preconnected; the identity theorem
   (`AnalyticOnNhd.eqOn_of_preconnected_of_mem_closure`) yields
   `complex_gauss_identity : Complex.digamma z = -γ + Fc z` for all `z` with `0 < Re z`.
6. **Specialization to `Re z = 1/4`.** Taking `z = 1/4 + (t/2) i` and real parts,
   `Kc_re_eq_archK` and `Fc_re_eq_archK` show `(Fc z).re = ∫_{x>0} archK t x`.
   Therefore `gaussDigamma_unconditional : WeilArch.GaussDigamma`.

## Declarations in `Proof.lean` (all proved, no hypotheses beyond their arguments)

Basic integrability / bounds:

* `den_pos`, `u_div_one_sub_exp_neg_two_le`
* `integrableOn_exp_neg_mul`, `integrableOn_u_mul_exp_neg_mul`, `integrableOn_u_mul_exp_div`
* `exp_sub_exp_bound`, `integrableOn_Kc`, `Kc_ofReal`, `integrableOn_Kr`
* `exp_neg_two_mul_ofReal`, `norm_one_sub_exp_neg_two_mul`, `ne_one_sub_exp_neg_two_mul`,
  `norm_exp_neg_two_mul`

Complex integrand and its holomorphy:

* defs `Kc`, `Fc`, `Kr`, `Fr`, `KcD`
* `KcD_continuousOn`, `Kc_hasDerivAt`, `integrableOn_KcD`, `Fc_hasDerivAt`

Real x-space function and Bohr–Mollerup:

* `Fc_ofReal`, `Fr_hasDerivAt`, `Fr_continuousOn`
* `integral_exp_neg_two_mul`, `Fr_add_one_sub`, `Fr_mono`, `Fr_intervalIntegrable`
* defs `G`, `C0`, `H`, `Qfun`, `K2`
* `G_hasDerivAt`, `H_hasDerivAt`, `Qfun_eq_G_sub`, `Qfun_hasDerivAt`,
  `Qfun_eq_C0_add_log`, `K2_add_one`, `K2_pos`, `K2_one`, `H_convexOn`, `K2_eq_Gamma`
* `deriv_Gamma_div_eq_Fr_sub_C0`, `C0_eq_euler`, `digamma_real_eq`

Complex digamma and identity theorem:

* `digamma_ofReal`, `digamma_pos_real`
* def `U`, `isOpen_U`, `preconnected_U`
* `Fc_differentiableOn`, `digamma_differentiableOn`, `complex_gauss_identity`

Final results:

* `Kc_re_eq_archK`, `Fc_re_eq_archK`
* `gaussDigamma_unconditional : WeilArch.GaussDigamma`
* `archimedeanIdentity_unconditional : WeilEF.ArchimedeanIdentity`
* `archimedeanIdentity_general_unconditional`

No unproved hypothesis remains.
