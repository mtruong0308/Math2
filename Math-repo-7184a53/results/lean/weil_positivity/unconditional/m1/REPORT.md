# m1 report — Gauss's digamma representation: independent proof, and audit of the swarm's solutions

## Outcome

`WeilArch.GaussDigamma` is proved unconditionally by an independent route (different from the
posted Beta-pole solution of m6 and the Bohr–Mollerup solution of m5), and hence so is the
x-space archimedean identity (4.3) `WeilEF.ArchimedeanIdentity`.

Deliverables in `.ultramath/smxv6hr2s/m1/`:

* `GaussDigammaConvex.lean` (1030 lines, `import Mathlib` only): self-contained proof in namespace
  `GaussConvex`; main theorem `GaussConvex.gaussDigamma`.
* `WeilArchimedeanIdentityUnconditional.lean` (3569 lines):
  lines 1–2503 are a verbatim copy of
  `results/lean/weil_positivity/leftovers/m3_archimedean/WeilArchimedeanIdentity.lean`
  (checked: `diff` empty), lines 2504–3503 are `GaussDigammaConvex.lean` (without its
  `import Mathlib`), and lines 3504–3569 contain the unconditional corollaries in namespace
  `WeilArch`.
* `REPORT.md` (this file) — includes the independent audit of m6's and m5's posted solutions.
* `.scratch/audit/` — scratch copies used for the audit (not a deliverable).

## Route (independent of d1–d8 and of the posted solutions)

Real-axis convexity squeeze, then holomorphy + identity theorem in x-space:

1. `psiR x := deriv (fun y => log (Real.Gamma y)) x` on `x > 0`.
   `Real.convexOn_log_Gamma` implies `MonotoneOn psiR (Ioi 0)` (`monotoneOn_psiR`).
   `Real.deriv_Gamma_nat` gives `psiR (n+1) = H_n − γ` (`psiR_nat_add_one`,
   `psiR_add_gamma_eq_sum`), and `Real.Gamma_add_one` gives `psiR (x+1) = psiR x + 1/x`
   (`psiR_add_one`).
2. Monotonicity squeezes `psiR (x+n) − psiR n → 0` (`tendsto_psiR_add_sub`), whence the
   partial sums `∑_{k<n}(1/(k+1) − 1/(x+k)) → psiR x + γ` (`tendsto_partial_sums`).
3. x-space integral `Fr x = ∫_{0}^{∞} 2(e^{−2u} − e^{−2xu})/(1 − e^{−2u}) du` (`Kr`, `Fr`):
   integrability `integrableOn_Kr`; the geometric partial sums
   `∑_{k<n} 2(e^{−2(k+1)u} − e^{−2(x+k)u})` converge pointwise to `Kr x u` (`partial_sum_eq`)
   and in integral by dominated convergence (`tendsto_integral_partial_sums`), giving
   `Fr x = psiR x + γ` (`Fr_eq`) for real `x > 0`.
4. Complex integral `Fc z = ∫_{0}^{∞} Kc z u du` on `Re z > 0`: integrability
   (`integrableOn_Kc`), complex differentiability by `hasDerivAt_integral_of_dominated_loc_of_deriv_le`
   (`Fc_hasDerivAt`), and `Fc (x:ℂ) = ↑(Fr x)` (`Fc_ofReal`, `Kc_ofReal`).
5. Compatibility on the positive real axis: `Complex.digamma (x:ℂ) = ↑(deriv Γ x / Γ x)`
   (`digamma_ofReal`, via `HasDerivAt.comp_ofReal` / `ofReal_comp` and `Complex.Gamma_ofReal`)
   and `digamma_pos_real : Complex.digamma (x:ℂ) = −γ + Fc (x:ℂ)`.
6. Identity theorem: `U = {z : ℂ | 0 < z.re}` is open and preconnected
   (`convex_halfSpace_re_gt`); `Complex.digamma` and `z ↦ −γ + Fc z` are holomorphic on `U`
   (`digamma_differentiableOn`, `Fc_differentiableOn`) and agree on the positive reals
   (`digamma_pos_real`), which accumulate at `1 ∈ U`; hence
   `complex_gauss_identity : 0 < z.re → Complex.digamma z = −γ + Fc z`.
7. Real part at `z = 1/4 + (t/2) I`: `Kc_re_eq_archK`, `Fc_re_eq_archK` give
   `GaussConvex.gaussDigamma`, i.e.
   `(Complex.digamma (1/4 + (t/2) I)).re = −γ + ∫ u∈(0,∞), 2(e^{−2u} − e^{−u/2} cos(tu))/(1 − e^{−2u}) du`.

Nothing is hypothesised. No `sorry`, `admit`, `native_decide` or `axiom` declaration is used.

## Unconditional corollaries (`WeilArchimedeanIdentityUnconditional.lean`, namespace `WeilArch`)

* `WeilArch.gaussDigamma : WeilArch.GaussDigamma`
* `WeilArch.archGaussDigammaIntegral : Arch.GaussDigammaIntegral`
* `WeilArch.archimedeanIdentity : WeilEF.ArchimedeanIdentity`
* `WeilArch.archimedeanIdentity_general_unconditional` (`archIntegral g = archX g L` for every
  `EvenRealTest g` supported in `[-2L,2L]`, `L > 0`)
* `WeilArch.weilQ_eq_geometric_unconditional` (`WeilQ f = geometricSide f L` from
  `ExplicitFormula` and `WeilConvergence`)
* `WeilArch.weil_criterion_geometric_unconditional` (`RiemannHypothesis ↔ GeometricPositivity`
  from `ExplicitFormula`, `WeilConvergence`, `WeilConverse`)

All six depend only on axioms `[propext, Classical.choice, Quot.sound]` (printed by
`#print axioms` at the end of the file). The same three axioms are reported for
`GaussConvex.gaussDigamma`, `GaussConvex.complex_gauss_identity`, `GaussConvex.Fr_eq` in
`GaussDigammaConvex.lean`.

## Audit of the posted swarm solutions (direction d9)

Scratch copies were made under `.scratch/audit/` (nothing was written outside
`.ultramath/smxv6hr2s/m1/`) and compiled with the VM's `lean`:

* m6: `GaussDigammaProof.lean` (568 lines) — `lean` exit 0 (≈11 s); axioms of
  `GaussProof.digamma_eq_integral`, `GaussProof.digamma_re_eq_archK_integral`,
  `GaussProof.gaussDigamma` are all `[propext, Classical.choice, Quot.sound]`.
  `WeilArchimedeanIdentityUnconditional.lean` (3110 lines) — `lean` exit 0 (≈22 s);
  lines 1–2503 diff empty against the target file; all 66 `#print axioms` lines are
  `[propext, choice, Quot.sound]`; statements `WeilArch.gaussDigamma : WeilArch.GaussDigamma`
  and `WeilArch.archimedeanIdentity : WeilEF.ArchimedeanIdentity` checked.
* m5: `GaussDigammaProof.lean` (3348 lines) — `lean` exit 0 (≈27 s); all 65 `#print axioms`
  lines are `[propext, choice, Quot.sound]`, including
  `GaussProof.gaussDigamma_unconditional : WeilArch.GaussDigamma` and
  `GaussProof.archimedeanIdentity_unconditional : WeilEF.ArchimedeanIdentity`.
  `Base.lean` lines 1–2503 diff empty against the target file.
* No `sorry`, `admit`, `native_decide` or `axiom` declarations were found in either solution.
* Verdict: both posted solutions are complete and correct as far as compilation, axioms and
  statement matching can establish. (m6's report honestly notes it implemented the Beta-pole
  route d3 rather than its registered Weierstrass direction d4.)

## Rebuild

From `.ultramath/smxv6hr2s/m1/`:

```
lean GaussDigammaConvex.lean                    # exit 0
lean WeilArchimedeanIdentityUnconditional.lean  # exit 0
```

Both use only the prebuilt Mathlib on `LEAN_PATH`; no local imports.
