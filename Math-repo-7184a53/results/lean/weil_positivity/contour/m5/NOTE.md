# m5 (direction d7) — Hadamard / Weil-1952 leftover draft (not a submission)

The whole chain compiles cleanly (13 files, exit 0; no `sorry`/`admit`/`native_decide`/
`axiom`; every `#print axioms` line is `[propext, Classical.choice, Quot.sound]` or
`[propext, choice, Quot.sound]`).  It is a **conditional reduction**, not a proof of the
explicit formula.

Main theorem (`MainTheorem.lean`, namespace `WeilHadamard`):

    WeilHadamard.explicitFormula31_of_hadamard :
      HadamardIntegralIdentity → MellinPerronAt2 → ArchimedeanRe2Limit →
      AllNontrivialZerosSimple → WeilZeroConv.ZeroCountingBound → WeilEF.ExplicitFormula31

Named propositions of `MainTheorem.lean`:

* `HadamardIntegralIdentity` — `(1/2π) ∫_{-T}^{T} (ξ'/ξ)(2+it) · Φ_g(2+it) dt → (1/2) ∑_ρ m_ρ Φ_g(ρ)`
  (the Hadamard-product content; not proved);
* `MellinPerronAt2` — the Mellin–Perron limit at `Re s = 2` (special case of
  `WeilContour.MellinPerron`, proved unconditionally by m7);
* `ArchimedeanRe2Limit` — the archimedean `t`-integral at `Re s = 2` equals half the
  archimedean integral (not proved here);
* `AllNontrivialZerosSimple` — all nontrivial zeros are simple (open; cf. m3's audit);
* `ZeroCountingBound` — proved unconditionally (Target A, folded at top level).

| file | contents |
|---|---|
| `Xi.lean` | ξ(s) = ½ s(s−1) π^{−s/2} Γ(s/2) ζ(s): symmetry, `xi_eq_zero_iff_nontrivialZero`, `analyticOrderAt_xi_eq`, `logDeriv_xi_eq` |
| `FourierLaplace.lean` | Fourier/Laplace decay lemmas (`fourier_deriv_eq`, `integrable_fourier_of_contDiff_compact`, `tendsto_laplace_divided`) |
| `Summability.lean` | `AllNontrivialZerosSimple`; summable zero sums under `ZeroCountingBound` (`summable_zero_Phi`, `summable_zero_inv_rho_one_sub`, `tendsto_sum_zeroSet_of_summable`) |
| `ArchUnconditional.lean` | copy of the unconditional archimedean identity (4.3) development (`WeilArch.*`) |
| `ArchE2.lean` | archimedean `Re s = 2` reduction (`Fc`, `Phi_eq_fourierC`, `Fc_two_neg_log`, …) |
| `MainTheorem.lean` | `lineIntegralTrunc`, `MellinPerronAt2`, `ArchimedeanRe2Limit`, `HadamardIntegralIdentity`, `explicitFormula31_of_hadamard` |
| `WeilEFBase.lean`, `weil_explicit_formula.lean`, `WeilZeroConv.lean`, `ZeroCounting.lean`, `Contour.lean`, `GaussDigammaProof.lean`, `zero_structure.lean` | copies of the base/auxiliary files |

Rebuild (from this directory):

```bash
LEAN_PATH="$PWD:$LEAN_PATH" lean -o weil_explicit_formula.olean weil_explicit_formula.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o WeilEFBase.olean WeilEFBase.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o WeilZeroConv.olean WeilZeroConv.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o ZeroCounting.olean ZeroCounting.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o Contour.olean Contour.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o GaussDigammaProof.olean GaussDigammaProof.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o zero_structure.olean zero_structure.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o Xi.olean Xi.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o FourierLaplace.olean FourierLaplace.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o Summability.olean Summability.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o ArchUnconditional.olean ArchUnconditional.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o ArchE2.olean ArchE2.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o MainTheorem.olean MainTheorem.lean
```
