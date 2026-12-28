# T8 report: rigorous numerical evaluation of `aEtaPhi`

Member `m7`, swarm `smxpbet2h`, target **T8** (Theorem 7.3 / `thm:phi2`, decimal enclosure).

## Outcome

The file `T8Numerics.lean` is self-contained (begins with `import Mathlib`) and proves the rigorous enclosure

```lean
theorem aEtaPhi_bounds :
    (21353340840 / 10^10 : ℝ) < aEtaPhi ∧
      aEtaPhi < (21353340842 / 10^10 : ℝ)
```

and its equivalent absolute-value form

```lean
theorem aEtaPhi_abs_bound :
    |aEtaPhi - (21353340841 / 10^10 : ℝ)| < (1 / 10^10 : ℝ)
```

for the exact `TwistedOpen.aEtaPhi` definition copied from `results/lean/twisted_open_defs.lean`:

```lean
noncomputable def aEtaPhi : ℝ :=
  (riemannZeta 3).re * (LSeries (fun n : ℕ => (chi5 n : ℂ)) 3).re / Real.log φ
```

Thus the decimal printed in the paper, `2.1353340841…`, is proved rigorously: the formal interval is `(2.1353340840, 2.1353340842)` and in particular `|aEtaPhi - 2.1353340841| < 10⁻¹⁰`.

## Statement compared line by line with the paper

Paper (`results/tex/twisted-open.tex`, Theorem `\ref{thm:phi2}`):

> \[
> a_\eta(\varphi)=\frac{2\zeta_{\mathbb Z[\varphi]}(3)}{\Delta_\varphi}
> =\frac{\zeta(3)L(3,\chi_5)}{\log\varphi}=2.1353340841\ldots
> \]

* **Left side / amplitude interpretation.** The equality of the chamber amplitude with `aEtaPhi` is the analytic content of Theorem 7.3. It is already committed in `results/lean/twisted_open_phi2.lean` (`thm_phi2_unconditional`, `two_zetaDedekind3_div_DeltaPhi_eq_aEtaPhi`). T8 explicitly asks only for the missing decimal for the fixed real `TwistedOpen.aEtaPhi`; the present file works with the same definition, verbatim.
* **Middle expression `ζ(3)L(3,χ₅)/log φ`.** This is the definition of `TwistedOpen.aEtaPhi` used above. The file also re-proves the real-series reductions `(riemannZeta 3).re = Σ n⁻³` and `(LSeries χ₅ 3).re = Σ χ₅(n)n⁻³` (copied from the committed `twisted_open_phi2.lean` proof), so the enclosure is attached to the two real Dirichlet series and to `Real.log φ`.
* **Decimal `2.1353340841…`.** This is exactly what T8 requested; `aEtaPhi_bounds` proves `2.1353340840 < aEtaPhi < 2.1353340842`, and `aEtaPhi_abs_bound` proves `|aEtaPhi − 2.1353340841| < 10⁻¹⁰`.
* **Shortfall.** None for T8. The analytic identity `a_η(φ)=2ζ_{ℤ[φ]}(3)/Δ_φ=ζ(3)L(3,χ₅)/log φ` is not re-proved here; it is the committed content of `twisted_open_phi2.lean`, and T8 presupposes that equality (the target wording says “Missing only the decimal”). No new axioms, `sorry`, `admit`, or `native_decide` are used.

## Proof outline and rigorous ingredients

1. **Reduction to real series.** The lemmas `riemannZeta_three_re` and `LSeries_chi5_three_re` (copied from the committed proof) give
   \[
   \zeta(3)_{\rm re}=\sum_{n\ge1}n^{-3},\qquad
   L(3,\chi_5)_{\rm re}=\sum_{n\ge1}\chi_5(n)n^{-3}.
   \]

2. **Exact computation of 10000-term fixed-point sums.** With `Knum = 10^18` and
   `zetaFloorSum N = Σ_{n<N} ⌊Knum/(n+1)^3⌋`, `chiFloorSum N = Σ_{n<N} χ₅(n+1)⌊Knum/(n+1)^3⌋`, kernel computation (`decide`, no `native_decide`) proves
   ```lean
   zetaFloorSum 10000 = 1202056898160089273
   chiFloorSum  10000 =  854824766648542934
   ```
   and termwise floor inequalities give error at most `N/Knum = 10⁻¹⁴` on the partial sums.

3. **Tail bounds for `ζ(3)`.** Integral comparison with `x⁻³` on `(N,∞)` (Mathlib `AntitoneOn.tsum_comp_add_le_integral` / `integral_le_tsum_comp_add` and `integral_Ioi_rpow_of_lt`) yields
   \[
   \frac{1}{2(N+1)^2}\le \sum_{k\ge0}(k+N+1)^{-3}\le \frac{1}{2N^2}.
   \]

4. **Tail bounds for `L(3,χ₅)`.** The series is grouped in blocks of five:
   \[
   L(3,\chi_5)=\sum_{k\ge0} B_k,\qquad
   B_k=(5k+1)^{-3}-(5k+2)^{-3}-(5k+3)^{-3}+(5k+4)^{-3}.
   \]
   `Lblock_nonneg` proves `B_k ≥ 0`; `Lblock_le` proves `B_k ≤ 3/(625 k^4)` for `k ≥ 1`; and `sum_inv_four_le` telescopes `1/k^4 ≤ (1/3)(1/(k−1)^3−1/k^3)`. Hence the tail after 10000 terms is rigorously bounded by
   \[
   0\le \sum_{k\ge2000} B_k \le \frac{1}{625\cdot1999^3}.
   \]

5. **`log φ` enclosure.** Using `φ=(1+√5)/2`, the identity
   \[
   \log\varphi=\log\frac{1+(\sqrt5-2)}{1-(\sqrt5-2)}
   \]
   and Mathlib’s explicit atanh Taylor remainder bounds `Real.sum_range_le_log_div`, `Real.log_div_le_sum_range_add` at 10 terms with the rational approximation `236067977499789/10^15 < √5−2 < 236067977499790/10^15` proves
   \[
   \frac{481211825059}{10^{12}}<\log\varphi<\frac{481211825061}{10^{12}}.
   \]

6. **Final arithmetic.** Combining the positive rational bounds on `ζ(3)`, `L(3,χ₅)` and `log φ` (all positivity checks are explicit) gives
   \[
   \frac{21353340840}{10^{10}}<aEtaPhi<\frac{21353340842}{10^{10}}
   \]
   by `norm_num` rational arithmetic; the proof does not use floating point or external computation at theorem-checking time.

## Reuse from committed files

* Definitions `chi5`, `aEtaPhi` are copied verbatim from `results/lean/twisted_open_defs.lean`.
* Lemmas `cpow_neg_three_re`, `riemannZeta_three_re`, `LSeries_chi5_three_re` are copied/adapted from `results/lean/twisted_open_phi2.lean`.
* No committed `.lean` file is imported (local imports are not on `LEAN_PATH`); all needed material is copied into `T8Numerics.lean`.

## Verification

The following was run in this directory:

* `lean T8Numerics.lean` — exits `0`.
* `rg -n "sorry|admit|native_decide|axiom" T8Numerics.lean` — no matches.
* `#print axioms TwistedOpen.aEtaPhi_bounds` and `#print axioms TwistedOpen.aEtaPhi_abs_bound` — both print
  `[propext, Classical.choice, Quot.sound]`.
* The only Lean output is three harmless linter warnings suggesting `simp` instead of `simpa`.
