# Weil converse reduction (member m7, direction d3)

## Files and rebuild

* `WeilExplicitFormula.lean` — verbatim copy of the sweep-clean base file
  `results/lean/weil_positivity/weil_explicit_formula.lean` (namespace `WeilEF`,
  `import Mathlib` only).
* `WeilConverseReduction.lean` — 1487 lines, namespace `WeilConverseReduction`,
  `import WeilExplicitFormula`; contains the complete reduction
  `WeilConverseHyp → WeilEF.WeilConverse` and all supporting lemmas.
* `REPORT.md` — this report.

Rebuild (from this directory):

```bash
LEAN_PATH="$PWD:$LEAN_PATH" lean -o WeilExplicitFormula.olean WeilExplicitFormula.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o WeilConverseReduction.olean WeilConverseReduction.lean
```

Both commands exit 0.  Neither file contains `sorry`, `admit`, `native_decide`, or
an `axiom` declaration.

## Exact hypothesis H

`WeilConverseHyp` is the conjunction of the three classical inputs used in the
zero-side localization proof:

```lean
structure WeilConverseHyp : Prop where
  finite_right : ∀ σ : ℝ, 1 / 2 < σ →
    {ρ : ℂ | NontrivialZero ρ ∧ σ ≤ ρ.re}.Finite
  no_real : ∀ ρ : ℂ, NontrivialZero ρ → ρ.im ≠ 0
  abs_summable : ∀ f : ℝ → ℝ, EvenRealTest f →
    Summable (fun ρ : ℂ => if NontrivialZero ρ then ‖Phi f ρ‖ ^ 2 else 0)
```

The main theorem proved in `WeilConverseReduction.lean` is

```lean
theorem weilConverse_of_hyp (H : WeilConverseHyp) : WeilConverse
```

where `WeilConverse := WeilPositivity → RiemannHypothesis` is exactly the target
`WeilEF.WeilConverse` from `weil_explicit_formula.lean`.  Thus H → `WeilEF.WeilConverse`,
and by the already-proved `WeilEF.weil_criterion_of_converse` one gets
`H → (RiemannHypothesis ↔ WeilPositivity)`.

## Exact principal results (all fully proved, no sorry)

* `translateSymm` / `Phi_translateSymm`:
  for `φ : EvenRealTest`, `f_R(u)=φ(u-R)+φ(u+R)` is again an `EvenRealTest`, and
  `Phi (translateSymm φ R) s =
     (exp ((s-1/2)*R) + exp (-((s-1/2)*R))) * Phi φ s`
  (line 103).
* `factorOperator` / `Phi_factorOperator` (line 283): the real constant-coefficient
  differential operator `P_z(D)` with
  `P_z(w) = w^4 - 2 Re(z^2) w^2 + ‖z‖^4 = (w^2-z^2)(w^2-\bar z^2)`
  satisfies `Phi (factorOperator z f) s = P_z (s-1/2) Phi f s`.
  `applyFactors` iterates this over a finite list; `Phi_applyFactors` (line 412)
  gives the product formula.  Applying it to the list of shifts `ρ-1/2` for
  `ρ ∈ bigZeroFinset H hβ₀ \ orbitFinset ρ₀` gives an explicit even real
  `C^∞` compactly supported test function `φ` with
  `Phi φ ρ₀ ≠ 0` (`localizedTest_Phi_ne_zero`, line 902) and `Phi φ ρ = 0` for
  every other zero in the finite exceptional set (`localizedTest_Phi_eq_zero`,
  line 914).  No general Paley–Wiener interpolation hypothesis is needed: the
  finite orbit killing is done by explicit differential operators.
* `cosTest` / `Phi_cosTest_ne_zero` (lines 471–547): the bump seed
  `u ↦ bump u * cos(t u)` has `Phi (cosTest ρ.im) ρ ≠ 0` for every `ρ` with
  `ρ.im ≠ 0` (indeed its real part is the strictly positive integral
  `∫ bump u * exp((Re ρ - 1/2)u) * cos^2((Im ρ) u) du`).
* `orbitFinset_sum` / `orbitSum_translateSymm` / `orbitSum_re_eq` /
  `orbitSum_re_le_of_phase` (lines 1106–1325): on the four-point symmetry orbit
  `{ρ₀, 1-ρ₀, \bar ρ₀, 1-\bar ρ₀}` the contribution to the zero sum is
  `4 Re (Phi f ρ₀)^2`; for `f = translateSymm φ R` this becomes an explicit
  expression with the leading oscillating term
  `exp (2 R (Re ρ₀ - 1/2)) * Re ((Phi φ ρ₀)^2 * exp (2 i R Im ρ₀))`.
* `exists_gap_of_zeros` (line 930): using `finite_right` at `β₀` and at
  `β₀ - (β₀-1/2)/2`, there is `η > 0` such that every nontrivial zero
  `ρ ∉ bigZeroFinset H hβ₀` satisfies
  `|ρ.re - 1/2| ≤ (β₀ - 1/2) - η`.
* `norm_zeroTerm_translateSymm_le` (line 1002) and
  `tsum_compl_zeroTerm_translateSymm_le` (line 1044): the tail outside the finite
  exceptional set is bounded by
  `4 * exp (2 R ((β₀-1/2)-η)) * ∑' ρ, (if NontrivialZero ρ then ‖Phi φ ρ‖^2 else 0)`.
* `summable_zeroTerm` (line 674), `isWeilLimit_of_hyp` (line 734) and
  `tendsto_sum_zeroSet_of_summable` (line 685): absolute summability gives the
  complex series `zeroTerm`, and its real part is an `IsWeilLimit` for the original
  `Qtrunc`.
* `exists_offLine_zero_of_not_RH` (line 1329): `¬ RiemannHypothesis` plus
  `WeilConverseHyp` produces a nontrivial zero `ρ₀` with `1/2 < ρ₀.re` and
  `0 < ρ₀.im` (using functional equation `1-ρ`, conjugation, and `no_real`).
* `exists_large_re_le` (line 1175): for `Z ≠ 0`, `γ > 0`, `T : ℝ`, there is
  `R ≥ T` with `Re (Z * exp (2 i R γ)) = -‖Z‖`.
* `exists_neg_tsum_translateSymm` (line 1353): for such `ρ₀`, there is `R ≥ 0`
  with
  `(∑' ρ, zeroTerm (translateSymm (localizedTest H ρ₀ hβ₀) R) ρ).re < 0`.
  This is the explicit negative Weil sum/limit for the constructed real even
  compactly supported smooth test function.
* `weilConverse_of_hyp` (line 1461): `WeilConverseHyp → WeilEF.WeilConverse`.

## Proof chain in one paragraph

Contrapositively, assume `¬ RiemannHypothesis`; normalize an off-line zero to
`ρ₀ = β₀ + i γ₀` with `β₀ > 1/2`, `γ₀ > 0`.  Let `S` be the finite set of
nontrivial zeros with `Re ρ ≥ β₀` or `Re ρ ≤ 1-β₀` (finite by `finite_right` and
the functional equation).  Starting from the bump seed `cosTest γ₀`, apply the
explicit differential factors `P_z(D)` for every zero of `S` outside the symmetry
orbit of `ρ₀`; this yields an even real `C^∞` compactly supported `φ` with
`Φ_φ(ρ₀) ≠ 0` and `Φ_φ(ρ) = 0` on `S` off that orbit.  Put
`f_R(u) = φ(u-R) + φ(u+R)`.  Then `Φ_{f_R}(s) = 2 cosh(R(s-1/2)) Φ_φ(s)`.
Choose `R ≥ 0` large so that the orbit phase is `-1` and the tail outside `S`
(which is `O(exp(2R((β₀-1/2)-η)))` by the gap lemma and absolute summability) is
smaller than the leading negative term `-2 ‖Φ_φ(ρ₀)^2‖ exp(2R(β₀-1/2))`.  The
full zero sum is then negative, so its real limit is negative.  By
`isWeilLimit_of_hyp` this limit is an `IsWeilLimit` for `f_R`, contradicting
`WeilPositivity`.  Hence `¬RH` is impossible.

## Why H is true classically

1. **`finite_right`** (finiteness of zeros in every half-plane `Re s ≥ σ > 1/2`).
   This is the classical de la Vallée Poussin zero-free region
   `β ≤ 1 - c/log(|γ|+2)` (Hadamard product + the 3-4-1 inequality).  The repository
   already formalizes the deduction in
   `contour/smxvckdmw/m6/ZeroFreeConditional.lean`
   (`WeilZeroFree.zero_free_region_of_linear_halfPlane_and_local`), conditional on
   the two standard polylogarithmic bounds `HalfPlaneLogDerivLinear` and
   `LocalRegularLinear`; those are the usual Hadamard/partial-fraction estimates for
   `ζ'/ζ`.  The zero-free region gives a uniform bound on `|Im ρ|` for zeros with
   `Re ρ ≥ σ`, and compactness of that bounded box plus discreteness of zeros gives
   finiteness.  This exact fact is not proved unconditionally in Mathlib or in the
   repository, so it is retained as the first field of H.
2. **`no_real`** (no real nontrivial zeros).  Elementary via Dirichlet's eta
   function: for `0 < s < 1`,
   `η(s) = Σ_{n≥1} (-1)^{n-1} n^{-s} = (1 - 2^{1-s}) ζ(s)`.
   The alternating series converges and is strictly positive by the alternating
   series test (the terms decrease to 0; the first partial sums bound it below by
   `1 - 2^{-s} > 0`), while `1 - 2^{1-s} < 0`; hence `ζ(s) < 0` for `0 < s < 1`.
   Thus a nontrivial zero cannot have `Im ρ = 0`.
3. **`abs_summable`** (absolute summability of `|Φ_f(ρ)|²` over the nontrivial
   zeros).  If `supp f ⊆ [-R,R]`, then for every `N` there is `C_N` with
   `|Φ_f(σ+it)| ≤ C_N exp(R|σ-1/2|) (1+|t|)^{-N}` (repeated integration by parts
   in `u`).  On the critical strip, `|Φ_f(ρ)|² ≤ C_N² e^R (1+|ρ|)^{-2N}`.  By the
   Riemann–von Mangoldt bound `N(T) = O(T log T)` (unconditionally proved in the
   repository as `WeilZeroConv.ZeroCountingBound` /
   `WeilCritLineRe.zeroCountingBound_unconditional`; the decay machinery is
   `WeilFourier.exists_Phi_decay_strip_pow` in
   `contour/smxva4tu4/m4/FourierDecay.lean`), summing over dyadic annuli
   `2^k ≤ |ρ| < 2^{k+1}` converges for `2N > 2`.  Hence the series is absolutely
   summable.  These repository ingredients are not imported here because the
   present file is self-contained over `import Mathlib` + the base copy; H isolates
   exactly this analytic input.

## What is not done

* The three fields of `WeilConverseHyp` are not discharged inside
  `WeilConverseReduction.lean`; in particular the unconditional de la Vallée
  Poussin zero-free region and the unconditional absolute-summability lemma are
  left as the precise hypothesis H.  (The repository has the ingredients for the
  latter and a conditional reduction for the former.)
* No geometric-side / explicit-formula evaluation of `Re Q_T(f)` is used; the
  construction is entirely on the zero side, as required by direction d3.

## Axiom transcript

`#print axioms` lines from the final compilation:

```text
'WeilConverseReduction.weilConverse_of_hyp' depends on axioms: [propext, choice, Quot.sound]
'WeilConverseReduction.exists_neg_tsum_translateSymm' depends on axioms: [propext, choice, Quot.sound]
'WeilConverseReduction.tsum_zeroTerm_translateSymm_re_eq' depends on axioms: [propext, choice, Quot.sound]
'WeilConverseReduction.orbitSum_translateSymm' depends on axioms: [propext, choice, Quot.sound]
'WeilConverseReduction.localizedTest_Phi_eq_zero' depends on axioms: [propext, choice, Quot.sound]
'WeilConverseReduction.Phi_factorOperator' depends on axioms: [propext, choice, Quot.sound]
'WeilConverseReduction.Phi_translateSymm' depends on axioms: [propext, choice, Quot.sound]
'WeilConverseReduction.exists_offLine_zero_of_not_RH' depends on axioms: [propext, choice, Quot.sound]
'WeilConverseReduction.exists_gap_of_zeros' depends on axioms: [propext, choice, Quot.sound]
'WeilConverseReduction.isWeilLimit_of_hyp' depends on axioms: [propext, choice, Quot.sound]
```

All printed axioms are contained in `[propext, Classical.choice, Quot.sound]`.
