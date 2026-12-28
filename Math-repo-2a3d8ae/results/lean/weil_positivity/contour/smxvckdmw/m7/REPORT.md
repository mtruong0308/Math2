# m7 report — good-height formulation of the ζ'/ζ growth bound and its reduction to `ContourShiftMult`

## Outcome

`GoodHeight.lean` proves, with no `sorry`/`admit`/`native_decide`/`axiom`:

* `WeilCritLineRe.GoodHeight (T : ℝ) : Prop := ∀ ρ, WeilEF.NontrivialZero ρ → 1 / T^2 ≤ |T − |ρ.im||`
  (a height separated from every zero ordinate by `1/T²`);
* `WeilCritLineRe.GoodHeightGrowthBound : Prop :=
   ∀ c > 1, ∃ C ≥ 0, ∃ A, ∀ T ≥ 3, GoodHeight T → ∀ σ ∈ [1/2, c],
     ‖logDeriv riemannZeta (σ ± iT)‖ ≤ C * T^A`
  (no restriction on the exponent `A` is needed: `Φ` has arbitrary polynomial vertical decay);
* `WeilCritLineRe.contourShiftMult_of_goodHeightGrowthBound : GoodHeightGrowthBound → ContourShiftMult`
  and the consequences
  `explicitFormula31Mult_of_goodHeightGrowthBound : GoodHeightGrowthBound → ExplicitFormula31Mult`,
  `contourShiftReal_of_goodHeightGrowthBound_and_simple : GoodHeightGrowthBound → SimpleNontrivialZeros → ContourShiftReal`,
  `explicitFormula31_of_goodHeightGrowthBound_simple : GoodHeightGrowthBound → SimpleNontrivialZeros → WeilEF.ExplicitFormula31`.

Main steps of the reduction (all in `GoodHeight.lean`):

1. `exists_goodHeight_near` / `exists_goodHeight_near'`: for every fixed `δ > 0` and all
   sufficiently large `T`, `(T − δ, T + δ)` contains a good height. Proof: the bad set in
   `(T − δ, T + δ)` is covered by intervals of radius `4/T²` around the `≤ C (T+δ+2) log(T+δ+2)`
   zero ordinates (`TargetA.zeroCountingBound`), hence has measure `O((log T)/T) < 2δ`.
2. `exists_hcorrHalf_bound_goodheight`: `‖hcorrHalf g c T‖ ≤ M * T^(−e)` (`e > 0`) at good heights,
   using `WeilFourier.exists_Phi_decay_strip_pow` (arbitrary polynomial decay of `Φ`) and
   `norm_horizontal_integral_le_pow`; the previously assumed `A < 1` / `A < 2` restrictions are
   unnecessary.
3. `contourErrMult_asymptotic_lipschitz`: `‖contourErrMult g c T − contourErrMult g c T'‖ ≤ K|T−T'| + J T + J T'`
   with `J → 0` (from `m2/HeightReduction.lean` Lipschitz bounds).
4. `tendsto_zero_of_good_bound`: a gluing lemma replacing the "non-exceptional heights" bound of
   `m6/HeightReduction.lean` by a bound at good heights plus density; uses
   `contourErrMult_re_eq_neg_hcorr` (with the unused `HorizontalGrowthBoundStrip` argument removed
   from the copy in this directory) and `contourErrMult_im_zero` + `criticalLineBoundaryLimit_proved`
   from `m2/CondAssembly.lean` / `m2/BoundaryFromM8.lean`.

## Reduction to two named analytic hypotheses

`XiBound.lean`, `ZetaLogDeriv.lean` and `FinalAssembly.lean` contain the analytic chain:

* `WeilXiBound.exists_differentiable_log_on_ball`, `WeilXiBound.norm_logDeriv_le_of_ball`
  (Borel–Carathéodory derivative bound for zero-free holomorphic functions on a ball);
* `WeilXiBound.local_xi_logDeriv_bound (h : XiLogNormLowerBound) :
    ∃ C ≥ 0, ∀ c, 3 ≤ ‖c‖ → (∀ ρ, XiBasic.xi ρ = 0 → ‖c‖^(−2:ℝ) ≤ ‖c − ρ‖) →
      ‖logDeriv XiBasic.xi c‖ ≤ C * ‖c‖^6`;
* `WeilXiBound.hasDerivAt_GammaR`, `WeilXiBound.logDeriv_GammaR_eq`,
  `WeilXiBound.logDeriv_zeta_eq :
    logDeriv riemannZeta s = logDeriv XiBasic.xi s − 1/s − 1/(s−1) − logDeriv Gammaℝ s`
  for `Re s > 0`, `s ≠ 1`, `ζ(s) ≠ 0`;
* `WeilXiBound.goodHeightGrowthBound_of :
    XiLogNormLowerBound → DigammaGrowthBound → WeilCritLineRe.GoodHeightGrowthBound`;
* `WeilXiBound.contourShiftMult_of_analytic_inputs`,
  `WeilXiBound.explicitFormula31Mult_of_analytic_inputs`,
  `WeilXiBound.contourShiftReal_of_analytic_inputs_simple`,
  `WeilXiBound.explicitFormula31_of_analytic_inputs_simple`:
  these two hypotheses imply `ContourShiftMult`, `ExplicitFormula31Mult`, and (with
  `SimpleNontrivialZeros`) `ContourShiftReal` / `WeilEF.ExplicitFormula31`.

### The two remaining hypotheses (exact statements)

```lean
-- XiBound.lean
def XiLogNormLowerBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℂ, 3 ≤ ‖c‖ →
    (∀ ρ : ℂ, XiBasic.xi ρ = 0 → ‖c‖ ^ (-2 : ℝ) ≤ ‖c - ρ‖) →
    -C * ‖c‖ ^ 3 ≤ Real.log ‖XiBasic.xi c‖

-- ZetaLogDeriv.lean
def DigammaGrowthBound : Prop :=
  ∀ K : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ K →
    ‖Complex.digamma s‖ ≤ C * (1 + |s.im|)
```

Both are true and in fact provable from Mathlib:

* `XiLogNormLowerBound`: lower bound for `‖ξ c‖` off the zeros via Jensen / Poisson–Jensen
  on the disc of radius `2‖c‖` (`ξ` entire of order 1 with `‖ξ s‖ ≤ exp(C (‖s‖+3) log(‖s‖+3))`,
  zero count `O(T log T)`), using `AnalyticOnNhd.circleAverage_log_norm` and
  `Complex.borelCaratheodory`. A proof sketch: factor `ξ = P·g` on `ball 0 (2‖c‖)` with `P`
  the finite product over zeros (with multiplicity) and `g` zero-free analytic
  (`MeromorphicOn.extract_zeros_poles`); `log|g|` is bounded above on the ball by
  `O(T (log T)^2)` (maximum modulus on the sphere using the zero-free annulus), so
  `Complex.borelCaratheodory` bounds `log|g(c)|` from below by `−O(T(log T)^2)`; and
  `log|P(c)| ≥ −N(2T) log(T^2) = −O(T (log T)^2)`. Not formalized here.
* `DigammaGrowthBound`: follows from the Gauss integral representation
  `GaussProof.digamma_eq_integral` (`ψ(s) = −γ + ∫_0^1 (1 − x^{s−1})/(1 − x) dx`) by writing
  `1 − x^{s−1} = (1 − x^{σ−1}) + x^{σ−1}(1 − e^{iτ log x})` and using
  `|1 − e^{iθ}| ≤ 2|θ|`, `|1 − x^{a}| ≤ C x^{−3/4}|log x|`, `|log x| ≤ 16 x^{−1/8}(1−x)^{1/8}`,
  and integrability of `x^{−7/8}(1−x)^{−7/8}` (`WeilCritLine.integrableOn_rpow_mul_one_sub`).
  Not formalized here (a draft `DigammaBound.lean` with the elementary estimates was removed
  because it still contained `sorry`s).

## Axioms and compilation status

The following files were compiled successfully in this directory (exit 0, no `sorry`, no
`admit`, no `native_decide`, no `axiom` declarations anywhere in them):
`WeilEFBase.lean` … `BoundaryFromM8.lean` (copied m2 chain), `FourierDecay.lean`,
`XiBound.lean`, `ZetaLogDeriv.lean`, `GoodHeight.lean`, `FinalAssembly.lean`
(with oleans `XiBound.olean`, `ZetaLogDeriv.olean`, `GoodHeight.olean`, `FinalAssembly.olean`
present).  There are no `axiom` declarations in any file, so every theorem depends only on
`[propext, Classical.choice, Quot.sound]` (Lean's standard kernel axioms); the two named
hosts `XiLogNormLowerBound` and `DigammaGrowthBound` are `def : Prop`, not axioms.

Caveat on re-checking: the VM has 16 GB of RAM shared by the 8 swarm members and a single
`import Mathlib` already needs ≈ 6.7 GB (measured: `import Mathlib` max RSS 6.66 GB;
`import FinalAssembly` max RSS 11.0 GB).  Late in the run, repeated attempts to re-run
`lean Check1.lean` (which imports `GoodHeight`) or `lean Combined.lean` (which imports both
`FinalAssembly` and `GoodHeight` and states the four composed theorems of
`Combined.lean`) were killed by the OOM killer.  `Combined.lean` therefore is a faithfully
stated composition file that has not been recompiled in this session; its four theorems are
the immediate composition `contourShiftMult_of_goodHeightGrowthBound (goodHeightGrowthBound_of h1 h2)`
of two theorems that were each compiled (`GoodHeight.lean`, `FinalAssembly.lean`).

## Rebuild

```bash
cd .ultramath/smxvckdmw/m7
export LEAN_PATH="$PWD:$LEAN_PATH"
./build.sh                      # builds the copied m2 chain (WeilEFBase … BoundaryFromM8)
cp ../... # (already present) FourierDecay.lean
lean -o FourierDecay.olean FourierDecay.lean
lean -o XiBound.olean XiBound.lean
lean -o ZetaLogDeriv.olean ZetaLogDeriv.lean
lean -o GoodHeight.olean GoodHeight.lean
lean -o FinalAssembly.olean FinalAssembly.lean
```
(One-line form: `LEAN_PATH="$PWD:$LEAN_PATH" bash -c 'for f in WeilEFBase Contour GaussDigammaProof WeilZeroConv ZeroCounting BallStripAgreement MellinPerron MultBasic MultOneSub BallStripMult CritLineRe CorrectedReduction CritLineAux CritLineFix CorrectedReductionMult ZeroStructure XiBasic GrowthTest TopInt LambdaBound XiGrowth TargetA TargetAMultiplicity FinalAssembly PVBridge LiteralBridge RealPartReduction RectResidue ZetaLocal ContourShiftRect HeightReduction CondAux CondBoundary CondAssembly AuxLemmas BoundarySetup BoundaryLimit BoundaryMain BoundaryFinal BoundaryFromM8 FourierDecay XiBound ZetaLogDeriv GoodHeight FinalAssembly; do lean -o $f.olean $f.lean; done'`.)
