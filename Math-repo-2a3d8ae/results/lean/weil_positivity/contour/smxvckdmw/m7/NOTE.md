# m7 (direction d1) — leftover draft (not accepted)

The member's run was stopped without a submission, so this is a **leftover draft**, not an
accepted result.  It is folded here (54 `.lean` files after the rename below, the member's `REPORT.md`,
`build.sh` and its compiler-log `.out` files).

## Status

* **Not accepted.**  The run was stopped; no submission was made.
* **Module-name collision repaired (20 December 2026).**  As left, the member had
  replaced the canonical `FinalAssembly.lean` by its own module (namespace `WeilXiBound`,
  importing `ZetaLogDeriv`, `GoodHeight`, `XiBound`), and `GoodHeight.lean` imports
  `CondAssembly`, whose canonical chain reaches `PVBridge`, which imports `FinalAssembly`:
  the flat directory therefore had the import cycle
  `FinalAssembly → ZetaLogDeriv → GoodHeight → CondAssembly → … → PVBridge → FinalAssembly`.
  Repair: the member's module is now `XiFinalAssembly.lean`, the canonical
  `FinalAssembly.lean` is restored (copy of `../../FinalAssembly.lean`), and
  `Combined.lean`, `Check2.lean`, `TA.lean` import `XiFinalAssembly`.  The directory now
  compiles as a whole: clean rebuild in `.scratch/verify_m7fix` (54 `.lean` files) exits 0
  and the nested sweep (`results/lean_sweep_nested.txt`) records 54/54 exit 0 for it.
  The member's own `REPORT.md` records that `Combined.lean` was never recompiled (out of
  memory) and that the two analytic inputs `XiLogNormLowerBound` and `DigammaGrowthBound`
  were left unproved.
* **Superseded.**  The good-height reduction of `GoodHeight.lean` duplicates the route
  later closed unconditionally by m5 (`../m5/`, `GoodHeight.contourShiftMult_of_good_heights`).
  The two analytic hypotheses are not needed for that closure.

## Files

43 byte-identical canonical copies of `results/lean/weil_positivity/contour/` sources;
three modified canonical names and seven new files:

| file | contents |
|---|---|
| `GoodHeight.lean` (namespace `WeilCritLineRe`) | `GoodHeight T := ∀ ρ, NontrivialZero ρ → 1 / T^2 ≤ |T − |ρ.im||`; `GoodHeightGrowthBound` (polynomial bound for `ζ′/ζ(σ ± iT)` on `1/2 ≤ σ ≤ c` at good heights, `T ≥ 3`, any exponent `A`: no `A < 1`/`A < 2` restriction is needed); `exists_goodHeight_near`, `exists_goodHeight_near′` (density of good heights from `zeroCountingBound_unconditional`); `exists_hcorrHalf_bound_goodheight`, `contourErrMult_asymptotic_lipschitz`, `tendsto_zero_of_good_bound`, `tendsto_contourErrMult_of_goodHeightGrowthBound`; `contourShiftMult_of_goodHeightGrowthBound : GoodHeightGrowthBound → ContourShiftMult`, `explicitFormula31Mult_of_goodHeightGrowthBound`, `contourShiftReal_of_goodHeightGrowthBound_and_simple`, `explicitFormula31_of_goodHeightGrowthBound_simple` |
| `XiBound.lean` (namespace `WeilXiBound`) | `XiLogNormLowerBound : ∃ C ≥ 0, ∀ c, 3 ≤ ‖c‖ → (∀ ρ, xi ρ = 0 → ‖c‖^(−2) ≤ ‖c − ρ‖) → −C‖c‖³ ≤ log ‖xi c‖`; `exists_differentiable_log_on_ball`, `norm_logDeriv_le_of_ball` (Borel–Carathéodory on a ball), `local_xi_logDeriv_bound : XiLogNormLowerBound → ‖logDeriv xi c‖ ≤ C ‖c‖^6` |
| `ZetaLogDeriv.lean` (namespace `WeilXiBound`) | `GammaR_eq_exp_mul`, `hasDerivAt_GammaR`, `logDeriv_GammaR_eq`; `DigammaGrowthBound : ∀ K, ∃ C ≥ 0, ∀ s, 1/4 ≤ s.re → s.re ≤ K → ‖ψ(s)‖ ≤ C (1 + |s.im|)`; `logDeriv_zeta_eq : logDeriv ζ s = logDeriv xi s − 1/s − 1/(s−1) − logDeriv Gammaℝ s` for `Re s > 0`, `s ≠ 1`, `ζ(s) ≠ 0` |
| `FinalAssembly.lean` (namespace `WeilXiBound`) | `goodHeightGrowthBound_of : XiLogNormLowerBound → DigammaGrowthBound → WeilCritLineRe.GoodHeightGrowthBound` |
| `Combined.lean` (namespace `WeilXiBound`) | `contourShiftMult_of_analytic_inputs`, `explicitFormula31Mult_of_analytic_inputs`, `contourShiftReal_of_analytic_inputs_simple`, `explicitFormula31_of_analytic_inputs_simple` (compositions of `goodHeightGrowthBound_of` with `GoodHeight.lean`) |
| `CondAssembly.lean` | canonical `CondAssembly.lean` with the unused `HorizontalGrowthBoundStrip` argument of `contourErrMult_re_eq_neg_hcorr` dropped |
| `Check1.lean`, `Check2.lean`, `TA.lean`, `TB.lean`, `Scratch.lean` | `#print axioms` and import checks; `TA`/`TB` only import |
