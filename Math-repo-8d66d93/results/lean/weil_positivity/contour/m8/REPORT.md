# m8 (d4 / CritLineIntegrable) — report

Directory: `.ultramath/smxv8777k/m8/`

## Outcome in one paragraph

The literal hypothesis `WeilContour.CritLineIntegrable` is **false** (whenever ζ has a zero on
Re = 1/2 whose Φ-value is nonzero): near a critical-line zero `ρ = 1/2 + iγ` of order `m ≥ 1`,
`-ζ'/ζ(1/2+it) = -im/(t-γ) + O(1)`, so the integrand has `‖·‖ ~ c/|t-γ|` and `∫ dt/|t| = ∞`.
I proved this in Lean (`not_integrable_critLine_of_zero`) and replaced the hypothesis by the
**symmetric principal-value (real-part) critical-line term** `critLinePV`, whose limit is proved
unconditionally:

* `WeilCritLine.tendsto_two_mul_critLinePV (hg : EvenRealTest g) :
      Tendsto (fun T => 2 * critLinePV g T) atTop (𝓝 (archIntegral g : ℂ))`
* `WeilCritLine.explicitFormula31_of_hypotheses' :
      WeilContour.MellinPerron → WeilCritLine.ContourShiftStripPV →
      WeilContour.BallStripAgreement → WeilEF.ExplicitFormula31`
  (this is the contour reduction with `CritLineIntegrable` removed; the only change in the
  contour-shift statement is that the critical-line term is `critLinePV` instead of the
  ill-posed `critLinePartial`).

## Files

| file | contents |
|---|---|
| `weil_explicit_formula.lean` | verbatim copy of `results/lean/weil_positivity/weil_explicit_formula.lean` (base definitions) |
| `Contour.lean` | verbatim copy of `leftovers/m4_contour/Contour.lean` with `import WeilEFBase` → `import weil_explicit_formula` |
| `WeilZeroConv.lean` | verbatim copy of `leftovers/m1_convergence/WeilZeroConv.lean` (only used for `norm_Phi_le`) |
| `GaussDigammaProof.lean` | verbatim copy of `unconditional/GaussDigammaProof.lean` (only used for `GaussProof.digamma_re_eq_integral`) |
| `CritLineAux.lean` | elementary bounds on `Re ψ(1/4+it/2)` (namespace `WeilCritLine`) |
| `CritLineFix.lean` | **main file**: `psiR`, `phi`, `critLinePV`, integrability, limit theorem, corrected reduction |
| `RefuteCritLine.lean` | `not_integrable_critLine_of_zero` (refutation of the literal `CritLineIntegrable` at a critical-line zero) |
| `Axioms.lean`, `Statements.lean` | `#print axioms` and `#check` transcripts |

## Main definitions and theorems (namespace `WeilCritLine`, file `CritLineFix.lean`)

```lean
noncomputable def psiR (t : ℝ) : ℝ :=
  -(1/2) * Real.log Real.pi + (1/2) * (Complex.digamma (1/4 + Complex.I * (t:ℂ) / 2)).re
noncomputable def phi (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u : ℝ, g u * Real.cos (t * u)
noncomputable def critLinePV (g : ℝ → ℝ) (T : ℝ) : ℂ :=
  (((1 / (2 * Real.pi)) * ∫ t in (-T)..T, psiR t * phi g t : ℝ) : ℂ)
```

1. `digamma_re_bound` (`CritLineAux.lean`):
   `∃ C > 0, ∀ t : ℝ, |(Complex.digamma (1/4 + I*t/2)).re| ≤ C * (1 + |t|^(1/8))`.
   Proved from Gauss's integral representation `GaussProof.digamma_re_eq_integral`
   (`ψ(z) = -γ + ∫_0^1 (1-x^{z-1})/(1-x) dx`) with the elementary estimate
   `|1 - cos θ| ≤ 2|θ|^(1/8)` and `|log x| ≤ (1-x)/x`.
2. `exists_psiR_bound`, `exists_phi_bound`, `ratio_le_rpow`:
   `|psiR t| ≤ A(1+|t|^(1/8))`, `|phi g t| ≤ C/(1+t²)` (from `WeilZeroConv.norm_Phi_le`),
   `(1+|t|^(1/8))/(1+t²) ≤ 2 (1+t²)^(-15/16)`.
3. `integrable_psiR_phi (hg : EvenRealTest g) : Integrable (fun t => psiR t * phi g t)`
   (domination by `(2AC)(1+‖t‖²)^(-15/16)` and `integrable_rpow_neg_one_add_norm_sq`).
4. `tendsto_two_mul_critLinePV (hg : EvenRealTest g) :
      Tendsto (fun T : ℝ => 2 * critLinePV g T) atTop (𝓝 (archIntegral g : ℂ))`
   — the unconditional replacement for (3.6) as a limit statement.  Proof: write the complex
   integrand as `Re + i·Im`; `Im(-ζ'/ζ(1/2+it))` is odd
   (`Contour.im_neg_logDeriv_zeta_critical_line_odd`) and `Φ g(1/2+it)` is real and even, so the
   symmetric imaginary part integrates to 0; `Re(-ζ'/ζ) = psiR` a.e.
   (`Contour.ae_re_neg_logDeriv_zeta_critical_line`, i.e. (3.5)); then
   `intervalIntegral_tendsto_integral` plus `integrable_psiR_phi`.
5. `ContourShiftStripPV : Prop := ∀ g, EvenRealTest g → ∀ c : ℝ, 1 < c →
      Tendsto (fun T => lineIntegralTrunc g c T
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
        - critLinePV g T) atTop (𝓝 0)`.
6. `explicitFormula31_of_hypotheses' (hMP : MellinPerron) (hCS : ContourShiftStripPV)
      (hBS : BallStripAgreement) : ExplicitFormula31`.
   Proof follows `WeilContour.explicitFormula31_of_hypotheses`, replacing
   `critLinePartial`/`critLineIntegral` by `critLinePV` and the unconditional limit (4).
7. `RefuteCritLine.not_integrable_critLine_of_zero (hg) (hζ : ζ(1/2+iγ)=0)
      (hφ : Φ g(1/2+iγ) ≠ 0) :
      ¬ Integrable (fun t => (-logDeriv ζ(1/2+it)) * Φ g(1/2+it))`.
   Proof: `meromorphicOrderAt (logDeriv ζ) ρ = -1`
   (`meromorphicOrderAt_logDeriv_eq_neg_one`), so `logDeriv ζ z = G z/(z-ρ)` with `G` analytic,
   `G ρ ≠ 0`; on the critical line `‖logDeriv ζ(1/2+it)‖ ≥ c/|t-γ|` near γ, and
   `‖Φ g(1/2+it)‖ ≥ c' > 0`; `(t-γ)⁻¹` is not integrable on `Ioo γ (γ+δ)`
   (`intervalIntegrable_sub_inv_iff`).

## Remaining hypotheses (exact statements)

Target B (`WeilEF.ExplicitFormula31`) is now reduced to the following three propositions; none of
them involves the critical-line integral any more.

* `WeilContour.MellinPerron` (proved by m7, direction d3):
  `∀ g, EvenRealTest g → ∀ c, 1 < c → Tendsto (fun T => lineIntegralTrunc g c T) atTop (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ))`
* `WeilCritLine.ContourShiftStripPV` (the residue-theorem contour shift; m2/m4 direction):
  the statement displayed in item 5 above.
* `WeilContour.BallStripAgreement` (proved from `ZeroCountingBound` by m4, direction d2):
  `∀ g, EvenRealTest g → Tendsto (fun T => (∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ)) atTop (𝓝 0)`.

Caveats (mathematical, not Lean gaps):

* `CritLineIntegrable` is not provable: `not_integrable_critLine_of_zero` shows it forces
  `Φ g(1/2+iγ) = 0` at every critical-line zero γ, and m3 proved (finding f8) that then
  `ζ(1/2+it) ≠ 0` for all t (refuted by Hardy's theorem, not formalised).
* The zero sums `∑ ρ ∈ zeroSet T, Phi g ρ` are over **distinct** zeros (a `Finset`), while
  residues count multiplicity.  So `ContourShiftStripPV` (and the literal
  `ExplicitFormula31`) is true only under simplicity of the zeros or after replacing the sum by
  a multiplicity-weighted one (`zeroMult ρ = analyticOrderNatAt ζ ρ`; cf. m4's
  `ExplicitFormula31Mult`).  `tendsto_two_mul_critLinePV` itself is multiplicity-free.
* Nothing here is claimed about Target A (`ZeroCountingBound`) or `WeilConverse` (out of scope).

## Axioms (`LEAN_PATH="$PWD:$LEAN_PATH" lean Axioms.lean`)

Every `#print axioms` line is `[propext, Classical.choice, Quot.sound]`:

```
'WeilCritLine.exists_psiR_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilCritLine.integrable_psiR_phi' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilCritLine.tendsto_two_mul_critLinePV' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilCritLine.explicitFormula31_of_hypotheses'' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilCritLine.not_integrable_critLine_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilCritLine.digamma_re_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'GaussProof.digamma_re_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilZeroConv.norm_Phi_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry`, `admit`, `native_decide` or `axiom` occurs.

## Rebuild (from this directory, ~50 s)

```
LEAN_PATH="$PWD:$LEAN_PATH" lean -o weil_explicit_formula.olean weil_explicit_formula.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o GaussDigammaProof.olean GaussDigammaProof.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o Contour.olean Contour.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o WeilZeroConv.olean WeilZeroConv.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o CritLineAux.olean CritLineAux.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o CritLineFix.olean CritLineFix.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o RefuteCritLine.olean RefuteCritLine.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean Axioms.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean Statements.lean
```
