# m8 (direction d1) — report: rectangle residue route to `ContourShiftMult`, reduced to one growth bound

Directory: `.ultramath/smxva4tu4/m8/`

## Outcome in one paragraph

I closed the **multiplicity-corrected contour shift** `WeilCritLineRe.ContourShiftMult`
modulo a single, precisely stated analytic hypothesis `WeilCSM.HorizontalGrowthHalf`:
polynomial growth of `ζ'/ζ` on every vertical strip `1/2 ≤ Re s ≤ c` at heights `±T`.
Concretely,

* `WeilCSM.contourShiftMult_of_horizontalGrowthBound : HorizontalGrowthHalf → ContourShiftMult`
* `WeilCSM.explicitFormula31Mult_of_horizontalGrowthBound : HorizontalGrowthHalf → ExplicitFormula31Mult`
  (uses the multiplicity-weighted zero counting bound, proved unconditionally from `TargetA`)
* `WeilCSM.contourShiftReal_of_horizontalGrowthBound_simple :
    HorizontalGrowthHalf → SimpleNontrivialZeros → ContourShiftReal`
* `WeilCSM.explicitFormula31_of_horizontalGrowthBound_simple :
    HorizontalGrowthHalf → SimpleNontrivialZeros → WeilEF.ExplicitFormula31`

The remaining hypothesis is **not** a Lean gap: `HorizontalGrowthHalf` is the classical
estimate `|ζ'/ζ(σ+iT)| ≪ log² T` on `1/2 ≤ σ ≤ c` (e.g. Titchmarsh, *Theory of the
Riemann Zeta-Function*, standard bounds; our version only needs exponent `A < 2`).
No such growth bound exists in the installed Mathlib checkout (only asymptotics near
`s = 1`, `riemannZeta_ne_zero_of_one_le_re`, the functional equation, and
Phragmén–Lindelöf machinery, with no Euler–Maclaurin/approximate functional equation
representation of `ζ`), so I isolated it as an explicit named `def` rather than assuming it.
I did **not** prove `HorizontalGrowthHalf`, and therefore did **not** prove
`ContourShiftMult` / `ContourShiftReal` / `ExplicitFormula31` unconditionally.
(Consistently with m3's audit, `ContourShiftReal` alone is not expected to be provable
without simplicity: `ExplicitFormula31 → RH → SimpleNontrivialZeros`.)

## Exact remaining hypothesis (named `H`)

```lean
def WeilCSM.HorizontalGrowthBound (a b : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℝ, A < 2 ∧
    ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, a ≤ σ → σ ≤ b →
      ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ C * T ^ A ∧
      ‖logDeriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤ C * T ^ A

def WeilCSM.HorizontalGrowthHalf : Prop :=
  ∀ c : ℝ, 1 < c → HorizontalGrowthBound (1 / 2) c
```

Note the exponent is only required to satisfy `A < 2` (not `A = o(1)` or `log²`); any
polynomial bound below `T²` suffices because `|Φ_g(σ+iT)| ≤ C/(1+T²)` on the strip.

## What was proved (all in namespace `WeilCSM`, no `sorry`/`admit`/`native_decide`/`axiom`)

### `AuxLemmas.lean`
* `nontrivialZero_of_zeta_eq_zero_of_im_ne_zero` — a zero of `ζ` with `Im ≠ 0` is a
  nontrivial zero (so on `Im = ±T` there are no zeros when `H`'s hypothesis `hgood` holds).
* `stripSet_conj`, `Phi_conj_eq_self_of_re_eq_half`, `Phi_eq_ofReal_of_re_eq_half` —
  conjugation symmetry, and `Φ` is real on the critical line.
* `exists_Phi_decay_strip_half` — `∃ C ≥ 0, ∀ s, 1/2 ≤ s.re → s.re ≤ b →
  ‖Phi g s‖ ≤ C/(1 + s.im^2)` (the `a = 1/2` version of m2's draft, proved by two
  integrations by parts against `deriv (deriv g)`).

### `BoundarySetup.lean`
* `critZeros T = (stripSet T).filter (fun ρ => ρ.re = 1/2)`, `mem_critZeros`,
  `critZeros_conj`, `critZeros_im_lt` (if no zero at height `±T`).
* `exists_gap_re`, `exists_gap_im`, `zeta_zero_re_eq_half_of_gap`, `zeta_zero_im_lt` —
  finite gap lemmas controlling zeros in a strip/annulus around `[1/2, 1/2+η] × [-T-1, T+1]`.

### `BoundaryLimit.lean`
* `Flit g s = (-logDeriv ζ s) * Φ g s`, `Glit g T s = Flit g s + ∑_{ρ∈critZeros T} m_ρ Φ(ρ)/(s-ρ)`,
  `Glim g T t` (the limiting profile on the critical line, arbitrary at the finitely many
  critical-line zero ordinates).
* `zeroMult_Phi_im_eq_zero`, `crit_term_re_im` — on the critical line `m_ρ Φ(ρ) ∈ ℝ` and
  `m_ρ Φ(ρ)/(1/2+it-ρ)` is purely imaginary with imaginary part `-m_ρ Φ(ρ)/(t-γ_ρ)`.
* `exists_radius_sep`, `local_bound_ball`, `continuousAt_finset_sum_div`, and
  **`exists_bound_Glit`**: uniform bound of `Glit g T` on `1/2 < Re z ≤ 1/2+η/4, |Im z| ≤ T`
  (uses m2's `local_bound_at_zero`, compactness, and covering by separation balls).

### `BoundaryMain.lean`
* `continuousAt_Glit_off`, `Ioo_mem_nhdsGT`.
* `integral_inv_affine_eq`, **`tendsto_integral_inv_affine`**:
  `∫_{-T}^T dt/(ε + i(t-γ)) → π - i·(log(T-γ) - log(T+γ))` as `ε → 0+` (for `|γ| < T`).
* `zero_mem_critZeros`, `critZeros_conj_coeff` (`m_{conj ρ}Φ(conj ρ) = m_ρ Φ(ρ)` on the
  critical line, via m4's `analyticOrderNatAt_riemannZeta_one_sub`).
* `tendsto_Glit_half`, **`tendsto_integral_Glit`** (dominated convergence
  `∫ Glit(a+it) dt → ∫ Glim(t) dt`), `aestronglyMeasurable_Glim`, `norm_Glim_le`.
* `sum_crit_conj`, `Glim_conj` — conjugation symmetry `Glim(-t) = conj(Glim(t))`.
* **`integral_Glim_eq`**: `∫_{-T}^T Glim g T t dt = (2π · critLineRePartial g T : ℂ)`.

### `BoundaryFinal.lean`
* **`tendsto_lineIntegralTrunc_half`** (fixed `T > 0` with no zero at `|Im| = T`):
  `Tendsto (fun a => lineIntegralTrunc g a T) (𝓝[>] (1/2))`
  `  (𝓝 (critLineRePartial g T - (1/2) * ∑ ρ ∈ critZeros T, zeroMult ρ * Phi g ρ))`.
  This is the exact half-residue boundary limit at the critical line (the letter of the
  submission swaps in `(1/2)` for the critical-line zeros, obtained from the local
  principal-part subtraction, the explicit kernel limit and the cancellation of the
  `log((T-γ)/(T+γ))` terms by conjugation symmetry).
  Note: this is a substantial extra step not present in m2's draft `ContourShift.lean`
  (which stopped at `1/2 < a` rectangles).

### `MainTheorem.lean`
* **`contour_identity_half`** (fixed `T > 0`, `c > 1`, no zero at `|Im| = T`):
  ```lean
  lineIntegralTrunc g c T
    - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
    - (critLineRePartial g T : ℂ)
    = -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ((∫ x in (1 / 2)..c, Flit g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
         (∫ x in (1 / 2)..c, Flit g ((x : ℂ) + (T : ℂ) * Complex.I)))
  ```
  Proof: m2's rectangle identity `WeilContourShift.contour_identity_rect` for `a > 1/2`
  (ported as `RectShift.lean`, fixing two errors in m2's draft), then `a ↓ 1/2`, using
  `tendsto_lineIntegralTrunc_half`, continuity of the horizontal integrals at the endpoint
  (`tendsto_intervalIntegral_right_const`), eventual equality `rectZeros a c T =
  (stripSet T).filter (1/2 < ·)` (`rectZeros_eventually_eq`), eventual boundary condition
  (`hbound_eventually`), and the split `sum_strip_split`.
* **`tendsto_horizontal_half`**: under `HorizontalGrowthBound (1/2) c`, the top-minus-bottom
  horizontal integrals over `[1/2, c]` tend to `0` (explicit bound
  `2(c-1/2)·C·Cg·T^{A-2}` using `norm_horizontal_integral_le` from `RectShift` and
  `exists_Phi_decay_strip_half`).
* `norm_zeroWeight_le_one`, `measurable_Flit`, `integrable_re_Flit_crit`
  (integrability of `Re[(-ζ'/ζ)(1/2+it) Φ(1/2+it)]`, re-proved from `ae_re_neg_logDeriv_zeta_critical_line`
  and `integrable_fhat_norm_pow2_weil`), `continuousAt_Flit`.

### `Assembly.lean`
* `tendsto_tail_norm_Ioc`, `tendsto_tail_norm_Ioc_neg` — tails of integrable functions over
  `[T, T+1]` and `[-(T+1), -T]` tend to 0.
* `norm_symIntervalIntegral_diff_le` — `‖∫_{-T}^T F - ∫_{-T'}^{T'} F‖ ≤ 4M` when
  `|T'-T| ≤ 1` and `‖F‖ ≤ M` on the annulus `T-1 ≤ |t| ≤ T+1`.
* `norm_zeroSummand_le`, **`zeroSum_diff_bound`** — the difference of the multiplicity-weighted
  strip sums at `T` and `T'` (with `|T'-T| ≤ 1/T²`) is
  `≤ C₀ · ((T+2) log(T+2)) / (1 + (T-1)²) = o(1)`, using the unconditional
  `TargetA.exists_multiplicity_zeroCountingBound` and `WeilZeroConv.norm_Phi_le`.
* `exists_good_near` — for `T ≥ 3` there is `T' ∈ [T-1/T², T+1/T²]`, `T' ≥ 2`, with no
  zero of `ζ` on `Im = ±T'`.

### `Final.lean`
* `abs_critLineRePartial_sub_le` — `|critLineRePartial g T - critLineRePartial g T'|`
  controlled by the integrable tails of `Re Flit` on `(1/2)`.
* `lineIntegralTrunc_diff_bound` — `‖lineIntegralTrunc g c T - lineIntegralTrunc g c T'‖ ≤
  (1/(2π))·4·(C (T+1)^{max A 0} Cg / (1+(T-1)²))` for `T ≥ 3`, `|T'-T| ≤ 1/T²`.
* `tendsto_rpow_mul_inv_one_add_sq_sub`, `tendsto_log_mul_inv_one_add_sq_sub` — the two
  explicit bounds tend to `0`.
* **`contourShiftMult_of_horizontalGrowthBound : HorizontalGrowthHalf → ContourShiftMult`**
  — for `T ≥ N`, choose `T'` good near `T` (`exists_good_near`); for good `T'`,
  `D(T') = -(1/2πi)(B_{T'}-U_{T'})` is `< ε/2` by `contour_identity_half` +
  `tendsto_horizontal_half`; then `D(T) - D(T')` is bounded by the three differences
  (`lineIntegralTrunc_diff_bound`, `zeroSum_diff_bound`, `abs_critLineRePartial_sub_le`)
  each `< ε/6`.
* Corollaries:
  * `multZeroCountingBound_unconditional : MultZeroCountingBound`
  * **`explicitFormula31Mult_of_horizontalGrowthBound : HorizontalGrowthHalf → ExplicitFormula31Mult`**
  * **`contourShiftReal_of_horizontalGrowthBound_simple : HorizontalGrowthHalf → SimpleNontrivialZeros → ContourShiftReal`**
  * **`explicitFormula31_of_horizontalGrowthBound_simple : HorizontalGrowthHalf → SimpleNontrivialZeros → WeilEF.ExplicitFormula31`**
  * `explicitFormula_of_horizontalGrowthBound_simple : ... → WeilEF.ExplicitFormula`

## Files

| file | origin | contents |
|---|---|---|
| `WeilEFBase.lean`, `Contour.lean`, `WeilZeroConv.lean`, `GaussDigammaProof.lean`, `ZeroCounting.lean`, `CritLineRe.lean`, `MultBasic.lean`, `BallStripAgreement.lean`, `MellinPerron.lean`, `CorrectedReduction.lean`, `MultOneSub.lean`, `ZeroStructure.lean`, `XiBasic.lean`, `GrowthTest.lean`, `TopInt.lean`, `LambdaBound.lean`, `XiGrowth.lean`, `TargetA.lean`, `TargetAMultiplicity.lean`, `BallStripMult.lean`, `CorrectedReductionMult.lean` | verbatim copies from `results/lean/weil_positivity/contour/` | the accepted base interface (definitionally the same `WeilCritLineRe.ContourShiftMult`, `WeilEF.*`, `WeilContour.*`) |
| `RectResidue.lean`, `ZetaLocal.lean`, `Exp.lean` | verbatim copies of m2's helpers | `RectTest.rectBoundary_eq_sum_residues`, `ZetaLocal.riemannZeta_local_factor`, … |
| `RectShift.lean` | m2's draft `ContourShift.lean` with two errors fixed (`calc` `...` placeholder at line 723; `T^A/T^2 = T^(A-2)` at line 782) | `WeilContourShift.contour_identity_rect`, `norm_horizontal_integral_le`, `exists_Phi_decay_strip`, `local_bound_at_zero`, … |
| `AuxLemmas.lean` | new | basic helpers and strip decay of `Φ` at `Re ≥ 1/2` |
| `BoundarySetup.lean` | new | `critZeros`, gap lemmas |
| `BoundaryLimit.lean` | new | `exists_bound_Glit` etc. |
| `BoundaryMain.lean` | new | `integral_Glim_eq`, `tendsto_integral_Glit`, `tendsto_integral_inv_affine` |
| `BoundaryFinal.lean` | new | **`tendsto_lineIntegralTrunc_half`** |
| `MainTheorem.lean` | new | **`contour_identity_half`**, **`tendsto_horizontal_half`**, `sum_strip_split`, … |
| `Assembly.lean` | new | tail lemmas, `zeroSum_diff_bound`, `exists_good_near` |
| `Final.lean` | new | **`contourShiftMult_of_horizontalGrowthBound`** and corollaries |
| `Axioms.lean`, `Axioms.out` | new | `#print axioms` + `#check` transcript |
| `build.sh` | new | clean rebuild script (137 s) |

## Axioms output

`Axioms.out` contains `#print axioms` for all main theorems; every line is
`[propext, Classical.choice, Quot.sound]` (e.g.
`'WeilCSM.contourShiftMult_of_horizontalGrowthBound' depends on axioms: [propext, Classical.choice, Quot.sound]`).
No `sorry`, `admit`, `native_decide` or `axiom` occurs in any file written here.

## Rebuild

```bash
cd .ultramath/smxva4tu4/m8
./build.sh
```

(equivalently, for each file in the order listed in `build.sh`:
`LEAN_PATH="$PWD:$LEAN_PATH" lean -o X.olean X.lean`, then `lean Axioms.lean`).

## Honest limitations

* `HorizontalGrowthHalf` (`∃ C ≥ 0, ∃ A < 2, ∀ T ≥ 2, ∀ σ ∈ [1/2,c], ‖ζ'/ζ(σ±iT)‖ ≤ C T^A`)
  is **not proved** here; it is the smallest missing analytic ingredient found by grep
  (Mathlib has no growth estimate for `ζ'/ζ` or even for `ζ` in the critical strip).
  It is a standard theorem of analytic number theory, so the implication above is not
  vacuous, but it is not formalized.
* Accordingly `ContourShiftMult`, `ContourShiftReal` and `ExplicitFormula31` are **not**
  proved unconditionally. What is unconditional here is the boundary limit
  `tendsto_lineIntegralTrunc_half`, the rectangle identity at the critical line
  `contour_identity_half`, and the reduction from horizontal growth to the full formula.
* The target `ContourShiftReal` (distinct zeros, no simplicity) is not expected to be
  provable unconditionally without proving simplicity of zeros under RH (m3's audit);
  the multiplicity-corrected statement `ContourShiftMult` is the honest target, and it is
  exactly what reduces to `HorizontalGrowthHalf`.
