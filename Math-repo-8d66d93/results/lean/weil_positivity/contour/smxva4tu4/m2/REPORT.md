# m2 (d4) — PV / critical-line interpolation bridge and a conditional multiplicity-corrected contour shift

Directory: `.ultramath/smxva4tu4/m2/`

## Outcome in one paragraph

I did **not** prove `WeilCritLineRe.ContourShiftReal` or `WeilCritLineRe.ContourShiftMult`
unconditionally.  The complete verified contribution is:

1. **PV bridge.** `critLineRePartial` and m8's `WeilCritLine.critLinePV` are **exactly
   equal** for every `T` (`critLineRePartial_cast_eq_critLinePV`), so
   `ContourShiftReal ↔ WeilCritLine.ContourShiftStripPV` and the multiplicity-corrected
   `ContourShiftMult` is equivalent to its PV form `ContourShiftMultPV`.
2. **Explicit-formula equivalences.** `ContourShiftReal ↔ ExplicitFormula31 ↔
   ExplicitFormula` and `ContourShiftMult ↔ ExplicitFormula31Mult ↔ ExplicitFormulaMult`
   (the converses of the existing reductions, via `MellinPerron`,
   `tendsto_two_mul_critLineRePartial`, `BallStripAgreement`, `sum_strip_weighted`); plus
   unconditional reductions from the PV forms via m8's `explicitFormula31_of_hypotheses'`.
3. **Literal/vs-corrected bridge.** Away from critical-line zeros the literal
   `critLinePartial` equals `critLineRePartial`, hence `ContourShiftStrip ↔
   ContourShiftReal` under `∀ t, ζ(1/2+it) ≠ 0`; and under simplicity
   `ContourShiftReal ↔ ContourShiftMult`.
4. **Real-part reduction.** Conjugation symmetry (`analyticOrderNatAt_riemannZeta_conj`,
   `zeroMult_conj`, reality of the weighted zero sums) and Mellin–Perron make the
   imaginary part of the contour-shift defect tend to `0`; `ContourShiftReal ↔
   ContourShiftRealRe` and `ContourShiftMult ↔ ContourShiftMultRe` (purely real forms).
5. **Conditional multiplicity-corrected contour shift** (the strongest new result):
   `contourShiftMult_of_horizontalGrowthBoundStrip : HorizontalGrowthBoundStrip →
   ContourShiftMult`, where `HorizontalGrowthBoundStrip` is the single polynomial
   horizontal-strip growth bound on `ζ'/ζ` missing from Mathlib.  This is obtained by
   combining `contourShiftMult_of_horizontalGrowthBoundStrip_and_boundaryLimit`
   (`HorizontalGrowthBoundStrip → CriticalLineBoundaryLimit → ContourShiftMult`) with
   m8's fixed-height boundary-limit theorem `WeilCSM.tendsto_lineIntegralTrunc_half`
   (from their posted `BoundaryFinal.lean`, copied and recompiled here).
   Consequences: `HorizontalGrowthBoundStrip → ExplicitFormula31Mult`, and
   `HorizontalGrowthBoundStrip → SimpleNontrivialZeros → ContourShiftReal`.

All files compile with `lean File.lean` (exit 0), contain no `sorry`/`admit`/
`native_decide`/`axiom`, and every `#print axioms` line is contained in
`[propext, Classical.choice, Quot.sound]` (transcript in `Axioms.txt`).

## Files written by me

| file | contents |
|---|---|
| `PVBridge.lean` | pointwise `critLineRePartial = critLinePV`; equivalences `ContourShiftReal ↔ ContourShiftStripPV`, `ContourShiftMult ↔ ContourShiftMultPV`; converses from `ExplicitFormula31(Mult)`; equivalences with `ExplicitFormula(Mult)`; reductions from the PV forms |
| `LiteralBridge.lean` | `critLinePartial = critLineRePartial` under no critical-line zeros; `ContourShiftStrip ↔ ContourShiftReal` and `↔ ExplicitFormula31` under no critical-line zeros; `ContourShiftReal ↔ ContourShiftMult` under simplicity |
| `RealPartReduction.lean` | conjugation invariance of `stripSet`, `zeroWeight`, `analyticOrderNatAt riemannZeta`; reality of the weighted zero sums; `Im(lineIntegralTrunc) → 0`; `ContourShiftReal ↔ ContourShiftRealRe`, `ContourShiftMult ↔ ContourShiftMultRe` |
| `CondAux.lean` | `exists_Phi_decay_strip_half`, `tendsto_horizontal_correction_half`, `integral_conj_interval`, `lineIntegralTrunc_im_zero` |
| `CondBoundary.lean` | reflection sums `sum_strip_gt_eq_lt`, `sum_strip_weighted_eq_gt_add_half_crit`; rectangle zero bookkeeping `exists_gap_stripSet`, `zeta_ne_zero_closedRect_boundary`, `rectZeros_eq_gtZeros` |
| `CondAssembly.lean` | `HorizontalGrowthBoundStrip`, `CriticalLineBoundaryLimit`; parameter continuity `tendsto_intervalIntegral_left`, `tendsto_hcorrAt`; fixed-height identity `contourErrMult_re_eq_neg_hcorr`; `contourErrMult_im_zero`; `exists_hcorrHalf_bound_good`; **`contourShiftMult_of_horizontalGrowthBoundStrip_and_boundaryLimit`** |
| `BoundaryFromM8.lean` | proves `CriticalLineBoundaryLimit` from m8's `WeilCSM.tendsto_lineIntegralTrunc_half`, hence `contourShiftMult_of_horizontalGrowthBoundStrip : HorizontalGrowthBoundStrip → ContourShiftMult`, `explicitFormula31Mult_of_horizontalGrowthBoundStrip`, `contourShiftReal_of_horizontalGrowthBoundStrip_and_simple` |
| `Main.lean` | imports all the above |
| `Axioms.lean`, `Axioms.txt` | `#print axioms` transcript (all clean) |
| `build.sh` | full rebuild |

## Copied dependencies (verbatim, read-only sources)

From `results/lean/weil_positivity/contour/` (top level): `WeilEFBase.lean`,
`Contour.lean`, `GaussDigammaProof.lean`, `WeilZeroConv.lean`, `ZeroCounting.lean`,
`BallStripAgreement.lean`, `MellinPerron.lean`, `MultBasic.lean`, `BallStripMult.lean`,
`CritLineRe.lean`, `CorrectedReduction.lean`, `ZeroStructure.lean`, `XiBasic.lean`,
`GrowthTest.lean`, `TopInt.lean`, `LambdaBound.lean`, `XiGrowth.lean`, `TargetA.lean`,
`TargetAMultiplicity.lean`, `FinalAssembly.lean`.
From member copies: `m4/MultOneSub.lean`, `m4/CorrectedReductionMult.lean`,
`m8/CritLineAux.lean`, `m8/CritLineFix.lean`, `m2/RectResidue.lean`,
`m2/ZetaLocal.lean`.

Additionally copied and **repaired** (the only changes are the two syntax/rewrite errors
recorded in the fold note: the `...` placeholder in
`WeilContourShift.norm_horizontal_integral_le` and the `T^A/T^2 = T^(A-2)` rewrite in
`tendsto_horizontal_correction`):

* `ContourShiftRect.lean` — the previous-round m2 draft `ContourShift.lean`, now
  compiling (exit 0), containing `WeilContourShift.contour_identity_rect`,
  `HorizontalGrowthBound`, `norm_horizontal_integral_le`,
  `tendsto_horizontal_correction`.

Copied verbatim from member m6's directory (used for the exceptional-height gluing step):

* `HeightReduction.lean` — `WeilHeight.ExceptionalHeight`,
  `WeilHeight.tendsto_contourErrMult_of_generic`, etc. (compiles, axioms clean).

Copied from member m8's directory (their posted finding `f12`, d1), recompiled here:

* `AuxLemmas.lean` (only change: `import RectShift` → `import ContourShiftRect`, since
  `RectShift` is not otherwise referenced), `BoundarySetup.lean`, `BoundaryLimit.lean`,
  `BoundaryMain.lean`, `BoundaryFinal.lean` — namespace `WeilCSM`; main theorem
  `WeilCSM.tendsto_lineIntegralTrunc_half` (complex boundary limit at the critical line).
  All compile (exit 0), axioms clean.  `BoundaryFromM8.lean` derives
  `CriticalLineBoundaryLimit` from it.

## Main definitions (exact statements)

```lean
-- CondAssembly.lean, namespace WeilCritLineRe

def HorizontalGrowthBoundStrip : Prop :=
  ∀ c : ℝ, 1 < c → ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℝ, A < 1 ∧
    ∀ T : ℝ, 2 ≤ T → ¬ WeilHeight.ExceptionalHeight T → ∀ σ : ℝ,
      1 / 2 ≤ σ → σ ≤ c →
        ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖ ≤ C * T ^ A ∧
        ‖logDeriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ C * T ^ A

def CriticalLineBoundaryLimit : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g → ∀ T : ℝ, 0 < T → ¬ WeilHeight.ExceptionalHeight T →
    Tendsto (fun ε : ℝ => (lineIntegralTrunc g (1 / 2 + ε) T).re) (𝓝[>] (0 : ℝ))
      (𝓝 (critLineRePartial g T
        - (1 / 2) * (∑ ρ ∈ (stripSet T).filter (fun ρ => ρ.re = 1 / 2),
            zeroMult ρ * Phi g ρ).re))
```

## Main theorems

### Conditional multiplicity-corrected contour shift

```lean
-- CondAssembly.lean (two-hypothesis form)
theorem contourShiftMult_of_horizontalGrowthBoundStrip_and_boundaryLimit
    (hG : HorizontalGrowthBoundStrip) (hB : CriticalLineBoundaryLimit) :
    ContourShiftMult

-- BoundaryFromM8.lean (single hypothesis, using m8's boundary theorem)
theorem criticalLineBoundaryLimit_proved : CriticalLineBoundaryLimit
theorem contourShiftMult_of_horizontalGrowthBoundStrip
    (hG : HorizontalGrowthBoundStrip) : ContourShiftMult
theorem explicitFormula31Mult_of_horizontalGrowthBoundStrip
    (hG : HorizontalGrowthBoundStrip) : ExplicitFormula31Mult
theorem contourShiftReal_of_horizontalGrowthBoundStrip_and_simple
    (hG : HorizontalGrowthBoundStrip) (hS : SimpleNontrivialZeros) : ContourShiftReal
```

Proof outline (all formalised):
* repair the previous draft's rectangle identity `WeilContourShift.contour_identity_rect`
  and apply it on `[1/2+ε, c] × [-T, T]` for non-exceptional `T` and small `ε > 0`
  avoiding real parts of zeros (`exists_gap_stripSet`, `zeta_ne_zero_closedRect_boundary`,
  `rectZeros_eq_gtZeros`);
* take real parts and let `ε → 0+` using `CriticalLineBoundaryLimit` and continuity of
  the horizontal edge integrals (`tendsto_hcorrAt`), obtaining
  `contourErrMult_re_eq_neg_hcorr : (contourErrMult g c T).re = -(hcorrHalf g c T).re`;
* the error is real (`contourErrMult_im_zero`, using `lineIntegralTrunc_im_zero` and
  conjugation symmetry of the zero sum), so
  `‖contourErrMult g c T‖ ≤ ‖hcorrHalf g c T‖`;
* `exists_hcorrHalf_bound_good` gives `‖hcorrHalf g c T‖ ≤ M * T^(A-2)` with `A < 1` from
  `HorizontalGrowthBoundStrip`, and the bound tends to `0`;
* upgrade the bound from non-exceptional `T` to all large `T` with m6's gluing theorem
  `WeilHeight.tendsto_contourErrMult_of_generic`.

### PV / real-part / explicit-formula bridge

```lean
-- PVBridge.lean
lemma critLineRePartial_eq_integral_psiR {g} (hg : EvenRealTest g) (T) :
  critLineRePartial g T = (1/(2π)) * ∫ t in (-T)..T, WeilCritLine.psiR t * WeilCritLine.phi g t
lemma critLineRePartial_cast_eq_critLinePV {g} (hg : EvenRealTest g) (T) :
  (critLineRePartial g T : ℂ) = WeilCritLine.critLinePV g T
lemma critLineRePartial_eq_re_critLinePV {g} (hg : EvenRealTest g) (T) :
  critLineRePartial g T = (WeilCritLine.critLinePV g T).re
theorem contourShiftReal_iff_contourShiftStripPV :
  ContourShiftReal ↔ WeilCritLine.ContourShiftStripPV
def ContourShiftMultPV : Prop := ...
theorem contourShiftMult_iff_contourShiftMultPV : ContourShiftMult ↔ ContourShiftMultPV
theorem contourShiftReal_of_explicitFormula31 (hEF : ExplicitFormula31) : ContourShiftReal
theorem contourShiftReal_iff_explicitFormula31 : ContourShiftReal ↔ ExplicitFormula31
theorem contourShiftReal_iff_explicitFormula : ContourShiftReal ↔ ExplicitFormula
theorem contourShiftMult_of_explicitFormula31Mult (hEF : ExplicitFormula31Mult) : ContourShiftMult
theorem contourShiftMult_iff_explicitFormula31Mult : ContourShiftMult ↔ ExplicitFormula31Mult
theorem contourShiftMult_iff_explicitFormulaMult : ContourShiftMult ↔ ExplicitFormulaMult
theorem contourShiftMultPV_iff_explicitFormula31Mult : ContourShiftMultPV ↔ ExplicitFormula31Mult
theorem explicitFormula31_of_contourShiftStripPV (hPV : ContourShiftStripPV) : ExplicitFormula31
theorem explicitFormula31Mult_of_contourShiftMultPV (hPV : ContourShiftMultPV) : ExplicitFormula31Mult
```

```lean
-- LiteralBridge.lean
lemma critLinePartial_eq_critLineRePartial_cast_of_no_critical_zero
    {g} (hg : EvenRealTest g)
    (hno : ∀ t : ℝ, riemannZeta (1 / 2 + Complex.I * t) ≠ 0) {T : ℝ} (hT : 0 ≤ T) :
    critLinePartial g T = (critLineRePartial g T : ℂ)
theorem contourShiftStrip_iff_contourShiftReal_of_no_critical_zero
    (hno : ∀ t : ℝ, riemannZeta (1 / 2 + Complex.I * t) ≠ 0) :
    ContourShiftStrip ↔ ContourShiftReal
theorem contourShiftStrip_iff_explicitFormula31_of_no_critical_zero (hno) :
    ContourShiftStrip ↔ WeilEF.ExplicitFormula31
theorem contourShiftReal_iff_contourShiftMult_of_simple (hS : SimpleNontrivialZeros) :
    ContourShiftReal ↔ ContourShiftMult
```

```lean
-- RealPartReduction.lean
lemma stripSet_conj ... ; lemma zeroWeight_conj ... ; lemma zeroWeight_conj_self ...
lemma sum_strip_conj (g) (T) : conj (∑ ρ∈stripSet T, zeroWeight ρ * Phi g ρ) = ...
lemma analyticOrderNatAt_riemannZeta_conj {ρ} (hρ : NontrivialZero ρ) :
    analyticOrderNatAt riemannZeta (conj ρ) = analyticOrderNatAt riemannZeta ρ
lemma zeroMult_conj ... ; lemma zeroMult_conj_self ...
lemma sum_strip_mult_conj (g) (T) : conj (∑ ρ∈stripSet T, zeroMult ρ*zeroWeight ρ*Phi g ρ) = ...
lemma tendsto_zero_iff_re_of_im_tendsto_zero ...
lemma im_lineIntegralTrunc_tendsto_zero ... ; lemma im_contourShiftRealTerm_tendsto_zero ...
lemma im_contourShiftMultTerm_tendsto_zero ...
def ContourShiftRealRe : Prop := ... ; theorem contourShiftReal_iff_re : ContourShiftReal ↔ ContourShiftRealRe
def ContourShiftMultRe : Prop := ... ; theorem contourShiftMult_iff_re : ContourShiftMult ↔ ContourShiftMultRe
```

### Remaining hypotheses (exact, and what I did not prove)

`ContourShiftReal` and `ContourShiftMult` are **not** proved unconditionally here.  By the
equivalences above the multiplicity-corrected target is exactly `ExplicitFormula31Mult`
(equivalently `ContourShiftMultPV`, `ContourShiftMultRe`).  The single hypothesis left in
`contourShiftMult_of_horizontalGrowthBoundStrip` is

* `HorizontalGrowthBoundStrip`:
  `∀ c > 1, ∃ C ≥ 0, ∃ A < 1, ∀ T ≥ 2, ¬ ExceptionalHeight T → ∀ σ, 1/2 ≤ σ → σ ≤ c →
     ‖logDeriv riemannZeta (σ + T·I)‖ ≤ C·T^A ∧
     ‖logDeriv riemannZeta (σ + (-T)·I)‖ ≤ C·T^A`
  (the restriction to non-exceptional heights is necessary because at a zero ordinate
  `T = |Im ρ|` the function `ζ'/ζ` is unbounded near the zero; exceptional heights are
  handled by m6's gluing theorem)

  — the analytic-number-theory input absent from Mathlib (a grep of Mathlib finds no strip
  growth bound for `ζ'/ζ`; only `Re > 1` Dirichlet-series estimates and local near-`1`
  asymptotics).

The local boundary limit `CriticalLineBoundaryLimit` is no longer a hypothesis: it is
proved in `BoundaryFromM8.lean` from m8's `WeilCSM.tendsto_lineIntegralTrunc_half`.
(It is stated only for non-exceptional `T`; at a zero ordinate `T = |Im ρ|` the boundary
zero contributes only half of the half-residue, which is why the exceptional-height
gluing of m6 is used.)

For the literal distinct-zero target, `ContourShiftReal` is equivalent to
`ExplicitFormula31`, to `WeilCritLine.ContourShiftStripPV`, and to the purely real
`ContourShiftRealRe`; under `SimpleNontrivialZeros` it is equivalent to `ContourShiftMult`.
No unconditional proof of simplicity of zeros is claimed or proved.

## Axioms

`lean Axioms.lean` exits 0 and prints 61 `#print axioms` lines, each contained in
`[propext, Classical.choice, Quot.sound]`.  No `sorry`, `admit`, `native_decide` or
`axiom` occurs in `PVBridge.lean`, `LiteralBridge.lean`, `RealPartReduction.lean`,
`CondAux.lean`, `CondBoundary.lean`, `CondAssembly.lean`, `Main.lean`.

## Rebuild

```bash
./build.sh
```

or explicitly (dependency order, with `export LEAN_PATH="$PWD:$LEAN_PATH"`):

```
WeilEFBase Contour GaussDigammaProof WeilZeroConv ZeroCounting BallStripAgreement
MellinPerron MultBasic MultOneSub BallStripMult CritLineRe CorrectedReduction
CritLineAux CritLineFix CorrectedReductionMult ZeroStructure XiBasic GrowthTest TopInt
LambdaBound XiGrowth TargetA TargetAMultiplicity FinalAssembly PVBridge LiteralBridge
RealPartReduction RectResidue ZetaLocal ContourShiftRect HeightReduction CondAux
CondBoundary CondAssembly AuxLemmas BoundarySetup BoundaryLimit BoundaryMain
BoundaryFinal BoundaryFromM8 Main
```

(one `lean -o "$f.olean" "$f.lean"` per entry, then `lean Axioms.lean`).
