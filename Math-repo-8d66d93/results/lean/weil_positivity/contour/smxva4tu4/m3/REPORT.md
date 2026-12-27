# m3 (direction d2) — equivalence / obstruction report

Directory: `.ultramath/smxva4tu4/m3/`
Swarm: `smxva4tu4` (direction d2: equivalence/obstruction between `ContourShiftReal`,
`ContourShiftMult` and the explicit formulas).

## Outcome in one paragraph

I did **not** prove `WeilCritLineRe.ContourShiftReal` or
`WeilCritLineRe.ContourShiftMult` unconditionally (no analytic contour deformation was
formalized).  Instead I proved the exact structural relation between them and Weil's
explicit formulas, unconditionally and with no `sorry`:

* `ContourShiftReal ↔ WeilEF.ExplicitFormula31` (the contour shift is *equivalent* to
  the literal explicit formula, not just a sufficient condition);
* `ContourShiftMult ↔ ExplicitFormula31Mult` (multiplicity-corrected versions);
* the pointwise defect identity `contourDefectMult = contourDefectReal + stripMultDefect`
  with `stripMultDefect g T = ∑_{ρ ∈ stripSet T} (m_ρ − 1) w_ρ Φ_g(ρ)`;
* under `RiemannHypothesis`, `StripMultDefectVanishes ↔ SimpleNontrivialZeros`, and
  **under RH + `ContourShiftMult`, `ContourShiftReal ↔ SimpleNontrivialZeros`**; hence a
  hypothetical multiple zero of `ζ` refutes `ContourShiftReal` (given RH and the true
  multiplicity-corrected formula);
* only the single vertical line `Re s = 2` is needed: `ContourShiftReal` (resp.
  `ContourShiftMult`) is equivalent to its `c = 2` instance
  (`contourShiftReal_iff_at_two`, `contourShiftMult_iff_at_two`).

Consequently the single remaining analytic input is precisely
`WeilCritLineRe.ContourShiftMult` (equivalently `WeilCritLineRe.ExplicitFormula31Mult`,
equivalently `WeilCritLineRe.ExplicitFormulaMult`); and the literal target
`ContourShiftReal` additionally requires simplicity of all nontrivial zeros (open, even
under RH), because `ContourShiftReal ∧ ContourShiftMult ∧ RH ⇒ SimpleNontrivialZeros`.

## Files

| file | contents |
|---|---|
| `Equivalence.lean` | defects `contourDefectReal`, `contourDefectMult`, `stripMultDefect`, `ballMultDefect`; identities `zeroSide31_eq_of_contourDefectReal`, `zeroSide31Mult_eq_of_contourDefectMult`; limit lemmas; **`contourShiftReal_iff_explicitFormula31`**, **`contourShiftMult_iff_explicitFormula31Mult`** |
| `GeneralStripWeight.lean` | `sum_strip_weighted_of_one_sub_invariant`: for any weight `w` invariant under `ρ ↦ 1 − ρ` on `stripSet T`, `∑_{ρ∈stripSet T} w ρ * zeroWeight ρ * Phi g ρ = (1/2) ∑_{ρ∈stripSet T} w ρ * Phi g ρ` |
| `Obstruction.lean` | `StripMultDefectVanishes`; two-of-three implications; `stripMultDefect_eq_half`; `stripMultDefect_sub_half_ballMultDefect_tendsto_zero`; `stripMultDefectVanishes_iff_simple_of_RH`; `SimpleOnRight` vs `SimpleNontrivialZeros`; transported audit theorems; `master_equivalences` |
| `AxiomsEquiv.lean`, `AxiomsEquiv.out` | `#print axioms` transcript for every new theorem |

Unmodified copies from `results/lean/weil_positivity/contour/` (read-only source):
`WeilEFBase.lean`, `Contour.lean`, `WeilZeroConv.lean`, `ZeroCounting.lean`,
`MellinPerron.lean`, `BallStripAgreement.lean`, `GaussDigammaProof.lean`,
`CritLineRe.lean`, `MultBasic.lean`, `BallStripMult.lean`, `CorrectedReduction.lean`,
`ZeroStructure.lean`, `XiBasic.lean`, `XiGrowth.lean`, `LambdaBound.lean`,
`TopInt.lean`, `GrowthTest.lean`, `TargetA.lean`, `TargetAMultiplicity.lean`,
`FinalAssembly.lean`, `m1/MultOneSub.lean`, `m4/CorrectedReductionMult.lean`,
`m3/Audit2_CritLine.lean`, `m3/Audit3_Multiplicity.lean`, `m3/Audit4_Simplicity.lean`.
`Audit1_TestFunction.lean` is verbatim except `import weil_explicit_formula` →
`import WeilEFBase` (the two source files are byte-identical).

## Main definitions (namespace `WeilCritLineRe`)

```lean
noncomputable def contourDefectReal (g : ℝ → ℝ) (c T : ℝ) : ℂ :=
  lineIntegralTrunc g c T
    - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
    - (critLineRePartial g T : ℂ)

noncomputable def contourDefectMult (g : ℝ → ℝ) (c T : ℝ) : ℂ :=
  lineIntegralTrunc g c T
    - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
    - (critLineRePartial g T : ℂ)

noncomputable def stripMultDefect (g : ℝ → ℝ) (T : ℝ) : ℂ :=
  ∑ ρ ∈ stripSet T, (zeroMult ρ - 1) * zeroWeight ρ * Phi g ρ

noncomputable def ballMultDefect (g : ℝ → ℝ) (T : ℝ) : ℂ :=
  ∑ ρ ∈ zeroSet T, (zeroMult ρ - 1) * Phi g ρ

def StripMultDefectVanishes : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g →
    Tendsto (fun T : ℝ => stripMultDefect g T) atTop (𝓝 0)

def SimpleOnRight : Prop :=
  ∀ ρ : ℂ, WeilEF.NontrivialZero ρ → 1 / 2 ≤ ρ.re →
    analyticOrderNatAt riemannZeta ρ = 1
```

## Theorems proved (all compiled, namespace `WeilCritLineRe`)

### Equivalence with the explicit formula (unconditional)

```lean
lemma contourDefectMult_eq_contourDefectReal_add_defect (g : ℝ → ℝ) (c T : ℝ) :
    contourDefectMult g c T = contourDefectReal g c T + stripMultDefect g T

lemma zeroSide31_eq_of_contourDefectReal (g : ℝ → ℝ) (hg : EvenRealTest g) (T : ℝ) :
    zeroSide31 g T =
      2 * lineIntegralTrunc g 2 T - 2 * (critLineRePartial g T : ℂ)
        - 2 * contourDefectReal g 2 T
        + ((∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ))

lemma zeroSide31Mult_eq_of_contourDefectMult (g : ℝ → ℝ) (hg : EvenRealTest g) (T : ℝ) :
    zeroSide31Mult g T =
      2 * lineIntegralTrunc g 2 T - 2 * (critLineRePartial g T : ℂ)
        - 2 * contourDefectMult g 2 T
        + ((∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) -
           (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ))

theorem contourDefectReal_tendsto_of_explicitFormula31
    (hEF : ExplicitFormula31) {g : ℝ → ℝ} (hg : EvenRealTest g)
    {c : ℝ} (hc : 1 < c) :
    Tendsto (fun T : ℝ => contourDefectReal g c T) atTop (𝓝 0)

theorem contourDefectMult_tendsto_of_explicitFormula31Mult
    (hEF : ExplicitFormula31Mult) {g : ℝ → ℝ} (hg : EvenRealTest g)
    {c : ℝ} (hc : 1 < c) :
    Tendsto (fun T : ℝ => contourDefectMult g c T) atTop (𝓝 0)

theorem contourShiftReal_iff_explicitFormula31 :
    ContourShiftReal ↔ WeilEF.ExplicitFormula31

theorem contourShiftMult_iff_explicitFormula31Mult :
    ContourShiftMult ↔ ExplicitFormula31Mult

theorem contourShiftReal_iff_explicitFormula :
    ContourShiftReal ↔ WeilEF.ExplicitFormula

theorem contourShiftMult_iff_explicitFormulaMult :
    ContourShiftMult ↔ ExplicitFormulaMult
```

The forward implication `ContourShiftReal → ExplicitFormula31` is the existing
`explicitFormula31_of_zeroCounting_contourReal`; the converse is new and uses
`zeroSide31_eq_of_contourDefectReal` together with unconditional `MellinPerron`
(`WeilMP.mellinPerron`), `WeilBallStrip.ballStripAgreement_of_zeroCounting` and
`tendsto_two_mul_critLineRePartial`.  The same argument for the multiplicity version
uses `sum_strip_weighted_mult` and the unconditional
`ballStripAgreementMult_of_multZeroCounting` (`multZeroCountingBound_unconditional`).

### Defect characterisation

```lean
lemma stripMultDefect_eq_half (g : ℝ → ℝ) (hg : EvenRealTest g) (T : ℝ) :
    stripMultDefect g T =
      (1 / 2) * ((∑ ρ ∈ stripSet T, zeroMult ρ * Phi g ρ) -
                 (∑ ρ ∈ stripSet T, Phi g ρ))

lemma stripMultDefect_sub_half_ballMultDefect_tendsto_zero
    {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Tendsto (fun T : ℝ => stripMultDefect g T - (1 / 2) * ballMultDefect g T)
      atTop (𝓝 0)

theorem contourShiftMult_of_contourReal_of_defect
    (hCS : ContourShiftReal) (hD : StripMultDefectVanishes) : ContourShiftMult

theorem contourShiftReal_of_contourMult_of_defect
    (hCM : ContourShiftMult) (hD : StripMultDefectVanishes) : ContourShiftReal

theorem stripMultDefectVanishes_of_contourReal_of_contourMult
    (hCS : ContourShiftReal) (hCM : ContourShiftMult) : StripMultDefectVanishes

theorem contourShiftReal_iff_contourMult_of_defect (hD : StripMultDefectVanishes) :
    ContourShiftReal ↔ ContourShiftMult

theorem stripMultDefectVanishes_iff_of_explicitFormula31
    (hEF : WeilEF.ExplicitFormula31) :
    StripMultDefectVanishes ↔ ExplicitFormula31Mult
```

So any two of `ContourShiftReal`, `ContourShiftMult`, `StripMultDefectVanishes` imply
the third, and `stripMultDefect` is exactly half the ball multiplicity defect up to
`o(1)`.

### Simplicity

```lean
theorem contourShiftReal_iff_contourMult_of_simple (hS : SimpleNontrivialZeros) :
    ContourShiftReal ↔ ContourShiftMult

lemma sum_strip_eq_of_simpleOnRight {g : ℝ → ℝ} (hS : SimpleOnRight) (T : ℝ) :
    ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ =
      ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ

theorem contourShiftReal_iff_contourMult_of_simpleOnRight (hS : SimpleOnRight) :
    ContourShiftReal ↔ ContourShiftMult

theorem simpleOnRight_iff_simpleNontrivialZeros :
    SimpleOnRight ↔ SimpleNontrivialZeros

theorem contourShiftReal_of_mult_of_simpleOnRight (hS : SimpleOnRight)
    (h : ContourShiftMult) : ContourShiftReal
```

(`SimpleOnRight` is the honest minimal simplicity hypothesis: zeros with `Re ρ < 1/2`
have `zeroWeight ρ = 0`; by the functional equation `ρ ↦ 1 − ρ` preserving multiplicity,
`SimpleOnRight ↔ SimpleNontrivialZeros`.)

### Obstruction / multiplicity audit (under RH)

```lean
theorem stripMultDefectVanishes_iff_simple_of_RH (hRH : RiemannHypothesis) :
    StripMultDefectVanishes ↔ SimpleNontrivialZeros

theorem simpleNontrivialZeros_of_contourReal_of_contourMult_of_RH
    (hCS : ContourShiftReal) (hCM : ContourShiftMult) (hRH : RiemannHypothesis) :
    SimpleNontrivialZeros

theorem contourShiftReal_iff_simpleNontrivialZeros_of_contourMult_of_RH
    (hCM : ContourShiftMult) (hRH : RiemannHypothesis) :
    ContourShiftReal ↔ SimpleNontrivialZeros

theorem not_contourShiftReal_of_multipleZero_of_RH
    (hCM : ContourShiftMult) (hRH : RiemannHypothesis) {ρ0 : ℂ}
    (hρ0 : WeilEF.NontrivialZero ρ0)
    (hmul : 2 ≤ analyticOrderNatAt riemannZeta ρ0) :
    ¬ ContourShiftReal

theorem master_equivalences :
    (ContourShiftReal ↔ WeilEF.ExplicitFormula31) ∧
    (ContourShiftMult ↔ ExplicitFormula31Mult) ∧
    (SimpleNontrivialZeros → (ContourShiftReal ↔ ContourShiftMult)) ∧
    (RiemannHypothesis → ContourShiftMult →
      (ContourShiftReal ↔ SimpleNontrivialZeros))

theorem contourShiftReal_iff_at_two :
    ContourShiftReal ↔ ∀ g : ℝ → ℝ, EvenRealTest g →
      Tendsto (fun T : ℝ => contourDefectReal g 2 T) atTop (𝓝 0)

theorem contourShiftMult_iff_at_two :
    ContourShiftMult ↔ ∀ g : ℝ → ℝ, EvenRealTest g →
      Tendsto (fun T : ℝ => contourDefectMult g 2 T) atTop (𝓝 0)
```

The RH results are transported from the previous round's audit
(`Audit4_Simplicity.lean`): `WeilAudit.simple_zeros_of_explicitFormula31_of_mult_of_RH`
and `WeilAudit.not_tendsto_multiplicityDefect_convSelf_of_RH`.  The bridge from
`StripMultDefectVanishes` to the ball defect is
`stripMultDefect_sub_half_ballMultDefect_tendsto_zero`.

## Remaining hypotheses (exact statements)

Nothing in my files is assumed; the only remaining inputs for closing Weil's explicit
formula are the *unproved* global Propositions already named in the project.  Precisely,
the equivalence theorems say that the following are all equivalent and remain open:

```lean
-- the multiplicity-corrected contour shift (the true residue-theorem statement)
def ContourShiftMult : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
    Tendsto (fun T : ℝ =>
      lineIntegralTrunc g c T
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
        - (critLineRePartial g T : ℂ)) atTop (𝓝 0)

-- equivalently: the multiplicity-corrected explicit formula (3.1)
def ExplicitFormula31Mult : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g →
    Tendsto (fun T : ℝ => zeroSide31Mult g T) atTop
      (𝓝 ((primeSumGen g - archIntegral g : ℝ) : ℂ))

-- equivalently: the symmetrised multiplicity-corrected explicit formula (3.2)
def ExplicitFormulaMult : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g →
    Tendsto (fun T : ℝ => zeroSideMult g T) atTop
      (𝓝 ((primeSum g - archIntegral g : ℝ) : ℂ))
```

Two further named conditional statements hold for the literal (distinct-zero) target:

* `SimpleNontrivialZeros → ContourShiftMult → ContourShiftReal`
  (`contourShiftReal_of_mult`, existing; also `contourShiftReal_of_mult_of_simpleOnRight`);
* `SimpleNontrivialZeros → ContourShiftMult → ExplicitFormula31`
  (`explicitFormula31_of_zeroCounting_contourMult_simple`, existing in
  `CorrectedReduction.lean`); and `ContourShiftReal → ExplicitFormula31`
  (`explicitFormula31_of_zeroCounting_contourReal`, existing) with the new converse.

**The obstruction, stated precisely.**  Under RH and the multiplicity-corrected contour
shift, the literal contour shift `ContourShiftReal` is *equivalent* to simplicity of
all nontrivial zeros of `ζ`:
`RiemannHypothesis → ContourShiftMult → (ContourShiftReal ↔ SimpleNontrivialZeros)`.
Consequently, a zero of multiplicity `≥ 2` would refute `ContourShiftReal` given RH and
`ContourShiftMult` (`not_contourShiftReal_of_multipleZero_of_RH`).  Since
`ContourShiftMult ↔ ExplicitFormula31Mult` is proved unconditionally, proving
`ContourShiftReal` unconditionally would prove "RH ⇒ all nontrivial zeros of ζ are
simple" — an open problem — so `ContourShiftReal` is not an unconditionally attainable
formalization target unless simplicity is also proved.  The multiplicity-corrected
`ContourShiftMult` is the honest target and is equivalent to the explicit formula.

## Axioms

`AxiomsEquiv.lean` (run with `LEAN_PATH="$PWD:$LEAN_PATH" lean AxiomsEquiv.lean`) prints
for every theorem listed above:

```
depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry`, `admit`, `native_decide` or new `axiom` occurs in
`Equivalence.lean`, `GeneralStripWeight.lean`, `Obstruction.lean`
(`grep -n "sorry\|admit\|native_decide\|^axiom"` returns nothing).

## Rebuild

From `.ultramath/smxva4tu4/m3/`:

```bash
export LEAN_PATH="$PWD:$LEAN_PATH"
for f in WeilEFBase GaussDigammaProof GrowthTest TopInt ZeroStructure \
         WeilZeroConv XiBasic LambdaBound Contour ZeroCounting XiGrowth \
         CritLineRe MellinPerron MultBasic BallStripAgreement TargetA \
         BallStripMult CorrectedReduction MultOneSub TargetAMultiplicity \
         Audit1_TestFunction CorrectedReductionMult FinalAssembly \
         Audit2_CritLine Audit3_Multiplicity Audit4_Simplicity \
         GeneralStripWeight Equivalence Obstruction; do
  lean -o $f.olean $f.lean
done
lean AxiomsEquiv.lean
```

Verified from a clean copy in `.scratch/clean/` (29 `lean -o` invocations, exit 0,
≈2m45s), and additionally `LEAN_PATH="$PWD:$LEAN_PATH" lean Equivalence.lean`
(and `GeneralStripWeight.lean`, `Obstruction.lean`, `AxiomsEquiv.lean`) each exit 0
against the base `.olean`s.  The three new modules are `GeneralStripWeight.lean`,
`Equivalence.lean`, `Obstruction.lean`.
