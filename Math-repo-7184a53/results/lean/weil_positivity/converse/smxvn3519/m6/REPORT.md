# REPORT — d5: Sharpness and models for `WeilEF.WeilConverse`

**Member m6, swarm smxvn3519, direction d5.**
**Outcome: reduction (B)** — no unconditional proof of `WeilEF.WeilConverse` is claimed.
We give an exact, machine-checked reduction of `WeilConverse` to a clean detection
hypothesis (in three equivalent forms plus a tail-domination form), several fully proved
test-function/one-zero lemmas, and a sharpness model showing that positivity of the zero
quadratic form on a continuous off-line vertical line still holds.  All Lean files compile
(exit 0), contain no `sorry`/`admit`/`native_decide`/new `axiom`, and every `#print axioms`
line is `[propext, Classical.choice, Quot.sound]`.

## Files

| file | contents |
|---|---|
| `WeilEFBase.lean` | verbatim copy of `results/lean/weil_positivity/weil_explicit_formula.lean` (namespace `WeilEF`; definitions `EvenRealTest`, `Phi`, `Qtrunc`, `zeroSet`, `IsWeilLimit`, `WeilPositivity`, `WeilConverse`, `geometricSide`, `ExplicitFormula`, `ArchimedeanIdentity`, …) |
| `Detection.lean` | smooth bump `bump ε` from `ContDiffBump`; `re_Phi_bump_pos`; `exists_test_Phi_eq_I`; `sum_four_Phi_sq`; `Phi_linear_combination_bump`; shift identities |
| `Reduction.lean` | `not_riemannHypothesis_iff`; `NoRealNontrivialZero`; `DetectionHypothesis`; `GeometricDetection`; `isWeilLimit_geometricSide`; equivalence theorems; `exists_orbit_sum_neg` |
| `Homogeneity.lean` | `geometricSide_const_mul`; `NormalizedGeometricDetection`; equivalence with `GeometricDetection` |
| `Tail.lean` | `TailDomination`; `detection_of_tailDomination`; `weilConverse_of_tailDomination` |
| `Model.lean` | continuous vertical-line model: `lineKernel`, `Phi_eq_fourier_lineKernel`, `integral_lineKernel_fourier_sq`, `lineKernel_mul_neg`, `continuousLine_model`, `continuousLine_model_nonneg`, `ContinuousLineModelPositivity`, `continuousLineModel_positivity` |
| `Axioms.lean` | `#print axioms` transcript for all main results |

## 1. Exact statements proved

All in namespace `WeilEF`.  `starRingEnd ℂ` is conjugation; `1 - ρ` is the functional
equation symmetry.

### 1.1 Explicit single-zero detector

```lean
theorem exists_test_Phi_eq_I {z : ℂ} (hre : z.re ≠ 0) (him : z.im ≠ 0) :
    ∃ f : ℝ → ℝ, EvenRealTest f ∧ Phi f (1 / 2 + z) = Complex.I
```

The proof is explicit: take `ε = 1/(8(‖z‖+1))` and `β = bump ε` (a `ContDiffBump`-type
smooth bump, equal to `1` on `[-ε,ε]`, supported in `(-2ε,2ε)`, even).  Prove
`0 < (Phi β (1/2+z)).re` (`re_Phi_bump_pos`) by comparing `Phi β` with `∫β`.  Choose
`τ > 0` with `Im cosh(z τ) ≠ 0` (e.g. `τ = π/(2|Im z|)`).  Then
`f(u) = a₀ β(u) + a₁(β(u-τ)+β(u+τ))` with explicit real `a₀,a₁` solves
`Phi f (1/2+z) = i`.  In particular `(Phi f (1/2+z))^2 = -1` (real part `-1`).

### 1.2 Symmetric four-point orbit algebra

```lean
lemma sum_four_Phi_sq {f : ℝ → ℝ} (hf : EvenRealTest f) (ρ : ℂ) :
    (Phi f ρ)^2 + (Phi f (1 - ρ))^2 + (Phi f (starRingEnd ℂ ρ))^2
      + (Phi f (1 - starRingEnd ℂ ρ))^2
      = 4 * (((Phi f ρ)^2).re : ℂ)

theorem exists_orbit_sum_neg {ρ : ℂ} (hre : ρ.re ≠ 1 / 2) (him : ρ.im ≠ 0) :
    ∃ f : ℝ → ℝ, EvenRealTest f ∧
      (Phi f ρ)^2 + (Phi f (1 - ρ))^2 + (Phi f (starRingEnd ℂ ρ))^2
        + (Phi f (1 - starRingEnd ℂ ρ))^2 = -4
```

Uses `Phi_one_sub` and `Phi_conj` from the base file.  (A finite off-line orbit alone can
already be made strictly negative.)

### 1.3 Reduction hypotheses

```lean
def NoRealNontrivialZero : Prop :=
  ∀ ρ : ℂ, NontrivialZero ρ → ρ.im ≠ 0

def DetectionHypothesis : Prop :=
  ∀ ρ : ℂ, NontrivialZero ρ → ρ.re ≠ 1 / 2 → ρ.im ≠ 0 →
    ∃ (f : ℝ → ℝ) (L : ℝ), EvenRealTest f ∧ IsWeilLimit f L ∧ L < 0

def GeometricDetection : Prop :=
  ∀ ρ : ℂ, NontrivialZero ρ → ρ.re ≠ 1 / 2 → ρ.im ≠ 0 →
    ∃ (f : ℝ → ℝ) (L : ℝ), EvenRealTest f ∧ 0 < L ∧
      (∀ u : ℝ, L < |u| → f u = 0) ∧ geometricSide f L < 0

def NormalizedGeometricDetection : Prop :=
  ∀ ρ : ℂ, NontrivialZero ρ → ρ.re ≠ 1 / 2 → ρ.im ≠ 0 →
    ∃ (f : ℝ → ℝ) (L : ℝ), EvenRealTest f ∧ 0 < L ∧
      (∀ u : ℝ, L < |u| → f u = 0) ∧ geometricSide f L = -1

def TailDomination : Prop :=
  ∀ ρ₀ : ℂ, NontrivialZero ρ₀ → ρ₀.re ≠ 1 / 2 → ρ₀.im ≠ 0 →
    ∃ (f : ℝ → ℝ) (S : ℝ), EvenRealTest f ∧
      ((Phi f ρ₀) ^ 2).re < 0 ∧
      Tendsto (fun T : ℝ => ∑ ρ ∈ (zeroSet T).erase ρ₀, ((Phi f ρ) ^ 2).re)
        atTop (𝓝 S) ∧
      S < -(((Phi f ρ₀) ^ 2).re)
```

### 1.4 The reduction theorems

```lean
lemma not_riemannHypothesis_iff :
    ¬ RiemannHypothesis ↔ ∃ ρ : ℂ, NontrivialZero ρ ∧ ρ.re ≠ 1 / 2

theorem isWeilLimit_geometricSide (hEF : ExplicitFormula) (hArch : ArchimedeanIdentity)
    {f : ℝ → ℝ} (hf : EvenRealTest f) {L : ℝ} (hL : 0 < L)
    (hsupp : ∀ u : ℝ, L < |u| → f u = 0) :
    IsWeilLimit f (geometricSide f L)

theorem detection_of_geometricDetection (hEF : ExplicitFormula) (hArch : ArchimedeanIdentity)
    (hgeo : GeometricDetection) : DetectionHypothesis

theorem geometricDetection_of_detection (hEF : ExplicitFormula) (hArch : ArchimedeanIdentity)
    (hdet : DetectionHypothesis) : GeometricDetection

theorem detection_of_weilConverse (hconv : WeilConverse) : DetectionHypothesis

theorem weilConverse_of_detection (hdet : DetectionHypothesis)
    (hreal : NoRealNontrivialZero) : WeilConverse

theorem weilConverse_iff_detection (hreal : NoRealNontrivialZero) :
    WeilConverse ↔ DetectionHypothesis

theorem weilConverse_iff_geometricDetection (hEF : ExplicitFormula) (hArch : ArchimedeanIdentity)
    (hreal : NoRealNontrivialZero) :
    WeilConverse ↔ GeometricDetection

theorem weilConverse_of_geometricDetection (hEF : ExplicitFormula) (hArch : ArchimedeanIdentity)
    (hreal : NoRealNontrivialZero) (hgeo : GeometricDetection) : WeilConverse

theorem geometricSide_const_mul {f : ℝ → ℝ} (hf : EvenRealTest f) (c : ℝ) (L : ℝ) :
    geometricSide (fun u : ℝ => c * f u) L = c ^ 2 * geometricSide f L

theorem normalizedGeometricDetection_iff :
    NormalizedGeometricDetection ↔ GeometricDetection

theorem weilConverse_of_normalizedGeometricDetection
    (hEF : ExplicitFormula) (hArch : ArchimedeanIdentity)
    (hreal : NoRealNontrivialZero) (h : NormalizedGeometricDetection) : WeilConverse

theorem detection_of_tailDomination (h : TailDomination) : DetectionHypothesis

theorem weilConverse_of_tailDomination (hreal : NoRealNontrivialZero)
    (h : TailDomination) : WeilConverse
```

Notes on what is used:
* `weilConverse_iff_detection` uses only the definitions in `WeilEFBase.lean` plus
  classical logic (no explicit formula, no convergence hypothesis).
* `isWeilLimit_geometricSide` and `weilConverse_iff_geometricDetection` use
  `WeilEF.ExplicitFormula` (the distinct-zero even form (3.2)) and
  `WeilEF.ArchimedeanIdentity` (4.3).  In the repository `ArchimedeanIdentity` is proved
  unconditionally (`WeilArch.archimedeanIdentity`); the literal distinct-zero
  `ExplicitFormula` is proved from `WeilCritLineRe.ContourShiftReal` or from
  `SimpleNontrivialZeros` + `ContourShiftMult` (`contour/FinalAssembly.lean`,
  `contour/smxvckdmw/m5/Reduction.lean`).  The multiplicity form `ExplicitFormula31Mult`
  is unconditional but applies to `QmultTrunc`, not to the distinct-zero `Qtrunc` of
  `WeilEF`; bridging that is a separate task.
* `NoRealNontrivialZero` is needed only to know that an off-line zero has `ρ.im ≠ 0`
  (so the four-point orbit has four distinct points and the detector applies).

## 2. Chain of the reduction

1. `¬ RiemannHypothesis` gives a nontrivial zero `ρ` with `ρ.re ≠ 1/2`
   (`not_riemannHypothesis_iff`); under `NoRealNontrivialZero`, `ρ.im ≠ 0` as well.
2. `DetectionHypothesis` says every such zero has an even real test function `f` with
   `IsWeilLimit f L` and `L < 0`; this contradicts `WeilPositivity` immediately, giving
   `weilConverse_of_detection`.
3. Conversely, `WeilConverse` implies `DetectionHypothesis` by negating
   `WeilPositivity` at an existing off-line zero (`detection_of_weilConverse`).  Hence
   `weilConverse_iff_detection` is an exact equivalence (assuming only
   `NoRealNontrivialZero`).
4. On the geometric side, `isWeilLimit_geometricSide` derives the limiting real part of
   `Qtrunc f T` from the explicit formula applied to `convSelf f` (with
   `zeroSide_convSelf` and the archimedean identity), so a negative geometric side
   supplies the negative limit.  Taking a support radius `L = max R 1` gives the converse
   direction.  Hence `WeilConverse ↔ GeometricDetection`.
5. `geometricSide_const_mul` (degree-two homogeneity) normalizes any `G < 0` to
   `geometricSide (c•f) L = -1` by `c = √((-G)⁻¹)`; hence
   `NormalizedGeometricDetection ↔ GeometricDetection`.
6. `TailDomination` splits `Qtrunc f T` at `ρ₀` for large `T` using
   `Finset.add_sum_erase`; a negative own contribution dominating the summed tail gives
   a negative limit, so `TailDomination → DetectionHypothesis → WeilConverse`.

## 3. Why the hypotheses are true classically (mathematical argument)

### 3.1 `NoRealNontrivialZero`

For real `x ∈ (0,1)`, `ζ(x) < 0`.  Indeed the Dirichlet eta series converges for `x > 0`
and
```
η(x) = Σ_{n≥1} (-1)^{n-1} n^{-x} = Σ_{k≥0} ((2k+1)^{-x} - (2k+2)^{-x}) > 0,
```
while `η(x) = (1 - 2^{1-x}) ζ(x)` and `1 - 2^{1-x} < 0` for `x ∈ (0,1)`.  (This
classical identity is not formalized in Lean here; `NoRealNontrivialZero` is kept as an
explicit named hypothesis.)  A nontrivial zero with `ρ.im = 0` lies in the critical strip
`0 < ρ < 1` and would be a real zero of `ζ`, impossible.

### 3.2 `GeometricDetection` (Weil 1952)

This is Weil's converse theorem, in the geometric-side (prime/archimedean) form.  The
standard proof (Weil 1952; sketched in `results/kk-weil-explicit-formula.md` R7 and
`results/tex/kk-deep-dive-paper.tex` Theorem 7.5) goes as follows.  Let
`ρ₀ = 1/2 + σ + iγ` with `σ ≠ 0`, `γ ≠ 0`; replacing `ρ₀` by `1 - ρ₀` and conjugating
we may suppose `σ > 0`.  Put `z₀ = ρ₀ - 1/2 = σ + iγ`.  Let `f ∈ C_c^∞([-L,L])` be even
and real, and put `F(z) = Φ_f(1/2 + z) = ∫_{-L}^L f(u) e^{zu} du`, an even entire function
of exponential type `≤ L`, real on `ℝ`.  The four zeros
`{ρ₀, 1-ρ₀, \bar ρ₀, 1-\bar ρ₀}` contribute
`4 Re(F(z₀)^2)`.  Choose `F = F_L` in the Paley–Wiener space `PW_L` to be sharply peaked
at `z₀` with phase `i`: the reproducing kernel of `PW_L` at `z₀` (or a smooth
Paley–Wiener bump of type `L`, width `O(1/L)`) has `F_L(z₀) = i A` with `A ≍ e^{|σ| L} L^{1/2}`
(after the `e^{σ u}` weight is absorbed into `f`), and its values at the other zeros
decay away from `z₀`.  The nontrivial zeros have counting function
`N(T) = O(T log T)` (Riemann–von Mangoldt; proved unconditionally in
`contour/TargetA.lean`), so the number of zeros in a unit interval of ordinates near `γ`
is `O(log(|γ|+2))`.  Taking `L` large makes the peak width `1/L` much smaller than the
mean zero spacing `1/log(|γ|+2)`: the contribution of the four zeros at `z₀` is
`-4 A^2`, while the sum of `Re(Φ_{f_L}(ρ)^2)` over all remaining zeros, and the pole and
archimedean terms, is `o(A^2)` as `L → ∞` (the tail is estimated by the zero-counting
bound plus the rapid decay of `F_L` off the peak; finitely many competing zeros can also
be killed by taking a finite linear combination of reproducing kernels).  Hence for large
`L`,
```
Re Q(f_L) = geometricSide f_L L < 0,
```
which is `GeometricDetection`.  Equivalently, in distribution language, positivity of
`Q` makes the Weil distribution positive definite, and the Bochner–Schwartz theorem
forces its Fourier transform (whose singular part is `Σ_ρ δ_{(ρ-1/2)/i}`) to be
supported on the real line, ruling out an off-line zero.  Formalizing the Paley–Wiener
peak construction, the zero-counting tail estimate and the resulting sign is precisely
the remaining non-formalized step; our Lean files isolate it as `GeometricDetection`
(equivalently `DetectionHypothesis` / `NormalizedGeometricDetection` /
`TailDomination`).

### 3.3 `TailDomination`

The same Paley–Wiener peak construction gives `Phi f ρ₀ = i` (so
`Re((Phi f ρ₀)^2) = -1`) and small tail sum over the other zeros; scaling `f` does not
change the sign.  Thus `TailDomination` is a zero-side reformulation of Weil's
construction and is classically true by the same argument.

## 4. Sharpness: the continuous vertical-line model

```lean
theorem continuousLine_model (σ : ℝ) {f : ℝ → ℝ} (hf : EvenRealTest f) :
    (∫ t : ℝ, (Phi f ((σ : ℂ) + Complex.I * t)) ^ 2)
      = ((2 * Real.pi * ∫ u : ℝ, (f u) ^ 2 : ℝ) : ℂ)

theorem continuousLine_model_nonneg (σ : ℝ) {f : ℝ → ℝ} (hf : EvenRealTest f) :
    0 ≤ (∫ t : ℝ, (Phi f ((σ : ℂ) + Complex.I * t)) ^ 2).re

def ContinuousLineModelPositivity (σ : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, EvenRealTest f →
    0 ≤ (∫ t : ℝ, (Phi f ((σ : ℂ) + Complex.I * t)) ^ 2).re

theorem continuousLineModel_positivity (σ : ℝ) : ContinuousLineModelPositivity σ
```

Proof: write `Φ_f(σ+it) = 𝓕(lineKernel σ f)(-t/(2π))`, use Schwartz-space Fourier
self-adjointness and Fourier inversion (`integral_fourier_mul_eq`,
`fourierInv_fourier_eq`) to get `∫ (𝓕 h)^2 = ∫ h(u)h(-u)`, then change variables
`t = -2πξ` and evaluate `h(u)h(-u) = f(u)^2` for even `f`.

Consequences (sharpness):
* If the zero multiset in Weil's criterion is replaced by the full vertical line
  `Re s = σ` with Lebesgue measure (i.e. a continuous off-line family of "zeros"),
  the quadratic form is still `2π∫_u f(u)^2 du ≥ 0` for every even real `f`, even when
  `σ ≠ 1/2`.  So positivity of the quadratic form plus the symmetry `ρ ↔ 1-ρ`,
  conjugation symmetry, does **not** by itself force the "zeros" onto the critical line.
* The continuous model has constant zero density, unlike the Riemann–von Mangoldt
  density `N(T) ~ (T/2π) log T`, and is not discrete.  Hence any proof of
  `WeilConverse` must use discreteness/density/arithmetic of the actual zeta zeros
  (e.g. the explicit formula, zero counting, or a Paley–Wiener localization argument);
  purely formal symmetry/positivity considerations cannot suffice.
* By contrast, on a single finite symmetric orbit of an off-line point positivity
  already fails (`exists_orbit_sum_neg` gives sum `-4`): the obstruction is genuinely the
  infinite tail/global zero configuration.

## 5. Axiom transcript and rebuild

Rebuild from `.ultramath/smxvn3519/m6/` (Lean 4.33.1, prebuilt Mathlib on `LEAN_PATH`):

```bash
LEAN_PATH="$PWD:$LEAN_PATH" lean -o WeilEFBase.olean WeilEFBase.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o Detection.olean Detection.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o Reduction.olean Reduction.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o Homogeneity.olean Homogeneity.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o Tail.olean Tail.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o Model.olean Model.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean Axioms.lean
```

Each source file also compiles directly with
`LEAN_PATH="$PWD:$LEAN_PATH" lean File.lean` once the preceding `.olean` files exist.
`WeilEFBase.lean` is a verbatim copy of the accepted
`results/lean/weil_positivity/weil_explicit_formula.lean`; its own `#print axioms`
lines are all `[propext, choice, Quot.sound]` (as in the repository README).

Output of `LEAN_PATH="$PWD:$LEAN_PATH" lean Axioms.lean`:

```
'WeilEF.not_riemannHypothesis_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilEF.re_Phi_bump_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilEF.exists_test_Phi_eq_I' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilEF.sum_four_Phi_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilEF.exists_orbit_sum_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilEF.isWeilLimit_geometricSide' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilEF.detection_of_geometricDetection' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilEF.geometricDetection_of_detection' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilEF.detection_of_weilConverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilEF.weilConverse_of_detection' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilEF.weilConverse_iff_detection' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilEF.weilConverse_iff_geometricDetection' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilEF.weilConverse_of_geometricDetection' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilEF.continuousLine_model' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilEF.continuousLine_model_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilEF.continuousLineModel_positivity' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilEF.geometricSide_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilEF.normalizedGeometricDetection_of_geometricDetection' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilEF.geometricDetection_of_normalizedGeometricDetection' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilEF.normalizedGeometricDetection_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilEF.weilConverse_of_normalizedGeometricDetection' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilEF.detection_of_tailDomination' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilEF.weilConverse_of_tailDomination' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 6. Limitations (what is not claimed)

* We do **not** prove `WeilEF.WeilConverse` unconditionally; `GeometricDetection` /
  `DetectionHypothesis` / `TailDomination` encode the remaining analytic input (Weil's
  Paley–Wiener peak argument).  The classical proof of that input is sketched in §3.
* `NoRealNontrivialZero` is assumed as a named hypothesis rather than proved in Lean
  (classical proof in §3.1).
* The geometric-side reduction uses `WeilEF.ExplicitFormula` (distinct zeros) and
  `WeilEF.ArchimedeanIdentity`.  The repository proves the multiplicity form
  `ExplicitFormula31Mult` unconditionally and `ArchimedeanIdentity` unconditionally, but
  the literal distinct-zero `ExplicitFormula31` still needs `ContourShiftReal` (or
  `SimpleNontrivialZeros` + `ContourShiftMult`); we did not bridge distinct vs
  multiplicity here.
* The continuous-line model is a sharpness counterexample to a *general* positivity
  principle, not a construction of a discrete zero multiset satisfying the
  Riemann–von Mangoldt density; the continuous line has constant density.
