# m3 — d8 (Li-criterion / Taylor-coefficient direction)

## Outcome

No complete Lean proof of `WeilEF.WeilConverse` was obtained.  This submission delivers
**(B) a precise reduction + fully proved Lean lemmas**:

* a new Lean development `WeilMoment.lean` proving the **derivative/Taylor-coefficient
  identities** for `Φ_f`, the exact expansion of `Q_T` on finite linear combinations of
  even derivatives, and consequently **positive semidefiniteness of the Hankel moment
  matrix** `(weilMoment f (i+j))_{i,j}` from `WeilPositivity` (using the unconditional
  `WeilConvergence` of the contour development `TargetA.lean`);
* an exact equivalence `HankelPositivity ↔ WeilPositivity` (unconditional);
* three equivalent explicit hypotheses
  `MomentSeparation ↔ PeakSeparation ↔ TruncationNegativity`, each of the form
  "an off-line non-real zero produces a negative value", and a Lean proof that
  **`NoRealNontrivialZeros → MomentSeparation → WeilConverse`**;
* a mathematical argument (below) that `MomentSeparation` and `NoRealNontrivialZeros`
  are true classically: `MomentSeparation` is exactly the Paley–Wiener peak construction
  of Weil (1952), and `NoRealNontrivialZeros` follows from `ζ(s) < 0` on `(0,1)`.

All files compile with `lean` exit 0, contain no `sorry`/`admit`/`native_decide`/new
`axiom`, and every `#print axioms` line is in
`[propext, Classical.choice, Quot.sound]` (full transcript in `Axioms.lean` /
`axioms.out`).

## Files

* `WeilMoment.lean` — the new development (namespace `WeilMoment`; imports
  `WeilEFBase` and `TargetA`).
* `Axioms.lean` — 33 `#print axioms` checks (output in `axioms.out`).
* Copies of the read-only repository files needed to build `WeilMoment.lean`:
  `WeilEFBase.lean`, `ZeroStructure.lean`, `ZeroCounting.lean`, `GrowthTest.lean`,
  `TopInt.lean`, `LambdaBound.lean`, `XiBasic.lean`, `XiGrowth.lean`,
  `WeilZeroConv.lean`, `TargetA.lean` (all verbatim copies from
  `results/lean/weil_positivity/contour/`; `WeilEFBase.lean` is identical to
  `weil_positivity/weil_explicit_formula.lean`).

## Exact statements proved in `WeilMoment.lean`

Notation: `Phi f s = ∫ u, (f u : ℂ) * exp ((s - 1/2) * u)`,
`iteratedDeriv k f` is the `k`-th derivative, and
`Qtrunc f T = ∑ ρ ∈ zeroSet T, (Phi f ρ)^2`.

### 1. Derivative identity and Taylor coefficients

```lean
lemma Phi_deriv_eq {f : ℝ → ℝ} (hcd : ContDiff ℝ ∞ f)
    (hcs : HasCompactSupport f) (s : ℂ) :
    Phi (deriv f) s = (-(s - 1 / 2)) * Phi f s

lemma Phi_iteratedDeriv {f : ℝ → ℝ} (hf : EvenRealTest f) (k : ℕ) (s : ℂ) :
    Phi (iteratedDeriv k f) s = (-(s - 1 / 2)) ^ k * Phi f s

lemma Phi_iteratedDeriv_two_mul {f : ℝ → ℝ} (hf : EvenRealTest f) (k : ℕ) (s : ℂ) :
    Phi (iteratedDeriv (2 * k) f) s = (s - 1 / 2) ^ (2 * k) * Phi f s

lemma Qtrunc_iteratedDeriv_two_mul {f : ℝ → ℝ} (hf : EvenRealTest f) (k : ℕ) (T : ℝ) :
    Qtrunc (iteratedDeriv (2 * k) f) T =
      ∑ ρ ∈ zeroSet T, ((ρ - 1 / 2) ^ (4 * k)) * (Phi f ρ) ^ 2
```

Also `evenRealTest_add`, `evenRealTest_smul`, `evenRealTest_sub`,
`evenRealTest_sum`, `evenRealTest_iteratedDeriv_two_mul` show that even real test
functions are closed under finite real linear combinations and even derivatives.

### 2. Moments of the spectral variable `z_ρ = (ρ - 1/2)^2`

```lean
noncomputable def momentSum (f : ℝ → ℝ) (n : ℕ) (T : ℝ) : ℂ :=
  ∑ ρ ∈ zeroSet T, ((ρ - 1 / 2) ^ (2 * n)) * (Phi f ρ) ^ 2

noncomputable def bilinQ (f g : ℝ → ℝ) : ℝ :=
  (WeilQ (f + g) - WeilQ (f - g)) / 4

noncomputable def weilMoment (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  bilinQ f (iteratedDeriv (2 * n) f)

lemma tendsto_bilinQ {f g : ℝ → ℝ} (hf : EvenRealTest f) (hg : EvenRealTest g)
    (hconv : WeilConvergence) :
    Tendsto (fun T => (∑ ρ ∈ zeroSet T, Phi f ρ * Phi g ρ).re) atTop
      (𝓝 (bilinQ f g))

lemma tendsto_momentSum {f : ℝ → ℝ} (hf : EvenRealTest f) (n : ℕ)
    (hconv : WeilConvergence) :
    Tendsto (fun T => (momentSum f n T).re) atTop (𝓝 (weilMoment f n))

lemma Qtrunc_linComb {N : ℕ} (c : Fin (N + 1) → ℝ) {f : ℝ → ℝ}
    (hf : EvenRealTest f) (T : ℝ) :
    Qtrunc (linComb c f) T =
      ∑ i, ∑ j, ((c i * c j : ℝ) : ℂ) * momentSum f ((i : ℕ) + (j : ℕ)) T

theorem weilQ_linComb {N : ℕ} (c : Fin (N + 1) → ℝ) {f : ℝ → ℝ}
    (hf : EvenRealTest f) (hconv : WeilConvergence) :
    WeilQ (linComb c f) =
      ∑ i, ∑ j, c i * c j * weilMoment f ((i : ℕ) + (j : ℕ))
```
where `linComb c f = ∑ i : Fin (N+1), c i • iteratedDeriv (2 * i) f`.

### 3. Hankel positivity and its equivalence with Weil positivity

```lean
theorem hankel_posSemidef (hpos : WeilPositivity) (hconv : WeilConvergence)
    {f : ℝ → ℝ} (hf : EvenRealTest f) (N : ℕ) (c : Fin (N + 1) → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * weilMoment f ((i : ℕ) + (j : ℕ))

def HankelPositivity : Prop :=
  ∀ (f : ℝ → ℝ), EvenRealTest f → ∀ (N : ℕ) (c : Fin (N + 1) → ℝ),
    0 ≤ ∑ i, ∑ j, c i * c j * weilMoment f ((i : ℕ) + (j : ℕ))

theorem hankelPositivity_iff_weilPositivity (hconv : WeilConvergence) :
    HankelPositivity ↔ WeilPositivity
```

Additional consequences: `weilMoment_zero_eq` (`weilMoment f 0 = WeilQ f`),
`weilMoment_two_mul_eq_WeilQ` (`weilMoment f (2*k) = WeilQ (iteratedDeriv (2*k) f)`),
`weilMoment_zero_nonneg`, `weilMoment_two_mul_nonneg`.

### 4. Separation hypotheses and the reduction to `WeilConverse`

```lean
def NoRealNontrivialZeros : Prop :=
  ∀ ρ : ℂ, NontrivialZero ρ → ρ.im ≠ 0

def MomentSeparation : Prop :=
  ∀ ρ₀ : ℂ, NontrivialZero ρ₀ → ρ₀.im ≠ 0 → ρ₀.re ≠ 1 / 2 →
    ∃ (f : ℝ → ℝ) (N : ℕ) (c : Fin (N + 1) → ℝ),
      EvenRealTest f ∧
      (∑ i, ∑ j, c i * c j * weilMoment f ((i : ℕ) + (j : ℕ))) < 0

def PeakSeparation : Prop :=
  ∀ ρ₀ : ℂ, NontrivialZero ρ₀ → ρ₀.im ≠ 0 → ρ₀.re ≠ 1 / 2 →
    ∃ f : ℝ → ℝ, EvenRealTest f ∧ weilMoment f 0 < 0

def TruncationNegativity : Prop :=
  ∀ ρ₀ : ℂ, NontrivialZero ρ₀ → ρ₀.im ≠ 0 → ρ₀.re ≠ 1 / 2 →
    ∃ (f : ℝ → ℝ), EvenRealTest f ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ T₀ : ℝ,
      ∀ T : ℝ, T₀ ≤ T → (Qtrunc f T).re ≤ -ε

theorem weilConverse_of_momentSeparation
    (hconv : WeilConvergence) (hnoReal : NoRealNontrivialZeros)
    (hsep : MomentSeparation) : WeilConverse

theorem weilConverse_of_peakSeparation
    (hconv : WeilConvergence) (hnoReal : NoRealNontrivialZeros)
    (hsep : PeakSeparation) : WeilConverse

theorem weilConverse_of_truncationNegativity_unconditional
    (hnoReal : NoRealNontrivialZeros) (h : TruncationNegativity) : WeilConverse

theorem momentSeparation_iff_peakSeparation : MomentSeparation ↔ PeakSeparation
theorem truncationNegativity_iff_momentSeparation :
    TruncationNegativity ↔ MomentSeparation
```

The `_unconditional` versions use `TargetA.weilConvergence` in place of an explicit
`WeilConvergence` argument; those are the strongest forms (their only remaining inputs
are `NoRealNontrivialZeros` and `MomentSeparation`/`PeakSeparation`/`TruncationNegativity`).
The equivalence `TruncationNegativity ↔ MomentSeparation` shows that the hypothesis can
equally be stated as the uniform strict inequality `Re Q_T(f) ≤ -ε` for all large `T`.

## Mathematical argument that the hypotheses are true classically

### `NoRealNontrivialZeros`

For real `0 < s < 1`, the Dirichlet eta series gives
`(1 - 2^{1-s}) ζ(s) = ∑_{n≥1} (-1)^{n-1} n^{-s}`.  The right-hand side is positive
(alternating series with strictly decreasing positive terms), while
`1 - 2^{1-s} < 0` for `0 < s < 1`.  Hence `ζ(s) < 0` on `(0,1)` and, together with
`ζ(s) ≠ 0` for `Re s ≥ 1` and the functional equation (`ZeroStructure`), every
nontrivial zero is non-real.  (This elementary sign fact is not formalized in
`WeilMoment.lean`; it is recorded as the explicit hypothesis `NoRealNontrivialZeros`.)

### `MomentSeparation` / `PeakSeparation` / `TruncationNegativity`

This is Weil's 1952 converse, in the classical Paley–Wiener peak form (see the paper's
Theorem 7.5 and its proof sketch in `results/kk-weil-explicit-formula.md` §4 R7 and
`results/tex/kk-deep-dive-paper.tex` §7).

Let `ρ₀ = 1/2 + δ + iγ` be a nontrivial zero with `δ ≠ 0` and (by
`NoRealNontrivialZeros`) `γ ≠ 0`.  Put `z₀ = γ - iδ`, so that
`Φ_f(ρ₀) = f̂(z₀)` for even real `f`, with Fourier transform
`f̂(z) = ∫ f(u) e^{izu} du`.  By the functional equation `ρ ↦ 1-ρ` and conjugation
symmetry `ρ ↦ \bar ρ`, the zeros in the `z = (ρ - 1/2)/i` plane occur in the quadruple
`{±z₀, ±\bar z₀}`, all four distinct.

Choose `f ∈ C_c^∞([-L,L])` even and real, with `L` large, whose Fourier transform
`F = f̂` (an even entire function of exponential type `≤ L`, real on `ℝ`) is a
Paley–Wiener peak at `z₀` with value `iA`, `A > 0`:

* `F(z₀) = iA`, hence by evenness `F(-z₀) = iA`, and by reality
  `F(\bar z₀) = \overline{F(z₀)} = -iA`, `F(-\bar z₀) = -iA`;
* `|F(z)| ≤ ε` at all other zeros `z = (ρ - 1/2)/i` (and more generally the sum of
  `|F(z)|^2` over the remaining zeros is `< A^2`).

Such `F` exists by the standard finite Paley–Wiener interpolation argument: the
evaluation functionals at finitely many distinct complex points are linearly independent
on the even Paley–Wiener space `PW_L^even` (one can use the even reproducing kernel
`(sin L(z-\bar w))/(π(z-\bar w))` and its reflection `z ↦ -z`, or finite linear
combinations of `cos(z u)` with smooth bumps in `u`); choose `F` vanishing at the
finitely many zeros with `|ρ| ≤ R` other than the orbit of `ρ₀` and with `F(z₀)=iA`.
For the infinitely many tail zeros, `f ∈ C_c^∞([-L,L])` gives for every `N` the
uniform bound
`|F(γ_ρ - iδ_ρ)| ≤ C_N e^{L/2} (1 + |Re γ_ρ|)^{-N}` (using `|Im γ_ρ| ≤ 1/2`), so
the zero-counting bound `N(T) = O(T log T)` (proved unconditionally in
`TargetA.zeroCountingBound`) makes
`∑_{ρ in tail} |F(γ_ρ)|^2 ≤ C_N e^{L} R^{-2N+2} log R`, which is `< A^2` after taking
`N` large and `L` large (and using the freedom in the finite interpolation).

For this `f`, the orbit `{±z₀, ±\bar z₀}` contributes
`(iA)^2 + (iA)^2 + (-iA)^2 + (-iA)^2 = -4 A^2` to
`Q(f) = ∑_ρ Φ_f(ρ)^2`, and the remaining zeros contribute a total of absolute value
`< A^2`; hence `Q(f) < -3A^2 < 0`.  Since `Q(f) = lim_T Re Q_T(f)` (unconditional
`WeilConvergence`), this gives `PeakSeparation` (`weilMoment f 0 = Q(f) < 0`), and
furthermore `Re Q_T(f) ≤ -ε` for all sufficiently large `T` (take `ε = -Q(f)/2 > 0`),
which is `TruncationNegativity`.  The Lean equivalences
`momentSeparation_iff_peakSeparation` and `truncationNegativity_iff_momentSeparation`
then transfer this to all three formulations.

Equivalently, in the language of distributions used in the paper: `Q(f) ≥ 0` for all
even real `f` says that the Weil distribution `W` (whose singular part in the frequency
plane is `∑_ρ δ_{(ρ-1/2)/i}`) is positive definite; by Bochner–Schwartz it is the
Fourier transform of a positive measure, which cannot contain a point mass at a
non-real frequency because the character `e^{iz₀u}` is not positive definite (it has
exponential growth at one end).  This is the same Paley–Wiener peak obstruction in
distribution language.

## Why the moment/Taylor viewpoint is relevant

The derivative identity `Φ_{f^{(2k)}}(s) = (s-1/2)^{2k} Φ_f(s)` shows that evaluating
`Q` on even derivatives computes the moments of `z_ρ = (ρ - 1/2)^2` with weights
`Φ_f(ρ)^2`; polarization over real linear combinations of derivatives gives positivity
of the functional on squares of arbitrary real polynomials `P(z)`, i.e. Hankel
positivity of the moment sequence `weilMoment f n`.  Under RH, `z_ρ = -γ² ≤ 0` is real
and the moment functional is integration against a positive measure supported on
`(-∞,0]`; conversely an off-line zero gives a non-real `z_ρ` and violates Hamburger
moment positivity.  `WeilMoment.lean` formalizes the algebraic/analytic bridge
(`Qtrunc_linComb`, `weilQ_linComb`, `hankel_posSemidef`) and reduces `WeilConverse` to
the explicit separation statement above.  The remaining gap is precisely the
Paley–Wiener peak construction of the classical theorem, not formalized here.

## Axioms transcript (`axioms.out`)

```text
'WeilMoment.Phi_iteratedDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.Phi_iteratedDeriv_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.Qtrunc_iteratedDeriv_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.tendsto_bilinQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.tendsto_momentSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.Qtrunc_linComb' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.weilQ_linComb' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.hankel_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.weilMoment_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.weilMoment_zero_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.weilMoment_two_mul_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.weilMoment_two_mul_eq_WeilQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.HankelPositivity' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.hankelPositivity_iff_weilPositivity' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.MomentSeparation' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.PeakSeparation' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.momentSeparation_of_peakSeparation' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.weilConverse_of_momentSeparation' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.weilConverse_of_peakSeparation' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.weilConvergence_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.hankel_posSemidef_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.hankelPositivity_iff_weilPositivity_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.weilConverse_of_momentSeparation_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.weilConverse_of_peakSeparation_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.weilMoment_zero_nonneg_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.weilMoment_two_mul_nonneg_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.TruncationNegativity' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.peakSeparation_of_truncationNegativity' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.truncationNegativity_of_peakSeparation' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.weilConverse_of_truncationNegativity_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.peakSeparation_of_momentSeparation' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.momentSeparation_iff_peakSeparation' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilMoment.truncationNegativity_iff_momentSeparation' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Rebuild command

From this directory (`.../.ultramath/smxvn3519/m3/`):

```bash
set -e
for f in ZeroStructure WeilEFBase GrowthTest TopInt LambdaBound XiBasic XiGrowth \
         WeilZeroConv ZeroCounting TargetA WeilMoment Axioms; do
  LEAN_PATH="$PWD:$LEAN_PATH" lean -o "$f.olean" "$f.lean"
done
```

(Equivalently, `LEAN_PATH="$PWD:$LEAN_PATH" lean WeilMoment.lean` and
`LEAN_PATH="$PWD:$LEAN_PATH" lean Axioms.lean` after the dependency `.olean`s are built;
the last two commands are the ones that check the new file and its axiom transcript.)
