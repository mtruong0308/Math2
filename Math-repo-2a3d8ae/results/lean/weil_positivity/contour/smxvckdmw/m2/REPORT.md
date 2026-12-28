# Member m2 (direction d3): functional-equation reflection and the reflected half-strip

## Outcome in one paragraph

I did **not** prove `WeilCritLineRe.ContourShiftMult` unconditionally, and I do not claim
to close Weil's explicit formula.  The verified contribution is a complete
functional-equation/reflection package in Lean (four new files, 1639 lines, no
`sorry`/`admit`/`native_decide`/`axiom`, all 24 checked theorems have axioms
`[propext, Classical.choice, Quot.sound]`):

1. **Explicit `χ'/χ` bound** from Gauss's integral representation of the digamma
   function: `‖χ'/χ(σ+iT)‖ ≤ C √|T|` on every compact vertical strip (`|T| ≥ 2`).
2. **Functional-equation identity for `ζ'/ζ`**:
   `ζ'/ζ(s) = χ'/χ(s) − ζ'/ζ(1−s)` for `Im s ≠ 0`, `ζ(s) ≠ 0`.
3. **Unconditional polynomial bound on the left half-strip**:
   `‖ζ'/ζ(σ+iT)‖ ≤ C √|T|` for `1−c ≤ σ ≤ −ε` (`c > 1`, `ε > 0`, `|T| ≥ 2`).
   The same argument gives a polynomial bound on `Re s ≥ 1+ε` (already in the repo);
   reflection transfers it to `Re s ≤ −ε`.
4. **New reflected formulation of the missing input**:
   `WeilReflect.ReflectedStripGrowth`, a polynomial bound for `ζ'/ζ` on the half-strip
   `−1/4 ≤ Re s ≤ 1/2` at non-exceptional heights `T ≥ 2`.  I prove
   `ReflectedStripGrowth ↔ WeilCritLineRe.HorizontalGrowthBoundStrip`
   and hence `ReflectedStripGrowth → ContourShiftMult`,
   `→ ExplicitFormula31Mult`, and (with `SimpleNontrivialZeros`)
   `→ ContourShiftReal` and `→ WeilEF.ExplicitFormula31`.
5. **Unconditional vanishing of horizontal edges in the left half-plane** and the
   **reflection identity** `topEdge[a,b](T) + conj(topEdge[1−b,1−a](T)) = − chiEdge[a,b](T)`,
   where `chiEdge` is the explicit `χ'/χ` edge and tends to `0` unconditionally.
   Consequences: horizontal-edge vanishing on `[a,b]` is equivalent (along
   non-exceptional heights) to vanishing on the reflected interval `[1−b,1−a]`; the
   **real part** of the top edge over any symmetric strip `[−ε, 1+ε]` tends to `0`
   unconditionally (only the imaginary part remains, matching the contour error).

The literal bounds `HorizontalGrowthBoundStrip` / `HorizontalGrowthHalf` remain
unproved (and are expected to be false near zero ordinates, as recorded in the task
statement); the smallest missing analytic input in this direction is exactly
`WeilReflect.ReflectedStripGrowth` (equivalently `HorizontalGrowthBoundStrip`).
What is **not** supplied is any proof of that hypothesis (no zero-free/good-height
lower bound for `|ζ|` or Hadamard factorisation is formalised here).

## Files

| file | contents |
|---|---|
| `DigammaBound.lean` | digamma bound via Gauss's integral (`norm_digamma_le_sqrt`, `norm_digamma_le_sqrt'`), cotangent bound (`norm_cot_le_four`), `chiLogDeriv`, `norm_chiLogDeriv_le` |
| `Reflection.lean` | functional-equation identity `logDeriv_riemannZeta_one_sub`, reflection identity `logDeriv_riemannZeta_reflection`, unconditional left-strip bound `exists_norm_logDeriv_left_le` |
| `MainResults.lean` | `zeta_ne_zero_of_not_exceptional`, `ReflectedStripGrowth`, equivalence with `HorizontalGrowthBoundStrip`, conditional reductions to `ContourShiftMult` / `ExplicitFormula31Mult` / `ContourShiftReal` |
| `Edges.lean` | `topEdge`, `chiEdge`, unconditional left-edge limits, `integrand_reflection`, `topEdge_add_conj_reflected`, reflection equivalence of edge limits, real-part vanishing on symmetric strips, explicit formula corollaries |
| `Axioms.lean`, `Axioms.out` | `#print axioms` transcript (24 declarations, all clean) |
| `build_all.sh` | clean rebuild of the copied dependency chain + the four new files |

Copied verbatim from `results/lean/weil_positivity/contour/` (top level and
`smxva4tu4/{m1,m2,m4,m6,m8}`) so that the types are the canonical `WeilEF.*`,
`WeilContour.*`, `WeilCritLineRe.*`; the only edit to a copied file is
`AuxLemmas.lean` line 1 `import RectShift` → `import ContourShiftRect` (the same repair
as in the folded m2 report).  No file outside this directory was modified.

## Main definitions (exact statements)

```lean
-- MainResults.lean, namespace WeilReflect
def ReflectedStripGrowth : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℝ, A < 1 ∧
    ∀ T : ℝ, 2 ≤ T → ¬ WeilHeight.ExceptionalHeight T → ∀ σ : ℝ,
      -(1 / 4 : ℝ) ≤ σ → σ ≤ 1 / 2 →
        ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ C * T ^ A ∧
        ‖logDeriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤ C * T ^ A

-- DigammaBound.lean, namespace WeilReflect
noncomputable def chiLogDeriv (s : ℂ) : ℂ :=
  (Real.log (2 * Real.pi) : ℂ) - Complex.digamma (1 - s)
    + ((Real.pi / 2 : ℝ) : ℂ) * Complex.cot (((Real.pi : ℂ) * s) / 2)

-- Edges.lean, namespace WeilReflect
noncomputable def topEdge (g : ℝ → ℝ) (a b T : ℝ) : ℂ :=
  ∫ x in a..b, (-logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * Complex.I)) *
    Phi g ((x : ℂ) + (T : ℂ) * Complex.I)
noncomputable def chiEdge (g : ℝ → ℝ) (a b T : ℝ) : ℂ :=
  ∫ x in a..b, chiLogDeriv ((x : ℂ) + (T : ℂ) * Complex.I) *
    Phi g ((x : ℂ) + (T : ℂ) * Complex.I)
```

## Theorems proved (all in namespace `WeilReflect`)

### `DigammaBound.lean`

* `abs_exp_sub_one_le_mul_exp_abs (a : ℝ) : |exp a − 1| ≤ 2 * |a| * exp |a|`
* `norm_exp_sub_one_le_mul_exp_abs_re (w : ℂ) : ‖exp w − 1‖ ≤ 4 * ‖w‖ * exp |w.re|`
* `norm_ofReal_cpow {x : ℝ} (hx : 0 < x) (w : ℂ) : ‖(x : ℂ) ^ w‖ = x ^ w.re`
* `neg_log_le_four_mul_one_sub {x : ℝ} (hx : 1/4 ≤ x) (hx1 : x ≤ 1) : −log x ≤ 4 * (1 − x)`
* `norm_digamma_le_sqrt {a b : ℝ} (ha : 0 < a) : ∃ C ≥ 0, ∀ t, 2 ≤ |t| → ∀ σ ∈ [a,b], ‖digamma (σ+it)‖ ≤ C * √|t|`
* `digamma_add_nat (s : ℂ) (N : ℕ) (h : ∀ k ≤ N, ∀ m, s + k ≠ −m) : digamma (s+N) = digamma s + ∑ k ∈ range N, (s+k)⁻¹`
* `norm_digamma_le_sqrt' {a b : ℝ} : ∃ C ≥ 0, ∀ t, 2 ≤ |t| → ∀ σ ∈ [a,b], ‖digamma (σ+it)‖ ≤ C * √|t|`
  (any compact real interval; negative real parts are shifted by `digamma_add_nat`)
* `normSq_sin_eq`, `normSq_cos_eq` (real/imaginary formulas for `|sin z|²`, `|cos z|²`)
* `exp_div_four_le_sinh_abs {y : ℝ} (h : 1 ≤ |y|) : exp |y| / 4 ≤ sinh |y|`
* `norm_cot_le_four {z : ℂ} (h : 1 ≤ |z.im|) : ‖cot z‖ ≤ 4`
* `norm_chiLogDeriv_le {a b : ℝ} : ∃ C ≥ 0, ∀ t, 2 ≤ |t| → ∀ σ ∈ [a,b], ‖chiLogDeriv (σ+it)‖ ≤ C * √|t|`

### `Reflection.lean`

* `logDeriv_one_sub_zeta (w : ℂ) (hm : w.im ≠ 0) : logDeriv (fun z => ζ (1−z)) w = − logDeriv ζ (1−w)`
* `logDeriv_cpow_neg_two_pi (w : ℂ) : logDeriv (fun z => (2π) ^ (−z)) w = −log(2π)`
* `logDeriv_cos_pi_div_two (w : ℂ) (hcos : cos (π w / 2) ≠ 0) : logDeriv (fun z => cos (π z / 2)) w = −(π/2) tan (π w / 2)`
* `cos_pi_mul_ne_zero_of_im_ne_zero {w : ℂ} (hm : w.im ≠ 0) : cos (π w / 2) ≠ 0`
* `logDeriv_riemannZeta_one_sub {w : ℂ} (hm : w.im ≠ 0) (hζ : ζ w ≠ 0) :
    logDeriv ζ (1−w) = log(2π) − digamma w + (π/2) tan (π w/2) − logDeriv ζ w`
* `riemannZeta_one_sub_ne_zero {s : ℂ} (hm : s.im ≠ 0) (hζ : ζ s ≠ 0) : ζ (1−s) ≠ 0`
* `tan_pi_one_sub_eq_cot (s : ℂ) : tan (π(1−s)/2) = cot (π s / 2)`
* `logDeriv_riemannZeta_reflection {s : ℂ} (hm : s.im ≠ 0) (hζ : ζ s ≠ 0) :
    logDeriv ζ s = chiLogDeriv s − logDeriv ζ (1−s)`
* `exists_norm_logDeriv_left_le {c ε : ℝ} (hc : 1 < c) (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ T, 2 ≤ |T| → ∀ σ, 1−c ≤ σ → σ ≤ −ε →
      ‖logDeriv ζ (σ + T*I)‖ ≤ C * √|T|`

### `MainResults.lean`

* `zeta_ne_zero_of_not_exceptional {x y T : ℝ} (hy : |y| = T) (hT : 0 < T)
  (hgood : ¬ ExceptionalHeight T) : ζ (x + y*I) ≠ 0`
* `ReflectedStripGrowth` (definition above)
* `one_le_rpow_of_one_le`, `rpow_le_rpow_of_one_le` (real-power monotonicity helpers)
* `horizontalGrowthBoundStrip_of_reflectedStripGrowth : ReflectedStripGrowth → HorizontalGrowthBoundStrip`
  (reflects `[1/2, 5/4]` to `[-1/4, 1/2]`; `Re σ ≥ 5/4` is covered by the existing
  Dirichlet-series bound `WeilCritLineDV.exists_norm_logDeriv_riemannZeta_le` at `c0 = 5/4`;
  the exponent becomes `max A (1/2) < 1`)
* `reflectedStripGrowth_of_horizontalGrowthBoundStrip : HorizontalGrowthBoundStrip → ReflectedStripGrowth`
* `reflectedStripGrowth_iff_horizontalGrowthBoundStrip : ReflectedStripGrowth ↔ HorizontalGrowthBoundStrip`
* `contourShiftMult_of_reflectedStripGrowth : ReflectedStripGrowth → ContourShiftMult`
* `explicitFormula31Mult_of_reflectedStripGrowth : ReflectedStripGrowth → ExplicitFormula31Mult`
* `contourShiftReal_of_reflectedStripGrowth_and_simple :
    ReflectedStripGrowth → SimpleNontrivialZeros → ContourShiftReal`

### `Edges.lean`

* `topEdge`, `chiEdge` (definitions above)
* `tendsto_topEdge_left {g} (hg) {a b} (hab : a ≤ b) (hb : b < 0) :
    Tendsto (fun T => topEdge g a b T) atTop (𝓝 0)`
* `tendsto_topEdge_left_minus` (the same with `Im = −T`)
* `tendsto_chiEdge_zero {g} (hg) {a b} (hab : a ≤ b) :
    Tendsto (fun T => chiEdge g a b T) atTop (𝓝 0)`
* `F_conj (g) (z) (hζ : ζ z ≠ 0) : (−ζ'/ζ)(conj z) Φ_g(conj z) = conj((−ζ'/ζ)(z) Φ_g(z))`
* `integrand_reflection {g} (hg) {s} (hsim : s.im ≠ 0) (hζ : ζ s ≠ 0) :
    (−ζ'/ζ)(s)Φ_g(s) + (−ζ'/ζ)(1−s)Φ_g(1−s) = −chiLogDeriv s * Φ_g(s)`
* `topEdge_add_conj_reflected {g} (hg) {a b T} (hab : a ≤ b) (hT : 0 < T)
    (hgood : ¬ ExceptionalHeight T) :
    topEdge g a b T + conj (topEdge g (1−b) (1−a) T) = −chiEdge g a b T`
* `tendsto_topEdge_add_conj_reflected {g} (hg) {a b} (hab : a ≤ b) :
    Tendsto (fun T => topEdge g a b T + conj (topEdge g (1−b) (1−a) T))
      (atTop ⊓ 𝓟 {T | ¬ ExceptionalHeight T}) (𝓝 0)`
* `tendsto_topEdge_iff_reflected {g} (hg) {a b} (hab : a ≤ b) :
    (Tendsto (fun T => topEdge g a b T) (atTop ⊓ 𝓟 {T | ¬ ExceptionalHeight T}) (𝓝 0))
    ↔ (Tendsto (fun T => topEdge g (1−b) (1−a) T) (atTop ⊓ 𝓟 {T | ¬ ExceptionalHeight T}) (𝓝 0))`
* `tendsto_topEdge_re_symmetric {g} (hg) {ε} (hε : 0 < ε) :
    Tendsto (fun T => (topEdge g (−ε) (1+ε) T).re)
      (atTop ⊓ 𝓟 {T | ¬ ExceptionalHeight T}) (𝓝 0)`
* `explicitFormula31_of_reflectedStripGrowth_simple :
    ReflectedStripGrowth → SimpleNontrivialZeros → WeilEF.ExplicitFormula31`
* `explicitFormula_of_reflectedStripGrowth_simple :
    ReflectedStripGrowth → SimpleNontrivialZeros → WeilEF.ExplicitFormula`

## Exact remaining hypothesis

The single missing analytic statement in this direction is
`WeilReflect.ReflectedStripGrowth` (equivalently `WeilCritLineRe.HorizontalGrowthBoundStrip`):

```lean
∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℝ, A < 1 ∧
  ∀ T : ℝ, 2 ≤ T → ¬ WeilHeight.ExceptionalHeight T → ∀ σ : ℝ,
    -(1 / 4 : ℝ) ≤ σ → σ ≤ 1 / 2 →
      ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ C * T ^ A ∧
      ‖logDeriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤ C * T ^ A
```

Note that `ExceptionalHeight T` removes only the exact zero ordinates `T = |Im ρ|`;
the bound is expected to fail near these ordinates (e.g. at `T = γ + δ` with `δ → 0`),
so this is still the literal (not the good-height) formulation.  What it adds is that
the functional equation transports the bound across `Re s = 1/2`, so the input is needed
only on one half-strip; an unconditional proof of `ReflectedStripGrowth` would close
`ContourShiftMult`, `ExplicitFormula31Mult`, and (with simplicity) `ExplicitFormula31`.

## Axioms output

`lean Axioms.lean` (transcript in `Axioms.out`) returned exit 0 and all 24 lines are of
the form

```
'WeilReflect.<name>' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry`, `admit`, `native_decide` or `axiom` occurs in the four new files.

## Rebuild command

```bash
cd .ultramath/smxvckdmw/m2
./build_all.sh
```

(The script runs `lean -o File.olean File.lean` in dependency order with
`LEAN_PATH="$PWD:$LEAN_PATH"` and ends with `lean Axioms.lean > Axioms.out`; the last
clean run of this script exited 0.  `lean File.lean` alone also exits 0 for each of the
four new files once the dependency `.olean`s are present.)
