# Target T7 — Corollary 8.2 with real exponent and bounded variation on all of ℝ

**Deliverable:** `CorBVReal.lean` (self-contained, starts with `import Mathlib`, 7 pages/7100 lines,
copies the definitions it needs).

**Checks run**

- `lean CorBVReal.lean` exits 0 (no errors; only Mathlib linter warnings).
- No `sorry`, `admit`, `native_decide`, or new `axiom` declaration occurs in the file.
- `#print axioms` on every headline theorem prints
  `[propext, choice, Quot.sound]` (the same three names, with `choice` for `Classical.choice`).
  The complete list printed by the file is:
  `cor_bv_explicit`, `cor_bv_explicit_univ`, `cor_bv_exact`, `cor_bv_exact_univ`,
  `cor_bv_power`, `cor_bv_power_rpow`, `cor_bv_power_real`, `cor_bv_power_isReduced_real`,
  `cor_bv_explicit_univVar`, `cor_bv_explicit_isReduced_univVar`, `abs_rpow_two_mul_natCast`,
  `cor_bv_explicit_isReduced`, `cor_bv_explicit_isReduced_univ`, `cor_bv_exact_isReduced`,
  `cor_bv_exact_isReduced_univ`, `cor_bv_power_isReduced`,
  `boundedVariationOn_fe_univ_iff`, `eVariationOn_univ_eq_two_mul_Ici_of_even`,
  `toReal_eVariationOn_univ_eq_two_mul_bvVar_of_even`, `graph_expansion`,
  `graph_expansion_isReduced`.

## Formalised statements (verbatim from `CorBVReal.lean`)

```lean
def PolyGrowth (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℝ, ∀ v : ℝ, |f v| ≤ C * (1 + |v|) ^ p
```

```lean
theorem graph_expansion (S : TwistedOpen3.Setup) {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : PolyGrowth f) :
    TwistedOpen.Phi S.r T (fun n => f (TwistedOpen.vartheta S.r n)) =
      f 0 * TwistedOpen3.Setup.Z6 +
        2 * TwistedOpen3.Setup.Z6 *
          ∑' d : DIdx S, S.w d.1 *
            ∑ k ∈ Finset.range (Kd S T (S.rap d.1)),
              fe f (S.rap d.1 + (k : ℝ) * S.Delta)
```

```lean
lemma cor_bv_explicit (S : TwistedOpen3.Setup) {f : ℝ → ℝ} (hf : PolyGrowth f)
    (hBV : BoundedVariationOn (fe f) (Set.Ici 0)) {T : ℝ} (hT : 0 < T) :
    |TwistedOpen.Phi S.r T (fun n => f (TwistedOpen.vartheta S.r n))
        - aEta S * (∫ t in (0 : ℝ)..T, fe f t)
        - (f 0 * TwistedOpen3.Setup.Z6
            - (2 * TwistedOpen3.Setup.Z6 / S.Delta) *
              (∑' d : DIdx S, S.w d.1 * (∫ t in (0 : ℝ)..(S.rap d.1), fe f t)))| 
      ≤ 2 * TwistedOpen3.Setup.Z6 * S.W * (|fe f 0| + 2 * bvVar (fe f))
```

```lean
theorem cor_bv_exact (S : TwistedOpen3.Setup) {f F : ℝ → ℝ} (hf : PolyGrowth f)
    {T : ℝ} (hT : 0 < T)
    (hF : ∀ v : ℝ, 0 ≤ v → fe f v = F (v + S.Delta) - F v) :
    TwistedOpen.Phi S.r T (fun n => f (TwistedOpen.vartheta S.r n))
      = f 0 * TwistedOpen3.Setup.Z6 +
        2 * TwistedOpen3.Setup.Z6 *
          ∑' d : DIdx S, S.w d.1 *
            (F (S.rap d.1 + (Kd S T (S.rap d.1) : ℝ) * S.Delta) - F (S.rap d.1))
```

```lean
lemma cor_bv_power (S : TwistedOpen3.Setup) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T →
      |TwistedOpen.Phi S.r T (fun n => (TwistedOpen.vartheta S.r n) ^ (2 * p))
        - aEta S * T ^ (2 * p + 1) / ((2 * p : ℕ) + 1 : ℝ)|
      ≤ C * (1 + T) ^ (2 * p)
```

```lean
lemma cor_bv_power_rpow (S : TwistedOpen3.Setup) (α : ℝ) (hα : 0 ≤ α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T →
      |TwistedOpen.Phi S.r T (fun n => |TwistedOpen.vartheta S.r n| ^ α)
        - aEta S * T ^ (α + 1) / (α + 1)|
      ≤ C * (1 + T) ^ α
```

```lean
theorem cor_bv_power_real (S : TwistedOpen3.Setup) (p : ℝ) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T →
      |TwistedOpen.Phi S.r T (fun n => |TwistedOpen.vartheta S.r n| ^ (2 * p))
        - aEta S * T ^ (2 * p + 1) / (2 * p + 1)|
      ≤ C * (1 + T) ^ (2 * p)
```

```lean
lemma boundedVariationOn_univ_iff_Ici_of_even {g : ℝ → ℝ} (hg : ∀ v : ℝ, g (-v) = g v) :
    BoundedVariationOn g Set.univ ↔ BoundedVariationOn g (Set.Ici (0 : ℝ))
```

```lean
lemma boundedVariationOn_fe_univ_iff (f : ℝ → ℝ) :
    BoundedVariationOn (fe f) Set.univ ↔
      BoundedVariationOn (fe f) (Set.Ici (0 : ℝ))
```

```lean
lemma eVariationOn_univ_eq_two_mul_Ici_of_even {g : ℝ → ℝ} (hg : ∀ v : ℝ, g (-v) = g v) :
    eVariationOn g Set.univ = 2 * eVariationOn g (Set.Ici (0 : ℝ))
```

```lean
lemma toReal_eVariationOn_univ_eq_two_mul_bvVar_of_even {g : ℝ → ℝ}
    (hg : ∀ v : ℝ, g (-v) = g v) :
    (eVariationOn g Set.univ).toReal = 2 * bvVar g
```

Also added: `cor_bv_explicit_univ`, `cor_bv_exact_univ`,
`cor_bv_explicit_isReduced_univ`, `cor_bv_exact_isReduced_univ`,
`cor_bv_explicit_univVar`, `cor_bv_explicit_isReduced_univVar`,
`cor_bv_power_isReduced_real`, and `abs_rpow_two_mul_natCast`.

## Line-by-line comparison with `results/tex/twisted-open.tex` (Corollary 8.2, lines 728–734)

Paper sentence 1:

> If $f_e$ has bounded variation, the constant in
> $\Phi_{\CC}(T;f\circ\vartheta)=a_\eta\int_0^Tf_e+O(1)$ is explicit;

Formalised by `cor_bv_explicit` (hypothesis `BoundedVariationOn (fe f) (Set.Ici 0)`) and
`cor_bv_explicit_univ` / `cor_bv_explicit_isReduced_univ` (hypothesis
`BoundedVariationOn (fe f) Set.univ`, exactly the paper's "on ℝ").  The bound is
$$\left|\Phi_{\CC}(T;f\circ\vartheta)-a_\eta\int_0^Tf_e
-\left(f(0)\zeta(6)-\frac{2\zeta(6)}{\Delta}\sum_d w_d\int_0^{\vartheta_d}f_e\right)\right|
\le 2\zeta(6)W\bigl(|f_e(0)|+2\,\mathrm{bvVar}(f_e)\bigr),$$
with `aEta S = 2 * Z6 * S.W / S.Delta` and `bvVar g = (eVariationOn g (Ici 0)).toReal`.
By `toReal_eVariationOn_univ_eq_two_mul_bvVar_of_even`, the right-hand side is equivalently
$2\zeta(6)W(|f_e(0)|+\operatorname{Var}_{\mathbb R}(f_e))$; `cor_bv_explicit_univVar` states this
literal form with `(eVariationOn (fe f) Set.univ).toReal`.  This is exactly the paper's explicit
constant statement (with the paper's $a_\eta=2\zeta(6)W/\Delta$).

Paper sentence 2:

> for $f_e=F(\cdot+\Delta)-F(\cdot)$ the identity
> $\Phi=f(0)\zeta(6)+2\zeta(6)\sum_dw_d[F(\vartheta_d+K_d\Delta)-F(\vartheta_d)]$ is exact.

Formalised by `cor_bv_exact` (and its `_isReduced` and `_univ` restatements), with the same
sum over reduced directions `DIdx S` and `Kd S T (S.rap d.1)`.  This matches the paper verbatim
in content.  One side condition is retained from the committed formalisation:
`hf : PolyGrowth f` is needed for the absolute convergence of the graph expansion; the paper's
sentence is understood under the standing convergence/growth hypothesis of Theorem 8.1.  There is
no mathematical shortfall beyond this explicit convergence hypothesis.

Paper sentence 3:

> In particular $\Phi_{\CC}(T;\vartheta^{2p})=a_\eta T^{2p+1}/(2p+1)+O(T^{2p})$.

Formalised in two forms:

- `cor_bv_power (S) (p : ℕ)` is the verbatim committed integer-exponent statement (unchanged
  formula, now with `PolyGrowth` in real-exponent form still available).
- `cor_bv_power_rpow (S) (α : ℝ) (hα : 0 ≤ α)` proves the general real-exponent moment law
  with $|\vartheta|^\alpha$ on the left and $T^{\alpha+1}/(\alpha+1)+O(T^\alpha)$ on the right;
  setting $\alpha=2p$ gives `cor_bv_power_real (S) (p : ℝ) (hp : 0 ≤ p)`.

**Explicit interpretation caveat.**  Mathlib's `Real.rpow x y` for a negative base `x` is the
real part of the complex power, `exp(log|x| * y) * cos (π y)`, not the even power `|x|^y`.
Consequently, for non-integer real `p`, the literal expression
`(TwistedOpen.vartheta S.r n) ^ (2 * p)` is not the even function `|ϑ|^{2p}`, and the asymptotic
with leading coefficient `aEta S` is not true for that expression (its even part carries the
factor `(1 + cos (2πp))/2`).  The true real-exponent extension therefore uses `|ϑ|^{2p}`, which is
what `cor_bv_power_rpow`/`cor_bv_power_real` formalise; for `p : ℕ` we prove the compatibility
`abs_rpow_two_mul_natCast (p : ℕ) (v : ℝ) : |v| ^ (2 * (p : ℝ)) = v ^ (2 * p)`, so the paper's
formula is recovered verbatim at integer `p` (and `cor_bv_power` records that case directly).
This is the only interpretation caveat; no statement claimed here is weaker than the honest
real-exponent version of the paper's assertion.

## Bounded variation on ℝ versus `[0, ∞)`

For an even function `g`, `eVariationOn_Iic_eq_Ici_of_even` reflects variation under
`x ↦ -x`, and `eVariationOn_univ_eq_two_mul_Ici_of_even` gives
`eVariationOn g Set.univ = 2 * eVariationOn g (Ici 0)` using
`eVariationOn.union` on `Iic 0 ∪ Ici 0 = univ`.  Hence
`boundedVariationOn_univ_iff_Ici_of_even` and its `fe` instance
`boundedVariationOn_fe_univ_iff` prove the requested equivalence
`BoundedVariationOn (fe f) Set.univ ↔ BoundedVariationOn (fe f) (Set.Ici 0)`.
All BV-on-ℝ variants of Corollary 8.2 are then immediate and are included in the file.

## What is reused, what is new

- **Reused:** all definitions and proofs of `results/lean/twisted_open_cor_bv.lean`
  (the shared `TwistedOpen`/`TwistedOpen3` definitions, the ladder reduction, graph expansion,
  BV estimates, `cor_bv_explicit`, `cor_bv_exact`, `cor_bv_power`, the `_isReduced` versions,
  and the σ-symmetrised staircase lemmas) are copied verbatim into `CorBVReal.lean`.
- **Changed:** `PolyGrowth` is extended from `∃ p : ℕ` to `∃ p : ℝ` (real `Real.rpow` exponent).
  `PolyGrowthNat` and the equivalence lemmas `PolyGrowth.toNat` / `PolyGrowthNat.toPolyGrowth`
  let all existing natural-exponent proofs be reused unchanged; `polyGrowth_pow` now proves the
  real-exponent predicate by `Real.rpow_natCast`; `polyGrowth_rpow` gives the growth bound for
  `|v| ^ p`.
- **New proofs/statements:** `power_sum_step_bound_rpow` (copy of `power_sum_step_bound` for
  `t ^ α` with `α : ℝ≥0`, using `Real.continuous_rpow_const`, `Real.rpow_le_rpow`,
  `Real.rpow_add_one`), `cor_bv_power_rpow` (copy of the `cor_bv_power` proof with
  `α : ℝ`, using `integral_rpow` for `∫_0^T t^α = T^{α+1}/(α+1)`), then the specialisations
  `cor_bv_power_real` and `cor_bv_power_isReduced_real`; the BV lemmas and univ restatements
  listed above; and `abs_rpow_two_mul_natCast`.
- **Remaining gaps:** none in the target T7 statement list.  The only source-level caveat is the
  real-power interpretation `ϑ^{2p} ↝ |ϑ|^{2p}` for non-integer `p` explained above; the exact
  telescoping identity keeps the standing `PolyGrowth f` convergence hypothesis.
