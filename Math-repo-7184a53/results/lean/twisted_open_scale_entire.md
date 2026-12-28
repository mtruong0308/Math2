# T5 — Entire interpolation strengthening of Theorem 6.1 (`thm:scale`)

## Deliverable

- Self-contained Lean 4 file: `TwistedOpenScaleEntire.lean`
  (starts with `import Mathlib`; no local imports, no `sorry`, `admit`,
  `native_decide`, or new axioms).
- Checked with:

```text
$ lean TwistedOpenScaleEntire.lean
'TwistedOpen.exists_entire_interpolate' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpen.exists_real_entire_interpolate' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpen.thm_scale_entire_of_ladder' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpen.thm_scale_entire_of_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpen.thm_scale_entire' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpen.thm_scale_entire_phi' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The command exits with status 0.

## Paper statement (verbatim, `results/tex/twisted-open.tex`, Theorem 6.1)

> Let $v:[0,\infty)\to\mathbb R$ be a strictly increasing continuous unbounded scale and let
> $(x_k)_{k\ge0}$ be any bounded real sequence. Let $\mathcal O$ be a ladder with reduced direction
> $d_{\mathcal O}$ and points $p_k=M^k d_{\mathcal O}$ (so $|p_k|\to\infty$). Then there is a bounded
> $C^\infty$ twist $\varepsilon=F\circ v$ with
> \[
>   \varepsilon(p_k)=F\bigl(v(|p_k|)\bigr)=x_k\qquad(k\ge0);
> \]
> $F$ may be chosen bounded and $C^\infty$ on $\mathbb R$, or even entire (with no growth bound).

The proof adds: “The lattice radii $|n|$, $n\in\mathbb Z^2\setminus\{0\}$, also form a discrete
unbounded set, so the Weierstrass interpolation theorem (an entire function with prescribed values
at a sequence with no finite accumulation point) gives an entire $F$ with the same values.”

## Formalised statements (verbatim from `TwistedOpenScaleEntire.lean`)

### Core entire interpolation theorem

```lean
theorem exists_entire_interpolate
    (t : ℕ → ℝ) (ht : StrictMono t) (htend : Tendsto t atTop atTop)
    (x : ℕ → ℝ) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      (∀ k : ℕ, G (t k : ℂ) = (x k : ℂ)) ∧
      ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ AnalyticOnNhd ℝ F Set.univ ∧
        (∀ k : ℕ, F (t k) = x k)
```

### Real-valued entire extension (the literal “$F:\mathbb R\to\mathbb R$ is entire” clause)

```lean
theorem exists_real_entire_interpolate
    (t : ℕ → ℝ) (ht : StrictMono t) (htend : Tendsto t atTop atTop)
    (x : ℕ → ℝ) :
    ∃ (F : ℝ → ℝ) (H : ℂ → ℂ),
      Differentiable ℂ H ∧
      (∀ y : ℝ, H (y : ℂ) = (F y : ℂ)) ∧
      ContDiff ℝ ∞ F ∧ AnalyticOnNhd ℝ F Set.univ ∧
      (∀ k : ℕ, F (t k) = x k)
```

Thus `F` is literally the restriction to $\mathbb R$ of an entire complex function `H`
(and `H` is real-valued on the real axis, by symmetrisation). No growth bound is asserted,
matching “entire (with no growth bound)”. The sequence `(x k)` is arbitrary; boundedness is
not needed for this part.

### Abstract ladder form

```lean
theorem thm_scale_entire_of_ladder
    (p : ℕ → Pt)
    (hp : StrictMono (fun k : ℕ => radius (p k)) ∧
      Tendsto (fun k : ℕ => radius (p k)) atTop atTop)
    (w : ℝ → ℝ)
    (hw_mono : StrictMonoOn w (Set.Ici (0 : ℝ)))
    (hw_cont : ContinuousOn w (Set.Ici (0 : ℝ)))
    (hw_unb : ∀ B : ℝ, ∃ t : ℝ, 0 ≤ t ∧ B ≤ w t)
    (x : ℕ → ℝ) (hx : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |x k| ≤ C) :
    ∃ (F : ℝ → ℝ) (H : ℂ → ℂ) (ε : Twist),
      Differentiable ℂ H ∧
      (∀ y : ℝ, H (y : ℂ) = (F y : ℂ)) ∧
      ContDiff ℝ ∞ F ∧
      AnalyticOnNhd ℝ F Set.univ ∧
      (∀ n : Pt, ε n = F (w (radius n))) ∧
      (∀ k : ℕ, ε (p k) = x k) ∧
      (∀ k : ℕ, F (w (radius (p k))) = x k)
```

### Concrete \(\sqrt D\)-ladder form (mirroring committed `thm_scale`)

```lean
theorem thm_scale_entire
    (D u v : ℤ) (hD : 1 ≤ D) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hunit : u ^ 2 - D * v ^ 2 = 1)
    (d : Pt)
    (hd : IsReduced (Real.sqrt (D : ℝ))
             (Real.log ((u : ℝ) + (v : ℝ) * Real.sqrt (D : ℝ))) d)
    (w : ℝ → ℝ)
    (hw_mono : StrictMonoOn w (Set.Ici (0 : ℝ)))
    (hw_cont : ContinuousOn w (Set.Ici (0 : ℝ)))
    (hw_unb : ∀ B : ℝ, ∃ t : ℝ, 0 ≤ t ∧ B ≤ w t)
    (x : ℕ → ℝ) (hx : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |x k| ≤ C) :
    ∃ (F : ℝ → ℝ) (H : ℂ → ℂ) (ε : Twist),
      Differentiable ℂ H ∧
      (∀ y : ℝ, H (y : ℂ) = (F y : ℂ)) ∧
      ContDiff ℝ ∞ F ∧
      AnalyticOnNhd ℝ F Set.univ ∧
      (∀ n : Pt, ε n = F (w (radius n))) ∧
      (∀ k : ℕ, ε ((Mact D u v)^[k] d) = x k) ∧
      (∀ k : ℕ, F (w (radius ((Mact D u v)^[k] d))) = x k)
```

The golden-ratio analogue is `TwistedOpen.thm_scale_entire_phi` (same conclusion with
`Mphi` and `IsReducedPhi`). The abstract form with `M` instead of `p` is
`TwistedOpen.thm_scale_entire_of_radius`.

## Line-by-line comparison with Theorem 6.1

| Paper hypothesis/conclusion | Formalisation | Status |
|---|---|---|
| `v : [0,∞) → ℝ` strictly increasing, continuous, unbounded | `w : ℝ → ℝ` with `StrictMonoOn w (Set.Ici 0)`, `ContinuousOn w (Set.Ici 0)`, `∀ B, ∃ t ≥ 0, B ≤ w t` | Matched verbatim in `thm_scale_entire*` (the core interpolation does not even need continuity). |
| `(x_k)_{k≥0}` bounded real sequence | `x : ℕ → ℝ`, `hx : ∃ C ≥ 0, ∀ k, |x k| ≤ C` | Matched in concrete statements; `exists_real_entire_interpolate` proves the stronger arbitrary-sequence statement. |
| Ladder `p_k = M^k d_O`, `|p_k| → ∞` | Abstract `p : ℕ → Pt` with `StrictMono (radius ∘ p)` and `Tendsto (radius ∘ p) atTop atTop`; concrete `Mact` (square-root) and `Mphi` (golden ratio) ladders | Matched. The strict monotonicity/tendency of radius is proved for the same concrete ladders as in committed `twisted_open_scale.lean`; for a general ladder it is the explicit hypothesis of `thm_scale_entire_of_ladder`. |
| bounded `C^∞` twist `ε = F ∘ v` with values `x_k` | Already committed in `results/lean/twisted_open_scale.lean` (`exists_bounded_contDiff_interpolate`, `thm_scale`, `thm_scale_phi`); not duplicated here | Reused externally; this file supplies the missing alternative. |
| “`F` may be chosen … even entire (with no growth bound)” | `Differentiable ℂ H`, `∀ y, H (y:ℂ) = (F y:ℂ)`, `ContDiff ℝ ∞ F`, `AnalyticOnNhd ℝ F Set.univ` | Proved. `H` is entire, real-valued on `ℝ`, and restricts to `F`; no growth bound is imposed. |
| values `ε(p_k) = F(v(|p_k|)) = x_k` | `∀ k, ε (p k) = x k` and `∀ k, F (w (radius (p k))) = x k` | Proved. |

There is no remaining shortfall in the “entire, no growth bound” clause. The only hypothesis
beyond the paper's wording in the abstract `thm_scale_entire_of_ladder` is the explicit
strict-monotone/tendsto assumption on `radius ∘ p`; this is exactly the “so `|p_k| → ∞`”
assertion in the paper and is discharged for the concrete \(\sqrt D\)- and \(\varphi\)-ladders
by the same radius-growth lemmas used in the committed bounded theorem.

## Proof outline

1. **Newton basis.** For real nodes `t_j`, define
   `newtonQ t k z = ∏_{j<k} (z - t j) / (t k - t j)`. It satisfies
   `newtonQ t k (t k) = 1` and `newtonQ t k (t j) = 0` for `j < k`.
2. **Fast localisation on `|z| ≤ t k / 2`.** If `t k > 0`, multiply by
   `(z / t k)^m` with `m = localIndex t k c` chosen (by `exists_pow_lt_of_lt_one`)
   so that for every `‖z‖ ≤ t k / 2`,
   `‖newtonQ t k z * (z / t k)^m‖ ≤ 2^{-k} / (1 + ‖c‖)`.
   The choice depends on the already-computed Newton coefficient `c = coeff t x k`.
3. **Recursive coefficients.** Define
   `coeff t x k = x k - ∑_{j<k} coeff t x j * basis t j (coeff t x j) (t k)`.
   The partial sums interpolate `x_0, …, x_{k-1}` at `t_0, …, t_{k-1}`.
4. **Locally uniform convergence.** On any ball `‖z‖ ≤ R`, for all sufficiently large
   `k` one has `t k ≥ max(2R, 1)`, hence the tail is bounded by `2^{-k}`; the finitely
   many initial terms are bounded by compactness. Therefore the series
   `entireInterp t x z = ∑' k, coeff_k * basis_k z` converges locally uniformly.
5. **Holomorphy and interpolation.** Mathlib's
   `Complex.differentiableOn_tsum_of_summable_norm` gives `Differentiable ℂ (entireInterp t x)`,
   and `tsum_eq_sum` over the finite range `k ≤ j` gives
   `entireInterp t x (t j) = x j`. Restricting to `ℝ` yields the real-analytic `F`; symmetrisation
   `H z = (G z + conj (G (conj z))) / 2` yields the entire real-valued extension of `F`.
6. **Transfer to scales.** For a strictly increasing unbounded scale `w`, `t k = w (radius (p k))`
   is strictly increasing and unbounded; applying the core theorem gives the twist
   `ε n = F (w (radius n))`.

## Reused definitions and lemmas

Definitions `Pt`, `Twist`, `radius`, `Q`, `Chamber`, `vartheta`, `unitMat`, `Mact`, `sigma`,
`Primitive`, `IsReduced`, `NR`, `Mphi`, `IsReducedPhi`, `rayPoint`, `gO`, `cO`, `BoundedTwist`,
`BoundedBy` are copied (self-contained) from `results/lean/twisted_open_defs.lean` /
`results/lean/twisted_open_scale.lean`. The radius-growth lemmas reused from committed
`twisted_open_scale.lean` are `coord_le_radius`, `unit_two_le_u`, `Mact_coord_lt`,
`Mphi_coord_lt`, `radius_lt_radius_Mact`,
`ladder_radius_strictMono_tendsto_of_coord`,
`ladder_radius_strictMono_tendsto`, and
`ladder_radius_phi_strictMono_tendsto`. The new ingredient is the entire-interpolation
construction (`newtonQ`, `localIndex`, `basis`, `coeff`, `term`, `entireInterp`). No Mathlib
gap remains for this clause: the Weierstrass interpolation theorem is proved internally rather
than assumed.
