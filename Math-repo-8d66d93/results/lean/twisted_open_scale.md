# T8 — `thm:scale` (§6.1) + `rem:scale-means` (§6.2)

## Files

* `T8_scale.lean` — self-contained Lean 4/Mathlib file containing all proofs
  (`import Mathlib`, definitions copied from `results/lean/twisted_open_defs.lean`).
* `STATEMENTS.lean` — the unproved entire-function strengthening, marked `sorry`.
* `REPORT.md` — this report.

## Paper statement (quoted from `results/tex/twisted-open.tex`, §6)

> **Theorem (`thm:scale`).** Let `v:[0,∞)→ℝ` be a strictly increasing continuous
> unbounded scale and let `(x_k)_{k≥0}` be any bounded real sequence. Let `O`
> be a ladder with reduced direction `d_O` and points `p_k = M^k d_O` (so
> `|p_k| → ∞`). Then there is a bounded `C^∞` twist `ε = F∘v` with
> `ε(p_k) = F(v(|p_k|)) = x_k (k≥0)`; `F` may be chosen bounded and `C^∞` on
> `ℝ`, or even entire (with no growth bound). Hence no rate of variation of a
> scale alone, however slow, controls the values of a twist along a ladder.
>
> **Remark (`rem:scale-means`).** `c_O(K+1)−c_O(K) = (g_O(K)−c_O(K))/(K+1)`
> and `|c_O(K+1)−c_O(K)| ≤ 4ζ(6)‖ε‖_∞/(K+1)`, so an arbitrary bounded sequence
> such as `x_K = (−1)^K` is not of the form `c_O(K)` for any bounded twist.

## What is proved in `T8_scale.lean`

`lean T8_scale.lean` exits **0**, with no `sorry`, `admit`, or new `axiom`.
The `#print axioms` audit at the bottom of the file gives, for every theorem
listed there, exactly

```
[propext, Classical.choice, Quot.sound]
```

The formal statements and proofs are:

1. **`exists_bounded_contDiff_interpolate`** — on any strictly increasing
   unbounded sequence `t : ℕ → ℝ`, every bounded sequence `(x_k)` is the
   restriction of a bounded `C^∞` function `F : ℝ → ℝ`.
   Construction: `a 0 = t 0 − 1`, `a (k+1) = (2 t(k+1) + t k)/3`,
   `b k = (2 t k + t(k+1))/3`, giving pairwise disjoint intervals
   `[a k, b k] ∋ t k`; take `ContDiffBump` functions `φ_k` with
   `φ_k(t_k)=1` and `supp φ_k ⊂ (a k, b k)`, and set `F = ∑'_k x_k φ_k`.
   The supports are disjoint, so `|F| ≤ sup_k |x_k|`; the sum is locally
   finite because `t k → ∞`, so `F` is `C^∞` by `contDiff_iff_contDiffAt`.
2. **`ladder_radius_strictMono_tendsto_of_coord`**, **`ladder_radius_strictMono_tendsto`**,
   **`ladder_radius_phi_strictMono_tendsto`** — with the Euclidean radius
   `radius n = √(n₁²+n₂²)`, along a ladder `p_k = M^k d` the radius is strictly
   increasing and tends to `+∞`.  This is proved for an abstract map `M` that
   strictly increases both coordinates on the positive quadrant, hence in
   particular for `M = Mact D u v` (the `√D` matrix `[[u,Dv],[v,u]]`) and
   `M = Mphi` (the `φ` matrix `[[1,1],[1,2]]`).
3. **`thm_scale_of_radius`** — the abstract theorem: for any ladder `p_k = M^k d`
   whose radius is strictly increasing and tends to infinity, every strictly
   increasing continuous unbounded scale `w` and every bounded sequence `x_k`,
   there are `F : ℝ → ℝ` and `ε : Twist` with
   `ContDiff ℝ ∞ F`, `F` bounded, `ε n = F (w (radius n))`, `BoundedTwist ε`,
   and `ε(p_k) = F(w(|p_k|)) = x_k` for all `k`.
   The paper's function `v:[0,∞)→ℝ` is represented by `w:ℝ→ℝ` with
   `StrictMonoOn w (Ici 0)`, `ContinuousOn w (Ici 0)`, and
   `∀ B, ∃ t ≥ 0, B ≤ w t` (unbounded above on `[0,∞)`); this is equivalent
   for the values on nonnegative radii.  (Continuity is part of the statement
   to match the paper; the interpolation itself only needs strict monotonicity
   and unboundedness.)
4. **`thm_scale`** — the `√D`-ladder corollary with the paper's data
   `D, u, v : ℤ`, `D ≥ 1`, `u, v ≥ 1`, `u² − D v² = 1`,
   `IsReduced (√D) (log (u + v√D)) d`.
5. **`thm_scale_phi`** — the `φ`-ladder corollary for `IsReducedPhi d`
   (Theorem 7.1's reduced directions) and `Mphi`.
6. **Remark 6.2**:
   * `cO_succ_sub` proves the exact identity
     `c_O(K+1) − c_O(K) = (g_O(K) − c_O(K))/(K+1)`.
   * `abs_gO_le` and `abs_cO_le` prove `|g_O(k)| ≤ 2 ζ(6) C` and
     `|c_O(K)| ≤ 2 ζ(6) C` whenever `|ε| ≤ C`.
   * `abs_cO_succ_sub_le` proves
     `|c_O(K+1) − c_O(K)| ≤ 4 ζ(6) C / (K+1)`.
   * `not_exists_cO_alternating` proves that no bounded twist `ε` satisfies
     `c_O(K) = (−1)^K` for all `K ≥ 0` (the increments would be `2` while
     the bound tends to `0`).
   Here `zeta6` is defined literally as the absolutely convergent series
   `∑' m : ℕ, ((m+1 : ℕ) : ℝ)^(-6 : ℤ) = ζ(6)`.

The statement "no rate of variation of a scale alone controls the values of a
twist along a ladder" is exactly the surjectivity expressed by
`thm_scale_of_radius`: for every fixed scale `w`, every bounded sequence is
realised as the ladder profile of a bounded `C^∞` twist `F ∘ w`.

## What remains unproved

The parenthetical strengthening in Theorem 6.1, that `F` may be chosen
**entire** (with no growth bound), is not proved.  It is isolated in
`STATEMENTS.lean` (`entire_interpolation` and `thm_scale_entire`, both marked
`sorry`).  `lean STATEMENTS.lean` exits 0 with the expected "declaration uses
`sorry`" warnings; these declarations are not part of the proved deliverable.

The precise missing Mathlib ingredient is the **Weierstrass interpolation
theorem for entire functions** on a closed discrete sequence (a sequence with
no finite accumulation point): there is no theorem in Mathlib constructing
`F : ℂ → ℂ`, `Differentiable ℂ F`, with `F (t k) = x k` for a strictly
increasing unbounded real sequence `t` and arbitrary values `x`.

Grep evidence in `/opt/mathlib/Mathlib`:

* `grep -rn "interpol" /opt/mathlib/Mathlib` finds only polynomial Lagrange
  interpolation (`Mathlib/LinearAlgebra/Lagrange.lean`), strip interpolation
  in Hadamard's three-lines theorem (`Mathlib/Analysis/Complex/Hadamard.lean`),
  and unrelated occurrences; no entire-function interpolation.
* `grep -rn "Weierstrass" /opt/mathlib/Mathlib/Analysis` finds the
  Stone–Weierstrass approximation theorem
  (`Topology/ContinuousMap/Weierstrass.lean`), the Weierstrass `℘` function
  (`Analysis/SpecialFunctions/Elliptic/Weierstrass.lean`), and the
  "Weierstrass" section of `Analysis/Complex/LocallyUniformLimit.lean`
  (`TendstoLocallyUniformlyOn.differentiableOn` and `...deriv`, about locally
  uniform limits of holomorphic functions), but no interpolation theorem.
* `Mathlib/Analysis/Complex/CanonicalDecomposition.lean` provides canonical
  products with prescribed **zeros** (a divisor), not prescribed **values**.

## Verification record

* `lean T8_scale.lean` → exit status `0`; no `sorry`/`admit`/new `axiom`.
  Axiom audit output (all lines): `[propext, Classical.choice, Quot.sound]`.
* `lean STATEMENTS.lean` → exit status `0`, with `declaration uses 'sorry'`
  warnings for `entire_interpolation` and `thm_scale_entire`.
* Base files `results/lean/twisted_open_defs.lean` and
  `results/tex/twisted-open.tex` were read only; nothing outside this member
  directory was modified.
