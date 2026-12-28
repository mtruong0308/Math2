# T1 (`thm:B`, §3) — maximal defect: formalisation report

## Deliverable

* `thm_B.lean` — self-contained Lean 4 file (`import Mathlib`, 5732 lines). It contains
  round-1 m3's §3 development (patched at one `positivity` step, see below), round-1 m2's
  `TwistedToolbox.lean`, the new glue proving Theorem B, and a copy of the shared
  `TwistedOpen` definitions (`Pt, Twist, Q, Chamber, vartheta, Phi`) from
  `twisted_open_defs.lean` with wrapper statements in that vocabulary.
* Compile: `lean thm_B.lean` → exit 0 (≈45 s, no warnings affect correctness).
  No `sorry`, no `admit`, no new `axiom`.
* Axiom audit:
  `TwistedOpen3.Setup.thm_B`, `...thm_B_maximal_defect`, `...Phi_realCluster_eq_SigmaEps`,
  `...Phi_liminf_limsup_eq_SigmaEps`, `...Phi_tendsto_iff_SigmaEps`,
  `...g_ladderTwist`, `...G_ladderTwist`, `...SigmaEps_ladderTwist`,
  `...thm_B_shared`, `...thm_B_maximal_defect_shared`
  all print `[propext, choice, Quot.sound]`.

## Exact paper statement (quoted from `results/tex/twisted-open.tex`, Theorem 3.5)

> \begin{theorem}[the defect can be maximal]\label{thm:B}
> For every closed $[A,B]\subseteq[-a_\eta,a_\eta]$ there is a $\{\pm1\}$-valued twist whose
> limit-point set is exactly $[A,B]$; in particular the supremum of $\limsup-\liminf$ over
> $\|\varepsilon\|_\infty\le1$ is $2a_\eta$ and is attained.
> \end{theorem}

## Lean statements proved (`thm_B.lean`)

Within the `√D` Pell setup

```lean
structure Setup where
  D : ℤ; hD : 2 ≤ D; hnsq : ¬ IsSquare D
  u : ℤ; v : ℤ; hu : 0 < u; hv : 0 < v; hpell : u ^ 2 - D * v ^ 2 = 1
```

with `r = √D`, `epsr = u + v√D`, `Delta = log epsr`, `Qr n = n₄² − r² n₀²`,
`chamber n ↔ r |n₀| < n₄`, `rap n = artanh(r n₀/n₄)`,
`Reduced d ↔ primitive d ∧ chamber d ∧ 0 < rap d ∧ rap d ≤ Delta`,
`W = Σ'_{d reduced} Qr(d)⁻³`, `Z6 = ζ(6) = Σ'_{m≥1} m⁻⁶`,
`aEta = 2 * Z6 * W / Delta` (exactly the paper's $a_\eta = 2\zeta(6)W/\Delta$),
`Phi T ε = Σ'_{n: chamber n ∧ |rap n| < T} ε n * Qr(n)⁻³` (the actual chamber sum, not a
finite-family model), and the limit-point set is `TwistedOpen.Toolbox.RealCluster`
(`MapClusterPt x atTop (fun T => Phi T ε / T)`):

```lean
theorem thm_B {A B : ℝ} (hA : -S.aEta ≤ A) (hB : B ≤ S.aEta) (hAB : A ≤ B) :
    ∃ ε : ℤ × ℤ → ℝ, (∀ n, ε n = 1 ∨ ε n = -1) ∧
      TwistedOpen.Toolbox.RealCluster (fun T : ℝ => S.Phi T ε / T) = Set.Icc A B

theorem thm_B_maximal_defect :
    (∀ ε : ℤ × ℤ → ℝ, IsBoundedTwist ε → normInf ε ≤ 1 →
      Filter.limsup (fun T : ℝ => S.Phi T ε / T) atTop
        - Filter.liminf (fun T : ℝ => S.Phi T ε / T) atTop ≤ 2 * S.aEta) ∧
    (∃ ε : ℤ × ℤ → ℝ, (∀ n, ε n = 1 ∨ ε n = -1) ∧
      Filter.limsup (fun T : ℝ => S.Phi T ε / T) atTop
        - Filter.liminf (fun T : ℝ => S.Phi T ε / T) atTop = 2 * S.aEta)
```

The same statements in the shared vocabulary of `twisted_open_defs.lean` are
`TwistedOpen3.Setup.thm_B_shared` and `TwistedOpen3.Setup.thm_B_maximal_defect_shared`
(they use `TwistedOpen.Phi`, `TwistedOpen.Chamber`, `TwistedOpen.vartheta`, `TwistedOpen.Q`
copied into `thm_B.lean`, and `Phi_eq_shared` identifies `TwistedOpen.Phi S.r` with the
setup's `Phi`). These are the paper's hypotheses and conclusion without extra hypotheses or
weakening. `IsBoundedTwist ε` is `BddAbove (range |ε|)` and `normInf ε = sSup (range |ε|)`.

## What is proved (and byproduct: Theorem 3.2 at actual strength)

1. **Actual ladder decomposition and shells** (from round-1 m3, re-verified here):
   `ladder_decomp_pos/neg`, `mem_Ek_unique` (every chamber point with `n₀ ≠ 0` lies in a
   unique shell `Ek k`), `shellMass_eq` (each shell has total weight `2ζ(6)W`), summability of
   the reduced-direction weights, `g`, `c`, `G`, `SigmaEps`, `Phi`, and the pointwise shell
   difference bounds `shell_diff_pointwise_lt/eq`.
2. **Summed shell error and Theorem A for the actual staircase**:
   `abs_Phi_sub_axis_shells_le`:
   `|Phi T ε − A_ε − Σ_{k<N} G_ε(k)| ≤ 2ζ(6)W ‖ε‖∞` for `N = ⌊T/Δ⌋` (both the strict and
   the boundary case `T = NΔ`), by summing the pointwise bound and using `tsum_shellW`.
   Consequently (`tendsto_Phi_div_sub_SigmaEps`):
   `Phi(T;ε)/T − Σ_ε(⌊T/Δ⌋) → 0`, hence
   * `Phi_realCluster_eq_SigmaEps : RealCluster (Phi · ε / ·) = SeqCluster (SigmaEps ε)`;
   * `Phi_liminf_limsup_eq_SigmaEps` (liminf and limsup agree);
   * `Phi_tendsto_iff_SigmaEps` (convergence criterion, Theorem 3.2).
3. **Ladder-constant twist**: `ladderTwist p n = p k` if `n ∈ Ek k` (unique) else `1`.
   For `p : ℕ → ℝ` with values `±1`:
   * `g_ladderTwist : g_ε(d,k) = 2 ζ(6) p(k)` for every reduced `d`;
   * `G_ladderTwist : G_ε(k) = 2 ζ(6) W p(k)`;
   * `SigmaEps_ladderTwist : Σ_ε(K) = a_η · runMean p K`.
4. **Theorem B**: given `[A,B] ⊆ [−a_η, a_η]`, m2's
   `exists_pm1_profile_runMean_cluster_Icc` yields a `{±1}` profile `p` with
   `SeqCluster (runMean p) = Icc (A/a_η) (B/a_η)`. Scaling of sequence-cluster sets
   (`seqCluster_const_mul`) gives `SeqCluster (Σ_ε) = Icc A B`; Theorem A transfers this to
   the actual staircase `Phi(T;ε)/T`. The extremal clause follows from
   `|Σ_ε(K)| ≤ a_η ‖ε‖∞ ≤ a_η` (so limsup−liminf ≤ 2a_η) and applying the first part to
   `[−a_η, a_η]`, using `liminf_limsup_eq_of_realCluster_eq_Icc` to read off
   `liminf = −a_η`, `limsup = a_η`.

## Repairs to the round-1 file

Round-1 m3's file (`smxp3k7v0/m3/TwistedOpen3.lean`) failed to compile at line 2765:
inside `shell_diff_pointwise_eq`, `positivity` did not see `S.Delta_pos` to prove `0 < T`.
In `thm_B.lean` this is replaced by `exact mul_pos hN S.Delta_pos`. It then compiles, and the
whole §3 development is included verbatim otherwise.

## Unproved / missing ingredients

None for this target: `thm_B.lean` has no `sorry`, no extra hypotheses, and no missing
Mathlib ingredient is isolated. (The theorem is stated in the `√D` Pell `Setup`, which is
exactly the paper's `r = √D` setting with `u + v√D` a totally positive Pell unit.)
