# m2 report: cross-cutting real-analysis and profile toolkit

## Deliverable and verification

The authoritative self-contained deliverable is **`TwistedToolbox.lean`** (imports only `Mathlib`).  It was checked with

```bash
lean TwistedToolbox.lean
```

and exits 0 under the preset Lean 4.33.1 / Mathlib environment.  It contains no `sorry`, `admit`, or `axiom`.  The following `#print axioms` checks (done on a temporary copy) all report only `[propext, Classical.choice, Quot.sound]`:

- `TwistedOpen.Toolbox.seqCluster_ordConvex`
- `TwistedOpen.Toolbox.seqCluster_eq_Icc_liminf_limsup`
- `TwistedOpen.Toolbox.liminf_limsup_eq_of_tendsto_sub_zero`
- `TwistedOpen.Toolbox.weightedMean_approx_cluster_eq_Icc`
- `TwistedOpen.Toolbox.weighted_hasSum_range_eq_Icc`
- `TwistedOpen.Toolbox.exists_pointwise_convergent_subseq_of_uniform_bound`
- `TwistedOpen.Toolbox.blockProfile_runMean_clusterSet`
- `TwistedOpen.Toolbox.exists_pm1_profile_runMean_cluster_Icc_symmetric`
- `TwistedOpen.Toolbox.exists_pm1_profile_runMean_cluster_Icc`

The modular source files `ClusterToolbox.lean`, `CesaroToolbox.lean`, `CompactToolbox.lean`, `BlockProfile.lean`, `ProfileInterval.lean`, `RealTransfer.lean` are kept per topic.  They import each other by module name and therefore need `LEAN_PATH=.:$LEAN_PATH` to elaborate individually; `TwistedToolbox.lean` is the concatenation with only `import Mathlib` and is the file to check with plain `lean <file>`.

## Formalised results

### 1. Cluster sets and vanishing increments

In `ClusterToolbox.lean` (namespace `TwistedOpen.Toolbox`):

- `SeqCluster u`: subsequential limit points of `u : ℕ → ℝ` (`MapClusterPt x atTop u`).
- `mem_seqCluster_iff`, `seqCluster_isClosed`, `seqCluster_subset_Icc_of_abs_le`, `seqCluster_nonempty_of_bounded`.
- `exists_close_crossing`: discrete intermediate crossing for steps bounded by `ε`.
- `seqCluster_ordConvex`: if `u (n+1) - u n → 0`, then `SeqCluster u` is order-convex.  This is the abstract reason a bounded sequence with vanishing increments has an interval of limit points.
- `seqCluster_eq_Icc_liminf_limsup`: if `|u n| ≤ C` and `u (n+1) - u n → 0`, then
  `SeqCluster u = Set.Icc (liminf u atTop) (limsup u atTop)`.
- `seqCluster_eq_of_tendsto_sub_zero`: an infinitesimal perturbation does not change the cluster set.
- `liminf_limsup_eq_of_tendsto_sub_zero`, `tendsto_iff_of_tendsto_sub_zero`, `exists_tendsto_iff_of_tendsto_sub_zero`.
- `exists_tendsto_iff_liminf_eq_limsup`: for bounded real sequences, convergence iff liminf = limsup.

### 2. Cesàro/weighted means and the abstract reduction of Theorem A

In `CesaroToolbox.lean`:

- `runSum`, `runMean`; `runMean_abs_le`; `runMean_succ_sub`:
  `runMean a (K+1) - runMean a K = (a K - runMean a K)/(K+1)`.
- `runMean_step_tendsto_zero`: for `|a n| ≤ 1`, increments of the running mean tend to 0.
- `weightedMean w g K = ∑' i, w i * runMean (g i) K` for summable non-negative weights `w` and uniformly bounded `g`.
- `summable_weighted_runMean` and `weightedMean_step_bound`: if `0 ≤ w i`, `Summable w`, `0 ≤ M`, `|g i k| ≤ M`, then
  `|weightedMean w g (K+1) - weightedMean w g K| ≤ 2*M*(∑' i, w i)/(K+1)`.
- `weightedMean_step_tendsto_zero`.
- `weightedMean_approx_cluster_eq_Icc`: if a bounded `f` satisfies `f K - weightedMean w g K → 0`, then
  `SeqCluster f = Set.Icc (liminf f atTop) (limsup f atTop)`.
- `weightedMean_approx_liminf_limsup_eq`: `f` and its weighted running average have the same liminf and limsup.
- `weightedMean_approx_exists_tendsto_iff`: `f` converges iff its weighted running average converges (same limit).

These package the discrete sequence content of Theorem A and Corollary 3.3 once the paper's `Σ_ε(K)` is identified with such a weighted running mean.

### 3. Real `T → ∞` versus discrete `K = ⌊T/Δ⌋`

In `RealTransfer.lean`:

- `RealCluster g` and `mem_realCluster_iff` for `g : ℝ → ℝ` along `T → ∞`.
- `realCluster_eq_seqCluster_floor`: for `Δ > 0` and
  `g T - h ⌊T/Δ⌋ → 0`, `RealCluster g = SeqCluster h`.
- `liminf_limsup_eq_floor` (assuming `h` bounded): real and sequence liminf/limsup agree.
- `tendsto_iff_floor`: convergence to a prescribed `a` transfers between `g` and `h`.
- `exists_tendsto_iff_floor`: existence of a limit transfers.

This is the piece relating `Φ_C(T;ε)/T` (continuous `T`) to `Σ_ε(K)` at `K = ⌊T/Δ⌋` in Theorem A / Corollary 3.3.

### 4. Realisation/sharpness of shell weights (Remark 3.4)

`weighted_hasSum_range_eq_Icc` in `CesaroToolbox.lean`:

Given `ι`, `w : ι → ℝ` with `w ≥ 0`, `Summable w`, `M ≥ 0`, put `W = ∑' i, w i`.  Then

```
{ y | ∃ x : ι → ℝ, (∀ i, |x i| ≤ M) ∧ HasSum (fun i => w i * x i) y }
  = Set.Icc (-(M*W)) (M*W).
```

The proof uses connectedness of the product box `∏ i, [-M,M]` and continuity of `x ↦ ∑' i, w i * x i` by uniform convergence.  This proves the abstract signed-representation assertion used in Remark 3.4 (`rem:shellmass`); the shell-by-shell choice is obtained by applying it independently with each `E_k`.

### 5. `{±1}` profiles and the extremal defect of Theorem B

There are two layers:

- `BlockProfile.lean`: explicit blocks with `L_0 = 1`, `L_{j+1} = (j+3)L_j` and alternating signs.  `boundary_ratio_tendsto_zero` proves `2*blockEnd j / blockEnd (j+1) → 0`; `runMean_blockProfile_blockEnd_sub_le` bounds boundary means by that ratio; `blockProfile_runMean_clusterSet` proves
  `SeqCluster (runMean blockProfile) = Set.Icc (-1) 1`;
  `exists_pm1_profile_runMean_cluster_Icc_symmetric` packages existence.
- `ProfileInterval.lean`: the stronger theorem `exists_pm1_profile_runMean_cluster_Icc`:
  for every `α ≤ β` with `-1 ≤ α` and `β ≤ 1`, there is `p : ℕ → ℝ` with `p n = 1 ∨ p n = -1` and
  `SeqCluster (runMean p) = Set.Icc α β`.
  The proof constructs a tail-dense sequence of targets in `[α,β]`, greedily appends `+1` or `-1` blocks to hit each target within `4/(j+2)` (`blockStep_exists`, `blockStep_exists_with_sign`, `stepChoice`, `states`), proves the averaging trajectory lies between consecutive boundary means (`runMean_intervalProfile_between`), and then checks both inclusions of the cluster set.

This is the abstract `{±1}` block-choice content of Theorem B: for the paper's twist, compose `p` with the ladder coordinate `k`; scaling by the shell mass and `1/Δ` then gives any closed subinterval of `[-a_η,a_η]` (under the paper's identification of `a_η`).

### 6. Diagonal selection

`CompactToolbox.lean`:

- `boundedBox M = Set.univ.pi (fun _ : ℕ => Set.Icc (-M) M)` and `isCompact_boundedBox`.
- `exists_pointwise_convergent_subseq_of_uniform_bound`: any uniformly bounded sequence `f_i : ℕ → ℝ` has a subsequence `φ` and pointwise limits `a k`, i.e. `∀ k, Tendsto (fun i => f (φ i) k) atTop (𝓝 (a k))`.

This is the compactness/diagonal-selection tool useful for fixed-point and closedness arguments in `thm:S` and related parts.

## What was not done

- No Banach-limit extension theorem was formalised.  Mathlib has Hahn–Banach (`exists_extension_norm_eq`), but positivity/translation-invariance of a Banach limit was not built here.
- The toolkit does not instantiate the arithmetic objects of the paper (`r = √D`, `Q_r`, reduced directions, shell sets `E_k`, `G_ε`, `W`).  Those belong to the other registered directions.  Accordingly this report does not claim to have formalised the numbered paper theorems verbatim; it provides fully proved abstract lemmas that discharge their analytic/combinatorial interfaces.
- No `STATEMENTS.lean` with `sorry` is needed: every theorem included in `TwistedToolbox.lean` is fully proved.
