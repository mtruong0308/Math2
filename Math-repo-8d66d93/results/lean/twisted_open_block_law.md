# `twisted_open_block_law.lean` — the staircase block law (Theorem 3.2, `thm:A`)

`results/lean/twisted_open_block_law.lean` compiles with
`lean results/lean/twisted_open_block_law.lean` (exit 0, ~9 s warm), with **no `sorry`, no
new axiom**; `#print axioms` on all seven main theorems gives only
`[propext, Classical.choice, Quot.sound]`.  The file starts with a verbatim copy of the
definitions of `twisted_open_defs.lean` (namespace `TwistedOpen`) and then proves:

## Sequence form of the block law

Let `a : ℕ → ℝ` be bounded by `M`, `Δ > 0`, `θ > 0`, and let
`K(T) = Kclock Δ θ T = ⌈(T − θ)/Δ⌉₊`, `A a K = Σ_{k<K} a k`, `C a K = K⁻¹ A a K`.

| name | statement |
|---|---|
| `stair_limsup_eq` | `limsup_{T→∞} T⁻¹ A a (K(T)) = Δ⁻¹ · limsup_{K→∞} C a K` |
| `stair_liminf_eq` | `liminf_{T→∞} T⁻¹ A a (K(T)) = Δ⁻¹ · liminf_{K→∞} C a K` |
| `stair_tendsto_iff` | `T⁻¹ A a (K(T)) → L ↔ C a K → L·Δ` |

Supporting lemmas: `abs_A_le`, `abs_C_le`, `C_step` (`|C(K+1)−C(K)| ≤ 2M/(K+1)`),
`Kclock_lower/upper`, `Kclock_tendsto_div` (`K(T)/T → Δ⁻¹`), `Kclock_tendsto_atTop`,
`Kclock_right_inv` (`K(θ + KΔ) = K`), `limsup_clock_eq`, `limsup_eq_of_sub_tendsto_zero`,
`limsup_eq_of_sub_tendsto_zero`, `liminf_eq_neg_limsup`.

## Finite-family form (the block form of Theorem 3.2)

For a finite type of blocks `i : ι` with weights `w i`, sequences `g i : ℕ → ℝ` bounded by
`G`, step `Δ > 0`, phases `θ i ∈ (0, Δ]`:

* `familyStair w g Δ θ T = Σ_i w i · A (g i) (Kclock Δ (θ i) T)`
* `familySigma w g Δ K = Δ⁻¹ Σ_i w i · C (g i) K`

| name | statement |
|---|---|
| `family_limsup_eq` | `limsup_T (familyStair T)/T = limsup_K familySigma K` |
| `family_liminf_eq` | `liminf_T (familyStair T)/T = liminf_K familySigma K` |
| `family_tendsto_iff` | `familyStair T/T → L ↔ familySigma K → L` |

Key estimate (`family_diff_bound`): with the common clock `N(T) = Kclock Δ Δ T` one has
`0 ≤ Kclock Δ (θ i) T − N(T) ≤ 1` (`Kclock_shift`), hence each block differs from
`N(T)·C(g i, N(T))` by at most `G` (`stair_block_error`), and
`|familyStair T/T − familySigma(N(T))| ≤ (Σ|w i|)G/T + |N(T)/T − Δ⁻¹|·(Σ|w i|)G → 0`.

## In the paper's vocabulary (`thm_A_block`)

```lean
theorem thm_A_block {r Δ : ℝ} {M σ : Pt → Pt} {P : Finset Pt} {ε : Twist} {G : ℝ}
    (hΔ : 0 < Δ)
    (hθ0 : ∀ d ∈ P, 0 < vartheta r d) (hθΔ : ∀ d ∈ P, vartheta r d ≤ Δ)
    (hG : 0 ≤ G) (hg : ∀ d ∈ P, ∀ k, |gO M σ ε d k| ≤ G) :
    limsup_T (Σ_{d ∈ P} wO r d * A (gO M σ ε d) (Kclock Δ (vartheta r d) T)) / T
      = limsup_K Sigma r Δ M σ P ε K ∧
    liminf_T (same) = liminf_K Sigma r Δ M σ P ε K
```
where `Sigma r Δ M σ P ε K = Δ⁻¹ Σ_{d ∈ P} wO r d * cO M σ ε d K` and `A (gO … d) K`
is `Σ_{k<K} gO … d k = K · cO … d K`.

## Cluster-set clause (m2's lemma, added)

Copied from `m2/TwistedToolbox.lean` into `namespace TwistedOpen.Toolbox`:
`SeqCluster`, `seqCluster_eq_Icc_liminf_limsup` (bounded + vanishing increments ⇒ cluster set
`= Icc (liminf) (limsup)`), `RealCluster`, and the clock-transfer lemma
`seqCluster_of_real_clock` (`g T − h (Kclock Δ θ T) → 0` and `Kclock Δ θ (θ + KΔ) = K` imply
`RealCluster g = SeqCluster h`).

| name | statement |
|---|---|
| `stair_cluster_eq_Icc` | `RealCluster (T ↦ A a (Kclock Δ θ T)/T) = Icc (liminf_T …) (limsup_T …)` |
| `familySigma_cluster_eq_Icc` | `SeqCluster (familySigma w g Δ) = Icc (liminf) (limsup)` |
| `family_cluster_eq_Icc` | `RealCluster (T ↦ familyStair … T / T) = Icc (liminf_T …) (limsup_T …)` |

`thm_A_block` now has four clauses: the `limsup` and `liminf` identities, the cluster-set
identity (a closed interval), and the convergence equivalence
`Tendsto (blockStair/T) ↔ Tendsto Sigma` for every `L`.  Axioms of all new theorems:
`[propext, Classical.choice, Quot.sound]`; no `sorry`.

## Not in this file

* The **infinite** family over all reduced directions: `P` is finite throughout.  Passing to
  the infinite sum requires summability of `Σ_O w_O` and the ladder decomposition of
  `Phi r T ε` (the companion's `thm:staircase`), neither of which is in `results/lean`
  (the finite-family theorem is stated so that the infinite case reduces to it once those
  are supplied).
* The identification `Phi r T ε = A_ε + Σ_O …` itself.  `thm_A_block` is stated for the
  finite block sum; a version for `Phi` is conditional on that decomposition identity.
