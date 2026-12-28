# T4 — `thm:S` (§5.1 of `results/tex/twisted-open.tex`)

## Deliverable

* **`ThmS.lean`** — self-contained Lean 4 file (starts with `import Mathlib`; 5415 lines).
  It contains a verbatim copy of `results/lean/twisted_open_defs.lean` (namespace
  `TwistedOpen`), the round-1 §3 development of `.ultramath/smxp3k7v0/m3/TwistedOpen3.lean`
  (namespace `TwistedOpen3`, one `positivity` failure replaced by `exact mul_pos ...`),
  the √2 block-profile development of `results/lean/twisted_T4.lean` (inlined in namespace
  `TwistedSqrt2`), and the new §5.1 proofs.
* Compile: `lean ThmS.lean` → **exit 0** (≈35–50 s). No `sorry`, no `admit`, no new `axiom`.
* Axiom audit (`#print axioms`, `pp.fullNames true`): `TwistedOpen3.Setup.thm_S` and the main
  supporting lemmas (`tendsto_Phi_iff_CG`, `abs_Phi_sub_axis_sub_sum_le`,
  `hasAmplitude_add_of_isC0`, `hasAmplitude_unique`, `bddS_isClosed`, `bddS_isMeagre`,
  `exists_bounded_not_mem_S`, `not_algebra_twists`) all report
  `[propext, Classical.choice, Quot.sound]`.

## Statement formalised

The paper's `thm:S` is stated for `r = √D` with `D > 1` non-square and a totally positive
unit `u + v√D` (`u, v > 0`, `u² − D v² = 1`); this is the Lean structure
`TwistedOpen3.Setup`.  In that setup `r = √D`, `Δ = log(u + v√D)`,
`TwistedOpen.S r = {ε : ℤ × ℤ → ℝ | ∃ L, TwistedOpen.HasAmplitude r ε L}` where
`HasAmplitude r ε L := Tendsto (fun T => TwistedOpen.Phi r T ε / T) atTop (𝓝 L)`.
We model `ℓ^∞(ℤ²)` by `BCF := BoundedContinuousFunction (ℤ × ℤ) ℝ` (the domain `ℤ²` is
discrete, so this is all bounded functions with the sup norm; it is a complete normed
space) and put `bddS S := {f : BCF | ⇑f ∈ TwistedOpen.S S.r}`.

`TwistedOpen3.Setup.thm_S` (in `ThmS.lean`) proves:

1. `0 ∈ bddS S`, `bddS S` is closed under addition and scalar multiplication, and
   `IsClosed (bddS S)` — i.e. `S ∩ ℓ^∞(ℤ²)` is a closed linear subspace of `ℓ^∞(ℤ²)`.
2. `c_0`-stability: if `ε` is bounded with amplitude `L` and `η` is `c_0` (defined as
   vanishing at infinity: `∀ δ > 0, ∃ finite F, ∀ n ∉ F, |η n| ≤ δ`), then
   `ε + η` has amplitude `L` (the same `L`).
3. `a_η/a_η` is a positive norm-one functional: `1` has amplitude
   `S.aEta = 2 ζ(6) W / Δ > 0`; if `ε ≥ 0` pointwise has amplitude `L` then `0 ≤ L`;
   and `|L| ≤ S.aEta * normInf ε` for every bounded `ε` of amplitude `L`.
4. `S ≠ ℓ^∞`: there is `f : BCF` with `f ∉ bddS S` (and a bounded twist
   `ε : ℤ × ℤ → ℝ` with `ε ∉ TwistedOpen.S S.r`).  Hence
   `IsMeagre (bddS S)`; in Mathlib `IsMeagre s := sᶜ ∈ residual X`, so this is exactly
   the statement that `S` is meager and its complement is comeager.
5. `S` is not an algebra: there are bounded twists `ε, η` with
   `ε ∈ TwistedOpen.S S.r`, `η ∈ TwistedOpen.S S.r` and
   `(fun n => ε n * η n) ∉ TwistedOpen.S S.r`.

No extra hypothesis beyond the arithmetic `Setup` is used.

## Proof outline (all in `ThmS.lean` / `Ext.lean`)

* **Shell bound and criterion.** From the round-1 pointwise identity
  `shell_diff_pointwise_eq/lt` one sums over `n ∈ ℤ²` and uses the constant shell mass
  `shellMass_eq : ∑_{n ∈ E_k} Q_r(n)⁻³ = 2 ζ(6) W` to get
  `abs_Phi_sub_axis_sub_sum_le :`
  `|Φ(T;ε) − A_ε − ∑_{k<N(T)} G_ε(k)| ≤ ‖ε‖_∞ · 2 ζ(6) W`, with `N(T)=⌊T/Δ⌋`.
  Since `N(T)/T → Δ⁻¹` and `|G_ε(k)| ≤ ‖ε‖_∞ 2 ζ(6) W`, this yields the criterion
  `tendsto_Phi_iff_CG` (and `tendsto_Phi_iff_SigmaEps`):
  `Φ(T;ε)/T → L ↔ CG_ε(K) → L Δ`, where `CG_ε(K) = K⁻¹ ∑_{k<K} G_ε(k)`.
* **Linearity / positivity / norm.** `Phi_add`, `Phi_smul` (absolute summability from
  `summable_phi`) give linearity of `HasAmplitude`.  `|Φ(T;ε)| ≤ ‖ε‖_∞ Φ(T;1)` gives the
  norm bound `|L| ≤ a_η ‖ε‖_∞`; nonnegativity of the summands gives positivity.
  `phi_one_tendsto` computes the amplitude of `1` as `S.aEta`.
* **`c_0`-perturbation.** Finitely supported twists have amplitude `0`
  (`phi_finite_support_tendsto_zero`); approximating `η ∈ c_0` uniformly by a finitely
  supported twist and using `|Φ(T;η_rest)| ≤ ‖η_rest‖_∞ Φ(T;1)` gives
  `hasAmplitude_of_isC0 : HasAmplitude η 0`, then `hasAmplitude_add_of_isC0`.
* **Ladder-constant twists and properness / non-algebra.** For a bounded profile
  `p : ℕ → ℝ` define `ladderTwist p` to equal `p k` on `E_k` and `0` on the axis.
  `mem_Ek_unique` makes this well defined, `g_ladderTwist` gives `g_O(k) = 2 ζ(6) p(k)`
  and `G_ladderTwist` gives `G(k) = 2 ζ(6) W p(k)`, so
  `ladderTwist_tendsto_iff`:
  `Φ(T; ladderTwist p)/T → L ↔ runMean p → L / a_η`.
  The doubling-block profile `b_k = (−1)^{⌊log₂(k+1)⌋}` (from `twisted_T4.lean`) has
  running means with limsup `1/3` and liminf `−1/3`, so `ladderTwist b ∉ S`; this proves
  `S ≠ ℓ^∞`.  For non-algebra take `p_k = 1 + (−1)^k`, `q_k = 1 + (−1)^k b_k`: both
  running means converge to `1`, while `p_k q_k = 1 + (−1)^k + (−1)^k b_k + b_k` has
  running means oscillating because `(−1)^k` and `(−1)^k b_k` have mean `0`
  (`runMean_aa_tendsto`, `runMean_dd_tendsto`, via `|∑_{k<K} (−1)^{k+j}| ≤ 1` block by
  block) and `b` does not converge.  Hence `ladderTwist p · ladderTwist q ∉ S`.
* **Closedness.** For `f, g : BCF`, `BCF_CG_sub_le` gives
  `|CG_f(K) − CG_g(K)| ≤ 2 ζ(6) W ‖f − g‖`.  If `f ∉ bddS S` then `CG_f` is not
  convergent (by the criterion), hence not Cauchy; choosing the witness `ε > 0` of
  non-Cauchy and the ball of radius `ε / (4(2ζ(6)W+1))` around `f`, every `g` in that
  ball has `CG_g` non-Cauchy, so `g ∉ bddS S`.  This proves `bddS_isClosed`.
* **Meagreness.** `bddS S` is the carrier of a real submodule `bddSSubmodule` of the
  complete space `BCF`.  Properness (`bddS_proper`) plus the submodule structure shows
  `interior (bddS S) = ∅` (`bddS_interior_empty`: from a ball inside `bddS` and a point
  `y ∉ bddS`, `x + t•(y−x)` with small `t` produces `y ∈ bddS`).  Closed plus empty
  interior ⇒ `IsNowhereDense bddS` ⇒ `IsMeagre bddS` (`bddS_isMeagre`).

## What remains unproved

Nothing for T4: every clause of `thm:S` is proved unconditionally in Lean 4 + Mathlib,
with no `sorry` and only the standard axioms.  The only modelling choices are:
`ℓ^∞(ℤ²)` is represented by `BoundedContinuousFunction (ℤ × ℤ) ℝ` (equivalent to all
bounded functions with the sup norm), and `c_0(ℤ²)` is formalised as functions vanishing
at infinity on the discrete lattice `ℤ²`.
