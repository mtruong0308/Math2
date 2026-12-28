# Lean formalisation of Papers A and B — salvage audit (17 December 2026)

The formalisation swarm `smxr9qc71` ran out of budget before any member submitted a
report. Its drafts were re-run by the coordinator: three compiled, four did not
(three compile errors and, in one draft, five `sorry`s). All seven were fixed or
salvaged and copied into `results/lean/`. Each file compiles with `lean <file>.lean`
(exit 0), contains no `sorry` / `admit` / `native_decide`, and its `#print axioms`
lines report only subsets of `[propext, Classical.choice, Quot.sound]`.

| file in `results/lean/` | from | lines | what it formalises (paper item) | not formalised |
|---|---|---:|---|---|
| `PaperA_Core.lean` | `smxr9qc71/m3/PaperA_Core.lean` | 515 | Paper A §2: `QZ = ℝ/ℤ`, `cexp`, `polar`, `IsQuadraticForm`, `IsNonDegenerate`, `IsFiniteMetricGroup`; Gauss sums `gaussSum`, `tau`; `gaussSum_orth`, `tau_orth`, `isQuadraticForm_orth`, `isNonDegenerate_orth`; `sum_cexp_addHom_eq_zero`; unit modulus `gaussSum_mul_star`, `tau_mul_star`, `tau_ne_zero`, `norm_tau`; `zeta8`, `zeta8_pow_eight`, `zeta8_pow_inj`; the phase `HasPhase q c : tau q = zeta8 ^ c.val`, uniqueness, additivity under orthogonal sums, negation | Milgram's theorem `τ(q)^8 = 1` (existence of the phase); block values (Prop. 2.2); isomorphism form of non-degeneracy (`IsNonDegenerate` is injectivity of `x ↦ b(x,·)`) |
| `PaperA_Glueing.lean` | `smxr9qc71/m7/PaperA_Glueing.lean` | 291 | Paper A §3 matrix model: `EvenGram`, `Gq`, `Ginv`, `zq`, `bform`, `qform`; `bform_eq_sum`, `bform_comm`, biadditivity and negation, `qform_add`, `qform_neg`, `zq_Gmul`, `Ginv_mulVec_zq_Gmul`, integrality `bform_Gmul_int`, `qform_Gmul_int` | glueing/overlattice construction and Theorem C3; Milgram congruence `σ(L) ≡ c(A_L,q_L) mod 8`; the explicit checks on `E_8`, `D_16^+`, `E_8 ⊕ E_8` |
| `PaperB_Core.lean` | `smxr9qc71/m1/PaperB_Core.lean` | 488 | Paper B §1: `EvenLattice` (Gram matrix), `bilinZ`, `bilinQ`, `dualLattice`, `intLattice`, `A = L^∨/L`, `classOf`, `qQ`, `qD`, `polarQ`, `polarD`, `discForm`, `polar`; identities `discForm_add`, `discForm_polar_eq`, `polar_add_left/right/symm/neg_left/neg_right` | non-degeneracy of the polar form; `O(L)`, `Q = Aut(A_L,q_L)`, `π : O(L) → Q`, `O#(L) = ker π`, exact sequence (1.1), `PiSurjective`, `Splits`; `-I` and root reflections |
| `PaperB_SectionCounts.lean` | `smxr9qc71/m2/FinalB.lean` | 1006 | Paper B §8, Prop. 8.1(1)–(2) in group-theoretic form: `invCount` and `invCount_eq_sum` (involutions of `S_m`), `prop_8_1_An_values`; `card_sections_prodC2` (sections of `S_m × C_2 → C_2`); signed-permutation model `SignedPerm n`, `oddInvCount`, `oddInvCount_eq_sum`, `oddInvCount_eq_sum_paper`, `prop_8_1_Dn_values` | identification of `O(A_n)`, `O(D_n)` with these models; the remaining items of Prop. 8.1 |
| `PaperB_FiniteMetric.lean` | `smxr9qc71/m5/PaperB_FiniteMetric.lean` | 391 | Paper B §2–§3 abstract core: `QZ`, `polar`, `IsQuadQZ`, `neg_apply`; `negAut`, `IsExpTwo`, `negAut_eq_zero_iff`; `IsQIsometry`, `QAut`, `neg_mem_QAut`, `QAut.neg_ne_zero`; `zmod2_eq_zero_or_one`, `zmod2Hom`, `zmod2x2Hom`; **Prop. 3.1 (abstract)**: `splits_of_C2`; **Prop. 3.2 (abstract)**: `v4_split_iff` | non-degeneracy of `q`; identification of `QAut q` with `Aut(A_L,q_L)` |
| `PaperB_Carry.lean` | `smxr9qc71/m2/PaperB_Carry.lean` | 133 | Paper B §9, Prop. 9.1: `carryEps`, `carry_identity`, `carryEps_eq`; `IsTwoCocycle`, `IsCoboundary`; `carry_comp_coboundary` (the pull-back on `ℕ^k` is a coboundary); `not_coboundary_of_two_mul_eq` (parity obstruction); the rank-2 example `2x ≅ 2y` via `isoMatrix` and `example_d_values` | the Gauss-sum evaluations `c(x)=2`, `c(y)=6` and the minimal ranks; Theorem 9.2 |
| `PaperB_Rank1.lean` | `smxr9qc71/m4/PaperB_Rank1.lean` | 393 | Paper B Thm 5.1 root-set counting: `RootSet n = {x : ZMod n // x^2 = 1}`, `zmod_sq_eq_one_iff_modEq`, `odd_prime_pow_sq_eq_one`, `rootSet_odd_prime_pow_card` (`#RootSet(p^a)=2`), `two_pow_sq_eq_one`, `rootSet_two_pow_card_ge_three` (`#RootSet(2^e)=4` for `e ≥ 3`) | the isometry group `Q` of `⟨N⟩` and its order, the image order of `O(⟨N⟩) = {±1}`, the surjectivity criterion and first failures of Thm 5.1 |

## What the fixes were

- **`PaperA_Core.lean`** (6 compile errors + missing `HasPhase`): `rw [← Fintype.sum_prod_type]` replaced by the explicit `Fintype.sum_prod_type (f := ...)`; `hform.map_zero` added to a `simp`; rewrite order `hstar, tau` fixed; `pow_mul`/`zeta8_pow_eight` rewrite fixed; coercion mismatch in `tau_mul_star` closed with `push_cast`; the missing `HasPhase` definition supplied; and the two phase lemmas `hasPhase_orth`, `hasPhase_neg` (with helper `star_zeta8`) were proved to match the paper's "c is additive … and c(A,-q) = -c(A,q)".
- **`PaperB_Core.lean`** (3 `change` failures): the quotient relation `x ≈ y` is not definitionally `-x + y ∈ L.intSubgroup`; replaced by `QuotientAddGroup.leftRel_apply.mp`; the `discForm`/`polar` well-definedness proofs were rewritten with explicit coercion lemmas and quotient induction.
- **`PaperB_SectionCounts.lean`** (2 errors): `simpa [pow_two]` for `σ^2 = 1` vs `σ * σ = 1`; replaced a `by decide` on a term with a free variable by `by simp`.
- **`PaperB_FiniteMetric.lean`** (21 errors + 5 `sorry`s): fixed `negAut_eq_zero_iff` (rewriting only one occurrence), the orientation of `hQ : Q ≃+ ZMod 2` in `splits_of_C2`, and completed its final case; removed the unfinished `v4_split_iff` (its converse ended in five `sorry`s).
- **`PaperB_Carry.lean`, `PaperB_Rank1.lean`, `PaperA_Glueing.lean`**: compiled unchanged; header docstrings trimmed to what is actually proved and `#print axioms` lines appended.
- **`PaperA_Core.lean`**, **`PaperB_Core.lean`**, **`PaperB_SectionCounts.lean`**: header docstrings likewise state the shortfall explicitly.

## Verification

```
cd results/lean
lean PaperA_Core.lean PaperA_Glueing.lean PaperB_Core.lean PaperB_SectionCounts.lean \
     PaperB_FiniteMetric.lean PaperB_Carry.lean PaperB_Rank1.lean
```

(each run separately; all exit 0). No file contains `sorry`, `admit` or `native_decide`.
All `#print axioms` lines are subsets of `[propext, Classical.choice, Quot.sound]`
(several report only `[propext]` or `[propext, Quot.sound]`).
`results/lean_sweep.txt` was regenerated by `sh results/sweep_lean.sh`.


## Gap-closing pass (17 December 2026, after the salvage)

* **Paper B, Proposition 3.2 (abstract `V₄` splitting criterion): closed.**
  `PaperB.v4_split_iff` was proved and added to `results/lean/PaperB_FiniteMetric.lean`:

  ```
  theorem v4_split_iff {G Q} [AddGroup G] [AddGroup Q]
      (π : G →+ Q) (hQ : Q ≃+ (ZMod 2 × ZMod 2)) (z : G) (hz : z + z = 0)
      (hzc : ∀ g, z + g = g + z) (hzπ : π z ≠ 0) :
      (∃ s : Q →+ G, π.comp s = AddMonoidHom.id Q) ↔
        ∃ h : G, h + h = 0 ∧ π h ≠ 0 ∧ π h ≠ π z
  ```

  Proof: (⇒) a section `s`, and any `u ∈ V₄` different from `0` and `hQ (π z)`,
  give `h = s (hQ.symm u)`; (⇐) `c = hQ (π z)` and `d = hQ (π h)` are distinct
  nonzero elements of `V₄`, so `α = zmod2x2Hom c d : V₄ →+ V₄` is a bijection
  (`α 0 = 0, α (1,0) = c, α (0,1) = d, α (1,1) = c + d` are the four elements),
  and `ψ ∘ α⁻¹ ∘ hQ` with `ψ = zmod2x2Hom z h` is a section.
  `#print axioms PaperB.v4_split_iff` reports
  `[propext, Classical.choice, Quot.sound]`.

* **Paper A, Milgram's phase theorem (`τ(q)^8 = 1`, i.e. `∃ c : ZMod 8, HasPhase q c`):
  not closed.** The Lean file `PaperA_Core.lean` defines `HasPhase` and proves
  uniqueness/additivity/negation of the phase but not its existence. A proof needs
  two ingredients that Mathlib does not contain and that were not formalised:
  1. the classification of finite quadratic modules: primary decomposition
     `(A,q) ≅ ⊥_p (A_p,q_p)` and, for each prime, the diagonalisation over `ℤ/p^k`
     (odd `p`) and the Wall–Durfee blocks `C_r(t), E_r, F_r` (`p = 2`);
  2. the classical evaluations of quadratic Gauss sums of the blocks
     (`τ(C_r(t)) = 2^{r/2} ζ_8^{t+4rε(t)}`, `τ(E_r) = 2^r`, `τ(F_r) = (-1)^r 2^r`,
     `τ(O(p,k,u))` odd-prime cases) — Mathlib's `NumberTheory/GaussSum.lean`
     treats multiplicative Dirichlet-character Gauss sums, not these.
  Until both are formalised the theorem stays an open Lean gap; nothing in
  `PaperA_Core.lean` asserts it.


## Milgram roadmap: WP1 done, WP2 started (17 December 2026)

`results/lean/PaperA_Core.lean` grew from 515 to 678 lines. New, all compiling with
axioms `[propext, Classical.choice, Quot.sound]`:

* **WP1 (complete):** `gaussSum_congr`, `tau_congr`, `hasPhase_congr`,
  `hasPhase_exists_orth`, `tau_pow_eight_orth` — isometry invariance and the
  product rule for `orth`.
* **WP2 (partial):** `polar_primaryComponent_eq_zero` (distinct primary components
  are polar-orthogonal), `isQuadraticForm_primaryComponent` (restriction of the
  form), `tau_isCompl_mul` (two-factor orthogonal direct sum:
  `tau q = tau (q|_H) * tau (q|_K)` when `H ⊔ K = ⊤`, `Disjoint H K` and
  `H ⊥ K`).

Open in WP2 (blocker): `⨆ p, primaryComponent A p = ⊤` and `iSupIndep`, hence
non-degeneracy of the restricted forms and the assembly
`hasPhase_exists_of_primary`; route via
`AddCommGroup.equiv_directSum_zmod_of_finite` or CRT idempotents. See
`results/lean/milgram-roadmap.md` ("Progress").


## Milgram roadmap progress 2: WP2 CRT decomposition, WP3b definition

`results/lean/PaperA_Core.lean` (802 lines) gains:
* `exists_crt_idem`, `kerSmul`, `sup_primaryComponent_kerSmul`,
  `disjoint_primaryComponent_kerSmul`, `polar_eq_zero_of_primaryComponent_kerSmul`
  — the CRT idempotent split `A = A_p ⊕ A[m]` (`p^k * m = |A|`, `Coprime (p^k) m`),
  unblocking WP2 (assembly `hasPhase_exists_of_primary` still open);
* `cyclicForm (p k u) : ZMod (p^k) → QZ`, `x ↦ u x²/p^k` and `cyclicForm_zero`
  — the first definition of WP3b.


## Milgram roadmap progress 3: WP3b helpers

`PaperA_Core.lean` (832 lines) adds `QZ.coe_eq_iff` and `QZ.coe_div_eq_iff`
(equality in `QZ = R/Z` of rationals with a common denominator ↔ `ZMod` congruence).
WP3b (`IsQuadraticForm`/`IsNonDegenerate` for `cyclicForm`, Gauss-sum evaluation,
`G(1,p)^2 = (-1)^{(p-1)/2} p`) is still open — see `milgram-roadmap.md` Progress 3.


## Milgram roadmap progress 4: WP3b polar formula and quadratic form

`PaperA_Core.lean` (947 lines) adds `polar_cyclicForm`
(`polar (cyclicForm p k u) x y = [2u x y / p^k]`) and
`isQuadraticForm_cyclicForm` (`IsQuadraticForm (cyclicForm p k u)` for `p`
prime). Still open: `IsNonDegenerate` for odd `p`, `p ∤ u`, and the Gauss-sum
evaluation / `G(1,p)^2`.


## Milgram roadmap progress 5: WP3b non-degeneracy of `cyclicForm`

`PaperA_Core.lean` (1006 lines) adds `isNonDegenerate_cyclicForm`:
for `p` an odd prime, `p ∤ u`, `0 < k`, the form `cyclicForm p k u` on
`ZMod (p^k)` is non-degenerate. The proof tests the polar form against `1`,
converts `[2u·x.val/p^k] = 0` to `2u·x.val ≡ 0 (mod p^k)` via `QZ.coe_div_eq_iff`,
and uses that `2u` is a unit of `ZMod (p^k)` (coprimality from `p ∤ 2u`).
Still open: Gauss-sum evaluation and `G(1,p)^2 = (-1)^{(p-1)/2} p`.


## Milgram roadmap progress 6: WP3b Gauss-sum evaluation

`PaperA_Core.lean` (1568 lines) adds `cyclicGaussSum` and the evaluation of
the cyclic Gauss sums: `G(u,p^{m+2}) = p G(u,p^m)`, `G(u,p^{2m}) = p^m`,
`G(u,p^{2m+1}) = p^m G(u,p)`, `G(u,p) = (u/p) G(1,p)` (Legendre symbol), and
`G(1,p)^2 = (-1)^{(p-1)/2} p` (`gaussSum_cyclicForm_even/odd/one/one_sq`).
All axioms `[propext, Classical.choice, Quot.sound]`, no `sorry`.


## Milgram roadmap progress 7: WP3b τ-values modulo the Gauss sign

`PaperA_Core.lean` (1730 lines) adds `gaussEps`, `zeta8_sq`, `gaussEps_sq`,
`tau_cyclicForm_eq`, the unconditional `tau_cyclicForm_even : τ(O(p,2m,u)) = 1`,
`tau_cyclicForm_odd_sq`, `hasPhase_cyclicForm_even`, and the odd-`k` statements
`tau_cyclicForm_odd` and `hasPhase_cyclicForm_odd_p3 / _p1_pos / _p1_neg`
conditional on the sign hypothesis `hsign : cyclicGaussSum p 1 1 = gaussEps p * √p`.
All axioms `[propext, Classical.choice, Quot.sound]`, no `sorry`.

## Milgram roadmap progress 8: WP3b sign of the quadratic Gauss sum

`PaperA_Core.lean` (2722 lines) proves the sign of the quadratic Gauss sum
`G(1,p)` by Estermann's elementary finite-sum argument: with
`η = (1-i)(1+i^p)/2` (so `η = 1` for `p ≡ 1 (mod 4)` and `η = -i` for
`p ≡ 3 (mod 4)`) and `H = η·G(1,p)`, one has `H² = p` and `H` real;
`H = Re η + ∑_{n=1}^{p-1} (cos θ_n + sin θ_n)` with `θ_n = π n²/(2p)`.
For `M = ⌊√p⌋` the terms `n ≤ M` are `≥ 1`, and summation by parts bounds
the tail by `csc(π(M+1)/(2p)) < √p`; hence `H = √p` and
`G(1,p) = ε_p √p`. New: `cyclicGaussSum_one_eq_gaussEps_mul_sqrt`,
`cyclicGaussSum_one_eq_sqrt` (`p ≡ 1 (mod 4)`), `cyclicGaussSum_one_eq_I_sqrt`
(`p ≡ 3 (mod 4)`), plus the Estermann helper development (`gamma`, `E`, `eta`,
`theta`, `phi`, `EstA`, `beta`, `B`). The former `hsign` hypothesis is
removed from `tau_cyclicForm_odd` and `hasPhase_cyclicForm_odd_p3 / _p1_pos /
_p1_neg`, which are now unconditional. All axioms
`[propext, Classical.choice, Quot.sound]`, no `sorry`.

## Milgram roadmap progress 9: WP2 assembly `hasPhase_exists_of_primary`

`PaperA_Core.lean` (2966 lines) proves `hasPhase_exists_of_primary`: if every finite metric
group on a `p`-group (`∀ x, ∃ k, p ^ k • x = 0`) has a Gauss-sum phase for every prime `p`
(both `B` and `A` in the same universe `u`), then every finite metric group `(A, q)` does.
Strong induction on `N = Fintype.card A`: base `N = 1` gives phase `0`; the step splits at a
prime `p ∣ N` with `k = N.factorization p`, `m = N / p^k` on
`H = AddCommGroup.primaryComponent A p`, `K = kerSmul A m`, using
`sup_primaryComponent_kerSmul`, `disjoint_primaryComponent_kerSmul`,
`polar_eq_zero_of_primaryComponent_kerSmul`, `tau_isCompl_mul` / `hasPhase_orth` and the
`AddEquiv` `(x,y) ↦ x + y`. Cauchy's theorem (`exists_prime_addOrderOf_dvd_card`) gives
`2 ≤ |H|`, hence `|K| < N`. Helpers: `isQuadraticForm_restrict`,
`isNonDegenerate_restrict_left`, `isNonDegenerate_restrict_right`, `complAddEquiv`,
`hasPhase_exists_of_compl`. All axioms `[propext, Classical.choice, Quot.sound]`, no `sorry`.

## Milgram roadmap progress 10: WP3a odd-prime diagonalisation

`PaperA_Core.lean` (3623 lines) proves `exists_orthogonal_cyclic_decomposition`: for an odd
prime `p`, a finite abelian `p`-group `A` (`hA : ∀ x, ∃ n, p ^ n • x = 0`) and a finite
metric group `(A, q)`, there are `r`, `k : Fin r → ℕ` (`0 < k i`), `u : Fin r → ℤ`
(`¬ (p : ℤ) ∣ u i`) and `e : A ≃+ (∀ i : Fin r, ZMod (p ^ k i))` with
`q x = ∑ i, cyclicForm p (k i) (u i) (e x i)`. Proof: strong induction on `|A|`; maximal
order `p^K`; character duality `polarDual` gives `z` with
`addOrderOf z = addOrderOf (polar q z z) = p^K` (via one of `x₀, y, x₀ + y`); `q z = [u/p^K]`
with `p ∤ u`; the cyclic subgroup `C = ⟨z⟩` is non-degenerate and `A = C ⊔ C^⊥`
(`C^⊥ = ker (polarHom q hq z)`), `|C^⊥| < |A|`; `q|_C = cyclicForm p K u`; induction on
`C^⊥` and `Fin.cons` assembly. All axioms `[propext, Classical.choice, Quot.sound]`, no `sorry`.

## Milgram roadmap progress 11: WP4a 2-adic Wall–Durfee classification

`PaperA_Core.lean` (5494 lines) proves `exists_wallDurfee_decomposition`: every finite metric
2-group `(A, q)` (`hA : ∀ x, ∃ n, 2 ^ n • x = 0`) is isometric to an orthogonal sum of blocks
`C r t` (`ZMod (2^r)`, `[t x² / 2^(r+1)]`, `0 < r`, `t` odd), `E r` (`(ZMod (2^r))²`,
`[p₁ p₂ / 2^r]`) and `F r` (`(ZMod (2^r))²`, `[(p₁² + p₁ p₂ + p₂²) / 2^r]`), `0 < r`.
Proof: strong induction on `|A|`; C-split when `addOrderOf (q x) = 2 * addOrderOf x`
(`split_C_of_full`), otherwise the exponent analysis `exists_full_order_eq_of_no_C` /
`exists_polar_order_eq_of_full_order` produces a binary plane with odd Gram determinant
`4us − v²` (`gram_unique`, `gram_solve`), classified by `binForm_classification` to `E_K` or
`F_K` (`split_EF_subgroup`), then `assemble_decomposition`. All axioms
`[propext, Classical.choice, Quot.sound]`, no `sorry`.

## Milgram roadmap progress 12: WP4b Gauss sums and phases of the 2-adic blocks

`PaperA_Core.lean` (6454 lines) proves the block Gauss sums and phases: with
`eps2 (t : ℤ) : ℕ := if t % 8 = 1 ∨ t % 8 = 7 then 0 else 1`,
`tau (Block2.form (.E r)) = 1`, `tau (Block2.form (.F r)) = (-1)^r`,
`tau (Block2.form (.C r t)) = zeta8 ^ ((t + 4 * r * eps2 t) % 8).toNat` for `r ≥ 1`, `t` odd, and
`HasPhase` for every valid block with phases `((t + 4 * r * eps2 t : ℤ) : ZMod 8)`, `0`,
`4 * (r : ZMod 8)`. Proof: character orthogonality (E), parity-splitting two-step recurrences with
base cases `r = 1, 2` (F, C), strong induction, and the phase conversion. All axioms
`[propext, Classical.choice, Quot.sound]`, no `sorry`.

## Milgram roadmap progress 13: WP5 assembly — `hasPhase_exists`

`PaperA_Core.lean` (6598 lines) proves `hasPhase_exists`: every finite metric group has a
Gauss-sum phase `c : ZMod 8` with `tau q = zeta8 ^ c.val`. Proof: `finOrth` +
`hasPhase_exists_finOrth` (finite orthogonal sums), `hasPhase_exists_of_two` (Wall–Durfee blocks
+ `hasPhase_C_block`/`E`/`F`), `hasPhase_exists_of_odd` (odd-prime cyclic decomposition +
`hasPhase_cyclicForm_*`), then `hasPhase_exists_of_primary`. Corollary `tau_pow_eight :
tau q ^ 8 = 1`. All axioms `[propext, Classical.choice, Quot.sound]`, no `sorry`.

## Milgram roadmap progress 14: Proposition 2.3, the parity law

`PaperA_Core.lean` (7203 lines) defines `rank2 A := finrank (ZMod 2) (A ⧸ 2A)` (the number of
cyclic summands of the 2-primary part) and proves
`parity_law (hq : IsFiniteMetricGroup q) (hc : HasPhase q c) : c.val % 2 = rank2 A % 2`.
Ingredients: `pow_rank2_eq_card`, `rank2_congr`, `rank2_prod`, `rank2_pi`,
`rank2_eq_zero_of_odd_card`, `rank2_zmod_two_pow` (`rank2 (ZMod (2^r)) = 1` for `r ≥ 1`),
block ranks (C = 1, E = F = 2), parity of the block phases (`zmod8_val_odd_of_odd` etc.),
explicit-phase sum `hasPhase_finOrth_phase` and `zmod8_sum_val_parity`; cases
`parity_law_of_two` (Wall–Durfee) and `parity_law_of_odd` (odd-prime cyclic decomposition),
assembled by strong induction on `|A|` over the primary decomposition. All axioms
`[propext, Classical.choice, Quot.sound]`, no `sorry`.

## Milgram roadmap progress 15: F₁/E₁ small forms, block re-couplings, Adams twists

`PaperA_Core.lean` (7541 lines) adds `Isometric` and `IsLagrangian` and proves
`F1_self_neg`, `F1_anisotropic`, `E1_has_lagrangian`, `F1_sq_iso_E1_sq`,
`C13_C25_iso`, `O311_sq_iso_O312_sq`, `twist_C_block`, `twist_C1_sign`,
`twist_E_iso`, `tensor_O311_two`, `tensor_O311_four` — the F₁/E₁ statements of the
(O2) paragraph, the three block re-decompositions of §"Parity, block shifts,
non-injectivity", and the Adams-twist / tensor calculations of §"The Witt group and
its invariants". All axioms `[propext, Classical.choice, Quot.sound]`, no `sorry`.

## Formalisation roadmap and time estimate

A section-by-section roadmap and time estimate for both papers (status snapshot at
commit `c1ce8af`, calibration from the 17 December §2 session, per-section
estimates and risk notes) is in `results/lean/paperAB-formalisation-roadmap.md`.

## Milgram roadmap progress 16: the Witt group W_pt(2) and Adams-twist identities

`PaperA_Core.lean` (9108 lines) now defines the Witt group as the quotient
`W2 := (FMG2 →₀ ℤ) ⧸ W2Sub` of the free abelian group on bundled finite metric
2-groups by the orth/isometry/metabolic relators, the Adams twist
`twistF n hn f` (`q := fun x => n • f.q x`, odd `n`), and `psi : W2 →+ W2` with
`psi_mk : psi n hn (W2.mk f) = W2.mk (twistF n hn f)`. It proves the three
Lagrangian certificates (8u = 0, 2v = 2u, mk(C₂(3)) = 3v) and the identities
`psi_u`, `psi_v`, `psi_k` (ψ_n(v) = n·v, ψ_n(k) = (n − ε(n))·u + k) with the
exact requested types. All axioms `[propext, Classical.choice, Quot.sound]`, no
`sorry`.

## Milgram roadmap progress 17: Paper A §3 starts (matrix model, discriminant form, condensation Gauss sums)

`PaperA_Core.lean` (9904 lines) gains the §3 matrix model over `PaperA.QZ`:
`EvenGram`, `discRel`, `discGroup`, `bform`, `qform`, `discForm`,
`discForm_isFiniteMetricGroup`, `card_discGroup = |det G|`,
`instFintypeDiscGroup`, `exists_hasPhase_discForm`; and the abstract
condensation Gauss-sum identity for isotropic `K ≤ A`:
`gaussSum_eq_sum_perp`, `gaussSum_eq_card_mul_gaussSum_quot`
(`gaussSum q = |K| · gaussSum (K^⊥/K)`), `formPerp_isQuadraticForm`,
`hasPhase_quotPerp_iff` (conditional on `|A| = |K|²·|K^⊥/K|`). All axioms
`[propext, Classical.choice, Quot.sound]`, no `sorry`.

## Milgram roadmap progress 18: real signature (Sylvester inertia)

`PaperA_Core.lean` (10669 lines) gains the real signature layer of Paper A §3:
`realForm G` (v ↦ vᵀGv as a real quadratic form), `realSigPos`/`realSigNeg`/
`realSignature`, radical = ⊥ for det ≠ 0, p+q=n, `σ = n` for positive definite,
additivity `σ(G⊕H) = σ(G)+σ(H)`, congruence invariance
`σ(PᵀGP) = σ(G)` (integer P, det ≠ 0), diagonal formula, and the `EvenGram`
API: `sigPos`, `sigNeg`, `signature`, `signatureMod8`, `neg`, `orth`, `diag`,
`A1pow`, `U2` with `signature_neg`, `signature_orth`, `signature_orth_neg`,
`A1pow_signature`, `signature_U2`. All axioms `[propext, Classical.choice,
Quot.sound]`, no `sorry`. (`EvenGram` is the structure already defined in
Progress 17; the duplicate declaration from the member's file was dropped.)

## Milgram roadmap progress 19: condensation cardinality and C3 on the lattice model

`PaperA_Core.lean` (10994 lines) gains the cardinality of isotropic condensation
in any finite metric group: `card_mul_card_perp : |K|·|K^⊥| = |A|` (character
double sum), `card_eq_sq_mul_card_quotPerp : |A| = |K|²·|K^⊥/K|`,
`perp_perp_eq : (K^⊥)^⊥ = K`, and the unconditional phase invariance
`hasPhase_condForm_iff`. On the lattice model: `overlatSub D K = π⁻¹(K)`,
`overlatSub_isEven`, `relIndex_discRel_overlatSub : π⁻¹(K)/L` has index `|K|`,
`overlatticeForm D hK`, `gaussSum_discForm_eq_card_mul_overlatticeForm`,
`hasPhase_overlatticeForm_iff`. All axioms `[propext, Classical.choice,
Quot.sound]`, no `sorry`.

## Milgram roadmap progress 20: monoidality, negation, W_pt(2) classes of rank-one lattices

`PaperA_Core.lean` (11801 lines) gains, from the swarm's d3 member: the
discriminant-form functorial identities `isometric_disc_neg` and
`isometric_disc_orth`, the packaging `EvenGram.toFMG2` with
`W2.mk_toFMG2_orth/neg/congr/eq_zero_of_det_one/eq_zero_of_lagrangian`, the
`Isometric` refl/symm/trans API, and the rank-one lattices `gramPow2 r` with
`isometric_disc_gramPow2 : discForm (2^r) ≅ C_r(1)`, `W2.mk_gramPow2_eq`, and
`W2.mk_gramPow2_one`/`_two`/`_orth_neg_eq_k` realising `u = [A₁]`, `v = [4]`
and `k = v − u = [(4) ⊕ −(2)]`. All axioms
`[propext, Classical.choice, Quot.sound]`, no `sorry`.

## Milgram roadmap progress 21: Theorem C3 in dual coordinates

`PaperA_Core.lean` (12389 lines) gains the d2 member's dual-coordinate Theorem C3:
`Hperp D H = {v | ∀ w ∈ H, b(v,w) ∈ ℤ}`, `IsEvenOverlattice D H`,
`overlatticeForm D H hHeven` on `H^⊥/H`; for `H = preimageSubgroup D K = π⁻¹(K)`:
`preimageSubgroup_isEven`, `Hperp_preimage_eq_comap : H^⊥ = π⁻¹(K^⊥)`,
`overlatticeEquiv : H^⊥/H ≃+ K^⊥/K` with `isometric_overlatticeForm_condForm`
(the isometry), `relIndex_discRel_eq_card_imageSubgroup : [H:L] = |H/L|`,
`gaussSum_discForm_eq_card_mul_overlatticeForm` and
`gaussSum_discForm_eq_relIndex_mul_gaussSum_overlatticeForm`,
`tau_formPerp_eq`/`tau_overlatticeForm_eq`, `hasPhase_overlatticeForm_iff`,
`isFiniteMetricGroup_overlatticeForm`, bundled `condensation_C3`, and the converse
`condensation_C3_converse`. A class `IsIso q K` wraps `IsIsotropic q K` so instance
search can find the Fintype instance on the overlattice quotient. All axioms
`[propext, Classical.choice, Quot.sound]`, no `sorry`.

## Milgram roadmap progress 22: independent verification block (M7Check)

`PaperA_Core.lean` (13028 lines) appends the d5 member's verification block in
`namespace PaperA.M7Check`: `qA0` (order-12 form `(x²+y²)/4 + 2z²/3`),
`hasPhase_A0 : HasPhase qA0 0`, `isFiniteMetricGroup_qA0`, `card_A0 = 12`,
`A0_two_primary_class : W2.mk (C₁(1)²) = u + u`, `4·(2u) = 0`;
matrix identities `qq_add_Gmul_int`, `bq_add_Gmul_left/right_int`,
`even_diag_of_qq_Gmul_int`, `polar_zero_iff_mem_range`; determinant certificates
`gramE8_det = 1`, `gramD16plus_det = 1`; adversarial `gramNonEven`. The companion
Python suite (`.ultramath/smxrvpqvr/m7/verify_matrix.py`, 1,082,628 exact checks)
was re-run and reports 0 failures. All axioms `[propext, Classical.choice,
Quot.sound]`, no `sorry`.

## Milgram roadmap progress 23: Milgram congruence for explicit even lattices

`PaperA_Core.lean` (13707 lines) gains the d4 member's Milgram evaluations:
`milgram_A1pow` (all `r`, via `isometric_disc_A1pow` to `finOrth` of `Cform 1 1`),
`milgram_A2` (`A₂ = [[2,-1],[-1,2]]`, `isometric_disc_A2` to `cyclicForm 3 1 1`),
`milgram_E8` (Cartan matrix, integer `LDLᵀ` certificate `216000•E₈ = E8L·diag·E8Lᵀ`),
`milgram_D16Plus` (explicit even unimodular rank-16 matrix, det 1 by `norm_det`,
certificate `216•G = D16L·diag·D16Lᵀ`), `milgram_E8_orth_E8`, and
`milgram_posDef_unimodular` (positive definite unimodular of rank `n % 8 = 0` has
phase `signatureMod8`); generic `realForm_posDef_of_integer_ldl_certificate`,
`hasPhase_discForm_of_det_natAbs_one`, `hasPhase_discForm_orth`. All axioms
`[propext, Classical.choice, Quot.sound]`, no `sorry`. The general Milgram congruence
and Theorem C1 existence are not proved.

## Milgram roadmap progress 24: ℚ/ℤ ↔ QZ bridge and Theorem C3 over ℚⁿ

`PaperA_Core.lean` (15219 lines) gains the d7 member's block: the bridge
`RatQZ = ℚ ⧸ zmultiples 1` → `QZ` via injective `ratToQZ` with torsion range, the
unique rational lift `ratLift` of a QZ-form on a finite group (with a mirror rational
API and transport lemmas `hasPhase_push_iff`, `isFiniteMetricGroup_push_iff`,
`gaussSum_pushRat`, `tau_pushRat`, `hasPhaseRat_exists/unique/orth/congr`), coherence
`pushRat_discFormRat : pushRat (discFormRat D) = discForm D` and
`hasPhaseRat_discFormRat_iff`; and Theorem C3 over `V = ℚⁿ`: `latSub D H = G⁻¹(zq '' H)`,
`dualOf`, `Hdual`, `Kpre`, `Kimg`, `dualOf_latSub_Kpre : (π⁻¹K)∨ = π⁻¹(K^⊥)`,
`latSub_Kpre_even_iff_isotropic`, `relIndex_latSub_Kpre : [M:L] = |K|`,
`even_intermediate_iff` (converse), `quotPerpEquiv`, `isometric_formPerp_qDualQuot`,
`condensation_C3_lattice`, plus compatibility `Kpre_eq_overlatSub`,
`relIndex_latSub_overlatSub`, `isometric_overlatticeForm_qDualQuotH`. The direction's
literal request of an isomorphism `QZ ≃+ ℚ/ℤ` is impossible (uncountable vs countable);
the torsion-subgroup/ratLift formulation is the correct substitute. All 24 checked
theorems report axioms `[propext, Classical.choice, Quot.sound]`, no `sorry`.

## Milgram roadmap progress 25: primary decomposition, Proposition N, block realisations

`PaperA_Core.lean` (16839 lines) appends the block recovered from the d6 member's
working files (it never submitted before its run ended): `PFMG`,
`exists_primary_PFMG_decomposition`, `phase_eq_sum_primary`, `phase_orth`,
`phase_neg`; `isNonDegenerate_E_block`, `isNonDegenerate_F_block`,
`isFiniteMetricGroup_E_block`, `isFiniteMetricGroup_F_block`; Proposition N:
`A0`, `qA0`, `hasPhase_qA0 : HasPhase qA0 0`, `tau_qA0 : tau qA0 = 1`,
`card_A0 = 12`, `not_exists_lagrangian_qA0`, `DE6` with
`isometric_disc_DE6 : discForm DE6 ≅ cyclicForm 3 1 2`, `DE6A1sq`,
`isometric_qA0_discForm_DE6A1sq`, `exists_even_lattice_realizing_A0`,
`exists_positive_definite_gram_realizing_A0`; block realisations `DE r` with
`isometric_disc_DE`, `exists_even_lattice_realizing_E_block`,
`exists_even_lattice_realizing_C_block_ONE`. All 22 checked axioms
`[propext, Classical.choice, Quot.sound]`, no `sorry`.

## Milgram roadmap progress 26: diagonal decomposition and Milgram for ±2^r diagonals

`PaperA_Core.lean` (17180 lines) gains the coordinator block: `rankOne w hw hne`
(Gram matrix `(w)`), `rankOne_qform`, `diag_Ginv`, `diag_qform`, the additive
equivalence `diagEquiv : discGroup (diag w) ≃+ ∀ i, discGroup (rankOne (w i))`, and
`isometric_disc_diag : Isometric (discForm (diag w)) (finOrth (fun i => discForm (rankOne (w i))))`.
Milgram special cases: `hasPhase_discForm_gramPow2` (phase 1),
`milgram_gramPow2 : HasPhase (discForm (gramPow2 r hr)) (gramPow2 r hr).signatureMod8`,
`hasPhase_rankOne_two_pow` (rank-one `⟨±2^r⟩` has phase `±1`), and
`milgram_diag_two_pow` (diagonal even lattices with entries `±2^{r_i}`). All axioms
`[propext, Classical.choice, Quot.sound]`, no `sorry`.

## Lean formalisation progress: Paper A §7 quotient forms (`PaperA_QuotientForms.lean`)

New self-contained file `results/lean/PaperA_QuotientForms.lean` (1362 lines; Mathlib only;
compiles exit 0; no `sorry`; axioms ⊆ `[propext, Classical.choice, Quot.sound]`) from
swarm `smxs9oem4` m5 (direction d9). It formalises Paper A §7 Theorem "Quotient forms"
(`thm:quot`): `twoTorsion A k = A[2^k]`, `tau2pow k q = τ_{2^k}(q)`, the vanishing
criterion `tau2pow_ne_zero_iff`, the descended non-degenerate form `quotForm` on
`A ⧸ A[2^k]` (`quotForm_mk`, `isQuadraticForm_quotForm`, `isNonDegenerate_quotForm`,
`isFiniteMetricGroup_quotForm`), the fibre identity `tau2pow_eq_card_mul_sqrt_mul_tau`
(`τ_{2^k}(q) = |A[2^k]| √|Ã_k| τ(q̃_k)`), the phase equivalence
`hasPhase_quotForm_iff_tau2pow` (`c(Ã_k,q̃_k)=σ_k`), functoriality under
isometries/anti-isometries (`isometric_quotForm_of_isometric`,
`isometric_quotForm_of_anti_isometric`), monoidality (`isometric_quotForm_orth`,
`tau2pow_orth`, `tau2pow_orth_ne_zero_iff`), the `k=0` case (`hasPhase_quotForm_zero`,
`σ_0=c`) and the block formula `tau2pow_Cform_eq_zero` (`σ_r(C_r(t))=∞`).
Not formalised there: Milgram phase existence (in `PaperA_Core.hasPhase_exists`), the
lattice-realisation sentence, the remaining block formulas, and the graded-family
obstructions/census.

## Lean formalisation progress: Paper A §5 obstructions and §4 length bound (`PaperA_Obstructions.lean`)

New self-contained file `results/lean/PaperA_Obstructions.lean` (2531 lines; Mathlib only;
compiles exit 0; no `sorry`; 39 `#print axioms` lines all `[propext, Classical.choice,
Quot.sound]`) from swarm `smxs9oem4` m1 (direction d6): Theorem O1
(`O1_no_additive_integer_lift`, with `x=(ℤ/3,x²/3)`, `y=(ℤ/3,2x²/3)`, `c=2,6`,
`x⊕x≅y⊕y` via `[[1,1],[1,-1]]`); Proposition O2(3) unconditional
(`isometric_neg_iff_anti_isometry`, `O2_phase_two_mul_eq_zero`, `O2_phase_eq_zero_or_four`,
`O2_no_anti_isometry_of_phase`); O2(2) conditional on the Milgram congruence
(`O2_signature_mod8_eq_four`, `O2_not_isometric_neg`, `O2_no_anti_isometry_V`) and
real-quadratic balance lemmas; minimal `c=4` examples `qF1`, `q31` (anti-isometries of
orders 4, 8), `q24`; Lemma bdsign arithmetic parity `bdsign_active_boundary`; Theorem
sigspec(2) `ell_le_of_isometric` (rank ≥ `ℓ(A)`). Not formalised: lattice form of O1,
O2(1), unconditional O2(2), Nikulin boundary bits and `s_min`, sigspec(1),(3), census.

## Lean formalisation progress: Paper B §1 and lattice forms of Props. 3.1–3.2 (`PaperB_Setup.lean`)

New self-contained file `results/lean/PaperB_Setup.lean` (1940 lines; Mathlib only; compiles
exit 0; no `sorry`; axioms ⊆ `[propext, Classical.choice, Quot.sound]`) from swarm
`smxs9oem4` m3 (direction d2). Merges `PaperB_Core.lean` + `PaperB_FiniteMetric.lean` and
adds: non-degeneracy of `polar` on `A_L` and finiteness; `OL L` with matrix model
(`mem_OL_iff`, `exists_OL_of_matrix`); `discAut`, `pi : OL L →+ QAut`, `Osh = ker`,
`PiSurjective`, `Splits`, `exact_sequence_1_1`, `splits_implies_piSurjective`; `negI` and
`pi_negI_eq_zero_iff` (trivial iff exponent 2), `pi_negI_eq_unique_of_C2`; reflections
`refl` with `pi_refl_eq_zero` and `rootReflSubgroup_le_Osh`; lattice forms of Prop. 3.1
(`splits_of_C2_lattice_with_negI`, `prop_3_1_lattice`, `splits_of_C2_lattice`) and
Prop. 3.2 (`negI_add_square`, `v4_split_iff_lattice`, `prop_3_2_lattice`). Not formalised:
Lemma 1.1 (H¹), Prop. 2.1 full-root criterion, `|A_L|=|det G|`, `GL_n` packaging,
unconditional `O(L)/O_#(L) ≃+ Q`, remarks after Prop. 3.2, Paper B §3–9.

## Lean formalisation progress: Paper B §8 Proposition 8.1 (`PaperB_SectionCountsExt.lean`)

New self-contained file `results/lean/PaperB_SectionCountsExt.lean` (3200 lines; Mathlib
only; compiles exit 0; no `sorry`; axioms exactly `[propext, Classical.choice, Quot.sound]`)
from swarm `smxs9oem4` m6 (direction d5). Extends `PaperB_SectionCounts.lean` with
Prop. 8.1(2) at the signed-permutation model: `signedPerm_conj_iff`,
`oddInvClassCount_eq_C` ($C(n)=h(h+1)/2$ or $(h+1)(h+2)/2$), `oddInvClassCount_even/odd`,
`prop_8_1_Dn_class_values`, `card_sections_prodSign`; Prop. 8.1(4):
`Wreath H r`, `invFib_card`, `wreath_invCount`, `wreath_conj_iff`,
`invClassCountH_eq_card`, `wreath_invClassCount`, `prop_8_1_E8_values` (I_1..I_3,
c_1..c_4 under |H|=696729600, I_1=199952, c_1=10); Prop. 8.1(3) abstract reductions
`card_sections_of_subsingleton_Q`, `card_sections_prodC2_group`. Not formalised: the
root-lattice identifications $O(A_n), O(D_n), O(E_6), O(L_0\oplus E_8^r)$ and the
$W(E_8)$ input counts; the $D_{12}:0$ clause.

## Lean formalisation progress: Paper A §9 Theorem q5crit (`PaperA_Q5Crit.lean`)

New self-contained file `results/lean/PaperA_Q5Crit.lean` (545 lines; Mathlib only; compiles exit 0; no `sorry`; all 10 `#print axioms` lines `[propext, Classical.choice, Quot.sound]`) from swarm `smxsds0w8` m4 (direction d10). Formalises Paper A §9 Theorem `thm:q5crit` (criterion for extension of anti-isometries): `IsAntiIsometry`, `IsReal`, `IsNonDegenerateOn`, `orthCompl`; orthogonal splitting `sup_orthCompl`, `disjoint_orthCompl`, `orthSplitEquiv`, `q_orthSplitEquiv`; `q5crit_extend_iff_real` ((i) ↔ (ii)), `q5crit_all_iff_real` ((ii) ↔ (iii), assuming an anti-isometry of B), `q5crit` (three-way conjunction), `q5crit_independent`, `q5crit_real_iff`, `q5crit_characteristic`. Not formalised: the closing remark "The criterion is prime-by-prime on Sylow components".

## Lean formalisation progress: Paper A §6 carry defect (`PaperA_CarryDefect.lean`)

New self-contained file `results/lean/PaperA_CarryDefect.lean` (1076 lines; Mathlib only; compiles exit 0; no `sorry`; axioms ⊆ `[propext, Classical.choice, Quot.sound]`) from swarm `smxsds0w8` m5 (direction d6). For a commutative monoid `M` with `c : M →+ ZMod 8`: Thm 6.1(1) `carry_cocycle` (+ `defect_symm`, normalisation, `defect3_spec`); Thm 6.1(3) `defect_eq_delta_neg_qphase_sub_pullback`, `defect_sub_defect_eq_delta`, `carryClass_coboundary_iff`, `carryClass_generates`; Thm 6.1(4) `defect_coboundary_iff_additive_lift`, `defect_not_coboundary_of_no_additive_lift`, `defect_k_coboundary_iff_additive_lift`, `defect_k_not_coboundary_of_odd`; Thm 6.1(2) conditional `defect_bounds_of_smin_bounds`, `defect_mem_of_smin_bounds_of_additive_length`; Thm 6.2 formulas `tauFormula_residue/floor/ceil`, `tauFormula_residue_c0/c0'`, `deltaFormula_eq`, `sminFormula_eq_cHat_add_eight_tau`, `qphase_sminFormula`; monoid caveat `nat_surjective_carry_pullback_coboundary`. Not formalised: s_min existence/values, "all three values occur", Thm 6.1(5), exact order of [d_s] on the actual isometry monoid, Thm 6.2 (i),(ii),(iv),(v).

## Lean formalisation progress: Paper B §5 Theorem 5.5 first clause (`PaperB_Thm55.lean`)

New self-contained file `results/lean/PaperB_Thm55.lean` (2587 lines; Mathlib only; compiles exit 0; no `sorry`; axioms ⊆ `[propext, Classical.choice, Quot.sound]`) from swarm `smxsdpy1c` m8 (direction d3). Formalises the first clause of Paper B Thm 5.5 (`thm:rank2ns`): for rank-2 indefinite `L` (`L.n = 2`, `L.G.det < 0`) with `L.PiSurjective` and `L.Splits`, `Q = PaperB.QAut L.discForm ∈ {1, C_2, V_4}` (`thm_5_5_first_clause`), quantitatively `Nat.card Q ≤ 4 ∧ ∀ q, q+q = 0` (`thm_5_5_first_clause_card_exp`), hence `4 < Nat.card Q ⇒ ¬ L.Splits` (`thm_5_5_non_split_of_card_gt_four`). Geometric core: `OH_classify`, `OH_finite_subgroup`, `exists_hyperbolic`, `exists_embedding_OH`, `finite_subgroup_OL`, `three_cases_of_card_le_four_exp_two`. Not formalised: the second part of Thm 5.5 (matrices G_1–G_4 and enumeration counts).

## Lean formalisation progress: Paper B §5 Theorem 5.1 complete (`PaperB_Rank1_Full.lean`)

New self-contained file `results/lean/PaperB_Rank1_Full.lean` (1903 lines; Mathlib only; compiles exit 0; no `sorry`; all 26 `#print axioms` lines `[propext, Classical.choice, Quot.sound]`) from swarm `smxsdpy1c` m7 (direction d4). Completes Theorem 5.1: `discEquiv`/`qL_eq_qN_discEquiv` (A_L ≅ ℤ/N, q=x²/2N), `QUnits`/`QAutEquivQUnits` (Q = {u : u²≡1 mod 2N}), `OL_eq_zero_or_negI`/`OL_card` (O(⟨N⟩)={±1}), `range_piRank1_ncard` (image order 1 for N=2, 2 for N>2), `rank1_Q_card` (|Q| = 2^{ω(r)} or 2^{ω(r)+1} for N=2^a r), `rank1_pi_surjective_iff`/`rank1_pi_surjective_iff_card`/`rank1_section_unique`, `rank1_first_failures`/`rank1_first_failures_index`/`rank1_surjective_of_lt_twelve`. No clause omitted.

## Lean formalisation progress: Paper A §9 Theorem q5witt (`PaperA_Q5Witt.lean`)

New self-contained file `results/lean/PaperA_Q5Witt.lean` (1337 lines; Mathlib only; compiles exit 0; no `sorry`; all 14 `#print axioms` lines `[propext, Classical.choice, Quot.sound]`) from swarm `smxsds0w8` m3 (direction d9). Formalises Paper A §9 `thm:q5witt`: `B2_real`; `qC` fibre counts `N_C_three` (3/16: 2), `N_C_thirteen` (13/16: 0), `C_chiral`; `isLagrangian_L` (metabolic), `hasPhase_qC_zero`; `C'_iso_neg_C`; explicit generator map `Tfun_e1..e4`, `Teq_isometry`, `q5witt_isometry`; `C_not_iso_C'`; bundled `q5witt`; ambient non-extension `no_ambient_isometry_Bsub_Bimg`. All clauses covered.

## Lean formalisation progress: Paper A §§4–5 and O1 lattice form (`PaperA_Section45.lean`)

New self-contained file `results/lean/PaperA_Section45.lean` (5341 lines; Mathlib only; compiles exit 0; no `sorry`; all 92 `#print axioms` lines `[propext, Classical.choice, Quot.sound]`) from swarm `smxsdpy1c` m1 (direction d7). Adds to the `PaperA_Obstructions.lean` material: `O1_lattice_form` (A_2^2 ≅ E_6^2, ranks 4/12, det 9, phase 4), O2(3), conditional O2(2), minimal c=4 examples (`qF1`/`D4_realises_F1`, `q31`, `q24`), `anti_isometry_iff_realSignature_eq_zero`, `bdsign_active_boundary`, `ell_le_of_isometric`, `sMin_Cform_one`, `sMin_O311`, `isometric_C13_C25_C11_C23`, `isometric_F1sq_E1sq`, `O311_sq_iso_O312_sq`. Not formalised: unconditional O2(2), O2(1), sigspec(1)/(3), full s_min, Nikulin bits, census. (The member's side remark about the §7 matrix [[2,3],[3,6]] is incorrect: the matrix is printed mod 8 and is an isometry since 5·MᵀM ≡ [[1,8],[8,1]] mod 16 and vᵀ[[0,8],[8,0]]v = 16v₁v₂ ≡ 0 mod 16.)

## Lean formalisation progress: Paper B §9 Proposition 9.1 (`PaperB_CarryExt.lean`)

New self-contained file `results/lean/PaperB_CarryExt.lean` (3340 lines; Mathlib only; compiles exit 0; no `sorry`; axioms ⊆ `[propext, Classical.choice, Quot.sound]`) from swarm `smxsdpy1c` m5 (direction d2). Formalises Prop 9.1 (`prop:carryfree`): `carryEps`/`carry_identity`/`IsTwoCocycle`/`IsCoboundary`/`carry_comp_coboundary`/`not_coboundary_of_two_mul_eq`; `hasPhase_cyclicForm_three_one` (c(x)=2), `hasPhase_cyclicForm_three_two` (c(y)=6); lattice model with `A2`, `DE6`, `B4`; `isMinimalRank_cyclicForm_three_one/two` (s_min 2, 6), `isMinimalRank_orth_three_one/two` (s_min 4, 4) with lower-bound lemmas; `O311_sq_iso_O312_sq`; `prop_9_1_counterexample`. Not formalised: Theorem 9.2, H²(M,ℤ) construction, d bundled on M.

## Lean formalisation progress: Paper A §3 Proposition N final clauses (`PaperA_PropN.lean`)

New self-contained file `results/lean/PaperA_PropN.lean` (1078 lines; Mathlib only; compiles exit 0; no `sorry`; all 12 `#print axioms` lines `[propext, Classical.choice, Quot.sound]`) from swarm `smxseul38` m8 (direction d13). Formalises the final clauses of Prop N: `IsLagrangian`, `Metabolic`, `card_eq_sq_of_lagrangian`, `gaussSum_eq_card_of_lagrangian`, `hasPhase_zero_of_lagrangian`/`hasPhase_zero_of_metabolic`/`tau_eq_one_of_metabolic`; and the order-12 form A0: `isFiniteMetricGroup_qA0`, `card_A0`=12, `gaussSum_qA0`=2√3, `tau_qA0`=1, `hasPhase_qA0`, `not_metabolic_qA0`, `exists_nonmetabolic_phase_zero`. Not formalised: order-4 Witt class, A1²⊕E6 realisation, |W_pt|>8.

## Lean formalisation progress: Paper A §9 Theorem q5lagr (`PaperA_Q5Lagr.lean`)

New self-contained file `results/lean/PaperA_Q5Lagr.lean` (1127 lines; Mathlib only; compiles exit 0; no `sorry`; all 10 `#print axioms` lines `[propext, Classical.choice, Quot.sound]`) from swarm `smxsds0w8` m7 (direction d8). Formalises Paper A §9 `thm:q5lagr`: `q5lagr_criterion` (extension criterion via `t : L^* → L` satisfying the two displayed equations with `σ̄ = −φ^{-*}`), `q5lagr_cyclic_odd` (cyclic odd groups: multiplier `a` extends iff `m ∣ a²+1`), `q5lagr_cyclic_odd_identity` (identity iff `m=1`), with `cycForm`, `polar_cycForm`, `isFiniteMetricGroup_cycForm`, `isAntiIsometry_iff_sq_neg_one`, `extends_iff_dvd`, `exists_lift_sq_neg_one`. Not formalised: minimality clause (order 16, |Aut(E_2)|=96, |Anti(E_2)|=4, non-characteristic example).

## Lean formalisation progress: Paper A §7 block formulas and obstructions (`PaperA_HigherBlocks.lean`)

New self-contained file `results/lean/PaperA_HigherBlocks.lean` (8501 lines; Mathlib only; compiles exit 0; no `sorry`; axioms ⊆ `[propext, Classical.choice, Quot.sound]`) from swarm `smxsdpy1c` m6 (direction d8). Proves the §7 block formulas for C_r(t), E_r, F_r, O(p,k,u) (`hasSigma_Cform`, `tau2pow_Cform_eq_zero'`, `hasSigma_Cform_gt`, `hasPhase_Cform`, `hasSigma_Eform(_ge)`, `hasPhase_Eform`, `hasSigma_Fform(_ge)`, `hasPhase_Fform`, `hasSigma_cyclicForm_even`, `_odd_p3`, `_odd_p1_pos`, `_odd_p1_neg`) and obstructions items 1, 3, 4 (`obstruction_infinite_values`, `obstruction_anti_isometry_F2`, `obstruction_additivity_odd/two`, `no_anti_isometry_integer_signature`). Not formalised: lattice realisation, condensation items 2–3, order-12 class, census.

## Lean formalisation progress: Paper B Theorems 5.4 and 5.3 (`PaperB_Thm54.lean`)

New self-contained file `results/lean/PaperB_Thm54.lean` (4196 lines; Mathlib only; compiles exit 0; no `sorry`; all 24 `#print axioms` lines `[propext, Classical.choice, Quot.sound]`) from swarm `smxsdpy1c` m2 (direction d1). Formalises `thm:mU` and `thm:ppu`: `discForm_isometric_qH`, `card_QH` (2^{ω(m)}φ(m)), `OL_LmU_classify`/`card_OL_LmU` (O(mU)={±I,±swap}), `card_range_piH_eq` (1/2/4), `piH_surjective_iff` (m∈{1,2,3,4}), `index_range_piH(_zpow)` (2^{ω(m)−2}φ(m)), `section_class_counts` (1/2/1/1 with trivial conjugation); `thm_5_3`: |Q|=2(p−1), image 2/4, sections 2/1/0 for p=2/3/≥5.

## Lean formalisation progress: Paper A §9 q5lagr with E_2 example (`PaperA_Q5LagrExt.lean`)

New self-contained file `results/lean/PaperA_Q5LagrExt.lean` (1580 lines; Mathlib only; compiles exit 0; no `sorry`; axioms ⊆ `[propext, Classical.choice, Quot.sound]`) from swarm `smxseul38` m6 (direction d1). Independently formalises `thm:q5lagr` (`q5lagr_criterion`, `q5lagr_cyclic_odd`, `q5lagr_cyclic_odd_identity`) — core clauses already in `PaperA_Q5Lagr.lean` — and adds the E_2 order-16 clause: `antiE2_exactly_four`, `restrictL0_image`, `q5lagr_E2_failure`. Discrepancy flagged: paper's |Aut(E_2)|=96 is |GL_2(Z/4)|; metric isometry group has order 4 (brute-force confirmed |Aut|=4, |Anti|=4, restriction image 2). Not formalised: minimality at orders 4/9, (Z/2)^4 example, root count, q5min/q5lat.

## Lean formalisation progress: Paper A §7 exact Gauss sums and order-12 obstruction (`PaperA_HigherBlocksExt.lean`)

New self-contained file `results/lean/PaperA_HigherBlocksExt.lean` (3591 lines; Mathlib only; compiles exit 0; no `sorry`; axioms ⊆ `[propext, Classical.choice, Quot.sound]`) from swarm `smxsds0w8` m1 (direction d4). Extends `PaperA_QuotientForms.lean` with exact $\tau_{2^k}$ values for $C_r(t), E_r, F_r$ (`tau2pow_Cform_lt/gt`, `tau2pow_Eform`, `tau2pow_Fform_le/gt`), the $O(p,k,u)$ reduction `tau2pow_Oform`, obstructions items 1, 3, 4 and the new item 5 (order-12 class `qA0 = C1(1)⊕C1(1)⊕O(3,1,2)`: `tau2pow_zero_qA0` = 2√3, `tau2pow_one_qA0` = 0, `tau2pow_qA0_even/odd`, phases 0, 6, 2, `normSq_tau2pow_zero_qA0` = 12, `normSq_tau2pow_qA0_ge_two` = 48). Not formalised: lattice realisation, condensation, odd-prime final phases, order-16 minimality, census. (The member's remark that the paper's matrix [[2,3],[3,6]] is not a quadratic isometry is incorrect — see Progress 36.)

## Lean formalisation progress: Paper A §6 Theorem 6.2(ii),(v) (`PaperA_CarryExt.lean`)

New self-contained file `results/lean/PaperA_CarryExt.lean` (1450 lines; Mathlib only; compiles exit 0; no `sorry`; all 8 `#print axioms` lines `[propext, Classical.choice, Quot.sound]`) from swarm `smxshmrg2` m6 (direction d7). Proves `hasPhase_C1pow` (c(C_1(1)^{⊕n}) = n mod 8), `isometric_disc_diag2`, `rank2_discGroup_le`, `sMin_C1pow` (s_min = n), `tau_C1pow` (τ = ⌊(n−1)/8⌋), `theorem62_v_unbounded` (Thm 6.2(v)) and `theorem62_ii` (C_1(1)^{⊕8/16}: rank₂ 8/16, c=0, τ=0/1; ε⁺_ℓ not formalised). Not formalised: 6.2(i),(iv), 6.1(2),(5), exact order.

## Lean formalisation progress: Paper B §1 gaps (`PaperB_Section123Gaps.lean`)

New self-contained file `results/lean/PaperB_Section123Gaps.lean` (2984 lines; Mathlib only; compiles exit 0; no `sorry`; axioms ⊆ `[propext, Classical.choice, Quot.sound]`) from swarm `smxshmx3y` m8 (direction d2). Adds `card_A_eq_det_natAbs` (|A_L| = |det G|), `OLMatrixEquiv`/`OLMatrixEquivGL`/`det_autMatrix_eq_one_or_neg_one`, `quotientOshEquivRange`/`quotientOshEquivQ`, and Lemma 1.1 group-level: `sectionEquivCocycle`, `sectionsModNConjEquivH1`, `sectionGConj_iff_H1Orbit`, trivial-action corollary, `sectionsEquivInvolutions`, `conj_equiv_of_C2`/`sectionGConj_iff_sectionNConj_of_C2`. Not formalised: Prop 2.1 full-root criterion, remarks after Prop 3.2.


## Lean formalisation progress: Paper B Theorem e8idx4, isometry of the two A_7 orbits (`PaperB_E8Idx4.lean`)

New self-contained file `results/lean/PaperB_E8Idx4.lean` (478 lines; Mathlib only; compiles exit 0; no `sorry`; all 17 `#print axioms` lines `[propext, Classical.choice, Quot.sound]`) from swarm `smxshmx3y` m1 (direction d9). Formalises the isometry clause of Theorem `thm:e8idx4` (index-4 sublattices of $E_8$): explicit integral matrices `BasisV4_167`, `BasisC4_22` (determinant 4; Gram matrices `GramV4_167`, `GramC4_22` = B·E8Gram·Bᵀ of determinant 16) and `Qiso`/`QisoInv` with `Qiso * QisoInv = 1`, `QisoInv * Qiso = 1`, `Qiso * GramV4_167 * Qisoᵀ = GramC4_22`; `rowSpanV4_iff`, `rowSpanC4_iff`, `mem_V4Subgroup_iff`, `mem_C4Subgroup_iff`; `a7Equiv`, `a7Equiv_isometry`, `V4_C4_isometric : IsometricSublattices V4Subgroup C4Subgroup`. Not formalised: the orbit enumeration (11 orbits, 10 classes, orbit sizes), root systems/root counts, |O(L)|, Q, section counts, non-surjectivity of V_4[1,2,3], positivity/unimodularity of E8Gram.


## Lean formalisation progress: Paper A §4–§5 extension (`PaperA_Section45Ext.lean`)

New self-contained file `results/lean/PaperA_Section45Ext.lean` (6114 lines; Mathlib only; compiles exit 0; no `sorry`; 136 axiom dependency lines ⊆ `[propext, Classical.choice, Quot.sound]`, 10 defs with no axioms) from swarm `smxshmrg2` m2 (direction d3). Base = verbatim `PaperA_Section45.lean` plus: arithmetic `rZero`, `sMinF`, `sIndefF`, `sMinF_eight_add`, `sIndefF_eight_add`, `gap_eq_cases`/`gap_mem` (gap ∈ {−2,0,2,4,6}), `bdsign_mod_four`; `MilgramAll`, `smin_lower_bound_rZero_of_milgram`, `smin_lower_bound_boundary_of_milgram`, `epsPD`, `theorem_smin` (from `MilgramAll` + `NikulinPD`); `Realised`, `epsBoundary`, `NikulinCriterion`, `sigspec_1..3`, `sigspec_3_sign`; O2(2) modulo `MilgramAll` (`O2_signature_mod8_eq_four_of_milgram`, `O2_not_isometric_neg_of_milgram`, `O2_no_anti_isometry_V_of_milgram`, `O2_no_balanced_signature_of_milgram`); `cyclic_scale`; unconditional `sMin_Cform_two_three : IsMinimalRank (Cform 2 3) 3`. Not formalised: Milgram's congruence and Nikulin's existence/criterion (hypotheses only), explicit boundary bits, O2(1), census.

## Lean formalisation progress: Paper A §9 q5min order-128 failures (`PaperA_Q5Min.lean`)

New self-contained file `results/lean/PaperA_Q5Min.lean` (2555 lines; Mathlib only; compiles exit 0; no `sorry`; 21 `#print axioms` lines all `[propext, Classical.choice, Quot.sound]`) from swarm `smxshmrg2` m5 (direction d8). Formalises the explicit order-128 part of `thm:q5min`: `qB1`, `qB2`, `qC`, `qC'`, `qAp`, `qAm`, `qD4`, `qR32p`, `qR32m`; phases `hasPhase_qB1/qB2/qC_zero/qC'/qAp/qAm`; `C_chiral`, `C'_chiral`, `C_metabolic`, `C'_metabolic`, `B1_isReal`, `B2_isReal`, `Aplus_real`, `Aminus_real`, `D4_real`, `R32p_real`, `R32m_real`; the splittings `isometric_orth_qB1_qC_qAp`, `isometric_orth_qB1_qC'_qAp`, `isometric_orth_qB2_qC_qAm`, `isometric_orth_qB2_qC'_qAm`, `isometric_orth_qD4_qR32p_qAp`, `isometric_orth_qD4_qR32m_qAm`; separations `qAp_not_iso_qAm`, `qB1_not_iso_qB2`; `SplittingFailure` (`failure_B1_C_Aplus`, `failure_B1_C'_Aplus`, `failure_B2_C_Aminus`, `failure_B2_C'_Aminus`), `q5min_order128_data`; subgroup formulation `IsFailureSubgroup`, `exists_failureSubgroup_of_isometric`, `failureSubgroup_*` (|B| = 8), `q5min_subgroup_failures`. Not formalised: minimality of 128, uniqueness/exhaustiveness of the four types (351-class enumeration), `q5crit`.


## Lean formalisation progress: Paper A §9 q5lagr root count and examples (`PaperA_Q5LagrMin.lean`)

New self-contained file `results/lean/PaperA_Q5LagrMin.lean` (2210 lines; Mathlib only; compiles exit 0; no `sorry`; 12 `#print axioms` lines all `[propext, Classical.choice, Quot.sound]`) from swarm `smxshmrg2` m3 (direction d4). Proves `card_sq_eq_neg_one_zmod` (root count $2^{\omega(m)}$ or 0), the non-characteristic $(\mathbb Z/2)^4$ example `q4` with Lagrangians `L1`, `L2`, `L1_not_characteristic` and non-extendable 3-cycle `q5lagr_Z2_4_failure`, and minimality at orders 4 and 9 (`zmod4_no_lagrangian`, `lagrangian_extension_A2`, `zmod9_not_real`, `lagrangian_extension_std`, `lagrangian_extension_V3`, `minimality_orders_4_9`). Not formalised: classification of all Lagrangians of the $(\mathbb Z/2)^4$ example.

## Lean formalisation progress: Paper A §7 condensation and order-12 quotient forms (`PaperA_Condensation.lean`)

New self-contained file `results/lean/PaperA_Condensation.lean` (5419 lines; Mathlib only; compiles exit 0; no `sorry`; 89 axiom dependency lines ⊆ `[propext, Classical.choice, Quot.sound]`) from swarm `smxshmrg2` m8 (direction d6). Base = verbatim `PaperA_HigherBlocksExt.lean` plus the condensation API (`IsIsotropic`, `perpSub`, `quotPerp`, `formPerp`, `hasPhase_condForm_iff`, `card_eq_sq_mul_card_quotPerp`) and §7 obstructions: `condensation_failure_order4`, `condensation_failure_order8`, `condensation_failure_E2`, `condensation_failure_F2`, `condensation_failure_family` ($C_{k+1}(1)\to C_{k-1}(1)$ for $k\ge2$); `isometric_quotForm_qA0_even/odd` ($A_0/A_0[2^k]\cong O(3,1,2)$ or $O(3,1,1)$); `not_isometric_Oform_321_322`, `isLagrangian_Oform_321/322`. Not formalised: order-16 minimality of obstruction 3, $|A|\le32$ census, $\sigma_k=0$ for all $k$ of $O(3,2,1/2)$, lattice realisation, general odd-prime block phases.


## Lean formalisation progress: Paper B Appendix A.4 family 4 glue vector (`PaperB_FamExt.lean`)

New self-contained file `results/lean/PaperB_FamExt.lean` (337 lines; Mathlib only; compiles exit 0; no `sorry`; 15 `#print axioms` lines all `[propext, Classical.choice, Quot.sound]`) from swarm `smxsmz99h` m1 (direction d10). Formalises the glue-vector/dual-lattice/coset-minimum slice of Appendix A.4 family 4 ($R=A_1^2\oplus E_7\oplus D_n$, $n=14+8j$, $h=(\frac12,0,0,\mathrm{sp}_n)$): `hvec_mem_dual`, `two_hvec_mem_lat`, `hvec_not_mem_lat`, `Q_hvec`, `Q_hvec_div_two_int`, `Q_hvec_div_two_mem_int`, `coset_lower_bound`, `coset_ge_four`, `no_roots_in_glue_coset`, `root_set_overlattice`, `Q_hvec_14`, `Q_hvec_22`, `hvec_six_norm_sq`, `n6_glue_coset_contains_root`, `family4_glue`, `family4_param`. Not formalised: root-count formula, stabiliser triviality/$\pi=1$, $A_L\cong\Delta_3^2$, $\det R_n=32$, evenness of the overlattice.


## Lean formalisation progress: Paper B Appendix A.11 `mU` table (`PaperB_AppRank2MU.lean`)

New file `results/lean/PaperB_AppRank2MU.lean` (4465 lines = verbatim `PaperB_Thm54.lean` + 269 new lines; Mathlib only; compiles exit 0; no `sorry`; 32 `#print axioms` lines all `[propext, Classical.choice, Quot.sound]`) from swarm `smxsnrtat` m8 (direction d2). Formalises the Theorem 5.4 / Appendix A.11 evaluations for $m=1,\dots,15$: `omega_table`, `totient_table`, `card_QH_table` ($2^{\omega(m)}\varphi(m)$), `card_range_piH_table` (image orders), `surjective_table` ($m\in\{1,2,3,4\}$), `index_table`, `section_table` (sections $1,2,1,1$ and trivial `SectionConj`), `card_OL_table` ($|O(mU)|=4$). Not formalised: $G_1$–$G_4$, the enumeration/splitting counts, the Sage cross-check.


## Lean formalisation progress: Paper A §9 q5crit prime-by-prime clause (`PaperA_Q5CritPrime.lean`)

New file `results/lean/PaperA_Q5CritPrime.lean` (1225 lines = verbatim `PaperA_Q5Crit.lean` + 680 new lines; Mathlib only; compiles exit 0; no `sorry`; 15 `#print axioms` lines all `[propext, Classical.choice, Quot.sound]`) from swarm `smxsmz8z8` m2 (direction d8). Primary decomposition of finite metric groups and the prime-by-prime form of Theorem q5crit: `polar_primaryComponent_eq_zero`, `exists_primary_sum_aux`, `prodEquiv`, `q_prodEquiv_apply`, `isReal_iff_primary`, `q5crit_primaryComponents`, `q5crit_prime_by_prime`.

## Lean formalisation progress: Paper A §4 boundary bits (`PaperA_BoundaryBits.lean`)

New self-contained file `results/lean/PaperA_BoundaryBits.lean` (1042 lines; Mathlib only; compiles exit 0; no `sorry`; 18 `#print axioms` lines all `[propext, Classical.choice, Quot.sound]`) from swarm `smxsmz8z8` m3 (direction d5). Explicit determinant boundary bits on block data: `Block2.phase`, `OddBlock.phase`, `cd`, `U2`, `cardOdd`, `cardNotP`, `prodU`, `eps2Cond`, `epsOddCond`, `eps`; scaling laws `eps_scale`, `eps_one_scale`, `eps_neg_one_scale`; single-block evaluations `eps_singleC/E/F/O`; powers `eps_C1_pow`, `eps_C1_pow_eight`, `eps_C1_pow_sixteen`, `eps_Cr1_pow`, `eps_Cr7_pow`, `eps_Cr5_pow`, `eps_F_pow`, `eps_E_pow`, `eps_O_pow`; `ell_scale`, `cd_scale`. Not formalised: well-definedness on isometry classes, identification with `HasPhase`, Milgram/Nikulin, Thm 6.2(i),(iii),(iv).


## Lean formalisation progress: Paper B §5.3 E8 positivity and A_7 root counts (`PaperB_E8Idx4Roots.lean`)

New self-contained file `results/lean/PaperB_E8Idx4Roots.lean` (1040 lines; Mathlib only; compiles exit 0; no `sorry`; 11 `#print axioms` lines all `[propext, Classical.choice, Quot.sound]`) from swarm `smxsmz99h` m6 (direction d1). Proves `E8Gram` symmetric/even/det 1/positive definite; `GramV4_167`, `GramC4_22` symmetric, even, det 16, positive definite; `rootCount_GramV4_167 = 56`, `rootCount_GramC4_22 = 56` (via HMat and `rootCount_A7 = 56`). Erratum (verified from the supplement): the paper's table labels for $V_4[1,4,5]$ and $C_4(18)$ should be $E_6$ and $E_6\oplus A_1$ (ranks 6, 7), not $A_8$, $A_8\oplus A_1$; root counts are correct.

## Lean formalisation progress: Paper B Gram-matrix invariants and discriminant SNF (`PaperB_GramInv.lean`)

New file `results/lean/PaperB_GramInv.lean` (3282 lines = verbatim `PaperB_Section123Gaps.lean` + `AutLiftCore.GramInv` library; Mathlib only; compiles exit 0; no `sorry`; 71 `#print axioms` lines ⊆ `[propext, Classical.choice, Quot.sound]`) from swarm `smxsnrtat` m5 (direction d6). Proves basis-change invariance of Gram determinants (`det_gramCong`, `natAbs_det_gramCong`), symmetry/evenness preservation, `isUnit_det_of_gramCong_eq`, `card_sublatticeIndex` ($[\mathbb Z^n:B\mathbb Z^n]=|\det B|$), `natAbs_det_gramCong_eq_index_sq`, `det_sublattice_index_four_of_unimodular`, first determinantal divisor invariance (`dvd_entries_gramCong_iff`), `discGroupQuotEquiv`, and `exists_discGroup_equiv_zmod` (Smith normal form decomposition of $A_L$). Not formalised: intermediate determinantal divisors, SNF uniqueness, isometry of discriminant forms.


## Lean formalisation progress: Paper A §3 Theorem C3 signature clause (`PaperA_C3Signature.lean`)

New self-contained file `results/lean/PaperA_C3Signature.lean` (784 lines; Mathlib only; compiles exit 0; no `sorry`; 5 `#print axioms` lines all `[propext, Classical.choice, Quot.sound]`) from swarm `smxsmz8z8` m7 (direction d3). Matrix-model signature clause of `thm:C3`: `EvenGram`, `discRel`, `IsEvenOverlattice`, `latSub`; `exists_evenGram_signature_eq` (basis b of M = G⁻¹H, even Gram matrix E with E.G i j = bV(b i)(b j) and E.signature = D.signature); `latSub_spans_top`, `finrank_H_eq`; `realSignature_congruence_rat` and congruence/nsmul lemmas. Not formalised: other C3 clauses (already in `PaperA_Core.lean`), Milgram.

## Lean formalisation progress: Paper A §3 Proposition N realisation by $A_1^2\oplus E_6$ (`PaperA_PropN_E6.lean`)

New file `results/lean/PaperA_PropN_E6.lean` (5761 lines = verbatim `PaperA_Section45.lean` + 420 new lines; Mathlib only; compiles exit 0; no `sorry`; 106 `#print axioms` lines all `[propext, Classical.choice, Quot.sound]`) from swarm `smxsmz8z8` m8 (direction d11). `isometric_disc_A1sqE6`, `propN_A0_realisation` (rank 8, det 12, signature 8, |A| = 12), `qA0_apply`, `hasPhase_qA0 : HasPhase qA0 0`, `milgram_A1sqE6`, `sMin_A0_of_milgram` (conditional on `MilgramPD`), companion rank-4 form `qA0'` with phase 4, `not_metabolic_qA0`, `not_metabolic_orth_qA0`. Not formalised: order 4 of [A₀] (upper bound), |W_pt| > 8, unconditional s_min.

## Lean formalisation progress: Paper A §2 finite classification on $(\mathbb Z/5)^2$ (`PaperA_FiveClass.lean`)

New self-contained file `results/lean/PaperA_FiveClass.lean` (917 lines; Mathlib only; compiles exit 0; no `sorry`; 13 `#print axioms` lines all `[propext, Classical.choice, Quot.sound]`) from swarm `smxsnrec6` m6 (direction d7). `classification_V5` (qH = (x²+y²)/5 or qA = (x²+2y²)/5), `not_iso_qH_qA`, `isLagrangian_qH`, `not_metabolic_qA`, `classification_zmod5`, `not_iso_qOne_qTwo`, `witt_five_certificate` (four classes of (Z/2)²). Not formalised: the full Witt quotient W_pt(5) and general odd primes.

## Lean formalisation progress: Paper A §7 obstruction 3 minimality (`PaperA_Order16Minimal.lean`)

New file `results/lean/PaperA_Order16Minimal.lean` (8934 lines = verbatim `PaperA_HigherBlocks.lean` + 433 new lines; Mathlib only; compiles exit 0; no `sorry`; 96 `#print axioms` lines ⊆ `[propext, Classical.choice, Quot.sound]`) from swarm `smxsnrec6` m7 (direction d1). `two_primary_sigma_odd_or_zero_of_card_lt_sixteen`, `no_two_primary_sigma_eq_four_of_card_lt_sixteen`, `order16_minimal_two_primary`, `F2_order16_witness`, `counterexample_order5` (O(5,1,1): order 5, real, σ₁ = 4), `order16_not_minimal_unrestricted`. Erratum candidate: "Order 16 is minimal for this finite-value obstruction" needs the 2-primary restriction.

## Lean formalisation progress: Paper B §2 Proposition 2.1 (`PaperB_Prop21.lean`)

New self-contained file `results/lean/PaperB_Prop21.lean` (917 lines; Mathlib only; compiles exit 0; no `sorry`; 6 `#print axioms` lines all `[propext, Classical.choice, Quot.sound]`) from swarm `smxsmz99h` m4 (direction d5). `OL_eq_stabO`, `WR_le_Osh`, `quotientIso`, `mem_stabO_iff_stabilizes_Hsub`, `prop_2_1_structural`, `prop_2_1_final`. Correction of the paper's final sentence: surjectivity needs the hypothesis QAut qL = {0, π τ}; L = D_12 is a counterexample without it. Not formalised: H^⊥/H identification, quadratic-form axioms, |A_L| = |det L|.

## Lean formalisation progress: Paper B §6 `thm:lp` clauses (1)–(3) (`PaperB_Thm56.lean`)

New file `results/lean/PaperB_Thm56.lean` (2835 lines = verbatim `PaperB_Thm55.lean` prefix + new `PaperBThm56` part; Mathlib only; compiles exit 0; no `sorry`; 22 `#print axioms` lines ⊆ `[propext, Classical.choice, Quot.sound]`) from swarm `smxshmx3y` m2 (direction d5). `thm_lp_clause1`, `sq_eq_one_mod_32p_iff`, `thm_lp_clause2`, `thm_lp_clause3` (explicit `Mmat` with MᵀG_pM = G_p), `lp_example_p5`. Not formalised: clause (4) (non-splitting), `thm:stab`.

## Lean formalisation progress: Paper B §4.1 `thm:test` clause (2) (`PaperB_TestForms.lean`)

New self-contained file `results/lean/PaperB_TestForms.lean` (3797 lines; Mathlib only; compiles exit 0; no `sorry`; 25 `#print axioms` lines all `[propext, Classical.choice, Quot.sound]`) from swarm `smxshmx3y` m6 (direction d7). `D12_discForm_isometric_F1`, `D12_pi_range_card = 2`, `D12_not_surjective`; `E7_discForm_isometric_A` for −E₇⊕⟨−6⟩. Not formalised: clauses (1), (3), the −E₇⊕⟨−6⟩ image computation, Aut(F₁) ≅ S₃, `thm:h1`.


## Lean formalisation progress: Paper B verified finite-computation engine (`PaperB_Reflect.lean`)

New self-contained file `results/lean/PaperB_Reflect.lean` (336 lines; Mathlib only; compiles exit 0; no `sorry`; 14 `#print axioms` lines all `[propext, Classical.choice, Quot.sound]`) from swarm `smxsnrtat` m1 (direction d8). Sound/complete bounded enumerations `rootVecs`, `autBox` (`rootVecs_sound/complete`, `autBox_sound/complete`, `qform_col`, `bound_of_two_mul`) and `decide` certificates: root counts 2,6,4,12,8 and |Aut| 2,12,8,48,24 for $A_1$, $A_2$, $A_1^2$, $A_3$, $A_1\oplus A_2$. No numbered paper statement claimed.

## Lean formalisation progress: Paper A §7 quotient forms and lattice realisation (`PaperA_Section7Lattice.lean`)

New file `results/lean/PaperA_Section7Lattice.lean` (1967 lines = verbatim `PaperA_QuotientForms.lean` + verbatim `PaperA_Section45Ext.lean` 955–1371 + 181 new lines; Mathlib only; compiles exit 0; no `sorry`; 20 `#print axioms` lines ⊆ `[propext, Classical.choice, Quot.sound]`) from swarm `smxsmz8z8` m4 (direction d10). `HasTau2powPhase`, `hasPhase_quotForm_of_hasTau2powPhase` and its converse (`hasTau2powPhase_iff_exists_hasPhase_quotForm`); under hypotheses `TheoremC1PosDef`, `MilgramPosDef`: `thm_quot_lattice_realisation`, `rank_congruent_sigma`. Not formalised: the hypotheses, stable-category uniqueness.

## Lean formalisation progress: Paper B Appendix A.8 r18 certificate (`PaperB_R18Cert.lean`)

New self-contained file `results/lean/PaperB_R18Cert.lean` (518 lines; Mathlib only; compiles exit 0; no `sorry`; 12 `#print axioms` lines all `[propext, Classical.choice, Quot.sound]`) from swarm `smxsnrtat` m4 (direction d4). `det_A9int`, `det_GR`, `GR_mulVec_hInt`, `h_q`, `hVec_not_mem_R`, `C_gram`, `det_GL = 4`, `GL_symm`, `GL_even`, `M4_iso`, `det_M4 = -1`, `M4_pow4`, `M4_sq_ne_one`, `main_certificate`. Not formalised: positive definiteness, $A_L$, root count 180, Out(R), surjectivity/non-splitting.


## Lean formalisation progress: Paper A §9 `thm:q5lat` lattice translation (`PaperA_Q5Lat_m6.lean`)

New file `results/lean/PaperA_Q5Lat_m6.lean` (17609 lines = header + verbatim `PaperA_Core.lean` + 403 new lines; Mathlib only; compiles exit 0; no `sorry`; 288 `#print axioms` lines ⊆ `[propext, Classical.choice, Quot.sound]`) from swarm `smxsmz8z8` m6 (direction d7). `LatticeIso`, `isometric_disc_of_latticeIso`, `sigPos_eq_sigNeg_of_latticeIso_neg`, `hasPhase_zero_of_latticeIso_neg`, `not_latticeIso_neg_of_hasPhase_four`, `q5lat_no_lift_of_phase_four`, `q5lat_summand_anti`, and (under `NikulinUnique`) `q5lat_lift_iff`, `q5lat_splitting`; `overlatSub_even_iff_isotropic`, `overlatSub_not_even_of_nonDegenerate`. Not formalised: Nikulin theorems, MilgramAll, NikulinSurj refinement.


## Lean formalisation progress: Paper A §7 stable realisation (`PaperA_StableRealisation.lean`)

New file `results/lean/PaperA_StableRealisation.lean` (6161 lines = header + verbatim `PaperA_Section45.lean` + 782 new lines; Mathlib only; compiles exit 0; no `sorry`; 121 `#print axioms` lines all `[propext, Classical.choice, Quot.sound]`) from swarm `smxsnrec6` m1 (direction d6). `signature_orth`, `H`/`E8Gram` unimodular summands (`E8_posDef` by integer LDLᵀ certificate), `isometric_disc_orth_unimodular/_H/_E8`, `RealisingRank` closure `n ↦ n+8m`, `realisingRank_spectrum`, `GramIso`; under `TheoremC1Existence`/`MilgramPosDef`: `spectrum_of_phase`. Not proved: hypotheses, stable uniqueness.

## Lean formalisation progress: Paper A §7 higher Gauss sums (`PaperA_HigherGauss.lean`)

New file `results/lean/PaperA_HigherGauss.lean` (2163 lines = verbatim `PaperA_QuotientForms.lean` + 801; Mathlib only; compiles exit 0; no `sorry`; 45 `#print axioms` lines ⊆ `[propext, Classical.choice, Quot.sound]`) from swarm `smxsnrec6` m2 (direction d8). `tauN_mul_star`, `tauN_eq_zero_or_mul_star`, `tau2pow_eq_zero_or_mul_star`, refinement independence `tau2pow_eq_of_samePolar`, `hasSigma_iff_of_samePolar`, `quotForm_eq_of_samePolar`, `hasSigma_orth`, `sharpness_at_zero`. Not proved: Kawauchi–Kojima identification.

## Lean formalisation progress: Paper A §7 E₆/A₂ ranks (`PaperA_E6A2Ranks.lean`)

New self-contained file `results/lean/PaperA_E6A2Ranks.lean` (2774 lines; Mathlib only; compiles exit 0; no `sorry`; 7 `#print axioms` lines all `[propext, Classical.choice, Quot.sound]`) from swarm `smxsnrec6` m3 (direction d2). `bin_gram_classify_A2`, `isometric_disc_of_congr`, `isometric_disc_of_evenGram_two_det_three`, unconditional `sMin_O312 : IsMinimalRank (cyclicForm 3 1 2) 6`, `E6_A2_rank_interpretation`. Unconditional (no Milgram/Nikulin).

## Lean formalisation progress: Paper A §4 block `s_min(O(p,k,u))=2` and census certificates (`PaperA_Section4Census.lean`)

New file `results/lean/PaperA_Section4Census.lean` (6822 lines = verbatim `PaperA_Section45Ext.lean` + 708; Mathlib only; compiles exit 0; no `sorry`; 143 `#print axioms` lines ⊆ `[propext, Classical.choice, Quot.sound]`) from swarm `smxsnrec6` m4 (direction d3). `sMin_Oform_two`, `isometric_disc_gramOform`, `census_gap_distribution`, `census_total_eq`, `census_boundary_obstructed`, `census_tau_distribution`, `census_table1` (all by `decide`). Caveat: census enumeration itself not re-proved.

## Lean formalisation progress: Paper A §3 Prop N remaining clauses (`PaperA_PropNWitt.lean`)

New file `results/lean/PaperA_PropNWitt.lean` (2816 lines = `PaperA_PropN.lean` except docstring + 1731 new lines; Mathlib only; compiles exit 0; no `sorry`; 25 `#print axioms` lines all `[propext, Classical.choice, Quot.sound]`) from swarm `smxsnrec6` m8 (direction d4). `tau3`, `metabolic_A0pow4` (explicit Lagrangians), `wittEquiv_A0pow_four`, `wittEquiv_A0pow_iff`, `nine_witt_classes`, `phase_not_injective_on_witt`, `propN_remaining`. Not proved: `AddCommGroup` structure on `WittClass`, presentation of `W_pt(2)`.

## Lean formalisation progress: Paper A §3 C1 odd-order cyclic realisation (`PaperA_OddRealisation.lean`)

New self-contained file `results/lean/PaperA_OddRealisation.lean` (1793 lines; Mathlib only; compiles exit 0; no `sorry`; 9 `#print axioms` lines all `[propext, Classical.choice, Quot.sound]`) from swarm `smxsmz8z8` m1 (direction d4). `isometric_cyclicFormN_of_witness`, `realizes_rank2_3mod4`, `realizes_E8_1mod4`, `exists_positive_definite_cyclicFormN_one`, concrete `realizes_5/7/9/11/13_nonSquare`. Not proved: general assembly, non-square classification.


## Lean formalisation progress: Paper B §3 H₂ case (`PaperB_H2Definite.lean`)

New file `results/lean/PaperB_H2Definite.lean` (4329 lines = verbatim `PaperB_Section123Gaps.lean` + 1345 new lines; Mathlib only; compiles exit 0; no `sorry`; 64 `#print axioms` lines ⊆ `[propext, Classical.choice, Quot.sound]`) from swarm `smxsmz99h` m5 (direction d7). `H2`, `qaut_eq_zero_or_swap`, `h2QAutEquiv ≃+ ZMod 2`; `U2_H2_case` (U(2) splits), `D8_H2_case` (D₈ splits via diagram involution), `splits_iff_exists_involution`, `card_H_even`. Not proved: E₇⊕A₁ clause, (s,b)=(0,2), stabiliser triviality, Nikulin classification.

## Lean formalisation progress: Paper B §7 r18genus D₁₈ class (`PaperB_R18Genus.lean`)

New file `results/lean/PaperB_R18Genus.lean` (1148 lines = verbatim `PaperB_Core.lean` + new part; Mathlib only; compiles exit 0; no `sorry`; 15 `#print axioms` all `[propext, Classical.choice, Quot.sound]`) from swarm `smxsmz99h` m7 (direction d8). `G_D18_det = 4`, `G_D18_quadPos`, `card_roots_D18 = 612`. Not proved: A_{D18} ≅ A₁²⁺, other 12 classes, mass identity.

## Lean formalisation progress: Paper B §7 r8det9 matrices and mass arithmetic (`PaperB_R8Det9.lean`)

New self-contained file `results/lean/PaperB_R8Det9.lean` (133 lines; Mathlib only; compiles exit 0; no `sorry`; 2 `#print axioms` all `[propext, Classical.choice, Quot.sound]`) from swarm `smxsmz99h` m8 (direction d2). `r8det9_matrix_certificates` (GA8, GE7, G84, GE6A2 symmetric, even diagonal), `r8det9_mass_arithmetic` (17/4354560). Not proved: positivity, det 9, root counts, completeness.

## Lean formalisation progress: Paper B Appendix A.2 L12 certificate (`PaperB_L12.lean`)

New self-contained file `results/lean/PaperB_L12.lean` (795 lines; Mathlib only; compiles exit 0; no `sorry`; 7 `#print axioms` all `[propext, Classical.choice, Quot.sound]`) from swarm `smxsnrtat` m7 (direction d5). `CD12_det = 4`, `CD12_posDef`, `GL12_det = 4`, `GQ_posDef`, `wvec_sq`, `Bmat_det = 1/2`, `GL12_eq_gluing`, `Mtau_sq`, `Mtau_isometry`, `Hmat_mul_GL12`, `kernel_mod_two`, `L12_discForm_A1sqMinus` (values 3/4, 3/4, 1/2). Not proved: thm:a1sq completeness, |O(L12)|, section counts.


## Lean formalisation progress: Paper B trust audit and strengthenings (`PaperB_Prop32_Strengthened.lean`, `PaperB_Prop32_Lattice.lean`, `PaperB_Thm54_Lattice.lean`)

Three files from swarm `smxsnrtat` m3 (direction d7): `PaperB_Prop32_Strengthened.lean` (839 lines = `PaperB_FiniteMetric.lean` + 448), `PaperB_Prop32_Lattice.lean` (2515 lines = `PaperB_Setup.lean` + 575), `PaperB_Thm54_Lattice.lean` (4385 lines = `PaperB_Thm54.lean` + 189); all Mathlib only, compile exit 0, no `sorry`, axioms ⊆ `[propext, Classical.choice, Quot.sound]`. Strengthenings: `splits_of_C2_strong`, `sectionsC2Equiv`, `sectionsV4Equiv`, `v4_not_splits_of_involutions`, lattice versions `prop_3_1_lattice_strong`, `v4_split_iff_lattice_strong`, `v4_not_splits_of_pm_negI_or_refl`, `sectionsV4Equiv_pi`, and transfers `thm_5_4_lattice`, `thm_5_3_lattice`, `card_QAut_LmU_disc`, `index_range_pi_LmU`, `section_class_counts_LmU`. Audit: 13 committed PaperB files recompiled, 242 axiom lines clean, no statement weaker than the paper; redundant `hsurj` hypotheses identified and removed.


## Lean formalisation progress: Paper B Appendix A.5 `app:apps` (`PaperB_AppApps.lean`)

New file `results/lean/PaperB_AppApps.lean` (5322 lines = verbatim `PaperB_Thm54.lean` + 1126 new lines; Mathlib only; compiles exit 0; no `sorry`; 31 `#print axioms` lines all `[propext, Classical.choice, Quot.sound]`) from swarm `smxsnrtat` m6 (direction d1). For $L=5U\oplus U$: six explicit isometry matrices with $X^4=Y^2=1$, $YXY=X^{-1}$, determinants; $A_L\cong H_5$, $Q\cong D_8$ (`card_QH5 = 8`, normal form), the three pairs lift $(d,S)$, `L54_pi_surjective`, `appApps_summary`. Not formalised: `Splits`, spinor norm and character-pair table, sharpness examples. Erratum candidate: supplement spinor-norm sign convention flips the second component for improper generators (B, C entries).


## Lean formalisation progress: Paper A §9 q5lagr (Z/2)^4 Lagrangian classification (`PaperA_Q5LagrClass.lean`)

New file `results/lean/PaperA_Q5LagrClass.lean` (744 lines = verbatim `PaperA_Q5LagrMin.lean` prefix + new block; Mathlib only; compiles exit 0; no `sorry`; 11 `#print axioms` all `[propext, Classical.choice, Quot.sound]`) from swarm `smxt0lyi5` m3 (direction d7). `q4_lagrangians_classification` (exactly two Lagrangians L1, L2), `q4_exactly_two_lagrangians`, `tauEquiv_swaps_L1_L2`, `q4_no_characteristic_lagrangian_exists`, `q4_isometry_group_transitive_on_lagrangians`, `q4_isotropic_subgroup_subset_L1_or_L2`. Not formalised: thm:quot stable-category uniqueness.


## Lean formalisation progress: Paper A §7 odd block phases and completeness (`PaperA_OddBlockPhases.lean`)

New file `results/lean/PaperA_OddBlockPhases.lean` (8740 lines = verbatim `PaperA_HigherBlocks.lean` + 239 new lines; Mathlib only; compiles exit 0; no `sorry`; 100 `#print axioms` lines ⊆ `[propext, Classical.choice, Quot.sound]`) from swarm `smxt0r08f` m8 (direction d4). `hasSigma_O321_all`, `hasSigma_O322_all`, `isLagrangian_cyclicForm_321/322`, `not_isometric_cyclicForm_321_322`, `sec7_O321_O322_completeness`, `tau2pow_cyclicForm(_mul_tau)`, `oddPrime_block_phases`. Audit note: the Progress-46 remark "general odd-prime block phases not formalised" is stale (already in `PaperA_HigherBlocks.lean`).


## Lean formalisation progress: Paper A §5 O2(1) conditional (`PaperA_O2Lift.lean`)

New file `results/lean/PaperA_O2Lift.lean` (6639 lines = header + verbatim `PaperA_Section45Ext.lean` + 499 new lines; Mathlib only; compiles exit 0; no `sorry`; 157 `#print axioms` lines ⊆ `[propext, Classical.choice, Quot.sound]`) from swarm `smxt0lyi5` m5 (direction d8). `O2_realised_balanced`, `O2_eventually_realised`, `O2_isometric_neg`, `O2_realised_balanced_neg`, `O2_anti_lift`, `O2_clause1`, all under explicit `NikulinCriterion`/`NikulinUnique`/`NikulinSurj` hypotheses. Not proved: the Nikulin inputs, complex Hermitian model of V(L).


## Lean formalisation progress: Paper A errata witnesses (`PaperA_ErrataWitnesses.lean`)

New self-contained file `results/lean/PaperA_ErrataWitnesses.lean` (574 lines; Mathlib only; compiles exit 0; no `sorry`; 8 `#print axioms` all `[propext, Classical.choice, Quot.sound]`) from swarm `smxt0r08f` m5 (direction d7). `metricIsom_E2_classification`, `card_metricIsom_E2 = 4`, `card_GL2_ZMod4 = 96`, `E2_erratum`; `C3_matrix_isometry`, `isometric_C3_one_sq_C3_five_sq_matrix`, `not_isometric_Cform_3_1_3_5`, `C3_matrix_erratum`. Erratum confirmed: paper's $|{\rm Aut}(E_2)|=96$ is $|{\rm GL}_2(\mathbb Z/4)|$; the metric isometry group has order 4; the false docstring on `doubleC3Equiv` is noted.


## Lean formalisation progress: Paper A §4 boundary clause, conditional (`PaperA_BoundaryClause.lean`)

New file `results/lean/PaperA_BoundaryClause.lean` (1352 lines = verbatim base + new material; Mathlib only; compiles exit 0; no `sorry`; 13 `#print axioms` all `[propext, Classical.choice, Quot.sound]`) from swarm `smxt0lyi5` m8 (direction d6). Under explicit `NikulinExplicit`: `sign_forced`, `boundary_bit_sign`, `sigspec_1_explicit`, `sigspec_2_explicit`, `bdsign_explicit`, `sigspec_3_explicit`, `boundary_realisation_independent`, `eps_two_primary`, `bdsign_explicit_two_primary`, `eps_eq_of_chi_neg_one`. Not proved: the Nikulin hypothesis, `D.form` finite metric group, `cd` = Gauss-sum phase.


## Lean formalisation progress: Paper A §2 Witt splitting, 2-primary (`PaperA_Splitting.lean`)

New self-contained file `results/lean/PaperA_Splitting.lean` (1770 lines; Mathlib only; compiles exit 0; no `sorry`; 11 `#print axioms` all `[propext, Classical.choice, Quot.sound]`) from swarm `smxt0r08f` m2 (direction d8). Unconditional `presentation_universal`, `w_pt_2_structure`, `WBil2`/`polarMap`, `card_eq_sq_of_bilLagrangian`, parity invariants; conditional on `hgen`, `h8`, `h2`, `c`, `hbilgen`: `polarMap_eq_zero_iff`, `splitting_W2`. Not proved: the Wall generation/phase inputs, odd primes.


## Lean formalisation progress: Paper A §7 completeness sentence, standalone (`PaperA_SigmaK_O321.lean`)

New self-contained file `results/lean/PaperA_SigmaK_O321.lean` (698 lines; Mathlib only; compiles exit 0; no `sorry`; 10 `#print axioms` all `[propext, Classical.choice, Quot.sound]`) from swarm `smxt0lyi5` m7 (direction d9): compact independent proof of the §7 completeness statement already at Progress 83 (`PaperA_OddBlockPhases.lean`): `tau2pow_Oform_321_322`, `hasTau2powPhase_Oform_321/322`, `completeness_Oform_321_322`. Duplicate statement, standalone proof.


## Lean formalisation progress: Paper A §9 q5lagr minimality 16 (`PaperA_Q5LagrClassExt.lean`)

New file `results/lean/PaperA_Q5LagrClassExt.lean` (2413 lines; Mathlib only; compiles exit 0; no `sorry`; 12 `#print axioms` all `[propext, Classical.choice, Quot.sound]`) from swarm `smxt0r08f` m6 (direction d6): `card_eq_sq_of_lagrangian`, `card_four_equiv`, `card_nine_equiv`, `lagrangian_extension_of_card_lt_sixteen`, `q4_lagrangian_classification`, `q5lagr_minimality_16`. Same statement as Progress 82 for the classification; new is the universal `<16` extension theorem.


## Lean formalisation progress: Paper B §4.2 App A.5 sections (`PaperB_AppAppsSplits.lean`)

New file `results/lean/PaperB_AppAppsSplits.lean` (5669 lines = verbatim `PaperB_AppApps.lean` + 347 new lines; Mathlib only; compiles exit 0; no `sorry`; 36 `#print axioms` all `[propext, Classical.choice, Quot.sound]`) from swarm `smxt0r08f` m4 (direction d2). `nf_add`, `secGen`, `secA/secB/secC`, `sectionA/B/C`, `sectionA_spec`, `L54_splits : L54.Splits`, `sectionX_dH/sH`, pairwise distinctness, `appAppsSplits_summary`. Closes the `Splits` gap of Progress 81. Not proved: spinor-norm profiles.


## Lean formalisation progress: Paper A §8 q3 Z/4 reading (`PaperA_Q3Z4.lean`)

New self-contained file `results/lean/PaperA_Q3Z4.lean` (2203 lines; Mathlib only; compiles exit 0; no `sorry`; 14 `#print axioms` all `[propext, Classical.choice, Quot.sound]`) from swarm `smxt0lyi5` m4 (direction d1). Brown forms on exponent-2 groups, `brownSum_phase`, `hasPhase_qOfQ`, `all_eight_values_occur`, `all_exponent_two_lift`, matrix model (`matrixBrownForm_nondegenerate`, `z4_brownInvariant_is_phase`, `exists_matrix_of_brownForm`, `exponent_two_lift_matrix`), `z4_no_lift_order_ge_four_or_odd`. Not formalised: trace/even/literal readings, odd primes.


## Lean formalisation progress: Paper A §6 thm:carry (2),(5) (`PaperA_CarryQ5.lean`)

New file `results/lean/PaperA_CarryQ5.lean` (2090 lines = `PaperA_CarryExt.lean` base + new part; Mathlib only; compiles exit 0; no `sorry`; 20 `#print axioms` all `[propext, Classical.choice, Quot.sound]`) from swarm `smxt0lyi5` m6 (direction d2). Conditional on `MilgramPD` and five `RealisedAt` hypotheses: `hasPhase_E1`, `hasPhase_Cform_one_three`, `hasPhase_E1_orth_C13`, `E1_lagrangian`, `sMin_E1_of_milgram`, `sMin_C13_of_milgram`, `sMin_E1_C13_of_milgram`, `defect_zero_occurs` (unconditional), `defect_minus_one_occurs`, `defect_minus_two_occurs`, `thm_carry_5`. Not proved: MilgramPD, the rank realisations, general bound.


## Lean formalisation progress: Paper A diagonal Milgram for entries ±2c², c odd (`PaperA_DiagMilgram.lean`)

New file `results/lean/PaperA_DiagMilgram.lean` (1263 lines = verbatim `PaperA_Core.lean` lines 1–541 through `end WP1` + new `GaussSum` section; Mathlib only; compiles exit 0; no `sorry`; 8 `#print axioms` all `[propext, Classical.choice, Quot.sound]`) from swarm `smxt0r08f` m3 (direction d5). `milgram_diagonal_two_square`: for `diagForm N s` with $N_i=2c_i^2$, $c_i$ odd, $s_i=\pm1$: `IsFiniteMetricGroup` and `HasPhase ... ((∑ s_i : ℤ) : ZMod 8)` — a new special case of Milgram beyond the $±2^r$ diagonals of Progress 26. Ingredients: `gaussSum_rankOne_two_sq` ($c(1+i)$), `tau_rankOne_two_sq`, `hasPhase_rankOne_two_sq(_neg)`, `hasPhase_diag`, `polar_rankOneForm`, `isQuadraticForm_diagForm`, `isNonDegenerate_diagForm`. Not proved: general Theorem C1, non-diagonal forms, $\pm 2d^2$ with $d$ even not a power of two.


## Lean formalisation progress: Paper B §7 thm:exp2 partial — Z/4 model of exponent-2 forms (`PaperB_Exp2.lean`)

New file `results/lean/PaperB_Exp2.lean` (970 lines; Mathlib only; compiles exit 0; no `sorry`; 7 `#print axioms` all `[propext, Classical.choice, Quot.sound]`) from swarm `smxt0ldiw` m3 (direction d1), run ended before submission; partial formalisation. `Z4Form n` on $(\mathbb Z/2)^n$ (Q to ZMod 4, bilinear B to ZMod 2, `Q_add`, `B_symm`, `lam_eq_B`, `IsNonDeg`, `autCard`, `autCard_congr`, `autCard_toQZ`); `stdForm n r`, `H2Form`, `F1Form`, `A1sqPlusForm`, `A1sqMinusForm`, `Delta31Form`, `Delta32Form`; `five_models_exp2` (the five table forms and F1 are non-degenerate exponent-2 forms); `aut_dot_two`, `aut_dot_three` (additive dot-product automorphisms of $(\mathbb Z/2)^2$, $(\mathbb Z/2)^3$. Not proved: the classification, $|\mathrm{Aut}|=2$ for the five models, pairwise non-isometry, no forms of order $\ge16$, c-values, realisations.


## Lean formalisation progress: Paper B §7 thm:r18 partial (`PaperB_R18Full.lean`)

New file `results/lean/PaperB_R18Full.lean` (4215 lines = verbatim `PaperB_Section123Gaps.lean` + verbatim `PaperB_R18Cert.lean` + new `PaperB.R18`; Mathlib only; compiles exit 0; no `sorry`; 100 `#print axioms` all subsets of `[propext, Classical.choice, Quot.sound]`) from swarm `smxt0ldiw` m7 (direction d9); partial formalisation of `thm:r18`. Proved: `L18_rank = 18`, `L18_det = 4`, `L18_even`, `L18_posDef`, `card_A_L18 = 4`, `A_L_eq_four`, `discForm_cA/cB/cC = 1/4,1/4,1/2`, `QAut_eq_zero_or_theta`, `L18_QAut_card = 2`, `L18_pi_surjective`, `L18_splits_iff_involution`, `not_splits_of_involutions_trivial`, `L18_A_expTwo`. Not proved: 180 roots/$R(L)=R$, `Out(R) ≅ D₈`, `Stab ≅ C₄`, orders, unconditional `¬Splits`.


## Lean formalisation progress: Paper B §5.3 thm:e8idx4 partial (`PaperB_E8Idx4Classes.lean`)

New self-contained file `results/lean/PaperB_E8Idx4Classes.lean` (1911 lines; Mathlib only; compiles exit 0; no `sorry`; 41 `#print axioms` all subsets of `[propext, Classical.choice, Quot.sound]`) from swarm `smxt0ldiw` m6 (direction d8). `E8_rootCount = 240`, `E8Gram_det`, `E8Gram_posDef`; the 11 reps from `classes.json`: `det B = 4`, symmetric/even/det 16/`PosDef`; `reps_rootCount` `[64,72,56,48,126,84,62,74,56,58,52]`; `reps_isometric_iff` (only indices 2↔8); `ten_isometry_classes`; `e8idx4_table_data`. Not proved: orbit enumeration/sizes, $V_4/C_4$ encoding identification, labels, $|O(L)|, Q, |Q|, |N|$, surjectivity, splitting, section counts.


## Lean formalisation progress: Paper B §4.1 thm:test(3) split lattices (`PaperB_TestSplit.lean`)

New file `results/lean/PaperB_TestSplit.lean` (5769 lines = verbatim `PaperB_TestForms.lean` + new `PaperB.TestSplit`; Mathlib only; compiles exit 0; no `sorry`; 40 `#print axioms` all subsets of `[propext, Classical.choice, Quot.sound]`) from swarm `smxt0ldiw` m1 (direction d7). `D4E8_discForm_isometric_F1` (eF1), `DN_discForm_isometric_A` (eN), `D4E8_splits` (H0..H5), `DN_splits`, `qA_autEquiv`, `card_QAut_qA = 4`, `qF1_autEquiv`, `card_QAut_qF1 = 6`, `D12_posDef`, `D4E8_posDef`, `E7L_negDef`, `DN_negDef`. Not proved: genus equality, thm:test(1),(2), thm:h1.


## Lean formalisation progress: Paper A §7 completeness, third self-contained proof (`PaperA_HigherSigmaO32.lean`)

New self-contained file `results/lean/PaperA_HigherSigmaO32.lean` (496 lines; Mathlib only; compiles exit 0; no `sorry`; 9 `#print axioms` all `[propext, Classical.choice, Quot.sound]`) from swarm `smxt0r08f` m7 (direction d1): independent proof of the §7 completeness clause (`hasSigma_Oform_three_two`, `hasSigma_O321/322`, `sigma_zero_O321_O322`, `isLagrangian_L9`, `isMetabolic_O321/322`, `not_isometric_O321_O322`, `audit_O321_O322_completeness`), duplicating Progress 83/88 statements. Its REPORT.md is a trust audit at `7dc6d0a`: 32 PaperA files, 32/32 exit 0, 1851 axiom lines all standard, no false statement found; gaps listed at `7dc6d0a` (general Milgram/C1/C2, W_pt(2)/W_bil, s_min/sigspec conditional, census enumeration, O2(1), carry (5), tau (i,iii,iv), Wall stable uniqueness, q3, q5min 128, 102-class census) — several since filled at HEAD.
