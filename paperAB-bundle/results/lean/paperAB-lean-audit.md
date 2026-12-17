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
