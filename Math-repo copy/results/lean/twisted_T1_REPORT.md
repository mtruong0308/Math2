# T1 report — the `φ`-ladder algebra

**Deliverable** `results/lean/twisted_T1.lean` (byte-identical copy at
`results/lean/twisted_t1.lean`)
**Target** T1 (the `φ`-ladder algebra: `N(Mx) = Nx` over `ℤ`, `M² = −1` and `M⁴ = 1` over
`ℤ/3`, and the four lines of `(ℤ/3)²`).

**Status: complete.** All three items of T1 are formalised as stated, with no weaker
substitute, no `sorry`, no `admit`, and no new `axiom`.

## Verification

Run from the project root (Mathlib prebuilt, `LEAN_PATH` already set):

```
$ lean results/lean/twisted_T1.lean     # exit 0, ~3.5 s warm
```

No warnings. `#print axioms` on every main theorem gives only
`[propext]`, `[propext, Quot.sound]` or `[propext, Classical.choice, Quot.sound]`
(the audit block is at the end of the file; transcript below).

```
'TwistedPhiLadder.N_MactZ' depends on axioms: [propext]
'TwistedPhiLadder.N_mul' depends on axioms: [propext, Quot.sound]
'TwistedPhiLadder.Nv_pow_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedPhiLadder.N_pow' depends on axioms: [propext, Quot.sound]
'TwistedPhiLadder.M3_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedPhiLadder.M3_pow_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedPhiLadder.M3_orderOf' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedPhiLadder.existsUnique_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedPhiLadder.lines_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedPhiLadder.lines_union' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedPhiLadder.lines_disjoint'' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedPhiLadder.Mact_sq_mem_line' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedPhiLadder.Mact_pow_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedPhiLadder.M2phi_orderOf' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedPhiLadder.M2phi_transpose_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedPhiLadder.M8_transpose_ord_n0' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## What is proved, and where it is in the paper

Paper notation: `n = (n₄, n₀)`, `N(x,y) = x² + x·y − y²` is the norm form of the maximal
order `ℤ[φ]`, `N_R(n₄ + φn₀)` of open problem 4 of `twisted.tex`; `M = [[1,1],[1,2]]`.

| T1 item / paper | Lean name | Statement |
|---|---|---|
| `N(Mx) = Nx` for all `x ∈ ℤ²` | `N_MactZ` | `∀ v : ℤ × ℤ, N (MactZ v).1 (MactZ v).2 = N v.1 v.2`, `MactZ v = (v₁+v₂, v₁+2v₂)` |
| same, matrix × column vector form | `Nv_mulVec` | `Nv (MZ.mulVec v) = Nv v` for `v : Fin 2 → ℤ`, `MZ = !![1,1;1,2]` |
| the ladder invariant (all powers) | `Nv_pow_mulVec`, `N_pow` | `Nv ((MZ ^ k).mulVec v) = Nv v`, and the pair form `N ((MactZ^[k]) v) = N v` |
| why: `M` is multiplication by `φ² = 1+φ` | `MactZ_eq_mul`, `N_mul`, `N_one_one` | `N` is multiplicative on `ℤ[φ]`, `N(1,1) = 1` |
| `4N(x,y) = (2x+y)² − 5y²` | `four_N` | `N` is the norm of `ℚ(√5)` in `φ`-coordinates |
| `N(φ) = −1`, the norm `−1` unit | `N_phi`, `N_phi_unit` | `N 0 1 = -1`, `N y (x+y) = -N x y` |
| `M ∈ SL₂(ℤ)` | `MZ_det` | `MZ.det = 1` |
| `M² = 2·I + 3·[[0,1],[1,1]]` over `ℤ` | `MZ_sq` | `MZ * MZ = !![2,3;3,5]` |
| **`M² = −1` over `ℤ/3`** | `M3_sq` | `M3 * M3 = -1`; `M3_sq_pow : M3 ^ 2 = -1` |
| **`M⁴ = 1` over `ℤ/3`** | `M3_pow_four` | `M3 ^ 4 = 1`, deduced from `M3 ^ 2 = −1` |
| order is exactly `4` | `M3_orderOf`, `M3_sq_ne_one`, `M3_ne_one` | `orderOf M3 = 4`, `M3^2 ≠ 1`, `M3 ≠ 1` |
| `M3` is the reduction of `MZ` mod `3` | `M3_eq_cast` | `M3 = (Int.castRingHom (ZMod 3)).mapMatrix MZ` |
| **the four linear forms** `x, x+y, x−y, y` | `L : Fin 4 → (ZMod 3 × ZMod 3) → ZMod 3` | `L 0 v = v₁`, `L 1 v = v₁+v₂`, `L 2 v = v₁−v₂`, `L 3 v = v₂` |
| the four lines | `line`, `mem_line` | `line i = univ.filter (L i · = 0)` |
| covering | `L_cover_aux` | `v ≠ 0 → L 0 v = 0 ∨ L 1 v = 0 ∨ L 2 v = 0 ∨ L 3 v = 0` |
| separation | `L_unique_aux` | `v ≠ 0 → L i v = 0 → L j v = 0 → i = j` |
| **exactly one line through each nonzero class** | `existsUnique_zero` | `∀ v ≠ 0, ∃! i : Fin 4, L i v = 0` |
| the lines explicitly | `line_zero`, `line_one`, `line_two`, `line_three` | `{0,(0,1),(0,2)}`, `{0,(1,2),(2,1)}`, `{0,(1,1),(2,2)}`, `{0,(1,0),(2,0)}` |
| each is a line of 3 classes | `lines_card` | `(line i).card = 3` |
| the four lines exhaust `(ℤ/3)²` | `lines_union` | `line 0 ∪ line 1 ∪ line 2 ∪ line 3 = univ` |
| the nonzero parts are pairwise disjoint | `lines_disjoint`, `lines_disjoint'` | `(line i \ {0}) ∩ (line j \ {0}) = ∅`, `Disjoint …` |
| `M` permutes the four lines | `L_zero_comp_Mact` … `L_three_comp_Mact`, `Mact_mem_line_zero` … `Mact_mem_line_three` | `x∘M = x+y`, `(x+y)∘M = −x`, `(x−y)∘M = −y`, `y∘M = x−y` |
| `M² = −1`, `M⁴ = 1` on `(ℤ/3)²` as an action | `Mact_sq`, `Mact_pow_four`, `Mact_sq_mem_line` | `Mact (Mact v) = −v`; `M²` fixes every line |
| the action is the matrix action | `toVec_Mact` | `toVec (Mact v) = M3.mulVec (toVec v)` |
| `cor:phi`: `M` has order `3` on the three nonzero classes mod `2` at `φ` | `M2phi_orderOf`, `M2phi_transpose_cycle`, `M2phi_eq_cast` | `orderOf M2phi = 3`; `(1,0) ↦ (1,1) ↦ (0,1) ↦ (1,0)` under `Mᵀ` |
| `rem:s8`: at `√8`, `M ≡ [[1,0],[1,1]] (mod 2) ≠ 1`, yet `(-1)^{n₄}` has `h = 1` and `(-1)^{n₀}` has `h = 2` | `M8`, `M8_mod_two_ne_one`, `M8_transpose_fixes_e10`, `M8_transpose_ord_n0` | `M8 = !![3,8;1,3]`; `M8ᵀ` fixes `(1,0)`, swaps `(0,1) ↔ (1,1)` |

## Fidelity notes (no weakening)

1. **`N(Mx) = Nx`.** Stated in three coordinate-free-enough ways: on pairs (`N_MactZ`), as
   a matrix–vector product with the literal matrix `MZ = !![1,1;1,2]` (`Nv_mulVec`), and for
   every power `M^k` (`Nv_pow_mulVec`, `N_pow`). There is no restriction on `x ∈ ℤ²`; the
   pair form and the column form are both fully general.
2. **"The four linear forms vanish on four lines that partition the nonzero classes."**
   Formalised literally: *every* nonzero class `v` satisfies `∃! i : Fin 4, L i v = 0`
   (`existsUnique_zero`), with the four lines exhibited as `Finset`s of cardinality `3`
   (origin `+` two nonzero classes, `lines_card`), covering all of `(ℤ/3)²` (`lines_union`)
   with pairwise disjoint nonzero parts (`lines_disjoint`). Nothing is left implicit: the
   four lines are listed elementwise in `line_zero`–`line_three`.
3. **"`M² = −1` and `M⁴ = 1` as matrices."** `M3_sq : M3 * M3 = -1` and
   `M3_pow_four : M3 ^ 4 = 1` in `Matrix (Fin 2) (Fin 2) (ZMod 3)`, where `-1` is the
   matrix `−(1 : Matrix …)`. That `−1 ≠ 1` in `ZMod 3` is used to record that the order is
   exactly `4` (`M3_orderOf`), so the statement is not vacuous there.
4. **Extra material (true and in the note, not required by T1).** The multiplicativity of
   `N` (`N_mul`) gives the conceptual proof that `M` is multiplication by the norm-`1` unit
   `φ² = 1 + φ`; the mod-`2` linear algebra of `cor:phi` and `rem:s8` is included because
   it is pure `2 × 2` matrix algebra. These are labelled as such in the file's comments.
5. **Not claimed / not formalised here.** The analytic statements attached to the same
   algebra in the note — the ladder decomposition `thm:staircase`, the staircase period
   `h_ε · Δ` of `cor:period` (only its linear-algebra core mod `2` is done), the four-atom
   law `thm:fouratom`, and the `q^{-6}` law `thm:q6` — are other targets and are not claimed
   in this file. No statement in this file is a weakened stand-in for them.
