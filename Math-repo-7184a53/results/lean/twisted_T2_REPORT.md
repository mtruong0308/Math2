# T2 report — the exact `φ` values as finite algebra

**Deliverable** `results/lean/twisted_T2.lean` (working copy, identical:
`.ultramath/smxo2eb10/m2/twisted_T2.lean`; run transcript:
`.ultramath/smxo2eb10/m2/audit_T2.txt`)
**Target** T2 (the exact `φ` values: the weighted symmetrisation, the constants
`c = −727/729`, `(1+3c)/4 = −121/243`, the defect, `ρ(1_{3∣n₄})`, `61/243`).
**Namespace** `TwistedPhiValues`.

**Status: complete.** T2 (i) and T2 (ii) are formalised as stated, together with the note's
`cor:phi` (the golden-ratio column) at the paper's strength. Zero `sorry`, zero `admit`, no new
`axiom`.

## Verification

Run from the project root (Mathlib prebuilt, `LEAN_PATH` already set):

```
$ lean results/lean/twisted_T2.lean     # exit 0, ~4.2 s, no warnings
```

`#print axioms` on all 29 main declarations (audit block at the end of the file) gives exactly
`[propext, Classical.choice, Quot.sound]` in every case; no declaration depends on `sorryAx`.
`grep` for `sorry`, `admit` and `axiom` in the file: 0 hits (the only occurrences of the word
"axioms" are the `#print axioms` audit lines).

## What is proved, and where it is in the paper

Notation: `M_x, M_xy, M_xm, M_y` are the masses `w` gives to the four lines
`Lx = ker x`, `Lxy = ker(x+y)`, `Lxm = ker(x−y)`, `Ly = ker y` of `(ℤ/3)²`.

| Brief / paper | Lean name | Statement |
|---|---|---|
| T2 (i), the four lines | `Lx_eq_ker`, `Lxy_eq_ker`, `Lxm_eq_ker`, `Ly_eq_ker` | `g ∈ Lx ↔ g ≠ 0 ∧ g₁ = 0`, … (the kernels, minus `0`) |
| the four lines are two-element sets | `Lx_card` … `Ly_card`, `nzClasses_card` | `(Lx).card = 2`, …, `nzClasses.card = 8` |
| they partition the eight nonzero classes | `lines_union`, `lines_disjoint12`, `lines_disjoint123`, `lines_disjoint1234`, `existsUnique_line`, `nzClasses_eq_erase` | union `= nzClasses = univ \ {0}`, pairwise disjoint, each nonzero class on exactly one line |
| T2 (i), mass identity | `lineMass_partition`, `lineMass_partition'` | `M_x + M_xy + M_xm + M_y = ∑_{g ∈ nz} w g` (and `= ∑_g w g` when `w 0 = 0`) |
| T2 (i), the symmetrised value | `symmetrised_value`, `symmetrised_eq_half_total` | if `M_x + M_xy + M_xm + M_y = 1` then `½[(M_x+M_xy)+(M_xm+M_y)] = ½` |
| T2 (i), with `w ≥ 0`: the masses are probabilities | `pair_sums_bounds`, `symmetrised_value_of_probability`, `lineMass_le_one` | pair sums in `[0,1]`, each line mass `≤ 1` |
| `(1+3c)/4` at `c = −727/729` | `symmetrised_value_at_cPhi` | `(1 + 3·(−727/729))/4 = −121/243` |
| `c` from the `q⁻⁶` law | `cPhi_eq` | `c = 2·3⁻⁶ − 1` |
| T2 (ii), the defect | `rhoTwist_eq_sym_plus_defect` | `ρ(ε) = (1+3c)/4 + (728/729)(P − ½)` |
| T2 (ii), `ρ(1_{3∣n₄})` | `rhoTwist_eq_two_rhoInd_sub_one` | `ρ(ε) = 2 ρ(1_{3∣n₄}) − 1` (linearity in the twist) |
| T2 (ii), `61/243` | `rhoInd_half`, `sixtyOne` | `ρ(1_{3∣n₄}) = 61/243 = (1 − 121/243)/2` at `P = ½` |
| T2 (ii), `P ∈ [0,1]` | `rhoInd_bounds`, `defect_bounds`, `rhoTwist_bounds`, `rhoTwist_eq_sym_iff` | `0 ≤ ρ(1_{3∣n₄}) ≤ 1`, `|defect| ≤ 364/729`, `−727/729 ≤ ρ(ε) ≤ 1/729`, equality `−121/243 ↔ P = ½` |
| the values are *derived*, not posited | `massValue_two_level`, `massValue_twistClass_eq_rhoTwist`, `massValue_indClass_eq_rhoInd`, `massValue_twistClass_of_quarter` | for `P = 2 M_x`: `ρ(ε) = M_x + (1−M_x)c = (728P − 727)/729`, `ρ(1_{3∣n₄}) = M_x + (1−M_x)/729 = (364P+1)/729`; at `M_x = ¼` the value is `−121/243` |
| `cor:phi`: `M` has order 3 mod 2 | `Mcls_cube`, `Mcls_cycle`, `Mcls_10`, `Mcls_11`, `Mcls_01` | `M³ = 1` on `(ℤ/2)²`; `M` is the 3-cycle `(1,0) ↦ (1,1) ↦ (0,1) ↦ (1,0)` |
| primitive vectors avoid `(0,0) mod 2` | `primitive_class_ne_zero` | `Int.gcd a b = 1 → ((a : ZMod 2), (b : ZMod 2)) ≠ 0`, so `p(0) = 0` |
| `cor:phi`: `q(g) = ⅓` on `g ≠ 0` | `qavg_zero`, `qavg_ne_zero` | `q(0) = 0`, `q(g) = 1/3` for `g ≠ 0`, for any `p ≥ 0`, `p 0 = 0`, `∑ p = 1` |
| `cor:phi`: `c = (1/64, 21/64, 21/64, 21/64)` | `phi_atoms`, `atom_zero_eq`, `atom_ne_zero_eq` | `c(0) = 1/64`, `c(g) = 21/64` (`g ≠ 0`), `c ≥ 0`, `∑_g c(g) = 1` |
| `cor:phi`: `ρ(χ) = −5/16` | `phi_rho_character`, `phi_rho_trivial`, `sum_chi_nontriv` | `ρ(χ) = −5/16` for the three nontrivial characters, `ρ(1) = 1` |
| `cor:phi`: `ρ((−1)^{Q₀}) = −31/32` | `phi_rho_Q0`, `epsQ0_eq` | `ρ((−1)^{Q₀}) = −31/32` via `(−1)^{Q₀} = ½(χ₁₁ + χ₀₁ + χ₁₀ − 1)` |
| `thm:fouratom`, the "sharpest check", at `φ` | `phi_four_atom_check` | `ρ(1) + ρ(χ₁₀) + ρ(χ₀₁) + ρ(χ₁₁) = 1/16` (`1 − 3·5/16`) |

## Proof structure

* **Part 1.** The four lines are `Finset`s of the eight nonzero classes; every set-theoretic fact
  (`lines_union`, disjointness, `existsUnique_line`, the cardinalities) is a decidable statement
  over the finite type `ZMod 3 × ZMod 3` and is closed by `decide`/`decide +revert`.  The mass
  identity is `Finset.sum_union` chained over the disjoint union; `symmetrised_value` is then one
  `linarith`/`norm_num` step, and the probability bounds come from `Finset.sum_le_sum_of_subset_of_nonneg`
  and nonnegativity of the summands.
* **Part 2.** All constants are rational identities in `ℝ` closed by `ring`/`norm_num`/`nlinarith`.
  The interesting direction is `rhoTwist_eq_sym_iff` (`ρ = −121/243 ⟺ P = ½`), from
  `728 P − 727 = 729·(−121/243) = −363`.  The bridge from the four-line masses to the formulas is
  `massValue_two_level`: a class function with values `a` on `Lx` and `b` off it has
  mass-weighted value `a M_x + b (M_xy + M_xm + M_y)`, proved by splitting the sum over the
  partition `nzClasses = Lx ∪ (Lxy ∪ (Lxm ∪ Ly))` (`sum_over_partition`).  Substituting
  `(a,b) = (1,c)` and `(a,b) = (1,3⁻⁶)` gives the two formulas of T2 (ii) in terms of `P = 2M_x`.
* **Part 3.** `(ℤ/2)²` is enumerated by `univ_G2`/`sum_univ_G2` (four terms), the cycle structure
  of `M` is `decide`, and `qavg_ne_zero` is a three-case computation (`p g + p (Mg) + p (M²g) = 1`
  because `{g, Mg, M²g}` is the set of the three nonzero classes).  The character sums expand over
  the four classes; the only input is `∑_{g ≠ 0} χ(g) = −1` for nontrivial `χ`
  (`sum_chi_nontriv`).  `epsQ0_eq` is a four-case `simp; norm_num`, and `phi_rho_Q0` is linearity
  plus `phi_rho_character` at the three nonzero `a`.  `(1 : ZMod 2) + 1 = 0` and
  `(1 : ZMod 2) ≠ 0` are registered as local `@[simp]` lemmas so that the concrete character
  evaluations normalise (`decide` alone does not reduce `if`-conditions over `ℝ`).

## Fidelity notes (no weakening)

1. **T2 (i) as stated.** The statement is proved for *arbitrary* weights `w : (ℤ/3)² → ℝ` (not only
   nonnegative ones); nonnegativity is only used for the accompanying probability bounds
   (`pair_sums_bounds`, `symmetrised_value_of_probability`).  The four lines are the kernels of
   `x, x+y, x−y, y` and are proved to partition the eight nonzero classes, so "the four line
   masses" is well defined and sums to the total mass.
2. **The parameter `P` of T2 (ii).** The note does not print the constants `727, 728, 364, 61/243`;
   they are the level-3 counterpart of `cor:phi`, with the `q⁻⁶` law (`3⁻⁶ = 1/729`) in place of
   the `2⁻⁶ = 1/64` atom.  The file does not posit the affine family: it derives it from the
   four-line masses (`massValue_two_level`) and the `q = 3` ray values `1` on `3 ∣ n₄` and
   `c = 2·3⁻⁶ − 1 = −727/729` off it — exactly the values T3's `ray_average_normalised`
   (`results/lean/twisted_T3.lean`, member m4) computes.  The two formulas of T2 (ii) are then
   consistent for every `P` because `ρ(ε) = 2ρ(1_{3∣n₄}) − 1`
   (`rhoTwist_eq_two_rhoInd_sub_one`); the identification with the masses is `P = 2 M_x`
   (`massValue_twistClass_eq_rhoTwist`).  For `P ∈ [0,1]` the file proves the ranges:
   `ρ(1_{3∣n₄}) ∈ [1/729, 365/729] ⊂ [0,1]` and `ρ(ε) ∈ [−727/729, 1/729]`.
3. **The paper's printed values at `r = φ`.** `twisted.tex` §7 prints `ρ(ε ∘ M) = −0.4979424…`
   and `ρ(ε) = −0.9877249…`.  The first is `−121/243 = −0.497942386…` to all printed digits, and
   it is the *symmetrised* (equidistributed, `M_x = ¼`) value `(1+3c)/4` of this file
   (`massValue_twistClass_of_quarter`).  The second is a limit value of the note's cone sums and
   is not a value of the four-atom list `{1, 11/32, −5/16, −31/32}`; within the affine family it
   would correspond to `P ≈ 0.0095447`, `M_x ≈ 0.0047724`.  The file does not claim to reproduce
   that number — T2 (ii), as scoped, is the affine family in `P`, and the file proves it.
4. **What is *not* in this file.** The analytic meaning of `ρ` (the cone-sum limit, the ladder
   decomposition `thm:staircase`, existence `thm:existence`) is not formalised here: T2 is the
   finite-algebra core, and the theorems of Parts 1–2 are stated in terms of the four line masses,
   which is the weight input those theorems supply.  `cor:phi` (Part 3) *is* formalised at the
   paper's strength: `p` is an arbitrary probability on the four classes mod 2 with `p(0) = 0`
   (and `p(0) = 0` is forced for a primitive-ladder density by `primitive_class_ne_zero`), and the
   four-atom weight, the three character values and `ρ((−1)^{Q₀})` are then theorems, not
   hypotheses.
