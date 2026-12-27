# Report — member m5 (direction d4): zero structure of `riemannZeta`

**Files in this directory**

| file | contents |
|---|---|
| `zero_structure.lean` | the Lean 4 formalisation (537 lines, namespace `ZetaZeroStructure`) |
| `zero_structure.out` | captured stdout of `lean zero_structure.lean` (the 33 `#print axioms` lines) |
| `m1_weil_positivity.lean` | verbatim copy of the previous-swarm m1 snapshot, kept for comparison only (not modified) |
| `REPORT.md` | this report |

**Exact rebuild command**

```bash
cd /workspace/nucleus/work/projects/p-c6a1dcc3e5bb4da2af0a733bdeb9dfe5/repo/.ultramath/smxv44sf4/m5
timeout 600 lean zero_structure.lean
```

Result: **exit 0**, no warnings, ~3–4 s (Lean 4.33.1, prebuilt Mathlib on `LEAN_PATH`).
`zero_structure.lean` contains no `sorry`, `admit`, `native_decide` or `axiom`
(the only matches for those words are in comments / `#print axioms`).

**Axiom audit.** All 33 audited declarations report exactly
`[propext, Classical.choice, Quot.sound]` (printed with `set_option pp.fullNames true`;
the full verbatim output is in `zero_structure.out`):

```
'ZetaZeroStructure.zeta_eq_zero_imp_trivial_or_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.zeta_eq_zero_of_re_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.zeta_eq_zero_iff_of_re_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.riemannZeta_ne_zero_of_re_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.trivial_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.nontrivialZero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.NontrivialZero.re_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.NontrivialZero.re_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.riemannZeta_one_sub_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.NontrivialZero.one_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.nontrivialZero_one_sub_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.NontrivialZero.conj' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.nontrivialZero_conj_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.NontrivialZero.one_sub_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.RiemannHypothesis.re_eq_half_of_nontrivialZero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.RiemannHypothesis.eq_half_add_I_im' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.RiemannHypothesis.one_sub_eq_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.RiemannHypothesis.conj_eq_one_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.RiemannHypothesis.eq_half_of_conj_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.RiemannHypothesis.eq_half_of_im_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.riemannHypothesis_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.riemannHypothesis_iff_nontrivialZero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.mem_zerosInBall' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.mem_zerosInStrip' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.finite_nontrivialZeros_im_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.RiemannHypothesis.nontrivialZero_iff_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.RiemannHypothesis.conj_ne_self_of_ne_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.mem_zerosInStrip_conj_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.RiemannHypothesis.norm_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.RiemannHypothesis.mem_zerosInBall_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.RiemannHypothesis.zerosInBall_filter_eq_zerosInStrip' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.RiemannHypothesis.conj_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaZeroStructure.RiemannHypothesis.zerosInBall_filter_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 1. What this file proves (all unconditional unless `RiemannHypothesis` appears as a hypothesis)

Notation: `ζ = riemannZeta`, `Re s = s.re`, `Im s = s.im`.  All statements are in
`namespace ZetaZeroStructure`.

### 1.1 The note's `NontrivialZero` predicate

```lean
def NontrivialZero (ρ : ℂ) : Prop :=
  ρ ∈ riemannZetaZeros ∧ ρ ≠ 1 ∧ ¬ ∃ n : ℕ, ρ = -2 * (n + 1)
```

This is character-for-character the same definition as `WeilPositivity.NontrivialZero`
of the m1 snapshot (`m1_weil_positivity.lean`); it matches the note's zero set
(`kk-weil-explicit-formula.md` §1: "ρ its non-trivial zeros", and (4.1)–(4.2)),
and the audit checklist (`kk-lean-audit.md` §3.2, rows "trivial zeros", "s = 1").
Projections: `NontrivialZero.zeta_eq_zero`, `NontrivialZero.ne_one`,
`NontrivialZero.ne_trivial`.

### 1.2 Location of the zeros of `ζ` (trivial zeros and the critical strip)

| declaration | statement | note / audit item |
|---|---|---|
| `zeta_eq_zero_imp_trivial_or_strip` | `ζ s = 0 → (∃ n : ℕ, s = -2*(n+1)) ∨ (0 < s.re ∧ s.re < 1)` | zero-location theorem behind the note's "non-trivial zeros" (§1), audit §3.2 "trivial zeros" |
| `zeta_eq_zero_of_re_nonpos` | `ζ s = 0 → s.re ≤ 0 → ∃ n, s = -2*(n+1)` | trivial zeros are the only zeros with `Re ≤ 0` |
| `zeta_eq_zero_iff_of_re_nonpos` | `s.re ≤ 0 → (ζ s = 0 ↔ ∃ n : ℕ, s = -2*(n+1))` | "trivial zeros exactly the negative even integers" |
| `riemannZeta_ne_zero_of_re_nonpos` | `s.re ≤ 0 → (¬∃ n, s = -2*(n+1)) → ζ s ≠ 0` | zero-free away from the trivial zeros |
| `trivial_zero_iff` | `ζ s = 0 ∧ s.re ≤ 0 ↔ ∃ n : ℕ, s = -2*(n+1)` | same, clean form |
| `nontrivialZero_iff` | `NontrivialZero ρ ↔ ζ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1` | **the note's `NontrivialZero` = zeros in the open critical strip** |
| `NontrivialZero.re_pos`, `NontrivialZero.re_lt_one` | both directions of the strip constraint | audit §3.2 "trivial zeros / s = 1" |
| `riemannHypothesis_iff` | `RiemannHypothesis ↔ ∀ s, ζ s = 0 → (∃ n, s = -2*(n+1)) ∨ s.re = 1/2` | equivalent form of Mathlib's `RiemannHypothesis` |
| `riemannHypothesis_iff_nontrivialZero` | `RiemannHypothesis ↔ ∀ ρ, NontrivialZero ρ → ρ.re = 1/2` | same, restricted to the note's zero set |

Proof ingredients are Mathlib lemmas only: `riemannZeta_ne_zero_of_one_le_re`
(`Mathlib/NumberTheory/LSeries/Nonvanishing.lean:411`), `riemannZeta_one_sub`
(`Mathlib/NumberTheory/LSeries/RiemannZeta.lean:178`),
`riemannZeta_neg_two_mul_nat_add_one` (`RiemannZeta.lean:173`),
`riemannZeta_zero` (`RiemannZeta.lean:151`), `Complex.Gamma_ne_zero`
(`Mathlib/Analysis/SpecialFunctions/Gamma/Beta.lean:427`), `Complex.cos_eq_zero_iff`
(`Mathlib/Analysis/SpecialFunctions/Trigonometric/Complex.lean:33`),
`Complex.cpow_ne_zero_iff` (`Mathlib/Analysis/SpecialFunctions/Pow/Complex.lean:49`).
No Hadamard product or explicit formula is used.

### 1.3 Symmetries of the zero set

| declaration | statement | note / audit item |
|---|---|---|
| `riemannZeta_one_sub_eq_zero_iff` | `0 < s.re → s.re < 1 → (ζ (1 - s) = 0 ↔ ζ s = 0)` | functional equation on the critical strip |
| `NontrivialZero.one_sub` | `NontrivialZero ρ → NontrivialZero (1 - ρ)` | note R3 proof: "The zeros are symmetric under ρ ↦ 1 − ρ" |
| `nontrivialZero_one_sub_iff` | `NontrivialZero (1 - ρ) ↔ NontrivialZero ρ` | involution |
| `NontrivialZero.conj` | `NontrivialZero ρ → NontrivialZero (conj ρ)` | conjugation symmetry `riemannZeta_conj` (`Mathlib/NumberTheory/Harmonic/ZetaAsymp.lean:458`) |
| `nontrivialZero_conj_iff` | `NontrivialZero (conj ρ) ↔ NontrivialZero ρ` | involution |
| `NontrivialZero.one_sub_conj` | `NontrivialZero ρ → NontrivialZero (1 - conj ρ)` | fourth symmetry (Klein four-group orbit `{ρ, 1-ρ, conj ρ, 1-conj ρ}`) |

### 1.4 Consequences of Mathlib's `RiemannHypothesis` (`hRH : RiemannHypothesis`)

| declaration | statement | note / audit item |
|---|---|---|
| `RiemannHypothesis.re_eq_half_of_nontrivialZero` | `NontrivialZero ρ → ρ.re = 1/2` | note §1/§4.1: "under RH ρ = 1/2 + iγ" |
| `RiemannHypothesis.eq_half_add_I_im` | `NontrivialZero ρ → ρ = 1/2 + I * ρ.im` | same |
| `RiemannHypothesis.nontrivialZero_iff_exists` | `NontrivialZero ρ ↔ ∃ γ : ℝ, ρ = 1/2 + I*γ ∧ ζ(1/2 + I*γ) = 0` | parametrisation of the zero set on the critical line |
| `RiemannHypothesis.one_sub_eq_conj` | `NontrivialZero ρ → 1 - ρ = conj ρ` | pairing `1/2+iγ ↔ 1/2−iγ`; note (4.2)'s factor 2 |
| `RiemannHypothesis.conj_eq_one_sub` | `NontrivialZero ρ → conj ρ = 1 - ρ` | same |
| `RiemannHypothesis.eq_half_of_conj_eq` | `NontrivialZero ρ → conj ρ = ρ → ρ = 1/2` | `γ = 0` term enters the zero sum once |
| `RiemannHypothesis.eq_half_of_im_eq_zero` | `NontrivialZero ρ → ρ.im = 0 → ρ = 1/2` | same |
| `RiemannHypothesis.conj_eq_self_iff` | `NontrivialZero ρ → (conj ρ = ρ ↔ ρ = 1/2)` | same |
| `RiemannHypothesis.conj_ne_self_of_ne_half` | `NontrivialZero ρ → ρ ≠ 1/2 → conj ρ ≠ ρ` | distinct conjugate pair for `γ ≠ 0` |

### 1.5 Truncation geometry: closed ball vs the note's vertical strip `|Im ρ| ≤ T`

| declaration | statement | note / audit item |
|---|---|---|
| `zerosInBall`, `mem_zerosInBall` | the finite Finset of all zeros in the closed disc `|ρ| ≤ T` (as in m1's snapshot, via `IsCompact.inter_riemannZetaZeros_finite`) | audit §3.2 "absolute convergence vs symmetric limit" |
| `zerosInStrip`, `mem_zerosInStrip` | finite Finset of the **nontrivial** zeros with `|Im ρ| ≤ T` (`ρ ∈ zerosInStrip T ↔ NontrivialZero ρ ∧ |ρ.im| ≤ T`); valid because `0 < Re ρ < 1` puts them in `closedBall 0 (max T 0 + 1)` | note §1: symmetric limit `lim_{T→∞} Σ_{|γ| ≤ T}` |
| `finite_nontrivialZeros_im_le` | `Set.Finite {ρ : ℂ | NontrivialZero ρ ∧ |ρ.im| ≤ T}` | the strip partial sums have finite support |
| `mem_zerosInStrip_conj_iff` | `conj ρ ∈ zerosInStrip T ↔ ρ ∈ zerosInStrip T` | strip truncation is conjugation-invariant |
| `RiemannHypothesis.norm_sq_eq` | `NontrivialZero ρ → ‖ρ‖^2 = 1/4 + ρ.im^2` | under RH the disc modulus is `√(1/4+γ²)` |
| `RiemannHypothesis.mem_zerosInBall_iff` | under RH and `T ≥ 1/2`: `ρ ∈ zerosInBall T ∧ NontrivialZero ρ ↔ NontrivialZero ρ ∧ |ρ.im| ≤ √(T² - 1/4)` | **closes audit caveat (ii) (ball vs strip) under RH** |
| `RiemannHypothesis.zerosInBall_filter_eq_zerosInStrip` | under RH and `T ≥ 1/2`: `(zerosInBall T).filter NontrivialZero = zerosInStrip (√(T² - 1/4))` | Finset identity of the two truncations |
| `RiemannHypothesis.zerosInBall_filter_eq_empty` | under RH and `T < 1/2`: `(zerosInBall T).filter NontrivialZero = ∅` | all nontrivial zeros satisfy `|ρ| ≥ 1/2` under RH |

---

## 2. What is hypothesised vs. proved

* **Proved unconditionally:** every declaration in §1.1–§1.3 and §1.5 that does not
  mention `RiemannHypothesis`.
* **Conditional on Mathlib's `RiemannHypothesis` (as intended):** the declarations of
  §1.4 and the RH-conditional ones in §1.5 (`norm_sq_eq`, `mem_zerosInBall_iff`,
  `zerosInBall_filter_eq_zerosInStrip`, `zerosInBall_filter_eq_empty`).  They are
  implications with `hRH : RiemannHypothesis` as an explicit argument; no new named
  hypotheses, axioms or conjectures are introduced.
* **Not claimed / not proved here:** `RiemannHypothesis` itself; Weil's converse
  (`WeilConverse`); the explicit formula (3.1)/(3.2)/(4.7); the archimedean identity
  (4.3); the convergence of the zero sum (`WeilConvergence`); zero multiplicity;
  simplicity of zeros; any definition of `Q(f)`.

## 3. Audit caveats from `kk-lean-audit.md` §4 addressed

* **trivial zeros / `s = 1` (audit §3.2):** `nontrivialZero_iff` shows the note's
  `NontrivialZero` is exactly `ζ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1`; in Mathlib `ζ 1 ≠ 0`
  (`riemannZeta_one_ne_zero`), so the `ρ ≠ 1` clause is redundant among zeros but kept
  to match the note.  The trivial zeros are exactly `-2*(n+1)` (`trivial_zero_iff`).
* **ball vs strip (audit §4 caveat (ii)):** the ball cutoff of the m1 snapshot and the
  note's strip cutoff `|γ| ≤ T` are reconciled under RH by
  `zerosInBall_filter_eq_zerosInStrip` (`T ↔ √(T² − 1/4)`), and `zerosInStrip` gives
  the finite support of the note's strip truncation without RH.
* **`γ = 0` contribution:** `RiemannHypothesis.eq_half_of_im_eq_zero` /
  `conj_eq_self_iff` show a conjugation-fixed nontrivial zero is exactly `1/2`
  (only under RH; whether `ζ(1/2) = 0` is not decided, so the term is kept as a case).
* **not addressed (other directions):** zero multiplicity (caveat (i), direction d1),
  explicit formula (caveat (iii)–(iv), directions d2/d3), `WeilConvergence`.

## 4. Compatibility with the m1 snapshot

`ZetaZeroStructure.NontrivialZero` is definitionally equal to
`WeilPositivity.NontrivialZero` (same body; verified by `rfl` in a temporary
concatenation of `m1_weil_positivity.lean` and `zero_structure.lean`, compiled exit 0,
temp file deleted).  In the same concatenation
`ZetaZeroStructure.RiemannHypothesis.zerosInBall_filter_eq_zerosInStrip hRH hT` was
checked to have type
`(WeilPositivity.zerosInBall T).filter (fun ρ => WeilPositivity.NontrivialZero ρ) =
 ZetaZeroStructure.zerosInStrip (Real.sqrt (T ^ 2 - 1 / 4))`,
so the strip-truncation finiteness can be used directly to restate the m1 snapshot's
`Qtrunc` in the note's `|γ| ≤ T` convention.

## 5. Honest limitations

* The set `{s : ℂ | ζ s = 0 ∧ |s.im| ≤ T}` of **all** zeros (including trivial ones)
  is **infinite** for `T ≥ 0` (every trivial zero `-2(n+1)` has imaginary part `0`);
  only the nontrivial-zero strip set (`finite_nontrivialZeros_im_le`) is finite.  The
  file states only the correct version.
* The ball/strip identification is conditional on RH (`hRH`); without RH the m1 ball
  includes trivial zeros for `T ≥ 2` and the relation `|ρ|² = 1/4 + γ²` fails.
* The file uses Mathlib's `RiemannHypothesis` verbatim
  (`∀ s, ζ s = 0 → ¬∃ n, s = -2*(n+1) → s ≠ 1 → s.re = 1/2`); it does not reprove or
  restate the analytic number theory of `ζ` beyond the elementary zero-location facts
  derived from the functional equation.
