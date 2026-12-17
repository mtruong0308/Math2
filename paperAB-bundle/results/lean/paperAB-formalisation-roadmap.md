# Formalisation roadmap and time estimate: Papers A and B

*Written 17 December 2026 at commit `c1ce8af`; status snapshot from
`results/lean/` and `results/lean_sweep.txt` on disk. Estimates are for the
workflow used so far: one coordinator plus 8-member Ultramath swarms
(`deepseek/deepseek-v4.1-flash`, max reasoning) on the shared VM, with Lean 4.33.1
/ Mathlib and the project's acceptance standard (exit 0, no `sorry`/`admit`/
`native_decide`, `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`,
statements checked against the paper).*

The two papers:

| | source | pages | theorem-like statements |
|---|---|---:|---:|
| Paper A | `results/tex/signature-mod8.tex` | 20 | 21 (+ 1 definition) |
| Paper B | `results/tex/splitting-autlift.tex` | 25 | 27 |

## 1. What is formalised (commit `c1ce8af`)

`results/lean/` holds 86 Lean files, 164,492 lines in all; 129,942 of those
belong to the earlier `twisted-open` formalisation. The Paper A / Paper B
development is 10,243 lines in seven files:

| file | lines | covers | not covered |
|----------------------------------|--------:|----------------------------------------|-----------------------------------|
| `PaperA_Core.lean` | 7541 | Paper A §2: `QZ`, `polar`, `IsQuadraticForm`, `IsNonDegenerate`, `IsFiniteMetricGroup`, Gauss sums `gaussSum`/`tau`, `HasPhase`, `zeta8`, WP1–WP5 (`hasPhase_exists`, `tau_pow_eight`, Wall–Durfee `exists_wallDurfee_decomposition`, odd-prime diagonalisation `exists_orthogonal_cyclic_decomposition`, block Gauss sums), Prop 2.2 block values (`hasPhase_C_block`/`E`/`F`), Prop 2.3 parity law (`parity_law`), F₁/E₁ small forms, block re-couplings, partial Adams twists (`twist_C_block`, `twist_C1_sign`, `twist_E_iso`, `tensor_O311_two/four`) | Witt-group identities ψ_n(v)=nv, ψ_n(k)=(n−ε(n))u+k (in progress); Prop N (order-12 form) |
| `PaperA_Glueing.lean` | 291 | Paper A §3 matrix model: `EvenGram`, `bform`, `qform` and their identities | glueing/overlattice construction (Thm C3), Milgram congruence σ(L) ≡ c(A_L) mod 8, Thm C1/C2, explicit E₈ checks |
| `PaperB_Core.lean` | 488 | Paper B §1: `EvenLattice`, `dualLattice`, discriminant form `discForm`, polar identities | non-degeneracy of the polar form; `O(L)`, `Q = Aut(A_L,q_L)`, π, exact sequence (1.1), `PiSurjective`, `Splits` |
| `PaperB_FiniteMetric.lean` | 391 | Paper B §2–§3 abstract core: `QAut`, Prop 3.1 abstract (`splits_of_C2`), Prop 3.2 (`v4_split_iff`) | identification `QAut q ≃ Aut(A_L,q_L)`, non-degeneracy of q |
| `PaperB_Rank1.lean` | 393 | Paper B Thm 5.1 root-set counting: `RootSet`, `#RootSet(p^a) = 2`, `#RootSet(2^e) = 4` (e ≥ 3) | isometry group Q of ⟨N⟩ and its order, image order of O(⟨N⟩), surjectivity criterion, first failures |
| `PaperB_SectionCounts.lean` | 1006 | Paper B §8 Prop 8.1(1)–(2) in group-theoretic form: `invCount`, `card_sections_prodC2`, signed-permutation model | identification of O(A_n), O(D_n) with these models; remaining items of Prop 8.1 |
| `PaperB_Carry.lean` | 133 | Paper B §9 Prop 9.1 partial: `carryEps`, `carry_identity`, 2-cocycle, parity obstruction | Gauss-sum evaluations c(x)=2, c(y)=6 and minimal ranks; Thm 9.2 |

By difficulty-weighted content the coverage is small: §2 of Paper A is the most
Mathlib-friendly part, and the remaining sections contain the lattice theory and
the computer-assisted classifications.

## 2. Calibration

- On 17 December 2026, 09:50–16:55 (≈7.5 h wall-clock, 13 commits), Paper A §2
  grew from 515 to 7541 lines: ≈7,000 lines of Lean and WP1–WP5 + Prop 2.2/2.3
  + corollaries, with one coordinator and several swarm runs. That is the
  throughput unit used below: **one medium section per coordinator-day**.
- For comparison, the already formalised 15-page analysis paper `twisted-open`
  (`results/tex/twisted-open.tex`, 24 numbered statements) is 129,942 lines of
  Lean across ~30 files in `results/lean/`.
- §2 is the easiest part (finite abelian groups, `ZMod`, Gauss sums). The cost
  per theorem rises sharply in §§3–9, where new lattice / genus / root-system
  libraries and verified finite computations are needed.

## 3. Estimate — Paper A (`signature-mod8.tex`)

Unit: coordinator-weeks (5 days of the workflow above); "months" = 4 such weeks.

| section | content | estimate |
|--------------|----------------------------------------------------|--------------:|
| §2 remainder | Witt group W_pt(2), Adams twists, Prop N | 0.2–1 wk |
| §3 | lattice matrix model, discriminant forms, Thm C1–C3, Milgram congruence | 4–8 wks |
| §4 | s_min, signature spectrum, Prop cyclic | 4–8 wks |
| §5 | obstructions O1, O2, re-couplings, Prop N | 0.3–1 wk (O2(1) rides on §3) |
| §6 | carry cocycle and defect τ | 2–4 wks |
| §7 | higher Gauss sums / Kawauchi–Kojima (Q2) | 3–6 wks |
| §8 | 2-adic Hermitian/Brown lift (Q3) | 4–8 wks |
| §9 | anti-isometries, Witt cancellation, lifting (Q5), order-128 search | 4–10 wks |
| §10–12 | computations and certificates | 4–10 wks |
| **total** | | **≈ 25–55 wks (6–13 months)** |

## 4. Estimate — Paper B (`splitting-autlift.tex`)

| section | content | estimate |
|--------------|----------------------------------------------------|--------------:|
| §1–3 | preliminaries, discriminant form, structural splitting criteria | 2–4 wks |
| §4 | Kneser–GHS stable range | 8–20 wks |
| §5 | ADE/root systems, surjectivity failures, rank-2 | 8–16 wks |
| §6 | non-split family L_p | 4–10 wks |
| §7 | Q = C₂ classification, definite genera, rank-8 det-9, E₈ index-4, rank-17/23 searches | 12–30 wks |
| §8 | exact section counts and conjugacy | 4–8 wks |
| §9 | carry data and Aut-lift obstruction | 4–8 wks |
| appendices | verified computation certificates | 8–24 wks |
| **total** | | **≈ 50–110 wks (12–27 months)** |

## 5. Bottom line

- **Full literal formalisation** (every numbered theorem plus the computer-assisted
  certificates, no extra axioms): **≈ 75–165 coordinator-weeks, i.e. 1.5–3.5
  years at the current cadence** (≈ 6–13 months Paper A, ≈ 12–27 months Paper B;
  shared lattice infrastructure makes the sum slightly less than the two added).
- **Headline theorems only**, with the deep external inputs (Kneser–GHS, Nikulin
  uniqueness/surjectivity, genus/class-number tables, exhaustive searches) kept
  as explicit hypotheses and certificates unverified: **≈ 6–12 months**.
- **Algebraic core only** (Paper A §2 remainder + §5 obstructions + Paper B
  §1–3 abstract criteria): **≈ 1–2 months**.

## 6. Main risks and assumptions

1. **Computer-assisted classifications and searches** (rank-17 ADE search,
   rank-23 full-root layer, 13-class rank-18 genus, 4-class rank-8 det-9 genus,
   11 orbits of W(E₈) on index-4 sublattices, the order-128 Q5 search, the
   61-rerun verification passes): Lean verification of exhaustive searches
   cannot use `native_decide` under the project standard; it needs reflection,
   proof certificates or verified enumeration. This is the single largest cost
   and the least predictable part of both estimates.
2. **External theorems absent from Mathlib**: Kneser–GHS stable range, Nikulin
   uniqueness/surjectivity, ADE/root-system classification, genus and
   class-number theory, Milgram's signature theorem. Each is a project of its
   own; in the "headline theorems only" scenario they must appear as explicit
   hypotheses.
3. **Research-level 2-adic material** (§8 Hermitian/Brown lift, Q5 lifting and
   cancellation) may need new definitions and proofs not in either paper's
   proofs, so the estimate is wider there.
4. The estimates assume the same tooling (Lean 4.33.1, Mathlib at `/opt/mathlib`,
   no writes there) and that the VM keeps the current parallel-swarm capacity;
   CPU contention on the shared VM already stretches single compiles from ~20 s
   to ~90 s while a swarm is running.

## 7. In progress (as of writing)

- Ultramath swarm `smxrtdtp6` (8 members, `deepseek/deepseek-v4.1-flash`, 300
  steps, 360 min) is working on the two remaining Witt-group identities
  ψ_n(v)=nv and ψ_n(k)=(n−ε(n))u+k in W_pt(2), with directions d2–d9
  registered (group completion, ingredient bundles, twist theory, abstract
  arithmetic + c-descent, concrete invariant model, Python certificates,
  abstract FMG2 algebra, dependency mining).
- A coordinator draft of the quotient/twist infrastructure (C-block polar form,
  `IsFiniteMetricGroup` for C blocks) is in `.scratch/witt/` (uncommitted).
- `results/lean_sweep.txt` records the last full sweep (86 files, all exit 0,
  no `sorryAx`).
