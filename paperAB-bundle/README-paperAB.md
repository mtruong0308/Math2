# Paper A and Paper B bundle

Snapshot of 17 December 2026 (HEAD `f06ca2b` of the working repository).

## Papers

| file | paper |
|---|---|
| `results/tex/signature-mod8.tex`, `results/signature-mod8.pdf` | **Paper A** — *Signature modulo 8 and lattice realisations of finite metric groups* (20 pp) |
| `results/tex/splitting-autlift.tex`, `results/splitting-autlift.pdf` | **Paper B** — *Splitting the Aut-lift for even lattices* (25 pp) |

Both are self-contained LaTeX (inline bibliography, no included figures).
The copies in `results/` and `results/tex/` are byte-identical.

## Lean 4 formalisation (`results/lean/`)

| file | contents |
|---|---|
| `PaperA_Core.lean` | Paper A §§2–3: `QZ = ℝ/ℤ`, finite metric groups, Gauss sums/phases, matrix model (`EvenGram`, `discForm`), signature layer, Theorem C3, explicit Milgram cases, primary decomposition, Proposition N, block realisations |
| `PaperA_Glueing.lean` | early matrix model (`bform`, `qform`, identities) |
| `PaperB_Core.lean` | Paper B §1: `EvenLattice`, `dualLattice`, discriminant form |
| `PaperB_FiniteMetric.lean` | Paper B §2–3: `QAut`, `splits_of_C2`, `v4_split_iff` |
| `PaperB_Rank1.lean` | Paper B Thm 5.1 root-set counting |
| `PaperB_SectionCounts.lean` | Paper B §8 Prop 8.1(1)–(2) |
| `PaperB_Carry.lean` | Paper B §9 Prop 9.1 (carry cocycle) |

Status and gaps: `paperAB-lean-audit.md` (per-file what is and is not covered),
`paperAB-formalisation-roadmap.md` (+ `.pdf`, plan and estimates),
`milgram-roadmap.md` (milestone-by-milestone record of the Paper A §3 development).
`lean_sweep.txt` and `sweep_lean.sh` are the compile sweep (`lean <file>`, exit 0,
no `sorry`, axioms ⊆ `[propext, Classical.choice, Quot.sound]`).

## Audits

* `paperA-proof-audit.md` — statement-by-statement audit of Paper A.
* `paperB-proof-audit.md` — statement-by-statement audit of Paper B.
* `reality-open-problem-7-synthesis.md` — the synthesis note the audits are written against.

## Supplements

* `paperA-supplement/` — certificate scripts, recorded outputs and explicit data behind
  Appendix A of Paper A (see its `README.md`).
* `paperB-supplement/` — same for Appendix A of Paper B.

Paths inside the supplements mirror the working repository (`.ultramath/<swarm>/<member>/`).
