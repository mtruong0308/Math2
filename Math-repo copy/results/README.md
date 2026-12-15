# results/ — the rapidity-envelope project

**The canonical document is [`rapidity.pdf`](rapidity.pdf)** (37 pp). It is the single merged
paper: the six-dimensional setting, the cone and the sector coefficients, the golden-ratio
coefficient, the existence theory, the conclusion, and appendices A–D.

## Rebuilding

    ./rebuild.sh quick     # Lean, figures, identity checks, nine quadratic values, paper
    ./rebuild.sh full      # also the slow reduction check and the L(Q) plateau scan

Both leave `rapidity.pdf` and `tex/rapidity.pdf` identical. "ALL STEPS OK" is the expected
last line.

## What is here

| path | what it is |
|---|---|
| `rapidity.pdf` | **the paper** |
| `tex/rapidity.tex` | its source |
| `krein-paper.pdf` | the companion paper: Krein structures on the indefinite-mass tower --- grading classification, twisted amplitudes, non-locality of the coefficient (source `tex/krein-paper.tex`) |
| `krein-channels.pdf` | second companion: quantum channels on Krein spaces --- complete positivity, entropy, and the physical trace (source `tex/krein-channels.tex`) |
| `krein-entanglement.pdf` | third companion: entanglement on Krein spaces --- the failure of the partial-transpose criterion, marginals, and the mod-2 instability of ghost entanglement (source `tex/krein-entanglement.tex`) |
| `channels-submission.pdf` | abstract and cover letter for the channels paper (source `tex/channels-submission.tex`) |
| `audit.pdf` | appendix to the set: audit of the claimed contributions against their own proofs, the corrections made, and what remains unproved (source `tex/audit.tex`) |
| `lean/phi_rapidity.lean` | the Fibonacci/golden-ratio development (Mathlib, no `sorry`) |
| `lean/sparsity_reduction.lean` | (U) ⟹ density-zero invariance of $r^3a_\eta$ (no `sorry`) |
| `lean/krein_margin.lean` | the margin lemma of the entanglement paper, $D_A\succeq\eta_A$ (no `sorry`) |
| `lean/krein_ppt_witness.lean` | its Theorem 3.2, PPT not sufficient in $2\otimes2$ (no `sorry`) |
| `lean/krein_tower_arithmetic.lean` | the two arithmetic counterexamples of its §10 (no `sorry`) |
| `lean/krein_tower_tdual.lean` | T-duality, the dual ghost set, and the $r^6$ weight swap (no `sorry`) |
| `lean/krein_tower_lattice.lean` | the lattice criterion and the $(1,1)$ signature (no `sorry`) |
| `lean/krein_channels_trace.lean` | ghost content and the maximally-mixed dichotomy (no `sorry`) |
| `numerics/` | the scripts behind the tables, figures and checks (`quadratic_table.py` for Appendix C, `phi_orbit_sum.py` for the $\varphi$ orbit sum of Remark 13.7, `unlockable_search.py` for the multipartite search of the entanglement paper) |
| `numerics/certify/` | the certification code: `run_certify.py collapse D Q` and `enumerate D N` |
| `figs/` | four vector figures and the script that draws them |
| `phi_rapidity_check.py` | independent check of the identities of §§9–11 |
| `rapidity_animation.py`, `cone_animation.py`, `ladder_animation.py`, `ladder2_animation.py` | the animations (`*.gif`, `*.mp4`) and their stills |
| `.retired/` | the superseded two-part bundle (`volume.tex`, `rapidity-and-kk-simul.pdf`), kept but not canonical |

## Not part of this paper

`krein-paper.pdf` is the companion paper on the indefinite-operator tower: it is kept separate from
the rapidity paper, which cites it only for the physical reading of the construction. Its earlier
form, `krein-note.pdf`, is retired to `.retired/` and is not canonical.

`krein-channels.pdf` and `krein-entanglement.pdf` are the second and third companions. They divide
the indefinite-metric material by question rather than by object: the channels paper carries the
channel theory and the entropy no-go it makes possible, and the entanglement paper carries
separability, the failure of the partial-transpose criterion, marginals, and the mod-2 instability.
The channels paper cites the entanglement paper for everything in that list and states none of it
beyond the definition and the failure of the partial trace; neither cites the tower beyond the one
section that applies the framework to it.

`kk-simul.pdf`, `kk-simul.md`, `kk-6d-2time.pdf`, `kk-ctc.pdf`, `kk-lorentz.pdf`,
`kk-modular.pdf`, `kk-lit-review.pdf`, `kk-primes.pdf`, `kk-rh.pdf`, `kk-phi-lean.pdf` and the
`hurwitz_zeros_*` files are earlier or parallel notes on the same Kaluza–Klein tower. The merged
paper cites `kk-simul.pdf` for the physical reading of the cutoff, and `kk-6d-2time.pdf` for the
two-time lattice; the rest are background and are not cited.
