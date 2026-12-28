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
| `weil-positivity.pdf` | draft status report on the Lean 4 formalization of Weil's criterion for the Riemann hypothesis: the explicit formula and archimedean identity unconditional, Weil's converse an explicit hypothesis (16 pp; source `tex/weil-positivity.tex`; Lean files in `lean/weil_positivity/`; companion to `kk-weil-explicit-formula.md`) |
| `weil-positivity-proofs.pdf` | proof companion to the status report: the mathematical proofs, in ordinary prose, of the results formalized in Lean (elementary $\Phi$ identities, zero structure, zero-counting bound, Mellin--Perron, Gauss digamma and the archimedean identity, real-part critical-line limit, good-height bound, explicit formula, easy half of Weil's criterion); Weil's converse cited from Weil 1952 and not proved (36 pp, four figures, full proofs plus Appendix A on analytic prerequisites; source `tex/weil-positivity-proofs.tex`) |
| `lean/phi_rapidity.lean` | the Fibonacci/golden-ratio development (Mathlib, no `sorry`) |
| `lean/sparsity_reduction.lean` | (U) ⟹ density-zero invariance of $r^3a_\eta$ (no `sorry`) |
| `lean/krein_margin.lean` | the margin lemma of the entanglement paper, $D_A\succeq\eta_A$ (no `sorry`) |
| `lean/krein_ppt_witness.lean` | its Theorem 3.2, PPT not sufficient in $2\otimes2$ (no `sorry`) |
| `lean/krein_tower_arithmetic.lean` | the two arithmetic counterexamples of its §10 (no `sorry`) |
| `lean/krein_tower_tdual.lean` | T-duality, the dual ghost set, and the $r^6$ weight swap (no `sorry`) |
| `lean/krein_tower_lattice.lean` | the lattice criterion and the $(1,1)$ signature (no `sorry`) |
| `lean/krein_channels_trace.lean` | ghost content and the maximally-mixed dichotomy (no `sorry`) |
| `lean/GeneralConeSum.lean` | general real-quadratic cone-amplitude theorem (Theorem 5 of `kk-rphi-cone-sums.md`: `Phi/T → W/log ε`, `a_η(r)=2W/log ε`; no `sorry`) |
| `lean/AmplitudePhi.lean` | glue for the $r=\varphi$ amplitude theorem conditional on `FibreIdentity` (now discharged) |
| `lean/kk_fibre/` | partial chain toward the fibre identity (12.6); 8 files compile |
| `lean/kk_fibre_complete/` | **unconditional** fibre identity (12.6) and $r=\varphi$ amplitude theorem (`Completion.lean`: `FibreGlue.fibreIdentity_final`, `FibreGlue.amplitude_phi_Phi_final`, `FibreGlue.amplitude_summary_final`; build `bash build.sh`) |
| `lean/kk_reduction/` | swarm `smxvng0hs`, paper §2 (folded 20 Dec 2026): six accepted member dirs `smxvng0hs/{m1,m2,m3,m5,m6,m7}/` — Poisson summation, Ricci jet certificates, Casimir, thermal/eta/T-duality, gauge symmetry, spectrum/BPS; see `lean/kk_reduction/README.md` |
| `lean/prime_zeta/` | swarm `smxvnxt55`, paper §3: three accepted member dirs `smxvnxt55/{m1,m5,m8}/` — prime zeta base layer and zero-free half-plane, autocorrelation/spectral measure, Bohr almost periodicity; see `lean/prime_zeta/README.md` |
| `lean/weil_positivity/converse/` | swarm `smxvn3519`, paper §12.8: five accepted member dirs `smxvn3519/{m3,m4,m6,m7,m8}/` — reductions of `WeilEF.WeilConverse` (unproved); see `converse/README.md` |
| `kk-deep-dive.pdf` | the ten Kaluza–Klein deep-dive notes of 19 December 2026 in one volume (146 pp, built from the `kk-*.md` files by `build_kk_deep_dive.py`): classical reduction, prime heat trace, prime-zeta value distribution, sieve/Ramanujan duality, primon gas, Weil explicit formula (with §8 Lean status, 20 December 2026), $r=\varphi$ cone sums, $r=\varphi$ normalisation, Lean statement audit, audit and synthesis |
| `kk-deep-dive-report.pdf` | **synthesis report** (9 pp, source `kk-deep-dive-report.md`, built by `build_kk_report.py`): the findings of `kk-deep-dive.pdf` — classical KK reduction and one-loop sums, the prime-restricted tower (heat trace, prime zeta value distribution, sieve/Ramanujan duality, primon gas), Weil's explicit formula and positivity, the golden-ratio amplitude, what is machine-checked in Lean, the audit's corrections, open problems |
| `kk-deep-dive-paper.pdf` | **standalone polished paper** (37 pp, every theorem/proposition/lemma with a proof; source `tex/kk-deep-dive-paper.tex`, `latexmk -g -pdf`; four TikZ/pgfplots diagrams: the KK circle and prime-restricted tower, the prime-zeta annulus, the two-time chamber/cone/rapidity, the golden-ratio staircase `tex/kk-staircase.dat`; §12.4 records that Gauss's digamma representation is now proved in Lean (five independent proofs), so `WeilEF.ArchimedeanIdentity` (4.3) is unconditional): the report rewritten as a paper with numbered theorems and a bibliography — KK reduction and one-loop sums, the prime-restricted tower, the prime zeta function, the heat trace, the finite sieve, the primon gas, Weil's explicit formula, the golden-ratio amplitude, §9 the wider landscape (digest of the companion KK survey: eight clusters of open questions, the 64-item roadmap in §9.9, and §9.10 the dossier's precise open questions including follow-up chapters 9–11, §9.11 the open questions from the companion EFE dossier (efe.pdf, 69 pp), and §9.12 those from the companion general-relativity dossier (gr.pdf, 38 pp)), corrections, open problems, §12 Lean status (amplitude theorem, Weil positivity, the explicit-formula round and its leftovers, the Gauss-digamma round, and §12.5 the contour round: Mellin–Perron unconditional, Target A (ZeroCountingBound, WeilConvergence) unconditional, CritLineIntegrable reworked, multiplicity-corrected ExplicitFormula31Mult, six accepted reports under `lean/weil_positivity/contour/m*/`; leftover drafts m2/m5 also under `contour/`; a second round `smxva4tu4` (m3, m1, m6, m4, m7, m2, m5: equivalence/obstruction, vertical-line c-invariance, exceptional-height reduction, Fourier/Dirichlet, real structure, PV bridge, Hadamard reduction; plus m8 leftover draft) under `contour/smxva4tu4/`; a third round `smxvckdmw` (m4: the averaged hypothesis `LocalAverageLogDerivBound` implies `ContourShiftMult`, and the literal pointwise strip bounds are refuted given a zero in the strip; m2: functional-equation reflection, `ReflectedStripGrowth ↔ HorizontalGrowthBoundStrip`; m8: paired Hadamard zero sum `XiLogDerivSum → ContourShiftMult`; m3: soft-method no-go `not_softStripBound`, sharpness, `PartialFractionBound → GoodHeightGrowthBound → ContourShiftMult`; m6: 3-4-1 inequality, unconditional right-strip bound, integrated `LeftHorizontalEdgeVanishing → ContourShiftMult`; m5: **unconditional** `GoodHeight.contourShiftMult_of_good_heights : WeilCritLineRe.ContourShiftMult`, `explicitFormula31Mult_unconditional`, `explicitFormulaMult_unconditional`, `explicitFormula31_of_simple_unconditional : SimpleNontrivialZeros → ExplicitFormula31`) under `contour/smxvckdmw/{m2,m3,m4,m5,m6,m8}/`; two labelled leftovers (not accepted): `contour/smxvckdmw/m1/` (compiling draft: `zeta_strip_growth`, `zeta_deriv_strip_growth`, vertical Gamma bound, `GoodHeightBound → ContourShiftMult`) and `contour/smxvckdmw/m7/` (`GoodHeightGrowthBound → ContourShiftMult`, reduction to `XiLogNormLowerBound` and `DigammaGrowthBound`; module-name collision repaired: `XiFinalAssembly.lean` + canonical `FinalAssembly.lean` restored, 54 files compile) with `NOTE.md`; and the four errata of the 20 Dec dossier review chapter (r=2 cone sum, dichotomy, RH in the leading family, editorial) applied); and §§12.6–12.8 the three final rounds: the Kaluza–Klein reduction round `smxvng0hs` (six accepted: Poisson summation, Ricci jet certificates, Casimir energy, thermal/eta/T-duality/timelike, gauge symmetry, spectrum/frame/BPS) under `lean/kk_reduction/smxvng0hs/`; the prime zeta round `smxvnxt55` (three accepted: base layer and zero-free half-plane, autocorrelation/spectral measure, Bohr almost periodicity and spectrum) under `lean/prime_zeta/smxvnxt55/`; and Weil's converse round `smxvn3519` (five accepted reductions of `WeilEF.WeilConverse`, which remains unproved) under `lean/weil_positivity/converse/smxvn3519/`; §12.6 erratum applied: the general-$n$ Ricci identity (`eq:riccin`, Theorem 2.2) now carries the internal-metric trace term $-\frac14\mathrm{Tr}(\bar\gamma^{-1}\partial_\mu\bar\gamma\,\bar\gamma^{-1}\partial^\mu\bar\gamma)$ (the first printing omitted it; the companion note's Theorem 1.2 and `kk_classical.py` include it), and the proof sketch of Theorem 2.2 names it); §3 prime zeta now cites Belovas–Čepaitytė–Sabaliauskas (2025) for the zero-free half-plane and Caceres (2026) for its sharpness, the absence of zeros on $\Re s=\sigma_\ast$ and the vanishing of the density of real parts at the endpoint; Theorem 3.3 gains the boundary case and Remark 3.4 the endpoint-density statement, the open-problem item on zeros of $P$ is reworded, and §12.7 notes the independent Lean formalisation |
| `kk-open-questions.pdf` | **digest** (7 pp, source `kk-open-questions.md`, built by `build_kk_open_questions.py`) of the other KK project's status report `kk_paper.pdf` (33 pp) and dossier `kk.pdf` (121 pp, follow-up chapters 9–11 added 19 Dec 2026) (project `p-46c6b8f0e0c343cdae67c8c4dd7fd61a`, M. Truong, 18 Dec 2026): the eight clusters of open questions of KK theory with their exact checks — 5D KK solution space and null KK, charged-dilaton uplifts, Witten bubble, KK towers/cutoffs, higher-derivative reductions, KK gravitons, M-theory/IIA circle, Gregory–Laflamme — plus the follow-up chapters 9–11 (KK-tower phenomenology re-audit, null KK in $D\ge5$, KK black strings with momentum) and §11 the open questions in brief |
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
two-time lattice; the rest are background and are not cited. `kk-deep-dive.pdf` collects the ten
deep-dive notes of 19 December 2026 (sources: the `kk-*.md` files named in its preface).
The standalone `kk-*.pdf` notes are rebuilt from their `.md` sources by `build_kk_notes.py`
(pandoc + xelatex, title from the first heading, TOC; refreshed 20 December 2026).

## Novelty-check edits (26 December 2026)

After the prior-art checks recorded in `novelty-check-flagships.md`, five sources were updated
(citations and attribution sentences): `tex/rapidity.tex` (Springborn 2017; Dani–Nogueira 2014;
Elsner 2009; Buterus–Götze–Hille–Margulis 2022), `tex/krein-paper.tex` (Holdom's 2026
superselected-ghost series), `tex/krein-entanglement.tex` (Holdom 2026), `tex/reality.tex`
(Tata–Kobayashi–Bulmash–Barkeshli 2023; Debray–Ye–Yu 2025), and the Latin p-adic monograph
`tex/padic_adelic_kk_paper_latin.tex` (Chacón-Cortés–Zúñiga-Galindo 2018; Hu–Kim 2025, 2026;
Chen–Liu–Hung 2021; Khrennikov–Radyno 2003; Gubser et al. 2019).  The rebuilt PDFs are 43 pp (`rapidity`), 34 pp
(`krein-paper`), 24 pp (`krein-entanglement`), 30 pp (`reality`) and 47 pp (the Latin p-adic
monograph, previously 46).  The English original of the p-adic monograph lives in the read-only
companion project and was not edited.
