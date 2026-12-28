# Status note for the coauthor: Sections 11–12 of `reality.tex`

**Repository state.** The paper content is at commit `b5059f2` ("Reality: add six open bridge
questions to the Open Problems section"); this status note is committed on top of it. There
are no modified tracked files; four pre-existing untracked artifacts remain: `.skill/`,
`results/figs/twisted-ladders.pdf`, `results/twisted-open-cover-note.md`, and
`results/twisted-open-six-commits.zip`. `results/reality.pdf` (28 pp.) and
`results/tex/reality.pdf` are identical; the build is clean (0 errors, 0 undefined references,
no `??`, 4 pre-existing overfull hboxes).

## Section 11 — Connections with Krein spaces and quantum algorithms (pp. 22–25)

This new section records the genuine connections found in the investigation, all proved
self-containedly from results already in the paper:

- **Hermitian forms and finite metric groups.** Proposition 11.1 (Witt extension/cancellation for
  metric groups); Proposition 11.2 (anti-isometry extension fails, order-128 $B\oplus C$
  example); Remark 11.3 (contrast with Hermitian Lagrangians and the $\mathbb Z_{25}$ and
  condensation failures).
- **Hermitian involutions from $\mathbb Z_2^T$ data.** Proposition 11.4 (pointed anomaly as the
  signature of $D_\eta$, with $p-q=\sqrt{|A|}\,Z(\mathbb{RP}^4)$); Proposition 11.5
  (fixed-tuple fusion-space involution); Corollary 11.6 (centre factor-swap signature
  $\bigl(M(M+1)/2,\,M(M-1)/2\bigr)$).
- **Braid reversal and complex conjugation.** Proposition 11.7 (braid reversal is generator
  inversion; linear anti-braided versus antiunitary), with the explicit Ising/Fibonacci $B_4$
  counterexample showing antiunitary braid symmetry does not detect reality.
- **Quantum singular value decomposition.** Lemma 11.8 (Gauss-sum gap: $\tau_n(q)\in\mathbb R$ or
  $|\operatorname{Im}\tau_n(q)|\ge1$), the sharp $(\mathbb Z_2)^n$ family, the QSVT/QSVD no-go
  statement for the exact finite tasks, and the adjacent braid-gate/Jones-polynomial connections.

## Section 12 — Open problems (pp. 25–26)

The original six classification problems are retained (items 1–6). A new subsection, “Open
bridge questions from Section 11,” adds items 7–12:

7. Signature mod 8 / lattice realisation of the Gauss-sum phase $c(A,q)$.
8. General anti-isometry extension criterion (and minimal order; 128 is one example).
9. Non-pointed anomaly as a natural signature retaining more than the sign of
   $Z(\mathbb{RP}^4)$.
10. Complexity of the $2$-primary anti-involution criterion (open; NP; no QSVT encoding).
11. What the centre factor-swap signature detects beyond $M$, and its dependence on
    $(\sigma,\alpha)$.
12. QSVD Schmidt spectra of braid-generated states in large fusion spaces.

No other bridge questions survived the falsification pass; all twelve items remain open.
