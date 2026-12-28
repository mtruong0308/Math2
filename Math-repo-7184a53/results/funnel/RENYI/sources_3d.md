# Sources and provenance

This file separates inputs used in `report.md` into archived/prior material, classical background, and results proved in the present report.

## 1. Archived and prior material

- **Accepted report `smy530777/m7`:**
  `results/fractional_quantum_mechanics_findings_ii/swarm_smy530777_m7/report.md`,
  *Sharp Rényi-entropy concavity threshold on two-dimensional density matrices*.
  It proves that on \(2\times2\) density matrices \(S_\alpha\) is concave exactly for \(0<\alpha\le2\).
  The present report does not reprove that result. It uses the dimension-2 threshold only as context: the new qutrit theorem gives \(\alpha_*\approx1.8092053<2\), so the endpoint decreases strictly in dimension \(3\).
- **Archived report `smy3ieoz7/m3`** (referenced in `smy530777/m7`):
  `Fractional powers of quantum observables and density matrices: sharp Löwner thresholds, operator-ordering obstructions, and entropy counterexamples`.
  Its Counterexample 5.4 gives non-concavity of \(S_3\) in dimension \(2\), and its Open point 3 asks for the order/dimension classification of Rényi concavity. The present report answers that open point in dimension \(3\), without using the archived order-3 numerical identity.
- **Volume I:** `results/fractional_quantum_mechanics_findings.tex` and `_humanized.tex`, Part VI (Rényi/matrix-power context). No theorem from Volume I is used as an input to the proof here.

No other archived result is used.

## 2. Classical / standard background

The following standard finite-dimensional facts are used:

- Spectral theorem for Hermitian \(3\times3\) matrices and definition of \(\rho^\alpha\) by functional calculus.
- Ky Fan maximum principle for sums of the largest \(k\) eigenvalues of a Hermitian matrix.
- Hardy–Littlewood–Pólya majorization theorem (equivalence with convex combinations under doubly stochastic matrices) and Jensen's inequality; used to prove Schur-concavity via Karamata's argument.
- Elementary one-variable calculus: convexity/concavity of \(x^\alpha\), \(x\log x\), \(\log x\), second-derivative criterion for concavity of a \(C^2\) function on a convex set, Lagrange multipliers on the open simplex, and the hyperbolic identities used in §4–§5.
- Elementary bounds from the exponential series such as \(e^4<55\) and \(e^{3.6}>36\), used only to locate the root in the interval \((1/5,9/10)\).
- Definitions of Rényi entropy and von Neumann entropy as recalled in `smy530777/m7`; no result beyond these definitions is taken from the literature.

All these are classical and are either proved or explicitly invoked in `report.md`.

## 3. New material proved in this report

The following are proved self-containedly in `report.md`:

- **Lemma 1.1–Corollary 1.3:** Ky Fan majorization of convex mixtures and the exact equivalence between quantum concavity on \(\mathcal D_3\) and classical concavity on \(\Delta_3\) via Schur-concavity of Rényi entropy.
- **Lemma 3.1:** exact Hessian criterion for \(1<\alpha<2\) and all \(\alpha>1\) on the interior simplex:
  \[
  D^2(\log q_\alpha)_p\ge0\ \text{on tangent vectors}
  \iff
  q_\alpha(p)q_{2-\alpha}(p)\le\alpha,
  \]
  together with the explicit minimum Rayleigh quotient (3.4).
- **Lemma 4.1:** binary-boundary inequality \(Q_\alpha(p)\le\alpha\) for \(1<\alpha<2\).
- **Lemma 4.2–Lemma 4.3:** interior maximizers of \(Q_\alpha\) on \(\Delta_3\) have at most two distinct coordinates, and the two-value branch reduces to
  \[
  Q_\alpha(e^L)=1+B(L)\bigl(\cosh(\tau L)-1\bigr),\qquad \tau=\alpha-1.
  \]
- **Lemma 5.1–Lemma 5.2:** strict convexity of \(M(\tau)=\sup_{L\ge0}B(L)(\cosh(\tau L)-1)\), the quadratic upper bound \(M(\tau)\le32e^{-2}\tau^2\), the trial bound \(M(9/10)>9/10\), and existence/uniqueness of the root \(M(\tau_*)=\tau_*\).
- **Theorem 0.1:** exact concavity interval \(0<\alpha\le\alpha_*\) on \(\mathcal D_3\), including endpoint concavity and explicit counterexamples for every \(\alpha>\alpha_*\) (\(\alpha=2\) rational test \((49/50,1/100,1/100)\) and the boundary family for \(\alpha>2\)).
- **Verification artifacts:** `verify.py` and its saved output `verification_output.txt`.

No literature-priority claim is made for any of these statements.
