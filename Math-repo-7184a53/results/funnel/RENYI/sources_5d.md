# Sources and provenance

This file separates the inputs used in `report.md` into archived/prior material, classical background, and results proved in the present report.

## 1. Archived and prior material

- **Volume I:** `results/fractional_quantum_mechanics_findings.tex` (and `_humanized.tex`), Part VI, Open point 3: asks for the exact set of orders \(\alpha>1\) and dimensions \(n\) for which the quantum Rényi entropy is concave on density matrices, noting that concavity holds for \(0<\alpha\le1\) and that the archived Counterexample 5.4 shows failure at \(\alpha=3\). Used only to identify the open problem; no theorem is imported from Volume I.
- **Accepted report `smy530777/m7`** (`results/fractional_quantum_mechanics_findings_ii/swarm_smy530777_m7/report.md`): sharp threshold \(0<\alpha\le2\) on \(2\times2\) density matrices. Used only as context; not a logical input.
- **Accepted report `smy54xc8w/m3`** (`results/fractional_quantum_mechanics_findings_iii/swarm_smy54xc8w_m3/report.md`): sharp threshold \(0<\alpha\le\alpha_*\approx1.8092053\) on \(3\times3\) density matrices. Used only as context; not a logical input.
- **Accepted report `smy56e487/m2`** (`results/fractional_quantum_mechanics_findings_iv/swarm_smy56e487_m2/report.md`): sharp threshold \(0<\alpha\le\alpha_4\approx1.6810943\) on \(4\times4\) density matrices; its Scope section explicitly leaves general \(n\) and the sharp threshold for \(n\ge5\) open. Used only as context; not a logical input.
- **Archive of this swarm:** `.ultramath/smy57rz97/m5/report.md` is the present report. No other member's archived result is used as a logical input.

No numerical identity from an archive is used in the proof. The archived 2-, 3-, and 4-dimensional results are mentioned solely for context and comparison.

## 2. Classical / standard background

The proof invokes only standard facts:

- Spectral theorem for Hermitian \(5\times5\) matrices and definition of \(\rho^\alpha\) by functional calculus.
- Ky Fan maximum principle and von Neumann's trace inequality (used in Lemma 1.1, proved there from the projection characterization).
- Hardy–Littlewood–Pólya majorization theorem (equivalence with doubly stochastic matrices) and Jensen's inequality (used in Lemma 1.2).
- Elementary multivariable calculus: Lagrange multipliers on the relative interior of a simplex face; the second-derivative criterion for convexity/concavity of a \(C^2\) function along line segments; orthogonal projection in Euclidean space.
- Elementary one-variable calculus and exponential bounds: concavity of \(x^\alpha\) for \(0<\alpha<1\), convexity of \(x^\alpha\) for \(\alpha>1\), concavity of \(-x\log x\), concavity of \(\log x\), the power-series inequality \(\cosh s-1\le (s^2/2)\cosh s\), the inequality \(\cosh x-1\le x\) on \([0,3/2]\) (proved in the report), and the elementary estimates \(2.7<e<2.72\), \(1.64<\sqrt e<1.65\).
- Definitions of Rényi entropy and von Neumann entropy as recalled in the archived reports and Volume I.

All these are standard; the proof of every non-elementary step is included in `report.md`.

## 3. New material proved in this report

The following are proved self-containedly in `report.md`:

- **Lemmas 1.1–1.2 and Corollary 1.3:** Ky Fan majorization of convex combinations and the exact equivalence between quantum concavity on \(\mathcal D_5\) and classical concavity on \(\Delta_5\) via Schur-concavity.
- **Lemma 2.1:** exact five-dimensional Hessian criterion for \(f=\log q_\alpha\), \(\alpha>1\):
  \[
  D^2f_p\ge0\text{ on tangent vectors}
  \iff Q_\alpha(p)=q_\alpha(p)q_{2-\alpha}(p)\le\alpha,
  \]
  with explicit minimum Rayleigh quotient (2.3) and explicit negative direction (2.4)–(2.5) when \(Q_\alpha(p)>\alpha\).
- **Lemmas 3.1–3.2:** existence, uniqueness, strict convexity, quadratic small-\(\tau\) bound \(M_5(\tau)\le64e^{-2}\tau^2\), the rigorous trial estimate \(M_5(5/8)>5/8\), the unique root \(\tau_5\in(1/10,5/8)\) with sign pattern, and the endpoint equations (3.11).
- **Lemmas 4.1–4.2:** structure of global maximizers of \(Q_\tau\) on \(\Delta_5\) (at most two distinct positive values), the six canonical branches in dimension five (including the new \((2,3)\) branch), and their hyperbolic normal forms \(1+B_{m,k}(L)(\cosh(\tau L)-1)\).
- **Lemma 4.3 and Proposition 4.4:** comparison inequalities for the five non-main branches, the small-\(L\) bound using \(\cosh x-1\le x\), and the exact simplex inequality
  \[
  Q_\tau(p)\le1+\tau\ \ \forall p\in\Delta_5
  \iff 0<\tau\le\tau_5.
  \]
- **Theorem 0.1:** exact concavity interval \(0<\alpha\le\alpha_5=1+\tau_5\) on \(\mathcal D_5\), including endpoint concavity; explicit counterexamples for every \(\alpha>\alpha_5\) (rational vector at \(\alpha=5/3\), exact rational vector at \(\alpha=2\), and the boundary family for \(\alpha>2\)); and failure of concavity on \(\mathcal D_n\) for all \(n\ge5\) and all \(\alpha>\alpha_5\).
- **Verification artifacts:** `verify.py` and saved output `verify_output.txt`.

No literature-priority claim is made for any of these statements.
