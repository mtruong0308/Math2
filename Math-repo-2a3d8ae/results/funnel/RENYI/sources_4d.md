# Sources and provenance

This file separates inputs used in `report.md` into archived/prior material, classical background, and results proved in the present report.

## 1. Archived and prior material

- **Accepted report `smy530777/m7`** (`results/fractional_quantum_mechanics_findings_ii/swarm_smy530777_m7/report.md`), *Sharp Rényi-entropy concavity threshold on two-dimensional density matrices*: proves concavity on \(2\times2\) density matrices exactly for \(0<\alpha\le2\). Used only as context; not a logical input to the proof here.
- **Accepted report `smy54xc8w/m3`** (`results/fractional_quantum_mechanics_findings_iii/swarm_smy54xc8w_m3/report.md`), *Sharp Rényi-entropy concavity threshold on three-dimensional density matrices*: proves concavity on \(3\times3\) density matrices exactly for \(0<\alpha\le\alpha_*=1.809205\ldots\). Used only as context; the present four-dimensional proof handles all boundary faces directly and does not import that theorem.
- **Archived report `smy3ieoz7/m3`**, *Fractional powers of quantum observables and density matrices: sharp Löwner thresholds, operator-ordering obstructions, and entropy counterexamples*: its Open point 3 asks for the order/dimension classification of Rényi concavity. The present report addresses the explicit dimension \(n=4\). No numerical identity from that archive is used.
- **Volume I:** `results/fractional_quantum_mechanics_findings.tex` and `_humanized.tex`, Part VI (Rényi/matrix-power context). No theorem is imported from it.

No other archived report is used as a logical input. The proof in `report.md` is self-contained apart from the classical facts listed below.

## 2. Classical / standard background

The following standard facts are invoked:

- Spectral theorem for Hermitian \(4\times4\) matrices and definition of \(\rho^\alpha\) by functional calculus.
- Ky Fan maximum principle and von Neumann's trace inequality, used in Lemma 1.1.
- Hardy–Littlewood–Pólya majorization theorem (equivalence with doubly stochastic matrices) and Jensen's inequality, used in Lemma 1.2.
- Elementary multivariable calculus: Lagrange multipliers on the relative interior of a simplex face; second-derivative criterion for convexity/concavity of a \(C^2\) function along line segments; orthogonal projection in Euclidean space.
- Elementary one-variable calculus and exponential bounds: concavity/convexity of \(x^\alpha\), \(x\log x\), \(\log x\); the power-series inequality \(\cosh s-1\le (s^2/2)\cosh s\); elementary bounds \(2.7<e<2.8\); monotonicity of \(B_4(x)=6x/(x+3)^2\) for \(x>3\).
- Definitions of Rényi entropy and von Neumann entropy as recalled in the two archived Rényi reports.

All these are either proved or explicitly invoked in `report.md`.

## 3. New material proved in this report

The following are proved self-containedly in `report.md`:

- **Lemmas 1.1–1.2 and Corollary 1.3:** Ky Fan majorization of convex combinations and the exact equivalence between quantum concavity on \(\mathcal D_4\) and classical concavity on \(\Delta_4\) via Schur-concavity.
- **Lemma 2.1:** exact four-dimensional Hessian criterion for \(f=\log q_\alpha\), \(\alpha>1\):
  \[
  D^2f_p\ge0\text{ on tangent vectors}
  \iff
  Q_\alpha(p)=q_\alpha(p)q_{2-\alpha}(p)\le\alpha,
  \]
  with explicit minimum Rayleigh quotient (2.3) and explicit negative direction (2.4)–(2.5) when \(Q_\alpha(p)>\alpha\).
- **Lemma 3.1–3.2:** existence, uniqueness, strict convexity, quadratic small-\(\tau\) bound \(M_4(\tau)\le48e^{-2}\tau^2\), trial bound \(M_4(3/4)>3/4\), unique root \(\tau_4\in(1/8,3/4)\) with sign pattern, and endpoint equation (3.11).
- **Lemmas 4.1–4.2:** structure of global maximizers of \(Q_\tau\) on \(\Delta_4\) (at most two distinct positive values), the four two-value branches, and their hyperbolic normal forms \(1+B_n(L)(\cosh(\tau L)-1)\).
- **Lemma 4.3 and Proposition 4.4:** comparison inequalities \(B_2,B_3\le B_4\) for \(L\ge1\), small-\(L\) bound, and the exact simplex inequality
  \[
  Q_\tau(p)\le1+\tau\ \forall p\in\Delta_4
  \iff 0<\tau\le\tau_4.
  \]
- **Theorem 0.1:** exact concavity interval \(0<\alpha\le\alpha_4=1+\tau_4\) on \(\mathcal D_4\), including endpoint concavity, plus explicit counterexamples for every \(\alpha>\alpha_4\) (\(\alpha=2\) rational vector and the boundary family for \(\alpha>2\)).
- **Verification artifacts:** `verify.py` and saved output `verification_output.txt`.

No literature-priority claim is made for any of these statements.
