# References and provenance

This file separates (A) classical tools used without reproof, (B) prior accepted project inputs, and (C) results proved in this member report. No literature priority is claimed for the latter, and no web search was used for this report.

## A. Classical tools

1. **Fractional integrals, Caputo derivative, power formula and semigroup.**
   A. A. Kilbas, H. M. Srivastava, J. J. Trujillo, *Theory and Applications of Fractional Differential Equations*, North-Holland/Elsevier, 2006; I. Podlubny, *Fractional Differential Equations*, Academic Press, 1999; K. Diethelm, *The Analysis of Fractional Differential Equations*, Lecture Notes in Mathematics 2004, Springer, 2010.
   Used for: definitions of \(I_0^\alpha\), \({}^C D_{0+}^\alpha\), the power formulas
   \({}^C D_{0+}^\alpha t^\alpha/\Gamma(\alpha+1)=1\) and
   \({}^C D_{0+}^\alpha t^\beta=\Gamma(\beta+1)t^{\beta-\alpha}/\Gamma(\beta+1-\alpha)\),
   the semigroup \(I_0^\alpha I_0^\beta=I_0^{\alpha+\beta}\), and the Riemann--Liouville/Caputo relation (agreement when the initial value vanishes).

2. **Basic Beta integral.**
   For \(0<\alpha<1\),
   \[
   \int_0^\tau(\tau-s)^{-\alpha}s^{\alpha-1}\,ds
   =B(1-\alpha,\alpha)=\Gamma(1-\alpha)\Gamma(\alpha).
   \]
   Used in the exact post-extinction calculation (Theorem 4.1). This is the standard Beta function identity.

3. **Fourier transform of the one-dimensional Riesz kernel.**
   For \(0<\alpha<1\),
   \[
   \int_{\mathbb R}|r|^{\alpha-1}e^{-i\tau r}\,dr
   =2\Gamma(\alpha)\cos(\pi\alpha/2)|\tau|^{-\alpha}.
   \]
   Standard one-dimensional Fourier analysis (e.g. E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton, 1970, or any treatment of the Riesz potential). Used to prove Lemma 1.1. The double-integral representation and its Parseval interpretation for compactly supported \(z\in L^2\) are standard; alternatively one obtains the same identity by approximating \(|r|^{\alpha-1}\) with \(e^{-\varepsilon|r|}|r|^{\alpha-1}\) and letting \(\varepsilon\downarrow0\).

4. **Mittag--Leffler function, positivity and asymptotic tail.**
   R. Gorenflo, A. A. Kilbas, F. Mainardi, S. V. Rogosin, *Mittag-Leffler Functions, Related Topics and Applications*, Springer, 2014 (2nd ed. 2020); F. Mainardi, *Fractional Calculus and Waves in Linear Viscoelasticity*, Imperial College Press, 2010.
   Used for: the series definition, and the integral representation
   \[
   E_\alpha(-s^\alpha)=\int_0^\infty e^{-sr}K_\alpha(r)\,dr,\qquad
   K_\alpha(r)=\frac{r^{\alpha-1}\sin(\pi\alpha)}
   {\pi(r^{2\alpha}+2r^\alpha\cos(\pi\alpha)+1)},
   \]
   for \(0<\alpha<1\), \(s\ge0\), together with
   \(E_\alpha(-s^\alpha)\sim s^{-\alpha}/\Gamma(1-\alpha)\) as \(s\to\infty\) (equivalently \(E_\alpha(-x)\sim x^{-1}/\Gamma(1-\alpha)\) along the negative real axis).

5. **Convex subdifferential and maximal monotonicity.**
   R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970; H. Brézis, *Opérateurs maximaux monotones et semi-groupes de contractions dans les espaces de Hilbert*, North-Holland, 1973.
   Used for: \(\partial\varphi(u)\neq\emptyset\) and bounded by \(L\) for a finite \(L\)-Lipschitz convex \(\varphi\) on \(\mathbb R^d\), monotonicity
   \(\langle\xi-\eta,u-v\rangle\ge0\), closed graph, and maximal monotonicity of the subdifferential of a continuous convex function.

6. **Measurable selections and fixed-point theorem.**
   C. Castaing, M. Valadier, *Convex Analysis and Measurable Multifunctions*, Lecture Notes in Mathematics 580, Springer, 1977; S. Kakutani, “A generalization of Brouwer's fixed point theorem,” *Duke Math. J.* 8 (1941), 457--459; I. L. Glicksberg, “A further generalization of the Kakutani fixed point theorem, with application to Nash equilibrium points,” *Proc. Amer. Math. Soc.* 3 (1952), 170--174; also P. Aubin and H. Frankowska, *Set-Valued Analysis*, Birkhäuser, 1990.
   Used for: existence of a measurable selection of \(t\mapsto\partial\varphi(v(t))\), and the Kakutani--Glicksberg fixed point theorem on the compact convex set \(K\subset C([0,T];\mathbb R^d)\).

## B. Prior accepted project inputs (used, not reproved)

1. `results/fractional_calculus_survey.tex` — definitions of the Riemann--Liouville integral and Caputo derivative, the power-kernel normalization, the warning that finite Leibniz and chain rules fail (so local energy identities cannot be obtained by formal product differentiation), and the reduction of Caputo initial-value problems to Volterra integral equations.
2. `results/open_problem_7_2_findings.md`, especially §7 (member report `.ultramath/smy2y9i43/m1/report.md`) — accepted natural-solution analysis: for an admissible Sonine kernel, natural Caputo solutions are equivalent to the corresponding Volterra integral equation on the appropriate spaces. The present report only needs the classical power-kernel case \(\kappa(t)=t^{\alpha-1}/\Gamma(\alpha)\), which is the prototype \((h_\alpha,h_{1-\alpha})\) Sonine pair.
3. `results/open_problem_7_3_findings.md` — consulted for the project's general distinction between kernel positivity, Sonine pairs, and physical passivity. None of those classification results is re-used as a black box in the proofs below; the positivity lemma of §1 is proved directly for \(I_0^\alpha\).

No results of the current swarm's other directions (`d1`--`d6`) are assumed. The scalar Sonine-kernel finite-arrest/selection problem is not the target here: the exact power-kernel Coulomb profile is used only as a benchmark for the operator theory, the non-extinction comparison, and the \(\alpha\to0\) and \(\alpha\to1\) limits.

## C. Results proved in this report

All of the following are proved from the tools in Part A and the definitions in the report, without citing external theorems beyond those listed:

- **Lemma 1.1:** strict positivity and Fourier representation of the quadratic form \(\int_0^T\langle z,I_0^\alpha z\rangle\,dt\) for \(0<\alpha<1\), plus the pointwise-sign counterexample in Remark 1.2.
- **Theorem 2.1:** existence of a mild solution of
  \({}^C D^\alpha u+\partial\varphi(u)\ni f\) for every \(L\)-Lipschitz convex \(\varphi\), via a compact Kakutani fixed point argument and measurable selections; Hölder regularity (2.1).
- **Theorem 2.2:** uniqueness via Lemma 1.1 and monotonicity; no pointwise fractional chain rule is used.
- **Theorem 2.3:** continuous dependence on \((u_0,f)\).
- **Proposition 2.4:** equivalence of the mild solution with the classical Caputo inclusion when the selected residual is \(C^1\).
- **Theorem 4.1 and Corollary 4.2:** explicit isotropic Coulomb solution for all \(0<\alpha<1\), exact finite extinction time \(\tau_\alpha\), and the strict post-arrest inequality \(\|{}^C D_{0+}^\alpha u(t)\|<\mu\) for \(t>\tau_\alpha\).
- **Proposition 5.1:** explicit Mittag--Leffler solution for the quadratic potential, strict positivity for all finite time, non-extinction, and algebraic tail \(t^{-\alpha}\).
- **Proposition 6.1:** explicit nonmonotone discontinuous law with infinitely many delayed-start solutions from zero initial datum.
- **Theorem 7.1:** uniform convergence as \(\alpha\uparrow1\) to the integer-order maximal-monotone differential inclusion \(u'+\partial\varphi(u)\ni f\).
- **Proposition 7.2:** singular \(\alpha\downarrow0\) limit of the Coulomb solution with sharp threshold at \(\|u_0\|=\mu\), jump at \(t=0\), and algebraic resolvent profile for \(t>0\).
- **Propositions 8.1--8.2:** explicit failure of the fractional chain rule and of local pointwise stored-energy formulas.

## D. Verification

`verify_fractional_convex.py` (in this directory) runs SymPy symbolic checks and mpmath high-precision numerical checks for the power identities, the chain-rule difference, the Fourier positivity constant (against the exact integral \(Q=1/((\alpha+3)\Gamma(\alpha+2))\) for \(z(t)=t\), \(\alpha=\tfrac12\)), the Beta identity and stuck-phase derivative bounds, the Mittag--Leffler positivity/tail, and the \(\alpha\downarrow0\) extinction-time asymptotics. Its saved output is `verification_output.txt`. All assertions pass.

## E. Items not verified or left open

The items in §10 of `report.md` are explicitly not claimed. In particular:

- no theorem is claimed for the indicator potential \(I_K\) or for moving convex sets (unbounded normal cone \(N_{K(t)}\));
- no classification is claimed for general Sonine kernels or Caputo orders \(\alpha\ge1\);
- no literature priority or exhaustive bibliography search is claimed;
- numerical checks support, but do not replace, the analytic proofs; all analytic identities used in the proofs are certified symbolically or by explicit Beta/Fourier formulas.
