# References and provenance

This file separates the inputs used in `report.md` into archived inputs, classical/standard background, and results proved in this report.

## 1. Archived inputs (swarm `smy3ieoz7`)

- **Archived report m3:** `Fractional powers of quantum observables and density matrices: sharp Löwner thresholds, operator-ordering obstructions, and entropy counterexamples`, `.ultramath/smy3ieoz7/m3/report.md` (swarm `smy3ieoz7`, member m3).
  - Section 1.2 supplies the definitions of density matrix, fractional purity, Rényi entropy \(S_\alpha\), and the convention \(S_1\) (von Neumann entropy).
  - **Counterexample 5.4** proves non-concavity of \(S_3\) at the rational pair \(\rho=\operatorname{diag}(1/10,9/10)\), \(\sigma=\operatorname{diag}(1/4,3/4)\), with the exact identity \(T(7/40)^2-T(1/10)T(1/4)=5049/2560000>0\), where \(T(p)=p^3+(1-p)^3\).
  - **Open point 3** asks for the exact set of orders \(\alpha>1\) (and dimensions) for which \(S_\alpha\) is concave on density matrices; only the failure at \(\alpha=3\) was established there.
- **Consolidated volume:** `results/fractional_quantum_mechanics_findings.tex` and `results/fractional_quantum_mechanics_findings_humanized.tex`, Part VI (archived m3 material). The present report answers Open point 3 in the explicit dimension \(n=2\).

No other archived theorem is used as an input. The archived order-3 rational check is reproduced in `verify.py` only as a consistency check, not used in the proof.

## 2. Classical / standard background

All of the following are elementary and are either proved in `report.md` or invoked in their standard finite-dimensional form:

- Spectral theorem for Hermitian \(2\times2\) matrices, definition of \(\rho^\alpha\) by functional calculus, and unitary invariance of traces and spectra.
- Finite-dimensional trace norm \(\|A\|_1=\operatorname{Tr}|A|\) for Hermitian \(A\), its variational formula \(\|A\|_1=\max_{U\text{ unitary}}|\operatorname{Tr}(UA)|\), and the triangle inequality (both justified in §1 of `report.md` from the singular value decomposition).
- Elementary one-variable calculus: tangent inequalities for \(u^s\) at \(u=1\) (concavity for \(0<s<1\), convexity for \(-1<s<0\)), Taylor expansion of \(\log(1-x)\), and the second-derivative test.
- Rényi entropy and von Neumann entropy conventions (as recalled in archived m3, §1.2; the original Rényi reference is A. Rényi, "On measures of entropy and information", Proc. 4th Berkeley Symp. Math. Statist. Probab., 1961). No result from the literature beyond the definitions is needed.

## 3. New inputs proved in this report

The following are proved self-containedly in `report.md`, with no reliance on unproved external theorems:

- **Lemma 2.1:** spectral reduction \(S_\alpha(\rho)=h_\alpha(r(\rho))\) and convexity of the eigenvalue spread \(r(\rho)=|\lambda_1-\lambda_2|\) under convex combinations.
- **Lemma 2.2:** the radial concavity criterion on \(\mathcal D_2\).
- **Lemma 3.1:** the exact second-derivative identity
  \[
  A_q(r)^2 L_q''(r)=q(1-r^2)^{q-1}G_{q-1}\!\left(\frac{1+r}{1-r}\right)
  \]
  with \(A_q(r)=(1+r)^q+(1-r)^q\), \(L_q=\log A_q\), and \(G_s(t)=s(t+t^{-1})+2s+2-(t^s+t^{-s})\).
- **Lemma 3.2:** the sign theorem for \(G_s(t)\) on the three parameter ranges \(-1<s<0\), \(0<s\le1\), \(s>1\).
- **Lemma 3.3:** the sign of \(h_q''\): negative for \(0<q\le2\) (with \(q=1\) handled separately), positive near the pure-state boundary for \(q>2\).
- **Theorem 0.1:** concavity of \(S_\alpha\) on \(\mathcal D_2\) exactly for \(0<\alpha\le2\), failure for every \(\alpha>2\), including the explicit one-parameter diagonal family in §4.3 and its asymptotic \(E_q(\varepsilon)=-\frac q4\varepsilon^2+o(\varepsilon^2)\).

No literature-priority claim is made for any of these statements.

## 4. Verification artifacts

- `verify.py`: deterministic Python verification script (SymPy, mpmath, NumPy; fixed seeds).
- `verification_output.txt`: saved output of `python3 verify.py`, ending with `ALL CHECKS PASSED`.
