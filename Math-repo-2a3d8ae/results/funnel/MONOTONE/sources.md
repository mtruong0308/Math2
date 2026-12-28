# Sources and provenance

This file separates archived project inputs, classical background, and the new material proved in `report.md`.

## 1. Archived project inputs

The following accepted material from swarm `smy3ieoz7` (volume I, Part VI, member `m3`, consolidated in `results/fractional_quantum_mechanics_findings.tex`) is used as input:

- **Definitions and conventions** for \(A\mapsto A^p\) on positive semidefinite matrices, operator monotonicity, operator convexity/concavity, and the finite-dimensional spectral calculus (Part VI, §1).
- **Lemma 2.1** (resolvent variational formula): \(X\mapsto(X+sI)^{-1}\) is operator monotone decreasing and operator convex. A short proof is recalled in `report.md` for convenience, as it is a basic tool.
- **Lemma 2.2** (positive-order integral representations): for \(0<p<1\),
  \(A^p=\frac{\sin(\pi p)}{\pi}\int_0^\infty A(A+sI)^{-1}s^{p-1}\,ds\);
  for \(1<p<2\),
  \(A^p=\frac{\sin(\pi(p-1))}{\pi}\int_0^\infty A^2(A+sI)^{-1}s^{p-2}\,ds.\)
- **Theorem 3.1** (sublinear range): \(t^p\) is operator monotone increasing and operator concave on \([0,\infty)\) for \(0\le p\le1\).
- **Theorem 3.2** (convex range): \(t^p\) is operator convex on \([0,\infty)\) for \(1\le p\le2\).
- **Counterexample 4.1** (singular monotonicity counterexample): with
  \(A_0=\operatorname{diag}(1,0)\), \(B_0=A_0+vv^T\), \(v=(c,s)^T\), \(s=\sqrt{1-c^2}\),
  \[
  \det(B_0^q-A_0^q)
  =(1-c^2)\left[(1-c^2)^{q-1}
    -\frac{(1+c)^{q-1}+(1-c)^{q-1}}2\right]<0
  \qquad(q>1).
  \]
  In this report this formula is used only to obtain positive-definite counterexamples on \((0,\infty)\) by adding \(\varepsilon I\) and using continuity.
- **Open point 1 of Part VI** asked for the extension to negative powers on \((0,\infty)\); Theorem 0.1 of this report settles it.

No other archived theorem is used as a mathematical input. The archived definitions and positive-order sufficiency are not claimed as new here.

## 2. Classical / standard background

All of the following are elementary or standard finite-dimensional facts and are either proved in `report.md` or invoked in their standard form:

- Spectral theorem for Hermitian matrices and the finite-dimensional functional calculus \(f(A)=\sum_j f(\lambda_j)P_j\).
- Positivity in the Loewner order and monotonicity of inversion on the positive-definite cone (proved via the resolvent variational formula in Lemma 1.1).
- The Beta integral \(\int_0^\infty u^{p-1}/(1+u)\,du=\pi/\sin(\pi p)\) for \(0<p<1\) (used with \(p=\alpha+1\in(0,1)\) for the negative-order representation).
- Continuity of \(X\mapsto X^q\) on positive semidefinite matrices for fixed \(q>0\), used to pass from the singular archived pair to positive-definite perturbations.
- Elementary one-variable calculus: strict convexity/concavity of \(t^p\) on \((0,\infty)\), Taylor's theorem with second-derivative bound, and the arithmetic–geometric mean inequality.
- Standard \(2\times2\) eigenvector/eigenvalue formula for a symmetric matrix and the rank-one determinant identity \(\det(E+t\,|v\rangle\langle v|)=\det E+t\langle w,Ew\rangle\) for \(v\perp w\), proved directly in Lemma 3.1.

No Löwner representation theorem, Bendat–Sherman theorem, or other operator-monotone classification theorem is needed for the new arguments.

## 3. New material proved in this report

The following statements and constructions are proved in `report.md`:

- **Lemma 1.2 (negative-order integral representation):**
  \[
  t^p=\frac{-\sin(\pi p)}{\pi}\int_0^\infty \frac{s^p}{t+s}\,ds
  \qquad(-1<p<0),
  \]
  and its matrix version (1.3). This yields directly that \(A\mapsto A^p\) is operator monotone decreasing and operator convex for \(-1<p<0\) (with endpoints \(p=-1,0\)).
- **Positive-definite monotonicity counterexamples:** perturbing the archived singular pair to \(A_\varepsilon,B_\varepsilon\in\mathcal P_2\) gives failure of nondecreasing monotonicity for every \(p>1\); inversion then gives failure of nonincreasing monotonicity for every \(p<-1\).
- **Scalar failures:** explicit \(A=I_2\), \(B=3I_2\) show non-convexity for \(0<p<1\) and non-concavity for \(p<0\) and \(p>1\).
- **Convexity failure for \(p>2\):** the projection/rank-one family
  \(A=|e_1\rangle\langle e_1|\), \(B_\lambda=\lambda Q\), \(Q=\frac12\begin{pmatrix}1&1\\1&1\end{pmatrix}\), with the explicit choice
  \(\lambda+1=2\cdot4^{p/(p-2)}\), proves
  \(\langle v,((A^p+B_\lambda^p)/2-((A+B_\lambda)/2)^p)v\rangle\le -(2^{p-4}-1/4)<0\).
  An explicit positive-definite perturbation bound (3.10) yields \(A_\varepsilon,B_{\varepsilon,\lambda}\in\mathcal P_2\) violating convexity.
- **Convexity failure for \(p<-1\):** the explicit shared-eigenvalue family
  \(A_r=\operatorname{diag}(1,r)\), \(B_d=U\operatorname{diag}(1,d)U^T\),
  \(U=\begin{pmatrix}c&-s\\s&c\end{pmatrix}\), \(c=\sqrt{1-\sigma}\), \(s=\sqrt{\sigma}\),
  with \(\sigma_q=\min\{\frac12,\frac{2(q-1)}{q(q+1)}\}\), together with the rank-one asymptotic Lemma 3.1, gives a negative \((1,1)\)-entry for some \(r,d>0\) and hence convexity failure for every \(p=-q<-1\).
- **Theorem 0.1:** the complete real-order classification on \(\mathcal P_n\) for all \(n\ge2\), the independence of the order \(n\ge2\) by \(2\times2\) embeddings, and the comparison with the scalar \(n=1\) classification.

No literature-priority claim is made for any of these statements.

## 4. Verification artifacts

- `verify.py`: deterministic Python 3 verification script using NumPy, SciPy, mpmath and SymPy.
- `verification_output.txt`: saved output of `python3 verify.py`, ending with `ALL CHECKS PASSED`.
