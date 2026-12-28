# Sources and provenance

## 1. Classical mathematical inputs

These are standard results used as inputs; no priority is claimed for them.

- **Löwner's theorem for operator-monotone functions** on \((0,\infty)\), including: equivalence of operator monotonicity, matrix monotonicity of all orders, and positivity of all Loewner matrices; real analyticity; and the integral representation (2.6)–(2.7).
  - K. Löwner, *Über monotone Matrixfunktionen*, Math. Z. **38** (1934), 177–216.
  - W. F. Donoghue, *Monotone Matrix Functions and Analytic Continuation*, Springer-Verlag, 1974 (Chapter V).
  - R. Bhatia, *Matrix Analysis*, Springer, 1997 (Chapter V).
- **Schur product/Schur multiplier elementary criterion**: we prove in Lemma 1.1 that the Schur multiplier \(Y\mapsto A\circ Y\) is completely positive iff \(A\ge0\). The proof is self-contained and uses only positivity of block matrices.
- **Riesz/Dunford functional calculus and resolvent identity** for bounded self-adjoint operators: standard operator theory inputs, used in Lemma 2.4 and the dominated-convergence estimate of Section 4.
- **Spectral theorem and functional calculus** for bounded self-adjoint operators on complex Hilbert spaces: standard input.
- **Beta integral**
  \[
  \int_0^\infty \frac{u^{p-1}}{1+u}\,du=\frac{\pi}{\sin(\pi p)},\qquad 0<p<1,
  \]
  used for the representation of \(t^\alpha\) with \(0<\alpha<1\).
- **Elementary power series for \((1+Z)^\alpha\)** in a bounded operator \(Z\) with \(\|Z\|<1\), used in Section 5.4.
- **Operator monotonicity of \(t^s\) on \([0,\infty)\) for \(0<s\le1\)** (from the same scalar integral representation) and **Kato's representation theorem for bounded symmetric form perturbations**, used in the unbounded positive-order extension (Theorem 1.4, Facts A–B). Both are standard; the proofs of the other facts in Section 5.6 are self-contained.

## 2. Archived project inputs

- **Volume I, Part VI** (`results/fractional_quantum_mechanics_findings.tex`, Part VI; original report `.ultramath/smy3ieoz7/m3/report.md`):
  - Lemma 6.1: Fréchet derivative of \(A\mapsto A^\alpha\) at a positive definite finite matrix is a Schur multiplier, and for \(0<\alpha<1\) has the positive resolvent integral.
  - Theorem 6.2: for finite-dimensional positive definite \(X\), \(D_\alpha(X)\) is completely positive for every \(X\) iff \(0<\alpha\le1\); for every \(\alpha>1\) there exists an explicit counterexample \(X=\operatorname{diag}(1,r)\) with large \(r\).
  - Open point 2 in §“Open points” (`results/fractional_quantum_mechanics_findings.tex` around line 5727): “The finite-dimensional Fréchet derivative and unital-channel results should be extended to bounded/unbounded operators with domains … a full unbounded-operator theorem is left open.”
  This report settles the bounded infinite-dimensional part completely and gives the exact fixed-state classification for powers, while explicitly not claiming the unbounded-domain part.
- **Volume III, report m2** (`results/fractional_quantum_mechanics_findings_iii/swarm_smy54xc8w_m2/report.md`):
  - Classification of real-order matrix monotonicity/convexity of \(t^p\) on finite positive matrices, including negative orders:
    \(t^p\) is operator monotone nondecreasing for \(0\le p\le1\), operator monotone nonincreasing for \(-1\le p\le0\), and neither for other real \(p\).
  This report does not reprove those matrix-monotonicity statements; it uses the same classical Löwner criterion and adds the CP/Fréchet-derivative classification on bounded infinite-dimensional Hilbert spaces plus the exact \(\alpha>1\) scalar-state characterization. Note that for \(p<0\) the derivative \(D_p(X)\) is not positive because \(D_p(X)[I]=pX^{p-1}<0\), despite \(t^p\) being operator monotone nonincreasing; CP of the derivative selects the nondecreasing orientation.
- **Volume II, report m8** (`results/fractional_quantum_mechanics_findings_ii/swarm_smy530777_m8/report.md`) and **Volume III, report m2** are context for the scalar integral representation of fractional powers, not used as a theorem in the new proofs beyond the elementary Beta integral.
- **Volume III, report m4** (`results/fractional_quantum_mechanics_findings_iii/swarm_smy54xc8w_m4/report.md`) concerns time-fractional Liouville CP thresholds for bounded finite-dimensional \(H\); it is not duplicated here. The present report concerns spatial/operator fractional-power Fréchet derivatives.

## 3. New material proved in this report

Everything below is proved in `report.md` and is not contained in the archived reports:

1. **Theorem 1.1**:
   - finite-dimensional equivalence: \(D_f(X)\) is CP for every positive definite finite matrix \(X\) iff \(f\) is operator monotone, for every \(C^1\) function \(f\);
   - infinite-dimensional bounded-operator extension: for real-analytic \(f\) on \((0,\infty)\) and every bounded self-adjoint \(X\) with \(X\ge cI>0\) on an infinite-dimensional Hilbert space, \(D_f(X)\) is CP for all such \(X\) iff \(f\) is operator monotone;
   - proof via Schur multiplier reduction, block embeddings, and the Löwner integral representation with explicit dominated-convergence estimate giving the CP derivative representation (4.1).
2. **Theorem 1.2**:
   - for \(0\le\alpha\le1\), CP derivative on every \(X\in\mathcal P_c(\mathcal H)\) with explicit positive integral (1.1);
   - for \(\alpha>1\), exact fixed-state dichotomy: \(D_\alpha(X)\) is CP iff it is positive iff \(X=cI\), \(c>0\);
   - for \(\alpha<0\), never positive.
3. **Determinant inequality (5.1)–(5.2)**: for every \(\alpha>1\) and \(0<s<t\),
   \[
   \left(\frac{t^\alpha-s^\alpha}{t-s}\right)^2>\alpha^2(st)^{\alpha-1},
   \]
   proved via \(H(w)=w^{\beta+2}-w^{-\beta}-(\beta+1)(w^2-1)\) with \(H'''(w)>0\).
4. **Spectral-compression obstruction (5.3)**: for any non-scalar \(X\in\mathcal P_c(\mathcal H)\), an explicit positive rank-one \(Y=|u_1+u_2\rangle\langle u_1+u_2|\) yields a two-dimensional compression with negative determinant; hence \(D_\alpha(X)\) is not positive.
5. **Theorem 1.4 (unbounded positive-order extension)**: for unbounded self-adjoint \(X\ge cI>0\) and \(0<\alpha<1\), the fractional-power difference \((X+tY)^\alpha-X^\alpha\) is bounded for bounded self-adjoint \(Y\) and has the exact norm expansion (1.6)–(1.7) with bounded CP derivative \(\Phi_{\alpha,X}\); proof via comparison of fractional-power form domains, quadratic-form resolvent representation (5.5), and bounded-form perturbation (Kato representation theorem).
6. **Corollary 1.3**: the non-power example \(f(t)=\log t\) and its explicit CP derivative integral (1.5).

## 4. Verification files

- `verify.py`: deterministic symbolic/numerical checks (described in Section 8 of `report.md`).
- `verify_output.txt`: saved output of `python3 verify.py`, ending in `ALL CHECKS PASSED`.

No literature-priority claim is made for any of the new statements.
