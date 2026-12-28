# Sources and provenance

## 1. Classical mathematical inputs

These are standard results used as tools; no literature-priority claim is made for them.

- **Löwner's theorem and integral representation** for operator-monotone functions on \((0,\infty)\): equivalence of operator monotonicity, positivity of all Loewner matrices, real analyticity, and the representation
  \[
  f(t)=a+bt+\int_0^\infty\left(\frac{\lambda}{1+\lambda^2}-\frac1{t+\lambda}\right)d\nu(\lambda),
  \qquad \int_0^\infty\frac{d\nu(\lambda)}{1+\lambda^2}<\infty,
  \]
  with \(b\ge0\) and \(\nu\) a positive Borel measure.
  - K. Löwner, *Über monotone Matrixfunktionen*, Math. Z. **38** (1934), 177–216.
  - W. F. Donoghue, *Monotone Matrix Functions and Analytic Continuation*, Springer, 1974 (Ch. V).
  - R. Bhatia, *Matrix Analysis*, Springer, 1997 (Ch. V).
  The same representation is used as an explicitly identified input in archived report `iv/m4` (Lemma 2.3 there).
- **Spectral theorem and Borel functional calculus** for self-adjoint operators, bounded or unbounded, on complex Hilbert spaces; standard operator-theory input.
- **Resolvent identity** for self-adjoint operators:
  \((A+\lambda I)^{-1}-(B+\lambda I)^{-1}=(A+\lambda I)^{-1}(B-A)(B+\lambda I)^{-1}\), together with the bound \(\|(A+\lambda I)^{-1}\|\le(\lambda+c)^{-1}\) for \(A\ge cI\) and \(\le\lambda^{-1}\) for \(A\ge0\).
- **Bounded perturbation preserves the domain**: if \(A\) is self-adjoint on \(D\) and \(T\) is bounded self-adjoint, then \(A+T\) is self-adjoint on \(D\). Used to identify \(D(A)=D(B)\) in Lemma 2.3.
- **Elementary Schur-multiplier criterion** for finite matrices: \(Y\mapsto L\circ Y\) is completely positive iff \(L\ge0\); proved in the report (and already proved in `iv/m4`, Lemma 1.1).
- **Beta integral** \(\int_0^\infty u^{p-1}(1+u)^{-1}du=\pi/\sin(\pi p)\), \(0<p<1\), and its consequences for \(d\nu(s)=\frac{\sin(\pi\alpha)}{\pi}s^\alpha ds\) in the fractional-power case.

## 2. Archived project inputs

- **`results/fractional_quantum_mechanics_findings_iv/swarm_smy56e487_m4/report.md`** (swarm `smy56e487`, m4):
  - Theorem 1.1: bounded infinite-dimensional Löwner–Fréchet CP characterization for real-analytic \(f\) and bounded self-adjoint \(X\in\mathcal P_c(\mathcal H)\);
  - Theorem 1.2: fixed-state fractional-power classification on bounded \(X\);
  - Theorem 1.4: for unbounded self-adjoint \(X\ge cI>0\) and \(0<\alpha<1\), the fractional-power difference is bounded with norm expansion and CP derivative \(\Phi_{\alpha,X}(Y)=\frac{\sin(\pi\alpha)}{\pi}\int s^\alpha(X+sI)^{-1}Y(X+sI)^{-1}ds\);
  - Section 7 explicitly leaves the general unbounded-operator theorem and the unbounded-domain case open ("The unbounded-domain case is not claimed here").
  This report reuses the bounded necessity direction and the fractional-power special case only as archived inputs/comparison, and settles the unbounded case for all operator-monotone functions and the boundary-zero extension.
- **`results/fractional_quantum_mechanics_findings.tex`**, Part VI / Open point 2 (around line 5727; original report `.ultramath/smy3ieoz7/m3/report.md`): finite-dimensional Fréchet derivative threshold and the open problem of extending bounded/unbounded operators with domains.
- **`results/fractional_quantum_mechanics_findings_iii/swarm_smy54xc8w_m2/report.md`** (swarm `smy54xc8w`, m2): real-order matrix monotonicity/convexity of \(t^p\); context for the orientation of operator-monotone powers, not duplicated here.

## 3. New material proved in this report

Everything below is proved in `report.md` and is not contained in the archived reports:

1. **Lemma 2.3 (unbounded resolvent-difference formula)** for all operator-monotone \(f\), self-adjoint \(A,B\ge0\) with bounded difference, both when \(A,B\ge cI\) and when \(A,B\ge0\) touch \(0\) with \(f'(0+)<\infty\).
2. **Theorem 1.1 (Unbounded Löwner–Fréchet CP theorem)**:
   - equivalence of operator monotonicity and existence + complete positivity of the bounded norm derivative at every self-adjoint \(X\ge cI\), bounded or unbounded;
   - explicit CP integral formula (1.2);
   - explicit bounds \(\|D_f(X)[Y]\|\le f'(c)\|Y\|\) and \(\|R(t,Y)\|\le\frac23|t|^2\|Y\|^2(-f''(c))\);
   - boundedness on all Schatten ideals \(\mathcal S_p\) with the same constant.
3. **Theorem 1.2 (boundary-zero extension)**: self-adjoint \(X\ge0\) with \(0\in\sigma(X)\) allowed; condition \(f'(0+)<\infty\) gives bounded CP derivative via the same resolvent integral; condition \(-f''(0+)<\infty\) gives the exact \(O(t^2)\) remainder bound \(\frac12|t|^2\|Y\|^2(-f''(0+))\).
4. **Proposition 1.3**: sharp counterexample \(X=\operatorname{diag}(0,1,2,\dots)\), \(Y=P_0\), \(f(t)=t^\alpha\) showing failure of bounded differentiability when \(f'(0+)=\infty\).
5. **Proposition 1.4**: for \(\alpha>1\) and unbounded \(X\ge cI\), the difference quotient along \(Y=I\) is unbounded, so no bounded Fréchet derivative exists on \(\mathcal B(\mathcal H)\).
6. Concrete new non-power corollaries for \(f(t)=\log t\), \(f(t)=t/(1+t)\), \(f(t)=\log(1+t)\), \(f(t)=(1+t)^\alpha-1\) at unbounded operators (including \(0\in\sigma(X)\) in the boundary cases).

## 4. Verification files

- `verify.py`: deterministic symbolic/numerical verification (described in Section 7 of `report.md`).
- `verify_output.txt`: saved output of `python3 verify.py`, ending in `ALL CHECKS PASSED (46 checks)`.

No literature-priority claim is made for any of the new statements.
