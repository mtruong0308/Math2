# References

## A. Classical/known results used in this report

The following are classical inputs. The present report does not claim them as new; the proofs in `report.md` either give elementary derivations for the special case $f(t)=t^\alpha$ or invoke the stated classical theorem explicitly.

1. **Löwner's theorem and monotone matrix functions.**
   K. Löwner, *Über monotone Matrixfunktionen*, Mathematische Zeitschrift **38** (1934), 177–216.
   Used for the context and the classical characterization of operator monotone functions; the sufficiency and failure statements for $t^\alpha$ in the present report are proved directly in Sections 2–4.

2. **Heinz inequality / operator monotonicity of sublinear powers.**
   E. Heinz, *Beiträge zur Störungstheorie der Spektralzerlegung*, Mathematische Annalen **123** (1951), 415–438.
   Classical operator-monotonicity inequality for $0<\alpha\le1$; the present report gives a self-contained resolvent-integral proof for $t^\alpha$.

3. **Operator convex functions and divided differences.**
   J. Bendat and S. Sherman, *Monotone and convex operator functions*, Transactions of the American Mathematical Society **79** (1955), 58–71.
   Used in Counterexample 4.3(4) for the characterization that an operator convex $f$ with $f(0)=0$ has operator monotone divided difference $t\mapsto f(t)/t$. The explicit counterexamples for convexity in the other ranges are proved directly here.

4. **Matrix analysis, Schatten norms and trace inequalities.**
   R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics **169**, Springer, New York, 1997.
   Standard reference for Schatten duality, trace inequalities, and matrix-monotone/convex functions used in Proposition 5.1 and the background of Sections 3–4.

5. **Operator Jensen inequality for unital CPTP maps (Davis–Choi–Jensen).**
   C. Davis, *A Schwarz inequality for convex operator functions*, Proceedings of the American Mathematical Society **8** (1957), 42–44;
   M.-D. Choi, *A Schwarz inequality for positive linear maps on $C^*$-algebras*, Illinois Journal of Mathematics **18** (1974), 565–574.
   Used in Proposition 5.2 and Corollary 5.3 for unital CPTP maps applied to operator convex/concave $t^\alpha$. The finite-dimensional statement is standard.

6. **Rényi entropy and quantum entropies.**
   A. Rényi, *On measures of entropy and information*, Proceedings of the Fourth Berkeley Symposium on Mathematical Statistics and Probability **1** (1961), 547–561;
   I. Bengtsson and K. Życzkowski, *Geometry of Quantum States: An Introduction to Quantum Entanglement*, Cambridge University Press, 2006 (Chapter 12 on density matrices and entropies).
   Used for the definition of $S_\alpha$ and the classical background on concavity of Rényi/von Neumann entropy; the order-3 counterexample in Counterexample 5.4 is verified here.

7. **Convexity of Schatten power functions.**
   The fact that $A\mapsto\operatorname{Tr}|A|^p$ is convex for $p\ge1$ (Schatten $p$-power convexity) is classical; Proposition 5.1 gives a short proof from Schatten duality. Schatten duality itself is standard (see Bhatia, 1997).

8. **Classical Rényi/von Neumann entropy monotonicity.**
   The monotonicity of von Neumann entropy under unital CPTP maps used in Corollary 5.3 is the classical data-processing inequality for quantum relative entropy; the finite-order ($0<\alpha\le2$) purity/entropy monotonicity is derived here from operator concavity/convexity and the Davis–Choi–Jensen inequality.

## B. Results derived in this report (no priority claim)

The following statements, explicit matrices and numerical checks are proved in `report.md`; they are not attributed to the classical literature, and no claim of priority is made.

1. **Self-contained resolvent-integral proofs** of operator monotonicity and operator concavity for $0\le\alpha\le1$, and operator convexity for $1\le\alpha\le2$ (Theorems 3.1–3.2, Lemma 2.1–2.2).

2. **Explicit monotonicity counterexample for every $\alpha>1$** (Counterexample 4.1): for $A=\operatorname{diag}(1,0)$ and $B=A+|v\rangle\langle v|$ with $v=(c,\sqrt{1-c^2})^T$, $0<c<1$,
   $$\det(B^\alpha-A^\alpha)=(1-c^2)\left[(1-c^2)^{\alpha-1}-\frac{(1+c)^{\alpha-1}+(1-c)^{\alpha-1}}2\right]<0.$$
   This yields the sharp operator-order threshold $\alpha=1$ for fractional powers of Hamiltonians (Corollary 4.2, Proposition 7.1).

3. **Explicit convexity counterexamples** for $0<\alpha<1$ and $\alpha=3$ (Counterexample 4.3), together with the classical Bendat–Sherman argument for all $\alpha>2$, and the sharp classification table in Theorem 4.5.

4. **Trace power convexity/concavity** (Proposition 5.1), the **fractional purity sign flip under unital channels** (Proposition 5.2: $P_\alpha$ increases for $0<\alpha<1$ and decreases for $1<\alpha\le2$), and the Rényi entropy monotonicity consequence (Corollary 5.3).

5. **Exact rational Rényi-3 concavity counterexample** (Counterexample 5.4) for $\rho=\operatorname{diag}(1/10,9/10)$ and $\sigma=\operatorname{diag}(1/4,3/4)$:
   $$T(7/40)^2-T(1/10)T(1/4)=\frac{5049}{2560000}>0.$$

6. **Sharp complete-positivity threshold for the Fréchet derivative of $A\mapsto A^\alpha$** (Lemma 6.1, Theorem 6.2, Corollary 6.3): the derivative is CP for every positive definite $X$ exactly for $0<\alpha\le1$; for every $\alpha>1$ there is a positive definite $X$ where it is not positive.

7. **Numerical verification script and output**:
   - `verify.py`
   - `verification_output.txt`

## C. Background relation to fractional quantum mechanics

The report is an operator-calculus study of the fractional power operation itself. It does not use the literature on fractional Schrödinger equations as a premise and does not assert a physical replacement for standard quantum mechanics. Standard background on fractional Laplacians and Laskin-type equations is outside the scope of the exact finite-dimensional statements proved here.
