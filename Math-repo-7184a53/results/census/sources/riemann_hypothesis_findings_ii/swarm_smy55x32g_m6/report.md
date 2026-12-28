# Degree-two fractional Jensen/Laguerre–Pólya preservation: an exact Riemann–Liouville classification

**Status.** This report settles one narrow open edge of Part I of the project's Riemann hypothesis findings volume: whether a restricted class of degree-\(\le 2\) positive Jensen/Laguerre–Pólya type polynomials is preserved by fractional Riemann–Liouville or Caputo operators. It proves an exact algebraic classification for all real-rooted quadratic polynomials. It does **not** prove the Riemann Hypothesis (RH), makes no claim about the full Laguerre–Pólya class or about fractional operators acting on the actual \(\Xi\)-function, and makes no literature-priority claim.

## 1. Setting and conventions

Let \(p\) be a real polynomial of degree at most \(2\) whose zeros are all real (counting multiplicity). We call the class of such polynomials \(\mathcal H_2\). The degree-\(2\) Jensen polynomials of the classical Pólya–Jensen theory are the first nontrivial discriminant case; the archived Part I already gave a degree-\(3\) counterexample to unconditional real-rootedness under a Riemann–Liouville half-derivative. Here we decide the complete degree-\(\le2\) question.

For \(\alpha>0\), let \(I_{0+}^{\alpha}\) and \(D_{0+}^{\alpha}\) be the left-sided Riemann–Liouville integral and derivative, and let \({}^{C}D_{0+}^{\alpha}\) be the Caputo derivative, with the conventions of Part I:
\[
I_{0+}^{\alpha}f(x)=\frac1{\Gamma(\alpha)}\int_{0}^{x}(x-t)^{\alpha-1}f(t)\,dt,
\qquad
D_{0+}^{\alpha}f(x)=\frac{d^{m}}{dx^{m}}I_{0+}^{m-\alpha}f(x),
\quad m=\lceil\alpha\rceil,
\]
\[
{}^{C}D_{0+}^{\alpha}f(x)=I_{0+}^{m-\alpha}f^{(m)}(x).
\]
For monomials \(x^{n}\),
\[
D_{0+}^{\alpha}x^{n}=\frac{\Gamma(n+1)}{\Gamma(n+1-\alpha)}x^{n-\alpha},
\qquad
{}^{C}D_{0+}^{\alpha}x^{n}=
\begin{cases}
0,&n<m,\\[2pt]
\dfrac{\Gamma(n+1)}{\Gamma(n+1-\alpha)}x^{n-\alpha},&n\ge m,
\end{cases}
\]
interpreted by continuity at integer \(\alpha\), with \(1/\Gamma\) at a pole set equal to \(0\). These formulas are valid for \(x>0\) and define the principal-branch fractional expressions.

If a fractional expression has the form \(x^{-\alpha}Q(x)\) (or \(x^{\alpha}Q(x)\)) with a polynomial \(Q\), then the factor \(x^{-\alpha}\) (respectively \(x^{\alpha}\)) has no zeros in \(\mathbb C\setminus(-\infty,0]\); real-rootedness of the fractional derivative/integral is therefore equivalent to hyperbolicity of its polynomial factor \(Q(x)\). This is the convention already used in Part I, Section 8. We write \(S\) and \(P\) for the root sum and root product:
\[
p(x)=a(x-r_1)(x-r_2),\qquad S:=r_1+r_2,\qquad P:=r_1r_2,
\]
so, after dividing by \(a\ne0\), \(p(x)\) is proportional to \(x^{2}-Sx+P\). Multiplying a polynomial by a nonzero constant does not affect its zeros, so we normalize \(a=1\) in the quadratic computations. Degree \(0\) and \(1\) cases are elementary and are recorded in §3.

## 2. Main classification

### Theorem A (Riemann–Liouville derivative, \(0<\alpha\le2\))

Let \(p\in\mathcal H_2\) have degree \(2\), with real zeros \(r_1,r_2\) and \(p(x)=a(x^{2}-Sx+P)\), \(a\ne0\).

1. **Sub-unit derivative, \(0<\alpha<1\).** \(D_{0+}^{\alpha}p\) is the product of \(x^{-\alpha}\) with a hyperbolic quadratic \(Q_\alpha(x)\) for every \(p\in\mathcal H_2\). More precisely, for \(x>0\),
   \[
   D_{0+}^{\alpha}p(x)=a\,x^{-\alpha}Q_\alpha(x),
   \qquad
   Q_\alpha(x)=A x^{2}+B x+C,
   \]
   \[
   A=\frac{2}{\Gamma(3-\alpha)},\qquad
   B=-\frac{S}{\Gamma(2-\alpha)},\qquad
   C=\frac{P}{\Gamma(1-\alpha)}.
   \]
   Its root sum and product have the signs of \(S\) and \(P\), respectively:
   \[
   \sum \text{roots}(Q_\alpha)=S\,\frac{2-\alpha}{2},
   \qquad
   \prod \text{roots}(Q_\alpha)=P\,\frac{(2-\alpha)(1-\alpha)}{2}.
   \]
   For \(0<\alpha<1\) both multiplying factors are positive, so the sign pattern is preserved.
   In particular, if \(p\) has two positive roots (respectively two negative, one of each sign, or a zero root), then \(Q_\alpha\) has the same sign pattern, and all roots of \(Q_\alpha\) are real. A double nonzero root of \(p\) splits into two distinct real roots of the same sign; \(p(x)=x^{2}\) gives \(Q_\alpha(x)=A x^{2}\).

2. **Unit order, \(\alpha=1\).** \(D_{0+}^{1}p(x)=p'(x)=a(2x-S)\) is linear and hyperbolic (root \(S/2\)).

3. **Super-unit derivative, \(1<\alpha<2\).** For \(x>0\),
   \[
   D_{0+}^{\alpha}p(x)=a\,x^{-\alpha}Q_\alpha(x),
   \qquad
   Q_\alpha(x)=\frac{2}{\Gamma(3-\alpha)}x^{2}
   -\frac{S}{\Gamma(2-\alpha)}x
   +\frac{P}{\Gamma(1-\alpha)}.
   \]
   The quadratic \(Q_\alpha\) is hyperbolic if and only if
   \[
   \boxed{\ (r_1-r_2)^{2}+\frac{4\alpha}{2-\alpha}\,r_1r_2\ge0\ }
   \qquad\Longleftrightarrow\qquad
   \boxed{\ S^{2}+\frac{8(\alpha-1)}{2-\alpha}\,P\ge0\ } .
   \tag{2.1}
   \]
   In particular:
   - if \(r_1r_2\ge0\) (same-sign roots or a zero root), (2.1) is automatic, and \(Q_\alpha\) is hyperbolic; if \(r_1r_2>0\), its two real roots have opposite signs; if \(r_1r_2=0\), one root is \(0\) and the other has sign of \(S\);
   - if \(r_1r_2<0\), write \(r_1=r>0\), \(r_2=-s<0\) (\(r,s>0\)); then (2.1) is equivalent to
     \[
     \frac{(r-s)^{2}}{rs}\ge\frac{8(\alpha-1)}{2-\alpha},
     \qquad\text{equivalently}\qquad
     \frac r s+\frac s r\ge \frac{2(3\alpha-2)}{2-\alpha}.
     \tag{2.2}
     \]
     Thus balanced opposite-sign roots fail for every \(1<\alpha<2\).
   - **Explicit sharp counterexample:** for every \(1<\alpha<2\),
     \[
     D_{0+}^{\alpha}(x^{2}-1)
     =\frac{x^{-\alpha}}{\Gamma(3-\alpha)}
       \bigl(2x^{2}+(2-\alpha)(\alpha-1)\bigr).
     \tag{2.3}
     \]
     The polynomial factor \(2x^{2}+(2-\alpha)(\alpha-1)\) has no real zeros and the roots of the fractional derivative factor are
     \[
     \pm i\sqrt{\frac{(2-\alpha)(\alpha-1)}{2}}.
     \]
     Thus \(p(x)=x^{2}-1\in\mathcal H_2\) is mapped to a non-real-rooted factor for every \(1<\alpha<2\).

4. **Order \(\alpha=2\).** \(D_{0+}^{2}p\) is a nonzero constant; hyperbolicity is vacuous (no zeros).

### Theorem B (Riemann–Liouville integral, \(\alpha>0\))

Let \(p(x)=a(x^{2}-Sx+P)\in\mathcal H_2\) have degree \(2\). For every \(\alpha>0\),
\[
I_{0+}^{\alpha}p(x)=a\,x^{\alpha}Q_{\alpha}^{I}(x),
\qquad
Q_{\alpha}^{I}(x)=\frac{2}{\Gamma(3+\alpha)}x^{2}
-\frac{S}{\Gamma(2+\alpha)}x
+\frac{P}{\Gamma(1+\alpha)}.
\]
The factor \(Q_{\alpha}^{I}\) is hyperbolic if and only if
\[
\boxed{\ (r_1-r_2)^{2}-\frac{4\alpha}{2+\alpha}\,r_1r_2\ge0\ }
\qquad\Longleftrightarrow\qquad
\boxed{\ S^{2}-\frac{8(1+\alpha)}{2+\alpha}\,P\ge0\ } .
\tag{2.4}
\]
Consequently:

- If \(r_1r_2\le0\) (opposite-sign roots or a zero root), (2.4) holds automatically for every \(\alpha>0\).
- If \(r_1r_2>0\) (same-sign roots), (2.4) is equivalent to
  \[
  \frac{(r_1-r_2)^{2}}{r_1r_2}\ge \frac{4\alpha}{2+\alpha}.
  \tag{2.5}
  \]
  When \(Q_{\alpha}^{I}\) is hyperbolic, its root sum and product have the signs of \(S\) and \(P\), so its root signs agree with those of \(p\).
- **Explicit sharp counterexample:** for every \(\alpha>0\),
  \[
  I_{0+}^{\alpha}\bigl((x-1)^{2}\bigr)
  =x^{\alpha}\left(
  \frac{2x^{2}}{\Gamma(3+\alpha)}
  -\frac{2x}{\Gamma(2+\alpha)}
  +\frac{1}{\Gamma(1+\alpha)}
  \right),
  \tag{2.6}
  \]
  whose quadratic factor has discriminant proportional to
  \[
  4-\frac{8(1+\alpha)}{2+\alpha}=-\frac{4\alpha}{2+\alpha}<0.
  \]
  Hence the double-root polynomial \((x-1)^{2}\in\mathcal H_2\) fails fractional-integral preservation for every \(\alpha>0\). (At \(\alpha=1\), \(I^{1}(x-1)^{2}=\frac13x(x^{2}-3x+3)\) and the quadratic factor has discriminant \(-3\).)

### Theorem C (Caputo derivative, all \(\alpha>0\))

For every \(\alpha>0\), the Caputo derivative \({}^{C}D_{0+}^{\alpha}\) maps every degree-\(\le2\) polynomial with real roots to a fractional expression whose polynomial factor is hyperbolic.

- If \(0<\alpha<1\) and \(p(x)=ax^{2}+bx+c\),
  \[
  {}^{C}D_{0+}^{\alpha}p(x)
  =x^{1-\alpha}\left(\frac{2a}{\Gamma(3-\alpha)}x+\frac{b}{\Gamma(2-\alpha)}\right),
  \tag{2.7}
  \]
  so its polynomial factor is linear (or constant), hence real-rooted. If \(p\) is linear, the result is a monomial \(b\Gamma(2)/\Gamma(2-\alpha)x^{1-\alpha}\), also real-rooted in the polynomial-factor sense.
- If \(1<\alpha<2\) and \(p\) has degree \(2\),
  \[
  {}^{C}D_{0+}^{\alpha}p(x)=\frac{2a}{\Gamma(3-\alpha)}x^{2-\alpha},
  \]
  whose polynomial factor is a constant (equivalently the monomial \(x^{2-\alpha}\) has only the boundary zero at \(0\)). Linear and constant polynomials are killed or reduced to constants.
- If \(\alpha\ge2\), \({}^{C}D_{0+}^{2}p=2a\), and for \(\alpha>2\) the Caputo derivative of a polynomial of degree \(\le2\) is \(0\).

Thus Caputo preservation in degree \(\le2\) is automatic but carries no nontrivial real-zero spread: the surviving polynomial factor has degree at most \(1\) for \(0<\alpha<1\) and at most \(0\) for \(1<\alpha<2\).

## 3. Proofs

### 3.1 Degree \(0\) and \(1\)

For \(p(x)=bx+c\), \(b\ne0\),
\[
D_{0+}^{\alpha}p(x)=\frac{b}{\Gamma(2-\alpha)}x^{1-\alpha}
+\frac{c}{\Gamma(1-\alpha)}x^{-\alpha}
=x^{-\alpha}\left(\frac{b}{\Gamma(2-\alpha)}x+\frac{c}{\Gamma(1-\alpha)}\right).
\]
The factor in parentheses is linear, hence has one real root. The same holds for \(I_{0+}^{\alpha}\) with \(1-\alpha\) replaced by \(1+\alpha\) and \(-\alpha\) by \(\alpha\); the factor is again linear. Caputo is immediate from the monomial formula. Constants and the zero polynomial have no finite zeros beyond the boundary. Hence all statements below concern degree \(2\) with \(a\ne0\).

### 3.2 Proof of Theorem A

By linearity and the monomial formula, for \(p(x)=a(x^{2}-Sx+P)\) and \(x>0\),
\[
D_{0+}^{\alpha}p(x)
=a\left[
\frac{2}{\Gamma(3-\alpha)}x^{2-\alpha}
-\frac{S}{\Gamma(2-\alpha)}x^{1-\alpha}
+\frac{P}{\Gamma(1-\alpha)}x^{-\alpha}
\right]
=a\,x^{-\alpha}Q_\alpha(x),
\]
with \(Q_\alpha\) as stated for \(\alpha\in(0,2)\setminus\{1\}\). The case \(\alpha=1\) is ordinary differentiation and is separate.

For \(\alpha\in(0,2)\), \(\alpha\ne1\), use
\[
\Gamma(2-\alpha)=(1-\alpha)\Gamma(1-\alpha),\qquad
\Gamma(3-\alpha)=(2-\alpha)(1-\alpha)\Gamma(1-\alpha).
\]
The discriminant \(\operatorname{disc}(Q_\alpha)=B^{2}-4AC\) is
\[
\begin{aligned}
\operatorname{disc}(Q_\alpha)
&=\frac{S^{2}}{\Gamma(2-\alpha)^{2}}
  -\frac{8P}{\Gamma(3-\alpha)\Gamma(1-\alpha)}\\
&=\frac{1}{(1-\alpha)^{2}\Gamma(1-\alpha)^{2}}
  \left(S^{2}-\frac{8(1-\alpha)}{2-\alpha}P\right)\\
&=\frac{1}{(1-\alpha)^{2}\Gamma(1-\alpha)^{2}}
  \left(S^{2}+\frac{8(\alpha-1)}{2-\alpha}P\right).
\end{aligned}
\tag{3.1}
\]
The denominator in (3.1) is strictly positive for every \(\alpha\in(0,2)\): it is a square of a nonzero real number times a positive square, and the exceptional \(\alpha=1\) is a removable limit (indeed \(\Gamma(1-\alpha)\sim -1/(\alpha-1)\), so the denominator tends to \(1\)). A quadratic with real coefficients has only real zeros (counting multiplicity) iff its discriminant is nonnegative. This proves the equivalence of the two displayed inequalities in (2.1) for \(\alpha>1\); the same algebra gives the statement for all noninteger \(\alpha\in(0,2)\).

Now express the numerator in terms of the roots. Since \(S=r_1+r_2\) and \(P=r_1r_2\),
\[
S^{2}+\frac{8(\alpha-1)}{2-\alpha}P
=(r_1+r_2)^{2}+\frac{8(\alpha-1)}{2-\alpha}r_1r_2
=(r_1-r_2)^{2}+\frac{4\alpha}{2-\alpha}r_1r_2.
\tag{3.2}
\]
For \(0<\alpha<1\), the coefficient \(4\alpha/(2-\alpha)\) lies in \((0,4)\), and (3.2) is nonnegative for all real \(r_1,r_2\): if \(r_1r_2\ge0\) both terms are nonnegative; if \(r_1r_2<0\), then
\[
(r_1-r_2)^{2}\ge 4|r_1r_2|>-4|r_1r_2|,
\]
so the sum is strictly positive unless \(r_1=r_2=0\), where it is \(0\). Hence \(Q_\alpha\) is hyperbolic for every \(p\in\mathcal H_2\). Its root sum and product are
\[
-\frac BA=S\,\frac{\Gamma(3-\alpha)}{2\Gamma(2-\alpha)}
=S\,\frac{2-\alpha}{2},\qquad
\frac CA=P\,\frac{\Gamma(3-\alpha)}{2\Gamma(1-\alpha)}
=P\,\frac{(2-\alpha)(1-\alpha)}{2}.
\]
For \(0<\alpha<1\), both multiplying factors are positive, which gives the sign-pattern statement. For \(\alpha\in(1,2)\), the factor \((1-\alpha)\) is negative, so the product of the roots of \(Q_\alpha\) has sign \(-P\); thus a same-sign quadratic (\(P>0\)) produces two real roots of opposite signs, while an opposite-sign quadratic satisfying (2.2) produces two roots of the same sign (with sign of \(S\)). This proves all sign statements in part 3.

For \(1<\alpha<2\), if \(P\ge0\), (3.2) is clearly nonnegative (strict unless \(r_1=r_2=0\)). If \(P<0\), write \(r_1=r>0\), \(r_2=-s<0\); then (3.2) becomes
\[
(r+s)^{2}-\frac{4\alpha}{2-\alpha}rs
= r^{2}+s^{2}-\frac{4\alpha}{2-\alpha}rs+2rs
=(r-s)^{2}-\frac{8(\alpha-1)}{2-\alpha}rs,
\]
which is (2.2). The explicit calculation (2.3) follows by substituting \(S=0,P=-1\) into the monomial formula and using \(\Gamma(3-\alpha)=(2-\alpha)(1-\alpha)\Gamma(1-\alpha)\):
\[
D_{0+}^{\alpha}(x^{2}-1)
=\frac{2}{\Gamma(3-\alpha)}x^{2-\alpha}
-\frac{1}{\Gamma(1-\alpha)}x^{-\alpha}
=\frac{x^{-\alpha}}{\Gamma(3-\alpha)}
\bigl(2x^{2}-(2-\alpha)(1-\alpha)\bigr).
\]
Because \((2-\alpha)(1-\alpha)<0\) for \(1<\alpha<2\), this is \(\frac{x^{-\alpha}}{\Gamma(3-\alpha)}(2x^{2}+(2-\alpha)(\alpha-1))\), and the polynomial factor is strictly positive on \(\mathbb R\), with roots \(\pm i\sqrt{(2-\alpha)(\alpha-1)/2}\). For \(\alpha=1\), \(D_{0+}^{1}p=p'=a(2x-S)\); for \(\alpha=2\), \(D_{0+}^{2}p=2a\). This completes the proof of Theorem A. \(\square\)

### 3.3 Proof of Theorem B

For \(p(x)=a(x^{2}-Sx+P)\) and \(\alpha>0\), the monomial formula gives
\[
I_{0+}^{\alpha}p(x)
=a\,x^{\alpha}\left[
\frac{2}{\Gamma(3+\alpha)}x^{2}
-\frac{S}{\Gamma(2+\alpha)}x
+\frac{P}{\Gamma(1+\alpha)}
\right]
=a\,x^{\alpha}Q_{\alpha}^{I}(x).
\]
All Gamma factors are positive on \((0,\infty)\). Using
\[
\Gamma(2+\alpha)=(1+\alpha)\Gamma(1+\alpha),\qquad
\Gamma(3+\alpha)=(2+\alpha)(1+\alpha)\Gamma(1+\alpha),
\]
we compute
\[
\begin{aligned}
\operatorname{disc}(Q_{\alpha}^{I})
&=\frac{S^{2}}{\Gamma(2+\alpha)^{2}}
  -\frac{8P}{\Gamma(3+\alpha)\Gamma(1+\alpha)}\\
&=\frac{1}{(1+\alpha)^{2}\Gamma(1+\alpha)^{2}}
  \left(S^{2}-\frac{8(1+\alpha)}{2+\alpha}P\right).
\end{aligned}
\tag{3.3}
\]
The denominator is positive, so hyperbolicity is equivalent to the nonnegativity of the numerator. Substituting \(S=r_1+r_2\), \(P=r_1r_2\) gives
\[
S^{2}-\frac{8(1+\alpha)}{2+\alpha}P
=(r_1-r_2)^{2}+\left(4-\frac{8(1+\alpha)}{2+\alpha}\right)r_1r_2
=(r_1-r_2)^{2}-\frac{4\alpha}{2+\alpha}r_1r_2.
\tag{3.4}
\]
If \(P\le0\), the last term is nonnegative, proving automatic hyperbolicity for opposite-sign or zero roots. If \(P>0\), divide by \(P>0\) to obtain (2.5). For the sign of the roots when \(Q_{\alpha}^{I}\) is hyperbolic,
\[
-\frac BA=S\,\frac{\Gamma(3+\alpha)}{2\Gamma(2+\alpha)}
=S\,\frac{2+\alpha}{2},\qquad
\frac CA=P\,\frac{\Gamma(3+\alpha)}{2\Gamma(1+\alpha)}
=P\,\frac{(2+\alpha)(1+\alpha)}{2},
\]
and both multipliers are positive, so root signs agree with those of \(p\). Finally, setting \(r_1=r_2=1\) (i.e. \(p=(x-1)^{2}\)) in (3.4) gives \(-\frac{4\alpha}{2+\alpha}<0\) for every \(\alpha>0\), proving (2.6) and the failure of fractional-integral preservation even at a double positive root. This proves Theorem B. \(\square\)

### 3.4 Proof of Theorem C

The Caputo formula (1.6) with \(m=\lceil\alpha\rceil\) and the monomial formula immediately yield:

- for \(0<\alpha<1\), \(m=1\), so the constant term is killed and
  \[
  {}^{C}D_{0+}^{\alpha}(ax^{2}+bx+c)
  =\frac{2a}{\Gamma(3-\alpha)}x^{2-\alpha}
   +\frac{b}{\Gamma(2-\alpha)}x^{1-\alpha}
  =x^{1-\alpha}\left(\frac{2a}{\Gamma(3-\alpha)}x+\frac{b}{\Gamma(2-\alpha)}\right),
  \]
  whose finite-zero factor is linear;
- for \(1<\alpha<2\), \(m=2\), so both the constant and linear terms are killed and only the \(x^{2}\)-term remains:
  \[
  {}^{C}D_{0+}^{\alpha}(ax^{2}+bx+c)
  =\frac{2a}{\Gamma(3-\alpha)}x^{2-\alpha},
  \]
  whose polynomial factor is constant;
- for \(\alpha=2\), \(m=2\), ordinary second derivative is \(2a\); for \(\alpha>2\), \(m\ge3\) and all monomials of degree \(\le2\) are annihilated.

In every case the finite-zero factor is constant or linear (or the expression is zero), so it is hyperbolic. This proves Theorem C. \(\square\)

## 4. Restricted Jensen/Laguerre–Pólya consequences and sharpness

The result answers the degree-\(\le2\) part of Part I's open point on fractional Jensen/Laguerre–Pólya criteria. In particular, every hyperbolic degree-\(2\) Jensen polynomial of the classical Pólya–Jensen theory is a member of \(\mathcal H_2\), so the statements below apply verbatim to all such degree-\(2\) Jensen polynomials:

1. **Sub-unit RL derivative preserves all degree-\(\le2\) hyperbolic polynomials**, not merely a proper subclass, and it preserves the number/sign of positive and negative roots in the sense made precise in Theorem A(1). This is sharp in polynomial degree: the archived Part I cubic \(p(x)=(x-2)(x-3)(x-4)\) at \(\alpha=\tfrac12\) already produces a cubic factor with discriminant \(-8300<0\), hence a non-real conjugate pair. Thus, in the sub-unit range \(0<\alpha\le1\), the obstruction to naive fractional real-rootedness begins at degree \(3\), not at degree \(2\).

2. **Super-unit RL derivative is already obstructed in degree \(2\)** for balanced opposite-sign roots: the explicit polynomial \(x^{2}-1\) fails for every \(1<\alpha<2\), with the exact roots in (2.3). Same-sign quadratics survive, and the exact necessary-and-sufficient balance condition is (2.1)–(2.2). Thus degree \(\le2\) does not rule out all super-unit RL operators; it separates the same-sign and opposite-sign sign patterns exactly.

3. **RL fractional integration is obstructed already at a double positive root** in degree \(2\): \((x-1)^{2}\) fails for every \(\alpha>0\), while opposite-sign quadratics and sufficiently asymmetric same-sign quadratics obeying (2.5) survive. Hence, even though integer integration up to a free constant can be arranged to preserve real roots in classical Rolle arguments, the canonical left-sided RL integral based at \(0\) does not preserve degree-\(\le2\) real-rootedness.

4. **Caputo differentiation preserves every degree-\(\le2\) hyperbolic polynomial trivially**, because it lowers the surviving polynomial factor to degree \(\le1\) (for \(0<\alpha<1\)) or to a monomial/constant (for \(1<\alpha<2\)). It therefore cannot supply a nontrivial propagation theorem for Jensen/Laguerre–Pólya hyperbolicity in this degree range.

In particular, any proposed use of fractional differentiation of Jensen polynomials to propagate hyperbolicity must either restrict to the sub-unit RL operator and degrees \(\le2\), or impose the exact discriminant/root-ratio conditions above; no unconditional degree-\(\le2\) propagation exists for super-unit RL derivatives or for the canonical RL integral.

## 5. Numerical and symbolic verification

The deterministic script `verify.py` checks:

- the symbolic Gamma-discriminant identities (3.1) and (3.3) against the direct quadratic discriminants;
- the root-parameter identities (3.2) and (3.4), including exact sign conditions for sampled rational \(\alpha\) and sampled real-root configurations (positive, negative, opposite-sign, double, zero root);
- the explicit failure of \(D_{0+}^{\alpha}(x^{2}-1)\) for sampled \(1<\alpha<2\), including exact non-real roots;
- the explicit failure of \(I_{0+}^{\alpha}((x-1)^{2})\) for sampled \(\alpha>0\), including the \(\alpha=1\) cubic calculation;
- Caputo preservation in degree \(\le2\) for sampled rational \(\alpha\);
- the boundary values \(\alpha=1,2\) and the archived cubic discriminant \(-8300\) as a degree-threshold comparison.

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`. These computations are corroboration only; the proofs in §3 are algebraic and complete on their own.

## 6. Scope and limitations

- This is a polynomial-level algebraic theorem in \(\mathcal H_2\). It does **not** decide RH, does not analyze fractional Jensen polynomials of unbounded degree, and does not classify degree \(\ge3\) except to compare with the archived cubic counterexample.
- The fractional derivative is the left-sided Riemann–Liouville derivative based at \(0\), exactly as in Part I; other fractional operators (Weyl, Marchaud, Caputo of other bases, variable order) are outside this result.
- Real-rootedness of a fractional derivative is formulated through the polynomial factor in its principal-branch expression, matching Part I's convention. The branch cut is not counted as a family of zeros.
- No assertion is made about the actual \(\Xi\)-function or about the full Laguerre–Pólya class, nor about literature priority.
