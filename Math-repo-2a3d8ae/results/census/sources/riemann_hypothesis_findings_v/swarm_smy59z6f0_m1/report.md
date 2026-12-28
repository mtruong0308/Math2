# Riemann–Liouville fractional derivatives of depressed real-rooted cubics: exact criterion and sharp order threshold $7/5$

**Status.** The Riemann Hypothesis (RH) is neither assumed nor proved here; this report makes no statement about the zeros of $\zeta$ or $\xi$, and no literature-priority claim. It settles one restricted-class piece of the explicitly listed Open Point 3 of Part I of the project's Riemann-hypothesis volume: among real-rooted cubics with the balanced sign pattern (sum of roots zero), the exact orders and exact root configurations for which the left-sided Riemann–Liouville derivative remains real-rooted.

## 1. The archived open point addressed

Part I of `results/riemann_hypothesis_findings.tex` (Section "Open points and honest assessment", item 3) left open:

> **Fractional Jensen/Laguerre–Pólya criteria.** ... Whether some restricted class of positive Jensen polynomials (for example, degree $\le 2$ or functions with specific sign patterns) is preserved under chosen fractional operators is a separate problem not resolved here.

Two prior accepted developments delimit the region:

* Archived Part I, Section 8, Counterexample 8.1 (`results/riemann_hypothesis_findings.tex`, equations (8.1)–(8.4)) showed that the Riemann–Liouville half-derivative of the real-rooted cubic
  \[
  (x-2)(x-3)(x-4)=x^3-9x^2+26x-24
  \]
  has a polynomial factor whose discriminant is $-8300<0$, hence non-real zeros. Thus no unconditional preservation holds for all degree-$3$ real-rooted cubics.
* The accepted report `results/riemann_hypothesis_findings_ii/swarm_smy55x32g_m6/report.md` (Theorems A–C) classified all real-rooted polynomials of degree $\le 2$ for the Riemann–Liouville derivative, Riemann–Liouville integral, and Caputo derivative.

The present report decides one degree-$3$ sign-pattern class, namely **depressed real-rooted cubics** (real cubics with root sum zero). This class is complementary to the archived non-depressed cubic counterexample and contains both mixed-sign patterns $(+,-,-)$ and $(+,+,-)$ with the positive and negative roots exactly balanced.

## 2. Conventions and archived input

All fractional operators are those of archived Part I, Section 1 (`results/riemann_hypothesis_findings.tex`, equations (1.2)–(1.3) and (1.7)): for $x>0$,
\[
I_{0+}^{\alpha}f(x)=\frac1{\Gamma(\alpha)}\int_0^x(x-t)^{\alpha-1}f(t)\,dt ,
\]
\[
D_{0+}^{\alpha}f(x)=\frac{d^m}{dx^m}I_{0+}^{m-\alpha}f(x),\qquad m=\lceil\alpha\rceil ,
\]
and on monomials
\[
D_{0+}^{\alpha}x^n=\frac{\Gamma(n+1)}{\Gamma(n+1-\alpha)}x^{n-\alpha},
\qquad
{}^{C}D_{0+}^{\alpha}x^n=
\begin{cases}
0,&n<m,\\[2pt]
\dfrac{\Gamma(n+1)}{\Gamma(n+1-\alpha)}x^{n-\alpha},&n\ge m,
\end{cases}
\]
with the integer-order limits taken by continuity and $1/\Gamma$ equal to $0$ at its poles. Here $\alpha>0$ is real.

For a fractional expression of the form $x^{-\alpha}Q(x)$ on the principal branch, the factor $x^{-\alpha}$ has no zero in $\mathbb C\setminus(-\infty,0]$. Following the convention of archived Part I, Section 8 (also `swarm_smy55x32g_m6/report.md`, Section 1), we say that the fractional derivative is **hyperbolic** (real-rooted in the polynomial-factor sense) if the polynomial factor $Q$ has only real zeros.

Standard facts used (not project results): the Gamma functional equation $\Gamma(z+1)=z\Gamma(z)$; for a real cubic $Ax^3+Bx^2+Cx+D$ with $A\ne0$, its discriminant is nonnegative if and only if all its zeros are real (counting multiplicity), and negative if and only if it has one real zero and a non-real conjugate pair; for a real quartic, a negative discriminant corresponds to exactly two real and two non-real zeros (counting multiplicity).

## 3. Main results

Let
\[
p(x)=a\bigl(x^3+e_2x-e_3\bigr),\qquad a\ne0,\quad e_2,e_3\in\mathbb R,
\tag{3.1}
\]
be a real cubic with no $x^2$-term. Its zeros $r_1,r_2,r_3$ (complex in general) satisfy $e_1:=r_1+r_2+r_3=0$, and $e_2,e_3$ are the second and third elementary symmetric functions. Put
\[
q:=-e_2.
\tag{3.2}
\]
If $p$ has only real zeros, then
\[
q=\frac12(r_1^2+r_2^2+r_3^2)\ge0,\qquad
4q^3\ge 27e_3^2,
\tag{3.3}
\]
because the discriminant of $x^3+e_2x-e_3=x^3-qx-e_3$ is $\Delta(p/a)=4q^3-27e_3^2$. The class of such $p$ will be denoted $\mathcal D_3$ (depressed real-rooted cubics of degree $3$); it comprises the configurations with one root equal to the negative sum of the other two (nonzero roots of sign patterns $(+,-,-)$ or $(+,+,-)$), together with zero-root and coincident-root limits.

### Theorem 1 (Exact Riemann–Liouville criterion for depressed cubics)

Let $0<\alpha<2$, $\alpha\ne1$, and let $p(x)=a(x^3-qx-e_3)$ with $a\ne0$, $q,e_3\in\mathbb R$ and $q\ge0$ (this includes every $p\in\mathcal D_3$). Set
\[
A:=3-\alpha,\qquad B:=2-\alpha,\qquad C:=1-\alpha,
\]
and define
\[
R_\alpha(x):=6x^3-A B\,q\,x-A B C\,e_3.
\tag{3.4}
\]
Then
\[
D_{0+}^{\alpha}p(x)
 =a\,x^{-\alpha}\,\frac{R_\alpha(x)}
 {A B C\,\Gamma(1-\alpha)},\qquad x>0,
\tag{3.5}
\]
and $D_{0+}^{\alpha}p$ is hyperbolic if and only if
\[
\operatorname{disc}(R_\alpha)
 =24A^2B^2\left(AB\,q^3-\frac{81}{2}C^2e_3^2\right)\ge0.
\tag{3.6}
\]
Equivalently, when $q>0$,
\[
\boxed{\ \frac{e_3^2}{q^3}\ \le\ \frac{2AB}{81C^2}\ }
\tag{3.7}
\]
is necessary and sufficient. If $q=0$, then $e_3=0$ for $p\in\mathcal D_3$ and $D_{0+}^{\alpha}p(x)=a\,\Gamma(4)/\Gamma(4-\alpha)\,x^{3-\alpha}$ is hyperbolic.

At the integer orders: $D_{0+}^{1}p(x)=a(3x^2-q)$ is hyperbolic with roots $\pm\sqrt{q/3}$ (or a double zero at $0$ if $q=0$), and $D_{0+}^{2}p(x)=6ax$ is linear.

### Theorem 2 (Uniform preservation up to $\alpha=7/5$, sharp beyond)

1. For every $0<\alpha\le \tfrac75$ and every $p\in\mathcal D_3$, the Riemann–Liouville derivative $D_{0+}^{\alpha}p$ is hyperbolic (with $\alpha=1$ ordinary differentiation and $\alpha=\tfrac75$ included).
2. For every $\alpha\in(\tfrac75,2)$, preservation fails on an explicit depressed cubic: for any $a\ne0$,
   \[
   p_a(x):=(x-a)^2(x+2a)=x^3-3a^2x+2a^3\in\mathcal D_3,
   \tag{3.8}
   \]
   and
   \[
   \operatorname{disc}\bigl(R_\alpha\bigr)
   =648\,a^6A^2B^2\,\alpha(7-5\alpha)<0.
   \tag{3.9}
   \]
   Hence $D_{0+}^{\alpha}p_a$ has precisely one real zero and a non-real conjugate pair for every $\alpha\in(\tfrac75,2)$ and every $a\ne0$.
3. At the endpoint $\alpha=\tfrac75$ the discriminant is zero and $p_a$ still has all real zeros; for $a=1$ the polynomial factor is
   \[
   125x^3-60x-16=(x-\tfrac45)\bigl(5(5x+2)^2\bigr),
   \]
   so the polynomial factor has the simple root $\tfrac45$ and the double root $-\tfrac25$ (up to the nonzero scalar $\frac{6}{125}$).
4. For $\alpha\in(\tfrac75,2)$ the exact classification is (3.7); in particular every depressed cubic with $e_3=0$, i.e. $p(x)=a x(x^2-q)$ with $q\ge0$, is still preserved for all $0<\alpha<2$, since then (3.6) reduces to $24A^2B^2ABq^3\ge0$.

### Proposition 3 (Contrast with the Riemann–Liouville integral and Caputo derivative)

1. For every $\alpha>0$ and $p(x)=a(x^3-qx-e_3)\in\mathcal D_3$,
   \[
   I_{0+}^{\alpha}p(x)
   =a\,x^{\alpha}\frac{R^I_\alpha(x)}
   {\Gamma(4+\alpha)},\qquad x>0,
   \tag{3.10}
   \]
   where with $A_+:=3+\alpha$, $B_+:=2+\alpha$, $C_+:=1+\alpha$,
   \[
   R^I_\alpha(x)=6x^3-A_+B_+\,q\,x-A_+B_+C_+\,e_3 ,
   \tag{3.11}
   \]
   \[
   \operatorname{disc}(R^I_\alpha)
   =24A_+^2B_+^2\left(A_+B_+\,q^3-\frac{81}{2}C_+^2e_3^2\right).
   \tag{3.12}
   \]
   Since $A_+B_+-6C_+^2=-\alpha(7+5\alpha)<0$ for every $\alpha>0$, the extremal family (3.8) satisfies
   \[
   \operatorname{disc}(R^I_\alpha(p_a))
   =-648\,a^6A_+^2B_+^2\,\alpha(7+5\alpha)<0,
   \tag{3.13}
   \]
   so $I_{0+}^{\alpha}p_a$ has non-real zeros for every $\alpha>0$.
2. For $0<\alpha<1$, the Caputo derivative of $p\in\mathcal D_3$ is
   \[
   {}^{C}D_{0+}^{\alpha}p(x)
   =a\,x^{-\alpha}\left(\frac{6}{\Gamma(4-\alpha)}x^3
      -\frac{q}{\Gamma(2-\alpha)}x\right)
   =a\,x^{-\alpha}\,x\left(\frac{6}{\Gamma(4-\alpha)}x^2
      -\frac{q}{\Gamma(2-\alpha)}\right),
   \]
   whose quadratic factor has the two real roots
   $\pm\sqrt{q\,\Gamma(4-\alpha)/(6\Gamma(2-\alpha))}$ when $q>0$ (and equals a monomial when $q=0$). For $1<\alpha<2$, ${}^{C}D_{0+}^{\alpha}p(x)=\frac{6a}{\Gamma(4-\alpha)}x^{3-\alpha}$ is a monomial; for $\alpha\ge2$ it is a monomial or zero. Thus Caputo differentiation preserves all depressed cubics for every $\alpha>0$ (trivially, by lowering the surviving degree).

### Proposition 4 (Sharpness in degree: a depressed quartic fails at $\alpha=1/2$)

Let
\[
p_4(x):=(x+1)^3(x-3)=x^4-6x^2-8x-3.
\]
Its four real zeros $-1,-1,-1,3$ have sum zero. Then for $x>0$,
\[
D_{0+}^{1/2}p_4(x)
 =x^{-1/2}\,\frac{128x^4-560x^2-560x-105}{35\sqrt{\pi}},
\tag{3.14}
\]
and
\[
\operatorname{disc}\!\left(\frac{128x^4-560x^2-560x-105}{35\sqrt{\pi}}\right)
 =-\frac{19193135104}{42875\,\pi^3}<0.
\tag{3.15}
\]
Hence the polynomial factor of $D_{0+}^{1/2}p_4$ has a non-real conjugate pair. Thus the degree-$3$ sign-pattern preservation of Theorem 2 does not extend to all depressed real-rooted quartics.

## 4. Proofs

### 4.1 Proof of Theorem 1

Let $p(x)=a(x^3-qx-e_3)$. By linearity of $D_{0+}^{\alpha}$ and the monomial formula (archived Part I, (1.7)),
\[
D_{0+}^{\alpha}p(x)
=a\left(
\frac{6}{\Gamma(4-\alpha)}x^{3-\alpha}
-\frac{q}{\Gamma(2-\alpha)}x^{1-\alpha}
-\frac{e_3}{\Gamma(1-\alpha)}x^{-\alpha}
\right)
=a\,x^{-\alpha}Q_\alpha(x),
\]
where
\[
Q_\alpha(x)=\frac{6}{\Gamma(4-\alpha)}x^3
-\frac{q}{\Gamma(2-\alpha)}x
-\frac{e_3}{\Gamma(1-\alpha)}.
\tag{4.1}
\]
For $\alpha\in(0,2)\setminus\{1\}$, use the Gamma functional equation
\[
\Gamma(4-\alpha)=A B C\,\Gamma(1-\alpha),\qquad
\Gamma(2-\alpha)=C\,\Gamma(1-\alpha),\qquad \Gamma(1-\alpha)\ne0,
\]
with $A=3-\alpha>0$, $B=2-\alpha>0$, $C=1-\alpha\ne0$. Multiplying (4.1) by the nonzero scalar $ABC\Gamma(1-\alpha)$ gives
\[
ABC\Gamma(1-\alpha)\,Q_\alpha(x)
=6x^3-ABqx-ABCe_3=R_\alpha(x),
\]
which proves (3.5). Since $ABC\Gamma(1-\alpha)\ne0$, $Q_\alpha$ and $R_\alpha$ have exactly the same zeros.

For a real cubic $c_3x^3+c_2x^2+c_1x+c_0$ with $c_3=6\ne0$ and real coefficients, hyperbolicity is equivalent to nonnegativity of its discriminant. For $R_\alpha=6x^3-AB q x-ABC e_3$ we have $c_2=0$, $c_1=-ABq$, $c_0=-ABC e_3$, and the cubic discriminant formula
\[
\operatorname{disc}(c_3x^3+c_1x+c_0)=-4c_3c_1^3-27c_3^2c_0^2
\]
gives
\[
\begin{aligned}
\operatorname{disc}(R_\alpha)
&=-4\cdot6(-ABq)^3-27\cdot6^2(-ABCe_3)^2\\
&=24A^3B^3q^3-972A^2B^2C^2e_3^2\\
&=24A^2B^2\left(ABq^3-\frac{81}{2}C^2e_3^2\right).
\end{aligned}
\]
This is (3.6). If $q>0$, divide by $24A^2B^2q^3$ (positive because $A,B>0$) to obtain (3.7). If $q=0$, then $p\in\mathcal D_3$ forces $e_3=0$ by (3.3), and the displayed formula gives $D_{0+}^{\alpha}p(x)=a\Gamma(4)/\Gamma(4-\alpha)x^{3-\alpha}$, whose only zero is the boundary point $0$ (and whose polynomial factor is a nonzero constant). The statements at $\alpha=1$ and $\alpha=2$ follow by ordinary differentiation:
$D_{0+}^{1}p=a(3x^2-q)$ has discriminant $12q\ge0$, and $D_{0+}^{2}p=6ax$ is linear. This proves Theorem 1. $\square$

### 4.2 Proof of Theorem 2

Let $p\in\mathcal D_3$ and $0<\alpha<2$, $\alpha\ne1$. By (3.3) and (3.6),
\[
\operatorname{disc}(R_\alpha)\ge0
\iff ABq^3\ge\frac{81}{2}C^2e_3^2.
\tag{4.2}
\]
Since $p$ is real-rooted, $4q^3\ge27e_3^2$, hence $q^3\ge\frac{27}{4}e_3^2$. Therefore a sufficient condition for (4.2) is
\[
AB\ge\frac{81}{2}C^2\cdot\frac{4}{27}=6C^2.
\tag{4.3}
\]
Now
\[
AB-6C^2=(3-\alpha)(2-\alpha)-6(1-\alpha)^2
=(6-5\alpha+\alpha^2)-(6-12\alpha+6\alpha^2)
=7\alpha-5\alpha^2=\alpha(7-5\alpha).
\tag{4.4}
\]
For $0<\alpha\le \tfrac75$ we have $AB-6C^2\ge0$, so (4.3) holds and hence (4.2) holds for every $p\in\mathcal D_3$. Together with the integer cases $\alpha=1,2$ this proves part 1.

For part 2, let $p_a(x)=(x-a)^2(x+2a)=x^3-3a^2x+2a^3$. Its roots are $a,a,-2a$, summing to zero; thus $e_2=-3a^2$ and $e_3=-2a^3$, so $q=3a^2>0$ and
\[
\frac{e_3^2}{q^3}=\frac{4a^6}{27a^6}=\frac{4}{27}.
\]
Substituting into (3.6) gives
\[
\operatorname{disc}(R_\alpha)
=24A^2B^2\left(AB\cdot27a^6-\frac{81}{2}C^2\cdot4a^6\right)
=24\cdot27\,a^6A^2B^2\left(AB-6C^2\right)
=648a^6A^2B^2\,\alpha(7-5\alpha),
\]
which is (3.9). For $\alpha\in(\tfrac75,2)$ it is negative, since $a\ne0$, $A=3-\alpha>0$, $B=2-\alpha>0$, $\alpha>0$ and $7-5\alpha<0$. A real cubic with positive leading coefficient $6$ and negative discriminant has exactly one real zero and one non-real conjugate pair, proving part 2. At $\alpha=\tfrac75$, (4.4) gives $AB=6C^2$ and the discriminant vanishes; for $a=1$ one computes
\[
R_{7/5}(x)=6x^3-\frac{72}{25}x-\frac{96}{125}
=\frac{6}{125}\left(125x^3-60x-16\right)
=\frac{6}{125}\left(x-\frac45\right)\left(125x^2+100x+20\right),
\]
and $125x^2+100x+20=5(5x+2)^2$, giving part 3. Part 4 is immediate from (3.6) when $e_3=0$:
$\operatorname{disc}(R_\alpha)=24A^2B^2ABq^3\ge0$ for all $0<\alpha<2$ (and the endpoint cases $\alpha=1,2$ are hyperbolic directly). This proves Theorem 2. $\square$

### 4.3 Proof of Proposition 3

**Riemann–Liouville integral.** By the monomial formula $I_{0+}^{\alpha}x^n=\Gamma(n+1)/\Gamma(n+1+\alpha)x^{n+\alpha}$, for $p(x)=a(x^3-qx-e_3)$ and $x>0$,
\[
I_{0+}^{\alpha}p(x)
=a\,x^{\alpha}\left(
\frac{6}{\Gamma(4+\alpha)}x^3
-\frac{q}{\Gamma(2+\alpha)}x
-\frac{e_3}{\Gamma(1+\alpha)}
\right).
\]
Multiplying the bracket by the nonzero scalar $\Gamma(1+\alpha)A_+B_+C_+$, where $A_+=3+\alpha$, $B_+=2+\alpha$, $C_+=1+\alpha$, gives
\[
\Gamma(1+\alpha)A_+B_+C_+\left(\frac{6}{\Gamma(4+\alpha)}x^3
-\frac{q}{\Gamma(2+\alpha)}x-\frac{e_3}{\Gamma(1+\alpha)}\right)
=6x^3-A_+B_+qx-A_+B_+C_+e_3=R^I_\alpha(x),
\]
because $\Gamma(4+\alpha)=A_+B_+C_+\Gamma(1+\alpha)$ and $\Gamma(2+\alpha)=C_+\Gamma(1+\alpha)$. This gives (3.10)–(3.11). The same cubic discriminant computation as in Theorem 1 gives (3.12). For the extremal $p_a$ we have $q=3a^2$, $e_3=-2a^3$, so
\[
\operatorname{disc}(R^I_\alpha(p_a))
=24A_+^2B_+^2\left(A_+B_+\cdot27a^6-\frac{81}{2}C_+^2\cdot4a^6\right)
=648a^6A_+^2B_+^2\left(A_+B_+-6C_+^2\right).
\]
Now
\[
A_+B_+-6C_+^2=(3+\alpha)(2+\alpha)-6(1+\alpha)^2
=6+5\alpha+\alpha^2-6-12\alpha-6\alpha^2
=-\alpha(7+5\alpha)<0
\]
for every $\alpha>0$, giving (3.13). Thus $R^I_\alpha(p_a)$ has a non-real conjugate pair for every $\alpha>0$.

**Caputo derivative.** For $0<\alpha<1$ the archived monomial formula (Part I, (1.7)) gives ${}^{C}D_{0+}^{\alpha}x^n=\Gamma(n+1)/\Gamma(n+1-\alpha)x^{n-\alpha}$ for $n\ge1$ and ${}^{C}D_{0+}^{\alpha}1=0$. Applying this to $x^3-qx-e_3$ gives the displayed factor. If $q\ge0$, the quadratic $6x^2/\Gamma(4-\alpha)-q/\Gamma(2-\alpha)$ has product of roots $-\frac{q\Gamma(4-\alpha)}{6\Gamma(2-\alpha)}\le0$ and discriminant $4\cdot\frac{6}{\Gamma(4-\alpha)}\cdot\frac{q}{\Gamma(2-\alpha)}\ge0$, hence real roots. For $1<\alpha<2$, $m=2$ kills the linear and constant terms and leaves ${}^{C}D_{0+}^{\alpha}p(x)=\frac{6a}{\Gamma(4-\alpha)}x^{3-\alpha}$; for $\alpha\ge2$ it leaves a constant multiple of $x^{3-\alpha}$ (for $2\le\alpha<3$) or $0$ (for $\alpha\ge3$). All polynomial factors are constant or monomial, so Caputo preserves $\mathcal D_3$. $\square$

### 4.4 Proof of Proposition 4

For $p_4=(x+1)^3(x-3)=x^4-6x^2-8x-3$, using the half-order monomial values
\[
D_{0+}^{1/2}x^4=\frac{24}{\Gamma(9/2)}x^{7/2}=\frac{128}{35\sqrt{\pi}}x^{7/2},\quad
D_{0+}^{1/2}x^2=\frac{2}{\Gamma(5/2)}x^{3/2}=\frac{8}{3\sqrt{\pi}}x^{3/2},
\]
\[
D_{0+}^{1/2}x=\frac{1}{\Gamma(3/2)}x^{1/2}=\frac{2}{\sqrt{\pi}}x^{1/2},\quad
D_{0+}^{1/2}1=\frac{1}{\sqrt{\pi}}x^{-1/2},
\]
we obtain
\[
D_{0+}^{1/2}p_4(x)
=x^{-1/2}\left(
\frac{128}{35\sqrt{\pi}}x^4
-6\cdot\frac{8}{3\sqrt{\pi}}x^2
-8\cdot\frac{2}{\sqrt{\pi}}x
-\frac{3}{\sqrt{\pi}}
\right)
=x^{-1/2}\frac{128x^4-560x^2-560x-105}{35\sqrt{\pi}}.
\]
The exact rational discriminant computation (reproduced symbolically in `verify.py`) gives, for $Q_4=(128x^4-560x^2-560x-105)/(35\sqrt{\pi})$,
\[
\operatorname{disc}(Q_4)=-\frac{19193135104}{42875\,\pi^3}<0.
\]
For a real quartic, a negative discriminant implies the existence of a non-real zero (the discriminant is $\prod_{i<j}(r_i-r_j)^2$ times a positive leading-coefficient power; a single conjugate pair contributes a negative factor and two conjugate pairs contribute a positive product, while four real zeros contribute a positive product; in any case negativity rules out all-real zeros). Hence $Q_4$, and therefore $D_{0+}^{1/2}p_4$, has a non-real conjugate pair. $\square$

## 5. Sharpness, endpoints, and relation to the archive

* **Sharp threshold $7/5$.** Theorem 2 shows that within $\mathcal D_3$ the RL derivative preserves hyperbolicity for every order in $(0,7/5]$ and fails for the explicit family $p_a$ at every order in $(7/5,2)$. At $\alpha=7/5$ the critical double root is exact; the failure for $\alpha>7/5$ is an exact negative discriminant, not a numerical observation.
* **Why the degree-3 restriction is real.** Archived Part I Counterexample 8.1 already shows that a non-depressed real-rooted cubic fails at $\alpha=1/2$; Proposition 4 shows that even the depressed/balanced-root condition ceases to suffice in degree $4$ (already at $\alpha=1/2$). Thus the theorem is a genuine restricted-class phenomenon, with the degree cutoff and the order cutoff both explicit.
* **One-sided fractional operators.** The left-sided basepoint $0$ matters: the class $\mathcal D_3$ is not translation-invariant, and the discriminant criterion (3.6) is specific to the archived RL convention. The RL integral and Caputo derivative behave differently (Proposition 3), so “fractional preservation” is operator-dependent as the open point anticipated.
* **What about zeta zeros?** Nothing in this report asserts or assumes RH; no statement is made about zeros of $\zeta$ or $\xi$ either under RH or unconditionally. The result is an exact statement about fractional differentiation of polynomials in the Jensen/Laguerre–Pólya model class singled out in archived Part I.

## 6. Deterministic verification

The script `verify.py` (run from this directory; output saved in `verify_output.txt`, ending with `ALL CHECKS PASSED`) checks deterministically, using exact SymPy algebra and rational sample orders:

1. the exact discriminant identity (3.6), both in the $q=-e_2$ and $e_2$ notations;
2. the factorization $AB-6C^2=\alpha(7-5\alpha)$;
3. the expansion of $p_a=(x-a)^2(x+2a)$, its root-sum zero property, and the ratio $e_3^2/q^3=4/27$;
4. the exact formula $\operatorname{disc}(R_\alpha(p_a))=648a^6A^2B^2\alpha(7-5\alpha)$ and its signs at rational orders below, at, and above $7/5$;
5. the exact proportionality (3.5) between the monomial-rule expression $Q_\alpha$ and $R_\alpha$;
6. exact discriminant signs and high-precision numerical root locations for several depressed cubics at sample rational orders (corroborative beyond the exact algebra);
7. the fractional-integral identities (3.12)–(3.13) and the strict sign $-\alpha(7+5\alpha)<0$;
8. the degree-four counterexample (3.14)–(3.15), including its exact negative discriminant;
9. the Caputo factorization and root-reality statement.

The numerical root locations use mpmath at 60 decimal digits and are printed only as corroboration; the proofs above rely on the exact symbolic identities and sign computations.

## 7. Scope, limitations, and what is not claimed

* This is a polynomial-level theorem for depressed cubics under the left-sided Riemann–Liouville derivative based at $0$; it does not classify general degree-$3$ cubics (the archived cubic counterexample shows they fail at $\alpha=1/2$), nor quartics (Proposition 4 shows failure), nor higher degrees.
* It does not settle the full Laguerre–Pólya class, the fractional Jensen/Laguerre–Pólya criterion for the actual $\Xi$-function, or any arithmetic question about zeros of $\xi$.
* The words “polynomial factor” follow the archived branch-cut convention: zeros of the factor $x^{-\alpha}$ on the cut $(-\infty,0]$ are not counted. No claim is made about zeros across the branch cut.
* No literature-priority claim is made. RH is neither used nor proved, and no statement about zeros of $\zeta$ is claimed either under RH or unconditionally.
