# Fractional q-Calculus of q-Pochhammer Products, Theta-Type Series and Lambert Series

**Swarm:** `smy4v4gqj`, member `m3` (packet **P2**).  
**Object:** exact interactions between fractional q-calculus (Jackson / Al–Salam / Agarwal / Riemann–Liouville / Caputo) and q-Pochhammer products, partial theta, Ramanujan's q-Airy series, Lambert series and q-Mittag-Leffler functions.  
**Conventions:** throughout, \(0<q<1\); logarithms are natural; \(q^\alpha=e^{\alpha\log q}\) and \(x^\alpha=e^{\alpha\log x}\) for \(x>0\). We work in the *variable* \(x\) with *fixed base* \(q\) in the sense of Jackson's q-difference calculus. We do **not** use the Euler operator \(q\,d/dq\) with \(t=-\log q\) (that is a different packet/direction).

---

## 0. Summary of results and status

All results below are **unconditional** under the stated hypotheses (real orders \(\alpha>0\), real shift parameter \(\beta\), \(x>0\) in the convergence domain). The only imported ingredients are standard textbook facts, identified explicitly in §1 and in `sources.md`: Euler's q-binomial theorem, the q-Gauss summation, the q-beta integral/Agarwal diagonal action, and the standard limit \(\Gamma_q\to\Gamma\) as \(q\to1^-\). No modularity, asymptotic or analytic-continuation claim is made unless explicitly stated.

The central closed evaluation is:

\[
\boxed{\ I_q^{\alpha}\big[(xq^\beta;q)_\infty\big]\big(q^{\alpha-\beta}\big)
   =\frac{(1-q)\,q^{\alpha(\alpha-\beta)}}{\Gamma_q(\alpha)},\qquad
 D_q^{\alpha}\big[(xq^\beta;q)_\infty\big]\big(q^{-\alpha-\beta}\big)
   =\frac{(1-q)\,q^{\alpha(\alpha+\beta)}}{\Gamma_q(-\alpha)}\ }
\]

for \(0<q<1\), \(\alpha>0\) (second formula: \(\alpha\notin\mathbb Z\); for \(\alpha=m\in\mathbb N\) the left side is \(0=1/\Gamma_q(-m)\)). Here \(I_q^\alpha\) is the Al–Salam fractional q-integral and \(D_q^\alpha\) is the Riemann–Liouville fractional q-derivative (precise definitions in §1). The evaluation is equivalent, via the q-Gamma convention, to
\((q^\alpha;q)_\infty/(q;q)_\infty=(1-q)^{1-\alpha}/\Gamma_q(\alpha)\).

Main consequences proved and numerically checked in `verify.py`:

1. **General transform** of the shifted Euler product:
   \[
   I_q^\alpha\big[(xq^\beta;q)_\infty\big](x)
   =\frac{x^\alpha}{\Gamma_q(1+\alpha)}\,{}_1\phi_1(q;q^{1+\alpha};q,xq^\beta),
   \]
   \[
   D_q^\alpha\big[(xq^\beta;q)_\infty\big](x)
   =\frac{x^{-\alpha}}{\Gamma_q(1-\alpha)}\,{}_1\phi_1(q;q^{1-\alpha};q,xq^\beta)
   \quad(\alpha\notin\mathbb Z).
   \]
2. **Elementary and eta-quotient specialisations**, e.g.
   \[
   \int_0^1 (qt;q)_\infty\,d_qt=1-q,\qquad
   \int_0^q (t;q)_\infty\,d_qt=q(1-q),
   \]
   \[
   I_q^{1/2}\big[(xq^{1/2};q)_\infty\big](1)
   =\frac{1-q}{\Gamma_q(1/2)}
   =(1-q)^{1/2}q^{1/16}\frac{\eta(\tau/2)}{\eta(\tau)^2},
   \qquad q=e^{2\pi i\tau}\in(0,1)\ (\tau=i(-\log q)/(2\pi)).
   \]
3. **Caputo comparison and special value**:
   \[
   {}^C D_q^\alpha f(x)=D_q^\alpha f(x)-\sum_{n=0}^{m-1}
   \frac{D_q^n f(0)}{\Gamma_q(n+1-\alpha)}x^{n-\alpha},
   \qquad m=\lfloor\alpha\rfloor+1,
   \]
   and for \(0<\alpha<1\),
   \[
   {}^C D_q^\alpha\big[(xq^\beta;q)_\infty\big](q^{-\alpha-\beta})
   =-\frac{q^{\alpha^2+\alpha\beta-\alpha}}{\Gamma_q(1-\alpha)}.
   \]
4. **Fractional calculus of logarithmic q-Pochhammer/Lambert series**:
   \(\log(xq^\beta;q)_\infty=-\sum_{m\ge1}q^{\beta m}x^m/[m(1-q^m)]\) for \(|xq^\beta|<1\), and exact fractional integral/derivative formulas and an \(I_q^{1-\alpha}D_q\) representation.
5. **Partial theta and Ramanujan's q-Airy function**: exact fractional transforms and the \(\alpha=1\) values.
6. **Fractional q-difference equations**: explicit q-Mittag-Leffler solutions of RL and Caputo equations, specialisations to the q-exponential, and the standard \(q\to1^-\) limit to classical Mittag-Leffler functions.

---

## 1. Definitions, standard tools, and two lemmas

### 1.1 q-numbers, q-Pochhammer, q-Gamma

For \(z\in\mathbb C\) put
\[
[z]_q=\frac{1-q^z}{1-q},\qquad [n]_q=\frac{1-q^n}{1-q}\ (n\in\mathbb N_0).
\]
For \(n\in\mathbb N_0\), \(a\in\mathbb C\),
\[
(a;q)_n=\prod_{k=0}^{n-1}(1-aq^k),\qquad (a;q)_0=1,\qquad
(a;q)_\infty=\prod_{k=0}^{\infty}(1-aq^k).
\]
For \(\alpha\in\mathbb C\) we use the standard meromorphic extension
\[
(a;q)_\alpha=\frac{(a;q)_\infty}{(aq^\alpha;q)_\infty},
\]
whenever \(aq^{\alpha+k}\ne1\) for every \(k\in\mathbb N_0\).

The q-Gamma function is
\[
\Gamma_q(z)=\frac{(1-q)^{1-z}(q;q)_\infty}{(q^z;q)_\infty}
  =(1-q)^{1-z}\prod_{k=0}^{\infty}\frac{1-q^{k+1}}{1-q^{k+z}},
\qquad z\in\mathbb C\setminus\{0,-1,-2,\dots\}.
\]
It has simple poles at \(z=0,-1,-2,\dots\), satisfies
\[
\Gamma_q(z+1)=[z]_q\Gamma_q(z),\qquad \Gamma_q(1)=1,\qquad
\Gamma_q(n+1)=[n]_q!=\frac{(q;q)_n}{(1-q)^n}\quad(n\in\mathbb N_0),
\]
and the reciprocal entire function obeys \(1/\Gamma_q(-m)=0\) for \(m\in\mathbb N_0\). Equivalently,
\[
\frac{(q^z;q)_\infty}{(q;q)_\infty}=\frac{(1-q)^{1-z}}{\Gamma_q(z)}.
\tag{1.1}
\]
We use the standard limit (imported; see `sources.md`)
\[
\lim_{q\to1^-}\Gamma_q(z)=\Gamma(z)\qquad(\Re z>0),
\tag{1.2}
\]
locally uniformly on compact subsets of \(\{\Re z>0\}\).

### 1.2 Jackson derivative and Jackson integral

For a function \(f\) on a q-lattice containing \(0\),
\[
(D_qf)(x)=\frac{f(x)-f(qx)}{(1-q)x}\quad(x\ne0),\qquad
D_qx^n=[n]_qx^{n-1}\quad(n\in\mathbb N_0),
\tag{1.3}
\]
and
\[
\int_0^x f(t)\,d_qt:=x(1-q)\sum_{k=0}^\infty q^k f(xq^k),
\tag{1.4}
\]
whenever the sum converges absolutely. For analytic \(f(x)=\sum_{n\ge0}a_nx^n\) at \(0\), the fundamental theorem reads
\[
D_q\!\int_0^x f(t)\,d_qt=f(x),\qquad
\int_0^x D_qf(t)\,d_qt=f(x)-f(0).
\tag{1.5}
\]
In particular \(\int_0^x t^\beta\,d_qt=x^{\beta+1}/[\beta+1]_q\) for \(\Re\beta>-1\).

### 1.3 Imported basic hypergeometric facts

We use the standard definition
\[
{}_r\phi_s(a_1,\dots,a_r;b_1,\dots,b_s;q,z)
 =\sum_{n=0}^\infty
 \frac{(a_1;q)_n\cdots(a_r;q)_n}{(b_1;q)_n\cdots(b_s;q)_n(q;q)_n}
 \big[(-1)^nq^{n(n-1)/2}\big]^{1+s-r}z^n .
\tag{1.6}
\]
Two standard summations are imported from Gasper–Rahman:
\[
{}_1\phi_0(a;-;q,z)=\sum_{n=0}^\infty\frac{(a;q)_n}{(q;q)_n}z^n
 =\frac{(az;q)_\infty}{(z;q)_\infty}\qquad(|z|<1),
\tag{1.7}
\]
and the q-Gauss summation (Gasper–Rahman §1.5; DLMF 17.6.1)
\[
{}_2\phi_1\!\left(\begin{matrix}A,B\\ C\end{matrix};q,\frac{C}{AB}\right)
 =\frac{(C/A,C/B;q)_\infty}{(C,C/(AB);q)_\infty},
 \qquad \left|\frac{C}{AB}\right|<1.
\tag{1.8}
\]
For our parameters \(q\in(0,1)\), \(a>0\), \(\alpha>0\) the hypotheses of (1.8) hold below with \(A=q^{1-\alpha}\), \(B=q^a\), \(C=q^{a+1}\), \(C/(AB)=q^\alpha\).

### 1.4 Lemma (q-beta integral)

**Lemma 1.1.** For \(a>0\), \(\alpha>0\),
\[
B_q(a,\alpha):=\int_0^1 t^{a-1}(qt;q)_{\alpha-1}\,d_qt
 =\frac{\Gamma_q(a)\Gamma_q(\alpha)}{\Gamma_q(a+\alpha)}.
\tag{1.9}
\]

*Proof.* Use \((qt;q)_{\alpha-1}=(qt;q)_\infty/(q^\alpha t;q)_\infty\) and (1.7) with \(a_0=q^{1-\alpha}\), \(z=q^\alpha t\):
\[
(qt;q)_{\alpha-1}=\sum_{n=0}^\infty
 \frac{(q^{1-\alpha};q)_n}{(q;q)_n}(q^\alpha t)^n.
\]
Termwise q-integration is justified because \(|q^\alpha t|<1\) on \(0<t\le1\), and gives
\[
B_q(a,\alpha)=(1-q)\sum_{n=0}^\infty
 \frac{(q^{1-\alpha};q)_n}{(q;q)_n}\frac{q^{\alpha n}}{1-q^{a+n}}.
\]
Using \((q^a;q)_n/(q^{a+1};q)_n=(1-q^a)/(1-q^{a+n})\) we obtain
\[
B_q(a,\alpha)=\frac{1-q}{1-q^a}\,
{}_2\phi_1(q^{1-\alpha},q^a;q^{a+1};q,q^\alpha).
\]
Now apply (1.8); the value is
\[
\frac{1-q}{1-q^a}\,
\frac{(q^{a+\alpha},q;q)_\infty}{(q^{a+1},q^\alpha;q)_\infty}
 =\frac{\Gamma_q(a)\Gamma_q(\alpha)}{\Gamma_q(a+\alpha)},
\]
using (1.1) and \((q^a;q)_\infty=(1-q^a)(q^{a+1};q)_\infty\). \(\square\)

### 1.5 Lemma (Al–Salam/Agarwal diagonal action)

**Lemma 1.2.** For \(\alpha>0\) and \(\Re\beta>-1\),
\[
I_q^\alpha x^\beta=\frac{\Gamma_q(\beta+1)}{\Gamma_q(\beta+\alpha+1)}\,x^{\beta+\alpha},
\tag{1.10}
\]
where \(I_q^\alpha\) is defined in (2.1) below. In particular, for \(n\in\mathbb N_0\),
\[
I_q^\alpha x^n=\frac{\Gamma_q(n+1)}{\Gamma_q(n+\alpha+1)}x^{n+\alpha}
 =\frac{x^{n+\alpha}}{\Gamma_q(1+\alpha)}\frac{(q;q)_n}{(q^{1+\alpha};q)_n}.
\tag{1.11}
\]

This is the classical Al–Salam–Agarwal lemma; for completeness, (1.10) follows by putting \(t=xs\) in the definition (2.1) below and applying Lemma 1.1 with \(a=\beta+1\); the second equality in (1.11) is (1.1). \(\square\)

---

## 2. Fractional q-integral and q-derivative on analytic power series

### 2.1 Definitions

For \(\alpha>0\) and \(x>0\), the **Al–Salam fractional q-integral** is
\[
(I_q^\alpha f)(x)=\frac{x^{\alpha-1}}{\Gamma_q(\alpha)}
 \int_0^x(qt/x;q)_{\alpha-1}f(t)\,d_qt,
\qquad I_q^0f=f.
\tag{2.1}
\]
For \(\alpha>0\), let \(m\) be the integer with \(m=\lfloor\alpha\rfloor+1\) if \(\alpha\notin\mathbb N\) (and \(m=\alpha\) if \(\alpha\in\mathbb N\)). The **Riemann–Liouville (RL) fractional q-derivative** and the **Caputo fractional q-derivative** are
\[
(D_q^\alpha f)(x)=\big(D_q^m I_q^{m-\alpha}f\big)(x),
\qquad
({}^CD_q^\alpha f)(x)=\big(I_q^{m-\alpha}D_q^m f\big)(x).
\tag{2.2}
\]
Thus for \(0<\alpha<1\), \(D_q^\alpha f=D_qI_q^{1-\alpha}f\) and
\({}^CD_q^\alpha f=I_q^{1-\alpha}D_qf\).

### 2.2 Theorem (operator calculus on analytic germs)

**Theorem 2.1.** Let \(f(x)=\sum_{n=0}^\infty a_nx^n\) have radius of convergence \(R>0\), and let \(0<q<1\).

1. For every \(\alpha>0\) and \(0<x<R\),
   \[
   (I_q^\alpha f)(x)
   =\sum_{n=0}^\infty a_n\frac{\Gamma_q(n+1)}{\Gamma_q(n+\alpha+1)}x^{n+\alpha}
   =\frac{x^\alpha}{\Gamma_q(1+\alpha)}
     \sum_{n=0}^\infty a_n\frac{(q;q)_n}{(q^{1+\alpha};q)_n}x^n.
   \tag{2.3}
   \]
   The resulting power series in the bracket has radius \(R\); on \((0,R)\) it is given by (2.3).

2. For every \(\alpha>0\), \(\alpha\notin\mathbb N\), and \(0<x<R\),
   \[
   (D_q^\alpha f)(x)
   =\sum_{n=0}^\infty a_n\frac{\Gamma_q(n+1)}{\Gamma_q(n+1-\alpha)}x^{n-\alpha}
   =\frac{x^{-\alpha}}{\Gamma_q(1-\alpha)}
     \sum_{n=0}^\infty a_n\frac{(q;q)_n}{(q^{1-\alpha};q)_n}x^n.
   \tag{2.4}
   \]
   If \(\alpha=m\in\mathbb N\), \(D_q^m\) is the ordinary \(m\)-fold Jackson derivative and
   \(\sum_{n\ge m}a_n\frac{\Gamma_q(n+1)}{\Gamma_q(n+1-m)}x^{n-m}\) is the corresponding series.

3. **Semigroup and inverse.** For \(\alpha,\gamma>0\),
   \[
   I_q^\alpha I_q^\gamma f=I_q^{\alpha+\gamma}f,
   \qquad
   D_q^\alpha I_q^\gamma f=I_q^{\gamma-\alpha}f
   \tag{2.5}
   \]
   in the sense of the diagonal formulas (2.3)–(2.4) (with the meromorphic convention
   \(1/\Gamma_q(-k)=0\)). For every \(\alpha>0\), \(D_q^\alpha I_q^\alpha f=f\). For
   \(0<\alpha<1\) one also has \(I_q^\alpha D_q^\alpha f=f\), hence
   \[
   D_q^\alpha I_q^\alpha f=I_q^\alpha D_q^\alpha f=f
   \tag{2.6}
   \]
   on analytic germs at \(0\). More generally, for \(\alpha\in(m-1,m)\) with
   \(m\in\mathbb N\), \(I_q^\alpha D_q^\alpha f=f\) holds on the tail space
   \(\{f=\sum_{n\ge m-1}a_nx^n\}\).

4. **Scaling.** For \(c>0\),
   \[
   I_q^\alpha\big[f(c\,\cdot)\big](x)=c^{-\alpha}(I_q^\alpha f)(cx),
   \qquad
   D_q^\alpha\big[f(c\,\cdot)\big](x)=c^{\alpha}(D_q^\alpha f)(cx).
   \tag{2.7}
   \]

*Proof.* For (2.3) and (2.4), use Lemma 1.2 and justify termwise q-integration/q-differentiation by uniform convergence of the Taylor series on compact subsets of \(\{|x|<R\}\) (and the explicit bound on the kernel \((qt/x;q)_{\alpha-1}\) for \(0<t\le x\)). The coefficient ratios in (2.3)–(2.4) tend to nonzero constants, so the radius remains \(R\). The identities (2.5)–(2.7) follow immediately by comparing the diagonal multipliers of \(x^n\); for the \(I_q^\alpha D_q^\alpha\) identity the stated restriction \(n>\alpha-1\) is precisely the convergence condition \(\Re(n-\alpha)>-1\) in Lemma 1.2. \(\square\)

**Remark 2.2 (kernel and general solution).** For \(0<\alpha<1\),
\[
D_q^\alpha x^{\alpha-1}=\frac{\Gamma_q(\alpha)}{\Gamma_q(0)}x^{-1}=0.
\]
More generally, in the class of convergent series of the form \(x^{\alpha-1}\sum_{n\ge0}b_nx^n\), the kernel of \(D_q^\alpha\) is exactly \(\mathrm{span}\{x^{\alpha-1}\}\): the multiplier on \(x^{\alpha-1+n}\) is \(\Gamma_q(n+\alpha)/\Gamma_q(n)\), which is \(0\) for \(n=0\) and nonzero for \(n\ge1\). Consequently, for \(0<\alpha<1\), the general solution of \(D_q^\alpha y=g\) in this class is
\[
y(x)=I_q^\alpha g(x)+C\,x^{\alpha-1}.
\tag{2.8}
\]

**Proposition 2.3 (Caputo vs. RL).** Under the hypotheses of Theorem 2.1, for \(\alpha>0\), \(\alpha\notin\mathbb N\), \(m=\lfloor\alpha\rfloor+1\),
\[
{}^CD_q^\alpha f(x)=D_q^\alpha f(x)
 -\sum_{n=0}^{m-1}\frac{D_q^n f(0)}{\Gamma_q(n+1-\alpha)}x^{n-\alpha},
 \qquad 0<x<R.
\tag{2.9}
\]
In particular, for \(0<\alpha<1\),
\[
{}^CD_q^\alpha f(x)=D_q^\alpha f(x)-\frac{f(0)}{\Gamma_q(1-\alpha)}x^{-\alpha}.
\tag{2.10}
\]
*Proof.* From (1.3), \(D_q^m x^n=\Gamma_q(n+1)/\Gamma_q(n+1-m)x^{n-m}\) (with value \(0\) for \(n<m\)). Applying \(I_q^{m-\alpha}\) via Lemma 1.2 gives (2.9); the omitted \(n<m\) terms are exactly the ones displayed. \(\square\)

---

## 3. Fractional calculus of q-Pochhammer products

### 3.1 The auxiliary 1phi1 function

For \(a\in\mathbb C\setminus\{q^{-k}:k\in\mathbb N_0\}\) define
\[
E_a(z):=\sum_{n=0}^\infty\frac{(-1)^nq^{n(n-1)/2}}{(a;q)_n}z^n.
\tag{3.1}
\]

**Lemma 3.1.** \(E_a(z)\) is entire in \(z\), equals \({}_1\phi_1(q;a;q,z)\), and satisfies the first-order q-difference equation
\[
E_a(z)+\left(z-\frac aq\right)E_a(qz)=1-\frac aq\qquad(z\in\mathbb C).
\tag{3.2}
\]
In particular,
\[
E_a(a/q)=1-\frac aq.
\tag{3.3}
\]

*Proof.* The coefficient \(c_n=(-1)^nq^{n(n-1)/2}/(a;q)_n\) satisfies
\((1-aq^n)c_{n+1}=-q^nc_n\). Multiplying by \(z^{n+1}\) and summing over \(n\ge0\) gives
\[
E_a(z)-1-\frac aq\big(E_a(qz)-1\big)=-zE_a(qz),
\]
which is (3.2); setting \(z=a/q\) gives (3.3). \(\square\)

Equation (3.3) is the special case \(c=q^{1+\alpha}\) (or \(q^{1-\alpha}\)) of the standard q-analogue of Kummer's summation for \({}_1\phi_1\), \({}_1\phi_1(a;c;q,c/a)=(c/a;q)_\infty/(c;q)_\infty\); here it is proved directly from (3.2).

### 3.2 General transform of the shifted Euler product

Let
\[
f_\beta(x):=(xq^\beta;q)_\infty,\qquad \beta\in\mathbb R.
\tag{3.4}
\]
By Euler's q-binomial theorem (the \(a=q^\beta\) specialization of (1.7), or (1.8) with \(n=0\)),
\[
f_\beta(x)=\sum_{n=0}^\infty
 \frac{(-1)^nq^{\beta n}q^{n(n-1)/2}}{(q;q)_n}x^n,
\tag{3.5}
\]
an entire function of \(x\) for fixed \(0<q<1\).

**Theorem 3.2.** Fix \(0<q<1\), \(\alpha>0\), \(\beta\in\mathbb R\).

1. For every \(x>0\),
   \[
   I_q^\alpha f_\beta(x)
   =\frac{x^\alpha}{\Gamma_q(1+\alpha)}E_{q^{1+\alpha}}(xq^\beta)
   =\frac{x^\alpha}{\Gamma_q(1+\alpha)}
     {}_1\phi_1(q;q^{1+\alpha};q,xq^\beta).
   \tag{3.6}
   \]
2. If in addition \(\alpha\notin\mathbb N\), then for every \(x>0\),
   \[
   D_q^\alpha f_\beta(x)
   =\frac{x^{-\alpha}}{\Gamma_q(1-\alpha)}E_{q^{1-\alpha}}(xq^\beta)
   =\frac{x^{-\alpha}}{\Gamma_q(1-\alpha)}
     {}_1\phi_1(q;q^{1-\alpha};q,xq^\beta).
   \tag{3.7}
   \]
3. **Closed evaluations.**
   \[
   I_q^\alpha f_\beta(q^{\alpha-\beta})
   =\frac{(1-q)q^{\alpha(\alpha-\beta)}}{\Gamma_q(\alpha)}
   =\frac{(1-q^\alpha)q^{\alpha(\alpha-\beta)}}{\Gamma_q(1+\alpha)},
   \tag{3.8}
   \]
   and, for \(\alpha\notin\mathbb N\),
   \[
   D_q^\alpha f_\beta(q^{-\alpha-\beta})
   =\frac{(1-q)q^{\alpha(\alpha+\beta)}}{\Gamma_q(-\alpha)}
   =\frac{(1-q^{-\alpha})q^{\alpha(\alpha+\beta)}}{\Gamma_q(1-\alpha)}.
   \tag{3.9}
   \]
   For \(\alpha=m\in\mathbb N\), the left side of (3.9) is \(0\), in agreement with \(1/\Gamma_q(-m)=0\).

*Proof.* Insert (3.5) into Theorem 2.1. For (3.6), the factor \((q;q)_n\) cancels and leaves the series of \(E_{q^{1+\alpha}}(xq^\beta)\). For (3.7), the factor becomes \((q^{1-\alpha};q)_n\) in the denominator. To get (3.8), put \(x=q^{\alpha-\beta}\), so \(xq^\beta=q^\alpha\); in (3.6) this gives \(E_{q^{1+\alpha}}(q^\alpha)=E_a(a/q)\) with \(a=q^{1+\alpha}\), and Lemma 3.1 gives \(1-q^\alpha\). The last equality in (3.8) uses \(\Gamma_q(1+\alpha)=[ \alpha ]_q\Gamma_q(\alpha)\). Similarly, in (3.7) put \(x=q^{-\alpha-\beta}\); then \(xq^\beta=q^{-\alpha}=a/q\) for \(a=q^{1-\alpha}\), so (3.3) gives \(1-q^{-\alpha}\), and \(\Gamma_q(1-\alpha)=[-\alpha]_q\Gamma_q(-\alpha)\). The integer case: at \(x=q^{-m-\beta}\), \(f_\beta(q^jx)=(q^{j-m};q)_\infty=0\) for \(j=0,1,\dots,m\), and \(D_q^m\) is a linear combination of these \(m+1\) values, hence \(D_q^mf_\beta(q^{-m-\beta})=0\). \(\square\)

**Direct proof of (3.8) (kernel cancellation).** Put \(x=q^{\alpha-\beta}\) and \(t=xs\) in (2.1). Since
\[
(qt/x;q)_{\alpha-1}=(qs;q)_{\alpha-1}=\frac{(qs;q)_\infty}{(q^\alpha s;q)_\infty},
\qquad f_\beta(xs)=(q^\alpha s;q)_\infty,
\]
the product simplifies to \((qs;q)_\infty\). Hence
\[
I_q^\alpha f_\beta(q^{\alpha-\beta})
 =\frac{q^{(\alpha-1)(\alpha-\beta)}}{\Gamma_q(\alpha)}
  q^{\alpha-\beta}\int_0^1(qs;q)_\infty\,d_qs
 =\frac{q^{\alpha(\alpha-\beta)}}{\Gamma_q(\alpha)}\int_0^1(qs;q)_\infty\,d_qs.
\]
Now
\[
\int_0^1(qs;q)_\infty\,d_qs
 =(1-q)\sum_{k=0}^\infty q^k(q^{k+1};q)_\infty
 =(1-q)\sum_{k=0}^\infty\big[(q^{k+1};q)_\infty-(q^k;q)_\infty\big]
 =1-q,
\tag{3.10}
\]
because \((q^k;q)_\infty=(1-q^k)(q^{k+1};q)_\infty\) and the telescoping series tends to \((q^{N+1};q)_\infty-0\to1\). This proves (3.8) independently of the q-Gauss input used in Theorem 2.1. \(\square\)

**Remark 3.3 (recurrence in the order).** Formula (3.8) gives the exact recurrence
\[
\frac{I_q^{\alpha+1}f_\beta(q^{\alpha+1-\beta})}
     {I_q^{\alpha}f_\beta(q^{\alpha-\beta})}
 =\frac{q^{2\alpha+1-\beta}}{[\alpha]_q}.
\tag{3.11}
\]
The scaling law (2.7) also gives (3.8)–(3.9) for general \(\beta\) from the case \(\beta=0\):
\[
I_q^\alpha f_\beta(q^{\alpha-\beta})=q^{-\alpha\beta}I_q^\alpha f_0(q^\alpha),\qquad
D_q^\alpha f_\beta(q^{-\alpha-\beta})=q^{\alpha\beta}D_q^\alpha f_0(q^{-\alpha}).
\]

### 3.3 Special values: elementary integrals, integer orders, eta quotient

**Corollary 3.4.** With \(0<q<1\):

1. (Order \(1\) elementary integrals)
   \[
   \int_0^1(qt;q)_\infty\,d_qt=1-q,\qquad
   \int_0^q(t;q)_\infty\,d_qt=q(1-q).
   \tag{3.12}
   \]
2. (Integer orders) For \(m\in\mathbb N\),
   \[
   I_q^m\big[(xq^m;q)_\infty\big](1)
   =\frac{1-q}{\Gamma_q(m)}=\frac{(1-q)^m}{(q;q)_{m-1}},
   \tag{3.13}
   \]
   \[
   I_q^m\big[(x;q)_\infty\big](q^m)
   =\frac{(1-q)q^{m^2}}{\Gamma_q(m)}
   =\frac{(1-q)^m q^{m^2}}{(q;q)_{m-1}},
   \qquad
   D_q^m\big[(x;q)_\infty\big](q^{-m})=0.
   \tag{3.14}
   \]
3. (Half-order eta evaluation) Let \(0<q<1\) and write \(q=e^{2\pi i\tau}\) with \(\tau=i(-\log q)/(2\pi)\in\mathbb H\) (so \(q=e^{-2\pi\,\mathrm{Im}\,\tau}\)). Then
   \[
   I_q^{1/2}\big[(xq^{1/2};q)_\infty\big](1)
   =\frac{1-q}{\Gamma_q(1/2)}
   =(1-q)^{1/2}q^{1/16}\frac{\eta(\tau/2)}{\eta(\tau)^2},
   \tag{3.15}
   \]
   and
   \[
   I_q^{1/2}\big[(x;q)_\infty\big](q^{1/2})
   =\frac{(1-q)q^{1/4}}{\Gamma_q(1/2)}
   =(1-q)^{1/2}q^{5/16}\frac{\eta(\tau/2)}{\eta(\tau)^2}.
   \tag{3.16}
   \]

*Proof.* (3.12) is (3.8) with \((\alpha,\beta)=(1,1)\) and \((1,0)\), together with (3.10); alternatively (1.4). (3.13)–(3.14) follow from \(\Gamma_q(m)=(q;q)_{m-1}/(1-q)^{m-1}\) and the integer case in Theorem 3.2. For (3.15), use
\[
\frac1{\Gamma_q(1/2)}=\frac{(1-q)^{-1/2}(q^{1/2};q)_\infty}{(q;q)_\infty}
\]
(by (1.1)) and the product identity, for \(q\in(0,1)\) and \(\tau=i(-\log q)/(2\pi)\),
\[
\frac{(q^{1/2};q)_\infty}{(q;q)_\infty}=q^{1/16}\frac{\eta(\tau/2)}{\eta(\tau)^2}.
\tag{3.17}
\]
To prove (3.17): with \(q^{1/2}=e^{2\pi i(\tau/2)}\), \(\eta(z)=e^{\pi iz/12}(e^{2\pi iz};e^{2\pi iz})_\infty\), so
\(\eta(\tau)=q^{1/24}(q;q)_\infty\), while
\(\eta(\tau/2)=q^{1/48}(q^{1/2};q^{1/2})_\infty=q^{1/48}(q^{1/2};q)_\infty(q;q)_\infty\);
dividing gives (3.17). Equation (3.16) is (3.8) with \(\alpha=1/2,\beta=0\), and (3.17). \(\square\)

**Remark 3.5 (eta/arithmetic-progression content; no modularity claim).** By (1.1), the main evaluation can be rewritten purely in terms of q-Gamma:
\((q^\alpha;q)_\infty/(q;q)_\infty=(1-q)^{1-\alpha}/\Gamma_q(\alpha)\). For rational \(\alpha=p/r\), \((q^{p/r};q)_\infty\) is the product over the arithmetic progression \(k+p/r\) \((k\ge0)\); when \(r=2\) it is the eta quotient (3.17), while for general \(r\) it involves all residue classes of \((q^{1/r};q^{1/r})_\infty\). We make no assertion that the full prefactored expressions such as (3.15) are classical modular forms; (3.15) is an exact eta-expression, and the factor \((1-q)^{1/2}q^{1/16}\) is not modular.

### 3.4 Caputo special value for the q-Pochhammer

**Proposition 3.6.** For \(0<\alpha<1\), \(\beta\in\mathbb R\),
\[
{}^CD_q^\alpha f_\beta(q^{-\alpha-\beta})
 =-\frac{q^{\alpha^2+\alpha\beta-\alpha}}{\Gamma_q(1-\alpha)}.
\tag{3.18}
\]
*Proof.* First, directly from (1.3) and (3.4),
\[
D_qf_\beta(x)=\frac{f_\beta(x)-f_\beta(qx)}{(1-q)x}
 =-\frac{q^\beta}{1-q}f_{\beta+1}(x).
\tag{3.19}
\]
Since \({}^CD_q^\alpha f_\beta=I_q^{1-\alpha}D_qf_\beta\), (3.19) and (3.8) with order \(1-\alpha\) and parameter \(\beta+1\) (whose special point is \(q^{(1-\alpha)-(\beta+1)}=q^{-\alpha-\beta}\)) give
\[
{}^CD_q^\alpha f_\beta(q^{-\alpha-\beta})
 =-\frac{q^\beta}{1-q}\cdot
 \frac{(1-q)q^{(1-\alpha)(-\alpha-\beta)}}{\Gamma_q(1-\alpha)}
 =-\frac{q^{\alpha^2+\alpha\beta-\alpha}}{\Gamma_q(1-\alpha)}.
\]
Equivalently, by (2.10), (3.9) minus \(q^{\alpha(\alpha+\beta)}/\Gamma_q(1-\alpha)\) gives the same expression. \(\square\)

In particular, for \(\alpha=\beta=1/2\),
\[
{}^CD_q^{1/2}\big[(xq^{1/2};q)_\infty\big](q^{-1})
 =-\frac{1}{\Gamma_q(1/2)}.
\tag{3.20}
\]

---

## 4. Logarithmic q-Pochhammer and Lambert series

Let \(0<q<1\), \(\beta\in\mathbb R\) and \(|xq^\beta|<1\). Define the Lambert series
\[
L_\beta(x):=\log(xq^\beta;q)_\infty.
\tag{4.1}
\]

**Lemma 4.1.** For \(|xq^\beta|<1\),
\[
L_\beta(x)=-\sum_{m=1}^\infty\frac{q^{\beta m}}{m(1-q^m)}x^m,
\tag{4.2}
\]
and
\[
D_qL_\beta(x)=\frac{\log(1-xq^\beta)}{(1-q)x}.
\tag{4.3}
\]

*Proof.* Expand \(\log(1-z)=-\sum_{k\ge1}z^k/k\) and sum over the factors
\(\log(xq^\beta;q)_\infty=\sum_{j\ge0}\log(1-xq^{\beta+j})\). Absolute convergence for \(|xq^\beta|<1\) allows the interchange; the coefficient of \(x^m\) is \(-q^{\beta m}/m\sum_{j\ge0}q^{jm}=-q^{\beta m}/[m(1-q^m)]\). Also
\(L_\beta(x)-L_\beta(qx)=\log[(xq^\beta;q)_\infty/(xq^{\beta+1};q)_\infty]=\log(1-xq^\beta)\), which gives (4.3). \(\square\)

**Theorem 4.2 (fractional calculus of \(L_\beta\)).** Let \(\alpha>0\), \(|xq^\beta|<1\).

1. For \(\alpha>0\),
   \[
   I_q^\alpha L_\beta(x)
   =-\frac{x^\alpha}{\Gamma_q(1+\alpha)}
     \sum_{m=1}^\infty
     \frac{q^{\beta m}(q;q)_{m-1}}{m(q^{1+\alpha};q)_m}x^m.
   \tag{4.4}
   \]
2. For \(\alpha>0\), \(\alpha\notin\mathbb N\),
   \[
   D_q^\alpha L_\beta(x)
   =-\frac{x^{-\alpha}}{\Gamma_q(1-\alpha)}
     \sum_{m=1}^\infty
     \frac{q^{\beta m}(q;q)_{m-1}}{m(q^{1-\alpha};q)_m}x^m.
   \tag{4.5}
   \]
3. For \(0<\alpha<1\),
   \[
   D_q^\alpha L_\beta(x)
   =I_q^{1-\alpha}\!\left[\frac{\log(1-(\cdot)q^\beta)}{(1-q)(\cdot)}\right](x).
   \tag{4.6}
   \]
4. For \(\alpha=1\) (the Jackson integral),
   \[
   \int_0^x L_\beta(t)\,d_qt
   =xL_\beta(x)+qx\sum_{m=1}^\infty
      \frac{q^{\beta m}x^m}{m(1-q^{m+1})}.
   \tag{4.7}
   \]

*Proof.* (4.4)–(4.5) follow by applying (2.3)–(2.4) to (4.2) and using \((q;q)_m=(1-q^m)(q;q)_{m-1}\). (4.6) is the identity \(D_q^\alpha L_\beta=I_q^{1-\alpha}D_qL_\beta\) on analytic germs (composition of diagonal operators) combined with (4.3). For (4.7), use q-integration by parts (or directly (2.3) at \(\alpha=1\)): from \(D_qL_\beta(t)=\log(1-tq^\beta)/((1-q)t)\) and
\(\int_0^x tD_qL_\beta(t)d_qt=xL_\beta(x)-\int_0^xL_\beta(qt)\,d_qt\) with
\(L_\beta(qt)=L_\beta(t)-\log(1-tq^\beta)\); solving and using
\[
\int_0^x\log(1-tq^\beta)\,d_qt
 =-x(1-q)\sum_{m=1}^\infty\frac{q^{\beta m}x^m}{m(1-q^{m+1})}
\]
gives (4.7). \(\square\)

**Corollary 4.3 (eta/Dedekind logarithmic coefficients).** For \(|x|<1\),
\[
\log(x;q)_\infty=-\sum_{m=1}^\infty\frac{x^m}{m(1-q^m)},
\tag{4.8}
\]
and at \(x=q\),
\[
\log(q;q)_\infty=-\sum_{n=1}^\infty\sigma_{-1}(n)q^n,
\qquad \sigma_{-1}(n)=\sum_{d\mid n}\frac1d,
\tag{4.9}
\]
so \(\log\eta(\tau)=\pi i\tau/12+\log(q;q)_\infty\) for \(q=e^{2\pi i\tau}\). \(\square\)

---

## 5. Partial theta and Ramanujan's q-Airy function

For fixed \(0<q<1\) define the entire functions
\[
\vartheta(x):=\sum_{n=0}^\infty q^{n^2}x^n,
\qquad
\mathcal A_q(x):=\sum_{n=0}^\infty\frac{q^{n^2}}{(q;q)_n}x^n,
\tag{5.1}
\]
where \(A_q(z)=\sum_{n\ge0}q^{n^2}(-z)^n/(q;q)_n\) is Ramanujan's entire q-Airy function, so \(\mathcal A_q(x)=A_q(-x)\).

Both series converge absolutely for all \(x\in\mathbb C\), since \(q^{n^2}\) decays faster than any exponential.

**Theorem 5.1.** Fix \(0<q<1\).

1. For every \(\alpha>0\),
   \[
   I_q^\alpha\vartheta(x)
   =\frac{x^\alpha}{\Gamma_q(1+\alpha)}
    \sum_{n=0}^\infty
    \frac{q^{n^2}(q;q)_n}{(q^{1+\alpha};q)_n}x^n,
   \tag{5.2}
   \]
   \[
   I_q^\alpha\mathcal A_q(x)
   =\frac{x^\alpha}{\Gamma_q(1+\alpha)}
    \sum_{n=0}^\infty
    \frac{q^{n^2}}{(q^{1+\alpha};q)_n}x^n.
   \tag{5.3}
   \]
2. For every \(\alpha>0\), \(\alpha\notin\mathbb N\),
   \[
   D_q^\alpha\vartheta(x)
   =\frac{x^{-\alpha}}{\Gamma_q(1-\alpha)}
    \sum_{n=0}^\infty
    \frac{q^{n^2}(q;q)_n}{(q^{1-\alpha};q)_n}x^n,
   \tag{5.4}
   \]
   \[
   D_q^\alpha\mathcal A_q(x)
   =\frac{x^{-\alpha}}{\Gamma_q(1-\alpha)}
    \sum_{n=0}^\infty
    \frac{q^{n^2}}{(q^{1-\alpha};q)_n}x^n.
   \tag{5.5}
   \]
3. At \(\alpha=1\),
   \[
   I_q\vartheta(1)=(1-q)\sum_{n=0}^\infty\frac{q^{n^2}}{1-q^{n+1}},
   \qquad
   I_q\mathcal A_q(1)=\sum_{n=0}^\infty\frac{q^{n^2}}{(q^2;q)_n}.
   \tag{5.6}
   \]

*Proof.* Apply Theorem 2.1 term by term to the absolutely convergent series (5.1); \((q;q)_n\) cancels in the \(\vartheta\)-formula after (2.3), and in the \(\mathcal A_q\)-formula it cancels completely, leaving (5.3). At \(\alpha=1\), \(\Gamma_q(2)=1\) and \((q;q)_n/(q^2;q)_n=(1-q)/(1-q^{n+1})\). \(\square\)

**Remark 5.2.** We do not claim a product or eta evaluation of the right sides of (5.2)–(5.6); they are exact basic-hypergeometric-type series. This is in contrast to Theorem 3.2, where the q-Pochhammer coefficient \((q;q)_n^{-1}\) interacts with the kernel so that (3.8)–(3.9) collapse to q-Gamma reciprocals.

---

## 6. Fractional q-difference equations and q-Mittag-Leffler functions

### 6.1 Definition and convergence

For \(\alpha>0\), \(\beta\in\mathbb R\) with \(\alpha n+\beta\notin\{-k:k\in\mathbb N_0\}\) for all \(n\ge0\), set
\[
E_{\alpha,\beta}^{(q)}(z):=\sum_{n=0}^\infty\frac{z^n}{\Gamma_q(\alpha n+\beta)}.
\tag{6.1}
\]
For \(\alpha,\beta>0\) the coefficients satisfy
\[
\frac{1/\Gamma_q(\alpha(n+1)+\beta)}{1/\Gamma_q(\alpha n+\beta)}
 =(1-q)^\alpha\frac{(q^{\alpha(n+1)+\beta};q)_\infty}{(q^{\alpha n+\beta};q)_\infty}
 =\frac{(1-q)^\alpha}{(q^{\alpha n+\beta};q)_\alpha}\ \longrightarrow\ (1-q)^\alpha,
\]
so the series converges absolutely for \(|z|<(1-q)^{-\alpha}\) (and diverges for \(|z|>(1-q)^{-\alpha}\)).

### 6.2 Main equation theorem

**Theorem 6.1.** Let \(\alpha>0\), \(\beta>0\), \(\lambda\in\mathbb R\). Put \(\rho=(1-q)^{-\alpha}\).

1. For \(|x|<\rho^{1/\alpha}|\lambda|^{-1/\alpha}=(1-q)^{-1}|\lambda|^{-1/\alpha}\) (if \(\lambda\ne0\); all \(x>0\) if \(\lambda=0\)),
   \[
   y_{\alpha,\beta,\lambda}(x)
   :=x^{\beta-1}E_{\alpha,\beta}^{(q)}(\lambda x^\alpha)
   =\sum_{n=0}^\infty\frac{\lambda^n x^{\alpha n+\beta-1}}{\Gamma_q(\alpha n+\beta)}
   \tag{6.2}
   \]
   satisfies
   \[
   D_q^\alpha y_{\alpha,\beta,\lambda}(x)
   =\lambda y_{\alpha,\beta,\lambda}(x)+\frac{x^{\beta-1-\alpha}}{\Gamma_q(\beta-\alpha)}.
   \tag{6.3}
   \]
2. In particular, with \(\beta=\alpha\),
   \[
   y(x):=x^{\alpha-1}E_{\alpha,\alpha}^{(q)}(\lambda x^\alpha)
   \tag{6.4}
   \]
   solves the homogeneous Riemann–Liouville equation
   \[
   D_q^\alpha y=\lambda y,\qquad 0<x<\rho^{1/\alpha}|\lambda|^{-1/\alpha}=(1-q)^{-1}|\lambda|^{-1/\alpha}.
   \tag{6.5}
   \]
3. For \(0<\alpha<1\), the function
   \[
   y_0(x):=E_{\alpha,1}^{(q)}(\lambda x^\alpha)
   \tag{6.6}
   \]
   satisfies the Caputo initial value problem
   \[
   {}^CD_q^\alpha y_0=\lambda y_0,\qquad y_0(0)=1,
   \tag{6.7}
   \]
   and \(C\,E_{\alpha,1}^{(q)}(\lambda x^\alpha)\) is the solution with initial value \(C\).
4. As \(q\to1^-\), for fixed \(\alpha,\beta>0\) and \(z\in\mathbb C\),
   \[
   E_{\alpha,\beta}^{(q)}(z)\longrightarrow
   E_{\alpha,\beta}(z):=\sum_{n=0}^\infty\frac{z^n}{\Gamma(\alpha n+\beta)},
   \tag{6.8}
   \]
   for every fixed \(z\in\mathbb C\); this is the standard termwise \(q\)-Gamma limit (1.2) (see `sources.md`).

*Proof.* For (6.3), apply the diagonal formula (2.4) to each monomial \(x^{\alpha n+\beta-1}\): the \(n\)-th term maps to
\[
\frac{\lambda^n}{\Gamma_q(\alpha n+\beta)}
 \frac{\Gamma_q(\alpha n+\beta)}{\Gamma_q(\alpha(n-1)+\beta)}
 x^{\alpha(n-1)+\beta-1}
 =\lambda\frac{\lambda^{n-1}}{\Gamma_q(\alpha(n-1)+\beta)}x^{\alpha(n-1)+\beta-1}
\]
for \(n\ge1\), while \(n=0\) maps to \(x^{\beta-1-\alpha}/\Gamma_q(\beta-\alpha)\). This is exactly (6.3); \(\beta=\alpha\) makes \(1/\Gamma_q(0)=0\), giving (6.5). For (6.7), use \({}^CD_q^\alpha=I_q^{1-\alpha}D_q\) on \(y_0=\sum_{n\ge0}\lambda^nx^{\alpha n}/\Gamma_q(\alpha n+1)\); the \(n=0\) term is killed by \(D_q\), and for \(n\ge1\) the diagonal multipliers give
\({}^CD_q^\alpha x^{\alpha n}/\Gamma_q(\alpha n+1)=x^{\alpha(n-1)}/\Gamma_q(\alpha(n-1)+1)\), hence \(\lambda y_0\). Equation (6.8) is the standard termwise q-Gamma limit (1.2); we state it for fixed \(z\) and do not assert a uniform tail estimate here. \(\square\)

### 6.3 Elementary specializations and q-exponential

**Corollary 6.2.**

1. For \(\alpha=1,\beta=1\),
   \[
   E_{1,1}^{(q)}(z)=\sum_{n=0}^\infty\frac{z^n}{\Gamma_q(n+1)}
   =\sum_{n=0}^\infty\frac{[(1-q)z]^n}{(q;q)_n}
   =\frac{1}{((1-q)z;q)_\infty}.
   \tag{6.9}
   \]
   Thus (6.4) at \(\alpha=1\) is the q-exponential solution
   \(y(x)=1/((1-q)\lambda x;q)_\infty\) of \(D_qy=\lambda y\).
2. For \(\alpha=1\) and general \(\beta>0\),
   \[
   E_{1,\beta}^{(q)}(z)
   =\frac{1}{\Gamma_q(\beta)}
    \sum_{n=0}^\infty\frac{[(1-q)z]^n}{(q^\beta;q)_n}.
   \tag{6.10}
   \]
3. For \(\alpha=\beta=1/2\),
   \[
   E_{1/2,1/2}^{(q)}(z)
   =\frac{(1-q)^{-1/2}(q^{1/2};q)_\infty}{(q;q)_\infty}
    \sum_{m=0}^\infty\frac{[(1-q)z^2]^m}{(q^{1/2};q)_m}
   +\frac{z}{((1-q)z^2;q)_\infty},
   \tag{6.11}
   \]
   valid for \(|(1-q)z^2|<1\).

*Proof.* (6.9) uses \(\Gamma_q(n+1)=(q;q)_n/(1-q)^n\) and (1.7). (6.10) uses
\(\Gamma_q(n+\beta)=\Gamma_q(\beta)(q^\beta;q)_n/(1-q)^n\). For (6.11) split \(n=2m\) and \(n=2m+1\) in (6.1): the even part uses
\[
\frac1{\Gamma_q(m+1/2)}
 =\frac{(1-q)^{m-1/2}(q^{1/2};q)_\infty}{(q;q)_\infty(q^{1/2};q)_m},
\]
and the odd part uses \(1/\Gamma_q(m+1)=(1-q)^m/(q;q)_m\), which sums to
\(z/((1-q)z^2;q)_\infty\). \(\square\)

**Remark 6.3 (scope).** The convergence restriction \(|z|<(1-q)^{-\alpha}\) in (6.1) is intrinsic to this q-Mittag-Leffler normalization (for fixed \(0<q<1\), \(\Gamma_q(\alpha n+\beta)\) grows like \((1-q)^{-\alpha n}\)). The \(q\to1^-\) limit (6.8) is a consistency statement only; no claim about convergence of the q-fractional operators themselves to classical RL/Caputo operators is made in this report beyond standard references.

---

## 7. Verification and limitations

`verify.py` deterministically checks every displayed identity in §§1–6 at representative rational parameters (using high-precision `mpmath`, working tolerance \(10^{-28}\), with one nested direct-difference check at \(10^{-20}\); typical residuals are below \(10^{-40}\)) by independent evaluations: direct Jackson q-sums for fractional integrals, direct \(D_qI_q^{1-\alpha}\) and \(D_q^mI_q^{m-\alpha}\) constructions for fractional derivatives, direct q-products for q-Pochhammer and eta expressions, and direct termwise series for theta, q-Airy, Lambert and q-Mittag-Leffler identities. `verify_output.txt` contains the full reproducible output and ends with `ALL CHECKS PASSED`.

**Limits of this report.** (i) All statements are for real \(\alpha>0,\beta\), \(0<q<1\), \(x>0\) (or the indicated disk); complex-\(\alpha\) analytic continuation is not developed. (ii) The only non-elementary imported analysis facts are (1.2), q-Gauss (1.8), q-binomial (1.7) and the standard q-Mittag-Leffler limit; they are explicitly cited. (iii) No product/eta evaluation is claimed for partial theta or q-Airy values (5.2)–(5.6), and no modularity is asserted for the eta-expression (3.15). (iv) We make no priority claim: the general \({}_1\phi_1\) transform (3.6)–(3.7) is an explicit instance of the well-known action of Al–Salam fractional q-integrals on basic hypergeometric-type series; the closed reciprocal-q-Gamma evaluations (3.8)–(3.9), the eta half-order evaluation (3.15), the Caputo value (3.18), the Lambert/partial-theta/q-Airy and q-Mittag-Leffler consequences are assembled and verified here.
