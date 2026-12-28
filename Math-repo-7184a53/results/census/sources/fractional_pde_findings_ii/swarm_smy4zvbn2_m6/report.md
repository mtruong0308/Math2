# The fractional quadratic obstacle on balls in $\mathbb R^n$: exact solution, sharp critical order $s=n/2$, and global uniqueness for $0<s<n/2$

## Scope and status

This note continues Part III of the archived findings volume
(`results/fractional_pde_findings.tex`, report of swarm `smy3j7b6h/m7`), which treated the
one-dimensional restricted (integral) fractional Laplacian $(-\Delta)^s$ on $\mathbb R$ and the
obstacle problem with the compactly supported quadratic obstacle
$\varphi_{A,R}(x)=A(R^2-x^2)_+$.

For every $0<s<1/2$ the archive constructed an explicit **decaying complementarity solution**
(exact contact interval $[-R\sqrt{1-2s},R\sqrt{1-2s}]$, explicit contact density, decay at
infinity) and proved that for $1/2\le s<1$ no such solution exists. Two questions were left open
there (Part III, *Open points*, items 1 and 3):

* **Global uniqueness for $0<s<1/2$.** The archive only proved rigidity inside the quadratic
  Sonine density family; uniqueness among arbitrary (possibly non-single-interval) contact sets
  was left open.
* **Balls in higher dimensions.** The $n$-dimensional analogue with the exact contact radius for
  a quadratic obstacle and the sharp threshold at $s=n/2$ was left open, because it required
  ball Sonine/Boggio identities.

Both are settled here. For every dimension $n\ge1$ and every $0<s<\min(1,n/2)$ we construct an
explicit decaying complementarity solution of the quadratic obstacle problem on the ball
$B_R\subset\mathbb R^n$; the exact contact radius is

$$a=R\sqrt{1-\frac{2s}{n}},$$

the contact density is an explicit constant times $(a^2-|x|^2)^{1-s}\mathbf 1_{B_a}$, the solution
is $C^1$ across the free boundary, strictly larger than the obstacle outside $\overline{B_a}$ and
decays like $|x|^{2s-n}$. We also prove the sharp no-go theorem at and above $s=n/2$, and a
**global uniqueness** theorem: for $0<s<n/2$ (all $n\ge1$) the decaying complementarity solution
is unique for any obstacle, with no assumption on the geometry of the contact set. For $n=1$ the
existence and no-go statements reduce exactly to the archived theorems (they are recorded here
for comparison and are not claimed as new; see §7).

All proof ingredients that are classical are listed and separated in §1.3 and in `sources.md`.
Every new statement is proved in full below; the deterministic numerical verification is in
`verify.py`, with saved output in `verify_output.txt` (ending in `ALL CHECKS PASSED`).

---

## 1. Definitions, notation and classical inputs

### 1.1 The fractional Laplacian and the Riesz kernel

Let $n\ge1$ and $0<s<1$. With the Fourier convention
$\widehat f(\xi)=\int_{\mathbb R^n}e^{-ix\cdot\xi}f(x)\,dx$, the fractional Laplacian
$(-\Delta)^s$ is the Fourier multiplier $|\xi|^{2s}$. On sufficiently regular functions it is
the principal-value integral

$$
(-\Delta)^s u(x)=C_{n,s}\,\operatorname{p.v.}\!\int_{\mathbb R^n}\frac{u(x)-u(y)}{|x-y|^{n+2s}}\,dy,
\qquad
C_{n,s}=\frac{4^s\Gamma(\frac n2+s)}{\pi^{n/2}|\Gamma(-s)|}
=\frac{2^{2s}s\,\Gamma(\frac n2+s)}{\pi^{n/2}\Gamma(1-s)} .
\tag{1.1}
$$

We use $(-\Delta)^s$ distributionally on tempered distributions. For $0<2s<n$ the inverse Riesz
kernel is

$$
G_s(x)=c_{n,s}|x|^{2s-n},
\qquad
c_{n,s}=\frac{\Gamma(\frac{n-2s}{2})}{2^{2s}\pi^{n/2}\Gamma(s)}=\frac{\Gamma(\frac n2-s)}{2^{2s}\pi^{n/2}\Gamma(s)},
\tag{1.2}
$$

and $(-\Delta)^sG_s=\delta_0$ in $\mathcal S'(\mathbb R^n)$ (Lemma 2.1). For $s\ne n/2$ the same
formula with $\Gamma((n-2s)/2)<0$ for $s>n/2$ is used in the no-go theorem; at $s=n/2$ the kernel
is logarithmic (Lemma 2.1(4)). We write

$$
R_n:=\frac1{c_{n,s}}=\frac{2^{2s}\pi^{n/2}\Gamma(s)}{\Gamma(\frac n2-s)},
\qquad
J_0:=\frac{\pi^{n/2+1}}{\sin(\pi s)\,\Gamma(n/2)}=\frac{\pi^{n/2}\Gamma(s)\Gamma(1-s)}{\Gamma(n/2)},
\qquad
\kappa_n:=\frac{\pi^{n/2}\Gamma(2-s)}{\Gamma(\frac n2+2-s)} .
\tag{1.3}
$$

For a measurable $f$ we write the Riesz potential

$$
P[f](x):=\int_{\mathbb R^n}|x-y|^{2s-n}f(y)\,dy ,
\qquad
\widehat{P[f]}(\xi)=R_n\,|\xi|^{-2s}\widehat f(\xi)
\tag{1.4}
$$

(the latter whenever the right-hand side is a tempered distribution; abstractly
$P[f]=R_n\,G_s*f$, and $(-\Delta)^sP[f]=R_n f$).

### 1.2 The obstacle problem in $\mathbb R^n$

Let $\varphi(x)=A(R^2-|x|^2)_+$ with $A,R>0$ and $B_a=\{x:|x|<a\}$. A **decaying
complementarity solution** for $\varphi$ is a continuous $u:\mathbb R^n\to\mathbb R$ with

$$
u\ge\varphi,\qquad
\mu:=(-\Delta)^su\ \text{is a nonnegative finite Radon measure with compact support},\qquad
\operatorname{supp}\mu\subset\{u=\varphi\},\qquad
u(x)\to0\ \ (|x|\to\infty).
\tag{1.5}
$$

This is the $n$-dimensional analogue of the archived formulation (1.4) of Part III.

### 1.3 Classical ingredients used (all listed in `sources.md`)

* **(C1) Fourier–Bessel formula.** For $\nu>-1$, $a>0$,
  $$\int_{B_a}(a^2-|y|^2)^\nu e^{-i\xi\cdot y}\,dy
  =\pi^{n/2}\Gamma(\nu+1)\Big(\frac{2a}{|\xi|}\Big)^{\!n/2+\nu}J_{n/2+\nu}(a|\xi|).$$
  (Stein–Weiss; DLMF §10.22.)
* **(C2) Radial Fourier inversion.** For radial $g$ with suitable decay,
  $$(\mathcal F^{-1}g)(x)=(2\pi)^{-n/2}r^{1-n/2}\int_0^\infty g(\rho)J_{n/2-1}(r\rho)\rho^{n/2}\,d\rho,
  \qquad r=|x| .$$
* **(C3) Weber–Schafheitlin (WS) integral** (DLMF §10.22). For $0<b<a$ and parameters for which
  the integral converges,
  $$\int_0^\infty J_\mu(at)J_\nu(bt)t^{-\lambda}\,dt
   =\frac{b^\nu\Gamma(\frac{\mu+\nu-\lambda+1}{2})}
          {2^\lambda a^{\nu-\lambda+1}\Gamma(\nu+1)\Gamma(\frac{\mu-\nu+\lambda+1}{2})}\,
     {}_2F_1\!\Big(\frac{\mu+\nu-\lambda+1}{2},\frac{\nu-\mu-\lambda+1}{2};\nu+1;\frac{b^2}{a^2}\Big),$$
  and the companion formula for $0<a<b$, obtained by interchanging
  $(a,\mu)\leftrightarrow(b,\nu)$.
* **(C4) Gauss summation and hypergeometric differentiation** (DLMF Chapter 15):
  $${}_2F_1(A,B;C;1)=\frac{\Gamma(C)\Gamma(C-A-B)}{\Gamma(C-A)\Gamma(C-B)}
     \quad(C-A-B>0),$$
  $$\frac{d}{dz}\,{}_2F_1(A,B;C;z)=\frac{AB}{C}\,{}_2F_1(A+1,B+1;C+1;z).$$
* **(C5)** Distributions supported at $\{0\}$ are finite linear combinations of derivatives of
  $\delta_0$; equivalently, a distribution with Fourier transform supported at $\{0\}$ is a
  polynomial.

---

## 2. Kernel preliminaries

### Lemma 2.1 (Riesz kernel: normalization, sign, logarithmic limit)

Let $0<s<1$ and $n\ge1$.

1. If $s\ne n/2$, then $(-\Delta)^sG_s=\delta_0$ in $\mathcal S'(\mathbb R^n)$ with $c_{n,s}$ as in (1.2); equivalently $\widehat{G_s}(|\xi|)=|\xi|^{-2s}$.
2. $c_{n,s}>0$ iff $0<s<n/2$, and $c_{n,s}<0$ iff $n/2<s<1$.
3. If $\mu$ is a finite compactly supported signed Radon measure on $\mathbb R^n$ then
   $G_s*\mu$ is bounded, continuous, and for $s\ne n/2$
   $$(G_s*\mu)(x)=c_{n,s}\mu(\mathbb R^n)|x|^{2s-n}+o(|x|^{2s-n})\qquad(|x|\to\infty).$$
4. At $s=n/2$ (i.e. $(n,s)=(1,\tfrac12)$ or $(2,1)$, since $0<s<1$)
   $$G_{n/2}(x)=-\frac{1}{2^{\,n-1}\pi^{n/2}\Gamma(n/2)}\,\log|x|+\text{const},
   \qquad (-\Delta)^{n/2}G_{n/2}=\delta_0,$$
   and for a finite compactly supported signed measure $\mu$,
   $$(G_{n/2}*\mu)(x)=-\frac{\mu(\mathbb R^n)}{2^{\,n-1}\pi^{n/2}\Gamma(n/2)}\,\log|x|+o(\log|x|)
   \qquad(|x|\to\infty).$$

**Proof.** For the Fourier transform of homogeneous functions, for $0<\gamma<n$,
$\mathcal F(|x|^{-\gamma})(\xi)=2^{n-\gamma}\pi^{n/2}\frac{\Gamma((n-\gamma)/2)}{\Gamma(\gamma/2)}|\xi|^{\gamma-n}$.
Taking $\gamma=n-2s$ (so $2^{n-\gamma}=2^{2s}$ and $\Gamma(\gamma/2)=\Gamma(\frac n2-s)$) gives
$\widehat{G_s}(\xi)=c_{n,s}2^{2s}\pi^{n/2}\frac{\Gamma(s)}{\Gamma(n/2-s)}|\xi|^{-2s}=|\xi|^{-2s}$
because $c_{n,s}=\Gamma(n/2-s)/(2^{2s}\pi^{n/2}\Gamma(s))$; hence $(-\Delta)^sG_s=\delta_0$.
Statement 2 is immediate from the sign of $\Gamma(n/2-s)$ ($n/2-s>0$ iff $s<n/2$). For 3, write
$|x-y|^{2s-n}=|x|^{2s-n}(1-y/|x|)^{2s-n}\to|x|^{2s-n}$ boundedly for $y$ in the (compact)
support of $\mu$ and use dominated convergence. Boundedness and continuity of $G_s*\mu$ follow
from $|x-y|^{2s-n}\in L^1_{\text{loc}}$ and $|x-y|^{2s-n}\to0$ at infinity with $\mu$ finite.
For 4, insert $s=n/2+\varepsilon$ and use $\Gamma(-\varepsilon)=-\varepsilon^{-1}+O(1)$,
$|x|^{2\varepsilon}=1+2\varepsilon\log|x|+O(\varepsilon^2)$ and $2^{-2s}\to2^{-n}$:
$$c_{n,n/2+\varepsilon}|x|^{2\varepsilon}
=\frac{\Gamma(-\varepsilon)}{2^{n+2\varepsilon}\pi^{n/2}\Gamma(n/2+\varepsilon)}|x|^{2\varepsilon}
\longrightarrow-\frac{\log|x|}{2^{\,n-1}\pi^{n/2}\Gamma(n/2)},$$
and the additive constant is irrelevant for $(-\Delta)^{n/2}G_{n/2}=\delta_0$ (changing $G$ by a
constant does not change $(-\Delta)^{n/2}G$). The convolution asymptotics follow as in 3.
$\square$

### Lemma 2.2 (Representation at infinity)

Let $\mu$ be a finite compactly supported signed Radon measure on $\mathbb R^n$, let
$u:\mathbb R^n\to\mathbb R$ be continuous with $(-\Delta)^su=\mu$ in $\mathcal S'(\mathbb R^n)$
and

$$|u(x)|=O\big((1+|x|)^\gamma\big)\quad(|x|\to\infty)\qquad\text{for some }\gamma<1 .$$

Then

$$u=C+G_s*\mu$$
for a constant $C$ (with $G_s$ replaced by $G_{n/2}$ when $s=n/2$). In particular, if $u(x)\to0$
as $|x|\to\infty$ then $C=0$ and $u=G_s*\mu$.

**Proof.** Set $w=u-G_s*\mu$. Then $(-\Delta)^sw=0$ in $\mathcal S'$, i.e. $|\xi|^{2s}\widehat w=0$,
so $\widehat w$ is supported at $\xi=0$. By (C5), $w$ is a polynomial. On the other hand
$|G_s*\mu(x)|=O((1+|x|)^{\max(2s-n,0)})$ (by Lemma 2.1(3), and $O(\log(1+|x|))$ at $s=n/2$),
where $2s-n<1$ for $0<s<1$; hence $|w(x)|=O((1+|x|)^{\max(\gamma,2s-n,0)})$ with exponent $<1$.
A polynomial of sublinear growth is constant. Finally, at $s<n/2$ we have $G_s*\mu(x)\to0$ by
Lemma 2.1(3), so $u\to0$ forces $C=0$. $\square$

---

## 3. Theorem 1: the ball Sonine–Boggio identities

For $a>0$ and $\gamma>-1$ put

$$V_\gamma(x):=\int_{B_a}|x-y|^{2s-n}(a^2-|y|^2)^\gamma\,dy .$$

### Theorem 1 (master ball identities)

Let $n\ge1$, $0<s<n/2$ and $a>0$.

**(i) Interior.** For every $\gamma>-1$ and every $|x|<a$,

$$
V_\gamma(x)
 =\frac{\pi^{n/2}\Gamma(s)\Gamma(\gamma+1)}
        {\Gamma(n/2)\,\Gamma(1+\gamma+s)}\;
  a^{\,2s+2\gamma}\;
  {}_2F_1\!\Big(\frac n2-s,\,-(\gamma+s);\,\frac n2;\,\frac{|x|^2}{a^2}\Big).
\tag{3.1}
$$

**(ii) Exterior.** For every $\gamma>-2s$ and every $|x|>a$, with $r=|x|$,

$$
V_\gamma(x)
 =\frac{\pi^{n/2}\Gamma(\gamma+1)}{\Gamma(\frac n2+\gamma+1)}\;
  a^{\,n+2\gamma}\,r^{\,2s-n}\;
  {}_2F_1\!\Big(\frac n2-s,\,1-s;\,\frac n2+\gamma+1;\,\frac{a^2}{r^2}\Big).
\tag{3.2}
$$

In both formulas the hypergeometric series converge absolutely on $|x|<a$, respectively
$|x|>a$.

### Corollary 1.1 (Sonine and Boggio identities)

Under the hypotheses of Theorem 1, for $|x|\le a$:

$$
\int_{B_a}|x-y|^{2s-n}(a^2-|y|^2)^{-s}\,dy=J_0 ,
\tag{3.3}
$$

$$
\int_{B_a}|x-y|^{2s-n}|y|^2(a^2-|y|^2)^{-s}\,dy
   =J_0\Big(sa^2+(1-s)\Big(1-\frac{2s}{n}\Big)|x|^2\Big),
\tag{3.4}
$$

$$
\int_{B_a}|x-y|^{2s-n}(a^2-|y|^2)^{1-s}\,dy
   =(1-s)J_0\Big(a^2-\Big(1-\frac{2s}{n}\Big)|x|^2\Big),
\tag{3.5}
$$

with $J_0=\pi^{n/2+1}/(\sin(\pi s)\Gamma(n/2))$ as in (1.3).

**Proof of Theorem 1.** Let $f_\gamma(y)=(a^2-|y|^2)^\gamma\mathbf 1_{B_a}$. By (C1),

$$\widehat{f_\gamma}(\xi)=\pi^{n/2}\Gamma(\gamma+1)\Big(\frac{2a}{|\xi|}\Big)^{n/2+\gamma}
J_{n/2+\gamma}(a|\xi|).$$

By (1.4) and (C2), writing $r=|x|$,

$$
V_\gamma(x)=R_n\,(2\pi)^{-n/2}\pi^{n/2}\Gamma(\gamma+1)(2a)^{n/2+\gamma}\,
r^{1-n/2}\int_0^\infty \rho^{-2s-\gamma}J_{n/2+\gamma}(a\rho)J_{n/2-1}(r\rho)\,d\rho .
\tag{3.6}
$$

*Interior case $r<a$.* Apply WS (C3) with $\mu=\frac n2+\gamma$, $\nu=\frac n2-1$,
$\lambda=2s+\gamma$ and $b=r<a_{\rm WS}=a$. Then
$$\frac{\mu+\nu-\lambda+1}{2}=\frac n2-s,\qquad
  \frac{\nu-\mu-\lambda+1}{2}=-(\gamma+s),\qquad
  \frac{\mu-\nu+\lambda+1}{2}=1+\gamma+s,\qquad
  \nu+1=\frac n2 ,$$
so
$$
\int_0^\infty \rho^{-\lambda}J_\mu(a\rho)J_\nu(r\rho)\,d\rho
 =c\,a^{\lambda-1}\frac{(r/a)^{n/2-1}\Gamma(\frac n2-s)}
      {2^\lambda\Gamma(\frac n2)\Gamma(1+\gamma+s)}
   {}_2F_1\!\Big(\frac n2-s,-(\gamma+s);\frac n2;\frac{r^2}{a^2}\Big),
\tag{3.7}
$$
(here $c=1$; the factor $a^{\lambda-1}$ comes from $\rho=a\tau$). Inserting (3.7) into (3.6), the
powers of $r$ and $a$ cancel ($r^{1-n/2}(r/a)^{n/2-1}a^{n/2+\gamma}a^{\lambda-1}=a^{2s+2\gamma}$,
$\lambda=2s+\gamma$), the powers of $2$ are
$2^{2s}\cdot2^{-n/2}\cdot2^{n/2+\gamma}\cdot2^{-\lambda}=1$, and the Gamma factors are
$\Gamma(s)/\Gamma(\frac n2-s)\cdot\Gamma(\frac n2-s)/\Gamma(\frac n2)\cdot\Gamma(\gamma+1)/\Gamma(1+\gamma+s)$,
which gives (3.1).

*Exterior case $r>a$.* Use the companion ($a<b$) WS formula (C3) with
$\mu'=\nu=\frac n2-1$ (argument $r$), $\nu'=\mu=\frac n2+\gamma$ (argument $a$), $\lambda=2s+\gamma$.
Then
$$\frac{\mu'+\nu'-\lambda+1}{2}=\frac n2-s,\qquad
  \frac{\nu'-\mu'-\lambda+1}{2}=1-s,\qquad
  \frac{\mu'-\nu'+\lambda+1}{2}=s,\qquad
  \nu'+1=\frac n2+\gamma+1,$$
and
$$
\int_0^\infty \rho^{-\lambda}J_\mu(a\rho)J_\nu(r\rho)\,d\rho
 =\frac{a^{\nu'}\,r^{-(\nu'-\lambda+1)}\,\Gamma(\frac n2-s)}
     {2^\lambda\Gamma(\nu'+1)\Gamma(s)}
   {}_2F_1\!\Big(\frac n2-s,1-s;\nu'+1;\frac{a^2}{r^2}\Big),
\tag{3.8}
$$
with $\nu'=\mu=\frac n2+\gamma$ and $\nu'-\lambda+1=\frac n2+1-2s$ (no rescaling of $\rho$ is
involved; here the larger argument $r$ plays the role of $a$ in (C3) and $\mu,\nu$ are
interchanged). Inserting (3.8) into (3.6): the exponent of $r$ is
$1-\frac n2-(\frac n2+1-2s)=2s-n$; the exponent of $a$ is
$\frac n2+\gamma+\nu'=n+2\gamma$; the powers of $2$ are
$2^{2s}\cdot2^{-n/2}\cdot2^{n/2+\gamma}\cdot2^{-\lambda}=1$; the factors $\Gamma(\frac n2-s)$
cancel and the $\Gamma(s)$ factors cancel, leaving
$\pi^{n/2}\Gamma(\gamma+1)/\Gamma(\frac n2+\gamma+1)$, which is (3.2).

*Convergence.* In (3.6) the integrand behaves near $\rho=0$ like
$\rho^{-2s-\gamma}\rho^{n/2+\gamma}\rho^{n/2-1}=\rho^{n-2s-1}$, integrable since $2s<n$; at
$\rho=\infty$ it behaves like $\rho^{-2s-\gamma-1}$ (from $J_\mu J_\nu=O(\rho^{-1})$), which is
integrable for $\gamma>-2s$, and conditionally convergent for the full stated range. The
hypergeometric series in (3.1), (3.2) converge absolutely because $|x|^2/a^2<1$ and
$a^2/r^2<1$. The identities therefore hold in the stated ranges: for $\gamma\ge0$ the
interchange of Fourier inversion is immediate; in general one applies (C2) to
$g(\rho)e^{-\varepsilon\rho}$ and lets $\varepsilon\downarrow0$ (Abel regularization), which is
justified by the absolute convergence of the resulting Bessel integral at $\rho=0$ and
$\rho=\infty$ checked above. In particular for the endpoint values $\gamma=-s$ and
$\gamma=1-s$ used below the integrals converge absolutely. All identities are also confirmed
numerically to 12 digits in `verify.py`. $\square$

**Proof of Corollary 1.1.** Formula (3.3) is (3.1) with $\gamma=-s$: $\Gamma(1+\gamma+s)=\Gamma(1)=1$
and ${}_2F_1(\frac n2-s,0;\frac n2;z)=1$, while
$\Gamma(s)\Gamma(1-s)\pi^{n/2}/\Gamma(n/2)=J_0$. Formula (3.5) is (3.1) with $\gamma=1-s$:
${}_2F_1(\frac n2-s,-1;\frac n2;z)=1-\frac{n/2-s}{n/2}z=1-(1-\frac{2s}{n})z$ and
$\Gamma(s)\Gamma(2-s)\pi^{n/2}/\Gamma(n/2)=(1-s)J_0$. Formula (3.4) follows from
$|y|^2=a^2-(a^2-|y|^2)$:
$\int_{B_a}|x-y|^{2s-n}|y|^2(a^2-|y|^2)^{-s}dy
=a^2V_{-s}(x)-V_{1-s}(x)
=a^2J_0-(1-s)J_0\big(a^2-(1-\frac{2s}{n})|x|^2\big)
=J_0\big(sa^2+(1-s)(1-\frac{2s}{n})|x|^2\big)$.
$\square$

**Remark 3.1 (consistency with the archive).** For $n=1$, (3.3) is the archived identity (3.2)
with $I_0=\Gamma(s)\Gamma(1-s)=\pi/\sin(\pi s)$ and (3.5) is the combination of the two archived
Sonine moments: $V_{1-s}=I_0[(1-s)a^2-(1-s)(1-2s)x^2]$, in agreement with Part III, Lemma 3.1.

---

## 4. Theorem 2: the explicit quadratic-obstacle solution on the ball

Let $n\ge1$, $0<s<\min(1,\frac n2)$, $A,R>0$, and define

$$
a:=R\Big(1-\frac{2s}{n}\Big)^{1/2}\in(0,R),\qquad
C:=\frac{A}{(1-s)\,J_0\,(1-\frac{2s}{n})}>0,
\tag{4.1}
$$

$$
u(x):=C\,V_{1-s}(x)=C\int_{B_a}|x-y|^{2s-n}(a^2-|y|^2)^{1-s}\,dy,\qquad
\rho(x):=C\,R_n\,(a^2-|x|^2)^{1-s}\mathbf 1_{B_a}(x).
\tag{4.2}
$$

### Theorem 2 (exact free-boundary solution on the ball)

Let $n\ge1$, $0<s<\min(1,\frac n2)$ and $A,R>0$; let $\varphi(x)=A(R^2-|x|^2)_+$. With $a,C,u,\rho$
as in (4.1)–(4.2):

1. $u\in C(\mathbb R^n)\cap C^1(\mathbb R^n)$, $u$ is radial and $u(x)>0$ for all $x$.
2. $u(x)=A(R^2-|x|^2)=\varphi(x)$ for $|x|\le a$.
3. $u(x)>\varphi(x)$ for every $|x|>a$.
4. $(-\Delta)^su=\rho\,dx$ in $\mathcal S'(\mathbb R^n)$; in particular $\mu=\rho\,dx$ is a nonnegative finite measure with $\operatorname{supp}\mu=\overline{B_a}$, and $\rho(x)\to0$ as $x\to\partial B_a$ with $\rho(x)=C R_n(2a(a-|x|))^{1-s}(1+o(1))$.
5. The contact set is exactly $\{u=\varphi\}=\overline{B_a}$; the free boundary is $\partial B_a$ and its $(n-1)$-dimensional area is $\omega_{n-1}a^{n-1}$, where $\omega_{n-1}:=\mathcal H^{n-1}(\mathbb S^{n-1})=2\pi^{n/2}/\Gamma(n/2)$.
6. $u$ is radially strictly convex and strictly decreasing on $(a,\infty)$; moreover, for $r=|x|>a$,
   $$
   u(x)=C\kappa_n\,a^{\,n+2-2s}\,r^{\,2s-n}\,
   {}_2F_1\!\Big(\frac n2-s,\,1-s;\,\frac n2+2-s;\,\frac{a^2}{r^2}\Big),
   \tag{4.3}
   $$
   and $u(x)\sim \Theta\,|x|^{2s-n}\to0$ as $|x|\to\infty$, with
   $\Theta:=C\kappa_n a^{n+2-2s}=c_{n,s}\,\mu(\mathbb R^n)$.
7. The total mass is
   $$\mu(\mathbb R^n)=C\,R_n\,\frac{\pi^{n/2}\Gamma(2-s)}{\Gamma(\frac n2+2-s)}\,a^{\,n+2-2s}.$$

**Proof.**

**(a) Interior equality.** By (3.5) with $a$ as in (4.1),
$u(x)=C(1-s)J_0\big(a^2-(1-\frac{2s}{n})|x|^2\big)$ for $|x|\le a$. Since
$a^2(1-\frac{2s}{n})^{-1}=R^2$ and $C(1-s)J_0(1-\frac{2s}{n})=A$, this equals
$A(R^2-|x|^2)=\varphi(x)$. This proves 2.

**(b) The source.** By (4.2) and (1.4), $u=C\,P[f]$ with
$f=(a^2-|y|^2)^{1-s}\mathbf 1_{B_a}$. Since $(-\Delta)^sP[f]=R_n f$ (see (1.4)), we get
$(-\Delta)^su=C R_n f=\rho$ in $\mathcal S'$. Clearly $\rho\ge0$ is bounded and compactly
supported in $\overline{B_a}$, hence a finite Radon measure with
$\operatorname{supp}\mu=\overline{B_a}$ (as $\rho>0$ on $B_a$). This proves 4 (the endpoint
behaviour is $a^2-|x|^2=(a-|x|)(a+|x|)\sim2a(a-|x|)$).

**(c) Continuity and positivity.** For $0<2s<n$, $|x-y|^{2s-n}=|x-y|^{-(n-2s)}\in L^1_{\rm loc}$
and $(a^2-|y|^2)^{1-s}$ is bounded; by dominated convergence $u$ is continuous and
$u(x)>0$ everywhere (positive integrand). In particular $u>\varphi$ on $\{|x|\ge R\}$.

**(d) Exterior representation.** By Theorem 1(ii) with $\gamma=1-s$ (valid since
$\gamma=1-s>-2s$ when $s>-1$, i.e. always) we get (4.3) for $r=|x|>a$.

**(e) $C^1$ matching at $r=a$.** Write $A_0=\frac n2-s>0$, $B_0=1-s>0$, $C_0=\frac n2+2-s$, so
$C_0-A_0-B_0=1+s>0$, and $H(z)={}_2F_1(A_0,B_0;C_0;z)=\sum_{k\ge0}h_kz^k$ with
$h_k=\frac{(A_0)_k(B_0)_k}{(C_0)_k\,k!}>0$. The large-$k$ asymptotics of Pochhammer symbols give
$h_k=O(k^{A_0+B_0-C_0-1})=O(k^{-2-s})$, so $\sum_k k\,h_k<\infty$ and the series for $u$,
$u'$ and $u''$ converge absolutely on $(a,\infty)$ and may be differentiated term by term.
With $\alpha:=2s-n<0$ and $K:=C\kappa_n a^{n+2-2s}$, formula (4.3) reads
$u(r)=K\,r^\alpha H(a^2/r^2)=K\sum_k h_k a^{2k}r^{\alpha-2k}$. Hence, as $r\downarrow a$,

$$
u'(r)=K\sum_k h_k(\alpha-2k)a^{2k}r^{\alpha-2k-1}
 \longrightarrow
 K a^{\alpha-1}\big[\alpha H(1)-2H'(1)\big].
\tag{4.4}
$$

By Gauss summation (C4) and the derivative formula (C4):

$$
H(1)=\frac{\Gamma(C_0)\Gamma(1+s)}{\Gamma(C_0-A_0)\Gamma(C_0-B_0)}
     =\frac{\Gamma(C_0)\Gamma(1+s)}{\Gamma(n/2+1)},\qquad
H'(1)=\frac{A_0B_0}{C_0}\frac{\Gamma(C_0+1)\Gamma(s)}{\Gamma(C_0-A_0)\Gamma(C_0-B_0)}
     =A_0B_0\,\frac{\Gamma(C_0)\Gamma(s)}{\Gamma(n/2+1)},
$$

where we used $\Gamma(C_0-A_0)=\Gamma(2)=1$ and $\Gamma(C_0-B_0)=\Gamma(n/2+1)$. Therefore,
using $n-2s=2A_0$ and $B_0=1-s$,

$$
\alpha H(1)-2H'(1)
 =-\frac{\Gamma(C_0)}{\Gamma(n/2+1)}\Big[(n-2s)\Gamma(1+s)+2A_0B_0\Gamma(s)\Big]
 =-\frac{2A_0\Gamma(C_0)\Gamma(s)}{\Gamma(n/2+1)}\big(s+B_0\big)
 =\frac{(2s-n)\Gamma(C_0)\Gamma(s)}{\Gamma(n/2+1)} .
$$

Inserting $K=C\kappa_n a^{n+2-2s}$, $\kappa_n=\pi^{n/2}\Gamma(2-s)/\Gamma(C_0)$ and
$a^{\alpha-1}a^{n+2-2s}=a^{2s-n-1+n+2-2s}=a$:

$$
u'(a+)=C\,\pi^{n/2}\Gamma(2-s)\,\frac{(2s-n)\Gamma(s)}{\Gamma(n/2+1)}\,a .
$$

Finally insert $C=A/[(1-s)J_0(1-2s/n)]$ with
$J_0=\pi^{n/2}\Gamma(s)\Gamma(1-s)/\Gamma(n/2)$ and $1-2s/n=(n-2s)/n$:

$$
u'(a+)
 =A\,\Gamma(n/2)\,\frac{\Gamma(2-s)\,\Gamma(s)\,(2s-n)\,n}
     {\Gamma(n/2+1)\,(1-s)\,\Gamma(s)\,\Gamma(1-s)\,(n-2s)}\,a
 =-A\,n\,\frac{\Gamma(n/2)}{\Gamma(n/2+1)}\,\frac{\Gamma(2-s)}{(1-s)\Gamma(1-s)}\,a .
$$

Since $\Gamma(2-s)=(1-s)\Gamma(1-s)$ and $\Gamma(n/2+1)=\frac n2\Gamma(n/2)$, this is
$u'(a+)=-A\,n\,\frac{2}{n}\,a=-2Aa$. On the other hand, by 2, $u'(a-)=-2Aa$ as well. Because $u$
is radial and smooth on $\{|x|<a\}$ and on $\{|x|>a\}$, continuity of the radial derivative at
$r=a$ implies $u\in C^1(\mathbb R^n)$ (and $u$ is smooth away from $\partial B_a$). This proves
1 (with (c)).

**(f) Convexity and the strict exterior inequality.** From the series
$u(r)=K\sum_k h_k a^{2k}r^{\alpha-2k}$ and $\alpha-2k<0$,

$$
u''(r)=K\sum_{k\ge0}h_k a^{2k}\,(\alpha-2k)(\alpha-2k-1)\,r^{\alpha-2k-2}>0
\qquad(r>a),
\tag{4.5}
$$

each term being positive because $(\alpha-2k)<0$ and $(\alpha-2k-1)<0$, and the series
converges absolutely ($h_kk^2=O(k^{-s})$, $z=a^2/r^2<1$). Thus $u$ is radially strictly convex
on $(a,\infty)$.

Let $w(r):=u(r)-A(R^2-r^2)=u(r)-\varphi(r)$ for $a\le r\le R$. Then
$w(a)=0$ (by 2 + continuity), $w'(a+)=u'(a+)+2Aa=0$ (by (e)), and
$w''(r)=u''(r)+2A>0$ on $(a,R)$. Hence $w'>0$ and $w>0$ on $(a,R]$. For $r\ge R$ we have
$w(r)=u(r)>0$ by (c). Together with 2 and radial symmetry this proves 3.

Finally, the series (4.5) also gives strict convexity, and $u'(r)<0$ for $r>a$ follows from
$u'(a+)=-2Aa<0$, convexity and $u'(r)\to0$ as $r\to\infty$ (from (4.3), $u'(r)\sim
(2s-n)\Theta r^{2s-n-1}\to0$ since $2s-n<0$); so $u$ is strictly decreasing on $(a,\infty)$.

**(g) Decay, mass and contact set.** Formula (4.3) gives
$u(x)=C\kappa_n a^{n+2-2s}r^{2s-n}(1+O(r^{-2}))\to0$ because ${}_2F_1(A_0,B_0;n/2+2-s;0)=1$
and $2s-n<0$. The identification $\Theta=c_{n,s}\mu(\mathbb R^n)$ is
$c_{n,s}\mu(\mathbb R^n)=\frac1{R_n}\cdot C R_n \frac{\pi^{n/2}\Gamma(2-s)}{\Gamma(n/2+2-s)}a^{n+2-2s}
=C\kappa_n a^{n+2-2s}$, which is also the large-$r$ coefficient in (4.3) — the two
computations of $\Theta$ agree. The total mass is
$\mu(\mathbb R^n)=C R_n\int_{B_a}(a^2-|y|^2)^{1-s}dy
=C R_n \pi^{n/2}\Gamma(2-s)a^{n+2-2s}/\Gamma(\frac n2+2-s)$
(using $\int_{B_a}(a^2-|y|^2)^\nu dy=\pi^{n/2}a^{n+2\nu}\Gamma(\nu+1)/\Gamma(\frac n2+\nu+1)$ with
$\nu=1-s$). The contact set is $\overline{B_a}$ by 2 and 3. $\square$

**Remark 4.1.** Combining 4 and 5: $\operatorname{supp}\mu=\overline{B_a}\subset\{u=\varphi\}$,
so $u$ is a decaying complementarity solution in the sense of (1.5). Also note that the contact
radius is independent of the amplitude $A$ — as in the archived 1D result.

---

## 5. Theorem 3: sharp critical order (no-go at and above $s=n/2$)

### Theorem 3

Let $A,R>0$ and $n\ge1$.

1. If $n=1$ and $\frac12\le s<1$, or $n=2$ and $s=1$, there is **no** decaying complementarity solution (1.5) for $\varphi_{A,R}$.
2. If $n\ge3$ then $s=n/2\ge\frac32>1$ lies outside the range $0<s<1$, so within $0<s<1$ there is no critical order; Theorem 2 applies for every $0<s<1$.

**Proof.** *(1), case $n=1$, $s>1/2$* (this is the archived Theorem 5.1; we repeat the short
argument to keep the note self-contained). Let $u$ be a decaying complementarity solution with
source $\mu$. By Lemma 2.2, $u=C+G_s*\mu$. If $M=\mu(\mathbb R)\>0$ then by Lemma 2.1(3)
$u(x)=C+c_{1,s}M|x|^{2s-1}+o(|x|^{2s-1})\to-\infty$ as $|x|\to\infty$, because $c_{1,s}<0$ and
$2s-1>0$; this contradicts $u\to0$ (and $u\ge\varphi\ge0$ outside $B_R$). If $M=0$ then $\mu=0$
(nonnegative measure with zero mass), so $u\equiv C$ by Lemma 2.2; decay gives $C=0$,
contradicting $u(0)\ge\varphi(0)=AR^2>0$.

*Case $s=n/2$.* By Lemma 2.1(4), $G_{n/2}*\mu(x)=-\frac{M}{2^{n-1}\pi^{n/2}\Gamma(n/2)}\log|x|+o(\log|x|)$
where $M=\mu(\mathbb R^n)\ge0$. If $M>0$ then $u\to-\infty$, contradicting $u\to0$ and
$u\ge0$ on $\{|x|\ge R\}$. If $M=0$ then $\mu=0$ and $u\equiv0$ by decay, again contradicting
$u(0)\ge AR^2>0$. This covers $(n,s)=(1,\frac12)$ and $(2,1)$. $\square$

**Remark 5.1.** Together with Theorem 2, $s=n/2$ is the exact critical order for the existence of
decaying complementarity solutions with finite compactly supported source on balls: existence
for $0<s<n/2$ (within $0<s<1$), non-existence for $s\ge n/2$ (within $0<s<1$). For $n=1$ this is
the archived sharp threshold $s=\frac12$; $n=2$ is the endpoint case $s=1$.

---

## 6. Theorem 4: global uniqueness for $0<s<n/2$

### Theorem 4 (uniqueness in the decaying class)

Let $n\ge1$, $0<s<n/2$ and let $\varphi:\mathbb R^n\to\mathbb R$ be any obstacle (in particular
$\varphi=\varphi_{A,R}$). Then there is **at most one** decaying complementarity solution of
(1.5) for $\varphi$. Together with Theorem 2, for $\varphi_{A,R}$ (with $0<s<\min(1,n/2)$) the
solution (4.2) is the unique decaying complementarity solution, with no hypothesis on the
geometry of the contact set.

**Proof.** Let $u_1,u_2$ be two decaying complementarity solutions with sources $\mu_1,\mu_2$
(nonnegative finite Radon measures with compact support). By Lemma 2.2 and $u_i\to0$,
$u_i=G_s*\mu_i$ ($i=1,2$). Put $\nu:=\mu_1-\mu_2$ and $w:=u_1-u_2=G_s*\nu$. Then $w$ is bounded,
continuous, $w\to0$ at infinity, and $(-\Delta)^sw=\nu$ in $\mathcal S'$.

**Step 1 (monotonicity inequality).** Since $\operatorname{supp}\mu_1\subset\{u_1=\varphi\}$ and
$u_2\ge\varphi$, we have $u_1-u_2=\varphi-u_2\le0$ on $\operatorname{supp}\mu_1$, hence
$\int(u_1-u_2)\,d\mu_1\le0$. Similarly $u_2-u_1\le0$ on $\operatorname{supp}\mu_2$, hence
$\int(u_1-u_2)\,d\mu_2\ge0$. Subtracting,

$$
\langle\nu,w\rangle=\int w\,d\mu_1-\int w\,d\mu_2\le0 .
\tag{6.1}
$$

**Step 2 (energy positivity).** Let $0\le\chi\in C_c^\infty(\mathbb R^n)$ with $\int\chi=1$,
set $\chi_\varepsilon(x)=\varepsilon^{-n}\chi(x/\varepsilon)$, $\nu_\varepsilon=\nu*\chi_\varepsilon$
and $w_\varepsilon=w*\chi_\varepsilon=G_s*\nu_\varepsilon$. Then
$\widehat{w_\varepsilon}=|\xi|^{-2s}\widehat{\nu_\varepsilon}$ is a function and, because $\nu_\varepsilon$ is
compactly supported and smooth (so $\widehat{\nu_\varepsilon}$ is Schwartz) and $|\xi|^{-2s}$ is
integrable near $\xi=0$ (as $2s<n$),

$$
\int_{\mathbb R^n}|\xi|^{2s}|\widehat{w_\varepsilon}(\xi)|^2\,d\xi
 =\int_{\mathbb R^n}|\xi|^{-2s}|\widehat{\nu_\varepsilon}(\xi)|^2\,d\xi<\infty .
$$

Hence $w_\varepsilon\in H^s(\mathbb R^n)$ and, by Plancherel and
$(-\Delta)^sw_\varepsilon=\nu_\varepsilon$,

$$
\langle\nu_\varepsilon,w_\varepsilon\rangle
 =\langle(-\Delta)^sw_\varepsilon,w_\varepsilon\rangle
 =\int_{\mathbb R^n}|\xi|^{2s}|\widehat{w_\varepsilon}(\xi)|^2\,d\xi\ \ge 0 .
\tag{6.2}
$$

**Step 3 (passage to the limit).** $w$ is bounded and uniformly continuous, so
$w_\varepsilon=w*\chi_\varepsilon\to w$ uniformly on $\mathbb R^n$; also
$\|\nu_\varepsilon\|_{\rm TV}\le\|\nu\|_{\rm TV}$ and $\nu_\varepsilon\to\nu$ weakly. Therefore
$\langle\nu_\varepsilon,w_\varepsilon\rangle\to\langle\nu,w\rangle$, and (6.1), (6.2) give
$\langle\nu,w\rangle=0$.

**Step 4 (equality case).** For every $R>0$, Fatou's lemma applied to the nonnegative integrands
$|\xi|^{2s}|\widehat{w_\varepsilon}|^2$ and $\widehat{w_\varepsilon}=|\xi|^{-2s}\widehat{\nu_\varepsilon}\to|\xi|^{-2s}\widehat\nu=\widehat w$ gives

$$
\int_{|\xi|\le R}|\xi|^{2s}|\widehat w(\xi)|^2\,d\xi
 \le \liminf_{\varepsilon\to0}\int_{\mathbb R^n}|\xi|^{2s}|\widehat{w_\varepsilon}(\xi)|^2\,d\xi
 =\lim_{\varepsilon\to0}\langle\nu_\varepsilon,w_\varepsilon\rangle=0 .
$$

Hence $|\xi|^{2s}\widehat w=0$ a.e. off $\{0\}$, so $\widehat w$ is supported at $\{0\}$; by (C5)
$w$ is a polynomial. Since $w$ is bounded (continuous, $w\to0$ at infinity), $w\equiv0$. Thus
$u_1=u_2$. $\square$

**Remark 6.1 (why $s=n/2$ is critical for this proof).** At $s=n/2$ the integrand
$|\xi|^{-2s}|\widehat\nu|^2=|\xi|^{-n}|\widehat\nu(\xi)|^2$ has a non-integrable singularity at
$\xi=0$ whenever $\nu(\mathbb R^n)\ne0$, so the energy (6.2) is infinite and the argument breaks
down exactly at the critical order — consistent with the no-go theorem 3.

---

## 7. Relation to the archived volume, and what is not claimed

* **$n=1$.** With $n=1$, $\frac{2s}{n}=2s$, $a=R\sqrt{1-2s}$, $J_0=\pi/\sin(\pi s)=I_0$,
  $(1-s)J_0(1-2s)=I_0D_s$ and $C=A/(I_0D_s)$: Theorems 2 and 3 reduce verbatim to Theorem 4.1 and
  Theorem 5.1 of Part III of the archive. They are included only for comparison and are **not**
  claimed as new.
* **New in this note.** (i) Theorem 1 (all $n$, all $\gamma$), in particular the ball identities
  (3.3)–(3.5); (ii) Theorem 2 for $n\ge2$ (exact contact radius $R\sqrt{1-2s/n}$, density,
  $C^1$ matching, strict exterior inequality, decay and total mass); (iii) Theorem 3 at
  $(n,s)=(2,1)$; (iv) Theorem 4 (global uniqueness in the decaying class for arbitrary contact
  sets, all $n\ge1$, $0<s<n/2$), which is the exact question left open in Part III, item 1 of
  *Open points*; it also applies in the $n\ge2$ setting of item 3.
* **Not addressed here.** Higher-order power obstacles $\varphi=A(R^2-|x|^2)_+^p$ with $p\ne1$
  (Part III, open point 2); non-decaying growth classes at $s\ge n/2$ (open point 4); critical
  $s=1/2$ with non-compact sources (open point 5); higher-order operators $s>1$. No statement of
  literature priority is made.
* **Method note.** The key new ingredient in Theorem 1 is the Fourier–Bessel plus
  Weber–Schafheitlin evaluation on balls, replacing the one-dimensional Möbius substitution of
  the archive; the identities (3.3)–(3.5) are the $n$-dimensional Sonine/Boggio identities
  requested in Part III, open point 3.

---

## 8. Verification summary (`verify.py`, `verify_output.txt`)

`verify.py` runs deterministically with `mpmath` at fixed precision (`dps = 25`) and `sympy`, and
ends with `ALL CHECKS PASSED`; 121 checks passed in about 20 seconds. It verifies:

1. **Normalizations.** $c_{n,s}\,2^{2s}\pi^{n/2}\Gamma(s)/\Gamma(\frac n2-s)=1$; the
   singular-integral constant $C_{n,s}$ against a Gaussian test function
   ($(-\Delta)^s e^{-|x|^2}(0)$ computed in Fourier and as a PV integral, $n=1,2,3$); the
   logarithmic critical kernel limit at $s=n/2$ for $n=1,2$.
2. **Classical inputs.** Gauss summation at sample parameters; the hypergeometric derivative
   formula by finite differences; the symbolic WS reduction to the known
   $\lambda=1,\mu=\nu$ case.
3. **Theorem 1.** Direct quadrature of $V_\gamma$ (with the endpoint substitutions described in
   the script) against (3.1) for $\gamma=-s$ and $\gamma=1-s$ at $n=1,2,3$ and several $s,r$
   (ratios $1.000000000000$), and against (3.2) exterior for $\gamma=1-s$; the special value at
   $x=0$ against the Beta integral; the second-moment identity (3.4); the symbolic $n=1$
   reduction to the archived moments.
4. **Theorem 2.** For $(n,s,R,A)=(1,0.30,1,1)$, $(2,0.25,1,1)$, $(2,0.45,1.3,0.7)$,
   $(3,0.40,1,1)$, $(3,0.60,1.1,2)$: interior equality to $10^{-26}$; boundary value;
   $C^1$ matching $u'(a+)=u'(a-)=-2Aa$; strictly positive exterior gap; strict convexity
   $u''>0$; positivity of all hypergeometric-series coefficients; the tail identity
   $r^{n-2s}u(re_1)\to\Theta=c_{n,s}\mu(\mathbb R^n)$ (ratio $1.000\ldots$ at $r=10^6$); the
   total-mass formula; $C R_n>0$; $0<a<R$.
5. **Theorem 3.** $c_{1,s}<0$ for $s=0.60,0.75,0.95$; the $n=2$, $s=1$ logarithmic case.
6. **Theorem 4.** The energy identity
   $\langle\nu,G_s*\nu\rangle=c_{1,s}\int|t|^{2s-1}C_\nu(t)dt=(2\pi)^{-1}\int|\xi|^{-2s}|\widehat\nu(\xi)|^2d\xi$
   for two Gaussian-difference signed measures (zero and non-zero total mass) to 12 digits, and
   positivity; the integrability dichotomy at $\xi=0$ between $2s<1$ and $2s>1$.
7. **Archive consistency.** $J_0=I_0$, $V_{1-s}=I_0[(1-s)a^2-D_sx^2]$, $a=R\sqrt{1-2s}$ at
   $n=1$.

The numerics corroborate the analytic proofs and are not used in their place.
