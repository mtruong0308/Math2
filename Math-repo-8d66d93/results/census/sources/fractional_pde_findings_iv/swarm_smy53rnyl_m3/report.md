# Uniform two-parameter boundary-layer asymptotics as $s\to\tfrac12$ for the spectral fractional Dirichlet problem on $(-1,1)$

**Member:** `m3` (swarm `smy53rnyl`), direction `d5` (target **P1**, Part I open point 2).
**Files of this directory:** `report.md` (this file, complete proof), `sources.md`, `verify.py`, `verify_output.txt`.

**Scope and status.** This report settles the open point stated in
`results/fractional_pde_findings.tex`, Part I, §“Open points”, item 2:
the precise divergence as $s\to\frac12$ of the boundary-layer constants of
the spectral fractional Dirichlet solution on $(-1,1)$, and a uniform
two-parameter expansion in $(s,x)$.  The main new results are Theorems
A--C and Corollary D below.  At $s=\frac12$ the formulas reduce to the
archived boundary expansion of Part I; that special case is **not**
claimed as new and is recalled only for consistency.  All other inputs are
listed and separated in `sources.md`.  Deterministic numerical
corroboration is in `verify.py` / `verify_output.txt`; no step of the proof
relies on numerics.  No literature-priority claim is made.

---

## 0. Results at a glance

Let $\Omega=(-1,1)$ and let $-\Delta_D$ be the Dirichlet Laplacian on
$L^2(\Omega)$.  For $0<s<1$, let $u_S^{(s)}\in D((-\Delta_D)^s)$ be the
unique solution of
$$
(-\Delta_D)^s u_S^{(s)}=1\quad\text{in }\Omega,
\qquad u_S^{(s)}(\pm1)=0,
\tag{0.1}
$$
defined by the spectral functional calculus (equivalently, by the
eigenfunction series (1.3)).  At $s=\frac12$, $(-\Delta_D)^{1/2}$ is the
operator denoted $A_S$ in archived Part I.  Put
$$
\delta:=1-|x|\in(0,1),\qquad \alpha:=\frac{\pi\delta}{2},
\qquad s\in(0,1).
\tag{0.2}
$$

Define, for $s\in(0,1)\setminus\{\frac12\}$,
$$
C_{\mathrm{pow}}(s):=\frac{1}{\cos(\pi s)\,\Gamma(1+2s)},\qquad
B_0(s):=2\left(\frac{2}{\pi}\right)^{2s}\zeta(2s)\left(1-2^{-2s}\right),
\tag{0.3}
$$
and
$$
E_3(s):=-\frac{\pi^2}{12}\left(\frac{2}{\pi}\right)^{2s}
 \zeta(2s-2)\left(1-2^{2-2s}\right).
\tag{0.4}
$$
Also put
$$
c(s):=\frac{\pi}{4\cos(\pi s)\,\Gamma(1+2s)},\qquad
d(s):=\left(1-2^{-2s}\right)\zeta(2s),\qquad
e(s):=-\frac16\zeta(2s-2)\left(1-2^{2-2s}\right).
\tag{0.5}
$$
For $\varepsilon:=2s-1$ and $L\in\mathbb R$ define the crossover profile
$$
\Phi(\varepsilon,L):=c\!\left(\frac12+\frac\varepsilon2\right)e^{-\varepsilon L}
  +d\!\left(\frac12+\frac\varepsilon2\right)
  \quad\text{when }\varepsilon\ne0,
\tag{0.6}
$$
with the value at $\varepsilon=0$ supplied in Theorem B below.

**Theorem A (all-order boundary expansion, $s\ne\frac12$).**  For every
$s\in(0,1)\setminus\{\frac12\}$ and every $\delta\in(0,2)$,
$$
u_S^{(s)}(1-\delta)
 =C_{\mathrm{pow}}(s)\,\delta^{2s}+B_0(s)\,\delta+E_3(s)\,\delta^3
  +R_5^{(u)}(s,\delta),
\tag{0.7}
$$
where the remainder is given by the absolutely convergent series
$$
R_5^{(u)}(s,\delta)=\frac4\pi\left(\frac2\pi\right)^{2s}
 \sum_{j=2}^{\infty}(-1)^j\zeta(2s-2j)\left(1-2^{2j-2s}\right)
 \frac{(\pi\delta/2)^{2j+1}}{(2j+1)!}.
\tag{0.8}
$$
For $s<\frac12$, $C_{\mathrm{pow}}(s)>0$ is the leading coefficient of
$\delta^{2s}$; for $s>\frac12$, $B_0(s)>0$ is the leading coefficient of
$\delta$.  At fixed $s$ such that the series is taken at small $\delta$,
(0.7) is the boundary expansion of $u_S^{(s)}$ through order $\delta^3$.

**Theorem B (uniform two-parameter expansion as $s\to\frac12$).**  For
every $s\in[\frac14,\frac34]$ (including $s=\frac12$) and every
$\delta\in(0,\frac12]$, setting
$$
\varepsilon:=2s-1,\qquad \alpha:=\frac{\pi\delta}{2},\qquad
L:=\log\frac1\alpha,
\tag{0.9}
$$
we have
$$
u_S^{(s)}(1-\delta)
 =\frac4\pi\left(\frac2\pi\right)^{1+\varepsilon}
 \left[\alpha\,\Phi(\varepsilon,L)+e(s)\alpha^3\right]+E,
\qquad |E|\le\frac{\alpha^5}{40}.
\tag{0.10}
$$
Here $\Phi$ extends from (0.6) to a real-analytic function of
$(\varepsilon,L)\in(-\frac12,\frac12)\times\mathbb R$ by the removable
singularity at $\varepsilon=0$, and
$$
\Phi(0,L)=\frac L2+\frac{1+\log 2}{2}.
\tag{0.11}
$$
Equivalently, for the odd sine sum
$S_s(\alpha)=\sum_{m\ge0}\sin((2m+1)\alpha)/(2m+1)^{1+2s}$,
$$
S_s(\alpha)=\alpha\,\Phi(\varepsilon,L)+e(s)\alpha^3+R_5(s,\alpha),
\qquad |R_5(s,\alpha)|\le\frac{\alpha^5}{50}.
\tag{0.12}
$$
In particular, (0.10) is valid across $s=\frac12$ with a uniform
$O(\alpha^5)$ error, and at $s=\frac12$ it reproduces the archived
expansion
$$
u_S^{(1/2)}(1-\delta)
 =\frac{2\delta}{\pi}\left(\log\frac{4}{\pi\delta}+1\right)
 -\frac{\pi}{72}\delta^3-\frac{7\pi^3}{57600}\delta^5+O(\delta^7).
\tag{0.13}
$$

**Theorem C (exact blow-up and crossover law).**  Let
$\gamma=-\Gamma'(1)=\lim_{n\to\infty}(\sum_{k=1}^n k^{-1}-\log n)$
be Euler's constant.  As $s\to\frac12$,
$$
C_{\mathrm{pow}}(s)
 =-\frac{1}{\pi(s-\frac12)}+\frac{2(1-\gamma)}{\pi}
  +O\!\left(s-\frac12\right),
\tag{0.14}
$$
$$
B_0(s)
 =\frac{1}{\pi(s-\frac12)}
  +\frac{2}{\pi}\left(\gamma+\log\frac4\pi\right)
  +O\!\left(s-\frac12\right).
\tag{0.15}
$$
Thus:
* for $s<\frac12$, the leading $\delta^{2s}$-coefficient satisfies
  $C_{\mathrm{pow}}(s)=\frac{1}{\pi(\frac12-s)}+O(1)\to+\infty$;
* for $s>\frac12$, the leading $\delta$-coefficient satisfies
  $B_0(s)=\frac{1}{\pi(s-\frac12)}+O(1)\to+\infty$;
* at $s=\frac12$, the two simple poles cancel and generate the finite
  logarithmic coefficient $\frac2\pi$ of $\delta\log(1/\delta)$ in
  (0.13); more precisely, with $\tau:=s-\frac12$ and
  $\ell:=\log(1/\delta)$,
  $$
  C_{\mathrm{pow}}(s)\delta^{2s}+B_0(s)\delta
   =\frac{\delta}{\pi\tau}\left(1-e^{-2\tau\ell}\right)
    +O(\delta^{2s}+\delta)
  \qquad (|\tau|\le\tfrac14,\ 0<\delta<1).
  \tag{0.16}
  $$
  If in addition $2\tau\ell$ remains bounded, then
  $\delta^{2s}=\delta e^{-2\tau\ell}=O(\delta)$ and the error is
  $O(\delta)$.
* **(crossover profile)**  Define
  $$
  \Psi(z):=\begin{cases}\dfrac{1-e^{-z}}{z},&z\ne0,\\[1mm] 1,&z=0.\end{cases}
  \tag{0.17}
  $$
  If $s\to\frac12$ and $\delta\downarrow0$ while
  $z:=2(s-\frac12)\log(1/\delta)$ remains bounded, then
  $$
  \frac{u_S^{(s)}(1-\delta)}
       {\frac{2\delta}{\pi}\log(1/\delta)}
   \longrightarrow \Psi(z_*),
  \tag{0.18}
  $$
  where $z_*\in\mathbb R$ is the limit of $z$ along the chosen subsequence.  For $z_*=0$
  this is the critical $\delta\log(1/\delta)$ regime; for $z_*\to+\infty$
  it gives the $s>\frac12$ linear regime; for $z_*\to-\infty$ it gives
  the $s<\frac12$ power regime.

**Corollary D (interior uniformity and all-$x$ control).**  On the
interior rectangle $(s,x)\in[\frac14,\frac34]\times[-\frac12,\frac12]$,
the spectral series (1.3) converges absolutely and locally uniformly and
$u_S^{(s)}(x)$ is jointly real-analytic in $(s,x)$; moreover
$$
|u_S^{(s)}(x)|\le 4.
\tag{0.19}
$$
Together with Theorem B on $\delta=1-|x|\le\frac12$ and the symmetry
$u_S^{(s)}(-x)=u_S^{(s)}(x)$ (from the cosine form of (1.3)), this gives a uniform
two-parameter description on the whole open interval $(-1,1)$.

---

## 1. Exact spectral solution and boundary reduction

The Dirichlet Laplacian on $(-1,1)$ has the orthonormal eigenpairs
$$
\lambda_n=\left(\frac{n\pi}{2}\right)^2,\qquad
\varphi_n(x)=\sin\frac{n\pi(x+1)}{2},\qquad n=1,2,\dots,
\tag{1.1}
$$
with $\lambda_n$ the eigenvalue of $-\Delta_D$.  Hence the operator
$(-\Delta_D)^s$ has eigenvalue $\lambda_n^s=(n\pi/2)^{2s}$ and
eigenfunction $\varphi_n$.  Expand $1$ in the basis:
$$
b_n=\int_{-1}^{1}\varphi_n(x)\,dx
 =\int_0^2\sin\frac{n\pi y}{2}\,dy
 =\begin{cases}\dfrac4{n\pi},&n\ \text{odd},\\[1mm] 0,&n\ \text{even}.\end{cases}
\tag{1.2}
$$
Therefore the unique solution of (0.1) is
$$
u_S^{(s)}(x)
 =\sum_{\substack{n\ge1\\ n\ {\rm odd}}}\frac{b_n}{\lambda_n^s}\,\varphi_n(x)
 =\frac4\pi\left(\frac2\pi\right)^{2s}
  \sum_{m=0}^{\infty}
  \frac{\sin\!\left(\frac{(2m+1)\pi(x+1)}2\right)}{(2m+1)^{1+2s}}.
\tag{1.3}
$$
The series converges absolutely and uniformly on $[-1,1]$ for every
$s>0$.  Writing the odd sine in its cosine form
$\sin((2m+1)\pi(x+1)/2)=(-1)^m\cos((2m+1)\pi x/2)$ shows that
$u_S^{(s)}(-x)=u_S^{(s)}(x)$.  It also shows that for $x=1-\delta$
($0<\delta<2$) and $\alpha=\pi\delta/2\in(0,\pi)$,
$$
\sin\frac{(2m+1)\pi(x+1)}2=\sin((2m+1)(\pi-\alpha))
 =\sin((2m+1)\alpha),
$$
because $\cos((2m+1)\pi)=-1$.  Thus
$$
u_S^{(s)}(1-\delta)=\frac4\pi\left(\frac2\pi\right)^{2s}S_s(\alpha),
\qquad
S_s(\alpha):=\sum_{m=0}^{\infty}
 \frac{\sin((2m+1)\alpha)}{(2m+1)^{1+2s}}.
\tag{1.4}
$$
Equivalently, for general $x\in(-1,1)$ and $\theta=\pi(x+1)/2\in(0,\pi)$,
$$
u_S^{(s)}(x)=\frac4\pi\left(\frac2\pi\right)^{2s}
 \operatorname{Im}\!\left[
 \operatorname{Li}_{1+2s}(e^{i\theta})
 -2^{-(1+2s)}\operatorname{Li}_{1+2s}(e^{2i\theta})\right],
\tag{1.5}
$$
where $\operatorname{Li}_p(z)=\sum_{n\ge1}z^n/n^p$ is the polylogarithm.
This exact representation is used in the proof below and in `verify.py`.

---

## 2. Classical expansion and proof of Theorem A

We use Jonquière's classical expansion of the polylogarithm near $z=1$
(DLMF 25.12.12): for $p\in\mathbb C\setminus\{1,2,3,\dots\}$ and
$|\log z|<2\pi$,
$$
\operatorname{Li}_p(z)
 =\Gamma(1-p)\left(\log\frac1z\right)^{p-1}
  +\sum_{k=0}^{\infty}\zeta(p-k)\frac{(\log z)^k}{k!}.
\tag{2.1}
$$
For $z=e^{i\alpha}$ with $0<\alpha<2\pi$ and the principal branches,
$\log z=i\alpha$ and $\log(1/z)=-i\alpha$.

Take $p=1+2s\in(1,3)$ with $s\ne\frac12$ (so $p\ne2$ and $p\notin\{1,3\}$).
From (1.4),
$$
S_s(\alpha)=\operatorname{Im}\!\left[
 \operatorname{Li}_p(e^{i\alpha})
 -2^{-p}\operatorname{Li}_p(e^{2i\alpha})\right],
\qquad 0<\alpha<\pi<2\pi.
\tag{2.2}
$$
Applying (2.1) to the two terms gives
$$
\begin{aligned}
\operatorname{Li}_p(e^{i\alpha})
 &=\Gamma(1-p)(-i\alpha)^{p-1}
   +\sum_{k=0}^{\infty}\zeta(p-k)\frac{(i\alpha)^k}{k!},\\
2^{-p}\operatorname{Li}_p(e^{2i\alpha})
 &=2^{-p}\Gamma(1-p)(-2i\alpha)^{p-1}
   +\sum_{k=0}^{\infty}2^{-p}\zeta(p-k)\frac{(2i\alpha)^k}{k!}.
\end{aligned}
$$
Since $2^{-p}2^{p-1}=\frac12$, the singular terms combine to
$$
\frac12\Gamma(1-p)(-i\alpha)^{p-1}
 =\frac12\Gamma(-2s)\alpha^{2s}e^{-i\pi s}.
$$
Its imaginary part is $-\frac12\Gamma(-2s)\sin(\pi s)\alpha^{2s}$.
By the reflection formula
$\Gamma(-2s)\Gamma(1+2s)=-\pi/(2\sin(\pi s)\cos(\pi s))$, this equals
$c(s)\alpha^{2s}$ with
$$
c(s)=\frac{\pi}{4\cos(\pi s)\Gamma(1+2s)}.
\tag{2.3}
$$
For the analytic part, the coefficient of $(i\alpha)^k$ is
$\zeta(p-k)(1-2^{k-p})(i\alpha)^k/k!$.  Since
$p-k=1+2s-k$, the imaginary parts of $i^k$ vanish for even $k$ and equal
$(-1)^j$ for $k=2j+1$.  With $k=2j+1$,
$$
p-k=2s-2j,\qquad k-p=2j-2s,
$$
so
$$
S_s(\alpha)
 =c(s)\alpha^{2s}
 +\sum_{j=0}^{\infty}(-1)^j\zeta(2s-2j)\left(1-2^{2j-2s}\right)
   \frac{\alpha^{2j+1}}{(2j+1)!}.
\tag{2.4}
$$
(The series converges absolutely for $|\alpha|<2\pi$ by the standard
growth estimate for $\zeta$ at large negative arguments, or directly
because it is the difference of the two convergent series in (2.1).)

Separating $j=0$, $j=1$, and $j\ge2$ in (2.4), using
$c(s)(\pi/2)^{2s}$ etc., and multiplying by
$\frac4\pi(\frac2\pi)^{2s}$ yields
$$
u_S^{(s)}(1-\delta)
 =C_{\mathrm{pow}}(s)\delta^{2s}+B_0(s)\delta+E_3(s)\delta^3
  +R_5^{(u)}(s,\delta),
\tag{2.5}
$$
with
$$
\begin{aligned}
C_{\mathrm{pow}}(s)
 &=\frac4\pi\left(\frac2\pi\right)^{2s}c(s)\left(\frac\pi2\right)^{2s}
  =\frac4\pi c(s)=\frac{1}{\cos(\pi s)\Gamma(1+2s)},\\
B_0(s)
 &=\frac4\pi\left(\frac2\pi\right)^{2s}d(s)\frac\pi2
  =2\left(\frac2\pi\right)^{2s}\zeta(2s)(1-2^{-2s}),\\
E_3(s)
 &=\frac4\pi\left(\frac2\pi\right)^{2s}e(s)\left(\frac\pi2\right)^3
  =-\frac{\pi^2}{12}\left(\frac2\pi\right)^{2s}
    \zeta(2s-2)(1-2^{2-2s}),
\end{aligned}
$$
and with $R_5^{(u)}$ exactly as in (0.8).  This proves Theorem A.
Notice the signs for the regimes:
* if $0<s<\frac12$, then $\cos(\pi s)>0$, so $C_{\mathrm{pow}}(s)>0$
  and $2s<1$ makes $C_{\mathrm{pow}}(s)\delta^{2s}$ the leading term;
* if $\frac12<s<1$, then $2s>1$, and $B_0(s)>0$ because
  $\zeta(2s)>0$ and $1-2^{-2s}>0$, so $B_0(s)\delta$ is the leading term.

**Remark 2.1 (consistency with archived Part I).**  In the limit
$s\to\frac12$, the two formulas (0.14)--(0.15) below give
$$
C_{\mathrm{pow}}(s)\delta^{2s}+B_0(s)\delta
 =\frac{\delta}{\pi(s-\frac12)}\left(1-e^{-2(s-\frac12)\log(1/\delta)}\right)
  +O(\delta)
 \xrightarrow{s\to1/2}\frac{2\delta}{\pi}\log\frac1\delta,
$$
and the cubic coefficient tends to $E_3(\frac12)=-\pi/72$.  The
$\delta^5$-term in (0.13) is the $j=2$ term of (0.8):
$(-1)^2\zeta(-3)(1-2^3)/5!=-7/14400$ in $S$, which after multiplying
by $\frac4\pi(\frac2\pi)$ and $(\pi\delta/2)^5$ gives
$-7\pi^3\delta^5/57600$.  Thus (0.13) is recovered; this is the archived
Part I result and is not claimed as new.

---

## 3. Uniform two-parameter expansion: proof of Theorem B

Let $s\in[\frac14,\frac34]$, $\delta\in(0,\frac12]$, so
$\alpha=\pi\delta/2\in(0,\pi/4]$, and write
$$
\varepsilon:=2s-1,\qquad L:=\log\frac1\alpha\ge\log\frac4\pi>0.
\tag{3.1}
$$
For $s\ne\frac12$, (0.6) is simply the first two terms of (2.4):
$$
c(s)\alpha^{2s}+d(s)\alpha
 =\alpha\left[c(s)e^{-\varepsilon L}+d(s)\right]
 =\alpha\,\Phi(\varepsilon,L).
\tag{3.2}
$$
We show that the right-hand side extends analytically across
$\varepsilon=0$.  First, with $s=\frac12+\frac\varepsilon2$,
$$
c(s)=\frac{\pi}{4\cos(\pi s)\Gamma(1+2s)}
 =\frac{\pi}{4\left(-\sin(\pi\varepsilon/2)\right)\Gamma(2+\varepsilon)}
 =-\frac{\pi}{4\sin(\pi\varepsilon/2)\Gamma(2+\varepsilon)}.
\tag{3.3}
$$
Using $\sin(\pi\varepsilon/2)=\frac{\pi\varepsilon}{2}+O(\varepsilon^3)$
and $\Gamma(2+\varepsilon)=1+(1-\gamma)\varepsilon+O(\varepsilon^2)$
(where $\Gamma'(2)=\Gamma(2)\psi(2)=1-\gamma$), we get
$$
c\!\left(\frac12+\frac\varepsilon2\right)
 =-\frac{1}{2\varepsilon}+\frac{1-\gamma}{2}+O(\varepsilon).
\tag{3.4}
$$
Similarly
$$
\begin{aligned}
d\!\left(\frac12+\frac\varepsilon2\right)
 &=\left(1-2^{-1-\varepsilon}\right)\zeta(1+\varepsilon)\\
 &=\left(\frac12+\frac{\log2}{2}\varepsilon+O(\varepsilon^2)\right)
   \left(\frac1\varepsilon+\gamma+O(\varepsilon)\right)\\
 &=\frac{1}{2\varepsilon}+\frac{\gamma+\log2}{2}+O(\varepsilon),
\end{aligned}
\tag{3.5}
$$
where $\zeta(1+\varepsilon)=\frac1\varepsilon+\gamma+O(\varepsilon)$
is the classical Laurent expansion of the Riemann zeta function at $1$.
Now write
$$
\Phi(\varepsilon,L)
 =c\!\left(\frac12+\frac\varepsilon2\right)\left(e^{-\varepsilon L}-1\right)
  +\left[c\!\left(\frac12+\frac\varepsilon2\right)
        +d\!\left(\frac12+\frac\varepsilon2\right)\right].
\tag{3.6}
$$
The first product has a removable singularity at $\varepsilon=0$ since
$e^{-\varepsilon L}-1=-\varepsilon L+O(\varepsilon^2)$; using (3.4) its
value at $\varepsilon=0$ is
$$
\left(-\frac{1}{2\varepsilon}+O(1)\right)(-\varepsilon L+O(\varepsilon^2))
 \longrightarrow \frac L2.
$$
In the bracket of (3.6), the poles $\mp\frac{1}{2\varepsilon}$ cancel by
(3.4)--(3.5); the finite limit is
$$
\frac{1-\gamma}{2}+\frac{\gamma+\log2}{2}=\frac{1+\log2}{2}.
$$
Hence $\Phi$ extends to a real-analytic function near $\varepsilon=0$
for every $L$, with value (0.11).  (Indeed (3.6) exhibits the extension
explicitly; the only possible singularity of $c$ near $0$ is at
$\varepsilon=0$, and both pieces are analytic there.)

It remains to bound the tail in (2.4).  Define, for
$s\in[\frac14,\frac34]$ (including $s=\frac12$),
$$
R_5(s,\alpha):=\sum_{j=2}^{\infty}(-1)^j\zeta(2s-2j)
 \left(1-2^{2j-2s}\right)\frac{\alpha^{2j+1}}{(2j+1)!}.
\tag{3.7}
$$
This series converges absolutely for $|\alpha|<2\pi$ and defines a
continuous function of $s\in[\frac14,\frac34]$: for $j\ge2$ the argument
$2s-2j\le\frac32-4<0$ never hits the pole $1$, and for $s=\frac12$ all
arguments are negative odd integers where $\zeta$ is finite.

**Lemma 3.1.** For $s\in[\frac14,\frac34]$, $j\ge1$ and $\alpha\in(0,\pi/4]$,
$$
\left|\zeta(2s-2j)\left(1-2^{2j-2s}\right)\right|
 \le \frac{3(2j)!}{\pi^{2j-2s+1}},
\tag{3.8}
$$
and consequently
$$
\left|R_{\ge1}(s,\alpha)\right|
 :=\left|\sum_{j=1}^{\infty}(-1)^j\zeta(2s-2j)
   \left(1-2^{2j-2s}\right)\frac{\alpha^{2j+1}}{(2j+1)!}\right|
 \le\frac{16}{15\pi^{3/2}}\alpha^3
 \le\frac{\alpha^3}{4},
\tag{3.9}
$$
$$
\left|R_5(s,\alpha)\right|
 \le\frac{16}{25\pi^{7/2}}\alpha^5
 \le\frac{\alpha^5}{50}.
\tag{3.10}
$$

*Proof.*  Put $a_j:=2j-2s>0$ for $j\ge1$; since
$s\in[\frac14,\frac34]$, $a_j\ge 2-\frac32=\frac12$.  The functional
equation for $\zeta$ gives, for $a>0$,
$$
\zeta(-a)=2(2\pi)^{-(a+1)}\cos\frac{\pi(a+1)}2\,\Gamma(a+1)\zeta(a+1).
\tag{3.11}
$$
Therefore
$$
|\zeta(-a_j)|\le 2(2\pi)^{-(a_j+1)}\Gamma(a_j+1)\zeta(a_j+1).
$$
Here $a_j+1=2j-2s+1\in[2j-\frac12,2j+\frac12]$, so
$a_j+1\ge\frac32$, hence $\zeta(a_j+1)\le\zeta(\frac32)<3$
(using $\zeta(\frac32)\le1+\int_1^\infty t^{-3/2}dt=3$).  Also
$\Gamma$ is increasing on $[1.5,\infty)$ and $a_j+1\le2j+1$, so
$\Gamma(a_j+1)\le\Gamma(2j+1)=(2j)!$.  Finally,
$|1-2^{a_j}|\le2^{a_j}$ because $a_j\ge\frac12>0$.  Thus
$$
\begin{aligned}
|\zeta(-a_j)(1-2^{a_j})|
 &\le 2(2\pi)^{-(a_j+1)}\cdot(2j)!\cdot3\cdot2^{a_j}\\
 &=\frac{3(2j)!}{\pi^{a_j+1}}
 =\frac{3(2j)!}{\pi^{2j-2s+1}},
\end{aligned}
$$
which is (3.8).  For $\alpha\le\pi/4$ and $s\le3/4$,
$\pi^{-(2j-2s+1)}=\pi^{2s-1}\pi^{-2j}\le\pi^{1/2}\pi^{-2j}$.
Hence the $j$-th term of $R_{\ge1}$ is bounded by
$$
3\sqrt\pi\,\alpha^{2j+1}\frac{(2j)!}{(2j+1)!\pi^{2j}}
 =\frac{3\sqrt\pi\,\alpha}{2j+1}\left(\frac{\alpha}{\pi}\right)^{2j}.
\tag{3.12}
$$
Using $2j+1\ge3$ and $\alpha/\pi\le1/4$,
$$
\sum_{j=1}^{\infty}\left(\frac{\alpha}{\pi}\right)^{2j}\frac{1}{2j+1}
 \le\left(\frac{\alpha}{\pi}\right)^2\frac13
   \sum_{j=1}^{\infty}16^{-(j-1)}
 =\left(\frac{\alpha}{\pi}\right)^2\frac{16}{45}.
$$
Therefore
$$
|R_{\ge1}|\le 3\sqrt\pi\,\alpha\cdot
 \left(\frac{\alpha}{\pi}\right)^2\frac{16}{45}
 =\frac{16}{15\pi^{3/2}}\alpha^3.
$$
Similarly, for $j\ge2$, $2j+1\ge5$ and
$$
\sum_{j=2}^{\infty}\left(\frac{\alpha}{\pi}\right)^{2j}\frac{1}{2j+1}
 \le\left(\frac{\alpha}{\pi}\right)^4\frac15
   \sum_{j=2}^{\infty}16^{-(j-2)}
 =\left(\frac{\alpha}{\pi}\right)^4\frac{16}{75},
$$
so
$$
|R_5|\le3\sqrt\pi\,\alpha\,
 \left(\frac{\alpha}{\pi}\right)^4\frac{16}{75}
 =\frac{16}{25\pi^{7/2}}\alpha^5.
$$
The numerical inequalities $16/(15\pi^{3/2})<1/4$ and
$16/(25\pi^{7/2})<1/50$ follow from $\pi>3$ (indeed
$15\pi^{3/2}>15\cdot3\sqrt3>64$ and
$25\pi^{7/2}>25\cdot27\sqrt3>800$).  This proves Lemma 3.1. $\square$

We can now finish Theorem B.  For $s\ne\frac12$, (2.4) together with
(3.2), $j=1$ giving $e(s)\alpha^3$ and (3.7) gives
$$
S_s(\alpha)=\alpha\,\Phi(\varepsilon,L)+e(s)\alpha^3+R_5(s,\alpha).
\tag{3.13}
$$
Every term on the right extends continuously to $s=\frac12$:
$\Phi$ by (3.6),
$e(s)=-\frac16\zeta(2s-2)(1-2^{2-2s})$ by the value
$$
e\!\left(\frac12\right)
 =-\frac16\zeta(-1)(1-2)=-\frac16\left(-\frac1{12}\right)(-1)
 =-\frac1{72},
\tag{3.14}
$$
and $R_5(s,\alpha)$ by (3.7).  The left-hand side $S_s(\alpha)$ is
continuous in $s$ on $[\frac14,\frac34]$ because its defining series
converges uniformly there.  Hence (3.13) holds also at $s=\frac12$.
Using (1.4) we obtain (0.10) with
$E=\frac4\pi(\frac2\pi)^{1+\varepsilon}R_5(s,\alpha)$.  Finally, for
$|\varepsilon|\le\frac12$,
$$
\frac4\pi\left(\frac2\pi\right)^{1+\varepsilon}
 \le\frac4\pi\sqrt{\frac2\pi}<\frac54
$$
(using $\pi>3$), so by (3.10)
$$
|E|\le\frac54\cdot\frac{\alpha^5}{50}=\frac{\alpha^5}{40}.
$$
This proves (0.10) and (0.12), and completes the proof of Theorem B.
$\square$

**Check at $s=\frac12$ (archived expansion).**  At $\varepsilon=0$,
(0.10) gives, using (0.11) and (3.14),
$$
\begin{aligned}
&\frac8{\pi^2}\left[\alpha\left(\frac L2+\frac{1+\log2}{2}\right)
 -\frac{\alpha^3}{72}\right]+E\\
&\qquad=\frac{2\delta}{\pi}\left[\log\frac{2}{\pi\delta}+1+\log2\right]
 -\frac{\pi}{72}\delta^3+E\\
&\qquad=\frac{2\delta}{\pi}\left(\log\frac{4}{\pi\delta}+1\right)
 -\frac{\pi}{72}\delta^3+E,
\end{aligned}
$$
where $E=O(\alpha^5)$; the $j=2$ term in $R_5(1/2,\alpha)$ is
$-\frac{7}{14400}\alpha^5$, which gives
$-\frac{7\pi^3}{57600}\delta^5$ and matches (0.13).

---

## 4. Blow-up constants and crossover law: proof of Theorem C

### 4.1 Laurent expansions

Write $\tau:=s-\frac12$.  From (3.4) with $\varepsilon=2\tau$ and
$\cos(\pi s)=-\sin(\pi\tau)$ we obtain
$$
c(s)=-\frac{1}{2\varepsilon}+\frac{1-\gamma}{2}+O(\varepsilon)
 =-\frac{1}{4\tau}+\frac{1-\gamma}{2}+O(\tau).
\tag{4.1}
$$
Since $C_{\mathrm{pow}}(s)=\frac4\pi c(s)$,
$$
C_{\mathrm{pow}}(s)
 =-\frac{1}{\pi\tau}+\frac{2(1-\gamma)}{\pi}+O(\tau),
\tag{4.2}
$$
which is (0.14).  Similarly, from (3.5) with $\varepsilon=2\tau$,
$$
d(s)=\frac{1}{4\tau}+\frac{\gamma+\log2}{2}+O(\tau).
\tag{4.3}
$$
Now
$$
B_0(s)=2\left(\frac2\pi\right)^{2s}d(s)
 =2\left(\frac2\pi\right)^{1+2\tau}d(s)
 =\frac4\pi\left(\frac2\pi\right)^{2\tau}d(s).
\tag{4.4}
$$
Using $(2/\pi)^{2\tau}=1+2\tau\log(2/\pi)+O(\tau^2)$ and (4.3),
$$
\begin{aligned}
B_0(s)
 &=\frac4\pi\left[
   \frac{1}{4\tau}+\frac{\gamma+\log2}{2}
   +\frac{\log(2/\pi)}{2}+O(\tau)\right]\\
 &=\frac{1}{\pi\tau}
   +\frac{2}{\pi}\left(\gamma+\log2+\log\frac2\pi\right)+O(\tau)\\
 &=\frac{1}{\pi\tau}
   +\frac{2}{\pi}\left(\gamma+\log\frac4\pi\right)+O(\tau),
\end{aligned}
\tag{4.5}
$$
proving (0.15).  For $\tau<0$, (4.2) gives
$C_{\mathrm{pow}}(s)=\frac{1}{\pi(\frac12-s)}+O(1)\to+\infty$
(the leading $\delta^{2s}$-coefficient), while (4.5) gives
$B_0(s)=\frac{1}{\pi(s-\frac12)}+O(1)$ for $\tau>0$
(the leading $\delta$-coefficient).  At $\tau\to0$ the two poles in
(4.2) and (4.5) have opposite residues and cancel.

For (0.16), write $s=\frac12+\tau$ and $\ell=\log(1/\delta)$.  Then
$\delta^{2s}=\delta^{1+2\tau}=\delta e^{-2\tau\ell}$ and by
(4.2), (4.5),
$$
\begin{aligned}
C_{\mathrm{pow}}(s)\delta^{2s}+B_0(s)\delta
 &=\left(-\frac{1}{\pi\tau}+O(1)\right)\delta e^{-2\tau\ell}
   +\left(\frac{1}{\pi\tau}+O(1)\right)\delta\\
 &=\frac{\delta}{\pi\tau}\left(1-e^{-2\tau\ell}\right)
   +O(\delta^{2s}+\delta),
\end{aligned}
\tag{4.6}
$$
uniformly for $|\tau|\le\frac14$ and $0<\delta<1$ (here
$\delta e^{-2\tau\ell}=\delta^{2s}$).  If $2\tau\ell$ remains
bounded, then $\delta^{2s}=O(\delta)$ and the error is $O(\delta)$.
Letting $\tau\to0$ with $\ell$ fixed gives
$(2\delta/\pi)\ell+O(\delta)$, i.e. the leading critical term; at
$\tau=0$ (0.6) gives the same via (0.11).

### 4.2 Crossover law

Let $s\to\frac12$, $\delta\downarrow0$ and assume
$z=2\tau\ell$ stays in a compact set.  Since $\delta^{2s}=\delta e^{-z}$
and $\ell\to\infty$ as $\delta\downarrow0$, from (4.2), (4.5) we
have uniformly for bounded $z$,
$$
C_{\mathrm{pow}}(s)\delta^{2s}+B_0(s)\delta
 =\frac{\delta}{\pi\tau}\left(1-e^{-z}\right)+O(\delta).
\tag{4.7}
$$
The $E_3(s)\delta^3$ and $R_5^{(u)}$ terms are $O(\delta^3)$
uniformly in $s\in[\frac14,\frac34]$, hence negligible compared with
$\delta\ell$ as $\delta\downarrow0$.  Therefore
$$
\frac{u_S^{(s)}(1-\delta)}
     {\frac{2\delta}{\pi}\ell}
 =\frac{\frac{\delta}{\pi\tau}(1-e^{-z})+O(\delta)}
        {\frac{2\delta}{\pi}\ell}
 =\frac{1-e^{-z}}{2\tau\ell}+O\!\left(\frac1\ell\right)
 =\Psi(z)+O\!\left(\frac1\ell\right),
\tag{4.8}
$$
because $2\tau\ell=z$.  This proves (0.18); if $\tau=0$ then $z=0$
and the same conclusion follows directly from (0.13) with
$\Psi(0)=1$. $\square$

---

## 5. Interior uniformity and all-$x$ control: Corollary D

For $(s,x)\in[\frac14,\frac34]\times[-\frac12,\frac12]$, the series
(1.3) is dominated by
$$
\sum_{m=0}^{\infty}(2m+1)^{-1-2s}\le\sum_{m=0}^{\infty}(2m+1)^{-3/2}
 \le\sum_{n=1}^{\infty}n^{-3/2}\le1+\int_1^\infty t^{-3/2}\,dt=3.
$$
Also $\frac4\pi(\frac2\pi)^{2s}\le\frac4\pi\sqrt{\frac2\pi}<\frac43$
for $s\ge\frac14$ and $\pi>3$.  Hence $|u_S^{(s)}(x)|\le4$, proving
(0.19).  The dominance by $\sum n^{-3/2}$ is uniform in
$(s,x)\in[\frac14,\frac34]\times[-1,1]$, and each summand is entire in
$x$ and holomorphic in $s$; hence the sum is jointly real-analytic on
the interior rectangle.  Combining this with Theorem B for
$1-|x|\le\frac12$ and the symmetry $u(-x)=u(x)$ gives the asserted
all-$x$ uniform two-parameter description. $\square$

---

## 6. Comparison remark (classical, not used in the proof)

For the **integral** (restricted) fractional Laplacian on $(-1,1)$,
Dyda's classical ball formula gives the explicit torsion function
$$
u_I^{(s)}(x)=\frac{\sqrt\pi}{2^{2s}\Gamma(1+s)\Gamma(s+\frac12)}
 (1-x^2)^s,\qquad |x|<1,
\tag{6.1}
$$
which solves $(-\Delta)^s u=1$ with zero exterior data.  Its boundary
coefficient in
$u_I^{(s)}(1-\delta)=K_I(s)\delta^s(1-\frac{s}{2}\delta+O(\delta^2))$
is
$$
K_I(s)=\frac{\sqrt\pi}{2^s\Gamma(1+s)\Gamma(s+\frac12)},
\tag{6.2}
$$
which is real-analytic near $s=\frac12$ with
$K_I(\frac12)=\sqrt2$; at $s=\frac12$ (6.1) is the archived
$u_I=\sqrt{1-x^2}$.  Thus the blow-up of $C_{\mathrm{pow}}$ and $B_0$
in Theorem C is specific to the **spectral** fractional Dirichlet
problem and does not occur for the integral one.  Formula (6.1)-(6.2)
is not needed for the proofs above.

---

## 7. What is settled and what is not

* **Settled:** Part I, open point 2 is answered by Theorems A--C:
  the exact all-$s$ boundary expansion, the uniform two-parameter
  expansion across $s=\frac12$, the precise Laurent blow-up
  $C_{\mathrm{pow}}(s)\sim-1/[\pi(s-\frac12)]$,
  $B_0(s)\sim+1/[\pi(s-\frac12)]$ (so in the two regimes the leading
  coefficients diverge like $\pm1/[\pi|s-\frac12|]$), the critical
  $\delta\log(1/\delta)$ coefficient $2/\pi$, and the crossover
  profile $\Psi$.
* **Not new / not re-proved:** the $s=\frac12$ Green kernel,
  $u_S<u_I$, the monotonicity of $u_S/u_I$, the Sobolev thresholds
  $1$ and $3/2$, and the archived critical expansion (0.13) (recalled
  for consistency only).
* **Not addressed here:** higher dimensions/balls (Part I open point 3),
  and forcing in $H^{-1/2}$ or weighted Besov spaces (Part I open
  point 5).

---

## 8. Numerical verification

`verify.py` uses deterministic fixed-point `mpmath` arithmetic
(no randomness) to corroborate: the polylogarithm identity (1.5) against
direct sine sums; the exact coefficient formulas (0.3)--(0.5); the
remainder bounds (3.9)--(3.10) on a fixed grid in $s$ and $\alpha$;
the analytic continuation identity (3.6) and the value (0.11); the
archived critical expansion (0.13); the Laurent asymptotics (4.2),
(4.5); the crossover law (0.18); and the interior bound (0.19).
The saved output is in `verify_output.txt` and ends with
`ALL CHECKS PASSED`.  Numerical checks corroborate, and do not replace,
the analytic proof.
