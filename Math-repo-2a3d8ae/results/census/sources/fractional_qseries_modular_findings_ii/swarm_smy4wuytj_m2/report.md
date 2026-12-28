# Higher-dimensional fractional torus kernels, twisted Epstein zeta values, and the arithmetic of rational-twist Dirichlet series

**Member m2, swarm smy4wuytj, direction d7 (`torus-kernel-arithmetic`).**

All identities below are unconditional unless explicitly marked. The proofs are self-contained apart from the standard facts listed in `sources.md`. Numerical checks are in `verify.py`; the last line of `verify_output.txt` is `ALL CHECKS PASSED`.

---

## 0. Conventions and overview

For $d\ge 1$ let $\mathbb T^d=\mathbb R^d/\mathbb Z^d$. On $C^\infty(\mathbb T^d)$ the Laplacian
\[
  \Delta_d=\sum_{j=1}^d\partial_{x_j}^2
\]
has eigenvalues $-(2\pi|m|)^2$ on $e^{2\pi i m\cdot x}$, $m\in\mathbb Z^d$. For $s>0$ the **spectral fractional Laplacian** $L_s:=(-\Delta_d)^{s/2}$ is defined by
\[
  \widehat{L_s f}(m)=(2\pi|m|)^s\widehat f(m),\qquad \widehat f(m)=\int_{\mathbb T^d}f(x)e^{-2\pi i m\cdot x}\,dx .
\tag{0.1}
\]
The zero mode is annihilated for every $s>0$.

For $\alpha=(\alpha_1,\dots,\alpha_d)\in(\mathbb R/\mathbb Z)^d$ and $w\in\mathbb C$ set
\[
  E_\alpha(w):=\sum_{m\in\mathbb Z^d\setminus\{0\}}
   \frac{e^{2\pi i\,\alpha\cdot m}}{|m|^w}\qquad(\operatorname{Re}w>d),
\tag{0.2}
\]
the **twisted Epstein zeta function** of the lattice $\mathbb Z^d$ with additive twist $\alpha$. For $d=1$, $\alpha=r/N$ and $\operatorname{Re}w>1$,
\[
  E_{r/N}(w)=2\sum_{m=1}^\infty\frac{\cos(2\pi mr/N)}{m^w}=2C_{r/N}(w),
\tag{0.3}
\]
where $C_{r/N}$ is exactly the rational-twist Dirichlet series of the first volume (m7, (6.6)).

The main results are:

1. For every $d\ge1$ and $\alpha\notin\mathbb Z^d$, $E_\alpha$ is entire, satisfies
   \[
     E_\alpha(0)=-1,\qquad E_\alpha(-2k)=0\quad(k\ge1),
   \tag{0.4}
     \]
   and produces an explicit Mellin–Barnes cusp expansion, uniform in every complex $s$, for the $d$-dimensional fractional theta moment
   $F_{s,\alpha}^{(d)}(u)=\sum_{m\ne0}|m|^s e^{-\pi u|m|^2}e^{2\pi i\alpha\cdot m}$. This settles the higher-dimensional torus part of open question 5 of the first volume.
2. On the square torus ($d=2$, CM case) the two half-twists $\alpha=(1/2,0)$ and $(1/2,1/2)$ satisfy the exact all-$s$ formulas
   \[
     E_{(1/2,1/2)}(2s)=4(2^{1-s}-1)\zeta(s)\beta(s),\qquad
     E_{(1/2,0)}(2s)=2^{-s}E_{(1/2,1/2)}(2s),
   \tag{0.5}
   \]
   where $\beta(s)=L(s,\chi_{-4})$ is the Dirichlet beta function. Besides $E_\alpha(0)=-1$ and the universal trivial zeros, this gives e.g. $E_{(1/2,1/2)}(2)=-\pi\log 2$, $E_{(1/2,1/2)}(4)=-\pi^2G/3$ ($G=\beta(2)$ Catalan), and $E_{(1/2,1/2)}(6)=-3\pi^3\zeta(3)/32$.
3. For all $N\ge2$, $1\le r<N$ the series $C_{r/N}(w)$ has an exact arithmetic value table at every nonpositive integer, at every positive even integer, and at $w=1$ (the remaining positive odd integers are covered by the character decomposition (3.18) applied to the reduced fraction $r/N$):
   \[
     C_{r/N}(0)=-\tfrac12,\qquad
     C_{r/N}(2m)=(-1)^{m+1}\frac{(2\pi)^{2m}}{2(2m)!}B_{2m}\!\Big(\frac rN\Big)
       =\frac{B_{2m}(r/N)}{B_{2m}}\,\zeta(2m)\quad(m\ge1),
   \tag{0.6}
     \]
   \[
     C_{r/N}(-2k)=0\quad(k\ge1),
   \tag{0.7}
     \]
   \[
     C_{r/N}(-(2j+1))=(-1)^{j+1}\frac{(2j+1)!}{(2\pi)^{2j+2}}
       \Big[\zeta\!\Big(2j+2,\frac rN\Big)+\zeta\!\Big(2j+2,1-\frac rN\Big)\Big]\ne0
   \tag{0.8}
     \]
   with sign $(-1)^{j+1}$; and $C_{r/N}(1)=-\log(2\sin(\pi r/N))$. We also prove the trace and norm formulas in Theorem 3.3 and the character/Gauss-sum decomposition with its functional equation in Theorems 3.4–3.5.
4. For the sphere $S^d$ we give the exact spectral zonal kernel/Gegenbauer expansion and the closed Green kernels of $-\Delta_{S^2}$ and $-\Delta_{S^3}$, completing the classical low-dimensional cases beyond the circle.

---

## 1. Fractional kernels on flat tori in dimension $d$

### 1.1 Theta kernels and Poisson duality

Let
\[
  \Theta_d(x,t):=\sum_{n\in\mathbb Z^d}e^{-\pi t|x+n|^2},\qquad x\in\mathbb R^d,\ t>0.
\tag{1.1}
\]
This is the periodization of the Gaussian heat kernel with total integral $t^{-d/2}$.

**Theorem 1.1 (dual fractional theta identity in $\mathbb T^d$).** For all $t>0$, $x\in\mathbb R^d$, $s>0$,
\[
  \Theta_d(x,t)=t^{-d/2}\sum_{m\in\mathbb Z^d}e^{-\pi|m|^2/t}e^{2\pi i m\cdot x},
\tag{1.2}
\]
and
\[
  \boxed{\;
  L_s\Theta_d(x,t)=(2\pi)^s t^{-d/2}
    \sum_{m\in\mathbb Z^d\setminus\{0\}}|m|^s
      e^{-\pi|m|^2/t}e^{2\pi i m\cdot x}.
  \;}
\tag{1.3}
\]
For $x=\alpha$ the right side is $(2\pi)^s t^{-d/2}F_{s,\alpha}^{(d)}(1/t)$ with
\[
  F_{s,\alpha}^{(d)}(u):=\sum_{m\in\mathbb Z^d\setminus\{0\}}
   |m|^s e^{-\pi u|m|^2}e^{2\pi i\alpha\cdot m}.
\tag{1.4}
\]

**Proof.** The $d$-dimensional Poisson summation formula for the Gaussian
$G_t(y)=(4\pi t)^{-d/2}e^{-|y|^2/(4t)}$ and its Fourier transform
$\widehat G_t(\xi)=e^{-\pi t|\xi|^2}$ gives, periodizing over $\mathbb Z^d$,
\[
  \sum_{n\in\mathbb Z^d}e^{-\pi t|x+n|^2}
   =t^{-d/2}\sum_{m\in\mathbb Z^d}e^{-\pi|m|^2/t}e^{2\pi i m\cdot x}.
\]
This is (1.2). Applying the Fourier multiplier $(2\pi|m|)^s$ termwise yields (1.3); the resulting series converges absolutely and locally uniformly because $e^{-\pi|m|^2/t}$ dominates any power of $|m|$. $\square$

### 1.2 The Riesz kernel and its values at rational points

For $0<s<2$ put
\[
  c_{d,s}:=\frac{2^s\Gamma\!\big(\frac{d+s}{2}\big)}
    {\pi^{d/2}|\Gamma(-s/2)|}
   =\frac{s\,2^{s-1}\Gamma\!\big(\frac{d+s}{2}\big)}
    {\pi^{d/2}\Gamma(1-s/2)}.
\tag{1.5}
\]
For $d=1$ this is the constant of m7, Theorem 1.1. The Fourier transform of the Riesz kernel is the symbol $|\xi|^s$:
\[
  c_{d,s}\int_{\mathbb R^d}\frac{1-\cos(\xi\cdot y)}{|y|^{d+s}}\,dy=|\xi|^s
  \qquad(\xi\in\mathbb R^d,\ 0<s<2).
\tag{1.6}
\]
This is the standard Riesz normalization (Stein, *Singular Integrals*, Ch. V; Di Nezza–Palatucci–Valdinoci, §3); for completeness, (1.6) follows by radial integration from the one-dimensional beta integral, or from the classical identity for the fractional Laplacian symbol.

**Theorem 1.2 (periodic Riesz kernel and rational points).** Let $0<s<2$ and $f\in C^\infty(\mathbb T^d)$. Then for every $x\in\mathbb R^d$,
\[
  L_s f(x)=c_{d,s}\,\operatorname{PV}\!\int_{\mathbb R^d}
     \frac{f(x)-f(x-y)}{|y|^{d+s}}\,dy
  =c_{d,s}\,\operatorname{PV}\!\int_{(0,1)^d}
     \big(f(x)-f(x-y)\big)K_s^{(d)}(y)\,dy ,
\tag{1.7}
\]
where
\[
  K_s^{(d)}(y):=\sum_{k\in\mathbb Z^d}|y+k|^{-d-s},\qquad y\in\mathbb R^d\setminus\mathbb Z^d,
\tag{1.8}
\]
converges absolutely for $s>0$. At a rational point $y=r/N$, $r\in\mathbb Z^d$, $N\ge2$, $r\not\equiv0\pmod N$,
\[
  \boxed{\;
  K_s^{(d)}\!\Big(\frac rN\Big)
   =N^{d+s}\sum_{\substack{a\in\mathbb Z^d\\ a\equiv r\pmod N}}
      |a|^{-d-s}
   =\sum_{\substack{a\in\mathbb Z^d\\ a\equiv r\pmod N}}
      \Big|\frac aN\Big|^{-d-s}.
  \;}
\tag{1.9}
\]
For $d=1$ and $1\le r<N$, (1.9) reduces to
$K_s^{(1)}(r/N)=\zeta(1+s,r/N)+\zeta(1+s,1-r/N)$ (m7, (1.4)).

**Proof.** For a periodic exponential $f(x)=e^{2\pi i m\cdot x}$, (1.6) gives the multiplier $(2\pi|m|)^s$. Writing $y=z+k$ with $z\in(0,1)^d$ and $k\in\mathbb Z^d$, and using periodicity of $f$, turns the line integral into the torus integral with $K_s^{(d)}(z)$. The equality in (1.9) is the change of variables $a=r+Nk$:
\[
  \sum_{k\in\mathbb Z^d}\Big|\frac rN+k\Big|^{-d-s}
   =N^{d+s}\sum_{k\in\mathbb Z^d}|r+Nk|^{-d-s}.
\]
The congruence-restricted Epstein series on the right is a shifted Epstein zeta function (Epstein–Hurwitz zeta); it converges absolutely for $s>0$. $\square$

### 1.3 Fractional heat kernels in dimension $d$

For $v>0$, $s>0$ the heat semigroup $e^{-vL_s}$ on $\mathbb T^d$ has kernel
\[
  P_v^{(s,d)}(x):=\sum_{m\in\mathbb Z^d}e^{-v(2\pi|m|)^s}e^{2\pi i m\cdot x}
   =1+2\sum_{m\in\mathbb Z^d\setminus\{0\}}e^{-v(2\pi|m|)^s}e^{2\pi i m\cdot x}.
\tag{1.10}
\]
For $v>0$ the series converges in $C^\infty(\mathbb T^d)$ for every $s>0$ because $e^{-v(2\pi|m|)^s}$ decays faster than any polynomial. Two exact closed forms hold:

* **Gaussian case $s=2$:** from (1.2),
  \[
    P_v^{(2,d)}(x)=(4\pi v)^{-d/2}\Theta_d\!\Big(x,\frac1{4\pi v}\Big)
    =(4\pi v)^{-d/2}\sum_{n\in\mathbb Z^d}e^{-|x+n|^2/(4v)}.
  \tag{1.11}
  \]
* **Cauchy–Poisson case $s=1$:** the inverse Fourier transform of $e^{-v|\xi|}$ in $\mathbb R^d$ is the Poisson kernel of the upper half-space $\mathbb R^{d+1}_+$:
  \[
    p_v^{(1,d)}(y)=\frac{\Gamma\!\big(\frac{d+1}{2}\big)}{\pi^{(d+1)/2}}
       \frac{v}{(|y|^2+v^2)^{(d+1)/2}},
  \qquad
  \int_{\mathbb R^d}p_v^{(1,d)}(y)\,dy=1,
  \tag{1.12}
  \]
  and periodization gives
  \[
    \boxed{\;
    P_v^{(1,d)}(x)=\frac{\Gamma\!\big(\frac{d+1}{2}\big)}{\pi^{(d+1)/2}}\,v
      \sum_{n\in\mathbb Z^d}\frac{1}{\big(|x+n|^2+v^2\big)^{(d+1)/2}}.
    \;}
  \tag{1.13}
  \]
  For $d=1$ this is m7, (3.7).

Formula (1.13) is the classical Fourier transform of the Poisson kernel (Stein–Weiss, Ch. IV); the normalization follows by integrating in polar coordinates. We verify (1.11) and (1.13) numerically in `verify.py`.

### 1.4 The twisted Epstein zeta $E_\alpha$: entire continuation and universal values

Let $\alpha\in(\mathbb R/\mathbb Z)^d$ and assume $\alpha\notin\mathbb Z^d$. Put
\[
  \theta_\alpha(t):=\sum_{m\in\mathbb Z^d}e^{2\pi i\alpha\cdot m}e^{-\pi t|m|^2}
    =1+\sum_{m\ne0}e^{2\pi i\alpha\cdot m}e^{-\pi t|m|^2},\qquad t>0.
\tag{1.14}
\]
By Poisson summation in $d$ dimensions (with the same sign convention as (1.2)),
\[
  \theta_\alpha(t)=t^{-d/2}\sum_{n\in\mathbb Z^d}
     e^{-\pi|n-\alpha|^2/t}.
\tag{1.15}
\]
Since $\delta:=\operatorname{dist}(\alpha,\mathbb Z^d)>0$, we have
$|\theta_\alpha(t)|\le C_d\,t^{-d/2}e^{-\pi\delta^2/(4t)}$ as $t\to0^+$ (after absorbing the nearest lattice vectors into a constant); and since $\theta_\alpha(t)-1=\sum_{m\ne0}\cdots$, we have $|\theta_\alpha(t)-1|\le C e^{-\pi t}$ for $t\ge1$.

For $w\in\mathbb C$ define
\[
  I_\alpha(w):=\int_0^1 t^{\frac w2-1}\theta_\alpha(t)\,dt
     +\int_1^\infty t^{\frac w2-1}\big(\theta_\alpha(t)-1\big)\,dt.
\tag{1.16}
\]
Both integrals converge absolutely and locally uniformly in $w$; hence $I_\alpha$ is entire.

**Theorem 1.3 (continuation and special values).** Let $d\ge1$ and $\alpha\notin\mathbb Z^d$. Then:
1. For $\operatorname{Re}w>d$,
   \[
     E_\alpha(w)=\frac{\pi^{w/2}}{\Gamma(w/2)}
       \Big(I_\alpha(w)-\frac2w\Big).
   \tag{1.17}
   \]
   The right side extends $E_\alpha$ to an entire function of $w$.
2. The values at the nonpositive even integers are
   \[
     \boxed{\;E_\alpha(0)=-1,\qquad E_\alpha(-2k)=0\quad(k\ge1).\;}
   \tag{1.18}
   \]
3. More generally, if $d$ is fixed and $\alpha$ ranges over a compact subset of
   $(\mathbb R/\mathbb Z)^d\setminus\{0\}$, then for every $M\ge0$ and every $A>0$,
   uniformly for $\operatorname{Re}w\in[-A,A]$,
   \[
     I_\alpha(w)-\frac2w=O_{A,M,d}\big((1+|\operatorname{Im}w|)^{-M}\big),
   \]
   and consequently
   \[
     E_\alpha(w)=O_{A,M,d}\Big((1+|\operatorname{Im}w|)^{\frac12-\frac{\operatorname{Re}w}{2}-M}
       e^{\pi|\operatorname{Im}w|/4}\Big).
   \tag{1.18a}
   \]
   (The power of $|\operatorname{Im}w|$ depends on $\operatorname{Re}w$; this is the correct form of the vertical bound.)

**Proof.** For $\operatorname{Re}w>0$,
\[
  \int_0^\infty t^{\frac w2-1}\big(\theta_\alpha(t)-1\big)\,dt
   =I_\alpha(w)-\int_0^1t^{\frac w2-1}dt=I_\alpha(w)-\frac2w.
\tag{1.19}
\]
If moreover $\operatorname{Re}w>d$, termwise integration is absolutely justified:
\[
  \int_0^\infty t^{\frac w2-1}\big(\theta_\alpha(t)-1\big)\,dt
   =\Gamma(w/2)\pi^{-w/2}\sum_{m\ne0}\frac{e^{2\pi i\alpha\cdot m}}{|m|^w},
\]
which is (1.17). The function $1/\Gamma(w/2)$ is entire with simple zeros precisely at
$w=0,-2,-4,\dots$, while $I_\alpha(w)-2/w$ is analytic except for a simple pole at $w=0$
with residue $-2$. Hence the right side of (1.17) is entire, proving 1. At $w=0$,
$1/\Gamma(w/2)\sim w/2$, so the limit is $(w/2)(-2/w)=-1$. At $w=-2k$, $k\ge1$,
$1/\Gamma$ has a simple zero and $I_\alpha-2/w$ is finite, so $E_\alpha(-2k)=0$.
For the vertical bound, put
\[
  f_\alpha(x):=\theta_\alpha(e^{-x}),\qquad g_\alpha(x):=\theta_\alpha(e^{x})-1,
  \qquad x\ge0 .
\]
Both are $C^\infty$ on $[0,\infty)$ and all their derivatives decay faster than any
exponential as $x\to\infty$: indeed, as $t=e^{-x}\to0$ (respectively $t=e^x\to\infty$),
(1.15) and the series for $\theta_\alpha$ give respectively $f_\alpha^{(n)}(x)=O(e^{-c e^x})$
for some $c>0$ and $g_\alpha^{(n)}(x)=O(e^{-\pi e^x/2})$, uniformly when $\alpha$ stays
in a compact subset of $(\mathbb R/\mathbb Z)^d\setminus\{0\}$. With $a=w/2$ and
$t=e^{-x}$ (respectively $t=e^x$),
\[
  I_\alpha(w)=\int_0^\infty e^{-ax}f_\alpha(x)\,dx
              +\int_0^\infty e^{ax}g_\alpha(x)\,dx .
\]
Repeated integration by parts $N$ times gives, uniformly for $\operatorname{Re}w$ in a fixed
bounded interval and $|\operatorname{Im}w|\ge1$,
\[
  I_\alpha(w)=\sum_{n=0}^{N-1}\frac{f_\alpha^{(n)}(0)}{a^{n+1}}
   +\sum_{n=0}^{N-1}\frac{(-1)^{n+1}g_\alpha^{(n)}(0)}{a^{n+1}}
   +O_N(|a|^{-N}).
\]
The $n=0$ boundary terms sum to $(f_\alpha(0)-g_\alpha(0))/a=1/a=2/w$, which is
exactly the subtraction in (1.17). Moreover, for every $n\ge1$,
\[
  f_\alpha^{(n)}(0)=(-t\partial_t)^n\theta_\alpha(t)\big|_{t=1},\qquad
  g_\alpha^{(n)}(0)=(t\partial_t)^n\theta_\alpha(t)\big|_{t=1}
   =(-1)^n f_\alpha^{(n)}(0),
\]
so the order-$n$ boundary contribution in the two sums is
$f_\alpha^{(n)}(0)+(-1)^{n+1}g_\alpha^{(n)}(0)=0$. Thus all boundary terms with
$n\ge1$ cancel identically, and since $|a|\asymp|\operatorname{Im}w|$ in a fixed
vertical strip, $I_\alpha(w)-2/w=O_N(|\operatorname{Im}w|^{-N})$ for every $N\ge1$.
Equivalently, $I_\alpha(w)-2/w=O_M(|\operatorname{Im}w|^{-M})$ for every $M\ge0$.
Finally, Stirling's formula gives
$|1/\Gamma(w/2)|\asymp |\operatorname{Im}w|^{1/2-\operatorname{Re}w/2}
   e^{\pi|\operatorname{Im}w|/4}$, while $|\pi^{w/2}|$ is bounded in a fixed
vertical strip; this proves (1.18a). $\square$

**Remark 1.4.** The universal values (1.18) are dimension-independent. For $d=1$ they reproduce $C_{r/N}(0)=-1/2$ and $C_{r/N}(-2k)=0$ of Theorem 3.1 below. For $\alpha=0$ one has the pole at $w=d$; subtracting that pole the analogous Epstein zeta $\sum_{m\ne0}|m|^{-w}$ also has value $-1$ at $0$ and trivial zeros at negative even integers (a classical Epstein zeta fact).

### 1.5 Mellin–Barnes cusp expansion of the fractional theta moment

Let $F_{s,\alpha}^{(d)}(u)$ be defined by (1.4), with $s\in\mathbb C$, $u>0$.

**Theorem 1.5 (cusp expansion, arbitrary dimension).** Let $d\ge1$, $\alpha\notin\mathbb Z^d$, $s\in\mathbb C$ and $K\ge0$. Then as $u\to0^+$,
\[
  \boxed{\;
  F_{s,\alpha}^{(d)}(u)
   =\sum_{k=0}^{K}\frac{(-1)^k\pi^k}{k!}\,
      E_\alpha(-s-2k)\,u^k+O_{s,d,\alpha,K}(u^{K+1}).
  \;}
\tag{1.20}
\]
Consequently, with $u=1/t$ and $x=\alpha$,
\[
  L_s\Theta_d(\alpha,t)
   =(2\pi)^s\sum_{k=0}^{K}\frac{(-1)^k\pi^k}{k!}\,
      E_\alpha(-s-2k)\,t^{-k-\frac d2}
     +O_{s,d,\alpha,K}\!\big(t^{-K-1-\frac d2}\big)\qquad(t\to\infty).
\tag{1.21}
\]
There is no leading fractional power $t^{-(s+d)/2}$ when $\alpha\notin\mathbb Z^d$: the corresponding pole of the Epstein zeta is cancelled by the vanishing mean of the additive twist.

**Proof.** The Mellin transform of $u\mapsto F_{s,\alpha}^{(d)}(u)$ is, for
$\operatorname{Re}z>\max(0,(\operatorname{Re}s+d)/2)$,
\[
  \int_0^\infty u^{z-1}F_{s,\alpha}^{(d)}(u)\,du
   =\Gamma(z)\pi^{-z}\sum_{m\ne0}\frac{e^{2\pi i\alpha\cdot m}}{|m|^{2z-s}}
   =\Gamma(z)\pi^{-z}E_\alpha(2z-s),
\tag{1.22}
\]
where the Dirichlet series is absolutely convergent. By the Mellin inversion formula,
\[
  F_{s,\alpha}^{(d)}(u)=\frac{1}{2\pi i}\int_{c-i\infty}^{c+i\infty}
    \Gamma(z)\pi^{-z}E_\alpha(2z-s)u^{-z}\,dz,
    \qquad c>\max\big(0,(\operatorname{Re}s+d)/2\big).
\tag{1.23}
\]
The integrand is meromorphic in $z$; $E_\alpha$ is entire and $\Gamma$ has simple poles at
$z=0,-1,-2,\dots$ with residues $(-1)^k/k!$. We shift the contour to
$\operatorname{Re}z=-K-\frac32$, crossing the poles at $z=0,-1,\dots,-K-1$; the residue at $z=-k$ is
\[
  \frac{(-1)^k}{k!}\pi^{k}E_\alpha(-s-2k)u^{k}.
\]
Fix $s\in\mathbb C$ and an integer $M>\frac{\operatorname{Re}s}{2}+2$. By (1.18a) applied to $w=2z-s$, where $\operatorname{Im}w=2\operatorname{Im}z$),
\[
  E_\alpha(2z-s)=O_{M}\Big(|\operatorname{Im}z|^{\frac12-\operatorname{Re}(2z-s)/2-M}
   e^{\pi|\operatorname{Im}z|/2}\Big)
  =O_M\Big(|\operatorname{Im}z|^{\frac12-\operatorname{Re}z+\frac{\operatorname{Re}s}{2}-M}
   e^{\pi|\operatorname{Im}z|/2}\Big).
\]
By Stirling's formula, $\Gamma(z)=O(|\operatorname{Im}z|^{\operatorname{Re}z-1/2}
 e^{-\pi|\operatorname{Im}z|/2})$. Hence, uniformly in every fixed vertical strip,
\[
  \Gamma(z)E_\alpha(2z-s)
   =O_M\big(|\operatorname{Im}z|^{\frac{\operatorname{Re}s}{2}-M}\big)
   =O\big(|\operatorname{Im}z|^{-2}\big),
\]
with the exponent independent of $\operatorname{Re}z$. Therefore the shifted integral
along $\operatorname{Re}z=-K-\frac32$ is absolutely convergent and
$O(u^{K+3/2})$ (since $|u^{-z}|=u^{-\operatorname{Re}z}$), and the horizontal segments
from $\operatorname{Re}z=c$ to $\operatorname{Re}z=-K-\frac32$ vanish as
$|\operatorname{Im}z|\to\infty$, being $O(T^{-2})$ times a fixed finite length.
The residue at $k=K+1$ equals $O(u^{K+1})$ and is absorbed in the $O(u^{K+1})$ error.
This proves (1.20); (1.21) follows from (1.3). $\square$

**Corollary 1.6 (flatness for even integer order).** If $s=2m\in2\mathbb Z_{\ge1}$, then every coefficient in (1.20) is $E_\alpha(-2m-2k)=0$ by (1.18); hence for every $K$
\[
  F_{2m,\alpha}^{(d)}(u)=O_K(u^K)\qquad(u\to0^+).
\tag{1.24}
\]
This agrees with the fact that $F_{2m,\alpha}^{(d)}(u)=(-\pi)^{-m}\partial_u^m\theta_\alpha(u)$ and $\theta_\alpha$ is flat at $u=0$ by (1.15) when $\alpha\notin\mathbb Z^d$.

---

## 2. Exact CM evaluation on the square torus ($d=2$)

Let $\theta_2,\theta_3,\theta_4$ be the Jacobi theta functions with $q=e^{\pi i\tau}$:
\[
  \theta_3(\tau)=\sum_{n\in\mathbb Z}q^{n^2},\qquad
  \theta_4(\tau)=\sum_{n\in\mathbb Z}(-1)^n q^{n^2}.
\tag{2.1}
\]

### 2.1 A theta identity and Mellin relation between two half-twists

**Lemma 2.1.** For all $\tau\in\mathbb H$,
\[
  \theta_3(\tau)\theta_4(\tau)=\theta_4(2\tau)^2.
\tag{2.2}
\]

**Proof.** By the Jacobi triple product,
\[
  \theta_3(\tau)=\prod_{n\ge1}(1-q^{2n})(1+q^{2n-1})^2,\qquad
  \theta_4(\tau)=\prod_{n\ge1}(1-q^{2n})(1-q^{2n-1})^2,
\]
hence
\[
  \theta_3(\tau)\theta_4(\tau)
   =\prod_{n\ge1}(1-q^{2n})^2(1-q^{4n-2})^2.
\]
Splitting $\prod(1-q^{2n})=\prod(1-q^{4n})\prod(1-q^{4n-2})$ gives
\[
  \theta_3(\tau)\theta_4(\tau)
   =\prod_{n\ge1}(1-q^{4n})^2(1-q^{4n-2})^4
   =\theta_4(2\tau)^2,
\]
because the triple product for $\theta_4(2\tau)$ is obtained by replacing $q$ with $q^2$. $\square$

For $u>0$ let
\[
  A(u):=\sum_{(m,n)\ne(0,0)}(-1)^m e^{-\pi u(m^2+n^2)},\qquad
  B(u):=\sum_{(a,b)\ne(0,0)}(-1)^{a+b}e^{-2\pi u(a^2+b^2)}.
\tag{2.3}
\]
By (2.2) with $q=e^{-\pi u}$,
\[
  1+A(u)=\theta_3(iu)\theta_4(iu)=\theta_4(2iu)^2
   =\sum_{a,b\in\mathbb Z}(-1)^{a+b}e^{-2\pi u(a^2+b^2)}=1+B(u).
\tag{2.4}
\]
Hence $A(u)=B(u)$ for all $u>0$.

**Theorem 2.2 (CM half-twist evaluations).** Let $s\in\mathbb C$ and
\[
  \beta(s)=L(s,\chi_{-4})=\sum_{k=0}^\infty\frac{(-1)^k}{(2k+1)^s}
\]
be the Dirichlet beta function. Then
\[
  \boxed{\;
  E_{(1/2,1/2)}(2s)=4\big(2^{1-s}-1\big)\zeta(s)\beta(s),\qquad
  E_{(1/2,0)}(2s)=2^{-s}\,E_{(1/2,1/2)}(2s).
  \;}
\tag{2.5}
\]
Both sides are entire in $s$ (the factor $2^{1-s}-1$ cancels the pole of $\zeta(s)$ at $s=1$).

**Proof.** For $\operatorname{Re}w>2$ and $\alpha=(1/2,1/2)$,
$\frac12(w/2-1)$ integration of $B(u)$ gives
\[
  \int_0^\infty u^{\frac w2-1}B(u)\,du
   =\Gamma(w/2)\,(2\pi)^{-w/2}E_{(1/2,1/2)}(w),
\tag{2.6}
\]
whereas integrating $A(u)$ gives $\Gamma(w/2)\pi^{-w/2}E_{(1/2,0)}(w)$. By (2.4),
\[
  E_{(1/2,0)}(w)=2^{-w/2}E_{(1/2,1/2)}(w).
\tag{2.7}
\]
This is the second formula in (2.5) with $w=2s$.

Next, by the two-square theorem,
\[
  r_2(N):=\#\{(a,b)\in\mathbb Z^2:a^2+b^2=N\}
   =4\sum_{d\mid N}\chi_{-4}(d),
\tag{2.8}
\]
and $(-1)^{a+b}=(-1)^{a^2+b^2}=(-1)^N$. Hence, for $\operatorname{Re}s>1$,
\[
  E_{(1/2,1/2)}(2s)
   =\sum_{N=1}^\infty\frac{r_2(N)(-1)^N}{N^s}
   =4\sum_{d,k\ge1}\frac{\chi_{-4}(d)(-1)^{dk}}{(dk)^s}.
\]
Since $\chi_{-4}(d)=0$ for even $d$, $(-1)^{dk}=(-1)^k$, and therefore
\[
  E_{(1/2,1/2)}(2s)
   =4\Big(\sum_{d\ge1}\frac{\chi_{-4}(d)}{d^s}\Big)
      \Big(\sum_{k\ge1}\frac{(-1)^k}{k^s}\Big)
   =4\,\beta(s)\big(2^{1-s}-1\big)\zeta(s).
\tag{2.9}
\]
Both sides of (2.9) extend to entire functions of $s$: the left side by Theorem 1.3
($\alpha\notin\mathbb Z^2$), and the right side because $2^{1-s}-1$ vanishes at $s=1$
and $\beta$ is entire. By the identity theorem, (2.9) holds for all $s\in\mathbb C$. $\square$

**Corollary 2.3 (special CM values).** With $G=\beta(2)$ Catalan's constant,
\[
\begin{aligned}
  E_{(1/2,1/2)}(0)&=-1, &
  E_{(1/2,1/2)}(2)&=-\pi\log 2,\\
  E_{(1/2,1/2)}(4)&=-\frac{\pi^2}{3}G, &
  E_{(1/2,1/2)}(6)&=-\frac{3\pi^3}{32}\zeta(3),\\
  E_{(1/2,0)}(2)&=-\frac{\pi}{2}\log 2, &
  E_{(1/2,0)}(4)&=-\frac{\pi^2}{12}G,
\end{aligned}
\tag{2.10}
\]
and $E_{(1/2,1/2)}(-2k)=E_{(1/2,0)}(-2k)=0$ for $k\ge1$ (the latter also follows from the zeros of $\zeta$ and $\beta$ at these arguments). Here $\beta(1)=\pi/4$ and $\beta(3)=\pi^3/32$ are used.

**Proof.** Insert $s=0,1,2,3$ into (2.5), using
$\beta(1)=\pi/4$, $\beta(2)=G$, $\beta(3)=\pi^3/32$, $\zeta(0)=-1/2$,
$\zeta(2)=\pi^2/6$, $\zeta(3)$ not elementary; (2.10) follows. At $s=1$ the product
$(2^{1-s}-1)\zeta(s)\to-\log2$ as $s\to1$. $\square$

**Remark 2.4 (fractional heat kernel on the square torus).** Combining Theorem 1.5 with (2.5) gives, for $\alpha=(1/2,1/2)$ or $(1/2,0)$ and every $s\in\mathbb C$, the explicit cusp coefficients
\[
  E_{(1/2,1/2)}(-s-2k)=4\Big(2^{1+\frac s2+k}-1\Big)
    \zeta\!\Big(-\frac s2-k\Big)\beta\!\Big(-\frac s2-k\Big),
\tag{2.11}
\]
\[
  E_{(1/2,0)}(-s-2k)=2^{\frac s2+k}E_{(1/2,1/2)}(-s-2k).
\tag{2.12}
\]
In particular for $s=2$ all these coefficients vanish and $F_{2,\alpha}^{(2)}(u)$ is
$O(u^K)$ for every $K$, as predicted by Corollary 1.6.

---

## 3. The rational-twist Dirichlet series $C_{r/N}$: values, traces, norms, and characters

Throughout this section $N\ge2$ and $1\le r<N$. For $\operatorname{Re}w>1$,
\[
  C_{r/N}(w)=\sum_{m=1}^\infty\frac{\cos(2\pi mr/N)}{m^w}
   =\frac12\Big(\operatorname{Li}_w(e^{2\pi ir/N})+\operatorname{Li}_w(e^{-2\pi ir/N})\Big).
\tag{3.1}
\]
Since the coefficients are periodic with zero mean, the Dirichlet series extends to an entire function of $w$; equivalently m7 (6.7) gives the Hurwitz-zeta representation
\[
  C_{r/N}(w)=\frac12 N^{-w}\sum_{j=1}^{N}
    \big(e^{2\pi irj/N}+e^{-2\pi irj/N}\big)\zeta\!\Big(w,\frac jN\Big)
   \qquad(\text{all }w\in\mathbb C).
\tag{3.2}
\]
Note also $E_{r/N}(w)=2C_{r/N}(w)$ by (0.3).

### 3.1 Complete value table at integer arguments

**Theorem 3.1 (integer values of $C_{r/N}$).** Let $N\ge2$, $1\le r<N$.
1. $C_{r/N}(0)=-\frac12$.
2. For every $m\ge1$,
   \[
     \boxed{\;
     C_{r/N}(2m)=(-1)^{m+1}\frac{(2\pi)^{2m}}{2(2m)!}\,
       B_{2m}\!\Big(\frac rN\Big)
      =\frac{B_{2m}(r/N)}{B_{2m}}\,\zeta(2m).
     \;}
   \tag{3.3}
   \]
   In particular $C_{r/N}(2)=\pi^2 B_2(r/N)=\pi^2(r^2/N^2-r/N+1/6)$.
3. For every $k\ge1$,
   \[
     \boxed{\;C_{r/N}(-2k)=0.\;}
   \tag{3.4}
   \]
4. For every $j\ge0$,
   \[
     \boxed{\;
     C_{r/N}(-(2j+1))
      =(-1)^{j+1}\frac{(2j+1)!}{(2\pi)^{2j+2}}
        \left[\zeta\!\Big(2j+2,\frac rN\Big)
              +\zeta\!\Big(2j+2,1-\frac rN\Big)\right].
     \;}
   \tag{3.5}
   \]
   This number is nonzero and has sign $(-1)^{j+1}$; it lies in the maximal real subfield
   $\mathbb Q(\zeta_N)^+$ and equals $P_{2j+1}(\zeta_N^r)/(1-\zeta_N^r)^{2j+2}$
   with the Eulerian polynomial $P_{2j+1}\in\mathbb Z[z]$.
5. $C_{r/N}(1)=-\log\!\big(2\sin(\pi r/N)\big)$.

**Proof.**
(1) Since $\operatorname{Li}_0(z)=z/(1-z)$ and, for $z=e^{i\theta}$,
\[
  \frac{z}{1-z}=-\frac12+\frac i2\cot\frac\theta2,
\tag{3.6}
\]
we get $C_{r/N}(0)=\operatorname{Re}\operatorname{Li}_0(e^{2\pi ir/N})=-\frac12$.

(2) For $n\ge2$, the Fourier series of the Bernoulli polynomial (DLMF 24.8.1) is
\[
  B_n(x)=-\frac{n!}{(2\pi i)^n}\sum_{k\ne0}\frac{e^{2\pi ikx}}{k^n}.
\]
For $n=2m$ and $x=r/N$, pairing $k$ and $-k$ gives
\[
  B_{2m}(r/N)=-\frac{2(2m)!}{(2\pi i)^{2m}}\sum_{k\ge1}\frac{\cos(2\pi kr/N)}{k^{2m}}
   =(-1)^{m+1}\frac{2(2m)!}{(2\pi)^{2m}}C_{r/N}(2m),
\]
which is the first identity in (3.3). The second follows from
$\zeta(2m)=(-1)^{m+1}(2\pi)^{2m}B_{2m}/(2(2m)!)$ (DLMF 25.6.2).

(3) For $m\ge0$ let $F_m(z):=\operatorname{Li}_{-m}(z)=(z\frac d{dz})^m\frac{z}{1-z}$. Then
$F_m(z)=P_m(z)/(1-z)^{m+1}$ with $P_m\in\mathbb Z[z]$ (these are the Eulerian polynomials). For $m\ge1$ one has the inversion symmetry
\[
  F_m(1/z)=(-1)^{m+1}F_m(z).
\tag{3.7}
\]
Indeed $F_1(z)=z/(1-z)^2$ satisfies $F_1(1/z)=F_1(z)$, and differentiating
$F_m(1/z)=(-1)^{m+1}F_m(z)$ gives the claim for $m+1$. On $|z|=1$, $1/z=\bar z$, so for $m=2k$ we get
$F_{2k}(\bar z)=-F_{2k}(z)$, hence $\operatorname{Re}F_{2k}(z)=0$ for $z\ne1$. Taking $z=e^{2\pi ir/N}$ gives (3.4).

(4) For $m=2j+1$, (3.7) shows that $F_m(e^{i\theta})$ is real, so
$C_{r/N}(-m)=F_m(e^{2\pi ir/N})$. Put $\theta=2\pi r/N\in(0,2\pi)$ and
$g(\theta):=\frac12\cot\frac\theta2$. From (3.6),
\[
  F_0(e^{i\theta})=-\frac12+i\,g(\theta).
\]
Since $z\frac d{dz}=-i\frac d{d\theta}$, for $m\ge1$,
\[
  F_m(e^{i\theta})=\Big(-i\frac d{d\theta}\Big)^m\big(i\,g(\theta)\big)
   =i^{1-m}g^{(m)}(\theta).
\]
For $m=2j+1$ this gives $F_{2j+1}(e^{i\theta})=(-1)^j g^{(2j+1)}(\theta)$. Now use the partial fraction
\[
  g(\theta)=\frac12\cot\frac\theta2=\sum_{n\in\mathbb Z}\frac1{\theta+2\pi n},
  \qquad\theta\in(0,2\pi)
  \tag{3.8}
\]
(DLMF 4.22.3), differentiate $2j+1$ times:
\[
  g^{(2j+1)}(\theta)=-(2j+1)!\sum_{n\in\mathbb Z}
    \frac1{(\theta+2\pi n)^{2j+2}}<0.
\tag{3.9}
\]
Thus
\[
  F_{2j+1}(e^{i\theta})
   =(-1)^{j+1}\frac{(2j+1)!}{(2\pi)^{2j+2}}
     \sum_{n\in\mathbb Z}\Big(n+\frac rN\Big)^{-(2j+2)}
   =(-1)^{j+1}\frac{(2j+1)!}{(2\pi)^{2j+2}}
     \Big[\zeta\!\Big(2j+2,\frac rN\Big)+\zeta\!\Big(2j+2,1-\frac rN\Big)\Big],
\]
which is (3.5). The bracket is positive, so the sign is $(-1)^{j+1}$ and the value is nonzero. Finally $F_m(e^{2\pi ir/N})\in\mathbb Q(\zeta_N)$ (indeed $\mathbb Q(\zeta_N)^+$ because it is real), and from $F_m(z)=P_m(z)/(1-z)^{m+1}$ with $P_m\in\mathbb Z[z]$ it is a quotient of an algebraic integer by $(1-\zeta_N)^{m+1}$.

(5) $\operatorname{Li}_1(z)=-\log(1-z)$ (principal branch), so
$C_{r/N}(1)=-\log|1-e^{2\pi ir/N}|=-\log(2\sin(\pi r/N))$. $\square$

**Remark 3.2 (zero at $w=1$ of the numerator and entire continuation).** For $N=2$, (3.3) gives
$C_{1/2}(2m)=(2^{1-2m}-1)\zeta(2m)$, matching m7 (6.10); for $N=3$ one obtains
$C_{1/3}(w)=\frac{3^{1-w}-1}{2}\zeta(w)$ and for $N=4$,
$C_{1/4}(w)=2^{-w}(2^{1-w}-1)\zeta(w)$. For $N=6$,
\[
  C_{1/6}(w)=\Big[\tfrac12(1-2^{-w})(1-3^{-w})
   -\tfrac12 2^{-w}(1-3^{-w})-3^{-w}(1-2^{-w})+6^{-w}\Big]\zeta(w).
\tag{3.10}
\]
These identities hold for all $w\in\mathbb C$ by analytic continuation.

### 3.2 Traces and a norm formula

**Theorem 3.3 (traces and norm).** Let $N\ge2$.
1. For all $w\in\mathbb C$,
   \[
     \sum_{r=1}^{N-1}C_{r/N}(w)=\big(N^{1-w}-1\big)\zeta(w).
   \tag{3.11}
   \]
2. Let $\varphi(N)$ be Euler's totient. For $\operatorname{Re}w>1$,
   \[
     \sum_{\substack{1\le r<N\\(r,N)=1}}C_{r/N}(w)
      =\zeta(w)\,N^{1-w}\prod_{p\mid N}\big(1-p^{w-1}\big),
   \tag{3.12}
   \]
   and both sides are entire after continuation.
   At $w=-1$ this gives
   \[
     \sum_{(r,N)=1}C_{r/N}(-1)=-\frac{J_2(N)}{12},\qquad
     J_2(N):=N^2\prod_{p\mid N}\Big(1-\frac1{p^2}\Big).
   \tag{3.13}
   \]
3. For $N\ge2$,
   \[
     \prod_{(r,N)=1}C_{r/N}(-1)
      =\frac{(-1)^{\varphi(N)}}{\Phi_N(1)^2}
      =\begin{cases}
        (-1)^{\varphi(N)}p^{-2},& N=p^a\ (p\text{ prime},\ a\ge1),\\
        (-1)^{\varphi(N)},& N\text{ is not a prime power}.
      \end{cases}
   \tag{3.14}
   \]

**Proof.** (1) For $N\nmid m$, $\sum_{r=1}^{N-1}\cos(2\pi mr/N)=-1$, while for $N\mid m$ the sum is $N-1$. Hence for $\operatorname{Re}w>1$,
\[
  \sum_{r=1}^{N-1}C_{r/N}(w)
   =\sum_{m\ge1}\Big(N\,\mathbf 1_{N\mid m}-1\Big)m^{-w}
   =N\sum_{k\ge1}(Nk)^{-w}-\zeta(w)
   =\big(N^{1-w}-1\big)\zeta(w),
\]
and the identity extends by entire continuation (the apparent pole at $w=1$ is removable).

(2) For $(r,N)=1$, summation over units gives the Ramanujan sum
$\sum_{(r,N)=1}\cos(2\pi mr/N)=c_N(m)$. Using
$c_N(m)=\sum_{d\mid(m,N)}d\,\mu(N/d)$ (Apostol, *Introduction to Analytic Number Theory*, Thm 4.4 or standard),
\[
  \sum_{(r,N)=1}C_{r/N}(w)
   =\sum_{m\ge1}\frac{c_N(m)}{m^w}
   =\sum_{d\mid N}d\,\mu(N/d)\sum_{d\mid m}\frac1{m^w}
   =\zeta(w)\sum_{d\mid N}\mu(N/d)d^{1-w}
   =\zeta(w)N^{1-w}\prod_{p\mid N}(1-p^{w-1}).
\]
At $w=-1$, $N^{2}\prod_{p\mid N}(1-p^{-2})=J_2(N)$ and $\zeta(-1)=-1/12$.

(3) From (3.5) with $j=0$,
\[
  C_{r/N}(-1)=-\frac1{(1-\zeta_N^r)(1-\zeta_N^{-r})}.
\]
Multiplying over $(r,N)=1$ and using that $r\mapsto-r$ permutes the unit group,
\[
  \prod_{(r,N)=1}C_{r/N}(-1)
   =\frac{(-1)^{\varphi(N)}}{\prod_{(r,N)=1}(1-\zeta_N^r)^2}
   =\frac{(-1)^{\varphi(N)}}{\Phi_N(1)^2},
\]
since $\Phi_N(1)=\prod_{(r,N)=1}(1-\zeta_N^r)$. The classical value $\Phi_N(1)=p$ if $N=p^a$ is a prime power and $1$ otherwise ($N>1$) gives (3.14). $\square$

### 3.3 Character decomposition, Gauss sums, and functional equations

For $N\ge2$ and $r\in(\mathbb Z/N\mathbb Z)^\times$ define the *primitive* twist series
\[
  C_{r,N}^*(w):=\sum_{\substack{m\ge1\\(m,N)=1}}
    \frac{\cos(2\pi r m/N)}{m^w}.
\tag{3.15}
\]
For general $r$ the decomposition by $\gcd(m,N)$ gives
\[
  C_{r/N}(w)=\sum_{e\mid N}e^{-w}\,C_{r,N/e}^*(w),
\tag{3.16}
\]
where $C_{r,M}^*(w)=\sum_{(m,M)=1}\cos(2\pi rm/M)m^{-w}$ (with $C_{r,1}^*(w)=\zeta(w)$).

Let $G_N=(\mathbb Z/N\mathbb Z)^\times$, $\varphi=\varphi(N)$. For a Dirichlet character $\chi$ mod $N$ let
\[
  \tau(\chi):=\sum_{a\bmod N}\chi(a)\,e^{2\pi i a/N}
\]
be its Gauss sum, and let $L(w,\chi)=\sum_{m\ge1}\chi(m)m^{-w}$.

**Theorem 3.4 (Gauss-sum expansion).** Let $N\ge2$, $r\in G_N$ (so in particular $r$ is a unit modulo every divisor of $N$). Then the identity
\[
  \boxed{\;
  C_{r,N}^*(w)=\frac1{\varphi(N)}
    \sum_{\substack{\chi\bmod N\\ \chi\ \mathrm{even}}}
      \chi(r)\,\tau(\bar\chi)\,L(w,\chi)
  \;}
\tag{3.17}
\]
holds for $\operatorname{Re}w>1$, and both sides extend to meromorphic functions on $\mathbb C$ with at most a simple pole at $w=1$. The right side of (3.17) has residue $\mu(N)/N$ at $w=1$; in particular $C_{r,N}^*$ is entire when $\mu(N)=0$ (e.g. when $N$ is not squarefree), and has a simple pole of residue $\mu(N)/N$ when $N$ is squarefree.
Every $C_{r,N}^*$ is a finite $\mathbb Q(\zeta_N)$-linear combination of Dirichlet $L$-functions of even characters modulo $N$. If moreover $r\in G_N$, then for the full reduced series
\[
  C_{r/N}(w)=\sum_{e\mid N}\frac{e^{-w}}{\varphi(N/e)}
    \sum_{\substack{\chi\bmod N/e\\ \chi\ \mathrm{even}}}
      \chi(r)\,\tau(\bar\chi)\,L(w,\chi).
\tag{3.18}
\]
The hypothesis $r\in G_N$ in (3.18) is essential (the character value $\chi(r)$ is then nonzero and the inversion $a=r^{-1}b$ used below is available). For general $1\le r<N$ that is not coprime to $N$, one must first reduce $r/N$ to lowest terms, or use (3.16) together with the general sums $C_{r,M}^*$; evaluating (3.18) with the literal zero extension of $\chi$ at non-units gives the wrong answer (for example $N=4,r=2$: $C_{2/4}=C_{1/2}=(2^{1-w}-1)\zeta(w)$, whereas the literal $e=4$ term of (3.18) is only $4^{-w}\zeta(w)$).

**Proof.** Fix $r\in G_N$ and define $f_r(a)=\cos(2\pi r a/N)$ on $G_N$. It is even, so its Fourier expansion on the finite abelian group $G_N$ uses only even characters:
\[
  f_r(a)=\sum_{\chi\ \mathrm{even}} c_r(\chi)\chi(a),\qquad
  c_r(\chi)=\frac1{\varphi}\sum_{a\in G_N}f_r(a)\bar\chi(a).
\]
Extending $\bar\chi$ by zero off $G_N$ and using $r\in G_N$,
\[
  \sum_{a\in G_N}e^{2\pi i r a/N}\bar\chi(a)
   =\chi(r)\sum_{b\bmod N}e^{2\pi ib/N}\bar\chi(b)
   =\chi(r)\tau(\bar\chi),
\]
after substituting $a=r^{-1}b$ (and similarly for the conjugate term, using $\chi(-1)=1$). Hence $c_r(\chi)=\chi(r)\tau(\bar\chi)/\varphi$. Multiplying the expansion
$f_r(m)=\sum_\chi c_r(\chi)\chi(m)$ by $m^{-w}$, summing over $(m,N)=1$, and using absolute convergence for $\operatorname{Re}w>1$, gives (3.17) for $\operatorname{Re}w>1$. The right side is meromorphic on $\mathbb C$ with at most a simple pole at $w=1$, so it provides the meromorphic continuation of $C_{r,N}^*$. The pole comes only from the principal character $\chi_0$: $\tau(\chi_0)=\mu(N)$ and $\operatorname{Res}_{w=1}L(w,\chi_0)=\varphi(N)/N$, so the residue is $\chi_0(r)\mu(N)/\varphi(N)\cdot\varphi(N)/N=\mu(N)/N$. This proves the poles statement and (3.17); for $r\in G_N$, (3.18) follows by inserting (3.17) into (3.16). $\square$

**Theorem 3.5 (functional equation).** Let $\chi$ be an even character modulo $N$, induced by a primitive even character $\chi^*$ of conductor $f=f_\chi\mid N$. Put
\[
  E_\chi(w):=\prod_{\substack{p\mid N\\ p\nmid f}}
    \big(1-\chi^*(p)p^{-w}\big),
  \qquad L(w,\chi)=E_\chi(w)L(w,\chi^*).
\tag{3.19}
\]
Then
\[
  \boxed{\;
  L(w,\chi)=\frac{E_\chi(w)}{E_{\bar\chi}(1-w)}\,
    \frac{\tau(\chi^*)}{\sqrt f}\,
    \Big(\frac{\pi}{f}\Big)^{w-\frac12}
    \frac{\Gamma\!\big(\frac{1-w}{2}\big)}{\Gamma\!\big(\frac w2\big)}
    \,L(1-w,\bar\chi).
  \;}
\tag{3.20}
\]
(as an identity of meromorphic functions; for the principal character both sides have a simple pole at $w=1$). Consequently, if $\mathbf C_N^*(w)=(C_{r,N}^*(w))_{r\in G_N/\{\pm1\}}$ and
$\mathbf L_N(w)=(L(w,\chi))_{\chi\ \mathrm{even}\bmod N}$, then with
$M_{r,\chi}=\chi(r)\tau(\bar\chi)/\varphi(N)$ one has the meromorphic identity
\[
  \mathbf C_N^*(w)=M_N\,\mathbf L_N(w).
\]
Let $P$ be the permutation matrix $(P\mathbf v)_\chi=v_{\bar\chi}$ and let
$D_N(w)$ be diagonal with entries the ratios $R_\chi(w)$ in (3.20). Then
\[
  \mathbf L_N(w)=D_N(w)\,P\,\mathbf L_N(1-w),
\]
and, whenever all even-character Gauss sums $\tau(\chi)$ are nonzero (in particular
when $N$ is squarefree), $M_N$ is invertible and
\[
  \mathbf C_N^*(w)=M_N\,D_N(w)\,P\,M_N^{-1}\,
     \mathbf C_N^*(1-w).
\tag{3.21}
\]
For general $N$ (where some Gauss sums may vanish, e.g. $\tau(\chi_0)=\mu(N)$ for
non-squarefree $N$) the vector identity is to be read before inverting $M_N$, or on the
subspace of $\mathbf L_N$ spanned by primitive characters; the scalar formula (3.20)
always holds.

**Proof.** For a primitive even character $\chi^*$ of conductor $f$, the completed $L$-function
$\Lambda(w,\chi^*)=(f/\pi)^{w/2}\Gamma(w/2)L(w,\chi^*)$ satisfies the standard functional equation
\[
  \Lambda(w,\chi^*)=\frac{\tau(\chi^*)}{\sqrt f}\,\Lambda(1-w,\bar\chi^*)
\]
(Davenport, *Multiplicative Number Theory*, Ch. 9; Iwaniec–Kowalski, Thm 5.3 with $a=0$). Rearranging gives (3.20) for primitive $\chi$. For imprimitive $\chi$ use
$L(w,\chi)=E_\chi(w)L(w,\chi^*)$ and
$L(1-w,\bar\chi)=E_{\bar\chi}(1-w)L(1-w,\bar\chi^*)$. This gives the scalar identity (3.20), hence the vector identity $\mathbf L_N(w)=D_N(w)P\mathbf L_N(1-w)$, and (3.21) follows from (3.17). When $N$ is squarefree, every even character is induced from a primitive character of conductor $f\mid N$ with $(f,N/f)=1$, so its Gauss sum differs from the nonzero primitive Gauss sum only by a nonzero factor; hence all even-character Gauss sums are nonzero and the Fourier matrix $(\chi(r))$ makes $M_N$ invertible. $\square$

**Example 3.6 ($N=5$).** The even characters mod $5$ are the principal character $\chi_0$ and the Legendre character $\chi_5$; $\tau(\chi_0)=\mu(5)=-1$, $\tau(\chi_5)=\sqrt5$, $\varphi(5)=4$. Thus
\[
  C_{1/5}(w)=\Big(-\frac14+\frac{5^{1-w}}4\Big)\zeta(w)
     +\frac{\sqrt5}{4}L(w,\chi_5),
\tag{3.22}
\]
\[
  C_{2/5}(w)=\Big(-\frac14+\frac{5^{1-w}}4\Big)\zeta(w)
     -\frac{\sqrt5}{4}L(w,\chi_5).
\tag{3.23}
\]
The two functions span the $\mathbb Q(\sqrt5)$-space of even twists of level $5$; their vector satisfies the $2\times2$ functional equation (3.21). At positive even $w=2m$, (3.22) collapses to the rational multiple of $\zeta(2m)$ given by (3.3); at positive odd $w$ it is a combination of $\zeta(w)$ and the non-elementary value $L(w,\chi_5)$ (e.g. $L(3,\chi_5)$ is not known to be elementary). This shows that (3.3) is special to even integer arguments.

---

## 4. Sphere spectral kernels and low-dimensional Green kernels

### 4.1 Spectral zonal kernel on $S^d$

Let $S^d=\{x\in\mathbb R^{d+1}:|x|=1\}$ with its round metric and surface measure $d\sigma$, $|S^d|=\omega_d=2\pi^{(d+1)/2}/\Gamma((d+1)/2)$. Let $\Delta_{S^d}$ be the Laplace–Beltrami operator and $L_s^{(S^d)}:=(-\Delta_{S^d})^{s/2}$ its spectral fractional power. For $d\ge2$ set
\[
  \lambda_l:=l(l+d-1),\quad N_l:=\frac{(2l+d-1)(l+d-2)!}{l!(d-1)!},\qquad l=0,1,2,\dots
\tag{4.1}
\]
(and for $d=1$, $\lambda_l=l^2$, $N_0=1$, $N_l=2$ for $l\ge1$). Let $\{Y_{l,j}\}_{j=1}^{N_l}$ be an orthonormal basis of spherical harmonics of degree $l$ in $L^2(S^d,d\sigma)$.

**Theorem 4.1 (spectral fractional kernel on $S^d$).** For $v>0$, $s>0$ and $x,y\in S^d$,
\[
  H_v^{(s,d)}(x,y):=\sum_{l=0}^\infty e^{-v\lambda_l^{s/2}}
    \sum_{j=1}^{N_l}Y_{l,j}(x)\overline{Y_{l,j}(y)}
\tag{4.2}
\]
converges absolutely and uniformly on $S^d\times S^d$ and is the integral kernel of $e^{-vL_s^{(S^d)}}$. For $\operatorname{Re}\rho>d/2$,
\[
  G_\rho^{(d)}(x,y):=\sum_{l=1}^\infty\lambda_l^{-\rho}
    \sum_{j=1}^{N_l}Y_{l,j}(x)\overline{Y_{l,j}(y)}
\tag{4.3}
\]
converges absolutely and uniformly on $S^d\times S^d$ and satisfies
\[
  (-\Delta_{S^d})^{\rho}G_\rho^{(d)}(\cdot,y)=\delta_y-\frac1{\omega_d}.
\tag{4.4}
\]
In zonal form, with $\theta=\arccos(x\cdot y)$ and $\alpha=(d-1)/2$ (for $d\ge2$; for $d=1$ replace the Gegenbauer ratio by $\cos(l\theta)$),
\[
  H_v^{(s,d)}(x,y)=\frac1{\omega_d}\sum_{l=0}^\infty
     N_l\,e^{-v[l(l+d-1)]^{s/2}}\,
     \frac{C_l^{(\alpha)}(\cos\theta)}{C_l^{(\alpha)}(1)},
\tag{4.5}
\]
\[
  G_\rho^{(d)}(x,y)=\frac1{\omega_d}\sum_{l=1}^\infty
     \frac{N_l}{[l(l+d-1)]^\rho}\,
     \frac{C_l^{(\alpha)}(\cos\theta)}{C_l^{(\alpha)}(1)}
     \qquad(\operatorname{Re}\rho>d/2),
\tag{4.6}
\]
by the spherical-harmonic addition theorem (Stein–Weiss, Ch. IV; DLMF 14.30 and 18.9). For $d=1$ one has $N_0=1$, $N_l=2$ for $l\ge1$, and $C_l^{(-1/2)}(\cos\theta)=\cos(l\theta)$, which recovers the circular kernel of m7.

**Proof.** The eigenfunctions of $-\Delta_{S^d}$ are the spherical harmonics of degree $l$ with eigenvalue $\lambda_l$ and multiplicity $N_l$ (Stein–Weiss, Ch. IV, §2). Since $\lambda_l\sim l^2$ and $N_l\sim 2l^{d-1}/\Gamma(d)$? more precisely $N_l=O(l^{d-1})$, the absolutely convergent kernel $\sum_l e^{-v\lambda_l^{s/2}}\sum_jY_{l,j}(x)\overline{Y_{l,j}(y)}$ defines $e^{-vL_s^{(S^d)}}$ by the spectral theorem and is continuous. For (4.3), $\lambda_l^{-\rho}N_l=O(l^{d-1-2\operatorname{Re}\rho})$, which is summable when $2\operatorname{Re}\rho>d$; termwise application of $L_{2\rho}$ to the zonal eigenfunctions gives (4.4) with zero mean. The zonal forms follow from the addition theorem; for $d=1$ one uses $\cos(l\theta)$ directly and $N_0=1$, $N_l=2$ ($l\ge1$). $\square$

### 4.2 Closed Green kernels on $S^2$ and $S^3$ for order $2$

For $S^2$ and $S^3$ the case $\rho=1$ lies at or below the absolute-convergence threshold $d/2$ of (4.6): for $S^2$, $1=d/2$ is the borderline; for $S^3$, $d/2=3/2>1$. Thus the zonal series (4.6) is **not** absolutely convergent at $\rho=1$: on $S^2$ its zonal terms are $N_l/\lambda_l=(2l+1)/(l(l+1))\sim2/l$, and on $S^3$ they are $N_l/\lambda_l=(l+1)^2/(l(l+2))\to1$. The closed formulas below are therefore proved directly as distributional Green kernels by solving the elliptic equation $(-\Delta_{S^d})G=\delta_y-1/|S^d|$ and normalizing the mean; only after that do they identify the Abel-summed distributional limit of (4.6) at $\rho=1$. Both are classical potential kernels; we record self-contained proofs (which extend m7's circle Green kernel to higher-dimensional spheres).

**Proposition 4.2 (exact Green kernels for $-\Delta$ on $S^2$ and $S^3$).** Let $\theta=\arccos(x\cdot y)\in(0,\pi)$.
1. On $S^2$ (area $4\pi$),
   \[
     \boxed{\;
     G_{(2)}(x,y)=-\frac1{2\pi}\log\!\big(2\sin\tfrac\theta2\big)
       +\frac{2\log2-1}{4\pi}
     \;}
   \tag{4.7}
   \]
   satisfies $-\Delta_{S^2}G_{(2)}=\delta_y-\frac1{4\pi}$ and $\int_{S^2}G_{(2)}\,d\sigma=0$.
2. On $S^3$ (volume $2\pi^2$),
   \[
     \boxed{\;
     G_{(3)}(x,y)=\frac1{4\pi}\Big(1-\frac\theta\pi\Big)\cot\theta
       -\frac1{8\pi^2}
     \;}
   \tag{4.8}
   \]
   (with the continuous value at $\theta=\pi$) satisfies
   $-\Delta_{S^3}G_{(3)}=\delta_y-\frac1{2\pi^2}$ and $\int_{S^3}G_{(3)}\,d\sigma=0$.

**Proof.** Both sides are zonal, so write $G=G(\theta)$ with
\[
  \Delta_{S^2}G=G''+\cot\theta\,G',\qquad
  \Delta_{S^3}G=G''+2\cot\theta\,G'.
\]
For $S^2$, put $f(\theta)=\log(2\sin(\theta/2))$. A direct calculation gives
$f''+\cot\theta f'=-\frac12$, hence
$\Delta_{S^2}G_{(2)}=\frac1{4\pi}$ away from $\theta=0$. Near $\theta=0$,
$G_{(2)}=-\frac1{2\pi}\log\theta+O(1)$; since $\Delta_{\mathbb R^2}\log r=2\pi\delta_0$,
we obtain $\Delta_{S^2}G_{(2)}=-\delta_y+\frac1{4\pi}$, i.e.
$-\Delta_{S^2}G_{(2)}=\delta_y-\frac1{4\pi}$. The mean is zero because
\[
  \int_0^\pi f(\theta)\sin\theta\,d\theta=2\log2-1,
\]
which follows by putting $t=\sin(\theta/2)$ and integrating $\log(2t)\,t\,dt$.

For $S^3$, let $h(\theta)=(1-\theta/\pi)\cot\theta$. One checks
$\Delta_{S^3}(\theta\cot\theta)=-2$ and $\Delta_{S^3}(\cot\theta)=0$, so
$\Delta_{S^3}G_{(3)}=\frac1{2\pi^2}$ away from $\theta=0$. Near $\theta=0$,
$G_{(3)}=\frac1{4\pi\theta}+O(1)$; since the fundamental solution of $-\Delta_{\mathbb R^3}$ is $\frac1{4\pi r}$, we have
$\Delta_{S^3}G_{(3)}=-\delta_y+\frac1{2\pi^2}$. Finally
\[
  \int_0^\pi\Big(1-\frac\theta\pi\Big)\cot\theta\,\sin^2\theta\,d\theta
   =\int_0^\pi\Big(1-\frac\theta\pi\Big)\sin\theta\cos\theta\,d\theta
   =\frac14,
\]
so the choice of constant $-1/(8\pi^2)$ makes $\int_{S^3}G_{(3)}d\sigma=0$. $\square$

**Remark 4.3.** On $S^1$ the analogous Green kernel of $(-\Delta_{S^1})^{s/2}$ is the polylogarithm $G_s(x)=2(2\pi)^{-s}\operatorname{Re}\operatorname{Li}_s(e^{2\pi ix})+$ constant (m7, §4); $S^1$ is the only sphere where the general-$s$ Green kernel is a polylogarithm. For $d\ge4$ closed forms in elementary functions for $(-\Delta_{S^d})^{-1}$ are hypergeometric (Legendre functions); the absolutely convergent spectral formula (4.6) (valid for $\operatorname{Re}\rho>d/2$) is the general exact statement proved here. At the exceptional orders $\rho\le d/2$ one needs the distributional Green kernel separately, as done above for $S^2,S^3$ at $\rho=1$; in particular the series (4.6) must not be used as an absolutely convergent series there.

---

## 5. Proof status and what remains open

**Proved unconditionally in this report.**
- Theorem 1.1: $d$-dimensional Poisson/fractional theta identity.
- Theorem 1.2: periodic Riesz kernel and rational-point evaluation (1.9).
- Theorem 1.3: entire continuation of the twisted Epstein zeta $E_\alpha$ and universal values $E_\alpha(0)=-1$, $E_\alpha(-2k)=0$.
- Theorem 1.5: Mellin–Barnes cusp expansion (1.20)–(1.21) in any dimension for nonzero twist.
- Lemma 2.1, Theorem 2.2, Corollary 2.3: exact CM evaluation of the half-twist square-torus series in terms of $\zeta(s)\beta(s)$ and all special values.
- Theorem 3.1: complete table of $C_{r/N}$ at nonpositive integers, $w=1$ and positive even integers; sign nonvanishing at negative odd integers.
- Theorem 3.3: traces and norm formula.
- Theorem 3.4–3.5: character/Gauss-sum decomposition and functional equation.
- Theorem 4.1 and Proposition 4.2: spherical spectral kernel (absolutely convergent for $v>0$ and for $\operatorname{Re}\rho>d/2$), and closed distributional Green kernels on $S^2,S^3$ at order $2$.

**Not addressed / remains open.**
- Closed elementary forms for the spectral fractional Green kernel on $S^d$ for general $s$ and $d\ge4$ (and for $S^2,S^3$ with non-integer $s$); only the spectral representation (4.6) and the order-2 cases $S^2,S^3$ are given.
- Arithmetic/transcendence nature of $C_{r/N}(w)$ at positive odd integers $w\ge3$ for $N$ with even nonprincipal Dirichlet characters (e.g. $L(3,\chi_5)$ in (3.22)); we only give the exact Dirichlet $L$-decomposition.
- Rational or complex twist $E_\alpha(w)$ in $d\ge2$ beyond the two half-twists of the square torus; no general closed form is claimed.
- The order of vanishing of $C_{r/N}$ at $w=-2k$ is not claimed in general (for $N=2,3,4,6$ it is simple when the scalar factor is nonzero).
- Zeta-regularized determinants of fractional GJMS operators are not treated here (a separate direction).

---

## 6. Verification

`verify.py` uses mpmath at 50–60 decimal digits, fixed loops, no randomness. It checks:
- (1.2)–(1.3) and (1.11)–(1.13) numerically in $d=2$;
- (1.18) for several $(\alpha,d)$ via the regularized integral (1.17), and the vertical decay (1.18a) at complex $w$;
- (1.20)–(1.21) and the CM formulas (2.5), (2.10) against direct lattice sums and theta integrals;
- (3.3)–(3.5), (3.11)–(3.14), (3.17) and (3.20) for several $N,r,m,w$, including the residue $\mu(N)/N$ of $C_{r,N}^*$ at $w=1$ and the non-unit restriction in (3.18);
- (4.7)–(4.8) (Laplacian, singularity coefficient and zero mean).

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.
