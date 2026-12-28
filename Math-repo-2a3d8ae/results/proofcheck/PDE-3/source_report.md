# Bessel-tempered fractional heat equations: exact subordination, sharp exponential tails, moments and spectral thresholds

**Member:** m2 (swarm `smy3j7b6h`)  
**Status:** self-contained derivation; all numbered statements are proved below using standard classical inputs identified in `references.md` (Bernstein subordination, Pollard's stable-density series, a classical Bessel integral and positivity of the Dirichlet heat kernel). The report makes no literature-priority or physical-replacement claim.

## 0. Scope and summary of results

Let $d\ge 1$, $0<s<1$ and $\lambda\ge 0$. On $\mathbb R^d$ we study the **Bessel-tempered (mass-tempered) fractional Laplacian**
$$
L_{\lambda,s}:=(\lambda^2-\Delta)^s-\lambda^{2s},
\qquad
\widehat{L_{\lambda,s}u}(\xi)=\bigl[(\lambda^2+|\xi|^2)^s-\lambda^{2s}\bigr]\hat u(\xi),
$$
and the associated linear heat equation $\partial_t u+L_{\lambda,s}u=0$. For $\lambda=0$ this is the usual fractional Laplacian $(-\Delta)^s$; for $\lambda>0$ it is a different operator from multiplying the Riesz jump kernel by $e^{-\lambda|x|}$ (the symbol is specified explicitly above and is used everywhere). We also study its spectral Dirichlet version on the interval $(0,\pi)$.

The exact results established here are:

1. **Subordination and positivity (Theorem 2.3).** $e^{-tL_{\lambda,s}}$ is a positivity-preserving Markov semigroup, its heat kernel $p_{\lambda,t}$ is a smooth probability density given by a positive Gaussian mixture, and its law is an exponential tilt of the stable subordinator law. Exact scaling identities hold.
2. **Sharp exponential tail with exact constant (Theorem 4.2).** For every $\lambda>0$, $d\ge1$, $0<s<1$, $t>0$,
   $$
   p_{\lambda,t}(x)\sim C_{d,s}(\lambda,t)\,e^{-\lambda|x|}|x|^{-(d+1)/2-s},
   \qquad |x|\to\infty,
   $$
   with $C_{d,s}(\lambda,t)$ explicit in (4.5).
3. **Untempered polynomial tail and transition (Theorem 4.3).** At $\lambda=0$,
   $$
   p_{0,t}(x)\sim C_{0,d,s}\,t\,|x|^{-d-2s},
   \qquad C_{0,d,s}=\frac{s\,2^{2s}\Gamma(d/2+s)}{\pi^{d/2}\Gamma(1-s)}.
   $$
   Thus $\int_{\mathbb R^d}|x|^q p_{0,t}(x)\,dx<\infty$ exactly when $0\le q<2s$, whereas for every $\lambda>0$ all polynomial moments are finite (Theorem 5.2).
4. **Sharp exponential-moment radius and endpoint criterion (Theorem 5.3).** For $\lambda>0$,
   $$
   \int_{\mathbb R^d}e^{b|x|}p_{\lambda,t}(x)\,dx<\infty
   $$
   for every $0\le b<\lambda$, diverges for every $b>\lambda$, and at the endpoint $b=\lambda$ it is finite **iff** $s>(d-1)/2$. (Hence at $b=\lambda$: always finite in $d=1$, finite in $d=2$ iff $s>1/2$, never finite in $d\ge3$.)
5. **Exact moment identities (Theorem 5.1).** For $\lambda>0$ all even moments exist and are given by derivatives of $\exp(-t[(\lambda^2+|\xi|^2)^s-\lambda^{2s}])$; in $d=1$ explicit formulas for $m_2,m_4,m_6$ are given in (5.3).
6. **Explicit closed-form solution at $s=1/2$ (Theorem 6.1).** In $d=1$, $\lambda>0$,
   $$
   p_{\lambda,t}(x)=\frac{e^{t\lambda}\lambda t}{\pi\sqrt{x^2+t^2}}\,
   K_1\!\bigl(\lambda\sqrt{x^2+t^2}\bigr),
   $$
   where $K_1$ is the modified Bessel function. Its asymptotic recovers the general constant in (4.5).
7. **Bounded interval spectral problem (Theorem 7.1).** On $(0,\pi)$ with Dirichlet boundary conditions, the tempered spectral operator has eigenvalues $\mu_n(\lambda)=(\lambda^2+n^2)^s-\lambda^{2s}$, positive semigroup, explicit eigenmode solutions, exact principal eigenvalue $\mu_1(\lambda)$, and explicit small- and large-$\lambda$ asymptotics.

Numerical checks of every closed constant, moment formula, tail profile and eigenvalue asymptotics are in `verify_tempered.py` and `verification_output.txt`.

---

## 1. Definitions, normalizations, branch choices, spaces and boundary conditions

### 1.1 Fourier convention and the whole-space operator

For $f\in L^1(\mathbb R^d)$ (and by extension in $L^2$ through the usual unitary transform),
$$
\hat f(\xi)=\int_{\mathbb R^d}e^{-ix\cdot\xi}f(x)\,dx,
\qquad
f(x)=\frac{1}{(2\pi)^d}\int_{\mathbb R^d}e^{ix\cdot\xi}\hat f(\xi)\,d\xi .
$$
Then $-\Delta$ corresponds to $|\xi|^2$. For $\lambda\ge0$, $0<s<1$, define $L_{\lambda,s}$ by
$$
\widehat{L_{\lambda,s}u}(\xi)=\psi_{\lambda,s}(\xi)\hat u(\xi),
\qquad
\psi_{\lambda,s}(\xi):=(\lambda^2+|\xi|^2)^s-\lambda^{2s},
$$
where for $w\ge0$ the power $w^s$ is the positive real power (equivalently the principal branch $w^s=e^{s(\log|w|+i\arg w)}$ with $\arg\in(-\pi,\pi)$ when extended to $\mathbb C\setminus(-\infty,0]$). Since $0<s<1$, $\psi_{\lambda,s}(\xi)\ge0$ and $\psi_{\lambda,s}(\xi)=|\xi|^{2s}(1+o(1))$ as $|\xi|\to\infty$. The operator is nonnegative self-adjoint on $L^2(\mathbb R^d)$ with domain
$$
D(L_{\lambda,s})=H^{2s}(\mathbb R^d),
\qquad
\text{form domain }H^s(\mathbb R^d),
$$
and $\psi_{\lambda,s}(\xi)>0$ for $\xi\ne0$ (for every $\lambda\ge0$). For $\lambda=0$, $L_{0,s}=(-\Delta)^s$.

The Cauchy problem is
$$
\partial_t u+L_{\lambda,s}u=0 \quad (t>0),\qquad u(\cdot,0)=f,
$$
understood in the $L^2$ (or $L^1$/bounded continuous, according to $f$) mild sense
$$
u(t)=e^{-tL_{\lambda,s}}f.
$$
The fundamental solution $p_{\lambda,t}$ is defined by
$$
\widehat{p_{\lambda,t}}(\xi)=e^{-t\psi_{\lambda,s}(\xi)},\qquad
p_{\lambda,t}\in L^1(\mathbb R^d),\qquad \int_{\mathbb R^d}p_{\lambda,t}(x)\,dx=1 .
$$
Thus $u(t,x)=(p_{\lambda,t}*f)(x)$ whenever the convolution is defined (for instance $f\in L^1$ or $f\in L^2$).

### 1.2 Spectral Dirichlet operator on an interval

Let $\Omega=(0,\pi)$ and let $A=-\partial_x^2$ be the Dirichlet Laplacian:
$$
D(A)=H^2(0,\pi)\cap H_0^1(0,\pi),\qquad
A\phi_n=n^2\phi_n,\qquad
\phi_n(x)=\sqrt{\frac{2}{\pi}}\sin(nx),\quad n=1,2,\dots,
$$
with orthonormal basis $\{\phi_n\}$ of $L^2(0,\pi)$. For $\lambda\ge0$ and $0<s<1$, define the **spectral Bessel-tempered fractional Laplacian** by functional calculus:
$$
B_{\lambda,s}:=(\lambda^2+A)^s-\lambda^{2s},
\qquad
B_{\lambda,s}\phi_n=\mu_n(\lambda)\phi_n,\qquad
\mu_n(\lambda):=(\lambda^2+n^2)^s-\lambda^{2s}.
$$
Its domain and form domain are
$$
D(B_{\lambda,s})=\Bigl\{f=\sum_{n\ge1}f_n\phi_n\in L^2(0,\pi):
\sum_{n\ge1}\mu_n(\lambda)^2|f_n|^2<\infty\Bigr\},
\quad
f_n=\langle f,\phi_n\rangle_{L^2},
$$
$$
\mathcal Q(B_{\lambda,s})=\Bigl\{f:\sum_{n\ge1}\mu_n(\lambda)|f_n|^2<\infty\Bigr\}.
$$
The boundary condition is the **spectral Dirichlet condition**: functions in $D(A)$ vanish at $x=0,\pi$, and $B_{\lambda,s}$ is defined through the Dirichlet eigenbasis. The evolution is
$$
\partial_t u+B_{\lambda,s}u=0\quad (t>0),\qquad u(0)=f,\qquad
u(x,t)=\sum_{n\ge1}f_n e^{-t\mu_n(\lambda)}\phi_n(x).
$$
At $\lambda=0$ this is the usual spectral fractional Laplacian $A^s$; for $\lambda>0$ it is its Bessel-tempered version. (No integral/restricted fractional Laplacian on a bounded domain is used in this report; the operator on $(0,\pi)$ is explicitly the spectral one.)

### 1.3 Dimensional consistency

If length has unit $L$, then $[x]=L$, $[\xi]=[\lambda]=L^{-1}$, $[\psi_{\lambda,s}]=L^{-2s}$, $[t]=L^{2s}$ (so $t\psi_{\lambda,s}$ is dimensionless) and $[p_{\lambda,t}]=L^{-d}$. The constants below have the matching dimensions:
- In (4.5), $[C_{d,s}(\lambda,t)]=L^{s-(d-1)/2}$, and multiplying by the dimensionless factor $e^{-\lambda|x|}$ and by $|x|^{-(d+1)/2-s}$ (dimension $L^{-(d+1)/2+s}$) gives $L^{-d}$.
- In (4.6), $[C_{0,d,s}t]=L^{2s}$, and multiplying by $|x|^{-d-2s}$ gives $L^{-d}$.
- $m_2=\int x^2p_{\lambda,t}\,dx$ has dimension $L^2$: indeed $[s t\lambda^{2s-2}]=L^{2s}L^{2-2s}=L^2$; the two terms in $m_4$ have dimension $L^4$; the three terms in $m_6$ have dimension $L^6$.
- The exponential-moment parameter $b$ has dimension $L^{-1}$, so the threshold $b=\lambda$ is dimensionally consistent.
- On $(0,\pi)$ with $x$ measured in units of length, $[A]=L^{-2}$ and $[\mu_n(\lambda)]=L^{-2s}$.

---

## 2. Subordination, positivity and exact scaling

### Lemma 2.1 (Bernstein representation of the symbol)

For every $\lambda\ge0$, $0<s<1$ and $\xi\in\mathbb R^d$,
$$
(\lambda^2+|\xi|^2)^s-\lambda^{2s}
=
\frac{s}{\Gamma(1-s)}
\int_0^\infty
\bigl(1-e^{-u|\xi|^2}\bigr)e^{-\lambda^2u}\,u^{-1-s}\,du .
\tag{2.1}
$$

**Proof.** For $b\ge0$,
$$
\int_0^\infty (1-e^{-bt})t^{-1-s}\,dt
=\frac{\Gamma(1-s)}{s}\,b^s,
$$
which follows by integration by parts and the definition of $\Gamma$ (for $b=0$ both sides are $0$). Taking $b=\lambda^2+|\xi|^2$ and subtracting the identity at $b=\lambda^2$ yields
$$
\frac{s}{\Gamma(1-s)}
\int_0^\infty
\bigl(e^{-\lambda^2t}-e^{-(\lambda^2+|\xi|^2)t}\bigr)t^{-1-s}\,dt
=(\lambda^2+|\xi|^2)^s-\lambda^{2s},
$$
which is (2.1). The integral converges absolutely: near $t=0$ the difference is $O(|\xi|^2t)$ and $t^{-s}$ is integrable since $s<1$; at $t\to\infty$ the factor $e^{-\lambda^2t}$ gives integrability (and for $\lambda=0$ the factor $1-e^{-|\xi|^2t}$ stays bounded). $\square$

The integrand is nonnegative, so $\psi_{\lambda,s}$ is a Bernstein function of $|\xi|^2$. Define
$$
\rho_{\lambda,s}(u):=\frac{s}{\Gamma(1-s)}e^{-\lambda^2u}u^{-1-s},\qquad u>0.
\tag{2.2}
$$
By the Lévy–Khintchine theorem for subordinators, there exists a subordinator $(S_t)_{t\ge0}$ with Laplace exponent $\psi_{\lambda,s}$:
$$
\mathbb E\,e^{-a S_t}=e^{-t\psi_{\lambda,s}(a)}
=e^{-t[(\lambda^2+a)^s-\lambda^{2s}]},\qquad a\ge0.
\tag{2.3}
$$
Let $\mu_{\lambda,t}$ denote the law of $S_t$ on $[0,\infty)$; it is a probability measure (put $a=0$ in (2.3)). For $\lambda=0$, $S_t$ is the standard $s$-stable subordinator with Laplace transform $e^{-ta^s}$.

### Lemma 2.2 (Exponential tilt of the subordinator law)

Let $q_t(u)$ be the density of the standard $s$-stable subordinator $S_t$ at $\lambda=0$. Then for every $\lambda>0$ and $t>0$,
$$
\mu_{\lambda,t}(du)=e^{t\lambda^{2s}}e^{-\lambda^2 u}q_t(u)\,du .
\tag{2.4}
$$

**Proof.** Both sides are finite positive measures on $[0,\infty)$. For every $a\ge0$, the right-hand side has Laplace transform
$$
\int_0^\infty e^{-au}e^{t\lambda^{2s}}e^{-\lambda^2u}q_t(u)\,du
=e^{t\lambda^{2s}}e^{-t(a+\lambda^2)^s}
=e^{-t[(\lambda^2+a)^s-\lambda^{2s}]},
$$
which equals the Laplace transform (2.3) of $\mu_{\lambda,t}$. By uniqueness of the Laplace transform of finite measures on $[0,\infty)$, (2.4) follows. $\square$

### Theorem 2.3 (Positive Gaussian mixture, maximum principle and scaling)

Let $0<s<1$, $\lambda\ge0$, $t>0$, and let
$$
g_u(x):=(4\pi u)^{-d/2}\exp\!\Bigl(-\frac{|x|^2}{4u}\Bigr),\qquad u>0,
$$
be the Fourier-heat kernel, characterized by $\hat g_u(\xi)=e^{-u|\xi|^2}$. Then:

**(a)** The fundamental solution is the Gaussian mixture
$$
p_{\lambda,t}(x)=\int_0^\infty g_u(x)\,\mu_{\lambda,t}(du)
=e^{t\lambda^{2s}}\int_0^\infty g_u(x)e^{-\lambda^2u}q_t(u)\,du
\quad (\lambda>0).
\tag{2.5}
$$
It is a smooth, strictly positive probability density on $\mathbb R^d$.

**(b)** For every $f\in L^1(\mathbb R^d)$ (or $f\in L^2(\mathbb R^d)$ by density) with $f\ge0$ a.e.,
$$
u(x,t)=\int_0^\infty (g_u*f)(x)\,\mu_{\lambda,t}(du)\ge0 .
\tag{2.6}
$$
Consequently $e^{-tL_{\lambda,s}}$ is positivity preserving; it is also an $L^\infty$-contraction:
$\|u(t)\|_\infty\le\|f\|_\infty$ for $f\in L^\infty\cap L^1$. In particular comparison holds: if $f_1\le f_2$ a.e., then $u_1(t)\le u_2(t)$ a.e.

**(c)** Exact scaling identities hold:
$$
p_{\lambda,t}(x)=\lambda^d p_{1,\lambda^{2s}t}(\lambda x)\quad (\lambda>0),
\qquad
p_{0,t}(x)=t^{-d/(2s)}p_{0,1}\bigl(x\,t^{-1/(2s)}\bigr).
\tag{2.7}
$$

**(d)** As $\lambda\downarrow0$, $p_{\lambda,t}(x)\to p_{0,t}(x)$ for every $x\in\mathbb R^d$ and in $L^1(\mathbb R^d)$.

**Proof.** (a) Taking Fourier transforms in (2.5), using the Fourier characterization of $g_u$ and (2.3),
$$
\widehat{p_{\lambda,t}}(\xi)
=\int_0^\infty e^{-u|\xi|^2}\,\mu_{\lambda,t}(du)
=\mathbb E\,e^{-|\xi|^2S_t}
=e^{-t\psi_{\lambda,s}(\xi)},
$$
which is the defining multiplier. The Gaussian mixture is nonnegative; it integrates to $1$ because $\mu_{\lambda,t}$ is a probability measure and $\int g_u=1$. Strict positivity and smoothness follow from (2.5) and $q_t(u)>0$ for all $u>0$ (see Lemma 3.1), or from analyticity of the Fourier multiplier in a neighborhood of the real axis for $\lambda>0$ and standard convolution arguments for $\lambda=0$; in both cases the Gaussian factor gives smoothness after splitting $u\in(0,1]$ and $u\ge1$.

(b) The subordinator representation of the Fourier multiplier gives, for $f\in L^1$,
$$
u(\cdot,t)=\int_0^\infty (g_u*f)\,\mu_{\lambda,t}(du),
$$
because both sides have Fourier transform $e^{-t\psi_{\lambda,s}}\hat f$. Since $g_u*f\ge0$ when $f\ge0$, (2.6) follows. The $L^\infty$ bound follows from $\int p_{\lambda,t}=1$ and Young's convolution inequality.

(c) Directly via Fourier: the Fourier transform of the right-hand side of the first identity is
$$
\int_{\mathbb R^d}e^{-ix\cdot\xi}\lambda^d p_{1,\lambda^{2s}t}(\lambda x)\,dx
=\hat p_{1,\lambda^{2s}t}(\xi/\lambda)
=\exp\!\Bigl(-\lambda^{2s}t\bigl[(1+|\xi|^2/\lambda^2)^s-1\bigr]\Bigr)
=e^{-t[(\lambda^2+|\xi|^2)^s-\lambda^{2s}]},
$$
which equals $\widehat{p_{\lambda,t}}(\xi)$. The $\lambda=0$ identity follows similarly from $\hat p_{0,t}(\xi)=e^{-t|\xi|^{2s}}$.

(d) For real $\xi$, $\psi_{\lambda,s}(\xi)\to|\xi|^{2s}$ as $\lambda\downarrow0$, hence $e^{-t\psi_{\lambda,s}(\xi)}\to e^{-t|\xi|^{2s}}$. For $0\le\lambda\le1$ and $y=\lambda^2\in[0,1]$, the map $y\mapsto(y+|\xi|^2)^s-y^s$ is decreasing (its derivative is $s[(y+|\xi|^2)^{s-1}-y^{s-1}]<0$ for $s<1$), so
$$
0\le e^{-t\psi_{\lambda,s}(\xi)}\le e^{-t[(1+|\xi|^2)^s-1]}.
$$
The dominating function is integrable in $\xi$ (it is bounded on $|\xi|\le1$ and decays like $e^{-t|\xi|^{2s}}$ at infinity). Therefore dominated convergence in the Fourier inversion formula gives $p_{\lambda,t}(x)\to p_{0,t}(x)$ for every $x\in\mathbb R^d$. Since all $p_{\lambda,t}$ and $p_{0,t}$ are nonnegative probability densities, Scheffé's lemma then gives convergence in $L^1(\mathbb R^d)$. $\square$

### Remark 2.4 (Why positivity is nontrivial here)

For $0<s<1$, the symbol $\psi_{\lambda,s}$ is a Bernstein function of $|\xi|^2$, so even for $\lambda>0$ the semigroup is positivity preserving despite the presence of the negative term $-\lambda^{2s}$. On a bounded interval the analogous positivity statement is proved in Theorem 7.1 via the same subordination, not by sign alternation of eigenfunctions.

---

## 3. The stable subordinator density: classical input

The following classical result is due to Pollard (the series representation of the stable density); we record it with the exact form and consequences used below.

### Lemma 3.1 (Pollard series and tail of the $s$-stable subordinator)

Let $0<s<1$, $t>0$, and let $q_t$ be the density of the subordinator $S_t$ with Laplace transform $\mathbb E e^{-aS_t}=e^{-ta^s}$. Then for every $u>0$,
$$
q_t(u)=\frac{1}{\pi u}\sum_{k=1}^{\infty}(-1)^{k+1}
\frac{\Gamma(ks+1)}{k!}\sin(\pi ks)
\left(\frac{t}{u^s}\right)^k .
\tag{3.1}
$$
The series converges absolutely for every $u>0$ (indeed it is entire in $z=t/u^s$). Moreover $q_t(u)>0$, $\int_0^\infty q_t(u)\,du=1$, there exists $C_t<\infty$ such that
$$
0\le q_t(u)\le C_t(1+u)^{-1-s}\qquad (u>0),
\tag{3.2}
$$
and, as $u\to\infty$,
$$
q_t(u)=\frac{s\,t}{\Gamma(1-s)}\,u^{-1-s}+O_t(u^{-1-2s}).
\tag{3.3}
$$

**Proof (classical; included for completeness of the asymptotic).** Formula (3.1) is Pollard's series; it may be obtained by Laplace inversion of $e^{-ta^s}$ and reflection formula $1/\Gamma(-ks)=-\Gamma(ks+1)\sin(\pi ks)/\pi$. Absolute convergence follows from Stirling's formula: for fixed $z>0$,
$$
\frac{\Gamma(ks+1)}{k!}\,z^k
=\exp\!\bigl(-(1-s)k\log k+O(k)\bigr)\cdot z^k,
$$
whose series converges (and in fact has infinite radius of convergence in $z$). Positivity and total mass $1$ are the classical properties of the stable subordinator law. The bound (3.2) follows from (3.1) for $u\ge u_0$ (with $|z|\le z_0$) and from continuity and vanishing of $q_t$ at $0$ for $u\le u_0$; the large-$u$ expansion (3.3) is the $k=1$ term of (3.1), namely
$$
\frac{\Gamma(s+1)\sin(\pi s)}{\pi}u^{-1-s}\,t
=\frac{s\,\Gamma(s)\sin(\pi s)}{\pi}\,t\,u^{-1-s}
=\frac{s\,t}{\Gamma(1-s)}\,u^{-1-s},
$$
using $\Gamma(s)\Gamma(1-s)=\pi/\sin(\pi s)$, while all terms $k\ge2$ are bounded by $C u^{-1-2s}$ for large $u$. $\square$

Numerical check: `verify_tempered.py` §2 compares (3.1) with high-precision Talbot Laplace inversion (relative errors below $10^{-60}$ for the tested $s$) and checks the ratio to (3.3) at $u=20,100,500$.

---

## 4. Sharp tail asymptotics for the tempered and untempered kernels

We first record the elementary Laplace-type lemma used in both cases.

### Lemma 4.1 (Laplace asymptotics)

Let $d\ge1$ and $0<s<1$. Let $A:(0,\infty)\to[0,\infty)$ be measurable and satisfy
$$
A(u)\le C(1+u)^{-1-s}\quad(u>0),
\qquad
A(u)=c\,u^{-1-s}(1+o(1))\quad(u\to\infty)
\tag{4.1}
$$
for some constants $C,c>0$.

**(i)** For every $\lambda>0$, as $r\to\infty$,
$$
\int_0^\infty (4\pi u)^{-d/2}e^{-r^2/(4u)-\lambda^2u}A(u)\,du
\sim
c\,(4\pi)^{-d/2}(2\lambda)^{\frac d2+1+s}
\sqrt{\frac{\pi}{2\lambda^3}}\;
e^{-\lambda r}r^{-\frac d2-s-\frac12}.
\tag{4.2}
$$

**(ii)** For $\lambda=0$, as $r\to\infty$,
$$
\int_0^\infty (4\pi u)^{-d/2}e^{-r^2/(4u)}A(u)\,du
\sim
c\,(4\pi)^{-d/2}4^{\frac d2+s}\Gamma\!\Bigl(\frac d2+s\Bigr)\,
r^{-d-2s}.
\tag{4.3}
$$

**Proof.** (i) Put $u=rv$ and
$$
\phi(v):=\frac{1}{4v}+\lambda^2v,\qquad v>0.
$$
Then $\phi$ has a unique minimum at
$$
v_0=\frac{1}{2\lambda},\qquad \phi(v_0)=\lambda,\qquad \phi''(v_0)=\frac{1}{2v_0^3}=4\lambda^3.
$$
The integral equals
$$
(4\pi)^{-d/2}r^{1-d/2}\int_0^\infty v^{-d/2}e^{-r\phi(v)}A(rv)\,dv.
$$
On any fixed compact interval inside $(0,\infty)$, $A(rv)=c(rv)^{-1-s}(1+o(1))$ uniformly as $r\to\infty$. Hence
$$
A(rv)=c\,r^{-1-s}v^{-1-s}(1+o(1))
$$
uniformly on a neighborhood of $v_0$. Setting $v=v_0+r^{-1/2}w$ and using $\phi(v_0+r^{-1/2}w)=\lambda+\tfrac12\phi''(v_0)r^{-1}w^2+O(r^{-3/2}w^3)$ gives, by the standard Laplace method (or dominated convergence on $|w|\le \delta r^{1/2}$),
$$
\int_0^\infty v^{-d/2}e^{-r\phi(v)}A(rv)\,dv
\sim
c\,r^{-1-s}e^{-r\lambda}v_0^{-d/2-1-s}
\sqrt{\frac{2\pi}{r\phi''(v_0)}}.
$$
Because $\phi(v)-\phi(v_0)\ge c_\delta>0$ on $|v-v_0|\ge\delta$ and $A(rv)\le C(1+rv)^{-1-s}$ with the integral over $v$ away from $v_0$ exponentially or integrably small, this yields (4.2) after inserting $\phi''(v_0)=4\lambda^3$:
$$
(4\pi)^{-d/2}r^{1-d/2}\cdot c r^{-1-s}e^{-\lambda r}v_0^{-d/2-1-s}\sqrt{\frac{2\pi}{r\cdot 4\lambda^3}}
=c(4\pi)^{-d/2}(2\lambda)^{d/2+1+s}\sqrt{\frac{\pi}{2\lambda^3}}\,
e^{-\lambda r}r^{-d/2-s-1/2}.
$$
(ii) Put $u=r^2v$. Then $e^{-r^2/(4u)}=e^{-1/(4v)}$ and
$$
\int_0^\infty (4\pi u)^{-d/2}e^{-r^2/(4u)}A(u)\,du
=(4\pi)^{-d/2}r^{2-d}\int_0^\infty v^{-d/2}e^{-1/(4v)}A(r^2v)\,dv.
$$
By (4.1) and dominated convergence ($A(r^2v)\le C$ and $v^{-d/2}e^{-1/(4v)}\in L^1(0,\infty)$; for $v\ge1$ use the decay $A(r^2v)\le C(r^2v)^{-1-s}$), we obtain
$$
\int_0^\infty v^{-d/2}e^{-1/(4v)}A(r^2v)\,dv
\sim c\,r^{-2-2s}\int_0^\infty v^{-d/2-1-s}e^{-1/(4v)}\,dv.
$$
With $w=1/(4v)$,
$$
\int_0^\infty v^{-d/2-1-s}e^{-1/(4v)}\,dv
=4^{d/2+s}\Gamma\!\Bigl(\frac d2+s\Bigr),
$$
and (4.3) follows. $\square$

### Theorem 4.2 (Sharp exponential tail for $\lambda>0$)

Let $0<s<1$, $\lambda>0$, $t>0$, $d\ge1$. Then for $r=|x|\to\infty$,
$$
p_{\lambda,t}(x)
=C_{d,s}(\lambda,t)\,e^{-\lambda r}r^{-\frac{d+1}{2}-s}\bigl(1+o(1)\bigr),
\tag{4.4}
$$
where
$$
\boxed{\;
C_{d,s}(\lambda,t)
:=\frac{s\,t}{\Gamma(1-s)}\,
2^{\,s+\frac{1-d}{2}}\,
\pi^{\,\frac{1-d}{2}}\,
\lambda^{\,s+\frac{d-1}{2}}\,
e^{\,t\lambda^{2s}} .
\;}
\tag{4.5}
$$

**Proof.** By the tilt formula (2.4) and (2.5),
$$
p_{\lambda,t}(x)
=e^{t\lambda^{2s}}\int_0^\infty (4\pi u)^{-d/2}e^{-r^2/(4u)-\lambda^2u}q_t(u)\,du.
$$
Apply Lemma 4.1(i) with $A=q_t$ and $c=st/\Gamma(1-s)$ (Lemma 3.1). This gives
$$
p_{\lambda,t}(x)\sim e^{t\lambda^{2s}}\frac{st}{\Gamma(1-s)}(4\pi)^{-d/2}(2\lambda)^{\frac d2+1+s}
\sqrt{\frac{\pi}{2\lambda^3}}\;e^{-\lambda r}r^{-\frac d2-s-\frac12}.
$$
Simplifying the power of $2$, $\pi$ and $\lambda$ gives
$$
2^{-d}\,(2\lambda)^{\frac d2+1+s}\,2^{-1/2}\lambda^{-3/2}
=2^{\,s+(1-d)/2}\lambda^{\,s+(d-1)/2},
\qquad
\pi^{-d/2}\pi^{1/2}=\pi^{(1-d)/2},
$$
which is (4.5). The radial function $p_{\lambda,t}$ depends only on $r=|x|$, so the statement holds uniformly for all $|x|\to\infty$. $\square$

### Theorem 4.3 (Polynomial tail at $\lambda=0$)

For $0<s<1$, $t>0$, $d\ge1$, as $|x|\to\infty$,
$$
p_{0,t}(x)=C_{0,d,s}\,t\,|x|^{-d-2s}\bigl(1+o(1)\bigr),
\qquad
\boxed{\;C_{0,d,s}:=\frac{s\,2^{2s}\Gamma(\frac d2+s)}{\pi^{d/2}\Gamma(1-s)}.\;}
\tag{4.6}
$$

**Proof.** At $\lambda=0$, (2.3)–(2.5) give
$$
p_{0,t}(x)=\int_0^\infty (4\pi u)^{-d/2}e^{-|x|^2/(4u)}q_t(u)\,du.
$$
Apply Lemma 4.1(ii) with $A=q_t$, $c=st/\Gamma(1-s)$:
$$
p_{0,t}(x)\sim \frac{st}{\Gamma(1-s)}(4\pi)^{-d/2}4^{d/2+s}\Gamma\!\Bigl(\frac d2+s\Bigr)r^{-d-2s}.
$$
Since $(4\pi)^{-d/2}4^{d/2+s}=2^{-d}\pi^{-d/2}2^{d+2s}=2^{2s}\pi^{-d/2}$, (4.6) follows. $\square$

### Corollary 4.4 (Exact consistency checks)

1. At $d=1$ and $s=1/2$, Theorem 6.1 below gives the closed form
   $p_{\lambda,t}(x)=\dfrac{e^{t\lambda}\lambda t}{\pi\sqrt{x^2+t^2}}K_1(\lambda\sqrt{x^2+t^2})$.
   Using $K_1(z)\sim\sqrt{\pi/(2z)}e^{-z}$ as $z\to\infty$, its tail constant is
   \(t\sqrt{\lambda/(2\pi)}e^{t\lambda}\), which equals (4.5) for $d=1,s=1/2$.
2. At $d=1,s=1/2,\lambda=0$, the same formula gives $p_{0,t}(x)=t/[\pi(x^2+t^2)]\sim (t/\pi)x^{-2}$, in agreement with (4.6) since $C_{0,1,1/2}=1/\pi$.
3. Numerical verification of (4.4), (4.5), (4.6) for several $d,s$ is in §4–§5 of `verification_output.txt`.

---

## 5. Moments and sharp integrability thresholds

### Theorem 5.1 (Exact moments for $\lambda>0$)

Let $\lambda>0$, $t>0$, $0<s<1$ and $d\ge1$. Then all polynomial moments of $p_{\lambda,t}$ are finite. For every multi-index $\alpha\in\mathbb N_0^d$,
$$
\int_{\mathbb R^d}x^\alpha p_{\lambda,t}(x)\,dx
=i^{|\alpha|}\left.\partial_\xi^\alpha
\exp\!\left(-t\bigl[(\lambda^2+|\xi|^2)^s-\lambda^{2s}\bigr]\right)\right|_{\xi=0}.
\tag{5.1}
$$
In particular odd moments vanish, and
$$
\int_{\mathbb R^d}|x|^2p_{\lambda,t}(x)\,dx=2dst\,\lambda^{2s-2}.
\tag{5.2}
$$
For $d=1$, writing $m_k(t):=\int_{\mathbb R}x^kp_{\lambda,t}(x)\,dx$, one has $m_{2k+1}=0$, and
$$
\begin{aligned}
m_2(t)&=2st\,\lambda^{2s-2},\\
m_4(t)&=12s(1-s)t\,\lambda^{2s-4}
      +12s^2t^2\,\lambda^{4s-4},\\
m_6(t)&=120s(1-s)(2-s)t\,\lambda^{2s-6}
      +360s^2(1-s)t^2\,\lambda^{4s-6}
      +120s^3t^3\,\lambda^{6s-6}.
\end{aligned}
\tag{5.3}
$$
More generally, for $d=1$,
$$
\int_{\mathbb R}x^{2k}p_{\lambda,t}(x)\,dx
=(-1)^k(2k)!\,[z^k]\exp\!\left(
-t\sum_{j\ge1}\binom{s}{j}\lambda^{2(s-j)}z^j
\right),
\qquad z=\xi^2,
\tag{5.4}
$$
where $\binom{s}{j}$ is the generalized binomial coefficient.

**Proof.** By Theorem 4.2, for fixed $t>0$ there are $C,R<\infty$ such that $p_{\lambda,t}(x)\le C e^{-\lambda|x|/2}$ for $|x|\ge R$, while $p_{\lambda,t}$ is smooth and bounded on $|x|\le R$. Thus every polynomial moment is finite. Consequently differentiation under the integral sign in
$\hat p_{\lambda,t}(\xi)=\int e^{-ix\cdot\xi}p_{\lambda,t}(x)\,dx$ is justified at $\xi=0$, and
$\partial_\xi^\alpha\hat p_{\lambda,t}(0)=(-i)^{|\alpha|}\int x^\alpha p_{\lambda,t}(x)\,dx$,
which yields (5.1), because $\hat p_{\lambda,t}(\xi)$ is analytic near $\xi=0$ for $\lambda>0$ (the function $(\lambda^2+|\xi|^2)^s$ is analytic for $|\xi|<\lambda$). For $|\alpha|=2$,
$$
\partial_{\xi_j}^2\hat p_{\lambda,t}(0)=-t\,\partial_{\xi_j}^2\psi_{\lambda,s}(0)
=-2st\lambda^{2s-2},
$$
because $\partial_{\xi_j}^2(\lambda^2+|\xi|^2)^s|_0=2s\lambda^{2s-2}$. Summing over $j=1,\dots,d$ and using $\int|x|^2p=-\Delta_\xi\hat p(0)$ gives (5.2).

For $d=1$, put $z=\xi^2$. Since $\hat p_{\lambda,t}(\xi)$ is even,
$$
m_{2k}=\int_{\mathbb R}x^{2k}p_{\lambda,t}(x)\,dx
=(-1)^k(2k)!\,[z^k]\hat p_{\lambda,t}(\sqrt z).
$$
Now
$$
\psi_{\lambda,s}(\sqrt z)
=(\lambda^2+z)^s-\lambda^{2s}
=\sum_{j\ge1}\binom{s}{j}\lambda^{2(s-j)}z^j
\quad(|z|<\lambda^2),
$$
which yields (5.4). Expanding to order $z^3$ gives (5.3) (the calculation is also reproduced symbolically in §6 of `verification_output.txt`). $\square$

### Theorem 5.2 (Sharp polynomial-moment transition at $\lambda=0$)

For $0<s<1$, $t>0$, $d\ge1$ and $q\ge0$,
$$
\int_{\mathbb R^d}|x|^q p_{0,t}(x)\,dx<\infty
\quad\Longleftrightarrow\quad q<2s.
\tag{5.5}
$$
At $q=2s$ the integral diverges logarithmically. For every $\lambda>0$ and every $q\ge0$,
$\int_{\mathbb R^d}|x|^q p_{\lambda,t}(x)\,dx<\infty$.

**Proof.** By Theorem 4.3, $p_{0,t}(x)\sim C_{0,d,s}t\,r^{-d-2s}$ with $C_{0,d,s}>0$ as $r=|x|\to\infty$. In polar coordinates the tail integral behaves like
$$
\int^\infty r^q\,r^{-d-2s}\,r^{d-1}\,dr=\int^\infty r^{q-2s-1}\,dr,
$$
which converges iff $q-2s-1<-1$, i.e. $q<2s$, and diverges at $q=2s$. The assertion for $\lambda>0$ follows from (4.4) (or Theorem 5.1). $\square$

### Theorem 5.3 (Sharp exponential-moment radius and endpoint criterion)

Let $\lambda>0$, $t>0$, $0<s<1$, $d\ge1$. Define
$$
M_{\lambda,t}(b):=\int_{\mathbb R^d}e^{b|x|}p_{\lambda,t}(x)\,dx\in[0,\infty],\qquad b\ge0.
$$
Then:
$$
M_{\lambda,t}(b)
\begin{cases}
<\infty, & 0\le b<\lambda,\\[2mm]
=\infty, & b>\lambda,\\[2mm]
<\infty\ \text{iff}\ s>\dfrac{d-1}{2}, & b=\lambda.
\end{cases}
\tag{5.6}
$$
At $b=\lambda$ and $s=(d-1)/2$ the integral diverges logarithmically. In particular:
- for $d=1$, $M_{\lambda,t}(\lambda)<\infty$ for all $s\in(0,1)$;
- for $d=2$, $M_{\lambda,t}(\lambda)<\infty$ iff $s>1/2$;
- for $d\ge3$, $M_{\lambda,t}(\lambda)=\infty$ for every $s\in(0,1)$.

For $\lambda=0$, $M_{0,t}(b)=\infty$ for every $b>0$.

**Proof.** By Theorem 4.2, as $r=|x|\to\infty$,
$$
e^{b r}p_{\lambda,t}(x)
\sim C_{d,s}(\lambda,t)\,e^{-(\lambda-b)r}r^{-\frac{d+1}{2}-s}.
$$
For $b<\lambda$ the exponential decay dominates every power, so the radial integral converges at infinity; compact sets cause no problem. For $b>\lambda$ the integrand grows exponentially, so the integral diverges. For $b=\lambda$ the radial integrand is comparable to
$$
r^{d-1}\cdot r^{-\frac{d+1}{2}-s}=r^{\frac{d-3}{2}-s},
$$
whose integral at infinity converges iff $\frac{d-3}{2}-s<-1$, i.e. $s>\frac{d-1}{2}$; at equality it is $\int^\infty r^{-1}dr$, which diverges logarithmically. For $\lambda=0$, Theorem 4.3 gives $e^{br}p_{0,t}(x)\asymp r^{-d-2s}e^{br}$, whose radial integral diverges for every $b>0$. $\square$

### Remark 5.4 (Sharpness interpretation)

Theorem 5.3 shows that the exponential-moment threshold at the endpoint $b=\lambda$ is **not** determined by the tail rate $\lambda$ alone: it depends on the interaction of dimension $d$, order $s$ and the power in the tail. This gives a genuine dimension–order threshold:
$$
\boxed{\ \int e^{\lambda|x|}p_{\lambda,t}(x)\,dx<\infty
\quad\Longleftrightarrow\quad s>\frac{d-1}{2}\ }
$$
(for $\lambda>0$). For $d\ge3$ the critical order $s=(d-1)/2\ge1$ lies outside the admissible range $0<s<1$, explaining why the endpoint is always infinite there.

### Counterexample 5.5 (endpoint exponential integrability and uniform second moments)

**(i) Endpoint failure in $d=2$, $s=1/2$.** For every $\lambda>0$ and $t>0$, in dimension $d=2$ with $s=1/2$,
$$
\int_{\mathbb R^2}e^{\lambda|x|}p_{\lambda,t}(x)\,dx=\infty,
$$
even though $\int_{\mathbb R^2}e^{b|x|}p_{\lambda,t}(x)\,dx<\infty$ for every $0\le b<\lambda$. (More generally, for $d\ge3$ the same failure holds for every $s\in(0,1)$ by Theorem 5.3.) Thus the exponential-moment set need not be closed at its endpoint $\lambda$.

**(ii) No uniform second-moment bound as $\lambda\downarrow0$.** For $d=1$ and any $0<s<1$, Theorem 2.3(d) gives $p_{\lambda,t}(x)\to p_{0,t}(x)$ for every $x\in\mathbb R$ as $\lambda\downarrow0$, and both are probability densities; however Theorem 5.1 gives
$$
\int_{\mathbb R}x^2p_{\lambda,t}(x)\,dx=2st\,\lambda^{2s-2}\longrightarrow\infty
\qquad(\lambda\downarrow0),
$$
while $\int_{\mathbb R}x^2p_{0,t}(x)\,dx=\infty$ by Theorem 5.2. Hence pointwise convergence of the tempered kernels to the untempered kernel is not accompanied by a uniform integrable majorant for the second moment; mass escapes to infinity in the sense of moments.

Both assertions follow directly from the stated theorems (for (i), put $d=2,s=1/2$ in (5.6), where $s>(d-1)/2$ fails; for (ii), use (5.2) with $d=1$ and (5.5) with $q=2$). $\square$

---

## 6. Explicit closed-form fundamental solution for $s=1/2$ in $d=1$

### Theorem 6.1 (Bessel-kernel form)

Let $d=1$, $s=1/2$, $\lambda>0$, $t>0$. Then the fundamental solution of $\partial_tu+L_{\lambda,1/2}u=0$ with Fourier multiplier
$\sqrt{\lambda^2+\xi^2}-\lambda$ is
$$
\boxed{\;
p_{\lambda,t}(x)=\frac{e^{t\lambda}\,\lambda t}{\pi\sqrt{x^2+t^2}}\,
K_1\!\bigl(\lambda\sqrt{x^2+t^2}\bigr),\qquad x\in\mathbb R,
\;}
\tag{6.1}
$$
where $K_1$ is the modified Bessel function of the second kind (the positive decreasing solution of $z^2K_1''+zK_1'-(z^2+1)K_1=0$ on $(0,\infty)$).

**Proof.** We use the classical Macdonald integral (Gradshteyn–Ryzhik)
$$
\int_0^\infty \cos(x\xi)\,\frac{e^{-t\sqrt{\xi^2+\lambda^2}}}{\sqrt{\xi^2+\lambda^2}}\,d\xi
=K_0\!\bigl(\lambda\sqrt{x^2+t^2}\bigr),
\qquad \lambda>0,\ t>0,\ x\in\mathbb R.
\tag{6.2}
$$
Differentiating (6.2) with respect to $t$ and using $K_0'(z)=-K_1(z)$, $z=\lambda\sqrt{x^2+t^2}$, gives
$$
-\int_0^\infty \cos(x\xi)e^{-t\sqrt{\xi^2+\lambda^2}}\,d\xi
=-K_1\!\bigl(\lambda\sqrt{x^2+t^2}\bigr)\,
\frac{\lambda t}{\sqrt{x^2+t^2}},
$$
hence
$$
\frac{1}{\pi}\int_0^\infty\cos(x\xi)e^{-t\sqrt{\xi^2+\lambda^2}}\,d\xi
=\frac{\lambda t}{\pi\sqrt{x^2+t^2}}K_1\!\bigl(\lambda\sqrt{x^2+t^2}\bigr).
$$
The left-hand side is the inverse Fourier transform of $e^{-t\sqrt{\xi^2+\lambda^2}}$ in one dimension (the factor $1/\pi$ comes from $1/(2\pi)\int_{-\infty}^{\infty}$ and evenness). Multiplying by $e^{t\lambda}$ gives a function whose Fourier transform is
$e^{-t(\sqrt{\lambda^2+\xi^2}-\lambda)}=e^{-t\psi_{\lambda,1/2}(\xi)}$, which is exactly $\widehat{p_{\lambda,t}}(\xi)$. This proves (6.1). $\square$

### Corollary 6.2 (Limits and tail constant)

Under the hypotheses of Theorem 6.1:
$$
\lim_{\lambda\downarrow0}p_{\lambda,t}(x)=\frac{t}{\pi(x^2+t^2)}
=p_{0,t}(x)\quad (s=1/2),
\tag{6.3}
$$
and
$$
p_{\lambda,t}(x)\sim \frac{t\sqrt{\lambda}}{\sqrt{2\pi}}\,e^{t\lambda}\,e^{-\lambda|x|}|x|^{-3/2},
\qquad |x|\to\infty,
\tag{6.4}
$$
which is (4.4)–(4.5) with $d=1,s=1/2$.

**Proof.** As $\lambda\downarrow0$, $K_1(z)=1/z+O(z\log z)$ and
$\lambda K_1(\lambda\sqrt{x^2+t^2})\to 1/\sqrt{x^2+t^2}$, giving (6.3). For (6.4) use $K_1(z)=\sqrt{\pi/(2z)}e^{-z}(1+O(1/z))$ as $z\to\infty$; with $z=\lambda\sqrt{x^2+t^2}=\lambda|x|+O(|x|^{-1})$,
$$
\frac{e^{t\lambda}\lambda t}{\pi\sqrt{x^2+t^2}}
\sqrt{\frac{\pi}{2\lambda\sqrt{x^2+t^2}}}e^{-\lambda|x|}
\sim \frac{t\sqrt{\lambda}}{\sqrt{2\pi}}e^{t\lambda}e^{-\lambda|x|}|x|^{-3/2}.
$$
This agrees with (4.5) since $C_{1,1/2}(\lambda,t)=\frac{t/2}{\Gamma(1/2)}2^{1/2}\lambda^{1/2}e^{t\lambda}=\frac{t\sqrt{\lambda}}{\sqrt{2\pi}}e^{t\lambda}$. $\square$

---

## 7. Spectral Dirichlet problem on the interval $(0,\pi)$

### Theorem 7.1 (Positivity, exact eigenmodes and principal eigenvalue)

Let $\Omega=(0,\pi)$, $A=-\partial_x^2$ with Dirichlet domain $H^2(0,\pi)\cap H_0^1(0,\pi)$, eigenpairs $(n^2,\phi_n)$ as in §1.2, and $B_{\lambda,s}=(\lambda^2+A)^s-\lambda^{2s}$ for $\lambda\ge0$, $0<s<1$.

**(a) Positivity and comparison.** The semigroup $e^{-tB_{\lambda,s}}$ is positivity preserving on $L^2(0,\pi)$: if $f\ge0$ a.e., then $(e^{-tB_{\lambda,s}}f)(x)\ge0$ a.e. and, for $t>0$, pointwise. It is an $L^\infty$ contraction and satisfies the comparison principle. In particular the Dirichlet spectral problem has no sign-changing violation of the maximum principle for any $\lambda\ge0$ and $s\in(0,1)$.

**(b) Exact eigenmode solution.** For every $f=\sum_{n\ge1}f_n\phi_n\in L^2(0,\pi)$,
$$
u(x,t)=\sum_{n=1}^{\infty}f_n\,e^{-t\mu_n(\lambda)}\,\phi_n(x),
\qquad
\mu_n(\lambda)=(\lambda^2+n^2)^s-\lambda^{2s},
\tag{7.1}
$$
converges in $L^2$ for every $t\ge0$ and, for $t>0$, in $C^\infty([0,\pi])$ (with all boundary derivatives compatible with the eigenfunction expansion). In particular, for the initial datum $f(x)=\sin x$,
$$
u(x,t)=e^{-t\mu_1(\lambda)}\sin x,
\qquad \mu_1(\lambda)=(\lambda^2+1)^s-\lambda^{2s},
\tag{7.2}
$$
is an exact classical solution on $(0,\pi)\times(0,\infty)$ with $u(0,t)=u(\pi,t)=0$.

**(c) Exact principal eigenvalue and monotonicity.** For every $n\ge1$ and $\lambda\ge0$, $\mu_n(\lambda)>0$; for $\lambda>0$,
$$
\frac{d}{d\lambda}\mu_n(\lambda)
=2s\lambda\Bigl[(\lambda^2+n^2)^{s-1}-(\lambda^2)^{s-1}\Bigr]<0.
\tag{7.3}
$$
Thus each $\mu_n$ decreases strictly from $\mu_n(0)=n^{2s}$ to $0$ as $\lambda:0\to\infty$. The principal Dirichlet eigenvalue is $\mu_1(\lambda)>0$, and:
$$
\mu_n(\lambda)=n^{2s}-\lambda^{2s}
+\frac{s}{n^{2-2s}}\lambda^2+O(\lambda^4)
\qquad(\lambda\downarrow0),
\tag{7.4}
$$
$$
\mu_n(\lambda)=s\,n^2\lambda^{2s-2}+O(\lambda^{2s-4})
\qquad(\lambda\to\infty).
\tag{7.5}
$$
For $n=1$ the small-$\lambda$ expansion is
$\mu_1(\lambda)=1-\lambda^{2s}+s\lambda^2+O(\lambda^4)$, so the leading correction as $\lambda\downarrow0$ is the non-analytic term $-\lambda^{2s}$ (because $2s<2$).

**Proof.** (a) Since $A\ge0$ and $0<s<1$, the scalar identity used in (2.5) holds by functional calculus:
$$
e^{-t[(\lambda^2+a)^s-\lambda^{2s}]}
=e^{t\lambda^{2s}}\int_0^\infty e^{-ua}e^{-\lambda^2u}q_t(u)\,du
\qquad(a\ge0),
\tag{7.6}
$$
because $e^{-t(\lambda^2+a)^s}=\int_0^\infty e^{-u(\lambda^2+a)}q_t(u)\,du$. Applying (7.6) to the self-adjoint operator $A$ gives
$$
e^{-tB_{\lambda,s}}
=e^{t\lambda^{2s}}\int_0^\infty e^{-uA}e^{-\lambda^2u}q_t(u)\,du.
\tag{7.7}
$$
The Dirichlet heat kernel of $e^{-uA}$ on $(0,\pi)$ is strictly positive for $u>0$: by the method of images,
$$
K_u(x,y)=\frac{1}{\sqrt{4\pi u}}\sum_{k\in\mathbb Z}
\Bigl[e^{-(x-y+2k\pi)^2/(4u)}-e^{-(x+y+2k\pi)^2/(4u)}\Bigr]>0,
\qquad x,y\in(0,\pi),\ u>0,
$$
equivalently $K_u(x,y)=\frac2\pi\sum_{n\ge1}e^{-n^2u}\sin(nx)\sin(ny)$ in $L^2$; and $q_t(u)>0$ for $u>0$. Hence (7.7) is an integral of positivity-preserving operators with positive weights, so $e^{-tB_{\lambda,s}}$ is positivity preserving. Contractivity follows from $\int_0^\pi K_u(x,y)\,dy\le1$ and (7.7) with total mass $e^{t\lambda^{2s}}\int e^{-\lambda^2u}q_t(u)du=1$.

(b) Diagonalizing $B_{\lambda,s}$ in the basis $\phi_n$ gives (7.1), with convergence in $L^2$ by Parseval and smoothness for $t>0$ because $\mu_n(\lambda)\sim n^{2s}$ and $e^{-t n^{2s}}$ yields rapid decay of coefficients of smooth functions; for $f\in L^2$ the series is $C^\infty$ for $t>0$ by the standard parabolic smoothing of spectral fractional powers. For $f=\sin x=\sqrt{\pi/2}\,\phi_1$, only $n=1$ remains, giving (7.2); boundary values vanish because $\sin x$ vanishes at $0,\pi$.

(c) Positivity $\mu_n(\lambda)>0$ follows from $(\lambda^2+n^2)^s>\lambda^{2s}$ for $n\ge1$. Differentiating gives (7.3), and since $s-1<0$ and $\lambda^2+n^2>\lambda^2$, the bracket is negative for $\lambda>0$. Limits follow from the explicit formula. Expansion (7.4):
$$
(\lambda^2+n^2)^s
=n^{2s}\Bigl(1+\frac{\lambda^2}{n^2}\Bigr)^s
=n^{2s}+\frac{s\lambda^2}{n^{2-2s}}+O(\lambda^4),
$$
and subtract $\lambda^{2s}$. Expansion (7.5):
$$
(\lambda^2+n^2)^s-\lambda^{2s}
=\lambda^{2s}\Bigl[\Bigl(1+\frac{n^2}{\lambda^2}\Bigr)^s-1\Bigr]
=\lambda^{2s}\Bigl[\frac{s n^2}{\lambda^2}+O(\lambda^{-4})\Bigr].
$$
$\square$

### Remark 7.2 (Tempered vs untempered spectral eigenvalues)

At $\lambda=0$, $\mu_n(0)=n^{2s}$ is the usual spectral fractional Dirichlet eigenvalue; for $\lambda>0$ all eigenvalues decrease and tend to $0$ as $\lambda\to\infty$. For fixed $\lambda>0$, the large-$n$ asymptotic $\mu_n(\lambda)=n^{2s}+O(n^{2s-2})$ shows that the high-frequency Weyl behaviour is unchanged in leading order, while the correction is of order $n^{2s-2}$.

---

## 8. Numerical verification summary

The script `verify_tempered.py` (Python 3, `mpmath` 1.3, `scipy`, `sympy`) produced `verification_output.txt`. Representative checks:

- **Bernstein identity (2.1):** relative error $\le 5\times10^{-24}$ for tested $(s,\lambda,\xi)$ (high precision computes smaller).
- **Pollard series (3.1):** agrees with high-precision Talbot Laplace inversion of $e^{-ta^s}$ to relative error $\sim10^{-60}$–$10^{-71}$ at $u=1,2$ for $s=0.3,0.75$; large-$u$ ratio to (3.3) moves toward $1$.
- **Bessel formula (6.1):** $\int_{\mathbb R}p_{\lambda,t}=1$; moments $m_2,m_4,m_6$ match (5.3) to machine precision; tail ratio to (6.4) approaches $1$ as $x$ grows ($0.9889,0.9963,0.9986$ at $x=8,16,32$ for $\lambda=1.3,t=0.7$).
- **Tail constants (4.4)–(4.6):** ratios of the subordination integral to the predicted asymptotics approach $1$ for $d=1,2,3$, $s=0.3,0.5,0.75$, $\lambda=0$ and $\lambda=1$; e.g. for $\lambda=1,t=1,d=2,s=0.5$: ratio $1.0357,1.0215$ at $r=10,20$; for $d=3$: $1.1223,1.0653$; for $\lambda=0,d=1,s=0.75$: $1.0365,1.0127$ at $r=20,40$.
- **Interval principal eigenvalue:** numerical values confirm strict decrease of $\mu_1(\lambda)$ and the small-$\lambda$ law $(\mu_1(\lambda)-1+\lambda^{2s})/\lambda^2\to s$ (values $0.49999$ and $0.74999$ for $s=1/2,3/4$ at $\lambda=0.01$).

The slow approach of the ratios for small $s$ (for example $s=0.3$, $d=1$) is expected: the next Pollard term in (3.3) is relatively $O(u^{-s})$, which after the Laplace scaling $u\approx r/(2\lambda)$ produces a relative correction $O(r^{-s})$ in (4.4). The numerical checks do not replace the proofs; they verify constants and signs in the derived formulas.

---

## 9. Open points

1. **Full asymptotic expansions.** Theorems 4.2 and 4.3 give the leading term with exact constant. A complete asymptotic series for general $s$ (including the exponentially small corrections in the stable density and the next terms in $r^{-1}$ or $r^{-s}$) has not been derived here; for $s=1/2$ it follows directly from the Bessel expansion.
2. **Restricted/integral tempered operator on bounded domains.** This report treats the whole-space Bessel-tempered operator and the *spectral* Dirichlet operator on $(0,\pi)$. The corresponding restricted (integral) tempered fractional Laplacian on a bounded domain—its Green function, boundary behaviour and comparison with the spectral one—is left untouched.
3. **Sharp heat-kernel bounds.** We prove sharp leading tails and positivity, but not uniform two-sided bounds for all $x,t$ with explicit constants (needed for some nonlinear problems).
4. **Resolvent/Green functions.** For general $s$, the Green function of $L_{\lambda,s}+m$ is given only by its Fourier transform; closed forms are available for $s=1/2$ through Bessel functions (and for the heat kernel in Theorem 6.1), but not here for general $s$.
5. **Nonlinear and time-fractional extensions.** Existence/nonexistence, blow-up or comparison thresholds for tempered fractional nonlinear equations—and the interaction with Caputo time-fractional derivatives—are not addressed.
6. **Anisotropic/multi-parameter tempering.** Theorem 5.3 gives an endpoint criterion for the radial Bessel-tempered symbol; the analogous threshold for general tempered stable symbols with Rosiński spectral measures is outside this report.
