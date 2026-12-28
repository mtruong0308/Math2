# Sharp reflection-positivity threshold for the spectral fractional Dirichlet covariance on boxes

**Member `m7`, swarm `smy5fptt7`, direction `d8`.**

**Status.** This report proves Theorems 1 and 2 below, together with all supporting
lemmas. The deterministic verification script `verify.py` (symbolic algebra in
SymPy, high-precision Bessel/quadrature identities in `mpmath`, and deterministic
matrix inertia checks in `numpy`) ends in `ALL CHECKS PASSED`; its saved output is
`verify_output.txt`. Archived inputs, classical tools, and new material are
separated in §7 and in `sources.md`. No literature-priority claim is made.

---

## 1. Setting and main results

Let $d\ge 1$ and $L=(L_1,\dots,L_d)\in(0,\infty)^d$. Put
$$
\Omega_L:=\prod_{j=1}^d(0,L_j),
$$
and let $A_L$ be the Dirichlet Laplacian on $\Omega_L$,
$A_L=-\sum_{j=1}^d\partial_{x_j}^2$ with domain $H^2(\Omega_L)\cap H^1_0(\Omega_L)$.
Its orthonormal eigenbasis is
$$
\Phi_{\mathbf n}^{(L)}(x):=\prod_{j=1}^d \varphi_{n_j,L_j}(x_j),\qquad
\varphi_{n,L}(t):=\sqrt{\frac{2}{L}}\,\sin\!\Bigl(\frac{n\pi t}{L}\Bigr),
\qquad \mathbf n=(n_1,\dots,n_d)\in\mathbb N^d,
\tag{1.1}
$$
with $\mathbb N=\{1,2,\dots\}$ and eigenvalues
$$
\lambda_{\mathbf n}^{(L)}:=\pi^2\sum_{j=1}^d\frac{n_j^2}{L_j^2}.
\tag{1.2}
$$
For $p>0$ define the spectral fractional Dirichlet covariance
$$
C_p^{(L)}:=A_L^{-p},\qquad
C_p^{(L)}(x,y)=\sum_{\mathbf n\in\mathbb N^d}
\bigl(\lambda_{\mathbf n}^{(L)}\bigr)^{-p}\,
\Phi_{\mathbf n}^{(L)}(x)\Phi_{\mathbf n}^{(L)}(y),
\tag{1.3}
$$
the series being understood in the spectral (or distributional) sense.

Let $\theta_L$ be the reflection in the mid-plane perpendicular to the first
coordinate,
$$
(\theta_L f)(x_1,x_2,\dots,x_d):=f(L_1-x_1,x_2,\dots,x_d),
\tag{1.4}
$$
and put
$$
I_L:=\Bigl(0,\frac{L_1}{2}\Bigr)\times\prod_{j=2}^d(0,L_j).
\tag{1.5}
$$
For real $f\in C_c^\infty(I_L)$ (extended by zero to $\Omega_L$) define the
reflected quadratic form
$$
Q_p^{(L)}(f):=\int_{I_L}\int_{I_L}f(x)f(y)\,
C_p^{(L)}(x,\theta_L y)\,dx\,dy .
\tag{1.6}
$$
For $p\le 1$ the double integral converges absolutely because $f$ vanishes in a
neighborhood of the hyperplane $x_1=L_1/2$; equivalently $Q_p^{(L)}(f)=
\langle f,\theta_L C_p^{(L)}f\rangle$ in $L^2(\Omega_L)$. We say that
$C_p^{(L)}$ is **reflection positive across the mid-plane** if
$Q_p^{(L)}(f)\ge0$ for every real $f\in C_c^\infty(I_L)$.

The one-dimensional case $d=1$, $L_1=1$ was settled in the archived report
Krein III m3 (`results/fractional_krein_space_findings_iii/swarm_smy5elw3c_m3`):
the threshold is $0<p\le1$. The present report settles the higher-dimensional
and rectangular cases, where the transverse Dirichlet modes produce a
one-parameter family of *massive* one-dimensional problems.

### Theorem 1 (sharp threshold on every box and rectangle)

Let $d\ge1$ and $L_1,\dots,L_d>0$. For $p>0$ the following are equivalent:

1. $Q_p^{(L)}(f)\ge0$ for every real $f\in C_c^\infty(I_L)$;
2. $0<p\le1$.

More precisely:

- **(Positivity.)** For every $0<p\le 1$, every $d\ge1$, every $L$, and every
  real $f\in C_c^\infty(I_L)$ one has $Q_p^{(L)}(f)\ge0$.
- **(Strict positivity for $0<p<1$.)** If $0<p<1$ and
  $Q_p^{(L)}(f)=0$ for some real $f\in C_c^\infty(I_L)$, then $f=0$.
- **(Endpoint $p=1$.)** At $p=1$, $Q_1^{(L)}$ is positive semidefinite but not
  strictly positive: there exist nonzero $f\in C_c^\infty(I_L)$ with
  $Q_1^{(L)}(f)=0$. In the one-dimensional case $I=(0,1/2)$,
  $$
  Q_1(f)=\Bigl(\int_0^{1/2}x f(x)\,dx\Bigr)^2,
  \tag{1.7}
  $$
  a rank-one positive form.
- **(Failure for every $p>1$.)** For every $p>1$, every $d\ge1$, and every $L$,
  there exists a real $f\in C_c^\infty(I_L)$ with $Q_p^{(L)}(f)<0$. The proof
  supplies explicit witnesses: for $1<p<2$ an explicit one-dimensional function
  in any transverse mode (formulas (1.11)–(1.12)), for $p=2$ an explicit rank-two
  indefinite formula (Theorem 2(iii)), and for all $p>1$ a large-transverse-mode
  scaling witness (§5.2–§5.3).
- **(Degenerate endpoint.)** If one adjoins $p=0$, then $C_0^{(L)}$ is the
  identity distribution and the reflected kernel vanishes on
  $I_L\times I_L$ up to the boundary hyperplane $x_1=L_1/2$, so
  $Q_0^{(L)}(f)=0$ identically. It is therefore not a positive-definiteness
  threshold endpoint.

In particular the reflection-positivity threshold on every box in every
dimension is
$$
\boxed{\;0<p\le1,\;}
\tag{1.8}
$$
independent of the dimension $d$ and of the side lengths $L_1,\dots,L_d$.

### Theorem 2 (massive one-dimensional block kernels)

Let $A_1=-d^2/dx^2$ on $(0,1)$ with Dirichlet boundary conditions and
eigenbasis $\phi_n(x)=\sqrt2\sin(n\pi x)$, $n\ge1$. For $\mu\ge0$, $p>0$, and
$g\in L^2(0,1/2)$ put
$$
c_n(g):=\int_0^{1/2}g(x)\sin(n\pi x)\,dx,
\qquad
Q_p^{(\mu)}(g):=2\sum_{n=1}^{\infty}(-1)^{n+1}
\bigl((n\pi)^2+\mu\bigr)^{-p}c_n(g)^2 ,
\tag{1.9}
$$
For $g\in C_c^\infty(0,1/2)$ the series converges absolutely for every $p>0$;
for $p>1/2$ it equals the continuous-kernel quadratic form with the reflected
kernel $K_p^{(\mu)}$ of (2.8), and for all $p>0$ and $g\in L^2(0,1/2)$ we also
use the bounded-operator definition
$Q_p^{(\mu)}(g)=\langle g,\theta(A_1+\mu)^{-p}g\rangle$. Then:

1. **(All masses, $0<p\le1$.)** For every $\mu\ge0$ and every $0<p\le1$,
   the form $Q_p^{(\mu)}(g)=\langle g,\theta(A_1+\mu)^{-p}g\rangle$ is
   nonnegative for all $g\in L^2(0,1/2)$. For $0<p<1$ it is
   strictly positive on $C_c^\infty(0,1/2)$. At $p=1$:
   $$
   Q_1^{(\mu)}(g)=\frac{\bigl(\int_0^{1/2}g(x)\sinh(\sqrt\mu\,x)\,dx\bigr)^2}
   {\sqrt\mu\,\sinh\sqrt\mu}\quad(\mu>0),
   \qquad
   Q_1^{(0)}(g)=\Bigl(\int_0^{1/2}xg(x)\,dx\Bigr)^2 .
   \tag{1.10}
   $$
2. **(Explicit failure for $1<p<2$, every $\mu\ge0$.)** For every
   $1<p<2$ and every $\mu\ge0$ there is an explicit nonzero
   $g_\mu\in C^\infty([0,1/2])$ with $Q_p^{(\mu)}(g_\mu)<0$:
   $$
   g_\mu(x):=\sinh(\sqrt\mu\,x)-\lambda_\mu\quad(\mu>0),\qquad
   \lambda_\mu:=\frac{\int_0^{1/2}\sinh^2(\sqrt\mu\,x)\,dx}
                       {\int_0^{1/2}\sinh(\sqrt\mu\,x)\,dx},
   \tag{1.11}
   $$
   and $g_0(x)=x-\tfrac13$. One has
   $$
   Q_p^{(\mu)}(g_\mu)=\frac{\sin(\pi p)}{\pi}
   \int_0^\infty t^{-p}\,
   \frac{\Bigl(\int_0^{1/2}g_\mu(x)\sinh\bigl(\sqrt{\mu+t}\,x\bigr)\,dx\Bigr)^2}
        {\sqrt{\mu+t}\,\sinh\sqrt{\mu+t}}\,dt<0 .
   \tag{1.12}
   $$
3. **(Exact finite-rank failure at $p=2$, every $\mu>0$.)** Let $k=\sqrt\mu>0$,
   $a(k):=(k\sinh k)^{-1}$, and for $g\in L^2(0,1/2)$ put
   $$
   I_s(g):=\int_0^{1/2}g(x)\sinh(kx)\,dx,\qquad
   I_{xc}(g):=\int_0^{1/2}g(x)\,x\cosh(kx)\,dx .
   $$
   Then
   $$
   Q_2^{(\mu)}(g)
   =-\frac{1}{2k}\Bigl(a'(k)\,I_s(g)^2+2a(k)\,I_s(g)\,I_{xc}(g)\Bigr),
   \qquad
   a'(k)=-\frac{1+k\coth k}{k^2\sinh k}<0 .
   \tag{1.13}
   $$
   The symmetric $2\times2$ matrix of this quadratic form in the variables
   $(I_s,I_{xc})$ is
   $$
   M(k)=-\frac{1}{2k}
   \begin{pmatrix} a'(k) & a(k)\\ a(k) & 0\end{pmatrix},
   \qquad
   \det M(k)=-\frac{a(k)^2}{4k^2}<0,
   \tag{1.14}
   $$
   so its signature is $(1,1)$. Since the linear map
   $g\mapsto(I_s(g),I_{xc}(g))$ is surjective onto $\mathbb R^2$ (the functions
   $\sinh(kx)$ and $x\cosh(kx)$ are linearly independent on $(0,1/2)$), there
   exist $g\in C_c^\infty(0,1/2)$ with $Q_2^{(\mu)}(g)<0$ for every $\mu>0$.
4. **(Large-mass failure for every $p>1$.)** For every $p>1$ there exists
   $\mu_0(p)>0$ such that for every $\mu\ge\mu_0(p)$ there is
   $g\in C_c^\infty(0,1/2)$ with $Q_p^{(\mu)}(g)<0$ (Proposition 5.5).

**Remark 1.1 (what Theorem 2 does not assert).** For $p>2$ and $\mu=0$ failure
is the archived one-dimensional result of Krein III m3. Theorem 2 proves
failure for $p>2$ when $\mu$ is sufficiently large, and for $1<p\le2$ for all
$\mu\ge0$ (with the exact $p=2$ formula for all $\mu>0$). It does not decide the
intermediate range $p>2$, $0<\mu<\mu_0(p)$; numerical finite-section evidence
indicates failure there as well, but that is not claimed. For the box theorem 1
this gap is irrelevant because the transverse Dirichlet masses
$\pi^2\sum_{j\ge2}m_j^2/L_j^2$ are unbounded when $d\ge2$.

---

## 2. Reduction to massive one-dimensional blocks

We first work on the unit cube $(0,1)^d$; the rectangular case follows by
rescaling in §2.3.

### 2.1 Block diagonalization

Let $A_d=-\Delta$ on $(0,1)^d$ with Dirichlet boundary conditions, with
orthonormal eigenbasis
$\Phi_{\mathbf n}(x)=\prod_{j=1}^d\phi_{n_j}(x_j)$,
$\phi_n(x)=\sqrt2\sin(n\pi x)$, $\mathbf n\in\mathbb N^d$, and eigenvalues
$\pi^2|\mathbf n|^2$. The reflection
$(\theta f)(x_1,x')=f(1-x_1,x')$, $x'=(x_2,\dots,x_d)$, satisfies
$$
\theta\Phi_{\mathbf n}=(-1)^{n_1+1}\Phi_{\mathbf n}.
\tag{2.1}
$$
Indeed $\sin(n_1\pi(1-x_1))=\sin(n_1\pi-n_1\pi x_1)=(-1)^{n_1+1}\sin(n_1\pi x_1)$.

For $x,y$ in the half-cube $I_d=(0,1/2)\times(0,1)^{d-1}$ one has
$C_p^{(d)}(x,\theta y)=\sum_{\mathbf n}(\pi^2|\mathbf n|^2)^{-p}
(-1)^{n_1+1}\Phi_{\mathbf n}(x)\Phi_{\mathbf n}(y)$. Expanding a test function
$f\in C_c^\infty(I_d)$ in the transverse orthonormal basis
$\Phi_{\mathbf m}(x'):=\prod_{j=2}^d\phi_{m_j}(x_j)$,
$\mathbf m=(m_2,\dots,m_d)\in\mathbb N^{d-1}$,
$$
f(x_1,x')=\sum_{\mathbf m\in\mathbb N^{d-1}}f_{\mathbf m}(x_1)\Phi_{\mathbf m}(x'),
\qquad
f_{\mathbf m}(x_1):=\int_{(0,1)^{d-1}}f(x_1,x')\Phi_{\mathbf m}(x')\,dx',
\tag{2.2}
$$
and using $\langle f,\Phi_{(n,\mathbf m)}\rangle
=\int_0^{1/2}f_{\mathbf m}(x)\sqrt2\sin(n\pi x)\,dx=\sqrt2\,c_n(f_{\mathbf m})$
gives the exact block decomposition
$$
Q_p^{(d)}(f)
=\sum_{\mathbf m\in\mathbb N^{d-1}}Q_p^{(\mu_{\mathbf m})}(f_{\mathbf m}),
\qquad
\mu_{\mathbf m}:=\pi^2|\mathbf m|^2=\pi^2\sum_{j=2}^d m_j^2 .
\tag{2.3}
$$
Here $Q_p^{(\mu)}$ is the massive one-dimensional form (1.9). For $d=1$
there is a single block with $\mu=0$; for $d\ge2$ every transverse mass
$\mu_{\mathbf m}$ is strictly positive and the set
$\{\mu_{\mathbf m}:\mathbf m\in\mathbb N^{d-1}\}$ is unbounded.

**Proof of (2.3).** Both sides are finite sums if $f$ has finitely many
transverse components, and the spectral sum defining
$\langle f,\theta C_p^{(d)}f\rangle$ equals
$\sum_{(n,\mathbf m)}(-1)^{n+1}(\pi^2(n^2+|\mathbf m|^2))^{-p}
|\langle f,\Phi_{(n,\mathbf m)}\rangle|^2$. Substituting
$|\langle f,\Phi_{(n,\mathbf m)}\rangle|^2=2c_n(f_{\mathbf m})^2$ yields
(2.3). For general $f\in C_c^\infty(I_d)$ the transverse Fourier series
converges rapidly (all derivatives are square integrable and $f$ is smooth on
the closed cube in the transverse variables, since its support is compact in
$(0,1)^{d-1}$), so the expansion is justified by Parseval. $\square$

**Remark 2.1.** Formula (2.3) is the exact structural reason why the
higher-dimensional problem is not identical to the massless one-dimensional one:
the reflection acts only in $x_1$, while the transverse Dirichlet modes shift
the one-dimensional eigenvalues $(n\pi)^2\mapsto(n\pi)^2+\mu_{\mathbf m}$.

### 2.2 Massive resolvent kernel and its reflected factorization

Let $\mu\ge0$, $t>0$, $k:=\sqrt{\mu+t}>0$. The resolvent
$(A_1+\mu+t)^{-1}$ on $L^2(0,1)$ has the Green kernel
$$
G_k(x,z)=
\frac{\sinh\bigl(k\min(x,z)\bigr)\sinh\bigl(k(1-\max(x,z))\bigr)}{k\sinh k},
\qquad x,z\in(0,1).
\tag{2.4}
$$
Indeed, for fixed $z$, $x\mapsto G_k(x,z)$ vanishes at $x=0,1$, solves
$(-\partial_x^2+k^2)G_k=0$ on $(0,z)$ and on $(z,1)$, is continuous at $x=z$,
and its derivative has the jump
$$
\partial_xG_k(z+,z)-\partial_xG_k(z-,z)=-1,
\tag{2.5}
$$
which identifies it as the Green function of $-\partial_x^2+k^2$ with Dirichlet
boundary conditions. For $x,y\in(0,1/2)$ we have $z:=1-y\in(1/2,1)$ and $x<z$,
so $\min(x,z)=x$, $\max(x,z)=1-y$, $1-\max(x,z)=y$; therefore
$$
G_k(x,1-y)=\frac{\sinh(kx)\sinh(ky)}{k\sinh k},
\qquad x,y\in(0,1/2).
\tag{2.6}
$$
Consequently, for every real $g$ supported in $(0,1/2)$,
$$
\int_0^{1/2}\int_0^{1/2}g(x)g(y)\,G_k(x,1-y)\,dx\,dy
=\frac{\bigl(\int_0^{1/2}g(x)\sinh(kx)\,dx\bigr)^2}{k\sinh k}\ge0.
\tag{2.7}
$$
For $p>1/2$ the reflected kernel
$$
K_p^{(\mu)}(x,y):=2\sum_{n=1}^{\infty}(-1)^{n+1}
\bigl((n\pi)^2+\mu\bigr)^{-p}\sin(n\pi x)\sin(n\pi y)
\tag{2.8}
$$
is continuous on $[0,1/2]^2$ (the series is uniformly convergent because
$\sum_n(n\pi)^{-2p}<\infty$ for $p>1/2$), and
$Q_p^{(\mu)}(g)=\int_0^{1/2}\int_0^{1/2}g(x)g(y)K_p^{(\mu)}(x,y)\,dx\,dy$.

### 2.3 Rectangles

For a rectangle $\Omega_L$, let
$$
(U_Lf)(s):=\Bigl(\prod_{j=1}^dL_j\Bigr)^{1/2}f(L_1s_1,\dots,L_ds_d),
\qquad s\in(0,1)^d,
$$
be the unitary rescaling to the unit cube. Then
$U_LA_LU_L^{-1}=\sum_{j=1}^dL_j^{-2}A_j^{(1)}$, where $A_j^{(1)}$ is the
one-dimensional Dirichlet Laplacian in the $s_j$ variable. Put
$$
\mu_{\mathbf m}:=\pi^2\sum_{j=2}^d\frac{m_j^2}{L_j^2},
\qquad \mathbf m\in\mathbb N^{d-1}.
\tag{2.9}
$$
On the transverse unit-cube mode
$\Phi_{\mathbf m}(s')=\prod_{j=2}^d\sqrt2\sin(m_j\pi s_j)$, the operator
$U_LA_LU_L^{-1}$ acts in the $s_1$ variable as
$L_1^{-2}\bigl(-\partial_{s_1}^2+L_1^2\mu_{\mathbf m}\bigr)$. Hence
expanding $g:=U_Lf=\sum_{\mathbf m}g_{\mathbf m}(s_1)\Phi_{\mathbf m}(s')$
gives
$$
Q_p^{(L)}(f)=L_1^{2p}\sum_{\mathbf m\in\mathbb N^{d-1}}
Q_p^{(L_1^2\mu_{\mathbf m})}(g_{\mathbf m}) .
\tag{2.10}
$$
Indeed the corresponding inverse power on the $\mathbf m$-block is
$L_1^{2p}(A_1+L_1^2\mu_{\mathbf m})^{-p}$, which produces the unit-interval
reflected form $Q_p^{(L_1^2\mu_{\mathbf m})}(g_{\mathbf m})$ and the
positive factor $L_1^{2p}$. If $d\ge2$, the set of masses
$\{L_1^2\mu_{\mathbf m}\}$ is unbounded because $m_2\to\infty$ is
allowed. Thus all positivity and failure statements proved for the unit cube
carry over verbatim to every rectangle; we therefore state the proofs on the
unit cube.

### 2.4 Two elementary Beta identities

For $\lambda>0$:
$$
\int_0^\infty\frac{t^{-p}}{\lambda+t}\,dt
=\lambda^{-p}\frac{\pi}{\sin(\pi p)},
\qquad 0<p<1,
\tag{2.11}
$$
and
$$
\int_0^\infty t^{-p}\Bigl(\frac{1}{\lambda+t}-\frac1\lambda\Bigr)\,dt
=\lambda^{-p}\frac{\pi}{\sin(\pi p)},
\qquad 1<p<2.
\tag{2.12}
$$
Both follow by the substitution $t=\lambda s$ and the classical integral
$\int_0^\infty s^{a-1}(1+s)^{-1}\,ds=\pi/\sin(\pi a)$ for $0<a<1$:
in (2.11) take $a=1-p$; in (2.12) combine the two terms first:
$$
\int_0^\infty t^{-p}\Bigl(\frac{1}{\lambda+t}-\frac1\lambda\Bigr)\,dt
=-\frac1\lambda\int_0^\infty\frac{t^{1-p}}{\lambda+t}\,dt
=-\lambda^{-p}\int_0^\infty\frac{s^{1-p}}{1+s}\,ds,
$$
and $\int_0^\infty s^{1-p}(1+s)^{-1}ds=\pi/\sin(\pi(2-p))=-\pi/\sin(\pi p)$.

---

## 3. Positivity for $0<p\le 1$

### 3.1 The range $0<p<1$

Let $\mu\ge0$ and let $A_1=-\partial_x^2$ be the Dirichlet Laplacian on $(0,1)$.
For $0<p<1$ the scalar identity (2.11) with $\lambda$ replaced by
$\lambda+\mu$ and the spectral theorem give the operator-norm convergent
representation
$$
(A_1+\mu)^{-p}
=\frac{\sin(\pi p)}{\pi}\int_0^\infty t^{-p}(A_1+\mu+t)^{-1}\,dt.
\tag{3.1}
$$
Let us check the convergence in operator norm. For $t\in(0,1)$,
$\|(A_1+\mu+t)^{-1}\|\le(\pi^2+\mu+t)^{-1}$ and
$\int_0^1t^{-p}dt<\infty$; for $t\ge1$,
$\|(A_1+\mu+t)^{-1}\|\le t^{-1}$ and
$\int_1^\infty t^{-p-1}dt<\infty$. Using (2.6) and (2.7), for every real
$g$ supported in $(0,1/2)$ we obtain
$$
Q_p^{(\mu)}(g)
=\frac{\sin(\pi p)}{\pi}\int_0^\infty t^{-p}\,
\frac{\Bigl(\int_0^{1/2}g(x)\sinh\bigl(\sqrt{\mu+t}\,x\bigr)\,dx\Bigr)^2}
     {\sqrt{\mu+t}\,\sinh\sqrt{\mu+t}}\,dt\ge0,
\tag{3.2}
$$
because $\sin(\pi p)>0$ and the integrand is nonnegative. This proves the
positivity statement of Theorem 2(1) for $0<p<1$ and, by (2.3) and Tonelli's
theorem, also the positivity statement of Theorem 1 for $0<p<1$ (for $d\ge1$).

**Strict positivity.** Suppose $0<p<1$ and $Q_p^{(d)}(f)=0$ for some real
$f\in C_c^\infty(I_d)$. By (2.3) and (3.2), for every
$\mathbf m\in\mathbb N^{d-1}$ the nonnegative function
$$
t\longmapsto
\frac{\Bigl(\int_0^{1/2}f_{\mathbf m}(x)\sinh\bigl(\sqrt{\mu_{\mathbf m}+t}\,x\bigr)\,dx\Bigr)^2}
{\sqrt{\mu_{\mathbf m}+t}\,\sinh\sqrt{\mu_{\mathbf m}+t}}
$$
has zero integral against $t^{-p}$ on $(0,\infty)$; hence it vanishes for a.e.
$t>0$, and by continuity for all $t>0$. Thus, for every $\mathbf m$,
$$
F_{\mathbf m}(k):=\int_0^{1/2}f_{\mathbf m}(x)\sinh(kx)\,dx=0
\qquad\text{for all } k>\sqrt{\mu_{\mathbf m}} .
\tag{3.3}
$$
The function $F_{\mathbf m}$ is entire in $k$, so $F_{\mathbf m}\equiv0$.
Expanding $\sinh(kx)=\sum_{j\ge0}k^{2j+1}x^{2j+1}/(2j+1)!$ and equating
coefficients gives
$$
\int_0^{1/2}x^{2j+1}f_{\mathbf m}(x)\,dx=0
\qquad(j=0,1,2,\dots).
\tag{3.4}
$$
Since $f_{\mathbf m}$ is smooth and compactly supported in $(0,1/2)$, it is
supported in some $[a,b]\subset(0,1/2)$. The substitution $y=x^2$ shows that the
functions $x^{2j+1}=x\,y^j$ have dense linear span in $C[a,b]$ (Weierstrass),
so (3.4) implies $f_{\mathbf m}=0$. As this holds for every $\mathbf m$, we
get $f=0$. This proves strict positivity in Theorem 1 and Theorem 2(1).

### 3.2 The endpoint $p=1$

For $\mu>0$ let $k_0:=\sqrt\mu$. The scalar identity for $p=1$ is just
$(A_1+\mu)^{-1}$ itself; by (2.6)–(2.7),
$$
Q_1^{(\mu)}(g)=
\frac{\bigl(\int_0^{1/2}g(x)\sinh(k_0x)\,dx\bigr)^2}{k_0\sinh k_0}\ge0 .
\tag{3.5}
$$
For $\mu=0$, (3.5) has to be understood as the limit $k_0\downarrow0$; since
$\sinh(k_0x)/(k_0\sinh k_0)\to x$, it becomes
$$
Q_1^{(0)}(g)=\Bigl(\int_0^{1/2}xg(x)\,dx\Bigr)^2 ,
\tag{3.6}
$$
which is the archived formula for $C_1(x,1-y)=xy$, $x,y\in(0,1/2)$.

For the cube $d\ge2$, summing (3.5) over transverse modes gives
$$
Q_1^{(d)}(f)=\sum_{\mathbf m\in\mathbb N^{d-1}}
\frac{\bigl(\int_0^{1/2}f_{\mathbf m}(x)\sinh(\sqrt{\mu_{\mathbf m}}\,x)\,dx\bigr)^2}
{\sqrt{\mu_{\mathbf m}}\,\sinh\sqrt{\mu_{\mathbf m}}}\ge0 .
\tag{3.7}
$$
It is not strictly positive. For $d=1$, $f(x)=x-\frac13$ satisfies
$\int_0^{1/2}x(x-\frac13)\,dx=0$, giving the archived rank-one kernel vector.
For $d\ge2$, fix a compact box $K\Subset I_d$. The space
$X:=C_c^\infty(K)$ of smooth functions supported in $K$, equipped with the
topology inherited from $C^\infty(\mathbb R^d)$, is a closed subspace of a
Fréchet space, hence a Fréchet space. For every
$\mathbf m\in\mathbb N^{d-1}$ the linear functional
$$
\Lambda_{\mathbf m}(f):=\int_K f(x_1,x')\,
\sinh\bigl(\sqrt{\mu_{\mathbf m}}\,x_1\bigr)\Phi_{\mathbf m}(x')\,dx
$$
is continuous on $X$ and is not identically zero (choose a nonnegative bump
supported where $\sinh(\sqrt{\mu_{\mathbf m}}\,x_1)\Phi_{\mathbf m}(x')\ne0$).
Its kernel is therefore a proper closed hyperplane with empty interior. By the
Baire category theorem,
$\bigcap_{\mathbf m\in\mathbb N^{d-1}}\ker\Lambda_{\mathbf m}$ is dense
in $X$, hence contains a nonzero $f\in C_c^\infty(K)\subset C_c^\infty(I_d)$.
For this $f$ all integrals in (3.7) vanish, so $Q_1^{(d)}(f)=0$. This proves
the endpoint statement (1.7). $\square$

**Continuity footnote.** For every $p>0$ the operator $C_p^{(d)}=A_d^{-p}$ is
bounded (indeed compact) on $L^2((0,1)^d)$, so
$T_p^{(d)}:=P_{I_d}\theta C_p^{(d)}P_{I_d}$ is bounded on $L^2(I_d)$ and the
quadratic form $Q_p^{(d)}$ extends continuously from $C_c^\infty(I_d)$ to
$L^2(I_d)$. Consequently any function $F\in L^2(I_d)$ with
$Q_p^{(d)}(F)<0$ can be approximated in $L^2(I_d)$ by
$f\in C_c^\infty(I_d)$ with $Q_p^{(d)}(f)<0$. We use this below when a
negative direction is written as $g(x_1)\Phi_{\mathbf m}(x')$, which is not
compactly supported in the transverse variables.

---

## 4. Failure for $1<p<2$: explicit all-mass witnesses

Let $1<p<2$ and $\mu\ge0$. Put $B:=A_1+\mu$, so that $B\ge\pi^2+\mu>0$ is
invertible. For $\lambda>0$ the scalar identity (2.12) gives
$$
(\lambda+\mu)^{-p}
=\frac{\sin(\pi p)}{\pi}\int_0^\infty t^{-p}
\Bigl(\frac{1}{\lambda+\mu+t}-\frac{1}{\lambda+\mu}\Bigr)\,dt .
\tag{4.1}
$$
Replacing $\lambda$ by $A_1$ via the spectral theorem yields the
operator-norm convergent identity
$$
B^{-p}=\frac{\sin(\pi p)}{\pi}\int_0^\infty t^{-p}
\bigl((B+t)^{-1}-B^{-1}\bigr)\,dt .
\tag{4.2}
$$
Let us verify the operator-norm convergence. Near $t=0$,
$$
(B+t)^{-1}-B^{-1}=-t\,B^{-1}(B+t)^{-1},
\qquad
\|(B+t)^{-1}-B^{-1}\|\le \frac{t}{(\pi^2+\mu)^2},
\tag{4.3}
$$
so $t^{-p}\|(B+t)^{-1}-B^{-1}\|\le C t^{1-p}$, which is integrable at $0$
because $1-p>-1$ (i.e., $p<2$). Near $t=\infty$,
$\|(B+t)^{-1}-B^{-1}\|\le 2\|B^{-1}\|\le 2/\pi^2$ and $-p<-1$ (i.e., $p>1$),
so the integral converges at infinity.

Taking the reflected quadratic form and using (2.6)–(2.7) gives, for every
real $g$ supported in $(0,1/2)$,
$$
Q_p^{(\mu)}(g)=\frac{\sin(\pi p)}{\pi}
\int_0^\infty t^{-p}\left[
\frac{\Bigl(\int_0^{1/2}g(x)\sinh\bigl(\sqrt{\mu+t}\,x\bigr)\,dx\Bigr)^2}
     {\sqrt{\mu+t}\,\sinh\sqrt{\mu+t}}
-\frac{\Bigl(\int_0^{1/2}g(x)\sinh\bigl(\sqrt\mu\,x\bigr)\,dx\Bigr)^2}
     {\sqrt\mu\,\sinh\sqrt\mu}
\right]dt
\tag{4.4}
$$
with the second term interpreted as $(\int_0^{1/2}xg(x)dx)^2$ when $\mu=0$.

Now choose $g_\mu$ by (1.11) (and $g_0=x-\frac13$). By construction,
$\int_0^{1/2}g_\mu(x)\sinh(\sqrt\mu\,x)\,dx=0$, so the second term in the
bracket of (4.4) vanishes identically. The bracket is therefore the nonnegative
quantity
$$
R_\mu(t;g_\mu):=
\frac{\Bigl(\int_0^{1/2}g_\mu(x)\sinh\bigl(\sqrt{\mu+t}\,x\bigr)\,dx\Bigr)^2}
     {\sqrt{\mu+t}\,\sinh\sqrt{\mu+t}}\ge0 .
\tag{4.5}
$$
For $\mu>0$, $g_\mu$ is not identically zero (since $\sinh(\sqrt\mu\,x)$ is not
constant on $(0,1/2)$): indeed $\lambda_\mu>0$ while $\sinh(\sqrt\mu\,x)$
varies strictly between $0$ and $\sinh(\sqrt\mu/2)$; for $\mu=0$, $g_0=x-1/3$
is nonzero. Let
$$
F(k):=\int_0^{1/2}g_\mu(x)\sinh(kx)\,dx .
$$
Then $F$ is entire and $F(\sqrt\mu)=0$, so $F(k)=\int_0^{1/2}g_\mu(x)\sinh(kx)dx$
is not identically zero (otherwise all odd moments of $g_\mu$ would vanish and
$g_\mu=0$ by the argument of §3.1). Hence $R_\mu(t;g_\mu)>0$ for all but
finitely many $t>0$ in any bounded interval, and in particular its integral
against $t^{-p}$ is strictly positive, provided it is finite. Finiteness:

- as $t\downarrow0$, $F(\sqrt{\mu+t})\to F(\sqrt\mu)=0$. If $\mu>0$, then
  $F(\sqrt{\mu+t})=O(t)$, so the numerator is $O(t^2)$ and the denominator
  tends to $\sqrt\mu\,\sinh\sqrt\mu>0$. If $\mu=0$, then
  $F(k)=k\int_0^{1/2}xg_0(x)\,dx+O(k^3)=O(k^3)$ because
  $\int_0^{1/2}xg_0(x)\,dx=0$, so the numerator is $O(t^3)$ while
  $\sqrt t\,\sinh\sqrt t\sim t$. In both cases
  $R_\mu(t;g_\mu)=O(t^2)$; hence $t^{-p}R_\mu=O(t^{2-p})$ is integrable at
  $0$ since $p<2$;
- as $t\to\infty$, $|F(\sqrt{\mu+t})|\le \|g_\mu\|_{L^1}e^{\sqrt{\mu+t}/2}$ and
  $\sqrt{\mu+t}\sinh\sqrt{\mu+t}\ge \frac12e^{\sqrt{\mu+t}}$, so
  $R_\mu(t;g_\mu)\le C/\sqrt{\mu+t}\le C't^{-1/2}$; hence
  $t^{-p}R_\mu\le C't^{-p-1/2}$ is integrable at infinity.

Therefore
$$
Q_p^{(\mu)}(g_\mu)
=\frac{\sin(\pi p)}{\pi}\int_0^\infty t^{-p}R_\mu(t;g_\mu)\,dt<0
\qquad(1<p<2),
\tag{4.6}
$$
because $\sin(\pi p)<0$ for $1<p<2$. Since $p>1>1/2$, the reflected kernel
$K_p^{(\mu)}$ is continuous on $[0,1/2]^2$; hence $Q_p^{(\mu)}$ is continuous
on $L^2(0,1/2)$, and $C_c^\infty(0,1/2)$ is dense in $L^2$. Approximating
$g_\mu$ in $L^2(0,1/2)$ by compactly supported smooth functions therefore gives
$g\in C_c^\infty(0,1/2)$ with $Q_p^{(\mu)}(g)<0$ as well. This proves
Theorem 2(2) and (1.12).

For the cube $d\ge2$ and $1<p<2$, choose any transverse mode
$\mathbf m_0\in\mathbb N^{d-1}$, with mass $\mu_{\mathbf m_0}>0$, and set
$F(x_1,x'):=g_{\mu_{\mathbf m_0}}(x_1)\Phi_{\mathbf m_0}(x')$. Then
$Q_p^{(d)}(F)=Q_p^{(\mu_{\mathbf m_0})}(g_{\mu_{\mathbf m_0}})<0$ by (2.3);
by the continuity footnote in §3.2, some $f\in C_c^\infty(I_d)$ has
$Q_p^{(d)}(f)<0$ as well. For the unit interval $d=1$ this is the archived
massless witness $g_0=x-\frac13$ for $1<p<2$. $\square$

---

## 5. Failure for $p\ge2$: exact $p=2$ formula and large-mass scaling

### 5.1 The exact rank-two formula at $p=2$

For $\mu>0$, $k=\sqrt\mu$, the resolvent kernel of $(A_1+\mu)^{-1}$ on the
reflected square is (2.6). Since
$$
(A_1+\mu)^{-2}=-\frac{\partial}{\partial\mu}(A_1+\mu)^{-1}
=-\frac{1}{2k}\frac{\partial}{\partial k}(A_1+\mu)^{-1},
\tag{5.1}
$$
the reflected kernel at $p=2$ is
$$
K_2^{(\mu)}(x,y)
=-\frac{1}{2k}\frac{\partial}{\partial k}
\left(\frac{\sinh(kx)\sinh(ky)}{k\sinh k}\right).
\tag{5.2}
$$
Writing $a(k):=(k\sinh k)^{-1}$, we have
$a'(k)=-\frac{\sinh k+k\cosh k}{k^2\sinh^2k}
=-\frac{1+k\coth k}{k^2\sinh k}<0$, and
(5.2) expands as
$$
K_2^{(\mu)}(x,y)
=-\frac{1}{2k}\Bigl[
a'(k)\sinh(kx)\sinh(ky)
+a(k)\bigl(x\cosh(kx)\sinh(ky)+y\cosh(ky)\sinh(kx)\bigr)
\Bigr].
\tag{5.3}
$$
Integrating against $g(x)g(y)$ and using symmetry of the double integral gives
(1.13):
$$
Q_2^{(\mu)}(g)
=-\frac{1}{2k}\Bigl(a'(k)I_s(g)^2+2a(k)I_s(g)I_{xc}(g)\Bigr).
$$
The matrix of this quadratic form in $(I_s,I_{xc})$ is
$M(k)=-\frac{1}{2k}\begin{pmatrix}a'(k)&a(k)\\ a(k)&0\end{pmatrix}$; its
determinant is $-a(k)^2/(4k^2)<0$ and $M_{11}=-a'(k)/(2k)>0$, so $M(k)$ has
signature $(1,1)$. Since $\sinh(kx)$ and $x\cosh(kx)$ are linearly independent
in $L^2(0,1/2)$, the linear map $g\mapsto(I_s(g),I_{xc}(g))$ is surjective:
given any $(u,v)\in\mathbb R^2$ there exists a smooth compactly supported $g$
with $I_s(g)=u$, $I_{xc}(g)=v$ (by the Riesz representation theorem applied to
the linearly independent pair, or directly solving the $2\times2$ Gram
system). Choosing $(u,v)$ in the negative cone of $M(k)$ yields
$Q_2^{(\mu)}(g)<0$. This proves Theorem 2(3) and handles $p=2$ in every
dimension with any positive transverse mass. $\square$

### 5.2 The halfline kernel $G_p$

For $p>1/2$ define the even function
$$
G_p(t):=\frac{1}{2\pi}\int_{\mathbb R}\frac{e^{i\xi t}}{(1+\xi^2)^p}\,d\xi,
\qquad t\in\mathbb R .
\tag{5.4}
$$
It is the kernel of $(1-\partial_x^2)^{-p}$ on $\mathbb R$. The classical
Fourier–Bessel identity gives, for $t\ne0$,
$$
G_p(t)=\frac{1}{\sqrt\pi\,\Gamma(p)}
\left(\frac{|t|}{2}\right)^{p-1/2}K_{p-1/2}(|t|),
\tag{5.5}
$$
and in particular
$$
G_p(0)=\frac{\Gamma(p-1/2)}{2\sqrt\pi\,\Gamma(p)}>0,
\qquad
G_p\ \text{is even and continuous at }0 .
\tag{5.6}
$$
Moreover $G_p\in L^1(\mathbb R)\cap C_0(\mathbb R)$ and there is
$C_p<\infty$ with
$$
|G_p(t)|\le C_p e^{-|t|/2}\qquad(t\in\mathbb R).
\tag{5.7}
$$
(For (5.7), use the standard Bessel bounds: $K_\nu(r)\le C_\nu r^{-1/2}e^{-r}$
for $r\ge1$ and continuity of $G_p$ on $[-1,1]$.)

**Lemma 5.1 (halfline positivity for $0<p\le1$).** For $0<p\le1$ the kernel
$(u,v)\mapsto G_p(u+v)$ is positive semidefinite on $(0,\infty)^2$:
$$
\mathcal I_p(\phi):=\int_0^\infty\int_0^\infty
\phi(u)\phi(v)G_p(u+v)\,du\,dv\ge0
\qquad\text{for all }\phi\in C_c^\infty(0,\infty).
\tag{5.8}
$$
For $p=1$, $G_1(t)=\frac12e^{-|t|}$ and the form is rank one:
$\mathcal I_1(\phi)=\frac12(\int_0^\infty\phi(u)e^{-u}du)^2$.

*Proof.* For $0<p<1$, the scalar identity (2.11) with $\lambda=1+\xi^2$ gives
$$
(1+\xi^2)^{-p}=\frac{\sin(\pi p)}{\pi}\int_0^\infty\frac{s^{-p}}{1+\xi^2+s}\,ds .
\tag{5.9}
$$
The inverse Fourier transform of $(1+s+\xi^2)^{-1}$ is, with $\kappa=\sqrt{1+s}$,
$\frac{1}{2\kappa}e^{-\kappa|t|}$. For $u,v>0$, $|u+v|=u+v$, so
$$
G_p(u+v)=\frac{\sin(\pi p)}{\pi}\int_0^\infty s^{-p}\frac{e^{-\kappa u}e^{-\kappa v}}{2\kappa}\,ds,
\qquad \kappa=\sqrt{1+s}.
\tag{5.10}
$$
Integrating against $\phi(u)\phi(v)$ and using Tonelli (all factors
nonnegative because $\sin(\pi p)>0$ for $0<p<1$) gives
$$
\mathcal I_p(\phi)=\frac{\sin(\pi p)}{\pi}\int_0^\infty
\frac{s^{-p}}{2\sqrt{1+s}}
\Bigl(\int_0^\infty\phi(u)e^{-\sqrt{1+s}\,u}\,du\Bigr)^2ds\ge0.
\tag{5.11}
$$
The case $p=1$ is immediate from $G_1(t)=\frac12e^{-|t|}$. $\square$

**Lemma 5.2 (failure of the halfline kernel for every $p>1$).** For every
$p>1$ there exist $a,b>0$ such that
$$
G_p(a+b)^2>G_p(2a)\,G_p(2b).
\tag{5.12}
$$
Consequently there exists $\phi\in C_c^\infty(0,\infty)$ with
$\mathcal I_p(\phi)<0$.

*Proof.* We use the small-$t$ behavior of $G_p$ at $t>0$. There are three
cases.

**(i) $p>3/2$.** Then $\xi^2(1+\xi^2)^{-p}\in L^1(\mathbb R)$, so
$G_p\in C^2(\mathbb R)$ and
$$
G_p''(0)=-\frac{1}{\pi}\int_0^\infty\frac{\xi^2}{(1+\xi^2)^p}\,d\xi
=-\frac{\Gamma(p-3/2)}{4\sqrt\pi\,\Gamma(p)}<0.
\tag{5.13}
$$
Let $G_0:=G_p(0)>0$, $\beta:=\frac12G_p''(0)<0$. Then
$G_p(t)=G_0+\beta t^2+o(t^2)$ as $t\downarrow0$, and
$$
G_p(t)^2-G_p(0)G_p(2t)
=[G_0+\beta t^2+o(t^2)]^2-G_0[G_0+4\beta t^2+o(t^2)]
=-2G_0\beta t^2+o(t^2)>0
\tag{5.14}
$$
for all sufficiently small $t>0$.

**(ii) $1<p<3/2$.** Put $\nu:=p-\frac12\in(\frac12,1)$. The standard
small-argument expansion of the modified Bessel function
$$
K_\nu(t)=\frac{\pi}{2\sin(\pi\nu)}\bigl(I_{-\nu}(t)-I_\nu(t)\bigr),
\qquad
I_\nu(t)=\sum_{k=0}^\infty\frac{(t/2)^{2k+\nu}}{k!\,\Gamma(k+1+\nu)},
\tag{5.15}
$$
combined with (5.5), yields
$$
G_p(t)=G_0-c_p\,t^{2p-1}+O(t^2),
\qquad
c_p:=\frac{\sqrt\pi\,2^{-(2p-1)}}{2\sin(\pi\nu)\,\Gamma(p)\,\Gamma(1+\nu)}>0 .
\tag{5.16}
$$
(Only the $k=0$ term of $I_\nu$ is needed for the coefficient; the $I_{-\nu}$
series contributes the constant and $O(t^2)$ terms.) Let $\alpha:=2p-1\in(1,2)$.
Then
$$
G_p(t)^2-G_p(0)G_p(2t)
=G_0c_p\,(2^\alpha-2)\,t^\alpha+o(t^\alpha)>0
\qquad(t\downarrow0),
\tag{5.17}
$$
because $2^\alpha>2$ for $\alpha>1$.

**(iii) $p=3/2$.** Here (5.5) gives
$G_{3/2}(t)=\frac{1}{\sqrt\pi\,\Gamma(3/2)}\frac{t}{2}K_1(t)$, and the
standard expansion
$K_1(t)=\frac1t+\frac t2\bigl(\ln(t/2)+\gamma-\frac12\bigr)+O(t^3\ln t)$
gives
$$
G_{3/2}(t)=\frac{1}{\pi}-\frac{1}{2\pi}t^2\ln\frac1t+O(t^2)
\qquad(t\downarrow0).
\tag{5.18}
$$
A direct expansion (using $\ln(1/(2t))=\ln(1/t)-\ln2$) yields
$$
G_{3/2}(t)^2-G_{3/2}(0)G_{3/2}(2t)
=\frac{1}{2\pi^2}\,t^2\Bigl(2\ln\frac1t-4\ln2\Bigr)+O(t^2)>0
\tag{5.19}
$$
for all sufficiently small $t>0$.

In all three cases we have found $b:=t>0$ such that
$G_p(b)^2>G_p(0)G_p(2b)$. Since $G_p$ is continuous on $[0,\infty)$ (in
particular at $0$), this strict inequality persists for $a>0$ sufficiently
small:
$G_p(a+b)^2>G_p(2a)G_p(2b)$, proving (5.12).

To pass from (5.12) to a test function, choose $a,b>0$ satisfying (5.12) and
put
$$
\gamma_0:=\frac{G_p(a+b)}{G_p(2b)}>0,
\qquad
D:=G_p(2a)-2\gamma_0G_p(a+b)+\gamma_0^2G_p(2b)
=-\frac{G_p(a+b)^2-G_p(2a)G_p(2b)}{G_p(2b)}<0 .
\tag{5.20}
$$
Let $\rho\in C_c^\infty(-1,1)$ be nonnegative with $\int_{\mathbb R}\rho=1$,
and define for small $\delta>0$
$$
\phi_\delta(u):=\delta^{-1/2}\Bigl[\rho\Bigl(\frac{u-a}{\delta}\Bigr)
-\gamma_0\,\rho\Bigl(\frac{u-b}{\delta}\Bigr)\Bigr].
\tag{5.21}
$$
For small $\delta<\min(a,b)/2$, $\phi_\delta\in C_c^\infty(0,\infty)$. Since
$G_p(u+v)$ is continuous on the compact set containing
$\operatorname{supp}\phi_\delta$, dominated convergence gives
$$
\mathcal I_p(\phi_\delta)\longrightarrow
G_p(2a)-2\gamma_0G_p(a+b)+\gamma_0^2G_p(2b)=D<0
\qquad(\delta\downarrow0).
\tag{5.22}
$$
Fixing $\delta>0$ small enough gives $\phi:=\phi_\delta$ with
$\mathcal I_p(\phi)<0$. $\square$

### 5.3 Large-mass scaling lemma

**Lemma 5.3 (image expansion of the massive interval kernel).** Fix $p>1$ and
put $\varepsilon:=\mu^{-1/2}\in(0,1]$. Let $\mathcal K_\varepsilon(x,z)$ be
the kernel of $(A_1+\varepsilon^{-2})^{-p}$ on $(0,1)$, and let
$K_\varepsilon(x,y):=\mathcal K_\varepsilon(x,1-y)$ be the reflected kernel on
$(0,1/2)^2$. Then
$$
\mathcal K_\varepsilon(x,z)=
\varepsilon^{2p-1}\sum_{k\in\mathbb Z}
\left[
G_p\!\left(\frac{x-z+2k}{\varepsilon}\right)
-G_p\!\left(\frac{x+z+2k}{\varepsilon}\right)
\right]
\qquad(x,z\in(0,1)).
\tag{5.23}
$$
In particular, for $x=\frac12-\varepsilon u$, $y=\frac12-\varepsilon v$ with
$u,v\ge0$ and $x,y\in(0,1/2)$,
$$
K_\varepsilon\Bigl(\frac12-\varepsilon u,\frac12-\varepsilon v\Bigr)
=\varepsilon^{2p-1}\bigl[G_p(u+v)+E_\varepsilon(u,v)\bigr],
\tag{5.24}
$$
where $E_\varepsilon$ satisfies, for $0<\varepsilon\le1/4$ and all such $u,v$,
$$
|E_\varepsilon(u,v)|\le C'_p\,e^{-1/(8\varepsilon)}
\tag{5.25}
$$
with a constant $C'_p$ depending only on $p$.

*Proof.* The function $G_p$ is the kernel of $(1-\partial_x^2)^{-p}$ on
$\mathbb R$; hence $\varepsilon^{-1}G_p((x-z)/\varepsilon)$ is the kernel of
$(1-\varepsilon^2\partial_x^2)^{-p}$ on $\mathbb R$. The Dirichlet heat
kernel on $(0,1)$ is obtained by the method of images from the full-line heat
kernel, and
$$
(1+\varepsilon^2A_1)^{-p}
=\frac{1}{\Gamma(p)}\int_0^\infty s^{p-1}e^{-s}e^{-s\varepsilon^2A_1}\,ds .
$$
Integrating the image series against $s^{p-1}e^{-s}$ (legitimately, since
$p>1/2$ makes all series absolutely convergent) gives
$$
(1+\varepsilon^2A_1)^{-p}(x,z)
=\sum_{k\in\mathbb Z}\frac{1}{\varepsilon}
\left[
G_p\!\left(\frac{x-z+2k}{\varepsilon}\right)
-G_p\!\left(\frac{x+z+2k}{\varepsilon}\right)
\right].
\tag{5.26}
$$
Multiplying by $\varepsilon^{2p}$ (since
$(A_1+\varepsilon^{-2})^{-p}=\varepsilon^{2p}(1+\varepsilon^2A_1)^{-p}$)
proves (5.23).

Now set $x=\frac12-\varepsilon u$, $y=\frac12-\varepsilon v$, $z=1-y$.
Then
$$
x-z=x-(1-y)=x+y-1=-\varepsilon(u+v),
\qquad
x+z=x+1-y=1+\varepsilon(v-u).
$$

Therefore the $k=0$ term in the first family is
$G_p(-(u+v))=G_p(u+v)$ by evenness of $G_p$. For all other terms in
(5.23):

- If $k\ne0$, then
  $\left|\frac{x-z+2k}{\varepsilon}\right|
  =\left|-(u+v)+\frac{2k}{\varepsilon}\right|$.
  Since $0\le u,v\le (2\varepsilon)^{-1}$ (as $x,y\ge0$), we have
  $u+v\le\varepsilon^{-1}$, and hence $|(x-z+2k)/\varepsilon|\ge 1/\varepsilon$.
- For the second family
  $\frac{x+z+2k}{\varepsilon}=
  \frac{1+2k}{\varepsilon}+(v-u)$ with $|v-u|\le(2\varepsilon)^{-1}$.
  For $k=0$: $\ge 1/(2\varepsilon)$; for $k=-1$: $\le -1/(2\varepsilon)$;
  for all other $k$ the absolute value is even larger. Thus every second-family
  argument has absolute value at least $1/(2\varepsilon)$.

Using (5.7), each non-leading term is bounded by
$C_p e^{-|t|/2}\le C_p e^{-1/(4\varepsilon)}$ (with $|t|\ge1/(2\varepsilon)$),
and the number of terms of size $\asymp |k|/\varepsilon$ is summable with an
exponentially small tail. Hence (5.24)–(5.25) follow (absorbing constants into
$C_p'$). $\square$

**Lemma 5.4 (scaling transfer).** Fix $p>1$ and let
$0<\varepsilon\le1/4$. For $\phi\in C_c^\infty(0,\infty)$ define
$$
g_\varepsilon(x):=\varepsilon^{-1/2}\phi\Bigl(\frac{1/2-x}{\varepsilon}\Bigr),
\qquad x\in(0,1/2),
\tag{5.27}
$$
extended by $0$ outside $(0,1/2)$. If $\operatorname{supp}\phi\subset(0,1/(4\varepsilon))$,
then $g_\varepsilon\in C_c^\infty(0,1/2)$ and
$$
Q_p^{(\varepsilon^{-2})}(g_\varepsilon)
=\varepsilon^{2p}\,\mathcal I_p(\phi)
+O\!\bigl(\varepsilon^{2p}e^{-1/(8\varepsilon)}\|\phi\|_{L^1}^2\bigr).
\tag{5.28}
$$

*Proof.* Change variables $x=\frac12-\varepsilon u$ in (1.6). Since
$g_\varepsilon(x)=\varepsilon^{-1/2}\phi(u)$ and $dx=\varepsilon\,du$, we get
$$
Q_p^{(\varepsilon^{-2})}(g_\varepsilon)
=\varepsilon\int_0^\infty\int_0^\infty
\phi(u)\phi(v)\,
K_\varepsilon\Bigl(\frac12-\varepsilon u,\frac12-\varepsilon v\Bigr)\,du\,dv .
$$
Inserting (5.24) gives
$$
Q_p^{(\varepsilon^{-2})}(g_\varepsilon)
=\varepsilon^{2p}\int_0^\infty\int_0^\infty\phi(u)\phi(v)G_p(u+v)\,du\,dv
+\varepsilon^{2p}\int\!\!\int\phi(u)\phi(v)E_\varepsilon(u,v)\,du\,dv.
$$
The last term is bounded by
$\varepsilon^{2p}C_p'e^{-1/(8\varepsilon)}\|\phi\|_{L^1}^2$ by (5.25), which
is (5.28). $\square$

**Proposition 5.5 (large-mass failure).** For every $p>1$ there exists
$\mu_0(p)>0$ such that for every $\mu\ge\mu_0(p)$ there exists
$g\in C_c^\infty(0,1/2)$ with $Q_p^{(\mu)}(g)<0$.

*Proof.* By Lemma 5.2 choose $\phi\in C_c^\infty(0,\infty)$ with
$\mathcal I_p(\phi)<0$. Fix such a $\phi$, let $\varepsilon>0$ be small
enough that $\operatorname{supp}\phi\subset(0,1/(4\varepsilon))$, and put
$\mu:=\varepsilon^{-2}$. Then (5.28) gives
$$
Q_p^{(\mu)}(g_\varepsilon)
=\varepsilon^{2p}\mathcal I_p(\phi)
+O\bigl(\varepsilon^{2p}e^{-1/(8\varepsilon)}\|\phi\|_{L^1}^2\bigr)<0
$$
for all sufficiently small $\varepsilon>0$. Taking $\mu_0(p)$ to be the
reciprocal square of such an $\varepsilon$ proves the proposition. $\square$

### 5.4 Proof of Theorem 1 for $p>1$

Let $d\ge1$, $L_1,\dots,L_d>0$, and $p>1$.

- If $d=1$, this is the archived result of Krein III m3 for $p>1$ (with the
  explicit witnesses $g_0=x-\frac13$ for $1<p<2$ and $g(x)=2\sin(3\pi x)$ for
  $p\ge2$). Our §4 and §5.1 also re-prove the $1<p<2$ and $p=2$ cases for
  $\mu=0$.
- Suppose $d\ge2$. By (2.10), it suffices to find one transverse mode
  $\mathbf m$ and a one-dimensional test function $g$ with
  $Q_p^{(L_1^2\mu_{\mathbf m})}(g)<0$, where
  $L_1^2\mu_{\mathbf m}=\pi^2\sum_{j=2}^d(L_1/L_j)^2m_j^2$.
  For $1<p<2$ we can take any $\mathbf m$ (say $\mathbf m=(1,\dots,1)$) and
  use Theorem 2(2). For $p=2$ we can take any $\mathbf m$ and use
  Theorem 2(3). For $p>2$, the masses $L_1^2\mu_{\mathbf m}$ are unbounded as
  $m_2\to\infty$ (with $L_2$ fixed), so choose $\mathbf m$ with
  $L_1^2\mu_{\mathbf m}\ge\mu_0(p)$ and apply Proposition 5.5.
  Then the unit-cube function $G(s_1,s'):=g(s_1)\Phi_{\mathbf m}(s')$
  satisfies $Q_p^{(L)}(U_L^{-1}G)=L_1^{2p}Q_p^{(L_1^2\mu_{\mathbf m})}(g)<0$
  by (2.10); by the continuity footnote in §3.2 (applied after the unitary
  rescaling) some $f\in C_c^\infty(I_L)$ has $Q_p^{(L)}(f)<0$ as well.
  This proves failure for every $p>1$. $\square$

---

## 6. Sharpness, endpoint cases, explicit constants and witnesses

1. **Sharpness of $p=1$.** The positivity in §3 and the failure in §4–§5 meet
   exactly at $p=1$: $Q_p\ge0$ for $0<p\le1$ and $Q_p\not\ge0$ for every
   $p>1$, for every box in every dimension.

2. **Endpoint $p=1$.** At $p=1$ the form is positive but not strictly positive.
   In one dimension its kernel is exactly
   $\{f:\int_0^{1/2}xf(x)\,dx=0\}$ (an infinite-dimensional subspace). In
   $d\ge2$ the $L^2$ kernel contains the nonzero functions
   $g(x_1)\Phi_{\mathbf m_0}(x')$ with
   $\int_0^{1/2}g(x)\sinh(\sqrt{\mu_{\mathbf m_0}}x)\,dx=0$, and the
   Baire-category argument of §3.2 shows that the kernel also contains nonzero
   $f\in C_c^\infty(I_d)$.

3. **Degenerate endpoint $p=0$.** The identity covariance has reflected kernel
   supported on $x_1+y_1=L_1$, which is disjoint from the open half-cube, so
   $Q_0=0$ identically. The point $p=0$ is therefore a trivial endpoint, not a
   further positive range.

4. **Explicit constants in the large-mass mechanism.** For $p>1/2$:
   $$
   G_p(0)=\frac{\Gamma(p-\frac12)}{2\sqrt\pi\,\Gamma(p)},\qquad
   G_p''(0)=-\frac{\Gamma(p-\frac32)}{4\sqrt\pi\,\Gamma(p)}\quad(p>\tfrac32),
   $$
   and for $1<p<\tfrac32$ the leading singular coefficient in (5.16) is
   $$
   c_p=\frac{\sqrt\pi\,2^{-(2p-1)}}{2\sin\!\bigl(\pi(p-\frac12)\bigr)\Gamma(p)\Gamma(p+\frac12)}>0 .
   $$
   At $p=2$ the exact formula is especially simple:
   $$
   G_2(t)=\frac14(1+|t|)e^{-|t|},\qquad
   G_2(t)^2-G_2(0)G_2(2t)=\frac{t^2}{16}e^{-2t}>0\quad(t>0).
   $$
   At $p=3/2$: $G_{3/2}(0)=1/\pi$ and
   $G_{3/2}(t)=\frac1\pi-\frac{1}{2\pi}t^2\ln(1/t)+O(t^2)$.

5. **Explicit witnesses.**
   - For $1<p<2$ and a transverse mass $\mu>0$: $g_\mu(x)=\sinh(\sqrt\mu\,x)
     -\lambda_\mu$ with $\lambda_\mu$ from (1.11); for $\mu=0$:
     $g_0(x)=x-\frac13$.
   - For $p=2$ and $\mu>0$: choose any $g\in C_c^\infty(0,1/2)$ with
     $(I_s(g),I_{xc}(g))=(1,M)$ where
     $$
     M>\frac{1+k\coth k}{2k}>0,\qquad k=\sqrt\mu
     $$
     (such $g$ exists because the linear map is onto); then from (1.13),
     $$
     Q_2^{(\mu)}(g)=-\frac{1}{2k}\bigl(a'(k)+2a(k)M\bigr)<0.
     $$
     Explicitly, taking the $2\times2$ Gram matrix of the independent pair
     $\sinh(kx)$, $x\cosh(kx)$ and solving for the coefficients produces such
     a $g$.
   - For $p>1$ and large $\mu$: any $\phi\in C_c^\infty(0,\infty)$ with
     $\mathcal I_p(\phi)<0$, which exists by Lemma 5.2, gives
     $g_\varepsilon(x)=\varepsilon^{-1/2}\phi((1/2-x)/\varepsilon)$ with
     $\varepsilon=\mu^{-1/2}$ small.

6. **Dimension and aspect-ratio independence.** Neither the threshold $p=1$ nor
   the qualitative endpoint structure depends on $d$ or on $L_1,\dots,L_d$.
   The mechanism is that each transverse Dirichlet mode produces a massive
   one-dimensional block; for $d\ge2$ the transverse spectrum is unbounded, and
   large mass is precisely what produces counterexamples for $p>2$
   (Proposition 5.5).

7. **Krein-space reading.** For $p>1/2$, the compressed reflected operator
   $T_p^{(L)}:=P_{I_L}\theta_L C_p^{(L)}P_{I_L}$ on $L^2(I_L)$ is compact and
   self-adjoint (for rectangles with smooth kernel; on the unit interval this
   is the operator $K_p$ of the archived report). Theorem 1 says:
   $T_p^{(L)}\ge0$ iff $0<p\le1$, and for every $p>1$ the negative index
   satisfies $n_-(T_p^{(L)})\ge1$. This report makes no claim about whether
   $n_-(T_p^{(L)})$ is finite or infinite, nor about its exact value, for
   $p>1$.

---

## 7. Scope, limitations, archived/classical/new material

### Scope and what is not claimed

- **Object.** The theorem concerns the *spectral* (functional-calculus)
  fractional Dirichlet Laplacian $A_L^{-p}$ on a rectangular box $\Omega_L$,
  reflection in a mid-plane perpendicular to one coordinate, and the
  reflection-positivity quadratic form $Q_p^{(L)}$. It is a statement about
  a Gaussian covariance kernel; no Osterwalder–Schrader reconstruction,
  interacting field, or transfer-matrix construction is claimed.
- **Not treated.** The restricted fractional Laplacian with exterior
  Dirichlet data; non-rectangular domains (balls, polygons, triangles);
  Neumann, periodic, mixed Dirichlet–Neumann, delta-point, or oblique
  reflections; multi-interval domains; matrix-valued covariances; fractional
  orders $p\le0$; negative eigenvalues count/finiteness and rates for $p>1$
  (a different open question).
- **Massive one-dimensional problem.** For $p>2$ and *intermediate* positive
  masses $0<\mu<\mu_0(p)$, the failure of $Q_p^{(\mu)}$ is not proved here;
  the box theorem does not need it because transverse masses are unbounded for
  $d\ge2$. See Remark 1.1. For $d=1$ the massless case $\mu=0$ is archived for
  all $p>1$.
- **Verification vs. proof.** The symbolic and numerical checks in `verify.py`
  corroborate the exact identities, signs, and inertia computations; the
  analytic proofs of §2–§5 are the proof. No literature-priority claim is made.

### Archived material (quoted, not re-proved as new)

- The one-dimensional massless result (threshold $0<p\le1$, positivity formula,
  explicit witnesses $f_0=x-\frac13$ for $1<p<2$ and $g=2\sin(3\pi x)$ for
  $p\ge2$, endpoint $p=2$ formula) is Krein III m3:
  `results/fractional_krein_space_findings_iii/swarm_smy5elw3c_m3/report.md`.
  We re-derive the $1<p<2$ massive generalization and the $p=2$ massive
  formula, and use the $d=1$ result as the base case of Theorem 1.
- The general framework of spectral fractional Gaussian fields and the
  distinction between the periodic Weyl covariance (Krein II m2) and the
  Dirichlet covariance (Krein III m3) are as recorded there.
- The full-space massive covariance symbol family
  $((|p|^2)^s+\mu^{2s})^{-1}$ in
  `results/fractional_qft_string_findings/swarm_smy45encj_m1/report.tex`
  is a different one-parameter family from the kernel $G_p$ of (5.4) (its
  $s=1$ member is our $G_1$ with mass rescaled); its reflection-positivity
  threshold in $s$ does not imply any statement about $p>1$ here.

### Classical tools

Fourier transform and spectral theorem for Dirichlet Laplacians; method of
images for the heat kernel; Green function of $-\partial_x^2+k^2$; the Beta
integral $\int_0^\infty s^{a-1}(1+s)^{-1}ds=\pi/\sin(\pi a)$; Taylor/Laurent
expansion of the modified Bessel function $K_\nu$; Weierstrass polynomial
density on a compact interval; the Baire category theorem in a Fréchet space;
Tonelli and dominated convergence. None of these is claimed as new.

### New content of this report

1. The sharp reflection-positivity threshold on every box $(0,L_1)\times\cdots
   \times(0,L_d)$ in every dimension $d\ge1$: $Q_p^{(L)}\ge0$ iff
   $0<p\le1$ (Theorem 1), including strict positivity for $0<p<1$ and the
   non-strict endpoint $p=1$.
2. The exact transverse-mode block decomposition into massive one-dimensional
   kernels (§2.1 / formulas (2.3), (2.10)).
3. The all-mass positivity proof for $0<p\le1$ in the massive kernel and the
   explicit all-mass negative witness $g_\mu$ for $1<p<2$ (Theorem 2(1),(2)).
4. The exact rank-two indefinite formula for $p=2$ at every $\mu>0$
   (Theorem 2(3)).
5. The halfline-kernel non-positivity lemma for every $p>1$ (Lemma 5.2) and
   the large-mass scaling transfer to the interval (Lemmas 5.3–5.4), giving
   failure for every $p>1$ in every dimension $d\ge2$.

---

## 8. Deterministic verification summary

`verify.py` performs the following deterministic checks and prints a summary
line for each; its saved output ends with `ALL CHECKS PASSED`.

1. **Symbolic kernel identities (SymPy).** Green function $G_k$ of
   $-\partial_x^2+k^2$: boundary values, continuity at $x=z$, derivative jump
   $-1$, ODE on both sides; reflected factorization
   $G_k(x,1-y)=\sinh(kx)\sinh(ky)/(k\sinh k)$; parity
   $\varphi_n(L-x)=(-1)^{n+1}\varphi_n(x)$ for $n=1,\dots,6$.
2. **Symbolic Beta identities** at rational $p$ (e.g. $p=1/2$ for (2.11),
   $p=3/2$ for (2.12)) and high-precision (`mpmath`, 50 digits) checks for
   several real $p$ and $\lambda$.
3. **Small-$t$ Bessel constants.** High-precision checks of
   $G_p(0)=\Gamma(p-\frac12)/(2\sqrt\pi\Gamma(p))$, of
   $G_p''(0)=-\Gamma(p-\frac32)/(4\sqrt\pi\Gamma(p))$ for $p>\frac32$, of
   $G_p(t)=G_p(0)-c_pt^{2p-1}+O(t^2)$ for $1<p<\frac32$, of
   $G_{3/2}(t)=\frac1\pi-\frac{1}{2\pi}t^2\ln(1/t)+O(t^2)$, of
   $G_2(t)=\frac14(1+t)e^{-t}$, and of the exact determinant identity
   $G_2(t)^2-G_2(0)G_2(2t)=t^2e^{-2t}/16>0$.
4. **Halfline kernel non-positivity.** For sample $p\in\{1.1,1.25,1.4,1.5,
   1.75,2,3\}$: verify $G_p(a+b)^2>G_p(2a)G_p(2b)$ at explicit small $a,b$;
   construct the two-bump function $\phi_\delta$ and verify
   $\mathcal I_p(\phi_\delta)<0$ by quadrature.
5. **Massive one-dimensional forms.** Deterministic Gauss–Legendre matrix
   computations of $Q_p^{(\mu)}$ on an orthonormal basis of $L^2(0,1/2)$:
   positive definite for $p\in\{0.3,0.7,1\}$ and sample $\mu$; negative
   eigenvalues for $p\in\{1.2,1.5,2,2.5,3\}$; verification of the explicit
   witness $g_\mu$ in (1.11) via the integral representation (1.12); check of
   the rank-two formula (1.13) against the spectral sum at several $\mu$;
   explicit moment construction with $Q_2^{(\mu)}(g)<0$.
6. **Image formula and scaling transfer.** Numerical verification of (5.23)
   against the spectral sum of $(1+\varepsilon^2A_1)^{-p}$; verification of
   the convergence $K_\varepsilon(\frac12-\varepsilon u,\frac12-\varepsilon v)
   \sim\varepsilon^{2p-1}G_p(u+v)$ as $\varepsilon\downarrow0$; a direct
   negative value of $Q_p^{(\mu)}(g_\varepsilon)$ for a scaled bump at
   $p=2.5$.
7. **Higher-dimensional blocks and rectangles.** Check of the exact block
   decomposition (2.3) on finite transverse expansions in $d=2$; check of the
   rectangle rescaling formula (2.10) for $L_1=2$, $L_2=3$, $p=3/2$; positivity
   for $p\le1$; negative directions for $p>1$ using a single transverse mode;
   unboundedness of the transverse masses $\pi^2|\mathbf m|^2$.
8. **Endpoint $p=1$.** Symbolic verification of
   $Q_1(f)=(\int_0^{1/2}xf(x)dx)^2$ for the rank-one massless form; the
   nonzero vector $f_0=x-\frac13$; and a nonzero kernel vector in $d=2$ of
   the form $g(x_1)\phi_{m_0}(x_2)$ with $g\perp\sinh(\pi m_0 x_1)$.
