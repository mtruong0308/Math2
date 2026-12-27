# The Fujita critical exponent of the Bessel-tempered fractional heat equation is $1+\frac{2}{d}$

**Member** `m1`, swarm `smy59stgp`, direction `d2`.
**Files of this directory:** `report.md` (this file, complete proofs), `sources.md`
(separation of archived / classical / new material), `verify.py`,
`verify_output.txt` (deterministic checks, output ends in `ALL CHECKS PASSED`).

**Target (explicitly listed open point).** Part VI of
`results/fractional_pde_findings.tex`, *Open points*, item 5
("Nonlinear and time-fractional extensions"):

> "Existence/nonexistence, blow-up or comparison thresholds for tempered
> fractional nonlinear equations---and the interaction with Caputo
> time-fractional derivatives---are not addressed."

This report settles the first half of that item for the model semilinear
equation with power nonlinearity driven by the Bessel-tempered fractional
Laplacian $L_{\lambda,s}$: the sharp Fujita threshold is $p_c=1+2/d$; it
coincides with neither $1+2s/d$ nor any $\lambda$-dependent value, and it is
independent of $s\in(0,1)$ and of $\lambda>0$.  The Caputo time-fractional
interaction is **not** treated here (see §7).

---

## 0. Setting and main results

Let $d\ge 1$, $0<s<1$, $\lambda>0$.  As in Part VI of
`results/fractional_pde_findings.tex`, the **Bessel-tempered fractional
Laplacian** $L_{\lambda,s}$ on $\mathbb R^d$ is the nonnegative self-adjoint
operator with Fourier multiplier
$$\widehat{L_{\lambda,s}u}(\xi)=\psi_{\lambda,s}(\xi)\hat u(\xi),\qquad
\psi_{\lambda,s}(\xi):=(\lambda^2+|\xi|^2)^s-\lambda^{2s},\qquad \xi\in\mathbb R^d,$$
and heat kernel $p_{\lambda,t}$ determined by
$\widehat{p_{\lambda,t}}(\xi)=e^{-t\psi_{\lambda,s}(\xi)}$.
For $\lambda=0$ this is the fractional Laplacian $(-\Delta)^s$ with kernel
$p_{0,t}$.  We use throughout the $L^r$ spaces of Lebesgue measure on
$\mathbb R^d$ and write $L^1\cap L^\infty$ for $L^1(\mathbb R^d)\cap
L^\infty(\mathbb R^d)$ (with the essential-supremum norm
$\|\cdot\|_\infty$).

**Nonlinear problem.** For $p>1$ and $u_0\in L^1\cap L^\infty$, $u_0\ge 0$,
consider the semilinear Cauchy problem
$$\partial_t u+L_{\lambda,s}u=u^p\quad (t>0,\ x\in\mathbb R^d),\qquad
u(\cdot,0)=u_0. \tag{0.1}$$

**Definition 0.1 (mild solution).** Let $0<T\le\infty$.  A Bochner measurable
map $u:[0,T)\to L^1\cap L^\infty$ with $u(t)\ge 0$ a.e.\ and
$\sup_{t\in(0,T')}\bigl(\|u(t)\|_1+\|u(t)\|_\infty\bigr)<\infty$ for every
$T'<T$ is a *mild solution of (0.1) on $[0,T)$ with initial datum $u_0$* if
for a.e.\ $t\in(0,T)$
$$u(t)=p_{\lambda,t}*u_0+\int_0^t p_{\lambda,t-\tau}*\bigl(u(\tau)^p\bigr)\,d\tau
\tag{0.2}$$
(the Bochner integral converges in $L^1\cap L^\infty$: see §1.1).
Every nonnegative classical solution of (0.1) that lies in
$L^\infty_{\mathrm{loc}}((0,T);L^1\cap L^\infty)$ and satisfies
$u(t)\to u_0$ in $L^1$ is a mild solution (Duhamel's formula), so the
nonexistence statements below apply to classical solutions as well.

### Theorem A (blow-up for $1<p<1+2/d$)

Let $d\ge 1$, $0<s<1$, $\lambda>0$ and
$$1<p<1+\frac2d,\qquad \theta:=\frac{d(p-1)}{2}\in(0,1).$$
Let $u_0\in L^1\cap L^\infty$, $u_0\ge0$, $u_0\not\equiv0$, and let $u$ be a
mild solution of (0.1) on $[0,T)$ with $0<T\le\infty$.  Then
$$T<\infty,\qquad\qquad
(p-1)\,T\,(T+1)^{-\theta}\ \le\ \bigl[C_{d,s}\,\|u_0\|_1\bigr]^{1-p},
\tag{0.3}$$
where
$$C_{d,s}:=(4\pi c_s)^{-d/2}+(2\pi)^{-d}\!\!\int_{\mathbb R^d}e^{-c_s|\eta|^{2s}}d\eta,
\qquad c_s:=2^s-1. \tag{0.4}$$
Equivalently, with $K:=C_{d,s}\|u_0\|_1$ and
$$T_*(u_0):=\max\Bigl\{1,\ \Bigl(\frac{2^{\theta}K^{\,1-p}}{p-1}\Bigr)^{\frac1{1-\theta}}\Bigr\}, \tag{0.5}$$
every mild solution of (0.1) on $[0,T)$ satisfies $T\le T_*(u_0)$.  In
particular there is **no global mild solution**, and no nonnegative classical
solution with the stated integrability exists on any $[0,\infty)$.

### Theorem B (small-data global existence for $p>1+2/d$)

Let $d\ge 1$, $0<s<1$, $\lambda>0$ and
$$p>1+\frac2d,\qquad \theta:=\frac{d(p-1)}{2}>1,\qquad c_s:=2^s-1,$$
$$A_{d,s}:=(4\pi c_s)^{-d/2},\qquad
B_{d,s}:=(2\pi)^{-d}\!\!\int_{\mathbb R^d}e^{-c_s|\eta|^{2s}}d\eta
=\frac{\pi^{d/2}\,\Gamma\!\bigl(\frac{d}{2s}\bigr)}
{(2\pi)^d\,s\,\Gamma\!\bigl(\frac d2\bigr)\,c_s^{\,d/(2s)}},
\tag{0.6}$$
$C_{d,s}:=A_{d,s}+B_{d,s}$ and
$$D_{d,s}:=2^{d+1}\Bigl(A_{d,s}+2^{\frac{d}{2s}-\frac d2}B_{d,s}\Bigr). \tag{0.7}$$
Define the explicit number
$$a_0:=a_0(d,s,p):=\min\left\{1,\ \Bigl(\frac{\theta-1}{2}\Bigr)^{\frac1{p-1}},\
\Bigl(\frac{(\frac{dp}{2}-1)\,2^{-d/2}}{3}\Bigr)^{\frac1{p-1}},\
\Bigl(\frac{2^{\,1-dp/2}}{3}\Bigr)^{\frac1{p-1}},\
\Bigl(\frac{(\theta-1)\,2^{d/2}\,C_{d,s}}{D_{d,s}}\Bigr)^{\frac1{p-1}}\right\}>0 .
\tag{0.8}$$
Let $u_0\in L^1\cap L^\infty$, $u_0\ge0$, satisfy
$$a:=3\cdot 2^{d/2}\bigl(\|u_0\|_\infty+C_{d,s}\|u_0\|_1\bigr)\ \le\ a_0. \tag{0.9}$$
Then (0.1) possesses a global mild solution $u$ on $[0,\infty)$ satisfying, for
a.e.\ $t\ge0$,
$$\|u(t)\|_1\le 2\|u_0\|_1,\qquad \|u(t)\|_\infty\le a\,(1+t)^{-d/2}. \tag{0.10}$$
Consequently the set of $u_0\in L^1\cap L^\infty$, $u_0\ge 0$, for which a global
mild solution exists contains the nonempty open (in $L^1\cap L^\infty$) ball
$\{\|u_0\|_\infty+C_{d,s}\|u_0\|_1\le a_0\,3^{-1}2^{-d/2}\}$.

### Corollary C (any $\lambda>0$, via scaling)

Let $\lambda>0$ and let $v_0(y):=\lambda^{-\frac{2s}{p-1}}u_0(y/\lambda)$, so
that $\|v_0\|_1=\lambda^{\,d-\frac{2s}{p-1}}\|u_0\|_1$ and
$\|v_0\|_\infty=\lambda^{-\frac{2s}{p-1}}\|u_0\|_\infty$.

(i) If $1<p<1+2/d$ and $u$ is a mild solution of (0.1) on $[0,T)$ with
$u_0\in L^1\cap L^\infty$, $u_0\ge0$, $u_0\not\equiv0$, then
$$T\le\lambda^{-2s}\,T_*(v_0),\qquad
T_*(v_0):=\max\Bigl\{1,\ \Bigl(\frac{2^{\theta}\,[C_{d,s}\|v_0\|_1]^{1-p}}{p-1}
\Bigr)^{\frac1{1-\theta}}\Bigr\}; \tag{0.11}$$
in particular $T<\infty$: there is no global mild solution for any
$\lambda>0$, and the exponent $p_c=1+2/d$ is independent of $\lambda$.

(ii) If $p>1+2/d$ and
$$3\cdot2^{d/2}\,\lambda^{-\frac{2s}{p-1}}\bigl(\|u_0\|_\infty
+C_{d,s}\,\lambda^{d}\|u_0\|_1\bigr)\le a_0, \tag{0.12}$$
i.e.\ $\|v_0\|_\infty+C_{d,s}\|v_0\|_1\le a_0\,3^{-1}2^{-d/2}$, then (0.1)
possesses a global mild solution $u$ on $[0,\infty)$ with
$u(t,x)=\lambda^{\frac{2s}{p-1}}\,v(\lambda^{2s}t,\lambda x)$, where $v$ is
the global mild solution of the $\lambda=1$ problem with datum $v_0$ given by
Theorem B.

Both statements follow from the exact scaling identity (F3),
$p_{\lambda,t}(x)=\lambda^dp_{1,\lambda^{2s}t}(\lambda x)$; see §4.3.

### What is sharp, and the endpoint

* $p_c=1+2/d$ is a **sharp threshold**: below it every nontrivial datum blows
  up (Theorem A), above it small data give global solutions (Theorem B).  The
  value is independent of $s\in(0,1)$ and of $\lambda>0$.
* **Discontinuity at $\lambda=0$.**  At $\lambda=0$ the same two proofs with
  $d/2$ replaced by $d/(2s)$ give the threshold $p_c(0)=1+2s/d<1+2/d$
  (§5.2).  Hence, for every $0<s<1$,
  $\lim_{\lambda\downarrow0}p_c(\lambda)=1+2/d\ne 1+2s/d=p_c(0)$: the limits
  $t\to\infty$ and $\lambda\downarrow0$ do not commute, and on the interval
  $1+2s/d<p<1+2/d$ tempering destroys the small-data global solutions of
  the untempered equation (and at $p=1+2/d$ it does so for the large data of
  §5.3).
* **Endpoint $p=p_c$.**  At $p=1+2/d$ (i.e.\ $\theta=1$) the argument of
  Theorem A gives blow-up whenever $[C_{d,s}\|u_0\|_1]^{1-p}<p-1$, i.e.\
  $\|u_0\|_1>(p-1)^{-1/(p-1)}/C_{d,s}$ (§5.3); for small data at
  $p=p_c$ we prove neither blow-up nor global existence.  Nothing in this
  report is claimed about the endpoint beyond that conditional statement.
* At $s=1$ one has $\psi_{\lambda,1}(\xi)=|\xi|^2$, so $L_{\lambda,1}=-\Delta$:
  Theorems A and B reduce to the classical Fujita theorem for the heat
  equation, with the classical sharp Gaussian constant
  $A_{d,1}=(4\pi)^{-d/2}$ (see §5.1).

---

## 1. Imported facts

### 1.1 Archived inputs (used as black boxes, quoted from `results/fractional_pde_findings.tex`)

All archived statements below are proved in Part VI ("Bessel-tempered
fractional heat equations", member `m2` of swarm `smy3j7b6h`) of
`results/fractional_pde_findings.tex`, and are **not** re-proved or claimed
here.

* **(F1) Bernstein representation (Lemma 2.1 there).**  For every
  $\lambda\ge0$, $0<s<1$ and $\xi\in\mathbb R^d$,
  $$(\lambda^2+|\xi|^2)^s-\lambda^{2s}
  =\frac{s}{\Gamma(1-s)}\int_0^\infty(1-e^{-u|\xi|^2})e^{-\lambda^2u}\,u^{-1-s}du .$$
* **(F2) Positive Gaussian mixture (Theorem 2.3(a),(b) there).**  For
  $0<s<1$, $\lambda\ge0$, $t>0$, with $g_u(x)=(4\pi u)^{-d/2}e^{-|x|^2/(4u)}$,
  $$p_{\lambda,t}(x)=\int_0^\infty g_u(x)\,\mu_{\lambda,t}(du)
  =e^{t\lambda^{2s}}\int_0^\infty g_u(x)e^{-\lambda^2u}q_t(u)\,du\quad(\lambda>0),$$
  it is a smooth, strictly positive probability density on $\mathbb R^d$, and
  the associated semigroup is positivity preserving and an $L^\infty$
  contraction: $\|p_{\lambda,t}*f\|_\infty\le\|f\|_\infty$ and $p_{\lambda,t}*f\ge0$
  for $f\ge0$.
* **(F3) Exact scaling (Theorem 2.3(c), identity (2.7) there).**  For
  $\lambda>0$,
  $$p_{\lambda,t}(x)=\lambda^d\,p_{1,\lambda^{2s}t}(\lambda x),$$
  and $p_{0,t}(x)=t^{-d/(2s)}p_{0,1}\bigl(x\,t^{-1/(2s)}\bigr)$.
* **(F4) Exponential tilt (Lemma 2.2 there).**  $\mu_{\lambda,t}(du)
  =e^{t\lambda^{2s}}e^{-\lambda^2u}q_t(u)\,du$ with $q_t>0$ the $s$-stable
  subordinator density (Pollard), $\int_0^\infty q_t=1$.

Only (F2) and (F3) are actually used in the proofs below; (F1) and (F4) are
recorded because the constant $c_s$ of Lemma 1 below is read off the
integrand of (F1).  Immediate consequences of (F2) and $\widehat{p_{\lambda,t}}=e^{-t\psi_{\lambda,s}}$
that we use without further comment:

* $\|p_{\lambda,t}\|_1=1$, $p_{\lambda,t}\ge0$, $p_{\lambda,t}(-x)=p_{\lambda,t}(x)$
  (as $\psi_{\lambda,s}$ is even);
* the semigroup identity $p_{\lambda,t}*p_{\lambda,\tau}=p_{\lambda,t+\tau}$
  for $t,\tau>0$ (multiply the Fourier multipliers);
* the Bochner integral $\int_0^t p_{\lambda,t-\tau}*(u(\tau)^p)\,d\tau$
  converges in $L^1\cap L^\infty$ for every $t>0$ whenever
  $u\in L^\infty_{\mathrm{loc}}((0,t);L^1\cap L^\infty)$ and $u\ge0$:
  indeed
  $\|u(\tau)^p\|_1=\|u(\tau)\|_p^p\le\|u(\tau)\|_\infty^{p-1}\|u(\tau)\|_1$
  and $\|u(\tau)^p\|_\infty=\|u(\tau)\|_\infty^p$ are locally bounded in
  $\tau$, and $\|p_{\lambda,t-\tau}*f\|_1\le\|f\|_1$,
  $\|p_{\lambda,t-\tau}*f\|_\infty\le\|f\|_\infty$ by (F2).

### 1.2 Classical tools

* Young's convolution inequality, interpolation $\|f\|_r\le\|f\|_{\rho}^{\alpha}
  \|f\|_{\sigma}^{1-\alpha}$ for $1\le\rho\le r\le\sigma\le\infty$,
  $\frac1r=\frac{\alpha}{\rho}+\frac{1-\alpha}{\sigma}$.
* Jensen's inequality for the probability measure $\varphi(x)\,dx$ when
  $\varphi\ge0$ is a probability density: for $p>1$, $u\ge0$,
  $$\int_{\mathbb R^d}u^p\,\varphi\ \ge\ \Bigl(\int_{\mathbb R^d}u\,\varphi\Bigr)^p. \tag{1.1}$$
* Tonelli/Fubini and monotone convergence; the elementary integral
  $\int_0^\infty(1+s)^{-\gamma}ds=(\gamma-1)^{-1}$ for $\gamma>1$.

---

## 2. Two new lemmas

### Lemma 1 (pointwise lower bound for the symbol; sharp constant)

Let $0<s<1$ and $\lambda>0$.  For every $\xi\in\mathbb R^d$,
$$\psi_{\lambda,s}(\xi)\ \ge\ c_s\,\begin{cases}
\lambda^{2s-2}|\xi|^2, & |\xi|\le\lambda,\\[1mm]
|\xi|^{2s}, & |\xi|\ge\lambda,
\end{cases}
\qquad\text{with } c_s:=2^s-1. \tag{2.1}$$
The constant $2^s-1$ is optimal: at $|\xi|=\lambda$ the two expressions
coincide and $\psi_{\lambda,s}(\xi)=(2^s-1)\lambda^{2s}=(2^s-1)|\xi|^{2s}$.

**Proof.** Write $\xi=\lambda y\,e$ with $e$ a unit vector and $y=|\xi|/\lambda\ge0$.
Then $\psi_{\lambda,s}(\xi)=\lambda^{2s}\bigl[(1+y^2)^s-1\bigr]$.

*Case $0\le y\le1$.*  The function $h(z):=(1+z)^s-1$ is concave on $[0,\infty)$
with $h(0)=0$; a concave function lies above its chord on $[0,1]$, so
$h(z)\ge h(1)\,z=(2^s-1)z$ for $z\in[0,1]$.  With $z=y^2$ this gives
$\psi_{\lambda,s}(\xi)\ge(2^s-1)\lambda^{2s}y^2=(2^s-1)\lambda^{2s-2}|\xi|^2$.

*Case $y\ge 1$.*  Write $w:=y^{-2}\in(0,1]$ and
$$F(w):=(1+w)^s-w^s,\qquad F'(w)=s\bigl[(1+w)^{s-1}-w^{s-1}\bigr]<0
\quad(0<w\le1),$$
because $s-1<0$ and $1+w>w$.  Hence $F$ is decreasing on $(0,1]$ and
$F(w)\ge F(1)=2^s-1$.  Since
$\frac{(1+y^2)^s-1}{y^{2s}}=(1+y^{-2})^s-y^{-2s}=F(w)$, this gives
$\psi_{\lambda,s}(\xi)=\lambda^{2s}\bigl[(1+y^2)^s-1\bigr]
\ge(2^s-1)\lambda^{2s}y^{2s}=(2^s-1)|\xi|^{2s}$. $\square$

### Lemma 2 (uniform $L^\infty$ bound for the tempered kernel)

Let $0<s<1$, $\lambda>0$, $t>0$ and $A_{d,s},B_{d,s},C_{d,s}$ as in (0.4),(0.6).
Then
$$\|p_{\lambda,t}\|_\infty\ \le\ A_{d,s}\,\lambda^{d(1-s)}\,t^{-d/2}
\ +\ B_{d,s}\,t^{-d/(2s)}, \tag{2.2}$$
and consequently, for $t\ge1$,
$$\|p_{\lambda,t}\|_\infty\le\bigl(A_{d,s}\lambda^{d(1-s)}+B_{d,s}\bigr)t^{-d/2},
\qquad\text{in particular}\qquad
\|p_{1,t}\|_\infty\le C_{d,s}\,t^{-d/2}. \tag{2.3}$$
(Only the case $\lambda=1$ of (2.3) is used below; the general case is
recorded because it is immediate from (2.2) and $t^{-d/(2s)}\le t^{-d/2}$
for $t\ge1$, $d/(2s)>d/2$.)

**Proof.**  By Fourier inversion, Lemma 1 and monotonicity of the
exponential,
$$(2\pi)^d\|p_{\lambda,t}\|_\infty\le\int_{\mathbb R^d}e^{-t\psi_{\lambda,s}(\xi)}\,d\xi
\le\int_{|\xi|\le\lambda}e^{-tc_s\lambda^{2s-2}|\xi|^2}d\xi
+\int_{|\xi|\ge\lambda}e^{-tc_s|\xi|^{2s}}d\xi .$$
The first integral is at most
$\int_{\mathbb R^d}e^{-tc_s\lambda^{2s-2}|\xi|^2}d\xi
=\pi^{d/2}(tc_s\lambda^{2s-2})^{-d/2}$, whose product with $(2\pi)^{-d}$ is
$A_{d,s}\lambda^{d(1-s)}t^{-d/2}$.  For the second integral we use polar
coordinates and $z=c_s t\,r^{2s}$:
$$\int_{\mathbb R^d}e^{-tc_s|\xi|^{2s}}d\xi
=|\mathbb S^{d-1}|\int_0^\infty e^{-c_s t r^{2s}}r^{d-1}dr
=\frac{|\mathbb S^{d-1}|}{2s}\,(c_s t)^{-d/(2s)}\,\Gamma\!\Bigl(\frac{d}{2s}\Bigr),$$
with $|\mathbb S^{d-1}|=2\pi^{d/2}/\Gamma(d/2)$; multiplying by $(2\pi)^{-d}$
gives $B_{d,s}t^{-d/(2s)}$.  This is (2.2).  For $t\ge1$, $t^{-d/(2s)}\le
t^{-d/2}$ because $1/s>1$; also $t^{-d/2}\le 2^{d/2}(1+t)^{-d/2}$ and
$\lambda^{d(1-s)}\le(1+\lambda)^d$. $\square$

**Remark 2.1.**  Lemma 2 gives the large-time (diffusive) decay
$\|p_{\lambda,t}\|_\infty\asymp t^{-d/2}$, in contrast with
$\|p_{0,t}\|_\infty\le \bigl(|\mathbb S^{d-1}|/((2\pi)^d 2s)\bigr)
\Gamma(\frac d{2s})\,t^{-d/(2s)}$ for the untempered kernel.  This change of
exponent is the source of the shift of the Fujita threshold proved below.
It is consistent with the archived sharp tail (Theorem 4.2 there,
$p_{\lambda,t}(x)\sim C_{d,s}(\lambda,t)e^{-\lambda|x|}|x|^{-(d+1)/2-s}$)
and with the archived second moment
$\int|x|^2p_{\lambda,t}=2dst\,\lambda^{2s-2}$ (Theorem 5.1 there).

---

## 3. Proof of Theorem A (blow-up)

Fix $0<T\le\infty$ and let $u$ be a mild solution on $[0,T)$.  Put
$$\Psi_T(t):=\bigl\langle u(t),\,p_{1,T+1-t}\bigr\rangle
=\int_{\mathbb R^d}u(t,x)\,p_{1,T+1-t}(x)\,dx,\qquad 0<t<T,$$
where $\langle f,g\rangle=\int fg$ (we take $\lambda=1$ first; §4.3 gives
general $\lambda$).

### Step 0 (well-definedness and the integral identity)

For $t\in(0,T)$ we have $p_{1,T+1-t}\in L^1\cap L^\infty$ (by (F2)) and
$u(t)\in L^1\cap L^\infty$, so $\Psi_T(t)\in[0,\infty)$ is well defined.
Define for all $t\in[0,T)$
$$G(t):=\langle u_0,p_{1,T+1}\rangle+\int_0^t A(\tau)\,d\tau,\qquad
A(\tau):=\bigl\langle u(\tau)^p,\,p_{1,T+1-\tau}\bigr\rangle .$$
For $\tau\in(0,T)$ we have $T+1-\tau\ge1$, so (2.2) gives
$\|p_{1,T+1-\tau}\|_\infty\le A_{d,s}+B_{d,s}=C_{d,s}<\infty$; since also
$\|u(\tau)^p\|_1=\|u(\tau)\|_p^p\le\|u(\tau)\|_\infty^{p-1}\|u(\tau)\|_1$
is locally bounded, $A$ is finite a.e., measurable and nonnegative, hence
$A\in L^1_{\mathrm{loc}}$ and $G$ is absolutely continuous and
nondecreasing with $G'=A$ a.e.

We claim
$$\Psi_T(t)=G(t)\qquad\text{for a.e. }t\in(0,T). \tag{3.1}$$
Indeed, by (0.2) and the linearity of the pairing it suffices to check the
identity at a.e.\ $t$ (at which (0.2) holds).  First,
$$\bigl\langle p_{1,t}*u_0,\ p_{1,T+1-t}\bigr\rangle
=\bigl\langle u_0,\ p_{1,t}*p_{1,T+1-t}\bigr\rangle
=\bigl\langle u_0,p_{1,T+1}\bigr\rangle,$$
using the symmetry $p_{1,t}(x-y)=p_{1,t}(y-x)$ and Tonelli (all factors are
nonnegative), and the semigroup identity.  Second, by Fubini--Tonelli
(applied to the nonnegative function
$p_{1,t-\tau}(x,y)\,u(\tau,y)^p\,p_{1,T+1-t}(x)$), using symmetry again and
the semigroup identity $p_{1,t-\tau}*p_{1,T+1-t}=p_{1,T+1-\tau}$,
$$\Bigl\langle\int_0^t p_{1,t-\tau}*u(\tau)^p\,d\tau,\ p_{1,T+1-t}\Bigr\rangle
=\int_0^t\bigl\langle u(\tau)^p,\ p_{1,t-\tau}*p_{1,T+1-t}\bigr\rangle\,d\tau
=\int_0^t A(\tau)\,d\tau .$$
This proves (3.1).

### Step 1 (Jensen)

Since $p_{1,T+1-\tau}$ is a probability density by (F2) and $p>1$ is convex,
(1.1) gives, for a.e.\ $\tau$,
$$A(\tau)=\int u(\tau)^p\,p_{1,T+1-\tau}\ \ge\
\Bigl(\int u(\tau)\,p_{1,T+1-\tau}\Bigr)^p=\Psi_T(\tau)^p=G(\tau)^p .$$
Hence $G$ is absolutely continuous on $[0,T]$, nondecreasing, with
$G'\ge G^p$ a.e.\ on $(0,T)$.

### Step 2 (differential inequality)

By (F2) $p_{1,T+1}>0$ everywhere on $\mathbb R^d$, and $u_0\ge0$,
$u_0\not\equiv0$, so
$$G(0)=\langle u_0,p_{1,T+1}\rangle>0 .$$
Since $G$ is absolutely continuous, positive and nondecreasing, so is
$G^{1-p}$, with derivative $(1-p)G^{-p}G'\le (1-p)$ a.e.\ on $(0,T)$.
Fix any $t\in(0,T)$ and integrate over $[0,t]$.  As $G(s)\ge G(0)>0$,
$$G(t)^{1-p}-G(0)^{1-p}\le (1-p)t
\quad\Longrightarrow\quad
G(0)^{1-p}\ \ge\ (p-1)t+G(t)^{1-p}\ \ge\ (p-1)t.$$
Letting $t\uparrow T$ gives
$$G(0)^{1-p}\ \ge\ (p-1)T. \tag{3.2}$$

### Step 3 (size of $G(0)$)

By (2.3) and $T+1\ge1$,
$$G(0)=\langle u_0,p_{1,T+1}\rangle\le\|u_0\|_1\,\|p_{1,T+1}\|_\infty
\le C_{d,s}\,\|u_0\|_1\,(T+1)^{-d/2}=K(T+1)^{-d/2},$$
with $K:=C_{d,s}\|u_0\|_1$.  Since $1-p<0$, (3.2) yields
$$(p-1)T\le G(0)^{1-p}\le\bigl[K(T+1)^{-d/2}\bigr]^{1-p}
=K^{1-p}(T+1)^{\frac{d(p-1)}{2}}=K^{1-p}(T+1)^{\theta},$$
which is (0.3).

### Step 4 (explicit time bound)

The function $f(T):=(p-1)T(T+1)^{-\theta}$ is strictly increasing on
$[0,\infty)$ (indeed $f'(T)=(p-1)(T+1)^{-\theta-1}\,[1+(1-\theta)T]>0$ for
$0<\theta<1$).  For $T\ge1$ we have $(T+1)^\theta\le(2T)^\theta$, hence
$f(T)\ge(p-1)2^{-\theta}T^{1-\theta}$.  Therefore (0.3) forces
$$(p-1)2^{-\theta}T^{1-\theta}\le K^{1-p},\qquad\text{i.e.}\qquad
T\le\Bigl(\frac{2^{\theta}K^{1-p}}{p-1}\Bigr)^{\frac1{1-\theta}} .$$
Together with $T\le1$ in the remaining case this gives $T\le T_*(u_0)$ as
defined in (0.5), hence $T<\infty$.  This proves Theorem A for $\lambda=1$;
Corollary C(i) is proved in §4.3. $\square$

---

## 4. Proof of Theorem B (global existence)

Again $\lambda=1$ first.  Fix $p>1+2/d$, so $\theta=\frac{d(p-1)}{2}>1$,
$\frac{dp}{2}-1>0$.  Let $u_0\in L^1\cap L^\infty$, $u_0\ge0$ and put
$M:=\|u_0\|_1$, $N:=\|u_0\|_\infty$,
$$a:=3\cdot2^{d/2}(N+C M)\quad(C=C_{d,s}=A+B).$$
Assume $a\le a_0$ with $a_0$ from (0.8).  Define
$$\mathcal X_a:=\Bigl\{u:[0,\infty)\to L^1\cap L^\infty\ \text{measurable},\ u\ge0,\
\|u(t)\|_1\le 2M,\ \|u(t)\|_\infty\le a(1+t)^{-d/2}\ \ \forall t\ge0\Bigr\},$$
and the nonlinear map
$$\mathcal T(u)(t):=p_{1,t}*u_0+\int_0^t p_{1,t-s}*\bigl(u(s)^p\bigr)\,ds .$$

### Step 1 ($\mathcal T$ maps $\mathcal X_a$ into itself)

Fix $u\in\mathcal X_a$ and $t\ge0$.

*(a) $L^1$ bound.*  Using $\|p_{1,t-s}*f\|_1\le\|f\|_1$, Hölder and
$\int_0^\infty(1+s)^{-\theta}ds=(\theta-1)^{-1}$,
$$\|\mathcal T(u)(t)\|_1\le M+\int_0^t\|u(s)\|_\infty^{p-1}\|u(s)\|_1\,ds
\le M+2M\,a^{p-1}\int_0^\infty(1+s)^{-\theta}ds
\le M+\frac{2Ma^{p-1}}{\theta-1}\le 2M,$$
because $a^{p-1}\le a_0^{p-1}\le\frac{\theta-1}{2}$ by (0.8).

*(b) $L^\infty$ bound.*  Write $\mathcal T(u)(t)=p_{1,t}*u_0+I_1(t)+I_2(t)$
with $I_1(t)=\int_0^{t/2}\cdots$, $I_2(t)=\int_{t/2}^t\cdots$.

*Initial term.*  For $t\le1$, $\|p_{1,t}*u_0\|_\infty\le\|u_0\|_\infty=N$
by (F2) and $N\le 2^{d/2}N(1+t)^{-d/2}$.  For $t\ge1$, (2.3) gives
$\|p_{1,t}*u_0\|_\infty\le C M t^{-d/2}\le 2^{d/2}CM(1+t)^{-d/2}$.
Hence
$$\|p_{1,t}*u_0\|_\infty\le 2^{d/2}(N+CM)(1+t)^{-d/2}=\frac a3(1+t)^{-d/2}. \tag{4.1}$$

*Term $I_2$ ($s\in[t/2,t]$).*  By the $L^\infty$ contraction (F2) and the
ansatz,
$$I_2(t)\le\int_{t/2}^t\|u(s)\|_\infty^p\,ds
\le a^p\frac t2\Bigl(1+\frac t2\Bigr)^{-dp/2}.$$
Since $1+\frac t2\ge\frac{1+t}{2}$ we have $(1+\frac t2)^{-dp/2}
\le 2^{dp/2}(1+t)^{-dp/2}$, and $t\le 1+t$; using $dp/2=\frac d2+\theta$
and $1-\frac{dp}{2}\le-\frac d2$ (equivalent to $\theta\ge1$) we obtain
$$I_2(t)\le 2^{dp/2-1}a^p(1+t)^{1-dp/2}\le 2^{d/2+\theta-1}a^p(1+t)^{-d/2}
\le\frac a3(1+t)^{-d/2}, \tag{4.2}$$
because $a^{p-1}\le a_0^{p-1}\le 2^{\,1-d/2-\theta}/3$.

*Term $I_1$ ($s\in[0,t/2]$).*  Here $t-s\ge t/2$.  We have two bounds.

(i) Using the $L^\infty$ contraction: $\|p_{1,t-s}*u(s)^p\|_\infty\le
\|u(s)\|_\infty^p$, hence
$$I_1(t)\le a^p\int_0^{t/2}(1+s)^{-dp/2}ds\le \frac{a^p}{\frac{dp}{2}-1}. \tag{4.3a}$$

(ii) Using (2.2) with $t-s\ge t/2$ and
$\|u(s)^p\|_1=\|u(s)\|_p^p\le\|u(s)\|_\infty^{p-1}\|u(s)\|_1\le Ma^{p-1}(1+s)^{-\theta}$:
$$I_1(t)\le\Bigl[A\Bigl(\frac t2\Bigr)^{-d/2}+B\Bigl(\frac t2\Bigr)^{-d/(2s)}\Bigr]
\frac{2Ma^{p-1}}{\theta-1}. \tag{4.3b}$$

For $0\le t\le1$, (4.3a) and $(1+t)^{-d/2}\ge2^{-d/2}$ give, by (0.8),
$I_1(t)\le a^p/(\frac{dp}{2}-1)\le \frac a3\,2^{-d/2}\le \frac a3(1+t)^{-d/2}$.
For $t\ge1$, (4.3b) and $t^{-d/(2s)}\le t^{-d/2}$,
$t^{-d/2}\le2^{d/2}(1+t)^{-d/2}$ give
$$I_1(t)\le 2^{d/2}\bigl[A2^{d/2}+B2^{d/(2s)}\bigr]\frac{2Ma^{p-1}}{\theta-1}(1+t)^{-d/2}
=\frac{D_{d,s}\,Ma^{p-1}}{\theta-1}(1+t)^{-d/2}
\le \frac a3(1+t)^{-d/2},$$
where in the last step we used $M a^{p-2}\le a^{p-1}/(3\cdot2^{d/2}C)$
(which follows from $M\le a/(3\cdot2^{d/2}C)$) together with the fourth
condition in (0.8), $a^{p-1}\le(\theta-1)2^{d/2}C/D_{d,s}$: indeed
$$\frac{D_{d,s}\,Ma^{p-1}}{\theta-1}
=(M a^{p-2})\,a\,\frac{D_{d,s}}{\theta-1}
\le \frac{a^{p-1}}{3\cdot2^{d/2}C}\,a\,\frac{D_{d,s}}{\theta-1}
\le \frac{a}{3}.$$
Thus in both cases
$I_1(t)\le\frac a3(1+t)^{-d/2}$.  Adding this, (4.1) and (4.2):
$$\|\mathcal T(u)(t)\|_\infty\le a(1+t)^{-d/2}. \tag{4.4}$$
(At $t=0$: $\mathcal T(u)(0)=u_0$, $\|\mathcal T(u)(0)\|_1=M\le 2M$ and
$\|\mathcal T(u)(0)\|_\infty=N\le a$.)  This proves
$\mathcal T(\mathcal X_a)\subset\mathcal X_a$.

### Step 2 (monotone iteration and conclusion)

Define $u^{(0)}(t):=0$ and $u^{(n+1)}:=\mathcal T(u^{(n)})$.  By (F2)
($p_{1,t}*f\ge0$ for $f\ge0$ and $r\mapsto r^p$ is increasing on
$[0,\infty)$), $\mathcal T$ is monotone: $u\le v$ pointwise implies
$\mathcal T(u)\le\mathcal T(v)$.  Hence $0=u^{(0)}\le u^{(1)}\le\cdots$,
and by Step 1 all $u^{(n)}\in\mathcal X_a$.  Therefore
$$u(t):=\lim_{n\to\infty}\uparrow u^{(n)}(t)$$
exists pointwise a.e., satisfies (0.10) (by monotone convergence and the
uniform bounds) and, again by monotone convergence applied to
$(u^{(n)})^p\uparrow u^p$ and $p_{1,t-s}\ge0$,
$$u(t)=p_{1,t}*u_0+\int_0^t p_{1,t-s}*u(s)^p\,ds\qquad\text{for a.e. }t>0.$$
Thus $u$ is a global mild solution in the sense of Definition 0.1.  This
proves Theorem B for $\lambda=1$.


### 4.2' Numerical values of the explicit constants (illustration)

For the reader's convenience we record the constants of Theorem B for a few
parameter choices (computed by `verify.py`, check 5):

| $d$ | $s$ | $p$ | $c_s$ | $A_{d,s}$ | $B_{d,s}$ | $C_{d,s}$ | $a_0$ | $\varepsilon:=\frac{a_0}{3\cdot 2^{d/2}}$ |
|---|---|---|---|---|---|---|---|---|
| $1$ | $1/2$ | $4$ | $0.41421$ | $0.43831$ | $0.76847$ | $1.2068$ | $0.5191$ | $0.12235$ |
| $2$ | $1/2$ | $5/2$ | $0.41421$ | $0.19212$ | $0.92762$ | $1.1197$ | $0.16719$ | $0.027866$ |
| $2$ | $1/2$ | $5$ | $0.41421$ | $0.19212$ | $0.92762$ | $1.1197$ | $0.37992$ | $0.06332$ |
| $3$ | $7/10$ | $2$ | $0.6245$ | $0.045486$ | $0.10609$ | $0.15158$ | $0.063454$ | $0.0074782$ |
| $1$ | $3/10$ | $16/5$ | $0.23114$ | $0.58675$ | $5.5012$ | $6.088$ | $0.15539$ | $0.036625$ |

For each row, (0.9) holds (hence Theorem B applies) for every nonnegative
$u_0\in L^1\cap L^\infty$ with
$\|u_0\|_\infty+C_{d,s}\|u_0\|_1\le\varepsilon$.  Note that $B_{d,s}$ (and
hence the size of the certified ball) deteriorates as $s\downarrow0$; this
is an artefact of the (non-optimal) bound (2.2), not of the threshold.

### 4.3 General $\lambda>0$ (Corollary C)

Let $\lambda>0$ and put $A_\lambda:=\lambda^{2s/(p-1)}$, and
$(S_\lambda f)(x):=f(x/\lambda)$.  By (F3),
$p_{\lambda,t}(x)=\lambda^dp_{1,\lambda^{2s}t}(\lambda x)$; in Fourier
variables this says that the multipliers satisfy
$$\lambda^d\int e^{-ix\cdot\xi}p_{1,\lambda^{2s}t}(\lambda x)\,dx
=\hat p_{1,\lambda^{2s}t}(\xi/\lambda)=e^{-\lambda^{2s}t\,\psi_{1,s}(\xi/\lambda)},$$
and $\psi_{1,s}(\xi/\lambda)=\lambda^{-2s}\psi_{\lambda,s}(\xi)$, which
reproduces $\hat p_{\lambda,t}(\xi)=e^{-t\psi_{\lambda,s}(\xi)}$.  Equivalently
the semigroups are intertwined,
$$e^{-tL_{\lambda,s}}=S_\lambda^{-1}\,e^{-\lambda^{2s}tL_{1,s}}\,S_\lambda,$$
i.e.\ $(e^{-tL_{\lambda,s}}f)(x)
=\bigl(e^{-\lambda^{2s}tL_{1,s}}(f\circ S_\lambda^{-1})\bigr)(x/\lambda)$.
Consequently, for $u(t,x):=A_\lambda\,v(\lambda^{2s}t,\lambda x)$,
$$\partial_tu+L_{\lambda,s}u
=A_\lambda\lambda^{2s}S_\lambda^{-1}\bigl(\partial_\tau v+L_{1,s}v\bigr),
\qquad u(t,\cdot)^p=A_\lambda^{p}\bigl(v(\lambda^{2s}t,\lambda\cdot)\bigr)^p,$$
so $u$ solves (0.1) for $L_{\lambda,s}$ with datum $u_0$ if and only if $v$
solves (0.1) for $L_{1,s}$ with datum
$$v_0(y)=\lambda^{-\frac{2s}{p-1}}\,u_0(y/\lambda),
\qquad \|v_0\|_1=\lambda^{\,d-\frac{2s}{p-1}}\|u_0\|_1,\quad
\|v_0\|_\infty=\lambda^{-\frac{2s}{p-1}}\|u_0\|_\infty, \tag{4.5}$$
because $A_\lambda\lambda^{2s}=A_\lambda^{p}$.
Now apply the $\lambda=1$ results to $v$:

* If $1<p<1+2/d$ and $u$ is a mild solution on $[0,T)$, then $v$ is a mild
  solution of the $\lambda=1$ problem on $[0,\lambda^{2s}T)$.  Theorem A gives
  $\lambda^{2s}T\le T_*(v_0)$, i.e.\ (0.11).
* If $p>1+2/d$ and (0.12) holds, then $\|v_0\|_\infty+C_{d,s}\|v_0\|_1\le
  a_0\,3^{-1}2^{-d/2}$, so Theorem B gives the global mild solution $v$ of the
  $\lambda=1$ problem, and $u(t,x)=A_\lambda v(\lambda^{2s}t,\lambda x)$ is
  the required global mild solution of (0.1) for $L_{\lambda,s}$. $\square$

---

## 5. Sharpness, the endpoint, and the $\lambda=0$ limit

### 5.1 Consistency at $s=1$

At $s=1$ one has $\psi_{\lambda,1}(\xi)=(\lambda^2+|\xi|^2)-\lambda^2=|\xi|^2$
for every $\lambda>0$; so $L_{\lambda,1}=-\Delta$ and $p_{\lambda,t}$ is the
classical Gaussian heat kernel, $\|p_{\lambda,t}\|_\infty=(4\pi t)^{-d/2}$.
Our constants degenerate correspondingly: $c_1=2^1-1=1$ and
$A_{d,1}=(4\pi)^{-d/2}$ is the sharp Gaussian constant.  Theorems A and B
then reduce to the classical Fujita dichotomy for $\partial_t u-\Delta u=u^p$
on $\mathbb R^d$ with threshold $1+2/d$, with explicit constants.  (This is
a consistency check, not a new claim.)

### 5.2 The untempered limit $\lambda=0$: discontinuity of $p_c(\lambda)$

Consider $\lambda=0$, i.e.\ $\widehat{L_{0,s}u}=|\xi|^{2s}\hat u$ and
$\widehat{p_{0,t}}(\xi)=e^{-t|\xi|^{2s}}$.  By (F2) (with $\lambda=0$, where
the mixture formula reads $p_{0,t}=\int_0^\infty g_u\,q_t(u)\,du$) and (F3),
$p_{0,t}$ is a positive probability density, $p_{0,t}(-x)=p_{0,t}(x)$,
$p_{0,t}*p_{0,\tau}=p_{0,t+\tau}$, and
$$\|p_{0,t}\|_\infty\le\frac{|\mathbb S^{d-1}|}{(2\pi)^d\,2s}\,
\Gamma\!\Bigl(\frac{d}{2s}\Bigr)\,t^{-d/(2s)} . \tag{5.1}$$
The proofs of §§3--4 go through verbatim with $d/2$ replaced by $d/(2s)$
(Lemma 1 is replaced by the identity $\psi_{0,s}(\xi)=|\xi|^{2s}$, and the
$L^1\to L^\infty$ bound by (5.1)):

* if $1<p<1+2s/d$, then $\theta_0:=\frac{d(p-1)}{2s}\in(0,1)$ and (3.2)
  with $G(0)\le \|u_0\|_1\|p_{0,T+1}\|_\infty$ gives
  $(p-1)T(T+1)^{-\theta_0}\le\bigl[\|u_0\|_1\|p_{0,1}\|_\infty\bigr]^{1-p}$,
  hence blow-up and $T<\infty$;
* if $p>1+2s/d$ then $\theta_0>1$, and the monotone iteration of §4 with
  the ansatz $\|u(t)\|_\infty\le a(1+t)^{-d/(2s)}$ gives global existence
  from small data (all exponents match: $\int_0^\infty(1+s)^{-\theta_0}ds
  =(\theta_0-1)^{-1}$ and $1-\frac{dp}{2s}\le-\frac d{2s}\iff\theta_0\ge1$).

Hence the untempered Fujita exponent is $p_c(0)=1+2s/d$ (a classical result,
not claimed as new).  For every $0<s<1$, $1+2s/d<1+2/d=p_c(\lambda)$,
$\lambda>0$; so $p_c$ is discontinuous at $\lambda=0$, and for
$1+2s/d<p<1+2/d$ the tempered equation blows up for every nontrivial
nonnegative datum while the untempered one has global small solutions.

### 5.3 The endpoint $p=1+2/d$

At $p=p_c=1+2/d$ we have $\theta=1$ and $p-1=2/d$, so
$\frac d2=\frac1{p-1}$.  Inequality (0.3) then reads
$(p-1)T(T+1)^{-1}\le K^{1-p}$; as $T\to\infty$ the left side tends to $p-1$.
Consequently, if
$$K^{1-p}<p-1\qquad\Longleftrightarrow\qquad \|u_0\|_1>(p-1)^{-\frac1{p-1}}\,C_{d,s}^{-1}, \tag{5.2}$$
then (0.3) fails for all sufficiently large $T$, so no global mild solution
exists.  For small $\|u_0\|_1$ at $p=p_c$ our two arguments give neither
blow-up nor existence; the endpoint is left open (see §7).

---

## 6. Deterministic verification

`verify.py` (Python, sympy/mpmath, deterministic: fixed grids and fixed
precision, no randomness; 38 checks) reruns all checks and prints a line per
check; its saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.  The checks
are corroborative only; the proof is §§2--4.  Summary of what is checked:

1. **Lemma 1**: the two case inequalities on a fixed grid of
   $s\in\{\frac1{10},\frac13,\frac12,\frac23,\frac9{10}\}$,
   $\lambda\in\{\frac14,1,3,20\}$, $y=|\xi|/\lambda\in(0,8)$, and the exact
   equality at $|\xi|=\lambda$ (symbolic: $\psi=(2^s-1)\lambda^{2s}$);
   monotonicity of $F$; concavity chord bound.
2. **Lemma 2**: for $d=1$, $s=\frac12$, $\lambda=1$ we have the archived
   closed form $p_{1,t}(x)=\frac{e^{t}\,t}{\pi\sqrt{x^2+t^2}}
   K_1(\sqrt{x^2+t^2})$ (Theorem 6.1 there).  We check
   $\int_{\mathbb R}p_{1,t}=1$, $p_{1,t}>0$, the upper bound (2.2), the
   large-$t$ decay exponent $-\frac d2=-\frac12$ (log--log fit), and, for
   the untempered kernel $p_{0,t}(x)=\frac{t}{\pi(x^2+t^2)}$
   (Corollary 4.4 there), the exponent $-\frac{d}{2s}=-1$.  We also check
   numerically the scaling (F3) between $p_{\lambda,t}$ and $p_{1,\lambda^{2s}t}$.
3. **Archived tilt formula** (F4) at $s=\frac12$: normalization
   $\int\mu_{\lambda,t}=1$ and the moment identities
   $E[S_t]=s\lambda^{2s-2}t$, $\operatorname{Var}(S_t)=s(1-s)\lambda^{2s-4}t$
   (consistent with the archived second moment $\int|x|^2p_{\lambda,t}
   =2dst\lambda^{2s-2}$).
4. **Theorem A chain**: symbolic verification of the exponent identities
   ($(1-p)(-d/2)=\theta$, $1-dp/2=-d/2-(\theta-1)$), of the implication
   $G(0)^{1-p}\ge(p-1)T$ together with $G(0)\le K(T+1)^{-d/2}$ giving (0.3),
   strict monotonicity of $f(T)=(p-1)T(T+1)^{-\theta}$, and numerical
   verification that $T_*(u_0)$ in (0.5) is a valid upper bound; numerical
   integration of the scalar comparison ODE $w'=w^p$,
   $w(0)=G(0)$, whose blow-up time is $(p-1)^{-1}G(0)^{1-p}\le T$.
5. **Theorem B constants**: for a table of $(d,s,p)$ with $p>1+2/d$, the
   exact constants $A_{d,s},B_{d,s},C_{d,s},D_{d,s},a_0$ are computed and it
   is checked that $a_0>0$, that $a=a_0$ satisfies all four conditions in
   (0.8), and that the derived bounds (4.1), (4.2), (4.3a), (4.3b) hold on a
   fixed grid of $t$.
6. **Threshold arithmetic**: for $d=1$, $s=\frac12$ the two exponents are
   $1+2s/d=2$ and $1+2/d=3$; for $p=\frac52$ we are strictly between them,
   so the tempered equation blows up for all nonzero data while the
   untempered threshold is exceeded; consistency at $s=1$ ($p_c=3=1+2/d$,
   $c_1=1$, $A_{d,1}=(4\pi)^{-d/2}$).

---

## 7. Scope, limitations, and what is not claimed

* **Archived inputs.**  (F1)--(F4) and the closed forms of Theorem 6.1 and
  Corollary 4.4 of Part VI of `results/fractional_pde_findings.tex` are used
  as black boxes and are not claimed as new.  The present report does not
  re-prove any archived statement.
* **What is new.**  Lemma 1 (with the sharp constant $2^s-1$), Lemma 2, and
  Theorems A, B, Corollary C: the sharp threshold $p_c=1+2/d$ for the
  semilinear Bessel-tempered equation (0.1), with explicit constants and the
  explicit existence-time bound (0.5).
* **Not claimed.**
  * No statement at the endpoint $p=1+2/d$ for small data (only the
    conditional blow-up criterion (5.2)).  No statement about
    $p=1$, critical/weighted nonlinearities, gradient terms, systems,
    sign-changing nonlinearities, or non-power nonlinearities.
  * No regularity theory, no uniqueness of mild solutions, no
    comparison/ordering statements for the nonlinear equation, no
    classification of blow-up profiles or blow-up rates.
  * **The Caputo time-fractional interaction is not treated.**  Open
    Point 5 of Part VI also mentions "the interaction with Caputo
    time-fractional derivatives"; this report does not address
    ${}^C D_{0+}^{\alpha}u+L_{\lambda,s}u=u^p$.  Heuristically (not proved
    here) tempering should again replace the untempered exponent
    $1+2s\alpha/d$ by $1+2\alpha/d$; we make **no claim**.
  * We do not treat the restricted (integral) tempered operator on a
    bounded domain, boundary-value problems, or the spectral tempered
    operator $B_{\lambda,s}$ on $(0,\pi)$ of Theorem 7.1 there.
  * The constants in Theorem B are explicit but not optimal; in particular
    $a_0\to0$ as $s\downarrow0$ (through $B_{d,s}$), and no sharpness of
    $\varepsilon$ is claimed.  Theorem A's time bound (0.5) is not claimed
    to be sharp.
  * The blow-up theorem is stated for mild solutions (Definition 0.1);
    we do not claim non-existence for arbitrary weak/distributional
    solutions outside this class.
  * No literature-priority claim is made.  The classical Fujita exponent
    $1+2/d$ (for the heat equation) and $1+2s/d$ (for the fractional heat
    equation) are used only as consistency checks in §5.
* **Hypotheses.**  $d\ge1$, $0<s<1$, $\lambda>0$, $p>1$; data
  $u_0\in L^1\cap L^\infty$, $u_0\ge0$, with $u_0\not\equiv0$ in Theorem A
  and (0.9)/(0.12) in Theorem B.

---

## 8. Provenance

* `results/fractional_pde_findings.tex`, Part VI (member `m2`, swarm
  `smy3j7b6h`): definitions of $L_{\lambda,s},\psi_{\lambda,s},p_{\lambda,t}$;
  Lemma 2.1 (Bernstein); Lemma 2.2 (tilt); Theorem 2.3 (Gaussian mixture,
  positivity, scaling (2.7)); Theorem 4.2 (exponential tail); Theorem 5.1
  (moments); Theorem 6.1 (closed form at $s=1/2$, $d=1$); Corollary 4.4;
  Theorem 7.1; **Open Point 5** (target).
* The accepted follow-up volumes (ii--vi) contain no result on nonlinear
  tempered equations; in particular Part VI Open Point 5 was still open.
* Everything else (Lemmas 1--2, Theorems A--B, Corollary C, remarks) is new
  material of this report.
