# Distributed-order proper-time kinetic relaxation: exact spectral clock, endpoint asymptotics, and a conservation no-go theorem

**Member:** m7, swarm `smy587bzq`
**Direction:** d5 (Part VI, fractional kinetic theory)
**Status:** self-contained report; results below are proved here unless explicitly attributed to archived inputs. No literature-priority claim is made.

## Abstract

In the accepted Part VI report, proper-time Caputo relaxation of order $0<\alpha<1$ along future mass-shell characteristics has the explicit response $E_\alpha(-(s/\tau_c)^\alpha)$ and fails to conserve the particle current and stress-energy for every nonnegative excess perturbation. The archived open list (item 8, distributed-order clocks) asks how a distributed-order proper-time clock behaves and what its conservation defect is. This report settles the distributed-order case for finite positive mixtures of fractional orders.

For a nonzero finite positive Borel measure $\mu$ supported in a compact subset of $(0,1)$ and a time scale $\tau>0$, define the distributed-order Caputo operator
$$
{}^{C}\mathbb D_{\mu,\tau}h(s):=\int_{(0,1)}\tau^\alpha\,{}^{C}D_s^\alpha h(s)\,\mu(d\alpha)
$$
along each free timelike mass-shell characteristic. The main results are:

1. **Exact spectral clock.** The response $Q_\mu(z)$ solving ${}^{C}\mathbb D_{\mu,\tau}h+h=0$, $h(0)=h_0$, is $Q_\mu(s/\tau)h_0$ with
   $$
   Q_\mu(z)=\int_0^\infty e^{-zr}K_\mu(r)\,dr,\qquad
   K_\mu(r)=\frac{B_\mu(r)}{\pi r\bigl((1+A_\mu(r))^2+B_\mu(r)^2\bigr)} ,
   $$
   where
   $$
   A_\mu(r)=\int r^\alpha\cos(\pi\alpha)\,\mu(d\alpha),\qquad
   B_\mu(r)=\int r^\alpha\sin(\pi\alpha)\,\mu(d\alpha).
   $$
   The density $K_\mu$ is continuous and strictly positive on $(0,\infty)$ with $\int_0^\infty K_\mu(r)\,dr=1$; hence $Q_\mu$ is completely monotone, $0<Q_\mu\le1$, strictly decreasing, $Q_\mu(0)=1$, and $Q_\mu(z)\to0$ as $z\to\infty$. In particular the distributed-order solution preserves nonnegativity as a convex combination of initial data and equilibrium.

2. **Endpoint asymptotics with explicit constants.** For an atomic mixture $\mu=\sum_{j=1}^N w_j\delta_{\alpha_j}$, $0<\alpha_1<\cdots<\alpha_N<1$, $w_j>0$,
   $$
   Q_\mu(z)=\frac{w_1}{\Gamma(1-\alpha_1)}\,z^{-\alpha_1}\bigl(1+o(1)\bigr)
   \quad(z\to\infty),
   \qquad
   1-Q_\mu(z)=\frac{z^{\alpha_N}}{w_N\Gamma(1+\alpha_N)}\bigl(1+o(1)\bigr)
   \quad(z\downarrow0).
   $$
   Thus the large-time tail exponent is the *smallest* order in the mixture and its coefficient is the *mass* at that order, while the short-time cusp is governed by the *largest* order with coefficient inversely proportional to its mass. For the uniform continuous mixture on $[a,b]\subset(0,1)$ the tail acquires a logarithmic correction,
   $$
   Q_\mu(z)\sim \frac{z^{-a}}{(b-a)\Gamma(1-a)\log z}\quad(z\to\infty),
   $$
   showing that full support down to $a$ changes the pure power law into a power times $1/\log z$.

3. **Conservation no-go for distributed proper-time clocks.** For the relativistic kinetic equation on the mass shell with fixed equilibrium $f_{\rm eq}(p)$ and nonnegative initial excess $h_0=f_0-f_{\rm eq}\ge0$,
   $$
   \partial_\mu N^\mu(x)
   =\frac{m}{\tau}\int_{\mathcal H_m^+}
   Q_\mu'\!\left(\frac{s_{n,a}(x,p)}{\tau}\right)
   h_0(x_0(x,p),p)\,d\mu_m(p)<0,
   $$
   $$
   u_\nu\partial_\mu T^{\mu\nu}(x)
   =\frac{m}{\tau}\int_{\mathcal H_m^+}
   (u\!\cdot\! p)\,
   Q_\mu'\!\left(\frac{s_{n,a}(x,p)}{\tau}\right)
   h_0(x_0(x,p),p)\,d\mu_m(p)<0
   $$
   at events with $s_{n,a}(x,p)>0$, for every future timelike unit $u$, whenever the excess is nonzero on a positive-$d\mu_m$ set. Since $Q_\mu'(z)=-\int_0^\infty r e^{-zr}K_\mu(r)\,dr<0$, no nonzero nonnegative excess can conserve the current or the energy flux. The proof uses only strict decrease of the distributed response, so it covers every positive distributed-order mixture supported in $(0,1)$.

All constants and kernels are explicit and are verified deterministically in `verify.py`; the saved output is `verify_output.txt`.

---

## 1. Setting and definitions

We use the definitions of the archived Part VI report (`.ultramath/smy3daw2a/m7/report.md`, Sections 1 and 3), repeated here only as needed. Let $d\ge1$, $\eta_{\mu\nu}=\operatorname{diag}(+1,-1,\ldots,-1)$, and let
$$
\mathcal H_m^+=\{p\in\mathbb R^{1+d}:p^2=m^2,\ p^0>0\},\qquad
d\mu_m(p)=\frac{d^dp}{(2\pi)^d\,2p^0}.
$$
A future timelike unit vector is $n$ ($n^2=1$, $n^0>0$), and $\Sigma_{n,a}=\{x:n\cdot x=a\}$. For $x$ on the future side of $\Sigma_{n,a}$ and $p\in\mathcal H_m^+$, the backward characteristic meets the slice at
$$
x_0(x,p)=x-\frac{p\,(n\cdot x-a)}{n\cdot p},\qquad
s_{n,a}(x,p)=\frac{m(n\cdot x-a)}{n\cdot p}>0.
\tag{1.1}
$$
These are exactly equations (1.2)--(1.4) of the archived report. The material derivative is $D_s=p\cdot\partial/m$; along a characteristic $x(s)=x_0+(p/m)s$, one has $p^\mu\partial_\mu F=m\,\partial_s F$.

For $0<\alpha<1$, the Caputo derivative with lower terminal $0$ is
$$
{}^{C}D_s^\alpha h(s)=\frac{1}{\Gamma(1-\alpha)}\int_0^s(s-r)^{-\alpha}h'(r)\,dr .
\tag{1.2}
$$
Let $\mu$ be a nonzero finite positive Borel measure with $\operatorname{supp}\mu\subset[\alpha_-,\alpha_+]\subset(0,1)$, where $0<\alpha_-<\alpha_+<1$, and let $\tau>0$. Define
$$
{}^{C}\mathbb D_{\mu,\tau}h(s):=\int_{(0,1)}\tau^\alpha\,{}^{C}D_s^\alpha h(s)\,\mu(d\alpha).
\tag{1.3}
$$
The proper-time distributed-order kinetic relaxation equation for $h(s,p)=F(s,p)-f_{\rm eq}(p)$ is
$$
{}^{C}\mathbb D_{\mu,\tau}h(s,p)+h(s,p)=0,\qquad s>0,\qquad h(0,p)=h_0(p),
\tag{1.4}
$$
where $h_0(x_0,p)=f_0(x_0,p)-f_{\rm eq}(p)$ on the Cauchy slice, exactly as in the archived (PT-C) equation, with the single order replaced by the mixture (1.3). For $\mu=\delta_\alpha$ equation (1.4) is the archived equation with $\tau_c=\tau$.

For later use, write
$$
M_\mu(z):=\int_{(0,1)} z^\alpha\,\mu(d\alpha),
\tag{1.5}
$$
with the principal branch $z^\alpha=e^{\alpha\log z}$ on $\mathbb C\setminus(-\infty,0]$. On the upper side of the cut, $z=-r+i0$ with $r>0$, one has $(-r+i0)^\alpha=r^\alpha e^{i\pi\alpha}$. We write
$$
A_\mu(r):=\int r^\alpha\cos(\pi\alpha)\,\mu(d\alpha),\qquad
B_\mu(r):=\int r^\alpha\sin(\pi\alpha)\,\mu(d\alpha)
\qquad(r>0).
\tag{1.6}
$$
Since $\sin(\pi\alpha)>0$ on $(0,1)$ and $\mu\ne0$, $B_\mu(r)>0$ for every $r>0$.

The memory kernel of the distributed Caputo derivative (1.2)--(1.3) is
$$
k_\mu(s):=\int_{(0,1)}\tau^\alpha\frac{s^{-\alpha}}{\Gamma(1-\alpha)}\,\mu(d\alpha),
\qquad s>0,
\tag{1.7}
$$
so that ${}^{C}\mathbb D_{\mu,\tau}h=k_\mu*h'$ whenever $h\in AC_{\rm loc}$. Its Laplace transform is
$$
\widehat k_\mu(p)=\int_0^\infty e^{-ps}k_\mu(s)\,ds
=\frac{M_\mu(\tau p)}{p},\qquad \Re p>0.
\tag{1.8}
$$
The kernel $k_\mu$ is locally integrable near $0$ because $0<\alpha_+<1$ and $\mu$ is finite.

---

## 2. The exact spectral clock

### Lemma 2.1 (Spectral density and normalization)

Let $\mu\ne0$ be a finite positive measure with $\operatorname{supp}\mu\subset[\alpha_-,\alpha_+]\subset(0,1)$, and define $A_\mu,B_\mu$ by (1.6) and
$$
K_\mu(r):=\frac{B_\mu(r)}{\pi r\Big((1+A_\mu(r))^2+B_\mu(r)^2\Big)},\qquad r>0.
\tag{2.1}
$$
Then $K_\mu$ is continuous and strictly positive on $(0,\infty)$ and
$$
\int_0^\infty K_\mu(r)\,dr=1.
\tag{2.2}
$$
Moreover, for $p\in\mathbb C\setminus(-\infty,0]$,
$$
H_\mu(p):=\int_0^\infty\frac{K_\mu(r)}{p+r}\,dr
=\frac{M_\mu(p)}{p\big(1+M_\mu(p)\big)}.
\tag{2.3}
$$

**Proof.** Continuity and positivity are immediate from (1.6): $r^\alpha$ is continuous, $B_\mu(r)>0$, and the denominator is positive and finite. We prove (2.3) by the Stieltjes inversion theorem; because the calculation is short we include all boundary values.

Let
$$
H(p):=\frac{M_\mu(p)}{p(1+M_\mu(p))},\qquad p\in\mathbb C\setminus(-\infty,0].
\tag{2.4}
$$
First, $H$ is holomorphic on $\mathbb C\setminus(-\infty,0]$. Indeed, for $\operatorname{Im}p>0$, each $p^\alpha$ has argument in $(0,\pi)$, hence $\operatorname{Im}p^\alpha>0$, so $\operatorname{Im}M_\mu(p)>0$ and $1+M_\mu(p)\ne0$; for $\operatorname{Im}p<0$ apply conjugation. On $(0,\infty)$, $M_\mu(p)>0$ and $1+M_\mu(p)>0$. Also $H(\bar p)=\overline{H(p)}$.

For $p=-r+i0$ ($r>0$), write $M_\mu(-r+i0)=A(r)+iB(r)$ with $A=A_\mu(r)$, $B=B_\mu(r)$. Then
$$
\frac{M_\mu}{1+M_\mu}
=\frac{(A+iB)(1+A-iB)}{(1+A)^2+B^2}
=\frac{A(1+A)+B^2+iB}{(1+A)^2+B^2}.
\tag{2.5}
$$
Dividing by $p=-r$ gives
$$
-\frac1\pi\operatorname{Im}H(-r+i0)
=\frac1{\pi r}\frac{B}{(1+A)^2+B^2}=K_\mu(r)>0.
\tag{2.6}
$$
Near $r\downarrow0$, since $0<\alpha_-\le\alpha\le\alpha_+<1$, one has $A_\mu(r),B_\mu(r)=O(r^{\alpha_-})$, hence $K_\mu(r)=O(r^{\alpha_--1})$, which is integrable at $0$. Near $r\to\infty$, put $\beta:=\sup\operatorname{supp}\mu\in[\alpha_-,\alpha_+]\subset(0,1)$. For every $\varepsilon\in(0,\beta/2)$, the measure of $(\beta-\varepsilon,\beta]$ is positive; on that interval $r^\alpha\ge r^{\beta-\varepsilon}$ for $r\ge1$ and $\sin(\pi\alpha)$ has a positive lower bound, so $B_\mu(r)\ge c_\varepsilon r^{\beta-\varepsilon}$ while $A_\mu(r),B_\mu(r)=O(r^\beta)$. Since the denominator of (2.1) is $\ge B_\mu(r)^2$, we get
$$
K_\mu(r)\le C_\varepsilon r^{\beta-1-2(\beta-\varepsilon)}=C_\varepsilon r^{-\beta-1+2\varepsilon},
$$
which is integrable at $\infty$ because $2\varepsilon<\beta$. Moreover $H(p)=O(|p|^{\alpha_--1})$ as $p\to0$, $|H(p)|=O(|p|^{-1})$ as $|p|\to\infty$ off the cut (choosing a small interval in the support of $\mu$, the factor $p^\alpha$ has nearly constant argument there and $|M_\mu(p)|\to\infty$ uniformly away from the cut), and on the positive real axis
$$
pH(p)=\frac{M_\mu(p)}{1+M_\mu(p)}\longrightarrow1\qquad(p\to+\infty),
\tag{2.6a}
$$
because $M_\mu(p)\ge\mu((0,1))\,p^{\alpha_-}\to\infty$ for $p\ge1$.

By the Stieltjes inversion theorem (standard: an analytic function on $\mathbb C\setminus(-\infty,0]$ with $H(\bar p)=\overline{H(p)}$, positive on $(0,\infty)$, and boundary density $K(r):=-\pi^{-1}\operatorname{Im}H(-r+i0)\ge0$ integrable near $0$ and $\infty$ has a representation $H(p)=a/p+b+\int_0^\infty (p+r)^{-1}\,d\sigma(r)$ with $a,b\ge0$ and density $d\sigma=K\,dr$; it follows by applying Cauchy's formula on a keyhole contour around the cut, the above bounds justifying the contour limits). Here $b=\lim_{p\to+\infty}H(p)=0$ and
$$
a=\lim_{p\downarrow0}pH(p)=\lim_{p\downarrow0}\frac{M_\mu(p)}{1+M_\mu(p)}=0
$$
because $M_\mu(p)\to0$ as $p\downarrow0$ by dominated convergence and finiteness of $\mu$. Hence
$$
H(p)=\int_0^\infty\frac{K_\mu(r)}{p+r}\,dr,\qquad p\in\mathbb C\setminus(-\infty,0].
\tag{2.7}
$$
Letting $p\to+\infty$ in (2.7) and using dominated convergence (since $\int K_\mu<\infty$) gives $pH(p)\to\int_0^\infty K_\mu(r)\,dr$. Comparing with (2.6a) yields (2.2). This proves (2.2)--(2.3). $\square$

### Theorem 2.2 (Distributed relaxation response)

Define
$$
Q_\mu(z):=\int_0^\infty e^{-zr}K_\mu(r)\,dr,\qquad z>0,
\tag{2.8}
$$
and $Q_\mu(0):=\int K_\mu=1$. Then:

(i) $Q_\mu\in C^\infty(0,\infty)$ and it is completely monotone:
$$
(-1)^n Q_\mu^{(n)}(z)=\int_0^\infty r^n e^{-zr}K_\mu(r)\,dr>0
\qquad(n\ge0,\ z>0).
\tag{2.9}
$$
Consequently $0<Q_\mu(z)<1$ for $z>0$, $Q_\mu$ is strictly decreasing, and $\lim_{z\to\infty}Q_\mu(z)=0$.

(ii) For every $\Re p>0$,
$$
\int_0^\infty e^{-pz}Q_\mu(z)\,dz=\frac{M_\mu(p)}{p(1+M_\mu(p))}.
\tag{2.10}
$$

(iii) For every $h_0$, the function $h(s,p)=Q_\mu(s/\tau)h_0(p)$ solves (1.4) on each characteristic in the mild (and, for smooth data, classical) sense. In the class of classical solutions ($s\mapsto h(s,p)\in AC_{\rm loc}$) of at most exponential order on $s\in[0,\infty)$ with the same initial data, it is unique. Explicitly,
$$
\mathcal L_s\{Q_\mu(s/\tau)\}(p)
=\frac{M_\mu(\tau p)}{p(1+M_\mu(\tau p))}
=\frac{\widehat k_\mu(p)}{1+p\widehat k_\mu(p)}.
\tag{2.11}
$$

**Proof.** (i) Differentiating under the integral is justified by the endpoint bounds on $K_\mu$ from the proof of Lemma 2.1: $K_\mu(r)=O(r^{\alpha_--1})$ at $0$ and $O(r^{-\alpha_+-1})$ at $\infty$, so all moments $\int r^n e^{-zr}K_\mu(r)\,dr$ converge for every $n\ge0$, $z>0$. Strict positivity of $K_\mu$ gives (2.9). The bounds and monotonicity follow from $e^{-zr}\in(0,1]$ and $K_\mu>0$; dominated convergence gives $Q_\mu(z)\to0$ as $z\to\infty$.

(ii) By Lemma 2.1, (2.8) and Fubini (all integrands positive),
$$
\int_0^\infty e^{-pz}Q_\mu(z)\,dz
=\int_0^\infty K_\mu(r)\left(\int_0^\infty e^{-(p+r)z}\,dz\right)dr
=\int_0^\infty\frac{K_\mu(r)}{p+r}\,dr
=\frac{M_\mu(p)}{p(1+M_\mu(p))}
$$
for $\Re p>0$ (the last equality is the Stieltjes representation (2.7) in the right half-plane).

(iii) For smooth $h_0$ (and a fixed state at the slice), $h$ is smooth in $s>0$ and $AC_{\rm loc}$ down to $s=0$ because
$$
\partial_s Q_\mu(s/\tau)=-\frac1\tau\int_0^\infty r e^{-(s/\tau)r}K_\mu(r)\,dr
$$
behaves as $s^{\alpha_+-1}$ near $s=0$ (from the $r\to\infty$ tail of $K_\mu$) and hence is locally integrable since $\alpha_+>0$. For $0<\alpha<1$ the Laplace transform of the Caputo derivative of an $AC_{\rm loc}$ function is
$$
\mathcal L\{{}^{C}D_s^\alpha f\}(p)=p^\alpha\widehat f(p)-p^{\alpha-1}f(0).
\tag{2.12}
$$
Using $Q_\mu(0)=1$ and multiplying by $\tau^\alpha$, integrating against $\mu(d\alpha)$ and using (2.10) gives
$$
\mathcal L\Big\{\int \tau^\alpha{}^{C}D_s^\alpha (Q_\mu(s/\tau))\,\mu(d\alpha)\Big\}(p)
=M_\mu(\tau p)\left(\frac{M_\mu(\tau p)}{p(1+M_\mu(\tau p))}-\frac1p\right)
=-\frac{M_\mu(\tau p)}{p(1+M_\mu(\tau p))},
$$
which is $-\mathcal L\{Q_\mu(s/\tau)\}$. Hence the equation holds. Uniqueness: for a fixed $p$, a classical solution $h$ of (1.4) with $h(0)=h_0$ and of at most exponential order satisfies, in Laplace variables,
$$
\frac{M_\mu(\tau p)}{p}\big(p\widehat h(p)-h_0\big)+\widehat h(p)=0
\quad\Longrightarrow\quad
\widehat h(p)=\frac{M_\mu(\tau p)}{p(1+M_\mu(\tau p))}h_0,
$$
because $1+M_\mu(\tau p)\ne0$ for $\Re p>0$. By uniqueness of the Laplace transform, $h(s)=Q_\mu(s/\tau)h_0$. The formula (2.11) follows from (2.10) and $\widehat k_\mu=M_\mu(\tau p)/p$. $\square$

Combining Theorem 2.2 with the definition of the distributed Caputo derivative also gives the convolution form: $h(s,p)=Q_\mu(s/\tau)h_0(p)$ solves $\widehat k_\mu(p)(p\widehat h-h_0)+\widehat h=0$, i.e.
$$
(k_\mu*h')(s,p)+h(s,p)=0,\qquad h(0,p)=h_0(p),
\tag{2.13}
$$
which is the mild equation corresponding to (1.4).

### Corollary 2.3 (Kinetic solution, positivity, finite support)

Let $f_0$ be nonnegative measurable initial data on $\Sigma_{n,a}\times\mathcal H_m^+$ and let $f_{\rm eq}\ge0$ depend only on $p$. For $0<\alpha_- \le\alpha\le\alpha_+<1$, the unique distributed-order solution is
$$
f(x,p)=f_{\rm eq}(p)+Q_\mu\!\left(\frac{s_{n,a}(x,p)}{\tau}\right)
\left[f_0(x_0(x,p),p)-f_{\rm eq}(p)\right].
\tag{2.14}
$$
Since $0<Q_\mu\le1$, $f\ge0$ if $f_0,f_{\rm eq}\ge0$. Since $f-f_{\rm eq}$ is a scalar multiple of $f_0-f_{\rm eq}$ at $x_0(x,p)$, the finite propagation support statement of Theorem 5.1 of the archived report holds verbatim for every positive distributed-order mixture: the perturbation is carried inside the future light cone along the fixed momentum characteristic, and no superluminal tail is produced. (This is the same domain-of-dependence argument as the archived theorem; the only new input is the scalar factor $Q_\mu$.)

---

## 3. Endpoint asymptotics: explicit tail and short-time constants

### Theorem 3.1 (Atomic mixtures)

Let $\mu=\sum_{j=1}^N w_j\delta_{\alpha_j}$ with $0<\alpha_1<\cdots<\alpha_N<1$ and $w_j>0$. Then, as $z\to\infty$,
$$
Q_\mu(z)=\frac{w_1}{\Gamma(1-\alpha_1)}\,z^{-\alpha_1}\bigl(1+o(1)\bigr),
\tag{3.1}
$$
and, as $z\downarrow0$,
$$
1-Q_\mu(z)=\frac{z^{\alpha_N}}{w_N\,\Gamma(1+\alpha_N)}\bigl(1+o(1)\bigr).
\tag{3.2}
$$
More precisely, with $\delta_1:=\min(\alpha_1,\alpha_2-\alpha_1)>0$ if $N\ge2$ (and any $\delta_1\in(0,\alpha_1)$ if $N=1$), one has
$K_\mu(r)=\frac{w_1\sin(\pi\alpha_1)}{\pi}r^{\alpha_1-1}\bigl(1+O(r^{\delta_1})\bigr)$ as $r\downarrow0$, and with $\delta_N:=\min(\alpha_N,\alpha_N-\alpha_{N-1})>0$ if $N\ge2$ (and any $\delta_N\in(0,\alpha_N)$ if $N=1$),
$K_\mu(r)=\frac{\sin(\pi\alpha_N)}{\pi w_N}r^{-\alpha_N-1}\bigl(1+O(r^{-\delta_N})\bigr)$ as $r\to\infty$.

**Proof.** For $r\downarrow0$, the terms with $\alpha_j>\alpha_1$ are $O(r^{\alpha_2})$ relative to $r^{\alpha_1}$, so
$$
A_\mu(r)=w_1r^{\alpha_1}\cos(\pi\alpha_1)(1+O(r^{\alpha_2-\alpha_1})),\qquad
B_\mu(r)=w_1r^{\alpha_1}\sin(\pi\alpha_1)(1+O(r^{\alpha_2-\alpha_1})).
$$
The denominator is $1+O(r^{\alpha_1})$ (the cross term $2A_\mu$ and the square $A_\mu^2+B_\mu^2$ are $O(r^{\alpha_1})$), yielding the stated small-$r$ expansion of $K_\mu$. Inserting it into (2.8) and using Watson's lemma (split $(0,\infty)$ at $1$; the region $r\ge1$ contributes $O(e^{-z})$ and the leading small-$r$ integral is $\int_0^\infty e^{-zr}r^{\alpha_1-1}dr=\Gamma(\alpha_1)z^{-\alpha_1}$) gives
$$
Q_\mu(z)=\frac{w_1\sin(\pi\alpha_1)}{\pi}\Gamma(\alpha_1)z^{-\alpha_1}(1+o(1)).
$$
By $\Gamma(\alpha_1)\Gamma(1-\alpha_1)=\pi/\sin(\pi\alpha_1)$, the coefficient is $w_1/\Gamma(1-\alpha_1)$. This proves (3.1).

For $r\to\infty$, the largest order dominates:
$$
M_\mu(-r+i0)=w_Nr^{\alpha_N}e^{i\pi\alpha_N}(1+O(r^{-\delta_N'})),
$$
with $\delta_N'=\min(\alpha_N,\alpha_N-\alpha_{N-1})>0$. Thus
$$
B_\mu(r)=w_Nr^{\alpha_N}\sin(\pi\alpha_N)(1+O(r^{-\delta_N'})),
\qquad
|1+M_\mu(-r+i0)|^2=w_N^2r^{2\alpha_N}(1+O(r^{-\delta_N'})).
$$
The definition (2.1) then gives
$$
K_\mu(r)=\frac{\sin(\pi\alpha_N)}{\pi w_N}r^{-\alpha_N-1}\bigl(1+O(r^{-\delta_N'})\bigr).
$$
To obtain the short-time expansion, integrate $1-Q_\mu(z)=\int_0^\infty(1-e^{-zr})K_\mu(r)\,dr$. On $(0,1)$, $1-e^{-zr}\le zr$ and $K_\mu$ is integrable, giving $O(z)=o(z^{\alpha_N})$ because $\alpha_N<1$. On $(1,\infty)$, subtract the leading tail and use
$$
\int_0^\infty(1-e^{-zr})r^{-\alpha_N-1}\,dr
=z^{\alpha_N}\int_0^\infty(1-e^{-u})u^{-\alpha_N-1}\,du
=\frac{\Gamma(1-\alpha_N)}{\alpha_N}\,z^{\alpha_N},
\tag{3.3}
$$
where the elementary integral was evaluated by writing $1-e^{-u}=\int_0^u e^{-t}\,dt$ and exchanging the two integrals. Multiplying by $\sin(\pi\alpha_N)/(\pi w_N)$ and using $\Gamma(1+\alpha_N)=\alpha_N\Gamma(\alpha_N)$ and $\Gamma(\alpha_N)\Gamma(1-\alpha_N)=\pi/\sin(\pi\alpha_N)$ gives the coefficient $1/(w_N\Gamma(1+\alpha_N))$. This proves (3.2). $\square$

### Proposition 3.2 (Uniform continuous mixtures and logarithmic corrections)

Let $\mu(d\alpha)=\frac{1}{b-a}\mathbf 1_{[a,b]}(\alpha)\,d\alpha$ with $0<a<b<1$. Then, as $z\to\infty$,
$$
Q_\mu(z)=\frac{z^{-a}}{(b-a)\Gamma(1-a)\log z}\bigl(1+O(1/\log z)\bigr),
\tag{3.4}
$$
and, as $z\downarrow0$,
$$
1-Q_\mu(z)=\frac{(b-a)\,z^b\log(1/z)}{\Gamma(1+b)}\bigl(1+O(1/\log(1/z))\bigr).
\tag{3.5}
$$

**Proof.** For $r\downarrow0$, put $L=\log(1/r)$. The change of variable $v=\alpha-a$ gives
$$
\int_a^b r^\alpha e^{i\pi\alpha}\,d\alpha
=r^ae^{i\pi a}\int_0^{b-a}e^{-v(L-i\pi)}\,dv
=\frac{r^ae^{i\pi a}}{L-i\pi}\bigl(1+O(e^{-cL})\bigr),
$$
so $A_\mu(r)=\frac{r^a\cos(\pi a)}{(b-a)L}(1+O(1/L))$, $B_\mu(r)=\frac{r^a\sin(\pi a)}{(b-a)L}(1+O(1/L))$. Inserting into (2.1) yields
$$
K_\mu(r)=\frac{\sin(\pi a)}{\pi(b-a)}\,r^{a-1}\,\frac{1+O(1/L)}{L},\qquad r\downarrow0.
\tag{3.6}
$$
Applying the Laplace Tauberian theorem for a regularly varying density (Karamata; equivalently, split (2.8) at $r=z^{-1/2}$ and use dominated convergence with $u=zr$) gives
$$
Q_\mu(z)\sim \frac{\sin(\pi a)}{\pi(b-a)}\Gamma(a)\,\frac{z^{-a}}{\log z},
$$
which is (3.4) after using $\Gamma(a)\Gamma(1-a)=\pi/\sin(\pi a)$. The short-time formula (3.5) follows similarly from the $r\to\infty$ expansion
$$
\int_a^b r^\alpha e^{i\pi\alpha}\,d\alpha
=\frac{r^be^{i\pi b}}{(b-a)\log r}\bigl(1+O(1/\log r)\bigr)
$$
and hence
$$
K_\mu(r)=\frac{(b-a)\sin(\pi b)}{\pi}\,r^{-b-1}\log r\,\bigl(1+O(1/\log r)\bigr),
\qquad r\to\infty ;
$$
substituting into $1-Q_\mu(z)=\int(1-e^{-zr})K_\mu(r)\,dr$, scaling $u=zr$, and using $\log r=\log(1/z)+\log u$ and (3.3) with $b$ in place of $\alpha_N$ yields (3.5). $\square$

**Remark 3.3.** The last two results show the precise sense in which the distributed clock differs from a single fractional clock: a discrete mixture has the pure power tail of its smallest order while its short-time response is still a pure power of its largest order; a continuous spectrum with support reaching $a$ changes the tail power $z^{-a}$ into $z^{-a}/\log z$. For $\mu=\delta_\alpha$, Theorem 3.1 recovers the archived tail $\tau^\alpha s^{-\alpha}/\Gamma(1-\alpha)$ and the archived short-time cusp $1-(s/\tau)^\alpha/\Gamma(1+\alpha)$.

---

## 4. Conservation no-go for distributed-order proper-time clocks

We now use the archived kinetic definitions and the same divergence computation as Theorem 7.1 of the archived report, with the distributed response $Q_\mu$ in place of $E_\alpha$.

### Theorem 4.1 (Exact conservation defect)

Let $Q_\mu$ be the response of Theorem 2.2 and let
$$
f_\mu(x,p)=f_{\rm eq}(p)+Q_\mu\!\left(\frac{s_{n,a}(x,p)}{\tau}\right)h_0(x_0(x,p),p),
\tag{4.1}
$$
where $h_0(x_0,p)=f_0(x_0,p)-f_{\rm eq}(p)$ and the moment integrability of the archived Assumption (A1) holds. Then at every $x$ on the future side of $\Sigma_{n,a}$ where the integrals converge,
$$
\partial_\mu N^\mu(x)
=\frac{m}{\tau}\int_{\mathcal H_m^+}
Q_\mu'\!\left(\frac{s_{n,a}(x,p)}{\tau}\right)h_0(x_0(x,p),p)\,d\mu_m(p),
\tag{4.2}
$$
and for every Lorentz vector $u$,
$$
u_\nu\partial_\mu T^{\mu\nu}(x)
=\frac{m}{\tau}\int_{\mathcal H_m^+}
(u\!\cdot\!p)\,
Q_\mu'\!\left(\frac{s_{n,a}(x,p)}{\tau}\right)h_0(x_0(x,p),p)\,d\mu_m(p).
\tag{4.3}
$$
In particular, for a future timelike unit vector $u$,
$$
\partial_\mu N^\mu(x)<0,\qquad
u_\nu\partial_\mu T^{\mu\nu}(x)<0,
\tag{4.4}
$$
whenever $h_0(x_0(x,p),p)\ge0$ for all $p$ and is strictly positive on a set of positive $d\mu_m$-measure.

**Proof.** Along a characteristic $x(s)=x_0+(p/m)s$, $p^\mu\partial_\mu f=m\,\partial_s h$. Since $h(s,p)=Q_\mu(s/\tau)h_0(x_0,p)$,
$$
\partial_s h(s,p)=\frac1\tau Q_\mu'\!\left(\frac{s}{\tau}\right)h_0(x_0,p)
=-\frac1\tau\left(\int_0^\infty r e^{-(s/\tau)r}K_\mu(r)\,dr\right)h_0(x_0,p).
\tag{4.5}
$$
Inserting $s=s_{n,a}(x,p)$ and integrating against $p^\mu d\mu_m(p)$ gives (4.2); multiplying by $p^\nu$ under the integral gives (4.3). (The chain rule and divergence computation are the same as in Theorem 7.1 of the archived report; the only change is the replacement of $\phi_\alpha'$ by $Q_\mu'$.) Since $K_\mu>0$ and $K_\mu\not\equiv0$, $Q_\mu'(z)<0$ for all $z>0$. For $h_0\ge0$ and strictly positive on a positive measure set, the integrand in (4.2) is nonpositive everywhere and strictly negative on a positive measure set, so the integral is strictly negative. For (4.3), $u\cdot p>0$ for a future timelike unit $u$ and $p\in\mathcal H_m^+$, so the same sign argument applies. $\square$

### Corollary 4.2 (Total excess decay for a compact perturbation)

In the laboratory frame $n=(1,\mathbf 0)$, $a=0$, let $f_{\rm eq}=f_J>0$ be a Jüttner equilibrium and take $f_0(0,\mathbf x,p)=f_J(p)+f_J(p)\mathbf 1_{\{|\mathbf x|<R\}}$ as in the archived Corollary 7.3. Then the distributed-order excess satisfies
$$
Q_{\rm ex}(t)=V_dR^d\int_{\mathcal H_m^+}p^0Q_\mu\!\left(\frac{mt}{p^0\tau}\right)f_J(p)\,d\mu_m(p),
\tag{4.6}
$$
$$
Q_{\rm ex}'(t)=\frac{m}{\tau}V_dR^d\int_{\mathcal H_m^+}
p^0Q_\mu'\!\left(\frac{mt}{p^0\tau}\right)f_J(p)\,d\mu_m(p)<0
\quad(t>0),
\tag{4.7}
$$
and similarly with an extra factor $p^0$ for the excess energy $E_{\rm ex}(t)$, with
$\lim_{t\to\infty}Q_{\rm ex}(t)=\lim_{t\to\infty}E_{\rm ex}(t)=0$.

**Proof.** Identical to the archived Corollary 7.3, using the representation (2.14): change variables $\mathbf y=\mathbf x-\mathbf v_pt$ (Jacobian $1$), differentiate under the integral for $t>0$ (justified by the bound $|Q_\mu'(z)|\le Cz^{\alpha_+-1}$ from $K_\mu(r)=O(r^{-\alpha_+-1})$ at infinity), and use $Q_\mu(z)\to0$ as $z\to\infty$ with dominated convergence. $\square$

### Remark 4.3 (Why positivity of the mixture matters)

The strict sign in (4.4) uses only $Q_\mu'<0$, which follows from $K_\mu>0$ for positive measures $\mu$. The formula (2.1) evaluated for an indefinite signed measure gives an indefinite kernel, which need not be integrable and does not define a decreasing response; the sign conclusion is not available without positivity of the weights. Thus positivity of the distributed-order measure is the structural hypothesis behind the no-go theorem.

### Remark 4.4 (Scope and limitations)

1. The theorem covers finite positive measures supported in a compact subset of $(0,1)$; endpoints $\alpha=0$ (order-zero Caputo convention) and $\alpha=1$ (local derivative) are outside the stated framework and are not claimed here.
2. The conserved-current statement is a **no-go** for the linear relaxation to a fixed equilibrium: it does not construct a nonlinear conservative fractional collision operator, nor does it establish a fractional H-theorem for a closed system. Those remain open as in the archived list.
3. The computations are deterministic and check explicit constants; the numerical part of `verify.py` is a verification of identities, not a substitute for the proofs.

---

## 5. Relation to archived work and what is new

**Archived inputs used (and not re-proved):**
- The mass-shell phase space, invariant measure, Cauchy hyperplane geometry, characteristic coordinates $(x_0,s_{n,a})$ and material derivative $D_s=p\cdot\partial/m$: archived `.ultramath/smy3daw2a/m7/report.md` Section 1 and `results/relativistic_mechanics_findings.tex` Part VI.
- The single-order Caputo relaxation solution $E_\alpha(-(s/\tau_c)^\alpha)$ and its complete-monotonicity spectral density $K_\alpha(r)=\frac{\sin(\pi\alpha)}{\pi}\frac{r^{\alpha-1}}{1+2r^\alpha\cos(\pi\alpha)+r^{2\alpha}}$: archived Lemma 2.1--2.2.
- The framework of the divergence identities for $N^\mu$ and $T^{\mu\nu}$ and the observation that a fixed-equilibrium relaxation sink destroys positive excess currents: archived Theorem 7.1, Corollaries 7.2--7.4. We do not re-derive the single-order case or the general relativistic covariance/base-point discussion.

**New results proved here:**
- Definition and exact spectral solution of the distributed-order proper-time relaxation equation (1.3)--(1.4), including the explicit generalized spectral density (2.1), its positivity and normalization, complete monotonicity and strict decrease of $Q_\mu$ (Lemma 2.1, Theorem 2.2).
- Explicit large-time and short-time asymptotic constants for atomic mixtures (Theorem 3.1), and the logarithmic correction for a uniform continuous mixture (Proposition 3.2).
- Extension of the exact current and stress-energy divergence identities to distributed-order clocks and the strict conservation no-go for every positive distributed-order mixture (Theorem 4.1, Corollary 4.2). This settles one narrow part of open item 8 of the archived Part VI list (distributed-order clocks and their conservation defects).
- Deterministic verification of the new identities and constants in `verify.py` / `verify_output.txt`.

No literature-priority claim is made; the classical Stieltjes inversion and Watson/Tauberian lemmas used are standard tools. The prior synthesis `results/open_problem_7_3_findings.md` already lists positive distributed-order mixtures as complete-Bernstein/Sonine examples with completely monotone responses; the new content here is the explicit spectral density (2.1), its endpoint constants, and the kinetic conservation no-go (4.2)--(4.4).

---

## 6. Verification materials

`verify.py` performs the following deterministic checks:

1. For $\mu=\delta_\alpha$, the new $K_\mu$ reduces to the archived $K_\alpha$, and $Q_\mu$ agrees with the Mittag-Leffler power series $E_\alpha(-z^\alpha)$.
2. For a two-atom mixture $\mu=0.4\delta_{0.3}+0.6\delta_{0.7}$: positivity of $K_\mu$ on a grid, normalization $\int K_\mu=1$, the Stieltjes/Laplace identity (2.3) at several $p$, strict negativity of $Q_\mu'$, and the endpoint constants (3.1)--(3.2) in the appropriate asymptotic regimes.
3. For the uniform mixture on $[0.35,0.8]$: positivity and normalization of $K_\mu$ using the closed-form $M_\mu$, and the logarithmic tail trend of Proposition 3.2.
4. A relativistic momentum integral check of the sign in the conservation identity (4.2): with $d=3$, $m=1$, a positive compact momentum density, and the two-atom response, the numerical integral is strictly negative at $t=1$.
5. The output ends with `ALL CHECKS PASSED`.

The identities are analytic; the script is a deterministic numerical check with fixed tolerances.
