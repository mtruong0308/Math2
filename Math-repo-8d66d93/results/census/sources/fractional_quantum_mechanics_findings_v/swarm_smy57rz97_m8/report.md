# Sharp exterior decay of the free fractional Klein--Gordon sine propagator at order $\alpha=1$ in dimensions $d\ge2$

**Member:** m8, swarm `smy57rz97`, direction `d5`.
**Status:** one self-contained analytic theorem with explicit constants, a complete proof, and a deterministic numerical verification (`verify.py`, saved output in `verify_output.txt`). No literature-priority claim is made.

---

## 0. Main result

Let $d\ge2$. Consider the free space-fractional Klein--Gordon equation of Part IV of the archived volume,
$$
c^{-2}\partial_t^2\psi+\kappa_*^{\,2-\alpha}(-\Delta)^{\alpha/2}\psi+\mu^2\psi=0,
\qquad 0<\alpha\le2,
$$
with $c,\kappa_*,\mu>0$ and Fourier dispersion
$$
\omega_\alpha(p)=c\sqrt{\kappa_*^{\,2-\alpha}|p|^\alpha+\mu^2}.
$$
We study the **sine propagator** (the fundamental solution for zero initial displacement and prescribed initial velocity)
$$
\widehat{K^{(s)}_{\alpha,t}}(p)
 :=\frac{\sin\!\bigl(t\,\omega_\alpha(p)\bigr)}{\omega_\alpha(p)} ,
\qquad
K^{(s)}_{\alpha,t}(x)
 :=\frac{1}{(2\pi)^d}\int_{\mathbb R^d}e^{ip\cdot x}
 \frac{\sin\!\bigl(t\,\omega_\alpha(p)\bigr)}{\omega_\alpha(p)}\,dp ,
\tag{0.1}
$$
understood as an oscillatory/Abel-regularized inverse Fourier transform in $\mathcal S'(\mathbb R^d)$. At $\alpha=2$ this is exactly the multiplier $m^{(2)}_{\sin}$ of Corollary 4.2 in the archived Part IV. The cosine kernel is
$$
\widehat{K^{(c)}_{\alpha,t}}(p)=\cos\!\bigl(t\,\omega_\alpha(p)\bigr).
$$

At the endpoint order $\alpha=1$, put
$$
\eta:=\frac{\mu}{\kappa_*}>0,\qquad
\sigma:=\frac{v}{c}>0,\qquad
\tau:=tc\kappa_*>0,\qquad x=tv n,\quad n\in S^{d-1},
\tag{0.2}
$$
and define the dimensionless sine kernel
$$
F^{(d)}_{1,\eta,\sigma}(\tau;n)
 :=\frac{1}{(2\pi)^d}\int_{\mathbb R^d}
 e^{i\tau\sigma\,n\cdot q}
 \frac{\sin\!\bigl(\tau\sqrt{\eta^2+|q|}\bigr)}{\sqrt{\eta^2+|q|}}\,dq .
\tag{0.3}
$$
The change of variables $p=\kappa_*q$ gives
$$
K^{(s)}_{1,t}(tv n)=\frac{\kappa_*^{\,d-1}}{c}\,
F^{(d)}_{1,\eta,\sigma}(\tau;n).
\tag{0.4}
$$
Since the symbol is radial, $F^{(d)}_{1,\eta,\sigma}(\tau;n)$ is independent of $n\in S^{d-1}$.

For $\alpha=1$ the radial group-speed symbol is
$$
\beta_1(r)=\frac{1}{2\sqrt{r+\eta^2}},\qquad
a:=\sup_{r\ge0}\beta_1(r)=\frac{1}{2\eta}.
\tag{0.5}
$$
We work in the subluminal exterior regime
$$
\sigma>a=\frac1{2\eta},\qquad
D:=\sigma^2-a^2>0,\qquad
s:=\frac{d+1}{2}.
\tag{0.6}
$$
Set
$$
C_d:=\pi^{-(d+1)/2}\Gamma\!\bigl(\tfrac{d+1}{2}\bigr)
    =\frac{\Gamma(s)}{\pi^s}.
\tag{0.7}
$$
Define
$$
A_d(\eta,\sigma)
 :=C_d\,a\,D^{-s}
 =\frac{\Gamma(s)}{2\eta\,\pi^s}\,D^{-s}
 =\frac{\Gamma(d)}{(4\pi)^{d/2}\,\eta\,\Gamma(d/2)}\,D^{-s}>0,
\tag{0.8}
$$
and
$$
\begin{aligned}
B_s^{(d)}(\eta,\sigma)
 &:=\frac{A_d(\eta,\sigma)}{\eta^2 D}
   \left(\sigma^2+d a^2+
   \frac{s\,a^2(3\sigma^2+d a^2)}{D}\right)\\
 &=\frac{A_d(\eta,\sigma)}{\eta^2 D^2}
   \left(\sigma^4+\frac{5d+1}{8\eta^2}\,\sigma^2
   +\frac{d(d-1)}{32\eta^4}\right)>0 .
\end{aligned}
\tag{0.9}
$$

### Theorem 0.1 (sharp exterior asymptotics of the sine propagator at $\alpha=1$, $d\ge2$)

Let $d\ge2$, $\eta>0$, and $\sigma>\frac1{2\eta}$. Then, as $\tau\to\infty$,
$$
F^{(d)}_{1,\eta,\sigma}(\tau;n)
=
-\frac{A_d(\eta,\sigma)}{\eta}\,
 \frac{\cos(\eta\tau)}{\tau^{d}}
+
B_s^{(d)}(\eta,\sigma)\,
 \frac{\sin(\eta\tau)}{\tau^{d+1}}
+
O\!\left(\tau^{-(d+2)}\right).
\tag{0.10}
$$
The constant in the $O$-term depends only on $d,\eta,\sigma$ (and not on $n$).

### Corollary 0.2 (sharp envelope)

Under the hypotheses of Theorem 0.1,
$$
\limsup_{\tau\to\infty}\tau^d\bigl|F^{(d)}_{1,\eta,\sigma}(\tau;n)\bigr|
 =\frac{A_d(\eta,\sigma)}{\eta}>0,
\qquad
\liminf_{\tau\to\infty}\tau^d\bigl|F^{(d)}_{1,\eta,\sigma}(\tau;n)\bigr|
 =0.
\tag{0.11}
$$
Thus the exterior tail of the sine propagator is exactly power-law $\tau^{-d}$ and oscillates at the mass frequency $\eta\tau=\mu ct$; it is not exponential. The phase is shifted by $\pi/2$ relative to the archived cosine kernel and the leading coefficient is reduced by the factor $1/\eta$.

### Corollary 0.3 (physical variables)

Under the hypotheses of Theorem 0.1, with $\tau=tc\kappa_*$ and $\eta\tau=\mu ct$,
$$
K^{(s)}_{1,t}(tv n)
 =
 \frac{\kappa_*^{\,d-1}}{c}
 \left[
 -\frac{A_d(\eta,\sigma)}{\eta}
   \frac{\cos(\mu ct)}{(tc\kappa_*)^d}
 +
 B_s^{(d)}(\eta,\sigma)
   \frac{\sin(\mu ct)}{(tc\kappa_*)^{d+1}}
 \right]
 +
 O\!\left(t^{-(d+2)}\right).
\tag{0.12}
$$
Equivalently, the leading and first subleading terms are
$$
-\frac{A_d(\eta,\sigma)}{\eta\,\kappa_*\,c^{d+1}}\,
 \frac{\cos(\mu ct)}{t^d}
+
\frac{B_s^{(d)}(\eta,\sigma)}{\kappa_*^2 c^{d+2}}\,
 \frac{\sin(\mu ct)}{t^{d+1}} .
$$
When $\eta\ge\frac12$ (the physical subluminal domain $(2\eta)^{-1}\le1$) and $v>c$, all hypotheses hold, so (0.12) covers every physical exterior ray at $\alpha=1$ in dimensions $d\ge2$.

**Relation to archived work.** Archived report `smy530777/m6` treats the $d=1$ cosine kernel for $1\le\alpha<2$; archived `smy54xc8w/m5` treats the cosine kernel for $d\ge2$ and $1<\alpha<2$ but excludes the endpoint $\alpha=1$; archived `smy56e487/m6` treats the cosine kernel at $\alpha=1,d\ge2$ and explicitly states in its Scope section that the sine propagator is not claimed. The present report settles exactly the sine propagator at $\alpha=1,d\ge2$ in the subluminal exterior regime; it does not reprove any archived cosine or $1<\alpha<2$ result.

---

## 1. Preliminaries and the Poisson transform

All integrals over $q\in\mathbb R^d$ below are understood in the Abel-regularized sense
$$
\lim_{\varepsilon\downarrow0}\int_{\mathbb R^d}e^{-\varepsilon|q|^2}(\cdots)\,dq
$$
(equivalently as inverse Fourier transforms in $\mathcal S'(\mathbb R^d)$). The estimates proved below are uniform in $\varepsilon\downarrow0$, so the limits exist.

### Lemma 1.1 (Poisson transform, analytic continuation, moments)

Let $d\ge1$, $s=(d+1)/2$, and $C_d=\Gamma(s)/\pi^s$. For $a>0$ and $x\in\mathbb R^d$,
$$
\frac{1}{(2\pi)^d}\int_{\mathbb R^d}e^{ix\cdot q}e^{-a|q|}\,dq
 =C_d\,\frac{a}{(a^2+|x|^2)^s}.
\tag{1.1}
$$
For real $b$ with $|b|<|x|$, define
$$
P_d(x;b):=-i\,C_d\,\frac{b}{(|x|^2-b^2)^s}.
\tag{1.2}
$$
Then, in $\mathcal S'(\mathbb R^d)$ and pointwise off the sphere $|x|=|b|$,
$$
\frac{1}{(2\pi)^d}\int_{\mathbb R^d}e^{ix\cdot q}e^{ib|q|}\,dq
 =P_d(x;b),
\tag{1.3}
$$
and for every integer $m\ge0$,
$$
\frac{1}{(2\pi)^d}\int_{\mathbb R^d}|q|^m e^{ix\cdot q}e^{ib|q|}\,dq
 =i^{-m}\,\partial_b^m P_d(x;b),
 \qquad |x|>|b|.
\tag{1.4}
$$
In particular, writing $D=|x|^2-b^2$,
$$
\partial_bP_d(x;b)
 =-i\,C_d\,\frac{|x|^2+d\,b^2}{D^{\,s+1}},
\tag{1.5}
$$
$$
\partial_b^2P_d(x;b)
 =-i\,C_d\,\frac{2s\,b\,(3|x|^2+d\,b^2)}{D^{\,s+2}}.
\tag{1.6}
$$
Moreover $P_d$ is homogeneous of degree $-d$:
$$
P_d(\lambda x;\lambda b)=\lambda^{-d}P_d(x;b),
\qquad
\partial_b^m P_d(\lambda x;\lambda b)
 =\lambda^{-d-m}\partial_b^mP_d(x;b).
\tag{1.7}
$$

#### Proof

Formula (1.1) is the classical Fourier transform of the Poisson kernel $e^{-a|q|}$ (radial integration in $d$ dimensions; for $d=1$ it is the standard Cauchy kernel). Both sides of (1.1) are holomorphic in $a$ in the right half-plane $\Re a>0$, and for fixed $x\ne0$ the right-hand side extends holomorphically to $a$ near $-ib$ whenever $|b|<|x|$, since its only singularities in the complex $a$-plane are at $a=\pm i|x|$. On the other hand, as $\varepsilon\downarrow0$,
$$
e^{-(\varepsilon-ib)|q|}=e^{-\varepsilon|q|}e^{ib|q|}
 \longrightarrow e^{ib|q|}
 \quad\text{in }\mathcal S'(\mathbb R^d),
$$
by dominated convergence against Schwartz test functions. Passing to the Fourier transform in $\mathcal S'$ gives (1.3) on the open set $\{|x|>|b|\}$ where the limiting function is smooth. Differentiating $P_d(x;b)=\frac1{(2\pi)^d}\int e^{ix\cdot q}e^{ib|q|}dq$ with respect to $b$ gives $\partial_b^mP_d=i^m\frac1{(2\pi)^d}\int |q|^m e^{ix\cdot q}e^{ib|q|}dq$, proving (1.4). Formulas (1.5) and (1.6) follow by direct differentiation of (1.2), using $2s-1=d$. Formula (1.7) is immediate from (1.2). $\square$

---

## 2. Localization and conormal bounds

Put
$$
h(r):=\sqrt{\eta^2+r}-\eta\qquad(r\ge0),
\tag{2.1}
$$
so that
$$
h'(r)=\frac{1}{2\sqrt{\eta^2+r}}\in(0,a],\qquad
h'(0)=a=\frac{1}{2\eta},
\tag{2.2}
$$
and $h^{(j)}(r)=O(r^{1/2-j})$ for $j\ge2$ as $r\to\infty$ (the smoothness at $r=0$ is used only on compact sets below).

### Lemma 2.1 (rapid decay away from the origin)

Let $d\ge1$, $a>0$, $\sigma>a$, and let $\psi\in\{h, a|\cdot|\}$, so that $0\le\psi'(r)\le a$ and $\psi\in C^\infty([0,\rho])$ for every $\rho<\eta^2$. Let $\chi\in C_c^\infty(\mathbb R^d)$ be radial, equal to $1$ near $0$. Then for every integer $m\ge0$ and every $N\ge1$,
$$
\frac{1}{(2\pi)^d}\int_{\mathbb R^d}(1-\chi(q))\,|q|^m\,(\eta^2+|q|)^{-1/2}
 e^{i\tau(\sigma n\cdot q+\psi(|q|))}\,dq
 =O_{m,N}\!\left(\tau^{-N}\right),
\qquad \tau\to\infty .
\tag{2.3}
$$
The same statement holds without the weight $|q|^m$. More generally, if a smooth radial cutoff $\chi$ satisfies $1-\chi(q)=O(|q|^M)$ near $0$ and has derivatives decaying faster than any power at infinity, then the same dyadic argument applies on the region where $|q|$ is bounded away from $0$, while the region near $0$ is controlled by Lemma 2.2 with the amplitude $O(|q|^M)$ (used below with $M=6$).

#### Proof

Write $\Phi(q):=\sigma n\cdot q+\psi(|q|)$. On the support of $1-\chi$, for $q\ne0$,
$$
\bigl|\nabla\Phi(q)\bigr|
 =\left|\sigma n+\psi'(|q|)\frac q{|q|}\right|
 \ge \sigma-a=:\delta>0.
\tag{2.4}
$$
Cover the exterior $\{|q|\ge\rho_0\}$ by dyadic annuli $R\le|q|\le2R$, $R=2^kR_0$ ($k\ge0$). On such an annulus use the scaled variable $q=Ry$, $1\le|y|\le2$, and the identity
$$
\frac1{i\tau}\frac{\nabla\Phi}{|\nabla\Phi|^2}\cdot\nabla
 \left(e^{i\tau\Phi}\right)=e^{i\tau\Phi}.
\tag{2.5}
$$
After $N$ integrations by parts (with a smooth partition of unity on the annulus, or directly on each annulus with boundary terms absorbed by the adjacent annuli), the phase derivative contributes a factor $(R\delta)^{-1}\le\delta^{-1}$ and the integration parameter is $\tau R$ after scaling. More explicitly, on the annulus $R\le|q|\le2R$,
$$
\left|\int_{R\le|q|\le2R} w_R(q)|q|^m(\eta^2+|q|)^{-1/2}
 e^{i\tau\Phi(q)}\,dq\right|
 \le C_N\,(\tau R)^{-N} R^{d+m-1/2},
\tag{2.6}
$$
where $w_R$ is a smooth annular cutoff and $C_N$ is independent of $R,\tau$: the derivatives of the scaled amplitude
$|y|^m(\eta^2/R^2+|y|^2)^{-1/2}$ and of the annular cutoffs are uniformly bounded for $R\ge\rho_0>0$. Choosing $N>d+m+\frac32$ makes $\sum_{k\ge0}R_k^{d+m-1/2-N}<\infty$, giving (2.3). The Abel damping $e^{-\varepsilon|q|^2}$ produces boundary terms at infinity that vanish for $\varepsilon>0$, and the resulting bounds are uniform in $\varepsilon\downarrow0$, so the Abel limit obeys the same estimate. For the non-compact Gaussian-type cutoff $\chi_{R,m}$, the same scaled estimate applies on the annuli where $1-\chi_{R,m}$ is not identically zero, and the derivatives of $\chi_{R,m}$ are bounded by powers of $R$, absorbed by choosing $N$ larger. $\square$

### Lemma 2.2 (conormal moment bound for a radial Lipschitz phase)

Let $d\ge1$, $a>0$, $\sigma>a$, and let $\rho>0$. Let $\chi\in C_c^\infty(\mathbb R^d)$ be radial, $\operatorname{supp}\chi\subset\{|q|\le\rho\}$, and equal to $1$ near $0$. Let $\psi\in C^\infty([0,\rho])$ satisfy $0\le\psi'(r)\le a$ for $0\le r\le\rho$. For every integer $m\ge0$ and every $B\in C^\infty([0,\rho])$,
$$
\frac{1}{(2\pi)^d}\int_{\mathbb R^d}\chi(q)\,|q|^m B(|q|)\,
 e^{i\tau(\sigma n\cdot q+\psi(|q|))}\,dq
 =O\!\left(\tau^{-d-m}\right),
\qquad \tau\to\infty .
\tag{2.7}
$$
The constant depends on $d,a,\sigma,\rho,\psi,m$ and on finitely many derivatives of $B$.

#### Proof

Scale $q=y/\tau$:
$$
\frac{1}{(2\pi)^d}\int_{\mathbb R^d}\chi(q)|q|^m B(|q|)
 e^{i\tau(\sigma n\cdot q+\psi(|q|))}\,dq
 =\frac{\tau^{-d-m}}{(2\pi)^d}\int_{\mathbb R^d}
 \chi(y/\tau)\,|y|^m B(|y|/\tau)\,
 e^{i\Theta_\tau(y)}\,dy ,
\tag{2.8}
$$
where
$$
\Theta_\tau(y):=\sigma n\cdot y+\tau\psi(|y|/\tau).
\tag{2.9}
$$
For $y\ne0$,
$$
\nabla_y\Theta_\tau(y)
 =\sigma n+\psi'(|y|/\tau)\frac y{|y|},
\qquad
\bigl|\nabla_y\Theta_\tau(y)\bigr|\ge\sigma-a=\delta>0.
\tag{2.10}
$$
The ball $|y|\le1$ contributes a bounded constant (absolute convergence). On each dyadic annulus $2^k\le|y|\le2^{k+1}$ with $2^k\le\rho\tau$, scale $y=2^kz$ and write
$$
\Theta_\tau(2^kz)=2^k\left[\sigma n\cdot z+
 \frac{\tau}{2^k}\psi\!\left(\frac{2^k|z|}{\tau}\right)\right].
\tag{2.11}
$$
The bracket has gradient $\sigma n+\psi'(2^k|z|/\tau)z/|z|$, bounded below by $\delta$, and all its derivatives are uniformly bounded in $k,\tau$ because $2^k|z|/\tau\le 2\rho$ and $\psi,B,\chi$ are smooth on compact sets. Integration by parts $N$ times on the annulus gives the bound
$C_N 2^{k(d+m-N)}$. Choosing $N>d+m+1$ makes the geometric sum over $k$ converge to a constant independent of $\tau$, proving (2.7). $\square$

---

## 3. Resummed conormal expansion for the sine amplitude

We now expand the localized integral
$$
J_\chi(\tau):=\frac{1}{(2\pi)^d}\int_{\mathbb R^d}\chi(q)\,
 A(|q|)\,e^{i\tau(\sigma n\cdot q+h(|q|))}\,dq,
\qquad
A(r):=(\eta^2+r)^{-1/2},
\tag{3.1}
$$
where $\chi$ is radial, $C_c^\infty$, supported in $|q|\le\rho$ with $\rho<\eta^2$, and equal to $1$ near $0$.

The Taylor expansions on $[0,\rho]$ are
$$
h(r)=a r-c_2r^2+c_3r^3+O(r^4),
\qquad
c_2=\frac{1}{8\eta^3},\qquad c_3=\frac{1}{16\eta^5},
\tag{3.2}
$$
and
$$
A(r)=a_0+a_1r+a_2r^2+O(r^3),
\qquad
a_0=\frac1\eta,\qquad
a_1=-\frac{1}{2\eta^3},\qquad
a_2=\frac{3}{8\eta^5}.
\tag{3.3}
$$

### Lemma 3.1 (resummed expansion localized near $q=0$)

With $\chi$ as above and $P_d$ from Lemma 1.1,
$$
\begin{aligned}
J_\chi(\tau)
={}&\tau^{-d}\,a_0\,P_d(\sigma n;a)\\
&+\tau^{-d-1}\left[
 -i\,a_1\,\partial_bP_d(\sigma n;a)
 +i\,c_2a_0\,\partial_b^2P_d(\sigma n;a)
 \right]
 +O\!\left(\tau^{-d-2}\right).
\end{aligned}
\tag{3.4}
$$
Here the derivatives $\partial_b$ are evaluated at $b=a$ and $|x|=\sigma$. Equivalently, using (1.5)--(1.6),
$$
J_\chi(\tau)
=-i\,\frac{A_d(\eta,\sigma)}{\eta}\,\tau^{-d}
 +B_s^{(d)}(\eta,\sigma)\,\tau^{-d-1}
 +O\!\left(\tau^{-d-2}\right).
\tag{3.5}
$$

#### Proof

Write, uniformly on $\operatorname{supp}\chi$,
$$
g(r):=h(r)-ar=-c_2r^2+\widetilde g(r),
\qquad
\widetilde g(r):=c_3r^3+r^4B_g(r),
\tag{3.6}
$$
with $B_g\in C^\infty([0,\rho])$, and
$$
A(r)=a_0+a_1r+a_2r^2+r^3B_A(r),
\qquad B_A\in C^\infty([0,\rho]).
\tag{3.7}
$$
Taylor's formula for the exponential gives
$$
e^{i\tau g(r)}
 =1-i\tau c_2r^2+i\tau\widetilde g(r)
 -\frac{\tau^2}{2}g(r)^2+R_3(r,\tau),
\tag{3.8}
$$
where, since $|g(r)|\le C r^2$ on $[0,\rho]$,
$$
R_3(r,\tau)=\frac{(i\tau)^3}{2}g(r)^3\int_0^1(1-s)^2e^{is\tau g(r)}\,ds,
\qquad |R_3(r,\tau)|\le C\tau^3r^6.
\tag{3.9}
$$
Multiplying (3.7) and (3.8), we retain exactly the four terms
$$
a_0,\qquad a_1r,\qquad a_2r^2,\qquad -i\tau c_2a_0r^2,
\tag{3.10}
$$
and put every other term into a remainder. We list the remainder estimates, all uniform on $\operatorname{supp}\chi$:

- Terms from $r^3B_A$ and from products of $-i\tau c_2r^2$ with $a_2r^2$, $a_1r$, $r^3B_A$ have amplitudes $O(r^3)$, $O(\tau r^4)$, $O(\tau r^3)$, $O(\tau r^5)$; the phase is $ar$ (i.e. $\psi(r)=ar$), so Lemma 2.2 gives respectively $O(\tau^{-d-3})$, $O(\tau^{-d-3})$, $O(\tau^{-d-2})$, $O(\tau^{-d-4})$.
- Terms from $i\tau\widetilde g\,A(r)$ have amplitudes $O(\tau r^3)$, $O(\tau r^4)$, $O(\tau r^5)$ with phase $ar$, hence $O(\tau^{-d-2})$, $O(\tau^{-d-3})$, $O(\tau^{-d-4})$.
- Terms from $-\frac{\tau^2}{2}g(r)^2A(r)$ have amplitudes $O(\tau^2r^4)$, $O(\tau^2r^5)$, $O(\tau^2r^6)$ with phase $ar$, hence $O(\tau^{-d-2})$, $O(\tau^{-d-3})$, $O(\tau^{-d-4})$.
- The term $A(r)R_3(r,\tau)$ is treated with the phase $\psi_s(r):=(1-s)ar+s h(r)=(1-s)ar+s(ar+g(r))$, for $0\le s\le1$. Since $0\le h'(r)\le a$, we have $0\le\psi_s'(r)\le a$, and the amplitude is $O(\tau^3r^6)$ uniformly in $s$. Lemma 2.2 gives $O(\tau^3\cdot\tau^{-d-6})=O(\tau^{-d-3})$.

Now the first three retained terms in (3.10), and the term $a_0$ itself, can be evaluated exactly after replacing the cutoff by $1$. Indeed, for $m=0,1,2$, Lemma 2.1 (with $\psi=ar$) removes the cutoff up to $O(\tau^{-N})$ for every $N$; then Lemma 1.1 and homogeneity (1.7) give, for the term $c_m\,r^m$ ($c_0=a_0,c_1=a_1,c_2=a_2$),
$$
\begin{aligned}
\frac{c_m}{(2\pi)^d}\int_{\mathbb R^d}\chi(q)|q|^m
 e^{i\tau(\sigma n\cdot q+ar)}\,dq
 &=\frac{c_m}{(2\pi)^d}\int_{\mathbb R^d}|q|^m
 e^{i\tau\sigma n\cdot q}\,e^{i(\tau a)|q|}\,dq+O(\tau^{-N})\\
 &=c_m\,i^{-m}\,\partial_b^mP_d(\tau\sigma n;\tau a)+O(\tau^{-N})\\
 &=c_m\,i^{-m}\tau^{-d-m}\,\partial_b^mP_d(\sigma n;a)+O(\tau^{-N}).
\end{aligned}
\tag{3.11}
$$
For the retained term $-i\tau c_2a_0r^2$ we use the same formula with $m=2$ and an extra factor $-i\tau c_2a_0$:
$$
\begin{aligned}
\frac{-i\tau c_2a_0}{(2\pi)^d}\int_{\mathbb R^d}\chi(q)|q|^2
 e^{i\tau(\sigma n\cdot q+ar)}\,dq
 &=-i\tau c_2a_0\,i^{-2}\,\tau^{-d-2}\partial_b^2P_d(\sigma n;a)+O(\tau^{-N})\\
 &=+i\,c_2a_0\,\tau^{-d-1}\,\partial_b^2P_d(\sigma n;a)+O(\tau^{-N}),
\end{aligned}
\tag{3.12}
$$
because $i^{-2}=-1$ and $(-i)(-1)=i$. The $m=2$ retained term $a_2r^2$ contributes at order $\tau^{-d-2}$ and is absorbed into the $O(\tau^{-d-2})$ remainder. Choosing $N\ge d+2$ in the cutoff-removal errors, (3.11) and (3.12) give (3.4).

Finally, evaluate (3.4) using (1.5), (1.6) and $2s-1=d$:
$$
\partial_bP_d(\sigma n;a)=-i\,C_d\,\frac{\sigma^2+d a^2}{D^{\,s+1}},
\qquad
\partial_b^2P_d(\sigma n;a)=-i\,C_d\,\frac{2s\,a(3\sigma^2+d a^2)}{D^{\,s+2}}.
\tag{3.13}
$$
Therefore
$$
\begin{aligned}
-i\,a_1\,\partial_bP_d(\sigma n;a)
 +i\,c_2a_0\,\partial_b^2P_d(\sigma n;a)
 &=C_d D^{-s-1}\left[
 \frac{\sigma^2+d a^2}{2\eta^3}
 +\frac{s(3\sigma^2+d a^2)}{8\eta^5D}
 \right]\\
 &=B_s^{(d)}(\eta,\sigma),
\end{aligned}
\tag{3.14}
$$
where we used $-a_1=1/(2\eta^3)$ and $c_2a_0\cdot 2s\,a
= (8\eta^3)^{-1}\eta^{-1}\cdot 2s\cdot(2\eta)^{-1}
= s/(8\eta^5)$. Also
$$
a_0P_d(\sigma n;a)
 =\frac1\eta\,(-iC_d aD^{-s})
 =-i\,\frac{A_d(\eta,\sigma)}{\eta}.
\tag{3.15}
$$
Inserting (3.14)--(3.15) into (3.4) yields (3.5). The equality of the two expressions for $B_s^{(d)}$ in (0.9) is the elementary algebraic identity
$$
D\left(\sigma^2+d a^2\right)
 +s\,a^2\left(3\sigma^2+d a^2\right)
 =\sigma^4+\frac{5d+1}{8\eta^2}\sigma^2+\frac{d(d-1)}{32\eta^4}
 \quad(a^2=1/(4\eta^2),\ s=(d+1)/2).
\tag{3.16}
$$
$\square$

---

## 4. Proof of Theorem 0.1 and the corollaries

Let
$$
J(\tau):=\frac{1}{(2\pi)^d}\int_{\mathbb R^d}
 A(|q|)\,e^{i\tau(\sigma n\cdot q+h(|q|))}\,dq
\tag{4.1}
$$
be the Abel-regularized full integral. Since $h(r)=\sqrt{\eta^2+r}-\eta$,
$$
e^{i\tau\eta}e^{i\tau h(|q|)}A(|q|)
 =e^{i\tau\sqrt{\eta^2+|q|}}\frac{1}{\sqrt{\eta^2+|q|}},
\tag{4.2}
$$
whose imaginary part is the integrand of (0.3). Hence
$$
F^{(d)}_{1,\eta,\sigma}(\tau;n)
 =\operatorname{Im}\!\left(e^{i\tau\eta}J(\tau)\right).
\tag{4.3}
$$

Choose $\chi$ as in Lemma 3.1 and split $J=J_\chi+J_{\mathrm{ext}}$. By Lemma 2.1 (with $m=0$ and $\psi=h$), $J_{\mathrm{ext}}(\tau)=O(\tau^{-N})$ for every $N$; choosing $N\ge d+2$ and using Lemma 3.1 gives
$$
J(\tau)
 =-i\,\frac{A_d(\eta,\sigma)}{\eta}\,\tau^{-d}
 +B_s^{(d)}(\eta,\sigma)\,\tau^{-d-1}
 +O\!\left(\tau^{-d-2}\right).
\tag{4.4}
$$
Now multiply by $e^{i\tau\eta}$ and take the imaginary part. Since
$$
\operatorname{Im}\!\left(e^{i\theta}(-iL)\right)=-L\cos\theta,
\qquad
\operatorname{Im}\!\left(e^{i\theta}B\right)=B\sin\theta
\quad(L,B\in\mathbb R),
\tag{4.5}
$$
formula (4.4) yields (0.10). This proves Theorem 0.1. $\square$

### Proof of Corollary 0.2

Divide (0.10) by $\tau^{-d}$:
$$
\tau^dF^{(d)}_{1,\eta,\sigma}(\tau;n)
 =-\frac{A_d(\eta,\sigma)}{\eta}\cos(\eta\tau)
 +\frac{B_s^{(d)}(\eta,\sigma)}{\tau}\sin(\eta\tau)
 +O(\tau^{-2}).
\tag{4.6}
$$
Since $\eta>0$, $\cos(\eta\tau)$ attains values arbitrarily close to $+1$ and $-1$ along sequences $\tau\to\infty$, and equals $0$ at $\tau=(k+\tfrac12)\pi/\eta$. Hence the limsup of the absolute value is $A_d/\eta$ and the liminf is $0$. $\square$

### Proof of Corollary 0.3

Insert $p=\kappa_*q$, $\tau=tc\kappa_*$, $\eta\tau=\mu ct$, and (0.4)--(0.5) into (0.10):
$$
K^{(s)}_{1,t}(tv n)
 =\frac{\kappa_*^{\,d-1}}{c}
 \left[
 -\frac{A_d(\eta,\sigma)}{\eta}\frac{\cos(\mu ct)}{(tc\kappa_*)^d}
 +B_s^{(d)}(\eta,\sigma)\frac{\sin(\mu ct)}{(tc\kappa_*)^{d+1}}
 \right]
 +O\!\left(t^{-(d+2)}\right),
\tag{4.7}
$$
which is (0.12). The simplified leading coefficient follows from
$\kappa_*^{d-1}c^{-1}(tc\kappa_*)^{-d}=(\kappa_* c^{d+1}t^d)^{-1}$. $\square$

---

## 5. Numerical verification

`verify.py` is deterministic, uses `mpmath` only, and checks:

1. The two expressions for $A_d$ in (0.8), positivity of $A_d$ and $B_s^{(d)}$, and the algebraic identity (3.16) relating the two expressions for $B_s^{(d)}$ in (0.9).
2. The Taylor coefficients (3.2)--(3.3) by high-precision numerical differentiation, and the Poisson derivative formulas (1.5)--(1.6).
3. The physical scaling relation (0.12).
4. Direct oscillatory quadrature of the radial Bessel representation
$$
F^{(d)}_{1,\eta,\sigma}(\tau;n)
 =\operatorname{Im}\!\left[
 e^{i\tau\eta}\frac{(2\pi)^{-d/2}(\tau\sigma)^{1-d/2}}{}
 \int_0^\infty r^{d/2}J_{d/2-1}(\tau\sigma r)\,
 \frac{e^{i\tau h(r)}}{\sqrt{\eta^2+r}}\,dr
 \right],
\tag{5.1}
$$
with the smooth cutoff $\chi_{R,6}(r)=e^{-(r/R)^6}$. Since $\chi_{R,6}(r)=1+O(r^6)$ near $r=0$, the near-origin difference contributes $O(\tau^{-d-6})$ by Lemma 2.2, while the region bounded away from $0$ is $O(\tau^{-N})$ by the dyadic argument of Lemma 2.1; hence this cutoff does not change the terms through order $\tau^{-(d+2)}$. It integrates over $r\in[0,2]$ with $R=1$; the tail at $r=2$ is $e^{-64}$. For $d=2,3,4$ it verifies that the residual after the leading term scales like $\tau^{-(d+1)}$ and the residual after both terms scales like $\tau^{-(d+2)}$.
5. Sharp oscillation samples at $\tau\in\{10\pi,11\pi,10.5\pi\}$ for $d=2,\eta=1,\sigma=2$: $\tau^dF$ approaches $-A_d/\eta$ when $\cos(\eta\tau)=1$, $+A_d/\eta$ when $\cos(\eta\tau)=-1$, and is $O(\tau^{-1})$ when $\cos(\eta\tau)=0$.

The saved output in `verify_output.txt` ends with `ALL CHECKS PASSED`. Numerical checks corroborate the analytic theorem; they are not used as a substitute for the proof.

---

## 6. Scope and limitations

- This report treats only the free linear fractional Klein--Gordon equation, at order $\alpha=1$, in dimensions $d\ge2$, and only the **sine propagator** with multiplier $\sin(t\omega_1(p))/\omega_1(p)$ in the subluminal exterior regime $\sigma>1/(2\eta)$.
- The regime $\sigma\le1/(2\eta)$ is not treated. For $0<\sigma<1/(2\eta)$, the phase $\sigma n\cdot q+h(|q|)$ has a real stationary point, so the asymptotic behavior is different (stationary-phase type); at $\sigma=1/(2\eta)$ the stationary point is degenerate. These cases are outside this report.
- Only the leading and first subleading exterior terms are given, with an $O(\tau^{-(d+2)})$ remainder; no closed numerical value of the remainder constant is claimed. The explicit coefficients $A_d$ and $B_s^{(d)}$ may blow up as $D\downarrow0$ (i.e. as $\sigma\downarrow1/(2\eta)$), as expected from the loss of uniformity near the stationary-point boundary.
- Other orders $\alpha\ne1$, the cosine kernel (archived), other initial-data normalizations, potentials, nonlinearities, quantization, and higher-order tail coefficients are not claimed. The $d=1$ sine kernel is not stated or verified here, although the same method is expected to adapt.
- No literature-priority claim is made.
