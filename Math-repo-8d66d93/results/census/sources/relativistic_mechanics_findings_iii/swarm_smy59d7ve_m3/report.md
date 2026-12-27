# Fixed-base fractional Noether theorem for proper-time Caputo actions of order $1<\alpha<2$

Member `m3`, swarm `smy59d7ve`.

This report settles the order-$1<\alpha<2$ part of the open problem
**Fractional Noether theorem with fixed base** left open by the archived
report `smy587bzq/m3` (which treated $0<\alpha<1$).  For a general
proper-time Caputo action of order $1<\alpha<2$ we prove:

1. the second-order trace integration-by-parts identity and the general
   on-shell Noether identity;
2. the boundary identity for any constant affine target-space symmetry
   (translations, Lorentz generators, etc.);
3. the exact two-parameter kernel of the right Riemann--Liouville
   derivative $D_{b-}^{\alpha}$ and the resulting two-component
   nonlocal cyclic charge, its terminal-singularity dichotomy and its
   initial-jet inversion;
4. the fixed-base proper-time translation law
   $L(b)-L(a)-\int_a^b L_t=h_b\cdot x''(b)-h'_b\cdot x'(b)+h'_a\cdot x'(a)$,
   including the genuine terminal derivative term $-h'_b\cdot x'(b)$
   which does **not** occur in the $0<\alpha<1$ theorem, and the
   smooth-momentum corollary $L(b)-L(a)=h'_a\cdot x'(a)$ for autonomous
   $L$.

All identities are proved from the Caputo and right Riemann--Liouville
definitions.  No archived theorem is re-proved; no literature-priority
claim is made.

---

## 0. Conventions, trace lemma, and Euler--Lagrange equation

Let $1<\alpha<2$ and set
$$
\beta:=2-\alpha\in(0,1).
$$
For a finite interval $a<b$ and a locally integrable scalar or vector
function $f$,
$$
I_{a+}^{\gamma}f(t)=\frac1{\Gamma(\gamma)}
  \int_a^t (t-s)^{\gamma-1}f(s)\,ds,\qquad
I_{b-}^{\gamma}f(t)=\frac1{\Gamma(\gamma)}
  \int_t^b (s-t)^{\gamma-1}f(s)\,ds ,
\quad \gamma>0 .
\tag{0.1}
$$
The left Caputo derivative of order $\alpha$ on the Sobolev space
$W^{2,1}(a,b)$ is
$$
{}^C D_{a+}^{\alpha}f(t)=I_{a+}^{\beta}f''(t)
 =\frac1{\Gamma(\beta)}\int_a^t(t-s)^{\beta-1}f''(s)\,ds ,
\tag{0.2}
$$
and the right Riemann--Liouville (RL) derivative of order $\alpha$ is
defined distributionally by
$$
D_{b-}^{\alpha}p(t)
 =\frac{d^2}{dt^2}\,I_{b-}^{\beta}p(t).
\tag{0.3}
$$
Here derivatives act in $\mathcal D'(a,b)$ with
$\langle T',\varphi\rangle=-\langle T,\varphi'\rangle$.
We write $W^{m,1}(a,b)$ for the usual one-dimensional Sobolev space.
In one dimension $W^{2,1}(a,b)\subset C^1([a,b])$ and
$W^{3,1}(a,b)\subset C^2([a,b])$; all traces below are the continuous
extensions to the endpoints.

For an $L^1$ function $p$, put
$$
h(t):=I_{b-}^{\beta}p(t).
\tag{0.4}
$$
If $h\in W^{2,1}(a,b)$ we write
$$
h_\tau=\lim_{t\to\tau}h(t),\qquad
h'_\tau=\lim_{t\to\tau}h'(t),\qquad \tau\in\{a,b\}.
\tag{0.5}
$$
(The limits exist because $h,h'$ have continuous representatives.)
Notice that $h''=D_{b-}^{\alpha}p$ a.e. when $h\in W^{2,1}(a,b)$.

### Lemma 0.1 (Second-order trace integration by parts)

Let $p\in L^1(a,b)$ and assume that $h=I_{b-}^{\beta}p$ belongs to
$W^{2,1}(a,b)$.  Then for every $\eta\in W^{2,1}(a,b)$ (in particular
for every $\eta\in C^2([a,b])$),
$$
\boxed{\;
\int_a^b p(t)\,{}^C D_{a+}^{\alpha}\eta(t)\,dt
 =\Big[h(t)\cdot\eta'(t)-h'(t)\cdot\eta(t)\Big]_a^b
  +\int_a^b \eta(t)\cdot D_{b-}^{\alpha}p(t)\,dt ,
\;}
\tag{0.6}
$$
where $[F]_a^b=F(b)-F(a)$.  Explicitly, the boundary term is
$$
h_b\cdot\eta'(b)-h'_b\cdot\eta(b)
 -h_a\cdot\eta'(a)+h'_a\cdot\eta(a).
\tag{0.7}
$$
All integrals in (0.6) are absolutely convergent.

**Proof.**  By (0.2) and Fubini,
$$
\begin{aligned}
\int_a^b p(t)\,{}^C D_{a+}^{\alpha}\eta(t)\,dt
 &=\int_a^b p(t)\,I_{a+}^{\beta}\eta''(t)\,dt \\
 &=\frac1{\Gamma(\beta)}\int_a^b\eta''(s)
   \left(\int_s^b(t-s)^{\beta-1}p(t)\,dt\right)ds \\
 &=\int_a^b h(s)\,\eta''(s)\,ds .
\end{aligned}
\tag{0.8}
$$
The interchange is justified absolutely because
$k(r)=r^{\beta-1}\mathbf 1_{(0,\infty)}(r)$ is in $L^1(0,b-a)$ and
$\eta''\in L^1(a,b)$; Young's convolution inequality gives
$k*|\eta''|\in L^1$ and hence
$\int_a^b |p(t)|\,(I_{a+}^{\beta}|\eta''|)(t)\,dt<\infty$.
Since $h\in W^{2,1}$ and $\eta\in W^{2,1}$, ordinary integration by
parts twice is valid:
$$
\int_a^b h\,\eta''\,dt
 =\Big[h\eta'-h'\eta\Big]_a^b+\int_a^b h''\eta\,dt .
\tag{0.9}
$$
Because $h''=D_{b-}^{\alpha}p$ a.e., (0.8)--(0.9) yield (0.6).
$\square$

### Weak Euler--Lagrange equation and on-shell identity

Let $L(t,x,q)$ be a Lagrangian, $C^1$ in $(x,q)$ along the curve, with
$x$ taking values in a finite-dimensional real vector space and $q$
in its dual (or identify both using an inner product; the proof is
componentwise).  Consider the proper-time Caputo action
$$
S[x]=\int_a^b L\!\left(\tau,x(\tau),{}^C D_{a+}^{\alpha}x(\tau)\right)d\tau .
\tag{0.10}
$$
For a curve $x\in W^{2,1}(a,b)$ put
$$
q(\tau):={}^C D_{a+}^{\alpha}x(\tau),\qquad
p(\tau):=L_q\!\left(\tau,x(\tau),q(\tau)\right),
\qquad
h(\tau):=I_{b-}^{\beta}p(\tau).
\tag{0.11}
$$
We assume throughout that
$$
p\in L^1(a,b),\qquad
L_x(\cdot,x(\cdot),q(\cdot))\in L^1(a,b),\qquad
h\in W^{2,1}(a,b).
\tag{H}
$$
For compactly supported $\eta\in C_c^\infty(a,b)$, variation gives
$\delta S=\int_a^b[L_x\cdot\eta+p\cdot{}^C D_{a+}^{\alpha}\eta]\,d\tau$,
and the boundary term in (0.6) vanishes.  Hence stationarity is the
weak Euler--Lagrange equation
$$
L_x(\tau,x(\tau),q(\tau))+D_{b-}^{\alpha}p(\tau)=0
\quad\text{in }\mathcal D'(a,b).
\tag{0.12}
\]
Combining (0.12) with (0.6), every stationary curve satisfies the
**on-shell identity**
$$
\boxed{\;
\int_a^b\!\Big[L_x\cdot\eta+p\cdot{}^C D_{a+}^{\alpha}\eta\Big]d\tau
 =\Big[h\cdot\eta'-h'\cdot\eta\Big]_a^b
\;}
\tag{0.13}
$$
for every $\eta\in W^{2,1}(a,b)$.

---

## 1. Affine symmetries and the two-parameter cyclic charge

### Theorem 1.1 (Affine target-space symmetries, order $1<\alpha<2$)

Assume (H) and let $x$ be stationary.  Let $M$ be a constant linear map
(on the target space) and $c$ a constant vector such that the
pointwise symmetry condition
$$
L_x(t,x,q)\cdot(Mx+c)+L_q(t,x,q)\cdot Mq=0
\qquad\text{for all }(t,x,q)
\tag{1.1}
$$
holds.  Then
$$
\boxed{\;
h_b\cdot Mx'(b)-h'_b\cdot(Mx(b)+c)
 =h_a\cdot Mx'(a)-h'_a\cdot(Mx(a)+c).
\;}
\tag{1.2}
$$

**Proof.**  Since $M$ and $c$ are constant,
$c''=0$ and $M$ commutes with $I_{a+}^{\beta}$ and $d^2/dt^2$.
Therefore
$$
{}^C D_{a+}^{\alpha}(Mx+c)=M\,{}^C D_{a+}^{\alpha}x=Mq
\quad\text{a.e.}
\tag{1.3}
$$
Put $\eta(\tau)=Mx(\tau)+c\in W^{2,1}(a,b)$ in the on-shell identity
(0.13).  The bulk integrand equals the left side of (1.1) evaluated on
$(\tau,x(\tau),q(\tau))$, hence vanishes pointwise a.e.  What remains
is (1.2).  $\square$

### Remark 1.2 (Poincaré specialisation)

On Minkowski space $x=(x^0,\ldots,x^d)$ with metric
$\eta_{\mu\nu}$, spacetime translations are $c^\mu$ ($M=0$) and
infinitesimal Lorentz transformations are
$M^\mu{}_\nu$ with
$\eta_{\mu\rho}M^\rho{}_\nu+\eta_{\nu\rho}M^\rho{}_\mu=0$.
Theorem 1.1 gives
$$
h_{b,\mu}M^\mu{}_\nu x^\nu(b)-h'_{b,\mu}(M^\mu{}_\nu x^\nu(b)+c^\mu)
 =h_{a,\mu}M^\mu{}_\nu x^\nu(a)-h'_{a,\mu}(M^\mu{}_\nu x^\nu(a)+c^\mu).
\tag{1.4}
$$
Only the cyclic translations of Theorem 1.3 below give an interior
proper-time charge; Lorentz generators remain boundary identities.

### Lemma 1.3 (Two-dimensional kernel of $D_{b-}^{\alpha}$)

Let $1<\alpha<2$ and $u\in L^1(a,b)$.  Then
$$
D_{b-}^{\alpha}u=0\quad\text{in }\mathcal D'(a,b)
\tag{1.5}
$$
if and only if there exist constants $A,B\in\mathbb R$ such that
$$
\boxed{\;
u(\tau)=A\,\frac{(b-\tau)^{\alpha-2}}{\Gamma(\alpha-1)}
        +B\,\frac{(b-\tau)^{\alpha-1}}{\Gamma(\alpha)}
\qquad\text{a.e. }\tau\in(a,b).
\;}
\tag{1.6}
$$
Equivalently,
$I_{b-}^{\beta}u(\tau)=A+B(b-\tau)$.

**Proof.**  Let $H=I_{b-}^{\beta}u\in L^1(a,b)$.  By (0.3),
$D_{b-}^{\alpha}u=H''$ distributionally.  Thus $H''=0$ in
$\mathcal D'(a,b)$; in one dimension this means that $H$ coincides
a.e. with an affine function, i.e.
$H(\tau)=A+B(b-\tau)$ a.e. for some $A,B\in\mathbb R$.

To recover $u$, note that for $\gamma\in(0,1)$ the right RL
derivative $D_{b-}^{\gamma}f=-d/dt\,I_{b-}^{1-\gamma}f$ is a left
inverse of $I_{b-}^{\gamma}$ on $L^1$:
$$
D_{b-}^{\gamma}I_{b-}^{\gamma}u
 =-\frac{d}{dt}I_{b-}^{1-\gamma}I_{b-}^{\gamma}u
 =-\frac{d}{dt}I_{b-}^{1}u
 =-\frac{d}{dt}\int_t^b u(s)\,ds=u(t)\quad\text{a.e.}
\tag{1.7}
$$
Take $\gamma=\beta=2-\alpha$; then $D_{b-}^{\beta}=D_{b-}^{2-\alpha}$.
Using the beta integral (or
$I_{b-}^{\alpha-1}(b-t)^m=\Gamma(m+1)\Gamma(m+\alpha)^{-1}(b-t)^{m+\alpha-1}$
and differentiating), one obtains
$$
D_{b-}^{2-\alpha}1
 =\frac{(b-t)^{\alpha-2}}{\Gamma(\alpha-1)},\qquad
D_{b-}^{2-\alpha}(b-t)
 =\frac{(b-t)^{\alpha-1}}{\Gamma(\alpha)} .
\tag{1.8}
$$
Therefore
$u=D_{b-}^{\beta}H
 =A(b-t)^{\alpha-2}/\Gamma(\alpha-1)
  +B(b-t)^{\alpha-1}/\Gamma(\alpha)$ a.e.
Both powers belong to $L^1(a,b)$ because $\alpha-2\in(-1,0)$ and
$\alpha-1\in(0,1)$.

Conversely, direct beta integration gives
$$
I_{b-}^{\beta}\!\left[\frac{(b-t)^{\alpha-2}}{\Gamma(\alpha-1)}\right]=1,
\qquad
I_{b-}^{\beta}\!\left[\frac{(b-t)^{\alpha-1}}{\Gamma(\alpha)}\right]=b-t ,
\tag{1.9}
$$
so the right side of (1.6) has $H=A+B(b-t)$, whose second derivative
vanishes.  $\square$

### Theorem 1.4 (Cyclic coordinate: two nonlocal charges)

Assume (H), let $x$ be stationary, and let $e$ be a constant vector
such that
$$
e\cdot L_x(t,x,q)=0\qquad\text{for all }(t,x,q).
\tag{1.10}
$$
Put $u(\tau):=e\cdot p(\tau)$ and $H(\tau):=I_{b-}^{\beta}u(\tau)$.
Then:

1. $H$ is affine: there are constants $A,B\in\mathbb R$ such that
   $$
   \boxed{\;H(\tau)=A+B(b-\tau),\qquad \tau\in[a,b],\;}
   \tag{1.11}
   $$
   with $A=H_b$ and $B=-H'_b=-H'_a$.  In particular both
   $A=H(\tau)+(b-\tau)H'(\tau)$ and $B=-H'(\tau)$ are independent of
   $\tau\in(a,b)$.
2. The momentum component has the exact profile
   $$
   \boxed{\;
   u(\tau)=A\,\frac{(b-\tau)^{\alpha-2}}{\Gamma(\alpha-1)}
           +B\,\frac{(b-\tau)^{\alpha-1}}{\Gamma(\alpha)}
   \qquad\text{a.e.}
   \;}
   \tag{1.12}
   $$
3. Write $d:=b-a>0$.  The function $u$ is smooth near $a$, and its
   initial jet is
   $$
   \begin{aligned}
   u(a+)&=A\,\frac{d^{\alpha-2}}{\Gamma(\alpha-1)}
         +B\,\frac{d^{\alpha-1}}{\Gamma(\alpha)},\\
   u'(a+)&=-A\,\frac{d^{\alpha-3}}{\Gamma(\alpha-2)}
           -B\,\frac{d^{\alpha-2}}{\Gamma(\alpha-1)} .
   \end{aligned}
   \tag{1.13}
   $$
   The coefficient matrix has determinant
   $$
   -\frac{d^{2\alpha-4}}{\Gamma(\alpha)\Gamma(\alpha-1)}\neq0 ,
   \tag{1.14}
   $$
   so the initial jet $(u(a+),u'(a+))$ determines $(A,B)$ uniquely.
4. **Bounded-terminal dichotomy.**  $u$ is bounded in a left
   neighbourhood of $b$ if and only if $A=0$.  In that case
   $$
   u(\tau)=B\,\frac{(b-\tau)^{\alpha-1}}{\Gamma(\alpha)},\qquad
   B=\Gamma(\alpha)(b-a)^{1-\alpha}u(a+),
   \tag{1.15}
   $$
   and $u(\tau)\to0$ as $\tau\uparrow b$.  If $A\neq0$, then
   $$
   u(\tau)\sim\frac{A}{\Gamma(\alpha-1)}(b-\tau)^{\alpha-2}
   \qquad(\tau\uparrow b),
   \tag{1.16}
   $$
   which diverges but remains in $L^1$ because $\alpha-2>-1$.
   In particular no nonzero solution of (1.12) has a finite nonzero
   terminal limit.

**Proof.**  Contracting the Euler--Lagrange equation (0.12) with $e$
and using (1.10) gives $D_{b-}^{\alpha}u=0$ in $\mathcal D'(a,b)$.
Since $u=e\cdot p\in L^1$ and $H=e\cdot h\in W^{2,1}$ by (H),
Lemma 1.3 gives (1.12) and $H(\tau)=A+B(b-\tau)$; evaluating at the
endpoints gives $A=H_b$ and $H'(\tau)=-B$, so $B=-H'_b$.
The initial jet formulas (1.13) are obtained by differentiating (1.12)
at $\tau=a$; the determinant is computed from
$\Gamma(\alpha)=(\alpha-1)\Gamma(\alpha-1)$ and
$\Gamma(\alpha-2)=\Gamma(\alpha-1)/(\alpha-2)$:
$$
\det
\begin{pmatrix}
d^{\alpha-2}/\Gamma(\alpha-1)&d^{\alpha-1}/\Gamma(\alpha)\\
-d^{\alpha-3}/\Gamma(\alpha-2)&-d^{\alpha-2}/\Gamma(\alpha-1)
\end{pmatrix}
=-\frac{d^{2\alpha-4}}{\Gamma(\alpha)\Gamma(\alpha-1)}\neq0 .
$$
For the dichotomy, if $|u|\le M$ on $(b-\delta,b)$, then
$$
|H(t)|\le \frac{M}{\Gamma(\beta)}
 \int_t^b(s-t)^{\beta-1}\,ds
 =\frac{M(b-t)^{\beta}}{\Gamma(\beta+1)}
 \longrightarrow0\qquad(t\uparrow b),
\tag{1.17}
$$
so $A=H_b=0$.  Conversely $A=0$ in (1.12) gives a bounded profile
with the stated limit.  Formula (1.15) follows by evaluating (1.12)
at $\tau=a$.  If $A\neq0$, (1.16) is immediate.  $\square$

### Remark 1.5 (Sharp order contrast with $0<\alpha<1$)

In the archived $0<\alpha<1$ theorem (`smy587bzq/m3`, Theorem 1.2),
$I_{b-}^{1-\alpha}(e\cdot p)$ is a single constant $Q$ and boundedness
of $e\cdot p$ near $b$ forces $Q=0$ and $e\cdot p\equiv0$ a.e.
Here, for $1<\alpha<2$, the kernel is two-dimensional
($A,B$); boundedness near $b$ only forces $A=0$, while the second
charge $B$ can be nonzero with the bounded profile
$(b-\tau)^{\alpha-1}/\Gamma(\alpha)\to0$.  This is the exact order
$1<\alpha<2$ counterpart of the archived terminal-singularity
dichotomy, and it is the reason the cyclic translation has two
charges rather than one.

---

## 2. Proper-time parameter translations with fixed base

Target-space translations must be distinguished from translations of
the proper-time parameter.  With $a$ fixed, an infinitesimal parameter
translation of $x$ is represented by $\eta=x'$; its Caputo derivative
contains a singular initial term.

### Lemma 2.1 (Caputo derivative of $x'$ for $1<\alpha<2$)

Let $x\in W^{3,1}(a,b)$ and $q={}^C D_{a+}^{\alpha}x$.  Then, a.e. on
$(a,b)$,
$$
\boxed{\;
{}^C D_{a+}^{\alpha}x'(\tau)
 =q'(\tau)-\frac{x''(a)}{\Gamma(2-\alpha)}(\tau-a)^{1-\alpha}.
\;}
\tag{2.1}
$$

**Proof.**  Put $\beta=2-\alpha$ and write
$x''(s)=x''(a)+\int_a^s x'''(r)\,dr$.  The semigroup property of
fractional integrals gives
$$
q(t)=I_{a+}^{\beta}x''(t)
 =\frac{x''(a)}{\Gamma(\beta+1)}(t-a)^{\beta}
   +I_{a+}^{\beta+1}x'''(t)
 =\frac{x''(a)}{\Gamma(3-\alpha)}(t-a)^{2-\alpha}
   +I_{a+}^{3-\alpha}x'''(t).
\tag{2.2}
$$
Differentiating and using
$\Gamma(\beta+1)=\beta\Gamma(\beta)$ and
$\frac{d}{dt}I_{a+}^{\beta+1}x'''=I_{a+}^{\beta}x'''$ (valid because
$\beta+1=3-\alpha>1$) yields
$$
q'(t)=\frac{x''(a)}{\Gamma(2-\alpha)}(t-a)^{1-\alpha}
      +I_{a+}^{2-\alpha}x'''(t).
\tag{2.3}
$$
Since $(x')''=x'''$, the last term is
${}^C D_{a+}^{\alpha}x'(t)$, proving (2.1).  $\square$

### Theorem 2.2 (Fixed-base parameter-translation identity)

Let $x\in W^{3,1}(a,b)$ be a stationary curve of (0.10) satisfying
(H), and assume in addition that
$$
L_t(\cdot,x(\cdot),q(\cdot))\in L^1(a,b),\qquad
p\,q'\in L^1(a,b),
\tag{2.4}
$$
and that the initial trace integral
$$
\frac1{\Gamma(2-\alpha)}
 \int_a^b |p(t)|\,(t-a)^{1-\alpha}\,dt<\infty ,
\tag{2.5}
$$
so that
$$
h_a=\frac1{\Gamma(2-\alpha)}
 \int_a^b p(t)\,(t-a)^{1-\alpha}\,dt .
\tag{2.6}
$$
Then, with $L(\tau)=L(\tau,x(\tau),q(\tau))$ and
$L_t(\tau)=\partial_tL(\tau,x(\tau),q(\tau))$,
$$
\boxed{\;
L(b)-L(a)-\int_a^b L_t(\tau)\,d\tau
 =h_b\cdot x''(b)-h'_b\cdot x'(b)+h'_a\cdot x'(a).
\;}
\tag{2.7}
$$

**Proof.**  Apply the on-shell identity (0.13) with
$\eta=x'\in W^{2,1}(a,b)$ (indeed $(x')''=x'''\in L^1$):
$$
\int_a^b\!\Big[L_x\cdot x'+p\cdot{}^C D_{a+}^{\alpha}x'\Big]d\tau
 =h_b\cdot x''(b)-h'_b\cdot x'(b)
  -h_a\cdot x''(a)+h'_a\cdot x'(a).
\tag{2.8}
$$
By Lemma 2.1 and (2.6),
$$
\begin{aligned}
\int_a^b p\cdot{}^C D_{a+}^{\alpha}x'\,d\tau
 &=\int_a^b p\cdot q'\,d\tau
  -x''(a)\cdot\frac1{\Gamma(2-\alpha)}
     \int_a^b p(t)(t-a)^{1-\alpha}\,dt \\
 &=\int_a^b p\cdot q'\,d\tau-x''(a)\cdot h_a .
\end{aligned}
\tag{2.9}
$$
On the other hand, the chain rule along the curve and
$p=L_q$ give
$$
\frac{d}{d\tau}L(\tau)
 =L_t(\tau)+L_x\cdot x'+p\cdot q'\quad\text{a.e.},
\tag{2.10}
$$
hence
$$
\int_a^b\!\Big[L_x\cdot x'+p\cdot q'\Big]d\tau
 =L(b)-L(a)-\int_a^b L_t(\tau)\,d\tau .
\tag{2.11}
$$
Substituting (2.9) and (2.11) into (2.8), the terms
$-x''(a)\cdot h_a$ on both sides cancel and give exactly (2.7).
$\square$

### Corollary 2.3 (Bounded and smooth momenta)

Assume the hypotheses of Theorem 2.2.

1. If $p$ is bounded in a left neighbourhood of $b$, then $h_b=0$
   (by (1.17)) and
   $$
   L(b)-L(a)-\int_a^b L_t\,d\tau
    =-h'_b\cdot x'(b)+h'_a\cdot x'(a).
   \tag{2.12}
   $$
2. If in addition $p\in C^1([a,b])$, then necessarily $p(b)=0$ and
   $$
   h_b=0,\qquad h'_b=0,\qquad
   h'_a=I_{b-}^{2-\alpha}p'(a)
   =\frac1{\Gamma(2-\alpha)}
     \int_a^b(s-a)^{1-\alpha}p'(s)\,ds .
   \tag{2.13}
   $$
   Consequently
   $$
   \boxed{\;
   L(b)-L(a)-\int_a^b L_t\,d\tau=h'_a\cdot x'(a).
   \;}
   \tag{2.14}
   $$
3. If in particular $L$ is autonomous, $L=L(x,q)$, then $L_t=0$,
   $q(a+)=0$ for $x\in W^{3,1}$, and
   $$
   \boxed{\;L(x(b),q(b))=L(x(a),0)+h'_a\cdot x'(a).\;}
   \tag{2.15}
   $$

**Proof.**  Part 1 is (2.7) with $h_b=0$.  For part 2, since
$p\in C^1([a,b])$ and $p(b)=p_b$, integration by parts in the
definition of $h$ gives
$$
h(t)=\frac{p_b(b-t)^{\beta}}{\Gamma(\beta+1)}
     -I_{b-}^{\beta+1}p'(t)
 =\frac{p_b(b-t)^{\beta}}{\Gamma(\beta+1)}
  +O\bigl((b-t)^{\beta+1}\bigr).
\tag{2.16}
$$
If $p_b\neq0$, then
$h(t)\sim p_b(b-t)^{\beta}/\Gamma(\beta+1)$ with
$0<\beta<1$, so $h'(t)\to\pm\infty$ as $t\uparrow b$, contradicting
the existence of the finite trace $h'_b$ (which follows from
$h\in W^{2,1}$).  Hence $p_b=0$.  Then
$h(t)=-I_{b-}^{\beta+1}p'(t)$ and
$h'(t)=I_{b-}^{\beta}p'(t)$; continuity of $p'$ yields (2.13),
including $h'_b=\lim_{t\uparrow b}I_{b-}^{\beta}p'(t)=0$.
Finally $q(a+)=\lim_{t\downarrow a}I_{a+}^{\beta}x''(t)=0$ because
$x''$ is continuous at $a$ and $\beta>0$.  $\square$

### Remark 2.4 (What changed from $0<\alpha<1$)

For $0<\alpha<1$ the archived theorem (`smy587bzq/m3`,
Theorem 2.1 and Corollary 2.2) gives
$L(b)-L(a)-\int L_t=h_b\cdot x'(b)$, and a continuous momentum at
$b$ forces $h_b=0$, leaving no terminal term.  For $1<\alpha<2$:
- the boundary term involves **three** traces,
  $h_b\cdot x''(b)$, $-h'_b\cdot x'(b)$, and $h'_a\cdot x'(a)$;
- boundedness of $p$ only kills $h_b$, not $h'_b$;
- even for $p\in C^1([a,b])$, the initial nonlocal term
  $h'_a\cdot x'(a)$ remains, so an autonomous extremal need not
  satisfy the endpoint equality $L(b)=L(a)$;
- the singular Caputo initial term in Lemma 2.1 cancels
  $h_a\cdot x''(a)$ exactly, which is a genuine $1<\alpha<2$
  second-order effect.

The example in Section 3.2 shows that $-h'_b\cdot x'(b)$ is nonzero
for a bounded continuous $p$ that is not $C^1$ at $b$, while Section
3.3 constructs a smooth autonomous nonconstant extremal with
$h'_a\cdot x'(a)\neq0$.

---

## 3. Explicit sharpness examples

### 3.1 Two-parameter cyclic charge and future-endpoint dependence

Let $n=2$, $c=e_1$, $a<b$, and choose $A,B\in\mathbb R$.  Set
$$
F_b(t)=A\,\frac{(b-t)^{\alpha-2}}{\Gamma(\alpha-1)}
      +B\,\frac{(b-t)^{\alpha-1}}{\Gamma(\alpha)},\qquad
L(t,x,q)=F_b(t)\,q_1 .
\tag{3.1}
$$
Then $L_x=0$, $p=(F_b,0)$, and
$I_{b-}^{\beta}F_b(t)=A+B(b-t)$.  Hence $D_{b-}^{\alpha}F_b=0$ and
every sufficiently regular curve is stationary:
$L_x+D_{b-}^{\alpha}p=0$.  The cyclic theorem gives the two charges
$A=H_b$ and $B=-H'_b$.

For $A=0$ the momentum profile
$F_b(t)=B(b-t)^{\alpha-1}/\Gamma(\alpha)$ is bounded and vanishes at
$b$, with
$$
B=\Gamma(\alpha)(b-a)^{1-\alpha}F_b(a).
\tag{3.2}
$$
Thus for fixed initial value $F_b(a)$ the conserved charge $B$ scales
as $(b-a)^{1-\alpha}$ and changes with the future endpoint $b$
(nonremovable endpoint dependence).  For $A\neq0$,
$F_b(t)\sim A(b-t)^{\alpha-2}/\Gamma(\alpha-1)$ is the integrable
terminal power singularity allowed by Theorem 1.4.

Fixing $d=b-a$ and $F_b(a)=F_0$, the set of pairs $(A,B)$ satisfying
(1.13) with the same initial value $F_0$ is one-dimensional: for any
$A$,
$$
B=\frac{\Gamma(\alpha)}{d^{\alpha-1}}
 \left(F_0-\frac{A d^{\alpha-2}}{\Gamma(\alpha-1)}\right).
\tag{3.3}
$$
Hence both charges are independent; for $1<\alpha<2$ an initial
momentum value alone does not determine a single conserved charge.

### 3.2 Nonautonomous parameter law with nonzero terminal trace $h'_b$

Take $a=0$, $b=1$,
$$
F_b(t)=\frac{(1-t)^{\alpha-1}}{\Gamma(\alpha)},\qquad
L(t,x,q)=F_b(t)\,q .
\tag{3.4}
$$
Here $p=F_b$ and
$I_{1-}^{\beta}F_b(t)=1-t$; so
$h_b=0$, $h'_b=-1$, $h_a=1$, $h'_a=-1$, and
$L_t=F_b'q$ is integrable for the curves below (indeed
$F_b'=-(1-t)^{\alpha-2}/\Gamma(\alpha-1)$).
For $x_1(t)=t^2/2$ one has
$q=t^{2-\alpha}/\Gamma(3-\alpha)$, $x_1'(0)=0$, $x_1'(1)=1$,
$x_1''(0)=x_1''(1)=1$, and a beta integral gives
$$
L(1)-L(0)-\int_0^1 L_t\,dt
 =-\int_0^1 F_b'(t)q(t)\,dt
 =\frac{\Gamma(3-\alpha)\Gamma(\alpha-1)}
        {\Gamma(\alpha-1)\Gamma(3-\alpha)}=1 .
\tag{3.5}
$$
The boundary side of (2.7) is
$h_b x_1''(1)-h'_b x_1'(1)+h'_a x_1'(0)=0+1+0=1$.
Here $h_a x_1''(0)=1$ is nonzero and cancels between the two sides
before (2.7) is written.

For $x_2(t)=v t+t^3/6$ one has
$q=t^{3-\alpha}/\Gamma(4-\alpha)$, $x_2'(0)=v$,
$x_2'(1)=v+1/2$, $x_2''(0)=0$, $x_2''(1)=1$, and
$$
L(1)-L(0)-\int_0^1 L_t\,dt
 =-\int_0^1 F_b'(t)q(t)\,dt=\frac12,
\tag{3.6}
$$
while the boundary side is
$0+1\cdot(v+1/2)+(-1)v=1/2$.  This shows that the terminal term
$-h'_b\cdot x'(b)$ is real and cannot be dropped even though $p$ is
bounded and $p(b)=0$.  For
$x_3=x_1+x_2$, both sides equal $3/2$.

### 3.3 Smooth autonomous nonconstant extremal with $h'_a x'(a)\neq0$

Take $a=0$, $b=1$ and
$$
q(t)=t^2(1-t)^2,\qquad
x(t)=v t+I_{0+}^{\alpha}q(t),\qquad v>0 .
\tag{3.7}
$$
Explicitly,
$$
x(t)=v t+\frac{2\,t^{\alpha+2}}{\Gamma(\alpha+3)}
 -\frac{12\,t^{\alpha+3}}{\Gamma(\alpha+4)}
 +\frac{24\,t^{\alpha+4}}{\Gamma(\alpha+5)},
\tag{3.8}
$$
and $x'(0)=v$, $x''(0)=0$, $x\in C^3([0,1])$, and $x'>0$ on $[0,1]$
because $q\ge0$ and $I_{0+}^{\alpha-1}q\ge0$.  Also
$q(0)=q'(0)=q(1)=q'(1)=0$.

In the variable $u=1-t$ we have
$q=u^2-2u^3+u^4$, so
$$
h(t)=I_{1-}^{\beta}q(t)
 =\frac{2(1-t)^{4-\alpha}}{\Gamma(5-\alpha)}
 -\frac{12(1-t)^{5-\alpha}}{\Gamma(6-\alpha)}
 +\frac{24(1-t)^{6-\alpha}}{\Gamma(7-\alpha)} .
\tag{3.9}
$$
Then
$$
-D_{1-}^{\alpha}q(t)
 =-\,h''(t)
 =-\frac{2(1-t)^{2-\alpha}}{\Gamma(3-\alpha)}
  +\frac{12(1-t)^{3-\alpha}}{\Gamma(4-\alpha)}
  -\frac{24(1-t)^{4-\alpha}}{\Gamma(5-\alpha)}
 =:F(t),
\tag{3.10}
$$
which is continuous on $[0,1]$.  Since $x$ is strictly increasing
from $0$ to $x(1)$, define $V$ on $[0,x(1)]$ by
$$
V(x(t))=\int_0^t F(r)\,x'(r)\,dr,\qquad V(0)=0 .
\tag{3.11}
$$
Then $V\in C^1$ and $V'(x(t))=F(t)$.  The autonomous Lagrangian
$$
L(x,q)=\frac12 q^2+V(x)
\tag{3.12}
$$
has $p=L_q=q$ and
$L_x+D_{1-}^{\alpha}p=V'(x(t))+D_{1-}^{\alpha}q=F(t)-F(t)=0$,
so $x$ is a genuine nonconstant stationary curve.  Since $p=q$ is
$C^1([0,1])$ with $p(1)=0$, Corollary 2.3 gives $h_b=h'_b=0$ and
(2.15) predicts
$$
L(1)-L(0)=h'_a\,x'(0)
 =v\left[-\frac{2}{\Gamma(4-\alpha)}
         +\frac{12}{\Gamma(5-\alpha)}
         -\frac{24}{\Gamma(6-\alpha)}\right].
\tag{3.13}
$$
Because $q(0)=q(1)=0$, $L(1)-L(0)=V(x(1))$.  Directly from (3.9)--(3.11),
$$
\begin{aligned}
V(x(1))
 &=\int_0^1 F(t)x'(t)\,dt
 =v\,h'_a
 -\sum_{m,n=2}^{4} c_m c_n\,
   \frac{\Gamma(m+1)\Gamma(n+1)}{\Gamma(m+n+1)},
\end{aligned}
\tag{3.14}
$$
with $(c_2,c_3,c_4)=(1,-2,1)$.  The finite double sum equals
$$
\frac16-\frac25+\frac{2}{15}+\frac15-\frac{4}{35}+\frac{1}{70}=0,
\tag{3.15}
$$
which proves (3.13) exactly.  This example also shows that (2.15) is
not a statement about constant extremals, and that $L(1)\neq L(0)$
when $h'_a x'(0)\neq0$.

---

## 4. Scope, limitations, and relation to archived work

### 4.1 What is proved

1. The second-order trace integration-by-parts identity (Lemma 0.1)
   and the general weak Euler--Lagrange/on-shell identity (0.13) for
   $1<\alpha<2$.
2. The affine target-space symmetry boundary identity (Theorem 1.1)
   and its Poincaré specialisation.
3. The exact two-dimensional kernel of $D_{b-}^{\alpha}$
   (Lemma 1.3), and the two-component cyclic nonlocal charge
   (Theorem 1.4), including its initial-jet inversion and the
   bounded-terminal dichotomy $A=0$.
4. The fixed-base proper-time translation identity (Theorem 2.2), its
   bounded and smooth-momentum corollaries (Corollary 2.3), and the
   autonomous endpoint law (2.15).
5. Explicit examples showing future-endpoint-dependent two-parameter
   cyclic charges, a nonzero terminal term $-h'_b x'(b)$, and a
   smooth autonomous nonconstant extremal satisfying
   $L(1)-L(0)=h'_a x'(0)$.

### 4.2 What is not claimed

- Only $1<\alpha<2$ is treated here.  The $0<\alpha<1$ theorem is in
  the archived report `smy587bzq/m3` and is not re-proved.
- Only constant affine symmetries (1.1) are covered.  A general
  nonlinear symmetry $M(x)$ does not commute with Caputo
  differentiation because there is no chain rule for
  ${}^C D_{a+}^{\alpha}$; this remains open.
- The trace hypothesis $h=I_{b-}^{2-\alpha}p\in W^{2,1}(a,b)$ is
  essential for the boundary formulas; singular profiles such as
  (1.12) with $A\neq0$ belong to this class, but more singular
  distributions are outside the theorem.
- Constrained/unit-speed dynamics, mass-shell constructions and
  Ostrogradsky-type spectra are outside this report.
- The cyclic charges are nonlocal functionals involving
  $I_{b-}^{2-\alpha}$ and both endpoint traces; no claim of local
  positivity or local conservation is made.
- No literature-priority claim is made.

### 4.3 Relation to archived work

- `results/relativistic_mechanics_findings_ii/swarm_smy587bzq_m3`
  proved the fixed-base fractional Noether theorem for $0<\alpha<1$
  and explicitly left open the orders $1<\alpha<2$ and nonlinear
  symmetries.  This report settles the order $1<\alpha<2$ case for
  affine symmetries: the kernel of $D_{b-}^{\alpha}$ becomes
  two-dimensional, the cyclic charge has two components, and the
  parameter-translation boundary law acquires the derivative traces
  $h'_b$ and $h'_a$.
- `.ultramath/smy3daw2a/m3` (Part III of the findings volume) proved
  the operator definitions, the $1<\alpha<2$ quadratic action
  profile (2.15) of its Theorem 2.5, and the general warning that the
  $1<\alpha<2$ Caputo branch has a different boundary structure.  The
  present report does not re-prove those quadratic obstructions; it
  proves the general-Lagrangian Noether identities for that branch
  and uses the two-profile structure of the right RL kernel.
- The cyclic charge theorem (1.12) restricted to $p=q$ reproduces the
  momentum profile of the archived quadratic Theorem 2.5, while the
  present result applies to arbitrary Lagrangians $L(t,x,q)$ and
  gives the conserved-charge interpretation.

---

## 5. Deterministic verification

The script [`verify.py`](verify.py) uses only deterministic
Gauss--Jacobi quadrature (`scipy.special.roots_jacobi`, a fixed
140-node rule) and 40-digit `mpmath` arithmetic.  It checks:

1. the trace integration-by-parts identity (0.6) for two explicit
   pairs $(p,\eta)=((1-t),t^2)$ and $((1-t)^2,t^3)$ at
   $\alpha=1.2,1.5,1.8$;
2. the Caputo differentiation lemma (2.1) for three polynomials and
   two evaluation points;
3. the two-parameter cyclic profile (1.12), its trace identity (1.9),
   the inversion formula (1.15), the determinant (1.14), and the fact
   that two distinct $(A,B)$ pairs have the same initial value;
4. the affine rotation boundary identity (1.2) on a weak free
   extremal with a two-component cyclic profile at
   $\alpha=1.6,1.8,1.9$;
5. the fixed-base parameter-translation identity (2.7) for three
   curves in the model (3.4), including the cancellation of
   $h_a x''(a)$ and the nonzero terminal term $-h'_b x'(b)$;
6. the autonomous smooth extremal example (3.7)--(3.15), including
   the beta-integral evaluation and the exact vanishing (3.15) of the
   double sum;
7. the bounded terminal profile $(1-t)^{\alpha-1}/\Gamma(\alpha)$,
   for which $h=1-t$ and $h'_b=-1\neq0$.

The saved output [`verify_output.txt`](verify_output.txt) records a
maximum absolute error of $1.2\times10^{-15}$ over all checks and
ends in `ALL CHECKS PASSED`.
