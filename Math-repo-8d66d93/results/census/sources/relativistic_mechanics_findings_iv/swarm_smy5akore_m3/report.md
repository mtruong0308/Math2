# No nonlinear pointwise Caputo prolongations for proper-time target maps of order $0<\alpha<2$

Member `m3`, swarm `smy5akore`, direction `d5`.

**Summary.** We settle negatively, for the pointwise $C^2$ category, the
nonlinear-symmetry extension left open in the two accepted fixed-base
fractional Noether reports.  Let $\alpha\in(0,1)\cup(1,2)$ and
$a<b$.  If a $C^2$ target map $\Phi:\mathbb R^d\to\mathbb R^m$ admits a
pointwise Caputo prolongation
$$
{}^C D_{a+}^{\alpha}\!\left[\Phi(x)\right](t)
 =\Psi\!\left(t,x(t),{}^C D_{a+}^{\alpha}x(t)\right)
\tag{P}
$$
for every $x\in C^2([a,b];\mathbb R^d)$ and every $t\in(a,b]$, then
$\Phi(x)=Mx+c$ is affine, and necessarily $\Psi(t,x,q)=Mq$.  Thus no
nonlinear $C^2$ target map $M(x)$ can commute with Caputo
differentiation in the pointwise sense required by the affine Noether
argument.  The integer order $\alpha=1$ is a sharp exception: the
ordinary chain rule gives $\Psi(t,x,q)=D\Phi(x)q$ for every $C^2\Phi$.

All prior inputs are quoted with their exact archive locations in
[`sources.md`](sources.md); the witness, boundary identity, no-go
theorem and corollaries below are new.

---

## 0. Setting, definitions, and scaling

Let $a<b$, $d:=b-a$, and let
$\alpha\in(0,1)\cup(1,2)$.  Put
$$
m(\alpha):=\begin{cases}1,&0<\alpha<1,\\[2mm]2,&1<\alpha<2.\end{cases}
$$
For $f\in C^{m(\alpha)}([a,b])$ the left proper-time Caputo derivative is
(quoted from Part III of `results/relativistic_mechanics_findings.tex`
and from equations (0.1)--(0.2) of
`results/relativistic_mechanics_findings_iii/swarm_smy59d7ve_m3/report.md`)
$$
{}^C D_{a+}^{\alpha} f(t)
 =I_{a+}^{m(\alpha)-\alpha} f^{(m(\alpha))}(t)
 =\frac{1}{\Gamma(m(\alpha)-\alpha)}
   \int_a^t (t-s)^{m(\alpha)-\alpha-1} f^{(m(\alpha))}(s)\,ds .
\tag{0.1}
$$
In particular ${}^C D_{a+}^{\alpha}$ kills constants for every
$\alpha>0$.  The right side of (0.1) is continuous on $[a,b]$ for
$f\in C^{m(\alpha)}$.

### Lemma 0.1 (Scaling on the interval)

Let $P\in C^{m(\alpha)}([0,1])$ and $x(t):=P((t-a)/d)$.  Then for
$u\in(0,1]$,
$$
{}^C D_{a+}^{\alpha}x(a+du)
 =d^{-\alpha}\,{}^C D_{0+}^{\alpha}P(u),
\tag{0.2}
$$
with the endpoint value understood by continuity.

**Proof.** For $0<\alpha<1$, substitute $s=a+d\sigma$ in
$I_{a+}^{1-\alpha}x'(a+du)$ and use $x'(a+d\sigma)=P'(\sigma)/d$:
$$
\frac1{\Gamma(1-\alpha)}\int_a^{a+du}(a+du-s)^{-\alpha}x'(s)\,ds
 =\frac{d^{-\alpha}}{\Gamma(1-\alpha)}
   \int_0^u(u-\sigma)^{-\alpha}P'(\sigma)\,d\sigma .
$$
For $1<\alpha<2$, $x''=P''/d^2$, the kernel scales as
$d^{1-\alpha}$, and $ds=d\,d\sigma$, giving the factor
$d^{1-\alpha}d^{-2}d=d^{-\alpha}$.  $\square$

### The open statement being settled

The report `results/relativistic_mechanics_findings_iii/swarm_smy59d7ve_m3/report.md`,
Section 4.2 ("What is not claimed"), states:
> "Only constant affine symmetries (1.1) are covered.  A general
> nonlinear symmetry $M(x)$ does not commute with Caputo
> differentiation because there is no chain rule for
> ${}^C D_{a+}^{\alpha}$; this remains open."

The corresponding statement appears in
`results/relativistic_mechanics_findings_ii/swarm_smy587bzq_m3/report.md`,
Section 4.2, for $0<\alpha<1$:
> "Only pointwise affine symmetries (1.1) are treated.  A general
> nonlinear symmetry $M(x)$ does not commute with Caputo
> differentiation because there is no chain rule for
> ${}^C D_{a+}^{\alpha}$; it requires a different nonlocal formalism."

The affine Noether theorem of those
reports uses the operator identity
${}^C D_{a+}^{\alpha}(Mx+c)=M\,{}^C D_{a+}^{\alpha}x$ (equations
(1.2)--(1.3) of the $1<\alpha<2$ report; (1.2) of the
$0<\alpha<1$ report).  Property (P) is the most general replacement of
that identity by a nonlinear $C^2$ map $\Phi(x)$ and an arbitrary
pointwise function $\Psi(t,x,q)$ of the current position and fractional
velocity.  The theorem below shows that (P) forces $\Phi$ to be affine.

---

## 1. The polynomial witness

### Lemma 1.1 (Boundary-kernel identity at the terminal endpoint)

Let $\alpha\in(0,1)\cup(1,2)$ and let
$y\in C^2([0,1])$ satisfy
$$
y(0)=y(1)=y'(0)=y'(1)=0 .
\tag{1.1}
$$
Set
$$
C_\alpha:=-\frac{\alpha}{\Gamma(1-\alpha)}
 =\frac{\alpha(\alpha-1)}{\Gamma(2-\alpha)},
\tag{1.2}
$$
so that $C_\alpha<0$ for $0<\alpha<1$ and $C_\alpha>0$ for
$1<\alpha<2$.  Then
$$
{}^C D_{0+}^{\alpha}y(1)
 =C_\alpha\int_0^1(1-s)^{-\alpha-1}y(s)\,ds ,
\tag{1.3}
$$
and, because $y^2$ also satisfies (1.1),
$$
{}^C D_{0+}^{\alpha}(y^2)(1)
 =C_\alpha\int_0^1(1-s)^{-\alpha-1}y(s)^2\,ds .
\tag{1.4}
$$
Both integrals converge absolutely.

**Proof.**  For $0<\alpha<1$, write
$w(s)=(1-s)^{-\alpha}$, so $w'(s)=\alpha(1-s)^{-\alpha-1}>0$.  On
$[0,1-\varepsilon]$ integration by parts gives
$$
\int_0^{1-\varepsilon}w(s)y'(s)\,ds
 =\big[w(s)y(s)\big]_0^{1-\varepsilon}
   -\alpha\int_0^{1-\varepsilon}(1-s)^{-\alpha-1}y(s)\,ds .
$$
The lower boundary term is $0$ because $y(0)=0$.  At $s=1-\varepsilon$,
$y(1-\varepsilon)=O(\varepsilon)$ by $y(1)=0$ and differentiability, so
$w(1-\varepsilon)y(1-\varepsilon)=O(\varepsilon^{1-\alpha})\to0$
because $\alpha<1$.  Letting $\varepsilon\downarrow0$ and using
$D_{0+}^{\alpha}y(1)=I_{0+}^{1-\alpha}y'(1)$ gives (1.3).

For $1<\alpha<2$, write $w(s)=(1-s)^{1-\alpha}$.  Then
$w'(s)=(\alpha-1)(1-s)^{-\alpha}$ and
$w''(s)=\alpha(\alpha-1)(1-s)^{-\alpha-1}>0$.  Integrating by parts
twice on $[0,1-\varepsilon]$ gives
$$
\int_0^{1-\varepsilon}w\,y''
 =\big[w y'-w'y\big]_0^{1-\varepsilon}
  +\alpha(\alpha-1)\int_0^{1-\varepsilon}(1-s)^{-\alpha-1}y(s)\,ds .
$$
The boundary terms at $s=0$ vanish because $y(0)=y'(0)=0$.  At
$s=1-\varepsilon$, $y(1-\varepsilon)=O(\varepsilon^2)$ and
$y'(1-\varepsilon)=O(\varepsilon)$ because $y(1)=y'(1)=0$ and
$y\in C^2$; hence $w y'=O(\varepsilon^{1-\alpha}\varepsilon)
=O(\varepsilon^{2-\alpha})\to0$ and
$w'y=O(\varepsilon^{-\alpha}\varepsilon^2)
=O(\varepsilon^{2-\alpha})\to0$ since $\alpha<2$.  Letting
$\varepsilon\downarrow0$ gives (1.3) with
$C_\alpha=\alpha(\alpha-1)/\Gamma(2-\alpha)$, which equals
$-\alpha/\Gamma(1-\alpha)$ by
$\Gamma(2-\alpha)=(1-\alpha)\Gamma(1-\alpha)$.  Since $y^2$ satisfies
(1.1), (1.3) applied to $y^2$ gives (1.4).  $\square$

### Lemma 1.2 (Explicit witness)

Let $\alpha\in(0,1)\cup(1,2)$ and set
$$
c_\alpha:=\frac{3}{5-\alpha},\qquad
y_\alpha(s):=s^2(1-s)^2(s-c_\alpha),\qquad 0\le s\le1 .
\tag{1.5}
$$
Then $y_\alpha\in C^\infty([0,1])$,
$y_\alpha(0)=y_\alpha'(0)=y_\alpha(1)=y_\alpha'(1)=0$,
$$
{}^C D_{0+}^{\alpha}y_\alpha(1)=0,
\tag{1.6}
$$
and
$$
{}^C D_{0+}^{\alpha}(y_\alpha^2)(1)
 =C_\alpha J_\alpha,
\qquad
J_\alpha:=\int_0^1(1-s)^{-\alpha-1}y_\alpha(s)^2\,ds>0,
\tag{1.7}
$$
with $C_\alpha\ne0$.  In particular
${}^C D_{0+}^{\alpha}(y_\alpha^2)(1)\ne0$.

**Proof.**  The endpoint conditions are immediate from the factors
$s^2$ and $(1-s)^2$.  By the beta integral, for $p>0$,
$$
\int_0^1s^p(1-s)^{1-\alpha}\,ds
 =B(p+1,2-\alpha)
 =\frac{\Gamma(p+1)\Gamma(2-\alpha)}{\Gamma(p+3-\alpha)} .
$$
Therefore
$$
\begin{aligned}
\int_0^1(1-s)^{-\alpha-1}y_\alpha(s)\,ds
 &=\int_0^1s^2(1-s)^{1-\alpha}(s-c_\alpha)\,ds \\
 &=B(4,2-\alpha)-c_\alpha B(3,2-\alpha) \\
 &=\frac{\Gamma(4)\Gamma(2-\alpha)}{\Gamma(6-\alpha)}
   -c_\alpha\frac{\Gamma(3)\Gamma(2-\alpha)}{\Gamma(5-\alpha)} .
\end{aligned}
$$
Since $\Gamma(4)/\Gamma(3)=3$ and
$\Gamma(5-\alpha)/\Gamma(6-\alpha)=1/(5-\alpha)$, this vanishes exactly
when $c_\alpha=3/(5-\alpha)$.  Hence (1.3) gives (1.6).  Since
$y_\alpha$ is not identically zero and $(1-s)^{-\alpha-1}>0$ on
$(0,1)$, the integral $J_\alpha$ is strictly positive.  Formula (1.4)
gives (1.7); $C_\alpha\ne0$ because
$\alpha\ne1$ and $\Gamma$ has no zero.  All integrands are integrable
near $s=1$ because $y_\alpha=O((1-s)^2)$.  $\square$

---

## 2. Main no-go theorem

### Lemma 2.1 (Second-order expansion in the amplitude)

Let $\alpha\in(0,1)\cup(1,2)$, $\Phi\in C^2(\mathbb R^d;\mathbb R^m)$,
$X\in\mathbb R^d$, $w\in\mathbb R^d$, and
$y\in C^2([a,b])$ with $y(b)=0$ and ${}^C D_{a+}^{\alpha}y(b)=0$.  For
real $\varepsilon$ define
$$
x_\varepsilon(t):=X+\varepsilon y(t)w,\qquad
F(\varepsilon):={}^C D_{a+}^{\alpha}\!\left[\Phi(x_\varepsilon)\right](b).
$$
Then as $\varepsilon\to0$,
$$
F(\varepsilon)
 =\varepsilon\,D\Phi(X)w\;{}^C D_{a+}^{\alpha}y(b)
 +\frac{\varepsilon^2}{2}\,
   D^2\Phi(X)[w,w]\;{}^C D_{a+}^{\alpha}(y^2)(b)
 +o(\varepsilon^2).
\tag{2.1}
$$
Here $D^2\Phi(X)[w,w]\in\mathbb R^m$ is the second derivative along
$w$.

**Proof.**  Put $g_\varepsilon(t):=\Phi(X+\varepsilon y(t)w)$.  Since
$\Phi\in C^2$ and $y\in C^2$, we have $g_\varepsilon\in C^2$.

For $0<\alpha<1$,
$$
{}^C D_{a+}^{\alpha}g_\varepsilon(b)
 =\frac1{\Gamma(1-\alpha)}\int_a^b(b-s)^{-\alpha}g_\varepsilon'(s)\,ds,
$$
and
$$
g_\varepsilon'(s)
 =\varepsilon y'(s)\,D\Phi(X+\varepsilon y(s)w)w .
$$
By Taylor's formula in $\mathbb R^d$,
$D\Phi(X+z)w=D\Phi(X)w+D^2\Phi(X)[z,w]+o(|z|)$ as $z\to0$,
uniformly for $s\in[a,b]$ (the range of $y$ is bounded).  Thus
$$
g_\varepsilon'(s)
 =\varepsilon y'(s)D\Phi(X)w
 +\varepsilon^2y(s)y'(s)D^2\Phi(X)[w,w]
 +o(\varepsilon^2),
$$
uniformly in $s$, and the remainder remains $o(\varepsilon^2)$ after
integration against the integrable kernel $(b-s)^{-\alpha}$.  Since
$I_{a+}^{1-\alpha}[y'](b)={}^C D_{a+}^{\alpha}y(b)$ and
$I_{a+}^{1-\alpha}[yy'](b)
 =\frac12 I_{a+}^{1-\alpha}[(y^2)'](b)
 =\frac12{}^C D_{a+}^{\alpha}(y^2)(b)$, formula (2.1) follows.

For $1<\alpha<2$,
$$
{}^C D_{a+}^{\alpha}g_\varepsilon(b)
 =\frac1{\Gamma(2-\alpha)}\int_a^b(b-s)^{1-\alpha}g_\varepsilon''(s)\,ds,
$$
with
$$
g_\varepsilon''
 =\varepsilon y''\,D\Phi(X+\varepsilon yw)w
  +\varepsilon^2(y')^2\,D^2\Phi(X+\varepsilon yw)[w,w].
$$
Expanding $D\Phi(X+\varepsilon yw)w
 =D\Phi(X)w+\varepsilon yD^2\Phi(X)[w,w]+o(\varepsilon)$ and
$D^2\Phi(X+\varepsilon yw)[w,w]=D^2\Phi(X)[w,w]+o(1)$ uniformly in $s$
gives
$$
g_\varepsilon''
 =\varepsilon y''D\Phi(X)w
 +\varepsilon^2\big(yy''+(y')^2\big)D^2\Phi(X)[w,w]
 +o(\varepsilon^2).
$$
Since the kernel $(b-s)^{1-\alpha}$ is integrable on $[a,b]$ and
$(y^2)''=2(y')^2+2yy''$, integration gives
$I_{a+}^{2-\alpha}[y''](b)={}^C D_{a+}^{\alpha}y(b)$ and
$I_{a+}^{2-\alpha}[yy''+(y')^2](b)
 =\frac12{}^C D_{a+}^{\alpha}(y^2)(b)$, which is again (2.1).  $\square$

### Theorem 2.1 (No nonlinear pointwise Caputo prolongation)

Let $d,m\ge1$, $\alpha\in(0,1)\cup(1,2)$, $a<b$, and let
$\Phi:\mathbb R^d\to\mathbb R^m$ be of class $C^2$.  Suppose there is a
map $\Psi:(a,b]\times\mathbb R^d\times\mathbb R^d\to\mathbb R^m$ such
that (P) holds for every $x\in C^2([a,b];\mathbb R^d)$ and every
$t\in(a,b]$.  Then there exist a constant matrix
$M\in\mathbb R^{m\times d}$ and a constant vector $c\in\mathbb R^m$
such that
$$
\Phi(x)=Mx+c\qquad(x\in\mathbb R^d),
\tag{2.2}
$$
and moreover
$$
\Psi(t,x,q)=Mq\qquad
(t\in(a,b],\ x\in\mathbb R^d,\ q\in\mathbb R^d).
\tag{2.3}
$$

**Proof.**  Fix $X\in\mathbb R^d$, $w\in\mathbb R^d$, and let
$$
y(t):=y_\alpha\!\left(\frac{t-a}{d}\right),\qquad t\in[a,b],
\tag{2.4}
$$
where $y_\alpha$ is the witness of Lemma 1.2.  By Lemma 0.1,
$$
{}^C D_{a+}^{\alpha}y(b)
 =d^{-\alpha}{}^C D_{0+}^{\alpha}y_\alpha(1)=0,
\qquad
{}^C D_{a+}^{\alpha}(y^2)(b)
 =d^{-\alpha}C_\alpha J_\alpha\ne0 .
\tag{2.5}
$$
Also $y(b)=0$.  For $\varepsilon\in\mathbb R$ set
$x_\varepsilon(t):=X+\varepsilon y(t)w$.  Then $x_\varepsilon\in C^2$,
$$
x_\varepsilon(b)=X,\qquad
{}^C D_{a+}^{\alpha}x_\varepsilon(b)
 =\varepsilon\,{}^C D_{a+}^{\alpha}y(b)\,w=0 .
\tag{2.6}
$$
Thus the pair $(x_\varepsilon(b),{}^C D_{a+}^{\alpha}x_\varepsilon(b))$
equals $(X,0)$ for every $\varepsilon$, so (P) gives
$$
F(\varepsilon):={}^C D_{a+}^{\alpha}\!\left[\Phi(x_\varepsilon)\right](b)
 =\Psi(b,X,0),
\tag{2.7}
$$
independent of $\varepsilon$.  Lemma 2.1 and (2.5), (2.6) give
$$
F(\varepsilon)-F(0)
 =\frac{\varepsilon^2}{2}\,
   D^2\Phi(X)[w,w]\;d^{-\alpha}C_\alpha J_\alpha
 +o(\varepsilon^2).
$$
Since the left side is zero and $d^{-\alpha}C_\alpha J_\alpha\ne0$,
dividing by $\varepsilon^2$ and letting $\varepsilon\to0$ yields
$$
D^2\Phi(X)[w,w]=0\qquad\text{for every }w\in\mathbb R^d.
\tag{2.8}
$$
By polarization of the symmetric bilinear form $D^2\Phi(X)$,
$D^2\Phi(X)=0$ for every $X\in\mathbb R^d$.  For fixed $X,v$ the
function $h(\theta):=\Phi(X+\theta v)$ has
$h''(\theta)=D^2\Phi(X+\theta v)[v,v]=0$, hence is affine in $\theta$;
taking $X=0$ gives
$\Phi(v)=\Phi(0)+D\Phi(0)v$.  Thus (2.2) holds with
$M:=D\Phi(0)$ and $c:=\Phi(0)$.

It remains to determine $\Psi$.  Let $t\in(a,b]$, $X,q\in\mathbb R^d$.
We exhibit an $x\in C^2([a,b];\mathbb R^d)$ with
$x(t)=X$ and ${}^C D_{a+}^{\alpha}x(t)=q$.

If $0<\alpha<1$, take the affine curve
$x(s)=X+v(s-t)$ and choose
$$
v=\frac{\Gamma(2-\alpha)}{(t-a)^{1-\alpha}}\,q .
$$
Because Caputo differentiation kills constants and
${}^C D_{a+}^{\alpha}(s-a)=(s-a)^{1-\alpha}/\Gamma(2-\alpha)$,
we get ${}^C D_{a+}^{\alpha}x(t)=q$ and $x(t)=X$.

If $1<\alpha<2$, take the quadratic curve
$x(s)=X+\frac12 A(s-t)^2$ and choose
$$
A=\frac{\Gamma(3-\alpha)}{(t-a)^{2-\alpha}}\,q .
$$
Caputo differentiation kills constants and affine functions in this
order branch, and
${}^C D_{a+}^{\alpha}\frac12(s-a)^2=(s-a)^{2-\alpha}/\Gamma(3-\alpha)$,
so again ${}^C D_{a+}^{\alpha}x(t)=q$ and $x(t)=X$.

For this curve, (2.2) gives
$$
{}^C D_{a+}^{\alpha}\!\left[\Phi(x)\right](t)
 ={}^C D_{a+}^{\alpha}(Mx+c)(t)
 =M\,{}^C D_{a+}^{\alpha}x(t)
 =Mq,
$$
because ${}^C D_{a+}^{\alpha}c=0$.  Comparing with (P) yields (2.3).
$\square$

---

## 3. Corollaries and application to the open Noether statement

### Corollary 3.1 (Infinitesimal generators)

Let $\varphi:\mathbb R^d\to\mathbb R^d$ be $C^2$.  If there is a map
$\psi:(a,b]\times\mathbb R^d\times\mathbb R^d\to\mathbb R^d$ such that
$$
{}^C D_{a+}^{\alpha}\!\left[\varphi(x)\right](t)
 =\psi\!\left(t,x(t),{}^C D_{a+}^{\alpha}x(t)\right)
$$
for every $x\in C^2([a,b];\mathbb R^d)$ and every $t\in(a,b]$, then
$\varphi(x)=Mx+c$ and $\psi(t,x,q)=Mq$.  In particular, a nonlinear
$C^2$ infinitesimal generator cannot have a pointwise Caputo
prolongation.

**Proof.**  Apply Theorem 2.1 with $m=d$ and $\Phi=\varphi$.  $\square$

### Corollary 3.2 (Explicit nonlinear counterexample)

Take $d=m=1$, $\Phi(x)=x^2$, and $y$ as in (2.4).  For
$x_\varepsilon(t)=\varepsilon y(t)$ we have
$$
x_\varepsilon(b)=0,\qquad {}^C D_{a+}^{\alpha}x_\varepsilon(b)=0
\quad\text{for all }\varepsilon,
$$
but
$$
{}^C D_{a+}^{\alpha}\!\left[\Phi(x_\varepsilon)\right](b)
 =\varepsilon^2\,{}^C D_{a+}^{\alpha}(y^2)(b)
 =\varepsilon^2d^{-\alpha}C_\alpha J_\alpha\ne0
\quad(\varepsilon\ne0).
$$
Thus the same pair $(b,0,0)$ would have to give both $0$ and a nonzero
value under any pointwise $\Psi$.  This is an explicit failure of the
naive fractional chain rule already for $\Phi(x)=x^2$, for every
$\alpha\in(0,1)\cup(1,2)$.

### Proposition 3.3 (Consequence for the fixed-base fractional Noether theorems)

In `results/relativistic_mechanics_findings_iii/swarm_smy59d7ve_m3/report.md`,
Theorem 1.1, a constant affine map $Mx+c$ is used, with condition
$$
L_x(t,x,q)\cdot(Mx+c)+L_q(t,x,q)\cdot Mq=0
\tag{3.1}
$$
and resulting boundary identity (1.2).  Its proof relies on the
operator identity
${}^C D_{a+}^{\alpha}(Mx+c)=M\,{}^C D_{a+}^{\alpha}x$.  By Theorem 2.1,
any $C^2$ target transformation $\Phi$ that could replace $Mx+c$ in
the pointwise argument and satisfy (P) with a general pointwise action
on $q$ must itself be affine, $\Phi(x)=Mx+c$, with
$\Psi(t,x,q)=Mq$.  Consequently the affine class in (3.1) is exhaustive
among pointwise $C^2$ target-space transformations that admit a Caputo
prolongation, for both order ranges $1<\alpha<2$ (III report) and
$0<\alpha<1$ (II report `swarm_smy587bzq_m3`, Section 1).  This settles
negatively, in the pointwise $C^2$ category, the statements about a "general nonlinear symmetry $M(x)$" quoted in
Section 0.  No new conserved-charge identity beyond the archived affine ones is
claimed; rather, the attempted nonlinear pointwise extension is
obstructed.

---

## 4. Sharpness, endpoints, and explicit constants

1. **Sharp failure at $\alpha=1$.**  At integer order $\alpha=1$ the
   ordinary chain rule gives, for every $C^2\Phi$,
   $$
   D_{a+}^{1}\!\left[\Phi(x)\right](t)
    =D\Phi(x(t))\,x'(t)
    =D\Phi(x(t))\,q(t),
   $$
   with $q=x'$.  Thus (P) holds with
   $\Psi(t,x,q)=D\Phi(x)q$ for every nonlinear $C^2\Phi$.  Moreover
   $C_\alpha=-\alpha/\Gamma(1-\alpha)\to0$ as $\alpha\to1^\pm$, and
   the witness of Lemma 1.2 degenerates: at $\alpha=1$ both
   $D^1y_\alpha(1)=y_\alpha'(1)=0$ and
   $D^1(y_\alpha^2)(1)=0$.  The exclusion $\alpha\ne1$ in Theorem 2.1
   is therefore essential.

2. **Sign and exact coefficient.**  The obstruction coefficient in
   (2.1) is
   $$
   \frac12\,D^2\Phi(X)[w,w]\;d^{-\alpha}C_\alpha J_\alpha,
   \qquad
   C_\alpha=\frac{\alpha(\alpha-1)}{\Gamma(2-\alpha)},
   \qquad J_\alpha>0,
   $$
   with $C_\alpha<0$ on $(0,1)$ and $C_\alpha>0$ on $(1,2)$.
   Thus the leading deviation from a constant value of
   ${}^C D_{a+}^{\alpha}[\Phi(X+\varepsilon yw)](b)$ is of order
   $\varepsilon^2$ and has the sign
   $-\operatorname{sgn}(1-\alpha)\operatorname{sgn}(D^2\Phi(X)[w,w])$
   (in the scalar case) up to the positive factor
   $d^{-\alpha}\left|\alpha(\alpha-1)/\Gamma(2-\alpha)\right|J_\alpha$.

3. **Other orders and regularity.**  Orders $\alpha=0$ and
   $\alpha\ge2$ are outside the theorem.  At $\alpha=0$ the Caputo
   operator is the identity, so every $\Phi$ is pointwise; at
   $\alpha=2$ the present proof is not asserted.  The theorem assumes
   $C^2$ regularity of $\Phi$ and of the test curves; a $C^1$-only
   version is not claimed.

4. **Explicit $1<\alpha<2$ simplification.**  In the order range
   $1<\alpha<2$ the Caputo derivative kills all affine curves, so an
   even shorter obstruction is available for $\Phi(x)=x^2$: the
   constant curve $x_0\equiv0$ and the affine curve $x_v(t)=v(t-b)$
   have the same $(x(b),{}^C D_{a+}^{\alpha}x(b))=(0,0)$, while
   ${}^C D_{a+}^{\alpha}(x_v^2)(b)=v^2\,{}^C D_{a+}^{\alpha}(t-b)^2|_b
   =v^2\,2(b-a)^{2-\alpha}/\Gamma(3-\alpha)\ne0$.
   The witness (2.4) is uniform in both order branches and is the one
   used in the proof.

---

## 5. Scope, limitations, and what is not claimed

**What is proved.**
- Lemma 1.1: the exact terminal boundary-kernel formulas (1.3)--(1.4)
  for $0<\alpha<1$ and $1<\alpha<2$.
- Lemma 1.2: the explicit polynomial witness $y_\alpha$ with
  ${}^C D_{0+}^{\alpha}y_\alpha(1)=0$ and
  ${}^C D_{0+}^{\alpha}(y_\alpha^2)(1)=C_\alpha J_\alpha\ne0$.
- Theorem 2.1: for every $\alpha\in(0,1)\cup(1,2)$, every $C^2$
  target map $\Phi:\mathbb R^d\to\mathbb R^m$ admitting a pointwise
  Caputo prolongation (P) is affine and $\Psi(t,x,q)=Mq$.
- Corollaries 3.1--3.2 and Proposition 3.3: infinitesimal version,
  explicit nonlinear counterexample, and the resulting obstruction to
  the "general nonlinear symmetry $M(x)$" extension of the two accepted
  fixed-base Noether reports, in the pointwise $C^2$ category.

**What is not claimed.**
- No statement is made about nonlinear *nonlocal* symmetries, about
  transformations whose fractional velocity involves the history of the
  curve, or about symmetries valid only on the extremal set of a
  particular Lagrangian.  Property (P) is pointwise in
  $(t,x(t),{}^C D_{a+}^{\alpha}x(t))$ for all $C^2$ curves; this is the
  precise operator condition needed to insert an arbitrary map
  $\Phi(x)$ into the archived on-shell identity.
- No claim is made for $\alpha=0$, $\alpha=1$, or $\alpha\ge2$; at
  $\alpha=1$ the conclusion is false by the ordinary chain rule.
- No statement is made about vector-valued bundle maps, field-theoretic
  (spacetime-dependent) symmetries, constrained/unit-speed variations,
  or weak/distributional curves.  Only constant target-space affine
  maps appear as the surviving case.
- No claim is made about existence or non-existence of other conserved
  charges, and no literature-priority claim is made.  The archived
  results are cited as inputs, not re-proved.

---

## 6. Deterministic verification

The script [`verify.py`](verify.py), run from this member directory,
uses exact symbolic algebra (`sympy`) and fixed 60-digit `mpmath`
arithmetic and quadrature; it uses no randomness.  Its saved output is
[`verify_output.txt`](verify_output.txt).  It checks:

1. exact symbolic identities for $y_\alpha$ (endpoint conditions,
   ${}^C D_{0+}^{\alpha}y_\alpha(1)=0$, and
   ${}^C D_{0+}^{\alpha}(y_\alpha^2)(1)=C_\alpha J_\alpha$ with
   explicit signs) at rational orders
   $\alpha=1/4,1/2,3/4,4/3,3/2,9/5$;
2. the boundary-kernel identity and the sign of
   ${}^C D_{0+}^{\alpha}(y_\alpha^2)(1)$ on a high-precision grid
   $\alpha=0.2,0.35,0.5,0.8,1.2,1.5,1.75,1.9$, including independent
   numerical quadrature of $J_\alpha$;
3. the interval scaling identity (0.2) on $[0.3,2.1]$;
4. the explicit same-jet counterexample $\Phi(x)=x^2$ at
   $\alpha=1/2,3/2$, and the second-order amplitude expansion on a
   cubic $\Phi$ at $\alpha=0.4,0.7,1.3,1.8$;
5. the affine identity ${}^C D_{a+}^{\alpha}(Mx+c)=M{}^C D_{a+}^{\alpha}x$
   on polynomial curves;
6. the sharp failure at $\alpha=1$ (ordinary chain rule) and the
   limits $C_\alpha\to0$ as $\alpha\to1^\pm$;
7. direct naive-chain-rule failure examples at $\alpha=1/2$ and
   $\alpha=3/2$;
8. the elementary polarization identity used to pass from
   $D^2\Phi(X)[w,w]=0$ to $D^2\Phi(X)=0$.

The saved output reports a maximum residual of order $10^{-58}$ or
below for the analytic identities and ends with `ALL CHECKS PASSED`.
All numerical and symbolic checks are corroborative; the proof is the
analytic argument of Sections 0--4.
