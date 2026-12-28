# Fixed-base fractional Noether theorem for proper-time Caputo worldline actions

Member `m3`, swarm `smy587bzq`.

This report settles one narrow case of Part III's open problem
**Fractional Noether theorem with fixed base**: for $0<\alpha<1$, we
characterize the nonlocal Noether charges of a proper-time Caputo
worldline action, their exact dependence on the base and on the future
endpoint, and the boundary identity replacing ordinary energy
conservation when the base event is held fixed.

The result is self-contained; the archived proper-time quadratic
obstructions are used only as inputs and are not re-proved.

---

## 0. Conventions and the variational setup

Let $0<\alpha<1$ and $-\infty<a<b<\infty$.  For a sufficiently regular
function $f$ on $[a,b]$, define

$$
I_{a+}^{\beta}f(t)=\frac1{\Gamma(\beta)}
  \int_a^t (t-s)^{\beta-1}f(s)\,ds,\qquad
I_{b-}^{\beta}f(t)=\frac1{\Gamma(\beta)}
  \int_t^b (s-t)^{\beta-1}f(s)\,ds ,
\quad \beta>0 .
\tag{0.1}
$$

The left Caputo derivative of order $\alpha$ and the right
Riemann--Liouville (RL) derivative of order $\alpha$ are

$$
{}^C D_{a+}^{\alpha}f(t)=I_{a+}^{1-\alpha}f'(t),
\qquad
D_{b-}^{\alpha}g(t)
   =-\frac{d}{dt}I_{b-}^{1-\alpha}g(t).
\tag{0.2}
$$

The second definition is distributional in general; when
$I_{b-}^{1-\alpha}g$ is absolutely continuous on $[a,b]$ it holds a.e.
and the endpoint traces below are finite.

Let $x:[a,b]\to\mathbb R^n$ (or Minkowski coordinate space) and let
$q={}^C D_{a+}^{\alpha}x$.  Consider a Lagrangian
$L(t,x,q)$, $C^2$ in its arguments unless stated otherwise, and the
proper-time Caputo action

$$
S[x]=\int_a^b L\!\left(\tau,x(\tau),
       {}^C D_{a+}^{\alpha}x(\tau)\right)d\tau .
\tag{0.3}
$$

The lower limit $a$ and the base event $x(a)$ are held fixed.  Write

$$
p(\tau)=L_q\!\left(\tau,x(\tau),q(\tau)\right),
\qquad
h(\tau)=I_{b-}^{1-\alpha}p(\tau).
\tag{0.4}
$$

The quantities appearing in every boundary formula are the one-sided
traces

$$
h_a=\lim_{\tau\downarrow a}h(\tau),
\qquad
h_b=\lim_{\tau\uparrow b}h(\tau).
\tag{0.5}
$$

Notice carefully that $h_b$ is the limit from the interior.  It need not
equal the integral value $I_{b-}^{1-\alpha}p(b)=0$ when $p$ is singular
at $b$.

### Lemma 0.1 (Trace integration by parts)

Assume $p\in L^1(a,b)$ and $h=I_{b-}^{1-\alpha}p$ is absolutely
continuous on $[a,b]$, so that the limits (0.5) exist and
$h'=-D_{b-}^{\alpha}p$ a.e.  Then for every $\eta\in C^1([a,b])$,

$$
\int_a^b p(t)\,{}^C D_{a+}^{\alpha}\eta(t)\,dt
 =h_b\cdot\eta(b)-h_a\cdot\eta(a)
  +\int_a^b \eta(t)\cdot D_{b-}^{\alpha}p(t)\,dt .
\tag{0.6}
$$

Here the dot denotes contraction of the covector $p$ with the vector
$\eta$.

**Proof.**  By (0.2) and Fubini,

$$
\int_a^b p(t)\,I_{a+}^{1-\alpha}\eta'(t)\,dt
 =\int_a^b \eta'(s)\left[
   \frac1{\Gamma(1-\alpha)}\int_s^b(t-s)^{-\alpha}p(t)\,dt
   \right]ds
 =\int_a^b h(s)\cdot\eta'(s)\,ds .
$$

Ordinary integration by parts on the absolutely continuous function $h$
gives

$$
\int_a^b h(s)\cdot\eta'(s)\,ds
 =h_b\cdot\eta(b)-h_a\cdot\eta(a)-\int_a^b h'(s)\cdot\eta(s)\,ds .
$$

Since $-h'=D_{b-}^{\alpha}p$ a.e., this is (0.6).  $\square$

### Euler--Lagrange equation and on-shell Noether identity

For compactly supported $\varphi\in C_c^\infty(a,b)$, the same argument
has zero boundary terms.  Hence stationarity of (0.3) is the weak
Euler--Lagrange equation

$$
L_x\!\left(\tau,x,q\right)+D_{b-}^{\alpha}p(\tau)=0
\quad\text{in }\mathcal D'(a,b),
\tag{0.7}
$$

and a.e. under the regularity assumptions used below.  Combining (0.6)
with (0.7) gives the on-shell identity

$$
\int_a^b\left[L_x\cdot\eta
  +p\cdot{}^C D_{a+}^{\alpha}\eta\right]d\tau
 =h_b\cdot\eta(b)-h_a\cdot\eta(a)
\tag{0.8}
$$

for every admissible smooth $\eta$.  All Noether statements below follow
from (0.8).

---

## 1. Affine target-space symmetries and the nonlocal charges

Let $M\in\mathbb R^{n\times n}$ and $c\in\mathbb R^n$ be constant.
Consider the infinitesimal affine transformation

$$
\eta(x)=Mx+c.
\tag{1.1}
$$

Call it a **pointwise fractional symmetry** of $L$ if

$$
L_x(t,x,q)\cdot(Mx+c)+L_q(t,x,q)\cdot Mq=0
\qquad\forall(t,x,q).
\tag{1.2}
$$

Because Caputo differentiation is linear and annihilates constants,

$$
{}^C D_{a+}^{\alpha}\bigl(Mx(\tau)+c\bigr)=M q(\tau)
\tag{1.3}
$$

for every curve on which $q={}^C D_{a+}^{\alpha}x$ exists.

### Theorem 1.1 (Affine nonlocal boundary charge)

Let $x$ be a stationary curve of (0.3), with $p,h$ satisfying the trace
assumptions of Lemma 0.1.  If (1.2) holds, then

$$
\boxed{\;
h_b\cdot\bigl(Mx(b)+c\bigr)
   =h_a\cdot\bigl(Mx(a)+c\bigr).
\;}
\tag{1.4}
$$

**Proof.**  Put $\eta(\tau)=Mx(\tau)+c$ in (0.8).  By (1.3) and $p=L_q$,
the integrand in (0.8) is exactly the left side of (1.2) evaluated at
$(x(\tau),q(\tau))$, hence vanishes pointwise.  Equation (0.8) becomes
(1.4).  $\square$

The future-dependent trace $h_b$ is not a local momentum.  For a
translation symmetry there is nevertheless a genuine quantity constant
along the interior proper-time interval.

### Theorem 1.2 (Cyclic proper-time charge and its future-endpoint dependence)

Suppose $c=e$ is a constant vector satisfying

$$
L_x(t,x,q)\cdot e=0\qquad\forall(t,x,q).
\tag{1.5}
$$

Then, along every stationary curve,

$$
Q_e^{(b)}:=I_{b-}^{1-\alpha}\bigl(e\cdot p\bigr)(\tau)
\tag{1.6}
$$

is independent of $\tau\in(a,b)$.  Moreover there is a constant
$Q_e^{(b)}$ such that

$$
e\cdot p(\tau)
 =\frac{Q_e^{(b)}}{\Gamma(\alpha)}\,(b-\tau)^{\alpha-1}
 \qquad\text{a.e.},\quad \tau\in(a,b),
\tag{1.7}
$$

and, if $e\cdot p$ has an initial trace,

$$
Q_e^{(b)}
 =\Gamma(\alpha)\,(b-a)^{1-\alpha}\,e\cdot p(a+).
\tag{1.8}
$$

In particular:

1. The local value at the base event does not determine a conserved
   momentum independently of the future endpoint: for fixed $p(a+)$,
   $Q_e^{(b)}$ scales as $(b-a)^{1-\alpha}$.
2. If $e\cdot p$ is bounded in a left neighbourhood of $b$, then
   $Q_e^{(b)}=0$ and $e\cdot p=0$ a.e.  Thus a nonzero conserved
   proper-time charge necessarily has the terminal singular profile
   $(b-\tau)^{\alpha-1}$.

**Proof.**  Contract the Euler--Lagrange equation (0.7) with $e$.  By
(1.5),

$$
D_{b-}^{\alpha}(e\cdot p)=0
\quad\text{in }\mathcal D'(a,b).
\tag{1.9}
$$

Let $u=e\cdot p$ and $H=I_{b-}^{1-\alpha}u$.  Then $H'=0$ a.e., so
$H$ is constant on $(a,b)$; call its value $Q_e^{(b)}$.  Applying
$D_{b-}^{1-\alpha}$ to $H=Q_e^{(b)}$ gives

$$
u(\tau)=D_{b-}^{1-\alpha}Q_e^{(b)}
 =Q_e^{(b)}\left[-\frac{d}{d\tau}
   \frac{(b-\tau)^{\alpha}}{\Gamma(\alpha+1)}\right]
 =\frac{Q_e^{(b)}}{\Gamma(\alpha)}(b-\tau)^{\alpha-1},
$$

which is (1.7).  Setting $\tau\downarrow a$ yields (1.8).  If $u$ is
bounded near $b$, then

$$
|I_{b-}^{1-\alpha}u(t)|
 \le \|u\|_{L^\infty((b-\delta,b))}
  \frac{(b-t)^{1-\alpha}}{\Gamma(2-\alpha)}
 \longrightarrow 0
 \qquad(t\uparrow b),
$$

so $Q_e^{(b)}=0$.  $\square$

### Remark 1.3 (Poincaré specialisation)

On Minkowski space $x=(x^0,\ldots,x^d)$ with metric $\eta$, spacetime
translations are $c^\mu$ with $M=0$; infinitesimal Lorentz
transformations are $M^\mu{}_\nu$ satisfying
$\eta_{\mu\rho}M^\rho{}_\nu+\eta_{\nu\rho}M^\rho{}_\mu=0$.
Theorem 1.1 then gives

$$
h_{b,\mu}\bigl(M^\mu{}_\nu x^\nu(b)+c^\mu\bigr)
 =h_{a,\mu}\bigl(M^\mu{}_\nu x^\nu(a)+c^\mu\bigr).
\tag{1.10}
$$

For a pure cyclic translation the right side produces the vector charge
(1.6) of Theorem 1.2.  For a pure Lorentz generator one obtains a
nonlocal angular boundary charge; it is not claimed to be constant in
the interior proper time.  This distinction between cyclic translations
and rotations is exact, not a convention.

### Remark 1.4 (Dilation/contraction limit)

For $0<\alpha<1$, (1.7) has the terminal factor
$(b-\tau)^{\alpha-1}$.  At $\alpha=1$ it becomes the constant
$e\cdot p(\tau)=Q_e$, the familiar local momentum.  The passage
$\alpha\uparrow1$ is discontinuous in the boundary profile because
$(b-\tau)^{\alpha-1}\to1$ while its $L^1$ behaviour changes; this is
the same order discontinuity as in the archived quadratic calculation.

---

## 2. Proper-time translations with fixed base

Target-space translations are not the same as translations of the
proper-time parameter.  Because $a$ is fixed, an infinitesimal parameter
translation of a curve is represented by $\eta(\tau)=x'(\tau)$.
A singular term appears in the Caputo derivative of $x'$.

### Lemma 2.1 (Caputo differentiation identity)

Let $0<\alpha<1$ and $x\in C^2([a,b])$, and put
$q={}^C D_{a+}^{\alpha}x$.  Then, for every $\tau\in(a,b]$,

$$
{}^C D_{a+}^{\alpha}x'(\tau)
 =q'(\tau)
 -\frac{x'(a)}{\Gamma(1-\alpha)}\,(\tau-a)^{-\alpha}.
\tag{2.1}
$$

**Proof.**  Writing $x'(s)=x'(a)+\int_a^s x''(r)\,dr$, the fractional
semigroup gives

$$
q(t)=\frac{x'(a)}{\Gamma(2-\alpha)}(t-a)^{1-\alpha}
     +I_{a+}^{2-\alpha}x''(t).
$$

Differentiate.  Since
$\frac{1-\alpha}{\Gamma(2-\alpha)}=\frac1{\Gamma(1-\alpha)}$ and
$\frac{d}{dt}I_{a+}^{2-\alpha}x''=I_{a+}^{1-\alpha}x''={}^C D_{a+}^{\alpha}x'$,
(2.1) follows.  $\square$

### Theorem 2.1 (Fixed-base parameter-translation identity)

Let $x\in C^2([a,b])$ be a stationary curve of (0.3), let
$p=L_q$ and $h=I_{b-}^{1-\alpha}p$ satisfy the trace assumptions of
Lemma 0.1, and assume the endpoint products below exist.  Write
$L(\tau)=L(\tau,x(\tau),q(\tau))$ and
$L_t=\partial_tL(\tau,x(\tau),q(\tau))$.  Then

$$
\boxed{\;
L(b)-L(a)-\int_a^b L_t(\tau)\,d\tau
   =h_b\cdot x'(b).
\;}
\tag{2.2}
$$

**Proof.**  Apply the on-shell identity (0.8) with $\eta=x'$:

$$
\int_a^b\left[L_x\cdot x'+p\cdot{}^C D_{a+}^{\alpha}x'\right]d\tau
 =h_b\cdot x'(b)-h_a\cdot x'(a).
\tag{2.3}
$$

By (2.1),

$$
{}^C D_{a+}^{\alpha}x'
 =q'-\frac{x'(a)}{\Gamma(1-\alpha)}(\tau-a)^{-\alpha}.
$$

Therefore, putting the singular term into the integral,

$$
\int_a^b p(\tau)\,{}^C D_{a+}^{\alpha}x'(\tau)\,d\tau
 =\int_a^b p\cdot q'\,d\tau
  -x'(a)\cdot I_{b-}^{1-\alpha}p(a)
 =\int_a^b p\cdot q'\,d\tau-x'(a)\cdot h_a .
$$

Consequently the left side of (2.3) equals

$$
\int_a^b\left[L_x\cdot x'+p\cdot q'\right]d\tau
 -h_a\cdot x'(a).
$$

Since $dL/d\tau=L_t+L_x\cdot x'+p\cdot q'$,

$$
\int_a^b\left[L_x\cdot x'+p\cdot q'\right]d\tau
 =L(b)-L(a)-\int_a^b L_t\,d\tau .
$$

Returning to (2.3), the terms $-h_a\cdot x'(a)$ cancel and give
(2.2).  $\square$

### Corollary 2.2 (Smooth momenta and autonomous endpoint equality)

Under the hypotheses of Theorem 2.1:

1. If $p$ is bounded and continuous at $b$, then $h_b=0$ and

$$
L(b)=L(a)+\int_a^b L_t(\tau)\,d\tau.
\tag{2.4}
$$

2. If in addition $L$ is autonomous, $L=L(x,q)$, and $p$ is continuous
at $b$, then

$$
\boxed{\;L\!\left(x(b),q(b)\right)=L\!\left(x(a),0\right).\;}
\tag{2.5}
$$

Here $q(a+)=0$ because $x'$ is bounded.

**Proof.**  If $p$ is continuous at $b$,
$|h(t)|\le\|p\|_\infty (b-t)^{1-\alpha}/\Gamma(2-\alpha)\to0$, so
$h_b=0$.  This gives (2.4).  For autonomous $L$, $L_t=0$ and
$q(a+)=\lim_{t\downarrow a}I_{a+}^{1-\alpha}x'(t)=0$, giving (2.5).
$\square$

### Remark 2.3 (What replaces ordinary energy conservation)

For $\alpha=1$, integration by parts has no singular Caputo term and
gives the usual local energy identity

$$
L(b)-p(b)\cdot x'(b)
 =L(a)-p(a)\cdot x'(a)+\int_a^b L_t\,d\tau,
\tag{2.6}
$$

so $H=p\cdot x'-L$ is conserved for autonomous $L$.  For $0<\alpha<1$,
(2.2) contains only the terminal trace $h_b\cdot x'(b)$ after the
initial singular term cancels.  For smooth $p$ one gets the endpoint
equality (2.4), not a continuous local energy.  This is the precise
sense in which holding the base event fixed destroys proper-time
translation invariance.

---

## 3. Explicit examples showing sharpness

### 3.1 A cyclic charge that genuinely depends on the future endpoint

Take $n=2$, $c=e_1$, $a<b$, $Q\neq0$, and

$$
F_b(t)=\frac{Q}{\Gamma(\alpha)}(b-t)^{\alpha-1},
\qquad
L(t,x,q)=F_b(t)\,q_1 .
\tag{3.1}
$$

Here $L_x=0$ and $L_q=(F_b,0)$.  Since
$D_{b-}^{\alpha}F_b=0$ in $(a,b)$, every smooth curve $x$ is
stationary for (0.3).  Theorem 1.2 gives

$$
I_{b-}^{1-\alpha}F_b(t)
 =\frac{Q}{\Gamma(1-\alpha)\Gamma(\alpha)}
   \int_t^b(t-s)^{-\alpha}(b-s)^{\alpha-1}\,ds
 =Q
\tag{3.2}
$$

for every $t<b$ (use $u=(s-t)/(b-t)$ and the beta integral
$B(1-\alpha,\alpha)=\Gamma(1-\alpha)\Gamma(\alpha)$).  The initial
value is

$$
F_b(a)=\frac{Q}{\Gamma(\alpha)}(b-a)^{\alpha-1},
\qquad
Q=\Gamma(\alpha)(b-a)^{1-\alpha}F_b(a).
\tag{3.3}
$$

Thus a given local initial momentum corresponds to different conserved
charges for different future endpoints $b$; this is not removable by
rescaling.

### 3.2 A nonconstant autonomous extremal satisfying the endpoint equality

Put $a=0$, $b=1$, and $x(t)=t^2/2$.  Then

$$
q(t)={}^C D_{0+}^{\alpha}x(t)
     =\frac{t^{2-\alpha}}{\Gamma(3-\alpha)},
\qquad
q'(t)=\frac{t^{1-\alpha}}{\Gamma(2-\alpha)}.
\tag{3.4}
$$

Let $F(t)=-D_{1-}^{\alpha}q(t)$.  Because $x$ is strictly increasing on
$[0,1]$, define a potential $V$ on $[0,\tfrac12]$ by

$$
V(x(t))=\int_0^t F(r)\,x'(r)\,dr
      =\int_0^t F(r)\,r\,dr ,
\qquad V(0)=0,
\tag{3.5}
$$

so that $V'(x(t))=F(t)$.  Consider the autonomous Lagrangian

$$
L(x,q)=\frac12 q^2+V(x),\qquad 0\le x\le\tfrac12 .
\tag{3.6}
$$

Then $p=q$, $L_x=V'(x)$, and on $x(t)=t^2/2$,

$$
L_x+D_{1-}^{\alpha}p=F+D_{1-}^{\alpha}q=0,
$$

so $x$ is a genuine nonconstant extremal.  Its momentum $p=q$ is
continuous at $b=1$, so Corollary 2.2 predicts $L(b)=L(a)$.  Directly,
this is the identity

$$
\frac12 q(1)^2+\int_0^1 F(t)\,t\,dt=0.
\tag{3.7}
$$

Using the right-derivative formula for a $C^1$ function $g$,

$$
D_{1-}^{\alpha}g(t)
 =\frac{g(1)}{\Gamma(1-\alpha)}(1-t)^{-\alpha}
  -\frac1{\Gamma(1-\alpha)}
     \int_t^1(s-t)^{-\alpha}g'(s)\,ds ,
\tag{3.8}
$$

one obtains for $g=q$

$$
\int_0^1 t\,F(t)\,dt
 =-\frac{q(1)}{\Gamma(1-\alpha)}
    \int_0^1 t(1-t)^{-\alpha}\,dt
  +\frac1{\Gamma(1-\alpha)}
    \int_0^1 q'(s)\left[
       \int_0^s t(s-t)^{-\alpha}\,dt
    \right]ds .
$$

The first integral is $B(2,1-\alpha)=\Gamma(1-\alpha)/\Gamma(3-\alpha)$,
and the inner integral in the second term is
$B(2,1-\alpha)s^{2-\alpha}$.  Hence, with $q(1)=1/\Gamma(3-\alpha)$,

$$
\int_0^1 t\,F(t)\,dt
 =-\frac{1}{\Gamma(3-\alpha)^2}
  +\frac{1}{\Gamma(3-\alpha)}
    \int_0^1 q'(s)s^{2-\alpha}\,ds .
$$

Since $q'(s)=s^{1-\alpha}/\Gamma(2-\alpha)$,

$$
\int_0^1 q'(s)s^{2-\alpha}\,ds
 =\frac1{\Gamma(2-\alpha)(4-2\alpha)}
 =\frac1{2\Gamma(3-\alpha)}.
$$

Therefore

$$
\int_0^1 t\,F(t)\,dt
 =-\frac{1}{\Gamma(3-\alpha)^2}
  +\frac{1}{2\Gamma(3-\alpha)^2}
 =-\frac12\,q(1)^2,
$$

which proves (3.7).  This example also shows that (2.5) is not merely a
statement about constant extremals.

### 3.3 Singular terminal trace

If one chooses $F(t)=(1-t)^{\alpha-1}/\Gamma(\alpha)$ and
$L(t,x,q)=F(t)q$, then again every smooth $x$ is stationary, but now
$h_b=1$.  Setting $x'(t)=t-c$, $c=1/(2-\alpha)$, gives
$q(1)={}^C D_{0+}^{\alpha}x(1)=0$, so the endpoint products in (2.2)
are finite.  Then (2.2) reduces to

$$
-\int_0^1 F'(t)\,q(t)\,dt=x'(1)=1-c=\frac{1-\alpha}{2-\alpha}.
\tag{3.9}
$$

This is checked numerically in `verify.py`.  It confirms that the
terminal boundary term in (2.2) is real and cannot be dropped when $p$
has the kernel singularity.

---

## 4. Scope, limitations, and relation to archived work

### 4.1 What is proved

1. The trace integration-by-parts formula (0.6) and the general
   fractional Euler--Lagrange equation (0.7).
2. The affine symmetry boundary charge (1.4), including the Poincaré
   translations/Lorentz-generator specialization (1.10).
3. The cyclic-coordinate proper-time charge (1.6)--(1.7), its inverse
   trace formula (1.8), and the terminal-singularity dichotomy.
4. The fixed-base parameter-translation identity (2.2) and the
   autonomous endpoint equality (2.5).
5. Explicit examples showing future-endpoint dependence, a nonconstant
   autonomous extremal, and the nonzero terminal trace.

### 4.2 What is not claimed

- The theorem is for $0<\alpha<1$.  Orders $1<\alpha<2$ have a different
  Caputo boundary structure and are outside this report.
- Only pointwise affine symmetries (1.1) are treated.  A general
  nonlinear symmetry $M(x)$ does not commute with Caputo
  differentiation because there is no chain rule for ${}^C D_{a+}^{\alpha}$;
  it requires a different nonlocal formalism.
- The cyclic charge is a nonlocal functional involving
  $I_{b-}^{1-\alpha}p$ and the future endpoint.  It is not a local
  stress-energy component, and no claim is made about positivity of any
  physical energy.
- The affine boundary identity for rotations is an endpoint equality,
  not an interior conservation law.  Only cyclic translations give an
  interior-in-$\tau$ constant charge.
- No literature-priority claim is made.

### 4.3 Relation to the archived Part III report

The archived report (`smy3daw2a/m3`) proved:

- the right kernel lemma $D_{b-}^{\alpha}g=0\Rightarrow
  g=C(b-t)^{\alpha-1}/\Gamma(\alpha)$ (Lemma 2.1);
- the quadratic proper-time action obstructions for $0<\alpha<1$ and
  $1<\alpha<2$ (Theorems 2.2 and 2.5);
- the observation in Remark 2.7 that for the quadratic action the
  constant coefficient $C_\mu$ is not a local initial momentum.

The present report does **not** re-prove those action results.  It uses
the general fractional calculus setup of Section 0 to settle the
corresponding open point for general Lagrangians: the affine
target-space boundary charge, the general cyclic proper-time charge and
its exact endpoint dependence, and the parameter-translation boundary
law replacing local energy conservation.  The explicit nonconstant
autonomous example and the singular-trace check are new.

---

## 5. Deterministic verification

The script [`verify.py`](verify.py) checks, at several values of
$\alpha$:

1. the beta integral underlying the kernel trace (0.6)/(3.2);
2. the exact integration-by-parts identity for $p(t)=1+t$ and
   $\eta(t)=t^2$;
3. the Caputo differentiation lemma (2.1);
4. the trace formula (1.8) and explicit dependence of
   $Q_e^{(b)}$ on $b$;
5. the affine rotation boundary identity on a weak free extremal;
6. the autonomous endpoint integral (3.7);
7. the nonautonomous parameter identity (2.2) with $p$ continuous at
   $b$;
8. the singular-terminal identity (3.9) with $h_b=1$.

The saved output [`verify_output.txt`](verify_output.txt) ends in
`ALL CHECKS PASSED`.
