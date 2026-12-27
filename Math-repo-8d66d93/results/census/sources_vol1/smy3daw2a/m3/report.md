# Fractional variational principles for relativistic point particles

## Proper-time covariance, order obstructions, and mass-shell failure

Member `m3`, swarm `smy3daw2a`.  This report is self-contained.  The
verification script [`verify.py`](verify.py) and its saved output
[`verify_output.txt`](verify_output.txt) accompany the analytic arguments.

---

## 0. Setting, conventions, and function spaces

We work in Minkowski space $M=\mathbb R^{1+d}$ with metric
$$
\eta_{\mu\nu}=\operatorname{diag}(1,-1,\ldots,-1)
$$
and set $c=1$ in all proofs.  Dimensional restoration is recorded in
Remark 0.3.  Coordinates are $x=(x^0,\mathbf x)$ and a worldline is a map
$x:I\to M$, $I$ an interval.  Positions of indices are irrelevant to the
coordinate-time counterexamples and are stated when used.

A $C^1$ worldline is **future timelike** if
$$
u^\mu=\frac{dx^\mu}{d\tau},\qquad
u^0>|\mathbf u|,\qquad \eta_{\mu\nu}u^\mu u^\nu=1.
$$
Here $\tau$ is proper time, defined only after the unit-speed gauge
condition has been imposed.  In the usual $c$-restored notation
$d\tau=c^{-1}\sqrt{\eta_{\mu\nu}dx^\mu dx^\nu}$ and $u^2=c^2$.

### Fractional operators

Let $-\infty<a<b<\infty$.  For $\beta>0$ define the left and right
Riemann--Liouville integrals
$$
I_{a+}^{\beta}f(t)=\frac1{\Gamma(\beta)}
 \int_a^t (t-s)^{\beta-1}f(s)\,ds,\qquad
I_{b-}^{\beta}f(t)=\frac1{\Gamma(\beta)}
 \int_t^b (s-t)^{\beta-1}f(s)\,ds .
$$
All powers here are positive real powers; no complex branch of a
fractional power is needed in this report.

For $0<\alpha<1$, the left Caputo derivative is
$$
{}^C D_{a+}^{\alpha}x(t)
 =I_{a+}^{1-\alpha}x'(t)
 =\frac1{\Gamma(1-\alpha)}\int_a^t (t-s)^{-\alpha}x'(s)\,ds .
\tag{0.1}
$$
For $1<\alpha<2$ we use the standard Caputo branch
$$
{}^C D_{a+}^{\alpha}x(t)=I_{a+}^{2-\alpha}x''(t).
\tag{0.2}
$$
The order-one derivative is the ordinary derivative.  The jump between
the one-sided limits at an integer order is genuine for Caputo
derivatives unless the corresponding initial jets vanish; for instance
${}^C D_{a+}^{\alpha}x=0$ on an affine function when $1<\alpha<2$, while
for $0<\alpha<1$ it is given by (4.8) below.

For $0<\alpha<1$ the left and right Riemann--Liouville (RL) derivatives
are
$$
D_{a+}^{\alpha}f=\frac{d}{dt}I_{a+}^{1-\alpha}f,\qquad
D_{b-}^{\alpha}f=-\frac{d}{dt}I_{b-}^{1-\alpha}f .
\tag{0.3}
$$
For $1<\alpha<2$, the right RL derivative used below is
$$
D_{b-}^{\alpha}f=\frac{d^2}{dt^2}I_{b-}^{2-\alpha}f .
\tag{0.4}
$$
Equations (0.3)--(0.4) are understood distributionally when $f$ is only
locally integrable.  The pairing of distributions uses
$\langle T',\varphi\rangle=-\langle T,\varphi'\rangle$.

We use the following standard spaces:
- $C^1([a,b])$ and $C^2([a,b])$ for classical extremals;
- $C_c^\infty(a,b)$ for compactly supported test variations;
- $L^1(a,b)$ for the kernel lemma, and $L^2(a,b)$ when a quadratic
  action is written.

The elementary fractional-integral identities used below are
$$
I_{a+}^{\beta}t^{\mu-1}=\frac{\Gamma(\mu)}
 {\Gamma(\mu+\beta)}(t-a)^{\mu+\beta-1}
\quad(\mu>0),
\tag{0.5}
$$
and the corresponding right-sided identity obtained by $t\mapsto b-t$.
They follow directly from the beta integral.

### Remark 0.1 (What is differentiated)

There are three inequivalent objects that occur in fractional
relativistic mechanics:

1. a derivative with respect to laboratory coordinate time $t=x^0$, which
   is attached to a foliation and is not a Lorentz-covariant operation on
   worldlines;
2. a derivative with respect to proper time $\tau$, which is a scalar
   parameter along a timelike worldline but depends nonlocally on the
   entire worldline when the latter is varied;
3. a derivative with respect to an arbitrary worldline parameter
   $\sigma$, which is not geometric unless accompanied by the ordinary
   reparametrization density.

This report is about (2) and its comparison with (1).  Fractional powers
of spacetime differential operators are deliberately outside its scope.

### Remark 0.2 (Covariance criterion)

Let $\Lambda\in O(1,d)^\uparrow$ and $c\in M$.  The active Poincaré
transformation of a proper-time parametrized worldline is
$$
x'^\mu(\tau)=\Lambda^\mu{}_\nu x^\nu(\tau)+c^\mu .
\tag{0.6}
$$
A model is Poincaré covariant if the equations/action are mapped under
(0.6), and if every derivative or momentum assigned to the worldline
transforms as the corresponding tensor.  A vanishing spatial tensor
component in one inertial frame must vanish in all inertial frames; this
is the test used in Proposition 1.2.

### Remark 0.3 (Dimensions and the unavoidable fractional scale)

Let $T$ denote time and $M$ mass.  In $c=1$ units a four-momentum has
dimension $M$.  Since
$$
[D_\tau^\alpha x]=T^{1-\alpha},\qquad
\left[\int d\tau\right]=T,\qquad [S]=MT,
$$
the coefficient $K$ in a quadratic action
$S=(K/2)\int \eta_{\mu\nu}q^\mu q^\nu\,d\tau$, with
$q=D_\tau^\alpha x$, must have dimension $MT^{2\alpha-2}$.  Hence the
canonical object
$$
\pi_\mu=K\,\eta_{\mu\nu}q^\nu
$$
has dimension $MT^{\alpha-1}$, not the dimension $M$ of momentum unless
$\alpha=1$.  A physical momentum requires a further positive time scale
$\tau_*$:
$$
P_\mu=\tau_*^{\,1-\alpha}\pi_\mu .
\tag{0.7}
$$
Thus every $\alpha\neq1$ proper-time action introduces a scale
$\tau_*$ (equivalently a base-time scale) that is absent from special
relativity.  This dimensional fact is independent of the dynamical
obstructions below and does not disappear under nondimensionalization:
it reappears as explicit factors $(t-a)^{1-\alpha}$ in inertial
solutions.

---

## 1. Proper-time covariance and the failure of coordinate-time Caputo operators

### Proposition 1.1 (Proper-time Caputo operators are Poincaré covariant)

Fix an interval $I$ and a base event at proper time $\tau_0\in I$.  Let
$x\in C^1(I)$.  For every proper Poincaré transformation (0.6), proper
time is unchanged and, for every order $\alpha>0$ for which the Caputo
derivative is defined at the stated regularity,
$$
{}^C D_{\tau_0+}^{\alpha}x'^\mu
   =\Lambda^\mu{}_\nu\,{}^C D_{\tau_0+}^{\alpha}x^\nu .
\tag{1.1}
$$
Consequently every scalar action built from proper-time Caputo
derivatives with contractions by $\eta$ and integration $d\tau$ over a
proper-time interval is Poincaré invariant.

**Proof.**  Proper time is defined from the invariant line element, so
$\tau'=\tau$.  The Caputo derivative is a linear operator in the
parameter $\tau$ with scalar kernel $(t-s)^{-\alpha}$ and zero on constant
functions.  Therefore
$$
{}^C D_{\tau_0+}^{\alpha}(\Lambda^\mu{}_\nu x^\nu+c^\mu)
 =\Lambda^\mu{}_\nu{}^C D_{\tau_0+}^{\alpha}x^\nu
 +c^\mu{}^C D_{\tau_0+}^{\alpha}1
 =\Lambda^\mu{}_\nu{}^C D_{\tau_0+}^{\alpha}x^\nu ,
$$
since the Caputo derivative of a constant vanishes in both order
branches (0.1) and (0.2).  $\square$

### Proposition 1.2 (Coordinate-time Caputo derivative is not a four-vector)

Let $0<\alpha<1$.  Consider one physical inertial worldline which is at
rest in an inertial frame $S'$ and moves with speed $v\in(0,1)$ in another
inertial frame $S$.  Choose the origins so that the base event is
$t=t'=0$ in both frames.  Define the coordinate-time fractional
four-tuple
$$
F^\mu(t)=\bigl({}^C D_{0+}^{\alpha}x^0(t),\,
                {}^C D_{0+}^{\alpha}x^1(t)\bigr)
\quad\text{in }S,
$$
and analogously $F'^\mu(t')$ in $S'$.  Then $F$ is not the coordinate
representation of a Lorentz four-vector along the worldline.

**Proof.**  In $S$ the worldline is $x(t)=vt$, $t\ge0$.  By (0.1),
$$
{}^C D_{0+}^{\alpha}x(t)
 =\frac{v}{\Gamma(1-\alpha)}\int_0^t (t-s)^{-\alpha}\,ds
 =\frac{v\,t^{1-\alpha}}{\Gamma(2-\alpha)}\neq0
\quad(t>0).
\tag{1.2}
$$
The Lorentz transformation to the comoving frame is
$$
t'=\gamma_v(t-vx)=\gamma_v(1-v^2)t=\frac{t}{\gamma_v},\qquad
x'=\gamma_v(x-vt)=0,
\qquad \gamma_v=(1-v^2)^{-1/2}.
$$
In $S'$ the worldline is identically at rest, so
$$
{}^C D_{0+}^{\alpha}x'(t')=0 .
\tag{1.3}
$$
A four-vector vanishing in one frame must vanish in every frame, whereas
(1.2) is nonzero in $S$ and (1.3) is zero in $S'$.  The failure occurs even
though the two base hypersurfaces $t=0$ and $t'=0$ meet the worldline at
the same event.  $\square$

### Remark 1.3 (Base hyperplanes and arbitrary parameters)

The example of Proposition 1.2 isolates the pure Lorentz-scaling
failure: the comoving time is $t'=t/\gamma_v$.  A coordinate-time
Caputo derivative also fixes a spacelike hyperplane as its lower limit;
under a boost that hyperplane tilts.  Thus coordinate-time fractional
operators choose a foliation even before any dynamical equation is
written.

For comparison, the Caputo operator is not a reparametrization tensor in
an arbitrary curve parameter either.  For $0<\alpha<1$ and $\lambda>0$,
if $g(t)=f(\lambda t)$ then
$$
{}^C D_{0+}^{\alpha}g(t)
 =\lambda^\alpha\bigl({}^C D_{0+}^{\alpha}f\bigr)(\lambda t).
\tag{1.4}
$$
This follows immediately from the substitution $r=\lambda s$ in (0.1).
An ordinary tangent scales with weight one under a change of parameter,
whereas (1.4) has operator weight $\lambda^\alpha$; only $\alpha=1$
gives the tangent weight.  Proper time avoids this ambiguity because it
is fixed by the metric, but then the fractional derivative is a history
functional of the worldline rather than a local jet.  This is the source
of the Euler--Lagrange obstructions in Section 2.

### Proposition 1.4 (Only the ordinary power preserves local reparametrization invariance)

For a future timelike worldline and constants $A\neq0$, $\gamma\in\mathbb R$,
consider the local "power-law Nambu--Goto" action
$$
S_\gamma[x;\lambda]=-A\int_{\lambda_1}^{\lambda_2}
 \bigl(\eta_{\mu\nu}\dot x^\mu(\lambda)
                   \dot x^\nu(\lambda)\bigr)^{\gamma/2}\,d\lambda .
\tag{1.5}
$$
It is invariant under every increasing smooth reparametrization
$\lambda=\psi(\sigma)$ if and only if $\gamma=1$.

**Proof.**  Put $\dot x_\lambda=(d x/d\sigma)/\psi'(\sigma)
=\dot x_\sigma/\psi'$.  Then
$$
d\lambda=\psi'(\sigma)d\sigma,\qquad
\bigl(\eta\dot x_\lambda\dot x_\lambda\bigr)^{\gamma/2}
 =(\psi')^{-\gamma}
  \bigl(\eta\dot x_\sigma\dot x_\sigma\bigr)^{\gamma/2},
$$
so the transformed integrand differs by the factor
$(\psi')^{1-\gamma}$.  Since the line element inside the power is
strictly positive on timelike curves and $\psi'>0$ can take arbitrary
positive values, equality for all $\psi$ forces $1-\gamma=0$.  There is
no nontrivial fractional power of the local line element that is
reparametrization invariant.  $\square$

---

## 2. Proper-time quadratic kinetic actions

Let $a<b$ and consider the Poincaré-invariant quadratic action
$$
S_\alpha^{(2)}[x]
 =\frac K2\int_a^b
 \eta_{\mu\nu}\,
 {}^C D_{a+}^{\alpha}x^\mu(\tau)\,
 {}^C D_{a+}^{\alpha}x^\nu(\tau)\,d\tau ,
 \qquad K\neq0 .
\tag{2.1}
$$
We treat separately $0<\alpha<1$ and $1<\alpha<2$.  The integer case
$\alpha=2$ is an acceleration action and is analysed in Section 3.

### Lemma 2.1 (Kernel of the right RL derivative)

Let $0<\alpha<1$, put $\beta=1-\alpha$, and let $g\in L^1(a,b)$.  Then,
in $\mathcal D'(a,b)$,
$$
D_{b-}^{\alpha}g=0
\quad\Longleftrightarrow\quad
g(t)=C\,\frac{(b-t)^{\alpha-1}}{\Gamma(\alpha)}
\quad\text{a.e.}
\tag{2.2}
$$
for some constant $C$.

**Proof.**  Set $h=I_{b-}^{\beta}g$.  By (0.3),
$D_{b-}^{\alpha}g=-h'$.  The distribution equation $D_{b-}^{\alpha}g=0$
therefore says that the $L^1$ function $h$ has distributional derivative
zero, hence $h=C$ a constant a.e.  Apply $D_{b-}^{\beta}$ to both sides.
For $g\in L^1$, the right RL derivative is a left inverse of the right
fractional integral:
$$
D_{b-}^{\beta}I_{b-}^{\beta}g
 =-\frac{d}{dt}I_{b-}^{1-\beta}I_{b-}^{\beta}g
 =-\frac{d}{dt}I_{b-}^{1}g
 =-\frac{d}{dt}\int_t^b g(s)\,ds
 =g
\tag{2.3}
$$
a.e.  On the other hand, by (0.5),
$$
I_{b-}^{1-\beta}C=I_{b-}^{\alpha}C
 =\frac{C(b-t)^{\alpha}}{\Gamma(\alpha+1)},
$$
so
$$
D_{b-}^{\beta}C
 =-\frac{d}{dt}\frac{C(b-t)^{\alpha}}{\Gamma(\alpha+1)}
 =\frac{C(b-t)^{\alpha-1}}{\Gamma(\alpha)}.
$$
This gives (2.2), and the reverse implication follows by direct
differentiation.  $\square$

### Theorem 2.2 (Quadratic action, order $0<\alpha<1$)

Let $0<\alpha<1$ and let $S_\alpha^{(2)}$ be the action (2.1).

1. **Weak Euler--Lagrange equation.**  Write
   $q^\mu={}^C D_{a+}^{\alpha}x^\mu$ and
   $p_\mu=K\eta_{\mu\nu}q^\nu$.  A curve $x$ with $x'\in L^1$ and
   $q\in L^2$ is stationary against compactly supported variations
   $\varphi\in C_c^\infty(a,b)^{1+d}$ if and only if
$$
   D_{b-}^{\alpha}p_\mu=0\qquad(\mu=0,\ldots,d)
   \tag{2.4}
$$
   in $\mathcal D'(a,b)$.  Consequently every stationary curve satisfies
$$
   p_\mu(\tau)=C_\mu\,\frac{(b-\tau)^{\alpha-1}}{\Gamma(\alpha)}
   \tag{2.5}
$$
   for constants $C_\mu$.
2. **No nontrivial bounded/classical extremals.**  If in addition
   $x\in C^1([a,b])$ (so $u=x'$ is bounded near $a$), then the only
   stationary curve is $x=\text{constant}$.  In particular no unit-speed
   timelike worldline extremizes (2.1).
3. **Unbounded or non-timelike weak extremals.**  If $C_\mu\neq0$ and
   $C=C_\mu\eta^{\mu\nu}C_\nu>0$ (future timelike), then
$$
   u^\mu(\tau)
   =\frac{(b-a)^{\alpha-1}}{K\,\Gamma(\alpha)^2}\,C^\mu\,
      (\tau-a)^{\alpha-1}+o\bigl((\tau-a)^{\alpha-1}\bigr)
   \qquad(\tau\downarrow a),
   \tag{2.6}
$$
   and $p^2(\tau)=C(b-\tau)^{2\alpha-2}/\Gamma(\alpha)^2$ diverges as
   $\tau\uparrow b$.  Hence it cannot satisfy a positive constant mass
   shell $p^2=m^2$ for $0<\alpha<1$.

**Proof.**

For any $\varphi\in C_c^\infty(a,b)$, the Caputo operator is linear and
$\varphi(a)=0$, so
$$
\delta q^\mu={}^C D_{a+}^{\alpha}\varphi^\mu
 =I_{a+}^{1-\alpha}(\varphi^\mu)'.
$$
Using the Fubini identity for adjoint fractional integrals,
$$
\begin{aligned}
\int_a^b p_\mu(t)\,(I_{a+}^{1-\alpha}\varphi'^\mu)(t)\,dt
 &=\int_a^b (I_{b-}^{1-\alpha}p_\mu)(s)\,(\varphi^\mu)'(s)\,ds \\
 &=-\bigl\langle (I_{b-}^{1-\alpha}p_\mu)',\varphi^\mu\bigr\rangle \\
 &=\bigl\langle D_{b-}^{\alpha}p_\mu,\varphi^\mu\bigr\rangle .
\end{aligned}
\tag{2.7}
$$
Thus the first variation vanishes for all compactly supported
$\varphi$ iff (2.4).  Lemma 2.1 yields (2.5).

Now let $x\in C^1([a,b])$ and suppose (2.5).  Since
$p_\mu=K\,\eta_{\mu\nu}I_{a+}^{1-\alpha}u^\nu$, with $|u|\le M$, we have
$$
|p(t)|\le \frac{|K|\,M}{\Gamma(1-\alpha)}
 \int_a^t(t-s)^{-\alpha}\,ds
 =\frac{|K|\,M\,(t-a)^{1-\alpha}}{\Gamma(2-\alpha)}
 \longrightarrow 0\qquad(t\downarrow a).
\tag{2.8}
$$
On the other hand, (2.5) has the finite limit
$p(a+)=C_\mu(b-a)^{\alpha-1}/\Gamma(\alpha)$ because
$b-a>0$ and $\alpha-1>-1$.  Hence every $C_\mu=0$.  Then $p=0$, and since $K\neq0$,
$I_{a+}^{1-\alpha}u=0$.  Applying $D_{a+}^{1-\alpha}$ and using the
left-sided analogue of (2.3) gives $u=0$ a.e., hence $x$ is constant.
This proves part 2.

For part 3, $p^\mu(t)=C^\mu(b-t)^{\alpha-1}/\Gamma(\alpha)$ is smooth
near $a$ because $b>0$ (shifting $a=0$ without loss).  Its value at $0$
is $p^\mu(0)=C^\mu b^{\alpha-1}/\Gamma(\alpha)$.  Since
$q^\mu=p^\mu/K$ and $q^\mu=I_{0+}^{1-\alpha}u^\mu$, applying
$K^{-1}D_{0+}^{1-\alpha}$ gives
$$
u^\mu(t)
 =\frac1K D_{0+}^{1-\alpha}p^\mu(t)
 =\frac{p^\mu(0)}{K\,\Gamma(\alpha)}t^{\alpha-1}+O(t^\alpha)
 =\frac{C^\mu\,b^{\alpha-1}}{K\,\Gamma(\alpha)^2}t^{\alpha-1}
   +O(t^\alpha),
$$
which is (2.6).  Since $2\alpha-2<0$, $p^2$ blows up at $b$ for a
timelike $C$.  $\square$

### Remark 2.3 (Constrained unit-speed variations)

Part 2 of Theorem 2.2 concerns unconstrained variations and therefore
does not directly forbid unit-speed extremals: the pointwise constraint
$u^2=1$ introduces a Lagrange multiplier.  The constrained case is
different and must be checked separately.

Fix a future timelike unit vector $u$ and an inertial line
$$
x_u(\tau)=x_0+u(\tau-a),\qquad u^2=1.
\tag{2.9}
$$
For $0<\alpha<1$, its fractional velocity is
$$
q^\mu(\tau)
 =I_{a+}^{1-\alpha}u^\mu
 =u^\mu\,\frac{(\tau-a)^{1-\alpha}}{\Gamma(2-\alpha)}.
\tag{2.10}
$$
Under first-order variations tangent to $u^2=1$ and compactly supported
inside $(a,b)$, every constrained stationary line satisfies the
multiplier equation
$$
D_{b-}^{\alpha}p_\mu-\frac{d}{d\tau}(\lambda u_\mu)=0
\tag{2.11}
$$
for some scalar function $\lambda$.  To see that the inertial lines are
indeed constrained-stationary, work in the rest frame of $u$, where
$u=(1,\mathbf 0)$.  The tangent constraint gives
$\delta u^0=0$; with $\delta x^0(a)=\delta x^0(b)=0$ this forces
$\delta x^0=0$.  Since $q$ has only a time component, the first
variation $\int p_\mu\,\delta q^\mu$ vanishes.  Lorentz covariance
extends this to all future timelike unit $u$.

The canonical covector on (2.9) is, by (2.10),
$$
p_\mu=K\,\frac{(\tau-a)^{1-\alpha}}{\Gamma(2-\alpha)}\,u_\mu .
\tag{2.12}
$$
Its invariant norm is
$$
p^2=K^2\,\frac{(\tau-a)^{2(1-\alpha)}}{\Gamma(2-\alpha)^2}
\quad\text{if }u^2=1,
\tag{2.13}
$$
which varies with $\tau$ and is unbounded as $\tau\to\infty$ for
$0<\alpha<1$.  Even after multiplying by any constant scale
$\tau_*^{1-\alpha}$ as in Remark 0.3, the factor
$(\tau-a)^{2(1-\alpha)}$ remains nonconstant.  Thus the constrained
quadratic action can have inertial extremals, but its canonical momentum
cannot have the constant positive mass shell $p^2=m^2$ unless
$\alpha=1$ (or the multiplier is redefined after the fact, which is no
longer the momentum of the action).

### Remark 2.4 (The limit $\alpha\to1$)

For $\alpha=1$, (2.12) becomes $p_\mu=K u_\mu$, a constant along an
inertial line.  Setting $K=m$ (in $c=1$ units) gives the usual mass
shell $p^2=m^2$ and ordinary four-momentum.  On the unit-speed constraint, this
quadratic action and the ordinary square-root Nambu--Goto action have
the same free inertial worldlines; their off-shell forms differ.

### Theorem 2.5 (Quadratic action, order $1<\alpha<2$)

Let $1<\alpha<2$, put $\gamma=2-\alpha\in(0,1)$, and let
$S_\alpha^{(2)}$ be (2.1) on $C^2([a,b])$.  Then:

1. The weak Euler--Lagrange equation is
$$
   \left(I_{b-}^{\gamma}p_\mu\right)''=0
   \qquad\text{in }\mathcal D'(a,b),
   \tag{2.14}
$$
   with $p_\mu=K\eta_{\mu\nu}{}^C D_{a+}^{\alpha}x^\nu$.
   Consequently
$$
   p_\mu(\tau)=
    A_\mu\,\frac{(b-\tau)^{\alpha-2}}{\Gamma(\alpha-1)}
   +B_\mu\,\frac{(b-\tau)^{\alpha-1}}{\Gamma(\alpha)} .
   \tag{2.15}
$$
2. Every $C^2$ stationary curve is affine:
$$
   x^\mu(\tau)=x_0^\mu+v^\mu\tau,\qquad x''=0,\qquad
   {}^C D_{a+}^{\alpha}x=0,\qquad p_\mu=0 .
   \tag{2.16}
$$
   Thus there is no nonzero canonical momentum and no positive mass
   shell for a smooth extremal.
3. If a nonzero solution of (2.14) is bounded at the initial endpoint in
   the sense that $p(a+)=0$ (as happens for $x\in C^2$), then its
   acceleration blows at the terminal endpoint as
$$
   x''^\nu(t)\sim \frac{C^\nu}{K}\,
       \frac{(b-a)\,\Gamma(2\gamma)}{\Gamma(\gamma)}
       (b-t)^{-2\gamma},\qquad t\uparrow b,\quad C_\mu\neq0 ,
   \tag{2.17}
$$
   where $C_\mu$ is given in (2.18) and $C^\nu=\eta^{\nu\mu}C_\mu$.

**Proof.**  Since $q^\mu=I_{a+}^{\gamma}x''^\mu$, variation gives
$$
\delta S
 =\int p_\mu(t)\,(I_{a+}^{\gamma}\delta x''^\mu)(t)\,dt
 =\bigl\langle (I_{b-}^{\gamma}p_\mu)'',\delta x^\mu\bigr\rangle ,
$$
hence (2.14).  The second derivative of $h=I_{b-}^{\gamma}p$ vanishes,
so $h(t)=C_0+C_1t$.  Apply $D_{b-}^{\gamma}$ to both sides.  Using (0.5)
and the definition (0.4) in its order-$\gamma$ form gives
$$
D_{b-}^{\gamma}1=\frac{(b-t)^{-\gamma}}{\Gamma(1-\gamma)}
 =\frac{(b-t)^{\alpha-2}}{\Gamma(\alpha-1)},\qquad
D_{b-}^{\gamma}(b-t)=\frac{(b-t)^{1-\gamma}}{\Gamma(2-\gamma)}
 =\frac{(b-t)^{\alpha-1}}{\Gamma(\alpha)} ,
$$
which yields (2.15).

Now let $x\in C^2$.  Then
$$
|q(t)|=\left|I_{a+}^{\gamma}x''(t)\right|
 \le \frac{\|x''\|_\infty(t-a)^\gamma}{\Gamma(\gamma+1)}
 \longrightarrow0\qquad(t\downarrow a),
$$
so $p_\mu(a+)=0$.  Evaluating (2.15) at $t=a$ gives
$$
A_\mu\frac{(b-a)^{\alpha-2}}{\Gamma(\alpha-1)}
 +B_\mu\frac{(b-a)^{\alpha-1}}{\Gamma(\alpha)}=0,
\qquad
B_\mu=-\frac{(\alpha-1)A_\mu}{b-a}.
$$
Substituting back and using
$\Gamma(\alpha)=(\alpha-1)\Gamma(\alpha-1)$ yields
$$
p_\mu(t)
 =\frac{A_\mu}{(b-a)\Gamma(\alpha-1)}\,
   (t-a)(b-t)^{\alpha-2}
 = C_\mu\,(t-a)(b-t)^{-\gamma},
\tag{2.18}
$$
where
$$
C_\mu=\frac{A_\mu}{(b-a)\Gamma(\alpha-1)}
     =-\frac{B_\mu}{\Gamma(\alpha)}.
\tag{2.18a}
$$
If $C_\mu=0$, then $p=0$ and $I_{a+}^{\gamma}x''=0$ (since $K\neq0$);
applying $D_{a+}^{\gamma}$ gives $x''=0$, proving (2.16).

It remains to rule out $C\neq0$.  Shift $a=0$, $b=T$, and consider the
scalar function $f(t)=t(T-t)^{-\gamma}$.  Since $f(0)=0$,
$$
D_{0+}^{\gamma}f(t)
 =I_{0+}^{1-\gamma}f'(t)
 =\frac1{\Gamma(1-\gamma)}
  \int_0^t(t-s)^{-\gamma}
  \bigl[(T-s)^{-\gamma}+\gamma s(T-s)^{-\gamma-1}\bigr]\,ds .
\tag{2.19}
$$
Put $t=T-\delta$ and $v=T-s$.  The region $v\asymp\delta$ dominates as
$\delta\downarrow0$.  With $v=\delta w$,
$$
D_{0+}^{\gamma}f(T-\delta)
 \sim \frac{\gamma T\,\delta^{-2\gamma}}{\Gamma(1-\gamma)}
 \int_1^\infty (w-1)^{-\gamma}w^{-\gamma-1}\,dw .
$$
The remaining terms are
$o(\delta^{-2\gamma})$: the term without the factor $T-v$ scales at
most like $\delta^{1-2\gamma}$ (or $O(1)$ when $\gamma\le\tfrac12$),
and the far region is $O(1)$.  Finally,
$$
\int_1^\infty (w-1)^{-\gamma}w^{-\gamma-1}\,dw
 =\int_0^\infty u^{-\gamma}(1+u)^{-\gamma-1}\,du
 =B(1-\gamma,2\gamma)
 =\frac{\Gamma(1-\gamma)\Gamma(2\gamma)}{\Gamma(1+\gamma)}.
$$
Hence
$$
D_{0+}^{\gamma}f(T-\delta)
 \sim \gamma T\,\frac{\Gamma(2\gamma)}{\Gamma(1+\gamma)}
       \delta^{-2\gamma}
 =T\,\frac{\Gamma(2\gamma)}{\Gamma(\gamma)}\,
   \delta^{-2\gamma}.
\tag{2.20}
$$
Restoring the coefficient $C_\mu$ from (2.18), raising the index, and
using $x''^\nu=(1/K)D_{0+}^{\gamma}p^\nu$ (because
$p=K I_{a+}^{\gamma}x''$ and $K\neq0$) gives (2.17).  Since $2\gamma>0$,
a nonzero $C_\mu$ contradicts $x''\in C([0,T])$.  This completes the
proof.  $\square$

### Remark 2.6 (Order discontinuity)

For $1<\alpha<2$, an affine line has
${}^C D_{a+}^{\alpha}x=I_{a+}^{2-\alpha}x''=0$.  Thus affine inertial
lines are stationary, but the action assigns them zero canonical
momentum.  A positive rest mass would have to be put in by an extra
term or an extra scale.  This is the Caputo integer-order
discontinuity already visible in (0.1)--(0.2).  The result is formally
verified in `verify.py` (Sections 3--6).

### Remark 2.7 (Translation invariance does not give a local conserved momentum)

The action (2.1) is invariant under constant spacetime translations
$x^\mu\mapsto x^\mu+a^\mu$, because ${}^C D_{a+}^{\alpha}a^\mu=0$.
In a local first-order Lagrangian this would yield a conserved canonical
four-momentum.  Here the Euler--Lagrange equation for $0<\alpha<1$ is
$D_{b-}^{\alpha}p_\mu=0$, whose $L^1$ solutions are
$p_\mu=C_\mu(b-\tau)^{\alpha-1}/\Gamma(\alpha)$, not constants.  The
constants $C_\mu$ are fixed by the terminal/base data of the fractional
operator, not by a local initial momentum, and the norm $p^2$ is not
conserved along the curve.  For $1<\alpha<2$, every smooth extremal has
$p_\mu=0$ (Theorem 2.5).  Thus Poincaré invariance of the action
coexists with the absence of a finite local conserved energy--momentum
four-vector.

---

## 3. Local acceleration action ($\alpha=2$) and the Ostrogradsky ghost

The integer Caputo order $\alpha=2$ gives the local action
$$
S_{A,B}[x]=\int_a^b\left[
 \frac A2\,\eta_{\mu\nu}\ddot x^\mu\ddot x^\nu
 +\frac B2\,\eta_{\mu\nu}\dot x^\mu\dot x^\nu
 \right]d\tau,\qquad A\neq0 .
\tag{3.1}
$$
It is Poincaré invariant and has a well-defined local initial-value
problem, but it is a higher-derivative action.

### Proposition 3.1 (Ostrogradsky instability)

For every $A\neq0$ and every $B$, the Hamiltonian of (3.1) is unbounded
below on the Ostrogradsky phase space.  Consequently adding a local
second-proper-time derivative with nonzero kinetic coefficient cannot
produce a stable fractional-limit model; the sign of $A$ does not help.

**Proof.**  Because the action is a sum of four decoupled scalar
component actions with Minkowski-sign coefficients, it suffices to
consider one component with $L=\frac A2\ddot x^2+\frac B2\dot x^2$.
The Euler--Lagrange equation is
$$
A x^{(4)}-B\ddot x=0.
\tag{3.2}
$$
Introduce Ostrogradsky coordinates
$$
Q_1=x,\qquad Q_2=\dot x
$$
and canonically conjugate momenta
$$
P_1=\frac{\partial L}{\partial\dot x}
    -\frac{d}{d\tau}\frac{\partial L}{\partial\ddot x},
\qquad
P_2=\frac{\partial L}{\partial\ddot x}.
$$
Solving $\ddot x=P_2/A$ and using $\dot x=Q_2$, the Ostrogradsky
Hamiltonian is
$$
H=P_1Q_2+\frac{P_2^2}{2A}-\frac B2\,Q_2^2 .
\tag{3.3}
$$
For any fixed nonzero $Q_2$, $P_2=0$, and $P_1\to-\operatorname{sgn}(Q_2)\infty$,
$H\to-\infty$.  In the full Lorentzian system, fix any future timelike
unit $Q_2$ and vary the projection $P_1(Q_2)\to-\infty$; the same
linear term exists componentwise.  Thus no sign of $A$ removes the
ghost.  If $A=0$, the action reduces to the ordinary $\alpha=1$
quadratic velocity action and there is no fourth-order ghost.  $\square$

This is the standard Ostrogradsky mechanism: any nondegenerate local
Lorentz-invariant action depending on acceleration has an extra secular
degree of freedom with energy unbounded below.  The nonlocal fractional
range $1<\alpha<2$ is not reduced to a finite Ostrogradsky pair by
Theorem 2.5, but its smooth extrema either have zero momentum or
terminal singularities; see the open questions in Section 6.

---

## 4. Fractional velocity, information loss, and mass-shell obstructions

The quadratic action contains the object $q={}^C D_\tau^\alpha x$.
Independently of any Euler--Lagrange equation, one may ask whether $q$
can serve as a fractional velocity from which a future timelike
four-momentum can be normalized.  The answer has a sharp order
threshold.

### Proposition 4.1 (Order threshold for the fractional velocity)

Let $0<\alpha<1$ and let $x\in C^1([a,b])$ be a unit-speed future
timelike worldline (in $c=1$ units), so $u^0>|\mathbf u|$ everywhere.
Then
$$
q^\mu(\tau)={}^C D_{a+}^{\alpha}x^\mu(\tau)
 =I_{a+}^{1-\alpha}u^\mu(\tau)
\tag{4.1}
$$
is future timelike for every $\tau\in(a,b]$:
$$
q^0(\tau)>|\mathbf q(\tau)|,\qquad q^2(\tau)>0.
\tag{4.2}
$$
Consequently the normalized object
$$
p^\mu=m\,q^\mu/\sqrt{\eta_{\rho\sigma}q^\rho q^\sigma}
\tag{4.3}
$$
is a future timelike four-vector satisfying $p^2=m^2$ identically.

For $1<\alpha<2$, this positivity fails in general.  On the constant
proper-acceleration worldline
$$
x^0(\tau)=\frac1k\sinh(k\tau),\qquad
x^1(\tau)=\frac1k(\cosh(k\tau)-1),\qquad k>0,
\tag{4.4}
$$
one has $u^2=1$ but
$$
{}^C D_{0+}^{\alpha}x(\tau)^2
 \sim -\,\frac{k^2}{\Gamma(3-\alpha)^2}\,
   \tau^{2(2-\alpha)}<0
\quad(\tau\downarrow0).
\tag{4.5}
$$
Thus the fractional velocity is spacelike near $\tau=0$, and a real
square root normalization is impossible.

**Proof.**  For $0<\alpha<1$, let
$w(s)=(\tau-s)^{-\alpha}/\Gamma(1-\alpha)>0$.  Then
$$
q^0(\tau)=\int_a^\tau w(s)u^0(s)\,ds,\qquad
\mathbf q(\tau)=\int_a^\tau w(s)\mathbf u(s)\,ds .
$$
Since $u^0(s)>|\mathbf u(s)|$ and $w>0$,
$$
q^0(\tau)>\int_a^\tau w(s)|\mathbf u(s)|\,ds
 \ge \left|\int_a^\tau w(s)\mathbf u(s)\,ds\right|
 =|\mathbf q(\tau)| .
$$
Therefore $q^2=(q^0)^2-|\mathbf q|^2>0$ and $q^0>0$.  Normalization by
$\sqrt{q^2}>0$ then gives (4.3) with norm $m$.

For $1<\alpha<2$, write $\beta=2-\alpha\in(0,1)$.  On (4.4),
$u=( \cosh k\tau,\sinh k\tau)$ and
$x''=u'=k(\sinh k\tau,\cosh k\tau)$.  By (0.2),
$$
q={}^C D_{0+}^{\alpha}x=I_{0+}^{\beta}x'' .
$$
Using (0.5),
$$
q^0(\tau)
 =k^2\,\frac{\tau^{\beta+1}}{\Gamma(\beta+2)}+O(\tau^{\beta+3}),
\qquad
q^1(\tau)
 =k\,\frac{\tau^{\beta}}{\Gamma(\beta+1)}+O(\tau^{\beta+2}).
\tag{4.6}
$$
Therefore
$$
q^2(\tau)
 =-\frac{k^2\tau^{2\beta}}{\Gamma(\beta+1)^2}
   +O(\tau^{2\beta+1}),
$$
which gives (4.5).  $\square$

### Proposition 4.2 (No linear Caputo momentum can give a constant mass shell)

Consider a Lorentz-covariant free constitutive relation of the form
$$
P^\mu(\tau)=M\,{}^C D_{\tau_0+}^{\alpha}x^\mu(\tau)+P_0^\mu ,
\tag{4.7}
$$
with constant four-vector $P_0^\mu$ and constant $M$.

1. If $0<\alpha<1$, there is no choice of constants $M\neq0$, $P_0^\mu$
   for which $P^2=m^2>0$ on an inertial unit-speed line for all
   $\tau>\tau_0$.
2. If $1<\alpha<2$ (or any integer order $>1$), (4.7) gives $P^\mu=P_0^\mu$
   independent of the inertial velocity $u$, so it cannot represent the
   relativistic momentum $m u^\mu$.
3. The only nontrivial order is $\alpha=1$: then on an inertial line
   $P^\mu=M u^\mu+P_0^\mu$, and choosing $M=m$, $P_0=0$ gives
   $P^2=m^2$.

**Proof.**  Let $x^\mu=x_0^\mu+u^\mu s$, $s=\tau-\tau_0$, with $u^2=1$.
For $0<\alpha<1$, formula (0.1) gives
$$
{}^C D_{\tau_0+}^{\alpha}x^\mu
 =\frac{u^\mu s^{1-\alpha}}{\Gamma(2-\alpha)}.
\tag{4.8}
$$
Hence, writing $p_0=P_0$,
$$
P^2(s)=p_0^2+
 \frac{2M(p_0\cdot u)}{\Gamma(2-\alpha)}s^{1-\alpha}
 +\frac{M^2}{\Gamma(2-\alpha)^2}s^{2(1-\alpha)} .
\tag{4.9}
$$
Put $a=1-\alpha>0$ and $y=s^a\in(0,\infty)$.  The right side of (4.9) is
a quadratic polynomial in $y$ with leading coefficient
$M^2/\Gamma^2>0$.  It cannot be constant for all $y>0$; in particular
the coefficient of $s^{2a}$ is nonzero regardless of $p_0$.  This proves
1.  For $1<\alpha<2$, $x''=0$ and (0.2) gives
${}^C D^\alpha x=0$, proving 2.  The assertion for $\alpha=1$ is
immediate.  $\square$

Multiplying (4.7) by a constant scale $\tau_*^{1-\alpha}$ as required by
dimensions only multiplies the right side of (4.9) by a constant and
does not change the contradiction.

### Corollary 4.3 (The free constant normalized momentum model)

Suppose $0<\alpha<1$, a future timelike unit-speed worldline is given,
and one imposes as a free equation
$$
p^\mu(\tau)=m\,q^\mu(\tau)/\sqrt{q^2(\tau)}
 =\text{constant vector}.
\tag{4.10}
$$
Then the only future timelike unit-speed solutions are inertial lines
$x^\mu=x_0^\mu+u^\mu(\tau-\tau_0)$ with constant $u^2=1$.  Indeed, if
$q=f(\tau)\hat u$ with $f>0$ and $\hat u^2=1$ fixed, then applying
$D_{\tau_0+}^{1-\alpha}$ to $q=I_{\tau_0+}^{1-\alpha}u$ gives
$u=\hat u\,g(\tau)$ with $g=D^{1-\alpha}f$.  The unit-speed condition
forces $g^2=1$, and future-directedness forces $g=1$, so $u=\hat u$ is
constant.  Thus this normalization restores the mass shell but has no
nontrivial free propagation beyond inertial motion.

---

## 5. Riemann--Liouville boundary singularity and the Caputo alternative

The choice between Caputo and Riemann--Liouville fractional derivatives
is not cosmetic: their natural initial data and domain of the quadratic
action differ.  Here is the elementary obstruction for the RL version.

### Proposition 5.1 (RL boundary divergence)

Let $0<\alpha<1$ and let $x\in C^1([a,b])$ with $x(a)\neq0$.  Put
$$
q_{\mathrm{RL}}(\tau)=D_{a+}^{\alpha}x(\tau)
 = \frac{d}{d\tau}I_{a+}^{1-\alpha}x(\tau).
\tag{5.1}
$$
Then, as $\tau\downarrow a$,
$$
q_{\mathrm{RL}}(\tau)
 =\frac{x(a)}{\Gamma(1-\alpha)}(\tau-a)^{-\alpha}
   +O\bigl((\tau-a)^{1-\alpha}\bigr).
\tag{5.2}
$$
Consequently the quadratic RL action
$$
S_{\alpha,\mathrm{RL}}[x]
 =\frac K2\int_a^b\eta_{\mu\nu}
 D_{a+}^{\alpha}x^\mu D_{a+}^{\alpha}x^\nu\,d\tau
\tag{5.3}
$$
is not finite near the lower endpoint when $\alpha\ge\tfrac12$ whenever
$x(a)\neq0$ in any component: the squared Euclidean component norm
diverges, and the Minkowski contraction diverges whenever
$x(a)^2\neq0$.  For
$0<\alpha<\tfrac12$ it is integrable near $a$.  The Caputo derivative of
a constant is zero, so Caputo avoids this particular divergence but
satisfies the kernel obstructions of Theorem 2.2.

**Proof.**  Write $x(\tau)=x(a)+\int_a^\tau x'(s)\,ds$.  By the
semigroup identity for fractional integrals,
$$
I_{a+}^{1-\alpha}x(\tau)
 =\frac{x(a)(\tau-a)^{1-\alpha}}{\Gamma(2-\alpha)}
  +I_{a+}^{2-\alpha}x'(\tau).
$$
Differentiating and using $x'\in C^0$ gives
$$
D_{a+}^{\alpha}x(\tau)
 =\frac{x(a)(\tau-a)^{-\alpha}}{\Gamma(1-\alpha)}
 +O\bigl((\tau-a)^{1-\alpha}\bigr),
$$
because $I_{a+}^{2-\alpha}x'=O((\tau-a)^{2-\alpha})$ and its derivative
is $O((\tau-a)^{1-\alpha})$.  Squaring the leading term gives
$(\tau-a)^{-2\alpha}$, integrable at $a$ iff $2\alpha<1$; at
$\alpha=\tfrac12$ the integral diverges logarithmically.  $\square$

Thus the RL version imposes $x(a)=0$ (or a Hadamard finite-part
regularization) for $\alpha\ge\tfrac12$, whereas the Caputo version has
ordinary initial values but, as shown in Theorem 2.2, no nontrivial
$C^1$ unconstrained extremals.  Neither variant gives the usual
relativistic initial-value problem by a formal replacement
$d/d\tau\mapsto D^\alpha$.

---

## 6. A square-root proper-time action: the one positive mass-shell construction, and its price

The quadratic action is not the only Poincaré-invariant functional of
$q={}^C D_{a+}^{\alpha}x$.  Because Proposition 4.1 makes $q$ future
timelike for $0<\alpha<1$, one can take the square root of its
Minkowski norm, as in the Nambu--Goto action:
$$
S_\alpha^{(\sqrt{})}[x]
 =-A\int_a^b
 \sqrt{\eta_{\mu\nu}{}^C D_{a+}^{\alpha}x^\mu\,
                     {}^C D_{a+}^{\alpha}x^\nu}\,d\tau ,
\qquad A>0,\quad 0<\alpha<1 .
\tag{6.1}
$$
Here $A$ has dimension $MT^{\alpha-1}$ in $c=1$ units; a physical mass
$m$ is obtained by choosing a scale $\tau_*$ and setting
$A=m\tau_*^{\alpha-1}$ (see Remark 0.3).

### Proposition 6.1 (Mass shell and constrained inertial extrema)

Let $0<\alpha<1$ and let $x\in C^1([a,b])$ be future timelike with
$u^2=1$.  Put
$$
\rho=\sqrt{\eta_{\mu\nu}q^\mu q^\nu}=\sqrt{q^2}>0,\qquad
p^\mu=A\,\frac{q^\mu}{\rho}.
\tag{6.2}
$$

1. $p^2=A^2$ identically and $p^0>0$.  Thus the square-root action
   assigns a fixed positive canonical mass on every admissible curve,
   not only on shell.
2. **Unconstrained variations.**  On any interval with compactly
   supported variations, the Euler--Lagrange equation is
$$
   D_{b-}^{\alpha}p_\mu=0.
   \tag{6.3}
$$
   Because every solution of (6.3) has the form
   $p_\mu=C_\mu(b-\tau)^{\alpha-1}/\Gamma(\alpha)$ by Lemma 2.1, its
   norm is $|C|(b-\tau)^{\alpha-1}/\Gamma(\alpha)$, which cannot equal
   the constant $A>0$ for all $\tau\in(a,b)$ when $0<\alpha<1$.
   Therefore there is no nonconstant unconstrained extremal of (6.1).
3. **Constrained inertial lines.**  On the unit-speed constraint
   $u^2=1$, every inertial line (2.9) is stationary against
   compactly supported tangent variations.  On such a line
   $q=f(\tau)u$ with $f=(\tau-a)^{1-\alpha}/\Gamma(2-\alpha)>0$ and
   $u^2=1$, so
$$
   p^\mu=A u^\mu,\qquad p^2=A^2,\qquad p_\mu=\partial L/\partial q^\mu .
   \tag{6.4}
$$
   With $A=m$ (or $A=m\tau_*^{\alpha-1}$ and the dimensional factor
   restored), this is the ordinary free mass shell and momentum.

**Proof.**  Since $q$ is future timelike by Proposition 4.1,
$\rho>0$.  By construction
$$
p^2=\frac{A^2}{\rho^2}\eta_{\mu\nu}q^\mu q^\nu=A^2,
\qquad
p^0=A\frac{q^0}{\rho}>0,
$$
because $q^0>|\mathbf q|$ implies $q^0>\rho$.  The variation of (6.1) is
$$
\delta S=-A\int\frac{\eta_{\mu\nu}q^\mu}{\rho}\,\delta q^\nu\,d\tau
 =-\int p_\nu\,\delta q^\nu\,d\tau .
$$
For compactly supported variations $\delta q^\nu=I_{a+}^{1-\alpha}\delta(\dot x^\nu)$,
the same adjoint calculation as in (2.7) gives (6.3).  Lemma 2.1 gives
the stated form of $p_\mu$; its constant norm is impossible because
$\alpha-1\neq0$.  For a constrained inertial line, in the rest frame
$u=(1,0,\ldots,0)$ the tangent constraint gives $\delta u^0=0$ and
hence $\delta x^0=0$ for compactly supported variations with
$\delta x^0(a)=\delta x^0(b)=0$.  Since $p$ has only a time component,
the first variation vanishes.  Lorentz covariance gives the result in
every frame, and direct substitution gives (6.4).  $\square$

### Remark 6.2 (What the square-root construction does and does not solve)

The square-root action (6.1) is the only construction in this report
that keeps a constant positive mass shell and reproduces ordinary
inertial momentum for $0<\alpha<1$.  The price is substantial:

- the proper-time constraint $u^2=1$ is essential; unconstrained
  variations have no nontrivial extremals;
- the constrained Euler--Lagrange equation has a future/right-sided
  fractional operator (the multiplier equation is written in Remark
  2.3), so the usual initial-value problem is not obtained from a local
  variational principle;
- the action is not invariant under arbitrary reparametrizations of the
  worldline before the proper-time gauge is chosen; it is a gauge-fixed
  functional;
- for $1<\alpha<2$, Proposition 4.1 shows that $q$ can be spacelike on
  a perfectly physical hyperbolic worldline, so $\sqrt{q^2}$ is not
  real there.  The construction is therefore tied to $0<\alpha<1$.

Whether (6.1) admits non-inertial global constrained extremals with
finite energy, passive external coupling, and a well-posed initial-value
formulation is left open.

---

## 7. Summary table

| Model | Covariance | Euler--Lagrange / kinematics | Mass shell / energy | Outcome |
|---|---|---|---|---|
| Proper-time Caputo derivative $0<\alpha<1$ | Poincaré four-vector (Prop. 1.1) | — | — | Covariant operator, but history/base dependent |
| Coordinate-time Caputo $0<\alpha<1$ | Not covariant (Prop. 1.2) | — | — | Preferred frame; exact boosted counterexample |
| Quadratic $S_\alpha^{(2)}$, $0<\alpha<1$, unconstrained | Poincaré invariant | $D_{b-}^{\alpha}p_\mu=0$; only constant $C^1$ extremals (Thm 2.2) | $p^2$ grows/blows for nonzero weak modes | No nontrivial smooth free extremal |
| Quadratic $S_\alpha^{(2)}$, $0<\alpha<1$, unit-speed constrained | Poincaré invariant | Inertial lines stationary with multiplier | $p^2\propto(\tau-a)^{2(1-\alpha)}$ varies | No constant rest mass |
| Square-root $S_\alpha^{(\sqrt{})}$, $0<\alpha<1$ | Poincaré invariant after proper-time gauge | No unconstrained extremal; constrained inertial lines stationary | $p^2=A^2>0$ identically | Positive mass shell, but nonlocal/future E-L and only $0<\alpha<1$ |
| Quadratic $S_\alpha^{(2)}$, $1<\alpha<2$ | Poincaré invariant | Smooth extrema affine with $q=0$; nonzero bounded-at-base modes blow at terminal end (Thm 2.5) | $p=0$ on smooth extrema | Zero momentum; terminal singularity |
| Local $\alpha=2$ acceleration action | Poincaré invariant | Fourth-order E-L | Ostrogradsky $H$ unbounded below (Prop. 3.1) | Ghost instability for any sign of higher term |
| RL quadratic $0<\alpha<1$ | Left endpoint choice | Natural data fractional | Action integral diverges near $a$ for $\alpha\ge\tfrac12$ when $x(a)\neq0$ (Prop. 5.1) | RL vs Caputo initial-data obstruction |

---

## 8. Open problems

1. **Constrained square-root dynamics.**  For (6.1) with $0<\alpha<1$,
   derive the full constrained Euler--Lagrange equation with multiplier,
   determine whether non-inertial global extremals exist, and whether a
   causal initial-value formulation can be recovered despite the
   right-sided fractional operator.
2. **Fractional Noether theorem with fixed base.**  Proper-time Caputo
   operators are covariant under Poincaré but not translation-invariant
   in the proper-time parameter when the base event is held fixed.
   Characterize the correct nonlocal conserved charges and their
   dependence on the base event and the future endpoint.
3. **Order $1<\alpha<2$ with an independent rest-mass term.**  Can one
   add a local mass term or a normalized momentum term to remove the
   zero-momentum affine degeneracy without creating terminal
   singularities or timelike failure?  The acceleration-dependent
   spacelike example (4.5) shows that a positivity proof is needed on
   all admissible worldlines.
4. **Nonlocal Ostrogradsky theorem.**  The local $\alpha=2$ ghost is
   proved here.  For genuine nonlocal $1<\alpha<2$ actions, identify the
   continuous spectrum of memory modes and a sharp energy criterion.
5. **External electromagnetic/nonlinear couplings.**  The present
   results are free-particle obstructions.  Whether interactions can
   absorb the multiplier or restore a conserved positive energy-momentum
   four-vector remains open.
6. **General Sonine-kernel proper-time actions.**  Replace the power
   kernel by a general Sonine pair.  Characterize which kernels preserve
   future timelike $q$, yield bounded kinetic coefficients, and avoid
   the kernel/terminal-singularity dichotomy.

---

## 9. Verification

The script [`verify.py`](verify.py) performs independent numerical and
symbolic checks and writes [`verify_output.txt`](verify_output.txt).  It
contains:

- the beta-integral identity used in Lemma 2.1;
- the Caputo affine formula (4.8);
- the negative $q^2$ asymptotics (4.5) for $\alpha=1.2,1.5,1.8$ along
  the hyperbolic worldline (4.4);
- the terminal asymptotic (2.17) for the $1<\alpha<2$ Euler--Lagrange
  solution (the script sets the overall nonzero constant $K=1$, since
  the displayed scalar identity is independent of $K$);
- the boosted coordinate-time Caputo example (1.2)--(1.3);
- symbolic checks of the Ostrogradsky Hamiltonian (3.3), the beta
  coefficient, and the $p(0)=0$ algebra in Theorem 2.5.

All numbers quoted in the report are exact consequences of the displayed
gamma/beta identities; the script is a check, not a substitute for the
proofs.
