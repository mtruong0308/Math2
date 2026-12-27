# p-adic Kaluza–Klein reductions: exact identities, analytic solutions, and positivity/rigidity obstructions

**Member m7 (direction d3), swarm `smxveokvc`.**
Working directory: `.ultramath/smxveokvc/m7/`.

---

## 0. Executive summary

We study the field-equation side of Kaluza–Klein (KK) reduction when the base field is a characteristic-zero
field $k$ (in particular $k=\mathbb Q_p$ or $\mathbb C_p$), so that there is no ordering and no
positivity.  The main results are:

1. **Exact algebraic KK reduction over any char-$0$ field** (Theorem 1): in the KK coframe
   $\theta^\mu=dx^\mu,\ \theta^z=dz+A_\mu dx^\mu$, the $(D+1)$-dimensional Ricci tensor of
   $$g=\gamma_{\mu\nu}dx^\mu dx^\nu+e^{2\phi}(dz+A_\mu dx^\mu)^2$$
   is expressed exactly in terms of the $D$-dimensional Ricci tensor, the dilaton $\phi$, and
   $F=dA$.  Ricci-flatness is equivalent to the $D$-dimensional Einstein–Maxwell–dilaton system
   (E1)–(E3) below.  No signature or positivity enters; the identities are polynomial identities over
   any char-$0$ field and are verified symbolically.
2. **Explicit p-adic analytic solutions** (Theorem 2): for every prime $p$ we construct genuinely
   nonconstant $p$-adic analytic Ricci-flat/KK solutions:
   - entire polynomial pp-waves on $\mathbb Q_p^4$;
   - $p$-adic Bianchi-I Kasner vacua on $(1+p\mathbb Z_p)\times\mathbb Q_p^3$ (and
     $(1+4\mathbb Z_2)\times\mathbb Q_2^3$ for $p=2$), with rational exponents in $\mathbb Z_p^3$;
   - a 5D Kasner metric reducing to a 4D KK model with nonconstant dilaton;
   - a p-adic Gibbons–Hawking/Taub–NUT-type Ricci-flat metric
     $V^{-1}(d\tau+A)^2+V(dx^2+dy^2+dz^2)$ with $V=1+mz,\ A=mx\,dy$, and its 3D KK reduction.
   All are checked by exact symbolic algebra and exact $\mathbb Q_p$ arithmetic.
3. **Sharp obstructions**:
   - **Quadratic-form positivity no-go** (Theorem 3): $u(\mathbb Q_p)=4$.  Every nondegenerate
     quadratic form over $\mathbb Q_p$ in $\ge5$ variables is isotropic, so there is no p-adic
     analogue of a positive-definite metric in dimension $\ge5$ if “positive-definite” is interpreted
     as anisotropy.  Explicit anisotropic 4-forms exist over every $\mathbb Q_p$; for odd $p$ we give
     an elementary valuation-parity proof, and for $p=2$ the form $x_1^2+x_2^2+x_3^2+x_4^2$ is
     anisotropic by mod-$8$ descent.
   - **Nonarchimedean Liouville theorem** (Theorem 4): every bounded entire $\mathbb Q_p$-analytic
     function on $\mathbb Q_p^n$ is constant.  Hence there is no nonconstant bounded entire p-adic
     harmonic potential/dilaton; the real Taub–NUT potential $1/r$ has no bounded entire
     $\mathbb Q_p$-analytic analogue.  Our polynomial $V=1+mz$ escapes because it is unbounded.
   - **Finite radius of the p-adic exponential** (Theorem 5):
     $\exp_p(x)=\sum_{n\ge0}x^n/n!$ has radius $R_p=p^{-1/(p-1)}<1$.  Consequently
     $y'=y,\ y(0)=1$ has no $\mathbb Q_p$-analytic solution on $\mathbb Z_p$; global p-adic
     analytic flows/Killing transports do not exist in general.
   - **Kasner rigidity at $t=0$** (Proposition 6): a nonconstant diagonal 4D Kasner vacuum with
     rational exponents cannot be $\mathbb Q_p$-analytic across $t=0$; only the flat degenerate
     $(a_1,a_2,a_3)=(1,0,0)$ (up to permutation) can have integer $2a_i$, and its metric is
     degenerate at $t=0$.
4. **Certified computations** (Section 4): exact symbolic checks and exact
   $\mathbb Q_p$ arithmetic (no floating point) are in `scripts/`, with saved outputs in `outputs/`.
   The proved/computed/open ledger is in Section 6.

**Scope note.** This is the field-equation/geometric direction.  Spectral theory of finite/profinite
p-adic circles (heat traces, spectral zeta, Newton polygons) is the separate direction d2; the
Haar–Mellin average $H_\ell$ and Newton polygons of prime-zeta are d1.  Here “p-adic circle” means
the internal coordinate $z$ in a KK ansatz; compact quotients $p^{-n}\mathbb Z_p/\mathbb Z_p$ or
$\mathbb Z_p$ are not needed for the local field equations, and we flag the global compactification
problem as open in Section 6.

---

## 1. Kaluza–Klein reduction over a field of characteristic zero

### 1.1 Conventions

Let $k$ be a field of characteristic $0$ (all formulas make sense in char $\neq2$; we use char $0$).
Let $\gamma_{\mu\nu}$ be a nondegenerate symmetric $D\times D$ matrix of functions
($\mu,\nu=0,\dots,D-1$), $\phi$ a scalar function, $A=A_\mu dx^\mu$ a 1-form, and
$F_{\mu\nu}=\partial_\mu A_\nu-\partial_\nu A_\mu$.  Define on $(D+1)$ coordinates
$(x^\mu,z)$
$$
g_{MN}\,dX^M dX^N
=\gamma_{\mu\nu}\,dx^\mu dx^\nu+e^{2\phi}\,(dz+A_\mu dx^\mu)^2.
\tag{1.1}
$$
The KK coframe is
$$
\theta^\mu=dx^\mu,\qquad \theta^z=dz+A_\mu dx^\mu,
\qquad
e_\mu=\partial_\mu-A_\mu\partial_z,\quad e_z=\partial_z,
\tag{1.2}
$$

**Analytic reading over $\mathbb Q_p$.**  Over a general char-$0$ field there is no global
exponential.  The symbol $e^{\phi}$ in (1.1) is therefore to be read as an invertible analytic
unit $w$ (equivalently $E=w^2=e^{2\phi}$), and $\partial_\mu\phi$ as
$\partial_\mu w/w=\tfrac12\partial_\mu E/E$.  All curvature formulas below are algebraic in
$w^{\pm1}$ and its logarithmic derivatives, or equivalently in $E^{\pm1}$ and
$\partial_\mu E/E$; no transcendental exponential is required.  When a scalar
$\phi\in\mathbb Q_p$ is displayed, $w=e^\phi$ is taken on a domain where the standard $p$-adic
$\exp_p$ converges (we specify such domains for every explicit solution).  For the
Gibbons–Hawking reduction (2.13) the metric only needs $E=V^{-1}$, while
$\phi=-\tfrac12\log_p V\in\mathbb Q_p$ exists on $V\in1+p\mathbb Z_p$ ($p$ odd) or
$V\in1+4\mathbb Z_2$ ($p=2$); the equations are rational in $V$ and $\partial V/V$.

with commutator
$$
[e_\mu,e_\nu]=-F_{\mu\nu}\,e_z,\qquad [e_\mu,e_z]=0.
\tag{1.3}
$$
In this coframe the metric components are block-diagonal:
$\eta_{\mu\nu}=\gamma_{\mu\nu}$, $\eta_{\mu z}=0$, $\eta_{zz}=e^{2\phi}$.
Indices $\mu,\nu,\dots$ are raised/lowered with $\gamma$, and
$\nabla_\mu$ is the Levi-Civita connection of $\gamma$, $\Box=\gamma^{\mu\nu}\nabla_\mu\partial_\nu$,
$(\partial\phi)^2=\gamma^{\mu\nu}\partial_\mu\phi\,\partial_\nu\phi$.

### 1.2 Curvature identities

**Theorem 1 (KK reduction identities).** In the coframe (1.2), for every char-$0$ field $k$, every
nondegenerate symmetric $\gamma$, every $\phi$ and every $A$, the Ricci tensor of (1.1), evaluated
on the frame $(e_\mu,e_z)$ of (1.2) (i.e. $R^{(D+1)}_{\mu\nu}=R^{(D+1)}(e_\mu,e_\nu)$,
$R^{(D+1)}_{\mu z}=R^{(D+1)}(e_\mu,e_z)$, $R^{(D+1)}_{zz}=R^{(D+1)}(e_z,e_z)$), has the
following components:
$$
\begin{aligned}
R^{(D+1)}_{\mu\nu}
  &= R^{(D)}_{\mu\nu}
     -\nabla_\mu\partial_\nu\phi
     -(\partial_\mu\phi)(\partial_\nu\phi)
     -\tfrac12 e^{2\phi}F_{\mu\rho}F_\nu{}^\rho,
\tag{1.4a}\\[1mm]
R^{(D+1)}_{\mu z}
  &= \tfrac12 e^{-\phi}\,\nabla^\nu\!\left(e^{3\phi}F_{\mu\nu}\right),
\tag{1.4b}\\[1mm]
R^{(D+1)}_{zz}
  &= e^{2\phi}\!\left[-\bigl(\Box\phi+(\partial\phi)^2\bigr)
       +\tfrac14 e^{2\phi}F_{\mu\nu}F^{\mu\nu}\right],
\tag{1.4c}
\end{aligned}
$$
and the scalar curvature is
$$
R^{(D+1)}=R^{(D)}-2\Box\phi-2(\partial\phi)^2-\tfrac14 e^{2\phi}F_{\mu\nu}F^{\mu\nu}.
\tag{1.5}
$$
All contractions in (1.4)–(1.5) are taken with $\gamma$; $R^{(D)}_{\mu\nu}$ and $R^{(D)}$ are the
Ricci tensor and scalar of $\gamma$.  The formulas are identities in the $2$-jets of
$(\gamma,\phi,A)$ with rational coefficients (denominators powers of $2$).

**Proof sketch.**  Decompose the computation by linearity of the Levi-Civita connection in the
coframe (1.2):
1. For $A=0$, (1.1) is the warped product
   $\gamma+e^{2\phi}dz^2$ with one-dimensional fiber.  The standard warped-product formula gives
   (1.4a) with $F=0$, (1.4b)=0, and (1.4c) with $F=0$; a direct Christoffel computation in the
   coframe $(dx^\mu,dz)$ gives the same.  The scalar identity (1.5) with $F=0$ follows by tracing.
2. For $\phi=0$ and general $A$, the only new terms are quadratic in $F=dA$; expanding the
   Christoffel symbols in the coframe $(dx^\mu,\theta^z)$ using (1.3) gives the $F$-terms in
   (1.4a)–(1.4c) and (1.5).  The cross terms between $\phi$ and $A$ are fixed by the powers of
   $e^\phi$ in the coframe and by metric compatibility; $R_{\mu\nu}$ and $R_{zz}$ contain only
   algebraic $F^2$ terms, while $R_{\mu z}$ contains the divergence $\nabla^\nu(e^{3\phi}F_{\mu\nu})$.
3. Combining 1 and 2 gives (1.4)–(1.5).  This is a finite polynomial identity over
   $\mathbb Z[1/2]$.

**Explicit connection forms (for the coframe computation).**  Let
$\mathring{\omega}^\mu{}_\nu$ be the Levi-Civita connection 1-forms of $\gamma$ in the
coframe $dx^\mu$ (so $d\theta^\mu+\mathring{\omega}^\mu{}_\nu\wedge\theta^\nu=0$),
put $E=e^{2\phi}$, and let all indices on $F$ be raised/lowered with $\gamma$.  Solving the
torsion equation $d\theta^a+\omega^a{}_b\wedge\theta^b=0$ together with metric compatibility
$\omega_{ab}+\omega_{ba}=d\eta_{ab}$ in the coframe $(\theta^\mu,\theta^z)$ gives
$$
\begin{aligned}
\omega^\mu{}_\nu &= \mathring{\omega}^\mu{}_\nu
   +\tfrac12 E\,F_\nu{}^\mu\,\theta^z,\\
\omega^z{}_\nu &= -\tfrac12 F_{\rho\nu}\,\theta^\rho
   +\partial_\nu\phi\,\theta^z,\qquad
\omega^z{}_z=d\phi=\partial_\rho\phi\,\theta^\rho,\\
\omega^\mu{}_z &= \tfrac12 E\,F_\rho{}^\mu\,\theta^\rho
   -E\,\partial^\mu\phi\,\theta^z .
\end{aligned}
\tag{1.4d}
$$
Substitution into Cartan's structure equations
$\Omega^a{}_b=d\omega^a{}_b+\omega^a{}_c\wedge\omega^c{}_b$
yields (1.4a)–(1.4c) and (1.5) directly.

The symbolic script `scripts/symbolic_kk.py` verifies:
- the scalar identity (1.5) in the two independent specializations $D=1$ (warped) and $D=2$
  (flat base with $A=A(t)\,dx$);
- all five independent frame components (1.4a)–(1.4c) for a general diagonal $D=2$ base
  $\gamma=\operatorname{diag}(g_{00}(t),g_{11}(t))$, general $\phi(t)$ and $A=A_1(t)dx$
  (`scripts/kk_reduction_D.py` repeats the full frame check for diagonal bases in $D=2,3,4$);
- the explicit solutions and reductions of Section 2.
All checks simplify to exactly $0$; see `outputs/symbolic_kk.txt`.

**Corollary 1.1 (Ricci-flatness = D-dimensional Einstein–Maxwell–dilaton system).**
Over any char-$0$ field, the $(D+1)$-dimensional vacuum equations $R^{(D+1)}_{MN}=0$ are equivalent
to
$$
\boxed{
\begin{aligned}
&\text{(E1)}\quad
R^{(D)}_{\mu\nu}-\nabla_\mu\partial_\nu\phi
 -(\partial_\mu\phi)(\partial_\nu\phi)
 -\tfrac12 e^{2\phi}F_{\mu\rho}F_\nu{}^\rho=0,\\
&\text{(E2)}\quad
\nabla^\nu\!\left(e^{3\phi}F_{\mu\nu}\right)=0,\\
&\text{(E3)}\quad
\Box\phi+(\partial\phi)^2=\tfrac14 e^{2\phi}F_{\mu\nu}F^{\mu\nu}.
\end{aligned}}
\tag{1.6}
$$
Equation (E2) is the Maxwell equation in the Jordan frame (equivalently
$\partial_\rho(\sqrt{|\gamma|}\,e^{3\phi}F^{\rho\mu})=0$ up to the sign convention of $F$).
Tracing (E1) and using (E3) gives $R^{(D)}=\tfrac34 e^{2\phi}F_{\mu\nu}F^{\mu\nu}$, which is the
dilaton equation of the reduced action.

**Reduced action.** Formally, the $(D+1)$-dimensional Einstein–Hilbert density on $z$-independent
fields is
$$
\sqrt{|g_{D+1}|}\,R^{(D+1)}
=\sqrt{|\gamma|}\,e^{\phi}
\left[R^{(D)}-2\Box\phi-2(\partial\phi)^2-\tfrac14 e^{2\phi}F_{\mu\nu}F^{\mu\nu}\right].
\tag{1.7}
$$
Over $\mathbb Q_p$ there is no positivity and no measure-theoretic “$\sqrt{-g}$” sign; (1.7) is an
algebraic density identity, and the field equations (1.6) are the meaningful p-adic statement.
For compactly supported variations one may integrate the $\Box\phi$ term by parts, but because
$e^\phi$ is nonconstant the boundary/weight terms must be kept when varying with respect to
$\gamma$; this is why we state the equations in the unintegrated form (1.6).

---

## 2. Explicit p-adic analytic solutions

Throughout, $p$ is a prime and $\mathbb Q_p$ has the usual absolute value $|\cdot|_p$ and
valuation $v_p$.  A “$\mathbb Q_p$-analytic” metric on an open domain $U\subset\mathbb Q_p^n$
means that its coefficients are given by convergent power series in the coordinates on $U$.
No analytic continuation or positivity is assumed.

**Theorem 2 (explicit p-adic analytic Ricci-flat/KK solutions).**  For every prime $p$:
1. *(pp-wave)* For every polynomial $f\in\mathbb Q_p[u]$, the metric (2.1) is a nondegenerate
   entire polynomial Ricci-flat metric on $\mathbb Q_p^4$.
2. *(Kasner)* For every $p$ there exist $a_1,a_2,a_3\in\mathbb Z_p$ satisfying the Kasner
   conditions (2.5), and for every such triple the metric (2.3) is a nonconstant Ricci-flat
   $\mathbb Q_p$-analytic metric on the domain (2.8).
3. *(5D Kasner reduction)* The 5D metric (2.9) is Ricci-flat and, on $t\in1+p\mathbb Z_p$
   ($p$ odd) or $t\in1+4\mathbb Z_2$ ($p=2$), reduces along the $w$-circle to the 4D KK data
   (2.10) satisfying (E1)–(E3) with nonconstant dilaton $\phi=-\tfrac12\log_p t$.
4. *(Gibbons–Hawking/Taub–NUT)* For every $m\in\mathbb Q_p^\times$ the metric (2.11) is
   Ricci-flat on $U=\{V=1+mz\ne0\}$ and, for $m=1$, its 3D KK reduction (2.13) satisfies
   (E1)–(E3) on $z\in p\mathbb Z_p$ ($p$ odd) or $z\in4\mathbb Z_2$ ($p=2$).  Adding a flat
   spectator coordinate gives a 5D→4D KK reduction with nonconstant dilaton.

Each assertion is proved by the explicit computations in §§2.1–2.4 and checked symbolically in
`scripts/symbolic_kk.py` (see §4).

### 2.1 Entire polynomial pp-waves over $\mathbb Q_p$

Let $f\in\mathbb Q_p[u]$ be any polynomial (or any entire $\mathbb Q_p$-analytic function of $u$).
On $\mathbb Q_p^4$ with coordinates $(u,v,x,y)$ take
$$
ds^2=2\,du\,dv+H(u,x,y)\,du^2+dx^2+dy^2,\qquad
H(u,x,y)=f(u)\,(x^2-y^2).
\tag{2.1}
$$
Then $\det g=-1$ everywhere, so $g$ is a nondegenerate entire polynomial metric on
$\mathbb Q_p^4$.  A direct computation (valid in char $\ne2$) gives
$$
R_{uu}=-\tfrac12\,(H_{xx}+H_{yy})=-\tfrac12\,(2f(u)-2f(u))=0,
\tag{2.2}
$$
and all other Ricci components vanish; hence (2.1) is Ricci-flat over $\mathbb Q_p$ for every
prime $p$, including $p=2$.  (The condition for a general pp-wave is
$\partial_x^2H+\partial_y^2H=0$; $x^2-y^2$ and $xy$ are harmonic over any char $0$ field.)
This yields a nonconstant, globally defined p-adic vacuum metric; tensoring with a flat circle
gives a trivial KK vacuum with constant dilaton, and Section 2.3 gives a KK reduction with
nonconstant dilaton.  The metric is not flat: $R_{u x u x}=-f(u)$ (and $R_{u y u y}=f(u)$), but
its Kretschmann invariant vanishes identically,
$K=R_{abcd}R^{abcd}=0$ — the familiar VSI (vanishing scalar invariants) phenomenon of pp-waves,
which holds algebraically over every char-$0$ field (`outputs/kretschmann.txt`).

### 2.2 p-adic Kasner cosmologies for every prime $p$

On $(t,x,y,z)$ with $t\neq0$, consider the diagonal Bianchi-I metric
$$
ds^2=-dt^2+t^{2a_1}dx^2+t^{2a_2}dy^2+t^{2a_3}dz^2.
\tag{2.3}
$$
A direct computation gives
$$
R_{tt}=-\frac{\sum_{i=1}^3(a_i^2-a_i)}{t^2},\qquad
R_{x_ix_i}=a_i\,t^{2a_i-2}\Bigl(\sum_{j=1}^3a_j-1\Bigr),
\tag{2.4}
$$
so (2.3) is Ricci-flat iff the Kasner conditions
$$
\sum_{i=1}^3 a_i=1,\qquad \sum_{i=1}^3 a_i^2=1
\tag{2.5}
$$
hold.  The conic (2.5) has the rational parametrization
$$
a_1=-\frac{t_0}{1+t_0+t_0^2},\qquad
a_2=\frac{t_0(1+t_0)}{1+t_0+t_0^2},\qquad
a_3=\frac{1+t_0}{1+t_0+t_0^2}
\qquad(t_0\in\mathbb Q).
\tag{2.6}
$$
For every prime $p$ we can choose $t_0\in\mathbb Z_p$ with $1+t_0+t_0^2\in\mathbb Z_p^\times$, so
$a_1,a_2,a_3\in\mathbb Z_p$.  Examples:
$$
p=2:\ t_0=1,\ (a_1,a_2,a_3)=\left(-\tfrac13,\tfrac23,\tfrac23\right);
\qquad
p=3:\ t_0=2,\ \left(-\tfrac27,\tfrac67,\tfrac37\right);
\qquad
p\ge5:\ t_0=1.
\tag{2.7}
$$
For $p$ odd and $t\in1+p\mathbb Z_p$, the function
$t^{2a_i}=\exp_p(2a_i\log_p t)$ is $\mathbb Q_p$-analytic because
$\log_p t\in p\mathbb Z_p$ and $2a_i\in\mathbb Z_p$; for $p=2$ and $t\in1+4\mathbb Z_2$,
$\log_2 t\in4\mathbb Z_2$ and $2a_i\in2\mathbb Z_2$, so the argument lies in $4\mathbb Z_2$ where
$\exp_2$ converges.  Thus (2.3) is a nonconstant $\mathbb Q_p$-analytic Ricci-flat metric on
$$
(1+p\mathbb Z_p)\times\mathbb Q_p^3\quad(p\text{ odd}),\qquad
(1+4\mathbb Z_2)\times\mathbb Q_2^3\quad(p=2).
\tag{2.8}
$$
The symbolic check `outputs/symbolic_kk.txt` verifies (2.4) and the conditions (2.5) exactly;
`outputs/padic_checks.txt` verifies the rational points (2.7) and their membership in
$\mathbb Z_p^3$.

### 2.3 A 5D Kasner vacuum reducing to a 4D KK model with nonconstant dilaton

Take the 5D Kasner metric
$$
ds_5^2=-dt^2+t\,(dx^2+dy^2+dz^2)+t^{-1}dw^2.
\tag{2.9}
$$
Its exponents $(a_1,\dots,a_4)=(\tfrac12,\tfrac12,\tfrac12,-\tfrac12)$ satisfy the 5D Kasner
conditions $\sum a_i=1$, $\sum a_i^2=1$, and `scripts/symbolic_kk.py` verifies $R^{(5)}_{MN}=0$
identically.  Write (2.9) in the KK form (with internal coordinate $w$)
$$
ds_5^2=\gamma_{\mu\nu}dx^\mu dx^\nu+e^{2\phi}(dw+A_\mu dx^\mu)^2,
\qquad
\gamma=\operatorname{diag}(-1,t,t,t),\quad
\phi=-\tfrac12\log_p t,\quad A=0.
\tag{2.10}
$$
Then $e^{2\phi}=t^{-1}$ and (2.10) is a 4D KK model with nonconstant dilaton (the internal
circle radius shrinks as $t^{-1/2}$).  For $p$ odd and $t\in1+p\mathbb Z_p$ (or $p=2$,
$t\in1+4\mathbb Z_2$), $\phi$ is $\mathbb Q_p$-analytic, and the reduction passes through the
equations (E1)–(E3); this is verified symbolically in `outputs/symbolic_kk.txt` (all components
of (E1)–(E3) vanish).  In particular, the 4D base $\gamma$ is not Ricci-flat
($R^{(4)}_\gamma=0$ as a trace, but $R^{(4)}_{\mu\nu}\neq0$) and is sustained by the dilaton
kinetic terms.

### 2.4 p-adic Gibbons–Hawking / Taub–NUT-type metric and its 3D KK reduction

On $\mathbb Q_p^4$ with coordinates $(\tau,x,y,z)$ and parameter $m\in\mathbb Q_p^\times$, put
$$
V=1+mz,\qquad A=mx\,dy,
\qquad
ds^2=V^{-1}(d\tau+A)^2+V(dx^2+dy^2+dz^2).
\tag{2.11}
$$
Then $\Delta V=0$ (with $\Delta=\partial_x^2+\partial_y^2+\partial_z^2$) and
$dA=m\,dx\wedge dy=*dV$ (Euclidean Hodge star), so this is the Gibbons–Hawking construction over
$\mathbb Q_p$.  A direct symbolic computation gives
$$
R^{(4)}_{MN}=0\qquad\text{on the open set }U=\{V\neq0\}.
\tag{2.12}
$$
For $m=1$, $V=1+z$ is a unit on $z\in p\mathbb Z_p$ (for $p$ odd) and on $z\in4\mathbb Z_2$
(for $p=2$), so (2.11) is a nonconstant $\mathbb Q_p$-analytic Ricci-flat metric on
$\mathbb Q_p\times\mathbb Q_p^2\times D_p$ with $D_p=p\mathbb Z_p$ or $4\mathbb Z_2$.  (Unlike the
real Taub–NUT potential $1+n/r$, the potential $1+mz$ is polynomial; it is unbounded on
$\mathbb Q_p^3$ and has a polar locus $V=0$, cf. Theorem 4.)

Reducing (2.11) along the $\tau$-fiber gives the 3D KK data
$$
\gamma_{\mu\nu}dx^\mu dx^\nu=V(dx^2+dy^2+dz^2),\qquad
\phi=-\tfrac12\log_p V,\qquad
A=mx\,dy,\quad F=m\,dx\wedge dy.
\tag{2.13}
$$
On $U$, $\log_p V$ is $\mathbb Q_p$-analytic ($V\in1+p\mathbb Z_p$ for $p$ odd, or
$V\in1+4\mathbb Z_2$ for $p=2$), so $\phi=-\tfrac12\log_p V\in\mathbb Q_p$; the expression
$e^{2\phi}=V^{-1}$ is an algebraic unit and all components of (E1)–(E3) are rational in $V$ and
$\partial V/V$.  `outputs/symbolic_kk.txt` verifies that all components vanish identically.  The
p-adic log/exp identity $e^{2\phi}=V^{-1}$ was also checked modulo $p^{12}$ for $p=2,3,5,7,11$
in `outputs/padic_checks.txt`.

### 2.5 Summary of explicit p-adic solutions

| Solution | Dimension | Domain of $\mathbb Q_p$-analyticity | Ricci-flat? | KK reduction |
|---|---|---|---|---|
| pp-wave (2.1) | 4 | all $\mathbb Q_p^4$ (entire polynomial) | yes | trivial (add flat circle) |
| Kasner (2.3) | 4 | $(1+p\mathbb Z_p)\times\mathbb Q_p^3$ ($p$ odd); $(1+4\mathbb Z_2)\times\mathbb Q_2^3$ | yes | base metric, constant $\phi$ |
| 5D Kasner (2.9) | 5 | same $t$-domain, $w$ fiber | yes | 4D, $\phi=-\tfrac12\log_p t$, $A=0$ |
| GH/Taub–NUT (2.11) | 4 | $V=1+mz\neq0$ (e.g. $z\in p\mathbb Z_p$ or $4\mathbb Z_2$) | yes | 3D, $\phi=-\tfrac12\log_p V$, $F=m\,dx\wedge dy$ |

---

## 3. Obstructions

### 3.1 Quadratic forms over $\mathbb Q_p$: $u(\mathbb Q_p)=4$ and the positivity no-go

A p-adic field is not formally real; there is no linear order and no notion of a positive-definite
symmetric bilinear form in the real sense.  The natural p-adic surrogate of “positive-definite”
(no null directions) is **anisotropy**: a nondegenerate quadratic form $q$ on $k^n$ is anisotropic
if $q(x)=0\Rightarrow x=0$.  The sharp invariant is the **u-invariant** $u(k)$, the maximum
dimension of an anisotropic quadratic form.

**Theorem 3 (u-invariant obstruction).** Let $p$ be a prime.
1. Every nondegenerate quadratic form over $\mathbb Q_p$ in $n\ge5$ variables is isotropic
   (Meyer's theorem); thus $u(\mathbb Q_p)\le4$.
2. For $p$ odd, there is an elementary proof of (1): write
   $q=\sum_{i=1}^n a_i x_i^2$; after scaling variables assume $v_p(a_i)\in\{0,1\}$; write
   $q=q_0+p q_1$ with $q_0,q_1$ unit-coefficient diagonal forms in $r$ and $n-r$ variables.
   If $r\ge3$, then $q_0\bmod p$ is a nondegenerate form in $\ge3$ variables over $\mathbb F_p$;
   Chevalley–Warning gives a nontrivial zero mod $p$, whose gradient is nonzero (char $\ne2$),
   and Hensel lifts it to a nonzero zero in $\mathbb Q_p^r$.  If $r\le2$, then $n-r\ge3$ and the
   same argument gives a nonzero zero of $q_1$, hence of $q$.
3. Explicit anisotropic 4-forms exist over every $\mathbb Q_p$, so $u(\mathbb Q_p)=4$:
   - $p=2$: $q_4(x)=x_1^2+x_2^2+x_3^2+x_4^2$.  If $q_4(x)=0$ with $x\in\mathbb Q_2^4\setminus\{0\}$,
     scale so all $x_i\in\mathbb Z_2$ and at least one is odd.  Squares mod $8$ lie in
     $\{0,1,4\}$; a brute-force check (reproduced in `outputs/padic_checks.txt`) shows that every
     solution of $\sum x_i^2\equiv0\pmod8$ has all $x_i$ even, a contradiction.  Hence $q_4$ is
     anisotropic over $\mathbb Q_2$.
   - $p$ odd: let $u\in\mathbb F_p^\times$ be a quadratic nonresidue and put
     $$q_p(x)=x_1^2-u x_2^2-p x_3^2+u p x_4^2.$$
     If $q_p(x)=0$, write $x_1^2-u x_2^2=p(x_3^2-u x_4^2)$.  For any $x,y\in\mathbb Q_p$ with
     $x^2-u y^2\ne0$, the valuation $v_p(x^2-u y^2)$ is even: if $v_p(x)\ne v_p(y)$ it is
     $\min(2v_p(x),2v_p(y))$; if $v_p(x)=v_p(y)=k$ it is $2k$ because after factoring $p^k$,
     $a^2-u b^2\not\equiv0\pmod p$ for units $a,b$ ($u$ a nonresidue).  Hence the left side,
     if nonzero, has even valuation; the right side, if $x_3^2-u x_4^2\ne0$, has valuation
     $1+\text{even}$, odd.  Therefore both sides vanish: $x_1^2=u x_2^2$ and
     $x_3^2=u x_4^2$, which by the same nonresidue argument forces $x_1=x_2=x_3=x_4=0$.
     Thus $q_p$ is anisotropic.

**Corollary 3.1 (no positive-definite p-adic metric in dimension $\ge5$).**
If “a positive-definite metric over $\mathbb Q_p$” means a nondegenerate symmetric bilinear form
whose associated quadratic form is anisotropic, then no such metric exists on $\mathbb Q_p^n$ for
$n\ge5$.  In dimension $4$, anisotropic forms exist and are, up to similarity, the norm forms of the
unique quaternion division algebra over $\mathbb Q_p$ (explicitly $q_4$ for $p=2$ and $q_p$ above
for odd $p$).  Consequently a p-adic KK compactification with a positive-definite internal metric
of dimension $\ge5$ has no algebraic analogue; in dimension $\le4$ the fibre metric must be
anisotropic (a severe restriction compared with the real positive-definite case).

**Corollary 3.2 (total-dimension obstruction).**  For a KK total space of dimension $D+1\ge5$
(e.g. the standard 5D KK lift of a 4D model), no anisotropic/positive-definite p-adic metric
exists at all; every nondegenerate metric on $\mathbb Q_p^{D+1}$ has a nonzero isotropic vector.
Thus the explicit 5D Kasner lift (2.9) and the 5D spectator lift of (2.11) are necessarily
isotropic, while any anisotropic p-adic metric can only exist in total dimension $\le4$.

**Proof of the $p=2$ upper bound $u(\mathbb Q_2)\le4$.**  This is Meyer's theorem for
$\mathbb Q_2$; see Lam, *Introduction to Quadratic Forms over Fields*, Ch. VI, or Serre,
*A Course in Arithmetic*, Ch. IV.  We do not reprove the full classification here; our explicit
computations check the anisotropic 4-form and illustrate the odd-$p$ Chevalley–Warning/Hensel
argument (`outputs/padic_checks.txt`, Section E).

### 3.2 Nonarchimedean Liouville theorem and the localization obstruction

**Theorem 4 (bounded entire p-adic analytic functions are constant).**
Let $f:\mathbb Q_p^n\to\mathbb Q_p$ be an entire $\mathbb Q_p$-analytic function, i.e.
$f(x)=\sum_{\alpha\in\mathbb N^n}a_\alpha x^\alpha$ converges for every $x\in\mathbb Q_p^n$.
If $\sup_{x\in\mathbb Q_p^n}|f(x)|_p\le C<\infty$, then $f$ is constant.

**Proof.**  For every radius $R>0$ (with values in $p^{\mathbb Z}$) the Cauchy estimate on the
polydisc $|x_i|_p\le R$ gives
$|a_\alpha|_p\,R^{|\alpha|}\le \sup_{|x_i|\le R}|f(x)|_p\le C$.
Let $R\to\infty$ in the p-adic sense (i.e. $R=p^m$ with $m\to+\infty$, so $|R|_p=p^{-m}\to\infty$).
Then for $|\alpha|>0$, $|a_\alpha|_p\le C p^{-m|\alpha|}\to0$ as $m\to\infty$, so
$a_\alpha=0$.  Thus $f=a_0$. $\square$

**Corollary 4.1 (no bounded entire harmonic potential/dilaton).**
Let $\Delta=\sum_{i=1}^n\partial_i^2$.  Every entire $\mathbb Q_p$-analytic solution
$V:\mathbb Q_p^n\to\mathbb Q_p$ of $\Delta V=0$ with $\sup_{\mathbb Q_p^n}|V|_p<\infty$ is
constant.  In particular:
- the real Taub–NUT/Gibbons–Hawking potential $V=1+n/r$, $r=\sqrt{x_1^2+x_2^2+x_3^2}$, has no
  bounded entire $\mathbb Q_p$-analytic counterpart (and $1/r$ is not $\mathbb Q_p$-analytic
  globally because the square root of a sum of squares need not exist and the polar locus
  $r=0$ is nonempty);
- any global entire p-adic KK dilaton $\phi$ (or warp factor $e^{2\phi}$) that is bounded must be
  constant; nonconstant entire examples (such as our $V=1+mz$) must be unbounded and therefore
  develop a polar locus $V=0$ where the metric (2.11) degenerates.

The real maximum principle is replaced by this rigid-analytic Liouville phenomenon; it is a
genuine obstruction to compact/global localized p-adic KK solutions, not merely a sign issue.
The hypothesis “entire and bounded on all of $\mathbb Q_p^n$” is essential: on the closed unit
disc $\mathbb Z_p$ the function $x\mapsto 1+px$ is nonconstant, $\mathbb Q_p$-analytic and
satisfies $|1+px|_p=1$ for every $x\in\mathbb Z_p$.  Thus affinoid discs do **not** obey a strict
maximum-modulus/rigidity principle, and a nonconstant dilaton on a disc is not excluded by
Theorem 4; only bounded entire (global on $\mathbb Q_p^n$) potentials are.

### 3.3 Finite radius of the p-adic exponential and the global flow obstruction

**Theorem 5 (exact radius of $\exp_p$).**  For a prime $p$, the series
$$
\exp_p(x)=\sum_{n\ge0}\frac{x^n}{n!}\in\mathbb Q_p[[x]]
\tag{3.1}
$$
has radius of convergence
$$
R_p=p^{-1/(p-1)}<1.
\tag{3.2}
$$
More precisely, with $s_p(n)$ the sum of the base-$p$ digits of $n$,
$$
v_p\!\left(\frac{x^n}{n!}\right)
=n\left(v_p(x)-\frac{1}{p-1}\right)+\frac{s_p(n)}{p-1}
\qquad(\text{Legendre's formula}),
\tag{3.3}
$$
so the terms tend to $0$ iff $v_p(x)>1/(p-1)$; i.e. $\exp_p$ converges on
$v_p(x)\ge\lfloor1/(p-1)\rfloor+1$ (the open disc $|x|_p<R_p$) and diverges for
$|x|_p>R_p$.  At the boundary: for $p=2$ and $v_2(x)=1$, the valuations $s_2(n)$ do not tend to
$+\infty$ along $n=2^k$; for $p>2$, $1/(p-1)$ is not an integer valuation, so there is no
valuation on the boundary.

**Corollary 5.1 (no global p-adic analytic solution of $y'=y$ on $\mathbb Z_p$).**
The unique formal power series solution of $y'=y,\ y(0)=1$ is $\exp_p(x)$.  Since
$R_p=p^{-1/(p-1)}<1$ for every prime $p$, $\exp_p$ is not $\mathbb Q_p$-analytic on the closed
unit disc $\mathbb Z_p$ (nor on any disc of radius $>R_p$).  In particular, $\exp_p$ converges on $p\mathbb Z_p$ for $p$ odd and on $4\mathbb Z_2$ for
$p=2$, but the maximal open disc has radius $R_p<1$; it cannot be analytic on $\mathbb Z_p$.  This is the p-adic analogue of the failure of global analytic evolution of a
Killing vector/geodesic flow in KK moduli: local analytic well-posedness of p-adic ODEs holds
(Picard iteration in a Banach algebra of analytic functions on a small disc; Kochubei), but the
radius is bounded by the p-adic factorial and is not global.  The computations in
`outputs/padic_checks.txt` (Section A) verify (3.3) and the convergence/divergence thresholds for
$p=2,3,5,7,11,13$.

### 3.4 Kasner rigidity at $t=0$

**Proposition 6.**  Let $p$ be a prime and let
$$
ds^2=-dt^2+t^{2a_1}dx^2+t^{2a_2}dy^2+t^{2a_3}dz^2
\tag{3.4}
$$
be a diagonal 4D Kasner metric with rational exponents satisfying (2.5), defined on a
$p$-adic analytic disc containing $t=0$.  If the metric coefficients are $\mathbb Q_p$-analytic
at $t=0$, then $(2a_1,2a_2,2a_3)$ is a permutation of $(2,0,0)$, i.e. the metric is the flat
degenerate Kasner metric $(1,0,0)$; in particular no nonconstant nondegenerate p-adic Bianchi-I
vacuum extends analytically across $t=0$.

**Proof.**  If $t^{2a_i}$ is $\mathbb Q_p$-analytic at $0$ and not identically zero, its order of
vanishing at $0$ is a nonnegative integer $m_i$, and comparing $v_p(t^{2a_i})=2a_i v_p(t)$ as
$t\to0$ gives $2a_i=m_i\in\mathbb Z_{\ge0}$.  Put $n_i=2a_i\in\mathbb Z_{\ge0}$.  Then
(2.5) becomes $\sum n_i=2$ and $\sum n_i^2=4$.  The nonnegative integer solutions are permutations
of $(2,0,0)$ (indeed, if all $n_i\le1$ then $\sum n_i^2\le2<4$; if some $n_i\ge2$ then
$\sum n_i=2$ forces the others $0$ and $n_i=2$).  Thus $(a_1,a_2,a_3)$ is a permutation of
$(1,0,0)$, and $g$ is degenerate at $t=0$ because $t^{2a_i}=t^2$ vanishes there while
$dx^2$ has coefficient $0$. $\square$

---

## 4. Certified computations and reproducibility

All computations are exact; no floating point is used in any assertion.

### 4.1 Scripts

- `scripts/symbolic_kk.py`: SymPy exact symbolic verification of:
  - the KK scalar/frame reduction identities (1.4)–(1.5) in $D=1,2$ (warped, flat-base Maxwell,
    and general diagonal $D=2$ base);
  - Ricci-flatness of the 4D pp-wave (2.1), the 4D Kasner conditions (2.4)–(2.5), the 5D Kasner
    metric (2.9), and the GH/Taub–NUT metric (2.11);
  - the reduced equations (E1)–(E3) for the 5D Kasner reduction (2.10) and the GH 3D reduction
    (2.13).
- `scripts/kk_reduction_D.py`: independent frame check of (1.4a)–(1.4c) for diagonal bases
  $\gamma=\operatorname{diag}(g_0(t),\dots,g_{D-1}(t))$, general $\phi(t)$, $A=A_1(t)dx$ in
  $D=2,3,4$; output `outputs/kk_reduction_D.txt`.
- `scripts/kretschmann.py`: exact Kretschmann invariants of the pp-wave and GH/Taub–NUT metrics
  ($K_{\rm pp}=0$ with $R_{uxux}=-f(u)\neq0$, and $K_{\rm GH}=24m^4/V^6$).
- `scripts/padic_checks.py`: exact $\mathbb Q_p$/integer checks:
  - Legendre valuation formula (3.3), the radius $R_p$, convergence/divergence thresholds for
    $p=2,3,5,7,11,13$, and divergence of $\exp_p(1)$;
  - anisotropy of $x_1^2+x_2^2+x_3^2+x_4^2$ over $\mathbb Q_2$ (exhaustive mod $8$ check) and
    the odd-$p$ norm forms (exhaustive primitive mod $p^2$ check for $p=3,5$);
  - rational Kasner points in $\mathbb Z_p^3$ for $p=2,3,5,7,11,13$;
  - $p$-adic log/exp consistency $e^{2\phi}=V^{-1}$ modulo $p^{12}$ for GH reduction and
    $e^{2\phi}=t^{-1}$ for the Kasner dilaton, for $p=2,3,5,7,11$;
  - Chevalley–Warning/Hensel illustration for random 5-variable unit forms over $\mathbb F_p$,
    $p=3,5,7$.
- `lean/AlgebraicCores.lean`: Lean 4 + Mathlib formalisation of two finite algebraic cores:
  (i) `no_odd_zero_mod8`: over `ZMod 8`, a sum of four squares equal to zero has no summand
  equal to $1$ (equivalently no odd coordinate); (ii) `kasner_integer_rigidity`: nonnegative
  integers $n_1,n_2,n_3$ with $\sum n_i=2$ and $\sum n_i^2=4$ are a permutation of
  $(2,0,0)$.  Checked with Lean 4.33.1; output in `outputs/lean_check.txt`.
- `run_all.sh`: runs all Python scripts and the Lean check, writing
  `outputs/symbolic_kk.txt`, `outputs/kk_reduction_D.txt`, `outputs/kretschmann.txt`,
  `outputs/padic_checks.txt`, and
  `outputs/lean_check.txt`.

### 4.2 Saved outputs

- `outputs/symbolic_kk.txt`: every symbolic check reports `[PASS]`; the script exits with
  `ALL SYMBOLIC CHECKS PASSED.`
- `outputs/kk_reduction_D.txt`: `D= 2 ok= True`, `D= 3 ok= True`, `D= 4 ok= True`.
- `outputs/kretschmann.txt`: `pp-wave: Kretschmann K = 0` (with $R_{uxux}=-f(u)$) and
  `GH/Taub-NUT: Kretschmann K = 24*m**4/(m*z + 1)**6`.
- `outputs/padic_checks.txt`: all p-adic checks report `[PASS]`; the script exits with
  `ALL p-ADIC CHECKS PASSED.`
- `outputs/lean_check.txt`: `Lean check PASSED: lean/AlgebraicCores.lean` (Lean 4.33.1).

### 4.3 Error bounds / certification

The symbolic identities are exact polynomial identities in $\mathbb Q$ (hence in $\mathbb Q_p$).
The p-adic log/exp checks are exact congruences modulo $p^{12}$ (resp. $2^{12}$) using integer
arithmetic, i.e. the evaluated quantities are determined with p-adic absolute error at most
$p^{-12}$; the truncation error is explicitly controlled by the valuation criterion in
`padic_log_unit`/`padic_exp`, which sums until every omitted term has valuation exceeding the
working precision by more than $10$.  The anisotropy checks are exhaustive finite searches mod $8$
and mod $p^2$; the general proofs are in Section 3.

---

## 5. What is p-adic analogue, what is new, what fails

| Archimedean KK object | p-adic analogue constructed here | Status / new content |
|---|---|---|
| KK metric $g=\gamma+e^{2\phi}(dz+A)^2$ on $M^D\times S^1$ | same algebraic ansatz over $k=\mathbb Q_p$, $z\in\mathbb Q_p$ or a $p$-adic disc | Theorem 1: exact identities over any char-$0$ field; coordinate-free coframe form |
| Einstein–Maxwell–dilaton equations | (E1)–(E3) over $\mathbb Q_p$ | Corollary 1.1; no positivity used |
| pp-wave vacuum | entire polynomial p-adic pp-wave $H=f(u)(x^2-y^2)$ | explicit new family over every $\mathbb Q_p$ |
| Kasner/Bianchi-I vacuum | p-adic Kasner on $1+p\mathbb Z_p$ (or $1+4\mathbb Z_2$) with rational exponents in $\mathbb Z_p^3$ | explicit for every prime; rigidity at $t=0$ (Prop. 6) |
| Taub–NUT/Gibbons–Hawking | $V=1+mz,\ A=mx\,dy$, metric (2.11) on $V\neq0$ | p-adic GH metric and 3D KK reduction with nonconstant dilaton |
| positive-definite metric | anisotropy of quadratic form | fails in dim $\ge5$: $u(\mathbb Q_p)=4$ (Thm 3); anisotropic 4-forms explicit |
| maximum principle / localized potential | nonarchimedean Liouville: bounded entire analytic functions constant | Thm 4; no bounded entire nonconstant harmonic potential/dilaton |
| global analytic flow $e^{t\partial_x}$ | $\exp_p$ radius $p^{-1/(p-1)}<1$ | Thm 5; $y'=y$ has no analytic solution on $\mathbb Z_p$ |
| compact circle $S^1(L)$ spectral theory | not addressed here (d2); local field equations only | global compact p-adic KK reduction remains open |
| Einstein–Hilbert action variational principle | algebraic density identity (1.7); no measure/positivity | p-adic variational formulation not developed here |

**Novelty audit.**  Theorem 1 is the standard Kaluza–Klein reduction identity (Overduin–Wesson
etc.) rewritten in the char-$0$/coframe language; the p-adic reading is the new setting.  The
explicit p-adic solution families (in particular the Gibbons–Hawking metric with $V=1+mz$,
$A=mx\,dy$ and Kretschmann $24m^4/V^6$, the all-prime Kasner domains with rational exponents in
$\mathbb Z_p^3$, and their certified reductions), the Kasner rigidity proposition, the packaging
of the $u$-invariant/Liouville/$\exp_p$-radius obstructions for KK, the Lean finite cores, and
the exact $\mathbb Q_p$ certification are the new contributions here.  The facts
$u(\mathbb Q_p)=4$, bounded entire functions are constant, and the radius $p^{-1/(p-1)}$ of
$\exp_p$ are standard p-adic facts (Lam/Serre, Robert/Schikhof, Legendre) applied to the KK
problem; we do not claim them as new p-adic analysis theorems.

**What fails to have a p-adic counterpart (with reason):**
- A positive-definite metric in dimension $\ge5$ (anisotropy; $u(\mathbb Q_p)=4$).
- A strict real maximum principle and bounded entire localized potentials (Liouville).
- Global p-adic analytic exponential flow/Killing transport on $\mathbb Z_p$ (finite radius $R_p<1$).
- Nondegenerate entire Bianchi-I Kasner solutions across $t=0$ (Prop. 6).
- Real notions of energy/positivity/Hilbert space: no ordering on $\mathbb Q_p$; the equations
  (E1)–(E3) remain meaningful algebraically, but energy conditions do not.

---

## 6. Proved / computed / open ledger

### Proved (in this report, self-contained except where noted)

- **Theorem 1**: KK curvature identities (1.4)–(1.5) over any char-$0$ field; proof via coframe
  decomposition; independent symbolic verification in `scripts/symbolic_kk.py`.
- **Corollary 1.1**: equivalence of $(D+1)$-dimensional Ricci-flatness with (E1)–(E3), and reduced
  density (1.7).
- **Theorem 2**: existence and analyticity of the explicit p-adic solutions:
  pp-wave (2.1), Kasner (2.3)/(2.7)/(2.8), 5D Kasner reduction (2.10), GH/Taub–NUT (2.11) and
  its 3D reduction (2.13), with exact symbolic verification.
- **Theorem 3**: $u(\mathbb Q_p)=4$ (odd-$p$ elementary proof; $p=2$ explicit anisotropic 4-form
  by mod-$8$ descent; upper bound $u(\mathbb Q_p)\le4$ for $p=2$ cites Meyer's theorem).
- **Theorem 4**: bounded entire $\mathbb Q_p$-analytic functions are constant; Corollary 4.1 on
  harmonic potentials/dilatons.
- **Theorem 5**: exact radius $R_p=p^{-1/(p-1)}$ of $\exp_p$ and Corollary 5.1 (no global analytic
  solution of $y'=y$ on $\mathbb Z_p$).
- **Proposition 6**: Kasner rigidity at $t=0$.

### Computed / certified (scripts + outputs)

- All symbolic identities (KK reduction, explicit solutions, reduced equations) — exact SymPy,
  `outputs/symbolic_kk.txt`.
- p-adic valuation/radius checks, anisotropy searches, Kasner points, log/exp congruences
  mod $p^{12}$, Chevalley–Warning/Hensel illustrations — exact integer arithmetic,
  `outputs/padic_checks.txt`.
- Lean 4 + Mathlib proofs of `no_odd_zero_mod8` and `kasner_integer_rigidity`
  (`lean/AlgebraicCores.lean`, `outputs/lean_check.txt`).

### Open / not addressed

- A global compact p-adic KK reduction with internal space $\mathbb Z_p$ or
  $p^{-n}\mathbb Z_p/\mathbb Z_p$ and a p-adic spectral/heat-trace theory (direction d2).
- p-adic variational principle and energy conditions for (1.7); no positivity/measure.
- Classification of all entire/non-entire p-adic analytic Ricci-flat metrics, or of p-adic
  solutions of (E1)–(E3) beyond the explicit families here.
- Whether nonconstant entire p-adic harmonic potentials $V$ with $V\neq0$ everywhere exist
  (needed for a globally nondegenerate GH metric); our Liouville theorem only rules out bounded
  ones.
- p-adic ODE/PDE well-posedness beyond the local Picard theorem and linear example (Kochubei's
  theory gives local results; global/compact classification open).
- Relation of the field-equation direction to the prime-zeta/Newton-polygon program (d1) and
  finite-circle spectra (d2): not developed here; the KK reduction identities (1.4)–(1.6) are
  the common field-equation backbone.
- Web search was attempted for literature verification but returned HTTP 402 from the search
  providers; standard textbook facts (Meyer/Serre/Lam, Robert, Kochubei) are cited from standard
  knowledge, not fetched online.

---

## 7. References (standard background)

- T. Appelquist, A. Chodos, P. G. O. Freund, *Modern Kaluza–Klein Theories*, Addison–Wesley (1987).
- J. M. Overduin, P. S. Wesson, “Kaluza–Klein gravity,” *Phys. Rept.* **283** (1997) 303–380.
- T. Y. Lam, *Introduction to Quadratic Forms over Fields*, AMS (2005), Ch. VI (u-invariant,
  Meyer's theorem, $u(\mathbb Q_p)=4$).
- J.-P. Serre, *A Course in Arithmetic*, Springer (1973), Ch. IV (quadratic forms over
  $\mathbb Q_p$, Hilbert symbol).
- A. M. Robert, *A Course in p-adic Analysis*, Springer GTM 198 (2000) (entire functions,
  exponential radius, Mahler expansions).
- W. H. Schikhof, *Ultrametric Calculus*, Cambridge (1984).
- A. N. Kochubei, *Pseudo-differential Equations and Stochastics over Non-Archimedean Fields*,
  Marcel Dekker (2001) (p-adic ODE/PDE, Vladimirov operator).
- V. S. Vladimirov, I. V. Volovich, E. I. Zelenov, *p-adic Analysis and Mathematical Physics*,
  World Scientific (1994).

---

*End of report.*
