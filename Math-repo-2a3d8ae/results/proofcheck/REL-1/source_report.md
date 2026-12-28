# Proper-time fractional dissipation in special relativity: covariant models, mass-shell obstructions, and stopping laws

**Member:** m8, swarm `smy3daw2a`  
**Direction:** Lorentz-covariant relativistic dissipation with proper-time hereditary/fractional friction (axes 4 and 8).  
**Status:** complete report with proofs, explicit counterexamples, symbolic and numerical checks in `verify_symbolic.py`, `verify.py`, and their saved outputs.

---

## 0. Conventions, function spaces, and summary

Unless stated otherwise we set \(c=1\). The Minkowski metric is

\[
\eta=\operatorname{diag}(1,-1,-1,-1),\qquad x\cdot y=x^{0}y^{0}-\sum_{i=1}^{3}x^{i}y^{i}.
\]

A particle worldline is future timelike, \(x^\mu(\tau)\), and \(\tau\ge0\) is its proper time. Then

\[
u^\mu=\frac{dx^\mu}{d\tau}=\dot x^\mu,\qquad u\cdot u=1,
\]
and for constant positive rest mass \(m\), \(p^\mu=m u^\mu\) obeys \(p\cdot p=m^2\). The four-force is \(f^\mu=dp^\mu/d\tau\). Energy and momentum are measured relative to a medium four-velocity \(U^\mu\) (future unit timelike, \(U\cdot U=1\)); in the medium rest frame \(U=(1,\mathbf 0)\). We call \(E=p\cdot U=m u\cdot U\) the medium-frame energy.

We consider a physically distinguished medium; using its four-velocity \(U\) does not introduce a hidden preferred frame in the sense of a Lorentz-violating law, because every equation below is tensorial in \(u,U,N\) and invariant under simultaneous proper orthochronous Poincare transformations. The idealization that \(U\) is fixed corresponds to an inertial heat bath of infinite total mass. A finite bath must recoil and cannot be represented by a constant \(U\).

For \(0<\alpha<1\), the left-sided Caputo and Riemann--Liouville derivatives based at \(0\) are

\[
{}^{C}D_{0+}^{\alpha} f(t)
 =\frac{1}{\Gamma(1-\alpha)}\int_{0}^{t}(t-s)^{-\alpha} f'(s)\,ds,
\]
\[
D_{0+}^{\alpha,\mathrm{RL}} f(t)
 =\frac{d}{dt}I_{0+}^{1-\alpha} f(t),
 \qquad
I_{0+}^{\beta} f(t)=\frac{1}{\Gamma(\beta)}
  \int_{0}^{t}(t-s)^{\beta-1}f(s)\,ds .
\]

The natural solution space in this report is

\[
\mathcal A_{\mathrm{loc}}(0,\infty)
 =\{f\in C([0,\infty))\cap AC[0,T]\ \text{for every }T>0\}.
\]

Thus \(f'\) is integrable on finite intervals, can blow up at \(0\) like \(t^{\alpha-1}\), and Caputo derivatives hold for \(t>0\) (and for almost every \(t\in(0,T)\) if one prefers the integral form). We use the standard Laplace transform convention \(\mathcal L f(s)=\int_0^\infty e^{-st}f(t)\,dt\) and

\[
E_{\alpha,\beta}(z)=\sum_{n=0}^{\infty}\frac{z^n}{\Gamma(\alpha n+\beta)},
\qquad E_\alpha(z)=E_{\alpha,1}(z).
\]

When \(c\neq1\), energies are multiplied by \(c^2\), spatial momenta and velocities by \(c\), and the dimensionless rapidity \(\rho\) is unchanged. The damping constants in \({}^C D^\alpha \rho=-\lambda\rho\) have dimension \(T^{-\alpha}\); this fact matters when a laboratory-time equation is compared with a proper-time equation.

**Main results.** Section 1 proves that a fixed-rest-mass particle on the mass shell cannot have a four-force satisfying \(u\cdot f<0\); the dissipative inequality must be referred to a medium (\(f\cdot U\le0\)) or to rest-mass evolution. Section 2 establishes the positive Stieltjes representation and all asymptotics of the Mittag--Leffler kernel. Section 3 constructs a Lorentz-covariant proper-time fractional friction law on the mass hyperboloid, proves global existence, \(p^2=m^2\), \(f\cdot u=0\), energy passivity, and exact algebraic stopping laws. Section 4 gives exact no-go/counterexamples for parallel Caputo drag, parallel four-momentum drag, and coordinate-time Caputo laws. Section 5 gives identifiability statements, and Section 7 lists open problems.

---

## 1. Four-force geometry: what can dissipate in a relativistic particle?

### Proposition 1.1 (tangential/orthogonal decomposition)

Let \(u\in C^1\), \(u\cdot u=1\), \(m\in C^1\), \(m>0\), and \(p=m u\). Put \(f=\dot p\). Then

\[
u\cdot \dot u=0,\qquad
u\cdot f=\dot m,\qquad
f=\dot m\,u+m\dot u,
\tag{1.1}
\]
and the part of \(f\) orthogonal to \(u\) is \(f_\perp=f-(u\cdot f)u=m\dot u\), with \(f_\perp\cdot u=0\) and \(f_\perp^2=-m^2|\dot u_{\rm E}|^2\le0\).

**Proof.** Differentiating \(u\cdot u=1\) gives \(2u\cdot\dot u=0\). Then \(f=\dot m\,u+m\dot u\), and \(u\cdot f=\dot m(u\cdot u)+m(u\cdot\dot u)=\dot m\). The last expression follows since \(\dot u\perp u\) is spacelike in the instantaneous rest frame. \(\square\)

### Corollary 1.2 (mass shell versus "friction" inequalities)

1. If the rest mass is constant, every admissible four-force obeys
   \[
   u\cdot f=0.
   \tag{1.2}
   \]
   In particular, strict \(u\cdot f\le0\) with \(u\cdot f<0\) somewhere is impossible at fixed mass. In the instantaneous rest frame \(f=(0,\mathbf F)\) and no instantaneous power is done: \(u\cdot f=0\). Deceleration is the change of the direction of \(u\) on the hyperboloid, not a component of \(f\) antiparallel to \(u\).
2. If \(u\cdot f\le0\) generally, then \(\dot m\le0\): the scalar component of the four-force removes rest energy. It does not automatically slow the particle.
3. For a fixed (or parallel-transported) medium four-velocity \(U\), the particle's medium-frame energy rate is
   \[
   \frac{dE}{d\tau}=\frac{d}{d\tau}(p\cdot U)=f\cdot U,
   \qquad E=p\cdot U,
   \tag{1.3}
   \]
   so the rate of energy transfer from the particle to the medium is \(-dE/d\tau=-f\cdot U\). If \(U\) varies along the worldline, the identity acquires the extra term \(p\cdot\dot U\); the covariant passivity inequality below is therefore stated for constant \(U\), which is the convention used in the main model of Section~3.
   Energy passivity relative to \(U\) is the covariant inequality
   \[
   f\cdot U\le0,
   \tag{1.4}
   \]
   independently of whether \(m\) varies. In a medium frame with coordinate time \(t_U=x^0\), \(dt_U/d\tau=u\cdot U\), hence
   \[
   \frac{dE}{dt_U}=\frac{f\cdot U}{u\cdot U}\le0.
   \tag{1.5}
   \]

**Proof.** Items 1 and 2 are immediate from (1.1). For item 3, \(dE/d\tau=f\cdot U\) because \(d(p\cdot U)/d\tau=(dp/d\tau)\cdot U=f\cdot U\). In the \(U\) rest frame \(f\cdot U=f^0\), \(u\cdot U=\gamma=dt_U/d\tau\), and the chain rule gives the last identity. \(\square\)

Thus a thermodynamically meaningful friction inequality for a fixed-mass particle on the mass shell must involve \(U\) (or another material vector), not \(u\). If an isolated particle emits radiation without an external medium, one must instead keep the total four-momentum of particle plus radiation; then the particle's effective \(m\) need not be constant and the sign bookkeeping changes.

### Counterexample 1.3 (three naive relativistic friction prescriptions)

**(a) Laboratory three-force inserted as a four-force.** In \(1+1\) dimensions let \(u=\gamma(1,v)\), and suppose one represents a dragging three-force \(F=-\kappa v\) (\(\kappa>0\)) by the four-vector \(f=(0,F)\). Then

\[
u\cdot f=-(\gamma v)F=\kappa\gamma v^2\ge0,
\tag{1.6}
\]
strictly positive for \(v\ne0\) (and zero at \(v=0\)).
Thus \(\dot m>0\) by (1.1): the particle gains rest mass while its momentum falls and its energy stays fixed. This is not a consistent dissipative force. The standard four-force corresponding to a three-force \(F\) is \(\gamma(F\cdot v,F)\), for which \(u\cdot f=0\).

**(b) Covariant drag parallel to four-momentum and mass shell.** Suppose \(p=m u\) with \(u\cdot u=1\), \(m>0\), and impose the covariant integer-order equation
\[
\frac{dp^\mu}{d\tau}=-\kappa u^\mu ,\qquad \kappa>0.
\tag{1.7}
\]
Then \(f=-\kappa u\), so (1.1) gives \(\dot m=-\kappa\) and \(m\dot u=0\). Hence

\[
u(\tau)=u(0)\quad\text{is constant},\qquad
m(\tau)=m_0-\kappa\tau,
\tag{1.8}
\]
until \(m\) reaches zero at \(\tau=m_0/\kappa\). The particle never decelerates; only its rest mass disappears. This shows that a covariant equation can respect the mass-shell algebra and still fail to be friction in the kinematic sense.

**(c) Fractional Caputo drag parallel to four-velocity.** Let \(m>0\) be fixed and impose componentwise
\[
m\,{}^{C}D_{0+}^{\alpha}u^\mu=-\kappa u^\mu,\qquad 0<\alpha<1,\quad \kappa>0,
\quad u^\mu(0)=u_0^\mu.
\tag{1.9}
\]
By Lemma 2.2 below, the unique continuous solution is
\[
u^\mu(\tau)=u_0^\mu E_\alpha\!\left(-\frac{\kappa}{m}\tau^\alpha\right).
\tag{1.10}
\]
For every \(\tau>0\), \(0<E_\alpha(-\frac{\kappa}{m}\tau^\alpha)<1\). Consequently, if \(u_0\cdot u_0=1\),
\[
u(\tau)\cdot u(\tau)=E_\alpha\!\left(-\frac{\kappa}{m}\tau^\alpha\right)^2\ne1.
\tag{1.11}
\]
Thus the naive fractional replacement destroys the mass shell at every positive time. Rescaling \(u\) back to unit norm changes the equation and removes the damping mechanism; it is not a solution of (1.9).

---

## 2. The Mittag--Leffler kernel: positivity, derivatives and asymptotics

### Lemma 2.1 (positive Stieltjes representation)

Let \(0<\alpha<1\) and \(\lambda>0\). Define
\[
p_{\alpha,\lambda}(r)
 =\frac{\lambda\sin(\pi\alpha)}{\pi}\,
  \frac{r^{\alpha-1}}
  {r^{2\alpha}+2\lambda r^\alpha\cos(\pi\alpha)+\lambda^2},
 \qquad r>0.
\tag{2.1}
\]
Then \(p_{\alpha,\lambda}(r)>0\) for all \(r>0\), \(\int_0^\infty p_{\alpha,\lambda}(r)\,dr=1\), and for all \(t\ge0\),
\[
E_\alpha(-\lambda t^\alpha)
 =\int_{0}^{\infty}e^{-rt}p_{\alpha,\lambda}(r)\,dr.
\tag{2.2}
\]
Consequently, for \(t>0\),
\[
0<E_\alpha(-\lambda t^\alpha)<1,\qquad
\frac{d}{dt}E_\alpha(-\lambda t^\alpha)
 =-\int_0^\infty r e^{-rt}p_{\alpha,\lambda}(r)\,dr<0.
\tag{2.3}
\]
Moreover, as \(t\downarrow0\),
\[
E_\alpha(-\lambda t^\alpha)
 =1-\frac{\lambda}{\Gamma(1+\alpha)}t^\alpha
   +O(t^{2\alpha}),
\tag{2.4}
\]
\[
\frac{d}{dt}E_\alpha(-\lambda t^\alpha)
 =-\frac{\lambda}{\Gamma(\alpha)}t^{\alpha-1}
   +O(t^{2\alpha-1}),
\tag{2.5}
\]
and as \(t\to\infty\),
\[
E_\alpha(-\lambda t^\alpha)
 =\frac{t^{-\alpha}}{\lambda\Gamma(1-\alpha)}
   +O\!\left(t^{-2\alpha}\right).
\tag{2.6}
\]

**Proof.** The denominator in (2.1) equals
\[
(r^\alpha+\lambda\cos\pi\alpha)^2+\lambda^2\sin^2\pi\alpha>0,
\]
so \(p_{\alpha,\lambda}>0\). Integrability near \(0\) and \(\infty\) follows from \(p_{\alpha,\lambda}(r)\sim C r^{\alpha-1}\) as \(r\downarrow0\) and \(p_{\alpha,\lambda}(r)\sim C' r^{-\alpha-1}\) as \(r\to\infty\).

Consider the principal branch \(F(z)=z^{\alpha-1}/(z^\alpha+\lambda)\) on \(\mathbb C\setminus(-\infty,0]\). Since \(0<\alpha<1\), the equation \(z^\alpha=-\lambda\) has no solution with \(|\arg z|<\pi\): the principal power maps this sector to \(|\arg w|<\pi\alpha<\pi\). Thus \(F\) is analytic off the negative axis, \(F(z)=O(|z|^{-1})\) at infinity, and \(F(z)=O(|z|^{\alpha-1})\) at zero. On the upper lip \(z=-r+i0\), with \(r>0\),
\[
(-r+i0)^\alpha=r^\alpha e^{i\pi\alpha},\qquad
(-r+i0)^{\alpha-1}=-r^{\alpha-1}e^{i\pi\alpha}.
\]
A direct calculation gives
\[
\operatorname{Im}F(-r+i0)
 =-\frac{\lambda r^{\alpha-1}\sin(\pi\alpha)}
 {r^{2\alpha}+2\lambda r^\alpha\cos(\pi\alpha)+\lambda^2}
 =-\pi p_{\alpha,\lambda}(r).
\]
The Stieltjes--Perron formula (equivalently, a keyhole contour around the negative axis) therefore yields
\[
\frac{z^{\alpha-1}}{z^\alpha+\lambda}
 =\int_0^\infty \frac{p_{\alpha,\lambda}(r)}{z+r}\,dr,
 \qquad z\notin(-\infty,0].
\tag{2.7}
\]
On the other hand, for \(\Re s>0\), the power series of \(E_\alpha\) gives
\[
\mathcal L\{E_\alpha(-\lambda t^\alpha)\}(s)
 =\sum_{n=0}^{\infty}
  \frac{(-\lambda)^n}{\Gamma(1+\alpha n)}
  \frac{\Gamma(1+\alpha n)}{s^{1+\alpha n}}
 =\frac{s^{\alpha-1}}{s^\alpha+\lambda},
\tag{2.8}
\]
first for \(|s|^\alpha>\lambda\) and then by analytic continuation. Combining (2.7) and (2.8) with the uniqueness of the Laplace transform gives (2.2).

Since \(p_{\alpha,\lambda}>0\) is integrable, \(E_\alpha(-\lambda t^\alpha)>0\). From (2.7) with \(z=s\to+\infty\), multiplication by \(s\) and monotone convergence give \(\int_0^\infty p_{\alpha,\lambda}(r)\,dr=1\). Because \(e^{-rt}<1\) for every \(r>0\) when \(t>0\), (2.2) gives \(E_\alpha<1\). Differentiation under the integral is justified for \(t>0\) by the exponential factor and the bounds on \(p_{\alpha,\lambda}\); this gives the second formula in (2.3).

The small-time expansion (2.4) is simply the convergent power series of \(E_\alpha\). Termwise differentiation gives \(E_\alpha'(z)=\alpha^{-1}E_{\alpha,\alpha}(z)\) or equivalently \(E_\alpha'(t)=-\lambda t^{\alpha-1}E_{\alpha,\alpha}(-\lambda t^\alpha)\), whence (2.5). For (2.6), as \(r\downarrow0\),
\[
p_{\alpha,\lambda}(r)
 =\frac{\sin(\pi\alpha)}{\pi\lambda}\,r^{\alpha-1}
  +O(r^{2\alpha-1}).
\]
The remainder is integrable near \(0\) and exponentially small away from \(0\); Watson's lemma (or a direct split of the integral) gives
\[
E_\alpha(-\lambda t^\alpha)
 =\frac{\sin(\pi\alpha)}{\pi\lambda}\Gamma(\alpha)t^{-\alpha}
  +O(t^{-2\alpha}).
\]
Using the reflection formula \(\Gamma(\alpha)\Gamma(1-\alpha)=\pi/\sin(\pi\alpha)\) proves (2.6). \(\square\)

### Lemma 2.2 (Caputo IVP; RL and finite-acceleration obstructions)

Fix \(0<\alpha<1\), \(\lambda>0\), and \(y_0\in\mathbb R\).

1. The unique solution in \(\mathcal A_{\mathrm{loc}}(0,\infty)\) of
   \[
   {}^{C}D_{0+}^{\alpha}y(t)=-\lambda y(t),\qquad y(0+)=y_0,
   \tag{2.9}
   \]
   is
   \[
   y(t)=y_0 E_\alpha(-\lambda t^\alpha).
   \tag{2.10}
   \]
2. If \(y_0\ne0\), then
   \[
   y'(t)=-\lambda y_0\,\frac{t^{\alpha-1}}{\Gamma(\alpha)}
        +O(t^{2\alpha-1})\qquad(t\downarrow0),
   \tag{2.11}
   \]
   so \(|y'(t)|\to\infty\) as \(t\downarrow0\). In particular, there is no solution of (2.9) with \(y_0\ne0\) and finite derivative at \(0\). If finite acceleration is imposed at \(0\), then \(y_0=0\) and \(y\equiv0\).
3. The Riemann--Liouville equation
   \[
   D_{0+}^{\alpha,\mathrm{RL}}y(t)=-\lambda y(t)
   \tag{2.12}
   \]
   has no nonzero solution in \(\mathcal A_{\mathrm{loc}}\) that is continuous at \(0\). Its general distributional/Laplace solution with fractional initial datum \(d_0=(I_{0+}^{1-\alpha}y)(0+)\ne0\) is
   \[
   y(t)=d_0\,t^{\alpha-1}E_{\alpha,\alpha}(-\lambda t^\alpha),
   \tag{2.13}
   \]
   which behaves as \(d_0 t^{\alpha-1}/\Gamma(\alpha)\) and is unbounded at \(0\).

**Proof.** For \(y\in AC[0,T]\), applying \(I_{0+}^{\alpha}\) to the Caputo derivative gives
\[
I_{0+}^{\alpha}\,{}^{C}D_{0+}^{\alpha}y(t)
 =I_{0+}^{\alpha}I_{0+}^{1-\alpha}y'(t)
 =\int_0^t y'(s)\,ds
 =y(t)-y(0).
\]
Thus (2.9) is equivalent to the weakly singular Volterra equation
\[
y(t)=y_0-\frac{\lambda}{\Gamma(\alpha)}
 \int_0^t(t-s)^{\alpha-1}y(s)\,ds.
\tag{2.14}
\]
Its solution is unique: if two continuous solutions differ by \(w\), then
\[
|w(t)|\le |\lambda|\,I_{0+}^{\alpha}|w|(t),
\]
and iterating gives
\[
|w(t)|\le \frac{|\lambda|^n t^{n\alpha}}{\Gamma(n\alpha+1)}
 \|w\|_{C[0,T]}\longrightarrow0
\]
as \(n\to\infty\). The power series of \(E_\alpha\) satisfies (2.14) term by term using
\[
I_{0+}^{\alpha}\bigl(t^{\alpha n}\bigr)
 =\frac{\Gamma(\alpha n+1)}{\Gamma(\alpha n+\alpha+1)}t^{\alpha(n+1)},
\]
so (2.10) is the unique solution. Since \(E_\alpha(-\lambda t^\alpha)\) is \(C^\infty\) on \((0,\infty)\) and has the bound (2.5) near \(0\), it belongs to \(AC[0,T]\) and gives (2.11).

For (2.12), the identity
\[
D_{0+}^{\alpha,\mathrm{RL}}y(t)
 ={}^{C}D_{0+}^{\alpha}y(t)
  +\frac{y(0+)}{\Gamma(1-\alpha)}t^{-\alpha}
\tag{2.15}
\]
holds for \(y\in AC[0,T]\). Suppose a continuous \(y\in AC[0,T]\) solves (2.12). Put \(g=I_{0+}^{1-\alpha}y\). Because \(y\) is bounded near \(0\), \(g(t)\to0\) as \(t\downarrow0\), and (2.12) says \(g'=-\lambda y\), which is bounded near \(0\). Hence \(g(t)=O(t)\). On the other hand, if \(y(0+)=y_0\ne0\), continuity gives \(y(s)=y_0+o(1)\), so
\[
g(t)=\frac{1}{\Gamma(1-\alpha)}\int_0^t(t-s)^{-\alpha}y(s)\,ds
 =\frac{y_0}{\Gamma(2-\alpha)}t^{1-\alpha}+o(t^{1-\alpha}),
\]
which contradicts \(g(t)=O(t)\) because \(1-\alpha<1\). Thus \(y(0+)=0\). Then \(g=I^{1-\alpha}y\) and the identity (2.15) reduces to \(D_{0+}^{\alpha,\mathrm{RL}}y={}^{C}D_{0+}^{\alpha}y\); (2.12) is therefore the Caputo equation (2.9) with \(y_0=0\), whose unique solution is \(y\equiv0\). The Laplace formula
\[
\mathcal L\{D_{0+}^{\alpha,\mathrm{RL}}y\}(s)=s^\alpha \mathcal Ly(s)-d_0
\]
with \(d_0=(I_{0+}^{1-\alpha}y)(0+)\) gives
\[
\mathcal Ly(s)=\frac{d_0}{s^\alpha+\lambda},
\]
whose inverse is (2.13); the asymptotic follows from \(E_{\alpha,\alpha}(0)=1/\Gamma(\alpha)\). \(\square\)

**Remark 2.3.** Lemma 2.1 is the classical complete-monotonicity result of Pollard [R1] for \(E_\alpha(-x)\); the integral representation (2.2) makes the required sign and asymptotic properties directly checkable. The distinction between Caputo and RL initial data in Lemma 2.2 is the standard fractional initial-data defect discussed for general Sonine kernels in the prior project synthesis `results/open_problem_7_2_findings.md` (m1 and m7).

---

## 3. A covariant proper-time fractional friction law on the mass hyperboloid

### 3.1 Construction

Let \(U^\mu\) be a fixed future unit timelike medium velocity. Let \(u(0)\) be future timelike with \(u(0)\cdot u(0)=1\), and set
\[
\gamma_0=u(0)\cdot U\ge1,\qquad
\rho_0=\operatorname{arcosh}\gamma_0\ge0.
\tag{3.1}
\]
If \(\rho_0>0\), define
\[
N^\mu=\frac{u^\mu(0)-\gamma_0U^\mu}{\sinh\rho_0}.
\tag{3.2}
\]
Then \(N\cdot U=0\), \(N\cdot N=-1\), and \(u(0)=\cosh\rho_0\,U+\sinh\rho_0\,N\). If \(\rho_0=0\), set \(u(0)=U\) and choose any fixed spacelike unit \(N\perp U\) (it will not enter the dynamics).

For \(0<\alpha<1\) and \(\lambda>0\), solve the scalar proper-time Caputo initial-value problem
\[
\boxed{\ {}^{C}D_{0+}^{\alpha}\rho(\tau)=-\lambda\,\rho(\tau),
\qquad \rho(0+)=\rho_0\ }
\tag{3.3}
\]
and define the four-velocity and worldline by
\[
u^\mu(\tau)=\cosh\rho(\tau)\,U^\mu+\sinh\rho(\tau)\,N^\mu,
\tag{3.4}
\]
\[
x^\mu(\tau)=x_0^\mu+\int_0^\tau u^\mu(s)\,ds,\qquad \tau\ge0.
\tag{3.5}
\]
For \(\alpha=1\), (3.3) is interpreted as the ordinary differential equation \(\dot\rho=-\lambda\rho\).

### Theorem 3.1 (global covariant relaxation: mass shell, passivity and stopping law)

Assume \(\rho_0\ge0\), \(\lambda>0\), \(0<\alpha<1\). Then:

1. **(Global solution and positivity.)** The unique solution of (3.3) in \(\mathcal A_{\mathrm{loc}}\) is
   \[
   \rho(\tau)=\rho_0 E_\alpha(-\lambda\tau^\alpha).
   \tag{3.6}
   \]
   It satisfies \(\rho\in C([0,\infty))\cap AC[0,T]\) for every \(T>0\),
   \[
   0<\rho(\tau)\le\rho_0\quad(\rho_0>0),\qquad
   \rho'(\tau)<0\quad(\tau>0,\ \rho_0>0),
   \tag{3.7}
   \]
   and \(\rho(\tau)\to0\) as \(\tau\to\infty\).

2. **(Mass shell and proper-time consistency.)** The curve (3.4)--(3.5) is future timelike, with
   \[
   u(\tau)\cdot u(\tau)=1,\qquad u(\tau)\cdot U=\cosh\rho(\tau)\ge1,
   \quad\text{and}\quad p^2=m^2.
   \tag{3.8}
   \]
   Since \(dx/d\tau=u\) and \(u^2=1\), the parameter \(\tau\) in (3.5) is exactly the proper time of the constructed worldline.

3. **(Covariant four-force and passivity.)** For almost every \(\tau>0\), the four-force is
   \[
   f^\mu=\frac{dp^\mu}{d\tau}
    =m\rho'(\tau)\bigl(\sinh\rho(\tau)\,U^\mu
       +\cosh\rho(\tau)\,N^\mu\bigr)
    \in L^1_{\mathrm{loc}}([0,\infty)).
   \tag{3.9}
   \]
   It obeys
   \[
   f\cdot u=0,\qquad
   f\cdot f=-m^2\rho'(\tau)^2\le0,
   \tag{3.10}
   \]
   and the medium-frame energy \(E(\tau)=p\cdot U=m\cosh\rho(\tau)\) satisfies
   \[
   \frac{dE}{d\tau}=f\cdot U
     =m\sinh\rho(\tau)\,\rho'(\tau)\le0.
   \tag{3.11}
   \]
   Thus the law is strictly passive for \(\rho_0>0\): the particle loses medium-frame energy
   \[
   Q(\tau)=E(0)-E(\tau)=m\bigl(\cosh\rho_0-\cosh\rho(\tau)\bigr)>0
   \qquad(\tau>0,\ \rho_0>0),
   \tag{3.12}
   \]
   with total heat transfer
   \[
   Q_\infty=m(\cosh\rho_0-1).
   \tag{3.13}
   \]
   The rest mass \(m\) remains constant; the medium absorbs energy and spatial momentum. With medium coordinate time \(dt_U=x^0=d\tau\cosh\rho\), \(dE/dt_U=m\tanh\rho\,\rho'\le0\).

4. **(Causal speed and no finite stopping.)** The speed relative to the medium is
   \[
   v(\tau)=\tanh\rho(\tau)\in[0,1).
   \tag{3.14}
   \]
   If \(\rho_0>0\), then for every finite \(\tau>0\), \(\rho(\tau)>0\) and \(v(\tau)>0\); the particle never stops at a finite time. As \(\tau\to\infty\) (with \(\rho_0>0\)),
   \[
   \rho(\tau)=\frac{\rho_0}{\lambda\Gamma(1-\alpha)}
      \tau^{-\alpha}\bigl(1+O(\tau^{-\alpha})\bigr),
   \tag{3.15}
   \]
   \[
   |p_{\rm sp}(\tau)|=m\sinh\rho(\tau)
     =\frac{m\rho_0}{\lambda\Gamma(1-\alpha)}\tau^{-\alpha}
       \bigl(1+O(\tau^{-\alpha})\bigr),
   \tag{3.16}
   \]
   \[
   E(\tau)-m
    =\frac{m\rho_0^2}{2\lambda^2\Gamma(1-\alpha)^2}\tau^{-2\alpha}
      +O(\tau^{-3\alpha}),
   \tag{3.17}
   \]
   \[
   v(\tau)=\frac{\rho_0}{\lambda\Gamma(1-\alpha)}
      \tau^{-\alpha}+O(\tau^{-2\alpha}).
   \tag{3.18}
   \]

5. **(Singular initial acceleration but finite impulse.)** If \(\rho_0>0\),
   \[
   \rho'(\tau)=-\frac{\lambda\rho_0}{\Gamma(\alpha)}
      \tau^{\alpha-1}+O(\tau^{2\alpha-1})
      \longrightarrow-\infty\qquad(\tau\downarrow0).
   \tag{3.19}
   \]
   Hence the proper acceleration magnitude \(|\dot u|_{\rm E}=|\rho'|\) diverges at \(0\), and the four-force is defined at best almost everywhere there. Nevertheless
   \[
   \int_0^T|\dot u|_{\rm E}\,d\tau
     =\int_0^T|\rho'(s)|\,ds
     =\rho_0-\rho(T)\le\rho_0
   \tag{3.20}
   \]
   and \(\int_0^T |f|_{\rm E}\,d\tau=m(\rho_0-\rho(T))\le m\rho_0\) are finite. The total momentum transfer \(p(0)-p(\infty)=(m(\cosh\rho_0-1),m\sinh\rho_0\,\mathbf n)\) in the medium frame is finite.

6. **(Unbounded displacement for \(0<\alpha<1\).)** If \(\rho_0>0\), in the medium rest frame let \(s(\tau)\) be the spatial distance travelled along the fixed direction \(N\). Then
   \[
   s(\tau)=\int_0^\tau\sinh\rho(s)\,ds
   \sim \frac{\rho_0}{\lambda\Gamma(1-\alpha)(1-\alpha)}
        \tau^{1-\alpha}
   \qquad(\tau\to\infty).
   \tag{3.21}
   \]
   Since \(\alpha<1\), \(s(\tau)\to\infty\), even though the speed tends to \(0\). (For \(\rho_0=0\), \(\rho\equiv v\equiv s\equiv0\).) The medium coordinate time satisfies
   \[
   t_U(\tau)=\int_0^\tau\cosh\rho(s)\,ds=\tau+o(\tau)
   \qquad(\tau\to\infty),
   \tag{3.22}
   \]
   so the same divergence holds as a function of laboratory/medium time: \(s\sim C t_U^{1-\alpha}\).

**Proof.** Part 1 is Lemma 2.2(1) together with Lemma 2.1. For part 2, \(U^2=1\), \(N^2=-1\), \(U\cdot N=0\), so
\[
u\cdot u=\cosh^2\rho-\sinh^2\rho=1,\qquad
u\cdot U=\cosh\rho.
\]
Thus \(u\) is future timelike. Equation (3.5) gives \(dx/d\tau=u\), so the proper time \(\tau_{\rm true}\) along the curve obeys \(d\tau_{\rm true}/d\tau=\sqrt{u^2}=1\); with \(\tau_{\rm true}(0)=0\), \(\tau_{\rm true}=\tau\). Then \(p=mu\) gives \(p^2=m^2\).

For part 3, differentiating (3.4) gives
\[
\dot u=\rho'(\sinh\rho\,U+\cosh\rho\,N).
\]
Thus (3.9) holds. Its scalar product with \(u\) is
\[
\rho'\bigl(\cosh\rho\sinh\rho\,U^2
+\sinh\rho\cosh\rho\,N^2
+\text{cross terms}\bigr)=0,
\]
because \(U^2=1\), \(N^2=-1\), and \(U\cdot N=0\); equivalently use Proposition 1.1. Also
\[
f^2=m^2\rho'^2\bigl(\sinh^2\rho\,U^2+\cosh^2\rho\,N^2\bigr)
   =m^2\rho'^2(\sinh^2\rho-\cosh^2\rho)
   =-m^2\rho'^2.
\]
Since \(U\cdot U=1\) and \(N\cdot U=0\),
\[
f\cdot U=m\rho'\sinh\rho=\frac{d}{d\tau}(m\cosh\rho)=E'.
\]
By (3.7), \(\rho\ge0,\rho'\le0\), so \(E'\le0\). Strictness for finite \(\tau\) follows from \(\rho>0\) and \(\rho'<0\) when \(\rho_0>0\). The rest mass is constant by definition \(p=mu\), and (3.12)--(3.13) follow by integration. The coordinate-time formula follows from \(dt_U/d\tau=\cosh\rho\).

Part 4: \(v=dx_{\rm spatial}/dt_U=(\sinh\rho)/\cosh\rho=\tanh\rho<1\). No finite stopping follows from \(\rho(\tau)>0\) for every finite \(\tau>0\). Equations (3.15)--(3.18) follow from Lemma 2.1's large-\(t\) expansion, together with
\[
\sinh\rho=\rho+O(\rho^3),\quad
\cosh\rho-1=\tfrac12\rho^2+O(\rho^4),\quad
\tanh\rho=\rho+O(\rho^3).
\]
Part 5 follows from (2.11) and monotonicity of \(\rho\): \(\int_0^T|\rho'|=-\int_0^T\rho'=\rho_0-\rho(T)\). The energy-momentum transfer is \(p(0)-p(\infty)\).

Part 6: In the medium rest frame \(u=(\cosh\rho,\sinh\rho\,\mathbf n)\), so the spatial speed with respect to proper time is \(\sinh\rho\), and the spatial displacement along \(\mathbf n\) is \(\int_0^T\sinh\rho(s)\,ds\). Since \(\sinh\rho(s)=\rho(s)+O(\rho^3)\) and the leading term is \(C s^{-\alpha}\) with \(C>0\), while \(\alpha<1\), we get
\[
\int_0^T\sinh\rho(s)\,ds
 =\frac{C}{1-\alpha}T^{1-\alpha}+o(T^{1-\alpha}).
\]
Finally, because \(\cosh\rho-1\to0\) as \(\tau\to\infty\),
\[
\frac{1}{\tau}\int_0^\tau(\cosh\rho(s)-1)\,ds\longrightarrow0
\]
by Cesaro averaging, proving (3.22). \(\square\)

### Corollary 3.2 (integer order \(\alpha=1\), and limits)

For \(\alpha=1\), the solution of (3.3) is \(\rho(\tau)=\rho_0e^{-\lambda\tau}\). Then the acceleration at \(0\) is finite, the speed decays exponentially, and the total spatial displacement
\[
s_\infty=\int_0^\infty\sinh(\rho_0e^{-\lambda s})\,ds
\tag{3.23}
\]
is finite (the integrand is bounded by \(C e^{-\lambda s}\) for large \(s\)). Thus the fractional case \(0<\alpha<1\) is qualitatively different from the integer case in three respects: (i) algebraic rather than exponential tail in proper time and medium time; (ii) infinite rather than finite total displacement; (iii) divergent initial acceleration for every nonzero initial rapidity.

For small rapidity \(\rho_0\ll1\), \(v\approx\rho\), \(E-m\approx\frac12m\rho^2\), and \(t_U\approx\tau\); (3.3) reduces to the nonrelativistic Caputo drift law \({}^{C}D^\alpha v=-\lambda v\), with kinetic-energy tail
\[
E(\tau)-m\sim \frac{m\rho_0^2}{2\lambda^2\Gamma(1-\alpha)^2}\tau^{-2\alpha}.
\tag{3.24}
\]
For ultra-relativistic initial motion \(\rho_0\gg1\), \(E(0)\approx \frac12me^{\rho_0}\), \(v(0)\approx1-2e^{-2\rho_0}\), and the initial acceleration singularity (3.19) has coefficient proportional to \(\rho_0\). No finite initial rapidity reaches \(v=1\); the model respects the speed limit at all finite times.

### Proposition 3.3 (Poincare covariance with a material medium)

Under a proper orthochronous Lorentz transformation \(\Lambda\) and a spacetime translation \(a\),
\[
U'=\Lambda U,\qquad N'=\Lambda N,\qquad
u'(\tau)=\Lambda u(\tau),\qquad x'(\tau)=\Lambda x(\tau)+a,
\]
the scalar \(\rho\) satisfies \(u'\cdot U'=u\cdot U=\cosh\rho\), and equation (3.3), being a scalar relation in proper time, is unchanged. Thus the construction is Poincare covariant. The Caputo base point \(\tau=0\) specifies the initial event on the worldline and the beginning of the memory; it does not specify an inertial frame. If \(\rho_0=0\), the solution is constant \(u=U\) and \(x=x_0+\tau U\).

**Proof.** Since \(\Lambda\) preserves the Minkowski inner product, \((u'\cdot U')=u\cdot U\). Proper time is Lorentz scalar. The Caputo integral uses only \(\tau\) and \(\rho\); both are invariant under the simultaneous action above. \(\square\)

**Remark 3.4 (why only the radial sector is written).** Every initial future timelike \(u(0)\) determines \(\rho_0\) and a unique \(N\) by (3.2), so the ansatz (3.4) covers all initial velocity directions. It constrains the velocity direction \(N\) to remain fixed in the medium rest space (no deflection), which is natural for drag toward \(U\). Turning motion in a non-isotropic medium would require a transport law for \(N\) and is left open in Section 7.

---

## 4. Obstructions to naive covariantization and coordinate-time models

### 4.1 Proper-time Caputo applied to the four-velocity

Counterexample 1.3(c) already proves that \(m\,{}^{C}D^\alpha u=-\kappa u\) leaves the mass hyperboloid. A related obstruction holds for the Riemann--Liouville derivative: if \(u(0)\ne0\) is finite and \(u^2=1\), the argument of Lemma 2.2(3) applies: with \(g=I^{1-\alpha}u\) one has \(g(0+)=0\) and \(g'=-\kappa u\) bounded near \(0\), so \(g(t)=O(t)\), whereas \(g(t)=u(0)t^{1-\alpha}/\Gamma(2-\alpha)+o(t^{1-\alpha})\) with \(1-\alpha<1\) and \(u(0)\ne0\), a contradiction; thus \(D_{0+}^{\alpha,\mathrm{RL}}u\) cannot equal the finite vector \(-\kappa u(0)\) at \(0\). Choosing zero fractional initial datum forces \(u\equiv0\) by uniqueness. Thus neither of the naive proper-time four-vector linear drags is compatible with constant rest mass and finite initial four-velocity.

The successful equation (3.3) is scalar in the rapidity \(\rho=\operatorname{arcosh}(u\cdot U)\), and then the unit timelike four-velocity is reconstructed nonlinearly by (3.4). It does not differentiate \(u\) componentwise with a linear parallel drag.

### 4.2 Coordinate-time Caputo on velocity is not Lorentz invariant

Consider a 1+1-dimensional inertial frame \(S\) with coordinate time \(t\) and coordinate velocity \(v=dx/dt\). Suppose one postulates in every inertial frame the coordinate-time Caputo law
\[
{}^{C}D_{t,0+}^{\alpha}v(t)=-\lambda v(t),\qquad v(0)=v_0,\quad 0<\alpha\le1.
\tag{4.1}
\]
By Lemma 2.2 (with \(\lambda\) renamed and \(t\) replacing \(\tau\)), the solution for \(0<\alpha<1\) is \(v(t)=v_0E_\alpha(-\lambda t^\alpha)\); for \(\alpha=1\), \(v(t)=v_0e^{-\lambda t}\).

Take in \(S\) the initial condition \(v_0=0\). Then (4.1) gives \(v(t)\equiv0\), hence the worldline \(x(t)\equiv0\). Now perform a Lorentz boost to a frame \(S'\) in which the origin of \(S\) has velocity \(-\beta\ne0\). With
\[
t'=\gamma(t-\beta x),\qquad x'=\gamma(x-\beta t),\qquad \gamma=(1-\beta^2)^{-1/2},
\]
the same worldline \(x=0\) satisfies \(t'=\gamma t\) and
\(x'=-\gamma\beta t=-\beta t'\), hence coordinate velocity
\[
v'(t')=\frac{dx'}{dt'}=-\beta\ne0,\qquad v'(0)=-\beta.
\tag{4.2}
\]
If (4.1) is imposed in \(S'\) with initial datum \(v'(0)=-\beta\), its unique solution is
\[
v'_{\rm pred}(t')=-\beta E_\alpha(-\lambda (t')^\alpha)
\tag{4.3}
\]
and is not equal to \(-\beta\) for any \(t'>0\). This is a contradiction. Since \(0<E_\alpha<1\), (4.3) moves toward \(0\), whereas the transformed worldline has constant velocity \(-\beta\). Thus the same coordinate-time Caputo law cannot hold in all inertial frames. For \(\alpha=1\) the same contradiction occurs with the exponential \(e^{-\lambda t'}\). The failure is independent of the order being fractional: it stems from selecting an initial simultaneity slice \(t=0\).

### 4.3 Proper time versus medium coordinate time is a genuine dynamical distinction

Even when a material medium supplies a distinguished four-velocity \(U\) and one uses its rest-frame coordinate time \(t_U\), replacing proper time by \(t_U\) gives a different law, not merely a change of notation. For integer order \(\alpha=1\), compare:

- **Proper-time rapidity law (P):** \(\dot\rho=-\lambda\rho\), \(v=\tanh\rho\), so \(d\rho/d\tau=-\lambda\rho\) and \(dt_U/d\tau=1/\sqrt{1-v^2}\).
- **Medium-time velocity law (M):** \(dv/dt_U=-\mu v\).

For the same initial speed \(v_0=\tanh\rho_0>0\), model (P) gives
\[
\frac{dv}{d\tau}
 =-\lambda(1-v^2)\rho,\qquad
\frac{d\tau}{dt_U}=\frac1{\cosh\rho}=\sqrt{1-v^2},
\]
and therefore the exact expression
\[
\left.\frac{dv}{dt_U}\right|_{0}^{(P)}
 =-\lambda(1-v_0^2)^{3/2}\operatorname{artanh}v_0,
\qquad
\left.\frac{dv}{dt_U}\right|_{0}^{(M)}
 =-\mu v_0.
\tag{4.4}
\]
Equating them for all \(v_0\in(0,1)\) would require
\[
\mu
 =\lambda\,\frac{(1-v_0^2)^{3/2}\operatorname{artanh}v_0}{v_0}
 =:\lambda\,g(v_0).
\tag{4.5}
\]
The function \(g(v)\) is nonconstant: \(g(v)\to1\) as \(v\downarrow0\), while \(g(v)\to0\) as \(v\uparrow1\). For example, at \(\lambda=1\),
\[
g(0.1)=0.9883408\ldots,\quad
g(0.5)=0.7135696\ldots,\quad
g(0.9)=0.1354754\ldots.
\tag{4.6}
\]
Therefore no single medium-time damping constant \(\mu\) can reproduce the proper-time rapidity law for all initial speeds. The difference is absent only in the nonrelativistic limit \(v\ll1\), where \(g(v)\approx1\).

If instead one imposes a medium-time Caputo law directly on rapidity, \({}^{C}D_{t_U,0+}^\alpha\rho=-\mu\rho\), then the proper/medium clock relation \(dt_U/d\tau=\cosh\rho(\tau)\) makes it a nonlinear integro-differential equation in \(\tau\). For \(\alpha=1\) it becomes \(d\rho/d\tau=-\mu\rho\cosh\rho\), which cannot equal \(-\lambda\rho\) with constant \(\lambda,\mu\) for all \(\rho>0\). For \(0<\alpha<1\) the Caputo chain rule is nonlocal, so the two equations are even less related.

### 4.4 Why \(u\cdot f\le0\) cannot be used as the sole passivity test

Combining Corollary 1.2 and the model of Section 3:

- For constant rest mass, \(u\cdot f=0\) identically; the physically passive condition is \(f\cdot U\le0\). In our model \(f\cdot U=m\sinh\rho\,\rho'\le0\) while \(f\cdot u=0\).
- If one instead enforces \(u\cdot f<0\), Proposition 1.1 gives \(\dot m<0\), so energy is removed from rest mass. A "drag" four-force parallel to \(u\) can therefore leave velocity unchanged (Counterexample 1.3(b)).
- If one inserts a laboratory three-force as \(f=(0,\mathbf F)\), the sign of \(u\cdot f\) can even be positive for a dragging \(F=-\kappa\mathbf v\) (Counterexample 1.3(a)).

Thus mass-shell kinematics, medium-relative energy loss, and rest-mass evolution must be kept separate.

---

## 5. Asymptotics, identifiability, and preferred-frame signatures

### Proposition 5.1 (tail degeneracy and short-time resolution)

Consider the proper-time model (3.3) with parameters \((\alpha,\rho_0,\lambda)\). For \(0<\alpha<1\), its late-time leading asymptotics are
\[
\rho(\tau)\sim A(\alpha,\rho_0,\lambda)\tau^{-\alpha},\qquad
A=\frac{\rho_0}{\lambda\Gamma(1-\alpha)},
\tag{5.1}
\]
\[
E(\tau)-m\sim \frac{m}{2}A^2\tau^{-2\alpha},
\qquad
|p_{\rm sp}(\tau)|\sim m A\tau^{-\alpha}.
\tag{5.2}
\]
For any \(c>0\), the parameter transformation
\[
(\rho_0,\lambda)\longmapsto(c\rho_0,c\lambda)
\tag{5.3}
\]
leaves \(\alpha\) and \(A\), hence the entire leading late-time laws (5.1)--(5.2), unchanged. Thus measurements of only the leading tail amplitude cannot separate the initial rapidity from the damping coefficient, even if the particle mass and the label proper time are known.

The degeneracy is resolved by short-time data. From (2.4),
\[
\rho(\tau)=\rho_0-\frac{\lambda\rho_0}{\Gamma(1+\alpha)}\tau^\alpha
 +O(\tau^{2\alpha}).
\tag{5.4}
\]
The first nonanalytic coefficient \(B=\lambda\rho_0/\Gamma(1+\alpha)\) transforms to \(c^2B\) under (5.3). If \(\rho_0\) and \(\lambda\) are not known, the ratio \(B/\rho_0=\lambda/\Gamma(1+\alpha)\) determines \(\lambda\) once \(\alpha\) is known; jointly, the observed \(\rho_0>0\), the short-time exponent \(\alpha\), and either \(A\) or \(B\) determine the parameters. In exact noiseless data the power tail \(\tau^{-\alpha}\) distinguishes every \(0<\alpha<1\) from the exponential tail of \(\alpha=1\), and from a different fractional order. (At \(\rho_0=0\), \(A=B=0\) and \(\lambda\) is invisible from the trajectory.)

### Proposition 5.2 (coordinate-time versus proper-time inference)

Suppose one naively fits a coordinate-time Caputo law \(v(t)=v_0E_\alpha(-\mu t^\alpha)\) in a chosen frame \(S\), while the true dynamics is the proper-time law (3.3). For small speeds, \(t\approx\tau\) and the two descriptions agree to leading order; for relativistic speeds the relation \(dt/d\tau=\cosh\rho\) deforms the time parametrization. In particular, at \(\alpha=1\) the initial logarithmic slope ratio is \(g(v_0)\) of (4.5), which varies from \(1\) to \(0\) as \(v_0\) goes from \(0\) to \(1\). Therefore:

1. A nonzero boost changes the coordinate-time law's initial conditions and gives the exact contradiction of Section 4.2 if the same law is applied in every frame.
2. Even in the medium rest frame, an observer who interprets medium time as proper time will infer an apparent damping coefficient \(\mu_{\rm app}\) depending on initial speed:
   \[
   \mu_{\rm app}(v_0)=\lambda g(v_0),
   \tag{5.5}
   \]
   at \(\alpha=1\), defined as the initial-logarithmic-slope-matched coefficient (not claimed to be an exact global exponential fit), unless the clock correction \(d\tau=dt_U\sqrt{1-v^2}\) is applied. Near the ultra-relativistic limit \(v_0\to1\), \(g(v_0)\to0\): the apparent initial damping in laboratory time vanishes, although the proper-time decay rate \(\lambda\) is nonzero.

This gives an exact frame/clock signature, not merely a formal covariance statement.

### Proposition 5.3 (reservoir energy and momentum)

In the medium rest frame, for the model of Section 3, the particle's initial four-momentum is
\[
p^\mu(0)=\bigl(m\cosh\rho_0,\ m\sinh\rho_0\,\mathbf n\bigr),
\]
and as \(\tau\to\infty\) it approaches the rest four-momentum \((m,\mathbf0)\). Thus the medium absorbs the net four-momentum
\[
\Delta P^\mu_{\rm med}
 =\bigl(m(\cosh\rho_0-1),\ m\sinh\rho_0\,\mathbf n\bigr).
\tag{5.6}
\]
Its invariant square is
\[
\Delta P_{\rm med}^2
 =m^2(\cosh\rho_0-1)^2-m^2\sinh^2\rho_0
 =-4m^2\sinh^2(\rho_0/2)\le0,
\tag{5.7}
\]
strictly negative for \(\rho_0>0\) and zero at \(\rho_0=0\). For \(\rho_0>0\) the net energy transfer is positive, while the net momentum transfer is nonzero; an infinite bath can absorb this spacelike four-momentum distribution, whereas a finite isolated reservoir must recoil. This is a reminder that the fixed-\(U\) model is an open-system idealization.

---

## 6. Relation to the Sonine-kernel framework and open extensions

The Caputo derivative in (3.3) is the power-law member of the general Sonine calculus used in the prior project. In the notation of `results/open_problem_7_2_findings.md`, its kernel pair is
\[
\kappa(t)=h_\alpha(t)=\frac{t^{\alpha-1}}{\Gamma(\alpha)},
\qquad
k(t)=h_{1-\alpha}(t)=\frac{t^{-\alpha}}{\Gamma(1-\alpha)},
\qquad
\kappa*k=1 .
\]
For a general Sonine pair \((\kappa,k)\) one may define \(I_\kappa\) and \({}^{C}D_k f=I_k f'\). The relaxation equation \({}^{C}D_k\rho=-\lambda\rho\), with \(\rho(0)=\rho_0\), formally has the Laplace solution
\[
\mathcal L\rho(s)
 =\frac{\rho_0\widehat k(s)}{s\widehat k(s)+\lambda}
 =\frac{\rho_0}{s\bigl(1+\lambda\widehat\kappa(s)\bigr)} ,
\tag{6.1}
\]
using \(\widehat\kappa(s)\widehat k(s)=1/s\). For the power kernel \(\widehat\kappa(s)=s^{-\alpha}\), this reduces to
\(\rho_0s^{\alpha-1}/(s^\alpha+\lambda)\), as it must.

The prior synthesis `results/open_problem_7_2_findings.md` (m1, Theorem 4.3) proves, for exponential-order \(L^1\) pairs, that all relaxation solutions of \({}^{C}D_k u_\lambda=-\lambda u_\lambda\) are completely monotone for every \(\lambda>0\) exactly when \(\kappa\) (equivalently \(k\)) is completely monotone. Hence passivity can persist for general positive completely monotone Sonine kernels under those hypotheses. We do not reprove that general criterion here; for the power kernel Lemma 2.1 supplies a self-contained proof. Note also that the extra factor \(1/s\) in (6.1) is essential. Omitting it gives \(\rho_0s^\alpha/(s^\alpha+\lambda)=\rho_0-\lambda\rho_0/(s^\alpha+\lambda)\), whose inverse on \(t\ge0\) is the distribution \(\rho_0\delta(t)-\lambda\rho_0t^{\alpha-1}E_{\alpha,\alpha}(-\lambda t^\alpha)\), singular at \(0\). The Riemann--Liouville relaxation solution (2.13) is instead obtained by dropping the numerator \(\widehat k\) in the first expression, giving \(\rho_0/(s^\alpha+\lambda)\). Extending the stopping-distance and initial-acceleration classification beyond the power kernel remains open (Section 7).

---

## 7. What remains open

1. **Orders \(1<\alpha<2\) and beyond.** For \(0<\alpha<1\) the kernel \(E_\alpha(-\lambda\tau^\alpha)\) is positive and completely monotone, so the rapidity remains positive. For \(1<\alpha<2\), the Caputo IVP needs an initial derivative and the two-parameter Mittag--Leffler function is no longer completely monotone; sign changes, finite-time zeros, and nonphysical reversal of velocity direction can occur. Whether one can impose a constraint \(\rho\ge0\) with an impact law at \(\rho=0\), and what energy inequality survives, is open here. Higher-order fractional derivatives similarly face the initial-jet and ghost problems familiar from classical Ostrogradsky analysis.

2. **Nonlinear restoring/drag laws.** Replacing \(-\lambda\rho\) by \(-\lambda\sinh\rho\), \(-\lambda\tanh\rho\), or a Coulomb-type law can change the tail and may permit finite stopping or finite displacement. A complete classification of positive solutions, finite stopping times, and energy asymptotics for
   \[
   {}^{C}D_{0+}^{\alpha}\rho=-F(\rho),\qquad \rho\ge0,
   \]
   with monotone \(F\), is left open. In particular, whether a nonzero threshold force below which the law does not act can restore finite stopping is not analyzed here.

3. **General Sonine kernels and memory regularization.** Can one choose a non-power Sonine kernel (with finite/integrable short-time memory) so that a nonzero initial rapidity gives finite initial acceleration while retaining strict passivity and an algebraic tail? Equation (6.1) plus Tauberian conditions is the natural framework, but the exact trade-off between regularity at \(0\) and tail behavior remains to be proved.

4. **Non-inertial / time-dependent media and curved spacetime.** The construction uses constant \(U\) and fixed \(N\). For a medium with proper velocity \(U(\tau)\) varying along the worldline, or for curved spacetime, one must define the relative rapidity and the projection \(N\) with a parallel/Fermi-Walker transport law. The Caputo derivative along proper time is scalar, but the mass-shell reconstruction and local energy \(p\cdot U(\tau)\) generate inertial forces; passivity relative to an accelerating medium is subtle and is not covered by Theorem 3.1.

5. **Angular dynamics and 3+1 turning.** The radial ansatz fixes the spatial direction in the medium frame. A full vector law on the unit mass hyperboloid \(H^3\) that damps both rapidity and angular deviations, preserves \(u^2=1\), and admits a Lyapunov/passivity proof is open in this report.

6. **Radiation reaction and closed-system thermodynamics.** We treated the medium as an external reservoir. A self-consistent closed system should include the medium's recoil and radiation, replace \(U\) by a dynamical four-velocity, and prove a total energy-momentum and entropy statement. Fractional Abraham--Lorentz--Dirac equations with proper-time memory are likely to inherit preacceleration/runaway issues; their rigorous classification is beyond the fixed-bath model.

7. **Finite-data identifiability and stochastic noise.** Proposition 5.1 concerns exact noiseless asymptotics. The structural and practical identifiability of \((\alpha,\rho_0,\lambda)\) under finite observation windows, measurement noise, unknown proper-time calibration, and competing multi-exponential/nonlinear drags is left open. In particular, a finite sum of exponentials can mimic a power tail over a limited range, so no finite-window claim is made here.

8. **Quantum/field-theoretic analogue.** The scalar rapidity construction has no direct analogue for a Dirac field or for the d'Alembertian; fractional wave/Klein-Gordon questions are studied in the separate direction d1 of the swarm, and compatibility of the present proper-time point-particle dissipation with a covariant stress-energy tensor is open.

---

## 8. Verification scripts and exact checks

Two scripts are included in this member directory.

### `verify_symbolic.py` (SymPy)

Checks algebraically:

- \(u^2=1\) for \(u=(\cosh\rho,\sinh\rho)\);
- \(u\cdot u'=0\) and \(u'^2=-(\rho')^2\);
- \(f\cdot u=0\) for \(f=m\rho'(\sinh\rho,\cosh\rho)\);
- \(dE/d\tau=f\cdot U\) for \(E=m\cosh\rho\) and \(U=(1,0)\);
- for the naive four-force \(f=(0,F)\), \(u\cdot f=-\gamma vF\) (positive for \(F=-\kappa v\));
- for the correct four-force \(f=\gamma(F\cdot v,F)\), \(u\cdot f=0\);
- \(u\cdot(-\kappa u)=-\kappa\) in the parallel four-momentum model;
- the exact function \(g(v)=(1-v^2)^{3/2}\operatorname{artanh}v/v\) has limits \(g(0^+)=1\), \(g(1^-)=0\);
- the imaginary part of \(z^{\alpha-1}/(z^\alpha+\lambda)\) on the negative real axis gives the positive density (2.1).

Saved output: `verify_symbolic_output.txt` (ends with `ALL SYMBOLIC CHECKS PASSED`).

### `verify.py` (mpmath, 50-digit precision)

Checks numerically:

- the Stieltjes integral (2.2) against the direct power series \(E_\alpha(-z)\) for several \((\alpha,\lambda,t)\), maximum absolute discrepancy \(1.6\times10^{-46}\);
- positivity and normalization \(\int p_{\alpha,\lambda}=1\);
- strict decrease and bounds \(0<E_\alpha<1\);
- small-time derivative asymptotic (2.5): at \(\alpha=0.43,\lambda=1.7,t=10^{-7}\), exact derivative (through \(E_{\alpha,\alpha}\)) is \(-8037.4605\ldots\) versus leading \(-8062.4288\ldots\);
- large-time tail (2.6): at \(T=200\), ratio of exact \(E_\alpha\) to leading \(T^{-\alpha}/(\lambda\Gamma(1-\alpha))\) is \(0.9847186\ldots\);
- violation of mass shell by the naive Caputo four-velocity drag: at \(\alpha=0.6,\lambda=1.3,t=0.5\), \(u(0)^2=1\) becomes \(u(t)^2=0.2092683\ldots\);
- boost counterexample: rest worldline in \(S\) has \(v'=-0.5\) in a \(\beta=0.5\) frame, whereas the same Caputo law there predicts \(-0.2111909\ldots\) at \(t'=0.7\);
- nonconstancy of \(g(v)\) at \(v=0.1,0.5,0.9,0.99\);
- for the rapidity model, \(u^2=1\) and \(\sinh\rho\,\rho'<0\); tail coefficient and divergence of spatial displacement.

Saved output: `verify_output.txt` (ends with `ALL CHECKS PASSED`).

All numerical checks use dimensionless \(c=1\). None of the proofs depends on the numerical checks; they are independent consistency diagnostics.

---

## 9. Summary of results proved here

- **Proposition 1.1 / Corollary 1.2:** exact four-force decomposition; fixed-mass on-shell forces have \(u\cdot f=0\); strict \(u\cdot f<0\) is rest-mass loss; passivity relative to a medium is \(f\cdot U\le0\).
- **Counterexample 1.3:** three naive relativistic friction laws fail: laboratory three-force as four-force violates energy/mass bookkeeping; parallel \(dp/d\tau=-\kappa u\) does not decelerate and depletes \(m\); parallel Caputo \(D_C^\alpha u=-\lambda u\) leaves the mass hyperboloid.
- **Lemma 2.1 / Lemma 2.2:** positive Stieltjes representation of \(E_\alpha(-\lambda t^\alpha)\), exact signs, small/large-time expansions, Caputo uniqueness, RL initial-data obstruction, divergent initial derivative for every nonzero Caputo datum.
- **Theorem 3.1 / Corollary 3.2 / Proposition 3.3:** a fully Poincare-covariant proper-time fractional friction model on the mass hyperboloid, with constant rest mass, strict energy passivity, causal speed \(<1\), exact algebraic momentum/energy tails, finite impulse but infinite displacement for \(0<\alpha<1\), finite displacement at \(\alpha=1\), and singular initial acceleration. This is the main positive construction.
- **Section 4:** exact no-go/counterexamples for coordinate-time Caputo covariance and for equating proper-time and medium-time drag; exact mismatch function \(g(v_0)\).
- **Section 5:** tail-parameter degeneracy \((\rho_0,\lambda)\mapsto(c\rho_0,c\lambda)\) from leading late-time data; short-time exponent resolves it; reservoir four-momentum transfer.

No literature-priority claim is made. References are listed separately in `references.md`.
