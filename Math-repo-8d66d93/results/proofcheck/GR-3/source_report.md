# Fractional Variational Gravity: Reparametrization No-Go Theorems and an Exactly Solvable Caputo–FLRW Dust Model

**Member:** m6 (swarm `smy3iinmw`)  
**Direction:** action-level fractional variational gravity in symmetry-reduced curved spacetime  
**Status:** complete report of the results checked in this run. No claim of physical replacement of general relativity or of priority in the literature is made.

---

## 0. Scope and relation to the existing project volume

This report studies fractional constructions at the level of **gravitational actions**, not fractional matter fields on a fixed flat background and not horizon thermodynamics, lensing, or worldline flow. The classical background is the flat Friedmann–Lemaître–Robertson–Walker (FLRW) minisuperspace obtained from the Einstein–Hilbert action plus a cosmological constant and pressureless dust. All conventions and operator definitions are stated below.

The existing project volume `results/relativistic_mechanics_findings.tex` already contains, in its Part III, a detailed analysis of the quadratic proper-time Caputo functional for unconstrained $C^1$ worldline curves and weak extremals. The present report does **not** re-derive those flat-spacetime statements. Its new results are:

1. a formal clarification that natural covariant nonlocality does not by itself violate the second Noether/Bianchi identity;
2. an exact lapse–scale consistency obstruction for actions carrying a nonconstant time weight $w(t)$ (including the power-law weights used in fractional-action cosmology);
3. a compact-support obstruction showing that the Caputo derivative cannot transform as a pure homogeneous density under nonlinear time reparametrizations;
4. a **fixed-endpoint** Caputo boundary-value problem with a sharp Sobolev/trace threshold at $\alpha=\tfrac12$, an exact Hilbert-space minimizer, and its exact hypergeometric FLRW scale factor;
5. an exact terminal singularity and a scale/friedmann-constraint obstruction for that solvable curved model.

The quadratic functional itself is the same Caputo quadratic form as in Part III; the fixed-endpoint Dirichlet problem, the sharp threshold, the FLRW identification $q=a^{3/2}$, and the resulting curved-spacetime geometry are derived here.

---

## 1. Conventions, geometry, and fractional operators

### 1.1 Minisuperspace background

Set $c=1$. Consider a spatially flat FLRW metric on a three-torus $\mathbb{T}^3$ of coordinate volume $V_0$:
$$
ds^2=-N(t)^2\,dt^2+a(t)^2\delta_{ij}\,dx^i dx^j,\qquad i,j=1,2,3,
\tag{1.1}
$$
with $N(t)>0$ and $a(t)>0$. The scalar curvature is
$$
R=6\left(\frac{\ddot a}{N^2a}+\frac{\dot a^2}{N^2a^2}-\frac{\dot N\dot a}{N^3a}\right).
\tag{1.2}
$$
With the Gibbons–Hawking–York boundary term understood and dropped in the bulk variation, the Einstein–Hilbert plus cosmological-constant action reduces, after integration by parts, to
$$
S_{g+\Lambda}
=\int dt\left[-A\,a\,\frac{\dot a^2}{N}-V_0\rho_\Lambda N a^3\right]+\text{boundary},
\qquad
A=\frac{3V_0}{8\pi G},\qquad
\rho_\Lambda=\frac{\Lambda}{8\pi G}.
\tag{1.3}
$$
For pressureless homogeneous dust with conserved comoving mass $V_0\rho_{m0}$ one has the standard minisuperspace term
$$
S_{\rm dust}=-V_0\rho_{m0}\int dt\,N.
\tag{1.4}
$$
Thus, with $U(a)=\rho_\Lambda a^3+\rho_{m0}$,
$$
S_0=\int dt\left[-A\,a\,\frac{\dot a^2}{N}-V_0 N\,U(a)\right].
\tag{1.5}
$$
Variation with respect to $N$ at $N=1$ gives
$$
A\,a\,\dot a^2=V_0\,U(a),
\tag{1.6}
$$
which is the usual Friedmann constraint $3H^2=\Lambda+8\pi G\rho_{m0}/a^3$.

Define
$$
q(t):=a(t)^{3/2}>0,\qquad
B:=\frac{V_0}{6\pi G}.
\tag{1.7}
$$
Because $a\dot a^2=\tfrac49\dot q^2$, the same action becomes
$$
S_0=\int dt\left[-B\,\frac{\dot q^2}{N}-V_0 N\left(\rho_\Lambda q^2+\rho_{m0}\right)\right],
\tag{1.8}
$$
and the $N=1$ Friedmann constraint is
$$
B\,\dot q^2=V_0\left(\rho_\Lambda q^2+\rho_{m0}\right).
\tag{1.9}
$$
In particular, for dust with $\Lambda=0$, the constraint is simply $B\dot q^2=V_0\rho_{m0}$, a constant.

### 1.2 Fractional integrals and derivatives

Let $T>0$ and $0<\alpha<1$. For locally integrable functions $f$ define
$$
(I_{0+}^{\beta}f)(t)=\frac{1}{\Gamma(\beta)}\int_0^t(t-s)^{\beta-1}f(s)\,ds,
\qquad
(I_{T-}^{\beta}f)(t)=\frac{1}{\Gamma(\beta)}\int_t^T(s-t)^{\beta-1}f(s)\,ds
\tag{1.10}
$$
for $\beta>0$. The left Caputo and right Riemann–Liouville derivatives of order $\alpha$ are
$$
{}^{C}D_{0+}^{\alpha}f:=I_{0+}^{1-\alpha}f'
\quad(f\in AC[0,T]),
\qquad
{}^{RL}D_{T-}^{\alpha}f:=-\frac{d}{dt}I_{T-}^{1-\alpha}f.
\tag{1.11}
$$
For $q(0)$ finite one has the relation
${}^{C}D_{0+}^{\alpha}q={}^{RL}D_{0+}^{\alpha}(q-q(0))$.
More generally, the class $q\in I_{0+}^{\alpha}(L^2(0,T))$ means
$q(0)=0$ and $q=I_{0+}^{\alpha}f$ for some $f\in L^2(0,T)$. This is the completion of smooth functions vanishing at $0$ under the quadratic norm $\|D_{0+}^{\alpha}q\|_2$, and we set $J_\alpha[I_{0+}^{\alpha}f]:=\|f\|_2^2$. For $q\in AC[0,T]$ with $q(0)=0$, the semigroup identity $I_{0+}^{\alpha}D_{0+}^{\alpha}q=q$ shows that this agrees with the classical integral (2.18). The minimizer obtained below is in fact absolutely continuous for $\alpha>\tfrac12$, so both definitions coincide on it.

For regular functions for which the endpoint traces are finite, fractional integration by parts gives
$$
\int_0^T f(t)\,{}^{C}D_{0+}^{\alpha}q(t)\,dt
=
\int_0^T q(t)\,{}^{RL}D_{T-}^{\alpha}f(t)\,dt
-q(0)\,(I_{T-}^{1-\alpha}f)(0).
\tag{1.12}
$$
If $f$ has an integrable singular endpoint at $t=T$, the trace
$\lim_{t\to T^-}(I_{T-}^{1-\alpha}f)(t)$ need not vanish; for this reason the boundary-value theorem below is formulated in Hilbert space rather than by a careless formal integration by parts.

---

## 2. Main results

### Theorem 1 (Natural nonlocal actions still obey the second Noether/Bianchi identity)

Let $S[g]$ be a diffeomorphism-invariant, possibly nonlocal, action functional on a manifold $M$ such that
$$
\delta S=\int_M\sqrt{-g}\,E^{ab}\,\delta g_{ab}\,d^4x
\tag{2.1}
$$
for compactly supported smooth variations. Then, distributionally,
$$
\nabla_a E^{ab}=0.
\tag{2.2}
$$

**Proof.** Let $\xi^a$ be compactly supported smooth and take the Lie derivative variation
$\delta g_{ab}=\mathcal L_\xi g_{ab}=\nabla_a\xi_b+\nabla_b\xi_a$. Diffeomorphism invariance gives $\delta S=0$. For a natural metric variation $E^{ab}=E^{ba}$, substituting into (2.1) and integrating by parts gives
$$
0=-2\int_M\sqrt{-g}\,(\nabla_aE^{ab})\,\xi_b\,d^4x.
\tag{2.3}
$$
Since $\xi_b$ is arbitrary and compactly supported, (2.2) follows. $\square$

**Interpretation.** Nonlocality or a fractional power of a **natural covariant** operator does not by itself create a Bianchi-identity obstruction. Such a construction requires a covariant Green kernel/spectral prescription that varies together with the metric. The failures found below come from choosing a time coordinate, a base point, a weight $w(t)$, or a one-sided fractional derivative that destroys the required covariance or the lapse–scale Noether identity.

---

### Theorem 2 (Weighted-action lapse–scale no-go)

Let $w>0$ be a $C^1$ function on an interval, let $U\in C^2$, and consider, at $N=1$ after the lapse variation,
$$
S_w=\int w(t)\left[-A\,a\,\dot a^2-V_0\,U(a)\right]dt.
\tag{2.4}
$$
If $a$ is a solution and $\dot a$ does not vanish identically on the interval, then necessarily
$$
w'(t)=0
\tag{2.5}
$$
there. In particular, with $U(a)=\rho_\Lambda a^3+\rho_{m0}$ and at least one of $\rho_\Lambda,\rho_{m0}$ nonzero, no nonstatic FLRW solution exists for a nonconstant positive weight. For the dust-plus-$\Lambda$ case the only static solution requires $\rho_\Lambda=\rho_{m0}=0$.

**Proof.** Varying the lapse in the unweighted factor gives, at $N=1$,
$$
A\,a\,\dot a^2=V_0\,U(a).
\tag{2.6}
$$
Differentiating (2.6) gives
$$
\dot a\left[A\dot a^2+2A\,a\,\ddot a-V_0U'(a)\right]=0.
\tag{2.7}
$$
The Euler–Lagrange equation of (2.4) with respect to $a$ is
$$
w\left[-A\dot a^2-V_0U'(a)\right]
-\frac{d}{dt}\left(-2A\,w\,a\,\dot a\right)=0,
\tag{2.8}
$$
i.e.
$$
A\dot a^2+2A\,a\,\ddot a-V_0U'(a)
+2A\,\frac{w'}w\,a\,\dot a=0.
\tag{2.9}
$$
On any open set where $\dot a\ne0$, equation (2.7) makes the first three terms of (2.9) zero, leaving
$$
2A\,a\,\frac{w'}w\,\dot a=0.
\tag{2.10}
$$
Since $A,a,w>0$, one gets $w'=0$ on every such interval, and by continuity at boundary points. If $\dot a\equiv0$ on an interval, (2.6) and (2.9) reduce to $U(a)=0$ and $U'(a)=0$; for $U=\rho_\Lambda a^3+\rho_{m0}$ with $a>0$ this forces $\rho_\Lambda=\rho_{m0}=0$; then $U\equiv0$ and the lapse constraint (2.6) forces $\dot a\equiv0$ on the whole interval, contradicting the nonstatic assumption. Hence a static subinterval cannot coexist with a nonstatic one, and the step ``by continuity at boundary points'' is valid. $\square$

**Consequence for fractional weights.** The choices $w(t)=t^\beta$, $w(t)=(t-t_0)^\beta$, or any nonconstant weight with $\beta\ne0$, have $w'\ne0$ wherever $t>0$ (or $t>t_0$), and therefore are incompatible with an expanding or contracting dust/$\Lambda$ phase if both lapse and scale factor are varied in the usual Einstein–Hilbert minisuperspace action.

---

### Theorem 3 (Caputo derivative: no nonlinear time-reparametrization covariance)

Fix $0<\alpha<1$. Under an orientation-preserving change of time $t=f(\tau)$ with $f(0)=0$ and $f'>0$, the only scalar factor compatible with affine rescalings $f(\tau)=c\tau$ is $f'^{-\alpha}$. Suppose that for every smooth increasing $f$ and every smooth $q$ one had the pure-density transformation law
$$
\left({}^{C}D_{0+}^{\alpha}q\right)(f(\tau))
=f'(\tau)^{-\alpha}\,
{}^{C}D_{0+}^{\alpha}(q\circ f)(\tau).
\tag{2.11}
$$
Then (2.11) cannot hold for all smooth increasing $f$, as full coordinate covariance would require: already every nonzero arbitrarily small compactly supported perturbation of an affine map fails it. (The question of whether some isolated nonlinear function could satisfy the scalar test (2.12) is immaterial to coordinate covariance.)

**Proof.** Testing (2.11) on $q(t)=t$ gives the necessary identity
$$
{}^{C}D_{0+}^{\alpha}f(\tau)
=
\frac{f'(\tau)^{\alpha}\,f(\tau)^{1-\alpha}}{\Gamma(2-\alpha)}.
\tag{2.12}
$$
Take the affine map $f(\tau)=c\tau$ and a nonzero $h\in C_c^{\infty}(a,b)$ with $0<a<b$, extended by zero, and put $f_\varepsilon(\tau)=c\tau+\varepsilon h(\tau)$ for small $\varepsilon>0$, so $f_\varepsilon'>0$ and $f_\varepsilon(0)=0$. Fix $\tau_0>b$. At $\tau_0$ one has $h(\tau_0)=h'(\tau_0)=0$, so the right side of (2.12) is independent of $\varepsilon$, while linearity of the Caputo derivative gives
$$
{}^{C}D_{0+}^{\alpha}f_\varepsilon(\tau_0)
=
\frac{c\,\tau_0^{1-\alpha}}{\Gamma(2-\alpha)}
+\varepsilon\,{}^{C}D_{0+}^{\alpha}h(\tau_0).
\tag{2.13}
$$
Thus (2.12) for every small $\varepsilon$ forces
$$
{}^{C}D_{0+}^{\alpha}h(\tau_0)
=\frac{1}{\Gamma(1-\alpha)}\int_a^b(\tau_0-s)^{-\alpha}h'(s)\,ds=0
\quad\text{for all }\tau_0>b.
\tag{2.14}
$$
For $\tau_0>b>|s|$, expand
$$
(\tau_0-s)^{-\alpha}
=\tau_0^{-\alpha}\sum_{n=0}^{\infty}\frac{(\alpha)_n}{n!}\left(\frac{s}{\tau_0}\right)^n
\tag{2.15}
$$
uniformly on $s\in[a,b]$. Equation (2.14) for all $\tau_0>b$ implies every moment $\int_a^b s^n h'(s)\,ds$ vanishes. By density of polynomials in $C[a,b]$, $h'\equiv0$; since $h$ has compact support, $h\equiv0$, a contradiction. Hence (2.11) fails for $f_\varepsilon$. The local case $\alpha=1$ is the exception, where the ordinary chain rule realizes (2.11) with $f'^{-1}$. $\square$

**Remark.** One can of course add compensating history/boundary terms to define other covariant fractional operators, but then the derivative is no longer the pure Caputo operator of (2.11), and the action acquires nonlocal boundary data.

---

### Proposition 4 (Dimensional obstruction and preferred time scale)

For $q=a^{3/2}$ with $[q]=\mathrm{L}^{3/2}$ and $[t]=\mathrm{T}$ (in $c=1$ units), one has
$[{}^{C}D_{0+}^{\alpha}q]=\mathrm{L}^{3/2}\mathrm{T}^{-\alpha}$, so
$$
\left[\int_0^T\left({}^{C}D_{0+}^{\alpha}q\right)^2dt\right]
=\mathrm{L}^3\,\mathrm{T}^{1-2\alpha},
\tag{2.16}
$$
whereas the local Einstein–Hilbert kinetic integral $\int\dot q^2dt$ has dimension
$\mathrm{L}^3\mathrm{T}^{-1}$. Therefore a dimensionally homogeneous fractional kinetic action requires a multiplier $\mu^{2-2\alpha}$ with $[\mu]=\mathrm{T}^{-1}$:
$$
S_{\alpha,\mu}
=
-B\,\mu^{2-2\alpha}\int_0^T\left({}^{C}D_{0+}^{\alpha}q\right)^2dt
+\cdots,
\qquad 0<\alpha<1.
\tag{2.17}
$$
No such factor is needed at $\alpha=1$. Thus every $\alpha\ne1$ Caputo gravity action introduces a preferred inverse-time scale $\mu$; the dimensionless combination $\mu T$ controls the relative weight of the fractional kinetic term. This is an extra physical scale and obstructs invariance under constant rescalings of the proper-time unit unless $\mu$ is separately transformed; the local value $\alpha=1$ has no such scale. $\square$

---

### Theorem 5 (Fixed-endpoint Caputo problem: sharp threshold at $\alpha=\tfrac12$)

Let $0<\alpha<1$, $T>0$, and let
$$
J_\alpha[q]:=\int_0^T\left({}^{C}D_{0+}^{\alpha}q(t)\right)^2dt.
\tag{2.18}
$$
Work in the admissible class $q=I_{0+}^{\alpha}f$ with $f\in L^2(0,T)$ (so $q(0)=0$), and impose the terminal condition $q(T)=Q\ne0$ where the trace exists. Put
$$
g_T(s):=\frac{(T-s)^{\alpha-1}}{\Gamma(\alpha)}.
\tag{2.19}
$$
Then:

1. **If $\alpha>\tfrac12$**, then $g_T\in L^2(0,T)$, the constrained problem has a unique minimizer
   $$
   f_*(s)=\frac{Q\,g_T(s)}{\|g_T\|_2^2},
   \tag{2.20}
   $$
   and
   $$
   \min J_\alpha
   =\frac{Q^2}{\|g_T\|_2^2}
   =Q^2(2\alpha-1)\Gamma(\alpha)^2\,T^{1-2\alpha}.
   \tag{2.21}
   $$
2. **If $0<\alpha\le\tfrac12$**, then $g_T\notin L^2(0,T)$, the terminal trace is unbounded on $L^2(0,T)$, and for every $Q\ne0$, with $D_T:=\{f\in L^2(0,T):\int_0^T(T-s)^{\alpha-1}|f(s)|\,ds<\infty\}$ (a dense subspace containing $C_c^\infty(0,T)$),
   $$
   \inf_{\substack{f\in D_T,\;q(T)=Q}}J_\alpha[q]=0,
   \tag{2.22}
   $$
   but the infimum is not attained. Hence there is no stationary point of the constrained finite-action variational problem.
3. At $\alpha=1$, the formula reduces to the classical line
   $q_*(t)=Qt/T$, $J_1[q_*]=Q^2/T$.

**Proof.** For $q=I_{0+}^{\alpha}f$ with $q(0)=0$,
$$
q(T)=\frac{1}{\Gamma(\alpha)}\int_0^T(T-s)^{\alpha-1}f(s)\,ds
=\langle g_T,f\rangle_{L^2}.
\tag{2.23}
$$
By Cauchy–Schwarz,
$$
\|g_T\|_2^2
=\frac{1}{\Gamma(\alpha)^2}\int_0^T(T-s)^{2\alpha-2}ds
=
\frac{T^{2\alpha-1}}{(2\alpha-1)\Gamma(\alpha)^2}
\tag{2.24}
$$
which is finite exactly when $2\alpha-2>-1$, i.e. $\alpha>\tfrac12$.

If $\alpha>\tfrac12$, minimizing $\|f\|_2^2$ subject to the affine constraint $\langle g_T,f\rangle=Q\ne0$ gives, by the Cauchy–Schwarz equality case, the unique vector (2.20), with norm squared $Q^2/\|g_T\|_2^2$, yielding (2.21). Since $I_{0+}^{\alpha}$ is injective on $L^2$, the corresponding $q$ is unique.

If $\alpha\le\tfrac12$, $g_T\notin L^2$. Choose smooth cutoffs $\chi_\varepsilon\in C_c^\infty([0,T))$ with $0\le\chi_\varepsilon\le1$, $\chi_\varepsilon=1$ on $[0,T-2\varepsilon]$ and $\chi_\varepsilon=0$ near $T$, and set $g_\varepsilon=\chi_\varepsilon g_T\in L^2$. Put
$$
N_\varepsilon:=\langle g_T,g_\varepsilon\rangle,\qquad
D_\varepsilon:=\|g_\varepsilon\|_2^2,\qquad
f_\varepsilon=\frac{Q\,g_\varepsilon}{N_\varepsilon}.
\tag{2.25}
$$
Then $q_\varepsilon=I_{0+}^{\alpha}f_\varepsilon$ is smooth on $(0,T)$ with $f_\varepsilon$ compactly supported away from $T$, hence lies in the classical AC class, and $q_\varepsilon(T)=\langle g_T,f_\varepsilon\rangle=Q$ exactly. Moreover, since $0\le\chi_\varepsilon\le1$ implies $D_\varepsilon\le N_\varepsilon$,
$$
\|f_\varepsilon\|_2^2
=\frac{Q^2D_\varepsilon}{N_\varepsilon^2}
\le\frac{Q^2}{N_\varepsilon}
=\frac{Q^2}{\langle g_T,g_\varepsilon\rangle}.
\tag{2.26}
$$
But, by monotone convergence or direct integration,
$$
\langle g_T,g_\varepsilon\rangle
=\frac{1}{\Gamma(\alpha)^2}\int_0^T r^{\alpha-1}\chi_\varepsilon(T-r)r^{\alpha-1}\,dr
\longrightarrow
\frac{1}{\Gamma(\alpha)^2}\int_0^T r^{2\alpha-2}\,dr
=+\infty
\tag{2.27}
$$
for $\alpha<\tfrac12$ as a power law, and logarithmically at $\alpha=\tfrac12$. Hence $J_\alpha[q_\varepsilon]=\|f_\varepsilon\|_2^2\to0$ within the classical admissible class. It cannot be attained, because $f=0$ a.e. would imply $q(T)=0\ne Q$. Thus there is no minimizer. For the last assertion, let $f\in D_T$ with $q(T)=Q\ne0$ be stationary under variations $h\in C_c^\infty(0,T)$ with $\langle g_T,h\rangle=0$ (these preserve the trace and the endpoints); then $2\langle f,h\rangle=0$ for all such $h$, so $f=c\,g_T$ distributionally, which forces $c=0$, hence $f=0$ a.e. and $q(T)=0$, a contradiction. $\square$

---

### Theorem 6 (Exact fractional FLRW dust model and its singularities)

Assume $\alpha\in(\tfrac12,1)$, $\Lambda=0$, and consider the gauge-fixed dust-only fractional action
$$
S_{\alpha,\mu}^{(0)}[q]
=
-B\,\mu^{2-2\alpha}\int_0^T\left({}^{C}D_{0+}^{\alpha}q\right)^2dt
-V_0\rho_{m0}T,
\tag{2.28}
$$
with fixed endpoints $q(0)=0$ and $q(T)=Q>0$. There is a unique stationary point. Its pure-time profile is
$$
q_*(t)=Q\,\Phi_\alpha\!\left(\frac tT\right),
\tag{2.29}
$$
where, for $x=t/T\in[0,1]$,
$$
\boxed{\;
\Phi_\alpha(x)
=(2\alpha-1)\int_0^x(x-u)^{\alpha-1}(1-u)^{\alpha-1}\,du
=\frac{2\alpha-1}{\alpha}\,x^\alpha\,
{}_2F_1\!\left(1,1-\alpha;\alpha+1;x\right).
\;}
\tag{2.30}
$$
The scale factor $a_*(t)=q_*(t)^{2/3}$ is therefore
$$
\boxed{\;
a_*(t)
=
Q^{2/3}\left[
(2\alpha-1)\int_0^{t/T}(x-u)^{\alpha-1}(1-u)^{\alpha-1}\,du
\right]^{2/3}.
\;}
\tag{2.31}
$$
Moreover:

1. $q_*(t)>0$ and $q_*'(t)>0$ for $0<t<T$, with $q_*(0)=0$, $q_*(T)=Q$.
2. As $t\downarrow0$,
   $$
   q_*(t)
   =
   Q\,\frac{2\alpha-1}{\alpha}\left(\frac tT\right)^\alpha
   \left[1+O\!\left(\frac tT\right)\right],
   \tag{2.32}
   $$
   $$
   a_*(t)
   =
   Q^{2/3}\left(\frac{2\alpha-1}{\alpha}\right)^{2/3}
   \left(\frac tT\right)^{2\alpha/3}
   \left[1+O\!\left(\frac tT\right)\right],
   \tag{2.33}
   $$
   and $H(t)=\dot a_*/a_*$ behaves as
   $$
   H(t)=\frac{2\alpha}{3t}+O\!\left(\frac1T\right),
   \qquad
   3H^2(t)=\frac{4\alpha^2}{3t^2}+O(t^{-1}).
   \tag{2.34}
   $$
3. As $t\uparrow T$, writing $\varepsilon=1-x$,
   $$
   \Phi_\alpha(x)
   =
   x^\alpha\,{}_2F_1\!\left(1,1-\alpha;2-2\alpha;1-x\right)
   +K_\alpha(1-x)^{2\alpha-1},
   \tag{2.35}
   $$
   where
   $$
   K_\alpha
   =
   \frac{(2\alpha-1)\Gamma(\alpha)\Gamma(1-2\alpha)}
        {\Gamma(1-\alpha)}<0.
   \tag{2.36}
   $$
   Consequently
   $$
   q_*'(t)
   =
   -\frac{Q}{T}K_\alpha(2\alpha-1)
      \left(1-\frac tT\right)^{2\alpha-2}
   +O(1)
   \longrightarrow+\infty
   \qquad(t\uparrow T),
   \tag{2.37}
   $$
   so $q_*'$ is integrable at $T$ exactly when $\alpha>\tfrac12$ (with finite integral $\int_0^T q_*'(t)\,dt=q_*(T)=Q$), while $q_*'(t)\to+\infty$ as $t\uparrow T$, and
   $$
   H(t)=\frac23\,\frac{q_*'(t)}{q_*(t)}
   \longrightarrow+\infty
   \qquad(t\uparrow T)
   \tag{2.38}
   $$
   while $a_*(T)=Q^{2/3}<\infty$.
4. The standard dust Friedmann constraint (1.9) is not satisfied for $\alpha\ne1$: near $t=0$,
   $\dot q_*^2\propto t^{2\alpha-2}$ is not constant and $\rho\propto a_*^{-3}\propto t^{-2\alpha}$ has a different exponent from $3H^2\propto t^{-2}$. Equality of exponents requires $2\alpha=2$, i.e. $\alpha=1$.
5. The solution depends explicitly on the future endpoint $T$ in its kernel $(T-s)^{\alpha-1}$. If $q(T)$ is left free, the quadratic form $J_\alpha$ has infimum $0$, attained uniquely at the constant $q=0$; the physical action $S_{\alpha,\mu}^{(0)}[q]=-B\mu^{2-2\alpha}J_\alpha[q]-\text{const}$ with $B>0$ is unbounded below and has only a stationary maximum at $q=0$, not a minimum. Thus nontrivial evolution in the fixed-endpoint stationary problem requires future boundary data.
6. At $\alpha=1$, (2.29)–(2.31) reduce to $q_*(t)=Qt/T$ and $a_*(t)=Q^{2/3}(t/T)^{2/3}$, recovering the exact dust-only ($\Lambda=0$) flat FLRW solution when the lapse constraint (1.9) is matched, i.e.\ when $B(Q/T)^2=V_0\rho_{m0}$. The limit $\alpha\uparrow1$ is nonuniform near $T$: for every $\alpha<1$, $q_*'(t)\to+\infty$ as $t\uparrow T$, whereas at $\alpha=1$ the derivative is the finite constant $Q/T$.

**Proof.** By Theorem 5 with $Q>0$, the unique minimizer in the admissible class is
$$
f_*(s)=Q(2\alpha-1)\Gamma(\alpha)T^{1-2\alpha}(T-s)^{\alpha-1}.
\tag{2.39}
$$
Then $q_*(t)=I_{0+}^{\alpha}f_*(t)$ gives
$$
q_*(t)
=
Q(2\alpha-1)T^{1-2\alpha}
\int_0^t(t-s)^{\alpha-1}(T-s)^{\alpha-1}\,ds.
\tag{2.40}
$$
The substitution $s=Tu$, $t=Tx$ gives (2.30). The hypergeometric representation follows from
$$
\int_0^x(x-u)^{\alpha-1}(1-u)^{\alpha-1}du
=
x^\alpha\int_0^1(1-z)^{\alpha-1}(1-xz)^{\alpha-1}dz
=
\frac{x^\alpha}{\alpha}\,
{}_2F_1(1,1-\alpha;\alpha+1;x).
\tag{2.41}
$$
At $x=1$ the integral is $\int_0^1(1-u)^{2\alpha-2}du=1/(2\alpha-1)$, finite for $\alpha>\tfrac12$, so $q_*(T)=Q$. Positivity is immediate. Monotonicity follows because $f_*$ is positive and increasing, so
$$
q_*'=D_{0+}^{1-\alpha}f_*
=f_*(0)\frac{t^{\alpha-1}}{\Gamma(\alpha)}
+I_{0+}^{\alpha}f_*'>0
\quad\text{on }(0,T).
\tag{2.42}
$$
The small-$x$ expansion of ${}_2F_1(1,1-\alpha;\alpha+1;x)$ at $x=0$ gives (2.32), and then (2.33)–(2.34).

The endpoint expansion follows from the Gauss connection formula for ${}_2F_1(a,b;c;x)$ with
$a=1,b=1-\alpha,c=\alpha+1$, so $c-a-b=2\alpha-1>0$:
$$
{}_2F_1(1,1-\alpha;\alpha+1;x)
=
\frac{\alpha}{2\alpha-1}\,
{}_2F_1(1,1-\alpha;2-2\alpha;1-x)
+\frac{\Gamma(\alpha+1)\Gamma(1-2\alpha)}
{\Gamma(1-\alpha)}
(1-x)^{2\alpha-1}x^{-\alpha}.
\tag{2.43}
$$
Multiplying by $\frac{2\alpha-1}{\alpha}x^\alpha$ gives (2.35) with
$K_\alpha=(2\alpha-1)\Gamma(\alpha)\Gamma(1-2\alpha)/\Gamma(1-\alpha)$.
For $\alpha>\tfrac12$, the argument $1-2\alpha\in(-1,0)$ has $\Gamma(1-2\alpha)<0$, so $K_\alpha<0$. Differentiation of (2.35) gives (2.37); the analytic first term has finite derivative at $x=1$ because $2-2\alpha>0$. Since $q_*(T)=Q>0$, (2.38) follows. Integrability of $q'$ at $T$ is equivalent to $2\alpha-2>-1$, i.e. $\alpha>\tfrac12$, in agreement with the Hilbert-space threshold.

The constraint statement follows from (2.34) and $a_*^{-3}\propto t^{-2\alpha}$. The dependence on $T$ is explicit in (2.40). If $q(T)$ is free, the quadratic form $J_\alpha$ has infimum $0$, attained uniquely at the zero mode $q=0$; for $\alpha>\tfrac12$ the only zero-action admissible function is zero. By contrast, the physical action $S_{\alpha,\mu}^{(0)}$ with $B>0$ is unbounded below (scaling $q\mapsto\lambda q$ gives $J_\alpha\mapsto\lambda^2J_\alpha$ and $S\mapsto-\infty$), and $q=0$ is a stationary maximum over $J_\alpha\ge0$, so it is not an unconstrained minimum of the action. Theorem 5(2) cannot be invoked here because it applies only to $\alpha\le\tfrac12$, whereas Theorem 6 assumes $\alpha>\tfrac12$. The $\alpha=1$ statements are direct substitution. $\square$

---

## 3. Verification

The script `source_verify.py` in this directory performs symbolic and high-precision numerical checks. Its saved output is `source_verification_output.txt`. It checks:

1. the symbolic elimination of $\ddot a$ and $U'(a)$ from the Euler–Lagrange equation, yielding exactly the residual $2A\,a\dot a\,w'$ in Theorem 2;
2. the Taylor obstruction in Theorem 3, yielding coefficient
   $-a_2\,\alpha(1-\alpha)/(2\Gamma(3-\alpha))$, and a numerical compact-bump violation of the homogeneous Caputo law;
3. for $\alpha=0.55,0.60,0.75,0.90$, the equality of the closed-form $J_{\min}$, direct integral norm, endpoint condition $q(T)=Q$, small-$x$ exponent, and numerical Caputo derivative against $f_*$;
4. the connection formula (2.35), negative $K_\alpha$, and the endpoint derivative divergence (2.37);
5. the divergence/convergence of $\int_\varepsilon^1 r^{2\alpha-2}dr$ for $\alpha=0.30,0.50,0.60$, confirming the sharp $\alpha=\tfrac12$ threshold;
6. the Friedmann exponent mismatch for $\alpha=0.60,0.75,0.90,1.00$, with equality only at $\alpha=1$.

Representative numerical values from the output:

- $\alpha=0.60$: $J_{\min}=0.386122874517374863$, ratio to direct integral $=1$;
- $\alpha=0.75$: $J_{\min}=0.530912068245484831$, ratio $=1$;
- $\alpha=0.90$: $J_{\min}=0.524710384963485436$, ratio $=1$;
- $\alpha=0.60$: $K_\alpha=-0.781621804616<0$;
- truncated kernel integral at $\alpha=\tfrac12$: $4.60517,9.21034,13.8155,18.4207$ at $\varepsilon=10^{-2},10^{-4},10^{-6},10^{-8}$, confirming logarithmic divergence.

All checks completed with exit status $0$.

---

## 4. What fractional calculus can and cannot do here

The results separate three logically different issues.

1. **Covariant nonlocality is not automatically inconsistent with Bianchi identities.** By Theorem 1, a natural diffeomorphism-invariant nonlocal action preserves $\nabla_aE^{ab}=0$ formally. The known nonlocal-gravity programme shows that covariant inverse-wave operators can indeed be formulated; this report does not rule that out.

2. **Coordinate-time fractional derivatives and nonconstant time weights break essential gravitational structure.** The Caputo density law fails under nonlinear time reparametrizations (Theorem 3), and a nonconstant weight in the lapse–scale action destroys the Noether consistency between the Friedmann constraint and the scale equation (Theorem 2). These are sharp obstructions, not merely aesthetic dislikes.

3. **A gauge-fixed Caputo–FLRW model can be made mathematically exact, but only with strong qualifications.** It requires a preferred scale $\mu$ (Proposition 4), future boundary data, and the sharp order restriction $\alpha>\tfrac12$ for a finite-action fixed-endpoint extremal (Theorem 5). The resulting exact dust-like scale factor has exponent $2\alpha/3$, fails the GR Friedmann constraint for $\alpha\ne1$, and develops a finite-scale-factor future divergence of $H$ (Theorem 6). It is therefore an exactly solvable boundary-value model, not a generally covariant replacement for Einstein gravity.

---

## 5. Open points

1. For $\Lambda>0$ the fractional Euler problem adds a nonlocal quadratic potential term; the spectrum of the associated two-sided fractional Sturm–Liouville operator and possible de Sitter saddle points are not solved here.
2. Perfect fluids with additional velocity degrees of freedom (scalar fields) may evade the single-function potential assumption in Theorem 2; a full analysis needs the coupled lapse, scale, and scalar equations with the broken Noether identity included.
3. Orders $\alpha\in(1,2)$ and higher, variable-order operators, and distributional boundary traces beyond $I_{0+}^{\alpha}(L^2)$ are outside the present proofs.
4. Natural covariant pseudodifferential operators such as $(-\Box_g+\mu^2)^{-\alpha}$ on FLRW remain a separate, potentially viable direction; their causal Green functions and renormalization are not addressed here.
5. A quantum Wheeler–DeWitt version would require operator-order prescriptions and self-adjoint extensions on the half-line $a>0$; the classical lapse obstruction found here does not by itself decide that quantum problem.
6. Ostrogradsky’s finite-order count does not apply directly to a noninteger Caputo operator; only the local integer-order reductions have the standard finite-dimensional Ostrogradsky Hamiltonian. The minisuperspace kinetic sign is already negative even at $\alpha=1$ (the conformal-factor sign), so the present report makes no separate ghost-freedom claim for fractional orders.
