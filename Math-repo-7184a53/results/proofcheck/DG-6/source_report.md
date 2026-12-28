# Fractional Sobolev path-length geometry: a sharp $\alpha p=1$ threshold, multiscale degeneracy, and regional Euler–Lagrange obstruction

**Member:** `m4` (swarm `smy3n6sgg`, direction `d6`)  
**Status:** self-contained analytic results, corroborated numerically by `verify_fractional_length.py` / `verification_output.txt`.

## 0. Scope, conventions and relation to the existing project material

We work with a **positive-definite metric space** $(X,d)$: a set with a finite metric, with the principal examples being closed or complete Riemannian manifolds with their Levi-Civita geodesic distance, flat tori, round spheres, real hyperbolic spaces, homogeneous length spaces and sub-Riemannian Carnot groups (their Carnot–Carathéodory distance). No Lorentzian signature, orientation, spin structure, bundle connection or spectral elliptic operator is used in the definition of the path energy. Where a Riemannian object is needed for differential consequences, only the intrinsic distance and the regional fractional kernel are involved.

The parameter interval is always $[0,1]$, with normalized Lebesgue measure. Fix
\[
0<\alpha<1,\qquad 1\le p<\infty .
\]
A curve is a **continuous** map $\gamma:[0,1]\to X$. Continuity is a genuine boundary condition here: the double integral ignores finite point sets, so without it the endpoint values $\gamma(0),\gamma(1)$ would not influence the energy at all.

This direction is distinct from the Caputo proper-time geodesic and Jacobi equations of the project's background volumes: the object studied here is an intrinsic Gagliardo–Slobodeckij energy on the parameter interval, minimized over curves; there is no fractional derivative of a curve taken in a chosen frame, no proper time, and no Lorentzian congruence.

All results below are derived here. Classical fractional Sobolev theory explains the Morrey side $\alpha p>1$; we make no priority claim for any particular formula and separate classical ingredients from derived statements in `references.md`.

---

## 1. Definitions

### Definition 1 (intrinsic fractional $p$-energy, cost and path metric)

For a continuous curve $\gamma:[0,1]\to X$, define
\[
\mathcal E_{\alpha,p}(\gamma)
 :=\int_0^1\!\int_0^1
 \frac{d(\gamma(t),\gamma(s))^p}{|t-s|^{1+\alpha p}}\;ds\,dt\in[0,\infty],
\tag{1}
\]
with the diagonal integrand declared $0$ at $t=s$. Let
\[
[\gamma]_{\alpha,p}:=\mathcal E_{\alpha,p}(\gamma)^{1/p}.
\tag{2}
\]
Write $\mathcal A_{\alpha,p}(x,y)$ for the continuous curves with
$\gamma(0)=x,\gamma(1)=y$ and $\mathcal E_{\alpha,p}(\gamma)<\infty$. Define the
**atomic fractional cost**
\[
\rho_{\alpha,p}(x,y)
 :=\inf_{\gamma\in\mathcal A_{\alpha,p}(x,y)}
 \mathcal E_{\alpha,p}(\gamma)^{1/p},
\qquad \rho_{\alpha,p}(x,x):=0.
\tag{3}
\]
Finally define the **induced path metric** by the finite-chain construction
\[
D_{\alpha,p}(x,y)
 :=\inf\left\{
 \sum_{j=1}^{N}\rho_{\alpha,p}(x_{j-1},x_j):
 N\in\mathbb N,\ x=x_0,\dots,x_N=y
 \right\}.
\tag{4}
\]
The passage from $\rho_{\alpha,p}$ in (3) to the chain infimum (4) is deliberate:
for general $\rho$ the ordinary triangle inequality need not hold, whereas the
chain construction always has the triangle inequality once $\rho$ is symmetric
and non-degenerate. We prove below that for $\alpha p>1$ both objects are finite,
positive and equivalent to $d$; for $\alpha p\le1$ both collapse to identically
zero on every nontrivial geodesic space.

If $X$ is Riemannian, the integrand in (1) is the intrinsic Gagliardo kernel on
the parameter interval; no tangent-space coordinates are required. On an interval
$[0,T]$ one has the corresponding integral replacing $1$ by $T$ in the outer
limits.

---

## 2. Basic scaling, constant-speed geodesics and explicit models

### Proposition 1 (isometry, reversal, homothety and time dilation)

Let $\gamma:[0,1]\to X$ be continuous.

1. If $\phi:X\to X'$ is a metric isometry, then
   $\mathcal E_{\alpha,p}(\phi\circ\gamma)=\mathcal E_{\alpha,p}(\gamma)$.
   Reversal $\bar\gamma(t)=\gamma(1-t)$ also preserves the energy.
2. If $X$ is a normed vector space and $X_\lambda$ denotes the same vector space
   with norm multiplied by $\lambda>0$, then
   $\mathcal E_{\alpha,p}(\gamma)=\lambda^{p}\mathcal E_{\alpha,p}^{(1)}(\gamma)$
   for the unit norm; the same homogeneity holds in any metric space under
   uniform scaling of all distances.
3. Put $\gamma_T(t):=\gamma(t/T)$ for $t\in[0,T]$. Then
   \[
   \mathcal E^{T}_{\alpha,p}(\gamma_T)
   =T^{\,1-\alpha p}\,\mathcal E^{1}_{\alpha,p}(\gamma).
   \tag{5}
   \]

**Proof.** Items 1–2 are immediate from (1). For item 3, substitute $t=Tu$ and
$s=Tv$: the numerator is unchanged, while
$|t-s|^{-1-\alpha p}ds\,dt
=T^{-1-\alpha p}T^2\,|u-v|^{-1-\alpha p}du\,dv$. ∎

Equation (5) already shows that the energy is not invariant under an affine
change of clock: the factor is $T^{-(\alpha p-1)}$. At $\alpha p=1$ affine time
dilations are neutral, but non-linear reparametrizations will still destroy
non-degeneracy at that critical value (Proposition 4 below).

### Proposition 2 (exact energy of a constant-speed geodesic segment)

Suppose $x\ne y$ and $\sigma:[0,1]\to X$ is a geodesic segment, i.e.
\[
d(\sigma(t),\sigma(s))=L|t-s|\qquad(0\le s,t\le1)
\tag{6}
\]
with $L=d(x,y)>0$. Then
\[
\mathcal E_{\alpha,p}(\sigma)
 =\frac{2\,L^{p}}
 {q\,(q+1)},\qquad q:=p(1-\alpha)>0.
\tag{7}
\]
In particular, if every two points of $X$ are joined by a minimizing constant-speed geodesic
segment, then
\[
\rho_{\alpha,p}(x,y)\le
 \left(\frac{2}{q(q+1)}\right)^{1/p}d(x,y).
\tag{8}
\]

**Proof.** With $d(\sigma(t),\sigma(s))^p=L^p|t-s|^p$, the integrand equals
$L^p|t-s|^{p-1-\alpha p}=L^p|t-s|^{q-1}$. Since $q>0$,
\[
\int_0^1\!\int_0^1 |t-s|^{q-1}ds\,dt
=2\int_0^1\!\int_0^t (t-s)^{q-1}ds\,dt
=\frac{2}{q(q+1)}.
\]
This gives (7) and (8) by infimizing. ∎

### Explicit geometric families where (7) is exact

Let $L$ be the intrinsic distance between two points.

- Euclidean $\mathbb R^n$: a straight segment parametrized by constant speed has
  energy $2L^p/[q(q+1)]$.
- Flat torus $\mathbb R^n/\Lambda$: a shortest straight geodesic of length $L$
  has energy (7).
- Round sphere $S^n_R$: for angular separation $\theta\in[0,\pi]$, a minimizing
  great-circle arc of length $L=R\theta$ has energy (7).
- Real hyperbolic space $\mathbb H^n$: the unique geodesic segment of length $L$
  has energy (7).
- Heisenberg group with its Carnot–Carathéodory metric: every minimizing
  horizontal geodesic segment of length $L$ is an isometric interval and hence
  has energy (7), independently of its shape in coisotropic coordinates.
- Any geodesic space (in particular any proper complete length space): a
  minimizing geodesic between two points is isometric to an interval and gives
  (7).

Thus (7) is an exact solvable model on all these geometries. What is replaced by
a non-local equation is the **choice of parametrization**: the next proposition
shows that concentrating the travel near one endpoint drives the energy to zero
below the threshold, and the Euler–Lagrange result below shows that at the
non-degenerate side the constant-speed straight segment is not even stationary
in Euclidean space when $p=2$.

---

## 3. Concentration and the sharp threshold $\alpha p=1$

### Proposition 3 (exact concentration profile at an endpoint)

Let $x\ne y$, $L=d(x,y)$, and let $\sigma$ be a geodesic segment as in (6). For
$0<\delta<1$, define the reparametrized curve
\[
\gamma_\delta(t):=
\begin{cases}
x,&0\le t\le 1-\delta,\\[2mm]
\sigma\!\left(\dfrac{t-(1-\delta)}{\delta}\right),&1-\delta\le t\le1.
\end{cases}
\tag{9}
\]
Put $q:=p(1-\alpha)>0$ and $\beta:=\alpha p>0$. Then, for every
$\delta\in(0,1)$,
\[
\mathcal E_{\alpha,p}(\gamma_\delta)
 =L^p\left[
 \frac{2}{\alpha q(q+1)}\delta^{\,1-\alpha p}
 -\frac{2\delta}{\alpha p}K_\delta
 \right],
\tag{10}
\]
where
\[
K_\delta:=\int_0^1
 \frac{u^p}{(1-\delta+\delta u)^{\alpha p}}\,du .
\tag{11}
\]
Consequently, as $\delta\downarrow0$,
\[
\boxed{\;
\mathcal E_{\alpha,p}(\gamma_\delta)
 =L^p\left[
 \frac{2}{\alpha q(q+1)}\delta^{\,1-\alpha p}
 +O(\delta)\right].
\;}
\tag{12}
\]

**Proof.** Write $a:=1-\delta$. The double integral splits into moving–moving,
two symmetric moving–stationary cross regions, and stationary–stationary
(which is identically zero).

*Moving–moving.* Put $t=a+\delta u$, $s=a+\delta v$. The distance is
$L|u-v|$, so
\[
I_{mm}
 =L^p\delta^{\,1-\alpha p}\int_0^1\!\int_0^1 |u-v|^{p-1-\alpha p}du\,dv
 =\frac{2L^p}{q(q+1)}\delta^{\,1-\alpha p}.
\tag{13}
\]

*Cross terms.* By symmetry, twice the region $s\in[0,a]$,
$t=a+\delta u$ ($u\in[0,1]$). Here
$d(\gamma_\delta(t),\gamma_\delta(s))=Lu$ and $t-s=\delta u+(a-s)$. Thus
\[
I_{cross}
 =2L^p\delta\int_0^1u^p
 \int_0^a\frac{ds}{(a+\delta u-s)^{1+\alpha p}}\,du.
\]
With $h=a-s$ and $\beta=\alpha p$,
$\int_0^a(h+\delta u)^{-1-\beta}dh
=\frac{(\delta u)^{-\beta}-(a+\delta u)^{-\beta}}{\beta}$, hence
\[
I_{cross}
 =\frac{2L^p}{\beta}
 \left[
 \delta^{\,1-\beta}\int_0^1u^{p-\beta}du
 -\delta\int_0^1u^p(a+\delta u)^{-\beta}du
 \right].
\]
Because $p-\beta=q$ and $\int_0^1u^qdu=1/(q+1)$,
\[
I_{cross}
 =\frac{2L^p}{\beta(q+1)}\delta^{\,1-\alpha p}
 -\frac{2L^p\delta}{\beta}K_\delta .
\tag{14}
\]
Adding (13) and (14), and using
\[
\frac1{q(q+1)}+\frac1{\beta(q+1)}
=\frac{\beta+q}{q\beta(q+1)}
=\frac{p}{q\,\alpha p(q+1)}
=\frac1{\alpha q(q+1)},
\]
gives (10). Since $K_\delta\to\int_0^1u^pdu=1/(p+1)$ as $\delta\downarrow0$,
(12) follows. ∎

### Corollary 1 ($\alpha p<1$: collapse even without changing the trace)

If $\alpha p<1$, then the exponent $1-\alpha p$ is positive in (12). Hence
\[
\lim_{\delta\downarrow0}\mathcal E_{\alpha,p}(\gamma_\delta)=0,
\qquad\text{so}\qquad
\rho_{\alpha,p}(x,y)=0\quad\text{for every }x\ne y.
\tag{15}
\]
Thus on any nontrivial geodesic space the atomic cost and the chain distance
$D_{\alpha,p}$ are identically zero for $\alpha p<1$. This is caused entirely
by concentrating the traversal at one end of the unit parameter interval; the
geometric trace $\sigma([0,1])$ is unchanged.

### Proposition 4 (critical case $\alpha p=1$: multiscale reparametrization still collapses)

Assume $\alpha p=1$. Then $p=1/\alpha>1$. For every nontrivial geodesic space
with points $x\ne y$ and $L=d(x,y)$,
\[
\rho_{\alpha,p}(x,y)=0
\tag{16}
\]
still holds: there are continuous monotone reparametrizations of the same
geodesic segment whose energy tends to $0$.

**Proof.** Let $p>1$ and set $h:=1/N$. Choose spacing $M:=N$ and define, in the
log-time variable $\tau\in[0,\infty)$, a non-increasing continuous function
$g_N$ as follows: $g_N(\tau)=1$ initially; at each of the $N$ centers
$c_k=kM$ ($k=1,\dots,N$), decrease linearly by $h=1/N$ over the interval
$[c_k-\tfrac12,c_k+\tfrac12]$; between these ramps keep the current constant
value; after the $N$-th ramp set $g_N(\tau)=0$. Thus $g_N(0)=1$ and
$g_N(\tau)\to0$ as $\tau\to\infty$.

Put
\[
f_N(t):=g_N(-\log t)\quad(0<t\le1),\qquad f_N(0):=0.
\tag{17}
\]
Then $f_N$ is continuous and monotone, $f_N(0)=0$, $f_N(1)=1$, and
$\gamma_N(t):=\sigma(f_N(t))$ is a continuous curve from $x$ to $y$ with the
same image as $\sigma$.

Since $\alpha p=1$, the kernel exponent in (1) is $1+\alpha p=2$. Under
$t=e^{-\tau}$, $s=e^{-\sigma}$ one has
$ds\,dt/|t-s|^2=d\sigma\,d\tau/[4\sinh^2((\sigma-\tau)/2)]$. Therefore
\[
\mathcal E_{\alpha,p}(\gamma_N)
 =L^p I_N,
\qquad
I_N:=\int_0^\infty\!\!\int_0^\infty
 \frac{|g_N(\sigma)-g_N(\tau)|^p}
 {4\sinh^2((\sigma-\tau)/2)}\,d\sigma\,d\tau .
\tag{18}
\]
Put $d:=|\sigma-\tau|$ and
$K(d):=(4\sinh^2(d/2))^{-1}$. For $d\ge1$, $K(d)\le C e^{-d}$; near $0$,
$K(d)\le C d^{-2}$; in fact $\sinh(d/2)\ge d/2$ gives the global bound $K(d)\le d^{-2}$ for all $d>0$. The support of non-constant differences is contained in an
interval of length $NM+\tfrac12$.

*Far pairs* ($d\ge M/2$): since $|g_N|\le1$,
\[
I_N^{\mathrm{far}}
 \le C (NM)\int_{M/2}^{\infty}e^{-d}\,dd
 \le C NM e^{-M/2}.
\tag{19}
\]

*Near pairs* ($d<M/2$): because consecutive ramp supports are separated by
$M-1>M/2$ for $M\ge4$, the interval between $\tau$ and $\sigma$ meets at most
one ramp. If it meets a ramp and $d\le1$, then
$|g_N(\tau)-g_N(\sigma)|\le(1/N)d$; if $d\ge1$, then
$|g_N(\tau)-g_N(\sigma)|\le1/N$. Hence
$|g_N(\tau)-g_N(\sigma)|\le N^{-1}\min(d,1)$. For a fixed ramp and fixed $d$,
the set of $\tau$ for which $[\tau,\tau+d]$ meets its support has length
$d+1$. Thus a fixed ramp contributes at most
\[
\frac{2}{N^p}\int_0^{M/2}(d+1)\min(d,1)^pK(d)\,dd
 \le C_p N^{-p}(1+\log M),
\]
using integrability of $d^{p-2}$ near $0$ (which holds since $p>1$) and
$\int_1^M d^{-1}dd=\log M$ for large $d$. Summing over the $N$ ramps gives
\[
I_N^{\mathrm{near}}\le C_p N^{1-p}(1+\log M).
\tag{20}
\]
With $M=N$, (19)–(20) give
\[
I_N\le C_p\left[N^{1-p}(1+\log N)+N^2e^{-N/2}\right]\longrightarrow0
\]
because $p>1$. This proves (16). ∎

**Remark (why one ramp did not suffice at the critical value).** Formula (12)
at $\alpha p=1$ gives the positive limit
$2L^p/(p-1)$ for the single-scale concentration (9). Proposition 4 shows that
this is not the infimum: distributing the total endpoint displacement over
$N$ widely separated logarithmic scales makes the quadratic-type self energy
of the $N$ small transitions summable, while the exponentially decaying kernel
suppresses cross-scale interactions. Since $p>1$, the sum of $N$ squares of
size $1/N$ tends to zero, unlike the total-variation linear cost.

### Lemma 5 (one-dimensional fractional Morrey inequality)

Let $0<\alpha<1$, $1<p<\infty$ and $\alpha p>1$. Put
$\theta:=\alpha-1/p\in(0,1)$. There exists a constant
$C_{\alpha,p}<\infty$ such that for every continuous scalar (or vector-valued)
$u:[0,1]\to\mathbb R$ with finite
\[
[u]_{\alpha,p}^p:=\int_0^1\!\int_0^1
 \frac{|u(t)-u(s)|^p}{|t-s|^{1+\alpha p}}\,ds\,dt,
\tag{21}
\]
one has
\[
|u(x)-u(y)|\le C_{\alpha,p}\,[u]_{\alpha,p}\,
 |x-y|^{\alpha-1/p}
 \qquad(x,y\in[0,1]).
\tag{22}
\]

**Proof.** We give a self-contained averaging proof. Let $J=[a,a+\ell]\subset[0,1]$
and write $\bar u_J:=\ell^{-1}\int_J u$. Split $J=J_-\cup J_+$ into its two
equal halves of length $\ell/2$ and area $A=\ell^2/4$ in the product. Denote
the cross integral by
\[
I_{LR}(J):=\int_{J_-}\!\int_{J_+}
 \frac{|u(t)-u(s)|^p}{|t-s|^{1+\alpha p}}\,ds\,dt .
\]
For every $t\in J_-,s\in J_+$ we have $|t-s|\le\ell$, hence
$|t-s|^{-1-\alpha p}\ge\ell^{-1-\alpha p}$, and therefore
\[
\int_{J_-}\!\int_{J_+}|u(t)-u(s)|^p\,ds\,dt
 \le \ell^{1+\alpha p} I_{LR}(J).
\]
Using first the triangle inequality in the double average,
\[
|\bar u_{J_-}-\bar u_{J_+}|
 \le \frac1A\int_{J_-}\!\int_{J_+}|u(t)-u(s)|\,ds\,dt,
\]
then Hölder's inequality on $J_-\times J_+$ (area $A$), gives
\[
|\bar u_{J_-}-\bar u_{J_+}|
 \le \frac1A A^{1-1/p}\left(\ell^{1+\alpha p}I_{LR}(J)\right)^{1/p}
 =4^{1/p}\ell^{\alpha-1/p}I_{LR}(J)^{1/p}.
\tag{23}
\]
The parent average is $(\bar u_{J_-}+\bar u_{J_+})/2$, so for either child
$J'$,
\[
|\bar u_{J'}-\bar u_J|
 \le 2^{2/p-1}\ell^{\alpha-1/p}\,[u]_{\alpha,p}.
\tag{24}
\]
Now fix $x\in J_0$ and construct nested halves
$J_0\supset J_1\supset J_2\supset\cdots$ containing $x$, of lengths
$\ell_j=\ell_0 2^{-j}$. Continuity at $x$ implies $\bar u_{J_j}\to u(x)$,
and summing (24) with $\theta=\alpha-1/p>0$ yields
\[
|u(x)-\bar u_{J_0}|
 \le \frac{2^{2/p-1}}{1-2^{-\theta}}\,
 \ell_0^{\theta}\,[u]_{\alpha,p}.
\tag{25}
\]
Given distinct $x,y$, choose an interval $J_0\subset[0,1]$ of length
$\ell_0\le1$ containing both $x$ and $y$, with
$\ell_0\le3|x-y|$ (for instance
$J_0=[\min(x,y)-|x-y|,\max(x,y)+|x-y|]\cap[0,1]$, or $[0,1]$ if
$|x-y|\ge1/3$). Applying (25) to both $x$ and $y$ and using the same
$\bar u_{J_0}$ proves (22) with an absolute constant depending only on
$\alpha,p$. The same proof applies componentwise to vector-valued curves. ∎

### Theorem 6 (sharp $\alpha p=1$ threshold, induced metric and existence)

Let $(X,d)$ be a nontrivial geodesic metric space; when existence of minimizers
is asserted, assume in addition that $X$ is compact (or proper, with the usual
Arzelà–Ascoli compactness in bounded balls). Fix $0<\alpha<1$, $1\le p<\infty$.

1. **Subcritical and critical collapse.** If $\alpha p\le1$, then
   \[
   \rho_{\alpha,p}(x,y)=0,\qquad D_{\alpha,p}(x,y)=0
   \qquad\text{for all }x,y\in X.
   \tag{26}
   \]
2. **Supercritical coercivity.** If $\alpha p>1$, there is
   $C_{\alpha,p}>0$ such that every continuous finite-energy curve satisfies
   \[
   d(\gamma(t),\gamma(s))\le
   C_{\alpha,p}\,|t-s|^{\alpha-1/p}\,
   \mathcal E_{\alpha,p}(\gamma)^{1/p}.
   \tag{27}
   \]
   In particular,
   \[
   \rho_{\alpha,p}(x,y)\ge
   C_{\alpha,p}^{-1}d(x,y),
   \qquad
   \rho_{\alpha,p}(x,y)\le
   \left(\frac{2}{q(q+1)}\right)^{1/p}d(x,y),
   \tag{28}
   \]
   with $q=p(1-\alpha)>0$.
3. **Path metric.** If $\alpha p>1$, then $D_{\alpha,p}$ is a genuine metric
   on $X$, bi-Lipschitz equivalent to $d$:
   \[
   C_{\alpha,p}^{-1}d(x,y)\le D_{\alpha,p}(x,y)
   \le \left(\frac{2}{q(q+1)}\right)^{1/p}d(x,y).
   \tag{29}
   \]
   It therefore determines the same topology on $X$.
4. **Existence of fractional minimizers.** If $\alpha p>1$ and $X$ is compact
   (or proper), then for every $x,y\in X$ there exists
   $\gamma\in\mathcal A_{\alpha,p}(x,y)$ with
   $\mathcal E_{\alpha,p}(\gamma)=\rho_{\alpha,p}(x,y)^p$.

**Proof.**

*Item 1.* For $\alpha p<1$, use Corollary 1; for $\alpha p=1$, use
Proposition 4. In both cases take the infimum over admissible curves to get
$\rho_{\alpha,p}=0$; (4) then gives $D_{\alpha,p}=0$.

*Item 2.* Let $\gamma$ be continuous of finite energy. For every fixed
$z\in X$, the scalar function $u_z(t):=d(\gamma(t),z)$ is continuous and
satisfies
$|u_z(t)-u_z(s)|\le d(\gamma(t),\gamma(s))$. Hence
$[u_z]_{\alpha,p}\le[\gamma]_{\alpha,p}$. Applying Lemma 5 to $u_z$ gives
\[
|d(\gamma(t),z)-d(\gamma(s),z)|\le
 C_{\alpha,p}|t-s|^{\alpha-1/p}[\gamma]_{\alpha,p}.
\]
Taking the supremum over $z\in X$, and using the metric identity
$\sup_{z\in X}|d(\gamma(t),z)-d(\gamma(s),z)|=d(\gamma(t),\gamma(s))$
(the upper bound is the triangle inequality; $z=\gamma(s)$ gives equality),
proves (27). Setting $t=0,s=1$ gives
$d(x,y)\le C_{\alpha,p}[\gamma]_{\alpha,p}$ for every admissible curve, hence
the lower bound in (28). The upper bound is Proposition 2 applied to a
constant-speed geodesic segment.

*Item 3.* Symmetry follows from reversal invariance. It remains to check
positivity and the triangle inequality of the chain infimum (4). For any chain
$x=x_0,\dots,x_N=y$,
\[
\sum_{j=1}^N\rho_{\alpha,p}(x_{j-1},x_j)
 \ge C_{\alpha,p}^{-1}\sum_{j=1}^Nd(x_{j-1},x_j)
 \ge C_{\alpha,p}^{-1}d(x,y),
\]
so $D_{\alpha,p}(x,y)\ge C_{\alpha,p}^{-1}d(x,y)>0$ for $x\ne y$. Taking the
one-step chain gives $D_{\alpha,p}\le\rho_{\alpha,p}\le
(2/[q(q+1)])^{1/p}d(x,y)$, proving (29). The triangle inequality of $D_{\alpha,p}$
is the usual concatenation of finite chains; symmetry is clear. (Notice that
this proof does not need $\rho$ itself to satisfy the triangle inequality.)

*Item 4.* Let $\gamma_k\in\mathcal A_{\alpha,p}(x,y)$ be a minimizing sequence,
$\mathcal E(\gamma_k)^{1/p}\to\rho_{\alpha,p}(x,y)$. By (27), the
$\gamma_k$ are uniformly bounded and equicontinuous:
$d(\gamma_k(t),\gamma_k(s))\le C|t-s|^{\alpha-1/p}\sup_k[\gamma_k]$.
Arzelà–Ascoli gives a uniformly convergent subsequence
$\gamma_{k_j}\to\gamma$, and the endpoint values are preserved. For each
$t\ne s$, the integrand converges pointwise; Fatou's lemma applied to the
nonnegative product integrand (with denominator $|t-s|^{1+\alpha p}$ fixed)
gives
\[
\mathcal E_{\alpha,p}(\gamma)
 \le\liminf_{j\to\infty}\mathcal E_{\alpha,p}(\gamma_{k_j})
 =\rho_{\alpha,p}(x,y)^p.
\]
By definition of the infimum equality holds. ∎

### Proposition 7 (uniqueness in Euclidean space, non-uniqueness on spheres)

Assume $\alpha p>1$, $p>1$.

1. If $X$ is a Euclidean space, or more generally a finite-dimensional normed vector space with strictly convex norm, then for every $x,y$ the
   minimizer of $\mathcal E_{\alpha,p}$ in $\mathcal A_{\alpha,p}(x,y)$ is
   **unique**. (Uniqueness can fail in a general normed space; see the note after the proof.)
2. On the round circle $S^1_R$, for antipodal points $x,-x$ the minimizer is
   **not unique** (at least two distinct minimizing curves exist).

**Proof.** For item 1, the functional is convex as the $p$-power of the
$L^p$-norm of the linear map
$T:u\mapsto\big((u(t)-u(s))/|t-s|^{(1+\alpha p)/p}\big)$ on
$L^p((0,1)^2)$. Strict convexity of the $L^p$ norm for $1<p<\infty$ implies
that if $u\ne v$ both attain the infimum, then $T(u-v)=0$ on a set of full
pairs, hence $u-v$ is constant a.e. and, by continuity and equal endpoints,
$u=v$. For item 2, existence is Theorem 6(4). Reflection of the circle across
the diameter through $x$ and $-x$ preserves the energy and fixes those two
points, and swaps the two semicircles. If a minimizer were unique it would be
pointwise fixed by this reflection; but the fixed set of the reflection on
$S^1_R$ consists only of the two antipodal points, and a continuous
non-constant curve cannot have image contained in a two-point set. Hence there
are at least two minimizers. ∎

**Non-uniqueness in general normed spaces.** The strict-convexity hypothesis in item 1 cannot be dropped. In $(\mathbb R^2,\|\cdot\|_\infty)$ with endpoints $(0,0)$ and $(1,0)$, let $\phi$ be a scalar minimizer, clipped so that $0\le\phi\le1$. Then
\[
u(t)=(\phi(t),0),\qquad
v(t)=(\phi(t),\varepsilon\phi(t)(1-\phi(t)))
\]
are distinct minimizers with equal energy for every $0<|\varepsilon|\le1$: for such $\varepsilon$ the extra component never exceeds the first in absolute value, and it vanishes at the endpoints. Thus uniqueness holds in strictly convex finite-dimensional norms such as Euclidean or $\ell^q$ ($1<q<\infty$), but not in arbitrary normed spaces.

### Corollary 8 (no parameterization-free nonzero fractional length)

Let $(X,d)$ be a nontrivial geodesic space and $x\ne y$. Consider the infimum
of $\mathcal E_{\alpha,p}(\gamma)$ over all continuous curves from $x$ to $y$
whose parameter interval is allowed to vary over $(0,\infty)$, or over all
reparametrizations of a fixed geodesic segment.

- If the parameter length $T$ is arbitrary, then for every $\alpha\in(0,1)$,
  $p\ge1$ the infimum is $0$: for $\alpha p>1$, stretch a constant-speed
  segment to length $T\to\infty$ and use (5); for $\alpha p<1$, contract
  $T\to0$ or use Corollary 1; for $\alpha p=1$, use Proposition 4 at fixed
  interval already.
- With the unit parameter interval $[0,1]$ fixed, the infimum over monotone
  reparametrizations of the geodesic is still $0$ for every $\alpha p\le1$ by
  Corollary 1 and Proposition 4, whereas for $\alpha p>1$ it is strictly
  positive by (28).

Thus the only regime in which an intrinsic fractional path functional can
define a non-degenerate **parameterized** metric is $\alpha p>1$ with the
clock interval fixed; even then the minimizing parametrization is not the
constant-speed one in general (Theorem 9).

---

## 4. Regional fractional Euler–Lagrange equation: the straight Euclidean geodesic is not stationary

Take $X=\mathbb R^n$ with the Euclidean distance, $p=2$, and
\[
\frac12<\alpha<1
\]
(so that $\alpha p=2\alpha>1$, the non-degenerate regime). For a smooth curve
$u:[0,1]\to\mathbb R^n$ define
\[
\mathcal E_\alpha(u)
 =\int_0^1\!\int_0^1
 \frac{\|u(t)-u(s)\|^2}{|t-s|^{1+2\alpha}}\,ds\,dt .
\tag{30}
\]
For each $t$, define the principal-value regional fractional operator on the
interval $(0,1)$,
\[
(\mathcal L_\alpha u)(t)
 :=\operatorname{PV}\!\int_0^1
 \frac{u(t)-u(s)}{|t-s|^{1+2\alpha}}\,ds .
\tag{31}
\]
The symmetric principal value is well-defined for $u\in C^{1,\beta}$ with $\beta>2\alpha-1$ (in particular for $C^2$ curves): the local cancellation leaves an integrand of size $h^{\beta-2\alpha}$, which is integrable at $h=0$ precisely when $\beta>2\alpha-1$. It need not exist for every $C^1$ function when $\alpha>1/2$: for $1<\gamma<2\alpha$, the $C^1$ function $u(t)=|t-\tfrac12|^\gamma$ has a symmetric truncated regional integral at $t=\tfrac12$ that diverges to $-\infty$. Under the stated regularity, the operator is the regional (censored) fractional Laplacian of order $2\alpha$ on $(0,1)$, with only the endpoint traces imposed at $0$ and $1$.

### Theorem 9 (affine first variation is nonzero)

Let $u_0(t):=a\,t$ with $a\in\mathbb R^n\setminus\{0\}$. Then $u_0$ is not a
stationary point of $\mathcal E_\alpha$ among smooth variations vanishing at
the endpoints. More precisely, for every
$\eta\in C^\infty([0,1];\mathbb R^n)$ with
$\eta(0)=\eta(1)=0$,
\[
\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0}
 \mathcal E_\alpha(u_0+\varepsilon\eta)
 =4\int_0^1\langle \eta(t),(\mathcal L_\alpha u_0)(t)\rangle\,dt,
\tag{32}
\]
and for $\eta_0(t):=t(1-t)(t-\tfrac12)a$ one has
\[
\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0}
 \mathcal E_\alpha(u_0+\varepsilon\eta_0)>0.
\tag{33}
\]
Consequently the minimizer from Theorem 6/Proposition 7 is not the
constant-speed affine parametrization.

**Proof.** Since $\alpha<1$, differentiating under the double integral is
absolutely integrable near the diagonal: the product of two differences is
$O(|t-s|^2)$, while the kernel is $|t-s|^{-1-2\alpha}$, and
$2-1-2\alpha=1-2\alpha>-1$. Thus
\[
\delta\mathcal E_\alpha(u_0)[\eta]
 =2\int_0^1\!\int_0^1
 \frac{\langle u_0(t)-u_0(s),\eta(t)-\eta(s)\rangle}
 {|t-s|^{1+2\alpha}}\,ds\,dt.
\]
For $\alpha>1/2$ the two split terms below are not individually integrable near the diagonal; they must be interpreted with a symmetric cutoff $|t-s|>\varepsilon$ and $\varepsilon\downarrow0$. The odd boundary terms cancel in that limit, and the split gives
\[
2\int\langle u_0(t)-u_0(s),\eta(t)\rangle K\,dsdt
-2\int\langle u_0(t)-u_0(s),\eta(s)\rangle K\,dsdt
=4\int\langle \eta(t),J(t)\rangle dt,
\]
with
\[
J(t):=\operatorname{PV}\!\int_0^1
 \frac{u_0(t)-u_0(s)}{|t-s|^{1+2\alpha}}\,ds
 =(\mathcal L_\alpha u_0)(t).
\]
This is (32).

Now $u_0(t)-u_0(s)=a(t-s)$. Changing variables $h=t-s$,
\[
J(t)=a\left[
 \operatorname{f.p.}\int_0^t h^{-2\alpha}dh
 -\operatorname{f.p.}\int_0^{1-t} h^{-2\alpha}dh
 \right].
\]
For $\alpha\ne \tfrac12$ this gives
\[
J(t)=a\,c_\alpha(t),\qquad
c_\alpha(t):=\frac{t^{1-2\alpha}-(1-t)^{1-2\alpha}}{1-2\alpha},
\tag{34}
\]
and for $\alpha=\tfrac12$,
\[
J(t)=a\,\log\frac{t}{1-t}.
\tag{35}
\]
In both cases $c_\alpha(1-t)=-c_\alpha(t)$, and for $t\in(\tfrac12,1)$ one
has $c_\alpha(t)>0$. Let
$\eta_0(t):=\psi(t)a$ with
$\psi(t):=t(1-t)(t-\tfrac12)$. Then $\psi(1-t)=-\psi(t)$,
$\psi(t)>0$ on $(\tfrac12,1)$, and
\[
\int_0^1\langle\eta_0(t),J(t)\rangle dt
 =|a|^2\int_0^1\psi(t)c_\alpha(t)\,dt
 =2|a|^2\int_{1/2}^1\psi(t)c_\alpha(t)\,dt>0.
\tag{36}
\]
Thus (33) follows from (32). A direct beta-integral evaluation gives the exact concentration identity
\[
\begin{gathered}
\int_0^1\psi(t)c_\alpha(t)\,dt
=\frac{1}{(3-2\alpha)(4-2\alpha)(5-2\alpha)}>0,\\
\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0}
\mathcal E_\alpha(u_0+\varepsilon\eta_0)
=\frac{4|a|^2}{(3-2\alpha)(4-2\alpha)(5-2\alpha)}>0 .
\end{gathered}
\tag{37}
\]
∎

**Geometric meaning.** The ordinary Riemannian geodesic equation is local and
reparametrization invariant; a constant-speed Euclidean segment solves it. For
the regional fractional energy, the first variation involves the nonlocal
operator (31), and even an affine one-dimensional curve has a nonzero
principal-value force unless one adjusts its time parametrization (and possibly
adds normal displacement). On a line, symmetry and strict convexity force the
unique minimizer to have image on the same line, but it is not affine; it has a
nontrivial boundary-layer profile. The numerical quadratic minimization in
`verification_output.txt` confirms this: at $p=2,\alpha=0.75$, the discrete
minimizer is below the affine energy and has $u(1/4)\approx0.356$ instead of
$0.25$, with steeper slopes near the endpoint.

---

## 5. Dimensional and metric checks

- The parameter domain has dimension one. The fractional Sobolev embedding
  threshold is $\alpha p>1$ (equivalently $\alpha>1/p$), not a spatial
  dimension threshold. The spatial dimension $n$ enters only through the
  available geodesic segments and the chosen distance.
- At $\alpha p>1$, (27) gives the exact Hölder exponent
  $\theta=\alpha-1/p$ for the continuous representative of an admissible
  curve. As $\alpha p\downarrow1$, $\theta\downarrow0$, and the
  $N^{1-p}$ multiscale construction of Proposition 4 takes over at the
  critical line.
- Equation (7) is homogeneous of degree $p$ in spatial lengths; equation (5)
  is homogeneous of degree $1-\alpha p$ in time. These are the only scaling
  degrees of the object.
- The boundary condition is Dirichlet trace at the two endpoints
  $t=0,1$. For $\alpha p>1$ traces are continuous; for $\alpha p\le1$ we still
  impose continuity of the curve, otherwise endpoint values are invisible to
  the integral. The regional operator (31) has no exterior data on
  $\mathbb R\setminus(0,1)$, unlike the restricted fractional Laplacian.

---

## 6. Numerical corroboration

The script `verify_fractional_length.py` reproduces all checks saved in
`verification_output.txt`. The analytic proofs do not rely on the numerical
values; the checks serve to catch algebra and scaling mistakes.

1. **Constant-speed formula.** For
   $(\alpha,p)=(0.4,1.5),(0.5,2.0),(0.75,2.0)$ the exact formula (7) agrees
   with midpoint quadrature to relative errors from $<10^{-15}$ to about
   $2\%$ on the singular kernel (the coarse errors are quadrature-resolution
   effects near the diagonal).
2. **Concentration scaling.** Formula (10) evaluated with adaptive quadrature
   gives, for the last pair $\delta=10^{-4},10^{-5}$:
   - $\alpha p=0.5$: slope $0.498884$ versus $1-\alpha p=0.5$;
   - $\alpha p=1$: $E(\delta)=1.9999933333$ at $\delta=10^{-5}$ versus the
     predicted single-ramp limit $2$;
   - $\alpha p=1.5$: slope $-0.500000$ versus $1-\alpha p=-0.5$.
3. **Critical multiscale collapse.** At $\alpha p=1$ the transformed energy
   $I_N$ of Proposition 4 decreases as $N$ grows:
   - $p=2$: $I_N=1.45003,0.78036,0.52539,0.39737,0.31977,0.26756$ for
     $N=2,4,6,8,10,12$;
   - $p=1.5$: $I_N=3.08144,2.34048,1.93635,1.68888,1.51732,1.38928$ for the
     same $N$.
4. **Affine first variation.** For $u_0(t)=t$ and
   $\eta_0(t)=t(1-t)(t-\tfrac12)$, the integral
   $\int_0^1\psi(t)c_\alpha(t)dt$ is positive for
   $\alpha=0.55,0.6,0.75,0.9$ (values $0.046535,0.052214,0.076190,0.118371$),
   corroborating (36).
5. **Regional quadratic minimizer.** On a trapezoidal grid with
   $N=50,100,200$, $p=2,\alpha=0.75$, the discrete minimum has
   $E_{\min}/E_{\rm affine}\approx0.70$, $u(1/4)\approx0.36$ and
   $u(1/2)=0.5$; the minimizer is visibly non-affine.

---

## 7. What fractional calculus can and cannot contribute here

**Can contribute.**

1. An isometry-invariant, purely metric nonlocal energy (1) can be defined
   without frames or coordinates, using only the geodesic distance.
2. For $\alpha p>1$ it yields a genuine bi-Lipschitz path metric
   $D_{\alpha,p}$ equivalent to the original metric (29), with coercive
   Hölder regularity (27) and minimizers on compact geodesic spaces.
3. It gives exact solvable values on every constant-speed geodesic segment,
   hence on Euclidean spaces, flat tori, round spheres, hyperbolic spaces and
   horizontal geodesics of Heisenberg groups (7).
4. It produces a meaningful nonlocal variational problem with a regional
   fractional Euler–Lagrange operator (31), whose solutions exhibit boundary
   layers absent from the local geodesic equation.

**Cannot contribute (in this realization).**

1. For $\alpha p\le1$ the atomic cost is identically zero on every nontrivial
   geodesic space; no metric remains. At the critical value $\alpha p=1$, the
   collapse survives even through monotone reparametrizations of a single
   geodesic segment (Proposition 4).
2. The energy is not parameterization invariant for any $\alpha,p$: affine
   clock changes scale by $T^{1-\alpha p}$ (5), and allowing arbitrary clock
   length destroys positivity for every order (Corollary 8).
3. At $\alpha p>1$, the local Riemannian geodesic equation does not survive as
   the Euler–Lagrange equation of the fractional energy: constant-speed
   straight segments fail stationarity already in Euclidean space (Theorem 9).
   Thus one cannot interpret (1) as a drop-in nonlocal replacement for
   Riemannian arc length while retaining classical geodesics.
4. The direct atomic infimum $\rho_{\alpha,p}$ is not guaranteed to satisfy the
   triangle inequality by concatenation; the canonical object with a triangle
   inequality is the chain metric $D_{\alpha,p}$ (4). In particular, one must
   not silently identify a "fractional distance" with the one-step infimum.

These statements give a sharp line between a rigorously usable fractional
metric construction ($\alpha p>1$, fixed unit clock, chain metric, regional
variational problem) and degenerate or non-geometric regimes.

---

## 8. Open points

1. **Exact minimizers on flat Euclidean space and circles.** We proved
   existence, uniqueness in Euclidean space and, more generally, in
   finite-dimensional normed spaces with strictly convex norm, and that
   affine constant-speed curves are not stationary. The explicit regional fractional-harmonic profile
   solving $\mathcal L_\alpha u=0$ with Dirichlet endpoint traces is not
   elementary; its boundary regularity and exact boundary-layer asymptotics
   remain open here.
2. **Triangle defect of $\rho_{\alpha,p}$.** The chain metric $D_{\alpha,p}$
   is proved to be a metric. Whether the one-step cost $\rho_{\alpha,p}$
   itself satisfies or fails the triangle inequality for $\alpha p>1$ is not
   settled by our arguments; a counterexample or a quasi-subadditivity
   estimate would sharpen the metric geometry.
3. **Sharp rate at the critical line.** Proposition 4 gives an explicit
   $N^{1-p}(1+\log N)$ upper bound for the staircase energies. The optimal
   decay rate and exact critical capacity of a point for the regional
   kernel on an interval are not determined here.
4. **Higher-dimensional parameter domains.** For maps $[0,1]^m\to X$ the
   Morrey threshold should become $\alpha p>m$; the exact chain-metric and
   critical multiscale analogues in $m\ge2$ are open in this report.
5. **Sub-Riemannian minimizers.** Along a fixed horizontal geodesic the energy
   is exactly (7), but the Euler–Lagrange equation for horizontal variations
   in the Heisenberg/grushin setting is a constrained regional fractional
   system not solved here.

---

## 9. Summary

For the intrinsic Gagliardo energy
$\mathcal E_{\alpha,p}(\gamma)=\iint d(\gamma(t),\gamma(s))^p|t-s|^{-1-\alpha p}$:

- **Sharp threshold:** $\alpha p>1$ is necessary and sufficient for a
  non-degenerate fractional path metric on a nontrivial geodesic space. For
  $\alpha p\le1$ the infimum is zero; at $\alpha p=1$ this already happens
  through multiscale monotone reparametrizations of one geodesic segment.
- **Positive theorem:** For $\alpha p>1$ one gets a Hölder/Morrey estimate,
  existence of minimizers on compact geodesic spaces, and a chain metric
  bi-Lipschitz equivalent to the original metric.
- **Exact solvable geometry:** Constant-speed geodesic segments have energy
  $2L^p/[p(1-\alpha)(p(1-\alpha)+1)]$, giving exact values on Euclidean
  spaces, tori, spheres, hyperbolic spaces and horizontal Heisenberg geodesics.
- **Obstruction:** Regional fractional Euler–Lagrange equations do not retain
  classical straight-line constant-speed geodesics; in Euclidean space the
  affine curve is not stationary. Parameterization dependence and the
  multiscale collapse at the critical line prohibit a parameterization-free
  fractional arc length for every $(\alpha,p)$.
