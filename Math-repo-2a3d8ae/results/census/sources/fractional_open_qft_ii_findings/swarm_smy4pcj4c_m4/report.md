# Ferromagnetic correlation inequalities for fractional $\Phi^4_3$: GHS, the sign of the connected four-point function, and non-$O(3)$ witnesses

**Swarm `smy4pcj4c`, member `m4`.**

**Scope.** This report concerns the finite-volume Duch--Gubinelli--Rinaldi (DGR)
lattice fractional $\Phi^4_3$ measures and their continuum accumulation points
(no $O(3)$ invariance, uniqueness, clustering or mass gap is claimed). It proves
three exact facts and their consequences:

1. the Griffiths--Hurst--Sherman (GHS) inequality holds for the DGR finite-volume
   measure for **every** mass counterterm $r_{\varepsilon,M}\in\mathbb R$, hence
   also in the nonconvex one-loop regime $m^2-r_{\varepsilon,M}<0$ where the APS
   convex cluster expansion and Brascamp--Lieb bounds are unavailable;
2. differentiating GHS at zero external field gives **pointwise nonpositivity**
   of the connected four-point cumulant,
   $\kappa_4(\varphi_{x_1},\varphi_{x_2},\varphi_{x_3},\varphi_{x_4})\le0$,
   equivalently the Lebowitz inequality and positivity of the renormalized
   coupling for every nonnegative weight; this property passes to every
   continuum accumulation point on nonnegative test functions;
3. these correlation inequalities **do not force $O(3)$ invariance**: an explicit
   $B_3$-invariant, coordinate-reflection-positive, ferromagnetic (in fact
   Gaussian) family with symbol $\sum_{j=1}^3|p_j|^{2s}+m^2$ satisfies FKG, GKS,
   GHS and Lebowitz (with equality) and is not $O(3)$-invariant for $0<s<1$.

As an exact sharpening of the prior finite-jet counterexamples, the positive
single-site fourth cumulant of the prior Gaussian-mixture witness
(`smy4920nh/m3`, `smy4nezdq/m3`) is shown to be **incompatible** with the
ferromagnetic/DGR class. All statements are separated below into exact theorems
(with proofs), finite-dimensional/lattice witnesses, and open/conditional
statements.

---

## 0. Setting and imported facts

### 0.1 DGR finite-volume lattice measure

Let $d=3$, $0<s\le1$, $\varepsilon>0$, $M>0$ with $M/(2\varepsilon)\in\mathbb N$,
and
\[
  \Lambda_{\varepsilon,M}=(\varepsilon\mathbb Z)^3/(M\mathbb Z)^3,
  \qquad N=M^3/\varepsilon^3 .
\]
The DGR lattice measure (in the $2\varepsilon^3$ normalization of the prior
reports) is
\[
  d\nu_{\varepsilon,M}(\varphi)
  =\frac{1}{Z_{\varepsilon,M}}
   \exp\Biggl\{-2\varepsilon^3\sum_{x\in\Lambda_{\varepsilon,M}}
      \Bigl[\frac{\lambda}{4}\varphi_x^4
           +\frac{m^2-r_{\varepsilon,M}}{2}\varphi_x^2
           +\frac12\varphi_x(-\Delta_\varepsilon)^s\varphi_x\Bigr]\Biggr\}
   \prod_{x\in\Lambda_{\varepsilon,M}}d\varphi_x ,
  \tag{0.1}
\]
with $\lambda>0$, $m\in\mathbb R$, and an arbitrary mass counterterm
$r_{\varepsilon,M}\in\mathbb R$. Here $(-\Delta_\varepsilon)^s$ is the spectral
fractional lattice Laplacian on the torus (prior `smy4920nh/m4`, `smy4920nh/m8`).

For $0<s\le1$ it has a symmetric jump representation
\[
  (-\Delta_\varepsilon)^s f(x)
  =\sum_{y\in\Lambda_{\varepsilon,M}}H_{s,M,\varepsilon}(x-y)\bigl(f(x)-f(y)\bigr),
  \qquad H_{s,M,\varepsilon}(z)\ge0,\quad H(0)=0,
  \tag{0.2}
\]
with $H(z)\asymp |z|^{-3-2s}$ off the origin and finite row sum
\[
  S_L:=\sum_{z\ne0}H_{s,M,\varepsilon}(z)<\infty
\]
(prior `smy45encj/m1`; `smy4920nh/m4`, Section 2; `smy4920nh/m8`, Lemma 1).
Using $\varphi(-\Delta_\varepsilon)^s\varphi
=\sum_x S_L\varphi_x^2-2\sum_{x<y}H(x-y)\varphi_x\varphi_y$, the measure (0.1)
takes the ferromagnetic Gibbs form
\[
  d\nu_{\varepsilon,M}(\varphi)
  =\frac{1}{Z_{\varepsilon,M}}
   \exp\Bigl\{\sum_{x<y}J_{xy}\varphi_x\varphi_y
                -\sum_x W_{\varepsilon,M}(\varphi_x)\Bigr\}
   \prod_{x\in\Lambda_{\varepsilon,M}}d\varphi_x ,
  \tag{0.3}
\]
where
\[
  J_{xy}=J_{yx}:=2\varepsilon^3H_{s,M,\varepsilon}(x-y)\ge0\quad(x\ne y),
  \qquad
  W_{\varepsilon,M}(u)
  :=\varepsilon^3\bigl(S_L+m^2-r_{\varepsilon,M}\bigr)u^2
    +\frac{\lambda\varepsilon^3}{2}u^4 .
  \tag{0.4}
\]
The quadratic coefficient $S_L+m^2-r_{\varepsilon,M}$ is finite but may be
negative; the quartic coefficient $\lambda\varepsilon^3/2$ is strictly positive.

### 0.2 Imported DGR facts

From the prior volumes (`smy45encj/m1`; `smy4920nh/m3,m4,m6,m7,m8`;
`smy4nezdq/m3,m5,m8`) we use only:

* for every fixed $(\varepsilon,M)$ the measure (0.1) is finite, even, and has
  finite moments of all orders;
* for every fixed $(\varepsilon,M)$ and $0<s\le1$ it satisfies the FKG and
  Ginibre/GKS inequalities of `smy4920nh/m4`, Theorems 2.1--2.2;
* the family $(\nu_{\varepsilon,M})$ is tight as $\varepsilon\downarrow0$
  (with appropriate $M$ and $r_{\varepsilon,M}$), every accumulation point
  $\nu$ is translation invariant, $B_3$-invariant, reflection positive in every
  coordinate hyperplane, non-Gaussian and satisfies the weighted quartic
  exponential moment of `smy4920nh/m7`; hence all moments of fixed Schwartz
  smeared fields converge along subsequences and the Schwinger functions are
  moment-determined;
* every nondegenerate Gaussian violates the DGR quartic exponential bound
  (`smy4920nh/m7`, Lemma 2.0).

We do **not** use, and do not claim, $O(3)$ invariance, uniqueness, clustering
or a mass gap.

---

## 1. Exact theorems

### Theorem 1.1 (GHS inequality for the DGR finite-volume measure, all counterterms)

Fix $0<s\le1$, $\varepsilon,M$ as above, $\lambda>0$, $m\in\mathbb R$ and
**arbitrary** $r_{\varepsilon,M}\in\mathbb R$. For $h=(h_x)_{x\in\Lambda_{\varepsilon,M}}\in[0,\infty)^{\Lambda_{\varepsilon,M}}$,
let
\[
  Z_{\varepsilon,M}(h)
  :=\int \exp\Bigl\{-2\varepsilon^3\sum_{x\in\Lambda_{\varepsilon,M}}
     \Bigl[\frac{\lambda}{4}\varphi_x^4
       +\frac{m^2-r_{\varepsilon,M}}{2}\varphi_x^2
       +\frac12\varphi_x(-\Delta_\varepsilon)^s\varphi_x\Bigr]
     +\sum_x h_x\varphi_x\Bigr\}\prod_x d\varphi_x .
\]
Then for all $x,y,z\in\Lambda_{\varepsilon,M}$,
\[
  u_{3,h}(x,y,z)
  :=\frac{\partial^3}{\partial h_x\,\partial h_y\,\partial h_z}
      \log Z_{\varepsilon,M}(h)
   =\kappa^{h}_{3}(\varphi_x,\varphi_y,\varphi_z)\le0 .
  \tag{1.1}
\]
In particular this holds for $m^2-r_{\varepsilon,M}<0$, including the one-loop
DGR regime where convexity fails.

**Proof.** Rewrite the integral in the form (0.3) with external field
$\sum_xh_x\varphi_x$. The pair interactions satisfy $J_{xy}\ge0$ by (0.2). The
single-site potential $W=W_{\varepsilon,M}$ is even, $C^3$, quartic at
infinity, and
\[
  W'(u)=2\varepsilon^3\bigl(S_L+m^2-r_{\varepsilon,M}\bigr)u
        +2\lambda\varepsilon^3 u^3,
  \qquad
  W'''(u)=12\lambda\varepsilon^3 u\ge0\quad(u\ge0).
  \tag{1.2}
\]
Thus $W'$ is convex on $[0,\infty)$: $W$ belongs to the Ellis--Monroe--Newman
class $\mathcal G$ of even single-site potentials, independently of the sign of
$S_L+m^2-r_{\varepsilon,M}$. The GHS inequality for ferromagnetic lattice
measures with single-site weight in class $\mathcal G$
(Ellis--Monroe--Newman, *Comm. Math. Phys.* **46** (1976) 167--182; see also
Lebowitz, *Comm. Math. Phys.* **35** (1974) 87--92) gives (1.1). $\square$

**Remark 1.1.1 (contrast with the convex cluster expansions).** Prior
`smy4nezdq/m5` showed that the APS cluster expansion and the Brascamp--Lieb
covariance bound require $m^2-r_{\varepsilon,M}>0$, while the formal one-loop
counterterm gives $m^2-r_{\varepsilon,M}<0$ for small $\varepsilon$. The GHS
inequality is **not** lost in that regime: it only requires the single-site
potential to be in class $\mathcal G$, which holds for every sign of the
quadratic coefficient because the quartic coefficient is positive. It is,
however, a one-sided correlation inequality; it does not replace the missing
uniform control needed for clustering (see Section 3).

### Corollary 1.2 (pointwise nonpositivity of the connected four-point function)

For every $0<s\le1$, every $\varepsilon,M$, every $\lambda>0$, every
$m\in\mathbb R$ and every $r_{\varepsilon,M}\in\mathbb R$, the zero-field
measure (0.1) satisfies
\[
  \kappa_4^{\varepsilon,M}(\varphi_{x_1},\varphi_{x_2},\varphi_{x_3},\varphi_{x_4})
  \le0
  \qquad\text{for all }x_1,x_2,x_3,x_4\in\Lambda_{\varepsilon,M}.
  \tag{1.3}
\]
All index repetitions are allowed. In particular
\[
  \kappa_4^{\varepsilon,M}(\varphi_x,\varphi_x,\varphi_x,\varphi_x)
  =\langle\varphi_x^4\rangle-3\langle\varphi_x^2\rangle^2\le0,
  \tag{1.4}
\]
and
\[
  \langle\varphi_x^2\varphi_y^2\rangle
   -\langle\varphi_x^2\rangle\langle\varphi_y^2\rangle
   -2\langle\varphi_x\varphi_y\rangle^2
  =\kappa_4^{\varepsilon,M}(\varphi_x,\varphi_x,\varphi_y,\varphi_y)\le0.
  \tag{1.5}
\]

**Proof.** By the global $\varphi\mapsto-\varphi$ symmetry of the zero-field
measure, all odd cumulants vanish, so for fixed $x_1,x_2,x_3$,
$u_{3,0}(x_1,x_2,x_3)=0$. For $t>0$ and any $x_4$, Theorem 1.1 gives
\[
  0\ge u_{3,t e_{x_4}}(x_1,x_2,x_3)
   =t\,\kappa_4(\varphi_{x_1},\varphi_{x_2},\varphi_{x_3},\varphi_{x_4})
    +O(t^2),
\]
where differentiability follows from the quartic confinement of (0.1).
Dividing by $t$ and letting $t\downarrow0$ yields (1.3). $\square$

### Corollary 1.3 (Lebowitz/moment inequalities and concavity of magnetization)

Let $w=(w_x)_{x\in\Lambda_{\varepsilon,M}}\in[0,\infty)^{\Lambda_{\varepsilon,M}}$,
set $M_w:=\sum_xw_x\varphi_x$, and let
$h\geq0$ be coupled through $e^{hM_w}$.

1. Then
   \[
     \kappa_4(M_w)
     =\sum_{x_1,\ldots,x_4\in\Lambda_{\varepsilon,M}}
        w_{x_1}w_{x_2}w_{x_3}w_{x_4}
        \kappa_4(\varphi_{x_1},\ldots,\varphi_{x_4})\le0,
     \tag{1.6}
   \]
   hence
   \[
     \langle M_w^4\rangle\le 3\langle M_w^2\rangle^2,
     \qquad
     g_R(w):=\frac{3\langle M_w^2\rangle^2-\langle M_w^4\rangle}
                   {\langle M_w^2\rangle^2}\ge0 .
     \tag{1.7}
   \]
2. The function $F(s):=\log Z_{\varepsilon,M}(s w)$, $s\ge0$, satisfies
   $F'''(s)=\kappa_3(M_w,M_w,M_w)_{s w}\le0$; equivalently
   $s\mapsto\langle M_w\rangle_{s w}$ is concave and
   $s\mapsto\operatorname{Var}_{s w}(M_w)$ is nonincreasing on $[0,\infty)$.

**Proof.** The joint cumulant is multilinear in its arguments, so (1.6) is an
immediate consequence of (1.3) and $w_x\ge0$. Since $\langle\varphi_x\rangle=0$,
$\kappa_4(M_w)=\langle M_w^4\rangle-3\langle M_w^2\rangle^2$, proving (1.7).
For the second part, multilinearity and Theorem 1.1 give
\[
  F'''(s)=\kappa_3(M_w,M_w,M_w)_{sw}
  =\sum_{x,y,z}w_xw_yw_z\,\kappa_{3,sw}(\varphi_x,\varphi_y,\varphi_z)\le0 .
  \qedhere
\]
$\square$

**Remark 1.3.1.** The inequality (1.5) is the Lebowitz inequality for the
DGR lattice measure, and (1.7) is the standard nonnegativity of the
renormalized coupling for every positive magnetization weight. They hold on
**every** finite torus, for every counterterm, including the nonconvex regime;
they are not restricted to the convex massive phase.

### Theorem 1.4 (inheritance by continuum accumulation points)

Let $0<s\le1$, and let $\nu$ be any accumulation point as $\varepsilon_k\downarrow0$
(subsequential, with any $M_k$ and counterterms $r_{\varepsilon_k,M_k}$) of the
measures $\nu_{\varepsilon_k,M_k}$ extended to $\mathcal S'(\mathbb R^3)$.
Then for all Schwartz test functions $f_1,\ldots,f_4\in\mathcal S(\mathbb R^3)$
with $f_i\ge0$,
\[
  \kappa_4^\nu\bigl(\varphi(f_1),\varphi(f_2),\varphi(f_3),\varphi(f_4)\bigr)\le0 .
  \tag{1.8}
\]
In particular, for every $f\in\mathcal S(\mathbb R^3)$ with $f\ge0$,
\[
  \kappa_4^\nu(\varphi(f))
  =\langle\varphi(f)^4\rangle_\nu-3\langle\varphi(f)^2\rangle_\nu^2
  \le0,
  \qquad
  \langle\varphi(f)^4\rangle_\nu\le3\langle\varphi(f)^2\rangle_\nu^2 .
  \tag{1.9}
\]

**Proof.** Approximate $f_i\ge0$ by lattice test functions
$f_{i,k}(x):=f_i(x)\mathbf 1_{\Lambda_{\varepsilon_k,M_k}}(x)$ (at lattice sites)
and set $W_{i,k}(x):=\varepsilon_k^3f_{i,k}(x)\ge0$ (the factor $\varepsilon_k^3$
is the natural pairing normalization; any positive normalization is harmless).
The DGR embedding multiplies the lattice field by a radial Fourier cutoff
$\hat\theta(\varepsilon_k|k|)$ with $\hat\theta(0)=1$; for fixed Schwartz
$f_i$ the raw lattice pairing and the embedded pairing differ by $o(1)$ as
$\varepsilon_k\downarrow0$ by the uniform DGR regularity/moment estimates
(DGR, Theorem 1.1; prior `smy4920nh/m7`, Section 6). By (1.3) and
multilinearity,
\[
  \sum_{x_1,\ldots,x_4}\prod_{i=1}^4W_{i,k}(x_i)\,
  \kappa_4^{\nu_k}(\varphi_{x_1},\ldots,\varphi_{x_4})
  =\kappa_4^{\nu_k}\Bigl(\sum_xW_{1,k}(x)\varphi_x,\ldots,
                              \sum_xW_{4,k}(x)\varphi_x\Bigr)\le0 .
  \tag{1.10}
\]
The DGR weighted quartic exponential moment (`smy4920nh/m7`, Theorem 2.2 and
Proposition 4.1; `smy4920nh/m8`) gives uniform integrability of the fourth
powers of every fixed smeared field. Along the subsequence
$\nu_{\varepsilon_k,M_k}\Rightarrow\nu$, all joint moments of
$(\varphi(f_1),\ldots,\varphi(f_4))$ converge, so the left side of (1.10)
converges to the left side of (1.8). Hence (1.8) holds. Taking $f_1=\cdots=f_4=f$
gives (1.9). $\square$

**Remark 1.4.1.** Theorem 1.4 does not assume $O(3)$ invariance or clustering;
it applies to **every** DGR accumulation point. It adds two exact inequalities
to the list of properties of DGR accumulation points in `smy4920nh/m7`:
pointwise nonpositive connected four-point cumulants and Lebowitz positivity
of the renormalized coupling for all nonnegative smearings.

### Theorem 1.5 (a ferromagnetic, $B_3$-invariant, coordinate-reflection-positive Gaussian that is not $O(3)$)

Let $0<s<1$ and $m>0$. Let $G_s$ be the centred Gaussian generalized field on
$\mathbb R^3$ with covariance symbol
\[
  K_s(p):=\sum_{j=1}^3|p_j|^{2s}+m^2,\qquad p\in\mathbb R^3,
  \qquad
  \widehat C_s(p)=\frac{1}{K_s(p)} .
  \tag{1.11}
\]
Then:

1. $G_s$ is translation and $B_3$-invariant, but not $O(3)$-invariant:
   \[
     K_s(e_1)=1+m^2,\qquad
     K_s\!\left(\frac{e_1+e_2}{\sqrt2}\right)=2^{1-s}+m^2\ne1+m^2
     \quad(0<s<1).
     \tag{1.12}
   \]
2. $G_s$ is reflection positive in every coordinate hyperplane.
3. On every finite torus $\Lambda_N=(\mathbb Z/N\mathbb Z)^3$, the associated
   discrete Gaussian measure with precision
   \[
     M=\sum_{j=1}^3L_s^{(j)}+m^2I
     \tag{1.13}
   \]
   (where $L_s^{(j)}$ is the 1D cycle spectral fractional Laplacian in
   coordinate $j$) is a ferromagnetic Gibbs measure: $M_{xy}\le0$ for $x\ne y$,
   $M^{-1}\ge0$, hence it satisfies FKG, GKS, GHS and Lebowitz. Its third and
   fourth cumulants vanish identically, so GHS and Lebowitz hold with equality.
4. $G_s$ does not satisfy the DGR quartic exponential bound: every
   nondegenerate Gaussian fails it (`smy4920nh/m7`, Lemma 2.0). Thus $G_s$ is
   a witness that the **ferromagnetic correlation-inequality class** does not
   force $O(3)$, not a DGR accumulation point.

**Proof.**

1. $B_3$ invariance is immediate from permutation and sign-flip invariance of
   $\sum_j|p_j|^{2s}$; (1.12) proves failure of $O(3)$ symmetry of the symbol
   and hence of the nondegenerate Gaussian measure.
2. Fix the coordinate $x_1$ as Euclidean time and Fourier transform in
   $(x_2,x_3)$ with transverse momentum $p_\perp=(p_2,p_3)$. The time-slice
   symbol is
   \[
     \omega\longmapsto \frac{1}{|\omega|^{2s}+E(p_\perp)},\qquad
     E(p_\perp):=|p_2|^{2s}+|p_3|^{2s}+m^2>0 .
     \tag{1.14}
   \]
   In one dimension this is precisely the massive spectral fractional
   covariance $((-d^2/dx^2)^s+\mu^{2s})^{-1}$ with $\mu^{2s}=E(p_\perp)>0$,
   which is reflection positive for $0<s\le1$ by prior `smy45encj/m1`
   (Theorem 1; positive Stieltjes/Källén--Lehmann density). Equivalently,
   its time covariance $t\mapsto C_E(t)$ is completely monotone, so the
   half-line kernel $(t,s)\mapsto C_E(t+s)$ is positive semidefinite. After
   transverse Fourier transformation the Gaussian OS form on the $x_1$
   half-space is an integral over $p_\perp$ of these positive one-dimensional
   forms, hence is positive. $B_3$ invariance gives the other two coordinate
   hyperplanes.
3. On the finite torus, each 1D spectral fractional cycle operator $L_s^{(j)}$
   has a nonnegative jump kernel (prior `smy45encj/m1`, finite-cycle theorem),
   so its off-diagonal entries are $\le0$ and its diagonal entries are positive.
   Hence $M_{xy}\le0$ for $x\ne y$, and the row sums of $M$ equal $m^2>0$; $M$ is
   a symmetric strictly diagonally dominant $M$-matrix, so $M^{-1}\ge0$. The
   Gaussian density $\propto e^{-\frac12\varphi^TM\varphi}$ is therefore
   log-supermodular and is a ferromagnetic even Gibbs measure; FKG and GKS
   follow (or directly from `smy4920nh/m4`, Theorems 2.1--2.2). All third and
   fourth cumulants of a centred Gaussian vanish, so (1.1) and (1.3) hold with
   equality.
4. This is the quoted Gaussian-tail lemma of `smy4920nh/m7`. $\square$

**Corollary 1.6 (logical consequence for the $O(3)$ problem).** No argument
using only translation invariance, $B_3$ symmetry, coordinate-hyperplane
reflection positivity and the ferromagnetic correlation inequalities
(FKG/GKS/GHS/Lebowitz) can imply $O(3)$ invariance: the finite-torus measures
of Theorem 1.5(3) satisfy all those inequalities and are not isotropic, and
the continuum Gaussian (1.11) is $B_3$-invariant, coordinate-reflection
positive and not $O(3)$-invariant. An $O(3)$ proof for DGR accumulation points
must use additional analytic input (e.g. uniform-in-$\varepsilon$ control of
the quartic interaction/renormalization or orientational universality of the
lattice approximation).

### Proposition 1.7 (no sign restriction on degree-4 anisotropy from the nonnegative cone)

Let $h_4(n):=\sum_{j=1}^3n_j^4-\frac35$ on $S^2$. Then:

* $h_4( e_1)=\frac25>0$ and
  $h_4\!\left(\frac{1}{\sqrt3}(1,1,1)\right)=-\frac4{15}<0$;
* the cone of nonnegative $B_3$-invariant functions on $S^2$ contains functions
  $f$ with $\int_{S^2}h_4(n)f(n)\,d\sigma(n)>0$ and functions with
  $\int_{S^2}h_4(n)f(n)\,d\sigma(n)<0$;
* consequently, the pointwise sign condition $\kappa_4\le0$ (or its
  smeared Lebowitz form) does not select a sign for the degree-4 anisotropic
  harmonic channel; both signs are realized by nonnegative $B_3$-invariant
  profiles.

**Proof.** The values of $h_4$ at the axis and cube-diagonal directions are
computed directly. Take a smooth nonnegative $B_3$-invariant function supported
in small spherical caps around the six coordinate axes: its $h_4$ integral is
positive for sufficiently small caps because $h_4\ge 2/5-O(\delta^2)>0$ there.
Similarly, a $B_3$-invariant function supported near the eight cube diagonals
has negative $h_4$ integral because $h_4\le-4/15+O(\delta^2)<0$ there. The same
two profiles can be used as nonnegative source weights in (1.6) or as
nonnegative test densities in (1.8). $\square$

**Remark 1.7.1.** This proposition is an obstruction to sign-only arguments,
not a classification of possible DGR measures. It shows why knowing
$\kappa_4\le0$ pointwise cannot by itself force the vanishing of the first
anisotropic $B_3$ harmonic $h_4$ in momentum space; quantitative decay of the
anisotropic component is still needed.

---

## 2. Exact finite-dimensional and lattice witnesses

### 2.1 The prior positive-kurtosis Gaussian mixture is excluded from the DGR class

In prior `smy4920nh/m3` (N=4 finite torus, $s=4/5$, $m^2=1$) and
`smy4nezdq/m3` a Gaussian mixture was constructed with isotropic two-point
function but anisotropic fourth cumulant, as a witness that a finite number of
low-momentum Schwinger functions cannot decide $O(3)$. In the N=4 witness the
single-site connected fourth cumulant is
\[
  \kappa_4(\varphi_0,\varphi_0,\varphi_0,\varphi_0)
  =3\delta^2 D_{\mathrm{pos}}(0)^2,
  \qquad D_{\mathrm{pos}}(0)=-\frac{36}{5},\quad \delta=10^{-5},
\]
so
\[
  \kappa_4(\varphi_0,\varphi_0,\varphi_0,\varphi_0)
  =1.5552\times10^{-8}>0
  \tag{2.1}
\]
(prior `smy4920nh/m3`, Section 3; `smy4nezdq/m3`, Section 3). By Corollary
1.2, every DGR finite-volume measure (indeed every even ferromagnetic
$\Phi^4$ measure) has
$\kappa_4(\varphi_0,\varphi_0,\varphi_0,\varphi_0)\le0$. Hence the Gaussian
mixture violates the GHS/Lebowitz inequality already at one site. It is
therefore excluded from the DGR class for a second independent reason (in
addition to failing the quartic exponential bound), and cannot serve as a
DGR-compatible anisotropic counterexample. Any admissible DGR-compatible
anisotropic fourth-order signal must live in the negative-kurtosis cone
(1.3).

### 2.2 High-precision finite-dimensional check in the nonconvex regime

The hypothesis $W'\in\mathcal G$ of Theorem 1.1 allows the quadratic
coefficient of $W$ to be negative. As a numerical check in a two-site
double-well model
\[
  d\mu_{J,c,\lambda}(x,y)\propto
  e^{-\lambda(x^4+y^4)/4-c(x^2+y^2)/2+Jxy+h_1x+h_2y}\,dx\,dy,
  \qquad \lambda>0,\ c<0,\ J>0,\ h_1,h_2\ge0,
\]
deterministic Gauss--Legendre quadrature (independent of the random sampling;
$N=360$, range $L=12$, stable under refinement $N=240\to450$,
$L=10\to16$) gives, for example:
\[
\begin{array}{c|cc}
(\lambda,c,J) & \max_{i,j,k}u_3(i,j,k;h=(0.3,0.2)) & \max_{i,j,k,l}\kappa_4(i,j,k,l;h=0)\\ \hline
(1,-0.5,0.5)&-1.109585\times10^{-1}&-1.926400\times10^{-1}\\
(1,-1,1)&-8.695882\times10^{-1}&-2.385454\times10^{0}\\
(0.2,-0.3,0.4)&-1.621962\times10^{0}&-5.073746\times10^{0}\\
(1,-2,2)&-4.613662\times10^{0}&-2.623444\times10^{1}
\end{array}
\]
(see `verify.py` and `verify_output.txt` for all components). Thus GHS
($\kappa_3\le0$ at $h\ge0$) and zero-field pointwise $\kappa_4\le0$ are
satisfied in the double-well regime, consistent with Theorem 1.1 and Corollary
1.2. These finite-dimensional numbers are illustrations, not the proof of the
infinite-volume finite-torus statements.

### 2.3 Exact finite-torus $B_3$-anisotropic $M$-matrix Gaussian witness

Let $N=6$, $s=4/5$, $m^2=1$. On $(\mathbb Z/6\mathbb Z)^3$ set
$M=\sum_{j=1}^3L_s^{(j)}+I$, whose Fourier symbol is
\[
  \widehat M(k)=1+\sum_{j=1}^3\lambda_{4/5}(k_j),
  \qquad
  \lambda_s(k)=(2-2\cos(2\pi k/6))^s .
\]
The computed matrix $M$ has off-diagonal entries in
$[-0.739943,\,1.98\times10^{-16}]$ and row sum $1$, so it is an $M$-matrix;
the covariance $C=M^{-1}$ has all entries positive
($\min C=0.141234$, $C(0)=41.665075$). Hence the Gaussian measure with
covariance $C$ satisfies FKG, GKS, GHS and Lebowitz with equality. It is not
rotationally isotropic: the two integer modes $k=(3,0,0)$ and $k'=(2,2,1)$
have equal Euclidean norm ($|k|^2=|k'|^2=9$) and are not related by $B_3$, but
\[
  \widehat M(3,0,0)=4.031433,\qquad
  \widehat M(2,2,1)=6.816449,
\]
\[
  \widehat C(3,0,0)=0.248051,\qquad
  \widehat C(2,2,1)=0.146704 .
\]
This is the finite-torus incarnation of the continuum witness of Theorem 1.5.

### 2.4 Sign bookkeeping against the DGR lattice anisotropy

Prior `smy4nezdq/m8` gives the lattice symbol expansion
\[
  q_\varepsilon(k)^{2s}
  =|p|^{2s}
   -\frac{s\varepsilon^2}{12}|p|^{2s+2}
      \Bigl(\frac35+h_4(\hat p)\Bigr)
   +O(\varepsilon^4|p|^{2s+4}),
  \qquad p=k,
\]
so the free DGR covariance
$C_\varepsilon(k)=(q_\varepsilon(k)^{2s}+m^2)^{-1}$ has leading anisotropic
correction
\[
  C_\varepsilon(k)
  =C_\varepsilon^{\mathrm{iso}}(k)
   +\frac{s\varepsilon^2}{12}
     \frac{|p|^{2s+2}}{(|p|^{2s}+m^2)^2}
     \Bigl(\frac35+h_4(\hat p)\Bigr)
   +O(\varepsilon^4),
  \tag{2.2}
\]
a positive coefficient in front of $h_4$. The free Gaussian has
$\kappa_4=0$, saturating (1.3). In the convex reference region
$m^2-r_{\varepsilon,M}>0$, the free covariance is entrywise nonnegative
(its precision is an $M$-matrix). At first order in $\lambda$, the connected
four-point cumulant is
\[
  \kappa_4(\varphi_{x_1},\ldots,\varphi_{x_4})
  =-\lambda\,c_\varepsilon\sum_z
     C(x_1-z)C(x_2-z)C(x_3-z)C(x_4-z)+O(\lambda^2)
\]
for a positive constant $c_\varepsilon$ (fixed by the $2\varepsilon^3$
normalization), which is pointwise $\le0$ because $C\ge0$, and whose Fourier
symbol is a negative multiple of $\prod_{i=1}^4\widehat C(k_i)$ at
$k_1+\cdots+k_4=0$. Thus the sign in (2.2) and the Lebowitz sign (1.3) are
consistent; the sign of the $h_4$ channel of the four-point cumulant depends
on the chosen external momenta and is not fixed by (1.3).

---

## 3. What is proved, what is not, and open directions

### 3.1 Exact statements proved here

* GHS holds for every DGR finite-volume measure for all $r_{\varepsilon,M}\in\mathbb R$,
  including the nonconvex one-loop region $m^2-r<0$ (Theorem 1.1).
* Pointwise $\kappa_4\le0$, the Lebowitz inequality and $g_R\ge0$ hold for
  every finite torus (Corollary 1.2--1.3) and pass to every continuum
  accumulation point on nonnegative test functions (Theorem 1.4).
* The positive single-site fourth cumulant of the prior finite-jet Gaussian
  mixture excludes it from the DGR class (Section 2.1).
* FKG/GKS/GHS/Lebowitz plus $B_3$ and coordinate-hyperplane reflection
  positivity do not imply $O(3)$: the Gaussian family (1.11) is an exact
  ferromagnetic witness with equality in GHS/Lebowitz (Theorem 1.5).
* The pointwise negative four-point cone does not constrain the sign of the
  degree-4 anisotropy (Proposition 1.7).

### 3.2 What is **not** proved

* No statement about $O(3)$ invariance of DGR accumulation points is proved;
  indeed Theorem 1.5 shows one-sided correlation inequalities cannot suffice.
  The known gap remains the uniform control of anisotropic couplings /
  orientational universality.
* No clustering, uniqueness or mass gap of DGR accumulation points is proved.
  GHS is available in the nonconvex regime, but it is one-sided: it is
  compatible with the free fractional Gaussian (which has $\kappa_4=0$, no
  mass gap for $0<s<1$ by `smy45encj/m1`, and satisfies FKG/GKS) and with
  double-well mixtures ($\kappa_4<0$), and it does not control the constant
  mode. The zero-mode inequality and Wiener-lemma obstruction of prior
  `smy4nezdq/m2` remain the relevant clustering criteria, and the missing
  uniform-in-$\varepsilon$ mass and variance bounds are unchanged.
* The Gaussian witness (1.11) fails the DGR quartic exponential bound, so it
  is not a DGR accumulation point and does not contradict non-Gaussianity or
  any DGR theorem.

### 3.3 Conditional/next steps suggested by the inequalities

If one could establish a uniform-in-$\varepsilon$ lower bound on the
anisotropic profile in the negative-kurtosis cone (1.3) at some fixed
nonnegative test function, the Lebowitz inequality would not be violated;
conversely, the inequality forbids only positive-kurtosis mechanisms. Thus
any proof of $O(3)$ must combine (1.3) with a quantitative estimate on the
$h_4$ channel; this matches the remaining gap identified in prior
`smy4nezdq/m3,m8`.

---

## 4. Verification

All symbolic and numerical checks are in deterministic `verify.py`; the
saved output is `verify_output.txt`. It verifies:

* the class-$\mathcal G$ identity $W'''(u)=12\lambda\varepsilon^3 u\ge0$ on
  $u\ge0$;
* $h_4$ values and harmonicity, and the sign reversal of the $h_4$ projection
  for axis- versus diagonal-localized nonnegative $B_3$ profiles;
* the exact prior Gaussian-mixture fourth cumulant $1.5552\times10^{-8}>0$;
* deterministic quadrature checks of GHS and zero-field Lebowitz inequalities
  in two-site double-well models with $c<0$, including quadrature convergence;
* the $N=6$, $s=4/5$ finite-torus $M$-matrix anisotropy values and positivity
  of $M^{-1}$;
* positivity of the 1D Stieltjes/KL density on sample slices used in Theorem
  1.5.

No random sampling or floating-point fitting is used.
