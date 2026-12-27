# Exact logarithmic resolvent asymptotics of the critical fractional Coulomb operator at $\alpha=1$

## Scope, status and main results

This report settles the first of the four remaining open points stated in Section 7 of the
follow-up report `swarm_smy530777_m5` (member `m5` of swarm `smy530777`), namely the
matching upper bound and the exact coefficient for the threshold logarithmic resolvent form
of the critical fractional Coulomb operator at $\alpha=1$:

> "Matching upper bound and exact coefficient for the resolvent form. The lower bound (5.4)
> shows at least logarithmic divergence. Whether
> $\langle\varphi,(H_c+\varepsilon)^{-1}\varphi\rangle\asymp\log(1/\varepsilon)$,
> and whether the exact coefficient is proportional to $|A_\varphi|^2$, require a full
> threshold analysis of the weighted Dirichlet form in logarithmic coordinates."

For $d\ge2$, $\kappa>0$, define (as in the archived volume `smy3ieoz7/m8` and in
`swarm_smy530777_m5`)
$$
T_1:=(-\Delta)^{1/2},\qquad
\mathsf A_{d,1}:=\frac{\Gamma\!\left(\frac{d+1}{2}\right)}{\pi^{(d+1)/2}},\qquad
\sigma_{d-1}:=\frac{2\pi^{d/2}}{\Gamma(d/2)},
$$
$$
\mathsf C_{d,1}:=\frac{2\Gamma\!\left(\frac{d+1}{4}\right)^2}{\Gamma\!\left(\frac{d-1}{4}\right)^2},
\qquad
\lambda_c(\kappa):=\kappa\,\mathsf C_{d,1},\qquad
H_c:=\kappa T_1-\frac{\lambda_c(\kappa)}{|x|},
$$
where $H_c$ is the Friedrichs operator associated with the closed critical quadratic form
$q_c$ on $\mathbb R^d\setminus\{0\}$. Put
$$
\beta_0:=\frac{d-1}{2},\qquad
f(x):=|x|^{-\beta_0}=|x|^{-(d-1)/2},
$$
and (following `swarm_smy530777_m5`)
$$
K_d:=\frac{\kappa\mathsf A_{d,1}}{2}\,\sigma_{d-1},\qquad
\Phi_d(w):=e^{(d+1)w/2}\int_{\mathbb S^{d-1}}|e^w e_1-\eta|^{-d-1}\,d\sigma(\eta),
\qquad
\mathfrak I_d:=\int_{-\infty}^{\infty}w^2\Phi_d(w)\,dw .
$$
The constant $\mathfrak I_d$ is finite (Lemma 7 of `swarm_smy530777_m5`; for $d=3$,
$\Phi_3(w)=\pi/\sinh^2 w$ and $\mathfrak I_3=\pi^3/3$).

For a test function $\varphi\in C_c^\infty(\mathbb R^d)$ define
$$
A_\varphi:=\int_{\mathbb R^d}\overline{\varphi(x)}\,f(x)\,dx
=\int_{\mathbb R^d}\overline{\varphi(x)}\,|x|^{-(d-1)/2}\,dx .
$$

**Main Theorem (exact leading logarithmic asymptotic).**
Let $d\ge2$ and $\kappa>0$. For every $\varphi\in C_c^\infty(\mathbb R^d)$,
$$
\left\langle\varphi,(H_c+\varepsilon)^{-1}\varphi\right\rangle
=
\frac{|A_\varphi|^2}{K_d\,\mathfrak I_d}\,\log\frac1\varepsilon
+O_{\varphi,d,\kappa}\!\left(\sqrt{\log\frac1\varepsilon}\right)
\qquad (\varepsilon\downarrow0).
\tag{0.1}
$$
In particular,
$$
\lim_{\varepsilon\downarrow0}
\frac{\left\langle\varphi,(H_c+\varepsilon)^{-1}\varphi\right\rangle}
{\log(1/\varepsilon)}
=
\frac{|A_\varphi|^2}{K_d\,\mathfrak I_d}
=
\frac{2\,|A_\varphi|^2}
{\kappa\,\mathsf A_{d,1}\,\sigma_{d-1}\,\mathfrak I_d}.
\tag{0.2}
$$
For real $\varphi$ one has $A_\varphi=\int_{\mathbb R^d}\varphi(x)f(x)\,dx$; for general
complex $\varphi$ the leading coefficient is $|\int\overline\varphi f|^2/(K_d\mathfrak I_d)$.

Thus the coefficient is indeed exactly proportional to $|A_\varphi|^2$, and the exact
constant is $K_d\mathfrak I_d$ (this sharpens the archived lower bound (5.4) of
`swarm_smy530777_m5`, whose coefficient is
$A_\varphi^2/[8(4K_d\mathfrak I_d+\sigma_{d-1})]$; see Corollary 7.2 below).

We also prove a new **angular-sector Hardy gap** which is the key input for passing from
radial test functions to all $\varphi\in C_c^\infty(\mathbb R^d)$ and which is of
independent interest:

**Theorem (angular-sector gap).**
Let $d\ge2$, $l\ge1$, and let $\mathcal H_l$ be the space of functions of the form
$u(x)=|x|^{-\beta_0}G(\log|x|)\,Y_l(x/|x|)$ with $Y_l$ a real spherical harmonic of degree
$l$. Then there exists a constant $\mu_l>0$, bounded below by a constant
$\mu_*>0$ independent of $l\ge1$, such that
$$
\kappa\langle u,T_1u\rangle-\lambda_c(\kappa)\int_{\mathbb R^d}\frac{|u(x)|^2}{|x|}\,dx
\;\ge\;\mu_l\int_{\mathbb R^d}\frac{|u(x)|^2}{|x|}\,dx
\qquad (u\in\mathcal H_l),
\tag{0.3}
$$
and consequently, for every $u$ in the orthogonal complement of the radial functions,
$$
q_c[u]\;\ge\;\mu_*\int_{\mathbb R^d}\frac{|u(x)|^2}{|x|}\,dx .
\tag{0.4}
$$
Equivalently, $\kappa\langle u,T_1u\rangle\ge(\lambda_c(\kappa)+\mu_*)
\int|u|^2/|x|$ on the nonradial sector; the sharp fractional Hardy constant
$\mathsf C_{d,1}$ is therefore not approached on nonradial angular sectors.

**What is not claimed here.** We do not prove a pointwise off-diagonal asymptotic of the
resolvent kernel, do not classify all homogeneous distributional solutions with angular
dependence, and do not address absolute continuity of $H_c$ on $(0,\infty)$; these remain
open (items 2--4 of Section 7 of `swarm_smy530777_m5`). We also do not claim the sharp
$O(1)$ remainder in (0.1) (our proof gives $O(\sqrt{\log(1/\varepsilon)})$, while the
numerical experiments are consistent with an $O(1)$ remainder).

The proof is self-contained modulo the archived inputs recalled in Section 1 and standard
classical facts listed in `sources.md` (Bessel functions, Funk--Hecke positivity and
spectral theory of compact operators). No priority claim is made.

---

## 1. Archived inputs and notation

We use the following results from `swarm_smy530777_m5` (which in turn uses the archived
volume Part V of `smy3ieoz7/m8`), fixing the same normalization.

### 1.1 The critical form and its ground-state representation

For $u\in C_c^\infty(\mathbb R^d\setminus\{0\})$, with $g:=u/f$ and
$f(x)=|x|^{-(d-1)/2}$, one has the fractional ground-state identity
$$
q_c[u]
:=\kappa\langle u,T_1u\rangle-\lambda_c(\kappa)\int_{\mathbb R^d}\frac{|u(x)|^2}{|x|}\,dx
=\frac{\kappa\mathsf A_{d,1}}{2}
\iint_{\mathbb R^d\times\mathbb R^d}
|g(x)-g(y)|^2 f(x)f(y)|x-y|^{-d-1}\,dx\,dy .
\tag{1.1}
$$
This is Lemma 4 of `swarm_smy530777_m5`. The closure of $q_c$ defines a nonnegative closed
form and hence a self-adjoint operator $H_c\ge0$ with
$\sigma(H_c)=[0,\infty)$; $0$ is not an eigenvalue, but $f$ is a zero-energy resonance
($(\kappa T_1-\lambda_c/|x|)f=0$ in $\mathcal S'$), Theorems 1--2 and Corollary 1 of
`swarm_smy530777_m5`.

We write $D(q_c)$ for the closure domain of $q_c$ on $L^2(\mathbb R^d)$; by construction
$D(q_c)$ is the closure of $C_c^\infty(\mathbb R^d\setminus\{0\})$ in the norm
$\bigl(q_c[u]+\|u\|_{L^2}^2\bigr)^{1/2}$.

### 1.2 Radial reduction and the constant $\mathfrak I_d$

For a radial function $u(x)=f(x)G(\log|x|)$ with $G\in C_c^\infty(\mathbb R)$ one has
(compare Lemmas 4 and 6 of `swarm_smy530777_m5`)
$$
\|u\|_{L^2(\mathbb R^d)}^2=\sigma_{d-1}\int_{\mathbb R}|G(u)|^2e^u\,du,
\tag{1.2}
$$
$$
q_c[u]=E(G):=K_d\int_{\mathbb R}\int_{\mathbb R}
\bigl(G(u)-G(v)\bigr)^2\Phi_d(u-v)\,du\,dv .
\tag{1.3}
$$
The archived Lemma 7 gives, for a finite constant $C_d$,
$$
0<\Phi_d(w)\le C_d
\begin{cases}
w^{-2},&0<|w|\le1,\\
e^{-(d+1)|w|/2},&|w|\ge1,
\end{cases}
\qquad w\ne0,
\tag{1.4}
$$
and $\mathfrak I_d=\int_{\mathbb R}w^2\Phi_d(w)\,dw<\infty$. For $d=3$,
$\Phi_3(w)=\pi/\sinh^2 w$ and $\mathfrak I_3=\pi^3/3$ (last formula Lemma 7 of
`swarm_smy530777_m5`).

### 1.3 Variational formula and dilation covariance

For every $\varphi\in C_c^\infty(\mathbb R^d)$,
$$
\left\langle\varphi,(H_c+\varepsilon)^{-1}\varphi\right\rangle
=\sup_{v\in D(q_c)}
\Bigl(2\operatorname{Re}\langle\varphi,v\rangle_{L^2}
-q_c[v]-\varepsilon\|v\|_{L^2}^2\Bigr)
\qquad (\varepsilon>0),
\tag{1.5}
$$
which is (5.17) of `swarm_smy530777_m5` (proved there by completing the square; it is the
standard resolvent variational identity for a nonnegative self-adjoint operator).
Moreover, with $(U_t\psi)(x)=t^{d/2}\psi(tx)$,
$$
U_t^{-1}T_1U_t=t\,T_1,\qquad U_t^{-1}|x|^{-1}U_t=t\,|x|^{-1},
\qquad U_t^{-1}H_cU_t=t\,H_c .
\tag{1.6}
$$
We shall also use that multiplying $q_c$ by constants does not change: if $u$ is admissible
and $c\in\mathbb C$, then $q_c[f^{-1}u+c]=q_c[f^{-1}u]$; in the radial variable this is
translation invariance $E(G(\cdot-s))=E(G)$, see also the proof of Lemma 3.1.

---

## 2. The one-dimensional radial form and its Fourier symbol

Throughout this section we use the non-unitary Fourier transform on $\mathbb R$
$$
\widehat G(\xi)=\int_{\mathbb R}e^{-i\xi u}G(u)\,du,
\qquad
\int_{\mathbb R}|G(u)|^2du=\frac1{2\pi}\int_{\mathbb R}|\widehat G(\xi)|^2d\xi .
$$
Define
$$
m_d(\xi):=\int_{\mathbb R}|e^{i\xi w}-1|^2\Phi_d(w)\,dw
=2\int_{\mathbb R}\bigl(1-\cos(\xi w)\bigr)\Phi_d(w)\,dw
=4\int_0^\infty\bigl(1-\cos(\xi w)\bigr)\Phi_d(w)\,dw,\qquad
\xi\in\mathbb R .
\tag{2.1}
$$
Recall $\mathfrak I_d=\int_{\mathbb R}w^2\Phi_d(w)dw$.

### Lemma 2.1 (bounds on $\Phi_d$ and on $m_d$)

Let $d\ge2$. There are finite positive constants $c_d,c_d',C_d'$ (depending only on $d$) such that:

1. For $0<w\le1$, $\Phi_d(w)\ge c_d\,w^{-2}$.
2. For every $\xi\in\mathbb R$,
   $$
   0\le m_d(\xi)\le \mathfrak I_d\,\xi^2,\qquad m_d(0)=0,
   \tag{2.2}
   $$
   and
   $$
   m_d(\xi)\ge c_d'\min\{\xi^2,|\xi|\}\qquad(\xi\in\mathbb R).
   \tag{2.3}
   $$
3. As $\xi\to0$,
   $$
   m_d(\xi)=\mathfrak I_d\,\xi^2+O(\xi^4),
   \tag{2.4}
   $$
   and
   $$
   \sup_{\xi\ne0}\frac{|\mathfrak I_d\,\xi^2-m_d(\xi)|}{|\xi|^3}<\infty .
   \tag{2.5}
   $$
4. For every $G\in C_c^\infty(\mathbb R)$,
   $$
   E(G)=\frac{K_d}{2\pi}\int_{\mathbb R}m_d(\xi)\,|\widehat G(\xi)|^2\,d\xi ,
   \tag{2.6}
   $$
   and
   $$
   E(G)\le K_d\,\mathfrak I_d\int_{\mathbb R}|G'(u)|^2du .
   \tag{2.7}
   $$

#### Proof

The upper bound (1.4) is archived. For the lower bound in item 1, write
$t=e^w$ and use spherical coordinates centred at $e_1$:
$$
J_d(e^w,1):=\int_{\mathbb S^{d-1}}|e^w e_1-\eta|^{-d-1}\,d\sigma(\eta)
=c_d^{(0)}\int_0^\pi
\bigl((e^w-1)^2+2e^w(1-\cos\theta)\bigr)^{-(d+1)/2}
(\sin\theta)^{d-2}\,d\theta .
$$
For $0<w\le1$ and $0\le\theta\le\pi/2$ one has
$(e^w-1)^2+2e^w(1-\cos\theta)\le C(w^2+\theta^2)$, hence, restricting to
$0\le\theta\le w$,
$$
J_d(e^w,1)\ge c\int_0^w w^{-(d+1)}\theta^{d-2}\,d\theta
=c'\,w^{-2}.
$$
Since $e^{(d+1)w/2}\ge1$ for $w>0$, item 1 follows.

For item 2, $2(1-\cos(\xi w))\le(\xi w)^2$ gives $m_d(\xi)\le\mathfrak I_d\xi^2$.
The function $m_d$ is continuous, even, nonnegative, and vanishes only at $\xi=0$ (because
$\Phi_d>0$ a.e.). First use the Taylor formula
$1-\cos t=\frac{t^2}{2}-\frac{t^4}{24}+O(t^6)$: the bound (1.4) ensures
$\int_{\mathbb R}w^6\Phi_d(w)\,dw<\infty$, so integrating the remainder gives (2.4),
$m_d(\xi)=\mathfrak I_d\xi^2+O(\xi^4)$ as $\xi\to0$.
Hence there is $\delta\in(0,1)$ such that $m_d(\xi)\ge\frac12\mathfrak I_d\xi^2$ for
$|\xi|\le\delta$. On the compact annulus $\delta\le|\xi|\le1$, continuity and strict
positivity give $m_d(\xi)\ge c_1$, hence
$m_d(\xi)\ge c_1\ge c_1\xi^2$ there. Thus $m_d(\xi)\ge c\xi^2$ for $|\xi|\le1$.

For $|\xi|\ge1$: if $1\le|\xi|\le2\pi$, positivity and continuity on the compact set
$\{1\le|\xi|\le2\pi\}$ gives $m_d(\xi)\ge c_2>0$, and since $|\xi|\le2\pi$,
$m_d(\xi)\ge c_2\ge (c_2/(2\pi))|\xi|$. If $|\xi|\ge2\pi$, integrate over
$w\in[\frac{2\pi}{3|\xi|},\frac{4\pi}{3|\xi|}]$ (an interval of length
$\asymp|\xi|^{-1}$, contained in $(0,\frac23]$). There
$|\xi w|\in[\frac{2\pi}{3},\frac{4\pi}{3}]$, so
$1-\cos(\xi w)\ge\frac32$; by item 1 and the evenness of $\Phi_d$,
$\Phi_d(w)\ge c_d w^{-2}\ge c_d'|\xi|^2$. Integrating the nonnegative integrand
$4(1-\cos(\xi w))\Phi_d(w)$ over this interval gives $m_d(\xi)\ge c''|\xi|$.
This proves (2.3).

The bound (2.5) follows from (2.2), (2.4), and the trivial estimate
$|\mathfrak I_d\xi^2-m_d(\xi)|\le\mathfrak I_d\xi^2$: for $|\xi|\ge1$ the quotient is at
most $\mathfrak I_d/|\xi|\le\mathfrak I_d$; for $0<|\xi|\le1$ it is $O(|\xi|)$ by (2.4);
on the compact annulus $\{1/2\le|\xi|\le2\}$ it is continuous and bounded.

Item 4 follows from the same Plancherel calculation as in the proof of Lemma 6 of
`swarm_smy530777_m5`:
$$
\begin{aligned}
\int_{\mathbb R}\int_{\mathbb R}\bigl(G(u)-G(v)\bigr)^2\Phi_d(u-v)\,du\,dv
&=\int_{\mathbb R}\Phi_d(w)\int_{\mathbb R}|G(v+w)-G(v)|^2\,dv\,dw\\
&=\frac1{2\pi}\int_{\mathbb R}|\widehat G(\xi)|^2
\left(\int_{\mathbb R}|e^{i\xi w}-1|^2\Phi_d(w)\,dw\right)d\xi
=\frac1{2\pi}\int m_d(\xi)|\widehat G(\xi)|^2\,d\xi .
\end{aligned}
$$
Multiplying by $K_d$ gives (2.6), and (2.7) follows from (2.2) and
$\int\xi^2|\widehat G|^2\,d\xi=2\pi\int|G'|^2$. $\square$

In particular, if $a:=K_d\mathfrak I_d$, then on the radial sector the quadratic form is
bounded above by the local form
$$
E_{\mathrm{loc}}(G):=a\int_{\mathbb R}|G'(u)|^2\,du .
\tag{2.8}
$$
This recovers Lemma 8 of `swarm_smy530777_m5` from (2.2).

---

## 3. Angular-sector gap

Let $\{Y_{lm}\}$ be a real orthonormal basis of spherical harmonics on
$\mathbb S^{d-1}$; the degree-$l$ harmonics satisfy
$\int_{\mathbb S^{d-1}}Y_{lm}Y_{lm'}\,d\sigma=\delta_{mm'}$ and
$\int_{\mathbb S^{d-1}}Y_{lm}\,d\sigma=0$ for $l\ge1$.
For a function $u\in L^2(\mathbb R^d)$ write
$$
u(r\theta)=\sum_{l=0}^\infty\sum_{m=1}^{\ell_l}u_{lm}(r)Y_{lm}(\theta),
\qquad
\|u\|_{L^2}^2=\sum_{l,m}\int_0^\infty |u_{lm}(r)|^2 r^{d-1}dr .
\tag{3.1}
$$
The rotation invariance of $q_c$ implies that different spherical harmonic degrees and
orders are orthogonal for both the $L^2$ inner product and the form $q_c$:
$$
q_c[u]=\sum_{l,m}q_c[u_{lm}Y_{lm}],
\tag{3.2}
$$
at least for finite sums and then for all functions in the form domain by closure. This is
standard (the kernel in (1.1) is invariant under simultaneous rotations of $x,y$, and
Schur's lemma applies to the irreducible $SO(d)$-modules $\mathcal H_l$).

Put
$$
K_w(\theta,\eta):=e^{(d+1)w/2}|e^w\theta-\eta|^{-d-1},
\qquad \theta,\eta\in\mathbb S^{d-1},\ w>0.
\tag{3.3}
$$
Then by rotation invariance
$$
\int_{\mathbb S^{d-1}}K_w(\theta,\eta)\,d\sigma(\eta)=\Phi_d(w)
\qquad(\text{independent of }\theta).
\tag{3.4}
$$

### Lemma 3.1 (angular Dirichlet form)

Fix $l\ge0$ and a real normalized spherical harmonic $Y_l$ of degree $l$. For real
$G\in C_c^\infty(\mathbb R)$ set
$$
u_G(x):=|x|^{-\beta_0}G(\log|x|)\,Y_l(x/|x|).
$$
Then
$$
q_c[u_G]
=\kappa\mathsf A_{d,1}\int_0^\infty\!\!dw\int_{\mathbb R}\!\!dv
\int_{\mathbb S^{d-1}}\!\!\int_{\mathbb S^{d-1}}
\bigl|G(v+w)Y_l(\theta)-G(v)Y_l(\eta)\bigr|^2
K_w(\theta,\eta)\,d\sigma(\theta)d\sigma(\eta).
\tag{3.5}
$$
Moreover, defining
$$
b_l(w):=\int_{\mathbb S^{d-1}}\!\!\int_{\mathbb S^{d-1}}
Y_l(\theta)Y_l(\eta)K_w(\theta,\eta)\,d\sigma(\theta)d\sigma(\eta),
\tag{3.6}
$$
which depends only on $l$ (not on the choice of $Y_l$ in the degree-$l$ subspace), one has
$$
q_c[u_G]=\kappa\mathsf A_{d,1}\int_0^\infty\!\!dw\int_{\mathbb R}\!\!dv
\Bigl[\Phi_d(w)\bigl(|G(v+w)|^2+|G(v)|^2\bigr)
-2b_l(w)\operatorname{Re}\bigl(G(v+w)\overline{G(v)}\bigr)\Bigr],
\tag{3.7}
$$
and
$$
q_c[u_G]=\frac1{2\pi}\int_{\mathbb R} m_l(\xi)\,|\widehat G(\xi)|^2\,d\xi,
\tag{3.8}
$$
where
$$
m_l(\xi):=2\kappa\mathsf A_{d,1}\int_0^\infty\!\bigl(\Phi_d(w)-b_l(w)\bigr)\,dw
+\kappa\mathsf A_{d,1}\int_0^\infty b_l(w)\,|e^{i\xi w}-1|^2\,dw .
\tag{3.9}
$$

#### Proof

Start from (1.1) with $g(x)=G(\log|x|)Y_l(x/|x|)$. In logarithmic polar coordinates
$x=e^u\theta$, $y=e^v\eta$, one has
$$
f(x)f(y)\,dx\,dy
=e^{(d+1)(u+v)/2}\,du\,dv\,d\sigma(\theta)d\sigma(\eta),
$$
and for $u\ge v$ (putting $w=u-v\ge0$)
$$
|x-y|^{-d-1}e^{(d+1)(u+v)/2}=K_w(\theta,\eta).
$$
Using the symmetry under $(u,\theta)\leftrightarrow(v,\eta)$ of the double integral in
(1.1), integrate over $u\ge v$ and multiply by $2$; this cancels the factor $1/2$ in
(1.1) and gives (3.5). For a fixed $w$, integrate over $\eta$ in the first term: by
(3.4) and $\int|Y_l|^2d\sigma=1$,
$$
\int\!\!\int |Y_l(\theta)|^2K_w(\theta,\eta)\,d\sigma(\theta)d\sigma(\eta)
=\int_{\mathbb S^{d-1}}|Y_l(\theta)|^2\Phi_d(w)\,d\sigma(\theta)=\Phi_d(w),
$$
and similarly the second one. The cross term is $-2b_l(w)\operatorname{Re}(G(v+w)
\overline{G(v)})$. This gives (3.7). Replacing $G$ by $G(\cdot-s)$ (translation in
$u=\log r$) leaves the left side invariant: indeed, with $G_s(u)=G(u-s)$ one has
$u_{G_s}(x)=e^{\beta_0 s}u_G(e^s x)$ and the dilation covariance (1.6) gives
$q_c[u_G(e^s\,\cdot)]=e^{(1-d)s}q_c[u_G]$, so the factors cancel (equivalently, (3.7)
manifestly only involves differences in $u$). Thus the form $G\mapsto q_c[u_G]$ is
translation invariant. Rewriting
$$
\Phi_d(F_1^2+F_2^2)-2b_lF_1F_2
=(\Phi_d-b_l)(F_1^2+F_2^2)+b_l|F_1-F_2|^2
$$
(with $F_1=G(v+w), F_2=G(v)$) and using Plancherel for the second term gives (3.8)--(3.9).
More explicitly,
$$
\int_{\mathbb R}|G(v+w)|^2dv=\int|G|^2=\frac1{2\pi}\int|\widehat G|^2,
$$
and
$$
\int_{\mathbb R}|G(v+w)-G(v)|^2dv
=\frac1{2\pi}\int|\widehat G(\xi)|^2|e^{i\xi w}-1|^2d\xi .
$$
Interchanging integrals is justified by the nonnegativity established in Lemma 3.2 below
(and by $q_c[u_G]<\infty$ for $G\in C_c^\infty(\mathbb R)$). $\square$

### Lemma 3.2 (positivity of $b_l$ and uniform angular gap)

Let $d\ge2$ and $w>0$.

1. For every $l\ge0$, $b_l(w)>0$. For $l=0$ (constant spherical harmonic
   $Y_0=1/\sqrt{\sigma_{d-1}}$) one has $b_0(w)=\Phi_d(w)$.
2. For every $l\ge1$, $0<b_l(w)<\Phi_d(w)$.
3. There exists a constant $\rho_*\in(0,1)$ such that
   $$
   b_l(w)\le \rho_*\,\Phi_d(w)
   \qquad\text{for all }l\ge1,\quad 1\le w\le2.
   \tag{3.10}
   $$
4. Consequently
   $$
   \mu_l:=2\kappa\mathsf A_{d,1}\int_0^\infty\bigl(\Phi_d(w)-b_l(w)\bigr)\,dw
   \tag{3.11}
   $$
   is finite and strictly positive for every $l\ge1$, and
   $$
   \mu_l\ge\mu_*:=2\kappa\mathsf A_{d,1}(1-\rho_*)\int_1^2\Phi_d(w)\,dw>0
   \qquad(l\ge1).
   \tag{3.12}
   $$

#### Proof

**Positivity of $b_l$.** For $r=e^w>1$ and $\lambda=(d+1)/2$, subordination gives
$$
K_w(\theta,\eta)
=\frac{r^{(d+1)/2}}{\Gamma((d+1)/2)}
\int_0^\infty t^{(d+1)/2-1}e^{-t(r^2+1)}e^{2tr\,\theta\cdot\eta}\,dt .
\tag{3.13}
$$
By the classical Funk--Hecke formula, the integral operator on $L^2(\mathbb S^{d-1})$
with kernel $e^{s\theta\cdot\eta}$ acts on the degree-$l$ spherical harmonics as
multiplication by
$$
\Lambda_l(s)=(2\pi)^{d/2}s^{-(d-2)/2}I_{l+(d-2)/2}(s)>0
\qquad(s>0),
\tag{3.14}
$$
where $I_\nu$ is the modified Bessel function and $I_\nu(s)>0$ for $s>0$ (for $d=2$ the
factor $s^{-(d-2)/2}$ is $1$). Inserting (3.14) with $s=2tr$ into (3.13) and integrating
against $Y_l(\theta)Y_l(\eta)$ yields
$$
b_l(w)=\frac{r^{(d+1)/2}}{\Gamma((d+1)/2)}
\int_0^\infty t^{(d+1)/2-1}e^{-t(r^2+1)}\Lambda_l(2tr)\,dt>0,
\qquad l\ge0 .
\tag{3.15}
$$
For $l=0$, $b_0(w)=\Phi_d(w)$ by (3.4) and $Y_0=1/\sqrt{\sigma_{d-1}}$:
$b_0=\sigma_{d-1}^{-1}\int\int K_w=\int K_w d\eta=\Phi_d$.

**Strict inequality and uniform gap.** For fixed $w>0$, the operator $T_w$ on
$L^2(\mathbb S^{d-1})$ with continuous strictly positive kernel $K_w(\theta,\eta)$ is
compact, self-adjoint and positivity improving. The constant function $\mathbf 1$ is an
eigenfunction with eigenvalue $\Phi_d(w)>0$ by (3.4). By the Krein--Rutman theorem,
$\Phi_d(w)$ is the simple eigenvalue of maximal modulus, and the restriction
$T_w\restriction_{\mathbf 1^\perp}$ has operator norm
$\rho(w)<\Phi_d(w)$. For $l\ge1$ we have $Y_l\in\mathbf 1^\perp$, so
$|b_l(w)|\le\|T_w\restriction_{\mathbf 1^\perp}\|=\rho(w)<\Phi_d(w)$; with (3.15) this
gives $0<b_l(w)<\Phi_d(w)$.

The map $w\mapsto T_w$ is continuous in operator norm on the compact interval $[1,2]$
(the kernel depends smoothly on $w$ and $|e^w\theta-\eta|\ge e-1>0$). Hence
$w\mapsto\rho(w)/\Phi_d(w)$ is continuous and strictly smaller than $1$ on $[1,2]$;
let $\rho_*:=\max_{1\le w\le2}\rho(w)/\Phi_d(w)\in(0,1)$. Then
$b_l(w)\le\rho(w)\le\rho_*\Phi_d(w)$ for $l\ge1$ and $1\le w\le2$, which is (3.10).

**Finiteness.** Choose a nonzero real $G\in C_c^\infty(\mathbb R)$. Then
$u_G\in C_c^\infty(\mathbb R^d\setminus\{0\})$, so $E_l(G):=q_c[u_G]<\infty$ by
(1.1). By (3.15) and $b_l\ge0$, the right-hand side of (3.7) (after rewriting as in the
proof of Lemma 3.1) has nonnegative integrands:
$$
E_l(G)=\kappa\mathsf A_{d,1}\int_0^\infty\!\!dw\int_{\mathbb R}\!\!dv
\Bigl[(\Phi_d-b_l)\bigl(|G(v+w)|^2+|G(v)|^2\bigr)
+b_l|G(v+w)-G(v)|^2\Bigr].
$$
Integrating in $v$, the first term contributes
$2\kappa\mathsf A_{d,1}\|G\|_{L^2}^2\,(\Phi_d(w)-b_l(w))$. Hence
$$
2\kappa\mathsf A_{d,1}\|G\|_2^2\int_0^\infty(\Phi_d(w)-b_l(w))\,dw\le E_l(G)<\infty ,
$$
proving finiteness of the integral in (3.11). On $[1,2]$,
$\Phi_d-b_l\ge(1-\rho_*)\Phi_d>0$, so the integral is at least
$(1-\rho_*)\int_1^2\Phi_d\,dw>0$; this proves (3.12) and $\mu_l>0$. $\square$

### Corollary 3.3 (angular Hardy gap)

Let $d\ge2$. For every $l\ge1$ and every $G\in C_c^\infty(\mathbb R)$,
$$
q_c[u_G]\ge \mu_l\int_{\mathbb R}|G(u)|^2\,du
=\mu_l\int_{\mathbb R^d}\frac{|u_G(x)|^2}{|x|}\,dx .
\tag{3.16}
$$
More generally, for every $u$ in the form domain whose spherical harmonic expansion has
no $l=0$ component,
$$
q_c[u]\ \ge\ \mu_*\int_{\mathbb R^d}\frac{|u(x)|^2}{|x|}\,dx,
\qquad
\mu_*=\inf_{l\ge1}\mu_l>0.
\tag{3.17}
$$
Equivalently,
$$
\kappa\langle u,T_1u\rangle
\ge\bigl(\lambda_c(\kappa)+\mu_*\bigr)
\int_{\mathbb R^d}\frac{|u(x)|^2}{|x|}\,dx .
\tag{3.18}
$$

#### Proof

Since $b_l\ge0$, formula (3.9) implies
$m_l(\xi)\ge m_l(0)=\mu_l$ for all $\xi\in\mathbb R$. Thus (3.8) gives, by Plancherel,
$$
q_c[u_G]=\frac1{2\pi}\int m_l(\xi)|\widehat G(\xi)|^2d\xi
\ge \mu_l\int|G|^2du .
$$
By (1.2) and $u_G=fG(\log|\cdot|)Y_l$ with $\int Y_l^2d\sigma=1$,
$$
\int_{\mathbb R^d}\frac{|u_G(x)|^2}{|x|}\,dx
=\int_{\mathbb R^d}\frac{f(x)^2|G(\log|x|)|^2Y_l^2}{|x|}\,dx
=\int_{\mathbb R}|G(u)|^2du .
$$
Indeed, $f^2r^{-1}dx=r^{-(d-1)}r^{-1}r^{d-1}dr\,d\sigma=r^{-1}dr\,d\sigma=du\,d\sigma$.
This proves (3.16) on the core; it extends to the closure by density of
$C_c^\infty(\mathbb R)$ in the form norm of the $l$-sector.

For a general function $u=fg$ with $g=\sum_{l\ge1}\sum_m G_{lm}(u)Y_{lm}(\theta)$ (no
$l=0$ component), orthogonality (3.2) and (3.16) give
$$
q_c[u]=\sum_{l\ge1,m}q_c[fG_{lm}Y_{lm}]
\ge\sum_{l\ge1,m}\mu_l\int|G_{lm}(u)|^2du
\ge\mu_*\sum_{l\ge1,m}\int|G_{lm}(u)|^2du .
$$
By Parseval on $\mathbb S^{d-1}$ and the computation above,
$\sum_{l,m}\int|G_{lm}|^2du=\int|u(x)|^2/|x|\,dx$. This proves (3.17), and (3.18)
follows from the definition (1.1) of $q_c$. $\square$

**Remark 3.4.** The proof gives the existence of a positive gap, which is all that is
needed below. A classical Mellin-symbol computation identifies the exact value
$\mu_l=\kappa(c_{d,l}(\beta_0)-\mathsf C_{d,1})$ with
$$
c_{d,l}(\beta)=2\,\frac{\Gamma\!\left(\frac{\beta+l+1}{2}\right)\Gamma\!\left(\frac{d-\beta+l}{2}\right)}
{\Gamma\!\left(\frac{\beta+l}{2}\right)\Gamma\!\left(\frac{d-\beta-1+l}{2}\right)},
$$
and in particular $\mu_l>0$ for $l\ge1$; we do not use this identification in the proof,
and numerical checks of the positivity of $b_l$ are included in `verify.py`.

---

## 4. The local Bessel model

Let $p\in C_c^\infty(\mathbb R)$ be real and vanish outside $[-M,M]$; put
$$
A:=\int_{\mathbb R}p(u)\,du,\qquad
a:=K_d\,\mathfrak I_d,\qquad
b:=b_\varepsilon:=\varepsilon\sigma_{d-1},
\qquad
T:=\log\frac1\varepsilon .
\tag{4.1}
$$
For $\varepsilon>0$ and $u\in\mathbb R$ set
$$
t_u:=2\sqrt{\frac{b}{a}}\,e^{u/2}.
\tag{4.2}
$$
We consider the local reference equation on $\mathbb R$:
$$
-aW''+b e^u W=p,
\qquad W(-\infty)\text{ finite},\quad W(+\infty)=0 .
\tag{4.3}
$$

### Lemma 4.1 (Bessel Green function)

Define
$$
W_\varepsilon(u):=\frac{2}{a}\int_{\mathbb R}
I_0\!\bigl(t_{\min(u,v)}\bigr)\,K_0\!\bigl(t_{\max(u,v)}\bigr)\,p(v)\,dv ,
\tag{4.4}
$$
where $I_0,K_0$ are the modified Bessel functions of order $0$. Then
$W_\varepsilon\in L^2(\mathbb R,e^u du)\cap H^1_{\mathrm{loc}}(\mathbb R)$,
$W_\varepsilon'\in L^2(\mathbb R)$, $W_\varepsilon''\in L^2(\mathbb R)$, and
$W_\varepsilon$ solves (4.3) in the sense of distributions (a.e.). Moreover it is the
unique solution of (4.3) in this class.

#### Proof

The homogeneous equation $-aW''+be^uW=0$ becomes, with $t=t_u$,
$$
\frac{d^2}{du^2}=\frac{t^2}{4}\frac{d^2}{dt^2}+\frac{t}{4}\frac{d}{dt}.
$$
Since $be^u=\frac a4t^2$ and $I_0,K_0$ solve the modified Bessel equation
$t^2y''+ty'-t^2y=0$, both $I_0(t_u)$ and $K_0(t_u)$ solve the homogeneous equation.
The function (4.4) is continuous in $u$; at $u=v$ its derivative has jump
$$
W'(v+)-W'(v-)
=-\frac{2}{a}\frac{t_v}{2}\bigl[I_0(t_v)K_1(t_v)+I_1(t_v)K_0(t_v)\bigr]
=-\frac1a ,
$$
where we used $I_0'=I_1$, $K_0'=-K_1$ and the Wronskian
$I_0(t)K_1(t)+I_1(t)K_0(t)=1/t$. This is exactly the jump produced by
$-aW''=\delta(\cdot-v)$; away from $u=v$ the equation is homogeneous. Hence (4.3) holds.

As $u\to-\infty$, $t_u\to0$, $I_0(t_u)\to1$ and $K_0(t_{\max})\to K_0(t_v)$ for
fixed $v$, so $W_\varepsilon$ tends to a finite constant. As $u\to+\infty$,
$W_\varepsilon(u)\le C\int|p(v)|K_0(t_u)dv$ and $K_0(t_u)\to0$ super-exponentially in
$e^{u/2}$. Uniqueness follows by testing the difference $Z$ of two solutions with $Z$
(or with a cutoff then letting the cutoff tend to $1$): integration by parts gives
$a\int|Z'|^2+b\int Z^2e^u=0$, hence $Z=0$. $\square$

### Lemma 4.2 (exact local resolvent value and uniform derivative bound)

With $W=W_\varepsilon$ as in (4.4), put
$$
F_{\mathrm{loc}}(\varepsilon):=\int_{\mathbb R}p(u)W_\varepsilon(u)\,du
=a\int_{\mathbb R}|W_\varepsilon'(u)|^2du+b\int_{\mathbb R}|W_\varepsilon(u)|^2e^u\,du .
\tag{4.5}
$$
Then:

1. With $A=\int p$ and $T=\log(1/\varepsilon)$,
   $$
   F_{\mathrm{loc}}(\varepsilon)
   =\frac{A^2}{a}\,T+C_{\mathrm{loc}}+O_A(e^{-T}T),
   \tag{4.6}
   $$
   where
   $$
   C_{\mathrm{loc}}
   :=-\frac1a\iint_{\mathbb R^2}p(u)p(v)\max(u,v)\,du\,dv
   -\frac{A^2}{a}\left(\log\frac{\sigma_{d-1}}a+2\gamma\right),
   \tag{4.7}
   $$
   and $\gamma$ is Euler's constant.
2. There is $C=C(p,d,\kappa)<\infty$ such that
   $$
   \|W_\varepsilon''\|_{L^2(\mathbb R)}\le C,\qquad
   \|W_\varepsilon''\|_{L^1(\mathbb R)}\le C
   \qquad (0<\varepsilon\le\varepsilon_0).
   \tag{4.8}
   $$

#### Proof

**Asymptotic (4.6).** For $u,v\in[-M,M]$ we have
$t_u,t_v\le \tau:=2\sqrt{b/a}\,e^{M/2}=O(\varepsilon^{1/2})$. Using the standard
expansions as $t\downarrow0$
$$
I_0(t)=1+O(t^2),\qquad
K_0(t)=-\log\frac t2-\gamma+O(t^2|\log t|),
$$
and $\log\frac{t_{\max}}2=\frac12\log\frac{\varepsilon\sigma_{d-1}}a+\frac{\max(u,v)}2
=-\frac T2+\frac12\log\frac{\sigma_{d-1}}a+\frac{\max(u,v)}2$, we obtain uniformly for
$u,v\in[-M,M]$
$$
\frac2a I_0(t_{\min})K_0(t_{\max})
=\frac{T}{a}-\frac{\max(u,v)}{a}
-\frac1a\log\frac{\sigma_{d-1}}a-\frac{2\gamma}{a}
+O(e^{-T}T).
$$
Multiplying by $p(u)p(v)$ and integrating gives (4.6). The integration by parts
$a\int|W'|^2+b\int W^2e^u=\int pW$ is valid because $W'(\pm\infty)=0$ and $W$ has
finite limits at $\pm\infty$; see the estimates below.

**Estimate (4.8).** From (4.3), $W''=(b/a)e^uW-p/a$. We use the elementary Bessel bounds
$$
0<I_0(t)\le C,\quad 0<K_0(t)\le C(1+|\log t|)\qquad(0<t\le1),
$$
$$
0<I_0(t)\le Ce^t,\quad 0<K_0(t)\le Ce^{-t}\qquad(t\ge1).
\tag{4.9}
$$
For $u\le M$ and $v\in[-M,M]$ one has $t_{\max}\le t_M:=\tau e^{M/2}\le1$ for
$\varepsilon$ small, hence $I_0(t_{\min})\le C$ and
$K_0(t_{\max})\le C(1+|\log\tau|+M)\le C'(1+T)$. Thus
$|W(u)|\le C(1+T)\|p\|_1$ for $u\le M$, and
$$
\int_{-\infty}^{M}\left|\frac ba e^uW(u)\right|^2du
\le C(1+T)^2\varepsilon^2e^{2M}\|p\|_1^2=O(1).
$$
For $u\ge M$ and $v\in[-M,M]$ one has $t_{\max}=t_u\ge t_v$, so
$I_0(t_{\min})\le C$, and therefore
$$
|W(u)|\le C\|p\|_1K_0(t_u).
$$
Using $be^u=\frac a4t_u^2$ and the change of variables $t=t_u$, $du=2\,dt/t$,
$$
\int_M^\infty\left|\frac ba e^uW(u)\right|^2du
\le C\|p\|_1^2\int_{t_M}^\infty t^4K_0(t)^2\,\frac{dt}{t}
=C\|p\|_1^2\int_{t_M}^\infty t^3K_0(t)^2\,dt\le C',
$$
because $t^3K_0(t)^2\sim t^3\log^2t$ near $0$ and decays like $t^3e^{-2t}$ at
infinity. Together with $\|p/a\|_2<\infty$ this proves the $L^2$ bound. The $L^1$ bound
follows from the same estimates (with $t^2K_0(t)\,dt/t= tK_0(t)\,dt$, integrable near
$0$ and at infinity). $\square$

---

## 5. The radial exact asymptotic

Let $\varphi\in C_c^\infty(\mathbb R^d)$ be radial: $\varphi(x)=\phi(|x|)$. Define
$$
p(u):=\sigma_{d-1}\,e^{(d+1)u/2}\phi(e^u),
\qquad
A:=\int_{\mathbb R}p(u)\,du=A_\varphi .
\tag{5.1}
$$
Then $p\in C_c^\infty(\mathbb R)$ and (1.2), (1.3) give, for $u_\varphi(x)=f(x)G(\log|x|)$,
$$
\|u_\varphi\|_{L^2}^2=\sigma_{d-1}\int_{\mathbb R}|G(u)|^2e^u\,du,
\qquad
q_c[u_\varphi]=E(G),
\qquad
\langle\varphi,u_\varphi\rangle=\int_{\mathbb R}p(u)G(u)\,du .
\tag{5.2}
$$
By (1.5),
$$
F_\varepsilon:= \left\langle\varphi,(H_c+\varepsilon)^{-1}\varphi\right\rangle
=\sup_{G\in D_0}\Bigl(2\int_{\mathbb R}pG\,du-E(G)-\varepsilon\sigma_{d-1}\int_{\mathbb R}G^2e^u\,du\Bigr),
\tag{5.3}
$$
where $D_0$ is the closure of $C_c^\infty(\mathbb R)$ in the norm
$\bigl(E(G)+\sigma_{d-1}\int G^2e^u\bigr)^{1/2}$ (the radial form domain).

### Lemma 5.1 (residual estimate)

Let $W=W_\varepsilon$ be the function (4.4), $a=K_d\mathfrak I_d$, and let
$W_\infty:=\lim_{u\to-\infty}W(u)$. Define $q_\varepsilon\in L^2(\mathbb R)$ by its
Fourier transform
$$
\widehat{q_\varepsilon}(\xi)
:=\bigl(a\xi^2-K_dm_d(\xi)\bigr)\widehat{W_\varepsilon-W_\infty}(\xi)
=K_d\Delta(\xi)\widehat{W_\varepsilon-W_\infty}(\xi),
\qquad
\Delta(\xi):=\mathfrak I_d\xi^2-m_d(\xi).
\tag{5.4}
$$
Then for all $H\in C_c^\infty(\mathbb R)$,
$$
\int_{\mathbb R}q_\varepsilon(u)H(u)\,du
=E_{\mathrm{loc}}(W_\varepsilon,H)-E(W_\varepsilon,H),
\tag{5.5}
$$
where $E_{\mathrm{loc}}(W,H):=a\int W'H'$, and there is $C=C(d,\kappa)<\infty$ with
$$
\|q_\varepsilon\|_{L^2}^2+\|Q_\varepsilon\|_{L^2}^2\le C\,\|W_\varepsilon''\|_{L^2}^2,
\qquad
\widehat{Q_\varepsilon}(\xi):=\frac{\widehat{q_\varepsilon}(\xi)}{i\xi}.
\tag{5.6}
$$
Moreover, the dual norm
$$
\|q_\varepsilon\|_{*,E}^2:=\sup_{H\in C_c^\infty(\mathbb R)}
\bigl(2\int q_\varepsilon H-E(H)\bigr)
\tag{5.7}
$$
satisfies
$$
\|q_\varepsilon\|_{*,E}\le C'\,\|W_\varepsilon''\|_{L^2}\le C'' .
\tag{5.8}
$$

#### Proof

Since $W_\varepsilon-W_\infty\in H^1(\mathbb R)$ and
$(W_\varepsilon-W_\infty)''=W_\varepsilon''$, Parseval gives
$\widehat{W_\varepsilon-W_\infty}(\xi)=-\xi^{-2}
\widehat{W_\varepsilon''}(\xi)$. Hence
$|\widehat{q_\varepsilon}(\xi)|=K_d|\Delta(\xi)|\,|\xi|^{-2}
|\widehat{W_\varepsilon''}(\xi)|$. By (2.2), $0\le\Delta(\xi)\le\mathfrak I_d\xi^2$, so
$\|q_\varepsilon\|_2\le K_d\mathfrak I_d\|W_\varepsilon''\|_2$. By (2.5),
$|\Delta(\xi)|\le C|\xi|^3$, so
$\|Q_\varepsilon\|_2^2=\frac1{2\pi}\int|\widehat{q_\varepsilon}|^2/\xi^2\,d\xi
\le C\|W_\varepsilon''\|_2^2$. This proves (5.6).

For $H\in C_c^\infty(\mathbb R)$ and $G=W_\varepsilon-W_\infty$, formula (2.6)
applied to $G$ and $H$ (extended from $C_c^\infty$ to $H^1$ by approximation as in
Lemma 2.1) gives
$$
E(W_\varepsilon,H)
=K_d\iint (W_\varepsilon(u)-W_\varepsilon(v))(H(u)-H(v))\Phi_d(u-v)\,du\,dv
=\frac{K_d}{2\pi}\int m_d(\xi)\widehat G(\xi)\overline{\widehat H(\xi)}\,d\xi .
$$
Similarly
$E_{\mathrm{loc}}(W_\varepsilon,H)
=\frac a{2\pi}\int\xi^2\widehat G(\xi)\overline{\widehat H(\xi)}\,d\xi$.
Their difference is
$\frac1{2\pi}\int\widehat{q_\varepsilon}\overline{\widehat H}\,d\xi
=\int q_\varepsilon H$, proving (5.5).

Finally, for a real even $m_d$, Plancherel and the definition of $E$ give
$$
\|q_\varepsilon\|_{*,E}^2
=\frac{1}{2\pi K_d}\int_{\mathbb R}\frac{|\widehat{q_\varepsilon}(\xi)|^2}{m_d(\xi)}\,d\xi .
$$
(Complete the square in $\widehat H$; the value at the maximizer is the displayed
integral.) Using (2.3): on $|\xi|\le1$, $1/m_d(\xi)\le c^{-1}|\xi|^{-2}$, and on
$|\xi|\ge1$, $1/m_d(\xi)\le c^{-1}\le c^{-1}|\xi|^{-1}$. Hence
$$
\|q_\varepsilon\|_{*,E}^2
\le C\int_{|\xi|\le1}\frac{|\widehat{q_\varepsilon}|^2}{\xi^2}\,d\xi
+C\int_{|\xi|\ge1}|\widehat{q_\varepsilon}|^2\,d\xi
\le C'(\|Q_\varepsilon\|_2^2+\|q_\varepsilon\|_2^2)\le C''.
$$
This proves (5.8) using Lemma 4.2(2). $\square$

### Theorem 5.2 (radial exact asymptotic)

Let $\varphi\in C_c^\infty(\mathbb R^d)$ be radial (or complex-valued radial). Then
$$
\left\langle\varphi,(H_c+\varepsilon)^{-1}\varphi\right\rangle
=
\frac{|A_\varphi|^2}{a}\,\log\frac1\varepsilon
+O_{\varphi,d,\kappa}\!\left(\sqrt{\log\frac1\varepsilon}\right),
\qquad a=K_d\mathfrak I_d .
\tag{5.9}
$$

#### Proof

It suffices to treat real $\varphi$; complex radial functions follow by applying the
result to real and imaginary parts. Let $T=\log(1/\varepsilon)$ and
$F_{\mathrm{loc}}=F_{\mathrm{loc}}(\varepsilon)$ be as in (4.5).

**Lower bound.** By (2.7), $E(G)\le E_{\mathrm{loc}}(G)$ for all $G\in D_0$
(approximate by $C_c^\infty$). In particular, for $G=W_\varepsilon$,
$E(W_\varepsilon)\le E_{\mathrm{loc}}(W_\varepsilon)$. Since
$W_\varepsilon\in D_0$ (it is a limit of $C_c^\infty$ functions obtained by cutting off
at $+\infty$ and adding a very gradual ramp to $0$ far to the left; both the weighted
$L^2$ tail and the energy of the ramp tend to $0$), we have from (5.3)
$$
F_\varepsilon
\ge 2\int pW_\varepsilon-E(W_\varepsilon)-b\int W_\varepsilon^2e^u
\ge 2\int pW_\varepsilon-E_{\mathrm{loc}}(W_\varepsilon)-b\int W_\varepsilon^2e^u
=F_{\mathrm{loc}}(\varepsilon),
\tag{5.10}
$$
using (4.5) and the fact that $W_\varepsilon$ solves (4.3), so
$\int pW_\varepsilon=E_{\mathrm{loc}}(W_\varepsilon)+b\int W_\varepsilon^2e^u$.

**Upper bound.** Let $H\in C_c^\infty(\mathbb R)$. By (4.3) and (5.5),
$$
\begin{aligned}
\int pH
&=E_{\mathrm{loc}}(W_\varepsilon,H)+b\int W_\varepsilon He^u \\
&=E(W_\varepsilon,H)+\int q_\varepsilon H+b\int W_\varepsilon He^u .
\end{aligned}
\tag{5.11}
$$
By Cauchy--Schwarz in the forms $E$ and $b\int(\cdot)^2e^u$,
$$
E(W_\varepsilon,H)+b\int W_\varepsilon He^u
\le\sqrt{E(W_\varepsilon)+b\int W_\varepsilon^2e^u}\,
\sqrt{E(H)+b\int H^2e^u}
\le\sqrt{F_{\mathrm{loc}}(\varepsilon)}\,
\sqrt{E(H)+b\int H^2e^u},
$$
where in the last step we used $E(W_\varepsilon)\le E_{\mathrm{loc}}(W_\varepsilon)$.
Moreover, by (5.8),
$$
\left|\int q_\varepsilon H\right|\le\|q_\varepsilon\|_{*,E}\sqrt{E(H)}
\le C''\sqrt{E(H)+b\int H^2e^u}.
$$
Therefore
$$
\int pH\le\bigl(\sqrt{F_{\mathrm{loc}}(\varepsilon)}+C''\bigr)
\sqrt{E(H)+b\int H^2e^u}.
$$
The core $C_c^\infty(\mathbb R)$ is dense in $D_0$ for the form norm by definition of
the closure, and $p\in L^2(e^{-u}du)$ is continuous in the weighted $L^2$ norm; hence
taking the supremum over $H\in C_c^\infty$ gives
$$
F_\varepsilon\le\bigl(\sqrt{F_{\mathrm{loc}}(\varepsilon)}+C''\bigr)^2
=F_{\mathrm{loc}}(\varepsilon)+2C''\sqrt{F_{\mathrm{loc}}(\varepsilon)}+C''^2 .
\tag{5.12}
$$
Combining (5.10), (5.12) and (4.6), using
$F_{\mathrm{loc}}(\varepsilon)=A^2T/a+O(1)$, gives
$$
F_\varepsilon=\frac{A^2}{a}T+O(\sqrt T),
$$
which is (5.9). $\square$

---

## 6. General test functions: proof of the main theorem

Recall that for $\varphi\in C_c^\infty(\mathbb R^d)$ we define its radial projection
$$
\overline{\varphi}(x):=\frac1{\sigma_{d-1}}\int_{\mathbb S^{d-1}}
\varphi(|x|\theta)\,d\sigma(\theta),
\qquad
\varphi_\perp:=\varphi-\overline{\varphi}.
\tag{6.1}
$$
Then $\overline{\varphi}$ is radial, $\varphi_\perp$ has zero spherical mean (so its
spherical harmonic expansion has only degrees $l\ge1$), and
$A_{\overline{\varphi}}=A_\varphi$.

Because $H_c$ is invariant under rotations, its resolvent commutes with all rotations;
hence it preserves the orthogonal decomposition into the radial subspace and its
orthogonal complement, and
$$
\left\langle\varphi,(H_c+\varepsilon)^{-1}\varphi\right\rangle
=
\left\langle\overline{\varphi},(H_c+\varepsilon)^{-1}\overline{\varphi}\right\rangle
+
\left\langle\varphi_\perp,(H_c+\varepsilon)^{-1}\varphi_\perp\right\rangle .
\tag{6.2}
$$

The first term is evaluated by Theorem 5.2:
$$
\left\langle\overline{\varphi},(H_c+\varepsilon)^{-1}\overline{\varphi}\right\rangle
=
\frac{|A_\varphi|^2}{a}\,\log\frac1\varepsilon+O(\sqrt T).
\tag{6.3}
$$

For the second term, expand
$\varphi_\perp(r\theta)=\sum_{l\ge1,m}\phi_{lm}(r)Y_{lm}(\theta)$ and set
$$
p_{lm}(u):=e^{(d+1)u/2}\phi_{lm}(e^u).
\tag{6.4}
$$
By (1.5) and the orthogonal decomposition, the contribution of the $(l,m)$ component is
the dual norm for the form $E_l$:
$$
\left\langle\phi_{lm}Y_{lm},(H_c+\varepsilon)^{-1}\phi_{lm}Y_{lm}\right\rangle
=\sup_{G\in D(E_l)}
\Bigl(2\int p_{lm}G\,du-E_l(G)-\varepsilon\int G^2e^u\,du\Bigr).
$$
Dropping the nonnegative weight term and using Corollary 3.3,
$E_l(G)\ge\mu_l\int|G|^2du\ge\mu_*\int|G|^2du$, gives
$$
\left\langle\phi_{lm}Y_{lm},(H_c+\varepsilon)^{-1}\phi_{lm}Y_{lm}\right\rangle
\le\sup_G\Bigl(2\int p_{lm}G\,du-\mu_*\int G^2du\Bigr)
=\frac1{\mu_*}\int_{\mathbb R}|p_{lm}(u)|^2du .
$$
Summing over $l\ge1,m$ and using Parseval on the sphere,
$$
\begin{aligned}
\left\langle\varphi_\perp,(H_c+\varepsilon)^{-1}\varphi_\perp\right\rangle
&\le\frac1{\mu_*}\sum_{l\ge1,m}\int_{\mathbb R}
e^{(d+1)u}\,|\phi_{lm}(e^u)|^2\,du \\
&=\frac1{\mu_*}\int_{\mathbb R}
e^{(d+1)u}\int_{\mathbb S^{d-1}}|\varphi_\perp(e^u\theta)|^2\,d\sigma(\theta)\,du \\
&=\frac1{\mu_*}\int_{\mathbb R^d}|\varphi_\perp(x)|^2\,|x|\,dx<\infty .
\end{aligned}
\tag{6.5}
$$
The last integral is finite because $\varphi_\perp$ is compactly supported and bounded.
Combining (6.2), (6.3) and (6.5) proves (0.1) and (0.2) for real $\varphi$. For complex
$\varphi$, decompose into real and imaginary parts:
$\langle\varphi,R_\varepsilon\varphi\rangle
=\langle\Re\varphi,R_\varepsilon\Re\varphi\rangle
+\langle\Im\varphi,R_\varepsilon\Im\varphi\rangle$, and
$A_{\Re\varphi}^2+A_{\Im\varphi}^2=|A_\varphi|^2$ with
$A_\varphi=\int\overline{\varphi}f$. $\square$

---

## 7. Corollaries and remarks

### Corollary 7.1 (explicit $d=3$ formula)

For $d=3$ and $\kappa>0$,
$$
\mathsf A_{3,1}=\frac1{\pi^2},\qquad
\sigma_2=4\pi,\qquad
K_3=\frac{2\kappa}{\pi},\qquad
\mathfrak I_3=\frac{\pi^3}{3},\qquad
K_3\mathfrak I_3=\frac{2\kappa\pi^2}{3},
$$
so for every $\varphi\in C_c^\infty(\mathbb R^3)$,
$$
\lim_{\varepsilon\downarrow0}
\frac{\left\langle\varphi,(H_c+\varepsilon)^{-1}\varphi\right\rangle}
{\log(1/\varepsilon)}
=
\frac{3}{2\kappa\pi^2}
\left|\int_{\mathbb R^3}\frac{\overline{\varphi(x)}}{|x|}\,dx\right|^2 .
\tag{7.1}
$$
In particular, for real radial $\varphi$,
$$
\left\langle\varphi,(H_c+\varepsilon)^{-1}\varphi\right\rangle
=
\frac{3}{2\kappa\pi^2}
\left(\int_{\mathbb R^3}\frac{\varphi(x)}{|x|}\,dx\right)^2
\log\frac1\varepsilon
+O(\sqrt{\log(1/\varepsilon)}).
$$

### Corollary 7.2 (comparison with the archived lower bound)

The archived lower bound (5.4) of `swarm_smy530777_m5` reads
$$
\left\langle\varphi,(H_c+\varepsilon)^{-1}\varphi\right\rangle
\ge
\frac{A_\varphi^2\log(1/\varepsilon)}
{8\bigl(4K_d\mathfrak I_d+\sigma_{d-1}\bigr)} .
$$
Its coefficient is smaller than the exact coefficient $A_\varphi^2/(K_d\mathfrak I_d)$
by the factor
$$
8\left(4+\frac{\sigma_{d-1}}{K_d\mathfrak I_d}\right)>32 .
$$
For $d=3$ one has $\sigma_2/(K_3\mathfrak I_3)=4\pi/(2\pi^2/3)=6/\pi$, so the
factor is $8(4+6/\pi)\approx47.28$.
Thus (0.1) gives the sharp leading constant and a matching upper bound.

### Corollary 7.3 (angular Hardy gap)

Corollary 3.3 gives a quantitative Hardy inequality on every nonradial spherical harmonic
sector. In particular, the critical Hardy constant $\mathsf C_{d,1}$ is isolated on the
radial sector: there is $\mu_*>0$ such that
$$
\kappa\langle u,T_1u\rangle\ge
\bigl(\lambda_c(\kappa)+\mu_*\bigr)\int_{\mathbb R^d}\frac{|u(x)|^2}{|x|}\,dx
$$
whenever $u$ is orthogonal to radial functions. This does not require the explicit value
of $\mu_l$; it is a direct consequence of the positivity and strict domination of the
angular eigenvalues $b_l(w)$.

### Remark 7.4 (remaining open points)

The following are not addressed in this report and remain open:
(i) a pointwise off-diagonal asymptotic expansion of the resolvent kernel as
$\varepsilon\downarrow0$; (ii) the $O(1)$ remainder in (0.1) (the proof gives
$O(\sqrt{\log(1/\varepsilon)})$, while numerical experiments show the remainder is
$O(1)$); (iii) uniqueness among all homogeneous distributional solutions with angular
dependence; (iv) absolute continuity of $H_c$ on $(0,\infty)$.

---

## 8. Numerical verification

`verify.py` is deterministic and uses only `numpy`, `scipy`, `sympy` and `mpmath`; its
saved output is `verification_output.txt` and ends with `ALL CHECKS PASSED`. It checks:

1. the constants $\mathsf A_{d,1}$, $\sigma_{d-1}$, $K_d$, the exact $d=3$ values
   $K_3=2/\pi$, $\mathfrak I_3=\pi^3/3$, $K_3\mathfrak I_3=2\pi^2/3$, and the
   improvement factor over the archived lower bound;
2. the symbol estimates (2.2)--(2.5) for $d=3$ (using the closed form
   $m_3(\xi)=2\pi^2\xi\coth(\pi\xi/2)-4\pi$), and positivity/upper bounds for $d=2,4$;
3. positivity $b_l(w)>0$ and strict domination $b_l(w)<\Phi_d(w)$ for $l=1,2,3$ in
   $d=3$, and a sampled uniform gap ratio on $w\in[1,2]$;
4. the Bessel Green function (4.4): its ODE residual away from the diagonal and the
   derivative jump $-1/a$ at the diagonal, and the exact asymptotic
   $F_{\mathrm{loc}}(\varepsilon)=A^2T/a+C_{\mathrm{loc}}+O(e^{-T}T)$ with the constant
   (4.7) (checked to high precision for $T=6,8,10,12,16,20$);
5. a full $P_1$ finite-element discretization of the nonlocal radial form $E$ versus the
   local model for $T=4,6,8,10$: positivity, $F_{\mathrm{nonloc}}\ge F_{\mathrm{loc}}$,
   the residual identity $q=(E_{\mathrm{loc}}-E)W$ with zero mean and bounded
   $L^2$/primitive norms, and the inequality $E(G)\le a\int|G'|^2$ on a smooth profile.

All analytic statements are proved in Sections 1--6; the numerical checks are
corroboration, not a substitute for the proofs.
