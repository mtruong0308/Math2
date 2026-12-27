# On-site interactions cannot restore reflection positivity of fractional lattice $\Phi^4$ for $s>1$

**Member:** `m5` (direction `d1`, D4: positivity-preserving interactions / no-gos)  
**Swarm:** `smy4920nh`  
**Date:** 26 December 2026  
**Files:** `report.md` (this file), `verify.py`, `verify_output.txt`

---

## Abstract

We prove an exact finite-dimensional factorization theorem: for a two-half system with a
quadratic form $K=\begin{pmatrix}A&B\\ B&A\end{pmatrix}$ and an **on-site** (reflection-factorized)
interaction $\exp(-\sum_i v(x_i)-\sum_j v(y_j))$, Osterwalder--Schrader reflection positivity
holds if and only if the cross block $B$ is negative semidefinite, **independently of $A$ and
of the on-site potential**. This answers the concrete "can the interaction repair a failing
Gaussian part?" question negatively for the standard spectral fractional
$\Phi^4$ lattice models. For the discrete spectral fractional Laplacian
$L_\Lambda^s$ (kinetic form $K=L_\Lambda^s+m^2$) and for $K=(L_\Lambda+m^2)^s$, on a finite
torus with bond reflection:

* $0<s\le 1$: the cross block $B_s\le 0$ on every finite graph, by an exact Stieltjes /
  resolvent argument; hence the finite-volume on-site quartic measure is reflection positive
  for all couplings, masses and mass counterterms. This recovers the finite-lattice positivity
  used by Gubinelli--Hofmanová and Duch--Gubinelli--Rinaldi in the positive range.
* $s>1$: for every fixed $s>1$, $B_s$ has a positive eigenvalue on every sufficiently large
  torus (any spatial size), because the infinite-lattice Fourier coefficients
  $c_d^*=(-1)^d\Gamma(2s+1)/(\Gamma(s+d+1)\Gamma(s-d+1))$ obey the exact identity
  $$c_1^*c_3^*-(c_2^*)^2
  = -(c_1^*)^2\,\frac{(s-1)(2s+1)}{(s+2)^2(s+3)}<0.$$
  Consequently **no on-site quartic interaction, no matter how strong, and no choice of mass
  or mass counterterm, can restore reflection positivity at finite volume when $s>1$**.
  We give an exact rational $N=6$, $s=2$, $\mu=1$ counterexample and an explicit pointwise
  $2\times2$ minor witness valid for every on-site potential.
* For $s>d/2$ (with $s>1$) we also prove a continuum finite-torus no-go without any UV
  cutoff: the quartic Gibbs measure is absolutely continuous with respect to the free
  Gaussian measure with a density that factorizes across the reflection plane, so it has the
  same reflection-positivity status; the free Gaussian is non-reflection-positive for $s>1$.
  In $d=3$ this covers every $s>3/2$.
* The remaining open case is the continuum limit of non-reflection-positive cutoff measures
  in the distributional range $1<s\le d/2$ (in particular $d=3$, $1<s\le3/2$, and $d=4$,
  $1<s\le2$), where the measure is not absolutely continuous with respect to the free
  Gaussian after renormalization.

All statements below are exact theorems for explicitly defined finite-dimensional or lattice
objects, or rigorous conditional statements, except where explicitly labelled open. No
physical replacement of local QFT is claimed.

---

## 1. Setting and definitions

### 1.1 Finite two-half systems

Let $\Lambda$ be a finite set with a fixed-point-free involution $\theta:\Lambda\to\Lambda$,
$\theta^2=\mathrm{id}$, splitting $\Lambda=\Lambda_+\sqcup\Lambda_-$ with
$\theta\Lambda_+=\Lambda_-$. (For the lattice torus we take a bond reflection; see §3.1.)
Writing a real field configuration as $\varphi=(\varphi_+,\varphi_-)\in\mathbb R^{\Lambda_+}\times
\mathbb R^{\Lambda_-}$, and identifying $\Lambda_-$ with $\Lambda_+$ through $\theta$, a
reflection-invariant quadratic form is

$$
\tfrac12\langle\varphi,K\varphi\rangle
=\tfrac12 x^{\mathsf T}A x+\tfrac12 y^{\mathsf T}A y+x^{\mathsf T}B y,
\qquad A=A^{\mathsf T},\quad B=B^{\mathsf T},
\tag{1.1}
$$

with $x=\varphi_+$, $y=\varphi_-$. We consider probability measures

$$
\mu(dx\,dy)=\frac1Z\,
u(x)u(y)\,
e^{-\frac12 x^{\mathsf T}Ax-\frac12 y^{\mathsf T}Ay-x^{\mathsf T}By}\,dx\,dy,
\tag{1.2}
$$

where $0<u(x)<\infty$ (Lebesgue-a.e. and finite everywhere for continuous potentials) and
$0<Z<\infty$. The main case is an on-site potential $u(x)=\prod_{i\in\Lambda_+}e^{-v(x_i)}$;
in particular the quartic lattice potential of Duch--Gubinelli--Rinaldi.

**Definition 1.1 (finite-volume OS reflection positivity).** The measure $\mu$ is
*reflection positive* (RP) with respect to $\theta$ if for every bounded compactly supported
(or bounded measurable) $f:\mathbb R^{\Lambda_+}\to\mathbb C$,

$$
\int f(x)\,\overline{f(y)}\,d\mu(x,y)\ge 0.
\tag{1.3}
$$

Equivalently, $\int \theta F\,F\,d\mu\ge 0$ for $F(\varphi)=f(\varphi_+)$. Since $\mu$ has a
continuous positive density, it is enough to test $f\in C_c(\mathbb R^{\Lambda_+})$.

### 1.2 Fractional lattice kinetic forms

For a finite torus $\mathbb T^d_{N_0,\dots,N_{d-1}}
=(\mathbb Z/N_0\mathbb Z)\times\cdots\times(\mathbb Z/N_{d-1}\mathbb Z)$ or the cycle
$C_N=\mathbb Z/N\mathbb Z$, let $L_\Lambda=-\Delta_\Lambda\ge 0$ be the graph Laplacian
(with the normalization $2d-\sum_{e}x$; any positive scalar multiple does not affect the
signs below). The **spectral fractional Laplacian** is $L_\Lambda^s$ for $s>0$, defined by
functional calculus: if $L_\Lambda e_k=\lambda_k e_k$, then
$L_\Lambda^s e_k=\lambda_k^s e_k$ (with $0^s=0$). This is the operator used in
Gubinelli--Hofmanová [GH21] and Duch--Gubinelli--Rinaldi [DGR26].

Two natural massive fractional kinetic forms will be compared:

* **(K1)** $K = L_\Lambda^s + m^2$ (or $L_\Lambda^s + (m^2-r)I$ with diagonal mass
  renormalization $r$); the covariance is $((-\Delta)^s+m^2)^{-1}$.
* **(K2)** $K = (L_\Lambda + m^2 I)^s$ (or more generally $(L_\Lambda+(m^2-r)I)^s$ when
  $m^2-r>0$); at $r=0$ the covariance is $((-\Delta+m^2)^s)^{-1}$, whose continuum
  covariance has symbol $(|p|^2+m^2)^{-s}$.

The continuum Gaussian threshold $0<s\le1$ is the same for both families [m1,m8-rep], but the
two covariance kernels are different and must not be conflated. On a finite lattice our
finite-dimensional theorem treats both uniformly.

---

## 2. Finite-dimensional positivity theorems

### 2.1 The factorization criterion

**Theorem 2.1 (on-site invariance of reflection positivity).** Let $A,B\in\mathbb R^{n\times n}$
be symmetric, let $u:\mathbb R^n\to(0,\infty)$ be continuous and positive, and assume
$$
Z:=\int_{\mathbb R^n}\int_{\mathbb R^n}
u(x)u(y)\,
e^{-\frac12 x^{\mathsf T}Ax-\frac12 y^{\mathsf T}Ay-x^{\mathsf T}By}\,dx\,dy
\in(0,\infty).
\tag{2.1}
$$
Then the measure $\mu$ in (1.2) is reflection positive in the sense (1.3) **if and only if**
$$
B\le 0\qquad\text{(negative semidefinite)}.
\tag{2.2}
$$
In particular, the RP property is independent of $A$ and of the on-site factor $u$.

**Proof.**

*Sufficiency ($B\le0$).* Write $B=-S$ with $S\ge0$, and choose $R$ with $R^{\mathsf T}R=S$
(e.g. $R=S^{1/2}$). Set $g(x)=u(x)e^{-\frac12 x^{\mathsf T}Ax}>0$ and, for
$f\in C_c(\mathbb R^n)$, $F=fg$. Then the density kernel is
$g(x)g(y)e^{(Rx)\cdot(Ry)}$, so
$$
\int f(x)\overline{f(y)}\,d\mu(x,y)
=\frac1Z\int\int F(x)\overline{F(y)}\,
e^{(Rx)\cdot(Ry)}\,dx\,dy.
\tag{2.3}
$$
For $x,y$ in a fixed compact set the series
$e^{(Rx)\cdot(Ry)}=\sum_{\alpha\in\mathbb N_0^n}
\frac{(Rx)^\alpha(Ry)^\alpha}{\alpha!}$ converges absolutely and has nonnegative terms.
Since $F$ is compactly supported, the double integral is absolutely convergent and
termwise integration gives
$$
\int\int F(x)\overline{F(y)}e^{(Rx)\cdot(Ry)}\,dx\,dy
=\sum_{\alpha\in\mathbb N_0^n}\frac{1}{\alpha!}
\left|\int_{\mathbb R^n}F(x)(Rx)^\alpha\,dx\right|^2\ge0.
\tag{2.4}
$$
Thus (1.3) holds on $C_c$ and, by density and the finite measure, on bounded measurable
test functions.

*Necessity ($B\not\le0$).* Suppose $B$ has a positive eigenvalue; choose
$h\in\mathbb R^n$ with $h^{\mathsf T}Bh>0$. Here $h$ is a vector in **field-configuration
space** (values at the sites of $\Lambda_+$), not a lattice vector. At the two field
configurations $0$ and $h$ the density kernel $K(x,y)$ satisfies the exact identity
$$
K(0,0)K(h,h)-K(0,h)^2
=u(0)^2u(h)^2\,e^{-h^{\mathsf T}Ah}\bigl(e^{-h^{\mathsf T}Bh}-1\bigr)<0.
\tag{2.5}
$$
If (1.3) held, then the integral kernel $K$ would be positive semidefinite; taking
$f_\varepsilon=\varphi_\varepsilon(\cdot-0)+c\,\varphi_\varepsilon(\cdot-h)$ with smooth
nonnegative approximate delta functions and choosing $c$ so that the limiting $2\times2$
quadratic form is negative would contradict (1.3). Hence $B\le0$ is necessary. $\square$

**Remark 2.2 (relation to [m8-cur] and indefinite $A$).** For a positive-definite Gaussian
covariance ($K>0$) and reflection-symmetric on-site weights, the equivalence
RP($\mu$)$\Leftrightarrow$RP($\mu_C$) is Lemma 1 of the parallel audit report [m8-cur]
(cited there as positive congruence; see also Corollary 1.1 for the DGR measure). The
formulation of Theorem 2.1 is the precision-side version: it expresses the criterion
directly as $B=K_{+-}\le0$ and, more importantly, does not assume $A\ge0$ or $K\ge0$. It
only uses $0<Z<\infty$ and $u>0$. Thus if one keeps a large mass counterterm $r$ inside
the quadratic form and $K$ becomes indefinite (as may happen in the action (6.1) of
[DGR26]), the criterion still applies: the cross block $B$ is unchanged by diagonal
terms and the on-site potential cancels in the $2\times2$ minor (2.5). Equivalently, one
may put $r$ into the positive on-site weight as in [m8-cur, Corollary 1.1], where $K>0$ and
the covariance-side congruence applies.

### 2.2 A local obstruction for general smooth interactions

The on-site factorization is a special case of a local pointwise necessary condition that
also rules out smooth quartic interactions coupling the two halves.

**Theorem 2.3 (local $2\times2$ minor obstruction).** Let $V:\mathbb R^n\times\mathbb R^n\to
\mathbb R$ be symmetric of class $C^2$ and define
$$
K(x,y)=\exp\Big(-\tfrac12 x^{\mathsf T}Ax-x^{\mathsf T}By-\tfrac12 y^{\mathsf T}Ay-V(x,y)\Big).
\tag{2.6}
$$
If $K$ is positive semidefinite as an integral kernel (in particular if $\mu$ is RP), then
for every $x\in\mathbb R^n$,
$$
B+\partial_1\partial_2 V(x,x)\le 0.
\tag{2.7}
$$
**Proof.** For a positive semidefinite continuous kernel one has
$K(x,x)K(y,y)\ge |K(x,y)|^2$ for all $x,y$ (Cauchy--Schwarz for the evaluation
functionals). Taking $y=x+h$ and writing
$\Delta W(x,h)=2W(x,x+h)-W(x,x)-W(x+h,x+h)\ge0$ for $W=-\log K$, a Taylor expansion at
$h=0$ gives, using symmetry $V(x,y)=V(y,x)$ and hence
$\partial_1^2V(x,x)=\partial_2^2V(x,x)$,
$$
\Delta W(x,h)=-h^{\mathsf T}\bigl(B+\partial_1\partial_2V(x,x)\bigr)h+o(|h|^2).
\tag{2.8}
$$
If the matrix in (2.8) had a positive eigenvalue, $\Delta W(x,h)$ would be negative for
small $h$ in that eigendirection, contradiction. $\square$

**Corollary 2.4 (quartic cross interactions).** If $V$ is a polynomial with no terms of
degree $<3$ (in particular a symmetric quartic polynomial), then
$\partial_1\partial_2V(0,0)=0$, so Theorem 2.3 at $x=0$ forces $B\le0$. Thus no smooth
quartic interaction (on-site or cross-half) can restore reflection positivity when $B$ has
a positive eigenvalue. For a cross quadratic interaction
$V=\frac12(x^{\mathsf T}Cx+y^{\mathsf T}Cy)+x^{\mathsf T}Dy$, condition (2.7) reads
$B+D\le0$; a sufficiently large cross-half quadratic coupling can therefore restore
positivity. This shows the factorization hypothesis in Theorem 2.1 is essential.

**Remark 2.5 (Schur product sufficient condition).** Conversely, if $B\le0$ and the
interaction kernel $K_V(x,y)=e^{-V(x,y)}$ is itself positive semidefinite, then
$e^{-\frac12 x^{\mathsf T}Ax-\frac12 y^{\mathsf T}Ay-x^{\mathsf T}By}K_V(x,y)$ is PSD
(pointwise product of PSD kernels is PSD by the Schur product theorem). On-site kernels
$e^{-v(x)-v(y)}$ are rank-one PSD; cross-half PSD kernels form a larger class.

**Proposition 2.6 (semidefinite cross block and the two-point sign).** Suppose $u$ is even,
$u(-x)=u(x)$, and all needed moments are finite. Diagonalize $B=O^{\mathsf T}\operatorname{diag}(\beta)O$
and define $h(x)=f(x)u(x)e^{-\frac12 x^{\mathsf T}Ax}$. Then
$$
\int\!\!\int f(x)\overline{f(y)}\,d\mu(x,y)
=\frac1Z\sum_{\alpha\in\mathbb N_0^n}
\frac{(-\beta)^\alpha}{\alpha!}
\left|\int_{\mathbb R^n}h(x)\,(Ox)^\alpha\,dx\right|^2.
\tag{2.9}
$$
If $B\ge0$ (all $\beta_i\ge0$), then for every odd compactly supported $f$
($f(-x)=-f(x)$) the function $h$ is odd, so only $|\alpha|$ odd contributes and
$$
\int\!\!\int f(x)\overline{f(y)}\,d\mu(x,y)
=-\frac1Z\sum_{|\alpha|\ \mathrm{odd}}\frac{\beta^\alpha}{\alpha!}
\left|\int_{\mathbb R^n}h(x)\,(Ox)^\alpha\,dx\right|^2\le0,
\tag{2.9a}
$$
while if $f$ is even, $h$ is even, only $|\alpha|$ even contributes, and the same
expression equals
$+\frac1Z\sum_{|\alpha|\ \mathrm{even}}\frac{\beta^\alpha}{\alpha!}
|\int h(x)(Ox)^\alpha dx|^2\ge0$.
In particular, choosing the linear odd function $f(x)=v\cdot x$ (justified either by
cutoff approximation or directly by the assumed moment integrability of the absolutely
convergent series) gives
$$
v^{\mathsf T}\mathbb E[XY]\,v
=\mathbb E[(v\cdot X)(v\cdot Y)]\le0
\qquad\text{for all }v\in\mathbb R^n,
\tag{2.10}
$$
so the two-point cross covariance is negative semidefinite whenever $B\ge0$. If $B\le0$,
the inequalities reverse and the two-point cross covariance is positive semidefinite.
**Proof.** Expand
$e^{-x^{\mathsf T}By}=\sum_{\alpha}(-\beta)^\alpha/\alpha!\,(Ox)^\alpha(Oy)^\alpha$,
multiply by $Z^{-1}u(x)u(y)e^{-\frac12 x^{\mathsf T}Ax-\frac12 y^{\mathsf T}Ay}$,
and integrate; this gives (2.9) after factoring the $x$- and $y$-integrals. For odd $f$,
$h$ is odd and the integral of an odd function against the even monomial $(Ox)^\alpha$
vanishes when $|\alpha|$ is even; only the odd terms survive with the negative
coefficient $-\beta^\alpha/\alpha!$, giving (2.9a). For even $f$, only even
$|\alpha|$ survive and the coefficient is $+\beta^\alpha/\alpha!$. For $B\le0$, write
$B=-S$, $S\ge0$, and use $e^{-q}=e^{+q'}$ with $q'=x^{\mathsf T}Sy$, whose expansion
has coefficient $+\beta^\alpha/\alpha!$ for all $\alpha$. $\square$

In our fractional-cycle counterexamples at $s>1$ the cross block $B_s$ is indefinite
(it has both positive and negative eigenvalues), so the sign-definite two-point
statement (2.10) does not apply; the full $2\times2$ minor (2.5) and the nonlinear test
functions of Theorem 2.1 are then essential.

---

## 3. Fractional lattice $\Phi^4$

### 3.1 Finite-volume theorem

Let $\Lambda=\mathbb T^d_{N_0,\dots,N_{d-1}}$ with $N_0$ even, and use the bond reflection
$$
\theta(n_0,n_1,\dots,n_{d-1})=(-1-n_0\bmod N_0,\;n_1,\dots,n_{d-1}).
\tag{3.1}
$$
It has no fixed vertices: $\Lambda_+=\{0,\dots,N_0/2-1\}\times\cdots$,
$\Lambda_-=\theta\Lambda_+=\{N_0-1,\dots,N_0/2\}\times\cdots$. This is the lattice
reflection whose hyperplane lies halfway between the slices $n_0=-1$ and $n_0=0$; in the
scaling limit $\varepsilon\to0$ the hyperplane converges to $x_0=0$, the continuum OS
reflection hyperplane.

Consider the finite-volume measure with an on-site potential
$v:\mathbb R\to\mathbb R\cup\{+\infty\}$ (same at each site, possibly site-dependent but
reflection-symmetric),

$$
\mu_{\Lambda}(d\varphi)=\frac1Z
\exp\Big(-\tfrac12\langle\varphi,K\varphi\rangle
-\sum_{z\in\Lambda}v(\varphi(z))\Big)\prod_{z\in\Lambda}d\varphi(z),
\tag{3.2}
$$

where $K$ is one of the fractional kinetic matrices:

* K1: $K = c\,(L_\Lambda^s+(m^2-r)I)$, or
* K2: $K = c\,((L_\Lambda+m^2-rI)^s)$,

with any positive constant $c$ (in [DGR26], $c=2\varepsilon^d$ and $v(t)=\lambda t^4/2$ after
absorbing factors). We assume $0<Z<\infty$; this holds for $\lambda>0$ in the quartic
example for every $r\in\mathbb R$, since the quartic term dominates.

**Theorem 3.1 (finite-volume criterion).** For the bond reflection (3.1), the measure
(3.2) is reflection positive if and only if the cross block
$$
B_s:=(L_\Lambda^s)_{+-}\le0
\quad\text{(K1)},\qquad
B_s:=\bigl((L_\Lambda+(m^2-r)I)^s\bigr)_{+-}\le0
\quad\text{(K2)},
\tag{3.3}
$$
where in K2 we assume the base $L_\Lambda+(m^2-r)I>0$. The condition is independent of
the on-site potential $v$ and of the coupling. In K1 it is also independent of the mass
$m^2$ and of any diagonal additive mass renormalization $r$ (these only change the
diagonal block $A$); in K2 the same base operator $L_\Lambda+(m^2-r)I$ enters both the
measure and $B_s$, and Proposition 3.2 applies whenever $m^2-r>0$.

**Proof.** Relabel $\Lambda_-$ by $\theta$; reflection invariance gives
$K_{++}=K_{--}=A$, $K_{+-}=B$. The on-site potential splits as
$\sum_{\Lambda_+}v(x_i)+\sum_{\Lambda_-}v(y_j)$, so $u(x)=\prod_{\Lambda_+}e^{-v(x_i)}$
gives the form (1.2). The diagonal mass and counterterm contribute only to $A$, and the
positive multiple $c$ does not change the sign of $B$. Apply Theorem 2.1. $\square$

### 3.2 The positive range $0<s\le1$

**Proposition 3.2 (Stieltjes/M-matrix positivity).** Let $A_0$ be a symmetric positive
semidefinite $M$-matrix on $\Lambda$ (i.e. $(A_0)_{xy}\le0$ for $x\ne y$) which is
reflection-invariant and satisfies $(A_0)_{+-}\le0$ (after identification), and such that
$\lambda I+A_0>0$ for $\lambda>0$. Then for every $0<s\le1$,
$$
(A_0^s)_{+-}\le0.
\tag{3.4}
$$
In particular, for $A_0=L_\Lambda+\mu I$ with $\mu>0$ (and $L_\Lambda$ the graph
Laplacian) and for $A_0=L_\Lambda$ (zero mode removed, or $\mu=0$ with the zero mode
understood), the cross blocks in (3.3) are negative semidefinite.

**Proof.** The case $s=1$ is the hypothesis. For $0<s<1$ use the Stieltjes representation
$$
A_0^s=\frac{\sin(\pi s)}{\pi}\int_0^\infty \lambda^{s-1}\,A_0(\lambda+A_0)^{-1}\,d\lambda.
\tag{3.5}
$$
For $\lambda>0$, $K_\lambda=\lambda I+A_0$ is positive definite, reflection invariant, and
its cross block is $(K_\lambda)_{+-}=(A_0)_{+-}=:-D\le0$. In the reflection
symmetric/antisymmetric block basis $K_\lambda=\begin{pmatrix}A_0'&-D\\-D&A_0'\end{pmatrix}$
with $A_0'=\lambda I+(A_0)_{++}$, so its inverse has
$$
(K_\lambda^{-1})_{+-}
=\frac12\Big[(A_0'-D)^{-1}-(A_0'+D)^{-1}\Big]\ge0,
\tag{3.6}
$$
because $0<A_0'-D\le A_0'+D$ and matrix inversion is operator antitone. The cross block of
$A_0(\lambda+A_0)^{-1}=I-\lambda(\lambda+A_0)^{-1}$ is therefore
$-\lambda(K_\lambda^{-1})_{+-}\le0$. Integrating against the positive weight
$\sin(\pi s)\lambda^{s-1}/\pi$ gives (3.4). $\square$

**Corollary 3.3.** For kinetic family K1 with any $m^2\ge0$ and any diagonal mass
renormalization $r\in\mathbb R$ (in particular the DGR quartic potential with any
$\lambda>0$, $m>0$, $r\in\mathbb R$), and for kinetic family K2 with $m^2-r>0$, the
finite-volume lattice measure with any on-site potential is reflection positive for all
$0<s\le1$ and all even tori/cycles with bond reflection.

This gives a short independent proof of the finite-lattice positivity property in the
positive range; the same statement for site reflection is the one used in [GH21,DGR26].
For K1 with $s<1$, $L_\Lambda^s$ is itself an $M$-matrix (the
representation (3.5) applied to $A_0=L_\Lambda$); for K2, $(L_\Lambda+m^2)^s$ is the
$M$-matrix power. Note that in K1 the threshold is $s\le1$ for the fractional power of the
massless Laplacian, not a condition on the covariance exponent of a different model.

### 3.3 The negative range $s>1$: large tori

Let $C_N$ be the cycle with vertices $\mathbb Z/N\mathbb Z$, even $N$, Laplacian
eigenvalues
$$
\lambda_k^{(N)}=2-2\cos\frac{2\pi k}{N},\qquad k=0,\dots,N-1,
\tag{3.7}
$$
and bond reflection $\theta(j)=-1-j\bmod N$. Since $L_{C_N}^s$ is circulant, write
$$
c_d^{(N)}:=\frac1N\sum_{k=0}^{N-1}(\lambda_k^{(N)})^s e^{2\pi i k d/N}
=\frac1N\sum_{k=0}^{N-1}(\lambda_k^{(N)})^s\cos\frac{2\pi k d}{N}.
\tag{3.8}
$$
With $\Lambda_+=\{0,\dots,N/2-1\}$ and negative vertices ordered by $\theta$, the cross
block has entries $B_{ij}=c_{i+j+1}^{(N)}$; its principal $2\times2$ submatrix at the two
positive sites $0,1$ is
$$
M_N=\begin{pmatrix}c_1^{(N)}&c_2^{(N)}\\ c_2^{(N)}&c_3^{(N)}\end{pmatrix}.
\tag{3.9}
$$

**Theorem 3.4 (eventual failure for every $s>1$; kinetic family K1).** Fix $s>1$ and
consider $K=c(L_\Lambda^s+(m^2-r)I)$ (family K1). Then
$$
\det M_N<0\quad\text{for all sufficiently large even }N,
\tag{3.10}
$$
hence $B_s^{(N)}$ has a positive eigenvalue. Consequently, on every $d$-dimensional torus
with time side $N$ sufficiently large (and arbitrary spatial sides), the finite-volume
on-site quartic lattice measure is **not** reflection positive for any $\lambda>0$,
$m^2\ge0$ and any mass renormalization $r\in\mathbb R$. The same conclusion for family
K2 with $m^2-r>0$ fixed follows for all $s>1$ from the convergence argument of §4 and
the archived m8 Gaussian threshold [m8-rep] (and is checked directly at $N=6,s=2$ in §3.4).

**Proof.** As $N\to\infty$, (3.8) is a Riemann sum for
$$
c_d^*:=\frac1{2\pi}\int_0^{2\pi}(2-2\cos\theta)^s\cos(d\theta)\,d\theta,
\tag{3.11}
$$
and the integrand is continuous for $s>0$, so $c_d^{(N)}\to c_d^*$. The standard Fourier
integral (obtained from
$\int_0^\pi\sin^{2s}u\,\cos(2du)\,du$ and the Beta/Gamma formula) is
$$
c_d^*=(-1)^d\frac{\Gamma(2s+1)}{\Gamma(s+d+1)\Gamma(s-d+1)},
\tag{3.12}
$$
with the value at integer $s$ defined by the continuous limit (equivalently
$1/\Gamma(m)=0$ for $m=0,-1,-2,\dots$). In particular
$$
c_1^*=-\frac{\Gamma(2s+1)}{\Gamma(s+2)\Gamma(s)}<0.
\tag{3.13}
$$
Using $\Gamma(s-d+1)/\Gamma(s-d)=s-d$ and
$\Gamma(s+d+1)/\Gamma(s+d+2)=1/(s+d+1)$,
$$
\frac{c_{d+1}^*}{c_d^*}=-\frac{s-d}{s+d+1}.
\tag{3.14}
$$
Thus $c_2^*=r_1c_1^*$ and $c_3^*=r_1r_2c_1^*$ with
$r_1=-(s-1)/(s+2)$, $r_2=-(s-2)/(s+3)$. Hence
$$
c_1^*c_3^*-(c_2^*)^2
=(c_1^*)^2r_1(r_2-r_1)
=-(c_1^*)^2\frac{(s-1)(2s+1)}{(s+2)^2(s+3)}<0
\tag{3.15}
$$
for $s>1$. Therefore $\det M_N\to\det M_\infty<0$, proving (3.10). A symmetric $2\times2$
matrix with negative determinant has a positive eigenvalue; by Cauchy interlacing, the
full cross block has a positive eigenvalue. For a $d$-dimensional torus, the spatial
zero Fourier mode of $L^s$ is exactly the cycle operator $L_{C_N}^s$, so the same positive
eigenvalue occurs in the full torus cross block. Theorem 3.1 then gives non-RP. $\square$

**Remark 3.5 (small tori and conventions).** The $N=4$ cycle is an exact exception at
$s>1$: for $C_4$ its cross block is $\begin{pmatrix}c_1&c_2\\c_2&c_1\end{pmatrix}$ with
$c_1=-4^{s-1}$, $c_2=(4^s-2^{s+1})/4=2^{2s-2}-2^{s-1}$, whose eigenvalues are
$c_1+c_2=-2^{s-1}<0$ and $c_1-c_2=-2^{s-1}(2^s-1)<0$ for every $s>0$. Thus $N\ge6$ (or
sufficiently large $N$ for the proof above) is needed; no claim is made for $N=2,4$
beyond what is computed. This is a finite-size artifact and does not affect the
large-torus statement used in continuum constructions.

### 3.4 Exact $N=6$, $s=2$, $\mu=1$ counterexample

Take $N=6$, $L$ the cycle Laplacian, $s=2$, $\mu=1$, $K=L^2+I$, and the bond reflection
$\theta(j)=-1-j\bmod6$. With $\Lambda_+=\{0,1,2\}$ and negative vertices ordered
$(\theta0,\theta1,\theta2)=(5,4,3)$,
$$
B_{\mathrm{kin}}=K_{+-}
=\begin{pmatrix}-4&1&0\\ 1&0&1\\ 0&1&-4\end{pmatrix},
\qquad
\operatorname{spec}B_{\mathrm{kin}}=\{-4,\,-2-\sqrt6,\,-2+\sqrt6\}.
\tag{3.16}
$$
Thus $-2+\sqrt6\approx0.4495>0$, with positive eigenvector $(1,2+\sqrt6,1)$. Choose
$h=(1,4,1)\in\mathbb R^3$ in field-configuration space; then
$h^{\mathsf T}B_{\mathrm{kin}}h=8>0$. For **every** on-site potential
$u(x)=\exp(-\sum_{i=1}^3v(x_i))$ on the positive half, the density kernel has
$$
K_{\mu}(0,0)K_{\mu}(h,h)-K_{\mu}(0,h)^2
=u(0)^2u(h)^2e^{-h^{\mathsf T}A h}\bigl(e^{-8}-1\bigr)<0,
\tag{3.17}
$$
where $A$ is the $++$ block of $K$ (including any diagonal mass/counterterm $r$). Hence
the interacting measure is not RP for every $\lambda>0$ and every $r\in\mathbb R$.

For comparison, the free Gaussian covariance $C=K^{-1}$ has cross block
$$
C_{+-}=\frac1{170}
\begin{pmatrix}
38&13&4\\
13&4&13\\
4&13&38
\end{pmatrix},
\qquad
\operatorname{spec}C_{+-}
=\left\{\frac15,\ \frac{23-\sqrt{699}}{170},\ \frac{23+\sqrt{699}}{170}\right\},
\tag{3.18}
$$
so its smallest eigenvalue is $\approx-0.0202<0$. The simple rational vector
$v=(1,-4,1)$ gives
$$
v^{\mathsf T}C_{+-}v=-\frac6{17}<0.
\tag{3.19}
$$
These are exact rational/algebraic statements; the verification script checks them with
SymPy. The parallel audit [m8-cur, Proposition 4] records the 3D torus $(\mathbb Z/6)\times
(\mathbb Z/2)^2$ witness $v^{\mathsf T}Mv=-8/85$ with the time profile $(1,-2,1)$ and the
one-dimensional $N=6$ cycle determinant
$\det M_1(\mu)=-8/[\mu^2(\mu^2+1)^2(\mu^2+9)^2(\mu^2+16)]<0$ at $s=2$ for every
$\mu>0$. The present $N=6$ matrix (3.16) is the precision/cross-block counterpart; the
vector $(1,-4,1)$ gives the slightly stronger rational value $-6/17$ at $\mu=1$. (An
earlier report [m1] records the $N=8$ cycle with the *site* reflection
$\theta(j)=-j$, where $C_4=-2/85$; see §3.5.)

For the other kinetic family K2 at the same parameters, $K=(L+I)^2$, the corresponding
kinetic cross block has corner
$\begin{pmatrix}-6&1\\1&0\end{pmatrix}$ with positive eigenvalue $-3+\sqrt{10}>0$, so the
same no-go holds; this is checked numerically in `verify_output.txt`.

### 3.5 Site reflection versus bond reflection

[GH21,DGR26] formulate finite-lattice reflection positivity for the site reflection
$\theta_{\mathrm{s}}(n_0,n')=(-n_0,n')$, which has fixed slices $n_0=0$ and (for even
$N_0$) $n_0=N_0/2$, and test functions supported on strictly positive sites. In that
convention the fixed slice is integrated out before testing, so Theorem 2.1 does not
literally apply to the marginal kernel (the fixed-slice integral couples the two halves
through a Laplace-type factor). Nevertheless, the corresponding **free** Gaussian already
fails for $s>1$ on large tori: on $C_8$ with $s=2$, $\mu=1$, [m1] found
$C_4=-2/85$, and the single strictly-positive site $j=2$ ($\theta_{\mathrm{s}}(2)=6$)
gives $\langle\phi_2\theta\phi_2\rangle=C_{-4}=-2/85<0$. Our script reproduces this exact
value and the negative eigenvalue of the $3\times3$ site-reflection cross block. The
interacting site-reflection lattice case (with a mass counterterm making the fixed-slice
potential non-convex) is left open here; we do not claim Theorem 3.1 for it. The continuum
argument of §4 does not distinguish the two conventions because the reflection hyperplane
has measure zero.

---

## 4. A continuum finite-torus no-go for $s>d/2$

The factorization idea has an abstract measure-space form which does not require finite
dimensions.

**Lemma 4.1 (abstract factorization lemma).** Let $\Omega_0$ be a measurable space,
$\Omega=\Omega_0\times\Omega_0$ with the swap involution
$\theta(\omega,\omega')=(\omega',\omega)$. Let $\rho_0$ be a **$\theta$-invariant**
probability measure on $\Omega$, and let $u:\Omega_0\to(0,\infty)$ be measurable with
$$
Z:=\int_{\Omega_0\times\Omega_0}u(\omega)u(\omega')\,d\rho_0(\omega,\omega')\in(0,\infty).
$$
Define
$$
\rho(d\omega\,d\omega')=\frac1Z u(\omega)u(\omega')\,d\rho_0(\omega,\omega').
\tag{4.1}
$$
Then $\rho$ is reflection positive if and only if $\rho_0$ is reflection positive.

**Proof.** For bounded $F$ on $\Omega_0$, set $G(\omega)=F(\omega)u(\omega)$. Then
$$
\int F(\omega)\overline{F(\omega')}\,d\rho(\omega,\omega')
=\frac1Z\int G(\omega)\overline{G(\omega')}\,d\rho_0(\omega,\omega'),
\tag{4.2}
$$
which is nonnegative whenever $\rho_0$ is RP. Conversely, if $\rho_0$ is not RP, choose
a bounded $F$ on $\Omega_0$ with
$\int F(\omega)\overline{F(\omega')}\,d\rho_0(\omega,\omega')<0$. Put $H=F/u$
(finite a.e. since $u>0$) and truncate $H_n=H\,\mathbf1_{\{|H|\le n\}}$. Then $H_n$
is bounded, $H_n(\omega)\overline{H_n(\omega')}u(\omega)u(\omega')\to
F(\omega)\overline{F(\omega')}$ pointwise and is dominated by
$|F(\omega)\overline{F(\omega')}|\in L^1(\rho_0)$. Dominated convergence gives
$\int H_n(\omega)\overline{H_n(\omega')}\,d\rho(\omega,\omega')<0$ for large $n$,
so $\rho$ is not RP. $\square$

**Theorem 4.2 (continuum finite-torus no-go).** Let $d\ge1$, $M>0$, $m>0$, and
$s>\max(d/2,1)$. Let $\mu_0$ be the centered Gaussian measure on the torus
$\mathbb T_M^d$ with covariance
$C_M=(-\Delta_{\mathbb T_M^d}^s+m^2)^{-1}$ (spectral fractional Laplacian). For every
$\lambda>0$ (and, say, mass renormalization $r=0$), the probability measure
$$
\mu(d\varphi)=\frac1Z
\exp\Big(-\lambda\int_{\mathbb T_M^d}\varphi(x)^4\,dx\Big)\,\mu_0(d\varphi)
\tag{4.3}
$$
is well-defined and, for all sufficiently large $M$, is **not reflection positive** with
respect to any coordinate reflection hyperplane. The same holds for the K2 family
$C_M=(-\Delta_{\mathbb T_M^d}+m^2)^{-s}$ using the Gaussian threshold of [m8-rep].

**Proof.** For $s>d/2$ the covariance kernel $C_M(x)$ is continuous at $x=0$ (its leading
short-distance singularity is $c|x|^{2s-d}$ with $2s-d>0$); hence $\mu_0$ is carried by
continuous functions on $\mathbb T_M^d$ and $\int\varphi^4dx<\infty$ a.s. Since
$e^{-\lambda\int\varphi^4}\in(0,1]$ a.s. and is positive with positive expectation, (4.3)
is a well-defined probability measure absolutely continuous with respect to $\mu_0$ with
positive density. Splitting the torus along a reflection hyperplane (of measure zero) into
two halves, the density factorizes as
$u_+(\varphi_+)u_-(\varphi_-)$ with
$u_\pm=\exp(-\lambda\int_{\mathbb T_\pm^d}\varphi^4)$; under the reflection
identification of the two halves, $u_-$ equals $u_+$ because the change of variables
$x\mapsto\theta x$ preserves $\int\varphi^4$, and the free Gaussian $\mu_0$ is
reflection invariant. Lemma 4.1 therefore gives
RP$(\mu)$ $\Leftrightarrow$ RP$(\mu_0)$.

By the Gaussian threshold theorem of [m1] (and [m8-rep] for the K2 covariance), the
infinite-volume Gaussian covariance $((-\Delta)^s+m^2)^{-1}$ is not reflection positive
whenever $s>1$ (with $m>0$; in $d\ge2$ the massless tempered threshold is also $s\le1$).
For large $M$, the torus covariance kernel converges to the infinite-volume kernel
uniformly on compact sets: for K1 the infinite-volume kernel decays algebraically as
$|x|^{-d-2s}$ and the periodic tail/truncation error tends to zero (in particular $s>d/2$
ensures the kernel is continuous and the periodic sum is controlled by this tail), while
for K2 and $m>0$ the decay is exponential. Hence a fixed compactly supported test function
with negative OS form for the infinite-volume Gaussian remains negative on the torus for
all sufficiently large $M$. Thus $\mu_0$ is not RP for large $M$, and then neither is
$\mu$. $\square$

For $d=3$ this covers all $s>3/2$ (in particular $s=2$, giving a cutoff-free continuum
version of our $N=6$ lattice counterexample); for $d=4$ it covers $s>2$; for $d=2$ it
covers $s>1$.

---

## 5. Relation to the DGR/GH construction and what remains open

1. **Positive range $3/4<s\le1$.** For the exact DGR lattice measure (1.2) with
   $K=2\varepsilon^d((- \Delta_\varepsilon)^s+(m^2-r)I)$ and on-site quartic potential
   (after absorbing $2\varepsilon^d$), Theorem 3.1 with $B_s\le0$ from Proposition 3.2
   proves finite-volume RP for **all** $r\in\mathbb R$, $\lambda>0$, $m>0$, and all even
   tori, for bond reflection. The covariance-side equivalence with the Gaussian at
   $m^2>0$ and the on-site weight containing $r$ was already proved in [m8-cur, Lemma 1 and
   Corollary 1.1]; Proposition 3.2 adds the direct Stieltjes/M-matrix proof that
   $B_s\le0$ for both kinetic families and all $0<s\le1$. This is consistent with the
   finite-lattice positivity input of [GH21,DGR26] (which use site reflection and cite
   transfer-matrix positivity). No claim is made about the full OS axioms; rotation
   invariance and uniqueness remain open as stated in [DGR26,m8-rep].

2. **Negative range $s>1$ at finite volume.** The statement in [DGR26,m8] that for $s>1$
   the Gaussian part fails RP is now strengthened: **the on-site quartic interaction
   cannot repair it at any coupling, mass, or mass counterterm, at finite volume on
   sufficiently large tori** (Theorem 3.4 and the exact $N=6,s=2$ Theorem 3.4/§3.4).
   Because the cross block is independent of diagonal terms and of the on-site potential,
   no fine-tuning of $r_{\varepsilon,M}$ or $\lambda$ can help. In particular, for
   $d\ge4$ the subcritical range $s>d/4$ with $s>1$ (all subcritical $s$ for $d=4$,
   and all subcritical $s$ for $d\ge5$; the marginal point $d=4,s=1$ is excluded) has no
   finite-volume RP lattice measure of this on-site form. This is
   stronger than the Gaussian-only obstruction recorded in [m8-rep].

3. **Continuum vs finite volume.** Theorem 4.2 upgrades the obstruction to a genuine
   continuum finite-torus statement for $s>d/2$ ($s>3/2$ in $d=3$). For the remaining
   distributional range $1<s\le d/2$ (including DGR's $d=3$, $1<s\le3/2$, and $d=4$,
   $1<s\le2$), the interaction requires Wick renormalization; the continuum measure is
   no longer absolutely continuous with respect to the free Gaussian with a factorized
   density, so Lemma 4.1 does not apply. **The precise remaining gap** is whether a weak
   continuum/infinite-volume limit of the non-RP finite-volume cutoff measures of
   Theorem 3.4 can become RP in the limit. In general RP is a closed condition, but a
   sequence of non-RP measures can converge to an RP measure (the negative test
   directions may escape to the UV/lattice scale). Closing this gap would require either
   a fixed continuum test functional (e.g. control of a two-point or higher correlation
   inequality uniformly in $\varepsilon$) or a renormalized factorization argument; the
   elementary finite-dimensional minor (2.5) uses field configurations $0,h$ depending on
   the lattice and does not directly produce a fixed tempered test functional.

4. **Site-reflection finite lattice.** The GH/DGR site-reflection convention excludes the
   fixed time slice from the test algebra; integrating it out destroys the exact
   factorization. The free Gaussian fails on large tori for $s>1$ (explicit $C_8,s=2$
   value $C_4=-2/85$), but a full interacting site-reflection no-go (especially for the
   non-convex mass counterterm used in renormalization) is not proved here. The continuum
   theorem 4.2 covers both conventions because the hyperplane has measure zero.

5. **Albeverio--Gottschalk.** [AG16] proves that convoluted generalized (Lévy-type)
   white-noise fields have positive metric iff the noise is Gaussian. That no-go concerns a
   different class of measures (convolutions of independent Lévy noise with a kernel), not
   on-site reweightings of a Gaussian. Our Theorem 2.1 is complementary: it says an on-site
   interaction cannot change RP of the base Gaussian, while a cross-half interaction can
   (Corollary 2.4). We make no claim here extending [AG16] beyond its class.

---

## 6. Prior art and novelty

**Prior art / repository inputs.**

* **Gaussian threshold $0<s\le1$.** The repository already contains two independent
  proofs: [m1] for $C_{s,\mu}=((- \Delta)^s+\mu^{2s})^{-1}$ on $\mathbb R^d$ and finite
  cycles (with exact $N=8,s=2$ counterexample $C_4=-2/85$ and finite-cycle Hausdorff
  representation for $0<s\le1$), and [m8-rep] for $C_\gamma=\mathcal F^{-1}[(p^2+m^2)^{-\gamma}]$
  (sharp threshold $0<\gamma\le1$, elementary small-$\tau$ Hankel and pole proofs).
  Classical/prior sources: Albeverio--Gottschalk [AG16], Arici et al. (2018),
  Gubinelli--Hofmanová [GH21].
* **Finite-lattice positivity for fractional $\Phi^4$ in the positive range.** Used in
  [GH21,DGR26]; [m1] gives an explicit Hausdorff-moment proof for cycles/tori. Our
  Proposition 3.2 is a short alternative Stieltjes/M-matrix proof and works for both
  kinetic families and all on-site potentials.
* **DGR measure.** [DGR26] constructs the lattice spectral fractional $\Phi^4_3$ measure
  for $3/4<s\le1$, tight, non-Gaussian accumulation points, translation invariant,
  reflection positive via finite-lattice approximants, quartic tails; they explicitly note
  that for $s>1$ the maximum principle is lost and the measure is not expected to be RP,
  and list "can interactions restore positivity?" as open. [GH21] provides the PDE
  construction and OS axioms except rotation/clustering for $s=1$ (and long-range
  variants).
* **Site-reflection $N=8,s=2$ free counterexample.** From [m1]; reproduced here.

**New contributions of this report (relative to the repository and the audited sources).**

1. **Theorem 2.1 (precision-side and indefinite-quadratic extension of [m8-cur, Lemma 1]).**
   For positive-definite Gaussian covariance, the on-site invariance of RP is already
   Lemma 1 of [m8-cur] (parallel work in this swarm) and is related to the classical positive
   congruence for on-site weights. The additional content here is the direct criterion
   $B=K_{+-}\le0$ for a possibly indefinite quadratic form and the $2\times2$ minor proof
   (2.5) valid for all $A$ and all positive on-site potentials. We make no claim that the
   positive-definite congruence itself is new.
2. **Theorem 2.3 / Corollary 2.4:** the local $2\times2$ minor obstruction
   $B+\partial_1\partial_2V(x,x)\le0$ and the consequent no-go for all smooth quartic
   (zero-quadratic-part) cross interactions when $B$ has a positive eigenvalue.
3. **Theorem 3.4 and Proposition 3.2:** the exact Gamma-function determinant identity
   (3.15) and the resulting eventual failure for **every fixed $s>1$** on large tori; the
   explicit Stieltjes/M-matrix proof that $B_s\le0$ for all $0<s\le1$ and both kinetic
   families; and the exact $N=6,s=2$ precision matrix (3.16) / pointwise minor (3.17)
   valid for every on-site potential. The $s=2$, $N=6$ cycle determinant and the 3D
   $(6,2,2)$ torus witness $-8/85$ are already in [m8-cur, Proposition 4]; we cite them.
4. **Theorem 4.2:** the continuum finite-torus no-go for $s>\max(d/2,1)$ via absolute
   continuity and the abstract factorization lemma.
5. **Sharp comparison of the two kinetic families and of bond vs site reflection**, with
   deterministic verification (`verify.py`, `verify_output.txt`).

---

## 7. Reproduction

Run `python3 verify.py` from this directory. It uses only `numpy` and `sympy`, is
deterministic, and writes `verify_output.txt`; its checks include:

1. quadrature positivity of the finite-dimensional kernel for $n=1$ across $A$, $B$,
   quartic/mass potentials, and the scalar two-point sign of Proposition 2.6;
2. the pointwise $2\times2$ minor identity;
3. restoration by a cross quadratic interaction and non-restoration by on-site quartic;
4. cycle cross blocks for $N=4,6,8,10,12$ and $s\in\{0.5,0.75,0.9,1,1.1,1.2,1.5,2,4\}$;
5. the exact $N=6,s=2,\mu=1$ SymPy matrices, eigenvalues, $v=(1,-4,1)$, $h=(1,4,1)$,
   and the negative pointwise minor for a sample on-site quartic;
6. the Stieltjes scalar/matrix representation checks;
7. the symbolic Gamma determinant identity and numerical convergence
   $c_d^{(N)}\to c_d^*$, $\det M_N<0$;
8. the $N=8,s=2,\mu=1$ site-reflection value $C_4=-2/85$.

The script ends with `ALL CHECKS PASSED.`; numerical tolerances are explicit in each
`check(...)` call.

---

## References (short)

* [m1] Member `m1`, *Euclidean spectral fractional covariance / OS reflection positivity*,
  swarm `smy45encj`, archived in
  `results/fractional_qft_string_findings/swarm_smy45encj_m1/`.
* [m8-rep] Member `m8` of the archived swarm `smy45encj`, *Primary-source audit +
  benchmark checks*, archived in
  `results/fractional_qft_string_findings/swarm_smy45encj_m8/` (Gaussian threshold for
  $C_\gamma$, DGR/GH audit).
* [m8-cur] Member `m8` of the current swarm `smy4920nh`, audit report at
  `.ultramath/smy4920nh/m8/report.md` (Lemma 1 positive congruence, Corollary 1.1,
  Proposition 4 exact 3D torus witness and $N=6$ cycle determinant).
* [GH21] M. Gubinelli and M. Hofmanová, *A PDE construction of the Euclidean $\Phi^4_3$
  quantum field theory*, Comm. Math. Phys. **384** (2021) 1--75, arXiv:1810.01700.
* [DGR26] P. Duch, M. Gubinelli and P. Rinaldi, *Parabolic stochastic quantisation of the
  fractional $\Phi^4_3$ model in the full subcritical regime*, J. Eur. Math. Soc. (2026),
  DOI 10.4171/JEMS/1816, arXiv:2303.18112.
* [AG16] S. Albeverio and H. Gottschalk, *Quantum fields obtained from convoluted
  generalized white noise never have positive metric*, Lett. Math. Phys. **106** (2016)
  575--581, DOI 10.1007/s11005-016-0817-y, arXiv:1506.01329.
* Arici et al., *Rational propagators and reflection positivity*, J. Math. Phys. **59**
  (2018) 082302 (as corrected in [m1]).
