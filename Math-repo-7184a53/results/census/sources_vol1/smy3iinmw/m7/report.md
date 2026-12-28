# Spectral versus conformal fractional Laplacians on constant-curvature spatial slices: rigidity, covariance obstructions, and sharp thresholds

**Member:** `m7` — swarm `smy3iinmw` — direction `d1`  
**Status:** self-contained exact report; all numerical/symbolic checks reproduced by `verify_fractional_sphere.py` (saved output in `verification_output.txt`).  
**Scope statement:** this report studies fractional operators built from the Laplace–Beltrami operator on round spheres \(S^n_R\), especially the spatial slices \(S^3_R\) of the Einstein static universe and closed FLRW/de Sitter slicing, and the round two-spheres \(S^2_r\) that occur as areal shells and de Sitter static-patch cross-sections. It does **not** propose a physical replacement for Einstein gravity, does not claim priority, and does not repeat the flat-spacetime causal-Riesz, fractional wave/Klein–Gordon, proper-time dissipation, oscillator, kinetic or hydrodynamic results of `results/relativistic_mechanics_findings.tex`. Those flat-space results are used only as contrast.

---

## 1. Conventions, geometric definitions and dimensions

### 1.1 Spheres and the positive Laplacian

Let \(S^n_R=\{x\in\mathbb R^{n+1}:|x|=R\}\), \(n\ge2\), with round metric \(g_R=R^2\sigma\), where \(\sigma\) is the unit round metric. We use the analyst's sign convention
\[
\Delta_g=g^{ij}\nabla_i\nabla_j ,
\]
so that on compact manifolds its eigenvalues are non-positive. Define the non-negative operator
\[
L_g:=-\Delta_g .
\]
On \(S^n_1\) its eigenvalues and degeneracies are
\[
L_{S^n_1}Y_\ell=\lambda_\ell Y_\ell,\qquad
\lambda_\ell=\ell(\ell+n-1),\qquad
d_\ell^{(n)}
=\frac{(2\ell+n-1)(\ell+n-2)!}{\ell!\,(n-1)!},
\qquad \ell=0,1,2,\dots .
\tag{1.1}
\]
On \(S^n_R\), \(L_{S^n_R}=R^{-2}L_{S^n_1}\), and \(\lambda_\ell(R)=\lambda_\ell/R^2\). For \(n=2\), \(d_\ell=2\ell+1\); for \(n=3\), \(d_\ell=(\ell+1)^2\) and, putting \(m=\ell+1\),
\[
S^3_R:\qquad \lambda_m(R)=\frac{m^2-1}{R^2},\qquad
m=1,2,\dots,\qquad \text{degeneracy }m^2.
\tag{1.2}
\]
The scalar curvature is
\[
R_{S^n_R}=\frac{n(n-1)}{R^2}.
\tag{1.3}
\]
Geodesic distance \(d\in[0,\pi R]\) and Euclidean chordal distance are related by
\[
|x-y|=2R\sin\frac{d}{2R}\qquad (x,y\in S^n_R\subset\mathbb R^{n+1}).
\tag{1.4}
\]

### 1.2 Spectral fractional Laplacian

For every real \(\alpha>0\), define the **spectral fractional Laplacian** by the functional calculus of the self-adjoint operator \(L_g\):
\[
L_g^\alpha:=\sum_{j}\Lambda_j^\alpha\,\Pi_j ,
\tag{1.5}
\]
where \(L_g=\sum_j\Lambda_j\Pi_j\) is its spectral decomposition. In particular \(L_g^\alpha 1=0\) on a connected closed manifold, and its kernel is exactly the constants. For \(0<\alpha<1\) this agrees on a closed manifold with the Bochner heat-kernel formula
\[
L_g^\alpha f
=\frac{1}{\Gamma(-\alpha)}
\int_0^\infty\left(e^{-tL_g}f-f\right)t^{-1-\alpha}\,dt .
\tag{1.6}
\]
The operator is self-adjoint and positive semidefinite for every \(\alpha>0\).

### 1.3 Conformal fractional Laplacian

On the conformal class of the round sphere there is a second, geometrically distinct family: the classical conformally covariant fractional Laplacian \(P_\alpha^g\) of order \(2\alpha\) (Branson; Graham–Jenne–Mason–Sparling). We recall its standard properties as classical input.

1. **Covariance.** For a conformal metric \(g'=\Omega^2g\), \(\Omega>0\),
   \[
   P_\alpha^{g'}\varphi
   =\Omega^{-(n/2+\alpha)}
     P_\alpha^{g}\!\left(\Omega^{\,n/2-\alpha}\varphi\right).
   \tag{1.7}
   \]
2. **Sphere eigenvalues.** On the unit sphere \(S^n_1\), away from gamma poles,
   \[
   P_\alpha^{S^n_1}Y_\ell=p_\alpha(\ell)Y_\ell,\qquad
   p_\alpha(\ell):=
   \frac{\Gamma\!\left(\ell+\frac n2+\alpha\right)}
        {\Gamma\!\left(\ell+\frac n2-\alpha\right)} .
   \tag{1.8}
   \]
   On \(S^n_R\), eigenvalues are \(R^{-2\alpha}p_\alpha(\ell)\).
3. **Poles.** Formula (1.8) has a pole in the denominator when
   \(\ell+n/2-\alpha\in\{0,-1,-2,\dots\}\). Away from this countable set it defines a real self-adjoint operator on the sphere. At a pole where only the denominator diverges, the reciprocal-gamma normalization gives eigenvalue \(0\); this is the critical normalization used below at \(\alpha=n/2\).
4. **GR orders.** At \(\alpha=1\),
   \[
   p_1(\ell)
   =\left(\ell+\frac n2\right)\left(\ell+\frac n2-1\right)
   =\ell(\ell+n-1)+\frac{n(n-2)}4,
   \tag{1.9}
   \]
   so \(P_1^g=-\Delta_g+\frac{n-2}{4(n-1)}R_g\) is the conformal Laplacian. For \(n=3\),
   \[
   P_1^{S^3_R}=-\Delta+\frac{3}{4R^2},
   \qquad
   R_{S^3_R}=\frac6{R^2},\qquad
   \text{conformal coupling }\frac{R}{6}=\frac1{R^2}.
   \tag{1.10}
   \]
   The distinction between the three-dimensional conformal Laplacian \(3/(4R^2)\) and the four-dimensional conformally coupled static-cylinder shift \(1/R^2\) is important below.

We denote by \(\Pi_\ell\) the orthogonal projection onto degree-\(\ell\) spherical harmonics.

### 1.4 Dimensional analysis and the slicing scale

Let length have dimension \(L\). Then
\[
[L_g]=L^{-2},\qquad [L_g^\alpha]=L^{-2\alpha},\qquad
[P_\alpha^g]=L^{-2\alpha}.
\tag{1.11}
\]
A second time derivative in a metric theory has dimension \(L^{-2}\). Therefore an expression
\[
\partial_t^2\Phi+L_g^\alpha\Phi
\tag{1.12}
\]
can be dimensionally consistent for arbitrary \(\alpha\) only after introducing a dimensionful coefficient \(\mu^{2\alpha-2}\),
\[
\partial_t^2\Phi+\mu^{2\alpha-2}L_g^\alpha\Phi=0,
\tag{1.13}
\]
or after working with a dimensionless time coordinate. At \(\alpha=1\) no new scale is needed. If \(\mu\) is chosen as a curvature scale \(R^{-1}\) in a static model, it is harmless; in a dynamical FLRW background any fixed \(\mu\) or choice such as \(a(t)^{-1}\) selects a slicing/scale, and under a constant rescaling \(g\mapsto c^2g\), \(L_g^\alpha\mapsto c^{-2\alpha}L_g^\alpha\), whereas the time-derivative term scales as \(c^{-2}\). This elementary scaling fact already separates \(\alpha=1\) from fractional powers.

Unless explicitly restored, we set \(R=1\) and use a dimensionless time \(\tau\); physical frequencies on \(S^3_R\) are recovered by multiplying by \(R^{-1}\). Whenever a dimensionful scale is needed it is stated.

---

## 2. Exact spectrum and the locality threshold

### Theorem 2.1 (spectrum, heat trace, and locality on round spheres)

Let \(n\ge2\), \(R>0\), \(\alpha>0\).

1. The spectral fractional Laplacian \(L_{S^n_R}^\alpha\) has eigenvalues
   \[
   \Lambda_{\ell,\alpha}(R)
   =\left(\frac{\ell(\ell+n-1)}{R^2}\right)^{\alpha}
   \tag{2.1}
   \]
   with multiplicities \(d_\ell^{(n)}\) in (1.1), and annihilates constants.
2. On \(S^3_R\), writing \(m=\ell+1\ge1\), its spectrum is
   \[
   \Lambda_{m,\alpha}(R)
   =\left(\frac{m^2-1}{R^2}\right)^{\alpha},
   \qquad \text{multiplicity }m^2.
   \tag{2.2}
   \]
   The heat trace \(Z_R(t)=\operatorname{Tr}e^{-tL_{S^3_R}^\alpha}\) is, for \(t>0\),
   \[
   Z_R(t)=\sum_{m=1}^{\infty}m^2
   \exp\!\left[-\frac{t}{R^{2\alpha}}(m^2-1)^\alpha\right].
   \tag{2.3}
   \]
   At \(\alpha=1\), with \(\theta(u)=\sum_{j\in\mathbb Z}e^{-uj^2}\),
   \[
   Z_R(t)=-\frac12 e^{t/R^2}\,\theta'\!\left(\frac{t}{R^2}\right)
   \quad\text{on }S^3_R .
   \tag{2.4}
   \]
3. \(L_{S^n_R}^\alpha\) is a local differential operator if and only if
   \(\alpha\in\mathbb N=\{1,2,\dots\}\). In that case it has order \(2\alpha\).
   If \(\alpha\notin\mathbb N\), it is a nonlocal positive self-adjoint
   pseudodifferential operator of order \(2\alpha\) (in particular its
   Schwartz kernel is not supported on the diagonal).

#### Proof

Part 1 is immediate from (1.1) and (1.5). Part 2 substitutes (1.2). For (2.4), the zeros \(m=0\) contribute zero to the theta derivative:
\[
-\theta'\!\left(\frac{t}{R^2}\right)
=2\sum_{m=1}^\infty m^2e^{-(t/R^2)m^2}.
\]
Multiplying by \(\frac12e^{t/R^2}\) gives (2.3) at \(\alpha=1\).

For part 3, if \(\alpha=m\in\mathbb N\), then \(L^\alpha=(L)^m\) is the \(2m\)-th power of the Laplace–Beltrami operator, a local differential operator of order \(2m\). Conversely, suppose \(L_{S^n_R}^\alpha\) were a scalar local differential operator. On a connected symmetric space the algebra of \(SO(n+1)\)-invariant scalar differential operators is generated by the Laplacian, so every such operator is a polynomial \(Q(L)\). Its eigenvalue on degree \(\ell\) is therefore a polynomial in \(\ell\). But (2.1) gives
\[
Q(\ell(\ell+n-1))=\left(\frac{\ell(\ell+n-1)}{R^2}\right)^\alpha
\tag{2.5}
\]
for every \(\ell\ge0\). If \(2\alpha\notin\mathbb N\), the right side is not polynomial. If \(2\alpha\in\mathbb N\) but \(\alpha\notin\mathbb N\), the asymptotic expansion
\[
\ell^{2\alpha}\left(1+\frac{n-1}{\ell}\right)^\alpha
\tag{2.6}
\]
has infinitely many nonzero powers of \(1/\ell\) (the binomial expansion does not terminate), so it cannot be a polynomial in \(\ell\). Hence \(\alpha\in\mathbb N\). Non-local differential operators do not exist; for fractional \(\alpha\) the operator is pseudodifferential of order \(2\alpha\), and it is not local. \(\square\)

**Remark 2.2.** At every integer \(\alpha=m>1\) the operator \(L^m\) is local but has order \(2m>2\). Only \(\alpha=1\) gives a local second-order elliptic spatial operator, which is the order occurring in a second-order hyperbolic wave equation. This is the first sharp order threshold.

---

## 3. Conformal covariance: direct obstruction and shifted-spectral rigidity

### 3.1 A direct obstruction for every \(\alpha\neq n/2\)

### Theorem 3.1 (constant-mode obstruction)

Let \(n\ge2\), \(\Omega\in C^\infty(S^n_R)\) be positive and nonconstant, and put \(g'=\Omega^2g_R\). Then the spectral fractional Laplacian \(L^\alpha\) on conformal metrics **cannot** satisfy the conformal covariance law (1.7) for any \(\alpha>0\), \(\alpha\neq n/2\).

#### Proof

Assume that for every metric \(g\) in the conformal class the assignment \(A_g:=L_g^\alpha\) obeys
\[
A_{g'}\varphi=\Omega^{-(n/2+\alpha)}
A_g\!\left(\Omega^{n/2-\alpha}\varphi\right),
\qquad g'=\Omega^2g.
\tag{3.1}
\]
For the spectral operator on connected \(S^n_R\), every constant function lies in the kernel:
\[
A_{g'}1=L_{g'}^\alpha1=0.
\]
Putting \(\varphi=1\) in (3.1) gives
\[
L_{g_R}^\alpha\left(\Omega^{\,n/2-\alpha}\right)=0.
\tag{3.2}
\]
The kernel of \(L_{g_R}^\alpha\) consists only of constants. Since \(n/2-\alpha\ne0\) and \(\Omega>0\) is nonconstant, \(\Omega^{n/2-\alpha}\) is nonconstant, a contradiction. \(\square\)

**Explicit witness.** On \(S^3_1\) take \(\alpha=1/2\), \(\Omega=1+\varepsilon x_4\) with \(|\varepsilon|<1\), and let \(x_4\) be a degree-one spherical harmonic. Then \(n/2-\alpha=1\), and since \(L_{S^3}x_4=3x_4\),
\[
L_{S^3}^{1/2}\!\left(\Omega^{1}\right)
=\varepsilon\sqrt3\,x_4\ne0.
\tag{3.3}
\]
So (3.2) fails already on the linear harmonic.

The remaining critical case is \(\alpha=n/2\), where the exponent \(n/2-\alpha\) vanishes. Here the constant test is vacuous and we need the spherical conformal spectrum.

### 3.2 Shifted spectral powers: exact rigidity

Motivated by (1.9), one may ask whether a curvature shift of the Laplacian can restore a conformal fractional power:
\[
P_\alpha^{S^n_1}\stackrel{?}{=}(L_{S^n_1}+c)^\alpha .
\tag{3.4}
\]

### Theorem 3.2 (only \(\alpha=1/2\) and \(\alpha=1\))

Fix \(n\ge2\) and \(\alpha>0\). Suppose there is a constant \(c\in\mathbb R\) such that
\[
\left(\ell(\ell+n-1)+c\right)^\alpha
=
\frac{\Gamma\!\left(\ell+\frac n2+\alpha\right)}
     {\Gamma\!\left(\ell+\frac n2-\alpha\right)}
\tag{3.5}
\]
for all sufficiently large integers \(\ell\). Then
\[
\alpha\in\left\{\frac12,\,1\right\},
\tag{3.6}
\]
and the shift is uniquely
\[
c=
\begin{cases}
\dfrac{(n-1)^2}{4}, & \alpha=\dfrac12,\\[1.2ex]
\dfrac{n(n-2)}4, & \alpha=1.
\end{cases}
\tag{3.7}
\]
Conversely, both identities hold exactly for all \(\ell\ge0\) (with the reciprocal-gamma convention at poles):
\[
P_{1/2}^{S^n_1}
=\left(L_{S^n_1}+\frac{(n-1)^2}{4}\right)^{1/2},
\qquad
P_1^{S^n_1}
=L_{S^n_1}+\frac{n(n-2)}4 .
\tag{3.8}
\]

#### Proof

Set
\[
z:=\ell+\frac{n-1}{2},\qquad
a:=\frac{n-1}{2},\qquad
b:=c-a^2 .
\tag{3.9}
\]
Then \(\ell(\ell+n-1)+c=z^2+b\). Put \(y=\ell+n/2=z+1/2\). Taking logarithms of (3.5),
\[
\log\Gamma(y+\alpha)-\log\Gamma(y-\alpha)
=\alpha\log(z^2+b)
\tag{3.10}
\]
at all large integer \(\ell\). Use the Stirling expansion
\[
\log\Gamma(Y)
=\left(Y-\frac12\right)\log Y-Y+\frac12\log(2\pi)
+\frac{1}{12Y}-\frac{1}{360Y^3}+\frac{1}{1260Y^5}+O(Y^{-7}).
\tag{3.11}
\]
Expanding the left and right sides of (3.10) in \(z^{-1}\), the logarithmic and \(z^0\) terms cancel and one obtains
\[
\log\Gamma(y+\alpha)-\log\Gamma(y-\alpha)
-\alpha\log(z^2+b)
=
-\frac{\alpha(4\alpha^2+12b-1)}{12}\,z^{-2}
+\frac{\alpha(-48\alpha^4+40\alpha^2+240b^2-7)}{480}\,z^{-4}
+O(z^{-6}).
\tag{3.12}
\]
Because (3.10) holds for all sufficiently large integers \(\ell\to\infty\), the coefficients of \(z^{-2}\) and \(z^{-4}\) must vanish. The first gives
\[
b=\frac{1-4\alpha^2}{12}.
\tag{3.13}
\]
Substituting this into the \(z^{-4}\) coefficient and multiplying by \(480/\alpha\) (valid since \(\alpha>0\)) gives
\[
-48\alpha^4+40\alpha^2+240b^2-7
=-\frac{16}{3}(\alpha-1)(\alpha+1)(2\alpha-1)(2\alpha+1)
=0.
\tag{3.14}
\]
With \(\alpha>0\), this forces \(\alpha\in\{\tfrac12,1\}\). Equation (3.13) gives \(b=0\) for \(\alpha=\tfrac12\) and \(b=-\tfrac14\) for \(\alpha=1\), hence (3.7).

Conversely, at \(\alpha=\tfrac12\),
\[
p_{1/2}(\ell)
=\frac{\Gamma\!\left(\ell+\frac{n+1}2\right)}
       {\Gamma\!\left(\ell+\frac{n-1}2\right)}
=\ell+\frac{n-1}{2},
\]
and squaring gives \((L+(n-1)^2/4)^{1/2}\). At \(\alpha=1\), (1.9) gives the second identity. \(\square\)

### Corollary 3.3 (classification on round spheres)

1. Among all \(0<\alpha\le n/2\) away from gamma poles, the unshifted spectral power \(L_{S^n_1}^\alpha\) equals the conformally covariant operator \(P_\alpha^{S^n_1}\) only for
   \[
   (n,\alpha)=(2,1),
   \tag{3.15}
   \]
   where both equal the ordinary Laplacian \(-\Delta_{S^2}\).
2. Even allowing an arbitrary constant curvature shift, equality of the spherical eigenvalues holds only at \(\alpha=1/2\) or \(\alpha=1\), with the shifts (3.7). For \(n=3\), neither shifted equality yields an unshifted spectral power: \(c=1\) at \(\alpha=1/2\), \(c=3/4\) at \(\alpha=1\).
3. In particular, on \(S^3\) no fractional spectral power, shifted or not, is conformally covariant away from the classical order \(\alpha=1\) (and at \(\alpha=1\) even the required shift \(3/4\) is nonzero).

#### Proof

By (1.9) and (3.8), an unshifted equality requires \(c=0\). For \(\alpha=1/2\), \(c=(n-1)^2/4\) vanishes only for \(n=1\), excluded. For \(\alpha=1\), \(c=n(n-2)/4\) vanishes for \(n=2\) (and \(n=0\)). To exclude all other \(\alpha\), use classical uniqueness: an \(SO(n+1)\)-invariant conformally covariant operator of order \(2\alpha\) on the round sphere is a scalar multiple of \(P_\alpha\); normalizing the positive principal symbol makes the scalar \(1\), so its eigenvalues must be (1.8). Then Theorem 3.2 excludes all \(\alpha\notin\{\tfrac12,1\}\), and \(c=0\) leaves only \((n,\alpha)=(2,1)\). \(\square\)

### Corollary 3.4 (completion of the critical no-go)

For \(n\ge3\), the spectral fractional Laplacian \(L_g^\alpha\) does not satisfy conformal covariance with the weights of an order-\(2\alpha\) operator for any \(\alpha>0\) (excluding poles). For \(\alpha\ne n/2\) this is Theorem 3.1 without any spectral classification. At \(\alpha=n/2\), Theorem 3.2 excludes equality with the unique spherical conformal operator because \(n/2\ge3/2\notin\{1/2,1\}\). The exceptional pair \((n,\alpha)=(2,1)\) is genuine: in spatial dimension two, \(P_1=-\Delta\) equals the spectral Laplacian.

**Consequence for constraints.** In the York–Lichnerowicz conformal method on a three-dimensional slice, conformal covariance of the operator acting on the conformal factor is what makes the constraint equation independent of the chosen representative in a conformal class. Corollary 3.4 says that no spectral fractional Laplacian \(L_g^\alpha\) supplies such a constraint operator on \(S^3\). The genuine conformal operator \(P_\alpha^g\) can be used instead, but only in the positivity range established next. This is a statement about covariance of the spatial constraint operator, not a construction of a generally covariant replacement of Einstein's equations.

---

## 4. Sharp positivity and stability thresholds

### Theorem 4.1 (sign of conformal powers on \(S^n\))

Let \(n\ge2\) and \(\alpha>0\), away from the poles
\(\alpha\in\{n/2+\ell+k:\ell\ge0,\ k=0,1,2,\dots\}\). Then:

1. If \(0<\alpha<n/2\), every eigenvalue \(p_\alpha(\ell)\) is strictly positive.
2. If \(\alpha=n/2\), with reciprocal-gamma normalization,
   \[
   p_{n/2}(0)=0,\qquad p_{n/2}(\ell)>0\quad(\ell\ge1).
   \tag{4.1}
   \]
3. If \(\alpha>n/2\), there exists an integer \(\ell\ge0\) with
   \[
   p_\alpha(\ell)<0.
   \tag{4.2}
   \]
   Explicitly, if \(\beta:=\alpha-n/2\notin\mathbb Z\), put
   \(\ell=\lfloor\beta\rfloor\); then
   \(\ell+\frac n2-\alpha=-(\beta-\lfloor\beta\rfloor)\in(-1,0)\),
   where the Gamma function is negative while the numerator is positive.
   If \(\beta\in\mathbb Z\), a denominator pole occurs at \(\ell=\beta\)
   (and at neighboring integers), so the gamma-ratio operator is not a
   finite self-adjoint operator on smooth spherical harmonics.

Consequently the quadratic form
\[
Q_\alpha(\varphi):=\int_{S^n_1}\overline{\varphi}\,
P_\alpha^{S^n_1}\varphi\,dV
\tag{4.3}
\]
is positive definite for \(0<\alpha<n/2\), positive semidefinite with one-dimensional kernel of constants at \(\alpha=n/2\), and indefinite for every admissible \(\alpha>n/2\).

In particular, the sharp conformal positivity/stability threshold is
\[
\boxed{\ \alpha\le\frac n2\ }
\tag{4.4}
\]
which is \(\alpha\le3/2\) in spatial dimension \(3\) and \(\alpha\le1\) in spatial dimension \(2\).

#### Proof

The numerator \(\Gamma(\ell+n/2+\alpha)\) is positive for all \(\ell\ge0,\alpha>0\). The denominator argument is
\[
z_\ell=\ell+\frac n2-\alpha.
\]
If \(0<\alpha<n/2\), then \(z_\ell>0\) for all \(\ell\ge0\), so \(\Gamma(z_\ell)>0\). If \(\alpha=n/2\), \(z_0=0\) gives the reciprocal-gamma zero and \(z_\ell=\ell>0\) for \(\ell\ge1\). If \(\alpha>n/2\), set \(\beta=\alpha-n/2\). For noninteger \(\beta\), \(z_{\lfloor\beta\rfloor}\in(-1,0)\), and \(\Gamma\) is negative there, giving (4.2). If \(\beta\in\mathbb Z\), \(z_{\lfloor\beta\rfloor}=0\), a pole. \(\square\)

### Corollary 4.2 (instability of a conformal-wave model on the static cylinder)

On the unit Einstein static cylinder \(\mathbb R_\tau\times S^n_1\), consider the separated equation
\[
\partial_\tau^2 u+P_\alpha^{S^n_1}u=0 .
\tag{4.5}
\]
Away from poles it has modes \(u(\tau,x)=e^{i\omega\tau}Y_\ell(x)\) with
\(\omega^2=p_\alpha(\ell)\).

- For \(0<\alpha\le n/2\), all modes are stable (oscillatory or static), and the conserved quadratic energy is positive semidefinite.
- For \(\alpha>n/2\) admissible, the mode \(\ell=\lfloor\alpha-n/2\rfloor\) has \(p_\alpha(\ell)<0\), so (4.5) admits the exact exponentially growing/decaying solution
  \[
  u_\pm(\tau,x)
  =\exp\!\left(\pm\sqrt{|p_\alpha(\ell)|}\,\tau\right)Y_\ell(x).
  \tag{4.6}
  \]
  On \(S^n_R\), with the scale-normalized physical time, the growth rate is \(R^{-1}\sqrt{|p_\alpha(\ell)|}\).

### Remark 4.3 (contrast with spectral powers)

For the spectral power on the same cylinder,
\[
\partial_\tau^2u+L_{S^n_1}^\alpha u=0,
\tag{4.7}
\]
all eigenvalues are \((\lambda_\ell)^\alpha\ge0\), so there is no such exponential instability for any \(\alpha>0\), and the conserved energy
\[
E_\alpha(u)=\frac12\int_{S^n_1}
\left(|\partial_\tau u|^2+\overline{u}L_{S^n_1}^\alpha u\right)dV
\tag{4.8}
\]
is nonnegative. Thus positivity of the quadratic energy is much weaker than conformal covariance, and the conformal family pays for its covariance with a finite interval of allowed positivity.

---

## 5. Exact Green kernel and solvable fractional potential on \(S^3\)

### Theorem 5.1 (conformal Green kernel)

Let \(n\ge2\), \(0<\alpha<n/2\), and \(R>0\). On \(S^n_R\), \(P_\alpha\) is invertible. With respect to the Riemannian volume measure \(dV_g\), its Green function is
\[
G_{\alpha,R}(x,y)
=
\frac{\Gamma\!\left(\frac n2-\alpha\right)}
     {4^\alpha\pi^{n/2}\Gamma(\alpha)}
\left(2R\sin\frac{d(x,y)}{2R}\right)^{2\alpha-n},
\qquad x\ne y .
\tag{5.1}
\]
Equivalently, in terms of chordal distance \(|x-y|\),
\[
G_{\alpha,R}(x,y)
=
\frac{\Gamma\!\left(\frac n2-\alpha\right)}
     {4^\alpha\pi^{n/2}\Gamma(\alpha)}
\,|x-y|^{2\alpha-n}.
\tag{5.2}
\]
The constant is strictly positive. Hence for any non-negative source
\(\rho\ge0\) not identically zero, the unique solution of
\[
P_\alpha^{S^n_R}u=\rho
\tag{5.3}
\]
is pointwise nonnegative.

For \(n=3\), \(\alpha=1\), this reduces to the exact GR-order conformal potential
\[
G_{1,R}(x,y)
=\frac{1}{8\pi R\sin\!\big(d(x,y)/(2R)\big)}.
\tag{5.4}
\]
For \(n=2\) and \(n=3\), the endpoints \(\alpha=1\) and \(\alpha=3/2\)
respectively are the critical logarithmic endpoints where
\(\Gamma(n/2-\alpha)\) has a pole.

#### Proof

On \(\mathbb R^n\) the standard fractional Laplacian \((-\Delta)^\alpha\), \(0<\alpha<n/2\), has fundamental solution
\[
G_\alpha^{\mathbb R^n}(z)
=C_{n,\alpha}|z|^{2\alpha-n},\qquad
C_{n,\alpha}
=\frac{\Gamma(n/2-\alpha)}{4^\alpha\pi^{n/2}\Gamma(\alpha)}.
\tag{5.5}
\]
Use stereographic projection from the north pole of \(S^n_1\) to
\(\mathbb R^n\). Write \(z,w\in\mathbb R^n\) for the stereographic coordinates of \(x,y\). The round metric is
\[
g_{S^n_1}=\Omega^2\delta,\qquad
\Omega(z)=\frac{2}{1+|z|^2}.
\tag{5.6}
\]
The conformal covariance (1.7) applied to the Green equation gives the density transformation
\[
G^{S^n_1}(z,w)
=\Omega(z)^{-n/2+\alpha}\Omega(w)^{-n/2+\alpha}
G_\alpha^{\mathbb R^n}(z-w).
\tag{5.7}
\]
Indeed, if \(U(z)=G^{S}(z,w)\) is a density for \(dV_{S}\), then
\(H(z)=\Omega(z)^{n/2-\alpha}U(z)\) satisfies
\[
P_\alpha^{\delta}H
=\Omega^{n/2+\alpha-n}\delta(z-w),
\]
so \(H(z)=G^{\mathbb R}_\alpha(z-w)\Omega(w)^{n/2-\alpha}\), giving (5.7).
The chordal distance satisfies
\[
|x-y|=|z-w|\sqrt{\Omega(z)\Omega(w)}
\tag{5.8}
\]
(equivalently (1.4)). Substitution in (5.7) cancels the conformal factors and yields (5.2). For radius \(R\), \(P_{\alpha}^{S^n_R}=R^{-2\alpha}P_\alpha^{S^n_1}\) and scaling gives (5.1). The singular coefficient agrees with (5.5), so the difference between the true Green function and (5.1) is smooth away from the pole; both solve the same equation with the same singularity, and invertibility follows from Theorem 4.1, so they coincide.

For a consistency check in \(n=3\), integrating (5.1) against the constant density should give \(1/p_\alpha(0)\). With \(dV=4\pi\sin^2\theta\,d\theta\) on \(S^3_1\),
\[
\int_0^\pi 4\pi\sin^2\theta\,
G_{\alpha,1}(\theta)\,d\theta
=
\int_0^\pi4\pi\sin^2\theta\,
C_{3,\alpha}(2\sin(\theta/2))^{2\alpha-3}\,d\theta .
\]
Putting \(\theta=2u\) and using the beta integral gives
\[
\int_{S^3_1}G_{\alpha,1}(\theta)\,dV
=
\frac{\Gamma\!\left(\frac32-\alpha\right)}
     {\Gamma\!\left(\frac32+\alpha\right)}
=\frac{1}{p_\alpha(0)},
\tag{5.9}
\]
in exact agreement with solving \(P_\alpha u=1\) by the constant
\(u=1/p_\alpha(0)\). \(\square\)

**Explicit point-source solvable model.** On \(S^3_R\), \(0<\alpha<3/2\), a point source of total scalar charge \(q\) at \(y\) has the exact potential
\[
u(x)=\frac{q\,\Gamma\!\left(\frac32-\alpha\right)}
 {4^\alpha\pi^{3/2}\Gamma(\alpha)}
 \left(2R\sin\frac{d(x,y)}{2R}\right)^{2\alpha-3}.
\tag{5.10}
\]
At \(\alpha=1\) this is \(q/(8\pi R\sin(d/2R))\), the three-dimensional conformal point potential. For \(0<\alpha<1\) it is more singular at the source \((r^{-(3-2\alpha)})\) and decays more slowly with distance, but remains positive. It gives a genuinely solvable fractional Poisson constraint on a closed constant-curvature slice.

The spectral operator has no comparable closed-form Green kernel; its inverse eigenvalues are
\([\ell(\ell+n-1)]^{-\alpha}\) and are not conformally covariant by Corollary 3.4. In particular, for \(\ell=0\) the spectral inverse is not defined on constants without subtracting the mean, while \(P_\alpha\) is invertible for \(0<\alpha<n/2\).

---

## 6. Instantaneous tails and finite propagation

### Theorem 6.1 (noninteger fractional order defeats finite propagation on a static sphere)

Consider on the dimensionless static cylinder \(\mathbb R_\tau\times S^n_1\), \(n\ge2\),
\[
\partial_\tau^2u+L_{S^n_1}^\alpha u=0,
\qquad
u(0,x)=f(x),\quad \partial_\tau u(0,x)=0,
\tag{6.1}
\]
with \(f\in C^\infty(S^n_1)\) supported in a proper open ball \(B\). Suppose \(\alpha\notin\mathbb N\). Then there exists a test function \(\psi\in C_c^\infty(S^n_1\setminus\overline B)\) such that
\[
\left.\frac{d^2}{d\tau^2}\langle u(\tau,\cdot),\psi\rangle\right|_{\tau=0}
=-\langle L^\alpha f,\psi\rangle\ne0,
\tag{6.2}
\]
where the pairing is with respect to \(dV\). Consequently \(u(\tau,\cdot)\) is not supported in any fixed compact neighborhood of \(\operatorname{supp}f\) for all sufficiently small \(\tau>0\): for every finite propagation speed \(C\) there are data whose support leaves the cone \(d(x,\operatorname{supp}f)\le C|\tau|\) immediately.

#### Proof

Because \(L^\alpha\) is self-adjoint and positive,
\[
u(\tau)=\cos(\tau L^{\alpha/2})f
\tag{6.3}
\]
is the unique \(C^\infty\) spatial solution, and \(f\in C^\infty\) implies \(L^\alpha f\in C^\infty\). Thus \(\tau\mapsto u(\tau)\) is \(C^2\) at \(\tau=0\), with
\[
u(0)=f,\qquad u_{\tau\tau}(0)=-L^\alpha f.
\tag{6.4}
\]
By Theorem 2.1, for \(\alpha\notin\mathbb N\) the Schwartz kernel of \(L^\alpha\) is not supported on the diagonal. By the Schwartz–Peetre kernel theorem for local operators, there exist two smooth functions with disjoint supports whose \(L^2\)-pairing under \(L^\alpha\) is nonzero. Since the sphere is homogeneous, translate such a pair so that the first function \(f\) is supported in the chosen ball \(B\) and the second is a test function \(\psi\in C_c^\infty(S^n_1\setminus\overline B)\); then \(\langle L^\alpha f,\psi\rangle\ne0\).

If finite propagation speed \(C\) held, then for \(0<|\tau|<d(\operatorname{supp}\psi,\operatorname{supp}f)/C\) the support of \(u(\tau)\) would remain at positive distance from \(\operatorname{supp}\psi\), so \(\langle u(\tau),\psi\rangle=0\) on an interval around \(0\). Its second derivative at \(0\) would then vanish, contradicting (6.2). \(\square\)

### Corollary 6.2 (order and propagation)

1. At \(\alpha=1\), \(L_{S^n_1}\) is the second-order Laplace–Beltrami operator. The equation (6.1) is a standard second-order normally hyperbolic equation on the static product; it has finite propagation speed \(1\) in the dimensionless cylinder metric. With a curvature-shift term \(c\,u\) of lower order, the same conclusion holds.
2. For every noninteger \(\alpha>0\), Theorem 6.1 gives immediate tails and excludes any finite propagation speed.
3. For integer \(\alpha=m\ge2\), \(L^m\) is local of order \(2m>2\). The principal symbol of \(\partial_\tau^2+L^m\) in local coordinates is \(|\xi|^{2m}\), independent of the time frequency \(\tau\); the equation is not a second-order hyperbolic equation. In a local Euclidean patch the dispersion is \(\omega=|\mathbf k|^m\), whose group velocity \(m|\mathbf k|^{m-1}\) is unbounded as \(|\mathbf k|\to\infty\), so high-frequency packets travel arbitrarily fast. Thus \(\alpha=1\) is the unique fractional power in this family with the standard finite-speed second-order propagation theorem.

The nonlocal tail statement is therefore strongest at noninteger orders, where it follows from a two-derivative distribution argument rather than from a WKB approximation.

---

## 7. Positivity-preserving heat semigroups: threshold \(\alpha\le1\)

The elliptic positivity in Theorem 4.1 concerns the sign of the operator or quadratic form. A different notion is positivity preservation of the evolution semigroup.

### Proposition 7.1 (Markov positivity threshold)

Let \(n\ge2\), \(R>0\), \(\alpha>0\).

1. If \(0<\alpha\le1\), then \(e^{-tL^\alpha}\) is positivity preserving and Markovian; for every \(t>0\) it has a strictly positive integral kernel on \(S^n_R\times S^n_R\). Thus the fractional diffusion equation
   \[
   \partial_t\rho+L^\alpha\rho=0,\qquad \rho|_{t=0}\ge0
   \tag{7.1}
   \]
   preserves \(\rho\ge0\) and total mass.
2. If \(\alpha>1\), \(e^{-tL^\alpha}\) is not positivity preserving. At \(\alpha=2\) this can be checked exactly.

#### Proof for \(0<\alpha\le1\)

For \(0<\alpha<1\), the Bernstein representation of \(e^{-t x^\alpha}\) gives a probability measure \(f_{\alpha,t}(s)\,ds\) on \(s\ge0\) (the one-sided stable subordinator) such that
\[
e^{-t x^\alpha}=\int_0^\infty e^{-sx}f_{\alpha,t}(s)\,ds .
\tag{7.2}
\]
Therefore, by the spectral theorem,
\[
e^{-tL^\alpha}
=\int_0^\infty e^{-sL}f_{\alpha,t}(s)\,ds .
\tag{7.3}
\]
On a connected compact Riemannian manifold the ordinary heat kernel \(K_s(x,y)\) of \(e^{-sL}\) is strictly positive for every \(s>0\) (strong maximum principle / Hopf–Krein). Integrating against \(f_{\alpha,t}\ge0\) shows that \(e^{-tL^\alpha}\) has a strictly positive kernel. The case \(\alpha=1\) is the ordinary heat semigroup. \(\square\)

#### Failure for \(\alpha>1\)

The generator \(A=-L^\alpha\) of a positivity-preserving (strongly continuous, Feller) semigroup must satisfy the positive maximum principle:
\[
f(p)=\max_{S^n_R}f\ge0
\quad\Longrightarrow\quad
(Af)(p)\le0,
\qquad\text{i.e.}\qquad
(L^\alpha f)(p)\ge0.
\tag{7.4}
\]
Courrège's characterization of generators of Feller semigroups forces the order of a scalar elliptic generator to be at most \(2\). Since \(L^\alpha\) has order \(2\alpha>2\), no positivity-preserving semigroup can have generator \(-L^\alpha\).

For \(\alpha=2\) there is an exact elementary witness on \(S^2\). Let \(z=\cos\theta\in[-1,1]\) and
\[
f(z)=4+2z-z^2.
\tag{7.5}
\]
Then \(1\le f\le5\), with global maximum \(f(1)=5\) at the north pole. Since on zonal functions on \(S^2\)
\[
Lf(z)=-(1-z^2)f''(z)+2zf'(z),
\tag{7.6}
\]
one computes exactly
\[
Lf(z)=-2(z-1)(3z+1),\qquad
L^2f(z)=-4(9z^2-2z-3).
\tag{7.7}
\]
At the north pole,
\[
f(1)=5,\qquad Lf(1)=0,\qquad L^2f(1)=-16<0.
\tag{7.8}
\]
Thus \(f\) has a positive global maximum at the north pole while
\(L^2f<0\) there, violating (7.4). Hence \(e^{-tL^2}\) is not positivity preserving. \(\square\)

**Interpretation.** The locality threshold is \(\alpha=1\), conformal covariance can only be recovered at \(\alpha=1/2,1\) (and unshifted only at \(n=2,\alpha=1\)), and Markov positivity has threshold \(\alpha\le1\). These are independent obstructions; none is a claim that fractional operators are physically excluded, only that certain GR-derived properties cannot be simultaneously retained.

---

## 8. Constant-curvature cosmological and static models

### 8.1 Einstein static cylinder

The Einstein static universe has metric
\[
ds^2=-dt^2+R^2d\Omega_3^2
=R^2(-d\tau^2+d\Omega_3^2),\qquad \tau=\frac{t}{R}.
\tag{8.1}
\]
On the unit dimensionless cylinder we can compare the spectral and conformal fractional mode equations exactly.

#### (a) Spectral equation

For
\[
\partial_\tau^2u+L_{S^3_1}^\alpha u=0,
\tag{8.2}
\]
separation into spherical harmonics gives
\[
u(t,\Omega)=\sum_{\ell,m}A_{\ell m}
e^{\pm i\omega_{\ell,\alpha}\tau}Y_{\ell m}(\Omega),
\qquad
\omega_{\ell,\alpha}
=[\ell(\ell+2)]^{\alpha/2},\qquad \ell\ge1,
\tag{8.3}
\]
while the \(\ell=0\) mode is a free static zero mode. Every
\(\omega_{\ell,\alpha}\in\mathbb R\), and the energy (4.8) is nonnegative for every \(\alpha>0\). If a dimensionful scale is inserted as in (1.13), all dimensionless frequencies in (8.3) are multiplied by \(R^{-1}\).

At \(\alpha=1\) this is the minimally coupled massless wave equation on the Einstein static cylinder, with frequencies
\(\omega_{\ell,1}=\sqrt{\ell(\ell+2)}\). For comparison, the four-dimensional conformally coupled massless wave operator on (8.1) is
\[
-\Box_{4}+\frac{R_4}{6}
=\partial_t^2-\Delta_{S^3_R}+\frac{1}{R^2}
=\frac1{R^2}\left(\partial_\tau^2+L_{S^3_1}+1\right),
\tag{8.4}
\]
because \(R_4=6/R^2\). Its frequencies are
\[
\omega_{\ell}^{\mathrm{conf}}
=\sqrt{\ell(\ell+2)+1}=\ell+1,
\tag{8.5}
\]
the equally spaced spectrum associated with the conformal compactification of Minkowski space. Notice the shift \(1/R^2\) here, versus \(3/(4R^2)\) in the three-dimensional conformal Laplacian \(P_1^{S^3_R}\) of (1.10). This is a concrete check of the conformal-weight/dimension distinction and shows why one may not identify the spatial conformal fractional operator with a four-dimensional wave operator without matching weights.

#### (b) Conformal fractional equation

For
\[
\partial_\tau^2u+P_\alpha^{S^3_1}u=0,
\tag{8.6}
\]
the squared frequencies are \(p_\alpha(\ell)\):
\[
p_\alpha(\ell)
=\frac{\Gamma(\ell+\frac32+\alpha)}
       {\Gamma(\ell+\frac32-\alpha)}.
\tag{8.7}
\]
By Theorem 4.1, (8.6) is stable for \(0<\alpha\le3/2\), whereas for every admissible \(\alpha>3/2\) an explicit mode has negative squared frequency and grows as
\[
u(\tau,\Omega)\propto
e^{\pm\sqrt{|p_\alpha(\ell_*)|}\tau}Y_{\ell_*}(\Omega),
\qquad
\ell_*=\lfloor\alpha-3/2\rfloor
\quad(\alpha-3/2\notin\mathbb Z).
\tag{8.8}
\]
Exact numerical examples verified by the script are:
- \(\alpha=1.6\): \(p_{1.6}(0)=-0.2056486293\ldots\), growth rate \(0.45348498\ldots\);
- \(\alpha=2.7\): \(p_{2.7}(0)>0\) but \(p_{2.7}(1)=-5.5965065\ldots\), growth rate \(2.36569367\ldots\).
Thus stability does not simply alternate at the constant mode; the theorem locates the first negative mode exactly.

### 8.2 Closed FLRW and de Sitter slicing

Closed FLRW metrics are
\[
ds^2=-dt^2+a(t)^2d\Omega_3^2 .
\tag{8.9}
\]
Closed de Sitter space of curvature radius \(\ell\) has the exact solution
\[
a(t)=\ell\cosh\frac t\ell,\qquad
\Lambda=\frac3{\ell^2},
\tag{8.10}
\]
which is a maximally symmetric solution of Einstein's equations. At each time the spatial slice is \(S^3_{a(t)}\), so the intrinsic spectral operator satisfies
\[
L_{S^3_{a(t)}}^\alpha
=a(t)^{-2\alpha}L_{S^3_1}^\alpha .
\tag{8.11}
\]

### Proposition 8.1 (zero-mode and scale obstructions in homogeneous slices)

1. For every \(\alpha>0\), the spectral fractional operator
   \(L_{S^3_{a(t)}}^\alpha\) annihilates spatial constants. Consequently, in any equation in which the fractional spatial term enters only as \(L_{S^3_{a(t)}}^\alpha\), the homogeneous sector—and hence the background scale factor in a homogeneous minisuperspace truncation—is untouched by that term. Any change of the background Friedmann/Raychaudhuri dynamics must come from a fractional time operator or from coupling to inhomogeneous modes, not from a spectral fractional spatial Laplacian.
2. The operator scales as \(a^{-2\alpha}\), whereas a second time derivative scales as \(t^{-2}\). A dimensionally homogeneous second-order-in-time equation needs the factor in (1.13). Choosing \(\mu=1/a(t)\) turns \(a(t)^{2\alpha-2}L_{S^3_{a(t)}}^\alpha\) into \(a(t)^{-2}L_{S^3_1}^\alpha\), of the same length dimension as the ordinary spatial Laplacian, but this choice uses the cosmic scale factor and therefore a chosen foliation. A constant \(\mu\) preserves scale homogeneity at the price of an extra fixed length scale. Neither option is forced by diffeomorphism invariance.
3. Under a constant rescaling \(g\mapsto c^2g\), only \(\alpha=1\) preserves the same scaling exponent as a second-order spacetime operator. Thus any claim that a fractional spatial power replaces the covariant spatial d'Alembertian in a generally covariant second-order metric theory must either fix \(\alpha=1\) or introduce additional non-geometric structure (a preferred scale, foliation, or base point).

This proposition is an exact structural statement. It does not rule out phenomenological fractional terms with an explicit scale; it identifies what such terms must carry.

### 8.3 Round two-spheres and the de Sitter static patch

The de Sitter static-patch metric (curvature radius \(\ell\)) is
\[
ds^2=-\left(1-\frac{r^2}{\ell^2}\right)dt^2
+\left(1-\frac{r^2}{\ell^2}\right)^{-1}dr^2+r^2d\Omega_2^2,
\qquad 0<r<\ell,\quad d\Omega_2^2=d\theta^2+\sin^2\theta\,d\varphi^2 .
\tag{8.12}
\]
Each cohomogeneity sphere \(r=\mathrm{const}\) is a round \(S^2_r\). On it, the \(n=2\) specialization of our results gives
\[
\text{spectral:}\quad
\Lambda_{\ell,\alpha}(r)=\frac{[\ell(\ell+1)]^\alpha}{r^{2\alpha}},
\quad d_\ell=2\ell+1,
\tag{8.13}
\]
versus
\[
\text{conformal:}\quad
\Lambda^{P}_{\ell,\alpha}(r)
=\frac1{r^{2\alpha}}
\frac{\Gamma(\ell+1+\alpha)}{\Gamma(\ell+1-\alpha)} .
\tag{8.14}
\]
At \(\alpha=1\) both reduce to \(\ell(\ell+1)/r^2\), since \(n=2\) is the exceptional conformal case (Corollary 3.3). For \(0<\alpha<1\), the conformal eigenvalues are strictly positive; at \(\alpha=1\) the constant mode is zero; for \(1<\alpha<2\) the constant conformal eigenvalue is negative, while the spectral one remains positive. This gives an explicit sharp contrast on de Sitter horizon cross-sections: the spectral and conformal fractional angular operators agree only at the GR order \(\alpha=1\).

---

## 9. What fractional calculus can and cannot contribute here

The exact results above separate robust mathematical constructions from incompatible requirements.

### Can be done consistently

1. **Intrinsic spectral operators on a fixed foliation.** \(L_g^\alpha\) is a canonical, self-adjoint, elliptic pseudodifferential operator on a closed spatial slice for every \(\alpha>0\). Its spectrum on constant-curvature spheres is explicit (Theorem 2.1), its energy form is positive (4.8), and negative modes are absent in the spectral equation (8.2).
2. **Conformally covariant fractional operators.** The Branson/GJMS family \(P_\alpha^g\) is genuinely conformally covariant for \(0<\alpha<n/2\), has an exact positive Green kernel on \(S^n_R\) (Theorem 5.1), and yields exact positive point-source potentials (5.10) on \(S^3\). At \(\alpha=1/2\) and \(\alpha=1\), it is even a shifted spectral power on round spheres (Theorem 3.2).
3. **Stable fractional static models in a sharp range.** On \(S^3\), the conformal equation (8.6) is stable precisely for \(\alpha\le3/2\) (Theorem 4.1 and Corollary 4.2); the positivity-preserving heat equation (7.1) is valid precisely for \(\alpha\le1\) (Proposition 7.1). The Green kernel is positive precisely for \(\alpha<3/2\) on \(S^3\).
4. **Exact solvable models.** The mode equations (8.2), (8.6), the point-source potential (5.10), and the closed de Sitter background (8.10) are exact and can be checked mode by mode.

### Cannot be done (obstructions)

1. **No conformal covariance from an unshifted spectral power.** On \(S^3\) no \(\alpha>0\) makes \(L_g^\alpha\) conformally covariant; on general \(S^n\), the only unshifted equality is \(n=2,\alpha=1\), and even allowing a constant curvature shift only \(\alpha=1/2,1\) work (Theorems 3.1–3.2 and Corollaries 3.3–3.4).
2. **No scale-free fitting to second-order GR dynamics.** Except at \(\alpha=1\), \(L_g^\alpha\) has scaling dimension \(2\alpha\), not \(2\); an additional scale/slicing is unavoidable (Section 1.4 and Proposition 8.1).
3. **No positivity of the conformal operator beyond the dimension threshold.** Every \(\alpha>n/2\) has a negative mode; on \(S^3\) every \(\alpha>3/2\) gives exact exponential instability in (8.6) (Theorem 4.1).
4. **No Markov positivity beyond \(\alpha=1\).** The semigroup \(e^{-tL^\alpha}\) preserves positive densities only for \(\alpha\le1\); \(\alpha>1\) violates the positive maximum principle, with the exact \(\alpha=2\) counterexample (7.5)–(7.8).
5. **No finite propagation for noninteger spectral fractional order.** Nonlocality of the operator forces an immediate second-time-derivative tail for compactly supported data (Theorem 6.1). Integer powers above one are local but of spatial order \(>2\) and are not second-order hyperbolic; only \(\alpha=1\) has the classical finite-speed second-order propagation theorem.
6. **No modification of homogeneous FLRW/minisuperspace dynamics by spectral spatial fractional powers.** Such operators annihilate constants (Proposition 8.1(1)).

These statements do not claim that fractional terms are physically impossible. They state exactly which properties can coexist and identify the scale, order, positivity and covariance that any proposed construction must sacrifice or supply.

---

## 10. Computational verification

The script `verify_fractional_sphere.py` uses `sympy` and `mpmath` (50-digit precision) and produced the saved output `verification_output.txt`. It verifies:

1. multiplicities and eigenvalues for \(S^2,S^3\), including the \(m\)-parametrization (1.2);
2. the theta-function heat-trace identity (2.4) numerically to \(>40\) digits;
3. exact conformal identities at \(\alpha=1\) and \(\alpha=1/2\), and tables comparing spectral and conformal eigenvalues for \(\alpha=0.5,0.7,1,1.5,1.6,2.0\);
4. the symbolic Stirling expansion (3.12), the roots \(\alpha=1/2,1\), and the shifts (3.7); numerical residual tables confirming that \(\alpha=0.7\) does not fit any constant shift while \(\alpha=0.5,1\) do;
5. the explicit direct covariance witness \(L_{S^3}^{1/2}(1+\varepsilon x_4)=\varepsilon\sqrt3 x_4\);
6. the sign patterns of \(p_\alpha(\ell)\) for \(n=2,3\), including negative modes at \(n=3,\alpha=1.6,2.7\);
7. the Green integral identity (5.9) at several \(\alpha\in(0,3/2)\) to machine precision;
8. the exact \(\alpha=2\) maximum-principle counterexample \(f=4+2z-z^2\), \(L^2f(\text{north})=-16\);
9. the stable/unstable mode rates of the Einstein cylinder model.

All assertions in the script passed.

---

## 11. Open points

1. **Lorentzian spectral powers of the full d'Alembertian.** This report treats spatial operators on fixed static slices. Defining a curved Lorentzian functional calculus for \((-\Box_g)^\alpha\) on general globally hyperbolic manifolds, with a covariant Hadamard parametrix, remains substantially different: the relevant wave front set/support properties are already constrained by the flat-spacetime no-go results, but the curved global construction and renormalization are not settled here.
2. **Non-round and inhomogeneous slices.** The exact gamma eigenvalues and Green formula use constant curvature. On general conformally flat or asymptotically flat slices, conformal fractional operators still exist locally, but positivity of their Green functions and constraint solvability require further analysis; a companion direction `d6` in this swarm treats radial fractional Lichnerowicz data on \(\mathbb R^3\), which is distinct from the round-sphere classification here.
3. **Nonlinear fractional constraints and constraint algebra.** Theorem 5.1 gives exact positive Green kernels for linear \(P_\alpha\) Poisson equations. The full nonlinear fractional Yamabe/Lichnerowicz equation, its solution compactness, and the momentum constraint with fractional operators have not been analyzed here; nor is it claimed that such an equation reproduces the ADM constraint algebra or Bianchi identities.
4. **Propagation for integer powers \(\alpha=m\ge2\).** For noninteger orders we have a fully rigorous immediate-tail contradiction. For integer \(m\ge2\) the local higher-order equation is not second-order hyperbolic; a detailed distributional analysis of its tails on spheres (stationary-phase sum over high harmonics) would quantify them explicitly but is not needed for the obstruction stated here.
5. **Heat-semigroup positivity for \(1<\alpha<\infty\) beyond Courrège.** The exact counterexample was given at \(\alpha=2\); the general exclusion for \(\alpha>1\) uses the classical Courrège maximum-principle/order theorem. An elementary direct maximum-principle witness for every noninteger \(\alpha>1\) on \(S^n\) would be desirable but is not claimed.
6. **Physical viability.** No attempt is made here to claim a replacing theory of gravity. Any such proposal would have to address the scale in (1.13), foliation dependence, positivity ranges, causality, and the full nonlinear Bianchi/constraint structure simultaneously.

---

## Appendix A. Summary of sharp thresholds

\[
\begin{array}{c|c|c}
\text{property} & \text{operator/equation} & \text{sharp condition}\\ \hline
\text{local differential}
 & L_g^\alpha & \alpha\in\mathbb N\\
\text{second-order hyperbolic/locality}
 & L_g^\alpha & \alpha=1\\
\text{finite propagation (noninteger excluded)}
 & \partial_t^2+L_g^\alpha & \alpha=1\ \text{sufficient};\ \alpha\notin\mathbb N\ \text{impossible}\\
\text{unshifted conformal equality on }S^n
 & L^\alpha=P_\alpha & (n,\alpha)=(2,1)\\
\text{shifted conformal equality}
 & (L+c)^\alpha=P_\alpha & \alpha=\tfrac12\ (c=\tfrac{(n-1)^2}{4}),\ \alpha=1\ (c=\tfrac{n(n-2)}4)\\
\text{positive conformal operator}
 & P_\alpha^{S^n} & 0<\alpha\le n/2\\
\text{positive Green kernel on }S^3
 & P_\alpha^{S^3} & 0<\alpha<3/2\\
\text{Markov positivity}
 & e^{-tL^\alpha} & 0<\alpha\le1\\
\text{Einstein-cylinder conformal stability}
 & \partial_\tau^2+P_\alpha^{S^3} & 0<\alpha\le3/2
\end{array}
\]
