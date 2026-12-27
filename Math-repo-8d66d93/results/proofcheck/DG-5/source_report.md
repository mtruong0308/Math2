# Fractional Perimeter on Curved and Periodic Spaces: Integrability Thresholds, Exact Nonlocal Curvatures, and Topological Sign Reversal

**Member:** `m5` (swarm `smy3n6sgg`, direction `d2`)  
**Status:** self-contained derivation plus numerical checks. No physical replacement theory and no claim of priority in the literature are made. The elementary gamma-function identities below are re-derived in one fixed unnormalized convention; the sharp integrability/volume-growth statements, reflection results, and the comparison between Euclidean slabs and periodic slabs are the main differential-geometric conclusions used here.

---

## 1. Scope, conventions, and function spaces

Throughout, $(M,g)$ is a complete connected Riemannian $n$-manifold, $n\ge1$, with positive-definite metric, Riemannian volume $\mathrm{d}v_g$, and geodesic distance $d_g$. The signature is always Riemannian; no Lorentzian spaces or bundles are considered.

Fix a fractional parameter
$$
0<\alpha<1.
$$
The kernel used everywhere is the **unnormalized** geodesic kernel
$$
K_\alpha(x,y):=d_g(x,y)^{-n-\alpha}.
\tag{1.1}
$$
Some authors insert a positive $x$-independent constant $c_{n,\alpha}$; multiplying the kernel by $c_{n,\alpha}$ multiplies every perimeter and every mean curvature below by the same constant, and does not change any sign, finiteness statement, or symmetry argument. In the Euclidean literature the parameter $\alpha$ is often denoted $s$ in the fractional perimeter kernel $|x-y|^{-n-s}$. It is not the exponent $2s$ of the standard fractional Laplacian kernel $|x-y|^{-n-2s}$.

For a measurable set $E\subset M$, define the (possibly infinite) **fractional perimeter**
$$
P_\alpha(E;M)
:= \int_E\int_{M\setminus E} d_g(x,y)^{-n-\alpha}\,\mathrm{d}v_g(x)\,\mathrm{d}v_g(y).
\tag{1.2}
$$
When the integral is finite,
$$
P_\alpha(E;M)=\frac12\int_M\int_M
\bigl(\mathbf 1_E(x)-\mathbf 1_E(y)\bigr)^2K_\alpha(x,y)\,\mathrm{d}v_g(x)\,\mathrm{d}v_g(y).
\tag{1.3}
$$
For a measurable $\Omega\subset M$, the **regional fractional perimeter** relative to $\Omega$ is
$$
P_\alpha(E;\Omega)
:= \int_{E\cap\Omega}\int_{(M\setminus E)\cap\Omega}
K_\alpha(x,y)\,\mathrm{d}v_g(x)\,\mathrm{d}v_g(y).
\tag{1.4}
$$
On a noncompact manifold, (1.2) may be infinite; this is itself one of the geometric obstructions proved in Theorem 1 below.

If $\partial E$ is sufficiently smooth, the **nonlocal mean curvature** (fractional mean curvature) at $x\in\partial E$ is
$$
H_{\alpha,E}(x)
:= \operatorname{PV}_{\varepsilon\downarrow0}
\int_{M\setminus B^g_\varepsilon(x)}
\bigl(\mathbf 1_{E^c}(y)-\mathbf 1_E(y)\bigr)
d_g(x,y)^{-n-\alpha}\,\mathrm{d}v_g(y),
\tag{1.5}
$$
with the regional version obtained by restricting $y$ to $\Omega$ when $M$ is noncompact. The principal value is taken with geodesic balls centered at $x$; on a compact manifold and a $C^{1,1}$ boundary the limit exists (the local estimate in the proof of Theorem 3 and the standard cancellation of the odd leading singularity). The sign convention is chosen so that if $E_t$ expands in the outward normal direction with speed $\varphi\ge0$, then
$$
\left.\frac{d}{dt}\right|_{t=0}P_\alpha(E_t;M)
=\int_{\partial E}H_{\alpha,E}\,\varphi\,\mathrm{d}\sigma_g .
\tag{1.6}
$$
This is proved in Theorem 3.

**Admissible sets and variations.** For the local finiteness and first-variation statements, take $E$ with compactly contained $C^2$ (or $C^{1,1}$) boundary, or a finite-perimeter set treated at density points. For normal variations take $\varphi\in C_c^2(\partial E)$ supported away from any cutoff boundary of a regional domain. For compact manifolds no support restriction at infinity is needed. On noncompact warped spaces in Theorem 1, take $E=B_R(o)$ a geodesic ball and then truncate/regularize if necessary.

**Model spaces.**
- $\mathbb R^n$ has its Euclidean metric and distance $|x-y|$.
- $\mathbb S^n\subset\mathbb R^{n+1}$ is the unit round sphere, with $d_{\mathbb S^n}(x,y)=\arccos\langle x,y\rangle\in[0,\pi]$.
- $\mathbb T_L^n=(\mathbb R/L\mathbb Z)^n$ is the flat square torus; more generally any flat rectangular torus with one period $L$ in the last coordinate works in Corollary 5.
- The flat product cylinder is $\mathbb S^1_L\times\mathbb R^{n-1}$, with $\mathbb S^1_L$ of circumference $L$ in the last coordinate.
- $\mathbb H^n$ ($n\ge2$) is real hyperbolic space of sectional curvature $-1$ (or scaled curvature $-\kappa^2$); $\mathbb H^n$ has polar metric $\mathrm{d}r^2+\sinh^2 r\,g_{\mathbb S^{n-1}}$.
- A warped model space has metric $\mathrm{d}r^2+\psi(r)^2g_{\mathbb S^{n-1}}$ for large $r$, with positive smooth $\psi$.

---

## 2. Admissibility thresholds: local order and volume growth

The first obstruction is local and concerns boundary regularity; the second is global and depends on the volume growth of the ambient geometry.

### Theorem 1 (sharp local and far-field integrability thresholds)

Let $(M,g)$ be complete Riemannian of dimension $n\ge1$ and let $0<\alpha<1$ initially.

**(a) Local boundary threshold.** If $E\subset M$ has $C^{1}$ boundary and $x_0\in\partial E$, then under Fermi coordinates around $x_0$, the cross-boundary part of the double integral in (1.2) near $x_0$ is comparable to
$$
\int_0^\varepsilon\int_0^\varepsilon (u+v)^{-1-\alpha}\,\mathrm{d}u\,\mathrm{d}v.
\tag{2.1}
$$
Consequently this local part converges at a smooth boundary if and only if $\alpha<1$. At $\alpha=1$ it diverges logarithmically; for $\alpha>1$ it diverges like a negative power of the cutoff.

**(b) Far-field criterion in a warped model.** Let $n\ge2$ and let the exterior of $M$ be
$$
M\simeq (r_0,\infty)\times\mathbb S^{n-1},\qquad
g=\mathrm{d}r^2+\psi(r)^2g_{\mathbb S^{n-1}},
\quad \psi(r)>0.
\tag{2.2}
$$
Let $E=B_R(o)=\{r<R\}$ with $R>r_0$. Assume $0<\alpha<1$ so that the local boundary condition (a) holds. Then the full fractional perimeter $P_\alpha(B_R;M)$ is finite if and only if
$$
\int_{2R}^{\infty}\psi(r)^{n-1}r^{-n-\alpha}\,\mathrm{d}r<\infty.
\tag{2.3}
$$
In particular, if $\psi(r)\asymp r^\gamma$ as $r\to\infty$ for some $\gamma>0$, define the volume-growth exponent
$$
\beta:=1+(n-1)\gamma,
\qquad \operatorname{Vol}_g(B_R(o))\asymp R^\beta\quad(R\to\infty).
\tag{2.4}
$$
Then the sharp threshold is
$$
P_\alpha(B_R;M)<\infty
\quad\Longleftrightarrow\quad
\beta<n+\alpha.
\tag{2.5}
$$
At $\beta=n+\alpha$ the radial integral diverges logarithmically.

#### Proof

**(a)** Choose Fermi coordinates $(u,z)\in(-\varepsilon,\varepsilon)\times\mathbb R^{n-1}$ around $x_0$, with $u>0$ on one side of $\partial E$ and $u<0$ on the other. For $x=(u,z)$ with $u>0$ and $y=(v,w)$ with $v<0$, the metric and distance satisfy
$$
d_g(x,y)^2=(u-v)^2+|z-w|^2\bigl(1+O(\varepsilon+|\text{coordinates}|)\bigr).
$$
On a small coordinate ball, the singular part is comparable to the Euclidean kernel $(|z-w|^2+(u-v)^2)^{-(n+\alpha)/2}$. Integrating the tangential variable $z-w\in\mathbb R^{n-1}$ using formula (4.1) below gives a nonzero constant times $|u-v|^{-1-\alpha}$. Thus the local double integral is comparable to (2.1). Setting $a=u>0$, $b=-v>0$ and $r=a+b$, the measure of the triangle $\{a+b=r\}$ is $r$ for $0<r<\varepsilon$, so the singular part behaves as
$$
\int_0^\varepsilon r\cdot r^{-1-\alpha}\,\mathrm{d}r
=\int_0^\varepsilon r^{-\alpha}\,\mathrm{d}r,
$$
which converges exactly when $\alpha<1$. This proves (a).

**(b) Sufficiency.** Suppose (2.3) holds. Split $M$ into a compact neighborhood of $\overline{B_R(o)}$ and the region $r>2R$. On the compact part, the boundary singularity is integrable by (a); away from $\partial E$ and from the diagonal the kernel is bounded on compact sets. For $x\in B_R(o)$ and $y$ with $r=d_g(o,y)>2R$, the triangle inequality gives
$$
d_g(x,y)\ge r-d_g(x,o)\ge r-R\ge r/2.
$$
Hence
$$
\mathbf 1_{B_R}(x)\mathbf 1_{B_R^c}(y)d_g(x,y)^{-n-\alpha}
\le (r-R)^{-n-\alpha}.
$$
Integrating $y$ over the sphere of radius $r$ contributes the volume of $\mathbb S^{n-1}$ times $\psi(r)^{n-1}\mathrm{d}r$, and integrating $x$ over $B_R$ contributes the finite number $\operatorname{Vol}_g(B_R)$. The resulting majorant is proportional to
$$
\int_{2R}^{\infty}\psi(r)^{n-1}(r-R)^{-n-\alpha}\,\mathrm{d}r,
$$
which is equivalent to (2.3) at infinity.

**Necessity.** Choose a small ball $B_\delta(x_0)\subset B_R(o)$ of positive volume. For $x\in B_\delta(x_0)$ and $y$ at radius $r=d_g(o,y)>R+\delta$, we have $y\notin E$ and, by the triangle inequality,
$$
d_g(x,y)\le d_g(x,o)+r\le R+r\le 2r.
$$
Therefore
$$
d_g(x,y)^{-n-\alpha}\ge (R+r)^{-n-\alpha}\asymp r^{-n-\alpha}.
$$
Integrating over $x\in B_\delta(x_0)$ and over all directions at every radius $r>2R$ gives a lower bound proportional to
$$
\operatorname{Vol}_g(B_\delta(x_0))\int_{2R}^{\infty}\psi(r)^{n-1}r^{-n-\alpha}\,\mathrm{d}r.
$$
Thus divergence of (2.3) forces $P_\alpha(B_R;M)=\infty$.

If $\psi(r)\asymp r^\gamma$, then the integrand is comparable to $r^{(n-1)\gamma-n-\alpha}$. Its integral at infinity converges iff $(n-1)\gamma-n-\alpha<-1$, i.e.
$(n-1)\gamma<n+\alpha-1$, which is equivalent to $1+(n-1)\gamma<n+\alpha$. This proves (2.5). $\square$

### Corollary 2 (geometric consequences)

1. **Euclidean space.** For $\psi(r)=r$, $\beta=n<n+\alpha$ for every $\alpha>0$. Thus every smooth bounded set in $\mathbb R^n$ has finite $P_\alpha$, for every $0<\alpha<1$, as in the classical fractional-perimeter setting.
2. **Compact manifolds.** On compact $(\mathbb S^n,g)$ or any flat torus, there is no far-field tail, so a $C^2$ boundary has finite $P_\alpha$ exactly for $0<\alpha<1$.
3. **Hyperbolic space (complete obstruction).** On $\mathbb H^n$ ($n\ge2$) with curvature $-\kappa^2$, $\psi(r)=\kappa^{-1}\sinh(\kappa r)$ grows exponentially. Hence
$$
\int_{2R}^\infty \psi(r)^{n-1}r^{-n-\alpha}\,\mathrm{d}r
\asymp\int_{2R}^\infty e^{(n-1)\kappa r}r^{-n-\alpha}\,\mathrm{d}r=\infty
$$
for **every** $\alpha\in(0,1)$ and every $n\ge2$. Therefore even a geodesic ball in $\mathbb H^n$ has infinite full fractional perimeter for every admissible order. The pointwise integral defining $H_{\alpha,E}(x)$ at $x\in\partial B_R$ also diverges: on the fixed positive-measure angular sector of directions from $x$ making angle $\ge\pi/2$ with the inward radial direction, the hyperbolic law of cosines gives $d_g(o,y)>R$ and $d_g(x,y)=t$ for all large $t$, so the integral contains a positive multiple of
$\int_R^\infty\sinh^{n-1}(\kappa t)\,t^{-n-\alpha}\,\mathrm{d}t=\infty$.
4. **Sharp power-law warped models.** For any $n\ge2$, $\alpha\in(0,1)$ and any $\gamma>0$, there are smooth exterior metrics with $\psi(r)=r^\gamma$ for large $r$ for which $P_\alpha(B_R;M)$ is finite exactly when $1+(n-1)\gamma<n+\alpha$. Thus the exponent $n+\alpha$ cannot be improved without a growth assumption.

Corollary 2 explains why the notions (1.2) and (1.5) must be understood regionally in $\mathbb H^n$ unless an exponentially decaying kernel or a different normalization is used.

---

## 3. First variation, complement antisymmetry, and reflection-minimal hypersurfaces

### Theorem 3 (first variation on a Riemannian manifold)

Let $M$ be compact (or let $E$ be varied inside a compact regional domain $\Omega$ away from $\partial\Omega$), let $\partial E$ be $C^{1,1}$ (or $C^2$), and let $\nu$ be the outward unit normal. Let $\varphi\in C_c^2(\partial E)$ and let $E_t$ be the family obtained by pushing $\partial E$ a signed distance $t\varphi$ in the direction $\nu$; positive $\varphi$ expands $E$. Then
$$
\left.\frac{d}{dt}\right|_{t=0}P_\alpha(E_t;M)
=
\int_{\partial E}H_{\alpha,E}(x)\,\varphi(x)\,\mathrm{d}\sigma_g(x),
\tag{3.1}
$$
where $H_{\alpha,E}$ is given by (1.5).

#### Proof

First note that $H_{\alpha,E}(x)$ in (1.5) is well defined for a $C^{1,1}$ boundary and $\alpha<1$. In Fermi coordinates at $x$, write the boundary as $u=\psi(z)$ with $\psi(0)=0$, $\nabla\psi(0)=0$, and $|\psi(z)|=O(|z|^2)$ (a.e. for $C^{1,1}$). The flat part $\psi=0$ is odd under $u\mapsto-u$ and integrates to zero in the symmetric principal value. Replacing the boundary by $u=\psi(z)$ changes the integrand only on a normal interval of length $O(|z|^2)$; the absolute remainder is bounded near the origin by a constant times
$$
\int_{|z|<\delta}|\psi(z)|\,|z|^{-n-\alpha}\,\mathrm dz
=O\!\left(\int_0^\delta \rho^{n-2}\rho^2\rho^{-n-\alpha}\,\mathrm d\rho\right)
=O\!\left(\int_0^\delta \rho^{-\alpha}\,\mathrm d\rho\right)<\infty
$$
exactly when $\alpha<1$. Away from the diagonal the kernel is smooth on the compact manifold (or on the compact regional domain), and the far tail is absolutely integrable. Thus all subsequent cutoffs converge.

Write
$$
P_\alpha(E_t)=\frac12\int_M\int_M
\bigl(\chi_t(x)-\chi_t(y)\bigr)^2K_\alpha(x,y)\,\mathrm{d}v(x)\,\mathrm{d}v(y),
$$
with $\chi_t=\mathbf 1_{E_t}$. Formally differentiating and using symmetry of $K_\alpha$ gives
$$
P_\alpha'(0)
=2\int_M\dot\chi(x)\left[\int_M
\bigl(\chi(x)-\chi(y)\bigr)K_\alpha(x,y)\,\mathrm{d}v(y)\right]\mathrm{d}v(x).
\tag{3.2}
$$
Here $\dot\chi=\varphi\,\delta_{\partial E}$: on the boundary, expanding outward at speed $\varphi$ adds a layer of thickness $t\varphi$, so the distributional derivative of the indicator is the surface measure weighted by $\varphi$. To justify (3.2), delete from the double integral the tube $\{d_g(x,y)<\varepsilon\}\cup\{d_g(x,\partial E)<\varepsilon\}\cup\{d_g(y,\partial E)<\varepsilon\}$ and pass to the limit. On the region between boundaries and away from the diagonal, dominated convergence applies. The singular local contribution is estimated as in Theorem 1(a): after tangential integration it is an integral of $\varphi(x)(u+v)^{-1-\alpha}$ with the odd leading term cancelling under the symmetric geodesic-ball principal value; the remaining even part is integrable for $\alpha<1$. The cutoffs around the diagonal converge to the principal value in (1.5).

Restricting (3.2) to $x\in\partial E$, the boundary value is fixed to the symmetric average $\chi(x)=1/2$: changing it by a constant $c$ changes the inner integral by $c\int_{M\setminus B^g_\varepsilon(x)}K_\alpha(x,y)\,\mathrm dv(y)\sim c\,\varepsilon^{-\alpha}/\alpha$, which diverges as $\varepsilon\downarrow0$. With $\chi|_{\partial E}=1/2$, $\chi=0$ on $E^c$ and $\chi=1$ on $E$, we have
$$
2\left(\frac12-\chi(y)\right)
=\mathbf 1_{E^c}(y)-\mathbf 1_E(y).
$$
Thus (3.2) becomes (3.1). The sign is positive: a convex Euclidean ball has $H_{\alpha}>0$ (Theorem 7) and expanding it increases $P_\alpha$ because $P_\alpha(B_R)\propto R^{m-\alpha}$ with $m-\alpha>0$. $\square$

### Proposition 4 (antisymmetry and isometry covariance)

Wherever the quantities are defined:

1. $P_\alpha(M\setminus E;M)=P_\alpha(E;M)$.
2. $H_{\alpha,M\setminus E}(x)=-H_{\alpha,E}(x)$ for $x\in\partial E$.
3. If $\Phi\in\operatorname{Isom}(M,g)$, then
$$
P_\alpha(\Phi E;M)=P_\alpha(E;M),\qquad
H_{\alpha,\Phi E}(\Phi x)=H_{\alpha,E}(x).
\tag{3.3}
$$
4. If an isometry $\Phi$ maps $E$ to $M\setminus E$ and fixes a point $x\in\partial E$, then $H_{\alpha,E}(x)=0$.

#### Proof

(1) is symmetry of the double integral. (2) follows by exchanging $\mathbf 1_E$ and $\mathbf 1_{E^c}$ in (1.5). (3) follows from isometry invariance of $d_g$, $\mathrm{d}v_g$, and the surface measures. For (4), combine (2) and (3):
$$
H_{\alpha,E}(x)
=H_{\alpha,\Phi E}(\Phi x)
=H_{\alpha,M\setminus E}(x)
=-H_{\alpha,E}(x),
$$
so $2H_{\alpha,E}(x)=0$. $\square$

### Corollary 5 (exact reflection-minimal examples and topology dependence)

1. **Equatorial spheres in $\mathbb S^n$.** Let $E=\{x\in\mathbb S^n:x_{n+1}>0\}$. Reflection in the equator swaps $E$ and its complement and fixes the equator pointwise. Hence
$$
H_{\alpha,E}\equiv0\quad\text{on }\mathbb S^{n-1}=\{x_{n+1}=0\}.
\tag{3.4}
$$
2. **Half-slabs on a flat torus.** Let $\mathbb T_L^n=(\mathbb R/L\mathbb Z)^n$ with flat metric and let
$$
E=\{x\in\mathbb T_L^n:0<x_n<L/2\}.
\tag{3.5}
$$
The map $x_n\mapsto -x_n\pmod L$ is an isometry, swaps $E$ and $\mathbb T_L^n\setminus E$, and fixes both boundary components $x_n=0$ and $x_n=L/2$ pointwise. Therefore
$$
H_{\alpha,E}\equiv0\quad\text{on both boundary tori }\{x_n=0\}\cup\{x_n=L/2\}.
\tag{3.6}
$$
3. **Half-slabs on a flat product cylinder.** The same conclusion holds for
$E=\{(x_n,z)\in\mathbb S^1_L\times\mathbb R^{n-1}:0<x_n<L/2\}$: the reflection $x_n\mapsto -x_n\pmod L$ gives $H_{\alpha,E}=0$. Here the integral in (1.5) converges absolutely at tangential infinity because the transverse space is $\mathbb R^{n-1}$ and the kernel has order $n+\alpha$.
4. **Hyperbolic totally geodesic hyperplanes, regionally.** Let $\Sigma\subset\mathbb H^n$ be a totally geodesic $\mathbb H^{n-1}$ and let $\Omega$ be a geodesic ball centered on $\Sigma$ (or any bounded reflection-symmetric domain). Reflection across $\Sigma$ preserves $\Omega$, swaps the two halves of $E\cap\Omega$, and fixes $\Sigma\cap\Omega$. Hence the regional nonlocal curvature relative to $\Omega$ vanishes on $\Sigma\cap\Omega$. By Corollary 2, the full unregionalized hyperbolic curvature is not defined by an absolutely convergent integral.

Because the Euclidean flat slab of width $L>0$ has strictly positive nonlocal mean curvature (Theorem 7),
$$
H_{\alpha}^{\mathbb R^n\text{-slab}}(L)
=\frac{2C_{n,1,\alpha}}{\alpha}L^{-\alpha}>0,
\tag{3.7}
$$
while the periodic half-slab (3.6) has $H_{\alpha}=0$, the value of $H_\alpha$ is **not** determined by the local flatness of the boundary or by its classical mean curvature. Periodic identification in one normal direction changes the sign/vanishing of the nonlocal curvature. This is a topological/global effect invisible to ordinary second fundamental form data.

---

## 4. Exact Euclidean models

We now evaluate the nonlocal mean curvature and fractional perimeter on slabs, balls, and cylinders. All formulas use the unnormalized kernel (1.1).

### Lemma 6 (tangential Gaussian-gamma integral)

For an integer $q\ge0$, real $A>0$, and real $\beta>q/2$,
$$
\int_{\mathbb R^q}\bigl(A^2+|z|^2\bigr)^{-\beta}\,\mathrm{d}z
=
\pi^{q/2}\frac{\Gamma(\beta-q/2)}{\Gamma(\beta)}\,A^{q-2\beta}.
\tag{4.1}
$$
For $q=0$ the left side is $A^{-2\beta}$ and the formula is the identity $1=1$.

#### Proof

Using the Gaussian integral or polar coordinates in $\mathbb R^q$, write $|z|=\rho$ and set $t=\rho^2/A^2$. Then
$$
\int_{\mathbb R^q}(A^2+|z|^2)^{-\beta}\mathrm dz
=\frac{2\pi^{q/2}}{\Gamma(q/2)}
\int_0^\infty (A^2+\rho^2)^{-\beta}\rho^{q-1}\,d\rho.
$$
The substitution $t=\rho^2/A^2$ produces
$$
\frac{\pi^{q/2}}{\Gamma(q/2)}A^{q-2\beta}
B\!\left(\frac q2,\beta-\frac q2\right)
=\pi^{q/2}\frac{\Gamma(\beta-q/2)}{\Gamma(\beta)}A^{q-2\beta},
$$
which is (4.1). $\square$

### Theorem 7 (exact fractional mean curvature and perimeter of slabs, balls, and cylinders)

For $1\le m\le n$, set
$$
C_{n,m,\alpha}
:=\pi^{(n-m)/2}\frac{\Gamma\bigl((m+\alpha)/2\bigr)}
{\Gamma\bigl((n+\alpha)/2\bigr)}.
\tag{4.2}
$$

**(a) Slabs in $\mathbb R^n$.** Let $n\ge1$ and
$E=R^{n-1}\times(0,L)$. Define the density per unit tangential $(n-1)$-volume. Then
$$
P_{\mathrm{slab}}(L)
=\frac{2C_{n,1,\alpha}}{\alpha(1-\alpha)}\,L^{1-\alpha},
\qquad
H_{\mathrm{slab}}(L)
=\frac{2C_{n,1,\alpha}}{\alpha}\,L^{-\alpha}.
\tag{4.3}
$$
In particular $H_{\mathrm{slab}}(L)>0$ for every $L>0$ and every $0<\alpha<1$.

**(b) Balls in $\mathbb R^m$.** Let $B_R^m\subset\mathbb R^m$ be the open Euclidean ball of radius $R>0$. Its nonlocal mean curvature is constant on $\partial B_R^m$ and equals
$$
H_{m,\alpha}^{\mathrm{ball}}(R)
:=
\frac{2^{1-\alpha}\pi^{(m-1)/2}\Gamma\bigl(\frac{1-\alpha}{2}\bigr)}
{\alpha\,\Gamma\bigl(\frac{m-\alpha}{2}\bigr)}\,R^{-\alpha}.
\tag{4.4}
$$
Its fractional perimeter is
$$
P_{m,\alpha}(B_R^m)
=
\frac{2\pi^{m/2}}{\Gamma(m/2)}
\frac{H_{m,\alpha}^{\mathrm{ball}}(1)}{m-\alpha}\,
R^{m-\alpha}.
\tag{4.5}
$$
Equivalently, writing $\omega_{m-1}=2\pi^{m/2}/\Gamma(m/2)$ for the area of $\mathbb S^{m-1}$,
$$
P_{m,\alpha}(B_R^m)
=\frac{\omega_{m-1}H_{m,\alpha}^{\mathrm{ball}}(1)}{m-\alpha}\,R^{m-\alpha}.
\tag{4.5'}
$$

**(c) Cylinders in $\mathbb R^n$.** Let $1\le m\le n-1$ and
$$
\mathcal C_{m,R}:=B_R^m\times\mathbb R^{n-m}\subset\mathbb R^n.
\tag{4.6}
$$
Then the nonlocal mean curvature is constant along $\partial\mathcal C_{m,R}$ and equals
$$
H_{n,m,\alpha}^{\mathrm{cyl}}(R)
=C_{n,m,\alpha}\,H_{m,\alpha}^{\mathrm{ball}}(R)
=
\frac{2^{1-\alpha}\pi^{(n-1)/2}
\Gamma\!\left(\frac{1-\alpha}{2}\right)
\Gamma\!\left(\frac{m+\alpha}{2}\right)}
{\alpha\,\Gamma\!\left(\frac{m-\alpha}{2}\right)
\Gamma\!\left(\frac{n+\alpha}{2}\right)}
R^{-\alpha}.
\tag{4.7}
$$
For $m=n$ formula (4.7) reduces to the ball formula (4.4). The fractional perimeter per unit axial $(n-m)$-volume is
$$
P^{\mathrm{cyl}}_{n,m,\alpha}(R)
=C_{n,m,\alpha}\,P_{m,\alpha}(B_R^m).
\tag{4.8}
$$
For $m=1$, (4.8) is the slab formula (4.3) with width $L=2R$.

#### Proof

**(a)** Integrating first over the tangential difference $w-z\in\mathbb R^{n-1}$ using (4.1) with $q=n-1$, $A=|u-v|$ and $\beta=(n+\alpha)/2$ gives
$$
\int_{\mathbb R^{n-1}}\bigl(|u-v|^2+|w-z|^2\bigr)^{-(n+\alpha)/2}\mathrm dw
=C_{n,1,\alpha}|u-v|^{-1-\alpha}.
$$
Thus the perimeter density is
$$
C_{n,1,\alpha}
\left[
\int_0^L\int_{-\infty}^0(u-v)^{-1-\alpha}\,\mathrm dv\,\mathrm du
+\int_0^L\int_L^\infty(v-u)^{-1-\alpha}\,\mathrm dv\,\mathrm du
\right].
$$
For fixed $u\in(0,L)$, the first inner integral is $u^{-\alpha}/\alpha$ and the second is $(L-u)^{-\alpha}/\alpha$. Therefore
$$
P_{\mathrm{slab}}(L)
=\frac{C_{n,1,\alpha}}{\alpha}
\int_0^L\bigl(u^{-\alpha}+(L-u)^{-\alpha}\bigr)\,\mathrm du
=\frac{2C_{n,1,\alpha}}{\alpha(1-\alpha)}L^{1-\alpha}.
$$
Differentiating with respect to the width $L$ (equivalently, applying first variation while moving one face) gives
$P_{\mathrm{slab}}'(L)=2C_{n,1,\alpha}L^{-\alpha}/\alpha$, which is the value of $H_{\mathrm{slab}}$ on the face. Directly from (1.5) at the upper face $x_n=L$, tangential integration gives the signed normal integral
$$
C_{n,1,\alpha}\left[
\int_L^\infty(v-L)^{-1-\alpha}\mathrm dv
+\int_{-\infty}^0(L-v)^{-1-\alpha}\mathrm dv
-\int_0^L(L-v)^{-1-\alpha}\mathrm dv
\right].
$$
The divergent cutoff terms near $v=L$ in the first and third integrals cancel; the finite part of the first is $0$, the third contributes $+L^{-\alpha}/\alpha$ after subtraction of its cutoff divergence, and the second (the opposite slab face at $v<0$) contributes another $L^{-\alpha}/\alpha$. Their sum is $2L^{-\alpha}/\alpha$, giving the same value (4.3).

**(b)** By rotational and scaling symmetry it suffices to compute at $p=Re_1$ and then set $R=1$. For $y=p+\rho\omega$ with $\omega\in\mathbb S^{m-1}$ and $\rho>0$, the Euclidean ball condition $|p+\rho\omega|\le R$ is
$$
R^2+2R\rho\omega_1+\rho^2\le R^2
\quad\Longleftrightarrow\quad
\rho\le -2R\omega_1 \quad(\omega_1<0).
$$
Let $\rho_0(\omega):=\max(-2R\omega_1,0)$. Along a ray of direction $\omega$, the signed complement-minus-interior contribution with radial cutoff $\varepsilon$ is
$$
\begin{cases}
\varepsilon^{-\alpha}/\alpha, & \rho_0\le\varepsilon,\\[2mm]
\dfrac{2\rho_0^{-\alpha}-\varepsilon^{-\alpha}}{\alpha}, & \rho_0>\varepsilon.
\end{cases}
$$
Integrating over $\mathbb S^{m-1}$ and letting $\varepsilon\downarrow0$, the $\varepsilon^{-\alpha}$ terms on the two hemispheres cancel because $\mathbb S^{m-1}$ has equal hemispheres under $\omega_1\mapsto-\omega_1$. (For finite $\varepsilon$ the branch $\rho_0\le\varepsilon$, i.e.\ $-2R\omega_1\le\varepsilon$, leaves a cap of angular measure $O(\varepsilon)$ carrying $\varepsilon^{-\alpha}/\alpha$; its contribution is $O(\varepsilon^{1-\alpha})\to0$ since $\alpha<1$, and for $m=1$ the cap is absent for small $\varepsilon$.) What remains is
$$
H_{m,\alpha}^{\mathrm{ball}}(R)
=\frac{2}{\alpha}(2R)^{-\alpha}
J_m,\qquad
J_m:=\int_{\{\omega\in\mathbb S^{m-1}:\omega_1<0\}}
(-\omega_1)^{-\alpha}\,\mathrm d\sigma(\omega).
\tag{4.9}
$$
For $m=1$, $\mathbb S^0=\{\pm1\}$ and $J_1=1$. For $m\ge2$, integrating in $u=-\omega_1\in(0,1)$ gives
$$
J_m=\omega_{m-2}\int_0^1 u^{-\alpha}(1-u^2)^{(m-3)/2}\,\mathrm du,
\qquad
\omega_{m-2}=\frac{2\pi^{(m-1)/2}}{\Gamma((m-1)/2)}.
$$
With $t=u^2$ this is
$$
J_m=\frac{\omega_{m-2}}{2}
B\!\left(\frac{1-\alpha}{2},\frac{m-1}{2}\right)
=\pi^{(m-1)/2}\frac{\Gamma((1-\alpha)/2)}
{\Gamma((m-\alpha)/2)}.
\tag{4.10}
$$
For $m=1$ the same final gamma expression holds because the numerator and denominator both contain $\Gamma((1-\alpha)/2)$. Inserting (4.10) into (4.9) yields
$$
H_{m,\alpha}^{\mathrm{ball}}(R)
=\frac{2}{\alpha}(2R)^{-\alpha}\pi^{(m-1)/2}
\frac{\Gamma((1-\alpha)/2)}{\Gamma((m-\alpha)/2)}
=
\frac{2^{1-\alpha}\pi^{(m-1)/2}\Gamma((1-\alpha)/2)}
{\alpha\Gamma((m-\alpha)/2)}R^{-\alpha},
$$
which is (4.4).

For the perimeter, scaling $y=Rx$ gives
$P_{m,\alpha}(B_R^m)=R^{m-\alpha}P_{m,\alpha}(B_1^m)$: the two volume factors give $R^{2m}$ and the kernel gives $R^{-m-\alpha}$, hence $R^{m-\alpha}$. Differentiate in $R$:
$$
\frac{d}{dR}P_{m,\alpha}(B_R^m)
=\frac{m-\alpha}{R}P_{m,\alpha}(B_R^m).
$$
On the other hand, first variation Theorem 3 for the radial expansion with speed $1$ gives
$$
\frac{d}{dR}P_{m,\alpha}(B_R^m)
=\int_{\partial B_R^m}H_{m,\alpha}^{\mathrm{ball}}(R)\,\mathrm d\sigma
=\omega_{m-1}R^{m-1}H_{m,\alpha}^{\mathrm{ball}}(R).
$$
Equating and using $H_{m,\alpha}^{\mathrm{ball}}(R)=H_{m,\alpha}^{\mathrm{ball}}(1)R^{-\alpha}$ yields
$P_{m,\alpha}(B_R^m)=\omega_{m-1}H_{m,\alpha}^{\mathrm{ball}}(1)R^{m-\alpha}/(m-\alpha)$,
since $m-\alpha>0$ and the integration constant vanishes as $R\downarrow0$. This proves (4.5).

**(c)** At a boundary point $p=(p',0)$ of $\mathcal C_{m,R}$ with $p'\in\partial B_R^m$, write $y=(y',z)$ with $y'\in\mathbb R^m$, $z\in\mathbb R^{n-m}$. The indicator condition $y\in\mathcal C_{m,R}$ depends only on $y'\in B_R^m$. Integrating first over $z\in\mathbb R^{n-m}$ using Lemma 6 with $q=n-m$ and $\beta=(n+\alpha)/2$ gives
$$
\int_{\mathbb R^{n-m}}\bigl(|p'-y'|^2+|z|^2\bigr)^{-(n+\alpha)/2}\mathrm dz
=C_{n,m,\alpha}|p'-y'|^{-m-\alpha}.
$$
Hence
$$
H_{n,m,\alpha}^{\mathrm{cyl}}(R)
=C_{n,m,\alpha}
\int_{\mathbb R^m}\bigl(\mathbf 1_{B_R^m}(y')^c-\mathbf 1_{B_R^m}(y')\bigr)
|p'-y'|^{-m-\alpha}\,\mathrm dy'
=C_{n,m,\alpha}H_{m,\alpha}^{\mathrm{ball}}(R).
$$
Inserting (4.4) gives (4.7). For the perimeter density, integrate the axial difference first in the same way and then integrate over $x',y'\in\mathbb R^m$; this gives $C_{n,m,\alpha}P_{m,\alpha}(B_R^m)$. Translational invariance in the $z$-directions identifies this with the quantity per unit axial volume (obtained for instance by replacing the axial factors by very long flat tori and passing to the limit). This proves (4.8). $\square$

### Theorem 8 (sharp transverse-dimension transition as $\alpha\to1^-$)

Fix $n\ge2$ and $R>0$, and let $\mathcal C_{m,R}=B_R^m\times\mathbb R^{n-m}$ with $1\le m\le n$. Write
$$
\Gamma_n^{\!*}:=\frac{\pi^{(n-1)/2}}{\Gamma((n+1)/2)}.
\tag{4.11}
$$
Then:

1. For $m=1$ (parallel slabs), the unnormalized fractional mean curvature has a finite one-sided limit:
$$
\lim_{\alpha\to1^-}H_{n,1,\alpha}^{\mathrm{cyl}}(R)
=\frac{\Gamma_n^{\!*}}{R}.
\tag{4.12}
$$
2. For $m\ge2$ (genuinely curved cylinders and balls), $H$ diverges like $(1-\alpha)^{-1}$, with
$$
\lim_{\alpha\to1^-}(1-\alpha)\,H_{n,m,\alpha}^{\mathrm{cyl}}(R)
=(m-1)\frac{\Gamma_n^{\!*}}{R}.
\tag{4.13}
$$
The classical sum of principal curvatures of $\partial\mathcal C_{m,R}$ is $(m-1)/R$ (zero when $m=1$). Thus the unnormalized boundary integral has a sharp change at transverse dimension $m=1$: for $m=1$ it stays finite as $\alpha\uparrow1$ and retains a nonzero slab-interaction residue even though the classical mean curvature vanishes; for $m\ge2$ its leading divergence is proportional to classical mean curvature.

#### Proof

For $m=1$, formula (4.7) has $\Gamma((m-\alpha)/2)=\Gamma((1-\alpha)/2)$ and cancels:
$$
H_{n,1,\alpha}^{\mathrm{cyl}}(R)
=\frac{2^{1-\alpha}\pi^{(n-1)/2}\Gamma((1+\alpha)/2)}
{\alpha\,\Gamma((n+\alpha)/2)}\,R^{-\alpha}.
\tag{4.14}
$$
Letting $\alpha\uparrow1$ gives $2^0\pi^{(n-1)/2}\Gamma(2)/[1\cdot\Gamma((n+1)/2)]R^{-1}=\Gamma_n^{\!*}/R$.

For $m\ge2$, use $\Gamma(z)\sim1/z$ as $z\to0$, i.e.
$$
(1-\alpha)\Gamma\!\left(\frac{1-\alpha}{2}\right)\longrightarrow2
\qquad(\alpha\uparrow1).
$$
In (4.7), all other factors tend to finite nonzero limits:
$$
2^{1-\alpha}\to1,\quad
\frac{\Gamma((m+\alpha)/2)}{\Gamma((m-\alpha)/2)}
\to\frac{\Gamma((m+1)/2)}{\Gamma((m-1)/2)}
=\frac{m-1}{2},\quad
\Gamma\!\left(\frac{n+\alpha}{2}\right)\to\Gamma\!\left(\frac{n+1}{2}\right).
$$
Multiplying the $(1-\alpha)$ factor into the divergent gamma gives a factor $2$ times $(m-1)/2$, hence (4.13). $\square$

**Remark (normalization).** If one inserts the usual $(1-\alpha)$-dependent renormalization before taking $\alpha\to1$, the local curvature of a curved boundary survives, whereas the flat boundary's classical curvature is zero. What cannot be removed is the absolute divergence of the unnormalized integral for $m\ge2$ and its absence for $m=1$, nor the nonlocal residue (4.12).

### Corollary 9 (topological sign reversal)

For every $n\ge1$, $L>0$, and $0<\alpha<1$:

- In $\mathbb R^n$, the slab $E=R^{n-1}\times(0,L)$ has
$H_{\alpha,E}>0$ on both faces by (4.3).
- On the flat torus $\mathbb T_L^n$ (or on the flat cylinder $\mathbb S^1_L\times\mathbb R^{n-1}$), the half-slab $E=\{0<x_n<L/2\}$ has
$H_{\alpha,E}=0$ on both faces by Corollary 5.

Both sets have boundary components that are locally isometric totally geodesic hyperplanes, with classical mean curvature zero. The difference is entirely caused by the global identification $x_n\sim x_n+L$, which turns translation by $L/2$ into an isometry exchanging the two phases. This is an explicit counterexample to any claim that a "flat boundary forces zero fractional mean curvature" or that the local second fundamental form determines $H_{\alpha,E}$.

---

## 5. Geodesic balls on round spheres: an exact sign threshold at the equator

On compact constant-curvature spheres the full fractional perimeter is finite and no closed gamma evaluation is available for arbitrary geodesic radii because the geodesic kernel is $\arccos^{-n-\alpha}$. Nevertheless, the sign of the nonlocal mean curvature is determined exactly by a spherical-triangle comparison.

### Theorem 10 (sign threshold for geodesic balls in $\mathbb S^n$)

Let $n\ge2$ and let $B_r(q)\subset\mathbb S^n$ be a geodesic ball of radius $0<r<\pi$ in the unit round sphere. For $x\in\partial B_r(q)$, the value $H_{\alpha,B_r(q)}(x)$ is independent of $x$ by rotational symmetry, and is given by the absolutely convergent one-dimensional integral
$$
H_{\alpha}(r)=\int_0^\pi
(\sin t)^{n-1}\,t^{-n-\alpha}\,A_r(t)\,\mathrm dt,
\tag{5.1}
$$
where, putting
$$
c_r(t):=\cot r\,\tan\!\left(\frac t2\right),
\tag{5.2}
$$
$A_r(t)$ is the signed angular measure on the unit sphere of tangent directions $\omega\in\mathbb S^{n-1}\subset T_x\mathbb S^n$,
$$
A_r(t)
:=\int_{\mathbb S^{n-1}}
\left[
\mathbf 1_{\{\cos\theta(\omega)<c_r(t)\}}
-\mathbf 1_{\{\cos\theta(\omega)>c_r(t)\}}
\right]\mathrm d\sigma(\omega),
\tag{5.3}
$$
with $\theta(\omega)$ the angle between $\omega$ and the initial direction of the geodesic from $x$ toward $q$. Then
$$
H_{\alpha}(r)
\begin{cases}
>0,&0<r<\dfrac{\pi}{2},\\[2mm]
=0,&r=\dfrac{\pi}{2},\\[2mm]
<0,&\dfrac{\pi}{2}<r<\pi.
\end{cases}
\tag{5.4}
$$
In particular, the equator ($r=\pi/2$) is not only a symmetry-critical fractional minimal hypersurface (Corollary 5) but lies exactly at the sign-change radius of geodesic balls.

#### Proof

Move geodesic polar coordinates $(t,\omega)$ on $\mathbb S^n$ centered at the boundary point $x$. Every $y\in\mathbb S^n$ except the antipodal point (a set of measure zero) is $y=\exp_x(t\omega)$ with $0<t<\pi$, $\omega\in\mathbb S^{n-1}$; the volume element is
$$
\mathrm d v[\mathbb S^n]_y=(\sin t)^{n-1}\,\mathrm dt\,\mathrm d\sigma(\omega),
\qquad d_{\mathbb S^n}(x,y)=t.
\tag{5.5}
$$
Let $\theta$ be the angle at $x$ in the spherical triangle with vertices $x,q,y$, where $d(x,q)=r$ and $d(x,y)=t$. The spherical law of cosines gives
$$
\cos d(q,y)=\cos r\,\cos t+\sin r\,\sin t\,\cos\theta.
\tag{5.6}
$$
Since $\cos$ is strictly decreasing on $[0,\pi]$, the condition $y\in B_r(q)$ is $\cos d(q,y)>\cos r$, i.e. (for $0<t<\pi$, so $\sin t>0$)
$$
\sin r\,\sin t\,\cos\theta>\cos r(1-\cos t).
$$
Using $1-\cos t=2\sin^2(t/2)$ and $\sin t=2\sin(t/2)\cos(t/2)$, this becomes
$$
\cos\theta>c_r(t):=\cot r\,\tan(t/2).
\tag{5.7}
$$
Thus the complement indicator minus interior indicator at distance $t$ integrates over directions exactly to $A_r(t)$ in (5.3), and substituting (5.5) into (1.5) gives (5.1).

It remains to check convergence and signs. At $t\downarrow0$, $c_r(t)\sim (\cot r)\,t/2$. Reflection symmetry of the spherical cap measure about $\cos\theta=0$ implies that the cap area $\{\cos\theta>c\}$ has measure $\frac12|\mathbb S^{n-1}|-\Psi(c)$ with $\Psi(c)=O(c)$ for small $c$ (for $n\ge2$ the density $(1-u^2)^{(n-3)/2}$ is smooth at $u=0$ when $n\ge3$, and integrable with finite first moment when $n=2$). Hence $A_r(t)=O(t)$. Since $(\sin t)^{n-1}=O(t^{n-1})$, the integrand near zero is $O(t^{-n-\alpha}t^{n-1}t)=O(t^{-\alpha})$, integrable because $\alpha<1$. Near $t=\pi$, $(\sin t)^{n-1}$ decays as $(\pi-t)^{n-1}$ while $t^{-n-\alpha}$ and $A_r(t)$ remain bounded, so there is no singularity.

If $0<r<\pi/2$, then $\cot r>0$ and $\tan(t/2)>0$ for every $t\in(0,\pi)$, so $c_r(t)>0$. On the unit sphere of directions, reflection $\omega_1\mapsto-\omega_1$ injects the north cap $\{\cos\theta>c_r(t)\}$ into its complement $\{\cos\theta<-c_r(t)\}\subset\{\cos\theta<c_r(t)\}$; thus
$$
A_r(t)=\sigma\{\cos\theta<c_r(t)\}-\sigma\{\cos\theta>c_r(t)\}\ge0,
$$
with strict positivity for small $t$ where $c_r(t)<1$. Therefore the integral (5.1) is strictly positive.

If $r=\pi/2$, then $\cot r=0$, hence $c_r(t)=0$ and $A_r(t)=0$ for every $t\in(0,\pi)$; therefore $H_\alpha(\pi/2)=0$.

If $r>\pi/2$, then $M\setminus B_r(q)$ is the closed geodesic ball of radius $\pi-r<\pi/2$ centered at the antipodal point $-q$ (with the same boundary). Proposition 4(2) gives
$H_{\alpha,B_r(q)}=-H_{\alpha,\overline{B_r(q)^c}}$, and the complement ball has positive curvature by the preceding case; hence $H_\alpha(r)<0$. $\square$

---

## 6. What these results establish and what they rule out

The exact results above separate three independent issues.

1. **Order obstruction.** For the kernel $d_g^{-n-\alpha}$, a smooth hypersurface can have finite fractional perimeter only in the range $0<\alpha<1$. The double-integral singularity at a boundary gives $\int_0^\varepsilon r^{-\alpha}\,dr$, so $\alpha=1$ is a logarithmic endpoint and $\alpha>1$ is impossible without renormalization.
2. **Global volume-growth obstruction.** Even inside $0<\alpha<1$, the full double integral requires a far-field condition. In warped models with volume growth $R^\beta$, the sharp condition is $\beta<n+\alpha$. Euclidean space saturates only $\beta=n$, so every $\alpha>0$ is allowed; real hyperbolic space has exponential growth and therefore admits **no** full fractional perimeter or pointwise fractional curvature for a geodesic ball, at any order $\alpha\in(0,1)$. This is intrinsic to the combination of an algebraic geodesic kernel and exponential geometry.
3. **Global sign and topology.** The exact Euclidean formulas show that convex spheres, cylinders, and slabs have positive nonlocal mean curvature, with a sharp transverse-dimension transition at $\alpha\uparrow1$. On the round sphere, geodesic balls change sign exactly at radius $\pi/2$. On a flat torus or flat cylinder, a periodic half-slab is fractional minimal even though the corresponding Euclidean slab has strictly positive curvature. Thus nonlocal curvature is sensitive to topology and far-field interference in a way the second fundamental form is not.

There is no implication here of a replacement theory of gravity or of any physical interpretation. The computations are purely Riemannian/geometric-measure-theoretic.

---

## 7. Computational verification

The script `verify_fractional_perimeter.py` in this directory performs deterministic checks and writes `verification_output.txt`. It verifies:

1. The gamma formula (4.4) against the angular beta integral (4.10) for $m=1,2,3,4$ and $\alpha=0.2,0.5,0.8$ (maximum relative error $2.2\times10^{-16}$).
2. Consistency of the slab formula (4.3) with the $m=1$ cylinder formula (4.7), and positivity of $H_{\mathrm{slab}}$.
3. The tangential reduction $C_{n,m,\alpha}H_{m,\alpha}^{\mathrm{ball}}=H_{n,m,\alpha}^{\mathrm{cyl}}$ for $n=3,4,5$, $1\le m<n$ (maximum relative discrepancy $3.8\times10^{-16}$).
4. The scaling identity and first-variation identity $P'(R)=\omega_{m-1}R^{m-1}H(R)$ for the ball (relative error $0$).
5. Exact cancellation of paired contributions at a boundary point of the half-circle torus slab, contrasted with the positive Euclidean slab value.
6. Divergence of the hyperbolic far-field partial integral $\int_1^R\sinh^{n-1}(r)r^{-n-\alpha}\,\mathrm dr$ as $R$ grows.
7. The warped-model threshold $\beta<n+\alpha$: convergence for $\gamma=1$ and divergence for $\gamma=1.4$ at $n=3,\alpha=0.5$, where the threshold is $\gamma<1.25$.
8. The one-sided limits (4.12)–(4.13) at $n=4$ with high-precision arithmetic as $\alpha=1-10^{-12}$.
9. The round-sphere integral (5.1) in $n=3$: positive values for $r<\pi/2$, zero at $r=\pi/2$, and negative values for $r>\pi/2$.

No numerical check is used as a substitute for a proof; the script checks formulas and arithmetic against independent integral representations.

---

## 8. Open points

1. **Global fractional isoperimetric minimizers on curved compact spaces.** The exact values here do not decide whether geodesic balls minimize $P_\alpha$ among all sets of fixed Riemannian volume on $\mathbb S^n$ or on a flat torus at arbitrary volume and arbitrary $\alpha$. On the torus, periodized images alter the kernel; a rearrangement theorem is not immediate.
2. **Second variation and stability.** We did not compute the full linearized fractional Jacobi operator around the periodic half-slab or around Euclidean cylinders. Determining the stability spectrum under volume-preserving perturbations, especially possible Rayleigh–Plateau-type axial modes of fractional CMC cylinders, remains open here.
3. **Hyperbolic operators.** Since the algebraic geodesic kernel makes the full integral divergent on $\mathbb H^n$, one needs a different intrinsic kernel (heat-kernel/Bessel kernel, exponential cutoff, or regional perimeter) to formulate hyperbolic fractional isoperimetry. Exact horoball or geodesic-ball nonlocal curvatures for such kernels are not derived here.
4. **Closed evaluation on spheres.** The sign threshold in Theorem 10 uses an exact one-dimensional integral. Evaluating it in closed gamma/hypergeometric form for arbitrary $r$ on $\mathbb S^n$ is not claimed.
5. **Boundary regularity and lower semicontinuity.** The local integrability thresholds were proved for $C^1$ boundaries; the precise finite-perimeter regularity theory and lower semicontinuity on manifolds with cut locus are classical deep issues not revisited here.

---

## 9. Summary of principal formulas

\[
\begin{aligned}
P_\alpha(E;M)&=\int_E\int_{M\setminus E}d_g(x,y)^{-n-\alpha}\,dv_x\,dv_y,\\
H_{\alpha,E}(x)&=\operatorname{PV}\int_M(\mathbf 1_{E^c}-\mathbf 1_E)d_g(x,y)^{-n-\alpha}\,dv_y,\\
\left.\frac d{dt}\right|_{0}P_\alpha(E_t;M)&=\int_{\partial E}H_{\alpha,E}\,\varphi\,d\sigma,\\[1mm]
P_{\mathrm{slab}}(L)&=\frac{2C_{n,1,\alpha}}{\alpha(1-\alpha)}L^{1-\alpha},
\qquad
H_{\mathrm{slab}}(L)=\frac{2C_{n,1,\alpha}}{\alpha}L^{-\alpha},\\
H_{m,\alpha}^{\mathrm{ball}}(R)&=
\frac{2^{1-\alpha}\pi^{(m-1)/2}\Gamma((1-\alpha)/2)}
{\alpha\Gamma((m-\alpha)/2)}R^{-\alpha},\\
H_{n,m,\alpha}^{\mathrm{cyl}}(R)&=
\frac{2^{1-\alpha}\pi^{(n-1)/2}
\Gamma((1-\alpha)/2)\Gamma((m+\alpha)/2)}
{\alpha\Gamma((m-\alpha)/2)\Gamma((n+\alpha)/2)}R^{-\alpha},\\
\beta<n+\alpha&\quad\text{(sharp finite full perimeter threshold)},\\
\operatorname{sgn} H_{\alpha,B_r(q)}&=\operatorname{sgn}\!\left(\frac{\pi}{2}-r\right)
\quad\text{on }\mathbb S^n\ (n\ge2).
\end{aligned}
\]
