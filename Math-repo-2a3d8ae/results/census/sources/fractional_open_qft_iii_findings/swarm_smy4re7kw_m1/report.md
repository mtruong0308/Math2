# Lattice Ward identities and metric-strain response for the DGR fractional $\Phi^4_3$ measure

**Swarm `smy4re7kw`, member `m1`, direction `d3`.**
**Files:** this report, `verify.py`, `verify_output.txt` (54/54 deterministic checks pass).

**Scope.** Everything in §§1–5 is an exact finite-lattice identity, an exact continuum distributional identity, or an explicitly labelled first-order perturbative statement. Nothing here proves or disproves $O(3)$ rotation invariance, clustering, a mass gap, or the existence of an interacting local stress tensor for DGR accumulation points; §6 separates the exact implications from the open issues. All imported facts are cited to the archived volumes; no archived theorem is re-proved.

---

## 0. Finite-volume DGR measure and notation

Let $\varepsilon>0$, $M=L>0$, $N=M/\varepsilon\in\mathbb N$, and
\[
\Lambda_{\varepsilon,M}=(\varepsilon\mathbb Z/M\mathbb Z)^3,\qquad
V=|\Lambda_{\varepsilon,M}|=M^3=N^3\varepsilon^3 .
\]
Momenta are $k\in \frac{2\pi}{M}\mathbb Z^3$ modulo $\frac{2\pi}{\varepsilon}\mathbb Z^3$. Put
\[
v_i(k):=\frac{2}{\varepsilon}\sin\frac{\varepsilon k_i}{2},\qquad
q_\varepsilon(k)^2:=\sum_{i=1}^3 v_i(k)^2=\frac{2}{\varepsilon^2}\sum_{i=1}^3(1-\cos\varepsilon k_i).
\tag{0.1}
\]
Thus $q_\varepsilon(k)^2$ is the nearest-neighbour lattice Laplacian symbol, and $L_{\varepsilon,s}=(-\Delta_\varepsilon)^s$ is the spectral fractional Laplacian with multiplier $q_\varepsilon(k)^{2s}$.

The DGR finite-volume measure is
\[
d\mu_{\varepsilon,M}(\phi)=Z_{\varepsilon,M}^{-1}
\exp\!\Big[-2\varepsilon^3\sum_{x\in\Lambda_{\varepsilon,M}}
\Big(\frac12\phi_x(L_{\varepsilon,s}\phi)_x
+\frac{m^2-r_{\varepsilon,M}}2\phi_x^2+\frac{\lambda}{4}\phi_x^4\Big)\Big]\,d\phi ,
\tag{0.2}
\]
with $m^2>0$, $\lambda>0$, and mass counterterm $r_{\varepsilon,M}\in\mathbb R$ (for the free theory $\lambda=r=0$). This is the normalization of `smy4920nh/m4,m8` and `smy4pcj4c/m3`; it is tight and non-Gaussian at accumulation points, translation- and $B_3$-invariant, coordinate-reflection positive, and has uniform weighted quartic moments (`fractional_open_qft_ii_findings/README.md`, imported).

For $\lambda=0$, write $a=m^2-r$ and
\[
c_\varepsilon(k):=\frac{1}{2\,(q_\varepsilon(k)^{2s}+a)},\qquad
C_\varepsilon(z):=\frac1V\sum_k e^{ik\cdot z}c_\varepsilon(k).
\tag{0.3}
\]
The factor $1/2$ reflects the DGR normalization $S_{\rm DGR}=\varepsilon^3\sum_x\phi(L+a)\phi+\cdots$; equivalently $C_{\rm DGR}(0)=\frac12 G_\varepsilon(0)$ and $r=3\lambda C_{\rm DGR}(0)=\frac{3\lambda}{2}G_\varepsilon(0)$ at one loop (`smy4920nh/m8`, `smy4pcj4c/m1`).

---

## 1. Exact finite-volume strain Ward identities

### 1.1 Metric/strain family

A symmetric metric perturbation is a real symmetric matrix $h=(h^{ij})$ near $0$; the contravariant metric is $g^{ij}=\delta^{ij}+h^{ij}$. On the lattice we use the periodic symbol
\[
Q_{\varepsilon,h}(k):=q_\varepsilon(k)^2
+\sum_{i=1}^3 h^{ii}v_i(k)^2
+2\sum_{1\le i<j\le3}h^{ij}u_i(k)u_j(k),
\qquad
u_i(k):=\frac{1}{\varepsilon}\sin(\varepsilon k_i).
\tag{1.1}
\]
The functions $v_i$ are not $2\pi/\varepsilon$-periodic individually (only $v_i^2$ is), so the periodic function $u_i$ is used for the mixed second-difference stencil; both satisfy $u_i(k)=k_i+O(\varepsilon^2|k|^3)$ and $v_i(k)=k_i+O(\varepsilon^2|k|^3)$ at small momentum. For diagonal $h$, (1.1) is the exact contravariant metric deformation of $q_\varepsilon^2$. Define the multiplier operator
\[
L_{\varepsilon,h}:\quad \text{symbol } Q_{\varepsilon,h}(k)^s,
\tag{1.2}
\]
and the covariant action
\[
S_{\varepsilon,h}(\phi):=
2\varepsilon^3\,w(h)\sum_{x\in\Lambda_{\varepsilon,M}}
\Big[\frac12\phi_x(L_{\varepsilon,h}\phi)_x
+\frac{m^2-r_{\varepsilon,M}}2\phi_x^2+\frac{\lambda}{4}\phi_x^4\Big],
\qquad
w(h):=(\det(I+h))^{-1/2}.
\tag{1.3}
\]
At $h=0$, $w(0)=1$ and $S_{\varepsilon,0}=S_{\varepsilon,M}$ is the DGR action of (0.2); $w(h)=1-\frac12\operatorname{tr}h+O(h^2)$. For $\lambda=0$ the Gaussian covariance is $c_{\varepsilon,h}(k)=1/[2w(h)(Q_{\varepsilon,h}(k)^s+a)]$, reducing to (0.3) at $h=0$.

### 1.2 Lattice stress-tensor operators

Define the lattice kernels $B_{ij}(x-y)$ ($i,j\in\{1,2,3\}$) by their Fourier multipliers
\[
b_{ii}(k):=s\,q_\varepsilon(k)^{2s-2}v_i(k)^2,\qquad
b_{ij}(k):=s\,q_\varepsilon(k)^{2s-2}u_i(k)u_j(k)\quad(i\ne j),
\tag{1.4}
\]
with $b_{ij}=b_{ji}$ and $b_{ij}(-k)=b_{ij}(k)$ real. Equivalently,
\[
B_{ij}(z)=\frac{1}{V}\sum_k e^{ik\cdot z}b_{ij}(k).
\tag{1.5}
\]
For $i\ne j$, the factor $2$ in (1.1) gives
$\partial_{g^{ij}}Q_{\varepsilon,h}^s|_{h=0}=2b_{ij}$; the tensor components are normalized so that, for symmetric $h$,
\[
\delta L_{\varepsilon,h}\big|_{h=0}
=\sum_{i,j}h^{ij}B_{ij}
=\sum_i h^{ii}b_{ii}+2\sum_{i<j}h^{ij}b_{ij}.
\tag{1.6}
\]
Define the integrated lattice stress variables
\[
Q_{ij}(\phi):=\varepsilon^3\sum_{x,y\in\Lambda_{\varepsilon,M}}
\phi_x B_{ij}(x-y)\phi_y-\frac{\delta_{ij}}2 S_{\varepsilon,M}(\phi)
=:\sum_{x\in\Lambda_{\varepsilon,M}}q_{ij}(x;\phi),
\tag{1.7}
\]
where the site density $q_{ij}(x;\phi)$ is given by the same expression with the pair sum restricted to the first endpoint at $x$ plus the obvious local volume term; the integrated identity below is independent of the point-splitting convention for the diagonal density. Explicitly,
\[
q_{ij}(x;\phi):=\varepsilon^3\phi_x(B_{ij}\phi)_x
-\frac{\delta_{ij}}2\,s_x,\qquad
s_x:=2\varepsilon^3\Big[\frac12\phi_x(L_{\varepsilon,s}\phi)_x
+\frac{a}2\phi_x^2+\frac{\lambda}{4}\phi_x^4\Big],
\tag{1.8}
\]
so $\sum_x s_x=S_{\varepsilon,M}$ and $\sum_x q_{ij}(x)=Q_{ij}$.

### 1.3 Theorem 1.1 (exact finite-volume strain Ward identity)

For every $N,M,\varepsilon>0$, $m^2,\lambda>0$, $r\in\mathbb R$, every symmetric matrix $\eta=(\eta^{ij})$, and every bounded $C^1$ cylinder function $F$ of finitely many lattice fields (or any polynomial with sufficient integrability under the finite-volume quartic measure),
\[
\left.\frac{d}{d\tau}\right|_{\tau=0}
\mathbb E_{\mu_{\varepsilon,M,\tau\eta}}[F]
=-\sum_{i,j=1}^3\eta^{ij}\,
\operatorname{Cov}_{\mu_{\varepsilon,M}}\!\big(F,Q_{ij}\big),
\tag{1.9}
\]
where $\mu_{\varepsilon,M,\tau\eta}$ is the measure with action (1.3) at $h=\tau\eta$. In particular
\[
\left.\frac{d}{d\tau}\right|_{\tau=0}\log Z_{\varepsilon,\tau\eta}
=-\sum_{i,j}\eta^{ij}\langle Q_{ij}\rangle_{\mu_{\varepsilon,M}}.
\tag{1.10}
\]
For the component form with a symmetric variation supported on one pair $i\ne j$, the right side of (1.9) is $-2\operatorname{Cov}(F,Q_{ij})$.

**Proof.** $S_{\varepsilon,h}$ is a finite-dimensional $C^1$ function of $h$ for each $\phi$, and the Boltzmann weight is integrable with quartic domination uniformly for $h$ in a small neighbourhood of $0$ (finite volume, $\lambda>0$). Differentiating the finite sum/integral
$\mathbb E_h[F]=Z_h^{-1}\int F e^{-S_h}d\phi$ gives
$\partial_{h^{ij}}\mathbb E_h[F]|_0=-\operatorname{Cov}(F,\partial_{h^{ij}}S_h|_0)$.
Now (1.1)–(1.3) give, with the double-sum convention of (1.6),
\[
\partial_{h^{ij}}S_{\varepsilon,h}\big|_0=Q_{ij}.
\]
This is (1.9)–(1.10). $\square$

### 1.4 Corollary 1.2 (exact trace identity)

Define the kinetic and potential parts
\[
S^{\rm kin}_{\varepsilon}:=\varepsilon^3\sum_x\phi_x(L_{\varepsilon,s}\phi)_x,\qquad
S^{\rm pot}_{\varepsilon}:=
2\varepsilon^3\sum_x\Big(\frac{m^2-r_{\varepsilon,M}}2\phi_x^2+\frac{\lambda}{4}\phi_x^4\Big),
\qquad S_{\varepsilon,M}=S^{\rm kin}_{\varepsilon}+S^{\rm pot}_{\varepsilon}.
\tag{1.11}
\]
Then the following operator identity holds pointwise in $\phi$ on every finite torus:
\[
\sum_{i=1}^3 Q_{ii}(\phi)
=\Big(s-\frac32\Big)S^{\rm kin}_{\varepsilon}(\phi)-\frac32 S^{\rm pot}_{\varepsilon}(\phi).
\tag{1.12}
\]
Equivalently, on the free measure $\lambda=0$ (where $S^{\rm pot}_{\varepsilon}=a\varepsilon^3\sum_x\phi_x^2$),
\[
\sum_{i=1}^3 Q^{\rm free}_{ii}
=\Big(s-\frac32\Big)S^{\rm kin}_{\varepsilon}
-\frac{3a}{2}\varepsilon^3\sum_x\phi_x^2
=s\,S^{\rm kin}_{\varepsilon}-\frac32 S_{\varepsilon,M}.
\tag{1.13}
\]
**Proof.** From (1.1), for $h^{ii}$ only, $Q_{\varepsilon,h}=q_\varepsilon^2+\sum_i h^{ii}v_i^2+\cdots$, hence
\[
\sum_{i=1}^3b_{ii}(k)
=s\,q_\varepsilon(k)^{2s-2}\sum_i v_i(k)^2
=s\,q_\varepsilon(k)^{2s}=s\,\lambda_\varepsilon(k).
\tag{1.14}
\]
Therefore $\sum_i\varepsilon^3\sum_{x,y}\phi_xB_{ii}(x-y)\phi_y=sS^{\rm kin}_\varepsilon$.
The volume term in (1.7) contributes $-\frac32S_{\varepsilon,M}$. Insert $S_{\varepsilon,M}=S^{\rm kin}_\varepsilon+S^{\rm pot}_\varepsilon$. $\square$

Equation (1.12) is the exact lattice trace identity: the trace of the metric stress tensor is *not* zero for $0<s<1$; its kinetic coefficient is $s-\frac32$. At $s=1$ it reduces to the Euclidean canonical trace $-\frac12S^{\rm kin}-\frac32S^{\rm pot}$ in the standard normalization (twice the standard $T^\mu_\mu$).

### 1.5 Corollary 1.3 (exact Euler/virial relations)

Let $a=m^2-r_{\varepsilon,M}$. At fixed $\varepsilon,M,\lambda$,
\[
\sum_{i=1}^3\langle Q_{ii}\rangle
=\Big(s-\frac32\Big)\langle S_{\varepsilon,M}\rangle
+s\Big(a\,\partial_a\log Z_{\varepsilon,M}+\lambda\,\partial_\lambda\log Z_{\varepsilon,M}\Big).
\tag{1.15}
\]
Indeed $\partial_a\log Z=-\varepsilon^3\langle\sum_x\phi_x^2\rangle$ and
$\partial_\lambda\log Z=-\frac{\varepsilon^3}{2}\langle\sum_x\phi_x^4\rangle$, so the bracket is $-\langle S^{\rm pot}_\varepsilon\rangle$.

In unit-lattice variables $\psi_n=\varepsilon^{(3-2s)/2}\phi(\varepsilon n)$ ($n\in(\mathbb Z/N)^3$, $N=M/\varepsilon$) introduced in `smy4920nh/m6,m8`,
\[
S_{\varepsilon,M}(\phi)=\sum_{n\in(\mathbb Z/N)^3}
\Big[\psi_n(L_{1,s}\psi)_n+a_\varepsilon\psi_n^2+\frac{g_\varepsilon}{2}\psi_n^4\Big],
\quad a_\varepsilon=\varepsilon^{2s}(m^2-r_{\varepsilon,M}),\quad
g_\varepsilon=\lambda\varepsilon^{4s-3}.
\tag{1.16}
\]
Define the unit-lattice (rescaled) partition function
\[
\widetilde Z_N(a_\varepsilon,g_\varepsilon):=
\int \exp\!\Big\{-\sum_{n\in(\mathbb Z/N)^3}
\Big[\psi_n(L_{1,s}\psi)_n+a_\varepsilon\psi_n^2+\frac{g_\varepsilon}{2}\psi_n^4\Big]\Big\}
\prod_{n}d\psi_n,
\tag{1.17a}
\]
with unit-lattice expectation $\langle\cdot\rangle_{\widetilde\mu}$. Then the physical and rescaled partition functions satisfy exactly
\[
Z_{\varepsilon,N\varepsilon}
=\varepsilon^{-(3-2s)N^3/2}\,\widetilde Z_N(a_\varepsilon,g_\varepsilon),
\tag{1.17b}
\]
because $\prod_x d\phi_x=\varepsilon^{-(3-2s)N^3/2}\prod_n d\psi_n$. Consequently, at fixed $N$ (so $M=N\varepsilon$ and the number of lattice sites is fixed while $\varepsilon$ varies),
\[
\varepsilon\frac{\partial}{\partial\varepsilon}
\log\widetilde Z_N(a_\varepsilon,g_\varepsilon)
=-2s\,a_\varepsilon\Big\langle\sum_n\psi_n^2\Big\rangle_{\widetilde\mu}
-\frac{4s-3}{2}\,g_\varepsilon\Big\langle\sum_n\psi_n^4\Big\rangle_{\widetilde\mu},
\tag{1.17c}
\]
and the physical partition function obeys the exact identity with the Jacobian term
\[
\varepsilon\frac{\partial}{\partial\varepsilon}\log Z_{\varepsilon,N\varepsilon}\Big|_{N}
=-\frac{(3-2s)N^3}{2}
-2s\,a_\varepsilon\Big\langle\sum_n\psi_n^2\Big\rangle_{\widetilde\mu}
-\frac{4s-3}{2}\,g_\varepsilon\Big\langle\sum_n\psi_n^4\Big\rangle_{\widetilde\mu}.
\tag{1.17d}
\]
(Equivalently $\big(2s a_\varepsilon\partial_{a_\varepsilon}+(4s-3)g_\varepsilon\partial_{g_\varepsilon}\big)\log\widetilde Z_N=-2s a_\varepsilon\langle\sum\psi^2\rangle_{\widetilde\mu}-\frac{4s-3}{2}g_\varepsilon\langle\sum\psi^4\rangle_{\widetilde\mu}$.) Equations (1.15), (1.17c)–(1.17d) are exact finite-lattice identities valid for every $r_{\varepsilon,M}$, including the nonconvex DGR regime $m^2-r<0$; no thermodynamic or continuum limit is taken.

---

## 2. The lattice stress kernel: tail asymptotics and nonlocality

### 2.1 Lemma 2.1 (elementary properties)

For every $0<s<1$, every $\varepsilon,M,N$:
1. $b_{ij}(k)\in\mathbb R$, $b_{ij}(-k)=b_{ij}(k)$, $b_{ij}=b_{ji}$; hence $B_{ij}(z)=B_{ij}(-z)\in\mathbb R$ and $B_{ij}(x-y)$ is a real symmetric matrix kernel.
2. For $0<s<1$, $b_{ii}(k)$ and $b_{ij}(k)$ are bounded on the Brillouin zone away from $k=0$ and continuous at $k\ne0$; at $k=0$, $q_\varepsilon(k)^2=0$ and
   \[
   b_{ii}(k)=s|k|^{2s-2}k_i^2+O_\varepsilon(|k|^{2s+2}),\qquad
   b_{ij}(k)=s|k|^{2s-2}k_ik_j+O_\varepsilon(|k|^{2s+2})\quad(i\ne j),
   \tag{2.1}
   \]
   with corrections of order $\varepsilon^2|k|^{2s+2}$ and higher (and for $i\ne j$ both periodic stencils agree at leading order).
3. $\sum_i b_{ii}(k)=s\,q_\varepsilon(k)^{2s}$ exactly.
4. For any fixed $\varepsilon>0$, $b_{ij}$ is not a finite trigonometric polynomial on the Brillouin zone (equivalently $B_{ij}(z)$ does not have finite range): near $k=0$ it has the branch singularity $(q_\varepsilon(k)^2)^{s-1}$ with $s-1\notin\mathbb Z$.

**Proof.** Items 1–3 follow directly from (0.1), (1.4). For item 4, $q_\varepsilon(k)^2=\sum_i v_i(k)^2$ is a real-analytic function on the complexified Brillouin zone with a non-degenerate quadratic zero at $k=0$ (its Hessian there is $2I$ in lattice coordinates: $q_\varepsilon(k)^2=|k|^2-\frac{\varepsilon^2}{12}\sum_ik_i^4+\cdots$). Hence $(q_\varepsilon^2)^{s-1}$ has a branch point at $k=0$; multiplying by the analytic function $u_i(k)u_j(k)$ (which vanishes only on hyperplanes) does not remove the branch. A finite trigonometric polynomial is entire on $\mathbb C^3$. $\square$

### 2.2 Theorem 2.2 (exact infinite-lattice tail)

Set $\varepsilon=1$ and let $B_{ij}(z)=\frac1{(2\pi)^3}\int_{[-\pi,\pi]^3}e^{ik\cdot z}b_{ij}(k)\,dk$ be the infinite-lattice kernel (the $\varepsilon$-kernel obeys $B^\varepsilon_{ij}(z)=\varepsilon^{-3-2s}B^1_{ij}(z/\varepsilon)$ up to the $\varepsilon^2$ corrections in the stencil). Let
\[
K_{3,s}:=\frac{4^s s\,\Gamma(\frac32+s)}{\pi^{3/2}\Gamma(1-s)}>0
\tag{2.2}
\]
be the constant of `smy4pcj4c/m1,m3`. Then, as $|z|\to\infty$,
\[
B_{ij}(z)=
-\frac{K_{3,s}}2\,|z|^{-5-2s}
\Big[(2s+3)z_i z_j-\delta_{ij}|z|^2\Big]
+O\big(|z|^{-5-2s}\big),
\tag{2.3}
\]
where the error is relatively $O(|z|^{-2})$ (next homogeneity $2s+2$). In particular
\[
\sum_{i=1}^3B_{ii}(z)
=s\,L_{1,s}(z)
=-sK_{3,s}|z|^{-3-2s}+O(|z|^{-5-2s}),
\tag{2.4}
\]
so the leap kernel $H^{\rm sp}_1(z)=-L_{1,s}(z)\sim K_{3,s}|z|^{-3-2s}$ recovers the known spectral tail of `smy4pcj4c/m3` with constant $c_{3,s}=K_{3,s}$.

**Proof.** The Fourier symbol $b_{ij}(k)$ is smooth on $[-\pi,\pi]^3\setminus\{0\}$ and near $k=0$ equals
$s|k|^{2s-2}k_ik_j+O(|k|^{2s+2})$ (the next term is homogeneous of degree $2s+2$). Split $b_{ij}=\chi(k)b^{\rm hom}_{ij}+\rho$, where $\chi$ is smooth, equals $1$ near $0$, and is supported near $0$, and $b^{\rm hom}_{ij}=s|k|^{2s-2}k_ik_j$. Away from $0$, $b_{ij}$ is smooth, so the compactly supported part $b_{ij}-\chi b^{\rm hom}_{ij}$ has a rapidly decaying Fourier transform; near $0$ the remainder $\rho$ has leading homogeneous behaviour of degree $2s+2$ (not $C^\infty$ at $0$), whose inverse Fourier transform is $O(|z|^{-3-(2s+2)})=O(|z|^{-5-2s})$ by the same homogeneous-distribution scaling. By Poisson summation the leading Fourier coefficient of $\chi b^{\rm hom}$ is the Fourier transform of $b^{\rm hom}$ at $z$ (cutoff differences are rapidly decaying).

In $\mathbb R^3$, with $A:=\frac{c_3(-2s)}{(2\pi)^3}$ and $c_3(\alpha)=\pi^{3/2}2^{3-\alpha}\Gamma(\frac{3-\alpha}2)/\Gamma(\frac\alpha2)$ (Riesz normalization of `smy4pcj4c/m2`), one computes using the Riesz transform $ \mathcal F^{-1}(|k|^{2s})=-K_{3,s}|z|^{-3-2s}$ that
\[
\mathcal F^{-1}\!\big(k_i k_j|k|^{2s-2}\big)(z)
=\frac{A}{2s}\,|z|^{-5-2s}\big[(2s+3)z_i z_j-\delta_{ij}|z|^2\big].
\tag{2.5}
\]
(Proof: in $x$-space, $|k|^2\leftrightarrow-\Delta$, $\partial_{k_i}\leftrightarrow -i x_i$, and the identity is the direct differentiation formula
$\Delta(x_ix_j r^\gamma)=g(g+5)x_ix_j r^{\gamma-2}+2\delta_{ij}r^\gamma$ for $\gamma=-3-2s$; both sides are computed symbolically in `verify.py` S2.) Multiplying by $s$ and using $A=-K_{3,s}$ gives (2.3). The trace formula (2.4) follows by contraction:
$\sum_i[(2s+3)z_i^2-|z|^2]=2s|z|^2$, so the tail is $-\frac{K}{2}\cdot2s|z|^{-3-2s}=-sK|z|^{-3-2s}$. $\square$

**Numerical verification.** `verify.py` S6 evaluates the exact Brillouin-zone FFT of $b_{ij}$ at $s=0.8$ ($K_{3,0.8}=0.110683858970$, $N=128$). For example, at $z=(16,0,0)$, $B_{11}=-5.89196628\times10^{-7}$ versus tail $-5.75976650\times10^{-7}$ (ratio $1.02295$), and $B_{22}=1.63923012\times10^{-7}$ versus $1.59993514\times10^{-7}$ (ratio $1.02456$); at $z=(16,12,0)$, $B_{12}=-1.27141844\times10^{-7}$ versus $-1.26565514\times10^{-7}$ (ratio $1.00455$); on the axis $B_{12}=4.6\times10^{-37}$ (exact reflection zero). The ratios approach $1$ as $|z|^{-2}$.

### 2.3 Scaling dimension of the lattice stress tensor

In the continuum fractional scaling of `smy4nezdq/m8`, $[\varphi]=(3-2s)/2$. The symbol $b_{ij}(p)$ is homogeneous of degree $2s$ at high momentum (mass dimension $2s$), so its position-space kernel has dimension $3+2s$ and decay $|z|^{-3-2s}$. The point-split bilinear $q_{ij}(x)$ in (1.8) therefore has mass dimension
\[
(3+2s)+2[\varphi]-3=3=d,
\tag{2.6}
\]
as required for a stress tensor coupled to a dimensionless metric perturbation $h^{ij}$. The trace (1.12) has the same canonical dimension $3$; its kinetic part has bilinear symbol $s|p|^{2s}$, homogeneous of degree $2s$.

---

## 3. Free continuum strain response and the locality obstruction

### 3.1 Theorem 3.1 (free continuum limit of the strain response)

Let $\lambda=0$, fix $a=m^2>0$, and take any DGR sequence $\varepsilon_n\to0$, $M=M_n\to\infty$ (in the sense of Fourier test functions against the lattice covariance; the fixed-period torus version is identical with sums over torus momenta). Put $C_\varepsilon(z)=\frac1V\sum_k e^{ikz}c_\varepsilon(k)$ as in (0.3). For each symmetric $\eta$, the directional derivative satisfies, in $\mathcal S'(\mathbb R^3)$ (after extending the lattice covariance by zero/periodic embedding as in `smy4pcj4c/m3`),
\[
\left.\frac{d}{d\tau}\right|_0\langle\phi(x)\phi(y)\rangle_{\varepsilon,\tau\eta}
\longrightarrow
-2\sum_{i,j}\eta^{ij}\int_{\mathbb R^3}\frac{d^3p}{(2\pi)^3}\,
e^{ip\cdot(x-y)}\,c(p)^2\,b^{\rm cont}_{ij}(p)
+\frac{\operatorname{tr}\eta}{2}\,c^{\rm cont}(x-y),
\tag{3.1}
\]
where
\[
c(p):=\frac{1}{2(|p|^{2s}+m^2)},\qquad
b^{\rm cont}_{ij}(p):=s\,|p|^{2s-2}p_ip_j,
\tag{3.2}
\]
and $c^{\rm cont}(z)=\int\frac{d^3p}{(2\pi)^3}e^{ipz}c(p)$. Equivalently,
\[
\left.\frac{d}{d\tau}\right|_0\langle\phi(x)\phi(y)\rangle_{\varepsilon,\tau\eta}
\longrightarrow
-\frac{s}{2}\sum_{i,j}\eta^{ij}\int\frac{d^3p}{(2\pi)^3}e^{ip(x-y)}
\frac{|p|^{2s-2}p_ip_j}{(|p|^{2s}+m^2)^2}
+\frac{\operatorname{tr}\eta}{2}c^{\rm cont}(x-y).
\tag{3.3}
\]
The same holds for the integral discretization of §5.

**Proof.** The exact finite-volume identity of Theorem 1.1 for $F=\phi_x\phi_y$ and the Gaussian Wick theorem give
\[
\partial_{h^{ij}}\langle\phi_x\phi_y\rangle_h|_0
=-2(C_\varepsilon B_{ij}C_\varepsilon)(x-y)+\frac{\delta_{ij}}2C_\varepsilon(x-y).
\tag{3.4}
\]
Here $\partial_{h^{ij}}$ is the tensor derivative normalized by $\delta F=\sum_{ij}h^{ij}\partial_{h^{ij}}F$; for a symmetric variation with both $h^{12}=h^{21}$, the directional derivative carries the factor $2$ (as in (4.5)). In Fourier space the tensor derivative is $-2c_\varepsilon(k)^2b_{ij}(k)+\frac{\delta_{ij}}2c_\varepsilon(k)$. From (0.1) and (1.4), for fixed $k$ (physical momentum), $q_\varepsilon(k)^2\to|k|^2$, $v_i(k)\to k_i$, $u_i(k)\to k_i$, so $c_\varepsilon(k)\to c(k)$ and $b_{ij}(k)\to s|k|^{2s-2}k_ik_j$. The lattice-to-continuum covariance convergence and dominated bounds are those of `smy4pcj4c/m3` Theorems 3.1–3.2; the spectral and integral free limits coincide with rate $O(\varepsilon^2)$ resp. $O(\varepsilon^{2-2s})$. Passing to test functions gives (3.1)–(3.3). $\square$

### 3.2 Theorem 3.2 (no local quadratic stress tensor; metric-variation proof)

Let $0<s<1$ and $d=3$. The tensor kernel $b^{\rm cont}_{ij}(p)=s|p|^{2s-2}p_ip_j$ is not polynomial in $p$:
- if $2s\notin\mathbb Z$, it is homogeneous of degree $2s$ at infinity (or near $0$), whereas a polynomial is a sum of integer homogeneous degrees;
- if $2s=1$ ($s=\frac12$), restricting to $p=(t,0,0)$ gives $b^{\rm cont}_{11}(t,0,0)=s|t|$, not a polynomial in $t$.

Consequently no local symmetric tensor $T^{\rm loc}_{ij}$ of finite differential order whose quadratic part has a polynomial symbol $V_{ij}(p)$ can reproduce the continuum strain response (3.3) of the free DGR action: matching the $C^2$-linear metric variation would force $V_{ij}(p)=s|p|^{2s-2}p_ip_j$ (up to the universal normalization of the metric variation) on the open set $|p|^{2s}+m^2\ne0$, impossible. The trace component $b^{\rm cont}_{ii}(p)=s|p|^{2s}$ is likewise non-polynomial for $0<s<1$.

This is an independent metric-variation proof of the quadratic part of `smy4pcj4c/m6` Theorem 1.1 (which proves the all-order free Wick-composite no-go by momentum-space Ward identities). The full all-order free statement is imported from `smy4pcj4c/m6`; here the new point is that the lattice strain response (1.9) converges to precisely the nonlocal pseudodifferential kernel (3.2), and that no local counterterm of finite differential order can reproduce it at the level of the metric stress tensor.

### 3.3 Corollary 3.3 (trace obstruction and sharpness at $s=1$)

In standard continuum normalization (action $\frac12\int\varphi K\varphi+\int V$), the trace of the metric-variation tensor in $d=3$ is
\[
T^\mu{}_\mu=\Big(s-\frac32\Big)S_{\rm kin}-\frac32 V,
\qquad S_{\rm kin}=\frac12\int\varphi(-\Delta)^s\varphi\,d^3x.
\tag{3.5}
\]
For $0<s<1$, its quadratic (bilinear) part has symbol $s|p|^{2s}$ on the kinetic term, which is non-polynomial; no local differential improvement can cancel it: a local symmetric rank-2 improvement built from $\varphi^2$ has either zero derivatives ($\delta_{ij}\varphi^2$, dimension $3-2s<3$) or at least two derivatives (dimension $5-2s>3$ for $s<1$, equal to $3$ only at $s=1$); total-derivative improvements have zero integrated trace. At $s=1$, massless,
\[
T^\mu{}_\mu=-\frac14(\partial\varphi)^2
\quad\text{and}\quad
\partial_\mu\partial_\nu\varphi^2-\delta_{\mu\nu}\Box\varphi^2
\ \text{has trace } -2\Box\varphi^2,
\]
so adding $\frac1{16}(\delta_{\mu\nu}\Box-\partial_\mu\partial_\nu)\varphi^2$ (standard normalization; or $\frac18$ in the usual doubled tensor normalization) cancels the trace on shell, $\Box\varphi^2=2(\partial\varphi)^2+2\varphi\Box\varphi=2(\partial\varphi)^2$. Thus the $s=1$ locality of the free stress tensor is sharp, while $0<s<1$ has the nonlocal trace obstruction.

---

## 4. First-order interacting theory: exact one-loop renormalization and persistence of nonlocality

We work on a fixed finite torus $\Lambda_{\varepsilon,M}$ with DGR normalization (0.2). Put $a=m^2$ and $C=C_\varepsilon$ from (0.3), and write $C(0)=C_\varepsilon(0)=\frac1V\sum_k c_\varepsilon(k)$ (the coincident free covariance; note $G_\varepsilon(0)=2C(0)$).

### 4.1 Theorem 4.1 (exact first-order covariance and mass counterterm)

Let
\[
S_{\lambda}(\phi)=\varepsilon^3\sum_x\phi_x(L_{\varepsilon,s}+a)\phi_x
+\frac{\lambda}{2}\varepsilon^3\sum_x\phi_x^4
\tag{4.1}
\]
(with the quartic coefficient $\lambda/2$, i.e. DGR's $2\varepsilon^3\cdot\frac{\lambda}{4}\phi^4$). Then for every $k$,
\[
c_\lambda(k):=\frac1V\sum_z e^{-ikz}\langle\phi_0\phi_z\rangle_\lambda
=c_\varepsilon(k)-6\lambda\,C_\varepsilon(0)\,c_\varepsilon(k)^2+O(\lambda^2).
\tag{4.2}
\]
If instead one uses the DGR mass counterterm
\[
a_\lambda:=m^2-3\lambda C_\varepsilon(0)+O(\lambda^2)
\qquad\big(\text{i.e. }r_{\varepsilon,M}=3\lambda C_\varepsilon(0)
=\tfrac{3\lambda}{2}G_\varepsilon(0)\big),
\tag{4.3}
\]
then the $O(\lambda)$ correction cancels identically:
\[
c^{\rm ren}_\lambda(k)=c_\varepsilon(k)+O(\lambda^2).
\tag{4.4}
\]
More generally, if the counterterm coefficient is chosen $g$-dependently as $3\lambda C_{\varepsilon,g}(0)$ with $C_{\varepsilon,g}$ the free covariance of the metric-deformed action (1.3), then $c^{\rm ren}_{\lambda,h}(k)=c_{\varepsilon,h}(k)+O(\lambda^2)$ for every $h$ near $0$.

**Proof.** With the weight $e^{-S_\lambda}$, expand
$\langle\phi_x\phi_y\rangle_\lambda=C(x-y)-\lambda\langle\phi_x\phi_y\,\frac{\varepsilon^3}{2}\sum_w\phi_w^4\rangle^c_0+O(\lambda^2)$.
Isserlis' theorem gives
\[
\operatorname{Cov}_0(\phi_x\phi_y,\phi_w^4)=12\,C(x-w)C(w-y)C(0),
\]
so
\[
\langle\phi_x\phi_y\rangle_\lambda
=C(x-y)-6\lambda C(0)\,\varepsilon^3\sum_w C(x-w)C(w-y)+O(\lambda^2).
\]
By the Fourier convolution identity
$\varepsilon^3\sum_w C(x-w)C(w-y)=\frac1V\sum_k e^{ik(x-y)}c_\varepsilon(k)^2$,
this is (4.2). The mass counterterm changes $S$ by $-3\lambda C(0)\varepsilon^3\sum_w\phi_w^2$; its first-order covariance insertion is
$+3\lambda C(0)\operatorname{Cov}_0(\phi_x\phi_y,\varepsilon^3\sum_w\phi_w^2)
=+6\lambda C(0)\varepsilon^3\sum_w C(x-w)C(w-y)$ (using $\operatorname{Cov}(\phi_x\phi_y,\phi_w^2)=2C(x-w)C(w-y)$), which cancels (4.2). The $g$-dependent statement is the same algebra applied at fixed $g$. $\square$

The exact finite-lattice Wick identity and cancellation are verified in `verify.py` S4 (including the convolution identity numerically on a $6^3$ torus).

### 4.2 Corollary 4.2 (first-order strain response is exactly the free one after mass renormalization)

Under the renormalized family of Theorem 4.1, for every symmetric variation $\eta$,
\[
\left.\frac{d}{d\tau}\right|_0\langle\phi(x)\phi(y)\rangle^{\rm ren}_{\tau\eta}
=-2\sum_{i,j}\eta^{ij}(C_{\varepsilon,m}B_{ij}C_{\varepsilon,m})(x-y)
+\frac{\operatorname{tr}\eta}{2}C_{\varepsilon,m}(x-y)+O(\lambda^2).
\tag{4.5}
\]
In particular, for an off-diagonal variation ($i\ne j$) the trace term is absent and the response is
\[
-4\eta^{ij}(C_{\varepsilon,m}B_{ij}C_{\varepsilon,m})(x-y)+O(\lambda^2)
\]
(if the two symmetric entries are both $\eta^{ij}$). Its Fourier kernel contains the factor $c_{\varepsilon,m}(k)^2 b_{ij}(k)$ with $b_{ij}(k)$ the non-polynomial lattice symbol of Lemma 2.1(4). Hence no finite-range/finite-differential-order local lattice tensor can reproduce it, and in the continuum limit it converges to the nonlocal kernel of Theorem 3.1 with $m$ the renormalized mass:
\[
\left.\frac{d}{d\tau}\right|_0\langle\phi(x)\phi(y)\rangle^{\rm ren}_{\tau\eta}
\longrightarrow
-2s\sum_{ij}\eta^{ij}\int\frac{d^3p}{(2\pi)^3}e^{ip(x-y)}
c_m(p)^2\,|p|^{2s-2}p_ip_j+\cdots+O(\lambda^2),
\tag{4.6}
\]
with $c_m(p)=\frac1{2(|p|^{2s}+m^2)}$ and the trace term as in (3.1). Thus the $O(\lambda)$ renormalized stress response is still nonlocal and non-polynomial for every $0<s<1$.

**Proof.** By Theorem 4.1, the renormalized covariance equals the free covariance at metric $g$ to order $\lambda$ for every $g$, so its metric derivative equals the free derivative to order $\lambda$. The rest is (3.4) and Theorem 3.1. $\square$

### 4.3 Proposition 4.3 (the one-loop translation-Ward source is pure trace)

In the continuum momentum-space convention of `smy4pcj4c/m6` (a symmetric bilinear vertex $V_{ij}(p,q)$ with total momentum $k=p+q$ and $(p+q)^iV_{ij}=A_j$), the propagator is normalized as $G_0(p)=1/K(p)$; the DGR covariance of (0.3) is $C(p)=G_0(p)/2$. Multiplying (4.2) by $2$ gives, in this $G$-normalization,
\[
G_\lambda(p)=G_0(p)-\frac32\,\lambda G_0(0)\,G_0(p)^2+O(\lambda^2),
\qquad G_0(0)=2C(0),
\tag{4.6a}
\]
so we write $G(p)=G_0(p)+\lambda G_1(p)+O(\lambda^2)$ with $G_1(p)=-\alpha G_0(p)^2$ and
\[
\alpha:=\frac32 G_0(0)=3C(0).
\tag{4.6b}
\]
(Equivalently, if one uses $C(p)$ itself as the propagator, $C_1=-6C(0)C^2$ and the coefficient is $6C(0)$; both conventions give the same bilinear vertex algebra, only $\alpha$ changes.) Then the linearized canonical Ward equation
\[
(p+q)^iV^{(1)}_{ij}(p,q)\,G_0(p)G_0(q)
=p_jG_1(p)+q_jG_1(q)-A^{(0)}_j\big(G_1(p)G_0(q)+G_0(p)G_1(q)\big)
\]
with $A^{(0)}_j=(p_jG_0(p)+q_jG_0(q))/(G_0(p)G_0(q))$ reduces to
\[
A^{(1)}_j:=(p+q)^iV^{(1)}_{ij}(p,q)=\alpha(p_j+q_j).
\tag{4.7}
\]
A particular polynomial solution is $V^{(1)}_{ij}=\alpha\delta_{ij}$, a momentum-independent pure trace (local mass/$\phi^2$ sector) operator; the mass counterterm of Theorem 4.1 removes it. No traceless local operator is selected by the one-loop Ward source. (The algebra is verified symbolically in `verify.py` S5.)

**Local operator/bookkeeping remark.** In the DGR window $s\in(3/4,1)$, the free Wick-power $L^2$ thresholds of `smy4920nh/m6` allow only $n=1,2$ as local $L^2$ Wick powers ($s_2=3/4$, $s_3=1$, $s_4=9/8$). In the trace sector, $a\delta_{ij}:\!\varphi^2\!:$ has dimension $3$ for every $0<s<1$ (mass parameter $a$ has dimension $2s$; `smy4pcj4c/m6` Remark 1.3), while a $\lambda:\!\varphi^4\!:$ trace term has the right engineering dimension because $\lambda$ has dimension $4s-3$, but $:\!\varphi^4\!:$ is not an $L^2$ local field in this window. The traceless spin-$2$ part has no local dimension-$3$ polynomial for generic $s$ (`smy4pcj4c/m6` Corollary 1.2). This is consistent with (4.5)–(4.7): at first order in $\lambda$ the entire local Ward source is the trace mass insertion, while the traceless response is the nonlocal canonical kernel. For a fully nonperturbative interacting local tensor of higher Wick degree the free/$L^2$ algebra argument is imported from `smy4pcj4c/m6`; no nonperturbative exclusion is claimed here beyond that scope.

---

## 5. The integral (jump-kernel) discretization

### 5.1 Definition and exact metric variation

Let $c_{3,s}=K_{3,s}$ be the constant (2.2), and let $F_s(\xi)=\sum_{w\in\mathbb Z^3\setminus\{0\}}|w|^{-3-2s}(1-\cos(\xi\cdot w))$ be the integral-discretization symbol of `smy4pcj4c/m3`. Define, for symmetric $h$ near $0$, with $g^{ij}=\delta^{ij}+h^{ij}$, $g_{ij}=((I+h)^{-1})_{ij}=\delta_{ij}-h_{ij}+O(h^2)$,
\[
\lambda^{\rm int}_{\varepsilon,h}(k)
:=\frac{c_{3,s}\,\varepsilon^{-2s}}{\sqrt{\det(I+h)}}
\sum_{w\in\mathbb Z^3\setminus\{0\}}
\big(g_{ij}w^iw^j\big)^{-(3+2s)/2}
\big(1-\cos(\varepsilon k\cdot w)\big).
\tag{5.1}
\] At $h=0$ this is exactly the integral symbol
$\lambda^{\rm int}_{\varepsilon}(k)=c_{3,s}\varepsilon^{-2s}F_s(\varepsilon k)$ of `smy4pcj4c/m3` (with the same tail constant and Dirichlet-form generator). Its metric derivative at $h=0$ is
\[
b^{\rm int}_{ij}(k):=
\partial_{h^{ij}}\lambda^{\rm int}_{\varepsilon,h}(k)\big|_0
\quad\text{(tensor convention)}
\]
\[
=c_{3,s}\varepsilon^{-2s}\sum_{w\ne0}|w|^{-3-2s}
\big(1-\cos(\varepsilon k\cdot w)\big)
\Big[\frac{3+2s}{2}\frac{w_iw_j}{|w|^2}-\frac12\delta_{ij}\Big].
\tag{5.2}
\]
The tensor component of the integral lattice stress is then again
\[
Q^{\rm int}_{ij}(\phi)=\varepsilon^3\sum_{x,y}\phi_x B^{\rm int}_{ij}(x-y)\phi_y
-\frac{\delta_{ij}}2 S^{\rm int}_{\varepsilon,M}(\phi),
\tag{5.3}
\]
and Theorem 1.1 holds verbatim with $B_{ij}$ replaced by $B^{\rm int}_{ij}$ (because (5.1) is just another differentiable family of quadratic forms with the same quartic potential and volume factor).

### 5.2 Proposition 5.1 (exact trace and continuum comparison)

For all $s\in(0,1)$ and all $\varepsilon>0$,
\[
\sum_{i=1}^3b^{\rm int}_{ii}(k)=s\,\lambda^{\rm int}_\varepsilon(k)
\quad\Longrightarrow\quad
\sum_i Q^{\rm int}_{ii}
=\Big(s-\frac32\Big)S^{\rm int,kin}_\varepsilon-\frac32 S^{\rm pot}_\varepsilon,
\tag{5.4}
\]
so the trace identity has the same form as (1.12). Moreover, as $\varepsilon\to0$ at fixed physical momentum $k$ (and fixed $h$),
\[
\lambda^{\rm int}_{\varepsilon,h}(k)\longrightarrow \big(g^{ij}k_ik_j\big)^s=\big((I+h)_{ij}k^ik^j\big)^s,
\qquad
b^{\rm int}_{ij}(k)\longrightarrow b^{\rm cont}_{ij}(k)=s|k|^{2s-2}k_ik_j
\tag{5.5}
\]
(the first by the Riemann/Ewald convergence of the metricized jump sum, the second by differentiating the locally uniform convergence, or directly from the Riesz asymptotics of (5.2)). Thus the integral discretization has the same nonlocal continuum strain kernel (3.2) and the same locality obstruction as the spectral one.

The subleading lattice corrections differ: from `smy4pcj4c/m3` Theorem 2.2 and Corollary 2.4,
\[
\lambda^{\rm sp}_\varepsilon(k)=|k|^{2s}
-\frac{s\varepsilon^2}{12}|k|^{2s+2}\Big(\frac35+h_4(\hat k)\Big)+O(\varepsilon^4|k|^{2s+4}),
\tag{5.6}
\]
\[
\lambda^{\rm int}_\varepsilon(k)=|k|^{2s}
+\frac{Z_3(1+2s)}{6A_s}\varepsilon^{2-2s}|k|^2
+\frac{\varepsilon^{4-2s}}{A_s}|k|^4\big(\alpha_s+\beta_s h_4(\hat k)\big)+O(\varepsilon^{6-2s}|k|^6),
\tag{5.7}
\]
where $A_s=1/c_{3,s}$ and $Z_3$ is the cubic Epstein zeta. Accordingly, the spectral stress symbol has a nonlocal correction of homogeneity $2s+2$ at order $\varepsilon^2$ (relative $O(\varepsilon^2|k|^2)$; tail correction $O(|z|^{-5-2s})$), whereas the integral stress symbol has analytic local polynomial corrections beginning at order $\varepsilon^{2-2s}$ and degree $2$, and its leading nonanalytic term at $k=0$ is the same $s|k|^{2s-2}k_ik_j$; its large-$|z|$ power tail therefore has the same leading constant (2.3) with only faster-decaying/short-range corrections. The exact finite-sum verification of (5.2) and the trace identity is in `verify.py` S8.

---

## 6. Relation to $O(3)$ invariance; what is and is not proved

1. **The strain response is an external spin-2 probe, not an $O(3)$ order parameter.** The metric perturbation $h^{ij}$ is an external symmetric rank-2 source; under $O(3)$ the continuum response tensor $b^{\rm cont}_{ij}(p)=s|p|^{2s-2}p_ip_j$ decomposes into a trace scalar and a spin-2 part and is nonzero in the $O(3)$-invariant free theory. Thus Theorem 1.1/3.1 cannot by itself prove or disprove $O(3)$ of DGR accumulation points. This is consistent with the archived DGR symmetry analysis: the obstruction to $O(3)$ is the $B_3$-invariant scalar harmonic $h_4$ channel of the measure, not the external metric stress response (`smy4pcj4c/m2,m3,m5`, `smy4920nh/m3`).
2. **What the strain identities do establish.** They give an exact, nonperturbative finite-volume definition of the lattice metric stress tensor for both spectral and integral discretizations, with exact trace identity (1.12) and exact Ward identity (1.9), valid for all DGR parameters including $m^2-r<0$. They show that the continuum free strain response is the nonlocal pseudodifferential kernel $s|p|^{2s-2}p_ip_j$, that no local finite-order quadratic tensor can reproduce it for $0<s<1$, and that this nonlocality persists at first order in $\lambda$ after the DGR mass renormalization. In particular, any construction of a *local* interacting stress tensor for DGR cannot come from the naive metric variation of the fractional kinetic term; it would require a genuinely nonperturbative cancellation or a different (non-metric) definition.
3. **Open problems unchanged.** There is no claim here of $O(3)$ invariance of DGR accumulation points, of clustering or a mass gap, or of the existence/nonexistence of a nonperturbative interacting local stress tensor. The finite-volume identities hold for every finite lattice but do not control the continuum limit of the *interacting* stress insertion uniformly; the first-order statement is perturbative. The archived results (`smy4pcj4c/README`, `smy4920nh/m7,m8`, `smy4nezdq/README`) remain the reference for the open OS inputs.

---

## 7. Verification and exact numerical values

`verify.py` performs 54 deterministic checks; `verify_output.txt` is the saved output (`ALL CHECKS PASSED`). The main exact checks are:

- symbolic derivatives of $Q_{\varepsilon,h}^s$ and the trace identity $\sum_i b_{ii}=s\lambda$ (S1);
- Riesz Fourier transform constants and the exact inverse-FT formula (2.5), with $A=-K_{3,s}$ (S2);
- finite-torus exact identities on $N=6$, $\varepsilon=0.7$, $s=0.8$, $m^2=1.2$: pointwise trace identity, reality/evenness, and numerical finite-difference verification of (3.4) to $10^{-10}$ (S3);
- Isserlis Wick contraction $\operatorname{Cov}(\phi_x\phi_y,\phi_w^4)=12C_{xw}C_{yw}C(0)$, lattice convolution identity, and exact cancellation of the one-loop covariance by the DGR mass counterterm $r=3\lambda C(0)$ (S4);
- symbolic linearized Ward source (4.7) (S5);
- FFT verification of the tail (2.3) on a $128^3$ grid at $s=0.8$; numerical values include $K_{3,0.8}=0.110683858970$, $K_{3,0.75}=0.119050567377$, $K_{3,0.9}=0.073487221229$ (S2,S6);
- integral discretization termwise metric derivative (5.2), trace identity (5.4), and a finite-difference check of the jump-sum derivative (S8);
- exact trace/Euler algebra, the corrected free trace identity (1.13), the rescaled scaling identity and its Jacobian term (1.17c–d), and the $s=1$ improvement coefficient $c=1/16$ in standard normalization (S9); symbolic factor check of (3.3) against (3.1)/(3.4) and of the propagator-normalization coefficient $\alpha=3C(0)$ in Prop. 4.3 (S2,S5).

All quoted constants are outputs of `verify.py`; no numerical value in the text is imported without recomputation.
