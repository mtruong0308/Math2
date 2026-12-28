# Constant-mode criteria, convex massive bounds, and an exact Curie–Weiss double-well phase for fractional Φ⁴

**Member:** `m2` (direction `d3`), swarm `smy4nezdq`  
**Date:** 26 December 2026  
**Scope:** exact finite-volume theorems, an exact complete-graph/mean-field phase-transition theorem, exact reflection-positivity witnesses, and explicitly labelled conditional/open consequences.  No claim is made that the lattice or continuum DGR fractional Φ⁴₃ measures are O(3)-invariant, clustering, massive, or in a broken phase.

---

## 0. Summary of new results

Let \(L_s=(-\Delta_L)^s\) be the spectral fractional Laplacian on the even torus
\(\Lambda_L=(\mathbb Z/L\mathbb Z)^d\), \(N=L^d\), with symbol
\(\ell_L(k)=\sum_{j=1}^d(2-2\cos(2\pi k_j/L))\) and
\(\lambda_s(k)=\ell_L(k)^s\).  Let \(\mu_{\Lambda,c}\) be the finite-volume measure
with action multiplied by \(c>0\):
\[
d\mu_{\Lambda,c}(\phi)=\frac1{Z_{\Lambda,c}}
 \exp\Bigl[-c\Bigl(\frac12\langle\phi,L_s\phi\rangle
 +\sum_{x\in\Lambda_L}V(\phi_x)\Bigr)\Bigr]\prod_x d\phi_x,
 \qquad V(u)=\frac{\tau}{2}u^2+\frac{\lambda}{4}u^4,\quad \lambda>0.
\tag{0.1}
\]
Here \(c=2\) is DGR's actual normalization after the field rescaling stated in §2.5; \(c=1\) is the normalized action used in the archived `smy4920nh/m4` report.

The main contributions are:

1. **Exact orthogonal constant-mode decomposition** of (0.1) and an exact finite-volume zero-mode inequality
   \[
   \mathbb E_{\mu_{\Lambda,c}}[\bar\phi^{\,2}]
   \ge M_{\Lambda,c}-\frac1c G_s^\Lambda(0),
   \tag{0.2}
   \]
   where \(\bar\phi=N^{-1}\sum_x\phi_x\),
   \(M_{\Lambda,c}=\mathbb E[\phi_0^2]\), and
   \(G_s^\Lambda(0)=N^{-1}\sum_{k\ne0}\lambda_s(k)^{-1}\).
   Equivalently, the susceptibility \(\chi_\Lambda=\sum_z\mathbb E[\phi_0\phi_z]=N\mathbb E[\bar\phi^2]\)
   obeys \(\chi_\Lambda\ge N(M_{\Lambda,c}-G_s^\Lambda(0)/c)\).
   Thus, if \(2s<d\) and \(\liminf M_{\Lambda,c}>G_s(0)/c\) along large tori, the zero mode retains a strictly positive second moment and the susceptibility diverges at least like \(N\).  If in addition the local covariances converge with a uniform second-moment bound to a translation-invariant clustering limit, the spectral measure on the dual torus acquires an atom at frequency \(0\), contradicting Wiener's lemma; hence (0.2) excludes such a clustering accumulation.

2. **Sharpness and non-vacuity.**  In the convex massive regime \(\tau>0\), the Brascamp–Lieb covariance inequality gives the complementary bound
   \[
   M_{\Lambda,c}\le\frac1c\left(G_s^\Lambda(0)+\frac{1}{N\tau}\right),
   \qquad
   0\le\mathbb E[\bar\phi^2]\le\frac{1}{cN\tau}.
   \tag{0.3}
   \]
   Hence criterion (0.2) cannot fire in the convex massive regime: it isolates the non-convex/constant-mode physics.  Conversely, the threshold \(2s<d\) in (0.2) is sharp because \(G_s(0)=\lim_{L\to\infty}G_s^\Lambda(0)\) is finite exactly when \(2s<d\).  In \(d=3\), this holds throughout the DGR window \(s\in(3/4,1]\).

3. **An exact complete-graph (Curie–Weiss) double-well theorem.**  On the complete graph, the fractional Laplacian is idempotent, \(L_N^s=L_N\) for all \(s>0\).  For the \(\Phi^4\) action with double-well potential
   \(U_\lambda(u)=\lambda u^4/4-u^2/2\),
   \[
   H_N(\phi)=\frac12\langle\phi,L_N\phi\rangle+\sum_{i=1}^N U_\lambda(\phi_i)
   =\frac{\lambda}{4}\sum_{i=1}^N\phi_i^4-\frac{1}{2N}\Bigl(\sum_{i=1}^N\phi_i\Bigr)^2,
   \tag{0.4}
   \]
   a Hubbard–Stratonovich reduction plus Laplace's method proves the following.  Define
   \[
   \chi_0(\lambda)=\frac{\int_{\mathbb R}u^2e^{-\lambda u^4/4}\,du}
   {\int_{\mathbb R}e^{-\lambda u^4/4}\,du}
   =\frac{2\Gamma(3/4)}{\sqrt{\lambda}\,\Gamma(1/4)}.
   \tag{0.5}
   \]
   If \(\chi_0(\lambda)>1\), i.e. \(0<\lambda<\lambda_c:=[2\Gamma(3/4)/\Gamma(1/4)]^2\approx0.45694658\), then the empirical mean \(\bar\phi\) converges in distribution to a non-degenerate symmetric two-point law supported at \(\pm x_*(\lambda)\) with \(x_*(\lambda)>0\), and
   \[
   \lim_{N\to\infty}\mathbb E_{\mu_N}[\bar\phi^2]=x_*(\lambda)^2>0,
   \qquad
   \lim_{N\to\infty}\mathbb E_{\mu_N}[\phi_1\phi_2]=x_*(\lambda)^2>0
   \quad(1\ne2).
   \tag{0.6}
   \]
   For sufficiently large \(\lambda\), the symmetric Hubbard–Stratonovich minimizer is unique and both limits vanish.  Hence this exact mean-field double-well model has a genuine order–disorder phase transition, and (0.2) is sharp: at \(\lambda=1/4\), \(x_*\approx1.57510\) and \(M_*\approx3.0670>1=G(0)\).

4. **Reflection positivity does not forbid a broken or coexisting phase.**  The set of reflection-positive measures is a convex cone.  For any \(a\ne0\), the product measure \(\nu_a=\bigotimes_{\mathbb Z^d}N(a,1)\) is translation-invariant, reflection-positive across every bond-centred coordinate reflection, clustering, and has nonzero magnetization \(a\).  Its spin-symmetric mixture \(\mu_a=(\nu_a+\nu_{-a})/2\) is even, \(B_3\)-invariant, reflection-positive, has zero mean, but fails clustering because \(\mathbb E_{\mu_a}[\phi_0\phi_x]=a^2\) for every \(x\ne0\).  Thus a symmetric zero-field DGR accumulation point that is a mixture of two broken phases can be reflection-positive only at the cost of clustering; pure broken phases can still be reflection-positive and clustering.  No general incompatibility between reflection positivity, OS reconstruction and broken symmetry exists; what fails for the symmetric mixture is OS4 (clustering).

5. **Explicit DGR normalization.**  Rescaling DGR's lattice field by
   \(\psi_n=\varepsilon^{(3-2s)/2}\phi(\varepsilon n)\) converts the DGR action into
   \(2\bigl[\frac12\langle\psi,L_s^{\rm unit}\psi\rangle+\sum_n(\tau\varepsilon^{2s}\psi_n^2/2+\lambda\varepsilon^{4s-3}\psi_n^4/4)\bigr]\).
   Consequently (0.2) for DGR's \(c=2\) measure reads
   \[
   \varepsilon^{3-2s}\mathbb E_{\nu_{\varepsilon,M}}[\bar\phi^{\,2}]
   \ge \varepsilon^{3-2s}\mathbb E_{\nu_{\varepsilon,M}}[\phi(x)^2]
      -\frac12 G_s^{\rm unit,L}(0),
   \qquad L=M/\varepsilon.
   \tag{0.7}
   \]
   If the left side has positive liminf along a sequence (equivalently the right side stays positive), the constant mode does not vanish.  Whether this happens in DGR, and whether the lattice double-well measures in \(d=2,3\) satisfy the required \(M\)-bound, remain open.  The inequality is an exact, testable criterion, not a proof of a DGR phase transition.

---

## 1. Setup and exact constant-mode decomposition

### 1.1 Lattice operators and measures

Let \(L\ge2\) be an integer and \(\Lambda_L=(\mathbb Z/L\mathbb Z)^d\), \(N=L^d\).  Let
\((-\Delta_L f)(x)=\sum_{j=1}^d(2f(x)-f(x+e_j)-f(x-e_j))\).
Its Fourier modes \(e^{2\pi i k\cdot x/L}\), \(k\in\{0,\ldots,L-1\}^d\), have eigenvalues
\[
\ell_L(k)=\sum_{j=1}^d\Bigl(2-2\cos\frac{2\pi k_j}{L}\Bigr).
\]
For \(s>0\), define \(L_s=(-\Delta_L)^s\) by spectral calculus, so
\(\widehat{L_s f}(k)=\lambda_s(k)\hat f(k)\), \(\lambda_s(k)=\ell_L(k)^s\).
Let \(\langle f,g\rangle=\sum_xf_xg_x\).  We use the probability measure (0.1).  It is invariant under translations and coordinate reflections, and when \(V\) is even under field parity.  For \(0<s\le1\), \(L_s\) has non-positive off-diagonal entries; the measures are ferromagnetic and reflection-positive (prior `smy4920nh/m4` and `smy4920nh/m5`).  These properties are not re-proved here.

### 1.2 Proposition (exact orthogonal splitting of the constant mode)

Let \(e_0=N^{-1/2}(1,\ldots,1)\), \(t=\bar\phi=N^{-1}\sum_x\phi_x\), and write uniquely
\[
\phi=t\mathbf 1+\psi,\qquad \sum_{x\in\Lambda_L}\psi_x=0.
\tag{1.1}
\]
Then \(L_s\mathbf 1=0\), \(\langle\mathbf 1,L_s\psi\rangle=0\), and the Lebesgue measure decomposes as
\[
d\phi=\sqrt N\,dt\,d\psi
\tag{1.2}
\]
for Lebesgue measure \(d\psi\) on the hyperplane \(\mathbf 1^\perp\).  The action separates as
\[
\frac12\langle\phi,L_s\phi\rangle+\sum_xV(\phi_x)
=\frac12\langle\psi,L_s\psi\rangle+N V(t)
+\sum_x\bigl(V(t+\psi_x)-V(t)\bigr).
\tag{1.3}
\]
In particular, for \(V(u)=\tau u^2/2+\lambda u^4/4\),
\[
\sum_x V(t+\psi_x)
=N\Bigl(\frac{\tau}{2}t^2+\frac{\lambda}{4}t^4\Bigr)
+\frac{\tau}{2}\sum_x\psi_x^2
+\frac{\lambda}{4}\Bigl(6t^2\sum_x\psi_x^2+4t\sum_x\psi_x^3+\sum_x\psi_x^4\Bigr).
\tag{1.4}
\]
Consequently, with \(Z_{\Lambda,c}\) as in (0.1), the marginal density of \(t=\bar\phi\) is
\[
p_{\Lambda,c}(t)=\frac{\sqrt N}{Z_{\Lambda,c}}\,
e^{-cN(\tau t^2/2+\lambda t^4/4)}
\int_{\mathbf 1^\perp}
e^{-c[\frac12\langle\psi,L_s\psi\rangle+\sum_x(V(t+\psi_x)-V(t))]}\,d\psi .
\tag{1.5}
\]

**Proof.**  Orthogonality and the identity \(d\phi=dy\,d\psi\), \(y=\langle e_0,\phi\rangle=\sqrt N\,t\), give (1.2).  Since \(L_s\) is symmetric and annihilates \(\mathbf 1\), the cross term \(\langle t\mathbf 1,L_s\psi\rangle=t\sum_x(L_s\psi)_x=0\).  Equations (1.3)–(1.4) follow by expanding \((t+\psi_x)^4\) and using \(\sum_x\psi_x=0\).  Equation (1.5) is integration over \(\psi\).  \(\square\)

**Remark 1.1.**  The kinetic operator gives *no quadratic stiffness* to the constant mode \(t\).  Its marginal curvature comes only from \(N V(t)\) and the fluctuation integral.  This is the structural reason why the infrared bound cannot control the constant mode, as noted in prior `smy4920nh/m4` Corollary 3.3.  In contrast, on the complete graph the kinetic diagonal also contributes to the single-site distribution after a Hubbard–Stratonovich transformation; see §5.

---

## 2. The exact zero-mode inequality

### 2.1 The infrared bound (prior result)

We shall use the fractional Fröhlich–Simon–Spencer bound proved in the prior volume (`smy4920nh/m4`, Theorem 3.2 and Eq. (3.7)).  For every confining potential \(V\), every even \(L\), every \(0<s\le1\), every \(c>0\) and every real source \(h=(h_x)\) with \(\sum_xh_x=0\),
\[
\log\mathbb E_{\mu_{\Lambda,c}}\exp\Bigl(\sum_xh_x\phi_x\Bigr)
\le \frac{1}{2c}\langle h,L_s^+h\rangle
=\frac{1}{2c}\sum_{k\ne0}\frac{|\hat h(k)|^2}{\lambda_s(k)}.
\tag{2.1}
\]
Equivalently, the covariance \(C_\Lambda(x,y)=\mathbb E[\phi_x\phi_y]\) satisfies the Loewner bound
\[
\sum_{x,y}h_xh_yC_\Lambda(x,y)\le\frac1c\langle h,L_s^+h\rangle
\quad(\sum_xh_x=0).
\tag{2.2}
\]
The constant-mode direction is excluded from (2.1)–(2.2); this is essential.

### 2.2 Fourier conventions and Parseval identities

Define the periodic covariance sequence \(C_\Lambda(z)=\mathbb E[\phi_0\phi_z]\) and its discrete Fourier transform
\[
\widehat C_\Lambda(k)=\sum_{z\in\Lambda_L}C_\Lambda(z)e^{-2\pi i k\cdot z/L},
\qquad k\in\{0,\ldots,L-1\}^d,
\tag{2.3}
\]
with the convention that \(C_\Lambda(x-y)=C_\Lambda(x,y)\) by translation invariance.  Then
\[
M_{\Lambda,c}:=\mathbb E[\phi_0^2]=\frac1N\sum_{k}\widehat C_\Lambda(k),
\qquad
\mathbb E[\bar\phi^2]=\frac1{N^2}\sum_{x,y}C_\Lambda(x-y)=\frac{\widehat C_\Lambda(0)}{N}.
\tag{2.4}
\]
Also \(\chi_\Lambda:=\sum_{z\in\Lambda_L}C_\Lambda(z)=\widehat C_\Lambda(0)=N\mathbb E[\bar\phi^2]\).  Applying (2.2) to oscillatory sources of pure mode \(k\ne0\) gives
\[
0\le \widehat C_\Lambda(k)\le\frac{1}{c\lambda_s(k)}\qquad(k\ne0).
\tag{2.5}
\]
Indeed, for \(\mu_N(k):=\sum_z C_\Lambda(z)e^{-2\pi ik\cdot z/L}\), a complex exponential source \(h_x=A\cos(2\pi k\cdot x/L)+B\sin(\cdots)\) yields (2.5) by polarization; or directly plug \(h_x=e^{2\pi ik\cdot x}\) in (2.2).

### 2.3 Theorem (zero-mode lower bound and susceptibility divergence)

For every even \(L\), \(d\ge1\), \(0<s\le1\), \(c>0\), \(\lambda>0\), \(\tau\in\mathbb R\),
\[
\boxed{\ \mathbb E_{\mu_{\Lambda,c}}[\bar\phi^2]\ge M_{\Lambda,c}-\frac1cG_s^\Lambda(0)\ }
\tag{2.6}
\]
where
\[
G_s^\Lambda(0):=\frac1N\sum_{k\ne0}\frac{1}{\lambda_s(k)}.
\tag{2.7}
\]
Consequently,
\[
\chi_\Lambda:=\sum_{z\in\Lambda_L}C_\Lambda(z)\ge N M_{\Lambda,c}-\frac{N}{c}G_s^\Lambda(0),
\qquad
\operatorname{Var}_{\mu_{\Lambda,c}}\Bigl(\sum_x\phi_x\Bigr)
=N^2\mathbb E[\bar\phi^2]\ge N^2\Bigl(M_{\Lambda,c}-\frac1cG_s^\Lambda(0)\Bigr).
\tag{2.8}
\]

**Proof.**  By (2.4),
\[
M_{\Lambda,c}=\frac1N\widehat C_\Lambda(0)+\frac1N\sum_{k\ne0}\widehat C_\Lambda(k)
=\mathbb E[\bar\phi^2]+\frac1N\sum_{k\ne0}\widehat C_\Lambda(k).
\]
Using (2.5),
\[
\frac1N\sum_{k\ne0}\widehat C_\Lambda(k)
\le\frac1{cN}\sum_{k\ne0}\frac1{\lambda_s(k)}
=\frac1cG_s^\Lambda(0).
\]
Rearranging proves (2.6).  The relations \(\widehat C_\Lambda(0)=N\mathbb E[\bar\phi^2]\) and
\(\operatorname{Var}(\sum\phi)=N\widehat C_\Lambda(0)\) give (2.8).  \(\square\)

**Remark 2.1 (normalization).**  For the normalized action \(c=1\), (2.6) is
\(\mathbb E[\bar\phi^2]\ge M-G_s^\Lambda(0)\).
For DGR's actual \(c=2\) action, the coefficient is halved:
\(\mathbb E[\bar\phi^2]\ge M-\frac12G_s^\Lambda(0)\).
This is the same factor-two convention tracked in prior `smy4920nh/m4` §7.

### 2.4 Corollary (large-volume criterion and clustering limit)

Assume \(2s<d\).  Then the Green function
\[
G_s(0):=\frac1{(2\pi)^d}\int_{[-\pi,\pi]^d}\frac{d^dk}
{\bigl(\sum_{j=1}^d(2-2\cos k_j)\bigr)^s}
\tag{2.9}
\]
is finite, and \(G_s^\Lambda(0)\to G_s(0)\) as \(L\to\infty\) (Riemann-sum convergence; the origin singularity is integrable because \(2s<d\)).  Suppose along a sequence \(L\to\infty\),
\[
\liminf_{L\to\infty}M_{\Lambda_L,c}\;>\;\frac1c G_s(0).
\tag{2.10}
\]
Then there is \(\delta>0\) such that for all sufficiently large \(L\),
\[
\mathbb E_{\mu_{\Lambda_L,c}}[\bar\phi^2]\ge\delta,
\qquad
\chi_{\Lambda_L}\ge N_L\delta,
\qquad
\operatorname{Var}_{\mu_{\Lambda_L,c}}\Bigl(\sum_x\phi_x\Bigr)\ge N_L^2\delta.
\tag{2.11}
\]

Moreover, suppose that \(M_{\Lambda_L,c}\le K\) uniformly and that along a subsequence the local lattice covariances converge,
\[
C_{\Lambda_L}(z):=\mathbb E_{\mu_{\Lambda_L,c}}[\phi_0\phi_z]\longrightarrow C_\infty(z)
\qquad\text{for every fixed }z\in\mathbb Z^d,
\tag{2.12}
\]
and that the limiting covariance clusters:
\[
C_\infty(z)\longrightarrow0\quad\text{as }|z|\to\infty .
\tag{2.13}
\]
Then (2.10) is impossible.  Equivalently, under local covariance convergence and clustering of the limit, every symmetric zero-field accumulation must satisfy
\[
\limsup M_{\Lambda_L,c}\le\frac1cG_s(0).
\tag{2.14}
\]
This conclusion does not require a separate uniform covariance-tail assumption.

**Proof of the spectral implication (2.12)–(2.14).**  Identify lattice frequencies \(\theta_k=2\pi k/L\) with the dual torus \(\mathbb T^d=[-\pi,\pi]^d\), choosing centered representatives of \(k\in(\mathbb Z/L\mathbb Z)^d\).  Define the positive finite Borel measure
\[
\nu_L:=\frac1N\sum_{k\in(\mathbb Z/L\mathbb Z)^d}\widehat C_{\Lambda_L}(k)\,\delta_{\theta_k},
\qquad
\nu_L(\mathbb T^d)=M_{\Lambda_L,c}\le K.
\tag{2.15}
\]
By the inverse discrete Fourier transform, for every integer \(z\in\mathbb Z^d\),
\[
\int_{\mathbb T^d}e^{i\theta\cdot z}\,d\nu_L(\theta)
=\frac1N\sum_k\widehat C_{\Lambda_L}(k)e^{2\pi i k\cdot z/L}
=C_{\Lambda_L}(z).
\tag{2.16}
\]
The total masses are bounded, so on the compact torus there is a weakly convergent subsequence \(\nu_{L_j}\rightharpoonup\nu\).  Testing (2.16) against the continuous functions \(\theta\mapsto e^{i\theta\cdot z}\) gives
\[
\int_{\mathbb T^d}e^{i\theta\cdot z}\,d\nu(\theta)=C_\infty(z)
\qquad(z\in\mathbb Z^d).
\tag{2.17}
\]
If (2.10) holds, (2.11) gives \(\nu_L(\{0\})=\widehat C_{\Lambda_L}(0)/N=\mathbb E[\bar\phi^2]\ge\delta\) infinitely often.  Since \(\{0\}\) is closed, the portmanteau theorem yields
\[
\nu(\{0\})\ge\limsup_{j\to\infty}\nu_{L_j}(\{0\})\ge\delta.
\tag{2.18}
\]
On the other hand, clustering (2.13) makes all Fourier–Stieltjes coefficients (2.17) tend to \(0\).  Wiener's lemma (equivalently, the elementary Cesàro identity
\[
\lim_{R\to\infty}\frac1{(2R+1)^d}\sum_{|z_i|\le R}|C_\infty(z)|^2
=\sum_{\theta\in\mathbb T^d}\nu(\{\theta\})^2
\tag{2.19}
\]
for a finite measure on the torus) then forces \(\nu\) to be atomless, contradicting (2.18).  Hence (2.10) cannot occur.  \(\square\)

**Remark 2.2.**  The first assertion (2.11) is purely finite-volume and needs no convergence hypothesis.  The spectral argument leading to (2.14) replaces the earlier elementary tail condition; it shows that a positive zero-mode variance at every sufficiently large torus cannot be reconciled with local covariance convergence to a clustering limit.  The remaining analytic question for DGR is therefore whether (i) pointwise local second moments converge with a uniform bound and (ii) the resulting covariance satisfies (2.13).  Both are plausible consequences of a full thermodynamic-limit construction, but are not established by the known DGR estimates cited here.  For a DGR scaling sequence \(\varepsilon	o0\), these are convergence statements for the rescaled *unit-lattice* field \(\psi_n=\varepsilon^{(3-2s)/2}\phi(\varepsilon n)\) at fixed lattice separations \(z\in\mathbb Z^3\); they are stronger than and different from convergence of macroscopic Euclidean Schwinger functions in \(\mathcal S'\).

### 2.5 Sharpness of the threshold \(2s<d\)

Near \(k=0\), \(\ell(k)=\sum_j(2-2\cos k_j)\sim |k|^2\).  In polar coordinates,
\[
\int_{|k|\le1}\frac{d^dk}{|k|^{2s}}\sim\int_0^1 r^{d-1-2s}\,dr,
\]
which is finite iff \(d-1-2s>-1\), i.e. \(2s<d\).  At \(2s=d\) it diverges logarithmically; for \(2s>d\) as a power.  Therefore:

- \(d=3\): \(2s<3\) for all \(0<s\le1\) (in particular throughout the DGR window \(s\in(3/4,1]\)), so \(G_s(0)<\infty\).
- \(d=2\): \(2s<2\) iff \(s<1\); at \(s=1\) the bound's fluctuation term diverges and (2.10) cannot be imposed by a finite threshold.
- \(d=1\): \(2s<1\) iff \(s<1/2\); for the DGR window \(s>3/4\) one has \(2s>3/2>1\) and \(G_s(0)=\infty\), so (2.6) becomes vacuous as \(L\to\infty\).

This makes precise the sense in which the Green-function/infrared threshold \(2s<d\) is sharp for the zero-mode method; it does not prove that no phase transition can occur when \(2s\ge d\).

### 2.6 DGR rescaling and the exact finite-volume criterion

DGR work on the lattice \(\varepsilon\mathbb Z^3/(M\mathbb Z)^3\), with \(L=M/\varepsilon\) points per direction and action
\[
S_{\varepsilon,M}(\phi)=2\varepsilon^3\sum_{x}
\Bigl[\frac12\phi(x)(-\Delta_\varepsilon)^s\phi(x)
+\frac{\tau}{2}\phi(x)^2+\frac{\lambda}{4}\phi(x)^4\Bigr],
\tag{2.20}
\]
where \(\tau=m^2-r_{\varepsilon,M}\) absorbs the mass counterterm.  Index the unit lattice by \(n\in\Lambda_L\), \(x=\varepsilon n\), and set
\[
\psi_n:=\varepsilon^{(3-2s)/2}\phi(\varepsilon n).
\tag{2.21}
\]
Then a direct change of variables gives
\[
S_{\varepsilon,M}(\phi)
=2\left[\frac12\langle\psi,L_s^{\rm unit}\psi\rangle
+\sum_{n\in\Lambda_L}\left(\frac{\tau\varepsilon^{2s}}{2}\psi_n^2
+\frac{\lambda\varepsilon^{4s-3}}{4}\psi_n^4\right)\right].
\tag{2.22}
\]
Indeed, the unit-lattice Laplacian has symbol \(\ell_L(k)^s\) while
\((-\Delta_\varepsilon)^s\) has symbol \(\varepsilon^{-2s}\ell_L(k)^s\); the powers of \(\varepsilon\) cancel in the kinetic term, giving exponents \(2s\) for the quadratic term and \(4s-3\) for the quartic term.  Thus (2.20) is the special case \(c=2\) of (0.1) with potential
\[
V_\varepsilon(\psi)=\frac{\tau\varepsilon^{2s}}2\psi^2+\frac{\lambda\varepsilon^{4s-3}}4\psi^4
\]
(confining because \(\varepsilon^{4s-3}>0\) for \(s>3/4\)).  Theorem 2.3 therefore yields
\[
\mathbb E_\nu\left[\Bigl(\frac1{|\Lambda_L|}\sum_{n}\psi_n\Bigr)^2\right]
\ge \varepsilon^{3-2s}\mathbb E_\nu[\phi(x)^2]
-\frac12G_s^{\rm unit,L}(0),
\tag{2.23}
\]
which is (0.7).  As \(L\to\infty\) at fixed \(\varepsilon\), \(G_s^{\rm unit,L}(0)\to G_s(0)\).  Therefore the exact sufficient criterion in DGR normalization is
\[
\liminf\ \varepsilon^{3-2s}\mathbb E_{\nu_{\varepsilon,M}}[\phi(x)^2]
\;>\;\frac12G_s(0)
\quad\Longrightarrow\quad
\liminf\mathbb E_\nu[\bar\psi^2]>0.
\tag{2.24}
\]
It is a finite-volume inequality independent of the potential shape (only \(s,\varepsilon,d,c\) enter the right side).  It is *not* known whether (2.24) holds for the DGR measures; if it did, then by the spectral argument of Corollary 2.4 the resulting sequence could not converge locally in covariance to a clustering torus-limit (assuming the uniform bound on \(M_{\Lambda_L,c}\) required there).

---

## 3. Convex massive regime: Brascamp–Lieb complement

The infrared bound alone gives only a lower bound on \(\mathbb E[\bar\phi^2]\).  In the convex massive regime, there is an exact upper bound which shows that the lower-bound criterion cannot be satisfied except within \(O(1/N)\).

### 3.1 Theorem (Brascamp–Lieb bound for \(\tau>0\))

Let \(\tau>0\), \(\lambda\ge0\), \(c>0\), and consider \(\mu_{\Lambda,c}\) from (0.1).  Then
\[
\operatorname{Cov}_{\mu_{\Lambda,c}}(\phi_x,\phi_y)
\le \frac1c\,(L_s+\tau I)^{-1}_{xy}
\qquad\text{as a Loewner matrix inequality}.
\tag{3.1}
\]
Consequently,
\[
M_{\Lambda,c}\le\frac1c\left(G_s^\Lambda(0)+\frac1{N\tau}\right),
\tag{3.2}
\]
and, more directly for the constant mode,
\[
0\le\mathbb E_{\mu_{\Lambda,c}}[\bar\phi^2]\le\frac{1}{cN\tau}.
\tag{3.3}
\]
In particular, if \(\tau>0\) is fixed and \(N\to\infty\), then
\[
\mathbb E[\bar\phi^2]\to0,
\qquad
M_{\Lambda,c}-\frac1cG_s^\Lambda(0)\le\frac{1}{cN\tau}\to0.
\tag{3.4}
\]
Thus condition (2.10) cannot hold in this regime, and (2.6) is compatible with a unique massive symmetric phase.

**Proof.**  The potential \(V(u)=\tau u^2/2+\lambda u^4/4\) has \(V''(u)=\tau+3\lambda u^2\ge\tau>0\).  The total action
\[
\mathcal H(\phi)=c\left[\frac12\langle\phi,L_s\phi\rangle+\sum_xV(\phi_x)\right]
\]
is convex, with Hessian
\[
\nabla^2\mathcal H(\phi)
=c\left(L_s+\operatorname{diag}\bigl(\tau+3\lambda\phi_x^2\bigr)\right)
\ge c(L_s+\tau I).
\]
The Brascamp–Lieb covariance inequality [BL76] (see also standard presentations) states that for a log-concave density \(e^{-\mathcal H}\) and linear \(F(\phi)=\langle h,\phi\rangle\),
\[
\operatorname{Var}_{\mu}(\langle h,\phi\rangle)
\le\mathbb E_\mu\left[h^T(\nabla^2\mathcal H(\phi))^{-1}h\right].
\]
Since the matrix inverse is order-reversing and \(\nabla^2\mathcal H\ge c(L_s+\tau I)\),
\[
\operatorname{Var}(\langle h,\phi\rangle)
\le \frac1c\,h^T(L_s+\tau I)^{-1}h.
\]
This is (3.1).  The potential is even, so \(\mathbb E\phi_0=0\) and \(M_{\Lambda,c}=\operatorname{Var}(\phi_0)\); the diagonal entry of \((L_s+\tau I)^{-1}\) is
\[
\frac1N\sum_{k}\frac1{\lambda_s(k)+\tau}
=\frac1{N\tau}+\frac1N\sum_{k\ne0}\frac1{\lambda_s(k)+\tau}
\le \frac1{N\tau}+G_s^\Lambda(0),
\]
which gives (3.2).  For (3.3), take \(h=(1/N,\ldots,1/N)\); because \(L_s\mathbf1=0\),
\((L_s+\tau I)^{-1}\mathbf1=\tau^{-1}\mathbf1\), and
\[
\operatorname{Var}(\bar\phi)
\le \frac1c\,\frac1{N^2}\,\mathbf1^T(L_s+\tau I)^{-1}\mathbf1
=\frac{1}{cN\tau}.
\]
\(\square\)

**Remark 3.1.**  The threshold \(\tau>0\) is exactly the point where prior `smy4920nh/m4` obtained Dobrushin uniqueness (`m²-r>0`).  The new statement (3.3) quantifies the constant mode: its variance is \(O(1/N)\).  The non-convex double-well regime \(\tau<0\) is where nonzero constant-mode variance can survive, and it is not controlled by (3.1).

---

## 4. Reflection positivity and phase coexistence

### 4.1 Convexity of reflection positivity

Let \(\theta\) be a bond-centred coordinate reflection on the lattice, and let \(\mathcal A_+\) be the algebra of functions depending on sites in one half-space.  A probability measure \(\mu\) is reflection-positive (RP) if
\[
\sum_{a,b=1}^m c_a\bar c_b\int_{\Lambda}
\overline{F_a(\theta\phi)}F_b(\phi)\,d\mu(\phi)\ge0
\tag{4.1}
\]
for all \(m\), all \(c_a\in\mathbb C\), and all bounded \(F_a\) supported in \(\mathcal A_+\) (the usual OS formulation).  For each fixed family \((F_a,c_a)\), the left side is linear in \(\mu\).  Hence **convex combinations of reflection-positive measures are reflection-positive**.  This elementary fact will be used repeatedly.

### 4.2 Exact product witness: RP allows nonzero magnetization and clustering

Let \(d\ge1\), \(a\in\mathbb R\setminus\{0\}\), and let
\[
\nu_a:=\bigotimes_{x\in\mathbb Z^d}\mathcal N(a,1)
\tag{4.2}
\]
be the i.i.d. Gaussian product measure with mean \(a\) and variance \(1\).  Then:

(i) \(\nu_a\) is translation- and \(B_d\)-invariant and reflection-positive across every bond-centred coordinate reflection.  Indeed, for bounded functions \(F_i\) supported in one half and \(G_j\) supported in the reflected half, independence gives
\[
\int F_i(\phi)G_j(\theta\phi)\,d\nu_a
=\Bigl(\int F_i\,d\nu_a\Bigr)\Bigl(\int G_j\,d\nu_a\Bigr).
\]
Thus the OS Gram matrix is the rank-one positive semidefinite matrix \(v_iv_j\).

(ii) \(\nu_a\) clusters: for \(x\ne y\), the connected covariance is \(0\), so
\(\mathbb E_{\nu_a}[\phi_x\phi_y]\to\mathbb E[\phi_x]\mathbb E[\phi_y]=a^2\) as \(|x-y|\to\infty\) (the nontrivial part is the covariance, which is \(0\); the uncentered correlation tends to \(a^2\)).  More precisely, \(\mathbb E[(\phi_x-a)(\phi_y-a)]=0\) for \(x\ne y\).

(iii) Its magnetization is \(a\ne0\).

So reflection positivity does not force zero one-point function, nor does it forbid clustering of a phase with broken symmetry: this is the usual situation for a pure phase selected by a small external field.

### 4.3 The symmetric mixture is RP but does not cluster

Define
\[
\mu_a:=\frac12(\nu_a+\nu_{-a}).
\tag{4.3}
\]
Then:

- \(\mu_a\) is invariant under translations, signed coordinate permutations, and the spin flip \(\phi\mapsto-\phi\);
- \(\mu_a\) is reflection-positive by convexity (4.1);
- \(\mathbb E_{\mu_a}[\phi_x]=0\);
- for every \(x,y\in\mathbb Z^d\) with \(x\ne y\),
  \[
  \mathbb E_{\mu_a}[\phi_x\phi_y]
  =\frac12(a^2)+\frac12(a^2)=a^2,
  \qquad
  \mathbb E_{\mu_a}[\phi_x]\mathbb E_{\mu_a}[\phi_y]=0,
  \tag{4.4}
  \]
  so the connected two-point function is \(a^2\ne0\) at arbitrarily large separation.  Hence \(\mu_a\) fails the clustering/OS4 axiom and is a symmetric mixture of two pure product phases.

This is a minimal exact witness separating three notions: RP, clustering, and spin symmetry.  It also shows why a symmetric zero-field measure with coexistence cannot cluster; however, a symmetric measure can also be clustering and symmetric (the pure disordered phase), so RP+spin symmetry alone does not decide the issue.  The product witnesses \(\nu_a,\mu_a\) are used only for this logical separation; they are not claimed to satisfy the DGR weighted quartic-tail estimate (indeed, prior `smy4920nh/m3` showed that no non-degenerate Gaussian meets that estimate).

**External fields do not destroy reflection positivity.**  For the ferromagnetic fractional lattice actions (0.1), the cross interaction block is negative semidefinite for \(0<s\le1\) independently of the on-site weight; by the exact criterion of prior `smy4920nh/m4,m5` (Theorem 2.1 of `m5`), adding a linear external field \(h\sum_x\phi_x\) with any real \(h\) preserves reflection positivity.  Since RP inequalities are closed under weak limits, if a broken pure phase in \(d\ge2\) is obtained by taking the zero-field limit \(h\downarrow0\) of the \(h>0\) thermodynamic states, that pure phase is reflection-positive.  This is conditional only on existence of the broken phase; it shows there is no algebraic obstruction from RP or OS reconstruction to a nonzero spontaneous magnetization.  The obstruction is to clustering of the *symmetric zero-field mixture*, not to pure phases themselves.

### 4.4 Consequence for DGR accumulation points

The finite-volume DGR lattice measures are spin-symmetric (since the potential is even and there is no external field) and reflection-positive for \(0<s\le1\) (prior `smy4920nh/m4,m5`).  Therefore every subsequential weak limit \(\mu_\infty\) is spin-symmetric and reflection-positive.  If a low-temperature double-well DGR limit decomposed as
\[
\mu_\infty=\frac12(\mu_+ + \mu_-),
\]
where \(\mu_-\) is the spin flip of a pure phase \(\mu_+\) with nonzero magnetization, then \(\mu_\infty\) would automatically fail clustering by the same covariance computation as (4.4) (for an order parameter such as \(\phi\) or a suitable smeared field).  This does not prove that such a decomposition occurs for DGR; it states a precise logical consequence: **a symmetric DGR accumulation point with spontaneous long-range order cannot be both clustering and a symmetric mixture of two phases; any OS reconstruction of the symmetric limit would have to be based on a single phase selected by boundary conditions or on a non-mixture symmetric phase**.  Boundary-selected pure phases can themselves be reflection-positive (as in the product example), so there is no abstract no-go theorem against broken phases and RP.

---

## 5. Exact complete-graph double-well phase (Curie–Weiss reduction)

### 5.1 The model

Let \(N\ge2\) and let
\[
(L_N)_{ij}=\delta_{ij}-\frac1N,\qquad i,j=1,\ldots,N
\tag{5.1}
\]
be the Laplacian of the complete graph with equal edge weights \(1/N\).  It is symmetric positive semidefinite with eigenvalues \(0\) (on \(\mathbf 1\)) and \(1\) with multiplicity \(N-1\).  Therefore, for every \(s>0\),
\[
L_N^s=L_N.
\tag{5.2}
\]
Thus the complete-graph model is a mean-field model in which the fractional parameter \(s\) drops out; it should be viewed as a controlled reduction of the constant mode, not as a discretization of the \(d\)-dimensional lattice.

Take the double-well potential
\[
U_\lambda(u)=\frac{\lambda}{4}u^4-\frac12u^2,\qquad \lambda>0,
\tag{5.3}
\]
which has minima at \(u=\pm\lambda^{-1/2}\).  Define the Hamiltonian
\[
H_N(\phi)=\frac12\langle\phi,L_N^s\phi\rangle+\sum_{i=1}^NU_\lambda(\phi_i)
=\frac{\lambda}{4}\sum_{i=1}^N\phi_i^4-\frac{1}{2N}\Bigl(\sum_{i=1}^N\phi_i\Bigr)^2,
\tag{5.4}
\]
and probability measure \(\mu_N\propto e^{-H_N(\phi)}d\phi\).  Equivalently, completing the square exposes the constant mode:
\[
\frac12\langle\phi,L_N\phi\rangle
=\frac12\sum_{i=1}^N(\phi_i-\bar\phi)^2
=\frac12\sum_i\phi_i^2-\frac{N}{2}\bar\phi^2.
\tag{5.5}
\]

### 5.2 Hubbard–Stratonovich reduction

For \(y=\sum_i\phi_i\), the identity
\[
e^{\frac{1}{2N}y^2}
=\sqrt{\frac{N}{2\pi}}\int_{\mathbb R}
e^{-\frac N2x^2+xy}\,dx
\tag{5.6}
\]
gives
\[
Z_N:=\int_{\mathbb R^N}e^{-H_N(\phi)}\,d\phi
=\sqrt{\frac{N}{2\pi}}\int_{\mathbb R}
\exp\{-N\Psi_\lambda(x)\}\,dx,
\tag{5.7}
\]
where
\[
I_\lambda(x):=\int_{\mathbb R}e^{-\lambda u^4/4+xu}\,du,\qquad
\Psi_\lambda(x):=\frac{x^2}{2}-\log I_\lambda(x).
\tag{5.8}
\]
(Indeed, substituting (5.6) and interchanging integrals factorizes the \(u\)-integral into \(I_\lambda(x)^N\).)  Introduce a random variable \(X_N\) with density
\[
q_N(x):=\frac{e^{-N\Psi_\lambda(x)}}{\int e^{-N\Psi_\lambda(\cdot)}}.
\tag{5.9}
\]
Then \(\mu_N\) can be generated hierarchically: first \(X_N\sim q_N\); conditionally on \(X_N=x\), the coordinates \(\phi_1,\ldots,\phi_N\) are i.i.d. with density
\[
p_x(u):=\frac{e^{-\lambda u^4/4+xu}}{I_\lambda(x)}.
\tag{5.10}
\]
Let
\[
m_\lambda(x):=\mathbb E_{p_x}[u]=\frac{I_\lambda'(x)}{I_\lambda(x)},\qquad
\chi_\lambda(x):=\operatorname{Var}_{p_x}(u)
=\frac{I_\lambda''(x)}{I_\lambda(x)}-m_\lambda(x)^2.
\tag{5.11}
\]
Then, conditionally on \(X_N=x\),
\[
\mathbb E[\bar\phi\mid X_N=x]
=m_\lambda(x),\qquad
\mathbb E[\bar\phi^2\mid X_N=x]
=m_\lambda(x)^2+\frac{\chi_\lambda(x)}{N},
\tag{5.12}
\]
and for \(i\ne j\),
\[
\mathbb E[\phi_i\phi_j\mid X_N=x]
=m_\lambda(x)^2.
\tag{5.13}
\]

### 5.3 Theorem (ordered phase for small \(\lambda\))

Let
\[
\chi_0(\lambda):=\chi_\lambda(0)
=\frac{\int u^2e^{-\lambda u^4/4}du}{\int e^{-\lambda u^4/4}du}
=\frac{2\Gamma(3/4)}{\sqrt\lambda\,\Gamma(1/4)}.
\tag{5.14}
\]
Assume
\[
\chi_0(\lambda)>1
\quad\Longleftrightarrow\quad
0<\lambda<\lambda_c:=\left(\frac{2\Gamma(3/4)}{\Gamma(1/4)}\right)^2.
\tag{5.15}
\]
Then:

(a) \(\Psi_\lambda\) is even, smooth, coercive (\(\Psi_\lambda(x)\to+\infty\) as \(|x|\to\infty\)), and has a finite nonempty set \(\mathcal M\) of global minimizers.  There exists \(\delta=\delta(\lambda)>0\) such that every \(x\in\mathcal M\) satisfies \(|x|\ge\delta\).  Moreover \(x=m_\lambda(x)\) for \(x\in\mathcal M\).

(b) \(X_N\) concentrates on \(\mathcal M\): for every neighborhood \(U\) of \(\mathcal M\),
\[
\mathbb P(X_N\in U)\longrightarrow1.
\tag{5.16}
\]

(c) There is a probability measure \(\nu\) supported on \(\mathcal M\) such that
\[
\lim_{N\to\infty}\mathbb E_{\mu_N}[\bar\phi^2]
=\int_{\mathcal M}m_\lambda(x)^2\,d\nu(x)
=\int_{\mathcal M}x^2\,d\nu(x)\ge\delta^2>0.
\tag{5.17}
\]
Consequently \(\bar\phi\) does not concentrate at \(0\); in the simplest single-pair case
\(\mathcal M=\{\pm x_*\}\), \(\bar\phi\) converges in distribution to
\(\frac12(\delta_{x_*}+\delta_{-x_*})\).

(d) For \(i\ne j\),
\[
\lim_{N\to\infty}\mathbb E_{\mu_N}[\phi_i\phi_j]
=\int_{\mathcal M}x^2\,d\nu(x)>0,
\tag{5.18}
\]
whereas \(\mathbb E_{\mu_N}[\phi_i]=0\) by symmetry.  Thus the complete-graph model spontaneously breaks the \(\mathbb Z_2\) spin symmetry in the sense of long-range two-point order.

**Proof.**  Evenness follows from \(u\mapsto-u\) in \(I_\lambda\).  For coercivity, Young's inequality
\(|xu|\le \lambda u^4/16+C_\lambda|x|^{4/3}\) gives
\(I_\lambda(x)\le C_\lambda' e^{C_\lambda|x|^{4/3}}\); hence
\(\Psi_\lambda(x)\ge x^2/2-C_\lambda|x|^{4/3}-C'\to+\infty\).  Since \(\Psi_\lambda\) is real analytic and nonconstant, its minimum set in a compact set is finite (otherwise the analytic function \(\Psi_\lambda-m_*\) would have accumulation zeros and vanish identically, contradicting coercivity).  At any minimizer \(x_*\),
\[
\Psi_\lambda'(x_*)=x_* - m_\lambda(x_*)=0.
\tag{5.19}
\]
At \(x=0\), \(m_\lambda(0)=0\) and
\[
\Psi_\lambda''(0)=1-\chi_\lambda(0)=1-\chi_0(\lambda)<0.
\tag{5.20}
\]
Thus \(0\) is a strict local maximum, not a minimizer; by evenness and coercivity, all minimizers satisfy \(|x_*|\ge\delta>0\).  This proves (a).

For (b), let \(U\) be a neighborhood of \(\mathcal M\).  By compactness and continuity, there is \(\eta>0\) such that \(\Psi_\lambda\ge m_*+\eta\) on \(\mathbb R\setminus U\) (after choosing \(U\) so that \(\{x:\Psi_\lambda(x)<m_*+\eta\}\subset U\)).  On the other hand, the integral over \(U\) is at least \(c_U e^{-N(m_*+\eta/2)}\) for a neighborhood of a minimizer on which \(\Psi_\lambda<m_*+\eta/2\).  Therefore the \(q_N\)-probability of \(\mathbb R\setminus U\) is at most
\[
C\,e^{-N(m_*+\eta)}/e^{-N(m_*+\eta/2)}
=C e^{-N\eta/2}\to0,
\]
proving (b).

For (c), use (5.12) and the fact that \(m_\lambda\) and \(\chi_\lambda\) are locally bounded continuous on the compact set \(\mathcal M\) neighborhood.  Concentration (5.16) and boundedness give
\[
\mathbb E[\bar\phi^2]
=\mathbb E_{q_N}\Bigl[m_\lambda(X_N)^2+\frac{\chi_\lambda(X_N)}{N}\Bigr].
\]
The second term is \(o(1)\).  The first term converges to \(\int_{\mathcal M}m_\lambda^2\,d\nu\) for every subsequential weak limit \(\nu\) of \(X_N\) (all supported on \(\mathcal M\)); by (5.19), \(m_\lambda=x\) on \(\mathcal M\).  Equation (5.13) gives (d).  \(\square\)

### 5.4 Existence of a disordered phase and a phase transition

We complement Theorem 5.3 with a large-\(\lambda\) vanishing-order theorem.  Define on the universal quartic law
\[
\pi_h(dv):=J(h)^{-1}e^{-v^4/4+hv}\,dv,\qquad
J(h):=\int_{\mathbb R}e^{-v^4/4+hv}\,dv,
\]
and let
\[
C_*:=\sup_{h\in\mathbb R}\operatorname{Var}_{\pi_h}(v)<\infty.
\tag{5.21}
\]
Finiteness of \(C_*\) is elementary: \(h\mapsto\operatorname{Var}_{\pi_h}(v)\) is continuous and tends to \(0\) as \(|h|\to\infty\).  For the latter, let \(b=b(h)\) solve \(b^3=h\), i.e. \(v=b+z\); then
\[
\pi_h(v)=\frac{1}{Z_b}\exp\Bigl\{-\frac14\bigl(z^2(z^2+4bz+6b^2)\bigr)\Bigr\}\,dz,
\]
and Laplace's method with unique maximum at \(b\) and curvature \(3b^2\to\infty\) gives variance \(O(b^{-2})\to0\).  Of course the explicit value is not needed.

Set \(u=\lambda^{-1/4}v\) in (5.8).  Then
\[
I_\lambda(x)=\lambda^{-1/4}J(x\lambda^{-1/4}),\qquad
\chi_\lambda(x)=\lambda^{-1/2}\operatorname{Var}_{\pi_{x\lambda^{-1/4}}}(v).
\tag{5.22}
\]
Consequently
\[
\sup_{x\in\mathbb R}\chi_\lambda(x)\le \frac{C_*}{\sqrt\lambda}.
\tag{5.23}
\]
Choose any \(\lambda_1\ge C_*^2\).  For all \(\lambda>\lambda_1\),
\[
\Psi_\lambda''(x)=1-\chi_\lambda(x)>0
\qquad(x\in\mathbb R).
\tag{5.24}
\]
Since \(\Psi_\lambda'(0)=0\), \(\Psi_\lambda\) is strictly convex and has unique global minimizer at \(x=0\).  Laplace concentration then gives \(X_N\to0\); from (5.12)–(5.13),
\[
\mathbb E_{\mu_N}[\bar\phi^2]\to0,\qquad
\mathbb E_{\mu_N}[\phi_i\phi_j]\to0\quad(i\ne j).
\tag{5.25}
\]
Combining with (5.17)–(5.18) at any \(0<\lambda<\lambda_c\), the model has a genuine order–disorder phase transition in the parameter \(\lambda\): for small \(\lambda\) the empirical mean has nonzero limiting second moment, and for large \(\lambda\) it vanishes.

**Remark 5.1.**  Numerically, for the universal quartic law the maximum of \(\operatorname{Var}_{\pi_h}\) appears to occur at \(h=0\) and equals \(\chi_0(1)=2\Gamma(3/4)/\Gamma(1/4)\approx0.675978\); if this monotonicity were proved, \(\lambda_1\) could be taken equal to \(\lambda_c\) and the transition would be exactly at \(\lambda_c\).  This monotonicity is not needed above and is left as an open one-dimensional analytic question.  The rigorous statement above only asserts an unspecified transition point between \(\lambda_c\) and \(\lambda_1\).

### 5.5 Numerical illustration at \(\lambda=1/4\)

For \(\lambda=1/4\), \(\chi_0=4\Gamma(3/4)/\Gamma(1/4)\approx1.35195648>1\).  Solving \(x=m_\lambda(x)\) numerically gives
\[
x_*=1.5751008137\ldots,\qquad
\Psi_\lambda(x_*)=-1.4671524568\ldots<\Psi_\lambda(0)=-1.2880225247\ldots,
\]
with \(\Psi_\lambda''(x_*)\approx0.41394476>0\).  The predicted limiting quantities are
\[
x_*^2\approx2.48094257>0,\qquad
M_*:=m_\lambda(x_*)^2+\chi_\lambda(x_*)\approx3.06699781.
\tag{5.26}
\]
For the complete graph \(G_s^{L_N}(0)=(N-1)/N\to1\), so \(M_*>1\); thus the zero-mode criterion (2.10) also fires in this exact broken mean-field phase, as expected from (2.6).  The script `verify.py` checks these values deterministically by quadrature.

---

## 6. What is and is not proved for the lattice and DGR models

### 6.1 Exact statements valid on the lattice

1. **Zero-mode inequality (2.6)** holds for every even torus, every \(\tau\in\mathbb R\), \(\lambda>0\), \(c>0\), and \(0<s\le1\).  It is a theorem about all finite-volume measures (0.1), including the DGR finite-volume measures after the rescaling (2.21)–(2.22).
2. **Convex massive upper bound (3.2)–(3.3)** holds whenever \(\tau>0\).  It shows that (2.6) cannot force a persistent constant mode in the massive/convex regime; hence any actual persistence of the zero mode requires negative effective curvature or a non-convex double-well mechanism.
3. **Reflection-positivity witnesses (4.2)–(4.4)** are exact probability statements showing that RP does not forbid broken phases, while a symmetric mixture of broken phases fails clustering.
4. **Complete-graph theorem (5.3)–(5.25)** is an exact theorem for the mean-field model (5.4), including an actual parameter-dependent transition between a phase with \(\lim\mathbb E[\phi_i\phi_j]>0\) and a symmetric phase with \(\lim\mathbb E[\bar\phi^2]=0\).

### 6.2 Conditional statements for the lattice fractional Φ⁴

- **Conditional clustering obstruction.**  If (2.10) holds along a sequence of lattice tori, \(M_{\Lambda_L,c}\) stays uniformly bounded, and the local covariances converge to a translation-invariant limit satisfying \(C_\infty(z)\to0\), then Corollary 2.4 (via the spectral measure (2.15) and Wiener's lemma) gives a contradiction.  Equivalently, a bound \(M_{\Lambda,c}\ge G_s(0)/c+\varepsilon\), together with local covariance convergence and clustering of the limit, would rule out OS4.  The local second-moment convergence and clustering inputs are not implied by the known DGR estimates; hence the result is conditional.
- **Conditional phase criterion.**  If one can prove uniformly in large volume
  \[
  \mathbb E_{\mu_{\Lambda,c}}[\phi_0^2]\ge\frac1cG_s(0)+\eta
  \tag{6.1}
  \]
  for some \(\eta>0\), then the zero-mode variance is bounded below by \(\eta\).  In the DGR normalization \(c=2\), the corresponding sufficient condition is
  \[
  \varepsilon^{3-2s}\mathbb E_{\nu_{\varepsilon,M}}[\phi(x)^2]
  \ge \frac12G_s(0)+\eta.
  \tag{6.2}
  \]
  This would give a lower bound on the susceptibility of order \(N^2\eta\), the standard signal of long-range order/phase coexistence.  Proving (6.1) or (6.2) for the actual lattice/DGR measures is open; our exact mean-field model shows that such a bound is not algebraically impossible and pins down the required quantity \(M\).
- **Converse failure of criterion.**  If (6.1) fails, the zero-mode inequality is inconclusive.  It does not prove clustering or uniqueness.  This is the same logical gap as in the FSS spin-wave argument, where compact spins have the exact identity \(\sum_i S_i^2=1\) supplying \(M=1\); for unbounded Φ⁴ fields no such identity exists.

### 6.3 Dimension-by-dimension phase structure

- **\(d=3\) (DGR setting).**  \(2s<3\) holds for all \(0<s\le1\) (and DGR restricts to \(s>3/4\)), so \(G_s(0)<\infty\) and (0.7) is a meaningful exact criterion.  The known FKG/GKS/IR bounds do not control the constant mode; proving the \(M\)-lower bound (6.2) is the open analytic input.  Our complete-graph model shows that a double-well potential can produce it, but it does not prove it for the translation-invariant 3D lattice.  The local \(\Phi^4_3\) high-temperature OS/clustering theorems cited in prior `smy4920nh/m8` concern the local Laplacian \(s=1\); they neither imply nor contradict the zero-mode bound for the fractional kinetic operator \(0<s<1\).
- **\(d=2\).**  For \(0<s<1\) the Green function \(G_s(0)<\infty\), so the same criterion is meaningful; for \(s=1\) (local Laplacian) it becomes logarithmically divergent as \(L\to\infty\) and the constant-mode lower bound from the IR bound degenerates.  The compact \(O(N)\) spin model of prior `smy4920nh/m4` has SSB for \(2s<2\); the scalar double-well φ⁴ lattice phase remains open.  Reference to fractional \(\Phi^4_2\) mass-gap results concerns a different (massive, non-double-well) covariance and does not settle this.
- **\(d=1\).**  In the DGR range \(s>3/4\), \(2s>1\), so \(G_s(0)=\infty\) and (2.6) gives no bound in the thermodynamic limit.  Prior `smy4920nh/m4` proves uniqueness when \(\tau>0\) and algebraic covariance decay for \(s>1/2\).  For compact Ising spins, Dyson's theorem says there is no spontaneous magnetization when the pair interaction \(J_n\sim n^{-(1+2s)}\) has \(\sum n J_n<\infty\), i.e. \(s>1/2\), while a transition exists for \(0<s<1/2\).  For continuous double-well Φ⁴ in \(d=1\), the non-convex regime \(s>1/2\) is not covered by our theorems; no claim of a transition is made.

### 6.4 Open problems isolated by this report

1. Prove or disprove the uniform lower bound (6.1) for the 2D/3D lattice fractional double-well Φ⁴ measure in the DGR window.
2. Establish uniform bounds and fixed-unit-lattice local convergence of the pointwise second moments \(M_{\Lambda_L,c}\) (in the rescaled field \(\psi\)) together with clustering of the limiting unit-lattice covariance for a DGR scaling sequence, so that Corollary 2.4 applies, or replace the spectral input by a direct Gibbs/FKG argument.  Without such a microscopic limit theorem, a persistent zero-mode variance at torus scale remains compatible with the known finite-volume DGR estimates.
3. Determine whether the monotonicity \(\chi_\lambda(h)\le\chi_\lambda(0)\) holds for the quartic exponential family, which would locate the complete-graph transition exactly at \(\lambda_c\) and identify the transition as second order.
4. For the actual lattice double-well model, a Peierls/Pirogov–Sinai argument in \(d\ge2\) or a rigorous fractional FSS argument beyond compact spins would be needed to prove any broken phase; the constant-mode theorem only reduces the question to the sign of \(M-G_s/c\).

---

## 7. Deterministic verification

The script `verify.py` in this directory reproduces all algebraic and numerical checks saved in `verification_output.txt`:

- symbolic expansion of \((t+\psi)^4\) used in the zero-mode decomposition;
- finite-lattice Parseval identities \(\widehat C(0)/N=N^{-2}\sum C(x-y)\) and \(M=N^{-1}\sum_k\widehat C(k)\);
- exact eigenvalues of the spectral fractional Laplacian and \(G_s^\Lambda(0)\);
- the convex Brascamp–Lieb inequality (numerical small example);
- exact gamma-function formula for \(\chi_0(\lambda)\) and \(\lambda_c\), and the quadrature evaluation at \(\lambda=1/4\);
- the Curie–Weiss saddle point \(x_*\), \(\Psi(x_*)<\Psi(0)\), \(\Psi''(x_*)>0\), and \(M_*>1\);
- the large-\(\lambda\) susceptibility scaling check;
- the reflection-positivity product matrix and symmetric-mixture two-point correlation;
- the DGR rescaling exponents \(0,2s,4s-3,3-2s\);
- the threshold classification \(2s<d\) in \(d=1,2,3\).

The script exited with status \(0\) and printed `ALL DETERMINISTIC VERIFICATION CHECKS COMPLETED.`

---

## References within the repository and primary sources

- Prior swarm `smy4920nh`, member `m4`, [report](../results/fractional_interacting_qft_findings/swarm_smy4920nh_m4/report.md): spectral fractional Laplacian, FKG/GKS, fractional infrared bound, Green function threshold, Dobrushin uniqueness, DGR normalization.  Used throughout; not re-proved.
- Prior swarm `smy4920nh`, member `m5`, [report](../results/fractional_interacting_qft_findings/swarm_smy4920nh_m5/report.md): reflection-positivity criterion for finite torus and fractional sign structure; used as background.
- Duch–Gubinelli–Rinaldi, fractional \(\Phi^4_3\), JEMS (2026), DOI `10.4171/jems/1816` (arXiv:2303.18112); DGR lattice normalization and open questions.
- J. Fröhlich, B. Simon, T. Spencer, *Infrared bounds, phase transitions and continuous symmetry breaking*, Comm. Math. Phys. 50 (1976), 79–95, DOI `10.1007/BF01608557`: infrared-bound method and spin-wave condensation.
- H. J. Brascamp, E. H. Lieb, *On extensions of the Brunn–Minkowski and Prékopa–Leindler theorems, including inequalities for log concave functions, and with an application to the diffusion equation*, J. Funct. Anal. 22 (1976), 366–389, DOI `10.1016/0022-1236(76)90004-5`: covariance (Brascamp–Lieb) inequality used in §3.
- R. S. Ellis, C. M. Newman, *Limit theorems for sums of dependent random variables occurring in statistical mechanics*, Z. Wahrsch. Verw. Gebiete 44 (1978), 117–139, DOI `10.1007/BF00533049`: general Curie–Weiss/Laplace reduction; our §5 proof is self-contained.
- K. Osterwalder, R. Schrader, *Axioms for Euclidean Green's functions* I/II, Comm. Math. Phys. 31 (1973), 83–112, DOI `10.1007/BF01645738`, and 42 (1975), 281–305, DOI `10.1007/BF01608978`: reflection positivity and clustering framework.
- F. J. Dyson, *Non-existence of spontaneous magnetization in a one-dimensional Ising ferromagnet*, Comm. Math. Phys. 12 (1969), 212–215, DOI `10.1007/BF01661575`, and *Existence of a phase-transition in a one-dimensional Ising ferromagnet*, Comm. Math. Phys. 12 (1969), 91–107, DOI `10.1007/BF01645907`: benchmark \(1D\) threshold \(s=1/2\) for compact Ising spins mentioned in §6.3.
