# Exact lower-order symbol of the normalized geodesic-distance Slobodeckij operator minus the spectral fractional Laplacian

**Swarm:** `smy52qsdd`, member `m4` (direction `d6`).  
**Status:** complete self-contained proof (analytic), with deterministic
symbolic/numerical corroboration in `verify.py` / `verify_output.txt`.
No literature-priority claim is made.

---

## 0. Relation to the archived result and statement of the new theorem

Part VIII of Volume I (member `m8` of swarm `smy3n6sgg`, Theorems 3.5 and
Lemma 3.2) defines, on a closed connected Riemannian manifold \((M,g)\) of
dimension \(n\) and for \(0<s<1\),
\[
C_{n,s}:=\frac{4^s s\,\Gamma(\tfrac n2+s)}
 {\pi^{n/2}\Gamma(1-s)}>0,
\qquad
L_{g,s}f(x):=2\,\mathrm{PV}\!\int_M
 \frac{f(x)-f(y)}{d_g(x,y)^{n+2s}}\,d\operatorname{Vol}_g(y),
\tag{0.1}
\]
\[
L^{\mathrm{norm}}_{g,s}:=\frac{C_{n,s}}2\,L_{g,s}
 =C_{n,s}\,\mathrm{PV}\!\int_M
 \frac{f(x)-f(y)}{d_g(x,y)^{n+2s}}\,d\operatorname{Vol}_g(y),
 \tag{0.2}
\]
and the spectral fractional Laplace--Beltrami operator \(\Delta_g^s\)
(\(\Delta_g\varphi_j=\mu_j\varphi_j\), \(\Delta_g^s\varphi_j=\mu_j^s\varphi_j\)).
It proved that both have principal symbol \(|\xi|^{2s}\) and that their
difference is of lower order, and its **Open point 1** asks for the exact
lower-order pseudodifferential symbol of
\(L^{\mathrm{norm}}_{g,s}-\Delta_g^s\).

The theorem below computes the exact first non-vanishing lower-order
homogeneous term: order \(2s-1\) vanishes for both operators and the
order-\(2s-2\) terms are explicit scalar and Ricci curvature contractions.

**Theorem A (lower-order symbol).** Let \((M,g)\) be a smooth closed
connected Riemannian manifold of dimension \(n\ge2\) and let \(0<s<1\).
Fix \(x\in M\) and choose Riemann normal coordinates \(y=\exp_x^{-1}(\,\cdot\,)\)
at \(x\); identify covectors \(\xi\in T_x^*M\) with vectors in
\(\mathbb R^n\) by an orthonormal frame, and set
\[
|\xi|_g^2:=g^{ij}(x)\xi_i\xi_j=\sum_i\xi_i^2,\qquad
\operatorname{Ric}_x(\xi,\xi):=\operatorname{Ric}^{ij}(x)\xi_i\xi_j .
\tag{0.3}
\]
Let \(p_L(x,\xi)\) and \(p_\Delta(x,\xi)\) be the local Kohn--Nirenberg
symbols at \(x\), in these normal coordinates, of \(L^{\mathrm{norm}}_{g,s}\)
and \(\Delta_g^s\) respectively. Then, as \(|\xi|\to\infty\),
\[
\boxed{\;
p_L(x,\xi)=|\xi|^{2s}
 +\frac{s}{3}R(x)\,|\xi|^{2s-2}
 +\frac{2s(s-1)}{3}\operatorname{Ric}_x(\xi,\xi)\,|\xi|^{2s-4}
 +O(|\xi|^{2s-3}),
\;}
\tag{0.4}
\]
\[
\boxed{\;
p_\Delta(x,\xi)=|\xi|^{2s}
 +\frac{s(s-1)}{3}\operatorname{Ric}_x(\xi,\xi)\,|\xi|^{2s-4}
 +O(|\xi|^{2s-3}),
\;}
\tag{0.5}
\]
where \(R(x)=\operatorname{tr}_g\operatorname{Ric}_x\) is the scalar
curvature. Consequently the exact order-\(2s-2\) symbol of the difference is
\[
\boxed{\;
p_{L-\Delta}(x,\xi)
 =\frac{s}{3}R(x)\,|\xi|^{2s-2}
 +\frac{s(s-1)}{3}\operatorname{Ric}_x(\xi,\xi)\,|\xi|^{2s-4}
 +O(|\xi|^{2s-3})
\;}
\tag{0.6}
\]
or equivalently
\[
p_{L-\Delta}(x,\xi)
 =\frac{s}{3}|\xi|^{2s-4}
 \Bigl(R(x)|\xi|_g^2+(s-1)\operatorname{Ric}_x(\xi,\xi)\Bigr)
 +O(|\xi|^{2s-3}).
\tag{0.7}
\]

The two terms in (0.6) are of the same homogeneity \(2s-2\) because
\(\operatorname{Ric}_x(\xi,\xi)\) is quadratic in \(\xi\). All constants are
explicit. Formula (0.6) is invariant under orthogonal changes of the normal
frame.

**Remark 0.1 (local vs global symbol).** On a general closed manifold the
geodesic distance \(d_g\) is not smooth on the cut locus, so the global
kernel of \(L^{\mathrm{norm}}_{g,s}\) is not \(C^\infty\) off the diagonal and
\(L^{\mathrm{norm}}_{g,s}\) is not a classical psiDO in the strict global
sense. The theorem is a statement about the local Kohn--Nirenberg symbol
near the diagonal in a geodesically convex chart, which is exactly the
object entering local pseudodifferential calculus; its homogeneous terms of
degree \(>-\infty\) are independent of the cutoff used. Global cut-locus
effects can create additional non-classical spectral contributions; see
Remark 7.1 and the numerical fit in §7.

---

## 1. Conventions for the local symbol

In a coordinate chart with coordinates \(y\) on the manifold and dual
frequency \(\xi\), the Kohn--Nirenberg symbol of an operator \(T\) whose
coordinate kernel (relative to Lebesgue \(dy\)) is \(k(x,y)\) is
\[
p_T(x,\xi)=\int_{\mathbb R^n}e^{-iz\cdot\xi}\,k(x,x+z)\,dz
\tag{1.1}
\]
modulo a symbol of order \(-\infty\), after localizing in a small chart.
For an operator written in difference form
\[
Tu(x)=\mathrm{PV}\!\int (u(x)-u(y))K(x,y)\,dy,
\]
one has the equivalent oscillatory formula
\[
p_T(x,\xi)=\int_{\mathbb R^n}(1-e^{-iz\cdot\xi})K(x,x+z)\,dz ,
\tag{1.2}
\]
again modulo \(-\infty\) order terms. In (1.1)--(1.2), if the kernel has a
polyhomogeneous expansion near \(z=0\), each homogeneous term is transformed
term by term; a smooth far cutoff contributes only a Schwartz symbol.

We shall use the Fourier transform
\(\widehat f(\xi)=\int_{\mathbb R^n}e^{-iz\cdot\xi}f(z)\,dz\).

### Lemma 1.1 (homogeneous Fourier transforms)

Let \(n\ge2\), \(0<s<1\), and
\[
F_0(z):=|z|^{-n-2s},\qquad
C_{n,s}=\frac{4^s s\,\Gamma(\frac n2+s)}
 {\pi^{n/2}\Gamma(1-s)} .
\]
Then, in the sense of distributions,
\[
\widehat{F_0}(\xi)=c_{n,s}|\xi|^{2s},
\qquad
c_{n,s}:=2^{-2s}\pi^{n/2}\frac{\Gamma(-s)}{\Gamma(\frac n2+s)}
 =-\frac1{C_{n,s}}.
\tag{1.3}
\]
Moreover \(z_iz_jF_0\in L^1_{\mathrm{loc}}(\mathbb R^n)\) for \(0<s<1\)
(its homogeneity is \(-n-2s+2>-n\)), and
\[
\widehat{z_iz_jF_0}(\xi)
 =\frac1{C_{n,s}}\,\partial_{\xi_i}\partial_{\xi_j}|\xi|^{2s},
\qquad
\partial_i\partial_j|\xi|^{2s}
 =2s\,|\xi|^{2s-2}\delta_{ij}
  +2s(2s-2)\,|\xi|^{2s-4}\xi_i\xi_j,
\tag{1.4}
\]
\[
\Delta_\xi|\xi|^{2s}
 =2s(2s+n-2)\,|\xi|^{2s-2}.
\tag{1.5}
\]

*Proof.* Formula (1.3) is the classical Fourier transform of a homogeneous
distribution:
\[
\widehat{|z|^{-\alpha}}(\xi)
 =2^{\,n-\alpha}\pi^{n/2}
   \frac{\Gamma((n-\alpha)/2)}{\Gamma(\alpha/2)}\,|\xi|^{\alpha-n},
\]
analytically continued to \(\alpha=n+2s\). At \(\alpha=n+2s\) this gives
\(c_{n,s}=2^{-2s}\pi^{n/2}\Gamma(-s)/\Gamma(n/2+s)\). Using
\(\Gamma(1-s)=-s\Gamma(-s)\),
\[
c_{n,s}=-\frac{4^{-s}s\,\Gamma(\frac n2+s)}
 {\pi^{n/2}\Gamma(1-s)}=-\frac1{C_{n,s}}.
\]
Formula (1.4) follows from \(\widehat{z_if}=-i? \) precisely
\(\partial_{\xi_i}\widehat f=-i\widehat{z_if}\), hence
\(\widehat{z_iz_jf}=-\partial_{\xi_i}\partial_{\xi_j}\widehat f\):
\[
\widehat{z_iz_jF_0}=-\partial_i\partial_j(c_{n,s}|\xi|^{2s})
 =\frac1{C_{n,s}}\partial_i\partial_j|\xi|^{2s}.
\]
The explicit derivatives in (1.4)--(1.5) are immediate. \(\square\)

---

## 2. Riemann-normal-coordinate data and the heat kernel

### Lemma 2.1 (normal-coordinate expansions)

In Riemann normal coordinates \(y=\exp_x^{-1}(p)\) centered at \(x\):
\[
d_g(x,p)=|y|,
\tag{2.1}
\]
\[
g_{ij}(y)=\delta_{ij}-\frac13R_{ikjl}(x)y^ky^l+O(|y|^3),
\tag{2.2}
\]
\[
J(y):=\sqrt{\det g_{ij}(y)}
 =1-\frac16\operatorname{Ric}_{ij}(x)y^iy^j+O(|y|^3),
\tag{2.3}
\]
and
\[
g^{ij}(y)\Gamma^k_{ij}(y)
 =\frac23\,\operatorname{Ric}^k{}_l(x)y^l+O(|y|^2).
\tag{2.4}
\]
Here \(R_{ikjl}\) and \(\operatorname{Ric}_{ij}\) are taken with the sign
convention for which the unit round sphere has
\(\operatorname{Ric}_{ij}=(n-1)\delta_{ij}\).

*Proof.* Equation (2.1) is the definition of the exponential map and of
normal coordinates. Taylor expansion of Jacobi fields along radial
geodesics gives (2.2); taking the trace gives
\(\det g=1-\frac13\operatorname{Ric}_{ij}y^iy^j+O(|y|^3)\), and taking the
square root gives (2.3). Contracting the standard Christoffel expansion in
normal coordinates yields (2.4). \(\square\)

### Lemma 2.2 (heat-kernel coefficients in normal coordinates)

Let \(K_{\Delta_g}(t;x,p)\) be the heat kernel of \(e^{-t\Delta_g}\) for the
nonnegative Laplace--Beltrami operator \(\Delta_g\). Then as \(t\downarrow0\),
uniformly for \(p\) near \(x\),
\[
K_{\Delta_g}(t;x,p)
 =(4\pi t)^{-n/2}e^{-d_g(x,p)^2/(4t)}
 \bigl(u_0(x,p)+t\,u_1(x,p)+O(t^2)\bigr),
\tag{2.5}
\]
with smooth \(u_j\) depending locally on \(g\). In the normal coordinates
(2.1)--(2.2) centered at \(x\),
\[
u_0(x,\exp_x y)
 =1+\frac1{12}\operatorname{Ric}_{ij}(x)y^iy^j+O(|y|^3),
\tag{2.6}
\]
\[
u_1(x,\exp_x y)
 =\frac16 R(x)+O(|y|).
\tag{2.7}
\]

*Proof.* Expansion (2.5) is the classical Minakshisundaram--Pleijel /
Seeley--DeWitt parametrix. Equation (2.6) is the Van Vleck factor: in normal
coordinates centered at \(x\), \(u_0(x,\exp_x y)=J(y)^{-1/2}\), and
(2.6) follows from (2.3). The diagonal coefficient is the classical
\(u_1(x,x)=\frac16R(x)\). For completeness, the short transport computation
yielding both (2.6) and (2.7) is recorded in Appendix A. \(\square\)

### Lemma 2.3 (coordinate kernel of \(\Delta_g^s\))

Let \(0<s<1\), \(n\ge2\), and set
\[
D:=s+\frac n2-1>0.
\tag{2.8}
\]
In the normal coordinates of Lemma 2.1 centered at \(x\), the coordinate
kernel \(k_{\Delta^s}(x,x+z)\) of \(\Delta_g^s\), defined by
\((\Delta_g^s f)(x)=\int k_{\Delta^s}(x,y)f(y)\,dy\), satisfies as
\(|z|\downarrow0\)
\[
k_{\Delta^s}(x,x+z)
 =-C_{n,s}|z|^{-n-2s}\left(
 1-\frac1{12}\operatorname{Ric}_{ij}(x)z^iz^j
 +\frac{R(x)|z|^2}{24D}
 \right)
 +O(|z|^{-n-2s+3}).
\tag{2.9}
\]

*Proof.* For \(y\ne x\) and \(0<s<1\), functional calculus gives the heat
representation
\[
k_{\Delta^s}(x,x+z)
 =\frac1{\Gamma(-s)}\int_0^\infty t^{-s-1}
 K_{\Delta_g}(t;x,x+z)\,dt .
\tag{2.10}
\]
The coordinate kernel relative to \(dz\) is the scalar heat kernel times the
volume density \(J(z)\): indeed
\(d\operatorname{Vol}_g=J(z)\,dz\) in normal coordinates. Putting
\(|z|=r\) and using (2.5)--(2.7), the required terms come from
\(J(z)u_0(x,\exp_x z)\) and \(t u_1(x,\exp_x z)\). By (2.3) and (2.6),
\[
J(z)u_0(x,\exp_x z)
 =1-\frac1{12}\operatorname{Ric}_{ij}(x)z^iz^j+O(|z|^3),
\tag{2.11}
\]
while (2.7) gives
\[
u_1(x,\exp_x z)=\frac16R(x)+O(|z|).
\tag{2.12}
\]
For \(\gamma=0,1\), the elementary Gaussian--Gamma integral is
\[
I_\gamma(z):=\int_0^\infty t^{\gamma-s-1}(4\pi t)^{-n/2}
 e^{-|z|^2/(4t)}\,dt
 =(4\pi)^{-n/2}\Bigl(\frac{|z|^2}{4}\Bigr)^{\gamma-s-n/2}
 \Gamma\!\Bigl(\frac n2+s-\gamma\Bigr),
\tag{2.13}
\]
so
\[
I_0(z)=-\frac{1}{\Gamma(-s)}\,C_{n,s}|z|^{-n-2s},
\qquad
\frac{I_1(z)}{I_0(z)}
 =\frac{|z|^2}{4D}.
\tag{2.14}
\]
Inserting (2.11)--(2.12) into (2.10), multiplying by \(J(z)\) (which is
already included in (2.11)), and using (2.14), yields (2.9). Terms from
\(O(|z|^3)\) in \(J u_0\), from \(O(|z|)\) in \(t u_1\), or from the
\(t^2\)-term in (2.5), produce kernels of homogeneity at least
\(-n-2s+3\), hence the stated remainder. \(\square\)

---

## 3. Exact symbol expansions

### 3.1 The normalized Slobodeckij operator

In normal coordinates centered at \(x\), by (2.1) and (2.3) the localized kernel
in the difference representation (0.2) is
\[
K_L(z):=C_{n,s}J(z)|z|^{-n-2s}
 =C_{n,s}|z|^{-n-2s}\left(
 1-\frac16\operatorname{Ric}_{ij}(x)z^iz^j+O(|z|^3)\right).
\tag{3.1}
\]
By (1.2) and Lemma 1.1,
\[
p_L(x,\xi)
 =\int(1-e^{-iz\cdot\xi})K_L(z)\,dz
 =|\xi|^{2s}+\frac{C_{n,s}}6\,\operatorname{Ric}_{ij}(x)\,
   \widehat{z_iz_jF_0}(\xi)+O(|\xi|^{2s-3}),
\tag{3.2}
\]
because the leading term satisfies
\(-C_{n,s}\widehat{F_0}=|\xi|^{2s}\), and because the oscillatory
difference formula (1.2) gives minus the Fourier transform on the even
correction \(-C_{n,s}\operatorname{Ric}_{ij}z_iz_jF_0/6\). Using (1.4),
\[
p_L(x,\xi)
 =|\xi|^{2s}
 +\frac16\operatorname{Ric}_{ij}(x)\,
   \partial_{\xi_i}\partial_{\xi_j}|\xi|^{2s}
 +O(|\xi|^{2s-3}).
\tag{3.3}
\]
Substituting the derivative formula (1.4),
\[
p_L(x,\xi)
 =|\xi|^{2s}
 +\frac{s}{3}R(x)|\xi|^{2s-2}
 +\frac{2s(s-1)}{3}\operatorname{Ric}_x(\xi,\xi)|\xi|^{2s-4}
 +O(|\xi|^{2s-3}),
\tag{3.4}
\]
which proves (0.4).

### 3.2 The spectral fractional Laplacian

For \(0<s<1\) and \(y\ne x\), the spectral operator \(\Delta_g^s\) is a
convolution-type kernel operator in the local chart, so its symbol is the
Fourier transform of its coordinate kernel (1.1). By Lemma 2.3 and Lemma 1.1,
\[
\begin{aligned}
p_\Delta(x,\xi)
 &=-C_{n,s}\widehat{F_0}(\xi)
  +\frac{C_{n,s}}{12}\operatorname{Ric}_{ij}(x)
   \widehat{z_iz_jF_0}(\xi)
  -\frac{C_{n,s}R(x)}{24D}\,
   \widehat{|z|^2F_0}(\xi)
  +O(|\xi|^{2s-3})\\
 &=|\xi|^{2s}
  +\frac1{12}\operatorname{Ric}_{ij}(x)\,
    \partial_{\xi_i}\partial_{\xi_j}|\xi|^{2s}\\
 &\qquad
  -\frac{R(x)}{24D}\,\Delta_\xi|\xi|^{2s}
  +O(|\xi|^{2s-3}).
\end{aligned}
\tag{3.5}
\]
Here we used \(\widehat{|z|^2F_0}
 =\sum_i\widehat{z_i^2F_0}
 =\frac1{C_{n,s}}\Delta_\xi|\xi|^{2s}\) from (1.4). Now (1.4)--(1.5)
give
\[
\frac1{12}\operatorname{Ric}_{ij}\partial_i\partial_j|\xi|^{2s}
 =\frac{s}{6}R|\xi|^{2s-2}
  +\frac{s(s-1)}{3}\operatorname{Ric}_x(\xi,\xi)|\xi|^{2s-4},
\]
\[
-\frac{R}{24D}\Delta_\xi|\xi|^{2s}
 =-\frac{R}{24D}\,2s(2s+n-2)|\xi|^{2s-2}
 =-\frac{s}{6}R|\xi|^{2s-2},
\]
because \(2s+n-2=2D\). The scalar-curvature terms cancel exactly, leaving
\[
p_\Delta(x,\xi)
 =|\xi|^{2s}
 +\frac{s(s-1)}{3}\operatorname{Ric}_x(\xi,\xi)|\xi|^{2s-4}
 +O(|\xi|^{2s-3}),
\tag{3.6}
\]
which is (0.5). Subtracting (3.6) from (3.4) gives (0.6)--(0.7). This
completes the proof of Theorem A. \(\square\)

---

## 4. Corollaries and sharpness

### Corollary 4.1 (constant sectional curvature)

Let \(M\) have constant sectional curvature \(K\). Then
\[
R=n(n-1)K,\qquad
\operatorname{Ric}_x(\xi,\xi)=(n-1)K|\xi|_g^2,
\tag{4.1}
\]
and (0.6) becomes
\[
p_{L-\Delta}(x,\xi)
 =\frac{s(n-1)}{3}\,(n+s-1)\,K\,|\xi|^{2s-2}
 +O(|\xi|^{2s-3}).
\tag{4.2}
\]
On the unit round sphere \(S^n\) (\(K=1\)) the coefficient is strictly
positive for all \(n\ge2\), \(0<s<1\):
\[
c_{S^n}(s):=\frac{s(n-1)(n+s-1)}3>0.
\tag{4.3}
\]
In particular \(c_{S^2}(s)=\frac{s(s+1)}3>0\) and
\(c_{S^3}(s)=\frac{2s(s+2)}3>0\). On hyperbolic space \(K=-1\) the leading
coefficient is strictly negative. On flat space \(K=0\) the local
\(2s-2\) term vanishes; indeed on a flat manifold every point has a
Euclidean neighborhood in which both local operators equal the Euclidean
fractional Laplacian \((-\Delta)^s\), so all local homogeneous terms of
\(p_L-p_\Delta\) vanish.

### Corollary 4.2 (Ricci-flat criterion)

For \(0<s<1\) and \(x\in M\), the order-\(2s-2\) symbol in (0.6) vanishes
identically in \(\xi\ne0\) if and only if \(\operatorname{Ric}_x=0\).
Indeed, if it vanishes for all \(\xi\), taking the trace in \(\xi\) gives
\(nR(x)+(s-1)R(x)=(n+s-1)R(x)=0\), hence \(R(x)=0\), and then
\((s-1)\operatorname{Ric}_x(\xi,\xi)=0\) forces \(\operatorname{Ric}_x=0\).
In particular, at every point where the Ricci tensor is nonzero the local
difference \(L^{\mathrm{norm}}_{g,s}-\Delta_g^s\) has exact order
\(2s-2\).

### Remark 4.3 (dimension \(n=1\))

Every one-dimensional Riemannian manifold is locally flat. In dimension
\(n=1\) the Ricci tensor vanishes identically and the local symbol
difference has no \(2s-2\) term; the local operators coincide with
\((-\Delta)^s\) in arclength coordinates. (The heat-kernel denominator
\(D=s+\frac n2-1=s-\frac12\) in (2.8) can vanish at \(s=\frac12\) in this
case, but the scalar-curvature coefficient \(R\) is then zero and the
limit is regular.) The main theorem is stated for \(n\ge2\), where
\(D=s+\frac n2-1>0\) for all \(s\in(0,1)\).

---

## 5. Comparison with the archived principal- and order-\(2s-1\) claims

The archived Part VIII proved only that both operators have principal
symbol \(|\xi|^{2s}\) and that the difference has order at most
\(2s-1\). Formulas (0.4)--(0.5) sharpen this in two ways:

1. the homogeneous term of order \(2s-1\) is zero for each operator (and
   hence for the difference) in Riemann normal coordinates;
2. the exact homogeneous term of order \(2s-2\) is given by (0.4)--(0.6).

The \(2s-1\) vanishing is visible in the proof: all kernel corrections
relevant below the leading term start at order \(|z|^{-n-2s+2}\), because
in normal coordinates there is no linear term in the metric or in the
Van Vleck factor (the first corrections are quadratic in \(y\)); the
Fourier transform of a homogeneous kernel of degree \(-n-2s+2\) has
homogeneity \(2s-2\). Terms of degree \(-n-2s+1\) do not occur.

---

## 6. Deterministic verification

`verify.py` performs three classes of checks.

1. **Symbolic identities.** With SymPy it verifies the Fourier--Gamma
   identity \(c_{n,s}C_{n,s}=-1\), the normal-coordinate volume expansion
   on \(S^2,S^3,S^4\), the cancellation of the scalar-curvature term in
   \(p_\Delta\), and all coefficient identities leading to (0.4)--(0.6),
   including the constant-curvature specialization.
2. **Heat-integral ratio.** It numerically evaluates the Gamma integrals
   \(I_0,I_1\) in (2.13) and checks \(I_1/I_0=|z|^2/(4D)\) to
   \(10^{-15}\).
3. **Authentic spectral corroboration on round spheres.** On \(S^2\) and
   \(S^3\), the exact eigenvalue of \(L^{\mathrm{norm}}_{g,s}\) on the
   zonal harmonic of degree \(l\) is computed from the defining integral
   \[
   \lambda_l^{(L)}
   =C_{n,s}\,|S^{n-1}|
    \int_0^\pi\frac{1-Z_l^{(n)}(\theta)}
      {\theta^{n+2s}}\sin^{n-1}\theta\,d\theta,
   \tag{6.1}
   \]
   where
   \[
   Z_l^{(2)}(\theta)=P_l(\cos\theta),\qquad
   Z_l^{(3)}(\theta)=\frac{\sin((l+1)\theta)}{(l+1)\sin\theta},
   \tag{6.2}
   \]
   and the exact eigenvalue of \(\Delta_g^s\) is
   \([l(l+n-1)]^s\). For \(l=20,40,80,160\) we fit
   \[
   \lambda_l^{(L)}-[l(l+n-1)]^s
   \approx C_0+A\,l^{2s-2}+B\,l^{2s-3}
   \tag{6.3}
   \]
   and compare \(A\) with the predicted
   \(c_{S^n}(s)=s(n-1)(n+s-1)/3\) from Corollary 4.1. The results are
   recorded in `verify_output.txt`; the relative error is below
   \(2.2\times10^{-3}\) for all five test pairs
   \((n,s)=(2,0.30),(2,0.50),(2,0.75),(3,0.40),(3,0.70)\).

**Remark 6.1 (global constant shift).** The fitted \(C_0\) in (6.3) is
nonzero. This is not a contradiction to Theorem A: it is an
\(O(l^0)\) global spectral contribution (the kernel of
\(L^{\mathrm{norm}}_{g,s}\) has a cut-locus singularity and the local
symbol controls only the homogeneous high-frequency terms). For
\(0<s<1\), \(2s-2<0\), so the \(l^{2s-2}\) coefficient is extracted by the
fit after allowing the constant term; its agreement with
\(s(n-1)(n+s-1)/3\) on both \(S^2\) and \(S^3\) provides an independent
numerical check of (0.6). The fit is numerical corroboration only; the
proof of Theorem A is the analytic argument of §§1--3.

---

## Appendix A. Transport computation for Lemma 2.2

Write \(\Delta_g=-g^{ij}\partial_i\partial_j+b^k\partial_k\) with
\(b^k=g^{ij}\Gamma^k_{ij}\). In normal coordinates centered at the base
point, put \(s_0(y)=|y|^2/(4t)\) and insert
\[
K(t;0,y)=(4\pi t)^{-n/2}e^{-s_0(y)}
 \bigl(a_0(y)+t a_1(y)+t^2a_2(y)+\cdots\bigr)
\]
into \(\partial_tK+\Delta_gK=0\). Using
\[
g^{ij}(y)=\delta^{ij}+\frac13R^{i}{}_{kl}{}^{j}y^ky^l+O(|y|^3),
\qquad
b^k(y)=\frac23R^k{}_ly^l+O(|y|^2),
\tag{A.1}
\]
and collecting the orders \(t^{-1},t^{-1/2},t^0\) after the scaling
\(y=\sqrt t\,z\), one obtains first
\[
\partial_i a_0(0)=0.
\]
Write \(a_0(y)=1+\frac12Q_{ij}y^iy^j+O(|y|^3)\), and define the quadratic
forms
\[
H^{ij}(z):=\frac13R^{i}{}_{kl}{}^{j}z^kz^l,\qquad
B(z,z):=\frac23R_{ij}z^iz^j .
\]
By curvature symmetries,
\[
H^{ij}(z)z_iz_j=\frac13R^{i}{}_{kl}{}^{j}z^kz^lz_iz_j=0,
\qquad
H^{ii}(z)=\frac13R_{ij}z^iz^j .
\]
The order-\(t^0\) equation is independent of the terms containing
\(a_1(0)\), and splits into
\[
Q(z,z)=-\frac12H^{ii}(z)+\frac14H^{ij}(z)z_iz_j+\frac12B(z,z),
\qquad
a_1(0)=\operatorname{tr}Q.
\]
Hence
\[
Q(z,z)=\left(-\frac16+\frac13\right)\operatorname{Ric}_{ij}z^iz^j
 =\frac16\operatorname{Ric}_{ij}z^iz^j,
\]
so \(a_0(y)=1+\frac1{12}\operatorname{Ric}_{ij}y^iy^j+O(|y|^3)\) and
\[
a_1(0)=\operatorname{tr}Q=\frac16R .
\]
This proves (2.6)--(2.7). \(\square\)

---

## Appendix B. Exact sphere integrals used in §6

On the unit \(n\)-sphere \(S^n\) the zonal spherical harmonic of degree \(l\)
normalized to \(Z_l^{(n)}(0)=1\) has Laplace eigenvalue
\(l(l+n-1)\). By the addition theorem and rotation invariance,
\(L^{\mathrm{norm}}_{g,s}Z_l^{(n)}=\lambda_l^{(L)}Z_l^{(n)}\), where
\[
\lambda_l^{(L)}
 =C_{n,s}\int_{S^n}
 \frac{Z_l^{(n)}(0)-Z_l^{(n)}(y)}{d_{S^n}(0,y)^{n+2s}}
 \,d\operatorname{Vol}_{S^n}(y).
\]
In geodesic polar coordinates \(d\operatorname{Vol}_{S^n}
 =|S^{n-1}|\sin^{n-1}\theta\,d\theta\), \(|S^{n-1}|
 =2\pi^{n/2}/\Gamma(n/2)\), which gives (6.1). For \(n=2\),
\(Z_l^{(2)}(\theta)=P_l(\cos\theta)\); for \(n=3\),
\(Z_l^{(3)}(\theta)=\sin((l+1)\theta)/((l+1)\sin\theta)\) (Gegenbauer
polynomial \(C_l^1(\cos\theta)\) normalized by \(C_l^1(1)=l+1\)). These are
classical spherical-harmonic facts; their use in §6 is only for numerical
corroboration.
