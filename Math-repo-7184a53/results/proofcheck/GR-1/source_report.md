# Fractional thin-lens gravity: exact kernels, order thresholds, and obstruction to local lensing observables

**Member:** `m1`  
**Swarm direction:** `d3` — fractional gravitational lensing/optics  
**Status:** self-contained reduced-model results with symbolic and numerical verification. This is **not** proposed as a replacement for Einstein gravity, and no priority claim is made.

---

## 0. Scope and main results

The problem of this swarm asks what fractional calculus can and cannot contribute to generally covariant gravity. The present report isolates a controlled sector: the static, thin-lens, small-angle limit in which standard gravitational lensing is governed by a 2D Poisson equation on the lens plane. We replace that local Poisson operator by its Fourier fractional power of order \(s\in(0,2]\), and ask which exact structures survive.

This is deliberately a **reduced lensing model**, not a metric theory of gravity. It uses the flat 2D lens plane and the standard lens equation. Its GR limit is exactly the ordinary thin lens at \(s=2\). The report proves:

1. **Sharp source/order barrier.** A positive point source has a locally integrable, decaying Riesz potential only for \(0<s<2\); \(s=2\) is the logarithmic GR limit, and \(s>2\) has no positive decaying fundamental potential in this class (Theorem 2).
2. **Exact point-lens solution.** For every \(0<s<2\), the fractional point lens has an exact power-law deflection, one Einstein ring, exactly two images for nonzero source offset, and exact magnification formulas. The near-caustic and far-image asymptotics depend continuously on \(s\); GR is recovered at \(s=2\) (Propositions 3–4).
3. **A new flux threshold.** For every \(1\le s<2\), the total unsigned point-lens magnification is **strictly below unity** for sufficiently large source offset, whereas in GR (\(s=2\)) it is \(>1\) for all offsets (Proposition 5). Thus fractionalization can turn an amplifying point lens into a far-source demagnifier.
4. **Sharp cusp/profile threshold for multiple images.** For an exact homogeneous cusp \(\kappa\propto r^{-\gamma}\), the radial critical circle and a finite circular caustic exist iff \(s>1+\gamma\). At equality the deflection is constant, and for \(s<1+\gamma\) the lens map is monotone. For all \(0<s\le1\), no radial caustic is possible at any \(\gamma>0\) (Proposition 6).
5. **Obstruction for local weak-lensing observables.** Although the source convergence is nonnegative, the convergence reconstructed locally from the image Jacobian, \(\kappa_{\rm obs}=\tfrac12\Delta\psi\), equals \((-\Delta)^{1-s/2}\kappa\), not \(\kappa\). Outside the support of any positive compact source it is **strictly negative** (Theorem 7).
6. **Failure of the 2D shell theorem.** For a circularly supported mass, the exterior deflection depends on its second radial moment even when all mass is enclosed. The leading profile-dependent coefficient is proportional to \((s-4)(s-2)\) and vanishes precisely at the GR order \(s=2\) (Theorem 8).

The broad conclusion for curved-spacetime gravity is narrow and precise: in this sector fractional powers give elliptic, causal-at-the-static-level, exactly solvable models, but they break the local identification of matter density with the observable Hessian trace and break the 2D exterior-mass theorem. Any covariant gravitational completion would therefore need additional nonlocal field equations; replacing the Poisson equation alone cannot be interpreted as a local Einstein source.

---

## 1. Conventions, operator definitions, and the reduced model

### 1.1 Standard thin-lens background used as classical input

Let the observer–lens–source angular diameter distances be \(D_d,D_s,D_{ds}\). In the static thin-lens approximation, the source angular position \(\boldsymbol{\beta}\), image angular position \(\boldsymbol{\theta}\), scalar lens potential \(\psi(\boldsymbol{\theta})\), convergence \(\kappa\), and deflection vector \(\boldsymbol{\alpha}\) obey (Narayan & Bartelmann; Schneider, Ehlers & Falco)

\[
\boldsymbol{\beta}=\boldsymbol{\theta}-\boldsymbol{\alpha}(\boldsymbol{\theta}),\qquad
\boldsymbol{\alpha}=\nabla_{\boldsymbol{\theta}}\psi,\qquad
\kappa=\frac12\,\Delta_{\boldsymbol{\theta}}\psi,
\tag{1.1}
\]

in a system of angular units in which \(\boldsymbol{\theta}\) is numerically dimensionless. For a physical projected density \(\Sigma\),

\[
\kappa(\boldsymbol{\theta})=
\frac{\Sigma(D_d\boldsymbol{\theta})}{\Sigma_{\rm cr}},\qquad
\Sigma_{\rm cr}=\frac{c^2D_s}{4\pi G D_dD_{ds}},
\qquad
m:=\int_{\mathbb R^2}\kappa(\boldsymbol{\theta})\,d^2\theta
   =\frac{M}{D_d^2\Sigma_{\rm cr}}.
\tag{1.2}
\]

The image Jacobian, signed magnification, and local observable convergence/shear are

\[
J_{ij}=\delta_{ij}-\partial_i\partial_j\psi,\qquad
\mu=\frac1{\det J},
\tag{1.3a}
\]
\[
\kappa_{\rm obs}:=\frac12(\psi_{,11}+\psi_{,22}),\quad
\gamma_1:=\frac12(\psi_{,11}-\psi_{,22}),\quad
\gamma_2:=\psi_{,12}.
\tag{1.3b}
\]

Equations (1.1) and \(\kappa_{\rm obs}=\kappa\) are equivalent to the local Poisson equation \(\Delta\psi=2\kappa\).

For an axisymmetric lens with radial deflection magnitude \(\alpha(r)>0\), the lens equation along the source direction can be written with \(r=|\boldsymbol{\theta}|>0\) by

\[
f(r):=r-\alpha(r)\in\{\beta,-\beta\},\qquad \beta=|\boldsymbol{\beta}|>0.
\tag{1.4}
\]

The sign \(+\) corresponds to an image on the same side as the source; the sign \(-\) to an image on the opposite side. At \(\beta=0\), every solution of \(f(r)=0\) with rotational copies is an Einstein ring.

### 1.2 The 2D fractional Laplacian

We work on \(\mathbb R^2\) with Fourier transform
\[
\widehat u(k)=\int_{\mathbb R^2}e^{-ik\cdot x}u(x)\,d^2x .
\]
For \(0<s\le2\), \((-\Delta)^{s/2}\) is the positive self-adjoint Fourier multiplier with symbol \(|k|^s\):
\[
\widehat{(-\Delta)^{s/2}u}(k)=|k|^s\widehat u(k).
\tag{1.5}
\]
For \(0<s<2\) it also has the principal-value form
\[
(-\Delta)^{s/2}u(x)
=C_{2,s}\,\mathrm{P.V.}\int_{\mathbb R^2}
\frac{u(x)-u(y)}{|x-y|^{2+s}}\,d^2y,
\quad C_{2,s}>0,
\tag{1.6}
\]
for smooth decaying \(u\). At \(s=2\), \((-\Delta)^{1}=-\Delta\). We use the negative-sign operator
\[
L_s:=-(-\Delta)^{s/2},\qquad \sigma(L_s)=-|k|^s,
\tag{1.7}
\]
because \(L_2=\Delta\), which is the sign in the standard lens Poisson equation.

We replace the third relation of (1.1) by the fractional Poisson equation
\[
\boxed{\ L_s\psi_s(x):=-(-\Delta_x)^{s/2}\psi_s(x)=2\kappa_s(x) \ }
\tag{1.8}
\]
together with the same lens map \(b=x-\nabla_x\psi_s\) and Jacobian \(J=I-\mathrm{Hess}\,\psi_s\). At \(s=2\), (1.8) is exactly the GR thin-lens Poisson equation.

**Scale and dimension.** The multiplier \(|k|^s\) has homogeneity \(x^{-s}\). For noninteger \(s\) it cannot be assembled from an integer number of derivatives in a scale-free local action; a dimensionally homogeneous equation with dimensionless \(\kappa\) and \(\psi\) requires fixing an angular reference unit \(\ell\), i.e. dimensionless coordinates \(x=\boldsymbol{\theta}/\ell\). Changing units \(y=\lambda x\) sends \((-\Delta_x)^{s/2}=\lambda^s(-\Delta_y)^{s/2}\), so the coupling of the fractional source depends on the reference unit. Throughout, \(x\) denotes coordinates in a fixed angular unit and every radius is in that unit. At \(s=2\), the conventional dimensionless radian normalization reduces (1.8) to the ordinary Poisson equation. This scale dependence is intrinsic to the fractional model, not a mathematical artefact.

**Physical-position interpretation.** If one uses physical lens-plane coordinates \(\boldsymbol{\xi}=D_d\boldsymbol{\theta}\), the dimensionful coupling of the operator is fixed once and for all by \(D_d\). In dimensionless \(x\) we absorb that scale into \(\kappa\). At \(s=2\), (1.2) gives the standard relation; for \(s\ne2\), the coefficient of the fractional source is a model parameter tied to the chosen unit. We make no claim that (1.8) follows from a generally covariant Einstein equation.

---

## 2. Exact Green kernel, power laws, and sharp order barrier

### Lemma 1 (Riesz Green function and the power identity)

Let \(0<s<2\). Define
\[
c_{2,s}:=\frac{\Gamma\!\left(\frac{2-s}{2}\right)}
{2^s\pi\,\Gamma\!\left(\frac{s}{2}\right)}>0.
\tag{2.1}
\]
Then, in \(\mathcal S'(\mathbb R^2)\),
\[
(- \Delta)^{s/2}\!\left(c_{2,s}|x|^{s-2}\right)=\delta_0,
\qquad
L_s\!\left(-c_{2,s}|x|^{s-2}\right)=\delta_0.
\tag{2.2}
\]
Equivalently, the Green function of \(L_s\) is
\[
G_s(x)=-c_{2,s}|x|^{s-2}<0.
\tag{2.3}
\]

For \(0<\gamma<2\), let
\[
C(s,\gamma):=
2^s\,
\frac{\Gamma\!\left(\frac{2+s-\gamma}{2}\right)\Gamma\!\left(\frac{\gamma}{2}\right)}
{\Gamma\!\left(\frac{\gamma-s}{2}\right)\Gamma\!\left(\frac{2-\gamma}{2}\right)}.
\tag{2.4}
\]
Then, in the sense of homogeneous distributions away from \(0\),
\[
(-\Delta)^{s/2}|x|^{s-\gamma}=C(s,\gamma)|x|^{-\gamma}
\qquad(\gamma\ne s),
\tag{2.5}
\]
Both sides of (2.5) tend to \(0\) as \(\gamma\to s\) (since \(\Gamma((\gamma-s)/2)\) sits in the denominator of \(C(s,\gamma)\)). The finite logarithmic potential at \(\gamma=s\) comes from the ratio \((s-\gamma)/C(s,\gamma)\), not from this equation.

#### Proof

For the first identity, use the standard Riesz kernel in \(n\) dimensions:
\[
c_{n,s}|x|^{s-n},\qquad
c_{n,s}=\frac{\Gamma((n-s)/2)}
{2^s\pi^{n/2}\Gamma(s/2)}
\quad\text{solves}\quad
(-\Delta)^{s/2}u=\delta_0 .
\]
Putting \(n=2\) yields (2.1)–(2.2). One may verify the coefficient by Fourier transform: for \(0<\alpha<2\),
\[
\widehat{|x|^{-\alpha}}(k)
=2^{2-\alpha}\pi\,\frac{\Gamma(1-\alpha/2)}{\Gamma(\alpha/2)}\,|k|^{\alpha-2}
\]
and multiplication by \(|k|^s\), followed by inverse transform, gives (2.5) after the substitution \(\alpha=\gamma-s\). For \(\gamma>s\) this is classical since \(0<\gamma-s<2\). For \(0<\gamma\le s\), (2.5) follows by analytic continuation of the homogeneous distribution \(|x|^{s-\gamma}\). Since \(\Gamma((\gamma-s)/2)\) sits in the denominator of \(C(s,\gamma)\), one has \(C(s,\gamma)\sim \text{const}\cdot(\gamma-s)\to0\) as \(\gamma\to s\), and both sides of (2.5) tend to \(0\) (consistent with \((-\Delta)^{s/2}1=0\)). The finite logarithmic potential at \(\gamma=s\) is extracted from the ratio \((s-\gamma)/C(s,\gamma)\), not from a pole of \(C\). The identities are locally integrable away from \(x=0\) and at infinity after subtracting the homogeneous distribution appropriate to the indicated range. ∎

### Theorem 2 (Sharp order barrier for a positive point source)

Consider (1.8) for a positive point source
\[
\kappa=m\,\delta_0,\qquad m>0,
\tag{2.6}
\]
with the requirement that the resulting potential \(\psi_s\) be a locally integrable ordinary function away from the source and tend to a finite limit (normalized to \(0\) for \(s<2\)) as \(|x|\to\infty\).

1. For every \(0<s<2\), there is a unique such solution:
   \[
   \psi_s(x)=-2m c_{2,s}|x|^{s-2}.
   \tag{2.7}
   \]
2. At \(s=2\), the Green function becomes logarithmic:
   \[
   \psi_2(x)=\frac{m}{\pi}\log|x|+\text{(irrelevant additive constant)},\qquad
   |\boldsymbol{\alpha}_2(r)|=\frac{m}{\pi r}.
   \tag{2.8}
   \]
   Formula (2.7) has the limit \(\psi_2(x)=\frac{m}{\pi}\log|x|+\text{const}\) after the divergent constant is dropped.
3. For \(s>2\), no nonnegative decaying locally integrable point-source potential exists in this class, and the Green distribution is not a positive Newtonian kernel.

#### Proof

For \(0<s<2\), (2.2) gives \(L_s(2mG_s)=2m\delta_0=2\kappa\), proving (2.7). Since \(s-2<0\), \(\psi_s\to0\) as \(|x|\to\infty\); and since \(s-2>-2\), it is locally integrable at \(0\).

As \(s\to2^{-}\),
\[
c_{2,s}=\frac{1}{2\pi(2-s)}+\frac{\log 2-\gamma_E}{2\pi}+O(2-s),\qquad
|x|^{s-2}=1-(2-s)\log|x|+O((2-s)^2),
\]
so
\[
-2m c_{2,s}|x|^{s-2}
=-\frac{m}{\pi(2-s)}+\frac{m}{\pi}\log|x|+\frac{m}{\pi}(\gamma_E-\log 2)+O(2-s).
\]
Dropping the divergent additive constant gives (2.8); differentiating gives \(\boldsymbol{\alpha}=(m/\pi)\nabla\log r=m x/(\pi r^2)\).

For \(s\ge2\), the symbol \(|k|^{-s}\) is not locally integrable at \(k=0\) in \(\mathbb R^2\), since \(\int_0^\varepsilon |k|^{1-s}\,dk\) diverges. The homogeneous fundamental distribution then has scaling degree \(s-2\ge0\): for \(s>2\) it grows rather than decaying at infinity (with a logarithmic factor in exceptional integer cases such as \(s=4\)), and the operator does not admit a positive decaying fundamental kernel (for \(2<s<4\) the canonical kernel is positive but grows at infinity; for \(4<s<6\) it is negative and grows; at even orders it is logarithmic and changes sign). Thus no positive point-lens potential of the required class exists. ∎

---

## 3. Exact fractional point lens

### Proposition 3 (Deflection, Einstein ring, and image count)

Assume \(0<s<2\) and \(\kappa=m\delta_0\), \(m>0\), in the sense of (1.8). Put
\[
p:=3-s\in(1,3),\qquad q:=p+1=4-s\in(2,4),
\tag{3.1}
\]
and
\[
K_s:=2(2-s)c_{2,s}
=\frac{2^{\,2-s}\,\Gamma\!\left(2-\frac{s}{2}\right)}
{\pi\,\Gamma\!\left(\frac{s}{2}\right)}>0.
\tag{3.2}
\]
Then the radial deflection is
\[
\alpha_s(r)=K_s\,m\,r^{-p}=K_s m\,r^{s-3}>0,
\qquad r=|\boldsymbol{\theta}|>0,
\tag{3.3}
\]
and its GR limit is
\[
\lim_{s\to2}K_s=\frac1\pi .
\tag{3.4}
\]
The exact Einstein ring radius and tangential critical curve are at
\[
\theta_E=\bigl(K_s m\bigr)^{1/q}
=\bigl(K_s m\bigr)^{1/(4-s)}.
\tag{3.5}
\]

For every nonzero source offset \(\beta>0\), there are exactly **two** images, one on each side of the lens center:
\[
\theta_+> \theta_E\quad\text{solving}\quad
\frac{\beta}{\theta_E}=y-y^{-p},\qquad y>1,
\tag{3.6a}
\]
\[
\theta_-=-x\theta_E\quad (0<x<1)\quad\text{with}\quad
\frac{\beta}{\theta_E}=-(x-x^{-p}).
\tag{3.6b}
\]
At \(\beta=0\), \(\theta=\pm \theta_E\) are two points of the rotationally complete Einstein ring \(|\boldsymbol{\theta}|=\theta_E\).

#### Proof

By (2.7) and radial symmetry,
\[
\psi_s(r)=-2m c_{2,s}r^{s-2},\qquad
\psi_s'(r)=2m c_{2,s}(2-s)r^{s-3}=mK_s r^{-(3-s)},
\]
which is (3.3). The limit (3.4) follows from \(K_s=2(2-s)c_{2,s}\) and \(c_{2,s}\sim1/(2\pi(2-s))\). The solutions of the vector equation \(\boldsymbol{\beta}=\boldsymbol{\theta}-\alpha(r)\boldsymbol{\theta}/r\) must lie on the line through \(\boldsymbol{\beta}\). With \(f(r)=r-\alpha(r)=r-mK_s r^{-p}\), equation \(f(r)=\beta>0\) defines the same-side image and \(f(r)=-\beta\) the opposite-side image. Since \(f'(r)=1+pK_sm\,r^{-p-1}>0\), \(f\) is strictly increasing from \(-\infty\) to \(+\infty\) on \((0,\infty)\), so each equation has a unique root. At \(\beta=0\), the vector equation requires \(r=\alpha(r)\), i.e. \(r^{p+1}=mK_s\), yielding (3.5); by rotation this is a ring. At \(r=\theta_E\),
\[
1-\frac{\alpha(\theta_E)}{\theta_E}=0,
\]
which is the tangential eigenvalue of the Jacobian; hence the circle is a tangential critical curve. ∎

### Proposition 4 (Exact magnifications and asymptotics)

Under the hypotheses of Proposition 3, let \(u:=\beta/\theta_E>0\). Define \(y_+(u)>1\) as the unique root of \(y-y^{-p}=u\), and \(x_-(u)\in(0,1)\) as the unique root of \(x-x^{-p}=-u\). Then the two magnifications are
\[
\mu_+(u)=
\left[(1+p\,y_+^{-q})(1-y_+^{-q})\right]^{-1}>0,
\tag{3.7a}
\]
\[
|\mu_-(u)|=
\left[(1+p\,x_-^{-q})(x_-^{-q}-1)\right]^{-1}>0,
\tag{3.7b}
\]
and the total unsigned magnification is \(\mu_{\rm tot}=\mu_+ + |\mu_-|\). They satisfy the exact asymptotics
\[
\mu_{\rm tot}(u;s)\sim \frac{2}{q\,u}=\frac{2}{(4-s)u}
\qquad (u\downarrow0),
\tag{3.8}
\]
and, as \(u\to\infty\),
\[
\mu_+(u)=1-(p-1)u^{-q}+O(u^{-2q}),
\qquad
|\mu_-(u)|=\frac1p\,u^{-2q/p}(1+o(1)).
\tag{3.9}
\]
At \(s=2\), \(p=1,q=2\), and (3.7) reduces to
\[
\mu_{\rm tot}^{\rm GR}(u)=\frac{u^2+2}{u\sqrt{u^2+4}}>1\qquad(u>0).
\tag{3.10}
\]

#### Proof

The Hessian eigenvalues of the radial potential are \(\psi''(r)\) and \(\psi'(r)/r\). Since \(\alpha=\psi'\), the Jacobian \(I-\mathrm{Hess}\,\psi\) has eigenvalues
\[
\lambda_r=1-\alpha'(r)=1+p\,mK_s\,r^{-p-1},
\qquad
\lambda_t=1-\frac{\alpha(r)}r=1-mK_s\,r^{-p-1}.
\]
Setting \(r=y\theta_E\), with \(mK_s=\theta_E^{p+1}\), gives
\[
\lambda_r=1+p\,y^{-(p+1)}=1+p\,y^{-q},\qquad
\lambda_t=1-y^{-q}.
\]
Thus \(|\mu|=|\lambda_r\lambda_t|^{-1}\), yielding (3.7) with signs as stated.

For the near-caustic limit, put \(y_+=1+\delta\) and \(x_-=1-\varepsilon\). Since \(f(1)=0\) and \(f'(1)=1+p=q\), \(f(1+\delta)=q\delta+O(\delta^2)\), and solving \(f(y_+)=u\), \(f(x_-)=-u\) gives \(\delta,\varepsilon=u/q+O(u^2)\). Then \(1-y^{-q}=q\delta+O(\delta^2)=u+O(u^2)\), while \(\lambda_r(1)=1+p=q\); similarly for \(x_-\). Hence each magnification is \(1/(q u)+O(1)\), giving (3.8).

For the far-source limit, \(y_+=u+u^{-p}+\cdots\) gives \(y_+^{-q}=u^{-q}+O(u^{-2q})\), and expanding the denominator in (3.7a) gives the first formula of (3.9). For the negative image, \(x_-^{-p}=u+x_-\), so \(x_-^{-p}\sim u\) and \(x_-\sim u^{-1/p}\). Hence \(x_-^{-q}=(x_-^{-p})^{q/p}\sim u^{q/p}\); substituting into (3.7b) gives \(|\mu_-|\sim p^{-1}u^{-2q/p}\), proving the second formula of (3.9).

At \(s=2\), the radial equation for the same-side image is the standard \(u=y-y^{-1}\), giving \(y=(u+\sqrt{u^2+4})/2\). Substitution into (3.7) and simplification yields (3.10). The inequality follows from
\[
(u^2+2)^2-u^2(u^2+4)=4>0.
\]
∎

### Proposition 5 (Sharp far-source demagnification threshold)

Fix \(0<s<2\), with \(p=3-s,q=4-s\).

1. If \(1\le s<2\), then \(\mu_{\rm tot}(u;s)<1\) for all sufficiently large \(u\). At \(s=1\) (\(p=2\)),
   \[
   \mu_{\rm tot}(u;1)=1-\frac{1}{2}u^{-3}+O(u^{-9/2})<1
   \quad(u\to\infty).
   \tag{3.11}
   \]
2. If \(0<s<1\), then \(\mu_{\rm tot}(u;s)>1\) for all sufficiently large \(u\).
3. At the GR endpoint \(s=2\), \(\mu_{\rm tot}^{\rm GR}(u)>1\) for every \(u>0\).

Thus the sign of the far-source magnification defect changes across the fractional-order threshold \(s=1\), but the endpoint \(s=2\) is exceptional: any order \(1\le s<2\) demagnifies sufficiently distant sources, while GR never does.

#### Proof

Use (3.9). If \(p<2\) (equivalently \(s>1\)) and \(p>1\), then \(2q/p>q\), so the leading correction to \(\mu_{\rm tot}-1\) as \(u\to\infty\) is \(-(p-1)u^{-q}<0\), hence \(\mu_{\rm tot}<1\) eventually. If \(p=2\) (\(s=1\)), both exponents equal \(q=3\); adding the coefficients gives (writing \(z=1/x_-\), \(z^2=u+1/z\) gives \(z=u^{1/2}+\tfrac12u^{-1}+O(u^{-5/2})\), so \(|\mu_-|=\tfrac12u^{-3}+O(u^{-9/2})\))
\[
\mu_{\rm tot}=1-\left[(p-1)-\frac1p\right]u^{-q}+O(u^{-9/2})
=1-\frac12u^{-3}+O(u^{-9/2}).
\]
If \(p>2\) (\(s<1\)), then \(2q/p<q\), so the positive term \(p^{-1}u^{-2q/p}\) dominates and \(\mu_{\rm tot}>1\) eventually. The endpoint \(s=2\) is (3.10). ∎

*Computational note.* The exact root formulas also show that for every fractional order sampled below \(2\), the total magnification has a finite-offset interval below \(1\) (for example \(s=0.5,u=1\): \(\mu_{\rm tot}=0.93533\); \(s=1,u=2\): \(0.96214\); \(s=1.5,u=3\): \(0.98883\); \(s=1.95,u=30\): \(0.999956\)). We do not promote a proof for all finite offsets here beyond the asymptotic theorem.

---

## 4. Exact power-law cusp lenses and the \(s=1+\gamma\) threshold

Let \(0<\gamma<2\) and impose the homogeneous cusp convergence
\[
\kappa(r)=\kappa_0 r^{-\gamma},\qquad r>0,\quad \kappa_0>0.
\tag{4.1}
\]
This is the fractional analogue of a singular isothermal/power-law lens; it is homogeneous and has infinite total mass for \(\gamma\le2\), so (4.1) is interpreted in the standard distributional homogeneous sense away from \(r=0\) and infinity, just as the classical SIS profile.

### Proposition 6 (Exact deflection, critical curves, and image multiplicity)

#### 4.1 Exact deflection

For \(0<\gamma<2,\ 0<s<2\), let \(C(s,\gamma)\) be given by (2.4), and define
\[
D(s,\gamma;\kappa_0):=
-\frac{2\kappa_0(s-\gamma)}{C(s,\gamma)}
=2^{\,1-s}\kappa_0\,|s-\gamma|\,
\frac{\left|\Gamma\!\left(\frac{\gamma-s}{2}\right)\right|
\Gamma\!\left(\frac{2-\gamma}{2}\right)}
{\Gamma\!\left(\frac{2+s-\gamma}{2}\right)\Gamma\!\left(\frac{\gamma}{2}\right)}>0
\tag{4.2}
\]
for \(\gamma\ne s\), with continuous limit
\[
D(s,s;\kappa_0)=
2^{\,2-s}\kappa_0\,\frac{\Gamma\!\left(1-\frac{s}{2}\right)}
{\Gamma\!\left(\frac{s}{2}\right)}
\tag{4.3}
\]
at \(\gamma=s\). Then the fractional Poisson equation (1.8) with source (4.1) has the homogeneous potential and radial deflection as follows. For \(\gamma\ne s\),
\[
\psi_s(r)=A\,r^{s-\gamma},\qquad
A:=-\frac{2\kappa_0}{C(s,\gamma)},
\qquad
\alpha_s(r)=\psi_s'(r)=D\,r^{s-\gamma-1}=D\,r^{-p},
\tag{4.4}
\]
while at \(\gamma=s\),
\[
\psi_s(r)=D(s,s;\kappa_0)\log r+\text{const},\qquad
\alpha_s(r)=\frac{D(s,s;\kappa_0)}{r}=D(s,s;\kappa_0)r^{-1},
\]
so the same formula \(\alpha_s(r)=D(s,\gamma;\kappa_0)r^{-p}\) holds in the continuous limit. Here
\[
\boxed{\ p:=\gamma+1-s\ } \qquad (-1<p<3).
\tag{4.5}
\]
In particular, at \(s=2\),
\[
D(2,\gamma;\kappa_0)=\frac{2\kappa_0}{2-\gamma},
\qquad
\alpha(r)=\frac{2\kappa_0}{2-\gamma}r^{1-\gamma},
\tag{4.6}
\]
which is the exact classical 2D Poisson radial solution
\[
\frac1r\frac{d}{dr}\bigl(r\psi'(r)\bigr)=2\kappa_0r^{-\gamma}.
\]

#### 4.2 Sign of \(D\)

All gamma factors in (2.4) except \(\Gamma((\gamma-s)/2)\) have positive arguments for \(0<\gamma<2,0<s<2\). Hence
\[
\operatorname{sgn}C(s,\gamma)=\operatorname{sgn}\Gamma\!\left(\frac{\gamma-s}{2}\right)
=
\begin{cases}
<0,&0<\gamma<s,\\
=0\text{ (simple zero, sign changes)},\quad&\gamma=s,\\
>0,&s<\gamma<2.
\end{cases}
\]
For \(\gamma\ne s\), \(A=-2\kappa_0/C\) and \(\alpha'=A(s-\gamma)r^{s-\gamma-1}\), so the product \(A(s-\gamma)\) is positive in both ranges \(\gamma<s\) and \(\gamma>s\); together with the continuous limit (4.3) this proves \(D>0\) for all \(\gamma\) (including \(\gamma=s\), where the derivative of the logarithmic potential is \(D/r\)).

#### 4.3 Critical curves and image count

Let \(f(r)=r-\alpha(r)=r-Dr^{-p}\), \(r>0\). The radial and tangential Jacobian eigenvalues are
\[
\lambda_r(r)=1-\alpha'(r)=1+pD r^{-p-1},
\qquad
\lambda_t(r)=1-\frac{\alpha(r)}r=1-D r^{-p-1}.
\tag{4.7}
\]
There is always one solution of \(\lambda_t=0\), since \(Dr^{-p-1}\) decreases strictly from \(\infty\) to \(0\) (as \(p>-1\)); its radius is
\[
\theta_E=D^{1/(p+1)}.
\tag{4.8}
\]
At \(r=\theta_E\), \(f(r)=r-Dr^{-p}=r(1-Dr^{-p-1})=0\), so this tangential critical curve maps to the caustic point \(\beta=0\). The image structure then has three sharply separated regimes.

**Regime I: \(p>0\), i.e. \(\gamma>s-1\).**  
Then \(f(0^+)=-\infty\), \(f(+\infty)=+\infty\), and
\[
f'(r)=1+pD r^{-p-1}>0.
\]
Thus \(f\) is a strictly increasing bijection \((0,\infty)\to\mathbb R\). For every \(\beta>0\) there is exactly one root of \(f(r)=\beta\) (same side) and one root of \(f(r)=-\beta\) (opposite side): **two images**. There is no radial critical circle. At \(\beta=0\), \(|\boldsymbol{\theta}|=\theta_E\) is the Einstein ring.

**Regime II: \(p=0\), i.e. \(\gamma=s-1\) (possible only for \(1<s<2\)).**  
Then \(\alpha(r)\equiv D\), and \(f(r)=r-D\). For \(\beta>0\), the same-side root \(r=D+\beta\) always exists, while the opposite-side root is \(r=D-\beta>0\) iff \(\beta<D\). Thus:
\[
\#\{\text{images}\}=
\begin{cases}
2,&0<\beta<D,\\
1,&\beta\ge D
\end{cases}
\qquad(p=0).
\tag{4.9}
\]
This is the exact fractional analogue of the singular isothermal sphere threshold, with threshold \(D\).

**Regime III: \(p<0\), i.e. \(\gamma<s-1\) (hence necessarily \(s>1\)).**  
Put \(q:=-p=s-1-\gamma\in(0,1)\). Then \(\alpha(r)=D r^q\), and \(f(r)=r-Dr^q\) satisfies
\[
f(0^+)=0^-,\qquad
f'(r)=1-Dq\,r^{q-1}=-\infty\ \ (r\downarrow0),\qquad
f'(r)\to1\quad(r\to\infty).
\]
There is a unique minimum at
\[
r_c=(Dq)^{1/(1-q)}
=q^{1/(1-q)}\theta_E<\theta_E,
\tag{4.10}
\]
with
\[
f(r_c)=-\frac{1-q}{q}r_c=:-\beta_c<0.
\tag{4.11}
\]
Thus a **radial critical circle** exists at \(r_c\). It maps to the circular caustic of radius
\[
\boxed{\ \beta_c=(1-q)q^{q/(1-q)}\theta_E
=\frac{1-q}{q}(Dq)^{1/(1-q)}.\ }
\tag{4.12}
\]
Moreover:
- For \(0<\beta<\beta_c\), the equation \(f(r)=+\beta\) has one root \(r>\theta_E\) (same side), and \(f(r)=-\beta\) has two roots in \((0,r_c)\) and \((r_c,\theta_E)\) (opposite side): **three images** total.
- For \(\beta=\beta_c\), the two opposite-side roots merge at \(r=r_c\): **two images**, one degenerate on the radial critical curve (magnification divergent).
- For \(\beta>\beta_c\), there are no opposite-side roots and one same-side root: **one image**.

At \(\beta=0\), the ring \(r=\theta_E\) is the tangential critical image; \(r=0\) is a singular limit.

#### 4.4 Sharp threshold summary

Combining all three cases:
\[
\boxed{
\begin{array}{c|c}
\text{condition}&\text{image multiplicity for }\beta>0\\ \hline
\gamma>s-1\ (p>0)&2\text{ for all }\beta>0\\
\gamma=s-1\ (p=0,\ s>1)&2\text{ for }\beta<D,\ 1\text{ for }\beta\ge D\\
\gamma<s-1\ (p<0,\ s>1)&3\text{ for }\beta<\beta_c,\ 1\text{ for }\beta>\beta_c
\end{array}}
\tag{4.13}
\]
Therefore a finite radial caustic exists **if and only if \(s>1+\gamma\)**. For \(0<s\le1\), since \(\gamma>0\), one always has \(\gamma>s-1\), so no radial caustic occurs for any positive cusp slope \(\gamma\). At the GR endpoint \(s=2\), the threshold is the familiar \(\gamma=1\) (isothermal profile): \(\gamma>1\) gives monotone two-image lenses; \(\gamma=1\) gives the SIS one/two-image threshold; \(\gamma<1\) gives a radial caustic and three images in the inner source region.

#### Proof

The potential calculation is (2.5): if \(\psi=A r^{s-\gamma}\) with \(\gamma\ne s\), then
\[
L_s\psi=-A\,C(s,\gamma)r^{-\gamma}=2\kappa_0r^{-\gamma}
\]
so \(A=-2\kappa_0/C\), and differentiation gives (4.4). At \(\gamma=s\), where \(C(s,s)=0\), the finite part is the logarithmic potential $\psi=D(s,s;\kappa_0)\log r+\text{const}$ with derivative \(D(s,s;\kappa_0)/r\), which is exactly the continuous limit of (4.4). Positivity of \(D\) was proved above. The critical equations and monotonicity statements follow by elementary one-variable calculus as detailed in Regimes I–III. Magnification diverges on every critical curve because \(\det J=\lambda_r\lambda_t\) vanishes there. ∎

---

## 5. Obstruction to local weak-lensing observables

In standard lensing, the convergence \(\kappa\) is both a matter quantity, \(\Sigma/\Sigma_{\rm cr}\), and a local image-distortion quantity, \(\kappa_{\rm obs}=\tfrac12\Delta\psi\). The fractional model separates them.

### Theorem 7 (Local Hessian trace versus fractional source)

Let \(0<s<2\), let \(\kappa\in C_c^\infty(\mathbb R^2)\) be real-valued, and let \(\psi_s\) be the solution of (1.8) in \(\mathcal S'(\mathbb R^2)\) normalised by \(\psi_s(x)\to0\) as \(|x|\to\infty\), equivalently \(\psi_s(x)=-2c_{2,s}\int_{\mathbb R^2}\kappa(y)|x-y|^{s-2}\,d^2y\) (the representative used in the proof). Define the observable weak-lensing convergence from the image Jacobian by
\[
\kappa_{\rm obs}:=\frac12\Delta\psi_s.
\tag{5.1}
\]
Then
\[
\boxed{\ \kappa_{\rm obs}=(-\Delta)^{1-s/2}\kappa\ }
\tag{5.2}
\]
in \(\mathcal S'(\mathbb R^2)\).

In particular, suppose \(\kappa\ge0\), \(\kappa\not\equiv0\), and \(x\notin\operatorname{supp}\kappa\) (indeed \(x\) in the complement of the support, where \(\kappa=0\)). Then \(\kappa_{\rm obs}\) is smooth near \(x\) and
\[
\boxed{\ 
\kappa_{\rm obs}(x)=
-C_{2,2-s}\int_{\mathbb R^2}
\frac{\kappa(y)}{|x-y|^{\,4-s}}\,d^2y<0 .
\ }
\tag{5.3}
\]
Conversely, at any global maximum \(x_0\) of \(\kappa\),
\[
\kappa_{\rm obs}(x_0)
=C_{2,2-s}\int_{\mathbb R^2}
\frac{\kappa(x_0)-\kappa(y)}{|x_0-y|^{\,4-s}}\,d^2y\ge0
\tag{5.4}
\]
(with strict inequality unless \(\kappa\) is constant). At \(s=2\), (5.2) reduces to the standard identity \(\kappa_{\rm obs}=\kappa\), and (5.3) vanishes identically outside the support.

#### Proof

Taking Fourier transforms in (1.8),
\[
-|k|^s\widehat\psi_s=2\widehat\kappa
\quad\Longrightarrow\quad
\widehat\psi_s=-2|k|^{-s}\widehat\kappa .
\]
Since \(\Delta\) has Fourier symbol \(-|k|^2\),
\[
\widehat{\kappa_{\rm obs}}
=\frac12(-|k|^2)\widehat\psi_s
=|k|^{2-s}\widehat\kappa .
\]
Putting \(\sigma:=1-s/2\in(0,1)\), we have \(2\sigma=2-s\), and \(|k|^{2-s}\) is the symbol of \((-\Delta)^\sigma\). This proves (5.2).

For \(x\notin\operatorname{supp}\kappa\), the integral representation of the fractional Laplacian of full order \(2\sigma=2-s\in(0,2)\) gives
\[
(-\Delta)^\sigma\kappa(x)
=C_{2,2-s}\,\mathrm{P.V.}\!\int
\frac{\kappa(x)-\kappa(y)}{|x-y|^{2+2\sigma}}\,d^2y ,
\]
with \(C_{2,2-s}>0\). Since \(\kappa(x)=0\) and \(2+2\sigma=4-s\), the principal value is an absolutely convergent negative integral (outside the support), proving (5.3). At a maximum, \(\kappa(x_0)-\kappa(y)\ge0\), giving (5.4). At \(s=2\), \(\sigma=0\) and \((-\Delta)^0=I\). ∎

**Interpretation.** A positive localized mass distribution can produce a locally reconstructed convergence that is positive over the source and **negative in the exterior**, even though the model's source convergence is everywhere nonnegative. Standard shear-based weak-lensing mass reconstruction would therefore infer negative convergence around a positive fractional lens. This is not a coordinate or gauge effect; it is an exact consequence of the nonlocal operator and is absent exactly at \(s=2\).

---

## 6. Failure of the 2D shell theorem for exterior deflection

### Theorem 8 (Exterior multipole expansion and sharp GR cancellation)

Let \(0<s<2\), let \(\kappa\) be circularly symmetric and supported in the closed disk \(|y|\le a\), with total mass \(m=\int\kappa\,d^2y>0\), second radial moment
\[
Q:=\int_{\mathbb R^2}|y|^2\kappa(y)\,d^2y>0,
\tag{6.1}
\]
and finite fourth absolute moment \(M_4:=\int_{\mathbb R^2}|y|^4|\kappa(y)|\,d^2y<\infty\) (automatic when \(\kappa\ge0\) on the disk, in which case \(M_4\le m a^4\)).
Then for \(R=|x|>a\) (as an $R\to\infty$ asymptotic, uniform for $R\ge 2a$), the radial deflection magnitude satisfies
\[
\boxed{\
\alpha_R(R)=K_s\left[
m\,R^{s-3}
+\frac{(s-4)(s-2)}{4}\,Q\,R^{s-5}
+O(M_4R^{s-7})
\right].
\ }
\tag{6.2}
\]
For \(0<s<2\), the second-moment coefficient \((s-4)(s-2)\) is strictly positive. It vanishes at \(s=2\), where the exterior field reduces exactly to
\[
\alpha_R(R)=\frac{m}{\pi R},
\tag{6.3}
\]
independently of the radial profile and of \(a\).

Consequently, for \(0<s<2\), the exterior deflection is **not** determined by the total enclosed mass: two circular distributions with equal \(m\) but different \(Q\) have different fields at the same exterior radius. The classical 2D shell theorem holds only at \(s=2\).

#### Proof

From (2.2)–(2.3) and \(\kappa=m\delta\) generalized to an arbitrary source,
\[
\psi_s(x)=-2c_{2,s}\int \kappa(y)|x-y|^{s-2}\,d^2y .
\]
Differentiating and using \(K_s=2c_{2,s}(2-s)\),
\[
\boldsymbol{\alpha}(x)
=\nabla\psi_s(x)
=K_s\int_{\mathbb R^2}\kappa(y)\,
(x-y)|x-y|^{s-4}\,d^2y .
\tag{6.4}
\]
Let \(x=Rn\), \(|n|=1\), \(R>a\), and set \(a_0:=s-4\). Expand
\[
(x-y)|x-y|^{a_0}
=(Rn-y)R^{a_0}
\left(1-\frac{2n\cdot y}{R}+\frac{|y|^2}{R^2}\right)^{a_0/2}.
\]
Using \((1+u)^{a_0/2}=1+\frac{a_0}{2}u+
\frac{a_0(a_0-2)}{8}u^2+O(u^3)\) with \(u=-2n\cdot y/R+|y|^2/R^2\), collecting terms through order \(R^{a_0-1}=R^{s-5}\), and integrating, the \(O(R^{s-4})\) dipole term vanishes by circular symmetry. The cubic (degree-three) terms are odd in $y$ and integrate to zero by circular symmetry; the quartic remainder is bounded by $C M_4 R^{a_0-3}=O(M_4R^{s-7})$, since $|y|\le a$ and $R>a$ give convergence of the Taylor remainder uniformly in direction. The order-\(R^{s-5}\) vector integral is
\[
\int\kappa(y)\left\{
n\left[\frac{a_0}{2}|y|^2+\frac{a_0(a_0-2)}{2}(n\cdot y)^2\right]
+a_0\,y(n\cdot y)
\right\}d^2y .
\]
For circular symmetry,
\[
\int\kappa(y)|y|^2\,d^2y=Q,\quad
\int\kappa(y)(n\cdot y)^2\,d^2y=\frac Q2,\quad
\int\kappa(y)\,y(n\cdot y)\,d^2y=\frac Q2\,n .
\]
Substituting gives a coefficient along \(n\)
\[
Q\left(\frac{a_0}{2}+\frac{a_0(a_0-2)}{4}+\frac{a_0}{2}\right)
=\frac{a_0(a_0+2)}{4}Q
=\frac{(s-4)(s-2)}4Q,
\]
which proves (6.2). At \(s=2\), \(\Delta\psi=2\kappa\). In polar coordinates,
\[
\frac1r\frac{d}{dr}\bigl(r\psi'(r)\bigr)=2\kappa(r).
\]
Integrating from \(0\) to \(R>a\), with regularity at the origin,
\[
R\psi'(R)=2\int_0^R r\kappa(r)\,dr
=2\cdot\frac{m}{2\pi}=\frac{m}{\pi},
\]
because \(\int_{\mathbb R^2}\kappa\,d^2y=2\pi\int_0^\infty r\kappa(r)\,dr=m\). Hence
\[
\psi'(R)=\frac{m}{\pi R}.
\]
This agrees with the coefficient \((s-4)(s-2)\to0\) in (6.2), and all higher circular multipoles cancel at \(s=2\); hence (6.3). ∎

---

## 7. What this direction establishes for curved-spacetime gravity

The results are restricted to the 2D thin-lens reduction, but they give exact obstructions that any curved-spacetime fractional extension must confront.

1. **Ellipticity and static existence survive.** For \(0<s<2\), \(L_s\) is a positive elliptic pseudodifferential operator with a positive Riesz kernel \(-G_s\); positive sources yield decaying potentials and a well-defined static lens map. Thus fractional calculus can generate consistent elliptic lensing equations at the static level.
2. **Order is bounded by spatial dimension.** In two transverse dimensions, \(0<s<2\) is the maximal interval for a positive locally integrable point-source Green function. This is the transparent \(n=2\) instance of the general potential-theoretic restriction \(0<s<n\).
3. **Local matter–observable duality is lost.** Theorem 7 shows that the very quantity extracted from image distortion, \(\tfrac12\Delta\psi\), is a fractional derivative of the source, not the source. A local Einstein equation \(G_{\mu\nu}=8\pi G T_{\mu\nu}\) cannot produce this relation without an additional nonlocal tensor.
4. **Exterior mass theorem is lost.** Theorem 8 shows that in 2D the fractional field depends on the radial second moment even outside the entire source. A covariant 4D completion would therefore not have a Birkhoff-type or Gauss-law reduction in static spherical symmetry unless further structure is added.
5. **Multiplicity thresholds shift.** The exact \(s=1+\gamma\) threshold changes which cusp slopes permit radial caustics and quadruple-like image configurations. This is a concrete, falsifiable structural consequence of replacing the lens-plane operator.
6. **Flux magnification can invert.** Fractional point lenses with \(1\le s<2\) demagnify sufficiently distant sources (Proposition 5), in sharp contrast with the GR point lens.
7. **No claim of a metric completion.** We have not constructed a generally covariant metric theory whose weak-field limit is (1.8). The scale dependence of the operator and the loss of the local Hessian relation indicate that such a completion would be nonlocal and would require a choice of screen/foliation or a covariant nonlocal kernel.

---

## 8. Verification performed

The script [`source_verification.py`](source_verification.py) was run with Python 3, SymPy 1.14, mpmath 1.3, and SciPy/NumPy. Its saved output is [`source_verification_output.txt`](source_verification_output.txt). It verifies:

- symbolic identities \(K_s=2(2-s)c_{2,s}=2^{2-s}\Gamma(2-s/2)/(\pi\Gamma(s/2))\), \(\lim_{s\to2}K_s=1/\pi\), \(C(2,\gamma)=-(2-\gamma)^2\), \(D(2,\gamma)=2\kappa_0/(2-\gamma)\), and \(\lim_{\gamma\to s}D=2^{2-s}\kappa_0\Gamma(1-s/2)/\Gamma(s/2)\);
- 50-digit root solves for the two point-lens images, exact magnification formulas, near-caustic and far-image asymptotics, the GR analytic magnification formula, and the large-source magnification sign transition at \(s=1\);
- the \(p>0,p=0,p<0\) power-law lens regimes, including \(f'(r_c)=0\), \(f(r_c)=-\beta_c\), and image counts at \(\beta=\beta_c/2,3\beta_c/2\);
- high-order quadrature of the fractional Laplacian of a compact positive source \(\kappa(r)=(1-r^2)^3\), confirming \(\kappa_{\rm obs}<0\) outside its support and \(>0\) at its center;
- the exterior multipole expansion for rings of radius \(a=0.2,0.1,0.05\), with residual \(O(a^4)\), and exact independence of the \(s=2\) exterior field from \(a\).

The computational checks are supplementary; every theorem above has an analytic proof in the text.

---

## 9. Open points

1. **Covariant embedding.** Determine whether (1.8) can arise as a weak-field limit of a generally covariant nonlocal metric equation preserving diffeomorphism constraints and a Bianchi-type conservation law. Our results show it cannot come from a purely local Einstein source on the same lens plane.
2. **3D and spherical screens.** Extend the sharp order barrier \(s<2\) to a screen dimension \(d\), and compare the \(d=2\) lens-plane result with fractional Laplacians on the celestial sphere \(S^2\) or on a spatial slice. The conformal fractional Laplacian on \(S^2\) differs from the Euclidean multiplier and is outside the present definition.
3. **Time delay and multi-plane lensing.** The fractional potential defines a Fermat function \(\mathcal T=\tfrac12|x-b|^2-\psi_s(x)\) at each static screen. Whether a chain of screens gives a well-defined total deflection and arrival-time functional has not been analyzed here.
4. **Full finite-offset magnification theorem.** We proved the large-offset demagnification threshold at \(s=1\). Computational scans indicate a below-unity interval for every \(s<2\); proving monotonicity or locating the exact minimum analytically remains open.
5. **Non-axisymmetric caustics.** The circular cusp calculation is exact. Binary or elliptical fractional lenses require numerical critical-curve equations; no exact caustic-topology theorem is given here.
6. **Regularization/physical profiles.** Homogeneous power-law cusps and point masses are distributional idealizations. Exact finite-support smooth lenses under fractional operators have no closed-form Green convolution in general; their caustics can differ from the homogeneous asymptotics near the boundary.

---

## References

See [`references_source.md`](references_source.md) for the separation between classical/prior material and results derived in this report.
