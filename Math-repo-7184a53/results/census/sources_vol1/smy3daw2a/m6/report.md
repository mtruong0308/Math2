# Lorentz-invariant fractional powers of the d'Alembertian and Klein–Gordon operator

**Member:** m6, swarm `smy3daw2a`  
**Direction:** distribution-theoretic classification of Lorentz-invariant fractional powers of the wave operator and mass-shell operator; causal support, positivity, Huygens failure, and frame/branch obstructions.

## 0. Summary of results

Let \(n=1+d\) be the spacetime dimension, \(n=2\) in \(1+1\) and \(n=4\) in \(3+1\) dimensions. We distinguish carefully between:

- a real Lorentz-invariant Fourier multiplier such as \(|\Box|^{\alpha}\), whose kernel is even and therefore cannot be retarded causal unless it is local;
- the canonical **causal fractional inverse of the wave operator**, defined by Riesz distributions \(R_{2\alpha}\), whose kernel is real, Lorentz invariant, supported in the future light cone, and nonlocal inside that cone.

The principal exact results proved below are:

1. **No-go for even real multipliers.** A real, even, Lorentz-invariant translation-invariant convolution kernel supported in the future light cone is supported at the origin and is therefore a finite sum of derivatives of the Dirac distribution. Consequently, for \(\alpha>0\), the formal local-frame-free replacement \(\Box\mapsto|\Box|^\alpha\), namely Fourier symbol \(|k^{2}|^{\alpha}\), is not a retarded causal operator unless \(\alpha\) is a positive even integer. The same obstruction applies to any real even function of the mass-shell variable such as \(|k^{2}-m^{2}|^{\alpha}\). A real retarded causal nonlocal kernel also cannot be formally self-adjoint.
2. **Causal Riesz family.** The Riesz distributions \(R_z\) give a preferred-frame-free causal family with Laplace transform \((q^{2})^{-z/2}\) in the future tube, wave recursion \(\Box R_z=R_{z-2}\), and convolution semigroup \(R_z*R_w=R_{z+w}\). For real \(z\), they are real distributions.
3. **Exact kernels in \(1+1\) and \(3+1\).** With \(\alpha>0\), the causal kernel of \(\Box_{\mathrm{ret}}^{-\alpha}\) is
   \[
   K^{(1,1)}_\alpha(t,x)
   =\frac{\mathbf 1_{t>|x|}}{2^{2\alpha-1}\Gamma(\alpha)^2}
     (t^2-x^2)^{\alpha-1},
   \qquad n=2,
   \]
   and, for \(\alpha>1\),
   \[
   K^{(3,1)}_\alpha(t,\mathbf x)
   =\frac{\mathbf 1_{t>r}}{2^{2\alpha-1}\pi\,\Gamma(\alpha)\Gamma(\alpha-1)}
     (t^2-r^2)^{\alpha-2},
   \qquad r=|\mathbf x|,
   \]
   while \(K^{(3,1)}_1=\delta(t-r)/(4\pi r)\). For \(0<\alpha<1\) in \(3+1\), \(R_{2\alpha}\) is defined by analytic continuation and is not a positive distribution.
4. **Positivity obstruction.** In \(1+1\), \(K_\alpha\) is a nonnegative locally integrable function (positive measure) for every \(\alpha>0\). In \(3+1\), \(K_1\) is a positive measure on the light cone and \(K_\alpha\) is a positive locally finite measure for every \(\alpha>1\), but for every \(0<\alpha<1\) there is a nonnegative compactly supported test function \(\varphi\) supported strictly inside the future cone with
   \[
   \langle K^{(3,1)}_\alpha,\varphi\rangle<0.
   \]
   Hence positivity of the causal propagator has a sharp dimension-dependent threshold \(\alpha\ge 1\) in \(3+1\).
5. **Huygens obstruction.** In \(1+1\), the support of \(K_\alpha\) is the full closed future cone for every \(\alpha>0\); sharp Huygens propagation already fails at \(\alpha=1\). In \(3+1\), the support is the full closed future cone for every \(\alpha>0\), \(\alpha\ne1\), and is the light-cone boundary only for \(\alpha=1\). Thus among the causal fractional inverse powers only the classical wave operator obeys the sharp Huygens principle in \(3+1\). Every member of the family nevertheless has finite propagation speed because its kernel is supported in the future cone.
6. **Fractional derivative powers are nonlocal.** For \(\beta>0\), \(R_{-2\beta}\) is supported at the origin exactly when \(\beta\in\mathbb N\). For every noninteger \(\beta>0\), \(R_{-2\beta}\) has nonzero action on test functions supported strictly inside the future cone, so a fractional positive power of \(\Box\) is a genuinely nonlocal pseudodifferential operator even after a causal Lorentz-invariant prescription is chosen.
7. **Mass shell.** In \(3+1\), adding a Klein–Gordon mass \(m>0\) already destroys Huygens propagation:
   \[
   G^{\mathrm{ret}}_{m,(3,1)}(t,\mathbf x)
   =\frac{\delta(t-r)}{4\pi r}
    -\frac{m}{4\pi}\mathbf 1_{t>r}
      \frac{J_1\!\left(m\sqrt{t^2-r^2}\right)}{\sqrt{t^2-r^2}},
   \]
   whose interior tail decays with oscillation as
   \[
   -\frac{\sqrt{2m}}{4\pi^{3/2}}\,t^{-3/2}
      \cos\!\left(mt-\frac{3\pi}{4}\right)+O(t^{-5/2})
   \quad (t\to+\infty,\ r\ \text{fixed}).
   \]
   In \(1+1\),
   \[
   G^{\mathrm{ret}}_{m,(1,1)}(t,x)
   =\frac12\mathbf 1_{t>|x|}
      J_0\!\left(m\sqrt{t^2-x^2}\right).
   \]
8. **Preferred-frame and dispersion obstructions.** Coordinate spatial fractional Laplacians or coordinate-time fractional derivatives are not Lorentz invariant, with explicit boost witnesses. Any positive-energy single-valued Lorentz-invariant dispersion relation must be a standard mass hyperboloid \(E(\mathbf p)=\sqrt{|\mathbf p|^2+m^2}\) (including \(m=0\)); a fractional homogeneous dispersion is incompatible with Lorentz invariance in the presence of positive energy.

All distributional identities and signs are checked symbolically and numerically in the accompanying scripts `verify_riesz.py`, `verify_kg.py`, and `verify_frames_branches.py`; saved outputs are in the corresponding `*_output.txt` files. Web search was unavailable during this run, so no literature-priority claim is made.

---

## 1. Conventions and definitions

### 1.1 Minkowski space and Fourier convention

Let \(\mathbb M^{1,d}=\mathbb R^{1+d}\) have coordinates
\(x=(t,x^1,\dots,x^d)\) and metric
\[
\eta=\operatorname{diag}(1,-1,\dots,-1),\qquad
k\cdot x=k^0x^0-\mathbf k\cdot\mathbf x,\qquad
k^2=(k^0)^2-|\mathbf k|^2 .
\]
The wave operator is
\[
\Box=\partial_t^2-\Delta_{\mathbf x}.
\]
For a covector \(k=(\omega,\boldsymbol\xi)\), we use
\[
\widehat f(k)=\int_{\mathbb R^{1+d}} e^{i k\cdot x}f(x)\,dx,
\qquad
f(x)=\frac1{(2\pi)^{1+d}}\int e^{-ik\cdot x}\widehat f(k)\,dk .
\]
Then \(\Box\) acts on \(e^{-ik\cdot x}\) with eigenvalue \(-k^2\). A convolution operator with distribution kernel \(K\) acts by \(f\mapsto K*f\), and its Fourier multiplier is \(\widehat K\). A real kernel satisfies \(\widehat K(-k)=\overline{\widehat K(k)}\); an even kernel satisfies \(\widehat K(-k)=\widehat K(k)\).

A distribution is **supported in the future cone** when its support lies in
\[
\overline V_+=\{x=(t,\mathbf x):t\ge |\mathbf x|\}.
\]
A convolution operator is **retarded causal** if its kernel is supported in \(\overline V_+\). It has **finite propagation speed** when moreover the support is contained in \(\overline V_+\). It obeys the **sharp Huygens principle** if the kernel is supported on the boundary
\[
\partial V_+=\{t=|\mathbf x|\}
\]
(up to the apex \(0\)).

### 1.2 Laplace tube for future-supported distributions

Every distribution supported in \(\overline V_+\) admits a Laplace transform
\[
\mathcal L K(q)=\big\langle K(x),e^{-q\cdot x}\big\rangle
\]
holomorphic on the future tube
\[
\mathcal T^+=\{q\in\mathbb C^{1+d}:\Re q^0>|\Re\mathbf q|\}.
\]
For the wave operator, integration by parts gives
\[
\mathcal L(\Box K)(q)=q^2\mathcal L K(q),\qquad q^2=(q^0)^2-|\mathbf q|^2 .
\]
Since \(\mathcal T^+\) is connected and meets the real future cone in an open set, a holomorphic Laplace transform determines a future-supported distribution uniquely. We use the branch of \((q^2)^{-z/2}\) that is positive for real \(q\) in the open future cone.

### 1.3 What is being differentiated?

The fractional objects below are not obtained by differentiating with respect to coordinate time. They are scalar translation-invariant operators on spacetime fields, equivalently Fourier/Laplace multipliers in the invariant variable \(q^2\). The future time orientation enters only through the support prescription \(\overline V_+\). Every proper orthochronous Lorentz transformation preserves \(\overline V_+\) and \(q^2\); hence the retarded Riesz family is Poincaré covariant without a preferred inertial frame. Any lower initial-time limit such as \(t=0\) would select a hyperplane and break this covariance; see §8.

### 1.4 Poincaré covariance

A scalar convolution operator with kernel \(K\) is Poincaré covariant if \(K(\Lambda x+b)=K(x)\) distributionally for every proper orthochronous \(\Lambda\) and every translation \(b\). Translation invariance is built into convolution. Lorentz invariance of \(K\) means \(K(\Lambda x)=K(x)\) distributionally. For a smooth multiplier \(\sigma(k)\), the corresponding condition is \(\sigma(\Lambda^{-1}k)=\sigma(k)\).

---

## 2. Invariant multipliers, branch choices, and the first no-go theorem

### 2.1 Lorentz invariance and dependence on invariants

The proper orthochronous Lorentz group acts transitively on each connected component of the timelike mass hyperboloids \(k^2=c>0\) and on the spacelike hyperboloid \(k^2=c<0\). Consequently, a continuous multiplier \(\sigma\) that is Lorentz invariant is constant on each component at fixed \(k^2\). On the future timelike component, the past timelike component, and the spacelike component it is described by univariate functions of \(k^2\); it may also have different boundary values on the two timelike components. This freedom precisely permits retarded versus advanced prescriptions. A multiplier that is even under \(k\mapsto -k\) identifies the future and past restrictions, and a real even multiplier is a real function/distribution of \(k^2\) away from the singular set.

The fractional power of \(k^2\) is not automatically a real-valued function. For example, in the spacelike region \(k^2=-a^2<0\), \(a>0\), the principal boundary values are
\[
(k^2\pm i0)^{\alpha}
 =a^{2\alpha}e^{\pm i\pi\alpha}
 =a^{2\alpha}\big(\cos(\pi\alpha)\pm i\sin(\pi\alpha)\big)
\]
for noninteger \(\alpha\). Thus a one-sided power has a nonzero imaginary part on the spacelike cone; taking its real part replaces it by \(\cos(\pi\alpha)|k^2|^\alpha\) there, which is even. The next theorem shows the price of that symmetrization.

### 2.2 No-go for even real causal multipliers

**Theorem 2.1 (even retarded kernels are local).**  
Let \(K\in\mathcal S'(\mathbb R^{1+d})\) be real and even: \(K(-x)=K(x)\). Suppose that as a convolution operator it is retarded causal, i.e. \(\operatorname{supp}K\subseteq\overline V_+\). Then \(\operatorname{supp}K=\{0\}\). Hence \(K\) is a finite linear combination of derivatives of \(\delta_0\), and \(\widehat K(k)\) is a polynomial in \(k\).

*Proof.* Evenness gives \(\operatorname{supp}K=-\operatorname{supp}K\). Since \(\operatorname{supp}K\subseteq\overline V_+\), if \(y\in\operatorname{supp}K\) then \(-y\in\operatorname{supp}K\subseteq\overline V_+\), so \(y\in\overline V_+\cap(-\overline V_+)=\{0\}\). A distribution supported at the origin is a finite sum of derivatives of \(\delta_0\). Its Fourier transform is a polynomial. \(\square\)

**Corollary 2.2 (symmetric absolute fractional powers are not retarded causal).**  
Let \(\alpha>0\). The convolution operator with Fourier multiplier \(|k^2|^\alpha\) is real, even and Lorentz invariant, but it is retarded causal if and only if it is local, which occurs only when \(\alpha\in 2\mathbb N\). Indeed for \(\alpha=2j\) one has \(|k^2|^{2j}=(k^2)^{2j}\), the symbol of \((-\Box)^{2j}\). For every other \(\alpha\) it is not retarded causal. Similarly, for \(m>0\), \(|k^2-m^2|^\alpha\) cannot be retarded causal unless \(\alpha\in 2\mathbb N\).

*Proof.* The Fourier transform \(|k^2|^\alpha\) is an even real continuous function of \(k\). Its inverse Fourier kernel is even. If the kernel were future supported, Theorem 2.1 would make \(|k^2|^\alpha\) a polynomial \(P(k)\). A polynomial invariant under the proper orthochronous Lorentz group is a polynomial in the quadratic invariant \(k^2\) (the ring of invariant polynomials is generated by \(k^2\)), so \(P(k)=Q(k^2)\). Since every real number occurs as \(k^2\) for a suitable covector \(k\), the continuous univariate function \(u\mapsto|u|^\alpha\) would have to be a polynomial on \(\mathbb R\). This happens only when \(\alpha\) is a nonnegative even integer. For \(\alpha=2j\) one indeed has \(|k^2|^{2j}=(k^2)^{2j}\), the symbol of the local operator \((-\Box)^{2j}\). \(\square\)

**Corollary 2.3 (causality and formal self-adjointness).**  
A real translation-invariant scalar convolution operator that is formally self-adjoint satisfies \(K(-x)=\overline{K(x)}=K(x)\); hence its kernel is even. Therefore a nonlocal Lorentz-invariant real retarded causal convolution operator is never formally self-adjoint. In particular, strict retarded causality and spectral self-adjointness cannot both hold for a non-integer fractional power of \(\Box\).

Thus the two requirements often imposed on a relativistic quantum/classical energy operator—real self-adjointness and retarded Lorentz-invariant causality—are incompatible beyond local integer powers. The Riesz family below is causal and real, but it is retarded, not self-adjoint; its \(L^2(\mathbb R^{1+d})\) adjoint is the advanced family \(x\mapsto K(-x)\).

### 2.3 Preferred frames from coordinate fractional operators

**Proposition 2.4 (boost witnesses).**  
Let \(A_s\) be the coordinate spatial fractional Laplacian with Fourier symbol \(|\boldsymbol\xi|^{2s}\), \(s>0\), in the frame \((t,\mathbf x)\). Then \(A_s\) is not Lorentz invariant. Indeed, take a covector with \(\boldsymbol\xi=0\) and \(\omega\ne0\). Under a boost of rapidity \(\eta\) along \(x^1\),
\[
k'^0=\cosh\eta\,\omega-\sinh\eta\,k_1,\qquad
k'_1=-\sinh\eta\,\omega+\cosh\eta\,k_1 .
\]
At \(k_1=0\) one gets \(k'_1=-\sinh\eta\,\omega\), so
\[
|\boldsymbol\xi'|^{2s}=|\sinh\eta|^{2s}|\omega|^{2s}\ne0
\quad\text{whenever }\eta\ne0,\omega\ne0,
\]
whereas \(|\boldsymbol\xi|^{2s}=0\). Hence the multiplier, and therefore the operator, changes under the boost.

Likewise, a whole-line fractional time derivative along the coordinate \(t\)-axis has frequency multiplier depending on \(\omega\); at \(k_1=0\) the same boost changes \(\omega\) to \(\omega\cosh\eta\). A finite-interval Caputo derivative with lower limit \(t=0\) is even more restrictive: it singles out the hyperplane \(t=0\), which a boost maps to a tilted spacelike hyperplane. These coordinate choices therefore introduce a preferred frame unless additional noncovariant structure is added.

### 2.4 Lorentz invariance forces the standard positive-energy mass shell

**Proposition 2.5.**  
Assume a positive-energy dispersion relation is given by a single-valued function \(E:\mathbb R^d\to[0,\infty)\) and that its mass shell
\[
\Sigma_E=\{(E(\mathbf p),\mathbf p):\mathbf p\in\mathbb R^d\}
\]
is invariant under proper orthochronous Lorentz transformations. Then there exists \(m^2\ge0\) such that
\[
E(\mathbf p)=\sqrt{|\mathbf p|^2+m^2}\qquad\text{for all }\mathbf p\in\mathbb R^d.
\]
In particular, no fractional homogeneous dispersion \(E(\mathbf p)=|\mathbf p|^\alpha\) with \(\alpha\ne1\) and no nonquadratic relativistic dispersion is possible.

*Proof.* Put \(M=E(0)\ge0\) and \(m^2=M^2\). The vector \(k=(M,0)\) lies in \(\Sigma_E\).  
- If \(M>0\), its Lorentz orbit is the entire upper mass hyperboloid \(k^2=M^2,\ k^0>0\). Since \(\Sigma_E\) is invariant, it contains the point \((\sqrt{|\mathbf p|^2+M^2},\mathbf p)\) for every \(\mathbf p\). Because \(\Sigma_E\) is a graph, this forces \(E(\mathbf p)=\sqrt{|\mathbf p|^2+M^2}\).  
- If \(M=0\), the orbit of \((0,0)\) is trivial, but any point \((E(\mathbf p),\mathbf p)\) has \(k^2=E(\mathbf p)^2-|\mathbf p|^2\). If this invariant were negative, its spacelike orbit would contain a vector with negative time component, impossible for \(\Sigma_E\); if positive, the argument above would force \(E(0)>0\). Hence \(k^2=0\), and the future null orbit gives \(E(\mathbf p)=|\mathbf p|\).  
This proves the claim. \(\square\)

---

## 3. The Riesz distributions: canonical causal fractional calculus of \(\Box\)

### 3.1 Definition

For \(n=1+d\) let
\[
s(x)=t^2-|\mathbf x|^2,\qquad
\Theta_+(x)=\mathbf 1_{\{t>|\mathbf x|\}} .
\]
For complex \(z\) with \(\Re z>n-2\), define
\[
R_z^{(n)}(x)=
\frac{\Theta_+(x)\,[s(x)]^{(z-n)/2}}
     {2^{z-1}\pi^{(n-2)/2}\Gamma(z/2)\Gamma((z-n+2)/2)} .
\tag{3.1}
\]
Because \(\Re z>n-2\), the exponent satisfies \(\Re((z-n)/2)>-1\), and \(R_z^{(n)}\) is locally integrable near the light cone; near the apex it is integrable when \(\Re z>0\), which is implied by \(\Re z>n-2\) for \(n\ge2\).

**Lemma 3.1 (analytic continuation).**  
For every \(z\in\mathbb C\), \(R_z^{(n)}\) extends uniquely to a distribution supported in \(\overline V_+\), denoted again \(R_z^{(n)}\), in such a way that for \(\Re z\) sufficiently large
\[
\Box R_z^{(n)}=R_{z-2}^{(n)} .
\tag{3.2}
\]
For each real \(z\), \(R_z^{(n)}\) is real-valued as a distribution.

*Proof.* For \(n=2\) and \(n=4\) one computes on functions of \(s=t^2-|\mathbf x|^2\):
\[
\Box f(s)=
\begin{cases}
4(s f''(s)+f'(s)), & d=1,\\[2mm]
4s f''(s)+8f'(s), & d=3.
\end{cases}
\tag{3.3}
\]
For \(\Re z\) sufficiently large (for instance \(\Re z>n+2\), so that the second derivatives in the light-cone variable are locally integrable), substituting (3.1) into (3.3) gives
\[
\Box R_z^{(n)}=R_{z-2}^{(n)} .
\]
Both sides are analytic in \(z\) in their domain of definition, so the identity extends distributionally by analytic continuation to \(\Re z>n-2\) and then to all \(z\) via the definition below. Now choose \(m\in\mathbb N\) with \(\Re(z+2m)>n-2\) and set
\[
R_z^{(n)}:=\Box^m R_{z+2m}^{(n)}.
\tag{3.4}
\]
Independence of \(m\) follows from (3.2). The operation \(\Box^m\) is real and does not enlarge support, so reality and future-cone support follow. \(\square\)

### 3.2 Laplace transform and semigroup

**Lemma 3.2.**  
On the tube \(\mathcal T^+\), with the branch of \((q^2)^{-z/2}\) positive for real future timelike \(q\),
\[
\mathcal L R_z^{(n)}(q)=(q^2)^{-z/2}
\qquad\text{for every }z\in\mathbb C.
\tag{3.5}
\]
Consequently,
\[
R_0^{(n)}=\delta_0,\qquad
\Box R_z^{(n)}=R_{z-2}^{(n)},\qquad
R_z^{(n)}*R_w^{(n)}=R_{z+w}^{(n)}.
\tag{3.6}
\]

*Proof for \(n=2\).* Write \(u=t-x_1\), \(v=t+x_1\). Then \(u,v>0\) on the future cone, \(s=uv\), and \(dt\,dx_1=\frac12 du\,dv\). For real \(q=(q_0,q_1)\) with \(\Re q_0>|\Re q_1|\), put \(a=q_0+q_1\), \(b=q_0-q_1\), so \(\Re a,\Re b>0\). Using (3.1) and \(cdz\) Gamma integrals,
\[
\begin{aligned}
\mathcal L R_z^{(2)}(q)
&=\frac{1}{2^{z-1}\Gamma(z/2)^2}
  \cdot\frac12\int_0^\infty\!\!\int_0^\infty
     e^{-au/2-bv/2}(uv)^{(z-2)/2}\,du\,dv\\
&=\frac{1}{2^{z-1}\Gamma(z/2)^2}\cdot\frac12
  \Gamma(z/2)^2\Big(\frac2a\Big)^{z/2}
                    \Big(\frac2b\Big)^{z/2}\\
&=(ab)^{-z/2}=(q_0^2-q_1^2)^{-z/2}.
\end{aligned}
\]
By Lorentz invariance and analyticity in the tube this holds for all \(q\in\mathcal T^+\).

*Proof for \(n=4\).* First take real \(q\) in the open future cone. The integral is Lorentz invariant, so it depends only on \(q^2\). Evaluate at \(q=(s_0,0,\dots,0)\) with \(s_0>0\) and use spherical coordinates in \(\mathbf x\in\mathbb R^3\):
\[
\begin{aligned}
\mathcal L R_z^{(4)}(s_0,0)
&=4\pi c_z^{(4)}\int_0^\infty e^{-s_0t}\,dt
   \int_0^1 \rho^2(t^2(1-\rho^2))^{(z-4)/2}\,t^3\,d\rho\\
&=4\pi c_z^{(4)}\frac{\Gamma(z)}{s_0^z}
   \cdot \frac12 B\!\left(\frac32,\frac{z-2}{2}\right),
\end{aligned}
\]
where
\[
c_z^{(4)}:=\frac{1}{2^{z-1}\pi\,\Gamma(z/2)\Gamma((z-2)/2)}.
\]
The beta integral is
\[
\frac12 B\!\left(\frac32,\frac{z-2}{2}\right)
=\frac{\sqrt\pi}{4}\,
  \frac{\Gamma((z-2)/2)}{\Gamma((z+1)/2)}.
\]
Cancelling and applying Legendre duplication
\(\Gamma(z)=2^{z-1}\pi^{-1/2}\Gamma(z/2)\Gamma((z+1)/2)\) gives
\[
\mathcal L R_z^{(4)}(s_0,0)=s_0^{-z}.
\]
Since \(q^2=s_0^2\), this equals \((q^2)^{-z/2}\). Analyticity extends it to the tube. Equation (3.5) for all \(z\) follows by analytic continuation; the convolution identity follows by multiplying Laplace transforms and using uniqueness. In particular \(R_0=\delta_0\) because \(\mathcal L\delta_0=1\). \(\square\)

**Definition 3.3 (causal fractional inverse of \(\Box\)).**  
For \(\alpha>0\), define the causal fractional inverse kernel
\[
K_\alpha^{(n)}:=R_{2\alpha}^{(n)}.
\tag{3.7}
\]
Then the operator \(\Box_{\mathrm{ret}}^{-\alpha}\) is convolution by \(K_\alpha^{(n)}\). It satisfies
\[
\mathcal L K_\alpha^{(n)}(q)=(q^2)^{-\alpha},
\qquad
K_\alpha^{(n)}*K_\beta^{(n)}=K_{\alpha+\beta}^{(n)}.
\tag{3.8}
\]
For every positive integer \(m\), \(\Box^m K_m^{(n)}=\delta_0\), so \(u=K_m^{(n)}*f\) solves \(\Box^m u=f\) under the retarded prescription. For noninteger \(\alpha\) equation (3.8) defines the causal pseudodifferential fractional power without choosing a Cauchy surface. Equation (3.5) is the frame-independent meaning of the fractional d'Alembertian.

For a positive fractional derivative order \(\beta>0\), we correspondingly set
\[
D_{\Box,\mathrm{ret}}^{\beta}:=R_{-2\beta}^{(n)}* .
\tag{3.9}
\]
Then \(D_{\Box,\mathrm{ret}}^m=\Box^m\) for positive integers \(m\).

**Branch dictionary.** In the Fourier convention of §1.1, the boundary of the future tube is approached by
\[
q^0=\varepsilon-i\omega,\qquad \mathbf q=-i\boldsymbol\xi,
\qquad \varepsilon\downarrow0.
\]
Thus the retarded fractional multiplier is the boundary value of \((q^2)^{-\alpha}\) from \(\mathcal T^+\), not the real absolute-value function \(|\boldsymbol\xi^2-\omega^2|^{-\alpha}\) nor \((k^2)^\alpha\) with an unspecified complex branch. The choice of future tube is Lorentz invariant; reversing it gives the advanced family, and taking a real part on spacelike covectors destroys retarded support by Corollary 2.2. For a massive operator, the same boundary prescription turns the simple pole at \(k^2=m^2\) into a branch point for noninteger exponent.

---

## 4. Exact kernels in \(1+1\) and \(3+1\)

### 4.1 The \(1+1\) kernel

Putting \(z=2\alpha\) in (3.1) for \(n=2\) gives, for every \(\alpha>0\),
\[
R_{2\alpha}^{(2)}(t,x)
=\frac{\Theta_+(t,x)}{2^{2\alpha-1}\Gamma(\alpha)^2}
  (t^2-x^2)^{\alpha-1}.
\tag{4.1}
\]
The exponent \(\alpha-1>-1\), so this is locally integrable near the light cone; near the apex, \((t^2-x^2)^{\alpha-1}\sim \rho^{2\alpha-2}\) in two dimensions, and \(\rho^{2\alpha-2}\rho\,d\rho=\rho^{2\alpha-1}d\rho\) is integrable for \(\alpha>0\).

At \(\alpha=1\),
\[
R_2^{(2)}(t,x)=\frac12\mathbf 1_{t>|x|},
\]
which indeed satisfies \(\Box R_2^{(2)}=\delta_0\): in null coordinates \(U=t-x,\ V=t+x\), it is \(\frac12H(U)H(V)\) and \(\Box=4\partial_U\partial_V\).

### 4.2 The \(3+1\) kernel

For \(n=4\) and \(\alpha>1\) substitute \(z=2\alpha\) in (3.1):
\[
R_{2\alpha}^{(4)}(t,\mathbf x)
=\frac{\mathbf 1_{t>r}}
 {2^{2\alpha-1}\pi\,\Gamma(\alpha)\Gamma(\alpha-1)}
 (t^2-r^2)^{\alpha-2},
\qquad r=|\mathbf x|.
\tag{4.2}
\]
Local integrability near \(t=r\) requires \(\alpha-2>-1\), i.e. \(\alpha>1\). Near the apex the homogeneity degree is \(2\alpha-4\); in four dimensions this gives \(\rho^{2\alpha-1}d\rho\), integrable for \(\alpha>0\).

At \(\alpha=1\) the coefficient has a pole \(\Gamma(0)^{-1}=0\), and the distribution localizes on the light cone. In terms of \(s=t^2-r^2\),
\[
R_2^{(4)}(t,\mathbf x)=\frac{\delta(t-r)}{4\pi r}.
\tag{4.3}
\]
To verify this, note that the right side is Lorentz invariant, has support on the future light cone, and its Laplace transform at \(q=(s_0,0)\) is
\[
\int_0^\infty e^{-s_0t}\,t\,dt=\frac1{s_0^2}=\frac1{q^2},
\]
which is the same as \((q^2)^{-2/2}\) from (3.5). Uniqueness gives (4.3).

For \(0<\alpha<1\) formula (4.2) is not integrable at the light cone and must be understood by the analytic continuation of Lemma 3.1. It is characterized by \((q^2)^{-\alpha}\) in the tube and by the fact that for every test function supported away from \(t=|\mathbf x|\),
\[
\big\langle R_{2\alpha}^{(4)},\varphi\big\rangle
=\frac{1}{2^{2\alpha-1}\pi\,\Gamma(\alpha)\Gamma(\alpha-1)}
 \int_{t>r}(t^2-r^2)^{\alpha-2}\varphi(t,\mathbf x)\,dt\,d^3x .
\tag{4.4}
\]
This ordinary integral is convergent because the support of \(\varphi\) stays away from the cone.

### 4.3 Recursion and semigroup in kernel form

From (3.2) and (3.3),
\[
\Box K_\alpha^{(n)}=K_{\alpha-1}^{(n)}
\quad\text{for }\alpha>1,
\tag{4.5}
\]
understood distributionally, including the light-cone boundary terms. In particular:
- in \(1+1\), applying \(\Box\) to \(K_\alpha^{(1,1)}\) maps it to \(K_{\alpha-1}^{(1,1)}\);
- in \(3+1\), the same recursion holds and at \(\alpha=1\) gives \(\Box K_1^{(3,1)}=R_0=\delta_0\).

Moreover,
\[
K_\alpha^{(n)}*K_\beta^{(n)}=K_{\alpha+\beta}^{(n)}.
\tag{4.6}
\]
This is a true semigroup law for the causal fractional integration orders, in contrast to finite-interval Caputo derivatives where initial-boundary terms break unrestricted composition.

---

## 5. Positivity and Huygens obstructions

### 5.1 Positivity of the causal propagator

**Theorem 5.1 (positivity threshold).**
1. In \(1+1\), for every \(\alpha>0\), \(K_\alpha^{(2)}=R_{2\alpha}^{(2)}\) is a nonnegative locally integrable function. Thus it defines a positive Radon measure on every compact set and convolution with it preserves nonnegativity.
2. In \(3+1\), \(K_1^{(4)}\) and \(K_\alpha^{(4)}\) for every \(\alpha>1\) are positive locally finite measures. For every \(0<\alpha<1\), \(K_\alpha^{(4)}\) is not a positive distribution: there exists \(\varphi\in C_c^\infty(\mathbb R^{1,3})\), \(\varphi\ge0\), supported strictly inside \(\{t>|\mathbf x|\}\), such that
   \[
   \langle K_\alpha^{(4)},\varphi\rangle<0.
   \tag{5.1}
   \]

*Proof.*  
For \(1+1\), (4.1) has the form
\[
K_\alpha^{(2)}(t,x)
=\frac{1}{2^{2\alpha-1}\Gamma(\alpha)^2}\,
 \mathbf 1_{t>|x|}(t^2-x^2)^{\alpha-1}.
\]
Here \(2^{2\alpha-1}>0\) and \(\Gamma(\alpha)>0\) for \(\alpha>0\), and the power is nonnegative because \(t^2-x^2>0\). Local integrability was checked in §4.1. Thus \(K_\alpha^{(2)}\ge0\).

For \(3+1\) and \(\alpha>1\), (4.2) has coefficient
\[
c_4(\alpha)=\frac{1}{2^{2\alpha-1}\pi\Gamma(\alpha)\Gamma(\alpha-1)}>0
\]
since both Gamma factors are positive for \(\alpha>1\). Thus it is a nonnegative locally integrable function, hence a positive measure. At \(\alpha=1\), (4.3) is a positive multiple of the surface measure \(\delta(t-r)\,dt\,d^3x\) on the future light cone, hence positive.

For \(0<\alpha<1\), write \(\Gamma(\alpha-1)=\Gamma(\alpha)/(\alpha-1)\); then
\[
c_4(\alpha)=\frac{\alpha-1}{2^{2\alpha-1}\pi\Gamma(\alpha)^2}<0.
\tag{5.2}
\]
Choose any nonzero \(\varphi\ge0\) in \(C_c^\infty(\mathbb R^{1,3})\) whose support lies inside \(\{t>r+\varepsilon\}\) for some \(\varepsilon>0\). On the support of \(\varphi\), \(t^2-r^2\ge c_\varphi>0\), so the integral in (4.4) is an ordinary finite positive integral. Since \(c_4(\alpha)<0\), (5.1) follows. \(\square\)

**Corollary 5.2.**  
In \(3+1\), the causal fractional inverse of order \(\alpha\in(0,1)\) does not preserve nonnegativity of sources or initial data. This is a positivity/ghost obstruction of purely Lorentz-invariant origin: it is not removed by choosing a better branch or another inertial frame, because the Riesz distribution is already the unique Poincaré-covariant real retarded family with symbol \((q^2)^{-\alpha}\).

The threshold \(\alpha=1\) is sharp: ordinary wave propagation and all fractional inverse powers with \(\alpha>1\) are positivity preserving in \(3+1\), while the lower fractional orders are not. In \(1+1\) there is no such threshold.

### 5.2 Support and Huygens principle

**Theorem 5.3 (support classification).**
1. In \(1+1\), for every \(\alpha>0\),
   \[
   \operatorname{supp} K_\alpha^{(2)}=\overline V_+ .
   \tag{5.3}
   \]
   Hence the sharp Huygens principle fails even for the ordinary wave operator (\(\alpha=1\)) in \(1+1\): the kernel equals \(1/2\) on the entire interior \(t>|x|\).
2. In \(3+1\), for \(\alpha=1\),
   \[
   \operatorname{supp}K_1^{(4)}
   =\{t=|\mathbf x|\}\cup\{0\}\subset\partial V_+,
   \tag{5.4}
   \]
   so the sharp Huygens principle holds. For every \(\alpha>0\) with \(\alpha\ne1\),
   \[
   \operatorname{supp}K_\alpha^{(4)}=\overline V_+,
   \tag{5.5}
   \]
   so Huygens principle fails.

*Proof.*  
By Lemma 3.1 every \(K_\alpha^{(n)}\) is supported in \(\overline V_+\).  
In \(1+1\), formula (4.1) is strictly positive for every \(t>|x|\) when \(\alpha>0\). Hence every interior point lies in the support; support is closed, so it contains \(\overline V_+\), and equality follows.

In \(3+1\) at \(\alpha=1\), (4.3) shows support is contained in the cone boundary \(t=r\). It contains every point with \(t=r>0\) because the coefficient \(1/(4\pi r)\) is nonzero, and it contains the apex as a limit; hence (5.4).

For \(\alpha>1\), formula (4.2) is strictly positive for every \(t>r\) (the power is positive even when it is negative exponent, because \(t^2-r^2>0\)), so every interior point is in the support and (5.5) follows.

For \(0<\alpha<1\), choose for each interior point \(x_0\) a nonzero nonnegative \(\varphi\in C_c^\infty\) supported in an arbitrarily small ball around \(x_0\) contained in \(\{t>r+\varepsilon\}\). By the argument of Theorem 5.1, \(\langle K_\alpha^{(4)},\varphi\rangle<0\ne0\), so \(x_0\in\operatorname{supp}K_\alpha^{(4)}\). Thus all interior points are in the support; closedness again gives \(\overline V_+\). Since the only remaining value is \(\alpha=1\), (5.5) holds for all \(\alpha>0\), \(\alpha\ne1\). \(\square\)

**Consequences for causality and tails.**  
Every \(K_\alpha^{(n)}\) is supported in \(\overline V_+\), so every fractional order obeys the relativistic speed limit: no point is influenced from outside its past light cone. However, except for \((n,\alpha)=(4,1)\), the kernel does not vanish in the timelike interior \(t>|\mathbf x|\). A delta-like source at the origin produces a tail persisting after the first light-cone arrival. For fixed \(\mathbf x\) and large \(t\):

- in \(1+1\),
  \[
  K_\alpha^{(2)}(t,x)\sim
  \frac{1}{2^{2\alpha-1}\Gamma(\alpha)^2}\,t^{2\alpha-2};
  \tag{5.6}
  \]
- in \(3+1\) for \(\alpha>1\),
  \[
  K_\alpha^{(4)}(t,\mathbf x)\sim
  \frac{1}{2^{2\alpha-1}\pi\Gamma(\alpha)\Gamma(\alpha-1)}
  \,t^{2\alpha-4}.
  \tag{5.7}
  \]
For \(1<\alpha<2\) the \(3+1\) tail decays algebraically and also blows up at the initial wavefront as \((t-r)^{\alpha-2}\) (integrable). For \(\alpha=2\) the interior value is the constant \((8\pi)^{-1}\). For \(\alpha>2\) it grows at late times, as expected from repeated time integration without sufficiently many decay conditions. None of these non-integer orders is compatible with sharp Huygens support.

---

## 6. Fractional positive powers are nonlocal

**Theorem 6.1.**  
Let \(\beta>0\) and consider the causal fractional derivative kernel \(D_{\Box,\mathrm{ret}}^\beta\) with distribution kernel \(R_{-2\beta}^{(n)}\). Then:
\[
\operatorname{supp}R_{-2\beta}^{(n)}=\{0\}
\quad\Longleftrightarrow\quad \beta\in\mathbb N.
\tag{6.1}
\]
For every noninteger \(\beta>0\), there exists \(\varphi\in C_c^\infty(\mathbb R^{1,d})\), \(\varphi\ge0\), supported strictly inside the future cone, such that
\[
\langle R_{-2\beta}^{(n)},\varphi\rangle\ne0.
\tag{6.2}
\]
Hence a fractional positive power of \(\Box\) is nonlocal even inside the future cone; it is not a finite-order differential operator.

*Proof.*  
If \(\beta=m\in\mathbb N\), then repeated use of \(\Box R_z=R_{z-2}\) gives
\(R_{-2m}=\Box^m R_0=\Box^m\delta_0\), whose support is \(\{0\}\).

Conversely, choose \(\varphi\in C_c^\infty\) supported in \(\{t>|\mathbf x|+\varepsilon\}\). For such a test function the analytic continuation of the integral in (3.1) is simply evaluation at \(z=-2\beta\), because on the support of \(\varphi\) the function \(s(x)=t^2-r^2\) is bounded below by a positive constant. Thus
\[
\langle R_{-2\beta}^{(n)},\varphi\rangle
=\frac{1}{2^{-2\beta-1}\pi^{(n-2)/2}
  \Gamma(-\beta)\Gamma(-\beta-(n-2)/2)}
 \int_{t>|\mathbf x|}(t^2-r^2)^{-\beta-n/2}\varphi(x)\,dx .
\tag{6.3}
\]
The integral is finite (the support of \(\varphi\) avoids the cone) and positive for nonzero \(\varphi\ge0\). The gamma reciprocal is nonzero unless \(-\beta\) or \(-\beta-(n-2)/2\) is a pole of \(\Gamma\), i.e. unless \(\beta\) is a nonnegative integer. For \(\beta>0\) noninteger, the coefficient is therefore finite and nonzero, so the pairing is nonzero. Hence the support contains points in the future interior and is not \(\{0\}\). \(\square\)

This result shows that one cannot obtain a causal Lorentz-invariant fractional derivative by simply “lowering the order” of a local differential operator and retaining local support. The price of Lorentz covariance is nonlocality along the whole future light cone, even for positive derivative powers.

---

## 7. Massive Klein–Gordon operator: mass alone destroys Huygens in \(3+1\)

Let \(m>0\) and consider
\[
P_m=\Box+m^2 .
\]
We compute its retarded fundamental solution \(G^{\mathrm{ret}}_m\) satisfying
\[
P_m G^{\mathrm{ret}}_m=\delta_0,\qquad
\operatorname{supp}G^{\mathrm{ret}}_m\subseteq\overline V_+ .
\]

### 7.1 The \(1+1\) massive propagator

**Proposition 7.1.**  
For \(m>0\),
\[
G^{\mathrm{ret}}_{m,(1,1)}(t,x)
=\frac12\mathbf 1_{t>|x|}
J_0\!\left(m\sqrt{t^2-x^2}\right),
\tag{7.1}
\]
where \(J_0\) is the Bessel function of the first kind.

*Proof.*  
Put \(s=t^2-x^2\), \(u=\sqrt{s}\), and \(g(u)=J_0(mu)\). For functions of \(s\), (3.3) in \(1+1\) gives
\[
\Box f(s)=4\big(s f''(s)+f'(s)\big).
\]
In terms of \(u=\sqrt{s}\),
\[
4\big(s g_{ss}+g_s\big)=g_{uu}+\frac1u g_u .
\]
The Bessel equation for \(J_0\) is
\[
g_{uu}+\frac1u g_u+m^2g=0,
\qquad g(0)=J_0(0)=1.
\]
Now use null coordinates \(U=t-x,\ V=t+x\), so \(s=UV\) and \(\Box=4\partial_U\partial_V\). Write \(w=H(U)H(V)g(UV)\). A direct distributional derivative gives
\[
\partial_U\partial_V w
=g(0)\delta(U)\delta(V)
 +H(U)H(V)\big(g'(s)+s g''(s)\big).
\]
Since \(\delta(U)\delta(V)=\frac12\delta(t)\delta(x)\) and \(g(0)=1\),
\[
\Box\Big(\frac12w\Big)
=\delta(t)\delta(x)
 +\frac12\Box g(s)\quad\text{(regular part)}.
\]
Adding \(+\frac12m^2w\) cancels the regular part because \(g\) satisfies the Bessel equation. Hence \((\Box+m^2)[\frac12H(U)H(V)g(UV)]=\delta(t)\delta(x)\). \(\square\)

### 7.2 The \(3+1\) massive propagator

**Proposition 7.2.**  
For \(m>0\) and \(r=|\mathbf x|\),
\[
G^{\mathrm{ret}}_{m,(3,1)}(t,\mathbf x)
=\frac{\delta(t-r)}{4\pi r}
 -\frac{m}{4\pi}\mathbf 1_{t>r}
   \frac{J_1\!\left(m\sqrt{t^2-r^2}\right)}
        {\sqrt{t^2-r^2}} .
\tag{7.2}
\]
Here \(J_1\) is the Bessel function of the first kind of order one.

*Proof.*  
Set \(s=t^2-r^2\), \(u=\sqrt{s}\). For \(3+1\), (3.3) reads
\[
\Box f(s)=4s f''(s)+8f'(s)
        =f_{uu}+\frac3u f_u
\quad\text{when }f=f(u),\ u=\sqrt{s}.
\]
The function \(g(u)=J_1(mu)/u\) satisfies
\[
g_{uu}+\frac3u g_u+m^2g=0
\]
because \(J_1(mu)/u\) is the regular radial solution of the four-dimensional Helmholtz equation. At \(u=0\),
\[
g(u)=\frac m2-\frac{m^3u^2}{16}+O(u^4),
\qquad g(0)=\frac m2 .
\]
The singular light-cone term \(G_0=\delta(t-r)/(4\pi r)\) satisfies
\(\Box G_0=\delta_0\). Write the tail as \(H(s)Cg(\sqrt{s})\). In the variable \(s\),
\[
\Box\big(H(s)Cg\big)
=H(s)C\big(4s g''+8g'\big)+4Cg(0)\delta(s)
\]
(using \(s\delta'(s)=-\delta(s)\)), while the mass term acting on the future-supported part
\(G_0=\Theta(t)\delta(s)/(2\pi)\) contributes
\[
m^2G_0=\frac{m^2}{2\pi}\delta(s)
\quad\text{along the future cone.}
\]
The regular parts cancel by the Bessel equation. The total delta coefficient on the cone is
\[
4Cg(0)+\frac{m^2}{2\pi}
=4C\cdot\frac m2+\frac{m^2}{2\pi}.
\]
Setting this to zero gives \(C=-m/(4\pi)\), which is (7.2). \(\square\)

### 7.3 Tail manifestation and comparison with fractional order

Using the standard Bessel asymptotic
\[
J_1(z)=\sqrt{\frac{2}{\pi z}}\cos\!\left(z-\frac{3\pi}{4}\right)
      +O(z^{-3/2}),\qquad z\to+\infty,
\]
formula (7.2) gives, for fixed \(r\) and large \(t\),
\[
-\frac{m}{4\pi}\frac{J_1(m\sqrt{t^2-r^2})}{\sqrt{t^2-r^2}}
=
-\frac{\sqrt{2m}}{4\pi^{3/2}}\,
t^{-3/2}\cos\!\left(mt-\frac{3\pi}{4}\right)
+O(t^{-5/2}).
\tag{7.3}
\]
Thus a nonzero mass produces an oscillatory algebraic tail in \(3+1\). This is already a violation of Huygens principle for the ordinary local Klein–Gordon equation. It is qualitatively distinct from the nonoscillatory fractional tail (5.7) for massless \(K_\alpha^{(4)}\): the latter depends on the fractional order through a pure power \(t^{2\alpha-4}\), while the massive tail has fixed decay exponent \(3/2\) and frequency \(m\). In \(1+1\), (7.1) has the large-\(t\) behavior
\[
G^{\mathrm{ret}}_{m,(1,1)}(t,x)
\sim \frac{1}{\sqrt{2\pi m t}}
 \cos\!\left(mt-\frac{\pi}{4}\right),
\tag{7.4}
\]
for fixed \(x\).

These formulas show several independent obstructions:

- In \(3+1\), Huygens holds for \(m=0,\alpha=1\) only. Turning on either a mass or a fractional order destroys sharp light-cone support.
- The massive tail oscillates and changes sign; hence even the ordinary positive-time retarded Klein–Gordon propagator is not a positive measure for \(m>0\), unlike the massless \(3+1\) wave propagator.
- The tail exponents and oscillation frequencies are potential observables distinguishing ordinary massive relativistic damping/oscillation from fractional-order propagation, although their identifiability from finite data is not established here.

For fractional powers \((P_m)^{-\alpha}\) with both \(m>0\) and noninteger \(\alpha\), a closed distributional family can be defined by the boundary value \((q^2+m^2)^{-\alpha}\) in the tube, but its support and positivity classification are left open in this report (see §10). The exact integer-\(\alpha=1\) massive formulas above already exhibit the main mass-shell obstruction.

---

## 8. Initial data, Cauchy surfaces, and covariance

The causal Riesz formulation has the following status regarding data:

1. **No preferred initial hyperplane.** The kernel \(R_{2\alpha}\) depends only on the Lorentz-invariant separation \(x-y\) and the future cone. It is defined for all sources without selecting \(t=0\). Any spacelike Cauchy hyperplane \(\Sigma\) can be chosen by an observer, and a proper orthochronous Lorentz transformation maps it and its unit normal to another spacelike hyperplane; the convolution prescription transforms covariantly.
2. **Source versus initial-value formulation.** For \(\alpha=m\in\mathbb N\), \(\Box^m u=f\) is a local equation requiring \(2m\) Cauchy data on a spacelike surface. For noninteger \(\alpha>0\), \(\Box_{\mathrm{ret}}^{-\alpha}u=f\) is equivalent by definition to \(u=R_{2\alpha}*f\). It is nonlocal in spacetime: the value at a point depends on the source throughout its past light cone. To compute a solution one prescribes the source \(f\), or equivalently a full past history; one cannot specify only finitely many local derivatives at one time hypersurface and obtain a closed finite-order evolution equation.
3. **Huygens and domains of dependence.** In \(3+1\), only \(\alpha=1\) has data dependence confined to the boundary of the past light cone. For \(\alpha\ne1\), the past cone interior contributes, so data on the light cone alone are insufficient. In \(1+1\), the interior contribution is already present at \(\alpha=1\).
4. **Coordinate-time Caputo models.** A Caputo derivative \({}^CD_{0+}^\alpha\) on coordinate time \(t\) chooses both a preferred time axis and a preferred hyperplane \(t=0\) through its lower limit. Under a boost these are not preserved. Moreover, Caputo initial data are ordinary derivatives at \(t=0\), while the fractional convolution equation has different natural data. Such a model is therefore not a Lorentz-covariant relativistic theory as written; covariance has to be imposed on a proper-time worldline or in a Lorentz-invariant operator such as the Riesz family.

---

## 9. What is possible and what is impossible: a concise map

| Requirement | Result |
|---|---|
| Poincaré covariance, real kernel, retarded causality, nonlocal | Possible: Riesz \(K_\alpha=R_{2\alpha}\) for real \(\alpha\) |
| Same plus formal self-adjointness | Impossible unless local polynomial (Theorem 2.1, Corollary 2.3) |
| Real even multiplier \(|k^2|^\alpha\) retarded causal | Only for \(\alpha\in2\mathbb N\) (local) |
| Unique causal Lorentz-invariant fractional inverse of \(\Box\) | Yes, \(R_{2\alpha}\), with Laplace \((q^2)^{-\alpha}\) in the future tube |
| Semigroup law in fractional inverse order | Yes, \(K_\alpha*K_\beta=K_{\alpha+\beta}\) |
| Positivity in \(1+1\) | Yes for all \(\alpha>0\) |
| Positivity in \(3+1\) | Yes for \(\alpha\ge1\); no for \(0<\alpha<1\) (explicit negative pairing) |
| Finite propagation speed (support in future cone) | Yes for all \(\alpha>0\) |
| Sharp Huygens principle in \(3+1\) | Only \(\alpha=1\) and \(m=0\) |
| Sharp Huygens principle in \(1+1\) | Never for \(\alpha>0\) (even ordinary wave has interior kernel) |
| Nonlocal tail | For every \(\alpha\ne1\) in \(3+1\); for all \(\alpha>0\) in \(1+1\) |
| Fractional positive derivative local | Only integer order (Theorem 6.1) |
| Positive-energy nonstandard dispersion under Lorentz invariance | Impossible (Proposition 2.5) |
| Coordinate spatial/time fractional operator Lorentz invariant | No (explicit boost counterexample) |

---

## 10. Open problems

1. **Fractional powers of the massive operator.** For \(m>0\), classify support, positivity, and explicit fundamental solutions of the causal family with Laplace multiplier \((q^2+m^2)^{-\alpha}\), \(\alpha>0\) noninteger. Does any fractional order restore sharper support than the massive \(\alpha=1\) tail? Does positivity have an \(\alpha\)-threshold depending on \(m\) and dimension?
2. **Other spacetime dimensions and Huygens classification.** Our exact kernel statements cover \(1+1\) and \(3+1\). A complete classification of \(R_{2\alpha}^{(n)}\) support for all \(n\), especially the analytic-continuation regimes, would test whether odd spatial dimensions \(d\ge5\) have additional exceptional orders. Known classical Huygens results suggest only \(\alpha=1\) in odd \(d\ge3\), but a full Riesz proof was not attempted here.
3. **Energy-momentum and conserved stress tensors.** Since \(R_{2\alpha}\) is nonlocal for noninteger \(\alpha\), there is no local finite-order Lagrangian. Whether a conserved symmetric stress-energy tensor with positivity can be defined using a nonlocal Noether formalism, and how it behaves under Lorentz boosts, remains open. Corollary 2.3 shows that a real retarded operator itself cannot be self-adjoint, so any Hilbert-space energy interpretation requires a symmetrization that loses retarded support.
4. **Quantum positivity/ghosts.** The negative pairing of Theorem 5.1 in \(3+1\) for \(0<\alpha<1\) rules out a naive positive probability interpretation for the retarded propagator. A full Krein/Hilbert-space analysis of the corresponding nonlocal equations, including reflection positivity, was not carried out.
5. **Branch/pole prescriptions for mass-shell fractional equations.** The analytic function \((k^2-m^2)^\alpha\) has a branch point at the mass shell for noninteger \(\alpha\). A classification of Lorentz-covariant boundary-value prescriptions (retarded, Feynman, Pauli–Villars-like subtractions) and their Källén–Lehmann spectral densities is needed.
6. **Curved spacetime and finite temperature.** The Riesz construction uses translation invariance and the flat future cone. Curved-space Hadamard parametrix analogues, and whether fractional powers preserve Hadamard singularity structure, are outside this report.
7. **Experimental/structural identifiability.** The distinct tails in (5.7) and (7.3) suggest possible model-identifiability questions, but no inverse-problem theorem from finite data is proved here.

---

## Appendix A. Verification scripts and outputs

- `verify_riesz.py`, `verify_riesz_output.txt`:
  symbolic checks of the \(1+1\) and \(3+1\) denominator constants, the recursion \(\Box K_\alpha=K_{\alpha-1}\), the \(1+1\) null-coordinate Laplace integral, the \(4\)-dimensional beta-integral/duplication calculation, Gamma signs, and numerical quadrature of the pairing with a nonnegative compact test function strictly inside the future cone.
- `verify_kg.py`, `verify_kg_output.txt`:
  SymPy checks of the Bessel radial equations \(J_0(mu)\) and \(J_1(mu)/u\), the boundary matching coefficient \(C=-m/(4\pi)\), and mpmath checks of the large-\(t\) Bessel tail asymptotics in \(1+1\) and \(3+1\).
- `verify_frames_branches.py`, `verify_frames_branches_output.txt`:
  symbolic checks of boost non-invariance of the spatial fractional Laplacian, time-frequency shift, spacelike branch phases, and the phase sum \(2\cos(\pi\alpha)|k^2|^\alpha\).

No numerical experiment is used as a substitute for a proof; the quadrature output is a consistency check of the sign and normalization formulas proved above.
