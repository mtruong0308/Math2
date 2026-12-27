# Preferred frames, exact dispersion signatures, and identifiability for coordinate-time fractional relativistic equations

**Member m4**, swarm `smy3daw2a`, direction **d8**. This report is self-contained; all statements are proved below. Numerical checks and their saved outputs are listed in Section 9 and live in this directory. No literature-priority claim is made; standard classical and fractional-calculus inputs are separated from the results proved here in `references.md`.

---

## 0. Summary

A relativistic fractional theory has to say **what is differentiated** and **with respect to what parameter**. This report analyses the class of *coordinate-time* fractional operators (Caputo, Riemann–Liouville and the translation-invariant Weyl/Marchaud derivative) applied to relativistic fields and clocks, and establishes exact no-go statements, exact dispersion/decay identities and identifiability limits.

**Main results.**

1. **No-go for Lorentz-covariant coordinate-time fractional derivatives (Theorem 2.3).** A translation-invariant Fourier multiplier with continuous symbol commuting with the proper orthochronous Lorentz group has a symbol that is constant on every Lorentz orbit; in particular it is a function of the Lorentz scalar $k^2=k_0^2-|\vec k|^2$ on the time-like sheet. The Weyl time-fractional derivative $D_n^\alpha$ along a future unit timelike vector $n$ has symbol $(-i\,n\!\cdot\!k)^\alpha$, depends on $n$, and satisfies $U_\Lambda D_n^\alpha U_\Lambda^{-1}=D_{\Lambda n}^\alpha$; hence $D_n^\alpha=D_m^\alpha\iff n=m$, its invariance group is the stabiliser of $n$ (isomorphic to $SO(d)$), and **no translation-invariant Lorentz-invariant operator equals a coordinate-time fractional derivative**. The only homogeneous Lorentz-invariant fractional multipliers are branch-selected functions of $k^2$ (fractional d'Alembertians, the complementary direction d1).
2. **Exact base-hyperplane and boost defects of Caputo/RL (Propositions 3.1, 3.3).** Coordinate-time Caputo and Riemann–Liouville derivatives are not translation invariant (exact null-function and shift formulas); under a Lorentz boost the Caputo derivative acquires an explicit non-zero **sliver defect**: the boosted-frame Caputo integral runs from the boosted simultaneity hyperplane $\{t'=0\}$, whereas the pulled-back lab derivative runs from $\{t=0\}$. For $g(t)=t$ the defect is $(\gamma^\alpha/\Gamma(2-\alpha))[\,b^{1-\alpha}-(\gamma t')^{1-\alpha}\,]$, $b=\gamma(t'+Vx')$.
3. **Exact dispersion and group velocity of the time-fractional wave equation $D_t^\gamma u=c^2\Delta u$ (Theorem 4.1).** For $\gamma\in(1,2)$ the dispersion roots are $\omega_\sigma(\vec k)=(c|\vec k|)^{2/\gamma}\exp\{i(\pi/2+\sigma\pi/\gamma)\}$ ($\sigma=\pm1$); they are decaying ($\operatorname{Im}\omega_\sigma<0$) and their phase and group velocities grow like $|\vec k|^{\,2/\gamma-1}\to\infty$ as $|\vec k|\to\infty$: no finite speed limit.
4. **The dispersion set is not Lorentz invariant for $\gamma\neq2$ (Theorem 4.2)**, with a short asymptotic proof and an explicit numerical counterexample; at $\gamma=2$ it is exactly the light cone. The equation's exact scaling symmetry is $(t,x)\mapsto(\lambda^2t,\lambda^\gamma x)$ (Theorem 4.3), so the "characteristic cone" is $|x|\sim t^{\gamma/2}$, not $|x|=ct$: superluminal at short times and sub-ballistic at long times.
5. **Causal Caputo diffusion $0<\gamma<1$ (Theorem 4.4):** unique mild solution $\widehat u(t,k)=E_\gamma(-c^2|k|^2t^\gamma)\widehat u_0(k)$, subordination representation, positivity and **infinite propagation speed**; for $u_0=\delta$ the kernel is exactly self-similar, $u(t,x)=t^{-\gamma d/2}\Phi_\gamma(x/t^{\gamma/2})$.
6. **Fractional clocks (Propositions 5.1, 5.3, Theorem 5.2).** For an inertial clock ($t=\gamma\tau$), ${}^C D_\tau^\alpha=\gamma^\alpha\,{}^C D_t^\alpha$, so a proper-time law ${}^C D_\tau^\alpha y=-\kappa y$ is the lab-time law ${}^C D_t^\alpha y=-\kappa\gamma^{-\alpha}y$: the **rate coefficient** scales with exponent $-\alpha$ (not $-1$). For an accelerated clock the proper-time memory kernel is the warped kernel $(\tau(t)-\tau(s))^{-\alpha}$; it equals a fixed-order lab-time Caputo kernel if and only if $\tau$ is affine, i.e. the speed is constant (not necessarily rectilinear motion). Proper-time laws are Poincaré covariant because $\tau$ is a scalar.
7. **Identifiability (Theorem 6.1).** (a) Free inertial motion never identifies $\alpha$: ${}^C D_t^\alpha p=0$ has the same solutions for every $\alpha$. (b) A single inertial clock cannot distinguish proper-time from coordinate-time fractional relaxation. (c) The half-life obeys $T_{1/2}(\gamma)=\gamma T_{1/2}(1)$ for every $\alpha$: **half-life time dilation is blind to the fractional order**. (d) By Pollard's representation every fractional relaxation curve is exactly a positive mixture of ordinary exponential decays, so a decay curve alone does not identify "fractional order" as opposed to a continuum of ordinary modes. (e) Only the large-time tail identifies $\alpha$: $E_\alpha(-\kappa t^\alpha)\sim t^{-\alpha}/(\kappa\Gamma(1-\alpha))$.

---

## 1. Setting, conventions and definitions

### 1.1 Minkowski space, Fourier convention, Lorentz group

Let $d\ge 1$ and $M=\mathbb R^{1,d}$ with coordinates $x=(x^0,x^1,\dots,x^d)=(ct,\vec x)$ (we set $c=1$ except where powers of $c$ are displayed). The metric is $\eta=\operatorname{diag}(1,-1,\dots,-1)$, so
$$k\cdot x=k_0x^0-\vec k\cdot\vec x,\qquad k^2=k_0^2-|\vec k|^2.$$
The Fourier transform is
$$\widehat f(k)=\int_{\mathbb R^{1,d}}e^{i\,k\cdot x}f(x)\,dx,\qquad
f(x)=\frac{1}{(2\pi)^{d+1}}\int_{\mathbb R^{1,d}}e^{-i\,k\cdot x}\widehat f(k)\,dk .$$
With this convention $\partial_\mu\mapsto -ik_\mu$, $\Box:=\partial_0^2-\Delta\mapsto -k^2$, and a plane wave $e^{-i\omega t+i\vec k\cdot\vec x}$ corresponds to the covector $k=(\omega,\vec k)$.

$SO^+(1,d)$ is the connected proper orthochronous Lorentz group. A boost of rapidity $\theta\in\mathbb R$ in the $x^1$ direction is
$$x^0{}'=x^0\cosh\theta-x^1\sinh\theta,\qquad x^1{}'=x^1\cosh\theta-x^0\sinh\theta,$$
i.e. $t'=\gamma_L(t-Vx)$ etc. with $\gamma_L=\cosh\theta$, $V=\tanh\theta$. The induced action on functions is
$$(U_\Lambda f)(x):=f(\Lambda^{-1}x),\qquad \Lambda\in SO^+(1,d).$$
On the Fourier side $\widehat{U_\Lambda f}(k)=\widehat f(\Lambda^{-1}k)$ and the symbol of $U_\Lambda TU_\Lambda^{-1}$ is $\sigma(\Lambda^{-1}k)$.

A *unit future timelike vector* $n$ satisfies $n^2=1$, $n^0>0$. For such $n$ and timelike covectors $k$, $n\cdot k$ can have either sign; the open set
$$T_+:=\{k\in\mathbb R^{1,d}:\ k^2>0,\ k_0>0\}$$
is nonempty (it contains $k=(1,\vec 0)$).

### 1.2 Fractional operators used in this report

Throughout $\alpha\in(0,1)$ and $\gamma\in(0,2)$.

**(a) Riemann–Liouville integral and derivative on an interval.** For $f\in L^1(a,b)$,
$$(I_{a+}^\alpha f)(t)=\frac{1}{\Gamma(\alpha)}\int_a^t(t-s)^{\alpha-1}f(s)\,ds,$$
and for $f$ with $I_{a+}^{1-\alpha}f\in AC[a,b]$,
$$D_{a+}^\alpha f:=\frac{d}{dt}\,I_{a+}^{1-\alpha}f .$$
In particular $I_{a+}^\alpha I_{a+}^\beta=I_{a+}^{\alpha+\beta}$ (Fubini).

**(b) Caputo derivative.** For $f\in AC[a,b]$ (more generally $W^{1,1}$),
$${}^C D_{a+}^\alpha f(t):=I_{a+}^{1-\alpha} f'(t)=\frac{1}{\Gamma(1-\alpha)}\int_a^t(t-s)^{-\alpha}f'(s)\,ds .$$

**(c) Marchaud / Weyl derivative along a direction.** For $v\in\mathbb R^{1,d}$ and $f\in\mathcal S(\mathbb R^{1,d})$,
$$D_v^\alpha f(x):=\frac{1}{\Gamma(-\alpha)}\int_0^\infty\big(f(x-sv)-f(x)\big)\,s^{-1-\alpha}\,ds . \tag{1.1}$$
The integral converges absolutely for $f\in\mathcal S$ (near $s=0$ the difference is $O(s)$, and $s^{-\alpha}$ is integrable since $\alpha<1$; at infinity $s^{-1-\alpha}$ is integrable). For $v=n$ a unit future timelike vector we write $D_n^\alpha$. The operator is real (the kernel is real) and translation invariant.

**(d) Fractional powers by Fourier multiplier.** For $\gamma\in(0,2)$ and $f\in\mathcal S(\mathbb R^{1,d})$ define $D_t^\gamma$ by
$$\widehat{D_t^\gamma f}(k)=(-ik_0)^\gamma\,\widehat f(k),\qquad k_0\in\mathbb R, \tag{1.2}$$
where $z^\gamma=\exp(\gamma(\log|z|+i\arg z))$ is the **principal branch**, $\arg z\in(-\pi,\pi)$ (the cut is the negative real axis; for real $k_0$ the value is $(-ik_0)^\gamma=|k_0|^\gamma e^{-i\pi\gamma\operatorname{sgn}(k_0)/2}$, which is continuous at $k_0=0$). For $\gamma\in(0,1)$, $D_t^\gamma$ coincides with the Marchaud derivative $D_{e_0}^\gamma$ of (1.1) (Theorem 2.3(1) and its proof); for $\gamma=1$ it is $\partial_t$. We use the same letter $D_t^\gamma$ for the resulting operator on $\mathcal S'$ by duality. Note the reality property: $\overline{(-ik_0)^\gamma}=(ik_0)^\gamma$, so $D_t^\gamma$ maps real-valued functions to real-valued functions/distributions.

**(e) Convolution/Volterra equivalence.** For $0<\gamma<1$ and continuous $g$, the equation ${}^C D_{0+}^\gamma y=g$ with $y(0)=y_0$ is equivalent to $y=y_0+I_{0+}^\gamma g$ (apply $I^\gamma$ to $I^{1-\gamma}g$). We use this repeatedly.

**(f) Mittag–Leffler.** $E_{\alpha,\beta}(z)=\sum_{k\ge0}z^k/\Gamma(\alpha k+\beta)$, $E_\alpha:=E_{\alpha,1}$. For $0<\alpha<1$: $E_\alpha(-x)$ is completely monotone on $x\in[0,\infty)$, $E_\alpha(0)=1$, $E_\alpha(-x)\downarrow0$, and
$$E_\alpha(-x^\alpha)=\int_0^\infty e^{-rx}K_\alpha(r)\,dr,\qquad\text{equivalently}\qquad
E_\alpha(-x)=\int_0^\infty e^{-r\,x^{1/\alpha}}K_\alpha(r)\,dr,\qquad
K_\alpha(r)=\frac{1}{\pi}\,\frac{r^{\alpha-1}\sin(\pi\alpha)}{r^{2\alpha}+2r^\alpha\cos(\pi\alpha)+1}\ \ge 0, \tag{1.3}$$
(Pollard's representation; note the argument $x^\alpha$), with $E_\alpha(-x)\sim 1/(x\Gamma(1-\alpha))$ as $x\to\infty$; and ${}^C D_{0+}^\alpha E_\alpha(-\lambda t^\alpha)=-\lambda E_\alpha(-\lambda t^\alpha)$ for $\lambda\in\mathbb R$. These standard facts, with their usual proofs, are recorded in the project survey [S, §2] and its references [Pollard 1948; Gorenflo–Mainardi 2008; Gorenflo et al. 2014]. Here and below [S] denotes `results/fractional_calculus_survey.tex`.

### 1.3 What "covariant" means here

* A linear operator $T$ on $\mathcal S(\mathbb R^{1,d})$ is **Lorentz covariant** (Lorentz invariant) if $U_\Lambda T U_\Lambda^{-1}=T$ for all $\Lambda\in SO^+(1,d)$; **Poincaré covariant** if additionally it commutes with all spacetime translations.
* A scalar equation $Lu=0$ is **Lorentz covariant** if $u$ solves it implies $U_\Lambda u$ solves it for every $\Lambda$.
* A point-particle law is **Poincaré covariant** if proper-time-parametrised worldlines are mapped to proper-time-parametrised worldlines with the same parameter $\tau$ (proper time is a Poincaré scalar, Proposition 5.3).

"Preferred frame" means that the invariance group of the operator/equation is a proper subgroup of the Poincaré group. "Preferred direction" means a fixed future unit timelike $n$ entering the symbol.

All function-space statements below are on $\mathcal S(\mathbb R^{1,d})$ (or $\mathcal S'$ by duality); for initial-value problems we use $u_0\in\mathcal S(\mathbb R^d)$ and $u\in C([0,\infty);L^2(\mathbb R^d))$.

---

## 2. Lorentz invariance forces the absence of a preferred time direction

### 2.1 Orbit structure of the Lorentz group on covectors

**Lemma 2.1 (orbits).** Let $d\ge1$ and let $SO^+(1,d)$ act on covectors $k\in\mathbb R^{1,d}$ by $k\mapsto \Lambda k$.
1. The open set $T_+=\{k^2>0,\ k_0>0\}$ is a single orbit.
2. Each set $\{k^2=c\}$ with $c>0$ is the union of exactly two orbits $\{k_0>0\}$ and $\{k_0<0\}$.
3. For $d\ge2$, $\{k^2<0\}$ is a single orbit; for $d=1$ it is the union of two orbits $\{k_1>0\}$ and $\{k_1<0\}$ (the sign of $k_1$ is Lorentz invariant on $\{k^2<0\}$).
4. The punctured null cone $\{k^2=0\}\setminus\{0\}$ is the disjoint union of the two orbits $\{k^2=0,\ k_0>0\}$ and $\{k^2=0,\ k_0<0\}$ (future and past null cones), while $\{0\}$ is a separate orbit.

*Proof.* (1) Let $k\in T_+$ and put $m=\sqrt{k^2}>0$. Apply a rotation $R\in SO(d)$ sending $\vec k$ to $|\vec k|e_1$ (if $\vec k=0$ take $R=1$). Then apply the boost $\Lambda_\theta$ in the $e_1$ direction with $\cosh\theta=k_0/m$, $\sinh\theta=|\vec k|/m$ (legal since $k_0^2-|\vec k|^2=m^2$); with the conventions of §1.1,
$$k_0'=\cosh\theta\,k_0-\sinh\theta\,|\vec k|=\frac{k_0^2-|\vec k|^2}{m}=m,\qquad
k_1'=\cosh\theta\,|\vec k|-\sinh\theta\,k_0=0 .$$
Hence every $k\in T_+$ is sent to $(m,\vec 0)$. If $k,\tilde k\in T_+$ have the same $k^2=m^2$, both are sent to $(m,\vec 0)$; if $k^2\ne\tilde k{}^2$ they cannot be in the same orbit because $k^2$ is invariant. Thus the orbits in $T_+$ are the level sets $\{k^2=m^2,k_0>0\}$. (2) The sign of $k_0$ is preserved by $SO^+(1,d)$ (by definition of orthochronous); transitivity on each sheet follows from (1) by applying the same construction to $\pm k$. (3) For $k^2=-r^2<0$, rotate so that $\vec k=(k_1,0,\dots)$, $k_1>0$ (for $d\ge2$ this is always possible; for $d=1$ it is not, and $k_1$ keeps its sign). Then $k_1^2-k_0^2=r^2$; the boost with $\cosh\theta=k_1/r$, $\sinh\theta=k_0/r$ gives $k_0'=0$, $k_1'=r$. Then $SO(d)$ acts transitively on the sphere $|\vec k'|=r$ (for $d=1$ the sphere is $\{\pm r\}$ and the sign of $k_1$ cannot be changed). (4) is standard and not used below. $\square$

### 2.2 A Lorentz-invariance test for translation-invariant operators

A **Fourier multiplier** with symbol $\sigma$ is the operator $T_\sigma$ defined by $\widehat{T_\sigma f}=\sigma\widehat f$ on $\mathcal S$, where $\sigma$ is a measurable function of polynomial growth (all our symbols are continuous and smooth off a hyperplane). Such $T_\sigma$ is translation invariant, and conversely every translation-invariant continuous linear operator $\mathcal S\to\mathcal S'$ is of this form (Schwartz's kernel theorem; we only need the easy direction).

**Lemma 2.2 (Lorentz invariance test).** Let $\sigma$ be continuous on $\mathbb R^{1,d}\setminus\{0\}$ with polynomial growth. Then $U_\Lambda T_\sigma U_\Lambda^{-1}=T_\sigma$ for all $\Lambda\in SO^+(1,d)$ if and only if $\sigma$ is constant on every orbit of Lemma 2.1. In particular, on $T_+$ there is a function $f_+$ of one variable with
$$\sigma(k)=f_+(k^2),\qquad k\in T_+. \tag{2.1}$$

*Proof.* $\widehat{U_\Lambda T_\sigma U_\Lambda^{-1}f}(k)=\sigma(\Lambda^{-1}k)\widehat f(k)$, so Lorentz invariance is equivalent to $(\sigma\circ\Lambda^{-1}-\sigma)\widehat f=0$ for all $f\in\mathcal S$. Since $\{\widehat f:f\in\mathcal S\}=\mathcal S$ is dense in $L^2_{\rm loc}$ and both functions are continuous, $\sigma(\Lambda^{-1}k)=\sigma(k)$ for all $k\ne0$; i.e. $\sigma$ is constant on orbits. Lemma 2.1(1) then gives (2.1). $\square$

### 2.3 The no-go theorem

**Theorem 2.3 (preferred-direction rigidity; no Lorentz-covariant coordinate-time fractional derivative).**
Let $\alpha\in(0,1)$ and let $n,m$ be future unit timelike vectors.
1. $D_n^\alpha$ is a Fourier multiplier on $\mathcal S(\mathbb R^{1,d})$ with symbol $\sigma_n(k)=(-i\,n\!\cdot\!k)^\alpha$ (principal branch). It is real and translation invariant.
2. For every $\Lambda\in SO^+(1,d)$,
$$U_\Lambda D_n^\alpha U_\Lambda^{-1}=D_{\Lambda n}^\alpha . \tag{2.2}$$
3. $D_n^\alpha=D_m^\alpha$ if and only if $n=m$.
4. $\{\Lambda\in SO^+(1,d):\ U_\Lambda D_n^\alpha U_\Lambda^{-1}=D_n^\alpha\}=\{\Lambda:\Lambda n=n\}\cong SO(d)$. This is a proper subgroup of $SO^+(1,d)$ for $d\ge1$.
5. **No-go.** Let $T$ be a translation-invariant Fourier multiplier with continuous symbol of polynomial growth. If $T$ is Lorentz covariant, then $T\ne D_n^\alpha$ for every $n$ and every $\alpha\in(0,1)$; more generally the symbol of $T$ cannot equal $(-i\,n\!\cdot\!k)^\alpha$ on any open subset of $T_+$.
6. **What remains possible.** If in addition $\sigma$ is homogeneous of degree $\beta\in\mathbb R$ ($\sigma(\lambda k)=\lambda^\beta\sigma(k)$, $\lambda>0$), then
$$\sigma(k)=C_+(k^2)^{\beta/2}\ \ (k\in T_+),\qquad
\sigma(k)=C_-(k^2)^{\beta/2}\ \ (k^2>0,\ k_0<0),$$
and, for $d\ge2$, $\sigma(k)=C_0(-k^2)^{\beta/2}$ on $k^2<0$ (for $d=1$ possibly different constants on $k_1\gtrless0$). Up to these constants on the orbits, these are the homogeneous symbols built from (branches of) fractional powers of the d'Alembertian $k^2$ (the complementary direction d1).

*Proof.* (1) By (1.1), for $f\in\mathcal S$,
$$\widehat{D_v^\alpha f}(k)=\frac{1}{\Gamma(-\alpha)}\int_0^\infty\big(e^{i\,s\,k\cdot v}-1\big)s^{-1-\alpha}\,ds\ \widehat f(k).$$
Let $\omega=k\cdot v\in\mathbb R$. Integration by parts gives, for $0<\alpha<1$,
$$\int_0^\infty(e^{i\omega s}-1)s^{-1-\alpha}ds=\frac{i\omega}{\alpha}\int_0^\infty s^{-\alpha}e^{i\omega s}ds .$$
Rotating the contour to the imaginary axis (for $\omega>0$ put $s=iy$, use Jordan's lemma; for $\omega<0$ take conjugates) gives
$$\int_0^\infty s^{-\alpha}e^{i\omega s}ds=\Gamma(1-\alpha)(-i\omega)^{\alpha-1}.$$
Since $\Gamma(1-\alpha)=-\alpha\Gamma(-\alpha)$, the coefficient equals $\Gamma(-\alpha)(-i\omega)^\alpha$; dividing by $\Gamma(-\alpha)$ proves $\sigma_v(k)=(-i\,k\cdot v)^\alpha$. Reality: $\sigma_v(-k)=\overline{\sigma_v(k)}$. (2) By §1.1, the symbol of $U_\Lambda D_n^\alpha U_\Lambda^{-1}$ is $\sigma_n(\Lambda^{-1}k)=(-i\,n\cdot\Lambda^{-1}k)^\alpha=(-i\,(\Lambda n)\cdot k)^\alpha=\sigma_{\Lambda n}(k)$, where we used $(Λn)\cdot k=n\cdot Λ^{-1}k$ (Lorentz invariance of the bilinear form). (3) Equality of the multipliers gives equality of the continuous symbols on $\mathbb R^{1,d}\setminus\{0\}$. The open set $\mathcal O=\{k:\ n\cdot k>0,\ m\cdot k>0\}$ is nonempty (take $k=n+m$, since $n\cdot m\ge1$ for unit future timelike vectors: indeed $n\cdot m\ge|n||m|=1$). On $\mathcal O$ both symbols equal $|n\cdot k|^\alpha e^{-i\pi\alpha/2}$ and $|m\cdot k|^\alpha e^{-i\pi\alpha/2}$, so $n\cdot k=m\cdot k$ for all $k\in\mathcal O$; hence $n=m$. (4) By (2.2) and (3), $U_\Lambda D_n^\alpha U_\Lambda^{-1}=D_n^\alpha\iff \Lambda n=n$. Conjugating by a Lorentz transformation that sends $n$ to $e_0$ identifies the stabiliser with the stabiliser of $e_0$, i.e. the block-diagonal matrices $\operatorname{diag}(1,R)$, $R\in SO(d)$. (5) Suppose $T$ is Lorentz covariant, so by Lemma 2.2 its symbol $\sigma$ is constant on each Lorentz orbit, and suppose for contradiction that $\sigma=\sigma_n$ on a nonempty open set $U\subset T_+$. Note that $n\cdot k>0$ for every $k\in T_+$ (in the frame $n=e_0$, $n\cdot k=k_0>0$). Fix $k\in U$ and put $c=k^2>0$. The level set $H_c:=\{k'\in T_+:\ k'^2=c\}$ is a single Lorentz orbit containing $k$ (Lemma 2.1(1)). Since $U$ is open and $H_c$ is a smooth hypersurface through $k$, there is $k'\in H_c\cap U$ with $n\cdot k'\ne n\cdot k$: the tangent space of $H_c$ at $k$ is $k^\perp=\{\delta:\ k\cdot\delta=0\}$. If $n$ is not proportional to $k$, choose $\delta\in k^\perp$ with $n\cdot\delta\ne0$ and move along a smooth curve in $H_c$ through $k$ with derivative $\delta$ (then $n\cdot k' \ne n\cdot k$ for small parameter values); if $k$ is proportional to $n$ then $k=\sqrt c\,n$ (since $k^2=c$, $n^2=1$ and both are future), and the curve $k(s)=\sqrt c\,(\cosh(s)\,n+\sinh(s)\,e)$, with $e$ a unit spacelike vector orthogonal to $n$, lies in $H_c$ and satisfies $n\cdot k(s)=\sqrt c\,\cosh s\ne\sqrt c=n\cdot k$. In either case, for small non-zero parameter, $k'\in H_c\cap U$. Because $H_c$ is a single orbit, $\sigma(k)=\sigma(k')$; but $\sigma(k)=(-i\,n\cdot k)^\alpha$ and $\sigma(k')=(-i\,n\cdot k')^\alpha$ are distinct because $s\mapsto(-is)^\alpha=s^\alpha e^{-i\pi\alpha/2}$ is injective on $(0,\infty)$ and $n\cdot k,\,n\cdot k'>0$. Contradiction. (6) By Lemma 2.2 and homogeneity, on $T_+$ we have $f_+(\lambda^2 k^2)=\lambda^\beta f_+(k^2)$ for all $\lambda>0$, so $f_+(s)=f_+(1)s^{\beta/2}$; similarly on the other orbits. $\square$

**Remark 2.4.** Statement (5) is not a statement about the *degree* of the operator: fractional-order Fourier multipliers of the form $f(k^2)$ (e.g. branches of $(-k^2)^{\beta/2}$) are perfectly Lorentz covariant. It states that **time-directed** fractional derivatives cannot be Lorentz covariant, because they carry a preferred timelike covector $n$ in their symbol. In particular the coordinate-time Weyl derivative $D_{e_0}^\alpha$ is covariant under the little group $SO(d)$ of the chosen frame only.

---

## 3. Coordinate-time Caputo and Riemann–Liouville operators: base hyperplanes and boost defects

The Weyl/Marchaud operator of §2 is translation invariant and therefore also selects only a direction. The Caputo and Riemann–Liouville derivatives select in addition a **base hyperplane** (here $\{t=0\}$) and a time orientation; they are not translation invariant at all. This section records the exact defects.

### 3.1 Elementary identities

**Proposition 3.1.** Let $\alpha\in(0,1)$, $0\le a<b$, $f\in AC[a,b]$.
1. (RL–Caputo identity) For $t\in(a,b]$,
$$D_{a+}^\alpha f(t)={}^C D_{a+}^\alpha f(t)+\frac{f(a)}{\Gamma(1-\alpha)}(t-a)^{-\alpha}. \tag{3.1}$$
2. (Base shift) Extending $f$ to $[0,b]$ if $a>0$,
$${}^C D_{a+}^\alpha f(t)={}^C D_{0+}^\alpha f(t)-\frac{1}{\Gamma(1-\alpha)}\int_0^a(t-s)^{-\alpha}f'(s)\,ds,\qquad t>a. \tag{3.2}$$
3. (Power rule) For $\beta>0$, ${}^C D_{a+}^\alpha (t-a)^\beta=\dfrac{\Gamma(\beta+1)}{\Gamma(\beta+1-\alpha)}(t-a)^{\beta-\alpha}$ (pointwise: $(t-a)^\beta\in AC[a,b]$); for $-1<\beta<0$ the same formula holds in the Volterra ($L^1$) sense.
4. (RL null function) With $h_\alpha(t):=t^{\alpha-1}/\Gamma(\alpha)$,
$$D_{0+}^\alpha h_\alpha=0\quad\text{on }(0,\infty),\qquad
D_{a+}^\alpha h_\alpha(t)=\frac{\alpha\sin(\pi\alpha)}{\pi}\int_0^a(t-s)^{-\alpha-1}s^{\alpha-1}\,ds>0\quad (t>a>0). \tag{3.3}$$
5. (Time origin) ${}^C D_{a+}^\alpha(t-a)=(t-a)^{1-\alpha}/\Gamma(2-\alpha)$ and ${}^C D_{0+}^\alpha t=t^{1-\alpha}/\Gamma(2-\alpha)$; these differ for $a>0$.

*Proof.* (1) Write $f(t)=f(a)+\int_a^t f'(r)dr$ and insert into $I_{a+}^{1-\alpha}$:
$$I_{a+}^{1-\alpha}f(t)=\frac{f(a)}{\Gamma(2-\alpha)}(t-a)^{1-\alpha}
+\frac{1}{\Gamma(1-\alpha)}\int_a^t(t-s)^{-\alpha}\!\int_a^s f'(r)\,dr\,ds .$$
By Fubini the second term equals $\frac{1}{\Gamma(2-\alpha)}\int_a^t(t-r)^{1-\alpha}f'(r)dr$. Differentiating and using $(1-\alpha)/\Gamma(2-\alpha)=1/\Gamma(1-\alpha)$ gives (3.1). (2) is the immediate splitting $\int_a^t=\int_0^t-\int_0^a$ of the Caputo integral. (3) Substitute $s=a+ru$ in the Caputo integral and use the Beta function; for $0<\beta<1$ the same formula follows from the Volterra equivalence (or by analytic continuation in $\beta$). (4) The Beta identity $\int_0^t(t-s)^{-\alpha}s^{\alpha-1}ds=t^0 B(1-\alpha,\alpha)=\Gamma(1-\alpha)\Gamma(\alpha)$ gives $I_{0+}^{1-\alpha}h_\alpha=1$, hence $D_{0+}^\alpha h_\alpha=0$. For $a>0$,
$$I_{a+}^{1-\alpha}h_\alpha(t)=1-\frac{1}{\Gamma(1-\alpha)\Gamma(\alpha)}\int_0^a(t-s)^{-\alpha}s^{\alpha-1}ds ,$$
whose $t$-derivative is (3.3) because $\frac{1}{\Gamma(1-\alpha)\Gamma(\alpha)}=\frac{\sin(\pi\alpha)}{\pi}$ by the reflection formula, and the integrand is positive. (5) is (3) with $\beta=1$. $\square$

### 3.2 No translation invariance, no Lorentz covariance

**Corollary 3.2.** Fix $\alpha\in(0,1)$.
1. Neither $D_{a+}^\alpha$ nor ${}^C D_{a+}^\alpha$ is invariant under a nontrivial time translation $f(\cdot)\mapsto f(\cdot+h)$. Explicitly, for $h>0$, $D_{0+}^\alpha h_\alpha=0$ but $D_{h+}^\alpha h_\alpha(t)>0$ for $t>h$ by (3.3); and ${}^C D_{0+}^\alpha t=t^{1-\alpha}/\Gamma(2-\alpha)\ne (t-h)^{1-\alpha}/\Gamma(2-\alpha)={}^C D_{h+}^\alpha t$ (if one transports the base point; otherwise the translated operator has simply moved its base point).
2. (Explicit boost counterexample) Take $d=1$ and a boost with rapidity $\theta$, $\gamma_L=\cosh\theta>0$, $V=\tanh\theta$. Let $f(t,x)=t$. Then
$$\big(U_\Lambda\,{}^C D_{0+}^\alpha\,U_\Lambda^{-1}f\big)(t,x)
=\frac{\gamma_L^{\,2-\alpha}(t-Vx)^{1-\alpha}}{\Gamma(2-\alpha)},\qquad
{}^C D_{0+}^\alpha f(t,x)=\frac{t^{1-\alpha}}{\Gamma(2-\alpha)} . \tag{3.4}$$
Hence $U_\Lambda{}^CD_{0+}^\alpha U_\Lambda^{-1}\ne{}^CD_{0+}^\alpha$ for $\theta\ne0$; the same holds for $D_{0+}^\alpha$ by (3.1). Thus neither coordinate-time operator is Lorentz invariant.

*Proof.* (2) By definition $U_\Lambda^{-1}f(t',x')=f(\Lambda(t',x'))$ with $\Lambda(t',x')=(\gamma_L(t'+Vx'),\gamma_L(x'+Vt'))$. With $f(t,x)=t$ this gives $U_\Lambda^{-1}f(t',x')=\gamma_L(t'+Vx')$. Applying ${}^C D_{0+}^\alpha$ in $t'$ yields $\gamma_L\,t'^{1-\alpha}/\Gamma(2-\alpha)$ by Prop. 3.1(5). Applying $U_\Lambda$ replaces $(t',x')$ by $\Lambda^{-1}(t,x)=(\gamma_L(t-Vx),\gamma_L(x-Vt))$; so $t'=\gamma_L(t-Vx)$ and the result is $\gamma_L(\gamma_L(t-Vx))^{1-\alpha}/\Gamma(2-\alpha)=\gamma_L^{2-\alpha}(t-Vx)^{1-\alpha}/\Gamma(2-\alpha)$. $\square$

**Remark.** Corollary 3.2(1) is the precise form of the statement that Caputo/RL derivatives "remember the time origin": the base point is part of the definition. Together with Theorem 2.3 this shows that a coordinate-time fractional derivative breaks Poincaré invariance twice: boosts (direction) and time translations (base hyperplane).

### 3.3 Exact boost defect of the Caputo derivative

The natural question is whether the Caputo derivative is at least "covariant with a base term". The following identity gives the exact discrepancy.

**Proposition 3.3 (boost defect).** Let $d=1$, let $\alpha\in(0,1)$, and let $\Lambda$ be a boost of rapidity $\theta$ with $\gamma_L=\cosh\theta$, $V=\tanh\theta$; so $t=\gamma_L(t'+Vx')$, $x=\gamma_L(x'+Vt')$. Let $g\in C^1([0,\infty))$ and put
$$f(t,x):=g(t),\qquad f'(t',x'):=g\big(\gamma_L(t'+Vx')\big)=f(\Lambda(t',x')).$$
Fix $t'>0$, $x'\in\mathbb R$ and set
$$a:=\gamma_L Vx',\qquad b:=\gamma_L(t'+Vx'),$$
assume $b>0$. Then
$$\boxed{\ ({}^C D_{t'}^\alpha f')(t',x')
=\gamma_L^{\alpha}\,\big({}^C D_{t}^\alpha g\big)(b)
-\frac{\gamma_L^{\alpha}}{\Gamma(1-\alpha)}\int_0^{a}(b-s)^{-\alpha}g'(s)\,ds\ } \tag{3.5}$$
where ${}^CD_t^\alpha g(b)=\frac{1}{\Gamma(1-\alpha)}\int_0^b(b-s)^{-\alpha}g'(s)\,ds$.
For $g(t)=t$ one has explicitly
$${}^C D_{t'}^\alpha f'(t',x')=\frac{\gamma_L\,t'^{\,1-\alpha}}{\Gamma(2-\alpha)},\qquad
\text{defect}:=\frac{\gamma_L^\alpha}{\Gamma(2-\alpha)}\big[b^{1-\alpha}-(\gamma_L t')^{1-\alpha}\big]\ \ne0\ \ \text{if } Vx'\ne0. \tag{3.6}$$

*Proof.* By definition,
$$({}^CD_{t'}^\alpha f')(t',x')
=\frac{1}{\Gamma(1-\alpha)}\int_0^{t'}(t'-\sigma)^{-\alpha}\,\partial_\sigma g\big(\gamma_L(\sigma+Vx')\big)\,d\sigma .$$
Put $s=\gamma_L(\sigma+Vx')$; then $\sigma=0\mapsto s=a$, $\sigma=t'\mapsto s=b$, $t'-\sigma=(b-s)/\gamma_L$, $d\sigma=ds/\gamma_L$, and $\partial_\sigma g(\gamma_L(\sigma+Vx'))=\gamma_L g'(s)$. Hence
$$=\frac{1}{\Gamma(1-\alpha)}\int_a^b\left(\frac{b-s}{\gamma_L}\right)^{-\alpha}\gamma_L g'(s)\,\frac{ds}{\gamma_L}
=\frac{\gamma_L^\alpha}{\Gamma(1-\alpha)}\int_a^b(b-s)^{-\alpha}g'(s)\,ds .$$
Splitting $\int_a^b=\int_0^b-\int_0^a$ gives (3.5). For $g(t)=t$, $g'=1$: the left side is $\gamma_Lt'^{1-\alpha}/\Gamma(2-\alpha)$ directly; and (3.5) gives $\gamma_L^\alpha[(b^{1-\alpha}-(b-a)^{1-\alpha})/\Gamma(2-\alpha)]=\gamma_L^\alpha(\gamma_Lt')^{1-\alpha}/\Gamma(2-\alpha)=\gamma_L t'^{1-\alpha}/\Gamma(2-\alpha)$, consistent. $\square$

**Interpretation.** The boosted-frame Caputo integral (left side of (3.5)) runs over the slice $t'=\mathrm{const}$ between $t'$-times $0$ and $t'$. The pulled-back lab-frame Caputo derivative runs, at fixed $x'$, from the point where the line $x'=\mathrm{const}$ meets the pulled-back base hyperplane $\{t=0\}$, i.e. at $t'=-Vx'$ (lab time $s=0$), up to $b$. Formula (3.5) says that the two differ by the **sliver integral** over $[0,a]$ (with $a=\gamma_LVx'$): the boost moves the base hyperplane. For $Vx'\neq0$ and a nonconstant $g$, the defect is nonzero. There is no choice of base convention that removes it in every frame while keeping the operator a Caputo derivative of the form of §1.2(b); one can only transport the base hyperplane with the frame, which is exactly the assertion that a preferred foliation is part of the definition.

**Remark 3.4 (what changes if one transports the base hyperplane).** If one defines the transported operator to be the Caputo derivative based at the pulled-back hyperplane $\{t=0\}$, the defect is absent by construction; the object obtained is not the Caputo derivative of the boosted coordinates but a "tilted" directional fractional derivative attached to the original foliation. This is the precise sense in which a coordinate-time fractional law is compatible with *one* chosen slicing only.

---

## 4. Time-fractional wave and diffusion equations: dispersion, group velocity, scaling cones

Consider the equation on $\mathbb R^{1,d}$
$$D_t^\gamma u=c^2\Delta u, \qquad \gamma\in(0,2),\ c>0, \tag{4.1}$$
where $D_t^\gamma$ is the Fourier multiplier (1.2) (principal branch; for $\gamma\in(0,1)$ it is the Marchaud derivative $D_{e_0}^\gamma$, for $\gamma=1$ it is $\partial_t$, for $\gamma=2$ it is $\partial_t^2$). Its symbol is
$$\ell_\gamma(k_0,\vec k)=(-ik_0)^\gamma+c^2|\vec k|^2 . \tag{4.2}$$
We write $K=(k_0,\vec k)$ for a covector, and for plane waves $e^{-i\omega t+i\vec k\cdot\vec x}$ we identify $k_0=\omega$. The **dispersion set** is
$$\mathcal D_\gamma:=\big\{k=(\omega,\vec k)\in\mathbb C\times\mathbb C^d:\ (-i\omega)^\gamma+c^2\vec k\cdot\vec k=0,\ \ -i\omega\notin(-\infty,0]\big\}. \tag{4.3}$$

### 4.1 Dispersion relation and group velocity

**Theorem 4.1 (dispersion of the time-fractional wave equation).** Let $\gamma\in(1,2)$, $c>0$, $\vec k\in\mathbb R^d\setminus\{0\}$. Then the exponential symbol equation $\ell_\gamma(\omega,\vec k)=0$ (i.e. $e^{-i\omega t+i\vec k\cdot\vec x}$ is an exponential solution of (4.1) in the sense that the symbol of $D_t^\gamma-c^2\Delta$ vanishes at $(\omega,\vec k)$) holds if and only if
$$\omega=\omega_\sigma(\vec k):=(c|\vec k|)^{2/\gamma}\exp\!\Big(i\Big(\frac{\pi}{2}+\sigma\frac{\pi}{\gamma}\Big)\Big),\qquad \sigma\in\{+1,-1\}. \tag{4.4}$$
Moreover:
1. $\operatorname{Im}\omega_\sigma(\vec k)=(c|\vec k|)^{2/\gamma}\cos(\pi/\gamma)<0$: both modes decay in $t$.
2. $\operatorname{Re}\omega_\sigma(\vec k)=-\sigma(c|\vec k|)^{2/\gamma}\sin(\pi/\gamma)$.
3. The phase velocity magnitude and the group velocity are
$$\frac{|\operatorname{Re}\omega_\sigma(\vec k)|}{|\vec k|}=c^{2/\gamma}\sin(\pi/\gamma)\,|\vec k|^{\,2/\gamma-1},\qquad
\frac{d\,\operatorname{Re}\omega_\sigma}{d|\vec k|}=-\sigma\frac{2}{\gamma}c^{2/\gamma}\sin(\pi/\gamma)\,|\vec k|^{\,2/\gamma-1}, \tag{4.5}$$
and both tend to $+\infty$ as $|\vec k|\to\infty$ (since $2/\gamma-1>0$ for $\gamma<2$).
4. At $\gamma=2$: $\omega_\pm=\pm c|\vec k|$ (real), $|\omega|/|\vec k|=c$, group velocity $\pm c$: the light cone.

*Proof.* Insert $e^{-i\omega t+i\vec k\cdot\vec x}$: $\Delta\mapsto-|\vec k|^2$, $D_t^\gamma\mapsto(-i\omega)^\gamma$, so the equation is $(-i\omega)^\gamma=-c^2|\vec k|^2$. Write $-i\omega=re^{i\varphi}$ with $r>0$ and $\varphi\in(-\pi,\pi)$ (principal branch). Then $r^\gamma e^{i\gamma\varphi}=c^2|\vec k|^2e^{i\pi}$, so $r=(c|\vec k|)^{2/\gamma}$ and $\gamma\varphi=\pi+2\pi m$ with $m\in\mathbb Z$. Since $|\gamma\varphi|<\gamma\pi<2\pi$, the only possibilities are $\gamma\varphi=\pm\pi$, i.e. $\varphi=\pm\pi/\gamma\in(-\pi,\pi)$ (because $\gamma>1$). Then $\omega=ire^{i\varphi}=(c|\vec k|)^{2/\gamma}e^{i(\pi/2\pm\pi/\gamma)}$, which is (4.4). The remaining statements follow by elementary trigonometry: $\operatorname{Im}\omega_\sigma=(c|\vec k|)^{2/\gamma}\sin(\pi/2+\sigma\pi/\gamma)=(c|\vec k|)^{2/\gamma}\cos(\pi/\gamma)<0$ because $\pi/\gamma\in(\pi/2,\pi)$; $\operatorname{Re}\omega_\sigma=(c|\vec k|)^{2/\gamma}\cos(\pi/2+\sigma\pi/\gamma)=-\sigma(c|\vec k|)^{2/\gamma}\sin(\pi/\gamma)$; differentiating gives (4.5). At $\gamma=2$, $\pi/\gamma=\pi/2$ and $\omega_\pm=(c|\vec k|)e^{i(\pi/2\pm\pi/2)}=\pm c|\vec k|$. $\square$

**Remark 4.1a.** The sign of the group velocity is immaterial: there are two counter-propagating decaying modes with $|v_g|\sim|\vec k|^{2/\gamma-1}\to\infty$. This is the exact statement behind "the time-fractional wave equation has no finite propagation speed". The fractional order $\gamma$ is a **Lorentz-violating parameter**: the natural relativistic dispersion $\omega^2=c^2|\vec k|^2$ is attained only at $\gamma=2$.

### 4.2 The dispersion set is not Lorentz invariant for $\gamma\ne2$

**Theorem 4.2.** Let $\gamma\in(1,2)$, $c>0$, and let $\Lambda$ be a boost of rapidity $\theta\ne0$ in the $x^1$ direction. Then:
1. The dispersion set $\mathcal D_\gamma$ of (4.3) is not invariant under $\Lambda$: there are $K\in\mathcal D_\gamma$ with $\Lambda K\notin\mathcal D_\gamma$.
2. The operator $L_\gamma:=D_t^\gamma-c^2\Delta$ is not Lorentz invariant: $U_\Lambda L_\gamma U_\Lambda^{-1}\ne L_\gamma$.

*Proof.* (1) Take $\vec k=(k,0,\dots,0)$ with $k>0$ and let $K=(\omega_\sigma(k),\vec k)\in\mathcal D_\gamma$; by (4.4), $|\omega_\sigma(k)|=(ck)^{2/\gamma}$. Under the boost (with $\gamma_L=\cosh\theta$, $s_L=\sinh\theta$),
$$K':=\Lambda K=\big(\gamma_L\omega_\sigma-s_L k,\ \gamma_L k-s_L\omega_\sigma,\ 0,\dots,0\big).$$
Suppose $K'\in\mathcal D_\gamma$. Then, taking moduli in $(-i\omega')^\gamma=-c^2(k'_1)^2$,
$$|\omega'_0|^\gamma=c^2|k'_1|^2 .$$
But as $k\to+\infty$,
$$k'_0=-s_L k+O(k^{2/\gamma}),\qquad k'_1=\gamma_L k+O(k^{2/\gamma}),$$
so $|\omega'_0|^\gamma\sim|s_L|^\gamma k^\gamma$ while $c^2|k'_1|^2\sim c^2\gamma_L^2k^2$. Since $\gamma<2$, $k^\gamma/k^2\to0$; hence the two sides cannot agree for large $k$. Contradiction.
(2) The symbol of $U_\Lambda L_\gamma U_\Lambda^{-1}$ is $\ell_\gamma(\Lambda^{-1}k)$. Take the real covector $k=(k_0,0,\dots,0)$ with $k_0>0$. Then
$$\ell_\gamma(k)=(-ik_0)^\gamma=k_0^\gamma e^{-i\pi\gamma/2},\qquad
\ell_\gamma(\Lambda^{-1}k)=(k_0\cosh\theta)^\gamma e^{-i\pi\gamma/2}+c^2k_0^2\sinh^2\theta,$$
because $\Lambda^{-1}k=k_0(\cosh\theta,\sinh\theta,0,\dots,0)$. Hence
$$\ell_\gamma(\Lambda^{-1}k)-\ell_\gamma(k)=c^2\sinh^2\theta\,k_0^2+\big((\cosh\theta)^\gamma-1\big)k_0^\gamma e^{-i\pi\gamma/2},$$
which is nonzero for all sufficiently large $k_0$ when $\theta\ne0$ (the $k_0^2$ term dominates since $\gamma<2$). So the symbols, hence the operators, differ. $\square$

**Explicit numerical counterexample** ($\gamma=3/2$, $c=1$, $k=1$, $\theta=1$, $\gamma_L=\cosh1\approx1.54308$, $s_L=\sinh1\approx1.17520$): $K=(-0.866025-0.5\,i,\,1)\in\mathcal D_{3/2}$, but $\Lambda K=(-2.51155-0.77154\,i,\,2.56083+0.58760\,i)$ and
$$\big|(-ik'_0)^{3/2}+(k'_1)^2\big|=4.9378\ne0 .$$
At $\gamma=2$ the same computation gives residual $0$ identically (the light cone is Lorentz invariant). Numerics: `verify_02_dispersion.py`, `verify_02_output.txt`.

**Direct operator-level counterexample (real frequency).** With $\gamma=3/2$, $c=1$, $\theta=1$ and real $k=(1,0)$:
$\ell_\gamma(k)=e^{-i3\pi/4}\approx-0.70711-0.70711i$, while
$\ell_\gamma(\Lambda^{-1}k)=(-i\cosh1)^{3/2}+\sinh^2 1\approx0.0256-1.35550\,i\ne\ell_\gamma(k)$; so the symbol, and hence the operator, is not invariant.

### 4.3 Exact scaling symmetry and absence of a causal cone

**Theorem 4.3 (scaling).** Let $\gamma\in(0,2)$, $c>0$, $u\in\mathcal S(\mathbb R^{1,d})$ solve (4.1). Then for every $\lambda>0$ the function
$$u_\lambda(t,x):=u(\lambda^2t,\lambda^\gamma x) \tag{4.6}$$
solves (4.1). Equivalently, $D_t^\gamma$ is homogeneous of degree $\gamma$ under $t\mapsto\lambda^2t$ and $\Delta$ is homogeneous of degree $\gamma$ under $x\mapsto\lambda^\gamma x$.

Consequences:
1. The exact space-time similarity of the equation is $t\sim\lambda^2$, $|x|\sim\lambda^\gamma$, i.e. $|x|\sim t^{\gamma/2}$. For $\gamma=2$ this is $|x|\sim t$ (the light cone, and (4.6) is a Lorentz dilation). For $\gamma\ne2$ it is not a Lorentz cone.
2. The characteristic speed is $|x|/t\sim t^{\gamma/2-1}$: it tends to $+\infty$ as $t\downarrow0$ and to $0$ as $t\to\infty$ for $\gamma<2$. For $0<\gamma<1$ the equation is subdiffusive ($|x|\sim t^{\gamma/2}$, $\gamma/2<1/2$); for $1<\gamma<2$ it is "sub-ballistic but superluminal at short times".
3. Among $\gamma\in(0,2)$, equation (4.1) is Lorentz invariant only for $\gamma=2$.

*Proof.* In Fourier: if $u_\lambda(t,x)=u(\lambda^2t,\lambda^\gamma x)$, then
$\widehat{u_\lambda}(k)=\lambda^{-2-\gamma d}\widehat u(k_0/\lambda^2,\vec k/\lambda^\gamma)$. Hence
$$\widehat{D_t^\gamma u_\lambda}(k)=(-ik_0)^\gamma\widehat{u_\lambda}(k)
=\lambda^{-2-\gamma d}(-ik_0)^\gamma\widehat u(k_0/\lambda^2,\vec k/\lambda^\gamma)
=\lambda^{2\gamma}\,\widehat{(D_t^\gamma u)_\lambda}(k),$$
where we used $(-i\lambda^2\sigma)^\gamma=\lambda^{2\gamma}(-i\sigma)^\gamma$. Similarly $\widehat{\Delta u_\lambda}(k)=-|\vec k|^2\lambda^{-2-\gamma d}\widehat u(k_0/\lambda^2,\vec k/\lambda^\gamma)=\lambda^{2\gamma}\widehat{(\Delta u)_\lambda}(k)$ because $\lambda^{2\gamma}|\vec k/\lambda^\gamma|^2=|\vec k|^2$. Both terms therefore carry the same factor $\lambda^{2\gamma}$, so (4.1) is preserved. Statement 3 follows from the same real-frequency computation as in the proof of Theorem 4.2(2): for $k=(k_0,0,\dots,0)$, $k_0>0$, one has $\ell_\gamma(\Lambda^{-1}k)-\ell_\gamma(k)=c^2\sinh^2\theta\,k_0^2+((\cosh\theta)^\gamma-1)k_0^\gamma e^{-i\pi\gamma/2}$, nonzero for large $k_0$ when $\theta\ne0$ and $\gamma\in(0,2)$; at $\gamma=2$, $D_t^2=\partial_t^2$ and the equation is the Poincaré-invariant wave equation. $\square$

**Remark 4.3a.** The scaling (4.6) is an exact symmetry for all $\gamma>0$; it replaces the Lorentz dilation $(t,x)\mapsto(\lambda t,\lambda x)$ (obtained at $\gamma=2$). A fractional order is therefore not a "small deformation" of Lorentz symmetry: it changes the relative scaling of time and space from weight ratio $1:1$ to $2:\gamma$.

### 4.4 The causal Caputo problem: Mittag–Leffler modes, subordination, positivity and infinite speed

We now treat the causal initial-value problem (Caputo derivative on the half-line, $0<\gamma<1$).

**Theorem 4.4.** Let $d\ge1$, $\gamma\in(0,1)$, $c>0$, $u_0\in\mathcal S(\mathbb R^d)$, and let $p_t^{(\gamma)}$ denote the density of the inverse $\gamma$-stable subordinator (survey [S], §2): for each $t>0$, $p_t^{(\gamma)}(\tau)\ge0$, $\int_0^\infty p_t^{(\gamma)}(\tau)\,d\tau=1$, and
$$\int_0^\infty e^{-st}p_t^{(\gamma)}(\tau)\,dt=s^{\gamma-1}e^{-\tau s^\gamma},\qquad \operatorname{Re}s>0. \tag{4.7}$$
Consider the Caputo initial-value problem
$${}^C D_{0+}^\gamma u=c^2\Delta u\quad (t>0),\qquad u(0,\cdot)=u_0. \tag{4.8}$$
Then:
1. **(Unique mild solution.)** There is a unique $u\in C([0,\infty);L^2(\mathbb R^d))$ such that for a.e. $k\in\mathbb R^d$ and all $t\ge0$,
$$\widehat u(t,k)=\widehat u_0(k)-\frac{c^2|k|^2}{\Gamma(\gamma)}\int_0^t(t-s)^{\gamma-1}\widehat u(s,k)\,ds \qquad(\text{scalar Volterra form}), \tag{4.9a}$$
equivalently (for $t>0$) ${}^CD_{0+}^\gamma u=c^2\Delta u$ in the mild sense; it is given by
$$\widehat u(t,k)=E_\gamma\!\big(-c^2|k|^2t^\gamma\big)\widehat u_0(k). \tag{4.9}$$
2. **(Subordination representation.)** For $t>0$,
$$u(t,x)=\int_0^\infty p_t^{(\gamma)}(\tau)\,(4\pi c^2\tau)^{-d/2}\int_{\mathbb R^d}e^{-|x-y|^2/(4c^2\tau)}u_0(y)\,dy\,d\tau . \tag{4.10}$$
3. **(Positivity and infinite propagation speed.)** If $u_0\ge0$ and $u_0\not\equiv0$, then $u(t,x)>0$ for every $t>0$, $x\in\mathbb R^d$. In particular, if $u_0$ is compactly supported, nonnegative and nonzero, then $\operatorname{supp}u(t,\cdot)=\mathbb R^d$ for every $t>0$.
4. **(Self-similarity.)** For $u_0=\delta$ (or in general for the kernel), $u(t,x)=t^{-\gamma d/2}\Phi_\gamma(x/t^{\gamma/2})$, where
$$\Phi_\gamma(z)=\frac{1}{(2\pi)^d}\frac{1}{2\pi i}\int_{\mathrm{Br}}e^{\sigma}d\sigma\int_{\mathbb R^d}e^{-i\kappa\cdot z}\frac{\sigma^{\gamma-1}}{\sigma^\gamma+c^2|\kappa|^2}\,d\kappa ,$$
with the Bromwich contour $\operatorname{Re}\sigma=a>0$.

*Proof.*
(1) *Existence.* For fixed $k$ set $v(t):=E_\gamma(-c^2|k|^2t^\gamma)$. The Mittag–Leffler series gives ${}^CD_{0+}^\gamma v=-c^2|k|^2v$ (term-by-term: ${}^CD^\gamma[t^{\gamma n}/\Gamma(\gamma n+1)]=t^{\gamma(n-1)}/\Gamma(\gamma(n-1)+1)$) and $v(0)=1$; by the Volterra equivalence ${}^CD^\gamma v=-\lambda v\iff v=1-\lambda I^\gamma v$ (for continuous $v$), $v$ satisfies (4.9a) with $\lambda=c^2|k|^2$. Since $E_\gamma(-x)\in(0,1]$ for $x\ge0$, the function $u(t):=\mathcal F^{-1}[E_\gamma(-c^2|k|^2t^\gamma)\widehat u_0]$ is in $L^2$ for every $t$ and continuous in $L^2$ including $t=0$ (dominated convergence); its Fourier transform satisfies (4.9a) for a.e. $k$. 

*Uniqueness.* If $u,v\in C([0,T];L^2)$ both satisfy (4.9a), $w=u-v$ satisfies $\widehat w(t,k)=-\frac{c^2|k|^2}{\Gamma(\gamma)}\int_0^t(t-s)^{\gamma-1}\widehat w(s,k)\,ds$. Let $M(T,k):=\sup_{0\le t\le T}|\widehat w(t,k)|<\infty$. Iterating $n$ times,
$$|\widehat w(t,k)|\le\frac{(c^2|k|^2T^\gamma)^n}{\Gamma(n\gamma+1)}\,M(T,k)\longrightarrow0\qquad(n\to\infty),$$
because $\Gamma(n\gamma+1)$ grows faster than any exponential. Hence $\widehat w(t,k)=0$ for a.e. $k$ and all $t$, and Plancherel gives $w=0$. (The Fourier transform is defined pointwise because $u\in C([0,T];L^2)$.)

(2) In Fourier–Laplace, (4.9) gives $\int_0^\infty e^{-st}\widehat u(t,k)dt=\widehat u_0(k)s^{\gamma-1}/(s^\gamma+c^2|k|^2)$. On the other hand, using (4.7) and the Fourier transform $e^{-\tau c^2|k|^2}$ of the Gaussian $(4\pi c^2\tau)^{-d/2}e^{-|x|^2/(4c^2\tau)}$,
$$\int_0^\infty e^{-st}\widehat{u_{\rm sub}}(t,k)\,dt
=s^{\gamma-1}\widehat u_0(k)\int_0^\infty e^{-\tau s^\gamma}e^{-\tau c^2|k|^2}d\tau
=\widehat u_0(k)\frac{s^{\gamma-1}}{s^\gamma+c^2|k|^2}.$$
By uniqueness of the Laplace transform (both sides are continuous in $t$, exponentially bounded), $u=u_{\rm sub}$.

(3) Since $u_0\ge0$, $u_0\not\equiv0$, the Gaussian convolution is strictly positive for every $\tau>0$ and $x$: $(4\pi c^2\tau)^{-d/2}\int e^{-|x-y|^2/(4c^2\tau)}u_0(y)dy>0$ because the Gaussian is strictly positive and $u_0$ has positive mass on a set of positive measure. Integrating against $p_t^{(\gamma)}(\tau)\ge0$ (not identically zero) gives $u(t,x)>0$. The support statement follows.

(4) With $u_0=\delta$, (4.9) gives $\widehat u(s,k)=s^{\gamma-1}/(s^\gamma+c^2|k|^2)$. For every $\mu>0$,
$$\widehat u(\mu s,\mu^{\gamma/2}k)=\mu^{-1}\widehat u(s,k). \tag{4.11}$$
Insert the inverse Laplace–Fourier representation and substitute $(s,k)=(\mu\sigma,\mu^{\gamma/2}\kappa)$ with $\mu=t^{-1}$; then $\widehat u(\mu s,\mu^{\gamma/2}k)\,ds\,dk=\mu^{-1}\widehat u(s,k)\,\mu\,\mu^{\gamma d/2}d\sigma d\kappa=t^{-\gamma d/2}\widehat u(\sigma,\kappa)d\sigma d\kappa$, and the exponent becomes $e^{\sigma}e^{-i\kappa\cdot x/t^{\gamma/2}}$. This gives $u(t,x)=t^{-\gamma d/2}\Phi_\gamma(x/t^{\gamma/2})$. $\square$

**Remark 4.4a.** For $0<\gamma<1$ the fundamental solution is thus a probability density for all $t>0$ with **full support**: a compactly supported datum spreads to all of $\mathbb R^d$ instantly. This is the exact opposite of the relativistic wave equation ($\gamma=2$), where $\operatorname{supp}u(t,\cdot)$ is contained in the light-cone thickening of $\operatorname{supp}u_0$ (finite propagation speed $c$). In particular the time-fractional diffusion equation (4.8) cannot describe a relativistic causal propagation, independently of its preferred frame.

**Remark 4.4b (Klein–Gordon type mass term).** Replacing (4.1) by
$D_t^\gamma u+\omega_c^2u=c^2\Delta u$ ($\omega_c=mc^2/\hbar$) changes the dispersion equation to $(-i\omega)^\gamma=-(c^2|\vec k|^2+\omega_c^2)$, with roots
$\omega_\sigma(\vec k)=(c^2|\vec k|^2+\omega_c^2)^{1/\gamma}e^{i(\pi/2+\sigma\pi/\gamma)}$; the phase velocity grows like $|\vec k|^{2/\gamma-1}\to\infty$ and the dispersion set is still non-invariant under boosts for $\gamma\ne2$. At $\gamma=2$ it is the Lorentz-invariant Klein–Gordon dispersion $\omega^2=c^2|\vec k|^2+\omega_c^2$. Adding a mass term therefore does not restore Lorentz covariance (numerical check in `verify_02_output.txt`, item (5)).

**Proposition 4.5 (no conservation; dissipative character).**
1. If $0<\gamma<1$ and $u$ solves (4.8) with $u_0\in\mathcal S$, then (4.9) and $0<E_\gamma(-x)\le1$ give $\|u(t)\|_{L^2}\le\|u_0\|_{L^2}$ for all $t\ge0$, with strict inequality for $t>0$ and $u_0\ne0$ (Plancherel).
2. Let $\gamma\in(1,2)$, $\vec k\in\mathbb R^d\setminus\{0\}$, $\sigma=\pm1$, and $u(t,x)=e^{-i\omega_\sigma t+i\vec k\cdot\vec x}$ the exponential solution of Theorem 4.1. Then
$$e(t):=|u_t|^2+c^2|\nabla u|^2=\big(|\omega_\sigma|^2+c^2|\vec k|^2\big)e^{2t\operatorname{Im}\omega_\sigma},\qquad \dot e(t)=2\operatorname{Im}\omega_\sigma\,e(t)<0 .$$
Thus the quadratic density $e$ is not conserved; it decays exponentially. At $\gamma=2$, $\operatorname{Im}\omega_\sigma=0$ and $e$ is constant.
3. For every $\gamma\in(0,2)\setminus\{2\}$ the symbol $\ell_\gamma(k)=(-ik_0)^\gamma+c^2|\vec k|^2$ is non-real for real $k$ with $k_0\ne0$: $(-ik_0)^\gamma=|k_0|^\gamma e^{-i\pi\gamma\operatorname{sgn}(k_0)/2}$. Hence $L_\gamma=D_t^\gamma-c^2\Delta$ is not self-adjoint on $L^2(\mathbb R^{1,d})$ and cannot be the Euler–Lagrange (linearised) operator of a real local action. At $\gamma=2$ it is the self-adjoint wave operator and $\frac12\int(|u_t|^2+c^2|\nabla u|^2)\,dx$ is conserved.

*Proof.* (1) By (4.9), $|\widehat u(t,k)|=|E_\gamma(-c^2|k|^2t^\gamma)|\,|\widehat u_0(k)|\le|\widehat u_0(k)|$; apply Plancherel. (2) For $u=e^{-i\omega_\sigma t+i\vec k\cdot\vec x}$ one has $u_t=-i\omega_\sigma u$, $\nabla u=i\vec k\,u$ and $|u|^2=e^{2t\operatorname{Im}\omega_\sigma}$; insert. (3) The symbol is the Fourier multiplier of $L_\gamma$; self-adjointness of $L_\gamma$ would force the symbol to be real and even, which it is not (for $k_0\ne0$, $(-ik_0)^\gamma$ is not real when $\gamma\in(0,2)\setminus\{2\}$). $\square$

---

## 5. Fractional clocks: proper time, time dilation, acceleration

Let $x:I\to\mathbb R^{1,d}$ be a $C^2$, future-directed timelike worldline, $\dot x^2>0$, $\dot x^0>0$, and let $c=1$ in this section. **Proper time** $\tau$ is defined by $d\tau=\sqrt{\dot x^2}\,ds$ for any parameter $s$; in the proper-time parametrisation $u=\dot x$ satisfies $u^2=1$. Along a worldline parametrised also by a laboratory time $t=x^0$, one has $dt/d\tau=\gamma_L=1/\sqrt{1-|v|^2}>0$, so $\tau=\tau(t)$ with $\tau'(t)=1/\gamma_L(t)$. (No preferred frame is involved in the definition of $\tau$; the laboratory time is just one coordinate choice.)

### 5.1 Inertial clocks and the effective rate exponent

**Proposition 5.1 (inertial-clock scaling).** Let $\alpha\in(0,1)$, $\gamma_L>0$, $f\in C^1([0,\infty))$. Then for $t\ge0$
$$\big({}^C D_{0+,\tau}^\alpha\,[f(\gamma_L\tau)]\big)\Big|_{\tau=t/\gamma_L}
=\gamma_L^{\alpha}\,\big({}^C D_{0+,t}^\alpha f\big)(t)\qquad\text{equivalently}\qquad
{}^C D_{0+,\tau}^\alpha\,[f(\gamma_L\tau)]=\gamma_L^\alpha({}^CD_{0+,t}^\alpha f)(\gamma_L\tau). \tag{5.1}$$

*Proof.* By definition of the Caputo derivative,
$${}^CD_{0+,\tau}^\alpha f(\gamma_L\tau)=\frac{1}{\Gamma(1-\alpha)}\int_0^\tau(\tau-\sigma)^{-\alpha}\gamma_L f'(\gamma_L\sigma)\,d\sigma .$$
Substitute $s=\gamma_L\sigma$: $d\sigma=ds/\gamma_L$, $\tau-\sigma=(\gamma_L\tau-s)/\gamma_L$; hence the right side equals $\gamma_L^\alpha\frac{1}{\Gamma(1-\alpha)}\int_0^{\gamma_L\tau}(\gamma_L\tau-s)^{-\alpha}f'(s)ds=\gamma_L^\alpha({}^CD_{0+,t}^\alpha f)(\gamma_L\tau)$. $\square$

**Corollary 5.1a (rate exponent).** Let $\alpha\in(0,1)$, $\kappa>0$, $y_0\in\mathbb R$. The unique solution of the proper-time Caputo relaxation problem
$${}^CD_{0+,\tau}^\alpha y=-\kappa y,\qquad y(0)=y_0 \tag{5.2}$$
is $y(\tau)=y_0E_\alpha(-\kappa\tau^\alpha)$. For a clock in uniform motion, $\tau=t/\gamma_L$, and
$$y(t)=y_0E_\alpha\!\Big(-\kappa\gamma_L^{-\alpha}t^\alpha\Big); \tag{5.3}$$
this is the solution of the **laboratory-time** Caputo problem
$${}^CD_{0+,t}^\alpha y=-\kappa_{\mathrm{eff}}(\gamma_L)\,y,\qquad
\kappa_{\mathrm{eff}}(\gamma_L)=\kappa\,\gamma_L^{-\alpha}. \tag{5.4}$$
Hence $\dfrac{d\log\kappa_{\mathrm{eff}}}{d\log\gamma_L}=-\alpha$: the rate coefficient in a lab-time fractional equation scales with the anomalous exponent $-\alpha$, to be compared with the ordinary ($\alpha=1$) case $\kappa_{\mathrm{eff}}=\kappa\gamma_L^{-1}$.

*Proof.* The Mittag–Leffler series gives term by term
${}^CD_{0+,\tau}^\alpha\big[\tau^{\alpha k}/\Gamma(\alpha k+1)\big]=\tau^{\alpha(k-1)}/\Gamma(\alpha(k-1)+1)$ for $k\ge1$ and $0$ for $k=0$; summing gives ${}^CD^\alpha E_\alpha(-\kappa\tau^\alpha)=-\kappa E_\alpha(-\kappa\tau^\alpha)$, and $E_\alpha(0)=1$. Uniqueness follows from the Volterra form $y=y_0-\kappa I^\alpha y$ by the iteration of Theorem 4.4(1) (with $L^2$ replaced by $\mathbb R$). The scaling (5.1) applied to $f(t)=E_\alpha(-\kappa\gamma_L^{-\alpha}t^\alpha)$ gives ${}^CD_\tau^\alpha y=\gamma_L^\alpha(-\kappa\gamma_L^{-\alpha}y)=-\kappa y$; hence (5.3)–(5.4). $\square$

**Corollary 5.1b (a limit of the rotation).** Equation (5.4) also shows what *would* be required to obtain the classical time dilation: a law written directly in laboratory time with a rate coefficient $\kappa$ cannot be the inertial-clock version of a proper-time law unless one allows a $\gamma_L^{-1}$-dependent coefficient. For $\alpha\ne1$ the two prescriptions $\kappa\gamma_L^{-1}$ and $\kappa\gamma_L^{-\alpha}$ disagree for every $\gamma_L\ne1$.

### 5.2 Accelerated clocks: the warped memory kernel and its rigidity

**Theorem 5.2 (warped-kernel identity).** Let $\tau:[0,T]\to[0,\infty)$ be $C^1$ with $\tau(0)=0$, $\tau'(t)>0$ (proper time along an accelerated worldline as a function of laboratory time), let $\alpha\in(0,1)$ and $Y\in C^1$. Put $y(t):=Y(\tau(t))$. Then for $t\in(0,T]$,
$$\big({}^CD_{0+,\tau}^\alpha Y\big)(\tau(t))
=\frac{1}{\Gamma(1-\alpha)}\int_0^t\big(\tau(t)-\tau(s)\big)^{-\alpha}y'(s)\,ds . \tag{5.5}$$

*Proof.* In ${}^CD_{0+,\tau}^\alpha Y(\tau(t))=\frac{1}{\Gamma(1-\alpha)}\int_0^{\tau(t)}(\tau(t)-u)^{-\alpha}Y'(u)\,du$, substitute $u=\tau(s)$ (legitimate since $\tau$ is strictly increasing and $C^1$): $du=\tau'(s)ds$, and $Y'(\tau(s))\tau'(s)=y'(s)$. $\square$

**Corollary 5.2a (rigidity).** Fix $t>0$. Suppose that for every $y\in C^1$ one has
$({}^CD_{0+,\tau}^\alpha Y)(\tau(t))=\lambda\,({}^CD_{0+,t}^\alpha y)(t)$ with a constant $\lambda>0$ independent of $y$. Then $(\tau(t)-\tau(s))^{-\alpha}=\lambda(t-s)^{-\alpha}$ for all $s\in(0,t)$, hence
$$\tau(t)-\tau(s)=\lambda^{-1/\alpha}(t-s)\qquad(s<t), \tag{5.6}$$
so $\tau$ is affine: $dt/d\tau=\gamma_L$ is constant and hence the **speed** $|v|=|d\vec x/dt|$ is constant. Note that this does **not** force rectilinear (inertial) motion: in $d\ge2$ uniform circular motion has affine proper time and an accelerated worldline; only when $d=1$ (or if rectilinear motion is assumed) does affine $\tau$ give constant velocity. More generally, if $(\tau(t)-\tau(s))^{-\alpha}=C(t-s)^{-\beta}$ for all $s<t$, then $\beta=\alpha$ (compare the limits $s\uparrow t$) and again $\tau$ is affine (constant speed).

*Proof.* In (5.5) the right-hand side is a continuous linear functional of $y'\in C^0[0,t]$ (and every $g\in C^0[0,t]$ is $y'$ for some $y\in C^1$). Equality of the two functionals for all $g$ gives equality of their kernels (they are continuous for $s<t$), i.e. (5.6). $\square$

**Example 5.2b (hyperbolic motion).** Uniformly accelerated motion has $t(\tau)=\sinh(a\tau)/a$, i.e. $\tau(t)=\operatorname{arcsinh}(at)/a$ ($a>0$, $c=1$). Then the ratio
$$R(t,s):=\Big(\frac{\tau(t)-\tau(s)}{t-s}\Big)^{-\alpha}$$
is not constant in $s$: for $t=2$, $a=0.9$, $\alpha=0.7$ one finds $R(2,s)=1.2228,\,1.3135,\,1.4270,\,1.5443$ at $s=0,\,0.5,\,1,\,1.5$, while $\lim_{s\uparrow t}R(t,s)=(\tau'(t))^{-\alpha}=\gamma_L(t)^\alpha=1.6580$. Hence the proper-time memory kernel along a uniformly accelerated worldline is not a fixed-order laboratory-time Caputo kernel. Numerics: `verify_03_caputo_clocks.py`, `verify_03_output.txt`.

**Remark 5.2c.** The local ($s\uparrow t$) behaviour $(\tau(t)-\tau(s))^{-\alpha}\sim \gamma_L(t)^\alpha(t-s)^{-\alpha}$ shows that a laboratory-time fit to an accelerated fractional clock would see an *effective prefactor* $\gamma_L(t)^\alpha$, which for a fixed-rate model mimics a time-dependent decay rate. This is a concrete mechanism for misidentifying the fractional order from accelerated-clock data.

### 5.3 Proper-time laws are Poincaré covariant

**Proposition 5.3.** Proper time is Poincaré invariant: if $x(\tau)$ is a future timelike worldline and $(\Lambda,a)\in P_+^\uparrow$, then $\tilde x(\tau):=\Lambda x(\tau)+a$ is a future timelike worldline with the same proper time parameter $\tau$. Consequently every equation written intrinsically in $\tau$ (with Poincaré-covariant objects) is Poincaré covariant: $(\Lambda,a)$ maps solutions to solutions. In particular the scalar proper-time relaxation law (5.2) is Poincaré covariant, and its solution $y(\tau)=y_0E_\alpha(-\kappa\tau^\alpha)$ is a function of the scalar $\tau$ alone.

*Proof.* $d\tilde x(\tau)^2=\Lambda dx(\tau)\cdot\Lambda dx(\tau)=dx(\tau)^2$, so $\tilde\tau=\int\sqrt{d\tilde x^2}=\tau$; the orientation is preserved since $\Lambda$ is orthochronous. The rest is immediate. $\square$

**Contrast with coordinate time.** A coordinate-time operator requires a choice of time function (a unit timelike covector field, here $dt$). By Theorem 2.3 its invariance group is at most the stabiliser of that direction ($SO(d)$), and by Corollary 3.2 a Caputo/RL choice of base hyperplane destroys even time-translation invariance. So the coordinate-time fractional law is compatible with one chosen slicing only, whereas the proper-time law is automatically relativistic.

---

## 6. Identifiability and non-identifiability of the fractional order

Throughout this section $0<\alpha<1$ unless stated otherwise, $\kappa>0$, and $\gamma_L>0$.

### 6.1 Theorem

**Theorem 6.1 (identifiability map).**
1. **(Free motion is blind to $\alpha$.)** For every $\alpha\in(0,1]$ and $T>0$, the unique solution of the Caputo problem
$${}^CD_{0+}^\alpha p=0\ \ \text{on }(0,T],\qquad p(0)=p_0,$$
is $p\equiv p_0$. Likewise $D_n^\alpha(\text{constant})=0$ for every $n$ and $\alpha$. Hence data consisting only of inertial (constant-momentum) motion contain no information about $\alpha$.
2. **(One inertial clock cannot distinguish proper-time from coordinate-time laws.)** For fixed $\gamma_L$, the proper-time law ${}^CD_\tau^\alpha y=-\kappa y$ and the coordinate-time law ${}^CD_t^\alpha y=-\kappa\gamma_L^{-\alpha}y$ have the same solution $y(t)=y_0E_\alpha(-\kappa\gamma_L^{-\alpha}t^\alpha)$. Thus a single clock at one speed cannot tell whether the fractional derivative was taken in proper time or in laboratory time.
3. **(Half-life time dilation is blind to $\alpha$.)** Let $T_{1/2}(\gamma_L)$ be the unique positive solution of $E_\alpha(-\kappa\gamma_L^{-\alpha}T^\alpha)=\tfrac12$. Then
$$T_{1/2}(\gamma_L)=\gamma_L\,T_{1/2}(1)\qquad\text{for every }\alpha\in(0,1]\text{ and every }\kappa>0. \tag{6.1}$$
Thus the half-life time-dilation factor is exactly $\gamma_L$, identically as for ordinary exponential decay: measuring half-lives at several velocities cannot identify $\alpha$.
4. **(Pollard mixture: a decay curve does not single out a fractional order.)** For $x\ge0$,
$$E_\alpha(-x^\alpha)=\int_0^\infty e^{-rx}K_\alpha(r)\,dr,\qquad\text{equivalently}\qquad E_\alpha(-x)=\int_0^\infty e^{-r\,x^{1/\alpha}}K_\alpha(r)\,dr,$$
$$K_\alpha(r)=\frac{1}{\pi}\frac{r^{\alpha-1}\sin(\pi\alpha)}{r^{2\alpha}+2r^\alpha\cos(\pi\alpha)+1}\ \ge0,\qquad \int_0^\infty K_\alpha(r)\,dr=1. \tag{6.2}$$
Consequently
$$E_\alpha(-\kappa t^\alpha)=\int_0^\infty e^{-\rho t}\,K_{\alpha,\kappa}(\rho)\,d\rho,\qquad
K_{\alpha,\kappa}(\rho)=\kappa^{-1/\alpha}K_\alpha\big(\rho\kappa^{-1/\alpha}\big)\ge0,\quad \int_0^\infty K_{\alpha,\kappa}(\rho)\,d\rho=1 . \tag{6.3}$$
So a fractional relaxation curve is *exactly* a probability mixture of ordinary exponential decays; without extra structural assumptions (e.g. finiteness of the number of modes), the curve alone does not distinguish order $\alpha$ from a continuum of ordinary ($\alpha=1$) relaxation modes. A finite exponential sum $\sum_j c_je^{-\rho_jt}$ with $\rho_j>0$ cannot equal $E_\alpha(-\kappa t^\alpha)$: it decays like $e^{-(\min_j\rho_j)t}$, faster than the power tail (6.4) (terms with $\rho_j\le0$ are excluded by boundedness).
5. **(The tail identifies $\alpha$.)** As $t\to\infty$,
$$E_\alpha(-\kappa t^\alpha)=\frac{1}{\kappa\,\Gamma(1-\alpha)}\,\frac{1}{t^\alpha}\big(1+o(1)\big). \tag{6.4}$$
Hence the power-law exponent of the decay equals $\alpha$ and the amplitude equals $1/(\kappa\Gamma(1-\alpha))$; the pair $(\alpha,\kappa)$ is identifiable from the large-time tail.

*Proof.*
(1) For $p\in AC[0,T]$, applying $I_{0+}^\alpha$ to ${}^CD_{0+}^\alpha p=I_{0+}^{1-\alpha}p'$ and using the semigroup gives $I_{0+}^\alpha{}^CD_{0+}^\alpha p=I_{0+}^1p'=p-p_0$. Hence ${}^CD_{0+}^\alpha p=0$ implies $p=p_0$ (and $p\equiv p_0$ solves). Constants are annihilated by the Marchaud integral (1.1) since $f(x-sv)-f(x)=0$.

(2) Is Corollary 5.1a: substitute $t=\gamma_L\tau$ in $y(\tau)=y_0E_\alpha(-\kappa\tau^\alpha)$.

(3) Since $E_\alpha(-x)$ is strictly decreasing in $x\ge0$ with $E_\alpha(0)=1$ and $\lim_{x\to\infty}E_\alpha(-x)=0$, the equation $E_\alpha(-\kappa\gamma_L^{-\alpha}T^\alpha)=\frac12$ has a unique positive solution. But
$$E_\alpha(-\kappa\gamma_L^{-\alpha}T^\alpha)=E_\alpha\!\big(-\kappa(T/\gamma_L)^\alpha\big),$$
so $T/\gamma_L$ solves the defining equation at $\gamma_L=1$, i.e. $T/\gamma_L=T_{1/2}(1)$.

(4) The formula is Pollard's representation [Pollard 1948; Gorenflo–Mainardi 2008] (also recorded in [S, §2]); positivity follows from
$r^{2\alpha}+2r^\alpha\cos(\pi\alpha)+1=(r^\alpha+\cos\pi\alpha)^2+\sin^2(\pi\alpha)>0$ and $\sin(\pi\alpha)>0$, $r^{\alpha-1}>0$, and the normalisation from $E_\alpha(0)=1$ (monotone convergence). For (6.3) use the first form of (6.2) with $x=\kappa^{1/\alpha}t$ (so $x^\alpha=\kappa t^\alpha$) and then $\rho=r\kappa^{1/\alpha}$. The statement about finite exponential sums follows from (6.4): a finite sum $\sum c_j e^{-\rho_j t}$ ($\rho_j>0$) decays like $e^{-\min\rho_j\,t}$, faster than any power.

(5) Using the second form of (6.2) and the substitution $v=x^{1/\alpha}r$ (so $r=x^{-1/\alpha}v$, $dr=x^{-1/\alpha}dv$),
$$x\,E_\alpha(-x)=\int_0^\infty e^{-v}\,x\,K_\alpha(x^{-1/\alpha}v)\,x^{-1/\alpha}\,dv
=\int_0^\infty e^{-v}\,x^{1-1/\alpha}K_\alpha(x^{-1/\alpha}v)\,dv
\longrightarrow\int_0^\infty e^{-v}\frac{v^{\alpha-1}\sin(\pi\alpha)}{\pi}\,dv=\frac{\Gamma(\alpha)\sin(\pi\alpha)}{\pi}=\frac{1}{\Gamma(1-\alpha)},$$
using $x^{1-1/\alpha}K_\alpha(x^{-1/\alpha}v)\to v^{\alpha-1}\sin(\pi\alpha)/\pi$ pointwise (as $K_\alpha(u)\sim u^{\alpha-1}\sin(\pi\alpha)/\pi$ for $u\downarrow0$) and domination: for $x\ge1$ one has $(x^{-1/\alpha}v)^{2\alpha}+2(x^{-1/\alpha}v)^\alpha\cos(\pi\alpha)+1\ge\sin^2(\pi\alpha)$, hence $x^{1-1/\alpha}K_\alpha(x^{-1/\alpha}v)\le v^{\alpha-1}/(\pi\sin(\pi\alpha))$, which is integrable against $e^{-v}$ near $v=0$ because $\alpha-1>-1$. Replacing $x$ by $\kappa t^\alpha$ gives $\kappa t^\alpha E_\alpha(-\kappa t^\alpha)\to1/\Gamma(1-\alpha)$, which is (6.4). $\square$

### 6.2 Remarks on further degeneracies and on what is identifiable

**(a) Rate-versus-$\gamma_L$ versus shape.** By Corollary 5.1a the effective coefficient in a lab-time Caputo equation scales as $\kappa_{\mathrm{eff}}(\gamma_L)=\kappa\gamma_L^{-\alpha}$. If one insists on fitting a single exponential $y(t)=e^{-\kappa\gamma_L^{-\delta}t}$ (an ordinary decay with a "Lorentz-violating dilation exponent" $\delta$), then matching the $\gamma_L$-dependence of the coefficient requires $\delta=\alpha$, but the line shape is still different (exponential versus Mittag–Leffler). Conversely the half-life of the proper-time fractional model scales as $\gamma_L$ (Theorem 6.1(3)), exactly as for the ordinary exponential model. Thus different observables carry different information: the *half-life scaling* is universal, the *line shape/tail* identifies $\alpha$, and the *rate coefficient* scaling $\gamma_L^{-\alpha}$ is the signature that separates a proper-time fractional law from a laboratory-time one with an intrinsic $\kappa$.

**(b) The initial singularity is a signature, not a parameter.** For $0<\alpha<1$, $y'(t)\sim -y_0\kappa t^{\alpha-1}/\Gamma(\alpha)$ as $t\downarrow0^+$ is unbounded for every $\gamma_L$; the short-time behaviour therefore also carries $\alpha$ (and is visible even at a single clock). The statement "one clock cannot identify $\alpha$" in Theorem 6.1(2) concerns the *parameter $\kappa$ and the choice proper-time/coordinate-time*, not the order $\alpha$; what is identical is the trajectory as a function of $t$ after rescaling $\kappa$.

**(c) The Caputo/RL ambiguity.** By Proposition 3.1(1), an RL solution and a Caputo solution with the same right-hand side differ by the singular term $f(0)(t-a)^{-\alpha}/\Gamma(1-\alpha)$. The identity of the initial data (ordinary value $f(a)$ for Caputo versus the fractional integral $I^{1-\alpha}f(a+)$ for RL) is therefore part of the model and must be fixed independently: the two operators are not interchangeable descriptions of the same law.

**(d) What is identifiable in principle.** From a single decay curve at one velocity: $\alpha$ and $\kappa$ are identifiable from the exact curve (e.g. tail exponent and amplitude), while the representation as a mixture (6.3) is not unique without finiteness priors. From several velocities: the scaling $\kappa_{\mathrm{eff}}=\kappa\gamma_L^{-\alpha}$ is an independent test of proper-time fractional dynamics. From accelerated clocks: the warped kernel (5.5) provides a further, independent signature (Corollary 5.2a).

**(e) Caution on "Lorentz-violating parameter" degeneracies.** For the exponential model $y(t)=e^{-\kappa\gamma_L^{-\delta}t}$ the half-life is $T_{1/2}(\gamma_L)=(\ln2/\kappa)\,\gamma_L^{\delta}$, so a "dilation exponent" $\delta\ne1$ would violate the universal scaling (6.1) ($\delta=1$ for every fractional order and every ordinary exponential law). Thus a single half-life measurement at one velocity can be fitted by trading $(\kappa,\delta)$ freely, but the multi-velocity scaling $T_{1/2}(\gamma_L)/\gamma_L=$ const tests $\delta=1$ independently of $\alpha$.

---

## 7. Map: what is possible and what is impossible

| Operator / equation | Preferred structure | Invariance group | Causality / speed | Key exact statement |
|---|---|---|---|---|
| Marchaud–Weyl $D_n^\alpha$, $0<\alpha<1$ | unit future timelike $n$ | stabiliser of $n$ ($\cong SO(d)$) $\times$ translations | one-sided along $n$ (uses $x-sn$, $s>0$) | symbol $(-in\!\cdot k)^\alpha$; $D_n^\alpha=D_m^\alpha\iff n=m$; Thm 2.3 |
| Translation-invariant Lorentz-covariant multiplier | none | $SO^+(1,d)\times\mathbb R^{1,d}$ | depends on symbol | symbol constant on orbits $=f(k^2)$; homogeneous options are fractional $\Box$ only (Thm 2.3(6)) |
| Caputo ${}^CD_{0+}^\alpha$, RL $D_{0+}^\alpha$ on $M$ | time direction + base hyperplane $\{t=0\}$ | rotations/spatial rigid motions; not time translations; not boosts | causal (Volterra) | RL–Caputo identity; base-shift; boost defect (3.5), (3.6) |
| Proper-time Caputo ${}^CD_{0+,\tau}^\alpha$ along a worldline | none (scalar $\tau$) | Poincaré $P_+^\uparrow$ | causal | $t=\gamma_L\tau$: $\gamma_L^\alpha$ scaling; warped kernel (5.5); rigidity Cor. 5.2a |
| $D_t^\gamma u=c^2\Delta u$, $0<\gamma<1$ | frame (time axis) | translations, $SO(d)$, scaling $(t,x)\to(\lambda^2t,\lambda^\gamma x)$ | positive fundamental solution; **infinite speed** | Thm 4.4 |
| $D_t^\gamma u=c^2\Delta u$, $1<\gamma<2$ | frame (time axis) | translations, $SO(d)$, scaling $(t,x)\to(\lambda^2t,\lambda^\gamma x)$ | decaying modes $\operatorname{Im}\omega<0$; $|v_g|\sim|\vec k|^{2/\gamma-1}\to\infty$; no cone | Thm 4.1, 4.2, 4.3 |
| $\gamma=2$: $\partial_t^2u=c^2\Delta u$ | none | Poincaré | finite speed $c$ | light cone; $\omega=\pm c|\vec k|$ |

**Summary of the obstruction.** A coordinate-time fractional derivative always carries either a vector $n$ (Weyl/Marchaud) or a hyperplane plus a vector (Caputo/RL). The Lorentz group acts transitively on the timelike directions, so the only Lorentz-invariant case would force the symbol to be constant on the hyperboloid $k^2=\mathrm{const}$, which a time-fractional symbol is not. The genuine covariant alternatives are: (i) fractional powers of the d'Alembertian/Klein–Gordon symbol (direction d1), or (ii) proper-time fractional laws along worldlines (Poincaré scalars, Section 5), which are however not local field equations.

### 7.1 Counterexamples to natural false claims

1. **"A coordinate-time Caputo derivative is Lorentz covariant because proper time is a scalar."** False: Corollary 3.2(2) gives $U_\Lambda{}^CD_{0+}^\alpha U_\Lambda^{-1}\ne{}^CD_{0+}^\alpha$ explicitly, and Proposition 3.3 exhibits the nonzero sliver defect (3.5); proper time being a scalar is exactly what makes the *proper-time* derivative covariant (Proposition 5.3), not the coordinate-time one.
2. **"The Weyl derivative $D_n^\alpha$ is covariant because it is translation invariant and Fourier-diagonal."** False: its symbol $(-i\,n\!\cdot k)^\alpha$ is not constant on the Lorentz orbit $T_+$ (Theorem 2.3(3),(5)); its invariance group is only the stabiliser of $n$.
3. **"The time-fractional wave equation $D_t^\gamma u=c^2\Delta u$ has a light cone and finite propagation speed."** False: by Theorem 4.1 the dispersion roots have $|v_g|\sim|\vec k|^{2/\gamma-1}\to\infty$; the dispersion set is not Lorentz invariant (Theorem 4.2); the exact similarity exponent is $|x|\sim t^{\gamma/2}\ne t$ (Theorem 4.3); and for $0<\gamma<1$ the fundamental solution is strictly positive on all of $\mathbb R^d$ for every $t>0$ (Theorem 4.4(3)).
4. **"The fractional order $\alpha$ can be read off from free-particle (inertial) motion."** False: ${}^CD_{0+}^\alpha p=0$ has the same solution $p\equiv p_0$ for every $\alpha$ (Theorem 6.1(1)).
5. **"Fractional relaxation is distinguishable from ordinary relaxation from its decay curve."** False as a logical statement: by Pollard's representation (6.3) every fractional relaxation curve is exactly a probability mixture of ordinary exponential decays. It is distinguishable only with extra structural input (e.g. a finite number of modes, or the far tail, Theorem 6.1(5)).
6. **"A proper-time fractional law produces anomalous time dilation of the half-life, $T_{1/2}\propto\gamma_L^{1/\alpha}$ or similar."** False: the half-life obeys $T_{1/2}(\gamma_L)=\gamma_L\,T_{1/2}(1)$ exactly, for every order (Theorem 6.1(3)). What carries the exponent $-\alpha$ is the rate *coefficient* $\kappa_{\rm eff}=\kappa\gamma_L^{-\alpha}$ of the laboratory-time Caputo equation (Corollary 5.1a), not the half-life.
7. **"Adding the Klein–Gordon mass term restores Lorentz invariance of the time-fractional equation."** False: Remark 4.4b; the dispersion roots are $(c^2|\vec k|^2+\omega_c^2)^{1/\gamma}e^{i(\pi/2\pm\pi/\gamma)}$, with the same obstructions for $\gamma\ne2$.
8. **"A boost is harmless because one may simply reparametrise the base point of the Caputo integral."** The exact defect (3.5) shows that transporting the base hyperplane removes the defect only by changing the operator into a tilted-hyperplane derivative attached to the original foliation (Remark 3.4); there is no base convention that makes the coordinate-time Caputo derivative Lorentz covariant.

---

## 8. What remains open

1. **Classification beyond translation invariance.** Lemma 2.2 classifies translation-invariant operators. A classification of general (non-translation-invariant) Poincaré-covariant operators of fractional order—e.g. operators that are local in the spatial variables but nonlocal in a Lorentz-covariant way—is not attempted here. Natural candidates are functions of $\Box$ and of the position-space invariants $x^2$; whether any of them can mimic a time-fractional law in a distinguished frame is open.
2. **Quantitative statistical identifiability.** Theorem 6.1 gives exact algebraic (non-)identifiability. Rates of estimation, confidence regions and optimal experimental design (which velocities, how many clocks, how much noise) are open. In particular the finite-sample separation of $E_\alpha$ from a finite exponential mixture is a quantitative question.
3. **Non-inertial and interacting systems.** The warped-kernel analysis covers a single scalar clock along a prescribed worldline. The case of interacting systems (fields along several worldlines, self-gravitating clocks, back-reaction) and the meaning of a "proper-time fractional field theory" are open. Our Theorem 5.2 shows that no single fixed-order laboratory-time Caputo equation reproduces an accelerated clock; whether a *variable-order* laboratory law can is a natural question.
4. **Nonlinear equations.** For nonlinear time-fractional wave equations (semilinear, blow-up, shocks) the dispersion and scaling analysis of Section 4 is only the linearisation. Existence/regularity theory is case-by-case (survey §3); a Lorentz-invariance no-go analogous to Theorem 2.3 should persist at the level of the principal symbol but is not proved here.
5. **Dirac/spinor and gauge structure.** Whether a Lorentz-covariant fractional Dirac operator (in the sense of a matrix symbol of $k^2$) exists and what its ghost/positivity properties are is left to other directions; time-fractional Dirac equations will inherit the preferred-frame obstruction of Theorem 2.3.
6. **Curved spacetimes and foliations.** In a general Lorentzian manifold the preferred timelike vector of the Weyl derivative becomes a preferred foliation (a unit timelike vector field, i.e. a clock field). The boost defect (3.5) becomes the dependence of the Caputo integral on the chosen Cauchy surface; a tensorial (coordinate-independent) definition of a "coordinate-time fractional derivative" appears to require such a foliation as extra structure.
7. **Relation to dissipation and stochastic processes.** The deterministic subordination formula of Theorem 4.4(2) is the same object that appears in stable-subordinated stochastic processes (direction d4); how to reconcile the preferred frame of the coordinate-time operator with a relativistic (Poincaré-covariant) probabilistic model along worldlines is open and partly addressed in d4/d6.
8. **Higher order and non-principal branches.** For $\gamma>2$ the symbol $(-ik_0)^\gamma$ changes branch structure; the analogue of Theorem 4.1 involves more roots and possibly growing modes. A complete analysis is left open.
9. **Energy conditions.** Although not needed for the no-go results here, whether any conserved local stress-energy tensor can be associated with (4.8) and whether its flux is bounded is open; the nonlocal-in-time character suggests a negative-definite dissipation defect.

---

## 9. Verification scripts and numerical checks

All scripts are in this directory and write their output to the matching `verify_0X_output.txt` file. They use `mpmath` at 20–30 decimal digits; `mp.quad`/`mp.quadosc` quadratures are used only for numerical confirmations, the mathematical statements are proved in the text.

| script | output | what it checks |
|---|---|---|
| `verify_01_orbits_symbols.py` | `verify_01_output.txt` | Marchaud symbol identity $\Gamma(-\alpha)(-i\omega)^\alpha=\int_0^\infty(e^{i\omega s}-1)s^{-1-\alpha}ds$ (split integral, $|\text{diff}|\lesssim10^{-10}$); non-constancy of $\sigma_n$ on $T_+$; rigidity $\sigma_n=\sigma_m\Rightarrow n=m$; stabiliser test |
| `verify_02_dispersion.py` | `verify_02_output.txt` | dispersion roots (4.4) and residuals ($\lesssim10^{-30}$); boost non-invariance of the dispersion set at $\gamma=3/2$ (residual $4.94$, while at $\gamma=2$ it is $0$); asymptotic ratio $|k'_0|^\gamma/|k'_1|^2\to0$; group velocity divergence; scaling symmetry; Klein–Gordon mass term; real-frequency operator counterexample |
| `verify_03_caputo_clocks.py` | `verify_03_output.txt` | Caputo power rule; ${}^CD^\alpha E_\alpha(-\kappa t^\alpha)=-\kappa E_\alpha$; rate exponent $\kappa_{\rm eff}=\kappa\gamma_L^{-\alpha}$; boost-defect formula (3.5)–(3.6) (both $g(t)=t$ and $g(t)=\sin t$); non-translation invariance $D_{a+}^\alpha h_\alpha>0$ vs $D_{0+}^\alpha h_\alpha=0$; warped-kernel identity (5.5) and rigidity ratio for hyperbolic motion; half-life scaling (6.1) |
| `verify_04_pollard_identifiability.py` | `verify_04_output.txt` | Pollard representation (6.2) for $\alpha=0.3,0.5,0.7,0.9$ (diff $10^{-22}$–$10^{-9}$); $K_\alpha\ge0$ and $\int K_\alpha=1$; scaled mixture (6.3); tail (6.4) with $xE_\alpha(-x)\to1/\Gamma(1-\alpha)$ and $t^\alpha E_\alpha(-\kappa t^\alpha)\to1/(\kappa\Gamma(1-\alpha))$ |
| `verify_05_scaling_positivity.py` | `verify_05_output.txt` | for $\gamma=1/2$: explicit inverse-subordinator density $p_t^{(1/2)}(\tau)=(\pi t)^{-1/2}e^{-\tau^2/(4t)}$; positivity of $u(t,x)$ for $x=0,1,5,30$; unit mass; exact self-similarity $u(t,x)=t^{-\gamma/2}\Phi(x/t^{\gamma/2})$ (to $10^{-21}$); Laplace symbol check |

**Selected numerical values.** (i) $\gamma=3/2$, $c=1$, $k=1$: $\omega_\pm=\mp\frac{\sqrt3}{2}-\frac i2$ and $\omega_\pm(k{=}3.7)\approx\mp4.95602-2.86136\,i$; (ii) boost $\theta=1$ of $K=(-0.866025-0.5i,1)$: $|(-ik_0')^{3/2}+(k_1')^2|=4.9378$ (versus $0$ at $\gamma=2$); (iii) group velocity at $\gamma=3/2$, $k=1000$: $d\operatorname{Re}\omega/dk=-11.5470=-2\sqrt3/3\cdot k^{1/3}$; (iv) Pollard: $\alpha=0.5$, $x=10^4$: $xE_{0.5}(-x)=0.5641895807$ vs $1/\Gamma(0.5)=0.5641895835$; (v) hyperbolic-motion warped-kernel ratio at $t=2$, $a=0.9$, $\alpha=0.7$: $1.2228,\,1.3135,\,1.4270,\,1.5443$ for $s=0,0.5,1,1.5$ (local limit $1.6580$); (vi) half-life: $T_{1/2}(1)=0.391148$, $T_{1/2}(2)=0.782297$, $T_{1/2}(3.5)=1.369019$ (exact ratios $1,2,3.5$).

---

*End of report.*
