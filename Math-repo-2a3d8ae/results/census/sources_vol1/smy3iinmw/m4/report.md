# Fractional time-nonlocal memory in gravitational-wave tensor equations: exact thresholds on de Sitter/FLRW and an exterior-Schwarzschild obstruction

**Member:** m4 (swarm `smy3iinmw`, direction d7)  
**Status:** self-contained report with exact results for a controlled linearised effective model, plus one asymptotic cosmological corollary whose matching assumptions are stated explicitly. All symbolic and numerical checks listed below are reproduced by `verify.py`; saved output is in `verification_output.txt`.

---

## 0. Scope, assumptions, and relation to previous work

### 0.1 What is and is not claimed

The objects studied here are linearised transverse-traceless (TT) tensor perturbations on **fixed** FLRW and exterior Schwarzschild backgrounds, with an added time-nonlocal power-law (fractional Kelvin–Voigt) memory term in the TT mode equation. The memory term is a phenomenological/open-system closure. It is **not** proposed as a replacement for Einstein gravity, is not derived from a generally covariant nonlinear action, and is not claimed to be fundamental. No priority claim is made.

The report addresses what fractional calculus can and cannot do in this restricted gravitational-wave sector:

1. Non-integer fractional order is necessarily nonlocal and needs a chosen time foliation; this is proved and quantified under constant and nonlinear reparametrisations.
2. The causal fractional Kelvin–Voigt operator is passive and preserves the hyperbolic principal part **exactly for \(0<\alpha\le 2\)**, with strict dissipation for \(0<\alpha<2\), conservativity at \(\alpha=2\), and energy injection for \(2<\alpha<4\). The first sharp boundary is \(\alpha=2\).
3. On de Sitter superhorizon scales, the Laplace-domain transfer equation has no exponential instability for \(0<\alpha\le 3\). A sharp Hopf boundary is obtained explicitly for \(3<\alpha<4\). For the physically passive window \(0<\alpha<2\), the late-time impulse response has a sharp change at \(\alpha=1\): it decays to zero for \(0<\alpha<1\), remains nonzero for \(1<\alpha<2\), with exact power-law correction exponents.
4. In a matched superhorizon approximation the de Sitter tensor spectrum acquires logarithmic scale dependence with local spectral tilt of opposite sign for \(0<\alpha<1\) and \(1<\alpha<2\), vanishing at \(\alpha=1\).
5. On exterior Schwarzschild, the same static-time memory term produces a frequency-domain Schrödinger equation, but its local dimensionless coupling diverges as \(f^{\alpha/2-1}\to\infty\) at the horizon for every \(0<\alpha<2\). Thus there is no smooth horizon-regular extension of the static-time fractional equation unless the memory vanishes.

### 0.2 Prior project result that is not duplicated

The existing project volume `results/relativistic_mechanics_findings.tex` already treats Lorentz-covariant Riesz fractional powers of the **flat-spacetime** wave/Klein–Gordon operator, proper-time fractional friction, proper-time variational actions, fractional oscillators, kinetic relaxation, and fractional Maxwell hydrodynamics. The present report concerns **curved-background tensor gravitational waves**: de Sitter/FLRW friction and superhorizon transfer, the horizon scaling obstruction on Schwarzschild, and gravitational-wave spectral running. It does not use or rederive the flat-spacetime Riesz positivity/Huygens theorems.

Classical background used here consists only of the standard GR tensor mode equation on FLRW, the Regge–Wheeler/Zerilli exterior perturbation equation, and standard fractional-calculus/Laplace facts; see `references.md`.

---

## 1. Conventions, operator definitions, and dimensions

### 1.1 Spacetime and perturbation conventions

Natural units \(c=1\) are used except where dimensions are stated. Signature is \((-,+,+,+)\). The flat FLRW metric is
\[
ds^2=-dt^2+a^2(t)\,\delta_{ij}dx^i dx^j ,
\qquad H(t)=\frac{\dot a}{a},
\qquad \eta=\int^t\frac{dt'}{a(t')} .
\tag{1.1}
\]
A metric perturbation is written
\[
g_{ij}=a^2(t)\bigl[\delta_{ij}+h_{ij}(t,\mathbf x)\bigr],\qquad
\partial_i h_{ij}=0,\qquad h^i{}_i=0 .
\tag{1.2}
\]
Fourier modes use \(\nabla^2\to -k^2\) in comoving coordinates, so the physical wavenumber is \(k_{\rm ph}=k/a(t)\).

The exterior Schwarzschild metric is
\[
ds^2=-f(r)\,dt^2+f(r)^{-1}dr^2+r^2d\Omega_2^2,\qquad
f(r)=1-\frac{2M}{r},
\tag{1.3}
\]
with \(r_*=r+2M\ln(r/2M-1)\), \(dr_*/dr=1/f\).

### 1.2 Causal fractional memory operator

For \(0<\alpha<1\), let the past-causal Riemann–Liouville/Marchaud convolution operator be
\[
\mathsf D_\alpha f(t)
=\frac{1}{\Gamma(1-\alpha)}\int_0^\infty \xi^{-\alpha}\,\dot f(t-\xi)\,d\xi ,
\tag{1.4}
\]
where a sufficiently regular/decaying past history is assumed. For general real \(\alpha>0\), define \(\mathsf D_\alpha\) by its Fourier/Laplace multiplier on the principal branch:
\[
\widehat{\mathsf D_\alpha f}(\omega)=(-i\omega)^\alpha\,\hat f(\omega),
\qquad -\pi<\arg(-i\omega)\le\pi ,
\tag{1.5}
\]
or, for functions of exponential growth and causal Laplace transform \(s\) with \(\operatorname{Re}s>0\),
\[
\mathcal L\{\mathsf D_\alpha f\}(s)=s^\alpha\,\mathcal L\{f\}(s).
\tag{1.6}
\]
At the integer values
\[
\mathsf D_0=1,\qquad \mathsf D_1=\frac{d}{dt},\qquad
\mathsf D_2=\frac{d^2}{dt^2}.
\tag{1.7}
\]
The sign convention is chosen so that \(\mathsf D_1\) is ordinary friction when inserted with positive coefficient into the wave equation below.

If the constitutive coefficient is \(\gamma\), then \(\mathsf D_\alpha\) has dimensions \(T^{-\alpha}\), while the second time derivative has dimensions \(T^{-2}\). Consequently
\[
[\gamma]=T^{\alpha-2} .
\tag{1.8}
\]
For constant de Sitter \(H\) the natural dimensionless coupling is
\[
\varepsilon_\alpha:=\gamma\,H^{\alpha-2}\qquad (H>0).
\tag{1.9}
\]
At \(\alpha=1\), \(\gamma\) has the dimension of a friction rate and \(\varepsilon_1=\gamma/H\). For \(0<\alpha<2\), the decoupling/GR limit is \(\gamma\to0\), not \(\alpha\to0\): \(\alpha=0\) gives the conservative operator \(\mathsf D_0=1\), not the GR limit.

### 1.3 Effective tensor equation and its limitations

Let \(\Pi_{ij}\) denote a TT effective anisotropic stress whose constitutive response is fractional Kelvin–Voigt memory. After absorbing the conventional \(M_{\rm Pl}\) factor into \(\gamma>0\), the linearised TT mode equation on the fixed background (1.1) is taken to be
\[
\boxed{\;\ddot h_{ij}+3H\dot h_{ij}-\frac{1}{a^2}\nabla^2 h_{ij}
+\gamma\,\mathsf D_\alpha h_{ij}=0\;}
\tag{1.10}
\]
with \(\partial_i h_{ij}=h^i{}_i=0\). For a Fourier mode it reads
\[
\ddot h+3H\dot h+\frac{k^2}{a^2}h+\gamma\mathsf D_\alpha h=0 .
\tag{1.11}
\]
For \(\gamma=0\) this is the standard GR vacuum tensor equation. Because \(\mathsf D_\alpha\) acts only in time and preserves spatial transversality and tracelessness, (1.10) stays in the TT tensor sector at linear order on the fixed background: it does not source the linearised scalar Hamiltonian/momentum constraints. It does not define a consistent nonlinear curved-spacetime theory; see Sections 2 and 6.

---

## 2. Locality, foliation, and scaling obstructions

### Proposition 2.1 (nonlocality and preferred-time obstruction)

Let \(\alpha>0\) be non-integer and let \(\mathsf D_\alpha\) have the Fourier multiplier (1.5).

1. The convolution kernel of \(\mathsf D_\alpha\) is not supported at \(\xi=0\). Hence \(\mathsf D_\alpha\) is not a finite-order local differential operator; in particular it cannot be a local tensor operator on a curved spacetime.
2. Any such equation requires a globally chosen time function (or, for exponential modes in a stationary exterior, a timelike Killing flow) along which the causal past is defined. Under a constant rescaling \(t'=\lambda t\), \(\mathsf D_\alpha\) scales as \(\lambda^{-\alpha}\), so that the coefficient in (1.10) must transform as
   \[
   \gamma\longmapsto \lambda^{\alpha-2}\gamma .
   \tag{2.1}
   \]
   Only \(\alpha=2\) matches the scale weight of the local second derivative.
3. Under a nonlinear reparametrisation \(t'=\varphi(t)\), the operator does not transform by the ordinary chain rule and the functional form (1.4)–(1.5) is not preserved.

#### Proof

The Fourier symbol \((-i\omega)^\alpha\) is not a polynomial for non-integer \(\alpha\). A distribution supported at \(\xi=0\) has a polynomial Fourier transform; hence the kernel is not local. This is the elementary one-dimensional form of the locality theorem for translation-invariant operators.

For constant scaling \(t'=\lambda t\), frequencies rescale as \(\omega'=\omega/\lambda\), and
\[
(-i\omega')^\alpha=\lambda^{-\alpha}(-i\omega)^\alpha .
\]
Comparing with \(\partial_{t'}^2=\lambda^{-2}\partial_t^2\) forces (2.1). A nonlinear reparametrisation changes \(d/dt\) by a position-dependent factor \(\dot\varphi^{-1}\), and the nonlocal convolution kernel does not transform covariantly; the failure is the usual absence of a chain rule for fractional derivatives. QED.

**Consequence.** The model (1.10) is at best symmetry-compatible with a slicing selected by background isometries: FLRW cosmic time is singled out by homogeneity and isotropy; Schwarzschild static time exists only in the exterior. It is not generally covariant in the sense of Einstein gravity.

**Remark 2.2 (translation-invariant memory versus finite-lower-limit Caputo operators).** Because (1.4) integrates over the whole causal past, it is invariant under time translations \(t\to t+c\) on the whole line (unlike a finite-lower-limit Caputo derivative). This matters on de Sitter space, where \(t\) translations generate the dilation isometry \(t\to t+c,\ \mathbf x\to e^{-Hc}\mathbf x\). It does not restore nonlinear reparametrisation invariance.

---

## 3. Passivity, finite propagation, and high-frequency dispersion

### Theorem 3.1 (exact Fourier work identity and passivity window)

Let \(h:\mathbb R\to\mathbb R\) be sufficiently regular and decaying so that the following integrals converge, and let \(\hat h(\omega)=\int_{\mathbb R}h(t)e^{i\omega t}dt\). Then for any \(\alpha\) in the convergence strip,
\[
\int_{\mathbb R}\dot h(t)\,\mathsf D_\alpha h(t)\,dt
=\frac{\sin(\pi\alpha/2)}{\pi}\int_0^\infty
\omega^{\alpha+1}\,|\hat h(\omega)|^2\,d\omega .
\tag{3.1}
\]
Consequently, for the equation with term \(+\gamma\mathsf D_\alpha h\), the rate of change of free-wave energy due to the memory term is negative (energy-losing) exactly when
\[
0<\alpha<2 \quad\text{and}\quad \gamma>0 .
\tag{3.2}
\]
At \(\alpha=2\) the work vanishes identically; for \(2<\alpha<4\) it is positive, i.e. the term injects free-wave energy. Thus the sharp first passivity boundary is \(\alpha=2\).

#### Proof

With \(h(t)=\frac1{2\pi}\int\hat h(\omega)e^{-i\omega t}d\omega\),
Parseval gives
\[
\int \dot h\,\mathsf D_\alpha h\,dt
=\frac{1}{2\pi}\int_{\mathbb R}
(-i\omega)\hat h(\omega)\,
\overline{(-i\omega)^\alpha\hat h(\omega)}\,d\omega .
\]
For real \(h\), \(\hat h(-\omega)=\overline{\hat h(\omega)}\). Pairing the terms at \(+\omega\) and \(-\omega\) with \(s=-i\omega\) yields
\[
\frac{1}{2\pi}\int_0^\infty |\hat h(\omega)|^2
\left[s(-s)^\alpha-s\,s^\alpha\right]_{\,s=-i\omega}d\omega .
\]
For \(\omega>0\), writing \(-i\omega=\omega e^{-i\pi/2}\) and \(i\omega=\omega e^{i\pi/2}\),
\[
(-i\omega)(i\omega)^\alpha+(i\omega)(-i\omega)^\alpha
=2\omega^{\alpha+1}\sin(\pi\alpha/2).
\]
Inserting the factor \(1/(2\pi)\) gives (3.1). The sign of \(\sin(\pi\alpha/2)\) is positive on \((0,2)\) and negative on \((2,4)\). QED.

**Interpretation.** This is an exact statement about the local wave-energy work, not a claim about total stress-energy in a nonlinear theory. It identifies the first order at which a fractional dashpot changes from a passive memory into an active medium.

### Proposition 3.2 (hyperbolic principal part and spatial domain of dependence)

Consider (1.10) in a local inertial/FLRW patch, in the form
\[
\Box h+\gamma\mathsf D_\alpha h=0 ,
\tag{3.3}
\]
where \(\Box=\partial_t^2-\partial_{\mathbf x}^2\) (plus expansion friction in FLRW, which is lower order in the local wave principal symbol).

1. For \(0<\alpha<2\), the highest-frequency part of the symbol is \(-c_{\rm eff}^2|\mathbf k|^2\) with characteristic speed \(c_{\rm eff}=1\) in local proper/comoving coordinates, and the memory term is lower order. The Volterra equation is past-causal: the retarded kernel is a convolution of the local retarded wave kernel (supported in the future cone) with a kernel supported on \(\xi\ge0\) at the same spatial point. Hence perturbations have no signal propagation outside the metric null cone; the cost is that the Cauchy problem requires the entire past history, not finite-dimensional initial data.
2. At \(\alpha=2\), the term adds \(\gamma\partial_t^2\). Locally the equation is \((1+\gamma)\partial_t^2h-\nabla^2h=0\) for dimensionless \(\gamma>0\), still hyperbolic with speed \((1+\gamma)^{-1/2}\), but the principal symbol has changed.
3. For \(\alpha>2\), the fractional term dominates at high frequency over \(\partial_t^2\); the standard second-order hyperbolic principal symbol is lost and the finite-speed Cauchy problem is not defined without a new nonlocal prescription.

#### Proof

For \(0<\alpha<2\), the decay of the symbol \((-i\omega)^\alpha/\omega^2\to0\) as \(|\omega|\to\infty\) shows that the second time derivative controls the characteristic cone. The causal kernel in (1.4) is supported at \(\xi\ge0\). The retarded solution is obtained by Duhamel iteration with the local retarded Green function \(G_{\rm ret}(t,\mathbf x)\), whose support is \(t\ge|\mathbf x|\); convolution of future-cone-supported distributions with future-time-supported distributions at a fixed point stays in the future cone. For \(\alpha=2\), direct substitution gives \((1+\gamma)\partial_t^2\) (when \(\gamma\) is dimensionless). For \(\alpha>2\), \((-i\omega)^\alpha\) grows faster than \(\omega^2\) at high frequency, so no second-order hyperbolic principal part remains. QED.

**Caveat.** Finite spatial propagation does not mean that the fractional dynamics is locally determined in time: \(\mathsf D_\alpha\) has infinite temporal memory. Also, the standard Cauchy data \((h,\dot h)\) at one time do not determine a solution of (1.10) unless a past-history prescription (or a finite-lower-limit variant) is supplied.

### Proposition 3.3 (high-frequency dispersion; an exceptional order \(\alpha=1\))

Consider a spatial Fourier mode of (3.3) in a local region with wavenumber \(k=|\mathbf k|>0\) and mode \(h\propto e^{-i\omega t}\). The exact dispersion equation is
\[
\omega^2=k^2+\gamma(-i\omega)^\alpha .
\tag{3.4}
\]
For \(0<\alpha<2\), \(\alpha\ne1\), the large-\(k\) decaying branch has
\[
\operatorname{Re}\omega
=k+\frac{\gamma}{2}\cos\!\left(\frac{\pi\alpha}{2}\right)k^{\alpha-1}
+o(k^{\alpha-1}),
\tag{3.5}
\]
\[
\operatorname{Im}\omega
=-\frac{\gamma}{2}\sin\!\left(\frac{\pi\alpha}{2}\right)k^{\alpha-1}
+o(k^{\alpha-1})<0 \quad(k\to\infty).
\tag{3.6}
\]
Hence the group velocity satisfies
\[
v_g(k)=\frac{d\operatorname{Re}\omega}{dk}
=1+\frac{\gamma}{2}(\alpha-1)
\cos\!\left(\frac{\pi\alpha}{2}\right)k^{\alpha-2}
+o(k^{\alpha-2}).
\tag{3.7}
\]
For every \(0<\alpha<2,\ \alpha\ne1\) and large \(k\),
\[
v_g(k)<1 ,
\tag{3.8}
\]
because \((\alpha-1)\cos(\pi\alpha/2)<0\) on both intervals \((0,1)\) and \((1,2)\).

At the exceptional integer order \(\alpha=1\), the exact roots for \(k>\gamma/2\) are
\[
\omega_{\pm}=\pm\sqrt{k^2-\frac{\gamma^2}{4}}-\frac{i\gamma}{2}.
\tag{3.9}
\]
The decaying branch has
\[
\omega_R=\sqrt{k^2-\frac{\gamma^2}{4}},\qquad
v_g=\left(1-\frac{\gamma^2}{4k^2}\right)^{-1/2}>1 ,
\qquad
v_{\rm ph}=\frac{\omega_R}{k}<1.
\tag{3.10}
\]
This is a local dissipative-oscillator effect, not a signal-front violation: the coefficient of \(\partial_t^2\) is still 1, so the high-frequency wavefront speed is 1 (Sommerfeld precursor). For \(k\le\gamma/2\) the two roots are purely imaginary and decaying; there is no propagating real-frequency branch.

#### Proof

Put \(\omega=k+\delta\) in (3.4). Since \(\alpha<2\), balancing \(2k\delta\) with \(\gamma(-ik)^\alpha\) gives \(\delta=O(k^{\alpha-1})=o(k)\). Expanding
\[
(-i(k+\delta))^\alpha
=(-ik)^\alpha\left(1+O(\delta/k)\right)
\]
yields
\[
\delta=\frac{\gamma}{2}e^{-i\pi\alpha/2}k^{\alpha-1}+o(k^{\alpha-1}),
\]
whose real and imaginary parts are (3.5)–(3.6). Differentiation gives (3.7). For \(0<\alpha<1\), \(\alpha-1<0\) and \(\cos(\pi\alpha/2)>0\); for \(1<\alpha<2\), \(\alpha-1>0\) and \(\cos(\pi\alpha/2)<0\); in both cases product is negative.

At \(\alpha=1\), (3.4) is \(\omega^2+i\gamma\omega-k^2=0\), whose roots are (3.9). Differentiating \(\omega_R\) gives (3.10). QED.

**Remark.** At \(\alpha\to1\) with \(\alpha\ne1\), the leading real correction in (3.5) changes sign across \(\alpha=1\) because \(\cos(\pi\alpha/2)\) changes sign, but at exactly \(\alpha=1\) the coefficient vanishes and the next \(O(\gamma^2k^{-1})\) real term produces \(v_g>1\). This non-uniformity is exact and is visible in the verification script.

---

## 4. De Sitter superhorizon dynamics: exact Laplace analysis

Now set \(H>0\) constant (de Sitter, \(a(t)=a_0e^{Ht}\)) and take the exact superhorizon limit \(k/a(t)\to0\). Equation (1.11) becomes
\[
\ddot h+3H\dot h+\gamma\mathsf D_\alpha h=0 ,
\tag{4.1}
\]
with causal Laplace symbol
\[
P_\alpha(s):=s^2+3Hs+\gamma s^\alpha ,
\qquad \operatorname{Re}s>0 .
\tag{4.2}
\]
Define the causal transfer (impulse-response) function
\[
G_\alpha(s):=\frac{1}{P_\alpha(s)},\qquad
G_\alpha(t)=\mathcal L^{-1}\{G_\alpha(s)\}(t)
\quad(t>0).
\tag{4.3}
\]

### Theorem 4.1 (exponential stability and sharp Hopf threshold)

Let \(H>0,\ \gamma>0\).

1. For every \(0<\alpha\le3\), \(P_\alpha(s)\) has no zeros with \(\operatorname{Re}s>0\). Thus there is no exponential growing mode in the superhorizon de Sitter equation.
2. For \(3<\alpha<4\), write \(\beta=\alpha-1\in(2,3)\) and \(\varphi=\beta\pi/2\in(\pi,3\pi/2)\). Put
   \[
   \omega_c:=3H\tan\varphi>0,
   \qquad
   \gamma_c:=-\frac{3H}{\omega_c^{\,\beta}\cos\varphi}>0 .
   \tag{4.4}
   \]
   At \(\gamma=\gamma_c\), \(s=\pm i\omega_c\) are roots of \(P_\alpha\). For \(0<\gamma<\gamma_c\) there are no roots with \(\operatorname{Re}s>0\); for \(\gamma>\gamma_c\) there is a conjugate pair of roots with \(\operatorname{Re}s>0\).
3. At \(\alpha=4\), the nonzero roots obey the cubic \(\gamma s^3+s+3H=0\), which has exactly two roots with positive real part for every \(\gamma>0\) (Routh–Hurwitz).

#### Proof

The factor \(s=0\) in \(P_\alpha(s)=s(s+3H+\gamma s^{\alpha-1})\) is not a growing mode and is treated separately in Theorem 4.2. For \(\operatorname{Re}s>0\), divide by \(s\):
\[
Q_\alpha(s):=s+3H+\gamma s^\beta=0,\qquad \beta=\alpha-1 .
\tag{4.5}
\]

**(1) \(0<\alpha\le2\).** Here \(\beta\in(-1,1]\). For \(\operatorname{Re}s>0\), \(|\arg s|<\pi/2\), hence \(|\arg s^\beta|\le|\beta|\,|\arg s|<\pi/2\) and \(\operatorname{Re}s^\beta>0\). Also \(\operatorname{Re}s>0\) and \(3H>0\). Thus \(\operatorname{Re}Q_\alpha(s)>0\), impossible.

**(2) \(2<\alpha<3\).** Here \(1<\beta<2\). Suppose \(Q_\alpha(s)=0\) with \(\operatorname{Im}s>0\). Write \(s=re^{i\theta}\) with \(0<\theta<\pi/2\). Then
\[
\gamma s^\beta=-(s+3H).
\tag{4.6}
\]
The left side has argument \(\beta\theta\in(0,\beta\pi/2)\subset(0,\pi)\). Write \(s+3H\) with argument \(\psi\in(0,\theta)\subset(0,\pi/2)\). Thus \(-(s+3H)\) has argument \(\psi-\pi\in(-\pi,-\pi/2)\) or \(\psi+\pi\in(\pi,3\pi/2)\). Neither can equal \(\beta\theta\in(0,\pi)\). Hence no root in the open upper half-plane; conjugation excludes the lower half-plane. Real positive \(s\) is also impossible since all terms in (4.5) are positive.

At \(\alpha=3\), \(\beta=2\) and (4.5) is \(\gamma s^2+s+3H=0\), whose roots are
\[
s=\frac{-1\pm\sqrt{1-12\gamma H}}{2\gamma},\qquad
\operatorname{Re}s=-\frac{1}{2\gamma}<0 .
\tag{4.7}
\]
This completes part (1) for \(0<\alpha\le3\).

**(3) \(3<\alpha<4\).** Now \(\beta\in(2,3)\). For an upper-half-plane root, (4.6) requires \(\beta\theta\in(\pi,3\pi/2)\), i.e.
\[
\frac{\pi}{\beta}<\theta<\frac{\pi}{2}.
\tag{4.8}
\]
Write \(s=r(\cos\theta+i\sin\theta)\). Equating imaginary and real parts in (4.5) gives
\[
\gamma r^\beta=-\frac{r\sin\theta}{\sin\beta\theta}>0,
\tag{4.9}
\]
\[
3H+r\cos\theta+\gamma r^\beta\cos\beta\theta
=3H+r\frac{\sin((\beta-1)\theta)}{\sin\beta\theta}=0 .
\tag{4.10}
\]
Since \(\sin\beta\theta<0\) and \(\sin((\beta-1)\theta)>0\) on the interval (4.8), one obtains
\[
r(\theta)=-\frac{3H\sin\beta\theta}{\sin((\beta-1)\theta)}>0 ,
\tag{4.11}
\]
and then
\[
\gamma(\theta)
=-\frac{r(\theta)^{1-\beta}\sin\theta}{\sin\beta\theta}
=r(\theta)^{1-\beta}\frac{\sin\theta}{|\sin\beta\theta|}
>0 .
\tag{4.12}
\]
As \(\theta\downarrow\pi/\beta\), \(r(\theta)\to0\) and since \(1-\beta<0\), \(\gamma(\theta)\to+\infty\). As \(\theta\uparrow\pi/2\), \(r\to3H\tan\varphi=\omega_c\), and \(\gamma(\theta)\to\gamma_c\) of (4.4). Direct differentiation shows \(\gamma(\theta)\) is strictly decreasing on \((\pi/\beta,\pi/2)\). Therefore its minimum is \(\gamma_c\) at the boundary \(\theta=\pi/2\). A right-half-plane root exists exactly when \(\gamma>\gamma_c\), and none exists when \(\gamma<\gamma_c\). At \(\gamma=\gamma_c\), \(\theta=\pi/2\) gives \(s=i\omega_c\), and the conjugate is the lower boundary root.

**(4) \(\alpha=4\).** Here \(\beta=3\), and (4.5) is \(\gamma s^3+s+3H=0\). Its Routh array has first column \(\gamma,\ \varepsilon,\ -3H\gamma/\varepsilon+O(1),\ 3H\) (with \(\varepsilon\to0^+\) replacing the zero \(s^2\) coefficient), hence two sign changes and exactly two roots with positive real part for every \(\gamma>0\). QED.

**Interpretation.** For the physically passive window \(0<\alpha<2\), the de Sitter superhorizon equation is exponentially stable. Instability of exponential modes first becomes possible at the nonlocal order \(\alpha=3\), far outside the passive window; for \(3<\alpha<4\) the exact threshold is (4.4).

### Theorem 4.2 (exact late-time impulse response and sharp \(\alpha=1\) threshold)

Let \(G_\alpha(t)=\mathcal L^{-1}\{1/(s^2+3Hs+\gamma s^\alpha)\}(t)\), with principal branch and \(H,\gamma>0\). As \(t\to\infty\):

1. **\(0<\alpha<1\):**
   \[
   G_\alpha(t)=\frac{t^{\alpha-1}}{\gamma\,\Gamma(\alpha)}
   +o\!\left(t^{\alpha-1}\right)\longrightarrow0 .
   \tag{4.13}
   \]
2. **\(\alpha=1\):** exactly
   \[
   G_1(t)=\frac{1-e^{-(3H+\gamma)t}}{3H+\gamma},
   \qquad
   \lim_{t\to\infty}G_1(t)=\frac{1}{3H+\gamma}.
   \tag{4.14}
   \]
3. **\(1<\alpha<2\):**
   \[
   G_\alpha(t)=\frac{1}{3H}
   -\frac{\gamma}{9H^2\,\Gamma(2-\alpha)}\,t^{1-\alpha}
   +o\!\left(t^{1-\alpha}\right),
   \qquad
   \lim_{t\to\infty}G_\alpha(t)=\frac{1}{3H}.
   \tag{4.15}
   \]
4. **\(\alpha=2\):** exactly (with dimensionless \(\gamma\))
   \[
   G_2(t)=\frac{1}{3H}\left(1-e^{-3Ht/(1+\gamma)}\right),
   \qquad
   \lim_{t\to\infty}G_2(t)=\frac{1}{3H}.
   \tag{4.16}
   \]

Thus the limiting superhorizon response changes discontinuously at \(\alpha=1\): it is zero for \(0<\alpha<1\) and nonzero for \(1<\alpha<2\), with an exact fractional power-law correction. At \(\alpha=2\) the branch-cut tail disappears and the relaxation becomes exponential.

#### Proof

All statements follow from the small-\(s\) expansion of \(G_\alpha(s)\) and standard Laplace abelian/Tauberian asymptotics for algebraic branch points at \(s=0\); the integer cases are elementary.

For \(0<\alpha<1\), as \(s\to0\),
\[
G_\alpha(s)
=\frac{1}{\gamma s^\alpha}
\left[1+\frac{3H}{\gamma}s^{1-\alpha}
+\frac{1}{\gamma}s^{2-\alpha}\right]^{-1}
=\frac{1}{\gamma s^\alpha}
-\frac{3H}{\gamma^2}s^{1-2\alpha}+O(s^{1-2\alpha}).
\tag{4.17}
\]
Since \(\mathcal L\{t^{\nu-1}\}= \Gamma(\nu)s^{-\nu}\), the leading term gives (4.13). Its next term is lower by \(t^{\alpha-1}\) because the exponent difference is \(2-2\alpha-(1-\alpha)=1-\alpha>0\) in decay order.

For \(1<\alpha<2\), the \(3Hs\) term dominates as \(s\to0\):
\[
G_\alpha(s)
=\frac{1}{3Hs}\left[1+\frac{\gamma}{3H}s^{\alpha-1}
+\frac{1}{3H}s\right]^{-1}
=\frac{1}{3Hs}
-\frac{\gamma}{9H^2}s^{\alpha-2}
-\frac{1}{9H^2}+O(s^{\alpha-1},s^{1-\alpha}).
\tag{4.18}
\]
The first term inverts to the constant \(1/(3H)\); analytic nonnegative powers correspond to distributions at \(t=0\) and do not contribute for large \(t>0\); the non-analytic \(s^{\alpha-2}=s^{-(2-\alpha)}\) inverts to \(t^{1-\alpha}/\Gamma(2-\alpha)\), yielding (4.15).

For \(\alpha=1\), \(G_1(s)=1/[s(s+3H+\gamma)]\), whose inverse is (4.14). For \(\alpha=2\),
\[
G_2(s)=\frac{1}{s((1+\gamma)s+3H)}
=\frac{1}{3H}\left(\frac{1}{s}-\frac{1}{s+3H/(1+\gamma)}\right),
\]
which inverts to (4.16). QED.

**Non-uniformity of limits.** For fixed \(\alpha<1\), \(G_\alpha\to0\) eventually. The crossover from the short-time GR plateau \(1/(3H)\) to the fractional tail occurs when the two low-\(s\) terms balance, at
\[
\omega_c'\sim \left(\frac{\gamma}{3H}\right)^{1/(1-\alpha)},\qquad
t_c\sim \left(\frac{3H}{\gamma}\right)^{1/(1-\alpha)},
\tag{4.19}
\]
which diverges as \(\alpha\to1^-\). Thus for any finite observation time, taking \(\alpha\to1^-\) can look like the GR plateau; at fixed \(\alpha<1\), the \(t\to\infty\) limit is nevertheless zero. For \(1<\alpha<2\) the leading limit is independent of \(\gamma\), while the fractional correction carries the decoupling scale \(\gamma\).

### Proposition 4.3 (matched superhorizon tensor spectrum and spectral tilt)

Work in exact de Sitter with \(H>0\), and consider comoving modes that are far superhorizon at observation time \(t_{\rm obs}\). Let \(C_k\) denote the standard GR frozen tensor amplitude at horizon exit (so \(C_k\propto k^{-3/2}\) and the GR tensor spectrum \(P_t^{\rm GR}(k)\propto k^3|C_k|^2\) is scale invariant). Model the exit as a localized effective impulse of strength \(J_k=3HC_k\), chosen so that the \(\gamma\to0\) response at finite post-exit time is \(C_k\). Then the post-exit superhorizon response is
\[
h_k(t_{\rm obs})\simeq J_k\,G_\alpha(\Delta t)
=3H C_k\,G_\alpha(\Delta t),
\qquad
\Delta t:=t_{\rm obs}-t_k=\frac{N}{H},
\tag{4.20}
\]
where
\[
N:=\ln\!\frac{k_{\rm obs}}{k}>0,\qquad k_{\rm obs}=a_{\rm obs}H,
\tag{4.21}
\]
and \(t_k\) is the horizon-exit time \(k/a(t_k)=H\).

Assume the exit duration is much shorter than \(\Delta t\) and use the leading asymptotics of Theorem 4.2:

1. For \(0<\alpha<1\), provided \(N\gg N_c:=Ht_c=(3/\varepsilon_\alpha)^{1/(1-\alpha)}\) with \(\varepsilon_\alpha=\gamma H^{\alpha-2}\),
   \[
   \frac{h_k}{C_k}\simeq
   \frac{3H^{2-\alpha}}{\gamma\Gamma(\alpha)}N^{\alpha-1}
   =\frac{3}{\varepsilon_\alpha\Gamma(\alpha)}N^{\alpha-1}.
   \tag{4.22}
   \]
   Hence
   \[
   \frac{P_t(k)}{P_t^{\rm GR}(k)}
   \simeq\left[\frac{3}{\varepsilon_\alpha\Gamma(\alpha)}N^{\alpha-1}\right]^2,
   \qquad
   n_t(k):=\frac{d\ln P_t}{d\ln k}
   \simeq\frac{2(1-\alpha)}{N}>0.
   \tag{4.23}
   \]
   The local tilt is **blue** and tends to zero only logarithmically as \(k\to0\). For \(N\lesssim N_c\) the mode is still near the short-time GR plateau and this tail formula does not apply.
2. For \(1<\alpha<2\), when the correction is small (\(\varepsilon_\alpha N^{1-\alpha}\ll1\)),
   \[
   \frac{h_k}{C_k}\simeq
   1-\frac{\gamma}{3H\Gamma(2-\alpha)}(\Delta t)^{1-\alpha}
   =1-\frac{\varepsilon_\alpha}{3\Gamma(2-\alpha)}N^{1-\alpha}\longrightarrow1,
   \tag{4.24}
   \]
   \[
   \frac{P_t(k)}{P_t^{\rm GR}(k)}
   \simeq 1-\frac{2\varepsilon_\alpha}{3\Gamma(2-\alpha)}N^{1-\alpha},
   \qquad
   n_t(k)\simeq
   -\frac{2\varepsilon_\alpha(\alpha-1)}
   {3\Gamma(2-\alpha)}\,N^{-\alpha}<0 .
   \tag{4.25}
   \]
   The local tilt is **red**, of small fractional running, and vanishes as \(N\to\infty\).
3. At \(\alpha=1\), \(G_1\) gives a \(k\)-independent factor:
   \[
   \frac{h_k}{C_k}\longrightarrow
   \frac{3H}{3H+\gamma}=\frac{1}{1+\varepsilon_1/3},
   \qquad
   n_t=0 .
   \tag{4.26}
   \]
   Thus scale invariance of the tensor tilt is preserved, with amplitude renormalisation.
4. At \(\alpha=2\), (4.16) gives \(h_k/C_k\to1\) asymptotically, again with \(n_t\to0\); the branch-cut power tail is absent.

#### Proof and qualifications

Equation (4.20) is the leading matched-asymptotic approximation: a source/transition localized around \(t_k\) enters the causal transfer as convolution \(J_kG_\alpha(t-t_k)\). To leading order in large \(N=H\Delta t\), the response is controlled by the zero-frequency moment \(J_k\), which is fixed by matching the \(\gamma\to0\) GR plateau \(1/(3H)\). The fractional tail exponents in (4.22), (4.24), and the tilt signs are therefore leading matched-asymptotic predictions; the order-one horizon-exit matching affects only overall coefficients (and, through de Sitter dilation invariance, not the \(N\) exponent). Substituting \(\Delta t=N/H\) into (4.13) and (4.15), and using \(P_t\propto k^3|h_k|^2\) together with \(dN/d\ln k=-1\), gives (4.23), (4.25), and (4.26). QED (conditional on the stated impulse/matched-asymptotic hypothesis).

**Scope warning.** This is not an exact all-\(k\) solution of the fractional mode equation. It is an exact late-time Laplace theorem (Theorem 4.2) combined with a controlled superhorizon impulse approximation. For finite-duration inflation the formal IR limit \(N\to\infty\) may lie outside the observed range; for \(0<\alpha<1\) the suppression starts only after \(N_c\), which can be enormous when \(\varepsilon_\alpha\ll1\).

---

## 5. Exterior Schwarzschild: exact frequency-domain equation and horizon obstruction

### 5.1 Master equation

For axial and polar tensor-type perturbations of Schwarzschild, the standard Regge–Wheeler/Zerilli reduction gives, for each harmonic index \(\ell\ge2\), a master function \(\Psi_\ell(t,r_*)\) satisfying (at GR \(\gamma=0\))
\[
\left(\partial_t^2-\partial_{r_*}^2+V_\ell(r)\right)\Psi_\ell=0,
\qquad \frac{dr_*}{dr}=\frac{1}{f(r)},
\tag{5.1}
\]
with \(f=1-2M/r\), \(V_\ell\) vanishing at the horizon and infinity and positive outside. Adding the same static-time causal memory term gives the exterior effective equation
\[
\boxed{\;\partial_t^2\Psi_\ell-\partial_{r_*}^2\Psi_\ell+V_\ell(r)\Psi_\ell
+\gamma\,\mathsf D_\alpha\Psi_\ell=0\;}
\tag{5.2}
\]
valid only in the static exterior patch \(r>2M\), where \(\partial_t\) is timelike. A mode \(e^{-i\omega t}\) obeys the exact frequency-domain equation
\[
\boxed{\;\frac{d^2\Psi_\ell}{dr_*^2}
+\left[\omega^2-\gamma(-i\omega)^\alpha-V_\ell(r)\right]\Psi_\ell=0\;}
\tag{5.3}
\]
Thus the memory term shifts \(\omega^2\) by the complex frequency-dependent potential \(-\gamma(-i\omega)^\alpha\), while the spatial operator remains the ordinary second-order Schwarzschild one. This equation, its outgoing/ingoing horizon boundary conditions and quasinormal spectra would require a separate numerical/analytic analysis; it is given here to show the exact reduction and to state the horizon obstruction below.

### Theorem 5.2 (horizon redshift divergence for every \(0<\alpha<2\))

Assume a static observer at fixed \(r>2M\) uses local proper time
\[
d\tau=\sqrt{f(r)}\,dt.
\tag{5.4}
\]
Then the exterior static-time equation (5.2), when normalised by its second-order proper-time term, has an effective dimensionless fractional coupling
\[
\gamma_{\rm eff}(r)=\gamma\,f(r)^{\alpha/2-1}.
\tag{5.5}
\]
Consequently, as \(r\downarrow2M\) (\(f\downarrow0\)):
\[
|\gamma_{\rm eff}(r)|\longrightarrow
\begin{cases}
\infty, & 0<\alpha<2,\\[2mm]
|\gamma|, & \alpha=2,\\[2mm]
0, & \alpha>2.
\end{cases}
\tag{5.6}
\]
Hence for every physically passive order \(0<\alpha<2\) and \(\gamma>0\), there is no smooth horizon-regular static-frame extension of (5.2) across \(r=2M\); the fractional coefficient blows up in the local orthonormal frame. The only value with finite local weight is \(\alpha=2\), which is no longer dissipative and is local (and outside the strict memory window).

#### Proof

At fixed \(r\), \(\tau=\sqrt{f}\,t\), so \(\partial_t=\sqrt f\,\partial_\tau\), and consequently
\[
\partial_t^2=f\,\partial_\tau^2,\qquad
\mathsf D_{\alpha,t}=f^{\alpha/2}\,\mathsf D_{\alpha,\tau}
\tag{5.7}
\]
for a constant scale factor (more precisely, the principal scaling of the Fourier/Laplace symbol \((-i\omega_t)^\alpha\) is \(f^{\alpha/2}(-i\omega_\tau)^\alpha\)). Substituting into (5.2) and dividing by \(f\) gives
\[
\partial_\tau^2\Psi_\ell-\partial_{r_*}^2\Psi_\ell
+\frac{V_\ell}{f}\Psi_\ell
+\gamma f^{\alpha/2-1}\mathsf D_{\alpha,\tau}\Psi_\ell=0 .
\tag{5.8}
\]
Near \(r=2M\), the Schwarzschild potential satisfies \(V_\ell(r)=f(r)\ell(\ell+1)/r^2+O(f^2)\) in the exterior; thus \(V_\ell/f\) remains finite there, while \(f^{\alpha/2-1}\) diverges with exponent \(\alpha/2-1<0\) for \(\alpha<2\), is finite for \(\alpha=2\), and vanishes for \(\alpha>2\). QED.

**Interpretation.** The divergence is not merely a coordinate artefact: it reflects the infinite relative redshift between an asymptotic static clock and a static observer approaching the horizon. Under the constant rescaling \(t\to\lambda t\), the fractional term carries weight \(\lambda^{-\alpha}\) while the second derivative carries \(\lambda^{-2}\); a local orthonormal observer at redshift factor \(\sqrt f\) sees the ratio \(\gamma f^{\alpha/2-1}\). At horizon \(\sqrt f\to0\), no finite coefficient can keep the fractional term at the same weight as the local wave operator. To cross the horizon one would have to define the memory along an ingoing null/Eddington coordinate or along another slice; by Proposition 2.1 this changes the operator and is not a smooth buildup of the static-time equation.

---

## 6. What fractional calculus can and cannot contribute (summary of exact findings)

### Can (within the controlled effective model)

- Define a causal, translation-invariant memory operator on a **fixed background with a chosen time**; it preserves TT transversality/tracelessness and the linearised tensor constraint sector on that background.
- Remain passive and dissipative for \(0<\alpha<2\), conserve free-wave energy at the integer boundary \(\alpha=2\), and retain the local hyperbolic principal part/finite spatial domain of dependence for \(0<\alpha<2\).
- Be exponentially stable on de Sitter superhorizon scales for \(0<\alpha\le3\) (in particular throughout the passive window), with exact late-time power-law tails (Theorem 4.2) and a sharp qualitative threshold at \(\alpha=1\).
- Produce, in the matched superhorizon description, logarithmic running of the tensor spectrum with a blue local tilt for \(0<\alpha<1\), a red one for \(1<\alpha<2\), and no tilt at the integer order \(\alpha=1\).

### Cannot (sharp obstructions proved here)

- Be a finite-order local generally covariant tensor operator for non-integer \(\alpha\) (Proposition 2.1); it needs a preferred time, and its coefficient has the anomalous scale weight \(\lambda^{\alpha-2}\).
- Remain passive or retain a standard second-order hyperbolic principal part above \(\alpha=2\) (Theorem 3.1 and Proposition 3.2).
- Give a non-decaying frozen superhorizon tensor mode for fixed \(0<\alpha<1\) at asymptotically late de Sitter times: the impulse response vanishes as \(t^{\alpha-1}\) (Theorem 4.2). The non-uniform crossover time is \(t_c\sim(3H/\gamma)^{1/(1-\alpha)}\to\infty\) as \(\alpha\to1^-\).
- Avoid exponential instability once \(\alpha>3\) at sufficiently large coupling: the exact Hopf threshold is (4.4); at \(\alpha=4\) every \(\gamma>0\) is unstable (Theorem 4.1).
- Be smooth across a Schwarzschild Killing horizon in the static frame for every \(0<\alpha<2\): the local fractional coupling diverges as \(f^{\alpha/2-1}\) (Theorem 5.2). A horizon-crossing fractional formulation would need a different time coordinate/operator and is not equivalent.

These statements concern the defined linear effective model. They do not rule out every possible nonlocal completion of general relativity, nor do they claim that a nonlinear action cannot be constructed with auxiliary fields. They identify exact costs and model-independent local obstructions of the simplest fractional-time gravitational-wave closures.

---

## 7. Computational verification record

The script `verify.py` (Python 3, SymPy 1.14.0, mpmath 1.3.0) performed and asserted the following; complete stdout is saved in `verification_output.txt`.

1. **Fourier work identity:** symbolically checked
   \(\bigl[(-i\omega)(i\omega)^\alpha+(i\omega)(-i\omega)^\alpha\bigr]
   =2\omega^{\alpha+1}\sin(\pi\alpha/2)\).
   Printed signs for sample orders across \(\alpha=0.25,1,1.75,2,2.5,3.5,4\).
2. **High-frequency dispersion:** symbolically differentiated the real branch and checked
   \(v_g-1=\frac{\gamma}{2}(\alpha-1)\cos(\pi\alpha/2)k^{\alpha-2}\); evaluated the sign coefficient for \(\alpha=0.25,0.75,1.25,1.75\); verified the exact \(\alpha=1\) branch
   \(\omega_R=\sqrt{4k^2-\gamma^2}/2\) and \(v_g=2k/\sqrt{4k^2-\gamma^2}\).
3. **Laplace transfer asymptotics:** numerically inverted \(G_\alpha(s)\) with mpmath `invertlaplace` for \(\alpha=0.3,0.7,1.3,1.5,1.8\) at \(t=10^2,10^3,10^4\), and verified convergence to the coefficients in Theorem 4.2. Exact \(\alpha=1\) formula checked to absolute error \(<10^{-41}\); exact \(\alpha=2\) partial fractions printed.
4. **Stability and Hopf threshold:** argument-principle winding numbers in the right half-plane checked zero for \(\alpha=0.3,0.7,1,1.5,2,2.5,3\) at \(\gamma=1\), and for \(3<\alpha<4\) at \(0.8\gamma_c\) and \(1.2\gamma_c\), finding winding \(0\) and \(2\) respectively. The imaginary-axis residual at \(\gamma_c\) was \(<10^{-40}\) for \(\alpha=3.3,3.5,3.7\). For \(\alpha=4,\gamma=0.1\), winding was \(+2\).
5. **Tilt exponents:** symbolically differentiated the log-power expressions, confirming \(n_t=2(1-\alpha)/N>0\) for \(0<\alpha<1\) and the negative expression for \(1<\alpha<2\).
6. **Schwarzschild exponent:** symbolically checked \(\gamma_{\rm eff}=\gamma f^{\alpha/2-1}\) and printed the sign of \(\alpha/2-1\) across the sample orders.

All assertions passed (`ALL CHECKS PASSED`). These checks verify algebra/asymptotics of the model; they are not numerical relativity simulations and do not verify a fundamental nonlinear theory.

---

## 8. Open points

1. **Nonlinear covariant completion.** Is there a generally covariant nonlocal tensor action whose linear TT reduction is (1.10) and whose Bianchi identities hold off-shell, while avoiding the nonlinear-reparametrisation obstruction of Proposition 2.1? That would require a covariant Green kernel built from the full metric and a choice of clock; its constraint algebra and positivity remain open.
2. **All-\(k\) de Sitter tensor power spectrum.** Proposition 4.3 uses the exact superhorizon impulse asymptotics plus matched matching. A full fractional Volterra solution of the mode equation on de Sitter from Bunch–Davies initial data, including the horizon-crossing integral, would replace the matched coefficient by an exact function of \(k/H\) and \(\varepsilon_\alpha\).
3. **Schwarzschild quasinormal modes and branch-cut tails.** Equation (5.3) has not been solved here. For the exterior static frame, outgoing/ingoing boundary conditions and the zero-frequency branch cut should yield fractional modifications of Price-law tails and QNM shifts; the horizon divergence of Theorem 5.2 suggests that any regular horizon formulation must be defined in Eddington–Finkelstein/null memory coordinates, whose spectrum may not coincide.
4. **General FLRW histories.** Only exact de Sitter constant-\(H\) superhorizon dynamics and local high-\(k\) asymptotics were solved. For power-law or \(\Lambda\)CDM expansion \(H(t)\) varies, so no constant-coefficient Laplace reduction applies; a fractional-Bessel/asymptotic analysis is open.
5. **Anisotropic and rotating backgrounds.** The choice of time in Bianchi or Kerr spacetimes is less constrained by symmetry; frame dependence of fractional memory and its interaction with the ergosphere are open.
6. **Quantum and thermodynamic consistency.** Passive classical damping could correspond to hidden tensor degrees of freedom or open-system radiation, but unitarity, fluctuation–dissipation relations, and backreaction on the de Sitter horizon were not addressed.
7. **Alternative fractional operators.** Riesz, conformal fractional, Caputo with finite lower limit, and local fractional derivatives differ in causality, base-point dependence, and horizon scaling; results proved here are specific to the causal whole-line kernel (1.4)–(1.5).

---

### Verification files

- `verify.py`: executable symbolic/numerical verification script.
- `verification_output.txt`: saved output of `python3 verify.py` (all checks passed).
