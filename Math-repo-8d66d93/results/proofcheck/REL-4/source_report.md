# Fractional Maxwell media in relativistic hydrodynamics: passivity, dispersion, and causality obstructions

**Swarm `smy3daw2a`, member m1, direction d7.**

We study linearised special-relativistic viscous hydrodynamics with a hereditary constitutive law whose relaxation modulus is the fractional Maxwell (Scott--Blair/springpot) kernel
$$
\widehat G_\alpha(s)=\frac{\eta}{1+\tau^\alpha s^\alpha},\qquad \eta>0,\ \tau>0,\quad 0<\alpha<2,
$$
with the principal branch of $s^\alpha$.  The two physically distinct sectors of an isotropic relativistic fluid are the transverse shear mode and the longitudinal sound mode.  For both we obtain exact dispersion relations, a complete stability/instability and causality dichotomy, and explicit counterexamples.

The main conclusions are:

1. For $0<\alpha<1$ the kernel $G_\alpha$ is nonnegative, completely monotone, integrable with $\int_0^\infty G_\alpha=\eta$, and **passive** ($\operatorname{Re}\widehat G_\alpha(i\omega)>0$ for all $\omega>0$).  Both the shear and sound dispersion relations have all roots in $\operatorname{Re}s<0$ for $k\neq0$, yet the high-wavenumber phase velocity is unbounded and the shear Green function is nonzero outside every light cone.  Thus **passivity and stability of the memory kernel do not imply relativistic causality**.
2. For $\alpha=1$ the law is the Cattaneo/Israel--Stewart relaxation law.  The linearised systems are strictly hyperbolic; the exact characteristic speeds are $0,\pm v_L$ with
   $$
   v_L^2=c_s^2+\frac{\eta_L}{w\tau}\qquad(c=1),
   $$
   and $\pm v_T$ for shear with $v_T^2=\eta/(w\tau)$.  They are stable, and subluminality is equivalent to $v_L\le1$ (respectively $v_T\le1$).  Explicit parameter choices violate this bound even though $\alpha=1$.
3. For $1<\alpha<2$ the memory kernel is active at high frequency ($\operatorname{Re}\widehat G_\alpha(i\omega)<0$ for large $\omega$), and both sectors possess roots with $\operatorname{Re}s>0$ at high wavenumber; the fluid is linearly unstable.  For shear the growth rate is $O(k^{2/(1+\alpha)})$; for sound it is $O(k^{2-\alpha})$ around the sound cone.
4. A coordinate-time fractional constitutive law is not Lorentz covariant: under a boost the symbol $(s')^\alpha$ is replaced by $\gamma^\alpha(s'-iVk')^\alpha$.  We give an explicit scalar shear model in which the boosted rest-frame dispersion has a spurious nonzero root at $k'=0$ that the covariant material-derivative law forbids.

All statements **proved here** are indicated as theorems, propositions, lemmas or corollaries; classical or prior-project inputs are identified in Section 10 and in `references_source.md`.  Numerical checks are in `source_verify.py` and `source_verification_output.txt`.

---

## 1. Setup, conventions, and linearised equations

Units are $c=1$ unless explicitly restored.  Spacetime is Minkowski with $\eta_{\mu\nu}=\operatorname{diag}(-1,1,1,1)$ and signature $(-+++)$.  The fluid four-velocity satisfies $u_\mu u^\mu=-1$.  A perfect fluid has
$$
T^{\mu\nu}=(\varepsilon+p)u^\mu u^\nu+p\,\eta^{\mu\nu},
\qquad w:=\varepsilon+p>0,
\qquad c_s^2:=\left(\frac{\partial p}{\partial\varepsilon}\right)_{\!s}>0 .
$$
(The physical causal range is $0<c_s\le1$.)  The background is a homogeneous equilibrium at rest, $u^\mu=(1,0,0,0)$, $\varepsilon=\varepsilon_0$, $p=p_0$.  Linear perturbations are denoted $\delta\varepsilon$, $v^i=\delta u^i$, and viscous stresses $\pi^{ij}$ (traceless shear) and $\Pi$ (bulk/longitudinal).

We use causal memory kernels $G\in L^1_{\rm loc}(0,\infty)$ with Laplace transform
$$
\widehat f(s)=\int_0^\infty e^{-st}f(t)\,dt,\qquad \operatorname{Re}s>0,
$$
and Laplace--Fourier plane-wave modes $e^{st+ikx}$, for which $\partial_t\mapsto s$ and $\partial_x\mapsto ik$.  The principal power is
$$
s^\alpha=|s|^\alpha e^{i\alpha\arg s},\qquad -\pi<\arg s<\pi .
$$

### 1.1 Linearised energy--momentum equations

At first order around the rest state,
$$
\partial_t\,\delta\varepsilon+w\,\partial_i v^i=0,
\tag{1.1}
$$
$$
w\,\partial_t v^i+\partial_j(c_s^2\,\delta\varepsilon\,\delta^{ij}+\pi^{ij})=0
\tag{1.2}
$$
(for a barotropic perturbation $\delta p=c_s^2\delta\varepsilon$).  We consider the two standard sectors.

**Transverse shear.**  Take a wave vector along $x$, $\mathbf k=k\mathbf e_x$, and a transverse velocity $v_y$.  Then (1.1) decouples and the $y$-momentum equation is
$$
w\,\partial_t v_y+\partial_x\pi^{xy}=0.
\tag{1.3}
$$
For an isotropic linear viscoelastic fluid with shear relaxation modulus $G_T$,
$$
\pi^{xy}(t,x)=-\int_0^t G_T(t-s)\,\partial_x v_y(s,x)\,ds,
\tag{1.4}
$$
because the linear shear tensor component is $\sigma^{xy}=\tfrac12\partial_x v_y$ and $\pi^{xy}=-2G_T*\sigma^{xy}$.  (The factor conventions reduce to Newtonian $\pi^{xy}=-\eta\,\partial_xv_y$ when $G_T=\eta\delta_0$.)

**Longitudinal sound.**  Take $k$ along $x$ and $v=v_x$ and $\Pi=\pi^{xx}$.  Then
$$
\partial_t\delta\varepsilon+w\,\partial_x v=0,\qquad
w\,\partial_t v+\partial_x(c_s^2\delta\varepsilon)+\partial_x\Pi=0,
\tag{1.5}
$$
with longitudinal memory law $\Pi=-G_L*\partial_xv$; for shear viscosity $\eta_s$ and bulk viscosity $\zeta$, $\int G_L=4\eta_s/3+\zeta$ in the Newtonian limit.

### 1.2 General dispersion relations

Substituting a mode $e^{st+ikx}$ with a real spatial wave number $k\in\mathbb R\setminus\{0\}$ into (1.3)--(1.4) or (1.5) gives the exact master equations:
$$
\boxed{\ \text{shear:}\quad w\,s+k^2\widehat G_T(s)=0\ }
\tag{S}
$$
$$
\boxed{\ \text{sound:}\quad s^2+c_s^2k^2+\frac{k^2}{w}\,s\,\widehat G_L(s)=0\ }.
\tag{L}
$$
Equation (S) follows from $\pi^{xy}=-\widehat G_T(s)\,ik\,v_y$ inserted in $w s v_y+ik\pi^{xy}=0$; (L) follows by eliminating $\delta\varepsilon=-w\,ik\,v/s$ from (1.5).

### 1.3 The fractional Maxwell kernel

**Definition 1.1.**  For $\eta,\tau>0$ and $0<\alpha<2$, let $G_\alpha$ be the causal distribution/function determined by
$$
\widehat G_\alpha(s)=\frac{\eta}{1+\tau^\alpha s^\alpha},\qquad \operatorname{Re}s>0,
\tag{1.6}
$$
with the principal branch.  When $\int_0^\infty|G_\alpha|<\infty$ (in particular $0<\alpha<1$) it is a function on $(0,\infty)$; for $\alpha=1$,
$$
G_1(t)=\frac{\eta}{\tau}e^{-t/\tau}.
\tag{1.7}
$$
For $\alpha\in(0,1)$ this is the usual fractional Maxwell model (springpot in series with a dashpot; the relaxation modulus is a Mittag--Leffler function).  In the constitutive equation it is equivalent, for zero prehistory, to
$$
\left(1+\tau^\alpha\,{}^C D_{0+}^{\alpha}\right)\pi^{ij}=-2\eta\,\sigma^{ij}
$$
on the half line, with the Caputo derivative; the initial-data defect of Caputo versus Riemann--Liouville is separate from the dispersion calculation because we take the causal convolution (1.4) with zero prehistory as the primary definition.

When $c$ is restored, the dimensionless combinations below are $\eta/(w\tau)$ and $c_s/c$; see Section 9.

---

## 2. Kernel positivity, complete monotonicity, and passivity

**Proposition 2.1 (cut-plane representation for $0<\alpha<1$).**  Let $0<\alpha<1$.  Then for every $t>0$,
$$
G_\alpha(t)=\frac{\eta\,\tau^\alpha\sin(\pi\alpha)}{\pi}
\int_0^\infty
\frac{r^\alpha\,e^{-rt}}{1+2\tau^\alpha r^\alpha\cos(\pi\alpha)+\tau^{2\alpha}r^{2\alpha}}\,dr .
\tag{2.1}
$$
Consequently $G_\alpha(t)>0$, $G_\alpha$ is completely monotone:
$$
(-1)^n G_\alpha^{(n)}(t)\ge0\quad(n=0,1,2,\ldots),
\tag{2.2}
$$
and $\int_0^\infty G_\alpha(t)\,dt=\widehat G_\alpha(0)=\eta$.

*Proof.*  The denominator $1+\tau^\alpha s^\alpha$ has no zero in the cut plane $|\arg s|<\pi$ when $0<\alpha<1$, because a zero would require $s^\alpha=-\tau^{-\alpha}\in(-\infty,0)$, whose argument modulus is $\pi$ and hence $|\arg s|=\pi/\alpha>\pi$.  Deform the Bromwich contour to the two banks of the negative real axis.  Since $\widehat G_\alpha$ decays as $|s|\to\infty$ in the cut plane and is analytic there, the inversion formula gives
$$
G_\alpha(t)=-\frac1\pi\int_0^\infty e^{-rt}\operatorname{Im}\widehat G_\alpha(-r+i0)\,dr .
$$
With $(-r+i0)^\alpha=r^\alpha e^{i\pi\alpha}$,
$$
\widehat G_\alpha(-r+i0)=\frac{\eta}{1+\tau^\alpha r^\alpha e^{i\pi\alpha}},
\qquad
-\operatorname{Im}\widehat G_\alpha(-r+i0)
=\frac{\eta\tau^\alpha r^\alpha\sin(\pi\alpha)}
{1+2\tau^\alpha r^\alpha\cos(\pi\alpha)+\tau^{2\alpha}r^{2\alpha}},
$$
which yields (2.1).  Positivity follows from $\sin(\pi\alpha)>0$ and positivity of the denominator ($|1+\tau^\alpha r^\alpha e^{i\pi\alpha}|^2$).  Differentiation under the integral gives $(-1)^nG_\alpha^{(n)}(t)=\int r^n e^{-rt}\rho(r)\,dr\ge0$.  Finally $\int_0^\infty G_\alpha(t)dt=\widehat G_\alpha(0)=\eta$. $\square$

**Proposition 2.2 (high-frequency passivity dichotomy).**  Let $\omega>0$.  Then
$$
\operatorname{Re}\widehat G_\alpha(i\omega)
=\frac{\eta\left(1+\tau^\alpha\omega^\alpha\cos(\pi\alpha/2)\right)}
{\left|1+\tau^\alpha\omega^\alpha e^{i\pi\alpha/2}\right|^2}.
\tag{2.3}
$$
Hence:

(i) If $0<\alpha\le1$, then $\operatorname{Re}\widehat G_\alpha(i\omega)>0$ for every $\omega>0$.  Also $\widehat G_\alpha$ is positive real in the closed right half-plane: for $\operatorname{Re}s\ge0$, $\operatorname{Re}(1+\tau^\alpha s^\alpha)>0$ and $\operatorname{Re}\widehat G_\alpha(s)>0$.

(ii) If $1<\alpha<2$, then $\cos(\pi\alpha/2)<0$ and
$$
\operatorname{Re}\widehat G_\alpha(i\omega)<0
\quad\text{for all}\quad
\omega>\omega_c:=\left(\frac{-1}{\tau^\alpha\cos(\pi\alpha/2)}\right)^{1/\alpha}.
\tag{2.4}
$$

(iii) For $\alpha=2$, $\widehat G_2(s)=\eta/(1+\tau^2s^2)$ has poles at $s=\pm i/\tau$ and $\operatorname{Re}\widehat G_2(i\omega)=\eta/(1-\tau^2\omega^2)<0$ for $\omega>1/\tau$.

*Proof.*  Insert $s=i\omega=\omega e^{i\pi/2}$ into (1.6), so $s^\alpha=\omega^\alpha e^{i\pi\alpha/2}$; rationalising $1/(1+z)$ gives (2.3).  Claims (i)--(iii) are immediate from the signs of $\cos(\pi\alpha/2)$ and, for (i), from $|\arg s|\le\pi/2$ when $\operatorname{Re}s\ge0$ (for $0<\alpha<1$ this gives $\operatorname{Re}s^\alpha\ge0$; for $\alpha=1$, $\operatorname{Re}s\ge0$). $\square$

**Corollary 2.3 (work passivity).**  Let a sinusoidal shear rate $\theta(t)=\operatorname{Re}(\theta_0e^{-i\omega t})$ be applied to the kernel $G_\alpha$ in steady state, with stress $\pi=-\widehat G_\alpha(-i\omega)\theta$ (conjugate of $\widehat G_\alpha(i\omega)$ for real kernels).  The cycle-averaged power delivered by the stress is
$$
\mathcal P(\omega):=\lim_{T\to\infty}\frac1T\int_0^T(-\pi(t)\theta(t))\,dt
=\frac12|\theta_0|^2\operatorname{Re}\widehat G_\alpha(i\omega).
\tag{2.5}
$$
Thus $\mathcal P(\omega)>0$ for all frequencies when $0<\alpha\le1$ (passive/dissipative), while for $1<\alpha<2$ there are frequencies with $\mathcal P(\omega)<0$ (active).  In particular passivity is **not** a sufficient condition for a causal relativistic fluid: see Section 6.

---

## 3. Shear sector: stability, high-wavenumber asymptotics, and instability

Put $C:=\eta/w>0$.  For $G_\alpha$, the shear equation (S) becomes
$$
\tau^\alpha s^{\alpha+1}+s+Ck^2=0,
\qquad s\in\mathbb C\setminus(-\infty,0],\quad k\neq0 .
\tag{S$_\alpha$}
$$
(The factor $1+\tau^\alpha s^\alpha$ never vanishes in the cut plane for $0<\alpha<1$; for $\alpha>1$ its zeros give poles of $\widehat G_\alpha$, and substituting into (S$_\alpha$) at such a zero leaves $Ck^2=0$, so (S$_\alpha$) has no spurious roots from that factor.)

**Theorem 3.1 (stability for $0<\alpha\le1$).**  Let $0<\alpha\le1$, $\eta,\tau,w>0$ and $k\in\mathbb R\setminus\{0\}$.  Every root $s$ of (S$_\alpha$) in the principal cut plane satisfies $\operatorname{Re}s<0$.

*Proof.*  Write (S) in the form
$$
s=-\frac{\eta k^2}{w}\frac{1}{1+\tau^\alpha s^\alpha}.
\tag{3.1}
$$
If $\operatorname{Re}s\ge0$ and $s\ne0$, then $|\arg s|\le\pi/2$, hence $|\arg s^\alpha|\le\alpha\pi/2<\pi/2$ for $0<\alpha<1$ and $\operatorname{Re}s^\alpha\ge0$ for $\alpha=1$.  Therefore $\operatorname{Re}(1+\tau^\alpha s^\alpha)>0$, so $\operatorname{Re}\big[(1+\tau^\alpha s^\alpha)^{-1}\big]>0$.  The right side of (3.1) then has strictly negative real part, whereas $\operatorname{Re}s\ge0$, a contradiction.  If $s=0$, (S$_\alpha$) gives $Ck^2=0$, impossible. $\square$

**Theorem 3.2 (high-wavenumber dichotomy).**  Let $\beta:=1+\alpha$, let $k\in\mathbb R\setminus\{0\}$ (real), and put
$$
R(k):=\left(\frac{Ck^2}{\tau^\alpha}\right)^{1/\beta},\qquad C=\eta/w .
\tag{3.2}
$$

(a) If $0<\alpha<1$ (so $1<\beta<2$), equation (S$_\alpha$) has two roots $s_\pm(k)$ in the cut plane with
$$
s_\pm(k)=R(k)\,e^{\pm i\pi/\beta}+o(R(k))
\quad\text{as } |k|\to\infty,
\tag{3.3}
$$
and the corresponding roots have
$$
\operatorname{Re}s_\pm(k)
=R(k)\cos\!\Big(\frac{\pi}{\beta}\Big)(1+o(1))<0,
\qquad
\frac{|\operatorname{Im}s_\pm(k)|}{|k|}
=\left(\frac{C}{\tau^\alpha}\right)^{1/\beta}
|\sin(\pi/\beta)|\,|k|^{\frac{1-\alpha}{1+\alpha}}(1+o(1))\longrightarrow\infty .
\tag{3.4}
$$
Thus the phase velocity is unbounded (superluminal high-frequency propagation), even though all roots are damped.

(b) If $1<\alpha<2$ (so $2<\beta<3$), equation (S$_\alpha$) has two roots
$$
s_\pm(k)=R(k)e^{\pm i\pi/\beta}+o(R(k)),
\qquad
\operatorname{Re}s_\pm(k)
=R(k)\cos\!\Big(\frac{\pi}{\beta}\Big)(1+o(1))>0,
\tag{3.5}
$$
so the shear sector is linearly unstable at high wavenumber with growth rate
$\operatorname{Re}s_\pm(k)\asymp |k|^{2/(1+\alpha)}\to\infty$.

(c) At $\alpha=1$, (S$_\alpha$) is the quadratic
$$
\tau s^2+s+Ck^2=0,\qquad
s_\pm(k)=\frac{-1\pm\sqrt{1-4\tau Ck^2}}{2\tau}
=-\frac1{2\tau}\pm i\sqrt{\frac{C}{\tau}}\,|k|+o(1).
\tag{3.6}
$$
The high-wavenumber speed is the finite value $v_T:=\sqrt{C/\tau}=\sqrt{\eta/(w\tau)}$.

*Proof.*  For $0<\alpha<2$, $\alpha\ne1$, set $s=R(k)z$.  Using
$R^\beta=Ck^2/\tau^\alpha$, divide (S$_\alpha$) by $Ck^2$:
$$
z^\beta+1+\varepsilon(k)z=0,\qquad \varepsilon(k)=\frac{R(k)}{Ck^2}
=\frac{1}{(Ck^2)^{1-1/\beta}\tau^{\alpha/\beta}}\longrightarrow0 .
\tag{3.7}
$$
The limiting equation $z^\beta=-1$ has the two simple roots $z_\pm=e^{\pm i\pi/\beta}$ in the cut plane $|\arg z|<\pi$ (they are not on the cut because $\beta>1$).  Rouché's theorem on small disks around these roots, whose radii are kept fixed with $\varepsilon\to0$, gives the existence of roots $z_\pm(\varepsilon)=z_\pm+O(\varepsilon)$ and hence (3.3), (3.5).  For $\beta\in(1,2)$ the angle $\pi/\beta\in(\pi/2,\pi)$, so $\cos(\pi/\beta)<0$; for $\beta\in(2,3)$ the angle lies in $(0,\pi/2)$, so $\cos>0$.  Formula (3.4) follows by taking imaginary parts.  Part (c) is the quadratic formula. $\square$

For $0<\alpha<1$, the large-$k$ phase velocity
$|\operatorname{Im}s|/|k|\asymp |k|^{(1-\alpha)/(1+\alpha)}$ diverges; for $\alpha$ near $1$ the divergence is slow (exponent $(1-\alpha)/(1+\alpha)$), but it is unbounded for every fixed $\alpha<1$.  At $\alpha=1$ it collapses to the finite Cattaneo speed $v_T$.  For $\alpha\in(1,2)$ the same factor has positive real part, which is a genuine exponential instability, not merely rapid oscillation.

---

## 4. Longitudinal sound sector

Put $C:=\eta_L/w>0$.  For $G_\alpha$, equation (L) is
$$
\tau^\alpha s^{\alpha+2}+s^2+k^2\Big(c_s^2\tau^\alpha s^\alpha+C s+c_s^2\Big)=0,
\qquad k\neq0 .
\tag{L$_\alpha$}
$$
Equivalently
$$
\tau^\alpha s^\alpha\big(s^2+c_s^2k^2\big)+s^2+k^2(Cs+c_s^2)=0.
\tag{4.1}
$$

**Theorem 4.1 (stability for $0<\alpha\le1$).**  Let $0<\alpha\le1$, $c_s,\eta_L,w,\tau>0$, $k\in\mathbb R\setminus\{0\}$.  Every root of (L$_\alpha$) in the cut plane satisfies $\operatorname{Re}s<0$.

*Proof.*  Suppose $\operatorname{Re}s\ge0$.  If $s$ is real and $\ge0$, all terms in (L$_\alpha$) are nonnegative and the constant term is $c_s^2k^2>0$, so no root.  If $s=\sigma+i\omega$ with $\omega>0$ and $\sigma\ge0$, let $\theta=\arg s\in(0,\pi/2]$ (for $\sigma=0$, $\theta=\pi/2$).  For $\alpha\in(0,1]$,
$\alpha\theta\in(0,\pi/2]$, so $s^\alpha$ has nonnegative real part (positive unless $\alpha=1$ and $\operatorname{Re}s=0$) and strictly positive imaginary part.  Hence $g:=1+\tau^\alpha s^\alpha$ has $\operatorname{Im}g>0$ and $\arg g=:\varphi\in(0,\alpha\theta)$ (adding the positive real number $1$ reduces the argument below that of $\tau^\alpha s^\alpha$; for $\alpha\theta=\pi/2$ the same holds since $1$ makes the real part positive).  Therefore
$$
\arg\frac{s}{1+\tau^\alpha s^\alpha}=\theta-\varphi\in(0,\theta)\subset(0,\pi/2),
$$
so $\operatorname{Im}\big(s/g\big)>0$.  In (L) written as
$$
s^2+c_s^2k^2+Ck^2\frac{s}{1+\tau^\alpha s^\alpha}=0,
$$
the imaginary part is
$\operatorname{Im}s^2+Ck^2\operatorname{Im}(s/g)=2\sigma\omega+Ck^2\operatorname{Im}(s/g)>0$, contradiction.  For $\omega<0$, conjugate symmetry gives the same conclusion; $\omega=0$ was treated. $\square$

**Theorem 4.2 (sound high-wavenumber dichotomy).**  Here $k\in\mathbb R\setminus\{0\}$ is real.

(a) If $0<\alpha<1$, the roots with large $|k|$ obey the same leading asymptotics as in (3.3):
$$
s_\pm(k)=\left(\frac{Ck^2}{\tau^\alpha}\right)^{1/(1+\alpha)}
e^{\pm i\pi/(1+\alpha)}+o\!\left(|k|^{2/(1+\alpha)}\right),
\qquad C=\eta_L/w .
\tag{4.2}
$$
All other terms in (L$_\alpha$) are of lower order: with $s=O(k^{2/(1+\alpha)})$,
$s^2=O(k^{4/(1+\alpha)})$ and $k^2\tau^\alpha c_s^2s^\alpha=O(k^{2+2\alpha/(1+\alpha)})$ are both $o(|k|^{2(1+\alpha+1)/(1+\alpha)})$, while the leading terms are the balance of $\tau^\alpha s^{\alpha+2}$ and $Ck^2s$.  Hence again $\operatorname{Re}s_\pm<0$ and $|\operatorname{Im}s_\pm|/|k|\to\infty$.

(b) If $1<\alpha<2$, the two roots near the sound cone have the expansion
$$
s_\pm(k)=\pm i c_s|k|
+\frac{\eta_L}{2w\tau^\alpha c_s^\alpha}\,|k|^{2-\alpha}
e^{\pm i(2-\alpha)\pi/2}
+o(|k|^{2-\alpha}) .
\tag{4.3}
$$
Since $(2-\alpha)\pi/2\in(0,\pi/2)$, the real part of the correction is strictly positive:
$$
\operatorname{Re}s_\pm(k)\sim
\frac{\eta_L\cos\big((2-\alpha)\pi/2\big)}
{2w\tau^\alpha c_s^\alpha}\,|k|^{2-\alpha}>0 .
\tag{4.4}
$$
Thus the sound sector is also linearly unstable for $1<\alpha<2$.

*Proof.*  Part (a): with $R=(Ck^2/\tau^\alpha)^{1/(1+\alpha)}$ and $s=Rz$, divide by the common order $Ck^2R$; the leading equation is $z^{\alpha+2}+z=z(z^{\alpha+1}+1)=0$, whose nonzero roots are $z_\pm=e^{\pm i\pi/(1+\alpha)}$, and Rouché's theorem applies as in Theorem 3.2.  Part (b): put $s_0=\pm i c_s k$ and $s=s_0+\delta$.  Since $s_0^2+c_s^2k^2=0$,
$$
\tau^\alpha s_0^\alpha(s_0^2+c_s^2k^2)+s_0^2+k^2(Cs_0+c_s^2)
=Ck^2s_0=O(k^3).
$$
The derivative of the dominant term $\tau^\alpha s^\alpha(s^2+c_s^2k^2)$ at $s_0$ is
$2\tau^\alpha s_0^{\alpha+1}$, so the leading balance is
$$
2\tau^\alpha s_0^{\alpha+1}\delta+Ck^2s_0=0,
\qquad
\delta=-\frac{Ck^2s_0}{2\tau^\alpha s_0^{\alpha+1}}
=-\frac{C}{2\tau^\alpha s_0^\alpha}k^2 .
$$
With $s_0=\pm i c_s k=c_s k e^{\pm i\pi/2}$ this gives
$\delta=\frac{C}{2\tau^\alpha c_s^\alpha}k^{2-\alpha}e^{\mp i\alpha\pi/2}e^{\mp i\pi}$; rewriting the phase using $-(\alpha+2)\pi/2+2\pi=(2-\alpha)\pi/2$ gives (4.3) for the upper sign and its conjugate for the lower.  The discarded terms are $O(k^{2-\alpha})$ or smaller relative to the retained ones (explicitly, the ratio of $s^2$ to $Ck^2s_0$ is $O(1/k)$ and the ratio of the second-order $\delta$-terms to the linear term is $O(\delta/k)=O(k^{1-\alpha})\to0$; the $O(k^2\delta)$ term relative to the retained $O(k^{\alpha+1}\delta)$ is $O(k^{1-\alpha})\to0$).  Hence the expansion is consistent and Rouché's theorem in a disk of radius $Mk^{2-\alpha}$ around $s_0$ gives the asserted roots. $\square$

The sound sector therefore has the same qualitative order dichotomy as shear: fractional order below one is stable but has unbounded high-frequency speed; order above one is unstable (with a slower growth rate $k^{2-\alpha}$ because the sound wave itself dominates the real frequency).

**Theorem 4.3 (Cattaneo $\alpha=1$: exact characteristic speeds and causality threshold).**  Let $\alpha=1$ and $C=\eta_L/w$, $\tau>0$, $w>0$.  The linearised longitudinal system (1.5) with $\Pi=-(G_1*\partial_xv)$, $G_1=\eta_L e^{-t/\tau}/\tau$, is equivalent (for smooth solutions) to
$$
\partial_t\begin{pmatrix}\delta\varepsilon\\ v\\ \Pi\end{pmatrix}
+A\,\partial_x\begin{pmatrix}\delta\varepsilon\\ v\\ \Pi\end{pmatrix}
=
\begin{pmatrix}0\\0\\-\Pi/\tau\end{pmatrix},
\qquad
A=\begin{pmatrix}0&w&0\\ c_s^2/w&0&1/w\\ 0&\eta_L/\tau&0\end{pmatrix}.
\tag{4.5}
$$
The eigenvalues of $A$ are
$$
\lambda\in\left\{0,\ \pm v_L\right\},\qquad
v_L^2=c_s^2+\frac{\eta_L}{w\tau}.
\tag{4.6}
$$
The system is strictly hyperbolic, stable for $k\in\mathbb R\setminus\{0\}$ (all roots of its dispersion cubic
$\tau s^3+s^2+(c_s^2\tau+\eta_L/w)k^2s+c_s^2k^2=0$ have $\operatorname{Re}s<0$), and has finite propagation speed exactly $v_L$. At $k=0$ the cubic factors as $s^2(\tau s+1)$, so there is a neutral double root $s=0$; the strict negativity statement is therefore literal for $k\neq0$.  In units $c=1$, it is subluminal (causal in the sense of a finite characteristic speed $\le1$) iff
$$
c_s^2+\frac{\eta_L}{w\tau}\le1,
\tag{4.7}
$$
equivalently, restoring $c$,
$$
\left(\frac{c_s}{c}\right)^2+\frac{\eta_L}{w\tau}\le1,
\qquad\text{i.e.}\qquad
c_L^2:=c_s^2+\frac{\eta_L c^2}{w\tau}\le c^2 .
\tag{4.8}
$$

*Proof.*  The first-order system follows by using (1.5) to eliminate $\partial_t\delta\varepsilon,\partial_tv$ and the Cattaneo law $\tau\partial_t\Pi+\Pi=-\eta_L\partial_xv$.  Its characteristic polynomial is
$$
\det(\lambda I-A)=\lambda\left(\lambda^2-c_s^2-\frac{\eta_L}{w\tau}\right),
$$
computed directly (and verified symbolically in `source_verify.py`).  The three eigenvalues are real and distinct (since $c_s^2+\eta_L/(w\tau)>0$), so $A$ is diagonalisable over $\mathbb R$ and the first-order system is strictly hyperbolic; the lower-order relaxation term $-\Pi/\tau$ does not change the characteristic speeds.  The standard energy/characteristic energy estimate for a constant-coefficient strictly hyperbolic system gives finite propagation speed at most $\max|\lambda|=v_L$; the high-$k$ roots $s\approx\pm iv_Lk$ of the dispersion relation show that $v_L$ is attained, so it is exact.  Stability: the dispersion cubic is
$$
\tau s^3+s^2+\Big(c_s^2\tau+\frac{\eta_L}{w}\Big)k^2s+c_s^2k^2=0
$$
with all coefficients positive and the Routh--Hurwitz determinant
$a_2a_1-a_3a_0=(\eta_L/w)k^2>0$ (also visible from Theorem 4.1 with $\alpha=1$).  The shear Cattaneo system is similar and has characteristic speeds $\pm v_T$, $v_T^2=\eta/(w\tau)$. $\square$

**Corollary 4.4 (explicit superluminal Cattaneo counterexample).**  The condition (4.7) is not automatic.  With $c_s=1/2$, $\eta_L=1$, $w=1$, $\tau=1$ one has $v_L^2=1/4+1=5/4>1$, so $v_L=\sqrt5/2\approx1.118>1$: the $\alpha=1$ Cattaneo fluid is stable but has characteristic speed exceeding light.  With $\tau=10$ the same coefficients give $v_L^2=1/4+1/10=7/20<1$, subluminal.  For shear, $\eta=w=1,\tau=1/10$ gives $v_T=\sqrt{10}>1$.

---

## 5. Finite propagation versus Laplace growth: rigorous acausality for $0<\alpha<1$

The high-frequency phase-velocity divergence already signals failure of hyperbolicity.  We now prove directly that the shear fundamental solution has no compact support in any light cone.

Consider the shear system (1.3)--(1.4) on $\mathbb R_t\times\mathbb R_x$, with zero stress before $t=0$ and initial velocity $v(0,x)=\delta(x)$ (the fundamental solution; smooth compactly supported data are obtained by convolution).  Let $E(t,x)$ be this response.  Laplace transformation in $t$ and Fourier transformation in $x$ give
$$
\widehat E(s,k)=\frac{w}{w s+\widehat G_\alpha(s)k^2},\qquad \operatorname{Re}s>0.
\tag{5.1}
$$
For real $s>0$ and $G_\alpha$ with $0<\alpha<1$, $\widehat G_\alpha(s)>0$; hence the inverse spatial Fourier transform gives the exact formula
$$
\widehat E(s,x)
=\frac{w}{2\pi}\int_{\mathbb R}\frac{e^{ikx}}{w s+\widehat G_\alpha(s)k^2}\,dk
=\frac{\sqrt w}{2\sqrt{s\,\widehat G_\alpha(s)}}\,
\exp\!\left(-|x|\sqrt{\frac{w s}{\widehat G_\alpha(s)}}\right),
\qquad s>0,\ x\neq0 .
\tag{5.2}
$$
(Use $\int_{\mathbb R}e^{ikx}/(a+bk^2)\,dk=\pi e^{-|x|\sqrt{a/b}}/\sqrt{ab}$ for $a,b>0$.)

**Theorem 5.1 (no finite propagation speed for $0<\alpha<1$).**  Let $0<\alpha<1$, $\eta,\tau,w>0$, and let $E$ be the shear fundamental solution of (1.3)--(1.4) with $v(0,x)=\delta(x)$ and zero stress prehistory.  Then for every $c>0$ there is $x\ne0$ such that $E(t,x)\neq0$ for some $t$ with $0<t<|x|/c$.  Equivalently, the support of $E$ is not contained in the forward cone $\{(t,x):t\ge |x|/c\}$ for any finite $c$.

*Proof.*  First note that $E(t,x)$ is of exponential order in $t$ for fixed $x$: the Bromwich integral for the inverse Laplace transform may be taken on a fixed line $\operatorname{Re}s=\sigma_0>0$. For $0<\alpha<1$ the only singularity of the integrand in $\operatorname{Re}s\ge0$ is the branch point at $s=0$; along the vertical line $s=\sigma_0+iy$, the representation (5.2) gives $\sqrt{ws/\widehat G_\alpha(s)}\sim \sqrt{w\tau^\alpha/\eta}\,s^{(1+\alpha)/2}$, whose real part grows like $|y|^{(1+\alpha)/2}\cos((1+\alpha)\pi/4)>0$ as $|y|\to\infty$. Hence the Laplace integral converges absolutely and yields $|E(t,x)|\le C_xe^{\sigma_0t}$ for $t\ge0$ (equivalently, all shear poles have $\operatorname{Re}s<0$ by Theorem 3.1).  Suppose for contradiction that $E(t,x)=0$ for $0<t<|x|/c$ for some $c>0$ and all $x$.  Then for $s>\max(\sigma_0,0)$,
$$
\widehat E(s,x)=\int_0^\infty e^{-st}E(t,x)\,dt
=\int_{|x|/c}^\infty e^{-st}E(t,x)\,dt,
$$
so
$$
|\widehat E(s,x)|\le \frac{C_x}{s-\sigma_0}e^{-(s-\sigma_0)|x|/c},
\tag{5.3}
$$
and therefore $\limsup_{s\to+\infty}\frac1s\log|\widehat E(s,x)|\le-|x|/c<0$ for $x\neq0$.

On the other hand, as $s\to+\infty$, $\widehat G_\alpha(s)=\eta\tau^{-\alpha}s^{-\alpha}(1+O(s^{-\alpha}))$, so
$$
\sqrt{\frac{w s}{\widehat G_\alpha(s)}}
=\sqrt{\frac{w\tau^\alpha}{\eta}}\;s^{(1+\alpha)/2}\bigl(1+\tfrac12\tau^{-\alpha}s^{-\alpha}+O(s^{-2\alpha})\bigr),
\qquad
\frac{1+\alpha}{2}<1 .
\tag{5.4}
$$
Inserting this into (5.2), the algebraic prefactor is $s^{(\alpha-1)/2}$ (up to a nonzero constant) and
$$
\log|\widehat E(s,x)|
=-|x|\sqrt{\frac{w\tau^\alpha}{\eta}}\,s^{(1+\alpha)/2}
-\frac{|x|}{2}\sqrt{\frac{w\tau^\alpha}{\eta}}\,\tau^{-\alpha}s^{(1-\alpha)/2}
+\frac{\alpha-1}{2}\log s+O(1)+O\bigl(s^{(1-3\alpha)/2}\bigr)
\qquad (s\to+\infty,\ x\ne0).
\tag{5.5}
$$
Hence $\frac1s\log|\widehat E(s,x)|\to0$, contradicting (5.3).  Therefore no finite $c$ works. $\square$

**Remark 5.2 (contrast with $\alpha=1$).**  At $\alpha=1$, $\widehat G_1(s)=\eta/(1+\tau s)$, and
$\sqrt{w s/\widehat G_1(s)}=\sqrt{w\tau/\eta}\,s+O(1)$.  Thus (5.2) has a linear exponential factor $\exp(-|x|s/v_T)$ with $v_T=\sqrt{\eta/(w\tau)}$, corresponding to a sharp wavefront at $t=|x|/v_T$, in agreement with the characteristic speed in Section 4.  For $0<\alpha<1$ the exponent $s^{(1+\alpha)/2}$ is sublinear, producing an immediate nonlocal tail at every $x$: the memory kernel is passive and causal as a constitutive operator, but the resulting fluid equations are **acausal** in the relativistic sense.  For $1<\alpha<2$ the exponent in (5.4) is superlinear, but this regime is already ruled out by the high-wavenumber instability of Theorems 3.2 and 4.2.

---

## 6. Preferred-frame anomaly of coordinate-time fractional laws

Relativity forbids a preferred time coordinate.  The causal convolution law (1.4) in the fluid rest frame must, in a general frame, be written with the **comoving proper-time/material derivative** along the fluid flow, not with the laboratory coordinate time.  For a fluid with background four-velocity $U^\mu$, the material derivative is
$$
D:=U^\mu\partial_\mu .
\tag{6.1}
$$
It is a Lorentz scalar.  For the fractional law the natural covariant replacement of $1+\tau^\alpha\partial_t^\alpha$ is therefore $1+\tau^\alpha D^\alpha$ (or a properly defined convolution along the fluid worldlines); the laboratory-time operator $\partial_t^\alpha$ is not a scalar.

**Lemma 6.1 (boost symbol).**  Let $S'$ be the fluid rest frame and let $S$ be the frame obtained by a boost
$$
t=\gamma(t'+Vx'),\qquad x=\gamma(x'+Vt'),\qquad \gamma=(1-V^2)^{-1/2},
\tag{6.2}
$$
so that the fluid has velocity $+V$ along $x$ in $S$.  Then
$$
\partial_t=\gamma(\partial_{t'}-V\partial_{x'}),
\qquad
\partial_x=\gamma(\partial_{x'}-V\partial_{t'}),
\tag{6.3}
$$
and on a plane wave $e^{s't'+ik'x'}$ the symbols are
$$
\partial_t\longmapsto \gamma(s'-iVk'),\qquad
\partial_{t'}\longmapsto s',\qquad
D\longmapsto s'
\tag{6.4}
$$
(the last identity uses $U\cdot\partial=\gamma(\partial_t+V\partial_x)$ and (6.3)).  Consequently, for the principal fractional power,
$$
\big(\partial_t^\alpha\big)_{\text{symbol}}
=\gamma^\alpha(s'-iVk')^\alpha,
\qquad
\big(\partial_{t'}^\alpha\big)_{\text{symbol}}
=(s')^\alpha .
\tag{6.5}
$$
For $V\ne0$ and $\alpha>0$ these symbols are not equal; e.g. at $k'=0,s'>0$ their ratio is $\gamma^\alpha\ne1$.  For $\alpha\in(0,1)$ the nonlinearity of the branch makes the difference non-polynomial; for $\alpha=1$ it is a linear mixing with $\partial_{x'}$.

*Proof.*  Chain rule from (6.2); the material derivative identity is
$\gamma(\partial_t+V\partial_x)=\gamma^2[(\partial_{t'}-V\partial_{x'})+V(\partial_{x'}-V\partial_{t'})]=\gamma^2(1-V^2)\partial_{t'}=\partial_{t'}$. $\square$

**Proposition 6.2 (no covariant law with coordinate time).**  In a special-relativistic constitutive law the only first-order differential operator along the fluid flow that is a Lorentz scalar is the material derivative $D=U^\mu\partial_\mu$, up to an overall scalar multiple and zero-order terms.  On the plane wave $e^{s't'+ik'x'}$ of Lemma 6.1 its symbol is $s'$, independent of the boost parameter $V$.  Replacing $D$ by the laboratory coordinate derivative $\partial_t$ inserts the symbol $\gamma(s'-iVk')$ and a fractional power inserts $\gamma^\alpha(s'-iVk')^\alpha$.  This is not the same as $(s')^\alpha$ for $V\ne0$, and it is not a function of the scalar $k\cdot U=s'$ alone (it depends separately on the direction of $\mathbf k'$ relative to the boost).  Hence no Poincaré-covariant constitutive law can reduce to a coordinate-time fractional law in more than one inertial frame; any law using $\partial_t^\alpha$ singles out the frame $S$.

*Counterexample 6.3 (explicit spurious root).*  Consider the scalar transverse shear model in the laboratory frame $S$ for a fluid moving with velocity $V$, replacing in the constitutive law the material derivative by the coordinate derivative:
$$
w\,\partial_t v+\partial_x\pi=0,\qquad
\big(1+\tau^\alpha\partial_t^\alpha\big)\pi=-\eta\,\partial_x v .
\tag{6.6}
$$
(We omit the advective term in the first equation for the simplest scalar test; the anomaly already lies in the constitutive operator.)  Fourier--Laplace transforming in $S$ gives
$$
w s+\frac{\eta k^2}{1+\tau^\alpha s^\alpha}=0.
\tag{6.7}
$$
Express this equation in the rest-frame variables $(s',k')$ using (6.4): $s=\gamma(s'-iVk')$, $k=\gamma(k'+iVs')$.  At $k'=0$, writing $y=s'>0$, (6.7) becomes
$$w\gamma y+\frac{\eta(-\gamma^2V^2y^2)}{1+\tau^\alpha(\gamma y)^\alpha}=0
\quad\Longleftrightarrow\quad
w\gamma=
\frac{\eta\gamma^2V^2\,y}{1+\tau^\alpha\gamma^\alpha y^\alpha}.
\tag{6.8}$$
For $0<\alpha<1$, the right side is continuous in $y\ge0$, vanishes at $y=0$ and tends to $+\infty$ as $y\to\infty$; hence there exists a positive root $y>0$ for every $V\ne0$.  For example, with $\gamma=2$ ($V=\sqrt3/2$), $\alpha=1/2$, $w=\eta=\tau=1$, the root is exactly $y=2$.  In contrast, the covariant rest-frame equation at $k'=0$ is simply $w s'=0$, whose only root is $s'=0$.  Thus the coordinate-time law has a spurious growing homogeneous mode and is not the boost of the covariant law.

*(Note: the fact that the transformed wave number $k=\gamma(k'+iVs')$ is complex for real $s',k'$ is standard for a complex-frequency dispersion relation; the algebraic discrepancy at $k'=0$ already proves non-invariance of the constitutive operator.)*

**Remark 6.4 (proper-time fractional operators and initial hypersurfaces).**  Even a properly defined Caputo derivative ${}^C D_\tau^\alpha$ along a fluid worldline depends on the chosen initial proper time (or initial Cauchy hypersurface); under a boost the initial hypersurface changes, so covariance must be formulated together with the transformation of the initial data.  This is a separate data-covariance issue from the operator anomaly above and is listed as open in Section 8.

---

## 7. Counterexample gallery and order summary

| # | Model/parameters | Exact statement | Consequence |
|---|---|---|---|
| C1 | $0<\alpha<1$, e.g. $\alpha=1/2$, $\eta=\tau=w=1$ | $G_\alpha>0$, completely monotone, $\operatorname{Re}\widehat G_\alpha(i\omega)>0$ (Prop. 2.1--2.2); all shear/sound roots $\operatorname{Re}s<0$ (Thm. 3.1, 4.1); yet (5.2)--(5.5) has exponent $s^{(1+\alpha)/2}$ with $(1+\alpha)/2<1$ | **Passive, stable, causally responding kernel with acausal fluid equations** (no finite propagation speed) |
| C2 | $\alpha=1$, $c_s=1/2,\eta_L=w=1,\tau=1$ | $v_L^2=1/4+1=5/4>1$ (Thm. 4.3) | Stable Cattaneo fluid with superluminal characteristic speed; subluminal requires (4.7) |
| C3 | $1<\alpha<2$, e.g. $\alpha=3/2$, $\eta=\tau=w=1$ | $\operatorname{Re}\widehat G_\alpha(i\omega)<0$ for $\omega>\omega_c$ (Prop. 2.2); shear roots $\operatorname{Re}s\sim R\cos(\pi/(1+\alpha))>0$ (Thm. 3.2); sound roots $\operatorname{Re}s\sim \mathrm{const}\,k^{2-\alpha}>0$ (Thm. 4.2) | Active high-frequency kernel and linear instability in both sectors |
| C4 | coordinate-time fractional law (6.6), $V\ne0$, $0<\alpha<1$ | transformed rest dispersion at $k'=0$ has a positive root (6.8), e.g. $s'=2$ for $\gamma=2,\alpha=1/2$; covariant law has only $s'=0$ | **Naive covariantization fails**: preferred frame and spurious mode |
| C5 | $\alpha\to0^+$ at fixed nonzero real $k$ | $\widehat G_\alpha\to\eta/2$, Newtonian shear dispersion $s=-\eta k^2/(2w)+o(k^2)$ (sequential limit; for fixed $\alpha>0$ the small-$k$ shear root is $s=-\eta k^2/w+o(k^2)$) | Parabolic infinite speed; shows $\alpha=1$ is the finite-speed endpoint of the stable range |

For the sound sector the high-frequency phase velocity for $0<\alpha<1$ is given by (4.2) with $C=\eta_L/w$; its divergence is the same power $|k|^{(1-\alpha)/(1+\alpha)}$ as in (3.4).  The order $\alpha=1$ is therefore a sharp threshold for **both** sectors: below $1$ the model is passive and stable but acausal; at $1$ it can be causal if the explicit viscosity/relaxation bound holds; above $1$ it is active and unstable.

---

## 8. What remains open

1. **Nonlinear well-posedness and covariance.**  We treated linear perturbations around equilibrium.  A nonlinear Poincaré-covariant constitutive law requires a proper-time convolution along fluid worldlines and an initial hypersurface; its well-posedness, shock formation and global existence for fractional memory are not established here.
2. **Sharp characterization of causal passive kernels.**  We classified the one-parameter fractional Maxwell family $G_\alpha$.  For general passive kernels $G$, a complete characterization of those yielding finite propagation speed in the coupled relativistic fluid is open.  Our Laplace exponent criterion suggests that high-frequency decay $\widehat G(s)\sim A s^{-\beta}$ needs $\beta=1$ for a nonzero finite front speed, but kernels with oscillatory or non-power high-frequency behaviour require a separate analysis.
3. **Other sectors and full 3+1D modes.**  We considered the transverse shear and longitudinal sound sectors, which exhaust the linear modes of an isotropic fluid in the rest frame.  Rotating backgrounds, anisotropic stresses, magnetic fields and nonlinear coupling of bulk and shear relaxation kernels remain.
4. **Fractional-order thermodynamics.**  Whether the active kernel for $1<\alpha<2$ can be reinterpreted by adding a free energy/storage term (as in the prior work on non-CM passive kernels) or necessarily violates the second law in a relativistic setting is not decided here; the average-work criterion (2.5) is only one of the admissible passivity tests.
5. **Proper-time Caputo versus Riemann--Liouville initial data in a boosted Cauchy problem.**  The reconciliation of the nonzero lower limit/base point of Caputo derivatives with boost covariance and the transformation of initial data is open (Remark 6.4).
6. **Extensions to kinetic theory and stochastic subordination.**  Connecting the fractional Maxwell fluid to a microscopic relativistic kinetic equation or to stable-subordinated dynamics is outside the present linear hydrodynamic analysis.

---

## 9. Dimensional bookkeeping

We set $c=1$ throughout.  Restoring $c$ in the Cattaneo characteristic speeds gives
$$
v_T^2=c^2\frac{\eta}{w\tau},\qquad
v_L^2=c_s^2+c^2\frac{\eta_L}{w\tau},
\tag{9.1}
$$
because $\eta/(w\tau)$ is dimensionless ($\eta$ has units Pa$\cdot$s, $w$ Pa, $\tau$ s) and $c_s$ is a speed.  Thus the subluminal conditions are $\eta/(w\tau)\le1$ (shear) and $(c_s/c)^2+\eta_L/(w\tau)\le1$ (sound).  The fractional order $\alpha$ is dimensionless; the scale $\tau$ carries the time unit and appears in the combinations $(\tau s)^\alpha$ and $\tau^\alpha s^\alpha$, so the dispersion equations (S$_\alpha$), (L$_\alpha$) are dimensionally consistent after dividing (S) by $w$ etc.  The cut-plane integral (2.1) has $\rho(r)\,$ with $r$ having units of inverse time: $[G]=[\eta/\tau]$, as required.

---

## 10. Sources and status

Classical inputs used: special-relativistic perfect-fluid stress-energy tensor and linearisation (Landau--Lifshitz fluid mechanics); Cattaneo and Israel--Stewart relaxation hydrodynamics; fractional Maxwell/Scott--Blair viscoelasticity (Mainardi; Bagley--Torvik).  Prior accepted project inputs used: the survey warnings on dimensional bookkeeping and on the non-uniqueness of coordinate-directed fractional vector calculus; the Sonine-kernel/Laplace/complete-monotonicity results of the Open Problems 7.2 and 7.3 volumes; and the work-passivity/positive-real criteria in the friction findings.  The results numbered Proposition 2.1--2.2, Corollary 2.3, Theorems 3.1--3.2, 4.1--4.3, Corollary 4.4, Theorem 5.1, Lemma 6.1, Proposition 6.2 and Counterexample 6.3 are proved in this report.  No literature-priority claim is made; web search was unavailable during this investigation, so classical attribution is limited to standard textbook/known results and the local project files.  Numerical identities and root checks are reproducible with `python3 source_verify.py > source_verification_output.txt`.
