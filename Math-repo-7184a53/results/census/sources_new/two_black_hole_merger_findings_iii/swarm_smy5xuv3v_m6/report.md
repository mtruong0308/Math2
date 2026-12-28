# Distributional curvature, Israel strut stress and integrated energies of the static two-rod Weyl family

**Member:** m6 (swarm `smy5xuv3v`). **Scope:** exact distributional geometry of the inter-rod conical strut of the neutral Israel–Khan/Bach–Weyl two-rod vacuum family and of its charged Harrison deformation; exact Einstein/Israel stress-energy, energy conditions, and integrated Killing/proper/Komar energy identities. The target is exact closed-form and distributional mathematics, not dynamics.

Status key: (A) archived input quoted with path; (P) proved in this report; (C) deterministic symbolic/high-precision verification in `verify.py` $\to$ `verify_output.txt`; (L) elementary classical tool used with a self-contained proof.

---

## 1. Setting, conventions and archived inputs

Use $G=c=1$ and the static axisymmetric Weyl metric
$$ds^2=-e^{2U}dt^2+e^{-2U}\big[e^{2\gamma}(d\rho^2+dz^2)+\rho^2d\varphi^2\big],
\qquad \rho>0,\quad \varphi\sim\varphi+2\pi . \tag{1.1}$$
The two horizon rods are
$$I_1=[-d/2-2m_1,-d/2],\qquad I_2=[d/2,d/2+2m_2],\qquad m_1,m_2,d>0,\quad M:=m_1+m_2, \tag{1.2}$$
and the neutral seed potential is $U_0=U_{I_1}+U_{I_2}$, where for a rod $[a,b]$ of half-length $m=(b-a)/2$,
$$U_{[a,b]}(\rho,z)=\frac12\ln\frac{R_a+R_b-(b-a)}{R_a+R_b+(b-a)},\qquad R_c:=\sqrt{\rho^2+(z-c)^2}. \tag{1.3}$$
$\gamma_0$ is the Weyl function normalized by $\gamma_0\to0$ on the outer axis. The **gap strut worldsheet** is the two-dimensional Lorentzian submanifold
$$\mathcal S:=\{(t,\rho=0,z,\varphi):\ t\in\mathbb R,\ -d/2<z<d/2\}. \tag{1.4}$$
We exclude the two inner horizon poles $z=\pm d/2$ from $\mathcal S$; corner terms at those poles are a separate horizon-conical-point question and are not claimed here.

**Archived inputs (A).** From `results/gr_findings/d1_two_rod/report.md` (and its `derive_two_rod.py`/`symbolic_audit.txt`) we quote exactly the following identifications (their $m_i$ are our neutral rod masses):
$$e^{\gamma_{\rm gap}}
=\frac{d(d+2M)}{(d+2m_1)(d+2m_2)}<1,\qquad
\frac{\Delta\varphi}{2\pi}=e^{-\gamma_{\rm gap}}=: \varepsilon=1+4P,\qquad
P:=\frac{m_1m_2}{d(d+2M)}>0, \tag{1.5a}$$
$$T_{\rm strut}=-P,\qquad
\ell:=\frac{d^2(d+2M)}{(d+2m_1)(d+2m_2)}=d\,e^{\gamma_{\rm gap}}=\frac{d}{1+4P}=\frac{d}{\varepsilon}, \tag{1.5b}$$
$$\ell P=\frac{m_1m_2\,d}{(d+2m_1)(d+2m_2)}=\frac{d-\ell}{4}>0. \tag{1.5c}$$
Here $\Delta\varphi$ is the total azimuthal angle around the strut. Also archived in the same report are the horizon areas, temperatures, individual Smarr relations $2T_{H,i}S_i=m_i$, and the differential first law. We do not re-prove those formulas.

From `results/two_black_hole_merger_findings/swarm_smy5vhd3f_m2/report.md` (Theorem 3(1)) we quote only the horizon Gauss–Bonnet identity
$$\int_{H_i\setminus\{p_i\}}K_i\,dA=4\pi+8\pi P=2\pi(1+\varepsilon)=2\pi+\Delta\varphi , \tag{1.6}$$
used once as a consistency corollary in §4 (Corollary 2).

From `results/two_black_hole_merger_findings/swarm_smy5jvgwv_m7/report.md` (Theorem 1 and §4) we quote the charged Harrison family
$$e^{2U}=\frac{y}{(A-By)^2},\qquad \Phi=\frac{k(1-y)}{A-By},\qquad \gamma=\gamma_0,
\qquad y:=e^{2U_0}, \tag{1.7a}$$
with $A=\cosh^2(\alpha/2)$, $B=\sinh^2(\alpha/2)$, $A-B=1$, $k=SC=\frac12\sinh\alpha$, physical masses $m_i>0$, $v=\tanh\alpha$, $\sigma=\sqrt{1-v^2}\in(0,1]$, seed masses $\mu_i=\sigma m_i$, $M_0=\sigma M$. In particular the strut angle is unchanged from the seed and
$$P_{\rm ch}=\frac{\sigma^2m_1m_2}{d(d+2\sigma M)}>0,\qquad
\ell_{\rm ch}=\frac{d^2(d+2\sigma M)}{(d+2\sigma m_1)(d+2\sigma m_2)},\qquad
\frac{\Delta\varphi}{2\pi}=e^{-\gamma_{\rm gap}}=1+4P_{\rm ch}. \tag{1.7b}$$
All formulas below are written first for the neutral family; the charged replacement is stated in §5.

---

## 2. Local geometry of the strut

Put $y:=z+d/2$, so that $z\in(-d/2,d/2)$ is equivalent to $y\in(0,d)$.

### Lemma 1 (exact gap potential and evenness)

On the gap axis,
$$e^{2U_0(0,z)}=\frac{y(d-y)}{(y+2m_1)(d+2m_2-y)}\in(0,1),\qquad z=y-\frac d2, \tag{2.1}$$
hence $U_0(0,z)<0$ and
$$e^{-U_0(0,z)}=\sqrt{\frac{(y+2m_1)(d+2m_2-y)}{y(d-y)}}>1. \tag{2.2}$$
Moreover $U_0$ and $\gamma_0$ are even in $\rho$ near the gap axis:
$$\partial_\rho U_0(0,z)=\partial_\rho\gamma_0(0,z)=0,\qquad \gamma_0(0,z)=\gamma_{\rm gap}. \tag{2.3}$$

**Proof.** For $z$ in the gap, $z$ lies to the right of rod $1$ and to the left of rod $2$. From (1.3),
$$e^{2U_{I_1}}=\frac{z+d/2}{z+d/2+2m_1}=\frac{y}{y+2m_1},\qquad
e^{2U_{I_2}}=\frac{d/2-z}{d/2+2m_2-z}=\frac{d-y}{d+2m_2-y}, \tag{2.4}$$
whose product is (2.1). The denominator minus numerator is
$$(y+2m_1)(d+2m_2-y)-y(d-y)
=2m_1(d+2m_2-y)+2m_2y>0, \tag{2.5}$$
so (2.1) lies in $(0,1)$ and $U_0<0$. Since every $R_c=\sqrt{\rho^2+(z-c)^2}$ is even in $\rho$ at fixed $z$, $U_0$ is even; hence $U_{0,\rho}(0,z)=0$. The cross-term Weyl equation gives $\gamma_{12,\rho}=2\rho(U_{1,\rho}U_{2,\rho}-U_{1,z}U_{2,z})=O(\rho)$ near the axis, while each single-rod $\gamma_i=0$ on the axis outside its own rod; therefore $\gamma_{0,\rho}(0,z)=0$ and $\gamma_0(0,z)$ is constant on each connected axis interval outside the rods. On the gap this constant is the archived $\gamma_{\rm gap}$ of (1.5a). $\square$

### Proposition 1 (totally geodesic conical worldsheet)

The induced metric on $\mathcal S$ is
$$q_{ab}dx^adx^b=-e^{2U_g(z)}dt^2+e^{2(\gamma_{\rm gap}-U_g(z))}dz^2,
\qquad U_g(z):=U_0(0,z). \tag{2.6}$$
The second fundamental form of $\mathcal S$ in the four-dimensional spacetime vanishes identically:
$$K_{ab}=0\qquad\text{on }\mathcal S. \tag{2.7}$$
In the normal two-plane orthogonal to the Killing directions $\partial_t,\partial_z$, the proper radial distance $r$ and the circumference $2\pi R_{\rm circ}$ satisfy
$$r=\int_0^\rho e^{\gamma-U}\,d\rho'=e^{\gamma_{\rm gap}-U_g(z)}\rho\big(1+O(\rho^2)\big), \tag{2.8}$$
$$2\pi R_{\rm circ}=2\pi\rho e^{-U(0,z)}\big(1+O(\rho^2)\big)
=2\pi\rho e^{-U_g(z)}\big(1+O(\rho^2)\big), \tag{2.9}$$
so that
$$\lim_{\rho\to0^+}\frac{2\pi R_{\rm circ}}{r}=2\pi e^{-\gamma_{\rm gap}}=2\pi\varepsilon. \tag{2.10}$$
Thus $\mathcal S$ has a conical singularity of total angle $\Delta\varphi=2\pi\varepsilon$ in its two-dimensional normal plane. Higher-order terms in the normal metric are even in $\rho$ and smooth; they contribute no distributional curvature.

**Proof.** The metric is block diagonal in $(t,z)$ and $(\rho,\varphi)$ at $\rho=0$. A unit normal in the radial direction is $n=e^{U-\gamma}\partial_\rho$. Since $g_{ab}$ for $a,b\in\{t,z\}$ is even in $\rho$ by Lemma 1,
$$K_{ab}=\frac12 n(g_{ab})\big|_{\rho=0}
=\frac12 e^{U_g-\gamma_{\rm gap}}\partial_\rho g_{ab}(0,z)=0. \tag{2.11}$$
Formula (2.8) is the definition of proper distance along the radial normal geodesic at fixed $(t,z)$; the expansion uses $U=U_g+O(\rho^2)$, $\gamma=\gamma_{\rm gap}+O(\rho^2)$. The circumference is $2\pi\sqrt{g_{\varphi\varphi}}=2\pi\rho e^{-U}$, giving (2.9)–(2.10). $\square$

---

## 3. Distributional curvature and Israel stress-energy

Let $\mathrm{dvol}_4$ be the four-dimensional volume element and $\mathrm{dvol}_{\mathcal S}=\sqrt{|\det q|}\,dt\,dz=e^{\gamma_{\rm gap}}dt\,dz$. Define the invariant Dirac distribution $\delta_{\mathcal S}$ supported on $\mathcal S$ by
$$\int_M f\,\delta_{\mathcal S}\,\mathrm{dvol}_4
=\int_{\mathcal S} f|_{\mathcal S}\,\mathrm{dvol}_{\mathcal S}
\qquad\text{for all }f\in C^\infty_0(M). \tag{3.1}$$
Let $q_{\mu\nu}$ denote the tangential projector onto $T\mathcal S$ (equal to $q_{ab}$ on $\mathcal S$ and zero on normal vectors), and let
$$h_{\mu\nu}:=g_{\mu\nu}-q_{\mu\nu} \tag{3.2}$$
be the projector onto the two-dimensional normal plane.

### Lemma 2 (distributional curvature of a two-dimensional cone)

Let $(C_\varepsilon,g_C)$ be the flat cone $g_C=dr^2+\varepsilon^2r^2d\varphi^2$, $0\le\varphi<2\pi$, $\varepsilon>0$. With the normalization (3.1) in two dimensions,
$$R_C^{\rm dist}=4\pi(1-\varepsilon)\,\delta_0,\qquad
R_{ABCD}^{C,\rm dist}=2\pi(1-\varepsilon)
\big(h_{AC}h_{BD}-h_{AD}h_{BC}\big)\delta_0. \tag{3.3}$$

**Proof.** Smooth the cone by metrics $g_\delta=dr^2+f_\delta(r)^2d\varphi^2$ with $f_\delta(r)=r$ near $r=0$, $f_\delta(r)=\varepsilon r$ for $r\ge\delta$, and $f_\delta$ smoothly interpolating with $f_\delta'(0)=1$, $f_\delta'(\infty)=\varepsilon$. Its Gaussian curvature is $K_\delta=-f_\delta''/f_\delta$ and the area element is $f_\delta\,dr\,d\varphi$. Hence
$$\int R_\delta\,dA=-4\pi\int_0^\infty f_\delta''(r)\,dr
=4\pi(1-\varepsilon), \tag{3.4}$$
independent of $\delta$; for any test function $\psi$, integration by parts gives
$\int R_\delta\psi\,dA\to4\pi(1-\varepsilon)\psi(0)$, proving the first identity. In two dimensions $R_{ABCD}=K(g_{AC}g_{BD}-g_{AD}g_{BC})=(R/2)(\cdots)$, and multiplication by the smooth projectors is legitimate distributionally, giving the second. $\square$

### Theorem 1 (distributional Riemann, Ricci, Einstein and Israel stress tensors)

For the neutral two-rod spacetime (1.1)–(1.3), away from $\mathcal S$ the metric is smooth and vacuum. Its distributional curvature supported on $\mathcal S$ is, with $\varepsilon=e^{-\gamma_{\rm gap}}=1+4P$,
$$\boxed{\ R_{\mu\nu\rho\sigma}^{\rm dist}
=2\pi(1-\varepsilon)\big(h_{\mu\rho}h_{\nu\sigma}-h_{\mu\sigma}h_{\nu\rho}\big)\delta_{\mathcal S}\ } \tag{3.5}$$
$$\boxed{\ R_{\mu\nu}^{\rm dist}=2\pi(1-\varepsilon)\,h_{\mu\nu}\,\delta_{\mathcal S},\qquad
R^{\rm dist}=4\pi(1-\varepsilon)\,\delta_{\mathcal S}=-16\pi P\,\delta_{\mathcal S}\ } \tag{3.6}$$
$$\boxed{\ G_{\mu\nu}^{\rm dist}
=-2\pi(1-\varepsilon)\,q_{\mu\nu}\,\delta_{\mathcal S}
=8\pi P\,q_{\mu\nu}\,\delta_{\mathcal S}. \ } \tag{3.7}$$
Consequently, with Einstein's equation $G_{\mu\nu}=8\pi T_{\mu\nu}$, the distributional Israel stress-energy of the strut is
$$\boxed{\ T_{\mu\nu}^{\rm strut}
=\frac{\varepsilon-1}{4}\,q_{\mu\nu}\,\delta_{\mathcal S}
=P\,q_{\mu\nu}\,\delta_{\mathcal S},\qquad
P=\frac{m_1m_2}{d(d+2M)}>0.\ } \tag{3.8}$$
In an orthonormal frame $(e_{\hat0},e_{\hat1},e_{\hat2},\hat e_{\hat3})$ in which $e_{\hat0},e_{\hat1}$ are tangent to $\mathcal S$ ($e_{\hat0}$ timelike, $e_{\hat1}$ along $z$) and $e_{\hat2},e_{\hat3}$ are normal,
$$T_{\hat a\hat b}^{\rm strut}
=\operatorname{diag}(-P,P,0,0)\,\delta_{\mathcal S},\qquad
T^{\hat a}_{\ \hat b}=\operatorname{diag}(P,P,0,0)\,\delta_{\mathcal S},\qquad
T^{\mu}_{\ \nu}=P\,\mathrm{diag}(1,1,0,0)\,\delta_{\mathcal S}\ \ (\mu,\nu\in\{t,z\}). \tag{3.9}$$
Equivalently, the strut has negative energy density $\rho_{\rm strut}=-P$ and axial pressure $p_z=+P$ (signed tension $-P$), with vanishing normal pressures.

**Proof.** By Proposition 1, $\mathcal S$ is totally geodesic and has a normal cone of angle $2\pi\varepsilon$. In Fermi coordinates based on $\mathcal S$, the metric is the product of $q_{ab}(x)dx^adx^b$ with the two-dimensional cone $dr^2+\varepsilon^2r^2d\varphi^2$, plus an even smooth remainder that is $C^2$ across the axis and hence has no singular second derivative. For the product metric, Ricci splits as $R_{ab}=R^q_{ab}$ (tangential, smooth) and $R_{AB}=R^C_{AB}$ (normal, distributional); the only distributional part of the Riemann tensor is the normal-plane part (3.3), written in covariant form with $h_{\mu\nu}$. Contracting (3.5) with $g^{\mu\rho}$ gives (3.6): $g^{\mu\rho}(h_{\mu\rho}h_{\nu\sigma}-h_{\mu\sigma}h_{\nu\rho})=(2h_{\nu\sigma}-h_{\nu\sigma})=h_{\nu\sigma}$, and tracing gives $g^{\nu\sigma}R_{\nu\sigma}=2\cdot2\pi(1-\varepsilon)\delta$. Then $G_{\mu\nu}=R_{\mu\nu}-\frac12 Rg_{\mu\nu}=2\pi(1-\varepsilon)(h_{\mu\nu}-g_{\mu\nu})\delta=-2\pi(1-\varepsilon)q_{\mu\nu}\delta$. Since $1-\varepsilon=-4P$, (3.7)–(3.8) follow. The smooth part of the geometry is vacuum and contributes no additional distribution. $\square$

### Corollary 1 (distributional Weyl tensor and type)

Let $A:=2\pi(1-\varepsilon)=-8\pi P$. In the orthonormal frame of Theorem 1 the only independent nonzero components of the distributional Weyl tensor are
$$\begin{aligned}
&C_{\hat0\hat1\hat0\hat1}=-\frac A3=\frac{8\pi P}{3},\qquad
C_{\hat2\hat3\hat2\hat3}=\frac A3=-\frac{8\pi P}{3},\\
&C_{\hat0\hat2\hat0\hat2}=C_{\hat0\hat3\hat0\hat3}=\frac A6=-\frac{4\pi P}{3},\\
&C_{\hat1\hat2\hat1\hat2}=C_{\hat1\hat3\hat1\hat3}=-\frac A6=\frac{4\pi P}{3}
\end{aligned} \tag{3.10}$$
(and permutations dictated by symmetries). Its electric part is diagonal, $E_{ij}=C_{\hat0 i\hat0 j}=\operatorname{diag}(8\pi P/3,-4\pi P/3,-4\pi P/3)$, its magnetic part vanishes, and the two equal normal eigenvalues show that the distributional Weyl tensor is of purely electric algebraic type D for $P>0$.

**Proof.** Insert (3.5)–(3.6) in the four-dimensional Weyl formula
$C_{\mu\nu\rho\sigma}=R_{\mu\nu\rho\sigma}-\frac12(g_{\mu\rho}R_{\nu\sigma}-g_{\mu\sigma}R_{\nu\rho}-g_{\nu\rho}R_{\mu\sigma}+g_{\nu\sigma}R_{\mu\rho})+\frac16R(g_{\mu\rho}g_{\nu\sigma}-g_{\mu\sigma}g_{\nu\rho})$.
In the adapted frame $q=\operatorname{diag}(-1,1,0,0)$ and $h=\operatorname{diag}(0,0,1,1)$; direct contraction gives (3.10). $\square$

### Proposition 2 (energy conditions)

For every neutral gap $d>0$ (and, in the charged family of §5, every $\sigma>0$), $P>0$ and the distributional strut stress (3.9) violates the pointwise null, weak, strong and dominant energy conditions on $\mathcal S$:

* NEC: for the null vector $k=(e_{\hat0}+e_{\hat2})/\sqrt2$, $T_{\mu\nu}k^\mu k^\nu=-P/2\,\delta_{\mathcal S}<0$.
* WEC: for the static orthonormal observer $u=e_{\hat0}$, $T_{\mu\nu}u^\mu u^\nu=-P\,\delta_{\mathcal S}<0$.
* SEC: for any unit timelike $u=\gamma(e_{\hat0}+v e_{\hat2})$ with $0<|v|<1$, $\gamma=(1-v^2)^{-1/2}$, one has $h(u,u)=\gamma^2v^2>0$ and hence $R_{\mu\nu}^{\rm dist}u^\mu u^\nu=-8\pi P\gamma^2v^2\,\delta_{\mathcal S}<0$ (using (3.6)).
* DEC: WEC already fails (and the energy density is negative).

In the extremal Majumdar–Papapetrou limit $\sigma\to0$ of the charged family $P\to0$ and the distributional stress vanishes (see §5).

**Proof.** Immediate from the diagonal matrix (3.9) and (3.6); a distributional tensor with smooth coefficient matrix on $\mathcal S$ satisfies a pointwise inequality in the sense of test functions with nonnegative tests exactly when the coefficient matrix does. $\square$

---

## 4. Integrated Killing, proper and Komar energy identities

Let $\Sigma_t$ be a $t=\mathrm{const}$ spatial slice, $n^\mu=e^{-U}\partial_t^\mu$ its future unit normal restricted to $\mathcal S$, and $\xi^\mu=\partial_t^\mu=Nn^\mu$ with lapse $N=e^{U}$ on $\mathcal S$. On the slice, the strut image is the line segment $\Gamma_t:=\mathcal S\cap\Sigma_t$ with proper line element
$$\mathrm{dvol}_\Gamma=\sqrt{g_{zz}}\,dz=e^{\gamma_{\rm gap}-U_g(z)}\,dz. \tag{4.1}$$
For a scalar distribution $\delta_{\mathcal S}$, restricting to $\Sigma_t$ gives
$$\int_{\Sigma_t} f\,\delta_{\mathcal S}\,\mathrm{dvol}_{\Sigma_t}
=\int_{\Gamma_t} f|_{\Gamma_t}\,\mathrm{dvol}_\Gamma \tag{4.2}$$
for $f$ independent of $t$ (because $N\,\mathrm{dvol}_\Gamma=e^{U}e^{\gamma-U}dz=e^{\gamma}dz=\mathrm{dvol}_{\mathcal S}/dt$).

### Theorem 2 (conserved Killing energy, proper rest energy and vanishing Komar charge)

For the neutral strut stress (3.9), with $\ell$ and $P$ as in (1.5):

1. **Conserved Killing energy.** The matter energy associated with the static Killing vector $\xi=\partial_t$ is finite and equals
$$\boxed{\ E_\xi^{\rm strut}
:=\int_{\Sigma_t}T_{\mu\nu}^{\rm strut}n^\mu\xi^\nu\,\mathrm{dvol}_{\Sigma_t}
=-P\ell=-\frac{m_1m_2\,d}{(d+2m_1)(d+2m_2)}
=-\frac{d-\ell}{4}
=-\frac{d(\Delta\varphi-2\pi)}{4\Delta\varphi}<0.\ } \tag{4.3}$$
2. **Proper rest energy.** The energy density measured by the static orthonormal observer $n$ integrates to
$$\boxed{\ E_n^{\rm strut}
:=\int_{\Sigma_t}T_{\mu\nu}^{\rm strut}n^\mu n^\nu\,\mathrm{dvol}_{\Sigma_t}
=-P\,L_{\rm prop},\qquad
L_{\rm prop}:=e^{\gamma_{\rm gap}}\int_0^d
\sqrt{\frac{(y+2m_1)(d+2m_2-y)}{y(d-y)}}\,dy,\ } \tag{4.4}$$
where $L_{\rm prop}$ is the proper length of the strut on the slice. Moreover $L_{\rm prop}>\ell$, so $|E_n^{\rm strut}|>|E_\xi^{\rm strut}|$ for all $d>0$; the difference is the gravitational redshift factor $N<1$ along the gap.
3. **Vanishing Komar contribution.** The distributional Komar mass density of the strut vanishes identically:
$$\boxed{\ M_K^{\rm strut}
:=2\int_{\Sigma_t}\Big(T_{\mu\nu}^{\rm strut}-\frac12T^{\rm strut}g_{\mu\nu}\Big)n^\mu\xi^\nu\,\mathrm{dvol}_{\Sigma_t}=0.\ } \tag{4.5}$$
Here $T^{\rm strut}=2P\,\delta_{\mathcal S}$. Thus in the neutral vacuum exterior, where the horizon Komar masses are $m_i$ (archived Smarr relations) and $\sum_i m_i=M$, the strut adds zero Komar charge.

**Proof.** Since $T_{\mu\nu}^{\rm strut}=Pq_{\mu\nu}\delta_{\mathcal S}$, and $n,\xi$ are both tangent to $\mathcal S$ with $g(n,\xi)=-N$, we have $T_{\mu\nu}n^\mu\xi^\nu=-PN\,\delta_{\mathcal S}$. By (4.1)–(4.2),
$$\int_{\Sigma_t}(-PN\,\delta_{\mathcal S})\,\mathrm{dvol}_{\Sigma_t}
=-P\int_{-d/2}^{d/2}N\,e^{\gamma-U_g}\,dz
=-P\,e^{\gamma_{\rm gap}}\int_{-d/2}^{d/2}dz=-P\ell, \tag{4.6}$$
because $N=e^{U}$ cancels $e^{-U}$. This proves (4.3); the alternative expressions follow from (1.5). For (4.4), $T_{\mu\nu}n^\mu n^\nu=Pq(n,n)\delta_{\mathcal S}=-P\,\delta_{\mathcal S}$, and (4.2) gives $-P\int_{\Gamma}\mathrm{dvol}_\Gamma=-P L_{\rm prop}$, with $L_{\rm prop}$ written using (2.2) and $y=z+d/2$. Since (2.1) gives $e^{-2U_g}>1$ pointwise on $(0,d)$, $L_{\rm prop}>e^{\gamma_{\rm gap}}d=\ell$. For (4.5), the trace of (3.8) is $T^{\rm strut}=g^{\mu\nu}Pq_{\mu\nu}\delta_{\mathcal S}=2P\delta_{\mathcal S}$, so
$$T_{\mu\nu}^{\rm strut}-\frac12T^{\rm strut}g_{\mu\nu}
=P(q_{\mu\nu}-g_{\mu\nu})\delta_{\mathcal S}=-P h_{\mu\nu}\delta_{\mathcal S}. \tag{4.7}$$
Both $n$ and $\xi$ are tangent to $\mathcal S$, so $h_{\mu\nu}n^\mu\xi^\nu=0$, proving (4.5). Finally, $T^{\mu\nu}_{\rm strut}=Pq^{\mu\nu}\delta_{\mathcal S}$ is distributionally conserved: normal derivatives of $\delta_{\mathcal S}$ are annihilated by the tangential projector $q^{\mu\nu}$, and the tangential divergence of $q^{\mu\nu}$ vanishes because $\mathcal S$ is totally geodesic and $P$ is constant along the gap. $\square$

**Remark 4.1 (sign and quasilocal interpretation).** $E_\xi^{\rm strut}=-P\ell$ is negative: the strut has negative energy density, and in the equal-mass case it coincides with the archived interaction energy $E_{\rm int}=-\ell P$ of `results/gr_findings/d1_two_rod/report.md` (there derived from the Euclidean/Hamiltonian computation). Here it is obtained for arbitrary $m_1,m_2$ as the exact integrated Killing current of the distributional stress (3.8). $E_n^{\rm strut}=-P L_{\rm prop}$ is the proper (unredshifted) rest energy on a slice; it is not conserved and is larger in magnitude because $N<1$ on the gap. The Komar charge is not the same as the Killing matter current: the trace subtraction cancels the tangential tension in (4.7).

### Proposition 3 (closed form and bounds for the proper length)

For all $m_1,m_2,d>0$,
$$L_{\rm prop}=e^{\gamma_{\rm gap}}\int_0^{\pi/2}2\sqrt{(2m_1+d\sin^2\theta)(d+2m_2-d\sin^2\theta)}\,d\theta, \tag{4.8}$$
and the following exact bounds hold:
$$2\pi\sqrt{m_1m_2}\ \le\ 
\int_0^d e^{-U_g}\,dy\ \le\ 
\pi\sqrt{(d+2m_1)(d+2m_2)}, \tag{4.9}$$
hence
$$2\pi\sqrt{m_1m_2}\,\frac{d(d+2M)}{(d+2m_1)(d+2m_2)}
\le L_{\rm prop}\le
\pi\frac{d(d+2M)}{\sqrt{(d+2m_1)(d+2m_2)}}. \tag{4.10}$$
Equivalently, with $M=2m$ in the equal-mass case $m_1=m_2=m$,
$$\boxed{\ L_{\rm prop}
=\frac{d(d+4m)^2}{(d+2m)^2}\,
E\!\left(\frac{d}{d+4m}\right),\qquad
E(k):=\int_0^{\pi/2}\sqrt{1-k^2\sin^2\theta}\,d\theta,\ } \tag{4.11}$$
and therefore
$$\boxed{\ E_n^{\rm strut}
=-\frac{m^2(d+4m)}{(d+2m)^2}\,
E\!\left(\frac{d}{d+4m}\right).\ } \tag{4.12}$$
Limits:
$$\begin{aligned}
d\to0:\quad & L_{\rm prop}\sim \frac{\pi M d}{\sqrt{m_1m_2}},\qquad
\frac{L_{\rm prop}}{\ell}\sim\frac{2\pi\sqrt{m_1m_2}}{d}\to\infty,\\
& E_\xi^{\rm strut}\sim-\frac d4,\qquad
E_n^{\rm strut}\to-\frac{\pi\sqrt{m_1m_2}}{2}; \tag{4.13}\\
d\to\infty:\quad & E_\xi^{\rm strut}\sim-\frac{m_1m_2}{d},\qquad
\frac{L_{\rm prop}}{\ell}\to1. \tag{4.14}
\end{aligned}$$

**Proof.** The substitution $y=d\sin^2\theta$ in (4.4) gives (4.8) because $dy=2d\sin\theta\cos\theta\,d\theta$ and $\sqrt{y(d-y)}=d\sin\theta\cos\theta$. For (4.9), on $0<\theta<\pi/2$, $2m_1+d\sin^2\theta\ge2m_1$ and $d+2m_2-d\sin^2\theta=2m_2+d\cos^2\theta\ge2m_2$, so the integrand in (4.8) is at least $4\sqrt{m_1m_2}$; integrating over $[0,\pi/2]$ gives $2\pi\sqrt{m_1m_2}$. Similarly both factors are at most $2m_1+d$ and $d+2m_2$, so the integrand is at most $2\sqrt{(2m_1+d)(2m_2+d)}=2\sqrt{(d+2m_1)(d+2m_2)}$; integrating gives the upper bound. Multiplying by $e^{\gamma_{\rm gap}}$ gives (4.10).

For the equal-mass closed form, set $m_1=m_2=m$, $M=2m$, $y=\frac d2(1+x)$ with $x\in(-1,1)$. Then
$$(y+2m)(d+2m-y)=\frac{(4m+d)^2-d^2x^2}{4},\qquad y(d-y)=\frac{d^2(1-x^2)}4,$$
so $dy=(d/2)dx$ and
$$\int_0^d\sqrt{\frac{(y+2m)(d+2m-y)}{y(d-y)}}\,dy
=\frac12\int_{-1}^1\sqrt{\frac{(4m+d)^2-d^2x^2}{1-x^2}}\,dx
=\frac{4m+d}{2}\int_{-1}^1\sqrt{\frac{1-k^2x^2}{1-x^2}}\,dx,$$
with $k=d/(4m+d)$. With $x=\sin\theta$ the last integral is $2E(k)$, giving (4.11); (4.12) follows from $L_{\rm prop}$ and $P=m^2/[d(d+4m)]$. The $d\to0$ limits follow from dominated convergence in (4.8): the integrand tends to $4\sqrt{m_1m_2}$, so $\int_0^d e^{-U_g}dy\to2\pi\sqrt{m_1m_2}$, while $e^{\gamma_{\rm gap}}\sim Md/(2m_1m_2)$ and $\ell=d e^{\gamma_{\rm gap}}\sim Md^2/(2m_1m_2)$; $E_\xi\sim-d/4$ follows from (1.5c) or direct expansion. The $E_n$ limit is immediate from (4.4). For $d\to\infty$, $e^{\gamma_{\rm gap}}\to1$, $P\sim m_1m_2/d^2$, and $\ell\sim d$, giving (4.14). For $L_{\rm prop}/\ell=I(d)/d\to1$, set $x=y/d$ in (4.4); then $e^{-U_g(dx)}\to1$ pointwise on $(0,1)$ and, for $d\ge1$,
$$e^{-U_g(dx)}=\sqrt{\frac{(x+2m_1/d)(1+2m_2/d-x)}{x(1-x)}}\le \frac{C}{\sqrt{x(1-x)}}$$
with $C^2=(1+2m_1)(1+2m_2)$, an integrable bound; dominated convergence gives $\int_0^1e^{-U_g(dx)}dx\to1$. $\square$

### Corollary 2 (relation to horizon data, using archived input (1.6))

Combining (3.8) with the archived horizon Gauss–Bonnet identity (1.6) gives the exact relation between the strut stress and the horizon total Gaussian curvature,
$$P=\frac{1}{8\pi}\left(\int_{H_i\setminus\{p_i\}}K_i\,dA-4\pi\right),\qquad
\Delta\varphi=\int_{H_i\setminus\{p_i\}}K_i\,dA-2\pi, \tag{4.15}$$
and, with (4.3),
$$E_\xi^{\rm strut}=-\frac{\ell}{8\pi}\left(\int_{H_i\setminus\{p_i\}}K_i\,dA-4\pi\right). \tag{4.16}$$
This is a consistency statement: (1.6) is archived and is not re-derived here.

---

## 5. Charged Harrison extension and Majumdar–Papapetrou limit

For the charged family (1.7), $U=f(U_0)$ with $f$ smooth and even in $\rho$ (since $y=e^{2U_0}$ is even), and $\gamma=\gamma_0$; therefore Lemma 1, Proposition 1 and the entire distributional computation of Theorem 1 hold verbatim with the replacement
$$\varepsilon=1+4P_{\rm ch},\qquad \gamma_{\rm gap}=\gamma_{0,\rm gap},\qquad
P_{\rm ch}=\frac{\sigma^2m_1m_2}{d(d+2\sigma M)}>0 \tag{5.1}$$
(and seed parameters $\mu_i=\sigma m_i$, $M_0=\sigma M$). The Maxwell field $F=d\Phi\wedge dt$ is smooth across the open gap axis (its components and stress-energy are finite there), so it contributes only to the regular part of the Einstein tensor and not to the delta supported on $\mathcal S$. Hence:
$$\boxed{\ T_{\mu\nu}^{\rm strut,ch}=P_{\rm ch}q_{\mu\nu}\delta_{\mathcal S},\qquad
R^{\rm dist}=-16\pi P_{\rm ch}\delta_{\mathcal S},\ } \tag{5.2}$$
with the same orthonormal components (3.9), the same energy-condition violations for $\sigma>0$, and, for the Killing energy with $\xi=\partial_t$,
$$\boxed{\ E_\xi^{\rm strut,ch}
=-P_{\rm ch}\ell_{\rm ch}
=-\frac{\sigma^2m_1m_2\,d}{(d+2\sigma m_1)(d+2\sigma m_2)}
=-\frac{d-\ell_{\rm ch}}4
=-\frac{d(\Delta\varphi-2\pi)}{4\Delta\varphi}<0.\ } \tag{5.3}$$
The distributional Komar contribution still vanishes by the same projector argument: $T_{\mu\nu}^{\rm strut,ch}-\frac12T^{\rm strut,ch}g_{\mu\nu}=-P_{\rm ch}h_{\mu\nu}\delta_{\mathcal S}$, which contracts to zero with $n,\xi\in T\mathcal S$.

**Majumdar–Papapetrou limit.** As $\sigma\to0^+$ at fixed $m_1,m_2,d>0$,
$$P_{\rm ch}\sim\frac{\sigma^2m_1m_2}{d^2}\to0,\qquad
\ell_{\rm ch}\to d,\qquad
E_\xi^{\rm strut,ch}\sim-\frac{\sigma^2m_1m_2}{d}\to0, \tag{5.4}$$
and the conicity $\varepsilon=1+4P_{\rm ch}\to1$, so the distributional curvature and strut stress vanish. This is the distributional counterpart of the archived disappearance of the strut in the extremal Majumdar–Papapetrou limit.

---

## 6. Verification summary

`verify.py` uses exact SymPy algebra and 80-digit mpmath arithmetic (with all parameters passed as exact rationals/mpf strings) to check:

1. the gap potential identity (2.1), inequality (2.5), and the archived relations (1.5a)–(1.5c) symbolically;
2. the distributional tensor algebra (3.5)–(3.9): Ricci contraction, scalar, Einstein tensor, stress matrix and trace; the Weyl components (3.10) and type-D equality; the energy-condition witness signs;
3. the integrated identities (4.3), (4.4), (4.7), the proper-length bounds (4.9), and the equal-mass elliptic formula (4.11) at several masses and separations to high precision;
4. the asymptotics (4.13), (4.14) and the charged replacement/limit (5.1)–(5.4);
5. exact numerical tables for equal and unequal masses and neutral/charged cases.

The saved output is `verify_output.txt`; it is deterministic and ends with `ALL CHECKS PASSED`.

---

## 7. Scope, limitations, and separation of inputs

* **Scope.** Exact static neutral Israel–Khan/Bach–Weyl two-rod metrics with two nondegenerate rods and a conical strut, plus the archived one-parameter Harrison charged family with common charge-to-mass ratio. All statements concern the open strut worldsheet away from the two inner horizon poles. No claim is made about endpoint/corner distributional terms where the strut meets the horizons, nor about charged Weyl solutions outside the common-ratio family.
* **Not claimed.** No dynamical merger, radiation, numerical relativity, horizon evolution, or general non-axisymmetric statement. No general theorem about arbitrary conical singularities beyond the self-contained cone calculation of Lemma 2. The energy identities are exact local/integrated matter identities on the strut, not a new definition of ADM mass; in particular (4.5) says the strut contributes zero Komar charge, while $E_\xi^{\rm strut}$ and $E_n^{\rm strut}$ are matter currents on a slice.
* **Archived inputs.** (1.5a)–(1.5c), (1.6), (1.7a)–(1.7b), the horizon area/temperature/Smarr relations and the equal-mass interaction energy identification in Remark 4.1 are archived and quoted from the paths in `sources.md`; they are not re-proved. The archived report already computes the bulk gap-axis Kretschmann scalar from the smooth side (`swarm_smy5jvgwv_m5`), horizon intrinsic geometry (`swarm_smy5jvgwv_m2`), and strut thermodynamics. The present report supplies the distributional Einstein/Israel stress tensor, the distributional Weyl type, the energy-condition analysis and the integrated energy/proper-length identities, which are not in those reports.
* **Classical tools.** Lemma 2 uses only elementary smoothing of a two-dimensional cone and the Gauss–Bonnet curvature integral; its proof is included. No external literature priority claim is made.
