# d6 — Intrinsic horizon geometry of the Israel–Khan two-rod family

**Member:** m2. **Scope:** exact intrinsic geometry and Gaussian curvature of the two horizon
cross-sections of the static neutral Israel–Khan/Bach–Weyl two-rod vacuum family, including the
conical point at which the strut meets each inner pole and the $d\to0$ near-merger limit.
Not claimed: dynamics, radiation, light rings, gap-axis geometry, multipoles, thermodynamics
(beyond identifying archived quantities), or the full 4D Petrov/extrinsic horizon geometry.

Status key: (A) archived input from `results/gr_findings/d1_two_rod/report.md`; (P) proved here;
(C) exact symbolic/high-precision check in `verify.py` $\to$ `verify_output.txt`.

---

## 1. Setting and conventions

Use $G=c=1$ and the Weyl metric
$$ds^2=-e^{2U}dt^2+e^{-2U}\big[e^{2\gamma}(d\rho^2+dz^2)+\rho^2d\varphi^2\big].$$
The two rods and conserved parameters are
$$I_1=[-d/2-2m_1,-d/2],\qquad I_2=[d/2,d/2+2m_2],\qquad d>0,\quad m_1,m_2>0,$$
$$M:=m_1+m_2,\qquad P:=\frac{m_1m_2}{d(d+2M)}.$$
The Weyl potential is $U=U_1+U_2$, where for a rod with endpoints $a_i<b_i$ and half-length
$m_i=(b_i-a_i)/2$,
$$e^{2U_i}=\frac{R_{i,a}+R_{i,b}-2m_i}{R_{i,a}+R_{i,b}+2m_i},\qquad
R_{i,a}:=\sqrt{\rho^2+(z-a_i)^2},\quad R_{i,b}:=\sqrt{\rho^2+(z-b_i)^2},$$
and the single-rod Weyl function is
$$e^{2\gamma_i}=\frac{(R_{i,a}+R_{i,b})^2-4m_i^2}{4R_{i,a}R_{i,b}}.$$
The total $\gamma$ is written $\gamma=\gamma_1+\gamma_2+\gamma_{12}$, where $\gamma_{12}$ solves
the cross terms of the Weyl equations
$$\partial_z\gamma_{12}=2\rho\big(\partial_\rho U_1\,\partial_zU_2+\partial_\rho U_2\,\partial_zU_1\big),
\qquad
\partial_\rho\gamma_{12}=2\rho\big(\partial_\rho U_1\,\partial_\rho U_2-\partial_zU_1\,\partial_zU_2\big),
$$
with $\gamma_{12}\to0$ at infinity.

**Archived inputs (A).** From the d1 audit we use only the identifications
$$A_i^{\rm arch}(d)=16\pi m_i^2\frac{d+2M}{d+2m_i},\qquad
e^{\gamma_{\rm gap}}=\frac{d(d+2M)}{(d+2m_1)(d+2m_2)},\qquad
\frac{\Delta\varphi}{2\pi}=e^{-\gamma_{\rm gap}}=1+4P.$$
The induced metric and curvature formulas below are derived independently; the area formula is
recovered as an exact integral check.

For either horizon index $i\in\{1,2\}$ put $j:=3-i$ and parameterize rod $i$ from its **outer**
endpoint toward its inner endpoint by
$$s:=z-a_i\in(0,2m_i),\qquad \varepsilon:=\varepsilon_i(s):=2m_i-s\in(0,2m_i).$$

---

## 2. Induced metric on a horizon cross-section

### Lemma 1 (near-rod and cross-term limits)

On the interior of rod $i$ ($0<s<2m_i$), as $\rho\to0^+$,
$$e^{2U_i}=\frac{\rho^2}{4s(2m_i-s)}\big(1+O(\rho^2)\big),\qquad
e^{2\gamma_i}=\frac{m_i^2\rho^2}{s^2(2m_i-s)^2}\big(1+O(\rho^2)\big),\tag{2.1}$$
and on the axis outside rod $j$,
$$e^{2U_j(0,z(s))}=\frac{d+2m_i-s}{d+2M-s},\qquad
e^{2U_j(0,a_i)}=\frac{d+2m_i}{d+2M},\qquad \gamma_j(0,z(s))=0.\tag{2.2}$$
The interaction function has the limit
$$\gamma_{12}(0,z(s))=2\big[U_j(0,z(s))-U_j(0,a_i)\big],
\qquad
e^{2\gamma_{12}(0,z(s))}
=\left[\frac{(d+2M)(d+2m_i-s)}{(d+2m_i)(d+2M-s)}\right]^2.\tag{2.3}$$

**Proof.** The single-rod expansions (2.1) are the $\rho\to0$ Taylor expansions of the explicit
$U_i,\gamma_i$ (using $R_{i,a}=s+O(\rho^2/\dots)$, $R_{i,b}=2m_i-s+O(\rho^2/\dots)$ and
$R_{i,a}+R_{i,b}=2m_i+\rho^2m_i/[s(2m_i-s)]+O(\rho^4)$). On the segment of rod $i$, the point
$(0,z)$ lies outside rod $j$, so $U_j$ is smooth at $\rho=0$, $\partial_\rho U_j(0,z)=0$ by
axisymmetry, and $\gamma_j(0,z)=0$ because the single-rod $\gamma_j$ vanishes on the axis outside
its rod. Using the cross-term equation for $\gamma_{12}$ and
$\partial_\rho U_i=\rho^{-1}+O(\rho)$, $\partial_zU_i=O(1)$,
$$\partial_z\gamma_{12}=2\rho\big(\partial_\rho U_i\,\partial_zU_j+\partial_\rho U_j\,\partial_zU_i\big)
=2\,\partial_zU_j(0,z)+O(\rho^2),$$
so $\gamma_{12}(0,z(s))=2U_j(0,z(s))+c_*$. The additive constant is fixed by regularity of the
outer horizon pole $s=0$: the strut lies only on the inner side, so the horizon cross-section must
be a regular point there. Writing its metric below as $E_i(s)ds^2+G_i(s)d\varphi^2$ with
$G_i(s)\sim c_{\rm out}s$, regularity requires $\sqrt{E_iG_i}\to c_{\rm out}/2$. Equivalently,
changing $c_*$ multiplies $\lim e^{2\gamma}/\rho^2$ by a constant and hence changes
$\sqrt{E_iG_i}$ by a constant; the unique choice is $c_*=-2U_j(0,a_i)$, which also gives the
explicit value $c_{\rm out}/2=4m_i(d+2M)/(d+2m_i)$ found below. This proves (2.3). $\square$

Near a rod, $g_{\varphi\varphi}=\rho^2e^{-2U}$ and $g_{zz}=e^{2\gamma-2U}$ have finite limits.
Using (2.1)–(2.3),
$$\begin{aligned}
G_i(s)&:=\lim_{\rho\to0}\rho^2e^{-2U}
=4s(2m_i-s)\,e^{-2U_j(0,z(s))}
=4s(2m_i-s)\frac{d+2M-s}{d+2m_i-s},\\
E_i(s)&:=\lim_{\rho\to0}e^{2\gamma-2U}
=G_i(s)\lim_{\rho\to0}\frac{e^{2\gamma}}{\rho^2}
=\frac{C_i^2}{G_i(s)},
\end{aligned}$$
where in the last step one computes directly
$$\lim_{\rho\to0}\frac{e^{2\gamma}}{\rho^2}
=\frac{m_i^2}{s^2(2m_i-s)^2}e^{2\gamma_{12}}
=\frac{m_i^2}{s^2(2m_i-s)^2}
\left[\frac{(d+2M)(d+2m_i-s)}{(d+2m_i)(d+2M-s)}\right]^2,$$
and therefore
$$C_i:=\sqrt{E_i(s)G_i(s)}=4m_i\,e^{-2U_j(0,a_i)}
=\frac{4m_i(d+2M)}{d+2m_i}\quad\text{(constant in \(s\))}.$$

### Theorem 1 (exact horizon cross-section metric and area)

For $i\in\{1,2\}$ and $0<s<2m_i$, the induced 2-metric on the $t=\mathrm{const}$ cross-section of
the horizon generated by rod $i$ is
$$\boxed{\;ds^2_{H_i}=E_i(s)\,ds^2+G_i(s)\,d\varphi^2\;}
\tag{2.4}$$
with
$$\boxed{\;G_i(s)=4s(2m_i-s)\frac{d+2M-s}{d+2m_i-s},\qquad
C_i=\frac{4m_i(d+2M)}{d+2m_i},\qquad
E_i(s)=\frac{C_i^2}{G_i(s)}\;}
\tag{2.5}$$
or explicitly
$$\boxed{\;E_i(s)=\frac{4m_i^2(d+2M)^2(d+2m_i-s)}
{(d+2m_i)^2\,s(2m_i-s)(d+2M-s)}.\;}\tag{2.6}$$
Consequences, all exact:

1. **Constant area density.**
   $$\sqrt{E_i(s)G_i(s)}=C_i=\frac{4m_i(d+2M)}{d+2m_i}\qquad(0<s<2m_i).\tag{2.7}$$
   Hence the area from the outer pole $s=0$ to latitude $s$ is linear in $s$:
   $$A_i(s)=\int_0^s\!\!\int_0^{2\pi}\sqrt{E_iG_i}\,d\varphi\,du=2\pi C_i s
   =8\pi m_i(d+2M)\frac{s}{d+2m_i},\tag{2.8}$$
   and the total horizon area is
   $$A_i=A_i(2m_i)=16\pi m_i^2\frac{d+2M}{d+2m_i}=A_i^{\rm arch}(d),\tag{2.9}$$
   recovering the archived area formula.

2. **Latitude circles.** The proper circumference of $s=\mathrm{const}$ is
   $$C^{\rm circ}_i(s)=2\pi\sqrt{G_i(s)}
   =4\pi\sqrt{s(2m_i-s)\frac{d+2M-s}{d+2m_i-s}}.\tag{2.10}$$
   (The hoop bound and the critical-point polynomial for this expression were audited in d1; they
   are not re-derived here.)

3. **Meridional length.** The proper length from the outer pole along a generator is the elliptic
   integral
   $$L_i(s;d)=\int_0^s\sqrt{E_i(u)}\,du
   =C_i\int_0^s\sqrt{\frac{d+2m_i-u}{u(2m_i-u)(d+2M-u)}}\,du.\tag{2.11}$$
   At $d=0$ it is elementary:
   $$L_i(s;0)=\int_0^s\frac{2M}{\sqrt{u(2M-u)}}\,du
   =4M\arcsin\sqrt{\frac{s}{2M}},\qquad 0\le s\le2m_i.\tag{2.12}$$
   In particular the limiting meridional distance from the outer pole to the contact latitude
   $s=2m_i$ is $4M\arcsin\sqrt{m_i/M}$.

4. **Outer and inner poles.** As $s\to0^+$, $G_i(s)=2C_i s+O(s^2)$ and
   $E_i(s)=C_i/(2s)+O(1)$; setting $r=\sqrt{G_i}\sim\sqrt{2C_i s}$ gives
   $ds^2_{H_i}=dr^2+r^2d\varphi^2+O(r^2)$, so the outer pole is a smooth point. As $s\to2m_i$,
   $G_i\sim c_{\rm in}\varepsilon$ and $E_i\sim C_i^2/(c_{\rm in}\varepsilon)$ with
   $$c_{\rm in}:=-G_i'(2m_i)=\frac{8m_i(d+2m_j)}{d}>0,\tag{2.13}$$
   so the inner pole is a cone of angle factor
   $$\alpha_i:=\frac{c_{\rm in}}{2C_i}=\frac{-G_i'(2m_i)}{G_i'(0)}
   =\frac{(d+2m_i)(d+2m_j)}{d(d+2M)}=1+4P=e^{-\gamma_{\rm gap}}>1.\tag{2.14}$$
   Thus the inner pole has a **conical excess** of angle $2\pi\alpha_i$; the excess factor equals
   the strut angle factor $\Delta\varphi/(2\pi)$ of the archived solution.

**Proof.** The metric (2.4)–(2.6) was obtained above from the $\rho\to0$ limits. The area density
(2.7) is immediate from $C_i^2=E_iG_i$, and (2.8)–(2.9) follow by integrating $2\pi C_i$. The
outer/inner slope statements follow by direct one-sided expansion of (2.5); (2.13)–(2.14) use
$$G_i'(0)=\frac{8m_i(d+2M)}{d+2m_i}=2C_i,\qquad
G_i'(2m_i)=-\frac{8m_i(d+2m_j)}{d}.$$
The cone-angle identification follows from the local metric
$ds^2_{H_i}\sim (C_i^2/(c_{\rm in}\varepsilon))d\varepsilon^2+c_{\rm in}\varepsilon\,d\varphi^2$:
putting $r=\sqrt{G_i}\approx\sqrt{c_{\rm in}\varepsilon}$, the circumference is $2\pi r$ while
the radial distance from the cone point is $\int_0^\varepsilon\sqrt{E_i}\,du\to
(2C_i/c_{\rm in})r$, so circumference/radius $=\pi c_{\rm in}/C_i=2\pi\alpha_i$.
Comparing with the archived $\Delta\varphi/(2\pi)=e^{-\gamma_{\rm gap}}=1+4P$ gives
$\alpha_i=e^{-\gamma_{\rm gap}}$. $\square$

---

## 3. Gaussian curvature

For an orthogonal 2-metric $ds^2=E(s)ds^2+G(s)d\varphi^2$, the Gaussian curvature is
$$K=-\frac{1}{2\sqrt{EG}}\frac{d}{ds}\!\left(\frac{G'}{\sqrt{EG}}\right).\tag{3.1}$$
Since $\sqrt{E_iG_i}=C_i$ is constant in (2.5), (3.1) reduces to
$$K_i(s)=-\frac{G_i''(s)}{2C_i^2}.\tag{3.2}$$

### Theorem 2 (exact curvature profile)

Let $i\in\{1,2\}$, $j=3-i$, and $\varepsilon=2m_i-s\in[0,2m_i)$ where $s\in(0,2m_i]$. Then
$$\boxed{\;K_i(s)=\frac{(d+2m_i)^2}{4m_i^2(d+2M)^2}\,
\frac{d^3+3d^2\varepsilon+2d^2m_j+3d\varepsilon^2+4dm_im_j+\varepsilon^3}
{(d+\varepsilon)^3}>0.\;}\tag{3.3}$$
In particular:

1. **Strict positivity.** Every term in the numerator of (3.3) is nonnegative (for $d>0$ and
   $\varepsilon\ge0$ it is strictly positive), and the denominator is positive. Thus both horizon
   cross-sections have strictly positive Gaussian curvature everywhere on their smooth parts
   (except at the conical point, where it is a positive limit $K_i(2m_i)$ for each fixed $d>0$).

2. **Strict monotonicity.** For $d>0$,
   $$\boxed{\;\frac{dK_i}{ds}
   =\frac{3d\,m_j\,(d+2m_i)^3}{2m_i^2\,(d+2m_i-s)^4\,(d+2M)^2}>0\;}\tag{3.4}$$
   on $0<s<2m_i$; hence $K_i$ increases strictly from the outer pole to the inner cone point. For
   $d=0$, $K_i\equiv1/(4M^2)$ (constant round-sphere curvature).

3. **Endpoint values.**
   $$K_i(0)=\frac{d^2+4dm_i+2dm_j+4m_i^2}{4m_i^2(d+2M)^2},\tag{3.5}$$
   $$K_i(2m_i)=\frac{(d+2m_i)^2(d^2+2dm_j+4m_im_j)}
   {4m_i^2\,d^2\,(d+2M)^2}.\tag{3.6}$$

4. **Asymptotics.**
   - For fixed $0<s<2m_i$ as $d\to0$,
     $$E_i(s)\to\frac{4M^2}{s(2M-s)},\qquad G_i(s)\to4s(2M-s),\qquad
     K_i(s)\to\frac{1}{4M^2}.\tag{3.7}$$
     This is the round 2-sphere of radius $2M$ in the coordinate $s$, restricted to the cap
     $0\le s<2m_i$.
   - For fixed $s$ as $d\to\infty$,
     $$E_i(s)\to\frac{4m_i^2}{s(2m_i-s)},\qquad G_i(s)\to4s(2m_i-s),\qquad
     K_i(s)\to\frac{1}{4m_i^2},\tag{3.8}$$
     the isolated Schwarzschild horizon of mass $m_i$.
   - Near the inner pole put $\varepsilon=d\eta$ with $\eta\ge0$ fixed. Then as $d\to0$,
     $$\boxed{\;G_i(2m_i-d\eta)\to\frac{16m_im_j\,\eta}{1+\eta},\qquad
     E_i(2m_i-d\eta)\to\frac{M^2}{m_im_j}\frac{1+\eta}{\eta},\;}
     \tag{3.9}$$
     $$\boxed{\;K_i(2m_i-d\eta)
     =\frac{m_im_j}{M^2d^2(1+\eta)^3}\,\big(1+O(d)\big).\;}\tag{3.10}$$
     Thus the curvature divergence behind the vanishing conical excess is concentrated in a
     boundary layer of coordinate width $O(d)$ near the inner pole, with $K_i=O(d^{-2})$ there.

**Proof.** Expressions (3.3)–(3.6) are obtained by differentiating (2.5) twice and simplifying;
the numerator in (3.3) is the expansion of the resulting cubic in the variable $\varepsilon$, all
of whose displayed coefficients are positive. (3.4) is a direct cancellation in $dK_i/ds$; its
denominator is a fourth power. The limits (3.7)–(3.8) are immediate from (2.5), (3.3), and
$d\to0$, $d\to\infty$. For (3.9)–(3.10), substitute $s=2m_i-d\eta$ into (2.5), (2.6), and (3.3)
and let $d\to0$ at fixed $\eta$; the numerator of (3.3) is dominated by $4dm_im_j$, giving
$K_i\sim (4m_i^2/[4m_i^2\cdot4M^2])\cdot(4dm_im_j/[d^3(1+\eta)^3])
=m_im_j/[M^2d^2(1+\eta)^3]$. $\square$

---

## 4. Gauss–Bonnet, conical defect, and isoperimetric deficit

### Theorem 3 (global and cap curvature identities)

Let $i\in\{1,2\}$, $j=3-i$.

1. **Total curvature including the conical point.**
   $$\boxed{\;\int_{H_i\setminus\{p_i\}}K_i\,dA
   =\int_0^{2m_i}2\pi C_iK_i(s)\,ds
   =\frac{\pi}{C_i}\big[G_i'(0)-G_i'(2m_i)\big]
   =2\pi(1+\alpha_i)=4\pi+8\pi P.\;}\tag{4.1}$$
   Here $\alpha_i=1+4P=e^{-\gamma_{\rm gap}}>1$, so the regular curvature integral exceeds $4\pi$
   by $2\pi(\alpha_i-1)=8\pi P$. This is Gauss–Bonnet for a topological 2-sphere with one conical
   point of angle $2\pi\alpha_i$ (conical excess; the distributional defect is
   $2\pi(1-\alpha_i)$).

2. **Signed geodesic curvature of latitude circles.** For the circle $s=\mathrm{const}$,
   with outward normal in the increasing-$s$ direction,
   $$\kappa_{g,i}(s)=\frac{G_i'(s)}{2C_i\sqrt{G_i(s)}},\qquad
   \oint_{s=\mathrm{const}}\!\!\kappa_{g,i}\,dl=\frac{\pi G_i'(s)}{C_i}.\tag{4.2}$$

3. **Exact cap Gauss–Bonnet.** For every $0<s<2m_i$, the polar cap
   $C_i(s)=\{0\le s'\le s\}$ with boundary circle at $s$ satisfies
   $$\int_0^s2\pi C_iK_i(u)\,du+\frac{\pi G_i'(s)}{C_i}
   =2\pi.\tag{4.3}$$

4. **Isoperimetric deficit of every polar cap.** With $A_i(s)=2\pi C_i s$ and
   $C_i^{\rm circ}(s)=2\pi\sqrt{G_i(s)}$,
   $$\boxed{\;4\pi A_i(s)-C_i^{\rm circ}(s)^2
   =4\pi^2\big(2C_i s-G_i(s)\big)
   =\frac{16\pi^2s^2\big[(d+2m_i)(d+2m_i-s)+2dm_j\big]}
   {(d+2m_i)(d+2m_i-s)}>0\;}\tag{4.4}$$
   for every $0<s\le2m_i$, with equality only at the pole $s=0$.

**Proof.** (4.1): use (3.2) and $C_i$ constant:
$\int_0^{2m_i}2\pi C_iK_i\,ds
=-\pi/C_i\int_0^{2m_i}G_i''\,ds=\pi/C_i[G_i'(0)-G_i'(2m_i)]$.
Insert $G_i'(0)=2C_i$ and $-G_i'(2m_i)=c_{\rm in}=2C_i\alpha_i$ from (2.14); then
$\pi/C_i[G_i'(0)-G_i'(2m_i)]=\pi\cdot2(1+\alpha_i)=2\pi(1+\alpha_i)=4\pi+8\pi P$.
(4.2): standard formula for a coordinate circle in an orthogonal metric; direct computation
gives $\kappa_g=G'/(2\sqrt E\,G)=G'/(2C_i\sqrt G)$ because $\sqrt E=C_i/\sqrt G$; the integral
uses $dl=\sqrt G\,d\varphi$.
(4.3): integrate $2\pi C_iK_i$ from $0$ to $s$, then add the boundary term. (4.4): algebra using
$2C_i=8m_i(d+2M)/(d+2m_i)$ and (2.5); the numerator form is manifestly positive for
$0<s\le2m_i$, since $d+2m_i-s>0$ and all parameters are positive. $\square$

**Remark (Gauss–Bonnet check of the cone excess).** In the limit $s\uparrow2m_i$ the boundary
circumference $2\pi\sqrt{G_i(s)}$ tends to $0$, while the geodesic-curvature integral (4.2) tends
to $\pi G_i'(2m_i)/C_i=-2\pi\alpha_i$ (the geodesic curvature diverges like $1/\varepsilon$).
Thus (4.3) becomes $I_{\rm total}-2\pi\alpha_i=2\pi$, i.e.
$I_{\rm total}=2\pi(1+\alpha_i)=4\pi+2\pi(\alpha_i-1)$, in agreement with (4.1) and with
Gauss–Bonnet for one conical excess point. This also gives a purely metric derivation of the
strut angle factor $\alpha_i=e^{-\gamma_{\rm gap}}$ from the horizon data, independent of
evaluating $\gamma$ in the gap.

---

## 5. Near-merger geometry

Theorem 4 summarizes the $d\to0$ statements already proved above and adds the matching picture.

### Theorem 4 (near-merger limit and inner boundary layer)

Let $i\in\{1,2\}$, $j=3-i$.

1. **Outer cap convergence to Schwarzschild.** On every compact $s$-interval
   $[0,s_0]\subset[0,2m_i)$, the metric (2.4)–(2.6) converges in $C^\infty$ as $d\to0$ to
   $$\frac{4M^2}{s(2M-s)}\,ds^2+4s(2M-s)\,d\varphi^2
   =4M^2\big(d\vartheta^2+\sin^2\vartheta\,d\varphi^2\big),\qquad
   s=M(1-\cos\vartheta),\tag{5.1}$$
   the round sphere of radius $2M$ (curvature $1/(4M^2)$), i.e. the Schwarzschild horizon of total
   ADM mass $M$. The area of the whole limiting cap $0<s<2m_i$ is $16\pi m_iM$, a fraction
   $m_i/M$ of the Schwarzschild area $16\pi M^2$, matching $A_i(0)=16\pi m_iM$.
   The meridional length converges to (2.12).

2. **Inner boundary layer.** With $\varepsilon=2m_i-s=d\eta$ and $\eta>0$ fixed (the value
   $\eta=0$ is understood as the cone-point limit for $G_i$ and $K_i$), the exact leading
   profile is (3.9)–(3.10):
   $$G_i\to16m_im_j\frac{\eta}{1+\eta},\qquad
   E_i\to\frac{M^2}{m_im_j}\frac{1+\eta}{\eta},\qquad
   K_i\sim\frac{m_im_j}{M^2d^2(1+\eta)^3}.$$
   At $\eta\to\infty$ this matches the Schwarzschild cap value $G_i\to16m_im_j$; at $\eta=0$ it
   reproduces the cone with angle factor
   $$\alpha_i=\frac{(d+2m_i)(d+2m_j)}{d(d+2M)}
   =\frac{2m_im_j}{Md}+1-\frac{m_im_j}{M^2}+O(d)\longrightarrow\infty.\tag{5.2}$$
   The total curvature (4.1) diverges as $4\pi+8\pi P$, with
   $P=m_im_j/[d(d+2M)]\sim m_im_j/(2Md)$, and the curvature mass is concentrated in the layer
   $\varepsilon=O(d)$ where $K_i=O(d^{-2})$.

3. **Large-separation check.** As $d\to\infty$ the metric and curvature approach those of the
   isolated Schwarzschild horizon of mass $m_i$, (3.8); the cone excess $\alpha_i\to1$, so the
   inner pole becomes smooth in the limit, consistent with the strut tension $P\to0$.

**Proof.** (5.1) follows by setting $d=0$ in (2.5)–(2.6); the trigonometric form uses
$s=M(1-\cos\vartheta)$ (or $s=2M\sin^2(\vartheta/2)$, where $G=4M^2\sin^2\vartheta$ and
$E\,ds^2=4M^2d\vartheta^2$). Setting $d=0$ and $s=2m_i$ in (2.8) gives the limiting cap area
$A_i(0)=16\pi m_iM$. Boundary layer formulas (3.9)–(3.10) and (5.2) are direct substitutions; the total
curvature divergence is read from (4.1) with $P\sim m_im_j/(2Md)$. (3.8) gives the
$d\to\infty$ limit. $\square$

---

## 6. What is archived, classical, and new

| Item | Origin |
|---|---|
| Weyl metric, rods, $M$, $m_1,m_2,d$, single-rod potentials | classical Weyl rod potentials (Bach–Weyl 1922; Israel–Khan 1964); archived d1 audit |
| $A_i^{\rm arch}$, $P$, $e^{\gamma_{\rm gap}}$, $\Delta\varphi/(2\pi)=1+4P$ | archived d1 audit (A) |
| Explicit induced horizon metric $(E_i,G_i)$ and constant area density (Thm 1) | new derivation here (P) |
| Exact Gaussian curvature profile, positivity, strict monotonicity, endpoint values (Thm 2) | new (P) |
| Cone excess at inner pole, total Gauss–Bonnet curvature, cap identities, isoperimetric deficit (Thm 3) | new (P) |
| Near-merger cap limit and inner boundary-layer asymptotics (Thm 4) | new (P) |
| Symbolic/high-precision verification | `verify.py` $\to$ `verify_output.txt` (C) |

All symbolic identities in Theorems 1–4 are checked exactly in `verify.py`; the high-precision
mpmath checks evaluate the integrals, endpoint formulas, Gauss–Bonnet identities, and boundary
layer limits at 70-digit working precision.

---

## 7. Scope, limitations, and non-claims

- **Static two-rod family only.** This is exact mathematics for the neutral Israel–Khan/Bach–Weyl
  two-rod solution; no claim is made about dynamical binary black-hole mergers or numerical
  relativity.
- **Intrinsic horizon cross-section.** We derive the induced 2-metric at $t=\mathrm{const}$ on
  each rod as $\rho\to0$; we do not compute 4D extrinsic curvature, null generators, or the
  Petrov type (a separate direction).
- **Conical point at the inner pole.** Because the strut terminates at the inner horizon pole,
  the induced horizon 2-metric has a conical excess there, with angle factor
  $e^{-\gamma_{\rm gap}}=1+4P$. This is an exact feature of the neutral two-rod family, not a
  coordinate artifact; at the outer poles the metric is smooth.
- **Not claimed:** a general theorem for arbitrary distorted horizons; a new proof of the hoop
  bound, Penrose inequality, or thermodynamics (those are archived or other directions); or any
  literature-priority claim. The only literature inputs are the classical Weyl/Israel–Khan
  formulas and archived algebraic identities cited in `sources.md`.
