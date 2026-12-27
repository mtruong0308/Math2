# Light rings of the exact static Israel–Khan two-rod Weyl spacetime

**Status key.** (P) proved/derived here; (C) computed here with saved deterministic output (`verify_output.txt`); (N) numerical observation not used as a proof; (A) archived input; (L) classical/literature tool or comparison; (O) open / not claimed.

| Item | Where | Status |
|---|---|---|
| General static-Weyl light-ring conditions, impact parameter, trace-zero Hessian, saddle theorem | §2 | (P) |
| Equal masses: exact equatorial quartic, golden-ratio critical separation, merger point, exact Hessian sign | §3.1–3.3 | (P) |
| Equal masses: series in $d$ at $d=0$, exact critical impact parameter, local bifurcation at $d_c$ | §3.4–3.5 | (P) |
| General masses: near-merger outer and inner light-ring expansions; inner scaling limit | §4 | (P) |
| Large-separation asymptotics near each isolated hole | §5 | (P) |
| Global light-ring count for $d>d_c$ (equal masses) and all $d$ (unequal masses) | §6 | (N)/(O) |
| Dynamical merger, shadow boundaries, photon regions, observational claims | §7 | not claimed |

Conventions throughout are those of the archived audit: $G=c=1$ and

$$ds^2=-e^{2U}dt^2+e^{-2U}\big[e^{2\gamma}(d\rho^2+dz^2)+\rho^2d\phi^2\big],$$

with rods $I_1=[-d/2-2m_1,-d/2]$, $I_2=[d/2,d/2+2m_2]$, $m_1,m_2>0$, $d>0$, $M:=m_1+m_2$. The Weyl potential is

$$e^{2U(\rho,z)}=\prod_{i=1,2}\frac{R_{a_i}+R_{b_i}-2m_i}{R_{a_i}+R_{b_i}+2m_i},\qquad R_c:=\sqrt{\rho^2+(z-c)^2},$$

where $(a_1,b_1)=(-d/2-2m_1,-d/2)$ and $(a_2,b_2)=(d/2,d/2+2m_2)$ (A: `results/gr_findings/d1_two_rod/report.md`). The $\gamma$ function is not needed below except through the fact that the metric is static and axisymmetric; $U$ satisfies the Weyl equation

$$U_{\rho\rho}+\frac1\rho U_\rho+U_{zz}=0\tag{1}$$

away from the rods. The exterior region is $\{(\rho,z):\rho>0,\ S_i:=R_{a_i}+R_{b_i}>2m_i\ (i=1,2)\}$.

Define the positive optical-radius function

$$\boxed{\,w(\rho,z):=\rho\,e^{-2U(\rho,z)}=\rho\prod_{i=1,2}\frac{S_i+2m_i}{S_i-2m_i}\,} \qquad(\rho>0).\tag{2}$$

Then $w^2=g_{\phi\phi}/(-g_{tt})$, the squared circumferential radius of the circle $(\rho,z)$ in the optical metric.

---

## 1. Summary of the main new statements

1. **General criterion (Theorem 1).** A circle $\rho=\rho_0$, $z=z_0$, $t=\mathrm{const}$ outside the rods is a null geodesic iff $(\rho_0,z_0)$ is a critical point of $w$. Its impact parameter is $|L/E|=w(\rho_0,z_0)$. At every critical point the Hessian of $\ln w$ has trace zero, so every nondegenerate light ring of a static Weyl vacuum is a saddle: one normal mode is linearly unstable and the other is stable. In particular no light ring is a local maximum or local minimum of $w$ in both transverse directions.
2. **Equal masses (Theorem 2).** For $m_1=m_2=m$ the light rings on the symmetry plane $z=0$ are exactly the solutions with $u\ge t$ of the quartic
   $$P(u,t):=u^4-4u^3+4t^2u-t^2=0,\qquad t:=1+\frac d{2m},\qquad u:=\frac{S}{2m},$$
   and radius $\rho^2=m^2(u^2-1)(u^2-t^2)/u^2$. Equivalently $t^2=u^3(4-u)/(4u-1)$. For $0<d<d_c$ there are exactly two such equatorial light rings; at
   $$\boxed{d_c=(\sqrt5-1)m=2m(\varphi-1)},\qquad \varphi:=\frac{1+\sqrt5}2,$$
   they coalesce at $u=\varphi^2$, i.e. at $\rho=\rho_c=m\sqrt{\varphi+2}=\sqrt{m^2(5+\sqrt5)/2}$; for $d>d_c$ there is none on $z=0$. The discriminant is $\mathrm{Disc}_uP=-6912t^4(t^2-t-1)(t^2+t-1)$. On the two branches the exact Hessian sign is $\partial_\rho^2\ln w=\frac{3(4u-1)(u^2-3u+1)}{4m^2u(u-1)^2(u+1)^2}$ (so the branch with $u>\varphi^2$ is radially unstable and the branch with $u<\varphi^2$ is radially stable). At $d=d_c$ the degenerate critical point unfolds as a monkey saddle; the two branches meet with the exact square-root laws given in §3.5.
3. **Series and constants (Theorem 2, §3.4).** The two branches and their impact parameters have explicit convergent Taylor series in $\varepsilon=d/(2m)$ at $d=0$ (given to order $\varepsilon^4$–$\varepsilon^6$). At the critical separation, $b_c=5m\sqrt{\varphi+2}$. For $d\to0$ the outer ring tends to the Schwarzschild photon ring $\rho=2\sqrt3\,m=\sqrt3M$, $b=3\sqrt3\,M$ while the inner ring tends to the axis with $\rho\sim\frac{\sqrt3}{2}d$ and $b\sim \frac{16\sqrt3\,m^2}{9\varepsilon}$.
4. **General masses near merger (Theorem 3).** For arbitrary $m_1,m_2>0$ let $M=m_1+m_2$, $\Delta=m_2-m_1$, $\sigma:=\sqrt{m_1^2+m_1m_2+m_2^2}$. For small $d>0$ there is a unique light ring near $(\rho,z)=(\sqrt3M,\Delta)$ (the outer ring) and a unique one in the gap scaling region $(\rho,z)=d(R,Z)$ near $(\sqrt3/2,0)$ (the inner ring), with the exact expansions of §4 in $d$ and $O(d^5)$ remainder.
5. **Large separation (Theorem 4).** For $d\to\infty$ there are light rings near the two isolated horizons with $\rho_i=\sqrt3m_i+8\sqrt3\,m_im_j^3/(d+M)^3+O(d^{-4})$ and $z_2-c_2=-8m_1m_2^2/(d+M)^2+O(d^{-3})$, $z_1-c_1=+8m_2m_1^2/(d+M)^2+O(d^{-3})$; for $m_1=m_2=m$ this is given to order $d^{-5}$.
6. **Global count observation (N).** High-precision global searches are consistent with exactly two light rings for all $d$ (coinciding at $d_c$ for equal masses), lying on $z=0$ for $d<d_c$ and moving off the plane as a pair $z=\pm z_*(d)$ for $d>d_c$. This global count is not proved here (§7).

---

## 2. Static Weyl light rings: exact criterion and the saddle theorem

Consider a circle $\mathcal C: \rho=\rho_0>0$, $z=z_0$, $t$ and $\phi$ varying, with $(\rho_0,z_0)$ in the exterior region. Use the geodesic Lagrangian for a null curve,
$$\mathcal L=\tfrac12\Big[-e^{2U}\dot t^{\,2}+e^{-2U+2\gamma}(\dot\rho^{\,2}+\dot z^{\,2})+e^{-2U}\rho^2\dot\phi^{\,2}\Big],$$
with conserved $E:=e^{2U}\dot t$ and $L:=e^{-2U}\rho^2\dot\phi$.

**Theorem 1 (light rings in a static Weyl vacuum).**
(a) The image $\rho=\rho_0$, $z=z_0$ is a null geodesic iff
$$\boxed{\ \partial_\rho\ln w=0,\quad \partial_z\ln w=0;\ } \tag{3}$$
equivalently $\partial_\rho U=1/(2\rho)$ and $\partial_z U=0$.
(b) Along such a circular null geodesic, $E^2=L^2/w(\rho_0,z_0)^2$, so $|L/E|=w(\rho_0,z_0)$.
(c) Null geodesics with fixed $E,L$ obey
$$e^{2\gamma}(\dot\rho^{\,2}+\dot z^{\,2})=E^2-\frac{L^2}{w(\rho,z)^2}.\tag{4}$$
At a critical point, the Hessian of $V:=L^2/w^2$ is
$$\operatorname{Hess}V=-\frac{2L^2}{w^2}\operatorname{Hess}\ln w .\tag{5}$$
(d) At every solution of (3) one has the exact trace identity
$$\boxed{\ \partial_\rho^2\ln w+\partial_z^2\ln w=0\ } \tag{6}$$
and consequently, if $\operatorname{Hess}\ln w\ne0$, its two eigenvalues are $\lambda,-\lambda$: every nondegenerate light ring is a saddle of $V$ (linearly unstable in one normal direction, stable in the other). There are no nondegenerate maxima or minima of $w$ (hence no nondegenerate stable light rings) in this family.

*Proof.* (a) At constant $\rho,z$ the Euler–Lagrange equations reduce, using the null constraint, to
$$\partial_\rho\mathcal L=e^{-2U}\dot\phi^{\,2}\rho\,[1-2\rho U_\rho]=0,\qquad
\partial_z\mathcal L=-2e^{-2U}\rho^2\dot\phi^{\,2}U_z=0 .$$
Since $\dot\phi\ne0$ on a circular null geodesic, (3) follows; the equivalence with $(\partial_\rho U,\partial_z U)$ is immediate from $\ln w=\ln\rho-2U$.

(b) The null constraint reads $e^{2U}\dot t^{\,2}=e^{-2U}\rho^2\dot\phi^{\,2}$, hence on the future-directed branch $\dot t=\rho\,e^{-2U}\dot\phi$. Then $E=e^{2U}\dot t=\rho\dot\phi$ and $L=e^{-2U}\rho^2\dot\phi=(\rho e^{-2U})E$, so $L/E=\rho e^{-2U}=w(\rho_0,z_0)$. 

(c) Multiplying the null constraint by $e^{2U}$ gives $e^{2\gamma}(\dot\rho^{\,2}+\dot z^{\,2})+L^2/w^2=E^2$, which is (4). The 2D motion is Hamiltonian with $H=\frac12[e^{-2\gamma}(p_\rho^2+p_z^2)+V(q)]$, $V=L^2/w^2$; at $p=0$, $H=E^2/2$ is stationary iff $\nabla V=0$ iff $\nabla w=0$; and since $\operatorname{Hess}(w^{-2})=-w^{-2}\operatorname{Hess}\ln w$ at a critical point of $w$ (using $\nabla w=0$), (5) follows.

(d) Let $\Delta_2:=\partial_\rho^2+\partial_z^2$. From (1),
$\Delta_2 U=-U_\rho/\rho$, while $\Delta_2\ln\rho=-1/\rho^2$. Therefore
$$\Delta_2\ln w=-\frac1{\rho^2}-2\Delta_2U=-\frac1{\rho^2}+\frac{2U_\rho}{\rho}.$$
At any solution of (3), $U_\rho=1/(2\rho)$, so $\Delta_2\ln w=0$, i.e. (6). If $\operatorname{Hess}\ln w\ne0$ has trace zero, its eigenvalues are $\pm\lambda$ with $\lambda\ne0$; by (5) the potential $V$ has eigenvalues of opposite sign, so the linearised reduced equations have one oscillatory and one exponentially growing mode. $\square$

**Remark 1.** Equation (6) is the only place where the vacuum Weyl equation is used. The $\gamma$ function drops out of the critical-point conditions and of the sign of the reduced potential; it enters only the time parametrisation of (4).

**Remark 2.** In prolate coordinates for a rod $[c-m,c+m]$, $\xi=(R_{a}+R_{b})/(2m)$, $\eta=(R_a-R_b)/(2m)$, one has $z-c=m\xi\eta$, $\rho^2=m^2(\xi^2-1)(1-\eta^2)$, and differentiating (2) gives the useful exact identities
$$\partial_\rho\ln w=\frac1\rho\left[1-\sum_{i=1}^2\frac{2\xi_i(1-\eta_i^2)}{\xi_i^2-\eta_i^2}\right],\qquad
\partial_z\ln w=-\sum_{i=1}^2\frac{2\eta_i}{m_i(\xi_i^2-\eta_i^2)} .\tag{7}$$
These are used in §4 and §6 and are verified in `verify.py`.

---

## 3. Equal masses: equatorial light rings, exact quartic, golden-ratio merger

Assume $m_1=m_2=m$, set
$$t:=1+\frac{d}{2m}\ge1,\qquad \varphi:=\frac{1+\sqrt5}{2},\qquad d_c:=(\sqrt5-1)m=2m(\varphi-1).$$
The configuration is invariant under $z\mapsto-z$; hence $\ln w$ is even in $z$, so $\partial_z\ln w=0$ on $z=0$ automatically. In the prolate coordinates of the two rods, on $z=0$ one has
$$\xi_1=\xi_2=u,\qquad \eta_1=\frac tu,\qquad \eta_2=-\frac tu,\qquad
u=\frac{S}{2m}\ge t,$$
and
$$\rho^2=m^2\frac{(u^2-1)(u^2-t^2)}{u^2},\qquad w(\rho,0)=\rho\left(\frac{u+1}{u-1}\right)^2,\quad u>1. \tag{8}$$

### 3.1 The exact quartic

**Proposition 1 (equatorial equation).** On $z=0$,
$$\partial_\rho\ln w=\frac{P(u,t)}{\rho\,(u^4-t^2)},\qquad P(u,t)=u^4-4u^3+4t^2u-t^2. \tag{9}$$
Hence the equatorial light rings are exactly the roots of $P(u,t)=0$ satisfying $u\ge t$ (equivalently $u>1$ and $\rho^2\ge0$).

*Proof.* From (8), $\ln w=\ln\rho+2\ln\frac{u+1}{u-1}$ and $d\ln\rho/du$ is computed from $\rho^2=m^2(u^2-1)(u^2-t^2)/u^2$. A direct differentiation gives
$$\rho\,\partial_\rho\ln w=\frac{\partial_u\ln w}{\partial_u\ln\rho}
=1-\frac{4u(u^2-t^2)}{u^4-t^2}=\frac{P(u,t)}{u^4-t^2}. \qquad\square$$
Solving (9) for $t^2$ gives the equivalent parametrisation
$$\boxed{\ t^2=\frac{u^3(4-u)}{4u-1}\ },\qquad u>1,\quad 4u-1>0. \tag{10}$$
On the critical locus (10), equation (8) simplifies to
$$\rho=m\,\frac{u^2-1}{\sqrt{4u-1}},\qquad
b=w(\rho,0)=m\,\frac{(u+1)^3}{(u-1)\sqrt{4u-1}}, \tag{10'}$$
because $(u^2-1)(u^2-t^2)=u^2(u^2-1)^2/(4u-1)$.

### 3.2 Root classification and the critical separation

Define $f(u):=\dfrac{u^3(4-u)}{4u-1}$ for $u>1$. Then
$$f'(u)=-\frac{12u^2(u^2-3u+1)}{(4u-1)^2}, \tag{11}$$
so $f$ is strictly increasing on $(1,\varphi^2)$ and strictly decreasing on $(\varphi^2,4)$, with
$$f(1)=1,\qquad f(\varphi^2)=\varphi^2,\qquad f(2+\sqrt3)=1,\qquad f(4)=0,\qquad \lim_{u\to\infty}f(u)=-\infty.$$
Here $\varphi^2=(3+\sqrt5)/2$ and $2+\sqrt3$ are the roots $>1$ of $u^2-3u+1=0$ and $u^2-4u+1=0$ respectively. Consequently:

**Theorem 2a (equatorial light rings).**
1. $d=0$ ($t=1$): $P(u,1)=(u-1)(u+1)(u^2-4u+1)$; the only light ring in the exterior is $u=2+\sqrt3$, i.e. $\rho=2\sqrt3m=\sqrt3M$ with impact parameter $b=6\sqrt3m=3\sqrt3M$ (the Schwarzschild photon ring); the root $u=1$ has $\rho=0$ and is not a circle.
2. $0<d<d_c$ ($1<t<\varphi$): $P(\cdot,t)=0$ has exactly two roots with $u\ge t$:
   $$u_-(t)\in(1,\varphi^2),\qquad u_+(t)\in(\varphi^2,2+\sqrt3),$$
   both with $\rho>0$; hence exactly two equatorial light rings.
3. $d=d_c$ ($t=\varphi$): the two roots coalesce:
   $$P(u,\varphi)=(u-\varphi^2)^2\big(u^2+2(\varphi-1)u+\varphi-2\big), \tag{12}$$
   giving one degenerate equatorial critical point at $u=\varphi^2$, $\rho=\rho_c=m\sqrt{\varphi+2}=m\sqrt{(5+\sqrt5)/2}$.
4. $d>d_c$ ($t>\varphi$): $P(\cdot,t)=0$ has no root with $u\ge t$; there is no equatorial light ring.

*Proof.* For $1<t<\varphi$, $f$ maps $(1,\varphi^2)$ onto $(1,\varphi^2)$ and $(\varphi^2,2+\sqrt3)$ onto $(1,\varphi^2)$ monotonically, giving the two roots; $u_+>\varphi^2>t$ is automatic; $u_->t$ for $t\to1^+$ (since $u_-=1+\frac32(t-1)+O((t-1)^2)$ and $1+\frac32(t-1)>t$) and $u_-=t$ would force $P(t,t)=t^2(t^2-1)=0$, i.e. $t=1$, so $u_->t$ throughout. For $t\ge\varphi$, $t^2>\varphi^2\ge f(u)$ for all $u>1$, so no root has $u\ge t$. At $t=\varphi$, (12) is checked by expansion; the quadratic factor has discriminant $8(2-\varphi)>0$ and its roots are one negative and one in $(0,1)$ (product $\varphi-2<0$), hence unphysical. $\square$

The discriminant of $P(\cdot,t)$ is
$$\mathrm{Disc}_uP=-6912\,t^4\,(t^2-t-1)(t^2+t-1); \tag{13}$$
for $t\ge1$ it vanishes exactly at $t=\varphi$, in agreement with (12).

### 3.3 Exact Hessian and stability on the two branches

**Proposition 2 (exact equatorial Hessian).** At every solution of (9) with $u>1$,
$$\boxed{\ \partial_\rho^2\ln w=\frac{3(4u-1)(u^2-3u+1)}{4m^2\,u\,(u-1)^2(u+1)^2}\ }, \tag{14}$$
and $\partial_z^2\ln w=-\partial_\rho^2\ln w$ by (6). Hence:
- on the branch $u>\varphi^2$ ($u_+$), $\partial_\rho^2\ln w>0$: radially unstable and vertically stable;
- on the branch $1<u<\varphi^2$ ($u_-$), $\partial_\rho^2\ln w<0$: radially stable and vertically unstable;
- both branches are saddles (consistent with Theorem 1); at $u=\varphi^2$ the Hessian vanishes (the degenerate point of (12)).

*Proof.* Write $G(u,t):=P(u,t)/(u^4-t^2)=\rho\,\partial_\rho\ln w$. At a root $P=0$,
$\partial_\rho^2\ln w=\rho^{-1}G_u(u,t)\,\partial u/\partial\rho$ with $G_u=P_u/(u^4-t^2)$ and $(\partial\rho/\partial u)$ computed from (8). Simplifying gives (14). The sign is that of $u^2-3u+1$, positive on $(\varphi^2,\infty)$ and negative on $(1,\varphi^2)$. $\square$

### 3.4 Series at $d=0$ and at the critical value

Put $\varepsilon:=d/(2m)=t-1$. The definitions are exact; the Taylor coefficients follow by substituting into (9) (all are verified symbolically in `verify.py`).

**Outer branch ($u_+\to2+\sqrt3$):**
$$
\begin{aligned}
u_+&=2+\sqrt3-\frac{2+\sqrt3}{6}\,\varepsilon-\frac{16+13\sqrt3}{72}\,\varepsilon^2-\frac{352+71\sqrt3}{1296}\,\varepsilon^3-\frac{512+6551\sqrt3}{31104}\,\varepsilon^4+O(\varepsilon^5),\\
\frac{\rho_+}{m}&=2\sqrt3+\frac{3\sqrt3-8}{3}\,\varepsilon-\frac{4\sqrt3}{9}\,\varepsilon^2+\frac{18\sqrt3-71}{81}\,\varepsilon^3-\frac{194\sqrt3-213}{243}\,\varepsilon^4+O(\varepsilon^5),\\
\frac{b_+}{m}&=6\sqrt3+3(\sqrt3-2)\,\varepsilon-\frac{\sqrt3}{3}\,\varepsilon^2+\frac{18\sqrt3-59}{108}\,\varepsilon^3-\frac{143\sqrt3-177}{324}\,\varepsilon^4+O(\varepsilon^5),
\end{aligned}\tag{15}
$$
where $b_+:=w(\rho_+,0)=\rho_+[(u_++1)/(u_+-1)]^2$ is the impact parameter.

**Inner branch ($u_-\to1$, $\rho_-\to0$):**
$$
\begin{aligned}
u_-&=1+\frac32\varepsilon+\frac38\varepsilon^2+\frac9{16}\varepsilon^3+\frac3{128}\varepsilon^4+\frac{291}{256}\varepsilon^5-\frac{969}{1024}\varepsilon^6+O(\varepsilon^7),\\
\frac{\rho_-}{m}&=\sqrt3\,\varepsilon+\sqrt3\,\varepsilon^3-\sqrt3\,\varepsilon^4+\frac{45\sqrt3}{16}\,\varepsilon^5+O(\varepsilon^6),\\
\frac{b_-}{m}&=\frac{16\sqrt3}{9\varepsilon}+\frac{16\sqrt3}{9}+\frac{10\sqrt3}{9}\,\varepsilon+0\cdot\varepsilon^2+\frac{29\sqrt3}{48}\,\varepsilon^3+\frac{1097\sqrt3}{144}\,\varepsilon^4+O(\varepsilon^5).
\end{aligned}\tag{16}
$$
Equivalently $\rho_-=\frac{\sqrt3}{2}d+O(d^3)$ (there is no $d^2$ term) and $b_-\sim \frac{32\sqrt3\,m^2}{9d}$. At $\varepsilon=\varphi-1$ (i.e. $d=d_c$):
$$\frac{\rho_c}{m}=\sqrt{\varphi+2}=\sqrt{\frac{5+\sqrt5}{2}},\qquad \frac{b_c}{m}=5\sqrt{\varphi+2}. \tag{17}$$

**Note on $b$.** $b_\pm$ is the angular-momentum-to-energy ratio $|L/E|$ of the circular null geodesic, from Theorem 1(b); it is a local critical value of $w$.

### 3.5 Local bifurcation at $d=d_c$: the monkey saddle

Set $F(\rho,z,t):=\ln w$ and use scale-invariant variables $x:=(\rho-\rho_c)/m$, $z\mapsto z/m$, $\tau:=t-\varphi$ (thus $m$ may be set to $1$). At the degenerate point $(x,z,\tau)=(0,0,0)$ one has $F=F_0$ and
$$F_x=F_z=F_{xx}=F_{zz}=F_{xz}=0.$$
The nonzero low-order Taylor coefficients (computed exactly; verified to 50 digits in `verify.py`) are
$$\begin{gathered}
F_{x\tau}=a:=\frac{\sqrt{\varphi+2}\,(3-\sqrt5)}{4},\qquad
F_{xx\tau}=b:=\frac{5\sqrt5-18}{16},\qquad
F_{xxx}=c:=\frac{3\sqrt{\varphi+2}\,(3-\sqrt5)}{32},\\
F_{xzz}=-c,\qquad
F_{\tau zz}=e:=\frac{6-\sqrt5}{16},\qquad
F_{zzzz}=f:=\frac{51(\sqrt5-3)}{128}.
\end{gathered}\tag{18}$$
Therefore, with $y:=z^2$,
$$F_x=a\tau+\frac{d_1}{2}y+b\tau x+\frac c2x^2+\cdots,\qquad
F_z=z\big[e\tau+d_1x+\frac f6y+\cdots\big],\qquad d_1:=-c. \tag{19}$$
The linear part of the system $(F_x,F_z/z)=(0,0)$ in $(y,\tau)$ is nondegenerate, and the implicit-function theorem (first solving $F_z/z=0$ for $x=X(y,\tau)$, then $F_x=0$ for $y=Y(\tau)$) yields:

**Theorem 2b (unfolding at $d_c$).** In a neighbourhood of $(\rho_c,0,d_c)$, with $\tau=t-\varphi=(d-d_c)/(2m)$:
- for $\tau<0$ (i.e. $d<d_c$) the only critical points are on $z=0$ and
  $$x=\pm\frac{4}{\sqrt3}\sqrt{-\tau}\,\big(1+O(\sqrt{|\tau|})\big); \tag{20}$$
- for $\tau>0$ (i.e. $d>d_c$) there are no critical points on $z=0$ near $x=0$, and there are two critical points
  $$x=\lambda\,\tau+O(\tau^2),\qquad z=\pm\frac{4}{\sqrt3}\sqrt{\tau}\,\big(1+O(\sqrt\tau)\big),
  \qquad \lambda:=\frac{9\sqrt5-29}{18\sqrt{\varphi+2}}; \tag{21}$$
- at $\tau=0$ there is a single degenerate critical point; its leading jet is $F-F_0\propto \frac c6 x(x^2-3z^2)$, a monkey saddle.

*Proof.* From (19), for $z\ne0$ the equation $F_z/z=0$ gives $e\tau-cx+\frac f6y+\cdots=0$; since $\partial_x(F_z/z)=-c\ne0$, solve $x=X(y,\tau)=e\tau/c+(f/(6c))y+\cdots$. Substituting into $F_x$ gives $H(y,\tau)=a\tau-\frac c2 y+\cdots$ (using $d_1=-c$), with $H_y(0,0)=-c/2\ne0$: $y=Y(\tau)=-\frac{2a}{c}\tau+\cdots=\frac{16}{3}\tau+\cdots$, using $a/c=...$: $2a/c=16/3$. Thus $y>0$ iff $\tau>0$, and then $z=\pm\sqrt{Y(\tau)}=\pm\frac4{\sqrt3}\sqrt\tau(1+O(\sqrt\tau))$. Back-substitution into $e\tau-cx+\frac f6y+\cdots=0$ gives $x=\lambda\tau+O(\tau^2)$ with $\lambda=(e+\frac f6\cdot\frac{2a}{c})/c=(af+3ce)/(3c^2)=(9\sqrt5-29)/(18\sqrt{\varphi+2})$. For $z=0$: $F_x(x,0,\tau)=a\tau+b\tau x+\frac c2x^2+\cdots$; setting $x=\sqrt{-\tau}\,\xi$ ($\tau<0$) gives $a+\frac c2\xi^2+O(\sqrt{|\tau|})=0$, i.e. $\xi=\pm\sqrt{-2a/c}+\cdots=\pm4/\sqrt3+\cdots$. No other solutions occur near the origin by the preparation theorem. $\square$

---

## 4. General masses near merger: outer and inner light rings

Now let $m_1,m_2>0$ be arbitrary. Put
$$M:=m_1+m_2,\qquad \Delta:=m_2-m_1,\qquad \sigma:=\sqrt{m_1^2+m_1m_2+m_2^2}=\tfrac12\sqrt{3M^2+\Delta^2},$$
and use the centre-of-rods coordinate $\zeta:=z-\Delta$ (at $d=0$ the merged rod is the Schwarzschild rod of mass $M$ centred at $z=\Delta=\zeta=0$).

At $d=0$: $U=U^{\rm Schw}_M(\rho,\zeta)$ (the two touching rods split the Schwarzschild rod), the unique light ring is at $(\rho,\zeta)=(\sqrt3M,0)$, and
$$\operatorname{Hess}_{(\rho,\zeta)}\ln w\big|_{d=0}=\operatorname{diag}\Big(\frac1{4M^2},-\frac1{4M^2}\Big). \tag{22}$$

### 4.1 Outer ring

Let $F=\ln w$. Expanding in $d$ at fixed $(\rho,\zeta)$,
$F=F_0(\rho,\zeta)+d\,F_1(\rho,\zeta)+O(d^2)$ with $F_0=F^{\rm Schw}_M$ and
$$F_1(\rho,\zeta)=-\sum_{i=1}^2\frac{4m_i}{S_i^2-4m_i^2}\left.\frac{\partial S_i}{\partial d}\right|_{d=0}.$$
At the point $(\rho,\zeta)=(\sqrt3M,0)$ one computes (symbolically)
$$F_{1,\rho}=\frac{\sqrt3\,(M-\sigma)(M^2+M\sigma+\sigma^2)}{8M^2\sigma^3},\qquad
F_{1,\zeta}=\frac{\Delta}{8\sigma^3}. \tag{23}$$
Solving $\operatorname{Hess}F_0\cdot(\rho_1,\zeta_1)=-\nabla F_1$ gives the first coefficients; carrying the expansion to $d^3$ by implicit differentiation gives:

**Theorem 3a (outer light ring near merger).** For all $m_1,m_2>0$ there is a threshold $d_*>0$ such that for $0<d<d_*$ there is exactly one critical point of $w$ in the disc $\{(\rho-\sqrt3M)^2+(\zeta)^2\le (d_*)^2\}$; it has the convergent expansion
$$
\begin{aligned}
\rho_{\rm out}&=\sqrt3\,M+\rho_1d+\rho_2d^2+\rho_3d^3+O(d^4),\\
\zeta_{\rm out}&=\zeta_1d+\zeta_2d^2+\zeta_3d^3+O(d^4),
\end{aligned}\tag{24}
$$
with
$$\rho_1=-\frac{\sqrt3\,(M-\sigma)(M^2+M\sigma+\sigma^2)}{2\sigma^3},\qquad
\zeta_1=\frac{\Delta M^2}{2\sigma^3}, \tag{25}$$
$$\rho_2=-\frac{3\sqrt3\,M^2(M-\sigma)\,(6M^4+6M^3\sigma-3M^2\sigma^2-6M\sigma^3-4\sigma^4)}{16\sigma^8}, \tag{26}$$
$$\zeta_2=\frac{\Delta M(M-\sigma)\,(18M^4+18M^3\sigma+M^2\sigma^2-8M\sigma^3-8\sigma^4)}{16\sigma^8}, \tag{27}$$
$$\rho_3=-\frac{\sqrt3\,M(M-\sigma)\,R_3}{64\sigma^{13}},\qquad
\zeta_3=\frac{\Delta(M-\sigma)\,Z_3}{64\sigma^{13}}, \tag{28}$$
where
$$\begin{aligned}
R_3&=297M^9+297M^8\sigma-459M^7\sigma^2-675M^6\sigma^3-100M^5\sigma^4+395M^4\sigma^5+305M^3\sigma^6-M^2\sigma^7-60M\sigma^8-24\sigma^9,\\
Z_3&=297M^9+297M^8\sigma-279M^7\sigma^2-495M^6\sigma^3-208M^5\sigma^4+161M^4\sigma^5+171M^3\sigma^6+35M^2\sigma^7-8M\sigma^8-8\sigma^9.
\end{aligned}$$
The impact parameter is
$$b_{\rm out}=w(\rho_{\rm out},\zeta_{\rm out})=3\sqrt3\,M+\frac{3\sqrt3\,(\sigma-M)}{2\sigma}\,d+O(d^2). \tag{29}$$
For small $d$, the outer ring is radially unstable and vertically stable (the Hessian is a small perturbation of (22)).

*Proof.* At $d=0$ the Jacobian of $(\partial_\rho\ln w,\partial_\zeta\ln w)$ is (22), invertible; the implicit-function theorem gives existence and uniqueness in a fixed neighbourhood and smooth dependence on $d\in(-\epsilon,\epsilon)$. Formula (23) is a direct differentiation; substituting the series into $\partial_\rho\ln w=\partial_\zeta\ln w=0$ and equating powers of $d$ gives (25)–(28), and `verify.py` checks the resulting residual vanishes exactly through order $d^3$ (symbolically) and to $O(d^4)$ numerically at several mass ratios. For (29), along the critical curve $b'(d)=\partial_d w|_{\rm crit}=w\,\partial_d\ln w|_{\rm crit}$, whose leading term is $w_0F_1(\sqrt3M,0)=3\sqrt3M\cdot(\sigma-M)/(2M\sigma)$. $\square$

### 4.2 Inner ring: the universal gap scaling limit

Now set $\rho=dR$, $z=dZ$ with $R>0$ and $|Z|<1/2+O(d)$ (the gap region between the inner rod tips). Then
$$w(dR,dZ)=\frac{16m_1m_2}{d}\,\frac{R}{Q(R,Z)}\big(1+O(d)\big),\qquad
Q(R,Z):=\big(Z+\tfrac12+r_+\big)\big(\tfrac12-Z+r_-\big), \tag{30}$$
where $r_\pm:=\sqrt{R^2+(Z\pm\frac12)^2}$. Equivalently
$$\ln w=\ln\frac{16m_1m_2}{d}+F_0(R,Z)+O(d),\qquad F_0(R,Z):=\ln R-\ln Q(R,Z). \tag{31}$$

*Derivation of (30)–(31).* In the gap scaling $S_1-2m_1=d(Z+\frac12+r_+)+O(d^2)$, $S_1+2m_1=4m_1+O(d)$ and similarly $S_2-2m_2=d(\frac12-Z+r_-)+O(d^2)$, $S_2+2m_2=4m_2+O(d)$; multiplying the two factors in (2) gives (30). $\square$

The limiting function $F_0$ has a unique critical point in the strip $|Z|<1/2$:
$$\partial_Z F_0=-\frac1{r_+}+\frac1{r_-}=0\iff Z=0,\qquad
R=\sqrt{R^2+\tfrac14}=1\iff R=\frac{\sqrt3}{2},$$
and at $(R,Z)=(\sqrt3/2,0)$ one has $r_\pm=1$, $Q=9/4$, and
$$\frac{\partial^2F_0}{\partial R^2}=-1,\qquad \frac{\partial^2F_0}{\partial Z^2}=1,\qquad \frac{\partial^2F_0}{\partial R\,\partial Z}=0. \tag{32}$$
Thus the Jacobian is nondegenerate. Expanding $F_0$ and the $O(d)$ term gives:

**Theorem 3b (inner light ring near merger).** For all $m_1,m_2>0$ and $0<d<d_*$ there is exactly one critical point of $w$ in the gap box $\{|\rho-\frac{\sqrt3}{2}d|<d_*d,\ |z|<d_*d\}$, with
$$
\begin{aligned}
\rho_{\rm in}&=\frac{\sqrt3}{2}d+\frac{\sqrt3(-m_1^2+3m_1m_2-m_2^2)}{8m_1^2m_2^2}\,d^3
+\frac{\sqrt3(m_1+m_2)(2m_1-m_2)(m_1-2m_2)}{32m_1^3m_2^3}\,d^4\\
&\qquad-\frac{15\sqrt3(10m_1^2-23m_1m_2+10m_2^2)}{512m_1^3m_2^3}\,d^5+O(d^6),\\[1ex]
z_{\rm in}&=\frac{m_1-m_2}{2m_1m_2}\,d^2-\frac{(m_1-m_2)(m_1+m_2)}{8m_1^2m_2^2}\,d^3
-\frac{(m_1-m_2)(4m_1^2-39m_1m_2+4m_2^2)}{64m_1^3m_2^3}\,d^4
+\frac{(m_1-m_2)(m_1+m_2)(8m_1^2-43m_1m_2+8m_2^2)}{128m_1^4m_2^4}\,d^5+O(d^6),\\
b_{\rm in}&=\frac{32\sqrt3\,m_1m_2}{9\,d}+\frac{8\sqrt3\,(m_1+m_2)}{9}+O(d).
\end{aligned}\tag{33}
$$
In particular $\rho_{\rm in}=\frac{\sqrt3}{2}d+O(d^3)$ (no $d^2$ term), $z_{\rm in}=O(d^2)$, and the Hessian of $\ln w$ at the inner ring is
$$\operatorname{Hess}_{(\rho,z)}\ln w=\frac1{d^2}\operatorname{diag}(-1,1)+O(d^{-1}), \tag{34}$$
so the inner ring is radially stable and vertically unstable for small $d$.

*Proof.* The scaling (31) and (32) give, by the implicit function theorem applied to $(\partial_R\ln w,\partial_Z\ln w)=0$ in the coordinates $(R,Z,d)$ near $(\sqrt3/2,0,0)$, existence and uniqueness and the leading terms $R=\sqrt3/2+O(d^2)$ (the $O(d)$ term of $F_0$ and the shift are odd/symmetric so $R_1=0$), $Z=O(d)$. Differentiating $(\partial_R\ln w,\partial_Z\ln w)=0$ repeatedly gives the coefficients in (33); `verify.py` checks the residual vanishes through order $d^4$ (symbolically at several mass ratios) and numerically. The $b_{\rm in}$ constant term comes from the $O(d)$ coefficient $F_1(\sqrt3/2,0)=\frac14(1/m_1+1/m_2)$ of (31) squared with the leading factor: $b_{\rm in}=\frac{16m_1m_2}{d}\frac{\sqrt3/2}{9/4}[1+\frac d4(\frac1{m_1}+\frac1{m_2})+O(d^2)]$. The Hessian (34) is the limiting Hessian (32) rescaled by $\rho=dR$, $z=dZ$ plus the next-order $O(d^{-1})$ terms. $\square$

---

## 5. Large separation: light rings around the individual holes

Let $c_1=-d/2-m_1$ and $c_2=d/2+m_2$ be the rod centres, so $c_2-c_1=d+M$.

**Theorem 4 (large-$d$ asymptotics).** For fixed $m_1,m_2>0$ and $d$ sufficiently large there are exactly two critical points of $w$ near the two isolated Schwarzschild photon rings. Near hole $2$ ($j=1$ in the formulas with $i=2$):
$$
\begin{aligned}
\rho_2&=\sqrt3\,m_2+\frac{8\sqrt3\,m_1m_2^3}{(d+M)^3}+O(d^{-4}),\\
z_2-c_2&=-\frac{8m_1m_2^2}{(d+M)^2}+O(d^{-3}),\\
b_2&=3\sqrt3\,m_2+\frac{6\sqrt3\,m_1m_2}{d+M}+O(d^{-2}),
\end{aligned}\tag{35}
$$
and near hole $1$ the formula is obtained by $1\leftrightarrow2$, $z-c_1\mapsto -(z-c_2)$ (i.e. $z_1-c_1=+8m_2m_1^2/(d+M)^2+O(d^{-3})$).

For equal masses $m_1=m_2=m$, putting $e:=m/d$ and $h:=d/2+m=c_2>0$, the branch near hole 2 has the exact series
$$
\begin{aligned}
\frac{\rho_2}{m}&=\sqrt3+8\sqrt3\,e^3-72\sqrt3\,e^4+364\sqrt3\,e^5+O(e^6),\\
\frac{z_2-h}{m}&=-8e^2+32e^3-68e^4-240e^5+O(e^6),
\end{aligned}\tag{36}
$$
with $b_2=3\sqrt3\,m+6\sqrt3\,m^2/d+O(d^{-2})$; the ring near hole 1 is its mirror image.

*Derivation.* In coordinates $\zeta=z-c_2$ centred on hole 2, rod 2 is the standard Schwarzschild rod $[-m_2,m_2]$ and rod 1 is at distance $R_0=d+M$. The field of rod 1 contributes to $F=\ln w$ a term
$$\ln\frac{S_1+2m_1}{S_1-2m_1}=\frac{4m_1}{S_1}+\cdots=\frac{2m_1}{R_0}+O(R_0^{-2}),$$
whose gradient at hole 2 is $\partial_\rho F_1=-2m_1\rho/R_0^3+O(R_0^{-4})$, $\partial_\zeta F_1=-2m_1/R_0^2+O(R_0^{-3})$. The isolated photon ring has Hessian $\operatorname{diag}(1/(4m_2^2),-1/(4m_2^2))$ in $(\rho,\zeta)$, so the implicit function theorem (in $1/d$) gives shifts
$$\delta\rho=-\frac{F_{1,\rho}}{1/(4m_2^2)}=\frac{8\sqrt3\,m_1m_2^3}{R_0^3}+\cdots,\qquad
\delta\zeta=-\frac{F_{1,\zeta}}{-1/(4m_2^2)}=-\frac{8m_1m_2^2}{R_0^2}+\cdots,$$
which are (35). The equal-mass series (36) follows by expanding the two-gradient equations in $e=1/d$ to order $e^5$; `verify.py` checks it symbolically. $\square$

---

## 6. Numerical exploration of the global light-ring set (N)

These are high-precision numerical observations (mpmath, 40–60 decimal digits, deterministic in `verify.py`), **not** used as proofs of the theorems above and not claimed as a global theorem.

**Equal masses ($m=1$).** A grid search over $(\rho,z)$ followed by Newton refinement finds:
- for $d=0.05,0.3,0.8,1.1,1.2<d_c=1.2360679775$: exactly two critical points, both on $z=0$, in agreement with Theorem 2a (the small-$\rho$ root is $\rho\sim0.866d$ and is found by a dedicated inner start);
- at $d=d_c$: one degenerate critical point at $\rho=\sqrt{\varphi+2}=1.9021130326$, $z=0$;
- for $d=1.3,1.5,2,4,10,20>d_c$: exactly two critical points at $z=\pm z_*(d)\ne0$, with $\rho=\rho_*(d)$, approaching the isolated Schwarzschild photon rings as $d\to\infty$ according to (36).
Sample values:
| $d$ | $\rho$ | $|z|$ | $b=w$ |
|---:|---:|---:|---:|
| 1.5 | 1.8723640216477 | 0.8310451194466 | 9.0811600426368 |
| 2 | 1.8334350548465 | 1.4049869142698 | 8.4700618238635 |
| 4 | 1.7694135902070 | 2.7724251590724 | 7.2130043963219 |
| 10 | 1.7381421811200 | 5.9448384585564 | 6.1325204683063 |

The Hessian of $\ln w$ at the off-plane roots has eigenvalues $\pm\lambda$ (as required by Theorem 1(d)); e.g. at $d=2$, $\lambda=0.1606743$.

**Unequal masses.** For $(m_1,m_2)=(1,2)$ and $(1,5)$ a global search finds exactly two critical points for every sampled $d\in\{0.05,0.2,0.5,1,2,4,8\}$: both are present already at $d=0.05$ (the outer ring near $(\sqrt3M,\Delta)$ and the inner gap ring with $\rho\sim\frac{\sqrt3}{2}d$), and for large $d$ they approach the two individual holes. No third critical point was found in any search. At $(m_1,m_2,d)=(1,2,1)$ the roots are $(\rho,z)=(0.9058617,-0.2353842)$ and $(4.7143448,1.3218254)$; the Hessian traces vanish to $<10^{-10}$.

**Status.** The existence of the off-plane pair for $d>d_c$ is proved locally near $d_c$ (Theorem 2b) and at large $d$ (Theorem 4 for equal masses, where the large-$d$ pair is the continuation of that pair); its existence for **all** intermediate $d>d_c$, its uniqueness there, and the completeness of the two-ring list for unequal masses are not proved here. See §7.

---

## 7. Scope, limitations, and what is not claimed

**Proved in this note.** Theorem 1 (any static Weyl vacuum), Theorems 2a–2b (complete classification of equatorial light rings for equal masses, exact critical separation and merger point, exact Hessian signs, exact unfolding at the monkey saddle, exact series), Theorems 3a–3b (local existence, uniqueness and explicit expansions near merger for arbitrary masses, including the universal inner scaling limit), Theorem 4 (local existence and explicit large-separation asymptotics).

**Not proved / open here.**
- A rigorous **global** count of light rings for $d>d_c$ (equal masses) and for arbitrary unequal masses. The numerical evidence is consistent with exactly two; the proofs above are local in $d$ or restricted to $z=0$.
- No claim that the off-plane pair existing for $d$ just above $d_c$ extends to all $d>d_c$ without bifurcations, although the large-$d$ local branch and the numerical continuation show it for the sampled range.
- No shadow computation, no determination of the photon-region boundary, no statement about optical images. $b=w$ is the $|L/E|$ ratio of a circular null geodesic only; whether a given light ring is the relevant one for an observer's shadow depends on the observer and is not analysed here.
- No nonlinear stability analysis; the Hessian gives linear stability of the reduced 2D motion only.
- The static Israel–Khan family is not a dynamical binary merger; no claim about radiative dynamics, entropy/area evolution, or the hybrid animation model.
- No literature-priority claim. Numerical shadow/photon-orbit studies of the double-Schwarzschild (Bach–Weyl) spacetime exist (see `sources.md`); the exact quartic, golden-ratio critical separation, Hessian formula, unfolding and near-merger/large-separation expansions presented here are derived independently.

---

## 8. Reproducibility

- `report.md`: this document.
- `sources.md`: separation of archived inputs, classical tools, literature checked, and new material.
- `verify.py` → `verify_output.txt`: deterministic sympy exact algebra + mpmath high-precision checks (no network), ending in `ALL CHECKS PASSED`.

The exact identities checked include: the quartic derivation (9); factorisations (12) and discriminant (13); the Hessian formula (14); the Taylor coefficients (18) and constants of (20)–(21); the series (15), (16) by exact substitution into (9); the general-mass series (24)–(28), (33) by exact residual checks at several mass ratios plus high-precision root comparisons; the large-$d$ series (36); the trace identity (6) and the eigenvalue signs; and all numerical tables.
