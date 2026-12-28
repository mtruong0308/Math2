# Charged Harrison two-rod Weyl family: exact horizons, strut thermodynamics, near-merger asymptotics and the Majumdar–Papapetrou limit

**Status key:** (A) archived input used; (P) proved/derived in this directory; (C) verified by deterministic symbolic/high-precision computation; (L) classical tool with verified source; (O) limitation / not claimed.

| Item | Files | Status |
|---|---|---|
| Input neutral two-rod family (Israel–Khan/Bach–Weyl) | `results/gr_findings/d1_two_rod/report.md` | (A) |
| Exact Harrison-transformed charged two-rod solution | this report §2; `verify.py` | (P)+(C) |
| Horizon areas/temperatures/charges, Smarr and area laws | this report §3; `verify.py` | (P)+(C) |
| Strut geometry and equilibrium condition | this report §4; `verify.py` | (P)+(C) |
| Exact charged thermodynamic first law | this report §5; `verify.py` | (P)+(C) |
| Near-merger $d\to0$ expansions | this report §6; `verify.py` | (P)+(C) |
| Extremal Majumdar–Papapetrou limit | this report §7; `verify.py` | (P)+(C) |
| Sources, archived/classical/new separation | `sources.md` | (A)+(L)+(P) |
| Scope / non-claims | §8 | (O) |

## 1. Setting, conventions and archived inputs

Use $G=c=1$ and the static axisymmetric electrovacuum Weyl metric
$$ds^2=-e^{2U}dt^2+e^{-2U}\big[e^{2\gamma}(d\rho^2+dz^2)+\rho^2d\phi^2\big],\qquad A=\Phi(\rho,z)\,dt,$$
with $\rho>0$, axisymmetry in $\phi$, and the Maxwell field $F=dA$. In these conventions a direct substitution of the ansatz into the Einstein–Maxwell equations gives (away from horizons and struts)
$$\Delta U=e^{-2U}\big(\Phi_\rho^2+\Phi_z^2\big),\qquad
\partial_\rho\!\left(\rho e^{-2U}\Phi_\rho\right)+\partial_z\!\left(\rho e^{-2U}\Phi_z\right)=0, \tag{1a}$$
$$\gamma_\rho=\rho\Big[U_\rho^2-U_z^2-e^{-2U}\big(\Phi_\rho^2-\Phi_z^2\big)\Big],\qquad
\gamma_z=2\rho\Big[U_\rho U_z-e^{-2U}\Phi_\rho\Phi_z\Big], \tag{1b}$$
where $\Delta=\partial_\rho^2+\partial_z^2+\rho^{-1}\partial_\rho$. The overall Maxwell normalization is fixed by the single Reissner–Nordström rod recovered below; constant shifts of $\Phi$ are gauge.

**Archived neutral input (A).** Let $\mu_1,\mu_2>0$, $d>0$, $M_0:=\mu_1+\mu_2$, and take the two rods
$$I_1=[-d/2-2\mu_1,-d/2],\qquad I_2=[d/2,d/2+2\mu_2].$$
The archived neutral two-rod Weyl solution $(U_0,\gamma_0)$ has
$$U_0=U_{I_1}+U_{I_2},\qquad
U_{[a,b]}(\rho,z)=\frac12\ln\frac{R_a+R_b-(b-a)}{R_a+R_b+(b-a)},\quad
R_c:=\sqrt{\rho^2+(z-c)^2}, \tag{2}$$
so $U_0$ is harmonic outside the rods and $\gamma_0$ is the Weyl vacuum function normalized by $\gamma_0\to0$ on the outer axis. The archived exact results used below are:
$$e^{\gamma_{\rm gap}}=\frac{d(d+2M_0)}{(d+2\mu_1)(d+2\mu_2)},\qquad
A_i^{\rm seed}=16\pi\mu_i^2\frac{d+2M_0}{d+2\mu_i},\qquad
T_{H,i}^{\rm seed}=\frac{d+2\mu_i}{8\pi\mu_i(d+2M_0)}, \tag{3a}$$
$$S_i^{\rm seed}=\frac{A_i^{\rm seed}}4,\qquad
2T_{H,i}^{\rm seed}S_i^{\rm seed}=\mu_i,\qquad
\ell=\frac{d^2(d+2M_0)}{(d+2\mu_1)(d+2\mu_2)},\qquad
P_{\rm seed}=\frac{\mu_1\mu_2}{d(d+2M_0)}. \tag{3b}$$
The archived neutral first law and area deficit will be recovered as the $\alpha=0$ special case of the new formulas.

## 2. Exact charged two-rod solution

Let $\alpha\in\mathbb R$ and set
$$C:=\cosh\frac{\alpha}{2},\qquad S:=\sinh\frac{\alpha}{2},\qquad A:=C^2,\qquad B:=S^2,$$
so $A-B=1$, and let $k:=SC=\tfrac12\sinh\alpha$ and $y:=e^{2U_0}$.

**Theorem 1 (charged two-rod solution).** Define
$$\boxed{\ e^{2U}=\frac{y}{(A-By)^2},\qquad
\Phi=\frac{k(1-y)}{A-By},\qquad \gamma=\gamma_0\ } \tag{4}$$
with $U_0,\gamma_0$ the archived neutral two-rod solution. Then on the whole domain $0<\rho<\infty$ outside the rods and the gap axis, $(U,\Phi,\gamma)$ is a smooth solution of the static electrovacuum Einstein–Maxwell equations (1). Its rods are nondegenerate horizons at the same intervals $I_1,I_2$. At infinity,
$$U=-\frac{M}{R}+O(R^{-2}),\qquad \Phi=\frac{Q}{R}+O(R^{-2}),\qquad R=\sqrt{\rho^2+z^2}, \tag{5}$$
where, with $M:=m_1+m_2$ and
$$m_i:=\mu_i\cosh\alpha,\qquad q_i:=\mu_i\sinh\alpha,\qquad v:=\tanh\alpha,\qquad
\sigma:=\sqrt{1-v^2}=\operatorname{sech}\alpha, \tag{6}$$
one has $M=(m_1+m_2)=\cosh\alpha\,M_0$ and $Q=q_1+q_2=vM$. Thus $m_i$ are the horizon Komar mass parameters and $q_i$ the horizon charges; each rod obeys $m_i^2-q_i^2=\mu_i^2$, i.e. it is a Reissner–Nordström rod of length $2\sqrt{m_i^2-q_i^2}$ in Weyl coordinates. On each horizon,
$$\Phi\longrightarrow \Phi_H:=\frac{S}{C}=\tanh\frac{\alpha}{2}=\frac{v}{1+\sigma}>0,\qquad \gamma=\gamma_0. \tag{7}$$

**Proof.** Write $U=f(U_0)$, $\Phi=g(U_0)$ with $y=e^{2U_0}$. Differentiating with respect to $U_0$ (using $dy/dU_0=2y$) gives
$$f'(U_0)=\frac{A+By}{A-By},\qquad
g'(U_0)=-\frac{2k(A-B)y}{(A-By)^2},\qquad
f''(U_0)=\frac{4AB\,y}{(A-By)^2},$$
$$g''(U_0)=-\frac{4k(A-B)(A+By)y}{(A-By)^3}.$$
With $A-B=1$ and $k^2=AB$ these obey the three algebraic identities
$$g''=2f'g',\qquad f''=e^{-2U}g'^2,\qquad f'^2-e^{-2U}g'^2=1. \tag{8}$$
Indeed the first is immediate; the second follows from $e^{-2U}=(A-By)^2/y$ and $k^2=AB$; the third has numerator $(A+By)^2-4ABy=(A-By)^2$. Since $U_0$ is harmonic and $\gamma_0$ solves the neutral Weyl equations $(\gamma_{0,\rho},\gamma_{0,z})=\rho(U_{0,\rho}^2-U_{0,z}^2,\,2U_{0,\rho}U_{0,z})$, the chain rule gives
$$\Delta U=f''|\nabla U_0|^2=e^{-2U}g'^2|\nabla U_0|^2=e^{-2U}|\nabla\Phi|^2,$$
while the Maxwell divergence is $\rho e^{-2U}(\Delta\Phi-2\nabla U\cdot\nabla\Phi)=\rho e^{-2U}(g''-2f'g')|\nabla U_0|^2=0$. Similarly
$$U_\rho^2-U_z^2-e^{-2U}(\Phi_\rho^2-\Phi_z^2)=\big(f'^2-e^{-2U}g'^2\big)(U_{0,\rho}^2-U_{0,z}^2),$$
$$U_\rho U_z-e^{-2U}\Phi_\rho\Phi_z=\big(f'^2-e^{-2U}g'^2\big)U_{0,\rho}U_{0,z},$$
so the $\gamma$ equations reduce to the neutral ones and hold with $\gamma=\gamma_0$. The denominator $A-By\ge A-B=1$ for $0<y\le1$, so the map is smooth where the seed is. The rods are unchanged; at infinity $y=1+2U_0+\cdots$, $U_0=-M_0/R+\cdots$, and the expansions (5) follow from $f'(0)=A+B=\cosh\alpha$ and $-2kU_0$ with $2k=\sinh\alpha$. On a rod $y\to0$ (since $U_i\to-\infty$), so $\Phi\to k/A=S/C$ and $\gamma\to\gamma_0$. At the outer endpoint of a rod the potential value gives $2k\mu_i=\mu_i\sinh\alpha=q_i$ and the flux calculation in §3 fixes the normalization. $\square$

The transformation (4) is the (real, static) Harrison transformation of the neutral seed; its classical origin is noted in `sources.md`, while (8)–(4) above verify all field equations directly.

## 3. Horizon geometry, charges and Smarr relations

Henceforth we use the physical parameters $m_i>0$, $-1<v<1$, $\sigma=\sqrt{1-v^2}>0$, $M=m_1+m_2$, and $q_i=vm_i$; the seed parameters are $\mu_i=\sigma m_i$, $M_0=\sigma M$. Let
$$\Lambda:=\cosh^4\frac{\alpha}{2}=\frac{(1+\sigma)^2}{4\sigma^2}.$$

**Theorem 2 (horizons and charges).** For $i\ne j$:
$$\boxed{\ A_i=4\pi m_i^2(1+\sigma)^2\frac{d+2\sigma M}{d+2\sigma m_i}
=\Lambda\,16\pi\mu_i^2\frac{d+2M_0}{d+2\mu_i}\ } \tag{9}$$
$$\boxed{\ S_i=\frac{A_i}{4}=\pi m_i^2(1+\sigma)^2\frac{d+2\sigma M}{d+2\sigma m_i},
\qquad
T_{H,i}=\frac{\sigma(d+2\sigma m_i)}{2\pi m_i(1+\sigma)^2(d+2\sigma M)}
=\frac{1}{\Lambda}T_{H,i}^{\rm seed}\ } \tag{10}$$
$$\boxed{\ q_i=\mu_i\sinh\alpha=vm_i,\qquad
\Phi_H=\frac{v}{1+\sigma},\qquad
2T_{H,i}S_i+\Phi_H q_i=m_i\ } \tag{11}$$
and the total horizon area is
$$\boxed{\ A_{\rm tot}=\sum_{i=1}^2A_i
=4\pi(1+\sigma)^2\left[M^2-\frac{2m_1m_2\,d(d+\sigma M)}{(d+2\sigma m_1)(d+2\sigma m_2)}\right]\ } \tag{12}$$
with exact deficit from its $d=0$ Reissner–Nordström value:
$$\boxed{\ A_{\rm tot}(0)-A_{\rm tot}(d)
=\frac{8\pi(1+\sigma)^2m_1m_2\,d(d+\sigma M)}{(d+2\sigma m_1)(d+2\sigma m_2)}>0\quad(d>0).\ } \tag{13}$$
The individual areas satisfy
$$\frac{\partial A_i}{\partial d}=-\frac{8\pi\sigma(1+\sigma)^2m_i^2m_j}{(d+2\sigma m_i)^2}<0,\qquad
\frac{\partial A_{\rm tot}}{\partial d}=-8\pi\sigma(1+\sigma)^2m_1m_2\left[\frac{m_1}{(d+2\sigma m_1)^2}+\frac{m_2}{(d+2\sigma m_2)^2}\right]<0, \tag{14}$$
and the temperatures satisfy
$$\frac{\partial T_{H,i}}{\partial d}
=\frac{\sigma^2m_j}{\pi m_i(1+\sigma)^2(d+2\sigma M)^2}>0,\qquad j\ne i. \tag{15}$$

**Proof.** *Areas.* On rod $i$, $U=U_0-\ln(A-By)$ and $y\to0$, so
$$e^{-2U}=e^{-2U_0}(A-By)^2\longrightarrow A^2 e^{-2U_0}=\Lambda e^{-2U_0}.$$
On the horizon cross-section, in Weyl coordinates, the induced area integrand is
$\sqrt{g_{zz}g_{\phi\phi}}=e^{\gamma-2U}\rho$ (evaluated as $\rho\to0$ on the rod). Since $\gamma=\gamma_0$ and the ratio of the $U$-dependent factors tends uniformly to $A^2=\Lambda$ along the rod, $A_i=\Lambda A_i^{\rm seed}$; substituting (3a) and $\mu_i=\sigma m_i$, $M_0=\sigma M$ gives (9). Summing (9) gives (12) and (13) by elementary algebra.

*Charges.* The Maxwell equation (1a) is the divergence of $(\rho e^{-2U}\Phi_\rho,\rho e^{-2U}\Phi_z)$. On a small tube $\rho=\varepsilon$ around rod $i$, using $\Phi_y=-k/(A-By)^2$ and $y_\rho=2yU_{0,\rho}$, one finds
$$\rho e^{-2U}\Phi_\rho
=\rho\frac{(A-By)^2}{y}\left(-\frac{k y_\rho}{(A-By)^2}\right)
=-2k\,\rho U_{0,\rho}\longrightarrow -2k\qquad(\rho\to0,\ z\in I_i),$$
because $U_0=U_{I_i}+U_{I_j}$ and $\rho\partial_\rho U_{I_i}\to1$, $\rho\partial_\rho U_{I_j}\to0$ on $I_i$. The outward electric flux normalization gives
$$q_i=-\frac12\int_{I_i}\left.\rho e^{-2U}\Phi_\rho\right|_{\rho\to0}dz
=-\frac12(-2k)(2\mu_i)=2k\mu_i=\mu_i\sinh\alpha=vm_i.$$
The asymptotic expansion (5) gives the same total $Q=q_1+q_2$.

*Temperatures.* Near a nondegenerate Weyl horizon at fixed $z\in(a,b)$, write
$e^{U}=C_{\rm loc}(z)\rho+O(\rho^3)$ and $e^{\gamma}=D_{\rm loc}(z)\rho+O(\rho^3)$.
The proper-distance coordinate to the horizon is $r_*=\int_0^\rho e^{-U+\gamma}d\rho'=(D_{\rm loc}/C_{\rm loc})\rho+O(\rho^3)$; in the Rindler form $ds^2\simeq -e^{2U}dt^2+dr_*^2$ one has $\kappa=\lim e^U/r_*=C_{\rm loc}^2/D_{\rm loc}$. Since $U=U_0-\ln(A-By)$ and $y=O(\rho^2)$ on a rod, $C_{\rm loc}$ is multiplied by $1/A$ relative to the seed, while $D_{\rm loc}$ is unchanged; hence $\kappa=\kappa_{\rm seed}/A^2=\kappa_{\rm seed}/\Lambda$ and $T_H=\kappa/(2\pi)=T_H^{\rm seed}/\Lambda$, giving (10). (This also agrees with the single Reissner–Nordström check: at $d=0$ below.)

*Smarr.* By (3b), $2T_{H,i}S_i=2(T_{H,i}^{\rm seed}/\Lambda)(\Lambda S_i^{\rm seed})=\mu_i$. Also
$\Phi_Hq_i=\tanh(\alpha/2)\,\mu_i\sinh\alpha=\mu_i(\cosh\alpha-1)$, because $\tanh(\alpha/2)\sinh\alpha=2\sinh^2(\alpha/2)=\cosh\alpha-1$. Adding gives $\mu_i\cosh\alpha=m_i$, proving (11). The derivatives (14) and (15) follow by differentiating (9) and (10); positivity uses $d,m_i,\sigma>0$. $\square$

**Immediate limits.** At $d=0$ (rods touching),
$$A_{\rm tot}=4\pi M^2(1+\sigma)^2,\qquad
S_1+S_2=\pi M^2(1+\sigma)^2,\qquad
T_{H,1}=T_{H,2}=\frac{\sigma}{2\pi M(1+\sigma)^2},\qquad Q=vM, \tag{16}$$
which is exactly the single Reissner–Nordström black hole of mass $M$, charge $Q=vM$ and horizon radii $r_\pm=M(1\pm\sigma)$: $A=4\pi(M+\sqrt{M^2-Q^2})^2$, $T=(r_+-r_-)/(4\pi r_+^2)$. At $v=0$ ($\sigma=1$, $\Lambda=1$), (9)–(14) reduce identically to the archived neutral formulas (3). The total irreducible mass is
$$M_{\rm irr}^2:=\frac{A_{\rm tot}}{16\pi}
=\frac{(1+\sigma)^2}{4}\left[M^2-\frac{2m_1m_2\,d(d+\sigma M)}{(d+2\sigma m_1)(d+2\sigma m_2)}\right]. \tag{17}$$

## 4. The inter-rod strut and equilibrium condition

On the gap axis $z\in(-d/2,d/2)$ with $\rho\to0$, $0<y<1$ and $A-By\in[1,A]$, so $U$ is finite and smooth while $\gamma\to\gamma_{\rm gap}=\gamma_0|_{\rm gap}$ is unchanged from (3a); the angular geometry is determined solely by $\gamma_{\rm gap}$. Following the archived convention, the conical excess and signed tension/pressure are
$$\boxed{\ \frac{\Delta\phi}{2\pi}=e^{-\gamma_{\rm gap}}
=\frac{(d+2\mu_1)(d+2\mu_2)}{d(d+2M_0)}=1+4P,\qquad
P:=\frac{\mu_1\mu_2}{d(d+2M_0)}
=\frac{\sigma^2m_1m_2}{d(d+2\sigma M)}>0,\qquad T_{\rm strut}=-P.\ } \tag{18}$$
Thus the Harrison deformation changes the electromagnetic field and the horizon data but leaves the conical angle at the strut unchanged in terms of the seed masses $\mu_i$; in terms of physical masses $m_i=a_i\cosh\alpha$ it carries the factor $\sigma^2$.

**Equilibrium.** For $d>0$ and finite $\alpha$ ($0<\sigma\le1$), $P>0$: the strut never disappears for any finite charge parameter in this family. On the closure $\sigma\ge0$, $d>0$:
$$P\longrightarrow0\quad\Longleftrightarrow\quad \sigma\to0\quad\Longleftrightarrow\quad |v|\to1\ (q_i=\pm m_i), \tag{19}$$
the extremal Majumdar–Papapetrou limit of §7; otherwise $P$ decreases strictly with $d$ and, at fixed $m_i,d$, decreases strictly with $|v|$ (increases with $\sigma$), since
$$\partial_dP=-\frac{\sigma^2m_1m_2(2d+2\sigma M)}{d^2(d+2\sigma M)^2}<0,\qquad
\partial_\sigma P=\frac{2\sigma m_1m_2(d+\sigma M)}{d(d+2\sigma M)^2}>0. \tag{20}$$
As $d\to0$ at fixed $\sigma>0$, $P\to+\infty$ and the gap closes onto the single Reissner–Nordström rod (16). No claim is made here about charged Weyl solutions outside the common-ratio family (6); see §8.

## 5. Exact thermodynamic first law

Let
$$\ell:=\frac{d^2(d+2\sigma M)}{(d+2\sigma m_1)(d+2\sigma m_2)}=\frac{d}{1+4P} \tag{21}$$
be the thermodynamic length (same seed expression with $\mu_i=\sigma m_i$, $M_0=\sigma M$).

**Theorem 3 (first law).** With $M=m_1+m_2$, $Q=vM$, $q_i=vm_i$, and $S_i,T_{H,i},P,\ell$ given by (9)–(11), (18), (21), the following exact 1-form identity holds on the four-dimensional parameter space $(m_1,m_2,v,d)$ (with $|v|<1$, $d>0$):
$$\boxed{\ dM=T_{H,1}\,dS_1+T_{H,2}\,dS_2+\Phi_H\,(dq_1+dq_2)-\ell\,dP\ } \tag{22}$$
with $dq_1+dq_2=dQ$. Equivalently,
$$dM=T_{H,1}dS_1+T_{H,2}dS_2+\Phi_H\,dQ-\ell\,dP.$$
In particular, at fixed $m_1,m_2,v$ (only $d$ varies, so $dM=dQ=0$):
$$T_{H,1}\frac{\partial S_1}{\partial d}+T_{H,2}\frac{\partial S_2}{\partial d}
=\ell\,\frac{\partial P}{\partial d}, \tag{23}$$
and at fixed $m_1,m_2,d$ (only $v$ varies, $dM=0$):
$$T_{H,1}\frac{\partial S_1}{\partial v}+T_{H,2}\frac{\partial S_2}{\partial v}
+\Phi_H\frac{\partial Q}{\partial v}
=\ell\,\frac{\partial P}{\partial v}. \tag{24}$$

**Proof.** Direct substitution: for each of the four independent variables $x\in\{m_1,m_2,v,d\}$, the coefficient
$\partial_xM-T_{H,1}\partial_xS_1-T_{H,2}\partial_xS_2-\Phi_H\partial_xQ+\ell\partial_xP$
is a rational expression in $m_1,m_2,d$ and $v$ with $\sigma=\sqrt{1-v^2}$; reducing to a common denominator gives identically zero. This exact symbolic check is reproduced in `verify.py` (all four coefficients simplify to $0$). The Smarr relations (11), summed with $M=m_1+m_2$, are the corresponding homogeneous identity. At $v=0$ ($\sigma=1$, $Q=0$, $\Phi_H=0$), (22) reduces exactly to the archived neutral first law for $M=m_1+m_2$. $\square$

## 6. Exact near-merger expansions ($d\to0$)

Fix $m_1,m_2>0$ and $|v|<1$, so $\sigma=\sqrt{1-v^2}>0$, and let $M=m_1+m_2$, $j\ne i$. Expanding the exact formulas (9)–(13), (17)–(18), (21) gives:
$$\boxed{\ S_i(d)=\pi m_iM(1+\sigma)^2
-\frac{\pi m_j(1+\sigma)^2}{2\sigma}\,d
+\frac{\pi m_j(1+\sigma)^2}{4\sigma^2m_i}\,d^2+O(d^3)\ } \tag{25}$$
$$\boxed{\ T_{H,i}(d)=\frac{\sigma}{2\pi M(1+\sigma)^2}
+\frac{m_j}{4\pi m_iM^2(1+\sigma)^2}\,d
-\frac{m_j}{8\pi m_iM^3\sigma(1+\sigma)^2}\,d^2+O(d^3)\ } \tag{26}$$
$$\boxed{\ P(d)=\frac{\sigma m_1m_2}{2M}\frac1d-\frac{m_1m_2}{4M^2}
+\frac{m_1m_2}{8\sigma M^3}\,d+O(d^2)\ } \tag{27}$$
$$\boxed{\ \Delta\phi=2\pi(1+4P)
=\frac{4\pi\sigma m_1m_2}{M}\frac1d+2\pi\left(1-\frac{m_1m_2}{M^2}\right)
+\frac{\pi m_1m_2}{\sigma M^3}\,d+O(d^2),\ } \tag{28}$$
$$\boxed{\ \ell P=\frac d4-\frac{M}{8\sigma m_1m_2}\,d^2
+\frac{1}{16\sigma^2}\left(\frac1{m_1^2}+\frac1{m_1m_2}+\frac1{m_2^2}\right)d^3+O(d^4)\ } \tag{29}$$
$$\boxed{\ M_{\rm irr}^2(d)=\frac{(1+\sigma)^2}{4}\left[M^2-\frac{M}{2\sigma}d
+\frac{d^2}{\sigma^2}\left(\frac{m_1}{4m_2}+\frac{m_2}{4m_1}\right)+O(d^3)\right]\ } \tag{30}$$
$$\boxed{\ M_{\rm irr}(d)=\frac{(1+\sigma)M}{2}-\frac{1+\sigma}{8\sigma}d
+\frac{(1+\sigma)\big[4(m_1^2+m_2^2)-m_1m_2\big]}{64\sigma^2m_1m_2M}\,d^2+O(d^3)\ } \tag{31}$$
and the individual irreducible masses are exactly
$$M_{{\rm irr},i}(d):=\sqrt{\frac{A_i}{16\pi}}
=\frac{m_i(1+\sigma)}{2}\sqrt{\frac{d+2\sigma M}{d+2\sigma m_i}}. \tag{32}$$
At $d=0$, (25)–(31) reproduce the Reissner–Nordström values (16). The leading area deficit is
$A_{\rm tot}(0)-A_{\rm tot}(d)=\frac{2\pi(1+\sigma)^2M}{\sigma}d+O(d^2)$; in the neutral case $\sigma=1$ these expansions coincide with the archived neutral $O(d^2)$ expansions. All coefficients in (25)–(31) are verified by exact series expansion in `verify.py`.

## 7. Extremal limit and the Majumdar–Papapetrou two-black-hole solution

Now fix $m_1,m_2>0$ and $d>0$, and take the joint limit
$$\alpha\to\infty,\qquad \mu_i=\frac{m_i}{\cosh\alpha}\longrightarrow0,$$
so $v=\tanh\alpha\to1$, $\sigma=\operatorname{sech}\alpha\to0$, and $q_i\to m_i$. The rods shrink to the points $z=-d/2$ and $z=+d/2$; let
$$R_1:=\sqrt{\rho^2+(z+d/2)^2},\qquad R_2:=\sqrt{\rho^2+(z-d/2)^2},\qquad
H(\rho,z):=1+\frac{m_1}{R_1}+\frac{m_2}{R_2}. \tag{33}$$

**Theorem 4 (Majumdar–Papapetrou limit).** On every compact subset of $\{\rho>0,\ z\in\mathbb R\}\setminus\{z=\pm d/2\}$,
$$\boxed{\ e^{2U}\longrightarrow H^{-2},\qquad \gamma\longrightarrow0,\qquad
\Phi\longrightarrow \frac{H-1}{H}=1-\frac1H\ } \tag{34}$$
so the metric and electrostatic potential converge to the two-center extremal Majumdar–Papapetrou solution
$$ds^2=-H^{-2}dt^2+H^2(d\rho^2+dz^2+\rho^2d\phi^2),\qquad A=\left(1-\frac1H\right)dt \quad\text{(up to an irrelevant sign/gauge)}. \tag{35}$$
Simultaneously
$$A_i\to4\pi m_i^2,\qquad S_i\to\pi m_i^2,\qquad T_{H,i}\to0,\qquad
M_{\rm irr}\to\frac{\sqrt{m_1^2+m_2^2}}{2},\qquad P\to0,\qquad \Delta\phi\to2\pi, \tag{36}$$
and $q_i\to m_i$, $\Phi_H\to1$, so the Smarr relation (11) becomes $m_i=\Phi_Hq_i$ in the extremal limit. Thus the strut disappears precisely in this extremal limit.

**Proof.** Outside the shrinking rods, $U_0=-\mu_1/R_1-\mu_2/R_2+O(\mu^2)$ by (2) (the small rod potential is $-2\mu_i/(2R_i)$ to leading order). Hence
$y=1-2\mu_1/R_1-2\mu_2/R_2+O(\mu^2)=1-4e^{-\alpha}(m_1/R_1+m_2/R_2)+O(e^{-2\alpha})$.
Since $B=\sinh^2(\alpha/2)=\tfrac14e^\alpha+O(e^{-\alpha})$ and $A-B=1$,
$$A-By=1+B(1-y)\longrightarrow1+\frac{m_1}{R_1}+\frac{m_2}{R_2}=H,$$
while $y\to1$. Therefore $e^{2U}=y/(A-By)^2\to H^{-2}$. Similarly $k=SC=\tfrac14e^\alpha+O(e^{-\alpha})$ gives
$k(1-y)\to m_1/R_1+m_2/R_2=H-1$, so $\Phi=k(1-y)/(A-By)\to(H-1)/H$. The neutral Weyl function $\gamma_0$ tends to $0$ away from the shrunk rods because the rod potentials and their mutual interaction vanish as $\mu_i\to0$; explicitly at the gap $e^{\gamma_{\rm gap}}=d(d+2M_0)/((d+2\mu_1)(d+2\mu_2))\to1$ and $\gamma_0$ is smooth with zero outer-axis normalization. The convergence is uniform on compact subsets bounded away from the two limiting points. The area, temperature, entropy, irreducible-mass and strut limits follow immediately from (9)–(13), (17)–(18) by $\sigma\to0$ (or directly from (34)). $\square$

**Inverse neutral check.** Setting $\alpha=0$ gives $C=1,S=0,A=1,B=0,k=0$, so $(U,\Phi,\gamma)=(U_0,0,\gamma_0)$, exactly the archived neutral family; at $\alpha\to0$, $m_i\to\mu_i$, $q_i\to0$, $\sigma\to1$ and all formulas (9)–(31) reduce to the archived ones.

## 8. Scope, limitations and non-claims

- **Restricted charged family.** The solution (4) is a one-parameter Harrison deformation of the neutral two-rod seed. It covers Reissner–Nordström rods with a common charge-to-mass ratio $q_1/m_1=q_2/m_2=v=\tanh\alpha$, not arbitrary independent $(q_1,q_2)$. Statements about strut disappearance and equilibrium are therefore exact within this family; no assertion is made about general charged two-black-hole Weyl solutions or about uniqueness of charged static equilibria.
- **Static, axisymmetric, strut geometry.** We study exact static electrovacuum solutions with a conical strut; no radiative dynamics, no binary inspiral/merger evolution, no numerical relativity, and no claim to solve the general two-body problem.
- **Extremal limit.** The limit $\alpha\to\infty$ is a singular shrinking-rod limit; convergence (34) is proved on compact sets away from the limiting points, not uniformly up to the degenerate horizons. The horizon areas remain finite ($4\pi m_i^2$) and the resulting MP solution is interpreted with its standard point-horizon geometry; near-horizon limiting geometry is not claimed here.
- **Thermodynamics.** (22) is an exact differential identity in the family; its thermodynamic reading uses the archived neutral definitions of $T_H,S,\ell,P$ and Smarr relations. No proof of a general charged strut energy theorem beyond this family is claimed.
- **Literature.** The Harrison transformation is classical (see `sources.md`); all formulas used are re-derived in §2 and checked symbolically. No literature-priority claim is made.

## 9. Verification

`verify.py` is deterministic (no network, fixed precision, no timestamps) and checks:
1. the algebraic identities (8) and the field-equation reduction, symbolically with `sympy`;
2. the area identities (9)–(15), charge/flux algebra, Smarr relations (11), area deficit (13), and all limits $v=0,d=0,\sigma\to0$;
3. the exact first-law coefficients (22)–(24) (all four partial derivatives vanish identically);
4. all near-merger series coefficients in (25)–(31), symbolically;
5. the extremal axis limits (34) and the observable limits (36);
6. 80-digit `mpmath` evaluations of identities at sample parameters, near-merger series ratios, and the MP limit, with saved residual diagnostics.

The saved output is `verify_output.txt` and ends with `ALL CHECKS PASSED`.
