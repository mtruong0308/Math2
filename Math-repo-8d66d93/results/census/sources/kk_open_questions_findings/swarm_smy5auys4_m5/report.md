# Rotating Kaluza–Klein black holes: exact thermodynamics, 4D EMD dictionary, and the finite-area extremal boundary

**Member:** `m5` (direction `d2`), swarm `smy5auys4`  
**Date:** 2026-12-18 (VM date)  
**Status:** complete, self-contained theorem with deterministic symbolic/rational verification. Settles roadmap item **B1** (rotating KK extremal boundary: first law/Smarr, regularity, map to 4D EMD), left open in `results/kk_findings/d1_emd_kk_uplift/report.md` §4.3(3), and provides a sharp explicit extremality bound.

---

## 0. Results at a glance

| Item | Result | Where |
|---|---|---|
| Geometry | The boosted Kerr black string in $D=5$ is Ricci-flat; the horizon is a smooth $S^2\times S^1$ at $r=r_+=m+\ell$, $\ell=\sqrt{m^2-b^2}$, with area $A_5=8\pi L_z c\,m(m+\ell)$, $c=\cosh\delta$. | Theorem 1(i) |
| Horizon quantities | $\chi=\partial_t+\Omega_H\partial_\phi+\Omega_z\partial_z$ with $\Omega_H=b/[2mc(m+\ell)]$, $\Omega_z=-\tanh\delta$; $\kappa=\ell/[2mc(m+\ell)]$, $T=\kappa/(2\pi)$. | Theorem 1(i) |
| Charges | In units $G_4=1$: $M=m(1+\frac12\sinh^2\delta)$, $J=mb\cosh\delta$, $Q=|P_z|=\frac12 m\sinh\delta\cosh\delta$, $S=2\pi m\cosh\delta(m+\ell)$. | Theorem 1(ii) |
| Laws | $dM=T\,dS+\Omega_H\,dJ+\Phi_H\,dQ$, $M=2TS+2\Omega_HJ+\Phi_HQ$ with $\Phi_H=\tanh\delta$; $2TS=\ell$, $S\Omega_H/\pi=b$; $M^2+\Sigma^2-4Q^2=(2TS)^2+(S\Omega_H/\pi)^2=m^2$, $\Sigma=-\sqrt3\,Q\Phi_H$. | Theorem 1(iii) |
| Extremal boundary | $S^2-(2\pi J)^2=4\pi^2c^2m^2[(m+\ell)^2-b^2]>0$; equality iff $\ell=0$ ($b=\pm m$), where $T=0$, $S_{\rm ext}=2\pi m^2c=2\pi|J|$, $A_5=8\pi L_z c\,m^2>0$. | Theorem 1(iv) |
| Sharp extremality bound | With $q=Q/M<1$, $j=J/M^2$, $j^2=f(q^2)-16c^2(m^2-b^2)/[m^2(c^2+1)^4]$ where $f(q^2)=\frac12[1-20q^2-8q^4+(1+8q^2)^{3/2}]$; hence $|J|\le M^2\sqrt{f(Q^2/M^2)}$, saturated iff $|b|=m$. | Corollary 1 |
| 4D dictionary | The 4D Einstein-frame metric, Kaluza–Klein gauge field and dilaton match the rotating KK solution of 2506.15798v2 exactly (Table 2), and all outer-horizon formulas of 2610.06037v1 are reproduced for $b\neq0$; the cubic and single-valued mass reconstruction are verified. | Theorem 1(v) |
| Horizon regularity | $K_5=K_{\rm Kerr}=48m^2(r^6-15b^2r^4y^2+15b^4r^2y^4-b^6y^6)/(r^2+b^2y^2)^6$, $y=\cos\theta$, is finite on $r=r_+$ for all $|b|\le m$; at extremality $K=48m^{-4}(1-15y^2+15y^4-y^6)/(1+y^2)^6$. For $b=0$, $T=1/(8\pi mc)>0$ if $m>0$: there is no finite-area static extremal member. | Theorem 1(vi) |

---

## 1. Conventions and the family

### 1.1 Actions and Kaluza–Klein ansatz

Five-dimensional vacuum Einstein gravity has action
$$S_5=\frac{1}{16\pi G_5}\int d^5x\sqrt{-g_5}\,R_5 ,\qquad G_4:=\frac{G_5}{L_z},$$
where $z\sim z+L_z$. We use the Kaluza–Klein reduction ansatz
$$ds_5^2=e^{\phi/\sqrt3}\,ds_4^2+e^{-2\phi/\sqrt3}\,(dz+A_\mu dx^\mu)^2 . \tag{1.1}$$
Then the standard reduction gives, modulo total derivatives,
$$S_4=\frac{1}{16\pi G_4}\int d^4x\sqrt{-g_4}
\left[R_4-\frac12(\partial\phi)^2-\frac14 e^{-\sqrt3\,\phi}F_{\mu\nu}F^{\mu\nu}\right],
\qquad F=dA. \tag{1.2}$$
This is the equal-coupling Einstein–Maxwell–dilaton (EMD) action with coupling $|a|=\sqrt3$ of 2610.06037v1 and, after the field redefinition below, the $|\gamma|=\sqrt3$ action of 2506.15798v2. Throughout the theorem we set $G_4=1$ (equivalently $G_5=L_z$); all thermodynamic identities are homogeneous and the $G_4$ dependence is fixed by the overall $1/(16\pi G_4)$ in (1.2).

### 1.2 Extremal Kerr seed and the boost

Let $m>0$, $b\in\mathbb R$ with $|b|<m$, and define
$$\Sigma=r^2+b^2\cos^2\theta,\qquad
\Delta=r^2-2mr+b^2,\qquad
\ell:=\sqrt{m^2-b^2}>0,\qquad
r_\pm:=m\pm\ell . \tag{1.3}$$
The four-dimensional Kerr metric with mass parameter $m$ and spin parameter $b$ is
$$ds^2_{\rm K}=g^K_{TT}dT^2+2g^K_{T\phi}dT\,d\phi+g^K_{rr}dr^2+g^K_{\theta\theta}d\theta^2+g^K_{\phi\phi}d\phi^2 , \tag{1.4}$$
with
$$g^K_{TT}=-\left(1-\frac{2mr}{\Sigma}\right),\quad
g^K_{T\phi}=-\frac{2mbr\sin^2\theta}{\Sigma},\quad
g^K_{rr}=\frac{\Sigma}{\Delta},\quad
g^K_{\theta\theta}=\Sigma,$$
$$g^K_{\phi\phi}=\frac{(r^2+b^2)^2-\Delta b^2\sin^2\theta}{\Sigma}\,\sin^2\theta . \tag{1.5}$$

Let $\delta\ge0$ (the sign of $\delta$ is the sign of the KK momentum; $z\to-z$ flips it), and put
$$c:=\cosh\delta,\qquad s:=\sinh\delta,\qquad c^2-s^2=1. \tag{1.6}$$
Take the seed $g_{\rm K}+dZ^2$ and perform the boost along the compact direction
$$T=c\,t+s\,z,\qquad Z=s\,t+c\,z ,\qquad z\sim z+L_z. \tag{1.7}$$
The resulting five-dimensional metric, in coordinates $(t,r,\theta,\phi,z)$, is
$$\boxed{\begin{aligned}
ds_5^2={}&g^K_{TT}\,(c\,dt+s\,dz)^2
+2g^K_{T\phi}\,(c\,dt+s\,dz)\,d\phi
+g^K_{\phi\phi}\,d\phi^2\\
&+\frac{\Sigma}{\Delta}\,dr^2+\Sigma\,d\theta^2
+(s\,dt+c\,dz)^2 .
\end{aligned}} \tag{1.8}$$
We write $y:=\cos\theta$ in the symbolic verification; then $\sin^2\theta=1-y^2$ and all metric components are rational functions of $(r,y)$.

### 1.3 Parameter dictionary to the archived literature

The family (1.8) is the rotating KK solution in the conventions used by the archived sources:

* **2506.15798v2:** their parameters are $(\mu,a,v)$ with $\mu=m$, $a=b$, $v=\tanh\delta=s/c$. Their four-dimensional scalar and gauge field are related to ours by
  $$\Phi_{2506}=\frac{\phi}{2}=-\frac{\sqrt3}{2}\ln B,\qquad
  B^2=g_{zz}=1+\frac{2mr\sinh^2\delta}{\Sigma},\qquad
  A_\mu^{(2506)}=\frac12 A_\mu . \tag{1.9}$$
  In particular their metric components are exactly our Einstein-frame metric components (Table 2 below).
* **2610.06037v1:** their parameters are $(m,b,\delta)$ and their equal-coupling KK formulas are exactly our $(M,J,S,T,\Omega_H,Q_i,\Phi_i,\Sigma)$ in (2.7)–(2.14) below, with the two-charge split $F_i=n_i F$, $n_1^2+n_2^2=1$.

The boost (1.7) with $b=0$ is the uniformly boosted Schwarzschild black string whose thermodynamics and Gregory–Laflamme threshold were archived in `kkhd4_kk_black_strings_momentum`.

---

## 2. Main theorem

### Theorem 1 (rotating KK black hole: geometry, thermodynamics, extremal boundary)

Let $m>0$, $|b|<m$, $\delta\ge0$, $L_z>0$, and define $c,s,\ell,r_\pm,\Sigma,\Delta$ by (1.3), (1.6). Let $g_5$ be the metric (1.8) on $\mathbb R_t\times(0,\infty)_r\times S^2\times S^1_z$ with $z\sim z+L_z$. Set $G_4=1$, $G_5=L_z$. Then:

**(i) Geometry and horizon.** $g_5$ is Ricci-flat. In coordinates $(t,r,y=\cos\theta,\phi,z)$,
$$\det g_5=-\Sigma^2,\qquad
g_{zz}=B^2=1+\frac{2mr\,s^2}{\Sigma}>0\quad(r>0). \tag{2.1}$$
The surface $r=r_+=m+\ell$ is a smooth non-degenerate Killing horizon with topology $S^2\times S^1$ and area
$$A_5=4\pi L_z\,c\,(r_+^2+b^2)=8\pi L_z\,c\,m(m+\ell). \tag{2.2}$$
The Killing vector
$$\chi=\partial_t+\Omega_H\partial_\phi+\Omega_z\partial_z,\qquad
\Omega_H=\frac{b}{2mc(m+\ell)}=\frac{b}{r_+^2+b^2}\frac1c,\qquad
\Omega_z=-\frac{s}{c}=-\tanh\delta, \tag{2.3}$$
is null and orthogonal to the horizon. Its surface gravity and temperature are
$$\kappa=\frac{\ell}{2mc(m+\ell)},\qquad
T=\frac{\kappa}{2\pi}=\frac{\ell}{4\pi mc(m+\ell)}. \tag{2.4}$$

**(ii) Conserved charges and entropy.** Define the asymptotic 4D Einstein-frame metric $g_4$ and fields $(\phi,A)$ by (1.1), and the asymptotic ADM charges in the rest frame at infinity. Then
$$\begin{aligned}
-g^4_{tt}&=1-\frac{m(c^2+1)}{r}+O(r^{-2}),&
g^4_{rr}&=1+\frac{m(c^2+1)}{r}+O(r^{-2}),\\
g^4_{t\phi}&=-\frac{2mbc\,\sin^2\theta}{r}+O(r^{-2}),&
g^5_{tz}&=\frac{2mcs}{r}+O(r^{-2}),\\
\phi&=-\frac{\sqrt3\,m s^2}{r}+O(r^{-2})=:\frac{2\Sigma_{\rm dil}}{r}+O(r^{-2}),
& g_{zz}&=1+\frac{2ms^2}{r}+O(r^{-2}).
\end{aligned} \tag{2.5}$$
Hence, with $S=A_5/(4G_5)$ and the 5D ADM momentum boundary integral,
$$\boxed{\begin{gathered}
M=m\left(1+\frac12 s^2\right)=\frac{m(c^2+1)}{2},\qquad
J=mbc,\qquad |P_z|=\frac12 msc,\\
Q:=\frac{1}{16\pi}\int_{S^2_\infty}e^{-\sqrt3\phi}\,{*F}
=\frac12 msc=|P_z|,\qquad
S=2\pi mc(m+\ell),\\
\Sigma_{\rm dil}:=-\frac{\sqrt3}{2}m s^2 ,
\end{gathered}} \tag{2.6}$$
where $P_z=-\frac12 msc$ in the orientation of (1.7), so the physical KK momentum magnitude is $Q$.

**(iii) First law, Smarr relation, and exact identities.** With
$$\Phi_H:=\tanh\delta=\frac{s}{c}, \tag{2.7}$$
the charges (2.6) and potentials (2.4), (2.7) satisfy identically
$$\boxed{\begin{aligned}
dM&=T\,dS+\Omega_H\,dJ+\Phi_H\,dQ,\\
M&=2TS+2\Omega_HJ+\Phi_HQ,\\
2TS&=\ell,\qquad \frac{S\Omega_H}{\pi}=b,\\
\Sigma_{\rm dil}&=-\sqrt3\,Q\Phi_H,\\
M^2+\Sigma_{\rm dil}^2-4Q^2&=m^2=\ell^2+b^2
=(2TS)^2+\left(\frac{S\Omega_H}{\pi}\right)^2 .
\end{aligned}} \tag{2.8}$$
The first line is an identity on the three-parameter family $(m,b,\delta)$ at fixed $L_z$ (if $L_z$ is varied, an additional tension term $\tau\,dL_z$ is required, as in the archived `kkhd4` analysis); the last line is the rotating Christodoulou–Ruffini-type identity of 2610.06037v1 in the equal-coupling KK sector.

**(iv) Extremal boundary.** The entropy and angular momentum satisfy
$$\boxed{S^2-4\pi^2J^2=4\pi^2c^2m^2\bigl[(m+\ell)^2-b^2\bigr]>0
\quad\text{for }|b|<m.} \tag{2.9}$$
Equality holds iff $\ell=0$, i.e. $|b|=m$. On this boundary
$$\boxed{T=0,\qquad S_{\rm ext}=2\pi m^2c=2\pi|J|,\qquad
A_5^{\rm ext}=8\pi L_z\,c\,m^2>0.} \tag{2.10}$$
The extremal boundary is a finite-area rotating horizon; it has $|J|>0$ for every finite $\delta$ and $m>0$.

**(v) 4D Einstein–Maxwell–dilaton dictionary.** The reduction (1.1) of (1.8) gives exactly the rotating KK solution of 2506.15798v2 with $(\mu,a,v)=(m,b,\tanh\delta)$:
$$g^4_{\mu\nu}=\text{the }(\mathrm{KK})\text{ metric of 2506.15798v2},\qquad
\phi=2\Phi_{2506},\qquad
A=2A_{2506}, \tag{2.11}$$
and the thermodynamic dictionary of Table 2. Equivalently, all formulas quoted in 2610.06037v1 for the equal-coupling KK branch hold for $b\neq0$ and are reproduced by (2.6)–(2.8); in particular the cubic equation and single-valued mass reconstruction
$$\cosh^3\delta-\cosh\delta=\frac{8L\,Q^2}{J^2+L^2},\qquad
L:=\frac{S}{2\pi},\qquad
M^2=\frac{(J^2+L^2)(c^2+1)^2}{8Lc}, \tag{2.12}$$
hold identically, with $L>|J|$ on the outer branch.

**(vi) Horizon curvature and regularity.** The five-dimensional Kretschmann scalar equals the four-dimensional Kerr Kretschmann scalar (the boost and the fifth flat direction are isometries):
$$K_5=K_{\rm Kerr}
=\frac{48m^2\left(r^6-15b^2r^4y^2+15b^4r^2y^4-b^6y^6\right)}
{(r^2+b^2y^2)^6},\qquad y=\cos\theta . \tag{2.13}$$
On the horizon $r=r_+\ge m>0$, the denominator satisfies
$r_+^2+b^2y^2\ge r_+^2\ge m^2>0$, so $K_5$ is finite everywhere on the horizon for all $|b|\le m$. At the extremal boundary $b=m$, $r_+=m$,
$$\boxed{K_5^{\rm ext}(y)=\frac{48}{m^4}\,
\frac{1-15y^2+15y^4-y^6}{(1+y^2)^6},\qquad |y|\le1,} \tag{2.14}$$
which is bounded and regular on the horizon. In particular the horizon data $(g_{zz},\det g_{\rm horizon},A_5,K_5)$ remain finite and non-degenerate as $b\to\pm m$.

---

### Corollary 1 (sharp extremality bound in $(M,J,Q)$)

Write $q:=Q/M\in[0,1)$ and $j:=J/M^2$. Then
$$q^2=\frac{u(u-1)}{(1+u)^2},\qquad
j^2=\frac{16(b/m)^2\,u}{(1+u)^4},\qquad u:=c^2\ge1, \tag{2.15}$$
and consequently
$$\boxed{\;j^2=f(q^2)-\frac{16c^2(m^2-b^2)}{m^2(c^2+1)^4}\;},\qquad
f(q^2):=\frac12\left[1-20q^2-8q^4+(1+8q^2)^{3/2}\right]. \tag{2.16}$$
Therefore every member of the family satisfies the sharp bound (within this three-parameter family; no claim is made for more general KK black holes)
$$\boxed{\;\frac{J^2}{M^4}\le f\!\left(\frac{Q^2}{M^2}\right)
=\frac12\left[1-20\frac{Q^2}{M^2}-8\frac{Q^4}{M^4}
+\left(1+8\frac{Q^2}{M^2}\right)^{3/2}\right],\;} \tag{2.17}$$
with equality iff $|b|=m$ (extremal boundary). In particular $|J|<M^2$ for $Q=0$ (Kerr extremality), and $Q<M$ for all finite parameters:
$$M^2-Q^2=\frac{m^2}{4}(3c^2+1)>0. \tag{2.18}$$
Equivalently, on the extremal boundary the parametric relation is
$$\frac{Q}{M}=\frac{c\sqrt{c^2-1}}{1+c^2},\qquad
\frac{|J|}{M^2}=\frac{4c}{(1+c^2)^2},\qquad c\ge1. \tag{2.19}$$

---

## 3. Proof

All algebraic identities below are exact rational-function identities in $(m,b,c,s,\ell)$ subject to
$$c^2-s^2=1,\qquad \ell^2=m^2-b^2,\qquad r_+=m+\ell . \tag{3.1}$$
They are checked deterministically in `verify.py`; the symbolic 4D Kerr Ricci-flatness check and exact rational-point checks of curvature and surface gravity are included there. The proof records the analytic steps.

### 3.1 Ricci-flatness and determinant

The Kerr metric (1.4)–(1.5) is vacuum: a direct symbolic calculation in coordinates $(T,r,y=\cos\theta,\phi)$ gives $R^K_{ab}=0$ for all ten independent components (verified in `verify.py`, step 2; see `verify_output.txt`). The five-dimensional metric (1.8) is, by construction, the pullback
$$g_5=P^T\left(g_{\rm K}\oplus 1\right)P,\qquad
P=\begin{pmatrix}c&0&0&0&s\\0&1&0&0&0\\0&0&1&0&0\\0&0&0&1&0\\s&0&0&0&c\end{pmatrix}, \tag{3.2}$$
under the constant invertible linear change of coordinates (1.7); all 25 component identities are checked in `verify.py`. Since $g_{\rm K}\oplus dZ^2$ is Ricci-flat and $P$ is constant, $g_5$ is Ricci-flat.

In coordinates $(t,r,y,\phi,z)$, the Kerr block gives
$$\det g_5=-(\Sigma)^2, \tag{3.3}$$
and
$$g_{zz}=c^2+s^2g^K_{TT}
=c^2+s^2\left(-1+\frac{2mr}{\Sigma}\right)
=1+\frac{2mrs^2}{\Sigma}>0\qquad(r>0), \tag{3.4}$$
because $\Sigma=r^2+b^2y^2>0$ and $m>0$, $s^2\ge0$. This proves (2.1).

### 3.2 Horizon, area, null generator and surface gravity

Using $\ell^2=m^2-b^2$,
$$\Delta(r_+)=r_+^2-2mr_++b^2
=(m+\ell)^2-2m(m+\ell)+b^2=\ell^2-m^2+b^2=0. \tag{3.5}$$
On $r=r_+$, let $G_h$ be the $3\times3$ induced spatial metric in coordinates $(y,\phi,z)$ at $t=\text{const}$. Direct calculation gives
$$\det G_h=c^2(r_+^2+b^2)^2, \tag{3.6}$$
constant in $y$. Since $y=\cos\theta$ ranges over $[-1,1]$ and $\phi$ over $[0,2\pi]$, and $z$ over $[0,L_z]$,
$$A_5=\int_{-1}^{1}dy\int_0^{2\pi}d\phi\int_0^{L_z}dz\;\sqrt{\det G_h}
=L_z\cdot2\cdot2\pi\cdot c(r_+^2+b^2)
=4\pi L_z c(r_+^2+b^2), \tag{3.7}$$
which is (2.2) because $r_+^2+b^2=(m+\ell)^2+b^2=2m(m+\ell)$.

For $\chi^a=(1,0,0,\Omega_H,\Omega_z)$ in coordinates $(t,r,\theta,\phi,z)$, solving $g_{ab}\chi^b=0$ at $r=r_+$ gives
$$\Omega_H=\frac{b}{2mc(m+\ell)},\qquad \Omega_z=-\frac{s}{c}; \tag{3.8}$$
all three equations are checked exactly in `verify.py`. Thus $\chi$ is null and normal to the horizon.

To obtain $\kappa$, push $\chi$ forward under the boost (1.7). Since
$$\partial_t=c\,\partial_T+s\,\partial_Z,\qquad
\partial_z=s\,\partial_T+c\,\partial_Z, \tag{3.9}$$
we get
$$\chi\longmapsto (c+\Omega_zs)\,\partial_T+\Omega_H\partial_\phi+(s+\Omega_zc)\,\partial_Z
=\frac1c\left(\partial_T+c\Omega_H\partial_\phi\right)
=\frac1c\left(\partial_T+\Omega_K\partial_\phi\right), \tag{3.10}$$
where $c\Omega_H=b/(2m(m+\ell))=b/(r_+^2+b^2)=\Omega_K$ is the Kerr horizon angular velocity. Constant rescaling of a Killing generator by $1/c$ scales surface gravity by $1/c$, and the Kerr surface gravity is
$$\kappa_{\rm K}=\frac{r_+-r_-}{2(r_+^2+b^2)}
=\frac{\ell}{2m(m+\ell)}. \tag{3.11}$$
(As an independent exact check, `verify.py` evaluates
$\kappa_{\rm K}^2=-\frac14(\nabla N)^2/N$ with $N=\chi^2$ directly at two rational parameter points.) Hence
$$\kappa=\frac{\kappa_{\rm K}}{c}=\frac{\ell}{2mc(m+\ell)},\qquad
T=\frac{\kappa}{2\pi}=\frac{\ell}{4\pi mc(m+\ell)}. \tag{3.12}$$
This proves (2.3)–(2.4).

### 3.3 Asymptotic charges from the 4D reduction

From (1.1), the 4D Einstein-frame metric and gauge field are
$$g^4_{\mu\nu}=B\left(g^{(5)}_{\mu\nu}-\frac{g^{(5)}_{z\mu}g^{(5)}_{z\nu}}{B^2}\right),
\qquad A_\mu=\frac{g^{(5)}_{z\mu}}{B^2},
\qquad B^2=g^{(5)}_{zz}, \tag{3.13}$$
while $\phi=-\frac{\sqrt3}{2}\ln B^2$. Expanding at $r\to\infty$ (with $y=\cos\theta$, $S_2=1-y^2$):
$$\begin{aligned}
-g^4_{tt}&=1-\frac{m(c^2+1)}{r}+O(r^{-2}),&
g^4_{rr}&=1+\frac{m(c^2+1)}{r}+O(r^{-2}),\\
g^4_{t\phi}&=\frac{2bcm(y^2-1)}{r}+O(r^{-2})
=-\frac{2mbc\sin^2\theta}{r}+O(r^{-2}),&
g^5_{tz}&=\frac{2mcs}{r}+O(r^{-2}),\\
\phi&=-\frac{\sqrt3\,m s^2}{r}+O(r^{-2}),&
B^2&=1+\frac{2ms^2}{r}+O(r^{-2}),
\end{aligned} \tag{3.14}$$
and the radial electric flux obeys
$$\lim_{r\to\infty}r^2e^{-\sqrt3\phi}F_{rt}
=\lim_{r\to\infty}r^2B^2\partial_r A_t=-2mcs . \tag{3.15}$$
Standard ADM asymptotics in four dimensions with $G_4=1$ give
$$\begin{aligned}
M&=\frac12\lim_{r\to\infty}r\left(1+g^4_{tt}\right)
=\frac12\lim_{r\to\infty}r\left(g^4_{rr}-1\right)
=\frac{m(c^2+1)}{2},\\
J&=-\frac12\lim_{r\to\infty}\frac{r\,g^4_{t\phi}}{\sin^2\theta}
=mbc .
\end{aligned} \tag{3.16}$$
The 5D ADM momentum boundary integral (with $G_5=L_z$, $G_4=1$) gives
$$P_z=\frac{1}{16\pi G_5}\int_{S^2_\infty\times S^1}\partial_r h_{tz}\,dS_r
=\frac{4\pi L_z}{16\pi L_z}\left(-2mcs\right)=-\frac12 msc, \tag{3.17}$$
so $|P_z|=\frac12msc$. With the orientation $(t,r,\theta,\phi)$ positive and ${*}(dr\wedge dt)=-r^2\sin\theta\,d\theta\wedge d\phi$,
$$Q=\frac{1}{16\pi}\int_{S^2_\infty}e^{-\sqrt3\phi}\,{*F}
=-\frac14\lim_{r\to\infty}r^2e^{-\sqrt3\phi}F_{rt}
=\frac12msc . \tag{3.18}$$
The dilaton asymptotic gives $\Sigma_{\rm dil}=-\frac{\sqrt3}{2}ms^2$. Finally $S=A_5/(4G_5)=2\pi mc(m+\ell)$. This proves (2.5)–(2.6).

The horizon potential is
$$\Phi_H:=\left(\chi\cdot A\right)\big|_H-\left(\chi\cdot A\right)\big|_\infty
=\left(A_t+\Omega_HA_\phi\right)\big|_{r=r_+}
=\frac{s}{c}=\tanh\delta. \tag{3.19}$$
Direct substitution gives $A_t+\Omega_HA_\phi=\tanh\delta$ identically in $y$; this is checked exactly in `verify.py`.

### 3.4 First law, Smarr relation, and exact identities

Viewing $M,J,S,Q,\Phi_H$ as functions of the independent parameters $(m,b,\delta)$ via (2.6), direct differentiation using $\ell=\sqrt{m^2-b^2}$ gives
$$dM-T\,dS-\Omega_H\,dJ-\Phi_H\,dQ=0. \tag{3.20}$$
All terms are rational in $(m,b,c,s,\ell)$; after using $\ell^2=m^2-b^2$ and $c^2-s^2=1$ the residual is exactly zero (checked in `verify.py`). The integrated identities follow algebraically:
$$2TS=\frac{2\ell\cdot 2\pi mc(m+\ell)}{4\pi mc(m+\ell)}=\ell, \qquad
\frac{S\Omega_H}{\pi}=\frac{2\pi mc(m+\ell)}{\pi}\frac{b}{2mc(m+\ell)}=b, \tag{3.21}$$
$$\Phi_HQ=\frac{s}{c}\cdot\frac12msc=\frac12ms^2, \tag{3.22}$$
and hence
$$2TS+2\Omega_HJ+\Phi_HQ
=\ell+\frac{b^2}{m+\ell}+\frac12ms^2
=\ell+(m-\ell)+\frac12ms^2
=m\left(1+\frac12s^2\right)=M. \tag{3.23}$$
For the scalar charge and the rotating identity,
$$\Sigma_{\rm dil}+\sqrt3Q\Phi_H
=-\frac{\sqrt3}{2}ms^2+\sqrt3\cdot\frac12msc\cdot\frac{s}{c}=0, \tag{3.24}$$
$$\begin{aligned}
M^2+\Sigma_{\rm dil}^2-4Q^2
&=m^2\left(1+\frac12s^2\right)^2+\frac34m^2s^4-m^2s^2c^2\\
&=m^2\left(1+s^2+\frac14s^4+\frac34s^4-s^2(1+s^2)\right)\\
&=m^2=\ell^2+b^2=(2TS)^2+\left(\frac{S\Omega_H}{\pi}\right)^2 .
\end{aligned} \tag{3.25}$$
This proves (2.8).

### 3.5 Extremal boundary and the sharp bound

From (3.21) and $J=mbc$,
$$S^2-4\pi^2J^2
=4\pi^2m^2c^2\left[(m+\ell)^2-b^2\right]. \tag{3.26}$$
Now $(m+\ell)^2-b^2=(m+\ell-b)(m+\ell+b)>0$ because $\ell>0$ and $m>|b|$; equivalently
$(m+\ell)^2-b^2=2\ell(m+\ell)>0$. Hence (2.9). It vanishes iff $\ell=0$ iff $b^2=m^2$, where $r_+=m$, $T=0$, $S=2\pi m^2c$, $J=m^2c$ (with sign of $b$), and
$A_5=8\pi L_z c m^2>0$. This proves (2.10).

For the sharp bound, set $u=c^2\ge1$ and $q=Q/M$, $j=J/M^2$. Using (2.6),
$$q^2=\frac{\frac14m^2s^2c^2}{m^2(c^2+1)^2/4}
=\frac{c^2(c^2-1)}{(c^2+1)^2}
=\frac{u(u-1)}{(1+u)^2}, \tag{3.27}$$
$$j^2=\frac{m^2b^2c^2}{m^4(c^2+1)^4/16}
=\frac{16(b/m)^2u}{(1+u)^4}. \tag{3.28}$$
In particular
$$1+8q^2
=\frac{(1+u)^2+8u(u-1)}{(1+u)^2}
=\frac{9u^2-6u+1}{(1+u)^2}
=\frac{(3u-1)^2}{(1+u)^2}, \tag{3.29}$$
and since $u\ge1$, $(1+8q^2)^{1/2}=(3u-1)/(1+u)$. A direct rational simplification gives
$$\begin{aligned}
\frac12\left[1-20q^2-8q^4+(1+8q^2)^{3/2}\right]
&=\frac12\left[1-\frac{20u(u-1)}{(1+u)^2}
-\frac{8u^2(u-1)^2}{(1+u)^4}
+\frac{(3u-1)^3}{(1+u)^3}\right]\\
&=\frac{16u}{(1+u)^4}. \tag{3.30}
\end{aligned}$$
Comparing with (3.28),
$$f(q^2)-j^2
=\frac{16u}{(1+u)^4}\left[1-\frac{b^2}{m^2}\right]
=\frac{16c^2(m^2-b^2)}{m^2(c^2+1)^4}>0 \tag{3.31}$$
for $|b|<m$, with equality iff $|b|=m$. This is (2.16)–(2.17). The parametric form (2.19) follows by setting $b=m$ in (3.27)–(3.28):
$q^2=u(u-1)/(1+u)^2$ and $j^2=16u/(1+u)^4$, i.e. $q=c\sqrt{c^2-1}/(1+c^2)$ and $j=4c/(1+c^2)^2$. Finally (2.18) is
$$M^2-Q^2=\frac{m^2(c^2+1)^2}{4}-\frac{m^2s^2c^2}{4}
=\frac{m^2}{4}\left(c^4+2c^2+1-c^4+c^2\right)
=\frac{m^2}{4}(3c^2+1)>0. \tag{3.32}$$

### 3.6 4D Einstein–Maxwell–dilaton dictionary

Equations (3.13) evaluated on (1.8) give, after simplification using $c^2-s^2=1$,
$$\begin{aligned}
g^4_{tt}&=-\frac{\Delta-b^2\sin^2\theta}{B\Sigma},&
g^4_{rr}&=\frac{\Sigma B}{\Delta},&
g^4_{\theta\theta}&=\Sigma B,\\
g^4_{\phi\phi}&=\left[B(r^2+b^2)+\frac{b^2\sin^2\theta\,(2mr/\Sigma)}{B}\right]\sin^2\theta,&
g^4_{t\phi}&=-\frac{b\sin^2\theta\,(2mr/\Sigma)\,c}{B},
\end{aligned} \tag{3.33}$$
with $B=\sqrt{1+2mrs^2/\Sigma}$. These are exactly the components of the $(\mathrm{KK})$ metric of 2506.15798v2 with $\mu=m$, $a=b$, $v=\tanh\delta=s/c$ (noting that 2506 writes the off-diagonal $dt\,d\phi$ coefficient as twice the metric component; their line element equals ours). The gauge field is
$$A_t=\frac{cs(1+g^K_{TT})}{B^2}=\frac{2sc\,mr}{\Sigma B^2},\qquad
A_\phi=\frac{s\,g^K_{T\phi}}{B^2}=-\frac{2smbr\sin^2\theta}{\Sigma B^2}, \tag{3.34}$$
while 2506.15798v2 eq. (KK12) reads, with $v=s/c$,
$$A^{(2506)}_t=\frac{vZ}{2(1-v^2)B^2}=\frac{sc\,mr}{\Sigma B^2},\qquad
A^{(2506)}_\phi=-\frac{vZ\,b\sin^2\theta}{2\sqrt{1-v^2}B^2}
=-\frac{smbr\sin^2\theta}{\Sigma B^2},\qquad Z=\frac{2mr}{\Sigma}, \tag{3.35}$$
so $A=2A^{(2506)}$. Also $\phi=-\sqrt3\ln B=2\Phi_{2506}$ with $\Phi_{2506}=-\frac{\sqrt3}{2}\ln B$. This proves (2.11).

The thermodynamic dictionary is collected in Table 2. The 2610.06037v1 equal-coupling KK formulas are equations (2.6)–(2.8) (their $Q_i=\frac12 n_i msc$, $\Phi_i=n_i\tanh\delta$, $\sum_iQ_i^2=Q^2$, so $\sum_i\Phi_iQ_i=\Phi_HQ$). For the single-valued mass function, one has
$$L:=\frac{S}{2\pi}=mc(m+\ell),\qquad
J^2+L^2=m^2c^2\left[b^2+(m+\ell)^2\right]
=2m^2cL, \tag{3.36}$$
using $b^2+(m+\ell)^2=2m(m+\ell)$, and
$$Q^2=\frac14m^2c^2s^2=\frac14m^2c^2(c^2-1). \tag{3.37}$$
Hence
$$\frac{8LQ^2}{J^2+L^2}
=\frac{8L\cdot\frac14m^2c^2s^2}{2m^2cL}
=cs^2=c(c^2-1)=c^3-c, \tag{3.38}$$
which is (2.12) first equation. Moreover
$$\frac{(J^2+L^2)(c^2+1)^2}{8Lc}
=\frac{2m^2cL(c^2+1)^2}{8Lc}
=\frac{m^2(c^2+1)^2}{4}=M^2, \tag{3.39}$$
which is (2.12) second equation. Finally
$$\ell=\frac{L^2-J^2}{2Lmc} \tag{3.40}$$
is an identity on the outer branch (both sides equal $\ell$ after substituting $L$, $J$). This proves (2.12).

### 3.7 Kretschmann scalar and regularity

Because (1.8) is a pullback of $g_{\rm K}\oplus dZ^2$ by a constant map, its Riemann tensor is the Kerr Riemann tensor in the first four directions and zero in the fifth; hence
$K_5=R_{ABCD}R^{ABCD}=K_{\rm Kerr}$. A direct symbolic/rational computation in coordinates $(T,r,y,\phi)$ gives
$$K_{\rm Kerr}
=\frac{48m^2\left(r^6-15b^2r^4y^2+15b^4r^2y^4-b^6y^6\right)}
{(r^2+b^2y^2)^6}. \tag{3.41}$$
In `verify.py` this formula is checked by exact rational arithmetic (not floating point) at four independent rational parameter points, including $b=0$, $b=1/4$, $b=3/5$, and $m=7/5,b=2/3$. At $r=r_+\ge m>0$ the denominator is $(r_+^2+b^2y^2)^6\ge r_+^{12}\ge m^{12}>0$, and the numerator is a bounded polynomial on $|y|\le1$; thus $K_5$ is finite on the entire horizon for every $|b|\le m$. At $b=m$, $r_+=m$, the expression reduces to (2.14),
$$K_5^{\rm ext}(y)=\frac{48}{m^4}\frac{1-15y^2+15y^4-y^6}{(1+y^2)^6}, \tag{3.42}$$
whose denominator satisfies $1+y^2>0$ for real $y$ (its discriminant is $-4<0$). Together with $g_{zz}=B^2>0$, the smooth horizon cross-section (3.6), and the finite nonzero area (2.10), this proves that the extremal limit is a finite-area regular horizon in the sense of finite curvature invariants and smooth horizon data. In ingoing Kerr coordinates the Kerr metric has no $\Delta^{-1}$ singular coefficients at $\Delta=0$ (the limit $\Delta=(r-m)^2$ is smooth); the boost (1.7) is a constant linear map, and the Einstein-frame reduction (3.13) has $B^2>0$ on the horizon. Thus the four-dimensional EMD geometry is likewise regular at the extremal horizon.

For $b=0$, $\ell=m$, $r_+=2m$, and
$$T=\frac{1}{8\pi mc}>0\qquad(m>0), \tag{3.43}$$
so a static member of this family has a non-degenerate horizon for every finite $m>0$; in the variables $p=2mc^2$, $q=2ms^2$ of `d1_emd_kk_uplift` this is exactly its boosted-Schwarzschild/GMGHS family (with mass $M=(2p-q)/4$, $Q_e=\sqrt{pq}/2$). The static extremal $pp$-wave of the archived static analysis (`d1_emd_kk_uplift`) is not a finite-$m$ member of this family but the singular endpoint $m\to0$, $c\to\infty$ with $p=2mc^2$ and $q=2ms^2$ held fixed. This completes the proof of Theorem 1 and Corollary 1.

---

## 4. Verification

`verify.py` performs the full deterministic check (exact SymPy rational arithmetic, no floating point, no randomness). The final saved output is `verify_output.txt`, ending in `ALL CHECKS PASSED`.

What is checked:

1. **Boost identity:** all 25 components of (1.8) equal $P^T(g_{\rm K}\oplus1)P$.
2. **4D Kerr Ricci flatness:** all ten independent components of $R^K_{ab}$ are exactly zero (symbolic computation in $(T,r,y,\phi)$).
3. **Determinant and warp factor:** $\det g_5=-\Sigma^2$, $g_{zz}=1+2mrs^2/\Sigma$.
4. **Horizon:** $\Delta(r_+)=0$, horizon 3-metric determinant $c^2(r_+^2+b^2)^2$, area $8\pi L_zcm(m+\ell)$, null generator $g(\chi,\cdot)=0$, boost pushforward.
5. **Surface gravity:** direct rational-point evaluation of $\kappa_{\rm K}^2=-\frac14(\nabla N)^2/N$ at two parameter points, plus the exact boost scaling $\kappa=\kappa_{\rm K}/c$.
6. **Asymptotic charges:** exact rational coefficients of the $1/r$ expansions giving $M,J,P_z,Q,\Sigma_{\rm dil}$.
7. **Thermodynamics:** exact differential first law, Smarr relation, $2TS=\ell$, $S\Omega_H/\pi=b$, Ward identity, rotating identity.
8. **Dictionary to 2506.15798v2 and 2610.06037v1:** all metric components, $A=2A_{2506}$, $\phi=2\Phi_{2506}$, all thermodynamic formulas, cubic equation, mass formula, reconstruction identities.
9. **Extremality:** entropy inequality factor, $T=0$ and $S=2\pi|J|$ at $\ell=0$, parametric identities (2.15), exact bound residual (2.16), saturation, and $Q<M$.
10. **Curvature:** exact rational-point checks of (2.13) at four parameter sets; horizon/extremal limit (2.14); positivity of the extremal denominator; $b=0$ temperature.

---

## 5. Scope, limitations, and what is not claimed

* **Only the explicit three-parameter family (1.8).** We do not classify all 5D KK black holes, prove uniqueness, or address localized/inhomogeneous black strings, multi-black-hole configurations, squashed horizons, or external-field solutions.
* **Fixed compactification length.** The first law and Smarr relation (2.8) are stated at fixed $L_z$. A variation of $L_z$ requires the tension term $\tau\,dL_z$; the $b=0$ boosted-string tension/first law was archived in `kkhd4_kk_black_strings_momentum` and is not re-derived here.
* **No claim about $z$-dependent perturbations or dynamical/thermodynamic stability.** The first law and Smarr relation are checked on the family; local thermodynamic stability (Hessian/specific heats) and Gregory–Laflamme-type stability of rotating KK strings are not analyzed here (the neutral $D=5$ GL threshold is archived in `d2_gl_black_strings`; the boosted uniform $b=0$ threshold in `kkhd4_kk_black_strings_momentum`).
* **Regularity is horizon regularity at finite curvature and smooth horizon data.** The Kerr ring singularity at $r=0$, $\Sigma=0$ remains inside the horizon; we do not claim geodesic completeness, absence of an inner singularity, or global Penrose-diagram/analyticity statements.
* **No higher-derivative or quantum corrections.** The result is classical 5D vacuum KK gravity; $\alpha'$ corrections, Gauss–Bonnet terms, and quantum/tower effects are outside this direction.
* **Literature status.** All cited arXiv items are treated as preprints cached in the archive; no journal status or priority claim is made. Our new material is the exact derivation/check of the $b\neq0$ rotating branch, the explicit sharp bound (2.17), the exact extremal Kretschmann expression (2.14), and the complete dictionary check.

---

## 6. Relation to the archived work

* `results/kk_findings/d1_emd_kk_uplift/report.md` solved the static $b=0$ (GMGHS $\gamma=\sqrt3$) sector, its 5D uplift, and its $pp$-wave extremal limit, and verified only the $b=0$ limit of 2610.06037v1's rotating formulas. Its §4.3 item 3 explicitly lists "No rotating/squashed extension of the extremal proof. The rotating KK extremal branch has a finite-area boundary [2506.15798v2, 2610.06037v1]; we only verify its $b=0$ static limit." Roadmap item **B1** (`results/kk_roadmap.md`, row B1) asks precisely to "Verify 2610.06037 thermodynamics symbolically beyond $b=0$; check extremal limit and horizon regularity; map to 4D EMD variables." The present theorem does that and adds the closed-form sharp extremality bound (2.17).
* `results/kk_findings/kkhd4_kk_black_strings_momentum/report.md` treats the boosted uniform string ($b=0$) in general $D$ and its boosted GL threshold. Our $b\to0$ limit reproduces its $D=5$ charges, temperature and entropy (checked in `verify.py`); the present theorem extends the charged/rotating sector $b\neq0$.
* `d2_gl_black_strings` (GL threshold and endpoint) and the p-adic/fractional archives are not touched.
* Primary-source formulas used: 2506.15798v2 eq. (KK), (KK12), (KKs1) and 2610.06037v1 equal-coupling KK section. All were read from the archive caches listed in `sources.md`; no new literature was fetched.

---

## 7. Tables

### Table 1. Main quantities (units $G_4=1$)

| Quantity | Formula |
|---|---|
| $M$ | $m(1+\frac12\sinh^2\delta)=\frac{m(c^2+1)}{2}$ |
| $J$ | $mbc$ |
| $Q=|P_z|$ | $\frac12msc$ |
| $S$ | $2\pi mc(m+\ell)$ |
| $T$ | $\ell/[4\pi mc(m+\ell)]$ |
| $\Omega_H$ | $b/[2mc(m+\ell)]$ |
| $\Omega_z$ | $-\tanh\delta$ |
| $\Phi_H$ | $\tanh\delta$ |
| $\Sigma_{\rm dil}$ | $-\frac{\sqrt3}{2}ms^2$ |
| $A_5$ | $8\pi L_z c\,m(m+\ell)$ |

### Table 2. Dictionary to 2506.15798v2 ($v=\tanh\delta$, $\mu=m$, $a=b$, $r_+=m+\ell$)

| Quantity | Present (ours) | 2506.15798v2 |
|---|---|---|
| $M$ | $m(1+\frac12s^2)$ | $\mu(2-v^2)/[2(1-v^2)]$ |
| $J$ | $mbc$ | $b(r_+^2+b^2)/(2r_+\sqrt{1-v^2})$ |
| $S=A_H/4$ | $2\pi mc(m+\ell)$ | $\pi(r_+^2+b^2)/\sqrt{1-v^2}$ |
| $T$ | $\ell/[4\pi mc(m+\ell)]$ | $(r_+^2-b^2)\sqrt{1-v^2}/[4\pi r_+(r_+^2+b^2)]$ |
| $\Omega_H$ | $b/[2mc(m+\ell)]$ | $b\sqrt{1-v^2}/(r_+^2+b^2)$ |
| $Q$ | $\frac12msc$ | $mv/(1-v^2)=2Q$ |
| $\Phi_H$ | $\tanh\delta$ | $v/2=\Phi_H/2$ |
| $\phi$ | $-\sqrt3\ln B$ | $2\Phi_{2506}$, $\Phi_{2506}=-\frac{\sqrt3}{2}\ln B$ |
| $A_\mu$ | $A_\mu$ | $A_\mu^{(2506)}=\frac12A_\mu$ |

All rows are checked symbolically in `verify.py`.
