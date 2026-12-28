# A charged dilatonic Kaluza–Klein black string with charge-independent Gregory–Laflamme threshold

**Member:** m6 (swarm `smy5auys4`, direction `d8`, Cluster H)  
**Files:** `report.md`, `sources.md`, `verify.py`, `verify_output.txt`  
**Scope:** one narrow, complete, self-contained result on a charged/dilatonic Kaluza–Klein black-string family: exact solution, exact thermodynamics, and an exact charge-independence theorem for the static linearized spectrum and the Gregory–Laflamme (GL) threshold.

---

## 0. Result at a glance

| Item | Content |
|---|---|
| **Seed geometry** | The six-dimensional Ricci-flat product $\mathcal S_4(r_h)\times T^2_{L_1,L_2}$ (four-dimensional Schwarzschild times a two-torus), boosted along the second torus factor $Z_2$ by rapidity $\alpha$ and Kaluza–Klein (KK) reduced on the boost circle $w$. |
| **New 5D family** | A one-parameter charged dilatonic black string in five-dimensional Einstein–Maxwell–dilaton (EMD) theory with coupling $a=\sqrt{8/3}$; explicit metric, dilaton and KK gauge field in (1)–(7). It reduces to the neutral uniform 5D black string at $\alpha=0$. |
| **New thermodynamic identities** | Exact ADM mass, electric charge, potential, temperature, entropy and tension (10)–(15); exact first law $dM=T\,dS+\Phi_H\,dQ+\tau\,dL_1$, Smarr relation $M=TS+\Phi_H Q+\tau L_1$; charge bound $0\le Q/M<1$ saturated at the singular extremal boundary; sharp entropy inequality at fixed $(M,L_1)$: $S(M,Q,L_1)\le S(M,0,L_1)$ with $S/S_{\rm neutral}=4\sqrt C/(1+C)^2\le1$, $C=\cosh^2\alpha$; negative specific heat at fixed $Q$. |
| **New theorem (charge-independent static spectrum)** | For every rapidity $\alpha$, the set of wavenumbers $k>0$ at which the linearized 5D EMD equations about the charged string admit a static, $SO(2)$-invariant, regular, asymptotically decaying zero mode is exactly the same as for the neutral 5D black string. In the metric-polar (Gregory–Laflamme) sector the threshold is exactly $k_{\rm crit}=k_c(5)/r_h$, with the archived value $k_c(5)=0.876160402033623$ (15-digit archived value; independent re-solve in `verify.py`). |
| **Explicit constant / corollaries** | The neutral threshold length is $L_{\rm GL}=2\pi r_h/k_c(5)$; in 5D ADM variables $m=M/L_1$, $q=Q/L_1$, $x=q/m\in[0,1)$, $C(x)=(1+2x^2+\sqrt{1+8x^2})/(2(1-x^2))$, one has $r_h=4G_5m/(1+C(x))$ and $L_{\rm GL}=8\pi G_5m/[k_c(5)(1+C(x))]$. At fixed mass $L_{\rm GL}$ is strictly decreasing in the charge; at fixed $r_h$ it is charge-independent; in terms of the 5D areal horizon radius $r_{h,5}=r_h c^{1/3}$, $L_{\rm GL}/r_{h,5}=2\pi/[k_c(5)c^{1/3}]$ strictly decreases with $|\alpha|$. The number of unstable Fourier modes is $\#\{n\ge1:2\pi n/L_1<k_c(5)/r_h\}$. |
| **Not claimed** | A classification of static zero modes of all non-axisymmetric, dilaton or KK-vector sectors (charge-independence of the full static spectrum is proved; the identification of the lowest threshold with $k_c(5)/r_h$ is stated for the metric-polar GL sector); a complete nonlinear evolution, growth rates, rotating strings, arbitrary (non-KK-induced) charges, higher-curvature corrections, or anything beyond the explicitly stated family; no literature-priority claim. |

---

## 1. Conventions and setup

We use signature $(-,+,\dots,+)$, $r_h>0$, $f(r):=1-r_h/r$, $c:=\cosh\alpha\ge1$, $s:=\sinh\alpha$, so $c^2-s^2=1$. Coordinates on the 5D string are $(t,r,\theta,\varphi,z)$ with $z\sim z+L_1$; the KK circle coordinate is $w\sim w+L_2$ and will be eliminated. Six- and five-dimensional Newton constants are related by $G_5=G_6/L_2$ (we use $16\pi G_D$ normalisation of the EH term; the formulas below are given with $G_5$ explicit).

### 1.1 Six-dimensional seed and transverse boost

Let $\mathcal S_4(r_h)$ be the four-dimensional Schwarzschild geometry
$$ds_4^2=-f(r)\,dT^2+\frac{dr^2}{f(r)}+r^2d\Omega_2^2,\qquad f(r)=1-\frac{r_h}{r},\qquad r>r_h .$$
The six-dimensional seed is the Ricci-flat product $\mathcal M_6=\mathcal S_4(r_h)\times T^2_{L_1,L_2}$,
$$ds_6^2=-f\,dT^2+\frac{dr^2}{f}+r^2d\Omega_2^2+dz^2+dZ_2^2, \tag{1}$$
with $z\sim z+L_1$ and $Z_2\sim Z_2+L_2$ initially; the specifications of the circles after the boost are given in (3) below. Because the seed is a product of Ricci-flat factors, $R^{(6)}_{MN}=0$ identically; in particular it is the four-dimensional Schwarzschild black hole times a flat two-torus, i.e. a uniform vacuum black 2-brane in six dimensions.

Boost along the second torus direction $Z_2$ by rapidity $\alpha$:
$$T=c\,t-s\,w,\qquad Z_2=c\,w-s\,t . \tag{2}$$
The inverse transformation is $t=c\,T+s\,Z_2$, $w=s\,T+c\,Z_2$, and
$$-f\,dT^2+dZ_2^2=(s^2-f c^2)\,dt^2+(c^2-f s^2)\,dw^2+2cs(f-1)\,dt\,dw. \tag{3}$$
The circle is reduced in the frame in which the coordinate $w$ is periodic with period $L_2$; the metric (3) is independent of $w$ and $t$ (the six-dimensional geometry is unchanged up to diffeomorphism).

Introduce
$$h(r):=c^2-f(r)s^2=1+\frac{s^2r_h}{r}\ge 1\qquad(r\ge r_h). \tag{4}$$

### 1.2 KK reduction dictionary

Writing $g^{(6)}_{ww}=h$, $g^{(6)}_{tw}=cs(f-1)$, the standard KK decomposition is
$$ds_6^2=\bar g_{\mu\nu}dx^\mu dx^\nu+h\bigl(dw+A_\mu dx^\mu\bigr)^2,\qquad
A_t=\frac{g^{(6)}_{tw}}{h}=-\frac{cs\,r_h}{r+s^2r_h},\qquad
\bar g_{\mu\nu}=g^{(6)}_{\mu\nu}-\frac{g^{(6)}_{w\mu}g^{(6)}_{w\nu}}{h}. \tag{5}$$
The quotient metric is $\bar g=\mathrm{diag}\bigl(-f/h,\,1/f,\,r^2,\,r^2\sin^2\theta,\,1\bigr)$. The five-dimensional Einstein-frame metric, dilaton and Maxwell one-form are
$$\hat g_{\mu\nu}=h^{1/3}\bar g_{\mu\nu},\qquad
\phi=\sqrt{\frac23}\ln h,\qquad
A=A_t\,dt,\qquad
a:=\sqrt{\frac83}. \tag{6}$$
Equivalently, in coordinates $(t,r,\theta,\varphi,z)$,
$$\boxed{\;
ds_5^2=-f h^{-2/3}dt^2+\frac{h^{1/3}}{f}dr^2+r^2h^{1/3}d\Omega_2^2+h^{1/3}dz^2,\qquad
\phi=\sqrt{\frac23}\ln h,\qquad
A_t=-\frac{cs\,r_h}{r+s^2r_h}.
\;} \tag{7}$$
The sign of $A_t$ corresponds to $A_t(\infty)=0$ and to the convention chosen for $\Phi_H$ in (13) below.

The five-dimensional theory is
$$S_5=\frac{1}{16\pi G_5}\int d^5x\,\sqrt{-g}\left[
R-\frac12(\partial\phi)^2-\frac14 e^{a\phi}F_{\mu\nu}F^{\mu\nu}
\right],\qquad a=\sqrt{\frac83}. \tag{8}$$
The coupling $a=\sqrt{8/3}$ follows from the KK reduction coefficient: with $\sigma:=\ln h$, the reduction of $\sqrt{-g_6}R^{(6)}$ (for the same Einstein-frame convention) is $\sqrt{-\hat g}[R-\frac13(\partial\sigma)^2-\frac14e^{4\sigma/3}F^2]$, and $\phi=\sqrt{2/3}\,\sigma$ gives $-\frac12(\partial\phi)^2$ and $a=\sqrt{8/3}$. For $\alpha=0$ ($h=1$, $\phi=0$, $A_t=0$) (7) is the neutral uniform 5D black string $\mathcal S_4(r_h)\times S^1_{L_1}$.

---

## 2. The exact solution (Theorem 1)

**Theorem 1 (charged dilatonic KK black string).** *For every $r_h>0$, $L_1>0$ and $\alpha\in\mathbb R$, the fields (7) solve the five-dimensional Einstein–Maxwell–dilaton equations of (8) with $a=\sqrt{8/3}$. They are asymptotically flat (with $z$ compact of circumference $L_1$), have a smooth event horizon at $r=r_h$ with topology $S^2\times S^1$, and reduce to the neutral uniform 5D black string at $\alpha=0$.*

**Proof.** The six-dimensional seed (1) is a product of Ricci-flat factors, hence Ricci-flat. The boost is a local diffeomorphism. The metric (3) is independent of $w$ and $t$, and $g^{(6)}_{ww}=h\ge1$ never vanishes; therefore the KK reduction on the $w$ circle is admissible everywhere for $r\ge r_h$ (and on the horizon: $h(r_h)=c^2>0$). The KK reduction of a Ricci-flat metric along a nowhere-vanishing spacelike Killing vector solves the reduced field equations. For completeness, the five-dimensional equations read (with $D=5$)
$$R_{\mu\nu}=\frac12\partial_\mu\phi\partial_\nu\phi+\frac12e^{a\phi}\left(F_{\mu\rho}F_\nu{}^{\rho}-\frac16 g_{\mu\nu}F^2\right),\qquad
\Box\phi-\frac a4e^{a\phi}F^2=0,\qquad
\partial_\mu\!\left(\sqrt{-g}\,e^{a\phi}F^{\mu\nu}\right)=0, \tag{9}$$
and direct substitution of (7) into (9) gives identically zero. The horizon at $r=r_h$ is inherited from the smooth horizon of $\mathcal S_4(r_h)$ in Kruskal coordinates (the extra $w$-circle and the $z$-circle are spacelike, with $h(r_h)=c^2>0$), so the quotient metric is smooth on and outside the horizon; asymptotically $h\to1$, $f\to1$, $\phi\to0$, $A_t\to0$, and the metric approaches $-dt^2+dr^2+r^2d\Omega_2^2+dz^2$. All components of (9) are verified symbolically in `verify.py` (Section 2 of its output: all 15 Einstein components, the dilaton and Maxwell equations vanish exactly after $c^2=1+s^2$). ∎

**Remark.** The solution (7) is the five-dimensional KK reduction of the boosted six-dimensional product $\mathcal S_4\times T^2$. It is not the $\gamma=\sqrt3$ Gibbons–Maeda–Garfinkle–Horowitz–Strominger (GMGHS) family of the archived chapter `d1_emd_kk_uplift`, which is the 4D EMD reduction of the *boosted 4D Schwarzschild × $S^1$* (a 5D vacuum solution); here we reduce a 6D vacuum solution to 5D EMD, obtaining $a=\sqrt{8/3}$ rather than $\sqrt3$.

---

## 3. Thermodynamics and thermodynamics inequalities (Theorem 2)

Let $M$ and $Q$ be the total five-dimensional ADM mass and electric charge, $T$ the Hawking temperature, $S$ the Bekenstein–Hawking entropy, $\Phi_H$ the horizon electric potential relative to infinity, and $\tau$ the string tension (conjugate to $L_1$).

### 3.1 Asymptotics and mass

From (7),
$$g_{tt}=-f h^{-2/3}=-\left(1-\frac{\mu}{r}+O(r^{-2})\right),\qquad
\mu=\left(1+\frac23s^2\right)r_h,$$
$$g_{rr}=\frac{h^{1/3}}{f}=1+\frac{\nu}{r}+O(r^{-2}),\qquad
\nu=\left(1+\frac13s^2\right)r_h,$$
$$g_{\theta\theta}=r^2h^{1/3}=r^2\left(1+\frac{\sigma}{r}+O(r^{-2})\right),\qquad
\sigma=\frac13s^2r_h,\qquad
g_{zz}=h^{1/3}=1+\frac{\lambda}{r}+O(r^{-2}),\qquad
\lambda=\frac13s^2r_h.$$
In cartesian transverse coordinates $x^a$ ($a=1,2,3$), the spatial perturbation is $h_{ab}=\frac1r[\sigma\delta_{ab}+(\nu-\sigma)\hat x_a\hat x_b]$, $h_{zz}=\lambda/r$. A direct calculation gives
$$\partial_j h_{ij}-\partial_i h_{jj}=(2\nu+\lambda)\frac{x_i}{r^3},$$
and the ADM boundary integral over $S^2\times S^1$ at fixed $t$ yields
$$M=\frac{L_1}{16\pi G_5}\int_{S^2\times S^1} dS_i(\partial_j h_{ij}-\partial_i h_{jj})
=\frac{L_1(2\nu+\lambda)}{4G_5}
=\frac{L_1r_h(1+c^2)}{4G_5}. \tag{10}$$
The electric charge is obtained from the Gauss law for $\partial_\mu(\sqrt{-g}e^{a\phi}F^{\mu\nu})=0$:
$A_t=-csr_h/r+O(r^{-2})$, so
$$Q=\frac{L_1}{16\pi G_5}\lim_{r\to\infty}\int_{S^2\times S^1}\!e^{a\phi}*F=\frac{L_1cs\,r_h}{4G_5}. \tag{11}$$
The horizon potential is $\Phi_H=-A_t(r_h)=s/c=\tanh\alpha$, because $A_t(r_h)=-csr_h/(r_h+s^2r_h)=-s/c$.

### 3.2 Horizon quantities

At $r=r_h$, $f=0$, $h=c^2$. The surface gravity for a metric of the form $-e^{2A}dt^2+e^{2B}dr^2+\dots$ with $e^{2A}=h^{-2/3}$, $e^{2B}=h^{1/3}$ is $\kappa=\frac12e^{A-B}\partial_r f|_{r_h}=\frac{1}{2cr_h}$, hence
$$T=\frac{\kappa}{2\pi}=\frac{1}{4\pi c\,r_h}. \tag{12}$$
The induced metric on the horizon is $r_h^2c^{2/3}d\Omega_2^2+c^{2/3}dz^2$, so the horizon area is
$$\mathrm{Area}=4\pi r_h^2c\,L_1,\qquad S=\frac{\mathrm{Area}}{4G_5}=\frac{\pi r_h^2c\,L_1}{G_5}. \tag{13}$$
The string tension is defined by $\tau:=-T(\partial S/\partial L_1)_{M,Q}$; an explicit calculation gives
$$\tau=\frac{r_h}{4G_5}. \tag{14}$$

### 3.3 First law, Smarr relation and tension

Collecting (10)–(14):
$$\boxed{\;
M=\frac{L_1r_h(1+c^2)}{4G_5},\quad
Q=\frac{L_1cs\,r_h}{4G_5},\quad
\Phi_H=\frac{s}{c},\quad
T=\frac{1}{4\pi cr_h},\quad
S=\frac{\pi r_h^2c\,L_1}{G_5},\quad
\tau=\frac{r_h}{4G_5}.
\;} \tag{15}$$
Then identically (for all $r_h>0$, $\alpha\in\mathbb R$, $L_1>0$):
$$\boxed{\;
dM=T\,dS+\Phi_H\,dQ+\tau\,dL_1,\qquad
M=TS+\Phi_H Q+\tau\,L_1.
\;} \tag{16}$$
Indeed, $T\,dS+\Phi_H\,dQ+\tau\,dL_1$ has coefficients
$$T\partial_{r_h}S=\frac{L_1}{2G_5},\qquad
T\partial_\alpha S+\Phi_H\partial_\alpha Q=\frac{L_1r_hcs}{2G_5},\qquad
T\partial_{L_1}S+\Phi_H\partial_{L_1}Q+\tau=\frac{r_h(1+c^2)}{4G_5},$$
which equal $\partial_{r_h}M$, $\partial_\alpha M$, $\partial_{L_1}M$ respectively; the Smarr relation follows by Euler homogeneity of $S(M,Q,L_1)$ (degree 1) or by direct substitution using $2+s^2=1+c^2$. All residuals are exactly zero in `verify.py`.

### 3.4 Charge bound, extremal boundary, and entropy inequality

From (15),
$$x:=\frac{Q}{M}=\frac{cs}{1+c^2}\in[0,1),\qquad 0\le Q<M. \tag{17}$$
The ratio is strictly increasing in $|\alpha|$ and tends to $1$ as $|\alpha|\to\infty$. At fixed $r_h$ this limit has $T\to0$, $S\to\infty$, $M,Q\to\infty$; at fixed $m=M/L_1$ and $q=Q/L_1$ with $q\to m$ it has $r_h\to0$, $T\to\infty$, $S\to0$. Both scalings lie on the boundary $Q/M=1$; no finite-$\alpha$ solution has $Q=M$.

Let $C:=c^2\ge1$. Then $x=\sqrt{C(C-1)}/(1+C)$ is inverted by
$$C(x)=\frac{1+2x^2+\sqrt{1+8x^2}}{2(1-x^2)}\qquad(0\le x<1), \tag{18}$$
and $C(0)=1$, $C(x)\to\infty$ as $x\to1$. For densities $m=M/L_1$, $q=Q/L_1$,
$$r_h=\frac{4G_5m}{1+C(x)},\qquad x=\frac qm, \tag{19}$$
which together with (15) gives the equivalent parametrisation
$$T=\frac{1+C}{16\pi G_5m\sqrt C},\qquad
\frac{S}{L_1}=\frac{16\pi G_5m^2\sqrt C}{(1+C)^2}. \tag{20}$$

**Corollary 2.1 (sharp entropy inequality at fixed mass and circle length).** At fixed $(M,L_1)$ (equivalently fixed $m=M/L_1$), the charged solution has strictly smaller entropy than the neutral uniform string of the same mass and circle length:
$$\frac{S(M,Q,L_1)}{S(M,0,L_1)}=\frac{4\sqrt C}{(1+C)^2}\le1, \tag{21}$$
with equality if and only if $Q=0$ ($C=1$), and with $S/S_{\rm neutral}\to0$ as $Q\to M$. (Write $w=\sqrt C\ge1$; then $(1+C)^2-4\sqrt C=(w-1)(w^3+w^2+3w-1)\ge0$.) Likewise
$$\frac{T(M,Q,L_1)}{T(M,0,L_1)}=\frac{1+C}{2\sqrt C}=\frac12\left(\sqrt C+\frac1{\sqrt C}\right)\ge1. \tag{22}$$
At fixed $Q$ and $L_1$ (so $T=\sqrt{C-1}/(16\pi G_5q)$, $S/L_1=16\pi G_5q^2/[\sqrt C(C-1)]$), the specific heat is strictly negative for every finite $C>1$:
$$C_Q:=T\left(\frac{\partial S}{\partial T}\right)_Q
=-\frac{16\pi G_5\,q^2(3C-1)}{C^{3/2}(C-1)}<0. \tag{23}$$

All identities (15)–(23) are verified symbolically in `verify.py`.

---

## 4. Charge-independent static spectrum and the GL threshold (Theorem 3)

We now state and prove the central new result. Let $\mathcal P_\alpha$ be the space of linearized solutions of the 5D EMD equations (9) about the solution (7) with boost parameter $\alpha$ that are
* static: invariant under $\partial_t$;
* $SO(2)$-invariant on the transverse $S^2$;
* smooth at the horizon $r=r_h$ and asymptotically decaying as $r\to\infty$;
* of the Fourier form $e^{ikz}$ in the string coordinate $z$.

For $k>0$, let $\ker_\alpha(k):=\{\text{solutions in }\mathcal P_\alpha\text{ with wavenumber }k\}$, and define the static zero-mode set
$$\mathcal K_\alpha:=\{k>0:\ \ker_\alpha(k)\ne\{0\}\}.$$

**Theorem 3 (charge-independence of the static spectrum and exact GL threshold).**
1. *For every $\alpha\in\mathbb R$, the set $\mathcal K_\alpha$ is independent of $\alpha$: $\mathcal K_\alpha=\mathcal K_0$.*
2. *In the metric-polar (Gregory–Laflamme) sector, i.e. the sector of perturbations that lift to pure metric perturbations of the neutral 5D black string $\mathcal S_4(r_h)\times S^1_{L_1}$, one has*
$$\boxed{\;k_{\rm crit}=\frac{k_c(5)}{r_h},\qquad
k_c(5)=0.876160402033623\ldots\quad\text{(archived input, see \S6).}\;} \tag{24}$$
*The fundamental circle mode $e^{2\pi i z/L_1}$ is unstable iff $L_1>L_{\rm GL}:=2\pi r_h/k_c(5)$; it is marginal at $L_1=L_{\rm GL}$.*

**Proof.** The proof uses the six-dimensional lift (1)–(3). A 5D field configuration (metric, dilaton, KK gauge field) solving (9) is equivalent, by the KK correspondence, to a six-dimensional Ricci-flat metric with a spacelike Killing vector $\partial_w$ and with the $w$ circle of circumference $L_2$ (plus the prescribed $z$ circle). Linearizing, a 5D perturbation in $\mathcal P_\alpha$ lifts to a six-dimensional metric perturbation $\delta g^{(6)}_{MN}$ that is independent of $t$ and $w$. In the unboosted coordinates $(T,Z_2)$ of (1), the coordinate change (2) is the invertible linear map
$$\begin{pmatrix}T\\ Z_2\end{pmatrix}=\begin{pmatrix}c&-s\\ -s&c\end{pmatrix}
\begin{pmatrix}t\\ w\end{pmatrix},\qquad \det=1,$$
so independence of $(t,w)$ is equivalent to independence of $(T,Z_2)$ (equivalently $\partial_t,\partial_w$ are invertible linear combinations of $\partial_T,\partial_{Z_2}$). Therefore, in the unboosted frame, the lifted perturbation is a six-dimensional perturbation of the product metric (1) (with the standard product torus; because the perturbation is independent of $T,Z_2$, it is automatically invariant under the sheared lattice induced by the boost) that is independent of $T,Z_2$ and depends on $(r,\theta,\varphi,z)$ through $e^{ikz}$. The linearized six-dimensional vacuum equations and the regularity/decay conditions are those of the product metric (1), which do not involve $\alpha$. Conversely every such six-dimensional perturbation reduces in the $(t,w)$ coordinates to a static perturbation in $\mathcal P_\alpha$. This gives a linear bijection at every $k$ between the static zero-mode spaces for different $\alpha$, proving $\mathcal K_\alpha=\mathcal K_0$.

For part 2, in the unboosted frame take the subclass of six-dimensional perturbations that have no $Z_2$ components and are independent of $Z_2$. Such a perturbation is literally a perturbation of the five-dimensional metric $\mathcal S_4(r_h)\times S^1_{L_1}$ (the uniform 5D vacuum black string) depending on $z$, i.e. an $SO(2)$-invariant static perturbation in the GL ansatz. The archived chapter `d2_gl_black_strings` defines $k_c(D)$ as the unique $k$ (in units $r_h=1$) for which such a static, regular, decaying $SO(2)$-invariant perturbation exists, and computes $k_c(5)=0.876160402033623$; it also states the standard GL criterion that modes with $0<k<k_c(5)/r_h$ are unstable and those with $k>k_c(5)/r_h$ are stable. Thus for every $\alpha$ there is a static zero mode at $k=k_c(5)/r_h$ in this metric-polar sector, and the threshold is exactly (24). ∎

**Proposition 3.3 (no static zero modes in the dilaton and KK-vector sectors).** *In the unboosted frame ($\alpha=0$), where the background is the neutral 5D string with $\phi=0$ and $A=0$, the quadratic action of (8) splits orthogonally into the 5D vacuum metric perturbation, a minimally coupled scalar $\delta\phi$ and a source-free Maxwell field $\delta A$ (there are no cross terms at quadratic order because $\partial\phi=0$ and $F=0$ in the background). For static $SO(2)$-invariant perturbations of the form $e^{ikz}$ with $k>0$, regular at the horizon and decaying at infinity:*
* (i) $\delta\phi=e^{ikz}\psi(r)$ obeys $\frac1{r^2}\partial_r(r^2f\psi')-k^2\psi=0$. Multiplying by $\bar\psi$, integrating over $r\in[r_h,\infty)$ and using $f(r_h)=0$ gives $-\int_{r_h}^\infty[r^2f|\psi'|^2+k^2r^2|\psi|^2]\,dr=0$, hence $\psi\equiv0$.
* (ii) *After the gauge choice $a_r=0$ and writing $\delta A=e^{ikz}(a_t(r)\,dt+a_z(r)\,dz)$, the Maxwell equations reduce to $k\,a_z'=0$ and $a_t''+\frac2r a_t'-\frac{k^2}{f}a_t=0$. Thus $a_z$ is a pure-gauge constant (set to zero), and with $u:=r a_t$ one has $u''-\frac{k^2}{f}u=0$. Horizon regularity forces $u(r_h)=0$ (otherwise $u''\sim k^2r_h u(r_h)/(r-r_h)$); multiplying by $\bar u$ and integrating gives $-\int_{r_h}^\infty[|u'|^2+(k^2/f)|u|^2]\,dr=0$, hence $u\equiv0$.*

*Consequently, at $\alpha=0$ the complete static zero-mode set of the 5D EMD system equals that of the 5D vacuum metric sector. By the bijection of Theorem 3 the same equality of total static zero-mode sets holds at every $\alpha$ (although for $\alpha\ne0$ the dilaton and KK-vector perturbations mix with metric perturbations under the lift). The metric-polar GL threshold is therefore (24).* ∎

**Remark 4.1 (what the boost does not change).** The statement is stronger than a statement about the neutral background: the entire set of static zero-mode wavenumbers is independent of the charge parameter because the charged family and the neutral family are related by the diffeomorphism (2) and the KK lift. The charge enters only through the relation between the coordinate $r_h$ and the 5D ADM mass/charge; thus any threshold expressed in the coordinate $r_h$ is exactly charge-independent.

**Remark 4.2 (the neutral case).** At $\alpha=0$ one has $c=1$, $h=1$, and (7) is the standard 5D uniform black string; (24) reduces to $L_{\rm GL}/r_h=2\pi/k_c(5)=7.171272854372\ldots$, which agrees with the archived Kalisch–Ansorg pseudospectral value $7.1712728543704(1)$ quoted in `d2_gl_black_strings` to about $2\times10^{-12}$ (the tiny difference is the 15-digit rounding of $k_c(5)$ in the archived JSON). Our independent re-run of the archived $D=5$ shooting in `verify.py` reproduces $k_c(5)$ to $10^{-15}$.

### 4.1 Explicit threshold length and charge dependence

Since the Fourier modes on the circle of circumference $L_1$ have $k=2\pi n/L_1$, $n\in\mathbb Z$, the criterion $0<k<k_c(5)/r_h$ gives:

**Corollary 3.1 (threshold circumference and unstable-mode count).** *For every $\alpha$:*
$$L_{\rm GL}=L_{\rm GL}(\alpha):=\frac{2\pi r_h}{k_c(5)}. \tag{25}$$
*The number of unstable Fourier modes $n\ge1$ is*
$$N_{\rm unst}(L_1,\alpha)=\#\left\{n\in\mathbb Z_{>0}:\frac{2\pi n}{L_1}<\frac{k_c(5)}{r_h}\right\}
=\left\lfloor\frac{k_c(5)L_1}{2\pi r_h}\right\rfloor\quad\text{if the argument is not an integer,} \tag{26}$$
*with $N_{\rm unst}=k_c(5)L_1/(2\pi r_h)-1$ when the argument is an integer (one marginal mode at $L_1=L_{\rm GL}$).*

**Corollary 3.2 (threshold in 5D ADM variables).** *Let $m=M/L_1$, $q=Q/L_1$, $x=q/m\in[0,1)$ and $C(x)$ be as in (18). Then*
$$\boxed{\;L_{\rm GL}(m,q)=\frac{8\pi G_5\,m}{k_c(5)\bigl(1+C(q/m)\bigr)}
=\frac{2\pi r_h}{k_c(5)},\qquad r_h=\frac{4G_5m}{1+C(q/m)}.\;} \tag{27}$$
*Consequences:*
* at fixed $m$ (or fixed $M,L_1$), $L_{\rm GL}$ is strictly decreasing in $|q|$: charging the string at fixed mass makes it unstable on smaller circles; together with (21) this says that at fixed $(M,L_1)$ increasing the charge lowers both the entropy and the critical circle length at which the GL instability sets in;
* at fixed coordinate $r_h$, $L_{\rm GL}$ is independent of the charge;
* at fixed 5D areal horizon radius $r_{h,5}=r_h c^{1/3}$,
$$\frac{L_{\rm GL}}{r_{h,5}}=\frac{2\pi}{k_c(5)\,c^{1/3}}
=\frac{2\pi}{k_c(5)\,C^{1/6}}, \tag{28}$$
which is strictly decreasing in $|\alpha|$; the neutral value is $L_{\rm GL}/r_{h,5}=2\pi/k_c(5)=7.171272854372\ldots$.

**Proof of corollaries.** (25) is $L_{\rm GL}=2\pi/k_{\rm crit}$ with (24). (26) is immediate from $k=2\pi n/L_1$. (27) uses (19) and (25); monotonicity follows from $C'(x)>0$ on $(0,1)$ (explicit differentiation of (18)) and $c\ge1$. (28) uses $r_{h,5}=\sqrt{g_{\theta\theta}(r_h)}=r_h c^{1/3}$. All identities and the monotonicity samples are checked in `verify.py`. ∎

### 4.2 Numerical sample

For $r_h=1$, $L_1=1$, $G_5=1$ (so $M,Q,T,S$ are read directly from (15) with those units; $L_{\rm GL}/r_{h,5}$ is the charge-dependent ratio (28)):

| $\alpha$ | $c=\cosh\alpha$ | $s=\sinh\alpha$ | $M$ | $Q$ | $T$ | $S$ | $\Phi_H$ | $Q/M$ | $L_{\rm GL}/r_{h,5}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0.00 | 1.00000 | 0.00000 | 0.500000 | 0.000000 | 0.079577 | 3.141593 | 0.000000 | 0.000000 | 7.171273 |
| 0.30 | 1.04534 | 0.30452 | 0.523183 | 0.079582 | 0.076126 | 3.284028 | 0.291313 | 0.152111 | 7.066059 |
| 0.70 | 1.25517 | 0.75858 | 0.643862 | 0.238038 | 0.063400 | 3.943230 | 0.604368 | 0.369703 | 6.648069 |
| 1.20 | 1.81066 | 1.50946 | 1.069618 | 0.683279 | 0.043950 | 5.688342 | 0.833655 | 0.638806 | 5.883706 |
| 2.00 | 3.76220 | 3.62686 | 3.788529 | 3.411240 | 0.021152 | 11.819286 | 0.964028 | 0.900413 | 4.610865 |

(The table is reproduced deterministically by `verify.py`.)

---

## 5. Proof architecture and self-containedness

The complete proof of the main statements consists of four elementary ingredients, all written above and verified in `verify.py`:

1. **Ricci-flat seed and boost:** the product $\mathcal S_4\times T^2$ is Ricci-flat, and (2)–(3) is a diffeomorphism; hence the six-dimensional metric is Ricci-flat for every $\alpha$.
2. **KK reduction:** the dictionary (5)–(6) maps it to the 5D EMD fields (7) solving (9) with $a=\sqrt{8/3}$; direct symbolic substitution gives zero in all equations (verified).
3. **Thermodynamics:** the asymptotic expansion gives (10)–(11), the horizon geometry gives (12)–(14), and the first law and Smarr identity (16) are exact differential identities (verified symbolically).
4. **Static perturbation isometry:** the boost matrix in (2) is invertible, and staticity plus $w$-independence in the charged frame is equivalent to $T$- and $Z_2$-independence in the unboosted product frame. Hence the static zero-mode problem is literally the same for all $\alpha$, and its restriction to pure metric perturbations of $\mathcal S_4\times S^1_z$ is the archived $D=5$ GL problem with the archived constant $k_c(5)$.

No unproved conjecture, numerical fitting, non-perturbative input or literature-priority assertion is used. The only archived numerical constant used is $k_c(5)$, which is part of the archived chapter `d2_gl_black_strings` and is independently recomputed from the archived shooting script in `verify.py`.

---

## 6. Relation to archived work and open-question ledger

This report addresses the Cluster H open item **H4** of `results/kk_roadmap.md` ("Charged and rotating black string GL thresholds and thermodynamics — not covered"), in a narrow exact slice: a concrete charged dilatonic Kaluza–Klein black-string family with an exact charge-independent GL threshold and exact thermodynamics.

* **Archived input used:** `results/kk_findings/d2_gl_black_strings/report.md` — definition of $k_c(D)$, the value $k_c(5)=0.876160402033623$ and the neutral $D=5$ GL threshold. We do not re-derive $k_c(5)$; `verify.py` reproduces it from the archived shooting code and compares it with the archived table and pseudospectral anchor.
* **Archived context, not re-proved:** `results/kk_findings/kkhd4_kk_black_strings_momentum/report.md` treats boosts of the uniform string *along the string direction* ($P_z$ charge; the GL threshold shifts as $k_c^{\rm boosted}=\cosh\alpha\,k_c(D)$). In our family the boost is along a **transverse** torus direction and generates an electric KK charge in 5D EMD; the threshold in terms of the common coordinate $r_h$ does **not** shift, while the threshold expressed through 5D ADM mass/charge does (Corollary 3.2). These are distinct families and distinct statements.
* **Archived context, not duplicated:** `results/kk_findings/d1_emd_kk_uplift/report.md` treats the 4D EMD $\gamma=\sqrt3$ GMGHS family from a *boosted 5D vacuum string* (4D Schwarzschild $\times S^1$ boosted along the circle). Our 5D EMD family comes from a 6D vacuum product $\mathcal S_4\times T^2$ reduced on a transverse circle and has $a=\sqrt{8/3}$; it is not the $\gamma=\sqrt3$ family.
* **Disjoint from fractional GL:** `results/kk_fractional_findings/swarm_smy59k4c7_m4/report.md` studies the spectral fractional Laplacian replacement of the circle operator; the present result is in the ordinary local classical theory and makes no fractional claim.
* **Remaining open after this report (not claimed):** the GL threshold for a general charged 5D EMD black string not of the KK-induced form (arbitrary $a$ and independent electric/magnetic charge), rotating black strings, growth rates and nonlinear evolution of the charged family, and a complete classification of all static zero modes beyond the metric-polar GL sector. Also not claimed: any relation to the $D_*=13$/$13.5$ nonuniform-string critical dimension of H1/H2, which concerns the nonlinear branch and a different question.

---

## 7. Limitations and honest scope statement

* The theorem is about **one explicit one-parameter family** (transverse-boosted $\mathcal S_4\times T^2$ reduced to 5D EMD with $a=\sqrt{8/3}$). It does not classify or compute GL thresholds for arbitrary charged dilatonic black strings.
* Part 1 of Theorem 3 proves charge-independence of the **entire static zero-mode set** $\mathcal K_\alpha$, because staticity and $w$-independence are preserved by the boost map. Part 2 identifies the exact threshold $k_c(5)/r_h$ in the metric-polar GL sector. We did prove (Proposition 3.3) that the decoupled dilaton and KK-vector sectors of the neutral string have no static zero modes at all. We did **not** analyse non-axisymmetric sectors or higher radial overtones beyond what the archived $D=5$ Gubser-gauge analysis establishes; the exact threshold statement is for the $SO(2)$-invariant metric-polar (Gregory–Laflamme) sector.
* We did not compute growth rates $\Omega(k)$ (the boost maps a static mode to a static mode but mixes time with the KK circle, so frequency-dependent statements are not inherited without further work), nor nonlinear evolution, entropy production, or the endpoint of the instability.
* No rotating, magnetic, squashed, higher-curvature or $\alpha'$-corrected extension is treated. The dilaton VEV at infinity is fixed to zero. The extremal boundary $Q/M=1$ is singular (zero-area horizon in the fixed-mass scaling, or infinite mass at fixed $r_h$), consistent with the archived $\alpha\to\infty$ pp-wave limits; no regular extremal solution is claimed.
* The constant $k_c(5)$ is an archived numerical input, not re-proved analytically here; the report's new content is the explicit 6D/5D family, its exact thermodynamics and the exact charge-independence of the static spectrum/threshold.
* No literature-priority claim is made.

---

## 8. Verification instructions

From this directory:

```bash
python3 verify.py
```

`verify.py` reads the archived $k_c(5)$ JSON, re-runs the archived $D=5$ shooting (via `results/kk_findings/d2_gl_black_strings/scripts/gl_threshold.py`), and checks:

1. archived $k_c(5)$ and the Kalisch–Ansorg anchor $2\pi/k_c(5)=7.1712728543704\ldots$;
2. the boost, KK dictionary and Einstein-frame field definitions;
3. all 15 Einstein equations, the dilaton equation and the Maxwell equation of (9), symbolically exactly zero;
4. the asymptotic coefficients $\mu,\nu,\sigma,\lambda$, the ADM integrand and the mass formula (10);
5. the first law, Smarr relation, tension identity, charge bound, $C(x)$ inversion, entropy and temperature inequalities, and negative specific heat (23);
6. the invertibility of the boost map on static $w$-independent perturbations; the threshold formulas (24)–(28); the unstable-mode count samples; monotonicity of $C(x)$ and of $L_{\rm GL}$ at fixed mass;
7. the decoupled dilaton and KK-vector static equations of Proposition 3.3;
8. the sample table of §4.2.

The output is saved in `verify_output.txt` and ends with `ALL CHECKS PASSED`.
