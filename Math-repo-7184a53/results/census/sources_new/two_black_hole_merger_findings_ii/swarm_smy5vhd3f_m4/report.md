# m4 — Horizon extrinsic geometry, Euclidean embedding obstruction, and tidal tensor of the neutral Israel–Khan two-rod family

**Member:** m4. **Scope:** the two horizon cross-sections of the static neutral
Israel–Khan/Bach–Weyl two-rod vacuum family at $t=0$: (i) their second fundamental form in
the three-dimensional static slice, (ii) the obstruction to isometrically embedding them as
surfaces of revolution in Euclidean $\mathbb R^3$, and (iii) their exact Weyl tidal tensor
and invariants. The result is exact and verifiable; no dynamics, charged sector, Misner data,
light rings, multipoles, or full four-dimensional null extrinsic geometry is claimed.

Status key: (A) archived input from the first volume; (P) proved here; (C) exact symbolic or
high-precision check in `verify.py` $\to$ `verify_output.txt`.

| Item | Where | Status |
|---|---|---|
| Weyl metric, rods, $M=m_1+m_2$, single-rod potentials | §1; archived d1 audit and m2 report | (A) |
| Intrinsic horizon metric $E_i,G_i,C_i$, curvature $K_i$, cone excess | §1; archived m2 report | (A) |
| Purely electric Weyl components $\widehat E_{ij}$ and frame | §1; archived m4 report | (A) |
| Evenness in $\rho$ and total geodesicity of $H_i$ in the $t=0$ slice | Lemma 1–2 | (P) |
| Exact factorization $4C_i^2-G_i'^2$; unique embedding threshold $\varepsilon_0$ | Thm 1 | (P) |
| Maximal Euclidean surface-of-revolution cap and curvature divergence | Thm 2 | (P) |
| Near-merger and large-separation asymptotics of $\varepsilon_0$ | Thm 3 | (P) |
| Horizon tidal tensor $\operatorname{diag}(-K_i,K_i/2,K_i/2)$, $\lambda_H=K_i/2$ | Lemma 4, Thm 4 | (P) |
| Deterministic symbolic and 60+-digit checks | `verify.py` $\to$ `verify_output.txt` | (C) |

---

## 1. Setting and archived inputs

Use $G=c=1$ and the static axisymmetric Weyl metric
$$ds^2=-e^{2U}dt^2+e^{-2U}\big[e^{2\gamma}(d\rho^2+dz^2)+\rho^2d\varphi^2\big],
\qquad \rho>0,\quad -\infty<z<\infty . \tag{1.1}$$
The two rods are
$$I_1=[-d/2-2m_1,-d/2],\qquad I_2=[d/2,d/2+2m_2],\qquad m_1,m_2>0,\ d>0, \tag{1.2}$$
with
$$M:=m_1+m_2,\qquad U=U_1+U_2,\qquad U_i=\frac12\ln\frac{R_i^{(a)}+R_i^{(b)}-2m_i}{R_i^{(a)}+R_i^{(b)}+2m_i},
\tag{1.3}$$
and $R_i^{(a)}=\sqrt{\rho^2+(z-a_i)^2}$, $R_i^{(b)}=\sqrt{\rho^2+(z-b_i)^2}$ for the endpoints
$a_i,b_i$ of $I_i$. The vacuum Weyl equations are
$$\Delta U:=U_{\rho\rho}+\frac1\rho U_\rho+U_{zz}=0,\qquad
\gamma_\rho=\rho(U_\rho^2-U_z^2),\qquad \gamma_z=2\rho U_\rho U_z . \tag{1.4}$$
These data and the split $\gamma=\gamma_1+\gamma_2+\gamma_{12}$ are archived inputs
(`results/gr_findings/d1_two_rod/report.md`, `results/two_black_hole_merger_findings/swarm_smy5jvgwv_m2/report.md`).

### 1.1 Archived intrinsic horizon data (A)

Fix either horizon $i\in\{1,2\}$ and put $j:=3-i$, $m:=m_i$, $n:=m_j$. Choose the local
coordinate $s\in(0,2m)$ increasing from the **outer** pole $s=0$ to the **inner** pole
$s=2m$ (for rod 1 this is $z=a_1+s$; rod 2 is the reflected orientation). Put
$$A:=s,\qquad B:=\varepsilon:=2m-s,\qquad 0<s<2m. \tag{1.5}$$
The archived m2 report gives the induced metric on the $t=0$ horizon cross-section $H_i$ as
$$ds^2_{H_i}=E_i(s)\,ds^2+G_i(s)\,d\varphi^2, \tag{1.6}$$
with
$$\boxed{\;G_i(s)=4s(2m-s)\frac{d+2M-s}{d+2m-s}=4AB\,\frac{d+B+2n}{d+B},\qquad
C_i:=\frac{4m(d+2M)}{d+2m},\qquad E_i(s)=\frac{C_i^2}{G_i(s)}.\;} \tag{1.7}$$
Its Gaussian curvature is
$$\boxed{\;K_i(s)=\frac{(d+2m)^2}{4m^2(d+2M)^2}\,
\frac{d^3+3d^2\varepsilon+2d^2n+3d\varepsilon^2+4dmn+\varepsilon^3}{(d+\varepsilon)^3}>0.\;} \tag{1.8}$$
We shall use the archived equivalent identities
$$G_i'(0)=2C_i,\qquad -G_i'(2m)=2C_i\alpha_i,\qquad
\alpha_i:=1+4P=\frac{(d+2m)(d+2n)}{d(d+2M)}>1, \tag{1.9}$$
$$K_i(s)=-\frac{G_i''(s)}{2C_i^2}. \tag{1.10}$$
All these formulas follow from (1.7)–(1.8); they are recorded as archived inputs and are
rechecked symbolically in `verify.py`.

### 1.2 Archived purely electric Weyl components (A)

Use the static orthonormal coframe
$$\theta^0=e^Udt,\quad \theta^1=e^{-U+\gamma}d\rho,\quad
\theta^2=e^{-U+\gamma}dz,\quad \theta^3=e^{-U}\rho\,d\varphi, \tag{1.11}$$
and put $E_{ij}:=C_{0i0j}$, $i,j\in\{1,2,3\}$. Because the metric is static the magnetic
Weyl part vanishes in this frame. Put
$$p:=U_\rho,\quad q:=U_z,\quad a:=U_{\rho\rho},\quad b:=U_{\rho z},\quad c:=U_{zz}. \tag{1.12}$$
The archived m4 report (Proposition 1) gives
$$E_{13}=E_{23}=0,\qquad E_{ij}=e^{2U-2\gamma}\widehat E_{ij}, \tag{1.13}$$
where, using (1.4),
$$\begin{aligned}
\widehat E_{11}&=2p^2-\rho p^3+3\rho p q^2+a-q^2,\\
\widehat E_{12}=\widehat E_{21}&=3pq-3\rho p^2q+\rho q^3+b,\\
\widehat E_{22}&=-p^2+\rho p^3-3\rho p q^2+2q^2+c,\\
\widehat E_{33}&=\frac p\rho-p^2-q^2.
\end{aligned} \tag{1.14}$$
For the eigenvalues of $E$, the archived invariants are
$$\mathcal I=\frac12\operatorname{tr}E^2,\qquad
\mathcal J=-\frac16\operatorname{tr}E^3,\qquad
\mathcal S=\frac{27\mathcal J^2}{\mathcal I^3}\quad(\mathcal I\ne0), \tag{1.15}$$
and $\mathcal S=1$ iff two eigenvalues coincide (Petrov type D for a nonzero trace-free
purely electric tensor).

---

## 2. The $t=0$ spatial slice and total geodesicity of the horizons

The induced Riemannian metric on the static slice $t=\mathrm{const}$ is
$$h=e^{-2U}\big[e^{2\gamma}(d\rho^2+dz^2)+\rho^2d\varphi^2\big], \tag{2.1}$$
so in coordinates $(\rho,z,\varphi)$
$$h_{\rho\rho}=h_{zz}=e^{2\gamma-2U},\qquad h_{\varphi\varphi}=\rho^2e^{-2U},\qquad
h_{\rho z}=h_{\rho\varphi}=h_{z\varphi}=0 . \tag{2.2}$$
On the horizon interior $0<s<2m$ the Weyl coordinate boundary $\rho=0$ represents the
horizon 2-sphere; we now show that it is a totally geodesic surface in the local smooth
extension across $\rho=0$.

### Lemma 1 (evenness in $\rho$)

*For $z$ in the interior of either rod and $\rho\ne0$ in a sufficiently small
neighbourhood of $0$, the functions $U$ and $\gamma$ are even in $\rho$:*
$$U(\rho,z)=U(-\rho,z),\qquad \gamma(\rho,z)=\gamma(-\rho,z). \tag{2.3}$$
*(Their logarithmic singularities at $\rho=0$ are even; the interaction part $\gamma_{12}$
is smooth and even at $\rho=0$.) Consequently the spatial metric components (2.2) extend to
smooth even functions of $\rho$ at $\rho=0$.*

**Proof.** Each single-rod function $U_k$ and $\gamma_k$ is a function of the squared
distances $R_k^{(a)2}=\rho^2+(z-a_k)^2$ and $R_k^{(b)2}=\rho^2+(z-b_k)^2$; on the interior
of the other rod, $z$ stays away from the endpoints of the other rod, so these functions are
even in $\rho$ for $\rho\ne0$ (the active rod contributes $\log|\rho|$ plus an analytic
even series). For the interaction part use the Weyl equations
$$\gamma_{12,\rho}=2\rho(U_{1,\rho}U_{2,\rho}-U_{1,z}U_{2,z}),\qquad
\gamma_{12,z}=2\rho(U_{1,\rho}U_{2,z}+U_{2,\rho}U_{1,z}). \tag{2.4}$$
Since $U_k$ is even, $U_{k,\rho}$ is odd and $U_{k,z}$ is even. Hence the right-hand side
of the first equation in (2.4) is odd in $\rho$ and the right-hand side of the second is
even in $\rho$. Thus $\partial_\rho\gamma_{12}(0,z)=0$ and $\partial_z\gamma_{12}$ is an
even function of $\rho$; the smooth solution with the archived boundary value
$\gamma_{12}(0,z)=2[U_j(0,z)-U_j(0,a_i)]$ is even in $\rho$. (Equivalently, extending
$\gamma_{12}(\rho,z)$ to negative $\rho$ by the same first-order system gives a smooth
solution whose first derivatives match at $\rho=0$.) Therefore $U=U_1+U_2$ and
$\gamma=\gamma_1+\gamma_2+\gamma_{12}$ are even, and (2.2) is even. $\square$

### Lemma 2 (totally geodesic horizon cross-sections)

*On the smooth part $0<s<2m$ of each horizon cross-section $H_i$, the second fundamental
form in the $t=0$ spatial metric (2.1) vanishes identically:*
$$\boxed{\;K^{(3)}_{AB}(H_i)=0\qquad (A,B\in\{z,\varphi\}).\;} \tag{2.5}$$
*Thus each $H_i$ is totally geodesic (in particular minimal) in the local doubling of the
static slice across the horizon; both principal curvatures vanish.*

**Proof.** The reflection $\sigma(\rho,z,\varphi)=(-\rho,z,\varphi)$ is a local isometry of
$h$ by Lemma 1. Its fixed set $\{\rho=0\}$ near an interior horizon point is the surface
$H_i$. For the coordinate surface $\rho=0$ the unit normal is
$N=h_{\rho\rho}^{-1/2}\partial_\rho$ (because $h_{\rho A}=0$ for $A=z,\varphi$), and the
second fundamental form of the surface is
$$K^{(3)}_{AB}=\frac{1}{2\sqrt{h_{\rho\rho}}}\,\partial_\rho h_{AB}\Big|_{\rho=0},
\qquad A,B\in\{z,\varphi\}. \tag{2.6}$$
Every component $h_{zz}=e^{2\gamma-2U}$ and $h_{\varphi\varphi}=\rho^2e^{-2U}$ is even in
$\rho$ by Lemma 1, so $\partial_\rho h_{AB}|_{\rho=0}=0$. Hence (2.5). $\square$

**Corollary (Gauss equation check).** Since $K^{(3)}_{AB}=0$, the Gauss equation for the
surface $H_i\subset (M^3,h)$ reduces to
$$R^{(3)}_{ABCD}\big|_{H_i}=K^{(2)}_{ABCD}
=K_i(s)\big(g_{AC}g_{BD}-g_{AD}g_{BC}\big),\qquad A,B,C,D\in\{z,\varphi\},$$
so the ambient three-dimensional sectional curvature of the plane tangent to $H_i$ is
exactly the archived intrinsic curvature $K_i(s)$ of (1.8). This is the Gauss-equation
consistency check for the total-geodesicity statement; it requires no additional
extrinsic terms. (Equivalently, the traceless shear of the horizon embedding vanishes
because the full second fundamental form vanishes.)

**Remark.** Lemma 2 concerns the embedding of the horizon 2-sphere in the three-dimensional
$t=0$ slice. The null extrinsic geometry of the horizon in four dimensions is a different
object and is not computed here. The inner conical point at $s=2m$ is excluded in (2.5);
the outer pole $s=0$ is a smooth point of the horizon metric.

---

## 3. Coaxial Euclidean embedding and its obstruction

Consider an isometric embedding of $H_i$ as a surface of revolution in Euclidean
$\mathbb R^3$ with the horizon's axial Killing field $\partial_\varphi$ represented by
rotation about the embedding axis. Thus
$$X(s,\varphi)=\big(r(s)\cos\varphi,\ r(s)\sin\varphi,\ z_{\rm e}(s)\big),
\qquad r(s)>0, \tag{3.1}$$
and the induced Euclidean metric must equal (1.6):
$$(r'(s)^2+z_{\rm e}'(s)^2)\,ds^2+r(s)^2\,d\varphi^2
=E_i(s)\,ds^2+G_i(s)\,d\varphi^2. \tag{3.2}$$

### Lemma 3 (surface-of-revolution criterion)

*A coaxial $C^2$ isometric embedding (3.1) exists on an interval $J\subset(0,2m)$ if and
only if*
$$4C_i^2-G_i'(s)^2\ge0\qquad\text{for all }s\in J. \tag{3.3}$$
*When (3.3) holds, the embedding is unique up to rigid motions of $\mathbb R^3$.*

**Proof.** Equation (3.2) gives $r(s)^2=G_i(s)$, so $r=\sqrt{G_i}$ up to choosing the
positive radius, and
$$z_{\rm e}'(s)^2=E_i(s)-r'(s)^2
=\frac{C_i^2}{G_i}-\frac{G_i'(s)^2}{4G_i(s)}
=\frac{4C_i^2-G_i'(s)^2}{4G_i(s)}. \tag{3.4}$$
Thus the right-hand side must be nonnegative. Conversely, if it is nonnegative on $J$, set
$r(s)=\sqrt{G_i(s)}$ and $z_{\rm e}(s)=\pm\int^s\sqrt{(4C_i^2-G_i'^2)/(4G_i)}\,du$ (choosing
a sign on each subinterval on which the right side is positive, and gluing at zeros); then
(3.2) holds and the surface is a surface of revolution. Uniqueness follows because $r$ is
fixed and $z_{\rm e}'$ is determined up to sign, with rigid translations/reflections
absorbing constants. $\square$

### Theorem 1 (exact factorization and unique threshold)

*Let $A:=s$, $\varepsilon:=2m-s$ with $0<\varepsilon<2m$, and put*
$$\begin{aligned}
\mathcal A_i(\varepsilon):={}&d^3+2d^2\varepsilon+2d^2m+2d^2n+d\varepsilon^2
 +4d\varepsilon m+d\varepsilon n+2dmn+2\varepsilon^2m,\\
\mathcal B_i(\varepsilon):={}&d^3\varepsilon+2d^2\varepsilon^2+2d^2\varepsilon m
 +2d^2\varepsilon n+d\varepsilon^3+4d\varepsilon^2m+d\varepsilon^2n\\
&\quad+8d\varepsilon mn-4dm^2n+2\varepsilon^3m+4\varepsilon^2mn .
\end{aligned} \tag{3.5}$$
*Then the exact identity*
$$\boxed{\;4C_i^2-G_i'(s)^2=
\frac{64\,s\,\mathcal A_i(\varepsilon)\,\mathcal B_i(\varepsilon)}
{(d+2m)^2(d+\varepsilon)^4}\;} \tag{3.6}$$
*holds, with $\mathcal A_i(\varepsilon)>0$ for $\varepsilon>0$, and $\mathcal B_i$ strictly
increasing on $[0,\infty)$ with*
$$\mathcal B_i(0)=-4dm^2n<0,\qquad
\mathcal B_i(2m)=2m(d+2m)^2(d+2m+2n)>0. \tag{3.7}$$
*Hence for every $d>0$ there is a unique $\varepsilon_0=\varepsilon_0(d,m,n)\in(0,2m)$
solving $\mathcal B_i(\varepsilon_0)=0$, and the sign pattern is*
$$4C_i^2-G_i'(s)^2
\begin{cases}
>0,&0<s<s_*:=2m-\varepsilon_0,\\
=0,&s=0\ \text{or}\ s=s_*,\\
<0,&s_*<s<2m.
\end{cases} \tag{3.8}$$
*Consequently:*
1. *For every $d>0$ the full horizon cross-section $H_i$ (including a neighbourhood of the
inner pole) does not admit a coaxial $C^2$ isometric embedding as a surface of revolution
in $\mathbb R^3$.*
2. *The maximal outer cap $0\le s\le s_*$ does admit such an embedding (Theorem 2).*
3. *At $d=0$ one has $\mathcal B_i(\varepsilon)=2m\varepsilon^2(\varepsilon+2n)$, so
$4C_i^2-G_i'^2=64s(2M-s)\ge0$ on $(0,2m)$; the full horizon is the round sphere of
radius $2M$ and embeds.*

**Proof.** Identity (3.6) follows by substituting $s=2m-\varepsilon$ into the rational
expression (1.7) and differentiating; it is checked symbolically in `verify.py`. All
coefficients of $\mathcal A_i$ are positive for $m,n,d,\varepsilon>0$. We may rewrite
$$\mathcal B_i(\varepsilon)
=(d+2m)\varepsilon^3+\big[2d^2+d(4m+n)+4mn\big]\varepsilon^2
+d\big[d^2+2d(m+n)+8mn\big]\varepsilon-4dm^2n . \tag{3.9}$$
Hence
$$\mathcal B_i'(\varepsilon)
=3(d+2m)\varepsilon^2+2\big[2d^2+d(4m+n)+4mn\big]\varepsilon
+d\big[d^2+2d(m+n)+8mn\big]>0$$
for $\varepsilon\ge0$, while the endpoint values are (3.7). Thus there is a unique zero
$\varepsilon_0\in(0,2m)$; since $s>0$ on $(0,2m)$ and all factors other than
$\mathcal B_i$ in (3.6) are positive, the sign pattern follows. At $s=0$ (i.e.
$\varepsilon=2m$) the factor $s$ vanishes; this is the smooth outer pole where $z_{\rm e}'$
remains finite (see Theorem 2). The $d=0$ statements follow by direct substitution; see also
the archived round-sphere limit in m2. $\square$

### Theorem 2 (the maximal embedded cap and its extrinsic behaviour)

*Let $0<s_*:=2m-\varepsilon_0<2m$, $r(s):=\sqrt{G_i(s)}$ and*
$$q(s):=\sqrt{\frac{4C_i^2-G_i'(s)^2}{4G_i(s)}}\qquad(0\le s\le s_*),
\qquad
z_{\rm e}(s):=\int_0^s q(u)\,du . \tag{3.10}$$
*Then $X(s,\varphi)=(r(s)\cos\varphi,r(s)\sin\varphi,z_{\rm e}(s))$ is the unique (up to
rigid motion) coaxial isometric embedding of the maximal cap $0\le s\le s_*$. It satisfies:*
1. *$q(s)>0$ on $0<s<s_*$, $z_{\rm e}'=q$, and $r'(s)=G_i'(s)/(2\sqrt{G_i(s)})$.
Since $K_i>0$ implies $G_i''=-2C_i^2K_i<0$, $G_i'$ strictly decreases from $G_i'(0)=2C_i$
to $G_i'(2m)=-2C_i\alpha_i$; in particular $s_*$ is the unique point with
$G_i'(s_*)=-2C_i$ and $r'(s_*)=-C_i/r(s_*)<0$.*
2. *At the outer pole $s\to0^+$,
$$q(0)=\frac{2\sqrt{d^2+4dm+2dn+4m^2}}{d+2m}>0, \tag{3.11}$$
so the cap is smooth at its north pole; at $d=0$, $q\equiv2$ and (3.10) is the round sphere
of radius $2M$.*
3. *At the boundary $s\uparrow s_*$, $q(s)\sim c_*\sqrt{s_*-s}$ with $c_*>0$, whence*
$$z_{\rm e}(s_*)-z_{\rm e}(s)\sim \frac{2c_*}{3}(s_*-s)^{3/2},
\qquad r(s_*)-r(s)\sim -r'(s_*)(s_*-s), \tag{3.12}$$
*so the profile is $C^1$ but not $C^2$ at the boundary circle:*
$$z_{\rm e}(s_*)-z_{\rm e}(s)\sim
\frac{2c_*}{3\,[-r'(s_*)]^{3/2}}\,\big(r(s_*)-r(s)\big)^{3/2}. \tag{3.13}$$
4. *The principal curvatures of the embedded cap satisfy, with the usual sign convention,*
$$k_\varphi=-\frac{z_{\rm e}'}{r\sqrt{E_i}}\longrightarrow0,
\qquad
k_{\rm mer}=\frac{z_{\rm e}'r''-r'z_{\rm e}''}{E_i^{3/2}},
\qquad |k_{\rm mer}|=O\big((s_*-s)^{-1/2}\big)\longrightarrow\infty, \tag{3.14}$$
*while their product tends to the finite positive intrinsic curvature $K_i(s_*)>0$
(Gauss's Theorema Egregium).*

**Proof.** By (3.6) and $\mathcal B_i'(\varepsilon_0)>0$, the function
$4C_i^2-G_i'^2$ has a simple zero at $s=s_*$, so $q(s)>0$ on $(0,s_*)$ and
$q(s)\sim c_*\sqrt{s_*-s}$ with
$c_*=\sqrt{64\,s_*\mathcal A_i(\varepsilon_0)\mathcal B_i'(\varepsilon_0)
/[(d+2m)^2(d+\varepsilon_0)^4\cdot4G_i(s_*)]}>0$.
The behaviour (3.11) follows from (1.9) and (3.4) at $s=0$. Since $r'(s_*)=-C_i/r(s_*)<0$,
the graph relation (3.13) follows by eliminating $s_*-s$. For the principal curvatures of a
surface of revolution parametrized by arc length in the meridian, the standard formulas
give $k_\varphi=-z_{\rm e}'/(r\sqrt{E_i})$ and
$k_{\rm mer}=(z_{\rm e}'r''-r'z_{\rm e}'')/E_i^{3/2}$; substituting
$z_{\rm e}'=O(\sqrt{s_*-s})$ and $z_{\rm e}''=O((s_*-s)^{-1/2})$ yields (3.14). The product
limit is the intrinsic Gaussian curvature (it can also be checked directly from the
principal curvature formulas and the archived formula (1.8)). $\square$

### Theorem 3 (near-merger and large-separation threshold asymptotics)

*Let $\varepsilon_0=\varepsilon_0(d,m,n)$ be the unique root of
$\mathcal B_i(\varepsilon)=0$ in $(0,2m)$ from Theorem 1. Then*
1. *as $d\to0^+$,*
$$\boxed{\;\varepsilon_0(d,m,n)=\sqrt{md}
-\left(1+\frac{m}{4n}\right)d
+\frac{5m^2+8mn+12n^2}{32\sqrt m\,n^2}\,d^{3/2}+O(d^2),\;} \tag{3.15}$$
*so the threshold lies at $\varepsilon_0\asymp d^{1/2}$ from the inner pole, much farther
than the $O(d)$ curvature boundary layer of m2;*
2. *as $d\to\infty$,*
$$\boxed{\;\varepsilon_0(d,m,n)=\frac{4m^2n}{d^2}
-\frac{8m^2n(m+n)}{d^3}
+\frac{16m^2n(m^2+n^2)}{d^4}+O(d^{-5}),\;} \tag{3.16}$$
*so the non-embeddable inner cap shrinks like $4m^2n/d^2$ at large separation.*

**Proof.** For (3.15) set $d=t^2$ ($t>0$) and substitute
$$\varepsilon=\sqrt m\,t+a_2t^2+a_3t^3+O(t^4)$$
into the polynomial (3.9). The coefficient of $t^2$ is $4mn(a_1^2-m)=0$, so the positive
root has $a_1=\sqrt m$. The coefficient of $t^3$ is
$8mn\sqrt m\,a_2+2m^{5/2}+8mn\sqrt m$, giving
$a_2=-(1+m/(4n))$; the coefficient of $t^4$ gives
$a_3=(5m^2+8mn+12n^2)/(32\sqrt m\,n^2)$. All lower coefficients vanish and the next
non-zero one is at order $t^5$, which is $O(d^2)$ in the expression for $\varepsilon$ after
including the displayed terms. (This is justified analytically by the implicit function
theorem, since $\partial_\varepsilon\mathcal B_i(\varepsilon_0)>0$ for $d>0$.) For (3.16)
set $w=1/d$ and substitute
$$\varepsilon=b_2w^2+b_3w^3+b_4w^4+O(w^5)$$
into (3.9), now a polynomial in $w$; the coefficients of $w^{-1},w^0,w^1$ give
$b_2=4m^2n$, $b_3=-8m^2n(m+n)$, $b_4=16m^2n(m^2+n^2)$. Both expansions are checked
symbolically in `verify.py`; high-precision root computations at small and large $d$
confirm the leading ratios. $\square$

**Remark (equal masses).** The formulas above hold for arbitrary $m_1,m_2>0$; for
$m=n$ the threshold polynomial is $\mathcal B_i=(d+2m)\varepsilon^3+
(2d^2+5dm+4m^2)\varepsilon^2+d(d^2+4dm+8m^2)\varepsilon-4dm^3$, and (3.15)–(3.16)
simplify in the obvious way.

---

## 4. Exact horizon tidal tensor

Now take the vacuum-side limit $\rho\to0^+$ on the interior of a horizon rod and compute the
static-frame Weyl tensor $E_{ij}$ from the archived formulas (1.14).

### Lemma 4 (near-horizon expansion of $U$)

*On the interior $0<s<2m$ of rod $i$, with $A=s$, $B=2m-s$, $u=d+B$,
$v=d+B+2n$, one has as $\rho\to0$:*
$$\boxed{\;U(\rho,z)=\log\rho-\log2-\frac12\log(AB)+\frac12\log\frac{d+B}{d+B+2n}
+u_1(s)\,\rho^2+O(\rho^4),\;} \tag{4.1}$$
*where*
$$\boxed{\;u_1(s)=\frac{AB-2m^2}{4A^2B^2}+\frac{n(u+v)}{4u^2v^2},\qquad
q_0(s):=U_z\big|_{\rho=0}=\frac{A-B}{2AB}-\frac{n}{uv}.\;} \tag{4.2}$$
*Moreover the harmonicity of $U$ implies*
$$q_0'(s)=-4u_1(s), \tag{4.3}$$
*where the prime denotes $d/ds=d/dz$.*

**Proof.** For the singular rod contribution write $R_a=A(1+\rho^2/(2A^2)+\cdots)$,
$R_b=B(1+\rho^2/(2B^2)+\cdots)$; then $R_a+R_b=2m+\Delta$ with
$$\Delta=\frac{m}{AB}\rho^2-\frac18(A^{-3}+B^{-3})\rho^4+O(\rho^6).$$
Since $e^{2U_i}=\Delta/(4m+\Delta)$,
$$U_i=\frac12\log\frac{\Delta}{4m}-\frac12\log\left(1+\frac{\Delta}{4m}\right)
=\log\rho-\log2-\frac12\log(AB)+u_{1,i}\rho^2+O(\rho^4),$$
where
$$u_{1,i}=\frac12\left[
\frac{-\frac18(A^{-3}+B^{-3})}{m/(AB)}-\frac{m/(AB)}{4m}\right]
=\frac{AB-2m^2}{4A^2B^2}.$$
For the other rod $U_j$ is smooth on the rod $i$ axis, and axisymmetric harmonicity gives
$U_j=U_{j,0}(z)-\frac14U_{j,0}''(z)\rho^2+O(\rho^4)$ with
$U_{j,0}(s)=\frac12\log\frac{d+B}{d+B+2n}$. Since
$U_{j,0}''(s)=-n(u+v)/(u^2v^2)$, this gives the second term of $u_1$ in (4.2).
Differentiating $U|_{\rho=0}$ gives $q_0$ as in (4.2); direct differentiation using
$B'=-1$ gives (4.3). $\square$

**Remark.** Note that $q_0$ is finite at $\rho=0$; the $1/\rho$ singularity of $U_\rho$
is entirely from the first term of (4.1).

### Theorem 4 (horizon tidal tensor and its curvature identity)

*On the interior $0<s<2m$ of each horizon cross-section $H_i$, the static-frame Weyl tensor
is diagonal in the orthonormal basis $(e_1,e_2,e_3)$ ordered as normal ($\rho$),
meridional ($z$), azimuthal ($\varphi$), and has the exact limit*
$$\boxed{\;
E_{ij}=\operatorname{diag}\big(-2\lambda_H,\ \lambda_H,\ \lambda_H\big),\qquad
\lambda_H=\lambda_H(s;d,m,n)>0,
\;} \tag{4.4}$$
*with*
$$\boxed{\;
\lambda_H=\frac{(d+2m)^2}{8m^2(d+2M)^2}
\left[1+\frac{2d^2n+4dmn}{(B+d)^3}\right]
=\frac{(d+2m)^2\big[(B+d)^3+2d^2n+4dmn\big]}
{8m^2(B+d)^3(d+2M)^2}>0 .
\;} \tag{4.5}$$
*Equivalently,*
$$\boxed{\;
E=\operatorname{diag}\big(-K_i(s),\ K_i(s)/2,\ K_i(s)/2\big),
\qquad \lambda_H=\frac12K_i(s),
\;} \tag{4.6}$$
*where $K_i(s)>0$ is the archived Gaussian curvature (1.8). In particular:*
1. *The Weyl tensor on every smooth horizon cross-section is purely electric Petrov type D
(on the vacuum-side limit), with invariants*
$$\mathcal I=\frac{3}{4}K_i^2,\qquad \mathcal J=\frac18K_i^3,\qquad \mathcal S=1. \tag{4.7}$$
2. *For $d>0$, $\lambda_H$ increases strictly from the outer to the inner pole:*
$$\boxed{\;\frac{d\lambda_H}{ds}
=\frac{3(d+2m)^2(2d^2n+4dmn)}
{8m^2(d+2M)^2(B+d)^4}>0.\;} \tag{4.8}$$
*For $d=0$, $\lambda_H\equiv1/(8M^2)=K_i/2$ (the Schwarzschild horizon value).*
3. *Limits:*
$$\lim_{d\to0}\lambda_H=\frac{1}{8M^2}\quad(0<s<2m\ \text{fixed}),\qquad
\lim_{d\to\infty}\lambda_H=\frac{1}{8m^2}\quad(0<s<2m\ \text{fixed}), \tag{4.9}$$
*at the inner pole $B\to0$ as $d\to0$,*
$$\lambda_H(2m;d)\sim\frac{mn}{2M^2d^2}, \tag{4.10}$$
*and in the inner boundary layer $B=d\eta$ ($\eta\ge0$ fixed),*
$$\boxed{\;\lambda_H\big|_{B=d\eta}
=\frac{mn}{2M^2d^2(1+\eta)^3}\big(1+O(d)\big)
=\frac12K_i\big|_{B=d\eta}\big(1+O(d)\big).\;} \tag{4.11}$$

**Proof.** Let $p=U_\rho$, $q=U_z$, $a=U_{\rho\rho}$, $b=U_{\rho z}$,
$c=U_{zz}$. From (4.1),
$$p=\frac1\rho+2u_1\rho+O(\rho^3),\qquad q=q_0+O(\rho^2),\qquad
a=-\frac1{\rho^2}+2u_1+O(\rho^2),\qquad b=O(\rho),\qquad c=-4u_1+O(\rho^2),$$
where (4.3) was used in $c=U_{zz}|_{\rho=0}=q_0'=-4u_1$. Substituting into (1.14) and
expanding at $\rho\to0$ gives
$$\widehat E_{11}\to4u_1+2q_0^2,\qquad
\widehat E_{22},\widehat E_{33}\to-2u_1-q_0^2,\qquad
\widehat E_{12}\to0, \tag{4.12}$$
while $E_{13}=E_{23}=0$ is exact from (1.13). Next,
$E_i(s)=e^{2\gamma-2U}|_{\rho=0}$ by the archived horizon metric, i.e.
$e^{2U-2\gamma}\to 1/E_i(s)=G_i(s)/C_i^2$. Hence
$$E_{11}=-2\lambda_H,\qquad E_{22}=E_{33}=\lambda_H,\qquad
\lambda_H:=\frac{-2u_1-q_0^2}{E_i}. \tag{4.13}$$
Substitution of (4.2), $E_i=C_i^2/G_i$ and $G_i=4AB\,(d+B+2n)/(d+B)$ gives, after
cancellation,
$$\lambda_H=\frac{(d+2m)^2\big[(B+d)^3+2d^2n+4dmn\big]}
{8m^2(B+d)^3(d+2M)^2}, \tag{4.14}$$
which is (4.5). Comparing with (1.8) using $B=\varepsilon$ immediately yields
$\lambda_H=K_i/2$. The positivity in (4.5) is manifest, and differentiating (4.5) gives
(4.8). The invariants (4.7) follow from (1.15) with eigenvalues
$(-K_i,K_i/2,K_i/2)$. The limits (4.9)–(4.11) are direct substitutions (or follow from
the archived near-merger/large-$d$ limits of $K_i$ in m2); (4.11) uses
$(d+2m)^2/[8m^2(d+2M)^2]\to1/(8M^2)$ and
$(2d^2n+4dmn)/[d^3(1+\eta)^3]\sim4mn/[d^2(1+\eta)^3]$. $\square$

**Remark (consistency and interpretation).** The identity
$E=\operatorname{diag}(-K_i,K_i/2,K_i/2)$ is the exact static-horizon relation in this
family: the normal tidal eigenvalue is $-K_i$ and the two tangential eigenvalues are
$+K_i/2$, so the trace-free electric tensor is determined by the intrinsic curvature of
the horizon cross-section. For Schwarzschild ($d=0$, $M$ total) $K_i=1/(4M^2)$ gives
$E=\operatorname{diag}(-1/(4M^2),1/(8M^2),1/(8M^2))$, the standard horizon tidal tensor.
The divergence (4.10) of $\lambda_H$ at the pinching inner pole is exactly half the
archived $K_i$-divergence, and (4.11) exhibits the same $d^{-2}(1+\eta)^{-3}$ boundary
layer profile.

---

## 5. Separation of archived, classical, and new material

| Item | Origin |
|---|---|
| Weyl metric, rods, $M=m_1+m_2$, single-rod $U_i,\gamma_i$ | Classical Weyl/Israel–Khan rod potentials; archived d1 audit and m2 report (A) |
| Intrinsic horizon metric $E_i,G_i,C_i$, curvature $K_i$, cone excess, boundary layer | Archived m2 report (A); rechecked in `verify.py` |
| Purely electric components $\widehat E_{ij}$, frame, invariant definitions | Archived m4 report (A) |
| Evenness in $\rho$, total geodesicity $K^{(3)}_{AB}=0$ | New proof here (P) |
| Exact factorization (3.6), unique embedding threshold $\varepsilon_0$, sign pattern | New here (P) |
| Maximal Euclidean cap, $C^1$/$C^2$ boundary behaviour, principal-curvature divergence | New here (P) |
| Near-merger/large-$d$ asymptotics (3.15)–(3.16) | New here (P) |
| Horizon tidal tensor (4.4)–(4.8), identity $\lambda_H=K_i/2$, invariants | New here (P) |
| Symbolic and high-precision verification | `verify.py` $\to$ `verify_output.txt` (C) |

Classical differential-geometric tools used are only: the second fundamental form of a
coordinate hypersurface, the standard metric of a surface of revolution, and the
Gauss–Codazzi interpretation of the product of principal curvatures as intrinsic Gaussian
curvature. No literature-priority claim is made.

---

## 6. Scope, limitations, and non-claims

- **Static neutral two-rod family only.** This is exact mathematics for the Israel–Khan /
  Bach–Weyl family (1.1)–(1.2); it makes no claim about dynamical mergers or numerical
  relativity.
- **Slice extrinsic geometry.** Lemma 2 concerns the embedding of the horizon cross-section
  $H_i$ in the three-dimensional $t=0$ spatial slice. It does not compute null extrinsic
  curvature of the horizon in four dimensions, nor horizon embedding in a curved ambient
  space.
- **Euclidean embedding scope.** Theorem 1–2 concern coaxial (surface-of-revolution)
  isometric embeddings compatible with the horizon's axial Killing field. No claim is made
  about non-axisymmetric isometric immersions into $\mathbb R^3$.
- **Conical point.** The inner pole $s=2m$ is a conical excess point of the horizon metric
  (archived m2); statements about $K^{(3)}_{AB}$ and smooth embeddings exclude that point.
  The tidal limit (4.4) exists as $\rho\to0^+$ on the smooth interior and extends
  continuously to the endpoint values, but is not a statement about a smooth point.
- **No interval arithmetic.** The high-precision numbers in `verify_output.txt` are
  high-precision checks of exact formulas and witnesses, not interval-arithmetic
  certificates; all polynomial identities, factorizations, thresholds, eigenvalue
  identities and asymptotic coefficients are checked symbolically by `verify.py`.

---

## 7. Reproduction

Run, in this directory,
```bash
python3 verify.py > verify_output.txt
```
The script uses only `sympy` and `mpmath`, is deterministic, and ends with
`ALL CHECKS PASSED`. It rechecks the archived identities (1.7)–(1.10), the exact
factorization (3.6), positivity/monotonicity of $\mathcal B_i$, the asymptotic series
(3.15)–(3.16), high-precision threshold witnesses, the formal limits (4.12), the formula
(4.5), the identity $\lambda_H=K_i/2$, the monotonicity (4.8), the asymptotic limits
(4.9)–(4.11), and the invariants (4.7).
