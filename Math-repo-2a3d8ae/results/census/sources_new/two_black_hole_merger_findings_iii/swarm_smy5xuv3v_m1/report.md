# Intrinsic geometry and curvature functionals of the charged Harrison two-rod horizons

**Member:** m1 (direction d8).
**Status key:** (A) archived input from the repository reports cited in `sources.md`; (P) proved or derived in this directory; (C) verified symbolically and to high precision by `verify.py` $\to$ `verify_output.txt` (output ends in `ALL CHECKS PASSED`). (O) scope/limitations.

**Summary of the new results.** For the charged Harrison two-rod electrovacuum family with physical
horizon mass parameters $m_1,m_2>0$, charge parameter $v=\tanh\alpha\in(-1,1)$,
$\sigma=\sqrt{1-v^2}\in(0,1]$, and coordinate gap $d>0$, we derive the exact induced 2-metric on
each horizon cross-section and prove:

1. **Constant conformal scaling of the intrinsic horizon geometry.** With
   $\mu_i=\sigma m_i$ and the archived neutral seed masses $\mu_i$, the charged horizon 2-metric
   is exactly $\Lambda$ times the neutral seed metric with masses $\mu_i$ and the *same*
   coordinate gap $d$, where $\Lambda=\cosh^4(\alpha/2)=(1+\sigma)^2/(4\sigma^2)$.
   This yields closed formulas for $E_i(s),G_i(s)$, the constant area density $C_i=\sqrt{E_iG_i}$,
   all latitude circumferences, and the exact Gaussian curvature
   $K_i(s)=-\frac{1}{2C_i^2}G_i''(s)$.
2. **Exact curvature profile and sharp pointwise bounds.** $K_i$ is strictly positive and strictly
   increasing from the outer pole to the inner conical point; both endpoint values are explicit
   rational functions of $(m_i,m_j,d,\sigma)$, and the outer-pole value is strictly below the
   isolated Reissner--Nordström value $K^{\rm RN}_i=1/[m_i^2(1+\sigma)^2]$.
3. **Global curvature identities and sharp charge inequality.** The regular Gauss--Bonnet
   curvature integral is $\int_{H_i\setminus\{p_i\}}K_i\,dA=4\pi+8\pi P$, with the charged strut
   pressure $P=\sigma^2m_1m_2/[d(d+2\sigma M)]$; the distributional conical defect at the inner
   pole is $-8\pi P$. Consequently
   $$4\pi<\int_{H_i\setminus\{p_i\}}K_i\,dA\le 4\pi+\frac{8\pi m_1m_2}{d(d+2M)},$$
   with the upper bound attained only in the neutral limit $\sigma=1$ (at fixed $m_i,d$).
   We also give the exact cap Gauss--Bonnet identity and a strictly positive isoperimetric deficit
   for every latitude cap.
4. **Exact Willmore functional and curvature variance.** The second curvature invariant
   $W_i=\int K_i^2\,dA$ has an explicit elementary closed form. Its variance gap
   $$\int_{H_i}(K_i-\bar K_i)^2\,dA
   =W_i-\frac{\bigl(\int_{H_i}K_i\,dA\bigr)^2}{A_i}>0,\qquad
   \bar K_i:=\frac{1}{A_i}\int_{H_i}K_i\,dA,$$
   factors into manifestly positive terms; in particular the sharp Cauchy--Schwarz (Willmore)
   inequality $A_iW_i>\bigl(\int K_i\,dA\bigr)^2$ holds for every finite $d>0$.
5. **All limits.** We prove exact fixed-$s$ bulk limits for $d\to0$ (round sphere of radius
   $M(1+\sigma)$), the inner boundary-layer profile for $\varepsilon=2\sigma m_i-s=d\eta$, the
   large-separation limit (round sphere of radius $m_i(1+\sigma)$), the extremal limit
   $\sigma\to0$ at fixed $d$ (round sphere of radius $m_i$), and the neutral limit $\sigma=1$
   recovering the archived neutral formulas.

---

## 1. Setting, notation, and archived inputs

Use $G=c=1$ and the static axisymmetric electrovacuum Weyl metric
$$ds^2=-e^{2U}dt^2+e^{-2U}\big[e^{2\gamma}(d\rho^2+dz^2)+\rho^2d\varphi^2\big],\qquad A=\Phi\,dt .$$
Let $m_1,m_2>0$, $d>0$, $v\in(-1,1)$, $\sigma:=\sqrt{1-v^2}\in(0,1]$, and put
$$M:=m_1+m_2,\qquad \mu_i:=\sigma m_i,\qquad M_0:=\sigma M,\qquad
\Lambda:=\frac{(1+\sigma)^2}{4\sigma^2}.$$
The charged Harrison two-rod solution is the archived family (A) on the rods
$I_1=[-d/2-2\mu_1,-d/2]$, $I_2=[d/2,d/2+2\mu_2]$:
$$e^{2U}=\frac{y}{(A_0-B_0y)^2},\qquad \Phi=\frac{k(1-y)}{A_0-B_0y},\qquad \gamma=\gamma_0,
\qquad y:=e^{2U_0},$$
where $U_0=U_{I_1}+U_{I_2}$ and $\gamma_0$ are the archived neutral seed functions, and
$A_0=\cosh^2(\alpha/2)$, $B_0=\sinh^2(\alpha/2)$, $k=\tfrac12\sinh\alpha$, $A_0-B_0=1$,
$\sigma=\operatorname{sech}\alpha$. The archived horizon data used below are
$$A_i=4\pi m_i^2(1+\sigma)^2\frac{d+2\sigma M}{d+2\sigma m_i},\qquad
P=\frac{\sigma^2m_1m_2}{d(d+2\sigma M)}=\frac{\mu_1\mu_2}{d(d+2M_0)},\qquad
\alpha_i:=e^{-\gamma_{\rm gap}}=1+4P . \tag{1.1}$$

For the neutral seed with arbitrary masses $\mu_1,\mu_2$ and gap $d$, the archived neutral
horizon calculation (A) gives, on rod $i$ parametrized from its **outer** pole towards its inner
pole by $s\in(0,2\mu_i)$ (for rod 1, $s=z+d/2+2\mu_1$; for rod 2, $s=d/2+2\mu_2-z$), the induced
2-metric
$$ds^2_{\rm seed}= \bar E_i(s)\,ds^2+\bar G_i(s)\,d\varphi^2,\qquad
\bar G_i(s)=4s(2\mu_i-s)\frac{d+2M_0-s}{d+2\mu_i-s}, \tag{1.2}$$
$$\bar C_i:=\sqrt{\bar E_i\bar G_i}=\frac{4\mu_i(d+2M_0)}{d+2\mu_i},\qquad
\bar E_i(s)=\frac{\bar C_i^2}{\bar G_i(s)}. \tag{1.3}$$
We write $j:=3-i$. All quantities below are evaluated on the charged solution, whose rod intervals
in the coordinate $s$ are $(0,2\mu_i)=(0,2\sigma m_i)$.

**Remark 1.1.** Equation (1.1) is the archived charged horizon area and strut pressure; we recover
the area formula as an exact integral check in Proposition 2.1 and do not claim it as new.

---

## 2. Induced metric of the charged horizon cross-sections

### Lemma 2.1 (boundary values on a rod)

On the interior of rod $i$, as $\rho\to0$ with fixed $z$ in the rod, $y=e^{2U_0}\to0$; hence
$$e^{-2U}=e^{-2U_0}(A_0-B_0 y)^2\longrightarrow A_0^2\,e^{-2U_0}=\Lambda\,e^{-2U_0},
\qquad \gamma\longrightarrow\gamma_0 . \tag{2.1}$$

**Proof.** Since $e^{2U_0}=y\to0$ on a rod and $A_0-B_0y\to A_0$ there,
$e^{-2U}=e^{-2U_0}(A_0-B_0y)^2\to A_0^2e^{-2U_0}$. Also $\gamma=\gamma_0$ identically in the
archived Harrison map. Finally $A_0=\cosh^2(\alpha/2)$ and
$\cosh\alpha=1/\sigma$ give
$A_0^2=\cosh^4(\alpha/2)=((1+\sigma)/(2\sigma))^2=\Lambda$. $\square$

### Theorem 2.1 (exact charged horizon metric)

Let $i\in\{1,2\}$, $j=3-i$. On the $t=\mathrm{const}$ cross-section of the horizon generated by
rod $i$, with coordinate $s\in(0,2\sigma m_i)$ measured from the outer pole,
$$ds^2_{H_i}=E_i(s)\,ds^2+G_i(s)\,d\varphi^2, \tag{2.2}$$
where
$$\boxed{\;
G_i(s)=\frac{(1+\sigma)^2}{\sigma^2}\frac{s(2\sigma m_i-s)(\Xi-s)}{\Delta-s},
\qquad
E_i(s)=\frac{C_i^2}{G_i(s)}=\frac{m_i^2(1+\sigma)^2\Xi^2(\Delta-s)}
{\Delta^2\,s(2\sigma m_i-s)(\Xi-s)},\;}
\tag{2.3}$$
with the abbreviations
$$\Delta:=\Delta_i:=d+2\sigma m_i,\qquad \Xi:=d+2\sigma M,\qquad
C_i:=\frac{m_i(1+\sigma)^2\Xi}{\sigma\Delta}. \tag{2.4}$$
Equivalently, $\sqrt{E_iG_i}=C_i=\Lambda\bar C_i$, $E_i=\Lambda\bar E_i$, $G_i=\Lambda\bar G_i$
with the seed quantities (1.2)--(1.3) evaluated at $\mu_i=\sigma m_i$, $M_0=\sigma M$.

Consequences, all exact:

1. **Constant area density and area.** $\sqrt{E_i(s)G_i(s)}=C_i$ for all $s$, so the area of the
   polar cap from the outer pole to latitude $s$ is linear in $s$:
   $$A_i(s)=\int_0^s\!\!\int_0^{2\pi}\sqrt{E_iG_i}\,d\varphi\,du=2\pi C_i s,\qquad
   A_i:=A_i(2\sigma m_i)=4\pi\sigma m_iC_i
   =4\pi m_i^2(1+\sigma)^2\frac{\Xi}{\Delta}. \tag{2.5}$$
   This recovers the archived charged area formula (1.1).
2. **Latitude circles.**
   $$C^{\rm circ}_i(s)=2\pi\sqrt{G_i(s)}
   =2\pi\frac{1+\sigma}{\sigma}\sqrt{\frac{s(2\sigma m_i-s)(\Xi-s)}{\Delta-s}}. \tag{2.6}$$
3. **Outer pole.** As $s\to0^+$,
   $$G_i(s)=2C_i s+O(s^2),\qquad E_i(s)=\frac{C_i}{2s}+O(1). \tag{2.7}$$
   Putting $r=\sqrt{G_i}\sim\sqrt{2C_i s}$ gives
   $ds^2_{H_i}=dr^2+r^2d\varphi^2+O(r^2)$: the outer pole is a smooth point of the 2-sphere.
4. **Inner pole and conical excess.** With $\varepsilon:=2\sigma m_i-s\to0^+$,
   $$G_i(s)=c_{\rm in}\,\varepsilon+O(\varepsilon^2),\qquad
   E_i(s)=\frac{C_i^2}{c_{\rm in}\,\varepsilon}+O(1), \tag{2.8}$$
   $$c_{\rm in}:=-G_i'(2\sigma m_i)=\frac{2m_i(1+\sigma)^2(d+2\sigma m_j)}{\sigma d}>0. \tag{2.9}$$
   Thus the inner pole is a cone of angle $2\pi\alpha_i$ with
   $$\boxed{\;
   \alpha_i=\frac{c_{\rm in}}{2C_i}
   =\frac{(d+2\sigma m_i)(d+2\sigma m_j)}{d(d+2\sigma M)}=1+4P>1,\;}
   \tag{2.10}$$
   where the last equality is the archived identity (1.1). The distributional angular defect at
   the inner pole is $2\pi(1-\alpha_i)=-8\pi P$.
5. **Meridional length.** From the outer pole to latitude $s$,
   $$L_i(s)=\int_0^s\!\!\sqrt{E_i(u)}\,du
   =C_i\int_0^s\!\sqrt{\frac{\Delta-u}{u(2\sigma m_i-u)(\Xi-u)}}\,du, \tag{2.11}$$
   an elliptic integral; at $s=2\sigma m_i$ it is the proper meridional length of the horizon.

**Proof.** By Lemma 2.1, on rod $i$ both $\rho^2e^{-2U}$ and $e^{2\gamma-2U}$ acquire the
constant factor $\Lambda$ relative to the seed; hence $G_i=\Lambda\bar G_i$ and $E_i=\Lambda\bar E_i$.
Substituting $\mu_i=\sigma m_i$, $M_0=\sigma M$ into (1.2)--(1.3) and using
$\Lambda\cdot4=(1+\sigma)^2/\sigma^2$ and $\Lambda\cdot4\sigma m_i=m_i(1+\sigma)^2/\sigma$
gives (2.3)--(2.4). Then
$\sqrt{E_iG_i}=\sqrt{\Lambda\bar E_i\,\Lambda\bar G_i}=\Lambda\bar C_i=C_i$.
The area formula (2.5) follows by integrating $2\pi C_i$ over $s\in(0,2\sigma m_i)$; the poles and
(2.8)--(2.10) follow by one-sided Taylor expansion of (2.3) (equivalently by inserting the seed
endpoint limits and the factor $\Lambda$). $\square$

**Remark 2.2 (small-$\rho$ derivation of the cone angle).** The factor $\alpha_i$ in (2.10) can
also be read from the local metric
$ds^2_{H_i}\sim C_i^2(c_{\rm in}\varepsilon)^{-1}d\varepsilon^2+c_{\rm in}\varepsilon\,d\varphi^2$:
with $r=\sqrt{G_i}\approx\sqrt{c_{\rm in}\varepsilon}$, the circumference is $2\pi r$ while the
proper distance from the cone point is $(2C_i/c_{\rm in})r$, so the angle is
$2\pi\alpha_i=\pi c_{\rm in}/C_i$. The equality $\alpha_i=e^{-\gamma_{\rm gap}}$ is the archived
charged strut-angle identity (1.1).

---

## 3. Gaussian curvature profile

For an orthogonal 2-metric $ds^2=E(s)ds^2+G(s)d\varphi^2$ of a surface of revolution,
$$K(s)=-\frac{1}{2\sqrt{EG}}\frac{d}{ds}\!\left(\frac{G'}{\sqrt{EG}}\right). \tag{3.1}$$
Since $\sqrt{E_iG_i}=C_i$ is constant in (2.3), this reduces to $K_i(s)=-G_i''(s)/(2C_i^2)$.

### Theorem 3.1 (exact curvature profile, positivity, monotonicity)

Let $i\in\{1,2\}$, $j=3-i$, $\varepsilon=2\sigma m_i-s\in(0,2\sigma m_i)$,
$u:=d+\varepsilon=d+2\sigma m_i-s\in(d,\Delta)$, and let $\Delta,\Xi,C_i$ be as in (2.4). Then
$$\boxed{\;
K_i(s)=\frac{\Delta^2}{m_i^2(1+\sigma)^2\Xi^2}
\left(1+\frac{2d\sigma m_j\,\Delta}{u^3}\right).\;}
\tag{3.2}$$
Consequences:

1. **Strict positivity.** Both factors in (3.2) are strictly positive for every $d>0$ and
   $0<s\le2\sigma m_i$ (including the limiting value at the conical point).
2. **Strict monotonicity.** For $d>0$ and $0<s<2\sigma m_i$,
   $$\boxed{\;
   \frac{dK_i}{ds}=\frac{6d\sigma m_j\,\Delta^3}
   {m_i^2(1+\sigma)^2\Xi^2\,u^4}>0,\;}
   \tag{3.3}$$
   so $K_i$ increases strictly from the outer pole to the inner conical point.
3. **Endpoint values.**
   $$\boxed{\;
   K_i(0)=\frac{\Delta^2+2d\sigma m_j}{m_i^2(1+\sigma)^2\Xi^2},
   \qquad
   K_i(2\sigma m_i)=\frac{\Delta^2(d^2+2\sigma m_j\Delta)}
   {m_i^2(1+\sigma)^2\Xi^2\,d^2}.\;}
   \tag{3.4}$$
4. **Comparison with the isolated Reissner--Nordström horizon.** Let
   $$K^{\rm RN}_i:=\frac{1}{m_i^2(1+\sigma)^2}. \tag{3.5}$$
   Then for every finite $d>0$,
   $$\boxed{\;
   K_i(0)-K^{\rm RN}_i
   =-\frac{2\sigma m_j\bigl(d+2\sigma(2m_i+m_j)\bigr)}
   {m_i^2(1+\sigma)^2\Xi^2}<0,\;}
   \tag{3.6}$$
   so the outer pole always has smaller curvature than the isolated horizon of the same mass and
   charge, while $K_i(s)>K_i(0)$ increases towards the inner pole.
5. **Neutral limit.** At $\sigma=1$, (3.2) reduces identically to the archived neutral curvature
   formula (A) with $m_i,m_j,d$.

**Proof.** Substituting (2.3) into $K_i=-G_i''/(2C_i^2)$ and simplifying gives (3.2); the
derivative of (3.2) with respect to $s$ (using $du/ds=-1$) gives (3.3). Endpoint values are
obtained from $u=\Delta$ at $s=0$ and $u=d$ at $s=2\sigma m_i$. The difference (3.6) is direct
algebra:
$\Delta^2+2d\sigma m_j-\Xi^2=-2\sigma m_j[d+2\sigma(2m_i+m_j)]$.
The neutral limit is immediate. $\square$

**Remark 3.1.** At $s\to2\sigma m_i$ the formula (3.2) has the finite limit (3.4); the conical
singularity resides in the angular identification, not in a divergence of the smooth part of the
curvature. For fixed $d>0$, the inner curvature is larger than the outer one by an explicit
rational expression, and can lie above or below $K^{\rm RN}_i$ depending on $d$ and the mass
ratio; (3.6) settles the outer-pole comparison uniformly.

---

## 4. Gauss--Bonnet, cap identity, and isoperimetric deficit

### Theorem 4.1 (global and cap curvature identities)

Let $i\in\{1,2\}$, $j=3-i$, $p_i$ be the inner conical point $s=2\sigma m_i$.

1. **Regular curvature and conical defect.**
   $$\boxed{\;
   \int_{H_i\setminus\{p_i\}}K_i\,dA
   =\int_0^{2\sigma m_i}2\pi C_iK_i(s)\,ds
   =\frac{\pi}{C_i}\bigl[G_i'(0)-G_i'(2\sigma m_i)\bigr]
   =2\pi(1+\alpha_i)=4\pi+8\pi P.\;}
   \tag{4.1}$$
   The distributional defect at the conical point is $2\pi(1-\alpha_i)=-8\pi P$, so the full
   Gauss--Bonnet integral is $4\pi$.
2. **Signed geodesic curvature of latitude circles.** With the outward normal in the increasing
   $s$ direction,
   $$\kappa_{g,i}(s)=\frac{G_i'(s)}{2C_i\sqrt{G_i(s)}},\qquad
   \oint_{s=\mathrm{const}}\!\!\kappa_{g,i}\,dl=\frac{\pi G_i'(s)}{C_i}. \tag{4.2}$$
3. **Exact cap Gauss--Bonnet identity.** For every $0<s<2\sigma m_i$, the polar cap
   $C_i(s)=\{0\le s'\le s\}$ satisfies
   $$\int_0^s2\pi C_iK_i(u)\,du+\frac{\pi G_i'(s)}{C_i}=2\pi. \tag{4.3}$$
4. **Strictly positive isoperimetric deficit.** For every $0<s\le2\sigma m_i$,
   $$\boxed{\;
   4\pi A_i(s)-C^{\rm circ}_i(s)^2
   =4\pi^2\bigl(2C_is-G_i(s)\bigr)
   =4\pi^2\frac{(1+\sigma)^2s^2}{\sigma^2}\,
   \frac{(d+2\sigma m_i)(d+2\sigma m_i-s)+2d\sigma m_j}
        {(d+2\sigma m_i)(d+2\sigma m_i-s)}>0,\;}
   \tag{4.4}$$
   with equality only at the pole $s=0$.
5. **Sharp total-curvature charge inequality.** At fixed $m_1,m_2,d$ and $\sigma\in(0,1]$,
   $$\boxed{\;
   4\pi<\int_{H_i\setminus\{p_i\}}K_i\,dA=4\pi+8\pi P
   \le 4\pi+\frac{8\pi m_1m_2}{d(d+2M)},\;}
   \tag{4.5}$$
   where the lower bound is strict for finite charge and approached as $\sigma\to0^+$, and the
   upper bound is attained if and only if $\sigma=1$ (neutral case).

**Proof.** (4.1) uses $K_i=-G_i''/(2C_i^2)$ and $2\pi C_i\int K_i ds
=(\pi/C_i)[G_i'(0)-G_i'(2\sigma m_i)]$. From (2.7) $G_i'(0)=2C_i$, and from (2.8)--(2.10)
$-G_i'(2\sigma m_i)=c_{\rm in}=2C_i\alpha_i$; hence the integral equals
$\pi[2+2\alpha_i]=2\pi(1+\alpha_i)=4\pi+8\pi P$.
(4.2) is the standard geodesic-curvature formula for a coordinate circle in an orthogonal metric;
(4.3) follows by differentiating in $s$ and using $2C_i^2K_i+G_i''=0$, with value $2\pi$ at $s=0$.
For (4.4), $A_i(s)=2\pi C_is$ and $C^{\rm circ}_i=2\pi\sqrt{G_i}$, so the left side equals
$4\pi^2(2C_is-G_i(s))$; substituting (2.3)--(2.4) and simplifying gives the displayed positive
ratio (the denominator factors are positive on $0<s<2\sigma m_i$).
For (4.5), $P(\sigma)=\sigma^2m_1m_2/[d(d+2\sigma M)]$ has
$$\frac{\partial P}{\partial\sigma}
=\frac{2\sigma m_1m_2(d+\sigma M)}{d(d+2\sigma M)^2}>0, \tag{4.6}$$
so $0<P(\sigma)\le P(1)=m_1m_2/[d(d+2M)]$ with equality only at $\sigma=1$; insert into (4.1).
$\square$

---

## 5. Willmore functional, curvature variance, and sharp inequality

Define
$$W_i:=\int_{H_i\setminus\{p_i\}}K_i^2\,dA,\qquad
\Theta_i:=\int_{H_i\setminus\{p_i\}}K_i\,dA=4\pi+8\pi P,\qquad
\bar K_i:=\frac{\Theta_i}{A_i}. \tag{5.1}$$

### Theorem 5.1 (exact Willmore functional and variance gap)

Let $\Delta=d+2\sigma m_i$, $\Xi=d+2\sigma M$, $C_i$ as in (2.4), and put
$$a_i:=2d\sigma m_j\,\Delta. \tag{5.2}$$
Then:
$$W_i=2\pi C_i\,\frac{\Delta^4}{m_i^4(1+\sigma)^4\Xi^4}
\left[
2\sigma m_i
+a_i\left(\frac1{d^2}-\frac1{\Delta^2}\right)
+\frac{a_i^2}{5}\left(\frac1{d^5}-\frac1{\Delta^5}\right)
\right]. \tag{5.3}$$
All terms in the bracket are strictly positive. Moreover, the integrated curvature variance is
$$\boxed{\;
\int_{H_i}(K_i-\bar K_i)^2\,dA
=W_i-\frac{\Theta_i^2}{A_i}
=\frac{16\pi m_j^2\sigma^4\bigl(15d^2+30d\sigma m_i+16\sigma^2m_i^2\bigr)}
{5d^3(1+\sigma)^2\Xi^3}>0.\;}
\tag{5.4}$$
Consequently the sharp Willmore/Cauchy--Schwarz inequality
$$\boxed{\;
\int_{H_i\setminus\{p_i\}}K_i^2\,dA
>\frac{\bigl(\int_{H_i\setminus\{p_i\}}K_i\,dA\bigr)^2}{A_i}
=\frac{16\pi^2(1+2P)^2}{A_i}
=\frac{4\pi(1+2P)^2}{\sigma m_i C_i}\;}
\tag{5.5}$$
holds for every finite $d>0$, with equality never attained at finite $d$ and approached in the
large-separation limit $d\to\infty$ (where the horizon becomes round).

**Proof.** From (3.2), with $u=d+\varepsilon$ and $a_i=2d\sigma m_j\Delta$,
$$K_i(s)=\frac{\Delta^2}{m_i^2(1+\sigma)^2\Xi^2}\left(1+\frac{a_i}{u^3}\right). \tag{5.6}$$
As $s$ runs from $0$ to $2\sigma m_i$, $u$ decreases from $\Delta$ to $d$ with $ds=-du$, and
$dA=2\pi C_i\,ds$ because $\sqrt{E_iG_i}=C_i$. Hence
$$W_i=2\pi C_i\left(\frac{\Delta^2}{m_i^2(1+\sigma)^2\Xi^2}\right)^2
\int_d^\Delta\left(1+\frac{a_i}{u^3}\right)^2du . \tag{5.7}$$
The elementary integral
$\int_d^\Delta(1+2a_i u^{-3}+a_i^2u^{-6})\,du
=(\Delta-d)+a_i(d^{-2}-\Delta^{-2})+\frac{a_i^2}{5}(d^{-5}-\Delta^{-5})$
gives (5.3). For (5.4), use $\Theta_i=4\pi+8\pi P$, $A_i=4\pi\sigma m_iC_i$, and algebra
$$\int_{H_i}(K_i-\bar K_i)^2\,dA=W_i-\frac{\Theta_i^2}{A_i};$$
putting over a common denominator yields the single positive factor displayed in (5.4). Since
$K_i$ is strictly increasing by (3.3), it is not constant for $d>0$, so the variance is strictly
positive; (5.5) follows from Cauchy--Schwarz. $\square$

**Remark 5.1.** Formula (5.3) is an elementary rational function of $(m_i,m_j,d,\sigma)$: the
would-be logarithm is absent because in the variable $u=d+\varepsilon$ the cubic numerator of
$K_i$ is $u^3+a_i$. Equation (5.4) shows that the variance gap diverges like $d^{-3}$ near
merger, decays like $d^{-4}$ at large separation (see Theorem 6.1 below), and vanishes as
$m_j\to0$, as it must.

---

## 6. Limits and asymptotics

### Theorem 6.1 (near-merger, large-separation, extremal, and neutral limits)

Let $i\in\{1,2\}$, $j=3-i$.

1. **Near-merger bulk ($d\to0$ at fixed $0<s<2\sigma m_i$).**
   $$G_i(s)\to\frac{(1+\sigma)^2}{\sigma^2}s(2\sigma M-s),\qquad
   E_i(s)\to\frac{M^2(1+\sigma)^2}{s(2\sigma M-s)},\qquad
   K_i(s)\to\frac{1}{M^2(1+\sigma)^2}. \tag{6.1}$$
   This is the round 2-sphere of radius $M(1+\sigma)$ (the horizon of the single
   Reissner--Nordström black hole of mass $M$ and charge $vM$). The cap $0<s<2\sigma m_i$ covers
   an area fraction tending to $m_i/M$ of the full sphere area $4\pi M^2(1+\sigma)^2$; its limiting
   area is $4\pi m_iM(1+\sigma)^2$, matching (2.5) at $d=0$.
2. **Near-merger inner boundary layer ($\varepsilon=2\sigma m_i-s=d\eta$, $\eta\ge0$ fixed,
   $d\to0$).**
   $$G_i\to4(1+\sigma)^2m_im_j\frac{\eta}{1+\eta},\qquad
   E_i\to\frac{M^2(1+\sigma)^2(1+\eta)}{4\sigma^2m_im_j\eta}, \tag{6.2}$$
   $$\boxed{\;
   K_i(2\sigma m_i-d\eta)
   =\frac{4\sigma^2m_im_j}{(1+\sigma)^2M^2d^2(1+\eta)^3}\bigl(1+O(d)\bigr).\;}
   \tag{6.3}$$
   Consequently
   $$\boxed{\;
   W_i=\int_{H_i}(K_i-\bar K_i)^2\,dA+O(d^{-2})
   =\frac{32\pi\sigma^3m_i^2m_j^2}
   {5(1+\sigma)^2M^3\,d^3}\bigl(1+O(d)\bigr).\;}
   \tag{6.4}$$
   In particular the Willmore functional and the curvature variance diverge as $d^{-3}$ at fixed
   masses and charge, while the area stays finite; the excess curvature is concentrated in the
   $O(d)$ boundary layer at the inner pole.
3. **Large-separation limit ($d\to\infty$ at fixed $s$ and fixed $m_i,\sigma$).**
   $$G_i(s)\to\frac{(1+\sigma)^2}{\sigma^2}s(2\sigma m_i-s),\qquad
   E_i(s)\to\frac{m_i^2(1+\sigma)^2}{s(2\sigma m_i-s)},\qquad
   K_i(s)\to\frac{1}{m_i^2(1+\sigma)^2}, \tag{6.5}$$
   the round Reissner--Nordström horizon of mass $m_i$ and charge $vm_i$ (radius
   $r_{+,i}=m_i(1+\sigma)$). Moreover
   $$W_i=\frac{4\pi}{m_i^2(1+\sigma)^2}
   \left[1-\frac{2\sigma m_j}{d}
   +\frac{4\sigma^2m_j(2m_i+m_j)}{d^2}+O(d^{-3})\right], \tag{6.6}$$
   $$\int_{H_i}(K_i-\bar K_i)^2\,dA
   =\frac{48\pi\sigma^4m_j^2}{(1+\sigma)^2d^4}\bigl(1+O(d^{-1})\bigr). \tag{6.7}$$
   Thus the Willmore inequality tends to equality only as $d\to\infty$.
4. **Extremal limit ($\sigma\to0^+$ at fixed $m_i,m_j,d>0$).** In the rescaled latitude
   coordinate $\tau:=s/(2\sigma m_i)\in(0,1)$ (with $\tau=(1-\cos\theta)/2$),
   $$G_i(2\sigma m_i\tau)\to4m_i^2\tau(1-\tau),\qquad
   E_i(s)\,ds^2\to m_i^2\,d\theta^2,\qquad
   K_i(s)\to\frac{1}{m_i^2} \tag{6.8}$$
   uniformly in $\tau\in(0,1)$. Each horizon cross-section collapses to the round extremal
   Reissner--Nordström horizon of radius $m_i$, with area $A_i\to4\pi m_i^2$, while the rod
   coordinate length $2\sigma m_i\to0$; the total curvature integral tends to $4\pi$ because
   $P\to0$ (at fixed $d$).
5. **Neutral limit $\sigma=1$.** Formulas (2.3), (3.2), (4.1)--(4.4) reduce identically to the
   archived neutral intrinsic horizon geometry of the seed with physical masses $m_i$; (5.3)--
   (5.5) give the neutral Willmore functional and variance, which are not contained in the
   archive.

**Proof.** (6.1) and (6.5) are direct limits of (2.3) and (3.2). For (6.2)--(6.3), substitute
$s=2\sigma m_i-d\eta$ (so $\varepsilon=d\eta$, $u=d(1+\eta)$) into (2.3) and (3.2) and let
$d\to0$ at fixed $\eta$. For (6.4), insert (6.3) into (5.4) (or expand (5.4) at $d=0$); the
leading term is computed from
$\int_0^\infty(1+\eta)^{-6}d\eta=1/5$, or directly from the exact rational formula (5.4).
For (6.6)--(6.7), expand (5.3) and (5.4) in $1/d$. For (6.8), set $s=2\sigma m_i\tau$ in
(2.3),(3.2) and note that the factors $(1+\sigma)^2\to1$, $\Delta\to d$, $\Xi\to d$, and
$s(2\sigma m_i-s)=4\sigma^2m_i^2\tau(1-\tau)$; the proper metric statement follows from
$ds=2\sigma m_i\,d\tau$ and
$E_i(s)\sim[4\sigma^2\tau(1-\tau)]^{-1}$. The neutral limit is substitution $\sigma=1$. $\square$

---

## 7. Verification

`verify.py` performs deterministic checks with SymPy and mpmath (60-digit working precision):

- exact symbolic verification of $E_iG_i=C_i^2$, the curvature identity
  $K_i=-G_i''/(2C_i^2)$ and the closed form (3.2), the derivative (3.3), endpoint formulas
  (3.4), the outer-pole comparison (3.6), the cone factor (2.10), Gauss--Bonnet (4.1), the cap
  identity (4.3), the isoperimetric deficit (4.4), the Willmore formula (5.3), and the variance
  factorization (5.4);
- exact symbolic limits (6.1)--(6.8) and the charge monotonicity (4.6);
- high-precision numerical checks, at five parameter sets covering the neutral, charged
  unequal-mass, near-merger, large-separation, and near-extremal regimes, of the curvature
  integral, Willmore integral, variance gap, area, isoperimetric deficit, Cauchy--Schwarz
  positivity, and asymptotic limits.

All checks pass; `verify_output.txt` ends with `ALL CHECKS PASSED`.

---

## 8. Archived, classical, and new material; scope and limitations

| Item | Origin |
|---|---|
| Weyl metric; neutral two-rod seed $U_0,\gamma_0$; rod intervals; $P,\alpha_i=1+4P$ | archived (`results/gr_findings/d1_two_rod/report.md`) (A) |
| Charged Harrison map $e^{2U}=y/(A_0-B_0y)^2$, $\Phi=k(1-y)/(A_0-B_0y)$, $\gamma=\gamma_0$; horizon data $A_i$, $T_{H,i}$, $P$ | archived `swarm_smy5jvgwv_m7/report.md` (A) |
| Neutral seed horizon metric $\bar E_i,\bar G_i,\bar C_i$ and neutral curvature formulas | archived `swarm_smy5jvgwv_m2/report.md` (A) |
| Charged horizon metric scaling $E_i=\Lambda\bar E_i$, $G_i=\Lambda\bar G_i$; explicit formulas (2.3)--(2.11) | new here (P) |
| Exact charged curvature profile (3.2)--(3.6); positivity, monotonicity, outer-pole comparison | new here (P) |
| Charged Gauss--Bonnet identities, conical defect, cap identity, isoperimetric deficit, charge inequality (4.5) | new here (P) |
| Exact Willmore functional (5.3), curvature variance (5.4), sharp Willmore inequality (5.5), asymptotics (6.4),(6.6),(6.7) | new here (P) |
| Near-merger, large-separation, extremal and neutral limits (6.1)--(6.8) | new here (P) |
| Deterministic symbolic/numerical verification | `verify.py` $\to$ `verify_output.txt` (C) |

**Scope and non-claims.**

- This is exact mathematics for the static charged Harrison two-rod family and its induced horizon
  2-geometry; it is not a dynamical merger, not numerical relativity, and makes no claim about
  radiative evolution or the general two-black-hole problem.
- The 4D null/extrinsic horizon geometry, Petrov type, tidal tensor, light rings and geodesics are
  outside the scope; they are treated by other archived or parallel directions.
- The neutral $\sigma=1$ formulas for the metric and Gaussian curvature are archived; our new
  charged statements reduce to them, and we do not claim them as new. The charged Willmore
  functional, curvature variance and the sharp inequality (5.5) are new (the neutral case
  $\sigma=1$ included).
- No claim of literature priority is made. The only classical inputs are the Weyl/Israel--Khan
  two-rod family and its real Harrison deformation, already verified in the archived reports; the
  neutral seed formulas are used as archived inputs and are not re-proved.
