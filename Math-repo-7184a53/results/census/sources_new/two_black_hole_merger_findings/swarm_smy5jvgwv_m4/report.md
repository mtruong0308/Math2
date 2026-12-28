# m4 — Petrov algebraic type of the static Israel–Khan/Bach–Weyl two-rod spacetime

**Status key.** (P) proved/derived here with exact algebra and saved verification; (A) archived input; (C) high-precision computed check; (O) open/not claimed.

| Item | Where | Status |
|---|---|---|
| Weyl metric, rods, $M=m_1+m_2$, $\gamma_{\rm gap}$ | §1; archived `results/gr_findings/d1_two_rod/report.md` | (A) |
| Purely electric Weyl tensor $E_{ij}=C_{0i0j}$ and exact components | Prop. 1, §2.1 | (P) |
| Self-dual invariants $\mathcal I,\mathcal J$, speciality invariant $\mathcal S$ | Prop. 2, §2.2 | (P) |
| Symmetry axis is type D; exact eigenvalue $\lambda$, gap-axis formulas, tip limits | Prop. 3, §3 | (P) |
| Equal-mass equatorial plane: exact differences $D_i$, quartic, unique type-D ring, type I elsewhere | Prop. 4, §4 | (P) |
| Near-contact expansions of $\mathcal S$ (fixed $\rho$, boundary layer $\rho=kd$, near axis, ring scaling) | Props. 5–7 and Cor. 8, §5 | (P) |
| Deterministic symbolic + 60-digit checks | `verify.py` → `verify_output.txt` | (C)+(P) |

## 1. Setup and archived inputs

Use $G=c=1$ and the static axisymmetric Weyl metric
$$ds^2=-e^{2U}dt^2+e^{-2U}\big[e^{2\gamma}(d\rho^2+dz^2)+\rho^2d\phi^2\big],
\qquad \rho>0,\quad -\infty<z<\infty .$$
The two finite rods are
$$I_1=[-d/2-2m_1,-d/2],\qquad I_2=[d/2,d/2+2m_2],\qquad m_1,m_2>0,\ d>0,\qquad M:=m_1+m_2 .$$
The vacuum Weyl potential is
$$U=U_1+U_2,\qquad
U_i=\frac12\ln\frac{R_i^{(a)}+R_i^{(b)}-2m_i}{R_i^{(a)}+R_i^{(b)}+2m_i},\qquad
R_i^{(a)}=\sqrt{\rho^2+(z-a_i)^2},\ R_i^{(b)}=\sqrt{\rho^2+(z-b_i)^2},$$
with $a_i,b_i$ the endpoints of $I_i$. The vacuum Weyl equations are
$$\Delta U:=U_{\rho\rho}+\frac1\rho U_\rho+U_{zz}=0,\qquad
\gamma_\rho=\rho(U_\rho^2-U_z^2),\qquad \gamma_z=2\rho U_\rho U_z . \tag{1.1}$$
On the axis outside the rods, $\gamma$ is constant on each interval; on the gap axis $-d/2<z<d/2$ the archived value is
$$e^{2\gamma_{\rm gap}}=\left(\frac{d(d+2M)}{(d+2m_1)(d+2m_2)}\right)^2
\iff e^{\gamma_{\rm gap}}=\frac{d(d+2M)}{(d+2m_1)(d+2m_2)}<1 . \tag{1.2}$$
(Throughout, $U,\gamma$ denote the exact two-rod potentials; all differentiations are exact. The axis $\rho=0$ is reached as the limit $\rho\to0^+$ from the vacuum region; the strut is the distributional conical singularity on the gap axis. No dynamical two-body claim is made.)

## 2. Purely electric Weyl tensor and algebraic invariants

### 2.1 Orthonormal frame and Cartan computation

Introduce the orthonormal coframe
$$\theta^0=e^{U}dt,\quad \theta^1=e^{-U+\gamma}d\rho,\quad
\theta^2=e^{-U+\gamma}dz,\quad \theta^3=e^{-U}\rho\,d\phi, \tag{2.1}$$
so $ds^2=-(\theta^0)^2+(\theta^1)^2+(\theta^2)^2+(\theta^3)^2$. Write
$p=U_\rho$, $q=U_z$. Solving the first Cartan structure equations
$d\theta^a+\omega^a{}_b\wedge\theta^b=0$, $\omega_{ab}=-\omega_{ba}$, gives the nonzero connection one-forms
$$\begin{aligned}
\omega^0{}_1&=e^{U-\gamma}p\,\theta^0,&
\omega^0{}_2&=e^{U-\gamma}q\,\theta^0,\\
\omega^1{}_2&=e^{U-\gamma}\big[(\gamma_z-q)\theta^1+(p-\gamma_\rho)\theta^2\big],&
\omega^1{}_3&=e^{U-\gamma}(p-1/\rho)\theta^3,&
\omega^2{}_3&=e^{U-\gamma}q\,\theta^3 ,
\end{aligned} \tag{2.2}$$
and $\omega^a{}_b=-\omega^b{}_a$ in the Lorentzian sense. The curvature two-forms
$\Omega^a{}_b=d\omega^a{}_b+\omega^a{}_c\wedge\omega^c{}_b$ give the Weyl curvature.

Define the electric part of the Weyl tensor in the static orthonormal frame $e_0,e_1,e_2,e_3$ dual to (2.1):
$$E_{ij}:=C_{abcd}e_0{}^a e_i{}^b e_0{}^c e_j{}^d=C_{0i0j},\qquad i,j\in\{1,2,3\}. \tag{2.3}$$
Because the metric is static, $t\mapsto-t$ is an isometry reversing $e_0$ and fixing $e_1,e_2,e_3$; hence $C_{0ijk}=-C_{0ijk}=0$. Thus the Weyl tensor is purely electric ($H_{ij}=0$ with respect to the static observer). Also $E_{ij}=E_{ji}$ and, by the vacuum Einstein equations $\operatorname{Ric}=0$, $\operatorname{tr}E=0$ whenever $\Delta U=0$.

**Proposition 1 (exact electric Weyl tensor).** *In the orthonormal frame (2.1), with $p=U_\rho$, $q=U_z$, $a=U_{\rho\rho}$, $b=U_{\rho z}$, $c=U_{zz}$, the components $E_{ij}=C_{0i0j}$ are zero for $(i,j)=(1,3),(2,3)$ and*
$$E_{ij}=e^{2U-2\gamma}\widehat E_{ij}, \tag{2.4}$$
*where, after using the Weyl relations (1.1),*
$$\boxed{\begin{aligned}
\widehat E_{11}&=2p^2-\rho p^3+3\rho p q^2+a-q^2,\\
\widehat E_{12}=\widehat E_{21}&=3pq-3\rho p^2q+\rho q^3+b,\\
\widehat E_{22}&=-p^2+\rho p^3-3\rho p q^2+2q^2+c,\\
\widehat E_{33}&=\frac{p}{\rho}-p^2-q^2,
\qquad \widehat E_{13}=\widehat E_{23}=0.
\end{aligned}} \tag{2.5}$$
*Moreover, before imposing the Weyl equations for $\gamma$,*
$$\begin{aligned}
E_{11}&=e^{2U-2\gamma}\left(2p^2-p\gamma_\rho+a-q^2+q\gamma_z\right),\\
E_{12}&=e^{2U-2\gamma}\left(3pq-p\gamma_z-q\gamma_\rho+b\right),\\
E_{22}&=e^{2U-2\gamma}\left(-p^2+p\gamma_\rho+2q^2-q\gamma_z+c\right),\\
E_{33}&=e^{2U-2\gamma}\left(\frac p\rho-p^2-q^2\right),
\end{aligned} \tag{2.6}$$
*and $\operatorname{tr}\widehat E=\Delta U$.*

**Proof.** Substituting the connection (2.2) into $\Omega^a{}_b$ gives (2.6) after collecting components $R_{0i0j}$; this is a finite algebraic calculation reproduced symbolically in `verify.py` (Cartan structure equations with generic $U(\rho,z),\gamma(\rho,z)$). Replacing $\gamma_\rho,\gamma_z$ by the Weyl relations (1.1) turns (2.6) into (2.5). Summing (2.5) gives $\widehat E_{11}+\widehat E_{22}+\widehat E_{33}=a+c+p/\rho=\Delta U$. $\square$

### 2.2 Self-dual invariants and speciality invariant

For a purely electric Weyl tensor the pseudoscalar $C_{abcd}{}^\star C^{abcd}$ vanishes. Define the real invariants
$$\mathcal I:=\frac1{16}C_{abcd}C^{abcd},\qquad
\mathcal J:=\frac1{96}C_{ab}{}^{cd}C_{cd}{}^{ef}C_{ef}{}^{ab}, \tag{2.7}$$
and, when $\mathcal I\ne0$,
$$\mathcal S:=\frac{27\,\mathcal J^2}{\mathcal I^3}. \tag{2.8}$$
Here $\mathcal S$ is the dimensionless speciality invariant; we do not rely on any convention-dependent sign of $\mathcal J$.

**Proposition 2 (classification identity).** *For the purely electric Weyl tensor (2.3),*
$$\mathcal I=\frac12\operatorname{tr}E^2,\qquad
\mathcal J=-\frac16\operatorname{tr}E^3. \tag{2.9}$$
*Let $\lambda_1,\lambda_2,\lambda_3$ be the eigenvalues of $E$ (equivalently of $\widehat E$), so $\lambda_1+\lambda_2+\lambda_3=0$, and put*
$$D_1:=\lambda_1-\lambda_2,\quad D_2:=\lambda_2-\lambda_3,\quad D_3:=\lambda_3-\lambda_1 . \tag{2.10}$$
*Then*
$$\mathrm{Disc}:=\prod_{i<j}(\lambda_i-\lambda_j)^2=D_1^2D_2^2D_3^2
=\frac{(\operatorname{tr}E^2)^3}{2}-3(\operatorname{tr}E^3)^2\ge0, \tag{2.11}$$
$$\mathcal I^3-27\mathcal J^2=\frac14\mathrm{Disc}, \tag{2.12}$$
$$\boxed{\mathcal S=1-\frac{2\,\mathrm{Disc}}{(\operatorname{tr}E^2)^3}
=1-\frac{54\,D_1^2D_2^2D_3^2}{(D_1^2+D_2^2+D_3^2)^3}}\qquad(\mathcal I\ne0). \tag{2.13}$$
*Consequences: (i) $\mathcal S\le1$, with $\mathcal S=1$ iff two eigenvalues of $E$ coincide; (ii) if $E$ has three distinct eigenvalues, the Weyl tensor is Petrov type I and $\mathcal S<1$; if exactly two eigenvalues are equal and nonzero, it is type D with $\mathcal S=1$; if all three vanish, it is type O (conformally flat) and $\mathcal I=0$.*

**Proof.** With the electric tensor $E=\mathrm{diag}(a,b,-a-b)$, the purely electric vacuum Weyl tensor has $C_{0i0j}=E_{ij}$ and spatial components
$C_{ijkl}=E_{ik}\delta_{jl}-E_{il}\delta_{jk}-E_{jk}\delta_{il}+E_{jl}\delta_{ik}$ (the three-dimensional Ricci of the static slice equals $E$). Direct contraction yields $C_{abcd}C^{abcd}=8\operatorname{tr}E^2$ and $C_{ab}{}^{cd}C_{cd}{}^{ef}C_{ef}{}^{ab}=-16\operatorname{tr}E^3$, giving (2.9) (checked symbolically in `verify.py`). For tracefree $E$, $D_1+D_2+D_3=0$ and $\operatorname{tr}E^2=(D_1^2+D_2^2+D_3^2)/3$; substituting $a,b,c$ gives (2.11)–(2.13). The algebraic type statements follow from the standard purely electric reduction of Petrov's classification: the self-dual Weyl tensor is determined by the real symmetric tracefree $E$, with three distinct eigenvalues giving type I, a double eigenvalue (with nonzero third) giving type D, and $E=0$ giving type O. $\square$

## 3. Symmetry axis: exact type D and eigenvalue

On the axis $\rho=0$ outside the rods (and in the limit $\rho\to0^+$ on the gap axis), axial symmetry makes $U$ even in $\rho$, so $p=0$, $b=U_{\rho z}=0$, and $p/\rho\to a=U_{\rho\rho}$. Harmonicity gives $a=-c/2$, and (1.1) gives $\gamma_\rho=\gamma_z=0$.

**Proposition 3 (axis theorem).** *At every axis point reached from the vacuum region, the electric Weyl tensor is diagonal in the frame (2.1),*
$$\widehat E=\operatorname{diag}(\widehat\lambda,-2\widehat\lambda,\widehat\lambda),\qquad
\lambda:=\text{eigenvalue of }E=e^{2U-2\gamma}\widehat\lambda, \tag{3.1}$$
*with*
$$\boxed{\lambda=-\frac14 e^{-2\gamma}\,\partial_z^2\!\left(e^{2U}\right)
=-\frac14 e^{-2\gamma}\big(E_{2,zz}\big),\qquad E_2:=e^{2U}.} \tag{3.2}$$
*Hence on the axis the Weyl tensor is Petrov type D wherever $\lambda\ne0$ (with $\mathcal S=1$), and type O if $\lambda=0$; no other Petrov type occurs on the axis.*

**Proof.** Putting $p=0$, $b=0$, $a=-c/2$ into (2.5) gives $\widehat E_{11}=\widehat E_{33}=-c/2-q^2$ and $\widehat E_{22}=c+2q^2=-2\widehat E_{11}$. For the identity, write $E_2=e^{2U}$: $U_z=E_{2,z}/(2E_2)$ and $U_{zz}=E_{2,zz}/(2E_2)-E_{2,z}^2/(2E_2^2)$, so
$-\tfrac12U_{zz}-U_z^2=-E_{2,zz}/(4E_2)$; multiplying by $e^{2U-2\gamma}=E_2e^{-2\gamma}$ yields (3.2). $\square$

### 3.1 Exact two-rod axis formulas

On the gap axis $-d/2<z<d/2$ (with $M=m_1+m_2$):
$$e^{2U(0,z)}=\frac{(2z+d)(d-2z)}{(2z+d+4m_1)(d+4m_2-2z)} . \tag{3.3}$$
Using (1.2) and (3.2) gives the exact closed form
$$\lambda_{\rm gap}(z)=
-\frac14\left(\frac{(d+2m_1)(d+2m_2)}{d(d+2M)}\right)^2
\partial_z^2\left[\frac{(2z+d)(d-2z)}{(2z+d+4m_1)(d+4m_2-2z)}\right]. \tag{3.4}$$
Its explicit values at the gap centre and at the two inner rod tips are
$$\boxed{\begin{aligned}
\lambda_{\rm gap}(0)&=
\frac{8(d+2m_1)^2(d+2m_2)^2\left[d^3M+20d^2m_1m_2+32dm_1m_2M+64m_1^2m_2^2\right]}
{d^2(d+4m_1)^3(d+4m_2)^3(d+2M)^2},\\
\lim_{z\to -d/2^+}\lambda_{\rm gap}(z)&=
\frac{(d+2m_1)^2(d^2+2dm_2+4m_1m_2)}{8d^2m_1^2(d+2M)^2},\\
\lim_{z\to d/2^-}\lambda_{\rm gap}(z)&=
\frac{(d+2m_2)^2(d^2+2dm_1+4m_1m_2)}{8d^2m_2^2(d+2M)^2}.
\end{aligned}} \tag{3.5}$$
In particular, at $z=0$ and as $d\to0$,
$$\lambda_{\rm gap}(0)=\frac{m_1m_2}{2M^2d^2}+O(d^{-1}),\qquad
\lim_{z\to\pm d/2^{\mp}}\lambda_{\rm gap}(z)=\frac{m_1m_2}{2M^2d^2}+O(d^{-1}), \tag{3.6}$$
so the axis eigenvalue (and hence the Weyl curvature scale) blows up as $d^{-2}$ at the pinching inner tips and at the gap centre.

For equal masses $m_1=m_2=m$ the whole gap-axis formula simplifies to
$$\boxed{\lambda_{\rm gap}^{\rm eq}(z)=
\frac{16\,m(d+2m)^5\big[(d+4m)^2+12z^2\big]}
{d^2(d+4m)^2\big[(d+4m)^2-4z^2\big]^3}>0\qquad(|z|\le d/2),} \tag{3.7}$$
and at $z=0$
$$\lambda_{\rm gap}^{\rm eq}(0)=\frac{16\,m(d+2m)^5}{d^2(d+4m)^6}
=\frac{1}{8d^2}+\frac{1}{8dm}+\frac{1}{128m^2}+O(d). \tag{3.8}$$
The positivity in (3.7) shows that the equal-mass gap axis is strictly type D everywhere ($\lambda>0$).

On the outer axis $z>d/2+2m_2$ (outside the rods) $\gamma=0$ and
$$e^{2U}=\frac{(z+d/2)(z-d/2-2m_2)}{(z+d/2+2m_1)(z-d/2)},$$
so $\lambda_{\rm out}(z)=-\frac14\partial_z^2e^{2U}$. Its outer-tip value and far field are
$$\boxed{
\lim_{z\to (d/2+2m_2)^+}\lambda_{\rm out}(z)
=\frac{d^2+2dm_1+4dm_2+4m_2^2}{8m_2^2(d+2M)^2}
\xrightarrow[d\to0]{}\frac{1}{8M^2},\qquad
\lambda_{\rm out}(z)=\frac{M}{z^3}+O(z^{-4})\quad(z\to+\infty).} \tag{3.9}$$
(The value $1/(8M^2)$ is the Schwarzschild horizon value $M/(2M)^3$; the inner-tip value instead diverges as $d^{-2}$.) The formulas (3.5), (3.7), (3.9) follow by differentiating the rational functions (3.3) and taking elementary limits; they are verified symbolically in `verify.py`.

## 4. Equal-mass equatorial plane: type-D ring and type I elsewhere

Assume now $m_1=m_2=m$. The spacetime is symmetric under $z\mapsto-z$, so on the equatorial plane $z=0$ we have $U_z=U_{\rho z}=0$ and hence from (2.5) $\widehat E_{12}=0$: the electric tensor is diagonal there. Put
$$s=s(\rho,d):=\sqrt{\rho^2+(d/2+2m)^2}+\sqrt{\rho^2+(d/2)^2}>d+2m,\qquad \rho>0. \tag{4.1}$$
At $z=0$ the two equal rods give
$$U(\rho,0)=\ln\frac{s-2m}{s+2m},\qquad
e^{2U}=\left(\frac{s-2m}{s+2m}\right)^2, \tag{4.2}$$
and eliminating $\rho$ in favour of $s$ gives
$$\rho^2=F(s):=\frac{\left(s^2-2dm-4m^2\right)^2-d^2s^2}{4s^2},
\qquad
F'(s)=\frac{(s^2-2dm-4m^2)(s^2+2dm+4m^2)}{2s^3}>0 \tag{4.3}$$
for $s>d+2m$. Indeed $U_s=4m/(s^2-4m^2)$ and $\partial s/\partial\rho=2\rho/F'(s)$; substituting into (2.5) and using $U_z=U_{\rho z}=0$ gives the following exact differences of the diagonal entries $\widehat E_{11},\widehat E_{22},\widehat E_{33}$.

**Proposition 4 (equatorial type-D ring).** *Let $m>0,d>0$, $z=0$, $\rho>0$ and $s=s(\rho,d)>d+2m$. Define*
$$\mathcal D(s,d,m):=(s^2-4m^2)(s^2-2dm-4m^2)^2(s^2+2dm+4m^2)^2>0, \tag{4.4}$$
$$\begin{aligned}
D_1&:=\widehat E_{11}-\widehat E_{22}
=\frac{48m s^3}{\mathcal D}\,\mathcal P(s,d,m),\\
D_2&:=\widehat E_{22}-\widehat E_{33}
=-\frac{48dm(d+4m)s^5}{\mathcal D}<0,\\
D_3&:=\widehat E_{33}-\widehat E_{11}
=\frac{48m s^3(s-2m)(s-d-2m)(s+d+2m)}
{(s+2m)(s^2-2dm-4m^2)^2(s^2+2dm+4m^2)^2}>0,
\end{aligned} \tag{4.5}$$
*where*
$$\mathcal P(s,d,m)=-s^4+4ms^3+(2d^2+8dm)s^2-(4d^2m+16dm^2+16m^3)s+4d^2m^2+16dm^3+16m^4 . \tag{4.6}$$
*Writing $x:=s-d-2m>0$ (so $\rho=0$ is $x=0$),*
$$\boxed{\mathcal P(d+2m+x,d,m)
=d(d+2m)^2(d+4m)+8dm(d+2m)x-4d(d+m)x^2-4(d+m)x^3-x^4.} \tag{4.7}$$
*Consequently:*
1. *There is exactly one $x_*=x_*(d,m)>0$ with $\mathcal P(d+2m+x_*,d,m)=0$. The function $\rho\mapsto s(\rho,d)$ is strictly increasing from $d+2m$ to $\infty$, so there is exactly one ring radius $\rho_*=\rho_*(d,m)>0$, given by $\rho_*^2=F(d+2m+x_*)$, at which $D_1=0$.*
2. *At the axis limit $\rho=0$ one has $D_3=0$ ($D_1=-D_2\ne0$); at $\rho=\rho_*$ one has $D_1=0$ ($D_2,D_3\ne0$). At both loci the Weyl tensor is type D (nonzero double eigenvalue).*
3. *For every $\rho>0$ with $\rho\ne\rho_*$, all three differences $D_1,D_2,D_3$ are nonzero; the three eigenvalues of $E$ are distinct, so the Weyl tensor is Petrov type I. In particular the equal-mass equatorial plane has no other type-D or conformally flat points.*
4. *At every $\rho>0$ the speciality invariant is*
$$\boxed{\mathcal S(\rho,d)=1-\frac{54\,D_1^2D_2^2D_3^2}{(D_1^2+D_2^2+D_3^2)^3},} \tag{4.8}$$
*with $0\le\mathcal S<1$ off the ring and axis, and $\mathcal S=1$ at $\rho=\rho_*$ and in the axis limit.*

**Proof.** The coordinate relation (4.3) follows from $s_1-s_2=(s_1^2-s_2^2)/s=2m(d+2m)/s$ with $s_i=\sqrt{\rho^2+(d/2+2m)^2}$ or $\sqrt{\rho^2+(d/2)^2}$. The factorization (4.5) is obtained by chain-rule differentiation of (4.2): $p^2=U_s^2(2\rho/F')^2$, $p/\rho=2U_s/F'$, $U_{\rho\rho}=G+2\rho^2G'/F'$ with $G=2U_s/F'$, $U_{zz}=-U_{\rho\rho}-p/\rho$ (harmonicity), and substitution into $\widehat E_{11},\widehat E_{22},\widehat E_{33}$; the resulting rational functions factor as (4.5). (The computation is reproduced symbolically in `verify.py`.)

For (4.7), direct expansion of $\mathcal P$ with $s=d+2m+x$ gives the stated coefficients; all are positive in the displayed form except the three explicitly negative terms. Hence $\widetilde{\mathcal P}(x):=\mathcal P(d+2m+x,d,m)$ satisfies $\widetilde{\mathcal P}(0)>0$, $\widetilde{\mathcal P}(x)\to-\infty$ as $x\to\infty$, $\widetilde{\mathcal P}'(0)>0$, and $\widetilde{\mathcal P}'(x)=c_1-2c_2x-3c_3x^2-4x^3$ is strictly decreasing for $x>0$. Thus $\widetilde{\mathcal P}$ has exactly one positive zero. By (4.3), $F'(s)>0$ for $s>d+2m$ (both factors in the numerator and $s^3$ are positive), so $s\mapsto\rho$ is strictly increasing and $x_*$ gives exactly one ring radius $\rho_*>0$. The signs of $D_2<0$ and $D_3>0$ are immediate from (4.5); $D_1$ has the sign of $\widetilde{\mathcal P}(x)$ and vanishes only at $x_*$. Since $D_1+D_2+D_3=0$ (trace zero), at $x=0$ and $x=x_*$ one pair of eigenvalues coincides while the third differs (nonzero $D_2$), giving type D by Proposition 2; elsewhere all three eigenvalues are distinct, giving type I. Formula (4.8) is (2.13) with the scale factor $e^{2U-2\gamma}$ cancelling. $\square$

**Corollary 8 (near-contact ring position).** *For fixed $m>0$ and $d\to0^+$,*
$$\boxed{x_*(d,m)=(4m^2d)^{1/3}+O(d^{2/3}),\qquad
\rho_*(d,m)=(4m^2d)^{1/3}+O(d^{2/3}).} \tag{4.9}$$
*For example, at $m=d=1$, $s_*=4.8469292980\ldots$ and $\rho_*=1.7338622344\ldots$.*

**Proof.** Put $x=d^{1/3}y$ in (4.7): the leading $O(d)$ terms are $d(d+2m)^2(d+4m)\sim16m^3d$ and $-4(d+m)x^3\sim-4md y^3$; balancing gives $y^3=4m^2$. Since $x_*^2\sim d^{2/3}$ dominates $O(d)$ and $F(s)=x^2(1+O(x)+O(d))$ near $s=2m$, the same leading constant holds for $\rho_*$. $\square$

**Remark (absence of an off-equator claim).** For unequal masses there is no $z\mapsto-z$ symmetry plane, and off the axis/equator $E$ has non-diagonal entries; a global classification of off-equator degenerate points is not attempted here (see §6). On the whole symmetry axis, Proposition 3 holds for arbitrary $m_1,m_2$.

## 5. Near-contact asymptotics of the speciality invariant

Throughout this section $m_1=m_2=m$ and the point is on the equatorial plane $z=0$.

### 5.1 Fixed material/coordinate radius $\rho>0$, $d\to0$

Define
$$s_0(\rho):=\rho+\sqrt{\rho^2+4m^2}>2m \tag{5.1}$$
(so $s_0$ is the $d=0$ value of $s$; at $d=0$ the two rods merge into the Schwarzschild rod of mass $2m$). Note $s_0^2-4m^2=2\rho s_0$.

**Proposition 5 (fixed-$\rho$ splitting).** *For fixed $\rho>0$ and $d\to0^+$,*
$$\boxed{\mathcal S(\rho,d)-1
=-\frac{27\,m^2\,s_0(\rho)^2}{\rho^2\big(s_0(\rho)-2m\big)^4}\,d^2+O(d^3)
=-\frac{27m^2}{4\rho^4}d^2-\frac{27m^3}{\rho^5}d^2+O(\rho^{-6}d^2).} \tag{5.2}$$

**Proof.** At $d=0$ the quantities (4.5) reduce to
$$D_{1,0}=-D_{3,0}=-\frac{48ms_0^3}{(s_0+2m)^2(s_0^2+4m^2)^2},\qquad D_{2,0}=0, \tag{5.3}$$
and the linear coefficient of $D_2$ is
$$D_{2,1}:=\left.\frac{\partial D_2}{\partial d}\right|_{d=0,s=s_0}
=-\frac{192m^2s_0^5}{(s_0^2-4m^2)^3(s_0^2+4m^2)^2}. \tag{5.4}$$
(The derivative of $s$ with respect to $d$ only affects $D_2$ at $O(d^2)$.) Hence
$D_1=D_{1,0}+O(d)$, $D_3=-D_{1,0}+O(d)$, $D_2=D_{2,1}d+O(d^2)$, so
$$D_1^2+D_2^2+D_3^2=2D_{1,0}^2+O(d),\qquad
D_1^2D_2^2D_3^2=D_{1,0}^4D_{2,1}^2d^2+O(d^3).$$
Substituting into (4.8) gives
$\mathcal S-1=-\frac{27}{4}(D_{2,1}/D_{1,0})^2d^2+O(d^3)$. Now
$$\frac{D_{2,1}}{D_{3,0}}
=-\frac{4ms_0^2}{(s_0-2m)^3(s_0+2m)}
=-\frac{2ms_0}{\rho(s_0-2m)^2},$$
using $s_0^2-4m^2=2\rho s_0$; squaring and multiplying by $27/4$ gives (5.2). The far-$\rho$ expansion follows from $s_0=2\rho+2m^2/\rho+\cdots$. $\square$

### 5.2 Inner boundary layer $\rho=kd$, $d\to0$

The expansion (5.2) is non-uniform as $\rho\to0$ (the coefficient diverges as $\rho^{-2}$). In the inner region $\rho=kd$ with fixed $k>0$ the scaling changes.

**Proposition 6 (boundary layer).** *Fix $m>0$ and $k>0$, and set $\rho=kd$. Put*
$$\lambda_k:=\frac12+\sqrt{k^2+\frac14}>1. \tag{5.5}$$
*Then as $d\to0^+$ (with $k$ fixed),*
$$\boxed{\mathcal S(kd,d)-1
=-\frac{27}{64}\,\frac{\lambda_k^4(\lambda_k-1)^2}{m^4}\,d^4\,(1+O(d)).} \tag{5.6}$$
*In particular $\mathcal S\to1$ in the pinching region as well, but only at order $d^4$, slower than the $d^2$ law at fixed $\rho>0$; at $k=0$ (exactly on the axis) $\mathcal S=1$ identically and the coefficient vanishes because $\lambda_0=1$.*

**Proof.** With $\rho=kd$, (4.1) gives
$s=\sqrt{k^2d^2+(d/2+2m)^2}+d\sqrt{k^2+1/4}=2m+\lambda_k d+O(d^2)$.
Set $s=2m+\lambda d$ with $\lambda=\lambda_k>1$. Leading orders in (4.5) are
$$D_1=\frac{6}{\lambda(2\lambda-1)^2}\,d^{-2}+O(d^{-1}),\qquad
D_2=-\frac{6}{\lambda(2\lambda-1)^2}\,d^{-2}+O(d^{-1}),$$
$$D_3=\frac{3\lambda(\lambda-1)}{2m^2(2\lambda-1)^2}+O(d).$$
Thus $D_1^2+D_2^2+D_3^2=2A^2d^{-4}(1+O(d))$ and
$D_1^2D_2^2D_3^2=A^4C^2d^{-8}(1+O(d))$ with
$A=6/[\lambda(2\lambda-1)^2]$, $C=3\lambda(\lambda-1)/[2m^2(2\lambda-1)^2]$. Substitution into (4.8) yields
$\mathcal S-1=-\frac{54}{8}(C/A)^2d^4(1+O(d))
=-\frac{27}{4}\left[\frac{\lambda^2(\lambda-1)}{4m^2}\right]^2d^4(1+O(d))$, which is (5.6). $\square$

### 5.3 Near-axis expansion at fixed $d$

**Proposition 7 (quartic axis vanishing at fixed $d$).** *For fixed $m>0,d>0$, as $\rho\to0^+$ on $z=0$,*
$$\boxed{\mathcal S(\rho,d)-1=-\frac{108}{(d+4m)^4}\,\rho^4+O(\rho^6).} \tag{5.7}$$

**Proof.** Let $s_0:=d+2m$ be the axis value of $s$ ($\rho=0$). From (4.5),
$$D_1(s_0)=\frac{48m(d+2m)}{d^2(d+4m)^2}=-D_2(s_0),\qquad
\left.\partial_s D_3\right|_{s_0}=\frac{96m}{d(d+4m)^3},\qquad D_3(s_0)=0 .$$
Since $\rho^2=F(s)$ and $F'(s_0)=d(d+4m)/[2(d+2m)]$, the axis displacement obeys
$s-s_0=\rho^2/F'(s_0)+O(\rho^4)$. Hence $D_3=O(\rho^2)$ while $D_1,D_2=O(1)$; from (4.8) the leading term is $-\frac{27}{4}(D_3/(D_1))^2$ evaluated to leading order:
$$\mathcal S-1=-\frac{27}{4}\left(\frac{\partial_sD_3/F'(s_0)}{D_1(s_0)}\right)^2\rho^4+O(\rho^6)
=-\frac{108}{(d+4m)^4}\rho^4+O(\rho^6),$$
which simplifies to the displayed value. Because $s$ and the $D_i$ are analytic in $\rho^2$, only even powers occur. $\square$

**Remark.** The three near-contact laws are mutually consistent: letting $k=\rho/d\to0$ in (5.6) gives $\lambda_k-1\sim k^2$ and coefficient $-\frac{27}{64m^4}\rho^4$, while the $d\to0$ limit of (5.7) is $-\frac{108}{(4m)^4}\rho^4=-\frac{27}{64m^4}\rho^4$.

## 6. Scope, limitations, and separation from archived/other work

- **What is proved.** Exact purely electric Weyl tensor components for the full two-rod family (Prop. 1); the invariant/type identity (Prop. 2); the exact axis type-D eigenvalue formula and its two-rod limits/blow-ups (Prop. 3, §3.1); for equal masses on the equatorial plane, exact pairwise eigenvalue differences, the unique type-D ring root of the quartic (4.6)–(4.7), and type I at all other equatorial radii (Prop. 4); and the near-contact speciality-invariant asymptotics (Props. 5–7 and Cor. 8).
- **Not claimed.** A classification of all degenerate Petrov points off the symmetry axis and off the equal-mass equatorial plane is not attempted; for unequal masses only the axis statement is proved. No claim is made about horizons in regular coordinates beyond the axis limits (3.9) reached from the vacuum region. No literature-priority claim is made. The strut is a distributional conical singularity; all axis statements are limits from the vacuum side.
- **Relation to archived material.** The metric, rods, $M=m_1+m_2$, $e^{\gamma_{\rm gap}}$ (1.2), and the $d\to0$ Schwarzschild limit are archived inputs (`results/gr_findings/d1_two_rod/report.md`). The Petrov/electric-Weyl analysis, quartic, ring, and speciality asymptotics are new here; no thermodynamic, multipole, horizon-intrinsic, gap-length, light-ring, charged, or initial-data result is re-proved.
- **Numerics.** The 60-digit values in `verify_output.txt` are high-precision checks of exact formulas and witnesses, not interval-arithmetic certificates; all exact identities and factorizations are checked symbolically by `verify.py`.

## 7. Reproduction

Run `python3 verify.py` in this directory. It uses only `sympy` and `mpmath`, is deterministic, and its saved output is `verify_output.txt`, ending with `ALL CHECKS PASSED`. The script re-derives the Cartan curvature components (2.6), checks the invariant identities (2.9)–(2.13), verifies the section 3 axis formulas and limits, re-derives the equal-mass factorization (4.5)–(4.7), checks the asymptotic coefficients (5.2), (5.6), (5.7), and performs 60-digit `mpmath` checks of the fixed-$\rho$, boundary-layer, near-axis, ring-root, and small-$d$ ring-scaling statements.
