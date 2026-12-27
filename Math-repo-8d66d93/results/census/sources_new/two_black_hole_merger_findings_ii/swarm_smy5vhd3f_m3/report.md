# m3 — Charged Petrov algebraic type of the equal-mass Harrison two-rod family, equatorial type-D ring and extremal limit

**Status key.** (A) archived input used; (P) proved/derived here; (C) checked by deterministic symbolic/high-precision computation; (O) limitation / not claimed.

| Item | Where | Status |
|---|---|---|
| Charged Harrison two-rod solution and parameters | archived `swarm_smy5jvgwv_m7/report.md`; §1 | (A) |
| Neutral two-rod Petrov identities, equal-mass $D_i^0$, $P_0$, $F(s)$ | archived `swarm_smy5jvgwv_m4/report.md`; §1, §4 | (A) |
| Electric Weyl tensor in static electrovacuum and Harrison-reduced $\widehat E_{ij}$ | Prop. 1–2, §2 | (P)+(C) |
| Axis type-D theorem and exact eigenvalue | Prop. 3, §3 | (P)+(C) |
| Equal-mass equatorial pairwise differences, exact factorization, unique type-D ring | Prop. 4–6, Thm. 7, §4 | (P)+(C) |
| Near-merger ring asymptotics | Cor. 8, §5 | (P)+(C) |
| Extremal Majumdar–Papapetrou joint limit and its type-D ring | Thm. 9–10, §6 | (P)+(C) |
| Scope and non-claims | §7 | (O) |
| Deterministic verification | `verify.py` → `verify_output.txt` | (C) |

## 1. Setting and archived inputs

Use $G=c=1$ and the static axisymmetric electrovacuum Weyl metric
$$ds^2=-e^{2U}dt^2+e^{-2U}\big[e^{2\gamma}(d\rho^2+dz^2)+\rho^2d\phi^2\big],
\qquad A=\Phi(\rho,z)\,dt,\qquad \rho>0. \tag{1.1}$$
Introduce the orthonormal coframe
$$\theta^0=e^Udt,\quad \theta^1=e^{-U+\gamma}d\rho,\quad
\theta^2=e^{-U+\gamma}dz,\quad \theta^3=e^{-U}\rho\,d\phi. \tag{1.2}$$

**Archived neutral seed (A).** Let $\mu_1,\mu_2>0$, $d>0$, and take rods of half-lengths $2\mu_i$:
$I_1=[-d/2-2\mu_1,-d/2]$, $I_2=[d/2,d/2+2\mu_2]$. Let $(U_0,\gamma_0)$ be the neutral two-rod Weyl solution, harmonic outside the rods and normalized by $\gamma_0\to0$ on the outer axis. Its exact equations are
$$\Delta U_0=0,\qquad
\gamma_{0,\rho}=\rho\big(U_{0,\rho}^2-U_{0,z}^2\big),\qquad
\gamma_{0,z}=2\rho\,U_{0,\rho}U_{0,z}. \tag{1.3}$$
Set $y:=e^{2U_0}$.

**Archived charged Harrison deformation (A).** With
$C=\cosh(\alpha/2)$, $S=\sinh(\alpha/2)$, $A=C^2$, $B=S^2$ (so $A-B=1$), $k=SC$ and $y=e^{2U_0}$,
$$e^{2U}=\frac{y}{(A-By)^2},\qquad
\Phi=\frac{k(1-y)}{A-By},\qquad \gamma=\gamma_0. \tag{1.4}$$
The physical horizon masses and charges are
$m_i=\mu_i\cosh\alpha$, $q_i=\mu_i\sinh\alpha=vm_i$, $v=\tanh\alpha$. For the Petrov algebra below it is convenient to use the seed half-lengths $\mu_i$ and
$$t:=\frac{B}{A}=\tanh^2\frac{\alpha}{2}=\frac{1-\sigma}{1+\sigma}\in[0,1),
\qquad \sigma:=\sqrt{1-v^2}=\operatorname{sech}\alpha=\frac{1-t}{1+t}. \tag{1.5}$$
Then
$$A=\frac{1}{1-t},\qquad B=\frac{t}{1-t},\qquad
e^{2U}=\frac{(1-t)^2y}{(1-ty)^2},\qquad
\chi:=f'(U_0)=\frac{A+By}{A-By}=\frac{1+ty}{1-ty}>0, \tag{1.6}$$
where $U=f(U_0)$. The parameter $t\in[0,1)$ labels the metric (changing $\alpha$ to $-\alpha$ reverses $\Phi$ only); $t=0$ is the neutral archived family. The equal-mass seed case is $\mu_1=\mu_2=\mu$.

**Archived neutral Petrov inputs (A).** For a purely electric tracefree Weyl tensor with orthonormal electric matrix $E=(E_{ij})$, $E_{ij}=C_{0i0j}$, define
$$\mathcal I=\frac12\operatorname{tr}E^2,\qquad
\mathcal J=-\frac16\operatorname{tr}E^3,\qquad
\mathcal S=\frac{27\mathcal J^2}{\mathcal I^3}\quad(\mathcal I\ne0), \tag{1.7}$$
and, for eigenvalues $\lambda_1,\lambda_2,\lambda_3$ ($\sum\lambda_i=0$), put
$D_1=\lambda_1-\lambda_2$, $D_2=\lambda_2-\lambda_3$, $D_3=\lambda_3-\lambda_1$. Then (archived Prop. 2 of m4)
$$\mathcal S=1-\frac{54D_1^2D_2^2D_3^2}{(D_1^2+D_2^2+D_3^2)^3}. \tag{1.8}$$
Thus $\mathcal S=1$ iff two eigenvalues of $E$ coincide (type D if nonzero); if all three are distinct the type is I; if $E=0$ the type is O. The archived equal-mass neutral equatorial differences are
$$D_1^0=\frac{48\mu s^3P_0}{(s^2-4\mu^2)H^2J^2},\qquad
D_2^0=-\frac{48d\mu(d+4\mu)s^5}{(s^2-4\mu^2)H^2J^2},\qquad
D_3^0=-D_1^0-D_2^0, \tag{1.9}$$
where, for $s>d+2\mu$,
$$H:=s^2-2d\mu-4\mu^2>0,\qquad J:=s^2+2d\mu+4\mu^2>0, \tag{1.10}$$
and
$$P_0(s,d,\mu):=-s^4+4\mu s^3+(2d^2+8d\mu)s^2
-(4d^2\mu+16d\mu^2+16\mu^3)s+4d^2\mu^2+16d\mu^3+16\mu^4. \tag{1.11}$$
The coordinate $\rho$ is determined by
$$\rho^2=F(s):=\frac{\big(s^2-2d\mu-4\mu^2\big)^2-d^2s^2}{4s^2},\qquad
F'(s)=\frac{HJ}{2s^3}>0, \tag{1.12}$$
and $s>d+2\mu$ is equivalent to $\rho>0$; at $\rho=0$, $s=d+2\mu$.

## 2. Electric Weyl tensor and Harrison reduction

Because (1.1) is static, the magnetic part of the Weyl tensor vanishes in the frame (1.2): $H_{ij}=0$. Let
$F_{0i}:=F_{ab}e_0{}^a e_i{}^b$. From $F=d\Phi\wedge dt$ one finds
$$F_{01}=-e^{-\gamma}\Phi_\rho,\qquad F_{02}=-e^{-\gamma}\Phi_z,\qquad F_{03}=0. \tag{2.1}$$

**Proposition 1 (electric Weyl tensor in electrovacuum).** *In the orthonormal frame (1.2), for the Einstein–Maxwell equations of the archived charged family,*
$$E_{ij}=C_{0i0j}=R_{0i0j}-F_{0i}F_{0j},\qquad E_{13}=E_{23}=0,\qquad
\operatorname{tr}E=e^{2U-2\gamma}\Delta U_{\rm charged}-e^{-2\gamma}|\nabla\Phi|^2=0. \tag{2.2}$$
*In particular $E_{ij}$ is symmetric, purely electric and tracefree.*

*Proof.* Staticity gives $C_{0ijk}=0$. For a static metric in orthonormal frame, the Einstein–Maxwell Ricci components are
$R_{00}=|F|^2$, $R_{ij}=-2F_{0i}F_{0j}+\delta_{ij}|F|^2$ with $|F|^2:=\sum_{k=1}^3F_{0k}^2$, and $R=0$. The Weyl formula gives
$$C_{0i0j}=R_{0i0j}+\frac12R_{ij}-\frac12\delta_{ij}R_{00}
=R_{0i0j}-F_{0i}F_{0j}.$$
The same Cartan computation as in archived m4 gives
$R_{0i0j}=e^{2U-2\gamma}X_{ij}$, with
$$\begin{aligned}
X_{11}&=2U_\rho^2-U_\rho\gamma_\rho+U_{\rho\rho}-U_z^2+U_z\gamma_z,&
X_{12}&=3U_\rho U_z-U_\rho\gamma_z-U_z\gamma_\rho+U_{\rho z},\\
X_{22}&=-U_\rho^2+U_\rho\gamma_\rho+2U_z^2-U_z\gamma_z+U_{zz},&
X_{33}&=\frac{U_\rho}{\rho}-U_\rho^2-U_z^2,
\end{aligned} \tag{2.3}$$
and $X_{13}=X_{23}=0$. The trace is already enforced by (2.2). $\square$

Now write the seed derivatives as
$$p:=U_{0,\rho},\quad q:=U_{0,z},\quad a:=U_{0,\rho\rho},\quad
b:=U_{0,\rho z},\quad c:=U_{0,zz}. \tag{2.4}$$
Since $U=f(U_0)$ and $\gamma=\gamma_0$, set $\chi=f'(U_0)$ as in (1.6). Direct chain-rule substitution into (2.3) and use of (1.3) gives the following exact reduction.

**Proposition 2 (Harrison-reduced electric Weyl components).** *For the charged family (1.4), define $\widehat E_{ij}$ by $E_{ij}=e^{2U-2\gamma}\widehat E_{ij}$. Then, with $p,q,a,b,c$ the seed derivatives (2.4),*
$$\boxed{\begin{aligned}
\widehat E_{11}&=\chi a+2\chi^2p^2-\chi^2q^2-\chi\rho p^3+3\chi\rho pq^2,\\
\widehat E_{12}&=\chi b+3\chi^2pq-3\chi\rho p^2q+\chi\rho q^3,\\
\widehat E_{22}&=\chi c-\chi^2p^2+2\chi^2q^2+\chi\rho p^3-3\chi\rho pq^2,\\
\widehat E_{33}&=\chi\frac{p}{\rho}-\chi^2(p^2+q^2),
\end{aligned}} \tag{2.5}$$
*and $\widehat E_{13}=\widehat E_{23}=0$.*
*At $\chi=1$ formulas (2.5) reduce identically to archived m4 (2.5).*

*Proof.* Let $f_2:=f''(U_0)$. Then
$U_\rho=\chi p$, $U_z=\chi q$, $U_{\rho\rho}=f_2p^2+\chi a$, $U_{\rho z}=f_2pq+\chi b$, $U_{zz}=f_2q^2+\chi c$. From (1.6) one has the archived identity $f_2=e^{-2U}g'(U_0)^2$, while from (2.1) and $\Phi=\Phi(U_0)$,
$F_{0i}F_{0j}=e^{-2\gamma}g'(U_0)^2U_{0,i}U_{0,j}$. Factoring $e^{2U-2\gamma}$ therefore subtracts exactly $f_2p^2$, $f_2pq$ and $f_2q^2$ from $X_{11},X_{12},X_{22}$; the $f_2$ terms cancel identically. Substituting $\gamma_\rho=\rho(p^2-q^2)$, $\gamma_z=2\rho pq$ gives (2.5). The trace is $\chi(a+c+p/\rho)=0$ by seed harmonicity. $\square$

**Corollary (invariants).** *The identities (1.7)–(1.8) remain valid for the charged family because $E$ is purely electric and tracefree. In particular, on any diagonal locus, $\mathcal S$ is determined by the three pairwise differences of its spatial eigenvalues.*

## 3. Symmetry axis: exact type D

On the axis $\rho=0$, reached from the vacuum side, axial symmetry gives $p=0$, $b=0$, $p/\rho\to a$; seed harmonicity gives $c=-2a$ (while $q=U_{0,z}$ need not vanish).

**Proposition 3 (axis theorem).** *At every axis point of the charged Harrison two-rod spacetime,*
$$\widehat E=\operatorname{diag}(\widehat\lambda,-2\widehat\lambda,\widehat\lambda),
\qquad
\widehat\lambda=\chi a-\chi^2q^2
=-\frac{\chi}{2}U_{0,zz}-\chi^2(U_{0,z})^2. \tag{3.1}$$
*Hence in the physical orthonormal frame*
$$E=\operatorname{diag}(\lambda,-2\lambda,\lambda),\qquad
\lambda:=e^{2U-2\gamma}\left(\chi a-\chi^2q^2\right). \tag{3.2}$$
*Whenever $\lambda\ne0$ the charged Weyl tensor is Petrov type D ($\mathcal S=1$), with repeated principal null directions proportional to $e_0\pm e_2$ in the frame (1.2). If $\lambda=0$ then $E=0$ at that axis point and the algebraic type is O. No other algebraic type occurs on the axis for arbitrary masses $\mu_1,\mu_2$.*

*Proof.* Put $p=0,b=0,p/\rho\to a,c=-2a$ in (2.5). This yields
$\widehat E_{11}=\widehat E_{33}=\chi a-\chi^2q^2$ and
$\widehat E_{22}=-2\chi a+2\chi^2q^2$; $\widehat E_{12}=0$. Since $a=-U_{0,zz}/2$, (3.1)–(3.2) follow. The type classification is the purely electric criterion of (1.7)–(1.8); the null directions correspond to the unique spatial eigenvector $e_2$. $\square$

At $\chi=1$ (neutral case), (3.2) reduces to archived m4 (3.2).

## 4. Equal-mass equatorial plane: exact differences and unique type-D ring

Now take $\mu_1=\mu_2=\mu>0$, and work on $z=0$, $\rho>0$, with $s=s(\rho,d,\mu)>d+2\mu$ as in (1.10)–(1.12). Symmetry under $z\mapsto-z$ gives $q=U_{0,z}=0$ and $b=U_{0,\rho z}=0$, hence $E_{12}=0$ by (2.5). Moreover
$$y=e^{2U_0}=\left(\frac{s-2\mu}{s+2\mu}\right)^2,\qquad
p^2=\frac{64\mu^2s^4\big(H^2-d^2s^2\big)}{(s^2-4\mu^2)^2H^2J^2}. \tag{4.1}$$
Put $D_i:=\widehat E_{ii}-\widehat E_{jj}$ cyclically (i.e. $D_1=\widehat E_{11}-\widehat E_{22}$, $D_2=\widehat E_{22}-\widehat E_{33}$, $D_3=\widehat E_{33}-\widehat E_{11}$).

Define the positive factors (for $s>d+2\mu$, $0\le t<1$)
$$\begin{aligned}
\mathcal N&:=(1+t)(s^2+4\mu^2)+4\mu s(1-t)>0,\\
\mathcal M&:=(1-t)(s^2+4\mu^2)+4\mu s(1+t)>0,
\end{aligned} \tag{4.2}$$
and
$$\begin{aligned}
K(s,d,\mu)&:=s^4+4\mu s^3-(2d^2+8d\mu)s^2
-(4d^2\mu+16d\mu^2+16\mu^3)s\\
&\qquad -(4d^2\mu^2+16d\mu^3+16\mu^4),
\end{aligned} \tag{4.3}$$
$$P(s,d,\mu,t):=(s+2\mu)^2P_0(s,d,\mu)+t\,(s-2\mu)^2K(s,d,\mu). \tag{4.4}$$

**Proposition 4 (exact charged equatorial differences).** *On the equal-mass equatorial plane $z=0$, $\rho>0$, with $s>d+2\mu$ and $0\le t<1$,*
$$\boxed{\begin{aligned}
D_1&=\frac{48\mu s^3\mathcal N\,P}{H^2J^2(s^2-4\mu^2)\mathcal M^2},\\
D_2&=-\frac{48d\mu(d+4\mu)s^5\mathcal N}{H^2J^2(s^2-4\mu^2)\mathcal M}<0,\\
D_3&=\frac{48\mu s^3(s^2-4\mu^2)\big(s^2-(d+2\mu)^2\big)(1-t)\mathcal N}{H^2J^2\mathcal M^2}>0.
\end{aligned}} \tag{4.5}$$
*Furthermore,*
$$P(s,d,\mu,1)=8d\mu(d+4\mu)s^3>0, \tag{4.6}$$
*and at $t=0$ the formulas reduce to archived neutral (1.9).*

*Proof.* From (2.5) at $q=b=0$, writing the neutral differences (1.9) as $D_i^0$,
$$D_1=\chi\big(D_1^0+3(\chi-1)p^2\big),\qquad
D_2=\chi D_2^0,\qquad D_3=-D_1-D_2.$$
Using (1.6), (4.1) and $\chi-1=2ty/(1-ty)$, elementary rational reduction gives (4.5); the identity (4.6) is direct expansion of (4.4). The signs follow from $s>d+2\mu>2\mu$, $0\le t<1$ and $\mathcal N,\mathcal M,H,J>0$. $\square$

**Proposition 5 (unique root of $D_1$).** *Fix $d,\mu>0$ and $0\le t<1$. On $s>d+2\mu$, the factor $D_1$ vanishes at exactly one point $s=s_*(d,\mu,t)>d+2\mu$. Explicitly:*
- *$K(s,d,\mu)$ has exactly one zero $s_K>d+2\mu$, and $K<0$ on $(d+2\mu,s_K)$, $K>0$ on $(s_K,\infty)$;*
- *defining*
$$\mathcal T(s):=-\frac{(s+2\mu)^2P_0(s)}{(s-2\mu)^2K(s)},\qquad s>d+2\mu,\ s\ne s_K, \tag{4.7}$$
*one has*
$$\mathcal T'(s)=
\frac{8d\mu s^2(d+4\mu)(s+2\mu)\,Q(s,d,\mu)}
{(s-2\mu)^3K(s)^2}, \tag{4.8}$$
*where*
$$Q:=3s^4-2d(d+4\mu)s^2-12\mu^2(d+2\mu)^2>0\quad\text{for }s>d+2\mu; \tag{4.9}$$
- *$\mathcal T>1$ on $(d+2\mu,s_K)$, $\mathcal T$ increases strictly from $-\infty$ to $1$ on $(s_K,\infty)$, and $\mathcal T(s)\to1$ as $s\to\infty$.*

*Consequently $P=0\iff\mathcal T=t$ has exactly one solution for $0\le t<1$, and none for $t=1$; before the root $P>0$ and after it $P<0$.*

*Proof.* For $K$, compute
$$K(d+2\mu,d,\mu)=-d(d+2\mu)^2(d+4\mu)<0,\qquad
\frac14K_s(d+2\mu)=2\mu(d+2\mu)(d+4\mu)>0, \tag{4.10}$$
and
$$\frac14K_s=s^3+3\mu s^2-d(d+4\mu)s-\mu(d+2\mu)^2.$$
Its derivative is $(K_s/4)_s=3s^2+6\mu s-d(d+4\mu)$, whose value at $s=d+2\mu$ is $2d^2+14d\mu+24\mu^2>0$, and $(K_s/4)_{ss}=6(s+\mu)>0$. Thus $K_s>0$ on the whole domain, while $K(d+2\mu)<0$ and $K\to+\infty$; this proves the first assertion.

For (4.8), differentiate (4.7); the numerator factors as
$8d\mu s^2(d+4\mu)(s+2\mu)Q$. For $Q$, one has
$Q(d+2\mu)=d(d+4\mu)(d+2\mu)^2>0$ and
$Q'(s)=4s\,[3s^2-d(d+4\mu)]$, with $3s^2-d(d+4\mu)>0$ throughout $s>d+2\mu$; hence $Q>0$. Since $s-2\mu>0$, this proves $\mathcal T'>0$ on each side of $s_K$. At the boundary,
$\mathcal T(d+2\mu)=(d+4\mu)^2/d^2>1$, so $\mathcal T>1$ up to $s_K$ (where it tends to $+\infty$ from the left). On $(s_K,\infty)$, $K>0$ and $(s-2\mu)^2K$ rises from $0^+$, so the negative quotient starts at $-\infty$ (since $P_0>0$ there) and increases to $\lim_{s\to\infty}\mathcal T=1$. Finally $P=(s-2\mu)^2K\,(t-\mathcal T)$; the sign of $K$ and the unique crossing of $\mathcal T=t$ give the stated signs of $P$. $\square$

**Theorem 6 (equatorial Petrov classification).** *Let $\mu_1=\mu_2=\mu>0$, $d>0$ and $0\le t<1$. On the equatorial plane $z=0$:*
1. *There is exactly one ring radius $\rho_*=\rho_*(d,\mu,t)>0$ (with $s=s_*(d,\mu,t)$) at which $\mathcal T=t$, equivalently $D_1=0$.*
2. *At $\rho=\rho_*$, $D_1=0$ while $D_2<0,D_3>0$; hence $E$ has a nonzero double spatial eigenvalue and the charged Weyl tensor is Petrov type D ($\mathcal S=1$).*
3. *For every $\rho>0$ with $\rho\ne\rho_*$, all three $D_i$ are nonzero (because $D_2<0<D_3$ and $D_1\ne0$), so the type is Petrov I and $\mathcal S<1$.*
4. *In the axis limit $\rho\to0^+$ ($s\to d+2\mu$), $D_3\to0$ and $D_1=-D_2>0$, so the limit is type D, in agreement with Proposition 3.*
5. *At a type-D equatorial point ($D_1=0$, repeated spatial eigenvalues along $e_1,e_2$), the repeated principal null directions are proportional to $e_0\pm e_3$; off the ring there are no type-D or conformally flat equatorial points.*

*Proof.* By archived (1.12), $s\mapsto\rho$ is strictly increasing from $0$ to $\infty$ for $s\in(d+2\mu,\infty)$; hence Proposition 5 gives the unique ring. The signs and type criteria follow from (4.5), (1.8) and the purely electric classification. The null directions correspond to the unique spatial eigenvector $e_3$ of $E$ at $D_1=0$. $\square$

**Remark (merged limit).** At $d=0$ the factor $d$ in $D_2$ vanishes identically on the equatorial plane; the solution is the single Reissner–Nordström black hole and is type D everywhere, as required. The non-uniformity of the $d\to0$ limit is the source of the distinct scaling below.

## 5. Near-merger asymptotic of the type-D ring

**Corollary 8 (near-contact ring position).** *Fix $\mu>0$ and $t\in[0,1)$, and let $d\to0^+$. Put $x_*:=s_*(d,\mu,t)-d-2\mu$. Then*
$$\boxed{\ x_*(d,\mu,t)=\left(\frac{4\mu^2d}{1-t}\right)^{1/3}+O(d^{2/3}),\qquad
\rho_*(d,\mu,t)=\left(\frac{4\mu^2d}{1-t}\right)^{1/3}+O(d^{2/3}).\ } \tag{5.1}$$
*In terms of the equal physical horizon mass $m$ and charge parameter $\sigma=\operatorname{sech}\alpha$ (so $\mu=\sigma m$, $1-t=2\sigma/(1+\sigma)$),*
$$\boxed{\ \rho_*(d,m,\sigma)=\big(2\sigma(1+\sigma)m^2d\big)^{1/3}+O(d^{2/3})\quad(d\to0,\ \sigma>0\ \text{fixed}).\ } \tag{5.2}$$
*At $\sigma=1$ (neutral) this is the archived m4 scaling $(4m^2d)^{1/3}$.*

*Proof.* Substitute $s=d+2\mu+x$ into (4.4). For $x=O(d^{1/3})$, direct expansion gives
$$P(d+2\mu+x,d,\mu,t)=256\mu^5d-64\mu^3(1-t)x^3+O(d^{4/3}). \tag{5.3}$$
Indeed the constant term is $d[\text{leading }256\mu^5]$, and the cubic term at $d=0$ is $64\mu^3(t-1)x^3$; the linear coefficient is $O(d)$, and the quartic term is $O(x^4)=O(d^{4/3})$. Put $x=d^{1/3}y$; the leading equation is
$256\mu^5-64\mu^3(1-t)y^3=0$, with nonzero derivative in $y$ at $y_0=(4\mu^2/(1-t))^{1/3}$. Hence $y=y_0+O(d^{1/3})$ and $x=d^{1/3}y$ gives the first formula. From the archived relation (1.12), at $s=2\mu+d+x$ with $x=O(d^{1/3})$ one has
$\rho^2=F(s)=x^2(1+O(d^{1/3}))$, so $\rho=x+O(x^2+d)=x+O(d^{2/3})$, proving the second. The physical conversion follows from $\mu=\sigma m$ and $1-t=2\sigma/(1+\sigma)$. $\square$

## 6. Extremal Majumdar–Papapetrou limit

Now fix equal physical masses $m>0$ and separation $d>0$, and take the archived extremal limit $\alpha\to\infty$, $\sigma=\operatorname{sech}\alpha\to0^+$, so $\mu=\sigma m\to0$ and $t=(1-\sigma)/(1+\sigma)\to1$. In this joint limit the metric and potential converge on compact sets away from the two points $z=\pm d/2$ to the two-center Majumdar–Papapetrou solution
$$ds^2=-H_{\rm MP}^{-2}dt^2+H_{\rm MP}^2(d\rho^2+dz^2+\rho^2d\phi^2),\qquad
H_{\rm MP}=1+\frac{m}{R_1}+\frac{m}{R_2}. \tag{6.1}$$
(The convergence is archived m7 Theorem 4.)

Let $\rho>0$ be fixed on the equatorial plane and put
$$R:=\sqrt{\rho^2+\frac{d^2}{4}}> \frac d2,\qquad s_0:=2R. \tag{6.2}$$
As $\mu\to0$, the seed variable $s=s(\rho,d,\mu)$ tends to $s_0$. Write $\widehat E$ for the scaled tensor in Proposition 2 and $D_i=\widehat E_{ii}-\widehat E_{jj}$. (The physical differences are $e^{2U-2\gamma}D_i$, with a positive common factor tending to $H_{\rm MP}^{-2}$; signs and zeros are unchanged.)

**Theorem 9 (equatorial Petrov type in the MP limit).** *In the joint extremal limit $\sigma\to0^+$ at fixed $m,d>0$ and fixed $\rho\ge0$ on $z=0$,*
$$\boxed{\begin{aligned}
D_1^{\rm MP}&=-\frac{48m\big(s_0^3-2d^2s_0-4d^2m\big)}{s_0^4(s_0+4m)^2},\\
D_2^{\rm MP}&=-\frac{48d^2m}{s_0^4(s_0+4m)}<0,\\
D_3^{\rm MP}&=\frac{48m(s_0^2-d^2)}{s_0^3(s_0+4m)^2}\ge0.
\end{aligned}} \tag{6.3}$$
*Moreover $D_1^{\rm MP}+D_2^{\rm MP}+D_3^{\rm MP}=0$. For $\rho>0$ one has $s_0>d$, hence $D_3^{\rm MP}>0$, and the type-D condition $D_1^{\rm MP}=0$ is equivalent to*
$$\boxed{\ 2R^3-d^2R-d^2m=0.\ } \tag{6.4}$$
*The polynomial $R\mapsto 2R^3-d^2R-d^2m$ is strictly increasing for $R>d/2$ (its derivative is $6R^2-d^2>d^2/2>0$), is negative at $R=d/2$ — its value there is $-d^2(m+d/4)$ — and tends to $+\infty$. Hence it has a unique root $R_*=R_*(d,m)>d/2$. Defining*
$$\rho_*^{\rm MP}:=\sqrt{R_*^2-\frac{d^2}{4}}>0, \tag{6.5}$$
*the equal-mass MP equatorial plane has:*
1. *type D at the unique ring $\rho=\rho_*^{\rm MP}$ ($\mathcal S=1$);*
2. *type I at every other $\rho>0$ ($D_1^{\rm MP}\ne0$, $D_2^{\rm MP}<0<D_3^{\rm MP}$, so $\mathcal S<1$);*
3. *type D in the axis limit $\rho\to0$ (here $s_0=d$, $D_3^{\rm MP}=0$, $D_1^{\rm MP}=-D_2^{\rm MP}>0$).*

*Proof.* Using $\mu=\sigma m$, $t=(1-\sigma)/(1+\sigma)$ and (4.5), or equivalently setting $\varepsilon=1-t$, $\mu=m\varepsilon/(2-\varepsilon)$ and letting $\varepsilon\to0^+$ in (4.5) with $s$ fixed, yields (6.3) by direct cancellation of the vanishing factors. Then $s_0^2-d^2=4\rho^2$ proves $D_3^{\rm MP}>0$ for $\rho>0$; the signs and unique root of the cubic are immediate. Since $D_1^{\rm MP}=0\iff s_0^3-2d^2s_0-4d^2m=0$ and $s_0=2R$, (6.4) follows. $\square$

**Corollary 10 (MP near-contact ring).** *For fixed $m>0$ and $d\to0^+$ in the MP solution,*
$$R_*(d,m)=\left(\frac{m d^2}{2}\right)^{1/3}+O(d^{4/3}),\qquad
\rho_*^{\rm MP}(d,m)=\left(\frac{m d^2}{2}\right)^{1/3}+O(d^{4/3}). \tag{6.6}$$
*Proof.* Set $R=(m d^2/2)^{1/3}u$ in (6.4). Then
$2R^3=d^2m\,u^3$, $d^2R=O(d^{8/3})$ while $d^2m=O(d^2)$, so $u^3=1+O(d^{2/3})$, hence $u=1+O(d^{2/3})$ and $R=R_0+O(d^{4/3})$. In (6.5), $\rho^2=R^2-d^2/4=R^2[1-O(d^{2/3})]$ since $d^2/R^2=O(d^{2/3})$, one has $\rho=R(1+O(d^{2/3}))=R+O(d^2/R)=R+O(d^{4/3})$. $\square$

**Remark (why the extremal limit is a joint limit).** For finite seed half-length $\mu$ and formal $t\to1$ (i.e. $|\alpha|\to\infty$ with $\mu$ fixed, so the physical mass $\mu\cosh\alpha\to\infty$), the algebraic factor $(1-t)$ in $D_3$ tends to zero, but $e^{2U}\to0$ pointwise at finite $\rho$; this parameter boundary is degenerate and is not the fixed-physical-mass Majumdar–Papapetrou solution. The latter is the joint limit $\mu=\sigma m\to0$, $t=(1-\sigma)/(1+\sigma)\to1$ used in (6.3), where the ratio $D_3/D_2$ remains finite and nonzero generically.

## 7. Scope, limitations, and separation from archived work

- **What is proved.** The exact purely electric Weyl tensor (2.5) for the full charged Harrison two-rod family in seed variables; the exact axis type-D theorem (3.1)–(3.2) for arbitrary masses; for equal masses on the equatorial plane the exact factorizations (4.5), the unique-root proof of Proposition 5 and the global type classification of Theorem 6; the near-merger ring scaling (5.1)–(5.2); and the exact MP joint-limit differences (6.3), unique type-D ring (6.4)–(6.5), and near-contact scaling (6.6).
- **Restricted family.** The charged solution is the common-charge-ratio Harrison deformation $q_i/m_i=v$ of archived m7; no claim is made about charged Weyl solutions with independent charges or arbitrary Ernst potentials.
- **Petrov scope.** Away from the symmetry axis, the classification is proved only on the equal-mass equatorial plane. Off-equator degenerate loci for unequal masses (or off the equal-mass equatorial plane) are not classified here. The strut is a distributional conical singularity; all axis statements are limits from the vacuum region.
- **Extremal limit.** The MP statements concern the joint limit at fixed physical masses and separation (m7 Theorem 4); they do not assert uniformity up to the point horizons $\rho=0,z=\pm d/2$.
- **Relation to archived material.** The metric, Harrison solution, parameter relations and field equations are archived m7 inputs; the neutral electric-Weyl structure, invariant identity (1.7)–(1.8), equal-mass neutral $D_i^0$ and coordinate relation $F(s)$ are archived m4 inputs. The charged Weyl reduction, axis charged eigenvalue, charged equal-mass factorizations, unique-root theorem, near-merger scaling and MP ring cubic are new here. No thermodynamic, multipole, horizon-intrinsic, light-ring, Misner, or dynamical claim is made.
- **Numerics.** The 80-digit computations in `verify_output.txt` are deterministic high-precision checks of exact formulas and root locations, not interval-arithmetic certificates; all exact algebraic identities and factorizations are checked symbolically by `verify.py`.

## 8. Reproduction

Run `python3 verify.py` in this directory. It uses only `sympy` and `mpmath`, has no network dependence, and its saved output is `verify_output.txt`, ending with `ALL CHECKS PASSED`. It re-derives the Cartan components $R_{0i0j}$, checks the Harrison reduction (2.5), the axis limit (3.1), the charged factorizations (4.5), the unique-root identities (4.6)–(4.10), the near-merger leading balance (5.3), the MP limits (6.3)–(6.5), and performs 80-digit checks of signs, root uniqueness, $\mathcal S=1$, near-merger cube-root scaling and MP ring witnesses.
