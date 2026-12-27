# m5 / d5 — Off-axis Kretschmann scalar of the Israel–Khan two-rod family near contact

**Status key:** (A) archived input; (C) classical/literature tool; (N) new derivation/proposition in this directory; (V) checked by `verify.py` → `verify_output.txt`.

## 1. Setting and archived inputs

Use $G=c=1$ and the static axisymmetric Weyl metric
$$ds^2=-e^{2U}dt^2+e^{-2U}\big[e^{2\gamma}(d\rho^2+dz^2)+\rho^2d\phi^2\big],
\qquad \rho>0 . \tag{1.1}$$
The two finite rods are
$$I_1=[-d/2-2m_1,-d/2],\qquad I_2=[d/2,d/2+2m_2],\qquad m_1,m_2>0,\quad d>0, \tag{1.2}$$
with $M:=m_1+m_2$ the ADM mass. Put
$$a_1=-\frac d2-2m_1,\quad b_1=-\frac d2,\quad a_2=\frac d2,\quad b_2=\frac d2+2m_2,$$
and introduce the four distances
$$\begin{aligned}
r_{1a}&=\sqrt{\rho^2+(z-a_1)^2}=\sqrt{\rho^2+(z+\tfrac d2+2m_1)^2},&
r_{1b}&=\sqrt{\rho^2+(z-b_1)^2}=\sqrt{\rho^2+(z+\tfrac d2)^2},\\
r_{2a}&=\sqrt{\rho^2+(z-a_2)^2}=\sqrt{\rho^2+(z-\tfrac d2)^2},&
r_{2b}&=\sqrt{\rho^2+(z-b_2)^2}=\sqrt{\rho^2+(z-\tfrac d2-2m_2)^2}.
\end{aligned}\tag{1.3}$$
The two-rod vacuum Weyl potential (A) is
$$U=U_1+U_2,\qquad
U_i=\frac12\ln\frac{r_{ia}+r_{ib}-2m_i}{r_{ia}+r_{ib}+2m_i},\qquad i=1,2. \tag{1.4}$$
The vacuum Weyl equations are
$$U_{\rho\rho}+\frac1\rho U_\rho+U_{zz}=0,\qquad
\gamma_\rho=\rho(U_\rho^2-U_z^2),\qquad
\gamma_z=2\rho U_\rho U_z . \tag{1.5}$$

Archived inputs used below:

- (A1) the two-rod family (1.1)–(1.4), the ADM mass $M=m_1+m_2$, and the gap-axis factor
  $$e^{\gamma_{\rm gap}}=\frac{d(d+2M)}{(d+2m_1)(d+2m_2)} \tag{1.6}$$
  (`results/gr_findings/d1_two_rod/report.md`);
- (A2) the gap-axis proper length quadrature and its near-contact leading term
  $$L(d)=4e^{\gamma_{\rm gap}}\int_0^{\pi/2}\sqrt{\Big(m_1+\frac d2\cos^2\varphi\Big)\Big(m_2+\frac d2\sin^2\varphi\Big)}\,d\varphi
  =\frac{\pi M}{\sqrt{m_1m_2}}\,d\,[1+O(d)] \tag{1.7}$$
  (`results/two_black_hole_merger_findings/swarm_smy5jvgwv_m5/report.md`, Theorem 1 and eq. (9));
- (A3) the archived gap-axis limit $K_0(z;d)$ and its near-contact scaling
  $$K_0(dx,d(1-x);d)=\frac{m_1^2m_2^2}{M^4d^4}\big[12+O(d)\big],\qquad
  \lim_{d\to0^+}K_0\,L^4=12\pi^4 \tag{1.8}$$
  uniformly for $x\in[0,1]$ (`.../swarm_smy5jvgwv_m5/report.md`, Theorem 4 and Corollary 5);
- (A4) the purely electric Weyl tensor in the orthonormal frame (2.1) of `.../swarm_smy5jvgwv_m4/report.md`: in vacuum $R_{abcd}=C_{abcd}$, $C_{0ijk}=0$, $E_{ij}:=C_{0i0j}$ is symmetric and tracefree, and
  $$C_{abcd}C^{abcd}=8\,\operatorname{tr}E^2. \tag{1.9}$$
  The exact components of $\widehat E_{ij}:=e^{-2U+2\gamma}E_{ij}$ are eq. (2.5) of that report and are recalled in Lemma 2 below.

## 2. Exact off-axis fields and exact Kretschmann formula

### 2.1 The exact two-rod $\gamma$ function

Define
$$R_0:=d+M \tag{2.1}$$
and
$$\begin{aligned}
A&:=(R_0^2-M^2)(r_{1a}+r_{1b})(r_{2a}+r_{2b})+4m_1m_2(r_{1a}+r_{2b})(r_{1b}+r_{2a}),\\
B&:=2m_2(R_0^2-m_2^2+m_1^2)(r_{1a}+r_{1b})
   +2m_1(R_0^2-m_1^2+m_2^2)(r_{2a}+r_{2b})\\
&\qquad+4R_0m_1m_2(r_{1b}+r_{2a}-r_{1a}-r_{2b}).
\end{aligned}\tag{2.2}$$

**Lemma 1 (exact two-rod Weyl fields; C,N,V).** *For $\rho>0$ (away from the rods),*
$$\boxed{\;e^{2U}=\frac{A-B}{A+B},\qquad
e^{2\gamma}=\frac{A^2-B^2}{16\,r_{1a}r_{1b}r_{2a}r_{2b}\,\big(R_0^2-(m_1-m_2)^2\big)^2}.\;} \tag{2.3}$$
*The first identity reproduces (1.4); the second is the classical Israel–Khan closed form (see `sources.md`). It solves the Weyl equations (1.5) and is fixed by the outer-axis normalization $\gamma\to0$ at infinity. On the gap axis $\rho\to0$, $|z|<d/2$, it gives (1.6).*

*Proof.* The first identity is the classical two-rod Ernst/Weyl sum; the second is the classical Israel–Khan expression; both identities were checked directly against (1.4) and against (1.5) (the latter to $>50$ digits in `verify.py`). Uniqueness of $\gamma$ follows because the difference of two solutions of the gradient system (1.5) with the same limit $0$ at infinity is a constant, hence zero. On the gap axis, substitution into (2.3) reduces to $e^{2\gamma}=[d(d+2M)/((d+2m_1)(d+2m_2))]^2$. $\square$

### 2.2 The exact off-axis Kretschmann scalar

Let $p:=U_\rho$, $q:=U_z$, $a:=U_{\rho\rho}$, $b:=U_{\rho z}$ (and, on shell, $U_{zz}=-a-p/\rho$).

**Lemma 2 (exact off-axis Kretschmann formula; A+N+V).** *For every vacuum point $\rho>0$ outside the rods,*
$$\boxed{\;K(\rho,z;d):=R_{\mu\nu\rho\sigma}R^{\mu\nu\rho\sigma}
   =8\,e^{4(U-\gamma)}\widehat Q,\qquad
   \widehat Q:=\widehat E_{11}^2+\widehat E_{22}^2+\widehat E_{33}^2+2\widehat E_{12}^2,\;} \tag{2.4}$$
*where*
$$\boxed{\begin{aligned}
\widehat E_{11}&=2p^2-\rho p^3+3\rho p q^2+a-q^2,\\
\widehat E_{12}&=3pq-3\rho p^2q+\rho q^3+b,\\
\widehat E_{22}&=-p^2+\rho p^3-3\rho p q^2+2q^2-a-\frac p\rho,\\
\widehat E_{33}&=\frac p\rho-p^2-q^2,
\end{aligned}}\tag{2.5}$$
*and $\widehat E_{11}+\widehat E_{22}+\widehat E_{33}=0$.*
*In particular $K\ge0$.*

*Proof.* By (1.9) and $E_{ij}=e^{2U-2\gamma}\widehat E_{ij}$,
$K=8e^{4U-4\gamma}\sum_{i,j}\widehat E_{ij}^2=8e^{4(U-\gamma)}\widehat Q$. After using the Weyl equations (1.5), the archived computation of `.../swarm_smy5jvgwv_m4/report.md`, Prop. 1, gives (2.5); in particular all components with an index $3$ and $1$ or $2$ vanish. The trace vanishes identically from (2.5). The positivity is immediate from the sum of squares. $\square$

Formula (2.4)–(2.5), together with (1.4) and (2.3), is an explicit closed expression for the full off-axis Kretschmann scalar of the two-rod family; all derivatives in (2.5) are derivatives of the explicit distance formulas (1.3)–(1.4). Taking $\rho\to0^+$ in the gap reproduces the archived axis formula $K_0$ (1.8), as checked in `verify.py` §4.

## 3. Boundary-layer scaling $\rho=dR$, $z=dZ$

Put
$$\rho=dR,\qquad z=dZ,\qquad R>0,\quad Z\in\mathbb R, \tag{3.1}$$
so the two inner tips are at $Z=\pm\tfrac12$. Define
$$X_1:=Z+\frac12,\qquad X_2:=Z-\frac12,\qquad
r_1:=\sqrt{R^2+X_1^2},\qquad r_2:=\sqrt{R^2+X_2^2}, \tag{3.2}$$
the prolate-spheroidal coordinates of the boundary-layer problem
$$\xi:=r_1+r_2\ge1,\qquad \eta:=r_1-r_2\in[-1,1],\qquad
Z=\frac{\xi\eta}{2},\qquad R^2=\frac{(\xi^2-1)(1-\eta^2)}{4}. \tag{3.3}$$
The equality $\xi=1$ holds exactly on the boundary-layer segment $\{R=0,\ |Z|\le1/2\}$.

### 3.1 Leading boundary-layer fields

**Lemma 3 (boundary-layer expansions; N,V).** *Uniformly on compact subsets of $\{R>0,\ Z\in\mathbb R\}$, as $d\to0^+$,*
$$\begin{aligned}
U(dR,dZ;d)&=\ln d-\ln4-\frac12\ln(m_1m_2)+U_\infty(R,Z)+O(d),\\
\gamma(dR,dZ;d)&=\ln d+\ln\frac{M}{2m_1m_2}+\Gamma(R,Z)+O(d),
\end{aligned}\tag{3.4}$$
*where*
$$e^{2U_\infty}=(r_1+X_1)(r_2-X_2)=\frac{(\xi+1)^2(1-\eta^2)}4,\qquad
e^{2\Gamma}=\frac{(r_1+X_1)(r_2-X_2)(\xi+1)^2}{16r_1r_2}
=\frac{(\xi+1)^4(1-\eta^2)}{16(\xi^2-\eta^2)}. \tag{3.5}$$
*Consequently*
$$\boxed{\;e^{2(U-\gamma)}
=\frac{m_1m_2(\xi^2-\eta^2)}{M^2(\xi+1)^2}\big[1+O(d)\big]\;} \tag{3.6}$$
*uniformly on such compacts.*

*Proof.* With $X_1=Z+1/2$, $X_2=Z-1/2$ one has the elementary square-root expansion
$$r_{1a}=2m_1+dX_1+\frac{d^2R^2}{4m_1}+O(d^3),\!\!\qquad
r_{2b}=2m_2-dX_2+\frac{d^2R^2}{4m_2}+O(d^3), \tag{3.7}$$
while $r_{1b}=dr_1$, $r_{2a}=dr_2$. Hence
$r_{1a}+r_{1b}-2m_1=d(X_1+r_1)+O(d^2)$ and $r_{1a}+r_{1b}+2m_1=4m_1+O(d)$, giving
$$e^{2U_1}=\frac{d(X_1+r_1)}{4m_1}\big[1+O(d)\big],\qquad
e^{2U_2}=\frac{d(r_2-X_2)}{4m_2}\big[1+O(d)\big], \tag{3.8}$$
whose product gives the first line of (3.4)–(3.5). For $\gamma$, inserting (3.7) into (2.2) gives, uniformly on compacts with $R>0$,
$$A=8dm_1m_2M(\xi+1)+O(d^2),\qquad
B=8dm_1m_2M(\xi+1)+O(d^2), \tag{3.9}$$
so $A+B=16dm_1m_2M(\xi+1)+O(d^2)$ and, using the exact identity $A^2-B^2=(A+B)^2e^{2U}$ from (2.3),
$$e^{2\gamma}=\frac{(A+B)^2e^{2U}}{16r_{1a}r_{1b}r_{2a}r_{2b}[R_0^2-(m_1-m_2)^2]^2}
=\frac{M^2d^2}{4m_1^2m_2^2}\,e^{2\Gamma}\big[1+O(d)\big], \tag{3.10}$$
which is the second line of (3.4)–(3.5). The ratio (3.6) follows from $U-\gamma$ using
$r_1r_2=(\xi^2-\eta^2)/4$ and $r_1+X_1=(1+\eta)(\xi+1)/2$,
$r_2-X_2=(1-\eta)(\xi+1)/2$. $\square$

### 3.2 Leading electric curvature scale

Let $\widehat E_{ij}=d^{-2}\big[\mathscr E_{ij}+O(d)\big]$. Directly from (3.4)–(3.6) and (2.5) one obtains the following exact leading components in the prolate variables $(\xi,\eta)$.

**Lemma 4 (leading electric tensor; N,V).** *Uniformly on compact subsets of $\{R>0,\ Z\in\mathbb R\}$,*
$$\begin{aligned}
\mathscr E_{11}&=\frac{4(\xi^2+2\eta^2-3\xi^2\eta^2)}{(\xi^2-\eta^2)^2(\xi+1)},&
\mathscr E_{22}&=\frac{4(3\xi^2\eta^2-\eta^2-2\xi^2)}{(\xi^2-\eta^2)^2(\xi+1)},\\
\mathscr E_{33}&=\frac{4}{(\xi^2-\eta^2)(\xi+1)},&
\mathscr E_{12}&=\frac{12\eta\xi}{(\xi^2-\eta^2)^2}\sqrt{\frac{(1-\eta^2)(\xi-1)}{\xi+1}},
\end{aligned}\tag{3.11}$$
*and hence*
$$\boxed{\;\mathscr Q:=\mathscr E_{11}^2+\mathscr E_{22}^2+\mathscr E_{33}^2+2\mathscr E_{12}^2
=\frac{96}{(\xi^2-\eta^2)^2(\xi+1)^2}.\;} \tag{3.12}$$

*Proof.* Substitute (3.4)–(3.6) into (2.5): $p=U_\rho=d^{-1}(U_{\infty,R}+O(d))$, $q=d^{-1}(U_{\infty,Z}+O(d))$, $a=d^{-2}(U_{\infty,RR}+O(d))$, $b=d^{-2}(U_{\infty,RZ}+O(d))$, and $\rho=dR$. In the prolate coordinates (3.3), $U_\infty=\ln((\xi+1)\sqrt{1-\eta^2}/2)$; elementary differentiation and cancellation give (3.11), and (3.12) follows by direct algebra. Both the components and (3.12) are verified symbolically in `verify.py` §1. $\square$

### 3.3 Main boundary-layer theorem

**Theorem 5 (full off-axis boundary-layer profile; N,V).** *Let $\mathcal K(R,Z):=768/(\xi(R,Z)+1)^6$, with $\xi$ defined in (3.2)–(3.3). For every compact set*
$$C\subset\{R>0,\ Z\in\mathbb R\}$$
*there exist constants $C_C,d_C>0$ such that for $0<d<d_C$ and all $(R,Z)\in C$,*
$$\boxed{\;
K(dR,dZ;d)=\frac{m_1^2m_2^2}{M^4\,d^4}
\left[\frac{768}{\big(\xi(R,Z)+1\big)^6}+O(d)\right],\qquad
\Big|d^4K(dR,dZ;d)-\frac{m_1^2m_2^2}{M^4}\mathcal K(R,Z)\Big|\le C_C\,d .
\;}\tag{3.13}$$
*Equivalently,*
$$\boxed{\;\lim_{d\to0^+}d^4K(dR,dZ;d)
=\frac{m_1^2m_2^2}{M^4}\frac{768}{(\xi(R,Z)+1)^6}\;} \tag{3.14}$$
*uniformly on such compact sets.*

*Proof.* By (2.4),
$$K=8e^{4(U-\gamma)}\widehat Q.$$
By (3.6), $e^{4(U-\gamma)}=\dfrac{m_1^2m_2^2(\xi^2-\eta^2)^2}{M^4(\xi+1)^4}[1+O(d)]$. By (3.11)–(3.12), $\widehat Q=d^{-4}[\mathscr Q+O(d)]=d^{-4}\big[96/((\xi^2-\eta^2)^2(\xi+1)^2)+O(d)\big]$. Multiplying,
$$K(dR,dZ;d)=8\frac{m_1^2m_2^2(\xi^2-\eta^2)^2}{M^4(\xi+1)^4}
\cdot\frac{96}{d^4(\xi^2-\eta^2)^2(\xi+1)^2}\big[1+O(d)\big]
=\frac{m_1^2m_2^2}{M^4d^4}\frac{768}{(\xi+1)^6}\big[1+O(d)\big].$$
The $O(d)$ is uniform on $C$ because all square roots in (1.3) are smooth with denominators bounded away from zero for $R\ge R_{\min}>0$ on $C$, and $d$ is small; Taylor's theorem on the analytic expansion gives (3.13) with, for instance, $C_C=\sup_{0<d<d_0,\,(R,Z)\in C}|\partial_d[d^4K(dR,dZ;d)]|$. $\square$

**Remark 1 (axis limit and archived results).** Letting $R\to0^+$ with $|Z|<\tfrac12$ gives $\xi=1$, hence the leading coefficient $12m_1^2m_2^2/(M^4d^4)$ and (taking $Z=\pm1/2$ as limits from the vacuum side) the same leading coefficient at both inner tips; this is exactly the archived axis scaling (1.8). The boundary-layer profile (3.14) is independent of the mass split except for the overall factor $m_1^2m_2^2/M^4$.

### 3.4 Universal dimensionless product

**Corollary 6 (universal $KL^4$ profile and sharp bound for the limit; N,V).** *For every compact $C\subset\{R>0,\ Z\in\mathbb R\}$, uniformly on $C$,*
$$\boxed{\;\lim_{d\to0^+}K(dR,dZ;d)\,L(d)^4
=\frac{768\pi^4}{\big(\xi(R,Z)+1\big)^6}.\;} \tag{3.15}$$
*The limit is independent of $m_1,m_2$. Since $\xi\ge1$, with equality exactly on $\{R=0,\ |Z|\le1/2\}$,*
$$\frac{768\pi^4}{(\xi+1)^6}\le 12\pi^4, \tag{3.16}$$
*with equality on the whole gap axis (and at the two inner-tip limits). Thus (3.15) recovers the archived value $12\pi^4$ of (1.8) and extends it to a universal off-axis profile. For large boundary-layer distance, $\mathcal K(R,Z)=768/\xi^6(1+O(\xi^{-1}))$.*

*Proof.* Insert (1.7), $L(d)=\pi Md/\sqrt{m_1m_2}[1+O(d)]$, into (3.13). The mass factors cancel; the remaining factor is $\pi^4\cdot768/(\xi+1)^6$. The bound follows from $\xi\ge1$ and monotonicity of $s\mapsto(s+1)^{-6}$. $\square$

## 4. Fixed-coordinate-radius region ($\rho>0$ fixed, $d\to0$)

At $d=0$ the two rods (1.2) merge into the single rod
$$I_0=[-2m_1,\,2m_2] \tag{4.1}$$
of length $2M$, i.e. the Schwarzschild solution of mass $M$ in Weyl coordinates. Put
$$S_0(\rho,z):=\sqrt{\rho^2+(z+2m_1)^2}+\sqrt{\rho^2+(z-2m_2)^2}, \tag{4.2}$$
and define
$$\boxed{\;K_{\rm Sch}(\rho,z;M):=\frac{3072\,M^2}{\big(S_0(\rho,z)+2M\big)^6}
=\frac{48M^2}{r_s(\rho,z)^6},\qquad r_s:=\frac{S_0+2M}{2}.\;} \tag{4.3}$$
(Here $r_s=M(\xi_0+1)$ is the Schwarzschild areal radius, with $\xi_0=S_0/(2M)$ the single-rod prolate coordinate.)

**Theorem 7 (fixed-$\rho$ convergence and uniform error; N,V).** *Let $C\subset\{\rho>0,\ z\in\mathbb R\}$ be compact. Then there exist $K_1\in C^0(C)$ and constants $C_C,d_C>0$ such that for $0<d<d_C$ and all $(\rho,z)\in C$,*
$$\boxed{\;K(\rho,z;d)=K_{\rm Sch}(\rho,z;M)+d\,K_1(\rho,z)+O(d^2)
=K_{\rm Sch}(\rho,z;M)+O(d),\;} \tag{4.4}$$
*with the $O(d^2)$ and $O(d)$ uniform on $C$. In particular,*
$$\boxed{\;\lim_{d\to0^+}K(\rho,z;d)=K_{\rm Sch}(\rho,z;M)=\frac{3072M^2}{(S_0+2M)^6}\;} \tag{4.5}$$
*uniformly on compact subsets of $\{\rho>0\}$.*

*Proof.* On $C$ we have $\rho\ge\rho_0>0$; all four distances (1.3) and the merged distances in (4.2) are analytic functions of $d$ in a common complex neighbourhood of $d=0$, with strictly positive radicands and positive denominators $R_0^2-(m_1-m_2)^2\to4m_1m_2>0$. Hence the right-hand side of (2.3)–(2.5) is real-analytic in $d$ uniformly on $C$; differentiating gives an expansion $K=K_0+dK_1+O(d^2)$ with $K_1$ continuous. At $d=0$, (1.4) is the single-rod potential of (4.1), and (2.3) reduces to the single-rod $\gamma$ function; substituting in (2.4)–(2.5) gives the Schwarzschild Kretschmann scalar. The latter has the standard Weyl-coordinate form (4.3): indeed the single rod of half-length $M$ has prolate coordinate $\xi_0=S_0/(2M)$ and areal radius $r_s=M(\xi_0+1)$, and $K=48M^2/r_s^6$. The direct $d=0$ substitution and (4.3) are also checked to 60 digits in `verify.py` §8. $\square$

**Remark 2 (non-uniformity of the two regimes).** The limits $d\to0$ at fixed $(\rho,z)$ and at fixed boundary-layer coordinates $(R,Z)=(\rho/d,z/d)$ do not commute. Theorem 7 gives a finite Schwarzschild value on any fixed $\rho>0$ compact, whereas Theorem 5 gives the $d^{-4}$ blow-up when $\rho,z$ shrink with $d$. In particular (3.14) cannot be continued to $R\to\infty$ uniformly at fixed physical $\rho$. The intermediate matching scale is not treated here.

## 5. Consistency with archived results and scope

- **(V) Symbolic checks (`verify.py` §1–2).** The prolate reduction (3.11)–(3.12) and $\mathcal K=768/(\xi+1)^6$ are verified by exact sympy factorization; the trace of (3.11) vanishes; at $\xi=1$ the profile is $12$; $e^{2\Gamma}|_{\xi=1}=1$.
- **(V) Numerical checks (`verify.py` §3–8).** At 60 digits: the exact $\gamma$ formula (2.3) satisfies the Weyl equations and gives the archived gap factor; the exact $K$ formula reduces to the archived $K_0$ as $\rho\to0$; the boundary-layer ratios converge to (3.13) with linear error (e.g. maximum relative errors $3.8\times10^{-2}$ at $d=10^{-2}$ and $3.7\times10^{-3}$ at $d=10^{-3}$); $KL^4$ converges to (3.15) independently of the masses; the fixed-$\rho$ errors decrease as $O(d)$ (e.g. $4.9\times10^{-2}\to4.7\times10^{-3}$); and the single-rod formula (4.3) is verified.
- **What is new (N).** Lemma 2 (explicit exact off-axis Kretschmann formula from the archived electric Weyl tensor); Lemma 3 (uniform boundary-layer expansions of $U,\gamma$ at the pinching inner tips); Lemma 4 and (3.12) (leading electric components and exact prolate factorization); Theorem 5 (uniform off-axis profile $768/(\xi+1)^6$); Corollary 6 (universal $KL^4$ profile, sharp upper bound $12\pi^4$ for the limit, and recovery of the archived axis limit); Theorem 7 (fixed-$\rho$ Schwarzschild limit with uniform $O(d)$ error and analytic expansion).
- **Not claimed.** No dynamical merger, radiation, numerical relativity, non-axisymmetric perturbation, or time-dependent geometry is considered. All statements are exact/asymptotic for the static neutral two-rod vacuum family. The boundary-layer theorem is uniform on compact subsets with $R>0$ and fixed $Z$; its extension to $R=0$ is stated as a continuous limit and recovers archived axis formulas. The fixed-$\rho$ theorem is uniform on compact subsets with $\rho>0$; it is not uniform as $\rho\to0$ or $|\!z\!|\to\infty$. No intermediate matching scale, no first-order boundary-layer coefficient formula, and no literature-priority claim are made. High-precision numerical checks are consistency tests, not interval-arithmetic proofs; the proofs are the exact algebraic/analytic arguments in §§2–4 and the sympy identities in `verify.py`.

## 6. Reproduction

Run `python3 verify.py` in this directory. It uses only `sympy` and `mpmath`, is deterministic, makes no network calls, and writes/prints output ending with `ALL CHECKS PASSED` (saved in `verify_output.txt`, which is byte-identical on rerun).
