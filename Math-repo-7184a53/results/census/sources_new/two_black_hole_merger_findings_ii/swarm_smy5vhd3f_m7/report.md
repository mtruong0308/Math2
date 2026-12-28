# Charged Harrison two-rod thermodynamics: effective-separation scaling, exact response laws, sharp bounds and charge-response extrema

**Member:** m7 (direction d3).
**Status key:** (A) archived input used; (P) proved/derived in this directory; (C) verified by deterministic symbolic/high-precision computation; (O) limitation / not claimed.

| Item | Location | Status |
|---|---|---|
| Charged Harrison two-rod family, horizon data, Smarr, strut, first law | archived `swarm_smy5jvgwv_m7/report.md` §2–§5 | (A) |
| Neutral thermodynamic suite used for orientation | archived `swarm_smy5jvgwv_m1/report.md` | (A) |
| Effective-separation dictionary (Proposition 1) | §2; `verify.py` | (P)+(C) |
| Charged deficit law, normalized irreducible masses, sharp area/entropy bounds (Theorem 2) | §3; `verify.py` | (P)+(C) |
| Complete monotonicity in separation and sharp temperature bounds (Theorem 3) | §4; `verify.py` | (P)+(C) |
| Heat capacities, pressure response, exact first-law work integral (Theorem 4) | §5; `verify.py` | (P)+(C) |
| Sharp extrema, charge response, unique temperature maximum in charge (Theorem 5) | §6; `verify.py` | (P)+(C) |
| Near-merger, large-separation and extremal expansions of response functions (Theorem 6) | §7; `verify.py` | (P)+(C) |
| Scope, limitations and non-claims | §8 | (O) |
| Sources, archived/classical/new separation | `sources.md` | (A)+(P) |

## 1. Setting, notation and archived inputs

Work in $G=c=1$. The archived charged Harrison two-rod family (m7 report, Theorem 1) is the static axisymmetric electrovacuum Weyl metric
$$ds^2=-e^{2U}dt^2+e^{-2U}\big[e^{2\gamma}(d\rho^2+dz^2)+\rho^2d\phi^2\big],\qquad A=\Phi\,dt,$$
with
$$e^{2U}=\frac{y}{(A-By)^2},\qquad \Phi=\frac{k(1-y)}{A-By},\qquad \gamma=\gamma_0,\qquad y=e^{2U_0},$$
$A=\cosh^2(\alpha/2)$, $B=\sinh^2(\alpha/2)$, $k=SC=\tfrac12\sinh\alpha$, and neutral two-rod seed $(U_0,\gamma_0)$ on rods $I_1=[-d/2-2\mu_1,-d/2]$, $I_2=[d/2,d/2+2\mu_2]$. We use the physical parameters
$$m_i=\mu_i\cosh\alpha>0,\qquad q_i=\mu_i\sinh\alpha=vm_i,\qquad v:=\tanh\alpha\in(-1,1),\qquad
\sigma:=\sqrt{1-v^2}=\operatorname{sech}\alpha\in(0,1],$$
$$M:=m_1+m_2,\qquad Q:=q_1+q_2=vM,\qquad \Phi_H:=\frac{v}{1+\sigma},\qquad
K_\sigma:=(d+2\sigma m_1)(d+2\sigma m_2).$$

The following exact formulas are **archived inputs** from `results/two_black_hole_merger_findings/swarm_smy5jvgwv_m7/report.md` (Theorem 2, Theorem 3 and §4–§6); they are not re-proved here:

$$A_i=4\pi m_i^2(1+\sigma)^2\frac{d+2\sigma M}{d+2\sigma m_i},\qquad S_i=\frac{A_i}{4},
\qquad
T_{H,i}=\frac{\sigma(d+2\sigma m_i)}{2\pi m_i(1+\sigma)^2(d+2\sigma M)}, \tag{A1}$$
$$q_i=vm_i,\qquad \Phi_H=\frac{v}{1+\sigma},\qquad 2T_{H,i}S_i+\Phi_H q_i=m_i, \tag{A2}$$
$$P=\frac{\sigma^2m_1m_2}{d(d+2\sigma M)},\qquad
\ell=\frac{d^2(d+2\sigma M)}{K_\sigma}=\frac{d}{1+4P},\qquad
W:=\ell P=\frac{\sigma^2m_1m_2\,d}{K_\sigma}, \tag{A3}$$
$$dM=T_{H,1}\,dS_1+T_{H,2}\,dS_2+\Phi_H\,dQ-\ell\,dP\qquad (|v|<1,\ d>0). \tag{A4}$$
We also use the archived definitions
$$A_{\rm tot}:=A_1+A_2,\qquad S_{\rm tot}:=S_1+S_2,\qquad
M_{\rm irr}^2:=\frac{A_{\rm tot}}{16\pi},\qquad M_{{\rm irr},i}^2:=\frac{A_i}{16\pi}. \tag{A5}$$
The near-merger expansions (25)–(32) and the extremal Majumdar–Papapetrou limits of the archived m7 report are used only as consistency checks in §7; the new asymptotic statements below concern response functions and large-separation/extremal coefficients not contained in that archive.

We write $j\in\{1,2\}\setminus\{i\}$ for the other rod index, and $S_i^{(n)}:=\partial_d^nS_i$ etc. at fixed $(m_1,m_2,v)$.

## 2. Effective-separation dictionary

Define the effective separation and the positive prefactor
$$u:=\frac d\sigma>0,\qquad c_\sigma:=\frac{(1+\sigma)^2}{4}\in(0,1]. \tag{1}$$
For $u>0$ define the neutral reference functions with the **same physical masses** $m_1,m_2$:
$$S_i^0(u):=\frac{4\pi m_i^2(u+2M)}{u+2m_i},\qquad
T_i^0(u):=\frac{u+2m_i}{8\pi m_i(u+2M)}, \tag{2a}$$
$$P^0(u):=\frac{m_1m_2}{u(u+2M)},\qquad
\ell^0(u):=\frac{u^2(u+2M)}{(u+2m_1)(u+2m_2)},\qquad
W^0(u):=\ell^0(u)P^0(u)=\frac{m_1m_2\,u}{(u+2m_1)(u+2m_2)}, \tag{2b}$$
$$M_{\rm irr}^{0,2}(u):=M^2-\frac{2m_1m_2\,u(u+M)}{(u+2m_1)(u+2m_2)},\qquad
M_{{\rm irr},i}^{0,2}(u):=\frac{m_i^2(u+2M)}{u+2m_i}. \tag{2c}$$

**Proposition 1 (effective-separation dictionary, (P)+(C)).** For every $m_1,m_2>0$, $|v|<1$ ($\sigma>0$) and $d>0$, with $u=d/\sigma$ and $c_\sigma$ as in (1), the following identities hold:
$$\boxed{\begin{aligned}
S_i(d;\sigma)&=c_\sigma\,S_i^0(u),&
T_{H,i}(d;\sigma)&=\frac{\sigma}{c_\sigma}\,T_i^0(u),\\
A_i(d;\sigma)&=c_\sigma\,A_i^0(u),&
A_i^0(u)&:=16\pi M_{{\rm irr},i}^{0,2}(u),\\
P(d;\sigma)&=P^0(u),&
\ell(d;\sigma)&=\sigma\,\ell^0(u),\\
W(d;\sigma)&=\sigma\,W^0(u),&
M_{\rm irr}(d;\sigma)&=\sqrt{c_\sigma}\,M_{\rm irr}^0(u),\\
M_{{\rm irr},i}(d;\sigma)&=\sqrt{c_\sigma}\,M_{{\rm irr},i}^0(u).
\end{aligned}} \tag{3}$$
In particular $d-\ell=4W$ holds identically, and $S_iT_{H,i}=\sigma m_i/2$.

**Proof.** Substitute $d=\sigma u$ directly into (A1)–(A5). For example
$$(1+\sigma)^2\frac{d+2\sigma M}{d+2\sigma m_i}
=(1+\sigma)^2\frac{u+2M}{u+2m_i},$$
which gives the formula for $S_i=c_\sigma S_i^0(u)$. For the temperature, substituting $d=\sigma u$ gives
$$T_{H,i}=\frac{\sigma^2(u+2m_i)}{2\pi\sigma m_i(1+\sigma)^2(u+2M)}
=\frac{\sigma}{c_\sigma}\cdot\frac{u+2m_i}{8\pi m_i(u+2M)}
=\frac{\sigma}{c_\sigma}T_i^0(u).$$
Similarly
$$P=\frac{\sigma^2m_1m_2}{\sigma u\cdot\sigma(u+2M)}=P^0(u),\qquad
\ell=\frac{\sigma^3u^2(u+2M)}{\sigma^2(u+2m_1)(u+2m_2)}=\sigma\ell^0(u),$$
and $W=\ell P=\sigma\ell^0P^0=\sigma W^0$. For the areas, $A_i=4S_i=c_\sigma\cdot16\pi m_i^2(u+2M)/(u+2m_i)=c_\sigma A_i^0(u)$. Finally
$$A_{\rm tot}=c_\sigma\cdot16\pi M_{\rm irr}^{0,2}(u),\qquad
M_{\rm irr}=\sqrt{c_\sigma}\,M_{\rm irr}^0(u),$$
and the individual irreducible masses follow from $A_i=16\pi M_{{\rm irr},i}^2$. The identity $d-\ell=\sigma(u-\ell^0)=4\sigma W^0=4W$ is the neutral identity $u-\ell^0=4W^0$ scaled by $\sigma$. $\square$

We emphasize that (3) is an algebraic dictionary of thermodynamic functions, not an isometry of the charged and neutral space-times. Its role is to make every $d$-derivative and every bound below a one-line consequence of explicit algebra; it also shows that $(m_1,m_2,\sigma)$ dependence enters the neutral reference functions **only** through $u=d/\sigma$ and the prefactors indicated.

## 3. Charged deficit law, normalized irreducible masses and sharp bounds

Following the neutral normalization of m1, define the normalized total and individual irreducible masses
$$\mathcal M(d):=\frac{M_{\rm irr}}{\sqrt{c_\sigma}}=\frac{2M_{\rm irr}}{1+\sigma}=M_{\rm irr}^0(u),\qquad
\mathcal M_i(d):=\frac{M_{{\rm irr},i}}{\sqrt{c_\sigma}}=\frac{2M_{{\rm irr},i}}{1+\sigma}=M_{{\rm irr},i}^0(u). \tag{4}$$

**Theorem 2 (exact charged deficit law and sharp two-sided bounds, (P)+(C)).** For $m_1,m_2>0$, $|v|<1$, $d>0$, with $D_\sigma$ defined by the first equality below, one has:
$$\boxed{\ M^2-\mathcal M^2=D_\sigma(d):=\frac{2m_1m_2\,d(d+\sigma M)}{K_\sigma}
=\frac{2(d+\sigma M)}{\sigma^2}\,W
=\frac{(d+\sigma M)(d-\ell)}{2\sigma^2}\ } \tag{5}$$
and, writing $K_\sigma$ as above,
$$\boxed{\begin{aligned}
D_\sigma'(d)&=\frac{2\sigma m_1m_2\bigl(Md^2+8\sigma m_1m_2\,d+4\sigma^2Mm_1m_2\bigr)}{K_\sigma^2}>0,\\
D_\sigma''(d)&=-\frac{4\sigma m_1m_2\bigl[Md^3+12\sigma m_1m_2\,d^2+12\sigma^2Mm_1m_2\,d
+8\sigma^3m_1m_2(m_1^2+m_2^2)\bigr]}{K_\sigma^3}<0.
\end{aligned}} \tag{6}$$
Hence $D_\sigma$ is strictly increasing and strictly concave on $(0,\infty)$, with
$$D_\sigma(0^+)=0,\quad D_\sigma(\infty)=2m_1m_2,\quad D_\sigma'(0^+)=\frac{M}{2\sigma},\quad D_\sigma'(\infty)=0. \tag{7}$$
Consequently, for every finite $d>0$:
$$\boxed{\ \sqrt{m_1^2+m_2^2}<\mathcal M(d)<M\ } \tag{8}$$
with exact gaps
$$\boxed{\ M^2-\mathcal M^2=\frac{2m_1m_2\,d(d+\sigma M)}{K_\sigma},\qquad
\mathcal M^2-(m_1^2+m_2^2)=\frac{2\sigma m_1m_2(Md+4\sigma m_1m_2)}{K_\sigma}>0.\ } \tag{9}$$
Equivalently, using $A_{\rm tot}=4\pi(1+\sigma)^2\mathcal M^2$ and $S_{\rm tot}=\pi(1+\sigma)^2\mathcal M^2$,
$$\boxed{\ 4\pi(1+\sigma)^2(m_1^2+m_2^2)<A_{\rm tot}(d)<4\pi(1+\sigma)^2M^2,\qquad
\pi(1+\sigma)^2(m_1^2+m_2^2)<S_{\rm tot}(d)<\pi(1+\sigma)^2M^2\ } \tag{10}$$
for all finite $d>0$, with the upper endpoint approached only as $d\to0^+$ and the lower endpoint only as $d\to\infty$.

For each horizon, with $\mathcal M_i=m_i\sqrt{(d+2\sigma M)/(d+2\sigma m_i)}$,
$$\boxed{\ m_i<\mathcal M_i<\sqrt{m_iM}\ } \tag{11}$$
and the exact gaps
$$\boxed{\ \mathcal M_i^2-m_i^2=\frac{2\sigma m_i^2m_j}{d+2\sigma m_i}>0,\qquad
m_iM-\mathcal M_i^2=\frac{m_im_j\,d}{d+2\sigma m_i}>0.\ } \tag{12}$$
Equivalently, $\pi(1+\sigma)^2m_i^2<S_i(d)<\pi(1+\sigma)^2m_iM$ for all finite $d>0$.

**Proof.** The first equality in (5) follows from (A5), (A1) and the elementary algebra
$$M^2-\frac{A_{\rm tot}}{4\pi(1+\sigma)^2}
=M^2-\Bigl[M^2-\frac{2m_1m_2\,d(d+\sigma M)}{K_\sigma}\Bigr]
=\frac{2m_1m_2\,d(d+\sigma M)}{K_\sigma}.$$
The factorizations with $W$ and $d-\ell$ follow from (A3) and $d-\ell=4W$. The derivatives (6) are obtained by differentiating $D_\sigma$ and putting over the common denominator $K_\sigma^2$ (respectively $K_\sigma^3$); every term in the numerators is strictly positive for $m_i,d,\sigma>0$, hence the signs. The limits (7) are immediate ($D_\sigma\sim 2\sigma m_1m_2\,M d/K_\sigma^2\to0$ at $d\to\infty$, and the initial slope is $8\sigma^3Mm_1^2m_2^2/(4\sigma^2m_1m_2)^2=M/(2\sigma)$). Since $D_\sigma$ increases strictly from $0$ to $2m_1m_2$, the number $\mathcal M^2=M^2-D_\sigma$ decreases strictly from $M^2$ to $M^2-2m_1m_2=m_1^2+m_2^2$, proving (8) and the first equality of (9); the second equality of (9) uses $K_\sigma-d(d+\sigma M)=\sigma(Md+4\sigma m_1m_2)$. The area and entropy statements (10) follow from $A_{\rm tot}=c_\sigma16\pi M_{\rm irr}^{0,2}=4\pi(1+\sigma)^2\mathcal M^2$ and $S_{\rm tot}=A_{\rm tot}/4$. For (11)–(12), direct subtraction gives
$$\mathcal M_i^2=m_i^2+\frac{2\sigma m_i^2m_j}{d+2\sigma m_i},\qquad
m_iM-\mathcal M_i^2=\frac{m_i m_j d}{d+2\sigma m_i},$$
and both numerators are positive, while the limits $d\to0^+$ and $d\to\infty$ give $m_iM$ and $m_i^2$. Scaling back by $\sqrt{c_\sigma}=(1+\sigma)/2$ and using $S_i=A_i/4=\pi(1+\sigma)^2\mathcal M_i^2$ yields the last sentence. $\square$

**Remark 2.1 (relation to the archived area deficit).** The archived formula (13) of m7 reads $A_{\rm tot}(0)-A_{\rm tot}(d)=8\pi(1+\sigma)^2m_1m_2d(d+\sigma M)/K_\sigma$. Since $A_{\rm tot}=4\pi(1+\sigma)^2\mathcal M^2$, this is exactly $A_{\rm tot}(0)-A_{\rm tot}(d)=4\pi(1+\sigma)^2D_\sigma(d)$. What is new in Theorem 2 is the normalized deficit identity (5) including its $\ell P$ and $d-\ell$ factorizations, the strict concavity/monotonicity law (6)–(7), and the sharp two-sided bounds (8)–(12).

## 4. Complete monotonicity in separation and sharp temperature bounds

**Theorem 3 (complete monotonicity and sharp temperature gaps, (P)+(C)).** Fix $m_1,m_2>0$ and $|v|<1$ (so $\sigma>0$ is fixed), and let $d>0$.

1. **Entropies.** For every $n\ge1$,
$$\boxed{\ S_i^{(n)}(d)=(-1)^n\,n!\,\frac{2\pi\sigma(1+\sigma)^2m_i^2m_j}{(d+2\sigma m_i)^{n+1}}\ } \tag{13}$$
and the decomposition
$$S_i(d)=\pi m_i^2(1+\sigma)^2
+2\pi\sigma(1+\sigma)^2m_i^2m_j\int_0^\infty e^{-(d+2\sigma m_i)t}\,dt \tag{14}$$
holds. Hence $S_i$ and $S_{\rm tot}$ are strictly completely monotone on $(0,\infty)$:
$$(-1)^nS_i^{(n)}(d)>0,\qquad (-1)^nS_{\rm tot}^{(n)}(d)>0\qquad(n\ge0),$$
and strictly log-convex:
$$\boxed{\ (\log S_i)''(d)=\frac{4\sigma m_j\bigl(d+\sigma(M+m_i)\bigr)}
{(d+2\sigma M)^2(d+2\sigma m_i)^2}>0.\ } \tag{15}$$
The exact total-entropy gaps from the endpoints of (10) are
$$\boxed{\begin{aligned}
S_{\rm tot}(d)-\pi(1+\sigma)^2(m_1^2+m_2^2)
&=\frac{2\pi\sigma(1+\sigma)^2m_1m_2(Md+4\sigma m_1m_2)}{K_\sigma}>0,\\
\pi(1+\sigma)^2M^2-S_{\rm tot}(d)
&=\frac{2\pi(1+\sigma)^2m_1m_2\,d(d+\sigma M)}{K_\sigma}>0.
\end{aligned}} \tag{16}$$

2. **Temperatures.** For every $n\ge1$,
$$\boxed{\ T_{H,i}^{(n)}(d)=(-1)^{n+1}\,n!\,\frac{\sigma^2m_j}{\pi m_i(1+\sigma)^2(d+2\sigma M)^{n+1}}\ } \tag{17}$$
and
$$T_{H,i}(d)=\frac{\sigma}{2\pi m_i(1+\sigma)^2}
-\frac{\sigma^2m_j}{\pi m_i(1+\sigma)^2(d+2\sigma M)}. \tag{18}$$
Thus $T_{H,i}$ is a strict Bernstein function in $d$ ($(-1)^{n-1}T_{H,i}^{(n)}>0$ for $n\ge1$), strictly log-concave with
$$\boxed{\ (\log T_{H,i})''(d)=-(\log S_i)''(d)<0,\ } \tag{19}$$
and obeys the sharp two-sided bound
$$\boxed{\ \frac{\sigma}{2\pi M(1+\sigma)^2}<T_{H,i}(d)<\frac{\sigma}{2\pi m_i(1+\sigma)^2}\ } \tag{20}$$
with exact gaps
$$\boxed{\begin{aligned}
T_{H,i}(d)-\frac{\sigma}{2\pi M(1+\sigma)^2}
&=\frac{\sigma\,d\,m_j}{2\pi m_iM(1+\sigma)^2(d+2\sigma M)}>0,\\
\frac{\sigma}{2\pi m_i(1+\sigma)^2}-T_{H,i}(d)
&=\frac{\sigma^2m_j}{\pi m_i(1+\sigma)^2(d+2\sigma M)}>0.
\end{aligned}} \tag{21}$$

3. **Strut pressure.** For every $n\ge0$,
$$\boxed{\ P^{(n)}(d)=\frac{\sigma m_1m_2}{2M}(-1)^n n!\left[\frac1{d^{n+1}}-\frac1{(d+2\sigma M)^{n+1}}\right]\ } \tag{22}$$
and
$$P(d)=\frac{\sigma m_1m_2}{2M}\int_0^{2\sigma M}\frac{dt}{(d+t)^2}. \tag{23}$$
Hence $P$ is strictly completely monotone on $(0,\infty)$.

**Proof.** Formula (13) follows from the decomposition in (14) with $\int_0^\infty e^{-(d+2\sigma m_i)t}dt=(d+2\sigma m_i)^{-1}$ and the elementary derivative $\partial_d^n(d+a)^{-1}=(-1)^n n!(d+a)^{-n-1}$. The sign is manifest. Formula (15) follows from $\log S_i=\text{const}+\log(d+2\sigma M)-\log(d+2\sigma m_i)$:
$$(\log S_i)''=\frac1{(d+2\sigma m_i)^2}-\frac1{(d+2\sigma M)^2}
=\frac{(d+2\sigma M)^2-(d+2\sigma m_i)^2}{(d+2\sigma m_i)^2(d+2\sigma M)^2},$$
whose numerator is $4\sigma m_j(d+\sigma(M+m_i))>0$. The total entropy is a sum of two completely monotone functions, and (16) is direct algebra from $S_{\rm tot}=S_1+S_2$ and (A1). For temperatures, (18) is immediate from (A1), and differentiating gives (17) with the displayed sign because $(-1)^{n+1}=-(-1)^n$ (equivalently $(-1)^{n-1}=(-1)^{n+1}$). Since $S_iT_{H,i}=\sigma m_i/2$ is independent of $d$ (archived Smarr relation (A2) with $q_i,\Phi_H$ fixed), $(\log T_{H,i})''=-(\log S_i)''$; the two endpoint limits from (18) give (20), and subtracting yields (21). Finally (22)–(23) follow from the partial-fraction identity
$$P=\frac{\sigma m_1m_2}{2M}\left(\frac1d-\frac1{d+2\sigma M}\right)$$
and termwise differentiation/integration; positivity of the bracket makes every derivative have sign $(-1)^n$. $\square$

## 5. Heat capacities, first-law split and exact work integral

Along variations of $d$ at fixed physical masses $m_1,m_2$ and fixed $v$, both the total charge $Q=vM$ and the horizon potential $\Phi_H=v/(1+\sigma)$ are constant. This fixes the natural thermodynamic path for the heat capacity below.

**Theorem 4 (response identities and exact work integral, (P)+(C)).** Fix $m_1,m_2>0$, $|v|<1$, $d>0$.

1. **Heat capacities.** Define, along the $d$-family at fixed $(m_1,m_2,v)$,
$$C_i^{(Q,\Phi)}(d):=T_{H,i}(d)\,\frac{S_i'(d)}{T_{H,i}'(d)}. \tag{24}$$
Since $T_{H,i}'(d)>0$ by (17), this is well-defined, and the Smarr relation gives
$$\boxed{\ C_i^{(Q,\Phi)}(d)=-S_i(d)<0\ } \tag{25}$$
for every $d>0$. Equivalently, both $Q$ and $\Phi_H$ are held fixed on this path, so $C_{i,Q}=C_{i,\Phi_H}=C_i^{(Q,\Phi)}=-S_i$; moreover
$$- \pi(1+\sigma)^2m_iM<C_i^{(Q,\Phi)}(d)<-\pi(1+\sigma)^2m_i^2. \tag{26}$$

2. **Exact split of the first law.** Pointwise,
$$\boxed{\ T_{H,i}S_i'=-\frac{\sigma^2m_im_j}{(d+2\sigma M)(d+2\sigma m_i)}<0,\qquad
S_iT_{H,i}'=+\frac{\sigma^2m_im_j}{(d+2\sigma M)(d+2\sigma m_i)}>0,\ } \tag{27}$$
and summing over $i$ gives the exact first-law split
$$\boxed{\ \ell P'=T_{H,1}S_1'+T_{H,2}S_2'
=-\frac{2\sigma^2m_1m_2(d+\sigma M)}{(d+2\sigma M)K_\sigma}<0.\ } \tag{28}$$

3. **Pressure response coefficient.** Define $\eta(d):=-dP'(d)/P(d)$. Then
$$\boxed{\ \eta(d)=\frac{2(d+\sigma M)}{d+2\sigma M}=1+\frac{d}{d+2\sigma M},\qquad
1<\eta(d)<2\ } \tag{29}$$
for finite $d>0$, with
$$\boxed{\ \frac{\partial\eta}{\partial d}=\frac{2\sigma M}{(d+2\sigma M)^2}>0,\qquad
\frac{\partial\eta}{\partial\sigma}=-\frac{2Md}{(d+2\sigma M)^2}<0.\ } \tag{30}$$
Thus $\eta$ increases strictly with $d$ from $1$ to $2$, and decreases strictly with $\sigma$ at fixed $d$.

4. **Exact first-law work integral.** Define
$$I(d):=\int_0^d\ell(x)\bigl(-P'(x)\bigr)\,dx \qquad\text{at fixed }(m_1,m_2,v). \tag{31}$$
Then
$$\boxed{\ I(d)=\frac{\sigma}{2}\left[
m_1\ln\frac{M(d+2\sigma m_1)}{m_1(d+2\sigma M)}
+m_2\ln\frac{M(d+2\sigma m_2)}{m_2(d+2\sigma M)}
\right]\ } \tag{32}$$
and
$$\boxed{\ I'(d)=\ell(d)\bigl(-P'(d)\bigr)
=\frac{2m_1m_2\sigma^2(d+\sigma M)}{(d+2\sigma M)K_\sigma}
=-T_{H,1}S_1'-T_{H,2}S_2'>0.\ } \tag{33}$$
Moreover $I$ is strictly increasing and
$$\boxed{\begin{aligned}
I(\infty)&=\frac{\sigma M}{2}\,\mathcal H\!\left(\frac{m_1}{M}\right)
=\frac{\sigma}{2}\left[m_1\ln\frac M{m_1}+m_2\ln\frac M{m_2}\right],\\
I(\infty)-I(d)&=\frac{\sigma}{2}\left[
m_1\ln\frac{d+2\sigma M}{d+2\sigma m_1}
+m_2\ln\frac{d+2\sigma M}{d+2\sigma m_2}\right]>0,
\end{aligned}} \tag{34}$$
where $\mathcal H(p):=-p\ln p-(1-p)\ln(1-p)$. Consequently
$$\boxed{\ 0<I(d)<I(\infty)\le\frac{\sigma M}{2}\ln2,\ } \tag{35}$$
with the last inequality an equality if and only if $m_1=m_2$.

**Proof.** Differentiating the Smarr relation $T_{H,i}S_i=\sigma m_i/2$ at fixed $(m_1,m_2,v)$ (where $q_i,\Phi_H$ are constant) gives $T_{H,i}'S_i+T_{H,i}S_i'=0$, which proves (25). The explicit expressions (27) are products of (A1) with the derivatives of $S_i$ and $T_{H,i}$; summing gives the first equality in (28) because
$$\ell P'=-\frac{d^2(d+2\sigma M)}{K_\sigma}\cdot
\frac{\sigma^2m_1m_2(2d+2\sigma M)}{d^2(d+2\sigma M)^2}
=-\frac{2\sigma^2m_1m_2(d+\sigma M)}{(d+2\sigma M)K_\sigma}.$$
For (29),
$$\frac{P'}P=-\frac1d-\frac1{d+2\sigma M},\qquad
\eta=d\left(\frac1d+\frac1{d+2\sigma M}\right)=\frac{2d+2\sigma M}{d+2\sigma M},$$
and (30) is immediate; the bounds $1<\eta<2$ follow from $\eta-1=d/(d+2\sigma M)>0$ and $2-\eta=2\sigma M/(d+2\sigma M)>0$. For (32), differentiating the right side directly gives
$$\frac{d}{dd}I(d)=\frac{\sigma m_1}{2}\left(\frac1{d+2\sigma m_1}-\frac1{d+2\sigma M}\right)
+\frac{\sigma m_2}{2}\left(\frac1{d+2\sigma m_2}-\frac1{d+2\sigma M}\right),
$$
which equals $\ell(-P')$ after putting over the common denominator $(d+2\sigma M)K_\sigma$. Since $I(0)=0$, this proves (32)–(33). Letting $d\to\infty$ in (32) gives (34), and the remainder expression follows by subtraction; every log in the remainder is positive because $d+2\sigma M>d+2\sigma m_i$. The derivative (33) is positive, so $I$ is strictly increasing. Finally $\mathcal H$ is strictly concave on $(0,1)$ with $\mathcal H'(p)=\ln((1-p)/p)$ vanishing only at $p=1/2$, so $\mathcal H(p)\le\ln2$ with equality only at $m_1=m_2$. $\square$

**Remark 4.1 (non-commuting iterated limits of $\eta$).** From (29),
$$\lim_{\sigma\to0^+}\ \lim_{d\to0^+}\eta=1,\qquad
\lim_{d\to0^+}\ \lim_{\sigma\to0^+}\eta=2.$$
Thus the near-merger and extremal limits of the pressure response coefficient do not commute; the extremal boundary layer is $d\lesssim\sigma M$. This is a genuinely charged phenomenon, absent from the neutral $\sigma=1$ two-rod family.

## 6. Sharp extrema, charge response and the temperature maximum

**Theorem 5 (sharp extrema and charge-response laws, (P)+(C)).** Fix $m_1,m_2>0$.

1. **Sharp maximum of strut work.** For fixed $|v|<1$ ($\sigma>0$) and $d>0$,
$$\boxed{\ W'(d)=\frac{\sigma^2m_1m_2(4\sigma^2m_1m_2-d^2)}{K_\sigma^2}.\ } \tag{36}$$
Hence $W$ is strictly increasing on $(0,2\sigma\sqrt{m_1m_2})$, strictly decreasing on $(2\sigma\sqrt{m_1m_2},\infty)$, and attains its unique global maximum at
$$\boxed{\ d_*=2\sigma\sqrt{m_1m_2},\qquad
W_{\max}(m_1,m_2,\sigma)=\frac{\sigma m_1m_2}{2(M+2\sqrt{m_1m_2})}.\ } \tag{37}$$
Over all $d>0$ and $|v|<1$ at fixed $m_i$,
$$\boxed{\ \max_{d>0,\ |v|<1}W(d,v)=\frac{m_1m_2}{2(M+2\sqrt{m_1m_2})},\ } \tag{38}$$
attained uniquely at $v=0$, $d=2\sqrt{m_1m_2}$. Moreover
$$\boxed{\ 0<W(d)<\frac d4,\qquad \frac d4-W(d)=\frac{\ell(d)}4>0.\ } \tag{39}$$

2. **Charge response of $W,\ell,P$.** At fixed $m_1,m_2,d$,
$$\boxed{\ \frac{\partial W}{\partial\sigma}
=\frac{2\sigma m_1m_2\,d^2(d+\sigma M)}{K_\sigma^2}>0,\qquad
\frac{\partial\ell}{\partial\sigma}
=-\frac{8\sigma m_1m_2\,d^2(d+\sigma M)}{K_\sigma^2}<0.\ } \tag{40}$$
(The archived m7 formula gives $\partial_\sigma P=2\sigma m_1m_2(d+\sigma M)/[d(d+2\sigma M)^2]>0$.) Hence charging ($\sigma\downarrow$, i.e. $|v|\uparrow$) lowers $P$ and $W$ and raises $\ell$.

3. **Shape of the thermodynamic length.** For fixed $\sigma$,
$$\boxed{\ \ell'(d)=\frac{d\bigl[d^3+4\sigma Md^2+4\sigma^2(M^2+3m_1m_2)d+16\sigma^3Mm_1m_2\bigr]}{K_\sigma^2}>0\ } \tag{41}$$
and
$$\boxed{\ \ell''(d)=-\frac{8m_1m_2\sigma^2\bigl[d^3-12\sigma^2m_1m_2\,d-8\sigma^3Mm_1m_2\bigr]}{K_\sigma^3}.\ } \tag{42}$$
Let $r:=\sqrt{m_1m_2}$ and define
$$d_c^0:=4r\cosh\!\left[\frac13\operatorname{arcosh}\!\left(\frac{M}{2r}\right)\right]>d_*^0:=2r. \tag{43}$$
Then $\ell$ is strictly convex on $(0,d_c)$, strictly concave on $(d_c,\infty)$, and has a unique inflection point at
$$\boxed{\ d_c=\sigma d_c^0=4\sigma\sqrt{m_1m_2}\cosh\!\left[\frac13\operatorname{arcosh}\!\left(\frac{M}{2\sqrt{m_1m_2}}\right)\right].\ } \tag{44}$$

4. **Temperature ratio.** For all $d>0$,
$$\boxed{\ \frac{T_{H,1}}{T_{H,2}}=\frac{m_2(d+2\sigma m_1)}{m_1(d+2\sigma m_2)},\qquad
\frac{d}{dd}\left(\frac{T_{H,1}}{T_{H,2}}\right)
=\frac{2\sigma m_2(m_2-m_1)}{m_1(d+2\sigma m_2)^2}.\ } \tag{45}$$
For $m_1\ne m_2$ this ratio is strictly monotone from $1$ at $d=0^+$ to $m_2/m_1$ at $d=\infty$ (increasing if $m_2>m_1$, decreasing if $m_2<m_1$); for $m_1=m_2$ it is identically $1$.

5. **Charge response of entropy and area.** At fixed $m_1,m_2,d$ and $\sigma>0$,
$$\boxed{\ \frac{\partial\ln S_i}{\partial\sigma}
=\frac{2}{1+\sigma}+\frac{2dm_j}{(d+2\sigma M)(d+2\sigma m_i)}>0.\ } \tag{46}$$
Hence for $v>0$,
$$\frac{\partial\ln S_i}{\partial v}
=-\frac{v}{\sigma}\left[\frac{2}{1+\sigma}
+\frac{2dm_j}{(d+2\sigma M)(d+2\sigma m_i)}\right]<0, \tag{47}$$
and the same holds for $S_{\rm tot}$, $A_i$, $A_{\rm tot}$ and $M_{\rm irr}$ because $A_i=4S_i$ and $S_{\rm tot}=\pi(1+\sigma)^2\mathcal M^2$ increases strictly with $\sigma$. Thus increasing $|v|$ at fixed $m_1,m_2,d$ strictly shrinks every horizon area and entropy and lowers the irreducible mass.

6. **Charge susceptibility.** Let $\Phi:=\Phi_H=v/(1+\sigma)\in(-1,1)$. Then
$$v=\frac{2\Phi}{1+\Phi^2},\qquad \sigma=\frac{1-\Phi^2}{1+\Phi^2}, \tag{48}$$
and at fixed $m_i$,
$$\boxed{\ q_i=\frac{2m_i\Phi}{1+\Phi^2},\qquad
\chi_i:=\frac{\partial q_i}{\partial\Phi}\Big|_{m_i}=m_i\,\sigma(1+\sigma)>0,\qquad
\chi_Q:=\frac{\partial Q}{\partial\Phi}\Big|_{M}=M\,\sigma(1+\sigma)>0.\ } \tag{49}$$
Thus $0<\chi_i\le 2m_i$, with equality only at $\Phi=0$ ($\sigma=1$), and $\chi_i\to0$ in the extremal limit $\sigma\to0$.

7. **Unique temperature maximum in charge.** At fixed $m_1,m_2,d>0$ and $\sigma\in(0,1)$,
$$\boxed{\ \frac{\partial\ln T_{H,i}}{\partial\sigma}
=\frac{1-\sigma}{\sigma(1+\sigma)}
-\frac{2dm_j}{(d+2\sigma m_i)(d+2\sigma M)}.\ } \tag{50}$$
Its unique zero in $(0,1)$ is the unique root $\sigma_*=\sigma_*(m_1,m_2,d)$ of the cubic
$$\boxed{\ F_i(\sigma):=(1-\sigma)(d+2\sigma m_i)(d+2\sigma M)-2dm_j\sigma(1+\sigma)=0,\ } \tag{51}$$
equivalently
$$F_i(\sigma)=d^2+d(4m_i-d)\sigma+4M(m_i-d)\sigma^2-4m_iM\sigma^3.$$
The temperature $T_{H,i}\big|_{\text{fixed }m_i,m_j,d}$ is strictly increasing on $(0,\sigma_*)$, strictly decreasing on $(\sigma_*,1]$, tends to $0$ as $\sigma\to0^+$, and therefore has a unique strict global maximum at $\sigma=\sigma_*$; in terms of $v$ this gives the two symmetric charge-ratio maxima $v=\pm\sqrt{1-\sigma_*^2}$.

**Proof.** Differentiating $W=\sigma^2m_1m_2d/K_\sigma$ gives (36) and the stated monotonicity; substituting $d_*=2\sigma r$ gives
$$W(d_*)=\frac{\sigma^2m_1m_2\cdot2\sigma r}{(2\sigma r+2\sigma m_1)(2\sigma r+2\sigma m_2)}
=\frac{\sigma m_1m_2}{2(M+2r)}.$$
Since $\sigma\le1$ with equality at $v=0$, (38) follows. The exact gap (39) is $d-\ell=4W$ from Proposition 1. Formula (40) is direct differentiation of $W$ and of $\ell=\sigma\ell^0(d/\sigma)$ (or $d-\ell=4W$). Formula (41) follows from differentiating $\ell=d^2(d+2\sigma M)/K_\sigma$; every coefficient in the bracket is positive. Formula (42) is direct differentiation; the signs of $\ell''$ are opposite to those of $f(d):=d^3-12\sigma^2m_1m_2d-8\sigma^3Mm_1m_2$. Since $f'(d)=3(d^2-4\sigma^2m_1m_2)$ vanishes only at $d_*=2\sigma r$ (its minimum), and $f(0)<0$, $f(d_*)<0$, $f(d)\to+\infty$, $f$ has a unique positive root $d_c$. Writing $d=\sigma c$ and $c=4r\cosh w$ gives $c^3-12r^2c=16r^3(4\cosh^3w-3\cosh w)=16r^3\cosh(3w)$; choosing $\cosh(3w)=M/(2r)$ gives $f(\sigma c)=0$ and $d_c>d_*$ because $\cosh w\ge1$. Formula (45) is direct from (A1). For (46), take the logarithmic derivative of (A1):
$$\partial_\sigma\ln S_i=\frac2{1+\sigma}+\frac{2M}{d+2\sigma M}-\frac{2m_i}{d+2\sigma m_i}
=\frac2{1+\sigma}+\frac{2dm_j}{(d+2\sigma M)(d+2\sigma m_i)},$$
which is positive; with $\partial_\sigma/\partial v=-v/\sigma$ this gives (47). Formula (49) follows by differentiating $v=2\Phi/(1+\Phi^2)$ and using $1-\Phi^2=2\sigma/(1+\sigma)$, $1+\Phi^2=2/(1+\sigma)$. For (50), taking the logarithmic $\sigma$-derivative of $T_{H,i}$ gives
$$\frac1\sigma+\frac{2m_i}{d+2\sigma m_i}-\frac2{1+\sigma}-\frac{2M}{d+2\sigma M}
=\frac{1-\sigma}{\sigma(1+\sigma)}-\frac{2dm_j}{(d+2\sigma m_i)(d+2\sigma M)},$$
where the last step uses $m_i/M$ cancellation in
$\frac{2m_i}{d+2\sigma m_i}-\frac{2M}{d+2\sigma M}=-2dm_j/[(d+2\sigma m_i)(d+2\sigma M)]$. Setting the numerator to zero after multiplying by $\sigma(1+\sigma)(d+2\sigma m_i)(d+2\sigma M)$ gives (51).

It remains to prove that $F_i$ has exactly one root in $(0,1)$. First, $F_i(0)=d^2>0$ and $F_i(1)=-4dm_j<0$. Next,
$$F_i'(\sigma)=d(4m_i-d)+8M(m_i-d)\sigma-12m_iM\sigma^2,$$
a concave quadratic with $F_i'(1)=-d^2-4dm_i-8dm_j-4m_iM<0$. If $0<d<4m_i$, then $F_i'(0)>0$ and the product of the two roots of $F_i'$ is $d(4m_i-d)/(-12m_iM)<0$, so exactly one root of $F_i'$ is positive; since $F_i'(1)<0$, that root lies in $(0,1)$. Thus $F_i$ increases and then decreases on $(0,1)$ and, starting from $F_i(0)>0$ and ending at $F_i(1)<0$, has exactly one zero. If $d=4m_i$, then $F_i'(\sigma)=\sigma[-24m_iM-12m_iM\sigma]\le0$ for $\sigma>0$, so $F_i$ is strictly decreasing. If $d>4m_i$, then the product of the roots of $F_i'$ is positive and their sum is $\frac23(1-d/m_i)<0$; hence (when the roots are real) both roots are negative, while if they are non-real the negative leading coefficient gives $F_i'(\sigma)<0$ for all $\sigma>0$. Thus again $F_i$ is strictly decreasing. In all cases $F_i$ has exactly one root in $(0,1)$. Because the sign of $\partial_\sigma\ln T_{H,i}$ is the sign of $F_i$, the stated monotonicity and strict global maximum follow. $\square$

**Remark 5.1 (path-dependent charge-direction heat capacity).** Along the charge-ratio direction at fixed $m_1,m_2,d$, a naive heat capacity would be
$$C_{i,v}:=T_{H,i}\frac{\partial_vS_i}{\partial_vT_{H,i}}
=S_i\,\frac{(\ln S_i)_\sigma}{(\ln T_{H,i})_\sigma}. \tag{52}$$
Its numerator is strictly positive by (46), while its denominator vanishes simply at the unique temperature maximum $\sigma_*$; hence $C_{i,v}\to+\infty$ as $\sigma\uparrow\sigma_*$ and $C_{i,v}\to-\infty$ as $\sigma\downarrow\sigma_*$. This is not a fixed-$Q$ or fixed-$\Phi_H$ heat capacity (both $Q$ and $\Phi_H$ change along this path); the canonical fixed-$Q$/fixed-$\Phi_H$ capacity on the separation family is (25).

## 7. Near-merger, large-separation and extremal asymptotics

The archived m7 near-merger expansions (25)–(32) are input and are not repeated as new. The following expansions of the **new response functions** and the large-separation/extremal regimes are proved here.

**Theorem 6 (asymptotic laws, (P)+(C)).** Fix $m_1,m_2>0$, $j\ne i$.

1. **Near-merger $d\to0^+$ at fixed $\sigma\in(0,1]$.**
$$\boxed{\ \eta(d)=1+\frac{d}{2\sigma M}-\frac{d^2}{4\sigma^2M^2}
+\frac{d^3}{8\sigma^3M^3}+O(d^4),\ } \tag{53}$$
$$\boxed{\ I(d)=\frac d4-\frac{m_1^2+m_1m_2+m_2^2}{16m_1m_2\sigma M}\,d^2+O(d^3),\ } \tag{54}$$
$$\boxed{\ \frac{T_{H,1}}{T_{H,2}}=1+\frac{m_2-m_1}{2\sigma m_1m_2}\,d+O(d^2),\ } \tag{55}$$
and $C_i^{(Q,\Phi)}(d)=-S_i(d)$ has the archived m7 expansion of $S_i$ (with leading $-S_i(0)=-\pi m_iM(1+\sigma)^2$).

2. **Large separation $d\to\infty$ at fixed $\sigma\in(0,1]$.**
$$\boxed{\begin{aligned}
P&=\frac{\sigma^2m_1m_2}{d^2}\left[1-\frac{2\sigma M}{d}+\frac{4\sigma^2M^2}{d^2}+O(d^{-3})\right],\\
W&=\frac{\sigma^2m_1m_2}{d}\left[1-\frac{2\sigma M}{d}
+\frac{4\sigma^2(m_1^2+m_1m_2+m_2^2)}{d^2}+O(d^{-3})\right],\\
\ell&=d-\frac{4\sigma^2m_1m_2}{d}+\frac{8\sigma^3Mm_1m_2}{d^2}+O(d^{-3}),\\
\eta&=2-\frac{2\sigma M}{d}+\frac{4\sigma^2M^2}{d^2}+O(d^{-3}),
\end{aligned}} \tag{56}$$
$$\boxed{\begin{aligned}
S_i&=\pi m_i^2(1+\sigma)^2\left[1+\frac{2\sigma m_j}{d}
-\frac{4\sigma^2m_im_j}{d^2}+O(d^{-3})\right],\\
T_{H,i}&=\frac{\sigma}{2\pi m_i(1+\sigma)^2}\left[1-\frac{2\sigma m_j}{d}
+\frac{4\sigma^2m_jM}{d^2}+O(d^{-3})\right],\\
I(d)&=I(\infty)-\frac{2\sigma^2m_1m_2}{d}
+\frac{3\sigma^3Mm_1m_2}{d^2}+O(d^{-3}),\\
\mathcal M^2(d)&=m_1^2+m_2^2+\frac{2\sigma Mm_1m_2}{d}
-\frac{4\sigma^2m_1m_2(m_1^2+m_2^2)}{d^2}+O(d^{-3}).
\end{aligned}} \tag{57}$$

3. **Extremal limit $\sigma\to0^+$ at fixed $d>0$ (hence $|v|\to1^-$).**
$$\boxed{\begin{aligned}
P&=\frac{m_1m_2}{d^2}\,\sigma^2\left[1-\frac{2M}{d}\sigma+O(\sigma^2)\right],\\
W&=\frac{m_1m_2}{d}\,\sigma^2\left[1-\frac{2M}{d}\sigma+O(\sigma^2)\right],\\
\ell&=d-\frac{4m_1m_2}{d}\,\sigma^2+\frac{8Mm_1m_2}{d^2}\,\sigma^3+O(\sigma^4),\\
\eta&=2-\frac{2M}{d}\sigma+\frac{4M^2}{d^2}\sigma^2+O(\sigma^3),
\end{aligned}} \tag{58}$$
$$\boxed{\begin{aligned}
S_i&=\pi m_i^2+2\pi m_i^2\left(1+\frac{m_j}{d}\right)\sigma+O(\sigma^2),\\
T_{H,i}&=\frac{\sigma}{2\pi m_i}-\frac{\sigma^2}{\pi m_i}\left(1+\frac{m_j}{d}\right)+O(\sigma^3),\\
I(d)&=\sigma\,\frac M2\,\mathcal H\!\left(\frac{m_1}{M}\right)
-\frac{2m_1m_2}{d}\,\sigma^2+O(\sigma^3).
\end{aligned}} \tag{59}$$
In addition the maximum strut work obeys
$$\boxed{\ \max_{d>0}W(d;\sigma)=\frac{\sigma m_1m_2}{2(M+2\sqrt{m_1m_2})}=O(\sigma),\qquad
d_*=2\sigma\sqrt{m_1m_2}=O(\sigma),\ } \tag{60}$$
whereas at fixed $d>0$, $W=O(\sigma^2)$. Thus the extremal limit of the $d$-maximized strut work is linear in $\sigma$ and is not obtained by setting $\sigma=0$ at fixed $d$; the extremal boundary layer is $d=O(\sigma)$. Finally, the total entropy deficit tends to a finite nonzero value:
$$\boxed{\ \lim_{\sigma\to0^+}\bigl[S_{\rm tot}(0)-S_{\rm tot}(d)\bigr]
=\lim_{\sigma\to0^+}\frac{2\pi(1+\sigma)^2m_1m_2\,d(d+\sigma M)}{K_\sigma}
=2\pi m_1m_2.\ } \tag{61}$$

**Proof.** All series are obtained by expanding the exact expressions (A1)–(A3), (29), (32), (37) and (5) in the indicated regimes; the coefficient identities are checked symbolically in `verify.py`. For illustration, (53) follows from
$$\eta=\frac{2(d+\sigma M)}{d+2\sigma M}
=\left(1+\frac{d}{\sigma M}\right)\left(1+\frac{d}{2\sigma M}\right)^{-1},
$$
whose geometric expansion is (53). For (54), expand the logarithms in (32) around $d=0$; for (56)–(57), set $x=1/d$ and use the geometric series $(1+2\sigma Mx+4\sigma^2m_1m_2x^2)^{-1}$ and $\ln(1+2\sigma ax)=\sum_{n\ge1}(-1)^{n+1}(2\sigma a)^nx^n/n$; for (58)–(59), expand in $\sigma$ at fixed $d$. Formula (60) is (37); formula (61) is the archived area-deficit formula rewritten using $S_{\rm tot}=A_{\rm tot}/4$. $\square$

## 8. Scope, limitations and non-claims

- **Restricted charged family.** Every statement concerns the one-parameter Harrison deformation of the neutral two-rod seed with a common charge-to-mass ratio $q_1/m_1=q_2/m_2=v$. It does not cover arbitrary independent horizon charges $(q_1,q_2)$ or general charged static two-black-hole solutions.
- **Static strut space-time.** The family is static and axisymmetric with a conical strut on the gap axis; it is not a radiative binary, not an initial-data or merger evolution, and no dynamical claim is made. The strut pressure $P>0$ persists for every finite $\sigma>0$; it vanishes only in the extremal limit $\sigma\to0$.
- **Algebraic dictionary, not geometric duality.** Proposition 1 identifies thermodynamic functions of the charged solution with prefactored neutral two-rod functions at $u=d/\sigma$. It is not an isometry or a solution-generating map between the charged and neutral metrics; no such geometric claim is made.
- **Heat capacities.** The exact identity $C_i^{(Q,\Phi)}=-S_i$ holds on the separation family at fixed physical masses $m_1,m_2$ and fixed $v$ (where both $Q$ and $\Phi_H$ are constant). The charge-direction quantity (52) is explicitly path-dependent and is not identified with a standard fixed-charge or fixed-potential heat capacity.
- **Temperature maximum.** The unique maximizing $\sigma_*\in(0,1)$ is characterized exactly as the unique root of the cubic (51); no closed radical formula is needed or claimed. Its existence/uniqueness is proved analytically, not inferred numerically.
- **Extremal boundary.** The limit $\sigma\to0^+$ is the boundary of the family (extremal Majumdar–Papapetrou limit of m7). Limits at fixed $d$ and after maximizing over $d$ do not commute (eq. (60)); the boundary-layer statements are given only in the orders displayed.
- **Literature and priority.** No literature-priority claim is made. Classical names (Harrison transformation, Majumdar–Papapetrou) and all archived formulas are taken from the listed archived reports; no new external theorem is used.

## 9. Verification summary

`verify.py` is deterministic (SymPy exact algebra plus fixed 80-digit `mpmath` evaluations; no network, randomness or clock dependence). It checks:

1. the effective-separation dictionary (3), including all prefactors and $d-\ell=4W$;
2. the normalized deficit law (5), derivatives (6), endpoints (7), exact gaps (9), individual gaps (12) and all signs/limits;
3. every derivative formula and complete-monotonicity/log-convexity identity in (13)–(23);
4. heat capacities (25)–(26), first-law splits (27)–(28), pressure response (29)–(30), work integral (32)–(35);
5. sharp extrema (36)–(39), charge-response formulas (40)–(47), susceptibility (48)–(49), temperature cubic (50)–(51) and its uniqueness root numerically at sample parameters;
6. all asymptotic coefficients in (53)–(59) and limits (60)–(61);
7. high-precision evaluations of representative identities and series ratios at several unequal/equal mass and charge parameter points.

The saved output is `verify_output.txt` and ends with `ALL CHECKS PASSED`.
