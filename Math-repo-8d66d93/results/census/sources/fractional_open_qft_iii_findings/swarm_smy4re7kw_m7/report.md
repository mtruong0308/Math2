# Exactly solvable fractional $O(N)$ $\Phi^4$ model at large $N$: fractional phase diagram, non-clustering, and algebraic clustering without an OS spectral gap

**Member `m7`, direction `d4` (B3), swarm `smy4re7kw`.**
All exact statements below are labelled as *unconditional* (about explicitly defined finite-volume measures or explicit infinite-volume Gaussian measures) or as *conditional on the standard large-$N$ limit (LN)*. No statement is made about the scalar DGR fractional $\Phi^4_3$ measure, about $O(3)$ rotation invariance, about DGR clustering/mass gap, or about an interacting local stress tensor. This report addresses the B3 question by solving exactly a fractional $\Phi^4$ model with a genuinely fractional kinetic operator: its phase coexistence, its non-clustering symmetric broken state, its clustering pure states, and its algebraic clustering without an OS spectral gap in the massive symmetric phase.

---

## 0. Summary of results

Consider on a three-dimensional torus $\Lambda=\mathbb Z_L^3$ the $O(N)$-invariant lattice spectral fractional $\Phi^4$ model with action
$$
S_{N,\Lambda}(\varphi)
 =\frac12\sum_{x,y\in\Lambda}\varphi_x\!\cdot\!(L_s+m_0^2 I)_{xy}\,\varphi_y
  +\frac{\lambda}{4N}\sum_{x\in\Lambda}|\varphi_x|^4,
\qquad \lambda>0,\quad m_0^2\in\mathbb R,\quad N\ge1,
\tag{0.1}
$$
where $L_s=(-\Delta_\Lambda)^s$ is the spectral fractional Laplacian with symbol
$$
\lambda_s(k):=\Bigl(4\sum_{j=1}^3\sin^2(k_j/2)\Bigr)^{s},\qquad k\in\mathcal B_L:=\frac{2\pi}{L}\mathbb Z_L^3 ,
\tag{0.2}
$$
and $0<s\le1$. The same symbol occurs in the DGR lattice measure (normalisation/convention differences only); cf. archives `smy4920nh/m3`, `smy4pcj4c/m3`. For $N=1$ (0.1) is the lattice spectral fractional $\phi^4_3$ model itself. The new results are:

1. **Exact finite-$N$ structures** (unconditional): the finite-volume finite-$N$ measure is invariant under translations, $B_3$ and $O(N)$, is reflection positive in all coordinate hyperplanes for $0<s\le1$, has quartic exponential moments (for small enough weight), and obeys the exact Schwinger–Dyson identity (1.3).
2. **Exact large-distance and small-mass asymptotics of the fractional propagators** (unconditional): for $0<s<1$ the massive propagator decays *algebraically*,
   $G_m(x)=K_{3,s}(m^2)^{-2}|x|^{-(3+2s)}(1+o(1))$ with $K_{3,s}=4^s s\,\Gamma(\frac32+s)/(\pi^{3/2}\Gamma(1-s))$; the critical propagator is
   $G_0(x)=c_{3,s}|x|^{2s-3}(1+o(1))$ with $c_{3,s}=\Gamma(\frac32-s)/(4^s\pi^{3/2}\Gamma(s))$.
   The small-mass function $I(m)=\int_{\mathcal B}\frac{d^3k}{(2\pi)^3}[\lambda_s(k)(\lambda_s(k)+m^2)]^{-1}$ satisfies
   $$
   I(m)=J_s\,m^{-\gamma}(1+o(1))+O(1),\qquad \gamma:=4-\frac3s\in(0,1),\quad
   J_s=\frac{1}{4\pi s\,\sin\!\bigl(\pi(\frac{3}{2s}-1)\bigr)}>0
   \qquad(\tfrac34<s<1),
   \tag{0.3}
   $$
   with the marginal case $s=\frac34$ giving $I(m)=\frac{2}{3\pi^2}\log(1/m)+O(1)$, the mean-field case $0<s<\frac34$ giving $I(m)\to I(0)<\infty$, and $s=1$ giving $I(m)=\frac1{4\pi m}+O(1)$.
3. **Large-$N$ closure and exact phase diagram** (conditional on the standard large-$N$ factorization (LN) of §3): the translation-invariant $O(N)$-symmetric two-point function of the $N=\infty$ model is $C^{ab}(x-y)=\delta^{ab}C(x-y)$ with
   $$
   C(x)=v^2+G_m(x),\qquad m^2=m_0^2+\lambda C(0),
   \tag{0.4}
   $$
   where either $v=0$, $m>0$ and $m^2=m_0^2+\lambda G_m(0)$ (symmetric phase), or $m=0$ and
   $$
   v^2=-\frac{m_0^2+\lambda G_s(0)}{\lambda}\ \ge 0 \qquad\text{(broken phase)},\qquad G_s(0):=G_0(0)=A_{3,s}.
   \tag{0.5}
   $$
   Thus the critical point is at
   $$
   m_{0,c}^2=-\lambda G_s(0)=-\lambda A_{3,s},\qquad
   A_{3,s}=\int_{[-\pi,\pi]^3}\frac{d^3k}{(2\pi)^3}\frac1{\lambda_s(k)},
   \tag{0.6}
   $$
   finite iff $0<s<\frac32$ in $d=3$. The phase diagram is: symmetric massive ($m_{0}^2>m_{0,c}^2$), critical massless ($m_0^2=m_{0,c}^2$), broken ($m_0^2<m_{0,c}^2$).
4. **Exact critical behaviour at $N=\infty$**: with $a:=m_0^2-m_{0,c}^2=m_0^2+\lambda G_s(0)$, as $a\downarrow0$,
   $$
   m^2\sim\begin{cases}
   \dfrac{a}{1+\lambda I(0)}, & 0<s<\frac34,\\[1.2ex]
   \dfrac{3\pi^2 a}{2\lambda\log(1/m)}\ \sim\ \dfrac{3\pi^2a}{\lambda\log(1/a)}, & s=\frac34,\\[1.2ex]
   \Bigl(\dfrac{a}{\lambda J_s}\Bigr)^{\frac{2s}{3-2s}}, & \frac34<s\le1,
   \end{cases}
   \qquad
   \chi=\frac1{m^2},\qquad \xi:=m^{-1/s},
   \tag{0.7}
   $$
   giving the exact large-$N$ exponents in the DGR window $\frac34<s\le1$:
   $$
   \gamma=\frac{2s}{3-2s},\qquad \eta=2-2s,\qquad \nu_\xi=\frac1{3-2s},\qquad \beta_{\rm op}=\frac12,\qquad
   \delta=\frac{3+2s}{3-2s},\qquad \alpha=\frac{3-4s}{3-2s},
   \tag{0.8}
   $$
   with $\gamma=\nu_\xi(2-\eta)$ and all scaling relations exact. At $s=1$: $\gamma=2,\eta=0,\nu_\xi=1,\beta_{\rm op}=1/2,\delta=5,\alpha=-1$. The mean-field threshold is $s=d/4=3/4$; the upper threshold is $s=d/2=3/2$; hence in $d=3$ the intersection of the reflection-positivity window $0<s\le1$ with the non-mean-field window $s>\frac34$ is exactly the DGR window $(\frac34,1]$.
5. **Clustering, non-clustering, and no spectral gap** (unconditional for the explicit Gaussian measures, and for the large-$N$ limits under (LN)):
   - In the symmetric massive phase the $N=\infty$ state is a Gaussian field $\gamma_m$ with covariance $\delta^{ab}G_m$; it clusters, with the exact algebraic tail in (2.4), and the continuum two-point function has an explicit positive Källén–Lehmann spectral density whose support reaches zero; hence **the OS spectral gap is zero**, and there is no exponential clustering. At $s=1$ the tail becomes exponential and at zero transverse momentum the spectral density collapses to the atom $\delta(E-m)/(2m)$ at $E=m$; the gap is $m$. Thus algebraic clustering without an OS spectral gap is sharp for $0<s<1$.
   - In the broken phase the symmetric $N=\infty$ state is the Gaussian field $\gamma_v$ with covariance $\delta^{ab}(v^2+G_0(x-y))$ (a constant random mode plus the massless fractional field). Since $G_0(x)\sim c_{3,s}|x|^{2s-3}\to0$ and $v^2>0$,
     $$
     \langle\varphi^a_x\varphi^b_y\rangle-\langle\varphi^a_x\rangle\langle\varphi^b_y\rangle
     =\delta^{ab}\bigl(v^2+G_0(x-y)\bigr)\longrightarrow \delta^{ab}v^2\ne0,
     \tag{0.9}
     $$
     so the symmetric state **fails clustering**. Pure states with $\langle\varphi^a_x\rangle=\sqrt N v\,u^a$ ($u\in S^{N-1}$) have connected correlations decaying to $0$, and are distinct states labelled by $u$; the symmetric state is their average. Thus non-clustering here is non-ergodicity / symmetry breaking, not failure of the pure-state correlation decay.
6. **Scope relative to DGR**: the $N=\infty$ limit is Gaussian and therefore **does not satisfy** the DGR quartic exponential bound (a non-degenerate Gaussian violates it; `smy4920nh/m7`, `smy4pcj4c/m7`). The finite-$N$ finite-volume measures are non-Gaussian and do satisfy a DGR-type quartic exponential bound for some $\theta>0$ on each finite lattice (Proposition 1.1). Thus this is an exactly solvable fractional $\Phi^4$ model exhibiting the phase/coexistence mechanism; it is not a counterexample inside the scalar DGR tail class and it makes no claim about DGR.

---

## 1. Finite-$N$ model: exact finite-volume statements (unconditional)

Let $\Lambda=\mathbb Z_L^3$ and $L_s$ be the spectral fractional Laplacian on $\Lambda$, diagonal in Fourier,
$(L_sf)\hat{\ }(k)=\lambda_s(k)\hat f(k)$, $\lambda_s$ as in (0.2), with $\lambda_s(0)=0$ and $\lambda_s(k)>0$ for $k\ne0$. For $N\ge1$,
$$
d\mu_{N,\Lambda}(\varphi)=\frac1{Z_{N,\Lambda}}
 e^{-S_{N,\Lambda}(\varphi)}\prod_{x\in\Lambda}\prod_{a=1}^N d\varphi_x^a ,
\qquad |\varphi_x|^2:=\sum_{a=1}^N(\varphi_x^a)^2 .
\tag{1.1}
$$

### Proposition 1.1 (finite-volume exact properties)
*For every finite $\Lambda$, every $m_0^2\in\mathbb R$, every $\lambda>0$, every $N\ge1$ and $0<s\le1$, the measure (1.1) is well defined and:*
(a) *invariant under translations, under the hyperoctahedral group $B_3$, and under $O(N)\times\{\pm1\}$;*
(b) *reflection positive in all coordinate hyperplanes for $0<s\le1$ (with the bond-centred reflection on an even torus);*
(c) *has quartic exponential moments: there exists $\theta_0>0$ (for instance $\theta_0<\lambda/(4N)$ for the weight $\sum_x|\varphi_x|^4$) such that*
$$
\int \exp\Bigl(\theta_0\sum_{x\in\Lambda}|\varphi_x|^4\Bigr)\,d\mu_{N,\Lambda}(\varphi)<\infty,
\tag{1.2}
$$
*and more generally all weighted polynomial moments of sufficiently small exponential order are finite.*

**Proof.** Well-definedness follows because $\frac{\lambda}{4N}\sum_x|\varphi_x|^4$ dominates any quadratic term at infinity. Symmetries are immediate from the invariance of $\lambda_s(k)$ under translations, $B_3$ and $O(N)$-rotations of the field. Reflection positivity: the Gaussian part with symbol $\lambda_s(k)+m_0^2$ is reflection positive in every coordinate hyperplane for $0<s\le1$ (prior `smy45encj/m1`, `smy45encj/m8`; lattice version `smy4920nh/m3`, `smy4920nh/m8`); the on-site quartic density is of the factorised form $e^{-V_+-\theta V_+}$ with $V_+\ge0$ in the half-space algebra, so the positive congruence lemma (`smy4920nh/m8`) gives RP of the interacting measure; simultaneously this is the same factorization argument as in the DGR finite-volume RP theorem (`smy45encj/m1`, `smy4920nh/m3`). (c) is immediate: $\exp(\theta_0\sum|\varphi|^4-\frac{\lambda}{4N}\sum|\varphi|^4)$ is bounded if $\theta_0<\lambda/(4N)$, and the remaining Gaussian integral is finite. $\square$

### Proposition 1.2 (exact finite-$N$ Schwinger–Dyson identity)
*For all $x,z\in\Lambda$ and $a,b\in\{1,\dots,N\}$,*
$$
\sum_{y\in\Lambda}(L_s+m_0^2)_{xy}\,\bigl\langle\varphi^a_y\varphi^b_z\bigr\rangle
 +\frac{\lambda}{N}\bigl\langle|\varphi_x|^2\varphi^a_x\varphi^b_z\bigr\rangle
 =\delta^{ab}\delta_{xz}.
\tag{1.3}
$$
*If in addition the finite-volume measure is reflection/rotation invariant, then $\langle\varphi_x^a\varphi_z^b\rangle=\delta^{ab}C_\Lambda(x-z)$ with $C_\Lambda(-y)=C_\Lambda(y)$.*

**Proof.** Integrate $\partial_{\varphi_x^a}\bigl(\varphi_z^b e^{-S_{N,\Lambda}}\bigr)=0$ over $\mathbb R^{N|\Lambda|}$. Since $\partial_{\varphi_x^a}S=(L_s+m_0^2)_{xy}\varphi_y^a+\frac{\lambda}{N}|\varphi_x|^2\varphi_x^a$, (1.3) follows. $\square$

(The $N=\infty$ closure of §3 uses only (1.3) and the standard leading-$N$ factorization (LN).)

---

## 2. Fractional propagators: exact asymptotic lemmas (unconditional)

For $m>0$ define
$$
G_m(x):=\int_{[-\pi,\pi]^3}\frac{d^3k}{(2\pi)^3}\,\frac{e^{ik\cdot x}}{\lambda_s(k)+m^2},
\qquad
G_0(x):=\int_{[-\pi,\pi]^3}\frac{d^3k}{(2\pi)^3}\,\frac{e^{ik\cdot x}}{\lambda_s(k)},
\tag{2.1}
$$
where $G_0$ is defined for $0<s<\frac32$ (then the integral converges at $k=0$; at $x=0$ it equals $A_{3,s}$). Set
$$
I(m):=\int_{[-\pi,\pi]^3}\frac{d^3k}{(2\pi)^3}\,\frac{1}{\lambda_s(k)(\lambda_s(k)+m^2)},\qquad m>0.
\tag{2.2}
$$
For $m>0$ the identity
$$
G_0(0)-G_m(0)=m^2I(m)
\tag{2.3}
$$
is immediate from $(\lambda_s+m^2)^{-1}=\lambda_s^{-1}-m^2[\lambda_s(\lambda_s+m^2)]^{-1}$.

### Lemma 2.1 (UV/infrared finiteness of $G_s(0)$)
*In $d=3$, $G_0(0)=A_{3,s}:=\int_{[-\pi,\pi]^3}\frac{d^3k}{(2\pi)^3}\lambda_s(k)^{-1}$ is finite for $0<s<\frac32$ and diverges at $s=\frac32$. At $s=1$, $A_{3,1}=\frac12W_3\approx0.2527310099$, where $W_3$ is the Watson integral (`smy4920nh/m6`, (4.12)–(4.13)).*

**Proof.** Near $k=0$, $\lambda_s(k)\sim|k|^{2s}$, and $\int_0^\delta r^{2-2s}\,dr<\infty$ iff $s<\frac32$; away from $k=0$, $\lambda_s$ is continuous and positive. At $s=\frac32$ the integral is logarithmically divergent; for $s>\frac32$ it diverges at $k=0$. $\square$

### Lemma 2.2 (massive algebraic tail, $0<s<1$)
*For $0<s<1$, $m>0$, and $d=3$, as $|x|\to\infty$ (on the lattice or in the continuum),*
$$
G_m(x)=\frac{K_{3,s}}{(m^2)^2}\,|x|^{-(3+2s)}\bigl(1+O(|x|^{-2s})\bigr)
\quad\text{on the lattice, and}\quad
G_m(x)=\frac{K_{3,s}}{(m^2)^2}|x|^{-(3+2s)}+O(|x|^{-3-4s})+O(|x|^{-5-2s})
\tag{2.4}
$$
*in the continuum, with*
$$
K_{3,s}:=\frac{4^s\,s\,\Gamma(\frac32+s)}{\pi^{3/2}\,\Gamma(1-s)}>0.
\tag{2.5}
$$
*At $s=1$, $G_1(r)=e^{-mr}/(4\pi r)$ decays exponentially and the algebraic coefficient vanishes ($K_{3,1}=0$).*

**Proof.** This is the same mechanism as in the archived free massive covariance `smy4pcj4c/m1` (eqs. (0.5),(3.2)). We recall the computation for completeness. On the continuum,
$G_m(x)=\int_{\mathbb R^3}\frac{d^3p}{(2\pi)^3} e^{ipx}/(|p|^{2s}+m^2)$. Near $p=0$,
$1/(|p|^{2s}+m^2)=m^{-2}-m^{-4}|p|^{2s}+O(|p|^{4s})$; the constant term has Fourier transform $m^{-2}\delta(x)$, which vanishes for $x\ne0$. The Riesz distributional Fourier transform of $|p|^{2s}$ is, with $\alpha=-s$ in
$\mathcal F^{-1}[|p|^{-2\alpha}]=\Gamma(\frac32-\alpha)/(4^\alpha\pi^{3/2}\Gamma(\alpha))|x|^{-3+2\alpha}$,
$$
\mathcal F^{-1}[|p|^{2s}]
 =\frac{\Gamma(\frac32+s)}{4^{-s}\pi^{3/2}\Gamma(-s)}|x|^{-3-2s}
 =-\frac{4^s s\,\Gamma(\frac32+s)}{\pi^{3/2}\Gamma(1-s)}|x|^{-3-2s}
 =-K_{3,s}|x|^{-3-2s}.
\tag{2.6}
$$
Multiplying by $-m^{-4}$ gives the positive leading term in (2.4). The next terms give $|x|^{-3-4s}$ (from $(|p|^{2s})^2$) and $|x|^{-5-2s}$ (from the lattice/continuum correction $\lambda_s(p)=|p|^{2s}+O(|p|^{2s+2})$); for $0<s<1$ the larger remainder is $|x|^{-3-4s}$. On the lattice, $\lambda_s(k)=|k|^{2s}+O(|k|^{2s+2})$ near zero, so the same leading coefficient $K_{3,s}$ results and the remainder is $O(|x|^{-2s})$ relatively. $\square$

### Lemma 2.3 (critical tail)
*For $0<s<\frac32$, as $|x|\to\infty$,*
$$
G_0(x)=c_{3,s}\,|x|^{2s-3}\bigl(1+o(1)\bigr),\qquad
c_{3,s}=\frac{\Gamma(\frac32-s)}{4^s\pi^{3/2}\Gamma(s)}>0 .
\tag{2.7}
$$
**Proof.** Dominated convergence reduces to the small-momentum symbol $\lambda_s(p)\sim|p|^{2s}$; the Riesz Fourier transform of $|p|^{-2s}$ is the classical formula (prior `smy4920nh/m6` §4, `smy4pcj4c/m1`). $\square$

### Lemma 2.4 (small-mass asymptotics of $I(m)$)
*In $d=3$:*
(i) *for $\frac34<s<1$,*
$$
I(m)=J_s\,m^{\frac3s-4}+O(1),\qquad m\downarrow0,
\qquad J_s=\frac{1}{4\pi s\,\sin\!\bigl(\pi(\frac{3}{2s}-1)\bigr)};
\tag{2.8}
$$
(ii) *at $s=\frac34$,*
$$
I(m)=\frac{2}{3\pi^2}\log(1/m)+O(1);
\tag{2.9}
$$
(iii) *for $0<s<\frac34$, $I(m)\to I(0)=\int_{[-\pi,\pi]^3}\frac{d^3k}{(2\pi)^3}\lambda_s(k)^{-2}<\infty$;*
(iv) *at $s=1$, $I(m)=\frac{1}{4\pi m}+O(1)$.*

Consequently, by (2.3),
$$
G_0(0)-G_m(0)=\begin{cases}
J_s\,m^{\frac3s-2}+O(m^2), & \frac34<s<1,\\[1ex]
\dfrac{2}{3\pi^2}m^2\log\frac1m+O(m^2), & s=\frac34,\\[1ex]
O(m^2), & 0<s<\frac34,\\[1ex]
\dfrac{m}{4\pi}+O(m^2), & s=1.
\end{cases}
\tag{2.10}
$$

**Proof.** (i) Split $I(m)=\int_{|k|<\delta}+\int_{|k|>\delta}$. The outer integral converges to $\int_{|k|>\delta}\lambda_s(k)^{-2}/(2\pi)^3$ because $\lambda_s$ is bounded below there. On $|k|<\delta$, write $\lambda_s(k)=|k|^{2s}(1+r(k))$ with $r(k)=O(|k|^2)$. Then
$$
\frac{1}{\lambda_s(\lambda_s+m^2)}-\frac{1}{|k|^{2s}(|k|^{2s}+m^2)}
 =O\!\left(\frac{|k|^2}{|k|^{2s}(|k|^{2s}+m^2)}\right),
$$
whose integral over $|k|<\delta$ is $O(m^{5/s-4})\to0$ for $s<1$ (one verifies the exponent by the substitution $k=m^{1/s}y$; the scaling exponent is $5/s-4>0$ for $0<s<1$). Hence
$$
I(m)=\int_{|k|<\delta}\frac{d^3k}{(2\pi)^3}\frac{1}{|k|^{2s}(|k|^{2s}+m^2)}+C_\delta+o(1).
$$
Substituting $k=m^{1/s}y$ gives the first term $=m^{3/s-4}\int_{|y|<\delta m^{-1/s}}\frac{d^3y}{(2\pi)^3}\frac{1}{|y|^{2s}(|y|^{2s}+1)}$. The full integral over $\mathbb R^3$ converges iff $\frac34<s<\frac32$ (at $|y|\to\infty$ the integrand behaves as $|y|^{-4s}$, and $\int^\infty |y|^{2-4s}d|y|$ converges iff $4s>3$); therefore dominated convergence gives $m^{3/s-4}J_s+O(1)$. The value is computed by the radial substitution $u=r^{2s}$:
$$
J_s=\frac{1}{2\pi^2}\int_0^\infty\frac{r^{2-2s}}{r^{2s}+1}\,dr
 =\frac{1}{4\pi^2s}\int_0^\infty\frac{u^{\frac{3}{2s}-2}}{1+u}\,du
 =\frac{1}{4\pi^2s}\cdot\frac{\pi}{\sin(\pi(\frac{3}{2s}-1))}
 =\frac{1}{4\pi s\,\sin(\pi(\frac{3}{2s}-1))},
$$
using $\int_0^\infty u^{a-1}/(1+u)du=\pi/\sin(\pi a)$ with $a=\frac{3}{2s}-1\in(0,1)$.
(ii) At $s=\frac34$ the same scaling integral diverges logarithmically at $|y|\to\infty$; truncating at $|y|\leq\delta m^{-1/s}=\delta m^{-4/3}$ gives $\frac{1}{2\pi^2}\int^{R}\frac{dr}{r}$ up to lower-order terms with $R\propto m^{-4/3}$, hence $\frac{2}{3\pi^2}\log(1/m)+O(1)$. (iii) The integral $\int_{[-\pi,\pi]^3}\lambda_s^{-2}$ converges near $k=0$ iff $4s<3$; dominated convergence then gives $I(m)\to I(0)$ (the local contribution of the scaling region vanishes like $m^{3/s-4}\to0$). (iv) At $s=1$, $\lambda_1(k)=|k|^2+O(|k|^4)$ near zero and $\int_{|k|<\delta}\frac{d^3k}{(2\pi)^3}\frac{1}{|k|^2(|k|^2+m^2)}=\frac{1}{2\pi^2}\int_0^\delta \frac{dr}{r^2+m^2}=\frac{1}{4\pi m}+O(1)$; the region $|k|>\delta$ contributes $O(1)$. $\square$

---

## 3. The large-$N$ limit: closure and exact phase diagram

We state the standard large-$N$ hypothesis explicitly and separate it from the exact algebra.

### Hypothesis (LN) (standard large-$N$ limit)
Let $\Lambda$ and $s\in(0,1]$ be fixed (or let $\Lambda$ tend to $\mathbb Z^3$ first). Assume that along a sequence $N\to\infty$ the finite-volume measures (1.1) have translation- and $O(N)$-invariant limiting Schwinger functions with two-point functions
$$
\bigl\langle\varphi_x^a\varphi_z^b\bigr\rangle_{N,\infty}=\delta^{ab}C(x-z),
\tag{3.1}
$$
and that the leading large-$N$ factorization holds at coincident points:
$$
\frac1N\bigl\langle|\varphi_x|^2\varphi_x^a\varphi_z^b\bigr\rangle_{N,\infty}
\longrightarrow C(0)\,\delta^{ab}C(x-z)
\qquad (N\to\infty),
\tag{3.2}
$$
where $C(0)=\lim_{N\to\infty}\frac1N\langle|\varphi_x|^2\rangle_{N,\infty}$. (This is the standard $O(N)$ large-$N$ saddle/factorization; the leading large-$N$ limiting Schwinger functions are Gaussian with covariance $C$.)

### Theorem 3.1 (closure of the Schwinger–Dyson equation at $N=\infty$)
*Under (LN), for every translation-invariant limit the covariance $C$ obeys:*
$$
C(x)=v^2+G_m(x),\qquad v^2\ge0,\qquad m^2=m_0^2+\lambda C(0)=m_0^2+\lambda\bigl(v^2+G_m(0)\bigr),
\tag{3.3}
$$
*where $v^2=\lim_{|x|\to\infty}C(x)$ (the zero-momentum condensate) and $m\ge0$; equivalently in Fourier for $k\ne0$,*
$$
\widehat C(k)=\frac{1}{\lambda_s(k)+m^2}.
\tag{3.4}
$$
*In addition:*
- *if $m>0$ then $v=0$ and $m^2=m_0^2+\lambda G_m(0)$;*
- *if $m=0$ then $v^2=-(m_0^2+\lambda G_s(0))/\lambda\ge0$, so $m_0^2\le -\lambda G_s(0)$.*

**Proof.** Insert (3.1)–(3.2) into (1.3):
$$
\delta^{ab}\sum_y(L_s+m_0^2)_{xy}C(y-z)
 +\lambda C(0)\,\delta^{ab}C(x-z)=\delta^{ab}\delta_{xz},
$$
i.e. the translation-invariant distributional equation
$$
(L_s+m_0^2+\lambda C(0))\,C=\delta_0 .
\tag{3.5}
$$
Put $m^2:=m_0^2+\lambda C(0)\ge0$. Distributionally, $\widehat C(k)=v^2(2\pi)^3\delta_0(k)+\widehat G_m(k)$, and (3.5) reads $(\lambda_s(k)+m^2)\widehat C(k)=1$; equivalently, subtracting the constant part (or testing against mean-zero functions), $(\lambda_s(k)+m^2)\widehat C(k)=1$ for $k\ne0$, which is (3.4). Undoing the Fourier transform gives $C(x)=v^2+G_m(x)$; in particular $C(0)=v^2+G_m(0)$ and $m^2=m_0^2+\lambda(v^2+G_m(0))$ is (3.3). Comparing the coefficient of the delta function $\delta_0(k)$ in the distributional equation gives $m^2 v^2(2\pi)^3\delta_0=0$. If $m>0$ this forces $v=0$ and hence $m^2=m_0^2+\lambda G_m(0)$. If $m=0$ the $k=0$ equation is singular and does not determine the condensate; the condensate $v^2$ is fixed by the $m=0$ case of (3.3): $0=m_0^2+\lambda(v^2+G_0(0))$, giving the stated formula. $\square$

### Corollary 3.2 (exact phase diagram)
*Under (LN) and in the infinite-volume limit, put*
$$
a:=m_0^2+\lambda G_s(0)=m_0^2-m_{0,c}^2 .
\tag{3.6}
$$
*Assume $0<s<\frac32$ so that $G_s(0)=A_{3,s}<\infty$ (Lemma 2.1). Then:*
(a) **Symmetric massive phase**, $a>0$: *there is a unique $m=m_*(a)>0$ satisfying $a=m^2(1+\lambda I(m))$, and the limit has $v=0$, $C^{ab}(x)=\delta^{ab}G_m(x)$.*
(b) **Critical point**, $a=0$: *the limit has $v=0$, $m=0$, $C^{ab}(x)=\delta^{ab}G_0(x)$.*
(c) **Broken phase**, $a<0$: *there is no $m>0$ solution; the limit has $m=0$, $v^2=-a/\lambda>0$, and $C^{ab}(x)=\delta^{ab}(v^2+G_0(x))$.*

**Proof.** By (3.3), in the symmetric case $v=0$ we need $m^2=m_0^2+\lambda G_m(0)$, equivalently (using (2.3)) $a=m^2+\lambda m^2I(m)=:F(m)$. One computes
$$
F'(m)=2m\Bigl(1+\lambda\int_{\mathcal B}\frac{d^3k}{(2\pi)^3}\frac{1}{(\lambda_s(k)+m^2)^2}\Bigr)>0,
\tag{3.7}
$$
so $F$ is strictly increasing. For $0<s<\frac32$, $F(0^+)=0$ (for $\frac34\le s<1$ use (2.8)-(2.9); for $s<\frac34$ use (iii); at $s=1$ $F\sim m^2+\lambda m/(4\pi)$), and $F(m)\to\infty$ as $m\to\infty$. Hence for $a>0$ there is exactly one solution. If $a>0$ no $m=0$ solution is possible since $m^2=m_0^2+\lambda(v^2+G_s(0))=a+\lambda v^2>0$. If $a=0$, $m=0,v=0$ solves (3.3); $m>0$ would require $a=F(m)>0$, impossible. If $a<0$, $m>0$ would require $a=F(m)>0$, impossible; $m=0$ requires $v^2=-a/\lambda>0$, which works. $\square$

### Remark 3.3 (explicit Gaussian measures; unconditional)
Independently of (LN), the covariances appearing in Corollary 3.2 define genuine Gaussian probability measures on lattice fields / distributions for the stated parameters:
- $\gamma_m$: centered Gaussian with covariance $\delta^{ab}G_m(x-y)$ ($m>0$);
- $\gamma_0$: centered Gaussian with covariance $\delta^{ab}G_0(x-y)$ ($0<s<\frac32$; on a finite torus remove/fix the zero mode);
- $\gamma_v$: centered Gaussian with covariance $\delta^{ab}(v^2+G_0(x-y))$ ($v\ne0$), equivalently the law of $vZ^a+\eta^a(x)$ with $Z^a\stackrel{\rm iid}{\sim}N(0,1)$ and $\eta$ an independent centered Gaussian field with covariance $\delta^{ab}G_0(x-y)$.

$\gamma_m$ and $\gamma_0$ are reflection positive in all coordinate hyperplanes for $0<s\le1$ (the spectral fractional Gaussian RP threshold; $\gamma_0$ is the $m\downarrow0$ weak limit, using $s<\frac32$ for existence), and $\gamma_v$ is reflection positive because its covariance is the sum of the RP covariance $G_0$ and the RP rank-one constant covariance $v^2$ (a random constant field), the OS quadratic form being linear in the covariance. All three are translation- and $B_3$-invariant. The large-$N$ limit under the standard Gaussian factorization is exactly $\gamma_m$, $\gamma_0$, $\gamma_v$ in the three phases.

### Remark 3.4 (status; what is unconditional)
Once (LN) is granted, Theorem 3.1, Corollary 3.2 and the large-$N$ covariance are exact. Without (LN), all statements in §§1–2 and all statements about the explicit Gaussian measures $\gamma_m,\gamma_0,\gamma_v$ in §§5–6 are unconditional. The finite-$N$ phase transition is not proved here; the large-$N$ limit is the standard exactly solvable approximation.

---

## 4. Critical exponents at $N=\infty$ (from Lemma 2.4)

Let $a\downarrow0$ in the symmetric phase ($a>0$), $m=m_*(a)$ the solution of $a=F(m)=m^2(1+\lambda I(m))$, $\chi:=1/m^2$ and $\xi:=m^{-1/s}$.

### Proposition 4.1 (asymptotics and exponents)
*In $d=3$:*
1. *For $0<s<\frac34$: $I(m)\to I(0)<\infty$, hence $a=m^2(1+\lambda I(0))+o(m^2)$ and $m\sim\sqrt{a/(1+\lambda I(0))}$, so $\chi\sim(1+\lambda I(0))/a$ (exponent $\gamma=1$) and $\xi\sim[(1+\lambda I(0))/a]^{1/(2s)}$.*
2. *For $s=\frac34$: $a\sim\frac{2\lambda}{3\pi^2}m^2\log(1/m)$, hence $m\sim\sqrt{\frac{3\pi^2a}{\lambda\log(1/a)}}$, $\chi\sim\frac{\lambda}{3\pi^2a}\log(1/a)$, and $\xi\sim[\frac{\lambda}{3\pi^2a}\log(1/a)]^{2/3}$.*
3. *For $\frac34<s<1$: $a\sim\lambda J_s\,m^{\frac3s-2}$, hence*
$$
m\sim\Bigl(\frac{a}{\lambda J_s}\Bigr)^{\frac{s}{3-2s}},\qquad
m^2\sim\Bigl(\frac{a}{\lambda J_s}\Bigr)^{\frac{2s}{3-2s}},\qquad
\chi\sim(\lambda J_s)^{\frac{2s}{3-2s}}a^{-\frac{2s}{3-2s}},\qquad
\xi\sim(\lambda J_s)^{\frac{1}{3-2s}}a^{-\frac{1}{3-2s}} .
\tag{4.1}
$$
4. *For $s=1$: $a=m^2+\frac{\lambda}{4\pi}m+O(m^2)$, hence $m=\frac{4\pi a}{\lambda}+O(a^2)$, $\chi\sim(\lambda/(4\pi))^2a^{-2}$, $\xi\sim(\lambda/(4\pi))a^{-1}$.*

**Exact large-$N$ exponents in the DGR window $\frac34<s\le1$:**
$$
\gamma:=\frac{2s}{3-2s}\ \ (\text{from }\chi\sim a^{-\gamma}),\qquad
\eta:=2-2s\ \ (\text{from }G_0(x)\sim|x|^{-(3-2+\eta)}),\qquad
\nu_\xi:=\frac1{3-2s}\ \ (\text{from }\xi\sim a^{-\nu_\xi}),
$$
and in the broken phase $v^2=-a/\lambda\sim(-a)$, so the field expectation $\langle\varphi^a\rangle=\sqrt N v u^a$ has exponent $\beta_{\rm op}=\frac12$; the exponent $\delta=(3+2s)/(3-2s)$ and $\alpha=(3-4s)/(3-2s)$. They satisfy exactly
$$
\gamma=\nu_\xi(2-\eta),\qquad \delta=1+\frac{\gamma}{\beta_{\rm op}},\qquad \beta_{\rm op}=\frac{\nu_\xi(3-2+\eta)}2,\qquad \alpha=2-3\nu_\xi .
\tag{4.2}
$$

**Proof.** Substitute the four cases of Lemma 2.4 into $a=m^2(1+\lambda I(m))$; keep the leading term in each regime. In case 3, $\frac{3}{s}-2\in(1,2)$ so $\lambda J_sm^{3/s-2}$ dominates $m^2$ as $m\downarrow0$. Case 2 follows from $I(m)=\frac{2}{3\pi^2}\log(1/m)+O(1)$: $a\sim\frac{2\lambda}{3\pi^2}m^2\log(1/m)$ and $\log(1/m)\sim\frac12\log(1/a)$; inverting gives the stated formulas. The scaling relations are algebraic identities (verified symbolically); at $s=1$ they reduce to the standard $d=3$ large-$N$ exponents $(\eta,\nu_\xi,\gamma,\beta,\delta,\alpha)=(0,1,2,\frac12,5,-1)$. $\square$

### Remark 4.2 (meaning of $\nu_\xi$; no exponential correlation length)
For $0<s<1$, $G_m(x)$ decays algebraically as $|x|^{-3-2s}$ for *every* $m>0$ (Lemma 2.2). Hence for $0<s<1$ there is no exponential correlation length at all, and the standard notion of a correlation-length exponent $\nu$ does not apply. The quantity $\xi=m^{-1/s}$ is the crossover scale at which $G_m$ passes from the critical behaviour $|x|^{2s-3}$ (for $|x|\ll m^{-1/s}$) to the massive tail $|x|^{-3-2s}$ (for $|x|\gg m^{-1/s}$); $\nu_\xi$ is the exponent of this crossover scale. At $s=1$ the field has an exponential correlation length $1/m$ and $\nu_\xi$ coincides with the usual $\nu=1$.

### Remark 4.3 (general $d$, thresholds)
In $d$ dimensions the same computation gives: $G_0(0)<\infty$ iff $s<\frac d2$; the scaling integral $J_{d,s}$ converges iff $\frac d4<s<\frac d2$ and equals
$$
J_{d,s}=\frac{1}{2^d\,s\,\pi^{d/2-1}\Gamma(d/2)\sin(\pi(\frac{d}{2s}-1))};
\tag{4.3}
$$
the threshold between mean-field and fractional scaling is $s=\frac d4$; in the window $\frac d4<s<\frac d2$,
$$
\gamma=\frac{2s}{d-2s},\quad \eta=2-2s,\quad \nu_\xi=\frac1{d-2s},\quad \beta_{\rm op}=\frac12,\quad \delta=\frac{d+2s}{d-2s},\quad \alpha=\frac{d-4s}{d-2s},
\tag{4.4}
$$
with exact scaling relations. At $s=\frac d2$ the transition disappears (consistent with the archived $2s=d$ threshold for continuous symmetry breaking; `smy4nezdq/m1`). In $d=3$, the reflection-positivity window $0<s\le1$ (`smy45encj/m1`) intersects the fractional large-$N$ window $s>\frac34$ precisely in the DGR window $(\frac34,1]$.

### Remark 4.4 (comparison with the archived DGR one-loop mass renormalisation)
On a lattice of spacing $\varepsilon$, the coefficient of the quadratic term in the action is $m_0^2$, and with $\lambda_s^{(\varepsilon)}(k)=\varepsilon^{-2s}\lambda_s(\varepsilon k)$ one has the exact lattice identity
$$
G_s^{(\varepsilon)}(0)=A_{3,s}\,\varepsilon^{2s-3},
\qquad\text{where }A_{3,s}\text{ is the Brillouin-zone constant of Lemma 2.1.}
$$
Thus the large-$N$ critical line is $m_{0,c}^2(\varepsilon)=-\lambda A_{3,s}\varepsilon^{2s-3}$, i.e. the critical bare mass has exactly the $\varepsilon^{2s-3}$ scaling of the DGR one-loop mass counterterm $r_{\varepsilon,M}\sim\frac{3\lambda}{2}A_{3,s}\varepsilon^{2s-3}$ (`smy4920nh/m6`, Proposition 4.6), with the Wick-contraction factor $3/2$ versus $1$ reflecting the $O(N)$ large-$N$ contraction counting instead of $N=1$. Hence the large-$N$ transition occurs at the scale of the DGR mass renormalisation; the sign $m_0^2<0$ alone does not decide the phase, only the comparison of $m_0^2$ with $m_{0,c}^2$ does.

---

## 5. Källén–Lehmann representation and absence of an OS spectral gap (unconditional for the free fractional covariance)

We work with the continuum covariance $C_m(p)=1/(|p|^{2s}+m^2)$ (the scaling limit of $G_m$; the lattice symbol has the same branch point in the variable $4\sin^2(p_1/2)$). The archivals `smy45encj/m1` (exact Källén–Lehmann density and no-gap statement) and `smy4pcj4c/m1` (algebraic tail and no OS gap in the interacting convex massive theory) prove related statements; we record the Stieltjes calculation in the variables needed here.

### Proposition 5.1 (Stieltjes / Källén–Lehmann formula)
*Let $0<s<1$, $m>0$, and write $p=(p_1,p_\perp)\in\mathbb R\times\mathbb R^2$, $z=p_1^2$. For every $p_\perp\in\mathbb R^2$ and every $z\in\mathbb C\setminus(-\infty,-p_\perp^2]$,*
$$
F_{p_\perp}(z):=\frac{1}{(z+p_\perp^2)^s+m^2}
 =\int_{p_\perp^2}^{\infty}\frac{\rho_{p_\perp}(\lambda)}{z+\lambda}\,d\lambda,
\tag{5.1}
$$
*with*
$$
\rho_{p_\perp}(\lambda)
 =\frac{\sin\pi s}{\pi}\,
 \frac{(\lambda-p_\perp^2)^s}
 {m^4+2m^2(\lambda-p_\perp^2)^s\cos\pi s+(\lambda-p_\perp^2)^{2s}}\,
 \mathbf 1_{\lambda>p_\perp^2}.
\tag{5.2}
$$
*Consequently, with $E=\sqrt\lambda$,*
$$
C(t,p_\perp):=\int_{\mathbb R}\frac{dp_1}{2\pi}\,\frac{e^{ip_1t}}{(p_1^2+p_\perp^2)^s+m^2}
 =\int_{|p_\perp|}^{\infty}\sigma_s(E,p_\perp)\,e^{-E|t|}\,dE,
\tag{5.3}
$$
*where*
$$
\sigma_s(E,p_\perp)=\frac{\sin\pi s}{\pi}\,
 \frac{(E^2-p_\perp^2)^s}
 {m^4+2m^2(E^2-p_\perp^2)^s\cos\pi s+(E^2-p_\perp^2)^{2s}}\,>0
 \quad(E>|p_\perp|).
\tag{5.4}
$$
*In particular at $p_\perp=0$,*
$$
\sigma_s(E,0)=\frac{\sin\pi s}{\pi}\,
 \frac{E^{2s}}{m^4+2m^2E^{2s}\cos\pi s+E^{4s}}>0
 \quad(E>0),\qquad
\sigma_s(E,0)\sim\frac{\sin\pi s}{\pi m^4}E^{2s}\quad(E\downarrow0).
\tag{5.5}
$$
*There is no atom at $E=0$ and the support accumulates at $E=0$; the transfer-matrix spectral measure at zero transverse momentum has infimum $0$: the OS spectral gap is zero. At $s=1$, $\sigma_1(E,p_\perp)\to\delta(E-\sqrt{p_\perp^2+m^2})/(2\sqrt{p_\perp^2+m^2})$ and the gap is $m$; correspondingly $C(t,p_\perp)=e^{-\sqrt{p_\perp^2+m^2}|t|}/(2\sqrt{p_\perp^2+m^2})$, whose two-dimensional transverse Fourier transform is $G_1(r)=e^{-mr}/(4\pi r)$, decaying exponentially.*

**Proof.** For $\lambda>p_\perp^2$, set $u=\lambda-p_\perp^2$. At $z=-\lambda+i0$, $z+p_\perp^2=-u+i0=u e^{i\pi}$, so $(z+p_\perp^2)^s=u^s e^{i\pi s}$ (principal branch). Then
$$
-\frac1\pi\Im F_{p_\perp}(-\lambda+i0)
 =\frac1\pi\frac{u^s\sin\pi s}{m^4+2m^2u^s\cos\pi s+u^{2s}},
$$
which is (5.2); $\rho_{p_\perp}=0$ for $\lambda<p_\perp^2$ because $F_{p_\perp}$ is analytic on $\mathbb C\setminus(-\infty,-p_\perp^2]$. The Stieltjes inversion formula gives (5.1) (the density is integrable at $\infty$: for $u\to\infty$ it is $\sim(\sin\pi s/\pi)u^{-s}$, integrable since $s>0$; at $u\downarrow0$ it is $\sim(\sin\pi s/\pi m^4)u^s$, integrable since $s>-1$). To pass to (5.3), use
$$
\int_{\mathbb R}\frac{dp_1}{2\pi}\frac{e^{ip_1t}}{p_1^2+\lambda}=\frac{e^{-\sqrt\lambda|t|}}{2\sqrt\lambda}
$$
and $\rho_{p_\perp}(E^2)\cdot2E\,dE$ gives (5.3)–(5.4). The limit $s\uparrow1$ is the standard free massive propagator: $F_{p_\perp}(z)\to1/(z+p_\perp^2+m^2)$, whose Stieltjes measure in the $\lambda$-variable is the atom $\delta(\lambda-(p_\perp^2+m^2))$; in the $E$-variable this is $\delta(E-\sqrt{p_\perp^2+m^2})/(2\sqrt{p_\perp^2+m^2})$. $\square$

### Corollary 5.2 (algebraic clustering without an OS gap; sharpness at $s=1$)
*For $0<s<1$, $m>0$, the Gaussian field $\gamma_m$ clusters: $G_m(x)\to0$ as $|x|\to\infty$, with the algebraic rate (2.4). Its OS transfer matrix has no spectral gap: the spectral measure at zero transverse momentum is absolutely continuous on $(0,\infty)$ with positive density (5.5) and has no atom at $0$. At $s=1$ the spectral density at $p_\perp=0$ is the atom $\delta(E-m)/(2m)$ at $E=m$, the gap is $m$, and decay is exponential; hence the absence of an OS gap and of exponential clustering for $0<s<1$ is a genuinely fractional phenomenon.*

**Proof.** Lemma 2.2 gives $G_m(x)\to0$ for $0<s<1$; (5.5) shows the spectral support reaches $0$. At $s=1$, $G_1(r)=e^{-mr}/(4\pi r)$ is the local massive scalar with exponential decay, and the Källén–Lehmann measure in the $E$-variable is the atom $\delta(E-m)/(2m)$ at $m>0$. $\square$

### Remark 5.3 (critical massless case)
For $m=0$ and $0<s<1$, $F_{p_\perp}(z)=(z+p_\perp^2)^{-s}$ has the Stieltjes representation
$$
(z+p_\perp^2)^{-s}=\frac{\sin\pi s}{\pi}\int_{p_\perp^2}^\infty\frac{(\lambda-p_\perp^2)^{-s}}{z+\lambda}\,d\lambda,
$$
with positive density on $(p_\perp^2,\infty)$; again there is no atom at zero and no gap at $p_\perp=0$. The corresponding position-space tail is (2.7).

---

## 6. Non-clustering in the broken phase, pure states, and DLR non-uniqueness

### Proposition 6.1 (non-clustering of the symmetric broken state)
*Let $0<s<\frac32$ and assume (LN). In the broken phase $a=m_0^2+\lambda G_s(0)<0$, the $O(N)$-symmetric, translation-invariant $N=\infty$ state has $\langle\varphi^a_x\rangle=0$ and, by Corollary 3.2(c),*
$$
\bigl\langle\varphi^a_x\varphi^b_y\bigr\rangle=\delta^{ab}\bigl(v^2+G_0(x-y)\bigr),\qquad v^2=-\frac{a}{\lambda}>0.
\tag{6.1}
$$
*Since $G_0(x-y)\sim c_{3,s}|x-y|^{2s-3}\to0$ as $|x-y|\to\infty$,*
$$
\bigl\langle\varphi^a_x\varphi^b_y\bigr\rangle-\bigl\langle\varphi^a_x\bigr\rangle\bigl\langle\varphi^b_y\bigr\rangle
 \longrightarrow \delta^{ab}v^2\ne0 .
\tag{6.2}
$$
*Hence the symmetric broken state fails clustering. The non-decaying part is precisely the zero-momentum constant mode $vZ^a$ in Remark 3.3; rewriting $\gamma_v$ as the law of $vZ^a+\eta^a(x)$ decouples the constant random component from the decaying massless fractional field $\eta$.*

**Proof.** (6.1) is Corollary 3.2(c); (6.2) follows from Lemma 2.3 and $\langle\varphi^a_x\rangle=0$ (which follows from invariance under $\varphi\to-\varphi$ when $m_0^2$ is fixed, or from $O(N)$ invariance for $N\ge2$ with a symmetric state). $\square$

### Proposition 6.2 (pure states at $N=\infty$; clustering of the pure phases)
*In the broken phase at $N=\infty$, for each direction $u\in S^{N-1}$ there are pure-state limits with*
$$
\langle\varphi^a_x\rangle=\sqrt N\,v\,u^a ,
\tag{6.3}
$$
*and leading large-$N$ connected covariance*
$$
C^{(u),ab}_{\rm conn}(x-y)
 =u^a u^b\,C_L(x-y)+(\delta^{ab}-u^a u^b)\,G_0(x-y),
\qquad
C_L(x):=\int_{\mathcal B}\frac{d^3k}{(2\pi)^3}\frac{e^{ikx}}{\lambda_s(k)+m_L^2},
\tag{6.4}
$$
*with the longitudinal mass*
$$
m_L^2=2\lambda v^2=2\lambda(-a)>0
\tag{6.5}
$$
*(the quartic expansion gives mass shift $+3\lambda v^2$ for the longitudinal direction and $+\lambda v^2$ for the transverse directions; the transverse gap equation $m_0^2+\lambda v^2+\lambda G_0(0)=0$ gives $m_\perp=0$ and (6.5)). Both $G_0(x)\to0$ and $C_L(x)\to0$ as $|x|\to\infty$ (Lemma 2.3 for $G_0$; Lemma 2.2 or its $s=1$ version for $C_L$), so **each pure state clusters**. The symmetric state of Proposition 6.1 is the $O(N)$-average of the pure states:*
$$
\int_{S^{N-1}}\frac{du}{|S^{N-1}|}\,C^{(u),ab}_{\rm conn}(x-y)+N\langle u^a u^b\rangle v^2
 =\delta^{ab}\bigl(v^2+G_0(x-y)\bigr)+O(1/N).
\tag{6.6}
$$
*For $u\ne u'$ the limits (6.3) differ; hence the broken phase has multiple distinct limiting states (non-uniqueness of the DLR state / failure of ergodicity), while the symmetric mixture fails clustering because of the constant mode. For $N\ge2$ the set of pure states is the continuous orbit $S^{N-1}$.*

**Proof.** The pure-state form (6.3)–(6.5) is the standard leading-$N$ expansion of (0.1) around a nonzero expectation: write $\varphi^a_x=\sqrt N v u^a+\sigma_x u^a+\sum_{\perp}\pi_x^a$, expand $|\varphi|^4$, use $O(N)$-invariance and the gap equation. The identity (6.6) follows from $\int u^au^b\,du/|S^{N-1}|=\delta^{ab}/N$ and $\int(\delta^{ab}-u^au^b)du/|S|=(N-1)\delta^{ab}/N$, giving $\delta^{ab}[(1/N)C_L+(N-1)/N\,G_0]\to\delta^{ab}G_0$. $\square$

### Remark 6.3 (what is and is not claimed)
Propositions 6.1–6.2 are statements about the $N=\infty$ limit of the vector model (0.1). The scalar $N=1$ DGR lattice measure is not the large-$N$ limit of (0.1), and nothing here proves phase coexistence or non-clustering for DGR. What is established is an exact solvable fractional $\Phi^4$ model in which: (i) the symmetric broken-phase state is a Gaussian field with a constant mode and fails clustering; (ii) its pure phases cluster; (iii) the massive symmetric phase clusters algebraically and has no OS spectral gap for $0<s<1$; (iv) the transition threshold is shifted by the self-consistent mass $G_s(0)$ and is finite exactly for $2s<3$.

---

## 7. Relation to the archived DGR constraints and to the clustering question

1. **Finite-$N$ measures and the DGR list.** For finite $N$ and finite volume, (0.1) is non-Gaussian, has RP in all coordinate hyperplanes ($0<s\le1$), is translation- and $B_3$-invariant, and has quartic exponential moments (Proposition 1.1), hence satisfies a DGR-type quartic exponential bound for some $a,b>0,\theta>0$ on finite volumes. Thus it satisfies the finite-volume structural properties used for DGR, but with $N\ge2$ components (a vector model) and without the $N=1$ scalar GHS/Lebowitz inequalities. It shows that fractional quartic interactions with the exact DGR kinetic symbol admit phase coexistence and non-clustering symmetric states; hence any proof of DGR clustering must use genuinely scalar or renormalisation-specific input, not merely RP + fractional quartic tails.
2. **$N=\infty$ limit versus the DGR quartic-tail class.** The $N=\infty$ limiting measures $\gamma_m,\gamma_0,\gamma_v$ are Gaussian (with covariance as in §3); every non-degenerate Gaussian violates the DGR quartic exponential bound (`smy4920nh/m7` Lemma 2.0; `smy4pcj4c/m7`). Thus these limits are not DGR accumulation points and are not counterexamples to any DGR tail-class forcing statement. They are the standard large-$N$ exactly solvable approximations to the finite-$N$ non-Gaussian models.
3. **Clustering without a gap.** In the massive symmetric phase, $\gamma_m$ has the exact algebraic tail (2.4) and the exact Källén–Lehmann density (5.5); the OS spectral gap is zero and exponential clustering fails for every $0<s<1$, while the two-point function tends to zero. This reproduces in the large-$N$ solvable model the mechanism established for the convex massive interacting fractional $\Phi^4$ measure in `smy4pcj4c/m1`, and shows that the phenomenon is not tied to large $N$ or to interactions: it is already present in the fractional covariance. At $s=1$ the gap appears.
4. **Non-clustering without failure of pure-state decay.** In the broken phase the symmetric state fails clustering because of the constant mode (6.2), while each pure state (6.4) clusters. This is the exact mechanism behind "nonclustering symmetric mixture of clustering phases"; it complements the abstract Ising/complete-graph examples of `smy4nezdq/m2,m4` with a fractional kinetic model.
5. **GHS/Lebowitz.** The scalar GHS/Lebowitz inequalities of `smy4pcj4c/m4` are not contradicted: they are scalar statements; our vector model starts at $N\ge2$ for the large-$N$ solution. Conversely, the archived scalar Ising transfer family (`smy4nezdq/m4`) already shows that positive gaps at finite parameters and uniqueness of a weak limit do not force clustering; the fractional model here shows the same in a translation-invariant fractional $\Phi^4$ setting.
6. **The DGR window.** In $d=3$ the lower DGR endpoint $s=\frac34$ coincides with the large-$N$ mean-field threshold $s=d/4$, and the upper endpoint $s=1$ is the reflection-positivity endpoint; the whole DGR window $(\frac34,1]$ is the non-mean-field RP window of the large-$N$ model, with exponents (0.8) varying continuously from $(\gamma,\nu_\xi,\eta)\to(1,\frac23,\frac12)$ as $s\downarrow\frac34$ to $(2,1,0)$ at $s=1$. This is a structural coincidence of thresholds; no identity between the two models is claimed.
7. **UV scale.** The exact lattice identity $G_s^{(\varepsilon)}(0)=A_{3,s}\varepsilon^{2s-3}$ matches the power and constant of the DGR one-loop mass counterterm in `smy4920nh/m6` (Proposition 4.6) up to the Wick factor $3/2$ versus $1$. Thus the negative bare coefficient $m^2-r_{\varepsilon,M}<0$ of DGR is not by itself a criterion for non-clustering; in the large-$N$ model the symmetric phase extends over a whole region of negative bare $m_0^2>-\lambda G_s(0)$, while the broken/non-clustering phase requires $m_0^2<-\lambda G_s(0)$.

---

## 8. Verification

All quoted constants and identities are recomputed by `verify.py` (saved output in `verify_output.txt`). The script performs:

1. **Symbolic checks (sympy):**
   - $J_s$ from the beta integral $\frac{1}{4\pi^2s}\int_0^\infty u^{\frac3{2s}-2}/(1+u)\,du$ equals $1/[4\pi s\sin(\pi(\frac3{2s}-1))]$;
   - the Riesz coefficient $\Gamma(\frac32+s)/(4^{-s}\pi^{3/2}\Gamma(-s))=-K_{3,s}$;
   - the algebraic identities $a=m^2(1+\lambda I(m))$ (from $G_0-G_m=m^2I$), $m_L^2=2\lambda v^2$ (from the Goldstone condition), and the UV coefficient $\pi^{1-2s}/(2(3-2s))$;
   - the scaling relations $\gamma=\nu_\xi(2-\eta)$, $\delta=1+\gamma/\beta_{\rm op}$, $\beta_{\rm op}=\nu_\xi(3-2+\eta)/2$.
2. **Exact constants table** for $s=0.80,0.85,0.90,0.95,1.00$: $J_s$, $K_{3,s}$, $c_{3,s}$, $\gamma=2s/(3-2s)$, $\nu_\xi=1/(3-2s)$, $\eta=2-2s$; the $s=\frac34$ log constant $2/(3\pi^2)$; the Watson integral $W_3$ and $W_3/2$; the mpmath quadrature check of the $J_s$ integral.
3. **Källén–Lehmann/Stieltjes checks:** the integral representation (5.1)–(5.2) agrees with $1/[(z+p_\perp^2)^s+m^2]$ to $\lesssim 2\times10^{-25}$ at several complex $z$, $p_\perp^2$, $m^2$ for $s=0.8,0.9$; the density $\sigma_s(E,0)$ is positive and matches its $E\downarrow0$ asymptote; the massive tail ratio $G_m(r)/(K_{3,s}r^{-3-2s})$ approaches $1$ at $r=20,40,80$ (values $1.13,1.04,1.013$ at $s=0.8$ and $1.14,1.03,1.009$ at $s=0.9$); the $s=1$ exponential benchmark: the radial Fourier integral reproduces $G_1(r)=e^{-mr}/(4\pi r)$ (ratios $1.00000000,1.00000000,1.00000000,1.00000018$ at $r=1,2,5,10$).
4. **Lattice Brillouin-zone computations:** Riemann-sum extrapolation of $A_{3,s}=G_s(0)$ on $N^3$ grids ($N=48,\dots,256$) reproduces the archived values of `smy4920nh/m6` ($A_{3,0.8}=0.3068250457$, $A_{3,0.9}=0.2756565129$, $A_{3,1}=0.2527310099$) to $\le3\times10^{-7}$; the grid identity $G_0(0)-G_m(0)=m^2I(m)$ holds to machine precision; the continuum $s=\frac34$ log coefficient and $s=1$ linear coefficient are recovered from direct quadrature.
5. **Gap equation and exponents:** the exact rewrite $a=m^2(1+\lambda I(m))$ and its invertibility; numerical solutions of the leading gap equation for $s=0.8,0.9,1$ with local slopes approaching $1/\beta$; exact checks of the mean-field case $s<\frac34$, the $s=\frac34$ log case and the $s=1$ exact root; UV scaling of $G_s^{(\varepsilon)}(0)=\varepsilon^{2s-3}A_{3,s}$.
6. **Broken-phase numbers:** for $s=0.8$, $G_s(0)=0.3068250457$, $m_{0,c}^2=-0.3068250457$; at $a=-0.1$, $v^2=0.1$, $m_L^2=0.2$, and the connected correlation at $r=10,100,1000$ is $0.10263,0.100105,0.100004$, approaching the plateau $v^2=0.1$; in the massive phase at $a=0.1$ the grid gap equation gives $m\approx0.2898$, $\chi\approx11.9$ (leading asymptotic $m\approx0.2714$, $\chi\approx13.6$).

No claim of $O(3)$ invariance, DGR clustering, mass gap, or an interacting local stress tensor is made anywhere in this report.

---

## 9. Citations to archived reports used

- `smy45encj/m1`: Euclidean spectral fractional covariance; sharp RP threshold $0<s\le1$; exact Källén–Lehmann density and absence of a gap for $0<s<1$; finite-cycle witnesses. Archive: `results/fractional_qft_string_findings/swarm_smy45encj_m1/`.
- `smy45encj/m8`: independent proof of the scalar RP/KL threshold; benchmark checks. Archive: `results/fractional_qft_string_findings/swarm_smy45encj_m8/`.
- `smy4920nh/m3`: DGR lattice symbol, lattice anisotropy, $B_3$ symmetry. Archive: `results/fractional_interacting_qft_findings/swarm_smy4920nh_m3/`.
- `smy4920nh/m6`: Green function asymptotics; Wick-power thresholds; lattice constant $A_{3,s}$ and Watson integral $W_3$ (eqs. (4.11)–(4.13)); one-loop mass counterterm $r_{\varepsilon,M}\sim\frac{3\lambda}{2}A_{3,s}\varepsilon^{2s-3}$. Archive: `results/fractional_interacting_qft_findings/swarm_smy4920nh_m6/`.
- `smy4920nh/m7`: quartic moment $\Rightarrow$ OS0; Gaussian rigidity (non-degenerate Gaussians fail quartic moments); symmetry audit. Archive: `results/fractional_interacting_qft_findings/swarm_smy4920nh_m7/`.
- `smy4920nh/m8`: positive congruence lemma for RP under on-site interactions; spectral lattice kernel. Archive: `results/fractional_interacting_qft_findings/swarm_smy4920nh_m8/`.
- `smy4nezdq/m1`: $2s=d$ threshold for continuous symmetry breaking in compact fractional $O(N)$ spin models; Goldstone susceptibility. Archive: `results/fractional_open_qft_findings/swarm_smy4nezdq_m1/`.
- `smy4nezdq/m2`: complete-graph double-well phase; RP convexity. Archive: `results/fractional_open_qft_findings/swarm_smy4nezdq_m2/`.
- `smy4nezdq/m4`: Ising transfer family (unique nonclustering limit); clustering without gap in a bounded RP model; spectral criteria. Archive: `results/fractional_open_qft_findings/swarm_smy4nezdq_m4/`.
- `smy4pcj4c/m1`: algebraic tail $K_{3,s}A^{-2}|x|^{-3-2s}$, no OS spectral gap in the convex interacting massive fractional theory. Archive: `results/fractional_open_qft_ii_findings/swarm_smy4pcj4c_m1/`.
- `smy4pcj4c/m3`: spectral vs integral fractional lattice Laplacian; exact symbol expansion. Archive: `results/fractional_open_qft_ii_findings/swarm_smy4pcj4c_m3/`.
- `smy4pcj4c/m4`: GHS/Lebowitz inequalities for the scalar DGR finite-volume measures. Archive: `results/fractional_open_qft_ii_findings/swarm_smy4pcj4c_m4/`.
- `smy4pcj4c/m7`: Haar symmetrization; Gaussian tail remarks; non-Gaussianity inside the DGR quartic-tail class. Archive: `results/fractional_open_qft_ii_findings/swarm_smy4pcj4c_m7/`.
