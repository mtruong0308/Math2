# Signed endpoint atoms in distributed-order proper-time relaxation: complete classification, conservation threshold, and exact asymptotics

**Member:** m5, swarm `smy5akore`  
**Direction:** d6 (distributed-order proper-time relaxation)  
**Status:** self-contained report; results below are proved here unless explicitly attributed to archived inputs in `sources.md`. No literature-priority claim is made.

## Abstract

The archived follow-up report `results/relativistic_mechanics_findings_iii/swarm_smy59d7ve_m7` treated distributed-order proper-time Caputo relaxation for measures with positive weights, and for signed measures supported in $(0,1]$ with $w_1=\mu(\{1\})\ge 0$ under a non-degeneracy condition. Its Scope section explicitly left open (i) signed endpoint atoms at $\alpha=0$, and (ii) measures with negative $w_1=\mu(\{1\})$.

This report settles both questions in the natural class in which the fractional interior part $\mu_f$ is a nonzero finite positive measure supported in a compact subset of $(0,1)$, while the endpoint weights $w_0=\mu(\{0\})$ and $w_1=\mu(\{1\})$ are arbitrary real numbers:
$$
\mu=w_0\delta_0+w_1\delta_1+\mu_f,\qquad w_0,w_1\in\mathbb R.
$$
For the distributed-order Caputo relaxation equation along a proper-time characteristic,
$$
\int_{[0,1]}\tau^\alpha\,{}^{C}D_s^\alpha h(s)\,\mu(d\alpha)+h(s)=0,
\qquad h(0+)=h_0,
$$
with ${}^{C}D^0=\mathrm{Id}$ and ${}^{C}D^1=d/ds$, the complete classification in the class of solutions of at most exponential order is:

1. **Strictly decreasing completely monotone regime:** if $1+w_0>0$ and $w_1\ge 0$, the unique solution is $h(s)=Q_\mu(s/\tau)h_0$ with $Q_\mu$ completely monotone, strictly decreasing, $0<Q_\mu<1$, $Q_\mu(0)=1$, $Q_\mu(\infty)=0$. Its exact spectral density is
   $$
   K_\mu(r)=\frac{(1+w_0)\,B_f(r)}
   {\pi r\Big(\big(1+w_0-w_1r+A_f(r)\big)^2+B_f(r)^2\Big)}>0,\qquad r>0,
   $$
   where $A_f(r)=\int r^\alpha\cos(\pi\alpha)\,\mu_f(d\alpha)$ and $B_f(r)=\int r^\alpha\sin(\pi\alpha)\,\mu_f(d\alpha)>0$; one has
   $$
   Q_\mu(z)=\int_0^\infty e^{-zr}K_\mu(r)\,dr,\qquad \int_0^\infty K_\mu(r)\,dr=1.
   $$
   In particular, the signed $\alpha=0$ atom is admissible for every $w_0>-1$, and the threshold is sharp.

2. **Exact conservation threshold:** if $1+w_0=0$ (i.e. $w_0=-1$), then for every $w_1\in\mathbb R$ the unique solution of at most exponential order is
   $$
   Q_\mu(z)\equiv 1.
   $$
   It is completely monotone but not strictly decreasing and does not decay; the negative zero-order atom cancels the relaxation term exactly.

3. **Obstruction:** if either $1+w_0<0$, or $1+w_0>0$ and $w_1<0$, then no completely monotone solution with $h(0+)=1$ exists. The obstruction is explicit: in the first case the Laplace symbol satisfies $D(p)<0$ and $N(p)>0$ for all small $p>0$, hence $H(p)=N(p)/(pD(p))<0$; in the second case $D$ changes sign at a first positive zero $p_0$, and $N(p)<0$ on an interval immediately below $p_0$, so again $H(p)<0$ there. A completely monotone response would have a nonnegative Laplace transform.

The pure endpoint case $\mu_f=0$ is also completely classified (Proposition 2.4); it shows that the hypothesis $\mu_f\ne0$ is essential: for $w_0<-1$ and $w_1<0$ the pure endpoint response is $e^{-((1+w_0)/w_1)z}$, which is completely monotone, whereas adding any nonzero positive fractional interior part destroys complete monotonicity.

For atomic positive $\mu_f$, the endpoint-asymptotic constants of the archived report are extended to all $w_0>-1$, $w_1\ge0$, including the finite right derivative at zero when $w_1>0$ and the fractional cusp when $w_1=0$. As a corollary, at $w_0=-1$ the linear distributed-order kinetic relaxation becomes exactly conservative for every initial excess ($\partial_\mu N^\mu=0$, $u_\nu\partial_\mu T^{\mu\nu}=0$), while for $1+w_0>0,w_1\ge0$ the archived conservation no-go persists with signed endpoint atoms.

All analysis is deterministic and checked symbolically and numerically in `verify.py` (output in `verify_output.txt`, ending with `ALL CHECKS PASSED`).

---

## 1. Setting, conventions and Laplace reduction

We use the proper-time characteristic setting of the archived Part VI report and of the archived m7 reports (exact archive paths and quoted formulas are collected in `sources.md`). Let $\tau>0$ and let $\mu$ be a finite signed Borel measure on $[0,1]$ of the form
$$
\mu=w_0\delta_0+w_1\delta_1+\mu_f,\qquad w_0,w_1\in\mathbb R,
\tag{1.1}
$$
where $\mu_f$ is a finite positive (or, in Section 2.2 below, possibly zero) Borel measure supported in a compact interval
$$
\operatorname{supp}\mu_f\subset[\alpha_-,\alpha_+]\subset(0,1),\qquad 0<\alpha_-<\alpha_+\le 1.
\tag{1.2}
$$
The endpoint conventions are
$$
{}^{C}D^0h=h,\qquad {}^{C}D^1h=h',
\tag{1.3}
$$
and for $0<\alpha<1$ the lower-terminal $0$ Caputo derivative is
$$
{}^{C}D_s^\alpha h(s)=\frac{1}{\Gamma(1-\alpha)}\int_0^s(s-r)^{-\alpha}h'(r)\,dr .
\tag{1.4}
$$
The distributed-order proper-time relaxation equation is
$$
\int_{[0,1]}\tau^\alpha\,{}^{C}D_s^\alpha h(s)\,\mu(d\alpha)+h(s)=0,
\qquad s>0,
\tag{1.5}
$$
with initial data $h(0+)=h_0$ where the solution is continuous at $0+$.

**Clock scaling.** Put $z=s/\tau$ and $\tilde h(z)=h(\tau z)$. For $0<\alpha\le1$,
$$
{}^{C}D_s^\alpha h(\tau z)=\tau^{-\alpha}\,{}^{C}D_z^\alpha\tilde h(z),
\tag{1.6}
$$
by the change of variable $r=\tau u$ in (1.4) (for $\alpha=1$ this is the chain rule, and $\alpha=0$ is unchanged). Multiplying by $\tau^\alpha$ shows that (1.5) becomes
$$
\int_{[0,1]}{}^{C}D_z^\alpha\tilde h(z)\,\mu(d\alpha)+\tilde h(z)=0 .
\tag{1.7}
$$
Thus the clock scale $\tau$ disappears from the normalized equation; in the rest of the report we set $\tau=1$ and write $z$ for proper time, returning to $s$ only in final formulas. This reduction is exactly the one used in the archived m7 report.

Define, for $p\in\mathbb C\setminus(-\infty,0]$ with the principal branch $p^\alpha=e^{\alpha\log p}$ ($p^0=1$),
$$
M_\mu(p):=\int_{[0,1]}p^\alpha\,\mu(d\alpha)
=w_0+w_1p+\int_{(0,1)}p^\alpha\,\mu_f(d\alpha),
\tag{1.8}
$$
and
$$
D_\mu(p):=1+M_\mu(p),\qquad
N_\mu(p):=M_\mu(p)-w_0=w_1p+\int_{(0,1)}p^\alpha\,\mu_f(d\alpha).
\tag{1.9}
$$
Note the identity
$$
N_\mu(p)=D_\mu(p)-(1+w_0).
\tag{1.10}
$$

### Lemma 1.1 (Laplace reduction)

Let $h\in AC_{\mathrm{loc}}(0,\infty)$, with $h'\in L^1(0,T)$ for every $T>0$ and of at most exponential order, and let $h(0+)=h_0$. If $h$ satisfies (1.5) at $\tau=1$, then for all $p$ in a right half-plane $\operatorname{Re}p>p_0$,
$$
D_\mu(p)\,\widehat h(p)=\frac{N_\mu(p)}{p}\,h_0,
\qquad \widehat h(p)=\int_0^\infty e^{-pz}h(z)\,dz .
\tag{1.11}
$$
Consequently, if $D_\mu$ has no zero in the right half-plane, then necessarily
$$
\widehat h(p)=\frac{N_\mu(p)}{p\,D_\mu(p)}\,h_0 ,
\tag{1.12}
$$
and the normalized response is $Q_\mu(z)=h(z)/h_0$ with Laplace transform
$$
H_\mu(p):=\int_0^\infty e^{-pz}Q_\mu(z)\,dz=\frac{N_\mu(p)}{p\,D_\mu(p)} .
\tag{1.13}
$$

**Proof.** For $0<\alpha\le1$ and $\operatorname{Re}p>0$, Fubini's theorem applied to (1.4) gives
$$
\mathcal L\{{}^{C}D^\alpha h\}(p)
=\frac{1}{\Gamma(1-\alpha)}\int_0^\infty h'(r)\left(\int_r^\infty e^{-pz}(z-r)^{-\alpha}dz\right)dr
=p^{\alpha-1}\int_0^\infty e^{-pr}h'(r)\,dr .
$$
Here the inner integral equals $e^{-pr}p^{\alpha-1}\Gamma(1-\alpha)$, and integration by parts yields
$$
\mathcal L\{{}^{C}D^\alpha h\}(p)=p^\alpha\widehat h(p)-p^{\alpha-1}h(0+).
\tag{1.14}
$$
For $\alpha=1$ this is $\mathcal L\{h'\}=p\widehat h-h_0$, and for $\alpha=0$ we use $\mathcal L\{h\}=\widehat h$. Multiplying (1.14) by $\tau=1$ (i.e. by $1$) and integrating against $\mu$ on $(0,1]$, then adding the $\alpha=0$ term and the outer $+h$ term, gives
$$
(1+w_0+w_1p)\widehat h+\int_{(0,1)}\big(p^\alpha\widehat h-p^{\alpha-1}h_0\big)\mu_f(d\alpha)+\widehat h=0.
$$
Thus
$$
D_\mu(p)\widehat h(p)=\left(w_1+\int_{(0,1)}p^{\alpha-1}\mu_f(d\alpha)\right)h_0=\frac{N_\mu(p)}{p}\,h_0,
$$
which is (1.11). Dividing by $D_\mu(p)$ gives (1.12)--(1.13). $\square$

---

## 2. Main results

We first record two analytic lemmas used in the proof of the classification theorem.

### Lemma 2.1 (Uniform growth and zero-free symbol)

Let $\mu_f\ne0$ be a finite positive Borel measure with $\operatorname{supp}\mu_f\subset[\alpha_-,\alpha_+]\subset(0,1)$. Put $m_f:=\mu_f((0,1))>0$, $m:=(\alpha_-+\alpha_+)/2$, and
$$
c_0:=\cos\!\Big(\frac{\pi(\alpha_+-\alpha_-)}{2}\Big)>0.
\tag{2.1}
$$
Then, for every $p=\rho e^{i\theta}\in\mathbb C\setminus(-\infty,0]$ with $\rho\ge1$,
$$
\big|M_f(p)\big|:=\left|\int_{(0,1)}p^\alpha\,\mu_f(d\alpha)\right|
\ge c_0\,m_f\,\rho^{\alpha_-},
\tag{2.2}
$$
and for $0<\rho\le1$,
$$
\big|M_f(p)\big|\le m_f\,\rho^{\alpha_-}.
\tag{2.3}
$$
Moreover, if $1+w_0>0$ and $w_1\ge0$, then
$$
D_\mu(p)=1+w_0+w_1p+M_f(p)\ne0
\qquad\text{for all }p\in\mathbb C\setminus(-\infty,0].
\tag{2.4}
$$

**Proof.** Write $p=\rho e^{i\theta}$ with $\theta\in(-\pi,\pi)$ and $\rho>0$. For $\alpha\in[\alpha_-,\alpha_+]$, the argument of $p^\alpha$ is $\alpha\theta$, and $|\alpha\theta-m\theta|\le\frac{\alpha_+-\alpha_-}{2}|\theta|<\frac{\pi}{2}(\alpha_+-\alpha_-)<\frac{\pi}{2}$. Hence $\cos((\alpha-m)\theta)\ge c_0$. Thus for $\rho\ge1$,
$$
\operatorname{Re}\big(e^{-im\theta}M_f(p)\big)
=\int \rho^\alpha\cos((\alpha-m)\theta)\,\mu_f(d\alpha)
\ge c_0\int \rho^{\alpha_-}\mu_f(d\alpha)=c_0m_f\rho^{\alpha_-},
$$
proving (2.2). For $\rho\le1$ and $\alpha\ge\alpha_-$, $\rho^\alpha\le\rho^{\alpha_-}$, so $|M_f(p)|\le\int\rho^\alpha\mu_f(d\alpha)\le m_f\rho^{\alpha_-}$, giving (2.3).

To prove (2.4), note first that for $\operatorname{Im}p>0$, $p=\rho e^{i\theta}$ with $0<\theta<\pi$, so $0<\alpha\theta<\pi$ and $\operatorname{Im}p^\alpha=\rho^\alpha\sin(\alpha\theta)>0$ for every $\alpha\in(0,1)$. Therefore
$$
\operatorname{Im}D_\mu(p)
=w_1\operatorname{Im}p+\int\operatorname{Im}p^\alpha\,\mu_f(d\alpha)>0
\qquad(\operatorname{Im}p>0),
\tag{2.5}
$$
because $w_1\ge0$ and $\mu_f\ne0$. For $\operatorname{Im}p<0$, $\operatorname{Im}D_\mu(p)<0$ by conjugation. On the positive real axis $p>0$,
$$
D_\mu(p)=1+w_0+w_1p+\int p^\alpha\mu_f(d\alpha)>0
\tag{2.6}
$$
since $1+w_0>0$, $w_1\ge0$ and $\mu_f\ne0$. Hence $D_\mu$ has no zero in $\mathbb C\setminus(-\infty,0]$. On the two sides of the negative real axis $p=-r\pm i0$ ($r>0$), if one writes
$$
A_f(r):=\int_{(0,1)}r^\alpha\cos(\pi\alpha)\,\mu_f(d\alpha),\qquad
B_f(r):=\int_{(0,1)}r^\alpha\sin(\pi\alpha)\,\mu_f(d\alpha),
\tag{2.7}
$$
then $B_f(r)>0$ for all $r>0$, and
$$
D_\mu(-r\pm i0)=1+w_0-w_1r+A_f(r)\pm i B_f(r),
\tag{2.8}
$$
which is nonvanishing because $B_f(r)>0$. $\square$

### Lemma 2.2 (Stieltjes inversion on a slit plane)

Let $H$ be holomorphic on $\Omega=\mathbb C\setminus(-\infty,0]$ and satisfy $H(\bar p)=\overline{H(p)}$. Suppose:

1. $H$ admits continuous boundary values $H(-r+i0)$ for $r>0$, with
   $K(r):=-\frac1\pi\operatorname{Im}H(-r+i0)$ locally integrable on $(0,\infty)$ and
   $\int_0^\infty(1+r)^{-1}|K(r)|\,dr<\infty$;
2. there exist $\eta\ge0$ and $\gamma>0$ such that
   $H(p)=O(|p|^{-1-\eta})$ as $|p|\to\infty$ and $H(p)=O(|p|^{\gamma-1})$ as $p\to0$, uniformly in $\Omega$.

Then
$$
H(p)=\int_0^\infty\frac{K(r)}{p+r}\,dr,\qquad p\in\Omega .
\tag{2.9}
$$
In particular, if $K\ge0$ and $pH(p)\to1$ as $p\to+\infty$, then $\int_0^\infty K(r)\,dr=1$.

**Proof.** Fix $p\in\Omega$ and apply Cauchy's integral formula to $H(z)/(z-p)$ on the boundary of the region $\{\varepsilon<|z|<R\}\setminus(-\infty,0]$, with a keyhole contour: the outer circle $\Gamma_R$ (counterclockwise), the inner circle $\gamma_\varepsilon$ around $0$ (clockwise), and the upper and lower banks of the cut $(-\infty,0]$. By the growth assumptions, the circular integrals tend to $0$ as $R\to\infty$ and $\varepsilon\downarrow0$: on the outer circle $|H(z)/(z-p)|=O(R^{-2-\eta})$ so its integral is $O(R^{-1-\eta})$; on the inner circle $|H(z)/(z-p)|=O(\varepsilon^{\gamma-1})$ so its integral is $O(\varepsilon^\gamma)\to0$. The two banks give, using $H_-(-r)=\overline{H_+(-r)}$,
$$
\int_{\text{banks}}\frac{H(z)}{z-p}\,dz
=\int_0^\infty\frac{H_-(-r)-H_+(-r)}{r+p}\,dr
=\int_0^\infty\frac{-2i\operatorname{Im}H_+(-r)}{r+p}\,dr
=2\pi i\int_0^\infty\frac{K(r)}{r+p}\,dr .
$$
The residue at $z=p$ is $H(p)$, hence $2\pi i H(p)=2\pi i\int_0^\infty K(r)/(p+r)\,dr$, which is (2.9). Finally, if $K\ge0$ and $(1+r)^{-1}K$ is integrable, then $pK(r)/(p+r)\to K(r)$ and $0\le p/(p+r)\le1$; monotone convergence gives $\int_0^\infty K(r)\,dr=\lim_{p\to+\infty}pH(p)=1$. $\square$

### Theorem 2.3 (Signed endpoint classification with positive fractional interior)

Let $\tau>0$, let $w_0,w_1\in\mathbb R$, and let $\mu_f\ne0$ be a finite positive Borel measure with $\operatorname{supp}\mu_f\subset[\alpha_-,\alpha_+]\subset(0,1)$. Let $\mu=w_0\delta_0+w_1\delta_1+\mu_f$, and consider equation (1.5) with ${}^{C}D^0=\mathrm{Id}$, ${}^{C}D^1=d/ds$, and initial datum $h(0+)=h_0$.

**(i) Strictly decreasing completely monotone regime.** If
$$
1+w_0>0\qquad\text{and}\qquad w_1\ge0,
\tag{2.10}
$$
then there is a unique solution of at most exponential order, and it is
$$
h(s)=Q_\mu(s/\tau)\,h_0,
\tag{2.11}
$$
where $Q_\mu:[0,\infty)\to(0,1]$ is completely monotone, strictly decreasing, with $Q_\mu(0)=1$, $\lim_{z\to\infty}Q_\mu(z)=0$. Its exact spectral density is
$$
K_\mu(r)=\frac{(1+w_0)B_f(r)}
{\pi r\Big(\big(1+w_0-w_1r+A_f(r)\big)^2+B_f(r)^2\Big)}>0,\qquad r>0,
\tag{2.12}
$$
with $A_f,B_f$ as in (2.7), and
$$
Q_\mu(z)=\int_0^\infty e^{-zr}K_\mu(r)\,dr,\qquad
\int_0^\infty K_\mu(r)\,dr=1,
\tag{2.13}
$$
and equivalently, for every $p\in\mathbb C\setminus(-\infty,0]$,
$$
\int_0^\infty\frac{K_\mu(r)}{p+r}\,dr
=\frac{N_\mu(p)}{p\,D_\mu(p)} .
\tag{2.14}
$$

**(ii) Conservation threshold.** If $w_0=-1$, then for every $w_1\in\mathbb R$ the unique solution of at most exponential order with $h(0+)=h_0$ is
$$
h(s)\equiv h_0,\qquad\text{i.e.}\qquad Q_\mu(z)\equiv1 .
\tag{2.15}
$$
It is completely monotone, but not strictly decreasing and not decaying.

**(iii) Obstruction.** If either
$$
1+w_0<0,
\qquad\text{or}\qquad
1+w_0>0\quad\text{and}\quad w_1<0,
\tag{2.16}
$$
then there is no completely monotone solution of (1.5) with $h(0+)=1$. More precisely, any solution of at most exponential order has Laplace transform $\widehat h(p)=N_\mu(p)/(pD_\mu(p))$ on $\operatorname{Re}p>0$ wherever $D_\mu(p)\ne0$; in the first case $N_\mu(p)/(pD_\mu(p))<0$ for all sufficiently small $p>0$, and in the second case it is negative on an interval immediately below the first positive zero of $D_\mu$.

**Proof.** Part (i). By Lemma 2.1, $D_\mu$ has no zero in $\Omega=\mathbb C\setminus(-\infty,0]$ and the boundary value (2.8) is nonvanishing on both sides of the cut. Define
$$
H(p):=\frac{N_\mu(p)}{p\,D_\mu(p)},\qquad p\in\Omega .
\tag{2.17}
$$
Then $H$ is holomorphic on $\Omega$ and satisfies $H(\bar p)=\overline{H(p)}$. On the upper side of the cut, write
$$
X(r):=-w_1r+A_f(r),\qquad C(r):=1+w_0-w_1r+A_f(r)=1+w_0+X(r).
$$
Then $M_f(-r+i0)=X(r)+iB_f(r)$, $D_\mu(-r+i0)=C(r)+iB_f(r)$, and $N_\mu(-r+i0)=X(r)+iB_f(r)$, so
$$
H_\mu(-r+i0)=-\frac1r\,\frac{X+iB_f}{C+iB_f}.
$$
Since $(X+iB_f)/(C+iB_f)=(X+iB_f)(C-iB_f)/(C^2+B_f^2)$ has imaginary part $B_f(C-X)/(C^2+B_f^2)=B_f(1+w_0)/(C^2+B_f^2)$, we get
$$
-\frac1\pi\operatorname{Im}H_\mu(-r+i0)
=\frac{(1+w_0)B_f(r)}{\pi r\,(C(r)^2+B_f(r)^2)}=K_\mu(r),
\tag{2.18}
$$
which is (2.12). It is positive because $1+w_0>0$ and $B_f>0$; it is continuous on $(0,\infty)$.

We verify the endpoint bounds for $K_\mu$. As $r\downarrow0$, $A_f(r)=O(r^{\alpha_-})$, $B_f(r)=O(r^{\alpha_-})$, and $C(r)\to1+w_0>0$; hence
$$
K_\mu(r)=O(r^{\alpha_--1})\qquad(r\downarrow0),
\tag{2.19}
$$
which is integrable at $0$. As $r\to\infty$:

- If $w_1>0$, then $C(r)\sim-w_1r$ and $B_f(r)=O(r^{\alpha_+})$, so
  $$
  K_\mu(r)=O(r^{\alpha_+-3})\qquad(r\to\infty),
  \tag{2.20}
  $$
  which is integrable at $\infty$ since $\alpha_+<1<2$.

- If $w_1=0$, let $\beta:=\alpha_+$. For any $\delta\in(0,\beta/2)$, the positivity of $\mu_f$ and $\beta=\sup\operatorname{supp}\mu_f$ give $m_\delta:=\mu_f((\beta-\delta,\beta])>0$. Since $\beta-\delta>0$ and $\beta<1$, the continuous positive function $\alpha\mapsto\sin(\pi\alpha)$ has a positive minimum on $[\beta-\delta,\beta]$; denote it by $s_\delta:=\min_{\alpha\in[\beta-\delta,\beta]}\sin(\pi\alpha)>0$. Then
  $$
  B_f(r)\ge m_\delta s_\delta\,r^{\beta-\delta}\qquad(r\ge1).
  $$
  Since also $|C(r)|+|B_f(r)|\le C'r^{\beta}$ for $r\ge1$, we obtain
  $$
  K_\mu(r)\le \frac{C''r^\beta}{r\,m_\delta^2 s_\delta^2\,r^{2\beta-2\delta}}
  =C'''\,r^{-\beta-1+2\delta},
  \tag{2.21}
  $$
  which is integrable at $\infty$ because $2\delta<\beta$.

Thus $K_\mu\in L^1(0,\infty)$ and, by (2.2)--(2.3) of Lemma 2.1, the growth bounds on $H$ are as follows. As $p\to0$, $|M_f(p)|\le m_f|p|^{\alpha_-}$, so $|N_\mu(p)|\le |w_1||p|+m_f|p|^{\alpha_-}=O(|p|^{\alpha_-})$ and $D_\mu(p)\to1+w_0>0$, hence
$$
H(p)=O(|p|^{\alpha_--1})\qquad(p\to0).
\tag{2.22}
$$
As $p\to\infty$ in $\Omega$:
- if $w_1>0$, then $|M_f(p)|\le m_f|p|^{\alpha_+}=o(|p|)$, so $D_\mu(p)=w_1p(1+o(1))$ and $N_\mu(p)=w_1p(1+o(1))$, hence $H(p)=O(1/|p|)$;
- if $w_1=0$, then $D_\mu(p)=1+w_0+M_f(p)$ satisfies $|D_\mu(p)|\ge c_0m_f|p|^{\alpha_-}-(1+w_0)\ge c|p|^{\alpha_-}$ for large $|p|$, while $|N_\mu(p)|=|M_f(p)|\le m_f|p|^{\alpha_+}$, hence
  $|H(p)|\le C|p|^{\alpha_+-\alpha_--1}=O(|p|^{-1-\eta})$ with $\eta=1-(\alpha_+-\alpha_-)>0$.

Therefore Lemma 2.2 applies with $\gamma=\alpha_-\in(0,1]$ and yields (2.14). Letting $p\to+\infty$ along the positive real axis, $N_\mu(p)/D_\mu(p)\to1$: if $w_1>0$ because $w_1p$ dominates $M_f$, and if $w_1=0$ because $M_f(p)=\int p^\alpha\mu_f\to\infty$ (at least as $p^{\alpha_-}$). Hence $\int_0^\infty K_\mu(r)\,dr=1$.

Now define, for $z\ge0$ with $Q_\mu(0):=1$,
$$
Q_\mu(z):=\int_0^\infty e^{-zr}K_\mu(r)\,dr.
\tag{2.23}
$$
Since $K_\mu>0$ and $\int K_\mu=1$, we have $0<Q_\mu(z)<1$ for $z>0$ and $Q_\mu(z)\to0$ as $z\to\infty$ by dominated convergence. For every $n\ge0$ and $z>0$, all moments $\int r^n e^{-zr}K_\mu(r)\,dr$ are finite (the exponential beats polynomial growth at infinity, and $K_\mu=O(r^{\alpha_--1})$ at zero), so differentiating under the integral gives
$$
(-1)^n Q_\mu^{(n)}(z)=\int_0^\infty r^n e^{-zr}K_\mu(r)\,dr>0 .
\tag{2.24}
$$
Thus $Q_\mu$ is completely monotone and strictly decreasing. By (2.14) and Fubini for $\operatorname{Re}p>0$,
$$
\int_0^\infty e^{-pz}Q_\mu(z)\,dz
=\int_0^\infty\frac{K_\mu(r)}{p+r}\,dr
=\frac{N_\mu(p)}{pD_\mu(p)},
\tag{2.25}
$$
which is (1.13). The regularity needed for (1.11) holds: $K_\mu$ has the bounds (2.19)--(2.21), so $Q_\mu\in C^\infty(0,\infty)$ and $Q_\mu\in AC_{\mathrm{loc}}([0,\infty))$ with $Q_\mu'\in L^1(0,T)$ for every $T>0$ (indeed, from (2.21), the contribution to $Q_\mu'(z)=-\int r e^{-zr}K_\mu(r)\,dr$ from large $r$ is $O(z^{-1+\beta-2\delta})$ when $w_1=0$, whose exponent lies in $(-1,0)$, and is bounded when $w_1>0$; near $r=0$, $rK_\mu(r)=O(r^{\alpha_-})$ is integrable). Therefore, by (2.25), the Laplace transform of the left side of (1.5) is
$$
D_\mu(p)\cdot\frac{N_\mu(p)}{pD_\mu(p)}-\frac{N_\mu(p)}p=0
\qquad(\operatorname{Re}p>0),
$$
so (1.5) holds a.e. and hence in the mild/classical sense for $z>0$ (all terms are continuous on $z>0$). Uniqueness in the class of at-most-exponential-order solutions follows from Lemma 1.1 and $D_\mu\ne0$ in $\operatorname{Re}p>0$. This proves (i).

Part (ii). Let $w_0=-1$. Then (1.10) gives $N_\mu(p)=D_\mu(p)$ for all $p\in\Omega$, so
$$
D_\mu(p)\Big(\widehat h(p)-\frac{h_0}{p}\Big)=0
\qquad(\operatorname{Re}p>p_0)
\tag{2.26}
$$
by (1.11). Here $D_\mu(p)=w_1p+\int p^\alpha\mu_f(d\alpha)$ is analytic on the connected half-plane $\operatorname{Re}p>0$ and is not identically zero: for real $p>0$, $D_\mu(p)=w_1p+\int p^\alpha\mu_f(d\alpha)$ is a real-analytic function; if $w_1\ne0$, the term $w_1p$ dominates as $p\to+\infty$ and forces a power growth incompatible with identically zero, while if $w_1=0$, $D_\mu(p)=\int p^\alpha\mu_f(d\alpha)>0$ for $p>0$. Since the zeros of a non-identically-zero analytic function are isolated, (2.26) implies $\widehat h(p)=h_0/p$ for all $\operatorname{Re}p>0$. By uniqueness of the Laplace transform, $h(z)=h_0$ for a.e. $z>0$, and hence $h\equiv h_0$ in the assumed locally absolutely continuous class. Conversely, $h\equiv h_0$ indeed solves (1.5): all Caputo derivatives of the constant $h_0$ are $0$ for $\alpha>0$, while the $\alpha=0$ term gives $w_0h_0=-h_0$, which cancels the outer $+h_0$. Thus $Q_\mu\equiv1$. Being a positive constant, it is completely monotone (all derivatives of order $\ge1$ vanish) but not strictly decreasing and $Q_\mu(\infty)=1$.

Part (iii). Suppose for contradiction that $h$ is a completely monotone solution of (1.5) with $h(0+)=1$ (more generally $h_0>0$; the case $h_0=0$ is trivial). A completely monotone function is nonnegative and nonincreasing, hence bounded by $1$; it is automatically locally absolutely continuous on $[0,\infty)$ with $h'\in L^1(0,T)$ for every $T>0$ (because $\int_0^T|h'|=h(0+)-h(T)\le1$), so Lemma 1.1 applies. Therefore its Laplace transform $\widehat h(p)=\int_0^\infty e^{-pz}h(z)\,dz$ exists and is nonnegative for every $p>0$, and is analytic in $\operatorname{Re}p>0$. By (1.11), for $\operatorname{Re}p>p_0$,
$$
D_\mu(p)\widehat h(p)=\frac{N_\mu(p)}{p}.
\tag{2.27}
$$
Both sides are analytic in the connected right half-plane $\operatorname{Re}p>0$: $D_\mu,N_\mu$ are analytic on $\Omega\supset\{\operatorname{Re}p>0\}$ by the principal branch, and $\widehat h$ is analytic there. Hence (2.27) holds for all $\operatorname{Re}p>0$ by the identity theorem. In particular, for every $p>0$ with $D_\mu(p)\ne0$,
$$
\widehat h(p)=\frac{N_\mu(p)}{pD_\mu(p)}.
\tag{2.28}
$$

*Case (a): $1+w_0<0$.* As $p\downarrow0$, $D_\mu(p)\to1+w_0<0$, so $D_\mu(p)<0$ for all sufficiently small $p>0$. On the other hand, we claim $N_\mu(p)>0$ for all sufficiently small $p>0$. If $w_1\ge0$, this is immediate from $N_\mu(p)=w_1p+\int p^\alpha\mu_f\ge\int p^\alpha\mu_f>0$. If $w_1<0$, let $\alpha_+=\sup\operatorname{supp}\mu_f<1$ and $m_f=\mu_f((0,1))>0$; for $0<p<1$, $p^\alpha\ge p^{\alpha_+}$ on $(0,1)$, hence
$$
N_\mu(p)\ge m_f p^{\alpha_+}-|w_1|p
=p^{\alpha_+}\big(m_f-|w_1|p^{1-\alpha_+}\big)>0
$$
once $p<(\min(1,m_f/(2|w_1|)))^{1/(1-\alpha_+)}$. Thus for small $p>0$, $D_\mu(p)<0$, $N_\mu(p)>0$, and (2.28) gives $\widehat h(p)<0$, contradicting $\widehat h(p)\ge0$.

*Case (b): $1+w_0>0$ and $w_1<0$.* Now $D_\mu(p)\to1+w_0>0$ as $p\downarrow0$, while for real $p\to+\infty$,
$$
D_\mu(p)=w_1p+1+w_0+\int p^\alpha\mu_f(d\alpha)
=w_1p\Big(1+o(1)\Big)\longrightarrow-\infty,
$$
because $\int p^\alpha\mu_f\le m_fp^{\alpha_+}=o(p)$ as $p\to\infty$. By continuity of $D_\mu$ on $(0,\infty)$, there exists
$$
p_0:=\inf\{p>0:D_\mu(p)=0\}\in(0,\infty),
\tag{2.29}
$$
with $D_\mu(p)>0$ for $0<p<p_0$ and $D_\mu(p_0)=0$. By the identity (1.10), $N_\mu(p)=D_\mu(p)-(1+w_0)$; hence
$$
N_\mu(p_0)=-(1+w_0)<0.
\tag{2.30}
$$
By continuity, $N_\mu(p)<0$ for $p$ in an interval $(p_0-\varepsilon,p_0)$. For such $p$ we have $D_\mu(p)>0$ and $p>0$, so (2.28) gives $\widehat h(p)<0$, again contradicting $\widehat h(p)\ge0$. This proves (iii). $\square$

### Proposition 2.4 (Pure endpoint signed measures: complete table)

Let $\mu=w_0\delta_0+w_1\delta_1$ with $w_0,w_1\in\mathbb R$ and no fractional part ($\mu_f=0$). Consider (1.5) at $\tau=1$ with $h(0+)=h_0$. Then:

(i) If $w_1\ne0$, the equation is $w_1h'+(1+w_0)h=0$. Its unique solution is
$$
Q(z)=\exp\!\Big(-\frac{1+w_0}{w_1}z\Big).
\tag{2.31}
$$
It is a normalized completely monotone response iff $(1+w_0)/w_1\ge0$:
- if $(1+w_0)/w_1>0$, then $Q$ is completely monotone, strictly decreasing, $0<Q\le1$, $Q(0)=1$, $Q(\infty)=0$;
- if $1+w_0=0$, then $Q\equiv1$ is completely monotone but constant;
- if $(1+w_0)/w_1<0$, then $Q$ grows exponentially and is not completely monotone.

(ii) If $w_1=0$ and $w_0\ne-1$, the equation is $(1+w_0)h=0$, so its only solution on $z>0$ is $h\equiv0$; the datum $h_0\ne0$ is not attained continuously and $Q\equiv0$ is not normalized.

(iii) If $w_1=0$ and $w_0=-1$, the operator vanishes identically: every locally absolutely continuous $h$ with $h(0+)=h_0$ solves the equation, so the solution is nonunique and no distinguished response is selected.

**Proof.** For $w_1\ne0$, direct integration gives (2.31); complete monotonicity of $e^{-r_*z}$ with $r_*=(1+w_0)/w_1$ is equivalent to $r_*\ge0$, with $r_*=0$ giving the constant $1$ and $r_*<0$ giving exponential growth. The cases $w_1=0$ are immediate from the stated equation. $\square$

**Remark 2.5 (Sharpness of the positive-interior hypothesis).** Proposition 2.4 shows that for pure endpoint measures with $w_1<0$ and $w_0<-1$ one has $(1+w_0)/w_1>0$, hence a completely monotone exponential response. For example $\mu=-2\delta_0-\delta_1$ gives $Q(z)=e^{-z}$. By Theorem 2.3(iii), adding any nonzero positive fractional interior part with the same endpoint weights ($w_0=-2$, $w_1=-1$) makes a completely monotone solution impossible. Thus the assumption $\mu_f\ne0$ in Theorem 2.3 is essential, and the pure endpoint case must be kept separate.

### Corollary 2.6 (Endpoint asymptotics in the good regime)

Assume $1+w_0>0$, $w_1\ge0$, and let
$$
\mu_f=\sum_{j=1}^N v_j\delta_{\alpha_j},
\qquad v_j>0,\qquad 0<\alpha_1<\cdots<\alpha_N<1,\quad N\ge1.
\tag{2.32}
$$
Let $Q_\mu$ be the response of Theorem 2.3(i). Then:

(a) (large-$z$ tail, the lowest order dominates)
$$
Q_\mu(z)=\frac{v_1}{(1+w_0)\Gamma(1-\alpha_1)}\,z^{-\alpha_1}\big(1+o(1)\big)
\qquad(z\to\infty).
\tag{2.33}
$$

(b) (short-time cusp when $w_1=0$, the highest order dominates)
$$
1-Q_\mu(z)=\frac{1+w_0}{v_N\,\Gamma(1+\alpha_N)}\,z^{\alpha_N}\big(1+o(1)\big)
\qquad(z\downarrow0).
\tag{2.34}
$$

(c) (short-time expansion when $w_1>0$)
$$
1-Q_\mu(z)=\frac{1+w_0}{w_1}\,z
-\frac{(1+w_0)v_N}{w_1^2\,\Gamma(3-\alpha_N)}\,z^{2-\alpha_N}
+o\!\left(z^{2-\alpha_N}\right)
\qquad(z\downarrow0).
\tag{2.35}
$$
In particular, when $w_1>0$, $Q_\mu$ is differentiable at $0+$ with $Q_\mu'(0+)=-(1+w_0)/w_1$.

**Proof.** We use the elementary endpoint lemma below.

### Lemma 2.7 (Endpoint Laplace asymptotics)

(i) Let $\alpha>0$, $\delta>0$, and let $K$ be locally integrable on $(0,\infty)$ with $K\in L^1(1,\infty)$ and
$K(r)=c\,r^{\alpha-1}(1+O(r^\delta))$ as $r\downarrow0$. Then, as $z\to\infty$,
$$
\int_0^\infty e^{-zr}K(r)\,dr
=c\,\Gamma(\alpha)\,z^{-\alpha}+O(z^{-\alpha-\delta})+O(e^{-z}).
\tag{2.36}
$$

(ii) Let $0<\alpha<1$, $\delta>0$, and let $K$ be locally integrable on $(0,\infty)$ with
$K(r)=c\,r^{-\alpha-1}(1+O(r^{-\delta}))$ as $r\to\infty$ and $K(r)=O(r^{\beta-1})$ as $r\downarrow0$ for some $\beta>0$. Then, as $z\downarrow0$,
$$
1-\int_0^\infty e^{-zr}K(r)\,dr
=c\,\frac{\Gamma(1-\alpha)}{\alpha}\,z^\alpha+o(z^\alpha).
\tag{2.37}
$$

**Proof of Lemma 2.7.** (i) Split at $r=1$. The region $(1,\infty)$ contributes at most $e^{-z}\int_1^\infty K=O(e^{-z})$. On $(0,1)$ write $K(r)=cr^{\alpha-1}+R(r)$ with $|R(r)|\le Cr^{\alpha-1+\delta}$. Then
$$
\int_0^1e^{-zr}cr^{\alpha-1}dr=cz^{-\alpha}\int_0^ze^{-u}u^{\alpha-1}du
=c\Gamma(\alpha)z^{-\alpha}+O(e^{-z}),
$$
while
$$
\left|\int_0^1e^{-zr}R(r)\,dr\right|
\le Cz^{-\alpha-\delta}\int_0^ze^{-u}u^{\alpha-1+\delta}du
=O(z^{-\alpha-\delta}),
$$
since the last integral is bounded as $z\to\infty$. This proves (2.36).

(ii) Write $1-\int_0^\infty e^{-zr}K(r)\,dr=\int_0^\infty(1-e^{-zr})K(r)\,dr$. On $(0,1)$, $1-e^{-zr}\le zr$ and $rK(r)=O(r^\beta)$ is integrable, so this region contributes $O(z)=o(z^\alpha)$ because $\alpha<1$. On $(1,\infty)$ write $K(r)=cr^{-\alpha-1}+R(r)$ with $|R(r)|\le Cr^{-\alpha-1-\delta}$ for $r\ge1$. For the leading term, substitute $u=zr$:
$$
\int_1^\infty(1-e^{-zr})r^{-\alpha-1}\,dr
=z^\alpha\int_z^\infty(1-e^{-u})u^{-\alpha-1}\,du
=z^\alpha\left(I_\alpha+o(1)\right),
$$
where
$$
I_\alpha=\int_0^\infty(1-e^{-u})u^{-\alpha-1}\,du
=\int_0^\infty e^{-t}\left(\int_t^\infty u^{-\alpha-1}\,du\right)dt
=\frac1\alpha\int_0^\infty e^{-t}t^{-\alpha}\,dt
=\frac{\Gamma(1-\alpha)}{\alpha};
$$
here we used $1-e^{-u}=\int_0^ue^{-t}\,dt$ and Fubini. For the remainder, using $1-e^{-zr}\le\min(zr,1)$,
$$
\begin{aligned}
\left|\int_1^\infty(1-e^{-zr})R(r)\,dr\right|
&\le C\int_1^\infty(1-e^{-zr})r^{-\alpha-1-\delta}\,dr\\
&\le C\left(z\int_1^{1/z}r^{-\alpha-\delta}\,dr
+\int_{1/z}^\infty r^{-\alpha-1-\delta}\,dr\right).
\end{aligned}
$$
If $\alpha+\delta<1$, the first term is $O(z^{\alpha+\delta})$; if $\alpha+\delta=1$, it is $O(z\log(1/z))$; if $\alpha+\delta>1$, it is $O(z)$. The second term is $O(z^{\alpha+\delta})$. In all three cases the remainder is $o(z^\alpha)$: in the first case because $\delta>0$; in the second because $z\log(1/z)=o(z^\alpha)$ for $\alpha<1$; in the third because $z=o(z^\alpha)$ for $\alpha<1$. This proves (2.37). $\square$

Now we prove Corollary 2.6. For $r\downarrow0$, with $\delta_1:=\min(\alpha_1,\alpha_2-\alpha_1)>0$ if $N\ge2$ and any $\delta_1\in(0,\alpha_1)$ if $N=1$,
$$
B_f(r)=v_1r^{\alpha_1}\sin(\pi\alpha_1)(1+O(r^{\delta_1})),\qquad
A_f(r)=v_1r^{\alpha_1}\cos(\pi\alpha_1)+O(r^{\alpha_1+\delta_1}),
$$
while $C(r)=1+w_0-w_1r+A_f(r)=1+w_0+O(r^{\alpha_1})+O(r)=1+w_0+O(r^{\delta_0})$ with $\delta_0=\min(\alpha_1,1)>0$ (still positive). Hence
$$
K_\mu(r)=\frac{(1+w_0)v_1\sin(\pi\alpha_1)}{\pi r(1+w_0)^2}\,r^{\alpha_1}\big(1+O(r^{\delta'})\big)
=\frac{v_1\sin(\pi\alpha_1)}{\pi(1+w_0)}\,r^{\alpha_1-1}\big(1+O(r^{\delta'})\big)
\tag{2.38}
$$
for some $\delta'>0$. Applying Lemma 2.7(i) with $c=v_1\sin(\pi\alpha_1)/(\pi(1+w_0))$ and using $\Gamma(\alpha_1)\Gamma(1-\alpha_1)=\pi/\sin(\pi\alpha_1)$ gives (2.33).

If $w_1=0$, then as $r\to\infty$, with $B_f(r)=v_Nr^{\alpha_N}\sin(\pi\alpha_N)(1+O(r^{-\delta}))$, $A_f(r)=v_Nr^{\alpha_N}\cos(\pi\alpha_N)+O(r^{\alpha_N-\delta})$ and $\delta>0$,
$$
C(r)^2+B_f(r)^2=v_N^2r^{2\alpha_N}\big(1+O(r^{-\delta})\big),
$$
so
$$
K_\mu(r)=\frac{(1+w_0)\sin(\pi\alpha_N)}{\pi v_N}\,r^{-\alpha_N-1}\big(1+O(r^{-\delta})\big)
\qquad(r\to\infty).
\tag{2.39}
$$
The $w_1=0$ case of (2.19) gives $K_\mu(r)=O(r^{\alpha_1-1})$ near $0$, so Lemma 2.7(ii) applies with $\alpha=\alpha_N$, $c=(1+w_0)\sin(\pi\alpha_N)/(\pi v_N)$. It yields
$$
1-Q_\mu(z)\sim \frac{(1+w_0)\sin(\pi\alpha_N)}{\pi v_N}\frac{\Gamma(1-\alpha_N)}{\alpha_N}\,z^{\alpha_N}
=\frac{1+w_0}{v_N\Gamma(1+\alpha_N)}\,z^{\alpha_N},
$$
using $\Gamma(1+\alpha_N)=\alpha_N\Gamma(\alpha_N)$ and the reflection formula; this is (2.34).

If $w_1>0$, then as $r\to\infty$,
$$
C(r)=-w_1r+O(r^{\alpha_N}),\qquad
C(r)^2+B_f(r)^2=w_1^2r^2\big(1+O(r^{\alpha_N-1})\big),
$$
and therefore
$$
K_\mu(r)=C_0\,r^{\alpha_N-3}\big(1+O(r^{-\delta})\big),
\qquad
C_0:=\frac{(1+w_0)v_N\sin(\pi\alpha_N)}{\pi w_1^2}>0,
\tag{2.40}
$$
for some $\delta>0$. Note that $rK_\mu(r)=O(r^{\alpha_1})$ near $0$ and $O(r^{\alpha_N-2})$ at infinity, hence $rK_\mu\in L^1(0,\infty)$. From (2.14) and $\int K_\mu=1$,
$$
p\big(1-pH_\mu(p)\big)
=p\left(1-\int_0^\infty\frac{pK_\mu(r)}{p+r}\,dr\right)
=\int_0^\infty\frac{prK_\mu(r)}{p+r}\,dr
\longrightarrow\int_0^\infty rK_\mu(r)\,dr
$$
as $p\to+\infty$ by dominated convergence ($0\le p/(p+r)\le1$). On the other hand, by (1.10),
$$
pH_\mu(p)=\frac{N_\mu(p)}{D_\mu(p)}
=1-\frac{1+w_0}{D_\mu(p)},
\qquad
p\big(1-pH_\mu(p)\big)=\frac{p(1+w_0)}{D_\mu(p)}
\longrightarrow\frac{1+w_0}{w_1},
$$
because $D_\mu(p)\sim w_1p$. Thus
$$
\int_0^\infty rK_\mu(r)\,dr=\frac{1+w_0}{w_1}.
\tag{2.41}
$$
Now write
$$
1-Q_\mu(z)=\int_0^\infty(1-e^{-zr})K_\mu(r)\,dr
=z\int_0^\infty rK_\mu(r)\,dr-R(z),
\tag{2.42}
$$
where
$$
R(z):=\int_0^\infty\big(zr-1+e^{-zr}\big)K_\mu(r)\,dr\ge0
$$
because $u-1+e^{-u}\ge0$ for $u\ge0$. On $(0,1)$, $zr-1+e^{-zr}\le(zr)^2/2$ and $\int_0^1r^2K_\mu(r)\,dr<\infty$ (since $r^2K_\mu(r)=O(r^{\alpha_1+1})$ near $0$), so this region contributes $O(z^2)$. On $(1,\infty)$, insert (2.40). The leading term, with $u=zr$, is
$$
C_0z^{2-\alpha_N}\int_z^\infty(u-1+e^{-u})u^{\alpha_N-3}\,du .
$$
Since $(u-1+e^{-u})u^{\alpha_N-3}=O(u^{\alpha_N-1})$ near $0$ and $O(u^{\alpha_N-2})$ at $\infty$, the integral converges; extending the lower limit to $0$ changes it by
$O(\int_0^zu^{\alpha_N-1}\,du)=O(z^{\alpha_N})$, which after multiplication by $z^{2-\alpha_N}$ is $O(z^2)=o(z^{2-\alpha_N})$ because $2>2-\alpha_N$. The $O(r^{-\delta})$ remainder in (2.40) may be assumed to have $\delta<\alpha_N$; it contributes at most
$$
Cz^{2-\alpha_N+\delta}\int_z^\infty(u-1+e^{-u})u^{\alpha_N-3-\delta}\,du
=O\big(z^{2-\alpha_N+\delta}\big)=o\big(z^{2-\alpha_N}\big),
$$
because near $u=0$ the integrand is $O(u^{\alpha_N-1-\delta})$ (integrable for $\delta<\alpha_N$) and at infinity it is $O(u^{\alpha_N-2-\delta})$. Moreover, for $-2<\operatorname{Re}s<-1$,
$$
\int_0^\infty(e^{-u}-1+u)u^{s-1}\,du=\Gamma(s),
\tag{2.43}
$$
by analytic continuation from the standard Gamma integral (or by two integrations by parts). With $s=\alpha_N-2\in(-2,-1)$ this gives
$$
R(z)=C_0\,\Gamma(\alpha_N-2)\,z^{2-\alpha_N}+o(z^{2-\alpha_N}).
$$
Using $\Gamma(\alpha_N-2)\Gamma(3-\alpha_N)=\pi/\sin(\pi\alpha_N)$ and the definition of $C_0$,
$$
C_0\Gamma(\alpha_N-2)
=\frac{(1+w_0)v_N}{w_1^2\,\Gamma(3-\alpha_N)} .
$$
Combining this with (2.41) and (2.42) yields (2.35). Finally, (2.35) implies $Q_\mu(z)=1-\frac{1+w_0}{w_1}z+o(z)$, so $Q_\mu'(0+)=-(1+w_0)/w_1$. $\square$

**Remark 2.8 (Recovery of the archived formulas).** For $w_0\ge0$, formulas (2.12), (2.33), (2.34), (2.35) reduce to Theorem 2.1(ii), Theorem 2.2(a),(b),(c) of the archived report `results/relativistic_mechanics_findings_iii/swarm_smy59d7ve_m7` (where the factor $1+w_0$ is present in the kernel and in the asymptotic constants). The new point is that the same formulas remain valid for the strictly larger range $-1<w_0<\infty$ with $w_1\ge0$, while $w_0=-1$ is the exact conservation boundary and all other endpoint signs are excluded by Theorem 2.3(iii).

---

## 3. Sharpness, examples, and counterexamples

The classification of Theorem 2.3 for $\mu_f\ne0$ is summarized in the following table (all entries assume $\mu_f\ne0$ positive and compactly supported in $(0,1)$):

| endpoint data | conclusion for the response $Q_\mu$ |
|---|---|
| $1+w_0>0,\ w_1\ge0$ | unique; completely monotone, strictly decreasing, normalized, $Q_\mu(\infty)=0$; density (2.12) |
| $1+w_0=0,\ w_1\in\mathbb R$ | unique; $Q_\mu\equiv1$, completely monotone, not strictly decreasing |
| $1+w_0<0,\ w_1\in\mathbb R$ | no completely monotone solution with $h(0+)=1$ |
| $1+w_0>0,\ w_1<0$ | no completely monotone solution with $h(0+)=1$ |

Thus:

1. **Signed $\alpha=0$ atom.** Negative $w_0$ is allowed precisely down to $w_0>-1$ (provided $w_1\ge0$); at $w_0=-1$ the response is constant; for $w_0<-1$ complete monotonicity is impossible. This answers the open point that signed endpoint atoms at $\alpha=0$ were not treated in the archived report.

2. **Negative $\alpha=1$ atom.** If $\mu_f\ne0$, any $w_1<0$ destroys complete monotonicity (except at the degenerate conservation boundary $w_0=-1$, where the response is constant $1$). This answers the open point that measures with negative $w_1$ were not classified, in the positive-interior class.

3. **Sharpness of $w_0=-1$.** For $\mu_f=\delta_{1/2}$:
   - $w_0=-1/2,\ w_1=0$ gives $D_\mu(p)=\tfrac12+\sqrt p$, $N_\mu(p)=\sqrt p$,
     $$
     H_\mu(p)=\frac{1}{\sqrt p\,(\sqrt p+\tfrac12)},
     \qquad
     Q_\mu(z)=e^{z/4}\operatorname{erfc}\!\Big(\frac{\sqrt z}{2}\Big),
     \tag{3.1}
     $$
     which is completely monotone and strictly decreasing, with tail $Q_\mu(z)\sim 2/(\sqrt{\pi z})$ as $z\to\infty$ (in agreement with (2.33) for $\alpha_1=1/2$). Here $Q_\mu$ is completely monotone with an explicit negative $w_0=-1/2$.
   - $w_0=-1,\ w_1$ arbitrary, $\mu_f=\delta_{1/2}$ gives $D_\mu=N_\mu$, hence $H_\mu(p)=1/p$ and $Q_\mu(z)\equiv1$.
   - $w_0=-2,\ w_1=0$, $\mu_f=\delta_{1/2}$ gives $D_\mu(p)=-1+\sqrt p$ and $N_\mu(p)=\sqrt p$. At $p=1/100$ one has $D_\mu=-9/10<0$, $N_\mu=1/10>0$, so $H_\mu(p)=N_\mu/(pD_\mu)<0$; complete monotonicity is impossible.
   - $w_0=0,\ w_1=-1$, $\mu_f=\delta_{1/2}$ gives $D_\mu(p)=1-p+\sqrt p$. Its first positive zero is
     $$
     p_0=\frac{3+\sqrt5}{2},
     \tag{3.2}
     $$
     because with $q=\sqrt p$ the equation $1-q^2+q=0$ has the positive root $q=(1+\sqrt5)/2$ and $p_0=q^2$. At $p$ immediately below $p_0$, $D_\mu(p)>0$ while $N_\mu(p)=D_\mu(p)-1<0$ (since $D_\mu(p_0)=0$ and $1+w_0=1$), so $H_\mu(p)<0$.
   - The pure endpoint measure $\mu=-2\delta_0-\delta_1$ gives $Q_\mu(z)=e^{-z}$, completely monotone. With the same endpoints $w_0=-2,w_1=-1$ and added $\mu_f=\delta_{1/2}$, one has $D_\mu(p)=-1-p+\sqrt p$, $N_\mu(p)=-p+\sqrt p$, and at $p=1/100$, $D_\mu=-91/100<0$, $N_\mu=9/100>0$, so $H_\mu(1/100)<0$. This is the sharp contrast showing that Proposition 2.4's pure endpoint regime does not survive any nonzero positive fractional part.

4. **No claim of a counterexample with signed interior.** The positive-interior hypothesis is used in two essential ways: $B_f(r)>0$ and the lower bound (2.2). Signed interior measures are not covered by Theorem 2.3; see Section 5.

---

## 4. Consequence for the covariant conservation defect

In the mass-shell kinetic setting of the archived Part VI report and of `results/relativistic_mechanics_findings_ii/swarm_smy587bzq_m7` (Theorem 4.1, equations (4.2)--(4.4)) and `results/relativistic_mechanics_findings_iii/swarm_smy59d7ve_m7` (Corollary 5.1), the distributed-order kinetic relaxation solution is
$$
f(x,p)=f_{\mathrm{eq}}(p)+Q_\mu\!\left(\frac{s_{n,a}(x,p)}{\tau}\right)h_0(x_0(x,p),p),
\tag{4.1}
$$
where $h_0(x_0,p)=f_0(x_0,p)-f_{\mathrm{eq}}(p)\ge0$ is a nonnegative excess on the Cauchy slice, and at events with $s_{n,a}(x,p)>0$,
$$
\partial_\mu N^\mu(x)
=\frac{m}{\tau}\int_{\mathcal H_m^+}Q_\mu'\!\left(\frac{s_{n,a}(x,p)}{\tau}\right)h_0(x_0(x,p),p)\,d\mu_m(p),
\tag{4.2}
$$
$$
u_\nu\partial_\mu T^{\mu\nu}(x)
=\frac{m}{\tau}\int_{\mathcal H_m^+}(u\!\cdot\! p)\,
Q_\mu'\!\left(\frac{s_{n,a}(x,p)}{\tau}\right)h_0(x_0(x,p),p)\,d\mu_m(p).
\tag{4.3}
$$
These are the archived formulas; only the scalar response is changed. Therefore:

**Corollary 4.1.**

1. In the good regime $1+w_0>0$, $w_1\ge0$ of Theorem 2.3(i), $Q_\mu'(z)=-\int_0^\infty r e^{-zr}K_\mu(r)\,dr<0$ for all $z>0$. Hence for every nonnegative excess $h_0\ge0$ that is strictly positive on a set of positive $d\mu_m$-measure,
   $$
   \partial_\mu N^\mu(x)<0,\qquad
   u_\nu\partial_\mu T^{\mu\nu}(x)<0
   \tag{4.4}
   $$
   at every event on the future side of the Cauchy slice, for every future timelike unit $u$. Thus the archived conservation no-go extends to signed endpoint atoms with $w_0\in(-1,0]$ (in fact all $w_0>-1$) and $w_1\ge0$; positivity of the full measure $\mu$ is not necessary for the no-go, only positivity of the fractional interior and the endpoint inequality (2.10).

2. At the conservation threshold $w_0=-1$ of Theorem 2.3(ii), $Q_\mu\equiv1$ so $Q_\mu'\equiv0$. Consequently
   $$
   \partial_\mu N^\mu(x)=0,\qquad
   u_\nu\partial_\mu T^{\mu\nu}(x)=0
   \tag{4.5}
   $$
   for every initial excess $h_0$ (nonnegative or not), and the perturbation is simply carried unchanged along the free mass-shell characteristic. This is an exact conservative linear distributed-order clock:
   $$
   \left(-{}^{C}D^0+w_1\,{}^{C}D^1+\int_{(0,1)}{}^{C}D^\alpha\,\mu_f(d\alpha)\right)h=0,
   $$
   for which constant functions in proper time solve the equation and $Q_\mu\equiv1$. It shows that the fixed-equilibrium conservation no-go of the archived reports requires a positive order measure (or at least the absence of an exact cancellation of the zero-order term by a signed $\alpha=0$ atom).

The above is a statement about the linear relaxation model only; it is not a nonlinear conservative collision operator. See Section 5.

---

## 5. Scope, limitations, and what is not claimed

1. **Interior measure.** Theorem 2.3 assumes $\mu_f\ne0$ is a finite **positive** Borel measure with support in a compact subset of $(0,1)$. General signed interior measures are not classified here. In particular, the signed-kernel criterion of the archived report `results/relativistic_mechanics_findings_iii/swarm_smy59d7ve_m7` (Theorem 3.1, under its non-degeneracy hypothesis $(Z)$) remains the available result for signed interior weights; our theorem neither reproves nor extends it.

2. **Endpoints.** For $\mu_f\ne0$ positive, all real endpoint weights $(w_0,w_1)\in\mathbb R^2$ are completely classified (Theorem 2.3 and the table in Section 3), and the pure endpoint case $\mu_f=0$ is classified separately (Proposition 2.4). No claim is made for endpoint combinations with $\mu_f=0$ beyond Proposition 2.4.

3. **Solution class.** The uniqueness statements are in the class of functions $h\in AC_{\mathrm{loc}}(0,\infty)$ with $h'\in L^1(0,T)$ for each $T>0$, of at most exponential order, and with $h(0+)=h_0$; the obstruction in Theorem 2.3(iii) also excludes any bounded completely monotone solution with $h(0+)=1$. Non-exponential or non-AC pathological solutions are not discussed.

4. **Scope of the kinetic corollary.** Corollary 4.1 concerns the linear distributed-order relaxation equation with a fixed equilibrium, exactly in the setting of the archived reports. It does not construct a conservative fractional collision operator, nor prove a fractional H-theorem, nor address nonlinear kinetic equations, quantum statistics, backreaction, or electromagnetic/gravitational coupling. The question of nonlinear conservative collision operators remains open as in Part VI.

5. **Other distributed-order formulations.** Only the Caputo lower-terminal-$0$ proper-time clock is treated. Weyl--Marchaud or other past-history distributed-order clocks on the mass-shell are not analyzed; the clock scaling (1.6) is special to the Caputo scaling and the cancellation at $w_0=-1$ is a statement about this operator with the convention ${}^{C}D^0=\mathrm{Id}$.

6. **No priority or conjecture claims.** The Stieltjes inversion and classical endpoint Laplace asymptotics used here are standard tools; no literature-priority claim is made. No open conjecture is proved or disproved.

---

## 6. Verification materials

`verify.py` is deterministic (no randomness) and performs, with fixed tolerances and high-precision `mpmath`/`sympy` arithmetic:

1. Symbolic checks: the boundary imaginary-part identity producing $K_\mu(r)$ with the factor $(1+w_0)$; the identity $N_\mu=D_\mu-(1+w_0)$; the pure endpoint ODE residual; the constant solution at $w_0=-1$; Gamma reflection formulas used in the constants.
2. Spectral checks in the good regime for several signed endpoint choices ($w_0<0$, $w_0=0$, $w_0>0$, $w_1=0$, $w_1>0$) and atomic positive $\mu_f$: positivity of $K_\mu$ on a grid, $\int_0^\infty K_\mu=1$, the Stieltjes identity (2.14) at real and complex $p$, positivity/monotonicity/moment signs of $Q_\mu$.
3. Endpoint asymptotics (2.33)--(2.35): ratios of the numerically integrated $Q_\mu$ to the explicit leading terms (and the second-order coefficient when $w_1>0$) in the appropriate regimes, for signed $w_0\in(-1,0)$ as well as $w_0\ge0$.
4. Exact examples: $Q_\mu(z)=e^{z/4}\operatorname{erfc}(\sqrt z/2)$ for $w_0=-1/2,w_1=0,\mu_f=\delta_{1/2}$; the conservation case $w_0=-1$ with $H_\mu(p)=1/p$; the failing cases $w_0=-2,w_1=0$ and $w_0=-2,w_1=1$ with $H_\mu(p)<0$ at small $p$; the negative-$w_1$ cases $w_0=0,w_1=-1$ (exact root $p_0=(3+\sqrt5)/2$) and $w_0=-1/2,w_1=-1$ with a numerically located first positive zero and $H_\mu<0$ just below it; the pure endpoint counterexample $-2\delta_0-\delta_1$ versus the same endpoints with $\mu_f=\delta_{1/2}$.
5. The pure endpoint classification table: ODE residual, normalized initial value, and sign of $r_*=(1+w_0)/w_1$ for all cases, plus the degenerate $w_1=0$ cases.
6. The conservation corollary: strict negativity of $Q_\mu'$ in the good regime from the moment integral, and $Q_\mu'\equiv0$ at $w_0=-1$.

The output in `verify_output.txt` ends with `ALL CHECKS PASSED`.
