# Distributed-order proper-time relaxation beyond positive interior measures: endpoint atoms, an exact signed-kernel criterion, and a sharp counterexample

**Member:** m7, swarm `smy59d7ve`
**Direction:** d5 (proper-time kinetic theory, distributed-order clocks)
**Status:** self-contained report; unless explicitly attributed to archived inputs, all results below are proved here. No literature-priority claim is made.

## Abstract

The accepted follow-up report `results/relativistic_mechanics_findings_ii/swarm_smy587bzq_m7` solved the distributed-order proper-time Caputo relaxation equation for finite positive measures supported in a compact subset of $(0,1)$. Its Remark 4.3 and Scope item 1 left two questions open: (i) what happens when the distributed-order measure has atoms at the endpoints $\alpha=0$ and $\alpha=1$, and (ii) whether signed measures can still produce a positive, integrable, decreasing spectral response. This report settles both in a narrow setting and complements them with a sharp counterexample.

The main results are:

1. **Endpoint theorem (Theorem 2.1, Theorem 2.2).** Let $\mu=w_0\delta_0+w_1\delta_1+\mu_f$ with $w_0,w_1\ge0$ and $\mu_f$ a finite positive measure supported in a compact subset of $(0,1)$. With the conventions ${}^{C}D^0=\mathrm{Id}$ and ${}^{C}D^1=d/dz$, the exact spectral density is
   $$
   K_\mu(r)=\frac{(1+w_0)B_f(r)}{\pi r\big((1+w_0-w_1r+A_f(r))^2+B_f(r)^2\big)},\qquad r>0,
   $$
   with $A_f(r)=\int r^\alpha\cos(\pi\alpha)\,\mu_f(d\alpha)$ and $B_f(r)=\int r^\alpha\sin(\pi\alpha)\,\mu_f(d\alpha)$ when $\mu_f\neq0$; it is positive and normalized and gives a completely monotone response $Q_\mu(z)=\int_0^\infty e^{-zr}K_\mu(r)\,dr$. Pure endpoint cases are explicit: $w_0\delta_0+w_1\delta_1$ ($w_1>0$) gives $Q_\mu(z)=\exp(-(1+w_0)z/w_1)$, while pure $w_0\delta_0$ gives $Q_\mu(z)=0$ for $z>0$. For atomic fractional mixtures the endpoint atoms modify the archived asymptotic constants explicitly: if $0<\alpha_1<\cdots<\alpha_N<1$ and $\mu_f=\sum_{j=1}^N v_j\delta_{\alpha_j}$, then
   $$
   Q_\mu(z)\sim \frac{v_1}{(1+w_0)\Gamma(1-\alpha_1)}\,z^{-\alpha_1}\quad(z\to\infty),
   $$
   and, as $z\downarrow0$, if $w_1=0$,
   $$
   1-Q_\mu(z)\sim \frac{1+w_0}{v_N\Gamma(1+\alpha_N)}\,z^{\alpha_N},
   $$
   whereas if $w_1>0$ the fractional cusp is replaced by a finite derivative:
   $$
   Q_\mu(z)=1-\frac{1+w_0}{w_1}\,z+o(z),
   \qquad\text{and for atomic }\mu_f,\quad
   1-Q_\mu(z)=\frac{1+w_0}{w_1}z-\frac{(1+w_0)v_N}{w_1^2\Gamma(3-\alpha_N)}z^{2-\alpha_N}+o(z^{2-\alpha_N}).
   $$

2. **Exact signed-kernel criterion (Theorem 3.1).** For a finite signed measure $\mu$ supported in $(0,1]$ with $\mu(\{1\})\ge0$, write $M_\mu(p)=\int p^\alpha\mu(d\alpha)$, $D_\mu=1+M_\mu$, and on the cut $p=-r+i0$ write $D_\mu(-r+i0)=1+A(r)+iB(r)$. Under the non-degeneracy hypothesis
   $$
   (Z)\qquad D_\mu(p)\neq0\quad(p\in\mathbb C\setminus(-\infty,0]),\qquad (1+A(r))^2+B(r)^2>0\quad(r>0),
   $$
   the response is $Q_\mu(z)=\int_0^\infty e^{-zr}K_\mu(r)\,dr$ with $K_\mu(r)=B(r)/[\pi r((1+A(r))^2+B(r)^2)]$, and
   $$
   Q_\mu\text{ is completely monotone}\quad\Longleftrightarrow\quad B(r)\ge0\quad\text{for every }r>0.
   $$
   Thus positivity of the weights is sufficient but not necessary.

3. **A signed measure with completely monotone response (Example 3.2).** The signed measure
   $$
   \mu_*=\delta_{1/4}-\delta_{1/2}+\delta_{3/4}
   $$
   has one negative atom yet satisfies $(Z)$ and $B(r)>0$ for every $r>0$; hence its response $Q_{\mu_*}$ is completely monotone, strictly decreasing, with $0<Q_{\mu_*}(z)\le1$, $Q_{\mu_*}(0)=1$, and explicit tails
   $$
   Q_{\mu_*}(z)\sim \frac{z^{-1/4}}{\Gamma(3/4)}\quad(z\to\infty),
   \qquad
   1-Q_{\mu_*}(z)\sim\frac{z^{3/4}}{\Gamma(7/4)}\quad(z\to0).
   $$

4. **Sharp counterexample (Theorem 4.1).** For every $w>0$ and $\varepsilon>0$, the signed measure
   $$
   \mu_{w,\varepsilon}=w\delta_1-\varepsilon\delta_{1/2}
   $$
   has response that takes negative values for arbitrarily large $z$; explicitly, with $q_\pm=(\varepsilon\pm\sqrt{\varepsilon^2-4w})/(2w)$ (principal square roots),
   - if $0<\varepsilon<\sqrt{2w}$, then $Q(z)=-\dfrac{\varepsilon}{\sqrt{\pi z}}+O(z^{-3/2})<0$ for all sufficiently large $z$;
   - if $\varepsilon=\sqrt{2w}$, then $Q(z)=-2\operatorname{Re}(C'q_+e^{iz/w})+o(1)$ is a non-decaying oscillation;
   - if $\sqrt{2w}<\varepsilon<2\sqrt w$, then $Q$ has exponentially growing oscillatory terms and takes negative values unboundedly;
   - if $\varepsilon=2\sqrt w$, then $Q(z)=-\dfrac{4}{w}\,z\,e^{z/w}(1+o(1))\to-\infty$;
   - if $\varepsilon>2\sqrt w$, then $Q(z)=-\dfrac{2}{wq_+(q_+-q_-)}e^{q_+^2z}(1+o(1))\to-\infty$.

   Hence the positivity threshold is exactly $\varepsilon=0$ (at $\varepsilon=0$, $Q(z)=e^{-z/w}$), while the stability/decay threshold is exactly $\varepsilon=\sqrt{2w}$.

All formulas and constants are checked deterministically in `verify.py`; the saved output in `verify_output.txt` ends with `ALL CHECKS PASSED`.

---

## 1. Setting, endpoint conventions and Laplace reduction

We use the mass-shell characteristic setting of the archived Part VI report and of the archived follow-up m7 report: along a future timelike mass-shell characteristic the proper time is $s\ge0$, and the distributed-order scalar relaxation equation for $h=h(s,p)$ is
$$
\int_{[0,1]}\tau^\alpha\,{}^{C}D_s^\alpha h(s)\,\mu(d\alpha)+h(s)=0,
\qquad s>0,
\tag{1.1}
$$
with initial datum $h(0)=h_0$ at the Cauchy slice. Here $\mu$ is a finite signed Borel measure on $[0,1]$ and $\tau>0$ is the clock scale. The endpoint conventions are
$$
{}^{C}D^0 h=h,\qquad {}^{C}D^1 h=h',
\tag{1.2}
$$
and for $0<\alpha<1$, ${}^{C}D^\alpha$ is the Caputo derivative
$$
{}^{C}D_s^\alpha h(s)=\frac1{\Gamma(1-\alpha)}\int_0^s(s-r)^{-\alpha}h'(r)\,dr .
\tag{1.3}
$$
We consider $h\in AC_{\mathrm{loc}}(0,\infty)$ with $h'\in L^1(0,T)$ for every $T>0$ and at most exponential growth.

Put $z=s/\tau$ and $\tilde h(z)=h(\tau z)$. Since ${}^{C}D_s^\alpha h(s)=\tau^{-\alpha}\,{}^{C}D_z^\alpha\tilde h(z)$ for $0<\alpha\le1$ and the $\alpha=0$ term is unchanged, the factor $\tau^\alpha$ cancels in (1.1). Thus, after solving the equation at $\tau=1$, the physical response is $h(s)=Q_\mu(s/\tau)h_0$. In the rest of the report we set $\tau=1$ and use the variable $z$; all constants below refer to $z=s/\tau$.

For a finite signed measure $\mu$ on $[0,1]$, write
$$
w_0=\mu(\{0\}),\qquad w_1=\mu(\{1\}),\qquad \mu=\mu_f+w_0\delta_0+w_1\delta_1,
\tag{1.4}
$$
where $\mu_f$ is supported in $(0,1)$, and define for $p\in\mathbb C\setminus(-\infty,0]$ (principal branch $p^\alpha=e^{\alpha\log p}$, and $p^0=1$)
$$
M_\mu(p):=\int_{[0,1]}p^\alpha\,\mu(d\alpha),
\qquad
D_\mu(p):=1+M_\mu(p),
\qquad
N_\mu(p):=M_\mu(p)-w_0=w_1p+\int_{(0,1)}p^\alpha\,\mu_f(d\alpha).
\tag{1.5}
$$
For $p=-r+i0$ with $r>0$ and $0<\alpha<1$, $p^\alpha=r^\alpha e^{i\pi\alpha}$. We write
$$
A_f(r):=\int_{(0,1)}r^\alpha\cos(\pi\alpha)\,\mu_f(d\alpha),
\qquad
B_f(r):=\int_{(0,1)}r^\alpha\sin(\pi\alpha)\,\mu_f(d\alpha).
\tag{1.6}
$$

### Proposition 1.1 (Laplace identity)

Let $h$ satisfy (1.1) at $\tau=1$ in the class above, with right limit $h(0+)=h_0$ at $0$ (for measures whose solution is continuous at $0$; the pure $\delta_0$ case is treated separately in Theorem 2.1). Then for $\Re p>0$,
$$
D_\mu(p)\,\widehat h(p)=\frac{N_\mu(p)}{p}\,h_0,
\qquad\text{where}\quad \widehat h(p)=\int_0^\infty e^{-ps}h(s)\,ds.
\tag{1.7}
$$
Consequently, if $D_\mu(p)\ne0$ for $\Re p>0$, the Laplace transform of the response is uniquely
$$
H_\mu(p):=\frac{\widehat h(p)}{h_0}=\frac{N_\mu(p)}{p\,D_\mu(p)}.
\tag{1.8}
$$

**Proof.** For $0<\alpha\le1$ and $h\in AC_{\mathrm{loc}}(0,\infty)$, $h'\in L^1(0,T)$, integration by parts and Fubini (the Dirichlet integral $\int_0^\infty e^{-pu}u^{-\alpha}du/\Gamma(1-\alpha)=p^{\alpha-1}$) give
$$
\mathcal L\{{}^{C}D^\alpha h\}(p)=p^\alpha\widehat h(p)-p^{\alpha-1}h(0+).
\tag{1.9}
$$
For $\alpha=0$, $\mathcal L\{{}^{C}D^0h\}=\widehat h$. Multiplying (1.9) by $1$, integrating against $\mu(d\alpha)$ on $(0,1]$, adding the $\alpha=0$ and the outer $+h$ terms gives
$$
\Big(1+w_0+\int_{(0,1]}p^\alpha\,\mu(d\alpha)\Big)\widehat h(p)
=\frac{h_0}{p}\int_{(0,1]}p^\alpha\,\mu(d\alpha).
$$
The bracket is $D_\mu(p)=1+M_\mu(p)$ and the right side is $N_\mu(p)h_0/p$. $\square$

**Remark 1.2 (Pure $\delta_0$).** If $\mu=w_0\delta_0$ with $w_0\ge0$, equation (1.1) reads $(1+w_0)h=0$ for $z>0$. Hence $h(z)=0$ for $z>0$ for every initial datum; the datum is not attained continuously unless $h_0=0$. In Laplace terms $N_\mu\equiv0$ and $H_\mu\equiv0$. All other positive endpoint mixtures below are continuous at $0$ with $h(0+)=h_0$ and satisfy (1.7).

---

## 2. Positive measures with endpoint atoms $\alpha=0$ and $\alpha=1$

### Theorem 2.1 (Spectral kernel with endpoint atoms)

Let $\mu=w_0\delta_0+w_1\delta_1+\mu_f$ with $w_0,w_1\ge0$ and $\mu_f\ge0$ a finite positive measure supported in a compact subset $[\alpha_-,\alpha_+]\subset(0,1)$. Assume $\mu\ne0$.

(i) $D_\mu(p)=1+w_0+w_1p+\int_{(0,1)}p^\alpha\mu_f(d\alpha)$ has no zero in $\mathbb C\setminus(-\infty,0]$ and satisfies $\Re D_\mu(p)>0$ for $\Re p>0$.

(ii) If $\mu_f\ne0$, define $A_f,B_f$ by (1.6) (so $B_f(r)>0$ for all $r>0$) and
$$
K_\mu(r):=\frac{(1+w_0)B_f(r)}
{\pi r\big((1+w_0-w_1r+A_f(r))^2+B_f(r)^2\big)},\qquad r>0.
\tag{2.1}
$$
Then $K_\mu$ is continuous and strictly positive on $(0,\infty)$, integrable, normalized by
$$
\int_0^\infty K_\mu(r)\,dr=1,
\tag{2.2}
$$
and, for every $p\in\mathbb C\setminus(-\infty,0]$,
$$
\int_0^\infty \frac{K_\mu(r)}{p+r}\,dr=\frac{N_\mu(p)}{p(1+M_\mu(p))}=H_\mu(p).
\tag{2.3}
$$
Hence the response
$$
Q_\mu(z):=\int_0^\infty e^{-zr}K_\mu(r)\,dr,\qquad z>0,\qquad Q_\mu(0):=1,
\tag{2.4}
$$
is completely monotone, strictly decreasing, and satisfies $0<Q_\mu(z)<1$ for $z>0$, $\lim_{z\to\infty}Q_\mu(z)=0$. It is the unique at-most-exponential-order solution of (1.1) with $h(0)=h_0$.

(iii) If $\mu_f=0$ and $w_1>0$, then
$$
Q_\mu(z)=\exp\!\Big(-\frac{1+w_0}{w_1}z\Big),\qquad z\ge0,
\tag{2.5}
$$
which is the Stieltjes transform with a single atom $K_\mu=\delta_{r_*}$ at $r_*=(1+w_0)/w_1$. If $\mu_f=0$ and $w_1=0$ (pure $w_0\delta_0$, $w_0>0$), then $Q_\mu(z)=0$ for $z>0$ (Remark 1.2).

**Proof.** (i) For $\Im p>0$, $\arg p\in(0,\pi)$, so $\Im p^\alpha=|p|^\alpha\sin(\alpha\arg p)>0$ on $(0,1)$, and $\Im(w_1p)=w_1\Im p\ge0$. Hence $\Im D_\mu(p)>0$ whenever $w_1>0$ or $\mu_f\ne0$; by conjugation $\Im D_\mu(p)<0$ for $\Im p<0$. On $(0,\infty)$, $D_\mu>0$. If $w_1=\mu_f=0$, then $D_\mu=1+w_0>0$. Thus $D_\mu$ has no zero in the slit plane and $\Re D_\mu(p)>0$ in the right half-plane (the same imaginary-part argument applies there since $\arg p\in(-\pi/2,\pi/2)$ gives $\Re p^\alpha>0$ and $\Re(w_1p)>0$).

(ii) Let $\mu_f\ne0$. On the upper side of the cut, $p=-r+i0$, write $p^\alpha=r^\alpha e^{i\pi\alpha}$, so
$$
M_\mu(-r+i0)=w_0-w_1r+A_f(r)+iB_f(r),
\quad
N_\mu(-r+i0)=-w_1r+A_f(r)+iB_f(r).
$$
Put $C(r)=1+w_0-w_1r+A_f(r)$ and $X(r)=A_f(r)-w_1r$, so $N=X+iB_f$ and $D=C+iB_f$ with $C-X=1+w_0$. Then
$$
H_\mu(-r+i0)=\frac{N}{(-r)D}
=-\frac1r\,\frac{X+iB_f}{C+iB_f}.
$$
The imaginary part of $(X+iB_f)/(C+iB_f)=(X+iB_f)(C-iB_f)/(C^2+B_f^2)$ is $B_f(C-X)/(C^2+B_f^2)=B_f(1+w_0)/(C^2+B_f^2)$. Therefore
$$
K_\mu(r)=-\frac1\pi\Im H_\mu(-r+i0)
=\frac{(1+w_0)B_f(r)}{\pi r(C(r)^2+B_f(r)^2)}>0,
\tag{2.6}
$$
which is (2.1). Since $\mu_f$ is a positive nonzero measure and $\alpha>0$ on its support, $B_f(r)>0$ for all $r>0$. Near $r=0$, $A_f,B_f=O(r^{\alpha_-})$ so $K_\mu(r)=O(r^{\alpha_--1})$, integrable; near $r=\infty$, if $w_1=0$ the leading fractional order $\beta=\sup\operatorname{supp}\mu_f\in(0,1)$ gives $K_\mu(r)=O(r^{-\beta-1})$ (with the same elementary estimate as in the archived Lemma 2.1), and if $w_1>0$ then $C(r)\sim-w_1r$ dominates while $B_f(r)=O(r^{\beta})$, so $K_\mu(r)=O(r^{\beta-3})$, also integrable at infinity. Moreover $H_\mu$ is holomorphic on $\mathbb C\setminus(-\infty,0]$, $H_\mu(\bar p)=\overline{H_\mu(p)}$, and
$$
\lim_{p\downarrow0}pH_\mu(p)=\lim_{p\downarrow0}\frac{N_\mu(p)}{D_\mu(p)}=0,\qquad
\lim_{p\to\infty}H_\mu(p)=0,
$$
while $\lim_{p\to\infty}pH_\mu(p)=\lim_{p\to\infty}N_\mu(p)/D_\mu(p)=1$ (if $w_1>0$ the term $w_1p$ dominates; if $w_1=0$, $N_\mu=D_\mu-(1+w_0)$ and $M_\mu(p)\to\infty$ in modulus since $\mu_f$ has positive top order). The standard Stieltjes inversion theorem (the same tool as in the archived Lemma 2.1: apply Cauchy's formula on a keyhole contour around the cut; the bounds above justify the contour limits) yields
$$
H_\mu(p)=\int_0^\infty\frac{K_\mu(r)}{p+r}\,dr,\qquad p\in\mathbb C\setminus(-\infty,0].
\tag{2.7}
$$
Letting $p\to+\infty$ and using dominated convergence gives $\int K_\mu=\lim_{p\to\infty}pH_\mu(p)=1$, proving (2.2). Now (2.4) is the Laplace transform of $K_\mu$, and (2.3) follows from (2.7) and Fubini for $\Re p>0$: $\int_0^\infty e^{-pz}Q_\mu(z)dz=\int K_\mu(r)/(p+r)dr=H_\mu(p)$. Complete monotonicity, strict decrease, normalization and limits follow from $K_\mu>0$ and $\int K_\mu=1$ exactly as in the archived Theorem 2.2. Equation (1.1) holds by Proposition 1.1 and uniqueness of the Laplace transform; uniqueness in the class of at-most-exponential-order solutions follows from (1.7) because $D_\mu$ has no zero in $\Re p>0$ (indeed in the slit plane).

(iii) If $\mu_f=0$ and $w_1>0$, then $N_\mu=w_1p$, $D_\mu=1+w_0+w_1p$ and
$$
H_\mu(p)=\frac{w_1}{1+w_0+w_1p}=\frac{1}{p+(1+w_0)/w_1},
$$
whose inverse Laplace transform is (2.5). Since $H_\mu(p)=\int (p+r)^{-1}\delta_{r_*}(dr)$ with $r_*>0$, this is a completely monotone response with the single atom stated. The pure $\delta_0$ case is Remark 1.2. $\square$

### Theorem 2.2 (Asymptotics with endpoint atoms)

Let $\mu=w_0\delta_0+w_1\delta_1+\sum_{j=1}^N v_j\delta_{\alpha_j}$ with $w_0,w_1\ge0$, $N\ge0$, $v_j>0$, $0<\alpha_1<\cdots<\alpha_N<1$ (empty sums if $N=0$).

(a) If $\mu_f\ne0$ (i.e. $N\ge1$), then as $z\to\infty$,
$$
Q_\mu(z)\sim \frac{v_1}{(1+w_0)\Gamma(1-\alpha_1)}\,z^{-\alpha_1}\qquad (z\to\infty).
\tag{2.8}
$$

(b) If $w_1=0$ and $N\ge1$, then as $z\downarrow0$,
$$
1-Q_\mu(z)\sim \frac{1+w_0}{v_N\Gamma(1+\alpha_N)}\,z^{\alpha_N}.
\tag{2.9}
$$

(c) If $w_1>0$, then $Q_\mu$ is differentiable at $0+$ with
$$
1-Q_\mu(z)=\frac{1+w_0}{w_1}\,z+o(z)\qquad(z\downarrow0),
\tag{2.10}
$$
and if $N\ge1$,
$$
1-Q_\mu(z)=\frac{1+w_0}{w_1}\,z
-\frac{(1+w_0)v_N}{w_1^2\Gamma(3-\alpha_N)}\,z^{2-\alpha_N}+o(z^{2-\alpha_N}).
\tag{2.11}
$$
If $N=0$ and $w_1>0$, the exact formula is (2.5).

**Proof.** (a) For $r\downarrow0$, $A_f(r)=v_1r^{\alpha_1}\cos(\pi\alpha_1)(1+O(r^{\alpha_2-\alpha_1}))$, $B_f(r)=v_1r^{\alpha_1}\sin(\pi\alpha_1)(1+O(r^{\alpha_2-\alpha_1}))$, and $C(r)=1+w_0+O(r^{\alpha_1})+O(r)$. Hence
$$
K_\mu(r)=\frac{(1+w_0)v_1\sin(\pi\alpha_1)}{\pi r(1+w_0)^2}\,r^{\alpha_1}\big(1+O(r^{\alpha'})\big)
=\frac{v_1\sin(\pi\alpha_1)}{\pi(1+w_0)}r^{\alpha_1-1}\big(1+O(r^{\alpha'})\big)
$$
for some $\alpha'>0$. Watson's lemma applied to (2.4) (split $(0,\infty)$ at $1$; the region $r\ge1$ contributes $O(e^{-z})$) gives
$$
Q_\mu(z)=\frac{v_1\sin(\pi\alpha_1)}{\pi(1+w_0)}\Gamma(\alpha_1)z^{-\alpha_1}(1+o(1))
=\frac{v_1}{(1+w_0)\Gamma(1-\alpha_1)}z^{-\alpha_1}(1+o(1)),
$$
using $\Gamma(\alpha_1)\Gamma(1-\alpha_1)=\pi/\sin(\pi\alpha_1)$.

(b) If $w_1=0$ and $r\to\infty$, then $A_f(r),B_f(r)\sim v_Nr^{\alpha_N}e^{i\pi\alpha_N}$, so $C(r)^2+B_f(r)^2\sim v_N^2r^{2\alpha_N}$ and
$$
K_\mu(r)=\frac{(1+w_0)\sin(\pi\alpha_N)}{\pi v_N}\,r^{-\alpha_N-1}(1+O(r^{-\alpha'})).
$$
Using $1-Q_\mu(z)=\int_0^\infty(1-e^{-zr})K_\mu(r)\,dr$, splitting at $r=1$, noting that the compact region contributes $O(z)$ (since $rK_\mu(r)\sim r^{\alpha_1}$ near $0$ is integrable), and using
$$
\int_0^\infty(1-e^{-u})u^{-\alpha_N-1}\,du=\frac{\Gamma(1-\alpha_N)}{\alpha_N},
\tag{2.12}
$$
gives (2.9) after $\Gamma(1+\alpha_N)=\alpha_N\Gamma(\alpha_N)$ and $\Gamma(\alpha_N)\Gamma(1-\alpha_N)=\pi/\sin(\pi\alpha_N)$. The remainder is $o(z^{\alpha_N})$ by the standard Watson/Karamata argument already used in the archived Proposition 3.2.

(c) Suppose $w_1>0$. For $r\to\infty$, $C(r)=-w_1r+O(r^{\alpha_N})$ dominates and $C^2+B_f^2\sim w_1^2r^2$, while $B_f(r)=v_Nr^{\alpha_N}\sin(\pi\alpha_N)+o(r^{\alpha_N})$. Hence
$$
K_\mu(r)=\frac{(1+w_0)v_N\sin(\pi\alpha_N)}{\pi w_1^2}\,r^{\alpha_N-3}(1+o(1)),
\tag{2.13}
$$
which is integrable against $r\,dr$ at infinity (since $\alpha_N<1<2$) and against $dr$ near $0$. Thus $rK_\mu(r)\in L^1(0,\infty)$ and, by dominated convergence, $Q_\mu$ has right derivative
$$
Q_\mu'(0+)=-\int_0^\infty rK_\mu(r)\,dr.
$$
To evaluate the integral, use $H_\mu(p)=\int K_\mu/(p+r)$ and dominated convergence:
$$
pH_\mu(p)=\int_0^\infty\frac{pK_\mu(r)}{p+r}\,dr
=1-\int_0^\infty\frac{rK_\mu(r)}{p+r}\,dr,
$$
so $p(1-pH_\mu(p))\to\int rK_\mu\,dr$ as $p\to\infty$. On the other hand $D_\mu=N_\mu+(1+w_0)$, hence
$$
p\big(1-pH_\mu(p)\big)=p\Big(1-\frac{N_\mu}{D_\mu}\Big)=\frac{p(1+w_0)}{D_\mu(p)}
\longrightarrow \frac{1+w_0}{w_1}.
$$
Therefore $\int rK_\mu=(1+w_0)/w_1$ and $Q_\mu'(0+)=-(1+w_0)/w_1$. Integrating $Q_\mu'(z)=-\int r e^{-zr}K_\mu\,dr$ gives the first-order formula (2.10) by dominated convergence.

For the second-order term in the atomic case, use the kernel expansion (2.13) more precisely. With $C_0:= (1+w_0)v_N\sin(\pi\alpha_N)/(\pi w_1^2)$,
$$
K_\mu(r)=C_0\,r^{\alpha_N-3}\big(1+O(r^{-\delta})\big)\qquad(r\to\infty)
\tag{2.13a}
$$
for some $\delta>0$ (the next terms come from the lower fractional orders, from the $2(1+w_0+A_f)$ term in $C(r)^2+B_f^2$ and from the expansion of $(1+A_f)^2+B_f^2$ in powers of $r^{-1}$; all are of order $r^{\alpha_N-3-\delta}$). Write
$$
1-Q_\mu(z)=\int_0^\infty(1-e^{-zr})K_\mu(r)\,dr
=z\int_0^\infty rK_\mu(r)\,dr-R(z),
$$
where $R(z):=\int_0^\infty\big(zr-1+e^{-zr}\big)K_\mu(r)\,dr\ge0$ (since $u-1+e^{-u}\ge0$ for $u\ge0$). For $0<r<1$ one has $zr-1+e^{-zr}\le (zr)^2/2$ for small $z$, and $\int_0^1r^2K_\mu(r)\,dr<\infty$ because $K_\mu(r)=O(r^{\alpha_1-1})$ near $0$; this region contributes $O(z^2)$. On $(1,\infty)$ insert (2.13a) and scale $u=zr$:
$$
R_{\rm tail}(z)
=C_0z^{2-\alpha_N}\int_z^\infty(u-1+e^{-u})u^{\alpha_N-3}\,du
+o(z^{2-\alpha_N}).
$$
The integral converges at both ends (near $u=0$, $u-1+e^{-u}\sim u^2/2$ so the integrand is $\sim \frac12u^{\alpha_N-1}$; at $\infty$ it is $O(u^{\alpha_N-2})$, integrable since $\alpha_N<1$), and extending the lower limit from $z$ to $0$ changes it by $O(z^{\alpha_N})$. Moreover, for $-2<\Re s<-1$,
$$
\int_0^\infty(e^{-u}-1+u)u^{s-1}\,du=\Gamma(s)
$$
(by analytic continuation from the standard Gamma integral, or by two integrations by parts). With $s=\alpha_N-2$ and $\Gamma(\alpha_N-2)\Gamma(3-\alpha_N)=\pi/\sin(\pi\alpha_N)$ this gives
$$
R(z)=C_0\Gamma(\alpha_N-2)z^{2-\alpha_N}+o(z^{2-\alpha_N})
=\frac{(1+w_0)v_N}{w_1^2\Gamma(3-\alpha_N)}z^{2-\alpha_N}+o(z^{2-\alpha_N}).
$$
Since $2-\alpha_N\in(1,2)$, this term dominates $O(z^2)$. Combining with $\int rK_\mu=(1+w_0)/w_1$ yields
$$
1-Q_\mu(z)=\frac{1+w_0}{w_1}z
-\frac{(1+w_0)v_N}{w_1^2\Gamma(3-\alpha_N)}z^{2-\alpha_N}+o(z^{2-\alpha_N}),
$$
which is (2.11). $\square$

### Remark 2.3 (Recovery of the archived theorem)

Setting $w_0=w_1=0$ in (2.1), (2.8), (2.9) recovers exactly Lemma 2.1, Theorem 3.1 of the archived m7 report:
$$
K_\mu(r)=\frac{B_f(r)}{\pi r((1+A_f(r))^2+B_f(r)^2)},\qquad
Q_\mu(z)\sim\frac{v_1}{\Gamma(1-\alpha_1)}z^{-\alpha_1},\qquad
1-Q_\mu(z)\sim\frac{z^{\alpha_N}}{v_N\Gamma(1+\alpha_N)}.
$$
Thus Theorem 2.1--2.2 close Scope item 1 and the endpoint part of Remark 4.4 of that report.

---

## 3. An exact signed-kernel criterion

Let $\mu$ be a finite signed Borel measure supported in $(0,1]$ (so no atom at $0$) with $w_1=\mu(\{1\})\ge0$. Set
$$
M_\mu(p)=\int_{(0,1]}p^\alpha\,\mu(d\alpha),\qquad D_\mu(p)=1+M_\mu(p).
\tag{3.1}
$$
For $r>0$, define the boundary values on the upper side of the cut:
$$
D_\mu(-r+i0)=1+A(r)+iB(r),\qquad
A(r)=-w_1r+\int_{(0,1)}r^\alpha\cos(\pi\alpha)\,\mu(d\alpha),\quad
B(r)=\int_{(0,1)}r^\alpha\sin(\pi\alpha)\,\mu(d\alpha).
\tag{3.2}
$$
Here the atom at $\alpha=1$ contributes the real term $-w_1r$ to $A$ and zero to $B$, because $\sin\pi=0$.

### Theorem 3.1 (Signed complete-monotonicity criterion)

Keep the notation above and assume the non-degeneracy hypothesis
$$
(Z)\qquad
D_\mu(p)\ne0\quad\text{for all }p\in\mathbb C\setminus(-\infty,0],
\qquad
(1+A(r))^2+B(r)^2>0\quad\text{for all }r>0.
\tag{3.3}
$$
Define
$$
K_\mu(r):=\frac{B(r)}{\pi r\big((1+A(r))^2+B(r)^2\big)},\qquad r>0.
\tag{3.4}
$$
Then:

(i) $K_\mu$ is continuous and integrable against $(1+r)^{-1}$ on $(0,\infty)$, and for every $p\in\mathbb C\setminus(-\infty,0]$,
$$
H_\mu(p)=\frac{M_\mu(p)}{p(1+M_\mu(p))}=\int_0^\infty\frac{K_\mu(r)}{p+r}\,dr.
\tag{3.5}
$$
Thus the Laplace response is $Q_\mu(z)=\int_0^\infty e^{-zr}K_\mu(r)\,dr$.

(ii) $Q_\mu$ is completely monotone if and only if $B(r)\ge0$ for every $r>0$.

(iii) If $B(r)\ge0$ for all $r>0$, then (for $\mu\ne0$)
$$
\int_0^\infty K_\mu(r)\,dr=1,\qquad 0<Q_\mu(z)\le1,\quad Q_\mu(0)=1,\quad \lim_{z\to\infty}Q_\mu(z)=0,
$$
and $Q_\mu$ is strictly decreasing on $(0,\infty)$.

**Proof.** Under $(Z)$ the function $H_\mu(p)=M_\mu(p)/[p(1+M_\mu(p))]$ is holomorphic on the slit plane, satisfies $H_\mu(\bar p)=\overline{H_\mu(p)}$, and its boundary values satisfy $K_\mu(r)=-\frac1\pi\Im H_\mu(-r+i0)$: indeed, on $p=-r+i0$, $M=-w_1r+A_f+iB=:X+iB$ and $D=1+X+iB=:C+iB$ with $C-X=1$, so the same calculation as in (2.6) gives
$$
-\frac1\pi\Im H_\mu(-r+i0)
=-\frac1\pi\Im\Big[-\frac1r\frac{X+iB}{C+iB}\Big]
=\frac{B}{\pi r(C^2+B^2)},
$$
which is (3.4). Because $\mu$ is supported in a compact subset of $(0,1]$, as $p\to0$ one has $M_\mu(p)=O(|p|^{\alpha_-})\to0$ for some $\alpha_->0$ (if there is a fractional part; if $\mu=w_1\delta_1$, $(Z)(b)$ fails at $r=1/w_1$, so this case is excluded), hence $pH_\mu(p)=M_\mu/(1+M_\mu)\to0$ and $H_\mu(p)=O(|p|^{\alpha_--1})$ near $0$. As $p\to\infty$, either $w_1>0$ and $M_\mu\sim w_1p$, or $w_1=0$ and the top fractional coefficient $c\ne0$ gives $|M_\mu(p)|\sim |c|\,|p|^{\beta}$ with $\beta\in(0,1)$; in both cases $|M_\mu|\to\infty$, so $pH_\mu(p)=M_\mu/(1+M_\mu)\to1$ and $H_\mu(p)\sim1/p$. The boundary density $K_\mu$ is $O(r^{\alpha_--1})$ near $0$ and $O(r^{-\beta-1})$ (or $O(r^{\beta-3})$ if $w_1>0$) at infinity, hence locally integrable with the bounds needed for the Cauchy representation (the signed form of the Stieltjes inversion formula, obtained by Cauchy's integral formula on a keyhole contour around the cut). Applying it gives (3.5) (with zero atom at $r=0$ and zero constant term at $\infty$).

(ii) If $B\ge0$ on $(0,\infty)$, then $K_\mu\ge0$ and (3.5) represents $H_\mu$ as a Stieltjes transform of the positive measure $K_\mu(r)\,dr$, so $Q_\mu$ is completely monotone by Bernstein's theorem. Conversely, if $Q_\mu$ is completely monotone, then $H_\mu$ is the Stieltjes transform of the positive measure $\nu$ on $[0,\infty)$ associated with $Q_\mu$; uniqueness of the Stieltjes representation (or the boundary inversion formula, under $(Z)$) implies $\nu(dr)=K_\mu(r)\,dr$ with $K_\mu\ge0$ a.e. Since $r>0$ and the denominator in (3.4) is positive, $K_\mu\ge0$ implies $B(r)\ge0$ for all $r>0$.

(iii) If $B\ge0$ and $\mu\ne0$, then $K_\mu\ge0$ and $K_\mu$ is not identically zero. Indeed, if $B\equiv0$ then the finite signed measure $\nu(d\alpha)=\sin(\pi\alpha)\mu(d\alpha)$ on $(0,1)$ satisfies $\int_0^1r^\alpha\nu(d\alpha)=0$ for all $r>0$, i.e. its bilateral Laplace transform $\int_0^1e^{-t\alpha}\nu(d\alpha)$ vanishes for all real $t$, hence $\nu=0$ and $\mu$ is concentrated at $\alpha=1$; but $\mu=w_1\delta_1$ violates $(Z)(b)$ at $r=1/w_1$. Thus $B\not\equiv0$. Since $B$ is real analytic on $(0,\infty)$ and nonnegative, its zero set is discrete, so $K_\mu>0$ outside a discrete set and $\int r e^{-zr}K_\mu(r)dr>0$ for every $z>0$. The normalization $\int K_\mu=1$ follows from $\int K_\mu=\lim_{p\to\infty}pH_\mu(p)=1$; then $0<Q_\mu(z)<1$, $Q_\mu(0)=1$, $Q_\mu(\infty)=0$, and $Q_\mu'(z)=-\int re^{-zr}K_\mu(r)dr<0$. $\square$

### Example 3.2 (A signed measure whose response is completely monotone)

Let
$$
\mu_*=\delta_{1/4}-\delta_{1/2}+\delta_{3/4},\qquad
M_*(p)=p^{1/4}-p^{1/2}+p^{3/4}.
\tag{3.6}
$$
Then $\mu_*$ has negative total weight on the middle order ($-1$ at $\alpha=1/2$), yet $Q_{\mu_*}$ is completely monotone and strictly decreasing.

**Proof.** Write $p=\rho e^{i\theta}$ in the upper half-plane, $\theta\in(0,\pi)$. Put $x=\theta/4\in(0,\pi/4)$ and $t=\rho^{1/4}>0$, $c=\cos x\in(\sqrt2/2,1)$. Then
$$
\begin{aligned}
\Im M_*(p)
&=t\sin x-t^2\sin(2x)+t^3\sin(3x)\\
&=t\sin x\big[1-2tc+t^2(4c^2-1)\big].
\end{aligned}
\tag{3.7}
$$
The quadratic in $t$ has leading coefficient $4c^2-1>0$ and discriminant $4c^2-4(4c^2-1)=4(1-3c^2)<0$ because $c^2>1/2>1/3$. Hence the bracket is positive for all $t>0$, so $\Im M_*(p)>0$ in the upper half-plane. By conjugation, $\Im M_*(p)<0$ in the lower half-plane. On the positive real axis, with $t=p^{1/4}>0$,
$$
M_*(p)=t-t^2+t^3=t\big[(t-\tfrac12)^2+\tfrac34\big]>0.
\tag{3.8}
$$
Thus $D_{\mu_*}=1+M_*$ has imaginary part $\Im M_*\ne0$ off the real axis and is $>1$ on $(0,\infty)$; hence $D_{\mu_*}$ has no zero in $\mathbb C\setminus(-\infty,0]$, which is $(Z)(a)$.

On the cut write $t=r^{1/4}>0$. Then
$$
A(r)=\frac{\sqrt2}{2}(t-t^3),\qquad
B(r)=\frac{\sqrt2}{2}\,t\big(1-\sqrt2\,t+t^2\big)
=\frac{\sqrt2}{2}\,t\big[(t-1/\sqrt2)^2+1/2\big]>0.
\tag{3.9}
$$
Thus $(Z)(b)$ holds as well. By Theorem 3.1, $Q_{\mu_*}$ is completely monotone and strictly decreasing, with $0<Q_{\mu_*}<1$, $Q_{\mu_*}(0)=1$. Its spectral density is $K_{\mu_*}(r)=B(r)/[\pi r((1+A(r))^2+B(r)^2)]$.

For the tails: as $r\downarrow0$, $t=r^{1/4}\to0$, $B(r)\sim(\sqrt2/2)t$, $A(r)\to0$, so $K_{\mu_*}(r)\sim \frac{\sqrt2}{2\pi}r^{-3/4}$; Watson's lemma gives
$$
Q_{\mu_*}(z)\sim \frac{\sqrt2}{2\pi}\Gamma(\tfrac14)z^{-1/4}
=\frac{1}{\Gamma(3/4)}z^{-1/4}
$$
using $\Gamma(1/4)\Gamma(3/4)=\pi/\sin(\pi/4)=\pi\sqrt2$. At infinity, $t\to\infty$, $B(r)\sim(\sqrt2/2)t^3$, $A(r)\sim-(\sqrt2/2)t^3$, and $(1+A)^2+B^2\sim t^6$ (since $(\sqrt2/2)^2+(\sqrt2/2)^2=1$), so $K_{\mu_*}(r)\sim\frac{\sqrt2}{2\pi}r^{-7/4}$; (2.9) type integration with $\alpha_N=3/4$ gives
$$
1-Q_{\mu_*}(z)\sim \frac{z^{3/4}}{\Gamma(7/4)}.
$$
$\square$

**Remark 3.3.** Example 3.2 answers the question in Remark 4.3 of the archived m7 report: an indefinite signed weight measure can still yield a kernel that is integrable, strictly positive, and defines a strictly decreasing completely monotone response. The strict conservation no-go of Theorem 4.1 of the archived report therefore extends to this signed measure as well (see Corollary 5.1 below).

---

## 4. Sharp signed counterexample: any negative fractional weight destroys positivity

### Theorem 4.1

Fix $w>0$ and $\varepsilon>0$ and let
$$
\mu_{w,\varepsilon}=w\delta_1-\varepsilon\delta_{1/2}.
\tag{4.1}
$$
Then its distributed-order symbol is
$$
D(p)=1+wp-\varepsilon\sqrt p,\qquad N(p)=M(p)=wp-\varepsilon\sqrt p,\qquad
H(p)=1-\frac{1}{pD(p)}=\frac{M(p)}{p(1+M(p))}.
\tag{4.2}
$$
Let $q_\pm=(\varepsilon\pm\sqrt{\varepsilon^2-4w})/(2w)$ be the two roots of $wq^2-\varepsilon q+1=0$, with the principal square root when $\varepsilon^2<4w$. Then $q_\pm$ have $\Re q_\pm>0$, the zeros of $D$ in the slit plane are $p_\pm=q_\pm^2\in\mathbb C\setminus(-\infty,0]$, and for $\varepsilon\ne2\sqrt w$ the unique at-most-exponential-order response is
$$
Q(z)=-\frac{\varepsilon}{\sqrt{\pi z}}
-C'\Big[\frac1{\sqrt{\pi z}}+q_+e^{q_+^2z}\operatorname{erfc}(-q_+\sqrt z)\Big]
-E'\Big[\frac1{\sqrt{\pi z}}+q_-e^{q_-^2z}\operatorname{erfc}(-q_-\sqrt z)\Big],
\tag{4.3}
$$
where
$$
C'=\frac{1}{wq_+^2(q_+-q_-)},\qquad E'=\frac{1}{wq_-^2(q_--q_+)}.
\tag{4.4}
$$
Consequently:

(i) If $0<\varepsilon<\sqrt{2w}$, then all zeros satisfy $\Re p_\pm<0$, $Q$ decays, and
$$
Q(z)=-\frac{\varepsilon}{\sqrt{\pi z}}+O(z^{-3/2})<0\qquad(z\to\infty).
\tag{4.5}
$$
In particular $Q$ is not completely monotone and, for every $\varepsilon>0$, positivity fails at large time.

(ii) If $\varepsilon=\sqrt{2w}$, then $p_\pm=\pm\,i/w$ and
$$
Q(z)=-\frac{\varepsilon}{\sqrt{\pi z}}-2\operatorname{Re}\!\Big(C'q_+e^{iz/w}\Big)+O(z^{-3/2}),
\tag{4.6}
$$
so $Q$ is a non-decaying oscillation taking negative values on an unbounded set.

(iii) If $\sqrt{2w}<\varepsilon<2\sqrt w$, then $\Re p_\pm>0$ and
$$
Q(z)=-2\operatorname{Re}\!\Big(C'q_+e^{p_+z}\Big)+O(z^{-1/2}),
\tag{4.7}
$$
so $|Q|$ grows exponentially and $Q$ takes negative values unboundedly.

(iv) If $\varepsilon=2\sqrt w$, then $D(p)=\frac{w^2}{4}(p-\frac1w)^2+O((p-\frac1w)^3)$ near $p_0=\frac1w$, and
$$
Q(z)=-\frac{4}{w}\,z\,e^{z/w}\big(1+o(1)\big)\longrightarrow-\infty\qquad(z\to\infty).
\tag{4.8}
$$

(v) If $\varepsilon>2\sqrt w$, then $q_+>q_->0$, $p_+=q_+^2>p_-=q_-^2>0$, and
$$
Q(z)=-\frac{2}{wq_+(q_+-q_-)}\,e^{q_+^2z}\big(1+o(1)\big)\longrightarrow-\infty\qquad(z\to\infty).
\tag{4.9}
$$

Thus the positivity threshold is exactly $\varepsilon=0$: at $\varepsilon=0$ one has $\mu_{w,0}=w\delta_1$ and $Q(z)=e^{-z/w}>0$ completely monotone; for every $\varepsilon>0$ positivity fails. The stability (bounded, decaying) threshold is exactly $\varepsilon=\sqrt{2w}$.

**Proof.** Put $q=\sqrt p$ (principal branch, $\Re q>0$ for $p\in\mathbb C\setminus(-\infty,0]$). Then
$$
D(p)=wq^2-\varepsilon q+1=w(q-q_+)(q-q_-),
\qquad
M(p)=wp-\varepsilon q=q(wq-\varepsilon).
$$
The roots $q_\pm$ satisfy $q_++q_-=\varepsilon/w>0$ and $q_+q_-=1/w>0$. If $\varepsilon^2<4w$ they are complex conjugates with real part $\varepsilon/(2w)>0$; if $\varepsilon^2\ge4w$ they are positive real. Hence $\Re q_\pm>0$ always, and $p_\pm=q_\pm^2$ lie in the slit plane $\mathbb C\setminus(-\infty,0]$ (if $q\notin(-\infty,0]$, then $q^2\notin(-\infty,0]$). The partial fraction decomposition in $q$ is
$$
\frac{1}{pD(p)}
=\frac{1}{q^2w(q-q_+)(q-q_-)}
=\frac{\varepsilon}{q}+\frac{1}{q^2}+\frac{C'}{q-q_+}+\frac{E'}{q-q_-},
\tag{4.10}
$$
This partial fraction identity is checked directly: the coefficient of $q^{-1}$ on the right is $\varepsilon+C'+E'=0$ because
$C'+E'=\frac{1}{w(q_+-q_-)}\big(\frac{1}{q_+^2}-\frac{1}{q_-^2}\big)=-\frac{q_++q_-}{wq_+^2q_-^2}=-\varepsilon$;
the coefficient of $q^{-2}$ is $1+C'q_++E'q_-=1-\frac{1}{wq_+q_-}=0$; the coefficient of $q^{-3}$ is $C'q_+^2+E'q_-^2=0$; and the coefficient of $q^{-4}$ is $C'q_+^3+E'q_-^3=1/w$, matching the left side $\frac{1}{q^2w(q-q_+)(q-q_-)}=\frac{1}{wq^4}+O(q^{-5})$. Equivalently, both sides have the same residues $C',E'$ at the simple poles $q_\pm$ and the same double and simple principal parts $q^{-2}+\varepsilon q^{-1}$ at $q=0$, so their difference has no poles and vanishes at infinity, hence is zero.
Then $H=1/q^2-1/[pD]=-\varepsilon/q-C'/(q-q_+)-E'/(q-q_-)$, and for $\Re q>0$ the standard Laplace inversion formula
$$
\mathcal L^{-1}\Big\{\frac{1}{\sqrt p-q}\Big\}(z)=\frac1{\sqrt{\pi z}}+q e^{q^2z}\operatorname{erfc}(-q\sqrt z)
\tag{4.11}
$$
is derived from the standard identity $\mathcal L\{e^{a^2z}\operatorname{erfc}(a\sqrt z)\}(p)=1/[\sqrt p(\sqrt p+a)]$ and partial fractions in $a$, followed by analytic continuation in $q$ (both sides are entire in $q$ and agree for $q$ negative real, or one checks directly by the definition of $\operatorname{erfc}$). Substituting (4.11) into $H$ gives (4.3). Real-valuedness follows because $q_-=\overline{q_+}$ and $E'=\overline{C'}$ when $\varepsilon^2<4w$, while all quantities are real when $\varepsilon^2\ge4w$. (For uniqueness, write $g=h'$; then $\{}^{C}D^{1/2}h=k*g$ with $k(z)=(\pi z)^{-1/2}$, so the equation becomes the linear Volterra equation of the second kind $g(z)=-\frac{h_0}{w}+\int_0^z\big(\frac{\varepsilon}{w\sqrt{\pi(z-r)}}-\frac1w\big)g(r)\,dr$, which has a unique continuous solution on every finite interval.)

Next, the standard error-function asymptotic: for $|\arg w|<\frac{3\pi}{4}$,
$\operatorname{erfc}(w)=\frac{e^{-w^2}}{w\sqrt\pi}(1+O(|w|^{-2}))$; with $w=q_\sigma\sqrt z$ and $\Re q_\sigma>0$ this applies, and $\operatorname{erfc}(-w)=2-\operatorname{erfc}(w)$. Therefore
$$
\frac1{\sqrt{\pi z}}+q_\sigma e^{q_\sigma^2z}\operatorname{erfc}(-q_\sigma\sqrt z)
=2q_\sigma e^{q_\sigma^2z}+O(z^{-3/2}),
\tag{4.12}
$$
uniformly for fixed $\sigma=\pm$. (The $1/\sqrt{\pi z}$ terms cancel exactly.)

We now prove the five cases.

(i) Let $0<\varepsilon<\sqrt{2w}$. Then $q_\pm=(\varepsilon\pm i\sqrt{4w-\varepsilon^2})/(2w)$ and
$$
\Re p_\pm=\Re(q_\pm^2)=\frac{\varepsilon^2-2w}{2w^2}<0.
$$
Hence $e^{p_\pm z}$ decays exponentially, and (4.3), (4.12) give (4.5) (the $O(z^{-3/2})$ term dominates the exponentially decaying terms). In particular $Q(z)<0$ for all sufficiently large $z$.

(ii) Let $\varepsilon=\sqrt{2w}$. Then $q_\pm=(1\pm i)/\sqrt{2w}$ and $q_\pm^2=\pm i/w$. Equations (4.3) and (4.12) give (4.6). Since $C'q_+\ne0$, the function $-2\operatorname{Re}(C'q_+e^{iz/w})$ is a non-constant periodic function with positive amplitude, so it takes negative values on intervals of positive length repeating unboundedly; the $o(1)$ terms do not remove this, hence $Q$ takes negative values on an unbounded set.

(iii) Let $2w<\varepsilon^2<4w$. Then $\Re p_\pm>0$ and $\Im p_\pm\ne0$. Equation (4.12) gives (4.7); the exponentially growing oscillation dominates $-\varepsilon/\sqrt{\pi z}$, so $|Q|$ grows exponentially and $Q$ takes negative values unboundedly.

(iv) Let $\varepsilon=2\sqrt w$. Then $q_+=q_-=1/\sqrt w$ is a double root and $D(p)=w(\sqrt p-1/\sqrt w)^2$. Near $p_0=1/w$,
$$
\sqrt p-\frac1{\sqrt w}=\frac{p-p_0}{\sqrt p+1/\sqrt w}=\frac{\sqrt w}{2}(p-p_0)+O((p-p_0)^2),
$$
so $D(p)=\frac{w^2}{4}(p-p_0)^2+O((p-p_0)^3)$. Since $H=1/p-1/[pD]$ and $1/p$ is smooth at $p_0\ne0$, the singular part is
$$
-\frac{1}{p_0}\,\frac{4}{w^2(p-p_0)^2}=-\frac{4}{w(p-p_0)^2}
$$
plus a simple pole and a holomorphic remainder. Since $\mathcal L^{-1}\{(p-p_0)^{-2}\}(z)=z e^{p_0z}$, this gives (4.8); the remaining terms grow at most like $e^{p_0z}$ or are algebraic, hence are $o(z e^{z/w})$.

(v) Let $\varepsilon>2\sqrt w$. Then $q_+>q_->0$ and $p_+=q_+^2>p_-=q_-^2>0$. Equation (4.12) gives $Q(z)=-2C'q_+e^{p_+z}(1+o(1))$ because the $p_+$ term dominates $e^{p_-z}$ and the algebraic term. Since
$$
2C'q_+=\frac{2}{wq_+(q_+-q_-)}>0,
$$
we obtain (4.9).

Finally, at $\varepsilon=0$ the measure is $w\delta_1$, so the equation is $wQ'(z)+Q(z)=0$, $Q(0)=1$, with solution $Q(z)=e^{-z/w}$, positive and completely monotone. Thus the positivity threshold is exactly $\varepsilon=0$, and the stability (bounded and decaying) threshold is exactly $\varepsilon=\sqrt{2w}$: for $0\le\varepsilon<\sqrt{2w}$ the response tends to $0$ (exponential decay at $\varepsilon=0$, power tail plus exponential decay in case (i)); at $\varepsilon=\sqrt{2w}$ it is a non-decaying oscillation; for $\varepsilon>\sqrt{2w}$ it is unbounded (cases (iii)--(v)). $\square$

### Remark 4.2 (Relation of thresholds)
At $\varepsilon=\sqrt{2w}$ the two poles $p_\pm$ are simple poles on the imaginary axis; at $\varepsilon=2\sqrt w$ there is a double positive real pole; for $\varepsilon>2\sqrt w$ there are two positive real poles, and for $\varepsilon<\sqrt{2w}$ all poles have negative real part.

---

## 5. Conservation defect with endpoint clocks and signed completely monotone weights

The archived divergence computation (Theorem 4.1 of archived m7) uses only $Q_\mu'\in C(0,\infty)$ and $Q_\mu'<0$. We record the corollary.

### Corollary 5.1

Let $\mu$ be either (a) a positive measure as in Theorem 2.1 with $N_\mu\not\equiv0$ (i.e. not pure $w_0\delta_0$), or (b) a finite signed measure satisfying $(Z)$ of Theorem 3.1 with $B(r)\ge0$ and $\mu\ne0$ (in particular $\mu=\mu_*$ of Example 3.2), or (c) $\mu=\mu_{w,0}=w\delta_1$ ($w>0$). Then $Q_\mu\in C^\infty(0,\infty)$ and
$$
Q_\mu'(z)=-\int_0^\infty r e^{-zr}K_\mu(r)\,dr<0\qquad(z>0)
$$
(with $K_\mu$ a positive density or the positive atom in the pure endpoint case). Consequently the exact divergence identities of Theorem 4.1 of the archived m7 report hold with this $Q_\mu$ in place of the positive-interior response, and for every nonnegative excess $h_0\ge0$ that is strictly positive on a positive $d\mu_m$-set,
$$
\partial_\mu N^\mu(x)<0,\qquad u_\nu\partial_\mu T^{\mu\nu}(x)<0
$$
at events on the future side of the Cauchy slice, for every future timelike unit $u$. For the pure $\delta_0$ measure $w_0\delta_0$ one has $Q_\mu(z)=0$ for $z>0$; the solution vanishes immediately beyond the slice and the defect is concentrated at the slice.

Thus the archived conservation no-go extends to positive endpoint clocks $\alpha=0,1$ and to the signed completely monotone example $\mu_*$. What fails for the signed family $\mu_{w,\varepsilon}$ ($\varepsilon>0$) is precisely strict decrease/positivity of $Q_\mu$, not the algebra of the divergence identity.

**Proof.** The identities are exactly those of archived Theorem 4.1 with the scalar factor $Q_\mu(s/\tau)$; differentiability and strict negativity of $Q_\mu$ give the strict sign for $h_0\ge0$ nonzero on a positive measure set, since $u\cdot p>0$ for future timelike $u$ and $p\in\mathcal H_m^+$. $\square$

---

## 6. Scope, limitations and relation to archived work

**Archived inputs used (not re-proved):**
- Mass-shell phase space, invariant measure, characteristic geometry $(x_0,s_{n,a})$, material derivative $D_s=p\cdot\partial/m$ and the divergence identities for $N^\mu,T^{\mu\nu}$: archived Part VI report `.ultramath/smy3daw2a/m7/report.md` and `results/relativistic_mechanics_findings.tex` Part VI.
- Single-order Caputo solution and spectral density; distributed-order positive-interior spectral kernel $K_\mu$, complete monotonicity and endpoint asymptotics for positive $\mu$ supported in $(0,1)$: archived follow-up `results/relativistic_mechanics_findings_ii/swarm_smy587bzq_m7`.
- The standard tools (Laplace transform of Caputo derivative, Stieltjes inversion, Bernstein theorem, Watson's lemma, erfc asymptotics) are classical and used as such.

**New results proved here:**
1. Endpoint conventions ${}^{C}D^0=\mathrm{Id}$, ${}^{C}D^1=d/dz$ and the exact spectral kernel (2.1) for positive mixtures containing any combination of $w_0\delta_0$, $w_1\delta_1$ and an interior positive measure $\mu_f$.
2. Endpoint-modified asymptotic constants (2.8)--(2.11), including the regularization of the short-time cusp when $w_1>0$ (finite derivative $Q_\mu'(0+)=-(1+w_0)/w_1$) and the exact pure-endpoint responses (2.5) and $Q=0$ for pure $\delta_0$.
3. The exact signed-kernel criterion Theorem 3.1: under (Z), complete monotonicity is equivalent to $B(r)\ge0$ for all $r>0$, with explicit kernel (3.4).
4. Example 3.2: the signed measure $\delta_{1/4}-\delta_{1/2}+\delta_{3/4}$ produces a strictly positive integrable kernel and a completely monotone response, with explicit tails.
5. Theorem 4.1: the sharp signed family $w\delta_1-\varepsilon\delta_{1/2}$; explicit exact inversion formula, positivity threshold $\varepsilon=0$, stability threshold $\varepsilon=\sqrt{2w}$, and explicit asymptotics in all regimes.
6. Extension of the conservation no-go Corollary 5.1 to endpoint clocks and to signed completely monotone measures.

**Scope and limitations (what is not claimed):**
- Theorem 2.1--2.2 assume $w_0,w_1\ge0$ and $\mu_f\ge0$; signed endpoint atoms at $\alpha=0$ are not treated. The signed criterion Theorem 3.1 covers measures on $(0,1]$ with $w_1\ge0$ and excludes $\alpha=0$ atoms; it assumes the non-degeneracy $(Z)$, which can fail for signed measures (as it does for every $\varepsilon>0$ in $\mu_{w,\varepsilon}$, because $D$ then has zeros in the slit plane). Measures with negative $w_1$ are not classified.
- The criterion in Theorem 3.1 is about complete monotonicity of the linear distributed-order response. It does not claim that all positivity-preserving signed measures are classified, nor does it address nonlinear collision operators, a nonlinear fractional H-theorem, or quantum statistics; those remain open as in Part VI.
- The conservation no-go is for linear relaxation to a fixed equilibrium; the divergence formulas are those of the archived Part VI kinetic setting. No claim about backreaction or nonlinear kinetic equations is made.
- No literature-priority claim is made for any formula.

---

## 7. Verification materials

`verify.py` performs deterministic checks with fixed tolerances (no randomness):
1. Theorem 2.1: for several endpoint configurations $(w_0,w_1,w_f,\alpha)$, positivity of $K_\mu$, $\int K_\mu=1$, the Stieltjes identity (2.3), $\int rK_\mu=(1+w_0)/w_1$ when $w_1>0$, pure endpoint formulas, and small-$r$/large-$r$ kernel asymptotics matching (2.8)--(2.11).
2. Theorem 3.1 and Example 3.2: numerical verification of $\Im M_*(p)>0$ in the upper half-plane, $M_*(x)>0$ on $(0,\infty)$, $B(r)>0$, $B$ formula signs, $\int K_{\mu_*}=1$, Stieltjes identity (3.5), numerical complete monotonicity ($Q>0$, $Q'<0$, $Q''>0$), and the two explicit tails.
3. Theorem 4.1: factorisation and zeros of $D$, exact formula (4.3) versus numerical Laplace inversion, negative tail (4.5) for $0<\varepsilon<\sqrt{2w}$, oscillation at $\varepsilon=\sqrt{2w}$, double-pole asymptotics (4.8) at $\varepsilon=2\sqrt w$, real-root asymptotics (4.9) for $\varepsilon>2\sqrt w$, sign of $B(r)=-\varepsilon\sqrt r<0$, and the $\varepsilon=0$ exponential.
4. Corollary 5.1: strict negativity of $Q_\mu'$ for endpoint positive measures and for $\mu_*$, and a simple momentum integral check of the conservation defect sign.
5. The script output ends with `ALL CHECKS PASSED`.
