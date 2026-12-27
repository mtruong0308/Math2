# Threshold (Coulomb) forces in proper-time Caputo relaxation of order $0<\alpha<2$: finite stopping, order-dependent impact reaction, and the positive-initial-slope obstruction

**Member:** m8, swarm `smy59d7ve`  
**Direction:** d2 — proper-time Caputo relaxation, positive initial slope and threshold/nonlinear restoring laws  
**Status:** complete report with full proofs and deterministic verification in `verify.py` / `verify_output.txt`.

---

## 0. Setting and summary

We work in the covariant rapidity model of the archived Part II report `.ultramath/smy3daw2a/m8/report.md`, Sections 1 and 3, with $c=1$ and Minkowski metric $\eta=\operatorname{diag}(1,-1,-1,-1)$. A particle of constant rest mass $m>0$ has worldline $x^\mu(\tau)$ parametrised by proper time $\tau\ge0$, four-velocity $u^\mu=dx^\mu/d\tau$, $u^2=1$, and four-momentum $p^\mu=mu^\mu$. Fix a future unit timelike medium four-velocity $U^\mu$ and a spacelike unit vector $N^\mu$ with $U\cdot N=0$, $N^2=-1$. For a scalar rapidity $\rho$,
$$
u^\mu(\tau)=\cosh\rho(\tau)\,U^\mu+\sinh\rho(\tau)\,N^\mu ,
\tag{0.1}
$$
so that $u^2=1$, $p^2=m^2$, the speed relative to the medium is $v=\tanh\rho\in(-1,1)$, the medium-frame energy is $E=p\cdot U=m\cosh\rho$, and the four-force is $f^\mu=dp^\mu/d\tau$.

The archived $0<\alpha<1$ report studies the linear law ${}^C D_{0+}^{\alpha}\rho=-\lambda\rho$, proving positivity and absence of finite stopping. The follow-up report `results/relativistic_mechanics_findings_ii/swarm_smy587bzq_m8/report.md` settles the linear law for $1<\alpha<2$ with initial data $\rho(0)=\rho_0>0$, $\rho'(0)=v_0$: finite first rest crossing holds for $v_0=0$ and $v_0<0$, with a nonnegative complementarity reaction after absorption. Its Section 5 explicitly leaves open the positive initial-slope case $v_0>0$. Volume I, Part II, “What remains open”, item 2, lists the nonlinear/threshold question: whether a nonzero threshold force below which the law does not act can restore finite stopping for
$$
{}^C D_{0+}^{\alpha}\rho=-F(\rho),\qquad \rho\ge0 .
$$

This report settles the **threshold (Coulomb/dry-friction) force** case completely and, in addition, gives a general lower-bound stopping criterion. Let $c>0$ and define
$$
F_c(\rho)=
\begin{cases}
c,&\rho>0,\\
0,&\rho\le0,
\end{cases}
\tag{0.2}
$$
that is, the restoring force has constant magnitude $c$ while the rapidity is positive and vanishes at rest. The main results are:

* **Main result 1 (Theorem 3.1: exact threshold-force dynamics and reaction sign).**
  * For $0<\alpha<1$: for every $\rho_0>0,c>0$ the unique solution of ${}^C D_{0+}^{\alpha}\rho=-c$, $\rho(0)=\rho_0$, is $\rho_c(t)=\rho_0-ct^\alpha/\Gamma(1+\alpha)$. It has an explicit finite first zero $T_*=(\rho_0\Gamma(1+\alpha)/c)^{1/\alpha}$, strictly negative crossing slope $\rho_c'(T_*)=-cT_*^{\alpha-1}/\Gamma(\alpha)<0$, and the canonical absorbed solution $\rho_*=\rho_c\mathbf 1_{[0,T_*)}$ has reaction
    $$q(t)={}^C D_{0+}^{\alpha}\rho_*(t)<0\quad\text{for all }t>T_*,$$
    with $q(t)=-\rho_0\,t^{-\alpha}/\Gamma(1-\alpha)+O(t^{-\alpha-1})$. Thus, although the threshold force produces a finite first zero, the naive absorbing impact law is **not** viable with a nonnegative reaction for $0<\alpha<1$.
  * For $1<\alpha<2$: for every $v_0\in\mathbb R$ the solution of ${}^C D_{0+}^{\alpha}\rho=-c$, $\rho(0)=\rho_0$, $\rho'(0)=v_0$, is $\rho_c(t)=\rho_0+v_0t-ct^\alpha/\Gamma(1+\alpha)$. It always has a finite first zero $T_*\in(0,\infty)$, with $\rho_c'(T_*)<0$. The absorbed solution has reaction, for $t>T_*$,
    $$
    q(t)=-\frac{v_0}{\Gamma(2-\alpha)}t^{1-\alpha}
      +\frac{1}{\Gamma(1-\alpha)}\int_0^{T_*}(t-s)^{-\alpha}\rho_c'(s)\,ds .
    \tag{0.3}
    $$
    If $v_0\le0$, then $q(t)>0$ for every $t>T_*$ (viable absorption). If $v_0>0$, then
    $$
    q(t)<0\quad\text{for all}\quad
    t\ge t_0:=\max\!\left\{2T_*,\ \frac{2^\alpha(\alpha-1)\rho_0}{v_0}\right\},
    \tag{0.4}
    $$
    and $q(t)\sim -v_0t^{1-\alpha}/\Gamma(2-\alpha)\to0^-$ as $t\to\infty$. Hence positive initial slope destroys the nonnegative reaction of the absorbed solution for every $1<\alpha<2$ as well. The boundary between viable and non-viable absorption in the order range $1<\alpha<2$ is therefore exactly $v_0\le0$ (with $v_0=0$ and $v_0<0$ as in the archived report).
* **Main result 2 (Theorem 4.1: general nonzero lower-bound threshold force).** Let $F:(0,\infty)\to(0,\infty)$ be continuous and suppose $F(\rho)\ge c>0$ for all $\rho>0$. Then any solution of ${}^C D_{0+}^{\alpha}\rho=-F(\rho)$ that is positive on an interval $[0,T_*)$ with first zero $T_*$ satisfies an explicit bound $T_*\le T_c$: for $0<\alpha<1$,
  $$T_*\le\left(\frac{\rho_0\Gamma(1+\alpha)}{c}\right)^{1/\alpha},$$
  and for $1<\alpha<2$,
  $$T_*\le T_c(v_0):=\max\left\{1,\ \left(\frac{2\Gamma(1+\alpha)\max\{v_0,0\}}{c}\right)^{1/(\alpha-1)},\ \frac{2\rho_0\Gamma(1+\alpha)}{c}\right\}.$$
  Consequently a nonzero threshold magnitude always restores finite stopping for every order $0<\alpha<2$ (in the $1<\alpha<2$ range with the required initial derivative), in contrast with the linear law $-F(\rho)=-\lambda\rho$ for $0<\alpha<1$, where the archived solution remains positive for all finite time.

All statements are proved below. The covariant interpretation is inherited from the archive: $\rho_*$ defines a continuous four-velocity through (0.1), and while $\rho_c>0$ and $\rho_c'<0$ (always for $0<\alpha<1$; for $1<\alpha<2$ when $v_0\le0$), the medium-frame energy $E=m\cosh\rho_c$ is strictly decreasing on $(0,T_*)$ and the total release is $m(\cosh\rho_0-1)$.

---

## 1. Caputo calculus and constant-force explicit solutions

For $\beta>0$ let
$$
I_{0+}^{\beta}f(t)=\frac{1}{\Gamma(\beta)}\int_0^t(t-s)^{\beta-1}f(s)\,ds.
$$
For $0<\alpha<1$ the left-sided Caputo derivative on $AC[0,T]$ is
$$
{}^C D_{0+}^{\alpha}f(t)=I_{0+}^{1-\alpha}f'(t)
 =\frac{1}{\Gamma(1-\alpha)}\int_0^t(t-s)^{-\alpha}f'(s)\,ds ,
\tag{1.1}
$$
and for $1<\alpha<2$ on $AC^1[0,T]$ it is
$$
{}^C D_{0+}^{\alpha}f(t)=I_{0+}^{2-\alpha}f''(t)
 =\frac{1}{\Gamma(2-\alpha)}\int_0^t(t-s)^{1-\alpha}f''(s)\,ds .
\tag{1.2}
$$

### Lemma 1.1 (fractional fundamental identities)

1. If $0<\alpha<1$ and $f\in AC[0,T]$, then
   $$
   I_{0+}^{\alpha}\,{}^C D_{0+}^{\alpha}f(t)=f(t)-f(0),\qquad t\in[0,T].
   \tag{1.3}
   $$
2. If $1<\alpha<2$ and $f\in AC^1[0,T]$ (so $f'\in AC[0,T]$), then
   $$
   I_{0+}^{\alpha}\,{}^C D_{0+}^{\alpha}f(t)=f(t)-f(0)-f'(0)t,\qquad t\in[0,T].
   \tag{1.4}
   $$

**Proof.** Both are Fubini’s theorem applied to the beta integral
$\int_s^t(t-r)^{\alpha-1}(r-s)^{\beta-1}\,dr
 =\frac{\Gamma(\alpha)\Gamma(\beta)}{\Gamma(\alpha+\beta)}(t-s)^{\alpha+\beta-1}$.
For (1.3), with $\beta=1-\alpha$,
$$
I_{0+}^{\alpha}I_{0+}^{1-\alpha}f'(t)
 =\frac{1}{\Gamma(\alpha)\Gamma(1-\alpha)}
   \int_0^t f'(s)\int_s^t(t-r)^{\alpha-1}(r-s)^{-\alpha}\,dr\,ds
 =\int_0^t f'(s)\,ds=f(t)-f(0).
$$
For (1.4), with $\beta=2-\alpha$ and $f''\in L^1$,
$$
I_{0+}^{\alpha}\,{}^C D_{0+}^{\alpha}f(t)
 =\frac{1}{\Gamma(\alpha)\Gamma(2-\alpha)}
   \int_0^t f''(s)\int_s^t(t-r)^{\alpha-1}(r-s)^{1-\alpha}\,dr\,ds
 =\int_0^t(t-s)f''(s)\,ds
 =f(t)-f(0)-f'(0)t,
$$
integrating twice by parts. $\square$

### Lemma 1.2 (constant-force initial value problems)

Let $c>0$.

1. For $0<\alpha<1$, the unique solution in $AC[0,T]$ (every $T>0$) of
   $$
   {}^C D_{0+}^{\alpha}\rho=-c,\qquad \rho(0)=\rho_0,
   \tag{1.5}
   $$
   is
   $$
   \rho_c(t)=\rho_0-\frac{c}{\Gamma(1+\alpha)}t^\alpha .
   \tag{1.6}
   $$
   It satisfies $\rho_c'(t)=-ct^{\alpha-1}/\Gamma(\alpha)<0$ for every $t>0$.

2. For $1<\alpha<2$, the unique solution in $AC^1[0,T]$ (every $T>0$) of
   $$
   {}^C D_{0+}^{\alpha}\rho=-c,\qquad \rho(0)=\rho_0,\quad \rho'(0)=v_0,
   \tag{1.7}
   $$
   is
   $$
   \rho_c(t)=\rho_0+v_0t-\frac{c}{\Gamma(1+\alpha)}t^\alpha .
   \tag{1.8}
   $$
   It satisfies
   $$
   \rho_c'(t)=v_0-\frac{c}{\Gamma(\alpha)}t^{\alpha-1},\qquad
   \rho_c''(t)=-\frac{c}{\Gamma(\alpha-1)}t^{\alpha-2}<0\quad(t>0).
   \tag{1.9}
   $$

**Proof.** For (1.5), applying $I_{0+}^{\alpha}$ and using (1.3) gives $\rho(t)=\rho_0-cI_{0+}^{\alpha}1(t)=\rho_0-c\,t^\alpha/\Gamma(1+\alpha)$. Conversely, $\rho_c\in AC[0,T]$ and $I_{0+}^{1-\alpha}\rho_c'=-c$ by the beta identity $\int_0^t(t-s)^{-\alpha}s^{\alpha-1}ds=\Gamma(\alpha)\Gamma(1-\alpha)$. Uniqueness: if $\rho_1,\rho_2$ solve (1.5), then $w=\rho_1-\rho_2$ satisfies $I_{0+}^{\alpha}\,{}^C D_{0+}^{\alpha}w=0$, hence $w(t)=w(0)=0$ by (1.3). For (1.7), applying $I_{0+}^{\alpha}$ and using (1.4) gives $\rho(t)=\rho_0+v_0t-cI_{0+}^{\alpha}1(t)$; the verification uses $\int_0^t(t-s)^{1-\alpha}s^{\alpha-2}ds=\Gamma(\alpha-1)\Gamma(2-\alpha)$, and uniqueness follows from (1.4) as $w(t)=w(0)+w'(0)t=0$. $\square$

The two limits of (1.6) and (1.8) are consistent with the classical orders: as $\alpha\uparrow1$, $\rho_c=\rho_0-ct+o(1)$; as $\alpha\uparrow2$, $\Gamma(1+\alpha)\to\Gamma(3)=2$, so (1.8) tends to the classical $\rho_0+v_0t-\tfrac12ct^2$. In the definition of $t^\alpha$ we use the continuous branch $t\ge0$.

---

## 2. Finite first contact for the threshold force

Define
$$
\rho_c(t)=
\begin{cases}
\rho_0-\dfrac{c}{\Gamma(1+\alpha)}t^\alpha ,&0<\alpha<1,\\[2ex]
\rho_0+v_0t-\dfrac{c}{\Gamma(1+\alpha)}t^\alpha ,&1<\alpha<2 .
\end{cases}
\tag{2.1}
$$

### Lemma 2.1 (exact first zero)

Let $c>0,\rho_0>0$.

1. For $0<\alpha<1$, $\rho_c$ is strictly decreasing on $(0,\infty)$ with $\rho_c(0)=\rho_0$ and $\rho_c(t)\to-\infty$ as $t\to\infty$. Its unique zero is
   $$
   T_*=\left(\frac{\rho_0\Gamma(1+\alpha)}{c}\right)^{1/\alpha}\in(0,\infty),
   \tag{2.2}
   $$
   and
   $$
   \rho_c(T_*)=0,\qquad \rho_c'(T_*)=-\frac{c}{\Gamma(\alpha)}T_*^{\alpha-1}<0 .
   \tag{2.3}
   $$
2. For $1<\alpha<2$, for every $v_0\in\mathbb R$, the function $\rho_c$ of (1.8) tends to $-\infty$ as $t\to\infty$. It has a unique first zero $T_*=T_*(\alpha,c,\rho_0,v_0)\in(0,\infty)$ satisfying
   $$
   \rho_0+v_0T_*=\frac{c}{\Gamma(1+\alpha)}T_*^\alpha,
   \tag{2.4}
   $$
   with
   $$
   \rho_c(t)>0\ (0\le t<T_*),\qquad \rho_c(t)<0\ (t>T_*\text{ near }T_*),\qquad
   \rho_c'(T_*)<0 .
   \tag{2.5}
   $$
   In particular $T_*$ is the unique positive root of (2.4).

**Proof.** For $0<\alpha<1$, $\rho_c'(t)=-ct^{\alpha-1}/\Gamma(\alpha)<0$ for $t>0$, so $\rho_c$ is strictly decreasing; (2.2) is immediate and $\rho_c'(T_*)<0$.

For $1<\alpha<2$, $t^\alpha/\Gamma(1+\alpha)$ dominates $v_0t$ as $t\to\infty$ because $\alpha>1$, so $\rho_c(t)\to-\infty$. Since $\rho_c(0)=\rho_0>0$, there is a first zero $T_*\in(0,\infty)$. At a first zero, $\rho_c\ge0$ on $[0,T_*]$ and $\rho_c(T_*)=0$; hence $\rho_c(T_*)\le\rho_c(t)$ for $t<T_*$ close to $T_*$, which forces $\rho_c'(T_*)\le0$. Suppose $\rho_c'(T_*)=0$. By (1.9), $\rho_c''(t)<0$ for all $t>0$, so $\rho_c'$ is strictly decreasing. Then $\rho_c'(t)>\rho_c'(T_*)=0$ for all $t<T_*$, so $\rho_c$ is strictly increasing on $[0,T_*]$, contradicting $\rho_c(0)>0=\rho_c(T_*)$. Therefore $\rho_c'(T_*)<0$. Uniqueness of the positive root: $\rho_c''<0$ means $\rho_c$ is strictly concave; a strictly concave function on $[0,\infty)$ with $\rho_c(0)>0$ and $\rho_c\to-\infty$ can have at most one positive zero on its decreasing branch after its maximum. More directly, if $0<t_1<t_2$ were two zeros, strict concavity would give $\rho_c(t)>0$ on $(t_1,t_2)$ (or if tangent, concavity strict implies impossible with endpoint values equal and derivative negative at first root); a first zero $T_*$ with $\rho_c'<0$ gives negative immediately after, and strict concavity keeps $\rho_c'$ decreasing, so $\rho_c$ stays negative for all $t>T_*$. Hence $T_*$ is the unique positive zero. $\square$

Because $F_c(\rho)=c$ on $\rho>0$, $\rho_c$ solves ${}^C D_{0+}^{\alpha}\rho=-F_c(\rho)$ on $[0,T_*)$ (and up to $T_*$ by the integral identity).

---

## 3. Absorbed solution and its reaction sign

Define the absorbed (stopped) continuation
$$
\rho_*(t)=
\begin{cases}
\rho_c(t),&0\le t\le T_*,\\
0,&t\ge T_*,
\end{cases}
\tag{3.1}
$$
and the reaction
$$
q(t):={}^C D_{0+}^{\alpha}\rho_*(t)+F_c(\rho_*(t)).
\tag{3.2}
$$
For $t\in(0,T_*)$ we have $\rho_*=\rho_c$, $F_c(\rho_*)=c$, and Lemma 1.2 gives $q(t)=0$. On $(T_*,\infty)$ we have $F_c(0)=0$, so $q={}^C D_{0+}^{\alpha}\rho_*$. Complementarity $\rho_*(t)q(t)=0$ holds for every $t\ne T_*$ (and $q=0$ on the open pre-contact interval). Viability of an absorbing constraint requires $q(t)\ge0$ on the post-contact region $t>T_*$.

### Theorem 3.1 (reaction sign dichotomy)

Let $c>0,\rho_0>0$ and $T_*$ be as in Lemma 2.1.

**(a) Orders $0<\alpha<1$.** For every $t>T_*$,
$$
q(t)=\frac{1}{\Gamma(1-\alpha)}\int_0^{T_*}(t-s)^{-\alpha}\rho_c'(s)\,ds<0,
\tag{3.3}
$$
and, as $t\to\infty$,
$$
q(t)=-\frac{\rho_0}{\Gamma(1-\alpha)}\,t^{-\alpha}+O(t^{-\alpha-1}).
\tag{3.4}
$$
Thus the canonical absorbed solution violates $q\ge0$ at every post-contact time.

**(b) Orders $1<\alpha<2$.** For every $t>T_*$,
$$
q(t)=-\frac{v_0}{\Gamma(2-\alpha)}t^{1-\alpha}
      +\frac{1}{\Gamma(1-\alpha)}\int_0^{T_*}(t-s)^{-\alpha}\rho_c'(s)\,ds .
\tag{3.5}
$$
*If $v_0\le0$, then $q(t)>0$ for every $t>T_*$ and*
$$
q(t)=-\frac{v_0}{\Gamma(2-\alpha)}t^{1-\alpha}
 +\frac{\rho_0}{|\Gamma(1-\alpha)|}\,t^{-\alpha}
 +O(t^{-\alpha-1})\qquad(t\to\infty).
\tag{3.6}
$$
*If $v_0>0$, then, with the explicit constant*
$$
t_0:=\max\left\{2T_*,\ \frac{2^\alpha(\alpha-1)\rho_0}{v_0}\right\},
\tag{3.7}
$$
*one has $q(t)<0$ for all $t\ge t_0$, and*
$$
q(t)=-\frac{v_0}{\Gamma(2-\alpha)}\,t^{1-\alpha}+O(t^{-\alpha})\qquad(t\to\infty).
\tag{3.8}
$$

**Proof.**

**(a)** Since $\rho_c'(s)=-cs^{\alpha-1}/\Gamma(\alpha)<0$ for $s\in(0,T_*)$ and $\Gamma(1-\alpha)>0$ for $0<\alpha<1$, the integral in (3.3) is strictly negative for every $t>T_*$. For the Caputo derivative of $\rho_*$, $\rho_*\in AC[0,T]$ for every $T$ because
$\rho_*'(s)=\rho_c'(s)$ on $(0,T_*)$, $\rho_*'=0$ after $T_*$, and $s^{\alpha-1}$ is integrable near $0$. Hence (1.1) yields
$q(t)={}^C D_{0+}^{\alpha}\rho_*(t)
 =\Gamma(1-\alpha)^{-1}\int_0^{T_*}(t-s)^{-\alpha}\rho_c'(s)\,ds$.
For the asymptotic, write $(t-s)^{-\alpha}=t^{-\alpha}(1-s/t)^{-\alpha}$; since $s\le T_*<t$ and $(1-s/t)^{-\alpha}\to1$ boundedly on $[0,T_*]$,
$$
\int_0^{T_*}(t-s)^{-\alpha}\rho_c'(s)\,ds
 =t^{-\alpha}\int_0^{T_*}\rho_c'(s)\,ds+O(t^{-\alpha-1})
 =-t^{-\alpha}\rho_0+O(t^{-\alpha-1}),
$$
because $\rho_c(T_*)-\rho_c(0)=-\rho_0$ and $|\rho_c'(s)|\le C s^{\alpha-1}$ gives an $O(t^{-1})$ relative correction. This proves (3.4).

**(b)** For $1<\alpha<2$, $\rho_*\in C([0,\infty))\cap AC^1_{\mathrm{loc}}[0,\infty)$: $\rho_*$ and $\rho_*'$ are continuous except that $\rho_*'$ has a finite jump from $\rho_c'(T_*)<0$ to $0$ at $T_*$, so $\rho_*''$ is a locally integrable function plus the jump contribution $-\rho_c'(T_*)\delta_{T_*}$ in the distributional sense. Since $I_{0+}^{2-\alpha}$ acts by convolution with the locally integrable kernel $(t-s)^{1-\alpha}/\Gamma(2-\alpha)$, for $t>T_*$
$$
{}^C D_{0+}^{\alpha}\rho_*(t)
 =\frac{1}{\Gamma(2-\alpha)}
 \left[\int_0^{T_*}(t-s)^{1-\alpha}\rho_c''(s)\,ds
       -\rho_c'(T_*)(t-T_*)^{1-\alpha}\right].
\tag{3.9}
$$
Integration by parts, using $\frac{d}{ds}(t-s)^{1-\alpha}=(\alpha-1)(t-s)^{-\alpha}$ and $\rho_c'(0)=v_0$, gives
$$
\int_0^{T_*}(t-s)^{1-\alpha}\rho_c''(s)\,ds
 =(t-T_*)^{1-\alpha}\rho_c'(T_*)-t^{1-\alpha}v_0
  -(\alpha-1)\int_0^{T_*}(t-s)^{-\alpha}\rho_c'(s)\,ds .
$$
Substituting into (3.9), the boundary terms at $T_*$ cancel and, using
$- (\alpha-1)/\Gamma(2-\alpha)=1/\Gamma(1-\alpha)$
(equivalently $\Gamma(2-\alpha)=(1-\alpha)\Gamma(1-\alpha)$),
$$
{}^C D_{0+}^{\alpha}\rho_*(t)
 =-\frac{v_0}{\Gamma(2-\alpha)}t^{1-\alpha}
  +\frac{1}{\Gamma(1-\alpha)}\int_0^{T_*}(t-s)^{-\alpha}\rho_c'(s)\,ds ,
$$
which is (3.5).

If $v_0\le0$, then $-v_0t^{1-\alpha}/\Gamma(2-\alpha)\ge0$ (strict if $v_0<0$). Also $\rho_c'(s)<0$ on $(0,T_*)$ by (2.5), so the integral is negative; since $\Gamma(1-\alpha)<0$ for $1<\alpha<2$, the second term is strictly positive. Thus $q(t)>0$ for every $t>T_*$. The asymptotic (3.6) follows from $\int_0^{T_*}\rho_c'=-\rho_0$ and $\Gamma(2-\alpha)=(\alpha-1)|\Gamma(1-\alpha)|>0$.

Now suppose $v_0>0$. For $t\ge2T_*$ and $0\le s\le T_*$, we have $t-s\ge t-T_*\ge t/2$, hence $(t-s)^{-\alpha}\le2^\alpha t^{-\alpha}$. Since $\rho_c'<0$ on $(0,T_*)$,
$$
\left|\int_0^{T_*}(t-s)^{-\alpha}\rho_c'(s)\,ds\right|
 \le 2^\alpha t^{-\alpha}\int_0^{T_*}|\rho_c'(s)|\,ds
 =2^\alpha\rho_0\,t^{-\alpha},
$$
because $\int_0^{T_*}|\rho_c'|=-\int_0^{T_*}\rho_c'=\rho_c(0)-\rho_c(T_*)=\rho_0$. Therefore, for $t\ge2T_*$,
$$
q(t)\le -\frac{v_0}{\Gamma(2-\alpha)}t^{1-\alpha}
 +\frac{2^\alpha\rho_0}{|\Gamma(1-\alpha)|}t^{-\alpha}
 =t^{-\alpha}\left[-\frac{v_0}{\Gamma(2-\alpha)}t
  +\frac{2^\alpha\rho_0}{|\Gamma(1-\alpha)|}\right].
$$
Using $\Gamma(2-\alpha)/|\Gamma(1-\alpha)|=\alpha-1$, the bracket is strictly negative whenever
$t>2^\alpha(\alpha-1)\rho_0/v_0$. Thus $q(t)<0$ for all $t\ge t_0$ with $t_0$ in (3.7). The asymptotic (3.8) follows from dominated convergence in the integral, whose leading contribution is
$\Gamma(1-\alpha)^{-1}(-t^{-\alpha}\rho_0)=+\rho_0|\Gamma(1-\alpha)|^{-1}t^{-\alpha}$, which is $O(t^{-\alpha})$ and is dominated by the exact first term of order $t^{1-\alpha}$ with $1-\alpha<0$ and $1-\alpha<-\alpha$. This proves (3.8). $\square$

### Remarks

1. **Positive initial slope obstruction.** In the archived linear $1<\alpha<2$ problem, $v_0>0$ was the unclassified case. Theorem 3.1(b) shows, for the threshold force, that although a finite first zero always exists, the absorption reaction is eventually strictly negative for every $v_0>0$, with explicit onset $t_0$ and leading coefficient $-v_0/\Gamma(2-\alpha)$. Thus no nonnegative complementarity reaction can be obtained from the canonical absorbed solution. For $v_0\le0$ the reaction is strictly positive for all $t>T_*$, extending the archived linear-law absorption picture to the threshold force.
2. **Order asymmetry.** For $0<\alpha<1$ the absorption reaction is negative at every post-contact time, for every parameter. The sign change across $\alpha=1$ comes from the factor $1/\Gamma(1-\alpha)$ in the Caputo representation: it is positive for $\alpha<1$ and negative for $\alpha>1$, while the boundary initial-slope term appears only for $\alpha>1$.

---

## 4. General lower-bound threshold forces

The exact Coulomb computation extends by comparison to any force bounded below by a positive constant.

### Theorem 4.1 (lower-bound stopping criterion)

Let $0<\alpha<1$ or $1<\alpha<2$, let $F:(0,\infty)\to(0,\infty)$ be continuous and suppose there is $c>0$ such that $F(\rho)\ge c$ for all $\rho>0$. Let $\rho$ be a solution of
$$
{}^C D_{0+}^{\alpha}\rho(t)=-F(\rho(t))
\tag{4.1}
$$
with $\rho(0)=\rho_0>0$ (and $\rho'(0)=v_0$ if $1<\alpha<2$), defined on $[0,T_c]$ where $T_c$ is the bound displayed in (4.2) or (4.3) below (for instance, a global solution). Then $\rho$ cannot stay positive on $[0,T_c]$; hence its first zero $T_*=\inf\{t>0:\rho(t)\le0\}$ satisfies $T_*\le T_c<\infty$. Explicitly:

* for $0<\alpha<1$,
  $$
  T_*\le\left(\frac{\rho_0\Gamma(1+\alpha)}{c}\right)^{1/\alpha};
  \tag{4.2}
  $$
* for $1<\alpha<2$,
  $$
  T_*\le T_c(v_0):=\max\left\{1,\ 
     \left(\frac{2\Gamma(1+\alpha)\max\{v_0,0\}}{c}\right)^{1/(\alpha-1)},\ 
     \frac{2\rho_0\Gamma(1+\alpha)}{c}\right\}.
  \tag{4.3}
  $$

**Proof.** While $\rho>0$ on $[0,t]$, the functions are positive and $F(\rho(s))\ge c$, so $I_{0+}^{\alpha}F(\rho)\ge cI_{0+}^{\alpha}1(t)=c\,t^\alpha/\Gamma(1+\alpha)$.

If $0<\alpha<1$, Lemma 1.1(1) gives
$$
\rho(t)=\rho_0-I_{0+}^{\alpha}F(\rho)(t)
 \le\rho_0-\frac{c}{\Gamma(1+\alpha)}t^\alpha
 =:\underline{R}_0(t).
$$
At $t_0=(\rho_0\Gamma(1+\alpha)/c)^{1/\alpha}$, $\underline R_0(t_0)=0$; hence $\rho(t_0)\le0$, so the first zero satisfies $T_*\le t_0$. If a solution were positive on all of $[0,t_0]$, this would contradict $\rho(t_0)\le0$; in particular no global positive solution exists.

If $1<\alpha<2$, Lemma 1.1(2) gives
$$
\rho(t)=\rho_0+v_0t-I_{0+}^{\alpha}F(\rho)(t)
 \le R(t):=\rho_0+v_0t-\frac{c}{\Gamma(1+\alpha)}t^\alpha .
\tag{4.4}
$$
Put $v_0^+=\max\{v_0,0\}$ and $t_c=T_c(v_0)$. At $t=t_c$:
- if $t_c=1$ then $t_c\ge1$, and $t^\alpha\ge t$ for $t\ge1$;
- in general $t_c\ge1$ and $t_c^{\alpha-1}\ge 2\Gamma(1+\alpha)v_0^+/c$, which gives
  $$
  \frac{c}{\Gamma(1+\alpha)}t_c^\alpha
   \ge 2v_0^+t_c\ge v_0t_c ;
  $$
- also $t_c\ge 2\rho_0\Gamma(1+\alpha)/c$ gives $c\,t_c/(2\Gamma(1+\alpha))\ge\rho_0$.

Hence
$$
R(t_c)=\rho_0+v_0t_c-\frac{c}{\Gamma(1+\alpha)}t_c^\alpha
 \le \rho_0-\frac{c}{2\Gamma(1+\alpha)}t_c^\alpha
 \le \rho_0-\frac{c}{2\Gamma(1+\alpha)}t_c
 \le 0 .
$$
Thus $\rho(t_c)\le0$, and if the solution is defined on $[0,t_c]$ its first zero satisfies $T_*\le t_c$; no global solution can remain positive. $\square$

**Remark (contrast with linear damping).** For $F(\rho)=\lambda\rho$, the archived result for $0<\alpha<1$ gives $\rho(t)=\rho_0E_\alpha(-\lambda t^\alpha)>0$ for all finite $t$, so $T_*=\infty$: a force that vanishes linearly at the origin does not produce finite stopping. Theorem 4.1 shows that any strictly positive lower bound $F\ge c>0$ restores finite stopping with explicit constants $T_c$. This answers affirmatively the threshold-force question of Volume I, Part II, “What remains open”, item 2, in the scalar proper-time model.

---

## 5. Energy and stopping distance

For the exact threshold force, in the cases where $\rho_c'(t)<0$ on $(0,T_*)$ (always for $0<\alpha<1$; for $1<\alpha<2$ when $v_0\le0$), one has on $(0,T_*)$
$$
\frac{d}{dt}\bigl(m\cosh\rho_c(t)\bigr)
 =m\sinh\rho_c(t)\,\rho_c'(t)<0 .
\tag{5.1}
$$
Thus the medium-frame energy decreases from $E(0)=m\cosh\rho_0$ to $E(T_*)=m$, the total released energy is exactly
$$
Q_{\rm tot}=m(\cosh\rho_0-1),
\tag{5.2}
$$
and after absorption $E=m$ is constant. The stopping distance is finite:
$$
s_*=\int_0^{T_*}\sinh\rho_c(s)\,ds<\infty .
\tag{5.3}
$$
For $1<\alpha<2$ and $v_0>0$, $\rho_c$ first increases to its maximum and then decreases; the energy is not monotone, although the net difference between the initial energy and the absorbed energy is still $m(\cosh\rho_0-1)$. The reaction sign obstruction of Theorem 3.1 does not depend on energy monotonicity.

If a nonnegative reaction $q\ge0$ is imposed in the sense of the complementarity system
$$
{}^C D_{0+}^{\alpha}\rho=-F_c(\rho)+q,\qquad \rho\ge0,\quad q\ge0,\quad \rho q=0,
\tag{5.4}
$$
then with $\rho=\rho_*$ one must have $q\ge0$ after $T_*$. Theorem 3.1 shows that this is possible for the canonical absorption only in the range $1<\alpha<2$, $v_0\le0$; for $0<\alpha<1$ (all $v_0$, with the forced Caputo initial jet) or for $1<\alpha<2$ with $v_0>0$, the computed reaction is eventually or everywhere negative, so the canonical absorbing continuation is not admissible in this complementarity sense.

---

## 6. Scope and limitations

* The model is the scalar radial rapidity model (0.1) with constant medium velocity $U^\mu$, fixed direction $N^\mu$, and the proper-time Caputo derivative based at $0$, inherited from the archived Part II reports. It does not treat angular dynamics on the mass hyperboloid, time-dependent or non-inertial media, curved spacetime, or a closed recoiling reservoir.
* The threshold force is the Coulomb/dry-friction law (0.2): $F_c(\rho)=c$ for $\rho>0$ and $F_c(\rho)=0$ for $\rho\le0$. We analyse the free positive branch until its first zero and the canonical absorbed continuation (3.1). We do not claim a classification of all possible solutions of fractional differential inclusions with unilateral constraints beyond the reaction computation for $\rho_*$; in particular, the negative post-contact reaction shows that the canonical absorbed continuation fails the nonnegative-reaction condition, not that no other generalized constrained evolution exists.
* For $0<\alpha<1$, the Caputo initial value problem has the single datum $\rho(0)=\rho_0$; the initial derivative of the constant-force solution is singular, $\rho_c'(t)=-ct^{\alpha-1}/\Gamma(\alpha)$, and no independent positive “$v_0$” datum exists in that order range. The $v_0>0$ obstruction applies to $1<\alpha<2$.
* The integer orders $\alpha=1$ and $\alpha=2$ are not part of the fractional theorem. At $\alpha=1$ the equation is first order and $\rho_*$ solves the threshold law with $T_*=\rho_0/c$ and zero reaction away from $T_*$; at $\alpha=2$ the classical second-order stopped solution has a positive reaction impulse $-\rho_c'(T_*)\delta_{T_*}$ at contact and zero reaction afterwards, so the fractional memory tail responsible for the negative reaction for $1<\alpha<2$ disappears at $\alpha=2$.
* Theorem 4.1 requires $F\ge c>0$ on all of $(0,\infty)$ (or at least on the range of positive values attained); it does not cover forces vanishing at $0$ such as $F(\rho)=\lambda\rho$ or $F(\rho)=\lambda\rho^p$ with $p>0$, which require a separate analysis.
* No literature-priority claim is made. Standard tools are the Caputo semigroup identities, the beta integral, integration by parts for piecewise $C^1$ functions, and elementary Volterra comparison; all proofs of the new statements are given above.

---

## 7. Relation to archived work

1. **Covariant model and $0<\alpha<1$ linear law.** `.ultramath/smy3daw2a/m8/report.md` supplies the mass-shell decomposition, the rapidity parametrisation (0.1), the energy interpretation $E=m\cosh\rho$, the Caputo/Riemann–Liouville definitions, and Theorem 3.1 for the linear $0<\alpha<1$ law (positivity, strict passivity, no finite stopping, algebraic tails). We use the model and do not reprove the linear $0<\alpha<1$ results.
2. **$1<\alpha<2$ linear law and its open item.** `results/relativistic_mechanics_findings_ii/swarm_smy587bzq_m8/report.md` proves finite first rest crossing for the linear law with $v_0=0$ (Theorem A) and $v_0<0$ (Theorem B), with explicit $T_*$ bounds, tails, and a positive absorption reaction (3.9) for $v_0\le0$. Its Section 5 states: “The threshold in $v_0$ for positivity on all of $[0,\infty)$ when $v_0>0$ is not classified here.” Theorem 3.1(b) supplies a complete answer in the threshold-force setting: $v_0>0$ produces finite first contact but destroys the nonnegative reaction with explicit onset $t_0$.
3. **Volume I Part II open item 2.** `results/relativistic_mechanics_findings.tex`, Part II, “What remains open”, item 2 asks whether threshold forces can restore finite stopping. Theorem 4.1 answers yes for every order $0<\alpha<2$ with explicit constants, and Theorem 3.1 identifies the order/initial-slope obstruction to a passive impact law.

---

## 8. Verification

`verify.py` (mpmath at 45 decimal digits, no randomness) performs the following deterministic checks and writes them to `verify_output.txt`, which ends with `ALL CHECKS PASSED`:

* numerical verification of the Caputo identities (1.1)–(1.2) on the explicit constant-force solutions, for several $\alpha\in(0,1)$ and $\alpha\in(1,2)$ and several times $t>0$ (tanh-sinh quadrature with logit endpoint desingularization);
* explicit zero values $T_*$: $\rho_c(T_*)=0$, derivative at contact strictly negative, positivity before and negativity after for samples in both order ranges and for $v_0<0,=0,>0$ when $1<\alpha<2$;
* the exact formula (2.2) for $0<\alpha<1$ and the root equation (2.4) for $1<\alpha<2$;
* reaction values: quadrature evaluation of (3.3)/(3.5) compared with the direct distributional formula (3.9) for $1<\alpha<2$; strict sign checks $q<0$ for $0<\alpha<1$; $q>0$ for $v_0\le0$; $q<0$ at and beyond $t_0$ for $v_0>0$;
* asymptotic ratios: $q(t)/(-\rho_0t^{-\alpha}/\Gamma(1-\alpha))\to1$ for $0<\alpha<1$; $q(t)/(-\frac{v_0}{\Gamma(2-\alpha)}t^{1-\alpha})\to1$ for $v_0>0$; and the $v_0\le0$ positive leading terms;
* the explicit lower-bound times $T_c$ of Theorem 4.1: verification that $R(T_c)\le0$ (and $T_*\le T_c$ for the exact Coulomb law) across parameter samples;
* energy decrease $E'<0$ for $v_0\le0$ and the total-release identity (5.2) numerically;
* consistency of the $\alpha\uparrow1$ and $\alpha\uparrow2$ limits with the classical formulas.

Numerical checks are independent diagnostics, not substitutes for the proofs.
