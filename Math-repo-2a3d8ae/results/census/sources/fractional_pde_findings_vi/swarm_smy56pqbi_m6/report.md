# Nonlinear orbital instability of focusing fractional cubic NLS plane waves on the circle in the multi-mode regime $4A^2\ge S_2$

**Member:** `m6` (swarm `smy56pqbi`, direction `d4`; target: the multi-mode unstable regime left open in `results/fractional_pde_findings_v/swarm_smy550zgn_m6/report.md`, §7).
**Files of this directory:** `report.md` (this file, complete proof), `sources.md` (separation of archived, classical and new material), `verify.py`, `verify_output.txt` (deterministic tests ending in `ALL CHECKS PASSED`).

---

## 0. Statement of the new theorem

Let $\mathbb T_{2\pi}=\mathbb R/(2\pi\mathbb Z)$ and $\alpha>1$. For $u=\sum_{n\in\mathbb Z}\widehat u_n e^{inx}$ set
$$
  \widehat{A_\alpha u}_n=|n|^\alpha\widehat u_n .
$$
Consider the focusing cubic space-fractional NLS on $\mathbb T_{2\pi}$,
$$
  i\,\partial_t u=A_\alpha u-|u|^2u .
\tag{0.1}
$$
For $A>0$ the plane wave
$$
  u_A(t,x):=A\,e^{\,i(x-\omega t)},\qquad \omega:=1-A^2,
\tag{0.2}
$$
is an exact solution of (0.1).

For $m\ge1$ put
$$
  S_m:=|1+m|^\alpha+|1-m|^\alpha-2,
\tag{0.3}
$$
so that
$$
  S_1=2^\alpha-2,\qquad S_2=3^\alpha-1 .
\tag{0.4}
$$
For $m\ge1$ also put
$$
  T_m:=|1+m|^\alpha-|1-m|^\alpha,\qquad
  \gamma_m:=\frac12\sqrt{S_m(4A^2-S_m)} .
\tag{0.5}
$$

**Theorem 1 (nonlinear orbital instability in the regime $4A^2\ge S_2$).**
Assume
$$
  \alpha>1,\qquad A>0,\qquad 4A^2\ge S_2=3^\alpha-1 .
\tag{0.6}
$$
Define
$$
  I:=\{m\ge1: S_m<4A^2\},\qquad M:=|I|\in\{1,2,\dots\},\qquad
  \gamma:=\min_{m\in I}\gamma_m>0 .
\tag{0.7}
$$
Let $s=2$ and use the Fourier Sobolev norm
$\|f\|_{H^2}^2=\sum_{n\in\mathbb Z}(1+n^2)^2|\widehat f_n|^2$.
There exists a constant $\varepsilon=\varepsilon(\alpha,A)>0$ (explicit through the escape lemma of §2 and the formulas of §5) such that for every $\delta>0$ there is an initial datum $u_0\in H^2(\mathbb T_{2\pi})$ with
$$
  \mathcal M(u_0):=\int_0^{2\pi}|u_0(x)|^2\,dx=2\pi A^2,
  \qquad
  \inf_{\theta\in\mathbb R}\|u_0-e^{i\theta}Ae^{ix}\|_{H^2}<\delta ,
\tag{0.8}
$$
whose maximal forward solution $u(t)$ of (0.1) reaches, at some finite $t>0$,
$$
  \inf_{\theta\in\mathbb R}
  \bigl\|u(t)-e^{i\theta}u_A(t,\cdot)\bigr\|_{H^2}>\varepsilon .
\tag{0.9}
$$
The same conclusion holds for the carrier $k=-1$ (replace $x$ by $-x$).

Since $S_m$ is strictly increasing in $m\ge1$ and $S_m\to+\infty$ (archived Lemma 1 recalled in §1.1), the set $I$ is always finite and nonempty. In the strictly multi-mode case $4A^2>S_2$ one has $M\ge2$. At the endpoint $4A^2=S_2$ one has $I=\{1\}$ but the next block $m=2$ is a non-diagonalizable Jordan block with linear growth in time; Theorem 1 covers this endpoint and, more generally, every exact resonance $4A^2=S_m$ ($m\ge2$), because the neutral part of the linear propagator grows at most polynomially (Lemma 2.1 with $p=1$).

**What is new relative to the accepted report `smy550zgn/m6`.** That report proved Theorem 1 under the one-unstable-pair window
$$
  S_1<4A^2<S_2
\tag{0.10}
$$
and explicitly left open the multi-mode regime $4A^2\ge S_2$ (and the borderline $4A^2=S_1$, see §7). Theorem 1 settles the entire regime $4A^2\ge S_2$, including all the resonance endpoints $4A^2=S_m$ with $m\ge2$. The new ingredients are:

* the finite-dimensional hyperbolic/unstable manifold and escape lemma (Lemma 2.1), which allows a finite-dimensional unstable space of arbitrary dimension $M$ and a neutral part $Y$ whose semigroup grows at most polynomially; and
* the block analysis of §3 producing the decomposition $X=U\oplus Y$ with $\dim_{\mathbb C}U=M$ and $\|S(t)|_Y\|\le M_Y(1+t)$.

The borderline $4A^2=S_1$, where no exponentially unstable mode remains, is **not** treated here and is stated as open in §7.

---

## 1. Notation, imported facts, and the reduced system

### 1.1 Fourier conventions and archived linear facts

For $f\in L^2(\mathbb T_{2\pi})$ write
$$
  \widehat f_n=\frac1{2\pi}\int_0^{2\pi}f(x)e^{-inx}\,dx,\qquad
  f=\sum_{n\in\mathbb Z}\widehat f_n e^{inx},\qquad
  \int_0^{2\pi}|f|^2=2\pi\sum_n|\widehat f_n|^2 .
\tag{1.1}
$$
For $s\ge0$ let $\|f\|_{H^s}^2=\sum_n(1+n^2)^s|\widehat f_n|^2$.

The following facts are accepted inputs from the archived linear report
`results/fractional_pde_findings_ii/swarm_smy4zvbn2_m2/report.md` (Lemmas 1–2 and Theorem 5 there; see also Part VIII of `results/fractional_pde_findings.tex`). They are quoted here for completeness and are not claimed as new.

* **(L1) Order properties.** For $\alpha>1$ and $k\in\mathbb Z$, with $S_m^{(k)}:=|k+m|^\alpha+|k-m|^\alpha-2|k|^\alpha$, one has $S_0^{(k)}=0$, $S_m^{(k)}>0$ for $m\ne0$, $m\mapsto S_m^{(k)}$ is strictly increasing on $m\in\{0,1,2,\dots\}$ and $S_m^{(k)}\to+\infty$. For $k=1$ we write $S_m:=S_m^{(1)}$ as in (0.3).
* **(L2) Pair matrix.** With $T_m=|1+m|^\alpha-|1-m|^\alpha$ and $S_m=|1+m|^\alpha+|1-m|^\alpha-2$ (for $k=1$), the pair $v_m=(b_m,c_m)=(\widehat w_m,\overline{\widehat w_{-m}})$ of the focusing linearization obeys
  $$
    i\dot v_m=M_mv_m,\qquad
    M_m=\begin{pmatrix}
      |1+m|^\alpha-1-A^2 & -A^2\\[1mm]
      A^2 & -(|1-m|^\alpha-1-A^2)
    \end{pmatrix}\in M_2(\mathbb R),
  \tag{1.2}
  $$
  with
  $$
    \operatorname{tr}M_m=T_m,\qquad
    \Delta_m:=(\operatorname{tr}M_m)^2-4\det M_m=S_m(S_m-4A^2)
  \tag{1.3}
  $$
  (the focusing sign; $\Delta_m$ may have either sign), and $(2M_m-T_mI)^2=\Delta_m I$.
* **(L3) Exact focusing classification.** Let $B_m:=-iM_m$.
  If $4A^2>S_m$ (so $\Delta_m<0$), then $B_m$ has the two distinct eigenvalues
  $$
    \lambda_m^\pm=\pm\gamma_m-\frac i2T_m,\qquad
    \gamma_m=\frac12\sqrt{S_m(4A^2-S_m)}>0,
  \tag{1.4}
  $$
  and is diagonalizable. If $4A^2<S_m$ (so $\Delta_m>0$), then for every $t\in\mathbb R$
  $$
    \sup_{t\in\mathbb R}\|e^{-iM_mt}\|_{\mathbb C^2\to\mathbb C^2}
      =\sqrt{\frac{S_m}{S_m-4A^2}} .
  \tag{1.5}
  $$
  If $4A^2=S_m$ (so $\Delta_m=0$), then $(2M_m-T_mI)/2$ is a nonzero real nilpotent $2\times2$ matrix.

### 1.2 Sobolev algebra, modulation, and the archived reduction

Let
$$
  E_0:=\Big(\sum_{n\in\mathbb Z}\frac1{(1+n^2)^2}\Big)^{1/2},\quad
  E_1:=\Big(\sum_{n\in\mathbb Z}\frac{n^2}{(1+n^2)^2}\Big)^{1/2},\quad
  C_{\mathrm{alg}}:=6(E_0+E_1).
\tag{1.6}
$$
By Cauchy–Schwarz, $\|fg\|_{H^2}\le C_{\mathrm{alg}}\|f\|_{H^2}\|g\|_{H^2}$ and $\||f|^2f\|_{H^2}\le C_{\mathrm{alg}}^2\|f\|_{H^2}^3$ (archived, `smy53rnyl/m2` §1.2 and `smy550zgn/m6` (1.2)–(1.3)).

Let
$$
  X:=\{w\in H^2(\mathbb T_{2\pi}):\widehat w_0=0\},\qquad
  \|w\|_X:=\|w\|_{H^2}.
\tag{1.7}
$$
For $w\in X$ write $a_m:=\widehat w_m$ for $m\ne0$, and for $m\ge1$ put $b_m:=a_m$, $c_m:=\overline{a_{-m}}$, $v_m:=(b_m,c_m)\in\mathbb C^2$. Then
$$
  \|w\|_X^2=\sum_{m\ge1}(1+m^2)^2\bigl(|b_m|^2+|c_m|^2\bigr).
\tag{1.8}
$$

The following reduction is the accepted focusing mass/phase reduction of `results/fractional_pde_findings_v/swarm_smy550zgn_m6/report.md` (§§2–4, 6), valid for every $\alpha>1$ and $A>0$; it is used here as a black box and is not reproved.

* **(R1) Reduced system.** There exist explicit $r_A>0$ and $L_A<\infty$ (depending only on $A$ and $C_{\mathrm{alg}}$) such that the focusing NLS (0.1) near $u_A$ is equivalent, via the mass- and phase-fixed chart of `smy550zgn/m6` §3, to
  $$
    \dot w=Bw+N(w),\qquad w\in X,
  \tag{1.9}
  $$
  where $B$ acts blockwise on the pairs (1.8) by the matrices $B_m=-iM_m$ of (1.2), and $N:X\to X$ satisfies, for $\|w\|_X,\|z\|_X\le r_A$,
  $$
    \|N(w)\|_X\le L_A\|w\|_X^2,\qquad
    \|N(w)-N(z)\|_X\le L_A\bigl(\|w\|_X+\|z\|_X\bigr)\|w-z\|_X .
  \tag{1.10}
  $$
* **(R2) Lifting.** Let $w(t)$ be a mild solution of (1.9) remaining in $\|w\|_X\le r_A$ on its interval of definition. Put
  $$
    \rho(w):=\Big(A^2-\sum_{m\ne0}|a_m|^2\Big)^{1/2},\qquad
    \phi(t,x):=\rho(w(t))+\sum_{m\ne0}a_m(t)e^{imx},
  \tag{1.11}
  $$
  $$
    \nu(t):=A^2-\frac{\operatorname{Re}\widehat{|\phi(t)|^2\phi(t)}_0}{\rho(w(t))},\qquad
    \theta(t):=\int_0^t\nu(s)\,ds,\qquad
  \tag{1.12}
  $$
  $$
    u(t,x):=e^{\,i(x-(1-A^2)t)}e^{-i\theta(t)}\phi(t,x).
  \tag{1.13}
  $$
  Then $u$ is a solution of (0.1) with
  $$
    \frac1{2\pi}\int_0^{2\pi}|u(t,x)|^2\,dx=\rho(w(t))^2+\sum_{m\ne0}|a_m(t)|^2=A^2
    \qquad\text{for all }t,
  \tag{1.14}
  $$
  and, with
  $$
    D_0(w)^2:=|\rho(w)-A|^2+\|w\|_X^2 ,
  \tag{1.15}
  $$
  one has for all $t$ in the interval of definition
  $$
    \frac25 D_0(w(t))
    \le \inf_{\theta\in\mathbb R}\bigl\|u(t)-e^{i\theta}u_A(t,\cdot)\bigr\|_{H^2}
    \le \frac52 D_0(w(t)) .
  \tag{1.16}
  $$
  Moreover, if $\|w\|_X\le A/2$ then
  $$
    |\rho(w)-A|\le \frac{\|w\|_X^2}{A}.
  \tag{1.17}
  $$
  At $t=0$ one has $u_0(x)=e^{ix}\phi(0,x)$, $\theta(0)=0$.

We recall from `smy550zgn/m6` §1.4 that the constants $2/5$ and $5/2$ in (1.16) come from the elementary bounds
$$
  \frac25\|h\|_{H^2}\le\|e^{ix}h\|_{H^2}\le\frac52\|h\|_{H^2},
  \qquad h\in H^2(\mathbb T_{2\pi}),
\tag{1.18}
$$
and are not new.

---

## 2. An escape lemma with finite-dimensional unstable space and polynomial neutral growth

This is the new abstract ingredient. It contains the archived Lemma 3.1 of `.ultramath/smy53rnyl/m2/report.md` as the special case $d=1$, $p=0$, $C_U=1$.

**Lemma 2.1 (escape lemma).**
Let $X$ be a complex Banach space and let $S(t)$ ($t\ge0$) be a strongly continuous semigroup on $X$. Suppose:
1. $X=U\oplus Y$ is a direct sum of closed $S(t)$-invariant subspaces, with $d:=\dim_{\mathbb C}U<\infty$.
2. The restriction $S(t)|_U$ extends to a group on $U$ which is diagonalizable: there is a basis $e_1,\dots,e_d$ of $U$ and complex numbers $\lambda_1,\dots,\lambda_d$ with
   $$
     S(t)e_j=e^{\lambda_j t}e_j\quad(t\in\mathbb R),\qquad
     \gamma_j:=\operatorname{Re}\lambda_j\ge\gamma
   \tag{2.1}
   $$
   for some $\gamma>0$, and there is $C_U\ge1$ such that
   $$
     \|S(t)|_U\|\le C_U e^{\gamma t}\qquad(t\le0).
   \tag{2.2}
   $$
3. There exist $M\ge1$ and $p\ge0$ such that
   $$
     \|S(t)|_Y\|\le M(1+t)^p\qquad(t\ge0).
   \tag{2.3}
   $$
4. $N$ is defined and continuous in a neighbourhood of $0$ in $X$, with $N(0)=0$, and there are $L>0$, $r_N>0$ such that
   $$
     \|N(x)\|\le L\|x\|^2,\qquad
     \|N(x)-N(z)\|\le L(\|x\|+\|z\|)\|x-z\|
     \quad(\|x\|,\|z\|\le r_N).
   \tag{2.4}
   $$
5. Mild solutions of
   $$
     \dot x=Bx+N(x),\qquad x(0)=x_0,
   \tag{2.5}
   $$
   exist locally, are unique, and extend until they leave every bounded ball contained in $B(0,r_N)$.

Then there exists $\varepsilon>0$ such that for every $\delta>0$ there is $x_0\in X$ with $\|x_0\|<\delta$ whose maximal forward mild solution satisfies $\|x(t)\|\ge\varepsilon$ at some finite $t>0$.

**Proof.**
Write $P_U:X\to U$ and $P_Y:X\to Y$ for the projections; they are bounded because $U$ is finite-dimensional and closed.

*Step 1: backward fixed point and local unstable graph.*
Choose $\eta\in(0,\gamma/2)$ (for concreteness $\eta=\gamma/4$). Define the Banach space
$$
  \mathcal E_\eta:=\bigl\{x:(-\infty,0]\to X\text{ continuous}:\
  \|x\|_\eta:=\sup_{t\le0}e^{-\eta t}\|x(t)\|<\infty\bigr\}.
\tag{2.6}
$$
For $u_0\in U$ define $\Phi_{u_0}$ on $\mathcal E_\eta$ by
$$
  (\Phi_{u_0}x)_U(t)
    :=S(t)u_0+\int_0^t S(t-s)\big|_{U}\,P_U N(x(s))\,ds,
  \qquad t\le0,
\tag{2.7}
$$
$$
  (\Phi_{u_0}x)_Y(t)
    :=\int_{-\infty}^t S(t-s)\big|_{Y}\,P_Y N(x(s))\,ds,
  \qquad t\le0 .
\tag{2.8}
$$
The integrals converge for $x\in\mathcal E_\eta$: in (2.7) one has $t-s\le0$ for $s\in[t,0]$, so (2.2) gives exponential decay; in (2.8) one has $t-s\ge0$ and $\|N(x(s))\|\le L\|x(s)\|^2\le L\|x\|_\eta^2e^{2\eta s}$, and $2\eta>0$.

Let
$$
  K:=L\Bigl(\frac{C_U\|P_U\|}{\gamma-2\eta}
      +M\|P_Y\|C_1(\eta)\Bigr),\qquad
  C_1(\eta):=\int_0^\infty(1+r)^pe^{-2\eta r}\,dr<\infty .
\tag{2.9}
$$
If $\|x\|_\eta\le\rho$, then $\|x(s)\|\le\rho e^{\eta s}$ for $s\le0$. Using (2.2),
$$
  e^{-\eta t}\int_t^0\|S(t-s)|_U\|e^{2\eta s}\,ds
  \le C_U e^{-\eta t}\int_t^0 e^{\gamma(t-s)}e^{2\eta s}\,ds
  = C_U\,\frac{e^{\eta t}-e^{(\gamma-\eta)t}}{\gamma-2\eta}
  \le \frac{C_U}{\gamma-2\eta}\qquad(t\le0),
\tag{2.10}
$$
because $\gamma-\eta>\eta>0$ and $t\le0$. Similarly, with $r=t-s\ge0$,
$$
  e^{-\eta t}\int_{-\infty}^t(1+t-s)^pe^{2\eta s}\,ds
  =e^{\eta t}\int_0^\infty(1+r)^pe^{-2\eta r}\,dr
  \le C_1(\eta)\qquad(t\le0).
\tag{2.11}
$$
These inequalities, together with $e^{-\eta t}\|S(t)u_0\|\le C_U\|u_0\|$ (from (2.2) and $\gamma-\eta>0$), yield
$$
  \|\Phi_{u_0}x\|_\eta\le C_U\|u_0\|+K\rho^2 .
\tag{2.12}
$$
If $x,z$ both lie in the $\rho$-ball, the Lipschitz bound (2.4) gives
$$
  \|\Phi_{u_0}x-\Phi_{u_0}z\|_\eta
    \le 2K\rho\,\|x-z\|_\eta .
\tag{2.13}
$$
Choose $\rho>0$ so that $2K\rho\le\frac12$ and $K\rho\le\frac14$. Then for every $u_0\in U$ with $\|u_0\|\le\rho/(4C_U)$, the map $\Phi_{u_0}$ is a contraction from the closed $\rho$-ball of $\mathcal E_\eta$ into itself. Banach's theorem gives a unique fixed point $x^{(u_0)}$ with $\|x^{(u_0)}\|_\eta\le\rho$.

For sufficiently small $u_0$ one also has the linear bound $\|x^{(u_0)}\|_\eta\le2C_U\|u_0\|$: indeed, if $\ell:=2C_U\|u_0\|$ satisfies $K\ell\le\frac12$, then $\Phi_{u_0}$ maps the $\ell$-ball into itself. Consequently, with
$$
  h(u_0):=P_Yx^{(u_0)}(0),
\tag{2.14}
$$
the formula (2.8) evaluated at $t=0$ gives
$$
  \|h(u_0)\|\le M\|P_Y\|L\,(2C_U\|u_0\|)^2C_1(\eta)=:C_h\|u_0\|^2,
\tag{2.15}
$$
and $h(0)=0$ with $h$ continuous near $0$.

The graph $\{G(u):=u+h(u)\}$ is a local unstable manifold. More precisely, the same shift-and-uniqueness argument as in the archived proof of Lemma 3.1 of `smy53rnyl/m2` shows:

* if $x$ is a forward mild solution of (2.5) starting at $x(0)=G(u_0)$ and staying in a sufficiently small ball on $0\le t\le T$, and $x$ is extended backward by $x(t)=x^{(u_0)}(t)$ for $t\le0$, then for each sufficiently small $\tau\ge0$ the shifted function $z_\tau(s):=x(\tau+s)$ ($s\le0$) belongs to the same fixed-point ball of $\mathcal E_\eta$ (the weight changes by at most the factor $e^{\eta\tau}$) and satisfies the fixed-point equations with parameter $P_Ux(\tau)$. Uniqueness therefore gives
  $$
    x(\tau)=G\bigl(P_Ux(\tau)\bigr)
    \tag{2.16}
  $$
  as long as $x$ stays in the small ball. The polynomial bound (2.3) enters only through the already established estimate (2.11), so the argument is unchanged from the archived case.

*Step 2: radial growth on the graph.*
Write $u=\sum_{j=1}^d u_j e_j\in U$ in the eigenbasis of (2.1) and set
$$
  |u|_{\max}:=\max_{1\le j\le d}|u_j| .
\tag{2.17}
$$
Since $U$ is finite-dimensional, there are constants $0<c_1\le c_2<\infty$ (depending on the basis and the norm of $X$) such that
$$
  c_1|u|_{\max}\le\|u\|_X\le c_2|u|_{\max},\qquad u\in U .
\tag{2.18}
$$
On the graph, for $\|u\|_X$ small enough, $\|h(u)\|\le C_h\|u\|_X^2\le\|u\|_X$, so $\|u+h(u)\|\le2\|u\|_X$. Put
$$
  g(u):=P_UN(u+h(u)),\qquad u\in U,
\tag{2.19}
$$
so that $\|g(u)\|\le4\|P_U\|L\|u\|_X^2$. If slowly $g(u)=\sum_j g_j(u)e_j$, then (2.18) gives
$$
  |g_j(u)|\le |g(u)|_{\max}\le\frac{\|g(u)\|_X}{c_1}
  \le \frac{4\|P_U\|L\,c_2^2}{c_1}|u|_{\max}^2 .
\tag{2.20}
$$
On the invariant graph the coordinates $u_j$ solve
$$
  \dot u_j=\lambda_ju_j+g_j(u),\qquad j=1,\dots,d .
\tag{2.21}
$$
Since the right-hand side is continuous, each $u_j$ is $C^1$; the function $M(t):=|u(t)|_{\max}$ is a maximum of finitely many $C^1$ functions and has right Dini derivative
$$
  D^+M(t)=\max_{j:\,|u_j(t)|=M(t)}\frac d{dt}|u_j(t)| .
\tag{2.22}
$$
For such a maximizing $j$ (when $M(t)>0$),
$$
  \frac d{dt}|u_j|
   =\operatorname{Re}\Bigl(\frac{\overline{u_j}}{|u_j|}(\lambda_ju_j+g_j)\Bigr)
   =\gamma_j|u_j|+\operatorname{Re}\Bigl(\frac{\overline{u_j}}{|u_j|}g_j\Bigr)
   \ge \gamma M(t)-|g_j|
   \ge \gamma M(t)-C'M(t)^2 ,
\tag{2.23}
$$
where
$$
  C':=\frac{4\|P_U\|L\,c_2^2}{c_1}.
\tag{2.24}
$$
Let $r_{\mathrm{graph}}>0$ be small enough that the graph representation (2.16) and the bounds $\|u+h(u)\|\le2\|u\|_X$, $\|u+h(u)\|\le r_N/2$ hold whenever $\|u\|_X\le2c_2r_{\mathrm{graph}}$, and set
$$
  r_{\mathrm{esc}}:=\min\Bigl\{\frac{\gamma}{2C'},\ r_{\mathrm{graph}}\Bigr\}>0 .
\tag{2.25}
$$
Whenever $0<M(t)\le r_{\mathrm{esc}}$, (2.23) gives $D^+M(t)\ge\frac\gamma2 M(t)$, so $M$ grows at least exponentially and reaches $r_{\mathrm{esc}}$ in finite time from any nonzero initial $M(0)>0$ (Dini-derivative comparison).

At the hitting time $t_*$, $P_Ux(t_*)=u(t_*)$ by (2.16), hence
$$
  \|x(t_*)\|\ge\frac{\|u(t_*)\|_X}{\|P_U\|}
  \ge\frac{c_1M(t_*)}{\|P_U\|}
  \ge\frac{c_1r_{\mathrm{esc}}}{\|P_U\|}=:\varepsilon_0 .
\tag{2.26}
$$
For any $\delta>0$, choose $u_0\ne0$ so small that $\|G(u_0)\|\le\|u_0\|+C_h\|u_0\|^2<\delta$; the trajectory starting at $x_0=G(u_0)$ satisfies $\|x_0\|<\delta$ and reaches $\|x(t_*)\|\ge\varepsilon_0$. This proves the lemma with $\varepsilon=\varepsilon_0$. $\square$

**Remark 2.2 (explicit constants).** Every constant in the proof is explicit: $\eta$ may be taken as $\gamma/4$; then $C_1(\eta)=\int_0^\infty(1+r)^pe^{-2\eta r}dr$ is a finite elementary integral (for $p=1$, $C_1(\eta)=\frac1{2\eta}+\frac1{4\eta^2}$); $K$ is given by (2.9); one may take $\rho=\min\{\frac1{4K},\frac1{8K}\}$; $C_h$ by (2.15); $C'$ by (2.24); $r_{\mathrm{esc}}$ by (2.25) possibly shrunk so that the graph representation remains valid; $\varepsilon_0$ by (2.26).

---

## 3. Linear block analysis in the regime $4A^2\ge S_2$

In this section $\alpha>1$, $A>0$, $k=1$, and $S_m$, $T_m$, $M_m$, $B_m=-iM_m$, $\Delta_m$, $\gamma_m$ are as in §1.1.

**Proposition 3.1 (block decomposition for $4A^2\ge S_2$).**
Assume $\alpha>1$, $A>0$ and $4A^2\ge S_2=3^\alpha-1$. Then:

1. The set $I=\{m\ge1:S_m<4A^2\}$ equals $\{1,\dots,M\}$ for some finite $M\ge1$, and
   $$
     S_m<4A^2\quad(1\le m\le M),\qquad
     S_m\ge4A^2\quad(m\ge M+1).
   \tag{3.1}
   $$
2. For every $m\in I$, the matrix $B_m$ is diagonalizable with distinct eigenvalues
   $$
     \lambda_m^\pm=\pm\gamma_m-\frac i2T_m,\qquad \gamma_m>0,
   \tag{3.2}
   $$
   and eigenspaces $U_m$ (for $\lambda_m^+$) and $V_m$ (for $\lambda_m^-$) of complex dimension one. With the normalized $H^2$ pair norm (1.8),
   $$
     \|S(t)|_{U_m}\|=e^{\gamma_m t}\ (t\in\mathbb R),\qquad
     \|S(t)|_{V_m}\|=e^{-\gamma_m t}\le1\ (t\ge0).
   \tag{3.3}
   $$
3. For $m\ge M+1$:
   * if $S_m>4A^2$, then $\Delta_m>0$ and
     $$
       \|e^{-iM_mt}\|_{\mathbb C^2\to\mathbb C^2}
         \le \sqrt{\frac{S_m}{S_m-4A^2}}\qquad(t\in\mathbb R);
     \tag{3.4}
     $$
   * if $S_m=4A^2$ (which can occur only for $m=M+1$), then
     $$
       e^{-iM_mt}=e^{-iT_mt/2}\bigl(I-itN_m\bigr),\qquad
       N_m=\frac{2M_m-T_mI}{2}=A^2\begin{pmatrix}1&-1\\[1mm]1&-1\end{pmatrix},
     \tag{3.5}
     $$
     so $\|N_m\|=2A^2$ and
     $$
       \|e^{-iM_mt}\|_{\mathbb C^2\to\mathbb C^2}\le1+2A^2t\qquad(t\ge0).
     \tag{3.6}
     $$
4. Define
   $$
     U:=\bigoplus_{m=1}^M U_m,\qquad
     Y:=\Bigl(\bigoplus_{m=1}^M V_m\Bigr)\oplus\Bigl(\bigoplus_{m\ge M+1}\mathbb C^2\Bigr)
   \tag{3.7}
   $$
   in the pair coordinates (1.8). Then $X=U\oplus Y$ is a direct sum of closed $S(t)$-invariant subspaces, $\dim_{\mathbb C}U=M$, and setting
   $$
     \kappa_*:=\sup_{\substack{m\ge M+1\\ S_m>4A^2}}
       \sqrt{\frac{S_m}{S_m-4A^2}}<\infty,\qquad
     M_Y:=\max\bigl\{1,\ (1+2A^2)\mathbf 1_{\{4A^2=S_{M+1}\}},\ \kappa_*\bigr\},
   \tag{3.8}
   $$
   one has
   $$
     \|S(t)|_Y\|\le M_Y(1+t)\qquad(t\ge0).
   \tag{3.9}
   $$
   Moreover $S(t)$ is strongly continuous on $X$.

**Proof.**
(1) By (L1), $S_m$ is strictly increasing in $m\ge1$ and tends to $+\infty$, and $S_1=2^\alpha-2<3^\alpha-1=S_2\le4A^2$. Hence the set of indices with $S_m<4A^2$ is a nonempty initial segment $\{1,\dots,M\}$, finite because $S_m\to\infty$.

(2) For $m\in I$ we have $4A^2>S_m$, hence $\Delta_m=S_m(S_m-4A^2)<0$. By (L3), $B_m$ has the distinct eigenvalues $\lambda_m^\pm=\pm\gamma_m-\frac i2T_m$ with $\gamma_m>0$, hence is diagonalizable. On the eigenline $U_m$ for $\lambda_m^+$ the semigroup acts by the scalar $e^{\lambda_m^+t}$, whose modulus is $e^{\gamma_m t}$; on $V_m$ it acts by $e^{\lambda_m^-t}$, of modulus $e^{-\gamma_m t}$. This proves (3.3).

(3) If $S_m>4A^2$, then $\Delta_m>0$ and (3.4) is exactly (1.5) of (L3). If $S_m=4A^2$, then $\Delta_m=0$. Because the matrix $M_m$ is real and its $(1,2)$-entry equals $-A^2\ne0$, it is not a scalar matrix; thus $N_m=(2M_m-T_mI)/2$ is a nonzero nilpotent (its trace and determinant vanish). A direct substitution of $S_m=4A^2$ in (1.2) gives
$$
  2M_m-T_mI
   =\begin{pmatrix}
     S_m-2A^2 & -2A^2\\[1mm]
     2A^2 & -S_m+2A^2
   \end{pmatrix}
  =\begin{pmatrix}
    2A^2 & -2A^2\\[1mm]
    2A^2 & -2A^2
   \end{pmatrix},
$$
because $S_m=4A^2$. Hence (3.5) follows. Since $e^{-iN_mt}=I-itN_m$ (as $N_m^2=0$), and $|e^{-iT_mt/2}|=1$, (3.6) follows from $\|N_m\|_2=2A^2$: indeed $N_m=A^2(1,1)^{\mathsf T}(1,-1)$ is rank one with nonzero singular value $A^2\|(1,1)\|\|(1,-1)\|=2A^2$. Finally, $S_m=4A^2$ can occur for at most one $m$ (strict monotonicity). If it occurs for some $m\ge M+1$, then all $m<M+1$ lie in $I$, so $M+1=m$; in particular $m=M+1$.

(4) The subspaces $U_m$, $V_m$, and the pair spaces for different $m$ are independent because they belong to distinct Fourier pairs; within each pair, $U_m\oplus V_m=\mathbb C^2$ because the eigenvalues $\lambda_m^\pm$ are distinct. For $m\ge M+1$ the whole pair is assigned to $Y$. Thus $X=U\oplus Y$ is a direct sum of closed subspaces and is invariant under every $S(t)$ because $B$ is block-diagonal.

For $t\ge0$: on $V_m$ ($m\le M$) we have $\|S(t)|_{V_m}\|=e^{-\gamma_m t}\le1$; on the pair $m\ge M+1$ with $S_m>4A^2$ we have the bound (3.4) $\le\kappa_*$; and if $4A^2=S_{M+1}$, the resonant block is bounded by $1+2A^2t\le(1+2A^2)(1+t)$. Therefore
$$
  \|S(t)|_Y\|\le \max\{1,\kappa_*, (1+2A^2)\mathbf 1_{\{4A^2=S_{M+1}\}}\}(1+t)=M_Y(1+t).
$$
The supremum $\kappa_*$ is finite and explicit: since $S_m$ is strictly increasing, if $S_{M+1}>4A^2$ then $\kappa_*=\sqrt{S_{M+1}/(S_{M+1}-4A^2)}$; if $S_{M+1}=4A^2$ then $\kappa_*=\sqrt{S_{M+2}/(S_{M+2}-4A^2)}$ (with the convention that the supremum runs over $m\ge M+1$ with $S_m>4A^2$; it is attained at the first such $m$ because $S\mapsto\sqrt{S/(S-4A^2)}$ is strictly decreasing on $(4A^2,\infty)$).

Strong continuity follows from dominated convergence exactly as in `smy550zgn/m6` §5: the block norms are uniformly bounded for $m\ge M+1$ and $t$ in a compact interval (with the polynomial factor on the at most one resonant block), the finitely many blocks $m\le M$ are continuous in $t$, and $\|S(t)w-w\|_X^2=\sum_m(1+m^2)^2\|(e^{-iM_mt}-I)v_m\|^2\to0$ by dominated convergence in the weighted $\ell^2$ sum. $\square$

---

## 4. Proof of Theorem 1

Assume (0.6). Let $I=\{1,\dots,M\}$ and $\gamma=\min_{m\in I}\gamma_m>0$ be as in (0.7), and let $U,Y,S(t),M_Y$ be as in Proposition 3.1.

We apply Lemma 2.1 to the reduced system (1.9), with $X$ as in (1.7) and the semigroup $S(t)$ generated by $B$ (blockwise $e^{-iM_mt}$). The hypotheses are verified as follows.

* **(i) Decomposition.** By Proposition 3.1(4), $X=U\oplus Y$ is a closed $S(t)$-invariant decomposition with $\dim_{\mathbb C}U=M<\infty$.
* **(ii) Unstable part.** On $U$ the semigroup acts diagonally in a basis $e_m$ of normalized eigenvectors of $B_m$, $m\in I$:
  $$
    S(t)e_m=e^{\lambda_m^+t}e_m,\qquad \operatorname{Re}\lambda_m^+=\gamma_m\ge\gamma>0 .
  \tag{4.1}
  $$
  In the $H^2$ norm (1.8) the blocks $U_m$ are orthogonal for different $m$, and on each $U_m$ the action is scalar multiplication by $e^{\lambda_m^+t}$. Hence for $t\le0$,
  $$
    \|S(t)u\|_X^2
      =\sum_{m\in I}(1+m^2)^2 e^{2\gamma_m t}|z_m|^2
      \le e^{2\gamma t}\sum_{m\in I}(1+m^2)^2|z_m|^2
      =e^{2\gamma t}\|u\|_X^2,
  \tag{4.2}
  $$
  so (2.2) holds with $C_U=1$.
* **(iii) Neutral part.** By Proposition 3.1(4), $\|S(t)|_Y\|\le M_Y(1+t)$ for $t\ge0$, i.e. (2.3) holds with $p=1$.
* **(iv) Nonlinearity.** By (R1), $N$ satisfies (2.4) with $L=L_A$ and $r_N=r_A$.
* **(v) Local well-posedness.** On any bounded ball $\|w\|_X\le r'<r_A$, $N$ is Lipschitz by (1.10) and $S(t)$ is uniformly bounded on compact time intervals (by (3.3)–(3.6) and finiteness of $I$). The standard Picard contraction in $C([0,T_0],X)$ therefore gives existence and uniqueness of local mild solutions for every initial datum in the ball, and continuation until the solution leaves every ball inside $B(0,r_A)$ (the same argument as `smy550zgn/m6` §5).

Lemma 2.1 thus provides $\varepsilon_0>0$ (explicit: (2.26) and the constants listed in Remark 2.2) such that for every $\delta_0>0$ there exists $w_0\in X$ with $\|w_0\|_X<\delta_0$ whose maximal forward solution $w(t)$ satisfies
$$
  \|w(t_*)\|_X\ge\varepsilon_0
  \quad\text{for some finite }t_*>0 .
\tag{4.3}
$$

Now lift $w(t)$ to the solution $u(t)$ of the focusing NLS via (R2). By (1.14) the mass is exactly $2\pi A^2$ for all $t$ in the interval of definition, in particular at $t=0$. By (1.15)–(1.17) and (4.3), at $t=t_*$,
$$
  \inf_{\theta\in\mathbb R}\bigl\|u(t_*)-e^{i\theta}u_A(t_*,\cdot)\bigr\|_{H^2}
   \ge \frac25 D_0(w(t_*))
   \ge \frac25\|w(t_*)\|_X
   \ge \frac25\varepsilon_0
   >\frac15\varepsilon_0 .
\tag{4.4}
$$
Set $\varepsilon:=\frac15\varepsilon_0$. This gives (0.9).

At $t=0$, $u_0(x)=e^{ix}\phi(0,x)$ by (R2). Using (1.16)–(1.17),
$$
  \inf_{\theta\in\mathbb R}\|u_0-e^{i\theta}Ae^{ix}\|_{H^2}
   \le\frac52 D_0(w_0)
   =\frac52\Bigl(|\rho(w_0)-A|^2+\|w_0\|_X^2\Bigr)^{1/2}
   \le\frac52\sqrt{1+\frac{\|w_0\|_X^2}{A^2}}\;\|w_0\|_X
   \le\frac52\sqrt2\,\|w_0\|_X .
\tag{4.5}
$$
Given $\delta>0$, choose $\delta_0>0$ in (4.3) small enough that $\frac52\sqrt2\,\delta_0<\delta$ (and so that the chart hypotheses of (R1)–(R2) hold, e.g. $\delta_0\le\min\{r_A/2,A/2\}$). Then (0.8) holds, and (4.3)–(4.5) give (0.9). The case of carrier $k=-1$ follows by the reflection $x\mapsto-x$. This completes the proof of Theorem 1. $\square$

---

## 5. Explicit constants and special cases

For reference we collect the constants of the proof; none is optimized.

* $\gamma=\min_{1\le m\le M}\frac12\sqrt{S_m(4A^2-S_m)}$ with $M=\max I$ and $S_m=|1+m|^\alpha+|1-m|^\alpha-2$. Note that for $4A^2\ge S_2$ one has $M\ge1$, and $M\ge2$ iff $4A^2>S_2$.
* $M_Y$ is given by (3.8). Explicitly, if $4A^2>S_{M+1}$ then $\kappa_*=\sqrt{S_{M+1}/(S_{M+1}-4A^2)}$ and $M_Y=\max\{1,\kappa_*\}$; if $4A^2=S_{M+1}$ then $\kappa_*=\sqrt{S_{M+2}/(S_{M+2}-4A^2)}$ and $M_Y=\max\{1,1+2A^2,\kappa_*\}$.
* $C_U=1$; in (2.17)–(2.18) one may take the normalized eigenbasis of Proposition 3.1, so
  $$
    c_1=\min_{m\in I}(1+m^2),\qquad
    c_2=\sqrt M\,\max_{m\in I}(1+m^2).
  $$
* $\eta=\gamma/4$, $C_1(\eta)=\frac1{2\eta}+\frac1{4\eta^2}$,
  $$
    K=L_A\Bigl(\frac{\|P_U\|}{\gamma-2\eta}+M_Y\|P_Y\|C_1(\eta)\Bigr),
    \qquad
    \rho\le\min\Bigl\{\frac1{4K},\frac1{8K}\Bigr\},
  $$
  $C_h=M_Y\|P_Y\|L_A\,(2C_U)^2C_1(\eta)=4M_Y\|P_Y\|L_A C_1(\eta)$ as in (2.15) with $C_U=1$, and
  $$
    C'=\frac{4\|P_U\|L_A\,c_2^2}{c_1},\qquad
    r_{\mathrm{esc}}\le\frac{\gamma}{2C'},\qquad
    \varepsilon=\frac15\,\frac{c_1r_{\mathrm{esc}}}{\|P_U\|},
  $$
  after possibly shrinking $r_{\mathrm{esc}}$ to ensure the graph representation (2.16) and the chart conditions hold. The projection norms $\|P_U\|,\|P_Y\|$ are finite because $U$ is finite-dimensional; explicitly, the pairs are mutually orthogonal in $H^2$, and on the $m$-th pair the spectral projection onto $U_m$ is $P_m=(B_m-\lambda_m^-I)/(\lambda_m^+-\lambda_m^-)$, so $\|P_U\|\le\max_{m\in I}(\|B_m\|+|\lambda_m^-|)/(2\gamma_m)$ and $\|P_Y\|\le\max\{1,\max_{m\in I}(1+\|P_m\|)\}$ (with $P_Y$ equal to the identity on the pairs $m\ge M+1$).

**Special cases.**
* *Endpoint $4A^2=S_2$.* Here $I=\{1\}$, $M=1$, $m=2$ is the resonant Jordan block of (3.5), and $Y=V_1\oplus(\text{pair }m=2)\oplus\bigoplus_{m\ge3}\mathbb C^2$ has $\|S(t)|_Y\|\le M_Y(1+t)$. This is the simplest case in which the neutral part is unbounded, and it is exactly why Lemma 2.1 allows the polynomial factor $(1+t)^p$ with $p=1$.
* *Exact higher resonances $4A^2=S_m$ ($m\ge3$).* Here $I=\{1,\dots,m-1\}$, $M=m-1\ge2$, and the resonant pair $m=M+1$ has linear growth. Again $p=1$.
* *Strictly multi-mode case $4A^2>S_2$.* Here $M\ge2$; if additionally $4A^2\ne S_m$ for all $m\ge M+1$ then $Y$ is uniformly bounded ($p=0$ suffices), but Lemma 2.1 with $p=1$ covers both the non-resonant and the resonant subcases in one statement.

---

## 6. Numerical corroboration (`verify.py`)

The deterministic script `verify.py` (no randomness; fixed parameters and grids) ends with `ALL CHECKS PASSED`. It checks:

1. **Symbolic identities.** Trace/discriminant $\Delta_m=S_m(S_m-4A^2)$, Cayley–Hamilton $(2M_m-T_mI)^2=\Delta_mI$, the collapse algebra $(S-2A^2)^2=S(S-4A^2)+4A^4$, the modulation factorizations (1.18), and the edge-case identity $2M_m-T_mI=\begin{pmatrix}2A^2&-2A^2\\2A^2&-2A^2\end{pmatrix}$ when $S_m=4A^2$ (checked symbolically).
2. **Multi-mode block classification.** For several parameter pairs $(\alpha,A)$ with $4A^2\ge S_2$ (including strictly multi-mode cases with $M=3,4,5$ and exact resonances $4A^2=S_2,S_3,S_5$), it verifies: monotonicity of $S_m$; the identification $I=\{1,\dots,M\}$; eigenvalues $\pm\gamma_m-\frac i2T_m$ for $m\in I$; the exact stable-block supremum formula (3.4); the Jordan form, nilpotency $N_m^2=0$, $\|N_m\|=2A^2$ and the linear bound (3.6) at resonance; and the uniform bound $\|S(t)|_Y\|\le M_Y(1+t)$ on a fixed time grid.
3. **Lemma 2.1 estimates.** Symbolic/numeric verification of the integral bounds (2.10)–(2.11) for $p=1$, and a finite-dimensional model check that the radial Dini inequality (2.23) holds along a trajectory.
4. **Reduction and remainder.** Re-checks of the archived reduction identities (gauge compatibility, $N$ formula against direct Fourier residual, quadratic scaling $\|N(rw)\|/\|rw\|^2=O(1)$), the phase-quotient distance formula, and the modulation bounds.
5. **Nonlinear growth.** A fixed-step RK4 integration of the Galerkin truncation of (1.9) initialized along an unstable eigenvector in the multi-mode regime grows from $O(10^{-5})$ to $O(1)$ in $H^2$ by a finite time while respecting the mass constraint.

---

## 7. Scope, limitations, and what is not claimed

* **Archived input.** The linear classification (L1)–(L3), the Sobolev algebra constants (1.6), and the mass/phase reduction and remainder estimates (R1)–(R2) are accepted results of `smy4zvbn2/m2`, `smy53rnyl/m2`, and `smy550zgn/m6`; they are used as black boxes and are not claimed as new.
* **New in this report.** Lemma 2.1 (finite-dimensional unstable space, polynomially growing neutral part) and its proof, Proposition 3.1 (multi-mode block decomposition including the resonant Jordan block), and Theorem 1 for the full regime $4A^2\ge S_2$.
* **Not claimed.**
  * The borderline $4A^2=S_1=2^\alpha-2$, where no exponentially unstable eigenvalue remains and the pair $m=1$ is a Jordan block (linear growth), is **not** treated. In particular no stability or instability statement at $4A^2=S_1$ is made here.
  * No statement is made for $4A^2<S_1$ (nonlinear orbital stability or instability).
  * The carriers $|k|\ge2$ and the fractional orders $\alpha>2$ are not treated here (although the same reduction and block analysis should apply with $S_m^{(k)}=|k+m|^\alpha+|k-m|^\alpha-2|k|^\alpha$ and the modulation constants replaced by their $k$-dependent analogues).
  * No optimality of $\varepsilon$ or of the escape time is claimed, and no quantitative lower bound on the maximal existence time beyond the finite escape time is claimed.
  * No literature-priority claim is made.

---

## 8. Provenance

* Member `m6`, swarm `smy56pqbi`, direction `d4`.
* Archived inputs:
  * `results/fractional_pde_findings_ii/swarm_smy4zvbn2_m2/report.md` (Lemmas 1–2, Theorem 5; (L1)–(L3)).
  * `.ultramath/smy53rnyl/m2/report.md` (Sobolev algebra constants; abstract escape Lemma 3.1, one-dimensional case).
  * `results/fractional_pde_findings_v/swarm_smy550zgn_m6/report.md` (focusing mass/phase reduction, remainder estimates, modulation bounds, one-unstable-pair Theorem 1; open multi-mode regime in §7).
* Classical ingredients: Fourier series, Parseval, Cauchy–Schwarz, Cayley–Hamilton, the exponential of a $2\times2$ matrix, Dini derivatives of a maximum of finitely many $C^1$ functions, Picard local existence.
* Full citation separation is in `sources.md`.
