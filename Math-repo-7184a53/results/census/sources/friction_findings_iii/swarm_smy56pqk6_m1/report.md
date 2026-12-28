# A Caputo-to-Weyl transient theorem for the nonlinear fractionally damped oscillator with small Lipschitz friction

**Member:** `m1` (swarm `smy56pqk6`)
**Target:** the nonlinear part of open problem 4 of Part V / `smy54hzfw/m7` ("Caputo initial-value transient to the Weyl periodic state" for friction `g != 0`).
**Status:** one complete narrow theorem for `0 < alpha < 1`, harmonic forcing, and a dissipative Lipschitz nonlinearity with explicit smallness threshold and explicit constants.

---

## 1. Scope, hypotheses, and main theorem

Let `0 < alpha < 1`, `m,a,c,k > 0`, `omega > 0`, `T = 2 pi / omega`, and `F in R`.
We consider the Caputo initial-value problem

\[
m x''(t)+a\,{}^{C}D_{0+}^{\alpha}x(t)+c x'(t)+k x(t)+g(x'(t))=F\cos(\omega t),
\qquad t>0,
\tag{1.1}
\]
with `x(0)=x_0`, `x'(0)=v_0`, where `{}^{C}D_{0+}^{\alpha}` is the Caputo derivative and `g:\mathbb R\to\mathbb R` is the nonlinear friction. Here `x'` is the viscous part `c x'` plus the nonlinear part `g(x')`, exactly the splitting of Part V.

The associated periodic Weyl problem is

\[
m y''(t)+a\,D_T^{\alpha}y(t)+c y'(t)+k y(t)+g(y'(t))=F\cos(\omega t),
\qquad y(t+T)=y(t),
\tag{1.2}
\]
where `D_T^{\alpha}` is the periodic Weyl derivative of Part V (Fourier multiplier `(in\omega)^\alpha` on mode `n\ne0`, zero on the zero mode).

Throughout, for `s` in the slit plane `\mathbb C\setminus(-\infty,0]`, put

\[
\ell(s):=m s^2+a s^\alpha+c s+k,\qquad s^\alpha:=\exp(\alpha\,\mathrm{Log}\,s),
\tag{1.3}
\]
and let

\[
R(t):=\mathcal L^{-1}\!\left[\frac1{\ell(s)}\right](t)\quad(t\ge0),
\qquad\text{with }R(0):=0 .
\tag{1.4}
\]
Set

\[
\delta:=\frac{\alpha}{2},\qquad
A_\delta:=\int_0^\infty (1+t)^\delta\bigl(|R(t)|+|R'(t)|\bigr)\,dt
\tag{1.5}
\]
and

\[
C_\alpha:=\sup_{n\in\mathbb Z}\frac{1+n^2}{|\ell_n|},
\qquad
\ell_0:=k,\quad
\ell_n:=k-m(n\omega)^2+a(in\omega)^\alpha+i c n\omega\quad(n\ne0),
\tag{1.6}
\]
\[
R_1:=\frac{|F|\sqrt{T/2}}{c},\qquad
Y:=\frac{C_\alpha\bigl(|F|\sqrt{T/2}+L R_1\bigr)}{\sqrt T},
\tag{1.7}
\]
\[
C_r:=\frac{2\pi R_1}{\sqrt{3T}\,\omega\,\Gamma(1-\alpha)},\qquad
C_0:=\frac{\pi Y}{\sqrt3}\left(\frac{\omega}{\Gamma(2-\alpha)}+\omega^\alpha\right),
\qquad
\mathcal C_r:=2^\alpha\max\{C_r,C_0\}.
\tag{1.8}
\]

The constant `C_\alpha` is finite by Part V Lemma 1.3; `A_\delta` is finite by Lemma 3.1 below. Notice that `R,R',A_\delta` depend only on `m,a,c,k,\alpha` (not on `F` or `\omega`).

**Hypotheses on the friction `g`.** We assume

\[
\begin{array}{ll}
\text{(H1)} & g(0)=0;\\[2pt]
\text{(H2)} & |g(v)-g(w)|\le L|v-w|\quad\text{for all }v,w\in\mathbb R;\\[2pt]
\text{(H3)} & v\,g(v)\ge 0\quad\text{for all }v\in\mathbb R;\\[2pt]
\text{(H4)} & 0\le L\le L_*:=\dfrac12\min\left\{c,\dfrac1{A_\delta}\right\}.
\end{array}
\tag{1.9}
\]

In particular `L<c`, so the periodic Weyl equation (1.2) has a unique solution `y\in H_T^2` by Part V Theorems 2.3 and 2.4. Put

\[
w_0:=x_0-y(0),\qquad w_1:=v_0-y'(0),
\tag{1.10}
\]
\[
G_0(t):=\mathcal L^{-1}\!\left[
\frac{m(sw_0+w_1)+cw_0+a s^{\alpha-1}w_0}{\ell(s)}
\right](t),
\qquad
G_0'(t)=\mathcal L^{-1}\!\left[\frac{mw_1s-kw_0}{\ell(s)}\right](t),
\tag{1.11}
\]
\[
M_{G,\delta}^{(j)}:=\sup_{t\ge0}(1+t)^\delta\,|G_0^{(j)}(t)|,
\qquad j\in\{0,1\},
\tag{1.12}
\]
both finite by Lemma 3.4, and define

\[
C_{w'}:=\frac{M_{G,\delta}^{(1)}+a\,\mathcal C_r\,A_\delta}{1-LA_\delta},
\qquad
C_w:=M_{G,\delta}^{(0)}+a\,\mathcal C_r\,A_\delta+A_\delta\,L\,C_{w'}.
\tag{1.13}
\]

**Theorem 1.1 (Caputo-to-Weyl transient for small Lipschitz friction).**
Let `0<alpha<1`, `m,a,c,k>0`, `\omega>0`, `F\in\mathbb R`, and suppose `g` satisfies (H1)--(H4) with Lipschitz constant `L`. Let `y` be the unique `T`-periodic solution of (1.2). Let `x_0,v_0\in\mathbb R`, and let `x\in C^1([0,\infty))` be the unique solution of the Caputo problem (1.1) in the standard mild/integrated sense (see (4.4) below). Then, with `w=x-y` and the explicit constants (1.3)--(1.13),

\[
|x(t)-y(t)|\le C_w\,(1+t)^{-\alpha/2},
\qquad
|x'(t)-y'(t)|\le C_{w'}\,(1+t)^{-\alpha/2}
\qquad (t\ge0).
\tag{1.14}
\]

In particular `x(t)\to y(t)` and `x'(t)\to y'(t)` as `t\to\infty`.

The theorem contains the linear case `g=0` (`L=0`) and genuine nonlinear cases. For example, for `0<\varepsilon\le L_*`,

\[
g_\varepsilon(v)=\frac{\varepsilon v}{1+v^2}
\tag{1.15}
\]
satisfies (H1)--(H3) with Lipschitz constant `\varepsilon` (indeed `g_\varepsilon'(v)=\varepsilon(1-v^2)/(1+v^2)^2`, whose absolute value is at most `\varepsilon`), so Theorem 1.1 applies for every `\varepsilon\le L_*`.

---

## 2. Classical, accepted, and new material

**Accepted/prior inputs (not re-proved here).**

1. Part V of `results/friction_findings.tex`: periodic Fourier calculus and the periodic Weyl derivative (Section 1, Lemma 1.1 and Lemma 1.3), the a priori bounds for periodic solutions (Lemma 2.3), existence of `T`-periodic solutions under (G) (Theorem 2.3), and uniqueness when `g` is Lipschitz with `L<c` (Theorem 2.4).
2. Accepted report `results/friction_findings_ii/swarm_smy54hzfw_m7/report.md`: the linear Caputo-to-Weyl transient (Theorem 1.1 with `g=0`), the zero-free strip of `\ell` (Lemmas 3.1--3.2), and the contour-deformation representation for inverse Laplace transforms of functions of the form `Q(s)/\ell(s)` (Lemma 4.1).

**Classical tools.** Laplace transform of the Caputo derivative for `0<alpha<1`, Fourier series and Parseval, Banach contraction principle, and elementary Volterra uniqueness (Gronwall).

**New material in this note.**

1. The Caputo--Weyl defect `r_y={}^{C}D_{0+}^{\alpha}y-D_T^{\alpha}y` for a periodic `y\in H_T^2` and its explicit bound `|r_y(t)|\le \mathcal C_r(1+t)^{-\alpha}` (Lemma 3.3). The key point is that the leading tail depends on `y(0)-\bar y`, not on `y(t)`.
2. A weighted-space Volterra fixed point for the nonlinear difference `w=x-y` around the periodic Weyl solution (Lemma 3.5), with explicit contraction constant `L A_\delta`.
3. The resulting nonlinear transient theorem (Theorem 1.1) with the explicit decay rate `t^{-\alpha/2}` and explicit constants.

No literature-priority claim is made.

---

## 3. Lemmas

### Lemma 3.1 (linear resolvent kernel)

Let `0<\alpha<1` and `R` be defined by (1.4). Then `R\in C^1([0,\infty))`, `R(0)=0`, `R'(0)=1/m`, and for every `0<\delta<\alpha`,

\[
A_\delta=\int_0^\infty(1+t)^\delta(|R(t)|+|R'(t)|)\,dt<\infty.
\tag{3.1}
\]
More precisely, there are constants `C,\eta>0` (depending only on `m,a,c,k,\alpha`) such that for `t\ge1`,

\[
|R(t)|\le C(t^{-\alpha-1}+e^{-\eta t}),\qquad
|R'(t)|\le C(t^{-\alpha-2}+e^{-\eta t}).
\tag{3.2}
\]

**Proof.** As `|s|\to\infty` in the slit plane,
`1/\ell(s)=1/(m s^2)-c/(m^2s^3)-a/(m^2s^{4-\alpha})+O(|s|^{-4})`, so the standard Laplace asymptotic at infinity gives `R(t)=t/m+O(t^2)+O(t^{3-\alpha})` as `t\downarrow0`; hence `R(0)=0`, `R'(0)=1/m`, and `R,R'` are continuous at `0`. By the accepted zero-free strip Lemma 3.2 of `smy54hzfw/m7`, `\ell` has no zero in `{\rm Re}\,s\ge-\sigma_0` away from the cut `(-\infty,0]`. Applying the contour deformation of `smy54hzfw/m7` Lemma 4.1 to `1/\ell(s)` and to `s/\ell(s)` (both are `O(|s|^{-1})` at infinity and analytic off the cut in the strip) gives, for `t>0`,

\[
R(t)=-\frac1\pi\int_0^{\sigma_0}e^{-rt}\operatorname{Im}\Bigl[\frac1{\ell(-r+i0)}\Bigr]\,dr
+O(e^{-\sigma_0 t}/t),
\]
and the same formula with `s/\ell(s)` in place of `1/\ell(s)`. The Neumann series at `s=0`,
\[
\frac1{\ell(s)}=\frac1k-\frac{cs+ms^2+as^\alpha}{k^2}+\cdots,
\]
shows that the leading non-integer powers across the cut are `s^\alpha` for `1/\ell(s)` and `s^{\alpha+1}` for `s/\ell(s)`. Hence the cut integrals are `O(t^{-\alpha-1})` and `O(t^{-\alpha-2})` respectively for `t\ge1` (the remaining powers are strictly larger; the integral over `[\rho,\sigma_0]` and the vertical term are exponentially small). This proves (3.2), and (3.1) follows because `(1+t)^\delta t^{-\alpha-1}` is integrable at infinity for `\delta<\alpha` and all functions are bounded near `0`. `\square`

### Lemma 3.2 (periodic Weyl solution and its a priori bounds)

Let `g` satisfy (H1)--(H3) with Lipschitz constant `L<c`. Then (1.2) has a unique solution `y\in H_T^2`, and with `R_1,Y` from (1.7),

\[
\|y'\|_2\le R_1,\qquad
\left(\sum_{n\ne0}n^4|\hat y_n|^2\right)^{1/2}\le Y,
\tag{3.3}
\]
\[
\|y'\|_\infty\le \frac{\pi\omega Y}{\sqrt3},\qquad
\|D_T^\alpha y\|_\infty\le \frac{\pi\omega^\alpha Y}{\sqrt3}.
\tag{3.4}
\]

**Proof.** Existence and uniqueness are Part V Theorem 2.3 and Theorem 2.4(1). Part V Lemma 2.3 gives `\|y'\|_2\le R_1`. Since `g(0)=0` and `g` is `L`-Lipschitz, `\|g(y')\|_2\le L\|y'\|_2\le LR_1`; hence
`\|L_\alpha y\|_2=\|F\cos\omega\cdot-g(y')\|_2\le |F|\sqrt{T/2}+LR_1`, where `L_\alpha` is the periodic operator of Part V. By the Fourier symbol definition of `C_\alpha`,

\[
T\sum_n(1+n^2)^2|\hat y_n|^2\le C_\alpha^2\|L_\alpha y\|_2^2,
\]
so `(\sum_{n\ne0}n^4|\hat y_n|^2)^{1/2}\le Y`. Then
`\|y'\|_\infty\le\sum_{n\ne0}|n\omega|\,|\hat y_n|`
`\le\omega(\sum n^4|\hat y_n|^2)^{1/2}(\sum_{n\ne0}n^{-2})^{1/2}`
`=\pi\omega Y/\sqrt3`.
Similarly
`\|D_T^\alpha y\|_\infty\le \sum_{n\ne0}|n\omega|^\alpha|\hat y_n|`
`\le \omega^\alpha(\sum n^4|\hat y_n|^2)^{1/2}(\sum |n|^{2\alpha-4})^{1/2}`
`\le\pi\omega^\alpha Y/\sqrt3`, because `2\alpha-4<-2`. `\square`

### Lemma 3.3 (the Caputo--Weyl defect)

Let `y\in H_T^2` be `T`-periodic, real, and put

\[
r_y(t):={}^{C}D_{0+}^{\alpha}y(t)-D_T^{\alpha}y(t)\qquad(t>0),
\]
where `{}^{C}D_{0+}^{\alpha}y=I_{0+}^{1-\alpha}y'`. Then `r_y` extends continuously to `t=0` and, with `\mathcal C_r` from (1.8),

\[
|r_y(t)|\le \mathcal C_r\,(1+t)^{-\alpha}\qquad(t\ge0).
\tag{3.5}
\]

**Proof.** Write `y(t)=\bar y+\sum_{n\ne0}y_n e^{in\omega t}`, `y_n=\hat y_n`. The constant mode gives zero for both operators. For `n\ne0` and `t>0`,
\[
{}^{C}D_{0+}^{\alpha}(e^{in\omega t})
=\frac{in\omega}{\Gamma(1-\alpha)}e^{in\omega t}\int_0^t u^{-\alpha}e^{-in\omega u}\,du,
\]
while `D_T^\alpha e^{in\omega t}=(in\omega)^\alpha e^{in\omega t}`. Using
`\int_0^\infty u^{-\alpha}e^{-i\beta u}du=\Gamma(1-\alpha)(i\beta)^{\alpha-1}` for real `\beta\ne0` (principal power) and summing the absolutely convergent Fourier series gives
\[
r_y(t)=-\frac1{\Gamma(1-\alpha)}\sum_{n\ne0}in\omega\,y_n e^{in\omega t}
\int_t^\infty u^{-\alpha}e^{-in\omega u}\,du.
\tag{3.6}
\]
Integration by parts in the tail integral yields
\[
\int_t^\infty u^{-\alpha}e^{-i\beta u}\,du
=\frac{t^{-\alpha}e^{-i\beta t}}{i\beta}
-\frac{\alpha}{i\beta}\int_t^\infty u^{-\alpha-1}e^{-i\beta u}\,du,
\]
hence
\[
r_y(t)=-\frac{t^{-\alpha}}{\Gamma(1-\alpha)}(y(0)-\bar y)
+\frac{\alpha}{\Gamma(1-\alpha)}\sum_{n\ne0}y_n e^{in\omega t}
\int_t^\infty u^{-\alpha-1}e^{-in\omega u}\,du.
\tag{3.7}
\]
The last integral is bounded by `t^{-\alpha}/\alpha`. Therefore, using `|y(0)-\bar y|\le\sum_{n\ne0}|y_n|`,

\[
|r_y(t)|\le \frac{2t^{-\alpha}}{\Gamma(1-\alpha)}\sum_{n\ne0}|y_n|
\le \frac{2\pi\,t^{-\alpha}}{\sqrt{3T}\,\omega\,\Gamma(1-\alpha)}\|y'\|_2
\le C_r\,t^{-\alpha},
\tag{3.8}
\]
where Cauchy--Schwarz and Parseval were used in the second inequality. For `0<t\le1`, use instead
\[
|{}^{C}D_{0+}^{\alpha}y(t)|\le\frac{\|y'\|_\infty}{\Gamma(2-\alpha)},\qquad
|D_T^\alpha y(t)|\le\frac{\pi\omega^\alpha Y}{\sqrt3},
\]
so `|r_y(t)|\le C_0` by (3.4). Since `t^{-\alpha}\le2^\alpha(1+t)^{-\alpha}` for `t\ge1` and `C_0\le2^\alpha C_0(1+t)^{-\alpha}` for `0\le t\le1`, (3.5) follows with `\mathcal C_r=2^\alpha\max\{C_r,C_0\}`. At `t=0`, `{}^{C}D_{0+}^{\alpha}y(t)\to0` because `y'` is bounded and the kernel is integrable, while `D_T^\alpha y` is continuous; this gives the continuous extension. `\square`

### Lemma 3.4 (linear initial transient and its derivative)

Let `G_0` be defined by (1.11). Then `M_{G,\delta}^{(0)}` and `M_{G,\delta}^{(1)}` in (1.12) are finite. Moreover, as `t\to\infty`,

\[
G_0(t)=
\begin{cases}
\dfrac{a w_0}{k\Gamma(1-\alpha)}t^{-\alpha}+O(t^{-2\alpha}+e^{-\eta t}),
& w_0\ne0,\\[2ex]
\dfrac{a m\alpha\,w_1}{k^2\Gamma(1-\alpha)}t^{-(\alpha+1)}+O(t^{-(2\alpha+1)}+e^{-\eta t}),
& w_0=0,\\[2ex]
0,& w_0=w_1=0,
\end{cases}
\tag{3.9}
\]
and
\[
G_0'(t)=-\frac{a\alpha\,w_0}{k\Gamma(1-\alpha)}t^{-\alpha-1}
+O(t^{-2\alpha-1}+e^{-\eta t}),
\qquad t\ge1,
\tag{3.10}
\]
with the obvious zero case `w_0=0` giving faster decay.

**Proof.** For `G_0`, (3.9) is exactly accepted `smy54hzfw/m7` Theorem 1.1 with `F=0` and `y=0` (apply it to the homogeneous linear Caputo equation with initial data `w_0,w_1`); it yields `G_0(t)=O((1+t)^{-\alpha})`.

For `G_0'`, the Laplace identity
\[
s\bigl[m(sw_0+w_1)+cw_0+as^{\alpha-1}w_0\bigr]-w_0\ell(s)=mw_1s-kw_0
\tag{3.11}
\]
gives `\widehat{G_0'}(s)=(mw_1s-kw_0)/\ell(s)`. The same contour deformation as in Lemma 3.1, using the zero-free strip of `\ell`, applies to `\Psi(s)=(mw_1s-kw_0)/\ell(s)=O(|s|^{-1})`. Near `s=0`, the Neumann expansion gives
\[
\Psi(s)=-w_0+\frac{mw_1+cw_0}{k}s+\frac{a w_0}{k}s^\alpha
+O(|s|^{2\alpha})+O(|s|^{\alpha+1})+O(|s|^2).
\tag{3.12}
\]
The cut jump therefore starts at power `r^\alpha`, giving the leading term `-\frac{a\alpha w_0}{k\Gamma(1-\alpha)}t^{-\alpha-1}`; the remaining cut terms are `O(t^{-2\alpha-1})` and the vertical/remaining pieces are exponentially small. This proves (3.10). Continuity at `t=0` (indeed `G_0'(0)=w_1`, as seen from `\widehat{G_0'}(s)\sim w_1/s` as `|s|\to\infty`) and `\delta=\alpha/2<\alpha` imply finiteness of both suprema in (1.12). `\square`

### Lemma 3.5 (weighted Volterra fixed point)

Let `\delta=\alpha/2` and `X_\delta` be the Banach space of continuous `v:[0,\infty)\to\mathbb R` with

\[
\|v\|_\delta:=\sup_{t\ge0}(1+t)^\delta|v(t)|<\infty .
\]
Assume (H1)--(H4), let `y` be as in Lemma 3.2, and define
\[
H(t):=G_0(t)-a(R*r_y)(t),
\tag{3.13}
\]
where `*` denotes convolution on `[0,t]`. Then `H'(t)=G_0'(t)-a(R'*r_y)(t)` and

\[
\|H'\|_\delta\le M_{G,\delta}^{(1)}+a\,\mathcal C_r\,A_\delta,
\qquad
\|H\|_\delta\le M_{G,\delta}^{(0)}+a\,\mathcal C_r\,A_\delta .
\tag{3.14}
\]
If in addition `L A_\delta<1`, then the operator
\[
(Tv)(t):=H'(t)-\int_0^tR'(t-s)\bigl[g(y'(s)+v(s))-g(y'(s))\bigr]\,ds
\tag{3.15}
\]
maps `X_\delta` into itself and is a contraction with constant `L A_\delta`. Hence it has a unique fixed point `v\in X_\delta`.

**Proof.** Since `R(0)=0`, `(R*r_y)'=R'*r_y` (the endpoint term vanishes). For `t\ge0` and any `0\le s\le t`, write `u=t-s`; then
`(1+t)^\delta\le(1+s)^\delta(1+u)^\delta`. Therefore, for any continuous `f` with `\|f\|_\delta<\infty`,
\[
(1+t)^\delta\left|\int_0^tR'(t-s)f(s)\,ds\right|
\le \|f\|_\delta\int_0^t|R'(u)|(1+u)^\delta\,du
\le A_\delta\|f\|_\delta.
\tag{3.16}
\]
Taking `f=r_y`, using `|r_y(s)|\le\mathcal C_r(1+s)^{-\alpha}` with `\delta<\alpha`, gives `\|R'*r_y\|_\delta\le\mathcal C_r A_\delta`; the same argument with `R` gives the bound for `H`. This proves (3.14). The same estimate applied to the centered difference
\[
|g(y'(s)+v_1(s))-g(y'(s)+v_2(s))|\le L|v_1(s)-v_2(s)|
\]
gives
\[
\|Tv_1-Tv_2\|_\delta\le L A_\delta\|v_1-v_2\|_\delta.
\]
Mapping into `X_\delta` follows from (3.14) and the dominated-convergence continuity of the convolution kernel `R'\in L^1(0,\infty)`; the Banach contraction principle gives the unique fixed point. `\square`

---

## 4. Proof of Theorem 1.1

Let `v\in X_\delta` be the fixed point of Lemma 3.5 and put

\[
w(t):=w_0+\int_0^t v(s)\,ds .
\tag{4.1}
\]
Then `w\in C^1([0,\infty))`, `w(0)=w_0`, `w'=v`. Since `H(0)=G_0(0)=w_0` and `(R*q)(0)=0`, where
`q(t):=g(y'(t)+v(t))-g(y'(t))`, the fixed point equation is equivalent to

\[
w(t)=H(t)-(R*q)(t),
\qquad w'=H'-R'*q .
\tag{4.2}
\]
Indeed, `(H-R*q)'=H'-R'*q=v` and both sides equal `w_0` at `t=0`.

Set `x:=y+w`. Then `x(0)=y(0)+w_0=x_0` and `x'(0)=y'(0)+w_1=v_0`, because `w(0)=w_0` and `w'(0)=v(0)=H'(0)=G_0'(0)=w_1`. By the Laplace transform of the Caputo derivative for `0<\alpha<1`, and by `w=H-Rq`, `\hat R=1/\ell`, `\hat H=P_w/\ell-a\hat r_y/\ell` (where `P_w(s)=m(sw_0+w_1)+cw_0+as^{\alpha-1}w_0`), one has
\[
\ell(s)\hat w(s)=P_w(s)-a\hat r_y(s)-\hat q(s).
\tag{4.3}
\]
Equivalently, `w` satisfies the integrated Volterra equation associated with `L_C w=-a r_y-q`, where `L_C u:=m u''+a{}^{C}D_{0+}^{\alpha}u+cu'+ku`. Thus `x=y+w` satisfies
\[
m x''+a{}^{C}D_{0+}^{\alpha}x+c x'+k x+g(x')=F\cos\omega t
\]
in the standard mild/integrated sense, which for `v=x'` reads
\[
m v(t)+\frac{a}{\Gamma(2-\alpha)}\int_0^t(t-s)^{1-\alpha}v(s)\,ds
+c\int_0^t v(s)\,ds
+k\int_0^t(t-s)v(s)\,ds+\int_0^t g(v(s))\,ds
=m v_0+\frac{F}{\omega}\sin\omega t-kx_0t.
\tag{4.4}
\]
This is the standard weak form of the Caputo initial-value problem; if `x` is `C^2`, it is equivalent to (1.1) pointwise.

Uniqueness in this class follows from a short Volterra-Gronwall argument: if `v,\tilde v` are two continuous solutions and `M(t)=\max_{0\le s\le t}|v(s)-\tilde v(s)|`, then
\[
m M(t)\le\left[\frac{a\,t^{2-\alpha}}{\Gamma(2-\alpha)(2-\alpha)}+ct+\frac k2t^2+Lt\right]M(t).
\tag{4.5}
\]
For `t` small enough the bracket is `<m/2`, hence `M(t)=0`; continuing interval by interval gives uniqueness on `[0,\infty)`. Thus the constructed `x` is the unique Caputo solution.

Finally, by (3.14), (3.16), and the fixed point bound `\|v\|_\delta\le\|H'\|_\delta/(1-LA_\delta)`, we get
\[
\|w'\|_\delta=\|v\|_\delta\le C_{w'},
\]
and, using (4.2),
\[
\|w\|_\delta\le\|H\|_\delta+A_\delta\|q\|_\delta
\le M_{G,\delta}^{(0)}+a\mathcal C_r A_\delta
+A_\delta L\|v\|_\delta\le C_w.
\]
This is (1.14) with `w=x-y`. `\square`

---

## 5. Explicit example and numerical verification

The deterministic script `verify.py` in this directory checks, with `m=a=c=k=1`, `\alpha=1/2`, `\omega=1`, `F=1`, `x_0=7/10`, `v_0=-2/5`, and
\[
g(v)=\frac{\varepsilon v}{1+v^2},\qquad \varepsilon=\frac1{10},
\]
the following points:

1. the algebraic Laplace identity (3.11) symbolically;
2. that `g_\varepsilon` is dissipative with Lipschitz constant `\varepsilon`;
3. the Fourier-collocation periodic Weyl solution `y`, its residual, the a priori bounds (3.3), and the bound (3.5) for `r_y` computed directly from `{}^{C}D_{0+}^{\alpha}y` and `D_T^{\alpha}y`;
4. finiteness and numerical value of `A_\delta` (here `A_\delta\approx 2.68`), hence `L A_\delta\approx0.268<1`;
5. the finiteness of `M_{G,\delta}^{(0)},M_{G,\delta}^{(1)}` and the asymptotic formulas (3.9)--(3.10);
6. the Volterra fixed point on two grids `h=0.05` and `h=0.025` up to `t=30`, checking the weighted bounds (1.14) and convergence of `w` between the grids.

For this example, `C_\alpha\approx1.387`, `\mathcal C_r\approx5.889`, and the explicit theorem constants are about `C_{w'}\approx 22.8`, `C_w\approx 22.4`; the observed weighted transient is below `0.51`.

---

## 6. What is not claimed / what remains open

* This note does not settle the full nonlinear open problem for all `g` satisfying (G) with `L<c`; it settles the **small-Lipschitz** range `L\le L_*` where the resolvent contraction `L A_\delta<1` holds. Whether the transient survives for every `g` with `L<c`, or for merely monotone/pointwise dissipative `g`, remains open.
* The rate `t^{-\alpha/2}` is not asserted sharp. In the linear case `g=0`, `smy54hzfw/m7` proves the sharp `t^{-\alpha}` tail; our nonlinear proof loses a factor `1/2` in the exponent to absorb the Lipschitz nonlinearity in a weighted space.
* No uniformity in `\alpha\downarrow0` or `\alpha\uparrow1` is claimed, and no superlinear friction (`g(v)=\varepsilon v^3`, etc.) is treated.
* Only harmonic forcing `F\cos(\omega t)` and `0<\alpha<1` are treated; the case `1<\alpha<2` and non-periodic forcing are left aside.
* The periodic existence/uniqueness and linear zero-free-strip inputs are accepted results of Part V and `smy54hzfw/m7`, not re-proved here.

---

## 7. Files

* `report.md` (this file)
* `sources.md`
* `verify.py`
* `verify_output.txt`
