# Exact zero count of `E_alpha(-x)` on two concrete subintervals of `(4/3, 3/2)`

**Member:** `m2`, swarm `smy550zgn`, direction `d1` (PDE1, scalar
Mittag--Leffler zero structure).

**Files of this directory:** `report.md` (this file, complete proof),
`sources.md` (separation of archived/classical/new inputs), `verify.py`
(deterministic script), `verify_output.txt` (saved output ending in
`ALL CHECKS PASSED`).

**Scope and status.** The accepted report
`results/fractional_pde_findings_iv/swarm_smy53rnyl_m1/report.md` proves
that `E_alpha(-x)` has exactly one positive zero for `1 < alpha <= 4/3`,
and the archived Part II of `results/fractional_pde_findings.tex` proves
the complete count only at `alpha = 3/2` (exactly three positive zeros).
The exact count for `4/3 < alpha < 3/2` was explicitly left open in that
report (`Scope`/`Remaining open points`). Here we settle the count on two
explicit subintervals inside `(4/3, 3/2)`:

$$
\alpha\in\Bigl(\frac43,\frac{71}{50}\Bigr]\quad\Longrightarrow\quad
\text{exactly }1\text{ positive zero},
$$

$$
\alpha\in\Bigl[\frac{36}{25},\frac32\Bigr]\quad\Longrightarrow\quad
\text{exactly }3\text{ positive zeros}.
$$

Since `71/50 = 1.42 < 36/25 = 1.44`, the two intervals are disjoint and
both lie strictly inside `(4/3, 3/2)`. The open gap
`(71/50, 36/25)` is left unresolved; nothing is claimed there. No
literature-priority claim is made. All inputs not proved below are
listed in `sources.md`.

---

## 0. Main results

Let

$$
E_\alpha(z):=\sum_{k=0}^{\infty}\frac{z^k}{\Gamma(\alpha k+1)}
\qquad(\alpha>0)
$$

be the Mittag--Leffler function.

**Theorem 1 (zero count on two intervals inside `(4/3,3/2)`).**

1. *For every `alpha in (4/3, 71/50]`, the function
   `x -> E_alpha(-x)` has exactly one positive zero `x_1(alpha)`. It is
   simple, and*
   $$
   E_\alpha(-x)>0\quad(0\le x<x_1(\alpha)),\qquad
   E_\alpha(-x)<0\quad(x>x_1(\alpha)).
   $$
2. *For every `alpha in [36/25, 3/2]`, the function `x -> E_alpha(-x)`
   has exactly three positive zeros*
   $$
   0<x_1(\alpha)<x_2(\alpha)<x_3(\alpha)<\infty,
   $$
   *all simple, with sign pattern*
   $$
   E_\alpha(-x)>0\ (0\le x<x_1),\quad
   E_\alpha(-x)<0\ (x_1<x<x_2),\quad
   E_\alpha(-x)>0\ (x_2<x<x_3),\quad
   E_\alpha(-x)<0\ (x>x_3).
   $$

At `alpha = 3/2`, part 2 recovers the archived count of Theorem 3.4 of
`results/fractional_pde_findings.tex` (consistency check, not a new
claim). At `alpha = 4/3`, part 1 recovers the endpoint of the accepted
`m1` result. The endpoints `alpha = 71/50`, `alpha = 36/25`, and
`alpha = 3/2` are included.

---

## 1. Scaling and the real integral representation

Throughout `1 < alpha < 2` and `x > 0` put

$$
t:=x^{1/\alpha},\qquad
\sigma:=\sin\frac{\pi}{\alpha}\in(0,1),\qquad
c:=-\cos\frac{\pi}{\alpha}\in(0,1),
$$

and

$$
t_0:=t_0(\alpha):=\frac{\pi}{2\sigma}.
\tag{1.1}
$$

We use the archived real integral representation (Part II, Lemma 3.1 of
`results/fractional_pde_findings.tex`; reproduced as (1.2)--(1.5) in
`swarm_smy53rnyl_m1/report.md`): for `1<alpha<2` and `x>0`,

$$
E_\alpha(-x)=
\frac{2}{\alpha}e^{x^{1/\alpha}\cos(\pi/\alpha)}
 \cos\!\bigl(x^{1/\alpha}\sin(\pi/\alpha)\bigr)
+\frac{x\sin(\pi\alpha)}{\pi}
\int_0^\infty
\frac{r^{\alpha-1}e^{-r}}
{r^{2\alpha}+2x r^\alpha\cos(\pi\alpha)+x^2}\,dr .
$$

With `x = t^\alpha` and `r = t rho`, this becomes

$$
E_\alpha(-t^\alpha)
 =\frac{2}{\alpha}e^{-ct}\cos(\sigma t)-n_\alpha(t),
\tag{1.2}
$$

where

$$
n_\alpha(t):=
\frac{|\sin(\pi\alpha)|}{\pi}
\int_0^\infty
\frac{\rho^{\alpha-1}e^{-t\rho}}
{\rho^{2\alpha}+2\rho^\alpha\cos(\pi\alpha)+1}\,d\rho>0 .
\tag{1.3}
$$

The substitution `y = rho^alpha` gives the equivalent form

$$
n_\alpha(t)=
\frac{|\sin(\pi\alpha)|}{\alpha\pi}
\int_0^\infty
\frac{e^{-t\,y^{1/\alpha}}}
{y^2+2y\cos(\pi\alpha)+1}\,dy .
\tag{1.4}
$$

We write

$$
B(t):=\frac{2}{\alpha}e^{-ct}\cos(\sigma t),\qquad
A(t):=\frac{2}{\alpha}e^{-ct},\qquad
R(t):=\frac{B(t)}{n_\alpha(t)} .
\tag{1.5}
$$

Thus, by (1.2),

$$
E_\alpha(-t^\alpha)=n_\alpha(t)\bigl(R(t)-1\bigr)
\quad\text{whenever }\cos(\sigma t)>0 .
\tag{1.6}
$$

### Archived properties of `n_alpha` and the first positive hump

We use the following facts, proved in the accepted report
`swarm_smy53rnyl_m1/report.md` (Lemma 1 and Lemma 2 there). They are
quoted here as archived inputs; see `sources.md`.

* **(P1)** For every `1<alpha<2`: `n_alpha(t)>0` and `n_alpha'(t)<0`
  on `(0,infty)`; `n_alpha(0)=(2-alpha)/alpha`; and
  `M_alpha(t):=-n_alpha'(t)/n_alpha(t)` is strictly decreasing on
  `(0,infty)` (strict log-convexity of `n_alpha`).
* **(P2)** On the first positive hump `(0,t_0)`, where `cos(sigma t)>0`,
  one has `R(0)=2/(2-alpha)>1`, `R(t)->0` as `t` rises to `t_0`, and
  `(log R)'(t)` is strictly decreasing and tends to `-infty` as
  `t -> t_0^-`. Consequently there is a unique
  `t_1=t_1(alpha) in (0,t_0)` with `R(t_1)=1`, `R'(t_1)<0`, and
  `E_alpha(-t^alpha)>0` on `[0,t_1)`, `<0` on `(t_1,t_0]`.
  Thus `t_1^alpha` is the unique zero in the first hump, and it is
  simple.

Also, on the interval `[t_0,3t_0]` one has `sigma t in [pi/2,3pi/2]`,
so `cos(sigma t)<=0`; hence, by (1.2),

$$
E_\alpha(-t^\alpha)\le -n_\alpha(t)<0
\qquad(t\in[t_0,3t_0]).
\tag{1.7}
$$

---

## 2. Structure of the second positive hump

The positive humps of `cos(sigma t)` on `t>0` are the intervals
`((4k-1)t_0,(4k+1)t_0)` for integers `k>=1`, and `(0,t_0)` for `k=0`.
The second positive hump is

$$
I_2:=(3t_0,5t_0),\qquad
\sigma t\in\Bigl(\frac{3\pi}{2},\frac{5\pi}{2}\Bigr).
\tag{2.1}
$$

**Lemma 2.1 (unimodality on the second hump).**
*For every `1<alpha<2`, the function `R=B/n_alpha` is strictly
unimodal on `I_2`: there is a unique
`t_*^{(2)} in (3t_0,5t_0)` such that `R` is strictly increasing on
`(3t_0,t_*^{(2)})` and strictly decreasing on
`(t_*^{(2)},5t_0)`; moreover `R(t)->0` at both endpoints of `I_2`.
Consequently, if `max_{I_2} R>1`, then `R=1` has exactly two simple
roots in `I_2`; if `max_{I_2} R<1`, there are no roots; if the maximum
equals `1`, there is one tangential double root.*

**Proof.** For `t in I_2`, `cos(sigma t)>0`, so `R>0` and

$$
(\log R)'(t)
 =\frac{B'(t)}{B(t)}-\frac{n_\alpha'(t)}{n_\alpha(t)}
 =-c-\sigma\tan(\sigma t)+M_\alpha(t).
\tag{2.2}
$$

On `I_2`, setting `u=\sigma t-2\pi in (-pi/2,pi/2)`, the function
`tan(\sigma t)=tan u` is strictly increasing; hence
`-c-\sigma\tan(\sigma t)` is strictly decreasing, from `+infty` at
`t -> 3t_0^+` to `-infty` at `t -> 5t_0^-`. By (P1),
`M_alpha=-n_alpha'/n_alpha` is strictly decreasing on `(0,infty)`.
Therefore the right-hand side of (2.2) is strictly decreasing from
`+infty` to `-infty`, so it has a unique zero `t_*^{(2)}`. Thus `R`
increases and then decreases. At the endpoints `sigma t -> 3pi/2` or
`5pi/2`, `cos(sigma t)->0` while `n_alpha` stays positive, so
`R->0`. A strictly unimodal positive function of this shape crosses the
level `1` exactly as stated; when the maximum exceeds `1`, the two
crossings occur on the strictly monotone pieces, hence have nonzero
derivative and are simple. `square`

---

## 3. Lower bounds for `n_alpha(t)`

Put

$$
\theta:=\pi\alpha-\pi\in(0,\pi)
\quad\text{(for }1<\alpha<2\text{)} .
$$

For `1<alpha<3/2` we have `theta in (0,pi/2)`, hence

$$
\cos(\pi\alpha)=-\cos\theta,\qquad
|\sin(\pi\alpha)|=\sin\theta,
\tag{3.1}
$$

and

$$
Q_\alpha(y):=y^2+2y\cos(\pi\alpha)+1
          =y^2-2y\cos\theta+1
          =(y-\cos\theta)^2+\sin^2\theta .
\tag{3.2}
$$

In particular,

$$
\sin^2\theta\le Q_\alpha(y)\le 1+y^2
\qquad(y\ge 0,\ 1<\alpha<3/2),
\tag{3.3}
$$

where the upper bound uses `cos theta >=0`. At `alpha=3/2` one has
`theta=pi/2`, `cos theta=0`, and `Q_{3/2}(y)=1+y^2`, so (3.3) remains
valid there.

### 3.1 A refined lower bound

**Lemma 3.1 (refined lower bound).**
*Let `1<alpha<3/2` and `t>0`. Then*

$$
n_\alpha(t)\ge K_\alpha\, t^{-\alpha} D_\alpha(t),
\tag{3.4}
$$

*where*

$$
K_\alpha:=\frac{|\sin(\pi\alpha)|\Gamma(\alpha)}{\pi}
        =\frac{\sin\theta\,\Gamma(\alpha)}{\pi}>0,
\tag{3.5}
$$

*and*

$$
D_\alpha(t):=
1-\frac{\Gamma(3\alpha)}{\Gamma(\alpha)}t^{-2\alpha}
 +2\cos\theta\,\frac{\Gamma(2\alpha)}{\Gamma(\alpha)}t^{-\alpha}
 -4\cos\theta\,\frac{\Gamma(4\alpha)}{\Gamma(\alpha)}t^{-3\alpha}.
\tag{3.6}
$$

**Proof.** Since `Q_alpha(y)=(1+y^2)-2y\cos theta` with
`cos theta>=0`, and `Q_alpha<=1+y^2` by (3.3),

$$
\frac{1}{Q_\alpha(y)}
=\frac{1}{1+y^2}
 +\frac{2y\cos\theta}{(1+y^2)Q_\alpha(y)}
\ge \frac{1}{1+y^2}
 +\frac{2y\cos\theta}{(1+y^2)^2}.
\tag{3.7}
$$

We use the elementary inequalities, valid for all `y>=0`,

$$
\frac{1}{1+y^2}\ge 1-y^2,\qquad
\frac{1}{(1+y^2)^2}\ge 1-2y^2 .
\tag{3.8}
$$

Indeed, the first is equivalent to `1 >= (1-y^2)(1+y^2)=1-y^4`, and
the second to
`1 >= (1-2y^2)(1+y^2)^2 = 1-3y^4-2y^6`, both true.
Inserting (3.8) into (3.7) and then into (1.4) gives, by positivity of
the integrand,

$$
n_\alpha(t)\ge \frac{\sin\theta}{\alpha\pi}
\int_0^\infty e^{-t y^{1/\alpha}}
\bigl(1-y^2+2\cos\theta\,y(1-2y^2)\bigr)\,dy .
\tag{3.9}
$$

For `k=0,1,2,3` the substitution `u=t y^{1/\alpha}` gives

$$
\int_0^\infty y^k e^{-t y^{1/\alpha}}\,dy
=\alpha\,\Gamma\bigl(\alpha(k+1)\bigr)\,t^{-\alpha(k+1)}.
\tag{3.10}
$$

Inserting (3.10) for `k=0,1,2,3` into (3.9) and factoring out
`K_alpha t^{-alpha}` yields exactly (3.4)--(3.6). `square`

### 3.2 The crude lower bound and the tail criterion

For `1<alpha<=3/2` we have `cos(pi alpha)<=0`, so `Q_alpha(y)<=1+y^2`.
Using only the first inequality in (3.8) (instead of (3.7)) yields the
archived crude bound of `swarm_smy53rnyl_m1` (equation (4.5) there):

$$
n_\alpha(t)\ge K_\alpha\,t^{-\alpha}
\left(1-\frac{\Gamma(3\alpha)}{\Gamma(\alpha)}t^{-2\alpha}\right),
\qquad t>0.
\tag{3.11}
$$

(The archived `m1` report stated (3.11) for `1<alpha<=4/3`; the same two
lines prove it for every `1<alpha<=3/2`, because the only hypothesis
used is `cos(pi alpha)<=0`. No new priority is claimed for (3.11).)

**Lemma 3.2 (tail negativity criterion).**
*Let `1<alpha<=3/2`, let `T>0`, and suppose*

$$
cT\ge\alpha,\qquad
\gamma_\alpha:=\frac{\Gamma(3\alpha)}{\Gamma(\alpha)},\qquad
\Phi_T(\alpha):=
\frac{\dfrac{2}{\alpha K_\alpha}e^{-cT}T^\alpha}
     {1-\gamma_\alpha T^{-2\alpha}}<1,
\tag{3.12}
$$

*with the denominator positive. Then `E_alpha(-t^alpha)<0` for every
`t>=T`.*

**Proof.** Put `h(t):=A(t)/(K_alpha t^{-alpha})
=\frac{2}{\alpha K_\alpha}e^{-ct}t^\alpha`. Then
`h'(t)/h(t)=-c+\alpha/t<=0` for `t>=T` because `cT>=alpha`.
Hence `h` is nonincreasing on `[T,infty)`. The function
`1-\gamma_\alpha t^{-2\alpha}` is increasing in `t`. Therefore, for
`t>=T`,

$$
h(t)\le h(T)<1-\gamma_\alpha T^{-2\alpha}
       \le 1-\gamma_\alpha t^{-2\alpha}.
$$

Multiplying by `K_alpha t^{-alpha}>0` gives

$$
A(t)<K_\alpha t^{-\alpha}
\left(1-\gamma_\alpha t^{-2\alpha}\right)\le n_\alpha(t)
$$

by (3.11). Since `cos(sigma t)<=1`,
`E_alpha(-t^alpha)=A(t)\cos(\sigma t)-n_\alpha(t)\le A(t)-n_\alpha(t)<0`.
`square`

### 3.3 An upper bound used on the second hump

**Lemma 3.3 (upper bound for `n_alpha`).**
*For `1<alpha<=3/2` and `t>0`,*

$$
n_\alpha(t)\le \frac{K_\alpha\,t^{-\alpha}}{\sin^2\theta}
\qquad(\theta=\pi\alpha-\pi\in(0,\pi/2]).
\tag{3.13}
$$

**Proof.** By (3.2), `Q_alpha(y)>=\sin^2\theta`, so
`1/Q_alpha(y)<=1/\sin^2\theta` on `(0,infty)`. Inserting this into
(1.4) and using (3.10) for `k=0` gives

$$
n_\alpha(t)
\le \frac{\sin\theta}{\alpha\pi}\frac{1}{\sin^2\theta}
     \int_0^\infty e^{-t y^{1/\alpha}}\,dy
 =\frac{\sin\theta}{\alpha\pi\sin^2\theta}\alpha\Gamma(\alpha)t^{-\alpha}
 =\frac{\Gamma(\alpha)}{\pi\sin\theta}t^{-\alpha}
 =\frac{K_\alpha t^{-\alpha}}{\sin^2\theta}. \quad\square
$$

---

## 4. Finite certified inequalities

The only numerical/computational input to the proof is the following
finite collection of scalar inequalities, certified by directed interval
arithmetic in `verify.py` (see below).

For `1<alpha<3/2` define

$$
L_\alpha(t):=K_\alpha\,t^{-\alpha}D_\alpha(t)
\tag{4.1}
$$

with `K_alpha,D_alpha` from (3.5)--(3.6), and set

$$
\Psi(\alpha):=
\frac{B(4t_0)}{K_\alpha(4t_0)^{-\alpha}/\sin^2\theta}
=\frac{2\pi\sin\theta}{\alpha}\,
  e^{-4ct_0}\,\frac{(4t_0)^\alpha}{\Gamma(\alpha)} .
\tag{4.2}
$$

**Lemma 4.1 (interval-certified inequalities).** The following hold.

* **(C1)** For all `alpha in [4/3, 71/50]` and all
  `t in [3t_0(alpha), 5t_0(alpha)]`,
  $$
  D_\alpha(t)>0,\qquad
  \frac{d}{dt}\log L_\alpha(t)<0,\qquad
  B(t)<L_\alpha(t).
  $$
* **(C2)** For all `alpha in [4/3, 71/50]`, with `T=5t_0(alpha)`,
  $$
  \gamma_\alpha T^{-2\alpha}<0.1
  \quad\text{and}\quad
  \Phi_T(\alpha)<0.4<1 .
  $$
* **(C3)** For all `alpha in [36/25, 3/2]`,
  $$
  \Psi(\alpha)>1.1>1,
  $$
  and, with `T=7t_0(alpha)`,
  $$
  \gamma_\alpha T^{-2\alpha}<0.1
  \quad\text{and}\quad
  \Phi_T(\alpha)<0.4<1 .
  $$

**Proof (finite interval certificate).** All functions in (C1)--(C3)
are smooth on the stated compact boxes, with the branch
`theta=pi alpha-pi in [pi/3,pi/2]` and positive
`sin theta` (respectively `sin(pi alpha)`, whose absolute value equals
`sin theta`). They are enclosed using `mpmath.iv` at 50 decimal digits
with outward rounding (`mp.iv.dps=50`). The code is `verify.py`; its
saved output is `verify_output.txt`. The specific enclosures are:

* **Continuum part of (C1).** On a `160 x 100` partition of
  `[4/3,71/50] x [3,5]` in the variables `(alpha,q)`, `q=t/t_0`:
  $$
  \min \underline D_\alpha(t)\ge 0.9739\ldots>0,
  \qquad
  \max \overline{\partial_t\log L_\alpha(t)}\le
  -0.1231\ldots<-0.1 .
  $$
  Hence `D_alpha(t)>0` and `t -> L_alpha(t)` is strictly decreasing on
  `[3t_0,5t_0]` for every `alpha in [4/3,71/50]`.
* **Pointwise part of (C1), `B<L`.** Write `q=t/t_0 in [3,5]`; then
  `sigma t=q pi/2` and
  $$
  B(q)=\frac{2}{\alpha}e^{-c q t_0}\cos\frac{q\pi}{2}.
  $$
  Its derivative with respect to `t` vanishes exactly at
  $$
  q_*(\alpha)=3+\frac{2\phi}{\pi},
  \qquad \phi:=\pi\Bigl(1-\frac1\alpha\Bigr)\in\Bigl[\frac{\pi}{4},
  \frac{21\pi}{71}\Bigr],
  \tag{4.3}
  $$
  so `q_* in [3.5, 3.5916] subset [3.5,3.6]`, and `B` is increasing on
  `[3,q_*]`, decreasing on `[q_*,5]`, with global maximum
  $$
  B_{\max}=\frac{2}{\alpha}\sigma\,e^{-c t_*},
  \qquad t_*=\frac{3\pi/2+\phi}{\sigma}.
  \tag{4.4}
  $$
  Partition `[3,5]` by the exact grid `q_j=3+j/100`, `0<=j<=200`.
  On each cell `[q_j,q_{j+1}]` the already certified decrease of `L`
  gives `L(q)\ge L(q_{j+1})`. For the numerator:
  * if `q_{j+1}<=3.5`, then `q<=q_*`, so `B(q)<=B(q_{j+1})`;
  * if `q_j>=3.6`, then `q>=q_*`, so `B(q)<=B(q_j)`;
  * otherwise `B(q)<=B_{\max}`.
  Hence on every cell `B/L` is bounded above respectively by
  `B(q_{j+1})/L(q_{j+1})`, `B(q_j)/L(q_{j+1})`, or
  `B_{\max}/L(q_{j+1})`. Each of these quotients is enclosed on each
  of `320` `alpha`-boxes covering `[4/3,71/50]`; the largest upper
  enclosure obtained is
  $$
  \overline{B/L}\le 0.9940\ldots<1 .
  $$
  Thus `B(t)<L_\alpha(t)` for every `t in [3t_0,5t_0]` and every
  `alpha in [4/3,71/50]`.
* **(C2) and (C3).** Evaluating the explicit expressions for
  `Phi_T` in `200` alpha-boxes each gives
  $$
  \max_{[4/3,71/50]}\overline{\Phi_{5t_0}}\le 0.3792\ldots<0.4,
  \quad
  \max_{[4/3,71/50]}\overline{\gamma_\alpha(5t_0)^{-2\alpha}}
  \le 0.0146\ldots<0.1,
  $$
  $$
  \max_{[36/25,3/2]}\overline{\Phi_{7t_0}}\le 0.3768\ldots<0.4,
  \quad
  \max_{[36/25,3/2]}\overline{\gamma_\alpha(7t_0)^{-2\alpha}}
  \le 0.0065\ldots<0.1 .
  $$
* **(C3), `Psi>1`.** Evaluating (4.2) on `200` alpha-boxes covering
  `[36/25,3/2]` gives
  $$
  \min_{[36/25,3/2]}\underline{\Psi(\alpha)}
  \ge 1.1165\ldots>1.1 .
  $$
  `square`

The interval arithmetic uses directed outward rounding at every
operation (including `mp.iv.gamma`, `mp.iv.power`, `mp.iv.exp`,
`mp.iv.sin`, `mp.iv.cos`); the boxes cover the stated closed intervals
with an outward margin `10^{-12}`. The quoted decimal bounds are
conservative truncations of the output of `verify.py`.

**Remark 4.2 (analytic tail monotonicity).** The hypothesis `cT>=alpha`
in Lemma 3.2 is also met in both ranges, uniformly, by elementary
bounds. Indeed write `phi=pi(1-1/alpha) in (0,pi/2)`, so
`c=cos phi`, `t_0=pi/(2 sin phi)` and `c t_0=(pi/2)cot phi`.

* For `alpha in [4/3,71/50]`, `phi in [pi/4, 21 pi/71]` and
  `21/71 < 1/3`, so `phi < pi/3`, hence
  `cot phi > 1/sqrt(3)` and
  $$
  c(5t_0)=\frac{5\pi}{2}\cot\phi>\frac{5\pi}{2\sqrt3}>4.5>1.42\ge\alpha .
  $$
* For `alpha in [36/25,3/2]`, `phi in [11 pi/36, pi/3]`, so again
  `cot phi >= 1/sqrt(3)` and
  $$
  c(7t_0)=\frac{7\pi}{2}\cot\phi\ge\frac{7\pi}{2\sqrt3}>6>1.5\ge\alpha .
  $$

Thus Lemma 3.2 applies with `T=5t_0` in (C2) and `T=7t_0` in (C3).

---

## 5. Proof of Theorem 1

### Part 1: `alpha in (4/3, 71/50]`

Fix `alpha in (4/3, 71/50]`.

* **First hump `(0,t_0)`.** By archived property (P2), `E_alpha(-t^alpha)`
  has exactly one simple zero `t_1 in (0,t_0)`, with sign `+` before and
  `-` after.
* **Gap `[t_0,3t_0]`.** By (1.7), `E_alpha(-t^alpha)<0`.
* **Second hump `[3t_0,5t_0]`.** By Lemma 3.1 and (C1),
  $$
  B(t)<L_\alpha(t)\le n_\alpha(t)
  \qquad(t\in[3t_0,5t_0]).
  $$
  Hence, by (1.2),
  $$
  E_\alpha(-t^\alpha)=B(t)-n_\alpha(t)<L_\alpha(t)-n_\alpha(t)\le0 .
  $$
  So there is no zero on `[3t_0,5t_0]`.
* **Tail `[5t_0,infty)`.** By (C2) and Remark 4.2 the hypotheses of
  Lemma 3.2 hold with `T=5t_0`; hence
  `E_alpha(-t^alpha)<0` for all `t>=5t_0`.

Thus `t_1` is the only zero of `t -> E_alpha(-t^alpha)` on `(0,infty)`,
and it is simple. Since `x -> x^{1/alpha}` is a strictly increasing
smooth bijection `(0,infty)->(0,infty)` with nonvanishing derivative,
the same holds for `x -> E_alpha(-x)` at `x_1=t_1^alpha`, and the sign
pattern is `+` on `[0,x_1)`, `-` on `(x_1,infty)`. This proves part 1.

### Part 2: `alpha in [36/25, 3/2]`

Fix `alpha in [36/25, 3/2]`.

* **First hump `(0,t_0)`.** Again (P2) gives exactly one simple zero
  `t_1`, sign `+` before and `-` after.
* **Gap `[t_0,3t_0]`.** `E_alpha(-t^alpha)<0` by (1.7).
* **Second hump `(3t_0,5t_0)`.** At `t=4t_0`, `sigma t=2\pi`, hence
  `cos(sigma t)=1`, and by Lemma 3.3 and (C3),
  $$
  R(4t_0)=\frac{B(4t_0)}{n_\alpha(4t_0)}
  \ge \frac{B(4t_0)}{K_\alpha(4t_0)^{-\alpha}/\sin^2\theta}
  =\Psi(\alpha)>1.1>1.
  $$
  By Lemma 2.1, `R` is strictly unimodal on `I_2` with
  `R(3t_0^+)=R(5t_0^-)=0`; since `R(4t_0)>1`, the level `R=1` is
  crossed exactly twice in `I_2`, both crossings simple. In terms of
  `E_alpha(-t^alpha)=n_alpha(t)(R(t)-1)`, there are exactly two simple
  zeros `t_2<t_3` in `(3t_0,5t_0)`, with `E<0` on `(3t_0,t_2)`,
  `E>0` on `(t_2,t_3)` and `E<0` on `(t_3,5t_0)`.
* **Gap `[5t_0,7t_0]`.** Here `sigma t in [5pi/2,7pi/2]`, so
  `cos(sigma t)<=0`; thus (1.2) gives `E_alpha(-t^alpha)<=-n_alpha(t)<0`.
* **Tail `[7t_0,infty)`.** By (C3) and Remark 4.2 the hypotheses of
  Lemma 3.2 hold with `T=7t_0`; hence
  `E_alpha(-t^alpha)<0` for all `t>=7t_0`.

Therefore `t -> E_alpha(-t^alpha)` has exactly three positive zeros
`t_1,t_2,t_3`, all simple, with the sign pattern `+,-,+,-`; the
bijection `t=x^{1/alpha}` transfers this to `E_alpha(-x)`. This proves
part 2 and Theorem 1. `square`

---

## 6. Numerical corroboration (not part of the proof)

`verify.py` additionally checks deterministically at 60 decimal digits:

1. the archived integral representation (1.2)--(1.4) against the
   defining series at sample `alpha in {1.35,1.42,1.44,1.50}` and
   several `t` (max error below `10^{-50}`);
2. the refined lower bound (3.4) at sample `alpha in {4/3,1.40,1.42}`
   and `t=q t_0`, `q in {3,3.5,4,4.5,5}`;
3. the explicit certificate values, e.g.
   `Phi_{5t_0}(71/50)=0.378610296689722...`,
   `Phi_{7t_0}(3/2)=0.37656318...`,
   `Psi(36/25)=1.1172712...`;
4. the zero counts and sign patterns at sample alphas:
   * `alpha in {1.34,1.38,1.40,1.42}`: exactly one positive zero
     (in the first hump), `E<0` on the second and third humps;
   * `alpha in {1.44,1.45,1.48,1.50}`: exactly three positive zeros
     (one in the first hump and two in the second hump), with the
     required sign pattern and negativity in the third hump.

For example, the numerically located scaled zeros `t=x^{1/alpha}` in the
second interval are

$$
\begin{array}{c|ccc}
\alpha & t_1 & t_2 & t_3\\ \hline
1.44 & 1.69274828997 & 6.48046075974 & 7.94591869125\\
1.45 & 1.68367027974 & 6.29810399377 & 8.08458447750\\
1.48 & 1.65931288759 & 5.92214652156 & 8.31027965143\\
1.50 & 1.64522887065 & 5.74370575778 & 8.37646925955
\end{array}
$$

These computations corroborate the theorem; they are not used as a
substitute for the analytic proof. The only computational inputs used
in the proof are the finite interval certificates (C1)--(C3) of
Lemma 4.1, whose code and saved output are included.

---

## 7. Limitations and what is not claimed

* The transition interval `(71/50, 36/25) = (1.42,1.44)` is **not**
  settled here: no zero count is claimed there. (Numerically the
  second-hump pair is absent at `1.42` and present at `1.44`.)
* No monotonicity of the first zero `x_1(alpha)` or of the other zeros
  in `alpha` is claimed.
* No literature-priority claim is made.
* The result concerns the scalar Mittag--Leffler kernel `E_alpha(-x)`;
  nothing is claimed for `E_{alpha,2}` (already settled elsewhere) or
  for complex zeros.
