# Exact zero count of the scalar Mittag--Leffler kernel `E_alpha(-x)` for `1 < alpha <= 4/3`

**Member:** `m1`, swarm `smy53rnyl`, direction `d2` (target P2, scalar
Mittag--Leffler zero structure).
**Files of this directory:** `report.md` (this file, complete proof),
`sources.md` (separated archived/classical/new inputs), `verify.py`
(deterministic checks), `verify_output.txt` (saved output ending in
`ALL CHECKS PASSED`).

**Scope and status.** This note settles one concrete case of the open
point *"Zero count for general `alpha`"* of Part II of
`results/fractional_pde_findings.tex` (swarm `smy3j7b6h`; the same open
point is recalled in `.ultramath/smy4zvbn2/m7/report.md` and in the
accepted report `results/fractional_pde_findings_iii/swarm_smy52eqrp_m7`).
The archived work proves the existence of the first positive zero
`x_c(alpha)` of `E_alpha(-x)` for every `1<alpha<2` and the complete zero
count only at `alpha = 3/2` (exactly three positive zeros).  Here we prove
the complete zero count on the explicit interval `1 < alpha <= 4/3`:
there is **exactly one** positive zero, and it is simple.

No literature-priority claim is made.  All inputs not proved below are
listed in `sources.md`.

---

## 0. Theorem

Let

$$
E_\alpha(z):=\sum_{k=0}^{\infty}\frac{z^k}{\Gamma(\alpha k+1)}
\qquad(\alpha>0)
$$

be the Mittag--Leffler function.

**Theorem 1.** For every `alpha in (1, 4/3]` the function
`x \mapsto E_\alpha(-x)` has exactly one zero `x_c(\alpha)` in `(0,\infty)`.
That zero is simple, and

$$
E_\alpha(-x)>0\quad(0\le x<x_c(\alpha)),\qquad
E_\alpha(-x)<0\quad(x>x_c(\alpha)).
$$

Equivalently, `t \mapsto E_\alpha(-t^\alpha)` (`t\ge 0`) has exactly one
positive zero `t_c(\alpha) = x_c(\alpha)^{1/\alpha}`, and it is simple.

**Sharpness with respect to the archived results.** Theorem 3.4 of Part II
of the archive states that `E_{3/2}(-x)` has exactly three positive zeros.
Thus the number of positive zeros is `1` at `alpha = 4/3` and `3` at
`alpha = 3/2`; the exact-count conclusion of Theorem 1 cannot be extended
to `alpha = 3/2`.  Nothing is claimed about `4/3 < alpha < 3/2`.

---

## 1. Integral representation in the scaled variable

Throughout, `1<alpha<2` and `x>0`.  Put

$$
t:=x^{1/\alpha},\qquad
c:=-\cos\frac{\pi}{\alpha}\in(0,1),\qquad
\sigma:=\sin\frac{\pi}{\alpha}\in(0,1).
\tag{1.1}
$$

We use the archived real integral representation
(Part II, Lemma 3.1 of `results/fractional_pde_findings.tex`; proved there
from the Bromwich inversion formula and also listed as (F1) in
`.ultramath/smy4zvbn2/m7/report.md`): for `1<alpha<2` and `x>0`,

$$
E_\alpha(-x)=
\frac{2}{\alpha}e^{x^{1/\alpha}\cos(\pi/\alpha)}
 \cos\!\left(x^{1/\alpha}\sin(\pi/\alpha)\right)
+\frac{x\sin(\pi\alpha)}{\pi}
\int_0^\infty
\frac{r^{\alpha-1}e^{-r}}
{r^{2\alpha}+2x r^\alpha\cos(\pi\alpha)+x^2}\,dr .
\tag{1.2}
$$

Since `\pi\alpha \in (\pi,2\pi)` we have `\sin(\pi\alpha)<0`.  Insert
`x=t^\alpha`, substitute `r=t\rho` (`dr=t\,d\rho`), and use
`\cos(\pi/\alpha)=-c`, `\sin(\pi/\alpha)=\sigma`; then (1.2) becomes

$$
E_\alpha(-t^\alpha)
 =\frac{2}{\alpha}e^{-ct}\cos(\sigma t)-n_\alpha(t),
\tag{1.3}
$$

where

$$
n_\alpha(t):=
\frac{|\sin(\pi\alpha)|}{\pi}
\int_0^\infty
\frac{\rho^{\alpha-1}e^{-t\rho}}
{\rho^{2\alpha}+2\rho^\alpha\cos(\pi\alpha)+1}\,d\rho>0 .
\tag{1.4}
$$

The substitution `y=\rho^\alpha` (`\rho=y^{1/\alpha}`,
`\rho^{\alpha-1}d\rho=\alpha^{-1}dy`) gives the equivalent form

$$
n_\alpha(t)=
\frac{|\sin(\pi\alpha)|}{\alpha\pi}
\int_0^\infty
\frac{e^{-t\,y^{1/\alpha}}}
{y^2+2y\cos(\pi\alpha)+1}\,dy .
\tag{1.5}
$$

We shall use four elementary properties of `n_\alpha`.

**Lemma 1 (properties of `n_\alpha`).** For every `1<alpha<2`:

1. `n_\alpha(t)>0` and `n_\alpha'(t)<0` for all `t\ge0`;
2. `n_\alpha(0)=(2-\alpha)/\alpha`;
3. the function `t \mapsto -n_\alpha'(t)/n_\alpha(t)` is strictly
   decreasing on `(0,\infty)`;
4. `n_\alpha(t)\to0` as `t\to\infty`.

**Proof.** (1) The integrand in (1.4) is positive for `t\ge0`, and its
`t`-derivative `-\rho` times the positive weight is negative for `t>0`
(and finite by absolute convergence), so dominated convergence gives
`n_\alpha'(t)= -|\sin(\pi\alpha)|/\pi \int \rho^{\alpha}e^{-t\rho}/Q\,d\rho<0`.

(4) follows from dominated convergence or from the upper bound
`Q_\alpha(\rho):=\rho^{2\alpha}+2\rho^\alpha\cos(\pi\alpha)+1\ge\sin^2(\pi\alpha)>0`
(check: writing `u=\rho^\alpha\ge0`, `u^2+2u\cos(\pi\alpha)+1=(u+\cos(\pi\alpha))^2+\sin^2(\pi\alpha)\ge\sin^2(\pi\alpha)`);
then `0<n_\alpha(t)\le |\sin(\pi\alpha)|^{-1}\pi^{-1}\int_0^\infty \rho^{\alpha-1}e^{-t\rho}d\rho\to0`.

(2) At `t=0`, by (1.5),

$$
n_\alpha(0)=
\frac{|\sin(\pi\alpha)|}{\alpha\pi}
\int_0^\infty\frac{dy}{y^2+2y\cos(\pi\alpha)+1}.
$$

Write `\pi\alpha=\pi+\theta`, `\theta\in(0,\pi)`.  Then
`\cos(\pi\alpha)=-\cos\theta`, `|\sin(\pi\alpha)|=\sin\theta`, and
`y^2+2y\cos(\pi\alpha)+1=(y-\cos\theta)^2+\sin^2\theta`.  Hence

$$
\int_0^\infty\frac{dy}{(y-\cos\theta)^2+\sin^2\theta}
=\frac1{\sin\theta}
\left[\arctan\frac{y-\cos\theta}{\sin\theta}\right]_{0}^{\infty}
=\frac1{\sin\theta}\left(\frac{\pi}{2}-\left(\theta-\frac{\pi}{2}\right)\right)
=\frac{\pi-\theta}{\sin\theta}.
$$

Since `\pi-\theta=2\pi-\pi\alpha=\pi(2-\alpha)`, this gives
`n_\alpha(0)=\frac{|\sin(\pi\alpha)|}{\alpha\pi}\frac{\pi(2-\alpha)}{|\sin(\pi\alpha)|}=\frac{2-\alpha}{\alpha}`.

(3) Put `\nu_t(d\rho):=\rho^{\alpha-1}e^{-t\rho}Q_\alpha(\rho)^{-1}d\rho`,
a finite positive measure on `(0,\infty)`.  Then, up to the positive
constant `|\sin(\pi\alpha)|/\pi`,
`n_\alpha(t)=\int e^{-t\rho}\,d\nu_0(\rho)` and
`n_\alpha'(t)=-\int \rho e^{-t\rho}\,d\nu_0(\rho)`.  Differentiating
`-n_\alpha'/n_\alpha` gives
`(n_\alpha n_\alpha''-(n_\alpha')^2)/n_\alpha^2`, where

$$
n_\alpha n_\alpha''-(n_\alpha')^2
=\left(\int e^{-t\rho}\,d\nu_0\right)\left(\int \rho^2e^{-t\rho}\,d\nu_0\right)
 -\left(\int \rho e^{-t\rho}\,d\nu_0\right)^2>0
$$

because `\nu_0` is not a Dirac mass (its support is `(0,\infty)` and its
density is strictly positive).  Thus `(n_\alpha'/n_\alpha)'>0`, i.e.
`-n_\alpha'/n_\alpha` is strictly decreasing.  `\square`

---

## 2. The first positive hump: unique zero

Set

$$
t_0:=t_0(\alpha):=\frac{\pi}{2\sigma},
\qquad\sigma=\sin\frac{\pi}{\alpha}\in(0,1).
\tag{2.1}
$$

Then `\sigma t\in[0,\pi/2)` for `t\in[0,t_0)`, `\cos(\sigma t_0)=0`, and
`\cos(\sigma t)\le0` for `\sigma t\in[\pi/2,3\pi/2]`, in particular for
`t\in[t_0,3t_0]`.

Define, for `t\in[0,t_0)`,

$$
R(t):=\frac{\frac{2}{\alpha}e^{-ct}\cos(\sigma t)}{n_\alpha(t)} .
\tag{2.2}
$$

By (1.3), `E_\alpha(-t^\alpha)=n_\alpha(t)\bigl(R(t)-1\bigr)`.

**Lemma 2.** For every `1<alpha<2`:

1. `R(0)=\dfrac{2}{2-\alpha}>1`;
2. `R(t)\to0` as `t\uparrow t_0`;
3. `R` is strictly increasing and then strictly decreasing (one of the
   two phases being possibly absent); more precisely, `(\log R)'(t)` is
   strictly decreasing on `(0,t_0)` and tends to `-\infty` as
   `t\uparrow t_0`.

Consequently there is a unique `t_1=t_1(\alpha)\in(0,t_0)` with
`R(t_1)=1`, and `R'(t_1)<0`.  Hence `E_\alpha(-t^\alpha)>0` on
`[0,t_1)`, `E_\alpha(-t^\alpha)=0` at `t_1` with nonzero derivative, and
`E_\alpha(-t^\alpha)<0` on `(t_1,t_0]`.

**Proof.** (1) By Lemma 1(2), `R(0)=\frac{2/\alpha}{(2-\alpha)/\alpha}=\frac{2}{2-\alpha}>1`.

(2) `\cos(\sigma t)\to0` and `n_\alpha(t_0)>0` by Lemma 1(1).

(3) For `t\in(0,t_0)`,

$$
(\log R)'(t)=-c-\sigma\tan(\sigma t)+\frac{-n_\alpha'(t)}{n_\alpha(t)} .
\tag{2.3}
$$

The function `-c-\sigma\tan(\sigma t)` is strictly decreasing on
`(0,t_0)` (its derivative is `-\sigma^2\sec^2(\sigma t)<0`) and tends to
`-\infty` as `t\uparrow t_0`; by Lemma 1(3) the function
`-n_\alpha'/n_\alpha` is strictly decreasing on `(0,\infty)`.  Therefore
the right-hand side of (2.3), call it `F(t)`, is strictly decreasing on
`(0,t_0)` and `F(t)\to-\infty` as `t\uparrow t_0`.

Since `R>0`, `R'/R=F`.  Hence if `F(0+)\le0`, then `R` is strictly
decreasing on `(0,t_0)`; if `F(0+)>0`, then `F` has a unique zero
`t_* \in(0,t_0)`, `R` increases on `(0,t_*)` and decreases on `(t_*,t_0)`.
In either case, after a possible initial increasing segment starting at
`R(0)>1`, the function `R` is strictly decreasing to `0` and crosses the
level `1` exactly once.  Let that crossing be `t_1`.  At `t_1`, `R'(t_1)`
cannot vanish: otherwise `F(t_1)=0` and, since `F` is strictly decreasing,
`F>0` on `(0,t_1)`, so `R` would be strictly increasing on `(0,t_1)` and
`R(t_1)>R(0)>1`, a contradiction.  Hence `R'(t_1)<0`.  Because
`E_\alpha(-t^\alpha)=n_\alpha(t)(R(t)-1)` and `n_\alpha(t_1)>0`, the
sign pattern and the nonvanishing derivative at `t_1` follow.  `\square`

---

## 3. Negativity on `[t_0,3t_0]`

For `t\in[t_0,3t_0]` we have `\sigma t\in[\pi/2,3\pi/2]`, hence
`\cos(\sigma t)\le0`.  From (1.3),

$$
E_\alpha(-t^\alpha)=\frac{2}{\alpha}e^{-ct}\cos(\sigma t)-n_\alpha(t)
\le -n_\alpha(t)<0 .
\tag{3.1}
$$

Thus no zero can occur on `[t_0,3t_0]`.

---

## 4. Tail negativity for `t\ge 3t_0` when `1<alpha\le 4/3`

Assume now `1<\alpha\le 4/3`.  Then `\pi\alpha\in(\pi,4\pi/3)\subset(\pi,3\pi/2)`,
so `\cos(\pi\alpha)<0`.  Therefore, for every `y\ge0`,

$$
Q_\alpha(y):=y^2+2y\cos(\pi\alpha)+1\le 1+y^2.
\tag{4.1}
$$

We also use the elementary inequality

$$
\frac1{1+y^2}\ge 1-y^2\qquad(y\ge0),
\tag{4.2}
$$

which is equivalent to `1\ge (1-y^2)(1+y^2)=1-y^4`.  From (1.5), (4.1),
(4.2) and positivity of the integrands,

$$
n_\alpha(t)\ge
\frac{|\sin(\pi\alpha)|}{\alpha\pi}
\int_0^\infty e^{-t y^{1/\alpha}}\bigl(1-y^2\bigr)\,dy .
\tag{4.3}
$$

For `k=0,2`, the substitution `u=t\,y^{1/\alpha}` gives

$$
\int_0^\infty y^k e^{-t y^{1/\alpha}}\,dy
=\alpha\,\Gamma\bigl(\alpha(k+1)\bigr)\,t^{-\alpha(k+1)} ,
\qquad t>0.
\tag{4.4}
$$

Inserting (4.4) for `k=0` and `k=2` into (4.3) yields

$$
n_\alpha(t)\ge
K_\alpha\left(t^{-\alpha}-\frac{\Gamma(3\alpha)}{\Gamma(\alpha)}t^{-3\alpha}\right),
\qquad
K_\alpha:=\frac{|\sin(\pi\alpha)|\Gamma(\alpha)}{\pi}>0 .
\tag{4.5}
$$

Put

$$
t_3:=3t_0=\frac{3\pi}{2\sigma}=\frac{3\pi}{2\sin(\pi/\alpha)},
\qquad
\gamma_\alpha:=\frac{\Gamma(3\alpha)}{\Gamma(\alpha)} ,
\tag{4.6}
$$

so that the right-hand side of (4.5) is
`K_\alpha t^{-\alpha}\bigl(1-\gamma_\alpha t^{-2\alpha}\bigr)`.

**Lemma 3 (the scalar inequality).** For every `\alpha\in(1,4/3]`,

$$
\gamma_\alpha\, t_3^{-2\alpha}<\frac{2}{5}
\tag{4.7}
$$

and

$$
\Phi(\alpha):=
\frac{\displaystyle \frac{2}{\alpha}e^{-c\,t_3}t_3^{\alpha}/K_\alpha}
     {\displaystyle 1-\gamma_\alpha t_3^{-2\alpha}}
<1 ,
\tag{4.8}
$$

where `c=-\cos(\pi/\alpha)`, `t_3=3\pi/(2\sin(\pi/\alpha))` and
`K_\alpha=|\sin(\pi\alpha)|\Gamma(\alpha)/\pi` are as above.

**Proof of Lemma 3.**

*(4.7).* Put `\beta:=\pi(1-1/\alpha)`.  Since `1<\alpha\le4/3` we have
`\beta\in(0,\pi/4]`, hence `\sigma=\sin(\pi/\alpha)=\sin\beta\le1` and
`t_3\ge 3\pi/2`.  Also `3\alpha\in(3,4]`, so
`\Gamma(3\alpha)\le\Gamma(4)=6` (as `\Gamma` is strictly increasing on
`[2,\infty)`).  Moreover, for `\alpha\in(1,4/3]`,

$$
\Gamma(\alpha)=\int_0^\infty s^{\alpha-1}e^{-s}\,ds
\ge \int_0^1 s^{1/3}(1-s)\,ds+\int_1^\infty e^{-s}\,ds
=\frac{9}{28}+\frac1e>0.689 .
$$

Therefore
`\gamma_\alpha\le 6/(0.689)<8.71`, while
`t_3^{-2\alpha}\le t_3^{-2}\le(3\pi/2)^{-2}<0.04504`; hence
`\gamma_\alpha t_3^{-2\alpha}<0.393<2/5`.  In particular,
`1-\gamma_\alpha t_3^{-2\alpha}>3/5>0`.

*(4.8), analytic part: `1<\alpha\le1.001`.*  Write `\delta=\alpha-1\in(0,10^{-3}]`.
Then `\beta=\pi\delta/(1+\delta)\le\pi\delta` and
`\sigma=\sin\beta\le\beta\le\pi\delta`, so

$$
t_3=\frac{3\pi}{2\sigma}\ge\frac{3}{2\delta}.
\tag{4.9}
$$

Also `c=\cos\beta\ge1-\beta^2/2\ge1-(\pi\delta)^2/2`.  Since
`\delta\le10^{-3}` and `\pi\delta\le0.00315`, this gives
`c\ge0.99999`, hence

$$
c\,t_3\ge \frac{1.4999}{\delta}.
\tag{4.10}
$$

On the other hand, by the Jordan inequality
`\sin x\ge 2x/\pi` (`0\le x\le\pi/2`),

$$
\sin\beta\ge\frac{2\beta}{\pi}=\frac{2\delta}{1+\delta}
\ge\frac{2\delta}{1.001},
\quad\text{so}\quad
t_3=\frac{3\pi}{2\sin\beta}\le\frac{3\pi\cdot1.001}{4\delta}
<\frac{2.359}{\delta}.
\tag{4.11}
$$

Furthermore, using `\log u\le u`,

$$
t_3^{\alpha}=t_3^{1+\delta}
\le t_3\exp(\delta\log t_3)
\le \frac{2.359}{\delta}\exp(\delta t_3)
\le\frac{2.359}{\delta}e^{2.359}
<\frac{25.0}{\delta}
$$

(we used `\delta t_3\le 2.359` from (4.11)).  Next,
`|\sin(\pi\alpha)|=\sin(\pi\delta)\ge2\delta` (Jordan inequality), and
`\Gamma(1+\delta)=\int_0^\infty s^\delta e^{-s}\,ds
\ge\int_0^1 s^\delta e^{-s}\,ds+\int_1^\infty e^{-s}\,ds
\ge e^{-1}/(1+\delta)+e^{-1}>1/2`.  Therefore

$$
K_\alpha=\frac{\sin(\pi\delta)\Gamma(1+\delta)}{\pi}\ge\frac{\delta}{\pi}.
\tag{4.12}
$$

Combining (4.10)--(4.12) and `2/\alpha\le2`,

$$
\frac{2}{\alpha}e^{-c\,t_3}t_3^\alpha/K_\alpha
\le 2\cdot e^{-1.4999/\delta}\cdot\frac{25.0}{\delta}\cdot\frac{\pi}{\delta}
=\frac{50\pi}{\delta^2}e^{-1.4999/\delta}
\le 1.6\cdot10^{8}\,e^{-1499.9}<10^{-600},
$$

because `\delta^{-2}\le10^6` and `1.4999/\delta\ge1499.9`.  Since
`1-\gamma_\alpha t_3^{-2\alpha}>3/5`, (4.8) holds in this range.

*(4.8), interval part: `1.001\le\alpha\le4/3`.*  The expression
`\Phi(\alpha)` is smooth on this compact interval.  It is enclosed for
all `\alpha` by directed interval arithmetic (`mpmath.iv`, 40 decimal
digits) on `2000` equal subintervals of `[1.001,4/3]` (each slightly
widened by `10^{-12}` to cover endpoint conversion); the largest upper
endpoint obtained is

$$
\max\overline{\Phi}=0.717751686\ldots<1 .
$$

The code and the full output are in `verify.py` and `verify_output.txt`
(Check 5).  Together with the analytic part, this proves (4.8) on
`(1,4/3]`.  `\square`

**Lemma 4 (tail negativity).** For `\alpha\in(1,4/3]` and every
`t\ge t_3=3t_0`,

$$
E_\alpha(-t^\alpha)<0 .
\tag{4.13}
$$

**Proof.** Let `A(t):=\frac{2}{\alpha}e^{-ct}` and let
`L(t):=K_\alpha t^{-\alpha}\bigl(1-\gamma_\alpha t^{-2\alpha}\bigr)` be the
right-hand side of (4.5), so `n_\alpha(t)\ge L(t)`.  Define

$$
h(t):=\frac{A(t)}{K_\alpha t^{-\alpha}}
=\frac{2}{\alpha K_\alpha}e^{-ct}t^\alpha .
$$

Then `h'(t)/h(t)=-c+\alpha/t`.  We claim that `t_3\ge\alpha/c`.  Indeed,
writing again `\beta=\pi(1-1/\alpha)\in(0,\pi/4]` and using
`\cot\beta\ge1`,

$$
c\,t_3=c\,\frac{3\pi}{2\sin\beta}
=\frac{3\pi}{2}\cot\beta\ge\frac{3\pi}{2}>\frac43\ge\alpha .
\tag{4.14}
$$

Hence `h` is strictly decreasing on `[t_3,\infty)`.  The function
`1-\gamma_\alpha t^{-2\alpha}` is strictly increasing in `t`.  By (4.8),
`h(t_3)\le 1-\gamma_\alpha t_3^{-2\alpha}`; consequently, for every
`t\ge t_3`,

$$
h(t)\le h(t_3)\le 1-\gamma_\alpha t_3^{-2\alpha}
<1-\gamma_\alpha t^{-2\alpha}.
$$

Multiplying by `K_\alpha t^{-\alpha}` gives

$$
A(t)=\frac{2}{\alpha}e^{-ct}\le L(t)\le n_\alpha(t) .
$$

(Strict inequality holds because `h(t_3)<1-\gamma_\alpha t_3^{-2\alpha}`;
the interval certificate in Lemma 3 gives `\Phi(\alpha)\le0.718<1`.)
Finally, by (1.3) and `\cos(\sigma t)\le1`,

$$
E_\alpha(-t^\alpha)=\frac{2}{\alpha}e^{-ct}\cos(\sigma t)-n_\alpha(t)
\le A(t)-n_\alpha(t)\le0,
$$

and the inequality is strict since `t\mapsto h(t)/(1-\gamma_\alpha t^{-2\alpha})`
is strictly decreasing as soon as `h` decreases and `1-\gamma_\alpha t^{-2\alpha}`
increases.  This proves (4.13).  `\square`

---

## 5. Proof of Theorem 1

Fix `\alpha\in(1,4/3]`.

* On `[0,t_1)` we have `E_\alpha(-t^\alpha)>0` by Lemma 2.
* At `t_1` there is a simple zero by Lemma 2.
* On `(t_1,t_0]` we have `E_\alpha(-t^\alpha)<0` by Lemma 2.
* On `[t_0,3t_0]` we have `E_\alpha(-t^\alpha)<0` by (3.1).
* On `[3t_0,\infty)` we have `E_\alpha(-t^\alpha)<0` by Lemma 4.

Thus `t\mapsto E_\alpha(-t^\alpha)` has exactly one zero `t_1` in
`(0,\infty)`, and it is simple.  Since `x\mapsto x^{1/\alpha}` is a
strictly increasing bijection of `(0,\infty)` onto itself, the function
`x\mapsto E_\alpha(-x)` has exactly one zero
`x_c(\alpha)=t_1^\alpha`, and the sign pattern follows:
`E_\alpha(-x)>0` for `0\le x<x_c(\alpha)` and
`E_\alpha(-x)<0` for `x>x_c(\alpha)`.  Simplicity in `x` follows from
simplicity in `t` and the chain rule.  This proves Theorem 1.  `\square`

**Remark (comparison with `\alpha=3/2`).** At `\alpha=3/2`, the archived
Theorem 3.4 gives three positive zeros in the intervals
`[2.10,2.12]`, `[13.76,13.78]`, `[24.24,24.26]`.  In the scaled variable
`t=x^{2/3}` these lie at `t\approx1.645,5.74,8.37`; the first belongs to
the first positive hump `(0,t_0)` (`t_0=\pi/\sqrt3\approx1.814`) and the
other two to the second hump `(3t_0,5t_0)`, consistent with the mechanism
above (the second hump is empty for `\alpha\le4/3` because `t\ge3t_0` is
already in the negative tail, while at `\alpha=3/2` it is not).

---

## 6. Numerical corroboration (not used in the proof)

`verify.py` additionally checks deterministically, at 60 decimal digits:

1. the representation (1.3)--(1.5) against the defining series;
2. the identity `n_\alpha(0)=(2-\alpha)/\alpha`;
3. `R(0)=2/(2-\alpha)`;
4. for a grid of `\alpha\in\{1.01,1.1,1.2,1.25,4/3\}` the unique sign
   change of `x\mapsto E_\alpha(-x)` on a dense grid, with the located
   zero satisfying `x_c(\alpha)<t_0(\alpha)^\alpha` (e.g.
   `x_c(1.01)=5.9539...`, `x_c(1.1)=3.2049...`,
   `x_c(1.2)=2.5676...`, `x_c(1.25)=2.4052...`,
   `x_c(4/3)=2.2379...`, the first agreeing with the archived
   `x_c(1.01)\approx5.95`);
5. the interval certificate `\overline{\Phi}<0.718` on `[1.001,4/3]`
   (40-digit directed interval arithmetic, `2000` boxes);
6. the tail lower bound (4.5) and positivity of
   `1-\gamma_\alpha t^{-2\alpha}` at sample points `t\ge3t_0`.

These checks corroborate the proof; none of them replaces an analytic
step.  The interval certificate in item 5 is used in the proof only for
the scalar inequality (4.8) on the compact interval `[1.001,4/3]`; the
range `(1,1.001]` is handled analytically in Lemma 3.
