# Global positivity of $E_{\alpha,2}(-x)$ for $1<\alpha\le 3/2$, and the exact zero count of $E_{3/2,2}(-x)$

**Member:** m7 (swarm `smy4zvbn2`, direction d3; Target N2, time-fractional diffusion-wave).
**Files:** `report.md` (this file), `verify.py`, `verify_output.txt`, `sources.md`.

---

## 1. Result

Write $E_{\alpha,\beta}(z)=\sum_{k=0}^\infty z^k/\Gamma(\alpha k+\beta)$ for the Mittag--Leffler function.

**Theorem 1 (positivity on a subrange below the dip).**
For every $\alpha\in(1,\tfrac32]$ and every $x>0$,
\[
  E_{\alpha,2}(-x)>0 .
\]
In particular, at $\alpha=\tfrac32$: $E_{3/2,2}(-x)>0$ for all $x>0$, so the exact number of
positive zeros of $E_{3/2,2}(-x)$ is **zero**. Equivalently, $E_{3/2,2}$ has no real zero on
$[0,\infty)$ ($E_{3/2,2}(0)=1$).

**Theorem 2 (certified failure at $\alpha=8/5$; sharpness of the range).**
For $\alpha=\tfrac85$ one has the rigorous enclosure
\[
  E_{8/5,2}(-14)\in[-2.998\times10^{-4},\,-2.992\times10^{-4}],
\]
in particular $E_{8/5,2}(-14)<0$. Since $E_{8/5,2}(0)=1>0$ and
$E_{8/5,2}(-x)\sim 1/(x\Gamma(2-\alpha))>0$ as $x\to\infty$ (fact (F4) below), the function
$x\mapsto E_{8/5,2}(-x)$ has at least two positive zeros (numerically at
$x\approx 13.4204739884$ and $x\approx 14.645442535$). Consequently, with
\[
  \alpha_+ := \inf\{\alpha\in(1,2): \exists\, x>0,\ E_{\alpha,2}(-x)\le 0\},
\]
one has
\[
  \frac32 \le \alpha_+ \le \frac85 .
\]

**Remark 1 (positioning).** The question of analytic positivity of $E_{\alpha,2}(-x)$
below the numerically located dip is listed as an open edge in the findings volume
(`results/fractional_pde_findings_humanized.tex`, Section "Provenance, verification and open
edges"; Part II of `results/fractional_pde_findings.tex`). Theorems 1--2 answer it below the
dip in a self-contained, elementary way. In the literature, Popov--Sedletskii (2011,
Thm. 6.1.5; see also Popov 2006) prove that there exists $\tilde\alpha\in(1.55,1.636)$ such
that $E_{\alpha,2}$ has a real zero if and only if $\alpha\ge\tilde\alpha$, and
Diethelm--Usman (2026, arXiv:2612.17506, Theorems 6--7 and Conjecture 8) sharpen this to
$1.59911520630<\tilde\alpha<1.59911520635$ conjecturally (proved: $\tilde\alpha<1.59911520635$).
Our proof is independent of those complex-analytic results; it stops at $\alpha=3/2$
because the key mean inequality of Lemma 3 fails for $\alpha>3/2$. Theorem 2 gives a
self-contained certified counterexample at $\alpha=8/5$ reproducing a weaker upper bound.

**Remark 2 (what is new here).** All steps are proved from scratch below except the
explicitly imported classical facts (F1)--(F8) of Section 2. The method (Laplace/contour
representation integrated once, a mean inequality for an explicit probability measure, a
strict Jensen step, and an incomplete-gamma lower bound) is elementary and does not use
the zero-distribution theory of Mittag--Leffler functions.

---

## 2. Notation and imported facts

We use the following facts; each is either classical (with a reference in `sources.md`) or
an archived, already verified statement from swarm `smy3j7b6h` member m3
(`.ultramath/smy3j7b6h/m3/report.md`, Part II of the findings volume). Nothing else is
assumed.

* **(F1) Real integral representation** (archived: m3 report Lemma 3.1, itself classical;
  proved there by Bromwich inversion with a branch cut). For $1<\alpha<2$ and $x>0$,
  \[
    E_\alpha(-x)=\frac{2}{\alpha}e^{x^{1/\alpha}\cos(\pi/\alpha)}
      \cos\!\big(x^{1/\alpha}\sin(\pi/\alpha)\big)
      +\frac{x\sin(\pi\alpha)}{\pi}\int_0^\infty
      \frac{r^{\alpha-1}e^{-r}}{r^{2\alpha}+2xr^\alpha\cos(\pi\alpha)+x^2}\,dr .
  \]
* **(F2) Integrated Mittag--Leffler identity** (archived: m3 report Lemma 2.1(4)). For
  $\alpha>0$, $\lambda>0$, $t\ge0$,
  \[
    t\,E_{\alpha,2}(-\lambda t^\alpha)=\int_0^t E_\alpha(-\lambda s^\alpha)\,ds .
  \]
  (Proof: integrate the locally uniformly convergent power series term by term, using
  $\Gamma(\alpha k+2)=(\alpha k+1)\Gamma(\alpha k+1)$.)
* **(F3) Laplace transform** (classical; used in the proof of (F1)):
  $\mathcal L[E_\alpha(-t^\alpha)](z)=z^{\alpha-1}/(z^\alpha+1)$ for $\mathrm{Re}\,z>0$.
  Consequently, for $1<\alpha<2$, $\int_0^\infty E_\alpha(-s^\alpha)\,ds=0$ (integrability
  follows from (F4) and domination at $z\downarrow0$).
* **(F4) Large-argument asymptotics** (archived: m3 report Lemma 3.2 and Proposition 4.2,
  eq. (4.7)). For $1<\alpha<2$ and $x\to+\infty$:
  $E_\alpha(-x)=\frac{1}{x\Gamma(1-\alpha)}+O(x^{-2})$, and
  $tE_{\alpha,2}(-t^\alpha)=\frac{t^{1-\alpha}}{\Gamma(2-\alpha)}+O(t^{1-2\alpha})$;
  hence $E_{\alpha,2}(-x)\sim \frac{1}{x\Gamma(2-\alpha)}>0$.
* **(F5) Reflection formula:** $\Gamma(z)\Gamma(1-z)=\pi/\sin(\pi z)$.
* **(F6) Standard beta-type integral.** For $0<\mu<2$ and $\beta\in(0,\pi)$,
  \[
    \int_0^\infty \frac{y^{\mu-1}}{1+2y\cos\beta+y^2}\,dy
      =\frac{\pi}{\sin(\pi\mu)}\,\frac{\sin\!\big(\beta(1-\mu)\big)}{\sin\beta},
  \]
  with the limiting value $\beta/\sin\beta$ at $\mu=1$. (Classical; it follows from
  $\int_{-\infty}^\infty \frac{e^{i\xi u}}{\cosh u+\cos\beta}\,du
   =\frac{2\pi}{\sin\beta}\frac{\sinh(\xi\beta)}{\sinh(\pi\xi)}$ for $|\mathrm{Im}\,\xi|<1$
  by the substitution $y=e^u$; both are rechecked numerically in `verify.py`.)
* **(F7) Gamma monotonicity and values.** $\Gamma$ is strictly increasing on $[2,\infty)$
  and strictly decreasing on $(0,1.4616\ldots]$ (hence on $(0,1]$), with
  $\Gamma(s+1)=s\Gamma(s)$ and
  \[
    \Gamma(1/2)=\sqrt\pi,\quad \Gamma(0.6)<1.49,\quad \Gamma(0.7)<1.30,\quad
    \Gamma(5/2)=\tfrac{3\sqrt\pi}{4},\quad \Gamma(2.9)<1.83,\quad
    \Gamma(3.2)<2.43,\quad \Gamma(7/2)=\tfrac{15\sqrt\pi}{8}<3.33 .
  \]
* **(F8) Elementary.** $e^{-u}\ge 1-u$ for $u\ge0$; Jensen's inequality for the strictly
  convex exponential: $\int e^{-t\rho}\,d\mu\ge e^{-t\int\rho\,d\mu}$, with equality for
  $t>0$ if and only if $\mu$ is a Dirac mass.

All scalar inequalities quoted with decimal numbers below are certified by outward-rounded
interval arithmetic in `verify.py`.

---

## 3. The representation of $V_\alpha(t):=\int_0^t E_\alpha(-s^\alpha)\,ds$

For $1<\alpha<2$ put
\[
  \theta=\frac{\pi}{\alpha},\qquad
  c=-\cos\theta\in(0,1),\qquad \sigma=\sin\theta\in(0,1),\qquad
  \delta=\theta-\frac{\pi}{2},
\]
so that $c^2+\sigma^2=1$ and
\[
  \sin\delta=-\cos\theta=c,\qquad \cos\delta=\sin\theta=\sigma .
\tag{3.1}
\]
Also put
\[
  Q_\alpha(\rho):=\rho^{2\alpha}+2\rho^\alpha\cos(\pi\alpha)+1>0\qquad(\rho\ge0),
  \qquad
  J_\alpha(t):=\frac{|\sin(\pi\alpha)|}{\pi}\int_0^\infty
     e^{-t\rho}\frac{\rho^{\alpha-2}}{Q_\alpha(\rho)}\,d\rho\quad(t\ge0).
\tag{3.2}
\]
Note that $J_\alpha(t)>0$ for all $t\ge0$ and that $J_\alpha$ is continuous and strictly
decreasing on $[0,\infty)$.

### Lemma 1 (exact representation)
For $1<\alpha<2$ and $t>0$,
\[
  \boxed{\;
  V_\alpha(t):=\int_0^t E_\alpha(-s^\alpha)\,ds
  =\frac{2}{\alpha}e^{-ct}\sin(\sigma t-\delta)+J_\alpha(t),
  \;}
\tag{3.3}
\]
and
\[
  J_\alpha(0)=\frac{2c}{\alpha} .
\tag{3.4}
\]
Moreover $t\,E_{\alpha,2}(-t^\alpha)=V_\alpha(t)$.

**Proof.** Put $x=t^\alpha$ in (F1). Since $1<\alpha<2$ we have $\sin(\pi\alpha)<0$,
$\cos\theta=-c$ and $\sin\theta=\sigma$, so
\[
  E_\alpha(-t^\alpha)=\frac{2}{\alpha}e^{-ct}\cos(\sigma t)
   -\frac{|\sin(\pi\alpha)|}{\pi}\int_0^\infty
     \frac{\rho^{\alpha-1}e^{-t\rho}}{Q_\alpha(\rho)}\,d\rho .
\tag{3.5}
\]
Indeed, in (F1) insert $x=t^\alpha$ and substitute $r=t\rho$: the factor $x r^{\alpha-1}dr$
becomes $t^\alpha\cdot(t\rho)^{\alpha-1}t\,d\rho=t^{2\alpha}\rho^{\alpha-1}d\rho$, and the
denominator becomes $t^{2\alpha}Q_\alpha(\rho)$.

Integrating (3.5) over $s\in[0,t]$: first,
\[
  \int_0^t e^{-cs}\cos(\sigma s)\,ds
  =\frac{e^{-ct}\big(-c\cos(\sigma t)+\sigma\sin(\sigma t)\big)+c}{c^2+\sigma^2}
  =e^{-ct}\big(-c\cos(\sigma t)+\sigma\sin(\sigma t)\big)+c
\]
because $c^2+\sigma^2=1$; second, by Fubini (all integrands are absolutely integrable),
\[
  \int_0^t\!\!\int_0^\infty e^{-s\rho}\frac{\rho^{\alpha-1}}{Q_\alpha(\rho)}\,d\rho\,ds
  =\int_0^\infty(1-e^{-t\rho})\frac{\rho^{\alpha-2}}{Q_\alpha(\rho)}\,d\rho .
\]
Hence
\[
  V_\alpha(t)=\frac{2}{\alpha}e^{-ct}\big(-c\cos(\sigma t)+\sigma\sin(\sigma t)\big)
    +J_\alpha(t)+\Big[\frac{2c}{\alpha}-J_\alpha(0)\Big].
\tag{3.6}
\]
Now $-c\cos(\sigma t)+\sigma\sin(\sigma t)=\sin(\sigma t-\delta)$ by (3.1), so (3.3) will
follow once we show $\frac{2c}{\alpha}-J_\alpha(0)=0$.

By (F3) and (F4), $s\mapsto E_\alpha(-s^\alpha)$ is continuous, $O(s^{-\alpha})$ at
infinity with $\alpha>1$, and has Laplace transform $z^{\alpha-1}/(z^\alpha+1)\to0$ as
$z\downarrow0$. Dominated convergence gives
$\int_0^\infty E_\alpha(-s^\alpha)\,ds=0$. Therefore, letting $t\to\infty$ in (3.6):
$e^{-ct}\to0$, and $J_\alpha(t)\to0$ by dominated convergence (the density
$\rho^{\alpha-2}/Q_\alpha(\rho)$ is integrable at $0$ since $\alpha-2>-1$, and behaves like
$\rho^{-\alpha-2}$ at infinity). Thus $0=\lim_{t\to\infty}V_\alpha(t)
=\frac{2c}{\alpha}-J_\alpha(0)$, which is (3.4). Finally $tE_{\alpha,2}(-t^\alpha)=V_\alpha(t)$
is (F2) with $\lambda=1$. $\square$

---

## 4. A probability measure and its mean

### Lemma 2 (mean of $\mu_\alpha$)
For $1<\alpha<2$ define, on $(0,\infty)$,
\[
  d\mu_\alpha(\rho):=\frac{\pi}{|\sin(\pi\alpha)|\,J_\alpha(0)}\,
      \frac{\rho^{\alpha-2}}{Q_\alpha(\rho)}\,d\rho .
\tag{4.1}
\]
Then $\mu_\alpha$ is a probability measure with strictly positive density,
\[
  \frac{J_\alpha(t)}{J_\alpha(0)}=\int_0^\infty e^{-t\rho}\,d\mu_\alpha(\rho)
  \qquad(t\ge0),
\tag{4.2}
\]
and its mean is
\[
  m_\alpha:=\int_0^\infty\rho\,d\mu_\alpha(\rho)=\frac{2-\alpha}{2c}.
\tag{4.3}
\]

**Proof.** Equation (4.2) is just the definition (4.1) combined with (3.2) and (3.4); the
density is positive on $(0,\infty)$ because $Q_\alpha>0$ and $\alpha-2>-1$ at $0$, and
integrable at infinity because $\rho^{\alpha-2}/Q_\alpha(\rho)\sim\rho^{-\alpha-2}$.

For (4.3), using (4.1) and (3.4),
\[
  m_\alpha=\frac{\int_0^\infty\rho^{\alpha-1}/Q_\alpha(\rho)\,d\rho}
                 {\int_0^\infty\rho^{\alpha-2}/Q_\alpha(\rho)\,d\rho}.
\]
Substitute $y=\rho^\alpha$, i.e. $\rho=y^{1/\alpha}$, $d\rho=\frac1\alpha y^{1/\alpha-1}dy$:
\[
  \int_0^\infty\frac{\rho^{s-1}}{Q_\alpha(\rho)}\,d\rho
  =\frac1\alpha\int_0^\infty\frac{y^{s/\alpha-1}}{y^2+2y\cos(\pi\alpha)+1}\,dy
  =:\frac1\alpha I\!\left(\frac{s}{\alpha}\right),
\tag{4.4}
\]
where we wrote $\beta_0:=\pi(2-\alpha)\in(0,\pi)$; then
$\cos\beta_0=\cos(2\pi-\pi\alpha)=\cos(\pi\alpha)$ and
$\sin\beta_0=\sin(2\pi-\pi\alpha)=-\sin(\pi\alpha)=|\sin(\pi\alpha)|$.
By (F6), for $0<\mu<2$,
\[
  I(\mu)=\frac{\pi}{\sin(\pi\mu)}\,\frac{\sin\!\big(\beta_0(1-\mu)\big)}{\sin\beta_0}.
\tag{4.5}
\]
* For $s=\alpha$, $\mu=1$: (F6) in the limit $\mu\to1$ gives $I(1)=\beta_0/\sin\beta_0$.
* For $s=\alpha-1$, $\mu=1-\frac1\alpha\in(0,1)$: using
  $\sin(\pi\mu)=\sin(\pi/\alpha)=\sigma$,
  \[
    I\!\left(1-\frac1\alpha\right)
    =\frac{\pi}{\sigma}\,\frac{\sin(\beta_0/\alpha)}{\sin\beta_0}.
  \]
Consequently
\[
  m_\alpha=\frac{\beta_0/\sin\beta_0}{\frac{\pi}{\sigma}\sin(\beta_0/\alpha)/\sin\beta_0}
  =\frac{\beta_0\,\sigma}{\pi\,\sin(\beta_0/\alpha)} .
\]
Now $\beta_0/\alpha=\frac{\pi(2-\alpha)}{\alpha}=\frac{2\pi}{\alpha}-\pi$, so
$\sin(\beta_0/\alpha)=-\sin(2\pi/\alpha)=-2\sin(\pi/\alpha)\cos(\pi/\alpha)=2\sigma c$.
As $\beta_0=\pi(2-\alpha)$ this gives
$m_\alpha=\frac{\pi(2-\alpha)\sigma}{\pi\cdot2\sigma c}=\frac{2-\alpha}{2c}$. $\square$

---

## 5. The mean inequality for $\alpha\le 3/2$

### Lemma 3
For $\alpha\in(1,\frac32]$,
\[
  m_\alpha=\frac{2-\alpha}{2c}\le c=-\cos\frac{\pi}{\alpha},
\tag{5.1}
\]
with equality if and only if $\alpha=\frac32$. For $\alpha\in(\frac32,2)$ the inequality is
reversed near $\frac32$ (e.g. at $\alpha=1.6$ one has $m_\alpha>c$).

**Proof.** Inequality (5.1) is equivalent to
\[
  \phi(\alpha):=2\cos^2\!\Big(\frac{\pi}{\alpha}\Big)-(2-\alpha)\ge0,
  \qquad \alpha\in(1,\tfrac32].
\tag{5.2}
\]
We have $\phi(1+)=2\cos^2\pi-1=1$ and $\phi(3/2)=2\cos^2(2\pi/3)-\frac12=\frac12-\frac12=0$.
To locate the monotonicity, differentiate:
\[
  \phi'(\alpha)=\frac{2\pi}{\alpha^2}\sin\!\Big(\frac{2\pi}{\alpha}\Big)+1 .
\]
Set $u=2\pi/\alpha\in[\frac{4\pi}{3},2\pi)$, so that
$\phi'(\alpha)=g(u):=1+\frac{u^2}{2\pi}\sin u$.
* On $(\frac{4\pi}{3},\frac{3\pi}{2})$: $\sin u<0,\cos u<0$, so
  $g'(u)=\frac{u}{\pi}\sin u+\frac{u^2}{2\pi}\cos u<0$; since
  $g(\frac{4\pi}{3})=1-\frac{8\pi\sqrt3}{9}<0$, we get $g<0$ there.
* On $[\frac{3\pi}{2},2\pi)$: $g''(u)=\sin u\big(\frac1\pi-\frac{u^2}{2\pi}\big)
   +\frac{2u}{\pi}\cos u>0$, because $\sin u<0$, $\cos u>0$ and
  $\frac1\pi-\frac{u^2}{2\pi}<0$. So $g'$ is strictly increasing, with
  $g'(\frac{3\pi}{2})=-\frac32<0<g'(2\pi)=2\pi$. Hence $g$ has a single critical point
  (a minimum) on $[\frac{3\pi}{2},2\pi)$, and since
  $g(\frac{3\pi}{2})=1-\frac{9\pi}{8}<0<g(2\pi)=1$, $g$ has exactly one zero $u_*$ in
  $(\frac{3\pi}{2},2\pi)$. Thus $g<0$ on $(\frac{4\pi}{3},u_*)$ and $g>0$ on $(u_*,2\pi)$.

Because $u=2\pi/\alpha$ decreases as $\alpha$ increases, $\phi$ increases on
$(1,\alpha_*)$ and decreases on $(\alpha_*,3/2]$ for $\alpha_*=2\pi/u_*\in(1,3/2)$.
Therefore $\min_{[1,3/2]}\phi=\min\{\phi(1+),\phi(3/2)\}=\min\{1,0\}=0$, proving (5.2).
Since $\phi>0$ on $(1,3/2)$ (as $\phi(1+)=1$ and $\phi$ is strictly decreasing to $0$ near
$3/2$), equality holds only at $\alpha=3/2$. $\square$

---

## 6. Positivity of $V_\alpha(t)$ for $1<\alpha\le 3/2$

Fix $\alpha\in(1,\frac32]$ and let $\theta,c,\sigma,\delta$ be as in Section 3. Then
\[
  \theta=\frac{\pi}{\alpha}\in\Big[\frac{2\pi}{3},\pi\Big),\quad
  c=-\cos\theta\in\Big[\frac12,1\Big),\quad
  \sigma=\sin\theta\in\Big(0,\frac{\sqrt3}{2}\Big],\quad
  \delta=\theta-\frac{\pi}{2}\in\Big[\frac{\pi}{6},\frac{\pi}{2}\Big),
\tag{6.1}
\]
and, by (3.1), $c=\sin\delta$, $\sigma=\cos\delta$. Define
\[
  t_1:=\frac{\delta}{\sigma},\qquad T_\alpha:=\frac{\pi+\delta}{\sigma}.
\tag{6.2}
\]
Since $\delta\in[\pi/6,\pi/2)$, $\tan\delta$ and $\pi+\delta$ are increasing and positive,
the function $\delta\mapsto T_\alpha=(\pi+\delta)/\cos\delta$ is increasing on
$[\pi/6,\pi/2)$ (its derivative is $(\cos\delta+(\pi+\delta)\sin\delta)/\cos^2\delta>0$).
Because $\delta$ decreases with $\alpha$,
\[
  T_\alpha\ge T_{3/2}=\frac{7\pi}{3\sqrt3}=:t_0=4.2321985165\ldots
  \qquad\text{for all }\alpha\in(1,\tfrac32].
\tag{6.3}
\]
Also
\[
  cT_\alpha=(\pi+\delta)\tan\delta\ge\frac{7\pi}{6\sqrt3}=2.116\ldots>2.1 .
\tag{6.4}
\]

### Proposition 4
For every $\alpha\in(1,\frac32]$ and every $t>0$, $V_\alpha(t)>0$.

**Proof.** By Lemma 1,
\[
  V_\alpha(t)=\frac{2}{\alpha}e^{-ct}\sin(\sigma t-\delta)+J_\alpha(t),
  \qquad J_\alpha(t)>0 .
\tag{6.5}
\]
We distinguish three ranges of $t$.

#### Case 1: $0<t\le t_1=\delta/\sigma$.
Then $\sigma t-\delta\in[-\delta,0]$, so
\[
  |\sin(\sigma t-\delta)|=\sin(\delta-\sigma t)\le\sin\delta=c .
\tag{6.6}
\]
By (4.2), Lemma 2 and Lemma 3, and by the strict Jensen inequality (the probability
measure $\mu_\alpha$ has a positive density and is therefore not a Dirac mass),
\[
  J_\alpha(t)=J_\alpha(0)\int_0^\infty e^{-t\rho}\,d\mu_\alpha(\rho)
  >J_\alpha(0)\,e^{-t m_\alpha}
  \ge J_\alpha(0)\,e^{-tc}
  =\frac{2c}{\alpha}e^{-tc},
\tag{6.7}
\]
where (3.4) was used in the last equality. Combining (6.6), (6.7) with (6.5),
\[
  V_\alpha(t)\ge J_\alpha(t)-\frac{2}{\alpha}e^{-ct}|\sin(\sigma t-\delta)|
  >\frac{2c}{\alpha}e^{-tc}-\frac{2c}{\alpha}e^{-tc}=0 .
\]
(For $t>0$ the last inequality is strict because $|\sin(\sigma t-\delta)|<c$.)

#### Case 2: $t_1\le t\le T_\alpha$.
Then $\sigma t-\delta\in[0,\pi]$, hence $\sin(\sigma t-\delta)\ge0$ and, by (6.5),
$V_\alpha(t)\ge J_\alpha(t)>0$.

#### Case 3: $t\ge T_\alpha$.
**Step 3a (elementary denominator bound).** For $0<\rho\le1$ put
$E(\rho):=2\rho^\alpha\cos(\pi\alpha)+\rho^{2\alpha}$, so $Q_\alpha(\rho)=1+E(\rho)$. Since
$\alpha\in(1,3/2]$ we have $\cos(\pi\alpha)\le0$, and
\[
  E(\rho)\ge-2\rho^\alpha+\rho^{2\alpha}=-1+(1-\rho^\alpha)^2>-1,
  \qquad E(\rho)\le1 .
\]
Hence, using $\frac1{1+E}\ge1-E$ for $E\in(-1,1]$,
\[
  \frac1{Q_\alpha(\rho)}\ge1-E(\rho)
   =1+2|\cos(\pi\alpha)|\rho^\alpha-\rho^{2\alpha}
   \ge1-\rho^{2\alpha},
  \qquad 0<\rho\le1.
\tag{6.8}
\]

**Step 3b (incomplete-gamma lower bound).** Inserting (6.8) into (3.2) and dropping the
nonnegative contribution of $\rho>1$,
\[
  J_\alpha(t)\ge\frac{|\sin(\pi\alpha)|}{\pi}
   \Big[\int_0^1e^{-t\rho}\rho^{\alpha-2}\,d\rho
        -\int_0^1e^{-t\rho}\rho^{3\alpha-2}\,d\rho\Big].
\]
With the substitution $u=t\rho$ in the first integral and $\int_0^1\le\int_0^\infty$ in the
second,
\[
  J_\alpha(t)\ge\frac{|\sin(\pi\alpha)|}{\pi}
   \Big[t^{1-\alpha}\gamma(\alpha-1,t)-\Gamma(3\alpha-1)t^{1-3\alpha}\Big],
\tag{6.9}
\]
where $\gamma(s,t):=\int_0^t e^{-u}u^{s-1}\,du$ is the lower incomplete gamma function.

For $s\in(0,\frac12]$ and $t\ge t_0>1$ we claim
\[
  \gamma(s,t)\ge\frac34\,\Gamma(s).
\tag{6.10}
\]
Indeed, using $e^{-u}\ge1-u$ on $[0,1]$,
\[
  \gamma(s,t)\ge\int_0^1e^{-u}u^{s-1}\,du
  \ge\int_0^1(1-u)u^{s-1}\,du=\frac1{s(s+1)} .
\]
Since $\Gamma(s)=\Gamma(s+1)/s$,
\[
  \frac{\gamma(s,t)}{\Gamma(s)}\ge\frac1{(s+1)\Gamma(s+1)}
   =\frac1{\Gamma(s+2)}\ge\frac1{\Gamma(5/2)}=\frac{4}{3\sqrt\pi}>\frac34,
\]
because $s+2\in(2,\frac52]$ and $\Gamma$ is increasing on $[2,\infty)$.

Applying (6.10) with $s=\alpha-1\in(0,\frac12]$ and using $t\ge T_\alpha\ge t_0$, (6.9)
yields
\[
  J_\alpha(t)\ge L_\alpha(t):=\frac{|\sin(\pi\alpha)|}{\pi}
   \Big[\frac34\Gamma(\alpha-1)\,t^{1-\alpha}
        -\Gamma(3\alpha-1)\,t^{1-3\alpha}\Big].
\tag{6.11}
\]

**Step 3c (tail comparison).** We show
\[
  L_\alpha(t)>\frac2\alpha e^{-ct}\qquad\text{for all }t\ge T_\alpha .
\tag{6.12}
\]
Write $A:=\frac34\Gamma(\alpha-1)$, $C:=\Gamma(3\alpha-1)$ and
$B(t):=A-Ct^{-2\alpha}$. First, $B(t)>0$ for $t\ge T_\alpha$: since $\alpha-1\in(0,\frac12]$
and $\Gamma$ decreases on $(0,1]$ while $\Gamma(\frac12)=\sqrt\pi$,
$A\ge\frac34\sqrt\pi>1.32$; on the other hand, using (6.3), $\alpha>1$ and
$3\alpha-1\in(2,\frac72]$ with $\Gamma$ increasing on $[2,\infty)$,
\[
  Ct^{-2\alpha}\le\Gamma(\tfrac72)\,t_0^{-2}
  =\frac{15\sqrt\pi}{8}\,t_0^{-2}<3.33\cdot0.0559<0.19 .
\tag{6.13}
\]
Next define $h(t):=e^{ct}t^{1-\alpha}B(t)$. A direct differentiation gives
\[
  h'(t)=e^{ct}t^{-\alpha}\big[(ct+1-\alpha)B(t)+2\alpha Ct^{-2\alpha}\big].
\]
By (6.4) and $\alpha\le\frac32$, $ct+1-\alpha\ge 2.1-\frac12=1.6>0$; and $B(t)>0$. Hence
$h'(t)>0$ on $[T_\alpha,\infty)$. Since
$L_\alpha(t)=\frac{|\sin(\pi\alpha)|}{\pi}\,e^{-ct}h(t)$, it follows that
\[
  \frac{L_\alpha(t)}{\frac2\alpha e^{-ct}}
  =\frac{\alpha|\sin(\pi\alpha)|}{2\pi}\,h(t)
  \ge\frac{\alpha|\sin(\pi\alpha)|}{2\pi}\,h(T_\alpha)\qquad(t\ge T_\alpha).
\tag{6.14}
\]
It therefore remains to check that $\frac{\alpha|\sin(\pi\alpha)|}{2\pi}h(T_\alpha)>1$.
Write again $\alpha=\frac{\pi}{\pi/2+\delta}$,
so that $q:=\alpha-1=\frac{\pi/2-\delta}{\pi/2+\delta}\in(0,\frac12]$ and
$T_\alpha=\frac{\pi+\delta}{\cos\delta}$. Also $c=\sin\delta$. Then
\[
  e^{cT_\alpha}T_\alpha^{1-\alpha}=e^{F(\delta)},\qquad
  F(\delta):=(\pi+\delta)\tan\delta-q\ln T_\alpha .
\]
On $[\frac{\pi}{6},\frac{\pi}{2})$ we have $T_\alpha>1$, $q\le\frac12$ and
$q'=-\frac{\pi}{(\pi/2+\delta)^2}<0$, hence
\[
  F'(\delta)=\tan\delta+(\pi+\delta)\sec^2\delta
   +\frac{\pi\ln T_\alpha}{(\pi/2+\delta)^2}
   -q\Big(\frac1{\pi+\delta}+\tan\delta\Big)
  \ge\frac12\tan\delta+(\pi+\delta)\sec^2\delta-\frac1{2(\pi+\delta)}>0 .
\]
Therefore $F$ is increasing on $[\frac{\pi}{6},\frac{\pi}{2})$ and
\[
  e^{cT_\alpha}T_\alpha^{1-\alpha}=e^{F(\delta)}\ge e^{F(\pi/6)},\qquad
  F\Big(\frac{\pi}{6}\Big)=\frac{7\pi}{6\sqrt3}-\frac12\ln\frac{7\pi}{3\sqrt3}
  >1.39 ,
\tag{6.15}
\]
so
\[
  e^{cT_\alpha}T_\alpha^{1-\alpha}>4.03 .
\tag{6.16}
\]
By (F5), $|\sin(\pi\alpha)|\Gamma(\alpha-1)=\pi/\Gamma(2-\alpha)$. Using this, (3.4) and
(6.11), the inequality $\frac{\alpha|\sin(\pi\alpha)|}{2\pi}h(T_\alpha)>1$ — i.e.
$\frac{|\sin(\pi\alpha)|}{\pi}e^{cT_\alpha}T_\alpha^{1-\alpha}
 [A-CT_\alpha^{-2\alpha}]>2/\alpha$ — is equivalent to
\[
  e^{cT_\alpha}T_\alpha^{1-\alpha}
  \left[\frac{3\alpha}{8\,\Gamma(2-\alpha)}
       -\frac{\alpha|\sin(\pi\alpha)|}{2\pi}\,\Gamma(3\alpha-1)\,T_\alpha^{-2\alpha}\right]>1 .
\tag{6.17}
\]
We verify (6.17) in three sub-ranges, using (6.16) and (F7):

* **(i) $1<\alpha\le1.3$.** Here $2-\alpha\in[0.7,1)$ so
  $\Gamma(2-\alpha)\le\Gamma(0.7)<1.30$ and the first bracket term is at least
  $\frac{3}{8\cdot1.30}>0.288$; moreover
  $\Gamma(3\alpha-1)\le\Gamma(2.9)<1.83$, $|\sin(\pi\alpha)|\le1$, $\alpha\le1.3$,
  $T_\alpha\ge T_{1.3}>6.01$ and $2\alpha>2$, so the second bracket term is at most
  $\frac{1.3}{2\pi}\cdot1.83\cdot6.01^{-2}<0.0105$. The bracket exceeds $0.277$, and
  multiplying by $4.03$ gives $>1.11>1$.
* **(ii) $1.3\le\alpha\le1.4$.** Here $2-\alpha\in[0.6,0.7]$, so
  $\Gamma(2-\alpha)\le\Gamma(0.6)<1.49$ and $\frac{3\alpha}{8\Gamma(2-\alpha)}
   \ge\frac{3\cdot1.3}{8\cdot1.49}>0.327$; also
  $|\sin(\pi\alpha)|=\sin(\pi(\alpha-1))\le\sin(2\pi/5)<0.952$,
  $\Gamma(3\alpha-1)\le\Gamma(3.2)<2.43$, $T_\alpha\ge T_{1.4}>4.87$ and
  $2\alpha\ge2.6$, so the second bracket term is at most
  $\frac{1.4}{2\pi}\cdot0.952\cdot2.43\cdot4.87^{-2.6}<0.0084$. The bracket exceeds
  $0.318$, times $4.03$ gives $>1.28>1$.
* **(iii) $1.4\le\alpha\le1.5$.** Here $2-\alpha\in[0.5,0.6]$, so
  $\Gamma(2-\alpha)\le\Gamma(1/2)=\sqrt\pi$ and
  $\frac{3\alpha}{8\Gamma(2-\alpha)}\ge\frac{3\cdot1.4}{8\sqrt\pi}>0.296$; also
  $|\sin(\pi\alpha)|\le1$, $\Gamma(3\alpha-1)\le\Gamma(7/2)<3.33$,
  $T_\alpha\ge t_0>4.23$ and $2\alpha\ge2.8$, so the second bracket term is at most
  $\frac{1.5}{2\pi}\cdot3.33\cdot4.23^{-2.8}<0.0140$. The bracket exceeds $0.282$,
  times $4.03$ gives $>1.13>1$.

Thus (6.17), hence (6.12), holds. Combining (6.11) and (6.12) with
$|\sin(\sigma t-\delta)|\le1$ gives
$V_\alpha(t)\ge J_\alpha(t)-\frac2\alpha e^{-ct}|\sin(\sigma t-\delta)|>0$ for
$t\ge T_\alpha$. This completes Case 3 and the proof of Proposition 4. $\square$

### Proof of Theorem 1
Let $\alpha\in(1,\frac32]$ and $x>0$. Put $t=x^{1/\alpha}>0$. By (F2) with $\lambda=1$,
$tE_{\alpha,2}(-x)=tE_{\alpha,2}(-t^\alpha)=V_\alpha(t)>0$ by Proposition 4. Hence
$E_{\alpha,2}(-x)>0$. $\square$

---

## 7. Sharpness: certified counterexample at $\alpha=8/5$

Recall $E_{\alpha,2}(-x)=\sum_{k\ge0}(-x)^k/\Gamma(\alpha k+2)$.

### Proof of Theorem 2
For $\alpha=\frac85$ and $x=14$ we have, since $\Gamma$ is increasing on $[2,\infty)$ and
$\frac85 k+2\ge k+2$,
\[
  \Gamma\!\Big(\frac85k+2\Big)\ge\Gamma(k+2)=(k+1)!\qquad(k\ge0).
\tag{7.1}
\]
Therefore the tail after $K=45$ satisfies
\[
  \Big|\sum_{k=46}^\infty\frac{(-14)^k}{\Gamma(\frac85k+2)}\Big|
   \le\sum_{k=46}^\infty\frac{14^k}{(k+1)!}
   \le\frac{14^{46}}{47!}\cdot\frac{1}{1-\frac{14}{48}}
   <2.9\times10^{-7}.
\tag{7.2}
\]
A direct interval-arithmetic summation of the first $46$ terms (using outward-rounded
intervals for $\Gamma(\frac85k+2)$; see `verify.py`) together with (7.2) gives
\[
  E_{8/5,2}(-14)\in[-2.998\times10^{-4},\,-2.992\times10^{-4}],
\tag{7.3}
\]
so $E_{8/5,2}(-14)<0$.

Now $E_{8/5,2}(0)=1>0$, so the intermediate value theorem gives a zero in $(0,14)$.
Moreover, by (F4) with $\alpha=\frac85$,
$E_{8/5,2}(-x)\sim 1/(x\Gamma(2/5))>0$ as $x\to\infty$, so there is a second zero in
$(14,\infty)$. (Numerically the two zeros are $x_1=13.4204739884\ldots$ and
$x_2=14.645442535\ldots$; these values are indicative only and are not used in the proof.)
Finally, Theorem 1 shows that no $\alpha\in(1,\frac32]$ belongs to the set
in the definition of $\alpha_+$, so $\alpha_+\ge\frac32$, and the above shows
$\alpha_+\le\frac85$. $\square$

---

## 8. What `verify.py` checks

`verify.py` is deterministic (fixed precisions and fixed grids) and ends with
`ALL CHECKS PASSED`. It performs:

1. **Core identities.** High-precision (60 digits, series vs. quadrature with the
   singularity-removing substitution $\rho=u^{1/(\alpha-1)}$) checks of (F2), (3.3) at
   several $\alpha\in\{1.2,1.3,1.4,1.5\}$, (3.4), and (4.3).
2. **The beta integral (F6)** at several $(\mu,\beta)$ pairs, and the Fourier identity
   behind it.
3. **Lemma 3**: nonnegativity of $\phi$ on a grid in $(1,3/2]$ (minimum at the endpoint),
   plus the sign claims for $g,g',g''$ used in the proof.
4. **Proposition 4**: direct checks of Case 1 (positivity of $V_\alpha$ on $(0,t_1]$),
   Case 2, and Case 3 on grids: $T_\alpha\ge t_0$, $cT_\alpha>2.1$, (6.10) (both the analytic
   lower bound and direct quadrature), $B(t)>0$, the monotonicity identity for $h'$,
   $F'(\delta)>0$ and $e^{F(\pi/6)}>4.03$, and the three case estimates
   (i)--(iii) evaluated in interval arithmetic (`mpmath.iv`, 60 digits).
5. **The interval enclosure (7.3)**: outward-rounded interval sum of $k=0,\dots,45$
   with the explicit tail bound (7.2); checks the upper endpoint is $<0$.
   Also checks $E_{8/5,2}(0)=1>0$ and $E_{8/5,2}(-30)>0$ (series), confirming a second zero.
6. **Sample positivity scan** of $E_{\alpha,2}(-x)$ for a grid of $\alpha\in(1,3/2]$ and
   $x>0$, and the large-$x$ asymptotic sign.
7. Prints the certified constants and finishes with `ALL CHECKS PASSED`.

Numerical values printed in this report that are not proved analytically (zeros of
$E_{8/5,2}$, shoulder values) are output by `verify.py` or by the exploratory scripts in
this directory; they are not used in any proof step.

---

## 9. Limitations and open points

* Theorem 1 proves positivity for $\alpha\in(1,\frac32]$ only. The elementary proof stops
  there because the mean inequality $m_\alpha\le c$ (Lemma 3) fails for $\alpha>\frac32$.
  Whether positivity actually persists up to the threshold $\tilde\alpha\approx1.5991$ is
  known conditionally from Popov--Sedletskii (2011) ($\tilde\alpha\in(1.55,1.636)$) and
  numerically in Diethelm--Usman (2026), but a self-contained elementary proof covering
  $(\frac32,\tilde\alpha]$ is not given here.
* Theorem 2 is not sharp: $\alpha_+\le\frac85$, while the known upper bound is
  $1.59911520635$ (Diethelm--Usman). No attempt was made to certify a counterexample
  closer to the threshold.
* The proof uses the archived/classical real representation (F1) (m3 report Lemma 3.1)
  rather than re-deriving it from the Laplace transform. All other analytic steps are
  proved here.
* No claim is made about complex zeros of $E_{\alpha,2}$ or about $\alpha\ge2$.

---

## 10. Provenance

* Swarm `smy4zvbn2`, member m7, direction d3, target N2.
* Archive used: `results/fractional_pde_findings.tex` Part II (Lemma 2.1(4), Lemma 3.1,
  Lemma 3.2, Prop. 4.2), `results/fractional_pde_findings_humanized.tex` (open edges),
  `.ultramath/smy3j7b6h/m3/report.md`.
* Literature context: Popov--Sedletskii (2011) Theorem 6.1.5; Popov (2006);
  Diethelm--Usman (2026), arXiv:2612.17506, Theorems 6--7, Conjecture 8; classical
  Mittag--Leffler/Laplace transform facts in Gorenflo--Kilbas--Mainardi--Rogosin (2020).
  Full references are in `sources.md`.
