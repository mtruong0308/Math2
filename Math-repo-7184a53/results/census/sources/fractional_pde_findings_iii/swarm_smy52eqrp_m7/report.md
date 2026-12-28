# Sharpened positivity/zero threshold for $E_{\alpha,2}(-x)$: positivity on $(1,79/50]$ and a certified negative value at $\alpha=1.59911521$

**Member:** m7 (swarm `smy52eqrp`, direction d3; Target P2, time-fractional diffusion-wave kernel).
**Files:** `report.md` (this file), `verify.py`, `verify_output.txt`, `sources.md`.

---

## 1. Results

Write $E_{\alpha,\beta}(z)=\sum_{k=0}^{\infty}z^k/\Gamma(\alpha k+\beta)$ for the
Mittag--Leffler function and, as in the archived report m7 of swarm `smy4zvbn2`, put
\[
  V_\alpha(t):=t\,E_{\alpha,2}(-t^\alpha)=\int_0^t E_\alpha(-s^\alpha)\,ds
  \qquad(\alpha>0,\ t\ge0).
\]
Recall from that archived report
\[
  \alpha_+:=\inf\{\alpha\in(1,2):\ \exists\,x>0,\ E_{\alpha,2}(-x)\le0\},
  \qquad \frac32\le\alpha_+\le\frac85 .
\]

**Theorem A (positivity beyond $\alpha=3/2$, up to $79/50$).**
For every $\alpha\in(1,\frac{79}{50}]$ and every $x>0$,
\[
  \boxed{\ E_{\alpha,2}(-x)>0\ }.
\]
In particular, no $\alpha\in(1,\frac{79}{50}]$ belongs to the set defining $\alpha_+$, so
$\alpha_+\ge\frac{79}{50}=1.58$.

**Theorem B (certified negative value at $\alpha=1.59911521$).**
Let
\[
  \alpha_*:=\frac{159911521}{10^8}=1.59911521,\qquad
  x_*:=\frac{140087}{10^4}=14.0087 .
\]
Then, with outward-rounded interval arithmetic at $80$ decimal digits and an explicit
series tail bound,
\[
  -1.2428718483\times10^{-9}
  < E_{\alpha_*,2}(-x_*)
  < -1.2428718482\times10^{-9}<0 ,
\]
and
\[
  E_{\alpha_*,2}(-30)\in[0.02004706292040822976,\ 0.02004706292040822978]>0 .
\]
Since $E_{\alpha_*,2}(0)=1>0$, the intermediate value theorem gives at least two positive
zeros of $x\mapsto E_{\alpha_*,2}(-x)$ (one in $(0,14.0087)$ and one in $(14.0087,30)$).
Consequently $\alpha_+\le\alpha_*=1.59911521$.

**Corollary (sharpened rigorous interval).**
\[
  \boxed{\qquad \frac{79}{50}=1.58\le\alpha_+\le1.59911521
  \qquad(\text{prior: }3/2\le\alpha_+\le8/5).\ }
\]

**Positioning.** The numerical threshold is known to be near $1.599115$ (Popov--Sedletskii;
Diethelm--Usman; see `sources.md`). The present note does not claim literature priority.
Its contribution is a self-contained elementary proof of positivity on the strictly larger
range $(1,79/50]$, together with a fully explicit interval-arithmetic certificate at an
explicit rational $\alpha$ five orders of magnitude closer to $1.599115$ than the
archived value $8/5$.

---

## 2. Imported facts

We use the following facts. Items (A1)--(A4) are archived, already verified statements from
the accepted report `.ultramath/smy4zvbn2/m7/report.md` (also in
`results/fractional_pde_findings_ii/swarm_smy4zvbn2_m7/report.md`), whose representation
lemmas in turn rest on `results/fractional_pde_findings.tex` Part II and
`.ultramath/smy3j7b6h/m3/report.md`. Classical facts are labelled (C).

* **(A1) Integrated identity.** For $\alpha>0$, $\lambda>0$, $t\ge0$,
  \[
    t\,E_{\alpha,2}(-\lambda t^\alpha)=\int_0^t E_\alpha(-\lambda s^\alpha)\,ds .
  \]
  In particular $V_\alpha(t)=tE_{\alpha,2}(-t^\alpha)$.

* **(A2) Exact representation of $V_\alpha$** (archived Lemma 1, equation (3.3)).
  For $1<\alpha<2$ set
  \[
    \theta=\frac{\pi}{\alpha},\qquad c=-\cos\theta\in(0,1),\qquad
    \sigma=\sin\theta\in(0,1),\qquad \delta=\theta-\frac{\pi}{2}\in(0,\pi/2),
  \]
  so that $c=\sin\delta$ and $\sigma=\cos\delta$, and define
  \[
    Q_\alpha(\rho):=\rho^{2\alpha}+2\rho^\alpha\cos(\pi\alpha)+1>0\quad(\rho\ge0),
  \]
  \[
    J_\alpha(t):=\frac{|\sin(\pi\alpha)|}{\pi}\int_0^\infty
      e^{-t\rho}\,\frac{\rho^{\alpha-2}}{Q_\alpha(\rho)}\,d\rho\qquad(t\ge0).
  \]
  Then $J_\alpha(t)>0$ for all $t\ge0$ and
  \[
    V_\alpha(t)=\frac{2}{\alpha}e^{-ct}\sin(\sigma t-\delta)+J_\alpha(t),
    \qquad
    J_\alpha(0)=\frac{2c}{\alpha}.
  \tag{2.1}
  \]

* **(A3) Probability measure and mean** (archived Lemma 2). For $1<\alpha<2$ define
  \[
    d\mu_\alpha(\rho):=\frac{\pi}{|\sin(\pi\alpha)|\,J_\alpha(0)}
      \frac{\rho^{\alpha-2}}{Q_\alpha(\rho)}\,d\rho .
  \]
  Then $\mu_\alpha$ is a probability measure with strictly positive density,
  \[
    \frac{J_\alpha(t)}{J_\alpha(0)}=\int_0^\infty e^{-t\rho}\,d\mu_\alpha(\rho)
    \qquad(t\ge0),
    \qquad
    m_\alpha:=\int_0^\infty\rho\,d\mu_\alpha(\rho)=\frac{2-\alpha}{2c}.
  \tag{2.2}
  \]

* **(A4) Archived positivity up to $3/2$** (archived Theorem 1). For every
  $\alpha\in(1,\frac32]$ and every $x>0$, $E_{\alpha,2}(-x)>0$; equivalently
  $V_\alpha(t)>0$ for all $t>0$.

* **(C1) Reflection formula.** $\Gamma(z)\Gamma(1-z)=\pi/\sin(\pi z)$.

* **(C2) Gamma monotonicity and values.** $\Gamma$ is strictly increasing on $[2,\infty)$
  and strictly decreasing on $(0,1.4616\ldots]$. The scalar bounds
  \[
    \Gamma(0.42)<2.111,\qquad \Gamma(2.16)<1.079,\qquad \Gamma(3.74)<4.372
  \tag{2.3}
  \]
  are certified with outward-rounded interval arithmetic in `verify.py`.

* **(C3) Strict Jensen inequality** for the strictly convex exponential: for every
  probability measure $\nu$ and every $t>0$,
  $\int e^{-t\rho}\,d\nu(\rho)\ge e^{-t\int\rho\,d\nu(\rho)}$, with equality only when
  $\nu$ is a Dirac mass. We use it for $\nu=\mu_\alpha$, whose density is strictly
  positive on $(0,\infty)$ and hence which is not a Dirac mass.

* **(C4) Digamma ratio bound.** For $s>0$ and $\alpha\ge1$,
  \[
    \frac{\Gamma(s+\alpha)}{\Gamma(s)}\ge s^\alpha .
  \tag{2.4}
  \]
  Indeed, $\psi=(\log\Gamma)'$ is strictly increasing on $(0,\infty)$, so for
  $g(u):=\psi(s+u)$ and $\alpha\ge1$ one has
  $\int_1^\alpha g(u)\,du\ge(\alpha-1)g(1)\ge(\alpha-1)\int_0^1 g(u)\,du$; hence
  \[
    \int_0^\alpha \psi(s+u)\,du
    \ge \alpha\int_0^1\psi(s+u)\,du
    = \alpha\big(\log\Gamma(s+1)-\log\Gamma(s)\big)
    =\alpha\log s .
  \]
  Exponentiating gives (2.4).

Every scalar interval quoted below is certified in `verify.py` at $80$ decimal digits; the
proof uses only the displayed decimal inequalities, so it is independent of the numerical
grid scans that `verify.py` also prints as corroboration.

---

## 3. The range $0<t\le t_1$: Lemma 1 for all $\alpha\in(1,2)$

For $1<\alpha<2$ set
\[
  t_1:=\frac{\delta}{\sigma},\qquad T_\alpha:=\frac{\pi+\delta}{\sigma}.
\tag{3.1}
\]
On $(0,t_1]$ the argument $\delta-\sigma t$ lies in $[0,\delta]\subset[0,\pi/2]$ and
$\sin(\sigma t-\delta)=-\sin(\delta-\sigma t)\le0$. The archived proof of (A4) used the mean inequality
$m_\alpha\le c$ to replace $e^{-tm_\alpha}$ by $e^{-tc}$; that inequality is false for
$\alpha>\frac32$. The following direct estimate
avoids that inequality and works on the whole of $(1,2)$.

**Lemma 1.** For every $\alpha\in(1,2)$ and every $t\in(0,t_1]$,
\[
  V_\alpha(t)>0.
\]

**Proof.** Put $m:=m_\alpha=(2-\alpha)/(2c)$, $J_0:=J_\alpha(0)=2c/\alpha$.
By (2.2) and strict Jensen,
\[
  J_\alpha(t)=J_0\int_0^\infty e^{-t\rho}\,d\mu_\alpha(\rho)
    >J_0e^{-tm}=\frac{2c}{\alpha}e^{-tm}.
\]
Using (2.1) and $\sin(\sigma t-\delta)=-\sin(\delta-\sigma t)$,
\[
  V_\alpha(t)
  >\frac{2c}{\alpha}e^{-tm}-\frac{2}{\alpha}e^{-ct}\sin(\delta-\sigma t)
  =\frac{2}{\alpha}e^{-ct}\,g(t),
\]
where
\[
  g(t):=c\,e^{-(m-c)t}-\sin(\delta-\sigma t).
\]
We have $g(0)=c-\sin\delta=0$ (because $c=\sin\delta$). For $t\in[0,t_1]$ the argument
$\delta-\sigma t$ lies in $[0,\delta]\subset[0,\pi/2]$, so
$\cos(\delta-\sigma t)\ge\cos\delta=\sigma$. Differentiating,
\[
  g'(t)=-(m-c)c\,e^{-(m-c)t}+\sigma\cos(\delta-\sigma t).
\]
If $m\ge c$, then $e^{-(m-c)t}\le1$ and
\[
  g'(t)\ge \sigma^2-(m-c)c
  =(1-c^2)-\Big(\frac{2-\alpha}{2}-c^2\Big)
  =\frac{\alpha}{2}>0.
\]
If $m<c$, the first term in $g'$ is positive and $g'(t)\ge\sigma^2>0$. In both cases
$g$ is strictly increasing on $[0,t_1]$ and $g(0)=0$, hence $g(t)>0$ for $t>0$.
Therefore $V_\alpha(t)>0$ for $t\in(0,t_1]$. $\square$

---

## 4. A global lower bound for $J_\alpha$ when $\alpha>3/2$

Let $\alpha\in(\frac32,\frac{79}{50}]$. Then
$\pi\alpha\in(\frac32\pi,1.58\pi]\subset(\frac32\pi,2\pi)$, so
\[
  \beta:=\cos(\pi\alpha)>0.
\tag{4.1}
\]
With $C:=|\sin(\pi\alpha)|/\pi$, (A2) gives
\[
  J_\alpha(t)=C\int_0^\infty e^{-t\rho}\rho^{\alpha-2}\frac{d\rho}{Q_\alpha(\rho)}
   =C\int_0^\infty e^{-t\rho}\rho^{\alpha-2}\,d\rho
    -C\int_0^\infty e^{-t\rho}\rho^{\alpha-2}\frac{Q_\alpha(\rho)-1}{Q_\alpha(\rho)}\,d\rho .
\]
Here $Q_\alpha(\rho)=1+2\beta\rho^\alpha+\rho^{2\alpha}\ge1$, so
$0\le(Q_\alpha-1)/Q_\alpha\le Q_\alpha-1=2\beta\rho^\alpha+\rho^{2\alpha}$.
Moreover, by (C1),
\[
  C\Gamma(\alpha-1)=A(\alpha):=\frac{1}{\Gamma(2-\alpha)}>0,
\]
because $\Gamma(\alpha-1)\Gamma(2-\alpha)=\pi/\sin(\pi(\alpha-1))=\pi/|\sin(\pi\alpha)|$.
Hence, with
\[
  B(\alpha):=2C\beta\,\Gamma(2\alpha-1)>0,\qquad
  D(\alpha):=C\,\Gamma(3\alpha-1)>0,
\tag{4.2}
\]
we obtain the elementary lower bound
\[
  J_\alpha(t)\ge L_\alpha(t):=
  A(\alpha)t^{1-\alpha}-B(\alpha)t^{1-2\alpha}-D(\alpha)t^{1-3\alpha}
  \qquad(t>0).
\tag{4.3}
\]

**Lemma 2 (monotonicity and endpoint lower bounds for $L_\alpha$).**
Let $\alpha\in(\frac32,\frac{79}{50}]$ and $t\ge T_\alpha$.
Then
\[
  \frac{d}{dt}L_\alpha(t)<0 .
\tag{4.4}
\]
Consequently, writing $t_e(\alpha):=T_\alpha+\pi/\sigma=(2\pi+\delta)/\sigma$,
\[
  L_\alpha(t)\ge L_\alpha(t_e(\alpha))>0.1444\qquad
  \text{for all }t\in[T_\alpha,t_e(\alpha)].
\tag{4.5}
\]
More precisely, the four subintervals below satisfy
\[
  L_\alpha(t_e(\alpha))\ge \Lambda(a,b),
\]
where
\[
  \Lambda(a,b):=\frac{t_e(a)^{1-b}}{\Gamma(2-b)}
   -\frac{2\cos(\pi b)\Gamma(2b-1)}{\pi}\,t_e(b)^{1-2a}
   -\frac{\Gamma(3b-1)}{\pi}\,t_e(b)^{1-3a},
\tag{4.6}
\]
and the certified values are
\[
\begin{array}{c|c}
 [a,b] & \Lambda(a,b)\\ \hline
 [3/2,\,38/25] & 0.1839148443\ldots\\
 [38/25,\,77/50] & 0.1701807923\ldots\\
 [77/50,\,39/25] & 0.1570413646\ldots\\
 [39/25,\,79/50] & 0.1444830607\ldots
\end{array}
\tag{4.7}
\]
In particular $\Lambda(a,b)>0.1431$ for all four subintervals.

**Proof.** We use the certified constants
\[
  A(\alpha)\ge0.4738,\qquad B(\alpha)<0.171,\qquad D(\alpha)<1.392,
  \qquad \alpha\le\frac{79}{50}<1.6,\qquad 2\alpha-1\le2.16,\qquad 3\alpha-1\le3.74,
\tag{4.8}
\]
which follow from (2.3), the monotonicity of $\Gamma$ on $[2,\infty)$, and
$C\le1/\pi$, $0<\beta\le\cos(79\pi/50)<0.25$.
First, $T_\alpha=(\pi+\delta)/\sigma>3.5$: indeed $\alpha\le79/50$ gives
$\theta=\pi/\alpha\ge50\pi/79$, so $\delta=\theta-\pi/2>0.4$, and $\sigma<1$;
hence $T_\alpha>(\pi+0.4)/1>3.5$. Therefore, for $t\ge T_\alpha$, we have
$u:=t^\alpha\ge3.5^{3/2}>6.5$. Differentiating (4.3),
\[
  L_\alpha'(t)=t^{-3\alpha}H(u),\qquad
  H(u):=-A(\alpha)(\alpha-1)u^2+B(\alpha)(2\alpha-1)u+D(\alpha)(3\alpha-1).
\]
For $u\ge6.5$,
\[
  H'(u)=-2A(\alpha)(\alpha-1)u+B(\alpha)(2\alpha-1)
  \le -2(0.4738)\cdot\tfrac12\cdot6.5+0.171\cdot2.16<0 .
\]
Thus $H$ is decreasing on $[6.5,\infty)$, and
\[
  H(u)\le H(6.5)\le -(0.4738)\cdot\tfrac12\cdot6.5^2
    +0.171\cdot2.16\cdot6.5+1.392\cdot3.74<-2.4<0.
\]
This proves (4.4).

It remains to justify (4.6)--(4.7). On the interval $[a,b]\subset[\frac32,\frac{79}{50}]$:
* $A(\alpha)=1/\Gamma(2-\alpha)\ge1/\Gamma(2-b)$, since $\Gamma$ decreases on $(0,1]$;
* $\beta=\cos(\pi\alpha)$ and $\Gamma(2\alpha-1)$ increase with $\alpha$, while
  $C\le1/\pi$, so $B(\alpha)\le2\cos(\pi b)\Gamma(2b-1)/\pi$ and
  $D(\alpha)\le\Gamma(3b-1)/\pi$;
* $\alpha\mapsto t_e(\alpha)=(2\pi+\delta)/\cos\delta$ is decreasing, because
  $\delta=\pi/\alpha-\pi/2$ decreases and
  $\frac{d}{d\delta}\frac{2\pi+\delta}{\cos\delta}
   =\frac{\cos\delta+(2\pi+\delta)\sin\delta}{\cos^2\delta}>0$.
Hence $t_e(a)\ge t_e(\alpha)\ge t_e(b)$ for $\alpha\in[a,b]$. Since all exponents
$1-b$, $1-2a$, $1-3a$ are negative and $t_e>1$, we have
\[
  t_e(\alpha)^{1-\alpha}\ge t_e(a)^{1-b},\qquad
  t_e(\alpha)^{1-2\alpha}\le t_e(b)^{1-2a},\qquad
  t_e(\alpha)^{1-3\alpha}\le t_e(b)^{1-3a}.
\]
Inserting these into (4.3) at $t=t_e(\alpha)$ gives $L_\alpha(t_e(\alpha))\ge\Lambda(a,b)$.
The four entries of (4.7) and the inequality $\min\Lambda>0.1431$ are certified by
outward-rounded interval arithmetic in `verify.py`; (4.5) follows because $L_\alpha$ is
decreasing on $[T_\alpha,\infty)$. $\square$

---

## 5. First negative lobe: oscillatory comparison

On the interval $t\in[T_\alpha,T_\alpha+\pi/\sigma]=[T_\alpha,t_e(\alpha)]$, write
$s:=\sigma(t-T_\alpha)\in[0,\pi]$. Since $\sigma T_\alpha-\delta=\pi$,
\[
  |\sin(\sigma t-\delta)|=|\sin(\pi+s)|=\sin s .
\]
By (2.1), $V_\alpha(t)>0$ is equivalent to $J_\alpha(t)>\frac2\alpha e^{-ct}|\sin(\sigma t-\delta)|$.
We shall use the following one-variable maximum. For $a>0$,
\[
  M(a):=\max_{0\le s\le\pi}e^{-as}\sin s
  =\frac{e^{-a\arctan(1/a)}}{\sqrt{1+a^2}} .
\tag{5.1}
\]
Indeed, $f(s)=e^{-as}\sin s$ vanishes at the endpoints and
$f'(s)=e^{-as}(\cos s-a\sin s)$ vanishes exactly at $s_*=\arctan(1/a)\in(0,\pi/2)$,
where $f(s_*)=e^{-a\arctan(1/a)}(1+a^2)^{-1/2}$.

Set
\[
  P(\alpha):=\frac{2}{\alpha}e^{-cT_\alpha}
   =\frac{2}{\alpha}e^{-(\pi+\delta)\tan\delta},
  \qquad
  \mathcal M(\alpha):=M\!\left(\frac{c}{\sigma}\right).
\tag{5.2}
\]
For $t\in[T_\alpha,t_e(\alpha)]$, using $t\ge T_\alpha$ and $s=\sigma(t-T_\alpha)$,
\[
  \frac{2}{\alpha}e^{-ct}|\sin(\sigma t-\delta)|
  \le P(\alpha)\,e^{-(c/\sigma)s}\sin s
  \le P(\alpha)\mathcal M(\alpha).
\tag{5.3}
\]

**Lemma 3 (monotonicity of $P$ and $\mathcal M$).**
On $[\frac32,\frac{79}{50}]$ both $P(\alpha)$ and $\mathcal M(\alpha)$ are strictly
increasing; hence
\[
  P(\alpha)\mathcal M(\alpha)
  \le P(79/50)\mathcal M(79/50)<0.1431 .
\tag{5.4}
\]

**Proof.** Put $a(\alpha)=c/\sigma=-\cot(\pi/\alpha)$. Since
$\theta=\pi/\alpha$ decreases with $\alpha$ and $\frac{d}{d\theta}(-\cot\theta)
=\csc^2\theta>0$, the function $a(\alpha)$ is strictly decreasing. A direct computation
from (5.1) gives
\[
  \frac{d}{da}\log M(a)
  =\frac{d}{da}\Big[-a\arctan(1/a)-\frac12\log(1+a^2)\Big]
  =-\arctan(1/a)<0,
\]
so $\mathcal M(\alpha)=M(a(\alpha))$ increases with $\alpha$.

For $P$, using $cT_\alpha=(\pi+\delta)\tan\delta$ and $d\delta/d\alpha=-\pi/\alpha^2$,
\[
  \frac{d}{d\alpha}\log P(\alpha)
  =-\frac1\alpha+\Big(\tan\delta+(\pi+\delta)\sec^2\delta\Big)\frac{\pi}{\alpha^2}
  =\frac{\pi\tan\delta+\pi(\pi+\delta)\sec^2\delta-\alpha}{\alpha^2}>0,
\]
because $\delta>0.4$ gives $\pi\tan\delta>1.25$ and
$\pi(\pi+\delta)\sec^2\delta>10$, so the numerator exceeds $11-\frac{79}{50}>0$.
Thus $P$ is increasing. Finally, interval arithmetic at the endpoint $79/50$ gives
\[
  P(79/50)\in[0.2609929625\ldots,0.2609929626\ldots],\qquad
  \mathcal M(79/50)\in[0.5480114107\ldots,0.5480114108\ldots],
\]
whence $P(79/50)\mathcal M(79/50)\in[0.1430271216\ldots,0.1430271217\ldots]<0.1431$.
$\square$

Combining (4.5), (5.3) and (5.4),
\[
  J_\alpha(t)\ge L_\alpha(t)\ge L_\alpha(t_e(\alpha))
  \ge0.1444>0.1431>P(\alpha)\mathcal M(\alpha)
  \ge\frac2\alpha e^{-ct}|\sin(\sigma t-\delta)|
\]
for all $t\in[T_\alpha,t_e(\alpha)]$. By (2.1), $V_\alpha(t)>0$ on the whole first
negative lobe.

---

## 6. All later negative lobes

Now suppose $t\ge t_2:=T_\alpha+2\pi/\sigma$. Because $\sigma<1$ and $T_\alpha>3.5$,
\[
  t_2>3.5+2\pi>9.78 .
\tag{6.1}
\]
Also $T_\alpha\le T_{3/2}=\frac{7\pi}{3\sqrt3}<4.24$ and
$\sigma\ge\sin(2\pi/3)=\frac{\sqrt3}{2}$, so
\[
  t_2\le\frac{7\pi}{3\sqrt3}+\frac{4\pi}{\sqrt3}<11.49 .
\tag{6.2}
\]
On the range $\alpha\le79/50$, the function $c=-\cos(\pi/\alpha)$ is decreasing,
because $dc/d\alpha=-\pi\sin(\pi/\alpha)/\alpha^2<0$ for $\pi/\alpha\in(\pi/2,\pi)$.
Hence
\[
  c=-\cos(\pi/\alpha)\ge c(79/50)>0.4055 .
\tag{6.3}
\]
From (4.8) and (6.1),
\[
  B(\alpha)t^{-\alpha}+D(\alpha)t^{-2\alpha}
  \le0.171\cdot9.78^{-3/2}+1.392\cdot9.78^{-3}
  <0.0056+0.0015<0.008<\frac{0.4738}{2}\le\frac{A(\alpha)}2 .
\]
Thus (4.3) gives
\[
  J_\alpha(t)\ge L_\alpha(t)
  =A(\alpha)t^{1-\alpha}-B(\alpha)t^{1-2\alpha}-D(\alpha)t^{1-3\alpha}
  \ge\frac{A(\alpha)}2\,t^{1-\alpha}.
\tag{6.4}
\]
Consider $h(t):=e^{ct}t^{1-\alpha}$. For $t\ge t_2>9.78$,
\[
  h'(t)=e^{ct}t^{-\alpha}(ct+1-\alpha)>0,
\]
because $ct\ge0.4055\cdot9.78>3.96>\alpha-1\le0.58$. Hence $h$ is increasing on
$[t_2,\infty)$. Now (4.8), (6.2), (6.3), and $1-\alpha\ge-0.58$ give
\[
  h(t)\ge h(t_2)\ge e^{0.4055\cdot9.78}\,(11.49)^{-0.58}
  >52.7\cdot0.242>12,
\]
while
\[
  \frac{4}{\alpha A(\alpha)}\le\frac{4}{(3/2)(0.4738)}<5.63<12 .
\]
Consequently $h(t)>4/(\alpha A(\alpha))$ for all $t\ge t_2$, which is equivalent to
\[
  \frac{A(\alpha)}2\,t^{1-\alpha}>\frac{2}{\alpha}e^{-ct}
  \ge\frac{2}{\alpha}e^{-ct}|\sin(\sigma t-\delta)| .
\]
Together with (6.4) this yields $J_\alpha(t)>\frac{2}{\alpha}e^{-ct}|\sin(\sigma t-\delta)|$,
hence $V_\alpha(t)>0$ for every $t\ge t_2$.

---

## 7. Proof of Theorem A

Fix $\alpha\in(1,79/50]$ and $t>0$. If $\alpha\le\frac32$, the claim is the archived
Theorem (A4). Let $\alpha\in(\frac32,\frac{79}{50}]$. We split the half-line:

1. $0<t\le t_1=\delta/\sigma$: Lemma 1 gives $V_\alpha(t)>0$.
2. $t_1\le t\le T_\alpha=(\pi+\delta)/\sigma$: then
   $\sigma t-\delta\in[0,\pi]$, so $\sin(\sigma t-\delta)\ge0$; from (2.1) and $J_\alpha(t)>0$,
   $V_\alpha(t)>0$.
3. $T_\alpha\le t\le T_\alpha+\pi/\sigma=t_e(\alpha)$: Section 5 gives $V_\alpha(t)>0$.
4. $T_\alpha+\pi/\sigma\le t<T_\alpha+2\pi/\sigma$: then
   $\sigma t-\delta\in[2\pi,3\pi]$, so $\sin(\sigma t-\delta)\ge0$ and $V_\alpha(t)>0$
   again by (2.1).
5. $t\ge t_2=T_\alpha+2\pi/\sigma$: Section 6 gives $V_\alpha(t)>0$.

Finally, for $x>0$ put $t=x^{1/\alpha}>0$. By (A1),
\[
  t\,E_{\alpha,2}(-x)=t\,E_{\alpha,2}(-t^\alpha)=V_\alpha(t)>0,
\]
so $E_{\alpha,2}(-x)>0$. This proves Theorem A. $\square$

---

## 8. Proof of Theorem B: certified interval evaluation

We use the following rigorous tail estimate.

**Lemma 4.** Let $1<\alpha<2$, $x>0$, and put $a_k:=x^k/\Gamma(\alpha k+2)$. For every
integer $N\ge0$ with
\[
  q_N:=\frac{x}{(\alpha N+2)^\alpha}<1
\]
we have
\[
  \left|\sum_{k=N}^{\infty}(-1)^k a_k\right|
  \le\sum_{k=N}^{\infty}a_k\le\frac{a_N}{1-q_N}.
\tag{8.1}
\]

**Proof.** For $k\ge N$, by (C4) with $s=\alpha k+2$ and exponent $\alpha\ge1$,
\[
  \frac{a_{k+1}}{a_k}
  =x\,\frac{\Gamma(\alpha k+2)}{\Gamma(\alpha k+\alpha+2)}
  \le\frac{x}{(\alpha k+2)^\alpha}
  \le\frac{x}{(\alpha N+2)^\alpha}=q_N .
\]
Thus $\sum_{k=N}^{M}a_k\le a_N\sum_{j=0}^{M-N}q_N^j\le a_N/(1-q_N)$; letting
$M\to\infty$ and using the triangle inequality gives (8.1). $\square$

Now take $\alpha_*=\frac{159911521}{10^8}$ and $x_*=\frac{140087}{10^4}$.
Evaluating the finite sum $\sum_{k=0}^{N-1}(-1)^k a_k$ in outward-rounded interval
arithmetic (`mpmath.iv`, $80$ decimal digits) together with (8.1) gives:

* for $N=40$: $q_{40}<0.018<1$, tail bound $<1.1\times10^{-45}$, and
  \[
    E_{\alpha_*,2}(-x_*)\in
      [-1.2428718483\times10^{-9},\,-1.2428718482\times10^{-9}],
    \tag{8.2}
  \]
  in particular $E_{\alpha_*,2}(-x_*)<0$;
* for $N=60$ and $x=30$: $q_{60}<0.02<1$, tail bound $<6\times10^{-64}$, and
  \[
    E_{\alpha_*,2}(-30)\in
      [0.02004706292040822976,\,0.02004706292040822978]>0 .
    \tag{8.3}
  \]

Also $E_{\alpha_*,2}(0)=a_0=1/\Gamma(2)=1>0$. By (8.2) and (8.3), the continuous function
$x\mapsto E_{\alpha_*,2}(-x)$ has a zero in $(0,x_*)$ and a zero in $(x_*,30)$. Thus
$\alpha_*$ belongs to $\{\alpha\in(1,2):\exists x>0,\ E_{\alpha,2}(-x)\le0\}$, giving
$\alpha_+\le\alpha_*=1.59911521$. Together with Theorem A, this proves the Corollary.
$\square$

---

## 9. What `verify.py` checks

`verify.py` is deterministic (fixed precisions, grids and truncation indices) and ends with
`ALL CHECKS PASSED`. It performs:

1. **Archived identities sanity check (point evaluation).** At three $(\alpha,t)$ pairs it
   checks (A1) against the defining series, $J_\alpha(0)=2c/\alpha$, and $J_\alpha(0.5)>0$.
2. **Interval certification of all constants in the positivity proof.**
   It certifies (2.3), the constants (4.8), the inequalities used to prove $H<0$ and
   $H'<0$ in Lemma 2, the four interval lower bounds (4.7), the endpoint bound
   $P(79/50)\mathcal M(79/50)<0.1431$, the constants in Section 6, and the monotonicity
   claims on a grid (corroborating the analytic derivative computations).
3. **Pointwise numerical corroboration.** It evaluates $V_\alpha(t)$ by quadrature and
   checks $V_\alpha(t)>0$ and $J_\alpha(t)\ge L_\alpha(t)$ on a fixed grid in
   $(3/2,79/50]\times(0,14]$.
4. **Certified enclosures (8.2)--(8.3).** It uses `mpmath.iv` at $80$ digits and the
   explicit tail bound (8.1), verifies $q_N<1$ and that the upper endpoint in (8.2) is
   negative and the lower endpoint in (8.3) is positive, and prints the certified interval
   $79/50\le\alpha_+\le1.59911521$.

The grid scans are corroboration only; no proof step relies on them. The proof uses only
the archived statements (A1)--(A4), the classical facts (C1)--(C4), and the displayed
interval-certified decimal bounds.

---

## 10. Scope, limitations, and open points

* The positivity proof reaches $\alpha=79/50=1.58$. The elementary min/max comparison of
  the first negative lobe fails above roughly $1.582$; further progress with this method
  would need a finer comparison of $L_\alpha(t)$ and the oscillatory term inside the lobe.
* The counterexample is certified at the rational $\alpha_*=1.59911521$, which is above
  the numerically reported threshold near $1.5991152063\ldots$; no claim is made about the
  exact threshold or about the conjectured sharp digits.
* Nothing is asserted about complex zeros of $E_{\alpha,2}$ or about $\alpha\ge2$.
* All statements are independent of any literature-priority claim; the known threshold
  value is mentioned only as positioning.

---

## 11. Provenance

* Member m7, swarm `smy52eqrp`, direction d3, Target P2.
* Archived inputs: `.ultramath/smy4zvbn2/m7/report.md` (identical content in
  `results/fractional_pde_findings_ii/swarm_smy4zvbn2_m7/report.md`), and
  `.ultramath/smy3j7b6h/m3/report.md` (via the archived citation chain);
  `results/fractional_pde_findings_humanized.tex`, Part II and
  "Provenance, verification and open edges"; `results/fractional_followup_findings_collected.tex`,
  Part II.
* Literature context (not used in proofs): Popov--Sedletskii (2011), Popov (2006),
  Diethelm--Usman (2026), Gorenflo--Kilbas--Mainardi--Rogosin (2020); detailed references
  in `sources.md`.
