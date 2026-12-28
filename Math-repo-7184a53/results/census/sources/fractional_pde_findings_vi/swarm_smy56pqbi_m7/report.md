# Unique transition parameter and exact zero count of `E_alpha(-x)` throughout `(71/50, 36/25)`

**Member:** `m7`, swarm `smy56pqbi`, direction `d1` (Mittag--Leffler
zero structure; completion of the open gap left by `smy550zgn/m2`).

**Files of this directory:** `report.md` (this file, complete proof),
`sources.md` (archived/classical/new separation), `verify.py`
(deterministic verification script), `verify_output.txt` (saved output
ending in `ALL CHECKS PASSED`).

---

## Scope and status

The accepted report `smy550zgn/m2` proved that `E_alpha(-x)` has exactly
one positive zero for `alpha in (4/3, 71/50]` and exactly three positive
zeros for `alpha in [36/25, 3/2]`, and explicitly left the gap

\[
\frac{71}{50}=1.42<\alpha<\frac{36}{25}=1.44
\]

unresolved. Here we settle the whole gap. There is a unique transition
parameter

\[
\alpha_*\in(1.422,\;1.423)
  =\left(\frac{711}{500},\frac{1423}{1000}\right),
\]

characterized by the maximum of the second-hump ratio `R` being `1`.
Below `alpha_*` there is one positive zero, above it there are three,
and at `alpha_*` the second-hump zero is a tangential double zero. No
choice of direction or numerical bracketing is left open; `alpha_*`
itself is not claimed in closed form.

No literature-priority claim is made. All archived inputs and all new
steps are listed explicitly in `sources.md`.

---

## 0. Main theorem

Let

\[
E_\alpha(z):=\sum_{k=0}^{\infty}\frac{z^k}{\Gamma(\alpha k+1)} .
\]

**Theorem 1.** There exists a unique
\(\alpha_*\in(1.422,1.423)\) with the following properties.

1. For every \(\alpha\in(71/50,\alpha_*)\), the function
   \(x\mapsto E_\alpha(-x)\) has exactly one positive zero
   \(x_1(\alpha)\). It is simple, and
   \[
   E_\alpha(-x)>0\quad(0\le x<x_1(\alpha)),\qquad
   E_\alpha(-x)<0\quad(x>x_1(\alpha)).
   \]

2. At \(\alpha=\alpha_*\), there are exactly two distinct positive
   zeros: one simple zero \(x_1(\alpha_*)>0\), and one zero
   \(x_*^{(\mathrm{tan})}>0\) of multiplicity two (a tangential zero in
   the second positive hump). Moreover
   \[
   E_{\alpha_*}(-x)>0\ (0\le x<x_1(\alpha_*)),\qquad
   E_{\alpha_*}(-x)<0\ \bigl(x_1(\alpha_*)<x,\ x\ne x_*^{(\mathrm{tan})}\bigr),
   \]
   and \(E_{\alpha_*}(-x_*^{(\mathrm{tan})})=0\).

3. For every \(\alpha\in(\alpha_*,36/25)\), there are exactly three
   positive zeros
   \[
   0<x_1(\alpha)<x_2(\alpha)<x_3(\alpha)<\infty,
   \]
   all simple, with sign pattern
   \[
   E_\alpha(-x)>0\ (0\le x<x_1),\quad
   E_\alpha(-x)<0\ (x_1<x<x_2),
   \]
   \[
   E_\alpha(-x)>0\ (x_2<x<x_3),\quad
   E_\alpha(-x)<0\ (x>x_3).
   \]

The parameter \(\alpha_*\) is uniquely characterized by
\(M(\alpha_*)=1\), where \(M(\alpha)=\max_{t\in(3t_0,5t_0)}R(\alpha,t)\)
is defined in (1.6) below.

---

## 1. Archived reduction to a one-variable ratio

Throughout this report \(1<\alpha<2\). Put

\[
t:=x^{1/\alpha},\qquad
\sigma:=\sin\frac{\pi}{\alpha},\qquad
c:=-\cos\frac{\pi}{\alpha},\qquad
t_0:=t_0(\alpha)=\frac{\pi}{2\sigma}.
\tag{1.1}
\]

We use the archived real integral representation (Part II, Lemma 3.1
of `results/fractional_pde_findings.tex`, reproduced as (1.2)--(1.5)
in `smy550zgn/m2`):

\[
E_\alpha(-t^\alpha)
 =\frac{2}{\alpha}e^{-ct}\cos(\sigma t)-n_\alpha(t),
\tag{1.2}
\]

where

\[
n_\alpha(t):=
\frac{|\sin(\pi\alpha)|}{\pi}
\int_0^\infty
\frac{\rho^{\alpha-1}e^{-t\rho}}
{\rho^{2\alpha}+2\rho^\alpha\cos(\pi\alpha)+1}\,d\rho>0.
\tag{1.3}
\]

With \(y=\rho^\alpha\),

\[
n_\alpha(t)=
\frac{|\sin(\pi\alpha)|}{\alpha\pi}
\int_0^\infty
\frac{e^{-t y^{1/\alpha}}}
{y^2+2y\cos(\pi\alpha)+1}\,dy .
\tag{1.4}
\]

Define

\[
B_\alpha(t):=\frac{2}{\alpha}e^{-ct}\cos(\sigma t),\qquad
A_\alpha(t):=\frac{2}{\alpha}e^{-ct},\qquad
R_\alpha(t):=\frac{B_\alpha(t)}{n_\alpha(t)} .
\tag{1.5}
\]

Then

\[
E_\alpha(-t^\alpha)=B_\alpha(t)-n_\alpha(t)
=n_\alpha(t)\bigl(R_\alpha(t)-1\bigr)
\quad\text{whenever }\cos(\sigma t)>0.
\tag{1.6}
\]

We also write

\[
M(\alpha):=\max_{t\in(3t_0(\alpha),\,5t_0(\alpha))}R_\alpha(t).
\tag{1.7}
\]

### Archived properties used as black boxes

The following are proved in `smy53rnyl/m1` and `smy550zgn/m2` and are
used without reproof.

* **(P1)** For every \(1<\alpha<2\), \(n_\alpha(t)>0\) and
  \(n_\alpha'(t)<0\) on \((0,\infty)\); furthermore
  \(M_{\alpha}(t):=-n_\alpha'(t)/n_\alpha(t)\) is strictly decreasing
  on \((0,\infty)\).

* **(P2)** On the first positive hump \((0,t_0(\alpha))\), there is a
  unique simple zero \(t_1=t_1(\alpha)\) of \(E_\alpha(-t^\alpha)\),
  with \(E>0\) on \([0,t_1)\) and \(E<0\) on \((t_1,t_0]\).
  Equivalently \(R_\alpha(t_1)=1\), \(R_\alpha'(t_1)<0\), and
  \(R_\alpha>1\) before \(t_1\), \(R_\alpha<1\) after \(t_1\) up to
  \(t_0\).

* **(P3)** On \([t_0,3t_0]\), \(\cos(\sigma t)\le 0\), hence
  \(E_\alpha(-t^\alpha)=-n_\alpha(t)+B_\alpha(t)\le -n_\alpha(t)<0\).

* **(P4) Unimodality on the second hump.**
  On \(I_2=(3t_0,5t_0)\), \(R_\alpha\) is strictly unimodal: it
  increases up to one unique critical point and then decreases, with
  \(R_\alpha\to0\) at both endpoints. Indeed
  \[
  (\log R_\alpha)'(t)
   =-c-\sigma\tan(\sigma t)+M_\alpha(t),
  \tag{1.8}
  \]
  and both terms on the right decrease strictly on \(I_2\). Thus, if
  \(M(\alpha)>1\), the level \(R=1\) is crossed exactly twice, both
  crossings simple; if \(M(\alpha)<1\), there is no crossing; if
  \(M(\alpha)=1\), there is one tangential double root.

* **(P5) Refined lower bound.** For \(1<\alpha<3/2\), with
  \(\theta=\pi\alpha-\pi\in(0,\pi/2)\) and
  \[
  K_\alpha:=\frac{\sin\theta\,\Gamma(\alpha)}{\pi},\qquad
  \gamma_\alpha:=\frac{\Gamma(3\alpha)}{\Gamma(\alpha)},
  \tag{1.9}
  \]
  one has
  \[
  n_\alpha(t)\ge L_\alpha(t):=K_\alpha t^{-\alpha}D_\alpha(t),
  \tag{1.10}
  \]
  \[
  D_\alpha(t):=1-\gamma_\alpha t^{-2\alpha}
   +2\cos\theta\,\frac{\Gamma(2\alpha)}{\Gamma(\alpha)}t^{-\alpha}
   -4\cos\theta\,\frac{\Gamma(4\alpha)}{\Gamma(\alpha)}t^{-3\alpha}.
  \tag{1.11}
  \]
  We also use the cruder consequence
  \[
  n_\alpha(t)\ge K_\alpha t^{-\alpha}
       \left(1-\gamma_\alpha t^{-2\alpha}\right),
  \tag{1.12}
  \]
  valid for every \(1<\alpha\le3/2\).

* **(P6) Tail-negativity criterion.** Let \(1<\alpha\le3/2\), \(T>0\),
  and suppose \(cT\ge\alpha\) and
  \[
  \Phi_T(\alpha):=
  \frac{\dfrac{2}{\alpha K_\alpha}e^{-cT}T^\alpha}
       {1-\gamma_\alpha T^{-2\alpha}}<1 ,
  \tag{1.13}
  \]
  with positive denominator. Then \(E_\alpha(-t^\alpha)<0\) for every
  \(t\ge T\).

Equation (1.12) is the extension to \(1<\alpha\le3/2\) of the archived
`m1` bound; (P6) is Lemma 3.2 of `smy550zgn/m2`. For \(T=5t_0\) it
will be certified below for the whole closed interval
\([1.42,1.44]\), so no third-hump discussion is needed.

---

## 2. Rigorous integral enclosure used in the finite certificates

All certificates in Section 4 use directed interval arithmetic
(`mpmath.iv`, outward rounding). To handle the integral (1.4) we use
the following explicit enclosure routine, implemented in
`verify.py` as `n_bounds(alpha,t)`.

Let

\[
Q_\alpha(y):=y^2-2\cos\theta\,y+1,\qquad \theta=\pi\alpha-\pi,
\tag{2.1}
\]
so that \(Q_\alpha(y)=(y-\cos\theta)^2+\sin^2\theta\).

### 2.1 The piece \(0\le y\le 1/2\)

For \(|y|<1\), the generating function of the Chebyshev polynomials of
the second kind gives

\[
\frac1{Q_\alpha(y)}
 =\sum_{k=0}^{\infty}U_k(\cos\theta)y^k,
 \qquad
 U_k(\cos\theta)=\frac{\sin((k+1)\theta)}{\sin\theta}.
\tag{2.2}
\]

Since \(|U_k(\cos\theta)|\le1/\sin\theta\), truncating after \(m=8\)
gives, for \(0\le y\le 1/2\),

\[
\left|\frac1{Q_\alpha(y)}-\sum_{k=0}^{8}U_k(\cos\theta)y^k\right|
 \le \frac{2}{\sin\theta}\,y^{9}.
\tag{2.3}
\]

For every real \(p>-1\), the substitution \(u=t y^{1/\alpha}\) gives

\[
\int_0^{1/2}y^p e^{-t y^{1/\alpha}}\,dy
 =\alpha t^{-\alpha(p+1)}
   \gamma\!\left(\alpha(p+1),\,t(1/2)^{1/\alpha}\right).
\tag{2.4}
\]

The lower incomplete gamma is evaluated rigorously from the positive
series

\[
\gamma(s,z)
 =z^s e^{-z}\sum_{n=0}^{\infty}
   \frac{z^n}{s(s+1)\cdots(s+n)},
\tag{2.5}
\]
whose tail is bounded geometrically in `verify.py`. Inserting (2.3)
and (2.4) for \(p=0,1,\ldots,9\) yields an interval enclosure of the
integral over \([0,1/2]\).

### 2.2 The piece \(y\ge 1/2\)

On \(y\ge1/2\), \(y-\cos\theta>0\) because \(\cos\theta<0.25<1/2\);
therefore \(Q_\alpha\) is strictly increasing there. Put

\[
F_{t,\alpha}(y):=e^{-t y^{1/\alpha}},\qquad
\beta=1/\alpha\in(0,1).
\tag{2.6}
\]

One has

\[
F''_{t,\alpha}(y)
 =F_{t,\alpha}(y)
  \left[\left(t\beta y^{\beta-1}\right)^2
        -t\beta(\beta-1)y^{\beta-2}\right]>0,
\tag{2.7}
\]
so \(F_{t,\alpha}\) is convex. For \(y_0<y_1\), the
Hermite--Hadamard inequality for convex functions gives

\[
(y_1-y_0)F\!\left(\frac{y_0+y_1}{2}\right)
 \le\int_{y_0}^{y_1}F_{t,\alpha}(y)\,dy
 \le\frac{y_1-y_0}{2}\bigl(F_{t,\alpha}(y_0)+F_{t,\alpha}(y_1)\bigr).
\tag{2.8}
\]

Together with \(1/Q(y_1)\le1/Q(y)\le1/Q(y_0)\) for
\(y_0\le y\le y_1\) and a fixed deterministic partition of
\([1/2,4]\) (130 cells on \([1/2,3/2]\), 24 on
\([3/2,5/2]\), 12 on \([5/2,4]\)), this encloses the integral
on \([1/2,4]\). For \(y\ge4\), a dyadic bound
\(\int_4^\infty F\le\sum_{k\ge0}4\cdot2^k
e^{-t(4\cdot2^k)^\beta}\) is summed with an explicit geometric
remainder.

Thus `verify.py` returns intervals \([n_-(\alpha,t),n_+(\alpha,t)]\)
provably containing \(n_\alpha(t)\). Its precision on the boxes used
below is about \(10^{-4}\) relative; for example, at
\(\alpha=1.422,\ t=3.705\,t_0\), it encloses
\(n_\alpha(t)\) by \([0.01678524,0.01678891]\), while the numerical
value is \(0.01678739\) (a corroboration check, not a proof input).

---

## 3. Strict monotonicity of the second-hump maximum in `alpha`

We work on the closed interval

\[
\alpha\in\left[\frac{71}{50},\frac{36}{25}\right]
        =[1.42,1.44].
\tag{3.1}
\]

### 3.1 Elementary certified bounds

The finite interval certificates in `verify.py` give the following
enclosures, uniform on (3.1):

* \(t_0(\alpha)\in[1.9175,\,1.9608]\subset(1.915,1.965)\).
* On \(t=q t_0(\alpha)\), \(q\in[3,5]\):
  \[
  D_\alpha(t)>0.95>0,\qquad
  \partial_t\log L_\alpha(t)<-0.14<0.
  \tag{3.2}
  \]
  Hence \(L_\alpha(t)\) is positive and strictly decreasing in \(t\)
  throughout the second hump, for every \(\alpha\in[1.42,1.44]\).
* With \(T=5t_0(\alpha)\),
  \[
  cT-\alpha>4.05>0,\qquad
  \Phi_T(\alpha)<0.55<1.
  \tag{3.3}
  \]
  In particular, (P6) gives \(E_\alpha(-t^\alpha)<0\) for all
  \(t\ge5t_0(\alpha)\).

Define the common interval

\[
T_{\mathrm c}:=[6.3,\;8.65].
\tag{3.4}
\]

Since \(t_0\in(1.915,1.965)\), one has, for every
\(\alpha\in[1.42,1.44]\),

\[
q:=\frac{t}{t_0(\alpha)}
 \in\left(\frac{6.3}{1.965},\,\frac{8.65}{1.915}\right)
 \subset(3.20,4.52)
\quad\text{for }t\in T_{\mathrm c}.
\tag{3.5}
\]

Also, the unique stationary point of \(t\mapsto B_\alpha(t)\) on
\((3t_0,5t_0)\) is

\[
q_B(\alpha)=5-\frac{2}{\alpha}\in(3.59,3.62).
\tag{3.6}
\]

Hence \(B_\alpha\) is increasing for \(q<q_B\) and decreasing for
\(q>q_B\).

### 3.2 Lemma: every second-hump maximum lies in `T_c`

**Lemma 3.1.** For every \(\alpha\in[1.42,1.44]\),

\[
\max_{t\in(3t_0(\alpha),5t_0(\alpha))}R_\alpha(t)
  =\max_{t\in T_{\mathrm c}}R_\alpha(t)
\quad\text{and}\quad
\max_{t\in T_{\mathrm c}}R_\alpha(t)>0.95 .
\tag{3.7}
\]

Moreover \(R_\alpha(t)<0.9\) whenever
\(t\in(3t_0,5t_0)\setminus T_{\mathrm c}\).

**Proof.** First, at \(q=3.7\),
\(t=3.7\,t_0(\alpha)\in[7.09,7.26]\subset T_{\mathrm c}\). Using the
integral upper bound \(n_+\) of Section 2 and the certified lower bound
for \(B_\alpha\), `verify.py` obtains

\[
R_\alpha(3.7t_0(\alpha))
 \ge \frac{B_{\alpha,-}(3.7t_0(\alpha))}
          {n_+(\alpha,3.7t_0(\alpha))}
 >0.962>0.95
\tag{3.8}
\]
uniformly for \(\alpha\in[1.42,1.44]\).

Now let \(t\in(3t_0,5t_0)\) and \(t\notin T_{\mathrm c}\).

* If \(t<6.3\), then \(q=t/t_0(\alpha)<6.3/1.915<3.3\). Since
  \(3.3<q_B(\alpha)\), \(B_\alpha(t)\le B_\alpha(3.3t_0(\alpha))\).
  Since \(L_\alpha\) is decreasing, \(L_\alpha(t)\ge
  L_\alpha(3.3t_0(\alpha))\). Using \(n_\alpha\ge L_\alpha\),
  \[
  R_\alpha(t)\le
  \frac{B_\alpha(3.3t_0(\alpha))}
       {L_\alpha(3.3t_0(\alpha))}
  <0.89 .
  \tag{3.9}
  \]
* If \(t>8.65\), then \(q=t/t_0(\alpha)>8.65/1.965>4.4\).
  Since \(4.4>q_B(\alpha)\), \(B_\alpha(t)\le
  B_\alpha(4.4t_0(\alpha))\), while
  \(L_\alpha(t)\ge L_\alpha(5t_0(\alpha))\). Hence
  \[
  R_\alpha(t)\le
  \frac{B_\alpha(4.4t_0(\alpha))}
       {L_\alpha(5t_0(\alpha))}
  <0.83 .
  \tag{3.10}
  \]

The two constants \(0.89\) and \(0.83\) are conservative truncations
of the certified bounds \(0.8819\ldots\) and \(0.8254\ldots\). They are
both \(<0.9\). Comparing (3.8)--(3.10) proves the claim. \(\square\)

### 3.3 Lemma: pointwise strict increase in `alpha` on `T_c`

**Lemma 3.2.** For every
\(\alpha\in[1.42,1.44]\) and \(t\in T_{\mathrm c}\),

\[
\frac{\partial}{\partial\alpha}R_\alpha(t)>0.
\tag{3.11}
\]

**Proof.** Since \(R_\alpha=B_\alpha/n_\alpha>0\) on \(T_{\mathrm c}\),
it suffices to show
\(\partial_\alpha\log B_\alpha-\partial_\alpha\log n_\alpha>0\).

#### (a) Growth of \(B_\alpha\) in `alpha`

Recall \(u=\pi/\alpha\), \(c=-\cos u\), \(\sigma=\sin u\). At fixed
\(t\),

\[
\partial_\alpha\log B_\alpha(t)
 =-\frac1\alpha
  +\frac{\pi\sigma t}{\alpha^2}
  -\frac{\pi c\,t}{\alpha^2}\tan(\sigma t).
\tag{3.12}
\]

On \(t\in T_{\mathrm c}\) one has \(q\in(3.20,4.52)\), so
\(\sigma t=q\pi/2\) and \(\cos(\sigma t)>0\). Direct directed
interval evaluation of (3.12) on a \(30\times30\) grid of
\((\alpha,t)\)-boxes gives

\[
\partial_\alpha\log B_\alpha(t)>2.13>2
\qquad(\alpha\in[1.42,1.44],\ t\in T_{\mathrm c}).
\tag{3.13}
\]

#### (b) Upper bound for `d/dalpha log n`

Write

\[
Q_\alpha(y)=y^2+2y\cos(\pi\alpha)+1,\qquad
I(\alpha,t):=\int_0^\infty
 \frac{e^{-t y^{1/\alpha}}}{Q_\alpha(y)}\,dy .
\tag{3.14}
\]

Then \(n_\alpha(t)=\dfrac{\sin\theta}{\alpha\pi}I(\alpha,t)\), and

\[
\frac{\partial_\alpha n_\alpha}{n_\alpha}
 =\pi\cot\theta-\frac1\alpha
   +\frac{1}{I}\int_0^\infty
   e^{-t y^{1/\alpha}}
   \left[
     \frac{t(\log y)y^{1/\alpha}}{\alpha^2 Q_\alpha(y)}
     -\frac{2\pi y\sin\theta}{Q_\alpha(y)^2}
   \right]dy .
\tag{3.15}
\]

For \(0<y\le1\), \(\log y\le0\), so both terms in brackets are
nonpositive. For \(y\ge1\), dropping the second (negative) term and
using \(Q_\alpha(y)\ge\sin^2\theta\), we obtain

\[
\frac{\partial_\alpha n_\alpha}{n_\alpha}
 \le
 p_{\max}+\frac{t}{\alpha^2\sin^2\theta}\,
 \frac{J(t)}{I(\alpha,t)},
\tag{3.16}
\]

where, with \(\beta=1/\alpha\in[0.69,0.71]\),

\[
p_{\max}:=\max_{\theta\in[0.42\pi,0.44\pi]}
  \left(\pi\cot\theta-\frac1\alpha\right)<0.103,
\qquad
J(t):=\int_1^\infty e^{-t y^\beta}(\log y)y^\beta\,dy .
\tag{3.17}
\]

Splitting \([1,\infty)=\bigcup_{k\ge0}[2^k,2^{k+1}]\) gives

\[
J(t)\le(\log2)\sum_{k=0}^{\infty}
 2^k(k+1)\,2^{(k+1)0.71}\,
 e^{-6.3\,2^{0.69 k}}
 <0.0024
\qquad(t\ge6.3).
\tag{3.18}
\]

The numerical constants in (3.17)--(3.18) are certified in `verify.py`
with interval arithmetic; the dyadic tail from \(k\ge9\) is below
\(10^{-100}\).

To bound \(I\) from below, use (1.12). On
\(\alpha\in[1.42,1.44]\), \(t\in[6.3,8.65]\), one has

\[
\sin\theta>0.9685,\quad
\Gamma(\alpha)>0.885,\quad
t^{-\alpha}\ge 8.65^{-1.44}>0.0447,
\quad
\gamma_\alpha t^{-2\alpha}<0.052 .
\tag{3.19}
\]

Thus
\[
n_\alpha(t)\ge
\frac{0.9685\cdot0.885}{\pi}
  \cdot 8.65^{-1.44}\cdot(1-0.052)
 >0.0109,
\tag{3.20}
\]
and since \(I=\alpha\pi n/\sin\theta\ge1.42\pi n\),

\[
I(\alpha,t)>0.049 .
\tag{3.21}
\]

Finally,
\(t/(\alpha^2\sin^2\theta)
 \le 8.65/(1.42^2\cdot0.9685^2)<4.58\).
Combining this with (3.17), (3.18), (3.21),

\[
\frac{\partial_\alpha n_\alpha}{n_\alpha}
 \le0.103+\frac{4.58\cdot0.0024}{0.049}
 <0.103+0.225<0.4 .
\tag{3.22}
\]

The sharper certified bound is \(0.3144\ldots<0.4\). From (3.13) and
(3.22),

\[
\partial_\alpha\log R_\alpha(t)
 = \partial_\alpha\log B_\alpha(t)
  -\partial_\alpha\log n_\alpha(t)
 >2-0.4>0 .
\tag{3.23}
\]

This proves (3.11). \(\square\)

### 3.4 Corollary: strict increase and continuity of `M`

**Corollary 3.3.** The function
\(M(\alpha)=\max_{t\in(3t_0,5t_0)}R_\alpha(t)\) is continuous and
strictly increasing on \([1.42,1.44]\).

**Proof.** By Lemma 3.1, the maximum is attained in the compact
interval \(T_{\mathrm c}\). Since \((\alpha,t)\mapsto R_\alpha(t)\)
is continuous and positive on \([1.42,1.44]\times T_{\mathrm c}\),
Berge's maximum theorem (or compactness plus uniform continuity) shows
that \(M\) is continuous.

Let \(1.42\le\alpha_1<\alpha_2\le1.44\), and let \(t_1\in T_{\mathrm c}\)
be a maximizer for \(R_{\alpha_1}\). By Lemma 3.2,
\(R_\alpha(t_1)\) is strictly increasing in \(\alpha\) on
\([1.42,1.44]\), hence

\[
M(\alpha_2)\ge R_{\alpha_2}(t_1)>R_{\alpha_1}(t_1)=M(\alpha_1).
\tag{3.24}
\]

Thus \(M\) is strictly increasing. \(\square\)

---

## 4. The unique threshold and its numerical bracket

### 4.1 Finite certificate `M(1.422)<1`

Let \(\alpha_0=1.422=711/500\). On a cell
\([q_L,q_R]\subset[3,5]\), with \(q=t/t_0(\alpha)\), we have:

* \(B_\alpha(qt_0(\alpha))\le B_+(\text{cell})\): this is the maximum
  at the left endpoint if \(q_L\ge q_B(\alpha)\), at the right
  endpoint if \(q_R\le q_B(\alpha)\), and the explicit stationary
  value \(B_{\max}(\alpha)=\frac2\alpha\sigma e^{-ct_\ast}\),
  \(t_\ast=(3\pi/2+\phi)/\sigma\), \(\phi=\pi(1-1/\alpha)\), if the
  cell contains \(q_B(\alpha)\).
* \(n_\alpha(qt_0(\alpha))\ge n_-(q_Rt_0(\alpha))\) because
  \(n_\alpha\) is strictly decreasing in \(t\) by (P1).

Thus on any cell,

\[
\max_{q\in[q_L,q_R]}
 R_\alpha(qt_0(\alpha))
 \le
 \frac{B_+(\text{cell})}
      {n_-(\alpha,q_Rt_0(\alpha))}.
\tag{4.1}
\]

When the cheaper archived lower bound \(L_\alpha\) already makes the
right-hand side \(<0.995\), no integral evaluation is needed. Otherwise
`verify.py` evaluates the rigorous enclosure \(n_-\) and bisects any
cell for which the bound in (4.1) is not yet \(<1\). Starting from 40
cells of width \(0.05\) on \([3,5]\), the adaptive procedure accepts
all cells at depth at most \(3\), using 37 integral evaluations and 55
accepted leaf cells, with largest accepted cell envelope

\[
0.99991039\ldots<1 .
\tag{4.2}
\]

Consequently

\[
M(1.422)<1.
\tag{4.3}
\]

(For corroboration, direct high-precision quadrature gives
\(M(1.422)\approx0.99740\); this number is not used in the proof.)

### 4.2 Finite certificate `M(1.423)>1`

At \(\alpha_1=1.423=1423/1000\), take \(t=3.7\,t_0(\alpha_1)\).
Using the certified integral upper bound \(n_+\) and the lower
enclosure of \(B\), `verify.py` obtains

\[
R_{1.423}(3.7t_0(1.423))
 \ge
 \frac{B_{1.423,-}(3.7t_0)}
      {n_+(1.423,3.7t_0)}
 =1.01093366\ldots>1.01>1 .
\tag{4.4}
\]

Hence \(M(1.423)>1\). Together with (4.3), Corollary 3.3 gives:

**Corollary 4.1 (unique transition parameter).** There is a unique
\(\alpha_*\in(1.422,1.423)\) such that

\[
M(\alpha)<1\ (\alpha<\alpha_*),\qquad
M(\alpha_*)=1,\qquad
M(\alpha)>1\ (\alpha>\alpha_*).
\tag{4.5}
\]

Numerically (not part of the proof) \(\alpha_*\approx1.4221907\).

---

## 5. Proof of Theorem 1

Fix \(\alpha\in(71/50,36/25)= (1.42,1.44)\).

### Step 1: First hump and the gap

By (P2), there is exactly one simple zero
\(t_1(\alpha)\in(0,t_0(\alpha))\) in the first hump, and the sign of
\(E_\alpha(-t^\alpha)\) is \(+\) before \(t_1\) and \(-\) after it up
to \(t_0\). By (P3), \(E_\alpha(-t^\alpha)<0\) on
\([t_0(\alpha),3t_0(\alpha)]\).

### Step 2: The second hump

On \(I_2=(3t_0,5t_0)\), \(B_\alpha>0\), \(n_\alpha>0\), and
\(E_\alpha(-t^\alpha)=n_\alpha(t)(R_\alpha(t)-1)\). By (P4),

* if \(M(\alpha)<1\), there is no zero in \(I_2\);
* if \(M(\alpha)>1\), there are exactly two simple zeros in \(I_2\),
  with sign \(-\), then \(+\), then \(-\);
* if \(M(\alpha)=1\), there is one point \(t_*\in I_2\) with
  \(R_\alpha(t_*)=1\) and \(R_\alpha(t)<1\) elsewhere in \(I_2\).
  Because \((\log R_\alpha)'\) is strictly decreasing and vanishes at
  \(t_*\), one has \((\log R_\alpha)''(t_*)<0\), hence
  \(R_\alpha(t)-1<c(t-t_*)^2\) near \(t_*\); in the \(t\)-variable
  this is a zero of exact multiplicity two. Since \(t=x^{1/\alpha}\)
  is a smooth diffeomorphism with nonvanishing derivative, the
  multiplicity in \(x\) is also two.

In view of (4.5), these three alternatives correspond respectively to
\(\alpha<\alpha_*\), \(\alpha>\alpha_*\), and \(\alpha=\alpha_*\).

### Step 3: The whole tail `t >= 5 t_0`

By (3.3), the hypotheses of (P6) hold with \(T=5t_0(\alpha)\):
\(cT\ge\alpha\) and \(\Phi_T(\alpha)<0.55<1\). Therefore

\[
E_\alpha(-t^\alpha)<0
\qquad\text{for every }t\ge5t_0(\alpha).
\tag{5.1}
\]

Thus there are no zeros after the second hump, including all later
positive humps of \(\cos(\sigma t)\).

### Step 4: Conclusion in the `x` variable

Combining Steps 1--3:

* For \(\alpha<\alpha_*\): only \(t_1\) is a zero, simple, with sign
  \(+\) on \([0,t_1)\) and \(-\) on \((t_1,\infty)\).
* For \(\alpha=\alpha_*\): the zeros are the simple \(t_1\) and the
  double tangential zero \(t_*\); the function is negative on
  \((t_1,\infty)\setminus\{t_*\}\) and vanishes at \(t_*\).
* For \(\alpha>\alpha_*\): the zeros are
  \(t_1<t_2<t_3\), all simple, with sign pattern
  \(+,-,+,-\); here \(t_2,t_3\in I_2\) are the two level-\(R=1\)
  crossings.

Since \(x\mapsto t=x^{1/\alpha}\) is a strictly increasing smooth
bijection of \((0,\infty)\) onto itself with nonvanishing derivative,
the same zero counts, multiplicities and sign patterns hold for
\(x\mapsto E_\alpha(-x)\). This proves all three parts of Theorem 1.
\(\square\)

---

## 6. Numerical corroboration (not part of the proof)

The deterministic script `verify.py` additionally records the
following high-precision numerical values as sanity checks; they are
not used as proof substitutes:

* \(R(1.422,3.705\,t_0)\approx0.99739980<1\),
  while \(R(1.423,3.7\,t_0)\approx1.01102578>1\).
* The unique root of \(M(\alpha)=1\) is numerically
  \(\alpha_*\approx1.42219069\).
* At \(\alpha=1.422\), direct zero search finds one positive zero;
  at \(\alpha=1.423\), three positive zeros. At the threshold, the
  second-hump maximum is tangent to the level \(1\).

The only computational inputs to the proof itself are the finite
directed-interval certificates listed in Sections 3--4 and produced
in `verify_output.txt`.

---

## 7. Limitations and what is not claimed

* The threshold parameter \(\alpha_*\) is not expressed in closed
  form; the theorem gives its characterization \(M(\alpha_*)=1\), its
  rationality-style bracket \(1.422<\alpha_*<1.423\), and the exact
  zero count on both sides and at the threshold.
* Monotonicity of the individual zero locations
  \(x_1(\alpha),x_2(\alpha),x_3(\alpha)\) in \(\alpha\) is not
  asserted here (only monotonicity of the second-hump maximum
  \(M(\alpha)\) and of the resulting zero-pair existence).
* No zero count is claimed outside \(\alpha\in(71/50,36/25)\); the
  adjacent closed intervals were already settled in `smy550zgn/m2`
  and are only used as archived inputs.
* Nothing is claimed about complex zeros of \(E_\alpha\), about other
  Mittag--Leffler parameter families, or about literature priority.
* The finite interval certificates are computer-assisted; the
  analytic reductions (monotonicity in \(\alpha\), location of the
  maximum, multiplicity and tail argument) are proved above without
  computer assistance.
