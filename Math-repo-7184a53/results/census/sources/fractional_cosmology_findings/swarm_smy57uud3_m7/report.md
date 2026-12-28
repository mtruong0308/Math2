# FLRW rigidity and bounce obstruction for the proper-time Caputo Raychaudhuri model

**Member:** m7 (swarm `smy57uud3`, direction `d6`)  
**Status:** one narrow, self-contained theorem package (rigidity classification, exact resolvent, quantitative defect/bounce bound) with deterministic verification. No literature-priority claim is made.

---

## Abstract

We study the proper-time Caputo Raychaudhuri model of Part II of the archived
fractional-general-relativity findings volume,
$$
{}^C D_{t_0+}^{\alpha}\theta
 =\ell^{\,1-\alpha}\Bigl(-\frac{\theta^2}{3}
   -2\sigma_{\mu\nu}\sigma^{\mu\nu}
   +2\omega_{\mu\nu}\omega^{\mu\nu}
   -R_{\mu\nu}u^\mu u^\nu\Bigr),
\qquad 0<\alpha\le 1,\ \ell>0,
\tag{1}
$$
on a spatially flat, closed or open FLRW spacetime, for its comoving timelike
congruence.  For every $0<\alpha<1$ and every $\ell>0$ the model is
**rigid**: the only $C^2$ FLRW histories on any interval
$[t_0,t_0+T]$ with the Caputo derivative anchored at the initial time $t_0$ are
$$
a(t)=a(t_0)\,e^{H_0(t-t_0)},\qquad H_0\in\mathbb R\ \text{constant}.
\tag{2}
$$
Thus the only solutions are exponential (de Sitter-type; de Sitter itself in
the spatially flat case) or static FLRW.  In particular there is no
matter- or radiation-dominated FLRW history, no finite-time big bang or
crunch, no recollapse, and no non-degenerate bounce.  Under the timelike
Ricci condition $R_{\mu\nu}u^\mu u^\nu\ge 0$ only the static solution
$H_0=0$ survives.

The proof is an elementary but sharp Volterra-operator fact: after the exact
FLRW reduction, the model is equivalent to
$$
I_{t_0+}^{\beta}f=\ell^{\beta}f,\qquad
\beta=1-\alpha\in(0,1),\qquad f=\dot H,
\tag{3}
$$
and the Riemann--Liouville operator $I^\beta$ has no nonzero
eigenvalue $\ell^\beta>0$ on $C[0,T]$.  Iterating (3) gives
$|f(t)|\le \|f\|_\infty (T/\ell)^{n\beta}/\Gamma(n\beta+1)\to0$.
We also prove the exact resolvent series
$(I^\beta-\ell^\beta)^{-1}=-\sum_{n\ge0}\ell^{-(n+1)\beta}I^{n\beta}$
with explicit norm bound
$\|(I^\beta-\ell^\beta)^{-1}\|\le
 \ell^{-\beta}E_\beta((T/\ell)^\beta)$, where
$E_\beta(z)=\sum_{n\ge0}z^n/\Gamma(n\beta+1)$ is the Mittag--Leffler
function.  Consequently any departure from de Sitter expansion is
quantitatively controlled by the FLRW Raychaudhuri defect $g$:
$$
\|g\|_\infty\ \ge\
 \frac{\ell^\beta}{E_\beta((T/\ell)^\beta)}\,\|\dot H\|_\infty ,
\tag{4}
$$
so a bounce $H(t_b)=0$, $\dot H(t_b)=v>0$ requires
$\|g\|_\infty\ge \ell^\beta v/E_\beta((T/\ell)^\beta)>0$
(and $g(t_b)=-\ell^\beta v$ exactly when $t_b=t_0$).  In particular the
exact model ($g=0$) forbids bounces.

---

## 1. Definitions and archived input

We use units $c=1$ and signature $(-,+,+,+)$ as in the archived volume.  For
$f\in C^1([t_0,t_0+T])$ and $0<\alpha<1$, the Caputo derivative anchored at
$t_0$ is
$$
{}^C D_{t_0+}^{\alpha}f(t)
 =\frac{1}{\Gamma(1-\alpha)}
   \int_{t_0}^{t}(t-s)^{-\alpha}f'(s)\,ds ,
\tag{5}
$$
and for $\beta>0$ the Riemann--Liouville integral is
$$
(I_{t_0+}^{\beta}f)(t)
 =\frac{1}{\Gamma(\beta)}
   \int_{t_0}^{t}(t-s)^{\beta-1}f(s)\,ds ,
\qquad I_{t_0+}^{0}f=f .
\tag{6}
$$
For $0<\alpha<1$ and $f\in C^1$ one has the standard identity
$$
{}^C D_{t_0+}^{\alpha}f=I_{t_0+}^{1-\alpha}f'.
\tag{7}
$$
These definitions and (1) are imported from Part II of
`results/fractional_general_relativity_findings.tex` (Definition 1.1,
Definition 1.2, equation `(p2:eq:fracray)`); they are not new.

Consider a FLRW metric with arbitrary spatial curvature $k\in\{0,+1,-1\}$,
$$
ds^2=-dt^2+a(t)^2\left(\frac{dr^2}{1-kr^2}+r^2d\Omega^2\right),
\qquad a(t)>0 .
\tag{8}
$$
For the comoving congruence $u=\partial_t$, cosmic time is proper time and
the kinematic invariants are
$$
\theta=3H,\qquad H=\frac{\dot a}{a},\qquad
\sigma_{\mu\nu}=0,\qquad \omega_{\mu\nu}=0,
\tag{9}
$$
while the Ricci focusing is, independently of $k$,
$$
R_{\mu\nu}u^\mu u^\nu=R_{00}=-\frac{3\ddot a}{a}
 =-3\bigl(\dot H+H^2\bigr).
\tag{10}
$$
Equation (1) is the kinematic fractional Raychaudhuri model of Part II.  It
is not derived here from a covariant action and no such derivation is
claimed.

---

## 2. The Volterra rigidity lemma

### Lemma 1 (trivial kernel of $I^\beta-\lambda$)

Let $0<\beta<1$, $T>0$, $\lambda>0$, and let $f\in C([0,T])$ satisfy
$$
f(t)=\lambda\,(I_{0+}^{\beta}f)(t)\qquad\text{for }0\le t\le T .
\tag{11}
$$
Then $f\equiv0$ on $[0,T]$.

**Proof.**  Iterating (11) and using the semigroup property
$I^\beta I^\gamma=I^{\beta+\gamma}$ gives
$$
f=\lambda^n I_{0+}^{n\beta}f,\qquad n=1,2,\dots
\tag{12}
$$
For $n\beta>0$,
$$
|(I_{0+}^{n\beta}f)(t)|
 \le \frac{\|f\|_\infty}{\Gamma(n\beta)}
   \int_0^t(t-s)^{n\beta-1}\,ds
 =\|f\|_\infty\,\frac{t^{n\beta}}{\Gamma(n\beta+1)} .
\tag{13}
$$
Hence for all $t\in[0,T]$,
$$
|f(t)|\le \|f\|_\infty\,
 \frac{(\lambda T^\beta)^n}{\Gamma(n\beta+1)} .
\tag{14}
$$
By Stirling's formula $\log\Gamma(n\beta+1)
 =n\beta\log(n\beta)-n\beta+O(\log n)$, so the denominator grows faster
than any fixed exponential $(\lambda T^\beta)^n$; the right side of (14)
tends to $0$.  Therefore $f(t)=0$ for every $t\in[0,T]$. $\square$

### Lemma 2 (operator norm of $I^{n\beta}$)

For every $n\ge1$ and $f\in C([0,T])$,
$$
\|I_{0+}^{n\beta}f\|_\infty
 \le \frac{T^{n\beta}}{\Gamma(n\beta+1)}\|f\|_\infty .
\tag{15}
$$
**Proof.**  This is the estimate (13) with $t\le T$. $\square$

---

## 3. Main theorem: FLRW rigidity

### Theorem 1 (classification of FLRW solutions of the model)

Let $0<\alpha<1$, $\beta=1-\alpha$, $\ell>0$, $t_0\in\mathbb R$, $T>0$.
Let $a\in C^2([t_0,t_0+T])$ with $a>0$ and put $H=\dot a/a$.  Suppose the
comoving congruence of the FLRW metric (8) (for any $k\in\{0,+1,-1\}$)
satisfies the fractional Raychaudhuri equation (1) on
$[t_0,t_0+T]$, with the Caputo derivative anchored at $t_0$.  Then

1. $H$ is constant on $[t_0,t_0+T]$:
   $$
   H(t)=H_0:=H(t_0),\qquad
   a(t)=a(t_0)\,e^{H_0(t-t_0)} .
   \tag{16}
   $$
2. Conversely, for every $H_0\in\mathbb R$ and every $a_0>0$,
   $a(t)=a_0e^{H_0(t-t_0)}$ satisfies (1) and (8)--(10).
3. If in addition the timelike Ricci condition
   $R_{\mu\nu}u^\mu u^\nu\ge0$ holds on $[t_0,t_0+T]$, then $H_0=0$,
   i.e. $a$ is constant (static FLRW; Minkowski when also $k=0$).

**Proof.**  Assume (1).  By (9)--(10), $\theta=3H$ and
$R_{00}=-3(\dot H+H^2)$.  Linearity of the Caputo derivative gives
$$
{}^C D_{t_0+}^{\alpha}\theta=3\,{}^C D_{t_0+}^{\alpha}H,
$$
and therefore (1) becomes
$$
3\,{}^C D_{t_0+}^{\alpha}H
 =\ell^{\,1-\alpha}\Bigl[-3H^2+3(\dot H+H^2)\Bigr]
 =3\ell^{\,1-\alpha}\dot H .
$$
Since $1-\alpha=\beta$,
$$
{}^C D_{t_0+}^{\alpha}H=\ell^{\beta}\dot H .
\tag{17}
$$
By (7), ${}^C D_{t_0+}^{\alpha}H=I_{t_0+}^{\beta}\dot H$, so with
$f:=\dot H\in C^0([t_0,t_0+T])$,
$$
I_{t_0+}^{\beta}f=\ell^{\beta}f
 \quad\Longleftrightarrow\quad
 f=\ell^{-\beta}I_{t_0+}^{\beta}f .
\tag{18}
$$
After shifting $t\mapsto t-t_0$, Lemma 1 with
$\lambda=\ell^{-\beta}>0$ gives $f\equiv0$ on $[t_0,t_0+T]$.  Hence
$\dot H=0$ and $H=H_0$ is constant, proving (16).

For the converse, if $H\equiv H_0$, then $\theta=3H_0$ is constant, so
${}^C D_{t_0+}^{\alpha}\theta=0$, and
$R_{00}=-3H_0^2$.  Thus the right side of (1) is
$\ell^{1-\alpha}(-3H_0^2+3H_0^2)=0$, so (1) holds.

Finally, if $R_{00}\ge0$, then (10) and $\dot H=0$ give
$0\le R_{00}=-3H_0^2\le0$, so $H_0=0$. $\square$

### Corollary 1 (no big bang, crunch, recollapse or bounce)

Under the hypotheses of Theorem 1:

1. $a(t)=a(t_0)e^{H_0(t-t_0)}>0$ on the whole interval; in the maximal
   smooth FLRW domain $a$ never vanishes at finite time.  Hence there is
   no finite-time big-bang or big-crunch singularity.
2. If $\theta(t_0)<0$ (initially converging congruence) or
   $\theta(t_0)>0$ (initially expanding), then the sign of $H$ never
   changes; there is no recollapse and no turnaround.
3. There is no non-degenerate bounce: if $H(t_b)=0$ and $a(t_b)>0$ at some
   $t_b$, then $H\equiv0$ and $\dot H(t_b)=0$; the scale factor is static.

**Proof.**  These are immediate from (16).  For the bounce statement,
$H(t_b)=0$ means $H_0=0$, hence $\dot H\equiv0$. $\square$

**Remark 1 (comparison with archived finite-time focusing).**  Part II,
Theorem 4.2 of the archived volume assumes an initially converging
congruence ($\theta_0<0$) with $R_{\mu\nu}u^\mu u^\nu\ge0$ and proves
finite-time blow-up of the scalar equation (1) when $R_{00}$ is treated
as an external nonnegative coefficient.  Theorem 1 shows that such a
blow-up solution cannot be realized by an FLRW metric: for an FLRW
congruence $R_{00}=-3(\dot H+H^2)$ is tied to $H$, and the only FLRW
solutions of (1) have $\dot H=0$ and therefore $R_{00}=-3H_0^2\le0$.
Thus, on FLRW, the hypotheses of the archived focusing theorem and the
fractional Raychaudhuri equation with its geometric Ricci term are
mutually exclusive unless $H_0=0$.  There is no contradiction: the two
statements concern different classes of data.

**Remark 2 (comparison with the archived constant-scalar threshold).**
The accepted follow-up `smy54b9w9/m4` classified (1) when
$S^2=\sigma_{\mu\nu}\sigma^{\mu\nu}$,
$W^2=\omega_{\mu\nu}\omega^{\mu\nu}$ and
$K=\ell^2R_{\mu\nu}u^\mu u^\nu$ are constants, and found the stationary
solution $\theta\equiv\theta_0$ at the threshold $C=u_0^2$.  In FLRW,
$K=-3\ell^2(\dot H+H^2)$ is not constant for a general history; Theorem 1
shows that nevertheless every FLRW solution has constant
$K=-3\ell^2H_0^2$ and is precisely such a stationary solution (for
$H_0<0$, the initially converging stationary case of that theorem; for
$H_0>0$, its expanding counterpart).  We do not assume constant $K$.

**Remark 3 (sharpness at $\alpha\to1$).**  At $\alpha=1$ one has
$\beta=0$, $I^0=\mathrm{Id}$ and $\ell^0=1$, so (18) is the identity
$f=f$: every $C^2$ FLRW history satisfies the classical Raychaudhuri
identity (10), including the dust history $H=2/(3t)$.  Thus the rigidity
is a genuinely fractional nonlocal effect and is sharp at $\alpha=1$;
the inverse norm blow-up in Theorem 2 below is consistent with this
singular limit.

---

## 4. Exact resolvent and quantitative defect bound

### Theorem 2 (resolvent of $I^\beta-\ell^\beta$)

Let $0<\beta<1$, $\ell>0$, $T>0$.  For every $g\in C([0,T])$, the equation
$$
(I_{0+}^{\beta}-\ell^\beta\,\mathrm{Id})f=g
\tag{19}
$$
has a unique solution $f\in C([0,T])$, given by the absolutely and
uniformly convergent series
$$
f(t)=-\sum_{n=0}^{\infty}\ell^{-(n+1)\beta}
       (I_{0+}^{n\beta}g)(t),
\qquad I_{0+}^{0}g=g ,
\tag{20}
$$
and it obeys the explicit norm bound
$$
\|f\|_\infty
 \le \ell^{-\beta}E_\beta\!\left((T/\ell)^\beta\right)\|g\|_\infty ,
\qquad
E_\beta(z):=\sum_{n=0}^{\infty}\frac{z^n}{\Gamma(n\beta+1)} .
\tag{21}
$$

**Proof.**  Set
$$
f_N:=-\sum_{n=0}^{N}\ell^{-(n+1)\beta}I_{0+}^{n\beta}g .
\tag{22}
$$
Using $I^\beta I^{n\beta}=I^{(n+1)\beta}$,
$$
\begin{aligned}
(I^\beta-\ell^\beta\mathrm{Id})f_N
 &=-\sum_{n=0}^{N}\ell^{-(n+1)\beta}I^{(n+1)\beta}g
   +\sum_{n=0}^{N}\ell^{-n\beta}I^{n\beta}g \\
 &=g-\ell^{-(N+1)\beta}I^{(N+1)\beta}g .
\end{aligned}
\tag{23}
$$
By Lemma 2,
$$
\left\|\ell^{-(N+1)\beta}I^{(N+1)\beta}g\right\|_\infty
 \le \frac{(T/\ell)^{(N+1)\beta}}{\Gamma((N+1)\beta+1)}
     \|g\|_\infty \longrightarrow0
\tag{24}
$$
by Stirling's formula.  Moreover, by Lemma 2 again,
$$
\sum_{n=0}^{\infty}
 \left\|\ell^{-(n+1)\beta}I^{n\beta}g\right\|_\infty
 \le \ell^{-\beta}
 \sum_{n=0}^{\infty}\frac{(T/\ell)^{n\beta}}{\Gamma(n\beta+1)}
 \|g\|_\infty
 =\ell^{-\beta}E_\beta\!\left((T/\ell)^\beta\right)\|g\|_\infty<\infty ,
\tag{25}
$$
because $E_\beta$ is an entire function of order $1/\beta<\infty$.  Hence
the series (20) converges absolutely and uniformly to some
$f\in C([0,T])$, and $f_N\to f$ uniformly.  Continuity of
$I^\beta-\ell^\beta\mathrm{Id}$ on $C([0,T])$ together with (23)--(24)
gives (19).  Uniqueness follows from Lemma 1: if
$(I^\beta-\ell^\beta)f=0$, then $f=\ell^{-\beta}I^\beta f$ with
$\lambda=\ell^{-\beta}>0$, hence $f=0$.  The bound (21) is exactly (25).
$\square$

### Definition (FLRW Raychaudhuri defect)

For $H\in C^1([t_0,t_0+T])$ define
$$
g(t):={}^C D_{t_0+}^{\alpha}H(t)-\ell^{\,1-\alpha}\dot H(t)
    =I_{t_0+}^{\beta}\dot H(t)-\ell^\beta\dot H(t).
\tag{26}
$$
Equivalently, if $H$ and a prescribed Ricci term $R_{00}$ satisfy (1) with
$\theta=3H$, then
$$
{}^C D_{t_0+}^{\alpha}H
 =\ell^\beta\!\left(-H^2-\frac{R_{00}}{3}\right),
\tag{27}
$$
and therefore
$$
g(t)
 =-\frac{\ell^\beta}{3}
   \Bigl(R_{00}+3H^2+3\dot H\Bigr)
 =-\frac{\ell^\beta}{3}
   \bigl(R_{00}-R_{00}^{\rm geom}\bigr),
\qquad
R_{00}^{\rm geom}:=-3(\dot H+H^2).
\tag{28}
$$
So $g$ measures exactly the mismatch between the prescribed Ricci
focusing and the FLRW geometry; $g\equiv0$ is equivalent to (17), hence
by Lemma 1 to $\dot H\equiv0$.  Equivalently, for any prescribed FLRW
history $H$ the Ricci term required by (1) is
$$
R_{00}^{\rm eff}(t)=-3H(t)^2
 -\frac{3}{\ell^{\beta}}\,(I_{t_0+}^{\beta}\dot H)(t),
\tag{28b}
$$
which coincides with $R_{00}^{\rm geom}$ if and only if $\dot H\equiv0$.

### Corollary 2 (defect and bounce bounds)

Let $H\in C^1([t_0,t_0+T])$ and let $g$ be as in (26).  Then
$$
\dot H(t)=-\sum_{n=0}^{\infty}\ell^{-(n+1)\beta}
 \bigl(I_{t_0+}^{n\beta}g\bigr)(t),
\qquad
\|\dot H\|_\infty
 \le \ell^{-\beta}E_\beta\!\left((T/\ell)^\beta\right)\|g\|_\infty .
\tag{29}
$$
In particular:

1. $g\equiv0$ if and only if $\dot H\equiv0$.
2. If $H(t_b)=0$ and $\dot H(t_b)=v>0$ (a bounce at $t_b$), then
   $$
   \|g\|_\infty\ \ge\ 
   \frac{\ell^\beta\,v}{E_\beta\!\left((T/\ell)^\beta\right)}>0 .
   \tag{30}
   $$
   If $t_b=t_0$, then additionally $g(t_0)=-\ell^\beta v$ exactly.
3. For a prescribed Ricci term $R_{00}$ satisfying (27), a bounce with
   slope $v>0$ requires
   $\|R_{00}-R_{00}^{\rm geom}\|_\infty
    \ge 3v/E_\beta((T/\ell)^\beta)$.

**Proof.**  Equation (19) with $f=\dot H$ and $g$ as in (26) gives (29)
by Theorem 2.  If $g\equiv0$, then Lemma 1 gives $\dot H=0$; the converse
is immediate.  For (30), take the supremum of $|\dot H|$ in (29) and use
$\|\dot H\|_\infty\ge|\dot H(t_b)|=v$.  At $t_b=t_0$,
$I_{t_0+}^{\beta}\dot H(t_0)=0$ because $\beta>0$ and $\dot H$ is
continuous, so $g(t_0)=-\ell^\beta\dot H(t_0)=-\ell^\beta v$.  Item 3
follows from (28). $\square$

**Remark 4 (interpretation).**  Corollary 2 does not merely say that
exact FLRW solutions are rigid: it quantifies how far a given FLRW history
is from solving the model.  For example, for $H(t)=vt$ (a bounce at the
anchor with slope $v>0$) one has
$g(t)=v\,t^\beta/\Gamma(\beta+1)-\ell^\beta v$ and
$\|g\|_\infty\ge\ell^\beta v$.  For the classical dust history
$H(t)=2/(3t)$ on $[1,1.5]$ with $\beta=0.4$, $\ell=1.2$, direct
quadrature gives $\|g\|_\infty\approx0.717$, while the bound (29) is
satisfied with ratio $\approx0.336$.  The exact model has no such
histories.

---

## 5. Scope, limitations and what is not claimed

1. **Model.**  The result concerns the archived proper-time Caputo
   Raychaudhuri model (1) with $0<\alpha<1$ and a fixed scale $\ell>0$.
   It is a kinematic model; no generally covariant nonlocal action or
   modified Einstein equation is constructed or claimed.  In particular,
   no statement is made about the variational Caputo--FLRW dust model of
   Part IV of the archived volume (a different model) or about
   fractional Friedmann-constraint models, which are separate directions.
2. **Order range.**  Only $0<\alpha<1$ is treated (the range of the
   archived definition).  Orders $\alpha\ge1$ and variable-order
   operators are not analyzed; at $\alpha=1$ the reduction degenerates to
   an identity (Remark 3).
3. **Spacetime class.**  Only spatially homogeneous, isotropic FLRW
   metrics with $a\in C^2$, $a>0$, and the comoving congruence are
   treated.  Anisotropic Bianchi models, inhomogeneous metrics, rotating
   congruences and non-comoving observers are outside scope.  In
   particular, rotation/shear thresholds of the accepted report
   `smy54b9w9/m4` are not reproved or extended outside the FLRW subclass.
4. **Anchor.**  The Caputo derivative is anchored at the initial time
   $t_0$ of the considered interval, as in the archived initial-value
   formulation.  A different anchor can change the equation; no
   anchor-independent statement is claimed.
5. **Regularity.**  Classical $C^2$ scale factors with $H\in C^1$ are
   assumed.  Distributional solutions, weak solutions and solutions with
   a singular initial Big Bang ($a(t_0)=0$ or $H(t_0)$ infinite) are not
   analyzed.  On any smooth positive interval, however, the classification
   is complete and rules out finite-time singularities inside it.
6. **Thermodynamics, quantization, perturbations.**  No horizon
   thermodynamics, perturbation growth, tensor modes, quantum
   Wheeler--DeWitt problem or observational fit is considered here.
7. **Priority.**  No literature-priority claim is made.

---

## 6. Verification

The deterministic script `verify.py` (in this directory) uses SymPy for
exact algebraic reductions and mpmath at 60 decimal digits for Gamma
functions, Mittag--Leffler series, fractional integrals and quadrature.
Its complete output is saved in `verify_output.txt` and ends with
`ALL CHECKS PASSED`.  Checks performed:

1. **Exact FLRW reduction** (Section 1): symbolic verification that
   $\theta=3H$, $R_{00}=-3(\dot H+H^2)$ reduce (1) to
   ${}^C D^\alpha H=\ell^{1-\alpha}\dot H$; constant $H=H_0$ solves the
   reduced equation; the classical dust $H=2/(3t)$ satisfies the
   $\alpha=1$ identity exactly; the $k$-independence identity
   $R_{00}=-3\ddot a/a$.
2. **Fractional integral identities** (Section 2): the exact power formula
   $I^\beta(t^p)=\Gamma(p+1)/\Gamma(p+1+\beta)t^{p+\beta}$ (20 parameter
   cases, max quadrature error $2.2\times10^{-10}$); the semigroup
   identity $I^\beta I^\beta=I^{2\beta}$ (max error $1.6\times10^{-61}$);
   the operator norm bound of Lemma 2 on a polynomial test function
   (max ratio $0.8906\le1$).
3. **Volterra rigidity decay** (Section 3): for
   $\beta\in\{0.15,0.3,0.5,0.7,0.9\}$ and
   $\ell\in\{0.4,1.0,2.5\}$ ($T=1.2$), the bound
   $(T/\ell)^{n\beta}/\Gamma(n\beta+1)$ is below $10^{-20}$ at $n=260$;
   e.g. for $\beta=0.9,\ell=0.4$ the values at $n=1,5,20,60$ are
   $2.79473,2.68033,6.0512\times10^{-8},2.51901\times10^{-46}$.
   Direct evaluation of $\ell^{-n\beta}I^{n\beta}f$ on a polynomial test
   function is below $10^{-15}$ by $n=200$.
4. **Resolvent series** (Section 4): exact truncated identity (23) to
   $10^{-59}$; truncated residual below $1.2\times10^{-26}$ at $N=200$;
   the norm bound (21) holds with max ratio $0.784\le1$; the exact
   telescoping identity for the constant-defect sequence reproduces
   $1-(t/\ell)^{(N+1)\beta}/\Gamma((N+1)\beta+1)$ to $10^{-60}$.
5. **Bounce and defect checks** (Section 5): bound (30) holds for
   $H=vt$ with ratio in $[1.354,132]$ for the tested parameter grid;
   constant $H$ has zero defect; for the dust history $H=2/(3t)$ on
   $[1,1.5]$ with $\beta=0.4,\ell=1.2$, quadrature gives
   $\|g\|_\infty\approx0.717$ and the bound (29) is satisfied; the
   effective Ricci identity (28b), the anchor identity
   $R_{00}^{\rm eff}(t_0)=-3H(t_0)^2$ (giving $-4/3$ for dust at $t_0=1$),
   and the anchor-bounce identity $R_{00}^{\rm eff}(0)=0$,
   $R_{00}^{\rm geom}(0)=-3v$ are checked explicitly.
6. **$\alpha=1$ endpoint** (Section 6): at $\beta=0$ the reduced equation
   is the identity; $E_\beta(1)$ increases as $\beta\downarrow0$
   ($5.009$, $11.82$, $23.16$, $45.83$ for
   $\beta=0.5,0.2,0.1,0.05$), confirming the singular limit; the
   iteration bound still tends to $0$ for $\beta=0.1,0.05$ (checked at
   $n=1200,4000$).
7. **Discrete operator check** (Section 7): a product-integration
   discretisation ($N=120$) of $I^\beta-\ell^\beta\mathrm{Id}$ is
   nonsingular for three parameter pairs and its solution agrees with the
   exact series (relative errors $2.8\times10^{-2}$, $1.15\times10^{-2}$,
   $4.3\times10^{-3}$).

All 27 checks passed.

---

## 7. Relation to archived work and sources

The complete separation of archived inputs and new material is in
`sources.md`.  In short: the model (1), the definitions of the proper-time
Caputo derivative and the FLRW setup are imported from Part II of
`results/fractional_general_relativity_findings.tex` (in particular
equation `(p2:eq:fracray)` and Open point 2 on FLRW applications); the
accepted report `smy54b9w9/m4` supplied the constant-scalar threshold
context used for comparison in Remark 2; the variational Caputo--FLRW
dust model of Part IV (Theorem 6) is a different model and is neither
used nor reproved.  The new results are Lemma 1, Lemma 2, Theorem 1,
Theorem 2 and Corollaries 1--2 (the Volterra rigidity, the complete FLRW
classification, the exact resolvent with explicit norm bound, and the
quantitative defect/bounce bounds), plus the deterministic verification.
No literature-priority claim is made.
