# m4 report: Sharp $(b,T)$ permanent-arrest threshold for the signed Sonine pair

**Swarm:** `smy54hzfw` (direction `d4`, target FR5).  
**Scope.** This report settles the concrete $(b,T)$ threshold left open in Part III of
`results/friction_findings.tex` for the explicit signed Sonine pair
$(\kappa_b,k_b)$ of that Part.  We do **not** reprove the accepted Sonine
fundamental facts or the earlier qualitative counterexample; they are cited as
inputs.  Everything after §1 is proved here.

---

## 0. Main results

For $b>0$ let
\[
\kappa_b(t)=\frac{1}{\sqrt{\pi t}}+b\,\frac{2\sqrt t}{\sqrt\pi},
\qquad
k_b(t)=t^{-1/2}E_{1,1/2}(-bt),
\qquad t>0,
\]
the accepted explicit Sonine pair, and put
\[
K_b(T)=\int_0^T\kappa_b(s)\,ds
      =\frac{2\sqrt T}{\sqrt\pi}+\frac{4b}{3\sqrt\pi}T^{3/2}.
\]
For $T>0$ define
\[
\theta_T(t):=\bigl(k_b*(\kappa_b\,\mathbf 1_{(0,T)})\bigr)(t)
=\int_0^{\min(t,T)}k_b(t-s)\kappa_b(s)\,ds .
\]
Let $D(z):=e^{-z^2}\int_0^z e^{u^2}\,du$ be Dawson's integral, and let
$\operatorname{Sgn}$ be the scalar Coulomb graph
$\operatorname{Sgn}(v)=\{1\}$ for $v>0$, $\{-1\}$ for $v<0$, and
$[-1,1]$ for $v=0$.

### Theorem A (exact static-friction profile)

For every $b>0$, $T>0$,
\[
\theta_T(t)=
\begin{cases}
1, & 0<t\le T,\\[1ex]
\displaystyle
\frac{2}{\pi}\arcsin\sqrt{\frac{T}{t}}
-\frac{4}{\pi}\sqrt{bT}\,
D\!\left(\sqrt{b(t-T)}\right), & t>T.
\end{cases}
\tag{A}
\]
Consequently, for $t>T$, $\theta_T(t)<1$; $\theta_T(t)\to0$ as $t\to\infty$;
$\theta_T'(T+)=-\infty$; and, with $\tau=t/T$ and $\beta=bT$,
\[
\theta_T(t)=
\frac{2}{\pi}\arcsin\frac1{\sqrt\tau}
-\frac{4\sqrt\beta}{\pi}D\!\left(\sqrt{\beta(\tau-1)}\right),
\qquad\qquad
\theta_T(t)= -\left(\frac{2}{3\pi}+\frac{1}{\pi\beta}\right)\tau^{-3/2}
+O(\tau^{-5/2}) .
\tag{A$'$}
\]

### Theorem B (sharp threshold)

For $z>0$, the equation
\[
2wD(z)=\frac{\pi}{2}+\arctan\!\left(\frac{w}{z}\right),
\qquad w>0,
\tag{B1}
\]
has a unique positive root; denote it by $w_z$.  Define
\[
w_*:=\inf_{z>0}w_z\in(0,\infty),
\qquad
\beta_*:=w_*^2.
\tag{B2}
\]
Then the infimum is attained, every minimizer $(z_*,w_*)$ satisfies the two
stationarity equations
\[
2w_*D(z_*)=\frac{\pi}{2}+\arctan\!\left(\frac{w_*}{z_*}\right),
\qquad
4z_*D(z_*)=2+\frac{1}{z_*^2+w_*^2},
\tag{B3}
\]
and the numerical solution of (B3) is
\[
\begin{aligned}
z_*&=0.988853399350039038095917859068463545\ldots,\\
w_*&=2.574740119866498917459528474932017310\ldots,\\
\beta_*&=w_*^2=6.629286684850153213457055420419236272\ldots .
\end{aligned}
\tag{B4}
\]
For every $b>0$ and $T>0$, with initial velocity $v_0=\mu K_b(T)$ (so the
first zero of the frictionless stopping trajectory is $T$),
\[
\boxed{\ \text{a permanent-rest integral solution exists}
\quad\Longleftrightarrow\quad bT\le\beta_*.\ }
\tag{B5}
\]
Equivalently,
\[
\min_{t>T}\theta_T(t)=-1
\quad\Longleftrightarrow\quad bT=\beta_*,
\]
and $\theta_T(t)\ge-1$ for all $t>T$ exactly when $bT\le\beta_*$.  If
$bT>\beta_*$, the violation $\theta_T<-1$ occurs on an open interval of
$t>T$, hence only after a positive delay from the first zero $T$; for the
family $(\kappa_b,k_b)$ no finite $(b,T)$ produces immediate failure at
$t=T+$.  At $bT=\beta_*$ the minimum $-1$ is attained at
\[
t_*=T\left(1+\frac{z_*^2}{\beta_*}\right)
   =T+\frac{z_*^2}{b},
\qquad
\frac{t_*}{T}=1.147501698431711501981879293369870785\ldots .
\tag{B6}
\]

---

## 1. Accepted inputs from the prior volume

We use the following facts already established in
`results/friction_findings.tex`, Part III, and in the archived report
`.ultramath/smy3a7b4s/m7/report.md`:

1. **Sonine pair.** $\kappa_b>0$, $k_b$ is signed for $b>0$, and
   \[
   (\kappa_b*k_b)(t)=1\qquad(t>0).
   \tag{1.1}
   \]
   Its Laplace transforms (for $\Re p>0$) are
   \[
   \widehat{\kappa_b}(p)=p^{-1/2}+b\,p^{-3/2}=\frac{p+b}{p^{3/2}},
   \qquad
   \widehat{k_b}(p)=\frac{p^{1/2}}{p+b}.
   \tag{1.2}
   \]
   (The family is the $n=1$, $\alpha=\frac12$ member of
   `.ultramath/smy2y9i43/m1/report.md`, Proposition 4.1.)

2. **Integral solution and local uniqueness.** For a measurable
   $\xi\in L^\infty_{\rm loc}$ and $v=v_0-\mu(\kappa_b*\xi)$, the Sonine
   integral identity and the local convolution uniqueness lemma (Lemma 1.3
   of the archived report) hold.  In particular, if
   $h\in L^1(T,T+L)$ is extended by zero and
   $(\kappa_b*h)(t)=0$ for a.e. $t\in(T,T+L)$, then $h=0$ a.e. on $(T,T+L)$.

We shall not reprove (1.1), (1.2) or local convolution uniqueness.

---

## 2. Proof of Theorem A: the exact post-arrest profile

### Lemma 2.1 (three elementary Laplace transforms)

Let $b>0$, $T>0$, and set
\[
\Phi_T(t):=
\begin{cases}
1,&0<t\le T,\\[1ex]
\dfrac{2}{\pi}\arcsin\sqrt{\dfrac{T}{t}},&t>T,
\end{cases}
\qquad
\Psi_b(t):=\frac{2}{\sqrt{\pi b}}\,
D\!\left(\sqrt{bt}\right).
\]
Then, for $\Re p>0$,
\[
\begin{aligned}
\mathcal L\{\kappa_b\mathbf 1_{(0,T)}\}(p)
&=\frac{\operatorname{erf}\sqrt{pT}}{\sqrt p}
 +\frac{b}{p^{3/2}}\left(
   \operatorname{erf}\sqrt{pT}
   -\frac{2\sqrt{pT}}{\sqrt\pi}e^{-pT}\right),
\tag{2.1}\\[1ex]
\mathcal L\{\Phi_T\}(p)&=\frac{\operatorname{erf}\sqrt{pT}}{p},
\tag{2.2}\\[1ex]
\mathcal L\{\Psi_b\}(p)&=\frac{1}{\sqrt p\,(p+b)}.
\tag{2.3}
\end{aligned}
\]

**Proof.**  (2.1): first,
\[
\int_0^T e^{-ps}\frac{s^{-1/2}}{\sqrt\pi}\,ds
\stackrel{s=u^2}{=}\frac{2}{\sqrt\pi}\int_0^{\sqrt T}e^{-pu^2}\,du
=\frac{\operatorname{erf}\sqrt{pT}}{\sqrt p}.
\]
Second, using the lower incomplete gamma identity
$\int_0^T e^{-ps}s^{1/2}\,ds
=p^{-3/2}\bigl[\frac{\sqrt\pi}{2}\operatorname{erf}\sqrt{pT}
-\sqrt{pT}e^{-pT}\bigr]$, we get
\[
\int_0^T e^{-ps}\frac{2b\sqrt s}{\sqrt\pi}\,ds
=\frac{b}{p^{3/2}}\left(
\operatorname{erf}\sqrt{pT}
-\frac{2\sqrt{pT}}{\sqrt\pi}e^{-pT}\right).
\]
This is (2.1).

(2.2): both sides vanish at $T=0$.  Differentiating with respect to $T$,
\[
\partial_T\left(\frac{\operatorname{erf}\sqrt{pT}}{p}\right)
=\frac{e^{-pT}}{\sqrt{\pi pT}},
\]
while for $t>T$
\[
\partial_T\Phi_T(t)
=\frac{2}{\pi}\frac{1}{\sqrt{1-T/t}}\frac{1}{2\sqrt{Tt}}
=\frac{1}{\pi\sqrt{T(t-T)}},
\]
and $\partial_T\Phi_T(t)=0$ for $t<T$.  The Laplace transform of
$\mathbf 1_{\{t>T\}}/\bigl(\pi\sqrt{T(t-T)}\bigr)$ equals
$e^{-pT}/\sqrt{\pi pT}$.  Integrating in $T$ gives (2.2).

(2.3): by the convolution theorem, $\mathcal L\{\Psi_b\}(p)$ is the product
of $\mathcal L\{e^{-bt}\}=1/(p+b)$ and
$\mathcal L\{t^{-1/2}/\sqrt\pi\}=1/\sqrt p$, i.e. $1/(\sqrt p(p+b))$.
On the other hand, substituting $s=u^2/b$ in the convolution
$\int_0^t e^{-b(t-s)}s^{-1/2}/\sqrt\pi\,ds$ gives
\[
\int_0^t\frac{e^{-b(t-s)}}{\sqrt{\pi s}}\,ds
=\frac{2}{\sqrt{\pi b}}e^{-bt}\int_0^{\sqrt{bt}}e^{u^2}\,du
=\frac{2}{\sqrt{\pi b}}D\!\left(\sqrt{bt}\right),
\]
which is precisely $\Psi_b(t)$. $\square$

### Proof of Theorem A

For $0<t\le T$, the integral in $\theta_T$ is the full convolution
$(k_b*\kappa_b)(t)=1$ by (1.1).  For $t>T$, using (1.2) and (2.1),
\[
\begin{aligned}
\mathcal L\{\theta_T\}(p)
&=\widehat{k_b}(p)\,\mathcal L\{\kappa_b\mathbf 1_{(0,T)}\}(p)\\
&=\frac{p^{1/2}}{p+b}
\left[
\frac{\operatorname{erf}\sqrt{pT}}{\sqrt p}
+\frac{b}{p^{3/2}}\Bigl(
\operatorname{erf}\sqrt{pT}
-\frac{2\sqrt{pT}}{\sqrt\pi}e^{-pT}\Bigr)
\right]\\
&=\frac{\operatorname{erf}\sqrt{pT}}{p}
-\frac{2b\sqrt T}{\sqrt\pi}\,
 \frac{e^{-pT}}{\sqrt p\,(p+b)} .
\end{aligned}
\]
Inverting term by term with (2.2) and (2.3), and using the shift property
$\mathcal L^{-1}\{e^{-pT}F(p)\}(t)=\mathbf 1_{\{t>T\}}f(t-T)$ for
$F=\mathcal L f$, yields
\[
\theta_T(t)=\Phi_T(t)-\frac{2b\sqrt T}{\sqrt\pi}
\mathbf 1_{\{t>T\}}\Psi_b(t-T).
\]
For $t>T$ this is
\[
\theta_T(t)
=\frac{2}{\pi}\arcsin\sqrt{\frac{T}{t}}
-\frac{2b\sqrt T}{\sqrt\pi}\frac{2}{\sqrt{\pi b}}
D\!\left(\sqrt{b(t-T)}\right),
\]
which equals (A).  The forms (A$'$) follow by putting $\tau=t/T$,
$\beta=bT$.  The strict inequality $\theta_T(t)<1$ for $t>T$ is immediate
from $\arcsin(\cdot)<\pi/2$ and $D>0$.  The limit at infinity and the
asymptotic come from the standard expansion
\[
D(z)=\frac{1}{2z}+\frac{1}{4z^{3}}+O(z^{-5})\qquad(z\to\infty),
\tag{2.4}
\]
which follows by repeated integration by parts from the representation
$D(z)=\frac12\int_0^\infty e^{-u^2/4}\sin(zu)\,du$.  Finally, for
$\tau\to1+$,
\[
\theta_T'(T\tau)\cdot T
=-\frac{1}{\pi\tau\sqrt{\tau-1}}
-\frac{2\beta}{\pi\sqrt{\tau-1}}\bigl(1-2zD(z)\bigr)\to-\infty
\quad(z=\sqrt{\beta(\tau-1)},\ D(z)\sim z),
\]
so $\theta_T'(T+)=-\infty$.  The asserted $O(\tau^{-5/2})$ asymptotic in
(A$'$) follows by expanding both terms:
\[
\frac{2}{\pi}\arcsin\tau^{-1/2}
=\frac{2}{\pi}\left(\tau^{-1/2}+\frac16\tau^{-3/2}+O(\tau^{-5/2})\right),
\]
\[
\frac{4\sqrt\beta}{\pi}D(\sqrt{\beta(\tau-1)})
=\frac{2}{\pi}\left(\tau^{-1/2}
+\left(\frac12+\frac{1}{2\beta}\right)\tau^{-3/2}
+O(\tau^{-5/2})\right).
\]
Subtracting gives the displayed coefficient
$-\left(\frac{2}{3\pi}+\frac{1}{\pi\beta}\right)$. $\square$

---

## 3. Proof of Theorem B: the sharp threshold

### 3.1 The one-variable root functions

Recall the elementary properties of Dawson's integral:
\[
D(z)>0\quad(z>0),\qquad D(0)=0,\qquad D'(z)=1-2zD(z),
\tag{3.1}
\]
and $D(z)\to0$ as $z\to0+$ and as $z\to\infty$.  For $z\ge2$ the latter
follows from
\[
D(z)\le z\,e^{-3z^2/4}+\frac1z\longrightarrow0
\]
(obtained by splitting $\int_0^z=\int_0^{z/2}+\int_{z/2}^z$ and using
$\frac{d}{ds}\frac{e^{s^2}}{2s}\ge\frac12e^{s^2}$ for $s\ge1$); near $0$,
$D(z)\le z$.

For $z>0$ and $w\ge0$ set
\[
f_z(w):=2wD(z)-\frac{\pi}{2}-\arctan\!\left(\frac{w}{z}\right).
\tag{3.2}
\]
Then
\[
f_z(0)=-\frac{\pi}{2},\qquad f_z(w)\to+\infty\quad(w\to\infty),
\]
and
\[
\partial_w f_z(w)=2D(z)-\frac{z}{z^2+w^2},
\qquad
\partial_w^2 f_z(w)=\frac{2wz}{(z^2+w^2)^2}>0\quad(w>0).
\]
Thus $f_z$ is strictly convex and has a unique positive root, denoted
$w_z$.  At the root $\partial_wf_z(w_z)>0$: indeed, if
$\partial_wf_z(w_z)\le0$, strict convexity would make $f_z$ nonincreasing
on $[0,w_z]$, giving $0=f_z(w_z)\le f_z(0)=-\pi/2$, a contradiction.
Consequently $f_z(w)\le0$ if and only if $0\le w\le w_z$.

By the implicit-function theorem (since $\partial_wf_z(w_z)>0$), $z\mapsto
w_z$ is continuous on $(0,\infty)$.  At the root,
\[
2w_zD(z)=\frac{\pi}{2}+\arctan\!\left(\frac{w_z}{z}\right)\ge\frac{\pi}{2},
\]
so
\[
w_z\ge\frac{\pi}{4D(z)}.
\tag{3.3}
\]
Because $D(z)\to0$ at $0+$ and at $+\infty$, (3.3) implies
$w_z\to+\infty$ at both ends.  Hence
\[
w_*:=\inf_{z>0}w_z\in(0,\infty)
\tag{3.4}
\]
is attained at some $z_*>0$.  At a minimizer $w_z'=0$; since
$f_z(w_z(z),z)=0$ and $\partial_w f_z>0$,
\[
w_z'(z)=-\frac{\partial_z f_z(w_z,z)}{\partial_w f_z(w_z,z)},
\]
and
\[
\partial_zf_z(w,z)
=2wD'(z)+\frac{w}{z^2+w^2}
=w\left(2-4zD(z)+\frac{1}{z^2+w^2}\right).
\]
Thus every minimizer satisfies (B3).  This proves the existence and
stationarity assertions of Theorem B.

### 3.2 Threshold equivalence

Let $\beta=bT>0$, $w=\sqrt\beta$, and put $\tau=t/T>1$ and
$z=\sqrt{\beta(\tau-1)}>0$.  Then
$\tau=(\beta+z^2)/\beta$ and
\[
\frac{1}{\sqrt\tau}=\frac{w}{\sqrt{z^2+w^2}},
\qquad
\arcsin\frac{1}{\sqrt\tau}=\arctan\frac{w}{z}.
\]
(Indeed, both sides lie in $(0,\pi/2)$ and have tangent $w/z$.)
Therefore (A) becomes
\[
\theta_T(T\tau)=\frac{2}{\pi}
\left[\arctan\frac{w}{z}-2wD(z)\right]
=-1-\frac{2}{\pi}f_z(w).
\tag{3.5}
\]
Since $w\mapsto f_z(w)$ changes sign exactly at $w=w_z$ and is negative
for $0\le w<w_z$, we obtain
\[
\theta_T(T\tau)\ge-1
\iff f_z(w)\le0
\iff w\le w_z.
\]
Consequently,
\[
\theta_T(t)\ge-1\ \text{for all }t>T
\iff w\le w_z\ \text{for all }z>0
\iff w\le w_*.
\tag{3.6}
\]
Since $w=\sqrt{bT}$ and $\beta_*=w_*^2$, this gives
$\theta_T(t)\ge-1$ for all $t>T$ iff $bT\le\beta_*$.  Together with
$\theta_T(t)<1$ for $t>T$ (Theorem A) and $\theta_T(t)=1$ for
$t\le T$, this says
\[
-1\le\theta_T(t)\le1\quad\text{for all }t>0
\iff bT\le\beta_*.
\tag{3.7}
\]

### 3.3 Passing from the profile condition to existence of a rest solution

Let $\mu>0$ and $v_0=\mu K_b(T)$, so that with $\xi\equiv1$ the
trajectory $v(t)=\mu(K_b(T)-K_b(t))$ is positive on $(0,T)$ and vanishes
at $T$: the first zero is $T$.  An integral solution with
$v(t)=0$ for all $t\ge T$ is called a permanent-rest continuation.

**Sufficiency.** Suppose $bT\le\beta_*$, so $\theta_T(t)\in[-1,1]$ for
all $t>T$.  Set $\xi:=\theta_T$ on $(0,\infty)$.  For $t\le T$,
$\theta_T(t)=1\in\operatorname{Sgn}(v(t))$.  Moreover, by (1.1) and the
definition of $\theta_T$,
\[
\kappa_b*\theta_T
=\kappa_b*k_b*(\kappa_b\mathbf1_{(0,T)})
=\mathbf 1*(\kappa_b\mathbf1_{(0,T)}),
\]
which equals $K_b(t)$ for $t\le T$ and $K_b(T)$ for $t\ge T$.  Hence
$v(t)=\mu K_b(T)-\mu(\kappa_b*\theta_T)(t)$ equals
$\mu(K_b(T)-K_b(t))>0$ on $(0,T)$ and $0$ for $t\ge T$.  Since
$\theta_T(t)\in[-1,1]=\operatorname{Sgn}(0)$ for $t\ge T$, this
$(v,\xi)$ is an integral solution with permanent rest from $T$.

**Necessity.** Suppose an integral solution satisfies $v(t)=0$ for all
$t\ge T$.  Then $\xi\in[-1,1]$ a.e. and
\[
(\kappa_b*\xi)(t)=K_b(T)\qquad(t\ge T).
\]
But, as just computed,
\[
(\kappa_b*\theta_T)(t)
=K_b(\min(t,T))=K_b(T)\qquad(t\ge T).
\]
Thus, with $h:=\xi-\theta_T$, we have $(\kappa_b*h)(t)=0$ for a.e.
$t>T$.  On every finite interval $(T,T+L)$ we may truncate $h$ and apply
the local convolution uniqueness lemma from §1; hence
$h=0$ a.e. on $(T,T+L)$ for every $L>0$, so
\[
\xi(t)=\theta_T(t)\quad\text{a.e. on }(T,\infty).
\]
Because $|\xi(t)|\le1$ a.e., continuity of $\theta_T$ on $(T,\infty)$
forces $\theta_T(t)\in[-1,1]$ for every $t>T$.  By (3.7), this implies
$bT\le\beta_*$.  This completes the proof of (B5). $\square$

### 3.4 Strict failure and positive delay

If $bT>\beta_*$, then by (3.6) there is $z>0$ with $w>w_z$, i.e.
$f_z(w)>0$, and by continuity an open interval of such $z$'s; by (3.5)
$\theta_T<-1$ on a corresponding open interval of $t>T$.  Since
$\theta_T(T)=1$ and $\theta_T$ is continuous on $[T,\infty)$, that
interval lies strictly to the right of $T$: the first zero cannot fail at
$T+$.  (Theorem A even gives $\theta_T'(T+)=-\infty$, so $\theta_T$
enters $(0,1)$ immediately.)  At $bT=\beta_*$, (3.6) gives
$\theta_T\ge-1$ everywhere, while equality holds at $z_*$, i.e. at
$t_*=T(1+z_*^2/\beta_*)$ by (B4); the value $-1$ is in
$\operatorname{Sgn}(0)$, so the permanent-rest continuation still
exists.  This justifies the "$\le$" in (B5).

### 3.5 Numerical evaluation of $\beta_*$

Solving (B3) by high-precision Newton iteration from
$(z,w)=(0.99,2.57)$ gives (B4), with residual below $10^{-70}$.  Direct
evaluation of the equivalent infimum in (B2) gives the values in Table 1.
The threshold is scale invariant: it depends only on the product $bT$.
For example:
- $b=100$, $T=1$ gives $bT=100>\beta_*$ (failure; at $t=1.001$ formula
  (A) reproduces the prior value
  $\theta_1(1.001)=-2.78847630716986\ldots<-1$);
- $b=7$, $T=1$ gives $bT=7>\beta_*$ (failure);
- $b=6$, $T=1$ gives $bT=6<\beta_*$ (permanent arrest exists);
- for $b=100$, the critical stopping time in the rescaled statement is
  $T_c=\beta_*/100=0.0662928668485015\ldots$.

Table 1 (computed from (A)):

| $\beta=bT$ | $\min_{\tau>1}\theta$ | minimizing $\tau$ |
|---:|---:|---:|
| $5$ | $-0.799737263470$ | $1.20305327528$ |
| $6$ | $-0.924944011970$ | $1.16501026954$ |
| $\beta_*=6.629286684850\ldots$ | $-1$ | $1.147501698432\ldots$ |
| $7$ | $-1.042999433190$ | $1.13879889016$ |
| $10$ | $-1.363459289937$ | $1.09374394401$ |
| $100$ | $-5.94759990055$ | $1.00862557347$ |

---

## 4. What is and is not settled

**Settled here.**
1. The exact closed form (A) of $\theta_T$ for the signed pair
   $(\kappa_b,k_b)$.
2. The exact parameter threshold: permanent rest is possible iff
   $bT\le\beta_*$, with $\beta_*$ given by the exact variational
   definition (B2) and stationarity system (B3), and numerically
   $\beta_*=6.629286684850153\ldots$.
3. For this family, failure for $bT>\beta_*$ occurs only after a positive
   delay, never immediately at $T+$; the profile never violates the upper
   bound $+1$.

**Not addressed here (outside this narrow target).**
Uniqueness among non-permanent continuations after $T$, general Sonine
pairs outside the $\kappa_b$ family, inertial/restoring-force extensions
in $\mathbb R^d$, and the order gap for $1<\alpha<2$ remain open as in
the prior volume.

---

## 5. Verification

`verify.py` in this directory runs deterministic high-precision checks
(mpmath, 60–80 decimal digits) of:
- the Sonine identity and the three transforms in Lemma 2.1;
- the closed form (A) against direct quadrature of
  $k_b*(\kappa_b\mathbf1_{(0,T)})$ at several parameter sets, including
  the archived $b=100$, $T=1$, $t=1.001$ value;
- scaling in $(b,T)$ and the asymptotic (A$'$);
- the root function (B1), the stationarity system (B3), the value
  $\beta_*$, and the crossing of the threshold at
  $bT=\beta_*(1\pm10^{-8})$;
- the absence of an immediate failure and the bound
  $\theta_T<1$ for $t>T$.

Its saved output ends with `ALL CHECKS PASSED`.
