# Forced periodic responses of fractional Bagley--Torvik/Kelvin--Voigt oscillators with nonlinear dissipative friction

Member `m3`, swarm `smy3a7b4s`, direction `d6` (axis 3).

This report develops a periodic theory for the fractionally damped oscillator
\[
m x''+a\,D_T^\alpha x+kx+h(x')=F\cos(\omega t),\qquad
T=\frac{2\pi}{\omega},\quad 0<\alpha<2,
\tag{0.1}
\]
where $D_T^\alpha$ is the periodic Weyl fractional derivative (defined below),
$m,a,c,k>0$, $h(v)=cv+g(v)$, and $g$ is a nonlinear friction law.  The main
new results are:

1. **Existence without monotonicity** of $H^2$ periodic solutions for every
   continuous, pointwise dissipative $g$ of at most linear growth (Theorem
   2.3), by a Galerkin/Brouwer-degree argument.
2. **Uniqueness and stability** under monotonicity of $g$ (or of the total
   friction law for $0<\alpha<2$) or a Lipschitz condition (Theorem 2.4),
   and an exact **energy--dissipation identity** holding for every solution
   (Proposition 2.1).
3. **Exact linear response, cycle work, and two explicit order phenomena**:
   cycle work need not be monotone in the fractional order (Proposition 3.2,
   exact rational values $1/13,5/13,5/17$), and the periodic Weyl derivative
   of order $0$ is the zero-mean projection, not $0$, producing a resonant
   discontinuity as $\alpha\downarrow0$ (Proposition 3.3).
4. **Continuity in the fractional order** on $[0,2)$ for the monotone/uniqueness
   class (Theorem 4.1), with the order-zero resonance showing sharpness.
5. **Failure of first-harmonic balance**: an exact analytic perturbation
   theorem for $g(v)=\varepsilon v^3$ with the exact third-harmonic coefficient
   (Theorem 5.1 and Corollary 5.2), verified numerically.
6. **Explicit friction-law separations** (Proposition 6.1): pointwise
   dissipativity does not imply monotonicity/convex dissipative potential, and
   the smooth Stribeck surrogate $h_c(v)=cv+v/(1+v^2)$ has threshold
   $c=1/8$ for monotonicity.

The presentation is self-contained.  Prior accepted results of the project on
Sonine kernels and physical admissibility are used only as context and are
not re-proved; see Section 7 and `references.md`.

---

## 1. Periodic fractional calculus and the linear operator

### 1.1 Function spaces

Fix $T>0$ and $\omega=2\pi/T$.  Let $C_T^\infty$ be the real $T$-periodic
$C^\infty$ functions and, for $s\ge0$, let $H_T^s$ be the closure of
$C_T^\infty$ in the periodic Sobolev norm.  For $f\in L^2(0,T)$ extended
$T$-periodically, write
\[
f(t)=\sum_{n\in\mathbb Z}\hat f_n e^{in\omega t},\qquad
\hat f_n=\frac1T\int_0^T f(t)e^{-in\omega t}\,dt,
\qquad
\|f\|_{L^2}^2=T\sum_{n\in\mathbb Z}|\hat f_n|^2 .
\tag{1.1}
\]
A function is real exactly when $\hat f_{-n}=\overline{\hat f_n}$.  We use
$\int_0^T$ for the Lebesgue integral and $\|\cdot\|_2=\|\cdot\|_{L^2(0,T)}$.
Recall the $T$-periodic Poincar\'e (Wirtinger) inequality
\[
\|f-\bar f\|_2\le \frac1{\omega}\|f'\|_2,\qquad \bar f:=\frac1T\int_0^T f(t)\,dt ,
\tag{1.2}
\]
valid for $f\in H_T^1$ (apply the standard inequality to
$f(t)=\sum_{n\ne0}\hat f_n e^{in\omega t}$ and use $|n|\omega\ge\omega$).

### 1.2 Periodic Weyl derivative

For $0\le\alpha\le2$ and $f\in H_T^s$ ($s\ge\alpha$), define the **periodic
Weyl fractional derivative of order $\alpha$** by the Fourier multiplier
\[
D_T^\alpha f(t)=\sum_{n\ne0}(in\omega)^\alpha \hat f_n e^{in\omega t},
\qquad
(in\omega)^\alpha:=|n\omega|^\alpha e^{\,i\pi\alpha\,\mathrm{sgn}(n)/2}
\quad(n\ne0),
\tag{1.3}
\]
and set the zero mode to $0$.  Equivalently,
\[
\widehat{D_T^\alpha f}_0=0,\qquad
\widehat{D_T^\alpha f}_n=(in\omega)^\alpha\hat f_n\quad(n\ne0).
\]
This is the periodic half-line Weyl derivative (the Fourier multiplier of the
Weyl derivative in the survey, restricted to $T$-periodic functions); it is
the natural operator for the periodic steady state because it commutes with
translations and has no initial-layer boundary defect.  The following
elementary facts are used repeatedly.

**Lemma 1.1 (Fourier calculus).**  Let $0\le\alpha\le2$.
1. $D_T^\alpha$ maps real periodic functions to real periodic functions; it
   commutes with translations and, on smooth periodic functions,
   $D_T^\alpha D_T^\beta=D_T^{\alpha+\beta}$ whenever $\alpha+\beta\le2$.
2. $D_T^0=P_0:=I-\frac1T\int_0^T(\cdot)\,dt$ is the zero-mean projection
   (multiplier $1$ on $n\ne0$, $0$ on $n=0$), $D_T^1=\frac{d}{dt}$, and
   $D_T^2=\frac{d^2}{dt^2}$.
3. For real $f,g\in H_T^s$ with $s\ge\alpha$ (so the series converge
   absolutely),
   \[
   \int_0^T (D_T^\alpha f)(t)\,g(t)\,dt
   =T\sum_{n\ne0}(in\omega)^\alpha\hat f_n\overline{\hat g_n}.
   \tag{1.4}
   \]
   In particular, for real $f\in H_T^{\max(\alpha,(\alpha+1)/2)}$ (hence for
   every smooth periodic real $f$),
   \[
   \int_0^T(D_T^\alpha f)f\,dt
   =T\cos\frac{\pi\alpha}{2}\sum_{n\ne0}|n\omega|^\alpha|\hat f_n|^2 ,
   \tag{1.5}
   \]
   and
   \[
   \int_0^T(D_T^\alpha f)f'\,dt
   =T\sin\frac{\pi\alpha}{2}\sum_{n\ne0}|n\omega|^{\alpha+1}|\hat f_n|^2\ \ge0 .
   \tag{1.6}
   \]

**Proof.**  Reality follows from the conjugate symmetry of the multipliers:
$\overline{(in\omega)^\alpha}=(-in\omega)^\alpha$.  Translation by $s$
multiplies the $n$-th coefficient by $e^{in\omega s}$, which commutes with
scalar multiplication by $(in\omega)^\alpha$.  The statements at
$\alpha=0,1,2$ are immediate from (1.3).  Formula (1.4) is Parseval after
moving the diagonal multiplier to the first factor.  For real $f$ and
$g=f$, pairing $n$ and $-n$ gives
$T\sum_{n\ne0}|n\omega|^\alpha|\hat f_n|^2
\frac{e^{i\pi\alpha\mathrm{sgn}(n)/2}+e^{-i\pi\alpha\mathrm{sgn}(n)/2}}{2}
=T\cos(\pi\alpha/2)\sum|n\omega|^\alpha|\hat f_n|^2$.
For $g=f'$ we have $\hat f'_n=in\omega\,\hat f_n$, hence
$(in\omega)^\alpha\overline{in\omega}=|n\omega|^{\alpha+1}
e^{i(\alpha-1)\pi\mathrm{sgn}(n)/2}$; pairing $n$ and $-n$ and using
$\cos((\alpha-1)\pi/2)=\sin(\pi\alpha/2)$ gives (1.6).  Notice
$\sin(\pi\alpha/2)\ge0$ for $0\le\alpha\le2$, with strict positivity exactly
for $0<\alpha<2$.  $\square$

**Remark 1.2 (Why not the Caputo derivative on $[0,T]$).**  The Caputo
derivative ${}^CD_{0+}^\alpha$ is tied to an initial time and destroys
periodicity of periodic data for $0<\alpha<1$.  Let $f(t)=\cos(\omega t)$
with $T=2\pi/\omega$.  Then ${}^CD_{0+}^\alpha f(0)=0$, whereas
\[
{}^CD_{0+}^\alpha f(T)
=\frac{\omega^\alpha}{\Gamma(1-\alpha)}
\int_0^{2\pi}v^{-\alpha}\sin v\,dv>0 .
\tag{1.7}
\]
Indeed, after the substitution $u=T-s$ and $v=\omega u$, one gets
\[
{}^CD_{0+}^\alpha f(T)
=\frac{-\omega}{\Gamma(1-\alpha)}\int_0^T(T-s)^{-\alpha}\sin(\omega s)\,ds
=\frac{\omega^\alpha}{\Gamma(1-\alpha)}
\int_0^{2\pi}v^{-\alpha}\sin v\,dv,
\]
and the last integral is positive because
$\int_0^\pi \sin v\,[v^{-\alpha}-(2\pi-v)^{-\alpha}]\,dv>0$ (for
$0<v<\pi<2\pi-v$ and $-\alpha<0$).  Thus ${}^CD_{0+}^\alpha f$ is not
$T$-periodic.  For nonzero prehistory the Caputo operator needs an
initialization correction; the periodic steady state is governed by the
translation-invariant Weyl operator (1.3).  This is consistent with the
survey's distinction between Caputo initial-value problems and Weyl/whole-line
operators, and with the finite-interval boundary defects recorded in the
project's prior Sonine-kernel results.

### 1.3 The linear operator

Let
\[
(L_\alpha x)(t):=m x''(t)+aD_T^\alpha x(t)+c x'(t)+k x(t),
\qquad m,a,c,k>0,\quad 0\le\alpha\le2.
\tag{1.8}
\]
Its Fourier symbol at mode $n$ is
\[
\ell_n(\alpha)=k-m(n\omega)^2+a(in\omega)^\alpha+i c n\omega,
\qquad \ell_0(\alpha)=k.
\tag{1.9}
\]
For $n\ge1$ put $r=n\omega>0$; then
\[
\ell_n(\alpha)=\underbrace{k-mr^2+a r^\alpha\cos\frac{\pi\alpha}{2}}_{R_n(\alpha)}
+i\underbrace{\Bigl(a r^\alpha\sin\frac{\pi\alpha}{2}+c r\Bigr)}_{I_n(\alpha)>0},
\tag{1.10}
\]
and $\ell_{-n}=\overline{\ell_n}$.

**Lemma 1.3 (Ellipticity and invertibility).**  Let $m,a,c,k>0$ and
$0\le\alpha\le2$.  Then $\ell_n(\alpha)e0$ for all $n\in\mathbb Z$, and
there is $\gamma_\alpha>0$ such that
\[
|\ell_n(\alpha)|\ge \gamma_\alpha(1+n^2)\qquad(n\in\mathbb Z).
\tag{1.11}
\]
Consequently $L_\alpha:H_T^2\to L_T^2$ is a linear isomorphism and
\[
\|x\|_{H^2}\le C_\alpha\|L_\alpha x\|_2,\qquad x\in H_T^2,
\tag{1.12}
\]
with $C_\alpha=1/\gamma_\alpha$ up to harmless norm conventions.  Moreover,
if $I\subset[0,2)$ is compact, the constant can be chosen uniform for
$\alpha\in I$.

**Proof.**  For $n\ge1$, $I_n(\alpha)=ar^\alpha\sin(\pi\alpha/2)+cr\ge cr>0$,
so $\ell_n\ne0$ and $|\ell_n|\ge cr=cn\omega$.  As $n\to\infty$,
$R_n(\alpha)=-m(n\omega)^2+O((n\omega)^\alpha)+k$.  For fixed $\alpha<2$,
$(n\omega)^\alpha=o(n^2)$, so for $n\ge N_\alpha$,
$|R_n(\alpha)|\ge \frac m2(n\omega)^2$ (or if $\alpha=2$, directly
$R_n=k-(m+a)(n\omega)^2$).  Since $|\ell_n|\ge c n\omega$ for all $n\ge1$
and the finitely many modes $1\le n<N_\alpha$ have positive modulus, (1.11)
follows.  If $I\subset[0,2)$ is compact, let $\alpha_+=\max I<2$; then
$(n\omega)^\alpha\le (n\omega)^{\alpha_+}$ for $n\omega\ge1$ and
$n^{\alpha_+-2}\to0$, giving a single $N$ for all $\alpha\in I$, while the
finitely many smaller modes satisfy $|\ell_n|\ge c n\omega\ge c\omega$.
Parseval gives
$\|L_\alpha x\|_2^2=T\sum_n|\ell_n(\alpha)|^2|\hat x_n|^2
\ge T\gamma_\alpha^2\sum_n(1+n^2)^2|\hat x_n|^2$, which is (1.12), and the
Fourier formula shows surjectivity onto $L_T^2$.  $\square$

---

## 2. The forced fractional oscillator with dissipative friction

### 2.1 Model and hypotheses

We write the total velocity friction law as
\[
h(v)=cv+g(v),\qquad c>0,
\tag{2.1}
\]
and consider
\[
\boxed{\;m x''+a\,D_T^\alpha x+kx+h(x')=F\cos(\omega t)\;}
\tag{2.2}
\]
with $T=2\pi/\omega$, $m,a,c,k>0$, $0\le\alpha\le2$, and $F\in\mathbb R$.
All functions are real and $T$-periodic.  The constant $c>0$ is the linear
viscous part of the friction; $g$ is the nonlinear friction law.

We shall use the following hypotheses on $g:\mathbb R\to\mathbb R$:
\[
\begin{array}{ll}
\text{(G1)} & g\text{ is continuous and }g(0)=0;\\[2pt]
\text{(G2)} & v\,g(v)\ge0\quad\text{for all }v\in\mathbb R
             \quad\text{(pointwise dissipativity)};\\[2pt]
\text{(G3)} & |g(v)|\le M_0+M_1|v|\quad\text{for all }v\in\mathbb R
             \quad\text{(linear growth).}
\end{array}
\tag{G}
\]
Note that if $g$ is continuous, $g(0)=0$ and nondecreasing, then (G2) is
automatic.  Hypothesis (G2) does **not** imply monotonicity: the smooth
Stribeck surrogate $g(v)=v/(1+v^2)$ satisfies (G) and is nonmonotone; see
Proposition 6.1.

A **$T$-periodic solution** of (2.2) is a real function $x\in H_T^2$ such
that the equality holds in $L_T^2$ (equivalently almost everywhere, since
all terms are $L^2$; $x'\in H_T^1\subset C_T$ so $h(x')$ is continuous).

### 2.2 The exact energy--dissipation identity

**Proposition 2.1 (Energy identity).**  Assume (G) and let $x\in H_T^2$ be a
$T$-periodic solution of (2.2).  Then
\[
\boxed{\;
aT\sin\frac{\pi\alpha}{2}\sum_{n\ne0}|n\omega|^{\alpha+1}|\hat x_n|^2
+\int_0^T h(x'(t))\,x'(t)\,dt
=F\omega\int_0^T\sin(\omega t)\,x(t)\,dt .
\;}
\tag{2.3}
\]
Equivalently, writing
\[
Q_\alpha(x)^2:=\sum_{n\ne0}|n\omega|^{\alpha+1}|\hat x_n|^2,
\qquad
\mathcal D_{\rm fr}:=aT\sin\frac{\pi\alpha}{2}\,Q_\alpha(x)^2 ,
\]
one has
\[
\mathcal D_{\rm fr}+\underbrace{c\int_0^T (x')^2\,dt}_{=:\mathcal D_{\rm visc}}
+\underbrace{\int_0^T g(x'(t))x'(t)\,dt}_{=:\mathcal D_g}
=F\omega\int_0^T\sin(\omega t)x(t)\,dt .
\tag{2.4}
\]
All four terms on the left are nonnegative for $0\le\alpha\le2$ and under
(G2); the right side is the external work per period.

**Proof.**  Multiply (2.2) by $x'\in H_T^1$ and integrate over $(0,T)$.
Because $x\in H_T^2$, $x'\in H_T^1\subset C_T$ and all products are
integrable.  The inertia term vanishes:
$\int_0^T m x''x'\,dt=\frac m2[x'^2]_0^T=0$.  The stiffness term vanishes:
$k\int_0^T xx'\,dt=\frac k2[x^2]_0^T=0$.  Formula (1.6) gives
\[
\int_0^T a(D_T^\alpha x)x'\,dt
=aT\sin\frac{\pi\alpha}{2}\sum_{n\ne0}|n\omega|^{\alpha+1}|\hat x_n|^2
=\mathcal D_{\rm fr}\ge0.
\]
The viscous term is $c\|x'\|_2^2$; the nonlinear term is
$\int g(x')x'\ge0$ by (G2).  For the forcing term, integration by parts and
$T$-periodicity give
\[
\int_0^T F\cos(\omega t)x'(t)\,dt
=F[\cos(\omega t)x(t)]_0^T
+F\omega\int_0^T\sin(\omega t)x(t)\,dt
=F\omega\int_0^T\sin(\omega t)x(t)\,dt,
\]
because $\cos(0)=\cos(\omega T)=1$ and $x(T)=x(0)$.  This proves (2.3).  $\square$

**Remark 2.2.**  At $\alpha=0$ or $\alpha=2$, $\sin(\pi\alpha/2)=0$, so the
fractional contribution to the energy identity vanishes; the damping is then
entirely viscous and nonlinear.  At $\alpha=1$, $D_T^1=\partial_t$ and
$\mathcal D_{\rm fr}=a\|x'\|_2^2$, which simply adds $a$ to the viscous
coefficient $c$.

### 2.3 A priori estimates

**Lemma 2.3.**  Let (G) hold and let $x\in H_T^2$ be any solution of (2.2)
with $0\le\alpha\le2$.  Then
\[
\|x'\|_2\le \frac{|F|\sqrt{T/2}}{c}=:R_1,
\tag{2.5}
\]
\[
|\bar x|\le \frac1k\left(M_0+\frac{M_1R_1}{\sqrt T}\right)=:R_0,
\qquad
\|x\|_2\le \frac{R_1}{\omega}+\sqrt T\,R_0=:R_2,
\tag{2.6}
\]
and
\[
\|g(x')\|_2\le M_0\sqrt T+M_1R_1=:R_g.
\tag{2.7}
\]
Consequently, with a constant $C_\alpha$ from Lemma 1.3,
\[
\|x\|_{H^2}\le C_\alpha\left(|F|\sqrt{\frac T2}+R_g\right)=:R_{H^2}(\alpha).
\tag{2.8}
\]

**Proof.**  By (2.4), and since $\mathcal D_{\rm fr}\ge0$ and
$\mathcal D_g\ge0$,
\[
c\|x'\|_2^2\le F\omega\int_0^T\sin(\omega t)x(t)\,dt .
\]
Because $\sin(\omega t)$ has zero mean, the integral equals
$\int_0^T\sin(\omega t)(x(t)-\bar x)\,dt$.  By Cauchy--Schwarz, using
$\|\sin(\omega\cdot)\|_2=\sqrt{T/2}$ and the Poincar\'e inequality (1.2),
\[
\left|F\omega\int_0^T\sin(\omega t)x(t)\,dt\right|
\le |F|\omega\sqrt{\frac T2}\,\|x-\bar x\|_2
\le |F|\omega\sqrt{\frac T2}\cdot\frac1\omega\|x'\|_2
=|F|\sqrt{\frac T2}\,\|x'\|_2 .
\]
Thus $c\|x'\|_2^2\le |F|\sqrt{T/2}\|x'\|_2$, which yields (2.5).

Integrate (2.2) over one period.  The mean of $x''$, $D_T^\alpha x$ (its
zero mode is set to zero), and $x'$ vanish, and the mean of $F\cos(\omega t)$
is zero.  Hence
\[
k\bar x+\overline{g(x')}=0,\qquad
\bar x=-\frac1k\,\overline{g(x')}.
\tag{2.9}
\]
Using (G3) and $\|x'\|_1\le\sqrt T\|x'\|_2$,
\[
|\bar x|\le\frac1{kT}\int_0^T(M_0+M_1|x'(t)|)\,dt
\le\frac1k\left(M_0+\frac{M_1\|x'\|_1}{T}\right)
\le\frac1k\left(M_0+\frac{M_1R_1}{\sqrt T}\right)=R_0.
\]
Then $\|x\|_2\le\|x-\bar x\|_2+\sqrt T|\bar x|\le R_1/\omega+\sqrt T R_0$.
Finally, by the triangle inequality in $L^2$,
\[
\|g(x')\|_2
\le \|M_0+M_1|x'|\|_2
\le M_0\sqrt T+M_1\|x'\|_2
\le M_0\sqrt T+M_1R_1=R_g,
\]
which is (2.7).  Equation (2.2) reads
$L_\alpha x=F\cos(\omega\cdot)-g(x')$ in $L_T^2$; Lemma 1.3 yields (2.8).
$\square$

*(In the sequel $R_g=M_0\sqrt T+M_1R_1$ and constants may be absorbed
without changing the argument.)*

### 2.4 Existence without monotonicity

**Theorem 2.3 (Existence).**  Assume (G), $m,a,c,k>0$, $0\le\alpha\le2$ and
$F\in\mathbb R$.  Then (2.2) has at least one $T$-periodic solution
$x\in H_T^2$.  If in addition $g$ is odd, then (2.2) has a $T/2$-antiperiodic
solution, i.e. $x(t+T/2)=-x(t)$ for all $t$.

**Proof.**  Fix $N\ge1$ and let
\[
V_N=\operatorname{span}_{\mathbb R}\{1,\cos(n\omega t),\sin(n\omega t):1\le n\le N\}
\subset H_T^2
\]
with the $H^2$ norm, and let $P_N$ be the orthogonal projection in $L^2$.
For $\theta\in[0,1]$ put
\[
g_\theta(v)=\theta g(v)+(1-\theta)v .
\]
Then $g_\theta$ is continuous, $g_\theta(0)=0$,
$v\,g_\theta(v)=\theta v g(v)+(1-\theta)v^2\ge0$,
and
$|g_\theta(v)|\le M_0+(M_1+1)|v|$, uniformly in $\theta$.
Define the continuous map
\[
\Phi_\theta:V_N\to V_N,\qquad
\Phi_\theta(x)=P_N\bigl(L_\alpha x+g_\theta(x')-F\cos(\omega t)\bigr).
\]
We claim that every zero of $\Phi_\theta$ in $V_N$ satisfies the a priori
bound $\|x\|_{H^2}\le R$, with $R$ independent of $\theta$ and $N$.  Indeed,
if $\Phi_\theta(x)=0$, testing the projected equation against
$x'\in V_N$ is legitimate and yields, exactly as in Proposition 2.1,
\[
aT\sin\frac{\pi\alpha}{2}Q_\alpha(x)^2
+\int_0^T g_\theta(x')x'\,dt
=F\omega\int_0^T\sin(\omega t)x(t)\,dt .
\]
Here the term $c\|x'\|_2^2$ is part of $\int h_\theta x'$ if we write
$h_\theta=cv+g_\theta$; more directly, testing against $x'$ gives
$c\|x'\|_2^2+\int g_\theta(x')x'$, both nonnegative.  The same Poincar\'e
estimate as in Lemma 2.3 yields
$\|x'\|_2\le R_1$.  Integrating the projected equation against $1\in V_N$
gives $k\bar x+\overline{g_\theta(x')}=0$, and the uniform linear-growth
bound gives (2.6) with a uniform constant.  Hence
$\|g_\theta(x')\|_2\le R_g'$ uniformly, and Lemma 1.3 gives (2.8) with a
constant independent of $\theta$ and $N$ (for fixed $\alpha$).  Choose
$R>R_{H^2}(\alpha)$.

On the boundary of the ball $B_R\subset V_N$, $\Phi_\theta$ has no zeros for
any $\theta\in[0,1]$, so by homotopy invariance of the Brouwer degree,
$\deg(\Phi_\theta,B_R,0)$ is independent of $\theta$.  At $\theta=0$,
$\Phi_0(x)=P_N((L_\alpha+\partial_t)x-F\cos)$ (since $g_0(v)=v$ enters through $x'$); the linear
operator $L_\alpha+\partial_t=L_\alpha+D_T^1$ has symbols $\ell_n(\alpha)+in\omega$, whose imaginary
part is $I_n(\alpha)+n\omega>0$ for $n\ge1$ (and negative for $n\le-1$),
hence is invertible on $V_N$, and its unique zero has degree
$\operatorname{sign}\det\Phi_0=\pm1\ne0$.  Therefore
$\deg(\Phi_1,B_R,0)\ne0$, and there exists
$x_N\in V_N$, $\|x_N\|_{H^2}\le R$, satisfying
\[
L_\alpha x_N=P_N\bigl(F\cos(\omega t)-g(x_N')\bigr).
\tag{2.10}
\]

Since $(x_N)$ is bounded in $H_T^2$, the compact embedding
$H_T^2\hookrightarrow C_T^1$ (in one dimension $H^2\subset C^{1,1/2}$ and
$H^2$ is compactly embedded in $C^1$; equivalently $x_N'$ is bounded in
$H^1$ and hence precompact in $C^0$) gives a subsequence, still denoted
$x_N$, and $x\in H_T^2$ such that
\[
x_N\to x\quad\text{in }C_T^1,\qquad
x_N\rightharpoonup x\quad\text{weakly in }H_T^2.
\]
In particular $x_N'\to x'$ uniformly, so $g(x_N')\to g(x')$ uniformly
(because $g$ is uniformly continuous on the compact range of the
convergent sequence $x_N'$).  Also $P_N\to I$ strongly on $L^2$.  Passing
to the limit in (2.10) (the left side converges weakly in $L^2$ to
$L_\alpha x$, the right side strongly in $L^2$ to
$F\cos(\omega t)-g(x')$) gives $L_\alpha x=F\cos(\omega t)-g(x')$, i.e.
(2.2).  This proves existence.

If $g$ is odd, replace $V_N$ by
\[
V_N^{\rm odd}=\operatorname{span}_{\mathbb R}
\{\cos(n\omega t),\sin(n\omega t):1\le n\le N,\ n\ \text{odd}\},
\]
the space of $T/2$-antiperiodic trigonometric polynomials.  It is invariant
under $L_\alpha$ and under $x\mapsto g(x')$ (oddness of $g$), and
$F\cos(\omega t)\in V_N^{\rm odd}$.  The same degree argument produces a
solution $x_N\in V_N^{\rm odd}$; the same compactness passage gives
$x\in H_T^2$ satisfying $x(t+T/2)=-x(t)$.  $\square$

### 2.5 Uniqueness, stability, and antiperiodicity

**Theorem 2.4 (Uniqueness and continuity in the forcing amplitude).**
Assume (G), $m,a,c,k>0$, $0\le\alpha\le2$.
1. If $g$ is nondecreasing, or if $g$ is Lipschitz with constant $L<c$,
   then the $T$-periodic solution of (2.2) is unique.
2. More generally, for $0<\alpha<2$, uniqueness holds whenever the total
   friction law $h(v)=cv+g(v)$ is nondecreasing.
3. If $g$ is Lipschitz with constant $L<c$ and $x_F$, $x_{F'}$ are the
   solutions corresponding to $F,F'$, then
   \[
   \|x_F'-x_{F'}'\|_2\le
   \frac{|F-F'|\sqrt{T/2}}{c-L},
   \tag{2.11}
   \]
   and consequently $\|x_F-x_{F'}\|_{H^2}\to0$ as $F'\to F$.

**Proof.**  Let $x,y\in H_T^2$ be two solutions, $w=x-y$.  Then
\[
m w''+aD_T^\alpha w+c w'+kw+g(x')-g(y')=0.
\]
Test with $w'\in H_T^1$:
\[
0=\int_0^T\Bigl(mw''w'+a(D_T^\alpha w)w'+c(w')^2+kww'
+\bigl(g(x')-g(y')\bigr)w'\Bigr)\,dt .
\]
The $m$- and $k$-terms vanish, and by (1.6) the fractional term equals
$aT\sin(\pi\alpha/2)Q_\alpha(w)^2$.  Thus
\[
aT\sin\frac{\pi\alpha}{2}Q_\alpha(w)^2
+\int_0^T\bigl(h(x')-h(y')\bigr)(x'-y')\,dt=0,
\tag{2.12}
\]
where $h=cv+g$.

If $g$ is nondecreasing, then $h$ is strictly increasing with
$(h(v)-h(w))(v-w)\ge c(v-w)^2$, so the second term is at least
$c\|w'\|_2^2\ge0$.  If $g$ is Lipschitz with constant $L<c$, then
\[
\bigl(h(x')-h(y')\bigr)(x'-y')
=c(x'-y')^2+\bigl(g(x')-g(y')\bigr)(x'-y')
\ge (c-L)(x'-y')^2,
\]
so again the second term in (2.12) is $\ge0$ (and strictly positive unless
$w'=0$).  If $0<\alpha<2$ and only $h$ is nondecreasing, the second term is
already $\ge0$.  Since $\sin(\pi\alpha/2)>0$ for $0<\alpha<2$ and
$\sin(\pi\alpha/2)=0$ at the endpoints, in all cases (2.12) forces both
nonnegative terms to vanish.  For $0<\alpha<2$ this gives $Q_\alpha(w)=0$,
which by (1.3) means $\hat w_n=0$ for every $n\ne0$, so $w$ is constant.
For the endpoint cases, the Lipschitz/monotone-$g$ estimate gives
$\|w'\|_2=0$, so again $w$ is constant.  Inserting a constant $w$ into the
difference equation gives $kw=0$, hence $w=0$.

For (2.11), let $w=x_F-x_{F'}$; the difference equation has right side
$(F-F')\cos(\omega t)$.  Testing with $w'$ and using the Lipschitz estimate
$(c-L)\|w'\|_2^2\le (F-F')\omega\int_0^T\sin(\omega t)w(t)\,dt$, the same
Poincar\'e bound as in Lemma 2.3 gives
$(c-L)\|w'\|_2^2\le |F-F'|\sqrt{T/2}\|w'\|_2$, which is (2.11).  The mean
estimate (2.9) applied to $w$ gives
$|\bar w|\le L\|w'\|_1/(kT)\le L\|w'\|_2/(k\sqrt T)\to0$, and (1.2) gives
$w\to0$ in $L^2$; then $L_\alpha^{-1}$ (Lemma 1.3) gives
$w\to0$ in $H^2$.  $\square$

**Theorem 2.5 (Antiperiodicity and zero mean).**  Let (G) hold and assume
$g$ is odd.  Then:
1. the solution constructed in the odd subspace of Theorem 2.3 is
   $T/2$-antiperiodic and has mean zero;
2. if uniqueness holds (under the assumptions of Theorem 2.4), then every
   $T$-periodic solution is $T/2$-antiperiodic and has mean zero.

**Proof.**  Part 1 is contained in Theorem 2.3.  For part 2, if $x$ solves
(2.2), define $\tilde x(t):=-x(t+T/2)$.  Since $g$ is odd and
$F\cos(\omega(t+T/2))=-F\cos(\omega t)$, one checks using the translation
commutation of $D_T^\alpha$ that $\tilde x$ also solves (2.2).  By
uniqueness $\tilde x=x$, i.e. $x(t+T/2)=-x(t)$.  Integrating over $[0,T]$
gives
$\int_0^T x=\int_0^{T/2}x+\int_{T/2}^T x=0$.  $\square$

---

## 3. Exact linear response and two order counterexamples

### 3.1 Linear friction $g=0$

For $g\equiv0$ the equation is linear,
\[
m x''+aD_T^\alpha x+c x'+kx=F\cos(\omega t).
\tag{3.1}
\]

**Proposition 3.1 (Exact harmonic response and cycle work).**  Let
$m,a,c,k>0$, $0\le\alpha\le2$, $F\in\mathbb R$, and define
\[
\ell_1(\alpha)=R+iI,\qquad
R=k-m\omega^2+a\omega^\alpha\cos\frac{\pi\alpha}{2},\qquad
I=a\omega^\alpha\sin\frac{\pi\alpha}{2}+c\omega .
\tag{3.2}
\]
Then $I>0$, and the unique $T$-periodic solution of (3.1) is
\[
x(t)=\operatorname{Re}\bigl(Xe^{i\omega t}\bigr),\qquad
X=\frac{F}{\ell_1(\alpha)},\qquad
|x|_{\max}=\frac{|F|}{\sqrt{R^2+I^2}},
\tag{3.3}
\]
with phase lag $\arg\ell_1(\alpha)\in(0,\pi)$ (for $F>0$).  Its work per
period is
\[
\boxed{\;
W(\alpha):=\int_0^T F\cos(\omega t)x'(t)\,dt
=\pi F^2\,\frac{I}{R^2+I^2}>0,
\;}
\tag{3.4}
\]
equivalently
\[
W(\alpha)=\pi\Bigl(a\omega^\alpha\sin\frac{\pi\alpha}{2}+c\omega\Bigr)
\frac{F^2}{\bigl(k-m\omega^2+a\omega^\alpha\cos\frac{\pi\alpha}{2}\bigr)^2
+\bigl(a\omega^\alpha\sin\frac{\pi\alpha}{2}+c\omega\bigr)^2}.
\]

**Proof.**  By (1.3), the Fourier coefficients of $D_T^\alpha x$ are
$(in\omega)^\alpha\hat x_n$.  Thus (3.1) has Fourier coefficients
$\hat x_n=F/(2\ell_n)$ for $n=\pm1$ and $\hat x_n=0$ otherwise; since
$\ell_1\ne0$ and $\ell_{-1}=\overline{\ell_1}$, this gives (3.3).  For the
work, either integrate directly or use $x(t)=\frac12(Xe^{i\omega t}+\bar Xe^{-i\omega t})$:
\[
W=\int_0^T F\cos(\omega t)\,x'(t)\,dt
=F\omega\int_0^T\sin(\omega t)x(t)\,dt .
\]
With $x(t)=\frac12(Xe^{i\omega t}+\bar Xe^{-i\omega t})$ and
$\sin(\omega t)=(e^{i\omega t}-e^{-i\omega t})/(2i)$, only cross terms
survive; a direct computation gives
\[
W=\frac{\pi F^2 I}{R^2+I^2}.
\]
Alternatively, apply the energy identity (2.4) to this solution:
\[
\mathcal D_{\rm fr}=aT\sin\frac{\pi\alpha}{2}\,Q_\alpha(x)^2
=\pi a\omega^\alpha\sin\frac{\pi\alpha}{2}\,|X|^2,
\qquad
\mathcal D_{\rm visc}=c\int_0^T(x')^2dt=\pi c\omega\,|X|^2,
\]
whose sum is $\pi I|X|^2=\pi F^2 I/(R^2+I^2)$.  $\square$

The quantity $R$ is the effective storage part and $I$ the loss part of the
dynamic stiffness $k-m\omega^2+a(i\omega)^\alpha+i c\omega$.  For the
springpot alone this reduces to the survey's storage/loss formulas
$E'(\omega)\propto\omega^\alpha\cos(\pi\alpha/2)$,
$E''(\omega)\propto\omega^\alpha\sin(\pi\alpha/2)$.

### 3.2 Cycle work need not be monotone in the fractional order

The following exact rational example disproves the natural intuition that
"increasing the fractional order increases dissipation".

**Proposition 3.2 (Non-monotonicity of $W(\alpha)$).**  Take
\[
m=10,\qquad a=4,\qquad c=1,\qquad k=1,\qquad \omega=\frac12 .
\tag{3.5}
\]
Then
\[
\frac{W(0)}{\pi F^2}=\frac1{13},\qquad
\frac{W(1/2)}{\pi F^2}=\frac5{13},\qquad
\frac{W(1)}{\pi F^2}=\frac5{17}.
\tag{3.6}
\]
In particular,
\[
W(0)<W(1/2)>W(1),
\]
so the map $\alpha\mapsto W(\alpha)$ is monotone in neither direction on
$[0,1]$.

**Proof.**  With $\omega=1/2$ and $a=4$, $m=10$, $k=1$, $c=1$:
- At $\alpha=0$: $\omega^0=1$, $\cos0=1$, $\sin0=0$, so
  $\ell_1(0)=1-\frac{10}{4}+4+i\frac12=\frac52+\frac i2$,
  $|\ell_1|^2=\frac{13}{2}$, $I=\frac12$, hence
  $W(0)/(\pi F^2)=\frac{1/2}{13/2}=\frac1{13}$.
- At $\alpha=1$: $\omega^1=\frac12$, and
  $4\cdot\frac12\cdot e^{i\pi/2}=2i$, so
  $\ell_1(1)=1-\frac{10}{4}+2i+\frac i2=-\frac32+\frac52i$,
  $|\ell_1|^2=\frac{17}{2}$, $I=\frac52$, hence
  $W(1)/(\pi F^2)=\frac{5/2}{17/2}=\frac5{17}$.
- At $\alpha=\frac12$: $\omega^{1/2}=1/\sqrt2$ and
  $4\cdot\frac1{\sqrt2}e^{i\pi/4}=2(1+i)$; hence
  $\ell_1(\frac12)=1-\frac{10}{4}+2(1+i)+\frac i2=\frac12+\frac52 i$,
  $|\ell_1|^2=\frac{13}{2}$, $I=2+\frac12=\frac52$, and
  $W(\frac12)/(\pi F^2)=\frac{5/2}{13/2}=\frac5{13}$.
Since $\frac1{13}<\frac5{13}$ and $\frac5{17}<\frac5{13}$, (3.6) follows,
and the sequence of values rules out both nondecreasing and nonincreasing
behavior.  $\square$

The exact values are verified symbolically in `verify_linear.py` (output
`verify_linear_output.txt`, Section 1), and the energy identity is checked
independently by quadrature there (Section 2).

### 3.3 Order zero is not "no fractional term"

A subtle point of the periodic Weyl calculus is that $D_T^0$ is **not** the
zero operator: by Lemma 1.1, $D_T^0=P_0$ is the projection onto zero-mean
functions.  This produces a genuine discontinuity of the periodic response
as $\alpha\downarrow0$, even for the linear equation.

**Proposition 3.3 (Order-zero resonance and failure of naive limits).**
Take
\[
m=2,\qquad a=1,\qquad c=0,\qquad k=1,\qquad \omega=1,\qquad F\ne0,
\tag{3.7}
\]
so $T=2\pi$ and the equation is
\[
2x''+D_T^\alpha x+x=F\cos t .
\tag{3.8}
\]
Then:
1. for every $\alpha\in(0,1]$ (indeed $0<\alpha<2$) there is a unique
   $T$-periodic solution, of maximal amplitude
   \[
   |x_\alpha|_{\max}
   =\frac{|F|}{|e^{i\pi\alpha/2}-1|}
   =\frac{|F|}{2\sin(\pi\alpha/4)};
   \tag{3.9}
   \]
2. as $\alpha\downarrow0$,
   \[
   |x_\alpha|_{\max}\sim \frac{2|F|}{\pi\alpha}\longrightarrow+\infty ;
   \tag{3.10}
   \]
3. at $\alpha=0$, with the correct operator $D_T^0=P_0$, equation (3.8) has
   **no** $T$-periodic solution for $F\ne0$;
4. if one naively defines $D_T^0=0$, equation (3.8) has the finite solution
   $x(t)=-F\cos t$.

**Proof.**  Here $\ell_1(\alpha)=1-2\cdot1^2+1\cdot(i)^\alpha
=-1+e^{i\pi\alpha/2}$.  For $0<\alpha<2$, its imaginary part
$\sin(\pi\alpha/2)>0$, so $\ell_1(\alpha)\ne0$; Proposition 3.1 gives
(3.9).  Since $|e^{i\theta}-1|=2\sin(\theta/2)$ for $0<\theta<\pi$, we get
(3.9), and $\sin(\pi\alpha/4)\sim\pi\alpha/4$ gives (3.10).

At $\alpha=0$, $D_T^0=P_0$ multiplies the first harmonic by $1$, so the
symbol at $n=\pm1$ is $\ell_1(0)=-1+1=0$.  The Fourier coefficient of
$F\cos t$ at $n=1$ is $F/2\ne0$, so no periodic solution exists.  If instead
$D_T^0$ were set to $0$, the symbol at $n=\pm1$ would be $-1$, giving
$\hat x_1=F/2\cdot(-1)^{-1}=-F/2$ and $x=-F\cos t$.  $\square$

This example also explains why the order-zero limit is a singular perturbation
of the periodic problem: the correct $\alpha\rightarrow0$ limit keeps the
term $aP_0x$, i.e. shifts the effective stiffness from $k$ to $k+a$ on
zero-mean modes, while the naive limit drops it.  In the non-resonant case
$k+a-m\omega^2\ne0$ the correct limit is finite but still differs from the
naive one; at $k+a=m\omega^2$ it blows up as above.  The numeric table in
`verify_linear_output.txt` (Section 3) checks (3.9)--(3.10).

---

## 4. Continuity in the fractional order

The next result shows that within the uniqueness class the periodic response
depends continuously on $\alpha$, up to the endpoint obstruction exhibited
in Proposition 3.3.

**Theorem 4.1 (Order continuity on $[0,2)$).**  Let $m,a,c,k>0$ and (G)
hold.  Suppose either $g$ is nondecreasing or $g$ is Lipschitz with constant
$L<c$.  Let $\alpha_j\in[0,2)$ and $\alpha_j\to\alpha_*\in[0,2)$.  Let
$x_j,x_*\in H_T^2$ be the unique $T$-periodic solutions of (2.2) for
$\alpha_j,\alpha_*$ respectively.  Then
\[
x_j\to x_*\quad\text{in }H_T^2\ \text{and in }C_T^1 .
\tag{4.1}
\]
(If $0<\alpha_*<2$ and only the total friction $h=cv+g$ is nondecreasing,
the same conclusion holds.)

**Proof.**  Since $\alpha_*\in[0,2)$, choose $\alpha_+$ with
$\max\{\alpha_*, \limsup_j\alpha_j\}<\alpha_+<2$; for all large $j$,
$\alpha_j\in[0,\alpha_+]$.  By Lemma 2.3, the a priori H$^1$ bounds
(2.5)--(2.6) are uniform in $\alpha$, and by Lemma 1.3 the inverse operator
$L_{\alpha}^{-1}:L_T^2\to H_T^2$ has a bound uniform over
$\alpha\in[0,\alpha_+]$.  Hence
\[
\|x_j\|_{H^2}\le C(\alpha_+)\Bigl(|F|\sqrt{T/2}+M_0\sqrt T+M_1R_1\Bigr)
=:R_*,
\tag{4.2}
\]
uniformly in $j$.

Passing to a subsequence (still denoted by $j$), compactness of
$H_T^2\hookrightarrow C_T^1$ and weak compactness of bounded balls in
$H_T^2$ give $x\in H_T^2$ such that
\[
x_j\to x\ \text{in }C_T^1,\qquad x_j\rightharpoonup x\ \text{weakly in }H_T^2.
\tag{4.3}
\]
In particular $x_j'\to x'$ uniformly, so $g(x_j')\to g(x')$ uniformly on
$[0,T]$ (continuous $g$ is uniformly continuous on the compact range of the
sequence).  We claim that $x$ solves (2.2) for $\alpha_*$.  It suffices to
test against any $\varphi\in C_T^\infty$:
\[
\int_0^T m x_j''\varphi
=\int_0^T m x_j\varphi'',
\]
which converges to $\int_0^T m x\varphi''$ by (4.3) (indeed $x_j\to x$ in
$C_T^1\subset L^2$).  Also $x_j'\to x'$ and $x_j\to x$ in $L^2$, so the
$c x_j'$ and $kx_j$ terms converge.  The nonlinear term
$g(x_j')\to g(x')$ uniformly.  For the fractional term, use the adjoint
representation on smooth periodic functions:
\[
\int_0^T (D_T^{\alpha_j}x_j)\varphi\,dt
=\int_0^T x_j(t)\,(D_T^{\alpha_j})^*\varphi(t)\,dt,
\tag{4.4}
\]
where $(D_T^\alpha)^*$ has Fourier multiplier
$\overline{(in\omega)^\alpha}=|n\omega|^\alpha e^{-i\pi\alpha\,\mathrm{sgn}(n)/2}$
on $n\ne0$ and $0$ on $n=0$.  Since $\varphi\in C_T^\infty$, its Fourier
coefficients decay rapidly; the multiplier differences tend to $0$ pointwise
and are bounded by $C(1+n^2)$ (as $\alpha_j\le\alpha_+<2$), so dominated
convergence gives $(D_T^{\alpha_j})^*\varphi\to(D_T^{\alpha_*})^*\varphi$
in $C_T^0$.  Together with $x_j\to x$ in $L^2$, (4.4) converges to
$\int_0^T (D_T^{\alpha_*}x)\varphi$.  Thus $x$ is a periodic solution of
(2.2) at $\alpha_*$.  By uniqueness at $\alpha_*$, $x=x_*$.  Therefore every
subsequence has the same limit, so the whole sequence satisfies (4.3).

It remains to upgrade weak H$^2$ to strong H$^2$.  We know
$x_j\rightharpoonup x_*$ in $H_T^2$ and hence, by compact embedding
$H_T^2\hookrightarrow H_T^s$ for every $s<2$, $x_j\to x_*$ strongly in
$H_T^s$ for every $s<2$.  Choose $s\in(\alpha_+,2)$.  Then
\[
\|D_T^{\alpha_j}(x_j-x_*)\|_2
\le C_s\|x_j-x_*\|_{H^s}\longrightarrow0
\]
because $\alpha_j\le\alpha_+<s$ and the multiplier $(in\omega)^{\alpha_j}$
is bounded on $H^s\to L^2$ uniformly.  Also, since $x_*\in H_T^2$ and
$\alpha_j\to\alpha_*$,
\[
\|D_T^{\alpha_j}x_*-D_T^{\alpha_*}x_*\|_2^2
=T\sum_{n\ne0}|(in\omega)^{\alpha_j}-(in\omega)^{\alpha_*}|^2|\hat x_{*,n}|^2
\longrightarrow0
\]
by dominated convergence (each summand tends to $0$ for fixed $n$, and it is
bounded by $C(1+n^2)^2|\hat x_{*,n}|^2$, summable because $x_*\in H_T^2$).
Hence
\[
D_T^{\alpha_j}x_j\to D_T^{\alpha_*}x_*\quad\text{in }L_T^2.
\tag{4.5}
\]
Now the difference of the equations at $\alpha_j$ and $\alpha_*$ gives
\[
m(x_j''-x_*'')= -a\bigl(D_T^{\alpha_j}x_j-D_T^{\alpha_*}x_*\bigr)
-c(x_j'-x_*')-k(x_j-x_*)-\bigl(g(x_j')-g(x_*')\bigr).
\]
The right side tends to $0$ in $L_T^2$ by (4.5), (4.3), and the uniform
convergence of $g(x_j')$.  Thus $x_j''\to x_*''$ in $L^2$, proving (4.1).
$\square$

The resonance in Proposition 3.3 shows that the hypothesis
$\alpha_*\in[0,2)$ with uniqueness/invertibility at the limit cannot simply
be dropped: at $c=0$, $\ell_1(0)=0$ and solutions blow up as
$\alpha\downarrow0$.  Continuity at the upper endpoint $\alpha=2$ is more
delicate for the uniform $H^2$ estimate (our proof of Lemma 1.3 does not
give a uniform constant as $\alpha\uparrow2$ in general), but the linear formula of
Proposition 3.1 is continuous at $\alpha=2$ whenever $\ell_1(2)\ne0$; see
the open problems in Section 7.

---

## 5. Nonlinear perturbation and failure of first-harmonic balance

Consider the equation with cubic nonlinear friction
\[
m x''+aD_T^\alpha x+c x'+kx+\varepsilon\,(x')^3=F\cos(\omega t),
\tag{5.1}
\]
where $m,a,c,k>0$, $0\le\alpha\le2$, $F\in\mathbb R$ and
$\varepsilon\in\mathbb R$.

**Theorem 5.1 (Analytic perturbation near the linear response).**  Fix
$m,a,c,k>0$, $0\le\alpha\le2$, $F\in\mathbb R$.  Let $x_0$ be the linear
solution of (5.1) at $\varepsilon=0$:
\[
x_0(t)=\operatorname{Re}\bigl(Xe^{i\omega t}\bigr),\qquad
X=\frac{F}{\ell_1(\alpha)}.
\tag{5.2}
\]
Then there exist $\varepsilon_0>0$ and a real-analytic map
$\varepsilon\mapsto x(\varepsilon)\in H_T^2$ for $|\varepsilon|<\varepsilon_0$
solving (5.1) with $x(0)=x_0$.  Moreover, in $H_T^2$,
\[
x(\varepsilon)=x_0+\varepsilon x_1+\varepsilon^2 r(\varepsilon),
\tag{5.3}
\]
where $r$ is analytic and bounded near $0$, and $x_1\in C_T^\infty$ is the
solution of
\[
L_\alpha x_1=-(x_0')^3 .
\tag{5.4}
\]
Writing $Y:=i\omega X$ (so $x_0'(t)=\operatorname{Re}(Ye^{i\omega t})$), the
Fourier coefficients of $x_1$ are
\[
\widehat{x_1}_3=-\frac{1}{8}\frac{Y^3}{\ell_3(\alpha)},\qquad
\widehat{x_1}_1=-\frac{3}{8}\frac{|Y|^2Y}{\ell_1(\alpha)},\qquad
\widehat{x_1}_{-n}=\overline{\widehat{x_1}_n},
\tag{5.5}
\]
and all other coefficients vanish.  In particular,
\[
\widehat{x(\varepsilon)}_3
=-\frac{\varepsilon}{8}\frac{Y^3}{\ell_3(\alpha)}+O(\varepsilon^2)
\qquad(\varepsilon\to0),
\tag{5.6}
\]
so the maximal amplitude of the third harmonic is
\[
2\bigl|\widehat{x(\varepsilon)}_3\bigr|
=\varepsilon\,\frac{|Y|^3}{4|\ell_3(\alpha)|}+O(\varepsilon^2)
=\varepsilon\,\frac{\omega^3|F|^3}{4|\ell_1(\alpha)|^3|\ell_3(\alpha)|}
+O(\varepsilon^2).
\tag{5.7}
\]

**Proof.**  Let $\mathcal X=H_T^2$ and $\mathcal Z=L_T^2$, and define
\[
\Phi(x,\varepsilon)=L_\alpha x+\varepsilon(x')^3-F\cos(\omega t).
\]
Since $H_T^2\subset C_T^1$, $x\mapsto x'$ is bounded from $H_T^2$ into
$H_T^1$; in one dimension $H_T^1$ is a Banach algebra, so
$(x')^3\in H_T^1\subset L_T^2$ and $(x,\varepsilon)\mapsto\Phi(x,\varepsilon)$
is real analytic from $\mathcal X\times\mathbb R$ into $\mathcal Z$.  Indeed, the
derivative in $x$ is $D_x\Phi(x,\varepsilon)[h]
=L_\alpha h+3\varepsilon(x')^2h'$, which is a bounded linear map
$H_T^2\to L_T^2$.  At $(x_0,0)$, $D_x\Phi=L_\alpha$, which is invertible by
Lemma 1.3.  The analytic implicit-function theorem yields $\varepsilon_0>0$
and an analytic map $\varepsilon\mapsto x(\varepsilon)\in H_T^2$ solving
$\Phi(x(\varepsilon),\varepsilon)=0$ with $x(0)=x_0$.  Differentiating at
$\varepsilon=0$ gives (5.4).  Since $x_0\in C_T^\infty$, (5.4) and
ellipticity of $L_\alpha$ give $x_1\in C_T^\infty$ and the Fourier formulas
below.  The Taylor remainder is analytic, hence $O(\varepsilon^2)$ in
$H_T^2$.

Now $x_0'=\operatorname{Re}(Ye^{i\omega t})=\frac12(Ye^{i\omega t}
+\bar Ye^{-i\omega t})$.  Cubing,
\[
(x_0')^3=\frac18\bigl(Y^3e^{3i\omega t}+\bar Y^3e^{-3i\omega t}\bigr)
+\frac38|Y|^2\bigl(Ye^{i\omega t}+\bar Ye^{-i\omega t}\bigr).
\]
Hence the nonzero Fourier coefficients of $(x_0')^3$ are
$\widehat{(x_0')^3}_3=Y^3/8$, $\widehat{(x_0')^3}_1=3|Y|^2Y/8$ and their
conjugates at $-3,-1$.  Since $L_\alpha e^{in\omega t}=\ell_n(\alpha)e^{in\omega t}$, equation (5.4) gives (5.5).  The formula (5.7) follows from
$|Y|=\omega|X|=\omega|F|/|\ell_1(\alpha)|$ and
$|\ell_3(\alpha)|\ne0$ (its imaginary part is $a(3\omega)^\alpha
\sin(\pi\alpha/2)+3c\omega>0$).  $\square$

**Corollary 5.2 (First-harmonic balance is never exact for $g=\varepsilon v^3$).**
Let $F\ne0$, $\varepsilon\ne0$, and $0\le\alpha\le2$.  Then no
$T$-periodic solution of (5.1) can be a pure first harmonic
$A\cos(\omega t)+B\sin(\omega t)$.  Indeed, for such an $x$ the third
Fourier coefficient of $L_\alpha x$ vanishes, while the third coefficient of
$\varepsilon(x')^3$ equals
$\varepsilon(i\omega\hat x_1)^3\ne0$ whenever $\hat x_1\ne0$; if
$\hat x_1=0$ then $x$ is constant and cannot solve the equation for $F\ne0$.

More quantitatively, (5.7) gives the exact leading third-harmonic amplitude
which a single-harmonic balance misses.  For the parameter choice
\[
m=a=c=k=1,\qquad \alpha=\frac12,\qquad \omega=1,\qquad F=\frac12,
\tag{5.8}
\]
one has
\[
\ell_1=1+e^{i\pi/4}+i=\Bigl(\frac1{\sqrt2}\Bigr)
+i\Bigl(1+\frac1{\sqrt2}\Bigr)
=0.70710678\ldots+1.70710678\ldots\,i,
\]
\[
X=\frac{0.5}{\ell_1}=0.103553390593\ldots-0.25\,i,
\]
and the predicted coefficient of $\varepsilon$ in the third-harmonic peak is
\[
\frac{|Y|^3}{4|\ell_3|}=6.203906048620\times10^{-4}.
\]
A Fourier collocation solution of the full nonlinear problem at
$\varepsilon=0.04,0.02,0.01,0.005$ gives relative errors
$4.15\times10^{-3},2.08\times10^{-3},1.04\times10^{-3},
5.21\times10^{-4}$ and error divided by $\varepsilon^2$ equal to
$6.44\times10^{-5},6.45\times10^{-5},6.46\times10^{-5},
6.46\times10^{-5}$, confirming the $O(\varepsilon^2)$ remainder of
Theorem 5.1.  The script also verifies the exact energy identity (2.4) to
$10^{-14}$ and confirms numerically that for odd $g$ all even Fourier
coefficients vanish (antiperiodicity).  See `verify_nonlinear.py` and
`verify_nonlinear_output.txt`.


### 5.1 A general smooth perturbation and the mean-displacement expansion

The special cubic calculation extends to every smooth bounded friction.

**Proposition 5.3 (Smooth perturbation).**  Let $g:\mathbb R\to\mathbb R$ be
$C^2$ with $g(0)=0$ and with $g,g',g''$ bounded on $\mathbb R$.  Let
$x_0$ be the linear solution (5.2), and let
\[
L_\alpha x_1=-g(x_0').
\tag{5.9}
\]
Then there exist $\varepsilon_0>0$ and a $C^1$ family
$\varepsilon\mapsto x(\varepsilon)\in H_T^2$ for $|\varepsilon|<\varepsilon_0$
solving
\[
m x''+aD_T^\alpha x+c x'+kx+\varepsilon g(x')=F\cos(\omega t)
\tag{5.10}
\]
with $x(0)=x_0$, such that
\[
x(\varepsilon)=x_0+\varepsilon x_1+o(\varepsilon)\quad\text{in }H_T^2,
\qquad
\bar x(\varepsilon)=-\frac{\varepsilon}{k}\,\overline{g(x_0')}+o(\varepsilon).
\tag{5.11}
\]
If, in addition, $g$ is a polynomial, then the branch is real analytic in
$\varepsilon$ (the Nemytskii map is then polynomial).

**Proof.**  The map
$\Phi:H_T^2\times\mathbb R\to L_T^2$,
$\Phi(x,\varepsilon)=L_\alpha x+\varepsilon g(x')-F\cos(\omega t)$,
is $C^2$: the map $x\mapsto x'$ is bounded $H_T^2\to H_T^1\subset C_T$, the
composition $x'\mapsto g(x')$ is continuous $H_T^2\to C_T$, and its first two
derivatives are
\[
D_x\Phi(x,\varepsilon)[h]=L_\alpha h+\varepsilon g'(x')h',
\]
\[
D_{xx}\Phi(x,\varepsilon)[h,k]
=\varepsilon g''(x')h'k',
\]
which are bounded maps $H_T^2\to L_T^2$ (for the second derivative use
$H_T^1\subset L^\infty$, so $h',k'\in L^\infty$ and the product is in $L^2$
because $g''$ is bounded).  At $(x_0,0)$,
$D_x\Phi(x_0,0)=L_\alpha$, which is invertible by Lemma 1.3.  The
implicit-function theorem gives the $C^1$ branch $x(\varepsilon)$ and the
expansion $x(\varepsilon)=x_0+\varepsilon x_1+o(\varepsilon)$ with
$L_\alpha x_1=-g(x_0')$.  The mean of (5.10) is
$k\bar x(\varepsilon)
=-\varepsilon\,\overline{g(x'(\varepsilon))}$; by the $H_T^1$ (hence
$C_T$) convergence $x'(\varepsilon)\to x_0'$ and continuity of $g$, this
gives the second formula in (5.11).  If $g$ is a polynomial, the Nemytskii
map $x\mapsto g(x')$ is analytic $H_T^2\to L_T^2$ (using the Banach-algebra
property of $H_T^1$ and its embedding into $C_T$), so the analytic
implicit-function theorem gives an analytic branch.  $\square$

**Corollary 5.4 (Mean displacement for asymmetric friction).**  Apply
Proposition 5.3 to
\[
g_\beta(v)=\frac{v}{1+v^2}\bigl(1+\beta\tanh v\bigr),\qquad 0<\beta<1,
\]
which is $C^2$ with bounded derivatives, satisfies
$g_\beta(0)=0$ and $v\,g_\beta(v)\ge0$, and is not odd.  Since
$x_0'$ has a symmetric distribution and
$g_\beta(v)+g_\beta(-v)=2\beta v\tanh v/(1+v^2)>0$ for $v\ne0$,
one has $\overline{g_\beta(x_0')}>0$.  Hence (5.11) gives
\[
\bar x(\varepsilon)
=-\frac{\varepsilon}{k}\,\overline{g_\beta(x_0')}+o(\varepsilon)<0
\]
for small $\varepsilon>0$ (with $F>0$).  Thus zero-mean harmonic forcing
produces a nonzero mean displacement when the friction is not odd; for odd
$g$ and uniqueness, Theorem 2.5 forces $\bar x=0$.

---

## 6. Friction-law classes: dissipativity versus monotonicity

The existence theorem only uses pointwise dissipativity (G2) and growth,
whereas the uniqueness theorem in its basic form uses monotonicity.  The
following elementary examples show that these are genuinely different
classes.

**Proposition 6.1 (Dissipativity, convex potentials, and the Stribeck
threshold).**
1. Let $g:\mathbb R\to\mathbb R$ be continuous.  There exists a convex
   $C^1$ function $\Phi:\mathbb R\to\mathbb R$ with $\Phi'=g$ if and only if
   $g$ is nondecreasing.  If $\Phi$ is only assumed convex and l.s.c. and
   $g$ is single-valued with $\partial\Phi=\{g\}$, then $g$ is still
   nondecreasing.
2. If $g$ is nondecreasing and $g(0)=0$, then $v\,g(v)\ge0$ for all $v$.
   The converse fails.
3. The bounded odd function
   \[
   g_0(v)=\frac{v}{1+v^2}
   \tag{6.1}
   \]
   satisfies (G1), (G2), (G3) and is not monotone: $g_0'(v)
   =(1-v^2)/(1+v^2)^2<0$ for $|v|>1$.  Moreover $g_0$ has no convex
   dissipation potential in the sense of item 1.
4. For $c>0$ define the smooth Stribeck-type total law
   \[
   h_c(v)=c v+\frac{v}{1+v^2}.
   \tag{6.2}
   \]
   Then $v\,h_c(v)\ge0$ for all $v$, $h_c$ is odd and grows linearly, and
   \[
   h_c'(v)=c+\frac{1-v^2}{(1+v^2)^2},\qquad
   \min_{v\in\mathbb R}h_c'(v)=c-\frac18
   \tag{6.3}
   \]
   (attained at $|v|=\sqrt3$).  Thus $h_c$ is nondecreasing if and only if
   $c\ge\frac18$, and is nonmonotone (with a negative-slope branch at
   moderate velocities) for $0<c<\frac18$.  For every $c>0$ it is
   pointwise dissipative.

**Proof.**  (1) If $\Phi$ is $C^1$ and convex, then $\Phi'$ is
nondecreasing.  Conversely, if $g$ is continuous and nondecreasing, then
$\Phi(v)=\int_0^v g(s)\,ds$ is $C^1$ and convex with $\Phi'=g$.  If
$\partial\Phi=\{g\}$ for a convex l.s.c. $\Phi$, then for any $v,w$ the
subgradient inequalities give
$\Phi(w)\ge\Phi(v)+g(v)(w-v)$ and
$\Phi(v)\ge\Phi(w)+g(w)(v-w)$; adding gives
$(g(v)-g(w))(v-w)\ge0$.

(2) If $g$ is nondecreasing and $g(0)=0$, then for $v>0$,
$g(v)\ge g(0)=0$, so $vg(v)\ge0$; for $v<0$, $g(v)\le0$, so again
$vg(v)\ge0$.

(3) Clearly $v g_0(v)=v^2/(1+v^2)\ge0$, $g_0(0)=0$, $|g_0|\le\frac12$.
The derivative computation shows $g_0'(v)<0$ for $|v|>1$; hence $g_0$ is not
nondecreasing and, by (1), cannot be the derivative of a convex $C^1$
potential.

(4) Since $v\,h_c(v)=v^2(c+1/(1+v^2))\ge0$, dissipativity holds.  For the
derivative,
\[
g_0'(v)=\frac{(1+v^2)-2v^2}{(1+v^2)^2}
=\frac{1-v^2}{(1+v^2)^2}.
\]
Putting $y=v^2\ge0$, the function $(1-y)/(1+y)^2$ has derivative
$(y-3)/(1+y)^3$, so its minimum on $y\ge0$ is at $y=3$, with value
$(1-3)/16=-1/8$.  Hence $\min h_c'=c-1/8$.  If $c\ge1/8$, then
$h_c'\ge0$ everywhere, so $h_c$ is nondecreasing.  If $0<c<1/8$, then
$h_c'<0$ near $|v|=\sqrt3$, so $h_c$ is nonmonotone.  Near $v=0$,
$h_c'(0)=c+1>0$ and for large $|v|$, $h_c'(v)\to c>0$, so the graph rises,
falls, and rises again: the smooth Stribeck shape.  $\square$

**Remark 6.2 (What the theorems give for $h_c$).**  With the splitting
$h_c(v)=cv+g_0(v)$, $g_0$ satisfies all existence hypotheses, so Theorem 2.3
gives at least one periodic solution for every forced problem with
$h=h_c$, every $c>0$, every $F$, and every $\alpha\in[0,2]$.  If
$c\ge1/8$, the total law $h_c$ is nondecreasing, so for $0<\alpha<2$
uniqueness follows from Theorem 2.4(2); if $c>1$ (so that
$\operatorname{Lip}(g_0)=1<c$), uniqueness for all $\alpha\in[0,2]$ follows
from part 1 of Theorem 2.4.  For $0<c<1/8$ and small $\alpha$ the total law
is nonmonotone; the uniqueness theorem does not apply, and deciding whether
multiple periodic solutions actually occur is left as an open problem in
Section 7.

**Remark 6.3 (Nonzero mean displacement from non-odd friction).**  Equation
(2.9), $k\bar x=-\overline{g(x')}$, shows that a non-odd dissipative
friction law under zero-mean harmonic forcing can generate a nonzero mean
displacement.  A rigorous perturbative example is given in Corollary 5.4:
for $g_\beta(v)=v(1+\beta\tanh v)/(1+v^2)$ with $0<\beta<1$ one has
$\bar x(\varepsilon)=-(\varepsilon/k)\overline{g_\beta(x_0')}+o(\varepsilon)<0$
for small $\varepsilon>0$ and $F>0$.  By contrast, for odd $g$ and
uniqueness, Theorem 2.5 forces $\bar x=0$.

---

## 7. Relation to the project's Sonine-kernel inputs, and open problems

### 7.1 Relation to prior accepted results

The project's verified Sonine-kernel theory (survey,
`results/open_problem_7_2_findings.md`, and the accepted member reports
listed in `references.md`) concerns general fractional integral/derivative
pairs $(\kappa,k)$ on $(0,\infty)$ or finite intervals, with
$\kappa*k=1$ (or $h_n$), and establishes, among other things:

- the fundamental identities and the exact boundary defects for finite
  intervals and the half-line;
- positive non-completely-monotone admissible kernels, showing complete
  monotonicity is sufficient but not necessary for passivity;
- complete-monotone/Sonine relaxation criteria, Tauberian asymptotics, and
  non-identifiability gauges.

The power-law Sonine pair $\kappa=h_\alpha$, $k=h_{1-\alpha}$ corresponds,
for $0<\alpha<1$, to the Caputo derivative ${}^CD_{h_{1-\alpha}}$ on the
half-line.  In the periodic steady-state problem the translation-invariant
Weyl operator $D_T^\alpha$ has Fourier symbol $(in\omega)^\alpha$; its
positivity properties
\[
\operatorname{Re}(i\xi)^\alpha=|\xi|^\alpha\cos\frac{\pi\alpha}{2}\ge0
\quad(0\le\alpha\le1),\qquad
\sin\frac{\pi\alpha}{2}>0\quad(0<\alpha<2)
\]
are the frequency-domain algebraic counterparts of the passivity statements
for the Sonine power pair.  We do not re-prove the Sonine identity or the
complete-monotonicity criteria; the periodic theory here is distinct because
the Caputo derivative on an interval is not periodic (Remark 1.2), so the
correct periodic symbol is the Weyl multiplier rather than a finite-interval
Sonine operator.  The nonlinear energy identity (2.3) is the exact analogue
in the forced problem of the positive-loss identities for linear hereditary
laws, with the nonlinear friction dissipation added.

### 7.2 What is proved here (for `references.md`)

All theorems, propositions, lemmas and corollaries in Sections 1--6 are
proved in this report.  The verification scripts are:

- `verify_linear.py` / `verify_linear_output.txt`: exact symbolic values
  (3.6), numerical energy identity, order-zero table, Caputo nonperiodicity
  integral, Stribeck derivative;
- `verify_nonlinear.py` / `verify_nonlinear_output.txt`: Fourier
  collocation solution of (5.1), comparison with (5.7), energy residual,
  antiperiodicity, and a bounded monotone nonlinear friction check.

### 7.3 Open problems

1. **Nonuniqueness for nonmonotone dissipative friction.**  For
   $0<c<1/8$ in (6.2), or for $g(v)=v/(1+v^2)$ without viscous domination,
   the total friction is dissipative but nonmonotone.  Does (2.2) ever have
   more than one $T$-periodic solution for harmonic forcing?  A rigorous
   proof of a saddle-node bifurcation or a global uniqueness theorem in
   the dissipative class would be valuable.  (Our numerical tests in the
   Fourier collocation code are not used as proof here.)
2. **Endpoint $\alpha=2$ nonlinear continuity.**  The order-continuity proof
   uses uniform ellipticity on compact subsets of $[0,2)$; our proof of
   Lemma 1.3 does not yield a constant uniform as $\alpha\uparrow2$ because
   the real coefficient of $n^\alpha$ can compete with $-mn^2$ at
   intermediate frequencies.  Proving or disproving continuity at
   $\alpha=2$ for nonlinear $g$ is open.  (For linear $g=0$ it follows
   from (3.4) when $\ell_1(2)\ne0$.)
3. **Global existence for superlinear monotone friction.**  If
   $g(v)=\varepsilon v^3$ (monotone and dissipative but not of linear
   growth), does (2.2) have a $T$-periodic solution for every $F$?  The
   energy identity controls $\int|h(x')x'|$ but not $L^2$ of $g(x')$;
   existence in a Sobolev/Besov space is plausible, and uniqueness would
   follow from the pairing argument.  We only proved the local perturbative
   statement Theorem 5.1.
4. **Caputo initial-value transient to the Weyl periodic state.**  For the
   Caputo version of (2.2) with a prescribed prehistory, prove convergence
   as $t\to\infty$ to the periodic Weyl solution and determine the decay
   rate (Mittag--Leffler/power tail) uniformly in nonlinear friction.
5. **Non-sinusoidal/state-dependent friction and normal load.**  Coupling
   $h$ to a normal-load or temperature state, or allowing $h$ to be
   rate-and-state, leads to higher-dimensional fractional systems; the
   energy identity and degree method should extend, but the uniqueness
   threshold and order limits require new hypotheses.
6. **Exact Fourier-tail bounds.**  Estimate the tail
   $\sum_{|n|\ge2}|\hat x_n|^2$ for arbitrary smooth bounded $g$, and give
   rigorous error bounds for harmonic-balance/describing-function
   approximations beyond the first-order Theorem 5.1.
