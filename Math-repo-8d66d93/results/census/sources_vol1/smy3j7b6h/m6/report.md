# Space-fractional wave and Klein–Gordon equations: sharp propagation, tail and moment thresholds

## Scope and status

Let $d\ge 1$, $0<s\le 1$, and $m\ge 0$. We study the real-time space-fractional wave/Klein–Gordon Cauchy problem
$$
\partial_t^2u+(-\Delta)^s u+m^2u=0,\qquad u(0,\cdot)=f,\qquad \partial_tu(0,\cdot)=g. \tag{W$_{s,m}$}
$$
Here $(-\Delta)^s$ is the Riesz fractional Laplacian on $\mathbb R^d$, defined through the Fourier multiplier $|\xi|^{2s}$. Thus $s=1$ is the ordinary Laplacian and (W$_{1,m}$) is the Klein–Gordon equation ($m=0$: the wave equation). The spatial order is $2s\in(0,2]$.

The report establishes the following results.

* Exact Fourier representation, uniqueness in the energy space and exact energy conservation (Theorem 1).
* A sharp finite-propagation dichotomy: for $s=1$ and every $m\ge0$ the solution has finite speed $1$ (Theorem 2); for every $0<s<1$ every nondegenerate compactly supported initial displacement produces a non-compactly-supported solution for every $t\ne0$ (Theorem 3). This includes the resonant times $\sin(tm)=0$.
* Exact algebraic tails of the fundamental kernels $K_s,L_s$ for $0<s<1$, $m=0$, with the explicit coefficient
  \[
  A_{d,s}=\frac{2^{2s}s\,\Gamma(d/2+s)}{\pi^{d/2}\Gamma(1-s)}>0,
  \]
  namely $K_s(t,x)\sim \tfrac12 A_{d,s}t^2|x|^{-d-2s}$ and $L_s(t,x)\sim \tfrac16 A_{d,s}t^3|x|^{-d-2s}$ as $|x|\to\infty$ (Theorem 4).
* A sharp absolute-moment threshold for compactly supported smooth data: for $0<s<1$, any $p\ge0$ moment is finite iff $p<2s$ whenever the first tail coefficient is nonzero. Consequently the first moment has threshold $s=\tfrac12$; the second moment already diverges for every $0<s<1$ and is finite only at the wave endpoint $s=1$ (Theorem 5). For $s>\tfrac12$ the center of mass obeys the exact free-motion identity $M(t)=M_f+tM_g$ (Theorem 6).
* An explicit closed-form kernel for $s=\tfrac12$, $d=1$ in terms of Fresnel integrals (Theorem 7), which directly exhibits the positive $t^2/(2\pi|x|^2)$ tail.

All operator normalizations, branch choices and function spaces are stated below. Numerical checks are collected in `verify.py` and `verification_output.txt`; they corroborate the formulas but are not used as proofs.

---

## 1. Definitions, conventions and the exact solution

### Fourier transform

For $f\in\mathcal S(\mathbb R^d)$ (and then by duality for temperate distributions) put
\[
\widehat f(\xi)=\int_{\mathbb R^d}e^{-ix\cdot\xi}f(x)\,dx,\qquad
f(x)=\frac1{(2\pi)^d}\int_{\mathbb R^d}e^{ix\cdot\xi}\widehat f(\xi)\,d\xi .
\]
All coordinates below are dimensionless. In physical units, if $x$ has length $L$ and $t$ has time $T$, the balanced equation carries a coefficient $\kappa>0$ of dimension $L^{2s}T^{-2}$ in front of $(-\Delta)^s$, and $m$ has dimension $T^{-1}$; the normalization $\kappa=1$ amounts to choosing $T=L^s$ (so a speed parameter is absorbed into the time unit). For $s=1$ this is the usual unit wave speed. The whole-space problem has no spatial boundary condition: decay and regularity at infinity are encoded by membership in $H^s(\mathbb R^d)\times L^2(\mathbb R^d)$ (and, for data in $\mathcal S$, by rapidly decreasing test functions). No complex branch is needed for the operator, because $|\xi|^{2s}\ge0$ is unambiguous for real $\xi$; the only square-root branch used below is the principal branch with nonnegative real part in Lemma 2.1.
The Riesz fractional Laplacian is the nonnegative self-adjoint Fourier multiplier
\[
\widehat{(-\Delta)^s v}(\xi)=|\xi|^{2s}\widehat v(\xi),\qquad 0<s\le1.
\]
For $v\in H^s(\mathbb R^d)$ its quadratic form is
\[
\langle(-\Delta)^s v,v\rangle=\frac1{(2\pi)^d}\int_{\mathbb R^d}|\xi|^{2s}|\widehat v(\xi)|^2\,d\xi
=\frac{C_{d,s}}2\iint_{\mathbb R^{2d}}\frac{|v(x)-v(y)|^2}{|x-y|^{d+2s}}\,dy\,dx
\]
when $0<s<1$, with the standard normalization constant; the Fourier definition is the one used in all proofs and requires no branch choice. For $s=1$ it is $-\Delta$.

Let
\[
\omega_{s,m}(\xi)=\sqrt{|\xi|^{2s}+m^2}\qquad(\xi\in\mathbb R^d).
\]
For $m=0$ write $\omega_s(\xi)=|\xi|^s$.

### Energy space

Let $H^s(\mathbb R^d)=\{v\in L^2:|\xi|^s\widehat v\in L^2\}$ with norm
$\|v\|_{H^s}^2=\|v\|_2^2+\||\xi|^s\widehat v\|_2^2$. A solution of (W$_{s,m}$) with data $f\in H^s$, $g\in L^2$ is understood as the unique function
\[
u\in C(\mathbb R;H^s(\mathbb R^d))\cap C^1(\mathbb R;L^2(\mathbb R^d))\cap C^2(\mathbb R;H^{-s}(\mathbb R^d))
\]
satisfying the equation in $H^{-s}$.

### Theorem 1 (Exact solution, uniqueness and energy)

Let $d\ge1$, $0<s\le1$, $m\ge0$, $f\in H^s(\mathbb R^d)$ and $g\in L^2(\mathbb R^d)$. Then (W$_{s,m}$) has a unique energy solution, given for every real $t$ by
\[
\widehat u(t,\xi)=\widehat f(\xi)\cos\bigl(t\omega_{s,m}(\xi)\bigr)
+\widehat g(\xi)\frac{\sin\bigl(t\omega_{s,m}(\xi)\bigr)}{\omega_{s,m}(\xi)}, \tag{1.1}
\]
where the second quotient is interpreted as $t\widehat g(\xi)$ at $\xi=0$ when $m=0$ and as $\widehat g(\xi)\sin(tm)/m$ when $m>0$. The energy
\[
E_{s,m}(t)=\frac12\left(\|u_t(t)\|_{L^2}^2+
\frac1{(2\pi)^d}\int_{\mathbb R^d}|\xi|^{2s}|\widehat u(t,\xi)|^2\,d\xi
+m^2\|u(t)\|_{L^2}^2\right) \tag{1.2}
\]
is constant in $t$ and equals $E_{s,m}(0)$. If in addition $m=0$ and $f,g\in C_c^\infty(\mathbb R^d)$ (so that the solution is in $L^1$ for all $t$, as follows from Theorem 2 at $s=1$ and from the tail estimates of Lemma 3.2 for $0<s<1$), then
\[
\int_{\mathbb R^d}u(t,x)\,dx=\int_{\mathbb R^d}f(x)\,dx+t\int_{\mathbb R^d}g(x)\,dx. \tag{1.3}
\]

**Proof.** In Fourier variables the equation and initial conditions become, for each fixed $\xi$, the scalar harmonic oscillator
\[
\partial_t^2\widehat u+ (|\xi|^{2s}+m^2)\widehat u=0,\qquad
\widehat u(0,\xi)=\widehat f(\xi),\quad \partial_t\widehat u(0,\xi)=\widehat g(\xi).
\]
Its unique solution is (1.1). Since $\omega_{s,m}(\xi)\ge0$, $|\cos|\le1$ and $|\sin|\le1$ on the real line, (1.1) gives immediately the stated continuity in $t$ in the energy norm and uniqueness by Plancherel. Moreover, differentiating in $t$,
\[
|\partial_t\widehat u(t,\xi)|^2+\omega_{s,m}(\xi)^2|\widehat u(t,\xi)|^2
=\omega_{s,m}(\xi)^2|\widehat f(\xi)|^2+|\widehat g(\xi)|^2 \tag{1.2'}
\]
for every $t$ and a.e. $\xi$: the cross terms cancel in the expansion of the left side. Integrating (1.2') in $\xi$ and applying Plancherel yields (1.2). Finally, under the compact-support assumption $m=0$, $f,g\in C_c^\infty$, the solution is in $L^1$ (Theorem 2 when $s=1$ and the tail estimates below when $0<s<1$) and $\widehat f,\widehat g$ are continuous at $0$; passing to $\xi=0$ in (1.1) yields $\widehat u(t,0)=\widehat f(0)+t\widehat g(0)$. Since $\int_{\mathbb R^d}u(t,x)\,dx=\widehat u(t,0)$ for $u(t,\cdot)\in L^1$, this proves (1.3). $\square$

---

## 2. Sharp finite-propagation threshold

We use the distributional Paley–Wiener theorem: if a compactly supported distribution $v$ has support in the closed ball of radius $R$, then $\widehat v$ extends to an entire function of $\zeta\in\mathbb C^d$ satisfying
\[
|\widehat v(\zeta)|\le C(1+|\zeta|)^N e^{R|\operatorname{Im}\zeta|},
\qquad \zeta=\eta+i\theta.
\]
Conversely, such an entire bound implies that the inverse Fourier transform is supported in the ball of radius $R$.

### Lemma 2.1 (Entire exponential-type multipliers at $s=1$)

Let $m\ge0$ and $t\in\mathbb R$. Put
$$
W(\zeta)=(\zeta\cdot\zeta)+m^2,\qquad \zeta\in\mathbb C^d,
$$
where $\zeta\cdot\zeta=\sum_{j=1}^d\zeta_j^2$ is the complex bilinear extension. Then both
\[
H_0(\zeta)=\cos\bigl(t\sqrt{W(\zeta)}\bigr),\qquad
H_1(\zeta)=\frac{\sin\bigl(t\sqrt{W(\zeta)}\bigr)}{\sqrt{W(\zeta)}}
\]
are entire functions of $\zeta\in\mathbb C^d$. For $\zeta=\eta+i\theta$ they satisfy
\[
|H_0(\zeta)|\le e^{|t|\,|\theta|},\qquad |H_1(\zeta)|\le |t|e^{|t|\,|\theta|}. \tag{2.1}
\]

**Proof.** The Taylor series $\cos\sqrt z=\sum_{n\ge0}(-1)^n z^n/(2n)!$ and $\sin\sqrt z/\sqrt z=\sum_{n\ge0}(-1)^n z^n/(2n+1)!$ are entire in $z\in\mathbb C$ (the apparent square root is removable). Substituting the polynomial $z=W(\zeta)$ gives entire functions of $\zeta$.

To prove (2.1), write $A=|\eta|^2$, $B=|\theta|^2$, $C=\eta\cdot\theta$. Then
$W(\zeta)=(A-B+m^2)+2iC$ and, because $C^2\le AB$,
\[
|W(\zeta)|^2=(A-B+m^2)^2+4C^2\le (A+B+m^2)^2.
\]
If $\sqrt{W(\zeta)}=u+iv$ with $u\ge0$, then
\[
v^2=\frac{|W(\zeta)|-\operatorname{Re}W(\zeta)}2
\le\frac{(A+B+m^2)-(A-B+m^2)}2=B,
\]
so $|v|\le|\theta|$. Since $|\cos(t(u+iv))|\le e^{|t||v|}$ and
\[
\frac{\sin(t\sqrt W)}{\sqrt W}=\int_0^t \cos(\tau\sqrt W)\,d\tau,
\]
(2.1) follows. $\square$

### Theorem 2 (Finite propagation at $s=1$)

Let $s=1$, $m\ge0$, $t\in\mathbb R$, and suppose $f,g\in L^2(\mathbb R^d)$ are supported in the closed ball $\overline B(0,R)$. Then the unique energy solution satisfies
\[
\operatorname{supp} u(t,\cdot)\subset \overline B(0,R+|t|)\qquad\text{for every }t\in\mathbb R. \tag{2.2}
\]
In particular every compactly supported initial datum propagates with speed at most $1$, independently of $m\ge0$.

**Proof.** Since $f,g$ are supported in a bounded ball and belong to $L^2$, they belong to $L^1$, and
\[
|\widehat f(\eta+i\theta)|\le \|f\|_{L^1}e^{R|\theta|},\qquad
|\widehat g(\eta+i\theta)|\le \|g\|_{L^1}e^{R|\theta|}.
\]
The Fourier transform of the solution is
\[
\widehat u(t,\zeta)=\widehat f(\zeta)\cos\bigl(t\sqrt{\zeta\cdot\zeta+m^2}\bigr)
+\widehat g(\zeta)\frac{\sin\bigl(t\sqrt{\zeta\cdot\zeta+m^2}\bigr)}{\sqrt{\zeta\cdot\zeta+m^2}}.
\]
By Lemma 2.1 this extends to an entire function satisfying
\[
|\widehat u(t,\zeta)|\le \bigl(\|f\|_{L^1}+|t|\|g\|_{L^1}\bigr)e^{(R+|t|)|\operatorname{Im}\zeta|}.
\]
The Paley–Wiener theorem gives (2.2). $\square$

### Lemma 2.2 (A radial non-analyticity)

Let $0<s<1$, $m\ge0$, $t\ne0$, and define on $\mathbb R^d$
\[
\mathcal H_{s,m,t}(\xi)=\cos\left(t\sqrt{m^2+|\xi|^{2s}}\right). \tag{2.3}
\]
Then $\mathcal H_{s,m,t}$ is not $C^\infty$ in any neighborhood of $\xi=0$. More precisely, its Taylor-like radial expansion at $r=|\xi|=0$ contains a nonzero term $c\,r^\gamma$ with $c\ne0$ and $\gamma\notin2\mathbb N_0=\{0,2,4,\ldots\}$.

**Proof.** We distinguish three cases.

1. $m=0$:
   \[
   \mathcal H_{s,0,t}(r)=\cos(tr^s)=1-\frac{t^2}{2}r^{2s}+O(r^{4s}),
   \]
   and $2s\in(0,2)$ is not an even nonnegative integer.

2. $m>0$ and $\sin(tm)\ne0$: put $r=|\xi|$. Since
   \[
   \sqrt{m^2+r^{2s}}=m+\frac1{2m}r^{2s}+O(r^{4s}),
   \]
   Taylor expansion of $\cos$ gives
   \[
   \mathcal H_{s,m,t}(r)=\cos(tm)-\frac{t\sin(tm)}{2m}r^{2s}+O(r^{4s}),
   \]
   with nonzero coefficient of $r^{2s}$ and $2s\notin2\mathbb N_0$.

3. $m>0$ and $\sin(tm)=0$: write $u=r^{2s}$ and
   \[
   \sqrt{m^2+u}=m+a_1u+a_2u^2+\cdots,\qquad
   a_1=\frac1{2m}\ne0,\quad a_2=-\frac1{8m^3}\ne0.
   \]
   Because $\sin(tm)=0$, we have $\cos(tm)=\pm1$ and
   \[
   \mathcal H_{s,m,t}(r)=\cos(tm)\,\cos\!\bigl(t(a_1u+a_2u^2+\cdots)\bigr)
   =\cos(tm)\left[1-\frac{t^2}{2}a_1^2u^2-t^2a_1a_2u^3+O(u^4)\right].
   \]
   Thus there are nonzero coefficients of $r^{4s}$ and $r^{6s}$. If $4s$ is not an even integer we are done. If $4s$ is an even integer in $(0,4)$, the only possibility is $4s=2$, i.e. $s=\tfrac12$; then $6s=3\notin2\mathbb N_0$ and its coefficient $-t^2a_1a_2\cos(tm)$ is nonzero. In all cases a nonzero radial power $r^\gamma$ with $\gamma\notin2\mathbb N_0$ occurs.

A function of the form $r^\gamma$ on $\mathbb R^d$ with $\gamma>0$, $\gamma\notin2\mathbb N_0$, is not smooth at $r=0$ (its first non-integer or odd-order derivative fails to exist or is discontinuous). Linear combinations of distinct such powers cannot cancel the leading non-smooth term, and smooth terms cannot remove it. $\square$

### Theorem 3 (No finite propagation for every $0<s<1$)

Let $0<s<1$, $m\ge0$, and $t\ne0$. Let $f\in C_c^\infty(\mathbb R^d)$ be nonzero with $\widehat f(0)=\int_{\mathbb R^d}f\ne0$, and let $u$ be the solution of (W$_{s,m}$) with initial data $u(0)=f$, $u_t(0)=0$. Then $u(t,\cdot)$ is not compactly supported. The same conclusion holds if the roles of $f$ and $g$ are interchanged with $\widehat g(0)\ne0$ at times for which the corresponding multiplier is non-smooth.

**Proof.** The Fourier transform of the solution is
\[
\widehat u(t,\xi)=\widehat f(\xi)\,\mathcal H_{s,m,t}(\xi).
\]
Since $f\in C_c^\infty$, $\widehat f$ is entire and $\widehat f(0)\ne0$, hence $\widehat f$ is nonzero on some real neighborhood $U$ of $0$. Suppose for contradiction that $u(t,\cdot)$ were compactly supported as a distribution. Then its Fourier transform would extend to an entire function, hence be $C^\infty$ on $\mathbb R^d$; in particular $\widehat u(t,\cdot)$ would be $C^\infty$ on $U$. Dividing by the nonvanishing smooth function $\widehat f$ on $U$, we would obtain that $\mathcal H_{s,m,t}$ is $C^\infty$ near $0$, contradicting Lemma 2.2. $\square$

**Remark 2.3.** Theorem 2 and Theorem 3 show that $s=1$ is the exact finite-propagation threshold among the operators with symbols $|\xi|^{2s}$. They also locate the obstruction: near $\xi=0$ the symbol $\cos(t\sqrt{m^2+|\xi|^{2s}})$ has a non-even radial power (for generic $t$, the term $|\xi|^{2s}$). At $s=1$ the corresponding function is entire of exponential type and yields the sharp cone support (2.2).

---

## 3. Exact large-distance tails

We need the standard Fourier transform of homogeneous distributions. The normalization below is important.

### Lemma 3.1 (Inverse Fourier transform of $|\xi|^\alpha$)

Let $\alpha>0$ and suppose $\alpha\notin2\mathbb N_0$. Then in $\mathcal D'(\mathbb R^d\setminus\{0\})$,
\[
\mathcal F^{-1}\bigl(|\xi|^\alpha\bigr)(x)
=c_{d,\alpha}|x|^{-d-\alpha},\qquad
c_{d,\alpha}=2^\alpha\pi^{-d/2}\frac{\Gamma\bigl((d+\alpha)/2\bigr)}{\Gamma(-\alpha/2)}. \tag{3.1}
\]
If $\alpha=2j\in2\mathbb N_0$, then $|\xi|^{2j}=(\xi\cdot\xi)^j$ is a polynomial, so $\mathcal F^{-1}(|\xi|^{2j})$ is a derivative of $\delta_0$ supported at $x=0$.

**Proof.** For $0<\gamma<d$ one has the standard Riesz formula
\[
\mathcal F\bigl(|x|^{-\gamma}\bigr)(\xi)
=2^{d-\gamma}\pi^{d/2}\frac{\Gamma((d-\gamma)/2)}{\Gamma(\gamma/2)}\,|\xi|^{\gamma-d}. \tag{3.2}
\]
It follows from
\[
|x|^{-\gamma}=\frac1{\Gamma(\gamma/2)}\int_0^\infty t^{\gamma/2-1}e^{-t|x|^2}\,dt
\]
and the Gaussian Fourier transform. Both sides of (3.2) meromorphically continue in $\gamma$; setting $\gamma=d+\alpha$ and solving for the inverse Fourier transform gives (3.1) whenever $\Gamma(-\alpha/2)$ is finite, i.e. $\alpha\notin2\mathbb N_0$. The even integer case is immediate. $\square$

For $0<s<1$ put
\[
A_{d,s}:=-c_{d,2s}
=\frac{2^{2s}\pi^{-d/2}\Gamma(d/2+s)}{|\Gamma(-s)|}
=\frac{2^{2s}s\,\Gamma(d/2+s)}{\pi^{d/2}\Gamma(1-s)}>0, \tag{3.3}
\]
where we used $|\Gamma(-s)|=\Gamma(1-s)/s$. The sign is negative because $\Gamma(-s)<0$ for $0<s<1$; hence $A_{d,s}>0$.

### Lemma 3.2 (Tail of the Fourier wave kernel)

Let $0<s<1$ and $t\ne0$. Define the tempered distributions
\[
\widehat K_s(t,\xi)=\cos(t|\xi|^s),\qquad
\widehat L_s(t,\xi)=\frac{\sin(t|\xi|^s)}{|\xi|^s}, \tag{3.4}
\]
with $L_s$ extended by continuity at $\xi=0$. Then $K_s(t,\cdot)$ and $L_s(t,\cdot)$ are $C^\infty$ on $\mathbb R^d\setminus\{0\}$, and as $|x|\to\infty$,
\[
K_s(t,x)=\frac{A_{d,s}}{2}\,t^2\,|x|^{-d-2s}+o(|x|^{-d-2s}), \tag{3.5}
\]
\[
L_s(t,x)=\frac{A_{d,s}}{6}\,t^3\,|x|^{-d-2s}+o(|x|^{-d-2s}). \tag{3.6}
\]
The leading coefficients are nonzero for every $t\ne0$.

**Proof.** We prove (3.5); the proof of (3.6) is identical after using
\[
\frac{\sin(t|\xi|^s)}{|\xi|^s}=t-\frac{t^3}{6}|\xi|^{2s}+O(|\xi|^{4s})
\quad (|\xi|\to0).
\]
Let $h_t(\xi)=\cos(t|\xi|^s)$. Near $\xi=0$,
\[
h_t(\xi)=\sum_{k=0}^{J}\frac{(-1)^kt^{2k}}{(2k)!}|\xi|^{2ks}
+O(|\xi|^{2(J+1)s}), \tag{3.7}
\]
with derivatives obeying the corresponding homogeneous bounds. Choose a radial cutoff $\chi\in C_c^\infty(\mathbb R^d)$, equal to $1$ on $|\xi|\le1$ and supported in $|\xi|\le2$.

First consider $\chi h_t$. Fix $N$ large and choose $J$ so large that $A:=2(J+1)s>N$. Subtract the finite expansion in (3.7):
\[
h_t(\xi)=\sum_{k=0}^{J}\frac{(-1)^kt^{2k}}{(2k)!}|\xi|^{2ks}+R(\xi),\qquad
R(\xi)=O(|\xi|^A).
\]
The $k=0$ term is $1$, whose inverse is $\delta_0$. For each $k\ge1$, after localization the term is handled by Lemma 3.1. Since $0<2s<2$ and $2s\notin2\mathbb N_0$, the $k=1$ term contributes
\[
-\frac{t^2}{2}c_{d,2s}|x|^{-d-2s}
=\frac{A_{d,s}t^2}{2}|x|^{-d-2s}.
\]
All terms with $k\ge2$ have radial exponent $2ks\ge4s>2s$ (or are supported at $x=0$ if $2ks\in2\mathbb N_0$), so they are $o(|x|^{-d-2s})$.

It remains to see that the localized remainder has the same faster decay. Decompose $r(\xi)=\chi(\xi)R(\xi)$ into dyadic annuli near $0$: choose $\psi\in C_c^\infty(\{\frac12\le|y|\le2\})$ with $\sum_{j\ge1}\psi(2^j\xi)=1$ on a punctured neighborhood of $0$, and set $r_j(\xi)=r(\xi)\psi(2^j\xi)$. The homogeneous bounds give
\[
r_j(2^{-j}\eta)=2^{-jA}\Phi_j(\eta),
\]
where $\Phi_j$ is supported in a fixed annulus and all its derivatives up to order $N$ are bounded uniformly in $j$. Hence
\[
\mathcal F^{-1}(r_j)(x)=2^{-j(A+d)}\,\check\Phi_j(x/2^j),
\qquad
|\check\Phi_j(y)|\le C_N(1+|y|)^{-N}.
\]
Let $J_x$ be the largest integer with $2^{J_x}\le|x|$. For $j\le J_x$, the factor $|x|/2^j$ is at least $1$; choosing $N>A+d$ gives
\[
\sum_{j\le J_x}2^{-j(A+d)}\left(1+\frac{|x|}{2^j}\right)^{-N}
\le C |x|^{-N}\sum_{j\le J_x}2^{-j(A+d-N)}
\le C'|x|^{-d-A}.
\]
For $j>J_x$, the factor $(1+|x|/2^j)^{-N}\le1$, and therefore
\[
\sum_{j>J_x}2^{-j(A+d)}
\le C''2^{-J_x(A+d)}\le C''|x|^{-d-A}.
\]
Thus $\mathcal F^{-1}(r)(x)=O(|x|^{-d-A})$, which is $o(|x|^{-d-2s})$.

Finally consider $b=(1-\chi)h_t$, supported in $|\xi|\ge1$. On $\mathbb R^d\setminus\{0\}$ we write $h_t=\frac12(e^{it|\xi|^s}+e^{-it|\xi|^s})$. For $|x|$ sufficiently large (say $|x|\ge 2ts$), on $|\xi|\ge1$ the phase gradients
\[
\nabla_\xi\bigl(x\cdot\xi\pm t|\xi|^s\bigr)
=x\pm ts|\xi|^{s-2}\xi
\]
have modulus at least $|x|-ts\ge |x|/2$, so the phase is non-stationary. Derivatives of $h_t$ satisfy $|\partial^\beta h_t(\xi)|\lesssim_\beta (1+|\xi|)^{|\beta|(s-1)}\le C_\beta$ for $s<1$. Splitting $|\xi|\sim2^j$ and integrating by parts arbitrarily many times in the standard non-stationary phase estimate (the possible boundary term at infinity is supported at $x=0$ in the distributional oscillatory-integral sense) gives $\mathcal F^{-1}((1-\chi)h_t)(x)=O_N(|x|^{-N})$ for every $N$; this is again $o(|x|^{-d-2s})$. Combining the near-zero and away-from-zero parts proves (3.5). The same proof, with the expansion of $\sin(t|\xi|^s)/|\xi|^s$ at $0$, gives (3.6). $\square$

### Theorem 4 (Fundamental solutions and their tails)

For $0<s<1$ and $m=0$, the fundamental distributions of (W$_{s,0}$) are
\[
K_s(t,\cdot)=\mathcal F^{-1}\bigl[\cos(t|\xi|^s)\bigr],\qquad
L_s(t,\cdot)=\mathcal F^{-1}\left[\frac{\sin(t|\xi|^s)}{|\xi|^s}\right], \tag{3.8}
\]
so that every distributional/Schwartz solution of (W$_{s,0}$) is $u(t)=K_s(t,\cdot)*f+L_s(t,\cdot)*g$. For every $t\ne0$ they satisfy (3.5)–(3.6). In particular, as $|x|\to\infty$,
\[
K_s(t,x)\sim \frac{A_{d,s}t^2}{2}|x|^{-d-2s},\qquad
L_s(t,x)\sim \frac{A_{d,s}t^3}{6}|x|^{-d-2s}. \tag{3.9}
\]
Moreover, $K_s$ is even in $t$ and $L_s$ is odd in $t$.

**Proof.** The Fourier representation follows directly from (1.1) with $m=0$. Lemma 3.2 gives (3.9). Evenness/oddness in $t$ follows from the cosine/sine symbols. $\square$

The scaling of the flat-space kernel is also useful: from the Fourier representation, for $\lambda>0$,
\[
K_s(\lambda^s t,\lambda x)=\lambda^{-d}K_s(t,x),
\qquad\text{hence}\qquad
K_s(t,x)=|t|^{-d/s}K_s\!\left(\operatorname{sgn}(t),\frac{x}{|t|^{1/s}}\right). \tag{3.10}
\]
Equivalently, if $u$ solves (W$_{s,0}$) with data $(f,g)$, then $u_\lambda(t,x)=u(\lambda^s t,\lambda x)$ solves (W$_{s,0}$) with data $(f(\lambda\cdot),\lambda^s g(\lambda\cdot))$. Formula (3.10) shows in particular that the tail exponent in (3.5) is consistent with the scaling degree: replacing $|x|$ by $\lambda|x|$ and $t$ by $\lambda^st$ multiplies $K_s$ by $\lambda^{-d}$, while $t^2|x|^{-d-2s}$ scales as $\lambda^{2s}\lambda^{-d-2s}=\lambda^{-d}$.

---

## 4. Sharp moment exponents and exact center of mass

### Theorem 5 (Sharp absolute-moment threshold)

Let $0<s<1$, $m=0$, $t\ne0$, and $f,g\in C_c^\infty(\mathbb R^d)$. Suppose
\[
B(t):=\frac{t^2}{2}\int_{\mathbb R^d}f(x)\,dx+\frac{t^3}{6}\int_{\mathbb R^d}g(x)\,dx\ne0. \tag{4.1}
\]
Then the solution $u(t)=K_s(t,\cdot)*f+L_s(t,\cdot)*g$ is smooth and satisfies
\[
u(t,x)=A_{d,s}B(t)\,|x|^{-d-2s}+o(|x|^{-d-2s})
\qquad (|x|\to\infty). \tag{4.2}
\]
Consequently, for every real $p\ge0$, the absolute $p$-th moment
\[
M_p[u(t)]:=\int_{\mathbb R^d}|x|^p|u(t,x)|\,dx \tag{4.3}
\]
is finite if and only if
\[
p<2s. \tag{4.4}
\]
At $p=2s$ the integral diverges logarithmically; for $p>2s$ it diverges as a positive power of the cutoff. In particular:

* the first absolute moment ($p=1$) is finite for generic compact smooth data precisely when $s>\tfrac12$;
* the second absolute moment ($p=2$) diverges for every $0<s<1$ and finite nonzero data with $B(t)\ne0$;
* at the endpoint $s=1$, $m=0$, every compactly supported smooth datum produces a compactly supported solution, so $M_p[u(t)]<\infty$ for all $p\ge0$. Thus the second-moment threshold is exactly $s=1$.

**Proof.** Because $f,g$ have compact support, the convolutions with the distributions $K_s,L_s$ are $C^\infty$ functions. By Lemma 3.2 (uniformly for $y$ in the compact supports of $f,g$),
\[
K_s(t,x-y)=\frac{A_{d,s}t^2}{2}|x-y|^{-d-2s}+o(|x|^{-d-2s}),
\]
and similarly for $L_s$, as $|x|\to\infty$, uniformly in $y$ in a compact set. Integrating against $f(y)$ and $g(y)$ gives (4.2) with $B(t)$ in (4.1).

If $B(t)\ne0$, then $|u(t,x)|=A_{d,s}|B(t)|\,|x|^{-d-2s}(1+o(1))$ at infinity. In polar coordinates the integral of $|x|^p|u|$ at infinity behaves like a positive multiple of
\[
\int_R^\infty r^{p-d-2s}r^{d-1}\,dr
=\int_R^\infty r^{p-1-2s}\,dr,
\]
which converges exactly when $p-1-2s<-1$, i.e. $p<2s$. Local integrability near the compact support is automatic since $u(t,\cdot)$ is smooth. The endpoint statements follow from $2s>1$ for $p=1$, $2s>2$ impossible for $0<s<1$ with $p=2$, and Theorem 2 for $s=1$. $\square$

### Theorem 6 (Exact center of mass above $s=\tfrac12$)

Let $0<s<1$, $m=0$, $f,g\in C_c^\infty(\mathbb R^d)$, and suppose $s>\tfrac12$. Then $|x|u(t,\cdot)\in L^1(\mathbb R^d)$ for all $t$, and the center of mass
\[
M(t):=\int_{\mathbb R^d}x\,u(t,x)\,dx\in\mathbb R^d \tag{4.5}
\]
is given exactly by
\[
M(t)=M_f+tM_g,\qquad
M_f=\int_{\mathbb R^d}x\,f(x)\,dx,\quad
M_g=\int_{\mathbb R^d}x\,g(x)\,dx. \tag{4.6}
\]
Thus, above the critical order $s=\tfrac12$, the center of mass moves with the constant free velocity $M_g$.

**Proof.** The proof of Lemma 3.2 gives a bound $|K_s(t,z)|+|L_s(t,z)|\le C|z|^{-d-2s}$ for all sufficiently large $|z|$. Translating by $y$ in the compact supports of $f,g$, integrating, and using smoothness near the support and $s>\tfrac12$ yields
\[
\int_{|x|\ge R}|x|\,|u(t,x)|\,dx
\le C_1\int_{|x|\ge R}|x|^{-d-2s+1}\,dx<\infty,
\]
so $x\mapsto |x|\,|u(t,x)|$ is integrable. Therefore $\widehat u(t,\cdot)$ is $C^1$ and
\[
\partial_{\xi_j}\widehat u(t,0)=-i\int_{\mathbb R^d}x_j u(t,x)\,dx. \tag{4.7}
\]
For real $\xi$ near $0$, using $\omega_s(\xi)=|\xi|^s$,
\[
\cos(t|\xi|^s)=1+O(|\xi|^{2s}),\qquad
\frac{\sin(t|\xi|^s)}{|\xi|^s}=t+O(|\xi|^{2s}).
\]
Because $s>\tfrac12$, $2s-1>0$, so both radial expressions are differentiable at $\xi=0$ with zero gradient there. Since $\widehat f,\widehat g$ are smooth at $0$, differentiating (1.1) at $\xi=0$ gives
\[
\partial_{\xi_j}\widehat u(t,0)=\partial_{\xi_j}\widehat f(0)
+t\,\partial_{\xi_j}\widehat g(0).
\]
Multiplying by $i$ and using (4.7) yields (4.6). $\square$

**Remark 4.1.** At $s=\tfrac12$ the expressions $\cos(t|\xi|^{1/2})=1-\frac{t^2}{2}|\xi|+\cdots$ and $\sin(t|\xi|^{1/2})/|\xi|^{1/2}=t-\frac{t^3}{6}|\xi|+\cdots$ are not differentiable at $\xi=0$, consistent with the logarithmic divergence of the first absolute moment at $s=\tfrac12$.

---

## 5. An explicit kernel: $s=\tfrac12$, $d=1$

In this section we take $d=1$, $s=\tfrac12$, $m=0$. Then $(-\Delta)^{1/2}$ has Fourier symbol $|\xi|$, and (W$_{1/2,0}$) is
\[
u_{tt}+(-\partial_x^2)^{1/2}u=0.
\]
Its fundamental frequency is $|\xi|^{1/2}$.

### Theorem 7 (Closed form in Fresnel integrals)

For $t\in\mathbb R$, $t\ne0$, and $x\in\mathbb R\setminus\{0\}$,
\[
K_{1/2}(t,x)=\frac{|t|}{\pi |x|^{3/2}}
\left[
\cos\!\left(\frac{t^2}{4|x|}\right)C_0(b)
+\sin\!\left(\frac{t^2}{4|x|}\right)S_0(b)
\right],\qquad
b=\frac{|t|}{2\sqrt{|x|}}, \tag{5.1}
\]
where
\[
C_0(b)=\int_0^b\cos(v^2)\,dv,\qquad
S_0(b)=\int_0^b\sin(v^2)\,dv. \tag{5.2}
\]
Equivalently,
\[
K_{1/2}(t,x)=\frac{|t|}{\pi|x|^{3/2}}\int_0^{\frac{|t|}{2\sqrt{|x|}}}
\cos\!\left(v^2-\frac{t^2}{4|x|}\right)\,dv. \tag{5.3}
\]

**Proof.** Since the Fourier symbol is even in $\xi$ and real,
\[
K_{1/2}(t,x)=\frac1{2\pi}\int_{\mathbb R}e^{ix\xi}\cos(t|\xi|^{1/2})\,d\xi
=\frac1\pi\int_0^\infty\cos(x\xi)\cos(t\sqrt{\xi})\,d\xi.
\]
Assume first $t>0$, $x>0$, and interpret the oscillatory integral in the Abel sense. Put $\xi=y^2$, so $d\xi=2y\,dy$:
\[
K_{1/2}(t,x)=\frac2\pi\int_0^\infty y\cos(xy^2)\cos(ty)\,dy.
\]
Using $y\cos(xy^2)=\frac1{2x}\frac{d}{dy}\sin(xy^2)$ and integrating by parts (the Abel-regularized boundary term at infinity vanishes, and the term at $y=0$ is zero),
\[
\int_0^\infty y\cos(xy^2)\cos(ty)\,dy
=\frac{t}{2x}\int_0^\infty\sin(ty)\sin(xy^2)\,dy.
\]
Then
\[
\sin(ty)\sin(xy^2)=\frac12\bigl[\cos(xy^2-ty)-\cos(xy^2+ty)\bigr].
\]
Complete the square, with $a=t/(2x)$ and $\theta=t^2/(4x)$:
\[
\int_0^\infty\cos(xy^2-ty)\,dy=\int_{-a}^\infty\cos(xu^2-\theta)\,du,
\]
\[
\int_0^\infty\cos(xy^2+ty)\,dy=\int_a^\infty\cos(xu^2-\theta)\,du.
\]
Since $\cos(xu^2-\theta)$ is even in $u$, the difference equals
$2\int_0^a\cos(xu^2-\theta)\,du$. Therefore
\[
\int_0^\infty y\cos(xy^2)\cos(ty)\,dy
=\frac{t}{2x}\int_0^a\cos(xu^2-\theta)\,du.
\]
Putting $v=\sqrt x\,u$ gives $a=t/(2x)$ and $v\in[0,t/(2\sqrt x)]$, hence
\[
K_{1/2}(t,x)
=\frac2\pi\cdot\frac{t}{2x^{3/2}}
\int_0^{t/(2\sqrt x)}\cos(v^2-\theta)\,dv
=\frac{t}{\pi x^{3/2}}\int_0^{t/(2\sqrt x)}
\cos\left(v^2-\frac{t^2}{4x}\right)\,dv,
\]
which is (5.3) for $t,x>0$. The expression is even in $t$ (cosine symbol) and even in $x$ (real even Fourier transform), giving (5.1)–(5.3) for all signs. $\square$

### Corollary 7.1 (Direct tail check)

For fixed $t\ne0$, as $|x|\to\infty$, $b\downarrow0$, and
\[
\int_0^b\cos(v^2-b^2)\,dv=b+O(b^5)
=\frac{|t|}{2\sqrt{|x|}}+O(|x|^{-5/2}),
\]
so (5.1) gives
\[
K_{1/2}(t,x)=\frac{t^2}{2\pi |x|^2}+O(|x|^{-4}). \tag{5.4}
\]
This agrees with (3.5): for $d=1,s=\tfrac12$,
\[
A_{1,1/2}=\frac{2^1\cdot(1/2)\Gamma(1)}{\pi^{1/2}\Gamma(1/2)}=\frac1\pi,
\qquad \frac{A_{1,1/2}t^2}{2}=\frac{t^2}{2\pi}.
\]
In particular the tail is positive, and $K_{1/2}(t,x)\ne0$ for all sufficiently large $|x|$.

### Proposition 7.2 (Wave endpoint $s=1$, $d=1$)

For $t>0$, $m=0$, $s=1$, one has in $\mathcal S'(\mathbb R)$
\[
K_1(t,\cdot)=\frac12\bigl(\delta(\cdot-t)+\delta(\cdot+t)\bigr),\qquad
L_1(t,\cdot)=\frac12\,\mathbf 1_{[-t,t]}, \tag{5.5}
\]
and the solution is d'Alembert's formula
\[
u(t,x)=\frac{f(x-t)+f(x+t)}2+\frac12\int_{x-t}^{x+t}g(y)\,dy. \tag{5.6}
\]
In particular the algebraic tail coefficient $A_{d,s}$ vanishes as $s\to1$ (because $1/\Gamma(1-s)\to0$), consistently with (5.5)–(5.6) and Theorem 2.

**Proof.** (5.5)–(5.6) follow from the Fourier transform of the one-dimensional wave equation, or from direct motion of the singularities. The vanishing of $A_{d,s}$ follows from the pole of $\Gamma(1-s)$ at $s=1$. $\square$

---

## 6. Verification

The script `verify.py` performs the following checks with `mpmath` at 35 decimal digits and `sympy`.

1. The closed form (5.1) is compared with direct oscillatory evaluation of
   $\frac1\pi\int_0^\infty\cos(t\sqrt{\xi})\cos(x\xi)\,d\xi$ at four $(t,x)$ pairs; differences are below $5\times10^{-38}$.
2. The scaled tails $|x|^{d+2s}K_s(t,x)$ for $d=1$, $t=1$, $s=0.25,0.5,0.75$ converge to $A_{1,s}/2$ as $|x|$ grows from $20$ to $100$. For example, at $s=0.5$, $x=100$ the ratio to the predicted value is $0.999998333334$.
3. The tails $|x|^{1+2s}L_s(t,x)$ converge to $A_{1,s}/6$ at $s=0.5,0.75$.
4. A three-dimensional check using the spherical Bessel reduction gives $|x|^4K_{1/2}(t,x)$ within $1.4\times10^{-5}$ of $A_{3,1/2}/2$ at $|x|=50$.
5. The symbolic expansions reproduce the radial exponents $2s$, $4s$, $6s$ in Lemma 2.2 and the coefficient $-t\sin(tm)/(2m)$ when $\sin(tm)\ne0$.
6. The factor $A_{d,s}$ approaches $0$ linearly as $s\to1$; numerically $A_{1,s}/(1-s)\to2$.

All generated output is saved in `verification_output.txt`. The numerical results are checks, not substitutes for the proofs above.

---

## 7. Open points

* Our tail theorem is a leading-order infinity asymptotic. It does not determine the sign of $K_s(t,x)$ on a bounded annulus, nor the complete zero set of $K_s(t,x)$ away from $x=0$ for $d\ge2$ or $s\ne\tfrac12$.
* The value at $x=0$ is a distributional singularity for $0<s<1$; a precise local description (e.g. oscillatory asymptotics as $|x|\to0$) is not included here.
* We proved finite propagation failure for compact smooth data with nonzero integral. A sharp description of the tails for data whose first several homogeneous moments vanish is left aside; such cancellations improve the decay order beyond $|x|^{-d-2s}$.
* The moment criterion was proved for compactly supported smooth data and $m=0$. Extending sharp absolute-moment statements to general energy data or to $m>0$ at resonant times $\sin(tm)=0$ requires separate decay estimates.
* Uniform estimates as $s\uparrow1$ or $s\downarrow0$ are non-uniform: as $s\downarrow0$ the tail exponent $d+2s$ tends to $d$ and the constant $A_{d,s}\to0$, so the asymptotics is not uniform at infinity. A logarithmic-scale analysis near $s=0$ is not attempted.
* No claim of literature priority is made; the results are derived here from standard Fourier analysis and homogeneous-distribution calculus.
