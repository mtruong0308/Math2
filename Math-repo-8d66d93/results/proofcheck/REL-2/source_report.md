# Stable subordination of finite-speed relativistic telegraph processes: exact kernels, loss of causality, and fractional tail laws

Member `m5` of swarm `smy3daw2a`; direction `d4`.

**Scope.** This report studies $1+1$-dimensional stochastic processes whose underlying motion has the exact relativistic speed bound $|X_s-X_0|\le cs$, and asks what happens after operational time is replaced by an independent $\alpha$-stable subordinator ($0<\alpha<1$). We prove exact formulas for the telegraph kernel and for the stable-subordinated characteristic function and density, and we establish: (i) strict positivity of the subordinated density; (ii) total loss of finite propagation speed already at $t>0$, with a corresponding support result for the inverse subordinator as well; (iii) a sharp moment threshold $p<2\alpha$; (iv) the exact power-tail constant; and (v) a frame-dependent, acausal time-order reversal that excludes any interpretation as a Lorentz-covariant classical point-particle law. Throughout, dimensional bookkeeping is kept explicit by means of the speed $c$, the switching rate $\lambda$, and the stable-clock scale $\kappa$.

No claim of literature priority is made. Classical tools used are listed in `references.md`; all stated theorems are proved here unless explicitly identified as a standard Tauberian theorem.

---

## 1. Definitions, conventions, and clocks

We work in $1+1$ Minkowski coordinates $(t,x)$ with signature $(+,-)$ and light-cone relation $|x|=ct$. Let $\lambda>0$ be a Poisson switching rate (dimension $\mathrm{T}^{-1}$).

### 1.1 The finite-speed telegraph process

Let $N_s$ be a Poisson process of rate $\lambda$ with $N_0=0$, independent of an initial sign $\varepsilon\in\{-1,+1\}$ with $\Pr(\varepsilon=+1)=\Pr(\varepsilon=-1)=1/2$. Define
\[
V_s=\varepsilon c(-1)^{N_s},\qquad
X_s=\int_0^s V_u\,du,\qquad X_0=0.
\tag{1.1}
\]
Then $|X_s-X_{s_0}|\le c|s-s_0|$ pathwise. In this report we call $(X_s)_{s\ge0}$ the (kinematically relativistic) telegraph process. Its total position density is denoted $p_\lambda(s,x)$. If a strictly massive subluminal walker is desired, one may replace the two velocities $\pm c$ by $\pm v_0$ with $0<v_0<c$; every support and subordination obstruction below persists, with $c$ replaced by $v_0$ in the operational-time support bound while the light-cone comparison remains at speed $c$.

### 1.2 Stable clocks

Let $0<\alpha<1$ and let $\kappa>0$ have dimensions $\mathrm{T}^{\alpha-1}$. An $\alpha$-stable subordinator with scale $\kappa$ is a nondecreasing Lévy process $(S(t))_{t\ge0}$ with $S(0)=0$ and Laplace transform
\[
\mathbb E\bigl[e^{-qS(t)}\bigr]=e^{-\kappa t\,q^\alpha},
\qquad q\ge0,\ t\ge0,
\tag{1.2}
\]
where the principal branch $q^\alpha$ is used. For $t>0$, $S(t)$ has a density with respect to Lebesgue measure on $(0,\infty)$, denoted by $f_{\alpha,\kappa}(t,s)$:
\[
\int_0^\infty e^{-qs}f_{\alpha,\kappa}(t,s)\,ds=e^{-\kappa t q^\alpha},
\qquad
f_{\alpha,\kappa}(t,s)>0\quad(s>0),\qquad
f_{\alpha,\kappa}(t,0+)=0.
\tag{1.3}
\]
It has no atom at $0$ for $t>0$ because the right-hand side of (1.2) tends to $0$ as $q\to\infty$. For $\alpha=1/2$ and $\kappa=1$,
\[
f_{1/2,1}(t,s)=\frac{t}{2\sqrt{\pi}}\,s^{-3/2}e^{-t^2/(4s)},\qquad s>0.
\tag{1.4}
\]
For general $\alpha$, writing $\kappa$ restores physical dimensions; when $\kappa$ is dimensionless and equal to $1$ we abbreviate $f_\alpha=f_{\alpha,1}$.

We consider two random-clock compositions, both with $S$ independent of the telegraph process $(X_s)$:

* **Direct stable subordination:**
  \[
  Y(t):=X_{S(t)}.
  \tag{1.5}
  \]
* **Inverse stable subordination:** with the same subordinator $S$, let
  \[
  E(t):=\inf\{u\ge0:S(u)>t\},\qquad Z(t):=X_{E(t)}.
  \tag{1.6}
  \]

The first is the direct subordination of the telegraph semigroup by a stable subordinator; the second is the clock appearing in time-fractional (Caputo) subordination. We will show that both destroy compact support in the laboratory-time slice, for different tail strengths.

For complex $z$ with $\Re z\ge0$ we write $z^\alpha=\exp(\alpha\Log z)$ with $-\frac{\pi}{2}\le\arg z\le\frac{\pi}{2}$ and set $0^\alpha=0$; for complex $r$ with $\Re r\le0$,
\[
\mathbb E[e^{rS(t)}]=e^{-\kappa t(-r)^\alpha}
\tag{1.7}
\]
by analytic continuation of (1.2) in the right half-plane.

### 1.3 A shorthand convention

In numerical checks we mostly use the dimensionless setting $c=1$, $\kappa=1$; the physical formulas retain $c$ and $\kappa$. The dimension of the stable-tail coefficient is checked explicitly in Section 5 and Appendix C.

---

## 2. Exact kernel and characteristic function of the telegraph process

### Theorem 2.1 (telegraph kernel)

For $s>0$ the position law of (1.1) is
\[
\begin{aligned}
p_\lambda(s,x)
={}&\frac{e^{-\lambda s}}{2}\bigl[\delta(x-cs)+\delta(x+cs)\bigr] \\
&+\frac{\lambda e^{-\lambda s}}{2c}\,
\mathbf 1_{\{|x|<cs\}}
\left[
I_0\!\left(\lambda\sqrt{s^2-\frac{x^2}{c^2}}\right)
+\frac{s}{\sqrt{s^2-\frac{x^2}{c^2}}}
I_1\!\left(\lambda\sqrt{s^2-\frac{x^2}{c^2}}\right)
\right],
\end{aligned}
\tag{2.1}
\]
where $I_0,I_1$ are modified Bessel functions. At $|x|=cs$ the bracket is interpreted by its finite limit
$1+\lambda s/2$. The measure $p_\lambda(s,x)\,dx$ is a probability measure with support $[-cs,cs]$.

Its characteristic function is
\[
\hat p_\lambda(s,k):=\int_{\mathbb R}e^{-ikx}p_\lambda(s,x)\,dx
=A(k)e^{r_+(k)s}+B(k)e^{r_-(k)s},
\tag{2.2}
\]
where
\[
r_\pm(k)=-\lambda\pm\sqrt{\lambda^2-c^2k^2},
\tag{2.3}
\]
with the square root taken nonnegative real for $|k|\le\lambda/c$ and continuously continued, and
\[
A(k)=-\frac{r_-(k)}{r_+(k)-r_-(k)},\qquad
B(k)=\frac{r_+(k)}{r_+(k)-r_-(k)}.
\tag{2.4}
\]
For $c|k|=\lambda$, where $r_+=r_-=-\lambda$, (2.2) is interpreted by continuity; directly from the Fourier ODE it is $e^{-\lambda s}(1+\lambda s)$.

### Proof

Let $p_+(s,x)$ and $p_-(s,x)$ be the subprobability densities of position together with velocity $+c$ and $-c$. They satisfy the forward Kolmogorov equations
\[
\partial_s p_+ + c\,\partial_x p_+ = -\lambda p_+ + \lambda p_-,
\qquad
\partial_s p_- - c\,\partial_x p_- = \lambda p_+ - \lambda p_-,
\tag{2.5}
\]
with $p_\pm(0,x)=\frac12\delta(x)$. Set $u=p_++p_-$ and $v=p_+-p_-$. Then
\[
\partial_s u+c\,\partial_x v=0,\qquad
\partial_s v+c\,\partial_x u=-2\lambda v.
\tag{2.6}
\]
Eliminating $v$ gives the telegraph equation
\[
\partial_s^2u+2\lambda\,\partial_s u-c^2\partial_x^2u=0,
\qquad u(0,x)=\delta(x),\qquad
\partial_su(0,x)=0.
\tag{2.7}
\]
Taking $\hat u(s,k)=\int e^{-ikx}u(s,x)\,dx$ yields
\[
\partial_s^2\hat u+2\lambda\,\partial_s\hat u+c^2k^2\hat u=0,
\qquad \hat u(0,k)=1,\quad \partial_s\hat u(0,k)=0.
\tag{2.8}
\]
Its roots are (2.3) and its solution is exactly (2.2). The inverse Fourier transform of (2.2) is the standard Bessel representation (2.1); one can check it directly by substituting into (2.7) on $|x|<cs$ and matching the jump conditions at $x=\pm cs$. The delta terms have total mass $e^{-\lambda s}$; the continuous part has total mass $1-e^{-\lambda s}$ by the Bessel integral identity proved in Appendix A. Since all factors are nonnegative on $|x|<cs$, the formula defines a nonnegative measure of total mass $1$ and support $[-cs,cs]$. $\square$

In particular,
\[
|X_s|\le cs\quad\text{a.s.},\qquad
\mathbb E[X_s^2]\le c^2s^2<\infty\quad(s>0).
\tag{2.9}
\]

---

## 3. Exact subordinated characteristic function and density

### Theorem 3.1 (exact characteristic function after direct stable subordination)

Let $Y(t)=X_{S(t)}$ with independent stable subordinator (1.2). For every real $k$ and $t\ge0$,
\[
\begin{aligned}
\phi_{\alpha,\kappa,t}(k)
:={}&\mathbb E[e^{ikY(t)}]
\\
={}&\frac{-r_-(k)}{r_+(k)-r_-(k)}
   \exp\!\bigl(-\kappa t[-r_+(k)]^\alpha\bigr)
+\frac{r_+(k)}{r_+(k)-r_-(k)}
   \exp\!\bigl(-\kappa t[-r_-(k)]^\alpha\bigr),
\end{aligned}
\tag{3.1}
\]
with $r_\pm$ as in (2.3), principal powers as in Section 1.2, and continuous extension at $c|k|=\lambda$. In particular $\phi_{\alpha,\kappa,t}(k)$ is real for real $k$, even in $k$, and equals $1$ at $k=0$.

### Proof

For $s\ge0$, $\mathbb E[e^{ikX_s}]=\hat p_\lambda(s,k)$ by (2.2). By independence of $S$ and $X$,
\[
\mathbb E[e^{ikY(t)}]=
\mathbb E\bigl[\hat p_\lambda(S(t),k)\bigr]
=A(k)\mathbb E[e^{r_+(k)S(t)}]+B(k)\mathbb E[e^{r_-(k)S(t)}].
\tag{3.2}
\]
For all real $k$, $\Re r_\pm(k)\le0$: if $|ck|\le\lambda$ the roots are nonpositive real; if $|ck|>\lambda$ then $r_\pm=-\lambda\pm i\sqrt{c^2k^2-\lambda^2}$, with real part $-\lambda$. Since $\lambda>0$, the analytic continuation identity (1.7) applies (at $k=0$, $r_+=0$ and the expectation equals $1$). Substitution gives (3.1). Reality and evenness follow from the representation as a characteristic function, or directly because $r_-=\overline{r_+}$ for $|ck|>\lambda$ and both roots are negative real for $|ck|\le\lambda$. Continuity at $c|k|=\lambda$ follows from the removable form of (2.2). $\square$

### Remark 3.1a (fractional generator interpretation)

Let $\mathbf p_s=(p_+(s,\cdot),p_-(s,\cdot))^T$ be the two-velocity density vector and let $A$ be the telegraph generator whose Fourier symbol is
\[
A(k)=
\begin{pmatrix}
-\lambda-ick & \lambda\\
\lambda & -\lambda+ick
\end{pmatrix},
\qquad
\operatorname{spec}A(k)=\{r_+(k),r_-(k)\}.
\]
The subordinated semigroup is $\mathbb E[e^{S(t)A}]=e^{-\kappa t(-A)^\alpha}$ by functional calculus, because $-A(k)$ has spectrum $\{-r_\pm(k)\}$ in the open right half-plane for $\lambda>0$ (except the trivial eigenvalue $0$ at $k=0$) and because (1.2) gives the Laplace exponent $\kappa q^\alpha$. Thus the subordinated density solves $\partial_t\mathbf q=-\kappa(-A)^\alpha\mathbf q$ with $\mathbf q(0)=\mathbf q_0$. This is a fractional power of the *generator* (spatial/velocity nonlocality), not a Caputo derivative in laboratory time; the latter arises from inverse subordination, discussed separately in Section 4 and Section 6.3. Equation (3.1) is the exact diagonalized form of this matrix multiplier.

### Proposition 3.2 (small-$k$ cusp)

For fixed $t>0$,
\[
1-\phi_{\alpha,\kappa,t}(k)
=A_0\,|k|^{2\alpha}+o(|k|^{2\alpha})
\qquad(k\to0),
\tag{3.3}
\]
where
\[
A_0=\kappa t\left(\frac{c^2}{2\lambda}\right)^\alpha>0.
\tag{3.4}
\]
The quantity $A_0$ has dimensions $\mathrm{L}^{2\alpha}$, so (3.3) is dimensionally consistent.

### Proof

For real $k$ near $0$, let $\rho(k)=\sqrt{\lambda^2-c^2k^2}$. Then
\[
\rho(k)=\lambda-\frac{c^2k^2}{2\lambda}-\frac{c^4k^4}{8\lambda^3}+O(k^6),
\]
so
\[
r_+(k)=-\frac{c^2k^2}{2\lambda}+O(k^4),\qquad
r_-(k)=-2\lambda+\frac{c^2k^2}{2\lambda}+O(k^4).
\tag{3.5}
\]
Consequently, in (3.1),
\[
A(k)=1+O(k^2),\qquad B(k)=O(k^2),
\tag{3.6}
\]
and
\[
-r_+(k)=\frac{c^2k^2}{2\lambda}(1+O(k^2)).
\]
Hence
\[
\exp\!\bigl(-\kappa t[-r_+(k)]^\alpha\bigr)
=1-\kappa t\left(\frac{c^2k^2}{2\lambda}\right)^\alpha(1+O(k^2))
+O(|k|^{4\alpha}),
\tag{3.7}
\]
while the second term in (3.1) is $O(k^2)$. Since $2\alpha<2$ and $4\alpha>2\alpha$, collecting terms gives (3.3). $\square$

### Theorem 3.3 (exact subordinated kernel, positivity, and normalization)

Let $q_{\alpha,\kappa}(t,x)$ be the law of $Y(t)=X_{S(t)}$ at fixed $t>0$. It is absolutely continuous with density
\[
\begin{aligned}
q_{\alpha,\kappa}(t,x)
={}&\frac{e^{-\lambda |x|/c}}{2c}\,
   f_{\alpha,\kappa}\!\left(t,\frac{|x|}{c}\right)
\\
&+\frac{\lambda}{2c}\int_{|x|/c}^{\infty}
e^{-\lambda s}
\left[
I_0\!\left(\lambda\sqrt{s^2-\frac{x^2}{c^2}}\right)
+\frac{s}{\sqrt{s^2-\frac{x^2}{c^2}}}
I_1\!\left(\lambda\sqrt{s^2-\frac{x^2}{c^2}}\right)
\right]
f_{\alpha,\kappa}(t,s)\,ds,
\end{aligned}
\tag{3.8}
\]
where for $x\neq0$ the first term has the usual meaning, for $x=0$ it is $0$ (since $f_{\alpha,\kappa}(t,0+)=0$), and the bracket at $s=|x|/c$ is interpreted by its finite limit $1+\lambda s/2$. For every $t>0$,
\[
q_{\alpha,\kappa}(t,x)>0\quad\text{for all }x\in\mathbb R,
\qquad
\int_{\mathbb R}q_{\alpha,\kappa}(t,x)\,dx=1.
\tag{3.9}
\]
Moreover, the Fourier transform of $q_{\alpha,\kappa}(t,\cdot)$ is (3.1).

### Proof

By independence,
\[
\mathbb E[\psi(Y(t))]=\int_0^\infty
\left(\int_{\mathbb R}\psi(x)\,p_\lambda(s,dx)\right)
f_{\alpha,\kappa}(t,s)\,ds
\tag{3.10}
\]
for every bounded Borel $\psi$. Insert (2.1). The delta parts contribute, for $x\neq0$,
\[
\frac{e^{-\lambda |x|/c}}{2c}f_{\alpha,\kappa}\!\left(t,\frac{|x|}{c}\right),
\]
because $\int_0^\infty \delta(x-cs)h(s)\,ds=h(x/c)/c$ for $x>0$, and similarly for $x<0$. The continuous part gives the integral in (3.8). Tonelli's theorem applies because all summands are nonnegative.

Strict positivity: for $x\neq0$ the first term is strictly positive since $f_{\alpha,\kappa}(t,|x|/c)>0$. For $x=0$ the first term is $0$, but the second term is a strictly positive integral: $\lambda>0$, $f_{\alpha,\kappa}(t,s)>0$ for $s>0$, $e^{-\lambda s}>0$, and $I_0+I_1>0$ after the limit is taken. For $x\neq0$ the second term is also positive; hence (3.9). Normalization follows from (3.10) with $\psi\equiv1$ and $\int p_\lambda(s,dx)=1$, followed by $\int_0^\infty f_{\alpha,\kappa}(t,s)\,ds=1$. The Fourier identity follows from Theorem 3.1. $\square$

---

## 4. Relativistic causality obstruction

### Theorem 4.1 (loss of finite propagation and light-cone crossing)

Fix $0<\alpha<1$, $t>0$, and any $R>0$. Then
\[
\Pr\bigl(|Y(t)|>R\bigr)
\ge \int_{R/c}^{\infty}e^{-\lambda s}
f_{\alpha,\kappa}(t,s)\,ds>0.
\tag{4.1}
\]
In particular, taking $R=ct$,
\[
\Pr\bigl(|Y(t)|>ct\bigr)>0
\qquad\text{for every }t>0.
\tag{4.2}
\]
Hence the support of the law of $Y(t)$ is all of $\mathbb R$ for every $t>0$; there is no finite propagation speed. The process has a strictly positive density everywhere and puts positive mass strictly outside the future light cone $|x|\le ct$ of the initial event $(0,0)$.

### Proof

Use (3.8). Dropping the nonnegative second integral gives
\[
q_{\alpha,\kappa}(t,x)\ge
\frac{e^{-\lambda |x|/c}}{2c}\,
f_{\alpha,\kappa}\!\left(t,\frac{|x|}{c}\right)
\qquad(x\neq0).
\]
Integrating over $|x|>R$ and substituting $u=|x|/c$ yields
\[
\Pr(|Y(t)|>R)\ge
2\int_R^\infty
\frac{e^{-\lambda x/c}}{2c}
f_{\alpha,\kappa}\!\left(t,\frac{x}{c}\right)dx
=
\int_{R/c}^\infty e^{-\lambda u}f_{\alpha,\kappa}(t,u)\,du >0,
\]
because the integrand is strictly positive on $(R/c,\infty)$ and $f_{\alpha,\kappa}(t,u)>0$ for every $u>0$. Taking $R=ct$ gives (4.2). $\square$

### Corollary 4.2 (no Lorentz-covariant classical worldline interpretation)

Suppose one attempts to interpret $t\mapsto Y(t)$ as the laboratory-time position of a classical relativistic particle starting at $(0,0)$. By symmetry it suffices to take $x>ct>0$, where there is positive probability density at $(t,x)$. Choose a boost velocity $v=\beta c$ in the positive $x$-direction with
\[
\frac{ct}{|x|}<\beta<1.
\]
Under the Lorentz transformation
\[
ct'=\gamma(ct-\beta x),\qquad x'=\gamma(x-\beta ct),
\qquad \gamma=(1-\beta^2)^{-1/2},
\tag{4.3}
\]
the event $(t,x)$ has $ct'<0$ while the initial event $(0,0)$ remains at $(0,0)$. Thus the arrival event is in the past of the departure event in the boosted frame. Equivalently, any future timelike worldline $x(\tau)$ obeys $|x(t)|\le ct$ at laboratory time $t$, contrary to (4.2). Therefore the directly subordinated telegraph law cannot be the equal-time law of any Lorentz-covariant classical point particle.

### Proposition 4.3 (the inverse stable clock also destroys compact support)

Let $E(t)=\inf\{u:S(u)>t\}$ and $Z(t)=X_{E(t)}$. Then for every $t>0$ and every $R>0$,
\[
\Pr\bigl(|Z(t)|>R\bigr)>0.
\tag{4.4}
\]
In particular $\operatorname{supp} Z(t)=\mathbb R$ for every $t>0$, even though typical inverse-clock values are much smaller than $t$.

### Proof

For $a>0$, $b>a$, using monotonicity of $S$ and $E(t)\le u\iff S(u)>t$ (up to a null event),
\[
\Pr\bigl(a<E(t)\le b\bigr)
=\Pr\bigl(S(a)\le t<S(b)\bigr)>0.
\tag{4.5}
\]
Indeed $S(a)$ has positive density on $(0,t)$, and the independent increment $S(b)-S(a)$ has support $(0,\infty)$, so conditionally on $S(a)=s<t$ the probability that the increment exceeds $t-s$ is positive.

Let $R>0$ and set $a=R/c$, $b=2R/c$. Define $F_R(u):=\Pr(|X_u|>R)$. Since $X$ is independent of $S$, hence of $E(t)$, we have
$\Pr(|Z(t)|>R)=\mathbb E[F_R(E(t))]$.
For $u\in(a,b)$, the event that the initial sign is $+1$ and no switch occurs before $u$ gives
\[
F_R(u)\ge \Pr(\varepsilon=+1,\ N_u=0)=\frac12e^{-\lambda u}
\ge\frac12e^{-2\lambda R/c}.
\tag{4.6}
\]
Taking expectations over $E(t)$ and using (4.5) gives
\[
\Pr\bigl(|Z(t)|>R\bigr)\ge
\Pr\bigl(R/c<E(t)\le 2R/c\bigr)\frac12e^{-2\lambda R/c}>0.
\tag{4.7}
\]
Since $R$ is arbitrary, the support is unbounded in both directions (symmetry). To see that in fact $\operatorname{supp}Z(t)=\mathbb R$, let $I=(x_0-\delta,x_0+\delta)$ be a nonempty bounded open interval and choose $u_2>u_1>0$ with $cu_1>|x_0|+\delta$. By (4.5), $\Pr(u_1<E(t)\le u_2)=\Pr(S(u_1)\le t<S(u_2))>0$. For $u\in(u_1,u_2)$ one has $I\subset(-cu,cu)$, and the continuous part of the telegraph law is strictly positive on $I$, so $F_I(u):=\Pr(X_u\in I)>0$ with $\inf_{u\in[u_1,u_2]}F_I(u)=:m_I>0$ by continuity. Independence gives $\Pr(Z(t)\in I)=\mathbb E[F_I(E(t))]\ge m_I\Pr(u_1<E(t)\le u_2)>0$. Every nonempty open interval therefore has positive probability, so $\operatorname{supp}Z(t)=\mathbb R$. $\square$

### Remark 4.4 (the deterministic limit $\alpha\uparrow1$ is singular)

In the dimensionless convention $c=\kappa=1$, as $\alpha\uparrow1$, $q^\alpha\to q$, so (1.2) gives $S(t)\to t$ in distribution and $f_{\alpha,\kappa}(t,\cdot)$ concentrates at $t$. Consequently $p_\lambda(t,x)$ with compact support $[-ct,ct]$ is recovered in the limit. At every $\alpha<1$, however, (4.2) gives positive mass outside the light cone. The causal support property is thus not stable as $\alpha\uparrow1$; it holds only at the integer value $\alpha=1$.

---

## 5. Heavy tails, moments, and the threshold $p=2\alpha$

The characteristic cusp (3.3) is the Fourier signature of heavy operational-time tails. It gives an exact moment criterion without any numerical input.

### Theorem 5.1 (fractional moment threshold)

For $Y(t)=X_{S(t)}$ with $t>0$ and $0<\alpha<1$:
\[
\mathbb E\bigl[|Y(t)|^p\bigr]<\infty
\quad\Longleftrightarrow\quad
0<p<2\alpha.
\tag{5.1}
\]
At $p=2\alpha$ and for all $p>2\alpha$ the absolute moment is infinite.

Consequently:
* the second moment and variance are infinite for every $\alpha\in(0,1)$;
* the first absolute moment is finite if and only if $\alpha>\tfrac12$;
* when $\alpha\le\tfrac12$, even the mean absolute displacement is infinite.

### Proof

We use the nonnegative integral identity, valid for every $0<p<2$,
\[
\int_0^\infty (1-\cos u)\,u^{-1-p}\,du
=I(p):=\frac{\pi}{2\Gamma(1+p)\sin(\pi p/2)}.
\tag{5.2}
\]
By the substitution $u=k|x|$,
\[
\int_0^\infty\bigl(1-\cos(kx)\bigr)k^{-1-p}\,dk
=I(p)|x|^p.
\tag{5.3}
\]
For a real random variable $Y$ with characteristic function $\phi_Y(k)=\mathbb E[e^{ikY}]$, Tonelli's theorem yields
\[
\int_0^\infty \frac{1-\Re\phi_Y(k)}{k^{1+p}}\,dk
=I(p)\,\mathbb E|Y|^p
\tag{5.4}
\]
with both sides finite or both infinite. Apply this to $\phi_Y=\phi_{\alpha,\kappa,t}$ from (3.1). As $k\to0$, Proposition 3.2 gives
\[
\frac{1-\Re\phi_Y(k)}{k^{1+p}}
\sim A_0\,k^{2\alpha-1-p}.
\tag{5.5}
\]
The integral near $0$ converges precisely when $2\alpha-1-p>-1$, i.e. $p<2\alpha$, and diverges when $p\ge2\alpha$. Near $\infty$, $|1-\Re\phi_Y|\le2$, so the integrand is bounded by $2k^{-1-p}$, which is integrable for every $p>0$. Thus (5.4) is finite exactly for $0<p<2\alpha$, proving (5.1). Since $2\alpha<2$, the case $p=2\alpha$ lies in $(0,2)$ and is infinite; for $p>2\alpha$, $|Y|^p\ge |Y|^{2\alpha}$ on $\{|Y|\ge1\}$, so those moments are infinite as well. $\square$

### Theorem 5.2 (exact power-law tail)

For fixed $t>0$ and $0<\alpha<1$,
\[
\Pr\bigl(|Y(t)|>R\bigr)
\sim K_{\alpha,\kappa,t}\,R^{-2\alpha}
\qquad(R\to\infty),
\tag{5.6}
\]
where
\[
K_{\alpha,\kappa,t}
=
\frac{2A_0\,\Gamma(2\alpha)\sin(\pi\alpha)}{\pi}
=
\frac{2\kappa t}{\pi}
\left(\frac{c^2}{2\lambda}\right)^\alpha
\Gamma(2\alpha)\sin(\pi\alpha).
\tag{5.7}
\]
Thus the distribution is regularly varying with tail index $2\alpha\in(0,2)$. For $\alpha=1/2$ (and $c=\lambda=\kappa=1$, $t=1.2$), (5.6) predicts a density tail coefficient
\[
C_{\mathrm{tail}}
=A_0\frac{\Gamma(1+2\alpha)\sin(\pi\alpha)}{\pi}
=\frac{t}{\sqrt{2}\,\pi},
\tag{5.8}
\]
which is confirmed by direct quadrature in `verification_output.txt`.

### Proof

We apply the standard symmetric Tauberian theorem (Feller): if a real symmetric random variable has characteristic function satisfying
\[
1-\phi(k)\sim A|k|^\beta,\qquad 0<\beta<2,\quad A>0,
\qquad k\to0,
\]
then
\[
\Pr(|Y|>R)\sim
\frac{2A\,\Gamma(\beta)\sin(\pi\beta/2)}{\pi}\,R^{-\beta}.
\tag{5.9}
\]
Equation (3.3) supplies this hypothesis with $\beta=2\alpha$ and $A=A_0$. Substituting gives (5.7). The constant in (5.9) is the one obtained from the universal integral
$\int_0^\infty(1-\cos u)u^{-1-\beta}du
=\frac{\pi}{2\Gamma(1+\beta)\sin(\pi\beta/2)}$; it also agrees with the direct convolution calculation using the stable density tail $f_{\alpha,\kappa}(t,s)\sim \frac{\alpha\kappa t}{\Gamma(1-\alpha)}s^{-1-\alpha}$ and the long-$s$ telegraph diffusive limit $p_\lambda(s,x)\sim c^{-1}\sqrt{\lambda/(2\pi s)}\exp(-\lambda x^2/(2c^2s))$. $\square$

### Remark 5.3 (scale of the tail)

The tail amplitude is proportional to $\kappa t\,(c^2/\lambda)^\alpha$, which has dimensions $\mathrm{L}^{2\alpha}$. The tail probability (5.6) is therefore dimensionless. In the dimensionless convention $c=\kappa=1$, the crossover radius grows with time roughly as $(\lambda^{-\alpha}t)^{1/(2\alpha)}$, consistent with the exact subordinator scaling $S(t)\overset d=t^{1/\alpha}S(1)$.

---

## 6. Frame dependence, proper time, and identifiability

### 6.1 Preferred laboratory time and frame dependence

The construction uses a fixed laboratory time slicing $t=\text{const}$ to define the Poisson switching rate $\lambda$, the stable clock $S(t)$, and the telegraph law. Both (2.1) and (3.1) depend explicitly on this slicing. Under a Lorentz boost the switching rate in the new laboratory time is not preserved, and, more decisively, the equal-time slice acquires points with $|x|>ct$ where the time order of events is reversed as in (4.3). Thus the law is not Poincaré-covariant. Even if one starts from a finite-speed process whose support respects the light cone, stable subordination destroys the property that is necessary for any relativistic particle interpretation.

### 6.2 Proper time cannot repair an acausal equal-time law

Along any future timelike worldline parametrized by proper time $\tau$, with laboratory time $t(\tau)$,
\[
\frac{dt}{d\tau}\ge1,\qquad
\left|\frac{dx}{d\tau}\right|\le c\,\frac{dt}{d\tau}.
\]
Hence $|x(t)-x(0)|\le ct$ at each laboratory time $t$. Randomizing proper time by a positive clock does not change this geometric inequality if the resulting process is still a classical causal worldline. Our process violates it with positive probability at every $t>0$. Thus a proper-time reparametrization cannot restore causality once the laboratory-time law has positive mass outside the light cone.

### 6.3 Direct versus inverse subordination

Direct stable subordination $X_{S(t)}$ has power tails $R^{-2\alpha}$ and infinite variance. Inverse subordination $X_{E(t)}$ has much thinner tails in general (the inverse clock is concentrated near $t^\alpha$ rather than having heavy power tails), but Proposition 4.3 shows it still has unbounded support at every fixed $t>0$. Thus even the clock behind standard Caputo time-fractional telegraph equations cannot give strict compact support on a laboratory-time slice unless the clock is the deterministic clock $\alpha=1$. The two constructions should not be conflated: direct subordination is superdiffusive and has tail index $2\alpha$; inverse subordination changes the time-fractional equation without producing the same power-tail homology.

### 6.4 Identifiability of the clock

From Theorem 5.2, the asymptotic tail exponent of the position distribution is $2\alpha$, independent of the rate $\lambda$ and scale $\kappa$ (they enter only the amplitude). Far-tail data alone therefore identify $\alpha$ via the exponent, while the amplitude contains $\kappa t(c^2/\lambda)^\alpha$ and has a degeneracy between $\kappa$, $\lambda$, and $\alpha$. Inside the light cone, the small-$k$ coefficient $A_0$ is the same combination and likewise cannot separate $\kappa$ from $\lambda$. Thus far-tail data from $Y(t)$ at a single time determine at best $(2\alpha,\kappa t(c^2/\lambda)^\alpha)$, with an exact algebraic degeneracy $\kappa\leftrightarrow\lambda$ at fixed $\alpha,t$. This is not a claim of statistical optimality; it is an exact degeneracy of the asymptotic parameters of the subordinated law.

---

## 7. Explicit counterexamples to natural claims

1. **“Stable subordination preserves finite propagation speed.”**
   False. The base telegraph satisfies $|X_s|\le cs$ a.s., but for every $t>0$ and every $R>0$, Theorem 4.1 gives $\Pr(|Y(t)|>R)>0$; in particular (4.2) gives mass outside $|x|\le ct$. Even the inverse clock fails, by Proposition 4.3.

2. **“Finite-speed processes have finite moments after random time change.”**
   False. The base telegraph has all moments finite, but Theorem 5.1 shows $\mathbb E|Y(t)|^p<\infty$ iff $p<2\alpha$; the second moment is always infinite for $0<\alpha<1$, and for $\alpha\le1/2$ even the first absolute moment diverges.

3. **“Inverse stable subordination keeps the solution supported in the light cone.”**
   False. Proposition 4.3 proves positive probability outside every bounded interval, for every $t>0$.

4. **“A positive random clock preserves Lorentz covariance.”**
   False in this setting. The direct process violates causal support; outside-cone events reverse time order under a boost. Lorentz covariance of a classical point-particle law forces support in the future light cone.

5. **“Fractional order can be read off without amplitude/frame information.”**
   Only the exponent $2\alpha$ is identifiable from the far tail; the amplitude is degenerate in $\kappa,\lambda$, and the entire law is tied to a chosen laboratory slicing.

---

## 8. What remains open

1. **3+1D covariant processes.** Extend the exact $1+1$ telegraph/subordination analysis to a $3+1$ process with velocities on the mass shell or the light cone. In $d$ spatial dimensions a diffusive operational-time scaling suggests tail index $2\alpha$ for the radius and density $R^{-d-2\alpha}$, but an exact kernel with finite base speed and a Lorentz-covariant clock has not been constructed here.

2. **Proper-time / worldline subordination.** Characterize independent random clocks along a timelike worldline in terms of proper time while maintaining the mass-shell constraint and a Lorentz-covariant probability law. The obstacle is that a boost-invariant nonzero drift on the rapidity hyperboloid lacks a normalizable stationary measure; a rigorous existence/uniqueness theory for such constrained stochastic processes remains open.

3. **Causal nonlocal semigroups.** Are there positive, Lorentz-covariant Markov semigroups on Minkowski space whose generators are nonlocal fractional powers and whose transition probabilities are still supported in the future light cone? Our results rule out the particular telegraph/subordination construction, not all conceivable causal nonlocal semigroups.

4. **Inverse-clock exact tail.** We proved support unboundedness for $Z(t)=X_{E(t)}$ but not its precise tail constant and moment class; this requires a detailed small-$k$/large-$x$ analysis of the inverse-subordinator mixture and is left open.

5. **Statistical identifiability with finite samples.** The exact algebraic degeneracy in Section 6.4 is only a first step; minimax estimation of $\alpha$ from finite, noisy trajectory data in the presence of Lorentz-violating nuisance parameters is open.

---

## Appendix A. Bessel normalization identity

Set $c=1$ and $z=\lambda s$. For $|x|<s$, put $x=sy$, $r=s\sqrt{1-y^2}$. Using
\[
I_0(\lambda r)=\sum_{m=0}^\infty \frac{(\lambda r/2)^{2m}}{(m!)^2},
\qquad
I_1(\lambda r)=\sum_{m=0}^\infty \frac{(\lambda r/2)^{2m+1}}{m!(m+1)!},
\]
and
\[
\int_{-1}^{1}(1-y^2)^m\,dy=\frac{2^{2m+1}(m!)^2}{(2m+1)!},
\]
one obtains
\[
\int_{-s}^{s}I_0(\lambda r)\,dx
=2s\sum_{m=0}^\infty\frac{z^{2m}}{(2m+1)!}
=\frac{2\sinh z}{\lambda},
\]
and
\[
\int_{-s}^{s}\frac{s}{r}I_1(\lambda r)\,dx
=\frac{z^2}{\lambda}\sum_{m=0}^\infty\frac{z^{2m}}{(m+1)(2m+1)!}.
\]
Let $S(z)=\sum_{m=0}^\infty \frac{z^{2m+2}}{(m+1)(2m+1)!}$. Then
$S'(z)=2\sum_{m=0}^\infty z^{2m+1}/(2m+1)!=2\sinh z$, so
$S(z)=2(\cosh z-1)$. Therefore
\[
\int_{-s}^{s}
\left[I_0(\lambda r)+\frac{s}{r}I_1(\lambda r)\right]dx
=\frac{2}{\lambda}\bigl(\sinh z+\cosh z-1\bigr)
=\frac{2}{\lambda}(e^{\lambda s}-1).
\]
Multiplying by $\lambda e^{-\lambda s}/2$ gives $1-e^{-\lambda s}$, and adding the delta mass $e^{-\lambda s}$ gives $1$.

## Appendix B. Moment integral and Tauberian constant

For $0<p<2$,
\[
I(p)=\int_0^\infty (1-\cos u)u^{-1-p}\,du
=\frac{\pi}{2\Gamma(1+p)\sin(\pi p/2)}.
\tag{B.1}
\]
Indeed, integration by parts gives
\[
I(p)=\frac1p\int_0^\infty y^{-p}\sin y\,dy
=\frac1p\Gamma(1-p)\cos\!\left(\frac{\pi p}{2}\right),
\]
and the gamma reflection formula gives (B.1). The Tauberian constant in (5.9) is obtained by matching $A|k|^\beta$ with the small-$k$ expansion of a symmetric density behaving as $C|x|^{-1-\beta}$:
\[
1-\phi(k)\sim 2C\int_0^\infty (1-\cos kx)x^{-1-\beta}dx
=2C\,I(\beta)|k|^\beta,
\]
so $C=A/(2I(\beta))=A\Gamma(1+\beta)\sin(\pi\beta/2)/\pi$; integrating the two symmetric tails gives $2\int_R^\infty Cx^{-1-\beta}dx=\frac{2C}{\beta}R^{-\beta}$, which yields (5.9).

## Appendix C. Dimensional restoration

With $c$ restored, $[c]=\mathrm{L}\mathrm{T}^{-1}$, $[\lambda]=\mathrm{T}^{-1}$, and $[\kappa]=\mathrm{T}^{\alpha-1}$:
* $r_\pm$ have dimension $\mathrm{T}^{-1}$;
* $\Lambda=r_+-r_-$ has dimension $\mathrm{T}^{-1}$;
* $\kappa t[-r_\pm]^\alpha$ is dimensionless;
* $A_0=\kappa t(c^2/(2\lambda))^\alpha$ has dimension $\mathrm{L}^{2\alpha}$;
* $K_{\alpha,\kappa,t}R^{-2\alpha}$ is dimensionless;
* the q-kernel (3.8) has dimension $\mathrm{L}^{-1}$, as a density in $x$ should.

The dimensionless calculations in `verify_subordination.py` set $c=\kappa=1$; dimensional quantities are recovered by inserting the powers above.

---

## Verification files

* `verify_subordination.py`: numerical checks of the telegraph normalization, characteristic formulas, subordinated characteristic function, small-$k$ cusp, positivity, tail constant, and light-cone lower bound.
* `verification_output.txt`: saved output of the script (all quadrature errors below $10^{-9}$ except the deliberately truncated $k=0$ tail integral, which is explained in the output).
* `references.md`: separated list of classical tools, prior project inputs, and results proved here.
