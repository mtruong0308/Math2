# Anisotropic quadratic Bessel-tempered kernels: exact tail and sharp radial exponential-moment threshold depending on eigenvalue multiplicity

**Member:** `m2` (swarm `smy59stgp`, direction `d11`).
**Target open point:** `results/fractional_pde_findings.tex`, Part VI, *Open points*, item 6 (“Anisotropic/multi-parameter tempering”, lines 5204–5207): Theorem 5.3 of Part VI gives the endpoint criterion for the radial Bessel-tempered symbol, and leaves the analogue for anisotropic/multi-parameter symbols open.
**Files of this directory:** `report.md` (this file, complete proof), `sources.md` (separation of archived and new material), `verify.py`, `verify_output.txt`.

---

## 0. Main result and scope

Let $d\ge1$, $0<s<1$, $\lambda\ge0$, and $t>0$. Let $Q$ be a real symmetric positive definite $d\times d$ matrix with eigenvalues
$$
0<q_1\le q_2\le\cdots\le q_d=:q_{\max},
\tag{0.1}
$$
and let
$$
m:=\dim\ker(Q-q_{\max}I)\in\{1,\dots,d\}
\tag{0.2}
$$
be the multiplicity of the largest eigenvalue. Define the quadratic anisotropic Bessel-tempered operator
$$
L_{\lambda,Q,s}:=\bigl(\lambda^2+\xi^{\mathsf T}Q\xi\bigr)^s-\lambda^{2s}
\quad\text{on }\mathbb R^d,
\tag{0.3}
$$
i.e. the operator with Fourier multiplier $\psi_{\lambda,Q,s}(\xi):=(\lambda^2+\xi^{\mathsf T}Q\xi)^s-\lambda^{2s}$, where, as in the archive, $\widehat f(\xi)=\int_{\mathbb R^d}e^{-ix\cdot\xi}f(x)\,dx$ and $f(x)=(2\pi)^{-d}\int e^{ix\cdot\xi}\widehat f(\xi)\,d\xi$. Its heat equation
$$
\partial_tu+L_{\lambda,Q,s}u=0,\qquad u(0)=f,
\tag{0.4}
$$
has the fundamental solution $p_{\lambda,Q,t}$ determined by
$$
\widehat{p_{\lambda,Q,t}}(\xi)=e^{-t\psi_{\lambda,Q,s}(\xi)}.
\tag{0.5}
$$
For $Q=I_d$ this is the radial Bessel-tempered operator of Part VI of the archive, whose fundamental solution is denoted $p_{\lambda,t}$ there. Put
$$
r_Q(x):=\bigl|Q^{-1/2}x\bigr|=\bigl(x^{\mathsf T}Q^{-1}x\bigr)^{1/2},\qquad x\in\mathbb R^d,
\tag{0.6}
$$
and let $C_{d,s}(\lambda,t)$ be the explicit archived tail constant recalled in (1.3) below.

**Theorem 1 (anisotropic quadratic Bessel-tempered kernel).**

**(A) Exact linear change of variables.** For every $x\in\mathbb R^d$, $\lambda\ge0$, $t>0$,
$$
p_{\lambda,Q,t}(x)=(\det Q)^{-1/2}\,p_{\lambda,t}\!\left(Q^{-1/2}x\right),
\tag{0.7}
$$
where $p_{\lambda,t}=p_{\lambda,I_d,t}$ is the archived radial kernel. In particular $p_{\lambda,Q,t}$ is a smooth positive probability density on $\mathbb R^d$.

**(B) Sharp directional tail for $\lambda>0$.** As $|x|\to\infty$, uniformly over all directions $x/|x|\in S^{d-1}$,
$$
p_{\lambda,Q,t}(x)
=(\det Q)^{-1/2}\,C_{d,s}(\lambda,t)\,
e^{-\lambda r_Q(x)}\,r_Q(x)^{-\frac{d+1}{2}-s}\bigl(1+o(1)\bigr).
\tag{0.8}
$$

**(C) Sharp radial exponential-moment threshold for $\lambda>0$.** For $b\ge0$ define
$$
M_{\lambda,Q,t}(b):=\int_{\mathbb R^d}e^{b|x|}p_{\lambda,Q,t}(x)\,dx\in[0,\infty].
\tag{0.9}
$$
Then
$$
M_{\lambda,Q,t}(b)
\begin{cases}
<\infty, & 0\le b<\dfrac{\lambda}{\sqrt{q_{\max}}},\\[2mm]
=\infty, & b>\dfrac{\lambda}{\sqrt{q_{\max}}},\\[2mm]
<\infty\ \text{ if and only if }\ s>\dfrac{m-1}{2},
   & b=\dfrac{\lambda}{\sqrt{q_{\max}}}.
\end{cases}
\tag{0.10}
$$
At the endpoint $b=\lambda/\sqrt{q_{\max}}$:
* if $s=(m-1)/2$ (which can occur inside $0<s<1$ only for $m=2$ with $s=1/2$, or $m=1$ with $s=0$ outside the range), the truncated integral diverges logarithmically;
* if $s<(m-1)/2$ (possible only for $m\ge2$), it diverges like a power, more precisely the radial integrand is comparable to $r^{(m-3)/2-s}$ as $r\to\infty$;
* if $m=1$ (simple largest eigenvalue), the endpoint integral is finite for every $s\in(0,1)$.

**(D) Polynomial moments.** For $\lambda=0$, $t>0$, and every $q\ge0$,
$$
\int_{\mathbb R^d}|x|^q\,p_{0,Q,t}(x)\,dx<\infty
\quad\Longleftrightarrow\quad q<2s,
\tag{0.11}
$$
with logarithmic divergence at $q=2s$, and $M_{0,Q,t}(b)=\infty$ for every $b>0$. For $\lambda>0$ all polynomial moments are finite.

**(E) Linear exponential moments.** For $\lambda>0$ and $a\in\mathbb R^d$,
$$
\int_{\mathbb R^d}e^{a\cdot x}\,p_{\lambda,Q,t}(x)\,dx<\infty
\quad\Longleftrightarrow\quad |Q^{1/2}a|\le\lambda .
\tag{0.12}
$$
Thus the linear-moment domain is the closed ellipsoid $\{a: a^{\mathsf T}Qa\le\lambda^2\}$, whereas the radial exponential-moment set is the half-line $[0,\lambda/\sqrt{q_{\max}})$ or $[0,\lambda/\sqrt{q_{\max}}]$ according to the endpoint criterion in (0.10).

**What is settled and what is not.** Theorem 1 settles the anisotropic *quadratic-metric* (elliptical, multi-scale) extension of the Bessel-tempered symbol: it allows arbitrary positive eigenvalues $q_1,\dots,q_d$, hence genuine multi-parameter anisotropy, and shows that the endpoint exponential-moment criterion depends on the multiplicity $m$ of $q_{\max}$, not on the spatial dimension $d$ alone. For scalar $Q=qI_d$ one has $m=d$, $b_{\max}=\lambda/\sqrt q$, and (0.10) reduces, after the scaling $x\mapsto x/\sqrt q$, to the archived radial Theorem 5.3. We do **not** prove the corresponding threshold for a fully general tempered stable symbol with arbitrary Rosiński spectral measure; that remains open. We make no claim on bounded domains, spectral operators on intervals, time-asymptotics, or nonlinear equations, and no literature-priority claim.

A second genuinely multi-parameter family (with different orders and different tempering rates in different coordinates) is the following; its endpoint behaves differently, because the tail maxima are attained along coordinate axes.

**Proposition 2 (product multi-parameter tempering).** Let $d\ge2$, $0<s_i<1$, $\lambda_i>0$, $c_i>0$ for $i=1,\dots,d$, and $t>0$. Define the product symbol
$$
\psi(\xi):=\sum_{i=1}^d c_i\Bigl[(\lambda_i^2+\xi_i^2)^{s_i}-\lambda_i^{2s_i}\Bigr],
\tag{0.13}
$$
and its fundamental solution $p_t$ by $\widehat{p_t}(\xi)=e^{-t\psi(\xi)}$. Then
$$
p_t(x)=\prod_{i=1}^d p^{(i)}_{\lambda_i,t c_i}(x_i),
\tag{0.14}
$$
where $p^{(i)}_{\lambda,t}$ denotes the archived one-dimensional kernel of order $s_i$ (Part VI, $d=1$). Put
$$
\lambda_{\min}:=\min_{1\le i\le d}\lambda_i,\qquad
I_{\min}:=\{i:\lambda_i=\lambda_{\min}\},\qquad m_{\min}:=|I_{\min}|.
\tag{0.15}
$$
Then the radial exponential-moment integral $M(b):=\int_{\mathbb R^d}e^{b|x|}p_t(x)\,dx$ satisfies
$$
M(b)
\begin{cases}
<\infty, & 0\le b<\lambda_{\min},\\
=\infty, & b>\lambda_{\min},
\end{cases}
\tag{0.16}
$$
and at the endpoint $b=\lambda_{\min}$ one has $M(\lambda_{\min})<\infty$ for **every** choice of $s_1,\dots,s_d\in(0,1)$, independently of $m_{\min}$. Moreover, if $\min_i|x_i|\to\infty$, then
$$
p_t(x)=\prod_{i=1}^d C_{1,s_i}(\lambda_i,t c_i)\,
e^{-\lambda_i|x_i|}|x_i|^{-1-s_i}\bigl(1+o(1)\bigr).
\tag{0.17}
$$
(Here $C_{1,s_i}$ is (1.3) with $d=1$.) The difference between (0.10) and (0.16) is the essential anisotropy effect: in the quadratic-metric family the maximum of $|Q^{1/2}\omega|$ is attained on a spherical manifold whose codimension produces the power $r^{-(d-m)/2}$ and the threshold $s>(m-1)/2$, whereas in the product family the maximizers of $b|x|-\sum\lambda_i|x_i|$ at $b=\lambda_{\min}$ are coordinate axes and the product tail factors are one-dimensional, so every $s_i>0$ gives convergence.

---

## 1. Archived inputs used (quoted for reference; not claimed as new)

All numbered formulas in this section are quoted from `results/fractional_pde_findings.tex`, Part VI (Bessel-tempered fractional heat equations), member `m2` of swarm `smy3j7b6h`.

**(A1) Definitions, Fourier convention, positivity and smoothness.**
The symbol and heat kernel are
$$
\psi_{\lambda,s}(\xi)=(\lambda^2+|\xi|^2)^s-\lambda^{2s},\qquad
\widehat{p_{\lambda,t}}(\xi)=e^{-t\psi_{\lambda,s}(\xi)},
\tag{1.1}
$$
with $p_{\lambda,t}\in L^1(\mathbb R^d)$, $\int p_{\lambda,t}=1$ (Part VI §2.1). By Part VI Theorem 2.3 the semigroup is positivity preserving and $p_{\lambda,t}$ is a smooth positive probability density (given by a positive Gaussian mixture). We use only this positivity/smoothness and the Fourier definition (1.1).

**(A2) Sharp exponential tail ($\lambda>0$).**
By Part VI Theorem 4.2, equations (4.4)–(4.5), for every $d\ge1$, $0<s<1$, $\lambda>0$, $t>0$, as $r=|x|\to\infty$ (hence uniformly in direction),
$$
p_{\lambda,t}(x)=C_{d,s}(\lambda,t)\,e^{-\lambda r}r^{-\frac{d+1}{2}-s}\bigl(1+o(1)\bigr),
\tag{1.2}
$$
where
$$
C_{d,s}(\lambda,t)
=\frac{s\,t}{\Gamma(1-s)}\,
2^{\,s+\frac{1-d}{2}}\,
\pi^{\,\frac{1-d}{2}}\,
\lambda^{\,s+\frac{d-1}{2}}\,
e^{\,t\lambda^{2s}}>0 .
\tag{1.3}
$$
We use (1.2)–(1.3) as the exact input; no part of its proof is repeated.

**(A3) Untempered polynomial tail ($\lambda=0$).**
By Part VI Theorem 4.3, equation (4.6), as $|x|\to\infty$,
$$
p_{0,t}(x)=C_{0,d,s}\,t\,|x|^{-d-2s}\bigl(1+o(1)\bigr),
\qquad
C_{0,d,s}:=\frac{s\,2^{2s}\Gamma(\frac d2+s)}{\pi^{d/2}\Gamma(1-s)}>0 .
\tag{1.4}
$$
By Part VI Theorem 5.2, equation (5.5), for $q\ge0$,
$$
\int_{\mathbb R^d}|x|^q p_{0,t}(x)\,dx<\infty\iff q<2s,
\tag{1.5}
$$
with logarithmic divergence at $q=2s$; all polynomial moments are finite for $\lambda>0$.

**(A4) Radial exponential moments and endpoint criterion.**
By Part VI Theorem 5.3, equation (5.6), for $Q=I_d$,
$$
M_{\lambda,t}(b):=\int_{\mathbb R^d}e^{b|x|}p_{\lambda,t}(x)\,dx
\begin{cases}
<\infty, & 0\le b<\lambda,\\
=\infty, & b>\lambda,\\
<\infty\iff s>\dfrac{d-1}{2}, & b=\lambda,
\end{cases}
\tag{1.6}
$$
with logarithmic divergence at $b=\lambda$, $s=(d-1)/2$.

Classical facts used without further quotation: the Fourier inversion theorem and change of variables in $\mathbb R^d$; polar coordinates; Fubini–Tonelli for nonnegative integrands.

---

## 2. Proof of Theorem 1

### 2.1 Proof of (A): exact Fourier change of variables

Since $Q$ is real symmetric positive definite, $Q^{1/2}$ and $Q^{-1/2}$ are real symmetric positive definite and $\det(Q^{1/2})=(\det Q)^{1/2}$. For $\xi\in\mathbb R^d$ put $\eta:=Q^{1/2}\xi$; then $\xi=Q^{-1/2}\eta$, $d\xi=(\det Q)^{-1/2}d\eta$, and
$$
\lambda^2+\xi^{\mathsf T}Q\xi=\lambda^2+\eta\cdot\eta=\lambda^2+|\eta|^2 .
\tag{2.1}
$$
Also $\xi\cdot x=\eta\cdot(Q^{-1/2}x)$. Therefore, starting from (0.5) and Fourier inversion (or, equivalently, from the definition $\widehat p=e^{-t\psi}$ in the sense of tempered distributions; the multiplier is bounded and decays at infinity so the inverse transform is a continuous bounded function),
$$
\begin{aligned}
p_{\lambda,Q,t}(x)
&=\frac{1}{(2\pi)^d}\int_{\mathbb R^d}
 e^{-t[(\lambda^2+\xi^{\mathsf T}Q\xi)^s-\lambda^{2s}]}e^{i\xi\cdot x}\,d\xi \\
&=\frac{1}{(2\pi)^d}\int_{\mathbb R^d}
 e^{-t[(\lambda^2+|\eta|^2)^s-\lambda^{2s}]}
 e^{i\eta\cdot(Q^{-1/2}x)}\,(\det Q)^{-1/2}d\eta \\
&=(\det Q)^{-1/2}\,p_{\lambda,t}\!\left(Q^{-1/2}x\right).
\end{aligned}
\tag{2.2}
$$
This is (0.7). Positivity and smoothness of $p_{\lambda,Q,t}$ follow immediately from the corresponding archived properties of $p_{\lambda,t}$ (A1), and
$$
\int_{\mathbb R^d}p_{\lambda,Q,t}(x)\,dx
=(\det Q)^{-1/2}\int p_{\lambda,t}(Q^{-1/2}x)\,dx
=\int p_{\lambda,t}(y)\,dy=1
\tag{2.3}
$$
by the change of variables $y=Q^{-1/2}x$, $dx=(\det Q)^{1/2}dy$.

### 2.2 Proof of (B): tail asymptotic

Let $y=Q^{-1/2}x$, so $|y|=r_Q(x)$. Since $Q^{-1/2}$ is invertible, $|x|\to\infty$ is equivalent to $|y|\to\infty$; moreover
$$
q_{\max}^{-1/2}|x|\le |Q^{-1/2}x|\le q_{\min}^{-1/2}|x|
\tag{2.4}
$$
(where $q_{\min}=q_1$), so the convergence $|x|\to\infty$ is uniform in direction and (1.2) applies with $r=r_Q(x)$. Inserting (1.2) into (0.7) gives exactly (0.8):
$$
p_{\lambda,Q,t}(x)
=(\det Q)^{-1/2}C_{d,s}(\lambda,t)e^{-\lambda r_Q(x)}
 r_Q(x)^{-\frac{d+1}{2}-s}\bigl(1+o(1)\bigr),
\qquad |x|\to\infty .
$$
The $o(1)$ is uniform in directions because (1.2) is a radial formula with a one-variable $o(1)$ as $r\to\infty$.

### 2.3 An angular Laplace lemma

For $\omega\in S^{d-1}$ define
$$
h(\omega):=\bigl|Q^{1/2}\omega\bigr|
=\bigl(\omega^{\mathsf T}Q\omega\bigr)^{1/2},
\qquad h_{\max}:=\max_{\omega\in S^{d-1}}h(\omega)=\sqrt{q_{\max}} .
\tag{2.5}
$$
Let
$$
\mathcal M:=\{\omega\in S^{d-1}:h(\omega)=h_{\max}\}.
\tag{2.6}
$$

**Lemma 2.1 (Morse–Bott angular localization).**
*The set $\mathcal M$ is the unit sphere in the eigenspace $\ker(Q-q_{\max}I)$; it is a smooth submanifold of $S^{d-1}$ of dimension $m-1$. There exist constants $0<c\le C<\infty$ depending only on $Q$ such that for every $r\ge1$,*
$$
c\,r^{-(d-m)/2}
\le \int_{S^{d-1}}e^{-\lambda r\,(h_{\max}-h(\omega))}\,d\sigma(\omega)
\le C\,r^{-(d-m)/2}.
\tag{2.7}
$$

**Proof.** Choose an orthonormal basis of $\mathbb R^d$ diagonalizing $Q$:
$Q=\operatorname{diag}(q_1,\dots,q_{d-m},q_{\max},\dots,q_{\max})$ with the last $m$ eigenvalues equal to $q_{\max}$. Write $\omega=(y,\sqrt{1-|y|^2}\,\theta)$ with $y\in\mathbb R^{d-m}$, $|y|<1$, $\theta\in S^{m-1}$; this parametrizes a neighbourhood of $\mathcal M$ (for $m=1$, $\theta\in\{\pm1\}$ and $\mathcal M=\{\pm e_d\}$ is zero-dimensional). For $|y|\le\frac12$,
$$
\begin{aligned}
h(\omega)^2
&=q_{\max}(1-|y|^2)+\sum_{j=1}^{d-m}q_jy_j^2\\
&=q_{\max}-\sum_{j=1}^{d-m}(q_{\max}-q_j)y_j^2,
\end{aligned}
\tag{2.8}
$$
hence, with constants uniform for $|y|\le\frac12$,
$$
h_{\max}-h(\omega)
=\frac{1}{2\sqrt{q_{\max}}}\sum_{j=1}^{d-m}(q_{\max}-q_j)y_j^2+O(|y|^4),
\tag{2.9}
$$
so $c_1|y|^2\le h_{\max}-h(\omega)\le C_1|y|^2$ in this chart. The surface measure is comparable to $dy\,d\sigma_{S^{m-1}}(\theta)$ on $|y|\le\frac12$ (the parametrization is a diffeomorphism with bounded nonzero Jacobian). Split $S^{d-1}$ into $|y|\le\delta$ and $|y|\ge\delta$ with $\delta>0$ small. On $|y|\le\delta$, (2.9) gives
$$
\int_{|y|\le\delta}e^{-\lambda r(h_{\max}-h)}\,d\sigma
\asymp \int_{|y|\le\delta}e^{-c_2\lambda r|y|^2}\,dy
\asymp r^{-(d-m)/2}
\tag{2.10}
$$
for $r\ge1$ (upper bound by extending to $\mathbb R^{d-m}$; lower bound by restricting to $|y|\le r^{-1/2}$). On $|y|\ge\delta$, $h_{\max}-h\ge c_3>0$ by compactness and the strict maximum away from $\mathcal M$, so that part is $O(e^{-c_3\lambda r})$, which is smaller than $r^{-(d-m)/2}$. This proves (2.7). $\square$

### 2.4 Proof of (C): radial exponential moments

By (0.7) and the change of variables $x=Q^{1/2}y$ (so $dx=(\det Q)^{1/2}dy$ and $|x|=|Q^{1/2}y|$),
$$
\begin{aligned}
M_{\lambda,Q,t}(b)
&=\int_{\mathbb R^d}e^{b|x|}(\det Q)^{-1/2}p_{\lambda,t}(Q^{-1/2}x)\,dx \\
&=\int_{\mathbb R^d}e^{b|Q^{1/2}y|}p_{\lambda,t}(y)\,dy .
\end{aligned}
\tag{2.11}
$$
Since $p_{\lambda,t}$ is radial, write $y=r\omega$ with $r=|y|>0$, $\omega\in S^{d-1}$; by Tonelli (the integrand is nonnegative),
$$
M_{\lambda,Q,t}(b)
=\int_{S^{d-1}}\int_0^\infty e^{b r h(\omega)}
 p_{\lambda,t}(r\omega)\,r^{d-1}\,dr\,d\sigma(\omega).
\tag{2.12}
$$
Let
$$
\beta:=\frac{d+1}{2}+s,\qquad C_0:=C_{d,s}(\lambda,t)>0 .
\tag{2.13}
$$
By (1.2), $p_{\lambda,t}(r\omega)=C_0e^{-\lambda r}r^{-\beta}(1+o(1))$ as $r\to\infty$; by Theorem 2.3 of Part VI, $p_{\lambda,t}(r\omega)$ is smooth and hence bounded for $0\le r\le1$ (uniform in $\omega$ since it is radial).

**Subcritical $b\sqrt{q_{\max}}<\lambda$.** Since $h(\omega)\le\sqrt{q_{\max}}$,
$$
M_{\lambda,Q,t}(b)
\le \sigma(S^{d-1})\int_0^\infty e^{b\sqrt{q_{\max}}r}p_{\lambda,t}(r)\,r^{d-1}\,dr<\infty,
\tag{2.14}
$$
because $e^{-(\lambda-b\sqrt{q_{\max}})r}r^{d-1-\beta}$ is integrable at infinity and the integrand is bounded near $0$.

**Supercritical $b\sqrt{q_{\max}}>\lambda$.** Choose an open set $U\subset S^{d-1}$ and $h_0>\lambda/b$ such that $h(\omega)\ge h_0$ on $U$ (possible since $\max h=\sqrt{q_{\max}}$). On $U$, by (1.2),
$$
\int_0^\infty e^{b r h(\omega)}p_{\lambda,t}(r)\,r^{d-1}\,dr
\ge c\int_R^\infty e^{(b h_0-\lambda)r}r^{d-1-\beta}\,dr=\infty,
\tag{2.15}
$$
so $M_{\lambda,Q,t}(b)=+\infty$.

**Endpoint $b=b_*:=\lambda/\sqrt{q_{\max}}$.** Write $h_{\max}=\sqrt{q_{\max}}$; then $b_*h_{\max}=\lambda$ and
$$
e^{b_* r h(\omega)}p_{\lambda,t}(r)
=e^{\lambda r}e^{-\lambda r(h_{\max}-h(\omega))}p_{\lambda,t}(r).
\tag{2.16}
$$
Using Lemma 2.1,
$$
c\,e^{\lambda r}r^{-(d-m)/2}
\le\int_{S^{d-1}}e^{b_* r h(\omega)}\,d\sigma(\omega)
\le C\,e^{\lambda r}r^{-(d-m)/2}
\qquad(r\ge1).
\tag{2.17}
$$
Combining (2.12), (2.17) and (1.2) yields, for $R\ge1$,
$$
c'\int_R^\infty r^{d-1-\beta}e^{-\lambda r}e^{\lambda r}r^{-(d-m)/2}\,dr
\le\int_{S^{d-1}}\int_R^\infty e^{b_* r h(\omega)}p_{\lambda,t}(r)r^{d-1}\,dr\,d\sigma
\le C'\int_R^\infty (\cdots)\,dr .
\tag{2.18}
$$
The common radial power is
$$
d-1-\beta-\frac{d-m}{2}
=d-1-\frac{d+1}{2}-s-\frac{d-m}{2}
=\frac{m-3}{2}-s.
\tag{2.19}
$$
Therefore the endpoint integral converges if and only if
$$
\frac{m-3}{2}-s<-1
\quad\Longleftrightarrow\quad
s>\frac{m-1}{2},
\tag{2.20}
$$
diverges logarithmically when $s=(m-1)/2$ (then the integrand is comparable to $r^{-1}$), and diverges like a power when $s<(m-1)/2$. For $m=1$ the condition $s>0$ is automatic, so the endpoint is finite for all $s\in(0,1)$. This proves (0.10) and the endpoint statements.

### 2.5 Proof of (D): polynomial moments and $\lambda=0$

Assume $\lambda=0$. By (0.7) with $\lambda=0$ and the change $x=Q^{1/2}y$,
$$
\int_{\mathbb R^d}|x|^q p_{0,Q,t}(x)\,dx
=\int_{\mathbb R^d}|Q^{1/2}y|^q p_{0,t}(y)\,dy.
\tag{2.21}
$$
Since $q_{\min}^{1/2}|y|\le |Q^{1/2}y|\le q_{\max}^{1/2}|y|$, we have $|Q^{1/2}y|^q\asymp |y|^q$ for every fixed $q\ge0$ (constants depending on $Q,q$). Thus (2.21) is finite exactly when $\int|y|^q p_{0,t}(y)\,dy$ is finite, which by (1.5) holds iff $q<2s$, with logarithmic divergence at $q=2s$. Likewise, for $b>0$, restricting to the direction of an eigenvector of $q_{\max}$ in (2.11),
$$
M_{0,Q,t}(b)\ge \int_R^\infty e^{b\sqrt{q_{\max}}\,r}p_{0,t}(r)r^{d-1}\,dr=\infty
\tag{2.22}
$$
because $p_{0,t}(r)\sim C_{0,d,s}t\,r^{-d-2s}$ and the exponential factor dominates every power. For $\lambda>0$, all polynomial moments are finite by (1.2) and (0.7); transforming the archived moment formula (5.1) of Part VI is immediate from (0.7) and Fourier differentiation, but is not needed below.

### 2.6 Proof of (E): linear exponential moments

Let $a\in\mathbb R^d$ and put $u:=Q^{1/2}a$. By (0.7) and $x=Q^{1/2}y$,
$$
\int_{\mathbb R^d}e^{a\cdot x}p_{\lambda,Q,t}(x)\,dx
=\int_{\mathbb R^d}e^{(Q^{1/2}a)\cdot y}p_{\lambda,t}(y)\,dy
=\int_{\mathbb R^d}e^{u\cdot y}p_{\lambda,t}(y)\,dy .
\tag{2.23}
$$
If $u=0$ this equals $1$. Assume $u\ne0$; by rotation invariance of $p_{\lambda,t}$, assume $u=\rho e_1$ with $\rho=|u|$. Then, using polar coordinates and the fact that the maximum of $\omega_1$ on $S^{d-1}$ is attained at the isolated pair $\omega=\pm e_1$ with a nondegenerate quadratic maximum, the same Morse–Bott argument with $m=1$ (the maximum set is $S^0$) gives
$$
\int_{S^{d-1}}e^{\rho r\omega_1}\,d\sigma(\omega)
\asymp e^{\rho r}r^{-(d-1)/2}\qquad(r\ge1).
\tag{2.24}
$$
Indeed, near $\omega=\pm e_1$, $\omega_1=\pm(1-\frac12|\theta|^2+O(|\theta|^4))$ in local coordinates $\theta\in\mathbb R^{d-1}$, so the angular integral is $\asymp e^{\rho r}r^{-(d-1)/2}$; the rest of the sphere contributes exponentially less. Inserting (2.24) and (1.2) into the polar formula gives at the endpoint $\rho=\lambda$:
$$
\int_{S^{d-1}}\int_R^\infty e^{\lambda r\omega_1}p_{\lambda,t}(r)r^{d-1}\,dr\,d\sigma
\asymp \int_R^\infty r^{d-1-\beta-\frac{d-1}{2}}\,dr
=\int_R^\infty r^{-1-s}\,dr<\infty
\tag{2.25}
$$
because $\beta=(d+1)/2+s$. If $\rho<\lambda$, the exponential decay $e^{-(\lambda-\rho)r}$ makes the integral finite; if $\rho>\lambda$, it diverges exponentially along the direction of $e_1$. This proves (0.12).

### 2.7 Proof of Proposition 2 (product multi-parameter tempering)

The factorization (0.14) follows immediately from the Fourier definition:
$$
\widehat{p_t}(\xi)=\exp\Bigl(-t\sum_{i=1}^d c_i\bigl[(\lambda_i^2+\xi_i^2)^{s_i}-\lambda_i^{2s_i}\bigr]\Bigr)
=\prod_{i=1}^d e^{-t c_i[(\lambda_i^2+\xi_i^2)^{s_i}-\lambda_i^{2s_i}]},
\tag{2.26}
$$
and each factor is the Fourier transform (in the single variable $x_i$) of $p^{(i)}_{\lambda_i,t c_i}$; Fourier inversion gives (0.14). Each one-dimensional factor is smooth, positive and a probability density by (A1), and by (1.2) with $d=1$ it satisfies
$$
p^{(i)}_{\lambda_i,t c_i}(y)=C_{1,s_i}(\lambda_i,t c_i)\,
e^{-\lambda_i|y|}|y|^{-1-s_i}\bigl(1+o(1)\bigr),
\qquad |y|\to\infty .
\tag{2.27}
$$
Consequently there exists $A_i<\infty$ such that
$$
0<p^{(i)}_{\lambda_i,t c_i}(y)\le A_i\,e^{-\lambda_i|y|}(1+|y|)^{-1-s_i},
\qquad y\in\mathbb R,
\tag{2.28}
$$
because the factor is continuous and bounded near $0$ and (2.27) controls $|y|\ge1$. When $|x_i|\to\infty$ for every $i$, multiplying (2.27) over $i$ gives (0.17).

Put $\lambda:=\lambda_{\min}$ and $I:=I_{\min}$. For the radial exponential moment,
$$
M(b)=\int_{\mathbb R^d}\exp\Bigl(b|x|-\sum_{i=1}^d\lambda_i|x_i|\Bigr)
\prod_{i=1}^d\Bigl[e^{\lambda_i|x_i|}p^{(i)}_{\lambda_i,t c_i}(x_i)\Bigr]\,dx .
\tag{2.29}
$$
By (2.28), the last product is bounded by $\prod_i A_i(1+|x_i|)^{-1-s_i}$, which is locally integrable (each $s_i<1$) and controls the region where coordinates are bounded; at infinity it is integrable along any axis because $s_i>0$. The exponential factor is governed by the linear-programming inequality
$$
\sum_{i=1}^d\lambda_i|x_i|\ge \lambda\sum_{i=1}^d|x_i|\ge \lambda|x|.
\tag{2.30}
$$
If $b<\lambda$, then (2.30) gives
$b|x|-\sum_i\lambda_i|x_i|\le -( \lambda-b)\sum_i|x_i|$, and (2.29)–(2.30) together with (2.28) show $M(b)<\infty$ (polynomial factors are integrable against an exponential). If $b>\lambda$, choose $i_0\in I$ and put $x_i=0$ for $i\ne i_0$, $x_{i_0}=r\to\infty$; then by (2.27),
$$
e^{b|x|}p_t(x)\big|_{x=r e_{i_0}}
\asymp e^{(b-\lambda)r}r^{-1-s_{i_0}}\to\infty,
\tag{2.31}
$$
so $M(b)=\infty$.

It remains to treat $b=\lambda$. Let $J:=\{1,\dots,d\}\setminus I$. For $j\in J$ one has $\lambda_j-\lambda>0$; set $\delta_0:=\min_{j\in J}(\lambda_j-\lambda)>0$ (if $J\neq\varnothing$). At $b=\lambda$, using (2.28),
$$
e^{\lambda|x|}p_t(x)
\le \Bigl(\prod_{i=1}^dA_i\Bigr)
e^{\lambda|x|-\lambda\sum_{i\in I}|x_i|-\sum_{j\in J}\lambda_j|x_j|}
\prod_{i=1}^d(1+|x_i|)^{-1-s_i}.
\tag{2.32}
$$
Since $|x|\le\sum_{i=1}^d|x_i|=\sum_{i\in I}|x_i|+\sum_{j\in J}|x_j|$,
$$
\lambda|x|-\lambda\sum_{i\in I}|x_i|-\sum_{j\in J}\lambda_j|x_j|
\le-\sum_{j\in J}(\lambda_j-\lambda)|x_j|
\le-\delta_0\sum_{j\in J}|x_j|\le0 .
\tag{2.33}
$$
Therefore
$$
e^{\lambda|x|}p_t(x)
\le \Bigl(\prod_{i=1}^dA_i\Bigr)
\Bigl(\prod_{j\in J}e^{-\delta_0|x_j|}\Bigr)
\prod_{i=1}^d(1+|x_i|)^{-1-s_i},
\tag{2.34}
$$
which factorizes over the coordinates. For every $i$,
$$
\int_{\mathbb R}(1+|t|)^{-1-s_i}\,dt=\frac{2}{s_i}<\infty
\quad\text{because }s_i>0,
\tag{2.35}
$$
and for $j\in J$, $\int_{\mathbb R}e^{-\delta_0|t|}(1+|t|)^{-1-s_j}\,dt<\infty$. Hence $M(\lambda)<\infty$ for every choice of $s_1,\dots,s_d\in(0,1)$. This proves (0.16). $\square$

---

## 3. Sharpness, endpoints and consistency

1. **Sharp threshold in $b$.** The value $b_*=\lambda/\sqrt{q_{\max}}$ is exactly the support-function radius of the ellipsoid in (2.11): $\max_{\omega}h(\omega)=\sqrt{q_{\max}}$. For $b>b_*$, (2.15) shows divergence; for $b<b_*$, (2.14) shows convergence. No strict inequality can be improved.

2. **The endpoint depends on the multiplicity, not only on $d$.** In the isotropic case $Q=qI_d$, one has $m=d$ and (2.20) is $s>(d-1)/2$, recovering the archived radial criterion (1.6) after scaling. Anisotropy can lower the threshold: if the largest eigenvalue of $Q$ is simple ($m=1$), the endpoint integral is finite for every $s\in(0,1)$; if its multiplicity is $m=2$, it is finite exactly for $s>1/2$; if $m=3$, exactly for $s>1$. For instance, in $d=3$:
   * $Q=\operatorname{diag}(1,2,4)$: $q_{\max}=4$, $m=1$, $b_*=2\lambda$ and the endpoint is finite for all $s\in(0,1)$;
   * $Q=\operatorname{diag}(1,4,4)$: $q_{\max}=4$, $m=2$, $b_*=2\lambda$ and the endpoint is finite iff $s>1/2$;
   * $Q=4I_3$: $m=3$, $b_*=2\lambda$ and the endpoint is finite iff $s>1$ (never in $0<s<1$).

   The mechanism is transparent in (2.17): the angular Laplace integral contributes the factor $r^{-(d-m)/2}$ because a manifold of maximizing directions of dimension $m-1$ has codimension $d-m$ in $S^{d-1}$. For an isolated maximizing direction ($m=1$), this angular factor is strongest and makes the endpoint integrable for all $s>0$.

3. **Comparison of radial and linear moments.** The linear exponential-moment domain in (0.12) is closed and depends on $Q^{1/2}a$; the radial domain in (0.10) is determined by $\sqrt{q_{\max}}$ and is in general strictly smaller. For example, along the eigenvector of $q_{\max}$ the radial threshold $\lambda/\sqrt{q_{\max}}$ agrees with the linear threshold; along an eigenvector of $q_{\min}$ the linear threshold is $\lambda/\sqrt{q_{\min}}>\lambda/\sqrt{q_{\max}}$. This is another quantitative manifestation of anisotropy.

4. **Untempered case.** For $\lambda=0$ the polynomial-moment threshold $q<2s$ is unaffected by $Q\neq I$, because $|Q^{1/2}y|\asymp|y|$; only the tail constant acquires the factor $(\det Q)^{-1/2}$ and the directional factor $|Q^{-1/2}x|^{-d-2s}$, i.e.
   $$
   p_{0,Q,t}(x)=(\det Q)^{-1/2}C_{0,d,s}\,t\,|Q^{-1/2}x|^{-d-2s}\bigl(1+o(1)\bigr).
   \tag{3.1}
   $$

5. **Two anisotropic/multi-parameter families; no claim of full Rosiński generality.** A general tempered stable symbol in the Rosiński representation involves an arbitrary spectral measure and a direction-dependent tempering function on $S^{d-1}\times(0,\infty)$. Theorem 1 covers the exact quadratic-metric (elliptical) family (0.3) with arbitrary $q_1,\dots,q_d$, and Proposition 2 covers the product multi-parameter family with independent orders $s_i$ and tempering rates $\lambda_i$; both are genuinely anisotropic/multi-parameter, but neither covers non-elliptical general Rosiński spectral measures. No bounded-domain, spectral-interval, large-time, or nonlinear statement is made.

6. **Product family examples.** For $d=2$, $\lambda_1=1,\lambda_2=2$, $s_1,s_2\in(0,1)$: the radial threshold is $b_*=1$ and the endpoint $b=1$ is finite for all $s_1,s_2\in(0,1)$, even when $s_1\le(d-1)/2$ (for instance $s_1=s_2=0.1$), in contrast with the isotropic quadratic $Q=I_2$ where the endpoint fails for $s\le1/2$. This shows that the endpoint can depend quantitatively on the structure of the tempering (quadratic metric versus product coordinates), not just on $d$ and $s$.

---

## 4. Deterministic verification

`verify.py` is deterministic (fixed matrices, fixed quadrature orders, no random sampling) and writes `verify_output.txt`, ending with `ALL CHECKS PASSED`. Numerical checks are corroborative only.

The script checks:

1. **Symbolic identities.**
   - the Fourier change (2.1): $\lambda^2+\xi^{\mathsf T}Q\xi=\lambda^2+|Q^{1/2}\xi|^2$ for diagonal $Q$;
   - the eigenvalue formula (2.8) and the quadratic expansion (2.9);
   - the radial exponent identity (2.19), the endpoint criterion (2.20), and its isotropic reduction $s>(d-1)/2$;
   - the linear endpoint exponent $-1-s$ in (2.25).
2. **Angular Laplace localization (Lemma 2.1).**
   For deterministic sphere quadratures (Gauss–Legendre in $\cos\theta$, equispaced in azimuth) and several $Q$ in $d=2,3$ with multiplicities $m=1,2,d$, it computes
   $I(r)=\int_{S^{d-1}}e^{-\lambda r(h_{\max}-h(\omega))}\,d\sigma$ at increasing $r$ and verifies the log-log decay slope $-(d-m)/2$ against the predicted value, including the constant cases $m=d$.
3. **Threshold and endpoint arithmetic.**
   It evaluates $b_*=\lambda/\sqrt{q_{\max}}$ and the endpoint classification $s\gtrless(m-1)/2$ for the explicit matrices $Q=\operatorname{diag}(1,2,4)$, $\operatorname{diag}(1,4,4)$, $4I_3$ in $d=3$, for several $(\lambda,s)$, and checks the isotropic reduction against the archived criterion (1.6). It also verifies the exact radial integrand exponent $(m-3)/2-s$ and the log case $s=(m-1)/2$ symbolically.
4. **Kernel transformation and moment equality (model radial density).**
   For a deterministic positive radial density $p(y)=e^{-\lambda|y|}(1+|y|)^{-\beta}$ in $d=2$ and $Q=\operatorname{diag}(1,3)$, it checks numerically, by fixed polar quadrature, the identity
   $\int e^{b|x|}p_Q(x)\,dx=\int e^{b|Q^{1/2}y|}p(y)\,dy$
   and the angular factor $r^{-(d-m)/2}$ at the endpoint; and it checks the linear endpoint integral using $e^{\rho r\omega_1}$.
5. **Archived limit consistency.**
   For $Q=qI_d$ with $q\in\{0.5,1,2\}$ and several $d,s,\lambda$, it verifies $b_*=\lambda/\sqrt q$ and that the endpoint criterion equals the archived $s>(d-1)/2$; it checks the numerical value of $C_{d,s}(\lambda,t)$ in (1.3) and the transformation factor $(\det Q)^{-1/2}$.
6. **Product multi-parameter family (Proposition 2).**
   It verifies the multiplier factorization (2.26) on a fixed grid to $<2\times10^{-15}$, the threshold $b_*=\min_i\lambda_i$ on several parameter lists, the beta-integral identity $\int_0^1(1-t)^{s-1}dt=1/s$ (equivalently $\int_{\mathbb R}(1+|t|)^{-1-s}dt=2/s$ in (2.35)) for $s\in\{0.05,0.2,0.5,0.95\}$ underlying the product endpoint bound (2.34)–(2.35), and the contrast between the isotropic $d=2$, $s=0.1$ endpoint failure and the product-family endpoint finiteness for all $s_i>0$.

---

## 5. Scope, limitations, what is not claimed

* **Proved:** Theorem 1(A)–(E): the exact isotropic-to-anisotropic change of variables, sharp directional tail (0.8), exact radial exponential-moment threshold and endpoint criterion (0.10), polynomial-moment threshold (0.11), and linear exponential-moment criterion (0.12), for all $d\ge1$, $0<s<1$, $\lambda\ge0$, $t>0$, and all real symmetric positive definite $Q$; and Proposition 2: the product multi-parameter family (0.13)–(0.17) with independent orders $s_i$ and rates $\lambda_i$, whose radial threshold is $\lambda_{\min}$ and whose endpoint is finite for every $s_i\in(0,1)$.
* **Not proved / not claimed:** the analogue for a general tempered stable symbol with arbitrary Rosiński spectral measure (direction-dependent tempering and non-elliptical spectral measure); sharp two-sided bounds or asymptotic series beyond the leading $(1+o(1))$ tail; time-dependent asymptotics as $t\to0$ or $t\to\infty$; bounded-domain or spectral-interval problems; nonlinear equations; optimality of constants beyond the exact threshold; literature priority.
* **Archived inputs:** Part VI Theorem 2.3 (positivity/smoothness), Theorem 4.2 (tail (1.2)–(1.3)), Theorem 4.3 (tail (1.4)), Theorem 5.2 (moment threshold (1.5)), Theorem 5.3 (radial criterion (1.6)). These are quoted, not re-proved.
