# Positivity-preservation threshold for the fractional discrete Laplacian on $\mathbb Z^d$ ($d\ge 2$)

**Member `m2`, swarm `smy5elw3c`, direction `d8`.**

**Status.** Complete proof of Theorems 1–3 and Corollaries 1–2 below.
The deterministic verification script `verify.py` (SymPy exact algebra plus
high-precision `mpmath` and deterministic FFT checks, no randomness) ends in
`ALL CHECKS PASSED`; its saved output is `verify_output.txt`. Archived inputs,
classical tools and the new material are separated in §5 and in `sources.md`.
No literature-priority claim is made.

---

## 1. Setting and archived starting point

Let $d\ge 2$ and let
\[
   \mathbb T^d:=[-\pi,\pi)^d,\qquad \frac{d\theta}{(2\pi)^d}
\]
be the $d$-dimensional torus with normalized Haar measure. Put
\[
   q_d(\theta):=2d-\sum_{j=1}^d\bigl(e^{i\theta_j}+e^{-i\theta_j}\bigr)
   =2d-2\sum_{j=1}^d\cos\theta_j
   =4\sum_{j=1}^d\sin^2\!\frac{\theta_j}{2}\ge 0 .
   \tag{1.1}
\]
Thus $q_d$ is continuous, real-analytic, and vanishes exactly at
$\theta=0\pmod{2\pi\mathbb Z^d}$. For $s>0$ define the positive real power
\[
   m_s(\theta):=q_d(\theta)^s,\qquad \theta\in\mathbb T^d,
\]
and let $L_s$ be the bounded self-adjoint Fourier multiplier on
$\ell^2(\mathbb Z^d)$:
\[
   \widehat{L_s f}(\theta)=m_s(\theta)\,\widehat f(\theta).
   \tag{1.2}
\]
Equivalently, $L_s=(L_1)^s$ by the spectral theorem, where $L_1$ is the
nearest-neighbour graph Laplacian on $\mathbb Z^d$,
\[
   (L_1 f)(x)=\sum_{j=1}^d\bigl(2f(x)-f(x+e_j)-f(x-e_j)\bigr),
   \qquad x\in\mathbb Z^d,
   \tag{1.3}
\]
whose symbol is $q_d$. Since $0\le q_d\le 4d$, one has
$0\le L_s\le (4d)^s$ and $\|L_s\|_{\ell^2\to\ell^2}=(4d)^s$.

Write
\[
   k_s(z):=\frac1{(2\pi)^d}\int_{\mathbb T^d} m_s(\theta)e^{-iz\cdot\theta}\,d\theta,
   \qquad z\in\mathbb Z^d,
   \tag{1.4}
\]
so that $k_s(-z)=k_s(z)\in\mathbb R$ and, when $k_s\in\ell^1(\mathbb Z^d)$,
\[
   (L_s f)(x)=\sum_{z\in\mathbb Z^d}k_s(z)\,f(x-z).
   \tag{1.5}
\]
The $\ell^1$ summability is proved in Lemma 1 below.

For $1\le p\le\infty$ we say that the semigroup $e^{-tL_s}$ ($t\ge0$) is
**positivity preserving** on $\ell^p(\mathbb Z^d)$ if
\[
   f\ge 0\ \text{coordinatewise}\quad\Longrightarrow\quad
   e^{-tL_s}f\ge 0\ \text{coordinatewise}\qquad(t\ge 0).
   \tag{1.6}
\]

### Archived input and the open point addressed

The one-dimensional version of $L_s$ is defined and completely analysed in
`results/fractional_operator_spectral_theory_findings.tex`, Part VI
(Theorem 1, Theorem 2 and Theorem 3). In particular, Theorem 3 there proves
that for $d=1$ the semigroup $e^{-tL_s}$ is positivity preserving on
$\ell^p(\mathbb Z)$ for every $1\le p\le\infty$ if and only if $0<s\le1$.
The open-point section of the same Part VI, §6 item 4, states explicitly:

> **Higher-dimensional lattices.** The positivity threshold $s\le1$ is proved
> here on $\mathbb Z^1$. On $\mathbb Z^d$ the analogous
> Lévy–Khintchine sign check needs a separate analysis of the Fourier
> coefficients of $(2d-\sum_j(e^{i\theta_j}+e^{-i\theta_j}))^s$; no claim is
> made here.

The present report settles exactly this open point for every $d\ge2$: the
threshold remains $0<s\le1$, and it is strict at every $s>1$.

A later archived report containing a useful sufficient-direction input is
`results/fractional_interacting_qft_findings/swarm_smy4920nh_m8/report.md`,
Proposition 3. For $0<r<1$ and all $d\ge1$ it proves the jump-kernel
representation
\[
   L_r f(x)=\sum_{y\in\mathbb Z^d}H_r(x-y)\bigl(f(x)-f(y)\bigr),
   \qquad H_r(z)>0\ (z\ne0),
   \tag{1.7}
\]
with $H_r(z)\le C_{d,r}|z|^{-d-2r}$ for $|z|\ge1$. In terms of (1.5) this
says $k_r(z)=-H_r(z)<0$ for every $z\ne0$. We quote (1.7) in the sufficiency
part and do not claim it as new; the necessity analysis for $s>1$ and the
resulting exact threshold on $\mathbb Z^d$, $d\ge2$, are new here.

---

## 2. Main statements

### Theorem 1 (exact positive-semigroup threshold on $\mathbb Z^d$, $d\ge2$)

Let $d\ge2$ and let $1\le p\le\infty$. For every $s>0$, the semigroup
$e^{-tL_s}$ is positivity preserving on $\ell^p(\mathbb Z^d)$ if and only if
\[
   \boxed{\;0<s\le 1.\;}
   \tag{2.1}
\]
In that range $e^{-tL_s}$ is a positive contraction semigroup on every
$\ell^p(\mathbb Z^d)$, $1\le p\le\infty$. For every $s>1$ there exists
$z\in\mathbb Z^d\setminus\{0\}$ with $k_s(z)>0$, and for every such $z$ and
all sufficiently small $t>0$,
\[
   \bigl(e^{-tL_s}\delta_0\bigr)(z)<0.
   \tag{2.2}
\]
Thus the discrete maximum principle fails for every $s>1$.

The endpoint $s=1$ belongs to the positive range; the endpoint $s=0$ is not
part of the definition $s>0$ (if $m_0\equiv1$ is adjoined, $L_0=I$ has the
trivial positive semigroup $e^{-t}I$). The endpoint behaviour as $t\downarrow0$
is made precise in Corollary 2.

### Theorem 2 (kernel characterization)

Let $d\ge1$ and $s>0$. Then $k_s\in\ell^1(\mathbb Z^d)$,
\[
   k_s(0)>0,\qquad \sum_{z\in\mathbb Z^d}k_s(z)=0.
   \tag{2.3}
\]
The following are equivalent:

1. $e^{-tL_s}$ is positivity preserving on $\ell^2(\mathbb Z^d)$;
2. $e^{-tL_s}$ is positivity preserving on $\ell^p(\mathbb Z^d)$ for some
   $1\le p\le\infty$;
3. $k_s(z)\le0$ for every $z\in\mathbb Z^d\setminus\{0\}$;
4. there exist $c>0$ and a probability measure $\mu$ on
   $\mathbb Z^d\setminus\{0\}$ such that
   \[
      L_s=c\left(I-P_\mu\right),\qquad
      (P_\mu f)(x)=\sum_{z\in\mathbb Z^d}\mu(z)f(x-z),
      \qquad c=k_s(0).
      \tag{2.4}
   \]

When these conditions hold, $\mu(z)=-k_s(z)/c$ for $z\ne0$ (and $\mu(0)=0$),
$\mu$ is symmetric, and
\[
   m_s(\theta)=c\Bigl(1-\widehat\mu(\theta)\Bigr),\qquad
   \widehat\mu(\theta):=\sum_{z\in\mathbb Z^d}\mu(z)e^{iz\cdot\theta}.
   \tag{2.5}
\]

### Theorem 3 (small-tangent obstruction)

Let $d\ge1$, let $m:\mathbb T^d\to\mathbb R$ be continuous and even, and
suppose that $m$ is the Fourier series of a sequence $k\in\ell^1(\mathbb Z^d)$
with $k(z)\le0$ for all $z\ne0$. Suppose in addition that for some coordinate
direction, say $e_1$,
\[
   m(t e_1)>0\quad(0<t<\varepsilon)
   \qquad\text{and}\qquad
   \lim_{t\downarrow0}\frac{m(t e_1)}{t^2}=0.
   \tag{2.6}
\]
Then $m\equiv0$. In particular, such an $m$ cannot be the symbol of a
non-trivial convolution Markov generator.

### Corollary 1 (explicit small-time bound)

Fix $s>1$ and $d\ge2$, and choose $z\ne0$ with $k_s(z)>0$ (Theorem 1). Put
$K_s:=\|k_s\|_{\ell^1(\mathbb Z^d)}<\infty$. Then for every $t>0$ satisfying
\[
   0<t<\min\left\{\frac1{K_s},\ \frac{2k_s(z)}{e\,K_s^{\,2}}\right\}
   \tag{2.7}
\]
one has
\[
   \bigl(e^{-tL_s}\delta_0\bigr)(z)\le -t\,k_s(z)+\frac e2\,t^2K_s^{\,2}<0.
   \tag{2.8}
\]

### Corollary 2 (endpoint test along the coordinate axis and the case $s=2$)

For every $d\ge1$ and $0<t<\pi$,
\[
   m_s(t e_1)=(2-2\cos t)^s,
   \qquad
   \frac{m_s(t e_1)}{t^2}
   =t^{2s-2}\left(\frac{\sin(t/2)}{t/2}\right)^{2s}.
   \tag{2.9}
\]
Consequently
\[
   \lim_{t\downarrow0}\frac{m_s(t e_1)}{t^2}=
   \begin{cases}
     0,&s>1,\\
     1,&s=1,\\
     +\infty,&0<s<1.
   \end{cases}
   \tag{2.10}
\]
Moreover, at the integer-order point $s=2$ one has, for every $d\ge1$,
\[
   k_2(2e_1)=1>0,
   \qquad\text{and for }d\ge2\quad k_2(e_1+e_2)=2>0.
   \tag{2.11}
\]
Thus $s=2$ already has an explicit positive off-diagonal Fourier coefficient
in every dimension.

---

## 3. Proofs

### 3.1 Lemma 1 ($\ell^1$ summability and elementary kernel properties)

For every $d\ge1$ and every $s>0$, $k_s\in\ell^1(\mathbb Z^d)$, satisfies
(2.3), and $k_s$ is real and even.

**Proof.** Since $q_d$ is continuous on the compact torus, $m_s=q_d^s$ is
continuous and bounded; hence (1.4) defines a bounded sequence tending to $0$.
$k_s(-z)=k_s(z)$ because $m_s$ is even; $k_s(z)\in\mathbb R$ because $m_s$ is
even and real. Also
\[
   k_s(0)=\frac1{(2\pi)^d}\int_{\mathbb T^d}q_d(\theta)^s\,d\theta>0
\]
because $q_d^s\ge0$ is continuous and not identically zero.

It remains to prove $\ell^1$-summability and the sum formula. We split
$s=m+r$ with $m=\lfloor s\rfloor\in\mathbb Z_{\ge0}$ and $0\le r<1$.

*If $r=0$* (so $s=m\ge1$), $q_d(\theta)^m$ is a finite Laurent polynomial in
$e^{\pm i\theta_j}$. Its Fourier coefficients therefore have finite support;
so $k_m\in\ell^1$ and $\sum_z k_m(z)=m_m(0)=q_d(0)^m=0$.

*If $0<r<1$*, use the archived jump-kernel representation (1.7) (or the
standard subordination/heat-kernel calculation recalled below). It gives, for
$z\ne0$,
\[
   k_r(z)=-H_r(z)<0,\qquad
   H_r(z)=\frac{r}{\Gamma(1-r)}\int_0^\infty p_t(z)\,t^{-1-r}\,dt,
   \tag{3.1}
\]
where $p_t(z)=(e^{-tL_1}\delta_0)(z)\ge0$ is the continuous-time
nearest-neighbour random-walk heat kernel on $\mathbb Z^d$. The standard
heat-kernel bound
\[
   p_t(z)\le C_d\,t^{-d/2}e^{-c_d|z|^2/t}\qquad(t>0,\ z\in\mathbb Z^d)
   \tag{3.2}
\]
(with constants $C_d,c_d>0$) yields, after splitting the integral in (3.1) at
$t=1$, for $|z|\ge1$:
\[
   \int_0^1 t^{-d/2-1-r}e^{-c_d|z|^2/t}\,dt\le C'_{d,r}|z|^{-d-2r},
   \qquad
   \int_1^\infty t^{-d/2-1-r}\,dt<\infty .
\]
Hence $0\le H_r(z)\le C_{d,r}|z|^{-d-2r}$ for $|z|\ge1$, which is summable
over $\mathbb Z^d$ because $d+2r>d$; the finitely many $|z|<1$ terms cause no
problem. Since $k_r(z)=-H_r(z)$ for $z\ne0$ and $k_r(0)$ is finite, this
already gives $k_r\in\ell^1(\mathbb Z^d)$. Evaluating the absolutely
convergent Fourier series of $m_r$ at $\theta=0$ gives
$\sum_z k_r(z)=m_r(0)=q_d(0)^r=0$, hence
$k_r(0)=\sum_{z\ne0}H_r(z)$ as well.

Now $L_s=L_1^s=L_1^m L_1^r$ by the spectral theorem. The kernel of $L_1^m$
is finitely supported and belongs to $\ell^1$, and the kernel of $L_1^r$ is
$k_r\in\ell^1$. Hence the kernel $k_s$ of the composition is the convolution
of two $\ell^1$ kernels, so $k_s\in\ell^1(\mathbb Z^d)$ and
\[
   \sum_{z\in\mathbb Z^d}k_s(z)
   =\left(\sum_{z\in\mathbb Z^d}k_{1}^{*m}(z)\right)
     \left(\sum_{z\in\mathbb Z^d}k_r(z)\right)
   =q_d(0)^m\cdot0=0.
\]
(For $r=0$ this is the previous paragraph.) This proves the lemma. $\square$

**Remark 3.1.** The bound $H_r(z)\le C|z|^{-d-2r}$ is exactly the one stated
in Proposition 3(2) of the archived source
`fractional_interacting_qft_findings/swarm_smy4920nh_m8/report.md`; the short
heat-kernel derivation above is included only to make the present proof
self-contained and uses only classical heat-kernel estimates.

### 3.2 Proof of Theorem 2 (kernel characterization)

Assume $k_s\in\ell^1$ and (2.3), which was proved in Lemma 1. Denote by
$p_t(z):=(e^{-tL_s}\delta_0)(z)$ the convolution kernel of $e^{-tL_s}$ on
$\ell^1$ (so $e^{-tL_s}f=p_t*f$). Because $L_s$ is convolution by
$k_s\in\ell^1$, the series
\[
   e^{-tL_s}=\sum_{n=0}^{\infty}\frac{(-t)^n}{n!}L_s^n
\]
converges in the $\ell^1$-convolution algebra, and
\[
   p_t=\delta_0-t\,k_s+R_t,\qquad
   \|R_t\|_{\ell^1}\le \frac{t^2}{2}\|k_s\|_{\ell^1}^2
                          e^{t\|k_s\|_{\ell^1}}=\frac{t^2}{2}K_s^2e^{tK_s}.
   \tag{3.3}
\]
In particular, for every $z\in\mathbb Z^d$,
\[
   p_t(z)=\begin{cases}
     1-t\,k_s(0)+O(t^2),&z=0,\\
     -t\,k_s(z)+O(t^2),&z\ne0.
   \end{cases}
   \tag{3.4}
\]

**(1)$\Rightarrow$(3).** Suppose $e^{-tL_s}$ is positivity preserving on
$\ell^2(\mathbb Z^d)$. Since $\delta_0\ge0$, we have
$p_t(z)=(e^{-tL_s}\delta_0)(z)\ge0$ for every $z$ and $t>0$. For $z\ne0$,
(3.4) gives $0\le -t\,k_s(z)+O(t^2)$; dividing by $t>0$ and letting
$t\downarrow0$ yields $k_s(z)\le0$.

**(3)$\Rightarrow$(4).** Suppose $k_s(z)\le0$ for $z\ne0$. Put
$c:=k_s(0)>0$, and define
\[
   \mu(0):=0,\qquad \mu(z):=-\frac{k_s(z)}{c}\quad(z\ne0).
\]
By (2.3), $\mu(z)\ge0$ and
\[
   \sum_{z\in\mathbb Z^d}\mu(z)
   =-\frac1c\sum_{z\ne0}k_s(z)
   =\frac{k_s(0)}c=1,
\]
so $\mu$ is a probability measure supported on
$\mathbb Z^d\setminus\{0\}$. Symmetry $k_s(-z)=k_s(z)$ gives
$\mu(-z)=\mu(z)$. Moreover, for every $\theta\in\mathbb T^d$ (absolute
convergence),
\[
   \sum_{z\in\mathbb Z^d}k_s(z)e^{iz\cdot\theta}
   =k_s(0)-\sum_{z\ne0}c\,\mu(z)e^{iz\cdot\theta}
   =c\bigl(1-\widehat\mu(\theta)\bigr),
\]
which is (2.5). Thus $L_s=c(I-P_\mu)$.

**(4)$\Rightarrow$(1), (2).** If $L_s=c(I-P_\mu)$ with $\mu$ a probability
measure and $c>0$, then $P_\mu$ is a convolution by a probability measure, so
$P_\mu$ is positivity preserving and a contraction on every
$\ell^p(\mathbb Z^d)$, $1\le p\le\infty$ (Minkowski's integral inequality).
Since $L_s$ and $P_\mu$ commute,
\[
   e^{-tL_s}=e^{-ct}\sum_{n=0}^{\infty}\frac{(ct)^n}{n!}P_\mu^{\,n}.
   \tag{3.5}
\]
Each $P_\mu^{\,n}$ is convolution by the probability measure $\mu^{*n}$;
hence every term in (3.5) is positivity preserving with $\ell^p$-norm at
most one, and the series converges in operator norm on $\ell^p$. Therefore
$e^{-tL_s}$ is positivity preserving and contractive on every
$\ell^p(\mathbb Z^d)$. This proves (4)$\Rightarrow$(1) and (4)$\Rightarrow$(2).

It remains to note that the same small-time argument gives
(2)$\Rightarrow$(3): if positivity preservation holds on some
$\ell^p(\mathbb Z^d)$, test it on $\delta_0\in\ell^p(\mathbb Z^d)$. The
semigroup on $\ell^p$ is convolution by the same $\ell^1$ kernel $p_t$
(independent of $p$), so (3.4) applies pointwise and yields
$k_s(z)\le0$ for all $z\ne0$. Combining
(1)$\Rightarrow$(3), (2)$\Rightarrow$(3),
(3)$\Rightarrow$(4)$\Rightarrow$(1),(2) proves that all four conditions are
equivalent. $\square$

### 3.3 Proof of Theorem 3 (small-tangent obstruction)

Assume $k(z)\le0$ for all $z\ne0$ and $k\in\ell^1(\mathbb Z^d)$. The
hypothesis $\lim_{t\downarrow0}m(t e_1)/t^2=0$ and continuity of $m$ give
$m(0)=0$, hence, by absolute convergence of the Fourier series at $0$,
\[
   \sum_{z\in\mathbb Z^d}k(z)=m(0)=0.
\]
If $k\equiv0$ then $m\equiv0$ by uniqueness of Fourier coefficients and we
are done. Suppose $k\not\equiv0$. Then
$c:=k(0)=-\sum_{z\ne0}k(z)>0$. Define $\mu(0)=0$ and
$\mu(z)=-k(z)/c$ for $z\ne0$. Exactly as in the proof of Theorem 2, $\mu$ is
a symmetric probability measure on $\mathbb Z^d\setminus\{0\}$ and
\[
   m(\theta)=c\bigl(1-\widehat\mu(\theta)\bigr).
\]
Because $\mu$ is symmetric,
\[
   \frac{m(t e_1)}{t^2}
   =c\sum_{z\in\mathbb Z^d}\mu(z)\frac{1-\cos(t z_1)}{t^2}.
   \tag{3.6}
\]
Every summand on the right is nonnegative, and for each fixed
$z\in\mathbb Z^d$,
\[
   \lim_{t\downarrow0}\frac{1-\cos(t z_1)}{t^2}=\frac{z_1^2}{2}.
\]
By Fatou's lemma applied to the discrete probability measure $\mu$,
\[
   0=\lim_{t\downarrow0}\frac{m(t e_1)}{t^2}
   =\liminf_{t\downarrow0}\frac{m(t e_1)}{t^2}
   \ge \frac c2\sum_{z\in\mathbb Z^d}\mu(z)z_1^2\ge0 .
\]
Hence $\sum_z\mu(z)z_1^2=0$. Since $z_1^2\ge0$ and $\mu$ is a nonnegative
measure, $\mu$ is supported on the hyperplane
$\{z\in\mathbb Z^d:z_1=0\}$. In particular
$\widehat\mu(t e_1)=\sum_{z_1=0}\mu(z)=1$ for every $t$, so
$m(t e_1)=c(1-1)=0$ for every $t>0$, contradicting
$m(t e_1)>0$ for $0<t<\varepsilon$. Thus $k\equiv0$ and $m\equiv0$. $\square$

### 3.4 Proof of Corollary 1

From (3.3), for $z\ne0$,
\[
   p_t(z)=-t\,k_s(z)+r_t(z),\qquad
   |r_t(z)|\le \|R_t\|_{\ell^\infty}\le\|R_t\|_{\ell^1}
   \le \frac{t^2}{2}K_s^2e^{tK_s}.
\]
If $0<t\le1/K_s$, then $e^{tK_s}\le e$, so
\[
   p_t(z)\le -t\,k_s(z)+\frac e2\,t^2K_s^2.
\]
Under (2.7) the right-hand side is strictly negative, proving (2.8). $\square$

### 3.5 Proof of Theorem 1

**Sufficiency for $0<s\le1$.** If $0<s<1$, the archived representation (1.7)
gives $k_s(z)=-H_s(z)\le0$ for every $z\ne0$. If $s=1$, direct expansion of
$q_d(\theta)=2d-\sum_{j=1}^d(e^{i\theta_j}+e^{-i\theta_j})$ gives
\[
   k_1(0)=2d,\qquad k_1(\pm e_j)=-1\quad(1\le j\le d),\qquad
   k_1(z)=0\text{ otherwise};
\]
in particular $k_1(z)\le0$ for $z\ne0$. Thus for every $0<s\le1$ condition
(3) of Theorem 2 holds, and Theorem 2 gives positivity preservation and
contractivity on every $\ell^p(\mathbb Z^d)$, $1\le p\le\infty$.

**Necessity for $s>1$.** By Corollary 2, $m_s(t e_1)=(2-2\cos t)^s>0$ for
$0<t<\pi$ and $\lim_{t\downarrow0}m_s(t e_1)/t^2=0$. Lemma 1 gives
$k_s\in\ell^1(\mathbb Z^d)$ and $k_s(-z)=k_s(z)$; $m_s$ is continuous, even
and not identically zero. If $e^{-tL_s}$ were positivity preserving, then
Theorem 2 would give $k_s(z)\le0$ for all $z\ne0$, contradicting Theorem 3
(applied to $m=m_s$, $k=k_s$). Hence positivity preservation fails for every
$s>1$. The same contradiction shows that not all off-diagonal coefficients
can be nonpositive; therefore there exists $z\ne0$ with $k_s(z)>0$, and
Corollary 1 gives (2.2). This proves Theorem 1. $\square$

**Remark 3.2 (consistency with the archived $d=1$ theorem).** The proof of
necessity just given also works verbatim for $d=1$ and yields failure for
every $s>1$, in agreement with Theorem 3 of
`results/fractional_operator_spectral_theory_findings.tex`, Part VI. We make
no claim of newness for the one-dimensional statement; the new content is the
$d\ge2$ threshold and the uniform obstruction argument.

### 3.6 Proof of Corollary 2

For $\theta=t e_1$ all coordinates except the first vanish, so
\[
   q_d(t e_1)=2d-2\cos t-2(d-1)=2-2\cos t
\]
and $m_s(t e_1)=(2-2\cos t)^s$. Since
$2-2\cos t=4\sin^2(t/2)=t^2\bigl(\sin(t/2)/(t/2)\bigr)^2$, formula (2.9)
follows. The limit as $t\downarrow0$ is immediate because
$\sin(t/2)/(t/2)\to1$ and $t^{2s-2}$ tends to $0$, $1$, or $+\infty$
according as $s>1$, $s=1$, or $0<s<1$.

For $s=2$,
\[
   q_d(\theta)^2
   =\Bigl[2d-\sum_{j=1}^d\bigl(e^{i\theta_j}+e^{-i\theta_j}\bigr)\Bigr]^2 .
\]
The coefficient of $e^{-2i\theta_1}$ is obtained only by choosing
$(-e^{-i\theta_1})$ from both factors, hence equals $1$; by (1.4) and
evenness this coefficient is $k_2(2e_1)=1$. For $d\ge2$, the coefficient of
$e^{-i\theta_1-i\theta_2}$ is obtained by choosing $-e^{-i\theta_1}$ and
$-e^{-i\theta_2}$ in either order, hence equals $2$; this gives
$k_2(e_1+e_2)=2$. $\square$

---

## 4. Sharpness, endpoint discussion, and explicit failure

1. **Sharpness at $s=1$.** Formula (2.10) shows a real trichotomy. For
   $0<s<1$ the ratio $m_s(t e_1)/t^2$ diverges, so the Fatou/variance lower
   bound in Theorem 3 is infinite and there is no contradiction with
   $k_s\le0$ off the origin. At $s=1$, $L_1$ is the standard graph Laplacian
   and the associated probability measure is
   $\mu(\pm e_j)=1/(2d)$; indeed
   \[
      k_1(0)=2d,\qquad
      \frac{m_1(t e_1)}{t^2}=\frac{2-2\cos t}{t^2}\to1
      =\frac{2d}{2}\cdot\frac{2}{2d},
   \]
   matching the Fatou inequality with equality. For $s>1$ the ratio tends
   to $0$, which is incompatible with any nonzero variance and hence with a
   convolution Markov generator.

2. **Failure for every $s>1$, all $d\ge2$.** The proof is uniform in $s$ and
   $d$: no sign computation of individual noninteger Fourier coefficients is
   required. It produces some $z\ne0$ with $k_s(z)>0$, and Corollary 1 gives
   an explicit small-time interval on which the heat kernel is negative at
   $z$.

3. **Explicit integer-order witness.** At $s=2$ the positive coefficient is
   explicit: $k_2(2e_1)=1$ in every dimension $d\ge1$ (and
   $k_2(e_1+e_2)=2$ for $d\ge2$). Hence for $s=2$ the failure is visible
   directly from the polynomial symbol, independently of the general proof.

4. **Dependence on $d$.** The threshold $0<s\le1$ is independent of the
   dimension $d\ge2$. The symbol $m_s$ has the same axis restriction
   $(2-2\cos t)^s$ for every $d$, which drives the necessity proof; the
   sufficiency input (1.7) is valid in every $d$.

---

## 5. Scope, limitations, separation of archived/classical/new material

### Scope and what is not claimed

- **Object.** The theorem concerns the bounded convolution fractional powers
  $L_s=L_1^s$ of the nearest-neighbour graph Laplacian on the full lattice
  $\mathbb Z^d$, $d\ge2$, for real $s>0$, and positivity preservation
  (sub-Markov/maximum principle) of the semigroup $e^{-tL_s}$ on
  $\ell^p(\mathbb Z^d)$.
- **Not treated.** Finite tori (periodic boundary conditions), Dirichlet or
  half-line compressions, variable-coefficient or weighted lattices,
  non-nearest-neighbour Laplacians, the continuum Laplacian, complex orders,
  or interacting measures. No reflection-positivity, Krein-space, QFT, or
  physical ghost interpretation is claimed. No claim is made about the
  precise location or number of positive coefficients for noninteger $s>1$;
  only existence and the small-time negativity bound are proved.
- **Verification versus proof.** The FFT and quadrature checks in `verify.py`
  are deterministic corroboration of the identities and sign instabilities;
  the analytic proofs above are the proof.

### Archived material (quoted, not re-proved)

- The definition of $L_s$ on $\mathbb Z^1$, the exact kernel (2.1)–(2.4) of
  Part VI Theorem 1, the sign/norm results of Part VI Theorem 2, and the
  one-dimensional positivity-preservation threshold of Part VI Theorem 3 are
  taken from `results/fractional_operator_spectral_theory_findings.tex`.
- The open point being settled is Part VI §6 item 4 of the same file
  (quoted in §1 above).
- The jump-kernel representation (1.7), positivity $H_r>0$ for $0<r<1$ and
  the bound $H_r(z)\le C|z|^{-d-2r}$ are Proposition 3 of
  `results/fractional_interacting_qft_findings/swarm_smy4920nh_m8/report.md`.
  Thus the sufficiency direction for $0<s<1$ on $\mathbb Z^d$ is already an
  immediate consequence of that archived proposition together with the
  Markov-semigroup argument; we record it for completeness and do not claim
  it as new.

### Classical tools

Fourier series on $\mathbb T^d$; the spectral theorem for bounded
self-adjoint convolution operators; the continuous-time nearest-neighbour
random-walk heat kernel and its standard Gaussian upper bound (3.2); the
subordination identity behind (3.1); Minkowski's integral inequality for
convolution on $\ell^p$; Fatou's lemma. None of these is claimed as new.

### New content of this report

1. The exact necessity statement for every $s>1$ and every $d\ge2$:
   positivity preservation fails; equivalently, at least one off-diagonal
   Fourier coefficient $k_s(z)$ is positive (Theorem 1 and the contradiction
   in §3.5).
2. The kernel characterization of positivity preservation (Theorem 2),
   including equivalence with $L_s=c(I-P_\mu)$ and with the sign condition
   $k_s\le0$ off the origin.
3. The small-tangent obstruction lemma (Theorem 3) and the explicit
   small-time negative-kernel bound (Corollary 1).
4. The endpoint trichotomy (2.10) and the explicit integer-order witnesses
   $k_2(2e_1)=1$, $k_2(e_1+e_2)=2$ (Corollary 2).

---

## 6. Verification summary

`verify.py` runs deterministic symbolic, high-precision and FFT checks:

1. exact symbolic verification of the symbol identities (1.1) for $d=2,3$,
   of the axis restriction $q_d(t e_1)=2-2\cos t$, and of the factorisation
   (2.9);
2. exact polynomial/Fourier coefficient checks for $s=1$ and $s=2$ in
   $d=2,3$, including $k_1(0)=2d$, $k_1(\pm e_j)=-1$, $k_2(2e_1)=1$,
   $k_2(e_1+e_2)=2$;
3. high-precision (`mpmath`, 50 digits) comparison of the one-dimensional
   Fourier integral with the archived Gamma formula at sample fractional
   orders, confirming conventions;
4. deterministic FFT convergence checks showing $k_s(2e_1)>0$ for
   $d=2,3$ and a list of $s>1$, and small-time kernel negativity
   $p_t(e_1+e_2)<0$ at sample $t$;
5. FFT sign checks $k_s(z)\le0$ ($z\ne0$) for $d=2,3$ and $0<s<1$, plus the
   exact $s=1$ endpoint;
6. high-precision checks of the endpoint limit (2.10) for $s=1/2,1,3/2$,
   and of the probability identity $\sum_{z\ne0}(-k_s(z)/k_s(0))=1$ at
   $s=1/2$.

The saved output is `verify_output.txt` and ends in `ALL CHECKS PASSED`.
