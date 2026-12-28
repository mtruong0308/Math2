# Lorentzian spectral powers on the Einstein static cylinder: two-sided-spectrum obstruction, exact causal fractional kernel, and the compactness tail threshold

**Member:** m4 (swarm `smy55p1ko`)  
**Direction:** P1 / d6 — Lorentzian spectral powers of the full d'Alembertian  
**Status:** one narrow complete result (obstruction + exact construction + exact tail), with deterministic symbolic/numerical verification in `verify.py` and saved output `verification_output.txt`.

## Abstract

On the Einstein static universe $M=\mathbb{R}_t\times S^n_R$ ($n\ge2$) with metric $g=-dt^2+R^2\sigma_{S^n}$, we settle the Lorentzian spectral-power question for the full d'Alembertian $P:=-\Box_g=\partial_t^2+L_{S^n_R}$, where $L_{S^n_R}=-\Delta_{S^n_R}\ge0$. First, $P$ is self-adjoint with spectrum $\sigma(P)=\mathbb{R}$: zero is not a spectral gap. Every Borel function $f(P)$ of the self-adjoint operator is invariant under time reflection, so any retarded (or advanced) function $f(P)$ is supported at equal times and hence is a polynomial in $P$; consequently no fractional power $P^\alpha$, $\alpha>0$, $\alpha\notin\mathbb{N}$, can be obtained from real or complex spectral functional calculus and be causal. The two natural real homogeneous spectral branches $f_\pm(\lambda)=|\lambda|^\alpha$ and $\operatorname{sgn}(\lambda)|\lambda|^\alpha$ have explicit even, nonlocal, acausal tails proportional to $\operatorname{Pf}|t|^{-1-2\alpha}$.

Second, we define the canonical causal branch by Laplace–spectral calculus: $K_\alpha=P_{\mathrm{ret}}^{-\alpha}$ has mode kernel given explicitly by Bessel functions,
$$g_{\lambda,\alpha}(t)=\Theta(t)\frac{\sqrt{\pi}}{\Gamma(\alpha)}
 \left(\frac{t}{2\sqrt\lambda}\right)^{\alpha-1/2}
 J_{\alpha-1/2}(\sqrt\lambda\,t)\quad(\lambda>0),\qquad
g_{0,\alpha}(t)=\Theta(t)\frac{t^{2\alpha-1}}{\Gamma(2\alpha)} .$$
It is future-supported, forms an exact convolution semigroup, recovers $P^{-m}$ at integers, and defines a retarded positive power $P^\nu_{\mathrm{ret}}=P^mK_{m-\nu}$. Its zero-spatial-mode (volume-average) response is exact:
$$\overline{K_\alpha f}(t)=\frac{1}{\Gamma(2\alpha)}
 \int_{-\infty}^{t}(t-s)^{2\alpha-1}\overline{f}(s)\,ds .$$
Thus the homogeneous tail is proportional to $t^{2\alpha-1}$ for every $t>0$: it grows without bound for $\alpha>\tfrac12$, is constant at $\alpha=\tfrac12$, and decays for $\alpha<\tfrac12$. This sharp threshold $\alpha=\tfrac12$ replaces the flat $3+1$ Riesz growth threshold $\alpha=2$ (archived result) because compact spatial slices have lowest eigenvalue $\lambda_0=0$. Sharp Huygens support in the homogeneous sector fails for every $\alpha>0$, including the ordinary wave order $\alpha=1$, where the tail is $t/\operatorname{Vol}(S^n_R)$.

---

## 1. Setting, spectrum, and conventions

Let $n\ge2$, $R>0$, and let
$$M=\mathbb{R}_t\times S^n_R,\qquad
g=-dt^2+R^2\sigma_{S^n},\qquad
g_{\mu\nu}dx^\mu dx^\nu=-dt^2+R^2 d\Omega_n^2 .$$
This is the Einstein static universe (with spatial curvature radius $R$), a globally hyperbolic spacetime with compact Cauchy slices $S^n_R$.

Use the analyst's sign convention for the spatial Laplacian, $\Delta_{S^n_R}=g^{ij}\nabla_i\nabla_j\le0$, and put
$$L:=L_{S^n_R}:=-\Delta_{S^n_R}\ge0,\qquad
P:=-\Box_g=\partial_t^2+L .$$
Thus in flat space $P$ reduces to $\partial_t^2-\Delta_{\mathbb{R}^n}$, the convention of the archived flat-spacetime Riesz report. The spatial eigenvalues and their multiplicities are classical:
$$L Y_{\ell\mathbf m}=\lambda_\ell Y_{\ell\mathbf m},\qquad
\lambda_\ell=\frac{\ell(\ell+n-1)}{R^2},\qquad
d_\ell^{(n)}=\frac{(2\ell+n-1)(\ell+n-2)!}{\ell!\,(n-1)!},
\qquad \ell=0,1,2,\dots . \tag{1.1}$$
In particular $\lambda_0=0$ with $d_0=1$, and $\lambda_\ell>0$ for $\ell\ge1$. On $S^3_R$, with $m=\ell+1$, one has $\lambda_m=(m^2-1)/R^2$ and $d_m=m^2$; on $S^2_R$, $\lambda_\ell=\ell(\ell+1)/R^2$ and $d_\ell=2\ell+1$. For $n=1$ ($S^1_R$), the same analysis applies with $\lambda_\ell=(\ell/R)^2$ for $\ell\ge0$, $d_0=1$ and $d_\ell=2$ for $\ell\ge1$. Let
$$V_n(R):=\operatorname{Vol}(S^n_R)=\frac{2\pi^{(n+1)/2}R^n}{\Gamma((n+1)/2)},
\qquad Z_\ell(x,y):=\sum_{\mathbf m=1}^{d_\ell^{(n)}}Y_{\ell\mathbf m}(x)\overline{Y_{\ell\mathbf m}(y)}, \tag{1.2}$$
where $\{Y_{\ell\mathbf m}\}$ is an orthonormal basis of $L^2(S^n_R)$. Then $Z_0=1/V_n(R)$ and $\int_{S^n_R}Z_\ell(x,y)\,d\mathrm{vol}(x)=\delta_{\ell0}$.

All constants below are explicit and depend only on $n,R,\alpha$.

---

## 2. Theorem 1: two-sided spectrum and the spectral-power obstruction

### 2.1 Spectral structure of the full Lorentzian d'Alembertian

**Lemma 1 (self-adjoint realization and spectrum).** The operator $P=\partial_t^2+L$ on $C_c^\infty(M)$ has a unique self-adjoint realization on $L^2(M,d\mathrm{vol}_g)$ (still denoted $P$), given by the direct integral of $L-\omega^2$ under Fourier transformation in $t$. Its spectrum is the whole real line:
$$\sigma(P)=\mathbb{R}. \tag{2.1}$$
There is no spectral gap at zero, and no Lorentzian heat trace exists: for every $\beta>0$ the operator $e^{-\beta P}$ is not trace class.

*Proof.* Let $\mathcal F_t$ be the unitary Fourier transform in $t$, with frequency $\omega\in\mathbb R$. Under $\mathcal F_t\otimes 1$,
$$L^2(M)\cong\int_{\mathbb R}^{\oplus}L^2(S^n_R)\,\frac{d\omega}{2\pi},\qquad
P\longmapsto \omega\longmapsto (L-\omega^2). \tag{2.2}$$
For each $\omega$, $L-\omega^2$ is self-adjoint on $H^2(S^n_R)$ with compact resolvent and eigenvalues $\lambda_\ell-\omega^2$. The direct integral is therefore self-adjoint. Its spectrum is the closure of the union of the spectra of the fibers:
$$\sigma(P)=\overline{\bigcup_{\ell\ge0,\ \omega\in\mathbb R}\{\lambda_\ell-\omega^2\}}
=\overline{\bigcup_{\ell\ge0}(-\infty,\lambda_\ell]}=\mathbb R, \tag{2.3}$$
because $\lambda_\ell\to\infty$. (Alternatively, $\lambda_0=0$ already gives $(-\infty,0]$, and any $r>0$ is attained by choosing $\ell$ with $\lambda_\ell>r$ and $\omega=\sqrt{\lambda_\ell-r}$.) The essential self-adjointness on $C_c^\infty$ follows from the standard product spectral theorem for the commuting essentially self-adjoint operators $\partial_t^2$ and $L$; $C_c^\infty(M)$ is a core. Finally, even on the zero spatial mode the fiber operator is multiplication by $-\omega^2$, and
$$\int_{\mathbb R}e^{-\beta(-\omega^2)}\,d\omega=\int_{\mathbb R}e^{\beta\omega^2}\,d\omega=+\infty \tag{2.4}$$
for every $\beta>0$; hence $e^{-\beta P}$ is not trace class. $\square$

**Remark 2.1.** This is already the first sharp difference from the spatial operator of Part I: $L_{S^n_R}\ge0$ has a spectral gap except for the zero mode and admits $e^{-tL^\alpha}$ for $t>0$, while $P=-\Box_g$ has spectrum $\mathbb R$ and no Lorentzian heat semigroup. Thus the Bochner heat-kernel definition (1.6) of Part I has no direct Lorentzian analogue here.

### 2.2 No causal spectral fractional power

**Theorem 1 (causal spectral-functional-calculus obstruction).** Let $f:\mathbb R\to\mathbb C$ be a Borel function such that $f(P)$ has a distribution kernel (in particular, every polynomial-growth branch considered below qualifies).

1. **Time-reflection parity.** The distribution kernel of $f(P)$ is time-translation invariant and even:
   $$K_f(t,s;x,y)=K_f(t-s;x,y)=K_f(s-t;x,y). \tag{2.5}$$
2. **Causal rigidity.** If $f(P)$ is retarded (kernel supported in $t\ge s$) or advanced (supported in $t\le s$), then its kernel is supported on $t=s$. In that case $f$ agrees almost everywhere with a polynomial $Q$ on $\sigma(P)=\mathbb R$, and
   $$f(P)=Q(P) \tag{2.6}$$
   is a local differential operator of finite order.
3. **Fractional obstruction.** For every $\alpha>0$, $\alpha\notin\mathbb N$, there is **no** Borel function $f$ such that (a) $f$ realizes the positive fractional power on the positive spectral half-line,
   $$f(\lambda)=\lambda^\alpha\quad\text{for }\lambda>0, \tag{2.7}$$
   and (b) $f(P)$ is retarded or advanced. Equivalently, no fractional power of $P$ in the spectral-functional-calculus sense can be causal.

*Proof.* The Lorentzian operator $P$ commutes with time translations $T_a$ and time reflection $J:(t,x)\mapsto(-t,x)$; because $P$ is real, $J$ commutes with $P$, hence with every spectral projection and with $f(P)$. Time-translation invariance gives $K_f(t,s;x,y)=K_f(t-s;x,y)$, and $J$-invariance gives
$$K_f(t-s;x,y)=K_f(-(t-s);x,y), \tag{2.8}$$
which is (2.5). If the kernel is supported in $\{t-s\ge0\}$ (respectively $\le0$), evenness forces its support to lie in $\{t-s=0\}$.

Now fix a spatial harmonic index $\ell$ with $\lambda_\ell>0$ (e.g. $\ell=1$) and restrict $f(P)$ to functions of the form $u(t)Y_{\ell\mathbf m}(x)$. This subspace is invariant: $P$ acts as the scalar convolution operator $\partial_t^2+\lambda_\ell$. Its distribution kernel in time is supported at $\tau=0$, hence is a finite linear combination of $\delta^{(k)}(\tau)$. Therefore its Fourier multiplier is a polynomial in $\omega$:
$$f(\lambda_\ell-\omega^2)=Q_\ell(\omega)\qquad\text{a.e. }\omega\in\mathbb R. \tag{2.9}$$
Since the left side is even in $\omega$, the odd part of $Q_\ell$ vanishes, so $Q_\ell(\omega)=\widetilde Q_\ell(\lambda_\ell-\omega^2)$ for a polynomial $\widetilde Q_\ell$; hence $f(s)=\widetilde Q_\ell(s)$ for a.e. $s\le\lambda_\ell$. Varying $\ell$ (whose $\lambda_\ell\uparrow\infty$) covers $\mathbb R$ and the polynomials agree on their overlaps, so $f$ agrees a.e. with one polynomial $Q$ on $\mathbb R$, giving (2.6). If (2.7) holds in addition, then for $|\omega|<\sqrt{\lambda_\ell}$ the argument $\lambda_\ell-\omega^2$ is positive, so
$$Q_\ell(\omega)=(\lambda_\ell-\omega^2)^\alpha\qquad\text{a.e. on }(-\sqrt{\lambda_\ell},\sqrt{\lambda_\ell}). \tag{2.10}$$
A polynomial cannot coincide a.e. on an open interval with a noninteger power of a positive quadratic: the right side is not analytic at the endpoints $\omega=\pm\sqrt{\lambda_\ell}$ (or directly, it has infinitely many nonzero derivatives at $\omega=0$ unless $\alpha\in\mathbb N$). Contradiction. The same argument for a local differential operator (kernel supported on the diagonal) yields polynomiality; conversely, a polynomial $Q(P)$ is local. $\square$

**Remark 2.2 (integer orders).** At $\alpha=m\in\mathbb N$, $f(\lambda)=\lambda^m$ gives the local operator $P^m$ of total differential order $2m$ in the spacetime variables, $(\partial_t^2+L)^m$, with principal symbol $(-\omega^2+|\xi|^2)^m$. Only $m=1$ gives the second-order normally hyperbolic wave operator; $m\ge2$ is not a second-order hyperbolic evolution equation.

### 2.3 Explicit acausal real branches

Because $\sigma(P)=\mathbb R$, the scalar function $\lambda^\alpha$ on $\lambda>0$ has two natural real homogeneous extensions of degree $\alpha$ to all of $\mathbb R$:
$$f_+(\lambda)=|\lambda|^\alpha,\qquad
f_-(\lambda)=\operatorname{sgn}(\lambda)\,|\lambda|^\alpha . \tag{2.11}$$
Both are even in the temporal frequency on the zero spatial mode, because there $\lambda=-\omega^2$ and
$$f_+(-\omega^2)=|\omega|^{2\alpha},\qquad
f_-(-\omega^2)=-|\omega|^{2\alpha}\quad(\omega\ne0). \tag{2.12}$$

**Proposition 2.3 (exact real-branch tails).** Let $K_{2\alpha}^{\mathrm{sym}}(t)$ be the distribution inverse Fourier transform of $|\omega|^{2\alpha}$, with the convention $\hat u(\omega)=\int e^{-i\omega t}u(t)\,dt$. For every $\alpha>0$, $\alpha\notin\mathbb N$,
$$K_{2\alpha}^{\mathrm{sym}}(t)
=-\frac{\Gamma(1+2\alpha)\sin(\pi\alpha)}{\pi}\,
\operatorname{Pf}|t|^{-1-2\alpha}, \tag{2.13}$$
where $\operatorname{Pf}|t|^{-1-2\alpha}$ is the even homogeneous distribution obtained by analytic continuation (equivalently, by Hadamard finite part). It is even and nonzero for $t\ne0$. Consequently $f_\pm(P)$ has, already on the zero spatial mode, a two-sided time tail: $f_+(P)$ has kernel $K_{2\alpha}^{\mathrm{sym}}/V_n(R)$ on constants, and $f_-(P)$ has its negative. In particular neither branch is supported in $t\ge0$ or $t\le0$.

*Proof.* Recall the standard Riesz Fourier identity in one dimension:
$$\mathcal F\big(|t|^{-\lambda}\big)(\omega)
=2\,\Gamma(1-\lambda)\sin\!\left(\frac{\pi\lambda}{2}\right)|\omega|^{\lambda-1},
\qquad 0<\lambda<1, \tag{2.14}$$
valid for all $\lambda$ by analytic continuation. Put $\lambda=1+2\alpha$. Then
$$\mathcal F\big(|t|^{-1-2\alpha}\big)(\omega)
=2\,\Gamma(-2\alpha)\cos(\pi\alpha)\,|\omega|^{2\alpha}. \tag{2.15}$$
Using $\Gamma(-2\alpha)=-\pi/[\sin(2\pi\alpha)\Gamma(1+2\alpha)]$ (reflection formula), the reciprocal coefficient equals
$$\frac{1}{2\Gamma(-2\alpha)\cos(\pi\alpha)}
=-\frac{\Gamma(1+2\alpha)\sin(\pi\alpha)}{\pi}, \tag{2.16}$$
which proves (2.13). On the zero spatial mode, $P$ acts as $\partial_t^2$ with Fourier symbol $-\omega^2$; the constant spatial projection has kernel $1/V_n(R)$. Hence the tails of $f_\pm(P)$ on constants are exactly $\pm K_{2\alpha}^{\mathrm{sym}}(t)/V_n(R)$, even and nonzero on both sides of $t=0$, proving acausality. $\square$

**Remark 2.4.** At integer $\alpha=m$, $\sin(\pi m)=0$ and the formula reduces (by analytic continuation) to derivatives of $\delta(t)$, consistent with $|\omega|^{2m}$ being a polynomial. At $\alpha=\tfrac12$ the coefficient is $-1/\pi$ and the tail is $-\pi^{-1}\operatorname{Pf}|t|^{-2}\ne0$.

---

## 3. Theorem 2: canonical causal fractional calculus on the cylinder

The obstruction above shows that the spectral theorem alone cannot produce a retarded fractional d'Alembertian. There is nevertheless a canonical causal branch obtained from the Laplace transform in time and the spatial spectrum. It is the curved-cylinder analogue of the flat Riesz family of the archived relativistic report.

### 3.1 Definition and exact mode kernel

Let $\mathcal L$ denote the one-sided Laplace transform, $\mathcal L f(s)=\int_0^\infty e^{-st}f(t)\,dt$ for $\Re s>0$. For $\alpha>0$ and each spatial eigenvalue $\lambda\ge0$, define the scalar causal kernel
$$g_{\lambda,\alpha}(t):=\mathcal L^{-1}\!\left[(s^2+\lambda)^{-\alpha}\right](t), \tag{3.1}$$
where $(s^2+\lambda)^{-\alpha}$ is the principal branch, positive for real $s>0$. Explicitly, for $\lambda>0$ and $t>0$,
$$g_{\lambda,\alpha}(t)
=\frac{\sqrt{\pi}}{\Gamma(\alpha)}
 \left(\frac{t}{2\sqrt{\lambda}}\right)^{\alpha-1/2}
 J_{\alpha-1/2}(\sqrt{\lambda}\,t), \tag{3.2}$$
and for $\lambda=0$,
$$g_{0,\alpha}(t)=\frac{t^{2\alpha-1}}{\Gamma(2\alpha)} . \tag{3.3}$$
All $g_{\lambda,\alpha}$ are zero for $t<0$, and $g_{\lambda,\alpha}\ge0$ near $t=0$ (positive for $t>0$).

**Definition 3.1 (causal fractional inverse and positive power).** For $\alpha>0$ define $K_\alpha=P_{\mathrm{ret}}^{-\alpha}$ by the mode sum
$$K_\alpha(t,x;y):=\Theta(t)\sum_{\ell=0}^{\infty}
 g_{\lambda_\ell,\alpha}(t)\,Z_\ell(x,y),\qquad t\in\mathbb R, \tag{3.4}$$
understood as a distribution on $M\times M$ (see Lemma 3.3 below), with $\lambda_\ell$ as in (1.1). For $\nu>0$, choose any integer $m>\nu$ (or $m=\nu$ if $\nu\in\mathbb N$) and define the causal positive fractional power
$$P_{\mathrm{ret}}^{\nu}:=P^m K_{m-\nu},\qquad
P_{\mathrm{ret}}^{-\nu}=K_\nu . \tag{3.5}$$
The definition is independent of $m$ by the semigroup below.

### 3.2 Properties

**Proposition 3.2 (Laplace and semigroup identities).** For every $\alpha>0$ and every $\lambda\ge0$,
$$\int_0^\infty e^{-st}g_{\lambda,\alpha}(t)\,dt=(s^2+\lambda)^{-\alpha},
\qquad \Re s>0. \tag{3.6}$$
Consequently, as causal distributions:
$$g_{\lambda,\alpha}*g_{\lambda,\beta}=g_{\lambda,\alpha+\beta}\quad(\alpha,\beta>0),\qquad
(\partial_t^2+\lambda)g_{\lambda,\alpha}=g_{\lambda,\alpha-1}\quad(\alpha>1), \tag{3.7}$$
and, globally on the cylinder,
$$K_\alpha*K_\beta=K_{\alpha+\beta},\qquad
P^mK_m=\delta_{M},\qquad
P^mK_\alpha=K_{\alpha-m}\quad(\alpha>m). \tag{3.8}$$
Here $\delta_M=\delta(t)\delta_{S^n_R}(x-y)$ and all convolutions are over the causal past. In particular, for noninteger $\alpha$, $P_{\mathrm{ret}}^\alpha K_\alpha=\delta_M$.

*Proof.* For $\lambda=0$, (3.6) is the gamma integral $\int_0^\infty e^{-st}t^{2\alpha-1}dt=\Gamma(2\alpha)s^{-2\alpha}$. For $\lambda>0$, put $a=\sqrt{\lambda}$ and use the classical Laplace-Bessel formula (DLMF 10.32.10)
$$\int_0^\infty e^{-st}t^{\nu}J_\nu(at)\,dt
=\frac{(2a)^\nu\Gamma(\nu+\tfrac12)}
{\sqrt{\pi}(s^2+a^2)^{\nu+1/2}},
\qquad \Re s>0,\ \nu>-\tfrac12. \tag{3.9}$$
With $\nu=\alpha-\tfrac12$, $\nu+\tfrac12=\alpha$, this gives (3.6). Multiplying Laplace transforms and using uniqueness of Laplace transforms of causal distributions gives the scalar convolution identities; taking the mode sum (using $Z_\ell$ orthogonal projections and $\sum_{\ell}\int Z_\ell(x,z)Z_\ell(z,y)d\mathrm{vol}(z)=Z_\ell(x,y)$) gives the global identities. $P^mK_m=\delta_M$ follows because the Laplace multiplier is $(s^2+\lambda_\ell)^m(s^2+\lambda_\ell)^{-m}=1$ for every mode. $\square$

**Lemma 3.3 (support and well-definedness).** Each $K_\alpha$ is a well-defined distribution on $M\times M$ for every $\alpha>0$, invariant under time translations and $SO(n+1)$ rotations of $S^n_R$, and supported in the causal future $\{t\ge0\}$ in the time variable. For sufficiently large $\alpha$ the smeared mode sum (3.4) converges to a continuous function for $t>0$; for general $\alpha>0$ it is a distributional limit.

*Proof.* For fixed $t>0$, the Bessel asymptotic formula
$$J_\nu(z)=\sqrt{\frac{2}{\pi z}}\cos\!\left(z-\frac{\nu\pi}{2}-\frac{\pi}{4}\right)+O(z^{-3/2})
\qquad(z\to\infty) \tag{3.10}$$
(for fixed $\nu$) gives, with $a=\sqrt{\lambda_\ell}\asymp \ell/R$,
$$g_{\lambda_\ell,\alpha}(t)=O(\ell^{-\alpha})\qquad(\ell\to\infty,\ t>0\text{ fixed}). \tag{3.11}$$
If $\varphi\in C^\infty(S^n_R\times S^n_R)$, the harmonic matrix elements
$\int\varphi(x,y)Z_\ell(x,y)\,d\mathrm{vol}(x)d\mathrm{vol}(y)$
decay faster than every power of $\ell$ (apply $L_x^N$ and integrate by parts, using $\lambda_\ell^{-N}$ and smoothness), so the series (3.4) converges for $t$ bounded away from $0$. Near $t=0$, split the sum at $\ell\lesssim 1/t$: for $\sqrt{\lambda_\ell}\,t<1$ the Bessel series gives
$$g_{\lambda_\ell,\alpha}(t)
=\frac{t^{2\alpha-1}}{\Gamma(2\alpha)}
 \left(1+O(\lambda_\ell t^2)\right), \tag{3.12}$$
which is the same leading term as $g_{0,\alpha}(t)$ and is locally integrable in $t$ because $2\alpha-1>-1$; the high-$\ell$ remainder is distributionally smooth because of the rapid decay of harmonic matrix elements of a smooth test function. Thus (3.4) defines a distribution. Translation and rotation invariance are manifest. Since each $g_{\lambda,\alpha}$ vanishes for $t<0$, the kernel is supported in $t\ge0$. $\square$

**Remark 3.4 (non-self-adjointness and branch).** On the zero spatial mode, (3.6) gives the boundary symbol $(s^2)^{-\alpha}$. With $s=\varepsilon-i\omega$ ($\varepsilon\downarrow0$), this is the boundary value of $(\lambda_\ell-(\omega+i0)^2)^{-\alpha}$, not the real function $|\omega^2-\lambda_\ell|^{-\alpha}$. For $\omega^2>\lambda_\ell$ the two sides of the branch give complex conjugate phases $e^{\pm i\pi\alpha}$, so $K_\alpha$ is real in time but not self-adjoint: its formal adjoint is the advanced kernel $K_\alpha^{\mathrm{adv}}$ supported in $t\le0$. This is exactly why it escapes Theorem 1: $K_\alpha$ is not $f(P)$ for any Borel function of the self-adjoint operator $P$.

**Proposition 3.5 (explicit positive branch on the zero mode).** Let $\nu>0$ and $0<\nu<1$, $\nu\ne\tfrac12$. On the spatially constant sector, the regular part of $P_{\mathrm{ret}}^\nu$ for $t>0$ is
$$d_{0,\nu}(t)=\frac{t^{-1-2\nu}}{\Gamma(-2\nu)}
\quad(t>0), \tag{3.13}$$
so it is one-sided (supported in $t>0$). At $\nu=\tfrac12$, $2\nu=1$ and $P_{\mathrm{ret}}^{1/2}$ on the zero mode is the local distribution $\delta'(t)$ (no regular tail). Compare with the even real spectral branch (2.13): the ratio of the retarded coefficient $1/\Gamma(-2\nu)$ to the symmetric coefficient $-\Gamma(1+2\nu)\sin(\pi\nu)/\pi$ is $2\cos(\pi\nu)$, vanishing precisely at $\nu=\tfrac12$.

*Proof.* $P_{\mathrm{ret}}^\nu=P K_{1-\nu}$ on the zero mode by (3.5). By (3.3), $g_{0,1-\nu}(t)=\Theta(t)t^{1-2\nu}/\Gamma(2-2\nu)$. Taking two derivatives for $t>0$ and using $\Gamma(2-2\nu)=(1-2\nu)(-2\nu)\Gamma(-2\nu)$ gives (3.13). At $\nu=\tfrac12$, $(s^2)^{1/2}=s$ (for $\Re s>0$), whose inverse Laplace transform is $\delta'$. $\square$

---

## 4. Theorem 3: exact homogeneous response and the compactness threshold

### 4.1 Exact volume-average formula

For a function $f\in C_c^\infty(M)$ define its spatial average and its zero-mode projection by
$$\overline{f}(t):=\frac{1}{V_n(R)}\int_{S^n_R}f(t,x)\,d\mathrm{vol}(x). \tag{4.1}$$
Because $Z_0=1/V_n(R)$ and $\int Z_\ell=0$ for $\ell\ge1$, the zero-mode part of (3.4) gives the following exact identity.

**Theorem 3 (homogeneous tail theorem).** For every $\alpha>0$ and every $f\in C_c^\infty(M)$,
$$\overline{K_\alpha f}(t)
=\frac{1}{\Gamma(2\alpha)}
  \int_{-\infty}^{t}(t-s)^{2\alpha-1}\overline{f}(s)\,ds . \tag{4.2}$$
In particular, for a point source $\delta_M$ at $(0,y_0)$ (with respect to $d\mathrm{vol}$), the volume average of the retarded response is, for every $t>0$,
$$\overline{K_\alpha\delta_M}(t)
=\frac{t^{2\alpha-1}}{V_n(R)\,\Gamma(2\alpha)}>0 . \tag{4.3}$$
Consequently:

1. **Sharp growth/decay threshold.** As $t\to+\infty$, the homogeneous tail (4.3)
   - grows without bound if $\alpha>\tfrac12$;
   - is constant if $\alpha=\tfrac12$ ($g_{0,1/2}(t)=1$);
   - decays like $t^{2\alpha-1}$ if $0<\alpha<\tfrac12$.
2. **Failure of sharp Huygens support in the homogeneous sector.** For every $\alpha>0$ the zero-mode response is nonzero for all $t>0$, not merely on the null boundary; at $\alpha=1$ it is exactly $t/V_n(R)$, the familiar linear-in-time constant mode of the wave equation on a compact slice.
3. **Flat-space comparison.** In flat $3+1$ dimensions the archived Riesz kernel has fixed-spatial-point tail exponent $2\alpha-4$ (growth threshold $\alpha=2$). On the compact Einstein cylinder the exponent is shifted to $2\alpha-1$ (threshold $\alpha=\tfrac12$): compactness replaces continuous spatial momentum by the discrete lowest spatial eigenvalue $\lambda_0=0$.

*Proof.* Projecting (3.4) onto constants in $x$ kills all $\ell\ge1$ terms since $\int_{S^n_R}Z_\ell(x,y)d\mathrm{vol}(x)=0$ for $\ell\ge1$, while the $\ell=0$ term is $g_{0,\alpha}(t)Z_0(x,y)=g_{0,\alpha}(t)/V_n(R)$. Thus
$$\overline{K_\alpha f}(t)
=\int_{-\infty}^{t}g_{0,\alpha}(t-s)\left(\frac{1}{V_n(R)}\int_{S^n_R}f(s,y)d\mathrm{vol}(y)\right)ds,
\tag{4.4}$$
which with (3.3) is (4.2). For a point source, $\overline{\delta_M}(s)=\delta(s)/V_n(R)$, giving (4.3). Since $\Gamma(2\alpha)>0$ for $\alpha>0$, the sign and $t$-dependence are immediate from $t^{2\alpha-1}$; $\alpha=\tfrac12$ gives $t^0/\Gamma(1)=1$. The flat comparison is the archived formula (5.7) of `relativistic_mechanics_findings.tex`; it is not reproved here. $\square$

### 4.2 What is proved and what is not claimed

We have not computed the full pointwise spatial kernel of $K_\alpha$ in closed form; (3.4) is an exact spectral representation, and (4.3) is its exact spatial average. We do not claim a full pointwise Huygens/positivity classification of $K_\alpha$ on $S^n_R\times\mathbb R$, nor a Hadamard parametrix on general globally hyperbolic manifolds. The result here is the concrete Einstein-cylinder model: the full-spectrum obstruction, the exact causal branch and its mode kernels, and the exact zero-mode tail threshold.

---

## 5. Scope and limitations

- **Model.** The construction uses the Einstein static universe $M=\mathbb R\times S^n_R$ with the minimally coupled d'Alembertian $P=-\Box_g=\partial_t^2+L_{S^n_R}$. It does not treat de Sitter space (whose spatial sections are not static and whose d'Alembertian spectrum is different), general FLRW, or nonconstant $R$.
- **Operator class.** Theorem 1 concerns the spectral functional calculus of the self-adjoint operator $P$. The causal branch $K_\alpha$ in Theorem 2 is not a function of $P$; it is defined by the Laplace-boundary branch. This distinction is the precise content of the obstruction.
- **No physical replacement claim.** The report is a mathematical classification on a fixed classical background. It does not propose a physical theory of fractional gravity, does not establish a covariant renormalized quantum operator on general manifolds, and makes no literature-priority claim.
- **No pointwise positivity claim.** Although $g_{0,\alpha}(t)>0$ on the time axis, we do not claim that the full spatial kernel is positive for all $\alpha$ or that a maximum principle holds.

---

## 6. Verification

`verify.py` uses SymPy for exact identities and mpmath (45 decimal digits) for deterministic quadrature. It checks:

1. the $S^2$ and $S^3$ spectra/multiplicities and the exact vanishing of the spatial average of the nonconstant $S^3$ zonal kernels (checks the mode projection used in (4.2));
2. the Laplace identity (3.6) at several $\alpha$ and $\lambda>0$, and the $\lambda=0$ gamma formula;
3. the special closed forms at $\alpha=\tfrac12,1,2$ and the universal short-time limit (3.12);
4. the convolution semigroup (3.7) numerically;
5. the positive-branch derivative identity (3.13) and the exact coefficient identity (2.16), including the retarded/symmetric ratio $2\cos(\pi\nu)$;
6. the homogeneous fractional integral (4.2), the threshold at $\alpha=\tfrac12$, and positivity of (4.3);
7. representative spectral values covering both signs of $\sigma(P)$ and the divergence of the zero-mode Lorentzian heat integral.

The saved output `verification_output.txt` ends with `ALL CHECKS PASSED`.

---

## Appendix: exact constants at a glance

For $M=\mathbb R\times S^n_R$:
$$P=-\Box_g=\partial_t^2+L_{S^n_R},\qquad
\sigma(P)=\mathbb R,\qquad
\lambda_\ell=\frac{\ell(\ell+n-1)}{R^2},\quad
d_\ell^{(n)}=\frac{(2\ell+n-1)(\ell+n-2)!}{\ell!\,(n-1)!}.$$
Retarded fractional inverse:
$$\mathcal L_t K_\alpha(s)=(s^2+L_{S^n_R})^{-\alpha},$$
$$g_{\lambda,\alpha}(t)=\Theta(t)\frac{\sqrt\pi}{\Gamma(\alpha)}
 \left(\frac{t}{2\sqrt\lambda}\right)^{\alpha-1/2}
 J_{\alpha-1/2}(\sqrt\lambda\,t)\quad(\lambda>0),\qquad
g_{0,\alpha}(t)=\Theta(t)\frac{t^{2\alpha-1}}{\Gamma(2\alpha)} .$$
Zero-mode response:
$$\overline{K_\alpha\delta_M}(t)=\frac{t^{2\alpha-1}}{V_n(R)\Gamma(2\alpha)},\qquad
\alpha=\frac12\ \text{critical},\qquad
V_3(R)=2\pi^2R^3 .$$
Real spectral branch (null):
$$\mathcal F^{-1}\big(|\omega|^{2\alpha}\big)(t)
=-\frac{\Gamma(1+2\alpha)\sin(\pi\alpha)}{\pi}\operatorname{Pf}|t|^{-1-2\alpha}
\quad(\alpha\notin\mathbb N).$$
