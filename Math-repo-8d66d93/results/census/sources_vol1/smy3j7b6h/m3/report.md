# Zero crossing, transient energy growth, and non-compact support for time-fractional diffusion-wave equations of order $1<\alpha<2$

**Author:** member `m3` of swarm `smy3j7b6h`  
**Scope and status.** This report is a self-contained development of rigorous results for the Caputo time-fractional diffusion-wave equation
\[
{}^C D_{0+}^{\alpha}u(t)+A u(t)=0,\qquad 1<\alpha<2,
\]
on bounded domains (Dirichlet spectral problem) and on $\mathbb R^d$ (Fourier multiplier problems). It contains exact spectral solutions, the exact contour representation and zero geometry of the Mittag--Leffler kernel, sharp time thresholds for loss of positivity of the first Dirichlet mode, an exact transient-energy-growth theorem, a dimension/order threshold for the singularity of the fundamental solution, an exact value of the one-dimensional fundamental solution at the source, and a Paley--Wiener proof of instantaneous loss of compact support. Selected numerical values are certified by interval arithmetic.

These are mathematical statements about the stated operators. They are not claims about physical admissibility, phenomenological replacements, or literature priority; classical inputs are separated from the results derived here in `references.md`.

---

## 1. Definitions, normalizations, spaces, and boundary conditions

### 1.1 Caputo derivative

Let $0<T<\infty$ and let $X$ be a complex Banach space. For $f\in AC^2([0,T];X)$ (i.e. $f'\in AC([0,T];X)$ and $f''\in L^1(0,T;X)$) and $\alpha\in(1,2)$ we define
\[
{}^C D_{0+}^{\alpha} f(t)
:=\frac{1}{\Gamma(2-\alpha)}\int_0^t (t-s)^{1-\alpha}f''(s)\,ds
= I_{0+}^{2-\alpha}f''(t),\qquad t\in(0,T),
\]
with $I_{0+}^{\beta}g(t)=\frac1{\Gamma(\beta)}\int_0^t(t-s)^{\beta-1}g(s)\,ds$. At $t=0$ the derivative is defined when the limit exists (in the applications below it does). For exponential-order functions the Laplace transform is
\[
\mathcal L\{{}^C D_{0+}^{\alpha}f\}(s)
=s^\alpha \widehat f(s)-s^{\alpha-1}f(0)-s^{\alpha-2}f'(0),\qquad \Re s>0.
\tag{1.1}
\]
Thus the initial data for the Caputo problem of order $\alpha\in(1,2)$ are the ordinary values $f(0)$ and $f'(0)$; no fractional integral initial value is prescribed. This is the convention used throughout. Boundary values in space are stated separately below.

### 1.2 Spatial operators and Fourier normalization

On $\mathbb R^d$ we use the Fourier transform
\[
\widehat f(\xi)=\int_{\mathbb R^d}e^{-ix\cdot\xi}f(x)\,dx,\qquad
f(x)=\frac{1}{(2\pi)^d}\int_{\mathbb R^d}e^{ix\cdot\xi}\widehat f(\xi)\,d\xi .
\tag{1.2}
\]
For $0<s\le 1$, the space-fractional Laplacian $(-\Delta)^s$ on $\mathbb R^d$ is the Fourier multiplier with symbol $|\xi|^{2s}$:
\[
\widehat{(-\Delta)^s f}(\xi)=|\xi|^{2s}\widehat f(\xi),
\qquad f\in H^{2s}(\mathbb R^d)\ \text{for the operator domain};
\tag{1.3}
\]
at $s=1$ this is the ordinary positive Laplacian $-\Delta=-\sum_{j=1}^d\partial_j^2$, with symbol $|\xi|^2=\sum_j\xi_j^2$. No fractional integral boundary data are attached on $\mathbb R^d$; solutions are taken in the distributional (or Sobolev) sense specified in each statement.

On $\Omega=(0,L)$ let $A_D$ be the Dirichlet Laplacian
\[
D(A_D)=H^2(0,L)\cap H_0^1(0,L),\qquad A_Du=-u'',\qquad u(0)=u(L)=0,
\tag{1.4}
\]
with the normalized eigenpairs
\[
\lambda_k=\left(\frac{k\pi}{L}\right)^2,\qquad
\phi_k(x)=\sqrt{\frac{2}{L}}\sin\frac{k\pi x}{L},\qquad k\ge1,
\]
so that $\{\phi_k\}$ is orthonormal in $H=L^2(0,L)$ and $\lambda_1=\pi^2/L^2$. More generally, for a bounded domain $\Omega$ with Dirichlet Laplacian having a positive first eigenfunction $\phi_1$, we write $\lambda_1>0$ and normalize $\|\phi_1\|_{L^2(\Omega)}=1$. The spectral fractional powers are defined by
\[
(-\Delta_\Omega)^s u=\sum_{k\ge1}\lambda_k^s\langle u,\phi_k\rangle_{L^2(\Omega)}\phi_k
\tag{1.5}
\]
on the natural spectral domain; the boundary condition is encoded in the Dirichlet eigenbasis. This report never identifies the spectral operator with the restricted integral fractional Laplacian; all bounded-domain statements below refer to the spectral Dirichlet operator (1.4)--(1.5).

### 1.3 Mittag--Leffler functions

For $\alpha>0$ and $\beta\in\mathbb C$,
\[
E_{\alpha,\beta}(z)=\sum_{k=0}^{\infty}\frac{z^k}{\Gamma(\alpha k+\beta)},\qquad z\in\mathbb C,
\tag{1.6}
\]
an entire function of order $1/\alpha$; we write $E_\alpha(z)=E_{\alpha,1}(z)$. Recall $E_2(-x)=\cos\sqrt x$ and $E_1(-x)=e^{-x}$ for $x\ge0$. In particular for $\alpha=2$,
\[
E_2(-x)=\cos\sqrt x,
\tag{1.7}
\]
and its first positive zero is $x=\pi^2/4$.

---

## 2. Exact spectral solutions and the initial-layer singularity

### Lemma 2.1 (scalar fractional oscillator)
Let $\alpha\in(1,2)$ and $\lambda>0$. Define for $t\ge0$
\[
C_\lambda(t)=E_\alpha(-\lambda t^\alpha),\qquad
S_\lambda(t)=t\,E_{\alpha,2}(-\lambda t^\alpha).
\tag{2.1}
\]
Then:

1. Both functions are smooth on $(0,\infty)$, continuous on $[0,\infty)$, and satisfy
   \[
   C_\lambda(0)=1,\quad C_\lambda'(0)=0,\qquad
   S_\lambda(0)=0,\quad S_\lambda'(0)=1.
   \tag{2.2}
   \]
2. They solve the scalar Caputo problems
   \[
   {}^C D_{0+}^{\alpha}C_\lambda=-\lambda C_\lambda,\qquad
   {}^C D_{0+}^{\alpha}S_\lambda=-\lambda S_\lambda
   \quad\text{on }(0,\infty).
   \tag{2.3}
   \]
3. Their Taylor series at $0$ are
   \[
   C_\lambda(t)=\sum_{k=0}^{\infty}\frac{(-\lambda)^k t^{\alpha k}}{\Gamma(\alpha k+1)},\qquad
   S_\lambda(t)=\sum_{k=0}^{\infty}\frac{(-\lambda)^k t^{\alpha k+1}}{\Gamma(\alpha k+2)}.
   \tag{2.4}
   \]
4. The derivative identities hold:
   \[
   C_\lambda'(t)=-\lambda t^{\alpha-1}E_{\alpha,\alpha}(-\lambda t^\alpha),\qquad
   S_\lambda(t)=\int_0^t C_\lambda(\tau)\,d\tau.
   \tag{2.5}
   \]
5. As $t\downarrow0$,
   \[
   C_\lambda(t)=1-\frac{\lambda}{\Gamma(\alpha+1)}t^\alpha
   +O(t^{2\alpha}),\qquad
   C_\lambda'(t)=-\frac{\lambda}{\Gamma(\alpha)}t^{\alpha-1}
   +O(t^{2\alpha-1}),
   \tag{2.6}
   \]
   \[
   C_\lambda''(t)=-\frac{\lambda(\alpha-1)}{\Gamma(\alpha)}t^{\alpha-2}
   +O(t^{2\alpha-2}),\qquad
   S_\lambda(t)=t-\frac{\lambda}{\Gamma(\alpha+2)}t^{\alpha+1}+O(t^{2\alpha+1}).
   \tag{2.7}
   \]

**Proof.** The series (2.4) are the Taylor expansions of (1.6) evaluated at $-\lambda t^\alpha$ and with $\beta=1,2$. They converge uniformly on compact subsets of $[0,\infty)$ and yield (2.2); differentiating termwise at $t>0$ gives the first identity in (2.5) and, for $S_\lambda$, the second identity follows from $\mathcal L[S_\lambda](s)=s^{-1}\mathcal L[C_\lambda](s)$, or directly from the series coefficient relation $\Gamma(\alpha k+2)=(\alpha k+1)\Gamma(\alpha k+1)$. The expansions (2.6)--(2.7) are immediate from the first two terms of (2.4). To verify (2.3), note that the Laplace transform of the series (2.4) is, for $\Re s$ large,
\[
\mathcal L[C_\lambda](s)=\sum_{k=0}^\infty(-\lambda)^k s^{-\alpha k-1}
=\frac{s^{\alpha-1}}{s^\alpha+\lambda},\qquad
\mathcal L[S_\lambda](s)=\frac{s^{\alpha-2}}{s^\alpha+\lambda}.
\]
Using (1.1) with $C_\lambda(0)=1,C_\lambda'(0)=0$ gives
\[
\mathcal L[{}^C D_{0+}^{\alpha}C_\lambda](s)
=s^\alpha\frac{s^{\alpha-1}}{s^\alpha+\lambda}-s^{\alpha-1}
=-\lambda\frac{s^{\alpha-1}}{s^\alpha+\lambda}
=-\lambda\mathcal L[C_\lambda](s),
\]
and similarly, using $S_\lambda(0)=0,S_\lambda'(0)=1$,
$\mathcal L[{}^C D_{0+}^{\alpha}S_\lambda](s)
=s^\alpha\frac{s^{\alpha-2}}{s^\alpha+\lambda}-s^{\alpha-2}
=-\lambda\mathcal L[S_\lambda](s)$.
The injectivity of the Laplace transform on exponentially bounded continuous functions gives (2.3). $\square$

### Theorem 2.2 (exact spectral solution)
Let $H$ be a complex Hilbert space and let $A$ be a nonnegative self-adjoint operator with compact resolvent and orthonormal eigenbasis $\{\phi_k\}_{k\ge1}$, $A\phi_k=\lambda_k\phi_k$, $0\le\lambda_k\to\infty$. Fix $\alpha\in(1,2)$ and $T>0$. For finite spectral data $u_0=\sum_{k=1}^N c_k\phi_k$, $v_0=\sum_{k=1}^N d_k\phi_k$ with $c_k,d_k\in\mathbb C$, define
\[
u(t)=\sum_{k=1}^N\Big(c_k E_\alpha(-\lambda_k t^\alpha)
+d_k\,tE_{\alpha,2}(-\lambda_k t^\alpha)\Big)\phi_k,\qquad t\ge0.
\tag{2.8}
\]
Then $u$ is the unique classical solution of
\[
{}^C D_{0+}^{\alpha}u(t)+Au(t)=0,\quad t>0,\qquad u(0)=u_0,\quad u'(0)=v_0,
\tag{2.9}
\]
among functions $u\in C^1([0,T];D(A))\cap C([0,T];D(A^2))$ with ${}^C D_{0+}^{\alpha}u\in C([0,T];H)$ (the finite-sum solution is smooth for $t>0$).

For general $u_0,v_0\in H$, the same series with the spectral coefficients $c_k=\langle u_0,\phi_k\rangle$, $d_k=\langle v_0,\phi_k\rangle$ is the inverse Laplace transform of
\[
\widehat u(s)=\sum_{k\ge1}\left(\frac{s^{\alpha-1}}{s^\alpha+\lambda_k}c_k
+\frac{s^{\alpha-2}}{s^\alpha+\lambda_k}d_k\right)\phi_k,
\tag{2.10}
\]
and converges in $C([0,T];H)$ for all $u_0,v_0\in H$; this defines the unique mild solution (spectral functional calculus). If $u_0\in D(A)$ and $Au$ is locally integrable, it is equivalent to the Volterra equation
\[
u(t)=u_0+t v_0-\frac{1}{\Gamma(\alpha)}\int_0^t(t-s)^{\alpha-1}Au(s)\,ds.
\tag{2.11}
\]

**Proof.** For finite sums, (2.8) is a linear combination of the scalar solutions of Lemma 2.1 applied to each $\lambda_k$, hence solves (2.9) with the stated initial values. For uniqueness, let $w$ be the difference of two solutions, so $w$ has zero initial data and solves ${}^C D_{0+}^{\alpha}w+Aw=0$. On a scalar component $y(t)=w_k(t)=\langle w(t),\phi_k\rangle$ we have ${}^C D_{0+}^{\alpha}y=-\lambda_k y$, $y(0)=y'(0)=0$. Applying $I_{0+}^{\alpha}$ and using $I_{0+}^{\alpha}{}^C D_{0+}^{\alpha}y=I_{0+}^{2}y''=y(t)-y(0)-ty'(0)$ gives the weakly singular Volterra equation
\[
y(t)=-\frac{\lambda_k}{\Gamma(\alpha)}\int_0^t (t-s)^{\alpha-1}y(s)\,ds .
\]
Iterating the estimate $|y(t)|\le C\int_0^t(t-s)^{\alpha-1}|y(s)|\,ds$ yields $|y(t)|\le C^n t^{\alpha n}|y|_\infty/\Gamma(\alpha n+1)\to0$ for every $t\le T$, hence $y\equiv0$. Thus $w_k=0$ for all $k$ and $w=0$. The general Hilbert-space statement follows by the standard spectral Laplace-transform construction; for the exact formulas used below we only need the finite-sum case. $\square$

### Corollary 2.3 (initial-layer exponent)
For every $\alpha\in(1,2)$, $\lambda>0$, the scalar solution $C_\lambda(t)$ of (2.3) with $C_\lambda(0)=1$, $C_\lambda'(0)=0$ satisfies
\[
C_\lambda'(t)\sim-\frac{\lambda}{\Gamma(\alpha)}t^{\alpha-1}\quad(t\downarrow0),\qquad
C_\lambda''(t)\sim-\frac{\lambda(\alpha-1)}{\Gamma(\alpha)}t^{\alpha-2}\quad(t\downarrow0).
\tag{2.12}
\]
Consequently $C_\lambda\in C^1([0,\infty))\setminus C^2([0,\delta])$ for every $\delta>0$; the second derivative blows up like $t^{\alpha-2}$. Equivalently, the spectral mode $u(t)=C_{\lambda_k}(t)\phi_k$ of (2.9) has an unavoidable initial layer of order $\alpha-2$ in the second time derivative whenever $u_0\ne0$.

---

## 3. Mittag--Leffler kernel: exact representation, zeros, and asymptotics

Throughout this section $1<\alpha<2$ and $f_\alpha(x):=E_\alpha(-x)$ for $x\ge0$.

### Lemma 3.1 (real integral representation)
For every $1<\alpha<2$ and $x>0$,
\[
\boxed{\;
E_\alpha(-x)=
\frac{2}{\alpha}e^{\,x^{1/\alpha}\cos(\pi/\alpha)}
\cos\!\left(x^{1/\alpha}\sin(\pi/\alpha)\right)
+\frac{x\sin(\pi\alpha)}{\pi}
\int_0^\infty
\frac{r^{\alpha-1}e^{-r}}
{r^{2\alpha}+2x r^\alpha\cos(\pi\alpha)+x^2}\,dr .
\;}
\tag{3.1}
\]
The integral converges absolutely. Since $\pi/\alpha\in(\pi/2,\pi)$, the first term decays exponentially as $x\to\infty$, while $\sin(\pi\alpha)<0$.

**Proof.** Start from the Laplace inversion formula for the scalar solution at $t=1$:
\[
E_\alpha(-x)=\frac{1}{2\pi i}\int_{c-i\infty}^{c+i\infty}
e^s\,\frac{s^{\alpha-1}}{s^\alpha+x}\,ds,\qquad c>0,
\tag{3.2}
\]
with the principal branch $|\arg s|<\pi$. The integrand has two poles in the cut plane, at
\[
s_\pm=x^{1/\alpha}e^{\pm i\pi/\alpha},
\qquad \arg s_\pm=\pm\frac{\pi}{\alpha}\in\left(\frac{\pi}{2},\pi\right),
\]
and a branch cut along $(-\infty,0]$. Deforming the Bromwich contour to the left around the cut and the two poles gives
\[
E_\alpha(-x)=\sum_{\varepsilon=\pm}\operatorname{Res}_{s=s_\varepsilon}
\frac{e^s s^{\alpha-1}}{s^\alpha+x}
+\text{(cut contribution)}.
\]
The residues are $\operatorname{Res}_{s=s_\pm}=e^{s_\pm}/\alpha$, so their sum equals the first term in (3.1). To compute the cut contribution, put $s=-r$ with $r>0$. On the upper and lower banks of the cut, $s=-r\pm i0$ has arguments $\pm\pi$; writing $f(s)=e^ss^{\alpha-1}/(s^\alpha+x)$ one computes
\[
f(-r+i0)-f(-r-i0)
=-\frac{2i\,x\,r^{\alpha-1}e^{-r}\sin(\pi\alpha)}
{r^{2\alpha}+2x r^\alpha\cos(\pi\alpha)+x^2}.
\]
With the orientation of the Hankel contour around the cut (the same orientation that gives the positive Stieltjes integral for $0<\alpha<1$), the cut contribution is
\[
-\frac{1}{2\pi i}\int_0^\infty\big(f(-r+i0)-f(-r-i0)\big)\,dr
=\frac{x\sin(\pi\alpha)}{\pi}\int_0^\infty
\frac{r^{\alpha-1}e^{-r}}
{r^{2\alpha}+2x r^\alpha\cos(\pi\alpha)+x^2}\,dr .
\]
This is (3.1). $\square$

### Lemma 3.2 (asymptotic expansion and eventual negativity)
For $1<\alpha<2$, as $x\to+\infty$,
\[
E_\alpha(-x)=\frac{1}{x\,\Gamma(1-\alpha)}+O(x^{-2}),
\tag{3.3}
\]
and for every integer $N\ge1$ one has the full asymptotic expansion
\[
E_\alpha(-x)=\sum_{k=1}^{N}\frac{(-1)^{k+1}}{x^k\,\Gamma(1-\alpha k)}+O(x^{-N-1}).
\tag{3.4}
\]
In particular, since $\Gamma(1-\alpha)<0$ for $1<\alpha<2$,
\[
E_\alpha(-x)<0\quad\text{for all sufficiently large }x>0.
\tag{3.5}
\]

**Proof.** Write (3.1) as $f_\alpha(x)=P(x)+C(x)$, where
\[
|P(x)|\le \frac{2}{\alpha}\exp\!\big(-|{\cos(\pi/\alpha)}|\,x^{1/\alpha}\big)
\]
is exponentially small and $C(x)=\frac{\sin(\pi\alpha)}{\pi}x\,J(x)$ with
\[
J(x)=\int_0^\infty\frac{r^{\alpha-1}e^{-r}}{x^2+2x r^\alpha\cos(\pi\alpha)+r^{2\alpha}}\,dr.
\]
Factor $x^2$ in the denominator. Because $\sin^2(\pi\alpha)>0$, the quadratic in $r^\alpha$ satisfies
\[
x^2+2xr^\alpha\cos(\pi\alpha)+r^{2\alpha}\ge x^2\sin^2(\pi\alpha)>0.
\tag{3.6}
\]
For $r\le x^{1/\alpha}/4$ we expand $[1+2\cos(\pi\alpha)(r^\alpha/x)+(r^\alpha/x)^2]^{-1}=1+O(r^\alpha/x)$; the tail $r>x^{1/\alpha}/4$ is exponentially small in $x^{1/\alpha}$ (use (3.6)). Since $\int_0^\infty r^{\alpha-1}e^{-r}dr=\Gamma(\alpha)$, this yields
\[
J(x)=\frac{\Gamma(\alpha)}{x^2}+O(x^{-3}),
\]
and therefore
\[
C(x)=\frac{\sin(\pi\alpha)\Gamma(\alpha)}{\pi x}+O(x^{-2})
=\frac{1}{x\,\Gamma(1-\alpha)}+O(x^{-2}),
\]
where the reflection formula $\Gamma(\alpha)\Gamma(1-\alpha)=\pi/\sin(\pi\alpha)$ was used. Since $P(x)$ is smaller than every power $x^{-N}$, (3.3) follows. Iterating the expansion of the denominator gives (3.4). $\square$

### Proposition 3.3 (first loss of positivity of the scalar kernel)
For $\alpha\in(1,2)$ define
\[
x_c(\alpha):=\inf\{x>0:E_\alpha(-x)<0\}\in(0,\infty).
\tag{3.7}
\]
Then $x_c(\alpha)$ is a zero of $E_\alpha(-x)$:
\[
E_\alpha(-x)\ge0\quad(0\le x\le x_c(\alpha)),\qquad
E_\alpha(-x_c(\alpha))=0,
\tag{3.8}
\]
and there exists $\varepsilon>0$ such that
\[
E_\alpha(-x)<0\quad\text{for }x_c(\alpha)<x<x_c(\alpha)+\varepsilon.
\tag{3.9}
\]
Moreover,
\[
\lim_{\alpha\downarrow1}x_c(\alpha)=+\infty,\qquad
\lim_{\alpha\uparrow2}x_c(\alpha)=\frac{\pi^2}{4}.
\tag{3.10}
\]
We set $x_c(2):=\pi^2/4$ by continuity; this agrees with the first positive zero of $E_2(-x)=\cos\sqrt x$.

**Proof.** $E_\alpha(0)=1>0$, and (3.5) shows the set $N=\{x>0:E_\alpha(-x)<0\}$ is nonempty, so $x_c(\alpha)\in(0,\infty)$. By definition of the infimum there is a sequence $x_n\in N$ with $x_n\downarrow x_c$; continuity gives $E_\alpha(-x_c)\le0$. If $E_\alpha(-x_c)<0$, openness of $N$ would produce smaller points in $N$, contradicting the infimum; hence $E_\alpha(-x_c)=0$. Since $x\mapsto E_\alpha(-x)$ is real analytic and not identically zero, its zeros are isolated. Because the zeros of the nonzero analytic function $f_\alpha(x)=E_\alpha(-x)$ are isolated, there is $\delta>0$ such that $f_\alpha$ has no zeros in $(x_c,x_c+\delta)$. Its sign is therefore constant there; since $N$ contains points arbitrarily close to the right of $x_c$, that sign is negative. This proves (3.9).

For (3.10), note first that the series (1.6) converges locally uniformly jointly in $(\alpha,x)\in[1,2]\times[0,\infty)$ (for fixed compact sets, $\Gamma(\alpha k+1)$ grows super-exponentially), so $E_\alpha(-x)\to E_{\alpha_0}(-x)$ uniformly on compact $x$-intervals whenever $\alpha\to\alpha_0$. As $\alpha\uparrow2$, $E_\alpha(-x)\to E_2(-x)=\cos\sqrt x$, which is positive on $[0,\pi^2/4)$ and has a simple zero at $\pi^2/4$ with a sign change from $+$ to $-$. Uniform convergence on a compact interval containing $\pi^2/4$ therefore implies that for every $\delta>0$, for $\alpha$ sufficiently close to $2$, $E_\alpha(-x)>0$ on $[0,\pi^2/4-\delta]$ while $E_\alpha(-x)<0$ somewhere in $(\pi^2/4,\pi^2/4+\delta)$; hence $x_c(\alpha)\to\pi^2/4$. As $\alpha\downarrow1$, $E_\alpha(-x)\to E_1(-x)=e^{-x}>0$ uniformly on compact $x$-intervals. If a sequence $\alpha_n\downarrow1$ had bounded $x_c(\alpha_n)$, extracting a convergent subsequence $x_c(\alpha_n)\to x^*\ge0$ and using $E_{\alpha_n}(-x_c(\alpha_n))=0$ would give $e^{-x^*}=0$, impossible. Hence $x_c(\alpha)\to\infty$. $\square$

### Theorem 3.4 (computer-assisted exact zero count at $\alpha=3/2$)
For $\alpha=3/2$, the function $E_{3/2}(-x)$ has exactly three positive zeros. They lie in the intervals
\[
[2.10,2.12],\qquad[13.76,13.78],\qquad[24.24,24.26],
\tag{3.11}
\]
with the high-precision approximations
\[
2.110277084326249300374\ldots,\quad
13.76538223232210557112\ldots,\quad
24.24328676079661203328\ldots\;.
\tag{3.12}
\]
The first and third zeros are simple crossings from positive to negative values, and the middle one is a simple crossing from negative to positive values.

**Proof.** This is a computer-assisted proof using directed interval arithmetic (`mpmath.iv` at 80 decimal digits) and explicit series tail bounds; the code is in `verify_fractional_wave.py`, Section B, and its output is in `verification_output.txt`. Here is the mathematical structure of the certificate.

For $\alpha=3/2$, the representation (3.1) becomes
\[
E_{3/2}(-x)=\frac{4}{3}e^{-x^{2/3}/2}
\cos\!\left(\frac{\sqrt3}{2}x^{2/3}\right)
-\frac{x}{\pi}\int_0^\infty\frac{r^{1/2}e^{-r}}{r^3+x^2}\,dr.
\tag{3.13}
\]
For $0\le r\le1$, $r^3+x^2\le1+x^2$ and $\int_0^1r^{1/2}e^{-r}dr\ge e^{-1}\frac23$, while the cosine term has absolute value at most $\frac43e^{-x^{2/3}/2}$. Hence
\[
E_{3/2}(-x)<0\quad\text{whenever}\quad
2e^{-x^{2/3}/2}<\frac{x}{\pi e\,(x^2+1)}.
\tag{3.14}
\]
At $x=50$ the two sides of (3.14) are $2e^{-50^{2/3}/2}=0.0022588558\ldots$ and $50/(\pi e\cdot2501)=0.0023410568\ldots$, so (3.14) holds strictly at $x=50$ (also checked in interval arithmetic by the script). To extend it to all $x\ge50$, put
\[
R(x)=2\pi e\,\frac{x^2+1}{x}e^{-x^{2/3}/2}.
\]
Then
\[
\frac{R'(x)}{R(x)}=\frac{2x}{x^2+1}-\frac1x-\frac13x^{-1/3}
< \frac1x-\frac13x^{-1/3}<0\qquad(x\ge50),
\]
because $x^{-2/3}<1/3$ for $x\ge50$. Since $R(50)<1$ and $R$ is decreasing on $[50,\infty)$, inequality (3.14) holds for every $x\ge50$, so $E_{3/2}(-x)<0$ on $[50,\infty)$.

On $[0,50]$ the interval evaluator encloses $E_{3/2}(-x)$ on the $2500$ boxes $[0.02i,0.02(i+1)]$, $0\le i<2500$, using a second-order Taylor expansion at the box center, an explicit absolute majorant for the third derivative, and a geometric tail bound for the series (all in `verify_fractional_wave.py`). The output shows that the enclosure contains $0$ for exactly three boxes, namely $[2.10,2.12]$, $[13.76,13.78]$, $[24.24,24.26]$, while on all other boxes it is strictly positive or strictly negative. On each of the three exceptional boxes, interval evaluation of $E_{\alpha,\alpha}$ (using $f_\alpha'(x)=-\alpha^{-1}E_{\alpha,\alpha}(-x)$) is strictly of one sign, and the endpoint values of $f_\alpha$ have opposite signs, so each box contains exactly one zero, simple. This proves (3.11)--(3.12). $\square$

*Remark.* The computer-assisted part is only the finite interval scan on $[0,50]$; the tail $x\ge50$ is analytic, using (3.14), the strict check at $x=50$, and the monotonicity of $R$.

---

## 4. Positivity and maximum-principle thresholds on bounded domains

Let $\Omega$ be a bounded domain on which the Dirichlet Laplacian $A_D$ has first eigenvalue $\lambda_1>0$ and a positive eigenfunction $\phi_1$ normalized by $\|\phi_1\|_{L^2(\Omega)}=1$ (for $\Omega=(0,L)$, $\lambda_1=\pi^2/L^2$ and $\phi_1=\sqrt{2/L}\sin(\pi x/L)$).

### Theorem 4.1 (sharp first loss of nonnegativity for the first Dirichlet mode)
Fix $\alpha\in(1,2)$ and let $u$ solve the spectral problem
\[
{}^C D_{0+}^{\alpha}u+A_Du=0,\qquad u(0)=\phi_1,\quad u'(0)=0.
\tag{4.1}
\]
Let $x_c(\alpha)$ be as in (3.7) and define
\[
t_c(\alpha,\Omega):=\left(\frac{x_c(\alpha)}{\lambda_1}\right)^{1/\alpha}.
\tag{4.2}
\]
Then
\[
u(x,t)=E_\alpha(-\lambda_1t^\alpha)\phi_1(x),
\tag{4.3}
\]
and:
1. $u(\cdot,t)\ge0$ on $\Omega$ for $0\le t\le t_c(\alpha,\Omega)$;
2. $u(\cdot,t_c(\alpha,\Omega))\equiv0$ on $\Omega$;
3. there is $\varepsilon>0$ such that $u(x,t)<0$ for every $x\in\Omega$ and every $t\in(t_c(\alpha,\Omega),t_c(\alpha,\Omega)+\varepsilon)$.

Thus the nonnegative solution loses positivity at the exact time (4.2), and the maximum principle for the forward solution operator fails immediately afterwards. If instead one uses the spectral fractional Dirichlet operator $(-\Delta_\Omega)^s$ in (4.1), the same statement holds with $\lambda_1$ replaced by $\lambda_1^s$:
\[
t_c^{(s)}(\alpha,\Omega)=\left(\frac{x_c(\alpha)}{\lambda_1^s}\right)^{1/\alpha}.
\tag{4.4}
\]
For $\alpha=2$, $x_c(2)=\pi^2/4$ and (4.2) gives $t_c(2,\Omega)=\pi/(2\sqrt{\lambda_1})$ (for $(0,L)$ this is $L/2$). For $\alpha=1$, $E_1(-\lambda_1t)=e^{-\lambda_1t}>0$ for all $t$, and $t_c(1)=\infty$ (consistent with (3.10)).

**Proof.** By Theorem 2.2 the unique solution with $u_0=\phi_1$, $v_0=0$ is (4.3). By Proposition 3.3, $E_\alpha(-x_c(\alpha))=0$, nonnegative on $[0,x_c]$ and strictly negative just to the right of $x_c$. Setting $x=\lambda_1t^\alpha$ gives (1)--(3). The spectral fractional power replaces $A_D\phi_1=\lambda_1\phi_1$ by $(-\Delta_\Omega)^s\phi_1=\lambda_1^s\phi_1$; the rest is unchanged. $\square$

### Proposition 4.2 (eventual sign with nonzero initial velocity)
For $\lambda>0$, $\beta\in\mathbb R$ consider the scalar mode
\[
y(t)=E_\alpha(-\lambda t^\alpha)+\beta\,tE_{\alpha,2}(-\lambda t^\alpha)
=C_\lambda(t)+\beta S_\lambda(t).
\tag{4.5}
\]
Then as $t\to\infty$,
\[
E_\alpha(-\lambda t^\alpha)=-\frac{1}{\lambda|\Gamma(1-\alpha)|}t^{-\alpha}
+O(t^{-2\alpha}),
\tag{4.6}
\]
\[
tE_{\alpha,2}(-\lambda t^\alpha)=\frac{1}{\lambda\Gamma(2-\alpha)}t^{1-\alpha}
+O(t^{-2\alpha+1}),
\tag{4.7}
\]
and therefore
\[
y(t)\sim
\begin{cases}
\dfrac{\beta}{\lambda\Gamma(2-\alpha)}\,t^{1-\alpha},&\beta\ne0,\\[1ex]
-\dfrac{1}{\lambda|\Gamma(1-\alpha)|}\,t^{-\alpha},&\beta=0,
\end{cases}
\qquad t\to\infty.
\tag{4.8}
\]
In particular the eventual sign is $\operatorname{sgn}\beta$ for $\beta\ne0$ (because $1-\alpha>-\alpha$) and is negative for $\beta=0$; $\Gamma(2-\alpha)>0$ for $1<\alpha<2$.

**Proof.** Estimate (4.6) is Lemma 3.2 with $x=\lambda t^\alpha$ (the exponential pole term is $o(t^{-2\alpha})$ as $t\to\infty$). For (4.7), Lemma 2.1(4) gives $S_\lambda(t)=\int_0^t C_\lambda(s)\,ds$. Since $|C_\lambda(s)|=O(s^{-\alpha})$ at infinity with $\alpha>1$, $C_\lambda\in L^1(0,\infty)$. Its Laplace transform at $s>0$ is $\mathcal L[C_\lambda](s)=s^{\alpha-1}/(s^\alpha+\lambda)\to0$ as $s\downarrow0$; by dominated convergence,
\[
\int_0^\infty C_\lambda(s)\,ds=0.
\]
Thus $S_\lambda(t)=-\int_t^\infty C_\lambda(s)\,ds$. Inserting (4.6) into the tail integral gives
\[
S_\lambda(t)\sim -\int_t^\infty
\left(-\frac{1}{\lambda|\Gamma(1-\alpha)|}s^{-\alpha}\right)ds
=\frac{1}{\lambda|\Gamma(1-\alpha)|}\frac{t^{1-\alpha}}{\alpha-1}
=\frac{1}{\lambda\Gamma(2-\alpha)}t^{1-\alpha},
\]
because $\Gamma(2-\alpha)=(1-\alpha)\Gamma(1-\alpha)=(\alpha-1)|\Gamma(1-\alpha)|$. This proves (4.7)--(4.8). $\square$

*Remark 4.3.* In terms of the PDE on $\Omega$, initial data $u_0=c\phi_1$, $v_0=\beta c\phi_1$ give the exact solution $u(t)=\phi_1(cC_\lambda(t)+\beta cS_\lambda(t))$. Proposition 4.2 shows a sharp dichotomy: the late-time sign is positive if the initial velocity coefficient $\beta>0$ in the first mode and negative if $\beta\le0$ (negative also for $\beta=0$). This does not prevent transient negativity for intermediate times; it only gives the exact eventual sign.

---

## 5. Exact energy non-monotonicity and transient energy growth

### Theorem 5.1 (energy growth after the zero crossing)
Let $\Omega$, $\phi_1$, $\lambda_1$ be as in Section 4, normalize $\|\phi_1\|_2=1$, and let $u$ be the solution (4.3) with $u(0)=\phi_1$, $u'(0)=0$. Define
\[
\mathcal E(t)=\|u(\cdot,t)\|_{L^2(\Omega)}^2.
\tag{5.1}
\]
Then
\[
\mathcal E(t)=E_\alpha(-\lambda_1t^\alpha)^2.
\tag{5.2}
\]
Let $x_c(\alpha)$ be the first negativity abscissa (3.7). There exists $x_m(\alpha)\in(x_c(\alpha),\infty)$ at which $f_\alpha(x)=E_\alpha(-x)$ attains its negative minimum on $[x_c(\alpha),\infty)$:
\[
M(\alpha):=-f_\alpha(x_m(\alpha))
=-\min_{x\ge x_c(\alpha)}E_\alpha(-x)>0,\qquad f_\alpha'(x_m(\alpha))=0.
\tag{5.3}
\]
Set $t_m(\alpha,\Omega)=(x_m(\alpha)/\lambda_1)^{1/\alpha}$. Then
\[
\mathcal E(t_c)=0,\qquad
\mathcal E(t_m)=M(\alpha)^2>0,
\tag{5.4}
\]
and, for every $t>0$,
\[
\mathcal E'(t)=2\alpha\lambda_1t^{\alpha-1}
f_\alpha(\lambda_1t^\alpha)\,
f_\alpha'(\lambda_1t^\alpha).
\tag{5.5}
\]
In particular $\mathcal E(0)=1$, $\mathcal E(t_c)=0$, and $\mathcal E(t)>0$ for $0\le t<t_c$ where $f_\alpha(\lambda_1t^\alpha)>0$. Immediately to the right of $t_c$ one has $f_\alpha<0$ and $f_\alpha'<0$, so (5.5) is positive and $\mathcal E$ increases strictly; it attains the positive value $M(\alpha)^2$ at $t_m$. Hence $\mathcal E$ is not monotone decreasing. This is a transient growth of the $L^2$ energy of the diffusion-wave equation, in contrast with the heat equation $\alpha=1$.

**Proof.** Formula (5.2) follows from (4.3) and $\|\phi_1\|_2=1$; (5.5) is the chain rule with $x=\lambda_1t^\alpha$. By Proposition 3.3 and Lemma 3.2, $f_\alpha(x_c)=0$, $f_\alpha<0$ just to the right of $x_c$, and $f_\alpha(x)\to0$ as $x\to\infty$. A continuous function on $[x_c,\infty)$ that is negative somewhere and tends to $0$ at infinity attains a negative minimum at some finite $x_m\in(x_c,\infty)$; since $f_\alpha$ is differentiable, $f_\alpha'(x_m)=0$. This proves (5.3). Equation (5.4) follows from $f_\alpha(x_c)=0$ and the definition of $M$. Since $f_\alpha$ is real analytic, $f_\alpha(x_c)=0$ and $f_\alpha<0$ on $(x_c,x_c+\varepsilon)$, its local expansion at $x_c$ has first nonzero term of even or odd order with a negative coefficient, so $f_\alpha'(x)<0$ on a possibly smaller punctured interval $(x_c,x_c+\varepsilon')$. Hence (5.5) is positive there and $\mathcal E$ increases strictly immediately to the right of $t_c$. $\square$

### Certified numerical values

The script `verify_fractional_wave.py` computes the following values for $\Omega=(0,1)$ (so $\lambda_1=\pi^2$) and certifies the stated brackets by interval arithmetic. Here $x_c$ is the first zero (i.e. first loss of positivity), $x_m$ is the first negative minimum, $M=-E_\alpha(-x_m)$, and $t_c,t_m$ are the times in (4.2) and above:

| $\alpha$ | $x_c$ | certified bracket for $x_c$ | $x_m$ | certified bracket for $x_m$ | $M(\alpha)$ | $t_c$ | $t_m$ | $M^2$ |
|---:|---:|:---:|---:|:---:|---:|---:|---:|---:|
| $5/4$ | $2.4052247388853148363\ldots$ | $[2.30,2.41]$ | $4.5053610875548830844\ldots$ | $[4.50,4.51]$ | $0.10321844437376537578\ldots$ | $0.3232099584454785973\ldots$ | $0.5340032333999849698\ldots$ | $0.0106540472589400972\ldots$ |
| $3/2$ | $2.1102770843262493004\ldots$ | $[2.00,2.12]$ | $5.0754300295434217280\ldots$ | $[5.07,5.08]$ | $0.30019539516740188719\ldots$ | $0.3575689712684248690\ldots$ | $0.6418724461871286935\ldots$ | $0.0901172752797125763\ldots$ |
| $7/4$ | $2.1843115277784145079\ldots$ | $[2.08,2.19]$ | $6.7534356866816384679\ldots$ | $[6.75,6.76]$ | $0.59179664895313050924\ldots$ | $0.4223988832889443551\ldots$ | $0.8050871043550063682\ldots$ | $0.3502232737121547859\ldots$ |

The certified script also checks positivity of $E_\alpha(-x)$ on $[0,\text{left end of the }x_c\text{ bracket}]$ and nonzero derivative on the brackets, so the first zeros are isolated crossings, not tangencies. For $\alpha=3/2$ Theorem 3.4 gives the complete zero list; in particular $x_c(3/2)=2.110277\ldots$ is indeed the first positive zero.

---

## 6. Fundamental solution on $\mathbb R^d$: dimension/order threshold and infinite propagation

For $\alpha\in(1,2)$ and $0<s\le1$, let $G_{\alpha,s}(\cdot,t)\in\mathcal S'(\mathbb R^d)$ be the fundamental solution of
\[
{}^C D_{0+}^{\alpha}G+(-\Delta)^sG=0,\qquad
G(\cdot,0)=\delta_0,\qquad \partial_tG(\cdot,0)=0,
\tag{6.1}
\]
defined by Fourier transformation in space:
\[
\widehat G_{\alpha,s}(\xi,t)=E_\alpha\big(-|\xi|^{2s}t^\alpha\big),
\tag{6.2}
\]
where $|\xi|^{2s}$ is the symbol (1.3). Thus for $s=1$ this is the standard time-fractional diffusion-wave equation on $\mathbb R^d$. Let
\[
Z_t(x):=G_{\alpha,s}(x,t).
\tag{6.3}
\]
Then $\langle Z_t,1\rangle=\widehat Z_t(0)=E_\alpha(0)=1$ in the distributional sense tested against $\psi(x/R)$ with $\psi\in C_c^\infty$, $\psi(0)=1$: indeed
\[
\langle Z_t,\psi_R\rangle
=\frac{1}{(2\pi)^d}\int_{\mathbb R^d}\widehat Z_t(\xi)\,R^d\widehat\psi(-R\xi)\,d\xi
\longrightarrow \widehat Z_t(0)\psi(0)=1,\qquad R\to\infty,
\tag{6.4}
\]
by dominated convergence since $\widehat Z_t$ is continuous and bounded. (Formula (6.4) is used in the sign-change proof below.)

### Lemma 6.1 (one-dimensional Mellin transform)
For $1<\alpha<2$ and $0<\beta<1$ with $\alpha\beta<1$,
\[
\int_0^\infty v^{\beta-1}E_\alpha(-v)\,dv
=\frac{\Gamma(\beta)\Gamma(1-\beta)}{\Gamma(1-\alpha\beta)}.
\tag{6.5}
\]
In particular for $\beta=1/2$ (which satisfies $\alpha/2<1$ for all $\alpha<2$),
\[
\int_0^\infty v^{-1/2}E_\alpha(-v)\,dv
=\frac{\pi}{\Gamma(1-\alpha/2)}>0.
\tag{6.6}
\]

**Proof.** Use the inverse Laplace representation $E_\alpha(-v)=\frac{1}{2\pi i}\int_{c-i\infty}^{c+i\infty}e^ss^{\alpha-1}(s^\alpha+v)^{-1}ds$ and interchange the $v$- and $s$-integrals after inserting $v^{\beta-1}$; the inner integral is, for $\Re s>0$,
\[
\int_0^\infty\frac{v^{\beta-1}}{s^\alpha+v}\,dv
=(s^\alpha)^{\beta-1}\frac{\pi}{\sin(\pi\beta)},\qquad 0<\beta<1,
\]
using the principal branch. The remaining Hankel/Bromwich integral is
\[
\frac{\pi}{\sin(\pi\beta)}\frac{1}{2\pi i}\int e^s s^{\alpha\beta-1}\,ds
=\frac{\pi}{\sin(\pi\beta)}\frac{1}{\Gamma(1-\alpha\beta)}
=\frac{\Gamma(\beta)\Gamma(1-\beta)}{\Gamma(1-\alpha\beta)},
\]
where the reflection formula $\Gamma(\beta)\Gamma(1-\beta)=\pi/\sin(\pi\beta)$ was used and the standard Hankel representation $1/\Gamma(z)=\frac{1}{2\pi i}\int_{\mathcal H}e^ss^{-z}ds$ was applied with $z=1-\alpha\beta>0$. The absolute convergence of the original integral at $0$ and at $\infty$ (where $E_\alpha(-v)=O(v^{-1})$) justifies the truncation. $\square$

### Proposition 6.2 (exact value at the source in one dimension)
For $d=1$, $s=1$ and any $\alpha\in(1,2)$,
\[
G_{\alpha,1}(0,t)=\frac{1}{2\,\Gamma(1-\alpha/2)}\,t^{-\alpha/2}>0,\qquad t>0.
\tag{6.7}
\]
In particular $G_{\alpha,1}(0,t)\sim \frac{1}{2\sqrt\pi}t^{-1/2}$ as $\alpha\downarrow1$ (recovering the heat kernel at the origin) and $G_{\alpha,1}(0,t)\to0$ as $\alpha\uparrow2$ for fixed $t$.

**Proof.** Since $\widehat G(\xi,t)=E_\alpha(-\xi^2t^\alpha)=O(|\xi|^{-2})$ as $|\xi|\to\infty$, $\widehat G(\cdot,t)\in L^1(\mathbb R)$ and the inverse Fourier transform is continuous at $x=0$:
\[
G_{\alpha,1}(0,t)=\frac{1}{2\pi}\int_{\mathbb R}E_\alpha(-\xi^2t^\alpha)\,d\xi
=\frac{1}{\pi}\int_0^\infty E_\alpha(-\xi^2t^\alpha)\,d\xi.
\]
Substitute $\xi=t^{-\alpha/2}u$ and then $v=u^2$:
\[
G_{\alpha,1}(0,t)
=\frac{1}{\pi}t^{-\alpha/2}\int_0^\infty E_\alpha(-u^2)\,du
=\frac{1}{2\pi}t^{-\alpha/2}\int_0^\infty v^{-1/2}E_\alpha(-v)\,dv.
\]
Using (6.6) with $\beta=1/2$ gives
\[
G_{\alpha,1}(0,t)=\frac{1}{2\pi}t^{-\alpha/2}
\frac{\Gamma(1/2)^2}{\Gamma(1-\alpha/2)}
=\frac{1}{2\Gamma(1-\alpha/2)}t^{-\alpha/2}.
\]
Since $1-\alpha/2\in(0,1/2)$, the gamma factor is positive. $\square$

### Theorem 6.3 (singularity and sign-change threshold $2s=d$)
Let $1<\alpha<2$, $0<s\le1$, $d\ge1$, and let $G_{\alpha,s}(\cdot,t)$ be defined by (6.2). Set
\[
c_t:=\frac{1}{t^\alpha\Gamma(1-\alpha)}<0,\qquad
c_{d,s}:=\frac{\Gamma\left(\frac{d-2s}{2}\right)}
{\pi^{d/2}2^{2s}\Gamma(s)}>0\quad(0<2s<d),
\tag{6.8}
\]
and let
\[
A_d:=\frac{1}{2^{d-1}\pi^{d/2}\Gamma(d/2)}\qquad(d=1,2).
\tag{6.9}
\]
Then:

**(a) Subcritical singularity.** If $0<2s<d$, then as $x\to0$ in $\mathbb R^d\setminus\{0\}$,
\[
G_{\alpha,s}(x,t)
=-\frac{c_{d,s}}{t^\alpha|\Gamma(1-\alpha)|}\,|x|^{2s-d}
+o\big(|x|^{2s-d}\big).
\tag{6.10}
\]
Thus $G_{\alpha,s}(x,t)\to-\infty$ as $x\to0$.

**(b) Critical logarithmic cases.** If $2s=d$, then necessarily $(d,s)=(1,1/2)$ or $(2,1)$. In both cases,
\[
G_{\alpha,s}(x,t)
=\frac{A_d}{t^\alpha|\Gamma(1-\alpha)|}\log|x|+O(1)
\qquad(x\to0),
\tag{6.11}
\]
so again $G_{\alpha,s}(x,t)\to-\infty$ as $x\to0$ (because $\log|x|\to-\infty$). Explicitly, for $(d,s)=(2,1)$ the coefficient is $1/(2\pi t^\alpha|\Gamma(1-\alpha)|)$, and for $(d,s)=(1,1/2)$ it is $1/(\pi t^\alpha|\Gamma(1-\alpha)|)$.

**(c) Sign change.** In both cases $2s\le d$, the fundamental solution is strictly negative in a punctured neighborhood of $0$ (by (6.10)--(6.11)). If it were nonpositive everywhere (as a distribution), then for every nonnegative $\psi\in C_c^\infty(\mathbb R^d)$ with $\psi(0)=1$ and every $R>0$ one would have $\langle G_{\alpha,s}(\cdot,t),\psi(x/R)\rangle\le0$. But (6.4) says this pairing tends to $1>0$ as $R\to\infty$. This contradiction shows that $G_{\alpha,s}(\cdot,t)$ takes a positive value somewhere; together with its strict negativity near $0$, it changes sign in $\mathbb R^d$ for every $t>0$.

**Consequences.** For $d\ge2$ and every $0<s\le1$, one has $2s\le d$, so the fundamental solution changes sign. For $d=1$ the theorem gives sign change for $0<s\le1/2$ (the half-Laplacian is the borderline logarithmic case). For $2s>d$ the leading high-frequency term $|\xi|^{-2s}$ is integrable at infinity, so the inverse Fourier transform of the truncated leading term is continuous at $0$ and the divergence mechanism stops; for $d=1,s=1$ the known positivity of the one-dimensional diffusion-wave kernel is consistent with $2s=2>d=1$ (we do not reprove positivity in the open interval $1/2<s<1$ for $d=1$). Thus $s=d/2$ is the exact threshold for the appearance of the negative algebraic/logarithmic singularity at the source.

**Proof.** By (3.3) with $z=|\xi|^{2s}t^\alpha$,
\[
\widehat G(\xi,t)
=c_t|\xi|^{-2s}+O(|\xi|^{-4s}),\qquad |\xi|\to\infty.
\tag{6.12}
\]
Choose $\chi\in C_c^\infty(\mathbb R^d)$ equal to $1$ on $|\xi|\le1$ and write
\[
\widehat G=\chi\widehat G+(1-\chi)c_t|\xi|^{-2s}+(1-\chi)O(|\xi|^{-4s}).
\tag{6.13}
\]
The first term is compactly supported in $\xi$ and smooth, so its inverse Fourier transform is a Schwartz function. The last term is the Fourier transform of a tempered distribution $H_t$ which is smoother than the leading term near $0$:

* if $4s<d$, the inverse Fourier transform of $|\xi|^{-4s}$ is a constant times $|x|^{4s-d}$ (Riesz kernel) and $4s-d>2s-d$, so $H_t(x)=O(|x|^{4s-d})=o(|x|^{2s-d})$;
* if $4s=d$, $H_t(x)=O(\log|x|)=o(|x|^{2s-d})$;
* if $4s>d$, $|\xi|^{-4s}$ is integrable at infinity, so $H_t$ is bounded near $0$ and hence $H_t=o(|x|^{2s-d})$ as $x\to0$ (since $2s-d<0$).

It remains to identify the inverse Fourier transform of $(1-\chi)|\xi|^{-2s}$. For $0<2s<d$, the homogeneous distribution $|x|^{2s-d}$ has Fourier transform
\[
\mathcal F\big(|x|^{2s-d}\big)(\xi)
=\frac{\pi^{d/2}2^{2s}\Gamma(s)}{\Gamma\left(\frac{d-2s}{2}\right)}
|\xi|^{-2s},
\]
so its inverse coefficient is exactly $c_{d,s}$ in (6.8). Cutting off at $|\xi|\le1$ only adds a Schwartz remainder. This gives (6.10). For $2s=d$, the inverse Fourier transform of $|\xi|^{-d}$ has logarithmic singularity $-A_d\log|x|+O(1)$; the explicit values are $A_2=1/(2\pi)$ (since $-1/(2\pi)\log|x|$ is the Green function of $-\Delta$ in $\mathbb R^2$) and $A_1=1/\pi$ (since $-\pi^{-1}\log|x|$ is the Green function of $|D|=(-\Delta)^{1/2}$ in $\mathbb R$). Because $c_t<0$ and $-A_d\log|x|\to+\infty$ as $x\to0$, we get (6.11). Since $\log|x|\to-\infty$, the sign is negative near $0$. The sign-change conclusion follows from (6.4). $\square$

### Theorem 6.4 (instantaneous loss of compact support of the fundamental solution; failure of finite propagation)
Let $d\ge1$, $\alpha\in(1,2)$, and let $G_{\alpha,1}(\cdot,t)$ be the fundamental solution of the time-fractional diffusion-wave equation ${}^C D_{0+}^{\alpha}G-\Delta G=0$ with $G(\cdot,0)=\delta_0$, $\partial_tG(\cdot,0)=0$. Then for every $t>0$, the tempered distribution $G_{\alpha,1}(\cdot,t)$ does not have compact support. In particular, finite propagation fails for every $\alpha\in(1,2)$. At $\alpha=2$, $E_2(-t^2|\xi|^2)=\cos(t|\xi|)$ has exponential-type growth $O(e^{t|\operatorname{Im}\xi|})$, consistent with the finite propagation speed of the wave equation; thus $\alpha=2$ is the sharp time-fractional threshold.

**Proof.** The Fourier transform $\widehat G(\xi,t)=E_\alpha(-t^\alpha|\xi|^2)$ extends to an entire function of $\xi\in\mathbb C^d$ because $E_\alpha$ is entire and $|\xi|^2=\sum_j\xi_j^2$ is a polynomial. If $G(\cdot,t)$ were supported in a compact set, the Paley--Wiener--Schwartz theorem would give constants $C,N,R>0$ such that
\[
|\widehat G(\zeta,t)|\le C(1+|\zeta|)^N e^{R|\operatorname{Im}\zeta|}
\qquad(\zeta\in\mathbb C^d).
\tag{6.14}
\]
Take $\zeta=i\rho e_1$. Then $|\zeta|^2=\sum_j\zeta_j^2=-\rho^2$, so
\[
\widehat G(i\rho e_1,t)=E_\alpha(t^\alpha\rho^2).
\tag{6.15}
\]
For $x>0$ large, put $L=x^{1/\alpha}$ and choose an integer $k$ with $L/\alpha-1<k\le L/\alpha$. Put $s=\alpha k$, so $L-\alpha<s\le L$. Since all terms of the series for $E_\alpha(x)$ are positive,
\[
E_\alpha(x)\ge\frac{x^k}{\Gamma(s+1)}.
\]
Using Stirling's upper bound $\Gamma(s+1)\le C s^{s+1/2}e^{-s}$ for $s\ge1$ and $\log x=\alpha\log L$, we get
\[
\log\frac{x^k}{\Gamma(s+1)}
\ge k\log x-(s+\tfrac12)\log s+s-\log C
=s\log\frac{L}{s}+s-\tfrac12\log s-\log C.
\]
For $L\ge2\alpha$ one has $s\ge L-\alpha\ge L/2$ and $L/s\ge1$, hence the right side is at least $\frac12L-\frac12\log L-\log C$, which is $\ge c' L$ for large $L$. Thus
\[
E_\alpha(x)\ge c\exp(c' x^{1/\alpha})\qquad(x\ge X_0)
\tag{6.16}
\]
for positive constants $c,c'$ (equivalently, this is the standard positive-real asymptotic $E_\alpha(x)\sim \frac1{\alpha}\exp(x^{1/\alpha})$ in $|\arg x|<\alpha\pi/2$). Inserting $x=t^\alpha\rho^2$ gives
\[
|\widehat G(i\rho e_1,t)|\ge c\exp\big(c' t\rho^{2/\alpha}\big).
\tag{6.17}
\]
Since $1<\alpha<2$, one has $2/\alpha>1$, so (6.17) grows faster than any $C(1+\rho)^N e^{R\rho}$ as $\rho\to\infty$, contradicting (6.14). Hence $G(\cdot,t)$ is not compactly supported.

This proves the stated distributional fundamental-solution theorem. $\square$

### Exact threshold summary

Combining Theorem 4.1, Proposition 3.3, Theorem 6.3, and Theorem 6.4:

* **Order threshold for positivity of the scalar relaxation:** $E_\alpha(-\lambda t^\alpha)$ is positive for all $t\ge0$ when $0<\alpha\le1$ (for $0<\alpha<1$ it is completely monotone; for $\alpha=1$ it is $e^{-\lambda t}$), while for every $1<\alpha<2$ it first crosses zero at the finite exact time
  \[
  t_c(\lambda)=(\lambda^{-1}x_c(\alpha))^{1/\alpha},
  \]
  and then becomes negative. As $\alpha\downarrow1$, $t_c\to\infty$; as $\alpha\uparrow2$, $t_c\to \pi/(2\sqrt\lambda)$.
* **Sharp time threshold for the first Dirichlet mode:** Theorem 4.1 gives the exact time $t_c(\alpha,\Omega)=(\lambda_1^{-1}x_c(\alpha))^{1/\alpha}$ (or $(\lambda_1^{-s}x_c(\alpha))^{1/\alpha}$ for the spectral fractional Dirichlet power).
* **Dimension/order threshold for source singularity:** $2s=d$ is the exact threshold for the negative singularity of $G_{\alpha,s}(x,t)$ at $x=0$ and for the sign-change mechanism above; for $d\ge2$ all $0<s\le1$ satisfy $2s\le d$, while for $d=1$ the cases $0<s\le1/2$ are forced sign-changing.
* **Time-order threshold for finite propagation:** finite propagation holds at $\alpha=2$ and fails for every $1<\alpha<2$ (Theorem 6.4).

---

## 7. Verification summary

The script `verify_fractional_wave.py` performs and saves (in `verification_output.txt`) the following checks:

1. **Certified brackets for selected orders.** For $\alpha=5/4,3/2,7/4$, positivity of $E_\alpha(-x)$ is certified on boxes covering $[0,x_c-\delta]$, the endpoint signs and derivative signs on the root bracket are certified, and the first negative minimum is bracketed with an enclosure of $M(\alpha)$. The table in Section 5 is copied from that output.
2. **Complete zero count at $\alpha=3/2$.** The interval scan over $[0,50]$ finds exactly three boxes containing a possible zero, each with nonzero certified derivative and opposite endpoint signs; the analytic estimate (3.14) certifies no zeros beyond $50$. This verifies Theorem 3.4.
3. **Contour representation and asymptotic coefficient.** The series and the right side of (3.1) agree at the tested points to better than $5\cdot10^{-73}$ (80-digit arithmetic); the leading asymptotic $1/(x\Gamma(1-\alpha))$ agrees at large $x$ with bounded $x^2$ error once the exponential pole term is negligible.
4. **Mellin/G(0,t) identity.** The quadrature of $\int_0^\infty v^{-1/2}E_{3/2}(-v)dv$ plus the integrated algebraic tail agrees with $\Gamma(1/2)^2/\Gamma(1/4)$ to $1.4\cdot10^{-5}$ at cutoff $V=80$, the residual being the expected contribution of the exponential pole term at finite cutoff; it checks (6.6).
5. **Dependence on $\alpha$.** Numerically computed first zeros move from $x_c(1.01)\approx5.95$ toward $x_c(1.99)\approx2.452$, approaching the exact limit $\pi^2/4=2.4674011\ldots$ as $\alpha\uparrow2$, in agreement with Proposition 3.3.

The interval arithmetic uses outward rounding; the only "computer-assisted" mathematical inputs are the Taylor remainder theorem for the box enclosures and the explicit geometric tail bound for the Mittag--Leffler series, both implemented in the script with truncation indices where the relevant ratio is $<1/2$.

---

## 8. Open points

1. **Positivity for $2s>d$.** Theorem 6.3 forces sign change for $2s\le d$, but for $2s>d$ the high-frequency leading term is continuous at the origin and does not decide positivity. In $d=1$, $s=1$ positivity is known in the literature cited by the survey, but we have not supplied a self-contained proof; the strip $1/2<s<1$ in $d=1$ (where $2s>d$ for $s>1/2$, but $2s<2$ for $s<1$) remains an open positivity question within this report.
2. **Zero count for general $\alpha$.** We proved the complete zero count only for $\alpha=3/2$; $E_\alpha(-x)$ may have several oscillations for $\alpha$ near $2$ (the exponential pole term is oscillatory) before the algebraic tail dominates. A general exact count and the monotonicity of $x_c(\alpha)$ on $(1,2)$ are not proved here.
3. **General nonnegative initial data on bounded domains.** Theorem 4.1 is sharp for the first eigenmode. For arbitrary nonnegative smooth initial data on a bounded domain, the exact first time at which the solution becomes negative is not determined by $x_c(\alpha)$ alone because spectral components with different $\lambda_k$ cross at different times. A characterization of the positivity-preserving cone and its optimal time radius remains open.
4. **Quantitative propagation front.** Theorem 6.4 proves failure of compact support (infinite propagation), but does not give an explicit lower bound on the support radius or a precise far-field decay rate at fixed $t$. Sharp spatial asymptotics of $G_{\alpha,1}(x,t)$ as $|x|\to\infty$ are left open.
5. **Nonlinear and higher-order extensions.** The normalization and constants here are for the linear spectral/Caputo prototype; extensions to nonlinear forcing, nonzero boundary data, or higher-order spatial operators are not treated.

---

## Appendix: notation index

* $\alpha\in(1,2)$: Caputo order; $s\in(0,1]$: spatial fractional order; $d$: spatial dimension.
* $E_\alpha$, $E_{\alpha,\beta}$: Mittag--Leffler functions (1.6).
* $f_\alpha(x)=E_\alpha(-x)$, $x_c(\alpha)=\inf\{x>0:f_\alpha(x)<0\}$, $x_m(\alpha)$: negative minimum point, $M(\alpha)=-f_\alpha(x_m(\alpha))$.
* $A_D=-d^2/dx^2$ with Dirichlet boundary; $\lambda_1=\pi^2/L^2$ on $(0,L)$; $(-\Delta_\Omega)^s$ spectral fractional power.
* $G_{\alpha,s}(x,t)$: fundamental solution on $\mathbb R^d$ with Fourier transform $E_\alpha(-|\xi|^{2s}t^\alpha)$.
* $c_t=1/(t^\alpha\Gamma(1-\alpha))<0$; $c_{d,s}$ Riesz constant (6.8); $A_d$ logarithmic constant (6.9).
