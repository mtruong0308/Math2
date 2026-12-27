# Real-time phase-space Fresnel path integral for the fractional Schrödinger equation with a quadratic confining potential

**Member:** m2 (swarm `smy57rz97`), direction `d7` (candidate 5).  
**Status:** one narrow self-contained theorem with complete proof, explicit construction and deterministic numerical verification. No literature-priority claim is made.

---

## 0. Result summary

Let $d\ge 1$, $0<\alpha\le 2$ and $\lambda>0$. Let

\[
  A=(-\Delta)^{\alpha/2},\qquad \widehat{Au}(\xi)=|\xi|^{\alpha}\widehat u(\xi),
  \qquad V(x)=\lambda|x|^2 ,
\]

and let $H$ be the self-adjoint operator on $L^2(\mathbb R^d)$ obtained as the closure of
$A+V$ on $\mathcal S(\mathbb R^d)$ (Lemma 2.1 below proves that this closure is
self-adjoint and that $\mathcal S(\mathbb R^d)$ is a core for it). Thus $H$ is the
fractional harmonic oscillator with *unbounded quadratic confining potential*
$V(x)=\lambda|x|^2$.

Fix $T\in\mathbb R$, $N\ge 1$, put $h=T/N$, and for $\delta,\eta>0$, $f,g\in\mathcal S(\mathbb R^d)$
define the regularized phase-space oscillatory integral

\[
\begin{aligned}
  I_N^{\delta,\eta}(g;V;f)
  &=\frac{1}{(2\pi)^{dN}}
    \int_{(\mathbb R^d)^{2N+1}}
      g(x_N)f(x_0)
      \prod_{j=0}^{N}e^{-\eta|x_j|^2}
      \prod_{j=0}^{N-1}e^{-ih\lambda|x_j|^2}
\\
  &\qquad\qquad\times
      \prod_{j=1}^{N}e^{-\delta|p_j|^2}
      \exp\!\Big(i\sum_{j=1}^{N}\big(p_j\cdot(x_j-x_{j-1})-h|p_j|^\alpha\big)\Big)
      \,dx_0\cdots dx_N\,dp_1\cdots dp_N .
\end{aligned}
\tag{0.1}
\]

Equivalently, with the complex discrete action

\[
  S_N(x,p)=\sum_{j=1}^{N}\big(p_j\cdot(x_j-x_{j-1})-h|p_j|^\alpha\big)
           -h\lambda\sum_{j=0}^{N-1}|x_j|^2 ,
\]

the integral is
\[
  I_N^{\delta,\eta}(g;V;f)
  =\frac{1}{(2\pi)^{dN}}\int g(x_N)f(x_0)
   e^{-\eta\sum_{j=0}^{N}|x_j|^2-\delta\sum_{j=1}^{N}|p_j|^2}
   e^{\,iS_N(x,p)}\,dx\,dp .
\tag{0.2}
\]

Our theorem is:

> **Theorem 0.1 (real-time Fresnel propagator with quadratic confinement).**
> Let $d\ge 1$, $0<\alpha\le 2$, $\lambda>0$, $V(x)=\lambda|x|^2$, and let $H$ be the
> self-adjoint closure of $A+V$ on $\mathcal S(\mathbb R^d)$.
> Fix $T\in\mathbb R$ and $f,g\in\mathcal S(\mathbb R^d)$. For every $N\ge 1$, $h=T/N$,
> and all $\delta,\eta>0$, the integral (0.1) is absolutely convergent and
> \[
>   \lim_{\delta\downarrow0}\lim_{\eta\downarrow0}
>      I_N^{\delta,\eta}(g;V;f)
>   =\left\langle g,\big(e^{-ihA}e^{-ihV}\big)^N f\right\rangle ,
> \tag{0.3}
> \]
> where $\langle g,u\rangle=\int_{\mathbb R^d}g(x)u(x)\,dx$ (bilinear pairing).
> Consequently,
> \[
>   \lim_{N\to\infty}\lim_{\delta\downarrow0}\lim_{\eta\downarrow0}
>      I_N^{\delta,\eta}(g;V;f)
>   =\left\langle g,e^{-iTH}f\right\rangle
>   =\int_{\mathbb R^d}g(x)\,\big(e^{-iTH}f\big)(x)\,dx .
> \tag{0.4}
> \]
> Moreover $(e^{-i(T/N)A}e^{-i(T/N)V})^N$ converges strongly on all of $L^2(\mathbb R^d)$ to
> $e^{-iTH}$ as $N\to\infty$, so the Fresnel functional extends by density to all
> $f,g\in L^2(\mathbb R^d)$.

This extends archived report `smy56e487/m7` (real-time phase-space Fresnel integral for
real Schwartz potentials) to the unbounded quadratic confining potential explicitly
excluded in its scope section. All orders $0<\alpha\le 2$ and all dimensions $d\ge 1$ are
covered. The case $\alpha=2$ recovers the standard time-sliced Fresnel integral for
$-\Delta+\lambda|x|^2$; the case $V=0$ is the free construction and is not re-claimed here
as new.

---

## 1. Conventions and definitions

We use the unnormalized Fourier transform
\[
  \widehat u(\xi)=\int_{\mathbb R^d}e^{-ix\cdot\xi}u(x)\,dx ,
  \qquad
  u(x)=\frac1{(2\pi)^d}\int_{\mathbb R^d}e^{ix\cdot\xi}\widehat u(\xi)\,d\xi ,
\tag{1.1}
\]
and the bilinear Plancherel identity
\[
  \int_{\mathbb R^d}u(x)v(x)\,dx
  =\frac1{(2\pi)^d}\int_{\mathbb R^d}\widehat u(-p)\widehat v(p)\,dp .
\tag{1.2}
\]
The operator $A=(-\Delta)^{\alpha/2}$ is the self-adjoint operator with Fourier
multiplier $|\xi|^\alpha$:
\[
  \widehat{Au}(\xi)=|\xi|^\alpha\widehat u(\xi),\qquad
  u\in D(A)=H^\alpha(\mathbb R^d).
\tag{1.3}
\]
For $V(x)=\lambda|x|^2$ we have, in the distributional sense,
\[
  \widehat{Vu}(\xi)=-\lambda\Delta_\xi\widehat u(\xi)
\tag{1.4}
\]
because multiplication by $x_j$ corresponds to $i\partial_{\xi_j}$. Thus the unitary
Fourier transform $\mathcal F:u\mapsto\widehat u$ carries the formal operator
$A+V$ to the Schrödinger-type operator
\[
  T_0=-\lambda\Delta_\xi+W(\xi),\qquad W(\xi)=|\xi|^\alpha ,
\tag{1.5}
\]
on $\mathcal S(\mathbb R^d_\xi)$. Note that $W$ is nonnegative and locally bounded
(continuous on $\mathbb R^d$, with $W(0)=0$ and polynomial growth at infinity).

For $h\in\mathbb R$ we set
\[
  U_h=e^{-ihA},\qquad M_\psi u=\psi u,\qquad
  W^{(h)}(x)=e^{-ihV(x)}=e^{-ih\lambda|x|^2}.
\tag{1.6}
\]
We also write $B_\delta$ for the bounded Fourier multiplier
\[
  \widehat{B_\delta u}(p)=e^{-\delta|p|^2}\widehat u(p),
  \qquad \|B_\delta\|_{L^2\to L^2}\le 1 ,
\tag{1.7}
\]
and, for $\eta>0$,
\[
  W^{(h)}_\eta(x)=e^{-\eta|x|^2}W^{(h)}(x)
     =e^{-(\eta+ih\lambda)|x|^2}\in\mathcal S(\mathbb R^d),
  \qquad
  g_\eta(x)=e^{-\eta|x|^2}g(x)\in\mathcal S(\mathbb R^d).
\tag{1.8}
\]
The function $W^{(h)}_\eta$ is a complex Gaussian with positive real decay parameter
$\eta>0$, hence is a Schwartz function.

---

## 2. Momentum-space self-adjointness and the quadratic Hamiltonian

We first justify that the quadratic Hamiltonian is a well-defined self-adjoint operator
with domain containing a convenient core. All classical ingredients used in this lemma
(Fourier transform, local elliptic regularity, Kato's inequality, the elementary
subharmonic fact) are standard; for completeness we give the short argument.

**Lemma 2.1 (self-adjointness).** Let $0<\alpha\le 2$ and $\lambda>0$. On
$\mathcal S(\mathbb R^d_\xi)$ consider
\[
  T_0\phi=-\lambda\Delta_\xi\phi+|\xi|^\alpha\phi .
\]
Then $T_0$ is essentially self-adjoint on $C_c^\infty(\mathbb R^d_\xi)\subset\mathcal S(\mathbb R^d_\xi)$.
Its closure $T_{\min}$ is nonnegative, and $\mathcal S(\mathbb R^d_\xi)$ is a core for
$T_{\min}$. Consequently
\[
  H=\mathcal F^{-1}T_{\min}\mathcal F
\tag{2.1}
\]
is a nonnegative self-adjoint operator on $L^2(\mathbb R^d_x)$, $\mathcal S(\mathbb R^d_x)$
is a core for $H$, and
\[
  Hu=Au+V(x)u\qquad(u\in\mathcal S(\mathbb R^d_x)).
\tag{2.2}
\]
In particular $H$ agrees with the Friedrichs extension of the closed form
\[
  q(u)=\frac{1}{(2\pi)^d}\int_{\mathbb R^d}|\xi|^\alpha|\widehat u(\xi)|^2\,d\xi
       +\lambda\int_{\mathbb R^d}|x|^2|u(x)|^2\,dx .
\tag{2.3}
\]

**Proof.** On $C_c^\infty(\mathbb R^d)$ the operator $T_0$ is symmetric and
\[
  \langle T_0\phi,\phi\rangle
  =\lambda\|\nabla\phi\|_2^2+\int_{\mathbb R^d}|\xi|^\alpha|\phi(\xi)|^2\,d\xi\ge0 .
\tag{2.4}
\]
Let $T_{\min}$ be the closure of $T_0|_{C_c^\infty}$ and $T_{\max}=T_{\min}^*$. We
show that
\[
  \ker(T_{\max}+1)=\{0\}.
\tag{2.5}
\]
Indeed, let $\phi\in D(T_{\max})$ satisfy $T_{\max}\phi=-\phi$. Distributionally,
\[
  -\lambda\Delta\phi+|\xi|^\alpha\phi=-\phi ,
  \qquad\text{i.e.}\qquad
  \lambda\Delta\phi=(1+|\xi|^\alpha)\phi .
\tag{2.6}
\]
Since $|\xi|^\alpha\in L^\infty_{\mathrm{loc}}$ and $\phi\in L^2(\mathbb R^d)\subset
L^2_{\mathrm{loc}}$, we have $\Delta\phi\in L^2_{\mathrm{loc}}$; local elliptic
regularity gives $\phi\in H^2_{\mathrm{loc}}(\mathbb R^d)$. On $\{\phi\ne0\}$ Kato's
inequality gives, in the distributional sense,
\[
  \Delta|\phi|
  \ge \operatorname{Re}\frac{\overline\phi\,\Delta\phi}{|\phi|}
  =\frac{1}{\lambda}(1+|\xi|^\alpha)|\phi|
  \ge0 .
\tag{2.7}
\]
Thus $|\phi|$ is a nonnegative subharmonic function on $\mathbb R^d$ belonging to
$L^2(\mathbb R^d)$. A nonnegative $L^2$ subharmonic function is identically zero: by the
subharmonic mean-value inequality, if $|\phi|(\xi_0)>0$ then for every $R>0$
\[
  \int_{B_R(\xi_0)}|\phi(\xi)|\,d\xi\ge |\phi|(\xi_0)\,|B_R(\xi_0)| ,
\]
while Cauchy--Schwarz gives
\[
  \int_{B_R(\xi_0)}|\phi(\xi)|\,d\xi
  \le |B_R(\xi_0)|^{1/2}\|\phi\|_{L^2(\mathbb R^d)} .
\]
Letting $R\to\infty$ yields $|\phi|(\xi_0)=0$, a contradiction. Hence $\phi=0$ and
(2.5) holds.

Now $T_{\min}\ge0$, so $I+T_{\min}$ is injective and
\[
  \|(I+T_{\min})u\|\,\|u\|
  \ge \operatorname{Re}\langle(I+T_{\min})u,u\rangle
  \ge \|u\|^2 ,
\]
hence $\operatorname{ran}(I+T_{\min})$ is closed. Its orthogonal complement is
$\ker((I+T_{\min})^*)=\ker(I+T_{\max})=\{0\}$ by (2.5), so
$\operatorname{ran}(I+T_{\min})=L^2(\mathbb R^d)$. If now $\phi\in D(T_{\max})$, put
$f=(I+T_{\max})\phi$; choose $u\in D(T_{\min})$ with $(I+T_{\min})u=f$. Then
$(I+T_{\max})(\phi-u)=0$, hence $\phi=u\in D(T_{\min})$. Therefore $T_{\min}=T_{\max}$,
and $T_0$ is essentially self-adjoint on $C_c^\infty(\mathbb R^d)$.

Next, $T_0$ maps $\mathcal S(\mathbb R^d_\xi)$ into $L^2(\mathbb R^d_\xi)$: both
$|\xi|^\alpha\phi$ and $\Delta\phi$ belong to $L^2$ for $\phi\in\mathcal S$. Since
$C_c^\infty\subset\mathcal S$ and $C_c^\infty$ is a core, and since any symmetric
extension of $T_{\min}$ contained in $T_{\max}=T_{\min}$ must equal $T_{\min}$,
$\mathcal S$ is a core for $T_{\min}$. Under $\mathcal F$, $T_{\min}$ becomes the
self-adjoint operator $H$ in (2.1), and $\mathcal F\mathcal S=\mathcal S$, so
$\mathcal S(\mathbb R^d_x)$ is a core for $H$. For $u\in\mathcal S(\mathbb R^d_x)$,
$\widehat u\in\mathcal S(\mathbb R^d_\xi)\subset D(T_{\min})$ and
$T_{\min}\widehat u=|\xi|^\alpha\widehat u-\lambda\Delta_\xi\widehat u$; applying
$\mathcal F^{-1}$ and (1.3)--(1.4) gives (2.2). $H\ge0$ because
$\langle Hu,u\rangle\ge0$ on the dense core $\mathcal S$. Finally, $C_c^\infty$ is a
form core for the closed form (2.3) (density of compactly supported smooth functions in
$H^1\cap L^2(|\xi|^\alpha)$ for $0<\alpha\le2$), and its associated operator is
$T_{\min}$; this identifies $H$ with the Friedrichs extension. $\square$

---

## 3. The finite-slice Fresnel identity

We now prove the fixed-$N$ part of Theorem 0.1. The key point is that although
$W^{(h)}=e^{-ih\lambda|x|^2}$ is not Schwartz and $V$ is unbounded, the *regularized*
function $W^{(h)}_\eta=e^{-\eta|x|^2}W^{(h)}$ is a complex Gaussian and hence lies in
$\mathcal S$ for every $\eta>0$. This replaces the Schwarz expansion
$e^{-ihV}=1+\varphi_h$ used for bounded Schwartz potentials in archived report
`smy56e487/m7`.

**Lemma 3.1 (finite-$N$ Fresnel identity).** Let $d\ge1$, $0<\alpha\le2$, $\lambda>0$,
$h\in\mathbb R$, $N\ge1$, and $f,g\in\mathcal S(\mathbb R^d)$. For all $\delta,\eta>0$,
the integral $I_N^{\delta,\eta}(g;V;f)$ in (0.1) is absolutely convergent, and
\[
  I_N^{\delta,\eta}(g;V;f)
  =\left\langle g_\eta,\big(B_\delta U_h M_{W^{(h)}_\eta}\big)^N f\right\rangle .
\tag{3.1}
\]
Here $g_\eta,G_\eta$ are defined in (1.8), $B_\delta$ in (1.7), and $U_h=e^{-ihA}$.
In particular,
\[
  \lim_{\delta\downarrow0}\lim_{\eta\downarrow0}
    I_N^{\delta,\eta}(g;V;f)
  =\left\langle g,\big(U_h M_{W^{(h)}}\big)^N f\right\rangle .
\tag{3.2}
\]

**Proof.** For $\delta,\eta>0$,
\[
  |I_N^{\delta,\eta}(g;V;f)|
  \le\frac{1}{(2\pi)^{dN}}
    \int |g(x_N)|\,|f(x_0)|
      \prod_{j=0}^{N}e^{-\eta|x_j|^2}
      \prod_{j=1}^{N}e^{-\delta|p_j|^2}\,dx\,dp<\infty ,
\tag{3.3}
\]
since $f,g$ are Schwartz and all exponentials have positive decay parameters. This
proves absolute convergence.

Because the integral is absolutely convergent, we may integrate first over the
$x$-variables. Using (1.8) and the definition (1.6), we obtain
\[
\begin{aligned}
  I_N^{\delta,\eta}(g;V;f)
  &=\frac{1}{(2\pi)^{dN}}
    \int_{(\mathbb R^d)^N}
      \widehat{fW^{(h)}_\eta}(p_1)\,
      \widehat{g_\eta}(-p_N)
      \prod_{j=1}^{N-1}\widehat{W^{(h)}_\eta}(p_{j+1}-p_j)
\\
  &\qquad\qquad\times
      \prod_{j=1}^{N}e^{-\delta|p_j|^2-ih|p_j|^\alpha}
      \,dp_1\cdots dp_N .
\end{aligned}
\tag{3.4}
\]
The momentum integral is absolutely convergent: with the change of variables
$p_1=u$, $q_j=p_{j+1}-p_j$ ($1\le j\le N-1$), the factors
$\widehat{fW^{(h)}_\eta}(u)$, $\widehat{W^{(h)}_\eta}(q_j)$ and
$\widehat{g_\eta}(-u-\sum_{j=1}^{N-1}q_j)$ are all Schwartz functions of their
arguments because $fW^{(h)}_\eta,W^{(h)}_\eta,g_\eta\in\mathcal S$.

On the other hand, by the convolution identity
$\widehat{M_\psi u}(p)=(2\pi)^{-d}\int\widehat\psi(p-q)\widehat u(q)\,dq$ for
$\psi,u\in\mathcal S$, expanding the right-hand side of (3.1) from right to left produces
exactly one momentum variable per application of $U_h$ and one convolution at each
application of $M_{W^{(h)}_\eta}$, with the multipliers $e^{-\delta|p|^2-ih|p|^\alpha}$ at
each step. Comparing with (3.4) gives
\[
  I_N^{\delta,\eta}(g;V;f)
  =\left\langle g_\eta,\big(B_\delta U_h M_{W^{(h)}_\eta}\big)^N f\right\rangle ,
\]
which is (3.1).

It remains to pass to the limits in the stated order.

*Step 1: $\eta\downarrow0$ at fixed $\delta>0$.*
We have $g_\eta\to g$ in $L^2(\mathbb R^d)$ as $\eta\downarrow0$, and
\[
  |W^{(h)}_\eta(x)|\le1,\qquad
  W^{(h)}_\eta(x)\longrightarrow W^{(h)}(x)\quad\text{pointwise}.
\]
By dominated convergence,
$\|M_{W^{(h)}_\eta}v-M_{W^{(h)}}v\|_2\to0$ for every $v\in L^2(\mathbb R^d)$, i.e.
$M_{W^{(h)}_\eta}\to M_{W^{(h)}}$ strongly. The operators $B_\delta U_h$ are bounded
with norm at most $1$. Products of strongly convergent sequences of operators with
uniformly bounded norms converge strongly on fixed powers: if $X_\eta\to X$ strongly
and $\|X_\eta\|,\|X\|\le1$, then $X_\eta^N\to X^N$ strongly by telescoping
\[
  X_\eta^N-X^N
  =\sum_{k=0}^{N-1}X_\eta^{\,N-1-k}(X_\eta-X)X^k .
\tag{3.5}
\]
Applying this to $X_\eta=B_\delta U_h M_{W^{(h)}_\eta}$ and
$X=B_\delta U_h M_{W^{(h)}}$ gives strong convergence of the powers on $f$. Pairing with
$g_\eta\to g$ in $L^2$ yields
\[
  \lim_{\eta\downarrow0}I_N^{\delta,\eta}(g;V;f)
  =\left\langle g,\big(B_\delta U_h M_{W^{(h)}}\big)^N f\right\rangle .
\tag{3.6}
\]

*Step 2: $\delta\downarrow0$.*
The multiplier $e^{-\delta|p|^2}$ increases pointwise to $1$ as $\delta\downarrow0$ with
$|e^{-\delta|p|^2}|\le1$, so $B_\delta\to I$ strongly on $L^2(\mathbb R^d)$ by
dominated convergence. Since $\|B_\delta\|\le1$ and $\|U_h M_{W^{(h)}}\|\le1$, the power
argument (3.5) gives
\[
  \big(B_\delta U_h M_{W^{(h)}}\big)^N f
  \longrightarrow \big(U_h M_{W^{(h)}}\big)^N f
  \quad\text{in }L^2(\mathbb R^d).
\]
Pairing with $g\in L^2$ in (3.6) gives (3.2). $\square$

---

## 4. The $N\to\infty$ limit via the Chernoff product formula

For bounded Schwartz potentials, archived report `smy56e487/m7` proved the Lie--Trotter
limit by a local $O(t^2)$ expansion on $\mathcal S$ and uniform $H^{2\alpha}$ bounds on
iterates. Those bounds fail for $V(x)=\lambda|x|^2$ because derivatives of
$e^{-it\lambda|x|^2}$ grow linearly and multiplication by $e^{-itV}$ is not bounded on
$H^{2\alpha}$. We replace that argument by the functional-analytic Chernoff product
formula, whose hypotheses only require the strong derivative at $0$ on an operator core
of $H$.

We use the following standard classical result.

**Chernoff product formula (classical).** Let $X$ be a Banach space and let
$F:[0,\infty)\to\mathcal B(X)$ be strongly continuous with $F(0)=I$ and
$\sup_{t\ge0}\|F(t)\|\le1$. Let $D\subset X$ be a linear subspace and suppose that the
strong right derivative
\[
  A_0u:=\lim_{t\downarrow0}\frac{F(t)u-u}{t}
\]
exists in $X$ for every $u\in D$, and that the closure of $A_0$ generates a
$C_0$-semigroup $T(t)$ of contractions. Then for every $u\in X$ and every $T_0>0$,
\[
  \lim_{N\to\infty}\ \sup_{0\le t\le T_0}
    \left\|F(t/N)^N u-T(t)u\right\|=0 .
\tag{4.1}
\]

**Lemma 4.1 (strong Trotter limit for the quadratic potential).** Let
$d\ge1$, $0<\alpha\le2$, $\lambda>0$, $V(x)=\lambda|x|^2$, and let $H$ be the
self-adjoint operator from Lemma 2.1. For every $T\in\mathbb R$ and every
$f\in L^2(\mathbb R^d)$,
\[
  \lim_{N\to\infty}
  \left\|
    \big(e^{-i(T/N)A}e^{-i(T/N)V}\big)^N f-e^{-iTH}f
  \right\|_{L^2}=0 .
\tag{4.2}
\]

**Proof.** First assume $T\ge0$ and put
\[
  F(t)=e^{-itA}e^{-itV},\qquad t\ge0 .
\]
Each factor is a strongly continuous unitary group on $L^2(\mathbb R^d)$ by Stone's
theorem applied to $A$ and to the self-adjoint multiplication operator $V$; hence
$F$ is strongly continuous, $F(0)=I$, and $\|F(t)\|=1$.

Take $u\in\mathcal S(\mathbb R^d)$. By (2.2), $u\in D(H)$ and $Hu=Au+Vu$. Also
$u\in D(A)\cap D(V)$, so the spectral theorem gives, as $t\downarrow0$,
\[
  e^{-itA}u=u-itAu+o(t),\qquad
  e^{-itV}u=u-itVu+o(t)
  \quad\text{in }L^2(\mathbb R^d).
\]
Using boundedness of $e^{-itA}$ and strong continuity of $e^{-itA}$ on $Vu\in L^2$,
\[
\begin{aligned}
  F(t)u
  &=e^{-itA}\big(u-itVu+o(t)\big)\\
  &=u-itAu+o(t)-it\,e^{-itA}(Vu)+o(t)\\
  &=u-it(A+V)u+o(t)
   =u-itHu+o(t).
\end{aligned}
\tag{4.3}
\]
Thus the strong right derivative $A_0$ exists on the dense subspace
$D=\mathcal S(\mathbb R^d)$ and equals $-iH$ on $D$. Since $\mathcal S(\mathbb R^d)$
is a core for $H$ by Lemma 2.1, the closure of $A_0$ is $-iH$. The operator $-iH$
generates the unitary group $e^{-itH}$, $t\ge0$, which is a $C_0$-semigroup of
contractions. Hence the Chernoff product formula applies with $F(t)=e^{-itA}e^{-itV}$
and $T(t)=e^{-itH}$, giving (4.2) for $T\ge0$ and all $f\in L^2(\mathbb R^d)$ (with
$f$ first in $\mathcal S$; but (4.1) directly covers all $u\in X$).

For $T<0$, put $s=-T>0$ and apply the same argument to
\[
  \widetilde F(r)=F(-r)=e^{irA}e^{irV},\qquad r\ge0 .
\]
For $u\in\mathcal S$, the same expansion gives
\[
  \widetilde F(r)u=u+ir(A+V)u+o(r)=u-ir(-H)u+o(r),
\]
and $\widetilde F(r)$ is strongly continuous with $\|\widetilde F(r)\|=1$. The closure
of the derivative on $\mathcal S$ is $iH=-i(-H)$, which generates the contraction
semigroup $e^{irH}$. Chernoff's formula with $r=s/N$ gives
\[
  \big(e^{i(s/N)A}e^{i(s/N)V}\big)^N f\longrightarrow e^{isH}f .
\]
Since $s=-T$, this is
$\big(e^{-i(T/N)A}e^{-i(T/N)V}\big)^N f\to e^{-iTH}f$. $\square$

---

## 5. Proof of Theorem 0.1

Absolute convergence of $I_N^{\delta,\eta}$ is proved in Lemma 3.1. Formula (0.3) is
exactly (3.2) with $h=T/N$. Taking $N\to\infty$ and using Lemma 4.1,
\[
\begin{aligned}
  \lim_{N\to\infty}
  \left\langle g,\big(e^{-i(T/N)A}e^{-i(T/N)V}\big)^N f\right\rangle
  &=\lim_{N\to\infty}
    \left\langle g,P_N^{(T)}f\right\rangle
   =\left\langle g,e^{-iTH}f\right\rangle ,
\end{aligned}
\tag{5.1}
\]
where $P_N^{(T)}f\to e^{-iTH}f$ in $L^2(\mathbb R^d)$ and $g\in L^2(\mathbb R^d)$.
Combining (3.2) and (5.1) proves (0.4). Finally, since both $P_N^{(T)}$ and
$e^{-iTH}$ are unitary and $P_N^{(T)}\to e^{-iTH}$ strongly on the dense set
$\mathcal S(\mathbb R^d)$ (indeed on all of $L^2$ by (4.2)), the matrix elements and the
Fresnel functional extend continuously to $f,g\in L^2(\mathbb R^d)$. $\square$

### 5.1 Immediate consistency checks and special cases

1. **Order $\alpha=2$.** Then $A=-\Delta$ and $H=-\Delta+\lambda|x|^2$ is the ordinary
   harmonic oscillator. In momentum space $T_{\min}=-\lambda\Delta_\xi+|\xi|^2$ has
   discrete spectrum; in $d=1$ its eigenvalues are $\sqrt{\lambda}(2n+1)$,
   $n=0,1,2,\dots$. Theorem 0.1 gives the rigorous time-sliced phase-space Fresnel
   integral for the Mehler propagator with the splitting $e^{ih\Delta}e^{-ih\lambda|x|^2}$.
2. **Confining limit.** For fixed $\lambda>0$ the proof uses the positivity
   $\lambda>0$ in Kato's inequality via (2.7). The theorem is not claimed uniformly in
   $\lambda\downarrow0$, nor for $\lambda<0$.
3. **Free case.** $V=0$ corresponds to deleting $\lambda|x|^2$ from the action; the same
   proof works (with $W^{(h)}_\eta=e^{-\eta|x|^2}$), and reduces to the free fractional
   Fresnel construction. We make no new claim for $V=0$.
4. **Sign of $T$.** Theorem 0.1 holds for both signs of $T$; Lemma 4.1 handles
   $T<0$ by replacing $H$ with $-H$ and $F$ with $\widetilde F(r)=F(-r)$.

---

## 6. Relation to archived work, scope and limitations

### 6.1 Archived inputs (context only; not re-proved)

* **Volume I, Part II (`smy3ieoz7/m6`)** proved the imaginary-time Feynman--Kac
  representation and the no-positive-measure obstruction in real time, and listed
  "general potentials in real time" as an open point for oscillatory/Fresnel analysis.
* **Volume III, `smy54xc8w/m8`** constructed the free phase-space Fresnel integral and
  finite cylinder insertions by Schwartz potentials, and explicitly left out a
  real-time oscillatory path integral for a nontrivial potential.
* **Volume IV, `smy56e487/m7`** proved Theorem 0.1 for real $V\in\mathcal S(\mathbb R^d)$
  (in particular all real $C_c^\infty$ and Gaussian potentials). Its
  "Scope and limitations" states explicitly: "It does not cover unbounded confining
  potentials such as $V(x)=|x|^2$ or singular potentials; those require additional
  form-domain/Trotter analysis and are not claimed here."
  The present report supplies exactly the quadratic confining case.

### 6.2 New content of this report

* **Momentum-space essential self-adjointness (Lemma 2.1)** for the quadratic
  fractional Hamiltonian, including the proof that $\mathcal S$ is a core and that the
  operator agrees with the Friedrichs extension of the form (2.3). This uses a
  self-contained Kato-inequality/subharmonic argument in momentum space.
* **Finite-slice Fresnel identity with quadratic confinement (Lemma 3.1):** instead of
  expanding $e^{-ihV}=1+\varphi_h$ in Schwartz functions (impossible for unbounded
  $V$), the proof uses the complex Gaussian $W_\eta^{(h)}\in\mathcal S$ and the Fourier
  cutoff $B_\delta$; this yields the exact identity (3.1) and the iterated limit (3.2).
* **Strong Trotter limit (Lemma 4.1):** replaces the $H^{2\alpha}$ telescoping proof of
  `smy56e487/m7` (which fails for quadratic $V$) by the Chernoff product formula on the
  core $\mathcal S$, using $F'(0)u=-iHu$ for $u\in\mathcal S$.
* **Numerical verification** in `verify.py`/`verify_output.txt`.

### 6.3 Scope and limitations

* **Potential class.** Only $V(x)=\lambda|x|^2$ with $\lambda>0$ is covered. General
  anisotropic positive-definite quadratic forms, quartic or higher polynomial confining
  potentials, singular potentials (e.g. Coulomb, delta), and time-dependent potentials
  are not claimed.
* **Order of limits.** The result is the iterated limit
  $\lim_{N\to\infty}\lim_{\delta\downarrow0}\lim_{\eta\downarrow0}$ in (0.4). We do
  not claim that $N$ and $\delta,\eta$ can be interchanged or that a single unrestricted
  limit exists. Each finite-dimensional integral is absolutely convergent only for
  fixed $\delta,\eta>0$ in the displayed regularization.
* **Type of object.** The limit is a distributional/Fresnel pairing identified with the
  unitary propagator, not a countably additive path-space measure. The archived
  no-positive-measure and no-finite-complex-measure obstructions remain in force and
  are not contradicted.
* **No claim of positive-measure or complex-measure path representation.**
* **No literature-priority claim.** Classical ingredients are standard (Fourier
  analysis, Kato's inequality, elliptic regularity, Chernoff's product formula); the
  adaptation to the quadratic confined fractional Fresnel integral is the content of
  this report.

---

## 7. Numerical verification

The deterministic script `verify.py` (Python 3, NumPy/SciPy, no randomness) produces
`verify_output.txt`, ending in `ALL CHECKS PASSED`. Numerical evidence is only used to
check normalizations, signs and convergence rates; it is not a substitute for the
proofs above.

The script checks:

1. **Complex Gaussian Fourier formula** underlying (3.4), against direct quadrature.
2. **Finite-slice identity (3.1)** for $N=1,2$ and $\alpha=2$ (spectral FFT grid versus
   independent composite Gauss--Legendre momentum quadrature), at very high accuracy.
   The same check for $\alpha=1.5$ shows convergence of the periodic spectral
   approximation to the line quadrature as the box size $L$ grows, with the residual
   difference decreasing in $L$.
3. **Regularization convergence** in (3.2) for $N=1$, $\alpha=1.5$: errors relative to
   the exact $\delta=\eta=0$ oscillatory integral decrease monotonically as
   $\eta=\delta$ decreases from $10^{-1}$ to $3\times10^{-3}$.
4. **Trotter convergence (Lemma 4.1)** in a Fourier spectral truncation for
   $\alpha=1.5$ and $\alpha=2$ with $V(x)=x^2$: the error decreases and the first-order
   ratio $\approx2$ is checked.
5. **Harmonic oscillator eigenvalues** for $\alpha=2$: the first six eigenvalues of the
   truncated spectral model reproduce $1,3,5,7,9,11$ to high accuracy, checking the
   quadratic-potential normalization.

---

## 8. Files

* `report.md` — this report (statement, proofs, scope, relation to archives).
* `sources.md` — separation of classical, archived and new material.
* `verify.py` — deterministic verification script.
* `verify_output.txt` — saved output, ending in `ALL CHECKS PASSED`.
