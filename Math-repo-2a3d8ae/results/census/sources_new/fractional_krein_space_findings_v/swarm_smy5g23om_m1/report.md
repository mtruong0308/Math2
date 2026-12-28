# Complete inertia classification of the mixed-order fractional work form (Hermitian part of the Riemann–Liouville integral) for order gaps $0<\alpha\le 3$, with the sharp rank-one mean threshold

**Member:** `m1` — **swarm:** `smy5g23om` — **direction:** `d10`.

**Status.** Complete, self-contained proofs of Theorems 1–3 and the Corollary below for
all $T>0$ and all order gaps $0<\alpha\le 3$; explicit constants; endpoint/radical
statements; deterministic symbolic and numerical verification in `verify.py` whose
saved output `verify_output.txt` ends in `ALL CHECKS PASSED` (52 checks, 0 failed).
No literature-priority claim is made. Archived inputs, classical tools and new
material are separated in §5 and in `sources.md`.

---

## 1. Setting and main theorems

### 1.1 The Hermitian part of the Riemann–Liouville integral

Fix $T>0$. For $\alpha>0$ let $I_{0+}^{\alpha}$ and $I_{T-}^{\alpha}$ be the
left/right Riemann–Liouville fractional integrals on $L^2(0,T)$,
$$
(I_{0+}^{\alpha}f)(x)=\frac1{\Gamma(\alpha)}\int_0^x (x-y)^{\alpha-1}f(y)\,dy,
\qquad
(I_{T-}^{\alpha}f)(x)=\frac1{\Gamma(\alpha)}\int_x^T (y-x)^{\alpha-1}f(y)\,dy .
\tag{1.1}
$$
The Hermitian (symmetric) part of $I_{0+}^{\alpha}$ is
$$
H_\alpha:=\tfrac12\bigl(I_{0+}^{\alpha}+I_{T-}^{\alpha}\bigr),
\qquad
(H_\alpha f)(x)=\frac{1}{2\Gamma(\alpha)}\int_0^T |x-y|^{\alpha-1}f(y)\,dy .
\tag{1.2}
$$
We consider the real symmetric bounded quadratic form on $L^2(0,T)$
$$
Q_\alpha(f):=\langle f,I_{0+}^{\alpha}f\rangle_{L^2(0,T)}
=\langle f,H_\alpha f\rangle_{L^2(0,T)}
=\frac{1}{2\Gamma(\alpha)}\int_0^T\!\!\int_0^T |x-y|^{\alpha-1}f(x)f(y)\,dx\,dy .
\tag{1.3}
$$
(The second identity is the symmetrisation of $\iint_{y<x}$; see (1.4).)
For a real symmetric bounded form $b$ on a real Hilbert space write
$$
\kappa_\pm(b):=\sup\{\dim V:\ V\subset H,\ \pm b(v,v)>0\ \text{for all } v\in V\setminus\{0\}\},
\qquad
\operatorname{rad}(b):=\{v:\ b(v,w)=0\ \forall w\in H\}.
\tag{1.4}
$$
A direct computation of the iterated triangle integral gives
$$
\langle f,I_{0+}^{\alpha}f\rangle
=\frac1{\Gamma(\alpha)}\int_0^T\!\!\int_0^x (x-y)^{\alpha-1}f(x)f(y)\,dy\,dx
=\frac{1}{2\Gamma(\alpha)}\int_0^T\!\!\int_0^T|x-y|^{\alpha-1}f(x)f(y)\,dx\,dy .
\tag{1.5}
$$

**Lemma 1.1 (boundedness and compactness).** For every $\alpha\in(0,3]$ the operator
$H_\alpha$ is Hilbert–Schmidt on $L^2(0,T)$; hence $Q_\alpha$ is a bounded symmetric
form and $H_\alpha$ is compact.

*Proof.* If $\alpha\ge 1$ the kernel $|x-y|^{\alpha-1}/(2\Gamma(\alpha))$ is continuous
on $[0,T]^2$; if $0<\alpha<1$, then $\iint_{[0,T]^2}|x-y|^{2\alpha-2}dx\,dy
=2T^{2\alpha}/(2\alpha(2\alpha-1))<\infty$ because $2\alpha-1>-1$. $\square$

### 1.2 The mixed-order fractional work form

Let $0<\beta_1<\beta_2$ and put $\alpha:=\beta_2-\beta_1$. Let
$D_{0+}^{\beta}$ denote the Riemann–Liouville derivative (the inverse of
$I_{0+}^{\beta}$ on its range) and let
$$
X_{\beta_2}:=I_{0+}^{\beta_2}\bigl(L^2(0,T)\bigr)\subset L^2(0,T)
$$
be equipped with the norm $\|v\|_{X}:=\|D_{0+}^{\beta_2}v\|_{L^2}$ (so that
$v\mapsto g:=D_{0+}^{\beta_2}v$ is an isometry $X_{\beta_2}\to L^2(0,T)$). For
$v\in X_{\beta_2}$ define the **mixed-order work form**
$$
B_{\beta_1,\beta_2}(v):=\int_0^T (D_{0+}^{\beta_1}v)(t)\,(D_{0+}^{\beta_2}v)(t)\,dt .
\tag{1.6}
$$
Since $v=I_{0+}^{\beta_2}g$ and $I_{0+}^{\beta_1}I_{0+}^{\alpha}=I_{0+}^{\beta_2}$,
$D_{0+}^{\beta_1}v=D_{0+}^{\beta_1}I_{0+}^{\beta_1}I_{0+}^{\alpha}g=I_{0+}^{\alpha}g$,
hence
$$
B_{\beta_1,\beta_2}(v)=\langle I_{0+}^{\alpha}g,g\rangle=Q_\alpha(g),
\qquad g=D_{0+}^{\beta_2}v .
\tag{1.7}
$$
Thus $B_{\beta_1,\beta_2}$ on $X_{\beta_2}$ is isometric to $Q_\alpha$ on
$L^2(0,T)$; its inertia triple $(\kappa_+,\kappa_-,\operatorname{rad})$ equals the one
of Theorem 1.1 below. A Caputo version is Corollary 1.5.

### 1.3 Main theorem: complete inertia trichotomy for $0<\alpha\le 3$

**Theorem 1.1 (complete inertia classification).** Let $T>0$ and $0<\alpha\le 3$.
For the bounded symmetric form $Q_\alpha$ on $L^2(0,T)$ the following holds.

1. **$0<\alpha<1$ (positive definite).** $Q_\alpha(f)>0$ for every $f\ne0$. Hence
   $$
   \kappa_+(Q_\alpha)=\infty,\qquad \kappa_-(Q_\alpha)=0,\qquad \operatorname{rad}(Q_\alpha)=\{0\},
   $$
   and explicitly, with $\hat f(\xi):=\int_0^T f(x)e^{i\xi x}dx$ (the Fourier
   transform of the zero extension of $f$),
   $$
   Q_\alpha(f)=\frac{\cos(\pi\alpha/2)}{2\pi}\int_{\mathbb R}|\xi|^{-\alpha}\,|\hat f(\xi)|^2\,d\xi .
   \tag{1.8}
   $$

2. **$\alpha=1$ (rank one).** $Q_1(f)=\frac12\bigl(\int_0^T f\bigr)^2$. Hence
   $$
   \kappa_+(Q_1)=1,\qquad \kappa_-(Q_1)=0,\qquad
   \operatorname{rad}(Q_1)=\Bigl\{f\in L^2(0,T):\ \int_0^T f=0\Bigr\}
   $$
   (a hyperplane).

3. **$1<\alpha<3$ (one positive, infinitely many negative squares).**
   $Q_\alpha(f)<0$ for every $f\ne0$ with $\int_0^T f=0$, and $Q_\alpha(1)>0$. Hence
   $$
   \kappa_+(Q_\alpha)=1,\qquad \kappa_-(Q_\alpha)=\infty,\qquad \operatorname{rad}(Q_\alpha)=\{0\}.
   $$
   Explicitly, with $\beta:=\alpha-1\in(0,2)$ and
   $C_\beta:=\dfrac{2\Gamma(1+\beta)\sin(\pi\beta/2)}{\pi}>0$,
   $$
   Q_\alpha(f)=\frac{C_\beta}{2\Gamma(\alpha)}\int_0^\infty t^{-1-\beta}
   \left[\Bigl(\int_0^T f\Bigr)^2-|\hat f(t)|^2\right]dt ,
   \tag{1.9}
   $$
   so that $Q_\alpha(f)=-\dfrac{C_\beta}{2\Gamma(\alpha)}\displaystyle\int_0^\infty
   t^{-1-\beta}|\hat f(t)|^2\,dt<0$ whenever $\int_0^T f=0$ and $f\ne0$.

4. **$\alpha=3$ (finite rank three, signature $(1,2)$).** With the moments
   $m_j:=m_j(f):=\int_0^T x^jf(x)\,dx$,
   $$
   Q_3(f)=\tfrac12\bigl(m_0m_2-m_1^2\bigr).
   \tag{1.10}
   $$
   Hence
   $$
   \kappa_+(Q_3)=1,\qquad \kappa_-(Q_3)=2,\qquad
   \operatorname{rad}(Q_3)=\bigl\{f\in L^2(0,T):\ m_0=m_1=m_2=0\bigr\}
   $$
   (infinite-dimensional, codimension $3$); under $m_0=u+v$, $m_2=u-v$, $m_1=w$ one has
   $Q_3=\frac12(u^2-v^2-w^2)$, so the induced nondegenerate form on
   $L^2(0,T)/\operatorname{rad}(Q_3)\cong\mathbb R^3$ has signature $(1,2)$, i.e. it is
   the Pontryagin space $\Pi_2$.

In every case the explicit value on constants is
$$
Q_\alpha(1)=\frac{T^{\alpha+1}}{\Gamma(\alpha)\,\alpha\,(\alpha+1)}>0\qquad(\alpha>0).
\tag{1.11}
$$

**Remark 1.2 (Krein-space reading).** For $0<\alpha<1$ the completion is a Hilbert
space with positive metric; for $\alpha=1$ the form is degenerate with a hyperplane
radical and a one-dimensional positive quotient; for $1<\alpha<3$ the form has exactly
one positive square and infinitely many negative squares (a Krein form whose negative
index is infinite and whose positive index is $1$); at $\alpha=3$ the form descends to
a genuine three-dimensional Pontryagin space $\Pi_2$. The value $\alpha=1$ and
$\alpha=3$ are the degeneration (radical) endpoints.

### 1.4 The critical case $\alpha=2$: exact positive eigenvalue and spectrum

**Theorem 1.3 ($\alpha=2$).** Let $z_*$ be the unique positive solution of
$$
z\tanh z=1,\qquad z_*=1.1996786402577338\ldots,
\tag{1.12}
$$
and put $k_*:=2z_*/T$, $f_*(x):=\cosh\bigl(k_*(x-T/2)\bigr)$,
$\lambda_+:=\dfrac{T^2}{4z_*^2}=\dfrac1{k_*^2}$. Then:

(a) $H_2f_*=\lambda_+f_*$ and $Q_2(f)=\lambda_+\|f\|^2$ for $f=f_*$; moreover
$$
Q_2(f)\le\lambda_+\|f\|_{L^2}^2\qquad\text{for all }f\in L^2(0,T),
\tag{1.13}
$$
with equality if and only if $f\in\mathbb R f_*$; thus $\|H_2\|=\lambda_+$ and
$\lambda_+=\sup_{f\ne0}Q_2(f)/\|f\|^2$.

(b) The spectrum of the compact self-adjoint operator $H_2$ is exactly
$$
\sigma(H_2)=\{\lambda_+\}\ \cup\ \Bigl\{-\frac{T^2}{(2j+1)^2\pi^2}:\ j\ge 0\Bigr\}
\ \cup\ \Bigl\{-\frac{T^2}{4\zeta_j^2}:\ j\ge 0\Bigr\}\ \cup\ \{0\},
\tag{1.14}
$$
where $\zeta_0=2.7983860457\ldots,\ \zeta_1=6.1212504669\ldots$ are the positive
solutions of $z\tan z=-1$ (exactly one in each interval
$\bigl((j+\tfrac12)\pi,(j+1)\pi\bigr)$). All eigenvalues are simple,
$$
\lambda_+=\frac{T^2}{4z_*^2}\approx0.1737041345\,T^2\ >\ \frac{T^2}{\pi^2}\approx0.1013211836\,T^2\ \ge\ |\lambda|\quad(\lambda\in\sigma(H_2)\setminus\{\lambda_+\}),
\tag{1.15}
$$
the odd family in (1.14) has eigenfunctions $\sin\bigl((2j+1)\pi(x-T/2)/T\bigr)$, the
even negative family $\cos\bigl(2\zeta_j(x-T/2)/T\bigr)$, and the orthonormalised
eigenfunctions form an orthonormal basis of $L^2(0,T)$.

### 1.5 Sharp rank-one mean threshold for $1<\alpha<2$

For $1<\alpha<2$ and $\lambda\in\mathbb R$ define the rank-one perturbation
$$
Q_{\alpha,\lambda}(f):=Q_\alpha(f)-\lambda\Bigl(\int_0^T f\Bigr)^2,
\tag{1.16}
$$
and put
$$
C_\alpha:=\frac{\pi\,\Gamma(2-\alpha)\,T^{\alpha-1}}
{2\,\Gamma(\alpha)\,\sin(\pi\alpha/2)\,\Gamma(1-\alpha/2)^2}
=\frac{\pi}{2\,\Gamma(\alpha)\sin(\pi\alpha/2)\,T^{1-\alpha}\,
B(1-\alpha/2,1-\alpha/2)}>0 .
\tag{1.17}
$$
(The two expressions are equal by $\Gamma(2-\alpha)=(1-\alpha)\Gamma(1-\alpha)$ and
$\Gamma(\alpha)\Gamma(1-\alpha)=\pi/\sin(\pi\alpha)$.)

**Theorem 1.4 (sharp threshold).** Let $T>0$ and $1<\alpha<2$. Then:

(a) **Sharp inequality.**
$$
Q_\alpha(f)\le C_\alpha\Bigl(\int_0^T f\Bigr)^2\qquad\text{for all }f\in L^2(0,T).
\tag{1.18}
$$
The constant $C_\alpha$ is optimal:
$$
C_\alpha=\sup_{f\in L^2(0,T),\ f\ne0}\frac{Q_\alpha(f)}{\bigl(\int_0^Tf\bigr)^2},
\tag{1.19}
$$
the supremum is not attained in $L^2(0,T)$, and it is approached by
$f_\varepsilon:=\varphi_0\,\mathbf 1_{[\varepsilon,T-\varepsilon]}$ where
$\varphi_0(y):=\bigl[y(T-y)\bigr]^{-\alpha/2}\in L^1(0,T)\setminus L^2(0,T)$:
$$
\lim_{\varepsilon\downarrow0}\frac{Q_\alpha(f_\varepsilon)}
{\bigl(\int_0^Tf_\varepsilon\bigr)^2}=C_\alpha .
\tag{1.20}
$$

(b) If $\lambda\ge C_\alpha$, then $Q_{\alpha,\lambda}(f)<0$ for every $f\ne0$; hence
$$
\kappa_+(Q_{\alpha,\lambda})=0,\qquad \kappa_-(Q_{\alpha,\lambda})=\infty,\qquad
\operatorname{rad}(Q_{\alpha,\lambda})=\{0\}.
$$

(c) If $\lambda<C_\alpha$, then
$$
\kappa_+(Q_{\alpha,\lambda})=1,\qquad \kappa_-(Q_{\alpha,\lambda})=\infty,\qquad
\operatorname{rad}(Q_{\alpha,\lambda})=\{0\}.
$$

Thus $\lambda=C_\alpha$ is the exact value at which the unique positive square of
$Q_\alpha$ is annihilated by the rank-one negative mean term: for $\lambda<C_\alpha$
the form is indefinite with one positive square, for $\lambda\ge C_\alpha$ it is
strictly negative definite.

### 1.6 Caputo mixed-order work form (corollary)

**Corollary 1.5.** Let $0<\beta_1<\beta_2$, $\alpha=\beta_2-\beta_1\in(0,3]$ and
$n:=\lceil\beta_2\rceil$. On $V_n:=\{v\in H^n(0,T):\ v^{(k)}(0)=0,\ 0\le k<n\}=I_{0+}^n(L^2(0,T))$
the Caputo derivatives coincide with the Riemann–Liouville derivatives
(${}^CD_{0+}^{\beta_j}v=D_{0+}^{\beta_j}v$) and
$$
\int_0^T \bigl({}^CD_{0+}^{\beta_1}v\bigr)(t)\,\bigl({}^CD_{0+}^{\beta_2}v\bigr)(t)\,dt
=Q_\alpha(g),\qquad g:={}^CD_{0+}^{\beta_2}v,
\tag{1.21}
$$
where $g$ ranges over the dense subspace $I_{0+}^{n-\beta_2}(L^2(0,T))\subset L^2(0,T)$.
Since the inertia triple of a bounded symmetric form is unchanged upon restriction to a
dense subspace (Lemma 2.7), the Caputo mixed-order work form on $V_n$ has exactly the
inertia triple of Theorem 1.1. In particular it is positive definite for
$0<\alpha<1$, has $(1,0)$ plus a codimension-one radical at $\alpha=1$, has
$(\kappa_+,\kappa_-)=(1,\infty)$ for $1<\alpha<3$, and descends to $\Pi_2$ at
$\alpha=3$.

---

## 2. Proofs

Throughout, functions on $(0,T)$ are extended by $0$ to $\mathbb R$, and
$\hat f(t):=\int_0^T f(x)e^{itx}\,dx$ denotes the (sign-convention) Fourier transform.
Write $\|f\|_2:=\|f\|_{L^2(0,T)}$ and $\langle\cdot,\cdot\rangle=\langle\cdot,\cdot\rangle_{L^2}$.

### 2.1 Auxiliary lemmas

**Lemma 2.1 (Poisson mixture and Plancherel; $0<\alpha<1$).**
For $0<\alpha<1$ and $x\ne0$,
$$
|x|^{\alpha-1}=2\cos(\pi\alpha/2)\int_0^\infty y^{\alpha-1}P_y(x)\,dy,
\qquad P_y(x):=\frac1\pi\,\frac{y}{x^2+y^2}.
\tag{2.1}
$$
Consequently, for every $f\in L^2(0,T)$,
$$
Q_\alpha(f)=\frac{\cos(\pi\alpha/2)}{2\pi}\int_{\mathbb R}|\xi|^{-\alpha}|\hat f(\xi)|^2\,d\xi ,
\tag{2.2}
$$
in particular $Q_\alpha(f)>0$ for $f\ne0$.

*Proof.* Substituting $y=|x|u$ gives
$\int_0^\infty y^{\alpha-1}P_y(x)dy=\frac{|x|^{\alpha-1}}{\pi}\int_0^\infty\frac{u^\alpha}{1+u^2}du$,
and substituting $v=u^2$ gives
$\int_0^\infty\frac{u^\alpha}{1+u^2}du=\frac12 B\bigl(\frac{\alpha+1}2,\frac{1-\alpha}2\bigr)
=\frac{\pi}{2\cos(\pi\alpha/2)}$, which yields (2.1). Since
$\widehat{P_y}(\xi)=e^{-y|\xi|}$ and $\widehat{P_y*f}=e^{-y|\xi|}\hat f$, Plancherel gives
$\langle f,P_y*f\rangle=\frac1{2\pi}\int_{\mathbb R}e^{-y|\xi|}|\hat f(\xi)|^2d\xi\ge0$.
Truncating the $y$-integral at $R$ and using Fubini (the truncated kernel
$2\cos(\pi\alpha/2)\int_0^R y^{\alpha-1}P_y(x)dy$ lies between $0$ and $|x|^{\alpha-1}$,
because $\cos(\pi\alpha/2)>0$ and (2.1) holds), and then letting $R\to\infty$ by
dominated convergence (dominated by
$|x-y|^{\alpha-1}|f(x)f(y)|\in L^1([0,T]^2)$), we obtain from (1.3) and (2.1)
$$
Q_\alpha(f)=\frac{2\cos(\pi\alpha/2)}{2\Gamma(\alpha)}\int_0^\infty y^{\alpha-1}
\frac1{2\pi}\Bigl(\int_{\mathbb R}e^{-y|\xi|}|\hat f(\xi)|^2d\xi\Bigr)dy
=\frac{\cos(\pi\alpha/2)}{2\pi\Gamma(\alpha)}\int_{\mathbb R}|\hat f(\xi)|^2
\Gamma(\alpha)|\xi|^{-\alpha}\,d\xi ,
$$
which is (2.2). For $f\ne0$ we have $\hat f\not\equiv0$ (Lemma 2.3), $|\xi|^{-\alpha}>0$
a.e., and $\cos(\pi\alpha/2)>0$, so $Q_\alpha(f)>0$. $\square$

**Lemma 2.2 (Lévy–Khintchine representation and sign lemma; $1<\alpha<3$).**
Let $0<\beta<2$ and $x\in\mathbb R$. Then
$$
|x|^\beta=C_\beta\int_0^\infty\bigl(1-\cos(tx)\bigr)t^{-1-\beta}\,dt,
\qquad C_\beta:=\frac{2\Gamma(1+\beta)\sin(\pi\beta/2)}{\pi}>0 .
\tag{2.3}
$$
For $\alpha\in(1,3)$, $\beta=\alpha-1\in(0,2)$, and every $f\in L^2(0,T)$,
$$
Q_\alpha(f)=\frac{C_\beta}{2\Gamma(\alpha)}\int_0^\infty t^{-1-\beta}
\left[\Bigl(\int_0^T f\Bigr)^2-|\hat f(t)|^2\right]dt .
\tag{2.4}
$$
In particular $Q_\alpha(f)<0$ for every $f\ne0$ with $\int_0^Tf=0$.

*Proof.* Substituting $s=tx$ in (2.3) reduces it to
$\int_0^\infty(1-\cos s)s^{-1-\beta}ds=\pi/(2\Gamma(1+\beta)\sin(\pi\beta/2))$. Integration
by parts gives $\int_0^\infty(1-\cos s)s^{-1-\beta}ds
=\frac1\beta\int_0^\infty\sin s\,s^{-\beta}ds
=\frac1\beta\Gamma(1-\beta)\cos(\pi\beta/2)$ (the Mellin integral
$\int_0^\infty s^{\nu-1}\sin s\,ds=\Gamma(\nu)\sin(\pi\nu/2)$ with $\nu=1-\beta\in(-1,1)$);
the two expressions agree by $\Gamma(1-\beta)\Gamma(\beta)=\pi/\sin(\pi\beta)$ and
$\sin(\pi\beta)=2\sin(\pi\beta/2)\cos(\pi\beta/2)$.

For (2.4): write the right-hand side of (2.3) with $x-y$ and integrate against
$f(x)f(y)$. Since $\int_0^\infty t^{-1-\beta}(1-\cos(t(x-y)))dt=C_\beta^{-1}|x-y|^\beta$
and $|x-y|^\beta\le T^\beta$, Fubini's theorem applies:
$\iiint |f(x)f(y)|t^{-1-\beta}(1-\cos(t(x-y)))<\infty$. Using
$\iint\cos(t(x-y))f(x)f(y)\,dx\,dy=|\hat f(t)|^2$ and
$\iint f(x)f(y)=(\int f)^2$, we get (2.4). If $\int f=0$ then
$Q_\alpha(f)=-\frac{C_\beta}{2\Gamma(\alpha)}\int_0^\infty t^{-1-\beta}|\hat f(t)|^2dt\le0$,
and the integral is finite (near $t=0$ use $\hat f(t)=O(t)$ from $\int f=0$ and $\beta<2$;
at infinity use $\hat f\in L^2$ and $t^{-1-\beta}\in L^2$ on $[1,\infty)$) and strictly
positive because $\hat f\not\equiv0$ (Lemma 2.3). $\square$

**Lemma 2.3 (nonvanishing of the Fourier transform).** If $f\in L^2(0,T)$ and $f\ne0$,
then $\hat f\not\equiv0$ on $(0,\infty)$. If moreover $\int_0^Tf=0$, then
$\hat f(t)=O(t)$ as $t\to0$.

*Proof.* $\hat f$ is the Fourier transform of $f\mathbf 1_{(0,T)}\in L^1\cap L^2(\mathbb R)$,
so $\hat f\equiv0$ would force $f\mathbf 1_{(0,T)}=0$ in $L^2(\mathbb R)$. The
$O(t)$-statement follows from $\hat f(t)=\int_0^Tf(x)(e^{itx}-1)dx$ and
$|e^{itx}-1|\le t|x|$. $\square$

**Lemma 2.4 (Riesz equilibrium identity; $0<\alpha<2$).** For $0<\alpha<2$, $T>0$ and
every $x\in(0,T)$,
$$
\int_0^T|x-y|^{\alpha-1}\bigl[y(T-y)\bigr]^{-\alpha/2}\,dy=\frac{\pi}{\sin(\pi\alpha/2)} .
\tag{2.5}
$$
Equivalently, with
$$
\varphi_0(y):=\bigl[y(T-y)\bigr]^{-\alpha/2}\in L^1(0,T),\qquad
c_\alpha:=\frac{\pi}{2\Gamma(\alpha)\sin(\pi\alpha/2)}>0,
\tag{2.6}
$$
one has $H_\alpha\varphi_0=c_\alpha\,\mathbf 1$ on $(0,T)$.

*Proof.* The left side of (2.5) is invariant under $y\mapsto Ty$, $x\mapsto Tx$, so we
may take $T=1$; write $s=x\in(0,1)$ and split
$\int_0^1=\int_0^s+\int_s^1=:A(s)+B(s)$.
In $A$ substitute $y=xu$; in $B$ substitute $y=1-(1-x)u$. With
$$
Q(z):={}_2F_1\!\Bigl(\frac\alpha2,1-\frac\alpha2;1+\frac\alpha2;z\Bigr),\qquad
f(z):=z^{\alpha/2}Q(z),
\tag{2.7}
$$
the standard Euler integral representation
$\int_0^1(1-u)^{\alpha-1}u^{-\alpha/2}(1-zu)^{-\alpha/2}du
=B(1-\alpha/2,\alpha)\,Q(z)$ (valid for $|z|<1$) gives
$$
A(s)=B(1-\alpha/2,\alpha)\,f(s),\qquad
B(s)=B(1-\alpha/2,\alpha)\,f(1-s).
\tag{2.8}
$$
Next, $Q$ satisfies the hypergeometric equation
$z(1-z)Q''+[1+\alpha/2-2z]Q'-\frac\alpha2(1-\frac\alpha2)Q=0$, and substituting
$Q=z^{-\alpha/2}f$ into it gives
$$
z(1-z)f''+(1-\alpha/2)(1-2z)f'=0 \qquad(0<z<1).
\tag{2.9}
$$
(The equivalence is the algebraic identity verified symbolically as check A4a.)
The general solution of (2.9) on $(0,1)$ is $c_1+c_2\mathcal H(z)$ with
$\mathcal H(z):=\int_0^z[t(1-t)]^{\alpha/2-1}dt$ and $\mathcal H(1)\in(0,\infty]$
(finite: $\alpha/2-1>-1$). Since $f(z)=z^{\alpha/2}Q(z)\to0$ as $z\downarrow0$, we get
$c_1=0$; since $f(z)\to f(1^-)=Q(1)$ as $z\uparrow1$ (Gauss's summation theorem,
$c-a-b=\alpha/2>0$),
$$
f(1^-)=Q(1)=\frac{\Gamma(1+\alpha/2)\Gamma(\alpha/2)}{\Gamma(\alpha)},
\qquad\text{hence}\qquad
f(z)=f(1)\,\frac{\mathcal H(z)}{\mathcal H(1)} .
\tag{2.10}
$$
The equation (2.9) is invariant under $z\mapsto1-z$, so $z\mapsto f(1-z)$ is also a
solution, of the same form $c_1'+c_2'\mathcal H(z)$. Its limits $f(1-z)\to f(1)$ as
$z\downarrow0$ and $f(1-z)\to0$ as $z\uparrow1$ give $c_1'=f(1)$, $c_2'\mathcal H(1)=-f(1)$,
i.e. $f(1-z)=f(1)\bigl(1-\mathcal H(z)/\mathcal H(1)\bigr)$. Adding,
$$
f(z)+f(1-z)=f(1)\qquad(0<z<1).
\tag{2.11}
$$
By (2.8) and $\Gamma$-identities,
$$
A(s)+B(s)=B(1-\alpha/2,\alpha)f(1)
=\frac{\Gamma(1-\alpha/2)\Gamma(\alpha)}{\Gamma(1+\alpha/2)}\cdot
\frac{\Gamma(1+\alpha/2)\Gamma(\alpha/2)}{\Gamma(\alpha)}
=\Gamma(1-\alpha/2)\Gamma(\alpha/2)=\frac{\pi}{\sin(\pi\alpha/2)} .
$$
This is (2.5); the last assertion is its restatement in the form (1.2). $\square$

**Lemma 2.5 (trivial radical for $1<\alpha<3$).** Let $1<\alpha<3$ and $f\in L^2(0,T)$
with $H_\alpha f=0$. Then $f=0$.

*Proof.* The identity $H_\alpha f=0$ reads
$F(x):=\int_0^T|x-y|^{\alpha-1}f(y)dy=0$ for a.e. $x\in(0,T)$; $F$ is continuous on
$[0,T]$ (for $\alpha>1$ the kernel is bounded), hence $F\equiv0$ on $(0,T)$.

*Case $1<\alpha<2$.* For $\varepsilon\in(0,T/2)$ let
$h_\varepsilon:=\varphi_0\mathbf 1_{[\varepsilon,T-\varepsilon]}\in L^2(0,T)$ with
$\varphi_0$ from (2.6). Since $H_\alpha$ is bounded and symmetric and $H_\alpha f=0$,
$$
0=\langle h_\varepsilon,H_\alpha f\rangle=\langle H_\alpha h_\varepsilon,f\rangle .
\tag{2.12}
$$
By dominated convergence, $H_\alpha h_\varepsilon(x)\to H_\alpha\varphi_0(x)=c_\alpha$
uniformly in $x\in(0,T)$ as $\varepsilon\downarrow0$ (the domination
$|x-y|^{\alpha-1}\le T^{\alpha-1}$ is uniform and $\varphi_0\in L^1(0,T)$). Since
$f\in L^1(0,T)$, (2.12) gives $c_\alpha\int_0^Tf=0$, i.e. $\int_0^Tf=0$. Now
$0=Q_\alpha(f)$ by $H_\alpha f=0$, while Lemma 2.2 gives $Q_\alpha(f)<0$ unless $f=0$.
Hence $f=0$.

*Case $\alpha=2$.* $F(x)=\int_0^T|x-y|f(y)dy\equiv0$ yields, differentiating once
(justified by dominated convergence, $|x-y|^0\in L^1$),
$0=F'(x)=\int_0^T\operatorname{sgn}(x-y)f(y)dy=2\int_0^xf-\int_0^Tf$ for a.e. $x$, hence
$f=0$ (as a function: $\int_0^xf$ is constant).

*Case $2<\alpha<3$.* Here $|x-y|^{\alpha-2}$ and $|x-y|^{\alpha-3}$ are integrable
kernels ($\alpha-3>-1$), so differentiating twice under the integral gives
$0=F''(x)=(\alpha-1)(\alpha-2)\int_0^T|x-y|^{\alpha-3}f(y)dy$ for all $x\in(0,T)$.
The exponent $\alpha-3\in(-1,0)$ corresponds to the case $0<\alpha'<1$ with
$\alpha':=\alpha-2$: by (2.2) the operator with kernel $|x-y|^{\alpha'-1}$ has
$\langle f,K_{\alpha'}f\rangle=\frac{\cos(\pi\alpha'/2)}{2\pi}\int|\xi|^{-\alpha'}|\hat f|^2d\xi>0$
for $f\ne0$, so it is injective; hence $f=0$. $\square$

**Lemma 2.6 (unique continuation of the equilibrium equation; $1<\alpha<2$).** If
$f\in L^1(0,T)$ and $\int_0^T|x-y|^{\alpha-1}f(y)dy=0$ for all $x\in(0,T)$, then $f=0$.

*Proof.* Repeat the argument of Lemma 2.5, case $1<\alpha<2$, for $f\in L^1$: (2.12)
only uses $f\in L^1$; it gives $\int_0^Tf=0$; then $Q_\alpha(f)<0$ for $f\ne0$ by the
$L^1$-version of Lemma 2.2 (whose proof only uses $f\in L^1$: then
$\iint|x-y|^\beta|f(x)f(y)|\le T^\beta\|f\|_1^2<\infty$ and $\hat f$ is entire and
$\not\equiv0$). $\square$

**Lemma 2.7 (dense subspaces).** Let $b$ be a bounded symmetric form on a real Hilbert
space $H$ and $D\subset H$ a dense linear subspace. Then
$\kappa_\pm(b|_D)=\kappa_\pm(b)$ and $\operatorname{rad}(b|_D)=\operatorname{rad}(b)\cap D$.

*Proof.* The radical statement is immediate. A subspace of $D$ on which $b>0$ (or
$<0$) is a subspace of $H$, giving "$\le$". Conversely let $V\subset H$ be
finite-dimensional with $b>0$ on $V\setminus\{0\}$ and let $e_1,\dots,e_m$ be a basis of
$V$; choose $d_i\in D$ with $\|d_i-e_i\|$ small. The Gram matrix
$[b(d_i,d_j)]$ is arbitrarily close to the positive definite matrix $[b(e_i,e_j)]$,
hence is positive definite for small perturbations, so $b>0$ on
$\operatorname{span}\{d_1,\dots,d_m\}$; the infinite-index case follows by taking
$m$ arbitrarily large. $\square$

### 2.2 Proof of Theorem 1.1

**Part 1 ($0<\alpha<1$).** Lemma 2.1 gives $Q_\alpha(f)>0$ for $f\ne0$ together with
(1.8). Hence $\kappa_-=0$, $\operatorname{rad}=\{0\}$, and $\kappa_+=\infty$ because
$L^2(0,T)$ is infinite-dimensional.

**Part 2 ($\alpha=1$).** Directly from (1.5) with $\alpha=1$:
$Q_1(f)=\int_0^Tf(x)\int_0^xf(y)dy\,dx=\frac12(\int_0^Tf)^2$. The rank-one form
$\frac12\langle f,1\rangle^2$ has $\kappa_+=1$, $\kappa_-=0$ and radical $\{1\}^\perp$.

**Part 3 ($1<\alpha<3$).** Lemma 2.2 gives $Q_\alpha(f)<0$ for $f\ne0$ with
$\int_0^Tf=0$ (and (1.9)). Next,
$Q_\alpha(1)=\frac1{2\Gamma(\alpha)}\iint|x-y|^{\alpha-1}dx\,dy
=\frac{T^{\alpha+1}}{\Gamma(\alpha)\alpha(\alpha+1)}>0$ (using
$\iint_{[0,T]^2}|x-y|^{p}=\frac{2T^{p+2}}{(p+1)(p+2)}$ for $p=\alpha-1>0$, for which
$\iint_{[0,T]^2}|x-y|^{p}=2\int_0^T\int_0^x(x-y)^p\,dy\,dx=\frac{2T^{p+2}}{(p+1)(p+2)}$).

*$\kappa_+\le 1$:* if $V\subset L^2(0,T)$ is a linear subspace with
$\dim V\ge2$, then $V\cap\{f:\int f=0\}\ne\{0\}$ (the functional
$f\mapsto\int_0^Tf$ is nonzero on $V$), so $V$ contains a nonzero $f$ with
$Q_\alpha(f)<0$; thus any subspace on which $Q_\alpha>0$ has dimension $\le1$, i.e.
$\kappa_+\le1$. Since $Q_\alpha(1)>0$, $\kappa_+=1$.

*$\kappa_-=\infty$:* the hyperplane $\{f:\int_0^Tf=0\}$ is infinite-dimensional and
$Q_\alpha<0$ on it.

*$\operatorname{rad}=\{0\}$:* Lemma 2.5.

**Part 4 ($\alpha=3$).** Since $\Gamma(3)=2$,
$Q_3(f)=\frac14\iint(x-y)^2f(x)f(y)\,dx\,dy$. Expanding
$(x-y)^2=x^2-2xy+y^2$,
$$
\iint(x-y)^2f(x)f(y)=2m_0m_2-2m_1^2,
\qquad\text{hence}\qquad
Q_3(f)=\tfrac12\bigl(m_0m_2-m_1^2\bigr),
$$
which is (1.10). The map $L^2(0,T)\to\mathbb R^3$, $f\mapsto(m_0,m_1,m_2)$ is bounded
and surjective (its restriction to $\operatorname{span}\{1,x,x^2\}$ has Gram matrix
$\bigl[\frac{T^{i+j+1}}{i+j+1}\bigr]_{i,j=0}^2$, a positive definite Hilbert matrix,
hence invertible). In coordinates $m_0=u+v$, $m_2=u-v$, $m_1=w$ one gets
$Q_3=\frac12(u^2-v^2-w^2)$, whose matrix has eigenvalues $\frac12,-\frac12,-\frac12$:
signature $(1,2)$. The radical is the kernel of the moment map,
$\{f:m_0=m_1=m_2=0\}$, of codimension $3$. $\square$

### 2.3 Proof of Theorem 1.3 ($\alpha=2$)

Here $\Gamma(2)=1$, so $H_2=\frac12K$ where
$(Kf)(x):=\int_0^T|x-y|f(y)dy$. For $f\in L^2(0,T)$, $Kf\in C^1[0,T]$ with
$$
(Kf)'(x)=\int_0^x f-\int_x^Tf=2F(x)-M,\qquad F(x):=\int_0^xf,\quad M:=\int_0^Tf,
\tag{2.13}
$$
and $(Kf)'$ is absolutely continuous with $(Kf)''=2f$ a.e.

**Eigenvalue equation.** Let $H_2f=\lambda f$ with $\lambda\ne0$. Then $Kf=2\lambda f$;
by (2.13), $f$ is $C^1$ with $f'$ absolutely continuous and $2\lambda f''=2f$ a.e.,
i.e. $f''=\lambda^{-1}f$ (with $f''$ continuous, so $f\in C^2$). The kernel of $H_2$ is
$\{0\}$ by Lemma 2.5, so $0$ is not an eigenvalue.

Because the kernel $|x-y|$ is invariant under $x\mapsto T-x$, the eigenspace for a
given $\lambda$ decomposes into even and odd parts about $T/2$.

*Odd eigenfunctions:* $f(x)=A\sin(k(x-T/2))$ with $k^2=-1/\lambda$ (the case $\lambda>0$
gives $f=A\sinh(k(x-T/2))$ and leads to $A=0$ below). For $\lambda>0$, $f''=\lambda^{-1}f$
gives $f=A\sinh(k(x-T/2))$; since $M=0$ and $(Kf)'=2F$,
$2F=2\lambda f'=2\lambda Ak\cosh(k(x-T/2))$ forces (comparing the constant term)
$A\cosh(kT/2)=0$, so $A=0$. For $\lambda<0$, $f=A\sin(k(x-T/2))$; here $M=0$,
$(Kf)'=2F$ and $f'=Ak\cos(k(x-T/2))$; from $F(x)=\frac Ak[\cos(kT/2)-\cos(k(x-T/2))]$
the identity $(Kf)'=2\lambda f'=-\frac{2A}{k}\cos(k(x-T/2))$ becomes
$\frac{2A}{k}\cos(kT/2)=0$, i.e.
$$
\cos(kT/2)=0\iff z:=\frac{kT}{2}=\Bigl(j+\frac12\Bigr)\pi,\quad j\ge0,
\qquad
\lambda=-\frac1{k^2}=-\frac{T^2}{(2j+1)^2\pi^2},
\tag{2.14}
$$
with $f_j(x)=\sin\bigl((2j+1)\pi(x-T/2)/T\bigr)$ (and $Kf_j=2\lambda f_j$ holds
because $Kf_j-2\lambda f_j$ is constant and vanishes at $x=T/2$ by oddness).

*Even eigenfunctions:* $f(x)=A\cosh(k(x-T/2))$ ($\lambda>0$) or
$A\cos(k(x-T/2))$ ($\lambda<0$). For $f=\cosh(k(x-T/2))$, using $M=\frac{2A}{k}\sinh(kT/2)$,
$F(x)=\frac Ak\bigl[\sinh(k(x-T/2))+\sinh(kT/2)\bigr]$ and $f'=Ak\sinh(k(x-T/2))$,
one gets $(Kf)'=2F-M=\frac{2A}{k}\sinh(k(x-T/2))$ and $2\lambda f'=\frac{2A}{k}\sinh(k(x-T/2))$
(consistent with $\lambda=1/k^2$), so $Kf-\frac2{k^2}f$ is a constant $C$; evaluating
at $x=T/2$ gives
$$
C=\frac{T}{k}\sinh\frac{kT}{2}-\frac{2}{k^2}\cosh\frac{kT}{2}
=\frac{T^2}{2z^2}\bigl(z\sinh z-\cosh z\bigr),\qquad z:=\frac{kT}{2}.
\tag{2.15}
$$
Thus $Kf=\frac2{k^2}f$ (i.e. $H_2f=\frac1{k^2}f$) holds iff $z\sinh z=\cosh z$, i.e.
$$
z\tanh z=1 .
\tag{2.16}
$$
The function $z\mapsto z\tanh z$ is strictly increasing on $(0,\infty)$ (derivative
$\tanh z+z\operatorname{sech}^2z>0$) with limits $0$ and $\infty$, so (2.16) has a
unique positive root $z_*$; numerically $z_*=1.1996786402577338\ldots$ and
$z_*<\pi/2$ because $(\pi/2)\tanh(\pi/2)>1$. This gives $\lambda_+=1/k_*^2=T^2/(4z_*^2)$
and $f_*(x)=\cosh(k_*(x-T/2))$, $k_*=2z_*/T$.

For $f=\cos(k(x-T/2))$ ($\lambda=-1/k^2$), the same computation with
$M=\frac{2A}{k}\sin(kT/2)$ and
$F(x)=\frac Ak[\sin(k(x-T/2))+\sin(kT/2)]$ gives $Kf+\frac2{k^2}f\equiv$ const,
whose value at $x=T/2$ is
$\frac{T}{k}\sin\frac{kT}{2}+\frac{2}{k^2}\cos\frac{kT}{2}$; the condition is
$$
z\tan z=-1,\qquad z=\frac{kT}{2}.
\tag{2.17}
$$
On each interval $\bigl((j+\frac12)\pi,(j+1)\pi\bigr)$ the function
$h(z)=z\sin z+\cos z$ satisfies $h((j+\frac12)\pi)=(-1)^j(j+\frac12)\pi$,
$h((j+1)\pi)=(-1)^{j+1}$, and $h'(z)=z\cos z$ has constant sign (since
$\cos$ has no zero in that interval); hence $h$ has exactly one zero there, i.e.
(2.17) has exactly one root $\zeta_j\in((j+\frac12)\pi,(j+1)\pi)$, giving
$\lambda=-T^2/(4\zeta_j^2)$ with eigenfunctions $\cos(2\zeta_j(x-T/2)/T)$.
(On $(j\pi,(j+\frac12)\pi)$, $h(j\pi)=(-1)^j$ and $h((j+\frac12)\pi)=(-1)^j(j+\frac12)\pi$
have the same sign and $h'$ has constant sign, so there are no further roots.)

The list (2.14), (2.16), (2.17) exhausts all nonzero eigenvalues; since $H_2$ is
compact, self-adjoint and injective (Lemma 2.5), its orthonormalised eigenfunctions
form an orthonormal basis of $L^2(0,T)$ and the only remaining spectral point is $0$.
This proves (1.14), the simplicity of every eigenvalue, and the basis assertion.

Finally, all negative eigenvalues satisfy
$|\lambda|=T^2/(4z^2)\le T^2/\pi^2$ with $z\ge\pi/2$ (for (2.14), $z\ge\pi/2$; for
(2.17), $\zeta_j>\pi/2$), while $\lambda_+=T^2/(4z_*^2)>T^2/\pi^2$ because
$z_*<\pi/2$. Hence $\lambda_+=\|H_2\|$ is the largest eigenvalue in modulus and
$$
Q_2(f)=\langle f,H_2f\rangle=\sum_{k}\lambda_k|\langle f,e_k\rangle|^2\le\lambda_+\|f\|_2^2,
$$
with equality iff $f$ is proportional to $f_*$. This proves (a) and (b). $\square$

### 2.4 Proof of Theorem 1.4 (sharp rank-one mean threshold)

Let $1<\alpha<2$; then $\varphi_0(y)=[y(T-y)]^{-\alpha/2}\in L^1(0,T)$ and
$$
\int_0^T\varphi_0(y)\,dy=T^{1-\alpha}B(1-\alpha/2,1-\alpha/2)=:b_\alpha\in(0,\infty),
\qquad H_\alpha\varphi_0=c_\alpha\mathbf 1
\tag{2.18}
$$
by Lemma 2.4. Note $Q_\alpha(\varphi_0)=\langle\varphi_0,H_\alpha\varphi_0\rangle
=c_\alpha b_\alpha$.

**(a) Inequality.** Let $f\in L^2(0,T)$ and set
$\tilde f:=f-\frac{\langle f,1\rangle}{b_\alpha}\varphi_0$. Then
$\tilde f\in L^1(0,T)$ (since $f\in L^2\subset L^1$ and $\varphi_0\in L^1$) and
$\int_0^T\tilde f=0$. By the $L^1$-version of Lemma 2.2 (see Lemma 2.6),
$Q_\alpha(\tilde f)\le0$, with strict inequality unless $\tilde f=0$. Expanding and
using $H_\alpha\varphi_0=c_\alpha\mathbf 1$ and $Q_\alpha(\varphi_0)=c_\alpha b_\alpha$,
$$
Q_\alpha(\tilde f)
=Q_\alpha(f)-2\frac{\langle f,1\rangle}{b_\alpha}\langle f,H_\alpha\varphi_0\rangle
+\frac{\langle f,1\rangle^2}{b_\alpha^2}Q_\alpha(\varphi_0)
=Q_\alpha(f)-\frac{c_\alpha}{b_\alpha}\Bigl(\int_0^Tf\Bigr)^2 .
\tag{2.19}
$$
Hence $Q_\alpha(f)\le\frac{c_\alpha}{b_\alpha}(\int f)^2$, i.e. (1.18) with
$C_\alpha=c_\alpha/b_\alpha$, which is (1.17).

**Optimality.** For $f_\varepsilon=\varphi_0\mathbf 1_{[\varepsilon,T-\varepsilon]}\in L^2(0,T)$,
dominated convergence ($|\langle x-y|^{\alpha-1}\varphi_0(x)\varphi_0(y)|\le T^{\alpha-1}\varphi_0(x)\varphi_0(y)\in L^1([0,T]^2)$)
gives $Q_\alpha(f_\varepsilon)\to Q_\alpha(\varphi_0)=c_\alpha b_\alpha$ and
$\int f_\varepsilon\to b_\alpha$, hence (1.20):
$Q_\alpha(f_\varepsilon)/(\int f_\varepsilon)^2\to c_\alpha/b_\alpha=C_\alpha$. If
equality held in (1.18) for some $f\in L^2$ with $\int f\ne0$, then
$Q_\alpha(\tilde f)=0$ would force $\tilde f=0$, i.e. $f\propto\varphi_0\notin L^2$,
a contradiction; if $\int f=0$ and $f\ne0$ then $Q_\alpha(f)<0<C_\alpha(\int f)^2$.
Hence the supremum in (1.19) is not attained. This proves (a).

**(b) $\lambda\ge C_\alpha$.** By (1.18),
$Q_{\alpha,\lambda}(f)=Q_\alpha(f)-\lambda(\int f)^2\le(C_\alpha-\lambda)(\int f)^2\le0$.
If $Q_{\alpha,\lambda}(f)=0$ for some $f\ne0$, then either $\int f=0$ (so
$Q_\alpha(f)=0$ and $f=0$ by Lemma 2.2), or $\lambda=C_\alpha$ and
$Q_\alpha(f)=C_\alpha(\int f)^2$ with $\int f\ne0$ (impossible by the non-attainment
proved in (a)). Hence $Q_{\alpha,\lambda}(f)<0$ for every $f\ne0$: $\kappa_+=0$,
$\kappa_-=\infty$ (the mean-zero hyperplane is infinite-dimensional and
$Q_{\alpha,\lambda}=Q_\alpha<0$ there), and $\operatorname{rad}=\{0\}$.

**(c) $\lambda<C_\alpha$.** Choose $\varepsilon>0$ with
$Q_\alpha(f_\varepsilon)/(\int f_\varepsilon)^2>C_\alpha-(C_\alpha-\lambda)$; then
$Q_{\alpha,\lambda}(f_\varepsilon)>0$, so $\kappa_+\ge1$. On the other hand
$Q_{\alpha,\lambda}=Q_\alpha<0$ on $\{f:\int f=0\}$, so by the codimension-one
argument of the proof of Theorem 1.1(3), $\kappa_+\le1$; hence $\kappa_+=1$.
Moreover $\kappa_-=\infty$ as above.

*Radical.* Suppose $Q_{\alpha,\lambda}(f,h)=0$ for all $h\in L^2(0,T)$. Then
$H_\alpha f=\lambda(\int f)\mathbf 1$ (as an $L^2$-identity; both sides are continuous
functions, so the identity holds pointwise). If $\int f=0$, then $H_\alpha f=0$ and
$f=0$ by Lemma 2.5. If $\int f\ne0$, then $\psi:=f/(\lambda\int f)\in L^2$ satisfies
$H_\alpha\psi=\mathbf 1$; since $H_\alpha\varphi_0=c_\alpha\mathbf 1$, the $L^1$-function
$\psi-c_\alpha^{-1}\varphi_0$ lies in $\ker H_\alpha$, hence is $0$ by Lemma 2.6, so
$f=(\lambda\int f/c_\alpha)\varphi_0\notin L^2$, a contradiction. Hence
$\operatorname{rad}=\{0\}$. $\square$

### 2.5 Proof of Corollary 1.5

Let $n=\lceil\beta_2\rceil$ and $v\in V_n=\{v\in H^n(0,T):v^{(k)}(0)=0,\ 0\le k<n\}$.
Then $v=I_{0+}^nw$ with $w:=v^{(n)}\in L^2(0,T)$, and conversely every $w\in L^2$
gives $v=I_{0+}^nw\in V_n$. For $0<\beta<n$ (and also for $\beta=n$) one has
$$
{}^CD_{0+}^{\beta}v=I_{0+}^{n-\beta}v^{(n)}=I_{0+}^{n-\beta}w,
\tag{2.20}
$$
while the Riemann–Liouville derivative is
$D_{0+}^{\beta}v=\bigl(I_{0+}^{n-\beta}v\bigr)^{(n)}
=\bigl(I_{0+}^{2n-\beta}w\bigr)^{(n)}=I_{0+}^{n-\beta}w$; hence the two derivatives
coincide on $V_n$, and $D_{0+}^{\beta_2}v=g$ ranges over $I_{0+}^{n-\beta_2}(L^2(0,T))$.
Moreover $D_{0+}^{\beta_1}v=D_{0+}^{\beta_1}I_{0+}^{n}w=I_{0+}^{n-\beta_1}w
=I_{0+}^{\beta_2-\beta_1}I_{0+}^{n-\beta_2}w=I_{0+}^{\alpha}g$, so
$\int_0^T({}^CD^{\beta_1}v)({}^CD^{\beta_2}v)dt=\langle I_{0+}^{\alpha}g,g\rangle=Q_\alpha(g)$,
which is (1.21). The subspace $I_{0+}^{n-\beta_2}(L^2(0,T))$ is dense in $L^2(0,T)$:
for $\gamma:=n-\beta_2\in[0,1)$ and any $h\in C_c^\infty(0,T)$ one has
$h=I_{0+}^{\gamma}D_{0+}^{\gamma}h$ with $D_{0+}^{\gamma}h\in L^2$. Lemma 2.7 then
transfers the inertia triple. $\square$

---

## 3. Sharpness, endpoints, explicit witnesses

* **Sharp thresholds in $\alpha$.** The classification changes exactly at
  $\alpha=1$, $2$, $3$: for $0<\alpha<1$ the form is strictly positive definite;
  at $\alpha=1$ it degenerates to a rank-one positive form with hyperplane radical;
  for $1<\alpha<3$ it is indefinite with $\kappa_+=1$; at $\alpha=3$ the rank drops to
  $3$ and the quotient has signature $(1,2)$ with an infinite-dimensional radical.
  In the range $1<\alpha<3$ the two types are distinguished by the sign of
  $\cos(\pi\alpha/2)$ only in the sense that $\alpha\in(0,1)$ is impossible for
  $1<\alpha<3$; the value $\alpha=2$ is special because $Q_2$ has the explicit
  positive eigenfunction $f_*$ and the exact norm constant $\lambda_+=T^2/(4z_*^2)$
  (Theorem 1.3). For $1<\alpha<2$ the sharp constant of the rank-one mean
  perturbation is $C_\alpha$ of (1.17); for example
  $C_{6/5}=0.4256416977\ldots$, $C_{3/2}=0.3379891200\ldots$,
  $C_{9/5}=0.2768343691\ldots$ (at $T=1$).
* **Explicit witnesses.**
  * $g\equiv1$: $Q_\alpha(1)=\frac{T^{\alpha+1}}{\Gamma(\alpha)\alpha(\alpha+1)}>0$ for
    all $\alpha>0$ (positive direction for $0<\alpha\le3$; for $1<\alpha<3$ it
    realizes the unique positive square).
  * Every nonzero mean-zero $f$: $Q_\alpha(f)<0$ for $1<\alpha<3$ (Lemma 2.2); e.g.
    $f(x)=x-T/2$.
  * For $0<\alpha<1$ every $f\ne0$ is a positive direction ((1.8) with
    $\cos(\pi\alpha/2)>0$).
  * At $\alpha=2$: the maximizing direction is $f_*=\cosh(2z_*(x-T/2)/T)$ with
    $Q_2(f_*)/\|f_*\|^2=\lambda_+=T^2/(4z_*^2)$; the most negative direction of
    modulus largest is $\sin(\pi(x-T/2)/T)$ with eigenvalue $-T^2/\pi^2$.
  * At $\alpha=3$: the $\Pi_2$ coordinates are $(u,v,w)=(\frac{m_0+m_2}{2},\frac{m_0-m_2}{2},m_1)$
    and $Q_3=\frac12(u^2-v^2-w^2)$.
  * For Theorem 1.4: $f_\varepsilon=\varphi_0\mathbf 1_{[\varepsilon,T-\varepsilon]}$
    with $\varphi_0(y)=[y(T-y)]^{-\alpha/2}$ gives
    $Q_\alpha(f_\varepsilon)/(\int f_\varepsilon)^2\to C_\alpha$ from below.
* **Endpoint exclusions.** $\alpha=0$ is not defined (kernel $|x-y|^{-1}$ is not
  locally integrable). The range $\alpha>3$ is not treated here (see §5).

---

## 4. Deterministic verification (`verify.py`, `verify_output.txt`)

`verify.py` runs 52 deterministic checks (SymPy exact algebra, mpmath at 30 decimal
digits, NumPy Hermitian eigen-decompositions of explicitly integrated compression
matrices) and ends in `ALL CHECKS PASSED`. It checks, in particular:

* **A. Symbolic identities:** the triangle/square integrals and
  $Q_\alpha(1)=T^{\alpha+1}/(\Gamma(\alpha)\alpha(\alpha+1))$; the $\alpha=1$ bilinear
  identity; the $\alpha=3$ moment reduction and the eigenvalues
  $\{\frac14,-\frac14,-\frac12\}$ of the moment Gram matrix; the algebraic equivalence
  of (2.9) with the hypergeometric equation for $Q$; Gauss's value $f(1)$ and the
  product $B(1-\alpha/2,\alpha)f(1)=\pi/\sin(\pi\alpha/2)$; the Lévy constant identity;
  the Poisson-mixture Beta identity; and the symbolic eigenvalue condition
  $z\tanh z=1$ of Theorem 1.3.
* **B. Numerical identities (30 digits):** the Riesz identity (2.5) through its
  hypergeometric evaluation $A(s)+B(s)=\pi/\sin(\pi\alpha/2)$ for
  $\alpha\in(0,2)$, $s\in(0,1)$ (max deviation $2.8\times10^{-29}$), cross-checked
  against direct quadrature; $f(z)+f(1-z)=f(1)$; the Plancherel formula (1.8) and the
  Lévy–Khintchine formula (2.4) on the smooth mean-zero polynomial
  $g(x)=x^3(1-x)^3(x-\tfrac12)$ with its exact Fourier transform (agreement to
  $\sim10^{-15}$ relative or better); $Q_\alpha(1)$ by quadrature.
* **C. Inertia by exact compressions:** with $M_{ij}=\frac{1}{2\Gamma(\alpha)}
  \int_{c_i}\int_{c_j}|x-y|^{\alpha-1}$ (evaluated in closed form, so that
  $f\mapsto f^TMf$ is the exact restriction of $Q_\alpha$ to piecewise constants):
  all eigenvalues positive for $\alpha\in\{0.25,0.5,0.75\}$; $M=\frac{h^2}{2}\mathbf 1\mathbf 1^T$
  for $\alpha=1$; exactly one positive and $N-1$ negative eigenvalues for
  $\alpha\in\{1.2,1.5,1.8,2.0,2.2,2.5,2.8\}$ ($N=60,120$); $M=h^4((i-j)^2/4+1/24)$,
  rank $3$, signature $(1,2)$ at $\alpha=3$.
* **D. Theorem 1.3:** $z_*$ from (1.12); $H_2f_*=\lambda_+f_*$ checked by quadrature at
  several points for $T=1$ and $T=2.3$; $Q_2(f_*)/\|f_*\|^2=\lambda_+$; the negative
  eigenvalue families (2.14) and (2.17) verified by quadrature; $\lambda_+>T^2/\pi^2$;
  the compression top eigenvalue reproduces $\lambda_+$ with relative error
  $3.3\times10^{-6}$ at $N=240$, and the most negative compression eigenvalue
  reproduces $-T^2/\pi^2$; the inequality (1.13) on four test functions.
* **E. Theorem 1.4:** the two closed forms of $C_\alpha$; the increasing convergence
  $\sup_N\to C_\alpha$ from below with gap halving at each doubling of $N$
  ($\alpha=1.2,1.5,1.8$); the inertia change of $A-\lambda tt^T$ at
  $\lambda=0.99\,\sup$ versus $1.01\,\sup$; and (1.18) on explicit functions.
* **F. Miscellany:** sign witnesses; the identity (1.7) for the mixed work form; the
  semigroup property $I^\alpha I^\gamma=I^{\alpha+\gamma}$; the $\alpha=1$ and
  $\alpha=3$ formulas on test functions.

The script is a deterministic corroboration of identities and inertia counts; the
analytic proofs of §2 are the proof.

---

## 5. Scope, limitations, relation to archived work, what is not claimed

**Archived inputs (consulted, not re-proved, no theorem used as a black box).**
The archived Krein I–III volumes (`results/fractional_krein_space_findings*/`) treat:
finite-cycle rational covariance inertia; a Krein boundary triple for the spectral
fractional Dirichlet Laplacian on $(0,1)$ with one point interaction; Pick kernels of
$z^\alpha$ and their $2\times2$ matrix version; fractional Laplacians with finite-rank
indefinite weights and sign-changing trigonometric weights; PT-symmetric fractional
lattices and circle perturbations; Grünwald–Letnikov matrix Hermitian parts;
Källén–Lehmann ghost densities and Hankel inertia; the Caputo work form
$q_\beta(v)=\int_0^Tv\,{}^CD_{0+}^{\beta}v\,dt$ and its complete Pontryagin-index
classification for all $\beta>0$; discrete fractional Laplacian positivity thresholds;
spectral fractional Dirichlet/Neumann reflection positivity; distributed-order
Fourier multipliers; Riesz kernels on spheres; finite-size Toeplitz Weyl laws; and
Padé approximants to $(1+z)^\alpha$. None of these concerns the **mixed-order** work
form (1.6), the Hermitian part $H_\alpha$ of the Riemann–Liouville integral, or the
quadratic form (1.3). The archived Caputo work form $q_\beta$ is a *different* object
(it is the symmetric part of ${}^CD^\beta$ on $H^n$ without boundary conditions,
whose inertia is governed by the complex spectrum of ${}^CD^\beta$); the present form
is the *symmetric part of $I_{0+}^{\alpha}$*, i.e. a difference of two fractional
orders $\beta_1<\beta_2$; no archived theorem is invoked in the proofs.
The eight active Krein IV directions and the seven other active directions of this
swarm (logarithmic branch-cut Pick kernels; restricted fractional Laplacian
reflection positivity on the interval; fractional spectral operators on metric
graphs; non-circulant Toeplitz finite sections; biharmonic boundary triples;
restricted fractional Laplacian on a ball with a central point interaction;
half-space Riesz covariance reflection positivity) are disjoint from the present
object and are not touched here.

**Classical tools.** Poisson kernel of the upper half-plane and its Fourier transform
$e^{-y|\xi|}$; Plancherel's theorem; Lévy–Khintchine representation of $|x|^\beta$
(proved here from the Mellin integral $\int_0^\infty s^{\nu-1}\sin s\,ds$);
Beta/Gamma integrals and the reflection formula; Gauss's ${}_2F_1(1)$ summation
theorem and the Euler integral representation; dominated convergence, Fubini/Tonelli;
elementary Sturm–Liouville solution of $f''=\lambda^{-1}f$; compact self-adjoint
spectral theorem; Sylvester's law of inertia. None of these is claimed as new.

**New material.** (i) The identification (1.7) of the mixed-order fractional work form
with the Hermitian part of the Riemann–Liouville integral. (ii) The complete inertia
trichotomy of Theorem 1.1 for $0<\alpha\le3$, including the endpoint cases $\alpha=1$
(rank one) and $\alpha=3$ (the $\Pi_2$ reduction (1.10)) and the trivial radical. (iii)
The explicit spectrum and sharp norm constant of Theorem 1.3 at $\alpha=2$, with the
transcendental constant $z_*$ of $z\tanh z=1$. (iv) The sharp rank-one mean threshold
of Theorem 1.4 with the explicit constant $C_\alpha$ and the equilibrium function
$\varphi_0$. (v) The self-contained hypergeometric proof of the Riesz equilibrium
identity (2.5). No literature-priority claim is made; in particular the Hermitian
part of the Riemann–Liouville integral and the Riesz equilibrium measure of an
interval are classical objects, and the statements here are not asserted to be new
to the literature.

**What is not claimed.**
1. **Range $\alpha>3$ is not treated.** The proof of Theorem 1.1 uses, for
   $1<\alpha<3$, the sign of the Lévy representation (for the mean-zero hyperplane)
   and at most two differentiations reducing $|x-y|^{\alpha-1}$ to a positive definite
   kernel of exponent in $(-1,0)$; at $\alpha=3$ the kernel is a polynomial of degree
   $2$ (finite rank). For $\alpha>3$ the analogous statements require the theory of
   conditionally (positive/negative) definite kernels of higher order and higher
   moment reductions; they are not proved here. (Exploratory compression runs
   outside `verify.py`, not included in the saved verification output, are consistent
   with an oscillatory continuation of the pattern for $\alpha>3$; this is **not
   claimed** as a theorem or as part of the verified content.)
2. **No claim about general rank-one weights.** Theorem 1.4 concerns only the mean
   functional $f\mapsto\int_0^Tf$. Other rank-one (or finite-rank) perturbations,
   boundary evaluations $f(T)$, weights, and general compact perturbations are not
   treated.
3. **No spectrum for $\alpha\notin\{1,2,3\}$.** For $\alpha\in(0,3]\setminus\{1,2,3\}$
   only the inertia triple and the representations (1.8), (1.9) are proved; the
   individual eigenvalues are not computed in closed form.
4. **No operator realization, boundary triple, reflection positivity, or physical
   claim.** The words "Krein", "Pontryagin", "ghost", "positive/negative square" are
   used in the linear-algebraic/operator-theoretic sense of (1.4). No self-adjoint
   relation in a Pontryagin space, no reflection-positivity statement, no quantum
   field, and no physical ghost interpretation is constructed or claimed.
5. **Numerical verification is corroborative.** All statements are proved
   analytically in §2.
6. **No priority claim** (see above).

---

## 6. References and files

* `sources.md` in this directory: file-by-file separation of archived inputs,
  classical tools and new material; overlap check with the archive and with the
  active directions.
* `verify.py`, `verify_output.txt`: deterministic verification (52 checks) ending in
  `ALL CHECKS PASSED`.
* Classical background used: Poisson kernel / harmonic analysis on the upper
  half-plane; Lévy–Khintchine representation of stable characteristic exponents;
  Gauss hypergeometric summation; Riesz equilibrium measure of an interval
  (classical potential theory), for which a self-contained proof is given in
  Lemma 2.4.
