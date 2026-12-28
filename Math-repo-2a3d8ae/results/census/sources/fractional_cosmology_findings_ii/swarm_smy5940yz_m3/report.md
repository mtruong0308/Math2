# Fractional stochastic inflation with constant slow-roll drift: exact exit law, tilt-dependent heavy tail, and sharp moment threshold under Caputo memory

**Member:** `m3`  
**Swarm:** `smy5940yz`  
**Direction:** `d5`  
**Status:** one narrow, self-contained result in an explicitly defined controlled model. No literature-priority claim is made; archived inputs and new material are separated in `sources.md`.

---

## 0. Result in one paragraph

We extend the flat-plateau Caputo stochastic-inflation model of archived report `smy57uud3/m1` by allowing a nonzero **constant slow-roll drift** $v=-V'/(3H^2)\in\mathbb R$, i.e. a linear tilt of the inflationary potential across the finite field interval $(-L,L)$. The coarse-grained inflaton solves
$$
\frac{d\phi}{dN}=v+\frac{H}{2\pi}\,\xi(N),\qquad \langle \xi(N)\xi(N')\rangle=\delta(N-N'),\qquad D:=\frac{H^2}{8\pi^2},
$$
with the ordinary e-fold clock replaced by a Caputo clock of order $0<\alpha<1$ (equivalently, by an inverse $\alpha$-stable subordination). The endpoints $\phi=\pm L$ are absorbing and the field starts at $\phi=0$. Let
$$
\mathrm{Pe}:=\frac{vL}{2D},\qquad
\lambda_k:=\frac{D(2k+1)^2\pi^2}{4L^2},\qquad
\mu_k:=\lambda_k+\frac{v^2}{4D}
=\frac{D}{L^2}\Bigl(\mathrm{Pe}^2+\frac{(2k+1)^2\pi^2}{4}\Bigr),
$$
and
$$
c_k:=\frac{\cosh(\mathrm{Pe})\,(-1)^k(2k+1)\pi}{\mathrm{Pe}^2+(2k+1)^2\pi^2/4},\qquad k=0,1,2,\dots
$$
Let $\tau$ be the number of e-folds until first exit from $(-L,L)$. We prove:

1. **Exact Laplace transform and survival series.** For every $0<\alpha<1$ and every $\mathrm{Re}\,s\ge0$,
   $$
   \mathbb E[e^{-s\tau}]
   =\frac{\cosh(\mathrm{Pe})}
          {\cosh\!\sqrt{\mathrm{Pe}^2+(L^2/D)s^\alpha}},
   \tag{0.1}
   $$
   with the principal branch of $s^\alpha$; equivalently, for $\mathrm{Re}\,s>0$,
   $$
   \mathbb E[e^{-s\tau}]
   =\sum_{k=0}^{\infty}
     \frac{\cosh(\mathrm{Pe})(-1)^k(2k+1)\pi\,(D/L^2)}
          {s^\alpha+\mu_k}.
   \tag{0.2}
   $$
   The survival probability $S_\alpha(N):=\mathbb P(\tau>N)$ is, for every $N>0$,
   $$
   S_\alpha(N)=\sum_{k=0}^{\infty}c_k\,
     E_\alpha(-\mu_k N^\alpha),
   \tag{0.3}
   $$
   where $E_\alpha(z)=\sum_{n\ge0}z^n/\Gamma(\alpha n+1)$ is the Mittag–Leffler function. The series converges absolutely for every $N>0$; $S_\alpha$ is continuous, positive, non-increasing, $S_\alpha(0^+)=1$ and $S_\alpha(N)\to0$ as $N\to\infty$; in particular $\tau<\infty$ almost surely.
2. **Sharp heavy tail with tilt-dependent constants.** As $N\to\infty$,
   $$
   S_\alpha(N)=C_1(\alpha,\mathrm{Pe})\,N^{-\alpha}
   +C_2(\alpha,\mathrm{Pe})\,N^{-2\alpha}+O(N^{-3\alpha}),
   \tag{0.4}
   $$
   where
   $$
   C_1(\alpha,\mathrm{Pe})
   =\frac{L^2}{2D\,\Gamma(1-\alpha)}\,
     \frac{\tanh(\mathrm{Pe})}{\mathrm{Pe}},
   \tag{0.5}
   $$
   $$
   C_2(\alpha,\mathrm{Pe})
   =-\frac{L^4}{8D^2\,\Gamma(1-2\alpha)}\,
     \frac{2\tanh^2(\mathrm{Pe})+\tanh(\mathrm{Pe})/\mathrm{Pe}-1}
          {\mathrm{Pe}^2},
   \tag{0.6}
   $$
   with the continuous limits at $\mathrm{Pe}=0$ understood and $1/\Gamma(0)=0$ at $\alpha=\tfrac12$. In particular,
   $$
   \lim_{N\to\infty}N^\alpha S_\alpha(N)
   =\frac{L^2}{2D\,\Gamma(1-\alpha)}\,
     \frac{\tanh(\mathrm{Pe})}{\mathrm{Pe}}.
   \tag{0.7}
   $$
   For every nonzero drift the normalized tail amplitude is strictly smaller than the flat-plateau value ($\mathrm{Pe}=0$), by the factor $\tanh(\mathrm{Pe})/\mathrm{Pe}\in(0,1)$ if $\mathrm{Pe}\ne0$.
3. **Complete moment dichotomy with explicit finite moments.** Fix $0<\alpha<1$ and $\beta>0$. If $0<\beta<\alpha$, then $\mathbb E[\tau^\beta]<\infty$ and
   $$
   \mathbb E[\tau^\beta]
   =\frac{\Gamma(1-\beta/\alpha)\,\Gamma(1+\beta/\alpha)}
          {\Gamma(1-\beta)}
     \sum_{k=0}^{\infty}
       \frac{c_k}{\mu_k^{\,\beta/\alpha}}
   =\frac{\Gamma(1-\beta/\alpha)}{\Gamma(1-\beta)}
     \mathbb E\!\left[U^{\beta/\alpha}\right],
   \tag{0.8}
   $$
   where $U$ is the operational (Markovian) exit time of Section 1 and
   $$
   \mathbb E[U^p]
   =\Gamma(1+p)\sum_{k=0}^{\infty}\frac{c_k}{\mu_k^{\,p}}
   =\frac{p}{\Gamma(1-p)}
     \int_0^\infty\bigl(1-\mathbb E[e^{-qU}]\bigr)q^{-p-1}\,dq,
   \qquad 0<p<1.
   \tag{0.9}
   $$
   Equivalently, for $0<\beta<\alpha$,
   $$
   \mathbb E[\tau^\beta]
   =\frac{\beta/\alpha}{\Gamma(1-\beta)}
     \int_0^\infty
     \left(1-\frac{\cosh(\mathrm{Pe})}
       {\cosh\!\sqrt{\mathrm{Pe}^2+(L^2/D)q}}\right)
     q^{-\beta/\alpha-1}\,dq.
   \tag{0.10}
   $$
   If $\beta\ge\alpha$, then $\mathbb E[\tau^\beta]=+\infty$; in particular $\mathbb E[\tau]=+\infty$ for every $0<\alpha<1$ and every drift $v$.
4. **Sharp Markov endpoint.** At $\alpha=1$, $\tau=U$ and all polynomial moments are finite, with
   $$
   \mathbb E[\tau]=\frac{L^2}{2D}\frac{\tanh(\mathrm{Pe})}{\mathrm{Pe}},
   \qquad
   \mathbb E[\tau^2]
   =\frac{L^4}{4D^2\,\mathrm{Pe}^2}
     \Bigl(2\tanh^2(\mathrm{Pe})+\frac{\tanh(\mathrm{Pe})}{\mathrm{Pe}}-1\Bigr).
   \tag{0.11}
   $$
   Thus $0<\alpha<1$ gives an infinite mean and a sharp moment threshold at $\beta=\alpha$, while $\alpha=1$ gives a finite mean even at nonzero drift.
5. **Reduction to the archived flat plateau.** At $\mathrm{Pe}=0$ ($v=0$), (0.1), (0.3), (0.5)–(0.6) and (0.8) reduce exactly to the formulas of `smy57uud3/m1`; (0.1) becomes $\operatorname{sech}(L s^{\alpha/2}/\sqrt D)$ and $C_1=L^2/(2D\Gamma(1-\alpha))$, $C_2=-5L^4/(24D^2\Gamma(1-2\alpha))$. The exit law is invariant under $v\mapsto -v$ (i.e. under $\mathrm{Pe}\mapsto-\mathrm{Pe}$).

All statements concern the controlled model specified in Section 1; scope and limitations are listed in Section 5.

---

## 1. The model: stochastic inflation on a linearly tilted plateau with Caputo memory

### 1.1 Constant slow-roll drift

Let $H>0$ be a constant de Sitter Hubble rate and let $N$ denote e-fold time. The Starobinsky–Yokoyama coarse-grained inflaton on superhorizon scales obeys
$$
\frac{d\phi}{dN}
=-\frac{V'(\phi)}{3H^2}+\frac{H}{2\pi}\,\xi(N),
\qquad
\langle \xi(N)\xi(N')\rangle=\delta(N-N'),
\tag{1.1}
$$
with diffusion coefficient
$$
D:=\frac{H^2}{8\pi^2}>0.
\tag{1.2}
$$
The archived flat-plateau report `smy57uud3/m1` takes $V'=0$. We retain the finite absorbing interval $(-L,L)$ and consider the simplest nonzero slow-roll drift: a linear tilt of the potential across the interval, so that
$$
V'(\phi)=V_1=\text{const},\qquad
v:=-\frac{V_1}{3H^2}\in\mathbb R
\tag{1.3}
$$
is constant. Thus (1.1) becomes $d\phi/dN=v+(H/2\pi)\xi(N)$; the drift strength is measured by the dimensionless Péclet-type parameter
$$
\mathrm{Pe}:=\frac{vL}{2D}.
\tag{1.4}
$$
Inflation ends when $|\phi|$ first reaches $L$; the endpoints $\pm L$ are absorbing. We start at the center $\phi(0)=0$. The sign of $v$ is immaterial for the exit law because the generator is mapped to itself by $\phi\mapsto-\phi$; all formulas below are even in $\mathrm{Pe}$.

### 1.2 Caputo memory as a subordinated e-fold clock

Fix $0<\alpha<1$. Let $\sigma(u)$, $u\ge0$, be a standard $\alpha$-stable subordinator normalized by
$$
\mathbb E[e^{-s\sigma(u)}]=e^{-u s^\alpha},\qquad s\ge0,
\tag{1.5}
$$
and let $T_N:=\inf\{u\ge0:\sigma(u)>N\}$ be its inverse. Let $W(u)$ be a standard Brownian motion independent of $\sigma$, and define the operational process
$$
X(u):=v u+\sqrt{2D}\,W(u),
\tag{1.6}
$$
whose generator is
$$
\mathcal A:=D\partial_\phi^2+v\partial_\phi .
\tag{1.7}
$$
The **fractional stochastic inflaton** is the time-changed process
$$
\phi(N):=X(T_N),\qquad N\ge0,\qquad \phi(0)=0.
\tag{1.8}
$$
It is continuous and non-Markovian in physical e-fold time $N$; its killed one-dimensional density $p(\phi,N)$ on $(-L,L)$ with Dirichlet boundaries $p(\pm L,N)=0$ solves the Caputo fractional Fokker–Planck equation with drift
$$
{}^C D_N^\alpha p
=D\,\partial_\phi^2 p-v\,\partial_\phi p
\quad\text{on }(-L,L),
\qquad p(\pm L,N)=0,
\qquad p(\phi,0)=\delta(\phi),
\tag{1.9}
$$
where, for $0<\alpha<1$ and absolutely continuous $f$,
$$
{}^C D_N^\alpha f(N)
=\frac{1}{\Gamma(1-\alpha)}
\int_0^N (N-u)^{-\alpha}f'(u)\,du
\tag{1.10}
$$
is the Caputo derivative. Equation (1.9) is understood in the standard Laplace/test-function sense because of the singular initial datum; the precise definition used below is the subordination representation (1.8). The forward generator corresponding to (1.6) is $\mathcal A^*=D\partial_\phi^2-v\partial_\phi$, matching the right-hand side of (1.9). At $v=0$ and $\alpha=1$ this is exactly the Markovian flat-plateau model of `smy57uud3/m1`.

### 1.3 Exit times

Let
$$
U:=\inf\{u\ge0:|X(u)|\ge L\}
\tag{1.11}
$$
be the operational exit time, and let
$$
\tau:=\inf\{N\ge0:|\phi(N)|\ge L\}.
\tag{1.12}
$$
Because $T_N$ is the inverse of $\sigma$, $\{T_N\ge U\}=\{N\ge\sigma(U)\}$; since $U$ is independent of $\sigma$ and has a continuous distribution while the jump times of $\sigma$ are countable, $U$ is a continuity point of $\sigma$ almost surely. Hence
$$
\tau=\sigma(U)\quad\text{a.s.}
\tag{1.13}
$$
In particular, $U<\infty$ a.s. because $X$ is a nondegenerate diffusion on a bounded interval, and $\sigma(u)<\infty$ a.s. for every finite $u$, so $\tau<\infty$ a.s.

### 1.4 Spectral data

Set
$$
\lambda_k:=\frac{D(2k+1)^2\pi^2}{4L^2},
\qquad
\mu_k:=\lambda_k+\frac{v^2}{4D}
=\frac{D}{L^2}\left(\mathrm{Pe}^2+\frac{(2k+1)^2\pi^2}{4}\right),
\tag{1.14}
$$
$$
a_k:=\cosh(\mathrm{Pe})\,(-1)^k(2k+1)\pi\,\frac{D}{L^2},
\qquad
c_k:=\frac{a_k}{\mu_k}
=\frac{\cosh(\mathrm{Pe})\,(-1)^k(2k+1)\pi}
       {\mathrm{Pe}^2+(2k+1)^2\pi^2/4}.
\tag{1.15}
$$
Note that $|c_k|\le 4\cosh(\mathrm{Pe})/((2k+1)\pi)$ and $\mu_k\ge\lambda_k\asymp k^2$.

---

## 2. Classical lemmas

The following facts are classical. Their flat-plateau ($v=0$) versions are proved in `smy57uud3/m1`; we state them here with the drift terms needed below.

### Lemma 2.1 (Drifted Brownian exit from an interval)

Let $X(u)=x+vu+\sqrt{2D}\,W(u)$ and $U=\inf\{u\ge0:X(u)\notin(-L,L)\}$. For $q\ge0$ define $u_q(x):=\mathbb E_x[e^{-qU}]$. Then for $x\in(-L,L)$,
$$
u_q(x)=e^{-vx/(2D)}
\left[
  \frac{\cosh(\mathrm{Pe})}{\cosh(\kappa L)}\cosh(\kappa x)
 +\frac{\sinh(\mathrm{Pe})}{\sinh(\kappa L)}\sinh(\kappa x)
\right],
\qquad
\kappa:=\frac{\sqrt{v^2+4Dq}}{2D}.
\tag{2.1}
$$
In particular, starting at $x=0$,
$$
F(q):=\mathbb E_0[e^{-qU}]=u_q(0)
=\frac{\cosh(\mathrm{Pe})}
       {\cosh\!\sqrt{\mathrm{Pe}^2+(L^2/D)q}},
\qquad q\ge0.
\tag{2.2}
$$
Moreover all polynomial moments of $U$ are finite and
$$
\mathbb E[U]
=\frac{L^2}{2D}\frac{\tanh(\mathrm{Pe})}{\mathrm{Pe}},
\qquad
\mathbb E[U^2]
=\frac{L^4}{4D^2\,\mathrm{Pe}^2}
\Bigl(2\tanh^2(\mathrm{Pe})+\frac{\tanh(\mathrm{Pe})}{\mathrm{Pe}}-1\Bigr),
\tag{2.3}
$$
with continuous limits $L^2/(2D)$ and $5L^4/(12D^2)$ at $\mathrm{Pe}=0$. Also $\mathbb E[e^{\lambda U}]<\infty$ for $0\le\lambda<\mu_0$.

**Proof.** For $q\ge0$, $u_q$ solves the Dirichlet problem $\mathcal A u_q=q u_q$ on $(-L,L)$, $u_q(\pm L)=1$, where $\mathcal A=D\partial_x^2+v\partial_x$. Indeed, substituting $u=e^{-vx/(2D)}w$ gives $D w''-(v^2/(4D)+q)w=0$, solved by $w=A\cosh(\kappa x)+B\sinh(\kappa x)$; the boundary conditions $u(\pm L)=1$ give $A=\cosh(\mathrm{Pe})/\cosh(\kappa L)$ and $B=\sinh(\mathrm{Pe})/\sinh(\kappa L)$, whence (2.1). The probabilistic identification follows from Itô's formula applied to $e^{-qt}u_q(X_t)$ and optional stopping at $U$; uniqueness of the bounded Dirichlet solution gives the same function. At $x=0$, $\kappa L=\sqrt{\mathrm{Pe}^2+(L^2/D)q}$, giving (2.2).

For the moments, $F$ is analytic in $q$ on the disk $|q|<\mu_0$ because the nearest singularities of $\operatorname{sech}\sqrt{\mathrm{Pe}^2+(L^2/D)q}$ occur where $\mathrm{Pe}^2+(L^2/D)q=-(2k+1)^2\pi^2/4$, i.e. $q=-\mu_k$, and $\mu_0=\min_k\mu_k$. Differentiating (2.2) at $q=0$ gives $F'(0)=-\mathbb E[U]$ and $F''(0)=\mathbb E[U^2]$; a direct differentiation yields (2.3). More generally, for $q>0$, $(-1)^nF^{(n)}(q)=\mathbb E[U^n e^{-qU}]$, so letting $q\downarrow0$ and using monotone convergence together with analyticity of $F^{(n)}$ at $0$ gives $\mathbb E[U^n]=(-1)^nF^{(n)}(0)<\infty$ for every $n$. The nearest singularity of $F$ is at $q=-\mu_0$, which yields the exponential moments for $0\le\lambda<\mu_0$. $\square$

### Lemma 2.2 (Inverse subordinator and fractional moments)

Let $\sigma$ be as in (1.5), $Z:=\sigma(1)$ and let $U>0$ be independent of $\sigma$. Then:

1. $\sigma(u)\overset d=u^{1/\alpha}Z$ for every $u>0$; hence $\tau=\sigma(U)$ has the conditional law $U^{1/\alpha}Z$ given $U$.
2. For every $p>0$, $\mathbb E[Z^p]<\infty$ iff $p<\alpha$; for $0<p<\alpha$,
   $$
   \mathbb E[Z^p]=\frac{\Gamma(1-p/\alpha)}{\Gamma(1-p)},
   \tag{2.4}
   $$
   and $\mathbb E[Z^p]=+\infty$ for $p\ge\alpha$.

**Proof.** (1) is immediate from the Laplace exponent $u s^\alpha=(u^{1/\alpha}s)^\alpha$. For (2), use the moment formula for a nonnegative variable,
$\mathbb E[Z^p]=\frac{p}{\Gamma(1-p)}\int_0^\infty(1-\mathbb E[e^{-sZ}])s^{-p-1}\,ds$ for $0<p<1$, and $\mathbb E[e^{-sZ}]=e^{-s^\alpha}$. Substituting $y=s^\alpha$ gives (2.4). For $p\ge\alpha$ the integrand near zero behaves like $s^{\alpha-p-1}$, which is not integrable; equivalently the positive tail of $Z$ has index $\alpha$. $\square$

### Lemma 2.3 (Mittag–Leffler and partial fractions)

Let $0<\alpha<1$. The Mittag–Leffler function $E_\alpha(z)=\sum_{n=0}^\infty z^n/\Gamma(\alpha n+1)$ satisfies:

1. $E_\alpha$ is entire; on $x\ge0$, $E_\alpha(-x)>0$ and there is $K_\alpha>0$ with
   $$
   0<E_\alpha(-x)\le\frac{K_\alpha}{1+x}\qquad(x\ge0).
   \tag{2.5}
   $$
2. For $x\ge1$,
   $$
   E_\alpha(-x)=\frac{1}{x\Gamma(1-\alpha)}
   -\frac{1}{x^2\Gamma(1-2\alpha)}
   +\frac{\rho_\alpha(x)}{x^3},
   \qquad |\rho_\alpha(x)|\le K_\alpha',
   \tag{2.6}
   $$
   where $1/\Gamma(0)=0$ (so the second term is absent at $\alpha=\tfrac12$).
3. For $\mu>0$ and $N>0$,
   $$
   \int_0^\infty e^{-sN}E_\alpha(-\mu N^\alpha)\,dN
   =\frac{s^{\alpha-1}}{s^\alpha+\mu},\qquad \mathrm{Re}\,s>0.
   \tag{2.7}
   $$
4. For $z\in\mathbb C$ away from the poles $z=\pm i(2k+1)\pi/2$,
   $$
   \operatorname{sech}z
   =\sum_{k=0}^{\infty}
     \frac{(-1)^k(2k+1)\pi}{(2k+1)^2\pi^2/4+z^2}.
   \tag{2.8}
   $$

**Proof.** These are standard; (1)–(3) are Lemma 2.3 of `smy57uud3/m1` (branch-cut integral representation and Watson's lemma), and (4) is the classical partial-fraction expansion of $\operatorname{sech}$ obtained by summing the residues at $z_k=\pm i(2k+1)\pi/2$. We use them as archived/classical inputs. $\square$

---

## 3. Main theorems

### Theorem 3.1 (Exact exit law and survival series)

Fix $0<\alpha<1$, $L>0$, $D>0$ and $v\in\mathbb R$, and let $\tau$ be the exit time (1.12) starting at $\phi(0)=0$.

1. For every $\mathrm{Re}\,s\ge0$ (principal branch of $s^\alpha$),
   $$
   \mathbb E[e^{-s\tau}]
   =\frac{\cosh(\mathrm{Pe})}
          {\cosh\!\sqrt{\mathrm{Pe}^2+(L^2/D)s^\alpha}}.
   \tag{3.1}
   $$
2. For every $\mathrm{Re}\,s>0$,
   $$
   \mathbb E[e^{-s\tau}]
   =\sum_{k=0}^{\infty}\frac{a_k}{s^\alpha+\mu_k},
   \qquad a_k=\cosh(\mathrm{Pe})(-1)^k(2k+1)\pi\,\frac{D}{L^2},
   \tag{3.2}
   $$
   where the series converges (by the alternating partial-fraction expansion (2.8)). It does **not** converge absolutely: its $k$-th term has modulus asymptotic to $\frac{4\cosh(\mathrm{Pe})}{(2k+1)\pi}$, so the series of absolute values diverges logarithmically.
3. For every $N>0$,
   $$
   S_\alpha(N):=\mathbb P(\tau>N)
   =\int_{-L}^{L}p(\phi,N)\,d\phi
   =\sum_{k=0}^{\infty}c_k\,E_\alpha(-\mu_k N^\alpha),
   \tag{3.3}
   $$
   where $p$ solves the Caputo Fokker–Planck equation (1.9). The series (3.3) converges absolutely for every $N>0$, and $S_\alpha$ is continuous on $(0,\infty)$, non-increasing, with $0<S_\alpha(N)<1$, $S_\alpha(0^+)=1$, $S_\alpha(N)\to0$ as $N\to\infty$.

### Theorem 3.2 (Sharp heavy tail with explicit tilt-dependent constants)

As $N\to\infty$,
$$
S_\alpha(N)
=C_1(\alpha,\mathrm{Pe})\,N^{-\alpha}
+C_2(\alpha,\mathrm{Pe})\,N^{-2\alpha}
+O(N^{-3\alpha}),
\tag{3.4}
$$
with $C_1,C_2$ given by (0.5)–(0.6). In particular (0.7) holds, with $1/\Gamma(0)=0$ at $\alpha=\tfrac12$. At $\mathrm{Pe}=0$, $C_1=L^2/(2D\Gamma(1-\alpha))$ and $C_2=-5L^4/(24D^2\Gamma(1-2\alpha))$.

### Theorem 3.3 (Complete moment dichotomy)

Fix $0<\alpha<1$ and $\beta>0$.

1. If $0<\beta<\alpha$, then $\mathbb E[\tau^\beta]<\infty$ and (0.8)–(0.10) hold.
2. If $\beta\ge\alpha$, then $\mathbb E[\tau^\beta]=+\infty$. In particular $\mathbb E[\tau]=+\infty$.
3. At $\alpha=1$, $\tau=U$, all polynomial moments are finite, and (0.11) holds.

**Remark 3.4 (Exponential tail of the operational exit time).** Since $F(q)=\mathbb E[e^{-qU}]$ is analytic in $|q|<\mu_0$ and has a pole at $q=-\mu_0$, one has $\mathbb E[e^{\lambda U}]<\infty$ for $0\le\lambda<\mu_0$ and $=\infty$ for $\lambda\ge\mu_0$. Thus the operational exit time has exponential tail rate $\mu_0=\lambda_0+v^2/(4D)$; the drift adds the positive rate $v^2/(4D)$.

---

## 4. Proofs of the theorems

### 4.1 Proof of Theorem 3.1

**Step 1: subordination and Laplace transform.** By (1.13) and the independence of $U$ and $\sigma$,
$$
\mathbb E[e^{-s\tau}]
=\mathbb E\!\left[e^{-s\sigma(U)}\right]
=\mathbb E\!\left[\mathbb E(e^{-s\sigma(u)})\big|_{u=U}\right]
=\mathbb E\!\left[e^{-U s^\alpha}\right]
=F(s^\alpha),
$$
where $F(q)=\mathbb E[e^{-qU}]$ is given by Lemma 2.1. Therefore (2.2) gives (3.1) for real $s\ge0$, and analytic continuation in the half-plane $\mathrm{Re}\,s>0$ (both sides are analytic there because $\mathrm{Re}(s^\alpha)>0$) gives (3.1) for $\mathrm{Re}\,s\ge0$.

**Step 2: partial fractions (conditional series).** Put $z:=\mathrm{Pe}$, $q:=s^\alpha$ (so $\mathrm{Re}\,q>0$ for $\mathrm{Re}\,s>0$) and $w:=\sqrt{z^2+(L^2/D)q}$. Since $\mathrm{Re}(w^2)=z^2+(L^2/D)\mathrm{Re}\,q>0$, $w$ is not one of the poles $\pm i(2k+1)\pi/2$ of $\operatorname{sech}$. Hence (2.8) at this $w$ gives
$$
\mathbb E[e^{-s\tau}]
=\cosh z\sum_{k=0}^{\infty}
  \frac{(-1)^k(2k+1)\pi}{(2k+1)^2\pi^2/4+z^2+(L^2/D)q}.
$$
Since $(2k+1)^2\pi^2/4+z^2=(L^2/D)\mu_k$, this is (3.2). For fixed $q$ the moduli of the terms in (2.8) are eventually decreasing to $0$, so the series converges by the Leibniz test. It is not absolutely convergent: the $k$-th term of (3.2) has modulus
$$
\frac{|a_k|}{|q+\mu_k|}
=\frac{\cosh(z)(2k+1)\pi}
       {|z^2+(2k+1)^2\pi^2/4+(L^2/D)q|}
\sim \frac{4\cosh(z)}{(2k+1)\pi}\qquad(k\to\infty),
$$
whose sum diverges logarithmically.

At $q=0$ (so $w=z=\mathrm{Pe}$), the same identity (2.8) gives the convergent alternating-series identity
$$
\sum_{k=0}^{\infty}c_k
=\cosh(z)\sum_{k=0}^{\infty}
  \frac{(-1)^k(2k+1)\pi}{z^2+(2k+1)^2\pi^2/4}
=\cosh(z)\operatorname{sech}(z)=1.
\tag{4.1}
$$

**Step 3: survival series.** Fix $\mathrm{Re}\,q>0$. We claim the **absolutely convergent** identity
$$
1-F(q)=\sum_{k=0}^{\infty}c_k\,\frac{q}{q+\mu_k}.
\tag{4.1b}
$$
Indeed, $\sum_k c_k$ converges by (4.1), and $\sum_k a_k/(q+\mu_k)=F(q)$ is the convergent series (3.2) (with $q$ in place of $s^\alpha$). The termwise difference satisfies
$$
\left|c_k-\frac{a_k}{q+\mu_k}\right|
=\frac{|c_k|\,|q|}{|q+\mu_k|}
=O\bigl((2k+1)^{-3}\bigr)
\qquad(k\to\infty),
$$
because $|c_k|=O(k^{-1})$, $|q+\mu_k|\ge \mu_k+\mathrm{Re}\,q\ge\mu_k\asymp k^2$. Hence the difference series is absolutely summable, and termwise subtraction of the two convergent series gives (4.1b). In particular, the right side of (4.1b) converges absolutely for every $\mathrm{Re}\,q>0$.

Now from (1.13) and $\mathbb E[e^{-s\tau}]=F(s^\alpha)$, for $\mathrm{Re}\,s>0$ we have $\mathrm{Re}(s^\alpha)>0$ and therefore, by (4.1b) with $q=s^\alpha$,
$$
\int_0^\infty e^{-sN}S_\alpha(N)\,dN
=\frac{1-\mathbb E[e^{-s\tau}]}{s}
=\sum_{k=0}^{\infty}c_k\,
  \frac{s^{\alpha-1}}{s^\alpha+\mu_k}.
\tag{4.2}
$$
This series is absolutely convergent for $\mathrm{Re}\,s>0$, because $|s^\alpha+\mu_k|\ge\mu_k$ and
$\sum_k |c_k|/\mu_k\asymp\sum_k k^{-3}<\infty$.

For $N>0$, Lemma 2.3(1) and the bounds $|c_k|\le C/(2k+1)$, $\mu_k\asymp k^2$ give
$$
\sum_{k=0}^{\infty}|c_k|\,E_\alpha(-\mu_k N^\alpha)
\le C\sum_{k=0}^{\infty}\frac{1}{(2k+1)(1+\mu_k N^\alpha)}<\infty,
\tag{4.3}
$$
so the right side of (3.3) converges absolutely and defines a continuous function on $(0,\infty)$. By (2.7) and absolute convergence/Fubini, its Laplace transform is (4.2). Uniqueness of the Laplace transform for continuous functions on $(0,\infty)$ yields (3.3).

The probabilistic properties are immediate from (1.13): $S_\alpha(N)=\mathbb P(\sigma(U)>N)=\mathbb P(U>T_N)=\mathbb E[S_0(T_N)]$, where $S_0(u)=\mathbb P(U>u)$, and $T_N\in(0,\infty)$ a.s. for $N>0$, $T_N\downarrow0$ as $N\downarrow0$, $T_N\uparrow\infty$ as $N\uparrow\infty$. This gives continuity, monotonicity, $S_\alpha(0^+)=1$, $S_\alpha(N)\to0$, and $0<S_\alpha<1$. The identification with $\int p\,d\phi$ is the Caputo/subordination correspondence: the Laplace transform of the killed density is $s^{\alpha-1}(s^\alpha-\mathcal A^*)^{-1}\delta_0$, whose integral in $\phi$ is the Laplace transform (4.2). $\square$

### 4.2 Proof of Theorem 3.2

For $n\ge1$, the differentiated series of $F(q)=\sum_k a_k/(q+\mu_k)=\sum_k c_k\mu_k/(q+\mu_k)$ has $k$-th term $O(k^{-(2n+1)})$ uniformly on compact subsets of $|q|<\mu_0$, hence converges absolutely and uniformly there. Differentiating termwise at $q=0$ and using $F'(0)=-\mathbb E[U]$, $F''(0)=\mathbb E[U^2]$ from Lemma 2.1 gives
$$
-\sum_{k=0}^{\infty}\frac{c_k}{\mu_k}=F'(0)=-\mathbb E[U],
\qquad
2\sum_{k=0}^{\infty}\frac{c_k}{\mu_k^2}=F''(0)=\mathbb E[U^2],
$$
so the two sums below converge absolutely and
$$
\sum_{k=0}^{\infty}\frac{c_k}{\mu_k}=\mathbb E[U],
\qquad
\sum_{k=0}^{\infty}\frac{c_k}{\mu_k^2}=\frac{\mathbb E[U^2]}{2}.
\tag{4.4}
$$
By Lemma 2.3(2), for $x\ge1$,
$$
E_\alpha(-x)=\frac{1}{x\Gamma(1-\alpha)}
-\frac{1}{x^2\Gamma(1-2\alpha)}
+\frac{\rho_\alpha(x)}{x^3},
\qquad |\rho_\alpha(x)|\le K.
$$
Let $N$ be large enough that $\mu_0 N^\alpha\ge1$. Then all $x_k=\mu_kN^\alpha\ge1$, and multiplying by $c_k$ and summing (the remainder series is absolutely convergent since $\sum|c_k|/\mu_k^3<\infty$) gives
$$
S_\alpha(N)
=\frac{N^{-\alpha}}{\Gamma(1-\alpha)}\sum_{k=0}^{\infty}\frac{c_k}{\mu_k}
-\frac{N^{-2\alpha}}{\Gamma(1-2\alpha)}\sum_{k=0}^{\infty}\frac{c_k}{\mu_k^2}
+O(N^{-3\alpha}).
$$
Using (4.4) and (2.3),
$$
S_\alpha(N)
=\frac{\mathbb E[U]}{\Gamma(1-\alpha)}N^{-\alpha}
-\frac{\mathbb E[U^2]}{2\Gamma(1-2\alpha)}N^{-2\alpha}
+O(N^{-3\alpha}).
\tag{4.5}
$$
Substituting (2.3) into (4.5) gives (3.4)–(0.6). At $\alpha=\tfrac12$, $1/\Gamma(0)=0$ and the $N^{-2\alpha}=N^{-1}$ term is absent, as stated. The formula (0.5) at $\mathrm{Pe}=0$ is the continuous limit $\lim_{\mathrm{Pe}\to0}\tanh(\mathrm{Pe})/\mathrm{Pe}=1$, and (0.6) at $\mathrm{Pe}=0$ follows from $\tanh z=z-z^3/3+O(z^5)$, giving $[2\tanh^2z+\tanh z/z-1]/z^2\to 5/3$. Finally, $\tanh z/z$ is strictly decreasing on $(0,\infty)$ from $1$ to $0$, so the normalized tail coefficient is strictly smaller than the flat-plateau one for $v\ne0$. $\square$

### 4.3 Proof of Theorem 3.3

**Finite moments for $0<\beta<\alpha$.** By Lemma 2.2, conditional on $U$, $\tau\overset d=U^{1/\alpha}Z$ with $Z=\sigma(1)$ independent of $U$. For $\beta<\alpha$, $\mathbb E[Z^{\beta/\alpha}]=\Gamma(1-\beta/\alpha)/\Gamma(1-\beta)$ and $\mathbb E[U^{\beta/\alpha}]<\infty$ (indeed $U>0$ and all polynomial moments of $U$ are finite by Lemma 2.1; for the fractional exponent $p=\beta/\alpha\in(0,1)$ one may also use $U^p\le1+U$). Hence
$$
\mathbb E[\tau^\beta]
=\mathbb E\!\left[U^{\beta/\alpha}\right]\,
 \mathbb E\!\left[Z^{\beta/\alpha}\right]
=\frac{\Gamma(1-\beta/\alpha)}{\Gamma(1-\beta)}\,
 \mathbb E\!\left[U^{\beta/\alpha}\right],
\tag{4.6}
$$
which is the second equality in (0.8).

For $0<p<1$, the moment formula for a nonnegative random variable gives
$$
\mathbb E[U^p]=\frac{p}{\Gamma(1-p)}
\int_0^\infty(1-F(q))q^{-p-1}\,dq.
\tag{4.7}
$$
By the absolutely convergent identity (4.1b) proved above, $1-F(q)=\sum_{k=0}^{\infty}c_k q/(q+\mu_k)$ for $q>0$. Since
$\int_0^\infty q^{-p}/(q+\mu_k)\,dq=\mu_k^{-p}\pi/\sin(\pi p)$, termwise integration (justified by absolute convergence for $q>0$) and the reflection formula give
$$
\mathbb E[U^p]
=\frac{p}{\Gamma(1-p)}\frac{\pi}{\sin(\pi p)}
  \sum_{k=0}^{\infty}\frac{c_k}{\mu_k^p}
=\Gamma(1+p)\sum_{k=0}^{\infty}\frac{c_k}{\mu_k^p}.
\tag{4.8}
$$
Combining (4.6) and (4.8) with $p=\beta/\alpha$ gives (0.8). To get (0.10), substitute $q=s^\alpha$ in the moment identity
$\mathbb E[\tau^\beta]=\frac{\beta}{\Gamma(1-\beta)}\int_0^\infty(1-\mathbb E[e^{-s\tau}])s^{-\beta-1}ds$ and use (3.1).

**Divergence for $\beta\ge\alpha$.** For $\beta\ge\alpha$, Lemma 2.2 gives $\mathbb E[Z^{\beta/\alpha}]=+\infty$. Since $U>0$ almost surely and $U$ is positive with positive probability on every scale, $\mathbb E[U^{\beta/\alpha}Z^{\beta/\alpha}]=+\infty$, so $\mathbb E[\tau^\beta]=+\infty$. In particular $\mathbb E[\tau]=+\infty$ for every $0<\alpha<1$.

**Endpoint $\alpha=1$.** At $\alpha=1$, $T_N=N$, $\sigma(u)=u$ and $\tau=U$. From Lemma 2.1, $\mathbb E[U]<\infty$ and (2.3) gives (0.11). All polynomial moments of $U$ are finite because $F$ is analytic at $q=0$ (indeed $|q|<\mu_0$), as noted in Lemma 2.1. $\square$

---

## 5. Scope, limitations, and relation to archived work

### 5.1 What is proved and what is not claimed

- The result is for the controlled model (1.1)–(1.13): exact de Sitter background with constant $H>0$, a **linear potential tilt** giving a constant slow-roll drift $v=-V'/(3H^2)$, symmetric finite interval $(-L,L)$ with absorbing endpoints, initial point $\phi(0)=0$, and Caputo memory of order $0<\alpha<1$ implemented by an inverse $\alpha$-stable e-fold clock. It is the simplest nonzero-drift extension of the flat-plateau model of `smy57uud3/m1`.
- The drift is constant in field. Field-dependent slow-roll drift $V'(\phi)$ (curved potential), time-dependent $H$, multi-field stochastic inflation, inhomogeneous/volume-weighted eternal-inflation measures, and backreaction on the metric are outside the scope. We make no claim that the constant-drift model is a realistic inflationary potential.
- Only $0<\alpha<1$ (Caputo/subdiffusive order) is covered. Orders $1<\alpha<2$, Riemann–Liouville derivatives with other initial conditions, and space-fractional operators are not treated.
- The infinite mean for $0<\alpha<1$ is in e-fold time $N$; because $H$ is constant, the same holds for proper time $t=N/H$. No claim is made about physical volume or observational comparison.
- The fractional clock is a model assumption (a continuous-time random-walk/subordination closure), not derived from a fundamental generally covariant action. No literature-priority claim is made; no archived result is re-proved as a new theorem.

### 5.2 Relation to archived work

- **`smy57uud3/m1`** (fractional stochastic inflation on a bounded flat plateau): its model has $V'=0$ and proves the exact survival series, tail constants $C_1=L^2/(2D\Gamma(1-\alpha))$, $C_2=-5L^4/(24D^2\Gamma(1-2\alpha))$, and the moment dichotomy. It explicitly lists "no slow-roll drift $V'\ne0$" as a limitation. The present report supplies the constant-drift extension: a new Laplace transform (3.1), new tilted spectral series (3.2)–(3.3), tilt-dependent tail constants (0.5)–(0.6), and the moment formula (0.8)–(0.10). At $\mathrm{Pe}=0$ all formulas reduce to those of `smy57uud3/m1`. The classical Mittag–Leffler and partial-fraction lemmas used here are quoted from `smy57uud3/m1`/standard references, not claimed as new.
- **Other archived volumes** (`results/fractional_general_relativity_findings*`, `results/fractional_cosmology_findings/swarm_smy57uud3_m2...m8`, `results/fractional_pde_findings*`, `results/fractional_quantum_mechanics_findings*`, `results/fractional_operator_spectral_theory_findings.tex`): their cosmology parts treat exact Caputo-FLRW backgrounds, perturbations, point-lens time delays, slow-roll observables, apparent-horizon thermodynamics, PBH evaporation, FLRW rigidity, and minisuperspace saddles. None analyzes a coarse-grained stochastic inflaton with nonzero drift or its first-passage law; no archived theorem is used as a black box here.
- **Current swarm directions**: d1 (scalar perturbations on FLRW), d2 (Raychaudhuri), d3 (PBH evaporation), d4 (slow-roll observables), d6 (horizons), d7 (tensor modes), d8 (Wheeler–DeWitt) are disjoint from the present field-space first-passage problem.

---

## Appendix A. Notation

- $H>0$: constant de Sitter Hubble rate; $D=H^2/(8\pi^2)$: e-fold diffusion coefficient.
- $v=-V'/(3H^2)\in\mathbb R$: constant slow-roll drift; $L>0$: half-width of the absorbing interval $(-L,L)$.
- $\mathrm{Pe}=vL/(2D)$: dimensionless drift (Péclet) parameter; formulas are even in $\mathrm{Pe}$.
- $0<\alpha<1$: Caputo order; $E_\alpha(z)=\sum_{n\ge0}z^n/\Gamma(\alpha n+1)$.
- $\lambda_k=\frac{D(2k+1)^2\pi^2}{4L^2}$, $\mu_k=\lambda_k+\frac{v^2}{4D}=\frac{D}{L^2}(\mathrm{Pe}^2+\frac{(2k+1)^2\pi^2}{4})$.
- $a_k=\cosh(\mathrm{Pe})(-1)^k(2k+1)\pi D/L^2$, $c_k=a_k/\mu_k$.
- $U$: operational exit time of the drifted Brownian motion $X(u)=vu+\sqrt{2D}W(u)$; $\sigma$: $\alpha$-stable subordinator; $\tau=\sigma(U)$.
- $S_\alpha(N)=\mathbb P(\tau>N)$; $F(q)=\mathbb E[e^{-qU}]$.

## Appendix B. Verification

The deterministic script `verify.py` (output in `verify_output.txt`) checks: the symbolic ODE and boundary conditions for (2.1); the symbolic derivative formulas (2.3) and their flat limit; the partial-fraction identity and spectral sums; the spectral survival series against numerical inverse Laplace transforms; a Caputo L1 finite-difference solution of (1.9) with drift against the exact series; the two-term tail (3.4)–(0.6) and its flat limit; the fractional moment formulas (0.8)–(0.10); the divergence of the mean via truncated-mean scaling; and the $\alpha=1$ endpoint. The run ends with `ALL CHECKS PASSED`.
