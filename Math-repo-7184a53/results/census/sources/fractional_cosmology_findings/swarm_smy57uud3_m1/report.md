# Fractional stochastic inflation on a bounded plateau: exact survival law, heavy tail, and infinite mean duration under Caputo memory

**Member:** `m1`  
**Swarm:** `smy57uud3`  
**Direction:** `d9`  
**Status:** one narrow, self-contained result in an explicitly defined model. No literature-priority claim is made; archived inputs and classical inputs are separated in `sources.md`.

---

## 0. Result in one paragraph

We consider the standard equilibrium stochastic-inflation description of a coarse-grained inflaton on a finite flat plateau, with constant de Sitter Hubble rate $H>0$, absorbing end-of-inflation boundaries at $\phi=\pm L$, and diffusion coefficient $D=H^2/(8\pi^2)$ per e-fold. We replace the ordinary Markovian e-fold clock by a Caputo time-fractional clock of order $0<\alpha<1$; equivalently, the coarse-grained field is a Brownian motion subordinated by the inverse of an independent $\alpha$-stable subordinator, and its density solves the Caputo fractional Fokker–Planck equation ${}^C D_N^\alpha p=D\partial_\phi^2p$ on $(-L,L)$ with Dirichlet boundaries. Let $\tau$ be the number of e-folds until first exit from the plateau. We prove:

1. **Exact survival law.** $\tau<\infty$ almost surely, and for every $N>0$
   $$
   S_\alpha(N):=\mathbb P(\tau>N)
   =\sum_{k=0}^{\infty}\frac{4(-1)^k}{(2k+1)\pi}\,
   E_\alpha\!\left(-\lambda_k N^\alpha\right),
   \qquad
   \lambda_k:=\frac{D(2k+1)^2\pi^2}{4L^2},
   \tag{0.1}
   $$
   where $E_\alpha(z)=\sum_{n\ge0}z^n/\Gamma(\alpha n+1)$ is the Mittag–Leffler function. The series converges absolutely for every $N>0$, and $S_\alpha$ is continuous, positive, non-increasing, with $S_\alpha(0^+)=1$ and $S_\alpha(N)\to0$ as $N\to\infty$.
2. **Exact Laplace transform and Caputo correspondence.**
   $$
   \mathbb E[e^{-s\tau}]
   =\operatorname{sech}\!\left(\frac{L s^{\alpha/2}}{\sqrt D}\right),
   \qquad \operatorname{Re}s\ge0
   \tag{0.2}
   $$
   (principal branch), with the partial-fraction representation
   $$
   \mathbb E[e^{-s\tau}]
   =\sum_{k=0}^{\infty}
   \frac{(-1)^kD\pi(2k+1)/L^2}{s^\alpha+\lambda_k},
   \qquad \operatorname{Re}s>0.
   \tag{0.3}
   $$
3. **Sharp heavy tail with explicit constants.** As $N\to\infty$,
   $$
   S_\alpha(N)=C_\alpha N^{-\alpha}+C_{2,\alpha}N^{-2\alpha}
   +O(N^{-3\alpha}),
   \tag{0.4}
   $$
   where
   $$
   C_\alpha:=\frac{L^2}{2D\,\Gamma(1-\alpha)}
   =\frac{4\pi^2L^2}{H^2\,\Gamma(1-\alpha)},
   \qquad
   C_{2,\alpha}:=-\frac{5L^4}{24D^2\,\Gamma(1-2\alpha)},
   \tag{0.5}
   $$
   and $1/\Gamma(0)=0$ is understood at $\alpha=\tfrac12$ (so the second term is absent there). In particular,
   $$
   \lim_{N\to\infty}N^\alpha S_\alpha(N)=\frac{L^2}{2D\,\Gamma(1-\alpha)}.
   \tag{0.6}
   $$
4. **Complete moment dichotomy.** For every $0<\alpha<1$ and every $\beta\ge\alpha$,
   $$
   \mathbb E[\tau^\beta]=+\infty;
   \qquad\text{in particular}\qquad \mathbb E[\tau]=+\infty.
   \tag{0.7}
   $$
   For $0<\beta<\alpha$, the moment is finite and explicitly
   $$
   \mathbb E[\tau^\beta]
   =\frac{\Gamma(1-\beta/\alpha)}{\Gamma(1-\beta)}
   \,\Gamma(1+\beta/\alpha)
   \left(\frac{4L^2}{D\pi^2}\right)^{\beta/\alpha}
   \frac{4}{\pi}\,
   \beta_D\!\left(1+\frac{2\beta}{\alpha}\right),
   \tag{0.8}
   $$
   where $\beta_D(s)=\sum_{k=0}^\infty(-1)^k/(2k+1)^s$ is the Dirichlet beta function. The moment formula is equivalently
   $$
   \mathbb E[\tau^\beta]
   =\frac{\beta}{\alpha}\,
   \frac{\Gamma(\beta/\alpha)\Gamma(1-\beta/\alpha)}{\Gamma(1-\beta)}
   \sum_{k=0}^{\infty}\frac{b_k}{\lambda_k^{\,\beta/\alpha}},
   \qquad
   b_k:=\frac{4(-1)^k}{(2k+1)\pi}.
   \tag{0.9}
   $$
5. **Sharp Markov endpoint.** At $\alpha=1$, the clock is deterministic, $\tau=U$ is the ordinary Brownian exit time,
   $$
   \mathbb E[\tau]=\frac{L^2}{2D}=\frac{4\pi^2L^2}{H^2}<\infty,
   \tag{0.10}
   $$
   and all moments are finite:
   $$
   \mathbb E[\tau^p]
   =\Gamma(p+1)\frac{4}{\pi}
   \left(\frac{4L^2}{D\pi^2}\right)^p
   \beta_D(2p+1),\qquad p>0.
   \tag{0.11}
   $$
   Thus $\alpha=1$ is a genuine threshold: every genuine Caputo memory order $0<\alpha<1$ makes inflation end almost surely but with an infinite mean duration, while the Markovian model has finite mean $4\pi^2L^2/H^2$.

All statements concern this controlled model only; the precise scope and limitations are listed in Section~5.

---

## 1. The model: stochastic inflation with a fractional e-fold clock

### 1.1 Standard equilibrium stochastic inflation

Consider an exact de Sitter inflationary phase with constant Hubble rate $H>0$, and let $N$ denote e-fold time. On superhorizon scales the coarse-grained inflaton $\phi$ obeys the Starobinsky–Yokoyama Langevin equation
$$
\frac{d\phi}{dN}=-\frac{V'(\phi)}{3H^2}+\frac{H}{2\pi}\,\xi(N),
\qquad
\langle \xi(N)\xi(N')\rangle=\delta(N-N'),
\tag{1.1}
$$
with the Stratonovich interpretation. We take the plateau approximation $V'=0$ (no drift) and restrict $\phi$ to the finite interval $(-L,L)$; the endpoints are absorbing: inflation is declared to end when $|\phi|$ first reaches $L$. The noise strength corresponds to the diffusion coefficient
$$
D:=\frac{H^2}{8\pi^2}>0,
\tag{1.2}
$$
i.e. the generator of the Markovian coarse-grained field is $D\partial_\phi^2$.

The model with (1.1) and $V'=0$ is the standard equilibrium random-walk approximation to stochastic inflation on a plateau. It is not claimed to be a complete inflationary potential; the fixed absorbing walls at $\pm L$ encode the finite field range on which the drift can be neglected.

### 1.2 Caputo memory as a subordinated e-fold clock

Fix $0<\alpha<1$. Let $\sigma(u)$, $u\ge0$, be a standard $\alpha$-stable subordinator, normalized by
$$
\mathbb E\!\left[e^{-s\sigma(u)}\right]=e^{-u s^\alpha},
\qquad s\ge0,
\tag{1.3}
$$
and let $T_N$, $N\ge0$, be its inverse:
$$
T_N:=\inf\{u\ge0:\sigma(u)>N\}.
\tag{1.4}
$$
Let $W(u)$ be a standard Brownian motion with $\mathbb E[W(u)^2]=u$ (generator $\tfrac12\partial_x^2$), independent of $\sigma$, and define the operational Brownian field
$$
X(u):=\sqrt{2D}\,W(u),
\qquad \text{generator }D\partial_x^2.
\tag{1.5}
$$
The **fractional stochastic inflaton** is the time-changed process
$$
\phi(N):=X(T_N)=\sqrt{2D}\,W(T_N),\qquad N\ge0,
\tag{1.6}
$$
started at $\phi(0)=0$. The process is continuous and non-Markovian in physical e-fold time $N$; the random operational time $T_N$ is the inverse stable clock. Its one-dimensional density $p(\phi,N)$ has Laplace transform in $N$
$$
\int_0^\infty e^{-sN}p(\phi,N)\,dN
=s^{\alpha-1}\left(s^\alpha-D\partial_\phi^2\right)^{-1}\delta_0,
\tag{1.7}
$$
which is the Laplace-domain form of the Caputo fractional Fokker–Planck equation
$$
{}^C D_N^\alpha p=D\,\partial_\phi^2p
\quad\text{on }(-L,L),
\qquad p(\pm L,N)=0,
\qquad p(\phi,0)=\delta(\phi),
\tag{1.8}
$$
where, for $0<\alpha<1$ and absolutely continuous $f$,
$$
{}^C D_N^\alpha f(N)
=\frac{1}{\Gamma(1-\alpha)}
\int_0^N (N-u)^{-\alpha}f'(u)\,du
\tag{1.9}
$$
is the Caputo derivative. Equation (1.8) is understood in the standard Laplace/test-function sense because of the singular initial datum; identity (1.7) is the precise meaning used below. The equivalence of (1.6) and (1.8) is the classical subordination representation of the fractional diffusion equation; see `sources.md`.

We define the first-exit (inflation-ending) time by
$$
\tau:=\inf\{N\ge0:|\phi(N)|\ge L\}.
\tag{1.10}
$$
We also introduce the operational Brownian exit time
$$
U:=\inf\{u\ge0:|X(u)|\ge L\}
=\inf\{u\ge0:\sqrt{2D}\,|W(u)|\ge L\}.
\tag{1.11}
$$

**Remark 1.1 (Meaning of “memory”).** The fractional order enters the e-fold clock of the coarse-grained stochastic field, not the FLRW metric or the Friedmann constraint. Physically, (1.6) is the continuous-time random-walk/subordination model in which the coarse-grained inflaton evolves in operational steps separated by heavy-tailed waiting times; the Markovian stochastic inflation of (1.1) is recovered exactly at $\alpha=1$.

---

## 2. Classical lemmas

We collect the standard one-dimensional facts used in the proof. All are proved here or reduced to elementary computations, so that the report is self-contained apart from the classical definitions of Caputo calculus and inverse subordinators (recorded in `sources.md`).

### Lemma 2.1 (Brownian exit from an interval)

Let $X(u)=\sqrt{2D}\,W(u)$ with generator $D\partial_x^2$ on $(-L,L)$, let $U$ be the exit time (1.11), and start at $x\in(-L,L)$. Put
$$
\lambda_k:=\frac{D(2k+1)^2\pi^2}{4L^2},\qquad
b_k:=\frac{4(-1)^k}{(2k+1)\pi},\qquad k=0,1,2,\dots
\tag{2.1}
$$

1. For every $v\ge0$,
   $$
   \mathbb E_x[e^{-vU}]
   =\frac{\cosh\!\left(x\sqrt{v/D}\right)}
          {\cosh\!\left(L\sqrt{v/D}\right)} ,
   \qquad\text{so}\qquad
   \mathbb E_0[e^{-vU}]
   =\operatorname{sech}\!\left(L\sqrt{v/D}\right).
   \tag{2.2}
   $$
2. For every $u>0$,
   $$
   S_0(u):=\mathbb P_0(U>u)
   =\sum_{k=0}^{\infty}b_k e^{-\lambda_k u},
   \tag{2.3}
   $$
   the series converging absolutely on $(0,\infty)$.
3. For every $p>0$,
   $$
   \mathbb E_0[U^p]
   =\Gamma(p+1)\,\frac{4}{\pi}
   \left(\frac{4L^2}{D\pi^2}\right)^p
   \beta_D(2p+1),
   \tag{2.4}
   $$
   where $\beta_D(s)=\sum_{k=0}^\infty(-1)^k/(2k+1)^s$ (convergent for $s>0$). In particular,
   $$
   \mathbb E_0[U]=\frac{L^2}{2D},\qquad
   \mathbb E_0[U^2]=\frac{5L^4}{12D^2}.
   \tag{2.5}
   $$

**Proof.** (1) For fixed $v\ge0$, the function $u_v(x):=\mathbb E_x[e^{-vU}]$ satisfies $D u_v''=v u_v$ on $(-L,L)$ with $u_v(\pm L)=1$ (Dynkin's formula applied to $e^{-v(t\wedge U)}u_v(X_{t\wedge U})$, or the Feynman–Kac formula). The even solution is $\cosh(x\sqrt{v/D})/\cosh(L\sqrt{v/D})$.

(2) The transition density of $X$ killed at $\pm L$ has the Dirichlet eigenbasis
$$
\psi_k(x)=L^{-1/2}\sin\!\left(\frac{(2k+1)\pi(x+L)}{2L}\right),
\qquad
D\,\psi_k''=-\lambda_k\psi_k,
$$
with $\psi_k(\pm L)=0$. Hence the survival probability starting at $0$ is
$$
S_0(u)=\sum_{k=0}^{\infty}e^{-\lambda_k u}\psi_k(0)\int_{-L}^{L}\psi_k(x)\,dx.
$$
Now $\psi_k(0)=L^{-1/2}(-1)^k$ and
$\int_{-L}^{L}\psi_k(x)\,dx=4\sqrt L/((2k+1)\pi)$, so the coefficient is $b_k=4(-1)^k/((2k+1)\pi)$. Since $|b_k|\le4/((2k+1)\pi)$ and $\lambda_k\asymp k^2$, the series is absolutely convergent for every $u>0$.

(3) Because $U$ has all moments (e.g. by (2.3) and the Gaussian decay of the heat kernel), we may integrate termwise:
$$
\mathbb E_0[U^p]
=p\int_0^\infty u^{p-1}S_0(u)\,du
=p\,\Gamma(p)\sum_{k=0}^{\infty}\frac{b_k}{\lambda_k^p}.
$$
The interchange is justified by $\sum_k|b_k|\int_0^\infty u^{p-1}e^{-\lambda_ku}du=\Gamma(p)\sum_k|b_k|\lambda_k^{-p}<\infty$ for $p>0$. Substituting (2.1),
$$
\sum_{k=0}^{\infty}\frac{b_k}{\lambda_k^p}
=\frac{4}{\pi}\left(\frac{4L^2}{D\pi^2}\right)^p
\sum_{k=0}^{\infty}\frac{(-1)^k}{(2k+1)^{2p+1}}
=\frac{4}{\pi}\left(\frac{4L^2}{D\pi^2}\right)^p\beta_D(2p+1),
$$
which gives (2.4) since $p\Gamma(p)=\Gamma(p+1)$. For $p=1$, $\beta_D(3)=\pi^3/32$ gives $\mathbb E[U]=4/\pi\cdot(4L^2/(D\pi^2))\cdot\pi^3/32=L^2/(2D)$; for $p=2$, $\beta_D(5)=5\pi^5/1536$ gives $\mathbb E[U^2]=5L^4/(12D^2)$. $\square$

### Lemma 2.2 (Inverse stable subordinator)

Let $\sigma$ and $T_N$ be as in (1.3)–(1.4), and put $Z:=\sigma(1)$.

1. For every $v\ge0$ and $N\ge0$,
   $$
   \mathbb E[e^{-vT_N}]=E_\alpha(-vN^\alpha),
   \qquad
   \int_0^\infty e^{-sN}\mathbb E[e^{-vT_N}]\,dN
   =\frac{s^{\alpha-1}}{s^\alpha+v},
   \quad \operatorname{Re}s>0.
   \tag{2.6}
   $$
2. For $N>0$, $T_N$ has a density $h_N(u)$ whose Laplace transform in $N$ is
   $$
   \int_0^\infty e^{-sN}h_N(u)\,dN=s^{\alpha-1}e^{-u s^\alpha},
   \qquad u>0,\quad \operatorname{Re}s>0.
   \tag{2.7}
   $$
3. For $\beta>0$, $\mathbb E[Z^\beta]<\infty$ if and only if $0<\beta<\alpha$, and in that case
   $$
   \mathbb E[Z^\beta]
   =\frac{\Gamma(1-\beta/\alpha)}{\Gamma(1-\beta)}.
   \tag{2.8}
   $$
   For $\beta\ge\alpha$, $\mathbb E[Z^\beta]=+\infty$.

**Proof.** By the definition $T_N=\inf\{v:\sigma(v)>N\}$ and monotonicity of $\sigma$, we have $T_N>u$ if and only if $\sigma(u)\le N$; hence $P(T_N>u)=P(\sigma(u)\le N)$. For $s>0$,
$$
\int_0^\infty e^{-sN}P(T_N>u)\,dN
=\int_0^\infty e^{-sN}\mathbb E[\mathbf 1_{\{\sigma(u)\le N\}}]\,dN
=\frac1s\,\mathbb E[e^{-s\sigma(u)}]
=\frac{e^{-u s^\alpha}}{s}.
\tag{2.9}
$$
For a nonnegative random variable $Y$, $1-e^{-vY}=v\int_0^\infty e^{-vu}\mathbf 1_{\{Y>u\}}du$. Applying this to $Y=T_N$ and taking the Laplace transform in $N$,
$$
\int_0^\infty e^{-sN}\mathbb E[e^{-vT_N}]\,dN
=\frac1s-v\int_0^\infty e^{-vu}\frac{e^{-u s^\alpha}}{s}\,du
=\frac1s-\frac{v}{s(s^\alpha+v)}
=\frac{s^{\alpha-1}}{s^\alpha+v},
$$
which is (2.6) after using the classical Laplace transform
$\int_0^\infty e^{-sN}E_\alpha(-vN^\alpha)dN=s^{\alpha-1}/(s^\alpha+v)$.

(2) It is standard (and follows by differentiating (2.9) in $u$ when the inverse stable density exists) that $T_N$ has a density $h_N$ satisfying $\int_u^\infty h_N(w)dw=P(T_N>u)$. Taking Laplace in $N$ and differentiating in $u$ gives
$-\int_0^\infty e^{-sN}h_N(u)dN=\partial_u(e^{-u s^\alpha}/s)=-s^{\alpha-1}e^{-u s^\alpha}$, hence (2.7).

(3) Fix $0<\beta<1$. The elementary identity
$$
x^\beta=\frac{\beta}{\Gamma(1-\beta)}
\int_0^\infty (1-e^{-sx})s^{-\beta-1}\,ds,
\qquad x\ge0,
\tag{2.10}
$$
combined with Tonelli's theorem (all integrands are nonnegative) gives
$$
\mathbb E[Z^\beta]
=\frac{\beta}{\Gamma(1-\beta)}
\int_0^\infty (1-e^{-s^\alpha})s^{-\beta-1}\,ds.
$$
The substitution $u=s^\alpha$ turns this into
$$
\mathbb E[Z^\beta]
=\frac{\beta}{\alpha\Gamma(1-\beta)}
\int_0^\infty (1-e^{-u})u^{-\beta/\alpha-1}\,du.
\tag{2.11}
$$
The integral converges at $u\to0$ if and only if $\beta/\alpha<1$ (it always converges at $u\to\infty$ for $\beta>0$). For $0<\beta<\alpha$, integration by parts gives
$$
\int_0^\infty(1-e^{-u})u^{-\beta/\alpha-1}\,du
=\frac{\Gamma(1-\beta/\alpha)}{\beta/\alpha},
$$
and (2.8) follows. For $\alpha\le\beta<1$, the integral in (2.11) diverges at $u=0$, so $\mathbb E[Z^\beta]=\infty$. For $\beta\ge1$, choose $\beta_0\in(\alpha,1)$. The preceding divergence gives $\mathbb E[Z^{\beta_0}]=+\infty$, and since $Z\ge Z^{\beta_0}\mathbf 1_{\{Z\ge1\}}$ we get $\mathbb E[Z]=+\infty$. Then $Z^\beta\ge Z\mathbf 1_{\{Z\ge1\}}$ for $\beta\ge1$, so $\mathbb E[Z^\beta]=+\infty$ as well. $\square$

### Lemma 2.3 (Mittag–Leffler function for $0<\alpha<1$)

For $0<\alpha<1$ and $x\ge0$:

1. The integral representation
   $$
   E_\alpha(-x)
   =\frac{\sin(\pi\alpha)}{\pi}
   \int_0^\infty
   \frac{r^{\alpha-1}e^{-x^{1/\alpha}r}}
        {r^{2\alpha}+2r^\alpha\cos(\pi\alpha)+1}\,dr
   \tag{2.12}
   $$
   holds; consequently $E_\alpha(-x)>0$, $E_\alpha(-x)$ is strictly decreasing in $x\ge0$, and $E_\alpha(0)=1$.
2. There is a constant $C_\alpha<\infty$ such that
   $$
   0<E_\alpha(-x)\le\frac{C_\alpha}{1+x},
   \qquad x\ge0.
   \tag{2.13}
   $$
3. As $x\to\infty$,
   $$
   E_\alpha(-x)
   =\frac{1}{x\,\Gamma(1-\alpha)}
   -\frac{1}{x^2\,\Gamma(1-2\alpha)}
   +O(x^{-3}),
   \tag{2.14}
   $$
   where $1/\Gamma(0)=0$ at $\alpha=\tfrac12$.

**Proof.** The representation (2.12) is the standard branch-cut representation of the Mittag–Leffler function: deforming the Bromwich contour for the inverse Laplace transform of $s^{\alpha-1}/(s^\alpha+1)$ around the negative real branch cut $s=-r$, $r>0$, the jump across the cut equals $2i\sin(\pi\alpha)r^{\alpha-1}/(r^{2\alpha}+2r^\alpha\cos\pi\alpha+1)$, which gives (2.12) with $t=x^{1/\alpha}$; see `sources.md`. Its denominator satisfies
$r^{2\alpha}+2r^\alpha\cos(\pi\alpha)+1=(r^\alpha+\cos\pi\alpha)^2+\sin^2\pi\alpha>0$, so the integrand is positive and (2.12) immediately gives positivity. Differentiating in $x$ brings a factor $-r/\alpha\,x^{1/\alpha-1}$ times a positive integrand, so $E_\alpha(-x)$ is strictly decreasing (and continuous). At $x=0$, (2.12) reduces to a standard Beta integral equal to $1$.

For (2.14), set $t:=x^{1/\alpha}\to\infty$. Near $r=0$,
$$
\frac{1}{1+2r^\alpha\cos(\pi\alpha)+r^{2\alpha}}
=1-2r^\alpha\cos(\pi\alpha)+O(r^{2\alpha}).
$$
Watson's lemma applied to (2.12) then yields
$$
E_\alpha(-x)
=\frac{\sin\pi\alpha}{\pi}
\left[
\Gamma(\alpha)t^{-\alpha}
-2\cos(\pi\alpha)\Gamma(2\alpha)t^{-2\alpha}
+O(t^{-3\alpha})
\right].
$$
Since $t^{-\alpha}=x^{-1}$, $t^{-2\alpha}=x^{-2}$, the reflection formulas
$\Gamma(\alpha)\Gamma(1-\alpha)=\pi/\sin(\pi\alpha)$ and
$\Gamma(2\alpha)\Gamma(1-2\alpha)=\pi/\sin(2\pi\alpha)$ give (2.14). Finally, (2.13) follows from (2.14) for $x\ge1$ and from continuity and positivity on the compact interval $[0,1]$. $\square$

**Corollary 2.4 (Laplace transform of a single mode).** For $\lambda>0$,
$$
\int_0^\infty e^{-sN}E_\alpha(-\lambda N^\alpha)\,dN
=\frac{s^{\alpha-1}}{s^\alpha+\lambda},
\qquad \operatorname{Re}s>0.
\tag{2.15}
$$
This is the classical Mittag–Leffler Laplace transform; it is also (2.6) with $v=\lambda$. For completeness, for real $s>\lambda^{1/\alpha}$ one may integrate the defining series term by term:
$$
\int_0^\infty e^{-sN}\sum_{n=0}^{\infty}\frac{(-\lambda)^nN^{\alpha n}}{\Gamma(\alpha n+1)}\,dN
=\sum_{n=0}^{\infty}\frac{(-\lambda)^n}{s^{\alpha n+1}}
=\frac{s^{\alpha-1}}{s^\alpha+\lambda},
$$
the sum being absolutely convergent when $\lambda/s^\alpha<1$. Both sides are analytic in $\operatorname{Re}s>0$ (for the left side use $0<E_\alpha(-\lambda N^\alpha)\le1$ and dominated convergence), so the identity extends to all $\operatorname{Re}s>0$.

---

## 3. Main results

### Theorem 3.1 (Exact first-passage law and its Laplace transform)

Let $\tau$ be the exit time (1.10) of the fractional stochastic inflaton (1.6). Then:

1. $\tau<\infty$ almost surely, and for every $N>0$ the survival probability is given by the absolutely convergent series
   $$
   S_\alpha(N)=\mathbb P(\tau>N)
   =\sum_{k=0}^{\infty}b_k\,E_\alpha(-\lambda_kN^\alpha),
   \tag{3.1}
   $$
   with $b_k$ and $\lambda_k$ as in (2.1). The function $S_\alpha$ is continuous on $(0,\infty)$, $0<S_\alpha(N)<1$, $S_\alpha$ is non-increasing, $S_\alpha(0^+)=1$, and $S_\alpha(N)\to0$ as $N\to\infty$.
2. Its Laplace transform is
   $$
   \int_0^\infty e^{-sN}S_\alpha(N)\,dN
   =s^{\alpha-1}\sum_{k=0}^{\infty}\frac{b_k}{s^\alpha+\lambda_k},
   \qquad \operatorname{Re}s>0.
   \tag{3.2}
   $$
3. The exit time has the exact Laplace transform
   $$
   \mathbb E[e^{-s\tau}]
   =\operatorname{sech}\!\left(\frac{L s^{\alpha/2}}{\sqrt D}\right),
   \qquad \operatorname{Re}s\ge0,
   \tag{3.3}
   $$
   and, for $\operatorname{Re}s>0$, the partial-fraction expansion (0.3).
4. The density $p(\phi,N)$ of $\phi(N)$ killed at $\pm L$ obeys the Caputo fractional Fokker–Planck equation (1.8), and
   $$
   S_\alpha(N)=\int_{-L}^{L}p(\phi,N)\,d\phi.
   \tag{3.4}
   $$

**Proof.** Let $U$ be the operational exit time (1.11). Because the Brownian path is continuous, the subordinated path reaches $\pm L$ at the physical time at which the operational clock first reaches $U$. Since $T_N$ is the inverse of $\sigma$, $\{T_N\ge U\}=\{N\ge\sigma(U)\}$, and $U$ is a continuity point of $\sigma$ almost surely (the jump times of $\sigma$ are countable and $U$ is independent of $\sigma$ and has a continuous distribution). Thus
$$
\tau=\sigma(U)\quad\text{a.s.}
\tag{3.5}
$$
Since $U<\infty$ a.s. and $\sigma(u)<\infty$ a.s. for every finite $u$, we have $\tau<\infty$ a.s.

Moreover,
$$
S_\alpha(N)=\mathbb P(\sigma(U)>N)
=\mathbb P(U>T_N)
=\mathbb E\left[S_0(T_N)\right],
\tag{3.6}
$$
where we used that $U$ is independent of $T_N$ and $S_0(u)=\mathbb P(U>u)$.

*Spectral representation.* By Lemma 2.2(2), $T_N$ has density $h_N$, so
$$
\int_0^\infty e^{-sN}S_\alpha(N)\,dN
=\int_0^\infty S_0(u)
  \left(\int_0^\infty e^{-sN}h_N(u)\,dN\right)du
=s^{\alpha-1}\int_0^\infty S_0(u)e^{-u s^\alpha}\,du.
$$
Insert (2.3), justified by absolute convergence
$\sum_k|b_k|\int_0^\infty e^{-(\lambda_k+\operatorname{Re}s^\alpha)u}du<\infty$:
$$
\int_0^\infty e^{-sN}S_\alpha(N)\,dN
=s^{\alpha-1}\sum_{k=0}^{\infty}
\frac{b_k}{s^\alpha+\lambda_k},
\qquad \operatorname{Re}s>0.
\tag{3.7}
$$
For $\operatorname{Re}s>0$ one has $\operatorname{Re}(s^\alpha)>0$ (principal branch), so the denominator never vanishes. Now (2.15) reads
$\mathcal L_N\{E_\alpha(-\lambda_kN^\alpha)\}(s)=s^{\alpha-1}/(s^\alpha+\lambda_k)$. By Lemma 2.3(2),
$$
\sum_{k=0}^{\infty}|b_k|\,E_\alpha(-\lambda_kN^\alpha)
\le C_\alpha\sum_{k=0}^{\infty}\frac{|b_k|}{1+\lambda_kN^\alpha}<\infty
\quad(N>0),
$$
so the right side of (3.1) converges absolutely and defines a continuous function of $N>0$. Its Laplace transform is (3.7) by absolute convergence and (2.15). Uniqueness of the Laplace transform gives (3.1) and (3.2).

The qualitative properties follow either from (3.6) or from (3.1): $S_0(u)>0$ for $u>0$, $S_0(u)\downarrow0$, and $T_N\in(0,\infty)$ a.s. for $N>0$, so $0<S_\alpha(N)<1$; $T_N$ is non-decreasing in $N$ and $S_0$ is non-increasing, hence $S_\alpha$ is non-increasing. As $N\downarrow0$, $T_N\downarrow0$ a.s. and $S_0(T_N)\to1$, so $S_\alpha(0^+)=1$; as $N\to\infty$, $T_N\to\infty$ a.s. and $S_0(T_N)\to0$, so $S_\alpha(N)\to0$ by dominated convergence.

*Laplace transform of $\tau$.* By (3.5) and the independence of $U$ and $\sigma$,
$$
\mathbb E[e^{-s\tau}]
=\mathbb E\!\left[e^{-s\sigma(U)}\right]
=\mathbb E\!\left[e^{-U s^\alpha}\right]
=\operatorname{sech}\!\left(L\sqrt{s^\alpha/D}\right)
=\operatorname{sech}\!\left(\frac{L s^{\alpha/2}}{\sqrt D}\right),
$$
where Lemma 2.1(1) was applied with $v=s^\alpha$ (for real $s\ge0$, then by analytic continuation for $\operatorname{Re}s\ge0$ using the principal branch). The partial-fraction identity
$$
\operatorname{sech}z
=\sum_{k=0}^{\infty}
\frac{(-1)^k(2k+1)\pi}{(2k+1)^2\pi^2/4+z^2}
\tag{3.8}
$$
with $z=L s^{\alpha/2}/\sqrt D$ gives (0.3), because
$(2k+1)^2\pi^2/4+z^2=(L^2/D)(s^\alpha+\lambda_k)$.

*Caputo correspondence.* The Laplace transform (1.7) of the killed density is exactly the solution of the Laplace-transformed fractional Fokker–Planck equation: applying $\mathcal L_N$ to ${}^C D_N^\alpha p=D\partial_\phi^2p$ with initial $\delta_0$ gives $s^\alpha\tilde p-s^{\alpha-1}\delta_0=D\partial_\phi^2\tilde p$, i.e.
$\tilde p=s^{\alpha-1}(s^\alpha-D\partial_\phi^2)^{-1}\delta_0$. Integrating (1.7) in $\phi$ and using (3.6) gives (3.4). $\square$

### Theorem 3.2 (Sharp heavy tail with explicit constants)

For $0<\alpha<1$, as $N\to\infty$,
$$
S_\alpha(N)
=\frac{L^2}{2D\,\Gamma(1-\alpha)}\,N^{-\alpha}
-\frac{5L^4}{24D^2\,\Gamma(1-2\alpha)}\,N^{-2\alpha}
+O(N^{-3\alpha}),
\tag{3.9}
$$
with $1/\Gamma(0)=0$ at $\alpha=\tfrac12$. In particular, (0.6) holds.

**Proof.** By (2.14) with $x=\lambda_kN^\alpha$, there is a constant $K_\alpha$ such that for all $x\ge1$,
$$
E_\alpha(-x)=\frac{1}{x\Gamma(1-\alpha)}
-\frac{1}{x^2\Gamma(1-2\alpha)}
+\frac{\rho_\alpha(x)}{x^3},\qquad |\rho_\alpha(x)|\le K_\alpha.
$$
For $N$ large enough that $\lambda_0N^\alpha\ge1$, all $x=\lambda_kN^\alpha\ge1$. Multiplying by $b_k$ and summing, absolute convergence is justified by
$\sum_k|b_k|/\lambda_k^3<\infty$. Thus
$$
S_\alpha(N)
=\frac{1}{N^\alpha\Gamma(1-\alpha)}\sum_{k=0}^{\infty}\frac{b_k}{\lambda_k}
-\frac{1}{N^{2\alpha}\Gamma(1-2\alpha)}\sum_{k=0}^{\infty}\frac{b_k}{\lambda_k^2}
+O(N^{-3\alpha}).
$$
The two sums are evaluated exactly:
$$
\sum_{k=0}^{\infty}\frac{b_k}{\lambda_k}
=\frac{4}{\pi}\left(\frac{4L^2}{D\pi^2}\right)
\sum_{k=0}^{\infty}\frac{(-1)^k}{(2k+1)^3}
=\frac{16L^2}{D\pi^3}\cdot\frac{\pi^3}{32}
=\frac{L^2}{2D},
\tag{3.10}
$$
and
$$
\sum_{k=0}^{\infty}\frac{b_k}{\lambda_k^2}
=\frac{4}{\pi}\left(\frac{4L^2}{D\pi^2}\right)^2
\sum_{k=0}^{\infty}\frac{(-1)^k}{(2k+1)^5}
=\frac{64L^4}{D^2\pi^5}\cdot\frac{5\pi^5}{1536}
=\frac{5L^4}{24D^2}.
\tag{3.11}
$$
Substitution gives (3.9). $\square$

**Remark 3.3 (Tauberian cross-check).** The small-$s$ expansion of (3.3),
$$
1-\mathbb E[e^{-s\tau}]
=\frac{L^2}{2D}s^\alpha-\frac{5L^4}{24D^2}s^{2\alpha}+O(s^{3\alpha}),
\tag{3.12}
$$
together with Karamata's Tauberian theorem for the non-increasing function $S_\alpha$ recovers the leading term (0.6) independently of the Mittag–Leffler asymptotic expansion.

### Theorem 3.4 (Complete moment dichotomy)

Let $0<\alpha<1$ and $\beta>0$.

1. If $0<\beta<\alpha$, then $\mathbb E[\tau^\beta]<\infty$ and
   $$
   \mathbb E[\tau^\beta]
   =\frac{\Gamma(1-\beta/\alpha)}{\Gamma(1-\beta)}
   \,\mathbb E\!\left[U^{\beta/\alpha}\right]
   =\frac{\Gamma(1-\beta/\alpha)}{\Gamma(1-\beta)}
   \,\Gamma(1+\beta/\alpha)
   \left(\frac{4L^2}{D\pi^2}\right)^{\beta/\alpha}
   \frac{4}{\pi}\,
   \beta_D\!\left(1+\frac{2\beta}{\alpha}\right).
   \tag{3.13}
   $$
   Equivalently, the spectral form (0.9) holds.
2. If $\beta\ge\alpha$, then $\mathbb E[\tau^\beta]=+\infty$. In particular,
   $\mathbb E[\tau]=+\infty$ for every $0<\alpha<1$.
3. At $\alpha=1$, $\tau=U$ and all moments are finite, with (0.11).

**Proof.** By (3.5), conditional on $U=u$, the distribution of $\sigma(u)$ is that of $u^{1/\alpha}Z$ with $Z=\sigma(1)$ independent of $U$; hence
$$
\tau\overset{d}=U^{1/\alpha}Z,\qquad U\perp Z.
\tag{3.14}
$$
Therefore, by Tonelli's theorem for nonnegative variables,
$$
\mathbb E[\tau^\beta]
=\mathbb E[U^{\beta/\alpha}]\,\mathbb E[Z^\beta]
\tag{3.15}
$$
in $[0,+\infty]$. Since $U$ has all positive moments (Lemma 2.1(3)), $\mathbb E[U^{\beta/\alpha}]\in(0,\infty)$ for all $\beta>0$. Lemma 2.2(3) now gives $\mathbb E[Z^\beta]<\infty$ exactly when $0<\beta<\alpha$, with value $\Gamma(1-\beta/\alpha)/\Gamma(1-\beta)$; inserting (2.4) with $p=\beta/\alpha$ gives (3.13).

For (0.9), recall from the proof of Lemma 2.1(3) that
$\sum_k b_k\lambda_k^{-p}=\Gamma(p+1)^{-1}\mathbb E[U^p]$ with $p=\beta/\alpha$. Multiplying (3.13) by this identity and using
$\Gamma(p+1)\Gamma(1-p)=\frac{\beta}{\alpha}\Gamma(\beta/\alpha)\Gamma(1-\beta/\alpha)$ gives (0.9). Part (3) is Lemma 2.1 with $T_N=N$ at $\alpha=1$. $\square$

### Corollary 3.5 (Headline dichotomy)

In the controlled model (1.6)–(1.10):

- For every $0<\alpha<1$, inflation ends almost surely, $\mathbb P(\tau<\infty)=1$, but the expected duration is infinite:
  $$
  \mathbb E[\tau]=+\infty,
  $$
  and more generally $\mathbb E[\tau^\beta]<+\infty$ iff $\beta<\alpha$. The first-passage survival has exact tail index $\alpha$ with constant $L^2/(2D\Gamma(1-\alpha))$; since $\sum_{n\ge1}n^{-\alpha}$ diverges for $0<\alpha<1$, the tail is not summable and $\mathbb E[\tau]=\infty$.
- At $\alpha=1$ the Markovian stochastic-inflation model is recovered, with finite mean $\mathbb E[\tau]=L^2/(2D)=4\pi^2L^2/H^2$ and all moments finite.

Thus the appearance of an infinite mean duration is not a pathology of a limiting divergence at a single parameter: it holds for every genuine Caputo memory order $0<\alpha<1$, and disappears abruptly at the Markov endpoint $\alpha=1$.

---

## 4. Deterministic verification

The script `verify.py` in this directory performs deterministic high-precision checks (mpmath, 50 decimal digits, plus one finite-difference check) and writes its output to `verify_output.txt`, ending with `ALL CHECKS PASSED`. The checks are:

1. **Mittag–Leffler evaluator.** Power series versus the integral representation on $x\le1$; the exact identity $E_{1/2}(-x)=e^{x^2}\operatorname{erfc}(x)$ at $x=0.5,1,10,100$; and the asymptotic expansion (2.14) versus the integral representation at $x=50,100,200$ for $\alpha=0.2,0.5,0.8,0.95$.
2. **Spectral law versus inverse Laplace transform.** The Mittag–Leffler series (3.1) is compared with the numerical inverse Laplace transform of (3.3) at $\alpha\in\{0.2,0.5,0.8,0.95\}$ and $N\in\{0.1,1,10,100\}$; the maximum absolute difference is $<10^{-12}$.
3. **Caputo PDE independent check.** An L1 finite-difference discretization of ${}^C D_N^\alpha p=D\partial_\phi^2p$ with Dirichlet boundaries and initial datum $\delta_0$ gives survival probabilities at $N=1$ agreeing with the spectral values to within $10^{-4}$ for $\alpha=0.5$ and $\alpha=0.8$ (expected discretization error of the L1 scheme for a singular initial datum).
4. **Tail constants and second asymptotic term.** Numerical evaluation of $N^\alpha S_\alpha(N)$ at large $N$ approaches $C_\alpha$; the second-order formula (3.9) reduces the relative error at $N=10^5$ to $9.0\times10^{-4}$, $2.9\times10^{-9}$ and $2.6\times10^{-10}$ for $\alpha=0.2,0.8,0.95$; and the exact sums (3.10)–(3.11) are verified independently.
5. **Fractional moments.** Formula (3.13) is checked against the independent integral representation
   $$
   \mathbb E[\tau^\beta]
   =\frac{\beta}{\Gamma(1-\beta)}
   \int_0^\infty\bigl(1-\mathbb E[e^{-s\tau}]\bigr)s^{-\beta-1}\,ds
   $$
   obtained from (3.3), with maximum absolute difference $<10^{-14}$ for $\beta/\alpha\in\{1/4,1/2,3/4\}$ and $\alpha\in\{0.2,0.5,0.8,0.95\}$.
6. **Divergence of the mean.** The truncated mean $M(T)=\int_0^T S_\alpha(N)\,dN$ (evaluated by inverse Laplace transform of $(1-\operatorname{sech}(L s^{\alpha/2}/\sqrt D))/s^2$) grows like $C_\alpha T^{1-\alpha}/(1-\alpha)$ for $\alpha=0.2,0.5,0.8$; the ratio is increasing and above $0.96$ at $T=10^6$.
7. **Markov endpoint.** At $\alpha=1$, the spectral survival series equals the Laplace survival value; $\mathbb E[U]=1/2$ and $\mathbb E[U^2]=5/12$ for $D=L=1$.

The saved output in `verify_output.txt` contains the exact numerical tables and ends with `ALL CHECKS PASSED`.

---

## 5. Scope, limitations, and relation to archived work

### 5.1 What is proved and what is not claimed

- The result is for the controlled model (1.2)–(1.10): exact de Sitter background with constant $H$, flat potential ($V'=0$), symmetric finite interval $(-L,L)$ with absorbing endpoints, and Caputo memory of order $0<\alpha<1$ implemented by an inverse $\alpha$-stable e-fold clock. This is the standard equilibrium stochastic-inflation toy model with fractional time memory.
- Only $0<\alpha<1$ (Caputo/subdiffusive order) is covered. Orders $1<\alpha<2$ (diffusion-wave), Riemann–Liouville derivatives with different initial conditions, and space-fractional operators are outside the scope.
- No backreaction of the inflaton fluctuations on the metric, no slow-roll drift $V'\ne0$, no multi-field or inhomogeneous stochastic inflation, no volume weighting or rare-region eternal-inflation measure, and no observational comparison are claimed.
- The infinite mean is in e-fold time $N$; because $H$ is constant, the same statement holds for proper time $t=N/H$ up to the constant factor $H^{-1}$. No claim is made about infinite physical volume or about realistic inflationary potentials.
- The fractional clock is a model assumption (a continuous-time random walk/subordination closure), not derived from a fundamental generally covariant action. The report does not claim that such memory is realized in nature.
- No literature-priority claim is made. The classical tools (Caputo calculus, Mittag–Leffler functions, inverse stable subordinators, Brownian exit laws, stochastic inflation) are recorded in `sources.md`.

### 5.2 Relation to archived and active work

- **Archived volume I** (`results/fractional_general_relativity_findings.tex` and `_humanized.tex`): its cosmology/GR parts concern fractional Jacobi and Raychaudhuri equations, finite-time focusing, de Sitter tensor memory, and fractional Brownian/Gaussian stochastic TT sources. It has no stochastic-inflation first-passage calculation; we do not re-prove any of its theorems.
- **Archived volumes II–IV** (`results/fractional_general_relativity_findings_ii`, `_iii`, `_iv`): they treat minisuperspace Euler problems and de Sitter saddles, exact Bunch–Davies tensor modes, fractional Lichnerowicz data, GW memory on power-law FLRW, lensing, Wheeler–DeWitt extensions, fractional Yamabe/Green kernels, and stochastic GW noise (Lévy and fractional Gaussian). None analyzes a fractional Fokker–Planck equation for the coarse-grained inflaton or the first-passage distribution of stochastic inflation. The present report uses no archived theorem as a black box; its only stochastic-inflation input is the standard noise normalization (1.1)–(1.2).
- **Current swarm directions d1–d8, d10**: d1/d8 concern background cosmology and conformable/observable identities, d2 perturbation growth, d3 horizon thermodynamics, d4 classical slow-roll inflation, d5 diffusion-wave expansion of the scale factor/Hubble rate, d6 bounce/focusing, d7 PBH evaporation, and d10 the fractional $\Lambda>0$ minisuperspace sign problem. The present direction d9 is a field-space first-passage problem in stochastic inflation; it shares only the use of Mittag–Leffler functions with d5 and does not study the expansion history, perturbations, or horizon thermodynamics.
- **Active swarm `smy57rzgn`**: its listed topics (full d'Alembertian spectral powers, non-round slices, nonlinear fractional constraints, propagation tails, fractional Lichnerowicz data, multi-plane lens caustics, stochastic GW noise laws and curved backgrounds, coupled Caputo minisuperspace BVP, Wheeler–DeWitt beyond the half-line, Kerr–Newman–AdS, de Sitter tensor modes) are disjoint from the present stochastic-inflation duration calculation.

---

## Appendix A: Notation summary

- $H>0$: constant de Sitter Hubble rate; $D=H^2/(8\pi^2)$: e-fold diffusion coefficient.
- $L>0$: half-width of the absorbing inflaton interval $(-L,L)$.
- $0<\alpha<1$: Caputo memory order.
- $\sigma(u)$: $\alpha$-stable subordinator with $\mathbb E[e^{-s\sigma(u)}]=e^{-u s^\alpha}$; $T_N$: its inverse.
- $W(u)$: standard Brownian motion; $\phi(N)=\sqrt{2D}W(T_N)$: fractional stochastic inflaton.
- $U$: operational Brownian exit time; $\tau=\sigma(U)$: physical e-fold exit time.
- $E_\alpha(z)=\sum_{n\ge0}z^n/\Gamma(\alpha n+1)$: Mittag–Leffler function.
- $\lambda_k=\frac{D(2k+1)^2\pi^2}{4L^2}$, $b_k=\frac{4(-1)^k}{(2k+1)\pi}$.
- $\beta_D(s)=\sum_{k\ge0}(-1)^k/(2k+1)^s$: Dirichlet beta function; $\beta_D(3)=\pi^3/32$, $\beta_D(5)=5\pi^5/1536$.
