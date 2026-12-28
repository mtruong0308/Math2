# Single-temperature reflection-positive memory kernels: exact Stieltjes classification, zero-mode threshold, and sharp spectral obstructions

**Swarm `smy550znf`, member `m2`, direction `d5` (target QFT6).**

**Status.** This report proves Theorems 1, 2, 3 and Proposition 4 below. The massive/gapped all-temperature Bernstein classification was already proved in the accepted report `swarm_smy53ro7n_m6` (cited as [A1]); it is imported and never re-proved or claimed here. The present report answers the single-temperature questions explicitly left open in [A1] (Remark 6 and "Not claimed"): it classifies arbitrary single-temperature stationary covariances with nonnegative Fourier coefficients, determines the exact zero-mode threshold and zero-mode defect, extends the result to singular kernels and non-Lebesgue spectral measures, and gives sharp obstructions (finite spectra, Poisson/geometric and heat-kernel sequences, and the massless local and super-quadratic fractional kernels). Deterministic numerical checks are in `verify.py`; `verify_output.txt` ends in `ALL CHECKS PASSED`. Classical, archived and new inputs are separated in §7 and `sources.md`. No literature-priority claim is made.

---

## 0. Summary of results

Let $\beta>0$, $\Omega:=2\pi/\beta$, and $\omega_n:=\Omega n$ ($n\in\mathbb Z$). Let $c=(c_n)_{n\in\mathbb Z}$ be real, even ($c_{-n}=c_n$), and nonnegative. Define the periodic covariance

$$
C(\tau):=\sum_{n\in\mathbb Z}c_n e^{i\omega_n\tau},\qquad 0<\tau<\beta .
\tag{0.1}
$$

We work under the standing hypothesis

$$
\textbf{(C)}\qquad
C\big|_{(0,\beta)}\text{ is continuous},\quad C\in L^1(0,\beta),\quad
c_n=\frac1\beta\int_0^\beta C(\tau)e^{-i\omega_n\tau}\,d\tau\quad(n\in\mathbb Z)
\tag{0.2}
$$

(so $C$ is the $L^1$ function with nonnegative Fourier coefficients $c_n$; no absolute convergence of the series or differentiability is required). The Osterwalder--Schrader (OS) reflection form in Euclidean time is

$$
Q_C(f):=\int_0^{\beta/2}\!\!\int_0^{\beta/2} f(t)f(s)\,C(t+s)\,dt\,ds ,
\qquad f\in C_c^\infty((0,\beta/2);\mathbb R).
\tag{0.3}
$$

We say $C$ is **reflection positive at inverse temperature $\beta$** if $Q_C(f)\ge0$ for every real $f\in C_c^\infty((0,\beta/2))$.

### Theorem 1 (exact single-temperature Stieltjes classification)

Assume (C). The following are equivalent.

1. **Reflection positivity at temperature $\beta$:** $Q_C(f)\ge0$ for all real $f\in C_c^\infty((0,\beta/2))$.
2. **Stieltjes/measure representation.** There exist a number $\alpha\ge0$ and a positive Borel measure $\rho$ on $(0,\infty)$ satisfying
   $$\int_{(0,\infty)}\frac{d\rho(\lambda)}{\lambda}<\infty
   \tag{0.4}$$
   such that for all $n\in\mathbb Z$,
   $$\boxed{\;
   c_n=\frac1\beta\int_0^\infty\frac{2\lambda}{\lambda^2+\omega_n^2}\,d\rho(\lambda)
   \quad(n\ne0),
   \qquad
   c_0=\alpha+\frac1\beta\int_0^\infty\frac{2}{\lambda}\,d\rho(\lambda).
   \;}
   \tag{0.5}$$
3. **Stieltjes-interpolation form.** Define
   $$F(z):=\int_0^\infty\frac{2\lambda}{\lambda^2+z}\,d\rho(\lambda),
   \qquad z\in\mathbb C\setminus(-\infty,0],
   \tag{0.6}$$
   a Stieltjes function with $F(0)=\int_0^\infty 2\lambda^{-1}d\rho(\lambda)<\infty$. Then
   $$c_n=\frac{F(\omega_n^2)}{\beta}\quad(n\ne0),
   \qquad
   c_0\ge\frac{F(0)}{\beta}.
   \tag{0.7}$$
   Conversely, any positive measure $\rho$ with (0.4) and any $c_0\ge F(0)/\beta$ yields a reflection-positive covariance by the convergent integral
   $$\boxed{\;
   C(\tau)=\alpha+\int_0^\infty
   \frac{e^{-\lambda\tau}+e^{-\lambda(\beta-\tau)}}{1-e^{-\beta\lambda}}\,d\rho(\lambda),
   \qquad 0<\tau<\beta,
   \;}
   \tag{0.8}$$
   with $\alpha:=c_0-F(0)/\beta\ge0$.
4. **Uniqueness.** For a fixed full sequence $(c_n)_{n\in\mathbb Z}$, the pair $(\alpha,\rho)$ in (0.5) is unique. Consequently $F$ is unique on its domain whenever it exists.

The proof is in §§2--3.

### Theorem 2 (sharp zero-mode threshold and zero-mode defect)

Fix the nonzero Matsubara coefficients $(c_n)_{n\ne0}$ and assume (C) on the corresponding covariance.

1. If there exists **one** finite $c_0\ge0$ for which $Q_C\ge0$, then there is a unique positive Borel measure $\rho$ on $(0,\infty)$ satisfying (0.4) and
   $$c_n=\frac1\beta\int_0^\infty\frac{2\lambda}{\lambda^2+\omega_n^2}\,d\rho(\lambda)
   \qquad(n\ne0).
   \tag{0.9}$$
   Set
   $$\boxed{\;c_0^{\rm crit}:=\frac{F(0)}{\beta}
   =\frac{2}{\beta}\int_0^\infty\frac{d\rho(\lambda)}{\lambda}\in[0,\infty).
   \;}
   \tag{0.10}$$
2. With $\rho$ and $c_0^{\rm crit}$ as above, reflection positivity holds **if and only if**
   $$c_0\ge c_0^{\rm crit}.
   \tag{0.11}$$
   The excess $\alpha:=c_0-c_0^{\rm crit}\ge0$ is an arbitrary **zero-mode defect**: it adds the positive rank-one constant kernel $\alpha$ and preserves reflection positivity.
3. If no positive measure $\rho$ satisfying (0.4) and (0.9) exists, no finite $c_0\ge0$ works.
4. If $\rho\ne0$ (nonconstant covariance), then $c_0^{\rm crit}>0$ and every $c_n$ ($n\in\mathbb Z$) is strictly positive. Hence deleting the zero mode ($c_0=0$) is compatible with reflection positivity only for the pure zero mode $\rho=0$, i.e. constant $C$.

Thus (0.8) is an exact **nonlocal zero-mode prescription theorem**: the zero mode is the unique local freedom; it may be raised above the Stieltjes threshold by any $\alpha\ge0$, but cannot be lowered, and cannot replace a failure of the nonzero modes to admit a finite Stieltjes interpolant.

### Theorem 3 (sharp obstructions)

Assume (C).

1. **Asymptotic lower bound.** If $C$ is reflection positive and $\rho\ne0$ in (0.5), then
   $$\liminf_{n\to\infty} n^2c_n>0.
   \tag{0.12}$$
   More explicitly, write $d\mu(t):=2\sqrt t\,d\rho(\sqrt t)$ on $(0,\infty)$, so $F(z)=\int_0^\infty (z+t)^{-1}d\mu(t)$. Choose $z_0>0$ with $m_0:=\mu([0,z_0])>0$. Then for $\omega_n^2\ge z_0$,
   $$c_n\ge \frac{m_0}{2\beta\,\omega_n^2},
   \qquad\text{hence}\qquad
   n^2c_n\ge \frac{m_0}{2\beta\Omega^2}.
   \tag{0.13}$$
2. **No nonconstant finite Fourier spectrum.** Let
   $$C(\tau)=c_0+2\sum_{n=1}^N c_n\cos(\omega_n\tau),\qquad c_n\ge0,
   \tag{0.14}$$
   with at least one $c_j>0$. Then $C$ is **not** reflection positive at temperature $\beta$. This generalizes Proposition E of [A1] from one cosine to arbitrary finite positive spectra; a direct proof is given in §4.1.
3. **Massless local kernel ($\beta=2\pi$, $\Omega=1$).** For $c_n=|n|^{-2}$ ($n\ne0$), so that the projected covariance is
   $$C^{(0)}(\tau)=2\sum_{n=1}^\infty\frac{\cos(n\tau)}{n^2}
   =\frac{\pi^2}{3}-\pi\tau+\frac{\tau^2}{2}\qquad(0\le\tau\le2\pi),
   \tag{0.15}$$
   **no finite $c_0\ge0$** makes $C^{(0)}+c_0$ reflection positive. The proof in §4.2 gives an explicit family of smooth mean-zero test functions with negative form for every $c_0$.
4. **Massless fractional kernels of order $\alpha>2$.** At $\beta=2\pi$, for $c_n=|n|^{-\alpha}$ ($n\ne0$) with $\alpha>2$, no finite $c_0$ works, because $n^2c_n=n^{2-\alpha}\to0$ violates (0.12).
5. **Poisson (geometric), heat-kernel, and finite spectra.** All nonconstant sequences with $\liminf_{n\to\infty}n^2c_n=0$ fail for any finite $c_0$. In particular the strictly positive-definite Poisson coefficients $c_n=r^{|n|}$ ($0<r<1$) and the Gaussian coefficients $c_n=e^{-a n^2}$ ($a>0$) fail for every finite $c_0$, although all Fourier coefficients are positive and the corresponding $C$ is pointwise positive.

### Proposition 4 (conditional reflection positivity of massless fractional modes, $0<\alpha<2$)

Let $\beta=2\pi$ and, for $0<\alpha<2$, let
$$C^{(0)}_\alpha(\tau):=\sum_{n\in\mathbb Z\setminus\{0\}}\frac{e^{in\tau}}{|n|^\alpha},
\qquad 0<\tau<2\pi .
\tag{0.16}$$
Then for every real $f\in C_c^\infty((0,\pi))$ with $\int_0^\pi f(t)\,dt=0$,
$$\int_0^\pi\!\!\int_0^\pi f(t)f(s)\,C^{(0)}_\alpha(t+s)\,dt\,ds\ge0 .
\tag{0.17}$$
Thus for $0<\alpha<2$ the failure of the naive zero-mode projection ($c_0=0$, Theorem C of [A1]) is confined to the constant (rank-one) sector; the nonzero modes are conditionally reflection positive modulo constants. By Theorem 2, the critical zero-mode variance is finite if and only if the sequence $c_n=|n|^{-\alpha}$ ($n\ne0$) admits a Stieltjes interpolant with finite value at $0$.

---

## 1. Definitions, standing hypotheses, and classical input

### 1.1 Periodic covariance and Fourier conventions

For a $\beta$-periodic continuous function $C$ on $(0,\beta)\cap L^1(0,\beta)$, its Fourier coefficients are
$$c_n=\frac1\beta\int_0^\beta C(\tau)e^{-i\omega_n\tau}\,d\tau,\qquad
\omega_n=\frac{2\pi n}{\beta}.
\tag{1.1}$$
We assume $c_n\in\mathbb R$, $c_{-n}=c_n$, $c_n\ge0$ and that (0.1) is the Fourier series of $C$. (For $C\in L^1$ this is the standard convention; for the fractional examples in §6 the coefficients are explicit and $C\in L^1\cap C(0,\beta)$.) If a memory kernel $K$ in the conventions of [A1] is given, then $c_n=1/(\beta K(\omega_n))$ and $C=C_{K,\beta}$; the present notation coincides with [A1].

### 1.2 OS reflection positivity

For real $f\in C_c^\infty((0,\beta/2))$, expanding the square of the distributional field or, equivalently, testing the two-point kernel gives (0.3). For a real symmetric kernel $K(t,s)=C(t+s)$, positivity of $Q_C$ on real test functions is equivalent to positivity on complex test functions: writing $f=f_1+if_2$,
$$\int\!\!\int \overline f(t)f(s)C(t+s)=\int\!\!\int f_1(t)f_1(s)C(t+s)+\int\!\!\int f_2(t)f_2(s)C(t+s).$$
Thus it suffices to prove positivity for real test functions.

### 1.3 Classical input

We use the following standard theorem of Widder.

**(W) Widder's exponential-convexity theorem on an interval** [Widder 1941/1946, Thm. VI.21; see also the statement in [RP, Thm. 3.2]]. Let $-\infty\le a<b\le\infty$ and let $\phi:(a,b)\to\mathbb R$ be continuous. Then the kernel $\phi((x+y)/2)$ is positive semidefinite on $(a,b)$ (i.e. $\sum_{i,j=1}^N c_ic_j\phi((x_i+x_j)/2)\ge0$ for all finite sets $x_i\in(a,b)$ and $c_i\in\mathbb R$) if and only if there exists a positive Radon measure $\nu$ on $\mathbb R$ such that
$$\phi(x)=\int_{\mathbb R}e^{\lambda x}\,d\nu(\lambda)
\qquad\text{for every }x\in(a,b),
\tag{1.2}$$
with absolute convergence of the integral for each such $x$.

The theorem includes analyticity of $\phi$ on $(a,b)$ and uniqueness of $\nu$ once (1.2) holds on an open interval (the uniqueness is proved explicitly in Lemma 2 below for our setting). The half-line version ($(a,b)=(0,\infty)$) was already invoked as (C2) in [A1].

### 1.4 Elementary Stieltjes transform dictionary

For a positive Borel measure $\rho$ on $(0,\infty)$ with $\int\lambda^{-1}d\rho(\lambda)<\infty$, define
$$F(z):=\int_0^\infty\frac{2\lambda}{\lambda^2+z}\,d\rho(\lambda),
\qquad z\in\mathbb C\setminus(-\infty,0].
\tag{1.3}$$
With $d\mu(t):=2\sqrt t\,d\rho(\sqrt t)$ on $(0,\infty)$,
$$F(z)=\int_0^\infty\frac{d\mu(t)}{z+t},\qquad
F(0)=\int_0^\infty\frac{d\mu(t)}{t}=\int_0^\infty\frac2\lambda\,d\rho(\lambda).
\tag{1.4}$$
Thus $F$ is a Stieltjes function with no constant term, analytic on $\mathbb C\setminus(-\infty,0]$, positive and decreasing on $(0,\infty)$, and $F(0)<\infty$. Conversely every Stieltjes function of the form $\int d\mu(t)/(z+t)$ with $\int t^{-1}d\mu<\infty$ arises this way by defining $\rho$ via the change of variables $t=\lambda^2$.

---

## 2. Proof of Theorem 1: from reflection positivity to the Stieltjes measure

### 2.1 Reflection positivity implies finite-interval exponential convexity

Assume (C) and $Q_C(f)\ge0$ for all real $f\in C_c^\infty((0,\beta/2))$. Let $t_1,\dots,t_N\in(0,\beta/2)$ and $c_1,\dots,c_N\in\mathbb R$. We claim
$$\sum_{i,j=1}^N c_ic_j\,C(t_i+t_j)\ge0.
\tag{2.1}$$
Indeed, if this sum were negative, choose disjoint small closed intervals $I_i\subset(0,\beta/2)$ around $t_i$ and smooth nonnegative bumps $\chi_i\ge0$ supported in $I_i$ with $\int\chi_i=1$. Set $f_\delta(t):=\sum_i c_i \delta^{-1}\chi_i((t-t_i)/\delta)$ (with supports shrunk by $\delta$). Since $C$ is continuous on $(0,\beta)$ and $t_i+t_j\in(0,\beta)$, as $\delta\downarrow0$,
$$Q_C(f_\delta)\longrightarrow\sum_{i,j}c_ic_j C(t_i+t_j)<0,$$
contradicting $Q_C(f_\delta)\ge0$. Thus (2.1) holds.

Now put $x_i:=2t_i\in(0,\beta)$ and $\phi:=C$ on $(a,b)=(0,\beta)$. Then
$$\phi\Bigl(\frac{x_i+x_j}{2}\Bigr)=C(t_i+t_j),$$
so $\phi((x+y)/2)$ is positive definite on $(0,\beta)$. By Widder's theorem (W) there is a positive Radon measure $\nu$ on $\mathbb R$ such that
$$C(u)=\int_{\mathbb R}e^{\lambda u}\,d\nu(\lambda),
\qquad 0<u<\beta .
\tag{2.2}$$

### 2.2 Uniqueness of the bilateral Laplace transform

We shall need the following standard consequence.

**Lemma 2.** Let $\sigma$ be a signed Radon measure on $\mathbb R$ such that $\int_{\mathbb R}e^{\lambda u}\,d|\sigma|(\lambda)<\infty$ for every $u\in(0,\beta)$. If $\int_{\mathbb R}e^{\lambda u}\,d\sigma(\lambda)=0$ for every $u\in(0,\beta)$, then $\sigma=0$.

**Proof.** The function $f(z):=\int_{\mathbb R}e^{\lambda z}\,d\sigma(\lambda)$ is analytic in the vertical strip $0<\operatorname{Re}z<\beta$ (by dominated convergence on compact subsets of the strip, since $|e^{\lambda z}|=e^{\lambda\operatorname{Re}z}$ and convergence at two interior real points dominates compact sub-strips). It vanishes on the real interval $(0,\beta)$, hence identically on the strip by the identity theorem. Fix any $\varepsilon\in(0,\beta)$ and any $t\in\mathbb R$. Then $\varepsilon+it$ lies in the strip, so
$$0=f(\varepsilon+it)=\int_{\mathbb R}e^{\lambda\varepsilon}e^{i\lambda t}\,d\sigma(\lambda)
\qquad(t\in\mathbb R).$$
The finite signed measure $\sigma_\varepsilon(d\lambda):=e^{\lambda\varepsilon}\sigma(d\lambda)$ has zero Fourier transform, hence $\sigma_\varepsilon=0$; since $e^{\lambda\varepsilon}>0$, $\sigma=0$. $\square$

The same argument applies with $e^{\lambda u}$ replaced by $e^{-\lambda u}$.

### 2.3 Symmetry and the atom at the origin

Since $C$ is $\beta$-periodic and even (as the Fourier series (0.1) is even),
$$C(\beta-u)=C(u)\qquad(0<u<\beta).
\tag{2.3}$$
Using (2.2),
$$C(\beta-u)=\int_{\mathbb R}e^{\lambda(\beta-u)}\,d\nu(\lambda).
$$
Substitute $t=-\lambda$:
$$C(\beta-u)=\int_{\mathbb R}e^{-t(\beta-u)}\,d\nu(-dt)
=\int_{\mathbb R}e^{tu}\,\bigl[e^{-\beta t}\nu(-dt)\bigr].
$$
Let $\widetilde\nu(dt):=e^{-\beta t}\nu(-dt)$. Its total variation has finite exponential integral on $(0,\beta)$ because $\nu$ does; by uniqueness Lemma 2 applied to the signed (actually positive) measures $\nu,\widetilde\nu$ on $(0,\beta)$,
$$\nu=\widetilde\nu,\qquad\text{i.e.}\qquad
\nu(dt)=e^{-\beta t}\nu(-dt),
\tag{2.4}$$
or equivalently $\nu(-dt)=e^{\beta t}\nu(dt)$.

Let $\alpha:=\nu(\{0\})\ge0$. Define the positive Borel measure $\rho$ on $(0,\infty)$ by
$$\int_{(0,\infty)}h(\lambda)\,d\rho(\lambda):=\int_{(0,\infty)}h(\lambda)\,\nu(-d\lambda)
\qquad(h\ge0\text{ Borel}).
\tag{2.5}$$
Then (2.4) says that the restriction of $\nu$ to $(0,\infty)$ is $e^{-\beta\lambda}\rho(d\lambda)$. Hence (2.2) becomes, for $0<u<\beta$,
$$
\begin{aligned}
C(u)
&=\alpha+\int_{(0,\infty)}e^{\lambda u}\,e^{-\beta\lambda}\,d\rho(\lambda)
+\int_{(0,\infty)}e^{-\lambda u}\,d\rho(\lambda)\\
&=\alpha+\int_0^\infty\bigl(e^{-\lambda(\beta-u)}+e^{-\lambda u}\bigr)\,d\rho(\lambda).
\end{aligned}
\tag{2.6}
$$
Note that (2.6) initially converges as a positive integral for each $u\in(0,\beta)$; convergence at $u$ and $\beta-u$ is equivalent.

### 2.4 Fourier coefficients and the Stieltjes formulas

For $n\in\mathbb Z$,
$$c_n=\frac1\beta\int_0^\beta C(u)e^{-i\omega_nu}\,du.$$
We may interchange integration using Tonelli/Fubini because $C\in L^1(0,\beta)$ and the integrand in (2.6) is nonnegative: indeed
$$\int_0^\beta C(u)\,du=\alpha\beta+\int_0^\infty\int_0^\beta\bigl(e^{-\lambda(\beta-u)}+e^{-\lambda u}\bigr)\,du\,d\rho(\lambda)
=\alpha\beta+\int_0^\infty\frac{2(1-e^{-\beta\lambda})}{\lambda}\,d\rho(\lambda).
\tag{2.7}$$
At this point the integral may be $+\infty$ if $c_0$ were infinite; but $C\in L^1$ makes it finite, and in particular $\int \lambda^{-1}(1-e^{-\beta\lambda})d\rho<\infty$.

The constant atom contributes $\alpha\delta_{n0}$. For the integral term, for every real $\lambda>0$ and every $n\in\mathbb Z$,
$$
\begin{aligned}
\int_0^\beta\bigl(e^{-\lambda u}+e^{-\lambda(\beta-u)}\bigr)e^{-i\omega_nu}\,du
&=(1-e^{-\beta\lambda})\left(\frac{1}{\lambda+i\omega_n}+\frac{1}{\lambda-i\omega_n}\right)\\
&=(1-e^{-\beta\lambda})\,\frac{2\lambda}{\lambda^2+\omega_n^2},
\end{aligned}
\tag{2.8}$$
where we used $e^{-i\omega_n\beta}=e^{-2\pi in}=1$. Therefore
$$c_n=\alpha\,\delta_{n0}+\frac1\beta\int_0^\infty\frac{2\lambda}{\lambda^2+\omega_n^2}\,(1-e^{-\beta\lambda})\,d\rho(\lambda).
\tag{2.9}$$
Define the new positive measure
$$d\rho_*(\lambda):=(1-e^{-\beta\lambda})\,d\rho(\lambda).
\tag{2.10}$$
Then (2.9) is exactly (0.5). For $n=0$, finiteness of $c_0$ gives
$$\int_0^\infty\frac{d\rho_*(\lambda)}{\lambda}
=\frac{\beta}{2}\left(c_0-\alpha\right)<\infty.
\tag{2.11}$$
This proves (1)$\Rightarrow$(2). The function $F$ in (0.6) is Stieltjes by §1.4, and (0.7) is immediate from (0.5). The uniqueness assertion follows from Lemma 2: the covariance $C$ is determined by $(c_n)$ as an $L^1$ function, hence so is its bilateral Laplace measure $\nu$ in (2.2); the relations (2.4)--(2.5) recover $\alpha=\nu(\{0\})$ and $\rho=\nu|_{(-\infty,0)}$ pushed to $(0,\infty)$, and then $\rho_*$ by (2.10). $\square$

---

## 3. Proof of the converse, of (0.8), and of Theorem 2

### 3.1 Converse: positive measure data give reflection positivity

Assume $\alpha\ge0$ and a positive Borel measure $\rho$ on $(0,\infty)$ with
$$\int_0^\infty\frac{d\rho(\lambda)}{\lambda}<\infty
\tag{3.1}$$
are given, and define $c_n$ by (0.5). Define $C$ on $(0,\beta)$ by (0.8). We check that this is well-defined, continuous, in $L^1$, has Fourier coefficients $c_n$, and is reflection positive.

**Finiteness and continuity on $(0,\beta)$.** For fixed $0<\tau<\beta$, put $m:=\min(\tau,\beta-\tau)>0$. Near $\lambda\downarrow0$: $1-e^{-\beta\lambda}\sim\beta\lambda$ and the numerator tends to $2$, so the integrand is bounded by $C_1/\lambda$; near $\lambda\to\infty$: $e^{-\lambda m}\le \bigl(e m\bigr)^{-1}\lambda^{-1}$ (since $\sup_{x>0}xe^{-x}=e^{-1}$), so the integrand is bounded by $C_2\lambda^{-1}$. Both bounds are $\rho$-integrable by (3.1). Local uniform boundedness on compact subintervals of $(0,\beta)$ follows from the same estimate with $m>0$ fixed; continuity follows by dominated convergence. Hence $C\in C(0,\beta)$.

**Integrability and Fourier coefficients.** Integrating (0.8) over $(0,\beta)$ and using Tonelli (the integrand is positive),
$$\int_0^\beta C(\tau)\,d\tau
=\alpha\beta+\int_0^\infty\frac{2(1-e^{-\beta\lambda})}{\lambda(1-e^{-\beta\lambda})}\,d\rho(\lambda)
=\alpha\beta+2\int_0^\infty\frac{d\rho(\lambda)}{\lambda}<\infty,
\tag{3.2}$$
so $C\in L^1(0,\beta)$. Since the double integral of the absolute value of the phase factor is bounded by $\int_0^\beta C(\tau)d\tau<\infty$, Fubini applies to the Fourier coefficient computation; using (2.8) divided by $1-e^{-\beta\lambda}$ gives
$$\frac1\beta\int_0^\beta C(\tau)e^{-i\omega_n\tau}\,d\tau
=\alpha\,\delta_{n0}+\frac1\beta\int_0^\infty\frac{2\lambda}{\lambda^2+\omega_n^2}\,d\rho(\lambda).
\tag{3.3}$$
Thus the Fourier coefficients are exactly (0.5), and the Fourier series defines $C$.

**Reflection positivity.** For $0<t,s<\beta/2$, we have $0<t+s<\beta$ and $\beta/2-t,\beta/2-s>0$. Rewrite (0.8) as
$$
C(t+s)=\alpha+\int_0^\infty
\frac{
e^{-\lambda t}e^{-\lambda s}
+e^{-\lambda(\beta/2-t)}e^{-\lambda(\beta/2-s)}
}{1-e^{-\beta\lambda}}\,d\rho(\lambda).
\tag{3.4}
$$
For real $f\in C_c^\infty((0,\beta/2))$, Tonelli (all factors nonnegative inside the square; cross terms are not needed) yields
$$
\begin{aligned}
Q_C(f)
&=\alpha\left(\int_0^{\beta/2}f(t)\,dt\right)^2\\
&\quad+\int_0^\infty\frac{
\left(\int_0^{\beta/2} f(t)e^{-\lambda t}\,dt\right)^2
+\left(\int_0^{\beta/2} f(t)e^{-\lambda(\beta/2-t)}\,dt\right)^2
}{1-e^{-\beta\lambda}}\,d\rho(\lambda)\ge0 .
\end{aligned}
\tag{3.5}
$$
This proves (2)$\Rightarrow$(1) and (0.8). The case $\rho=0$ gives the constant covariance $C\equiv\alpha$, which is reflection positive trivially.

### 3.2 Proof of Theorem 2

Let $(c_n)_{n\ne0}$ be fixed.

If a finite $c_0$ yields reflection positivity, Theorem 1 produces $\alpha\ge0$ and a positive $\rho$ with (0.4) and (0.9). The pair $(\alpha,\rho)$ is unique for the full sequence $(c_0,(c_n)_{n\ne0})$ by Theorem 1. Can two different $\rho_1,\rho_2$ satisfy (0.9) for the same nonzero coefficients with finite $F_j(0)$? Suppose so. Construct the associated covariances $C_j$ by (0.8) with the minimal choice $\alpha_j=0$ and $c_{0,j}=F_j(0)/\beta$. Then $C_1$ and $C_2$ have the same Fourier coefficients for $n\ne0$, while their $n=0$ coefficients are $c_{0,1},c_{0,2}$. Hence $C_1-C_2$ is a constant $d$. In the bilateral Laplace representation of $C_j$, the measure $\nu_j$ has no atom at $0$ (because $\alpha_j=0$) and is supported on $\mathbb R\setminus\{0\}$. Thus $\nu_1-\nu_2$ is the atom $d\delta_0$, while $\nu_1-\nu_2$ has zero atom at $0$; so $d=0$ and $\nu_1=\nu_2$. Lemma 2 then gives $\rho_1=\rho_2$. Hence $\rho$ and $F(0)$ are intrinsically determined by the nonzero modes alone. This proves (1).

For this unique $\rho$, if $C$ is reflection positive with finite $c_0$, then $\alpha=c_0-F(0)/\beta\ge0$, so $c_0\ge F(0)/\beta$. Conversely, if $c_0\ge F(0)/\beta$, then (0.8) with $\alpha=c_0-F(0)/\beta\ge0$ produces a reflection-positive covariance with the given coefficients. This proves (2). Statement (3) is the contrapositive of (1)+(2). For (4), if $\rho\ne0$, then the integrands in (0.5) are strictly positive on $(0,\infty)$, so $c_n>0$ for every finite $n$, and in particular $c_0^{\rm crit}>0$. $\square$

---

## 4. Proof of Theorem 3 and Proposition 4

### 4.1 Nonconstant finite spectra fail: direct proof

Let $C$ be as in (0.14) with $c_n\ge0$ and some $c_j>0$. For real $f\in C_c^\infty((0,\beta/2))$,
$$
Q_C(f)=c_0\left(\int_0^{\beta/2}f\right)^2
+2\sum_{n=1}^N c_n\left[
\left(\int_0^{\beta/2}f(t)\cos(\omega_nt)\,dt\right)^2
-\left(\int_0^{\beta/2}f(t)\sin(\omega_nt)\,dt\right)^2
\right].
\tag{4.1}
$$
The functions
$$1,\quad \cos(\omega_1 t),\dots,\cos(\omega_N t),\quad
\sin(\omega_1 t),\dots,\sin(\omega_N t)$$
are linearly independent on any nonempty open subinterval of $(0,\beta/2)$: a trigonometric polynomial vanishing on an interval has all its Fourier coefficients zero. Consequently the linear map
$$f\longmapsto \bigl(\int f,\ \{\textstyle\int f\cos\omega_nt\}_{n=1}^N,\ \{\textstyle\int f\sin\omega_nt\}_{n=1}^N\bigr)$$
from $C_c^\infty((0,\beta/2))$ onto $\mathbb R^{2N+1}$ is surjective: if its image were not all of $\mathbb R^{2N+1}$, a nonzero linear combination of the functionals would vanish on all $f$, hence the corresponding trigonometric polynomial would vanish on $(0,\beta/2)$.

Choose $f$ whose cosine moments and constant moment vanish and whose sine moment at an index $j$ with $c_j>0$ equals $1$ while all other sine moments vanish. Then (4.1) gives
$$Q_C(f)=-2c_j<0.$$
So $C$ is not reflection positive. This proves Theorem 3(2) and generalizes Proposition E of [A1]. $\square$

### 4.2 Massless local kernel at $\alpha=2$: an explicit conditionally indefinite family

Take $\beta=2\pi$, $\Omega=1$ and $c_n=|n|^{-2}$ for $n\ne0$. The classical Bernoulli-polynomial Fourier series gives
$$C^{(0)}(\tau)=2\sum_{n=1}^\infty\frac{\cos(n\tau)}{n^2}
=\frac{\pi^2}{3}-\pi\tau+\frac{\tau^2}{2},\qquad 0\le\tau\le2\pi.
\tag{4.2}$$
Let $f\in C_c^\infty((0,\pi))$, write $t=\pi/2+u$, $s=\pi/2+v$ with $u,v\in(-\pi/2,\pi/2)$, and set
$$m_k:=\int_{-\pi/2}^{\pi/2} u^k f(\pi/2+u)\,du,\qquad k=0,1,2.
\tag{4.3}$$
Since $t+s=\pi+u+v$ and
$$C^{(0)}(\pi+z)=\frac{\pi^2}{3}-\pi(\pi+z)+\frac{(\pi+z)^2}{2}
=-\frac{\pi^2}{6}+\frac{z^2}{2},
$$
we obtain
$$
\begin{aligned}
\int_0^\pi\!\!\int_0^\pi f(t)f(s)C^{(0)}(t+s)\,dt\,ds
&=-\frac{\pi^2}{6}m_0^2+\frac12\int\!\!\int f(t)f(s)(u+v)^2\,dt\,ds\\
&=-\frac{\pi^2}{6}m_0^2+m_0m_2+m_1^2 .
\end{aligned}
\tag{4.4}
$$
Adding a constant $c_0\ge0$ adds $c_0m_0^2$, so
$$Q_{C^{(0)}+c_0}(f)=m_1^2+m_0m_2+\left(c_0-\frac{\pi^2}{6}\right)m_0^2.
\tag{4.5}$$
The functionals $f\mapsto m_0,m_1,m_2$ are linearly independent on $C_c^\infty((0,\pi))$ (the functions $1,u,u^2$ are linearly independent on $(-\pi/2,\pi/2)$), so for any prescribed real triple $(m_0,m_1,m_2)$ there is a smooth compactly supported $f$ realizing it. Given any $c_0\in\mathbb R$, choose
$$m_0=1,\qquad m_1=0,\qquad m_2<-\left(c_0-\frac{\pi^2}{6}\right).
$$
Then (4.5) is strict negative. Hence no finite $c_0$ gives reflection positivity. This proves Theorem 3(3). $\square$

### 4.3 Asymptotic obstruction and super-quadratic decay

Assume reflection positivity and Theorem 1 with $\rho\ne0$. With $d\mu(t)=2\sqrt t\,d\rho(\sqrt t)$,
$$F(z)=\int_0^\infty\frac{d\mu(t)}{z+t}.$$
Since $\mu$ is a nonzero positive Radon measure on $(0,\infty)$, there is $z_0>0$ with $m_0:=\mu([0,z_0])>0$. For $z\ge z_0$,
$$F(z)\ge \int_{[0,z_0]}\frac{d\mu(t)}{z+t}
\ge \frac{\mu([0,z_0])}{z+z_0}\ge \frac{m_0}{2z}.
\tag{4.6}$$
Since $c_n=F(\omega_n^2)/\beta$ for $n\ne0$ and $\omega_n^2=\Omega^2n^2$, choosing $|n|$ with $\Omega^2n^2\ge z_0$ gives
$$c_n\ge \frac{m_0}{2\beta\Omega^2n^2},
\tag{4.7}$$
which is (0.13) and proves (0.12). If $c_n=|n|^{-\alpha}$ with $\alpha>2$ (at $\Omega=1$), then $n^2c_n=n^{2-\alpha}\to0$, contradicting (0.12); this proves Theorem 3(4). The same contradiction proves failure whenever $\liminf_{n\to\infty}n^2c_n=0$:

* **Poisson/geometric coefficients** $c_n=r^{|n|}$, $0<r<1$: $n^2r^n\to0$. They are the Fourier coefficients of the positive Poisson kernel
  $$C(\tau)=\frac{1-r^2}{1-2r\cos\tau+r^2}>0,$$
  yet $Q_C$ is not positive semidefinite for any finite $c_0$.
* **Heat/Gaussian coefficients** $c_n=e^{-a n^2}$, $a>0$: $n^2e^{-an^2}\to0$; these are the Fourier coefficients of the Jacobi theta function, which is positive and smooth, yet not reflection positive for any finite $c_0$.
* **Finite spectra**: $n^2c_n=0$ for all large $n$; this recovers Theorem 3(2) from the asymptotic obstruction as well (the direct proof of §4.1 is independent of Widder's theorem).

This proves Theorem 3(5). $\square$

### 4.4 Proposition 4: conditional reflection positivity for $0<\alpha<2$

Fix $0<\alpha<2$ and $\beta=2\pi$, $\Omega=1$. Define
$$\rho_\alpha(dE):=2\sin\Bigl(\frac{\pi\alpha}{2}\Bigr)\,E^{-\alpha}\,dE
\qquad(E>0).
\tag{4.8}$$
For $n\ne0$,
$$
\frac1{2\pi}\int_0^\infty\frac{2E}{E^2+n^2}\,d\rho_\alpha(E)
=\frac{2\sin(\pi\alpha/2)}{\pi}\int_0^\infty \frac{E^{1-\alpha}}{E^2+n^2}\,dE
=\frac1{|n|^\alpha},
\tag{4.9}
$$
where we used $\int_0^\infty x^{\mu-1}/(x^2+n^2)\,dx=\frac{\pi}{2}|n|^{\mu-2}/\sin(\pi\mu/2)$ with $\mu=2-\alpha$. Thus $\rho_\alpha$ is the formal Stieltjes measure for $c_n=|n|^{-\alpha}$; it fails (0.4) because $\int_0^1 E^{-1-\alpha}\,dE=\infty$.

For $\varepsilon>0$, truncate
$$\rho_\alpha^{(\varepsilon)}(dE):=1_{[\varepsilon,\infty)}(E)\,\rho_\alpha(dE).$$
This is a finite positive measure satisfying (3.1). Let $C_\varepsilon$ be the covariance (0.8) constructed from $\rho_\alpha^{(\varepsilon)}$ and $\alpha_{\rm zero}=0$. By §3.1, $C_\varepsilon$ is reflection positive:
$$Q_{C_\varepsilon}(f)\ge0\qquad
\text{for all }f\in C_c^\infty((0,\pi)).
\tag{4.10}$$
Its Fourier coefficients are
$$c_n^{(\varepsilon)}=\frac1{2\pi}\int_\varepsilon^\infty\frac{2E}{E^2+n^2}\,d\rho_\alpha(E)
\quad(n\in\mathbb Z),
\tag{4.11}$$
with
$$c_0^{(\varepsilon)}=\frac1{2\pi}\int_\varepsilon^\infty\frac{2}{E}\,d\rho_\alpha(E)
=\frac{2\sin(\pi\alpha/2)}{\pi}\int_\varepsilon^\infty E^{-1-\alpha}\,dE<\infty.
\tag{4.12}$$
Define $D_\varepsilon(\tau):=C_\varepsilon(\tau)-c_0^{(\varepsilon)}$ (subtracting the constant kernel $c_0^{(\varepsilon)}$, which has only the $n=0$ Fourier coefficient). Then for every $f$ with $\int_0^\pi f=0$,
$$Q_{C_\varepsilon}(f)=Q_{D_\varepsilon}(f),
\tag{4.13}$$
because a constant kernel contributes $c_0^{(\varepsilon)}(\int f)^2=0$.

We examine the limit $\varepsilon\downarrow0$. For $0<\tau<2\pi$,
$$D_\varepsilon(\tau)=\int_\varepsilon^\infty
\left(\frac{e^{-E\tau}+e^{-E(2\pi-\tau)}}{1-e^{-2\pi E}}-\frac1{\pi E}\right)\rho_\alpha(E)\,dE,
\tag{4.14}$$
Here we used that the constant function $c_0^{(\varepsilon)}$ equals its $n=0$ Fourier coefficient,
$$c_0^{(\varepsilon)}
=\frac1{2\pi}\int_\varepsilon^\infty\frac{2}{E}\rho_\alpha(E)\,dE
=\int_\varepsilon^\infty\frac{1}{\pi E}\rho_\alpha(E)\,dE .$$
Thus (4.14) is exact.

As $E\downarrow0$,
$$\frac{e^{-E\tau}+e^{-E(2\pi-\tau)}}{1-e^{-2\pi E}}
=\frac{2-2\pi E+O(E^2)}{2\pi E\,(1-\pi E+O(E^2))}
=\frac1{\pi E}+O(E).
\tag{4.15}$$
Let us verify the linear term cancels: numerator $2-2\pi E+E^2(\tau^2+(2\pi-\tau)^2)/2+O(E^3)$; denominator $2\pi E(1-\pi E+\frac{2}{3}\pi^2E^2+O(E^3))$; ratio $=\frac1{\pi E}\frac{1-\pi E+O(E^2)}{1-\pi E+O(E^2)}=\frac1{\pi E}+O(E)$. Thus the integrand in (4.14) is $O(E)\cdot O(E^{-\alpha})=O(E^{1-\alpha})$ as $E\downarrow0$, which is integrable because $\alpha<2$; as $E\to\infty$ it is $O(e^{-cE})E^{-\alpha}$, also integrable. By dominated convergence, $D_\varepsilon(\tau)$ converges pointwise on $(0,2\pi)$ to
$$D(\tau):=\int_0^\infty
\left(\frac{e^{-E\tau}+e^{-E(2\pi-\tau)}}{1-e^{-2\pi E}}-\frac1{\pi E}\right)\rho_\alpha(E)\,dE.
\tag{4.16}$$
For fixed compact $K\Subset(0,\pi)\times(0,\pi)$ the same dominated estimate is uniform in $(t,s)\in K\times K$, so $D_\varepsilon(t+s)\to D(t+s)$ uniformly on $K\times K$.

The Fourier coefficients of $D_\varepsilon$ are $0$ at $n=0$ and $c_n^{(\varepsilon)}$ at $n\ne0$. By (4.9), $c_n^{(\varepsilon)}\to |n|^{-\alpha}$ as $\varepsilon\downarrow0$ for every $n\ne0$. Moreover, the bound $O(E)\cdot O(E^{-\alpha})$ near $E=0$ together with the exponential decay at $E=\infty$ gives an absolutely $\rho_\alpha\times du$-integrable dominating function, so Fubini applies to (4.16) and shows directly that the $n\ne0$ Fourier coefficients of $D$ are $|n|^{-\alpha}$ while the $n=0$ coefficient is $0$ (the integral of the bracket over $(0,2\pi)$ vanishes for every $E>0$). Therefore $D=C^{(0)}_\alpha$ a.e. on $(0,2\pi)$; since both are continuous on $(0,2\pi)$, $D=C^{(0)}_\alpha$ everywhere. (Alternatively, (4.16) is the explicit summation formula for $C^{(0)}_\alpha$.)

Finally, for real $f\in C_c^\infty((0,\pi))$ with $\int_0^\pi f=0$, by (4.13), uniform convergence on the support square, and (4.10),
$$
0\le Q_{C_\varepsilon}(f)=Q_{D_\varepsilon}(f)
\longrightarrow Q_{C^{(0)}_\alpha}(f).
$$
This proves (0.17) and Proposition 4. $\square$

**Remark 5.** The truncation argument shows why a constant zero-mode addition is special: for $0<\alpha<2$ the divergence of $c_0^{(\varepsilon)}$ is independent of $\tau$ (leading term $1/(\pi E)$ in (4.14)), and subtracting it leaves a conditionally reflection-positive kernel on mean-zero test functions. It does not by itself produce a finite minimizer $c_0$; by Theorem 2, finiteness of the minimizer is equivalent to existence of a Stieltjes interpolant with finite $F(0)$.

---

## 5. Spectral measures: singular, atomic, and non-Lebesgue examples

Theorem 1 allows an arbitrary positive Borel measure $\rho$ with $\int\lambda^{-1}d\rho<\infty$; it need not have a density and $C$ need not be smooth at the seam $\tau\in\beta\mathbb Z$.

### 5.1 Finite atomic mixtures

Let $0<E_1<\dots<E_M$ and $w_j>0$, and set $\rho:=\sum_{j=1}^M w_j\delta_{E_j}$. Then
$$F(z)=\sum_{j=1}^M\frac{2w_jE_j}{E_j^2+z},\qquad
F(0)=\sum_{j=1}^M\frac{2w_j}{E_j},
\tag{5.1}$$
and
$$c_n=\frac1\beta\sum_{j=1}^M\frac{2w_jE_j}{E_j^2+\omega_n^2}\quad(n\ne0),
\qquad
c_0^{\rm crit}=\frac1\beta\sum_{j=1}^M\frac{2w_j}{E_j}.
\tag{5.2}$$
The covariance (0.8) is the finite sum
$$C(\tau)=\alpha+\sum_{j=1}^M w_j\,
\frac{e^{-E_j\tau}+e^{-E_j(\beta-\tau)}}{1-e^{-\beta E_j}},
\tag{5.3}$$
a sum of $M$ independent harmonic-oscillator KMS two-point functions. These are non-Lebesgue (atomic) spectral data; they are exactly the KMS two-point functions of a finite direct sum of bosonic modes of energies $E_j$ with weights $w_j$.

### 5.2 Single harmonic oscillator / local massive kernel

Take $M=1$, $E=m>0$, $w=1/(2m)$ in (5.1). Then $F(z)=1/(z+m^2)$ and
$$c_n=\frac{1}{\beta(\omega_n^2+m^2)}\quad(n\ne0),
\qquad
c_0^{\rm crit}=\frac{1}{\beta m^2}.
\tag{5.4}$$
For $c_0=c_0^{\rm crit}$ (zero defect $\alpha=0$), the sum over all $n\in\mathbb Z$ is the thermal covariance of the local harmonic oscillator of frequency $m$:
$$C(\tau)=\sum_{n\in\mathbb Z}\frac{e^{i\omega_n\tau}}{\beta(\omega_n^2+m^2)}
=\frac{\cosh\!\bigl(m(\beta/2-|\tau|)\bigr)}{2m\sinh(\beta m/2)},
\qquad |\tau|<\beta .
\tag{5.5}$$
For $\beta=2\pi$ this is the formula used in `verify.py`. Any $c_0\in[c_0^{\rm crit},\infty)$ is allowed (add $\alpha=c_0-c_0^{\rm crit}\ge0$); any $c_0<c_0^{\rm crit}$ fails. This gives a fully explicit sharp zero-mode threshold for a standard nonlocal/thermal benchmark.

### 5.3 Fractional massive kernels and continuous spectral measures

Let $m>0$, $0<\alpha<2$, $s=\alpha/2\in(0,1)$, and consider the fractional massive symbol $K(\omega)=m^2+|\omega|^\alpha$. Its Matsubara coefficients are $c_n=1/(\beta(m^2+\omega_n^\alpha))$ ($n\ne0$), so
$$F(z)=\frac{1}{m^2+z^s},\qquad F(0)=\frac1{m^2},\qquad c_0^{\rm crit}=\frac1{\beta m^2}.
\tag{5.6}$$
Here $F$ is Stieltjes with the explicit positive density (the change of variables $\lambda=\sqrt t$ of the archived Stieltjes formula [A1, (1.8)]):
$$\rho(d\lambda)=\frac{\sin(\pi s)}{\pi}\,
\frac{\lambda^{2s}}{m^4+2m^2\lambda^{2s}\cos(\pi s)+\lambda^{4s}}\,d\lambda ,
\qquad \lambda>0.
\tag{5.7}$$
Indeed with $t=\lambda^2$, $\int_0^\infty (z+\lambda^2)^{-1}\rho(d\lambda)
=\int_0^\infty\rho_{\rm arch}(t)(z+t)^{-1}dt=(m^2+z^s)^{-1}$. Thus (5.7) is a continuous non-atomic spectral measure satisfying Theorem 1; it also verifies that the present single-temperature classification reproduces the massive all-temperature class of [A1] with zero defect.

### 5.4 Massless fractional kernels: the formal density and the seam singularity

For $K(\omega)=|\omega|^\alpha$, $0<\alpha<2$, the formal density is (4.8), $\rho_\alpha(dE)=2\sin(\pi\alpha/2)E^{-\alpha}dE$. It satisfies the nonzero-frequency moments (4.9) but violates (0.4). Theorem 2 then says: **if** the nonzero sequence $|n|^{-\alpha}$ admits any positive measure satisfying (0.4) and (0.9) (necessarily different from the formal $\rho_\alpha$), then the critical zero-mode variance is its $F(0)/\beta$; if not, no finite zero mode exists. For $\alpha=2$ and $\alpha>2$ we proved that no finite zero mode exists (Theorem 3(3),(4)). Proposition 4 proves conditional positivity on mean-zero test functions for $0<\alpha<2$.

### 5.5 Singular memory kernels

If $C$ has a power-law singularity at the seam $\tau=0$ (for example $C(\tau)\sim c\,\tau^{\alpha-1}$ for $0<\alpha<1$), then $C$ is still continuous on $(0,\beta)$ and in $L^1(0,\beta)$, so Theorem 1 applies verbatim. The measure $\rho$ may be atomic, have a density, or be singular continuous; no differentiability of $C$ is used in the proof, except for the pointwise convergence checks in the examples. This is the sense in which Theorem 1 covers non-Lebesgue/singular memory kernels.

---

## 6. Deterministic verification

`verify.py` is deterministic and uses `numpy`, `scipy`, `sympy`, and `mpmath` with fixed finite truncations and fixed grids. It checks:

1. **Atomic Stieltjes mixture (Theorem 1):** exact Fourier coefficients of (5.3) via high-order Gauss quadrature; PSD of the kernel matrix $C(t_i+t_j)$; sharpness of the threshold (subtracting $0.05$ creates a negative eigenvalue, adding $0.2$ stays PSD).
2. **Stieltjes identity for the fractional massive density (5.7):** numerical evaluation of $\int_0^\infty 2\lambda(\lambda^2+z)^{-1}\rho(d\lambda)$ versus $(m^2+z^s)^{-1}$, and of $F(0)=1/m^2$, for several $z$.
3. **Local harmonic oscillator threshold (5.4)--(5.5):** exact closed-form kernel; PSD at $c_0=c_0^{\rm crit}$, negative eigenvalue at $c_0=c_0^{\rm crit}-0.02$, PSD at $c_0^{\rm crit}+0.02$.
4. **Finite-spectrum counterexamples:** symbolic verification of Proposition E's one-cosine witness and a numerical two-mode witness; plus the linear-independence/negative-direction proof check.
5. **Asymptotic obstruction examples:** exact Poisson kernel for $r=0.5$, Gaussian heat kernel for $a=0.4$, and fractional $\alpha=2.5$ kernel; all produce negative eigenvalues, while $n^2c_n\to0$.
6. **Massless local $\alpha=2$ (Theorem 3(3)):** symbolic verification of (4.2) and of the quadratic form (4.5); explicit smooth compactly supported test function with prescribed moments giving $Q<0$ for a sample $c_0$.
7. **Conditional reflection positivity (Proposition 4):** for $\alpha\in\{0.25,0.5,0.75,1,1.5\}$, the kernel matrix is negative on the full space at $c_0=0$ but nonnegative on the orthogonal complement of the constant functional; also $C_\alpha^{(0)}(\pi)=-2\eta(\alpha)<0$.
8. **Formal massless Stieltjes moments:** for $\alpha\in\{0.4,0.75,1.5\}$, numerical verification of (4.9) for $n=1,2,3$, and divergence of $\int_\varepsilon^\infty E^{-1}\rho_\alpha$ as $\varepsilon\downarrow0$ (Theorem 2 threshold $=+\infty$ for the formal density).
9. **KMS symmetry / consistency:** $C(\beta-\tau)=C(\tau)$ for the constructed covariances.

No numerical step is used in place of an analytic proof.

---

## 7. What is new, what is imported, and what is not claimed

### New results of this report

1. **Theorem 1:** a complete if-and-only-if classification of all single-temperature reflection-positive stationary covariances with nonnegative Fourier coefficients satisfying (C), in terms of an arbitrary positive Borel measure $\rho$ with $\int\lambda^{-1}d\rho<\infty$ (equivalently a Stieltjes interpolant $F$ with finite $F(0)$) and an independent zero-mode defect $\alpha\ge0$. This answers the single-temperature question explicitly left open in [A1] (Remark 6).
2. **Theorem 2:** the exact zero-mode threshold $c_0^{\rm crit}=F(0)/\beta$, the arbitrariness of the excess $\alpha\ge0$, and uniqueness of $\rho$ from the nonzero Matsubara modes.
3. **Theorem 3:** the asymptotic obstruction $\liminf n^2c_n>0$ with explicit constant, the no-go for all nonconstant finite positive spectra, the explicit no-go at massless local $\alpha=2$ by a moment form, and the $n^2c_n\to0$ no-go covering Poisson/geometric, heat-kernel and super-quadratic fractional sequences.
4. **Proposition 4:** conditional reflection positivity on mean-zero test functions of the massless fractional modes for $0<\alpha<2$, via the explicit truncated massless spectral measure.
5. **Singular/non-Lebesgue extension:** the classification does not assume smoothness at the seam or a Lebesgue density for $\rho$; the atomic and continuous explicit families (5.1)--(5.7) are worked out.

### Imported/archived (not new)

- The all-temperature massive/gapped Bernstein classification, Theorem A of `swarm_smy53ro7n_m6` [A1], and its explicit massive density (1.8)/(4.3) from Volume I `swarm_smy45encj_m1`, reused in (5.7).
- The massless zero-mode no-go at $c_0=0$ (Theorem C of [A1], $C^{(0)}_\alpha(\pi)=-2\eta(\alpha)<0$), quoted and checked but not claimed new; Proposition 4 and Theorem 2 go beyond it.
- The one-cosine finite-spectrum counterexample (Proposition E of [A1]), quoted as a special case of Theorem 3(2).
- Widder's exponential-convexity theorem on an interval (classical; [Widder], [RP, Thm. 3.2]); standard Stieltjes-transform facts.

### Not claimed

- No claim of literature priority or exhaustive literature search.
- For the massless fractional sequence $|n|^{-\alpha}$ with $0<\alpha<2$ we do **not** assert a closed-form value of the Stieltjes threshold, nor do we prove that a finite Stieltjes interpolant exists; Theorem 2 reduces the question exactly to existence of such an interpolant, and Proposition 4 proves the conditional positivity that explains the obstruction. (Numerically the kernel matrices admit a finite threshold for the values tested; this is not used as a proof.)
- No interacting fields, no non-Gaussian thermal measures, no non-translation-invariant zero-mode couplings, and no claim about kernels for which $C$ is not a function (e.g. a pure delta at the seam).
- Numerical checks corroborate; they do not replace the analytic proofs.

---

## References / sources

See `sources.md` for full provenance. Main classical and archived inputs:
- [Widder] D. V. Widder, *The Laplace Transform*, Princeton University Press, 1941 (Thm. VI.21); see also the statement in [RP, Thm. 3.2].
- [RP] Reflection positivity on real intervals / positive definite functions, arXiv:1608.04010, Theorem 3.2 (classical Widder representation).
- [A1] `swarm_smy53ro7n_m6`, `results/fractional_qft_string_findings_v/swarm_smy53ro7n_m6/report.md` (Theorem A, Proposition E, Theorems C, D; accepted report of follow-up swarm `smy53ro7n`).
- Volume I `swarm_smy45encj_m1`, `results/fractional_qft_string_findings/swarm_smy45encj_m1/report.tex`, Theorem 1 (Stieltjes density (1.8)).
- Volume I `swarm_smy45encj_m8`, `results/fractional_qft_string_findings/swarm_smy45encj_m8/report.md`, §9 item 6 (the original open problem statement).
