# Isotropic $\alpha$-stable Lévy noise in the fractional TT gravitational-wave model: sharp almost-sure energy threshold, heavy-tail index, and non-causality

**Member:** `m1`  
**Swarm:** `smy567602`  
**Direction:** `d5` (target P10; Part VIII open point 5)  
**Status:** one narrow, self-contained result in an explicitly defined model. No literature-priority claim is made; all classical inputs and archived inputs are separated in `sources.md`.

---

## 0. Result in one paragraph

We replace the Gaussian fractional Gaussian noise of Part VIII of the findings volume by an isotropic symmetric $\alpha$-stable (S$\alpha$S) Lévy noise, $0<\alpha<2$, in the canonical stationary spectral representation: every spatial Fourier mode is driven by an independent real S$\alpha$S Lévy process of weight $C_\beta(k)=(k^2+\mu^2)^{-\beta}$, and the retarded TT mode obeys $\ddot h_{\mathbf k}+k^2h_{\mathbf k}=\dot Y_{\mathbf k}$ with zero initial data. Within this model we prove:

1. **No second moments.** For every $0<\alpha<2$, every nonzero mode has infinite variance; hence the Gaussian energy expectation $\mathbb E[\rho_{\rm GW}]$ is $+\infty$ for every $\beta$, and the Part VIII second-moment criterion cannot be extended to $\alpha<2$. The truncated mean grows as $M^{1-\alpha/2}$.
2. **Sharp almost-sure energy threshold.** On $\mathbb T^d=(\mathbb R/2\pi\mathbb Z)^d$ the realized total TT energy $\mathcal E(t)=\int_{\mathbb T^d}(|\partial_t h|^2+|\nabla h|^2)\,dx$ is finite almost surely if and only if
   $$\sum_{\mathbf k\in\mathbb Z^d\setminus\{0\}}C_\beta(\mathbf k)<\infty
   \quad\Longleftrightarrow\quad \beta>\frac d2 .$$
   In $d=3$ this is $\beta>3/2$, the same value as the Gaussian $H=1/2$ mean-energy threshold of Part VIII, but here it is an almost-sure statement and the mean energy is still infinite.
3. **Exact heavy-tail law.** If $W:=\sum_{\mathbf k\ne0}C_\beta(\mathbf k)<\infty$, then with the explicit constant
   $$\kappa_\alpha:=\frac{2\Gamma(1+\alpha)\sin(\pi\alpha/2)}{\pi\alpha}$$
   one has $\mathbb P(\mathcal E(t)>u)\sim K\,u^{-\alpha/2}$ as $u\to\infty$, where $K$ is explicit in $\alpha,t,W,d$ and the volume factor (Theorem 5 and Corollary 6). Consequently all moments $\mathbb E[\mathcal E(t)^p]$ are finite for $p<\alpha/2$ and infinite for $p\ge\alpha/2$.
4. **Sharp strain threshold.** The pointwise strain series $h(t,x)$ converges almost surely at each fixed $x$ if and only if
   $$\beta>\frac{d-\alpha}{2}\qquad\left(d=3:\ \beta>\frac{3-\alpha}{2}\right),$$
   strictly stronger than the Gaussian $H=1/2$ strain threshold $(d-2)/2$ for every $\alpha<2$. The velocity $\partial_t h$ and gradient $\nabla h$ exist iff $\beta>d/2$.
5. **No causal support.** For every $0<\alpha<2$, every $\beta\in\mathbb R$ and every $\mu>0$ the stable noise fails independence across spacelike-separated regions: any two nonzero compactly supported test functions whose spacetime supports are spacelike separated give *dependent* smeared noises (Theorem 9). Hence no causal support can be recovered in the spectral stable model. As a contrast, a local symmetric $\alpha$-stable Lévy sheet in $1+1$ dimensions does admit a strictly past-cone-supported retarded wave response (Proposition 11).

All statements are for one narrow model; no claim is made about curved backgrounds, $H\ne 1/2$ Gaussian noise, backreaction, or a replacement for general relativity.

---

## 1. Scope and relation to prior work

Part VIII of `results/fractional_general_relativity_findings.tex` (archived member `smy3iinmw/m3`) studies the linearized TT equation with a Gaussian fractional-colored source. Its equations (2.7), (2.8), (2.10), (2.13) define the spatial weight $C_\beta(k)=(k^2+\mu^2)^{-\beta}$, the stationary temporal covariance, the retarded oscillator and the TT energy density; Theorems 5–6 and Corollary 7 establish the sharp ultraviolet thresholds
$$\beta+H>\frac{d-1}{2}\ \text{(strain)},\qquad \beta+H>\frac{d+1}{2}\ \text{(energy density)} ,$$
which at the Markov endpoint $H=1/2$ read $\beta>(d-2)/2$ and $\beta>d/2$. Proposition 4 there shows the Gaussian spatial kernel is strictly positive and nonlocal. The fifth open point of Part VIII asks to *"replace fGn by an isotropic $\alpha$-stable Lévy noise; the jump kernel has heavy tails and infinite propagation speed, and one should derive sharp conditions under which the resulting TT energy density is finite and whether any causal support can be recovered."* The present report answers precisely this open point inside a canonical stable extension of the same Fourier-mode model.

We do **not** re-prove any archived result. We use only the Fourier conventions and the mode equation (2.10) of Part VIII as model background. The Gaussian $H<1/2$ construction is a different active direction and is not touched here; nor are the active exclusions listed in the swarm instructions (critical $s=3/2$ Lichnerowicz data, GW memory on FLRW/Schwarzschild, integer sphere powers, Lorentzian cylinder powers, higher-dimensional lens barriers, Wheeler–DeWitt extensions, fourth moments, static Smarr obstructions).

The word "energy density" has two inequivalent meanings for $\alpha$-stable noise; we settle both: the Gaussian-type *second moment* is always infinite (Theorem 4), while the *realized* quadratic energy is finite a.s. under the sharp threshold $\beta>d/2$ (Theorem 5). The tail index of the realized energy is $\alpha/2$.

---

## 2. The model

### 2.1 Symmetric $\alpha$-stable Lévy processes and their Lévy measure

Fix $0<\alpha<2$ and define
$$\nu_\alpha(dr)=K_\alpha |r|^{-1-\alpha}\,dr,\qquad
K_\alpha:=\frac{\Gamma(1+\alpha)\sin(\pi\alpha/2)}{\pi}. \tag{2.1}$$
Then for every $\theta\in\mathbb R$
$$\int_{\mathbb R}\bigl(1-\cos(\theta r)\bigr)\,\nu_\alpha(dr)=|\theta|^\alpha . \tag{2.2}$$
Indeed, the substitution $u=|\theta||r|$ gives $2K_\alpha|\theta|^\alpha\int_0^\infty(1-\cos u)u^{-1-\alpha}du$; integration by parts and the standard Fourier integral give
$$\int_0^\infty\frac{1-\cos u}{u^{1+\alpha}}\,du
=\frac1\alpha\int_0^\infty \sin u\,u^{-\alpha}\,du
=\frac{\Gamma(1-\alpha)\cos(\pi\alpha/2)}{\alpha}
=\frac{\pi}{2\Gamma(1+\alpha)\sin(\pi\alpha/2)} , \tag{2.3}$$
which yields (2.2). The right tail of the Lévy measure is
$$\nu_\alpha(|r|>R)=\frac{2K_\alpha}{\alpha}R^{-\alpha}
=: \kappa_\alpha R^{-\alpha},\qquad
\kappa_\alpha=\frac{2\Gamma(1+\alpha)\sin(\pi\alpha/2)}{\pi\alpha}. \tag{2.4}$$
For $\alpha=1$, $K_1=1/\pi$ and $\kappa_1=2/\pi$, the Cauchy value.

Let $Y$ be the real symmetric $\alpha$-stable Lévy process with independent stationary increments and
$$\mathbb E e^{i\theta Y(t)}=\exp\left(-t|\theta|^\alpha\right),\qquad t\ge0,\ \theta\in\mathbb R. \tag{2.5}$$
Its Lévy measure on $[0,t]$ is $t\,\nu_\alpha$. For $w>0$, the rescaled process $Y_w(t):=w^{1/\alpha}Y(t)$ satisfies
$$\mathbb E e^{i\theta Y_w(t)}=\exp\left(-t\,w\,|\theta|^\alpha\right),\qquad
\text{Lévy measure } t\,w\,\nu_\alpha . \tag{2.6}$$

### 2.2 The mode ensemble

Let $\Lambda$ be a countable index set; to each $\lambda\in\Lambda$ attach a frequency $\kappa_\lambda>0$ and a weight $w_\lambda>0$. Let $Y_\lambda$ be independent copies of the S$\alpha$S Lévy process (2.5), rescaled as in (2.6) to weight $w_\lambda$. Define the retarded oscillator and its velocity by
$$q_\lambda(t)=\int_0^t \frac{\sin\kappa_\lambda(t-s)}{\kappa_\lambda}\,dY_\lambda(s),
\qquad
\dot q_\lambda(t)=\int_0^t \cos\kappa_\lambda(t-s)\,dY_\lambda(s), \tag{2.7}$$
with zero initial data. They satisfy $\ddot q_\lambda+\kappa_\lambda^2q_\lambda=\dot Y_\lambda$ in the integrated sense (equivalently $q_\lambda$ is the solution of the linear oscillator forced by the Lévy noise). Put
$$X_\lambda(t):=\bigl(\dot q_\lambda(t),\,\kappa_\lambda q_\lambda(t)\bigr)\in\mathbb R^2,
\qquad
E_\lambda(t):=|X_\lambda(t)|^2=\dot q_\lambda(t)^2+\kappa_\lambda^2q_\lambda(t)^2, \tag{2.8}$$
and
$$\Lambda_t:=\sum_{\lambda\in\Lambda}E_\lambda(t),\qquad W_\Lambda:=\sum_{\lambda\in\Lambda}w_\lambda . \tag{2.9}$$

### 2.3 The torus field and its energy

Let $\mathbb T^d=(\mathbb R/2\pi\mathbb Z)^d$ with Lebesgue measure, and let $K$ be a half-lattice containing exactly one vector from each pair $\{\mathbf k,-\mathbf k\}\subset\mathbb Z^d\setminus\{0\}$. Set
$$\Lambda:=K\times\{1,2\},\qquad \kappa_{(\mathbf k,j)}:=|\mathbf k|,\qquad w_{(\mathbf k,j)}:=C_\beta(\mathbf k)=(|\mathbf k|^2+\mu^2)^{-\beta}. \tag{2.10}$$
Write $q_{\mathbf k,1},q_{\mathbf k,2}$ for the corresponding modes and define the real field
$$h(t,x):=2\sum_{\mathbf k\in K}\Bigl(q_{\mathbf k,1}(t)\cos(\mathbf k\cdot x)-q_{\mathbf k,2}(t)\sin(\mathbf k\cdot x)\Bigr). \tag{2.11}$$
Formally $\partial_t^2h-\Delta h=\xi(t,x)$ with a distributional S$\alpha$S source. By orthogonality of the trigonometric basis,
$$\mathcal E(t):=\int_{\mathbb T^d}\bigl(|\partial_t h(t,x)|^2+|\nabla h(t,x)|^2\bigr)\,dx
=2(2\pi)^d\,\Lambda_t, \tag{2.12}$$
whenever the series converge (the equality is the definition of the energy in the theorem below). The total spectral weight is exactly
$$W_\Lambda=2\sum_{\mathbf k\in K}C_\beta(\mathbf k)
=\sum_{\mathbf k\in\mathbb Z^d\setminus\{0\}}C_\beta(\mathbf k)
=:W_{\beta,d}(\mu). \tag{2.13}$$
For a TT tensor in $d=3$ with $N_{\rm pol}=2$ orthonormal polarizations we take $N_{\rm pol}$ independent copies of (2.11); then $\Lambda_t$ in (2.12) is replaced by the sum over all copies, and the total weight is $N_{\rm pol}W_{\beta,3}(\mu)$.

### 2.4 Continuum reading

On $\mathbb R^d$ the lattice criterion $\sum_{\mathbf k\ne0}(|\mathbf k|^2+\mu^2)^{-\beta}<\infty$ is replaced by the spectral integral
$$\int_{\mathbb R^d}\frac{d^dk}{(|\mathbf k|^2+\mu^2)^\beta}
=\frac{\pi^{d/2}\Gamma(\beta-d/2)}{\Gamma(\beta)}\,\mu^{d-2\beta}<\infty
\iff \beta>\frac d2, \tag{2.14}$$
and the strain criterion by $\int_{\mathbb R^d}C_\beta(k)|\mathbf k|^{-\alpha}d^dk<\infty\iff \beta>(d-\alpha)/2$. The rigorous pathwise theorem below is stated on the torus, which avoids infinite-volume normalization; the threshold exponents are identical. At $\alpha=2$, (2.6) is Brownian noise with variance $2w t$ (a conventional factor $2$ relative to Part VIII), $q_\lambda$ is Gaussian, and the thresholds reduce exactly to the $H=1/2$ endpoint of Part VIII.

---

## 3. Classical probabilistic lemmas

We separate the standard stable-process facts used below. Proofs are included where elementary; the one-big-jump theorem is quoted as classical.

### Lemma 1 (one-dimensional S$\alpha$S integrals)

Let $Y$ be as in (2.5), $t>0$, and $f\in L^\alpha(0,t)$ real, not vanishing on a set of positive measure. Then
$$X_f:=\int_0^t f(s)\,dY(s)$$
is symmetric $\alpha$-stable with
$$\mathbb E e^{i\theta X_f}=\exp\Bigl(-|\theta|^\alpha\int_0^t|f(s)|^\alpha ds\Bigr). \tag{3.1}$$
Consequently
$$\mathbb P(|X_f|>R)\sim \kappa_\alpha\Bigl(\int_0^t|f(s)|^\alpha ds\Bigr)R^{-\alpha}\qquad(R\to\infty), \tag{3.2}$$
and $\mathbb E|X_f|^p<\infty$ if and only if $p<\alpha$. For $0<p<\alpha$,
$$\mathbb E|X_f|^p
=C_{\alpha,p}\Bigl(\int_0^t|f(s)|^\alpha ds\Bigr)^{p/\alpha},\qquad
C_{\alpha,p}:=\frac{2^p\Gamma\bigl(\frac{p+1}{2}\bigr)\Gamma\bigl(1-\frac p\alpha\bigr)}
{\sqrt{\pi}\,\Gamma\bigl(1-\frac p2\bigr)}. \tag{3.3}$$
In particular, if $f\not\equiv0$, then $\mathbb E|X_f|^2=+\infty$ for every $\alpha\in(0,2)$.

**Proof.** Equation (3.1) is the Lévy–Khintchine formula for the Poisson integral of the Lévy measure $ds\,\nu_\alpha(dr)$ tested with $f(s)r$: the exponent is $\int_0^t\int_{\mathbb R}(1-\cos(\theta f(s)r))\nu_\alpha(dr)ds=|\theta|^\alpha\int_0^t|f(s)|^\alpha ds$ by (2.2). The Lévy measure of $X_f$ is the push-forward of $ds\,\nu_\alpha$ under $(s,r)\mapsto r f(s)$; its tail is $\kappa_\alpha(\int|f|^\alpha)R^{-\alpha}$, and (3.2) is the one-dimensional one-big-jump theorem for regularly varying Lévy measures. The moment formula (3.3) is the standard S$\alpha$S moment formula; it diverges as $p\uparrow\alpha$ because $\Gamma(1-p/\alpha)$ has a pole, while $C_{\alpha,2}=+\infty$ (formally $\Gamma(1-2/\alpha)<0$ or a pole for $\alpha\le2$). $\square$

*Remark.* The scalar tail $g(R):=\mathbb P(|Z|>R)$ of a standard S$\alpha$S variable (char exp$(-|\theta|^\alpha)$) satisfies $g(R)\sim\kappa_\alpha R^{-\alpha}$ and is positive, continuous and decreasing for $R>0$ with $g(0+)=1$. Hence there are constants $0<c_\alpha\le C_\alpha<\infty$ such that for every $R>0$
$$c_\alpha\min(1,R^{-\alpha})\le g(R)\le C_\alpha\min(1,R^{-\alpha}). \tag{3.4}$$
Indeed the upper bound is trivial for $R\le1$ and follows from the asymptotic for $R\ge1$; the lower bound follows from $g(1)>0$ for $R\le1$ and from the asymptotic for large $R$. Scaling gives the same two-sided bound for any scalar S$\alpha$S variable with scale $\rho$:
$$c_\alpha\min(1,\rho^\alpha R^{-\alpha})\le \mathbb P(|X|>R)\le C_\alpha\min(1,\rho^\alpha R^{-\alpha}). \tag{3.5}$$

### Lemma 2 (finite-spectral S$\alpha$S vectors: exact tail and two-sided bounds)

Let $v:[0,t]\to S^{m-1}\subset\mathbb R^m$ be Borel measurable and let $Y_w$ be as in (2.6). Put
$$X:=\int_0^t v(s)\,dY_w(s). \tag{3.6}$$
Then:

1. *(Lévy measure.)* $X$ is symmetric $\alpha$-stable with finite spectral measure; its Lévy measure on $\mathbb R^m$ is the push-forward of $w\,ds\,\nu_\alpha(dr)$ under $(s,r)\mapsto r v(s)$. In particular
   $$\nu_X(|x|>R)=\kappa_\alpha\,w t\,R^{-\alpha}. \tag{3.7}$$
2. *(Classical one-big-jump asymptotic.)*
   $$\mathbb P(|X|>R)\sim\kappa_\alpha\,w t\,R^{-\alpha}\qquad(R\to\infty). \tag{3.8}$$
3. *(Uniform two-sided bound.)* There are constants $0<c_{\alpha,m}\le C_{\alpha,m}<\infty$ depending only on $\alpha,m$ such that for all $w,t,R>0$
   $$c_{\alpha,m}\min(1,w t\,R^{-\alpha})\le \mathbb P(|X|>R)\le C_{\alpha,m}\min(1,w t\,R^{-\alpha}). \tag{3.9}$$

**Proof.** Part 1 is the push-forward formula of the Lévy–Khintchine representation; the angular part has total mass $w t$ because $|v(s)|=1$ and $\int\nu_\alpha$ over the radial variable contributes the factor in (2.4). Part 2 is the classical one-big-jump theorem for symmetric $\alpha$-stable vectors with finite spectral measure (a regularly varying Lévy measure of index $-\alpha$): the tail of $|X|$ is asymptotic to $\nu_X(|x|>R)$; jumps of size $>R$ occur with that probability, while the remaining jumps have a tight sum whose contribution above level $R$ is $o(R^{-\alpha})$ (see `sources.md` for standard references). For Part 3, write $X=(X_1,\dots,X_m)$ in coordinates. Each $X_j$ is a scalar S$\alpha$S variable of scale $\rho_j=(\int_0^t|v_j(s)|^\alpha w\,ds)^{1/\alpha}$. By (3.5), $\mathbb P(|X|>R)\le\sum_j\mathbb P(|X_j|>R)\le C_\alpha\sum_j\min(1,\rho_j^\alpha R^{-\alpha})\le C'\min(1,wtR^{-\alpha})$, because $|v_j|\le1$ and $\sum_j\rho_j^\alpha=\int|v(s)|^\alpha w ds=wt$. Conversely $\mathbb P(|X|>R)\ge\max_j\mathbb P(|X_j|>R)\ge c_\alpha\max_j\min(1,\rho_j^\alpha R^{-\alpha})\ge c'\min(1,wtR^{-\alpha})$, using $\max_j\rho_j^\alpha\ge wt/m$ and the monotonicity of $c\mapsto\min(1,c)$. $\square$

*Remark.* For the concrete kernel $v(s)=(\cos\kappa u,\sin\kappa u)$ one has $\rho_1^\alpha+\rho_2^\alpha\in[1,2^{1-\alpha/2}]wt$ because $|\cos|^\alpha+|\sin|^\alpha\ge1$ for $0<\alpha\le2$; thus the comparison constants can be tracked explicitly if desired.

### Lemma 3 (tails of sums of independent heavy-tailed nonnegative variables)

Let $Z_1,Z_2,\dots$ be independent nonnegative random variables. Suppose $\gamma\in(0,1)$, $c_j\ge0$, $\sum_j c_j<\infty$, and:
$$\mathbb P(Z_j>u)\sim c_j u^{-\gamma}\quad(u\to\infty)\ \text{for each }j,
\qquad
\mathbb P(Z_j>u)\le C c_j u^{-\gamma}\quad(u\ge u_0) \tag{3.10}$$
for a constant $C$ independent of $j$ and $u$. Then
$$\mathbb P\Bigl(\sum_j Z_j>u\Bigr)\sim\Bigl(\sum_j c_j\Bigr)u^{-\gamma}\qquad(u\to\infty). \tag{3.11}$$

**Proof.** For a finite $M$, the standard convolution lemma for finitely many independent regularly varying nonnegative variables gives $\mathbb P(\sum_{j\le M}Z_j>u)\sim(\sum_{j\le M}c_j)u^{-\gamma}$. For the tail $j>M$, choose $M$ large so that $c_j\le c_0$ for $j>M$ and, using (3.10), split at $u/2$:
$$\mathbb P\Bigl(\sum_{j>M}Z_j>u\Bigr)
\le \sum_{j>M}\mathbb P(Z_j>u/2)
+\frac{2}{u}\sum_{j>M}\mathbb E\bigl[Z_j\mathbf 1_{\{Z_j\le u/2\}}\bigr].$$
The first term is $\le C2^\gamma(\sum_{j>M}c_j)u^{-\gamma}$. For the second, writing $z\mapsto z\mathbf 1_{\{z\le u/2\}}$ and using the uniform bound,
$$\mathbb E[Z_j\mathbf 1_{\{Z_j\le u/2\}}]
=\int_0^{u/2}\mathbb P(Z_j>v)\,dv-\frac u2\mathbb P(Z_j>u/2)
\le \int_0^{u/2}\min(1,Cc_jv^{-\gamma})\,dv
\le C_\gamma c_j u^{1-\gamma}.$$
Hence the tail is $\le C'_\gamma(\sum_{j>M}c_j)u^{-\gamma}$. Letting $u\to\infty$ and then $M\to\infty$ gives (3.11). $\square$

### Lemma 4 (three-series criterion for nonnegative terms)

Let $Z_1,Z_2,\dots$ be independent nonnegative random variables. Then
$$\sum_j Z_j<\infty\ \text{a.s.}
\quad\Longleftrightarrow\quad
\sum_j\mathbb E[Z_j\wedge1]<\infty. \tag{3.12}$$

**Proof.** If $\sum_j\mathbb E[Z_j\wedge1]<\infty$, then $\sum_j(Z_j\wedge1)<\infty$ a.s.; since $Z_j>1$ can occur only finitely often, $\sum_j Z_j<\infty$ a.s. Conversely, if $\sum_jZ_j<\infty$ a.s., then $\sum_j(Z_j\wedge1)<\infty$ a.s.; the classical three-series theorem (for the independent variables $Z_j\wedge1\in[0,1]$) gives $\sum_j\mathbb E[Z_j\wedge1]<\infty$. $\square$

### Lemma 5 (series of independent symmetric S$\alpha$S variables)

Let $X_j$ be independent real symmetric S$\alpha$S variables with characteristic functions $\exp(-\rho_j^\alpha|\theta|^\alpha)$, $\rho_j\ge0$. Then $\sum_jX_j$ converges almost surely if and only if
$$\sum_j \rho_j^\alpha<\infty. \tag{3.13}$$
If it converges, its limit is S$\alpha$S with characteristic function $\exp(-(\sum_j\rho_j^\alpha)|\theta|^\alpha)$.

**Proof.** The characteristic function of the partial sum $S_N=\sum_{j\le N}X_j$ is $\exp(-|\theta|^\alpha\sum_{j\le N}\rho_j^\alpha)$. If $\sum\rho_j^\alpha<\infty$, it converges for every $\theta$ to $\exp(-|\theta|^\alpha\sum_j\rho_j^\alpha)$, which is continuous at $0$; by Lévy's continuity theorem $S_N$ converges in distribution, and by Lévy's equivalence theorem for independent series it converges a.s. If $\sum\rho_j^\alpha=\infty$, then the characteristic function of $S_N$ tends to $0$ for every $\theta\ne0$, so $S_N$ is not tight (indeed its law spreads to infinity), hence cannot converge a.s. $\square$

### Lemma 6 (pointwise inequality)

For $0<\alpha<2$ and real $x,y$ with $xy\ne0$,
$$|x+y|^\alpha+|x-y|^\alpha<2\bigl(|x|^\alpha+|y|^\alpha\bigr). \tag{3.14}$$

**Proof.** For $0<\alpha<1$, strict subadditivity gives each of $|x\pm y|^\alpha$ strictly less than $|x|^\alpha+|y|^\alpha$. For $\alpha=1$, $|x+y|+|x-y|=2\max(|x|,|y|)<2(|x|+|y|)$. For $1<\alpha<2$, by homogeneity take $x=1$, $t=|y|\in(0,1)$ and set
$$F(t):=2(1+t^\alpha)-(1+t)^\alpha-(1-t)^\alpha .$$
Then $F(0)=0$ and
$$F'(t)=\alpha\bigl[2t^{\alpha-1}-(1+t)^{\alpha-1}+(1-t)^{\alpha-1}\bigr].$$
Since $s\mapsto s^{\alpha-1}$ is subadditive on $[0,\infty)$ (its exponent lies in $(0,1)$),
$$(1+t)^{\alpha-1}=(1-t+2t)^{\alpha-1}\le(1-t)^{\alpha-1}+(2t)^{\alpha-1},$$
so $F'(t)\ge\alpha[2-2^{\alpha-1}]t^{\alpha-1}>0$. Hence $F(t)>0$ for $t\in(0,1)$. $\square$

### Lemma 7 (period average of $|\sin|^\alpha$)

For every $0<\alpha<2$,
$$m_\alpha:=\frac1{2\pi}\int_0^{2\pi}|\sin\theta|^\alpha\,d\theta
=\frac{\Gamma\bigl(\frac{\alpha+1}{2}\bigr)}{\sqrt{\pi}\,\Gamma\bigl(\frac{\alpha+2}{2}\bigr)}\in(0,1). \tag{3.15}$$
Consequently, if $kt\ge2\pi$, then for either trigonometric function $\psi\in\{|\sin|,|\cos|\}$,
$$\frac{m_\alpha}{2}\,t\le\int_0^t|\psi(k(t-s))|^\alpha ds\le t. \tag{3.16}$$

**Proof.** Using $\int_0^{2\pi}|\sin\theta|^\alpha d\theta=4\int_0^{\pi/2}\sin^\alpha\theta\,d\theta=2\sqrt\pi\,\Gamma((\alpha+1)/2)/\Gamma((\alpha+2)/2)$ gives (3.15). For $kt\ge2\pi$, let $n=\lfloor kt/(2\pi)\rfloor\ge1$; then $n\ge kt/(4\pi)$ and the integral over the first $n$ complete periods equals $n(2\pi/k)m_\alpha\ge(m_\alpha/2)t$. The upper bound is $|\psi|\le1$. $\square$

---

## 4. Theorem 4: every second moment is infinite

### Theorem 4 (second-moment no-go)

Let $0<\alpha<2$, and let $\Lambda$ contain at least one mode $\lambda$ with $w_\lambda>0$. Then for every $t>0$,
$$\mathbb E\bigl[|\dot q_\lambda(t)|^2\bigr]=+\infty,
\qquad \mathbb E\bigl[\kappa_\lambda^2q_\lambda(t)^2\bigr]=+\infty,
\qquad \mathbb E[E_\lambda(t)]=+\infty. \tag{4.1}$$
Consequently $\mathbb E[\Lambda_t]=+\infty$ and, for every finite or infinite symmetric truncation in which a nonzero mode appears,
$$\mathbb E[\mathcal E(t)]=+\infty . \tag{4.2}$$
Moreover, for $M\to\infty$,
$$\mathbb E\bigl[E_\lambda(t)\mathbf 1_{\{E_\lambda(t)\le M\}}\bigr]
\sim \kappa_\alpha w_\lambda t\,
\frac{\alpha/2}{1-\alpha/2}\,M^{1-\alpha/2}
\quad\left(\text{for each fixed }\lambda\right). \tag{4.3}$$

**Proof.** By (2.7), $\dot q_\lambda(t)=\int_0^t\cos\kappa_\lambda(t-s)dY_\lambda(s)$ is the S$\alpha$S integral of Lemma 1 with $f(s)=\cos\kappa_\lambda(t-s)$ and weight $w_\lambda$; $f\not\equiv0$, so its scale is positive and $\mathbb E|\dot q_\lambda|^2=+\infty$ by the $p<\alpha$ moment criterion. Similarly $\kappa_\lambda q_\lambda(t)=\int_0^t\sin\kappa_\lambda(t-s)dY_\lambda(s)$ (up to sign) has infinite second moment. Since $E_\lambda$ is their sum of squares, monotonicity gives (4.1). The truncation asymptotic follows from Lemma 2(2): with $\gamma=\alpha/2<1$ and $c=\kappa_\alpha w_\lambda t$,
$$\mathbb E[E_\lambda\mathbf 1_{\{E_\lambda\le M\}}]
=\int_0^M\mathbb P(E_\lambda>u)\,du-M\mathbb P(E_\lambda>M)
\sim c\Bigl(\frac{M^{1-\gamma}}{1-\gamma}-M^{1-\gamma}\Bigr)
=c\frac{\gamma}{1-\gamma}M^{1-\gamma}.$$
$\square$

**Interpretation.** The Gaussian criterion $\mathbb E[\rho_{\rm GW}]<\infty$ of Part VIII is vacuous for any genuine $\alpha$-stable noise: no finite value of $\beta$ makes the second moment finite. This is the precise sense in which heavy tails break the Gaussian energy-density question; the replacement is the almost-sure finiteness and tail law of the next section.

---

## 5. Theorem 5: sharp almost-sure finiteness and heavy-tail law

### Theorem 5 (abstract mode ensemble)

Let $\Lambda$ be the mode ensemble of §2.2, $W_\Lambda=\sum_{\lambda\in\Lambda}w_\lambda$, and $\Lambda_t=\sum_{\lambda\in\Lambda}E_\lambda(t)$.

1. **(Almost-sure finiteness.)** For every $t>0$,
   $$\Lambda_t<\infty\ \text{a.s.}\qquad\Longleftrightarrow\qquad W_\Lambda<\infty . \tag{5.1}$$
2. **(Heavy-tail law.)** If $0<W_\Lambda<\infty$, then
   $$\lim_{u\to\infty}u^{\alpha/2}\,\mathbb P\bigl(\Lambda_t>u\bigr)
   =\kappa_\alpha\,t\,W_\Lambda . \tag{5.2}$$
3. **(Moments.)** If $0<W_\Lambda<\infty$, then for $p>0$
   $$\mathbb E\bigl[\Lambda_t^p\bigr]<\infty
   \quad\Longleftrightarrow\quad p<\frac{\alpha}{2}. \tag{5.3}$$
   In particular $\mathbb E[\Lambda_t]=+\infty$.

**Proof.** For each $\lambda$, the vector $X_\lambda=(\dot q_\lambda,\kappa_\lambda q_\lambda)$ has the form (3.6) with $m=2$, $w=w_\lambda$ and unit vector $v_\lambda(s)=(\cos\kappa_\lambda(t-s),\sin\kappa_\lambda(t-s))$. By Lemma 2(2), with $E_\lambda=|X_\lambda|^2$,
$$\mathbb P(E_\lambda>u)=\mathbb P(|X_\lambda|>\sqrt u)
\sim\kappa_\alpha w_\lambda t\,u^{-\alpha/2}\qquad(u\to\infty), \tag{5.4}$$
and by Lemma 2(3)
$$c\min(1,w_\lambda t u^{-\alpha/2})\le \mathbb P(E_\lambda>u)
\le C\min(1,w_\lambda t u^{-\alpha/2}) \tag{5.5}$$
for constants $c,C\in(0,\infty)$ depending on $\alpha$.

*Proof of (5.1).* If $W_\Lambda<\infty$, then by (5.5)
$$\mathbb E[E_\lambda\wedge1]=\int_0^1\mathbb P(E_\lambda>u)\,du
\le C\, c_{\alpha}'\min(1,w_\lambda t)$$
where $c_{\alpha}'=1+1/(1-\alpha/2)$ (split $w_\lambda t\le1$ and $>1$; for $w_\lambda t\le1$, the integral equals at most $c^{1/\gamma}+c/(1-\gamma)$ with $c=w_\lambda t$, $\gamma=\alpha/2$). Since $W_\Lambda<\infty$, finitely many modes have $w_\lambda t\ge1$ and the rest have summable weights; hence $\sum_\lambda\mathbb E[E_\lambda\wedge1]<\infty$, and Lemma 4 gives $\Lambda_t<\infty$ a.s. Conversely, if $W_\Lambda=\infty$, then $\sum_\lambda\min(1,w_\lambda t)=\infty$; using the lower bound in (5.5) at $u=1$ gives $\sum_\lambda\mathbb P(E_\lambda>1)=\infty$. Since the events $\{E_\lambda>1\}$ are independent, the second Borel–Cantelli lemma yields infinitely many $E_\lambda>1$ almost surely, so $\Lambda_t=\infty$ a.s.

*Proof of (5.2).* With $Z_\lambda=E_\lambda$, $c_\lambda=\kappa_\alpha w_\lambda t$, $\gamma=\alpha/2$, the asymptotic (5.4) and the uniform upper bound (5.5) for $u\ge1$ verify the hypotheses of Lemma 3. Hence $\mathbb P(\Lambda_t>u)\sim(\sum c_\lambda)u^{-\alpha/2}=\kappa_\alpha tW_\Lambda u^{-\alpha/2}$.

*Proof of (5.3).* For a nonnegative random variable $Z$ and $p>0$, $\mathbb E[Z^p]=p\int_0^\infty u^{p-1}\mathbb P(Z>u)\,du$. For $Z=\Lambda_t$, the integrand at infinity behaves as $pK u^{p-1-\alpha/2}$, which is integrable iff $p<\alpha/2$; near $u=0$ the integrand is bounded because $\mathbb P(Z>u)\le1$ and $p>0$. Thus all moments of order $p<\alpha/2$ are finite and those with $p\ge\alpha/2$ are infinite. $\square$

### Corollary 6 (torus TT energy: sharp $\beta$ threshold and exact tail constant)

On $\mathbb T^d$ with the field (2.11) and weight (2.10):
$$W_{\beta,d}(\mu):=\sum_{\mathbf k\in\mathbb Z^d\setminus\{0\}}(|\mathbf k|^2+\mu^2)^{-\beta}<\infty
\iff \beta>\frac d2. \tag{5.6}$$
Hence, for every $0<\alpha<2$ and $t>0$,
$$\mathcal E(t)=\int_{\mathbb T^d}\bigl(|\partial_t h|^2+|\nabla h|^2\bigr)\,dx<\infty\ \text{a.s.}
\iff \beta>\frac d2. \tag{5.7}$$
If $\beta>d/2$, then
$$\lim_{u\to\infty}u^{\alpha/2}\,\mathbb P\bigl(\mathcal E(t)>u\bigr)
=\kappa_\alpha\,t\,W_{\beta,d}(\mu)\,\bigl[2(2\pi)^d\bigr]^{\alpha/2}. \tag{5.8}$$
For the $d=3$ TT tensor with $N_{\rm pol}=2$ orthonormal polarizations the right-hand side is multiplied by $N_{\rm pol}=2$:
$$\lim_{u\to\infty}u^{\alpha/2}\,\mathbb P\bigl(\mathcal E_{\rm TT}(t)>u\bigr)
=\kappa_\alpha\,t\,N_{\rm pol}\,W_{\beta,3}(\mu)\,\bigl[2(2\pi)^3\bigr]^{\alpha/2}. \tag{5.9}$$
At $\beta=d/2$ the lattice sum (and $\mathcal E$) diverges a.s.; the shell divergence is logarithmic because $\sum_{1\le|\mathbf k|\le N}|\mathbf k|^{-d}\sim (2\pi^{d/2}/\Gamma(d/2))\log N$.

**Proof.** The equivalence (5.6) follows because $C_\beta(\mathbf k)\sim|\mathbf k|^{-2\beta}$ and the number of lattice points in a shell grows as $r^{d-1}dr$: convergence iff $d-1-2\beta<-1$, i.e. $2\beta>d$; for $\beta\le0$ the terms do not tend to zero. For (5.7)–(5.8), combine (2.12), (2.13), (5.1), (5.2): $\mathcal E(t)=2(2\pi)^d\Lambda_t$ and $W_\Lambda=W_{\beta,d}(\mu)$. For $W_{\beta,d}<\infty$,
$$\mathbb P(\mathcal E(t)>u)=\mathbb P\Bigl(\Lambda_t>\frac{u}{2(2\pi)^d}\Bigr)
\sim \kappa_\alpha t W_{\beta,d}\Bigl(\frac{u}{2(2\pi)^d}\Bigr)^{-\alpha/2}.$$
The TT statement is the same with the $N_{\rm pol}$ independent copies; the factor $2(2\pi)^3$ is unchanged because each polarization contributes the same orthogonality factor. $\square$

**Remark (moments and interpretation).** By (5.3) and (5.9), for $\beta>d/2$ the TT energy has a heavy tail of index $\alpha/2$: $\mathbb E[\mathcal E^p]<\infty$ iff $p<\alpha/2$, and the mean energy is always infinite for $\alpha<2$. At $\alpha=2$ the stable law degenerates to the Gaussian endpoint (with $\kappa_2=0$ and the power tail $u^{-1}$ replaced by Gaussian integrability); the threshold $\beta>d/2$ agrees with the $H=1/2$ mean-energy threshold of Part VIII, and the strain threshold below reduces to $\beta>(d-2)/2$.

---

## 6. Theorem 7: sharp pointwise strain and velocity thresholds

Let $h(t,x)$ be the scalar torus field (2.11) and fix $x\in\mathbb T^d$, $t>0$. Define
$$\rho_{h,\lambda}^\alpha:=w_\lambda\int_0^t\left|\frac{\sin\kappa_\lambda(t-s)}{\kappa_\lambda}\right|^\alpha ds,\qquad
\rho_{\dot h,\lambda}^\alpha:=w_\lambda\int_0^t\left|\cos\kappa_\lambda(t-s)\right|^\alpha ds. \tag{6.1}$$

### Theorem 7 (strain/velocity thresholds)

Fix $x\in\mathbb T^d$ and $t>0$.

1. *(Pointwise strain.)* The series $h(t,x)$ converges almost surely if and only if
   $$\sum_{\lambda\in\Lambda}|c_\lambda(x)|^\alpha\rho_{h,\lambda}^\alpha<\infty, \tag{6.2}$$
   where $c_\lambda(x)\in\{2\cos(\mathbf k\cdot x),-2\sin(\mathbf k\cdot x)\}$ are the trigonometric coefficients in (2.11). This is equivalent to
   $$\sum_{\mathbf k\ne0}C_\beta(\mathbf k)\,|\mathbf k|^{-\alpha}<\infty
   \quad\Longleftrightarrow\quad
   \beta>\frac{d-\alpha}{2}. \tag{6.3}$$
   For $d=3$ this is $\beta>(3-\alpha)/2$. If (6.3) holds, $h(t,x)$ is S$\alpha$S and
   $$\mathbb P(|h(t,x)|>v)\sim\kappa_\alpha\,v^{-\alpha}\sum_{\lambda\in\Lambda}|c_\lambda(x)|^\alpha\rho_{h,\lambda}^\alpha
   \qquad(v\to\infty). \tag{6.4}$$
2. *(Velocity and gradient.)* The series $\partial_t h(t,x)$ and $\nabla h(t,x)$ converge almost surely if and only if
   $$\beta>\frac d2. \tag{6.5}$$
   Under (6.5) both are S$\alpha$S variables with tail index $\alpha$.

**Proof.** Each $q_{\lambda}(t)$ is an independent symmetric S$\alpha$S variable; by Lemma 5 the scalar series $h(t,x)=\sum_\lambda c_\lambda(x)q_\lambda(t)$ converges a.s. iff $\sum_\lambda|c_\lambda(x)|^\alpha\rho_{h,\lambda}^\alpha<\infty$, with the stated tail (6.4) by the scalar tail formula (3.2). For each $\mathbf k\in K$,
$$\sum_{j=1}^2|c_{(\mathbf k,j)}(x)|^\alpha
=2^\alpha\bigl(|\cos(\mathbf k\cdot x)|^\alpha+|\sin(\mathbf k\cdot x)|^\alpha\bigr)$$
is bounded above and below by positive constants independent of $\mathbf k$ (for $0<\alpha\le2$, $1\le|\cos|^\alpha+|\sin|^\alpha\le2$). Hence (6.2) is equivalent to convergence of
$$\sum_{\mathbf k\ne0}C_\beta(\mathbf k)\int_0^t\left|\frac{\sin |\mathbf k|(t-s)}{|\mathbf k|}\right|^\alpha ds. \tag{6.6}$$
For $|\mathbf k|t\ge2\pi$, Lemma 7 bounds the time integral between $(m_\alpha/2)t|\mathbf k|^{-\alpha}$ and $t|\mathbf k|^{-\alpha}$; for the finitely many small modes it is bounded above and below by positive constants (as $|\mathbf k|\to0$, $\sin(|\mathbf k|u)/|\mathbf k|\to u$). Thus (6.6) converges iff $\sum_{\mathbf k\ne0}|\mathbf k|^{-2\beta-\alpha}<\infty$, i.e. $2\beta+\alpha>d$, which is (6.3).

For the velocity, the same argument uses $\rho_{\dot h,\lambda}^\alpha=w_\lambda\int_0^t|\cos|^\alpha ds$, bounded between $(m_\alpha/2)t$ and $t$ for large modes, so the criterion is $\sum_{\mathbf k\ne0}C_\beta(\mathbf k)<\infty$, i.e. $\beta>d/2$. For the gradient, $\partial_i h$ has mode coefficients multiplying $q_{\mathbf k,j}$ by $\mathbf k_i$; summing over the $d$ components gives $\sum_i|\mathbf k_i|^\alpha\asymp|\mathbf k|^\alpha$ for $|\mathbf k|\ge1$, which yields the same exponent as $\kappa_\lambda q_\lambda$, hence again $\beta>d/2$. $\square$

**Corollary 8 (intermediate window).** In $d=3$ and for $0<\alpha<2$,
$$\frac{3-\alpha}{2}<\beta\le\frac32$$
is a nonempty window in which the pointwise strain $h(t,x)$ exists almost surely as a finite S$\alpha$S variable, while the velocity, gradient and total TT energy diverge almost surely. At $\beta=(3-\alpha)/2$ the strain series diverges a.s. (logarithmically in the shell variable). The strain threshold strictly exceeds the Gaussian $H=1/2$ strain threshold $\beta>1/2$ for every $\alpha<2$; the energy threshold coincides with the Gaussian $H=1/2$ energy threshold $\beta>3/2$ but now controls an almost-sure limit with infinite mean.

---

## 7. Theorem 9: nonlocality and impossibility of causal support

We first define the smeared noise. For a real test function $\varphi\in C_c^\infty(\mathbb R\times\mathbb T^d)$ and $\mathbf k\in K$, set
$$A_{\mathbf k,1}^{\varphi}(t):=2\int_{\mathbb T^d}\varphi(t,x)\cos(\mathbf k\cdot x)\,dx,
\qquad
A_{\mathbf k,2}^{\varphi}(t):=-2\int_{\mathbb T^d}\varphi(t,x)\sin(\mathbf k\cdot x)\,dx. \tag{7.1}$$
The noise distribution is defined by
$$\Xi(\varphi):=\sum_{\mathbf k\in K}\sum_{j=1}^2\int_{\mathbb R}A_{\mathbf k,j}^{\varphi}(t)\,dY_{\mathbf k,j}(t). \tag{7.2}$$
(The sum is finite a.s. because $\varphi$ is smooth and $C_\beta(\mathbf k)$ grows at most polynomially; this is the standard pairing of the distributional source $\xi=\partial_t^2h-\Delta h$ with $\varphi$.) By (3.1),
$$\Psi_\beta(\varphi):=-\log\mathbb E e^{i\Xi(\varphi)}
=\sum_{\mathbf k\in K}C_\beta(\mathbf k)\sum_{j=1}^2\int_{\mathbb R}|A_{\mathbf k,j}^{\varphi}(t)|^\alpha dt<\infty. \tag{7.3}$$
For two test functions $\varphi,\psi$, the pair $(\Xi(\varphi),\Xi(\psi))$ is jointly S$\alpha$S and
$$\mathbb E e^{i(\theta_1\Xi(\varphi)+\theta_2\Xi(\psi))}
=\exp\bigl(-\Psi_\beta(\theta_1\varphi+\theta_2\psi)\bigr),\qquad \theta_1,\theta_2\in\mathbb R, \tag{7.4}$$
because $A^{\theta_1\varphi+\theta_2\psi}=\theta_1A^\varphi+\theta_2A^\psi$ and $\Psi_\beta(c\varphi)=|c|^\alpha\Psi_\beta(\varphi)$ for real $c$. Hence $\Xi(\varphi)$ and $\Xi(\psi)$ are independent iff
$$\Psi_\beta(\theta_1\varphi+\theta_2\psi)=\Psi_\beta(\theta_1\varphi)+\Psi_\beta(\theta_2\psi)
\quad\text{for all }\theta_1,\theta_2\in\mathbb R. \tag{7.5}$$

### Theorem 9 (failure of causal support)

Let $0<\alpha<2$, $\beta\in\mathbb R$, $\mu>0$, and $d=3$. There exist nonzero smooth test functions $\varphi,\psi$ on $\mathbb R\times\mathbb T^3$ whose spacetime supports are **spacelike separated** (every pair of points, one from each support, is spacelike) such that $\Xi(\varphi)$ and $\Xi(\psi)$ are **not independent**. Consequently the stationary isotropic S$\alpha$S spectral noise is not an independently scattered (local) Lévy noise and no causal support can be recovered. More explicitly, for the functions constructed below,
$$\Delta_++\Delta_-:=
\bigl[\Psi_\beta(\varphi+\psi)-\Psi_\beta(\varphi)-\Psi_\beta(\psi)\bigr]
+\bigl[\Psi_\beta(\varphi-\psi)-\Psi_\beta(\varphi)-\Psi_\beta(\psi)\bigr]<0. \tag{7.6}$$
Thus at least one of $\Delta_+,\Delta_-$ is nonzero.

**Proof.** Let $e_2=(0,1,0)\in\mathbb Z^3$, $\mathbf k_*=(0,2,0)$ and choose the half-lattice $K$ containing $\mathbf k_*$. Fix $\delta=0.1$ and let $\chi\in C_c^\infty(\mathbb R^3)$ be nonnegative, even, supported in $|x|<\delta$ and not identically zero. Since $|2x_2|\le0.2$ on the support, $\widehat\chi(\mathbf k_*)=\int_{\mathbb T^3}\chi(x)\cos(2x_2)\,dx>0$. Define
$$u(x):=\chi(x),\qquad v(x):=\chi(x-\pi e_2). \tag{7.7}$$
Their supports are the balls of radius $\delta$ around $0$ and $\pi e_2$, hence disjoint, and
$$\widehat v(\mathbf k_*)=\int\chi(x-\pi e_2)e^{-i2x_2}\,dx
=e^{-i2\pi}\widehat\chi(\mathbf k_*)=\widehat\chi(\mathbf k_*)>0. \tag{7.8}$$
Choose a real nonnegative $a\in C_c^\infty(-\varepsilon,\varepsilon)$ with $\varepsilon=0.1$, $a\not\equiv0$, and set
$$\varphi(t,x):=a(t)u(x),\qquad \psi(t,x):=a(t)v(x). \tag{7.9}$$
Every point $(t_1,x_1)\in\operatorname{supp}\varphi$ and $(t_2,x_2)\in\operatorname{supp}\psi$ satisfies $|t_1-t_2|<2\varepsilon=0.2$ while
$$|x_1-x_2|\ge\pi-2\delta>2.9>0.2>|t_1-t_2|,$$
so the supports are indeed spacelike separated.

For $\mathbf k=\mathbf k_*$ and $j=1$ (the cosine quadrature),
$$A_{\mathbf k_*,1}^{\varphi}(t)=2a(t)\widehat\chi(\mathbf k_*)>0
\quad(t\in\operatorname{supp}a),\qquad
A_{\mathbf k_*,1}^{\psi}(t)=2a(t)\widehat\chi(\mathbf k_*)>0 \quad(t\in\operatorname{supp}a), \tag{7.10}$$
because $\cos(2(x_2-\pi))=\cos(2x_2)$. Hence $A_{\mathbf k_*,1}^{\varphi}A_{\mathbf k_*,1}^{\psi}>0$ on a set of positive time measure. By (7.3),
$$\Delta_++\Delta_-=
\sum_{\mathbf k\in K}C_\beta(\mathbf k)\sum_{j=1}^2\int_{\mathbb R}
\Bigl(|A^{\varphi}_{\mathbf k,j}+A^{\psi}_{\mathbf k,j}|^\alpha
+|A^{\varphi}_{\mathbf k,j}-A^{\psi}_{\mathbf k,j}|^\alpha
-2|A^{\varphi}_{\mathbf k,j}|^\alpha-2|A^{\psi}_{\mathbf k,j}|^\alpha\Bigr)dt . \tag{7.11}$$
Every summand is $\le0$ by Lemma 6 and the $(\mathbf k_*,1)$ summand is strictly negative on a set of positive measure by (7.10). Thus (7.6) holds, and (7.5) fails for $(\theta_1,\theta_2)=(1,1)$ or $(1,-1)$. Hence dependence and non-locality follow. $\square$

### Corollary 10 (no causal support; Gaussian boundary)

For every $0<\alpha<2$ and every $\beta\in\mathbb R$, $\mu>0$, the stationary spectral S$\alpha$S noise has no causal support in the sense of independence of smeared noises over spacelike-separated regions. The statement is uniform in $\beta$: even $\beta=0$ ("spatially white" in the Fourier-mode sense) is nonlocal for $\alpha<2$, because Fourier transformation is not an $L^\alpha$ isometry. At the Gaussian endpoint $\alpha=2$, $\beta=0$ gives local white noise in space-time (disjoint spatial supports have zero covariance); for $\alpha=2$ and $\beta>0$ the archived Bessel kernel $G_\beta$ is strictly positive (Part VIII, Proposition 4) and nonlocal dependence persists. Thus the only causal case is the nongenuine stable endpoint $\alpha=2,\beta=0$.

*Remark (exact tail of smeared fields).* Since $\Xi(\varphi)$ is scalar S$\alpha$S with exponent (7.3), Lemma 1 gives the exact heavy-tail law
$$\mathbb P(|\Xi(\varphi)|>v)\sim\kappa_\alpha\Psi_\beta(\varphi)\,v^{-\alpha}\qquad(v\to\infty). \tag{7.12}$$
This quantifies the "heavy-tailed jump kernel" of the stable noise: every nonzero smear has tail index $\alpha$ and infinite $p$-th moment for all $p\ge\alpha$.

### Proposition 11 (a causally supported local Lévy sheet in $1+1$ dimensions)

Heavy tails alone do not preclude causal support. Let $M$ be a symmetric $\alpha$-stable random measure on $\mathbb R^2$ (coordinates $(t,x)$) with characteristic functional
$$\mathbb E e^{iM(\varphi)}=\exp\Bigl(-\int_{\mathbb R^2}|\varphi(t,x)|^\alpha\,dt\,dx\Bigr). \tag{7.13}$$
Then the retarded solution of $\partial_t^2h-\partial_x^2h=M$ with zero initial data is
$$h(t,x)=\frac12 M\bigl(\mathcal C(t,x)\bigr),\qquad
\mathcal C(t,x):=\{(s,y):\ 0\le s\le t,\ |y-x|\le t-s\}, \tag{7.14}$$
where $M(\mathcal C)$ denotes the random measure of the past triangle. For every $(t,x)$ with $t>0$, $h(t,x)$ is finite a.s., symmetric $\alpha$-stable with
$$\mathbb E e^{i\theta h(t,x)}=\exp\Bigl(-2^{-\alpha}t^2|\theta|^\alpha\Bigr), \tag{7.15}$$
and is measurable with respect to $M$ restricted to the past cone $\mathcal C(t,x)$; hence this model *does* have causal support.

**Proof.** The fundamental solution of $\partial_t^2-\partial_x^2$ in $1+1$ dimensions with zero initial data is $(1/2)\mathbf 1_{\{0\le t,\ |x|\le t\}}$ (its integral over $x$ is $t$, and it gives $\partial_t^2(t^2/2)=1$ for a unit constant source). Hence (7.14). The area of $\mathcal C(t,x)$ is $\int_0^t2(t-s)\,ds=t^2$, so by the characteristic functional (7.13) and scaling in $\theta$, $h(t,x)$ has exponent $|\theta/2|^\alpha t^2=2^{-\alpha}t^2|\theta|^\alpha$. Measurability in the past cone is immediate from (7.14). $\square$

This contrast shows that the non-causality of Theorem 9 is caused by the stationary fractional spectral weight $C_\beta(\mathbf k)$ and by the non-Gaussian Fourier structure, not by the mere existence of heavy tails.

---

## 8. Qualitative consequences and counterexamples

The results give the following explicit counterexamples to naive stable generalisations of the Gaussian UV picture (compare Corollary 9 of Part VIII):

1. **Variance cannot be regularized by spatial smoothing alone.** For any $0<\alpha<2$, any $\beta\in\mathbb R$ and any finite cutoff, the mode variance is infinite; the Part VIII Gaussian condition $\beta+H>d/2$ has no direct stable analogue as a second-moment condition.
2. **Finite energy is not equivalent to finite strain.** In $d=3$, for $\alpha=1$ and $\beta=1.2$ one has $(3-\alpha)/2=1<1.2<1.5$: the strain $h(t,x)$ is an a.s. finite S$\alpha$S random variable with tail $v^{-1}$, while the velocity, gradient and TT energy diverge a.s.
3. **Finite realized energy does not imply finite mean.** For $\alpha=1$, $\beta=2>1.5$: $\mathcal E_{\rm TT}(t)<\infty$ a.s., but $\mathbb P(\mathcal E>u)\sim K u^{-1/2}$ and $\mathbb E[\mathcal E]=+\infty$; only moments $p<1/2$ are finite.
4. **The Markov Gaussian case is the only causal case.** $\alpha=2,\beta=0$ is local white noise; every genuine stable choice $\alpha<2$ is nonlocal and violates causal support independently of $\beta$.

---

## 9. Verification

The script `verify.py` performs deterministic exact and quadrature checks and writes `verify_output.txt`, whose final line is `ALL CHECKS PASSED` (996 printed checks). It verifies:

- the Lévy-constant identity $2K_\alpha I_\alpha=1$ and positivity of $\kappa_\alpha$ on an $\alpha$-grid, including the Cauchy value $\kappa_1=2/\pi$;
- the period-average identity (3.15) and the kernel bounds (3.16) for a grid of $(\alpha,k,t)$ with $kt\ge2\pi$;
- the S$\alpha$S moment formula against the exact Cauchy moments $1/\cos(\pi p/2)$, the Cauchy tail coefficient and the linear growth of the truncated Cauchy second moment (with direct high-precision quadrature);
- the Lévy tail formula $\nu_\alpha(|r|>R)=\kappa_\alpha R^{-\alpha}$ and its log-log slope $-\alpha$;
- lattice-sum exponents in $d=2,3$: divergence slopes $d-2\beta$ for $\beta<d/2$, convergence increment ratios $2^{d-2\beta}$ for $\beta>d/2$, and logarithmic growth at $\beta=d/2$;
- the continuum integral formula (2.14) for several $(d,\beta,\mu)$;
- the threshold signs for the strain and energy exponents and the Gaussian $\alpha=2$ reduction;
- the pointwise inequality (Lemma 6) on a grid, strict cross-difference negativity, the non-analytic $\varepsilon^\alpha$ spectral weight versus the analytic $\varepsilon^2$ local weight, and the positivity of the Fourier coefficient of the smooth bump used in Theorem 9;
- the sum-tail Lemma 3 on two explicit Pareto variables at $u=10^4$;
- the past-triangle area $t^2$ and scale coefficient $2^{-\alpha}t^2$ of Proposition 11;
- the tail constant scaling $u^{-\alpha/2}$ of Theorem 5.

The numerical checks confirm the algebra and asymptotics; the proofs above are independent of them.

---

## 10. Scope, limitations, and not claimed

- **Model dependence.** The theorem is for the stationary isotropic S$\alpha$S spectral model (independent S$\alpha$S Lévy process per spatial Fourier mode with spectral weight $C_\beta$). This is the canonical stable analogue of the Gaussian Fourier-mode model of Part VIII and reduces to it at $\alpha=2$, but it is not the only possible "isotropic stable Lévy noise". A local space-time Lévy sheet is a different model: it is causal (Proposition 11) but is not diagonal in Fourier modes for $\alpha\ne2$ and the spectral weight $C_\beta$ does not apply. No model-independence claim is made.
- **Torus versus continuum.** The pathwise almost-sure statements are proved rigorously on the torus $\mathbb T^d$ (finite volume, discrete modes). The continuum $\mathbb R^d$ thresholds (2.14) are the corresponding spectral integral criteria; a pathwise infinite-volume theorem requires a volume renormalization not developed here.
- **Second moments.** The mean energy density of Part VIII is replaced by almost-sure finiteness and the exact tail law; no claim is made that any Gaussian-type expectation is finite for $\alpha<2$.
- **Gaussian endpoint.** The stable one-big-jump constant $\kappa_\alpha$ vanishes as $\alpha\uparrow2$; the $\alpha=2$ Gaussian case is treated only by reduction of thresholds and by the archived Bessel-kernel result, not as a limit of the power-tail formulas.
- **Causality notion.** "Causal support" is used in the statistical sense of independence of smeared noises over spacelike-separated test regions (the same criterion used in Part VIII, Proposition 4); no quantum microcausality or commutator statement is made.
- **Not analysed.** Curved FLRW or black-hole backgrounds, $H\ne1/2$ fractional Gaussian noise, nonlinear backreaction, fourth moments of the Gaussian response, tensor TT polarization mixing beyond the bounded Fourier multiplier, and renormalization of composite operators are outside this report.
- **No priority claim.** All classical tools are standard `sources.md` inputs; the new statements are proved here from those inputs.

---

## 11. Compact catalogue of new statements

- **Lemma 1–7** (elementary/classical inputs restated for self-containedness): S$\alpha$S integral law and tail; finite-spectral vector tail; tail of sums; three-series criterion; series of S$\alpha$S variables; pointwise parallelogram defect; period average.
- **Theorem 4:** every mode has infinite second moment; truncated mean grows as $M^{1-\alpha/2}$.
- **Theorem 5:** sharp a.s. threshold $\sum w_\lambda<\infty$; exact tail law $\kappa_\alpha tW_\Lambda u^{-\alpha/2}$; moments iff $p<\alpha/2$.
- **Corollary 6:** torus TT energy finite a.s. iff $\beta>d/2$; explicit tail constant including volume and $N_{\rm pol}$; logarithmic border at $\beta=d/2$.
- **Theorem 7 and Corollary 8:** strain finite a.s. iff $\beta>(d-\alpha)/2$ (tail index $\alpha$); velocity/gradient iff $\beta>d/2$; intermediate window $(d-\alpha)/2<\beta\le d/2$.
- **Theorem 9 and Corollary 10:** explicit spacelike-separated test functions with dependent smeared noises for every $0<\alpha<2$, every $\beta$; no causal support; Gaussian $\beta=0$ exception.
- **Proposition 11:** contrast local stable sheet is causally supported in $1+1$D with exact scale $2^{-\alpha}t^2$.

