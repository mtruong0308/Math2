# The \(H\ge 1\) frontier of the fractional Gaussian-noise gravitational-wave model: sharp positivity obstruction, degenerate \(H=1\) endpoint, and discontinuous energy thresholds

**Member:** `m8` (swarm `smy57rzgn`, direction `d2`).
**Status:** one self-contained theorem package settling the \(H\ge 1\) frontier of the fractional Gaussian-noise (fGn) model of Part VIII of `results/fractional_general_relativity_findings.tex`, left outside the archived ranges \(H\in[1/2,1)\) (`iii/m7`) and \(H\in(0,1/2)\) (`iv/m8`). No literature-priority claim is made.

---

## 0. Results in brief

Let \(\sigma>0\). We consider the three standard representations of the stationary fGn temporal law (the continuous covariance and the spectral density are those of Part VIII; \(R_H\) is the exact covariance of unit increments of the archived fBm \(B_H\)):

\[
R_H(n)=\frac{\sigma^2}{2}\bigl(|n+1|^{2H}-2|n|^{2H}+|n-1|^{2H}\bigr),\qquad n\in\mathbb Z,
\tag{0.1}
\]

\[
C_H(\tau)=\sigma^2H(2H-1)|\tau|^{2H-2},\qquad \tau\ne0,
\tag{0.2}
\]

\[
S_H(\omega)=\sigma^2\Gamma(1+2H)\sin(\pi H)\,|\omega|^{1-2H},\qquad \omega\ne0.
\tag{0.3}
\]

We prove:

1. **Sharp \(H\)-frontier (Theorem 1).** For every \(H>1\), none of (0.1), (0.2), (0.3) is a positive-definite covariance law of a stationary process: the discrete sequence fails an explicit \(2\times2\) positivity condition with the negative direction \(e_0-e_1\), the continuous function violates \(|C(\tau)|\le C(0)\) because it grows unboundedly at infinity, and the spectral candidate is either pointwise negative, non-locally-integrable at zero, or identically zero. At \(H=1\) all three representations degenerate consistently to a **random constant**: \(R_1(n)\equiv\sigma^2\), \(C_1(\tau)\equiv\sigma^2\), and the measures \(S_H(\omega)\,d\omega/(2\pi)\) converge vaguely as \(H\uparrow1\) to \(\sigma^2\delta_0\). Thus, among the canonical continuations to \(H\ge1\), the only admissible value is the degenerate boundary \(H=1\); together with the archived range this gives the admissible interval \(H\in(0,1]\).

2. **The \(H=1\) fractional TT gravitational-wave model (Theorem 2).** At \(H=1\) the noise is temporally constant: \(\xi_{\mathbf k}(t)=Z_{\mathbf k}\) with \(\mathbb E[Z_{\mathbf k}\overline{Z_{\mathbf q}}]=(2\pi)^d\delta(\mathbf k-\mathbf q)\sigma^2C_\beta(k)\). The retarded TT oscillator then has the exact response \(h_{\mathbf k}(t)=(1-\cos kt)k^{-2}Z_{\mathbf k}\), \(\dot h_{\mathbf k}(t)=\sin(kt)k^{-1}Z_{\mathbf k}\), and exact mode covariances (3.4)--(3.6). For every \(d\ge1\), \(A>0\), \(\mu>0\), \(\sigma>0\), \(\beta\in\mathbb R\), and \(t>0\):
   \[
   \mathcal V_h(t)<\infty\iff \beta>\frac{d-4}{2},\qquad
   \rho_{\rm GW}(t)<\infty\iff \beta>\frac{d-2}{2}.
   \tag{0.4}
   \]
   Explicit borderline logarithmic coefficients and below-threshold power laws are given.

3. **Discontinuity of the UV phase boundary at \(H=1\) (Corollary 2).** For every \(H\in(0,1)\) the archived thresholds are \(\beta+H>(d-1)/2\) (strain) and \(\beta+H>(d+1)/2\) (energy), whose limits as \(H\uparrow1\) are \(\beta>(d-3)/2\) and \(\beta>(d-1)/2\). At \(H=1\) the actual thresholds (0.4) are weaker by \(1/2\). In particular, in \(d=3\), every \(\beta\in(-1/2,0]\) gives finite strain variance at \(H=1\) but infinite strain variance for **every** \(H\in(0,1)\), and every \(\beta\in(1/2,1]\) gives finite mean energy density at \(H=1\) but infinite mean energy density for every \(H\in(0,1)\).

4. **Late-time saturation (Corollary 3).** For \(d\ge3\) and \(\beta>(d-2)/2\), the \(H=1\) mean energy density converges as \(t\to\infty\) to an explicit positive constant (4.1)--(4.2). For example, in \(d=3\), \(\beta=1\), \(\mu=1\): \(\rho_{\rm GW}(t)=\frac{N_{\rm pol}\sigma^2A^2}{64\pi^2G}(1-e^{-t})\).

All results concern the mean TT energy density and the strain variance (second moments). Fourth moments, fluctuations, renormalization at \(H=1\), curved backgrounds and nonlinear backreaction are outside scope (Section 4).

---

## 1. Archived setting and notation

We keep all conventions of Part VIII of `results/fractional_general_relativity_findings.tex` and of the archived reports `iii/m7` and `iv/m8`.

### 1.1 Archived fGn model

For \(H\in(0,1)\), fractional Brownian motion \(B_H\) has covariance \(\frac{\sigma^2}{2}(|t|^{2H}+|s|^{2H}-|t-s|^{2H})\). Its unit increments have the discrete covariance
\[
\operatorname{Cov}\bigl(B_H(n+1)-B_H(n),\,B_H(1)-B_H(0)\bigr)
=\frac{\sigma^2}{2}\bigl(|n+1|^{2H}-2|n|^{2H}+|n-1|^{2H}\bigr)=R_H(n),
\tag{1.0}
\]
which is the positive-definite fGn increment covariance for \(0<H<1\). The fGn \(\xi_H=\dot B_H\) has covariance (0.2) for \(H\in(1/2,1)\), white-noise covariance \(C_{1/2}(\tau)=\sigma^2\delta(\tau)\), and spectral density (0.3) for all \(H\in(0,1)\). The spatial spectral weight is

\[
C_\beta(k)=A^2(k^2+\mu^2)^{-\beta},\qquad A>0,\quad \mu>0,\quad \beta\in\mathbb R,\quad k=|\mathbf k|.
\tag{1.1}
\]

For each spatial Fourier mode \(\mathbf k\) and polarization \(\lambda=1,\dots,N_{\rm pol}\), the centered circular complex Gaussian source satisfies

\[
\mathbb E\!\left[\xi_{\mathbf k\lambda}(t)\overline{\xi_{\mathbf q\mu}(s)}\right]
=(2\pi)^d\delta(\mathbf k-\mathbf q)\,C_\beta(k)\,C_H^{\rm time}(t-s)\,\delta_{\lambda\mu}.
\tag{1.2}
\]

Each real scalar polarization amplitude obeys the forced TT oscillator

\[
\ddot h_{\mathbf k}+k^2h_{\mathbf k}=\xi_{\mathbf k},\qquad h_{\mathbf k}(0)=\dot h_{\mathbf k}(0)=0,
\tag{1.3}
\]

with retarded solution

\[
h_{\mathbf k}(t)=\int_0^t\frac{\sin k(t-s)}{k}\xi_{\mathbf k}(s)\,ds,\qquad
\dot h_{\mathbf k}(t)=\int_0^t\cos k(t-s)\xi_{\mathbf k}(s)\,ds.
\tag{1.4}
\]

The equal-time mode covariances are \(P_h(k,t)=\mathbb E|h_{\mathbf k}(t)|^2\), \(P_{\dot h}(k,t)=\mathbb E|\dot h_{\mathbf k}(t)|^2\), the strain variance is

\[
\mathcal V_h(t):=\int_{\mathbb R^d}\frac{d^dk}{(2\pi)^d}\,P_h(k,t),
\tag{1.5}
\]

and the mean TT energy density is

\[
\rho_{\rm GW}(t)=\frac{N_{\rm pol}}{32\pi G}\int_{\mathbb R^d}\frac{d^dk}{(2\pi)^d}
\left[P_{\dot h}(k,t)+k^2P_h(k,t)\right].
\tag{1.6}
\]

We write

\[
c_d:=\frac{|\mathbb S^{d-1}|}{(2\pi)^d}=\frac{2}{\Gamma(d/2)(4\pi)^{d/2}}.
\tag{1.7}
\]

### 1.2 Archived thresholds (input, not re-proved)

For every \(H\in(0,1)\) and every \(d\ge1\), the archived results (`iii/m7`, Theorem 1 for \(H\in[1/2,1)\), and `iv/m8`, Theorem 2 and Corollary 2.3 for \(H\in(0,1/2)\)) give, for every \(t>0\),

\[
\mathcal V_h^H(t)<\infty\iff \beta+H>\frac{d-1}{2},
\qquad
\rho_{\rm GW}^H(t)<\infty\iff \beta+H>\frac{d+1}{2}.
\tag{1.8}
\]

Part VIII, Theorem 1(3) gives the fBm boundary as \(H\uparrow1\): \(B_H(t)\to tZ\) in law with \(Z\sim N(0,\sigma^2)\). What is not treated there is the fGn process at \(H=1\) in the TT model, the sharp thresholds (0.4), and any \(H>1\). Those are the object of this report.

---

## 2. The sharp \(H\ge1\) frontier for the fGn covariance

### Theorem 1 (positivity obstruction for \(H>1\); degenerate endpoint at \(H=1\))

Let \(\sigma>0\). Define \(R_H\), \(C_H\), \(S_H\) by (0.1)--(0.3).

1. **(Discrete sequence.)** For \(H>1\),
   \[
   R_H(0)=\sigma^2,\qquad R_H(1)=\sigma^2\bigl(2^{2H-1}-1\bigr)>\sigma^2,
   \tag{2.1}
   \]
   and the \(2\times2\) Toeplitz matrix \(\begin{pmatrix}R_H(0)&R_H(1)\\R_H(1)&R_H(0)\end{pmatrix}\) is not positive semidefinite. Explicitly, with \(v=(1,-1)\),
   \[
   v^{\mathsf T}\begin{pmatrix}R_H(0)&R_H(1)\\R_H(1)&R_H(0)\end{pmatrix}v
   =2\bigl(R_H(0)-R_H(1)\bigr)
   =2\sigma^2\bigl(2-2^{2H-1}\bigr)<0.
   \tag{2.2}
   \]
   Hence there is no centred stationary second-order process \((X_n)_{n\in\mathbb Z}\) with \(\mathbb E[X_{n+m}X_n]=R_H(m)\) for all \(n,m\). At \(H=1\),
   \[
   R_1(n)=\sigma^2\qquad\text{for every }n\in\mathbb Z,
   \tag{2.3}
   \]
   whose law is positive semidefinite of rank one: the unique centred Gaussian process is \(X_n\equiv Z\), \(Z\sim N(0,\sigma^2)\). For \(0<H<1\), \(R_H\) is positive definite because it is the increment covariance (1.0) of the archived fBm.

2. **(Continuous covariance.)** For \(H>1\) there is no centred stationary process \((X_t)_{t\in\mathbb R}\) with finite variance at each \(t\) and covariance \(\mathbb E[X_{t+\tau}X_t]=C_H(\tau)\) for all \(\tau\ne0\). Indeed, any such process satisfies \(|\mathbb E[X_{t+\tau}X_t]|\le(\mathbb E|X_t|^2)^{1/2}(\mathbb E|X_{t+\tau}|^2)^{1/2}=\mathbb E|X_0|^2<\infty\) for every \(\tau\), whereas
   \[
   C_H(\tau)=\sigma^2H(2H-1)|\tau|^{2H-2}\longrightarrow+\infty
   \qquad(|\tau|\to\infty)
   \tag{2.4}
   \]
   because \(H>1\) implies \(H(2H-1)>0\) and \(2H-2>0\). If in addition \(t\mapsto X_t\) is mean-square continuous, then \(C_H(0)=\lim_{\tau\to0}C_H(\tau)=0\), so \(X_0=0\) a.s. and stationarity gives \(X_t=0\) a.s. for all \(t\), contradicting \(C_H(1)=\sigma^2H(2H-1)>0\). At \(H=1\),
   \[
   C_1(\tau)=\sigma^2\qquad(\tau\in\mathbb R),
   \tag{2.5}
   \]
   with \(C_1(0):=\sigma^2\); this is realised by the random constant \(X_t\equiv Z\), \(Z\sim N(0,\sigma^2)\).

3. **(Spectral density and the \(H\uparrow1\) measure limit.)** For \(H>1\), \(C_H\) is continuous on \(\mathbb R\setminus\{0\}\), locally integrable and of polynomial growth at infinity, hence a tempered distribution; its distributional Fourier transform is, by analytic continuation in \(H\) of the homogeneous-distribution identity used in Part VIII, the distribution (0.3). We show that this distribution is not a positive Radon measure:
   - For \(H>1\), \(S_H(\omega)\) is not the density of a nonzero positive Radon measure on \(\mathbb R\):
     - if \(\sin(\pi H)<0\) (i.e. \(H\in(2k+1,2k+2)\), \(k\ge0\)), then \(S_H(\omega)<0\) for every \(\omega\ne0\);
     - if \(\sin(\pi H)>0\) (i.e. \(H\in(2k+2,2k+3)\), \(k\ge0\)), then for every \(\delta\in(0,1)\),
       \[
       \int_{\delta<|\omega|<1}|\omega|^{1-2H}\,d\omega
       =\frac{\delta^{2-2H}-1}{H-1}\longrightarrow+\infty\quad(\delta\downarrow0),
       \tag{2.6}
       \]
       since \(2-2H<0\); thus \(S_H\) is not locally integrable at \(0\);
     - if \(H\ge2\) is an integer, then \(\sin(\pi H)=0\) and \(S_H\equiv0\) almost everywhere on \(\mathbb R\). Any positive measure with density \(S_H\) is then the zero measure, whose inverse Fourier transform is zero, whereas \(C_H(\tau)=\sigma^2H(2H-1)|\tau|^{2H-2}\) is not identically zero for \(H\ge2\).
   - At the boundary, set \(d\mu_H(\omega):=\frac{1}{2\pi}S_H(\omega)\,d\omega\). For every \(\varphi\in C_c^\infty(\mathbb R)\),
     \[
     \lim_{H\uparrow1^-}\int_{\mathbb R}\varphi(\omega)\,d\mu_H(\omega)
     =\sigma^2\varphi(0),
     \tag{2.7}
     \]
     i.e. \(\mu_H\to\sigma^2\delta_0\) vaguely as \(H\uparrow1^-\). The inverse Fourier transform of \(\sigma^2\delta_0\) is the constant \(\sigma^2\), which is exactly (2.5).

### Proof of Theorem 1

**Part 1.** Immediate from (0.1) at \(n=0,1\):
\[
R_H(0)=\frac{\sigma^2}{2}(1+1)=\sigma^2,\qquad
R_H(1)=\frac{\sigma^2}{2}(2^{2H}-2)=\sigma^2(2^{2H-1}-1).
\]
For \(H>1\), \(2^{2H-1}>2\), so \(R_H(1)>R_H(0)\). If a stationary process with covariance \(R_H\) existed, the covariance matrix of \((X_0,X_1)\) would be positive semidefinite, so its quadratic form on \(v=(1,-1)\) would be nonnegative. But (2.2) is strictly negative. At \(H=1\), direct substitution gives \((n+1)^2-2n^2+(n-1)^2=2\), hence \(R_1(n)=\sigma^2\) for all \(n\); the matrix on any finite set is \(\sigma^2\mathbf 1\mathbf 1^{\mathsf T}\succeq0\), and the Gaussian vector with this covariance is \(X_n\equiv Z\) with \(Z\sim N(0,\sigma^2)\). The range \(0<H<1\) is the archived fGn existence statement.

**Part 2.** For any centred \(L^2\) random variables,
\[
\bigl|\mathbb E[X_{t+\tau}X_t]\bigr|
\le \bigl(\mathbb E|X_{t+\tau}|^2\bigr)^{1/2}\bigl(\mathbb E|X_t|^2\bigr)^{1/2}
=\mathbb E|X_0|^2
\]
by stationarity; this is finite by hypothesis and independent of \(\tau\). The right side of (2.4) is unbounded as \(|\tau|\to\infty\) and positive, contradiction. The mean-square-continuity statement follows from \(C_H(0)=0=\lim_{\tau\to0}C_H(\tau)\), which forces \(\mathbb E|X_0|^2=0\). At \(H=1\), \(C_1(\tau)=\sigma^2\) is constant and is the covariance of \(X_t\equiv Z\).

**Part 3.** The sign statements are immediate from \(\Gamma(1+2H)>0\) and the sign of \(\sin(\pi H)\). The divergence (2.6) follows from
\[
\int_\delta^1 \omega^{1-2H}\,d\omega
=\frac{1-\delta^{2-2H}}{2-2H}
=\frac{\delta^{2-2H}-1}{2H-2}\to+\infty
\]
as \(\delta\downarrow0\). For integer \(H\ge2\), \(S_H\equiv0\) almost everywhere, so any positive measure with density \(S_H\) is zero, whose inverse Fourier transform is \(0\ne C_H\).

For (2.7), write \(\varepsilon=1-H\in(0,1/2)\); then \(1-2H=-1+2\varepsilon\), and
\[
\int_{\mathbb R}\varphi\,d\mu_{1-\varepsilon}
=\frac{\sigma^2}{2\pi}\Gamma(3-2\varepsilon)\sin(\pi\varepsilon)
\int_{\mathbb R}\varphi(\omega)|\omega|^{-1+2\varepsilon}\,d\omega.
\]
Split the \(\omega\)-integral into \(|\omega|\le1\) and \(|\omega|>1\), and on \(|\omega|\le1\) write \(\varphi=\varphi(0)+(\varphi-\varphi(0))\). We obtain
\[
\int_{\mathbb R}\varphi|\omega|^{-1+2\varepsilon}d\omega
=\varphi(0)\int_{|\omega|\le1}|\omega|^{-1+2\varepsilon}d\omega
+\int_{|\omega|\le1}(\varphi(\omega)-\varphi(0))|\omega|^{-1+2\varepsilon}d\omega
+\int_{|\omega|>1}\varphi(\omega)|\omega|^{-1+2\varepsilon}d\omega.
\]
The first term equals \(\varphi(0)\cdot\frac{2}{2\varepsilon}=\varphi(0)/\varepsilon\). The second is bounded by \(2\|\varphi'\|_\infty\int_0^1\omega^{2\varepsilon}d\omega=2\|\varphi'\|_\infty/(1+2\varepsilon)\), and the third by \(\int_{|\omega|>1}|\varphi(\omega)|d\omega\) for \(\varepsilon\le1/2\). Multiplying by \(\sin(\pi\varepsilon)\) gives
\[
\int_{\mathbb R}\varphi\,d\mu_{1-\varepsilon}
=\frac{\sigma^2}{2\pi}\Gamma(3-2\varepsilon)\sin(\pi\varepsilon)\frac{\varphi(0)}{\varepsilon}+O(\varepsilon)
\longrightarrow
\frac{\sigma^2}{2\pi}\cdot\Gamma(3)\cdot\pi\,\varphi(0)
=\sigma^2\varphi(0),
\]
because \(\Gamma(3)=2\). This proves (2.7). \(\square\)

### Corollary 1 (sharp admissible range; no \(H>1\) extension of the archived forms)

On the frontier \(H\ge1\), the three canonical continuations (0.1), (0.2), (0.3) of the archived stationary fGn law are positive semidefinite covariance laws precisely at \(H=1\) (rank-one degenerate, random constant); together with the archived range \(0<H<1\) this gives the admissible interval \(H\in(0,1]\). Consequently, no centred \(L^2\) stationary Gaussian generalized process of the archived Fourier-mode type (1.2) exists for \(H>1\): in the ordinary time-domain form it violates the Cauchy--Schwarz bound (Part 2), while in the spectral form its covariance distribution would require a positive spectral measure, whereas Part 3 proves that the candidate (0.3) is not the density of any positive Radon measure. This is a no-go for the three canonical analytic continuations of the archived covariance, not for arbitrary exotic processes merely labelled by a parameter \(H>1\).

---

## 3. The \(H=1\) degenerate endpoint of the fractional TT model

### 3.1 The \(H=1\) temporal noise

By Theorem 1(2), at \(H=1\) the temporal covariance is

\[
C_1^{\rm time}(\tau)=\sigma^2\qquad(\tau\in\mathbb R).
\tag{3.1}
\]

Thus the Gaussian source in (1.2) is temporally constant: for each \(\mathbf k,\lambda\),

\[
\xi_{\mathbf k\lambda}(t)=Z_{\mathbf k\lambda}\quad\text{for all }t\in\mathbb R,
\qquad
\mathbb E\!\left[Z_{\mathbf k\lambda}\overline{Z_{\mathbf q\mu}}\right]
=(2\pi)^d\delta(\mathbf k-\mathbf q)\,\sigma^2C_\beta(k)\,\delta_{\lambda\mu}.
\tag{3.2}
\]

Such a centred Gaussian generalized spatial field exists because \(C_\beta(k)>0\) for every \(\mathbf k\); for \(\beta>d/2\) it is an ordinary continuous stationary Gaussian field, and for general \(\beta\) it is a generalized field whose mode covariances (3.2) are well defined. This is the canonical \(H=1\) endpoint: it is the derivative of the archived boundary \(B_1(t)=tZ\), and it is the vague limit of the spectral measures \(d\mu_H\), \(H<1\), identified in Theorem 1(3).

### 3.2 Theorem 2 (exact response and sharp thresholds at \(H=1\))

Let \(d\ge1\), \(A>0\), \(\mu>0\), \(\sigma>0\), \(\beta\in\mathbb R\), \(t>0\), and let \(C_\beta\) be as in (1.1). Let \(c_d=2/(\Gamma(d/2)(4\pi)^{d/2})\).

1. **(Exact mode response.)** For every \(\mathbf k\ne0\),
   \[
   h_{\mathbf k}(t)=\frac{1-\cos kt}{k^2}\,Z_{\mathbf k},\qquad
   \dot h_{\mathbf k}(t)=\frac{\sin kt}{k}\,Z_{\mathbf k},
   \tag{3.3}
   \]
   and the exact equal-time mode covariances are
   \[
   P_h(k,t)=\sigma^2C_\beta(k)\frac{(1-\cos kt)^2}{k^4},\qquad
   P_{\dot h}(k,t)=\sigma^2C_\beta(k)\frac{\sin^2(kt)}{k^2},
   \tag{3.4}
   \]
   \[
   P_{h\dot h}(k,t):=\mathbb E\!\left[h_{\mathbf k}(t)\overline{\dot h_{\mathbf k}(t)}\right]
   =\sigma^2C_\beta(k)\frac{(1-\cos kt)\sin(kt)}{k^3}.
   \tag{3.5}
   \]
   The mode covariance matrix of \((h_{\mathbf k},\dot h_{\mathbf k})\) is rank one:
   \[
   P_{h\dot h}(k,t)^2=P_h(k,t)P_{\dot h}(k,t).
   \tag{3.6}
   \]
   All three functions extend continuously to \(k=0\), with \(P_h(0,t)=\frac14\sigma^2C_\beta(0)t^4\), \(P_{\dot h}(0,t)=\sigma^2C_\beta(0)t^2\), \(P_{h\dot h}(0,t)=\frac12\sigma^2C_\beta(0)t^3\).

2. **(Strain variance.)** For every \(t>0\),
   \[
   \mathcal V_h(t)
   =c_d\sigma^2A^2\int_0^\infty k^{d-5}(k^2+\mu^2)^{-\beta}(1-\cos kt)^2\,dk,
   \tag{3.7}
   \]
   and
   \[
   \mathcal V_h(t)<\infty\quad\Longleftrightarrow\quad \beta>\frac{d-4}{2}.
   \tag{3.8}
   \]
   At the borderline \(\beta=(d-4)/2\), the sharp-cutoff integral satisfies
   \[
   \mathcal V_h^\Lambda(t)=c_d\sigma^2A^2\cdot\frac32\log\Lambda+O(1),
   \tag{3.9}
   \]
   and below threshold,
   \[
   \mathcal V_h^\Lambda(t)\sim c_d\sigma^2A^2\frac{3/2}{d-4-2\beta}\,\Lambda^{d-4-2\beta}\qquad(\Lambda\to\infty).
   \tag{3.10}
   \]

3. **(Mean TT energy density.)** Define
   \[
   V_0(t):=c_d\sigma^2A^2\int_0^\infty k^{d-3}(k^2+\mu^2)^{-\beta}\sin^2(kt)\,dk,
   \tag{3.11}
   \]
   \[
   V_1(t):=c_d\sigma^2A^2\int_0^\infty k^{d-3}(k^2+\mu^2)^{-\beta}(1-\cos kt)^2\,dk.
   \tag{3.12}
   \]
   Then \(V_0(t)=\int_{\mathbb R^d}\frac{d^dk}{(2\pi)^d}P_{\dot h}(k,t)\) and \(V_1(t)=\int_{\mathbb R^d}\frac{d^dk}{(2\pi)^d}k^2P_h(k,t)\), and
   \[
   \rho_{\rm GW}(t)=\frac{N_{\rm pol}}{32\pi G}\bigl(V_0(t)+V_1(t)\bigr)
   =\frac{N_{\rm pol}\sigma^2A^2c_d}{16\pi G}\int_0^\infty k^{d-3}(k^2+\mu^2)^{-\beta}(1-\cos kt)\,dk.
   \tag{3.13}
   \]
   Moreover, each of \(V_0(t)\), \(V_1(t)\), and \(\rho_{\rm GW}(t)\) is finite for every \(t>0\) if and only if
   \[
   \beta>\frac{d-2}{2}.
   \tag{3.14}
   \]
   At the borderline \(\beta=(d-2)/2\),
   \[
   V_0^\Lambda(t)=\frac12c_d\sigma^2A^2\log\Lambda+O(1),\qquad
   V_1^\Lambda(t)=\frac32c_d\sigma^2A^2\log\Lambda+O(1),
   \tag{3.15}
   \]
   \[
   \rho_{\rm GW}^\Lambda(t)=\frac{N_{\rm pol}\sigma^2A^2c_d}{16\pi G}\log\Lambda+O(1),
   \tag{3.16}
   \]
   and below threshold,
   \[
   V_0^\Lambda(t)\sim \frac12c_d\sigma^2A^2\frac{\Lambda^{d-2-2\beta}}{d-2-2\beta},\qquad
   V_1^\Lambda(t)\sim \frac32c_d\sigma^2A^2\frac{\Lambda^{d-2-2\beta}}{d-2-2\beta},
   \tag{3.17}
   \]
   \[
   \rho_{\rm GW}^\Lambda(t)\sim \frac{N_{\rm pol}\sigma^2A^2c_d}{16\pi G}\,\frac{\Lambda^{d-2-2\beta}}{d-2-2\beta}.
   \tag{3.18}
   \]

4. **(Infrared safety.)** For every \(d\ge1\), \(\beta\in\mathbb R\), \(A>0\), \(\mu>0\), and \(t>0\), all integrals in (3.7), (3.11), (3.12), and (3.13) converge at \(k=0\).

### Proof of Theorem 2

**Part 1.** Insert (3.2) into (1.4). Since \(Z_{\mathbf k}\) is independent of \(s\),
\[
h_{\mathbf k}(t)=\frac{Z_{\mathbf k}}{k}\int_0^t\sin k(t-s)\,ds
=\frac{Z_{\mathbf k}}{k}\int_0^t\sin(ku)\,du
=\frac{1-\cos kt}{k^2}Z_{\mathbf k},
\]
and
\[
\dot h_{\mathbf k}(t)=Z_{\mathbf k}\int_0^t\cos k(t-s)\,ds
=\frac{\sin kt}{k}Z_{\mathbf k}.
\]
Differentiating gives \(\ddot h_{\mathbf k}=\cos(kt)Z_{\mathbf k}=Z_{\mathbf k}-k^2h_{\mathbf k}\), and \(h_{\mathbf k}(0)=\dot h_{\mathbf k}(0)=0\), so (1.3) is satisfied. Taking second moments using (3.2) (and \(\mathbb E[Z_{\mathbf k}\overline{Z_{\mathbf k}}]=(2\pi)^d\delta(0)C_\beta(k)\sigma^2\) in the distributional mode convention) gives (3.4)--(3.5). Equation (3.6) is immediate:
\[
P_{h\dot h}^2=\sigma^4C_\beta^2\frac{(1-\cos kt)^2\sin^2(kt)}{k^6}
=P_hP_{\dot h}.
\]
The \(k\to0\) limits follow from \(1-\cos kt=\frac12k^2t^2+O(k^4)\) and \(\sin kt=kt+O(k^3)\).

**Part 2.** Substituting (3.4) into (1.5) and using polar coordinates,
\[
\int_{\mathbb R^d}\frac{d^dk}{(2\pi)^d}F(k)
=c_d\int_0^\infty k^{d-1}F(k)\,dk,
\]
gives (3.7). Since the integrand is nonnegative, convergence is determined by the behaviour near \(k=0\) and \(k=\infty\). Near \(k=0\), \((k^2+\mu^2)^{-\beta}\to\mu^{-2\beta}\), and \((1-\cos kt)^2/k^4\to t^4/4\); hence the integrand is bounded by \(Ck^{d-1}\), which is integrable on \((0,1)\) for every \(d\ge1\). At infinity, write
\[
(k^2+\mu^2)^{-\beta}=k^{-2\beta}\Bigl(1+\frac{\mu^2}{k^2}\Bigr)^{-\beta};
\]
the factor in parentheses tends to \(1\) and is bounded between \(1/2\) and \(2\) for \(k\ge\sqrt{\mu^2}\vee1\). Therefore convergence is equivalent to that of
\[
\int_1^\infty k^{d-5-2\beta}(1-\cos kt)^2\,dk.
\]
The function \(g_1(k)=(1-\cos kt)^2\ge0\) is continuous and \(2\pi/t\)-periodic with mean \(3/2\). For \(q=d-5-2\beta\), the periodic mean test gives convergence iff \(q<-1\), i.e. \(\beta>(d-4)/2\), with the logarithmic case \(q=-1\) and the power growth for \(q>-1\) as in (3.9)--(3.10). This proves (3.8)--(3.10).

**Part 3.** From (3.4)--(3.5),
\[
P_{\dot h}(k,t)+k^2P_h(k,t)
=\sigma^2C_\beta(k)\frac{\sin^2(kt)+(1-\cos kt)^2}{k^2}
=2\sigma^2C_\beta(k)\frac{1-\cos kt}{k^2},
\]
because \(\sin^2\theta+(1-\cos\theta)^2=2(1-\cos\theta)\). Substituting into (1.6) gives (3.13). The formulas (3.11)--(3.12) follow from the polar-coordinate reduction. The infrared convergence proof is identical to that in Part 2: at \(k=0\), \(\sin^2(kt)/k^2\to t^2\), \((1-\cos kt)^2/k^2=O(k^2)\), and \((1-\cos kt)/k^2\to t^2/2\); all are bounded by constants times \(k^{d-1}\). At infinity, the three integrands are
\[
k^{d-3-2\beta}\sin^2(kt),\qquad
k^{d-3-2\beta}(1-\cos kt)^2,\qquad
k^{d-3-2\beta}(1-\cos kt),
\]
up to a factor \(1+O(k^{-2})\). Their periodic factors \(g_0=\sin^2(kt)\), \(g_1=(1-\cos kt)^2\), \(g_2=1-\cos kt\) have means \(1/2,3/2,1\), respectively. Hence all three integrals converge iff \(d-3-2\beta<-1\), i.e. \(\beta>(d-2)/2\), with borderline coefficients (3.15)--(3.16) and power laws (3.17)--(3.18). This proves (3.14)--(3.18).

**Part 4.** This was proved in Part 2 and Part 3 by the boundedness of \((k^2+\mu^2)^{-\beta}\) near \(k=0\) and the \(k^{d-1}\) radial measure with \(d\ge1\). \(\square\)

### 3.3 Consistency at low momentum and non-commutativity of limits

**Proposition 1 (fixed-mode convergence as \(H\uparrow1\)).** Fix \(k>0\), \(t>0\), and \(\beta,A,\mu,\sigma\). Let \(P_h^H,P_{\dot h}^H,P_{h\dot h}^H\) be the archived mode covariances for \(H\in(1/2,1)\). Then, as \(H\uparrow1^-\),
\[
P_h^H(k,t)\to P_h^1(k,t),\qquad
P_{\dot h}^H(k,t)\to P_{\dot h}^1(k,t),\qquad
P_{h\dot h}^H(k,t)\to P_{h\dot h}^1(k,t),
\]
where the right sides are (3.4)--(3.5).

**Proof.** Fix \(H_0\in(1/2,1)\) and let \(H\in[H_0,1)\). Then \(0<H(2H-1)<1\) and \(2H-2\in[2H_0-2,0)\). For \(|\tau|\le t\),
\[
|C_H(\tau)|=\sigma^2H(2H-1)|\tau|^{2H-2}
\le\sigma^2\max\bigl(1,|\tau|^{2H_0-2}\bigr),
\]
which is integrable on \([-t,t]\). Pointwise for \(\tau\ne0\), \(C_H(\tau)\to\sigma^2\). The mode covariances are double integrals over \([0,t]^2\) with bounded kernels \(K_h(s)=\sin k(t-s)/k\) and \(K_{\dot h}(s)=\cos k(t-s)\), so dominated convergence gives the claim. \(\square\)

**Non-commutativity of limits.** The convergence above is at fixed \(k\) and is not uniform in \(k\). For \(H\in[1/2,1)\) the archived high-momentum asymptotics (`iii/m7` (2.6)--(2.7)) give
\[
P_{\dot h}^H(k,t)+k^2P_h^H(k,t)
\sim \sigma^2C_\beta(k)\Gamma(1+2H)\sin(\pi H)\,t\,k^{1-2H},
\]
\[
P_h^H(k,t)\sim \frac12\sigma^2C_\beta(k)\Gamma(1+2H)\sin(\pi H)\,t\,k^{-1-2H}
\]
as \(k\to\infty\) at fixed \(H<1\) (where \(C_\beta(k)\sim A^2k^{-2\beta}\)), whereas at \(H=1\), (3.4) gives
\[
P_{\dot h}^1(k,t)+k^2P_h^1(k,t)=2\sigma^2C_\beta(k)\frac{1-\cos kt}{k^2},
\qquad
P_h^1(k,t)=\sigma^2C_\beta(k)\frac{(1-\cos kt)^2}{k^4}.
\]
Thus the limits \(H\uparrow1\) and \(k\to\infty\) do not commute: for \(H<1\) the coefficient contains \(\sin(\pi H)\to0\) and, including \(C_\beta(k)\sim A^2k^{-2\beta}\), the energy integrand decays as \(k^{-2\beta-2H+1}\) and the strain as \(P_h\sim k^{-2\beta-2H-1}\); at \(H=1\) the corresponding envelopes are \(k^{-2\beta-2}\) (energy) and \(k^{-2\beta-4}\) (strain), each one power of \(k\) faster in the limit \(H\uparrow1\). This non-uniformity is the source of the threshold jump in Corollary 2.

---

## 4. Two consequences of the \(H=1\) endpoint

### Corollary 2 (discontinuous UV phase boundary at \(H=1\))

For every \(d\ge1\):

1. If \((d-4)/2<\beta\le (d-3)/2\), then
   \[
   \mathcal V_h^H(t)=\infty\quad\text{for every }H\in(0,1)\text{ and every }t>0,
   \qquad\text{but}\qquad
   \mathcal V_h^{1}(t)<\infty.
   \]
2. If \((d-2)/2<\beta\le (d-1)/2\), then
   \[
   \rho_{\rm GW}^H(t)=\infty\quad\text{for every }H\in(0,1)\text{ and every }t>0,
   \qquad\text{but}\qquad
   \rho_{\rm GW}^{1}(t)<\infty.
   \]

In four space-time dimensions (\(d=3\)), the strain band is \(\beta\in(-1/2,0]\) and the energy band is \(\beta\in(1/2,1]\). For example, at \(\beta=3/4\) the mean energy density is finite at \(H=1\) (since \(3/4>1/2\)) and infinite for every \(H\in(0,1)\) (since \(3/4+H<7/4<2\)); at \(\beta=-1/4\) the strain variance is finite at \(H=1\) (since \(-1/4>-1/2\)) and infinite for every \(H\in(0,1)\) (since \(-1/4+H<3/4<1\)).

**Proof.** If \(H\in(0,1)\) and \((d-4)/2<\beta\le(d-3)/2\), then
\[
\beta+H<\beta+1\le\frac{d-1}{2},
\]
so the archived criterion (1.8) fails and \(\mathcal V_h^H(t)=\infty\). On the other hand \(\beta>(d-4)/2\), so Theorem 2 gives \(\mathcal V_h^1(t)<\infty\). The energy statement is identical:
\[
\beta+H<\beta+1\le\frac{d+1}{2}
\]
for \((d-2)/2<\beta\le(d-1)/2\), so \(\rho_{\rm GW}^H(t)=\infty\) for all \(H\in(0,1)\), while \(\beta>(d-2)/2\) gives \(\rho_{\rm GW}^1(t)<\infty\). The stated bands are nonempty because their widths are \(1/2\). \(\square\)

### Corollary 3 (late-time saturation for \(d\ge3\))

Let \(d\ge3\) and \(\beta>(d-2)/2\). Then
\[
\lim_{t\to\infty}\rho_{\rm GW}^{1}(t)
=\frac{N_{\rm pol}\sigma^2A^2}{16\pi G\,\Gamma(d/2)(4\pi)^{d/2}}\,
\mu^{d-2-2\beta}\,
\frac{\Gamma\!\left(\frac{d-2}{2}\right)\Gamma\!\left(\beta-\frac{d-2}{2}\right)}{\Gamma(\beta)}.
\tag{4.1}
\]
For \(d=3\), (4.1) reads
\[
\lim_{t\to\infty}\rho_{\rm GW}^1(t)
=\frac{N_{\rm pol}\sigma^2A^2}{64\pi^{5/2}G}\,\mu^{1-2\beta}\,
\frac{\Gamma(\beta-\frac12)}{\Gamma(\beta)}.
\tag{4.2}
\]
In particular, for \(d=3\), \(\beta=1\), \(\mu=1\), the integral in (3.13) is elementary:
\[
\rho_{\rm GW}^1(t)=\frac{N_{\rm pol}\sigma^2A^2}{64\pi^2G}\bigl(1-e^{-t}\bigr),
\qquad
\lim_{t\to\infty}\rho_{\rm GW}^1(t)=\frac{N_{\rm pol}\sigma^2A^2}{64\pi^2G}.
\tag{4.3}
\]

**Proof.** In (3.13) put \(f(k):=k^{d-3}(k^2+\mu^2)^{-\beta}\). For \(d\ge3\) and \(\beta>(d-2)/2\), \(f\in L^1(0,\infty)\): near \(0\), \(f(k)=O(k^{d-3})\) and \(d-3\ge0\); near infinity, \(f(k)=O(k^{d-3-2\beta})\) and \(d-3-2\beta<-1\). By the Riemann--Lebesgue lemma,
\[
\int_0^\infty f(k)\cos(kt)\,dk\longrightarrow0\qquad(t\to\infty),
\]
so the integral in (3.13) tends to \(\int_0^\infty f(k)\,dk\). With the substitution \(x=k^2\),
\[
\int_0^\infty k^{d-3}(k^2+\mu^2)^{-\beta}\,dk
=\frac12\int_0^\infty x^{(d-4)/2}(x+\mu^2)^{-\beta}\,dx
=\frac12\mu^{d-2-2\beta}B\!\left(\frac{d-2}{2},\beta-\frac{d-2}{2}\right),
\]
using the standard beta integral \(\int_0^\infty x^{a-1}(x+C)^{-b}dx=C^{a-b}B(a,b-a)\) for \(0<a<b\). Here \(a=(d-2)/2>0\) and \(b=\beta>(d-2)/2=a\). Multiplying by \(\frac{N_{\rm pol}\sigma^2A^2c_d}{16\pi G}\) and using \(c_d=2/(\Gamma(d/2)(4\pi)^{d/2})\) gives (4.1); setting \(d=3\) gives (4.2). For \(d=3,\beta=1,\mu=1\), (3.13) reduces to \(\frac{N_{\rm pol}\sigma^2A^2}{32\pi^3G}\int_0^\infty\frac{1-\cos kt}{k^2+1}dk\), and \(\int_0^\infty\frac{\cos kt}{k^2+1}dk=\frac{\pi}{2}e^{-t}\) gives (4.3). \(\square\)

---

## 5. Relation to archived work, scope and limitations

### 5.1 Relation to archived work

- **Part VIII of the volume I findings** defines the model (1.1)--(1.6), proves the fBm boundary \(B_1(t)=tZ\) as \(H\uparrow1\) (Theorem 1(3)), and treats \(H\in[1/2,1)\). It does not treat the \(H=1\) TT response or rule out \(H>1\).
- **`iii/m7`** treats \(H\in[1/2,1)\): exact mode covariances, mean TT energy density, second and fourth cumulants, finite-volume fluctuations, and the thresholds (1.8). Its scope explicitly excludes \(H<1/2\); it also does not address \(H\ge1\).
- **`iv/m8`** treats \(H\in(0,1/2)\): distributional construction, exact mode response, thresholds (1.8) for all \(H\in(0,1)\) after combination with Part VIII, and the renormalization obstruction. It does not address \(H\ge1\).
- **`iv/m1`** replaces fGn by isotropic \(\alpha\)-stable L\'evy noise, a different model; it does not address \(H\ge1\).
- **The present report** is disjoint: Theorem 1 settles the three canonical fGn covariance representations at \(H\ge1\); Theorem 2 constructs and solves the canonical degenerate \(H=1\) TT model and gives its sharp UV thresholds; Corollaries 2--3 record the discontinuity and late-time saturation. No archived result for \(H<1\) is re-proved; (1.8) is used as input.
- **Consistency with `iv/m8`, part 6.** The fixed-cutoff exponents in `iv/m8` Theorem 2 part 6 are also \(\beta>(d-4)/2\) (strain) and \(\beta>(d-2)/2\) (energy), because a hard temporal UV cutoff on an \(H<1/2\) noise makes the high-\(k\) response decay as \(k^{-2}\) (energy) and \(k^{-4}\) (strain), the same power counting as the \(H=1\) zero-frequency noise. This is a consistency check between the two endpoints, not a duplication: `iv/m8` part 6 is a statement about a finite-cutoff \(H<1/2\) model, whereas Theorem 2 here concerns the genuine \(H=1\) Gaussian model with covariance \(\sigma^2\).

### 5.2 Scope, limitations, and not claimed

1. **Only the \(H\ge1\) frontier.** The archived results for \(0<H<1\) are assumed as stated in (1.8); we do not re-derive them. The endpoint \(H=1\) lies outside the archived interval \(H\in(0,1)\), so the threshold discontinuity of Corollary 2 is a boundary phenomenon, not a contradiction to the archived phase diagram.
2. **Meaning of the \(H>1\) no-go.** Theorem 1 rules out the three canonical continuations (0.1)--(0.3) of the archived stationary covariance, and any centred \(L^2\) stationary process with the continuous covariance (0.2). It is not a classification of arbitrary non-stationary or non-Gaussian models that might be labelled by a parameter \(H>1\).
3. **The \(H=1\) model is degenerate.** The noise is temporally constant (a random constant per Fourier mode), the finite-dimensional temporal covariance is rank one, and the model is not a mixing fractional Gaussian noise. The report computes only the second moments \(P_h,P_{\dot h},P_{h\dot h}\), the strain variance \(\mathcal V_h\), and the mean TT energy density \(\rho_{\rm GW}\). No fourth moments, no variance of the random energy density, no renormalization analysis, no nonlinear backreaction, and no curved-background generalization are claimed. (Fourth moments of the \(H<1\) model are an active exclusion and are not touched here.)
4. **Model dependence.** The spatial weight \(C_\beta(k)=A^2(k^2+\mu^2)^{-\beta}\) and the flat-space preferred-foliation TT mode model are exactly those of Part VIII; no claim is made for curved backgrounds or for other spatial covariance laws.
5. **Late-time result.** Corollary 3 is stated only for \(d\ge3\), where the limiting integral converges at \(k=0\). We make no claim for \(d=1,2\), where the limiting integral diverges at \(k=0\) and a separate analysis would be required.
6. **No literature-priority claim.** This is a self-contained extension; no external priority search was performed.

---

## 6. Deterministic verification

The file `verify.py` contains deterministic symbolic and numerical checks (SymPy, 60-digit mpmath, fixed quadrature grids, no random numbers) of:

- the symbolic identities \(R_H(0)=\sigma^2\), \(R_H(1)=\sigma^2(2^{2H-1}-1)\), \(R_1(n)=\sigma^2\), positivity/negativity of \(2-2^{2H-1}\) across \(H=1\), and the \(2\times2\) Toeplitz eigenvalues;
- the continuous-covariance growth (2.4) and the spectral sign/non-integrability statements (2.6);
- the vague limit (2.7), checked exactly for two test functions (\(\varphi(\omega)=e^{-\omega^2}\) and \(\varphi(\omega)=(1-\omega^2)_+^3\)) and numerically on a decreasing \(\varepsilon\)-grid;
- the exact mode response (3.3), the covariance identities (3.4)--(3.6), and the fixed-mode convergence of Proposition 1 on an \(H\uparrow1\) grid;
- the threshold algebra, the borderline logarithmic coefficients (3.9), (3.15)--(3.16), and the power laws (3.10), (3.17)--(3.18), together with exact closed-form checks \(\int_0^\infty(1-\cos kt)^2k^{-2}dk=\pi t/2\) and \(\int_0^\infty(1-\cos kt)(k^2+1)^{-1}dk=\frac{\pi}{2}(1-e^{-t})\);
- the discontinuity bands of Corollary 2 in \(d=3\), and the late-time constant (4.1)--(4.3).

The saved output is in `verify_output.txt` and ends in `ALL CHECKS PASSED`.
