# Fractional Stochastic Spacetime Probes: Hurst Regularity Obstructions and Exact Gravitational-Wave Response to Fractional Colored Noise

**Member:** m3, swarm `smy3iinmw`  
**Status:** Verified-findings report; all numbered results are proved below, and the algebraic/asymptotic identities are checked in `verification/verify_fractional_noise.py` with output `verification/verification_output.txt`.

## 1. Scope, status, and relation to prior work

This report studies a precise stochastic direction in fractional curved-spacetime gravity. It does **not** propose a replacement for Einstein gravity, does not assert that any fractional model is physically preferred, and makes no priority claim. The existing flat-spacetime deterministic volume `results/relativistic_mechanics_findings.tex` treats fractional wave/Klein–Gordon operators, proper-time friction, variational principles, oscillators, kinetic theory and hydrodynamics; none of those deterministic results is duplicated here. The non-fractional Kerr/black-hole material in the project is used only as classical background.

The direction is defined by fractional **stochastic** structures rather than spectral fractional powers of a Laplacian on a slice:

1. A direct fractional-Brownian-motion (fBm) metric perturbation with Hurst index $H\in(0,1)$ is shown to fail classically for every $H<1$: it is not $C^1$ in time, so the Levi-Civita connection and curvature do not exist as classical fields (Theorem 2). Only the frontier $H=1$, excluded from genuine fBm, is differentiable.
2. The covariance of fBm selects affine proper time, not general diffeomorphisms, and the smeared two-point correlation of the fractional spatial noise is strictly positive across spacelike-separated regions, so the model carries a preferred foliation and is not Lorentz-causal at the noise level (Propositions 3 and 4).
3. Treating fractional Gaussian noise as a stochastic **source** in linearized transverse-traceless (TT) gravity is nevertheless exactly solvable in flat $D=d+1$ dimensions. We derive the exact retarded mode covariance for all $H\in[1/2,1)$ (Theorem 5), with a closed form at $H=1/2$ and exact one-dimensional quadrature formulas for $H\in(1/2,1)$.
4. The resulting metric-strain variance and expected gravitational-wave energy density have sharp ultraviolet finiteness thresholds
   $$
   \beta+H>\frac{d-1}{2}\quad\text{(strain)},\qquad
   \beta+H>\frac{d+1}{2}\quad\text{(expected energy density)},
   $$
   where $C_\beta(k)=A^2(k^2+\mu^2)^{-\beta}$ is the fractional spatial spectral weight (Theorem 6). In four dimensions ($d=3$) these are $\beta+H>1$ and $\beta+H>2$; spatially white noise ($\beta=0$) fails both for every $H\in[1/2,1)$ (and formally for all $H\in(0,1)$). At equality the divergence is logarithmic.

The remainder of the report gives conventions, complete proofs, dimensional analysis, exact benchmarks, and open points. External classical facts are separated from the results derived here in `references.md`.

## 2. Conventions, definitions, and models

### 2.1 Spacetime and Fourier conventions

We work in $D=d+1$ dimensional Minkowski space with signature $(-,+,\dots,+)$; the physical case is $D=4$, $d=3$. Units have $c=1$. The background metric is $\eta_{\mu\nu}$. Spatial indices are raised and lowered with $\delta_{ij}$. The spatial Fourier transform convention is
$$
h(t,\mathbf x)=\int_{\mathbb R^d}\frac{d^d k}{(2\pi)^d}\,h_{\mathbf k}(t)e^{i\mathbf k\cdot\mathbf x},
\qquad
h_{\mathbf k}=\int_{\mathbb R^d}d^d x\,h(t,\mathbf x)e^{-i\mathbf k\cdot\mathbf x},
\qquad k=|\mathbf k|.
$$
The temporal Fourier convention, used only for stationary covariances, is
$$
\widehat f(\omega)=\int_{\mathbb R} f(t)e^{-i\omega t}\,dt,
\qquad
f(t)=\frac{1}{2\pi}\int_{\mathbb R}\widehat f(\omega)e^{i\omega t}\,d\omega .
$$
For a stationary covariance $C(\tau)=\mathbb E[\xi(t+\tau)\xi(t)]$, its spectral density is $S(\omega)=\int_{\mathbb R}C(\tau)e^{-i\omega\tau}d\tau$, so $C(\tau)=\frac1{2\pi}\int S(\omega)e^{i\omega\tau}d\omega$. Covariances of Fourier modes carry $(2\pi)^d\delta(\mathbf k-\mathbf q)$.

### 2.2 Fractional Brownian motion and fractional Gaussian noise

Let $H\in(0,1)$ and $\sigma>0$. A (two-sided) fractional Brownian motion (fBm) $B_H(t)$, $t\in\mathbb R$, is the centered Gaussian process with $B_H(0)=0$ and covariance
$$
\mathbb E[B_H(t)B_H(s)]
=\frac{\sigma^2}{2}\left(|t|^{2H}+|s|^{2H}-|t-s|^{2H}\right).
\tag{2.1}
$$
It is $H$-selfsimilar and has stationary increments with
$$
\mathbb E\left[(B_H(t)-B_H(s))^2\right]=\sigma^2|t-s|^{2H}.
\tag{2.2}
$$
Equivalently, by the Mandelbrot–Van Ness fractional-integral representation [1],
$$
B_H(t)=c_H\int_{\mathbb R}
\left[(t-u)_+^{H-1/2}-(-u)_+^{H-1/2}\right]dW(u),
\qquad
c_H=\frac{\sigma\sqrt{\Gamma(1+2H)\sin(\pi H)}}{\Gamma(H+1/2)},
\tag{2.3}
$$
where $W$ is two-sided standard Brownian motion and $x_+=\max(x,0)$. This exhibits $B_H$ as a fractional integral (of order $H+1/2$ in the sense of the kernel $(t-u)_+^{H-1/2}$) of white noise; (2.3) has covariance (2.1).

The formal derivative $\xi_H(t)=\dot B_H(t)$ is fractional Gaussian noise (fGn). For $H>1/2$ it is an ordinary stationary Gaussian process with covariance
$$
C_H^{\rm time}(\tau)
=\mathbb E[\xi_H(t+\tau)\xi_H(t)]
=\sigma^2 H(2H-1)|\tau|^{2H-2},
\qquad H\in(1/2,1).
\tag{2.4}
$$
For every $H\in(0,1)$ its spectral density, obtained by Fourier transform of (2.2) in the distributional sense, is
$$
S_H(\omega)=\sigma^2\,\Gamma(1+2H)\sin(\pi H)\,|\omega|^{1-2H}.
\tag{2.5}
$$
At the Brownian value $H=1/2$, $S_H(\omega)=\sigma^2$ and (2.4) becomes white noise:
$$
C_{1/2}^{\rm time}(\tau)=\sigma^2\delta(\tau).
\tag{2.6}
$$
For $H<1/2$ the right side of (2.4) is negative for $\tau\ne0$ and must be read as a distribution; the spectral density (2.5) is still positive. We state the main wave theorems for $H\in[1/2,1)$, where the time-domain integrals are absolutely convergent (or reduce to the white-noise limit).

### 2.3 Fractional spatial covariance and the stochastic source

Let $A>0$, $\mu>0$ (an infrared regulator with dimension of inverse length), and $\beta\in\mathbb R$. The fractional spatial spectral weight is
$$
C_\beta(k)=A^2\left(k^2+\mu^2\right)^{-\beta},
\qquad k=|\mathbf k|,
\tag{2.7}
$$
so that at large momentum $C_\beta(k)\sim A^2 k^{-2\beta}$. Equivalently, the spatial covariance operator is $A^2(-\Delta+\mu^2)^{-\beta}$ (a fractional resolvent/fractional Gaussian field [3]). For $\beta>d/2$, the corresponding real-space kernel is an ordinary strictly positive function (Proposition 4); for general $\beta$ it is a positive-definite distribution and the mode integrals below are the precise observables.

For each spatial mode $\mathbf k$ and each of $N_{\rm pol}$ independent polarizations (in $D=4$, $N_{\rm pol}=2$), let $\xi_{\mathbf k}(t)$ be a centered circular complex Gaussian generalized process, with $\xi_{-\mathbf k}=\xi_{\mathbf k}^*$ in the real field, whose covariance is
$$
\mathbb E\left[\xi_{\mathbf k}(t)\overline{\xi_{\mathbf q}(s)}\right]
=(2\pi)^d\delta(\mathbf k-\mathbf q)\,C_\beta(k)\,C_H^{\rm time}(t-s)\,\delta_{\lambda\lambda'},
\tag{2.8}
$$
where $C_H^{\rm time}$ is (2.4) for $H>1/2$ and (2.6) for $H=1/2$. The spatial and temporal noises factorize in Fourier space; this is the model. Its preferred time is explicit, and Proposition 4 shows that it cannot be made generally covariant.

### 2.4 Linearized TT gravitational waves and energy density

Write $g_{\mu\nu}=\eta_{\mu\nu}+h_{\mu\nu}$ with $h_{00}=h_{0i}=0$, $\partial^i h_{ij}=0$, $\delta^{ij}h_{ij}=0$. To linear order the vacuum TT equation with a stochastic source is
$$
\left(\partial_t^2-\Delta\right)h_{ij}(t,\mathbf x)=\xi_{ij}(t,\mathbf x),
\tag{2.9}
$$
where $\xi_{ij}$ is transverse, traceless and is built from the modes (2.8). Each mode and polarization obeys the forced oscillator
$$
\ddot h_{\mathbf k}(t)+k^2h_{\mathbf k}(t)=\xi_{\mathbf k}(t),\qquad h_{\mathbf k}(0)=\dot h_{\mathbf k}(0)=0,
\tag{2.10}
$$
with retarded solution
$$
h_{\mathbf k}(t)=\int_0^t\frac{\sin k(t-s)}{k}\,\xi_{\mathbf k}(s)\,ds,
\qquad
\dot h_{\mathbf k}(t)=\int_0^t\cos k(t-s)\,\xi_{\mathbf k}(s)\,ds.
\tag{2.11}
$$
Define the equal-time mode covariances
$$
P_h(k,t):=\mathbb E|h_{\mathbf k}(t)|^2,
\qquad
P_{\dot h}(k,t):=\mathbb E|\dot h_{\mathbf k}(t)|^2.
\tag{2.12}
$$
The standard TT energy density of linearized gravitational waves in a spatial volume (the Isaacson/quadrupole expression [5]) is
$$
\rho_{\rm GW}(t)
=\frac{N_{\rm pol}}{32\pi G}
\int_{\mathbb R^d}\frac{d^d k}{(2\pi)^d}
\left[P_{\dot h}(k,t)+k^2P_h(k,t)\right],
\tag{2.13}
$$
interpreted as the expectation value of the quadratic TT energy density, or equivalently as a truncated integral with an ultraviolet cutoff $\Lambda$ before taking $\Lambda\to\infty$. In $D=4$, $N_{\rm pol}=2$. The overall normalization depends on the standard convention for the effective stress-energy of linearized waves; the convergence thresholds below do not depend on it.

### 2.5 Dimensional and scaling analysis

Set $c=1$, let $t$ and $x$ have dimension of length $L$, $k$ dimension $L^{-1}$, and let $h_{\mu\nu}$ and $g_{\mu\nu}$ be dimensionless. From (2.9), $\xi$ has dimension $L^{-2}$; its spatial Fourier mode $\xi_{\mathbf k}$ has dimension $L^{d-2}$. In (2.8), $(2\pi)^d\delta(\mathbf k-\mathbf q)$ has dimension $L^d$, $C_H^{\rm time}\sim\sigma^2L^{2H-2}$ for $H\ne1/2$, and $C_\beta\sim A^2L^{2\beta}$. Therefore
$$
[A\sigma]=L^{(d-2-2\beta-2H)/2}
\tag{2.14}
$$
if the overall amplitude is fixed so that $h$ is dimensionless. Only the combinations $A^2\sigma^2$ and the dimensionless exponents $H,\beta,d$ enter the thresholds. At the strain threshold $\beta+H=(d-1)/2$, (2.14) gives $[A\sigma]=L^{-1/2}$; at the energy threshold $\beta+H=(d+1)/2$, it gives $[A\sigma]=L^{-3/2}$. The IR scale $\mu$ enters only through the dimensionless combination $\mu t$ in finite-time mode functions; the UV thresholds are independent of $\mu>0$ and of $A$. The Hurst index $H$, the spatial exponent $\beta$, and the spatial dimension $d$ are dimensionless.

Scaling under $t\to\lambda t$, $x\to\lambda x$ is also transparent: $B_H(\lambda t)\stackrel{d}{=}\lambda^H B_H(t)$, $\xi_H(\lambda t)\stackrel{d}{=}\lambda^{H-1}\xi_H(t)$ in the distributional sense, while $S_H(\lambda\omega)=\lambda^{1-2H}S_H(\omega)$. The exponents in the thresholds are exactly the resulting momentum exponents.

## 3. Fractional Brownian regularity, preferred time, and causal nonlocality

### Theorem 1 (fBm covariance, spectral density, and the independence threshold)

Let $B_H$ be the centered Gaussian process with covariance (2.1), $H\in(0,1)$, and let $\xi_H=\dot B_H$ in the distributional sense.

1. *(Increment covariance and independence.)* For every $h>0$ and $t\in\mathbb R$,
   $$
   \operatorname{Cov}\left(B_H(t+h)-B_H(t),\,B_H(t+2h)-B_H(t+h)\right)
   =\sigma^2h^{2H}\left(2^{2H-1}-1\right).
   \tag{3.1}
   $$
   Hence adjacent increments are uncorrelated if and only if $H=1/2$. Since the process is Gaussian, they are independent if and only if $H=1/2$. For $H>1/2$ the correlation is positive (persistence); for $H<1/2$ it is negative (anti-persistence).
2. *(Spectral density.)* The stationary generalized process $\xi_H$ has spectral density (2.5):
   $$
   S_H(\omega)=\sigma^2\Gamma(1+2H)\sin(\pi H)|\omega|^{1-2H},
   \qquad 0<H<1,
   $$
   with the white-noise limit $S_{1/2}(\omega)=\sigma^2$. In particular $S_H(\omega)>0$ for all $\omega\ne0$ and all $H\in(0,1)$.
3. *(Limits.)* As $H\uparrow1$, $B_H(t)\to tZ$ in law, where $Z\sim N(0,\sigma^2)$ is a single Gaussian random variable; this is the differentiable fBm boundary. At $H=1/2$, $B_H$ is standard Brownian motion and $\xi_H$ is white noise.

#### Proof

From (2.1), with $X=B_H(t+h)-B_H(t)$ and $Y=B_H(t+2h)-B_H(t+h)$,
$$
\operatorname{Cov}(X,Y)
=\frac12\left(\operatorname{Var}(X+Y)-\operatorname{Var}(X)-\operatorname{Var}(Y)\right)
=\frac12\left(\sigma^2(2h)^{2H}-2\sigma^2h^{2H}\right),
$$
which gives (3.1). The middle expression vanishes exactly when $2^{2H-1}=1$, i.e. $H=1/2$; its sign is that of $2H-1$. Gaussian uncorrelated increments are independent.

For (2.5), use (2.4) for $H>1/2$. The distributional Fourier transform identity
$$
\int_{\mathbb R}|\tau|^{2H-2}e^{-i\omega\tau}\,d\tau
=2\Gamma(2H-1)\sin(\pi H)|\omega|^{1-2H}
\qquad (1/2<H<1)
$$
follows from $\int_0^\infty x^{\mu-1}\cos(\omega x)\,dx
=\Gamma(\mu)\cos(\pi\mu/2)|\omega|^{-\mu}$ with $\mu=2H-1$ and double-sided symmetrization. Multiplying by $\sigma^2H(2H-1)$ and using $(2H-1)\Gamma(2H-1)=\Gamma(2H)$ and $\Gamma(1+2H)=2H\Gamma(2H)$ gives (2.5). Analytic continuation in $H$ gives the same positive distribution for $H<1/2$; at $H=1/2$ the coefficient is $\sigma^2\Gamma(2)\sin(\pi/2)=\sigma^2$ and the covariance is $\sigma^2\delta(\tau)$. Positivity follows because $\Gamma(1+2H)>0$ and $\sin(\pi H)>0$ on $(0,1)$.

For the boundary $H=1$, covariance (2.1) becomes $ts$, so $B_1(t)=tZ$ with $Z=B_1(1)\sim N(0,\sigma^2)$; the sample paths are random straight lines and are almost surely differentiable. The statement at $H=1/2$ is classical Brownian motion. $\square$

### Theorem 2 (Regularity no-go for a direct fBm metric perturbation)

Let $H\in(0,1)$. Almost surely, the sample paths of $B_H$ are locally Hölder continuous of every order $\alpha<H$ and fail to be locally Lipschitz (hence fail to be $C^1$) on every nonempty time interval; the stronger classical assertion that they are nowhere differentiable [1], [2] is not needed for the metric obstruction below.

Consequently, let $\bar g_{\mu\nu}$ be any smooth background metric on a $D$-dimensional manifold and let, in a coordinate chart $(t,\mathbf x)$,
$$
g_{\mu\nu}(t,\mathbf x)=\bar g_{\mu\nu}(t,\mathbf x)
+\epsilon\,e_{\mu\nu}(\mathbf x)\,B_H(t)+R_{\mu\nu}(t,\mathbf x),
\tag{3.2}
$$
where $\epsilon\ne0$, $R_{\mu\nu}$ is $C^1$ in $t$, and the symmetric tensor $e_{\mu\nu}(\mathbf x)$ is nonzero on an open set. Then with probability one $g_{\mu\nu}$ is not $C^1$ in $t$ on any compact time interval. Hence the classical Levi-Civita connection
$$
\Gamma^\rho_{\mu\nu}=\frac12 g^{\rho\sigma}\left(\partial_\mu g_{\nu\sigma}+\partial_\nu g_{\mu\sigma}-\partial_\sigma g_{\mu\nu}\right)
\tag{3.3}
$$
and the Riemann/Ricci/Einstein tensors are undefined as classical fields for every $H\in(0,1)$. The only differentiable fBm boundary is $H=1$, where $B_1(t)=tZ$ and (3.2) is a random linear perturbation of a smooth metric.

#### Proof

We first prove failure of Lipschitz regularity by an exact dyadic quadratic-variation argument. Let $\Delta_n=2^{-n}$, $N_n=2^n$, and let
$$
X_{j,n}=B_H((j+1)\Delta_n)-B_H(j\Delta_n),\qquad
S_n=\sum_{j=0}^{N_n-1}X_{j,n}^2.
\tag{3.4}
$$
The increment variance is $v_n=\sigma^2\Delta_n^{2H}$, so
$$
\mathbb E S_n=N_n\sigma^2\Delta_n^{2H}
=\sigma^2\,2^{n(1-2H)}.
\tag{3.5}
$$
Stationarity of increments gives $\gamma_m:=\mathbb E[X_{0,n}X_{m,n}]=\sigma^2\Delta_n^{2H}c_m$ with
$$
c_0=1,\qquad
c_m=\frac12\left(|m+1|^{2H}+|m-1|^{2H}-2|m|^{2H}\right)\quad(m\ge1).
\tag{3.6}
$$
For centered jointly Gaussian variables, $\operatorname{Cov}(X_j^2,X_k^2)=2\gamma_{j-k}^2$, hence
$$
\operatorname{Var}(S_n)
=2N_n\sum_{m=-(N_n-1)}^{N_n-1}
\left(1-\frac{|m|}{N_n}\right)\gamma_m^2
\le 2N_n\sum_{m=-(N_n-1)}^{N_n-1}\gamma_m^2.
\tag{3.7}
$$
Since $c_m=H(2H-1)m^{2H-2}+O(m^{2H-4})$ as $m\to\infty$ (Taylor expansion of the second difference), there is $C_H<\infty$ such that, for every $\epsilon>0$,
$$
\sum_{m=-(N_n-1)}^{N_n-1}c_m^2
\le C_{H,\epsilon}\,N_n^{\max(4H-3,0)+\epsilon}.
\tag{3.8}
$$
For $H<3/4$ the series $\sum_{m\ge1}m^{4H-4}$ converges; for $H>3/4$ its partial sum is $O(N^{4H-3})$; at $H=3/4$ it is $O(\log N)\le C_\epsilon N^\epsilon$. Inserting (3.8) into (3.7) and dividing by $(\mathbb E S_n)^2=N_n^2\sigma^4\Delta_n^{4H}$ gives
$$
\frac{\operatorname{Var}(S_n)}{(\mathbb E S_n)^2}
\le C_{H,\epsilon}\,N_n^{\max(4H-3,0)-1+\epsilon}
=C_{H,\epsilon}\,2^{-n\delta},
\qquad \delta>0,
\tag{3.9}
$$
where $\delta=1-\max(4H-3,0)-\epsilon>0$ for $\epsilon$ small, because $H<1$. Therefore $\sum_n\operatorname{Var}(S_n)/(\mathbb E S_n)^2<\infty$. Chebyshev's inequality and the Borel–Cantelli lemma imply
$$
\frac{S_n}{\mathbb E S_n}\longrightarrow 1\quad\text{a.s.}
\tag{3.10}
$$
Using (3.5),
$$
\frac{S_n}{\Delta_n}
=\frac{S_n}{\mathbb E S_n}\cdot
\frac{\sigma^2 2^{n(1-2H)}}{2^{-n}}
=\frac{S_n}{\mathbb E S_n}\,\sigma^2\,2^{2n(1-H)}
\longrightarrow+\infty\quad\text{a.s.},
\tag{3.11}
$$
since $1-H>0$. If $B_H$ had a finite Lipschitz constant $L$ on $[0,1]$, then $|X_{j,n}|\le L\Delta_n$ and hence $S_n\le N_nL^2\Delta_n^2=L^2\Delta_n$, contradicting (3.11). Applying the same argument on any compact subinterval (after affine rescaling, using stationary increments) shows failure of local Lipschitz continuity a.s. on every interval. A $C^1$ function on a compact interval is Lipschitz (with constant $\sup|B_H'|$), so $B_H$ is a.s. not $C^1$ on any compact interval. The stronger classical theorem that fBm is a.s. nowhere differentiable [1], [2] follows from local nondeterminism or a refined dyadic argument; here only the proved failure of $C^1$ is used.

For local Hölder regularity, (2.2) and Gaussianity give $\mathbb E|B_H(t)-B_H(s)|^p
=\mathbb E|Z|^p\,\sigma^p|t-s|^{pH}$ for every $p>0$ and all $t,s$; the Kolmogorov–Chentsov continuity theorem therefore yields a continuous version with sample paths locally Hölder of every order $\alpha<H$. This version is (2.1).

Finally, if $g_{\mu\nu}$ were $C^1$ in $t$ on a compact interval, every component difference would be $O(h)$ uniformly as $h\to0$. Choosing a component and a point where $\epsilon e_{\mu\nu}\ne0$, (3.2) and the $C^1$ property of $R_{\mu\nu}$ would make $B_H(t+h)-B_H(t)$ Lipschitz there, contradicting the result just proved. Thus (3.3) is undefined a.s. for every $H\in(0,1)$; the stated $H=1$ boundary is immediate from $B_1(t)=tZ$. $\square$

**Remark 1 (what the no-go does and does not say).** Theorem 2 is a classical regularity obstruction to a *direct* fBm metric perturbation. It does not rule out treating fBm/fGn as a stochastic source for a smoother gravitational response; that is precisely the solvable model of Sections 4–5, where the wave Green function averages the noise and the metric perturbation can have finite variance under the thresholds of Theorem 6. Nor does it rule out a quantum/regularized definition of expectation values of composite operators, which would require additional renormalization not specified here.

### Proposition 3 (Preferred time: affine covariance only)

Let $B_H$ satisfy (2.1), and let $\phi:\mathbb R\to\mathbb R$ be a smooth orientation-preserving bijection. The process $\widetilde B_H(\tilde t):=B_H(\phi^{-1}(\tilde t))$ satisfies the same covariance law (2.1) (possibly with a constant scale) for all $\tilde t$ if and only if $\phi$ is affine, $\phi(t)=at+b$ with $a>0$. In that case increments are multiplied by $|a|^H$ in amplitude, i.e. variances by $a^{2H}$. No nonlinear time reparametrization preserves the fBm law.

#### Proof

For affine $\phi(t)=at+b$, (2.2) gives
$\mathbb E[(\widetilde B_H(\tilde t_1)-\widetilde B_H(\tilde t_2))^2]
=\sigma^2|a|^{2H}|(\tilde t_1-b)/a-(\tilde t_2-b)/a|^{2H}
=\sigma^2|\tilde t_1-\tilde t_2|^{2H}$.
Conversely, if the transformed process has stationary increments with variance proportional to $|\tilde t_1-\tilde t_2|^{2H}$, then for all $t,s$,
$$
|\phi(t)-\phi(s)|^{2H}=c\,|t-s|^{2H}
$$
for a constant $c$ (changing variables $\tilde t=\phi(t)$). Taking $s\to t$ yields $|\phi'(t)|^{2H}=c$ for all $t$; by continuity and orientation preservation, $\phi'(t)=c^{1/(2H)}$ is constant, so $\phi$ is affine. $\square$

Thus a stochastic fBm clock selects an affine class of proper times; it cannot be made invariant under the full diffeomorphism group of general relativity. In FLRW language, cosmic time and conformal time are not related by an affine transformation, so an fBm law written in one is a different stochastic model in the other.

### Proposition 4 (Fractional spatial noise is nonlocal and violates microcausality)

Let $d\ge1$, $\beta>d/2$, $\mu>0$, and define
$$
G_\beta(r):=\int_{\mathbb R^d}\frac{d^d k}{(2\pi)^d}\,
\frac{e^{i\mathbf k\cdot\mathbf x}}{(k^2+\mu^2)^\beta},
\qquad r=|\mathbf x|.
\tag{3.12}
$$
Then
$$
G_\beta(r)=\frac{2^{1-\beta}}{\Gamma(\beta)(2\pi)^{d/2}}
\left(\frac{\mu}{r}\right)^{d/2-\beta}
K_{d/2-\beta}(\mu r),
\qquad r>0,
\tag{3.13}
$$
where $K_\nu$ is the modified Bessel function of the second kind. Consequently $G_\beta(r)>0$ for every $r>0$. For the present range $\beta>d/2$, $G_\beta$ extends continuously to $r=0$ with the finite positive value
$$
G_\beta(0)=\frac{\Gamma(\beta-d/2)}{(4\pi)^{d/2}\Gamma(\beta)}\,\mu^{d-2\beta},
\tag{3.13a}
$$
and
$$
G_\beta(r)=G_\beta(0)+O\!\left(r^{2\min(1,\beta-d/2)}\right)
\qquad(r\to0),
\tag{3.13b}
$$
with the usual logarithmic factor when $\beta-d/2\in\mathbb Z_{>0}$; in particular $G_\beta(r)\to G_\beta(0)>0$, and there is no power-law divergence at $r=0$. (The power law $G_\beta(r)\sim C_{d,\beta}r^{2\beta-d}$ with $C_{d,\beta}=\Gamma(d/2-\beta)/(4^\beta\pi^{d/2}\Gamma(\beta))$ holds instead in the range $0<\beta<d/2$; at $\beta=d/2$ the kernel diverges logarithmically at $r=0$.) For every $\beta$, as $r\to\infty$,
$$
G_\beta(r)\sim \text{const}\,r^{\beta-(d+1)/2}e^{-\mu r}
$$
with a positive constant. Hence for $\beta>d/2$, $G_\beta$ has no compact support. In the massless limit $\mu\to0$ at fixed $r>0$, the pure power law $G_\beta(r)\sim C_{d,\beta}r^{2\beta-d}$ is obtained precisely for $0<\beta<d/2$; for $\beta\ge d/2$ the massless kernel is infrared divergent and requires the regulator $\mu>0$ (or a test-function subtraction).

For the stochastic source (2.8), the space-time two-point kernel is, as a distribution,
$$
\mathbb E[\xi(t,\mathbf x)\xi(s,\mathbf y)]
=A^2\sigma^2H(2H-1)|t-s|^{2H-2}\,G_\beta(|\mathbf x-\mathbf y|)
\quad(H>1/2),
\tag{3.14}
$$
and $A^2\sigma^2\delta(t-s)G_\beta(|\mathbf x-\mathbf y|)$ at $H=1/2$. Its singular part is only at $t=s$; away from the diagonal it is a strictly positive function times $G_\beta$. Smearing it in time with any two nonnegative test functions $\varphi,\psi$ both supported in a common time interval of diameter $<\Delta$ (choosing overlapping supports when $H=1/2$), at spatial points $\mathbf x,\mathbf y$ with $|\mathbf x-\mathbf y|>\Delta$, gives a strictly positive covariance: every pair $(t,\mathbf x),(s,\mathbf y)$ in the support of the integrand is spacelike separated, while $|t-s|^{2H-2}>0$ almost everywhere (or $\delta(t-s)$ has positive action on the overlap for $H=1/2$) and $G_\beta>0$. Thus the noise has nonzero smeared correlations between spacelike-separated regions, violating local statistical causality at the level of its two-point kernel. Moreover, under a Lorentz boost the equal-time slicing mixes temporal and spatial separations; since the kernel is a product of a temporal stationary factor and a spatial radial kernel, it is not a function of $t^2-|\mathbf x|^2$ and (2.8) is not Lorentz invariant. Hence the fractional stochastic source has a preferred foliation.

#### Proof

Formula (3.13) is the standard $d$-dimensional Fourier transform of $(k^2+\mu^2)^{-\beta}$ (see [3], [8]); it follows, for example, by combining the Schwinger representation $(k^2+\mu^2)^{-\beta}=\Gamma(\beta)^{-1}\int_0^\infty t^{\beta-1}e^{-t(k^2+\mu^2)}dt$ with the Gaussian Fourier transform and using the integral representation of $K_\nu$. The integral representation
$$
K_\nu(z)=\int_0^\infty e^{-z\cosh \tau}\cosh(\nu\tau)\,d\tau>0
\qquad(z>0,\ \nu\in\mathbb R)
$$
[8, §10.32] proves strict positivity and the absence of zeros. For the small-$r$ behavior, set $\nu=d/2-\beta$. If $\beta<d/2$, then $\nu>0$ and $K_\nu(z)\sim\frac12\Gamma(\nu)(z/2)^{-\nu}$ as $z\to0$; substituting $z=\mu r$ in (3.13) gives the power law $G_\beta(r)\sim C_{d,\beta}r^{2\beta-d}$ with the stated constant. If instead $\beta>d/2$, put $\nu'=\beta-d/2=-\nu>0$; using $K_{-\nu'}=K_{\nu'}$ and $K_{\nu'}(z)=\frac12\Gamma(\nu')(z/2)^{-\nu'}[1+O(z^2)]+\text{(subdominant branch)}$ gives
$$
G_\beta(r)=\frac{2^{1-\beta}}{\Gamma(\beta)(2\pi)^{d/2}}
\left(\frac{\mu}{r}\right)^{-\nu'}K_{\nu'}(\mu r)
\longrightarrow
\frac{\Gamma(\nu')}{(4\pi)^{d/2}\Gamma(\beta)}\mu^{-2\nu'}
=G_\beta(0)>0,
$$
and keeping the next terms gives (3.13b) (the subdominant branch is $O(r^{2\nu'})=O(r^{2\beta-d})$, while the leading branch has $O(r^2)$ corrections; for integer $\nu'$ a logarithm appears). At $\beta=d/2$, $K_0(z)\sim-\log(z/2)-\gamma$ gives the logarithmic divergence. For all $\beta$, the large-$r$ behavior follows from $K_\nu(z)\sim\sqrt{\pi/(2z)}e^{-z}$. Finally, taking $\mu\to0$ at fixed $r>0$ in (3.13) gives a finite nonzero limit only when $\beta<d/2$, yielding the stated pure power law; for $\beta\ge d/2$ the $k=0$ infrared behavior of $(k^2+\mu^2)^{-\beta}$ is nonintegrable and no massless pointwise kernel exists. $\square$

For $\beta>d/2$, $G_\beta(|\mathbf x-\mathbf y|)>0$ for every $\mathbf x\ne\mathbf y$. For $H>1/2$, $|t-s|^{2H-2}>0$ for every $t\ne s$, so the distribution (3.14) is a strictly positive function away from the diagonal $t=s$. For $H=1/2$, its temporal factor $\delta(t-s)$ restricts smeared covariance to equal times, and $G_\beta$ is still strictly positive at every nonzero spatial separation. To make the spacelike statement completely precise, choose nonnegative smooth temporal test functions $\varphi,\psi$ supported in a common time interval of diameter $<\Delta$ and spatial points with $|\mathbf x-\mathbf y|>\Delta$; then all pairs in the support of the smearing integral are spacelike, and the integrand is nonnegative and not identically zero (for $H>1/2$ because $|t-s|^{2H-2}>0$ a.e.; for $H=1/2$ because the temporal supports overlap or can be chosen to overlap, with $\int\varphi\psi>0$). Hence the smeared covariance is strictly positive across spacelike-separated regions. Under a boost, equal-time events at different spatial points acquire a nonvanishing time difference, so the covariance becomes $A^2C_H^{\rm time}(\Delta t')G_\beta(\Delta x')$; this is not a Lorentz scalar function of $(\Delta t')^2-(\Delta x')^2$. Hence no boost-invariant law is obtained. $\square$

## 4. Exact solution of the linearized TT wave equation with fractional colored noise

### Theorem 5 (Exact retarded mode covariance)

Let $d\ge1$, $H\in[1/2,1)$, $\beta\in\mathbb R$, $A>0$, $\mu>0$, and let $\xi_{\mathbf k}$ be the Gaussian source (2.8). Let $h_{\mathbf k}$ solve (2.10) with zero initial data and retarded solution (2.11).

1. *(Exactly solvable Markov endpoint $H=1/2$.)* For $H=1/2$ and all $k>0$, $t>0$,
   $$
   P_{\dot h}(k,t)=C_\beta(k)\sigma^2
   \left(\frac{t}{2}+\frac{\sin(2kt)}{4k}\right),
   \tag{4.1}
   $$
   $$
   P_h(k,t)=C_\beta(k)\sigma^2
   \left(\frac{t}{2k^2}-\frac{\sin(2kt)}{4k^3}\right),
   \tag{4.2}
   $$
   and therefore
   $$
   P_{\dot h}(k,t)+k^2P_h(k,t)=C_\beta(k)\sigma^2\,t
   \qquad\text{exactly}.
   \tag{4.3}
   $$
2. *(General $H\in(1/2,1)$.)* With $\gamma_H:=\sigma^2H(2H-1)$,
   $$
   P_{\dot h}(k,t)=C_\beta(k)\gamma_H\,I_c(k,t),
   \qquad
   k^2P_h(k,t)=C_\beta(k)\gamma_H\,I_s(k,t),
   \tag{4.4}
   $$
   where the absolutely convergent double integrals are
   $$
   I_c(k,t)=\int_0^t\!\!\int_0^t
   \cos k(t-s)\cos k(t-s')\,|s-s'|^{2H-2}\,ds\,ds',
   \tag{4.5}
   $$
   $$
   I_s(k,t)=\int_0^t\!\!\int_0^t
   \sin k(t-s)\sin k(t-s')\,|s-s'|^{2H-2}\,ds\,ds'.
   \tag{4.6}
   $$
   Equivalently, with $\tau$ integration,
   $$
   I_c(k,t)=\int_0^t\tau^{2H-2}
   \left[(t-\tau)\cos(k\tau)
   +\frac{\sin(2kt-k\tau)-\sin(k\tau)}{2k}\right]d\tau,
   \tag{4.7}
   $$
   $$
   I_s(k,t)=\int_0^t\tau^{2H-2}
   \left[(t-\tau)\cos(k\tau)
   -\frac{\sin(2kt-k\tau)-\sin(k\tau)}{2k}\right]d\tau.
   \tag{4.8}
   $$
3. *(Infrared/small-$k$ limits for $H\in(1/2,1)$.)* As $k\to0$ at fixed $t>0$,
   $$
   P_{\dot h}(k,t)\longrightarrow C_\beta(0)\sigma^2t^{2H},
   \tag{4.9}
   $$
   $$
   P_h(k,t)\longrightarrow C_\beta(0)\sigma^2\,\frac{t^{2H+2}}{2(H+1)},
   \qquad
   k^2P_h(k,t)\longrightarrow0.
   \tag{4.10}
   $$
4. *(Ultraviolet/high-$k$ asymptotics.)* For $H\in(1/2,1)$ and fixed $t>0$, as $k\to+\infty$,
   $$
   P_{\dot h}(k,t)=\frac12 C_\beta(k)S_H(k)\,t
   +O\!\left(C_\beta(k)k^{-2H}\right),
   \tag{4.11}
   $$
   $$
   k^2P_h(k,t)=\frac12 C_\beta(k)S_H(k)\,t
   +O\!\left(C_\beta(k)k^{-2H}\right),
   \tag{4.12}
   $$
   where $S_H(k)=\sigma^2\Gamma(1+2H)\sin(\pi H)\,k^{1-2H}$ is the spectral density (2.5) evaluated at frequency $k$. Consequently
   $$
   P_{\dot h}(k,t)+k^2P_h(k,t)
   =C_\beta(k)S_H(k)\,t+O\!\left(C_\beta(k)k^{-2H}\right).
   \tag{4.13}
   $$

#### Proof

**Part 1.** At $H=1/2$, the covariance is $C_\beta(k)\sigma^2\delta(t-s)$. Inserting (2.11) gives
$$
P_{\dot h}=C_\beta(k)\sigma^2\int_0^t\cos^2(k(t-s))\,ds
=C_\beta(k)\sigma^2\left(\frac t2+\frac{\sin(2kt)}{4k}\right),
$$
and
$$
P_h=C_\beta(k)\sigma^2\int_0^t\frac{\sin^2(k(t-s))}{k^2}\,ds
=C_\beta(k)\sigma^2\left(\frac t{2k^2}-\frac{\sin(2kt)}{4k^3}\right).
$$
Adding gives (4.3).

**Part 2.** At $H>1/2$, use (2.4) in the two integrals (2.11). Since $2H-2>-1$, the singularity $|s-s'|^{2H-2}$ is locally integrable, so (4.5)–(4.6) are absolutely convergent. To derive (4.7), put $u=t-s$, $v=t-s'$; by symmetry of the square,
$$
I_c=2\int_{0\le v\le u\le t}\cos(ku)\cos(kv)(u-v)^{2H-2}\,du\,dv.
$$
Set $\tau=u-v$ and integrate $v$ from $0$ to $t-\tau$:
$$
\int_0^{t-\tau}\cos(k(v+\tau))\cos(kv)\,dv
=\frac12\left[(t-\tau)\cos(k\tau)
+\frac{\sin(2kt-k\tau)-\sin(k\tau)}{2k}\right],
$$
using $\cos A\cos B=\frac12[\cos(A-B)+\cos(A+B)]$. Multiplying by $2\tau^{2H-2}$ and integrating $\tau\in[0,t]$ gives (4.7). Replacing $\cos$ by $\sin$ uses
$\sin A\sin B=\frac12[\cos(A-B)-\cos(A+B)]$ and gives (4.8).

**Part 3.** For $k\to0$, the kernels in (2.11) converge pointwise to $t-s$ and $1$, respectively, and the covariance is integrable, so dominated convergence in the double integrals gives
$$
P_{\dot h}(k,t)\to C_\beta(0)\int_0^t\int_0^t|s-s'|^{2H-2}\,ds\,ds'
=C_\beta(0)\sigma^2t^{2H},
$$
because $\int_0^t\int_0^t|s-s'|^{2H-2}dsds'=t^{2H}/[H(2H-1)]$ and $\gamma_H=\sigma^2H(2H-1)$. For the displacement,
$$
h_{\mathbf k}(t)\to\int_0^t(t-s)\xi_{\mathbf k}(s)\,ds
=\int_0^t B_H(s)\,ds
$$
in $L^2$ (integration by parts for the fBm increment), and
$$
\operatorname{Var}\left(\int_0^tB_H(s)\,ds\right)
=\int_0^t\!\!\int_0^t
\frac{\sigma^2}{2}\left(u^{2H}+v^{2H}-|u-v|^{2H}\right)du\,dv
=\frac{\sigma^2t^{2H+2}}{2(H+1)}.
$$
Thus (4.10) follows, and $k^2P_h\to0$.

**Part 4.** Fix $t>0$ and let $k\to\infty$. Write (4.7) as
$$
I_c=\int_0^t\tau^{2H-2}(t-\tau)\cos(k\tau)\,d\tau
+\frac{1}{2k}\int_0^t\tau^{2H-2}
\left[\sin(2kt-k\tau)-\sin(k\tau)\right]d\tau.
\tag{4.14}
$$
Let $\lambda:=2H-1\in(0,1)$, so $2H-2=\lambda-1$. The Fourier integral lemma (proved below) gives
$$
\int_0^t\tau^{\lambda-1}g(\tau)\cos(k\tau)\,d\tau
=g(0)\Gamma(\lambda)\cos\!\left(\frac{\pi\lambda}{2}\right)k^{-\lambda}
+O(k^{-\lambda-1})
\tag{4.15}
$$
when $g\in C^2[0,t]$ and $g(t)=0$ (the endpoint contribution cancels because $g(t)=0$; otherwise one keeps the usual $O(k^{-1})$ boundary terms). Applying this with $g(\tau)=t-\tau$, $g(0)=t$, and
$\cos(\pi\lambda/2)=\cos(\pi H-\pi/2)=\sin(\pi H)$, gives
$$
\int_0^t\tau^{2H-2}(t-\tau)\cos(k\tau)\,d\tau
=t\,\Gamma(2H-1)\sin(\pi H)\,k^{1-2H}+O(k^{-2H}).
\tag{4.16}
$$
The second term in (4.14) is $O(k^{-2H})$: each of the two oscillatory integrals
$\int_0^t\tau^{\lambda-1}\sin(k\tau)d\tau$ and
$\int_0^t\tau^{\lambda-1}\sin(2kt-k\tau)d\tau$ is $O(k^{-\lambda})$ by the same Fourier lemma (with $g\equiv1$), and division by $2k$ gives $O(k^{-\lambda-1})=O(k^{-2H})$. Therefore
$$
I_c(k,t)=t\,\Gamma(2H-1)\sin(\pi H)\,k^{1-2H}+O(k^{-2H}).
\tag{4.17}
$$
Multiplying by $C_\beta(k)\gamma_H$ and using
$\gamma_H\Gamma(2H-1)\sin(\pi H)
=\sigma^2H(2H-1)\Gamma(2H-1)\sin(\pi H)
=\sigma^2H\Gamma(2H)\sin(\pi H)
=\frac12\sigma^2\Gamma(1+2H)\sin(\pi H)$
gives (4.11). The argument for $I_s$ is identical: (4.8) has the same leading cosine term and the opposite sign in the $O(k^{-2H})$ boundary term, so (4.12) follows. Adding gives (4.13).

It remains to justify (4.15). Choose a smooth cutoff $\chi$ with $\chi=1$ on $[0,t/2]$ and $\chi=0$ in a neighborhood of $t$. The compactly supported singular integral $\int_0^t\tau^{\lambda-1}\chi(\tau)\cos(k\tau)d\tau$ has only the singularity at $\tau=0$; subtracting the constant $\chi(0)=1$ and integrating by parts on the region where $\chi$ varies gives
$$
\int_0^t\tau^{\lambda-1}\chi(\tau)\cos(k\tau)d\tau
=\int_0^\infty\tau^{\lambda-1}\cos(k\tau)d\tau+O(k^{-N})
=\Gamma(\lambda)\cos\!\left(\frac{\pi\lambda}{2}\right)k^{-\lambda}+O(k^{-N})
$$
for every $N$, using $\int_0^\infty\tau^{\lambda-1}\cos(k\tau)d\tau
=\Gamma(\lambda)\cos(\pi\lambda/2)k^{-\lambda}$ for $0<\lambda<1$ and the rapid decay of the Fourier transform of the smooth remainder (which vanishes near $t$). For the remainder $h(\tau):=g(\tau)-g(0)\chi(\tau)$, one has $h(\tau)=O(\tau)$ near $0$ and $h(t)=g(t)=0$ (and $h$ vanishes in a neighborhood of $t$ because $\chi=0$ there while $g(t)=0$ only at $t$; at the endpoint $t$, $h(t)=0$ removes the first integration-by-parts boundary term), so two integrations by parts give
$$
\int_0^t\tau^{\lambda-1}h(\tau)\cos(k\tau)d\tau=O(k^{-2}).
$$
Since $2H=\lambda+1<2$, $O(k^{-2})=O(k^{-\lambda-1})$. Combining the two pieces yields (4.15). This completes the proof. $\square$

**Remark 2 (interpretation of the regimes).** At fixed $t$, modes with $kt\ll1$ are superhorizon (the oscillator has not yet responded); their velocity variance approaches the fBm increment variance $\sigma^2t^{2H}$ and their displacement variance approaches the integrated-fBm variance. Modes with $kt\gg1$ are subhorizon/resonant; the variance grows linearly in $t$ with the noise power at the resonance frequency $k$, giving (4.11)–(4.13). These exact asymptotics are the only input needed for the UV thresholds of Theorem 6.

## 5. Sharp ultraviolet finiteness thresholds

### Theorem 6 (Finite strain variance and finite expected energy density)

Let $H\in[1/2,1)$, $\beta\in\mathbb R$, $A>0$, $\mu>0$, and consider the Gaussian TT response (2.10)–(2.12) with spectral weight (2.7).

1. *(Strain variance.)* For every $t>0$,
   $$
   \mathcal V_h(t):=\int_{\mathbb R^d}\frac{d^d k}{(2\pi)^d}\,P_h(k,t)
   \tag{5.1}
   $$
   is finite if and only if
   $$
   \beta+H>\frac{d-1}{2}.
   \tag{5.2}
   $$
2. *(Expected energy density.)* For every $t>0$, the expected TT energy density (2.13),
   $$
   \rho_{\rm GW}(t)=\frac{N_{\rm pol}}{32\pi G}
   \int_{\mathbb R^d}\frac{d^d k}{(2\pi)^d}
   \left[P_{\dot h}(k,t)+k^2P_h(k,t)\right],
   \tag{5.3}
   $$
   is finite if and only if
   $$
   \beta+H>\frac{d+1}{2}.
   \tag{5.4}
   $$
3. *(Borderline behavior.)* At equality $\beta+H=(d-1)/2$ the strain integral diverges logarithmically at $k=\infty$; at equality $\beta+H=(d+1)/2$ the energy-density integral diverges logarithmically. Below the thresholds the divergence is a power law, with integrands proportional to $k^{d-2H-2\beta-2}$ (strain) and $k^{d-2H-2\beta}$ (energy density) at large $k$.
4. *(Infrared safety.)* For every $H\in[1/2,1)$ and every $\beta\in\mathbb R$, the integrals in (5.1) and (5.3) converge at $k=0$.

#### Proof

The infrared statements follow from (4.9)–(4.10): near $k=0$, $P_h(k,t)$ has a finite limit and $k^2P_h(k,t)=O(k^2)$; the measure is $k^{d-1}dk$ with $d\ge1$, so $\int_0^1 k^{d-1}dk<\infty$ and $\int_0^1 k^{d+1}dk<\infty$. No small-$k$ divergence occurs, even though $S_H(k)\sim k^{1-2H}$ for $H>1/2$ diverges at $k=0$: the finite-time response has not reached its resonant stationary form at small $k$, and (4.9)–(4.10) are the correct limits.

At large $k$, use (4.11)–(4.12) for $H\in(1/2,1)$; at $H=1/2$, formulas (4.1)–(4.3) give the same asymptotics with the effective density $S_{1/2}(k)=\sigma^2$ (equivalently the limit $H\downarrow1/2$ of (2.5)). Since $C_\beta(k)=A^2(k^2+\mu^2)^{-\beta}=A^2k^{-2\beta}(1+O(k^{-2}))$ and $S_H(k)=\sigma^2\Gamma(1+2H)\sin(\pi H)k^{1-2H}$, we have
$$
P_h(k,t)\sim \frac12 A^2\sigma^2\Gamma(1+2H)\sin(\pi H)\,t\;
k^{-1-2\beta-2H},
\tag{5.4a}
$$
$$
P_{\dot h}(k,t)+k^2P_h(k,t)\sim
A^2\sigma^2\Gamma(1+2H)\sin(\pi H)\,t\;
k^{1-2\beta-2H}.
\tag{5.4b}
$$
Thus the strain integrand is asymptotic to a positive constant times
$k^{d-1}\cdot k^{-1-2\beta-2H}=k^{d-2-2\beta-2H}$, which is integrable at $+\infty$ iff $d-2-2\beta-2H<-1$, i.e. $\beta+H>(d-1)/2$; at equality the exponent is $-1$, giving logarithmic divergence. Similarly the energy-density integrand is proportional to
$k^{d-1}\cdot k^{1-2\beta-2H}=k^{d-2\beta-2H}$, integrable iff $d-2\beta-2H<-1$, i.e. $\beta+H>(d+1)/2$; at equality it is $k^{-1}$. The remainders $O(C_\beta(k)k^{-2H})$ produce integrands that are one power more decaying and do not change any threshold. Since all terms in the integrands are nonnegative for large $k$ (the leading coefficient is positive and the remainders are lower order), the divergence below threshold is genuine. This proves all four parts. $\square$

### Corollary 7 (Sharp four-dimensional phase diagram and white-noise no-go)

For $d=3$ (four-dimensional spacetime):
$$
\text{finite strain variance}\iff \beta+H>1,
\qquad
\text{finite expected energy density}\iff \beta+H>2,
\tag{5.5}
$$
for every $H\in[1/2,1)$. In particular:

- If the spatial noise is white ($\beta=0$), then for every $H\in[1/2,1)$ (and formally for every $H\in(0,1)$ by the positive spectral density (2.5)) both the strain variance and the expected energy density diverge in the ultraviolet: $H$ cannot exceed $1$, while $\beta+H>1$ already requires $H>1$ for strain and $\beta+H>2$ is even further. Thus temporal fractional noise alone cannot make a four-dimensional white-noise metric fluctuation finite.
- To obtain finite expected energy density in four dimensions with $H\in(0,1)$ one needs $\beta>2-H>1$; a strictly positive spatial smoothing exponent is mandatory.
- At the Markov endpoint $H=1/2$, the thresholds reduce in general $d$ to $\beta>d/2-1$ (strain) and $\beta>d/2$ (energy density); at $\beta=d/2$ the energy density diverges logarithmically.
- For $\beta+H$ strictly above both thresholds, the mean energy density is finite for every finite $t>0$; it is not claimed to be finite in the limit $t\to\infty$ without specifying an infrared normalization and a late-time prescription.

#### Proof

Set $d=3$ in Theorem 6. The statements about $\beta=0$ follow because $H<1$ and $\beta+H=H<1$. At $H=1/2$, (5.2) gives $\beta>d/2-1$ and (5.4) gives $\beta>d/2$; equality is the logarithmic borderline. The remaining points are immediate. $\square$

### Corollary 8 (Exact energy density at the Markov endpoint $H=1/2$)

For $H=1/2$ and $\beta>d/2$,
$$
\int_{\mathbb R^d}\frac{d^d k}{(2\pi)^d}C_\beta(k)
=\frac{2\pi^{d/2}A^2}{(2\pi)^d\Gamma(d/2)}
\int_0^\infty\frac{k^{d-1}\,dk}{(k^2+\mu^2)^\beta}.
\tag{5.6}
$$
For $\beta>d/2$,
$$
\int_0^\infty\frac{k^{d-1}\,dk}{(k^2+\mu^2)^\beta}
=\frac12\mu^{d-2\beta}\,
B\!\left(\frac d2,\beta-\frac d2\right),
\tag{5.7}
$$
where $B$ is the Euler beta function. Using (4.3) and (2.13), the expected energy density at $H=1/2$ is therefore exactly
$$
\rho_{\rm GW}(t)
=\frac{N_{\rm pol}}{32\pi G}\,
\frac{2\pi^{d/2}A^2\sigma^2t}{(2\pi)^d\Gamma(d/2)}
\cdot
\frac12\mu^{d-2\beta}
B\!\left(\frac d2,\beta-\frac d2\right),
\tag{5.8}
$$
valid for $\beta>d/2$ (and diverging logarithmically at $\beta=d/2$). In particular it grows exactly linearly in time at this Markov endpoint.

#### Proof

Equation (4.3) gives $P_{\dot h}+k^2P_h=C_\beta(k)\sigma^2t$. Insert in (5.3), use the spherical measure $d^dk=2\pi^{d/2}k^{d-1}dk/\Gamma(d/2)$, and evaluate the beta integral by the substitution $x=k^2/\mu^2$:
$$
\int_0^\infty k^{d-1}(k^2+\mu^2)^{-\beta}dk
=\frac12\mu^{d-2\beta}\int_0^\infty x^{d/2-1}(1+x)^{-\beta}dx
=\frac12\mu^{d-2\beta}B\!\left(\frac d2,\beta-\frac d2\right).
$$
This is finite precisely when $\beta>d/2$, matching Corollary 7. $\square$

### Corollary 9 (Counterexamples to naive fractional regularization)

The following are immediate counterexamples to common informal claims:

1. **Counterexample 9.1: direct fBm metric is not a metric.** For every $H\in(0,1)$ and every nonzero smooth tensor profile $e_{\mu\nu}$, the field (3.2) has no classical Levi-Civita connection almost surely (Theorem 2). In particular one cannot insert a fractional-Brownian time dependence directly into a metric and then compute an Einstein tensor classically.
2. **Counterexample 9.2: white spatial noise in 4D fails for every Hurst index.** With $\beta=0$ and $d=3$, no $H\in[1/2,1)$ makes either (5.1) or (5.3) finite (and the formal $H<1/2$ power counting fails as well). Thus increasing or decreasing the Hurst memory cannot by itself regularize a spatially white fractional-time metric noise.
3. **Counterexample 9.3: the Markov value $H=1/2$ is not a covariance cure.** Although $H=1/2$ gives independent time increments and the closed forms (4.1)–(4.3), the spatial kernel at $H=1/2$ is still $G_\beta$, strictly positive at every $r>0$ for $\beta>3/2$; the preferred foliation and smeared spacelike correlations of Proposition 4 remain.
4. **Counterexample 9.4: nonlinear time reparametrization is not a symmetry.** Proposition 3 gives explicit defect: if $\phi$ is not affine, the transformed covariance $|\phi(t)-\phi(s)|^{2H}$ cannot equal a constant times $|t-s|^{2H}$ for all $t,s$, so fractional-Brownian stochastic laws cannot be transported arbitrarily between cosmic, conformal or other slicings.

## 6. Verification, limitations, and open points

### 6.1 Computational verification

The script `verification/verify_fractional_noise.py` and its saved output `verification/verification_output.txt` check:

- the Mandelbrot–Van Ness kernel covariance and normalization to relative error $<10^{-15}$ for $H=0.6,0.75,0.8$;
- the adjacent-increment covariance identity (3.1) and its sign change at $H=1/2$;
- the Fourier/cosine-transform coefficient in (2.5) to relative error $<10^{-6}$ (and to machine precision for larger $H$);
- equality of the double integrals (4.5)–(4.6) and the one-dimensional formulas (4.7)–(4.8) to $<10^{-8}$ for several $(H,k,t)$;
- the high-momentum asymptotic coefficients (4.11)–(4.13): ratios to the leading terms approach $1$ and the remainders times $k^{2H}$ remain bounded as $k$ increases to $400$;
- the exact $H=1/2$ formulas (4.1)–(4.3) and the equipartition sum;
- the small-$k$ limits (4.9)–(4.10);
- the Bessel kernel formula (3.13) against direct radial Fourier integration for several $(d,\beta)$, strict positivity of $K_\nu$ on $r>0$, the finite small-$r$ limit $G_\beta(0)$ in (3.13a)–(3.13b) for $\beta>d/2$, and the power-law small-$r$ behavior for $0<\beta<d/2$;
- the threshold exponents and borderline logarithmic cases in Theorem 6;
- the dyadic variance exponent (3.9), which is negative for all $H\in(0,1)$;
- the non-affine reparametrization defect of Proposition 3.

All checks pass (`ALL CHECKS PASSED` in the saved output).

### 6.2 What is established and what is not

**Established.** The results are exact statements within the explicitly defined stochastic model: the fBm covariance and spectral identities, the regularity no-go for a direct fBm metric, the affine-only time covariance, the nonlocal spatial kernel and preferred-foliation obstruction, the exact retarded mode covariances, and the sharp UV thresholds for strain variance and mean TT energy density. The $H=1/2$ and $H\in(1/2,1)$ formulas cover the full range $H\in[1/2,1)$ where the time-domain integrals are ordinary or white-noise integrals.

**Not established / caveats.** (i) The model (2.8)–(2.9) is a Gaussian stochastic probe in flat space with a preferred time; it is not a generally covariant completion of general relativity, nor a quantum theory of gravity. (ii) For $H<1/2$ the time covariance is distributional with negative values; the spectral density (2.5) is still positive and the ultraviolet power counting suggests the same threshold, but a detailed $L^2$ construction requires a regularization/renormalization of the noise and is left open. (iii) We computed the expectation of the quadratic energy density; finiteness of its variance (fourth moments) and nonlinear backreaction are not analyzed. (iv) The spatial kernel formula and strict positivity were stated for $\beta>d/2$ where the field is an ordinary function; for smaller $\beta$ the kernel is distributional and the causal-support statement should be read at the level of the spectral measure and mode integrands. (v) Curved-background generalizations (FLRW expansion, Schwarzschild perturbations) are expected to replace $\ddot h+k^2h=\xi$ by a damped/curved mode equation and to modify late-time exponents; they are not derived here and are not claimed.

### 6.3 Open points

1. **Construct the $H<1/2$ noise rigorously** as a distributional Gaussian process (e.g. via a spectral cutoff) and determine whether the UV thresholds of Theorem 6 remain unchanged under all renormalizations of the quadratic energy density.
2. **Curved-background mode response.** Repeat the exact calculation on flat FLRW (conformal time versus cosmic time) and on static black-hole backgrounds; determine whether the preferred-foliation covariance obstruction can be removed by a stochastic time change, and classify the resulting late-time power laws.
3. **Fourth moments and stochastic backreaction.** Compute $\operatorname{Var}(\rho_{\rm GW}(t))$ for the Gaussian response and analyze whether the finite-mean regime also has finite fluctuations; compare with the stochastic-gravity framework [6].
4. **Lorentz-covariant stochastic alternatives.** Classify positive-definite noise kernels on Minkowski space that are supported in the causal cone (or whose symmetrized kernel is) and determine whether any nonlocal fractional kernel can be both Lorentz-covariant and causal; the spatial positivity result of Proposition 4 rules out the factorized ansatz used here.
5. **Non-Gaussian fractional stable noise.** Replace fGn by an isotropic $\alpha$-stable Lévy noise; the jump kernel has heavy tails and infinite propagation speed, and one should derive sharp conditions under which the resulting TT energy density is finite and whether any causal support can be recovered.
