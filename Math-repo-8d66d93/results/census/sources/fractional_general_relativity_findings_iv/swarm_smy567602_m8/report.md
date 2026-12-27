# Distributional construction, exact response thresholds and renormalization obstruction for fractional Gaussian noise with Hurst index \(H<\tfrac12\)

**Member:** `m8` (swarm `smy567602`, direction `d8`)  
**Status:** one self-contained theorem package closing the \(H<1/2\) open point of Part VIII of the fractional-GR findings volume. No literature-priority claim is made.

---

## 0. Result in one paragraph

Part VIII of the findings volume defined fractional Gaussian noise \(\xi_H=\dot B_H\) by the positive spectral density
\[
S_H(\omega)=\sigma^2\Gamma(1+2H)\sin(\pi H)\,|\omega|^{1-2H},\qquad 0<H<1,
\tag{0.1}
\]
proved exact retarded mode covariances and sharp ultraviolet thresholds for \(H\in[1/2,1)\), and left open the distributional construction and the renormalization behaviour for \(H<1/2\). We settle that open point. For every \(H\in(0,1/2)\), putting
\[
p:=1-2H\in(0,1),\qquad c_H:=\Gamma(1+2H)\sin(\pi H)>0,
\]
we prove:

1. **Construction and sharp regularity.** The sharp-cutoff processes \(\xi_{H,\Lambda}\) converge to a centered Gaussian random tempered distribution \(\xi_H\in\mathcal S'(\mathbb R)\) of **exact distribution order one** (not a random Radon measure) and exact Sobolev regularity
   \[
   \xi_H\in H^{-r}(\mathbb R)\quad\text{a.s.}\iff r>1-H,
   \]
   with explicit variance and derivative-variance formulas and the distributional covariance kernel
   \[
   C_H(\tau)=\sigma^2H(2H-1)\,\mathrm{Fp}\,|\tau|^{2H-2}.
   \]
2. **Unchanged ultraviolet thresholds.** The retarded mode covariances \(P_h(k,t)\), \(P_{\dot h}(k,t)\) exist for every fixed \(k>0,t>0\) as absolutely convergent spectral integrals and are independent of the ultraviolet cutoff scheme. As \(k\to\infty\),
   \[
   P_{\dot h}(k,t)=\frac12 C_\beta(k)S_H(k)\,t+O\!\big(C_\beta(k)k^{-2H}(1+\log(2+kt))\big),
   \]
   \[
   k^2P_h(k,t)=\frac12 C_\beta(k)S_H(k)\,t+O\!\big(C_\beta(k)k^{-2H}(1+\log(2+kt))\big),
   \]
   so the strain variance is finite iff
   \[
   \beta+H>\frac{d-1}{2},
   \qquad\text{and the mean TT energy density is finite iff}\qquad
   \beta+H>\frac{d+1}{2}.
   \tag{0.2}
   \]
   These are exactly the thresholds of Theorem 6 of Part VIII, now extended from \(H\in[1/2,1)\) to **all** \(H\in(0,1)\) (with logarithmic divergence at equality). In four dimensions this is the same phase diagram \(\beta+H>1\) (strain) and \(\beta+H>2\) (energy), and white spatial noise \(\beta=0\) fails both for every \(H\in(0,1)\).
3. **Renormalization obstruction.** For the sharp-cutoff energy density \(\rho_\Lambda(t)\) and \(\nu:=d+1-2\beta-2H\ge0\),
   \[
   \rho_\Lambda(t)\sim K_d\,t\,\frac{\Lambda^\nu}{\nu}\quad(\nu>0),
   \qquad
   \rho_\Lambda(t)\sim K_d\,t\log\Lambda\quad(\nu=0),
   \tag{0.3}
   \]
   with the explicit positive constant
   \[
   K_d:=\frac{N_{\rm pol}}{32\pi G}\,\frac{\omega_{d-1}}{(2\pi)^d}\,A^2c_H\sigma^2>0,
   \qquad
   \omega_{d-1}:=\frac{2\pi^{d/2}}{\Gamma(d/2)}.
   \]
   Hence, below threshold, the divergence is strictly **linear in \(t\)**; no subtraction independent of \(t\) (in particular no local or stationary counterterm on the flat background, and no counterterm built from the stationary noise kernel) can make the renormalized energy density converge at two distinct times. Every positive quadratic energy functional has the same threshold. Only a nonlocal, time-dependent subtraction tied to the switch-on time \(t=0\) could cancel (0.3).

---

## 1. Inherited definitions and conventions

We use exactly the conventions of Part VIII (`fractional_general_relativity_findings.tex`, §VIII.2) and of the archived report `smy3iinmw/m3/report.md`. They are repeated here only to fix notation; they are **not** re-proved as new results.

Spacetime is \(D=d+1\) dimensional Minkowski space with signature \((-,+,\dots,+)\), spatial Fourier transform
\[
h(t,\mathbf x)=\int_{\mathbb R^d}\frac{d^dk}{(2\pi)^d}\,h_{\mathbf k}(t)e^{i\mathbf k\cdot\mathbf x},
\qquad
h_{\mathbf k}=\int_{\mathbb R^d}d^dx\,h(t,\mathbf x)e^{-i\mathbf k\cdot\mathbf x},
\qquad k=|\mathbf k|.
\]
Temporal stationarity uses
\[
\widehat f(\omega)=\int_{\mathbb R}f(t)e^{-i\omega t}dt,\qquad
f(t)=\frac{1}{2\pi}\int_{\mathbb R}\widehat f(\omega)e^{i\omega t}d\omega .
\]
A centered stationary generalized process with spectral density \(S(\omega)\ge0\) has covariance
\[
C(\tau)=\frac{1}{2\pi}\int_{\mathbb R}S(\omega)e^{i\omega\tau}d\omega
=\frac{1}{2\pi}\int_{\mathbb R}S(\omega)\cos(\omega\tau)\,d\omega .
\tag{1.1}
\]
Part VIII's spectral density is (0.1). For \(H<1/2\) the function \(S_H\) is not integrable at infinity: \(p:=1-2H\in(0,1)\) and \(S_H(\omega)\sim|\omega|^p\). This is the source of all new features below.

The spatial spectral weight, the mode equation and the energy density are Part VIII's (2.7), (2.9), (2.13):
\[
C_\beta(k)=A^2(k^2+\mu^2)^{-\beta},\qquad A>0,\ \mu>0,\ \beta\in\mathbb R,
\tag{1.2}
\]
\[
\ddot h_{\mathbf k}(t)+k^2h_{\mathbf k}(t)=\xi_{\mathbf k}(t),
\qquad h_{\mathbf k}(0)=\dot h_{\mathbf k}(0)=0,
\tag{1.3}
\]
with retarded solution
\[
h_{\mathbf k}(t)=\int_0^t\frac{\sin k(t-s)}{k}\,\xi_{\mathbf k}(s)\,ds,
\qquad
\dot h_{\mathbf k}(t)=\int_0^t\cos k(t-s)\,\xi_{\mathbf k}(s)\,ds.
\tag{1.4}
\]
For a stationary source of temporal covariance \(C_H\),
\[
P_h(k,t):=\mathbb E|h_{\mathbf k}(t)|^2,\qquad
P_{\dot h}(k,t):=\mathbb E|\dot h_{\mathbf k}(t)|^2,
\tag{1.5}
\]
and the expected TT energy density is
\[
\rho_{\rm GW}(t)=\frac{N_{\rm pol}}{32\pi G}\int_{\mathbb R^d}\frac{d^dk}{(2\pi)^d}
\left[P_{\dot h}(k,t)+k^2P_h(k,t)\right].
\tag{1.6}
\]
In \(D=4\), \(d=3\), \(N_{\rm pol}=2\).

For \(H<1/2\) we will define \(P_h,P_{\dot h}\) directly by the limits of (1.4) with cutoff noise; Section 3 shows that the resulting spectral integrals converge absolutely and are canonical.

---

## 2. Theorem 1: the \(H<1/2\) process as a random distribution of order one

### Theorem 1

Let \(H\in(0,1/2)\), \(p:=1-2H\in(0,1)\), \(c_H:=\Gamma(1+2H)\sin(\pi H)>0\), \(\sigma>0\). For \(\Lambda>0\) define
\[
S_{H,\Lambda}(\omega):=c_H\sigma^2|\omega|^p\,\mathbf 1_{\{|\omega|\le\Lambda\}},
\tag{2.1}
\]
and let \(\xi_{H,\Lambda}\) be the centered stationary real Gaussian process with spectral density \(S_{H,\Lambda}\) and covariance
\[
C_{H,\Lambda}(\tau)=\frac{1}{2\pi}\int_{-\Lambda}^{\Lambda}S_H(\omega)e^{i\omega\tau}d\omega
=\frac{c_H\sigma^2}{\pi}\int_0^\Lambda \omega^p\cos(\omega\tau)\,d\omega.
\tag{2.2}
\]

Then:

**(a) Cutoff moments.** For every integer \(m\ge0\),
\[
\operatorname{Var}\big(\xi_{H,\Lambda}^{(m)}(t)\big)
=\frac{c_H\sigma^2}{2\pi}\frac{\Lambda^{2m+2-2H}}{m+1-H}
=\frac{\sigma^2\Gamma(1+2H)\sin(\pi H)}{2\pi(m+1-H)}\Lambda^{2m+2-2H}.
\tag{2.3}
\]
In particular the pointwise variance diverges as \(\Lambda^{2-2H}\) when \(\Lambda\to\infty\).

**(b) Distributional limit.** For every \(\varphi\in\mathcal S(\mathbb R)\),
\[
\operatorname{Var}\big(\xi_{H,\Lambda}(\varphi)\big)
=\frac{1}{2\pi}\int_{-\Lambda}^{\Lambda}S_H(\omega)|\widehat\varphi(\omega)|^2d\omega
\ \longrightarrow\
B(\varphi,\varphi):=\frac{1}{2\pi}\int_{\mathbb R}S_H(\omega)|\widehat\varphi(\omega)|^2d\omega<\infty
\tag{2.4}
\]
and the limiting Hermitian form
\[
B(\varphi,\psi)=\frac{1}{2\pi}\int_{\mathbb R}S_H(\omega)\overline{\widehat\varphi(\omega)}\,\widehat\psi(\omega)\,d\omega
\tag{2.5}
\]
is continuous on \(\mathcal S(\mathbb R)\). Consequently there is a centered Gaussian random tempered distribution \(\xi_H\in\mathcal S'(\mathbb R)\) with covariance (2.5). The cutoffs converge to it in \(L^2(\Omega)\) on every test function, in law in \(\mathcal S'(\mathbb R)\), and in \(L^2(\Omega;H^{-r})\) whenever \(r>1-H\).

**(c) Sharp Sobolev regularity.** With
\[
\|u\|_{H^{-r}}^2:=\frac{1}{2\pi}\int_{\mathbb R}(1+\omega^2)^{-r}|\widehat u(\omega)|^2d\omega,
\]
one has, for every \(r>1-H\),
\[
\mathbb E\|\xi_H\|_{H^{-r}}^2
=\frac{c_H\sigma^2}{2\pi}\,
B_{\rm beta}\!\left(1-H,\,r-1+H\right)
=\frac{c_H\sigma^2}{2\pi}\frac{\Gamma(1-H)\Gamma(r-1+H)}{\Gamma(r)}<\infty,
\tag{2.6}
\]
while at the borderline
\[
\mathbb E\|\xi_{H,\Lambda}\|_{H^{-(1-H)}}^2
\sim \frac{c_H\sigma^2}{\pi}\,\log\Lambda\ \to\infty.
\tag{2.7}
\]
Thus \(\xi_H\in H^{-r}\) a.s. iff \(r>1-H\); in particular \(\xi_H\notin H^{-(1-H)}\) a.s.

**(d) Covariance kernel and distribution order.** As a tempered distribution,
\[
C_H(\tau)=\sigma^2H(2H-1)\,\mathrm{Fp}\,|\tau|^{2H-2},
\tag{2.8}
\]
where \(\mathrm{Fp}\) is the analytic continuation of \(|\tau|^\lambda\) at \(\lambda=2H-2\in(-2,-1)\): for \(\varphi\in C_c^1(\mathbb R)\),
\[
\langle \mathrm{Fp}|\tau|^\lambda,\varphi\rangle
=\int_{|\tau|\le1}|\tau|^\lambda(\varphi(\tau)-\varphi(0))\,d\tau
+\int_{|\tau|>1}|\tau|^\lambda\varphi(\tau)\,d\tau
+\frac{2\varphi(0)}{\lambda+1}.
\tag{2.9}
\]
In particular \(C_H(\tau)<0\) as a function for \(\tau\ne0\), and \(\xi_H\) has distribution order exactly one: it acts continuously on \(C_c^1(\mathbb R)\) but is not a random Radon measure (its covariance kernel is not locally integrable at \(\tau=0\)).

**(e) Gaussian test functions.** For \(\varphi_\tau(t):=e^{-t^2/(2\tau^2)}\) and every \(\tau>0\),
\[
\mathbb E\big[\xi_H(\varphi_\tau)^2\big]
=c_H\sigma^2\Gamma(1-H)\,\tau^{2H}.
\tag{2.10}
\]
At \(H=1/2\), \(c_{1/2}=1\) and (2.10) reduces to the white-noise value \(\sigma^2\tau\sqrt\pi=\sigma^2\int\varphi_\tau^2\).

### Proof of Theorem 1

**(a)** Since \(S_{H,\Lambda}\in L^1(\mathbb R)\) is even and nonnegative, Bochner's theorem gives a centered stationary real Gaussian process with covariance (2.2). Its spectral moments are finite because the spectrum is compactly supported. Differentiating the stationary process \(m\) times multiplies the spectral density by \(\omega^{2m}\), hence
\[
\operatorname{Var}\big(\xi_{H,\Lambda}^{(m)}\big)
=\frac{1}{2\pi}\int_{-\Lambda}^{\Lambda}\omega^{2m}S_H(\omega)\,d\omega
=\frac{c_H\sigma^2}{\pi}\int_0^\Lambda\omega^{2m+p}d\omega,
\]
which gives (2.3). The divergence statement is immediate because \(2-2H>0\).

**(b)** Let \(\varphi\in\mathcal S(\mathbb R)\). Since \(\widehat\varphi\in\mathcal S(\mathbb R)\) and \(p\in(0,1)\),
\[
\int_{\mathbb R}|\omega|^p|\widehat\varphi(\omega)|^2d\omega<\infty:
\]
near \(\omega=0\) the integrand is \(O(|\omega|^p)\) with \(p>-1\), and at infinity it is rapidly decreasing. This proves (2.4) and finiteness of \(B(\varphi,\varphi)\). The same integral gives the Hermitian form (2.5). If \(\varphi_j\to\varphi\) in \(\mathcal S\), then \(\widehat\varphi_j\to\widehat\varphi\) in \(\mathcal S\), and choosing a Schwartz seminorm bound \(|\widehat\varphi_j(\omega)|\le C(1+|\omega|)^{-2}\) gives the integrable majorant \(C(1+|\omega|)^{p-4}\); dominated convergence yields continuity of \(B\) on \(\mathcal S(\mathbb R)\).

By the Bochner--Minlos theorem on the nuclear space \(\mathcal S(\mathbb R)\), there is a centered Gaussian probability measure on \(\mathcal S'(\mathbb R)\) with characteristic functional \(\varphi\mapsto e^{-\frac12 B(\varphi,\varphi)}\); its coordinate process is \(\xi_H\). Uniqueness of Gaussian laws from the covariance gives uniqueness of \(\xi_H\).

For the joint cutoff convergence, define for \(\Lambda,\Lambda'>0\)
\[
B_{\Lambda,\Lambda'}(\varphi,\psi)
:=\frac{1}{2\pi}\int_{|\omega|\le\min(\Lambda,\Lambda')}S_H(\omega)\overline{\widehat\varphi(\omega)}\widehat\psi(\omega)\,d\omega .
\]
This is a positive semidefinite Hermitian kernel, so the Kolmogorov consistency theorem gives a single centered Gaussian family \((\xi_{H,\Lambda})_{\Lambda>0}\) together with \(\xi_H\) having these covariances. Then (2.4) gives
\[
\mathbb E|\xi_{H,\Lambda}(\varphi)-\xi_H(\varphi)|^2
=B(\varphi,\varphi)-B_{\Lambda,\Lambda}(\varphi,\varphi)\longrightarrow0.
\]
Thus \(\xi_{H,\Lambda}(\varphi)\to\xi_H(\varphi)\) in \(L^2(\Omega)\) for every test function, hence all finite-dimensional distributions converge; together with the existence of the limiting \(\mathcal S'\) measure this gives convergence in law in \(\mathcal S'(\mathbb R)\) (Lévy continuity theorem on \(\mathcal S'\)).

For the Sobolev convergence, use the standard Gaussian Hilbert-space identity for a stationary generalized process with spectral density \(S\):
\[
\mathbb E\|T\|_{H^{-r}}^2=\frac{1}{2\pi}\int_{\mathbb R}(1+\omega^2)^{-r}S(\omega)\,d\omega.
\tag{2.11}
\]
For the difference \(\xi_{H,\Lambda}-\xi_{H,\Lambda'}\) the spectral density is \(|S_{H,\Lambda}-S_{H,\Lambda'}|\), so (2.11) shows that this difference is Cauchy in \(L^2(\Omega;H^{-r})\) precisely when the integral in (2.6) converges. This proves convergence in \(L^2(\Omega;H^{-r})\) for \(r>1-H\) and identifies the limit with \(\xi_H\) by covariance uniqueness.

**(c)** Formula (2.6) follows from (2.11) and the beta integral:
\[
\frac{c_H\sigma^2}{2\pi}\int_{\mathbb R}|\omega|^p(1+\omega^2)^{-r}d\omega
=\frac{c_H\sigma^2}{\pi}\int_0^\infty \omega^p(1+\omega^2)^{-r}d\omega,
\]
and, with \(u=\omega^2\),
\[
\int_0^\infty \omega^p(1+\omega^2)^{-r}d\omega
=\frac12 B_{\rm beta}\!\left(\frac{p+1}{2},r-\frac{p+1}{2}\right)
=\frac12 B_{\rm beta}(1-H,r-1+H).
\]
The \(p\)-integral at infinity behaves as \(\omega^{p-2r}\), which is integrable iff \(2r-p>1\), i.e. \(r>(p+1)/2=1-H\). At \(r=1-H\), the integrand behaves as \(c_H\sigma^2|\omega|^{-1}/(2\pi)\), giving (2.7). The `only if' part of the a.s. Sobolev statement is the standard Gaussian 0--1 dichotomy: a centered Gaussian random distribution belongs a.s. to a Hilbert subspace \(H^{-r}\) iff its covariance operator is trace class on that space, which is equivalent to the finiteness in (2.6) (equivalently to the sum of squared Gaussian coefficients converging). At \(r=1-H\) this sum diverges, so \(\xi_H\notin H^{-(1-H)}\) a.s.

**(d)** We have (1.1) with \(S_H(\omega)=c_H\sigma^2|\omega|^p\). Using the Fourier cosine integral (first for \(0<\mu<1\) and then by analytic continuation to \(\mu=p+1\in(1,2)\))
\[
\int_0^\infty \omega^p\cos(\omega\tau)\,d\omega
=\Gamma(p+1)\cos\!\left(\frac{\pi(p+1)}2\right)|\tau|^{-p-1},
\]
we obtain for \(\tau\ne0\)
\[
C_H(\tau)=\frac{c_H\sigma^2}{\pi}\Gamma(2-2H)\cos(\pi(1-H))|\tau|^{2H-2}.
\]
Since \(\cos(\pi(1-H))=-\cos(\pi H)\), the coefficient is
\[
-\frac{\sigma^2}{\pi}\Gamma(1+2H)\Gamma(2-2H)\sin(\pi H)\cos(\pi H)
=-\frac{\sigma^2}{2\pi}\Gamma(1+2H)\Gamma(2-2H)\sin(2\pi H).
\]
Using \(\Gamma(2-2H)=(1-2H)\Gamma(1-2H)\), \(\Gamma(1+2H)=2H\Gamma(2H)\) and \(\Gamma(2H)\Gamma(1-2H)=\pi/\sin(2\pi H)\) gives exactly \(\sigma^2H(2H-1)\). The value at \(\tau=0\) and the singular part are fixed by analytic continuation in \(\lambda=2H-2\); the analytic continuation of \(\int|\tau|^\lambda\varphi(\tau)d\tau\) from \(\Re\lambda>-1\) to \(-2<\lambda<-1\) is given by (2.9) because
\[
\int_{|\tau|\le1}|\tau|^\lambda\varphi(\tau)d\tau
=\varphi(0)\frac{2}{\lambda+1}
+\int_{|\tau|\le1}|\tau|^\lambda(\varphi(\tau)-\varphi(0))d\tau
\]
for \(\lambda>-1\), and the last integral continues holomorphically through \(\lambda=-1\) to \(\lambda>-2\). This proves (2.8)--(2.9). Since \(H(2H-1)<0\) for \(0<H<1/2\), the function \(\tau\mapsto C_H(\tau)\) is negative away from \(0\).

For the order statement, if \(\varphi\in C_c^1(\mathbb R)\), integration by parts gives \(|\widehat\varphi(\omega)|\le C_\varphi(1+|\omega|)^{-1}\); hence
\[
B(\varphi,\varphi)\le C\int_{\mathbb R}|\omega|^p(1+|\omega|)^{-2}d\omega<\infty
\]
because \(p<1\). Therefore \(\xi_H\) acts continuously on \(C_c^1(\mathbb R)\) (order at most one). To see that it is not of order zero (not a random Radon measure), fix a nonzero smooth \(\rho\in C_c^\infty(\mathbb R)\) and put \(\varphi_n(t):=\cos(nt)\rho(t)\). Then \(\|\varphi_n\|_\infty\le\|\rho\|_\infty\) independent of \(n\), while
\[
\widehat\varphi_n(\omega)=\frac12\big(\widehat\rho(\omega-n)+\widehat\rho(\omega+n)\big).
\]
Substituting in (2.4) and using \(|\omega|^p\approx n^p\) on the two peaks near \(\pm n\) gives
\[
B(\varphi_n,\varphi_n)
=\frac{c_H\sigma^2}{2}n^p\|\rho\|_{L^2}^2\,(1+o(1))\longrightarrow\infty .
\tag{2.12}
\]
A finite positive measure covariance on a compact interval would give \(B(\varphi,\varphi)\le C\|\varphi\|_\infty^2\); (2.12) contradicts this. Thus the order is exactly one. Equivalently, \(C_H(\tau)\sim|\tau|^{2H-2}\) with \(2H-2<-1\) is not locally integrable at the diagonal.

**(e)** For \(\varphi_\tau(t)=e^{-t^2/(2\tau^2)}\), \(\widehat\varphi_\tau(\omega)=\tau\sqrt{2\pi}e^{-\tau^2\omega^2/2}\), hence
\[
\mathbb E|\xi_H(\varphi_\tau)|^2
=\frac{c_H\sigma^2}{2\pi}\int_{\mathbb R}|\omega|^p\,2\pi\tau^2e^{-\tau^2\omega^2}d\omega
=2c_H\sigma^2\tau^2\int_0^\infty \omega^p e^{-\tau^2\omega^2}d\omega .
\]
Using \(\int_0^\infty\omega^pe^{-a\omega^2}d\omega=\frac12\Gamma((p+1)/2)a^{-(p+1)/2}\) with \(a=\tau^2\), and \((p+1)/2=1-H\), gives (2.10). The \(H=1/2\) reduction is immediate. \(\square\)

### Remark 1 (fractional derivative interpretation)

Since \(S_H(\omega)=c_H\sigma^2|\omega|^{2\alpha}\) with \(\alpha:=1/2-H\in(0,1/2)\), the covariance operator of \(\xi_H\) on \(\mathcal S(\mathbb R)\) is \(c_H\sigma^2(-\Delta_t)^\alpha\), where \((-\Delta_t)^\alpha\) is the one-dimensional fractional Laplacian with Fourier symbol \(|\omega|^{2\alpha}\). Thus \(\xi_H\) is a fractional derivative of order \(2\alpha=1-2H\) (in the covariance sense) of white noise; the cutoff construction above avoids any undefined product of distributions.

---

## 3. Theorem 2: exact mode response and sharp thresholds for \(H<1/2\)

For \(k>0,t>0\) and \(\omega\in\mathbb R\), define
\[
E_t(a):=\int_0^t e^{ia\tau}d\tau=\frac{e^{iat}-1}{ia},\qquad E_t(0)=t,
\tag{3.1}
\]
and
\[
K_c(\omega;k,t):=\int_0^t\cos(k\tau)e^{-i\omega\tau}d\tau
=\frac12\big[E_t(k-\omega)+E_t(-k-\omega)\big],
\tag{3.2}
\]
\[
K_s(\omega;k,t):=\int_0^t\frac{\sin(k\tau)}{k}e^{-i\omega\tau}d\tau
=\frac{1}{2ik}\big[E_t(k-\omega)-E_t(-k-\omega)\big].
\tag{3.3}
\]
Define the cutoff mode covariances
\[
P_{\dot h}(k,t;\Lambda):=\frac{C_\beta(k)}{2\pi}\int_{-\Lambda}^{\Lambda}S_H(\omega)|K_c(\omega;k,t)|^2d\omega,
\tag{3.4}
\]
\[
P_h(k,t;\Lambda):=\frac{C_\beta(k)}{2\pi}\int_{-\Lambda}^{\Lambda}S_H(\omega)|K_s(\omega;k,t)|^2d\omega.
\tag{3.5}
\]

### Lemma 2.1 (absolute convergence and exact identities)

For every \(H\in(0,1/2)\), \(k>0\), \(t>0\), the integrals (3.4)--(3.5) converge absolutely as \(\Lambda\to\infty\). Their limits \(P_{\dot h}(k,t)\), \(P_h(k,t)\) are finite, nonnegative, and independent of any ultraviolet cutoff multiplier \(m_\Lambda(\omega)\) with \(0\le m_\Lambda\le1\), \(m_\Lambda(\omega)\to1\) pointwise. Moreover:
\[
|K_c(\omega;k,t)|^2+k^2|K_s(\omega;k,t)|^2
=\frac12\left(|E_t(k-\omega)|^2+|E_t(k+\omega)|^2\right),
\tag{3.6}
\]
\[
\int_{\mathbb R}|E_t(a)|^2\,da=2\pi t,
\tag{3.7}
\]
and
\[
P_{\dot h}(k,t)+k^2P_h(k,t)
=\frac{C_\beta(k)c_H\sigma^2}{4\pi}\int_{\mathbb R}|\omega|^p
\Big(|E_t(k-\omega)|^2+|E_t(k+\omega)|^2\Big)d\omega.
\tag{3.8}
\]

### Proof

Since \(|E_t(a)|\le\min(t,2/|a|)\), for large \(|\omega|\) we have \(|K_c(\omega;k,t)|^2\le C_{k,t}\omega^{-2}\) and \(|K_s(\omega;k,t)|^2\le C_{k,t}\omega^{-2}\). Because \(p<1\), \(|\omega|^p\omega^{-2}=\omega^{p-2}\) is integrable at infinity; near \(\omega=0\), \(|\omega|^p\) is integrable because \(p>-1\). This proves absolute convergence and allows dominated convergence for any cutoff multiplier. The identity (3.6) is the parallelogram identity:
\[
|E_++E_-|^2+|E_+-E_-|^2=2(|E_+|^2+|E_-|^2),
\]
after multiplying \(K_s\) by \(k\) and using (3.2)--(3.3). For (3.7),
\[
\int_{\mathbb R}|E_t(a)|^2da=4\int_{\mathbb R}\frac{\sin^2(at/2)}{a^2}da
=4\cdot\frac{\pi t}{2}=2\pi t.
\]
Finally (3.8) follows by inserting (3.6) into (3.4)--(3.5). \(\square\)

### Lemma 2.2 (large-\(k\) asymptotics)

Fix \(H\in(0,1/2)\), write \(p=1-2H\in(0,1)\), and fix \(t>0\). With \(C_\beta(k)\) as in (1.2),
\[
P_{\dot h}(k,t)=\frac12 C_\beta(k)S_H(k)\,t
+O\!\left(C_\beta(k)\,k^{-2H}(1+\log(2+kt))\right),
\tag{3.9}
\]
\[
P_h(k,t)=\frac{1}{2k^2}C_\beta(k)S_H(k)\,t
+O\!\left(C_\beta(k)\,k^{-2H-2}(1+\log(2+kt))\right),
\tag{3.10}
\]
as \(k\to\infty\), where \(S_H(k)=c_H\sigma^2 k^p\). In particular
\[
P_{\dot h}(k,t)+k^2P_h(k,t)
=C_\beta(k)S_H(k)\,t
+O\!\left(C_\beta(k)\,k^{-2H}(1+\log(2+kt))\right).
\tag{3.11}
\]

### Proof

Put \(W(\omega):=|\omega|^p\), \(E_+:=E_t(k-\omega)\), \(E_-:=E_t(-k-\omega)\). By (3.2)--(3.3), \(K_c=\frac12(E_++E_-)\), \(kK_s=\frac{1}{2i}(E_+-E_-)\), so
\[
\int_{\mathbb R}W|K_c|^2
=\frac14\int_{\mathbb R}W\left(|E_+|^2+|E_-|^2+2\Re(E_+\overline{E_-})\right)d\omega,
\]
\[
k^2\int_{\mathbb R}W|K_s|^2
=\frac14\int_{\mathbb R}W\left(|E_+|^2+|E_-|^2-2\Re(E_+\overline{E_-})\right)d\omega.
\]
We show that for each sign,
\[
\int_{\mathbb R}W(\omega)|E_t(k-\omega)|^2d\omega
=2\pi t\,k^p+O\!\left(k^{p-1}(1+\log(2+kt))\right),
\tag{3.12}
\]
and that the same holds with \(k+\omega\), while the cross term is \(O(k^{p-1}(1+\log(2+kt)))\).

Set \(a=k-\omega\). Then
\[
\int_{\mathbb R}W(\omega)|E_t(k-\omega)|^2d\omega
=\int_{\mathbb R}W(k-a)|E_t(a)|^2da.
\]
Split \(|a|\le k/2\) and \(|a|>k/2\). On \(|a|\le k/2\), \(W(k-a)-W(k)=O(k^{p-1}|a|)\), and using
\[
|E_t(a)|^2=4\frac{\sin^2(at/2)}{a^2}\le \min\left(t^2,\frac{4}{a^2}\right)
\]
gives
\[
\int_{|a|\le k/2}|W(k-a)-W(k)|\,|E_t(a)|^2da
=O\!\left(k^{p-1}\int_0^{k/2}|a|\min(t^2,4/a^2)\,da\right)
=O\!\left(k^{p-1}(1+\log(2+kt))\right).
\]
On \(|a|>k/2\), \(|W(k-a)|\le C(|a|^p+k^p)\); using \(|E_t(a)|^2\le4/a^2\),
\[
\int_{|a|>k/2}(|a|^p+k^p)|E_t(a)|^2da
\le C\int_{k/2}^\infty (a^{p-2}+k^pa^{-2})da
=O(k^{p-1}),
\]
because \(p<1\). Since \(\int_{\mathbb R}|E_t(a)|^2da=2\pi t\) by (3.7), (3.12) follows. The same computation applies to \(W(k+a)\). For the cross term, change variable \(a=k-\omega\):
\[
\left|\int_{\mathbb R}W(\omega)E_t(k-\omega)\overline{E_t(-k-\omega)}d\omega\right|
=\left|\int_{\mathbb R}W(k-a)E_t(a)\overline{E_t(a-2k)}da\right|.
\]
For \(|a|\le k\), \(|E_t(a-2k)|\le 2/(2k-|a|)\le4/k\), so the contribution is bounded by
\[
\frac4k\int_{|a|\le k}(k^p+|a|^p)|E_t(a)|\,da
=O\!\left(k^{p-1}(1+\log(2+kt))\right),
\]
using \(|E_t(a)|\le\min(t,2/|a|)\). The region \(|a|>k\) is controlled symmetrically near \(\omega=-k\) and gives the same bound. Combining these estimates with (3.4)--(3.5) yields (3.9)--(3.11). \(\square\)

### Theorem 2

Let \(H\in(0,1/2)\), \(d\ge1\), \(\beta\in\mathbb R\), \(A>0\), \(\mu>0\), \(\sigma>0\).

1. **Canonical finite-time mode covariances.** For every \(k>0,t>0\), the limits \(P_{\dot h}(k,t),P_h(k,t)\) of (3.4)--(3.5) are finite and are the \(L^2(\Omega)\)-limits of the cutoff mode responses. In particular they are independent of the ultraviolet regularization.
2. **Strain variance.** For every \(t>0\),
   \[
   \mathcal V_h(t):=\int_{\mathbb R^d}\frac{d^dk}{(2\pi)^d}\,P_h(k,t)<\infty
   \quad\Longleftrightarrow\quad
   \beta+H>\frac{d-1}{2}.
   \tag{3.13}
   \]
3. **Expected TT energy density.** For every \(t>0\),
   \[
   \rho_{\rm GW}(t)<\infty
   \quad\Longleftrightarrow\quad
   \beta+H>\frac{d+1}{2}.
   \tag{3.14}
   \]
4. **Sharp borderlines.** At equality in (3.13) the strain integral diverges logarithmically at \(k=\infty\); at equality in (3.14) the energy integral diverges logarithmically. Below threshold the divergence is power-law with integrands asymptotic to positive constants times
   \[
   k^{d-2-2\beta-2H}\quad\text{(strain)},\qquad
   k^{d-2\beta-2H}\quad\text{(energy)}.
   \]
5. **Infrared safety.** For every \(H\in(0,1/2)\) and every \(\beta\in\mathbb R\), the integrals in (3.13)--(3.14) converge at \(k=0\).
6. **Fixed-cutoff integrability.** For every finite \(\Lambda>0\) and \(t>0\), the cutoff strain integral is finite for \(\beta>(d-4)/2\) and the cutoff energy integral is finite for \(\beta>(d-2)/2\) (and they diverge at \(k=\infty\) for smaller \(\beta\) by averaging over a period \(2\pi/t\) of the oscillatory factors).

### Proof

Parts 1 and the large-\(k\) asymptotics are Lemma 2.1 and Lemma 2.2. For (3.13)--(3.14), note first that near \(k=0\) the kernels are uniformly bounded:
\[
|K_c(\omega;k,t)|\le \int_0^t|\cos(k\tau)|d\tau\le t,\qquad
|K_s(\omega;k,t)|\le\int_0^t\frac{|\sin(k\tau)|}{k}d\tau\le \int_0^t\tau d\tau=\frac{t^2}{2},
\]
and also \(|K_c|\le C/\omega\), \(|K_s|\le C/\omega\) for large \(\omega\). Hence \(P_{\dot h}(k,t)\) and \(P_h(k,t)\) are bounded above by \(C C_\beta(k)\) uniformly for \(0<k\le1\). Since \(C_\beta(k)=A^2(k^2+\mu^2)^{-\beta}\) is bounded near \(k=0\) for every \(\beta\in\mathbb R\), and the radial measure is \(k^{d-1}dk\) with \(d\ge1\), both integrals converge at \(k=0\).

At large \(k\), (3.9)--(3.11) give
\[
P_h(k,t)\sim \frac12 A^2c_H\sigma^2 t\,k^{-1-2\beta-2H},
\tag{3.15}
\]
\[
P_{\dot h}(k,t)+k^2P_h(k,t)\sim A^2c_H\sigma^2 t\,k^{1-2\beta-2H}.
\tag{3.16}
\]
The leading coefficients are strictly positive. Multiplying by the radial measure \(k^{d-1}dk\), the strain integrand is asymptotic to a positive constant times \(k^{d-2-2\beta-2H}\), which is integrable at infinity iff \(d-2-2\beta-2H<-1\), i.e. \(\beta+H>(d-1)/2\). At equality it is \(k^{-1}\), giving logarithmic divergence; below threshold the exponent is \(>-1\), giving power-law divergence. Similarly the energy integrand is asymptotic to a positive constant times \(k^{d-2\beta-2H}\), integrable iff \(\beta+H>(d+1)/2\), with logarithm at equality. The remainders in (3.9)--(3.11) give one extra power of \(k^{-1}\) (up to a logarithm) and do not affect any threshold or the positivity of the leading term for large \(k\). This proves parts 2--4.

Part 5 was proved above. For part 6, use the exact identity (3.8). For \(k\ge2\Lambda\) we have \(|k\pm\omega|\ge k-\Lambda\ge k/2\) for \(|\omega|\le\Lambda\), hence \(|E_t(k\pm\omega)|^2\le16/k^2\); therefore
\[
P_{\dot h}(k,t;\Lambda)+k^2P_h(k,t;\Lambda)
\le C C_\beta(k)\Big(\int_{-\Lambda}^{\Lambda}|\omega|^p d\omega\Big)k^{-2}
=C'C_\beta(k)\Lambda^{p+1}k^{-2}.
\]
The corresponding \(k\)-integral converges at infinity iff \(\int^\infty k^{d-3-2\beta}dk<\infty\), i.e. \(\beta>(d-2)/2\); the finite range \(0<k<2\Lambda\) is harmless because \(C_\beta\) is continuous on compact intervals. Similarly, \(P_h(k,t;\Lambda)\le C' C_\beta(k)\Lambda^{p+1}k^{-4}\), whose \(k\)-integral converges iff \(\beta>(d-4)/2\). This gives the asserted fixed-cutoff finiteness. Conversely, if \(\beta\le(d-2)/2\) or \(\beta\le(d-4)/2\) respectively, averaging the nonnegative oscillatory factors in (3.8) over a period \(2\pi/t\) in \(k\) gives lower bounds proportional to \(C_\beta(k)\Lambda^{p+1}k^{-2}\) (energy) and \(C_\beta(k)\Lambda^{p+1}k^{-4}\) (strain) for all large \(k\), and integrating over dyadic blocks in \(k\) gives divergence of the respective \(k\)-integrals. \(\square\)

### Corollary 2.3 (complete \(H\in(0,1)\) phase diagram)

Combining Theorem 2 with Theorem 6 of Part VIII (which covers \(H\in[1/2,1)\)) gives, for **every** \(H\in(0,1)\) and every \(d\ge1\),
\[
\mathcal V_h(t)<\infty\iff \beta+H>\frac{d-1}{2},\qquad
\rho_{\rm GW}(t)<\infty\iff \beta+H>\frac{d+1}{2}.
\tag{3.17}
\]
In four dimensions (\(d=3\)) this is
\[
\text{finite strain variance}\iff \beta+H>1,\qquad
\text{finite energy density}\iff \beta+H>2,
\]
for all \(H\in(0,1)\). In particular spatially white noise \(\beta=0\) fails both for every \(H\in(0,1)\); a strictly positive spatial smoothing \(\beta>2-H>1\) is necessary in four dimensions for finite mean energy density.

---

## 4. Theorem 3: cutoff energy asymptotics and the renormalization obstruction

Let \(\rho_\Lambda(t)\) be the sharp-cutoff version of (1.6):
\[
\rho_\Lambda(t):=\frac{N_{\rm pol}}{32\pi G}\int_{\mathbb R^d}\frac{d^dk}{(2\pi)^d}
\left[P_{\dot h}(k,t;\Lambda)+k^2P_h(k,t;\Lambda)\right].
\tag{4.1}
\]
By Lemma 2.1 the integrand is nonnegative and increasing in \(\Lambda\), so \(\rho_\Lambda(t)\uparrow\rho_{\rm GW}(t)\) by monotone convergence. For \(\beta>(d-2)/2\) each \(\rho_\Lambda(t)\) is finite by Theorem 2(6).

### Lemma 4.1 (radial resonance asymptotic)

Fix \(d\ge1\), \(H\in(0,1/2)\), \(p=1-2H\), \(t>0\), \(A>0\), \(\mu>0\), and suppose
\[
\frac{d-2}{2}<\beta<\frac{d+1}{2}.
\tag{4.2}
\]
Define
\[
J_{\rm res}(\omega):=\int_0^\infty k^{d-1}dk\,C_\beta(k)|E_t(k-\omega)|^2,\qquad \omega>0,
\tag{4.3}
\]
\[
J_{\rm non}(\omega):=\int_0^\infty k^{d-1}dk\,C_\beta(k)|E_t(k+\omega)|^2,\qquad \omega>0.
\tag{4.4}
\]
Then, as \(\omega\to+\infty\),
\[
J_{\rm res}(\omega)=2\pi t A^2\omega^{d-1-2\beta}
\left(1+O\!\left(\frac{1+\log(2+\omega t)}{\omega}\right)\right),
\tag{4.5}
\]
\[
J_{\rm non}(\omega)=O\!\left(\omega^{d-2-2\beta}+\omega^{-2}\right)
=o\!\left(\omega^{d-1-2\beta}\right).
\tag{4.6}
\]

### Proof

Set \(a=k-\omega\), \(k=\omega+a\). Then
\[
J_{\rm res}(\omega)=\int_{-\omega}^{\infty}(\omega+a)^{d-1}C_\beta(\omega+a)|E_t(a)|^2da.
\]
On \(|a|\le\omega/2\),
\[
(\omega+a)^{d-1}C_\beta(\omega+a)
=A^2\omega^{d-1-2\beta}\left(1+O\!\left(\frac{|a|}{\omega}+\frac{\mu^2}{\omega^2}\right)\right).
\]
Using (3.7) and \(\int|a|\,|E_t(a)|^2da=O(1+\log(2+\omega t))\), the main region contributes
\[
2\pi t A^2\omega^{d-1-2\beta}
+O\!\left(A^2\omega^{d-2-2\beta}(1+\log(2+\omega t))\right).
\]
For \(|a|>\omega/2\), note that \(k=\omega+a\ge0\). The part \(-\omega\le a\le-\omega/2\) has \(|E_t(a)|^2\le4/\omega^2\) and
\[
\int_0^{\omega/2}k^{d-1}C_\beta(k)dk=O(\omega^{\max(0,d-2\beta)}),
\]
hence contributes \(O(\omega^{-2}+\omega^{d-2-2\beta})\). The part \(a\ge\omega/2\) uses \(C_\beta(k)\le Ck^{-2\beta}\) and \(|E_t(a)|^2\le4/a^2\):
\[
\int_{\omega/2}^\infty a^{d-1-2\beta}\frac4{a^2}da
=O(\omega^{d-2-2\beta}),
\]
which converges because \(\beta>(d-2)/2\). This proves (4.5).

For \(J_{\rm non}\), use \(|E_t(k+\omega)|^2\le4/(k+\omega)^2\). Splitting at \(k=\omega\),
\[
J_{\rm non}(\omega)\le 4\int_0^\omega k^{d-1}C_\beta(k)\frac{dk}{\omega^2}
+4\int_\omega^\infty k^{d-1}C_\beta(k)\frac{dk}{k^2}.
\]
The first term is \(O(\omega^{-2}+\omega^{d-2-2\beta})\). The second is
\[
\int_\omega^\infty k^{d-3-2\beta}dk=O(\omega^{d-2-2\beta})
\]
because \(d-3-2\beta<-1\) is exactly \(\beta>(d-2)/2\). Since \(\beta<(d+1)/2\), both error terms are \(o(\omega^{d-1-2\beta})\); this gives (4.6). \(\square\)

### Theorem 3 (cutoff energy asymptotics and no-go)

Let \(H\in(0,1/2)\), \(\beta>(d-2)/2\), and suppose \(\beta+H\le(d+1)/2\). Put
\[
\nu:=d+1-2\beta-2H\ge0,
\qquad
K_d:=\frac{N_{\rm pol}}{32\pi G}\,\frac{\omega_{d-1}}{(2\pi)^d}\,A^2c_H\sigma^2>0,
\tag{4.7}
\]
with \(\omega_{d-1}=2\pi^{d/2}/\Gamma(d/2)\). Then for every \(t>0\), as \(\Lambda\to\infty\):
\[
\rho_\Lambda(t)=
\begin{cases}
K_d\,t\,\dfrac{\Lambda^\nu}{\nu}\,(1+o(1)), & \nu>0,\\[1.2ex]
K_d\,t\,\log\Lambda\,(1+o(1)), & \nu=0.
\end{cases}
\tag{4.8}
\]
If \(\nu<0\) (i.e. \(\beta+H>(d+1)/2\)), then \(\rho_\Lambda(t)\to\rho_{\rm GW}(t)<\infty\).

Consequences:

1. **Linear-in-\(t\) divergence.** For any \(t_1,t_2>0\),
   \[
   \lim_{\Lambda\to\infty}\frac{\rho_\Lambda(t_1)}{\rho_\Lambda(t_2)}
   =\frac{t_1}{t_2}
   \qquad(\nu\ge0).
   \tag{4.9}
   \]
   In particular, for \(t_1\ne t_2\),
   \[
   \rho_\Lambda(t_1)-\rho_\Lambda(t_2)
   =K_d(t_1-t_2)\Phi_\nu(\Lambda)(1+o(1)),
   \tag{4.10}
   \]
   where \(\Phi_\nu(\Lambda)=\Lambda^\nu/\nu\) for \(\nu>0\) and \(\Phi_0(\Lambda)=\log\Lambda\).

2. **No local or stationary subtraction can restore finiteness.** Let \(c_\Lambda\) be any subtraction independent of \(t\) (this includes every local counterterm built from the flat background metric and every term built from the stationary noise covariance, since the flat background and the noise law are time-translation invariant). If \(\nu\ge0\), there are no two distinct \(t_1,t_2>0\) such that both \(\rho_\Lambda(t_1)-c_\Lambda\) and \(\rho_\Lambda(t_2)-c_\Lambda\) converge to finite limits as \(\Lambda\to\infty\). Indeed, their difference would converge while (4.10) diverges. Thus the threshold \(\beta+H>(d+1)/2\) of Theorem 2 is **invariant under all such renormalizations**.

3. **Positive quadratic energy functionals.** For any \(\alpha,\gamma\ge0\) with \(\alpha+\gamma>0\), the quadratic functional with mode density \(\alpha P_{\dot h}+\gamma k^2P_h\) has large-\(k\) leading term
   \[
   \frac{\alpha+\gamma}{2}\,C_\beta(k)S_H(k)\,t
   \]
   and therefore exactly the same finiteness threshold \(\beta+H>(d+1)/2\). Lowering the threshold requires \(\alpha+\gamma=0\), i.e. an indefinite (non-positive) energy functional.

4. **Only nonlocal time-dependent subtraction could cancel.** A subtraction depending explicitly on the switch-on time \(t\), such as \(c_\Lambda(t)=tK_d\Phi_\nu(\Lambda)\), is not a local covariant counterterm on the flat background; it is tied to the initial condition \(h_{\mathbf k}(0)=\dot h_{\mathbf k}(0)=0\) at \(t=0\). The statement above is that no local or stationary renormalization can replace the threshold.

### Proof of Theorem 3

By (3.8) and (4.1),
\[
\rho_\Lambda(t)=\frac{N_{\rm pol}}{32\pi G}\frac{\omega_{d-1}}{(2\pi)^d}
\int_0^\infty k^{d-1}dk\,C_\beta(k)\,
\frac{c_H\sigma^2}{4\pi}\int_{-\Lambda}^{\Lambda}|\omega|^p
\Big(|E_t(k-\omega)|^2+|E_t(k+\omega)|^2\Big)d\omega .
\]
All integrands are nonnegative, so Tonelli allows interchanging the \(k\) and \(\omega\) integrals. For \(\omega>0\) the term \(|E_t(k-\omega)|^2\) is resonant near \(k=\omega\) and \(|E_t(k+\omega)|^2\) is nonresonant; for \(\omega<0\) the roles are interchanged. Remembering the radial measure \(\omega_{d-1}k^{d-1}dk\) (the factor \(\omega_{d-1}/(2\pi)^d\) is already displayed), we obtain
\[
\rho_\Lambda(t)=\frac{N_{\rm pol}}{32\pi G}\frac{\omega_{d-1}}{(2\pi)^d}
\frac{c_H\sigma^2}{4\pi}\,
2\int_0^\Lambda \omega^p\big(J_{\rm res}(\omega)+J_{\rm non}(\omega)\big)d\omega .
\tag{4.11}
\]
By Lemma 4.1, the bracket equals
\[
2\pi t A^2\omega^{d-1-2\beta}
\left(1+O\!\left(\frac{1+\log(2+\omega t)}{\omega}\right)\right)
+O(\omega^{d-2-2\beta}+\omega^{-2}).
\]
Multiplying by \(\omega^p\), the leading exponent is
\[
p+d-1-2\beta=\nu-1.
\]
The error terms have exponents \(\nu-2\) (times a logarithm) and \(p-2\); both are integrable at infinity relative to the leading term on \(1\le\omega\le\Lambda\) because \(\nu\ge0\) and the resulting error integral is \(O(1)\) for \(\nu\le1\) or \(O(\Lambda^{\nu-1}\log\Lambda)\) for \(\nu>1\), hence \(o(\Lambda^\nu)\) (and \(O(1)=o(\log\Lambda)\) when \(\nu=0\)). The lower end \(0\le\omega\le1\) contributes an \(O(1)\) constant (finite because the integrands are continuous and integrable near zero). Therefore
\[
2\int_0^\Lambda\omega^p\big(J_{\rm res}+J_{\rm non}\big)d\omega
=
4\pi t A^2\left[
\begin{cases}
\Lambda^\nu/\nu+o(\Lambda^\nu),&\nu>0,\\
\log\Lambda+o(\log\Lambda),&\nu=0,
\end{cases}
\right].
\]
Multiplying by \(\dfrac{N_{\rm pol}}{32\pi G}\dfrac{\omega_{d-1}}{(2\pi)^d}\dfrac{c_H\sigma^2}{4\pi}\) gives (4.8) with \(K_d\) as defined. The \(\nu<0\) case follows because then the integrand \(\omega^{\nu-1}\) is integrable at infinity and all errors are integrable. This proves (4.8) and (4.9)--(4.10). The remaining consequences were explained in the statement. \(\square\)

### Remark 2 (why the divergence is secular)

In (4.8) the divergent coefficient is proportional to \(t\), not constant. This is the resonance phenomenon already visible in (3.11): for \(k\gg t^{-1}\) the oscillator is driven at its own frequency \(k\), and the mode variance grows linearly in time with the noise power at \(k\). An ultraviolet divergence in a quantity that grows linearly in \(t\) cannot be canceled by a time-translation-invariant local counterterm on a stationary flat background. This is the precise sense in which the threshold is renormalization-invariant.

### Remark 3 (cutoff-shape dependence of the coefficient)

For a smooth cutoff multiplier \(m(\omega/\Lambda)\) the leading exponent and the linear-in-\(t\) structure are unchanged; the numerical coefficient in front of \(t\Lambda^\nu\) becomes proportional to \(\nu\int_0^\infty u^{\nu-1}m(u)\,du\) (while for the sharp cutoff it is \(1\)). Thus the theorem's no-go conclusions are cutoff-shape independent, although the displayed constant \(K_d\) in (4.7) is specific to the sharp cutoff.

---

## 5. Deterministic verification

The script `verify.py` (saved output in `verify_output.txt`) is deterministic and uses only fixed grids and quadrature. It checks:

1. the gamma-function identity converting the Fourier coefficient to \(\sigma^2H(2H-1)\), positivity of \(c_H\), and the white-noise endpoint \(H=1/2\);
2. the cutoff variance and derivative-variance formulas (2.3), including their exact \(\Lambda\)-doubling exponents, to relative error \(<10^{-60}\);
3. the Gaussian test-function variance (2.10) and monotone cutoff convergence for several \(H\);
4. the Sobolev-norm formula (2.6) and the logarithmic borderline growth (2.7);
5. the finite-part covariance (2.8)--(2.9) against the Fourier representation;
6. the non-measure growth (2.12);
7. the exact kernel identities (3.6)--(3.7);
8. the large-\(k\) asymptotics (3.9)--(3.11) via numerical evaluation of \(J_c,J_s\) for \(H=0.10,0.25,0.45\) and \(k=40,80,160\);
9. the radial resonance asymptotics (4.5)--(4.6) in \(d=3\) and \(d=1\);
10. the threshold algebra (3.13)--(3.14) and the four-dimensional phase diagram;
11. positivity/monotonicity of the cutoff energy integrand and the explicit constant \(K_d\) in (4.7).

The saved output ends with `ALL CHECKS PASSED`.

---

## 6. Scope, limitations, and what is not claimed

- **This report treats Gaussian fractional Brownian noise with \(H\in(0,1/2)\) only.** The range \(H\in[1/2,1)\), including white noise at \(H=1/2\), is Part VIII and is used only as consistency check and as the complementary half of (3.17); it is not re-proved.
- **The model is the flat-space Gaussian stochastic probe of Part VIII** with a preferred time and mode equation (1.3). No curved-background generalization (FLRW, Schwarzschild), no nonlinear backreaction and no generally covariant completion are claimed.
- **Only second moments (strain variance and mean TT energy density) are analyzed.** Fourth moments \(\operatorname{Var}(\rho_{\rm GW})\) are outside the scope of this report (they are an active exclusion of this swarm).
- **The renormalization no-go is for local or stationary subtractions on the flat background**, i.e. subtractions independent of \(t\). Arbitrary time-dependent, nonlocal subtractions tied to the switch-on time \(t=0\) can of course cancel the leading divergence at the price of not being local covariant counterterms; this is stated explicitly in Theorem 3(4).
- **No claim is made about \(\alpha\)-stable Lévy noise, non-Gaussian noise, causal Lorentz-covariant noise kernels, or the \(H\ge1\) frontier.**
- **No literature-priority claim is made.** All classical inputs (fBm/fGn covariance, Bochner's theorem, Bochner--Minlos, Fourier cosine integrals, beta/gamma identities) are standard; the archived Part VIII and `smy3iinmw/m3` report supply the model and the \(H\ge1/2\) thresholds.

---

## 7. Summary of new formulas

For convenience, the main new formulas proved above are:
\[
\boxed{\operatorname{Var}\big(\xi_{H,\Lambda}^{(m)}\big)
=\frac{\sigma^2\Gamma(1+2H)\sin(\pi H)}{2\pi(m+1-H)}\Lambda^{2m+2-2H}}
\tag{7.1}
\]
\[
\boxed{C_H(\tau)=\sigma^2H(2H-1)\,\mathrm{Fp}\,|\tau|^{2H-2}}
\tag{7.2}
\]
\[
\boxed{\xi_H\in H^{-r}(\mathbb R)\text{ a.s.}\iff r>1-H}
\tag{7.3}
\]
\[
\boxed{\mathbb E\big[\xi_H(\varphi_\tau)^2\big]
=c_H\sigma^2\Gamma(1-H)\tau^{2H}}
\tag{7.4}
\]
\[
\boxed{P_{\dot h}+k^2P_h
=\frac{C_\beta(k)c_H\sigma^2}{4\pi}\int_{\mathbb R}|\omega|^p
\big(|E_t(k-\omega)|^2+|E_t(k+\omega)|^2\big)d\omega}
\tag{7.5}
\]
\[
\boxed{P_{\dot h}(k,t),\,k^2P_h(k,t)
=\frac12 C_\beta(k)c_H\sigma^2 t\,k^{1-2H}+o\!\big(C_\beta(k)k^{1-2H}\big)}
\tag{7.6}
\]
\[
\boxed{\mathcal V_h(t)<\infty\iff \beta+H>\frac{d-1}{2},\qquad
\rho_{\rm GW}(t)<\infty\iff \beta+H>\frac{d+1}{2}\quad(0<H<1)}
\tag{7.7}
\]
\[
\boxed{\rho_\Lambda(t)\sim K_d\,t\,\Phi_\nu(\Lambda),\qquad
\nu=d+1-2\beta-2H\ge0,\quad
K_d=\frac{N_{\rm pol}}{32\pi G}\frac{\omega_{d-1}}{(2\pi)^d}A^2c_H\sigma^2.}
\tag{7.8}
\]
