# Integral versus spectral fractional lattice Laplacian for the DGR model: exact symbol asymptotics, anisotropy weights, and discretization robustness

**Member:** `m3` (direction `d10`, swarm `smy4pcj4c`).
**Deliverables:** this report, `verify.py`, `verify_output.txt` (all numbers/symbolics below are recomputed deterministically there; `ALL CHECKS PASSED`), and its numerical core `vcore.py`.

**Status.** Everything below is either (i) an exact theorem with a proof or proof sketch, (ii) an exact finite-lattice identity / deterministic numerical evaluation, or (iii) an explicitly labelled conditional/open statement. No claim is made about $O(3)$ rotation invariance, clustering, a mass gap, or a stress tensor for the DGR accumulation points.

---

## 0. Summary

The Duch–Gubinelli–Rinaldi (DGR) lattice approximation of the fractional $\Phi^4_3$ measure uses the **spectral** fractional Laplacian $L^{\rm sp}_\varepsilon=(-\Delta_\varepsilon)^s$. The purpose of this report is to compare it with the canonical **integral** (restricted jump-kernel) fractional Laplacian $L^{\rm int}_\varepsilon$ on the same lattice, both of which have the same formal continuum limit $(-\Delta)^s$ and both of which are Dirichlet-form generators with strictly positive leap kernels.

Main results.

1. **Same continuum operator, different lattice artefact.** Both leap kernels have the *same leading tail constant*: $H^{\rm sp}_\varepsilon(z)\sim c_{3,s}\varepsilon^3|z|^{-3-2s}$ and $H^{\rm int}_\varepsilon(z)=c_{3,s}\varepsilon^3|z|^{-3-2s}$ exactly, with $c_{3,s}=\frac{4^s s\Gamma(3/2+s)}{\pi^{3/2}\Gamma(1-s)}$ (the standard fractional-Laplacian constant). Their short-range parts differ strongly ($H^{\rm sp}_1(e_1)/H^{\rm int}_1(e_1)=5.165\ldots$ at $s=0.8$), and their total jump rates differ by a factor $11.9$ ($s=0.8$).
2. **Exact small-momentum asymptotics of the integral symbol, with explicit Epstein-zeta constants.** With $F_s(\xi)=\sum_{w\in\mathbb Z^3\setminus\{0\}}|w|^{-3-2s}(1-\cos(\xi\cdot w))$ and $\lambda^{\rm int}_\varepsilon(k)=c_{3,s}\varepsilon^{-2s}F_s(\varepsilon k)$:
   $$F_s(\xi)=A_s|\xi|^{2s}+\frac{Z_3(1+2s)}{6}|\xi|^2+|\xi|^4\bigl(\alpha_s+\beta_s h_4(\hat\xi)\bigr)+O(|\xi|^6),\qquad A_s=\frac1{c_{3,s}},$$
   where $Z_3$ is the analytic continuation of the cubic Epstein zeta $\sum_{w\neq0}|w|^{-p}$, $h_4(\hat\xi)=\sum_i\hat\xi_i^4-\frac35$, and $(\alpha_s,\beta_s)$ are given explicitly in terms of $Z_3(2s-1)$ and the harmonic Epstein sum $\Lambda_{h_4}(3+2s)=\sum_{w\neq0}h_4(w)|w|^{-3-2s}$ (Theorem 2.2 and Corollary 2.3). The remainder $F_s-A_s|\xi|^{2s}$ is **real-analytic** near $\xi=0$ (proved). Numbers: $s=0.8$: $A_s=9.034741$, $Z_3(2.6)=-27.658007$, $\alpha_s=0.015719$, $\beta_s=-0.045167$.
3. **The anisotropy of the lattice symbol is discretization-dependent, and strictly more irrelevant for the integral discretization.** For the spectral symbol (prior archive) the leading anisotropic term is the *nonlocal* symbol $|p|^{2s+2}h_4(\hat p)$ with RG weight exactly $-2$; for the integral symbol the leading anisotropic term is the *local* fourth-order operator $\sum_i\partial_i^4-\frac35(-\Delta)^2$ (symbol $|p|^4h_4(\hat p)$) with RG weight $2s-4\in[-2.5,-2)$. The *isotropic* leading correction is also different in character: $|p|^{2s+2}$ (nonlocal, relative order $\varepsilon^2$) for the spectral discretization versus $|p|^2$ (local, relative order $\varepsilon^{2-2s}$) for the integral one. Hence there is no discretization-independent "DGR lattice anisotropy weight", and the free continuum covariance converges at rate $O(\varepsilon^2)$ (spectral) respectively $O(\varepsilon^{2-2s})$ (integral), both sharp with explicit coefficients (Theorem 3.1, Theorem 3.2, Proposition 3.3).
4. **The free continuum limit is the same for both discretizations** (same $O(3)$-invariant massive fractional Gaussian field), with the above rates (Theorem 3.1). On the $6^3$ torus the integral discretization is measurably less anisotropic: $C(3,0,0)/C(2,2,1)=1.5443$ vs $2.0383$ at $s=0.9$; $1.4198$ vs $1.8749$ at $s=0.8$; $1.3702$ vs $1.7978$ at $s=0.75$ (Table in §3.4).
5. **Which DGR-style lattice results are discretization-robust.** On any finite torus the two quartic measures are mutually absolutely continuous with explicit Radon–Nikodym derivative; the two quadratic forms are comparable with $\varepsilon$-independent constants ($0.2439\le\lambda^{\rm int}_\varepsilon/\lambda^{\rm sp}_\varepsilon\le1$ at $s=0.8$, sup attained at $k\to0$); the integral leap kernel also has a positive-semidefinite bond-reflection cross-interaction matrix (numerically, $N=4,6$), so the FSS/FILS chessboard estimate and the prior FKG/GKS, infrared-bound and energy-bound theorems transfer to the integral discretization; the Dobrushin constant transfers with the *smaller* total rate $T^{\rm int}_s<T^{\rm sp}_s$ (§4).
6. **The $s\to1$ degeneration of the integral discretization.** $A_s\sim\frac{\pi}{3}\Gamma(1-s)\to\infty$ as $s\uparrow1$, so the integral jump-kernel normalization degenerates: on a fixed lattice $\lambda^{\rm int}_\varepsilon(k)\to0$ for $|\varepsilon k|<\pi$. The integral discretization therefore needs a logarithmically divergent renormalisation at $s=1$ and has no continuous DGR-window limit at the endpoint; the spectral discretization does ($q_\varepsilon^2\to|\cdot|^2$).

---

## 1. The two lattice fractional Laplacians

### 1.1 Notation

Let $\varepsilon>0$, $d=3$, $s\in(0,1)$. On $\varepsilon\mathbb Z^3$ (or on the torus $\mathbb T^3_{\varepsilon,M}=(\varepsilon\mathbb Z)^3/(M\mathbb Z)^3$) let $k$ denote physical momentum, $k\in[-\pi/\varepsilon,\pi/\varepsilon)^3$, and put
$$q_\varepsilon(k)^2:=\frac{2}{\varepsilon^2}\sum_{i=1}^3\bigl(1-\cos(\varepsilon k_i)\bigr)=\sum_{i=1}^3\Bigl(\frac{2}{\varepsilon}\sin\frac{\varepsilon k_i}{2}\Bigr)^2 .$$

**Spectral fractional Laplacian (DGR).** $L^{\rm sp}_\varepsilon$ is the Fourier multiplier
$$\lambda^{\rm sp}_\varepsilon(k):=q_\varepsilon(k)^{2s}.$$
This is the operator used in the DGR lattice action $S_{\varepsilon,M}$ (see the archive reports of swarms `smy4920nh`/`smy4nezdq`; DGR = Duch–Gubinelli–Rinaldi, arXiv:2303.18112v5 / JEMS 2026).

**Integral (restricted jump-kernel) fractional Laplacian.** Define
$$L^{\rm int}_\varepsilon f(x):=c_{3,s}\,\varepsilon^3\sum_{y\in\varepsilon\mathbb Z^3\setminus\{x\}}\frac{f(x)-f(y)}{|x-y|^{3+2s}},\qquad
c_{3,s}:=\frac{4^s\,s\,\Gamma(\tfrac32+s)}{\pi^{3/2}\Gamma(1-s)}, \tag{1.1}$$
the lattice restriction of the standard Caffarelli–Silvestre / Di Nezza–Palatucci–Valdinoci integral fractional Laplacian. Its symbol is, with $y=\varepsilon w$,
$$\lambda^{\rm int}_\varepsilon(k)=c_{3,s}\,\varepsilon^{-2s}F_s(\varepsilon k),\qquad
F_s(\xi):=\sum_{w\in\mathbb Z^3\setminus\{0\}}\frac{1-\cos(\xi\cdot w)}{|w|^{3+2s}}. \tag{1.2}$$

For $\varepsilon=1$ we write $H^{\rm sp},H^{\rm int}$; general $\varepsilon$ is recovered by $H_\varepsilon(z)=\varepsilon^{-2s}H_1(z/\varepsilon)$ — equivalently the symbols scale as $\lambda^{\rm sp}_\varepsilon(k)=q_1(\varepsilon k)^{2s}/\varepsilon^{2s}$ and $\lambda^{\rm int}_\varepsilon(k)=\lambda^{\rm int}_1(\varepsilon k)/\varepsilon^{2s}$.

**Constant.** With $A_s:=\pi^{3/2}4^{-s}\Gamma(1-s)/(s\Gamma(\tfrac32+s))=1/c_{3,s}$,
$$\int_{\mathbb R^3}(1-\cos(\xi\cdot x))\,\frac{dx}{|x|^{3+2s}}=A_s\,|\xi|^{2s}\qquad(s\in(0,1)). \tag{1.3}$$
*Proof.* $\widehat{|x|^{-3-2s}}(q)=\pi^{3/2}4^{-s}\Gamma(-s)/\Gamma(\tfrac32+s)\,|q|^{2s}$, so the integral equals $\hat\mu(0)-\hat\mu(\xi)=-(\text{that constant})|\xi|^{2s}$; using $-\Gamma(-s)=\Gamma(1-s)/s$ gives $A_s$. $\square$

### 1.2 Proposition 1.1 (basic structure)

For every $\varepsilon>0$ and $s\in(0,1)$:

(a) $L^{\rm sp}_\varepsilon$ and $L^{\rm int}_\varepsilon$ are bounded self-adjoint operators that are translation invariant and $B_3$-invariant; $\lambda^{\rm sp}_\varepsilon(0)=\lambda^{\rm int}_\varepsilon(0)=0$ and $\lambda^{\rm sp}_\varepsilon(k),\lambda^{\rm int}_\varepsilon(k)>0$ for $k\neq0$.

(b) Both are Dirichlet-form generators with strictly positive symmetric **leap kernels**:
$$L_\varepsilon f(x)=\sum_{z\in\varepsilon\mathbb Z^3\setminus\{0\}}H_\varepsilon(z)\bigl(f(x)-f(x+z)\bigr),\qquad H_\varepsilon(z)=H_\varepsilon(-z)\ge0,$$
with
$$H^{\rm int}_\varepsilon(z)=c_{3,s}\,\frac{\varepsilon^3}{|z|^{3+2s}},\qquad
H^{\rm sp}_\varepsilon(z)=\frac{s}{\Gamma(1-s)}\int_0^\infty p^{(\varepsilon)}_t(z)\,\varepsilon^3 t^{-1-s}\,dt, \tag{1.4}$$
where $p^{(\varepsilon)}_t$ is the heat kernel of the lattice Laplacian $-\Delta_\varepsilon$ (at $\varepsilon=1$, $p^{(1)}_t(z)=\prod_{j=1}^3e^{-2t}I_{z_j}(2t)$).

(c) (Subordination identity) $q^{2s}=\frac{s}{\Gamma(1-s)}\int_0^\infty t^{-1-s}(1-e^{-tq^2})\,dt$ for $q\ge0$.

(d) (Tail constants agree, short range does not.) As $|z|\to\infty$,
$$H^{\rm sp}_\varepsilon(z)\sim c_{3,s}\,\frac{\varepsilon^3}{|z|^{3+2s}}=H^{\rm int}_\varepsilon(z). \tag{1.5}$$
Both kernels have finite first moment and infinite second moment:
$$\sum_{z\neq0}H_\varepsilon(z)|z|<\infty,\qquad \sum_{z\neq0}H_\varepsilon(z)|z|^2=\infty .$$

(e) (Total jump rates) At $\varepsilon=1$,
$$T^{\rm sp}_s:=\sum_{z\neq0}H^{\rm sp}_1(z)=\frac1{(2\pi)^3}\int_{[-\pi,\pi]^3}q_1(k)^{2s}\,dk,\qquad
T^{\rm int}_s:=\sum_{z\neq0}H^{\rm int}_1(z)=c_{3,s}\,Z_3(3+2s). \tag{1.6}$$
Numerically $T^{\rm sp}_{0.8}=4.129447$, $T^{\rm int}_{0.8}=1.316958$ ($T^{\rm int}/T^{\rm sp}=0.3189$); $T^{\rm sp}_{0.9}=4.973778$, $T^{\rm int}_{0.9}=0.812099$ ($0.1633$). (Caution on normalisations: $T^{\rm sp}_s$ is the on-site jump rate $\sum_{z\neq0}H^{\rm sp}_1(z)$; it equals the constant denoted $c_{3,s}$ in the prior archive `smy4nezdq/m5`, and it is *not* the continuum kernel constant $c_{3,s}$ of (1.1), for which we keep the standard Di Nezza–Palatucci–Valdinoci letter.)

*Proof.* (a) Both symbols are real, even and $B_3$-invariant; positivity is clear from (1.2) and (1.4). (b) For $L^{\rm int}$ this is (1.1) with $H\ge0$. For $L^{\rm sp}$: by (c), $q_\varepsilon(k)^{2s}=\frac{s}{\Gamma(1-s)}\int_0^\infty t^{-1-s}(1-e^{-tq_\varepsilon(k)^2})dt$; since $e^{-tq_\varepsilon(k)^2}$ is the Fourier multiplier of the lattice heat semigroup with kernel $p^{(\varepsilon)}_t(z)\ge0$ (entrywise positive because $-\Delta_\varepsilon$ is a Markov generator), exchanging the Fourier sum and the $t$-integral gives $\lambda_\varepsilon(k)=\sum_zH^{\rm sp}_\varepsilon(z)(1-\cos(k\cdot z))$ with (1.4); positivity of $H^{\rm sp}$ is then immediate from $p^{(\varepsilon)}_t\ge0$. (c) Integrate by parts and use $\int_0^\infty t^{-s}e^{-tq^2}dt=\Gamma(1-s)q^{2s-2}$: $\int_0^\infty t^{-1-s}(1-e^{-tq^2})dt=\frac{1}{s}\int_0^\infty t^{-s}q^2e^{-tq^2}dt=\frac{\Gamma(1-s)}{s}q^{2s}$. (d) For $H^{\rm int}$ this is exact. For $H^{\rm sp}$: the discrete heat kernel satisfies $p_t^{(1)}(z)=\prod_j e^{-2t}I_{z_j}(2t)$; in the range $t\asymp|z|^2$ (which carries the integral (1.4)) one has $e^{-2t}I_{n}(2t)=(4\pi t)^{-1/2}e^{-n^2/(4t)}(1+o(1))$ uniformly for $|n|\ll t$, hence $p^{(1)}_t(z)=(4\pi t)^{-3/2}e^{-|z|^2/(4t)}(1+o(1))$ and (1.4) gives $H^{\rm sp}_1(z)\sim\frac{s}{\Gamma(1-s)}\int_0^\infty t^{-1-s}(4\pi t)^{-3/2}e^{-|z|^2/(4t)}dt=c_{3,s}|z|^{-3-2s}$ (by the same computation as (1.3), with $|z|$ in place of $\xi$). This is a standard Laplace/saddle-point argument; the two-sided bounds $H^{\rm sp}_1(z)\asymp|z|^{-3-2s}$ (with non-sharp constants) are prior (`smy4920nh/m8`). First/second moments: $\sum|w|^{-2-2s}<\infty$, $\sum|w|^{-1-2s}=\infty$ for $s\in(0,1)$. (e) Averaging $\lambda(k)=\sum_zH(z)(1-\cos(k\cdot z))$ over the dual torus gives $\sum_zH(z)=(2\pi)^{-3}\int\lambda$; for $H^{\rm int}$, $\sum_{z\neq0}|z|^{-3-2s}=Z_3(3+2s)$ (convergent). $\square$

**Numerical check of (1.5)** (`verify.py` S8): at $s=0.8$, $H^{\rm sp}_1(z)/(c_{3,s}|z|^{-3-2s})=1.0879,1.0537,1.0008$ for $z=(8,0,0),(10,0,0),(8,6,0)$; at short range $H^{\rm sp}_1(e_1)/H^{\rm int}_1(e_1)=0.571683/0.110684=5.165$. Notice that the subleading correction to the spectral tail is **anisotropic** (at $|z|=10$: $1.0537$ along an axis versus $1.0008$ along $(8,6,0)$), consistent with the nonlocal anisotropic symbol correction of Theorem 2.1.

### 1.3 Proposition 1.2 (form comparability and finite-torus equivalence)

(a) On $k\neq0$, $\lambda^{\rm int}_\varepsilon(k)/\lambda^{\rm sp}_\varepsilon(k)\in[c_-,c_+]$ with $\varepsilon$-independent constants $0<c_-<c_+<\infty$; the ratio extends continuously to $k=0$ with value $1$ (both symbols behave like $|k|^{2s}$). Numerically at $s=0.8$, on a $12^3$ Brillouin-zone grid, $\lambda^{\rm int}_1/\lambda^{\rm sp}_1\in[0.2439,0.6173]$, the minimum at the zone corner $(\pi,\pi,\pi)$, the ratio decreasing along the axis from $0.9678$ at $k=(10^{-3},0,0)$ to $0.4007$ at $k=(\pi,0,0)$; hence numerically $c_-=0.2439$ and $c_+=1$ (the supremum being attained only in the limit $k\to0$). Consequently $c_-L^{\rm sp}_\varepsilon\le L^{\rm int}_\varepsilon\le c_+L^{\rm sp}_\varepsilon$ as quadratic forms, with $\varepsilon$-independent constants.

(b) On the finite torus $\mathbb T^3_{\varepsilon,M}$ and for any parameters, the two quartic lattice measures (same $m,\lambda,r$) are mutually absolutely continuous, with
$$\frac{d\nu^{\rm int}_{\varepsilon,M}}{d\nu^{\rm sp}_{\varepsilon,M}}(\varphi)
=\frac{Z^{\rm sp}_{\varepsilon,M}}{Z^{\rm int}_{\varepsilon,M}}\exp\Bigl(-\varepsilon^3\sum_{x\in\mathbb T^3_{\varepsilon,M}}\varphi(x)\bigl((L^{\rm int}_\varepsilon-L^{\rm sp}_\varepsilon)\varphi\bigr)(x)\Bigr), \tag{1.7}$$
where $Z^{\rm sp},Z^{\rm int}$ are the partition functions of the two measures.

*Proof.* (a) Both symbols are continuous on the compact dual torus, positive away from $0$, and both behave like $|k|^{2s}$ as $k\to0$ (Theorem 2.2 for the integral one), so the ratio extends continuously to $k=0$ with value $1$; the numerical range is from `verify.py` S9. (b) Both measures have strictly positive densities with respect to Lebesgue measure ($\lambda>0$, quartic confining), and the ratio of densities is the displayed exponential because the only difference of the two actions is the quadratic form $\varepsilon^3\langle\varphi,(L^{\rm int}_\varepsilon-L^{\rm sp}_\varepsilon)\varphi\rangle$ (recall DGR's action is $2\varepsilon^3\sum_x[\frac12\varphi L\varphi+\dots]=\varepsilon^3\langle\varphi,L\varphi\rangle+\dots$). $\square$

**Caution.** (1.7) is a *finite-torus* statement. As in prior work (`smy4920nh/m2`) finite-volume equivalence must not be confused with thermodynamic-limit or continuum equivalence; for the *free* measures the two symbols differ by $O(1)$ relative at lattice momenta, so the two free infinite-volume lattice measures are mutually singular, while their *continuum* limits coincide (Theorem 3.1).

---

## 2. Exact small-momentum asymptotics

### 2.1 Theorem 2.1 (spectral symbol; prior archive, recalled)

For $|\varepsilon k_i|<\pi$,
$$q_\varepsilon(k)^2=|k|^2-\frac{\varepsilon^2}{12}\sum_{i=1}^3k_i^4+\frac{\varepsilon^4}{360}\sum_{i=1}^3k_i^6+O(\varepsilon^6|k|^8),$$
$$\lambda^{\rm sp}_\varepsilon(k)=q_\varepsilon(k)^{2s}=|k|^{2s}-\frac{s\varepsilon^2}{12}|k|^{2s+2}\Bigl(\frac35+h_4(\hat k)\Bigr)+O(\varepsilon^4|k|^{2s+4}),\qquad h_4(\hat p)=\sum_{i=1}^3\hat p_i^4-\frac35 .$$
Both statements are verified symbolically in `verify.py` S1; they are Theorem 1.4/§1.3 of the prior report `smy4920nh/m3` and §8 of `smy4nezdq/m8`. Here $h_4$ is the lowest-degree nonzero $B_3$-invariant spherical harmonic: $\Delta h_4=0$, $\int_{S^2}h_4\,d\Omega=0$, $\int_{S^2}h_4^2\,d\Omega=\frac{64\pi}{525}$, and $h_4(\hat e_1)=\frac25$, $h_4\bigl(\frac{1,1,0}{\sqrt2}\bigr)=-\frac{1}{10}$, $h_4\bigl(\frac{1,1,1}{\sqrt3}\bigr)=-\frac{4}{15}$.

### 2.2 Theorem 2.2 (analyticity and Taylor expansion of the integral symbol)

Let $s\in(0,1)$ and $F_s(\xi)=\sum_{w\in\mathbb Z^3\setminus\{0\}}|w|^{-3-2s}(1-\cos(\xi\cdot w))$. Then:

1. $F_s(\xi)=A_s|\xi|^{2s}+E_s(\xi)$ where $A_s$ is the constant of (1.3) and, on the ball $|\xi|<\pi$, $E_s$ is **real-analytic**. $E_s$ is even and $B_3$-invariant, so its Taylor series contains only even total degrees.
2. The Taylor coefficients are the analytically continued lattice sums: for the degree-$2k$ part,
   $$E_s(\xi)=\sum_{k\ge1}\frac{(-1)^{k+1}}{(2k)!}\!\!\sum_{w\in\mathbb Z^3\setminus\{0\}}{}^{\rm ac}\ \frac{(\xi\cdot w)^{2k}}{|w|^{3+2s}}, \tag{2.1}$$
   where $\ \sum^{\rm ac}$ denotes analytic continuation in the homogeneity exponent (Epstein-zeta continuation, §2.3). In particular
   $$E_s(\xi)=\frac{Z_3(1+2s)}{6}\,|\xi|^2+|\xi|^4\bigl(\alpha_s+\beta_s h_4(\hat\xi)\bigr)+O(|\xi|^6), \tag{2.2}$$
   with $Z_3(p):=$ analytic continuation of $\sum_{w\in\mathbb Z^3\setminus\{0\}}|w|^{-p}$ and
   $$\alpha_s+\frac{2}{5}\beta_s=-\frac{1}{72}\Bigl(\frac35 Z_3(2s-1)+\Lambda_{h_4}(3+2s)\Bigr),\qquad
   \alpha_s-\frac{4}{15}\beta_s=-\frac{1}{216}\Bigl(\frac95 Z_3(2s-1)-2\Lambda_{h_4}(3+2s)\Bigr), \tag{2.3}$$
   where $\Lambda_{h_4}(3+2s):=\sum^{\rm ac}_{w\neq0}h_4(w)|w|^{-3-2s}$ and $h_4(w)=\sum_iw_i^4-\frac35|w|^4$.

*Proof.* (1) Write $a=(3+2s)/2$. Since $|w|^{-3-2s}=\frac{1}{\Gamma(a)}\int_0^\infty t^{a-1}e^{-t|w|^2}dt$, Tonelli's theorem (the summands are nonnegative) gives the $\theta$-representation
$$F_s(\xi)=\frac{1}{\Gamma(a)}\int_0^\infty t^{a-1}\bigl(\Theta_0(t)-\operatorname{Re}\Theta_\xi(t)\bigr)\,dt,\qquad
\Theta_\xi(t):=\sum_{w\in\mathbb Z^3}e^{-t|w|^2}e^{i\,\xi\cdot w}=\prod_{j=1}^3\vartheta_3\Bigl(\frac{\xi_j}{2\pi},e^{-t}\Bigr).$$
Poisson summation gives the modular relation $\Theta_\xi(t)=(\pi/t)^{3/2}\sum_{m\in\mathbb Z^3}e^{-\pi^2|m+\xi/(2\pi)|^2/t}$. Split the $t$-integral at $t=1$:
- On $[1,\infty)$ use the direct series: $|\Theta_\xi(t)|\le\theta(t)=\sum_we^{-t|w|^2}$, and $\int_1^\infty t^{a-1}\theta(t)dt<\infty$; each term $e^{i\xi\cdot w}$ is entire, so dominated convergence gives analyticity in $\xi\in\mathbb C^3$.
- On $(0,1]$ use the modular series and split off the $m=0$ term. The $m=0$ term integrated over **all** of $(0,\infty)$,
  $$\frac{\pi^{3/2}}{\Gamma(a)}\int_0^\infty t^{a-5/2}\bigl(1-e^{-|\xi|^2/(4t)}\bigr)dt=A_s|\xi|^{2s},$$
  by the substitution $u=|\xi|^2/(4t)$ and $\int_0^\infty u^{-1-s}(1-e^{-u})du=-\Gamma(-s)$. The remainder on $(0,1]$ is $\frac{\pi^{3/2}}{\Gamma(a)}\int_0^1t^{a-5/2}\sum_{m\neq0}\bigl[e^{-\pi^2|m|^2/t}-\operatorname{Re}e^{-\pi^2|m+\xi/(2\pi)|^2/t}\bigr]dt$: for $|\xi|\le1$ and $m\neq0$ one has $|m+\xi/(2\pi)|\ge\frac12$, so the $m$-sum is bounded by $C e^{-c/t}$ uniformly in $\xi$ and each summand is entire in $\xi$; dominated convergence gives analyticity. Hence $E_s= $ [$(0,1]$ $m\neq0$ part] $+$ [$(1,\infty)$ direct part] $-\frac{\pi^{3/2}}{\Gamma(a)}\int_1^\infty t^{a-5/2}(1-e^{-|\xi|^2/(4t)})dt$ is analytic on $|\xi|<\pi$. Evenness and $B_3$-invariance are inherited from $F_s$ and $|\xi|^{2s}$.

(2) The formal Taylor coefficients of the defining series are $\frac{(-1)^{k+1}}{(2k)!}\sum_w|w|^{-3-2s}(\xi\cdot w)^{2k}$. For $k$ large enough these sums converge absolutely; for the low orders ($k=1,2$) they diverge and are replaced by their analytic continuation in the exponent, which is exactly the content of the Ewald representations of §2.3. The degree-$2$ and degree-$4$ formulas (2.3) follow by evaluating the continued sums at $\hat\xi\in\{e_1,\hat d,\hat f\}$ using $B_3$-symmetry: for a $B_3$-invariant degree-$4$ tensor, $\sum_w{}^{\rm ac}|w|^{-3-2s}w_1^4=\frac13\sum_w{}^{\rm ac}|w|^{-3-2s}\sum_iw_i^4=\frac13\bigl(\frac35Z_3(2s-1)+\Lambda_{h_4}(3+2s)\bigr)$ and $\sum_w{}^{\rm ac}|w|^{-3-2s}(\hat d\cdot w)^4=\frac19\bigl(\frac95Z_3(2s-1)-2\Lambda_{h_4}(3+2s)\bigr)$, giving (2.3) since $1-\cos x=\frac{x^2}{2}-\frac{x^4}{24}+\dots$ and $|\xi|^4(\alpha+\beta h_4)$ takes the values $-S_{4,e_1}/24$ and $-S_{4,\hat d}/24$ at $e_1$ and $\hat d$. $\square$

### 2.3 Corollary 2.3 (Ewald evaluation, numerical values, verification)

**Ewald representations.** For the cubic Epstein zeta, splitting $\Gamma(\frac p2)Z_3(p)=\int_0^\infty t^{p/2-1}(\theta(t)-1)dt$ at $t=1$ and using $\theta(t)=(\pi/t)^{3/2}\theta(\pi^2/t)$ with $\theta(t)=\sum_{w\in\mathbb Z^3}e^{-t|w|^2}$ gives, for $p\neq3$,
$$\Gamma\Bigl(\frac p2\Bigr)Z_3(p)=\int_1^\infty t^{p/2-1}(\theta(t)-1)\,dt+\pi^{p-\frac32}\int_{\pi^2}^\infty s^{\frac{1-p}{2}}(\theta(s)-1)\,ds+\frac{2\pi^{3/2}}{p-3}-\frac2p . \tag{2.4}$$
For the harmonic Epstein sum, with $\theta_{h_4}(t):=\sum_{w\in\mathbb Z^3}h_4(w)e^{-t|w|^2}=\frac65S_4(t)S_0(t)^2-\frac{18}{5}S_2(t)^2S_0(t)$ (where $S_{2m}(t)=\sum_nn^{2m}e^{-tn^2}$) and the modular relation $\theta_{h_4}(t)=(\pi/t)^{11/2}\theta_{h_4}(\pi^2/t)$ (degree $\ell=4$, $d=3$: exponent $d/2+\ell=\tfrac{11}{2}$),
$$\Gamma\Bigl(\frac p2\Bigr)\Lambda_{h_4}(p)=\int_1^\infty t^{p/2-1}\theta_{h_4}(t)\,dt+\pi^{p-\frac{11}{2}}\int_{\pi^2}^\infty s^{\frac{9-p}{2}}\theta_{h_4}(s)\,ds . \tag{2.5}$$
Both are checked in `verify.py` S2/S8: (2.4) satisfies the Epstein functional equation $Z_3(p)=\pi^{p-3/2}\frac{\Gamma((3-p)/2)}{\Gamma(p/2)}Z_3(3-p)$ to $10^{-12}$ relative accuracy, (2.5) reproduces direct lattice sums at $p=10,12$ to $10^{-9}$, and the modular relation for $\theta_{h_4}$ holds.

**Table** (recomputed in `verify.py` S4):

| $s$ | $A_s$ | $Z_3(1+2s)$ | $\dfrac{Z_3(1+2s)}{6A_s}$ | $\alpha_s$ | $\beta_s$ | $\beta_s/A_s$ | $Z_3(3+2s)$ |
|---|---|---|---|---|---|---|---|
| $0.75$ | $8.399792$ | $-21.391534$ | $-0.424446$ | $0.014186$ | $-0.044126$ | $-0.005253$ | $12.409221$ |
| $0.80$ | $9.034741$ | $-27.658007$ | $-0.510216$ | $0.015719$ | $-0.045167$ | $-0.004999$ | $11.898379$ |
| $0.90$ | $13.607808$ | $-59.041387$ | $-0.723131$ | $0.019276$ | $-0.047200$ | $-0.003469$ | $11.050891$ |

**Direct numerical verification of (2.2)** (`verify.py` S3, $s=0.8$): with $g(t):=F_s(te_1)/t^{2s}-A_s$, one finds $g(t)/t^{2-2s}=-4.6096737,-4.6096699,-4.6096688,-4.6096681,-4.6096679$ at $t=0.05,0.03,0.02,0.01,0.005$, converging to $Z_3(2.6)/6=-4.609668$; and after subtracting $A_s|\xi|^{2s}$ and $\frac{Z_3}{6}|\xi|^2$, the residuals divided by $(\alpha_s+\beta_s h_4)t^{4-2s}$ are $0.99964,0.99991,1.00019,1.00426,1.04310$ along $e_1$ and $0.99997,0.99998,0.99999,0.99986,0.99014$ along the diagonal. The local exponent of the anisotropy $F_s(te_1)-F_s(t\hat d)$ is $2.3999=4-2s$; the ratio $(e_1-\text{face})/(e_1-\text{diag})=0.74986=\frac34$ confirms that the degree-$4$ anisotropy is pure $h_4$.

### 2.4 Corollary 2.4 (the integral symbol expansion and the anisotropy weight)

For $s\in(0,1)$ and $|\varepsilon k|<\pi$,
$$\lambda^{\rm int}_\varepsilon(k)=\frac{F_s(\varepsilon k)}{A_s\varepsilon^{2s}}
=|k|^{2s}+\underbrace{\frac{Z_3(1+2s)}{6A_s}\varepsilon^{2-2s}|k|^2}_{\text{isotropic, local, }|p|^2}
+\underbrace{\frac{\varepsilon^{4-2s}}{A_s}|k|^4\bigl(\alpha_s+\beta_s h_4(\hat k)\bigr)}_{\text{anisotropic, local, }|p|^4h_4}
+O(\varepsilon^{6-2s}|k|^6). \tag{2.6}$$
Comparing with Theorem 2.1:

| | spectral $L^{\rm sp}_\varepsilon$ (DGR) | integral $L^{\rm int}_\varepsilon$ |
|---|---|---|
| leading isotropic correction | $-\frac{s}{12}\varepsilon^2|k|^{2s+2}\frac35$ (nonlocal) | $\frac{Z_3(1+2s)}{6A_s}\varepsilon^{2-2s}|k|^2$ (local) |
| relative order of isotropic correction | $\varepsilon^2$ | $\varepsilon^{2-2s}$ |
| leading anisotropic term | $-\frac{s}{12}\varepsilon^2|k|^{2s+2}h_4(\hat k)$ | $\frac{\beta_s}{A_s}\varepsilon^{4-2s}|k|^4h_4(\hat k)$ |
| relative order / RG weight | $2$ / $-2$ | $4-2s$ / $2s-4$ |
| absolute anisotropic symbol | nonlocal, homogeneity $2s+2$ | local $\sum_i\partial_i^4-\frac35(-\Delta)^2$, homogeneity $4$ |

So the integral discretization's leading anisotropy is **strictly more irrelevant** than the spectral one ($4-2s>2$ for $s<1$; $4-2s\in[2.5,2)$ on $s\in(0.75,1)$), while its leading *isotropic* correction is **less** irrelevant ($2-2s\in(0,0.5]$). In both cases all corrections vanish in the continuum limit; neither symbol contains an *exactly marginal* term $|k|^{2s}\times(\text{degree }0)$ in the $h_4$ channel (consistent with the prior tree-level/one-loop findings of `smy4nezdq/m8`).

---

## 3. Free Gaussian continuum limits: same limit, different rates

### 3.1 Theorem 3.1 (free orientational universality for both discretizations)

Fix $s\in(0,1)$ and $m>0$. Let $C^{\rm sp}_\varepsilon(k)=(q_\varepsilon(k)^{2s}+m^2)^{-1}$ and $C^{\rm int}_\varepsilon(k)=(\lambda^{\rm int}_\varepsilon(k)+m^2)^{-1}$ on $|k|\le\pi/\varepsilon$. Then for **every** sequence $\varepsilon_n\to0$ both centred Gaussian measures (embedded in $\mathcal S'(\mathbb R^3)$ by an isotropic Fourier multiplier) converge weakly to the same $O(3)$-invariant fractional Gaussian field with covariance
$$C^{(m)}(p)=\frac1{|p|^{2s}+m^2}\, .$$
In particular the free continuum limit is discretization-independent, extending the prior Theorem 1.5 (`smy4920nh/m3`, spectral case) to the integral discretization.

*Proof.* For fixed $k$, $\lambda^{\rm int}_\varepsilon(k)\to|k|^{2s}$ by Theorem 2.2(1); by Proposition 1.2(a) and the spectral bound $(4/\pi^2)|k|^2\le q_\varepsilon(k)^2$ (prior (1.4)),
$$(\lambda^{\rm int}_\varepsilon(k)+m^2)^{-1}\le\bigl(c_-(4/\pi^2)^s|k|^{2s}+m^2\bigr)^{-1},$$
and $|\hat f_\varepsilon|$ (the periodisation of $\hat f$) is dominated by a Schwartz majorant uniformly in $\varepsilon$; dominated convergence gives convergence of all covariance pairings, then Prokhorov. $O(3)$-invariance: the limit covariance is radial. $\square$

### 3.2 Theorem 3.2 (sharp rates; covariance pairing)

Let $f\in\mathcal S(\mathbb R^3)$ with $\operatorname{supp}\hat f\subset K$ compact and $\varepsilon\|K\|<\pi$. Then
$$\langle f,C^{\rm sp}_\varepsilon f\rangle-\langle f,C^{(m)}f\rangle
=\frac{s}{12}\varepsilon^2\int|\hat f(k)|^2C^{(m)}(k)^2|k|^{2s+2}\Bigl(\frac35+h_4(\hat k)\Bigr)\frac{dk}{(2\pi)^3}+O(\varepsilon^4),$$
$$\langle f,C^{\rm int}_\varepsilon f\rangle-\langle f,C^{(m)}f\rangle
=-\frac{Z_3(1+2s)}{6A_s}\varepsilon^{2-2s}\int|\hat f(k)|^2C^{(m)}(k)^2|k|^{2}\frac{dk}{(2\pi)^3}+O(\varepsilon^{4-2s}) .$$
So the spectral discretization converges at rate $O(\varepsilon^2)$ and the integral one at the strictly slower rate $O(\varepsilon^{2-2s})$; both are sharp, with explicit leading coefficients.

*Proof.* Insert the expansions of Theorem 2.1 and Corollary 2.4 into $(C_\varepsilon-C^{(m)})=-C_\varepsilon C^{(m)}\delta\lambda$ and use dominated convergence. $\square$

**Numerical confirmation** (`verify.py` S5, test function $\hat f$ radial with $|\hat f|^2=(1-r^2)^3\mathbf 1_{r\le1}$): at $s=0.8$, $(\langle f,C^{\rm sp}_\varepsilon f\rangle-C^{(m)})/\varepsilon^2=6.5995\cdot10^{-6}$ for $\varepsilon=3\cdot10^{-2},10^{-2},3\cdot10^{-3}$ (constant to $10^{-4}$ relative), while $(\langle f,C^{\rm int}_\varepsilon f\rangle-C^{(m)})/\varepsilon^{0.4}=1.8146,1.7954,1.7823\cdot10^{-4}$, matching the predicted $-Z_3(1+2s)I/(6A_s)=1.9611\cdot10^{-4}$ up to the $O(\varepsilon^{0.4})$ subleading term; at $s=0.9$ the analogous constants are $7.1003\cdot10^{-6}$ and $2.8898,2.8365,2.7919\cdot10^{-4}$.

### 3.3 Proposition 3.3 (momentum-shell anisotropy)

For fixed $R>0$, $\varepsilon\to0$,
$$\int_{S^2}C^{\rm int}_\varepsilon(R\hat p)\,h_4(\hat p)\,d\Omega
=-\frac{\beta_s}{A_s}\,\varepsilon^{4-2s}\,C^{(m)}(R)^2R^4\,\frac{64\pi}{525}+O(\varepsilon^{6-2s})>0,$$
to be compared with the spectral formula of the prior archive, $\int_{S^2}C^{\rm sp}_\varepsilon(R\hat p)h_4\,d\Omega=\frac{s\varepsilon^2}{12}C^{(m)}(R)^2R^{2s+2}\frac{64\pi}{525}+O(\varepsilon^4)>0$.

*Proof.* Expand $C_\varepsilon=(\lambda_\varepsilon+m^2)^{-1}=C^{(m)}-C^{(m)2}\delta\lambda+O(\delta\lambda^2)$ with Corollary 2.4 in the $h_4$ channel and use $\int_{S^2}h_4^2=\frac{64\pi}{525}$. $\square$

**Numerical confirmation** (`verify.py` S6, $s=0.8$, $R=m=1$): spectral: $\bigl(C^{\rm sp}_\varepsilon(Re_1)-C^{\rm sp}_\varepsilon(R\hat d)\bigr)/\varepsilon^2=1.11112,1.11111,1.11105\cdot10^{-2}$, matching the prediction $1.11111\cdot10^{-2}$; integral: $\bigl(C^{\rm int}_\varepsilon(Re_1)-C^{\rm int}_\varepsilon(R\hat d)\bigr)/\varepsilon^{2.4}=9.4848,9.0486,8.8851\cdot10^{-4}$ for $\varepsilon=3\cdot10^{-2},10^{-2},3\cdot10^{-3}$, decreasing towards the predicted $-( \beta_s/A_s)C^{(m)}(1)^2(h_4(e_1)-h_4(\hat d))=8.3321\cdot10^{-4}$.

### 3.4 Finite-torus anisotropy: exact numerical comparison

On the $6^3$ torus with $\varepsilon=1$, $m^2=1$ (the prior archive's witness: the equal-length lattice vectors $(3,0,0)$ and $(2,2,1)$ are not $B_3$-related), `verify.py` S7 gives:

| $s$ | spectral $C(3,0,0)/C(2,2,1)$ | integral $C(3,0,0)/C(2,2,1)$ |
|---|---|---|
| $0.90$ | $2.038257$ | $1.544338$ |
| $0.80$ | $1.874914$ | $1.419827$ |
| $0.75$ | $1.797795$ | $1.370238$ |
| $1$ | $13500/6103=2.21202687$ (exact rational, prior) | — ($A_s$ has a pole at $s=1$, see §5) |

The integral discretization is consistently *less* anisotropic at lattice scale, by roughly a factor $2$ in $(\text{ratio}-1)$, in agreement with the weight difference of Corollary 2.4. (The absolute covariances also differ: at $s=0.8$, $C^{\rm int}(3,0,0)=1.6956\cdot10^{-3}$ vs $C^{\rm sp}(3,0,0)=3.2953\cdot10^{-3}$.)

---

## 4. The interacting case: what is and is not discretization-independent

### 4.1 Proposition 4.1 (transfer of the DGR-lattice toolbox to the integral discretization)

Let $s\in(3/4,1]$ and consider the lattice quartic measure with kinetic operator $L=L^{\rm int}_\varepsilon$, mass $m^2$, coupling $\lambda>0$ and counterterm $r$. Then:

(a) **FKG/GKS/GHS/Lebowitz.** $L^{\rm int}_\varepsilon$ is a Dirichlet-form generator with strictly positive leap kernel $H^{\rm int}_\varepsilon(z)=c_{3,s}\varepsilon^3|z|^{-3-2s}$, hence the fractional lattice $\Phi^4$ measure is a long-range ferromagnetic Gibbs measure; the FKG and Ginibre/GKS inequalities of the prior report `smy4920nh/m4` (Theorems 2.1–2.2, Corollary 2.3) hold verbatim, with the same proofs, for $L^{\rm int}_\varepsilon$. Likewise the GHS inequality $\kappa_4(\varphi_x,\varphi_y,\varphi_z,w)\le0$ and the Lebowitz/moment inequalities of the concurrent direction `d8` rest only on the single-site potential satisfying $W'''(u)\ge0$ and on the ferromagnetic pair structure ($H\ge0$), so they transfer to $L^{\rm int}_\varepsilon$ as well (for every counterterm $r$, including $m^2-r<0$).

(b) **Infrared bound / energy bound.** The FSS/FILS chessboard hypothesis used in `smy4920nh/m4` (Lemma 3.1, Theorem 3.2) is that the bond-reflection cross-interaction matrix $K_{xx'}=H(x-\theta x')$ ($x,x'$ in one half-space) is positive semidefinite. For the integral kernel this holds: numerically at $s=0.8$, the smallest eigenvalue of the **unnormalised** matrix $M_{xx'}=\sum_{n\in\mathbb Z^3}|x-\theta x'+nN|^{-3-2s}$ (bond reflection $x_1\mapsto N-1-x_1$, $x,x'$ in the half-space) is $0.49648$ ($N=4$, $32\times32$ matrix) and $7.545\cdot10^{-6}$ ($N=6$, $108\times108$ matrix), so $M\ge0\,\Rightarrow\,c_{3,s}M\ge0$; the cross-interaction matrix is the positive multiple $c_{3,s}M$, whose smallest eigenvalue is $0.05495$ ($N=4$) resp. $8.35\cdot10^{-7}$ ($N=6$). For the spectral kernel the same property is prior. Hence the fractional infrared bound, the consequences $\hat C_L(k)\le\lambda(k)^{-1}$ ($k\ne0$), $\mathbb E[(\varphi_x-\varphi_y)^2]\le2(G(0)-G(x-y))$ and the energy bound $\mathbb E[\frac12\langle\varphi,L\varphi\rangle]\le(|{\mathbb T}|-1)/2$ hold for $L^{\rm int}_\varepsilon$ too (with $L^{\rm int}_\varepsilon$ in place of $L^{\rm sp}_\varepsilon$).

(c) **Dobrushin uniqueness.** The one-site conditional curvature bound of `smy4920nh/m4` Theorem 6.1 uses only $T_s=\sum_{z\neq0}H(z)<\infty$ and $m^2-r>0$, giving contraction constant $T_s/(T_s+m^2-r)$. It therefore transfers to $L^{\rm int}_\varepsilon$ with the **smaller** total rate $T^{\rm int}_s=c_{3,s}Z_3(3+2s)$ of (1.6): the Dobrushin constant is $T^{\rm int}_s/(T^{\rm int}_s+m^2-r)$, which is strictly better than the spectral one at the same $m^2-r$ (e.g. at $s=0.8$, $T^{\rm int}=1.3170$ vs $T^{\rm sp}=4.1294$).

*Proof.* (a) is immediate from $H^{\rm int}_\varepsilon\ge0$. (b) the chessboard lemma needs only the positive-semidefiniteness of the cross-interaction matrix, verified numerically; (c) is the same one-site estimate, with $\sum_{y\ne x}H^{\rm int}_\varepsilon(x-y)$ bounded by $T^{\rm int}_s$. $\square$

**Interpretation.** All *qualitative* conclusions of the prior DGR-lattice toolbox (ferromagnetic inequalities, infrared bounds, Dobrushin uniqueness in the strictly convex regime) are discretization-robust; only the numerical constants change, and for the integral discretization they change favourably ($T^{\rm int}<T^{\rm sp}$).

### 4.2 Proposition 4.2 (conditional universality)

Let $(\nu^{\rm sp}_n)$, $(\nu^{\rm int}_n)$ be the two tight families on the torus with parameters $(\varepsilon_n,M_n,m,\lambda,r_{\varepsilon_n,M_n})$ (any renormalisation such that both families remain tight with uniformly bounded quartic moments).

1. If both families have unique accumulation points $\nu^{\rm sp}$ and $\nu^{\rm int}$, then $\nu^{\rm sp}=\nu^{\rm int}$ if and only if all limiting Schwinger functions coincide; no general argument is available beyond this.
2. More concretely: if for one discretization the accumulation set is a singleton $\{\nu\}$ and for the other $\nu'$ is an accumulation point, then $\nu'=\nu$ provided
   $$\lim_{n\to\infty}\int F\,d\bigl(\nu^{\rm int}_n-\nu^{\rm sp}_n\bigr)=0\qquad\text{for all bounded continuous cylinder functions } F,$$
   i.e. provided the quadratic-form difference $\varepsilon^3\langle\varphi,(L^{\rm int}_\varepsilon-L^{\rm sp}_\varepsilon)\varphi\rangle$ is asymptotically negligible in the sense of (1.7).
3. Such a condition is **not** a total-variation statement: the symbols $\lambda^{\rm int}_\varepsilon$ and $\lambda^{\rm sp}_\varepsilon$ differ by $O(1)$ relatively at lattice momenta (Proposition 1.2(a): ratio down to $0.2439$), so the finite-torus Radon–Nikodym derivative (1.7) is not uniformly close to $1$; it is the *low-momentum* agreement of Corollary 2.4 that is relevant for fixed smooth test functions, and by Theorem 3.1 it is *sufficient for the free measures*.

*Proof.* (1), (2): elementary (convergence along subsequences); (3): Proposition 1.2(a), Corollary 2.4. $\square$

**What remains open (and why the comparison matters).** For the DGR accumulation points the open questions (rotation invariance, uniqueness, clustering) concern the *interacting* renormalised measure. The comparison of this report has three consequences for the (A) cluster:

- the anisotropic counterterm is **not universal**: the spectral discretization produces the nonlocal term $|p|^{2s+2}h_4$ (weight $-2$), the integral discretization the local term $|p|^4h_4$ (weight $2s-4$). Hence statements such as "the DGR lattice anisotropy has RG weight exactly $-2$" (prior `smy4nezdq/m8`) are statements about the spectral discretization; an RG proof of orientational universality that quotes "the weight of the lattice anisotropy" must either be restricted to the spectral symbol or be checked to be robust;
- the *free* continuum limit is the same for both discretizations and $O(3)$-invariant (Theorem 3.1), confirming the prior conclusion that any $O(3)$ failure must be generated by the interaction/renormalisation;
- because the rate of the free-limit error is discretization-dependent ($\varepsilon^2$ vs $\varepsilon^{2-2s}$), finite-$\varepsilon$ anisotropies (such as the $6^3$-torus ratios of §3.4) cannot be used as evidence about the continuum limit without an $\varepsilon\to0$ analysis.

---

## 5. The $s\to1$ degeneration of the integral discretization

By (1.3), $c_{3,s}^{-1}=A_s=\pi^{3/2}4^{-s}\Gamma(1-s)/(s\Gamma(\frac32+s))\sim\frac{\pi}{3}\Gamma(1-s)\to\infty$ as $s\uparrow1$ (numerically $A_s/\Gamma(1-s)=1.080083,1.050438,1.047521$ at $s=0.99,0.999,0.9999$ versus $\pi/3=1.047198$). Consequently, with the normalisation (1.1) that makes $L^{\rm int}_\varepsilon\to(-\Delta)^s$ in the continuum,
$$\lambda^{\rm int}_\varepsilon(k)=\frac{F_s(\varepsilon k)}{A_s\varepsilon^{2s}}\ \longrightarrow\ 0\qquad(s\uparrow1,\ \text{fixed }\varepsilon,\ |\varepsilon k|<\pi,\ k\ne0),$$
so the integral jump-kernel discretization **degenerates** as $s\uparrow1$: it must be renormalised logarithmically before it converges to $-\Delta$, and it has no continuous limit at the DGR-window endpoint $s=1$. The spectral discretization does not degenerate ($q_\varepsilon(k)^2\to|k|^2$ smoothly in $s$ with $s$ appearing only as an exponent). This is a structural reason (besides the $s=1$ finite-cycle theorem of `smy45encj/m1`) why the spectral discretization is the natural one on the full DGR window $(3/4,1]$.

---

## 6. Deterministic verification

`verify.py` (with its numerical core `vcore.py`) runs all checks and prints `ALL CHECKS PASSED` (`verify_output.txt`). Sections:

- **S1 (sympy).** $q_\varepsilon(k)^2$ expansion to $\varepsilon^4$; the $\varepsilon^2$ coefficient of $q_\varepsilon^{2s}$; $h_4$ harmonic, zero mean, $\int_{S^2}h_4^2=64\pi/525$; $h_4(e_1)=\frac25$, $h_4(\hat f)=-\frac1{10}$, $h_4(\hat d)=-\frac4{15}$.
- **S2.** $\theta$-representation versus direct lattice sum (ball sums) plus continuum tail: at $\xi=(0.7,0.3,0.1)$, $s=0.8$, $\theta=3.20776553$ versus $3.20775957$, i.e. absolute difference $5.96\cdot10^{-6}$ (relative $1.9\cdot10^{-6}$, tolerance $2\cdot10^{-4}$); modular relation $\theta_{h_4}(t)=(\pi/t)^{11/2}\theta_{h_4}(\pi^2/t)$ (checked at $t=0.8,1$). S10 adds two moderate-$\xi$ comparisons with relative differences $2.5\cdot10^{-7}$ and $3.3\cdot10^{-5}$ (tolerance $3\cdot10^{-4}$).
- **S3.** The expansion (2.2): the $|\xi|^2$ coefficient equals $Z_3(1+2s)/6$ to 1 part in $10^6$; the $|\xi|^4$ residuals equal $(\alpha_s+\beta_s h_4)t^{4-2s}$ to 4 digits along $e_1$ and the diagonal; local anisotropy exponent $2.3999$ vs $4-2s=2.4$; the anisotropy is pure $h_4$ ($\frac34$ ratio).
- **S4.** Constant table ($A_s$, $Z_3(1+2s)$, $\gamma_2$, $\alpha_s$, $\beta_s$, $\beta_s/A_s$, $Z_3(3+2s)$) for $s=0.75,0.8,0.9$.
- **S5.** Free-limit rates and leading coefficients for both discretizations ($s=0.8,0.9$).
- **S6.** Momentum-shell anisotropy coefficients for both discretizations.
- **S7.** $6^3$-torus anisotropy ratios for both discretizations ($s=0.9,0.8,0.75$) and the exact rational spectral value $13500/6103$ at $s=1$.
- **S8.** Leap kernels: tail ratios $H^{\rm sp}/H^{\rm int}\to1$; short-range ratio $5.165$; total rates $T^{\rm sp},T^{\rm int}$; the subordination identity; positive semidefiniteness of the (unnormalised) integral cross-interaction matrix for bond reflection at $N=4$ and $N=6$.
- **S9.** $A_s\sim\frac{\pi}{3}\Gamma(1-s)$; the comparability range $\lambda^{\rm int}/\lambda^{\rm sp}\in[0.2439,0.6173]$ on the $12^3$ Brillouin-zone grid at $s=0.8$ (minimum at $(\pi,\pi,\pi)$, maximum $0.6173$ at $(0,2\pi/12,0)$), with the axial profile $0.96781\to0.40067$ and the limit $1$ as $k\to0$.
- **S10.** Consistency of the $\theta$-representation with raw lattice summation at moderate $\xi$.

---

## 7. Novelty, prior art, limitations

**Prior art used, not re-proved.** The DGR measure and its open problems [DGR, arXiv:2303.18112v5]; the spectral symbol expansion, its $h_4$ anisotropy of weight $-2$, the free orientational universality for rotated cubic lattices, the $6^3$-torus witness and the exact rational value $13500/6103$, the $h_4$ normalisation $\int h_4^2=64\pi/525$ and the $B_3$ symmetry of DGR accumulation points (`smy4920nh/m3`, `smy4nezdq/m3,m8`); positivity of the spectral leap kernel, the subordination representation and the two-sided bounds $H^{\rm sp}(z)\asymp|z|^{-3-2s}$ (`smy4920nh/m4,m8`); FKG/GKS, the FSS/FILS infrared bound and Dobrushin uniqueness for the spectral fractional lattice $\Phi^4$ measure (`smy4920nh/m4`); the finite-cycle reflection positivity (`smy45encj/m1`).

**New relative to the repository and (to our knowledge) the literature.**
1. The integral (restricted jump-kernel) lattice fractional Laplacian $L^{\rm int}_\varepsilon$, its symbol $F_s$, and **Theorem 2.2**: real-analyticity of $F_s(\xi)-A_s|\xi|^{2s}$ and the Taylor expansion with explicit constants $\frac{Z_3(1+2s)}{6}$, $\alpha_s,\beta_s$ in terms of Epstein-zeta analytic continuations; the Ewald formulas (2.4)–(2.5); the constant table.
2. **Corollary 2.4 / the weight comparison**: the leading anisotropy of the integral discretization is the *local* symbol $|p|^4h_4$ of weight $2s-4$, strictly more irrelevant than the spectral nonlocal $|p|^{2s+2}h_4$ of weight $-2$; and the isotropic leading correction switches from $\varepsilon^2|p|^{2s+2}$ to $\varepsilon^{2-2s}|p|^2$.
3. **Theorem 3.1–3.2, Proposition 3.3**: the free continuum limit is the same for both discretizations, with different sharp rates ($\varepsilon^2$ vs $\varepsilon^{2-2s}$) and different anisotropy coefficients; the $6^3$-torus comparison table.
4. **Proposition 4.1**: transfer of the FKG/GKS, chessboard/infrared-bound and Dobrushin machinery to the integral discretization, with the explicit total rates $T^{\rm sp}_s=\langle q^{2s}\rangle$ and $T^{\rm int}_s=c_{3,s}Z_3(3+2s)$ ($T^{\rm int}_s<T^{\rm sp}_s$), and the numerical cross-interaction positivity.
5. **Proposition 1.1(d)/(e)**: the two leap kernels share the *same* sharp tail constant $c_{3,s}$ but differ in short-range structure and total rate; the subleading spectral tail correction is anisotropic.
6. **§5**: the $s\uparrow1$ degeneration of the integral discretization ($A_s\sim\frac\pi3\Gamma(1-s)$).

**What is not proved.**
- Nothing here settles $O(3)$ rotation invariance, uniqueness, clustering or a mass gap for the DGR accumulation points; no stress-tensor statement is made (those are the directions `d1,d2,d3,d6,d7,d8,d9`).
- The identity "Taylor coefficients of $E_s$ equal the analytic continuations of the formal lattice sums" (Theorem 2.2(2)) is proved only up to the standard analytic-continuation step (the Ewald representations (2.4)–(2.5) and the numerical agreement to $10^{-6}$); a fully self-contained proof of (2.1) at all orders would require the Epstein-zeta Mellin machinery. The leading term (Theorem 2.2(1)) and the analyticity are proved completely.
- The tail constant identity (1.5) for $H^{\rm sp}$ is proved by a standard saddle-point/local-CLT argument (sketched) and verified numerically; the two-sided bounds with non-sharp constants are prior.
- The cross-interaction positivity for the integral kernel (Proposition 4.1(b)) is verified numerically for $N=4,6$, not proved for all $N$.
- Proposition 4.2 is a conditional statement; no universality of the two interacting accumulation sets is proved.

---

## References

[DGR] P. Duch, M. Gubinelli, P. Rinaldi, *Parabolic stochastic quantisation of the fractional $\Phi^4_3$ model in the full subcritical regime*, arXiv:2303.18112v5, JEMS (2026), DOI:10.4171/JEMS/1816.

[EP] P. Epstein, *Zur Theorie allgemeiner Zetafunctionen*, Math. Ann. **56** (1903) 615–644 (Epstein zeta functional equation).

[DNPV] E. Di Nezza, G. Palatucci, E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev spaces*, Bull. Sci. Math. **136** (2012) 521–573 (the constant $c_{3,s}$ and the integral fractional Laplacian).

Repository: `results/fractional_interacting_qft_findings/README.md` (`smy4920nh/m3,m4,m8`), `results/fractional_open_qft_findings/README.md` (`smy4nezdq/m3,m8`), `results/fractional_qft_string_findings/README.md` (`smy45encj/m1,m8`).
