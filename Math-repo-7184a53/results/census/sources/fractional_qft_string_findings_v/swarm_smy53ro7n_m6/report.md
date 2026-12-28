# Periodic fractional memory kernels on the thermal circle: Bernstein-class classification, OS positivity, and sharp zero-mode and transfer-matrix obstructions

**Swarm `smy53ro7n`, member `m6`, direction `d3` (target Q5).**

**Status.** This report gives complete proofs of Theorems A, C, D and Propositions B, E below. The specific massive spectral-fractional kernel in $0+1$ dimensions was already treated in the archived Volume I report `swarm_smy45encj_m1` (the $d=1$ case of its Theorems 1 and 5, with $s=\alpha/2$); that result is imported and quoted, never re-proved or claimed as new. The new content here is the general **if-and-only-if Bernstein/Stieltjes classification of translation-invariant scalar memory kernels with OS/KMS positivity at all temperatures** (Theorem A), its sharp failures for the massless zero-mode-projected periodic Weyl model (Theorem C) and for finite-dimensional transfer matrices (Theorem D), together with the finite-Fourier-spectrum counterexample Proposition E and the anisotropic mode-by-mode extension. Deterministic numerical checks are in `verify.py`; its saved output `verify_output.txt` ends in `ALL CHECKS PASSED`. All classical and archived inputs are separated in §6 and `sources.md`. No literature-priority claim is made.

---

## 0. Summary of results

Let $\beta>0$, $\Omega:=2\pi/\beta$, and let $\omega_n:=\Omega n$ ($n\in\mathbb Z$) be the Matsubara frequencies on the thermal circle $S^1_\beta=\mathbb R/\beta\mathbb Z$. Let $K:\mathbb R\to(0,\infty)$ be even and continuous. We call $K$ a *(translation-invariant Euclidean) memory kernel* and define the periodic covariance and its zero-temperature propagator by

$$
C_{K,\beta}(\tau):=\frac1\beta\sum_{n\in\mathbb Z}\frac{e^{i\omega_n\tau}}{K(\omega_n)},
\qquad
G_K(t):=\frac1{2\pi}\int_{\mathbb R}\frac{e^{i\omega t}}{K(\omega)}\,d\omega .
\tag{0.1}
$$

We work under the regularity hypothesis

$$
\begin{array}{l}
\textbf{(H)}\quad K>0\text{ is even and continuous},\quad 1/K\text{ is bounded on }\mathbb R,\\[1mm]
G_K\in L^1(\mathbb R),\quad
G_K \text{ is continuous on }\mathbb R\setminus\{0\},\quad
|G_K(t)|\le C_K(1+|t|)^{-1-\varepsilon_K}\ \ (|t|\ge1)
\end{array}
\tag{0.2}
$$

for some constants $C_K,\varepsilon_K>0$. (For the power kernels below, $G_K$ is explicit and (H) is elementary; see §4.)

**Theorem A (Bernstein-class dichotomy).** Assume (H). The following are equivalent:

1. **(Thermal reflection positivity for every temperature.)** For every $\beta>0$, the covariance $C_{K,\beta}$ is reflection positive in Euclidean time: for every finite set $t_1,\dots,t_N\in(0,\beta/2)$ and every $c\in\mathbb C^N$,
   $$
   \sum_{i,j=1}^N \overline{c_i}c_j\,C_{K,\beta}(t_i+t_j)\ge0.
   \tag{0.3}
   $$
2. **(Bernstein/Källén--Lehmann class.)** $G_K$ is completely monotone on $(0,\infty)$; equivalently, by Bernstein--Widder, there is a positive Radon measure $\rho_K$ on $(0,\infty)$ such that
   $$
   G_K(t)=\int_0^\infty e^{-Et}\,d\rho_K(E)\quad(t>0),
   \qquad
   \int_0^\infty \frac{d\rho_K(E)}{E}<\infty .
   \tag{0.4}
   $$
3. **(Exact KMS/OS representation.)** For every $\beta>0$ and $0<\tau<\beta$,
   $$
   C_{K,\beta}(\tau)
   =\int_0^\infty\frac{d\rho_K(E)}{1-e^{-\beta E}}
      \bigl(e^{-E\tau}+e^{-E(\beta-\tau)}\bigr)
   =\int_0^\infty\left[(1+n_\beta(E))e^{-E\tau}+n_\beta(E)e^{E\tau}\right]d\rho_K(E),
   \tag{0.5}
   $$
   with $n_\beta(E)=(e^{\beta E}-1)^{-1}$; and the associated centered Gaussian probability measure $\mu_{K,\beta}$ on $\mathcal D'(S^1_\beta)$ is Osterwalder--Schrader reflection positive and reconstructs a positive self-adjoint transfer operator and a KMS state at inverse temperature $\beta$.
4. **(Stieltjes/Bernstein form.)** $1/K(\sqrt z)$ is a Stieltjes function on $\mathbb C\setminus(-\infty,0]$; equivalently there is a Bernstein function $\psi$ with $\psi(0)>0$, $\psi(\infty)=\infty$ and $K(\omega)=\psi(\omega^2)$. In terms of the measure $\rho_K$ in (0.4), this is the explicit Stieltjes identity
   $$
   \frac{1}{K(\omega)}=\int_0^\infty\frac{2E}{E^2+\omega^2}\,d\rho_K(E)
   \qquad(\omega\in\mathbb R).
   \tag{0.6}
   $$

In the terminology of the open problem (A3), condition (0.3) together with positivity of the reconstructed transfer semigroup is exactly the complete-positivity/KMS condition for Euclidean time translations; Theorem A therefore characterizes the full Bernstein/subordination class of translation-invariant scalar memory kernels preserving complete positivity and KMS. The proof is in §§2--3. The forward direction (2)$\Rightarrow$(1),(3) is a direct Laplace-mixture argument; the converse (1)$\Rightarrow$(2) uses the zero-temperature limit $\beta\to\infty$ and Widder's exponential-convexity representation theorem.

**Proposition B (Periodic Weyl fractional derivative; massive/gapped case).** Fix $m>0$, $a>0$ and $0<\alpha\le2$, and set
$$
K_{\alpha,a,m}(\omega):=m^2+a|\omega|^\alpha=\psi(\omega^2),
\qquad
\psi(\lambda)=m^2+a\lambda^{\alpha/2}.
\tag{0.7}
$$
Then $\psi$ is a Bernstein function (with $\psi(0)=m^2>0$, $\psi(\infty)=\infty$), so $K_{\alpha,a,m}$ satisfies Theorem A and the thermal circle Gaussian model is reflection positive and KMS for every $\beta>0$. For $0<\alpha<1$ this is exactly the real quadratic action of the periodic one-sided Weyl derivative: its symbol is
$$
(i\omega_n)^\alpha,\qquad
\int_0^\beta\overline{\phi}\,D_{W,+}^{\alpha}\phi\,d\tau
=\cos\!\Bigl(\frac{\pi\alpha}{2}\Bigr)
 \int_0^\beta\overline{\phi}\,|\partial_\tau|^\alpha\phi\,d\tau
 +(\text{pure imaginary antisymmetric part}),
\tag{0.8}
$$
and $\cos(\pi\alpha/2)>0$, so after dropping the part that vanishes identically on real fields one obtains (0.7) with $a=\cos(\pi\alpha/2)$ (and any positive mass term). For $0<\alpha<2$ there is an explicit positive energy density (imported from Volume I `swarm_smy45encj_m1`, Theorem 1, with $s=\alpha/2$ and the variable change $\lambda=E^2$):
$$
G_K(t)=\int_0^\infty e^{-E|t|}\,
\rho_{\alpha,a,m}(E)\,dE,
\qquad
\rho_{\alpha,a,m}(E)=
\frac{a\sin(\pi\alpha/2)}{\pi}\,
\frac{E^\alpha}{m^4+2a m^2E^\alpha\cos(\pi\alpha/2)+a^2E^{2\alpha}}>0 .
\tag{0.9}
$$
The same statement holds mode by mode for the anisotropic free scalar on $S^1_\beta\times(\mathbb R^{d-1}\text{ or a spatial torus})$ with spatial momentum $\mathbf k$ and mass $M_{\mathbf k}^2=m^2+|\mathbf k|^2$: every spatial mode has kernel $K_{\mathbf k}(\omega)=M_{\mathbf k}^2+a|\omega|^\alpha$ in the class of Theorem A; finite-volume products of reflection-positive Gaussian measures are reflection positive, and the infinite-volume limit preserves reflection positivity.

**Theorem C (Sharp massless zero-mode no-go).** Let $\alpha>0$, and let $C^{(0)}_{\alpha,\beta}$ be the covariance obtained from the massless kernel $K(\omega)=|\omega|^\alpha$ by projecting out the $n=0$ Matsubara mode:
$$
C^{(0)}_{\alpha,\beta}(\tau)
:=\frac1\beta\sum_{n\in\mathbb Z\setminus\{0\}}
\frac{e^{i\omega_n\tau}}{|\omega_n|^\alpha}.
\tag{0.10}
$$
Then at the antipodal point $\tau=\beta/2$,
$$
C^{(0)}_{\alpha,\beta}(\beta/2)
=-\frac{2\eta(\alpha)}{\beta\,\Omega^\alpha}
=-\frac{2}{\beta\,\Omega^\alpha}\sum_{n=1}^\infty\frac{(-1)^{n-1}}{n^\alpha}
=-\frac{2}{\beta\,\Omega^\alpha\,\Gamma(\alpha)}
\int_0^\infty\frac{x^{\alpha-1}}{e^x+1}\,dx<0 .
\tag{0.11}
$$
Hence reflection positivity (0.3) fails for every $\alpha>0$ (in particular for every $0<\alpha<1$). Thus the massless periodic Weyl model cannot be made OS-positive by simply deleting its zero mode; a positive mass/gap (or a different zero-mode prescription not covered by Theorem C) is necessary.

**Theorem D (No finite-dimensional / finite-trace transfer matrix).** Fix $0<\alpha<2$ (in particular $0<\alpha<1$), $m,a>0$, and $K=K_{\alpha,a,m}$ as in (0.7). Then the Källén--Lehmann/Stieltjes measure $\rho_K(E)dE$ in (0.9) is continuous and strictly positive on $(0,\infty)$. Consequently, for every $\beta>0$, $C_{K,\beta}(\tau)$ on $0<\tau<\beta$ is **not** a finite sum of exponentials (nor a finite bilateral Laplace sum with real exponents). In particular, no finite-dimensional/finite-trace positive transfer matrix can reproduce the thermal two-point function. The positive transfer operator supplied by OS reconstruction is necessarily infinite dimensional and has continuous one-particle spectrum $(0,\infty)$.

**Proposition E (Positive Fourier coefficients are not sufficient).** On $S^1_{2\pi}$ ($\Omega=1$), let $c_0,c_1>0$ and consider the finite-spectrum covariance
$$
C(\tau)=c_0+2c_1\cos\tau
\tag{0.12}
$$
whose Fourier coefficients are $c_0$ at $n=0$ and $c_1$ at $n=\pm1$, hence strictly positive and reflection-symmetric ($C(-\tau)=C(\tau)$). Nevertheless $C$ is **not** reflection positive in Euclidean time: the polynomial
$$
f(t)=t^3+\Bigl(6-\frac{3\pi^2}{2}\Bigr)t+\Bigl(\frac{\pi^3}{2}-3\pi\Bigr),
\qquad 0\le t\le\pi,
\tag{0.13}
$$
satisfies
$$
\int_0^\pi f(t)\,dt=0,\qquad
\int_0^\pi f(t)\cos t\,dt=0,\qquad
\int_0^\pi f(t)\sin t\,dt=\frac{\pi(\pi^2-12)}{2}\ne0,
\tag{0.14}
$$
and therefore the reflection form is
$$
\int_0^\pi\!\!\int_0^\pi f(t)f(s)C(t+s)\,dt\,ds
=-2c_1\left(\frac{\pi(\pi^2-12)}2\right)^2<0.
\tag{0.15}
$$
Approximating $f$ by $C_c^\infty((0,\pi))$ gives a legitimate OS test function. Thus positivity of all Fourier coefficients (equivalently, positive definiteness on the full circle) plus KMS symmetry does **not** imply reflection positivity; the infinite Stieltjes/Bernstein structure of Theorem A is essential.

---

## 1. Definitions, conventions, and imported inputs

### 1.1 Periodic Weyl fractional derivatives on the thermal circle

Let $\beta>0$, $\Omega=2\pi/\beta$, and let $e_n(\tau):=e^{i\omega_n\tau}$, $\omega_n=\Omega n$. For $\alpha>0$ we define the left and right periodic Weyl fractional derivatives on smooth periodic functions by their Fourier multipliers (principal branch $z^\alpha=e^{\alpha\log z}$ on $\mathbb C\setminus(-\infty,0]$):
$$
D_{W,\pm}^{\alpha}e_n:=\bigl(\pm i\omega_n\bigr)^\alpha e_n ,
\qquad
|\partial_\tau|^\alpha e_n:=|\omega_n|^\alpha e_n .
\tag{1.1}
$$
For real-valued $\phi=\sum_n\phi_ne_n$ ($\phi_{-n}=\overline{\phi_n}$), the associated quadratic form is real and, pairing $n$ with $-n$,
$$
\int_0^\beta \overline{\phi}\,D_{W,+}^{\alpha}\phi\,d\tau
=\sum_{n\ne0}(i\omega_n)^\alpha|\phi_n|^2
=2\cos\Bigl(\frac{\pi\alpha}{2}\Bigr)\sum_{n\ge1}|\omega_n|^\alpha|\phi_n|^2 ,
\tag{1.2}
$$
while the imaginary parts of $n$ and $-n$ cancel. Equivalently, the Hermitian part of the symbol $(i\omega_n)^\alpha$ is $\cos(\pi\alpha/2)|\omega_n|^\alpha$. For $0<\alpha<1$, $\cos(\pi\alpha/2)>0$, so the real part of the one-sided Weyl action is a positive multiple of the self-adjoint spectral action $|\partial_\tau|^\alpha$. For $1<\alpha<2$, $\cos(\pi\alpha/2)<0$: the one-sided Hermitian form is negative, whereas the self-adjoint $|\partial_\tau|^\alpha$ action remains positive; we keep the two notions distinct. For $\alpha\in2\mathbb N$, $D_{W,+}^\alpha=\partial_\tau^\alpha$; otherwise its spectrum is complex and the antisymmetric imaginary part cannot appear in a real Euclidean Gaussian action (it would make the action complex).

### 1.2 Memory kernels, covariance, and the standing hypothesis (H)

Given an even continuous $K:\mathbb R\to(0,\infty)$, we define $G_K$ and $C_{K,\beta}$ by (0.1). Since $K$ is even, $G_K$ is real and even whenever the transform is defined. We always assume (H), namely:
* $1/K$ is bounded on $\mathbb R$ (so $K$ is bounded away from $0$; in particular $K(0)>0$ and the zero mode is Gaussian);
* the inverse Fourier transform $G_K$ of $1/K$ (in $\mathcal S'$) is a continuous function on $\mathbb R\setminus\{0\}$, belongs to $L^1(\mathbb R)$, and obeys
  $$
  |G_K(t)|\le C_K(1+|t|)^{-1-\varepsilon_K}\quad(|t|\ge1),\qquad C_K,\varepsilon_K>0 .
  \tag{1.3}
  $$

Under (H), Poisson summation is valid: for $0<\tau<\beta$ the series
$$
\sum_{k\in\mathbb Z}G_K(\tau+k\beta)
\tag{1.4}
$$
converges absolutely (by (1.3)), is continuous on $(0,\beta)$, and has Fourier coefficients
$$
\frac1\beta\int_0^\beta\sum_{k\in\mathbb Z}G_K(\tau+k\beta)\,e^{-i\omega_n\tau}\,d\tau
=\frac1\beta\int_{\mathbb R}G_K(u)e^{-i\omega_nu}\,du
=\frac1{\beta K(\omega_n)} .
$$
Hence
$$
C_{K,\beta}(\tau)=\sum_{k\in\mathbb Z}G_K(\tau+k\beta),\qquad 0<\tau<\beta .
\tag{1.5}
$$
Moreover $c_n:=1/(\beta K(\omega_n))>0$, $c_{-n}=c_n$, and $(c_n)$ is bounded. Therefore there is a centered stationary Gaussian Borel probability measure $\mu_{K,\beta}$ on $\mathcal D'(S^1_\beta)$ (indeed on the Sobolev space $H^{-r}(S^1_\beta)$ for every $r>1/2$) with covariance $C_{K,\beta}$. An explicit construction is the random Fourier series
$$
\phi(\tau)=\sqrt{c_0}\,\xi_0+\sum_{n=1}^\infty\sqrt{2c_n}\bigl(a_n\cos\omega_n\tau+b_n\sin\omega_n\tau\bigr),
\tag{1.6}
$$
with $\xi_0,a_n,b_n$ independent standard real Gaussian variables; since $c_n$ is bounded and $\sum_{n\ge1}(1+n^2)^{-r}<\infty$ for $r>1/2$, the series converges in $H^{-r}(S^1_\beta)$ almost surely. Its covariance is
$$
\mathbb E[\phi(\tau)\phi(\sigma)]
=c_0+2\sum_{n\ge1}c_n\cos\omega_n(\tau-\sigma)
=\sum_{n\in\mathbb Z}c_ne^{i\omega_n(\tau-\sigma)}
=C_{K,\beta}(\tau-\sigma).
\tag{1.7}
$$
This verifies existence of the Gaussian measure in (H) without distributional subtleties.

### 1.3 Imported classical and archived facts

We use the following explicitly identified inputs; none is claimed as new.

* **(C1) Bernstein--Widder theorem.** A function $G\in C^\infty(0,\infty)$ is completely monotone, i.e. $(-1)^kG^{(k)}(t)\ge0$ for all $k\ge0$, $t>0$, iff $G(t)=\int_0^\infty e^{-Et}\,d\rho(E)$ for a positive measure $\rho$ on $[0,\infty)$. If $G\in L^1(0,\infty)$ and $G$ is represented this way, then $\int_0^\infty E^{-1}d\rho(E)=\int_0^\infty G(t)\,dt<\infty$, so $\rho(\{0\})=0$. (Widder, *The Laplace Transform*, 1941; standard.)
* **(C2) Widder's exponential-convexity theorem.** A continuous function $G:(0,\infty)\to\mathbb R$ satisfies $\sum_{i,j}c_ic_jG(t_i+t_j)\ge0$ for all finite $t_i>0$, $c_i\in\mathbb R$, iff there is a positive Radon measure $\nu$ on $\mathbb R$ with $G(t)=\int_{\mathbb R}e^{\lambda t}\,d\nu(\lambda)$ for all $t>0$. The representing measure is unique. (Widder 1941; see also the standard terminology “Hankel positive definite/exponentially convex”.)
* **(C3) Stieltjes--Bernstein correspondence.** A positive function $F$ on $(0,\infty)$ is Stieltjes (analytic on $\mathbb C\setminus(-\infty,0]$, positive on $(0,\infty)$, $\operatorname{Im}F(z)\le0$ for $\operatorname{Im}z>0$) iff $F(z)=a_0+\int_{[0,\infty)}(z+\lambda)^{-1}\,d\mu(\lambda)$ with $a_0\ge0$ and $\mu\ge0$; a positive function $\psi$ is Bernstein iff $\psi(z)=a+bz+\int_{(0,\infty)}(1-e^{-zt})\,d\nu(t)$ with $a,b\ge0$ and Lévy measure $\nu$ satisfying $\int\min(1,t)\,d\nu(t)<\infty$. Standard: $F$ Stieltjes positive iff $1/F$ is Bernstein. (Schilling--Song--Vondráček, *Bernstein Functions*, 2nd ed., de Gruyter 2012, Chap. 2; standard.)
* **(C4) Osterwalder--Schrader reconstruction.** A reflection-positive, rotation-invariant Euclidean Gaussian measure on the cylinder $S^1_\beta$ (with reflection $\theta(\tau)=-\tau$ and tempered/growth control) reconstructs a Hilbert space with a positive self-adjoint transfer operator $T(a)=e^{-aH}$, $H\ge0$, implementing Euclidean time translations, and a KMS state at inverse temperature $\beta$. (Osterwalder--Schrader, Comm. Math. Phys. 31 (1973) 83--112 and 42 (1975) 281--305; Glimm--Jaffe, *Quantum Physics*, 1987.)
* **(C5) Gaussian chaos density.** For a centered Gaussian measure on a real nuclear space, the linear span of the exponentials $e^{L_f(\phi)}$ with $L_f(\phi)=\int\phi(t)f(t)\,dt$, $f$ smooth compactly supported, is dense in $L^2(\mu_+)$. This follows from the Wiener chaos decomposition (derivatives with respect to $f$ generate all Wick polynomials). Standard.

**Archived inputs.**

* **(A1) Volume I, `swarm_smy45encj_m1` (Theorem 1 and Theorem 5, thermal circle).** In `results/fractional_qft_string_findings/swarm_smy45encj_m1/report.tex`, Theorem 1 proves for $0<s\le1$ and $\mu>0$ the Stieltjes representation
  $$
  \frac{1}{z^s+\mu^{2s}}=\int_0^\infty\frac{\rho_{s,\mu}(\lambda)}{z+\lambda}\,d\lambda,
  \qquad
  \rho_{s,\mu}(\lambda)=\frac{\sin(\pi s)}{\pi}\frac{\lambda^s}{\mu^{4s}+2\mu^{2s}\lambda^s\cos(\pi s)+\lambda^{2s}}>0 .
  \tag{1.8}
  $$
  Its $d=1$ thermal formula (Theorem 5 of that report) gives reflection positivity and OS reconstruction for the $0+1$-dimensional spectral fractional kernel with symbol $1/(|\omega|^{2s}+\mu^{2s})$; with $s=\alpha/2$, $0<\alpha\le2$, and $\mu^{2s}=m^2/a$ after rescaling by $a$, the energy density is (0.9). We use (1.8) only as an imported fact and specialize it to (0.9); the massive $0+1$-dimensional existence statement is therefore **archived**, not new here.
* **(A2) Volume I, `swarm_smy45encj_m3`; and `results/fractional_general_relativity_findings.tex`, §6.** Anchored Caputo/RL derivatives have a nonzero seam defect on $S^1_\beta$ and do not descend to periodic functions; only translation-invariant fractional derivatives are Fourier multipliers. Likewise the finite $N=2,3$ Caputo covariance no-gos are archived. These facts are quoted only as background for the choice of the periodic Weyl operator; they are not used in the proofs below.
* **(A3) Volume I, `swarm_smy45encj_m8`, §7 item 6.** This is the source of the open problem addressed here: determine whether the periodic Weyl fractional derivative with $0<\alpha<1$ gives a positive transfer matrix/OS measure on the thermal circle, and characterize the Bernstein/subordination class of memory kernels preserving complete positivity and KMS. We answer both parts: massive power kernels are in the positive class (Proposition B, essentially archived for the self-adjoint case by (A1) and extended here by the general classification), the massless zero-mode projection fails (Theorem C), and the general class is exactly the Bernstein/Stieltjes class of Theorem A.

---

## 2. From the Bernstein/Stieltjes class to thermal reflection positivity

Throughout this section assume (H) and that $G_K$ is completely monotone, so (0.4) holds with a positive measure $\rho_K$ on $(0,\infty)$ satisfying $\int E^{-1}d\rho_K(E)<\infty$ by (C1). For brevity write $\rho\equiv\rho_K$.

### 2.1 Exact thermal circle representation

**Lemma 1.** Assume (H) and (0.4). Then for every $\beta>0$ and every $0<\tau<\beta$,
$$
C_{K,\beta}(\tau)
=\int_0^\infty\frac{d\rho(E)}{1-e^{-\beta E}}
  \bigl(e^{-E\tau}+e^{-E(\beta-\tau)}\bigr),
\tag{2.1}
$$
and both integrals converge absolutely. Equivalently, with $n_\beta(E)=(e^{\beta E}-1)^{-1}$,
$$
C_{K,\beta}(\tau)
=\int_0^\infty\left[(1+n_\beta(E))e^{-E\tau}+n_\beta(E)e^{E\tau}\right]d\rho(E).
\tag{2.2}
$$

**Proof.** By (1.5), for $0<\tau<\beta$,
$$
C_{K,\beta}(\tau)=\sum_{k\in\mathbb Z}G_K(\tau+k\beta).
$$
Inserting $G_K(u)=\int_0^\infty e^{-E|u|}d\rho(E)$ (valid for $u\ne0$; the terms $u=\tau+k\beta$ never vanish for $0<\tau<\beta$) gives, since all summands are non-negative,
$$
C_{K,\beta}(\tau)
=\int_0^\infty\sum_{k\in\mathbb Z}e^{-E|\tau+k\beta|}\,d\rho(E)
=\int_0^\infty\left[
e^{-E\tau}+e^{-E(\beta-\tau)}
+\sum_{j=1}^\infty\bigl(e^{-E(\tau+j\beta)}+e^{-E((j+1)\beta-\tau)}\bigr)
\right]d\rho(E).
$$
For $j\ge1$ the terms sum geometrically:
$$
\sum_{j=0}^\infty e^{-E(\tau+j\beta)}=e^{-E\tau}\sum_{j=0}^\infty e^{-j\beta E}=\frac{e^{-E\tau}}{1-e^{-\beta E}},
$$
and similarly the terms with $(j+1)\beta-\tau$ give
$$
\sum_{j=0}^\infty e^{-E((j+1)\beta-\tau)}=e^{-E(\beta-\tau)}\sum_{j=0}^\infty e^{-j\beta E}=\frac{e^{-E(\beta-\tau)}}{1-e^{-\beta E}}.
$$
This is (2.1). The representation (2.2) is the same identity using $(1+n_\beta)e^{-E\tau}+n_\beta e^{E\tau}=(1-e^{-\beta E})^{-1}[e^{-E(\beta-\tau)}+e^{-E\tau}]$ (verify by multiplying by $e^{\beta E}-1$). Absolute convergence: for $\tau>0$, $E\to\infty$ is controlled by $e^{-E\min(\tau,\beta-\tau)}$, and $E\downarrow0$ by $\int E^{-1}d\rho(E)<\infty$ because $(1-e^{-\beta E})^{-1}(e^{-E\tau}+e^{-E(\beta-\tau)})\sim 2/(\beta E)$. $\square$

Note that (2.2) is the standard KMS spectral representation with Bose factor $n_\beta(E)$ and positive spectral measure $\rho$. It exhibits the KMS symmetry $C_{K,\beta}(\beta-\tau)=C_{K,\beta}(\tau)$ and periodicity explicitly.

### 2.2 Reflection positivity of finite Hankel kernels

For $f\in C_c^\infty((0,\beta/2))$ real, the OS two-point form is
$$
Q_{K,\beta}(f)
:=\int_0^{\beta/2}\!\!\int_0^{\beta/2}
 f(t)f(s)\,C_{K,\beta}(t+s)\,dt\,ds .
\tag{2.3}
$$
(The argument is $t+s$ because reflection maps $s\mapsto-s$ and $C$ is even.)

**Lemma 2.** Under the assumptions of Lemma 1, for every finite set $t_1,\dots,t_N\in(0,\beta/2)$ and every $c\in\mathbb C^N$,
$$
\sum_{i,j=1}^N\overline{c_i}c_j\,C_{K,\beta}(t_i+t_j)
=\int_0^\infty\frac{d\rho(E)}{1-e^{-\beta E}}
\left(
\left|\sum_{i=1}^N c_i e^{-Et_i}\right|^2
+
\left|\sum_{i=1}^N c_i e^{-E(\beta/2-t_i)}\right|^2
\right)\ge0.
\tag{2.4}
$$
In particular $Q_{K,\beta}(f)\ge0$ for every real $f\in C_c^\infty((0,\beta/2))$.

**Proof.** Since $0<t_i<\beta/2$, we have $0<t_i+t_j<\beta$, and
$$
\beta-t_i-t_j=\Bigl(\frac\beta2-t_i\Bigr)+\Bigl(\frac\beta2-t_j\Bigr).
$$
By (2.1),
$$
C_{K,\beta}(t_i+t_j)=\int_0^\infty\frac{d\rho(E)}{1-e^{-\beta E}}
\left(e^{-E(t_i+t_j)}+e^{-E(\beta-t_i-t_j)}\right)
=\int_0^\infty\frac{d\rho(E)}{1-e^{-\beta E}}
\left(e^{-Et_i}e^{-Et_j}+e^{-E(\beta/2-t_i)}e^{-E(\beta/2-t_j)}\right).
$$
Multiplying by $\overline{c_i}c_j$ and summing gives exactly (2.4). For $f\in C_c^\infty$, approximate the integral by Riemann sums over points $t_i\in(0,\beta/2)$: the integrand in (2.3) is continuous on $(\operatorname{supp}f)^2$, so Riemann sums converge and preserve non-negativity. $\square$

### 2.3 Full OS positivity of the Gaussian measure

The finite Hankel positivity (2.4) controls the one-particle (linear-field) OS inner product. For a Gaussian measure, positivity of the linear-field (two-point) OS form implies OS positivity on the whole algebra; we give the explicit argument via exponentials.

Let $f_1,\dots,f_N\in C_c^\infty((0,\beta/2))$ be real and let $L_f(\phi):=\int_0^\beta\phi(t)f(t)\,dt$. Denote by $\Theta$ the reflection action on functions of $\phi$:
$$
(\Theta F)(\phi):=F(\phi\circ\theta),
\qquad (\phi\circ\theta)(t)=\phi(-t).
\tag{2.5}
$$
Then $\Theta(e^{L_f})=e^{L_{\theta f}}$ with $(\theta f)(t)=f(-t)$.

**Lemma 3 (Gaussian OS positivity).** Assume (H), (0.4), and let $\mu_{K,\beta}$ be the centered Gaussian measure constructed in §1.2. Then for every $F$ in the complex linear span of $\{e^{L_f}:f\in C_c^\infty((0,\beta/2))\}$,
$$
\int_{H^{-r}(S^1_\beta)}\overline{(\Theta F)(\phi)}\,F(\phi)\,d\mu_{K,\beta}(\phi)\ge0.
\tag{2.6}
$$
By the density (C5), the OS form extends to the full half-space $L^2$-space; hence $\mu_{K,\beta}$ is reflection positive.

**Proof.** It suffices to prove (2.6) for $F=\sum_j c_j e^{L_{f_j}}$ with real $f_j$ and complex $c_j$. Put $A_{jk}:=A(f_j,f_k)$ where
$$
A(f,g):=\int_0^{\beta/2}\!\!\int_0^{\beta/2}f(t)g(s)\,C_{K,\beta}(t+s)\,dt\,ds .
\tag{2.7}
$$
By Lemma 2 the matrix $A=(A_{jk})$ is positive semidefinite (take $c$ supported on $f_j$ as finite sums of bump functions). Since $L_{f_j}$ are jointly centered Gaussian,
$$
\mathbb E[L_{f_j}L_{f_k}]
=\int_0^\beta\!\!\int_0^\beta f_j(t)f_k(s)C_{K,\beta}(t-s)\,dt\,ds
=:\langle f_j,f_k\rangle_C .
$$
The law of $\phi$ is reflection invariant, so $\|f_j\|_C^2=\|\theta f_j\|_C^2$, and
$$
\mathbb E[L_{\theta f_j}L_{f_k}]
=\int_0^{\beta/2}\!\!\int_0^{\beta/2}f_j(-t)f_k(s)C_{K,\beta}(t-s)\,dt\,ds
=A(f_j,f_k),
$$
where $u=-t$ and evenness of $C$ were used. Therefore
$$
\mathbb E[L_{\theta f_j}+L_{f_k}]^2
=\|f_j\|_C^2+\|f_k\|_C^2+2A_{jk}.
$$
By standard Gaussian integration, for any real linear functional $L$,
$\mathbb E[e^{L}]=\exp(\frac12\mathbb E[L^2])$. Hence
$$
\begin{aligned}
\int\overline{(\Theta F)}F\,d\mu_{K,\beta}
&=\sum_{j,k}\overline{c_j}c_k\,
   \mathbb E[e^{L_{\theta f_j}+L_{f_k}}]\\
&=\sum_{j,k}\overline{c_j}c_k\,
   e^{\frac12\|f_j\|_C^2}e^{\frac12\|f_k\|_C^2} e^{A_{jk}}\\
&=\sum_{j,k}\overline{d_j}d_k\, e^{A_{jk}},
\qquad d_j:=c_j e^{\frac12\|f_j\|_C^2}.
\end{aligned}
\tag{2.8}
$$
Now $A$ is a real symmetric positive semidefinite matrix. By the Schur product theorem, every Hadamard power $A^{\circ m}$ (entrywise $m$-th power) is positive semidefinite for $m\ge0$ (with $A^{\circ0}$ the all-ones matrix, rank one and PSD). Therefore
$$
e^{A}=\sum_{m=0}^\infty\frac{A^{\circ m}}{m!}
\tag{2.9}
$$
is a convergent sum of PSD matrices, hence PSD. Thus (2.8) is non-negative. Lemma 2 and (C5) extend the inequality to all $F$ in the half-space $L^2$-closure. $\square$

**Remark 4 (Why the exponential argument is needed).** Positivity of $Q_{K,\beta}(f)$ for linear fields alone is the $n=1$ Gaussian chaos; Lemma 3 shows all Wick products are positive, because the exponential generating matrix $e^A$ is PSD whenever $A$ is PSD. This is standard for bosonic Gaussian measures; no fermionic sign issue occurs.

Combining Lemmas 1--3 yields the forward implications (2)$\Rightarrow$(1) and (2)$\Rightarrow$(3) of Theorem A. The existence of a positive self-adjoint transfer operator is the OS reconstruction (C4): the measure is stationary under rotations $\tau\mapsto\tau+a$ (because $C_{K,\beta}$ depends only on $\tau-\sigma$), reflection invariant and reflection positive, and has the regularity/growth bound needed for the thermal OS theorem in $0+1$ dimensions (its Fourier coefficients are bounded and it is a Borel Gaussian measure on $H^{-r}$). The KMS two-point function is (2.2). This proves (2)$\Rightarrow$(1),(3).

### 2.4 Stieltjes identity

Under the assumptions of Lemma 1, because $G_K\in L^1(\mathbb R)$ and (0.4) holds, Tonelli's theorem gives
$$
\int_{\mathbb R}|G_K(t)|\,dt
=\int_0^\infty\left(\int_{\mathbb R}e^{-E|t|}\,dt\right)d\rho(E)
=2\int_0^\infty\frac{d\rho(E)}{E}<\infty .
\tag{2.10}
$$
Taking Fourier transforms,
$$
\frac{1}{K(\omega)}
=\int_{\mathbb R}e^{-i\omega t}G_K(t)\,dt
=\int_0^\infty\left(\int_{\mathbb R}e^{-i\omega t}e^{-E|t|}\,dt\right)d\rho(E)
=\int_0^\infty\frac{2E}{E^2+\omega^2}\,d\rho(E).
\tag{2.11}
$$
The interchange is justified by absolute convergence. For $\omega\ne0$ split the integral at $E=1$: for $0<E\le1$ one has $2E/(E^2+\omega^2)\le 2E/\omega^2$ and $\int_0^1 E\,d\rho(E)\le\int_0^1E^{-1}d\rho(E)<\infty$; for $E\ge1$ one has $2E/(E^2+\omega^2)\le 2/E$ and $\int_1^\infty E^{-1}d\rho(E)<\infty$. Thus the Stieltjes integral converges absolutely. Equation (2.11) is (0.6). Under standard Stieltjes theory (C3), $F(z):=1/K(\sqrt z)$ is a Stieltjes function on $\mathbb C\setminus(-\infty,0]$: extend (2.11) to complex $z$ via $\int 2E/(E^2+z)d\rho(E)$; for $\operatorname{Im}z>0$ the integrand has negative imaginary part, and dominated convergence on compact subsets of the slit plane gives analyticity and $\operatorname{Im}F\le0$. Since $G_K\in L^1$ implies $1/K(\omega)\to0$ as $|\omega|\to\infty$ by Riemann--Lebesgue, $F(\infty)=0$; hence $K(\sqrt z)=1/F(z)$ is a Bernstein function with $K(0)>0$ and $K(\infty)=\infty$ by (C3). This proves (2)$\Rightarrow$(4).

Conversely, assume (4), i.e. $F(z):=1/K(\sqrt z)$ is Stieltjes with $F(\infty)=0$ (the latter follows from $1/K\in C_0(\mathbb R)$ under (H)). By (C3) there is a positive measure $\nu$ on $(0,\infty)$ with $F(z)=\int_{(0,\infty)}(z+\lambda)^{-1}d\nu(\lambda)$. Let $\rho$ be the positive measure on $(0,\infty)$ defined by
$$
\int_{(0,\infty)}h(E)\,d\rho(E):=\int_{(0,\infty)}\frac{h(\sqrt\lambda)}{2\sqrt\lambda}\,d\nu(\lambda)
\qquad(h\ge0\text{ Borel}).
$$
The finiteness $F(0)=1/K(0)<\infty$ gives $\int E^{-1}d\rho(E)=\frac12\int\lambda^{-1}d\nu(\lambda)<\infty$, and changing variables $\lambda=E^2$ yields (0.6). The inverse Fourier transform of $(E^2+\omega^2)^{-1}$ is $e^{-E|t|}/(2E)$, so the inverse Fourier transform of $1/K$ is $\int_0^\infty e^{-E|t|}d\rho(E)$, which by uniqueness of the Fourier transform equals $G_K(t)$; hence (2) holds. Under (C3), (4) is also equivalent to $K(\sqrt z)=1/F(z)$ being Bernstein, i.e. $K(\omega)=\psi(\omega^2)$ for a Bernstein function $\psi$ with $\psi(0)>0$, $\psi(\infty)=\infty$. This completes the equivalences in Theorem A.

---

## 3. Converse: thermal OS positivity at all temperatures forces the Bernstein class

We now prove (1)$\Rightarrow$(2) of Theorem A.

**Lemma 5 (Zero-temperature limit).** Assume (H). For every fixed $u>0$,
$$
\lim_{\beta\to\infty}C_{K,\beta}(u)=G_K(u).
\tag{3.1}
$$

**Proof.** By (1.5),
$$
C_{K,\beta}(u)-G_K(u)=\sum_{k\in\mathbb Z\setminus\{0\}}G_K(u+k\beta).
$$
For $\beta>2u$ and $k\ge1$, $|u+k\beta|\ge k\beta\ge \frac12(u+k\beta)$; for $k\le-1$, $|u+k\beta|=|k|\beta-u\ge |k|\beta/2\ge \frac12(u+|k|\beta)$ (since $\beta>2u$). Hence by (1.3),
$$
\left|\sum_{k\ne0}G_K(u+k\beta)\right|
\le C_K\sum_{k\in\mathbb Z\setminus\{0\}}\left(1+|u+k\beta|\right)^{-1-\varepsilon_K}
\le C'_K\beta^{-1-\varepsilon_K}\sum_{k\ge1}k^{-1-\varepsilon_K}\longrightarrow0 .
\tag{3.2}
$$
$\square$

**Proof of (1)$\Rightarrow$(2).** Assume (H) and (0.3) for every $\beta>0$. Fix $N\ge1$, real $t_1,\dots,t_N>0$ and real $c_1,\dots,c_N$. Choose $\beta>4\max_i t_i$. Then $t_i\in(0,\beta/2)$ and $t_i+t_j\in(0,\beta)$ for all $i,j$; by (0.3),
$$
\sum_{i,j=1}^Nc_ic_j\,C_{K,\beta}(t_i+t_j)\ge0 .
$$
Letting $\beta\to\infty$ and using Lemma 5,
$$
\sum_{i,j=1}^Nc_ic_j\,G_K(t_i+t_j)\ge0 .
\tag{3.3}
$$
Thus the continuous function $G_K$ on $(0,\infty)$ is exponentially convex. By Widder's theorem (C2), there is a positive Radon measure $\nu$ on $\mathbb R$ with
$$
G_K(t)=\int_{\mathbb R}e^{\lambda t}\,d\nu(\lambda)\qquad(t>0).
\tag{3.4}
$$
By (H), $G_K(t)\to0$ as $t\to\infty$ (from $|G_K(t)|\le C_K(1+t)^{-1-\varepsilon_K}$). If $\nu((0,\infty))>0$, then for all $t>0$
$$
G_K(t)\ge\int_{(0,\infty)}e^{\lambda t}\,d\nu(\lambda)\ge\nu((0,\infty))>0,
$$
contradicting $G_K(t)\to0$. Similarly an atom at $\lambda=0$ would give the positive constant $\nu(\{0\})$, also contradicting $G_K(t)\to0$. Therefore $\operatorname{supp}\nu\subset(-\infty,0)$ and $\nu$ has no atom at $0$. Set $\rho(E):=\nu(-\infty,-E]$ for $E>0$ (the pushforward under $E=-\lambda$); then
$$
G_K(t)=\int_0^\infty e^{-Et}\,d\rho(E),
$$
so $G_K$ is completely monotone. Moreover $G_K\in L^1(0,\infty)$ gives $\int E^{-1}d\rho(E)<\infty$ by Tonelli, as in (2.10). This proves (1)$\Rightarrow$(2), and completes the proof of Theorem A. $\square$

**Remark 6 (Why the zero-temperature limit is essential).** The equivalence in Theorem A uses all $\beta>0$ (equivalently the existence of a single zero-temperature Laplace measure $\rho_K$ compatible with every temperature). For a fixed single $\beta$, applying Widder's theorem on the finite interval $(0,\beta)$ only produces *some* bilateral Laplace measure $\nu_\beta$ on $\mathbb R$ for the function $C_{K,\beta}$; compatibility with the Matsubara rule (0.1) and detailed balance is what forces the unique $\rho_K$ and yields Theorem A. For general stationary covariances with positive Fourier coefficients, a single-temperature positivity check is even less sufficient: Proposition E gives an explicit finite-spectrum covariance with all Fourier coefficients positive that fails reflection positivity. We do not attempt to classify general single-temperature kernels here.

---

## 4. The periodic Weyl fractional derivative

### 4.1 Real quadratic action and reduction to a memory kernel

Let $0<\alpha<1$ and $m>0$. The periodic Weyl derivative $D_{W,+}^\alpha$ has symbol $(i\omega_n)^\alpha$; for a real field $\phi$ the quadratic form is given by (1.2). Its Hermitian part is
$$
\frac12(D_{W,+}^{\alpha}+D_{W,+}^{\alpha\,*})\phi
\quad\text{has symbol}\quad \cos\Bigl(\frac{\pi\alpha}{2}\Bigr)|\omega_n|^\alpha .
$$
Since $0<\alpha<1$, $c_\alpha:=\cos(\pi\alpha/2)>0$. Thus the real Euclidean kinetic action, after multiplying by the irrelevant positive constant $1/c_\alpha$ if desired, is
$$
S_{\alpha,m}[\phi]
=\frac12\sum_{n\in\mathbb Z}\bigl(m^2+c_\alpha|\omega_n|^\alpha\bigr)|\phi_n|^2 ,
\tag{4.1}
$$
which is exactly the Gaussian model with kernel
$$
K(\omega)=m^2+a|\omega|^\alpha,\qquad a:=c_\alpha>0 .
\tag{4.2}
$$
The antisymmetric imaginary part of $(i\omega_n)^\alpha$ is not a real symmetric form and cannot be part of a real Euclidean action. At $\alpha=1$, $c_\alpha=0$ and the one-sided derivative is anti-Hermitian; the self-adjoint $|\partial_\tau|^\alpha$ action is a separate positive operator. We also note that for $1<\alpha<2$, $c_\alpha<0$, so the one-sided Weyl real form is negative whereas the self-adjoint $|\partial_\tau|^\alpha$ model is still positive and in the Bernstein class (0.7) for $\alpha\le2$; this sign distinction is the content of the archived sign observation (A2)/(A3), extended here by the OS classification.

### 4.2 Membership in the Bernstein class and explicit density

Let $0<\alpha\le2$, $m,a>0$, and $K(\omega)=m^2+a|\omega|^\alpha$. We claim $K$ satisfies the Bernstein-class condition of Theorem A. Indeed, with $z=\omega^2$,
$$
K(\omega)=\psi(\omega^2),\qquad \psi(\lambda)=m^2+a\lambda^{\alpha/2}.
$$
For $\alpha/2\in(0,1]$, the function $\lambda\mapsto\lambda^{\alpha/2}$ is Bernstein: its derivative $(\alpha/2)\lambda^{\alpha/2-1}$ is completely monotone on $(0,\infty)$, and it vanishes at $0$ and tends to $\infty$; adding the positive constant $m^2$ preserves the Bernstein property (C3). Therefore $F(z)=1/\psi(z)$ is Stieltjes, and equivalently $K$ is in the class of Theorem A (by (C3) or directly by the imported Stieltjes formula (1.8) of (A1)). For $0<\alpha<2$, the energy density in (0.4) is explicitly (0.9):
$$
\rho_{\alpha,a,m}(E)
=\frac{a\sin(\pi\alpha/2)}{\pi}
\frac{E^\alpha}{m^4+2a m^2E^\alpha\cos(\pi\alpha/2)+a^2E^{2\alpha}}>0,
\tag{4.3}
$$
which is the archived density (1.8) with $s=\alpha/2$, $\mu^{2s}=m^2/a$, expressed in the energy variable $E=\sqrt\lambda$; positivity is immediate since $\sin(\pi\alpha/2)>0$ and the denominator is $|m^2+aE^\alpha e^{i\pi\alpha/2}|^2>0$. At $\alpha=2$, $\rho_{\alpha,a,m}$ reduces to the atom $\delta_{E_0}/(2m\sqrt a)$ with $E_0=m/\sqrt a$, giving the local exponential covariance $G_K(t)=e^{-E_0|t|}/(2m\sqrt a)$, the standard local free scalar in $0+1$ dimensions.

The hypothesis (H) is also verified directly from (4.3): $1/K$ is bounded; the asymptotics of $\rho_{\alpha,a,m}$ are
$$
\rho_{\alpha,a,m}(E)\sim \frac{a\sin(\pi\alpha/2)}{\pi m^4}E^\alpha\quad(E\downarrow0),
\qquad
\rho_{\alpha,a,m}(E)\sim \frac{\sin(\pi\alpha/2)}{a\pi}E^{-\alpha}\quad(E\to\infty),
\tag{4.4}
$$
so for $0<\alpha<1$:
$$
G_K(t)\sim \frac{\sin(\pi\alpha/2)\Gamma(1-\alpha)}{a\pi}|t|^{\alpha-1}
\quad(t\to0),\qquad
G_K(t)\sim \frac{a\sin(\pi\alpha/2)\Gamma(1+\alpha)}{\pi m^4}|t|^{-1-\alpha}
\quad(t\to\infty);
\tag{4.5}
$$
hence $G_K$ is continuous on $\mathbb R\setminus\{0\}$, integrable near $0$ (exponent $\alpha-1>-1$) and decays like $|t|^{-1-\alpha}$ at infinity. The cases $\alpha=1$ (logarithmic singularity at $0$) and $1<\alpha<2$ are similar. Thus (H) holds and Theorem A gives reflection positivity, the KMS representation (0.5), and a positive transfer operator for every $\beta>0$ and every $m,a>0$. In particular, for $0<\alpha<1$ the periodic one-sided Weyl derivative's real Euclidean action (4.1) has a reflection-positive Gaussian measure and a positive transfer operator. This is the affirmative answer to the massive/gapped part of Q5.

### 4.3 Mode-by-mode anisotropic extension

The same argument applies to a free scalar on $S^1_\beta\times\mathbb R^{d-1}$ (or a spatial torus) with anisotropic kinetic operator
$$
K_{\mathbf k}(\omega):=m^2+|\mathbf k|^2+a|\omega|^\alpha
=\psi_{\mathbf k}(\omega^2),
\qquad \psi_{\mathbf k}(\lambda):=M_{\mathbf k}^2+a\lambda^{\alpha/2},
\quad M_{\mathbf k}^2:=m^2+|\mathbf k|^2>0.
\tag{4.6}
$$
For each fixed spatial momentum $\mathbf k$, $\psi_{\mathbf k}$ is Bernstein for $\alpha\le2$, so the temporal factor is reflection positive by Theorem A with mass $M_{\mathbf k}$. For a spatial torus, the Gaussian measure factorizes as a product over discrete $\mathbf k$; a tensor product of reflection-positive Gaussian measures (with reflection only in time) is reflection positive, since the OS form factors and each factor is non-negative. For continuum space, take the finite-volume torus limit; reflection positivity is preserved under weak limits of Gaussian measures with covariances converging pointwise (or in distributions). Thus the anisotropic fractional-time scalar (with positive mass or spatial gap) is OS-positive for $0<\alpha\le2$, extending the archived isotropic $d=1$ result (A1) mode by mode to the anisotropic operator. For $0<\alpha<1$ and $m=0$ on a torus with $\mathbf k=0$ mode, one needs a nonzero spatial gap or a zero-mode prescription (see Theorem C for the pure temporal obstruction).

### 4.4 Outside the range $\alpha>2$

For $\alpha>2$, the function $\lambda^{\alpha/2}$ is not Bernstein and $1/(m^2+a|\omega|^\alpha)$ (with $z=\omega^2$) fails the Stieltjes property. In the special case $a=1$, $\alpha=2s$ with $s>1$, this is exactly the archived no-go of Volume I `swarm_smy45encj_m1`, Theorem 3: the Gaussian covariance $C_{s,\mu}$ is not reflection positive (explicit negative Hankel determinant/time-cycle witnesses are given there). We quote this rather than re-prove it. The case $1<\alpha<2$ is *not* a no-go for the self-adjoint operator $|\partial_\tau|^\alpha$: it is in the positive class (0.7); only the one-sided Weyl Hermitian form has negative coefficient $\cos(\pi\alpha/2)<0$ and is therefore ghost-like if used directly as a kinetic term.

---

## 5. Sharp obstructions

### 5.1 Massless zero-mode no-go (Theorem C)

Let $\alpha>0$ and consider the massless periodic kernel $K(\omega)=|\omega|^\alpha$. Its $n=0$ Matsubara coefficient would be $1/(\beta K(0))=+\infty$; the Gaussian zero mode is not normalizable. A natural attempt is to project it out and define the covariance of the nonzero modes by (0.10). We show that this projected covariance always fails reflection positivity.

**Proof of Theorem C.** For $0<\tau<\beta$, the series (0.10) converges (conditionally for $\alpha\le1$, absolutely for $\alpha>1$) by the Dirichlet test since $n^{-\alpha}\downarrow0$ and the partial sums of $e^{in\Omega\tau}$ are bounded away from $\tau\in\beta\mathbb Z$. At $\tau=\beta/2$, $e^{i\omega_n\beta/2}=e^{i\pi n}=(-1)^n$. Thus
$$
C^{(0)}_{\alpha,\beta}(\beta/2)
=\frac1\beta\sum_{n\ne0}\frac{(-1)^n}{|\Omega n|^\alpha}
=\frac{2}{\beta\Omega^\alpha}\sum_{n=1}^\infty\frac{(-1)^n}{n^\alpha}
=-\frac{2}{\beta\Omega^\alpha}\eta(\alpha),
\qquad
\eta(\alpha)=\sum_{n=1}^\infty\frac{(-1)^{n-1}}{n^\alpha}.
$$
The Dirichlet eta function has the integral representation
$$
\eta(\alpha)=\frac{1}{\Gamma(\alpha)}\int_0^\infty\frac{x^{\alpha-1}}{e^x+1}\,dx>0\qquad(\alpha>0)
\tag{5.1}
$$
(the integrand is positive; absolute convergence at $x=0$ requires $\alpha>0$, at $x=\infty$ is exponential). Therefore $C^{(0)}_{\alpha,\beta}(\beta/2)<0$ for every $\alpha>0$. Since $C^{(0)}_{\alpha,\beta}$ is continuous in a neighborhood of $\beta/2$, choose a real $f\in C_c^\infty((0,\beta/2))$ supported in $(\beta/4-\delta,\beta/4+\delta)$ with $\int f=1$ and $\delta>0$ sufficiently small. Then
$$
\int_0^{\beta/2}\!\!\int_0^{\beta/2}f(t)f(s)C^{(0)}_{\alpha,\beta}(t+s)\,dt\,ds
\longrightarrow C^{(0)}_{\alpha,\beta}(\beta/2)<0\quad(\delta\downarrow0),
$$
so the OS form is negative for small $\delta$. Hence (0.3) fails. This proves Theorem C. $\square$

**Remark 7 (Meaning of the no-go).** Theorem C does not say that the *massive* periodic Weyl kernel fails; on the contrary, Theorem A/Proposition B shows it is reflection positive for every $m>0$. The obstruction is specifically the removal of the zero mode without a replacement: the constant (zero-Matsubara) sector is needed for reflection positivity at the antipodal point. In particular, a merely formal “drop the $n=0$ mode” massless quantization is not a positive OS model.

### 5.2 No finite-dimensional/finite-trace transfer matrix (Theorem D)

**Proof of Theorem D.** Let $0<\alpha<2$, $m,a>0$, and $K=K_{\alpha,a,m}$. By (4.3), $\rho_K(E)=\rho_{\alpha,a,m}(E)$ is continuous and strictly positive on $(0,\infty)$ (the denominator is a positive quadratic form and $E^\alpha>0$ for $E>0$; for $\alpha\ne2$, $\sin(\pi\alpha/2)>0$). By (2.1), for $0<\tau<\beta$,
$$
C_{K,\beta}(\tau)
=\int_0^\infty w_\beta(E)e^{-E\tau}\,dE
+\int_0^\infty e^{-\beta E}w_\beta(E)e^{E\tau}\,dE,
\qquad
w_\beta(E):=\frac{\rho_K(E)}{1-e^{-\beta E}}>0 .
\tag{5.2}
$$
Thus $C_{K,\beta}$ on $(0,\beta)$ is the bilateral Laplace transform of the positive measure on $\mathbb R$ whose restriction to $(-\infty,0)$ has continuous strictly positive density $w_\beta(-E)$ and whose restriction to $(0,\infty)$ has continuous strictly positive density $e^{-\beta E}w_\beta(E)$. In particular this measure is not a finite atomic measure. By uniqueness of the bilateral Laplace transform on an open interval (Widder; a consequence of (C2), or of analyticity/measure determination), $C_{K,\beta}$ cannot equal a finite sum $\sum_{j=1}^N w_je^{-E_j\tau}$ (or a finite bilateral sum $\sum_{j=-N}^N w_je^{\lambda_j\tau}$ with real exponents) on $(0,\beta)$. A finite-dimensional positive self-adjoint transfer matrix $T$ (and a finite-dimensional field operator $\phi$) would produce, by inserting a complete set of eigenstates of $T$, exactly such a finite sum of exponentials in $\tau$, a contradiction. Hence no finite-dimensional/finite-trace transfer matrix exists. The OS transfer operator guaranteed by (C4) is necessarily infinite-dimensional with continuous one-particle spectral measure $\rho_K(E)dE$, consistent with (0.5). $\square$

**Remark 9 (OS operator versus finite Gibbs matrix).** Even though no finite Gibbs transfer matrix exists, the OS measure and the positive self-adjoint transfer operator (as an operator on an infinite-dimensional Hilbert space) do exist by Theorem A; there is no contradiction with the constructive/OS framework, since a continuous-spectrum generalized free thermal state is a KMS state rather than a trace-class Gibbs density matrix.

### 5.3 Positive Fourier coefficients are not sufficient (Proposition E)

**Proof of Proposition E.** On $S^1_{2\pi}$ ($\beta=2\pi$, $\Omega=1$), let $C(\tau)=c_0+2c_1\cos\tau$ with $c_0,c_1>0$. Its Fourier coefficients are $c_0>0$ and $c_{\pm1}=c_1>0$, all other $c_n=0$; so it is a positive-definite even periodic function (a valid covariance of a centered stationary Gaussian field on the circle) and satisfies the KMS symmetry $C(\beta-\tau)=C(\tau)$. Let $f$ be the polynomial (0.13). Direct integration (checked symbolically in `verify.py`) gives
$$
\int_0^\pi f(t)\,dt=0,\qquad
\int_0^\pi f(t)\cos t\,dt=0,\qquad
\int_0^\pi f(t)\sin t\,dt=\frac{\pi(\pi^2-12)}2\ne0 .
$$
Using $\cos(t+s)=\cos t\cos s-\sin t\sin s$,
$$
\begin{aligned}
\int_0^\pi\!\!\int_0^\pi f(t)f(s)C(t+s)\,dt\,ds
&=c_0\Bigl(\int_0^\pi f\Bigr)^2
+2c_1\Bigl[\Bigl(\int_0^\pi f\cos\Bigr)^2-\Bigl(\int_0^\pi f\sin\Bigr)^2\Bigr]\\
&=-2c_1\left(\frac{\pi(\pi^2-12)}2\right)^2<0 .
\end{aligned}
$$
Since $f$ is integrable on $[0,\pi]$ and bounded, it can be approximated in $L^2(0,\pi)$ by $f_\epsilon\in C_c^\infty((0,\pi))$ supported in $(0,\pi)$; the OS quadratic form computed with $C(t+s)$ is continuous in the $L^2((0,\pi)^2)$ norm of $f$ (the kernel $C(t+s)$ is smooth on $[0,\pi]^2$), so $Q(f_\epsilon)<0$ for small $\epsilon$. Thus (0.3) fails, proving Proposition E. $\square$

**Remark 8.** The polynomial (0.13) is the exact witness; the simpler idea is that on $(0,\pi)$ the three linear functionals $\int f$, $\int f\cos t$, $\int f\sin t$ are linearly independent, so one can choose $f$ with the first two zero and the third nonzero. Then the kernel $\cos(t+s)$ has a negative direction coming from the sine part. The infinite sum of Matsubara modes in the true local/fractional propagator is precisely what restores positivity via the Laplace mixture (2.1); truncating it to finitely many positive Fourier modes destroys the Stieltjes structure.

---

## 6. What is new, what is imported, and what is not claimed

### New results of this report

1. **Theorem A:** a complete if-and-only-if characterization (under explicit hypothesis (H)) of translation-invariant scalar thermal memory kernels whose finite-temperature Gaussian measures are reflection positive for every $\beta>0$: precisely the Bernstein/Källén--Lehmann class (completely monotone zero-temperature propagator), equivalently the Stieltjes/Bernstein class $K(\omega)=\psi(\omega^2)$ with $\psi$ Bernstein, with exact KMS representation (0.5) and Stieltjes identity (0.6).
2. **Proposition B:** the explicit reduction of the periodic one-sided Weyl derivative with $0<\alpha<1$ to the self-adjoint kernel $K=m^2+a|\omega|^\alpha$ with $a=\cos(\pi\alpha/2)>0$, and the consequent OS positivity for every positive mass and every $0<\alpha\le2$ (this uses the archived massive Stieltjes density (A1) and adds the general classification; the massive $0+1$-dimensional existence itself is archived and not claimed new).
3. **Theorem C:** the exact massless zero-mode no-go $C^{(0)}_{\alpha,\beta}(\beta/2)=-2\eta(\alpha)/(\beta\Omega^\alpha)<0$ for all $\alpha>0$, ruling out the naive zero-mode-projected periodic Weyl model.
4. **Theorem D:** non-existence of any finite-dimensional/finite-trace positive transfer matrix for the massive fractional kernel $0<\alpha<2$; the OS transfer operator is necessarily infinite-dimensional/continuous-spectrum.
5. **Proposition E:** exact finite-spectrum counterexample showing that positivity of all Fourier coefficients plus KMS symmetry is not sufficient for reflection positivity; the infinite Stieltjes structure is essential.
6. **Anisotropic extension** (§4.3): mode-by-mode OS positivity for $m^2+|\mathbf k|^2+a|\omega|^\alpha$ on $S^1_\beta\times$ spatial torus/space for $0<\alpha\le2$, extending the archived isotropic $d=1$ result.

### Imported/archived (not new)

- The Stieltjes density $\rho_{s,\mu}(\lambda)$ for $1/(z^s+\mu^{2s})$, $0<s\le1$, and the $d=1$ thermal reflection-positivity/OS result: `swarm_smy45encj_m1` (A1). The formula (4.3) is just the change of variables $\lambda=E^2$, $s=\alpha/2$, $\mu^{2s}=m^2/a$ of that archived formula.
- The anchored Caputo/RL thermal no-go and finite-cycle $N=2,3$ covariance failures: `swarm_smy45encj_m3` (A2), quoted for context only.
- The open problem statement: `swarm_smy45encj_m8` (A3), quoted.
- The archived $s>1$ no-go for $(|\omega|^{2s}+\mu^{2s})^{-1}$ in $d=1$: `swarm_smy45encj_m1` Theorem 3 (cited in §4.4; not re-proved).
- Classical Bernstein--Widder, Widder exponential convexity, Stieltjes--Bernstein correspondence, OS reconstruction, Gaussian chaos density: (C1)--(C5).

### Not claimed

- No claim of literature priority. The result is presented as a self-contained mathematical classification and sharp-obstruction package; no exhaustive literature search for the general kernel classification was undertaken.
- No interacting field theory, no non-Gaussian thermal measures, no nontrivial spatial dynamics in $d\ge2$ beyond free Gaussian modes, and no claim that the periodic Weyl model is a complete relativistic local QFT in higher dimensions.
- No claim that Theorem A covers kernels for which (H) fails (singular/non-Lebesgue memory kernels, finite-spectrum truncations such as Proposition E, or kernels with a nontrivial nonlocal zero-mode prescription). For massless kernels the positive class is not classified; Theorem C settles only the naive zero-mode projection.
- No claim about fractional orders $\alpha>2$ for the self-adjoint kernel; the archived $s>1$ no-go covers $a=1$, $\alpha=2s>2$ only.
- Numerical checks corroborate; they do not replace the analytic proofs.

---

## 7. Deterministic verification

`verify.py` is deterministic and uses `numpy`, `scipy` and `sympy` with fixed finite truncations; it performs the following checks and prints a final `ALL CHECKS PASSED`:

1. **Stieltjes identity (0.6)/(4.3):** for `alpha` in $\{0.25,0.5,0.75,1.0,1.5,1.9\}$ and several $(a,m,\omega)$, compare $\int_0^\infty 2E\rho_{\alpha,a,m}(E)/(E^2+\omega^2)dE$ with $1/(m^2+a|\omega|^\alpha)$; absolute errors $<10^{-12}$.
2. **Thermal representation (2.1):** for several $(\alpha,m,a,\beta,\tau)$ ($0<\tau<\beta$), compare the Laplace/energy integral with a Fejér mean of the Matsubara series; agreement within the deterministic Fejér tolerance ($<2.5\times10^{-4}$ for $N=6000$), and exact KMS symmetry $C(\beta-\tau)-C(\tau)$.
3. **Hankel positivity (2.4):** for several $\alpha\in(0,1)$ and deterministic sets $t_i\in(0,\beta/2)$, compute the matrix $C(t_i+t_j)$ from the positive integral (2.1) and check all eigenvalues $\ge -10^{-12}$.
4. **Zero-mode no-go Theorem C:** check $\eta(\alpha)>0$ from the integral (5.1) and from the zeta/alternating-series formula for $\alpha=0.25,0.5,0.75,1,1.5,2$; check $C^{(0)}_{\alpha,\beta}(\beta/2)<0$ and its convergence to $-2\eta(\alpha)/(\beta\Omega^\alpha)$ via Fejér means.
5. **Finite-spectrum counterexample Proposition E:** verify symbolically that the polynomial (0.13) has the moments (0.14), and verify (0.15) is strictly negative for sample $c_1>0$.
6. **One-sided Weyl sign and density positivity:** verify $\cos(\pi\alpha/2)>0$ for $0<\alpha<1$, negative for $1<\alpha<2$, and check $\rho_{\alpha,a,m}(E)>0$ on a grid and its small/large-$E$ asymptotics (4.4).
7. **Continuous-spectrum/finite-transfer check:** verify $\rho_{\alpha,a,m}(E)>0$ and non-constant on a fine grid for several $\alpha\in(0,2)$; the non-atomic/finite-transfer no-go itself is the analytic proof of Theorem D.
8. **KMS detailed balance:** verify $(1+n_\beta(E))e^{-E\tau}+n_\beta(E)e^{E\tau}$ equals $(e^{-E\tau}+e^{-E(\beta-\tau)})/(1-e^{-\beta E})$ algebraically and numerically, and $C_{K,\beta}(\beta-\tau)=C_{K,\beta}(\tau)$.

No numerical step is used as a substitute for any proof.

---

## References / sources

See `sources.md` for full provenance and the separation between classical, archived and new inputs. Main classical/archived references are:
* Volume I `swarm_smy45encj_m1`, `results/fractional_qft_string_findings/swarm_smy45encj_m1/report.tex`, Theorems 1, 4, 5.
* Volume I `swarm_smy45encj_m3`, `results/fractional_qft_string_findings/swarm_smy45encj_m3/solution.md`.
* Volume I `swarm_smy45encj_m8`, `results/fractional_qft_string_findings/swarm_smy45encj_m8/report.md`, §3.3 and §7 item 6.
* D. V. Widder, *The Laplace Transform*, Princeton University Press, 1941 (Bernstein--Widder theorem; exponential convexity representation).
* R. L. Schilling, R. Song, Z. Vondráček, *Bernstein Functions: Theory and Applications*, 2nd ed., de Gruyter, 2012 (Stieltjes--Bernstein correspondence).
* K. Osterwalder, R. Schrader, *Axioms for Euclidean Green's functions* I, Comm. Math. Phys. 31 (1973) 83--112; II, 42 (1975) 281--305.
* J. Glimm, A. Jaffe, *Quantum Physics: A Functional Integral Point of View*, Springer, 1987.
