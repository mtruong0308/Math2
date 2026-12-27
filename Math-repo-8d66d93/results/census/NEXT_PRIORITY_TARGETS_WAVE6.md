# Priority-audit targets — WAVE 6 (fractional calculus and PDE — the volume-I book `fractional_pde_findings`, 59 theorem-type statements; 27 Dec 2026)

The compiled volume I `fractional_pde_findings.tex` (*Fractional Calculus and Partial Differential Equations: Verified Findings*,
swarm `smy3j7b6h`, 8 accepted reports) is not in the census (it lives in the companion `.ultramath/`; byte-identical copies in
`results/census/sources_vol1/smy3j7b6h/m1..m8/`; see `results/census/OTHER_CANDIDATES_PDE_FRACTIONAL.md`). Wave 6 audits **all
59 theorem-type statements** of its eight parts, ordered by distinctiveness (rank 1 = most distinctive):
Tier A (ranks 1–20): sharp classifications, thresholds, no-go results and exact solutions;
Tier B (ranks 21–42): structural identities, exact formulas and asymptotic expansions;
Tier C (ranks 43–59): corollaries, special values and routine refinements.

Each target gets one status — PRIOR / KNOWN VARIANT / ELEMENTARY / NOT FOUND — with evidence and locators.
`results/proofcheck/` packages exist for three reports: **PDE-1** (Part III, `m7`), **PDE-2** (Part IV, `m1`), **PDE-3** (Part VI, `m2`).
They verified selected candidate theorem packages (see `results/proofcheck/verification_report*.md` and `VERDICT*.md`); the book as a whole
has not had a priority audit. Statements below are extracted from the report headings; the full statement and proof are in the report.

## Parts

| part | member | title | theorem-type statements | proofcheck package |
|---|---|---|---:|---|
| I | m8 | Critical-order boundary dichotomy for fractional Dirichlet Laplacians on an interval | 4 | none |
| II | m3 | Zero crossing, transient energy growth, and non-compact support for time-fractional diffusion-wave equations of order $1<\alpha<2$ | 10 | none |
| III | m7 | Exact fractional obstacle solution and a sharp critical-order no-go theorem in one dimension | 5 | PDE-1 |
| IV | m1 | Time-fractional Caputo spectral heat equation on an interval | 8 | PDE-2 |
| V | m6 | Space-fractional wave and Klein–Gordon equations: sharp propagation, tail and moment thresholds | 9 | none |
| VI | m2 | Bessel-tempered fractional heat equations: exact subordination, sharp exponential tails, moments and spectral thresholds | 10 | PDE-3 |
| VII | m4 | Sharp restricted fractional Hardy inequalities on half-spaces | 7 | none |
| VIII | m5 | Sharp modulational spectral threshold at $\alpha=1$ for plane waves of the defocusing space-fractional cubic Schrödinger equation | 6 | none |
| **total** | | | **59** | |

## Targets (rank order)

| rank | tier | ID | part / member | statement | title |
|---:|---|---|---|---|---|
| 1 | A | PDE-I-T2.2 | I / m8 | Theorem 2.2 | Spectral fractional Laplacian: exact series and logarithmic boundary layer |
| 2 | A | PDE-I-T2.1 | I / m8 | Theorem 2.1 | Integral fractional Laplacian: explicit algebraic solution |
| 3 | A | PDE-II-T3.4 | II / m3 | Theorem 3.4 | computer-assisted exact zero count at $\alpha=3/2$ |
| 4 | A | PDE-V-T3 | V / m6 | Theorem 3 | No finite propagation for every $0<s<1$ |
| 5 | A | PDE-VII-T5 | VII / m4 | Theorem 5 | sharp restricted fractional Hardy inequality on half-spaces |
| 6 | A | PDE-II-T6.4 | II / m3 | Theorem 6.4 | instantaneous loss of compact support of the fundamental solution; failure of finite propagation |
| 7 | A | PDE-I-T4.2 | I / m8 | Theorem 4.2 | Sharp regularity dichotomy |
| 8 | A | PDE-IV-T3 | IV / m1 | Theorem 3 | Sharp $L^p$ boundary-gradient threshold |
| 9 | A | PDE-IV-T4 | IV / m1 | Theorem 4 | Exact one-power smoothing and the $H^{3/2}$ threshold |
| 10 | A | PDE-VI-T4.2 | VI / m2 | Theorem 4.2 | Sharp exponential tail for $\lambda>0$ |
| 11 | A | PDE-VI-T5.3 | VI / m2 | Theorem 5.3 | Sharp exponential-moment radius and endpoint criterion |
| 12 | A | PDE-III-T4.1 | III / m7 | Theorem 4.1 | exact free-boundary solution |
| 13 | A | PDE-III-T5.1 | III / m7 | Theorem 5.1 | no decaying solution at or above $s=1/2$ |
| 14 | A | PDE-VIII-T2.4 | VIII / m5 | Theorem 2.4 | Sharp $\alpha=1$ dichotomy on the torus $\mathbb T_{2\pi}$ |
| 15 | A | PDE-VIII-T2.6 | VIII / m5 | Theorem 2.6 | Sharp dichotomy on Euclidean space $\mathbb R^d$: no positive amplitude threshold in the concave regime |
| 16 | A | PDE-II-T4.1 | II / m3 | Theorem 4.1 | sharp first loss of nonnegativity for the first Dirichlet mode |
| 17 | A | PDE-V-T5 | V / m6 | Theorem 5 | Sharp absolute-moment threshold |
| 18 | A | PDE-V-T2 | V / m6 | Theorem 2 | Finite propagation at $s=1$ |
| 19 | A | PDE-VI-T4.3 | VI / m2 | Theorem 4.3 | Polynomial tail at $\lambda=0$ |
| 20 | A | PDE-IV-T2 | IV / m1 | Theorem 2 | Exact boundary derivative and boundary-layer profile |
| 21 | B | PDE-V-T1 | V / m6 | Theorem 1 | Exact solution, uniqueness and energy |
| 22 | B | PDE-I-P3.1 | I / m8 | Proposition 3.1 |  |
| 23 | B | PDE-II-T2.2 | II / m3 | Theorem 2.2 | exact spectral solution |
| 24 | B | PDE-II-C2.3 | II / m3 | Corollary 2.3 | initial-layer exponent |
| 25 | B | PDE-II-P3.3 | II / m3 | Proposition 3.3 | first loss of positivity of the scalar kernel |
| 26 | B | PDE-II-P4.2 | II / m3 | Proposition 4.2 | eventual sign with nonzero initial velocity |
| 27 | B | PDE-II-T5.1 | II / m3 | Theorem 5.1 | energy growth after the zero crossing |
| 28 | B | PDE-II-P6.2 | II / m3 | Proposition 6.2 | exact value at the source in one dimension |
| 29 | B | PDE-II-T6.3 | II / m3 | Theorem 6.3 | singularity and sign-change threshold $2s=d$ |
| 30 | B | PDE-III-C4.2 | III / m7 | Corollary 4.2 | scaling and quantitative boundary data |
| 31 | B | PDE-III-P4.3 | III / m7 | Proposition 4.3 | rigidity within the quadratic Sonine family |
| 32 | B | PDE-III-C5.2 | III / m7 | Corollary 5.2 | sharp existence threshold |
| 33 | B | PDE-IV-T1 | IV / m1 | Theorem 1 | Exact spectral solution, positivity, and initial limit |
| 34 | B | PDE-IV-T5 | IV / m1 | Theorem 5 | Exact large-time algebraic asymptotics |
| 35 | B | PDE-IV-T6 | IV / m1 | Theorem 6 | Caputo versus Riemann--Liouville: exact identity and initial layer |
| 36 | B | PDE-IV-C4.1 | IV / m1 | Corollary 4.1 | Sharp $A$-power threshold for constant data |
| 37 | B | PDE-IV-C4.2 | IV / m1 | Corollary 4.2 | Sharp $H^{3/2}$ extension threshold for constant data |
| 38 | B | PDE-V-T4 | V / m6 | Theorem 4 | Fundamental solutions and their tails |
| 39 | B | PDE-V-T6 | V / m6 | Theorem 6 | Exact center of mass above $s=\tfrac12$ |
| 40 | B | PDE-V-T7 | V / m6 | Theorem 7 | Closed form in Fresnel integrals |
| 41 | B | PDE-V-C7.1 | V / m6 | Corollary 7.1 | Direct tail check |
| 42 | B | PDE-V-P7.2 | V / m6 | Proposition 7.2 | Wave endpoint $s=1$, $d=1$ |
| 43 | C | PDE-VI-T2.3 | VI / m2 | Theorem 2.3 | Positive Gaussian mixture, maximum principle and scaling |
| 44 | C | PDE-VI-C4.4 | VI / m2 | Corollary 4.4 | Exact consistency checks |
| 45 | C | PDE-VI-T5.1 | VI / m2 | Theorem 5.1 | Exact moments for $\lambda>0$ |
| 46 | C | PDE-VI-T5.2 | VI / m2 | Theorem 5.2 | Sharp polynomial-moment transition at $\lambda=0$ |
| 47 | C | PDE-VI-T6.1 | VI / m2 | Theorem 6.1 | Bessel-kernel form |
| 48 | C | PDE-VI-C6.2 | VI / m2 | Corollary 6.2 | Limits and tail constant |
| 49 | C | PDE-VI-T7.1 | VI / m2 | Theorem 7.1 | Positivity, exact eigenmodes and spectral gap |
| 50 | C | PDE-VII-P3 | VII / m4 | Proposition 3 | sign threshold \(\alpha=s\), non-uniqueness of harmonic powers, and counterexample |
| 51 | C | PDE-VII-T4 | VII / m4 | Theorem 4 | exact ground-state identity on a half-space |
| 52 | C | PDE-VII-T6 | VII / m4 | Theorem 6 | sharpness: exact ratio for an explicit family |
| 53 | C | PDE-VII-C7 | VII / m4 | Corollary 7 | non-attainment on \(C_c^\infty\) and critical endpoint failure |
| 54 | C | PDE-VII-P8 | VII / m4 | Proposition 8 | whole-line even power action and exact gap |
| 55 | C | PDE-VII-P9 | VII / m4 | Proposition 9 | endpoint and \(s=\tfrac12\) values |
| 56 | C | PDE-VIII-T2.1 | VIII / m5 | Theorem 2.1 | Exact plane waves and conserved quantities |
| 57 | C | PDE-VIII-P2.2 | VIII / m5 | Proposition 2.2 | Closed-form Bogoliubov matrix, discriminant, and mode classification |
| 58 | C | PDE-VIII-C2.5 | VIII / m5 | Corollary 2.5 | Exact amplitude and exponent thresholds for carrier $|k|=1$ |
| 59 | C | PDE-VIII-P2.7 | VIII / m5 | Proposition 2.7 | Explicit Jordan and exponential solutions; counterexamples |

## Target statements (rank order; quoted excerpts)

**1. PDE-I-T2.2 — Theorem 2.2 (Spectral fractional Laplacian: exact series and logarithmic boundary layer)** (Part I, m8, tier A)

> For $x\in(-1,1)$, define $$ u_S(x)=\frac{8}{\pi^2}\sum_{m=0}^{\infty} \frac{\sin\!\left(\frac{(2m+1)\pi(x+1)}2\right)}{(2m+1)^2} =\frac{8}{\pi^2}\sum_{m=0}^{\infty} \frac{(-1)^m\cos\!\left(\frac{(2m+1)\pi x}{2}\right)}{(2m+1)^2}. \tag{2.13} $$ Then the series converges absolutely and uniformly on $[-1,1]$, $u_S$ is the unique solution of $$ A_Su_S=1\quad\text{in }\Omega, \qquad u_S(\pm1)=0, \tag{2.14} $$ and $u_S$ is even. As $\delta=1-x\downarrow0$, $$ \boxed{\; u_S(1-\delta) =\frac{2\delta}{\pi}\left(\log\frac{4}{\pi\delta}+1\right) -\frac{\pi}{72}\delta^3 -\frac{7\pi^3}{57600}\delta^5+O(\delta^7). \;} \tag{2.15} $$ Equivalently, $$ u_S(1-\delta) =\frac{2}{\pi}\,\delta\log\frac1\delta +\frac{2}{\pi}\left(1+\log\frac4\pi\right)\delta +O(\d …

**2. PDE-I-T2.1 — Theorem 2.1 (Integral fractional Laplacian: explicit algebraic solution)** (Part I, m8, tier A)

> Define $$ u_I(x)= \begin{cases} \sqrt{1-x^2},& |x|<1,\\[2mm] 0,& |x|\ge1. \end{cases} \tag{2.1} $$ Then $u_I\in H_{00}^{1/2}(\Omega)$ and $$ A_Iu_I(x)=1\qquad\text{for every }x\in(-1,1), \tag{2.2} $$ where $A_I$ is normalized by (1.3). Moreover $u_I$ is the unique weak solution in $H_{00}^{1/2}(\Omega)$ and, near the right endpoint $\delta=1-x\downarrow0$, $$ u_I(1-\delta)=\sqrt{2\delta-\delta^2} =\sqrt{2\delta}\left(1-\frac{\delta}{4}+O(\delta^2)\right), \tag{2.3} $$ so that $$ \delta^{-1/2}u_I(1-\delta)\longrightarrow \sqrt2, \qquad u_I'(1-\delta)=-\frac{1}{\sqrt{2\delta}}+O(\delta^{1/2}). \tag{2.4} $$ The same expansion holds at $x=-1+\delta$ by symmetry.

**3. PDE-II-T3.4 — Theorem 3.4 (computer-assisted exact zero count at $\alpha=3/2$)** (Part II, m3, tier A)

> \[ [2.10,2.12],\qquad[13.76,13.78],\qquad[24.24,24.26], \tag{3.11} \] with the high-precision approximations \[ 2.110277084326249300374\ldots,\quad 13.76538223232210557112\ldots,\quad 24.24328676079661203328\ldots\;. \tag{3.12} \] The first and third zeros are simple crossings from positive to negative values, and the middle one is a simple crossing from negative to positive values.

**4. PDE-V-T3 — Theorem 3 (No finite propagation for every $0<s<1$)** (Part V, m6, tier A)

> Let $0<s<1$, $m\ge0$, and $t\ne0$. Let $f\in C_c^\infty(\mathbb R^d)$ be nonzero with $\widehat f(0)=\int_{\mathbb R^d}f\ne0$, and let $u$ be the solution of (W$_{s,m}$) with initial data $u(0)=f$, $u_t(0)=0$. Then $u(t,\cdot)$ is not compactly supported. The same conclusion holds if the roles of $f$ and $g$ are interchanged with $\widehat g(0)\ne0$ at times for which the corresponding multiplier is non-smooth.

**5. PDE-VII-T5 — Theorem 5 (sharp restricted fractional Hardy inequality on half-spaces)** (Part VII, m4, tier A)

> Let \(0<s<1\) and \(d\ge1\). For every \(u\in H^s_0(H)\), \[ \boxed{ Q_s(u)\ge C_+(s)\int_H\frac{|u(x)|^2}{x_d^{2s}}\,dx, \qquad C_+(s)=\frac{\Gamma\!\left(s+\tfrac12\right)^2}{\pi}. } \tag{3.8} \] If the right-hand side is infinite, the inequality is trivially true. For every nonzero \(u\in C_c^\infty(H)\) the inequality is strict (Corollary 7 below). The constant \(C_+(s)\) is **sharp** for every \(d\ge1\) and every \(0<s<1\), and it is independent of the dimension \(d\).

**6. PDE-II-T6.4 — Theorem 6.4 (instantaneous loss of compact support of the fundamental solution; failure of finite propagation)** (Part II, m3, tier A)

> 

**7. PDE-I-T4.2 — Theorem 4.2 (Sharp regularity dichotomy)** (Part I, m8, tier A)

> Let $E_0$ denote extension by zero from $\Omega=(-1,1)$ to $\mathbb R$. 1. For $u_I=\sqrt{1-x^2}\,\mathbf1_{(-1,1)}$: $$ u_I\in H_{00}^{1/2}(\Omega),\qquad E_0u_I\in H^t(\mathbb R)\ \text{for every }0\le t<1, \qquad E_0u_I\notin H^1(\mathbb R). \tag{4.5} $$ Thus the maximal Sobolev regularity threshold is exactly $t=1$. 2. For $u_S$ from (2.13): $$ u_S\in H_0^1(\Omega),\qquad E_0u_S\in H^t(\mathbb R)\ \text{for every }0\le t<\frac32, \qquad E_0u_S\notin H^{3/2}(\mathbb R). \tag{4.6} $$ Thus the maximal Sobolev regularity threshold is exactly $t=3/2$. In particular, both solutions belong to the same critical form domain $H_{00}^{1/2}(\Omega)$ and both are zero at the boundary, but their zero extensions have thresholds separated by exactly $1 …

**8. PDE-IV-T3 — Theorem 3 (Sharp $L^p$ boundary-gradient threshold)** (Part IV, m1, tier A)

> Let $0<\alpha<1$ and let $U_\alpha$ be the constant-data solution of Theorem 2. For every $1\le p<\infty$, the gradient $\partial_xU_\alpha(t,\cdot)$ belongs to $L^p(0,\pi)$ for $t>0$, and $$ \lim_{t\downarrow0}\ t^{\frac{\alpha(p-1)}{2p}}\, \big\|\partial_xU_\alpha(t,\cdot)\big\|_{L^p(0,\pi)} =\left(2\int_0^\infty G_\alpha(y)^p\,dy\right)^{1/p}. \tag{3.14} $$ In particular: * for $p=1$, the left side is independent of the factor and $$ \lim_{t\downarrow0}\|\partial_xU_\alpha(t,\cdot)\|_{L^1(0,\pi)}=2; \tag{3.15} $$ * for every $p>1$, $$ \big\|\partial_xU_\alpha(t,\cdot)\big\|_{L^p(0,\pi)} \sim \left(2\int_0^\infty G_\alpha(y)^p\,dy\right)^{1/p} t^{-\frac{\alpha(p-1)}{2p}}\qquad(t\downarrow0), \tag{3.16} $$ so the threshold $p=1$ is exact: …

**9. PDE-IV-T4 — Theorem 4 (Exact one-power smoothing and the $H^{3/2}$ threshold)** (Part IV, m1, tier A)

> Let $0<\alpha<1$, fix $t>0$, and let $S_\alpha(t)=E_\alpha(-t^\alpha A)$ be the spectral solution operator (3.1). 1. $S_\alpha(t)$ maps $L^2(0,\pi)$ boundedly into $D(A)=H^2(0,\pi)\cap H_0^1(0,\pi)$: $$ \|A S_\alpha(t)u_0\|_{L^2}\le \frac{C_\alpha}{t^\alpha}\|u_0\|_{L^2}, \qquad A S_\alpha(t)u_0=\sum_{n\ge1} n^2 a_n E_\alpha(-n^2t^\alpha)\sin(nx). \tag{3.26} $$ 2. For every $\gamma\ge0$ and fixed $t>0$, $$ u_0\in D(A^\gamma)\quad\Longleftrightarrow\quad u_\alpha(t)\in D(A^{1+\gamma}). \tag{3.27} $$ More precisely, there exist constants $0<c_{\alpha,t}\le C_{\alpha,t}<\infty$, depending only on $\alpha,t$ (and $\pi$), such that $$ c_{\alpha,t}\|A^\gamma u_0\|_{L^2}\le \|A^{1+\gamma}u_\alpha(t)\|_{L^2} \le C_{\alpha,t}\|A^\gamma u_0\|_{L^2}. …

**10. PDE-VI-T4.2 — Theorem 4.2 (Sharp exponential tail for $\lambda>0$)** (Part VI, m2, tier A)

> Let $0<s<1$, $\lambda>0$, $t>0$, $d\ge1$. Then for $r=|x|\to\infty$, $$ p_{\lambda,t}(x) =C_{d,s}(\lambda,t)\,e^{-\lambda r}r^{-\frac{d+1}{2}-s}\bigl(1+o(1)\bigr), \tag{4.4} $$ where $$ \boxed{\; C_{d,s}(\lambda,t) :=\frac{s\,t}{\Gamma(1-s)}\, 2^{\,s+\frac{1-d}{2}}\, \pi^{\,\frac{1-d}{2}}\, \lambda^{\,s+\frac{d-1}{2}}\, e^{\,t\lambda^{2s}} . \;} \tag{4.5} $$

**11. PDE-VI-T5.3 — Theorem 5.3 (Sharp exponential-moment radius and endpoint criterion)** (Part VI, m2, tier A)

> Let $\lambda>0$, $t>0$, $0<s<1$, $d\ge1$. Define $$ M_{\lambda,t}(b):=\int_{\mathbb R^d}e^{b|x|}p_{\lambda,t}(x)\,dx\in[0,\infty],\qquad b\ge0. $$ Then: $$ M_{\lambda,t}(b) \begin{cases} <\infty, & 0\le b<\lambda,\\[2mm] =\infty, & b>\lambda,\\[2mm] <\infty\ \text{iff}\ s>\dfrac{d-1}{2}, & b=\lambda. \end{cases} \tag{5.6} $$ At $b=\lambda$ and $s=(d-1)/2$ the integral diverges logarithmically. In particular: - for $d=1$, $M_{\lambda,t}(\lambda)<\infty$ for all $s\in(0,1)$; - for $d=2$, $M_{\lambda,t}(\lambda)<\infty$ iff $s>1/2$; - for $d\ge3$, $M_{\lambda,t}(\lambda)=\infty$ for every $s\in(0,1)$. For $\lambda=0$, $M_{0,t}(b)=\infty$ for every $b>0$.

**12. PDE-III-T4.1 — Theorem 4.1 (exact free-boundary solution)** (Part III, m7, tier A)

> Assume $0<s<1/2$, and let $A,R>0$. Define $$ a:=R\sqrt{1-2s},\qquad D_s=(1-s)(1-2s)>0,\qquad I_0=\frac{\pi}{\sin(\pi s)}. \tag{4.1} $$ Define, for $x\in\mathbb R$, $$ u(x):=\frac{A}{I_0D_s} \int_{-a}^{a}|x-y|^{2s-1}(a^2-y^2)^{1-s}\,dy, \tag{4.2} $$ and define the measure $\mu$ by its density $$ \rho(y):=\frac{A}{c_sI_0D_s}(a^2-y^2)^{1-s}\mathbf 1_{[-a,a]}(y), \tag{4.3} $$ where $c_s>0$ is given by (1.2). Then: 1. $u\in C(\mathbb R)\cap C^1(\mathbb R)$, $u$ is even and positive on $\mathbb R$. 2. $u(x)=A(R^2-x^2)=\varphi_{A,R}(x)$ for $|x|\le a$. 3. $u(x)>\varphi_{A,R}(x)$ for every $|x|>a$. 4. $(-\Delta)^s u=\rho\,dy$ in $\mathcal S'(\mathbb R)$ and pointwise away from $\{\pm a\}$; in particular $\mu\ge0$, $\operatorname{supp}\mu=[-a,a]$, a …

**13. PDE-III-T5.1 — Theorem 5.1 (no decaying solution at or above $s=1/2$)** (Part III, m7, tier A)

> Let $1/2\le s<1$, and let $A,R>0$. There is no continuous function $u:\mathbb R\to\mathbb R$ satisfying (1.4): $$ u\ge\varphi_{A,R},\qquad \mu:=(-\Delta)^s u\ \text{is a nonnegative finite Radon measure with compact support}, $$ and $u(x)\to0$ as $|x|\to\infty$.

**14. PDE-VIII-T2.4 — Theorem 2.4 (Sharp $\alpha=1$ dichotomy on the torus $\mathbb T_{2\pi}$)** (Part VIII, m5, tier A)

> Let $k\in\mathbb Z\setminus\{0\}$ and $A>0$. **(i) Convex regime $1<\alpha\le2$ (indeed any $\alpha>1$).** For every $m\neq0$, $S_{k,\alpha}(m)>0$, so $\Delta>0$, $M_m$ is diagonalizable, and every Fourier mode is a bounded oscillation. The plane wave is linearly spectrally stable. **(ii) Threshold regime $\alpha=1$.** For $0<|m|\le|k|$ one has $S_{k,1}(m)=0$ and $\Delta=0$. Since $A>0$, every such mode is a non-diagonalizable Jordan block, and its linearized amplitude grows linearly in $t$ for generic initial data. For $|m|>|k|$, $S_{k,1}(m)>0$ and the mode is bounded. There is no exponential growth at $\alpha=1$. **(iii) Concave regime $0<\alpha<1$.** Let $S_*(k,\alpha)<0$ be as in Lemma 2.3 and let $$ \mathcal Z(k,\alpha):=\{m\in\mathbb …

**15. PDE-VIII-T2.6 — Theorem 2.6 (Sharp dichotomy on Euclidean space $\mathbb R^d$: no positive amplitude threshold in the concave regime)** (Part VIII, m5, tier A)

> Let $k\in\mathbb R^d$, $A>0$, and $0<\alpha\le2$. Consider the linearized Fourier symbols $M_\ell$ with $S_{k,\alpha}(\ell)=|k+\ell|^\alpha+|k-\ell|^\alpha-2|k|^\alpha$, $\ell\in\mathbb R^d\setminus\{0\}$. 1. If $k=0$, then $S_{0,\alpha}(\ell)=2|\ell|^\alpha>0$ for every $\ell\neq0$, and all modes are bounded for every $\alpha>0$. 2. If $k\neq0$ and $\alpha>1$, then $S_{k,\alpha}(\ell)>0$ for every $\ell\neq0$; the plane wave is linearly spectrally stable. 3. If $k\neq0$ and $\alpha=1$, then $S_{k,1}(\ell)\ge0$, with equality precisely on the radial segment $$ \{\ell=t k:\ -1\le t\le1\}. $$ On this segment (apart from $\ell=0$) the symbol has a Jordan block when $A>0$; on its complement the symbol is diagonalizable with purely imaginary tim …

**16. PDE-II-T4.1 — Theorem 4.1 (sharp first loss of nonnegativity for the first Dirichlet mode)** (Part II, m3, tier A)

> \[ {}^C D_{0+}^{\alpha}u+A_Du=0,\qquad u(0)=\phi_1,\quad u'(0)=0. \tag{4.1} \] Let $x_c(\alpha)$ be as in (3.7) and define \[ t_c(\alpha,\Omega):=\left(\frac{x_c(\alpha)}{\lambda_1}\right)^{1/\alpha}. \tag{4.2} \] Then \[ u(x,t)=E_\alpha(-\lambda_1t^\alpha)\phi_1(x), \tag{4.3} \] and: 1. $u(\cdot,t)\ge0$ on $\Omega$ for $0\le t\le t_c(\alpha,\Omega)$; 2. $u(\cdot,t_c(\alpha,\Omega))\equiv0$ on $\Omega$; 3. there is $\varepsilon>0$ such that $u(x,t)<0$ for every $x\in\Omega$ and every $t\in(t_c(\alpha,\Omega),t_c(\alpha,\Omega)+\varepsilon)$. Thus the nonnegative solution loses positivity at the exact time (4.2), and the maximum principle for the forward solution operator fails immediately afterwards. If instead one uses the spectral fractio …

**17. PDE-V-T5 — Theorem 5 (Sharp absolute-moment threshold)** (Part V, m6, tier A)

> Let $0<s<1$, $m=0$, $t\ne0$, and $f,g\in C_c^\infty(\mathbb R^d)$. Suppose \[ B(t):=\frac{t^2}{2}\int_{\mathbb R^d}f(x)\,dx+\frac{t^3}{6}\int_{\mathbb R^d}g(x)\,dx\ne0. \tag{4.1} \] Then the solution $u(t)=K_s(t,\cdot)*f+L_s(t,\cdot)*g$ is smooth and satisfies \[ u(t,x)=A_{d,s}B(t)\,|x|^{-d-2s}+o(|x|^{-d-2s}) \qquad (|x|\to\infty). \tag{4.2} \] Consequently, for every real $p\ge0$, the absolute $p$-th moment \[ M_p[u(t)]:=\int_{\mathbb R^d}|x|^p|u(t,x)|\,dx \tag{4.3} \] is finite if and only if \[ p<2s. \tag{4.4} \] At $p=2s$ the integral diverges logarithmically; for $p>2s$ it diverges as a positive power of the cutoff. In particular: * the first absolute moment ($p=1$) is finite for generic compact smooth data precisely when $s>\tfrac12$; …

**18. PDE-V-T2 — Theorem 2 (Finite propagation at $s=1$)** (Part V, m6, tier A)

> Let $s=1$, $m\ge0$, $t\in\mathbb R$, and suppose $f,g\in L^2(\mathbb R^d)$ are supported in the closed ball $\overline B(0,R)$. Then the unique energy solution satisfies \[ \operatorname{supp} u(t,\cdot)\subset \overline B(0,R+|t|)\qquad\text{for every }t\in\mathbb R. \tag{2.2} \] In particular every compactly supported initial datum propagates with speed at most $1$, independently of $m\ge0$.

**19. PDE-VI-T4.3 — Theorem 4.3 (Polynomial tail at $\lambda=0$)** (Part VI, m2, tier A)

> For $0<s<1$, $t>0$, $d\ge1$, as $|x|\to\infty$, $$ p_{0,t}(x)=C_{0,d,s}\,t\,|x|^{-d-2s}\bigl(1+o(1)\bigr), \qquad \boxed{\;C_{0,d,s}:=\frac{s\,2^{2s}\Gamma(\frac d2+s)}{\pi^{d/2}\Gamma(1-s)}.\;} \tag{4.6} $$

**20. PDE-IV-T2 — Theorem 2 (Exact boundary derivative and boundary-layer profile)** (Part IV, m1, tier A)

> Let $0<\alpha<1$ and let $U_\alpha$ be the solution (3.1) with constant initial datum $u_0\equiv1$. Then for every $t>0$: 1. $U_\alpha(t,\cdot)\in C^\infty(0,\pi)\cap C^1[0,\pi]$, $U_\alpha(t,0)=U_\alpha(t,\pi)=0$, and the normal derivatives exist with the exact series $$ \partial_x U_\alpha(t,0+)=\frac{4}{\pi}\sum_{\substack{n\ge1\\ n\ \mathrm{odd}}}E_\alpha(-n^2t^\alpha), \qquad \partial_x U_\alpha(t,\pi-)=-\partial_xU_\alpha(t,0+). \tag{3.4} $$ 2. Moreover, $$ \lim_{t\downarrow0}t^{\alpha/2}\partial_xU_\alpha(t,0+) =\frac{1}{\Gamma(1-\alpha/2)}. \tag{3.5} $$ 3. Define the boundary-layer profile and its derivative by $$ F_\alpha(y)=\int_0^\infty \operatorname{erf}\!\Big(\frac{y}{2\sqrt s}\Big)p_\alpha(s)\,ds,\qquad G_\alpha(y)=\frac{1}{\s …

**21. PDE-V-T1 — Theorem 1 (Exact solution, uniqueness and energy)** (Part V, m6, tier B)

> Let $d\ge1$, $0<s\le1$, $m\ge0$, $f\in H^s(\mathbb R^d)$ and $g\in L^2(\mathbb R^d)$. Then (W$_{s,m}$) has a unique energy solution, given for every real $t$ by \[ \widehat u(t,\xi)=\widehat f(\xi)\cos\bigl(t\omega_{s,m}(\xi)\bigr) +\widehat g(\xi)\frac{\sin\bigl(t\omega_{s,m}(\xi)\bigr)}{\omega_{s,m}(\xi)}, \tag{1.1} \] where the second quotient is interpreted as $t\widehat g(\xi)$ at $\xi=0$ when $m=0$ and as $\widehat g(\xi)\sin(tm)/m$ when $m>0$. The energy \[ E_{s,m}(t)=\frac12\left(\|u_t(t)\|_{L^2}^2+ \frac1{(2\pi)^d}\int_{\mathbb R^d}|\xi|^{2s}|\widehat u(t,\xi)|^2\,d\xi +m^2\|u(t)\|_{L^2}^2\right) \tag{1.2} \] is constant in $t$ and equals $E_{s,m}(0)$. If in addition $m=0$ and $f,g\in C_c^\infty(\mathbb R^d)$ (so that the solution …

**22. PDE-I-P3.1 — Proposition 3.1** (Part I, m8, tier B)

> For the solutions $u_I$ and $u_S$ of Theorems 2.1 and 2.2, with all integrals over $(-1,1)$, $$ \begin{aligned} u_I(0)&=1, & \int_\Omega u_I(x)\,dx&=\frac{\pi}{2}, & \|u_I\|_{L^2(\Omega)}^2&=\frac43,\\[1mm] u_S(0)&=\frac{8G}{\pi^2}, & \int_\Omega u_S(x)\,dx&=\frac{28\,\zeta(3)}{\pi^3}, & \|u_S\|_{L^2(\Omega)}^2&=\frac23, \end{aligned} \tag{3.1} $$ where $G=\sum_{m=0}^\infty(-1)^m/(2m+1)^2$ is Catalan's constant. Moreover, the quadratic-form energies coincide with the forcing integrals: $$ \langle A_Iu_I,u_I\rangle=\int_\Omega u_I=\frac{\pi}{2}, \qquad \langle A_Su_S,u_S\rangle=\int_\Omega u_S =\frac{28\zeta(3)}{\pi^3}. \tag{3.2} $$

**23. PDE-II-T2.2 — Theorem 2.2 (exact spectral solution)** (Part II, m3, tier B)

> \[ u(t)=\sum_{k=1}^N\Big(c_k E_\alpha(-\lambda_k t^\alpha) +d_k\,tE_{\alpha,2}(-\lambda_k t^\alpha)\Big)\phi_k,\qquad t\ge0. \tag{2.8} \] Then $u$ is the unique classical solution of \[ {}^C D_{0+}^{\alpha}u(t)+Au(t)=0,\quad t>0,\qquad u(0)=u_0,\quad u'(0)=v_0, \tag{2.9} \] among functions $u\in C^1([0,T];D(A))\cap C([0,T];D(A^2))$ with ${}^C D_{0+}^{\alpha}u\in C([0,T];H)$ (the finite-sum solution is smooth for $t>0$). For general $u_0,v_0\in H$, the same series with the spectral coefficients $c_k=\langle u_0,\phi_k\rangle$, $d_k=\langle v_0,\phi_k\rangle$ is the inverse Laplace transform of \[ \widehat u(s)=\sum_{k\ge1}\left(\frac{s^{\alpha-1}}{s^\alpha+\lambda_k}c_k +\frac{s^{\alpha-2}}{s^\alpha+\lambda_k}d_k\right)\phi_k, \tag{2.10} \] …

**24. PDE-II-C2.3 — Corollary 2.3 (initial-layer exponent)** (Part II, m3, tier B)

> \[ C_\lambda'(t)\sim-\frac{\lambda}{\Gamma(\alpha)}t^{\alpha-1}\quad(t\downarrow0),\qquad C_\lambda''(t)\sim-\frac{\lambda(\alpha-1)}{\Gamma(\alpha)}t^{\alpha-2}\quad(t\downarrow0). \tag{2.12} \] Consequently $C_\lambda\in C^1([0,\infty))\setminus C^2([0,\delta])$ for every $\delta>0$; the second derivative blows up like $t^{\alpha-2}$. Equivalently, the spectral mode $u(t)=C_{\lambda_k}(t)\phi_k$ of (2.9) has an unavoidable initial layer of order $\alpha-2$ in the second time derivative whenever $u_0\ne0$. ---

**25. PDE-II-P3.3 — Proposition 3.3 (first loss of positivity of the scalar kernel)** (Part II, m3, tier B)

> \[ x_c(\alpha):=\inf\{x>0:E_\alpha(-x)<0\}\in(0,\infty). \tag{3.7} \] Then $x_c(\alpha)$ is a zero of $E_\alpha(-x)$: \[ E_\alpha(-x)\ge0\quad(0\le x\le x_c(\alpha)),\qquad E_\alpha(-x_c(\alpha))=0, \tag{3.8} \] and there exists $\varepsilon>0$ such that \[ E_\alpha(-x)<0\quad\text{for }x_c(\alpha)<x<x_c(\alpha)+\varepsilon. \tag{3.9} \] Moreover, \[ \lim_{\alpha\downarrow1}x_c(\alpha)=+\infty,\qquad \lim_{\alpha\uparrow2}x_c(\alpha)=\frac{\pi^2}{4}. \tag{3.10} \] We set $x_c(2):=\pi^2/4$ by continuity; this agrees with the first positive zero of $E_2(-x)=\cos\sqrt x$.

**26. PDE-II-P4.2 — Proposition 4.2 (eventual sign with nonzero initial velocity)** (Part II, m3, tier B)

> \[ y(t)=E_\alpha(-\lambda t^\alpha)+\beta\,tE_{\alpha,2}(-\lambda t^\alpha) =C_\lambda(t)+\beta S_\lambda(t). \tag{4.5} \] Then as $t\to\infty$, \[ E_\alpha(-\lambda t^\alpha)=-\frac{1}{\lambda|\Gamma(1-\alpha)|}t^{-\alpha} +O(t^{-2\alpha}), \tag{4.6} \] \[ tE_{\alpha,2}(-\lambda t^\alpha)=\frac{1}{\lambda\Gamma(2-\alpha)}t^{1-\alpha} +O(t^{-2\alpha+1}), \tag{4.7} \] and therefore \[ y(t)\sim \begin{cases} \dfrac{\beta}{\lambda\Gamma(2-\alpha)}\,t^{1-\alpha},&\beta\ne0,\\[1ex] -\dfrac{1}{\lambda|\Gamma(1-\alpha)|}\,t^{-\alpha},&\beta=0, \end{cases} \qquad t\to\infty. \tag{4.8} \] In particular the eventual sign is $\operatorname{sgn}\beta$ for $\beta\ne0$ (because $1-\alpha>-\alpha$) and is negative for $\beta=0$; $\Gamma(2-\alpha)>0$ for $ …

**27. PDE-II-T5.1 — Theorem 5.1 (energy growth after the zero crossing)** (Part II, m3, tier B)

> \[ \mathcal E(t)=\|u(\cdot,t)\|_{L^2(\Omega)}^2. \tag{5.1} \] Then \[ \mathcal E(t)=E_\alpha(-\lambda_1t^\alpha)^2. \tag{5.2} \] Let $x_c(\alpha)$ be the first negativity abscissa (3.7). There exists $x_m(\alpha)\in(x_c(\alpha),\infty)$ at which $f_\alpha(x)=E_\alpha(-x)$ attains its negative minimum on $[x_c(\alpha),\infty)$: \[ M(\alpha):=-f_\alpha(x_m(\alpha)) =-\min_{x\ge x_c(\alpha)}E_\alpha(-x)>0,\qquad f_\alpha'(x_m(\alpha))=0. \tag{5.3} \] Set $t_m(\alpha,\Omega)=(x_m(\alpha)/\lambda_1)^{1/\alpha}$. Then \[ \mathcal E(t_c)=0,\qquad \mathcal E(t_m)=M(\alpha)^2>0, \tag{5.4} \] and, for every $t>0$, \[ \mathcal E'(t)=2\alpha\lambda_1t^{\alpha-1} f_\alpha(\lambda_1t^\alpha)\, f_\alpha'(\lambda_1t^\alpha). \tag{5.5} \] In particular $\ma …

**28. PDE-II-P6.2 — Proposition 6.2 (exact value at the source in one dimension)** (Part II, m3, tier B)

> \[ G_{\alpha,1}(0,t)=\frac{1}{2\,\Gamma(1-\alpha/2)}\,t^{-\alpha/2}>0,\qquad t>0. \tag{6.7} \] In particular $G_{\alpha,1}(0,t)\sim \frac{1}{2\sqrt\pi}t^{-1/2}$ as $\alpha\downarrow1$ (recovering the heat kernel at the origin) and $G_{\alpha,1}(0,t)\to0$ as $\alpha\uparrow2$ for fixed $t$.

**29. PDE-II-T6.3 — Theorem 6.3 (singularity and sign-change threshold $2s=d$)** (Part II, m3, tier B)

> \[ c_t:=\frac{1}{t^\alpha\Gamma(1-\alpha)}<0,\qquad c_{d,s}:=\frac{\Gamma\left(\frac{d-2s}{2}\right)} {\pi^{d/2}2^{2s}\Gamma(s)}>0\quad(0<2s<d), \tag{6.8} \] and let \[ A_d:=\frac{1}{2^{d-1}\pi^{d/2}\Gamma(d/2)}\qquad(d=1,2). \tag{6.9} \] Then: **(a) Subcritical singularity.** If $0<2s<d$, then as $x\to0$ in $\mathbb R^d\setminus\{0\}$, \[ G_{\alpha,s}(x,t) =-\frac{c_{d,s}}{t^\alpha|\Gamma(1-\alpha)|}\,|x|^{2s-d} +o\big(|x|^{2s-d}\big). \tag{6.10} \] Thus $G_{\alpha,s}(x,t)\to-\infty$ as $x\to0$. **(b) Critical logarithmic cases.** If $2s=d$, then necessarily $(d,s)=(1,1/2)$ or $(2,1)$. In both cases, \[ G_{\alpha,s}(x,t) =\frac{A_d}{t^\alpha|\Gamma(1-\alpha)|}\log|x|+O(1) \qquad(x\to0), \tag{6.11} \] so again $G_{\alpha,s}(x,t)\to-\infty$ …

**30. PDE-III-C4.2 — Corollary 4.2 (scaling and quantitative boundary data)** (Part III, m7, tier B)

> Let $s\in(0,1/2)$ and $A,R>0$. For the solution of Theorem 4.1: 1. The free-boundary radius is independent of the obstacle amplitude $A$: $$ a=R\sqrt{1-2s}. $$ 2. As $s\downarrow0$, $a/R\uparrow1$; as $s\uparrow1/2$, $a/R\downarrow0$. 3. The common value of solution and obstacle at the free boundary is $$ u(\pm a)=\varphi_{A,R}(\pm a)=2sAR^2. \tag{4.9} $$ 4. Near the free boundary, the contact density has the exact vanishing behavior $$ \rho(y)\sim \frac{A}{(1-s)(1-2s)c_sI_0}\bigl(2a(a-|y|)\bigr)^{1-s} \qquad(|y|\uparrow a). \tag{4.10} $$ 5. The total contact mass is explicit: $$ \mu(\mathbb R) =\frac{A}{c_sI_0D_s}\int_{-a}^{a}(a^2-y^2)^{1-s}\,dy =\frac{A\,a^{3-2s}}{c_sI_0D_s} B\!\left(\frac12,2-s\right). \tag{4.11} $$

**31. PDE-III-P4.3 — Proposition 4.3 (rigidity within the quadratic Sonine family)** (Part III, m7, tier B)

> Fix $0<s<1/2$, $A,R>0$, and $b>0$. Among densities of the form $$ \rho_b(y)=(C_0+C_1y^2)(b^2-y^2)^{-s}\mathbf 1_{[-b,b]}(y) $$ whose potential $u=G_s*\rho_b$ satisfies $u(x)=A(R^2-x^2)$ on $[-b,b]$, only $b=R\sqrt{1-2s}$ can satisfy $u\ge\varphi_{A,R}$ and $\rho_b\ge0$ on $\mathbb R$.

**32. PDE-III-C5.2 — Corollary 5.2 (sharp existence threshold)** (Part III, m7, tier B)

> For the compactly supported obstacle $\varphi_{A,R}=A(R^2-x^2)_+$ on $\mathbb R$: - for every $0<s<1/2$, an explicit decaying complementarity solution exists, with contact radius $R\sqrt{1-2s}$ (Theorem 4.1); - for every $1/2\le s<1$, no decaying complementarity solution with finite nonnegative compactly supported source exists (Theorem 5.1). Thus $s=1/2$ is sharp. In potential-theoretic terms this is the one-dimensional critical exponent at which the symmetric $2s$-stable kernel changes from decaying ($2s-1<0$) to growing ($2s-1>0$), with the logarithmic resonance at $2s=1$.

**33. PDE-IV-T1 — Theorem 1 (Exact spectral solution, positivity, and initial limit)** (Part IV, m1, tier B)

> Let $0<\alpha<1$ and $u_0\in L^2(0,\pi)$ with coefficients $a_n$ as in (1.1). Define, for $t>0$, $$ u_\alpha(t,x)=\sum_{n=1}^\infty a_n E_\alpha(-n^2 t^\alpha)\sin(nx). \tag{3.1} $$ Then: 1. the series (3.1) converges in $L^2(0,\pi)$ for every $t\ge0$ and in $D(A)$ for every $t>0$; it defines the unique mild solution of (1.7) in the sense of (1.8). If $u_0\in D(A^m)$ and compatibility holds so that the Caputo derivative is defined, (3.1) solves (1.7a) mode by mode; 2. $u_\alpha(t)\to u_0$ in $L^2(0,\pi)$ as $t\downarrow0$; 3. if $u_0\ge0$ a.e., then $u_\alpha(t,x)\ge0$ a.e. for every $t>0$; if in addition $u_0\not\equiv0$, then $u_\alpha(t,x)>0$ on $(0,\pi)$ for every $t>0$. 4. For $u_0\equiv1$, writing $U_\alpha(t,x)$, one has $0<U_\alpha( …

**34. PDE-IV-T5 — Theorem 5 (Exact large-time algebraic asymptotics)** (Part IV, m1, tier B)

> Fix $0<\alpha<1$. Let $u_\alpha$ be the solution (3.1) with $u_0\in L^2(0,\pi)$, $a_n$ as in (1.1). 1. For every $t\ge1$, $$ \left\|u_\alpha(t)-\frac{t^{-\alpha}}{\Gamma(1-\alpha)}A^{-1}u_0\right\|_{L^2(0,\pi)} \le C_\alpha\,t^{-2\alpha}\|u_0\|_{L^2(0,\pi)}. \tag{3.35} $$ The leading coefficient is exact: $$ \lim_{t\to\infty}t^\alpha u_\alpha(t) =\frac{1}{\Gamma(1-\alpha)}A^{-1}u_0\qquad\text{in }L^2(0,\pi). \tag{3.36} $$ 2. The boundary normal derivative satisfies, for $t\ge1$ (with the series from (3.29)), $$ \partial_xu_\alpha(t,0+) =\frac{t^{-\alpha}}{\Gamma(1-\alpha)}\sum_{n=1}^\infty\frac{a_n}{n} +O_\alpha\!\left(t^{-2\alpha}\|u_0\|_{L^2}\right)\qquad(t\to\infty). \tag{3.37} $$ If $u_0\in L^1(0,\pi)\cap L^2(0,\pi)$, then $\sum_{n\ge1} …

**35. PDE-IV-T6 — Theorem 6 (Caputo versus Riemann--Liouville: exact identity and initial layer)** (Part IV, m1, tier B)

> Fix $0<\alpha<1$ and $u_0\in L^2(0,\pi)$ with coefficients $a_n$. Define, for $t>0$, $$ V_\alpha(t,x)=\sum_{n=1}^\infty a_n\,t^{\alpha-1}E_{\alpha,\alpha}(-n^2t^\alpha)\sin(nx) =-A^{-1}\partial_t u_\alpha(t,x), \tag{3.41} $$ where the identity holds in $L^2(0,\pi)$ (indeed $\partial_t u_\alpha(t)\in L^2$ for $t>0$). Then: 1. $V_\alpha$ is the unique mild solution of the Riemann--Liouville problem $$ D_{0+}^\alpha V_\alpha+A V_\alpha=0\quad\text{in }(0,\pi), \qquad \lim_{t\downarrow0}I_{0+}^{1-\alpha}V_\alpha(t)=u_0\quad\text{in }L^2(0,\pi), \tag{3.42} $$ with zero Dirichlet boundary condition. 2. As $t\downarrow0$, $$ V_\alpha(t)=\frac{t^{\alpha-1}}{\Gamma(\alpha)}u_0+o(t^{\alpha-1})\quad\text{in }L^2(0,\pi), \qquad\text{i.e.}\qquad \lim_{t …

**36. PDE-IV-C4.1 — Corollary 4.1 (Sharp $A$-power threshold for constant data)** (Part IV, m1, tier B)

> For $u_0\equiv1$ and every fixed $t>0$, $$ U_\alpha(t)\in D(A^\beta)\quad\Longleftrightarrow\quad \beta<\frac54 \qquad(\beta\ge0). \tag{3.33} $$ In particular $U_\alpha(t)\in D(A^{1+\gamma})$ exactly for $\gamma<\frac14$ and $U_\alpha(t)\notin D(A^{5/4})$.

**37. PDE-IV-C4.2 — Corollary 4.2 (Sharp $H^{3/2}$ extension threshold for constant data)** (Part IV, m1, tier B)

> For $u_0\equiv1$ and every $t>0$, the zero extension $\widetilde U_\alpha(t)$ of $U_\alpha(t)$ belongs to $H^\sigma(\mathbb R)$ for all $\sigma<\frac32$ and fails to belong to $H^{3/2}(\mathbb R)$. Indeed, by (3.4) and $E_\alpha(-n^2t^\alpha)>0$, $$ \partial_xU_\alpha(t,0+)=\frac{4}{\pi}\sum_{n\ \mathrm{odd}}E_\alpha(-n^2t^\alpha)>0, \qquad \partial_xU_\alpha(t,\pi-)=- \partial_xU_\alpha(t,0+)\ne0, \tag{3.34} $$ so Theorem 4(3) applies with both boundary derivatives nonzero.

**38. PDE-V-T4 — Theorem 4 (Fundamental solutions and their tails)** (Part V, m6, tier B)

> For $0<s<1$ and $m=0$, the fundamental distributions of (W$_{s,0}$) are \[ K_s(t,\cdot)=\mathcal F^{-1}\bigl[\cos(t|\xi|^s)\bigr],\qquad L_s(t,\cdot)=\mathcal F^{-1}\left[\frac{\sin(t|\xi|^s)}{|\xi|^s}\right], \tag{3.8} \] so that every distributional/Schwartz solution of (W$_{s,0}$) is $u(t)=K_s(t,\cdot)*f+L_s(t,\cdot)*g$. For every $t\ne0$ they satisfy (3.5)–(3.6). In particular, as $|x|\to\infty$, \[ K_s(t,x)\sim \frac{A_{d,s}t^2}{2}|x|^{-d-2s},\qquad L_s(t,x)\sim \frac{A_{d,s}t^3}{6}|x|^{-d-2s}. \tag{3.9} \] Moreover, $K_s$ is even in $t$ and $L_s$ is odd in $t$.

**39. PDE-V-T6 — Theorem 6 (Exact center of mass above $s=\tfrac12$)** (Part V, m6, tier B)

> Let $0<s<1$, $m=0$, $f,g\in C_c^\infty(\mathbb R^d)$, and suppose $s>\tfrac12$. Then $|x|u(t,\cdot)\in L^1(\mathbb R^d)$ for all $t$, and the center of mass \[ M(t):=\int_{\mathbb R^d}x\,u(t,x)\,dx\in\mathbb R^d \tag{4.5} \] is given exactly by \[ M(t)=M_f+tM_g,\qquad M_f=\int_{\mathbb R^d}x\,f(x)\,dx,\quad M_g=\int_{\mathbb R^d}x\,g(x)\,dx. \tag{4.6} \] Thus, above the critical order $s=\tfrac12$, the center of mass moves with the constant free velocity $M_g$.

**40. PDE-V-T7 — Theorem 7 (Closed form in Fresnel integrals)** (Part V, m6, tier B)

> For $t\in\mathbb R$, $t\ne0$, and $x\in\mathbb R\setminus\{0\}$, \[ K_{1/2}(t,x)=\frac{|t|}{\pi |x|^{3/2}} \left[ \cos\!\left(\frac{t^2}{4|x|}\right)C_0(b) +\sin\!\left(\frac{t^2}{4|x|}\right)S_0(b) \right],\qquad b=\frac{|t|}{2\sqrt{|x|}}, \tag{5.1} \] where \[ C_0(b)=\int_0^b\cos(v^2)\,dv,\qquad S_0(b)=\int_0^b\sin(v^2)\,dv. \tag{5.2} \] Equivalently, \[ K_{1/2}(t,x)=\frac{|t|}{\pi|x|^{3/2}}\int_0^{\frac{|t|}{2\sqrt{|x|}}} \cos\!\left(v^2-\frac{t^2}{4|x|}\right)\,dv. \tag{5.3} \]

**41. PDE-V-C7.1 — Corollary 7.1 (Direct tail check)** (Part V, m6, tier B)

> For fixed $t\ne0$, as $|x|\to\infty$, $b\downarrow0$, and \[ \int_0^b\cos(v^2-b^2)\,dv=b+O(b^5) =\frac{|t|}{2\sqrt{|x|}}+O(|x|^{-5/2}), \] so (5.1) gives \[ K_{1/2}(t,x)=\frac{t^2}{2\pi |x|^2}+O(|x|^{-4}). \tag{5.4} \] This agrees with (3.5): for $d=1,s=\tfrac12$, \[ A_{1,1/2}=\frac{2^1\cdot(1/2)\Gamma(1)}{\pi^{1/2}\Gamma(1/2)}=\frac1\pi, \qquad \frac{A_{1,1/2}t^2}{2}=\frac{t^2}{2\pi}. \] In particular the tail is positive, and $K_{1/2}(t,x)\ne0$ for all sufficiently large $|x|$.

**42. PDE-V-P7.2 — Proposition 7.2 (Wave endpoint $s=1$, $d=1$)** (Part V, m6, tier B)

> For $t>0$, $m=0$, $s=1$, one has in $\mathcal S'(\mathbb R)$ \[ K_1(t,\cdot)=\frac12\bigl(\delta(\cdot-t)+\delta(\cdot+t)\bigr),\qquad L_1(t,\cdot)=\frac12\,\mathbf 1_{[-t,t]}, \tag{5.5} \] and the solution is d'Alembert's formula \[ u(t,x)=\frac{f(x-t)+f(x+t)}2+\frac12\int_{x-t}^{x+t}g(y)\,dy. \tag{5.6} \] In particular the algebraic tail coefficient $A_{d,s}$ vanishes as $s\to1$ (because $1/\Gamma(1-s)\to0$), consistently with (5.5)–(5.6) and Theorem 2.

**43. PDE-VI-T2.3 — Theorem 2.3 (Positive Gaussian mixture, maximum principle and scaling)** (Part VI, m2, tier C)

> Let $0<s<1$, $\lambda\ge0$, $t>0$, and let $$ g_u(x):=(4\pi u)^{-d/2}\exp\!\Bigl(-\frac{|x|^2}{4u}\Bigr),\qquad u>0, $$ be the Fourier-heat kernel, characterized by $\hat g_u(\xi)=e^{-u|\xi|^2}$. Then: **(a)** The fundamental solution is the Gaussian mixture $$ p_{\lambda,t}(x)=\int_0^\infty g_u(x)\,\mu_{\lambda,t}(du) =e^{t\lambda^{2s}}\int_0^\infty g_u(x)e^{-\lambda^2u}q_t(u)\,du \quad (\lambda>0). \tag{2.5} $$ It is a smooth, strictly positive probability density on $\mathbb R^d$. **(b)** For every $f\in L^1(\mathbb R^d)$ (or $f\in L^2(\mathbb R^d)$ by density) with $f\ge0$ a.e., $$ u(x,t)=\int_0^\infty (g_u*f)(x)\,\mu_{\lambda,t}(du)\ge0 . \tag{2.6} $$ Consequently $e^{-tL_{\lambda,s}}$ is positivity preserving; it is also an $L^\infty$ …

**44. PDE-VI-C4.4 — Corollary 4.4 (Exact consistency checks)** (Part VI, m2, tier C)

> 1. At $d=1$ and $s=1/2$, Theorem 6.1 below gives the closed form $p_{\lambda,t}(x)=\dfrac{e^{t\lambda}\lambda t}{\pi\sqrt{x^2+t^2}}K_1(\lambda\sqrt{x^2+t^2})$. Using $K_1(z)\sim\sqrt{\pi/(2z)}e^{-z}$ as $z\to\infty$, its tail constant is \(t\sqrt{\lambda/(2\pi)}e^{t\lambda}\), which equals (4.5) for $d=1,s=1/2$. 2. At $d=1,s=1/2,\lambda=0$, the same formula gives $p_{0,t}(x)=t/[\pi(x^2+t^2)]\sim (t/\pi)x^{-2}$, in agreement with (4.6) since $C_{0,1,1/2}=1/\pi$. 3. Numerical verification of (4.4), (4.5), (4.6) for several $d,s$ is in §4–§5 of `verification_output.txt`. ---

**45. PDE-VI-T5.1 — Theorem 5.1 (Exact moments for $\lambda>0$)** (Part VI, m2, tier C)

> Let $\lambda>0$, $t>0$, $0<s<1$ and $d\ge1$. Then all polynomial moments of $p_{\lambda,t}$ are finite. For every multi-index $\alpha\in\mathbb N_0^d$, $$ \int_{\mathbb R^d}x^\alpha p_{\lambda,t}(x)\,dx =i^{|\alpha|}\left.\partial_\xi^\alpha \exp\!\left(-t\bigl[(\lambda^2+|\xi|^2)^s-\lambda^{2s}\bigr]\right)\right|_{\xi=0}. \tag{5.1} $$ In particular odd moments vanish, and $$ \int_{\mathbb R^d}|x|^2p_{\lambda,t}(x)\,dx=2dst\,\lambda^{2s-2}. \tag{5.2} $$ For $d=1$, writing $m_k(t):=\int_{\mathbb R}x^kp_{\lambda,t}(x)\,dx$, one has $m_{2k+1}=0$, and $$ \begin{aligned} m_2(t)&=2st\,\lambda^{2s-2},\\ m_4(t)&=12s(1-s)t\,\lambda^{2s-4} +12s^2t^2\,\lambda^{4s-4},\\ m_6(t)&=120s(1-s)(2-s)t\,\lambda^{2s-6} +360s^2(1-s)t^2\,\lambda^{4s-6} +120s^3t^3 …

**46. PDE-VI-T5.2 — Theorem 5.2 (Sharp polynomial-moment transition at $\lambda=0$)** (Part VI, m2, tier C)

> For $0<s<1$, $t>0$, $d\ge1$ and $q\ge0$, $$ \int_{\mathbb R^d}|x|^q p_{0,t}(x)\,dx<\infty \quad\Longleftrightarrow\quad q<2s. \tag{5.5} $$ At $q=2s$ the integral diverges logarithmically. For every $\lambda>0$ and every $q\ge0$, $\int_{\mathbb R^d}|x|^q p_{\lambda,t}(x)\,dx<\infty$.

**47. PDE-VI-T6.1 — Theorem 6.1 (Bessel-kernel form)** (Part VI, m2, tier C)

> Let $d=1$, $s=1/2$, $\lambda>0$, $t>0$. Then the fundamental solution of $\partial_tu+L_{\lambda,1/2}u=0$ with Fourier multiplier $\sqrt{\lambda^2+\xi^2}-\lambda$ is $$ \boxed{\; p_{\lambda,t}(x)=\frac{e^{t\lambda}\,\lambda t}{\pi\sqrt{x^2+t^2}}\, K_1\!\bigl(\lambda\sqrt{x^2+t^2}\bigr),\qquad x\in\mathbb R, \;} \tag{6.1} $$ where $K_1$ is the modified Bessel function of the second kind (the positive decreasing solution of $z^2K_1''+zK_1'-(z^2+1)K_1=0$ on $(0,\infty)$).

**48. PDE-VI-C6.2 — Corollary 6.2 (Limits and tail constant)** (Part VI, m2, tier C)

> Under the hypotheses of Theorem 6.1: $$ \lim_{\lambda\downarrow0}p_{\lambda,t}(x)=\frac{t}{\pi(x^2+t^2)} =p_{0,t}(x)\quad (s=1/2), \tag{6.3} $$ and $$ p_{\lambda,t}(x)\sim \frac{t\sqrt{\lambda}}{\sqrt{2\pi}}\,e^{t\lambda}\,e^{-\lambda|x|}|x|^{-3/2}, \qquad |x|\to\infty, \tag{6.4} $$ which is (4.4)–(4.5) with $d=1,s=1/2$.

**49. PDE-VI-T7.1 — Theorem 7.1 (Positivity, exact eigenmodes and spectral gap)** (Part VI, m2, tier C)

> Let $\Omega=(0,\pi)$, $A=-\partial_x^2$ with Dirichlet domain $H^2(0,\pi)\cap H_0^1(0,\pi)$, eigenpairs $(n^2,\phi_n)$ as in §1.2, and $B_{\lambda,s}=(\lambda^2+A)^s-\lambda^{2s}$ for $\lambda\ge0$, $0<s<1$. **(a) Positivity and comparison.** The semigroup $e^{-tB_{\lambda,s}}$ is positivity preserving on $L^2(0,\pi)$: if $f\ge0$ a.e., then $(e^{-tB_{\lambda,s}}f)(x)\ge0$ a.e. and, for $t>0$, pointwise. It is an $L^\infty$ contraction and satisfies the comparison principle. In particular the Dirichlet spectral problem has no sign-changing violation of the maximum principle for any $\lambda\ge0$ and $s\in(0,1)$. **(b) Exact eigenmode solution.** For every $f=\sum_{n\ge1}f_n\phi_n\in L^2(0,\pi)$, $$ u(x,t)=\sum_{n=1}^{\infty}f_n\,e^{-t\mu_n(\ …

**50. PDE-VII-P3 — Proposition 3 (sign threshold \(\alpha=s\), non-uniqueness of harmonic powers, and counterexample)** (Part VII, m4, tier C)

> Let \(0<s<\tfrac12\). For every \(0\le\alpha<2s\), \[ \operatorname{sgn}\mathcal C_s(\alpha)= \begin{cases} +1,&0\le\alpha<s,\\ 0,&\alpha=s,\\ -1,&s<\alpha<2s. \end{cases} \tag{2.14} \] Consequently: 1. \((-\Delta)^s x_+^\alpha>0\) on \((0,\infty)\) for \(0\le\alpha<s\), while \((-\Delta)^s x_+^\alpha<0\) on \((0,\infty)\) for \(s<\alpha<2s\). In particular the nonnegative function \(x_+^\alpha\) can have a strictly negative fractional Laplacian. 2. **Exact \(s\)-harmonic power:** \(u_s(x):=x_+^s\) satisfies \[ (-\Delta)^s u_s=0 \quad\text{in }(0,\infty),\qquad u_s=0\text{ on }(-\infty,0]. \tag{2.15} \] In \(d\) dimensions, \(u_s(x):=x_{d,+}^s\) likewise satisfies \((-\Delta)^s u_s=0\) in \(H\) and \(u_s=0\) on \(H^c\). Hence the zero-exter …

**51. PDE-VII-T4 — Theorem 4 (exact ground-state identity on a half-space)** (Part VII, m4, tier C)

> Let \(0<s<1\), \(d\ge1\). For every \(u\in C_c^\infty(H)\) define \(w(x):=u(x)/h_s(x)\) for \(x\in H\) and \(w:=0\) on \(H^c\). Then \[ \boxed{ Q_s(u)=\int_H h_s(x)w(x)^2\,(-\Delta)^s h_s(x)\,dx +\frac{c_{d,s}}2\iint_{H\times H} \frac{h_s(x)h_s(y)\,(w(x)-w(y))^2}{|x-y|^{d+2s}}\,dx\,dy . } \tag{3.3} \] Consequently, \[ Q_s(u)=C_+(s)\int_H \frac{|u(x)|^2}{x_d^{2s}}\,dx +\frac{c_{d,s}}2\iint_{H\times H} \frac{h_s(x)h_s(y)\,(w(x)-w(y))^2}{|x-y|^{d+2s}}\,dx\,dy\ge C_+(s)\int_H \frac{|u(x)|^2}{x_d^{2s}}\,dx . \tag{3.4} \] In one dimension \(d=1\), (3.4) reads \[ Q_s(u)=\int_{(0,\infty)}|\xi|^{2s}|\widehat u(\xi)|^2\,\frac{d\xi}{2\pi} =\frac{c_{1,s}}2\iint_{0}^{\infty}\frac{(u(x)-u(y))^2}{|x-y|^{1+2s}}\,dx\,dy, \tag{3.5} \] and the same identity h …

**52. PDE-VII-T6 — Theorem 6 (sharpness: exact ratio for an explicit family)** (Part VII, m4, tier C)

> Let \(0<s<1\), \(\eta>0\), \(\varepsilon>0\). In one dimension define \[ v_{\eta,\varepsilon}(x):=x^{s-\frac12+\eta}e^{-\varepsilon x}\,\mathbf 1_{\{x>0\}}. \tag{4.1} \] Then \(v_{\eta,\varepsilon}\in H^s_0((0,\infty))\), and \[ \boxed{ \frac{Q_s(v_{\eta,\varepsilon})} {\displaystyle\int_0^\infty |v_{\eta,\varepsilon}(x)|^2x^{-2s}\,dx} = \mathcal R_s(\eta):= \frac{\Gamma\!\left(s+\tfrac12+\eta\right)\Gamma\!\left(s+\tfrac12\right)} {\sqrt\pi\,\Gamma\!\left(\eta+\tfrac12\right)} , } \tag{4.2} \] which is independent of \(\varepsilon>0\). Moreover, \[ \lim_{\eta\downarrow0}\mathcal R_s(\eta)=C_+(s)=\frac{\Gamma(\tfrac12+s)^2}{\pi}, \tag{4.3} \] so \(C_+(s)\) is sharp in \(d=1\). In \(d\ge1\), fix any nonzero real \(\phi\in C_c^\infty(\mathbb …

**53. PDE-VII-C7 — Corollary 7 (non-attainment on \(C_c^\infty\) and critical endpoint failure)** (Part VII, m4, tier C)

> 1. For every \(0<s<1,d\ge1\), no nonzero \(u\in C_c^\infty(H)\) attains equality in (3.8). Indeed, equality in (3.4) forces the nonnegative double integral to vanish; since \(h_s>0\) on \(H\), this forces \(w\) to be constant on \(H\) (the difference \(w(x)-w(y)\) vanishes for a.e. \(x,y\in H\), so \(w=\mathrm{const}\) a.e.). But \(u\in C_c^\infty(H)\) implies \(w=u/h_s\) is compactly supported away from \(x_d=0\), hence the constant is \(0\), and \(u=0\). 2. The formal ground-state profile \(h_s=x_{d,+}^{s-1/2}\) is not in \(H^s(\mathbb R^d)\): by Lemma 1 it sits exactly at the critical exponent \(\alpha=s-\tfrac12\), and its square is not integrable at \(x_d=\infty\). Thus the natural Euler–Lagrange optimizer is not an admissible test fun …

**54. PDE-VII-P8 — Proposition 8 (whole-line even power action and exact gap)** (Part VII, m4, tier C)

> Let \(0<s<1/2\) and \(-1<\alpha<2s\). For \(x\ne0\), \[ (-\Delta)^s|x|^\alpha(x)=\mathcal E_s(\alpha)\,|x|^{\alpha-2s}, \tag{5.1} \] where \[ \mathcal E_s(\alpha) =c_{1,s}\left[ I_{s,\alpha}^{\mathrm{tot}} -\frac{\Gamma(1+\alpha)\Gamma(2s-\alpha)}{\Gamma(2s+1)} \right], \tag{5.2} \] with \(I_{s,\alpha}^{\mathrm{tot}}\) the full-line integral computed in (2.11) (note that \(I_{s,\alpha}^{\mathrm{tot}}\) is the integral over all \(y\in\mathbb R\) of \((1-y_+^\alpha)/|1-y|^{1+2s}\), while (5.1) pairs the two sides \(y>0\) and \(y<0\)). At \(\alpha=s-\tfrac12\), \[ \mathcal E_s\!\left(s-\tfrac12\right) =C_{\mathrm H}(s) =2^{2s}\frac{\Gamma\!\left(\frac{1+2s}{4}\right)^2} {\Gamma\!\left(\frac{1-2s}{4}\right)^2}>0, \tag{5.3} \] and \[ \boxed{ C_+ …

**55. PDE-VII-P9 — Proposition 9 (endpoint and \(s=\tfrac12\) values)** (Part VII, m4, tier C)

> The sharp constant (1.7) satisfies \[ C_+(0+):=\lim_{s\downarrow0}C_+(s)=1, \qquad C_+(1-):=\lim_{s\uparrow1}C_+(s)=\frac{\Gamma(\tfrac32)^2}{\pi}=\frac14, \qquad C_+(\tfrac12)=\frac1\pi . \tag{6.1} \] Thus the formula interpolates between the formal \(s=0\) value \(1\) (where \(Q_0=\|u\|_2^2\) and the weight is \(1\)) and the classical one-dimensional Hardy constant \(1/4\) at \(s=1\).

**56. PDE-VIII-T2.1 — Theorem 2.1 (Exact plane waves and conserved quantities)** (Part VIII, m5, tier C)

> For every $\alpha>0$, $k\in\mathbb Z$ (or $k\in\mathbb R^d$), and $A>0$, the function $u_{k,A}$ in \eqref{eq:planewave} with $\omega=|k|^\alpha+A^2$ is a smooth exact solution of \eqref{eq:NLS}. Its mass and Hamiltonian $$ \mathcal M(u):=\int |u|^2\,dx,\qquad \mathcal H(u):=\int \overline u\,A_\alpha u\,dx+\frac12\int |u|^4\,dx $$ (called $\int_{\mathbb R^d}$ in the Euclidean case and $\int_{\mathbb T_{2\pi}}$ in the torus case) take the values $$ \mathcal M(u_{k,A})=2\pi A^2,\qquad \mathcal H(u_{k,A})=2\pi\left(|k|^\alpha A^2+\frac12 A^4\right) \quad\text{(torus)}, $$ and the corresponding densities per unit volume in $\mathbb R^d$. For smooth decaying or periodic solutions, $\mathcal M$ and $\mathcal H$ are conserved.

**57. PDE-VIII-P2.2 — Proposition 2.2 (Closed-form Bogoliubov matrix, discriminant, and mode classification)** (Part VIII, m5, tier C)

> Fix $k,A>0$, $\alpha>0$, and $m\neq0$. Define $a_m^{(k)},a_{-m}^{(k)},S=S_{k,\alpha}(m),T=T_{k,\alpha}(m)$ by \eqref{eq:aST}--\eqref{eq:T}. Then the linearized pair system is \eqref{eq:matrix}; the eigenvalues of $M_m$ are \begin{equation}\label{eq:eigen} \mu_\pm=\frac{T\pm\sqrt{\Delta}}{2},\qquad \Delta=S\bigl(S+4A^2\bigr), \end{equation} and the time dependence of the pair is a linear combination of $e^{-i\mu_\pm t}$. More precisely: 1. If $\Delta>0$, then $\mu_+,\mu_-$ are distinct real numbers, $M_m$ is diagonalizable, and the mode is a bounded oscillatory mode. 2. If $\Delta<0$, then necessarily $-4A^2<S<0$, and $$ \mu_\pm=\frac T2\pm\frac{i}{2}\sqrt{(-S)(S+4A^2)}. $$ The time eigenvalues $-i\mu_\pm$ have real parts $\pm\gamma_m$ with …

**58. PDE-VIII-C2.5 — Corollary 2.5 (Exact amplitude and exponent thresholds for carrier $|k|=1$)** (Part VIII, m5, tier C)

> Let $k=\pm1$, $0<\alpha<1$, and $A>0$. Then the negative set is $\mathcal N(1,\alpha)=\{\pm1\}$ and the zero set is $\mathcal Z(1,\alpha)=\varnothing$ (Lemma 2.3), and \begin{equation}\label{eq:Ac1} A_c(1,\alpha)=\frac12\sqrt{2-2^\alpha}. \end{equation} More explicitly: - for $0<A<A_c(1,\alpha)$ all modes are bounded; - for $A=A_c(1,\alpha)$ the mode $m=\pm1$ has $S=-4A^2$ and is a Jordan block (linear growth); - for $A>A_c(1,\alpha)$ the mode $m=\pm1$ grows exponentially with exact rate \begin{equation}\label{eq:gamma1} \gamma(A,\alpha)=\frac12\sqrt{\bigl(2-2^\alpha\bigr)\bigl(4A^2-(2-2^\alpha)\bigr)}. \end{equation} Equivalently, for fixed amplitude $A$: - if $0<A<1/2$, put $$ \alpha_c(A):=\log_2\bigl(2-4A^2\bigr)\in(0,1). $$ Then the pla …

**59. PDE-VIII-P2.7 — Proposition 2.7 (Explicit Jordan and exponential solutions; counterexamples)** (Part VIII, m5, tier C)

> These explicit linearized solutions show that all the borderline cases and growth rates above are sharp. **(a) Exact linear growth at $\alpha=1$ (counterexample to boundedness despite $S\ge0$).** Take $k=m=1$, $\alpha=1$, $A>0$. Then $$ a_1^{(1)}=1,\qquad a_{-1}^{(1)}=-1,\qquad S=0,\qquad T=2, $$ and $$ M_1=\begin{pmatrix}1+A^2&A^2\\-A^2&1-A^2\end{pmatrix},\qquad M_1-I=A^2\begin{pmatrix}1&1\\-1&-1\end{pmatrix}=:N,\quad N^2=0. $$ For the initial vector $(b_1(0),c_1(0))=(1,0)$, formula \eqref{eq:Jordan} gives the exact solution \begin{equation}\label{eq:Jordansol} b_1(t)=e^{-it}(1-iA^2t),\qquad c_1(t)=e^{-it}iA^2t. \end{equation} Since $a_{-1}=\overline{c_1}$, the corresponding perturbation in the factored frame is $$ w(t,x)=e^{-it}(1-iA^2t)e …

## Notes

- Authoritative statements and proofs: `results/census/sources_vol1/smy3j7b6h/<member>/report.md` (copies of companion `.ultramath/smy3j7b6h/<member>/report.md`).
- Statements were extracted automatically from the report headings and are capped at ~750 characters; definitions/hypotheses can precede the quoted excerpt in the report. Read the report section before judging.
- Internal duplication: check the volume's other parts, `results/census/sources/` and the companion archive; archival inputs are named inside the reports.
- An exact archive statement counts PRIOR (quote volume, swarm_dir, line); a close variant is KNOWN VARIANT; a short derivation from classical inputs is ELEMENTARY; search-relative only.
