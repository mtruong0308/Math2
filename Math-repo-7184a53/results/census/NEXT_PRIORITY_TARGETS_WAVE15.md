# Priority-audit targets — WAVE 15 (relativistic mechanics — the volume-I book `relativistic_mechanics_findings`, 95 theorem-type statements; 27 Dec 2026)

The compiled volume I `relativistic_mechanics_findings.tex` (*Relativistic Mechanics with Fractional Calculus: Verified Findings*,
swarm `smy3daw2a`, 8 accepted reports) is not in the census (it lives in the companion `.ultramath/`; byte-identical copies in
`results/census/sources_vol1/smy3daw2a/m1..m8/`). The eight parts follow the compiled volume's part order:
Part I = m6 (covariant fractional wave operators), Part II = m8 (proper-time dissipation), Part III = m3 (variational principles),
Part IV = m5 (subordinated telegraph processes), Part V = m2 (fractional oscillators), Part VI = m7 (kinetic transport),
Part VII = m1 (fractional Maxwell hydrodynamics), Part VIII = m4 (preferred frames and identifiability).
Wave 15 audits **all 95 theorem-type statements** of its eight parts (Theorem, Proposition, Corollary; lemmas, remarks and
counterexamples are not targets), ordered by distinctiveness (rank 1 = most distinctive):
Tier A (ranks 1–32): sharp classifications, thresholds, no-go results and exact solutions;
Tier B (ranks 33–64): structural identities, exact formulas and asymptotic expansions;
Tier C (ranks 65–95): corollaries, special values and routine refinements.

Each target gets one status — PRIOR / KNOWN VARIANT / ELEMENTARY / NOT FOUND — with evidence and locators.
`results/proofcheck/` packages exist for four reports: **REL-1** (Part II, `m8`), **REL-2** (Part IV, `m5`), **REL-3** (Part VI, `m7`),
**REL-4** (Part VII, `m1`), each VERIFIED or VERIFIED WITH CORRECTION for the whole source report (see `results/proofcheck/REL-*/verification_report.md`);
Parts I (m6), III (m3), V (m2), VIII (m4) have no package; the book as a whole has not had a priority audit. Statements below are extracted from the report headings; the full statement and proof are in the report.

## Parts

| part | member | title | theorem-type statements | proofcheck package |
|---|---|---|---:|---|
| I | m6 | Covariant fractional wave operators: Riesz powers, positivity thresholds, Huygens failure, massive tails | 11 | none |
| II | m8 | Covariant dissipation with proper-time memory: four-force geometry, passivity, Mittag-Leffler tails and clock mismatch | 8 | REL-1 |
| III | m3 | Fractional variational principles on proper time: particle actions, reparametrization, order gaps and mass-shell obstructions | 11 | none |
| IV | m5 | Stable-subordinated relativistic telegraph processes: exact kernels, light-cone crossing, positivity and fractional tail laws | 9 | REL-2 |
| V | m2 | Finite-amplitude relativistic fractional oscillators: elliptic periodic orbits, memory energy identities and order dependence | 15 | none |
| VI | m7 | Relativistic kinetic theory with fractional relaxation: mass-shell transport, complete monotonicity and finite-speed support | 14 | REL-3 |
| VII | m1 | Relativistic fractional hydrodynamics: causal viscous constitutive laws, sound dispersion and heat transport | 11 | REL-4 |
| VIII | m4 | Preferred frames and identifiability: Weyl fractional operators, anomalous scaling and clock comparisons | 16 | none |
| **total** | | | **95** | |

## Targets (rank order)

| rank | tier | ID | part / member | statement | title |
|---:|---|---|---|---|---|
| 1 | A | RM-II-T3.1 | II / m8 | Theorem 3.1 | global covariant relaxation: mass shell, passivity and stopping law |
| 2 | A | RM-I-T5.1 | I / m6 | Theorem 5.1 | positivity threshold |
| 3 | A | RM-I-T2.1 | I / m6 | Theorem 2.1 | even retarded kernels are local |
| 4 | A | RM-VII-T4.3 | VII / m1 | Theorem 4.3 | Cattaneo $\alpha=1$: exact characteristic speeds and causality threshold |
| 5 | A | RM-VI-T7.1 | VI / m7 | Theorem 7.1 | Exact divergence identities |
| 6 | A | RM-III-T2.2 | III / m3 | Theorem 2.2 | Quadratic action, order $0<\alpha<1$ |
| 7 | A | RM-III-T2.5 | III / m3 | Theorem 2.5 | Quadratic action, order $1<\alpha<2$ |
| 8 | A | RM-VII-T5.1 | VII / m1 | Theorem 5.1 | no finite propagation speed for $0<\alpha<1$ |
| 9 | A | RM-VII-T3.2 | VII / m1 | Theorem 3.2 | high-wavenumber dichotomy |
| 10 | A | RM-VII-T4.2 | VII / m1 | Theorem 4.2 | sound high-wavenumber dichotomy |
| 11 | A | RM-VI-T6.2 | VI / m7 | Theorem 6.2 | Monotone decay of relative entropy along characteristics |
| 12 | A | RM-VI-T5.1 | VI / m7 | Theorem 5.1 | Domain of dependence and finite light-speed support |
| 13 | A | RM-IV-T4.1 | IV / m5 | Theorem 4.1 | loss of finite propagation and light-cone crossing |
| 14 | A | RM-IV-T5.1 | IV / m5 | Theorem 5.1 | fractional moment threshold |
| 15 | A | RM-IV-T3.3 | IV / m5 | Theorem 3.3 | exact subordinated kernel, positivity, and normalization |
| 16 | A | RM-IV-T3.1 | IV / m5 | Theorem 3.1 | exact characteristic function after direct stable subordination |
| 17 | A | RM-V-T3.2 | V / m2 | Theorem 3.2 | positive-definite work form |
| 18 | A | RM-V-T3.4 | V / m2 | Theorem 3.4 | Caputo turning-point rebound |
| 19 | A | RM-V-T2.2 | V / m2 | Theorem 2.2 | Jacobi elliptic solution |
| 20 | A | RM-V-T4.1 | V / m2 | Theorem 4.1 | stability and exact algebraic tails |
| 21 | A | RM-VIII-T2.3 | VIII / m4 | Theorem 2.3 | preferred-direction rigidity; no Lorentz-covariant coordinate-time fractional derivative |
| 22 | A | RM-I-T6.1 | I / m6 | Theorem 6.1 | Support of R_{-2β} is {0} iff β∈N (fractional positive powers are nonlocal) |
| 23 | A | RM-I-T5.3 | I / m6 | Theorem 5.3 | support classification |
| 24 | A | RM-III-P4.1 | III / m3 | Proposition 4.1 | Order threshold for the fractional velocity |
| 25 | A | RM-III-P4.2 | III / m3 | Proposition 4.2 | No linear Caputo momentum can give a constant mass shell |
| 26 | A | RM-III-P6.1 | III / m3 | Proposition 6.1 | Mass shell and constrained inertial extrema |
| 27 | A | RM-III-P1.4 | III / m3 | Proposition 1.4 | Only the ordinary power preserves local reparametrization invariance |
| 28 | A | RM-VI-P4.4 | VI / m7 | Proposition 4.4 | No local re-initialization of Caputo relaxation for $\alpha<1$ |
| 29 | A | RM-VII-T3.1 | VII / m1 | Theorem 3.1 | stability for $0<\alpha\le1$ |
| 30 | A | RM-VII-T4.1 | VII / m1 | Theorem 4.1 | stability for $0<\alpha\le1$ |
| 31 | A | RM-VIII-T4.2 | VIII / m4 | Theorem 4.2 | The dispersion set is not Lorentz invariant for γ≠2 |
| 32 | A | RM-V-P1.1 | V / m2 | Proposition 1.1 | The harmonic potential necessarily selects a frame (no-go) |
| 33 | B | RM-VIII-T5.2 | VIII / m4 | Theorem 5.2 | warped-kernel identity |
| 34 | B | RM-VIII-T6.1 | VIII / m4 | Theorem 6.1 | identifiability map |
| 35 | B | RM-VII-P2.2 | VII / m1 | Proposition 2.2 | high-frequency passivity dichotomy |
| 36 | B | RM-I-C2.2 | I / m6 | Corollary 2.2 | symmetric absolute fractional powers are not retarded causal |
| 37 | B | RM-I-P2.5 | I / m6 | Proposition 2.5 | Lorentz invariance forces the standard positive-energy mass shell |
| 38 | B | RM-II-P1.1 | II / m8 | Proposition 1.1 | tangential/orthogonal decomposition |
| 39 | B | RM-II-C1.2 | II / m8 | Corollary 1.2 | mass shell versus "friction" inequalities |
| 40 | B | RM-III-P1.1 | III / m3 | Proposition 1.1 | Proper-time Caputo operators are Poincaré covariant |
| 41 | B | RM-III-P3.1 | III / m3 | Proposition 3.1 | Ostrogradsky instability |
| 42 | B | RM-IV-T2.1 | IV / m5 | Theorem 2.1 | telegraph kernel |
| 43 | B | RM-IV-T5.2 | IV / m5 | Theorem 5.2 | exact power-law tail |
| 44 | B | RM-IV-P4.3 | IV / m5 | Proposition 4.3 | the inverse stable clock also destroys compact support |
| 45 | B | RM-IV-C4.2 | IV / m5 | Corollary 4.2 | no Lorentz-covariant classical worldline interpretation |
| 46 | B | RM-IV-P3.2 | IV / m5 | Proposition 3.2 | small-$k$ cusp |
| 47 | B | RM-V-T3.6 | V / m2 | Theorem 3.6 | RL initial-data defect |
| 48 | B | RM-V-T2.3 | V / m2 | Theorem 2.3 | period formulas |
| 49 | B | RM-V-P2.4 | V / m2 | Proposition 2.4 | strict frequency redshift and limits |
| 50 | B | RM-V-P3.1 | V / m2 | Proposition 3.1 | exact energy balance |
| 51 | B | RM-V-C3.3 | V / m2 | Corollary 3.3 | Caputo energy bound and global existence |
| 52 | B | RM-V-P5.1 | V / m2 | Proposition 5.1 | rigorous nonrelativistic limit |
| 53 | B | RM-VI-T3.1 | VI / m7 | Theorem 3.1 | Mild solution, uniqueness and positivity |
| 54 | B | RM-VI-T4.1 | VI / m7 | Theorem 4.1 | Poincaré covariance of the family of initial-value problems |
| 55 | B | RM-VI-P6.1 | VI / m7 | Proposition 6.1 | Positivity of energy and causal currents |
| 56 | B | RM-VI-C7.4 | VI / m7 | Corollary 7.4 | Mellin injectivity: no nonzero radial compact perturbation conserves the current |
| 57 | B | RM-VI-C7.2 | VI / m7 | Corollary 7.2 | Strict nonconservation for positive perturbations |
| 58 | B | RM-VI-C7.3 | VI / m7 | Corollary 7.3 | Explicit finite excess and total decay |
| 59 | B | RM-VI-P8.1 | VI / m7 | Proposition 8.1 | RL relaxation: singular initial layer and loss of bounded positivity |
| 60 | B | RM-VII-P2.1 | VII / m1 | Proposition 2.1 | cut-plane representation for $0<\alpha<1$ |
| 61 | B | RM-VII-P6.2 | VII / m1 | Proposition 6.2 | no covariant law with coordinate time |
| 62 | B | RM-VII-C4.4 | VII / m1 | Corollary 4.4 | explicit superluminal Cattaneo counterexample |
| 63 | B | RM-VIII-T4.1 | VIII / m4 | Theorem 4.1 | dispersion of the time-fractional wave equation |
| 64 | B | RM-VIII-P3.3 | VIII / m4 | Proposition 3.3 | boost defect |
| 65 | C | RM-I-C2.3 | I / m6 | Corollary 2.3 | causality and formal self-adjointness |
| 66 | C | RM-I-P2.4 | I / m6 | Proposition 2.4 | boost witnesses |
| 67 | C | RM-I-C5.2 | I / m6 | Corollary 5.2 | No preservation of nonnegativity in 3+1 |
| 68 | C | RM-I-P7.1 | I / m6 | Proposition 7.1 | Massive 1+1 retarded propagator |
| 69 | C | RM-I-P7.2 | I / m6 | Proposition 7.2 | Massive 3+1 retarded propagator: mass alone destroys Huygens |
| 70 | C | RM-II-C3.2 | II / m8 | Corollary 3.2 | integer order \(\alpha=1\), and limits |
| 71 | C | RM-II-P3.3 | II / m8 | Proposition 3.3 | Poincare covariance with a material medium |
| 72 | C | RM-II-P5.1 | II / m8 | Proposition 5.1 | tail degeneracy and short-time resolution |
| 73 | C | RM-II-P5.2 | II / m8 | Proposition 5.2 | coordinate-time versus proper-time inference |
| 74 | C | RM-II-P5.3 | II / m8 | Proposition 5.3 | reservoir energy and momentum |
| 75 | C | RM-III-P1.2 | III / m3 | Proposition 1.2 | Coordinate-time Caputo derivative is not a four-vector |
| 76 | C | RM-III-C4.3 | III / m3 | Corollary 4.3 | The free constant normalized momentum model |
| 77 | C | RM-III-P5.1 | III / m3 | Proposition 5.1 | RL boundary divergence |
| 78 | C | RM-V-P2.1 | V / m2 | Proposition 2.1 | energy and periodicity |
| 79 | C | RM-V-P2.5 | V / m2 | Proposition 2.5 | triangular wave limit |
| 80 | C | RM-V-P4.3 | V / m2 | Proposition 4.3 | order limits |
| 81 | C | RM-V-P3.8 | V / m2 | Proposition 3.8 | Energy decay and L^2 bound for local damping |
| 82 | C | RM-VI-C2.3 | VI / m7 | Corollary 2.3 | Exact long-time asymptotic |
| 83 | C | RM-VI-P4.3 | VI / m7 | Proposition 4.3 | Stationarity, Lorentz covariance and no preferred frame |
| 84 | C | RM-VI-P8.3 | VI / m7 | Proposition 8.3 | Boost noncovariance of coordinate-time Caputo transport |
| 85 | C | RM-VII-C2.3 | VII / m1 | Corollary 2.3 | work passivity |
| 86 | C | RM-VIII-P3.1 | VIII / m4 | Proposition 3.1 | RL–Caputo identity, base shift and power rule |
| 87 | C | RM-VIII-C3.2 | VIII / m4 | Corollary 3.2 | No translation invariance and no Lorentz covariance |
| 88 | C | RM-VIII-T4.3 | VIII / m4 | Theorem 4.3 | scaling |
| 89 | C | RM-VIII-T4.4 | VIII / m4 | Theorem 4.4 | Caputo equation by the inverse stable subordinator |
| 90 | C | RM-VIII-P4.5 | VIII / m4 | Proposition 4.5 | no conservation; dissipative character |
| 91 | C | RM-VIII-P5.1 | VIII / m4 | Proposition 5.1 | inertial-clock scaling |
| 92 | C | RM-VIII-C5.1a | VIII / m4 | Corollary 5.1a | rate exponent |
| 93 | C | RM-VIII-C5.1b | VIII / m4 | Corollary 5.1b | a limit of the rotation |
| 94 | C | RM-VIII-C5.2a | VIII / m4 | Corollary 5.2a | rigidity |
| 95 | C | RM-VIII-P5.3 | VIII / m4 | Proposition 5.3 | Proper time is Poincare invariant |

## Target statements (rank order; quoted excerpts)

**1. RM-II-T3.1 — Theorem 3.1 (global covariant relaxation: mass shell, passivity and stopping law)** (Part II, m8, tier A)

> Assume \(\rho_0\ge0\), \(\lambda>0\), \(0<\alpha<1\). Then: 1. **(Global solution and positivity.)** The unique solution of (3.3) in \(\mathcal A_{\mathrm{loc}}\) is \[ \rho(\tau)=\rho_0 E_\alpha(-\lambda\tau^\alpha). \tag{3.6} \] It satisfies \(\rho\in C([0,\infty))\cap AC[0,T]\) for every \(T>0\), \[ 0<\rho(\tau)\le\rho_0\quad(\rho_0>0),\qquad \rho'(\tau)<0\quad(\tau>0), \tag{3.7} \] and \(\rho(\tau)\to0\) as \(\tau\to\infty\). 2. **(Mass shell and proper-time consistency.)** The curve (3.4)--(3.5) is future timelike, with \[ u(\tau)\cdot u(\tau)=1,\qquad u(\tau)\cdot U=\cosh\rho(\tau)\ge1, \quad\text{and}\quad p^2=m^2. \tag{3.8} \] Since \(dx/d\tau=u\) and \(u^2=1\), the parameter \(\tau\) in (3.5) is exactly the proper time of the const …

**2. RM-I-T5.1 — Theorem 5.1 (positivity threshold)** (Part I, m6, tier A)

> 1. In \(1+1\), for every \(\alpha>0\), \(K_\alpha^{(2)}=R_{2\alpha}^{(2)}\) is a nonnegative locally integrable function. Thus it defines a positive Radon measure on every compact set and convolution with it preserves nonnegativity. 2. In \(3+1\), \(K_1^{(4)}\) and \(K_\alpha^{(4)}\) for every \(\alpha>1\) are positive locally finite measures. For every \(0<\alpha<1\), \(K_\alpha^{(4)}\) is not a positive distribution: there exists \(\varphi\in C_c^\infty(\mathbb R^{1,3})\), \(\varphi\ge0\), supported strictly inside \(\{t>|\mathbf x|\}\), such that \[ \langle K_\alpha^{(4)},\varphi\rangle<0. \tag{5.1} \]

**3. RM-I-T2.1 — Theorem 2.1 (even retarded kernels are local)** (Part I, m6, tier A)

> Let \(K\in\mathcal S'(\mathbb R^{1+d})\) be real and even: \(K(-x)=K(x)\). Suppose that as a convolution operator it is retarded causal, i.e. \(\operatorname{supp}K\subseteq\overline V_+\). Then \(\operatorname{supp}K=\{0\}\). Hence \(K\) is a finite linear combination of derivatives of \(\delta_0\), and \(\widehat K(k)\) is a polynomial in \(k\).

**4. RM-VII-T4.3 — Theorem 4.3 (Cattaneo $\alpha=1$: exact characteristic speeds and causality threshold)** (Part VII, m1, tier A)

> Let $\alpha=1$ and $C=\eta_L/w$, $\tau>0$, $w>0$.  The linearised longitudinal system (1.5) with $\Pi=-(G_1*\partial_xv)$, $G_1=\eta_L e^{-t/\tau}/\tau$, is equivalent (for smooth solutions) to $$ \partial_t\begin{pmatrix}\delta\varepsilon\\ v\\ \Pi\end{pmatrix} +A\,\partial_x\begin{pmatrix}\delta\varepsilon\\ v\\ \Pi\end{pmatrix} = \begin{pmatrix}0\\0\\-\Pi/\tau\end{pmatrix}, \qquad A=\begin{pmatrix}0&w&0\\ c_s^2/w&0&1/w\\ 0&\eta_L/\tau&0\end{pmatrix}. \tag{4.5} $$ The eigenvalues of $A$ are $$ \lambda\in\left\{0,\ \pm v_L\right\},\qquad v_L^2=c_s^2+\frac{\eta_L}{w\tau}. \tag{4.6} $$ The system is strictly hyperbolic, stable for $k\neq0$ (all roots of its dispersion cubic $\tau s^3+s^2+(c_s^2\tau+\eta_L/w)k^2s+c_s^2k^2=0$ have $\operatorna …

**5. RM-VI-T7.1 — Theorem 7.1 (Exact divergence identities)** (Part VI, m7, tier A)

> Let $f_\alpha$ be the mild solution (3.2), let $N^\mu$ and $T^{\mu\nu}$ be the currents (1.1), and assume the moment integrability of Assumption (A1). Then, on the future of $\Sigma_{n,a}$, $$ \boxed{ \partial_\mu N^\mu(x) =\frac{m}{\tau_c}\int_{\mathcal H_m^+} \phi_\alpha'\!\left(\frac{s_{n,a}(x,p)}{\tau_c}\right) h_0(x_0(x,p),p)\,d\mu_m(p) } \tag{7.1} $$ and, for every $\nu$, $$ \boxed{ \partial_\mu T^{\mu\nu}(x) =\frac{m}{\tau_c}\int_{\mathcal H_m^+} p^\nu\, \phi_\alpha'\!\left(\frac{s_{n,a}(x,p)}{\tau_c}\right) h_0(x_0(x,p),p)\,d\mu_m(p), } \tag{7.2} $$ where $h_0(x_0,p)=f_0(x_0,p)-f_{\rm eq}(p)$. Equivalently, using Lemma 2.1(ii), $$ \partial_\mu N^\mu(x) =-\frac{m}{\tau_c^\alpha} \int_{\mathcal H_m^+} s_{n,a}(x,p)^{\alpha-1} E_{\alpha …

**6. RM-III-T2.2 — Theorem 2.2 (Quadratic action, order $0<\alpha<1$)** (Part III, m3, tier A)

> Let $0<\alpha<1$ and let $S_\alpha^{(2)}$ be the action (2.1). 1. **Weak Euler--Lagrange equation.**  Write $q^\mu={}^C D_{a+}^{\alpha}x^\mu$ and $p_\mu=K\eta_{\mu\nu}q^\nu$.  A curve $x$ with $x'\in L^1$ and $q\in L^2$ is stationary against compactly supported variations $\varphi\in C_c^\infty(a,b)^{1+d}$ if and only if $$ D_{b-}^{\alpha}p_\mu=0\qquad(\mu=0,\ldots,d) \tag{2.4} $$ in $\mathcal D'(a,b)$.  Consequently every stationary curve satisfies $$ p_\mu(\tau)=C_\mu\,\frac{(b-\tau)^{\alpha-1}}{\Gamma(\alpha)} \tag{2.5} $$ for constants $C_\mu$. 2. **No nontrivial bounded/classical extremals.**  If in addition $x\in C^1([a,b])$ (so $u=x'$ is bounded near $a$), then the only stationary curve is $x=\text{constant}$.  In particular no unit- …

**7. RM-III-T2.5 — Theorem 2.5 (Quadratic action, order $1<\alpha<2$)** (Part III, m3, tier A)

> Let $1<\alpha<2$, put $\gamma=2-\alpha\in(0,1)$, and let $S_\alpha^{(2)}$ be (2.1) on $C^2([a,b])$.  Then: 1. The weak Euler--Lagrange equation is $$ \left(I_{b-}^{\gamma}p_\mu\right)''=0 \qquad\text{in }\mathcal D'(a,b), \tag{2.14} $$ with $p_\mu=K\eta_{\mu\nu}{}^C D_{a+}^{\alpha}x^\nu$. Consequently $$ p_\mu(\tau)= A_\mu\,\frac{(b-\tau)^{\alpha-2}}{\Gamma(\alpha-1)} +B_\mu\,\frac{(b-\tau)^{\alpha-1}}{\Gamma(\alpha)} . \tag{2.15} $$ 2. Every $C^2$ stationary curve is affine: $$ x^\mu(\tau)=x_0^\mu+v^\mu\tau,\qquad x''=0,\qquad {}^C D_{a+}^{\alpha}x=0,\qquad p_\mu=0 . \tag{2.16} $$ Thus there is no nonzero canonical momentum and no positive mass shell for a smooth extremal. 3. If a nonzero solution of (2.14) is bounded at the initial endpoi …

**8. RM-VII-T5.1 — Theorem 5.1 (no finite propagation speed for $0<\alpha<1$)** (Part VII, m1, tier A)

> Let $0<\alpha<1$, $\eta,\tau,w>0$, and let $E$ be the shear fundamental solution of (1.3)--(1.4) with $v(0,x)=\delta(x)$ and zero stress prehistory.  Then for every $c>0$ there is $x\ne0$ such that $E(t,x)\neq0$ for some $t$ with $0<t<|x|/c$.  Equivalently, the support of $E$ is not contained in the forward cone $\{(t,x):t\ge |x|/c\}$ for any finite $c$.

**9. RM-VII-T3.2 — Theorem 3.2 (high-wavenumber dichotomy)** (Part VII, m1, tier A)

> Let $\beta:=1+\alpha$, let $k\in\mathbb R\setminus\{0\}$ (real), and put $$ R(k):=\left(\frac{Ck^2}{\tau^\alpha}\right)^{1/\beta},\qquad C=\eta/w . \tag{3.2} $$ (a) If $0<\alpha<1$ (so $1<\beta<2$), equation (S$_\alpha$) has two roots $s_\pm(k)$ in the cut plane with $$ s_\pm(k)=R(k)\,e^{\pm i\pi/\beta}+o(R(k)) \quad\text{as } |k|\to\infty, \tag{3.3} $$ and the corresponding roots have $$ \operatorname{Re}s_\pm(k) =R(k)\cos\!\Big(\frac{\pi}{\beta}\Big)(1+o(1))<0, \qquad \frac{|\operatorname{Im}s_\pm(k)|}{|k|} =\left(\frac{C}{\tau^\alpha}\right)^{1/\beta} |\sin(\pi/\beta)|\,|k|^{\frac{1-\alpha}{1+\alpha}}(1+o(1))\longrightarrow\infty . \tag{3.4} $$ Thus the phase velocity is unbounded (superluminal high-frequency propagation), even though al …

**10. RM-VII-T4.2 — Theorem 4.2 (sound high-wavenumber dichotomy)** (Part VII, m1, tier A)

> Here $k\in\mathbb R\setminus\{0\}$ is real. (a) If $0<\alpha<1$, the roots with large $|k|$ obey the same leading asymptotics as in (3.3): $$ s_\pm(k)=\left(\frac{Ck^2}{\tau^\alpha}\right)^{1/(1+\alpha)} e^{\pm i\pi/(1+\alpha)}+o\!\left(|k|^{2/(1+\alpha)}\right), \qquad C=\eta_L/w . \tag{4.2} $$ All other terms in (L$_\alpha$) are of lower order: with $s=O(k^{2/(1+\alpha)})$, $s^2=O(k^{4/(1+\alpha)})$ and $k^2\tau^\alpha c_s^2s^\alpha=O(k^{2+2\alpha/(1+\alpha)})$ are both $o(|k|^{2(1+\alpha+1)/(1+\alpha)})$, while the leading terms are the balance of $\tau^\alpha s^{\alpha+2}$ and $Ck^2s$.  Hence again $\operatorname{Re}s_\pm<0$ and $|\operatorname{Im}s_\pm|/|k|\to\infty$. (b) If $1<\alpha<2$, the two roots near the sound cone have the expa …

**11. RM-VI-T6.2 — Theorem 6.2 (Monotone decay of relative entropy along characteristics)** (Part VI, m7, tier A)

> Let $f_{\rm eq}>0$, $f_0\ge0$, and let $f_\alpha$ be the solution (3.2). Fix a characteristic labeled by $(x_0,p)\in\Sigma_{n,a}\times\mathcal H_m^+$. Then $$ s\longmapsto \mathcal D(f_\alpha(x_0+(p/m)s,p)\,|\,f_{\rm eq}(p)) \tag{6.4} $$ is nonincreasing on $[0,\infty)$, and is strictly decreasing whenever $f_0(x_0,p)\ne f_{\rm eq}(p)$ and $\phi_\alpha(s/\tau_c)\in(0,1)$. More explicitly, with $\varphi=\phi_\alpha(s/\tau_c)$ and $f_\varphi=(1-\varphi)f_{\rm eq}+\varphi f_0$, $$ \frac{d}{ds}\mathcal D(f_\varphi|f_{\rm eq}) =\frac{1}{\tau_c}\phi_\alpha'(s/\tau_c)\, \big(f_0-f_{\rm eq}\big)\log\frac{f_\varphi}{f_{\rm eq}} \le0. \tag{6.5} $$ Consequently, for localized data with integrable relative-entropy excess, the total Lagrangian relative …

**12. RM-VI-T5.1 — Theorem 5.1 (Domain of dependence and finite light-speed support)** (Part VI, m7, tier A)

> Let $f_\alpha$ be the mild solution (3.2) on the future of $\Sigma_{n,a}$. (i) For every $x$ on the future side of $\Sigma_{n,a}$ and every $p\in\mathcal H_m^+$, $$ f_\alpha(x,p)-f_{\rm eq}(p) \quad\text{depends only on}\quad f_0(x_0,p)-f_{\rm eq}(p), \qquad x_0=x-\frac{p(n\cdot x-a)}{n\cdot p}\in\Sigma_{n,a}. \tag{5.1} $$ Thus the domain of dependence of $f_\alpha(x,p)$ is contained in the intersection of $\Sigma_{n,a}$ with the past light cone of $x$ along momentum $p$. (ii) Suppose in the laboratory frame $n=(1,\mathbf0)$, $a=0$ that for each $p$, the initial deviation $f_0(0,\mathbf y,p)-f_{\rm eq}(p)$ is supported in a ball $|\mathbf y|\le R_p$. Then for all $t\ge0$, $$ f_\alpha(t,\mathbf x,p)-f_{\rm eq}(p)=0 \quad\text{whenever}\quad …

**13. RM-IV-T4.1 — Theorem 4.1 (loss of finite propagation and light-cone crossing)** (Part IV, m5, tier A)

> Fix $0<\alpha<1$, $t>0$, and any $R>0$. Then \[ \Pr\bigl(|Y(t)|>R\bigr) \ge \int_{R/c}^{\infty}e^{-\lambda s} f_{\alpha,\kappa}(t,s)\,ds>0. \tag{4.1} \] In particular, taking $R=ct$, \[ \Pr\bigl(|Y(t)|>ct\bigr)>0 \qquad\text{for every }t>0. \tag{4.2} \] Hence the support of the law of $Y(t)$ is all of $\mathbb R$ for every $t>0$; there is no finite propagation speed. The process has a strictly positive density everywhere and puts positive mass strictly outside the future light cone $|x|\le ct$ of the initial event $(0,0)$.

**14. RM-IV-T5.1 — Theorem 5.1 (fractional moment threshold)** (Part IV, m5, tier A)

> For $Y(t)=X_{S(t)}$ with $t>0$ and $0<\alpha<1$: \[ \mathbb E\bigl[|Y(t)|^p\bigr]<\infty \quad\Longleftrightarrow\quad 0<p<2\alpha. \tag{5.1} \] At $p=2\alpha$ and for all $p>2\alpha$ the absolute moment is infinite. Consequently: * the second moment and variance are infinite for every $\alpha\in(0,1)$; * the first absolute moment is finite if and only if $\alpha>\tfrac12$; * when $\alpha\le\tfrac12$, even the mean absolute displacement is infinite.

**15. RM-IV-T3.3 — Theorem 3.3 (exact subordinated kernel, positivity, and normalization)** (Part IV, m5, tier A)

> Let $q_{\alpha,\kappa}(t,x)$ be the law of $Y(t)=X_{S(t)}$ at fixed $t>0$. It is absolutely continuous with density \[ \begin{aligned} q_{\alpha,\kappa}(t,x) ={}&\frac{e^{-\lambda |x|/c}}{2c}\, f_{\alpha,\kappa}\!\left(t,\frac{|x|}{c}\right) \\ &+\frac{\lambda}{2c}\int_{|x|/c}^{\infty} e^{-\lambda s} \left[ I_0\!\left(\lambda\sqrt{s^2-\frac{x^2}{c^2}}\right) +\frac{s}{\sqrt{s^2-\frac{x^2}{c^2}}} I_1\!\left(\lambda\sqrt{s^2-\frac{x^2}{c^2}}\right) \right] f_{\alpha,\kappa}(t,s)\,ds, \end{aligned} \tag{3.8} \] where for $x\neq0$ the first term has the usual meaning, for $x=0$ it is $0$ (since $f_{\alpha,\kappa}(t,0+)=0$), and the bracket at $s=|x|/c$ is interpreted by its finite limit $1+\lambda s/2$. For every $t>0$, \[ q_{\alpha,\kappa}(t,x …

**16. RM-IV-T3.1 — Theorem 3.1 (exact characteristic function after direct stable subordination)** (Part IV, m5, tier A)

> Let $Y(t)=X_{S(t)}$ with independent stable subordinator (1.2). For every real $k$ and $t\ge0$, \[ \begin{aligned} \phi_{\alpha,\kappa,t}(k) :={}&\mathbb E[e^{ikY(t)}] \\ ={}&\frac{-r_-(k)}{r_+(k)-r_-(k)} \exp\!\bigl(-\kappa t[-r_+(k)]^\alpha\bigr) +\frac{r_+(k)}{r_+(k)-r_-(k)} \exp\!\bigl(-\kappa t[-r_-(k)]^\alpha\bigr), \end{aligned} \tag{3.1} \] with $r_\pm$ as in (2.3), principal powers as in Section 1.2, and continuous extension at $c|k|=\lambda$. In particular $\phi_{\alpha,\kappa,t}(k)$ is real for real $k$, even in $k$, and equals $1$ at $k=0$.

**17. RM-V-T3.2 — Theorem 3.2 (positive-definite work form)** (Part V, m2, tier A)

> Fix $0<\alpha<1$, $T>0$ and $v\in L^2(0,T)$. Extend $v$ by zero to $\mathbb R$ and write $x(t)=x_0+\int_0^t v(s)ds$. Then $$\mathcal W_T[v]:=\int_0^T v(t)\,{}^{C}D_{0+}^{\alpha}x(t)\,dt =\frac{1}{2\Gamma(1-\alpha)}\int_{\mathbb R}\int_{\mathbb R}\frac{\tilde v(s)\tilde v(t)}{|s-t|^\alpha}\,ds\,dt\ge0, \tag{3.3}$$ where $\tilde v=v\,\mathbf1_{(0,T)}$. Equality holds if and only if $v=0$ a.e.

**18. RM-V-T3.4 — Theorem 3.4 (Caputo turning-point rebound)** (Part V, m2, tier A)

> Fix $0<\alpha<1$, $m,\omega,c,A>0$. Let $x_\lambda$ be the solution of $(\mathrm M_C)$ with $$x_\lambda(0)=A,\qquad \dot x_\lambda(0)=0.$$ There exists $\lambda_0=\lambda_0(\alpha,m,\omega,c,A)>0$ such that for every $0<\lambda<\lambda_0$: 1. there is a first time $t_*(\lambda)>0$ with $\dot x_\lambda(t_*(\lambda))=0$, and $\dot x_\lambda(t)<0$ for $0<t<t_*(\lambda)$; 2. $\ddot x_\lambda(t_*(\lambda))>0$ (the turning point is a strict minimum of $x_\lambda$); 3. there exists $\delta_\lambda>0$ such that $$\frac{dH_\lambda}{dt}(t)=-\lambda\,\dot x_\lambda(t)\,{}^{C}D_{0+}^{\alpha}x_\lambda(t)>0 \qquad\text{for all }t\in(t_*(\lambda),t_*(\lambda)+\delta_\lambda). \tag{3.7}$$ In particular $H_\lambda$ is **not** monotone decreasing, even thoug …

**19. RM-V-T2.2 — Theorem 2.2 (Jacobi elliptic solution)** (Part V, m2, tier A)

> Let $$k^2=\frac{\varepsilon}{2+\varepsilon},\qquad \operatorname{cd}(z,k)=\frac{\operatorname{cn}(z,k)}{\operatorname{dn}(z,k)}.$$ For every $\varepsilon>0$ the unique solution of (2.4) is $$u(s)=\operatorname{cd}\!\big(\sqrt{1+\tfrac{\varepsilon}{2}}\,s,k\big) =\operatorname{sn}\!\big(\sqrt{1+\tfrac{\varepsilon}{2}}\,s+K(k),k\big), \tag{2.5}$$ where $K(k)=\int_0^{\pi/2}(1-k^2\sin^2\theta)^{-1/2}d\theta$. In the original variables, $$x(\tau)=A\,\operatorname{cd}\!\big(\omega\sqrt{1+\tfrac{\varepsilon}{2}}\,\tau,k\big). \tag{2.6}$$ The proper-time period is $$T_\tau(\varepsilon)=\frac{4K(k)}{\omega\sqrt{1+\varepsilon/2}}. \tag{2.7}$$

**20. RM-V-T4.1 — Theorem 4.1 (stability and exact algebraic tails)** (Part V, m2, tier A)

> Let $x$ be the solution of $(\mathrm L)$ with $x(0)=x_0$, $\dot x(0)=v_0$. (a) It is given for $\Re s>0$ by $$\widehat x(s)=\frac{(s+a s^{\alpha-1})x_0+v_0}{s^2+a s^\alpha+\omega^2}. \tag{4.2}$$ (b) The function $D(s)=s^2+a s^\alpha+\omega^2$ has no zeros in the closed right half-plane $\Re s\ge0$ on the principal branch $|\arg s|<\pi$. (c) $x\in C^2[0,\infty)$ and $\lim_{t\to\infty}x(t)=0$. (d) As $t\to\infty$, $$x(t)=\frac{a x_0}{\omega^2}\frac{t^{-\alpha}}{\Gamma(1-\alpha)}+O\!\big(t^{-2\alpha}\big) \qquad(x_0\ne0), \tag{4.3}$$ and if $x_0=0$, $$x(t)=-\frac{a v_0}{\omega^4}\frac{t^{-\alpha-1}}{\Gamma(-\alpha)}+O\!\big(t^{-2\alpha-1}\big) \qquad(v_0\ne0). \tag{4.4}$$ In particular the decay is algebraic, never exponential (unless $x_0=v_0 …

**21. RM-VIII-T2.3 — Theorem 2.3 (preferred-direction rigidity; no Lorentz-covariant coordinate-time fractional derivative)** (Part VIII, m4, tier A)

> Let $\alpha\in(0,1)$ and let $n,m$ be future unit timelike vectors. 1. $D_n^\alpha$ is a Fourier multiplier on $\mathcal S(\mathbb R^{1,d})$ with symbol $\sigma_n(k)=(-i\,n\!\cdot\!k)^\alpha$ (principal branch). It is real and translation invariant. 2. For every $\Lambda\in SO^+(1,d)$, $$U_\Lambda D_n^\alpha U_\Lambda^{-1}=D_{\Lambda n}^\alpha . \tag{2.2}$$ 3. $D_n^\alpha=D_m^\alpha$ if and only if $n=m$. 4. $\{\Lambda\in SO^+(1,d):\ U_\Lambda D_n^\alpha U_\Lambda^{-1}=D_n^\alpha\}=\{\Lambda:\Lambda n=n\}\cong SO(d)$. This is a proper subgroup of $SO^+(1,d)$ for $d\ge1$. 5. **No-go.** Let $T$ be a translation-invariant Fourier multiplier with continuous symbol of polynomial growth. If $T$ is Lorentz covariant, then $T\ne D_n^\alpha$ for eve …

**22. RM-I-T6.1 — Theorem 6.1** (Part I, m6, tier A)

> Let \(\beta>0\) and consider the causal fractional derivative kernel \(D_{\Box,\mathrm{ret}}^\beta\) with distribution kernel \(R_{-2\beta}^{(n)}\). Then: \[ \operatorname{supp}R_{-2\beta}^{(n)}=\{0\} \quad\Longleftrightarrow\quad \beta\in\mathbb N. \tag{6.1} \] For every noninteger \(\beta>0\), there exists \(\varphi\in C_c^\infty(\mathbb R^{1,d})\), \(\varphi\ge0\), supported strictly inside the future cone, such that \[ \langle R_{-2\beta}^{(n)},\varphi\rangle\ne0. \tag{6.2} \] Hence a fractional positive power of \(\Box\) is nonlocal even inside the future cone; it is not a finite-order differential operator.

**23. RM-I-T5.3 — Theorem 5.3 (support classification)** (Part I, m6, tier A)

> 1. In \(1+1\), for every \(\alpha>0\), \[ \operatorname{supp} K_\alpha^{(2)}=\overline V_+ . \tag{5.3} \] Hence the sharp Huygens principle fails even for the ordinary wave operator (\(\alpha=1\)) in \(1+1\): the kernel equals \(1/2\) on the entire interior \(t>|x|\). 2. In \(3+1\), for \(\alpha=1\), \[ \operatorname{supp}K_1^{(4)} =\{t=|\mathbf x|\}\cup\{0\}\subset\partial V_+, \tag{5.4} \] so the sharp Huygens principle holds. For every \(\alpha>0\) with \(\alpha\ne1\), \[ \operatorname{supp}K_\alpha^{(4)}=\overline V_+, \tag{5.5} \] so Huygens principle fails.

**24. RM-III-P4.1 — Proposition 4.1 (Order threshold for the fractional velocity)** (Part III, m3, tier A)

> Let $0<\alpha<1$ and let $x\in C^1([a,b])$ be a unit-speed future timelike worldline (in $c=1$ units), so $u^0>|\mathbf u|$ everywhere. Then $$ q^\mu(\tau)={}^C D_{a+}^{\alpha}x^\mu(\tau) =I_{a+}^{1-\alpha}u^\mu(\tau) \tag{4.1} $$ is future timelike for every $\tau\in(a,b]$: $$ q^0(\tau)>|\mathbf q(\tau)|,\qquad q^2(\tau)>0. \tag{4.2} $$ Consequently the normalized object $$ p^\mu=m\,q^\mu/\sqrt{\eta_{\rho\sigma}q^\rho q^\sigma} \tag{4.3} $$ is a future timelike four-vector satisfying $p^2=m^2$ identically. For $1<\alpha<2$, this positivity fails in general.  On the constant proper-acceleration worldline $$ x^0(\tau)=\frac1k\sinh(k\tau),\qquad x^1(\tau)=\frac1k(\cosh(k\tau)-1),\qquad k>0, \tag{4.4} $$ one has $u^2=1$ but $$ {}^C D_{0+}^{\al …

**25. RM-III-P4.2 — Proposition 4.2 (No linear Caputo momentum can give a constant mass shell)** (Part III, m3, tier A)

> Consider a Lorentz-covariant free constitutive relation of the form $$ P^\mu(\tau)=M\,{}^C D_{\tau_0+}^{\alpha}x^\mu(\tau)+P_0^\mu , \tag{4.7} $$ with constant four-vector $P_0^\mu$ and constant $M$. 1. If $0<\alpha<1$, there is no choice of constants $M\neq0$, $P_0^\mu$ for which $P^2=m^2>0$ on an inertial unit-speed line for all $\tau>\tau_0$. 2. If $1<\alpha<2$ (or any integer order $>1$), (4.7) gives $P^\mu=P_0^\mu$ independent of the inertial velocity $u$, so it cannot represent the relativistic momentum $m u^\mu$. 3. The only nontrivial order is $\alpha=1$: then on an inertial line $P^\mu=M u^\mu+P_0^\mu$, and choosing $M=m$, $P_0=0$ gives $P^2=m^2$.

**26. RM-III-P6.1 — Proposition 6.1 (Mass shell and constrained inertial extrema)** (Part III, m3, tier A)

> Let $0<\alpha<1$ and let $x\in C^1([a,b])$ be future timelike with $u^2=1$.  Put $$ \rho=\sqrt{\eta_{\mu\nu}q^\mu q^\nu}=\sqrt{q^2}>0,\qquad p^\mu=A\,\frac{q^\mu}{\rho}. \tag{6.2} $$ 1. $p^2=A^2$ identically and $p^0>0$.  Thus the square-root action assigns a fixed positive canonical mass on every admissible curve, not only on shell. 2. **Unconstrained variations.**  On any interval with compactly supported variations, the Euler--Lagrange equation is $$ D_{b-}^{\alpha}p_\mu=0. \tag{6.3} $$ Because every solution of (6.3) has the form $p_\mu=C_\mu(b-\tau)^{\alpha-1}/\Gamma(\alpha)$ by Lemma 2.1, its norm is $|C|(b-\tau)^{\alpha-1}/\Gamma(\alpha)$, which cannot equal the constant $A>0$ for all $\tau\in(a,b)$ when $0<\alpha<1$. Therefore there …

**27. RM-III-P1.4 — Proposition 1.4 (Only the ordinary power preserves local reparametrization invariance)** (Part III, m3, tier A)

> For a future timelike worldline and constants $A\neq0$, $\gamma\in\mathbb R$, consider the local "power-law Nambu--Goto" action $$ S_\gamma[x;\lambda]=-A\int_{\lambda_1}^{\lambda_2} \bigl(\eta_{\mu\nu}\dot x^\mu(\lambda) \dot x^\nu(\lambda)\bigr)^{\gamma/2}\,d\lambda . \tag{1.5} $$ It is invariant under every increasing smooth reparametrization $\lambda=\psi(\sigma)$ if and only if $\gamma=1$.

**28. RM-VI-P4.4 — Proposition 4.4 (No local re-initialization of Caputo relaxation for $\alpha<1$)** (Part VI, m7, tier A)

> Let $0<\alpha<1$, and let $h$ be a nontrivial solution of ${}^CD_s^\alpha h=-\tau_c^{-\alpha}h$ on $[0,\infty)$ (or a classical solution on an interval) with base point $s=0$. Suppose that at some $s_0>0$, $h(s_0)\ne0$ and $h$ is $C^1$ in a neighbourhood of $s_0$ (for example, a mild solution with smooth initial data, since $\phi_\alpha$ is $C^\infty$ on $(0,\infty)$). Then the function $g(\delta):=h(s_0+\delta)$ does **not** satisfy the Caputo equation ${}^CD_\delta^\alpha g=-\tau_c^{-\alpha}g$ with base point $\delta=0$.

**29. RM-VII-T3.1 — Theorem 3.1 (stability for $0<\alpha\le1$)** (Part VII, m1, tier A)

> Let $0<\alpha\le1$, $\eta,\tau,w>0$ and $k\in\mathbb R\setminus\{0\}$.  Every root $s$ of (S$_\alpha$) in the principal cut plane satisfies $\operatorname{Re}s<0$.

**30. RM-VII-T4.1 — Theorem 4.1 (stability for $0<\alpha\le1$)** (Part VII, m1, tier A)

> Let $0<\alpha\le1$, $c_s,\eta_L,w,\tau>0$, $k\in\mathbb R\setminus\{0\}$.  Every root of (L$_\alpha$) in the cut plane satisfies $\operatorname{Re}s<0$.

**31. RM-VIII-T4.2 — Theorem 4.2** (Part VIII, m4, tier A)

> Let $\gamma\in(1,2)$, $c>0$, and let $\Lambda$ be a boost of rapidity $\theta\ne0$ in the $x^1$ direction. Then: 1. The dispersion set $\mathcal D_\gamma$ of (4.3) is not invariant under $\Lambda$: there are $K\in\mathcal D_\gamma$ with $\Lambda K\notin\mathcal D_\gamma$. 2. The operator $L_\gamma:=D_t^\gamma-c^2\Delta$ is not Lorentz invariant: $U_\Lambda L_\gamma U_\Lambda^{-1}\ne L_\gamma$.

**32. RM-V-P1.1 — Proposition 1.1** (Part V, m2, tier A)

> Let $V:\mathbb R\to\mathbb R$ be $C^1$ and consider the action $$S[x]=-\int\Big(mc^2\sqrt{1-\dot x^2/c^2}+V(x)\Big)\,dt$$ in an inertial frame $(ct,x)$. Under a Lorentz boost of velocity $v_0\ne0$ to coordinates $(ct',x')$, with $x=\gamma_0(x'+v_0t')$, $t=\gamma_0(t'+v_0x'/c^2)$ and $\gamma_0=(1-v_0^2/c^2)^{-1/2}$, one has $$S[x]=-\int\Big(mc^2\sqrt{1-\dot x'^2/c^2} +V\!\big(\gamma_0(x'+v_0t')\big)\,\gamma_0\big(1+v_0\dot x'/c^2\big)\Big)\,dt'. \tag{1.3}$$ Consequently no nonconstant static potential is boost invariant. In particular, a centre at $x=0$ in the original frame moves with velocity $-v_0$ in the boosted frame, and the only nonconstant term in (1.3) is explicitly time dependent.

**33. RM-VIII-T5.2 — Theorem 5.2 (warped-kernel identity)** (Part VIII, m4, tier B)

> Let $\tau:[0,T]\to[0,\infty)$ be $C^1$ with $\tau(0)=0$, $\tau'(t)>0$ (proper time along an accelerated worldline as a function of laboratory time), let $\alpha\in(0,1)$ and $Y\in C^1$. Put $y(t):=Y(\tau(t))$. Then for $t\in(0,T]$, $$\big({}^CD_{0+,\tau}^\alpha Y\big)(\tau(t)) =\frac{1}{\Gamma(1-\alpha)}\int_0^t\big(\tau(t)-\tau(s)\big)^{-\alpha}y'(s)\,ds . \tag{5.5}$$

**34. RM-VIII-T6.1 — Theorem 6.1 (identifiability map)** (Part VIII, m4, tier B)

> 1. **(Free motion is blind to $\alpha$.)** For every $\alpha\in(0,1]$ and $T>0$, the unique solution of the Caputo problem $${}^CD_{0+}^\alpha p=0\ \ \text{on }(0,T],\qquad p(0)=p_0,$$ is $p\equiv p_0$. Likewise $D_n^\alpha(\text{constant})=0$ for every $n$ and $\alpha$. Hence data consisting only of inertial (constant-momentum) motion contain no information about $\alpha$. 2. **(One inertial clock cannot distinguish proper-time from coordinate-time laws.)** For fixed $\gamma_L$, the proper-time law ${}^CD_\tau^\alpha y=-\kappa y$ and the coordinate-time law ${}^CD_t^\alpha y=-\kappa\gamma_L^{-\alpha}y$ have the same solution $y(t)=y_0E_\alpha(-\kappa\gamma_L^{-\alpha}t^\alpha)$. Thus a single clock at one speed cannot tell whether the frac …

**35. RM-VII-P2.2 — Proposition 2.2 (high-frequency passivity dichotomy)** (Part VII, m1, tier B)

> Let $\omega>0$.  Then $$ \operatorname{Re}\widehat G_\alpha(i\omega) =\frac{\eta\left(1+\tau^\alpha\omega^\alpha\cos(\pi\alpha/2)\right)} {\left|1+\tau^\alpha\omega^\alpha e^{i\pi\alpha/2}\right|^2}. \tag{2.3} $$ Hence: (i) If $0<\alpha\le1$, then $\operatorname{Re}\widehat G_\alpha(i\omega)>0$ for every $\omega>0$.  Also $\widehat G_\alpha$ is positive real in the closed right half-plane: for $\operatorname{Re}s\ge0$, $\operatorname{Re}(1+\tau^\alpha s^\alpha)>0$ and $\operatorname{Re}\widehat G_\alpha(s)>0$. (ii) If $1<\alpha<2$, then $\cos(\pi\alpha/2)<0$ and $$ \operatorname{Re}\widehat G_\alpha(i\omega)<0 \quad\text{for all}\quad \omega>\omega_c:=\left(\frac{-1}{\tau^\alpha\cos(\pi\alpha/2)}\right)^{1/\alpha}. \tag{2.4} $$ (iii) For $\ …

**36. RM-I-C2.2 — Corollary 2.2 (symmetric absolute fractional powers are not retarded causal)** (Part I, m6, tier B)

> Let \(\alpha>0\). The convolution operator with Fourier multiplier \(|k^2|^\alpha\) is real, even and Lorentz invariant, but it is retarded causal if and only if it is local, which occurs only when \(\alpha\in 2\mathbb N\). Indeed for \(\alpha=2j\) one has \(|k^2|^{2j}=(k^2)^{2j}\), the symbol of \((-\Box)^{2j}\). For every other \(\alpha\) it is not retarded causal. Similarly, for \(m>0\), \(|k^2-m^2|^\alpha\) cannot be retarded causal unless \(\alpha\in 2\mathbb N\).

**37. RM-I-P2.5 — Proposition 2.5** (Part I, m6, tier B)

> Assume a positive-energy dispersion relation is given by a single-valued function \(E:\mathbb R^d\to[0,\infty)\) and that its mass shell \[ \Sigma_E=\{(E(\mathbf p),\mathbf p):\mathbf p\in\mathbb R^d\} \] is invariant under proper orthochronous Lorentz transformations. Then there exists \(m^2\ge0\) such that \[ E(\mathbf p)=\sqrt{|\mathbf p|^2+m^2}\qquad\text{for all }\mathbf p\in\mathbb R^d. \] In particular, no fractional homogeneous dispersion \(E(\mathbf p)=|\mathbf p|^\alpha\) with \(\alpha\ne1\) and no nonquadratic relativistic dispersion is possible.

**38. RM-II-P1.1 — Proposition 1.1 (tangential/orthogonal decomposition)** (Part II, m8, tier B)

> Let \(u\in C^1\), \(u\cdot u=1\), \(m\in C^1\), \(m>0\), and \(p=m u\). Put \(f=\dot p\). Then \[ u\cdot \dot u=0,\qquad u\cdot f=\dot m,\qquad f=\dot m\,u+m\dot u, \tag{1.1} \] and the part of \(f\) orthogonal to \(u\) is \(f_\perp=f-(u\cdot f)u=m\dot u\), with \(f_\perp\cdot u=0\) and \(f_\perp^2=-m^2|\dot u_{\rm E}|^2\le0\).

**39. RM-II-C1.2 — Corollary 1.2 (mass shell versus "friction" inequalities)** (Part II, m8, tier B)

> 1. If the rest mass is constant, every admissible four-force obeys \[ u\cdot f=0. \tag{1.2} \] In particular, strict \(u\cdot f\le0\) with \(u\cdot f<0\) somewhere is impossible at fixed mass. In the instantaneous rest frame \(f=(0,\mathbf F)\) and no instantaneous power is done: \(u\cdot f=0\). Deceleration is the change of the direction of \(u\) on the hyperboloid, not a component of \(f\) antiparallel to \(u\). 2. If \(u\cdot f\le0\) generally, then \(\dot m\le0\): the scalar component of the four-force removes rest energy. It does not automatically slow the particle. 3. For a fixed (or parallel-transported) medium four-velocity \(U\), the particle's medium-frame energy rate is \[ \frac{dE}{d\tau}=\frac{d}{d\tau}(p\cdot U)=f\cdot U, \qqu …

**40. RM-III-P1.1 — Proposition 1.1 (Proper-time Caputo operators are Poincaré covariant)** (Part III, m3, tier B)

> Fix an interval $I$ and a base event at proper time $\tau_0\in I$.  Let $x\in C^1(I)$.  For every proper Poincaré transformation (0.6), proper time is unchanged and, for every order $\alpha>0$ for which the Caputo derivative is defined at the stated regularity, $$ {}^C D_{\tau_0+}^{\alpha}x'^\mu =\Lambda^\mu{}_\nu\,{}^C D_{\tau_0+}^{\alpha}x^\nu . \tag{1.1} $$ Consequently every scalar action built from proper-time Caputo derivatives with contractions by $\eta$ and integration $d\tau$ over a proper-time interval is Poincaré invariant.

**41. RM-III-P3.1 — Proposition 3.1 (Ostrogradsky instability)** (Part III, m3, tier B)

> For every $A\neq0$ and every $B$, the Hamiltonian of (3.1) is unbounded below on the Ostrogradsky phase space.  Consequently adding a local second-proper-time derivative with nonzero kinetic coefficient cannot produce a stable fractional-limit model; the sign of $A$ does not help.

**42. RM-IV-T2.1 — Theorem 2.1 (telegraph kernel)** (Part IV, m5, tier B)

> For $s>0$ the position law of (1.1) is \[ \begin{aligned} p_\lambda(s,x) ={}&\frac{e^{-\lambda s}}{2}\bigl[\delta(x-cs)+\delta(x+cs)\bigr] \\ &+\frac{\lambda e^{-\lambda s}}{2c}\, \mathbf 1_{\{|x|<cs\}} \left[ I_0\!\left(\lambda\sqrt{s^2-\frac{x^2}{c^2}}\right) +\frac{s}{\sqrt{s^2-\frac{x^2}{c^2}}} I_1\!\left(\lambda\sqrt{s^2-\frac{x^2}{c^2}}\right) \right], \end{aligned} \tag{2.1} \] where $I_0,I_1$ are modified Bessel functions. At $|x|=cs$ the bracket is interpreted by its finite limit $1+\lambda s/2$. The measure $p_\lambda(s,x)\,dx$ is a probability measure with support $[-cs,cs]$. Its characteristic function is \[ \hat p_\lambda(s,k):=\int_{\mathbb R}e^{-ikx}p_\lambda(s,x)\,dx =A(k)e^{r_+(k)s}+B(k)e^{r_-(k)s}, \tag{2.2} \] where \[ r_ …

**43. RM-IV-T5.2 — Theorem 5.2 (exact power-law tail)** (Part IV, m5, tier B)

> For fixed $t>0$ and $0<\alpha<1$, \[ \Pr\bigl(|Y(t)|>R\bigr) \sim K_{\alpha,\kappa,t}\,R^{-2\alpha} \qquad(R\to\infty), \tag{5.6} \] where \[ K_{\alpha,\kappa,t} = \frac{2A_0\,\Gamma(2\alpha)\sin(\pi\alpha)}{\pi} = \frac{2\kappa t}{\pi} \left(\frac{c^2}{2\lambda}\right)^\alpha \Gamma(2\alpha)\sin(\pi\alpha). \tag{5.7} \] Thus the distribution is regularly varying with tail index $2\alpha\in(0,2)$. For $\alpha=1/2$ (and $c=\lambda=\kappa=1$, $t=1.2$), (5.6) predicts a density tail coefficient \[ C_{\mathrm{tail}} =A_0\frac{\Gamma(1+2\alpha)\sin(\pi\alpha)}{\pi} =\frac{t}{\sqrt{2}\,\pi}, \tag{5.8} \] which is confirmed by direct quadrature in `verification_output.txt`.

**44. RM-IV-P4.3 — Proposition 4.3 (the inverse stable clock also destroys compact support)** (Part IV, m5, tier B)

> Let $E(t)=\inf\{u:S(u)>t\}$ and $Z(t)=X_{E(t)}$. Then for every $t>0$ and every $R>0$, \[ \Pr\bigl(|Z(t)|>R\bigr)>0. \tag{4.4} \] In particular $\operatorname{supp} Z(t)=\mathbb R$ for every $t>0$, even though typical inverse-clock values are much smaller than $t$.

**45. RM-IV-C4.2 — Corollary 4.2 (no Lorentz-covariant classical worldline interpretation)** (Part IV, m5, tier B)

> Suppose one attempts to interpret $t\mapsto Y(t)$ as the laboratory-time position of a classical relativistic particle starting at $(0,0)$. By symmetry it suffices to take $x>ct>0$, where there is positive probability density at $(t,x)$. Choose a boost velocity $v=\beta c$ in the positive $x$-direction with \[ \frac{ct}{|x|}<\beta<1. \] Under the Lorentz transformation \[ ct'=\gamma(ct-\beta x),\qquad x'=\gamma(x-\beta ct), \qquad \gamma=(1-\beta^2)^{-1/2}, \tag{4.3} \] the event $(t,x)$ has $ct'<0$ while the initial event $(0,0)$ remains at $(0,0)$. Thus the arrival event is in the past of the departure event in the boosted frame. Equivalently, any future timelike worldline $x(\tau)$ obeys $|x(t)|\le ct$ at laboratory time $t$, contrary to …

**46. RM-IV-P3.2 — Proposition 3.2 (small-$k$ cusp)** (Part IV, m5, tier B)

> For fixed $t>0$, \[ 1-\phi_{\alpha,\kappa,t}(k) =A_0\,|k|^{2\alpha}+o(|k|^{2\alpha}) \qquad(k\to0), \tag{3.3} \] where \[ A_0=\kappa t\left(\frac{c^2}{2\lambda}\right)^\alpha>0. \tag{3.4} \] The quantity $A_0$ has dimensions $\mathrm{L}^{2\alpha}$, so (3.3) is dimensionally consistent.

**47. RM-V-T3.6 — Theorem 3.6 (RL initial-data defect)** (Part V, m2, tier B)

> Fix $0<\alpha<1$, $m,\omega,c>0$, $\lambda>0$ and initial data $$x(0)=x_0>0,\qquad \dot x(0)=0.$$ Then the solution of $(\mathrm M_{RL})$ exists on some interval $[0,T]$ and satisfies, as $t\downarrow0$, $$\dot x(t)=-\frac{\lambda x_0}{m\Gamma(2-\alpha)}\,t^{1-\alpha}\big(1+o(1)\big), \tag{3.9}$$ $${}^{RL}D_{0+}^{\alpha}x(t)=\frac{x_0}{\Gamma(1-\alpha)}t^{-\alpha}\big(1+o(1)\big)>0. \tag{3.10}$$ Consequently $$\frac{dH}{dt}(t)=-\lambda\dot x(t)\,{}^{RL}D_{0+}^{\alpha}x(t) =\frac{\lambda^2x_0^2}{m\,\Gamma(1-\alpha)\Gamma(2-\alpha)}\,t^{1-2\alpha}\big(1+o(1)\big)>0, \tag{3.11}$$ for all sufficiently small $t>0$, and $H(t)>H(0)$ on a nonempty interval $(0,\delta)$.

**48. RM-V-T2.3 — Theorem 2.3 (period formulas)** (Part V, m2, tier B)

> Let $\varepsilon>0$, $k=\sqrt{\varepsilon/(2+\varepsilon)}$, and let $K(k),E(k)$ be the complete elliptic integrals of the first and second kind. The laboratory period $T(\varepsilon)$ of the undamped relativistic oscillator of energy $H=mc^2(1+\varepsilon)$ is $$\boxed{\;T(\varepsilon)=\frac{2\sqrt2}{\omega}\sqrt{\varepsilon}\int_0^1\frac{g(1+\varepsilon v)}{\sqrt{1-v}}\,dv,\qquad g(z)=\frac{z}{\sqrt{z^2-1}},\;} \tag{2.9}$$ and equivalently $$T(\varepsilon)=\frac{4K(k)}{\omega\sqrt{1+\varepsilon/2}} \left[1+\varepsilon-\varepsilon\,\frac{K(k)-E(k)}{k^2K(k)}\right] =\frac{4\sqrt{2\varepsilon}}{\omega}\left(\frac{E(k)}{k}-\frac{kK(k)}{\varepsilon}\right). \tag{2.10}$$

**49. RM-V-P2.4 — Proposition 2.4 (strict frequency redshift and limits)** (Part V, m2, tier B)

> The period $T(\varepsilon)$ is strictly increasing in $\varepsilon>0$, hence the frequency $\Omega(\varepsilon)=2\pi/T(\varepsilon)$ strictly decreases from $\omega$ to $0$ as the energy grows. Moreover $$\lim_{\varepsilon\downarrow0}T(\varepsilon)=\frac{2\pi}{\omega},\qquad T(\varepsilon)\sim\frac{4\sqrt{2\varepsilon}}{\omega}=\frac{4A}{c}\quad(\varepsilon\to\infty). \tag{2.12}$$

**50. RM-V-P3.1 — Proposition 3.1 (exact energy balance)** (Part V, m2, tier B)

> Let $p=m\dot x/\sqrt{1-\dot x^2/c^2}$ and $H=\sqrt{m^2c^4+p^2c^2}+\frac12m\omega^2x^2$. (i) For every solution of $(\mathrm M_C)$ one has for all $t$ in its interval of existence $$\frac{dH}{dt}=-\lambda\,\dot x(t)\,{}^{C}D_{0+}^{\alpha}x(t),\qquad H(t)-H(0)=-\lambda\int_0^t\dot x(s)\,{}^{C}D_{0+}^{\alpha}x(s)\,ds. \tag{3.1}$$ (ii) For every solution of $(\mathrm M_{RL})$ one has for $t>0$ $$\frac{dH}{dt}=-\lambda\,\dot x(t)\,{}^{RL}D_{0+}^{\alpha}x(t), \tag{3.2}$$ and the same integrated identity holds on compact intervals of $t>0$. (iii) For $(\mathrm M_{loc})$ one has $dH/dt=-\mu\dot x^2\le0$, and if $\mu>0$ then $H(t)=H(0)-\mu\int_0^t\dot x(s)^2ds$ is strictly decreasing on every nontrivial trajectory.

**51. RM-V-C3.3 — Corollary 3.3 (Caputo energy bound and global existence)** (Part V, m2, tier B)

> For every solution of $(\mathrm M_C)$ and every $T$ in its interval of existence, $$H(T)=H(0)-\lambda\,\mathcal W_T[\dot x]\le H(0), \tag{3.5}$$ with strict inequality unless $\dot x=0$ a.e. on $(0,T)$. Moreover the solution exists for all $t\ge0$: from (3.5), $$|x(t)|\le\sqrt{\frac{2H(0)}{m\omega^2}},\qquad p(t)^2c^2\le H(0)^2-m^2c^4,\qquad |\dot x(t)|\le c\sqrt{1-\frac{m^2c^4}{H(0)^2}}<c, \tag{3.6}$$ so the trajectory remains in a compact subset of the domain $|\dot x|<c$ on which the Volterra equation is locally well posed (Lemma A.1); the standard continuation argument gives a global solution.

**52. RM-V-P5.1 — Proposition 5.1 (rigorous nonrelativistic limit)** (Part V, m2, tier B)

> Fix $T>0$, $0<\alpha<1$, $m,\omega,a,c>0$ and initial data $(X_0,V_0)$. Let $X$ be the solution of the linear fractional oscillator $(\mathrm L)$ with $X(0)=X_0$, $\dot X(0)=V_0$. Then there exists $\sigma_0>0$ such that for all $0<\sigma<\sigma_0$, the solution $X_\sigma$ of (5.1) exists on $[0,T]$ and $$\max_{t\in[0,T]}\big(|X_\sigma(t)-X(t)|+|\dot X_\sigma(t)-\dot X(t)|\big)\le C_T\,\sigma^2, \tag{5.3}$$ where $C_T$ depends only on $(T,\alpha,\omega,a,c,X_0,V_0)$ and is independent of $\sigma$. Thus the relativistic Caputo oscillator converges to the nonrelativistic fractional oscillator at rate $O(\sigma^2)$.

**53. RM-VI-T3.1 — Theorem 3.1 (Mild solution, uniqueness and positivity)** (Part VI, m7, tier B)

> Let $0<\alpha\le 1$, $\tau_c>0$. For a.e. $p\in\mathcal H_m^+$, assume that $f_0(\cdot,p)$ is measurable and bounded on compact subsets of $\Sigma_{n,a}$ (and $f_{\rm eq}(p)$ is finite). Then: (i) There is a unique mild solution of (PT-C) with initial data $f_0$, namely, for $x$ on the future side of $\Sigma$, $$ \boxed{ f_{\alpha}(x,p) =f_{\rm eq}(p) +\phi_\alpha\!\left(\frac{s_{n,a}(x,p)}{\tau_c}\right) \left[ f_0\!\left(x-\frac{p(n\cdot x-a)}{n\cdot p},p\right) -f_{\rm eq}(p) \right]. } \tag{3.2} $$ Equivalently, writing $s=s_{n,a}(x,p)$ and $x_0=x_0(x,p)$, $$ f_\alpha(x,p) =\big(1-\phi_\alpha(s/\tau_c)\big)f_{\rm eq}(p) +\phi_\alpha(s/\tau_c)f_0(x_0,p). \tag{3.3} $$ (ii) If $f_0\ge0$ and $f_{\rm eq}\ge0$ (a.e.), then $$ f_\alpha(x,p)\ge …

**54. RM-VI-T4.1 — Theorem 4.1 (Poincaré covariance of the family of initial-value problems)** (Part VI, m7, tier B)

> Let $0<\alpha\le1$. A distribution $f$ solves (PT-C) on the future of $\Sigma_{n,a}$ if and only if $f'$ defined by (4.3) solves (PT-C) on the future of $\Sigma_{n',a'}$ with the corresponding transformed initial data.

**55. RM-VI-P6.1 — Proposition 6.1 (Positivity of energy and causal currents)** (Part VI, m7, tier B)

> Assume $f(x,\cdot)\ge0$ and the moments in (1.1) exist. Then: (i) $N^\mu(x)$ is future causal: for every future causal vector $V$, $$ V_\mu N^\mu(x)=\int (p\cdot V)f(x,p)\,d\mu_m(p)\ge0. \tag{6.1} $$ If $f\not\equiv0$ and $V$ is future timelike, the inequality is strict. (ii) The weak energy condition holds: $$ V_\mu V_\nu T^{\mu\nu}(x) =\int (p\cdot V)^2 f(x,p)\,d\mu_m(p)\ge0 \tag{6.2} $$ for every future causal $V$, and $T^{00}(x)\ge0$.

**56. RM-VI-C7.4 — Corollary 7.4 (Mellin injectivity: no nonzero radial compact perturbation conserves the current)** (Part VI, m7, tier B)

> Consider the laboratory frame $n=(1,\mathbf0)$, $a=0$ and a spatially homogeneous, rotationally invariant perturbation $h_0(p)=h(p^0)$ supported in a compact interval $p^0\in[m,P]$ (and all spatial momenta on the sphere). Let $0<\alpha\le1$, and suppose the moment integrability needed for (7.1) holds (positivity of $f$ is not needed for the divergence identity). If the corresponding solution (3.2) satisfies $\partial_\mu N^\mu(t)=0$ for all $t>0$, then $h=0$ a.e.

**57. RM-VI-C7.2 — Corollary 7.2 (Strict nonconservation for positive perturbations)** (Part VI, m7, tier B)

> Let $h_0(x_0,p)\ge0$ a.e. on $\Sigma_{n,a}\times\mathcal H_m^+$. Fix an event $x$ with $s_{n,a}(x,p)>0$ for all $p$, and suppose that the function $p\mapsto h_0(x_0(x,p),p)$ is strictly positive on a set of positive $d\mu_m$-measure. Then, for every $0<\alpha\le1$, $$ \partial_\mu N^\mu(x)<0,\qquad \partial_\mu T^{\mu 0}(x)<0 \tag{7.7} $$ at that event. Thus no nonzero nonnegative perturbation can satisfy the source-free local conservation laws $\partial_\mu N^\mu=0$ or $\partial_\mu T^{\mu 0}=0$ in this model.

**58. RM-VI-C7.3 — Corollary 7.3 (Explicit finite excess and total decay)** (Part VI, m7, tier B)

> Let $f_{\rm eq}=f_J>0$ be a positive equilibrium profile (e.g. a Jüttner distribution), let $R>0$, and in the laboratory frame $n=(1,\mathbf0)$, $a=0$ take initial data $$ f_0(0,\mathbf x,p)=f_J(p)+f_J(p)\mathbf 1_{\{|\mathbf x|<R\}}. \tag{7.9} $$ Then $f_\alpha(t,\mathbf x,p)=f_J(p)+h_\alpha(t,\mathbf x,p)$ with $$ h_\alpha(t,\mathbf x,p) =\phi_\alpha\!\left(\frac{mt}{p^0\tau_c}\right) f_J(p)\mathbf 1_{\{|\mathbf x-\mathbf v_p t|<R\}}\ge0. \tag{7.10} $$ The excess particle number and excess energy over the equilibrium background, $$ Q_{\rm ex}(t):=\int_{\mathbb R^d}\!\!\int_{\mathcal H_m^+} p^0 h_\alpha(t,\mathbf x,p)\,d\mu_m(p)\,d^dx, \tag{7.11} $$ $$ E_{\rm ex}(t):=\int_{\mathbb R^d}\!\!\int_{\mathcal H_m^+} (p^0)^2 h_\alpha(t,\mathbf x, …

**59. RM-VI-P8.1 — Proposition 8.1 (RL relaxation: singular initial layer and loss of bounded positivity)** (Part VI, m7, tier B)

> Let $0<\alpha<1$, $\tau>0$, and consider the RL equation $$ \tau^\alpha\,{}^{RL}D_s^\alpha g(s)+g(s)=0,\qquad s>0, \tag{8.1} $$ with the natural RL initial datum $$ c:=\lim_{s\downarrow0}I_s^{1-\alpha}g(s), \tag{8.2} $$ assumed to exist. In the class of real-valued functions for which the Laplace transform exists in a half-plane $\Re p>\sigma$ and $g$ is locally integrable on $[0,\infty)$, every solution has Laplace transform $$ \widehat g(p)=\frac{\tau^\alpha c}{1+\tau^\alpha p^\alpha} =\frac{c}{p^\alpha+\tau^{-\alpha}}, \qquad \Re p>\max(\sigma,0), \tag{8.3} $$ and hence $$ g(s)=c\,s^{\alpha-1}E_{\alpha,\alpha}\!\left(-(s/\tau)^\alpha\right). \tag{8.4} $$ Consequently: (i) if $c=0$, then $g\equiv0$; (ii) if $c<0$, then $g(s)<0$ for all $s …

**60. RM-VII-P2.1 — Proposition 2.1 (cut-plane representation for $0<\alpha<1$)** (Part VII, m1, tier B)

> Let $0<\alpha<1$.  Then for every $t>0$, $$ G_\alpha(t)=\frac{\eta\,\tau^\alpha\sin(\pi\alpha)}{\pi} \int_0^\infty \frac{r^\alpha\,e^{-rt}}{1+2\tau^\alpha r^\alpha\cos(\pi\alpha)+\tau^{2\alpha}r^{2\alpha}}\,dr . \tag{2.1} $$ Consequently $G_\alpha(t)>0$, $G_\alpha$ is completely monotone: $$ (-1)^n G_\alpha^{(n)}(t)\ge0\quad(n=0,1,2,\ldots), \tag{2.2} $$ and $\int_0^\infty G_\alpha(t)\,dt=\widehat G_\alpha(0)=\eta$.

**61. RM-VII-P6.2 — Proposition 6.2 (no covariant law with coordinate time)** (Part VII, m1, tier B)

> In a special-relativistic constitutive law the only first-order differential operator along the fluid flow that is a Lorentz scalar is the material derivative $D=U^\mu\partial_\mu$, up to an overall scalar multiple and zero-order terms.  On the plane wave $e^{s't'+ik'x'}$ of Lemma 6.1 its symbol is $s'$, independent of the boost parameter $V$.  Replacing $D$ by the laboratory coordinate derivative $\partial_t$ inserts the symbol $\gamma(s'-iVk')$ and a fractional power inserts $\gamma^\alpha(s'-iVk')^\alpha$.  This is not the same as $(s')^\alpha$ for $V\ne0$, and it is not a function of the scalar $k\cdot U=s'$ alone (it depends separately on the direction of $\mathbf k'$ relative to the boost).  Hence no Poincaré-covariant constitutive la …

**62. RM-VII-C4.4 — Corollary 4.4 (explicit superluminal Cattaneo counterexample)** (Part VII, m1, tier B)

> The condition (4.7) is not automatic.  With $c_s=1/2$, $\eta_L=1$, $w=1$, $\tau=1$ one has $v_L^2=1/4+1=5/4>1$, so $v_L=\sqrt5/2\approx1.118>1$: the $\alpha=1$ Cattaneo fluid is stable but has characteristic speed exceeding light.  With $\tau=10$ the same coefficients give $v_L^2=1/4+1/10=7/20<1$, subluminal.  For shear, $\eta=w=1,\tau=1/10$ gives $v_T=\sqrt{10}>1$. ---

**63. RM-VIII-T4.1 — Theorem 4.1 (dispersion of the time-fractional wave equation)** (Part VIII, m4, tier B)

> Let $\gamma\in(1,2)$, $c>0$, $\vec k\in\mathbb R^d\setminus\{0\}$. Then the exponential symbol equation $\ell_\gamma(\omega,\vec k)=0$ (i.e. $e^{-i\omega t+i\vec k\cdot\vec x}$ is an exponential solution of (4.1) in the sense that the symbol of $D_t^\gamma-c^2\Delta$ vanishes at $(\omega,\vec k)$) holds if and only if $$\omega=\omega_\sigma(\vec k):=(c|\vec k|)^{2/\gamma}\exp\!\Big(i\Big(\frac{\pi}{2}+\sigma\frac{\pi}{\gamma}\Big)\Big),\qquad \sigma\in\{+1,-1\}. \tag{4.4}$$ Moreover: 1. $\operatorname{Im}\omega_\sigma(\vec k)=(c|\vec k|)^{2/\gamma}\cos(\pi/\gamma)<0$: both modes decay in $t$. 2. $\operatorname{Re}\omega_\sigma(\vec k)=-\sigma(c|\vec k|)^{2/\gamma}\sin(\pi/\gamma)$. 3. The phase velocity magnitude and the group velocity are …

**64. RM-VIII-P3.3 — Proposition 3.3 (boost defect)** (Part VIII, m4, tier B)

> Let $d=1$, let $\alpha\in(0,1)$, and let $\Lambda$ be a boost of rapidity $\theta$ with $\gamma_L=\cosh\theta$, $V=\tanh\theta$; so $t=\gamma_L(t'+Vx')$, $x=\gamma_L(x'+Vt')$. Let $g\in C^1([0,\infty))$ and put $$f(t,x):=g(t),\qquad f'(t',x'):=g\big(\gamma_L(t'+Vx')\big)=f(\Lambda(t',x')).$$ Fix $t'>0$, $x'\in\mathbb R$ and set $$a:=\gamma_L Vx',\qquad b:=\gamma_L(t'+Vx'),$$ assume $b>0$. Then $$\boxed{\ ({}^C D_{t'}^\alpha f')(t',x') =\gamma_L^{\alpha}\,\big({}^C D_{t}^\alpha g\big)(b) -\frac{\gamma_L^{\alpha}}{\Gamma(1-\alpha)}\int_0^{a}(b-s)^{-\alpha}g'(s)\,ds\ } \tag{3.5}$$ where ${}^CD_t^\alpha g(b)=\frac{1}{\Gamma(1-\alpha)}\int_0^b(b-s)^{-\alpha}g'(s)\,ds$. For $g(t)=t$ one has explicitly $${}^C D_{t'}^\alpha f'(t',x')=\frac{\gamma_L …

**65. RM-I-C2.3 — Corollary 2.3 (causality and formal self-adjointness)** (Part I, m6, tier C)

> A real translation-invariant scalar convolution operator that is formally self-adjoint satisfies \(K(-x)=\overline{K(x)}=K(x)\); hence its kernel is even. Therefore a nonlocal Lorentz-invariant real retarded causal convolution operator is never formally self-adjoint. In particular, strict retarded causality and spectral self-adjointness cannot both hold for a non-integer fractional power of \(\Box\). Thus the two requirements often imposed on a relativistic quantum/classical energy operator—real self-adjointness and retarded Lorentz-invariant causality—are incompatible beyond local integer powers. The Riesz family below is causal and real, but it is retarded, not self-adjoint; its \(L^2(\mathbb R^{1+d})\) adjoint is the advanced family \(x\ …

**66. RM-I-P2.4 — Proposition 2.4 (boost witnesses)** (Part I, m6, tier C)

> Let \(A_s\) be the coordinate spatial fractional Laplacian with Fourier symbol \(|\boldsymbol\xi|^{2s}\), \(s>0\), in the frame \((t,\mathbf x)\). Then \(A_s\) is not Lorentz invariant. Indeed, take a covector with \(\boldsymbol\xi=0\) and \(\omega\ne0\). Under a boost of rapidity \(\eta\) along \(x^1\), \[ k'^0=\cosh\eta\,\omega-\sinh\eta\,k_1,\qquad k'_1=-\sinh\eta\,\omega+\cosh\eta\,k_1 . \] At \(k_1=0\) one gets \(k'_1=-\sinh\eta\,\omega\), so \[ |\boldsymbol\xi'|^{2s}=|\sinh\eta|^{2s}|\omega|^{2s}\ne0 \quad\text{whenever }\eta\ne0,\omega\ne0, \] whereas \(|\boldsymbol\xi|^{2s}=0\). Hence the multiplier, and therefore the operator, changes under the boost. Likewise, a whole-line fractional time derivative along the coordinate \(t\)-axis …

**67. RM-I-C5.2 — Corollary 5.2** (Part I, m6, tier C)

> In \(3+1\), the causal fractional inverse of order \(\alpha\in(0,1)\) does not preserve nonnegativity of sources or initial data. This is a positivity/ghost obstruction of purely Lorentz-invariant origin: it is not removed by choosing a better branch or another inertial frame, because the Riesz distribution is already the unique Poincaré-covariant real retarded family with symbol \((q^2)^{-\alpha}\). The threshold \(\alpha=1\) is sharp: ordinary wave propagation and all fractional inverse powers with \(\alpha>1\) are positivity preserving in \(3+1\), while the lower fractional orders are not. In \(1+1\) there is no such threshold.

**68. RM-I-P7.1 — Proposition 7.1** (Part I, m6, tier C)

> For \(m>0\), \[ G^{\mathrm{ret}}_{m,(1,1)}(t,x) =\frac12\mathbf 1_{t>|x|} J_0\!\left(m\sqrt{t^2-x^2}\right), \tag{7.1} \] where \(J_0\) is the Bessel function of the first kind.

**69. RM-I-P7.2 — Proposition 7.2** (Part I, m6, tier C)

> For \(m>0\) and \(r=|\mathbf x|\), \[ G^{\mathrm{ret}}_{m,(3,1)}(t,\mathbf x) =\frac{\delta(t-r)}{4\pi r} -\frac{m}{4\pi}\mathbf 1_{t>r} \frac{J_1\!\left(m\sqrt{t^2-r^2}\right)} {\sqrt{t^2-r^2}} . \tag{7.2} \] Here \(J_1\) is the Bessel function of the first kind of order one.

**70. RM-II-C3.2 — Corollary 3.2 (integer order \(\alpha=1\), and limits)** (Part II, m8, tier C)

> For \(\alpha=1\), the solution of (3.3) is \(\rho(\tau)=\rho_0e^{-\lambda\tau}\). Then the acceleration at \(0\) is finite, the speed decays exponentially, and the total spatial displacement \[ s_\infty=\int_0^\infty\sinh(\rho_0e^{-\lambda s})\,ds \tag{3.23} \] is finite (the integrand is bounded by \(C e^{-\lambda s}\) for large \(s\)). Thus the fractional case \(0<\alpha<1\) is qualitatively different from the integer case in three respects: (i) algebraic rather than exponential tail in proper time and medium time; (ii) infinite rather than finite total displacement; (iii) divergent initial acceleration for every nonzero initial rapidity. For small rapidity \(\rho_0\ll1\), \(v\approx\rho\), \(E-m\approx\frac12m\rho^2\), and \(t_U\approx\t …

**71. RM-II-P3.3 — Proposition 3.3 (Poincare covariance with a material medium)** (Part II, m8, tier C)

> Under a proper orthochronous Lorentz transformation \(\Lambda\) and a spacetime translation \(a\), \[ U'=\Lambda U,\qquad N'=\Lambda N,\qquad u'(\tau)=\Lambda u(\tau),\qquad x'(\tau)=\Lambda x(\tau)+a, \] the scalar \(\rho\) satisfies \(u'\cdot U'=u\cdot U=\cosh\rho\), and equation (3.3), being a scalar relation in proper time, is unchanged. Thus the construction is Poincare covariant. The Caputo base point \(\tau=0\) specifies the initial event on the worldline and the beginning of the memory; it does not specify an inertial frame. If \(\rho_0=0\), the solution is constant \(u=U\) and \(x=x_0+\tau U\).

**72. RM-II-P5.1 — Proposition 5.1 (tail degeneracy and short-time resolution)** (Part II, m8, tier C)

> Consider the proper-time model (3.3) with parameters \((\alpha,\rho_0,\lambda)\). For \(0<\alpha<1\), its late-time leading asymptotics are \[ \rho(\tau)\sim A(\alpha,\rho_0,\lambda)\tau^{-\alpha},\qquad A=\frac{\rho_0}{\lambda\Gamma(1-\alpha)}, \tag{5.1} \] \[ E(\tau)-m\sim \frac{m}{2}A^2\tau^{-2\alpha}, \qquad |p_{\rm sp}(\tau)|\sim m A\tau^{-\alpha}. \tag{5.2} \] For any \(c>0\), the parameter transformation \[ (\rho_0,\lambda)\longmapsto(c\rho_0,c\lambda) \tag{5.3} \] leaves \(\alpha\) and \(A\), hence the entire leading late-time laws (5.1)--(5.2), unchanged. Thus measurements of only the leading tail amplitude cannot separate the initial rapidity from the damping coefficient, even if the particle mass and the label proper time are kno …

**73. RM-II-P5.2 — Proposition 5.2 (coordinate-time versus proper-time inference)** (Part II, m8, tier C)

> Suppose one naively fits a coordinate-time Caputo law \(v(t)=v_0E_\alpha(-\mu t^\alpha)\) in a chosen frame \(S\), while the true dynamics is the proper-time law (3.3). For small speeds, \(t\approx\tau\) and the two descriptions agree to leading order; for relativistic speeds the relation \(dt/d\tau=\cosh\rho\) deforms the time parametrization. In particular, at \(\alpha=1\) the initial logarithmic slope ratio is \(g(v_0)\) of (4.5), which varies from \(1\) to \(0\) as \(v_0\) goes from \(0\) to \(1\). Therefore: 1. A nonzero boost changes the coordinate-time law's initial conditions and gives the exact contradiction of Section 4.2 if the same law is applied in every frame. 2. Even in the medium rest frame, an observer who interprets medium …

**74. RM-II-P5.3 — Proposition 5.3 (reservoir energy and momentum)** (Part II, m8, tier C)

> In the medium rest frame, for the model of Section 3, the particle's initial four-momentum is \[ p^\mu(0)=\bigl(m\cosh\rho_0,\ m\sinh\rho_0\,\mathbf n\bigr), \] and as \(\tau\to\infty\) it approaches the rest four-momentum \((m,\mathbf0)\). Thus the medium absorbs the net four-momentum \[ \Delta P^\mu_{\rm med} =\bigl(m(\cosh\rho_0-1),\ m\sinh\rho_0\,\mathbf n\bigr). \tag{5.6} \] Its invariant square is \[ \Delta P_{\rm med}^2 =m^2(\cosh\rho_0-1)^2-m^2\sinh^2\rho_0 =-4m^2\sinh^2(\rho_0/2)\le0, \tag{5.7} \] strictly negative for \(\rho_0>0\) and zero at \(\rho_0=0\). For \(\rho_0>0\) the net energy transfer is positive, while the net momentum transfer is nonzero; an infinite bath can absorb this spacelike four-momentum distribution, whereas …

**75. RM-III-P1.2 — Proposition 1.2 (Coordinate-time Caputo derivative is not a four-vector)** (Part III, m3, tier C)

> Let $0<\alpha<1$.  Consider one physical inertial worldline which is at rest in an inertial frame $S'$ and moves with speed $v\in(0,1)$ in another inertial frame $S$.  Choose the origins so that the base event is $t=t'=0$ in both frames.  Define the coordinate-time fractional four-tuple $$ F^\mu(t)=\bigl({}^C D_{0+}^{\alpha}x^0(t),\, {}^C D_{0+}^{\alpha}x^1(t)\bigr) \quad\text{in }S, $$ and analogously $F'^\mu(t')$ in $S'$.  Then $F$ is not the coordinate representation of a Lorentz four-vector along the worldline.

**76. RM-III-C4.3 — Corollary 4.3 (The free constant normalized momentum model)** (Part III, m3, tier C)

> Suppose $0<\alpha<1$, a future timelike unit-speed worldline is given, and one imposes as a free equation $$ p^\mu(\tau)=m\,q^\mu(\tau)/\sqrt{q^2(\tau)} =\text{constant vector}. \tag{4.10} $$ Then the only future timelike unit-speed solutions are inertial lines $x^\mu=x_0^\mu+u^\mu(\tau-\tau_0)$ with constant $u^2=1$.  Indeed, if $q=f(\tau)\hat u$ with $f>0$ and $\hat u^2=1$ fixed, then applying $D_{\tau_0+}^{1-\alpha}$ to $q=I_{\tau_0+}^{1-\alpha}u$ gives $u=\hat u\,g(\tau)$ with $g=D^{1-\alpha}f$.  The unit-speed condition forces $g^2=1$, and future-directedness forces $g=1$, so $u=\hat u$ is constant.  Thus this normalization restores the mass shell but has no nontrivial free propagation beyond inertial motion. ---

**77. RM-III-P5.1 — Proposition 5.1 (RL boundary divergence)** (Part III, m3, tier C)

> Let $0<\alpha<1$ and let $x\in C^1([a,b])$ with $x(a)\neq0$.  Put $$ q_{\mathrm{RL}}(\tau)=D_{a+}^{\alpha}x(\tau) = \frac{d}{d\tau}I_{a+}^{1-\alpha}x(\tau). \tag{5.1} $$ Then, as $\tau\downarrow a$, $$ q_{\mathrm{RL}}(\tau) =\frac{x(a)}{\Gamma(1-\alpha)}(\tau-a)^{-\alpha} +O\bigl((\tau-a)^{1-\alpha}\bigr). \tag{5.2} $$ Consequently the quadratic RL action $$ S_{\alpha,\mathrm{RL}}[x] =\frac K2\int_a^b\eta_{\mu\nu} D_{a+}^{\alpha}x^\mu D_{a+}^{\alpha}x^\nu\,d\tau \tag{5.3} $$ is not finite near the lower endpoint when $\alpha\ge\tfrac12$ whenever $x(a)\neq0$ in any component: the squared Euclidean component norm diverges, and the Minkowski contraction diverges whenever $x(a)^2\neq0$.  For $0<\alpha<\tfrac12$ it is integrable near $a$.  The C …

**78. RM-V-P2.1 — Proposition 2.1 (energy and periodicity)** (Part V, m2, tier C)

> Every solution of (2.1) with finite energy satisfies $H(x(t),p(t))=H(0)$. If $H(0)>mc^2$, the solution is periodic with nonzero amplitude; if $H(0)=mc^2$ it is the equilibrium $x=p=0$. For a non-equilibrium orbit put $$\Delta=H(0)-mc^2>0,\qquad \varepsilon=\frac{\Delta}{mc^2}>0,\qquad A=\sqrt{\frac{2\Delta}{m\omega^2}}=\frac{\sqrt{2\varepsilon}\,c}{\omega}. \tag{2.2}$$ At the turning points $p=0$, $x=\pm A$; at $x=0$ the speed is maximal and strictly less than $c$.

**79. RM-V-P2.5 — Proposition 2.5 (triangular wave limit)** (Part V, m2, tier C)

> For the undamped orbit starting at $x=A$, $p=0$, set $u_\varepsilon(t)=x_\varepsilon(t)/A_\varepsilon\in[-1,1]$ and rescale time by the period: $\widehat u_\varepsilon(\sigma)=u_\varepsilon(\sigma T(\varepsilon))$, $\sigma\in[0,1]$. Then, as $\varepsilon\to\infty$, $\widehat u_\varepsilon\to\Phi$ uniformly on $[0,1]$, where $\Phi$ is the triangular wave with $\Phi(0)=1$, $\Phi=0$ at $\sigma=1/4$, $\Phi=-1$ at $\sigma=1/2$, $\Phi=0$ at $\sigma=3/4$, and $\Phi(1)=1$.

**80. RM-V-P4.3 — Proposition 4.3 (order limits)** (Part V, m2, tier C)

> Let $T>0$ and $x\in C^1[0,T]$ with $v=\dot x$ continuous (for the Caputo limits one may also assume $x\in C^2$). (i) As $\alpha\uparrow1$, $${}^{C}D_{0+}^{\alpha}x(t)\longrightarrow v(t),\qquad {}^{RL}D_{0+}^{\alpha}x(t)\longrightarrow v(t)$$ for every $t\in(0,T]$. (ii) As $\alpha\downarrow0$, $${}^{C}D_{0+}^{\alpha}x(t)\longrightarrow x(t)-x(0),\qquad {}^{RL}D_{0+}^{\alpha}x(t)\longrightarrow x(t)$$ for every $t\in(0,T]$.

**81. RM-V-P3.8 — Proposition 3.8** (Part V, m2, tier C)

> For $(\mathrm M_{loc})$ with $\mu>0$ and any nontrivial solution with $|v_0|<c$, $$H(t)=H(0)-\mu\int_0^t\dot x(s)^2\,ds \tag{3.13}$$ is strictly decreasing; moreover $H$ is bounded below by $mc^2$, so $v\in L^2(0,\infty)$ and the total energy loss is $\mu\|\dot x\|_{L^2(0,\infty)}^2\le H(0)-mc^2$.

**82. RM-VI-C2.3 — Corollary 2.3 (Exact long-time asymptotic)** (Part VI, m7, tier C)

> For $0<\alpha<1$, as $z\to\infty$, $$ \phi_\alpha(z)=\frac{z^{-\alpha}}{\Gamma(1-\alpha)}+O(z^{-2\alpha}). \tag{2.10} $$ In particular, for fixed $\tau>0$ and $s\to\infty$, $$ \phi_\alpha(s/\tau)= \frac{\tau^\alpha s^{-\alpha}}{\Gamma(1-\alpha)}+O(s^{-2\alpha}). \tag{2.11} $$ More precisely, the first two terms of the asymptotic expansion are $$ \phi_\alpha(z) =\frac{z^{-\alpha}}{\Gamma(1-\alpha)} -\frac{z^{-2\alpha}}{\Gamma(1-2\alpha)} +O(z^{-3\alpha}), \tag{2.12} $$ with the convention that a term with a pole of $\Gamma$ is absent (e.g.\ at $\alpha=1/2$).

**83. RM-VI-P4.3 — Proposition 4.3 (Stationarity, Lorentz covariance and no preferred frame)** (Part VI, m7, tier C)

> (i) $f_J^{(\beta,U)}$ is constant along every free timelike geodesic, hence solves (PT-C) for every $0<\alpha\le1$ and every Cauchy hyperplane $\Sigma_{n,a}$. In particular, $f_{\rm eq}=f_J^{(\beta,U)}$ is a stationary equilibrium. (ii) Under a Poincaré transformation $(\Lambda,b)$, $f_J^{(\beta,U)}$ transforms to $f_J^{(\beta,\Lambda U)}$. Thus the family of Jüttner equilibria is Lorentz covariant; $U$ is the four-velocity of the equilibrium frame (the macroscopic rest frame of the gas), not a preferred frame of the dynamical law.

**84. RM-VI-P8.3 — Proposition 8.3 (Boost noncovariance of coordinate-time Caputo transport)** (Part VI, m7, tier C)

> Let $0<\alpha\le1$. Let $h_0(p)$ be nonzero for some momentum $p$, and let $h_{CT}$ be the spatially homogeneous solution (8.10). Apply a nonzero Lorentz boost in the $1$-direction with rapidity $\eta\ne0$, velocity parameter $\beta=\tanh\eta\in(-1,1)$, $\gamma=(1-\beta^2)^{-1/2}>1$: $$ t=\gamma(t'+\beta x'^1),\qquad x^1=\gamma(x'^1+\beta t'),\qquad p'=\Lambda p. \tag{8.11} $$ Define the boosted distribution $$ \widetilde h(t',x'^1,p'):=h_{CT}(t,\mathbf x,p) =\phi_\alpha\!\left(\frac{\gamma(t'+\beta x'^1)}{\tau_c}\right)h_0(p). \tag{8.12} $$ Along a primed free characteristic $x'^1(t')=x_0'^1+v_{p'}^1t'$, where $v_{p'}^1=p'^1/p'^0$, the laboratory time is $$ t=\gamma\left(t'+\beta x_0'^1+\beta v_{p'}^1t'\right)=a+\lambda t', \qquad a:=\gamm …

**85. RM-VII-C2.3 — Corollary 2.3 (work passivity)** (Part VII, m1, tier C)

> Let a sinusoidal shear rate $\theta(t)=\operatorname{Re}(\theta_0e^{-i\omega t})$ be applied to the kernel $G_\alpha$ in steady state, with stress $\pi=-\widehat G_\alpha(-i\omega)\theta$ (conjugate of $\widehat G_\alpha(i\omega)$ for real kernels).  The cycle-averaged power delivered by the stress is $$ \mathcal P(\omega):=\lim_{T\to\infty}\frac1T\int_0^T(-\pi(t)\theta(t))\,dt =\frac12|\theta_0|^2\operatorname{Re}\widehat G_\alpha(i\omega). \tag{2.5} $$ Thus $\mathcal P(\omega)>0$ for all frequencies when $0<\alpha\le1$ (passive/dissipative), while for $1<\alpha<2$ there are frequencies with $\mathcal P(\omega)<0$ (active).  In particular passivity is **not** a sufficient condition for a causal relativistic fluid: see Section 6. ---

**86. RM-VIII-P3.1 — Proposition 3.1** (Part VIII, m4, tier C)

> Let $\alpha\in(0,1)$, $0\le a<b$, $f\in AC[a,b]$. 1. (RL–Caputo identity) For $t\in(a,b]$, $$D_{a+}^\alpha f(t)={}^C D_{a+}^\alpha f(t)+\frac{f(a)}{\Gamma(1-\alpha)}(t-a)^{-\alpha}. \tag{3.1}$$ 2. (Base shift) Extending $f$ to $[0,b]$ if $a>0$, $${}^C D_{a+}^\alpha f(t)={}^C D_{0+}^\alpha f(t)-\frac{1}{\Gamma(1-\alpha)}\int_0^a(t-s)^{-\alpha}f'(s)\,ds,\qquad t>a. \tag{3.2}$$ 3. (Power rule) For $\beta>0$, ${}^C D_{a+}^\alpha (t-a)^\beta=\dfrac{\Gamma(\beta+1)}{\Gamma(\beta+1-\alpha)}(t-a)^{\beta-\alpha}$ (pointwise: $(t-a)^\beta\in AC[a,b]$); for $-1<\beta<0$ the same formula holds in the Volterra ($L^1$) sense. 4. (RL null function) With $h_\alpha(t):=t^{\alpha-1}/\Gamma(\alpha)$, $$D_{0+}^\alpha h_\alpha=0\quad\text{on }(0,\infty),\qquad …

**87. RM-VIII-C3.2 — Corollary 3.2** (Part VIII, m4, tier C)

> Fix $\alpha\in(0,1)$. 1. Neither $D_{a+}^\alpha$ nor ${}^C D_{a+}^\alpha$ is invariant under a nontrivial time translation $f(\cdot)\mapsto f(\cdot+h)$. Explicitly, for $h>0$, $D_{0+}^\alpha h_\alpha=0$ but $D_{h+}^\alpha h_\alpha(t)>0$ for $t>h$ by (3.3); and ${}^C D_{0+}^\alpha t=t^{1-\alpha}/\Gamma(2-\alpha)\ne (t-h)^{1-\alpha}/\Gamma(2-\alpha)={}^C D_{h+}^\alpha t$ (if one transports the base point; otherwise the translated operator has simply moved its base point). 2. (Explicit boost counterexample) Take $d=1$ and a boost with rapidity $\theta$, $\gamma_L=\cosh\theta>0$, $V=\tanh\theta$. Let $f(t,x)=t$. Then $$\big(U_\Lambda\,{}^C D_{0+}^\alpha\,U_\Lambda^{-1}f\big)(t,x) =\frac{\gamma_L^{\,2-\alpha}(t-Vx)^{1-\alpha}}{\Gamma(2-\alpha)}, …

**88. RM-VIII-T4.3 — Theorem 4.3 (scaling)** (Part VIII, m4, tier C)

> Let $\gamma\in(0,2)$, $c>0$, $u\in\mathcal S(\mathbb R^{1,d})$ solve (4.1). Then for every $\lambda>0$ the function $$u_\lambda(t,x):=u(\lambda^2t,\lambda^\gamma x) \tag{4.6}$$ solves (4.1). Equivalently, $D_t^\gamma$ is homogeneous of degree $\gamma$ under $t\mapsto\lambda^2t$ and $\Delta$ is homogeneous of degree $\gamma$ under $x\mapsto\lambda^\gamma x$. Consequences: 1. The exact space-time similarity of the equation is $t\sim\lambda^2$, $|x|\sim\lambda^\gamma$, i.e. $|x|\sim t^{\gamma/2}$. For $\gamma=2$ this is $|x|\sim t$ (the light cone, and (4.6) is a Lorentz dilation). For $\gamma\ne2$ it is not a Lorentz cone. 2. The characteristic speed is $|x|/t\sim t^{\gamma/2-1}$: it tends to $+\infty$ as $t\downarrow0$ and to $0$ as $t\to\in …

**89. RM-VIII-T4.4 — Theorem 4.4** (Part VIII, m4, tier C)

> Let $d\ge1$, $\gamma\in(0,1)$, $c>0$, $u_0\in\mathcal S(\mathbb R^d)$, and let $p_t^{(\gamma)}$ denote the density of the inverse $\gamma$-stable subordinator (survey [S], §2): for each $t>0$, $p_t^{(\gamma)}(\tau)\ge0$, $\int_0^\infty p_t^{(\gamma)}(\tau)\,d\tau=1$, and $$\int_0^\infty e^{-st}p_t^{(\gamma)}(\tau)\,dt=s^{\gamma-1}e^{-\tau s^\gamma},\qquad \operatorname{Re}s>0. \tag{4.7}$$ Consider the Caputo initial-value problem $${}^C D_{0+}^\gamma u=c^2\Delta u\quad (t>0),\qquad u(0,\cdot)=u_0. \tag{4.8}$$ Then: 1. **(Unique mild solution.)** There is a unique $u\in C([0,\infty);L^2(\mathbb R^d))$ such that for a.e. $k\in\mathbb R^d$ and all $t\ge0$, $$\widehat u(t,k)=\widehat u_0(k)-\frac{c^2|k|^2}{\Gamma(\gamma)}\int_0^t(t-s)^{\gamma-1 …

**90. RM-VIII-P4.5 — Proposition 4.5 (no conservation; dissipative character)** (Part VIII, m4, tier C)

> 1. If $0<\gamma<1$ and $u$ solves (4.8) with $u_0\in\mathcal S$, then (4.9) and $0<E_\gamma(-x)\le1$ give $\|u(t)\|_{L^2}\le\|u_0\|_{L^2}$ for all $t\ge0$, with strict inequality for $t>0$ and $u_0\ne0$ (Plancherel). 2. Let $\gamma\in(1,2)$, $\vec k\in\mathbb R^d\setminus\{0\}$, $\sigma=\pm1$, and $u(t,x)=e^{-i\omega_\sigma t+i\vec k\cdot\vec x}$ the exponential solution of Theorem 4.1. Then $$e(t):=|u_t|^2+c^2|\nabla u|^2=\big(|\omega_\sigma|^2+c^2|\vec k|^2\big)e^{2t\operatorname{Im}\omega_\sigma},\qquad \dot e(t)=2\operatorname{Im}\omega_\sigma\,e(t)<0 .$$ Thus the quadratic density $e$ is not conserved; it decays exponentially. At $\gamma=2$, $\operatorname{Im}\omega_\sigma=0$ and $e$ is constant. 3. For every $\gamma\in(0,2)\setminus\{ …

**91. RM-VIII-P5.1 — Proposition 5.1 (inertial-clock scaling)** (Part VIII, m4, tier C)

> Let $\alpha\in(0,1)$, $\gamma_L>0$, $f\in C^1([0,\infty))$. Then for $t\ge0$ $$\big({}^C D_{0+,\tau}^\alpha\,[f(\gamma_L\tau)]\big)\Big|_{\tau=t/\gamma_L} =\gamma_L^{\alpha}\,\big({}^C D_{0+,t}^\alpha f\big)(t)\qquad\text{equivalently}\qquad {}^C D_{0+,\tau}^\alpha\,[f(\gamma_L\tau)]=\gamma_L^\alpha({}^CD_{0+,t}^\alpha f)(\gamma_L\tau). \tag{5.1}$$

**92. RM-VIII-C5.1a — Corollary 5.1a (rate exponent)** (Part VIII, m4, tier C)

> Let $\alpha\in(0,1)$, $\kappa>0$, $y_0\in\mathbb R$. The unique solution of the proper-time Caputo relaxation problem $${}^CD_{0+,\tau}^\alpha y=-\kappa y,\qquad y(0)=y_0 \tag{5.2}$$ is $y(\tau)=y_0E_\alpha(-\kappa\tau^\alpha)$. For a clock in uniform motion, $\tau=t/\gamma_L$, and $$y(t)=y_0E_\alpha\!\Big(-\kappa\gamma_L^{-\alpha}t^\alpha\Big); \tag{5.3}$$ this is the solution of the **laboratory-time** Caputo problem $${}^CD_{0+,t}^\alpha y=-\kappa_{\mathrm{eff}}(\gamma_L)\,y,\qquad \kappa_{\mathrm{eff}}(\gamma_L)=\kappa\,\gamma_L^{-\alpha}. \tag{5.4}$$ Hence $\dfrac{d\log\kappa_{\mathrm{eff}}}{d\log\gamma_L}=-\alpha$: the rate coefficient in a lab-time fractional equation scales with the anomalous exponent $-\alpha$, to be compared with …

**93. RM-VIII-C5.1b — Corollary 5.1b (a limit of the rotation)** (Part VIII, m4, tier C)

> Equation (5.4) also shows what *would* be required to obtain the classical time dilation: a law written directly in laboratory time with a rate coefficient $\kappa$ cannot be the inertial-clock version of a proper-time law unless one allows a $\gamma_L^{-1}$-dependent coefficient. For $\alpha\ne1$ the two prescriptions $\kappa\gamma_L^{-1}$ and $\kappa\gamma_L^{-\alpha}$ disagree for every $\gamma_L\ne1$.

**94. RM-VIII-C5.2a — Corollary 5.2a (rigidity)** (Part VIII, m4, tier C)

> Fix $t>0$. Suppose that for every $y\in C^1$ one has $({}^CD_{0+,\tau}^\alpha Y)(\tau(t))=\lambda\,({}^CD_{0+,t}^\alpha y)(t)$ with a constant $\lambda>0$ independent of $y$. Then $(\tau(t)-\tau(s))^{-\alpha}=\lambda(t-s)^{-\alpha}$ for all $s\in(0,t)$, hence $$\tau(t)-\tau(s)=\lambda^{-1/\alpha}(t-s)\qquad(s<t), \tag{5.6}$$ so $\tau$ is affine: $dt/d\tau=\gamma_L$ is constant and hence the **speed** $|v|=|d\vec x/dt|$ is constant. Note that this does **not** force rectilinear (inertial) motion: in $d\ge2$ uniform circular motion has affine proper time and an accelerated worldline; only when $d=1$ (or if rectilinear motion is assumed) does affine $\tau$ give constant velocity. More generally, if $(\tau(t)-\tau(s))^{-\alpha}=C(t-s)^{-\beta}$ …

**95. RM-VIII-P5.3 — Proposition 5.3** (Part VIII, m4, tier C)

> Proper time is Poincaré invariant: if $x(\tau)$ is a future timelike worldline and $(\Lambda,a)\in P_+^\uparrow$, then $\tilde x(\tau):=\Lambda x(\tau)+a$ is a future timelike worldline with the same proper time parameter $\tau$. Consequently every equation written intrinsically in $\tau$ (with Poincaré-covariant objects) is Poincaré covariant: $(\Lambda,a)$ maps solutions to solutions. In particular the scalar proper-time relaxation law (5.2) is Poincaré covariant, and its solution $y(\tau)=y_0E_\alpha(-\kappa\tau^\alpha)$ is a function of the scalar $\tau$ alone.

## Notes

- Authoritative statements and proofs: `results/census/sources_vol1/smy3daw2a/<member>/report.md` (copies of companion `.ultramath/smy3daw2a/<member>/report.md`; `references.md` alongside).
- Statements were extracted automatically from the report headings and are capped at ~750 characters; definitions/hypotheses can precede the quoted excerpt in the report. Read the report section before judging.
- Internal duplication: check the volume's other parts, `results/census/sources/` and the companion archive; archival inputs are named inside the reports.
- An exact archive statement counts PRIOR (quote volume, swarm_dir, line); a close variant is KNOWN VARIANT; a short derivation from classical inputs is ELEMENTARY; search-relative only.
- Not in this wave: the census volumes `relativistic_mechanics_findings_ii`–`_iv` (later separate volumes).
