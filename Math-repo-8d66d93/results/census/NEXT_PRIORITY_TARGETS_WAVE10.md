# Priority-audit targets — WAVE 10 (fractional differential geometry — the volume-I book `fractional_differential_geometry_findings`, 78 theorem-type statements; 27 Dec 2026)

The compiled volume I `fractional_differential_geometry_findings.tex` (*Fractional Calculus and Differential Geometry: Verified Findings*,
swarm `smy3n6sgg`, 8 accepted reports) is not in the census (it lives in the companion `.ultramath/`; byte-identical copies in
`results/census/sources_vol1/smy3n6sgg/m1..m8/`). Wave 10 audits **all
78 theorem-type statements** of its eight parts, ordered by distinctiveness (rank 1 = most distinctive):
Tier A (ranks 1–26): sharp classifications, thresholds, no-go results and exact solutions;
Tier B (ranks 27–52): structural identities, exact formulas and asymptotic expansions;
Tier C (ranks 53–78): corollaries, special values and routine refinements.

Each target gets one status — PRIOR / KNOWN VARIANT / ELEMENTARY / NOT FOUND — with evidence and locators.
`results/proofcheck/` packages exist for six reports: **DG-1** (Part III, `m2`), **DG-2** (Part II, `m7`), **DG-3** (Part V, `m1`),
**DG-4** (Part VII, `m3`), **DG-5** (Part IV, `m5`), **DG-6** (Part VI, `m4`). They verified selected candidate theorem packages
(see `results/proofcheck/verification_report*.md` and `VERDICT*.md`); Parts I (`m6`) and VIII (`m8`) have no package;
the book as a whole has not had a priority audit. Statements below are extracted from the report headings; the full statement and proof are in the report.

## Parts

| part | member | title | theorem-type statements | proofcheck package |
|---|---|---|---:|---|
| I | m6 | Fractional Hodge theory and exterior calculus | 12 | none |
| II | m7 | Fractional parallel transport on bundles | 15 | DG-2 |
| III | m2 | Spectral fractional curve shortening | 6 | DG-1 |
| IV | m5 | Fractional perimeter and nonlocal curvature | 9 | DG-5 |
| V | m1 | Fractional geometry on finite graphs | 8 | DG-3 |
| VI | m4 | Intrinsic fractional path-length geometry | 9 | DG-6 |
| VII | m3 | Fractional Green-kernel resistance on manifolds | 7 | DG-4 |
| VIII | m8 | Snowflaked Riemannian geometry | 12 | none |
| **total** | | | **78** | |

## Targets (rank order)

| rank | tier | ID | part / member | statement | title |
|---:|---|---|---|---|---|
| 1 | A | DG-I-T1.3 | I / m6 | Theorem 1.3 | Fractional de Rham complex and fractional Hodge theorem |
| 2 | A | DG-II-T6.1 | II / m7 | Theorem 6.1 | sharp threshold |
| 3 | A | DG-III-T5.1 | III / m2 | Theorem 5.1 | Normal/shape spectrum at the unit circle |
| 4 | A | DG-VII-T3 | VII / m3 | Theorem 3 | Sharp thresholds |
| 5 | A | DG-V-T3.9 | V / m1 | Theorem 3.9 | Sharp continuum-size threshold at order $s=\frac32$ for cycles |
| 6 | A | DG-VIII-T3.5 | VIII / m8 | Theorem 3.5 | The snowflake Laplace operator and its relation to $\Delta_g^s$ |
| 7 | A | DG-IV-T7 | IV / m5 | Theorem 7 | exact fractional mean curvature and perimeter of slabs, balls, and cylinders |
| 8 | A | DG-VI-T6 | VI / m4 | Theorem 6 | sharp $\alpha p=1$ threshold, induced metric and existence |
| 9 | A | DG-II-T5.1 | II / m7 | Theorem 5.1 | no single curvature scaling for \(0<\alpha<1\) |
| 10 | A | DG-I-T2.1 | I / m6 | Theorem 2.1 | Locality and rigidity of graded derivations |
| 11 | A | DG-VII-T1 | VII / m3 | Theorem 1 | Finiteness threshold and the metric $\rho_s$ |
| 12 | A | DG-VII-T2 | VII / m3 | Theorem 2 | Local asymptotics of the fractional resistance |
| 13 | A | DG-VIII-T2.3 | VIII / m8 | Theorem 2.3 | Unrectifiability, nonexistence of geodesics, non-Riemannianity |
| 14 | A | DG-III-T4.1 | III / m2 | Theorem 4.1 | Exact circles, extinction time, and self-similar profile |
| 15 | A | DG-IV-T8 | IV / m5 | Theorem 8 | sharp transverse-dimension transition as $\alpha\to1^-$ |
| 16 | A | DG-I-T3.4 | I / m6 | Theorem 3.4 | Fractional McKean-Singer supertrace and sharp trace-class threshold |
| 17 | A | DG-V-T3.3 | V / m1 | Theorem 3.3 | Sharp breakdown above order $1$; classification of complete graphs |
| 18 | A | DG-IV-T1 | IV / m5 | Theorem 1 | sharp local and far-field integrability thresholds |
| 19 | A | DG-VIII-T6.1 | VIII / m8 | Theorem 6.1 | Order–dimension dictionary and sharp exponent boundaries |
| 20 | A | DG-III-C5.2 | III / m2 | Corollary 5.2 | Stability, instability, and the sharp scale threshold |
| 21 | A | DG-II-T3.1 | II / m7 | Theorem 3.1 | cocycle obstruction |
| 22 | A | DG-VI-T9 | VI / m4 | Theorem 9 | affine first variation is nonzero |
| 23 | A | DG-VIII-T2.1 | VIII / m8 | Theorem 2.1 | Sharp exponent range for snowflake metrics |
| 24 | A | DG-V-T3.6 | V / m1 | Theorem 3.6 | Fractional matrix–tree theorem and fractional zeta function |
| 25 | A | DG-IV-T10 | IV / m5 | Theorem 10 | sign threshold for geodesic balls in $\mathbb S^n$ |
| 26 | A | DG-I-T3.1 | I / m6 | Theorem 3.1 | Torus spectrum and exact fractional Hodge decomposition |
| 27 | B | DG-II-T3.2 | II / m7 | Theorem 3.2 | only constant kernels give a semigroup |
| 28 | B | DG-II-T3.3 | II / m7 | Theorem 3.3 | time-dependent gauge non-covariance |
| 29 | B | DG-II-T3.4 | II / m7 | Theorem 3.4 | failure of reparametrization invariance |
| 30 | B | DG-II-T3.5 | II / m7 | Theorem 3.5 | unitarity and reversal |
| 31 | B | DG-VII-T4 | VII / m3 | Theorem 4 | Exact circle resistance |
| 32 | B | DG-VIII-T4.1 | VIII / m8 | Theorem 4.1 | Weyl law in snowflake dimension |
| 33 | B | DG-VIII-T4.2 | VIII / m8 | Theorem 4.2 | Fractional heat-trace asymptotic |
| 34 | B | DG-IV-T3 | IV / m5 | Theorem 3 | first variation on a Riemannian manifold |
| 35 | B | DG-V-T3.8 | V / m1 | Theorem 3.8 | Fractional resistance is a metric for every $s>0$ |
| 36 | B | DG-I-C2.2 | I / m6 | Corollary 2.2 | Obstruction to Leibniz fractional exterior derivatives |
| 37 | B | DG-I-T3.2 | I / m6 | Theorem 3.2 | Fractional Hodge spectrum on the round 2-sphere |
| 38 | B | DG-III-C4.2 | III / m2 | Corollary 4.2 | Extinction-time sensitivity and the \(\alpha=\tfrac12\) transition |
| 39 | B | DG-IV-C5 | IV / m5 | Corollary 5 | exact reflection-minimal examples and topology dependence |
| 40 | B | DG-IV-C9 | IV / m5 | Corollary 9 | topological sign reversal |
| 41 | B | DG-VI-P4 | VI / m4 | Proposition 4 | critical case $\alpha p=1$: multiscale reparametrization still collapses |
| 42 | B | DG-VI-P7 | VI / m4 | Proposition 7 | uniqueness in Euclidean space, non-uniqueness on spheres |
| 43 | B | DG-VIII-T2.2 | VIII / m8 | Theorem 2.2 | Exact Hausdorff measure, dimension, and Ahlfors regularity |
| 44 | B | DG-I-P3.5 | I / m6 | Proposition 3.5 | A positivity boundary for the scalar fractional heat semigroup |
| 45 | B | DG-II-C5.2 | II / m7 | Corollary 5.2 | Bianchi obstruction |
| 46 | B | DG-VII-C1 | VII / m3 | Corollary 1 | Dimension--order compatibility for Markov resistance metrics |
| 47 | B | DG-V-T3.1 | V / m1 | Theorem 3.1 | Order $0<s<1$: complete positive conductances and Markov property |
| 48 | B | DG-II-P4.2 | II / m7 | Proposition 4.2 | order-\(r^\alpha\) flat holonomy defect |
| 49 | B | DG-II-P4.3 | II / m7 | Proposition 4.3 | magnetic-circle formula and fractional area law |
| 50 | B | DG-I-P4.1 | I / m6 | Proposition 4.1 | Exact product-rule defect |
| 51 | B | DG-III-P6.1 | III / m2 | Proposition 6.1 | Nonzero tangential part for every \(0<\alpha<1\) |
| 52 | B | DG-V-T3.10 | V / m1 | Theorem 3.10 | Cycle-to-circle spectral consistency and its high-frequency obstruction |
| 53 | C | DG-I-P4.2 | I / m6 | Proposition 4.2 | Pathwise Stokes/fundamental-theorem defect and its closed-circle cancellation |
| 54 | C | DG-I-P1.5 | I / m6 | Proposition 1.5 | Naturality, scaling, and uniqueness in the spectral class |
| 55 | C | DG-I-C1.4 | I / m6 | Corollary 1.4 | Fractional Hodge-de Rham operator and index |
| 56 | C | DG-I-P3.3 | I / m6 | Proposition 3.3 | Scalar and top forms on \(S^n\), \(n\ge2\) |
| 57 | C | DG-II-P1.2 | II / m7 | Proposition 1.2 | Volterra well-posedness |
| 58 | C | DG-II-P3.6 | II / m7 | Proposition 3.6 | nonabelian SU(2) concatenation |
| 59 | C | DG-II-P4.1 | II / m7 | Proposition 4.1 | flat abelian holonomy formulas |
| 60 | C | DG-II-P4.4 | II / m7 | Proposition 4.4 | same circle, same interval, different transport |
| 61 | C | DG-II-P6.2 | II / m7 | Proposition 6.2 | orders \(\alpha>1\), brief remark |
| 62 | C | DG-III-P3.1 | III / m2 | Proposition 3.1 | Reparametrization, isometries, scaling, and the classical limit |
| 63 | C | DG-IV-C2 | IV / m5 | Corollary 2 | geometric consequences |
| 64 | C | DG-IV-P4 | IV / m5 | Proposition 4 | antisymmetry and isometry covariance |
| 65 | C | DG-V-P3.5 | V / m1 | Proposition 3.5 | Locality/bandwidth dichotomy |
| 66 | C | DG-V-C3.11 | V / m1 | Corollary 3.11 | Exact fractional kernels on the two basic models |
| 67 | C | DG-VI-C1 | VI / m4 | Corollary 1 | $\alpha p<1$: collapse even without changing the trace |
| 68 | C | DG-VI-P1 | VI / m4 | Proposition 1 | isometry, reversal, homothety and time dilation |
| 69 | C | DG-VI-P2 | VI / m4 | Proposition 2 | exact energy of a constant-speed geodesic segment |
| 70 | C | DG-VI-P3 | VI / m4 | Proposition 3 | exact concentration profile at an endpoint |
| 71 | C | DG-VI-C8 | VI / m4 | Corollary 8 | no parameterization-free nonzero fractional length |
| 72 | C | DG-VII-P1 | VII / m3 | Proposition 1 | capacity formula |
| 73 | C | DG-VII-P5 | VII / m3 | Proposition 5 | Explicit spectral formulas |
| 74 | C | DG-VIII-P2.4 | VIII / m8 | Proposition 2.4 | Pointed tangent cone is a snowflaked Euclidean space |
| 75 | C | DG-VIII-P4.3 | VIII / m8 | Proposition 4.3 | Sharp threshold for the compatible snowflake exponent |
| 76 | C | DG-VIII-P4.4 | VIII / m8 | Proposition 4.4 | Positivity and subordination for $0<s<1$ |
| 77 | C | DG-VIII-T3.6 | VIII / m8 | Theorem 3.6 | Nonlocality, failure of the Leibniz rule, and the absent local gradient |
| 78 | C | DG-VIII-P6.3 | VIII / m8 | Proposition 6.3 | No localization of the snowflake first-order energy |

## Target statements (rank order; quoted excerpts)

**1. DG-I-T1.3 — Theorem 1.3 (Fractional de Rham complex and fractional Hodge theorem)** (Part I, m6, tier A)

> Let \((M,g)\) be closed, connected, oriented, \(n\)-dimensional, and let \(s>0\). 1. (Nilpotence and adjunction) \[ d_{k+1}^{(s)}d_k^{(s)}=0,\qquad \delta_{k-1}^{(s)}\delta_k^{(s)}=0, \qquad (d_k^{(s)})^*=\delta_{k+1}^{(s)} \tag{1.4} \] on the natural domains. 2. (Fractional Hodge Laplacian) On smooth \(k\)-forms, \[ d_{k-1}^{(s)}\delta_k^{(s)}+\delta_{k+1}^{(s)}d_k^{(s)}=\Delta_k^s. \tag{1.5} \] 3. (Identical smooth kernel and image) With \(A_{s,k}\) as in (0.1), \[ \ker d_k^{(s)}=\ker d_k,\qquad \operatorname{im}d_{k-1}^{(s)}=\operatorname{im}d_{k-1}, \qquad \ker\delta_k^{(s)}=\ker\delta_k,\qquad \operatorname{im}\delta_{k+1}^{(s)}=\operatorname{im}\delta_{k+1}, \tag{1.6} \] as subspaces of \(C^\infty\Omega^k(M)\). Consequently \[ H^k(\Om …

**2. DG-II-T6.1 — Theorem 6.1 (sharp threshold)** (Part II, m7, tier A)

> For every \(0<\alpha<1\) and every \(\kappa>0\), the obstructions of Theorems 3.1, 3.3, 3.4, 3.5 and Propositions 3.6, 4.2, 4.3, 4.4 and Theorem 5.1 occur. At \(\alpha=1\) with \(\kappa=1\), all the following hold simultaneously: \[ \begin{aligned} &\text{(composition)} &&U_{0\to t+s}=U_{t\to t+s}\,U_{0\to t} &&\text{for ordinary parallel transport},\\ &\text{gauge} &&U'(t)=g(t)^{-1}U(t)g(0)&&\text{under (1.1)},\\ &\text{parametrization} &&U_{\gamma}=U_{\gamma\circ\varphi}&&\text{for increasing reparametrizations},\\ &\text{metric} &&U(t)^*U(t)=I&&\text{for }A^*=-A,\\ &\text{reversal} &&U_{\gamma^{-1}}(T-t)=U_\gamma(t)U_\gamma(T)^{-1}&&\text{for smooth paths},\\ &\text{flat circles} &&U_{\gamma_r}=1&&\text{when }dA=0\text{ on a simply conne …

**3. DG-III-T5.1 — Theorem 5.1 (Normal/shape spectrum at the unit circle)** (Part III, m2, tier A)

> Consider a real radial perturbation of the unit circle \[ X_\varepsilon(\theta)=(1+\varepsilon h(\theta))e^{i\theta}, \qquad h(\theta)=\cos(m\theta),\quad m=0,1,2,\dots \tag{5.1} \] (up to tangential reparametrization). Let \[ A_X:=(-\Delta_{g_X})^\alpha X,\qquad F(X):=-A_X . \] Then the normal velocity in radial mode \(m\), defined by projecting \(F(X_\varepsilon)\) onto \(e^{i\theta}\), satisfies \[ \operatorname{Re}\!\bigl(F(X_\varepsilon)\overline{e^{i\theta}}\bigr) =-1+\varepsilon\,\mu_m(\alpha)\cos(m\theta)+O(\varepsilon^2), \tag{5.2} \] where the base value \(-1\) is the inward velocity of the unit circle. Equivalently, the first variation is \(\mu_m(\alpha)\cos(m\theta)\), with \[ \boxed{ \begin{aligned} \mu_0(\alpha)&=2\alpha-1,\\ …

**4. DG-VII-T3 — Theorem 3 (Sharp thresholds)** (Part VII, m3, tier A)

> Let $(M,g)$ be closed of dimension $n$, and let $s>n/2$. 1. **(Failure of the triangle inequality for $R_s$.)** If $$s>\frac{n+1}{2}, \tag{4.1}$$ then $R_s$ does **not** satisfy the triangle inequality: for every $x\in M$ and every unit $v\in T_xM$, the three points $$x,\qquad y=\exp_x(\varepsilon v),\qquad z=\exp_x(2\varepsilon v)$$ satisfy, for all sufficiently small $\varepsilon>0$, $$R_s(x,z)>R_s(x,y)+R_s(y,z). \tag{4.2}$$ Thus $R_s$ is not a metric for any $s>(n+1)/2$. For $n=1$ this gives the sharp threshold $s>1$ (Theorem 4 below). 2. **(Rectifiable curves and the length threshold for $\rho_s$.)** - If $\frac n2<s<\frac n2+1$, then $\rho_s$ is locally of snowflake type: $$\rho_s(x,\exp_x v)\sim \sqrt{\kappa_{n,s}}\;d^{\,s-n/2}, \qqua …

**5. DG-V-T3.9 — Theorem 3.9 (Sharp continuum-size threshold at order $s=\frac32$ for cycles)** (Part V, m1, tier A)

> For $N\ge3$ and adjacent vertices of $C_N$, formula (3.19) with $d=1$ simplifies to $$R_s^N(1)=\frac{4^{1-s}}{N}\sum_{j=1}^{N-1}\sin^{2-2s}\!\left(\frac{\pi j}{N}\right). \tag{3.20}$$ Let $R_s^\infty(d):=\lim_{N\to\infty}R_s^{C_N}(d)$ for fixed integer $d\ge1$ whenever the limit exists. Then: 1. If $0<s<\frac32$, the limit exists and $$R_s^\infty(d)=\frac{4^{1-s}}{\pi}\int_0^\pi\frac{\sin^2(dx)}{\sin^{2s}x}\,dx. \tag{3.21}$$ For $d=1$ this evaluates to $$R_s^\infty(1)=\frac{4^{1-s}\sqrt\pi\,\Gamma\!\left(\frac{3-2s}{2}\right)}{\pi\,\Gamma(2-s)}. \tag{3.22}$$ At $s=1$ it equals $1$ (and $R_1^\infty(d)=d$), and as $s\downarrow0$ it tends to $2$ for every $d\ge1$. 2. At the critical order $s=\frac32$, $$R_{3/2}^N(1)=\frac{\log N+\gamma+\log(2/ …

**6. DG-VIII-T3.5 — Theorem 3.5 (The snowflake Laplace operator and its relation to $\Delta_g^s$)** (Part VIII, m8, tier A)

> Let $(M,g)$ be closed connected of dimension $n$, $0<s<1$, $Q=n/s$, and $\mathcal E_s$ as in (3.2)–(3.3). 1. **Associated operator.** There is a unique nonnegative self-adjoint operator $L_{g,s}$ on $L^2(M,\operatorname{Vol}_g)$ such that $$\mathcal E_s(f,h)=\int_M f\,L_{g,s}h\,d\operatorname{Vol}_g \qquad (f\in H^s,\ h\in\operatorname{Dom}L_{g,s}), \tag{3.8}$$ where $$\mathcal E_s(f,h):=\int_M\int_M \frac{(f(x)-f(y))(h(x)-h(y))}{d_g(x,y)^{n+2s}} d\operatorname{Vol}_g(x)d\operatorname{Vol}_g(y). \tag{3.9}$$ Its form domain is $H^s(M,g)$, its kernel consists of constants, and formally $$L_{g,s}f(x) =2\,\mathrm{PV}\!\int_M \frac{f(x)-f(y)}{d_g(x,y)^{n+2s}}\,d\operatorname{Vol}_g(y). \tag{3.10}$$ 2. **Jump kernel in snowflake dimension.** Rela …

**7. DG-IV-T7 — Theorem 7 (exact fractional mean curvature and perimeter of slabs, balls, and cylinders)** (Part IV, m5, tier A)

> For $1\le m\le n$, set $$ C_{n,m,\alpha} :=\pi^{(n-m)/2}\frac{\Gamma\bigl((m+\alpha)/2\bigr)} {\Gamma\bigl((n+\alpha)/2\bigr)}. \tag{4.2} $$ **(a) Slabs in $\mathbb R^n$.** Let $n\ge1$ and $E=R^{n-1}\times(0,L)$. Define the density per unit tangential $(n-1)$-volume. Then $$ P_{\mathrm{slab}}(L) =\frac{2C_{n,1,\alpha}}{\alpha(1-\alpha)}\,L^{1-\alpha}, \qquad H_{\mathrm{slab}}(L) =\frac{2C_{n,1,\alpha}}{\alpha}\,L^{-\alpha}. \tag{4.3} $$ In particular $H_{\mathrm{slab}}(L)>0$ for every $L>0$ and every $0<\alpha<1$. **(b) Balls in $\mathbb R^m$.** Let $B_R^m\subset\mathbb R^m$ be the open Euclidean ball of radius $R>0$. Its nonlocal mean curvature is constant on $\partial B_R^m$ and equals $$ H_{m,\alpha}^{\mathrm{ball}}(R) := \frac{2^{1-\alp …

**8. DG-VI-T6 — Theorem 6 (sharp $\alpha p=1$ threshold, induced metric and existence)** (Part VI, m4, tier A)

> Let $(X,d)$ be a nontrivial geodesic metric space; when existence of minimizers is asserted, assume in addition that $X$ is compact (or proper, with the usual Arzelà–Ascoli compactness in bounded balls). Fix $0<\alpha<1$, $1\le p<\infty$. 1. **Subcritical and critical collapse.** If $\alpha p\le1$, then \[ \rho_{\alpha,p}(x,y)=0,\qquad D_{\alpha,p}(x,y)=0 \qquad\text{for all }x,y\in X. \tag{26} \] 2. **Supercritical coercivity.** If $\alpha p>1$, there is $C_{\alpha,p}>0$ such that every continuous finite-energy curve satisfies \[ d(\gamma(t),\gamma(s))\le C_{\alpha,p}\,|t-s|^{\alpha-1/p}\, \mathcal E_{\alpha,p}(\gamma)^{1/p}. \tag{27} \] In particular, \[ \rho_{\alpha,p}(x,y)\ge C_{\alpha,p}^{-1}d(x,y), \qquad \rho_{\alpha,p}(x,y)\le \left …

**9. DG-II-T5.1 — Theorem 5.1 (no single curvature scaling for \(0<\alpha<1\))** (Part II, m7, tier A)

> Let \(0<\alpha<1\) and fix \(\kappa>0\). Consider arc-length parametrized circles of radius \(r\downarrow0\) in \(\mathbb R^2\). There is no real exponent \(\beta\) such that the normalized holonomy defect \[ r^{-\beta}\bigl(U_{\gamma_r,\alpha,\kappa}-1\bigr) \tag{5.1} \] has both of the following properties: 1. its limit as \(r\downarrow0\) vanishes for every flat connection; 2. its limit is a nonzero scalar proportional to the curvature for the connection \(A_B\) of (4.8) with \(B\ne0\). Indeed, for the flat connection \(A_\lambda=\lambda\,dx\) of Proposition 4.2, \[ U_{\gamma_r}-1\sim \frac{\kappa\lambda}{\Gamma(\alpha)}J_\alpha\,r^\alpha, \qquad J_\alpha\ne0, \tag{5.2} \] so property 1 forces \(\beta<\alpha\) (if \(\beta>\alpha\) the qu …

**10. DG-I-T2.1 — Theorem 2.1 (Locality and rigidity of graded derivations)** (Part I, m6, tier A)

> Let \(M\) be a connected smooth manifold (no metric required). 1. If \(D_\bullet\) satisfies (2.1), then \(D_0(1)=0\) and at every point \(p\), \(D_0\) depends only on the first jet of \(f\) at \(p\). More precisely, there is a smooth bundle map \(A:T^*M\to T^*M\) such that \[ D_0f=A(df)\qquad(f\in C^\infty(M)). \tag{2.2} \] In particular, \(D_0\) is a local first-order differential operator and cannot equal a nonlocal fractional gradient or a nonlocal fractional exterior derivative on functions. 2. If additionally \(D_{k+1}D_k=0\) for all \(k\) and \[ D_0f=df\qquad\text{for every }f\in C^\infty(M), \tag{2.3} \] then \(D_k=d_k\) on all smooth forms. 3. More generally, if the principal symbol of \(D\) is the standard exterior-derivative symb …

**11. DG-VII-T1 — Theorem 1 (Finiteness threshold and the metric $\rho_s$)** (Part VII, m3, tier A)

> Let $(M,g)$ be closed of dimension $n$. 1. For every $s>0$ one has $R_s(x,x)=0$, and the following dichotomy holds for $x\ne y$: $$R_s(x,y)<\infty \iff s>\frac n2;\qquad R_s(x,y)=+\infty \iff 0<s\le \frac n2. \tag{2.1}$$ In particular, if $s\le n/2$, the extended distance is infinite between every two distinct points and gives no metric topology. 2. For $s>n/2$, $R_s$ is symmetric, nonnegative, finite, and $R_s(x,y)=0$ iff $x=y$. Moreover $\rho_s=R_s^{1/2}$ is a genuine metric on $M$. 3. For $s>n/2$ there is a map $x\mapsto u_x\in L^2(M)$, $$u_x:=\sum_{j=1}^{\infty}\lambda_j^{-s/2}\varphi_j(x)\,\varphi_j, \tag{2.2}$$ with $$\langle u_x,u_y\rangle_{L^2}=G_s(x,y),\qquad \|u_x-u_y\|_{L^2}^2=R_s(x,y). \tag{2.3}$$ Thus $\rho_s$ is the restrictio …

**12. DG-VII-T2 — Theorem 2 (Local asymptotics of the fractional resistance)** (Part VII, m3, tier A)

> Fix $s>n/2$ and $x\in M$. Write $v\in T_xM$, $y=\exp_x(v)$, and $d=|v|_g=d_g(x,y)$. 1. **(Snowflake regime)** If $\frac n2<s<\frac n2+1$, set $\beta=s-\frac n2\in(0,1)$. Then, as $v\to0$, $$R_s(x,\exp_x v)=\kappa_{n,s}\,d^{\,2s-n}\bigl(1+o(1)\bigr), \qquad \kappa_{n,s}:=\frac{2\,\Gamma(1-\beta)} {\beta\,4^{\,n/2+\beta}\pi^{n/2}\,\Gamma(n/2+\beta)}>0. \tag{3.1}$$ Equivalently $\kappa_{n,s}=-2\Gamma(n/2-s)/(4^s\pi^{n/2}\Gamma(s))$. 2. **(Critical logarithmic regime)** If $s=\frac n2+1$, then, with $$C_n:=\frac{1}{4^{n/2}\pi^{n/2}\Gamma(n/2+1)}, \tag{3.2a}$$ one has $$R_s(x,\exp_x v)=C_n\,d^{2}\log\frac1d\,\bigl(1+o(1)\bigr). \tag{3.2}$$ 3. **(Quadratic regime)** If $s>\frac n2+1$, there is a smooth positive definite symmetric $2$-tensor field …

**13. DG-VIII-T2.3 — Theorem 2.3 (Unrectifiability, nonexistence of geodesics, non-Riemannianity)** (Part VIII, m8, tier A)

> Let $(M,g)$ be connected Riemannian, $\dim M=n\ge1$, and $0<s<1$. 1. Every curve $\gamma:[a,b]\to M$ of finite $d_s$-length $$L_{d_s}(\gamma):= \sup_{\substack{a=t_0<\cdots<t_N=b\\N\in\mathbb N}} \sum_{j=1}^N d_s(\gamma(t_j),\gamma(t_{j-1}))<\infty \tag{2.8}$$ is constant. Equivalently, every nonconstant continuous curve has infinite $d_s$-length. 2. The induced length metric $$\ell_{d_s}(x,y):=\inf\{L_{d_s}(\gamma):\gamma\ \text{rectifiable from }x\text{ to }y\}$$ satisfies $\ell_{d_s}(x,y)=+\infty$ for $x\ne y$; hence $(M,d_s)$ contains no nonconstant rectifiable curves, no nontrivial geodesics, and is not a length space. 3. No nonempty open subset of $(M,d_s)$ is bi-Lipschitz equivalent to an open subset of any positive-dimensional Riema …

**14. DG-III-T4.1 — Theorem 4.1 (Exact circles, extinction time, and self-similar profile)** (Part III, m2, tier A)

> Let \(0<\alpha\le1\). The circle of initial radius \(R_0>0\), \[ X(0,\theta)=R_0e^{i\theta}, \] evolves under (1.3) as the concentric circle \[ X(t,\theta)=R(t)e^{i\theta}, \qquad R(t)=\bigl(R_0^{2\alpha}-2\alpha t\bigr)^{1/(2\alpha)}, \tag{4.1} \] for \(0\le t\le T_\alpha(R_0)\), where \[ \boxed{\ T_\alpha(R_0)=\frac{R_0^{2\alpha}}{2\alpha}\ }. \tag{4.2} \] The circle collapses to the origin at \(t=T_\alpha(R_0)\), and in rescaled variables \[ \frac{R(t)}{(T_\alpha(R_0)-t)^{1/(2\alpha)}} =(2\alpha)^{1/(2\alpha)} \tag{4.3} \] is constant. Thus the circle is an exact self-similar shrinking solution.

**15. DG-IV-T8 — Theorem 8 (sharp transverse-dimension transition as $\alpha\to1^-$)** (Part IV, m5, tier A)

> Fix $n\ge2$ and $R>0$, and let $\mathcal C_{m,R}=B_R^m\times\mathbb R^{n-m}$ with $1\le m\le n$. Write $$ \Gamma_n^{\!*}:=\frac{\pi^{(n-1)/2}}{\Gamma((n+1)/2)}. \tag{4.11} $$ Then: 1. For $m=1$ (parallel slabs), the unnormalized fractional mean curvature has a finite one-sided limit: $$ \lim_{\alpha\to1^-}H_{n,1,\alpha}^{\mathrm{cyl}}(R) =\frac{\Gamma_n^{\!*}}{R}. \tag{4.12} $$ 2. For $m\ge2$ (genuinely curved cylinders and balls), $H$ diverges like $(1-\alpha)^{-1}$, with $$ \lim_{\alpha\to1^-}(1-\alpha)\,H_{n,m,\alpha}^{\mathrm{cyl}}(R) =(m-1)\frac{\Gamma_n^{\!*}}{R}. \tag{4.13} $$ The classical sum of principal curvatures of $\partial\mathcal C_{m,R}$ is $(m-1)/R$ (zero when $m=1$). Thus the unnormalized boundary integral has a sharp cha …

**16. DG-I-T3.4 — Theorem 3.4 (Fractional McKean-Singer supertrace and sharp trace-class threshold)** (Part I, m6, tier A)

> Let \((M,g)\) be a closed oriented Riemannian \(n\)-manifold and \(s>0\). 1. For every \(t>0\) and \(s>0\), \(e^{-t\Delta_k^s}\) is trace class on \(L^2\Omega^k(M)\), and \[ \sum_{k=0}^n(-1)^k\operatorname{Tr}_{L^2\Omega^k(M)}e^{-t\Delta_k^s} =\chi(M). \tag{3.16} \] 2. The value in (3.16) is independent of \(t>0\), \(s>0\), and the metric (it depends only on the manifold). All nonzero eigenvalues pair between even and odd form degrees under \(D_s=d^{(s)}+\delta^{(s)}\) and cancel in the supertrace. 3. The parameter threshold \(s>0\) is sharp for trace class. With the standard convention \(0^0=1\) on the zero eigenspace, \(e^{-t\Delta^0}=e^{-t}\mathrm{Id}\) is not trace class; for \(s<0\), the nonzero eigenvalues of \(\Delta^s\) tend to \(0\ …

**17. DG-V-T3.3 — Theorem 3.3 (Sharp breakdown above order $1$; classification of complete graphs)** (Part V, m1, tier A)

> Let $G$ be connected with $n\ge2$. 1. Assume $G$ is not complete. Then there exist non-adjacent vertices $u,v$ at graph distance $2$, and: - $(L\log L)_{uv}>0$; - there exists $\delta>0$ such that $(L^s)_{uv}>0$ for every $s\in(1,1+\delta)$; - at $s=2$, $(L^2)_{uv}=c_{uv}$, the number of common neighbours of $u$ and $v$, which is at least $1$. In particular, for $s\in(1,1+\delta)$ and for $s=2$, $L^s$ is not a weighted graph Laplacian: (MP) fails, and $e^{-tL^s}$ has negative entries for small $t>0$. 2. If $G=K_n$ is complete, then for every $s>0$ $$L^s=n^{s-1}L, \tag{3.7}$$ whose off-diagonal entries are $-n^{s-1}<0$ and diagonal entries $n^{s-1}(n-1)>0$. Hence $L^s$ is a complete weighted graph Laplacian, (MP) holds, and $$(e^{-tL^s})_{uv …

**18. DG-IV-T1 — Theorem 1 (sharp local and far-field integrability thresholds)** (Part IV, m5, tier A)

> Let $(M,g)$ be complete Riemannian of dimension $n\ge1$ and let $0<\alpha<1$ initially. **(a) Local boundary threshold.** If $E\subset M$ has $C^{1}$ boundary and $x_0\in\partial E$, then under Fermi coordinates around $x_0$, the cross-boundary part of the double integral in (1.2) near $x_0$ is comparable to $$ \int_0^\varepsilon\int_0^\varepsilon (u+v)^{-1-\alpha}\,\mathrm{d}u\,\mathrm{d}v. \tag{2.1} $$ Consequently this local part converges at a smooth boundary if and only if $\alpha<1$. At $\alpha=1$ it diverges logarithmically; for $\alpha>1$ it diverges like a negative power of the cutoff. **(b) Far-field criterion in a warped model.** Let $n\ge2$ and let the exterior of $M$ be $$ M\simeq (r_0,\infty)\times\mathbb S^{n-1},\qquad g=\mat …

**19. DG-VIII-T6.1 — Theorem 6.1 (Order–dimension dictionary and sharp exponent boundaries)** (Part VIII, m8, tier A)

> For a closed connected Riemannian $n$-manifold $(M,g)$ and $s\in(0,1)$, the following dictionary is exact: | original data | snowflake data | |---|---| | dimension $n$ | Hausdorff dimension $Q=n/s$ | | distance $d_g$ | $d_s=d_g^s$ | | fractional order $s$ | first order in dimension $Q$ | | fractional Sobolev space $H^s(M,g)$ | first-order Slobodeckij space $W^{1,2}(M,d_s,\operatorname{Vol}_g)$ | | energy $[f]_{W^{s,2}}^2$ | $\mathcal E_s(f)$ (identically equal) | | jump kernel $d_g^{-n-2s}$ | $d_s^{-(Q+2)}$ | | Weyl exponent $n/(2s)$ | $Q/2$ | | heat-trace exponent $n/(2s)$ | $Q/2$ | The boundary statements are: 1. **$s>1$:** $d_g^s$ is not a metric; no compatible snowflake metric of the form $d_g^\alpha$ realizes $\Delta_g^s$ as a second-o …

**20. DG-III-C5.2 — Corollary 5.2 (Stability, instability, and the sharp scale threshold)** (Part III, m2, tier A)

> Let \(0<\alpha\le1\). 1. **Nonconstant shape modes.** For every \(m\ge2\), \[ \mu_m(\alpha)=-\frac{(m-1)(m+1)^{2\alpha}+(m+1)(m-1)^{2\alpha}}{2m}<0. \tag{5.10} \] Thus every nonconstant, nontranslation Fourier shape mode is linearly damped at every order \(0<\alpha\le1\). 2. **Translations.** \(\mu_1(\alpha)=0\) for all \(\alpha\), reflecting Euclidean translation invariance. 3. **Scaling mode and sharp threshold.** The constant-radial mode has \[ \mu_0(\alpha)=2\alpha-1 =\begin{cases} <0,&0<\alpha<\tfrac12,\\ =0,&\alpha=\tfrac12,\\ >0,&\tfrac12<\alpha\le1. \end{cases} \tag{5.11} \] Hence \(\alpha=\tfrac12\) is a sharp transition between linear damping and linear growth of uniform-radius perturbations in the unnormalized flow. At \(\alpha=\ …

**21. DG-II-T3.1 — Theorem 3.1 (cocycle obstruction)** (Part II, m7, tier A)

> Let \(0<\alpha<1\), \(\kappa>0\), and let \(a\in\mathbb C\setminus\{0\}\) be a constant connection coefficient along a straight segment in a trivial real or complex line bundle. For \(t,s>0\), let \(U_{\mathrm{dir}}(t+s)\) be the transport obtained by solving (1.5) once on \([0,t+s]\) with coefficient \(a\), and let \(U_{\mathrm{concat}}(t,s)\) be the product obtained by re-anchoring the fractional problem at the junction: \[ U_{\mathrm{concat}}(t,s)=E_\alpha(-\kappa a s^\alpha) E_\alpha(-\kappa a t^\alpha). \] Then, for sufficiently small \(t>0\) with \(s=t\), \[ U_{\mathrm{dir}}(2t)=E_\alpha(-\kappa a(2t)^\alpha) \ne E_\alpha(-\kappa a t^\alpha)^2 =U_{\mathrm{concat}}(t,t). \tag{3.1} \] Hence the Caputo transport is not a path-groupoid re …

**22. DG-VI-T9 — Theorem 9 (affine first variation is nonzero)** (Part VI, m4, tier A)

> Let $u_0(t):=a\,t$ with $a\in\mathbb R^n\setminus\{0\}$. Then $u_0$ is not a stationary point of $\mathcal E_\alpha$ among smooth variations vanishing at the endpoints. More precisely, for every $\eta\in C^\infty([0,1];\mathbb R^n)$ with $\eta(0)=\eta(1)=0$, \[ \left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0} \mathcal E_\alpha(u_0+\varepsilon\eta) =4\int_0^1\langle \eta(t),(\mathcal L_\alpha u_0)(t)\rangle\,dt, \tag{32} \] and for $\eta_0(t):=t(1-t)(t-\tfrac12)a$ one has \[ \left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0} \mathcal E_\alpha(u_0+\varepsilon\eta_0)>0. \tag{33} \] Consequently the minimizer from Theorem 6/Proposition 7 is not the constant-speed affine parametrization.

**23. DG-VIII-T2.1 — Theorem 2.1 (Sharp exponent range for snowflake metrics)** (Part VIII, m8, tier A)

> Let $(M,g)$ be a connected Riemannian manifold of dimension $n\ge1$. 1. For every $0<s\le1$, the function $d_s(x,y)=d_g(x,y)^s$ is a metric on $M$ inducing the same topology as $d_g$. It is complete if and only if $(M,d_g)$ is complete. 2. For $s=1$, $d_1=d_g$. 3. For every $s>1$, $d_g^s$ does **not** satisfy the triangle inequality. Explicitly, if $x,y,z$ lie on a nontrivial geodesic segment with $d_g(x,y)=d_g(y,z)=r>0$ and $d_g(x,z)=2r$, then $$d_g(x,y)^s+d_g(y,z)^s=2r^s<(2r)^s=d_g(x,z)^s. \tag{2.1}$$ On any connected Riemannian manifold with at least two points and positive dimension one can choose such a geodesic segment. 4. For $s=0$, the prescription $d_0(x,x)=0$ and $d_0(x,y)=1$ for $x\ne y$ gives the discrete metric, which changes t …

**24. DG-V-T3.6 — Theorem 3.6 (Fractional matrix–tree theorem and fractional zeta function)** (Part V, m1, tier A)

> Let $G$ be connected with $n$ vertices and $\tau(G)$ spanning trees, and let $s>0$. 1. Every principal cofactor of $L^s$ equals $$\det\bigl((L^s)_{\hat i\,\hat i}\bigr)=n^{s-1}\tau(G)^s \qquad(i\text{ arbitrary}); \tag{3.12}$$ here $(M)_{\hat i\,\hat i}$ denotes the matrix obtained by deleting row $i$ and column $i$ (all cofactors agree by symmetry). 2. If $0<s\le1$, then $n^{s-1}\tau(G)^s$ is the total conductance of spanning trees in the weighted complete graph with conductances $c_s(u,v)=-(L^s)_{uv}$ of (3.1): $$n^{s-1}\tau(G)^s=\sum_{T\text{ spanning tree}}\prod_{\{u,v\}\in T}c_s(u,v). \tag{3.13}$$ 3. For the zeta function (1.5), $$\zeta_{G,s}'(0)=-s\log\bigl(n\tau(G)\bigr),\qquad \det{}' L^s:=e^{-\zeta_{G,s}'(0)}=(n\tau(G))^s. \tag{3.1 …

**25. DG-IV-T10 — Theorem 10 (sign threshold for geodesic balls in $\mathbb S^n$)** (Part IV, m5, tier A)

> Let $n\ge2$ and let $B_r(q)\subset\mathbb S^n$ be a geodesic ball of radius $0<r<\pi$ in the unit round sphere. For $x\in\partial B_r(q)$, the value $H_{\alpha,B_r(q)}(x)$ is independent of $x$ by rotational symmetry, and is given by the absolutely convergent one-dimensional integral $$ H_{\alpha}(r)=\int_0^\pi (\sin t)^{n-1}\,t^{-n-\alpha}\,A_r(t)\,\mathrm dt, \tag{5.1} $$ where, putting $$ c_r(t):=\cot r\,\tan\!\left(\frac t2\right), \tag{5.2} $$ $A_r(t)$ is the signed angular measure on the unit sphere of tangent directions $\omega\in\mathbb S^{n-1}\subset T_x\mathbb S^n$, $$ A_r(t) :=\int_{\mathbb S^{n-1}} \left[ \mathbf 1_{\{\cos\theta(\omega)<c_r(t)\}} -\mathbf 1_{\{\cos\theta(\omega)>c_r(t)\}} \right]\mathrm d\sigma(\omega), \tag{5.3 …

**26. DG-I-T3.1 — Theorem 3.1 (Torus spectrum and exact fractional Hodge decomposition)** (Part I, m6, tier A)

> On \(\mathbb T^n\) (periods \(2\pi\)): 1. For every \(k=0,\dots,n\), \(s>0\), and \(m\in\mathbb Z^n\), \[ \Delta_k^s(e^{im\cdot x}\eta)=|m|^{2s}e^{im\cdot x}\eta, \qquad \eta\in\Lambda^k\mathbb C^n, \tag{3.3} \] where \(|0|^{2s}:=0\). Thus every nonzero eigenvalue \(|m|^{2s}\) has multiplicity \(\binom nk\); the zero eigenvalue has multiplicity \(\binom nk\) (the constant parallel \(k\)-forms). 2. The operator domain is \[ D(\Delta_k^s)=H^{2s}\Omega^k(\mathbb T^n) =\left\{\omega:\ \sum_{m\in\mathbb Z^n}(1+|m|^2)^{2s}\|\omega_m\|^2<\infty\right\}. \tag{3.4} \] 3. For \(m\neq0\), let \(P_{\mathrm{ex},m}^{(k)}\) and \(P_{\mathrm{coex},m}^{(k)}\) be the projections on \(\Lambda^k\mathbb C^n\) onto exact and coexact Fourier fibers, \[ P_{\mathrm …

**27. DG-II-T3.2 — Theorem 3.2 (only constant kernels give a semigroup)** (Part II, m7, tier B)

> Let \(k\in L^1_{\mathrm{loc}}([0,\infty),\mathbb C)\) be of exponential order, let \(a\ne0\), \(\kappa>0\), and let \(u\) be the unique continuous solution of \[ u(t)=1-\kappa a(k*u)(t),\qquad t\ge0, \tag{3.2} \] where \((k*u)(t)=\int_0^t k(t-s)u(s)\,ds\). If \[ u(t+s)=u(t)u(s)\qquad\text{for all }t,s\ge0, \tag{3.3} \] then \(k\) is constant almost everywhere. Conversely, if \(k\equiv c_0\) is constant, then \(u(t)=e^{-\kappa a c_0 t}\) and (3.3) holds.

**28. DG-II-T3.3 — Theorem 3.3 (time-dependent gauge non-covariance)** (Part II, m7, tier B)

> Let \(0<\alpha<1\), \(\kappa>0\), and let \(g(t)=\exp(tX)\) with \(X\in\mathrm{Mat}_d(\mathbb K)\), \(X\ne0\), and \(g(0)=I\). Start with the flat connection coefficient \(A(t)\equiv0\) in a frame along a segment. Its fractional transport is \(U(t)=I\). In the gauge-transformed frame \(e'(t)=e(t)g(t)\), the connection coefficient is \(A'(t)=X\), and the fractional transport matrix is \[ U'_{\mathrm{actual}}(t)=E_\alpha(-\kappa X t^\alpha). \tag{3.6} \] The physical transformation of the original transport matrix would be \[ U'_{\mathrm{phys}}(t)=g(t)^{-1}U(t)g(0)=e^{-tX}. \tag{3.7} \] These agree for all \(t\) if and only if \(X=0\). In particular, for scalar \(X=\lambda\ne0\), \[ E_\alpha(-\kappa\lambda t^\alpha) =1-\frac{\kappa\lambda}{\G …

**29. DG-II-T3.4 — Theorem 3.4 (failure of reparametrization invariance)** (Part II, m7, tier B)

> Let \(0<\alpha<1\), \(\kappa>0\), \(L>0\), and let the trivial line bundle over \(\mathbb R\) carry the connection coefficient \(A_{\lambda}=\lambda\,dx\), \(\lambda\ne0\). For \(c\in(-1,1)\) define the strictly increasing \(C^\infty\) map \[ \varphi_c(t)=t+c\,t(1-t),\qquad 0\le t\le1, \] so \(\varphi_c(0)=0,\varphi_c(1)=1\) and \(\varphi_c'(t)=1+c-2ct>0\). For each \(c\), consider the regular parametrization of the same oriented geometric segment from \(0\) to \(L\): \[ \gamma_{c}(t)=L\varphi_c(t),\qquad 0\le t\le1. \] Let \(U_{\lambda,c}(1)\) be the Caputo transport (1.5) along \(\gamma_c\). Then \(U_{\lambda,c}(1)\) is real-analytic in \(\lambda\) near \(0\), and \[ \left.\frac{\partial}{\partial\lambda}U_{\lambda,c}(1)\right|_{\lambda=0 …

**30. DG-II-T3.5 — Theorem 3.5 (unitarity and reversal)** (Part II, m7, tier B)

> Suppose \(E\) has a positive-definite Hermitian fibre metric and the connection is metric compatible. In an orthonormal frame along a path this means \(A(t)^*=-A(t)\). Let \(0<\alpha<1\), \(\kappa>0\), and assume \(A(t)=X\) is constant with \(X^*=-X\) and \(X\ne0\). Then: 1. **Metric/unitarity failure:** \[ U(t)^*U(t) =I+\left(\frac{2}{\Gamma(2\alpha+1)} -\frac{1}{\Gamma(\alpha+1)^2}\right)\kappa^2t^{2\alpha}X^2 +O(t^{3\alpha})\ne I \tag{3.11} \] for all sufficiently small \(t>0\). 2. **Reversal failure:** Along the reversed path, the coefficient is \(-X\), so \[ U_{\mathrm{rev}}(t)=E_\alpha(+\kappa t^\alpha X),\qquad U_{\mathrm{rev}}(t)U(t) =I+\left(\frac{2}{\Gamma(2\alpha+1)} -\frac{1}{\Gamma(\alpha+1)^2}\right)\kappa^2t^{2\alpha}X^2 +O(t …

**31. DG-VII-T4 — Theorem 4 (Exact circle resistance)** (Part VII, m3, tier B)

> For $s>1/2$ and $\theta\in(0,2\pi]$ set $$R_s(\theta):=\frac{2}{\pi}\sum_{k=1}^{\infty}\frac{1-\cos(k\theta)}{k^{2s}}. \tag{5.1}$$ Then: 1. **(Exact polylogarithm and closed forms.)** $$R_s(\theta)=\frac{2}{\pi}\Bigl[\zeta(2s)-\operatorname{Re}\operatorname{Li}_{2s}(e^{i\theta})\Bigr], \qquad 0<\theta\le2\pi, \tag{5.2}$$ extended by $R_s(2\pi-\theta)=R_s(\theta)$. In particular, $$R_1(\theta)=\theta-\frac{\theta^2}{2\pi},\qquad R_2(\theta)=\frac{\theta^2(2\pi-\theta)^2}{24\pi},\qquad 0\le\theta\le2\pi. \tag{5.3}$$ 2. **(Sharp metric threshold on the circle.)** $R_s$ is a metric on $S^1$ if and only if $$\frac12<s\le1. \tag{5.4}$$ For every $s>1$, there is a triple of points (explicitly $0,\varepsilon,2\varepsilon$ with $\varepsilon>0$ small …

**32. DG-VIII-T4.1 — Theorem 4.1 (Weyl law in snowflake dimension)** (Part VIII, m8, tier B)

> Let $(M,g)$ be closed connected of dimension $n$ and let $s>0$. Define the eigenvalue counting function $$N_s(\Lambda):=\#\{j\ge1:\mu_j^s\le\Lambda\} \qquad(\Lambda>0). \tag{4.1}$$ Then $$N_s(\Lambda)\sim \frac{\omega_n}{(2\pi)^n}\operatorname{Vol}_g(M)\, \Lambda^{\,n/(2s)} =C_W(M)\,\Lambda^{Q/2} \qquad(\Lambda\to\infty), \tag{4.2}$$ where $Q=n/s$ and $C_W(M)=\omega_n(2\pi)^{-n}\operatorname{Vol}_g(M)$. Consequently $$\dim_{\mathrm{spec}}(\Delta_g^s) :=2\lim_{\Lambda\to\infty}\frac{\log N_s(\Lambda)}{\log\Lambda} =\frac ns=Q=\dim_H(M,d_s). \tag{4.3}$$

**33. DG-VIII-T4.2 — Theorem 4.2 (Fractional heat-trace asymptotic)** (Part VIII, m8, tier B)

> Let $(M,g)$ be closed connected of dimension $n$ and $s>0$. Then $$\operatorname{Tr}\!\left(e^{-t\Delta_g^s}\right) :=\sum_{j\ge0}e^{-t\mu_j^s} \sim C_H(M,s)\,t^{-n/(2s)}\qquad(t\downarrow0), \tag{4.5}$$ with $$\begin{aligned} C_H(M,s) &=(2\pi)^{-n}\operatorname{Vol}_g(M) \int_{\mathbb R^n}e^{-|\xi|^{2s}}\,d\xi\\ &=\operatorname{Vol}_g(M)\, \frac{\pi^{n/2}\Gamma(n/(2s))} {s(2\pi)^n\Gamma(n/2)} =C_W(M)\,\Gamma\!\left(1+\frac n{2s}\right). \end{aligned} \tag{4.6}$$

**34. DG-IV-T3 — Theorem 3 (first variation on a Riemannian manifold)** (Part IV, m5, tier B)

> Let $M$ be compact (or let $E$ be varied inside a compact regional domain $\Omega$ away from $\partial\Omega$), let $\partial E$ be $C^{1,1}$ (or $C^2$), and let $\nu$ be the outward unit normal. Let $\varphi\in C_c^2(\partial E)$ and let $E_t$ be the family obtained by pushing $\partial E$ a signed distance $t\varphi$ in the direction $\nu$; positive $\varphi$ expands $E$. Then $$ \left.\frac{d}{dt}\right|_{t=0}P_\alpha(E_t;M) = \int_{\partial E}H_{\alpha,E}(x)\,\varphi(x)\,\mathrm{d}\sigma_g(x), \tag{3.1} $$ where $H_{\alpha,E}$ is given by (1.5).

**35. DG-V-T3.8 — Theorem 3.8 (Fractional resistance is a metric for every $s>0$)** (Part V, m1, tier B)

> Let $G$ be connected and $s>0$. Define $R_s$ by (1.4). Then: 1. $R_s(u,v)>0$ for $u\ne v$, $R_s(u,u)=0$, and $d_s=\sqrt{R_s}$ is a metric on $V$. 2. In fact $d_s$ is Euclidean: the vectors $$\Psi_s(u):=\bigl(\lambda_1^{-s/2}\phi_1(u),\dots,\lambda_{n-1}^{-s/2}\phi_{n-1}(u)\bigr)\in\mathbb R^{n-1} \tag{3.16}$$ satisfy $R_s(u,v)=\|\Psi_s(u)-\Psi_s(v)\|_2^2$. Thus $$R_s(u,v)=\sum_{j=1}^{n-1}\lambda_j^{-s}\bigl(\phi_j(u)-\phi_j(v)\bigr)^2. \tag{3.17}$$ 3. If $0<s\le1$, $R_s$ is the effective resistance of the weighted complete graph with conductances (3.1). This interpretation as an electrical resistance requires positivity of conductances and is lost for $s>1$, but the metric property survives. 4. For all $u\ne v$, $\lim_{s\downarrow0}R_s(u,v) …

**36. DG-I-C2.2 — Corollary 2.2 (Obstruction to Leibniz fractional exterior derivatives)** (Part I, m6, tier B)

> Let \(d^{(s)}\) be any degree-\(+1\) family on a closed manifold with at least one nonconstant smooth function. 1. No family satisfying the exact graded Leibniz rule (2.1) can be an elliptic pseudodifferential operator of positive noninteger order \(s\), nor an order-zero nonlocal Calderón-type projection, unless its action on functions is the local first-order operator (2.2). 2. If \(d^{(s)}\) is elliptic with the standard first-order symbol on functions and \((d^{(s)})^2=0\), then \(d^{(s)}=d\); in particular the spectral family of Definition 1.2 can satisfy the exact graded Leibniz rule only for \(s=1\) (and indeed \(d^{(1)}=d\)). 3. The obstruction is not repaired by imposing only \(d^2=0\): the spectral family \(d^{(s)}\) in (1.2) is n …

**37. DG-I-T3.2 — Theorem 3.2 (Fractional Hodge spectrum on the round 2-sphere)** (Part I, m6, tier B)

> Let \(S_R^2\) have radius \(R>0\), and let \(s>0\). 1. On functions (\(k=0\)) and on top forms (\(k=2\), via the Hodge star): \[ \Delta_0^s \text{ eigenvalues:}\quad 0\ \text{(multiplicity 1)},\qquad \left(\frac{\ell(\ell+1)}{R^2}\right)^s \ \text{(multiplicity \(2\ell+1\))},\quad \ell\ge1. \tag{3.11} \] 2. On 1-forms (\(k=1\)): there is no zero mode, and for every \(\ell\ge1\), \[ \Delta_1^s \text{ eigenvalues:}\quad \left(\frac{\ell(\ell+1)}{R^2}\right)^s, \qquad\text{multiplicity }2(2\ell+1). \tag{3.12} \] 3. Harmonic dimensions: \[ b_0(S^2)=1,\qquad b_1(S^2)=0,\qquad b_2(S^2)=1. \tag{3.13} \] 4. The supertrace of the fractional heat kernel is exactly \[ \sum_{k=0}^2(-1)^k\operatorname{Tr}e^{-t\Delta_k^s}=2 \qquad(t>0,\ s>0), \tag{3.14} …

**38. DG-III-C4.2 — Corollary 4.2 (Extinction-time sensitivity and the \(\alpha=\tfrac12\) transition)** (Part III, m2, tier B)

> For the family of circles (4.1), \[ \frac{\partial R(t;R_0)}{\partial R_0} =\left(\frac{R(t)}{R_0}\right)^{1-2\alpha}. \tag{4.5} \] As \(t\uparrow T_\alpha(R_0)\), so \(R(t)\downarrow0\): \[ \frac{\partial R(t;R_0)}{\partial R_0} \longrightarrow \begin{cases} 0,&0<\alpha<\tfrac12,\\ 1,&\alpha=\tfrac12,\\ +\infty,&\tfrac12<\alpha\le1. \end{cases} \tag{4.6} \] Thus \(\alpha=\tfrac12\) is the unique order at which an infinitesimal change of initial radius has neither vanishing nor exploding absolute effect at fixed time near collapse. This is the same threshold that appears in the linearized scaling mode below.

**39. DG-IV-C5 — Corollary 5 (exact reflection-minimal examples and topology dependence)** (Part IV, m5, tier B)

> 1. **Equatorial spheres in $\mathbb S^n$.** Let $E=\{x\in\mathbb S^n:x_{n+1}>0\}$. Reflection in the equator swaps $E$ and its complement and fixes the equator pointwise. Hence $$ H_{\alpha,E}\equiv0\quad\text{on }\mathbb S^{n-1}=\{x_{n+1}=0\}. \tag{3.4} $$ 2. **Half-slabs on a flat torus.** Let $\mathbb T_L^n=(\mathbb R/L\mathbb Z)^n$ with flat metric and let $$ E=\{x\in\mathbb T_L^n:0<x_n<L/2\}. \tag{3.5} $$ The map $x_n\mapsto -x_n\pmod L$ is an isometry, swaps $E$ and $\mathbb T_L^n\setminus E$, and fixes both boundary components $x_n=0$ and $x_n=L/2$ pointwise. Therefore $$ H_{\alpha,E}\equiv0\quad\text{on both boundary tori }\{x_n=0\}\cup\{x_n=L/2\}. \tag{3.6} $$ 3. **Half-slabs on a flat product cylinder.** The same conclusion holds …

**40. DG-IV-C9 — Corollary 9 (topological sign reversal)** (Part IV, m5, tier B)

> For every $n\ge1$, $L>0$, and $0<\alpha<1$: - In $\mathbb R^n$, the slab $E=R^{n-1}\times(0,L)$ has $H_{\alpha,E}>0$ on both faces by (4.3). - On the flat torus $\mathbb T_L^n$ (or on the flat cylinder $\mathbb S^1_L\times\mathbb R^{n-1}$), the half-slab $E=\{0<x_n<L/2\}$ has $H_{\alpha,E}=0$ on both faces by Corollary 5. Both sets have boundary components that are locally isometric totally geodesic hyperplanes, with classical mean curvature zero. The difference is entirely caused by the global identification $x_n\sim x_n+L$, which turns translation by $L/2$ into an isometry exchanging the two phases. This is an explicit counterexample to any claim that a "flat boundary forces zero fractional mean curvature" or that the local second fundame …

**41. DG-VI-P4 — Proposition 4 (critical case $\alpha p=1$: multiscale reparametrization still collapses)** (Part VI, m4, tier B)

> Assume $\alpha p=1$. Then $p=1/\alpha>1$. For every nontrivial geodesic space with points $x\ne y$ and $L=d(x,y)$, \[ \rho_{\alpha,p}(x,y)=0 \tag{16} \] still holds: there are continuous monotone reparametrizations of the same geodesic segment whose energy tends to $0$.

**42. DG-VI-P7 — Proposition 7 (uniqueness in Euclidean space, non-uniqueness on spheres)** (Part VI, m4, tier B)

> Assume $\alpha p>1$, $p>1$. 1. If $X$ is a Euclidean space, or more generally a finite-dimensional normed vector space with strictly convex norm, then for every $x,y$ the minimizer of $\mathcal E_{\alpha,p}$ in $\mathcal A_{\alpha,p}(x,y)$ is **unique**. (Uniqueness can fail in a general normed space; see the note after the proof.) 2. On the round circle $S^1_R$, for antipodal points $x,-x$ the minimizer is **not unique** (at least two distinct minimizing curves exist).

**43. DG-VIII-T2.2 — Theorem 2.2 (Exact Hausdorff measure, dimension, and Ahlfors regularity)** (Part VIII, m8, tier B)

> Let $(X,d)$ be any metric space, $0<s<1$, and $q\ge0$. Then for every subset $E\subset X$, $$H^q_{d^s}(E)=H^{sq}_d(E). \tag{2.3}$$ In particular, if $(M,g)$ is an $n$-dimensional Riemannian manifold, then for $Q=n/s$: $$\dim_H(M,d_s)=\frac ns=Q,\qquad H^Q_{d_s}(E)=H^n_{d_g}(E) =\frac{2^n}{\omega_n}\operatorname{Vol}_g(E) \tag{2.4}$$ for every Borel set $E\subset M$ (with the right-hand side finite or infinite as the case may be). If moreover $M$ is closed and connected, then $\mu:=\operatorname{Vol}_g$ is $Q$-Ahlfors regular with respect to $d_s$: there is $C\ge1$ such that $$C^{-1}r^Q\le \operatorname{Vol}_g\big(B_{d_s}(x,r)\big)\le C r^Q \qquad (0<r\le\operatorname{diam}_{d_s}(M),\ x\in M). \tag{2.5}$$ For small $r$, uniformly in $x$, $$\ …

**44. DG-I-P3.5 — Proposition 3.5 (A positivity boundary for the scalar fractional heat semigroup)** (Part I, m6, tier B)

> Let \(M\) be a closed connected Riemannian manifold and consider the scalar fractional Laplacian \((-\Delta_0)^s=\Delta_0^s\) on functions. 1. For \(0<s\le1\) and every \(t>0\), the heat semigroup \(e^{-t\Delta_0^s}\) has a nonnegative integral kernel with respect to \(d\mathrm{vol}_g\). In particular it is positivity preserving. 2. On \(S^1=\mathbb R/2\pi\mathbb Z\), for \(s=2\) and \(t=1/10\), the kernel at distance \(\pi\) is strictly negative: \[ K_{2}(t,\pi)=\sum_{m\in\mathbb Z}e^{-t m^4}e^{im\pi} =1+2\sum_{m=1}^{\infty}(-1)^m e^{-t m^4}<0. \tag{3.17} \] More generally, for every \(s\ge2\), setting \(t_s=3\cdot2^{-2s}\) gives \(K_s(t_s,\pi)<0\).

**45. DG-II-C5.2 — Corollary 5.2 (Bianchi obstruction)** (Part II, m7, tier B)

> For \(0<\alpha<1\), there is no extraction of a local curvature \(2\)-form \(F_\alpha\) from the Caputo transport \(U_{\gamma,\alpha,\kappa}\) by a single loop-size normalization that (i) assigns zero to flat connections and (ii) recovers the ordinary curvature of a constant-curvature \(U(1)\) connection. Without such a tensor \(F_\alpha\), neither the equation \(d_A F_\alpha=0\) nor a fractional Bianchi identity for it is a well-defined geometric identity. Any ad hoc convention must either give a nonzero "curvature" to flat connections (for \(\beta\le\alpha\)) or diverge on flat connections while recovering curved ones (for \(\beta=\alpha+1\)). *Remark.* This does not rule out that a modified construction involving, for example, the ordina …

**46. DG-VII-C1 — Corollary 1 (Dimension--order compatibility for Markov resistance metrics)** (Part VII, m3, tier B)

> In the classical subordination range $0<s\le1$, $L^s$ is the generator of the symmetric subordinate Brownian motion and its Green operator yields a Dirichlet-form resistance metric. For $s>1$ the spectral power is not a Dirichlet-form operator: complete monotonicity of $\lambda\mapsto e^{-t\lambda^s}$ fails (indeed near $\lambda=0$ its second derivative is negative for $s>1$), so by the Bernstein/Markov functional-calculus characterization $e^{-tL^s}$ is not a subordinate Markov semigroup; on $S^1$ this is also visible from the negative values of its Fourier kernel $K_{t,s}(\theta)=\frac1{2\pi}[1+2\sum_{k\ge1}e^{-tk^{2s}}\cos(k\theta)]$. Combining the range $0<s\le1$ with the pointwise finiteness condition $s>n/2$ gives a nonempty simultane …

**47. DG-V-T3.1 — Theorem 3.1 (Order $0<s<1$: complete positive conductances and Markov property)** (Part V, m1, tier B)

> Let $G$ be connected with $n\ge2$. 1. For every $0<s<1$, $L^s$ is a complete strictly positive weighted graph Laplacian: for all $u\ne v$, $$(L^s)_{uv}<0, \qquad c_s(u,v):=-(L^s)_{uv}=\frac{\sin(\pi s)}{\pi}\int_0^\infty t^s (L+tI)^{-1}_{uv}\,dt>0. \tag{3.1}$$ 2. Consequently $e^{-tL^s}$ is a positivity-preserving Markov semigroup for all $t\ge0$, and (MP) holds: $$f(v)=\max_{w\in V}f(w)\quad\Longrightarrow\quad (L^s f)(v)\ge0. \tag{3.2}$$ 3. For $s=1$, $L^1=L$ is the ordinary nearest-neighbour Laplacian: off-diagonal entries are $-1$ on edges and $0$ on non-edges; (MP) and (SP) hold; if $G$ is not complete, the support of $L$ is not complete.

**48. DG-II-P4.2 — Proposition 4.2 (order-\(r^\alpha\) flat holonomy defect)** (Part II, m7, tier B)

> Work on \(M=\mathbb R^2\) with its Euclidean metric and the trivial complex line bundle with connection \[ A_\lambda=\lambda\,dx,\qquad \lambda\in\mathbb R\setminus\{0\}. \tag{4.3} \] Its curvature is zero. Let \(\gamma_r\) be the circle of radius \(r>0\), centred at the origin, oriented counterclockwise and parametrized by arc length \(s\in[0,2\pi r]\): \[ \gamma_r(s)=\bigl(r\cos(s/r),\,r\sin(s/r)\bigr). \tag{4.4} \] Then for \(0<\alpha<1\), with \(J_\alpha\) defined below, one has \(J_\alpha<0\), and as \(r\downarrow0\), \[ U_{\gamma_r,\alpha,\kappa}(2\pi r) =1+\frac{\kappa\lambda}{\Gamma(\alpha)}J_\alpha\,r^\alpha +O(r^{2\alpha}), \qquad J_\alpha=\int_0^{2\pi}(2\pi-\tau)^{\alpha-1}\sin\tau\,d\tau<0. \tag{4.5} \] In particular, for every …

**49. DG-II-P4.3 — Proposition 4.3 (magnetic-circle formula and fractional area law)** (Part II, m7, tier B)

> On \(M=\mathbb R^2\) with trivial complex line bundle, take the \(U(1)\) connection \[ A_B=\frac B2\,(-y\,dx+x\,dy),\qquad B\in\mathbb R\setminus\{0\}, \tag{4.8} \] with curvature \(F=dA_B=B\,dx\wedge dy\). Let \(\gamma_r\) be the counterclockwise circle of radius \(r\) parametrized by arc length \(s\in[0,2\pi r]\). Then the pullback coefficient is constant, \[ A_B(\dot\gamma_r)=\frac B2\left(-y\frac{dx}{ds}+x\frac{dy}{ds}\right) =\frac{Br}{2}, \tag{4.9} \] and hence, exactly, \[ U_{\gamma_r,\alpha,\kappa}(2\pi r) =E_\alpha\!\left(-\kappa\,\frac{Br}{2}(2\pi r)^\alpha\right) =E_\alpha\!\left(-\kappa B\,2^{\alpha-1}\pi^\alpha r^{\alpha+1}\right). \tag{4.10} \] In particular, as \(r\downarrow0\), \[ U_{\gamma_r,\alpha,\kappa}(2\pi r) =1-\frac{ …

**50. DG-I-P4.1 — Proposition 4.1 (Exact product-rule defect)** (Part I, m6, tier B)

> For every \(s>0\), \[ d^{(s)}(\cos^2 x)-2\cos x\,d^{(s)}(\cos x) =\bigl(1-2^{s-1}\bigr)\sin(2x)\,dx, \tag{4.3} \] where we identify the 1-form coefficient with its \(dx\) component. Hence the product rule fails for every \(s\ne1\), with an explicit nonzero defect; at \(s=1\) it vanishes and \(d^{(1)}=d\).

**51. DG-III-P6.1 — Proposition 6.1 (Nonzero tangential part for every \(0<\alpha<1\))** (Part III, m2, tier B)

> For \(\varepsilon\) small, let \[ X_\varepsilon(\theta)=\bigl(1+\varepsilon\cos 2\theta\bigr)e^{i\theta}, \tag{6.1} \] and let \[ A_\varepsilon:=(-\Delta_{g_{X_\varepsilon}})^\alpha X_\varepsilon,\qquad T_\varepsilon:=\frac{\partial_\theta X_\varepsilon} {|\partial_\theta X_\varepsilon|}. \tag{6.2} \] Then the tangential component of \(A_\varepsilon\) along the unit tangent has the first-order expansion \[ \boxed{ \langle A_\varepsilon,T_\varepsilon\rangle =\varepsilon\,\frac{3^{2\alpha}-9}{4}\,\sin(2\theta)+O(\varepsilon^2). } \tag{6.3} \] Consequently this first-order tangential component vanishes identically if and only if \[ 3^{2\alpha}=9 \iff \alpha=1 \tag{6.4} \] (for real \(\alpha>0\)). In particular, for every \(0<\alpha<1\), the ra …

**52. DG-V-T3.10 — Theorem 3.10 (Cycle-to-circle spectral consistency and its high-frequency obstruction)** (Part V, m1, tier B)

> Let $1\le k<N/2$ and identify vertex $j$ with $x_j=j/N\in\mathbb T$. The scaled operator $\mathcal L_N=N^2L_{C_N}$ has eigenvalues $N^2\lambda_{N,k}$, so its fractional power has eigenvalues $$\mu_{N,s}(k):=\bigl[N^2\lambda_{N,k}\bigr]^s =\left[4N^2\sin^2\!\left(\frac{\pi k}{N}\right)\right]^s. \tag{3.26}$$ For fixed $k$ and $N\to\infty$, $$\frac{\mu_{N,s}(k)}{(2\pi k)^{2s}} =\left(\frac{\sin(\pi k/N)}{\pi k/N}\right)^{2s} =1-\frac{s}{3}\left(\frac{\pi k}{N}\right)^2+O(N^{-4}), \tag{3.27}$$ while the continuum periodic fractional Laplacian has eigenvalue $(2\pi k)^{2s}$ on $e^{2\pi ikx}$. At high grid frequency $k_N=\lfloor N/4\rfloor$ (for $N$ divisible by $4$, $k_N=N/4$), $$\lim_{N\to\infty}\frac{\mu_{N,s}(N/4)}{(2\pi (N/4))^{2s}} =\left( …

**53. DG-I-P4.2 — Proposition 4.2 (Pathwise Stokes/fundamental-theorem defect and its closed-circle cancellation)** (Part I, m6, tier C)

> Let \(s>0\) and \(f(x)=\cos 2x\) on the arc \([0,\pi/2]\subset\mathbb R/2\pi\mathbb Z\). Then \[ \int_0^{\pi/2} d^{(s)}f =-2^s,\qquad f(\pi/2)-f(0)=-2, \tag{4.4} \] so \[ \int_0^{\pi/2}d^{(s)}f-\bigl(f(\pi/2)-f(0)\bigr)=2-2^s, \tag{4.5} \] which vanishes iff \(s=1\). On the other hand, for every \(s>0\) and every periodic smooth function, \[ \int_0^{2\pi}d^{(s)}f=0, \tag{4.6} \] because \(d^{(s)}f=\partial_x(A_s f)\) is the derivative of a periodic smooth function.

**54. DG-I-P1.5 — Proposition 1.5 (Naturality, scaling, and uniqueness in the spectral class)** (Part I, m6, tier C)

> 1. If \(F:(M,g)\to(N,h)\) is an isometry, then \(F^*\Delta_{\bullet,h}=\Delta_{\bullet,g}F^*\), hence \(F^*d^{(s)}_h=d^{(s)}_gF^*\) and \(F^*\delta^{(s)}_h=\delta^{(s)}_gF^*\). Thus the construction is \(O(g)\)-natural, and on homogeneous spaces it commutes with all isometries. 2. Under a constant rescaling \(g'=c^2g\) (\(c>0\)), \[ \Delta'_{k}=c^{-2}\Delta_k,\qquad A'_{s,k}=c^{-(s-1)}A_{s,k},\qquad d'^{(s)}=c^{-(s-1)}d^{(s)}=c^{1-s}d^{(s)}. \tag{1.13} \] In particular the metric-independent unnormalized operator occurs only at \(s=1\). 3. Suppose \(B_k\) is a degree-preserving family of positive self-adjoint spectral multipliers commuting with \(d\) and \(\delta\), invertible on \(\mathcal H^{k,\perp}\) and annihilating \(\mathcal H^k\), a …

**55. DG-I-C1.4 — Corollary 1.4 (Fractional Hodge-de Rham operator and index)** (Part I, m6, tier C)

> Let \(s>0\) and define \[ D_s:=d^{(s)}+\delta^{(s)}=(d+\delta)A_s=A_s(d+\delta) \] on the total graded space \(\Omega^\bullet(M)\). Then \(D_s\) is essentially self-adjoint, elliptic of order \(s\), and \[ D_s^2=\Delta_\bullet^s \] (degreewise \(\Delta_k^s\)). Its kernel is \(\mathcal H^\bullet(M)\), and the spectrum is symmetric about \(0\): every nonzero eigenvalue of \(D_s\) has the form \(\pm\lambda^{s/2}\), where \(\lambda>0\) is an eigenvalue of \(\Delta_\bullet\). Let \(D_s^+:\Omega^{\mathrm{even}}(M)\to\Omega^{\mathrm{odd}}(M)\). Then \[ \operatorname{Ind}(D_s^+)=\dim\ker D_s^+|_{even}-\dim\ker D_s^+|_{odd} =\sum_{k=0}^n(-1)^k b_k(M)=\chi(M). \tag{1.12} \]

**56. DG-I-P3.3 — Proposition 3.3 (Scalar and top forms on \(S^n\), \(n\ge2\))** (Part I, m6, tier C)

> On the round \(n\)-sphere \(S_R^n\) of radius \(R\), for \(s>0\), the degree-0 and degree-\(n\) fractional Hodge Laplacians have spectrum \[ 0\quad\text{(multiplicity 1)},\qquad \left(\frac{\ell(\ell+n-1)}{R^2}\right)^s \quad\text{with multiplicity}\quad m_{n,\ell}=\frac{(2\ell+n-1)(\ell+n-2)!}{\ell!\,(n-1)!}, \quad \ell\ge1. \tag{3.15} \] For \(n=2\), \(m_{2,\ell}=2\ell+1\), recovering the scalar part of Theorem 3.2.

**57. DG-II-P1.2 — Proposition 1.2 (Volterra well-posedness)** (Part II, m7, tier C)

> Let \(0<\alpha<1\), \(\kappa>0\), \(A\in L^\infty([0,T];\mathrm{Mat}_d(\mathbb K))\) and \(M=\|A\|_{L^\infty([0,T])}\). Then (1.6) has a unique solution \(U\in C([0,T];\mathrm{Mat}_d(\mathbb K))\). It is given by the uniformly convergent Picard series \[ U(t)=I+\sum_{n=1}^{\infty}(-\kappa)^n \int_{0\le s_n\le\cdots\le s_1\le t} \prod_{j=1}^{n}\frac{(s_{j-1}-s_j)^{\alpha-1}}{\Gamma(\alpha)} A(s_1)\cdots A(s_n)\,ds_n\cdots ds_1, \tag{1.7} \] where \(s_0=t\), and satisfies the bound \[ \|U(t)\|\le \sum_{n=0}^{\infty}\frac{(\kappa M t^\alpha)^n}{\Gamma(n\alpha+1)}. \tag{1.8} \] In all the smooth or piecewise-constant cases used below, \(U\) is absolutely continuous on compact subintervals of \((0,T]\), and then it solves the Caputo problem (1.5 …

**58. DG-II-P3.6 — Proposition 3.6 (nonabelian SU(2) concatenation)** (Part II, m7, tier C)

> Let \(X,Y\in\mathfrak{su}(2)\) with \(X\ne0\) and \(XY\ne YX\); for example, with the Pauli matrices \(\sigma_1,\sigma_3\), take \(X=i\theta\sigma_3\), \(Y=i\theta\sigma_1\). Along \([0,1]\) let the pullback connection coefficient be \(A(t)=\lambda X\) on \((0,1/2]\) and \(A(t)=\lambda Y\) on \((1/2,1]\), with \(\lambda\in\mathbb R\). Let \(U_\lambda(1)\) be the direct solution of (1.5) on \([0,1]\), and let \[ U_{\lambda,\mathrm{concat}} =E_\alpha(-\kappa\lambda 2^{-\alpha}Y)\, E_\alpha(-\kappa\lambda 2^{-\alpha}X) \] be the re-anchored concatenation of the two half-interval transports. Then \[ \left.\frac{\partial}{\partial\lambda} \bigl(U_\lambda(1)-U_{\lambda,\mathrm{concat}}\bigr) \right|_{\lambda=0} =-\frac{\kappa}{\Gamma(\alpha+1)} \ …

**59. DG-II-P4.1 — Proposition 4.1 (flat abelian holonomy formulas)** (Part II, m7, tier C)

> 1. Let \(S^1=\mathbb R/\mathbb Z\) and let \(a\in\mathbb C\). On the trivial complex line bundle over \(S^1\) take the connection \(a\,dt\) in the global coordinate \(t\bmod1\). For one traversal \(\gamma(t)=t\), \(0\le t\le1\), the transport coefficient is constant \(A(t)=a\), and \[ U_{\alpha,\kappa}=E_\alpha(-\kappa a). \tag{4.1} \] For \(\alpha=1,\kappa=1\) this is the ordinary holonomy \(e^{-a}\). 2. Let \(T^2_{L_1,L_2}=\mathbb R^2/(L_1\mathbb Z\times L_2\mathbb Z)\) and let \(A=a_1dx_1+a_2dx_2\) be a constant closed \(1\)-form. Along the geodesic loop \(\gamma_{m,n}(t)=(mL_1t,nL_2t)\), \(0\le t\le1\), with \((m,n)\in\mathbb Z^2\setminus\{(0,0)\}\), \[ U_{\alpha,\kappa}(\gamma_{m,n}) =E_\alpha\!\left(-\kappa(ma_1L_1+na_2L_2)\right). \t …

**60. DG-II-P4.4 — Proposition 4.4 (same circle, same interval, different transport)** (Part II, m7, tier C)

> Let \(A_B\) be as in (4.8), let \(r>0\), and let \(c\in(-1,1)\). Define the regular counterclockwise parametrization of the circle of radius \(r\) on \(0\le t\le1\) by \[ \theta_c(t)=2\pi\bigl(t+c\,t(1-t)\bigr),\qquad \gamma_{r,c}(t)=r(\cos\theta_c(t),\sin\theta_c(t)). \tag{4.12} \] Let \(U_{r,c}(1)\) denote the Caputo transport along \(\gamma_{r,c}\) on \([0,1]\), with coefficient \(A_{r,c}(t)=A_B(\dot\gamma_{r,c}(t))\). Then \[ U_{r,c}(1) =1-\frac{\kappa B\pi r^2}{\Gamma(\alpha+1)} \left(1+c\,\frac{\alpha-1}{\alpha+1}\right) +O(r^4). \tag{4.13} \] Hence, for any \(c_1\ne c_2\in(-1,1)\) and all sufficiently small \(r>0\), \[ U_{r,c_1}(1)\ne U_{r,c_2}(1). \tag{4.14} \] All parametrizations in (4.12) are regular (\(\theta_c'(t)>0\) for \(|c| …

**61. DG-II-P6.2 — Proposition 6.2 (orders \(\alpha>1\), brief remark)** (Part II, m7, tier C)

> Suppose \(1<\alpha<2\), \(\kappa>0\), and one adds the frequently used zero initial derivative \(U'(0)=0\) to the Caputo problem \({}^C D_{0+}^{\alpha}U=-\kappa A(t)U\). For constant coefficient \(A(t)=A_0\), the solution of the resulting Volterra problem is again \(E_\alpha(-\kappa A_0t^\alpha)\). The same near-zero expansion shows that it cannot satisfy the cocycle law in \(t\) for any \(A_0\ne0\): an exponential \(e^{ct}\) has a linear term unless \(c=0\), while \(E_\alpha(-\kappa A_0t^\alpha)=I-\kappa A_0t^\alpha/\Gamma(\alpha+1)+O(t^{2\alpha})\) has no linear term and has a nonzero term of order \(t^\alpha\). Thus the threshold \(\alpha=1\) is not repaired by the standard zero second initial datum. A general analysis of nonzero \(U'(0) …

**62. DG-III-P3.1 — Proposition 3.1 (Reparametrization, isometries, scaling, and the classical limit)** (Part III, m2, tier C)

> Let \(X\) be a smooth regular curve and \(0<\alpha\le1\). 1. **Reparametrization covariance.** If \(\varphi:\mathbb T\to\mathbb T\) is an orientation-preserving smooth diffeomorphism and \(X_\varphi=X\circ\varphi\), then \[ (-\Delta_{g_{X_\varphi}})^\alpha(X_\varphi) =\bigl((-\Delta_{g_X})^\alpha X\bigr)\circ\varphi . \tag{3.1} \] Hence (1.3) depends only on the evolving immersed curve, up to the transported parameter. 2. **Euclidean isometries.** For \(Q\in O(2)\) and \(a\in\mathbb R^2\), \[ (-\Delta_{g_{QX+a}})^\alpha(QX+a) =Q\,(-\Delta_{g_X})^\alpha X . \tag{3.2} \] 3. **Scaling.** For \(\lambda>0\), if \(X(t)\) solves (1.3), then \[ \widetilde X(t,\theta):=\lambda X(\lambda^{-2\alpha}t,\theta) \tag{3.3} \] also solves (1.3). Equivalentl …

**63. DG-IV-C2 — Corollary 2 (geometric consequences)** (Part IV, m5, tier C)

> 1. **Euclidean space.** For $\psi(r)=r$, $\beta=n<n+\alpha$ for every $\alpha>0$. Thus every smooth bounded set in $\mathbb R^n$ has finite $P_\alpha$, for every $0<\alpha<1$, as in the classical fractional-perimeter setting. 2. **Compact manifolds.** On compact $(\mathbb S^n,g)$ or any flat torus, there is no far-field tail, so a $C^2$ boundary has finite $P_\alpha$ exactly for $0<\alpha<1$. 3. **Hyperbolic space (complete obstruction).** On $\mathbb H^n$ ($n\ge2$) with curvature $-\kappa^2$, $\psi(r)=\kappa^{-1}\sinh(\kappa r)$ grows exponentially. Hence $$ \int_{2R}^\infty \psi(r)^{n-1}r^{-n-\alpha}\,\mathrm{d}r \asymp\int_{2R}^\infty e^{(n-1)\kappa r}r^{-n-\alpha}\,\mathrm{d}r=\infty $$ for **every** $\alpha\in(0,1)$ and every $n\ge2$. …

**64. DG-IV-P4 — Proposition 4 (antisymmetry and isometry covariance)** (Part IV, m5, tier C)

> Wherever the quantities are defined: 1. $P_\alpha(M\setminus E;M)=P_\alpha(E;M)$. 2. $H_{\alpha,M\setminus E}(x)=-H_{\alpha,E}(x)$ for $x\in\partial E$. 3. If $\Phi\in\operatorname{Isom}(M,g)$, then $$ P_\alpha(\Phi E;M)=P_\alpha(E;M),\qquad H_{\alpha,\Phi E}(\Phi x)=H_{\alpha,E}(x). \tag{3.3} $$ 4. If an isometry $\Phi$ maps $E$ to $M\setminus E$ and fixes a point $x\in\partial E$, then $H_{\alpha,E}(x)=0$.

**65. DG-V-P3.5 — Proposition 3.5 (Locality/bandwidth dichotomy)** (Part V, m1, tier C)

> Let $G$ be connected. 1. If $0<s<1$, then $(L^s)_{uv}<0$ for every pair $u\ne v$; the fractional Laplacian is **dense (complete)**, i.e. has infinite propagation range. 2. For $s=1$, off-diagonal support is exactly the edge set (nearest-neighbour propagation). 3. For every integer $k\ge1$, $$(L^k)_{uv}=0\qquad\text{whenever }\operatorname{dist}_G(u,v)>k. \tag{3.11}$$ Thus integer-order graph fractional Laplacians are banded with finite propagation radius at most $k$.

**66. DG-V-C3.11 — Corollary 3.11 (Exact fractional kernels on the two basic models)** (Part V, m1, tier C)

> 1. For $K_n$ and all $s,t>0$ the heat kernel is (3.8). 2. For $C_N$ and all $s,t>0$, $$(e^{-tL_{C_N}^s})_{uv} =\frac1N\sum_{k=0}^{N-1}e^{-t(4\sin^2(\pi k/N))^s}e^{2\pi i k(u-v)/N}. \tag{3.29}$$ In particular all row sums are $1$. For $N\ge4$ and $s>1$ sufficiently close to $1$, (3.29) has negative off-diagonal entries for small $t$ (Theorem 3.3 applied to the distance-$2$ pair). For $N=3$, the cycle $C_3=K_3$ is complete, so $L^s=3^{s-1}L$ remains a Markov generator for every $s>0$; no negative entry occurs. Formula (3.29) follows directly from the spectral decomposition (1.6) and the definition of $L^s$. ---

**67. DG-VI-C1 — Corollary 1 ($\alpha p<1$: collapse even without changing the trace)** (Part VI, m4, tier C)

> If $\alpha p<1$, then the exponent $1-\alpha p$ is positive in (12). Hence \[ \lim_{\delta\downarrow0}\mathcal E_{\alpha,p}(\gamma_\delta)=0, \qquad\text{so}\qquad \rho_{\alpha,p}(x,y)=0\quad\text{for every }x\ne y. \tag{15} \] Thus on any nontrivial geodesic space the atomic cost and the chain distance $D_{\alpha,p}$ are identically zero for $\alpha p<1$. This is caused entirely by concentrating the traversal at one end of the unit parameter interval; the geometric trace $\sigma([0,1])$ is unchanged.

**68. DG-VI-P1 — Proposition 1 (isometry, reversal, homothety and time dilation)** (Part VI, m4, tier C)

> Let $\gamma:[0,1]\to X$ be continuous. 1. If $\phi:X\to X'$ is a metric isometry, then $\mathcal E_{\alpha,p}(\phi\circ\gamma)=\mathcal E_{\alpha,p}(\gamma)$. Reversal $\bar\gamma(t)=\gamma(1-t)$ also preserves the energy. 2. If $X$ is a normed vector space and $X_\lambda$ denotes the same vector space with norm multiplied by $\lambda>0$, then $\mathcal E_{\alpha,p}(\gamma)=\lambda^{p}\mathcal E_{\alpha,p}^{(1)}(\gamma)$ for the unit norm; the same homogeneity holds in any metric space under uniform scaling of all distances. 3. Put $\gamma_T(t):=\gamma(t/T)$ for $t\in[0,T]\setminus\{0\}$ and extend continuously at the endpoints. Then \[ \mathcal E^{T}_{\alpha,p}(\gamma_T) =T^{\,1-\alpha p}\,\mathcal E^{1}_{\alpha,p}(\gamma). \tag{5} \]

**69. DG-VI-P2 — Proposition 2 (exact energy of a constant-speed geodesic segment)** (Part VI, m4, tier C)

> Suppose $x\ne y$ and $\sigma:[0,1]\to X$ is a geodesic segment, i.e. \[ d(\sigma(t),\sigma(s))=L|t-s|\qquad(0\le s,t\le1) \tag{6} \] with $L=d(x,y)>0$. Then \[ \mathcal E_{\alpha,p}(\sigma) =\frac{2\,L^{p}} {q\,(q+1)},\qquad q:=p(1-\alpha)>0. \tag{7} \] In particular, if every two points of $X$ are joined by a Hamiltonian geodesic segment, then \[ \rho_{\alpha,p}(x,y)\le \left(\frac{2}{q(q+1)}\right)^{1/p}d(x,y). \tag{8} \]

**70. DG-VI-P3 — Proposition 3 (exact concentration profile at an endpoint)** (Part VI, m4, tier C)

> Let $x\ne y$, $L=d(x,y)$, and let $\sigma$ be a geodesic segment as in (6). For $0<\delta<1$, define the reparametrized curve \[ \gamma_\delta(t):= \begin{cases} x,&0\le t\le 1-\delta,\\[2mm] \sigma\!\left(\dfrac{t-(1-\delta)}{\delta}\right),&1-\delta\le t\le1. \end{cases} \tag{9} \] Put $q:=p(1-\alpha)>0$ and $\beta:=\alpha p>0$. Then, for every $\delta\in(0,1)$, \[ \mathcal E_{\alpha,p}(\gamma_\delta) =L^p\left[ \frac{2}{\alpha q(q+1)}\delta^{\,1-\alpha p} -\frac{2\delta}{\alpha p}K_\delta \right], \tag{10} \] where \[ K_\delta:=\int_0^1 \frac{u^p}{(1-\delta+\delta u)^{\alpha p}}\,du . \tag{11} \] Consequently, as $\delta\downarrow0$, \[ \boxed{\; \mathcal E_{\alpha,p}(\gamma_\delta) =L^p\left[ \frac{2}{\alpha q(q+1)}\delta^{\,1-\alpha p} …

**71. DG-VI-C8 — Corollary 8 (no parameterization-free nonzero fractional length)** (Part VI, m4, tier C)

> Let $(X,d)$ be a nontrivial geodesic space and $x\ne y$. Consider the infimum of $\mathcal E_{\alpha,p}(\gamma)$ over all continuous curves from $x$ to $y$ whose parameter interval is allowed to vary over $(0,\infty)$, or over all reparametrizations of a fixed geodesic segment. - If the parameter length $T$ is arbitrary, then for every $\alpha\in(0,1)$, $p\ge1$ the infimum is $0$: for $\alpha p>1$, stretch a constant-speed segment to length $T\to\infty$ and use (5); for $\alpha p<1$, contract $T\to0$ or use Corollary 1; for $\alpha p=1$, use Proposition 4 at fixed interval already. - With the unit parameter interval $[0,1]$ fixed, the infimum over monotone reparametrizations of the geodesic is still $0$ for every $\alpha p\le1$ by Corollary …

**72. DG-VII-P1 — Proposition 1 (capacity formula)** (Part VII, m3, tier C)

> For $s>n/2$ and $x\ne y$, $$R_s(x,y)=\sup_{\substack{u\in C^\infty(M)\\ u\not\equiv \mathrm{const}}} \frac{|u(x)-u(y)|^2}{\langle u-\bar u,L^s(u-\bar u)\rangle_{L^2}}, \qquad \bar u:=\frac1V\int_M u\,d\operatorname{vol}_g, \tag{1.1}$$ where the denominator is positive for nonconstant $u$.

**73. DG-VII-P5 — Proposition 5 (Explicit spectral formulas)** (Part VII, m3, tier C)

> 1. **Flat torus.** Let $T^n=\mathbb R^n/(2\pi\mathbb Z)^n$ with the flat metric. Then $L=-\Delta$, the eigenfunctions are $(2\pi)^{-n/2}e^{i\ell\cdot x}$ ($\ell\in\mathbb Z^n$), and for $s>n/2$ $$R_s^{T^n}(x,y)=\frac{2}{(2\pi)^n}\sum_{\ell\in\mathbb Z^n\setminus\{0\}} |\ell|^{-2s}\bigl(1-\cos(\ell\cdot(x-y))\bigr). \tag{6.1}$$ Moreover, for $s>\frac n2+1$, $$Q_s(x)(v,v)=\frac{1}{(2\pi)^n}\sum_{\ell\ne0}|\ell|^{-2s}(\ell\cdot v)^2 =\frac{|v|^2}{n(2\pi)^n}\sum_{\ell\ne0}|\ell|^{2-2s}. \tag{6.2}$$ For $n=1$ this is (5.1); at $s=2$ it gives the local quadratic coefficient $Q_2=\pi/6$ contained in (5.3), not the full closed form (5.3) (which includes higher powers of $\theta$). 2. **Round sphere.** Let $S^n$ be the unit sphere, $\omega_n=2\pi^{( …

**74. DG-VIII-P2.4 — Proposition 2.4 (Pointed tangent cone is a snowflaked Euclidean space)** (Part VIII, m8, tier C)

> Let $(M,g)$ be complete and $x\in M$. Fix $s\in(0,1)$. For any sequence $\lambda_j\downarrow0$, the pointed metric spaces $$(M,\ \lambda_j^{-s}d_s,\ x)$$ converge in the pointed Gromov–Hausdorff sense to the snowflaked Euclidean tangent space $$(T_xM,\ |\cdot|_g^s).$$ For $s<1$ this tangent cone is not isometric to any normed vector space.

**75. DG-VIII-P4.3 — Proposition 4.3 (Sharp threshold for the compatible snowflake exponent)** (Part VIII, m8, tier C)

> Let $(M,g)$ be a connected closed Riemannian manifold of dimension $n\ge1$. The following hold. 1. For $0<s<1$, $\Delta_g^s$ is the spectral fractional Laplacian of order $2s$ in dimension $n$; in the snowflake metric $d_s=d_g^s$ its first-order energy is (3.2), its jump kernel has exponent $Q+2=n/s+2$, and its Weyl/heat exponent is $Q/2=n/(2s)$ with $Q=n/s$. 2. For $s=1$, $Q=n$, $d_1=d_g$, the energy is the local Dirichlet energy $\int|\nabla f|_g^2$, and $\Delta_g^1=\Delta_g$ is a local second-order operator. This is the unique $s$ for which the spectral dimension, the Hausdorff dimension of the compatible metric, and the topological dimension all equal $n$. 3. For $s>1$, the function $d_g^s$ fails the triangle inequality (Theorem 2.1(3)) …

**76. DG-VIII-P4.4 — Proposition 4.4 (Positivity and subordination for $0<s<1$)** (Part VIII, m8, tier C)

> For $0<s<1$, the semigroup $e^{-t\Delta_g^s}$ ($t>0$) is positivity preserving and has a smooth strictly positive kernel $p_t^{(s)}(x,y)$ on $M\times M$: $$p_t^{(s)}(x,y)=\int_0^\infty p_u(x,y)\,\nu_{s,t}(du), \tag{4.9}$$ where $p_u$ is the classical heat kernel of $\Delta_g$ and $\nu_{s,t}$ is a positive measure on $(0,\infty)$. In particular, the generator $\Delta_g^s$ is a nonlocal Dirichlet-form generator and $p_t^{(s)}(x,y)>0$ for all $x,y\in M$ and all $t>0$.

**77. DG-VIII-T3.6 — Theorem 3.6 (Nonlocality, failure of the Leibniz rule, and the absent local gradient)** (Part VIII, m8, tier C)

> Let $0<s<1$ and let $(M,g)$ be connected Riemannian (closed for the spectral statement). 1. **No local Dirichlet form.** Let $f,h\in C^\infty(M)$ have disjoint supports. Then $$\mathcal E_s(f,h) =-2\int_M\int_M f(x)h(y)\,d_g(x,y)^{-n-2s} d\operatorname{Vol}_g(x)d\operatorname{Vol}_g(y). \tag{3.14}$$ If $f,h\ge0$ are nonzero, the right-hand side is strictly negative, hence $\mathcal E_s(f,h)\ne0$. By contrast, for a local Riemannian energy $\int_M\langle\nabla f,\nabla h\rangle_g\,d\operatorname{Vol}_g$, disjoint supports give $0$. Therefore $\mathcal E_s$ is not the local Dirichlet energy of any Riemannian metric, and $L_{g,s}$ has no Carré du champ $\Gamma(f,h)=\frac12(L_{g,s}(fh)-fL_{g,s}h-hL_{g,s}f)$ coming from a gradient. 2. **Explicit …

**78. DG-VIII-P6.3 — Proposition 6.3 (No localization of the snowflake first-order energy)** (Part VIII, m8, tier C)

> By Theorem 3.6(1), the first-order energy $\mathcal E_s$ on $(M,d_s,\operatorname{Vol}_g)$ is nonlocal: it does not vanish on pairs of disjointly supported functions. The fractional Laplacian $\Delta_g^s$ is therefore **not** the Laplace–Beltrami operator of any Riemannian metric on $M$ (nor of any Riemannian metric obtained by a local change of coordinates), because a Riemannian Dirichlet energy is local and has a Carré du champ. The snowflake construction changes the *order/dimension bookkeeping* from $2s$ in dimension $n$ to $2$ in dimension $Q$, but it does not convert the fractional operator into a local differential operator. The explicit product-rule failure (3.16) is the algebraic manifestation of this obstruction. ---

## Notes

- Authoritative statements and proofs: `results/census/sources_vol1/smy3n6sgg/<member>/report.md` (copies of companion `.ultramath/smy3n6sgg/<member>/report.md`; `references.md` alongside).
- Statements were extracted automatically from the report headings and are capped at ~750 characters; definitions/hypotheses can precede the quoted excerpt in the report. Read the report section before judging.
- Internal duplication: check the volume's other parts, `results/census/sources/` and the companion archive; archival inputs are named inside the reports.
- An exact archive statement counts PRIOR (quote volume, swarm_dir, line); a close variant is KNOWN VARIANT; a short derivation from classical inputs is ELEMENTARY; search-relative only.
- Not in this wave: the census volumes `fractional_differential_geometry_findings_ii`–`_iv` (82 candidate-new items, later separate volumes) and the S2RES funnel item (`fractional_differential_geometry_findings_iv/swarm_smy53zv3c_m1`).
