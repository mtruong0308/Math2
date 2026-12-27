# Screen of the 40 post-census companion reports (swarm `smy5zpf9y`, 27 Dec 2026)

Protocol: `results/census/README.md` (screening only; no proofchecking, no external literature search).
Sources: `results/census/sources_new/<volume>/<swarm_dir>/report.md` (byte-identical copies of the
40 companion reports in six volumes that postdate the 434-report census; see `NEW_REPORTS_SINCE_CENSUS.md`).
Files: `NEW_index.tsv` (one row per report, counts filled), `NEW_items.tsv` (171 item rows, classes new|ext|cls|unc),
member deliverables under `.ultramath/smy5zpf9y/m1..m8/` (`screen.tsv`, `items.tsv`, `report.md`).
Typeset item list: `NEW_CANDIDATE_ITEMS.pdf` (22 pp, source `NEW_CANDIDATE_ITEMS.tex`, generator `make_new_items_pdf.py`).
Swarm: 8 members, 5 reports each, deepseek/deepseek-v4.1-flash, reasoning max, 150 steps, 120 min; all 8 slices accepted.

## Totals (40 reports, 171 headline items)

| measure | count |
|---|---:|
| n_items | 171 |
| **n_new (candidate-new)** | **140** |
| n_ext | 19 |
| n_cls | 12 |
| n_unc | 0 |

Labels: **strong-new 21**, **modest-new 7**, **mixed 11**, **extension-only 1** (classical-audit 0, cannot-tell 0). 39 of 40 reports carry at least one candidate-new item; the exception is idx 7 (extension-only).

## Per-report screen

| idx | vol | swarm_dir | n_items | n_new | n_ext | n_cls | n_unc | label | headline |
|---:|---|---|---:|---:|---:|---:|---:|---|---|
| 1 | Krein III | swarm_smy5elw3c_m1 | 1 | 1 | 0 | 0 | 0 | strong-new | Complete Pontryagin-index classification of the Caputo work form for all β>0, settling the open range (3,5) with exact κ± and radical. |
| 2 | Krein III | swarm_smy5elw3c_m3 | 1 | 1 | 0 | 0 | 0 | strong-new | Reflection positivity of the spectral fractional Dirichlet covariance on (0,1) holds exactly for 0<p≤1, with explicit negative witnesses for p>1. |
| 3 | Krein III | swarm_smy5elw3c_m8 | 3 | 3 | 0 | 0 | 0 | strong-new | Diagonal [n/n] Padé approximants to (1+z)^α have exact Krein indices (n,0) for 0<α<1 and (1,n−1) for 1<α<2, jumping at α=1. |
| 4 | Krein IV | swarm_smy5fptt7_m1 | 1 | 1 | 0 | 0 | 0 | strong-new | Negative index of reflected spectral fractional Dirichlet covariance K_p is infinite exactly on (2k+1,2k+2) and finite otherwise for p>1. |
| 5 | Krein IV | swarm_smy5fptt7_m2 | 5 | 1 | 3 | 1 | 0 | mixed | Finite-size Weyl law for bandlimited Toeplitz matrices in every dimension D≥2, with matching Θ_d(N^{D−1}) boundary-layer saturation. |
| 6 | Krein IV | swarm_smy5fptt7_m3 | 1 | 1 | 0 | 0 | 0 | modest-new | Pinned spectral Neumann covariance on (0,1) is never reflection positive for p>0; exact negative indices at p=0,1,2. |
| 7 | Krein IV | swarm_smy5fptt7_m4 | 2 | 0 | 2 | 0 | 0 | extension-only | Complete Krein–Langer index classification of the scalar fractional Pick kernel z^α for α>2, extending the archived 0<α≤2 table. |
| 8 | Krein IV | swarm_smy5fptt7_m5 | 2 | 2 | 0 | 0 | 0 | strong-new | Krein boundary triple and two-window spectral classification for two-point extensions of the spectral fractional Dirichlet Laplacian on (0,1). |
| 9 | Krein IV | swarm_smy5fptt7_m6 | 4 | 3 | 0 | 1 | 0 | mixed | Complete Krein–Langer index table for weighted scalar 2×2 fractional Pick kernels and an exact SVD formula for arbitrary rectangular block extensions. |
| 10 | Krein IV | swarm_smy5fptt7_m7 | 2 | 2 | 0 | 0 | 0 | strong-new | Reflection-positivity threshold for the spectral fractional Dirichlet covariance on every box is exactly 0<p≤1, for all dimensions and side lengths. |
| 11 | Krein IV | swarm_smy5fptt7_m8 | 3 | 2 | 1 | 0 | 0 | strong-new | Fractional powers of finite graph Laplacians are positivity preserving exactly for 0<s≤1 unless the graph is complete; exact finite torus threshold. |
| 12 | Krein V | swarm_smy5g23om_m1 | 4 | 3 | 1 | 0 | 0 | strong-new | Inertia classification of the Hermitian part of the Riemann–Liouville integral on (0,T) for 0<α≤3, with sharp α=2 norm and rank-one mean threshold. |
| 13 | Krein V | swarm_smy5g23om_m2 | 4 | 4 | 0 | 0 | 0 | strong-new | 2×2 Weyl matrix with index 2 and sharp two-parameter spectral windows for the Navier biharmonic operator with interior two-trace coupling. |
| 14 | Krein V | swarm_smy5g23om_m3 | 2 | 2 | 0 | 0 | 0 | modest-new | Spectral fractional powers A_N^{−p} on metric star graphs are reflection positive exactly for 0<p≤1, with explicit kernels and negative witnesses. |
| 15 | Krein V | swarm_smy5g23om_m4 | 3 | 3 | 0 | 0 | 0 | strong-new | Exact Pontryagin index one and sharp boundary-defect threshold λ_c(β,T)=T/(4−4β+2βT) for the Caputo–Fabrizio exponential-kernel work form on H^1(0,T). |
| 16 | Krein V | swarm_smy5g23om_m5 | 1 | 1 | 0 | 0 | 0 | modest-new | Pick kernel of z^α(z+1)^β (0<α,β≤1): negative index 0 for α+β≤1, ∞ for 1<α+β<2, and index 1 at (1,1). |
| 17 | Krein V | swarm_smy5g23om_m6 | 3 | 3 | 0 | 0 | 0 | strong-new | Restricted fractional Dirichlet Laplacian on (-1,1) is reflection positive for 0<s≤1 via an exact rank-one expansion; the Boggio kernel fails for s>1. |
| 18 | Krein V | swarm_smy5g23om_m7 | 5 | 3 | 0 | 2 | 0 | mixed | Point form for the restricted fractional Laplacian on a ball: sharp λ_c and Pontryagin index 0/1 in d=1, 1/2<s<1; index 1 for all λ>0 when s≤d/2. |
| 19 | Krein V | swarm_smy5g23om_m8 | 2 | 2 | 0 | 0 | 0 | strong-new | Pick kernel of z^α log z: infinite ± index for non-integer α>0; at m=2k the negative index is k, at m=2k+1 the positive index is k+1. |
| 20 | Merger I | swarm_smy5jvgwv_m1 | 6 | 5 | 1 | 0 | 0 | mixed | Exact deficit D=2(d+M)ℓP, monotonicity and sharp bounds for the Israel–Khan two-rod family, sharp max of W=ℓP, and exact work integral I(d). |
| 21 | Merger I | swarm_smy5jvgwv_m2 | 4 | 4 | 0 | 0 | 0 | modest-new | Exact induced horizon 2-metric, Gaussian curvature, conical excess and near-merger boundary layer of both Israel–Khan two-rod horizons. |
| 22 | Merger I | swarm_smy5jvgwv_m3 | 3 | 3 | 0 | 0 | 0 | modest-new | Exact all-order Geroch–Hansen recursion, structural factor theorems and large-gap asymptotics for the static Israel–Khan two-rod family. |
| 23 | Merger I | swarm_smy5jvgwv_m4 | 8 | 7 | 0 | 1 | 0 | mixed | Petrov type of the static two-rod spacetime: type D on the axis, a unique equal-mass equatorial type-D ring, and type I elsewhere. |
| 24 | Merger I | swarm_smy5jvgwv_m5 | 5 | 5 | 0 | 0 | 0 | modest-new | Exact proper length and gap-axis Kretschmann scalar of the Israel–Khan two-rod family, with uniform d^−4 blow-up profile and universal K L^4 limit. |
| 25 | Merger I | swarm_smy5jvgwv_m6 | 11 | 7 | 0 | 4 | 0 | mixed | All-order near-contact ADM-mass expansion, exact Parseval throat distance and bound, and far-separation q-series for equal-mass Misner data. |
| 26 | Merger I | swarm_smy5jvgwv_m7 | 4 | 2 | 2 | 0 | 0 | mixed | Exact charged Harrison two-rod family: horizon areas and temperatures, Smarr relations, exact first law, and Majumdar–Papapetrou limit. |
| 27 | Merger I | swarm_smy5jvgwv_m8 | 8 | 8 | 0 | 0 | 0 | strong-new | Exact light-ring quartic, golden-ratio critical separation, saddle theorem and near-merger/large-separation expansions for two-rod Weyl spacetime. |
| 28 | Merger II | swarm_smy5vhd3f_m1 | 6 | 6 | 0 | 0 | 0 | strong-new | Exact throat area, sharp area–mass inequality M_ADM < 2 M_irr, far q-series and rigorous near-contact asymptotic for equal-mass Misner data. |
| 29 | Merger II | swarm_smy5vhd3f_m2 | 5 | 5 | 0 | 0 | 0 | strong-new | Equatorial classification of circular timelike geodesics and ISCO-type transitions in equal-mass two-rod Weyl, with exact critical separation. |
| 30 | Merger II | swarm_smy5vhd3f_m3 | 10 | 8 | 0 | 2 | 0 | strong-new | Charged Harrison two-rod Petrov type: exact Weyl tensor, unique equatorial type-D ring, near-merger scaling and Majumdar–Papapetrou limit. |
| 31 | Merger II | swarm_smy5vhd3f_m4 | 4 | 4 | 0 | 0 | 0 | strong-new | Israel–Khan horizons are totally geodesic with exact tidal tensor diag(−K,K/2,K/2); coaxial Euclidean embedding only up to a unique cap. |
| 32 | Merger II | swarm_smy5vhd3f_m5 | 3 | 2 | 1 | 0 | 0 | mixed | Exact off-axis Kretschmann formula and universal near-contact boundary-layer profile K ~ 768 m1²m2²/[M⁴d⁴(ξ+1)⁶], with KL⁴ ≤ 12π⁴. |
| 33 | Merger II | swarm_smy5vhd3f_m6 | 7 | 4 | 3 | 0 | 0 | mixed | Charged Harrison Geroch–Hansen moments satisfy P_n=C M_n^seed and Q_n=vP_n, with explicit quadrupole bounds, asymptotics and MP limit. |
| 34 | Merger II | swarm_smy5vhd3f_m7 | 6 | 5 | 1 | 0 | 0 | mixed | Charged Harrison two-rod thermodynamics reduces to neutral functions at u=d/σ, with sharp bounds, exact work integral and charge-response extrema. |
| 35 | Merger II | swarm_smy5vhd3f_m8 | 5 | 1 | 4 | 0 | 0 | mixed | Complete equatorial light-ring classification for finite-charge equal-mass Harrison rods and full photon-ring phase diagram in the MP limit. |
| 36 | Merger III | swarm_smy5xuv3v_m1 | 5 | 5 | 0 | 0 | 0 | strong-new | Charged Harrison horizons are a constant conformal factor Λ times the neutral seed metric, with exact curvature, Gauss–Bonnet and Willmore formulas. |
| 37 | Merger III | swarm_smy5xuv3v_m2 | 5 | 5 | 0 | 0 | 0 | strong-new | Optical scalar curvature of the Harrison two-rod family is R̄_ch = ((1−t)/(1−ty))^4 R̄_neutral ≤ 0, with exact axis and boundary-layer profiles. |
| 38 | Merger III | swarm_smy5xuv3v_m4 | 7 | 7 | 0 | 0 | 0 | strong-new | Two-rod bifurcation horizons: exact surface gravity, Kruskal metric, mixed focusing/shear Θ,Σ, Raychaudhuri identity and asymptotics. |
| 39 | Merger III | swarm_smy5xuv3v_m5 | 3 | 3 | 0 | 0 | 0 | modest-new | Explicit first-order off-axis coefficient F_1(R,Z) in the near-merger boundary-layer expansion of the two-rod Kretschmann scalar. |
| 40 | Merger III | swarm_smy5xuv3v_m6 | 7 | 6 | 0 | 1 | 0 | strong-new | Distributional Einstein/Israel stress of the Weyl strut: type-D Weyl tensor, energy-condition violation and integrated energy identities. |

## Candidate-new items per report

### idx 1 — Krein III / swarm_smy5elw3c_m1 — strong-new (1 items: 1 new, 0 ext, 0 cls)

*Complete Pontryagin-index classification of the higher-order Caputo work form*

- **Theorem 1** [Theorem] — Complete inertia and radical classification of the Caputo work form

### idx 2 — Krein III / swarm_smy5elw3c_m3 — strong-new (1 items: 1 new, 0 ext, 0 cls)

*Sharp reflection-positivity threshold for the spectral fractional Dirichlet Gaussian covariance on an interval*

- **Theorem 1** [Theorem] — Sharp reflection-positivity threshold on the interval

### idx 3 — Krein III / swarm_smy5elw3c_m8 — strong-new (3 items: 3 new, 0 ext, 0 cls)

*Exact Krein indices of diagonal Padé approximants to the fractional shift $(1+z)^\alpha$ for $0<\alpha<2$*

- **Theorem 1** [Theorem] — Diagonal Padé inertia dichotomy
- **Corollary 1** [Corollary] — Explicit n=1 formulas
- **Corollary 2** [Corollary] — Endpoints α=0, 1, 2

### idx 4 — Krein IV / swarm_smy5fptt7_m1 — strong-new (1 items: 1 new, 0 ext, 0 cls)

*Finiteness versus infinitude of the negative index of the reflected spectral fractional Dirichlet covariance on $(0,1)$*

- **Theorem 1** [Theorem] — Negative-index dichotomy for the reflected Dirichlet covariance

### idx 5 — Krein IV / swarm_smy5fptt7_m2 — mixed (5 items: 1 new, 3 ext, 1 cls)

*A finite-size Weyl law in every dimension $D\ge2$ for bandlimited Toeplitz compressions, with an exact boundary-layer family*

- **Proposition 2** [Proposition] — Separable symbols: exact inertia

### idx 6 — Krein IV / swarm_smy5fptt7_m3 — modest-new (1 items: 1 new, 0 ext, 0 cls)

*Reflection-positivity failure and exact Pontryagin indices for the pinned spectral fractional Neumann covariance on $(0,1)$*

- **Theorem 1** [Theorem] — Empty positivity set and exact indices at p=0,1,2

### idx 7 — Krein IV / swarm_smy5fptt7_m4 — extension-only (2 items: 0 new, 2 ext, 0 cls)

*Krein–Langer index of the fractional power kernel $z^\alpha$ for $\alpha>2$*

- (no candidate-new items)

### idx 8 — Krein IV / swarm_smy5fptt7_m5 — strong-new (2 items: 2 new, 0 ext, 0 cls)

*Two-point interaction for the spectral fractional Dirichlet Laplacian on $(0,1)$: Krein boundary triple, parity sectors, and a two-window spectral classification*

- **Theorem 1** [Theorem] — Two-point Krein boundary triple and Weyl matrix
- **Theorem 2** [Theorem] — Two-point parity-preserving extensions and two-window law

### idx 9 — Krein IV / swarm_smy5fptt7_m6 — mixed (4 items: 3 new, 0 ext, 1 cls)

*Krein–Langer indices of weighted block 2×2 fractional Pick kernels*

- **Theorem 1** [Theorem] — Complete weighted scalar-channel classification
- **Theorem 2** [Theorem] — Arbitrary rectangular block extension via singular values
- **Corollary 2.2** [Corollary] — Finiteness criteria and exact finite values

### idx 10 — Krein IV / swarm_smy5fptt7_m7 — strong-new (2 items: 2 new, 0 ext, 0 cls)

*Sharp reflection-positivity threshold for the spectral fractional Dirichlet covariance on boxes*

- **Theorem 1** [Theorem] — Sharp threshold on every box and rectangle
- **Theorem 2** [Theorem] — Massive one-dimensional block kernels

### idx 11 — Krein IV / swarm_smy5fptt7_m8 — strong-new (3 items: 2 new, 1 ext, 0 cls)

*Sharp positivity-preservation threshold for fractional powers of finite graph Laplacians and of finite discrete tori*

- **Theorem 1** [Theorem] — Positivity threshold for fractional graph Laplacians
- **Theorem 2** [Theorem] — Exact finite-torus classification and distance-two witnesses

### idx 12 — Krein V / swarm_smy5g23om_m1 — strong-new (4 items: 3 new, 1 ext, 0 cls)

*Complete inertia classification of the mixed-order fractional work form (Hermitian part of the Riemann–Liouville integral) for order gaps $0<\alpha\le 3$, with the sharp rank-one mean threshold*

- **Theorem 1.1** [Theorem] — Complete inertia classification for 0<α≤3
- **Theorem 1.3** [Theorem] — Exact spectrum and sharp norm of H_2 at α=2
- **Theorem 1.4** [Theorem] — Sharp rank-one mean threshold C_α for 1<α<2

### idx 13 — Krein V / swarm_smy5g23om_m2 — strong-new (4 items: 4 new, 0 ext, 0 cls)

*A $2\times2$ Weyl matrix and Pontryagin index two for the Navier biharmonic operator with an interior two-trace coupling*

- **Theorem A** [Theorem] — Four-dimensional boundary triple for the Navier two-trace model
- **Theorem B** [Theorem] — Explicit 2×2 diagonal Weyl matrix
- **Theorem C** [Theorem] — Krein–Langer index two for the Weyl kernel
- **Theorem D** [Theorem] — Two-parameter diagonal spectral classification

### idx 14 — Krein V / swarm_smy5g23om_m3 — modest-new (2 items: 2 new, 0 ext, 0 cls)

*Sharp reflection-positivity threshold for spectral fractional powers on metric star graphs*

- **Theorem 1** [Theorem] — Sharp reflection-positivity threshold on metric stars
- **Proposition 1** [Proposition] — Explicit p=2 cross-kernel and rational witness

### idx 15 — Krein V / swarm_smy5g23om_m4 — strong-new (3 items: 3 new, 0 ext, 0 cls)

*The Caputo--Fabrizio exponential-kernel work form: exact Pontryagin index one, boundary ghost, and sharp boundary-defect threshold*

- **Theorem A** [Theorem] — ODE representation and exact quadratic identity
- **Theorem B** [Theorem] — Pontryagin index one of the CF work form
- **Theorem C** [Theorem] — Sharp boundary-defect threshold λ_c(β,T)

### idx 16 — Krein V / swarm_smy5g23om_m5 — modest-new (1 items: 1 new, 0 ext, 0 cls)

*Two-branch algebraic Pick kernels: sharp negative-square threshold and endpoint index jump*

- **Theorem 1** [Theorem] — Sharp index classification for two-branch algebraic Pick kernels

### idx 17 — Krein V / swarm_smy5g23om_m6 — strong-new (3 items: 3 new, 0 ext, 0 cls)

*Reflection positivity of the restricted fractional Dirichlet Laplacian on an interval for every $0<s\le 1$, with an exact rank-one expansion and sharp failure of the Boggio kernel family for $s>1$*

- **Theorem 1** [Theorem] — Reflection positivity and exact rank-one expansion for 0<s<1
- **Theorem 2** [Theorem] — Sharp failure of the Boggio kernel family for s>1
- **Proposition 3** [Proposition] — Corner asymptotics of the reflected kernel

### idx 18 — Krein V / swarm_smy5g23om_m7 — mixed (5 items: 3 new, 0 ext, 2 cls)

*Sharp point-interaction threshold and Pontryagin index of the restricted fractional Laplacian on a ball*

- **Theorem 1** [Theorem] — Diagonal Green value and sharp pointwise trace inequality
- **Theorem 2** [Theorem] — Sharp critical coupling and complete Pontryagin classification
- **Theorem 3** [Theorem] — Dimension-order barrier and explicit negative directions

### idx 19 — Krein V / swarm_smy5g23om_m8 — strong-new (2 items: 2 new, 0 ext, 0 cls)

*Krein–Langer indices of logarithmic fractional Pick kernels $z^\alpha\log z$*

- **Theorem 1** [Theorem] — Complete index classification for z^α log z
- **Theorem 2** [Theorem] — Finite-section bounds and sharp witnesses for integer m

### idx 20 — Merger I / swarm_smy5jvgwv_m1 — mixed (6 items: 5 new, 1 ext, 0 cls)

*d5 — Exact thermodynamic deficit laws, monotonicity classes, and sharp bounds for the Israel–Khan two-rod family*

- **Proposition 1** [Proposition] — Exact area-deficit law and per-horizon mass budgets
- **Proposition 2** [Proposition] — Shape and monotonicity of the area deficit
- **Proposition 3** [Proposition] — Complete monotonicity, log-convexity and sharp two-sided bounds
- **Proposition 4** [Proposition] — Response identities, first-law split and exact work integral
- **Proposition 5** [Proposition] — Sharp maximum of strut work and shape of the thermodynamic length

### idx 21 — Merger I / swarm_smy5jvgwv_m2 — modest-new (4 items: 4 new, 0 ext, 0 cls)

*d6 — Intrinsic horizon geometry of the Israel–Khan two-rod family*

- **Theorem 1** [Theorem] — Exact horizon cross-section metric and area
- **Theorem 2** [Theorem] — Exact Gaussian curvature profile and monotonicity
- **Theorem 3** [Theorem] — Gauss–Bonnet, conical excess and isoperimetric deficit
- **Theorem 4** [Theorem] — Near-merger limit and inner boundary layer

### idx 22 — Merger I / swarm_smy5jvgwv_m3 — modest-new (3 items: 3 new, 0 ext, 0 cls)

*Geroch–Hansen multipole moments of the static Israel–Khan/Bach–Weyl two-rod family*

- **Theorem 4.1** [Theorem] — Structure of coordinate-origin Geroch–Hansen moments
- **Theorem 5.1** [Theorem] — Structure of centre-of-mass moments
- **Theorem 6.1** [Theorem] — All-order large-gap asymptotics of moments

### idx 23 — Merger I / swarm_smy5jvgwv_m4 — mixed (8 items: 7 new, 0 ext, 1 cls)

*m4 — Petrov algebraic type of the static Israel–Khan/Bach–Weyl two-rod spacetime*

- **Proposition 1** [Proposition] — Exact electric Weyl tensor components
- **Proposition 3** [Proposition] — Axis theorem: type D and exact eigenvalue
- **Proposition 4** [Proposition] — Equal-mass equatorial type-D ring
- **Proposition 5** [Proposition] — Fixed-radius speciality splitting as d→0
- **Proposition 6** [Proposition] — Inner boundary-layer speciality vanishing
- **Proposition 7** [Proposition] — Quartic near-axis vanishing at fixed separation
- **Corollary 8** [Corollary] — Near-contact ring position scaling

### idx 24 — Merger I / swarm_smy5jvgwv_m5 — modest-new (5 items: 5 new, 0 ext, 0 cls)

*m5 / d2 — Gap-axis geometry of the Israel–Khan two-rod family near contact*

- **Theorem 1** [Theorem] — Proper length and Taylor series of the gap axis
- **Theorem 2** [Theorem] — Exact gap-axis Kretschmann scalar
- **Proposition 3** [Proposition] — Midpoint and inner-tip Kretschmann values
- **Theorem 4** [Theorem] — Uniform d^−4 curvature blow-up and profile
- **Corollary 5** [Corollary] — Universal K L^4 limit and integrated curvature

### idx 25 — Merger I / swarm_smy5jvgwv_m6 — mixed (11 items: 7 new, 0 ext, 4 cls)

*d7 — Misner equal-mass two-black-hole initial data: exact ADM mass, proper throat distance, and complete near-contact asymptotics*

- **Theorem 4.1** [Theorem] — Exact proper distance between throats
- **Theorem 5.1** [Theorem] — All-order near-contact expansion of S(β)
- **Theorem 5.2** [Theorem] — Exact exponential bound for the length remainder
- **Corollary 5.1** [Corollary] — ADM mass expansion and compactness asymptotics
- **Corollary 5.2** [Corollary] — Large proper separation at fixed scale
- **Proposition 6.1** [Proposition] — Far-separation q-series for S and T
- **Proposition 6.2** [Proposition] — Strict monotonicity of mass and length

### idx 26 — Merger I / swarm_smy5jvgwv_m7 — mixed (4 items: 2 new, 2 ext, 0 cls)

*Charged Harrison two-rod Weyl family: exact horizons, strut thermodynamics, near-merger asymptotics and the Majumdar–Papapetrou limit*

- **Theorem 2** [Theorem] — Horizons and charges
- **Theorem 3** [Theorem] — Exact thermodynamic first law

### idx 27 — Merger I / swarm_smy5jvgwv_m8 — strong-new (8 items: 8 new, 0 ext, 0 cls)

*Light rings of the exact static Israel–Khan two-rod Weyl spacetime*

- **Theorem 1** [Theorem] — Light rings in a static Weyl vacuum
- **Proposition 1** [Proposition] — Equatorial equation
- **Theorem 2a** [Theorem] — Equatorial light rings
- **Proposition 2** [Proposition] — Exact equatorial Hessian
- **Theorem 2b** [Theorem] — Unfolding at the critical separation
- **Theorem 3a** [Theorem] — Outer light ring near merger
- **Theorem 3b** [Theorem] — Inner light ring near merger
- **Theorem 4** [Theorem] — Large-separation asymptotics

### idx 28 — Merger II / swarm_smy5vhd3f_m1 — strong-new (6 items: 6 new, 0 ext, 0 cls)

*d2 — Misner equal-mass throat geometry: exact throat area, irreducible mass, binding inequality, and asymptotic expansions*

- **Theorem 2.1** [Theorem] — Exact throat area
- **Theorem 2.2** [Theorem] — Area–mass inequality
- **Corollary 2.1** [Corollary] — Entropy and binding-energy inequalities
- **Proposition 2.1** [Proposition] — Strict monotonicity and limits
- **Theorem 3.1** [Theorem] — q-series for the throat area
- **Theorem 4.1** [Theorem] — Near-contact throat area

### idx 29 — Merger II / swarm_smy5vhd3f_m2 — strong-new (5 items: 5 new, 0 ext, 0 cls)

*Equatorial circular timelike geodesics and ISCO-type transitions in the equal-mass static two-rod Weyl spacetime*

- **Theorem 1** [Theorem] — Circular timelike orbits and linear stability
- **Proposition 1** [Proposition] — Exact equatorial rational identities
- **Theorem 2** [Theorem] — Root count of the radial-marginal polynomial
- **Theorem 3** [Theorem] — Complete equatorial classification
- **Proposition 2** [Proposition] — Explicit asymptotics and Schwarzschild limit

### idx 30 — Merger II / swarm_smy5vhd3f_m3 — strong-new (10 items: 8 new, 0 ext, 2 cls)

*m3 — Charged Petrov algebraic type of the equal-mass Harrison two-rod family, equatorial type-D ring and extremal limit*

- **Proposition 2** [Proposition] — Harrison-reduced electric Weyl components
- **Proposition 3** [Proposition] — Axis theorem
- **Proposition 4** [Proposition] — Exact charged equatorial differences
- **Proposition 5** [Proposition] — Unique root of D_1
- **Theorem 6** [Theorem] — Equatorial Petrov classification
- **Corollary 8** [Corollary] — Near-contact ring position
- **Theorem 9** [Theorem] — Equatorial Petrov type in the MP limit
- **Corollary 10** [Corollary] — MP near-contact ring

### idx 31 — Merger II / swarm_smy5vhd3f_m4 — strong-new (4 items: 4 new, 0 ext, 0 cls)

*m4 — Horizon extrinsic geometry, Euclidean embedding obstruction, and tidal tensor of the neutral Israel–Khan two-rod family*

- **Theorem 1** [Theorem] — Exact factorization and unique coaxial embedding threshold
- **Theorem 2** [Theorem] — Maximal embedded cap and its extrinsic behaviour
- **Theorem 3** [Theorem] — Near-merger and large-separation threshold asymptotics
- **Theorem 4** [Theorem] — Horizon tidal tensor and curvature identity

### idx 32 — Merger II / swarm_smy5vhd3f_m5 — mixed (3 items: 2 new, 1 ext, 0 cls)

*m5 / d5 — Off-axis Kretschmann scalar of the Israel–Khan two-rod family near contact*

- **Theorem 5** [Theorem] — Full off-axis boundary-layer profile
- **Theorem 7** [Theorem] — Fixed-ρ convergence to the Schwarzschild Kretschmann scalar

### idx 33 — Merger II / swarm_smy5vhd3f_m6 — mixed (7 items: 4 new, 3 ext, 0 cls)

*Geroch–Hansen multipole moments of the charged Harrison two-rod Weyl family*

- **Proposition 2.1** [Proposition] — Ernst reduction of the charged Harrison family
- **Theorem 3.2** [Theorem] — Proportional-potential scaling of Geroch–Hansen moments
- **Theorem 3.3** [Theorem] — Charged moments from the neutral seed
- **Theorem 7.1** [Theorem] — Exact moments of the two-centre Majumdar–Papapetrou limit

### idx 34 — Merger II / swarm_smy5vhd3f_m7 — mixed (6 items: 5 new, 1 ext, 0 cls)

*Charged Harrison two-rod thermodynamics: effective-separation scaling, exact response laws, sharp bounds and charge-response extrema*

- **Proposition 1** [Proposition] — Effective-separation dictionary
- **Theorem 3** [Theorem] — Complete monotonicity and sharp temperature bounds
- **Theorem 4** [Theorem] — Response identities and exact work integral
- **Theorem 5** [Theorem] — Sharp extrema, charge response and temperature maximum
- **Theorem 6** [Theorem] — Near-merger, large-separation and extremal asymptotics

### idx 35 — Merger II / swarm_smy5vhd3f_m8 — mixed (5 items: 1 new, 4 ext, 0 cls)

*Light rings of the equal-mass, equal-charge Harrison two-rod family and its Majumdar–Papapetrou limit*

- **Theorem 3** [Theorem] — All photon rings of the equal-mass MP solution

### idx 36 — Merger III / swarm_smy5xuv3v_m1 — strong-new (5 items: 5 new, 0 ext, 0 cls)

*Intrinsic geometry and curvature functionals of the charged Harrison two-rod horizons*

- **Theorem 2.1** [Theorem] — Exact charged horizon metric
- **Theorem 3.1** [Theorem] — Exact charged curvature profile, positivity, monotonicity
- **Theorem 4.1** [Theorem] — Global and cap Gauss–Bonnet curvature identities
- **Theorem 5.1** [Theorem] — Exact Willmore functional and curvature variance
- **Theorem 6.1** [Theorem] — Near-merger, large-separation, extremal and neutral limits

### idx 37 — Merger III / swarm_smy5xuv3v_m2 — strong-new (5 items: 5 new, 0 ext, 0 cls)

*Optical scalar curvature of the static neutral and charged two-rod Weyl spacetimes*

- **Theorem 3** [Theorem] — Exact optical scalar curvature and nonpositive sign
- **Proposition 4** [Proposition] — Gap-axis optical scalar curvature and end-point limits
- **Proposition 5** [Proposition] — Infinity asymptotics and outer-axis optical curvature
- **Theorem 6** [Theorem] — Uniform near-merger boundary-layer profile
- **Proposition 7** [Proposition] — Optical scalar flatness of the extremal MP limit

### idx 38 — Merger III / swarm_smy5xuv3v_m4 — strong-new (7 items: 7 new, 0 ext, 0 cls)

*m4 — Null extrinsic geometry, surface gravity and generator structure of the bifurcation horizons in the neutral and charged two-rod families*

- **Theorem 1** [Theorem] — Surface gravity of the neutral two-rod horizons
- **Theorem 2** [Theorem] — Second-order smooth Kruskal metric
- **Theorem 3** [Theorem] — Vanishing null extrinsic data on bifurcation and horizon
- **Theorem 4** [Theorem] — Mixed-normal focusing and shear derivatives
- **Theorem 5** [Theorem] — Horizon generator and Raychaudhuri data
- **Theorem 6** [Theorem] — Neutral near-merger, large-separation and midpoint asymptotics
- **Theorem 7** [Theorem] — Charged Harrison scaling and extremal limit

### idx 39 — Merger III / swarm_smy5xuv3v_m5 — modest-new (3 items: 3 new, 0 ext, 0 cls)

*m5 / d6 — First-order off-axis boundary-layer correction to the Kretschmann scalar of the Israel–Khan two-rod family*

- **Theorem 4** [Theorem] — First-order off-axis boundary-layer Kretschmann expansion
- **Corollary 5** [Corollary] — Equal-mass first-order expansion
- **Corollary 6** [Corollary] — Gap-axis limit recovers archived axis coefficient

### idx 40 — Merger III / swarm_smy5xuv3v_m6 — strong-new (7 items: 6 new, 0 ext, 1 cls)

*Distributional curvature, Israel strut stress and integrated energies of the static two-rod Weyl family*

- **Proposition 1** [Proposition] — Totally geodesic conical strut worldsheet
- **Theorem 1** [Theorem] — Distributional Riemann, Ricci, Einstein and Israel tensors
- **Corollary 1** [Corollary] — Distributional Weyl tensor and type D
- **Proposition 2** [Proposition] — Energy-condition violations of the strut stress
- **Theorem 2** [Theorem] — Killing energy, proper rest energy and Komar charge
- **Proposition 3** [Proposition] — Closed form and bounds for strut proper length

## Labels to check

Judgment calls flagged by the members (or during validation). None changes the arithmetic; each is a label or class that a stricter/looser reading would move.

- **idx 7** — extension-only (2 ext, 0 new). Both theorems are classed ext because they complete the archived Krein I m3 table to α>2; the report's §7 calls the α>2 classification "the new content here". Alternative: 2 new / strong-new.
- **idx 5** — mixed: only Proposition 2 (separable symbols) is new; Theorem 1 and Theorem 2 are ext (D-dimensional versions of the archived 2D results), Corollary 1 ext, Proposition 3 cls.
- **idx 3** — strong-new: Theorem 1(a) (explicit Padé interpolation formula) is called classical in §4.2, but the block (Theorem 1 + Corollaries 1–2) is counted new for the pole/residue and index results.
- **idx 9** — mixed: Corollary 2.1 is the archived unweighted 2×2 special case → cls; proof-section Proposition 3.1 is not counted (if counted: 5 items, 4 new).
- **idx 10** — strong-new: the 1D/massive sub-statements are arguably ext; followed the report's new-content list (Theorem 1 box threshold, Theorem 2 transverse blocks).
- **idx 12** — strong-new: label anomaly — the status line says "Theorems 1–3" but the labels are Theorem 1.1, 1.3, 1.4 and Corollary 1.5 (no Theorem 1.2); parts 1–2 of Theorem 1.1 are elementary.
- **idx 14** — modest-new: new only for N≥3 star graphs; the N=2 case is disclaimed as non-new in the report.
- **idx 18** — mixed: Proposition 4 (diagonal Green asymptotics) and Corollary 5 (radius scaling, s→1 and s→½ limits) are classed cls as routine consequences of the classical Bucur Green kernel.
- **idx 20** — mixed: Proposition 6 is ext (it records the exact remainder of the archived hoop inequality), though §4 lists "the exact hoop remainder" among the new contributions.
- **idx 23** — mixed: Proposition 2 cls ("standard purely electric reduction of Petrov's classification"); Proposition 3 (axis type-D) kept new though standard on the axis.
- **idx 25** — mixed: four cls (Proposition 2.1, Theorem 3.1, Corollary 3.1, Corollary 4.1 — called classical by the report); Theorem 4.1 kept new though (4.12) is the classical equivalent form.
- **idx 26** — mixed: Theorem 1 (Harrison transform) and Theorem 4 (Majumdar–Papapetrou limit) ext; Theorems 2–3 new.
- **idx 27** — strong-new: body splits Theorem 2a/2b and Theorem 3a/3b (counted as separate items, 8 total; grouped overview would say fewer); the global light-ring count is marked numerical and excluded.
- **idx 30** — strong-new: Proposition 1 (electrovacuum identity) and the unnumbered Corollary (invariants) are cls; body numbering skips 7 (Prop 4, Prop 5, Thm 6, Cor 8, Thm 9, Cor 10).
- **idx 32** — mixed: Corollary 6 ext (recovers the archived 12π⁴ axis value and extends it off-axis); Theorems 5 and 7 new.
- **idx 33** — mixed: Corollary 2.2, Theorem 4.1, Theorem 6.1 ext (archived seed data/asymptotics substituted); Proposition 2.1, Theorems 3.2, 3.3, 7.1 new.
- **idx 35** — mixed: four of five items ext (Theorems 1, 2 and Propositions 1, 2); only Theorem 3 (MP photon rings) is new.
- **idx 36** — strong-new: Theorem 2.1 recovers the archived charged horizon area formula (the report's Remark 1.1 says it does not claim it as new) but is counted new as part of the theorem set.
- **idx 38** — strong-new: Theorem 1 (neutral surface gravity) is the neutral specialization of the archived charged formula, and Theorem 3 (vanishing null expansion/shear on a bifurcation sphere) is standard; both counted new because the report states and proves them as its own.
- **idx 39** — modest-new: Corollary 6 is explicitly the archived axis expansion (counted new here); 3 items, all new.
- **idx 40** — strong-new: Corollary 2 cls (uses the archived Gauss–Bonnet identity); Proposition 1 and Proposition 2 are elementary but counted new.
