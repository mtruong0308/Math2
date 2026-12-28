# NOVELTY RE-AUDIT (tier B) — adversarial literature re-audit of 13 proofchecked tier-B NOT FOUND items (27 Dec 2026)

Scope: the **13 tier-B NOT FOUND items** of priority-audit waves 1–16 whose correctness proofcheck in wave 17 (`smy6br5yk`) is accepted (positions 13–25 of `PROOFCHECK_WAVE17_TARGETS.md`), together with the wave-17B cross-check notes where available.
Each item was recorded **NOT FOUND** by its priority-audit wave — search-relative: no prior locator was found at that time. This wave is a *second, independent, adversarial literature search*: the job is not to re-prove the statement (that is done) but to try hard to find prior art that contains it, and to report honestly what the search finds.

Proofcheck status (wave 17, accepted): 10 VERIFIED, 3 VERIFIED WITH CORRECTION for the 13 tier-B items (the corrections are recorded below; the novelty question concerns the statement as proofchecked).

## Assignment (round-robin over the 13-item worklist, 8 members)

| member | worklist positions | targets (in order) |
|---|---|---|
| m1 | 1, 9 | B02-27-Theorem2, FR-IV-T7.1 |
| m2 | 2, 10 | B02-28-TheoremA, FR-III-T4.1 |
| m3 | 3, 11 | B03-7-Theorem1.1, B05-27-Theorem3.3 |
| m4 | 4, 12 | B08-37-Theorem1, B05-30-Theorem |
| m5 | 5, 13 | DG-VI-P4, B12-9-Theorem3.4 |
| m6 | 6 | B10-26-Result1 |
| m7 | 7 | B06-29-Theorem0.1 |
| m8 | 8 | B10-26-Theorem3.1 |

## Targets (worklist order)

| # | ID | wave / rank | source report | statement lines | proof lines |
|---:|---|---|---|---|---|
| 1 | B02-27-Theorem2 | wave 5, rank 28 | `results/census/sources/fractional_qseries_modular_findings_v/swarm_smy591bsg_m4/report.md` | 32--41 | 194--275 |
| 2 | B02-28-TheoremA | wave 5, rank 29 | `results/census/sources/fractional_qseries_modular_findings_v/swarm_smy591bsg_m5/report.md` | 39--90 | 455--541 |
| 3 | B03-7-Theorem1.1 | wave 7, rank 43 | `results/census/sources/riemann_hypothesis_findings_ii/swarm_smy55x32g_m7/report.md` | 65--80 | 324--338 |
| 4 | B08-37-Theorem1 | wave 9, rank 32 | `results/census/sources/fractional_krein_space_findings_iii/swarm_smy5elw3c_m7/report.md` | 73--103 | 379--542 |
| 5 | DG-VI-P4 | wave 10, rank 41 | `results/census/sources_vol1/smy3n6sgg/m4/report.md` | 266--351 | (within the statement range) |
| 6 | B10-26-Result1 | wave 12, rank 31 | `results/census/sources/fractional_quantum_mechanics_findings_ii/swarm_smy530777_m2/report.md` | 23--42 | 144--237; 253--399 |
| 7 | B06-29-Theorem0.1 | wave 12, rank 38 | `results/census/sources/fractional_quantum_mechanics_findings_iv/swarm_smy56e487_m6/report.md` | 62--98 | 132--441 |
| 8 | B10-26-Theorem3.1 | wave 12, rank 42 | `results/census/sources/fractional_quantum_mechanics_findings_ii/swarm_smy530777_m2/report.md` | 144--152 | 153--237 |
| 9 | FR-IV-T7.1 | wave 13, rank 32 | `results/census/sources_vol1/smy3a7b4s/m2/report.md` | 479--526 | (within the statement range) |
| 10 | FR-III-T4.1 | wave 13, rank 36 | `results/census/sources_vol1/smy3a7b4s/m7/report.md` | 355--495 | (within the statement range) |
| 11 | B05-27-Theorem3.3 | wave 14, rank 19 | `results/census/sources/fractional_cosmology_findings/swarm_smy57uud3_m5/report.md` | 455--527 | (within the statement range) |
| 12 | B05-30-Theorem | wave 14, rank 24 | `results/census/sources/fractional_cosmology_findings/swarm_smy57uud3_m8/report.md` | 40--58 | 108--385 |
| 13 | B12-9-Theorem3.4 | wave 16, rank 44 | `results/census/sources/fractional_qseries_modular_findings_ii/swarm_smy4wuytj_m1/report.md` | 465--489 | 490--504 |

## Target details (worklist order)

### 1. B02-27-Theorem2 — Sharp 2-adic valuation bound and normalized integrality

- Priority-audit wave 5, rank 28; tier B. Proofcheck wave 17: **VERIFIED** (m5). Notes: Theorem 2 lines 32-41; Lemmas 1-4 lines 124-275 checked; proof valid given archived (A1)-(A3); exact SymPy checks of Phi_3,Phi_5,Phi_7,Phi_9 pass valuation/R-integrality/monic/non-middle/16/mod2; minor wording in Lemma 2 'a_d0=1' uses Phi_N(K,0)=K^d.
- Source report: `results/census/sources/fractional_qseries_modular_findings_v/swarm_smy591bsg_m4/report.md`; statement lines 32--41; proof lines 194--275.
- Full statement and proof: `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).
- Earlier search record (priority audit, as recorded — a lead, not an exhaustive list): no closer prior in zbMATH/Crossref/arXiv/web searches 27 Dec 2026; closest classical Kronecker/Weber lambda-modular integrality (archived smy57ytle_m7 Sec.2) and Betina-Lecouturier 2017 arXiv:1704.06941 mod-p congruence (p>=5); no prior for v2(a_ij)>=4|d-i-j| or R_N in Z[u,v]

### 2. B02-28-TheoremA — Cusp asymptotics of the fractional q-Airy transform

- Priority-audit wave 5, rank 29; tier B. Proofcheck wave 17: **VERIFIED** (m6). Notes: F_a(e^-t)=phi^{2a+1}/sqrt(2+phi) t^a e^{pi^2/(15t)}(1+O_a(t))=5^{-1/4}phi^{2a+1/2} t^a e^{pi^2/(15t)}(1+O_a(t)) for all a>0. All steps re-derived: (0.3) checked from the Jackson definition (0.1); Lemma 2.1; uniform q-Gamma (3.1) and summand (3.8) (rel. error O(t) with finite err/t); phase y*=log phi, 1-e^{-y*}=phi^{-2}, Phi(y*)=pi^2/15, Phi''=-(2+phi) (40 digits); barrier bounds (4.1b); tail estimates; lattice Laplace (6.1); assembly gives C(a)=phi^{2a+1}/sqrt(2+phi). Direct mpmath summation: R-1=O(t) with (R-1)/t converging for a=0.25,0.5,1,2 at t=0.04..0.005. Remark C (Rogers-Ramanujan) verified to 90 digits. Caveats only: Euler-Maclaurin boundary-term phrase (j<=3) is loose (j=0,1,3 occur); alpha-uniformity on compacts asserted not detailed; (A1) imported.
- Source report: `results/census/sources/fractional_qseries_modular_findings_v/swarm_smy591bsg_m5/report.md`; statement lines 39--90; proof lines 455--541.
- Full statement and proof: `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).
- Earlier search record (priority audit, as recorded — a lead, not an exhaustive list): searched zbMATH/arXiv/Crossref/linkup (query log in report.md §4); closest Zhang arXiv:0912.3030 (=Q. J. Math. 59 (2008) 389-407) Cor. 3, Berndt-Kim PAMS 139 (2011) 3779-3788, McIntosh Ramanujan J. 45 (2018) 895-907

### 3. B03-7-Theorem1.1 — Exact interpolation of compatible finite complex data

- Priority-audit wave 7, rank 43; tier B. Proofcheck wave 17: **VERIFIED WITH CORRECTION** (m7). Notes: True; Lemma 5.1 quantifier needs correction: K0 must depend on y (uniformly on compact y-sets), not be independent of y; theorem statement and proof then valid. Lemma 3.1 mean argument needs standard almost-periodic nonnegative zero-mean justification.
- Source report: `results/census/sources/riemann_hypothesis_findings_ii/swarm_smy55x32g_m7/report.md`; statement lines 65--80; proof lines 324--338.
- Full statement and proof: `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).
- Earlier search record (priority audit, as recorded — a lead, not an exhaustive list): none found (zbMATH/Crossref/web, log Q43); source report smy55x32g_m7 Thm 1.1; answers Open Point 3 of Part III/m2 (no RH proofcheck coverage)

### 4. B08-37-Theorem1 — Complete index classification for the 2x2 Pick kernel

- Priority-audit wave 9, rank 32; tier B. Proofcheck wave 17: **VERIFIED** (m8). Notes: Theorem 1 table rows 1-6 and Corollaries 1.1-1.2 checked. Imported scalar input independently verified via Beta representations (2.3a)/(2.3b) to 1e-9..1e-36 and quadratic-form identity to 2e-41. Lemma 2.1 h(alpha), Lemma 2.2 boundary localization K_F(z_j,z_j)=eps^{-1}N(s_j)+O(1) with inertia (n,n,0) numerically, Lemma 2.3 Sylvester, Proposition 3.1 determinant/trig classification all correct. Row inertias confirmed numerically at n=4 (row1 (4,0,4); row2 (7,1,0)/(4,1,3); row3 (1,3,4); row4 (2,6,0)/(2,3,3); row5 (1,0,7)). Caveats: imported scalar facts not reproved; minor text slip M_beta(s,T)=0 instead of partial_s M_beta(s,T)=0 in Lemma 2.1(3); uniform O(1) needs compact subinterval of J (stated). Cross-check wave 17B (m4, m3): VERIFIED WITH CORRECTION — statement unchanged; proof-text repairs at Lemma 2.2 line 255 (C1 depends on n) and Remark 3.2 (needs b!=1 and sin(pi a) sin(pi c)>0).
- Source report: `results/census/sources/fractional_krein_space_findings_iii/swarm_smy5elw3c_m7/report.md`; statement lines 73--103; proof lines 379--542.
- Full statement and proof: `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).
- Earlier search record (priority audit, as recorded — a lead, not an exhaustive list): no closer prior found (82 queries 27 Dec 2026: arXiv/zbMATH/Crossref/web incl. Krein-Langer/generalized-Nevanlinna and Loewner-inertia searches); search-relative; proof is elementary 2x2 finite-dimensional linear algebra from archived scalar Krein I m3 Theorem 1 (Krein III m7 report.md lines 73-102, 121-542), not a few-line corollary; later vol IV m6 Cor. 2.1 recovers it as sigma=1

### 5. DG-VI-P4 — Proposition 4 — critical case $\alpha p=1$: multiscale reparametrization still collapses

- Priority-audit wave 10, rank 41; tier B. Proofcheck wave 17: **VERIFIED** (m1). Notes: Statement as stated; proof complete. Construction g_N, change of variables to I_N, far/near split and all bounds re-derived; numerical evaluation of I_N gives N^{p-1}I_N -> 0.488 (p=2), 0.343 (p=3), 1.602 (p=1.5), i.e. Theta(N^{1-p}), consistent with C_p N^{1-p}(1+log N). Caveats: phrase "support of non-constant differences contained in interval NM+1/2" is imprecise (pairs with one point on initial plateau, other beyond T_N); far bound still valid since K(d)<=C e^{-d}; separation M-1>M/2 needs M>=3 (proof says >=4).
- Source report: `results/census/sources_vol1/smy3n6sgg/m4/report.md`; statement lines 266--351; proof lines (within the statement range).
- Full statement and proof: `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).
- Earlier search record (priority audit, as recorded — a lead, not an exhaustive list): No prior found for critical αp=1 multiscale monotone-reparametrization collapse; searched arXiv/zbMATH/Linkup (fractional Sobolev paths, Gagliardo energy curves, alpha p=1); closest Abedi arXiv:2502.12068 (W^\{α,p\} path framework, supercritical 1/p<α<1 only) and Di Nezza-Palatucci-Valdinoci Bull. Sci. Math. 136 (2012) 521-573 (Morrey threshold sp>1); self-contained multiscale proof (not few lines); proofcheck DG-6 verified §2.2.

### 6. B10-26-Result1 — Exact local-current threshold

- Priority-audit wave 12, rank 31; tier B. Proofcheck wave 17: **VERIFIED** (m2). Notes: Checked Lemma 2.1 two-mode criterion signs, Theorem 3.1 Fourier support/D expansion and Case A/B constructions (numeric residual machine precision for N<=12), Lemma 4.1 coefficient formula and strict negativity of aliased DFT for 0<alpha<2, Nyquist residue m_* not in J_R for R<R_* (both parities), existence at R=R_* (odd Case A, even Case B), alpha=2 nearest-neighbour current and N=6 alpha=1 obstruction. Proof-level caveats only (compressed quadratic-form converse; non-explicit Case B coefficients; classical expansion (4.5) imported).
- Source report: `results/census/sources/fractional_quantum_mechanics_findings_ii/swarm_smy530777_m2/report.md`; statement lines 23--42; proof lines 144--237; 253--399.
- Full statement and proof: `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).
- Earlier search record (priority audit, as recorded — a lead, not an exhaustive list): No closer prior found (zbMATH/Crossref/web queries 27 Dec 2026 on discrete fractional Schroedinger continuity/current, finite-cycle fractional Laplacian, aliasing stencil; closest Modanese, Mathematics 6 (2018) 155, DOI 10.3390/math6090155, Zbl 1404.81098, continuum source term; Huang-Oberman arXiv:1611.00164 finite-difference/spectral symbols; Ciaurri-Roncal-Stinga-Torrea, Adv. Math. 330 (2018) 688-738, Zbl 1391.35388, discrete fractional Laplacian). Source report ii/swarm_smy530777_m2 Result 1/Threshold theorem lines 23-39, proof Theorem 3.1 lines 144-236 + Lemma 4.1 lines 253-309 + residue count §5 lines 310-372; proof is not a few-line corollary.

### 7. B06-29-Theorem0.1 — Sharp exterior asymptotics at α=1, d$\ge$2

- Priority-audit wave 12, rank 38; tier B. Proofcheck wave 17: **VERIFIED** (m3). Notes: Poisson transform (1.3)-(1.7), h Taylor coefficients c2=1/(8 eta^3), c3=1/(16 eta^5), A_d equivalence, B_d equality (0.8)=(1.15), signs and O(tau^{-(d+2)}) remainders checked symbolically; numerical radial-Bessel cutoff integral for d=2,3,4 eta=sigma=1 confirms A_d and B_d to <5e-4 at tau=400. No corrections.
- Source report: `results/census/sources/fractional_quantum_mechanics_findings_iv/swarm_smy56e487_m6/report.md`; statement lines 62--98; proof lines 132--441.
- Full statement and proof: `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).
- Earlier search record (priority audit, as recorded — a lead, not an exhaustive list): No prior found for alpha=1, d>=2 exterior expansion A_d sin(eta tau)/tau^d+B_d cos(eta tau)/tau^\{d+1\}+O(tau^\{-d-2\}). Linkup queries: fractional Klein-Gordon cosine kernel/exterior asymptotics/fundamental solution decay; Crossref and zbMATH same terms. Closest hits: Naumkin Nonlinearity 39 (2026) 095016 (orthant boundary problem), Garra-Orsingher-Polito J. Stat. Phys. 2014 (time-fractional model), Malhi-Stanislavova Math. Nachr. 2019 (damped energy decay); archived ii/m6 covers d=1, iii/m5 covers 1<alpha<2 (explicitly excludes alpha=1), v/m8 treats sine kernel.

### 8. B10-26-Theorem3.1 — Local current iff symbol has no aliased modes outside J_R

- Priority-audit wave 12, rank 42; tier B. Proofcheck wave 17: **VERIFIED** (m4). Notes: Lemma 2.1 kernel equation signs, Fourier support, necessity and all Case A/Case B constructions checked; random tests N=3..12 all R satisfy kernel equation to 1.5e-14; N=6 alpha=1 R=1 obstruction residual 0.758. No mathematical correction needed.
- Source report: `results/census/sources/fractional_quantum_mechanics_findings_ii/swarm_smy530777_m2/report.md`; statement lines 144--152; proof lines 153--237.
- Full statement and proof: `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).
- Earlier search record (priority audit, as recorded — a lead, not an exhaustive list): No prior found for finite-cycle range-R local-current iff support of E_hat lies in J_R=\{-R-1,...,R+1\} mod N. Linkup queries: finite-cycle fractional Schrodinger continuity/local current/aliasing; Crossref and zbMATH same. Closest hits: Wei Phys. Rev. E 93 (2016) 066103 (continuum fractional current has source term), archived Part III Theorem 5.1 (infinite lattice Z: local current iff alpha in 2N), archived iv/m1 (nonlocal pair flux), Zoia-Rosso-Kardar Phys. Rev. E 76 (2007) 021116 (GL scheme bounded domains).

### 9. FR-IV-T7.1 — Theorem 7.1 — continuous order limit to $\alpha=1$

- Priority-audit wave 13, rank 32; tier B. Proofcheck wave 17: **VERIFIED** (m5). Notes: Theorem 7.1 lines 481-492, proof 494-525 checked; kernel estimate (2.3), dominated convergence, weak-* limit, maximal-monotonicity and uniqueness all valid; f_n boundedness implicit in uniform convergence/L-infinity convention; numeric checks verify_target21.py.
- Source report: `results/census/sources_vol1/smy3a7b4s/m2/report.md`; statement lines 479--526; proof lines (within the statement range).
- Full statement and proof: `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).
- Earlier search record (priority audit, as recorded — a lead, not an exhaustive list): No prior for the alpha->1 maximal-monotone inclusion limit located; closest: Gomoyunov, Differ. Equat. 56(11) (2020) 1387-1401, Thm 2 (order/data/RHS dependence for general Caputo inclusions) and Roscani-Venturato, arXiv:2001.10846 (derivative convergence); queries in report.md.

### 10. FR-III-T4.1 — Theorem 4.1 — Failure of permanent arrest

- Priority-audit wave 13, rank 36; tier B. Proofcheck wave 17: **VERIFIED** (m6). Notes: theta_1(1.001)=-2.788476307170054312654678916743... <= 1-28 sqrt(10)/(9 pi)=-2.131595... < -1 (direct high-precision Gauss-Legendre quadrature, order 60/80 agree to 1e-10; matches report -2.78847630717). All constants checked: kappa_b(s)>=2b/sqrt(pi) on [1,t0]; E_{1,1/2}(-u)>=7/(9 sqrt(pi))=0.43881>0 on [0,0.1] (min 0.45858 at u=0.1); J(t0)>=28 sqrt(10)/(9 pi)=3.1316>2; theta_1=1-J. Sonine identity (kappa_b*k_b)=1 confirmed by Laplace algebra and by quadrature to 1e-27 at t=0.5,1,1.001. Contradiction argument via Lemma 1.3 (Titchmarsh support) valid after translation by 1; locality: h=xi-theta_1 supported in [1,t0], |xi|<=1 contradicts theta_1<-1 near t0. Routine detail supplied: v>0 on (0,1) via tau=inf{t: v(t)<=0}. No correction needed.
- Source report: `results/census/sources_vol1/smy3a7b4s/m7/report.md`; statement lines 355--495; proof lines (within the statement range).
- Full statement and proof: `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).
- Earlier search record (priority audit, as recorded — a lead, not an exhaustive list): No prior signed-Sonine permanent-arrest counterexample or bound 1-28*sqrt(10)/(9*pi)<-1 located; closest general Sonine-kernel (arXiv:2003.04385) and fractional-inclusion existence literature; explicit family from accepted Prop. 4.1 (smy2y9i43/m1); queries in report.md.

### 11. B05-27-Theorem3.3 — Monotonicity and sharp surface-gravity thresholds

- Priority-audit wave 14, rank 19; tier B. Proofcheck wave 17: **VERIFIED** (m7). Notes: Statement and proof correct. Verified algebra (Riccati, A' and Q2 identities), Q2 positivity, endpoint limits, alpha=3/4 expansion A=-1/3+(32/63)x+O(x^2) and κ limit -4/(21T) symbolically and numerically.
- Source report: `results/census/sources/fractional_cosmology_findings/swarm_smy57uud3_m5/report.md`; statement lines 455--527; proof lines (within the statement range).
- Full statement and proof: `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).
- Earlier search record (priority audit, as recorded — a lead, not an exhaustive list): No closer prior found (search-relative, 27 Dec 2026: zbMATH + Crossref + arXiv/Linkup/Ceramic queries in report.md §3.1/§4; closest: Akbar & Cai PRD 75 (2007) 084003, arXiv:hep-th/0609128, eq. (9) supplies only the apparent-horizon kappa formula; Helou arXiv:1502.04235 eq. (41) supplies only the classical kappa sign-change criterion at w=1/3; fractional-cosmology papers (Debnath-Jamil-Chattopadhyay 2012 Zbl 1241.83076; Gonzalez-Leon-Fernandez-Anaya 2023 arXiv:2303.16409; Rasouli et al. 2026 arXiv:2512.11583) use different models and contain no Phi_alpha monotonicity). No prior for A=q qddot/qdot^2 strictly increasing from (alpha-1)/alpha to +infinity or the sharp alpha=3/4 threshold on the archived Caputo-FLRW profile; proof needs report Lemma 3.1 (l.352-453: hypergeometric Riccati + two-region inequalities), not a few-line corollary; inputs archived fractional_general_relativity_findings.tex Part IV Thm 6 eqs (2.28)-(2.38); internal duplicate none (Vol II m5 l.182 cites it as archived input; its Result 4 uses the A=-1/3 root).

### 12. B05-30-Theorem — Positivity of the fractional de Sitter saddle

- Priority-audit wave 14, rank 24; tier B. Proofcheck wave 17: **VERIFIED WITH CORRECTION** (m8). Notes: Statement true. Lemma 2.1 (M_beta>0, partial_s M>0, partial_r partial_s M<0, strict cross negativity for disjointly supported nonnegative u,v) and Proposition 3.1 (Markov/Kato Q(|q|)<=Q(q), Q(q,q^-)>=Q(q^-)>=0) verified; density extension to X_alpha and nonnegativity test v=q^- are rigorous. Numeric exact-Galerkin checks q(1)=1, q>0 on [0.002,0.998] for alpha in {0.55..0.99}, gamma in {0.1,1,10,100}; low-order truncation sign changes reproduced (alpha=0.6,gamma=10,N=10 min -3.7e-3); sampled G_D>0. CORRECTION at lines 376-384: the claim that Beurling-Deny/Fukushima theory yields a Harnack inequality for irreducible (nonlocal) Dirichlet forms is overstated, and Lemma 5.1(3) is stated for zero-Dirichlet u in X_{alpha,0} whereas q_{gamma,Q}(T)=Q!=0; replace by the standard strong maximum principle for nonnegative weak solutions of the fractional Sturm-Liouville equation L_alpha q+gamma q=0 on (0,T) (or positivity improving of the resolvent plus the local Harnack/strong maximum principle on K compact in (0,T)). No constant/sign/quantifier error. Cross-check wave 17B (m5, m6) still in progress at the time of writing.
- Source report: `results/census/sources/fractional_cosmology_findings/swarm_smy57uud3_m8/report.md`; statement lines 40--58; proof lines 108--385.
- Full statement and proof: `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).
- Earlier search record (priority audit, as recorded — a lead, not an exhaustive list): No closer prior found (search-relative, 27 Dec 2026: zbMATH + Crossref + arXiv/Linkup/Ceramic queries in report.md §3.6/§4; closest: Luchko 2009 JMAA 351 218-223 DOI 10.1016/j.jmaa.2008.10.018 and Luchko 2011 FCAA 14 110-124 DOI 10.2478/s13540-011-0008-6 (maximum principle for time-fractional diffusion, one-sided Caputo in time), Al-Refai & Luchko 2014 FCAA 17 483-498 DOI 10.2478/s13540-014-0181-5 (one-sided RL maximum principle), Li-Raihen-Celik 2025 Rend. Circ. Mat. Palermo (2) 74 DOI 10.1007/s12215-024-01184-3 (Caputo two-point ODE can lose maximum principle), Meng-Stynes 2019 FCAA 22 750-766 DOI 10.1515/fca-2019-0041 (Caputo Green-function positivity for 1<alpha<2), Webb 2026 MMAS 49 17525-17548 DOI 10.1002/mma.70938, Al-Jararha-Al-Refai-Luchko 2024 JDE 413 110-128 DOI 10.1016/j.jde.2024.08.054 and Klimek-Agrawal 2013/Zayernouri-Karniadakis 2013/Dehghan-Mingarelli 2020 (fractional Sturm-Liouville spectral framework); none states positivity of q_\{gamma,Q\} or a Caputo-form Kato inequality / cross-kernel sign lemma). Proof needs report Lemma 2.1 (Caputo cross-kernel sign, l.112-222), Proposition 3.1 (Markov/Kato inequality, l.226-301) and the irreducible Dirichlet-form strong maximum principle (Lemma 5.1), not a few-line corollary; archived smy54b9w9_m1 l.735 explicitly leaves positivity open; no internal duplicate (Vol II m7 l.55 does not claim positivity for alpha>1).

### 13. B12-9-Theorem3.4 — Fractional quantum modularity and cocycle

- Priority-audit wave 16, rank 44; tier B. Proofcheck wave 17: **VERIFIED WITH CORRECTION** (m1). Notes: Parts 1-4, integral (3.4), C^m threshold, real-analyticity at s=0, r_T=0 verified; (3.4) matches definition (0.1) numerically to 1e-13..1e-15 (x=1,1/3; s=0,1,0.25, gamma=(1,1;64,65)). BUT displayed cocycle identity (3.10) is false as written under the standard action: its RHS equals r_{delta gamma}(x), not r_{gamma delta}(x). Counterexample: chi_4, gamma=(1,1;64,65), delta=(1,0;64,1), x=1, s=1: r_{gamma delta}=-249586.81-19496.16i vs RHS=-3731.48-137.16i (=r_{delta gamma}); corrected RHS r_delta(x)+conj(chi_Sh(delta))(c_delta x+d_delta)^{-kappa} r_gamma(delta x) equals r_{gamma delta} to 6e-36. Corrected identity: r_{gamma delta}(x;s)=r_delta(x;s)+conj(chi_Sh(delta))(c_delta x+d_delta)^{-kappa}r_gamma(delta x;s); also fix proof lines 493-496. Literal reading of (3.10) would be REFUTED; one-swap repair.
- Source report: `results/census/sources/fractional_qseries_modular_findings_ii/swarm_smy4wuytj_m1/report.md`; statement lines 465--489; proof lines 490--504.
- Full statement and proof: `results/census/NOT_FOUND_ITEMS.pdf` (search for the item ID).
- Earlier search record (priority audit, as recorded — a lead, not an exhaustive list): NOT FOUND — no prior located for the general Re s>-3/4, weight 1/2-2s family, C^m threshold or parabolic cocycle; closest prior s=0: Bringmann–Rolen, J. Number Theory 161 (2016) 240–254, arXiv:1409.3781 Thm 1.1 (half-integral weight Eichler integral, weight 1/2, real-analytic cocycle) and Goswami–Osburn, Forum Math. 33 (2021) 451–463, arXiv:2012.02457 Thm 1.1 (odd periodic two-point support); fractional-integral context: Pribitkin, Acta Arith. 116 (2005) 43–62; fractional-integral prior/context: Pastor, arXiv:1603.06491 Thm 4 (approximate functional equation/regularity, real α>α0=3/4 for weight 3/2 cusp; not the exact cocycle or Re s>-3/4 range); archived inputs B03-25 Thm 3.1 and Thm 4.1(c).

## Verdict protocol (one verdict per target)

- **NOVELTY SURVIVES** — a genuine fresh search found no prior statement (or immediate corollary) of the result. Required: the list of sources queried with query strings and dates and hit counts, the candidates examined, and for each nearest candidate the reason it falls short (missing hypothesis, different object, weaker conclusion, …). Phrase the finding as “no prior found in searches of [sources] on [date]”, never as a proof of novelty.
- **PRIOR FOUND** — a publication states the result, or directly implies it (immediate corollary, or the same statement after an explicit change of notation/normalisation). Required witness: full locator (authors, title, journal or arXiv/DOI, theorem/proposition/equation/page) and an exact quote, or the short derivation showing it implies the item.
- **VARIANT FOUND** — prior art contains a special case, a general case, or an equivalent reformulation, but not the item as stated. Give the locator, the quote, the dictionary between the two statements, and what (if anything) remains new.
- **UNCERTAIN** — a candidate exists but is inaccessible or ambiguous; say what was verified and what remains open.

A finding without a witness does not count: a PRIOR/VARIANT verdict needs a locator and a quote; a NOVELTY SURVIVES verdict needs the query log and the candidate analysis.

## Search resources and rules

- Sources: zbMATH Open via `.skill/zbmath-query/scripts/zbmath.py` (see `.skill/zbmath-query/SKILL.md`; `search 'au:... ti:...'`, `show <Zbl/arXiv/DOI>`), arXiv (`https://arxiv.org/abs/<id>`, `/html/<id>`, `/pdf/<id>` via curl — the export API often returns 429), Crossref REST (`https://api.crossref.org/works/<doi>`, `works?query.bibliographic=...`), INSPIRE (`https://inspirehep.net/api/literature?q=...`), OEIS (`https://oeis.org/search?q=...&fmt=json`), and general web search where available.
- Use **fresh, different search terms** from the recorded search; search both the statement's keywords and the technical phrases a prior author would use (named objects, constants, the phenomenon). Read the full text of any candidate before classifying it.
- Record every query in `queries.txt` (source | query | date | hits). Respect 429 / Retry-After; do not hammer a site.
- Do **not** edit `results/`, `/opt/mathlib`, or other members' directories; write only under your own `.ultramath/<swarm>/m<k>/`.

Deliverables per member (in `.ultramath/<swarm>/m<k>/`): `report.md` (per target: the item as proofchecked, search strategy, queries and counts, candidates examined with quotes and locators, verdict and reasoning), `novelty.tsv` with header `target_id<TAB>verdict<TAB>witness` (witness = locator + short quote, or for NOVELTY SURVIVES a short summary such as `none found; 34 queries`) and one row per target in worklist order, and `queries.txt`.
