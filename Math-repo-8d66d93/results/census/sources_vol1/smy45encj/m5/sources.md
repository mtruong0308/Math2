# Sources, prior-art audit, and repository overlap

This file accompanies `proof.md`. It records what was checked, with links/DOIs, and separates classical results from the statements claimed as new in this report. All bibliographic entries were checked against arXiv abstract pages, publisher/Crossref records, or the source files when available; where a DOI was not verified, the arXiv link is given.

## 1. Primary sources for the conformal fractional Laplacian

1. **C. R. Graham, R. Jenne, L. J. Mason, G. A. J. Sparling**, “Conformally invariant powers of the Laplacian, I: Existence”, *J. London Math. Soc.* (2) **46** (1992) 557–565. DOI: [10.1112/jlms/s2-46.3.557](https://doi.org/10.1112/jlms/s2-46.3.557).
   - Existence of the GJMS operators \(P_k\) of integer order \(2k\), the local case of \(P_s\). Verified via Wiley/ORA records.
2. **C. R. Graham**, “Conformal powers of the Laplacian via stereographic projection”, *SIGMA* **3** (2007) 121. DOI: [10.3842/SIGMA.2007.121](https://doi.org/10.3842/SIGMA.2007.121).
   - Stereographic-projection construction; relevant to formula (1.6).
3. **C. R. Graham, M. Zworski**, “Scattering matrix in conformal geometry”, *Invent. Math.* **152** (2003) 89–118. DOI: [10.1007/s00222-002-0268-1](https://doi.org/10.1007/s00222-002-0268-1).
   - Defines the conformal fractional Laplacian as a normalized scattering operator on the boundary of a Poincaré–Einstein metric; principal symbol and conformal covariance.
4. **S.-Y. A. Chang, M. d. M. González**, “Fractional Laplacian in conformal geometry”, *Adv. Math.* **226** (2011) 1410–1432. DOI: [10.1016/j.aim.2010.07.016](https://doi.org/10.1016/j.aim.2010.07.016).
   - Dirichlet-to-Neumann interpretation and conformal covariance; fractional Yamabe problem.
5. **J. S. Case, S.-Y. A. Chang**, “On fractional GJMS operators”, *Comm. Pure Appl. Math.* **69** (2016) 1017–1061. DOI: [10.1002/cpa.21564](https://doi.org/10.1002/cpa.21564).
   - Generalized Dirichlet-to-Neumann interpretation of fractional GJMS operators; positivity results.
6. **T. P. Branson**, “Sharp inequalities, the functional determinant, and the complementary series”, *Trans. Amer. Math. Soc.* **347** (1995) 3671–3742. DOI: [10.1090/S0002-9947-1995-1316845-2](https://doi.org/10.1090/S0002-9947-1995-1316845-2) (also DOI [10.2307/2155203](https://doi.org/10.2307/2155203)).
   - Intertwining operator on the sphere and the Gamma-ratio eigenvalue formula; cited by González for \(P_s^{\mathbb S^n}\).
7. **M. d. M. González**, “Recent progress on the fractional Laplacian in conformal geometry”, in *Recent Developments in Nonlocal Theory*, De Gruyter (2017). DOI: [10.1515/9783110571561-008](https://doi.org/10.1515/9783110571561-008); arXiv:[1609.08988](https://arxiv.org/abs/1609.08988).
   - Source checked in TeX form (`\Gamma(\mathcal A+s+1/2)/\Gamma(\mathcal A-s+1/2)`), the eigenvalues, the \(Q\)-curvature formula, the stereographic/singular-integral representation, and the statement that the sphere operator is the boundary scattering operator of the Poincaré ball. It also states that the Poincaré–Einstein filling is non-unique in general, so \(P_s^h\) depends on the filling (not on the conformal class alone).
8. **A. Juhl**, *Families of Conformally Covariant Differential Operators, Q-Curvature and Holography*, Progress in Mathematics **275**, Birkhäuser (2009). DOI: [10.1007/978-3-7643-9900-9](https://doi.org/10.1007/978-3-7643-9900-9).
   - Monograph on conformal families, intertwiners, Q-curvature and holography.
9. **H. A. Chang-Lara, J. C. Fernández, A. Saldaña**, “Fractional \(Q\)-curvature on the sphere and optimal partitions”, arXiv:[2504.16882](https://arxiv.org/abs/2504.16882); *J. London Math. Soc.* (2025), DOI [10.1112/jlms.70366](https://doi.org/10.1112/jlms.70366).
   - Self-contained sphere definition via stereographic projection from \(\mathbb R^N\), explicit spectrum, and fractional \(Q\)-curvature.
10. **J. S. Case**, “The GJMS operators in geometry, analysis and physics”, *J. London Math. Soc.* (2026), DOI [10.1112/jlms.70375](https://doi.org/10.1112/jlms.70375).
    - Recent survey of the GJMS family; useful for the local/integer case.
11. **A. W. Knapp, E. M. Stein**, “Intertwining operators for semisimple groups”, *Ann. of Math.* (2) **93** (1971) 489–578. DOI: [10.2307/1970887](https://doi.org/10.2307/1970887).
    - Uniqueness of spherical principal-series intertwiners; representation-theoretic basis of the rigidity Theorem 2.1.

## 2. Spectral fractional Laplacian on the sphere

12. **P. L. De Nápoli, P. R. Stinga**, “Fractional Laplacians on the sphere, the Minakshisundaram zeta function and semigroups”, *Contemp. Math.* **723** (2019), DOI [10.1090/conm/723/14545](https://doi.org/10.1090/conm/723/14545); arXiv:[1709.00448](https://arxiv.org/abs/1709.00448).
    - Treats \((-\Delta_{\mathbb S^{n-1}})^s\) defined by spectral calculus (heat semigroup/zeta function), pointwise formulas and extension. This is the operator denoted \(A_s\) in `proof.md`, not \(P_s\).
13. **T. P. Branson** (same as [6]) and **M. d. M. González** (same as [7]) give the spectrum of \(P_s^{\mathbb S^n}\) used in Theorem 1.2 and Proposition 1.1; the elementary recurrence proof in §2 of `proof.md` is a cross-check.

## 3. CFT shadow formalism and flat-space nonlocal conformal fields

14. **S. Ferrara, A. F. Grillo, R. Gatto**, “Tensor representations of conformal algebra and conformally covariant operator product expansion”, *Ann. Phys.* **76** (1973) 161–188. DOI: [10.1016/0003-4916(73)90446-6](https://doi.org/10.1016/0003-4916(73)90446-6).
    - Early shadow-operator/shadow-transform formalism.
15. **F. A. Dolan, H. Osborn**, “Conformal partial waves and the operator product expansion”, *Nucl. Phys. B* **678** (2004) 491–507. DOI: [10.1016/j.nuclphysb.2003.11.016](https://doi.org/10.1016/j.nuclphysb.2003.11.016).
    - Shadow formalism and conformal partial waves.
16. **D. Simmons-Duffin**, “The Conformal Bootstrap”, TASI 2015 lectures, arXiv:[1602.07982](https://arxiv.org/abs/1602.07982).
    - Review of CFT kinematics, shadow transform, and conformal blocks.
17. **M. A. Rajabpour**, “Conformal symmetry in non-local field theories”, *JHEP* **06** (2011) 076. DOI: [10.1007/JHEP06(2011)076](https://doi.org/10.1007/JHEP06(2011)076); arXiv:[1103.3625](https://arxiv.org/abs/1103.3625).
    - Flat-space nonlocal free scalar with \((-\Delta)^{\alpha/2}\); conformal symmetry in arbitrary dimension and a local higher-dimensional counterpart. Important distinction: this is the flat-space conformal symmetry of \(P_s^{\mathbb R^d}=(-\Delta)^s\), not the sphere spectral operator \(A_s\). It is not a statement that \(A_s\) on \(S^d\) is conformally covariant.
18. **M. F. Paulos, S. Rychkov, B. C. van Rees, B. Zan**, “Conformal Invariance in the Long-Range Ising Model”, *Nucl. Phys. B* **902** (2016) 246–291. DOI: [10.1016/j.nuclphysb.2015.10.018](https://doi.org/10.1016/j.nuclphysb.2015.10.018); arXiv:[1509.00008](https://arxiv.org/abs/1509.00008).
    - Long-range Ising/fractional Laplacian CFT; absence of a local stress tensor and conformal invariance in the flat-space nonlocal theory.
19. **G. La Nave, P. W. Phillips**, “Fractional Virasoro Algebras”, *Adv. Theor. Math. Phys.* **23** (2019) 1631–1661. DOI: [10.4310/ATMP.2019.v23.n6.a5](https://doi.org/10.4310/ATMP.2019.v23.n6.a5); arXiv:[1704.05065](https://arxiv.org/abs/1704.05065).
    - Nonlocal conformal algebras; distinct from the spectral-sphere problem.
20. **P. Basa, G. La Nave, P. W. Phillips**, “Classification of nonlocal actions: Area versus volume entanglement entropy”, *Phys. Rev. D* **101** (2020) 106006. DOI: [10.1103/PhysRevD.101.106006](https://doi.org/10.1103/PhysRevD.101.106006); arXiv:[1907.09494](https://arxiv.org/abs/1907.09494); and “Fractional Gaussian fields” related literature. Context only.

## 4. AdS/CFT boundary two-point functions, GJMS and holography

21. **E. Witten**, “Anti de Sitter space and holography”, *Adv. Theor. Math. Phys.* **2** (1998) 253–291. DOI: [10.4310/ATMP.1998.v2.n2.a2](https://doi.org/10.4310/ATMP.1998.v2.n2.a2); arXiv:[hep-th/9802150](https://arxiv.org/abs/hep-th/9802150).
    - Bulk-to-boundary propagator and boundary two-point function for a free scalar in \(\mathrm{AdS}_{d+1}\); normalization conventions.
22. **S. S. Gubser, I. R. Klebanov, A. M. Polyakov**, “Gauge theory correlators from non-critical string theory”, *Phys. Lett. B* **428** (1998) 105–114. arXiv:[hep-th/9802109](https://arxiv.org/abs/hep-th/9802109). DOI: [10.1016/S0370-2693(98)00377-3](https://doi.org/10.1016/S0370-2693(98)00377-3) (DOI from publisher record; arXiv link primary).
    - Independent GKPW prescription.
23. **D. E. Díaz**, “Polyakov formulas for GJMS operators from AdS/CFT”, *JHEP* **07** (2008) 103. DOI: [10.1088/1126-6708/2008/07/103](https://doi.org/10.1088/1126-6708/2008/07/103); arXiv:[0803.0571](https://arxiv.org/abs/0803.0571).
    - GJMS operators as residues of the scattering operator / boundary two-point functions; double-trace deformations and anomalies.
24. **F. Bugini, D. E. Díaz**, “Holographic Weyl anomaly for GJMS operators: one Laplacian to rule them all”, *JHEP* **02** (2019) 188. DOI: [10.1007/JHEP02(2019)188](https://doi.org/10.1007/JHEP02(2019)188); arXiv:[1811.10380](https://arxiv.org/abs/1811.10380).
    - One-loop holographic Weyl anomaly for the GJMS family.
25. **G. La Nave, P. W. Phillips**, “Exact Form of Boundary Operators Dual to Interacting Bulk Scalar Fields in the AdS/CFT Correspondence”, arXiv:[1702.00038](https://arxiv.org/abs/1702.00038).
    - Argues that the boundary operator dual to a bulk scalar is an anti-local operator, namely a conformal fractional Laplacian; uses the Caffarelli–Silvestre extension and holographic renormalization. The free-scalar computation in §4 of `proof.md` is a self-contained version with explicit constants.
26. **L. Caffarelli, L. Silvestre**, “An extension problem related to the fractional Laplacian”, *Comm. Partial Differential Equations* **32** (2007) 1245–1260. DOI: [10.1080/03605300600987306](https://doi.org/10.1080/03605300600987306).
    - Local extension of \((-\Delta)^s\) on \(\mathbb R^d\); background for the Poincaré upper half-space and the AdS extension.
27. **P. Basteiro, J. Elfert, J. Erdmenger, H. Hinrichsen**, “Fractional Klein–Gordon Equation on \(\mathrm{AdS}_{2+1}\)”, *J. Phys. A* **55** (2022) 364002. DOI: [10.1088/1751-8121/ac82d5](https://doi.org/10.1088/1751-8121/ac82d5); arXiv:[2201.10870](https://arxiv.org/abs/2201.10870). It defines a covariant fractional Klein–Gordon equation and fractional Laplace–Beltrami operator *in the bulk* on \(\mathrm{AdS}_{2+1}\) and computes its kernel and two-point propagator; it is not the boundary scattering operator \(P_\nu\) computed here, and there is no overlap with the free bulk scalar boundary kernel.

## 5. Repository overlap (checked)

* `results/fractional_quantum_mechanics_findings.tex`, Part IV: space-fractional Klein–Gordon equation on flat space/torus, positive energy/unitary flow, finite propagation only for \(\alpha=2\), superluminal thresholds. Not conformal fractional geometry, not \(P_s\), no shadow transform or AdS boundary operator.
* `results/fractional_calculus_survey.tex`: definitions and equivalences for \((-\Delta)^s\) on \(\mathbb R^d\), bounded-domain spectral vs integral fractional Laplacians, Caffarelli–Silvestre extension, numerical schemes. It mentions bounded-domain differences but does not treat the conformal fractional Laplacian on \(S^d\).
* `results/fractional_calculus_verified_theorems.tex`, Part IV (GR-2, fractional conformal initial data, member m8 of an earlier swarm): explicitly says (open points, item 2) that “the conformal fractional Laplacian on \(S^2\) differs from the Euclidean multiplier and is outside the present definition”; uses \((-\Delta)^s\) in a fixed conformally flat chart. It cites Chang–González 2011 as the genuinely conformal operator. No spectrum, no-go, shadow identity, or AdS computation.
* `results/fractional_calculus_survey.tex` and `fractional_calculus_candidate_novel_theorems.tex`, `novelty_audit_26_theorems.md`: no statement of Proposition 1.1, Theorems 1.2, 2.1, 2.3, 3.1, or the AdS boundary kernel here.
* `results/padic_adelic_kk_paper.tex`, `results/adelic_kk_findings/`: p-adic/adelic Kaluza–Klein; unrelated.
* `results/fractional_operator_spectral_theory_findings.tex`, `fractional_pde_findings.tex`, `fractional_differential_geometry_findings.tex`: spectral theory of powers, fractional PDE, fractional geometry; none contains the \(S^d\) conformal fractional operator, its no-go classification, the shadow identity, or the \(P_\nu\) AdS boundary computation.

**Conclusion on repository overlap:** the results in `proof.md` are not duplicates of existing repository results. The repository's GR-2 open-point remark explicitly leaves the conformal fractional Laplacian as an open direction.

## 6. Novelty audit (what is and is not claimed as new)

**Known/classical (not claimed as new):**
* \(P_s\), its Weyl covariance, its spectrum \(\Gamma(k+d/2+s)/\Gamma(k+d/2-s)\) on \(S^d\), its GJMS integer case, its identification with boundary scattering operators [1–11].
* \(P_s^{\mathbb R^d}=(-\Delta)^s\), the Riesz kernel constants, the Funk–Hecke/Gegenbauer expansion [1–7, 12].
* Shadow formalism in CFT [14–16], and the statement that the shadow integral is a fractional Laplacian/Riesz potential — the operator identity \(S_\Delta=P_{d/2-\Delta}\) is the exact normalized form of this standard fact.
* Free scalar AdS bulk-to-boundary propagator, Bessel mode expansion, and the fact that the boundary two-point kernel is a conformal fractional Laplacian/GJMS operator [21–26].
* Flat-space conformal invariance of the free nonlocal scalar \((-\Delta)^s\) and the absence of a local stress tensor [17,18].

**Statements we did not find in this form in the checked literature (presented as the findings of this report):**
1. **Theorem 2.3**: sharp classification/no-go for the **spectral** fractional Laplacian \((-\Delta_{S^d})^s\): conformal covariance holds iff \((d,s)=(1,1/2)\) or \((2,1)\) among \(0<s\le1\) (only \((1,1/2)\) for \(0<s<1\)). This is a statement about the spectral operator on the round sphere, distinct from the known flat-space conformal symmetry of \((-\Delta_{\mathbb R^d})^s\).
2. **Exact intertwining defect formulas (2.13)–(2.16)**, including the critical-order coefficient \(\chi_d=[2(d+1)]^{d/2}-(d+1)d^{d/2}\), which shows failure for all \(d\ge3\) at \(s=d/2\).
3. **Exact sphere kernel/shadow dictionary with constants** (1.9), (3.4)–(3.8), (3.11)–(3.12): \(\kappa_{d,\Delta}[2\sin(\theta/2)]^{-2\Delta}\) is the kernel of \(P_{\Delta-d/2}^{S^d}\); \(S_\Delta=P_{d/2-\Delta}=K_\Delta^{-1}\) exactly; the \(d=1\) Fourier series is checked to \(10^{-25}\).
4. **The positivity strip criterion** \(-d/2<s<d/2\) on \(S^d\) with the exact single-negative-mode statement for \(d/2<s<d/2+1\), and its consequence for the holographic window \(0<\nu<d/2\) versus \(\nu>d/2\).
5. **The self-contained AdS boundary finite-part formula (4.8)–(4.12)** with the explicit coefficient \(\mathcal N_\nu=-d2^{-2\nu}\Gamma(-\nu)/\Gamma(\nu)\) in the stated convention and its numerical checks. The overall normalization is convention-dependent; the operator identity \(W_{\rm ren}\propto\langle\phi_0,P_\nu\phi_0\rangle\) is standard.

**Not claimed:** novelty of the GJMS/scattering operator, of the shadow formalism, of the AdS/CFT scalar two-point function, or of the flat-space conformal invariance of \((-\Delta)^s\). No claim is made about a “fractional replacement” of QFT or string theory, nor about interacting or Lorentzian models.

## 7. Note on the d8 audit

The d8 member of this swarm posted prior-art notes (board direction d8) including:
* Albeverio–Gottschalk and Duch–Gubinelli–Rinaldi on reflection positivity/fractional \(\Phi^4_3\) (not used here; no overlap with our Euclidean conformal operator classification);
* Rajabpour 2011, Paulos–Rychkov–van Rees–Zan 2016, and La Nave–Phillips on nonlocal conformal theories/fractional Virasoro (cited above; distinguished from our spectral-sphere no-go);
* the terminology warning that “fractional superstring”, “fractional supersymmetry”, “fractional spin/statistics”, and “fractional dimension” mean different things (we do not use these terms in a physical identification; our \(s\) is an operator order only).
We checked these notes and incorporated the relevant conformal/AdS references. The d8 note itself does not contain the spectral-sphere no-go, the kernel/shadow operator identity, or the positivity-window results proved here.
