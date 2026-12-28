# Priority audit — WAVE 6 (fractional calculus and PDE — the volume-I book `fractional_pde_findings`, 59 targets): final table (27 Dec 2026)

All eight directions of swarm `smy66vb1n` are accepted (8/8). Wave 6 audited **all 59 theorem-type statements** of the
compiled volume-I book `fractional_pde_findings` (swarm `smy3j7b6h`, 8 accepted reports), which is not in the census
(companion `.ultramath/`; copies in `results/census/sources_vol1/smy3j7b6h/m1..m8/`). Targets ordered by distinctiveness in
`NEXT_PRIORITY_TARGETS_WAVE6.md`; statuses are search-relative only.

## Final counts

| status | count |
|---|---:|
| PRIOR | 8 |
| KNOWN VARIANT | 23 |
| ELEMENTARY | 28 |
| NOT FOUND | 0 |
| **total** | **59** |

## Combined priority-audit counts, waves 1–6

| wave | targets | PRIOR | KNOWN VARIANT | ELEMENTARY | NOT FOUND |
|---|---:|---:|---:|---:|---:|
| wave 1 | 26 | 4 | 3 | 19 | 0 |
| wave 2 | 14 | 0 | 3 | 11 | 0 |
| wave 3 | 59 | 2 | 14 | 43 | 0 |
| wave 4 | 44 | 3 | 5 | 36 | 0 |
| wave 5 | 56 | 4 | 20 | 27 | 5 |
| wave 6 | 59 | 8 | 23 | 28 | 0 |
| **total** | **258** | **21** | **68** | **164** | **5** |

(Wave-1/2/3/4/5 counts from `PRIORITY_AUDIT_NEW26.md`, `PRIORITY_AUDIT_WAVE2.md`, `PRIORITY_AUDIT_WAVE3.md`, `PRIORITY_AUDIT_WAVE4.md`, `PRIORITY_AUDIT_WAVE5.md`. Waves 7–10 are still running.)

## Slices

| slice | member | ranks | targets | PRIOR | KNOWN VARIANT | ELEMENTARY | NOT FOUND |
|---|---|---|---:|---:|---:|---:|---:|
| Wave6-A | m1 | 1–8 | 8 | 3 | 3 | 2 | 0 |
| Wave6-B | m2 | 9–16 | 8 | 0 | 5 | 3 | 0 |
| Wave6-C | m3 | 17–24 | 8 | 1 | 4 | 3 | 0 |
| Wave6-D | m4 | 25–31 | 7 | 2 | 1 | 4 | 0 |
| Wave6-E | m5 | 32–38 | 7 | 0 | 2 | 5 | 0 |
| Wave6-F | m6 | 39–45 | 7 | 0 | 2 | 5 | 0 |
| Wave6-G | m7 | 46–52 | 7 | 2 | 2 | 3 | 0 |
| Wave6-H | m8 | 53–59 | 7 | 0 | 4 | 3 | 0 |

## Target statuses

| rank | tier | target | status | source |
|---:|---|---|---|---|
| 1 | A | PDE-I-T2.2 | KNOWN VARIANT | Caffarelli-Stinga 2016, Ann. IHP Anal. Non Lin. 33, 767-807, Thm 1.3(2) (arXiv:1409.7721): spectral solution ~ dist*\|ln dist\| at s=1/2; archived survey results/fractional_calculus_survey.tex L370/L413; exact series (2.13) and constants 2/pi, 2/pi(1+log(4/pi)) by elementary log-cot Fourier series |
| 2 | A | PDE-I-T2.1 | PRIOR | Dyda 2012, Fract. Calc. Appl. Anal. 15, 536-555, Thm 1 eq. (5) with d=1, alpha=1, p=alpha/2=1/2 (arXiv:1103.3387): Delta^{1/2}(1-x^2)_+^{1/2}=-1, i.e. (-Delta)^{1/2} sqrt(1-x^2)=1 on (-1,1); p=alpha/2 case attributed there to Getoor 1961, Trans. Amer. Math. Soc. 101, 75-90 |
| 3 | A | PDE-II-T3.4 | KNOWN VARIANT | Hanneken-Vaught-Achar 2007, Adv. Fractional Calculus (Springer), 15-26, doi:10.1007/978-1-4020-6042-7_2: iteration formula and tables for the number of real zeros of E_alpha, 1<alpha<2; Duan-Wang-Fu 2014, Fract. Calc. Appl. Anal. 17, 10-22; Pskhu 2005, Math. Notes 77, 546-552; certified count 3 with brackets at alpha=3/2 is the refinement |
| 4 | A | PDE-V-T3 | PRIOR | Kow-Lin-Wang 2022, SIAM J. Math. Anal. 54, 3379-3419, Lemma 3.1 (arXiv:2105.11324): (d_t^2+(-Delta)^s+V)u=0 has no finite speed of propagation for 0<s<1; V=m^2 is (W_{s,m}) |
| 5 | A | PDE-VII-T5 | KNOWN VARIANT | Bogdan-Dyda 2011, Math. Nachr. 284, 629-638, Thm 1.1 = Frank-Seiringer 2010, Around the Research of V. Maz'ya I, Thm 1.1 (p=2): sharp censored half-space constant kappa_{d,alpha}=D_{d,2,s}/2; restricted constant C_+(s)=(c_{d,s}/2)(D_{d,2,s}+B_{d,s}/s)=Gamma(s+1/2)^2/pi, B_{d,s}=pi^{(d-1)/2}Gamma((1+2s)/2)/Gamma((d+2s)/2) (checked to 25 digits, d=1,2,3) |
| 6 | A | PDE-II-T6.4 | PRIOR | Fujita 1990, Osaka J. Math. 27, 309-321 and 797-804; Luchko-Mainardi-Povstenko 2013, Comput. Math. Appl. 66, 774-784 (arXiv:1201.5313), Sec. 2.2 around eq. (9): support of the Green function of the time-fractional diffusion-wave equation is not compact on R for each t>0, 1<alpha<2 (nu=alpha/2 in (1/2,1)) |
| 7 | A | PDE-I-T4.2 | ELEMENTARY | explicit boundary asymptotics of Part I Thms 2.1/2.2 + classical Sobolev criterion for delta^{1/2} (t<1) and (delta log delta)' (t<3/2), Lemma 4.1 / Bessel Fourier decay; prior qualitative law Caffarelli-Stinga 2016 Thm 1.3(2); no proofcheck package for Part I |
| 8 | A | PDE-IV-T3 | ELEMENTARY | exact boundary-layer scaling delta=t^{alpha/2}, q_t -> G_alpha and dominated convergence from Part IV Thm 2, Euler-Maclaurin (Lemma 2.4), classical Mellin formula; prior context Stynes-O'Riordan-Gracia 2017, SIAM J. Numer. Anal. 55, Thm 2.1; proofcheck PDE-2 verified Theorem 3 |
| 9 | A | PDE-IV-T4 | KNOWN VARIANT | McLean, ANZIAM J. 52(2) (2010), 123-138, Theorem 4.1, DOI 10.1017/S1446181111000617 (r=2gamma, mu=2, nu=alpha); converse and 1-D H^{3/2} trace step elementary |
| 10 | A | PDE-VI-T4.2 | KNOWN VARIANT | Kaleta & Sztonyk, Trans. Amer. Math. Soc. 371(9) (2019), 6627-6663, Theorem 1 and Section 6.2 Theorem 4, DOI 10.1090/tran/7538 (alpha=2s, m=lambda^{2s}); explicit constant via Pollard/Laplace |
| 11 | A | PDE-VI-T5.3 | ELEMENTARY | Polar integral of the Theorem 4.2/4.3 tail (Kaleta & Sztonyk 2019 Theorem 1/Section 6.2 for the tail); no closer prior endpoint criterion found |
| 12 | A | PDE-III-T4.1 | ELEMENTARY | Dyda, Kuznetsov & Kwasnicki, Constr. Approx. 45 (2017), 427-448, Corollary 3(i), DOI 10.1007/s00365-016-9336-4 (d=1, alpha=-2s, rho=0, sigma=1-s) + elementary scale/convexity |
| 13 | A | PDE-III-T5.1 | KNOWN VARIANT | Silvestre, Comm. Pure Appl. Math. 60(1) (2007), 67-112, Section 3, DOI 10.1002/cpa.20153 (n=1, s>1/2 impossibility); s=1/2 logarithmic endpoint elementary |
| 14 | A | PDE-VIII-T2.4 | KNOWN VARIANT | Duo, Lakoba & Zhang, Symmetry 13(8) (2021), art. 1394, Theorem 1 and Eqs. (10)-(14), DOI 10.3390/sym13081394 (L=2pi dictionary lambda_k=k, mu_l=m) |
| 15 | A | PDE-VIII-T2.6 | KNOWN VARIANT | Duo, Lakoba & Zhang, Symmetry 13(8) (2021), art. 1394, Theorem 1/Eqs. (10)-(14), DOI 10.3390/sym13081394; continuous R^d equality segment and no-positive-threshold clause elementary |
| 16 | A | PDE-II-T4.1 | ELEMENTARY | Classical E_alpha(-x) asymptotic/zero sign + spectral mode E_alpha(-lambda_1 t^alpha) phi_1; cf. Huang & Liu, arXiv:2209.14762, Theorem 2.1/Corollary 1, and Hanneken et al. (2007), Zbl 1124.33020 |
| 17 | A | PDE-V-T5 | ELEMENTARY | Part V (m6) Theorem 4/Lemma 3.2 + classical Riesz-kernel Fourier transform (Stein-Weiss 1971; Landkof 1972 Ch. II); no closer prior found |
| 18 | A | PDE-V-T2 | PRIOR | Evans PDE 2nd ed. (2010) §2.4.3 Theorem 6 p. 84 and §12.6 Problem 2 p. 692 (Klein-Gordon energy); Derezinski-Siemssen Pure Appl. Anal. 1 (2019) 215-261 arXiv:1709.03911 Appendix E Theorem E.1 |
| 19 | A | PDE-VI-T4.3 | KNOWN VARIANT | Zolotarev 1986 §2.5 (1D exact stable tail); Chen-Kim-Song Ann. Probab. 40 (2012) 2483-2538 eq. (2.1) (constant A(d,-alpha)=C_{0,d,s}) and two-sided heat-kernel estimate; Landkof 1972 Ch. II; Bogdan-Grzywny-Ryznar 2014 §1 (vague p_t/t->nu) |
| 20 | A | PDE-IV-T2 | KNOWN VARIANT | McLean ANZIAM J. 52 (2010) 123-138 §6 (MPI Preprint 64-2010 pp. 15-17): profile Psi, M-Wright M_{nu/2}, boundary constant 1/Gamma(1-nu/2); Sakamoto-Yamamoto 2011 Theorem 2.3 for interval spectral series |
| 21 | B | PDE-V-T1 | KNOWN VARIANT | Evans PDE 2nd ed. (2010) §4.3.1 eq. (26) p. 194, §12.6 Problem 2 p. 692, §12.1.1 Theorem 1 p. 660 (s=1); fractional 0<s<1 same Fourier-multiplier formula (cf. Wang-Fan J. Inequal. Appl. 2024 eq. (1.1)) |
| 22 | B | PDE-I-P3.1 | ELEMENTARY | Part I (m8) Theorems 2.1-2.2 + Parseval and classical sums (G, 7*zeta(3)/8, pi^4/96); u_I formula prior in Dyda Fract. Calc. Appl. Anal. 15 (2012) 536-555; no prior for invariant bundle found |
| 23 | B | PDE-II-T2.2 | KNOWN VARIANT | Sakamoto-Yamamoto J. Math. Anal. Appl. 382 (2011) 426-447 Theorem 2.3 (quoted in Loreti-Sforza arXiv:2007.13581 eq. (29)); abstract Hilbert-space form of same series |
| 24 | B | PDE-II-C2.3 | ELEMENTARY | Part II (m3) Lemma 2.1(3),(5) (series and eq. (2.7)) + classical Mittag-Leffler series (Gorenflo et al. 2020); no closer prior located |
| 25 | B | PDE-II-P3.3 | PRIOR | Diethelm & Usman arXiv:2612.17506v1 Thm 12 p.5; Diethelm GPCO-2026 slides 31-32; Hanneken-Achar-Vaught 2013 Adv. Math. Phys. 421685; Eloe-Li 2025 Integral Transforms Spec. Funct. 36, 776-806; Pskhu 2005 Math. Notes 77, 546-552 Thm 2 |
| 26 | B | PDE-II-P4.2 | ELEMENTARY | m3 report Lemma 3.2 + Lemma 2.1(4) + Gamma identities; classical Mittag-Leffler asymptotics (Podlubny 1999; Gorenflo et al. 2020); no closer prior found |
| 27 | B | PDE-II-T5.1 | ELEMENTARY | m3 report Prop 3.3 + Thm 2.2/4.1 (E(t)=E_alpha(-lambda_1 t^alpha)^2) + real analyticity at first zero; no closer prior found |
| 28 | B | PDE-II-P6.2 | PRIOR | Luchko-Mainardi-Povstenko 2013 Comput. Math. Appl. 66, 774-784 Eq. (9) (arXiv:1201.5313v3 p.7), x=0, nu=alpha/2; Mainardi 1996 Appl. Math. Lett. 9(6), 23-28 |
| 29 | B | PDE-II-T6.3 | KNOWN VARIANT | Kim-Lim 2016 J. Korean Math. Soc. 53, 929-967 Thm 2.3 Eq. (2.17) + Kemppainen 2021 Math. Methods Appl. Sci. 44, 2468-2486 (arXiv:1906.04779v1) Thm 2.8, Lemma 3.1, Remark 3.2; dictionary beta_KL=s, beta_K=2s; Schneider-Wyss 1989 J. Math. Phys. 30, 134-144 |
| 30 | B | PDE-III-C4.2 | ELEMENTARY | m7 report Thm 4.1 Eqs. (4.1)-(4.3) + Beta integral; no closer prior found; proofcheck PDE-1 VERIFIED (VERDICT.md) |
| 31 | B | PDE-III-P4.3 | ELEMENTARY | m7 report Lemma 3.1 Sonine moments + endpoint derivative asymptotics; no closer prior found; proofcheck PDE-1 VERIFIED (VERDICT.md) |
| 32 | B | PDE-III-C5.2 | ELEMENTARY | Landkof 1972, §II.3.13 pp. 163–164 & Appendix pp. 399–400; archived m7 Thms 4.1, 5.1 (proofcheck PDE-1 verified) |
| 33 | B | PDE-IV-T1 | KNOWN VARIANT | Luchko, Fract. Calc. Appl. Anal. 15 (2012) 141–160, eq. (29) & Thms 1, 4, DOI 10.2478/s13540-012-0010-7, arXiv:1111.2961 |
| 34 | B | PDE-IV-T5 | KNOWN VARIANT | Loreti–Sforza–Yamamoto, arXiv:2307.16665 Lemma 3 & exp. (3.1); Inverse Probl. Imaging 20 (2026) 261–289, DOI 10.3934/ipi.2025025 |
| 35 | B | PDE-IV-T6 | ELEMENTARY | Mainardi–Mura–Pagnini–Gorenflo, J. Vib. Control 14 (2008) 1267–1290, App. A (A.7)–(A.9), arXiv:cond-mat/0701132; Podlubny 1999 |
| 36 | B | PDE-IV-C4.1 | ELEMENTARY | spectral series + large-x Mittag-Leffler asymptotic (m1 Thm 1/Thm 4); no closer prior found |
| 37 | B | PDE-IV-C4.2 | ELEMENTARY | spectral series + classical zero-extension H^{3/2} jump criterion (m1 Thm 1/Thm 4); no closer prior found |
| 38 | B | PDE-V-T4 | ELEMENTARY | Fourier solution + Riesz homogeneous-distribution transform (Landkof 1972; Riesz 1938); no closer prior found |
| 39 | B | PDE-V-T6 | ELEMENTARY | no closer prior found; derived in 5 lines from archived Part V Thm 1 eq. (1.1) + Lemma 3.2 tail bound (m6 report lines 63-93, 249-317; proof 399-418); no proofcheck package for Part V |
| 40 | B | PDE-V-T7 | KNOWN VARIANT | Mainardi-Luchko-Pagnini, Fract. Calc. Appl. Anal. 4 (2001) 153-192, Zbl 1054.35156, arXiv:cond-mat/0702419, eqs. (3.5),(3.8),(6.6),(7.8) at alpha=1,beta=2,theta=0; Luchko, Theory Probab. Math. Stat. 98 (2019) 127-147, arXiv:1802.04752, eqs. (17),(22),(32); dictionary X=\|x\|/t^{1/s}, K_{1/2}(t,x)=t^{-2}K^0_{1,2}(x/t^2); no explicit Fresnel closed-form prior found |
| 41 | B | PDE-V-C7.1 | ELEMENTARY | no closer prior found for this direct check; 4-line Taylor expansion of archived Part V Thm 7 eq. (5.1) with A_{1,1/2}=1/pi (m6 report lines 497-511); leading term and O(\|x\|^-4) also follow from MLP 2001 eq. (7.8) at alpha=1,beta=2,theta=0; no proofcheck package for Part V |
| 42 | B | PDE-V-P7.2 | ELEMENTARY | classical d'Alembert/Fourier transform of 1D wave equation (Evans, PDE 2nd ed. sec. 2.4); MLP 2001 eq. (4.35) records G^0_{2,2}=[delta(x-t)+delta(x+t)]/2; A_{d,s}->0 from Gamma(1-s) pole (m6 report lines 513-526); no proofcheck package for Part V |
| 43 | C | PDE-VI-T2.3 | KNOWN VARIANT | Byczkowski-Malecki-Ryznar, Trans. Amer. Math. Soc. 361 (2009) 4871-4900, Zbl 1181.60121, arXiv:math/0612176, eq. (6) and Lemma 2.3 eq. (9); Chen-Kim-Song, Ann. Probab. 40 (2012) 213-244, Zbl 1235.60101, arXiv:0908.1509, eqs. (1.1),(2.13),(2.15), Remark 1.2(i); dictionary alpha=2s, m=lambda^{2s}, m^{1/alpha}=lambda; PDE-3 sec. 3 checked (c),(d), sec. 2.1 derived (2.5) |
| 44 | C | PDE-VI-C4.4 | ELEMENTARY | no closer prior for the stated checks; 3-line algebra from Part VI Thm 6.1 (prior: Byczkowski-Malecki-Ryznar 2009 Lemma 2.1 eq. (7)) + K_1 asymptotics (BMR 2009 eqs. (3),(5); DLMF 10.40.2) + C_{0,1,1/2}=1/pi (m2 report lines 440-450); PDE-3 sec. 3 explicitly checked |
| 45 | C | PDE-VI-T5.1 | ELEMENTARY | no closer prior found for explicit moment polynomials; derived by differentiation under the integral from Part VI sec. 1.1 multiplier + exponential tail Thm 4.2 and binomial expansion (m2 report lines 490-512; SymPy re-check); PDE-3 sec. 3 explicitly checked |
| 46 | C | PDE-VI-T5.2 | KNOWN VARIANT | Classical isotropic α-stable moment criterion with α=2s: Sato (1999) Thm 25.3; exact tail Pólya (1923)/Blumenthal–Getoor (1960) with A_{d,2s}=C_{0,d,s} (Cygan–Grzywny–Trojan arXiv:1504.08358 eqs. (2)–(3); Bogdan–Grzywny–Ryznar JFA 266 (2014)); tempered case Rosiński (2007) Prop. 2.3(i)–(iii); PDE-3 candidate 3 verified |
| 47 | C | PDE-VI-T6.1 | PRIOR | Gradshteyn–Ryzhik, Table of Integrals, Series, and Products, 8th ed. (Academic Press 2014/15), entry 3.914.1 p. 494 (= ET I 16(26)): ∫₀^∞ e^{−β√(γ²+x²)}cos(bx)dx = (βγ/√(β²+b²))K₁(γ√(β²+b²)) with β=t, γ=λ, b=ξ, times e^{tλ}/π |
| 48 | C | PDE-VI-C6.2 | ELEMENTARY | Corollary of PDE-VI-T6.1 + DLMF 10.30.2 (K₁(z)~1/z) and 10.40.2 (K₁(z)~√(π/2z)e^{−z}); λ↓0 limit = classical Cauchy density t/(π(x²+t²)); tail = (4.5) at d=1, s=1/2; no closer prior found |
| 49 | C | PDE-VI-T7.1 | ELEMENTARY | Spectral functional calculus in Dirichlet basis (n², sin nx) (eigenvalues immediate) + subordination (7.6)–(7.7) and positivity of Dirichlet heat kernel + one-line calculus for μ_n; no prior stated list found (zbMATH/web, 27 Dec 2026); PDE-3 auxiliary check, correction "spectral gap"→principal eigenvalue |
| 50 | C | PDE-VII-P3 | KNOWN VARIANT | Bianchi–Brasco–Zagati arXiv:2209.03012 / Math. Ann. 390 (2024) Prop. 4.3, Rem. 4.5, Prop. 4.4(2) (p=2: λ(β)=2C_s(β)/c_{1,s}; λ≥0 ⟺ s−1≤β≤s; λ(s)=0) + Iannizzotto–Mosconi–Squassina arXiv:1411.2956 / Rev. Mat. Iberoam. 32 (2016) Lemmas 3.1–3.2 (x_+^s, x_{N,+}^s harmonic); Bogdan–Dyda arXiv:0807.1825 proof of Thm 1 (regional analogue) |
| 51 | C | PDE-VII-T4 | PRIOR | Frank–Seiringer, in Around the Research of V. Maz'ya I, Int. Math. Ser. 11, Springer 2010, 161–167, Thm 1.2 with p=2, c₂=1, and Thm 1.1 (D_{N,2,s}); dictionary Q_s=(c_{d,s}/2)(E+(c_d/s)∫_H u²x_d^{−2s}), c_d=π^{(d−1)/2}Γ(s+1/2)/Γ(s+d/2); d=1 literally Jakubowski–Maciocha arXiv:2206.05157 / Probab. Math. Statist. 43 (2023) Thm 1.3 at β=1/2 |
| 52 | C | PDE-VII-T6 | ELEMENTARY | Plancherel + Beta/duplication computation: v̂(ξ)=Γ(α+1)(ε+iξ)^{−α−1}, Q_s(v)=(Γ(α+1)²/2π)ε^{−2η}B(s+1/2,η), quotient = Γ(s+1/2+η)Γ(s+1/2)/(√π Γ(η+1/2)); exponent-shift trial family prior in Bianchi–Brasco–Zagati §1.4/Thm 6.2, sharpness prior in Bogdan–Dyda 2011 / Frank–Seiringer 2010; no prior exact quotient found |
| 53 | C | PDE-VII-C7 | ELEMENTARY | m4 report.md Cor. 7 lines 556-568, derived from m4 Thm 4 eq (3.4) + Lemma 1 eq (2.2); prior inequality FMT 2013 Thm 1.5(i) eq (1.26)/Thm 1.6(iii) eq (1.33) and JM 2023 Thm 1.3 eq (14); no prior restricted-form non-attainment found (about 36 queries, 27 Dec 2026) |
| 54 | C | PDE-VII-P8 | KNOWN VARIANT | Kwasnicki 2019 Handbook Fract. Calc. Appl. 1, DOI 10.1515/9783110571622-007, Thm 3.1 (power formula; d=1, order 2s, exponent alpha) + Herbst 1977 CMP 53 285 & Frank-Seiringer 2008 JFA 255 3407 eq (1.6) (C_H); m4 Prop. 8 (5.1)-(5.4); gap (5.4) elementary gamma algebra, no exact prior found |
| 55 | C | PDE-VII-P9 | ELEMENTARY | m4 report.md Prop. 9 lines 691-703 eq (6.1), direct evaluation of C_+(s)=Gamma(s+1/2)^2/pi using Gamma(1/2)=sqrt(pi), Gamma(3/2)=sqrt(pi)/2, Gamma(1)=1; C_+ formula prior FMT 2013 Thm 1.5/1.6 and JM 2023 Thm 1.3 eq (14) |
| 56 | C | PDE-VIII-T2.1 | KNOWN VARIANT | Duo-Lakoba-Zhang, Symmetry 13 (2021) 1394, DOI 10.3390/sym13081394, eqs (1)-(6) (model, mass/energy conservation, plane wave omega=\|lambda_k\|^alpha+gamma\|a\|^2); dictionary gamma=1, a=A, lambda_k=k, L=2pi; exact torus values direct substitution; m5 Thm 2.1 |
| 57 | C | PDE-VIII-P2.2 | KNOWN VARIANT | Duo-Lakoba-Zhang, Symmetry 13 (2021) 1394, DOI 10.3390/sym13081394, eqs (10)-(13) (G_l, Lambda_l^pm, Delta_l=-S_l(S_l+4gamma\|a\|^2), growth iff Delta_l>0); dictionary gamma=1, a=A, lambda_k=k, mu_l=l (L=2pi), G_m=-iM_m, Delta_DLZ=-Delta_m5, Lambda^pm=-i mu_mp; Delta=0 Jordan clause elementary in m5 Prop. 2.2 |
| 58 | C | PDE-VIII-C2.5 | KNOWN VARIANT | Duo-Lakoba-Zhang, Symmetry 13 (2021) 1394, DOI 10.3390/sym13081394, Thm 1(iii) condition (14) at gamma=1, \|a\|=A, L=2pi, \|lambda_k\|=1, plus eigenvalue eq (11); yields A_c=1/2 sqrt(2-2^alpha), alpha_c=log2(2-4A^2), gamma(A,alpha); m5 Cor. 2.5 |
| 59 | C | PDE-VIII-P2.7 | ELEMENTARY | m5 report.md Prop. 2.7 lines 367-438 parts (a)-(d), elementary substitution into m5 Prop. 2.2 / DLZ 2021 eqs (10)-(12): k=m=1 alpha=1 Jordan solution; k=m=1 0<alpha<1 eigenvector; A=A_c Jordan; alpha=1/2 k=4 m=5 S=0; no prior explicit solutions found (27 Dec 2026) |

## Notes

- Slice reports: `.ultramath/smy66vb1n/m1, m2, m3, m4, m5, m6, m7, m8` (`report.md`, `next_status.tsv`).
- Proofcheck packages: **PDE-1** (Part III, m7), **PDE-2** (Part IV, m1), **PDE-3** (Part VI, m2), all VERIFIED WITH CORRECTION for selected candidate theorem packages (`results/proofcheck/`); Parts I, II, V, VII, VIII have no package. Proofcheck coverage recorded per target.
- PRIOR items (8): `PDE-I-T2.1` (rank 2; Dyda 2012 Thm 1 eq. (5) at d=1, α=1, p=α/2=1/2; Getoor 1961); `PDE-V-T3` (rank 4; Kow–Lin–Wang 2022 Lemma 3.1, arXiv:2105.11324); `PDE-II-T6.4` (rank 6; Fujita 1990; Luchko–Mainardi–Povstenko 2013 §2.2); `PDE-V-T2` (rank 18; Evans §2.4.3 Thm 6 + §12.6 Problem 2; Dereziński–Siemssen); `PDE-II-P3.3` (rank 25; Diethelm–Usman arXiv:2612.17506v1 Thm 12); `PDE-II-P6.2` (rank 28; Luchko–Mainardi–Povstenko 2013 eq. (9) at x=0, ν=α/2); `PDE-VI-T6.1` (rank 47; Gradshteyn–Ryzhik 8th ed. 3.914.1 p. 494, dictionary β=t, γ=λ, b=ξ, times e^{tλ}/π); `PDE-VII-T4` (rank 51; Frank–Seiringer 2010 Thm 1.2 at p=2, c₂=1; Jakubowski–Maciocha 2023 Thm 1.3 at β=1/2).
- NOT FOUND: none (0).
- Proof-level observations recorded without changing status: `PDE-VII-T5` (rank 5) — the source report's display (3.5) equates Q_s with the censored half-space integral; the identity needs the exterior term (c_{1,s}B_{1,s}/2s)∫u²x^{−2s}; Theorems 4–5 themselves use the correct full-space form; `PDE-VI-T7.1` (rank 49) — 'spectral gap' wording corrected to principal eigenvalue (μ₁>0; gap μ₂−μ₁>0) per PDE-3; `PDE-V-T7` (rank 40) flagged borderline (KNOWN VARIANT at object level; Fresnel closed form itself not located, could read ELEMENTARY); `PDE-V-C7.1` (rank 41) and `PDE-VI-C4.4` (rank 44) ELEMENTARY vs KNOWN VARIANT borderline; `PDE-V-P7.2` (rank 42) ELEMENTARY vs PRIOR-to-textbook borderline.
