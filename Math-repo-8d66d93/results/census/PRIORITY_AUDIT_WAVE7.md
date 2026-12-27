# Priority audit — WAVE 7 (Riemann hypothesis + fractional calculus — unaudited RH volume-I parts III, VII, VIII plus 30 census items, 66 targets): final table (27 Dec 2026)

All eight directions of swarm `smy6712u1` are accepted (8/8). Wave 7 audited the three unaudited volume-I parts of the
`riemann_hypothesis_findings` book (III = `m2`, 16 statements; VII = `m5`, 11; VIII = `m6`, 9 = 36 theorem-type statements;
copies in `results/census/sources_vol1/smy3fiw8o/`) plus the 30 most distinctive candidate-new items from the 16 strong-new
RH census reports of volumes ii–v (66 targets). Targets ordered by distinctiveness in `NEXT_PRIORITY_TARGETS_WAVE7.md`;
statuses are search-relative only.

## Final counts

| status | count |
|---|---:|
| PRIOR | 4 |
| KNOWN VARIANT | 12 |
| ELEMENTARY | 45 |
| NOT FOUND | 5 |
| **total** | **66** |

## Combined priority-audit counts, waves 1–8

| wave | targets | PRIOR | KNOWN VARIANT | ELEMENTARY | NOT FOUND |
|---|---:|---:|---:|---:|---:|
| wave 1 | 26 | 4 | 3 | 19 | 0 |
| wave 2 | 14 | 0 | 3 | 11 | 0 |
| wave 3 | 59 | 2 | 14 | 43 | 0 |
| wave 4 | 44 | 3 | 5 | 36 | 0 |
| wave 5 | 56 | 4 | 20 | 27 | 5 |
| wave 6 | 59 | 8 | 23 | 28 | 0 |
| wave 7 | 66 | 4 | 12 | 45 | 5 |
| wave 8 | 64 | 9 | 16 | 38 | 1 |
| **total** | **388** | **34** | **96** | **247** | **11** |

(Wave-1/2/3/4/5/6/8 counts from `PRIORITY_AUDIT_NEW26.md`, `PRIORITY_AUDIT_WAVE2.md`, `PRIORITY_AUDIT_WAVE3.md`, `PRIORITY_AUDIT_WAVE4.md`, `PRIORITY_AUDIT_WAVE5.md`, `PRIORITY_AUDIT_WAVE6.md`, `PRIORITY_AUDIT_WAVE8.md`. Waves 9–10 are still running and are not included.)

## Slices

| slice | member | ranks | targets | PRIOR | KNOWN VARIANT | ELEMENTARY | NOT FOUND |
|---|---|---|---:|---:|---:|---:|---:|
| Wave7-A | m1 | 1–9 | 9 | 0 | 1 | 8 | 0 |
| Wave7-B | m2 | 10–18 | 9 | 0 | 2 | 6 | 1 |
| Wave7-C | m3 | 19–26 | 8 | 1 | 0 | 6 | 1 |
| Wave7-D | m4 | 27–34 | 8 | 0 | 1 | 7 | 0 |
| Wave7-E | m5 | 35–42 | 8 | 0 | 1 | 7 | 0 |
| Wave7-F | m6 | 43–50 | 8 | 1 | 0 | 4 | 3 |
| Wave7-G | m7 | 51–58 | 8 | 2 | 2 | 4 | 0 |
| Wave7-H | m8 | 59–66 | 8 | 0 | 5 | 3 | 0 |

## Target statuses

| rank | tier | target | status | source |
|---:|---|---|---|---|
| 1 | A | RH-III-T4.1 | ELEMENTARY | Elementary pairing: r_±^2=(1/2±a)^2+γ^2=1/4+a^2+γ^2±a, so γ_±^2=r_±^2−1/4 and both quartets have modulus multiset {r_+,r_+,r_−,r_−}; no closer prior found in searches dated 2026-12-27. |
| 2 | A | RH-VII-T3.2 | ELEMENTARY | Symmetric 2s-stable density k_{t,s} has classical tail C_{s,t}\|x\|^{-1−2s} (Zolotarev 1986); convolution with the Gaussian is positive on R, entire of order ≤2, same tail, so Hadamard factorization forces a non-real zero; no closer prior found. |
| 3 | A | RH-VII-T4.1 | ELEMENTARY | E_β has entire order 1/β (Erdélyi et al. 1955, §18.1 p.118; Haubold–Mathai–Saxena 2011, §1), so φ_β(z)=E_β(−t^β z^2) has order 2/β>2 and is not in LP; Pólya–Schur 1914 (DOI 10.1515/crll.1914.144.89) supplies a failing hyperbolic polynomial; β=1 Gaussian case works; no closer prior found. |
| 4 | A | RH-III-T2.1 | KNOWN VARIANT | Voros 2010 (arXiv:math/0311029, Eq.(12) p.3; DOI 10.1007/978-3-642-05203-3) defines Z(s,x)=Σρ(x−ρ)^−s (Re s>1), and at x=1 ρ↔1−ρ gives Σρ(1−ρ)^−s=Σρρ^−s; Arias de Reyna arXiv:2006.04869 Eq.(1) gives secondary zeta Σα_n^−s; Titchmarsh 2nd ed. §9.4 N(T) supplies divergence at Re s≤1 and \|ρ\|≍\|γ\| compares the radial series. Dictionary: w↔s, x=1, \|ρ\| vs \|γ\|. |
| 5 | A | RH-III-T3.2 | ELEMENTARY | Smith arXiv:2312.01376v2 §3 eqs.(3.4)-(3.5) gives ζ(σ+·)=Σn^−σ e^{−it log n} in B^2 with squared norm ζ(2σ) for σ>1/2 (α=0; cf. Titchmarsh Thm 7.2); applying the diagonal B^2 Fourier multiplier \|λ\|^α gives Σ(log n)^{2α}n^{−2σ}, and the integral test gives the same σ>1/2 threshold. No closer fractional-α prior found. |
| 6 | A | RH-III-P3.7 | ELEMENTARY | Immediate from RH-III-T3.2: the norm identity holds unconditionally for every σ>1/2 and α≥0, and if RH fails then ρ↔1−ρ gives a zero with β_0>1/2 where all these moments are finite; no closer prior found. |
| 7 | A | RH-III-C4.2 | ELEMENTARY | Union over k≥1 of the RH-III-T4.1 quartets with a=1/4 and γ_k=10k: identical modulus multisets levelwise, admissibility with N(R)=O(R), sum finite for α>1 and +∞ for α≤1; no closer prior found. |
| 8 | A | RH-III-T4.5 | ELEMENTARY | Elementary generalized Dirichlet-series uniqueness: group G(w)=Σc_ρρ^−w by t_k=log\|ρ\|, multiply by e^{t_k w}, take w=u+iv_0 with u→+∞, isolate a finite exponential polynomial, and use orthogonality of distinct frequencies; induction over k gives c_ρ=0. No closer prior found. |
| 9 | A | RH-VIII-T3.4 | ELEMENTARY | Noor arXiv:1809.09577 p.6 (Adv. Math. 350 (2019)) gives c_n(k)=H_n−H_floor(n/k)−log k and the log formula for h_k; for a nonzero combination take the largest k_0 and a primitive k_0-th root ζ≠1 to obtain A log(z−ζ) with A≠0; the classical Fourier coefficients −1/(2\|n\|) of log\|e^{it}−1\| make it fail H^{2,1/2}, hence all H^{2,α}, α≥1/2. No closer prior found. |
| 10 | A | RH-VIII-T6.1 | ELEMENTARY | RH-I Part VIII (smy3fiw8o/m6), Thm 6.1 lines 603-611; from Thm 3.4 and Cor 3.5; no closer prior found |
| 11 | A | RH-VIII-T4.3 | ELEMENTARY | RH-I Part VIII (smy3fiw8o/m6), Thm 4.3 lines 470-525; classical Nyman-Beurling/Baez-Duarte-Noor criterion plus earlier Thm 4.2 and Thm 3.4; no closer prior found |
| 12 | A | RH-VIII-T5.2 | ELEMENTARY | RH-I Part VIII (smy3fiw8o/m6), Thm 5.2 lines 563-580; Nyman-Beurling, Noor Adv. Math. 350 (2019) Thm 9, Beurling outer-multiplier density; no closer prior found |
| 13 | A | RH-VII-P3.5 | ELEMENTARY | RH-I Part VII (smy3fiw8o/m5), Prop 3.5 lines 415-435; Schoenberg Trans. AMS 44 (1938) Cor 3 p. 532 and standard PF/log-concavity theory; no closer prior found |
| 14 | A | RH-VII-T2.2 | KNOWN VARIANT | Balakrishnan Pacific J. Math. 10 (1960) 419-437, DOI 10.2140/pjm.1960.10.419; explicit formula in Samko (2000) pp. 259-272, Zbl 0980.47019; divergence addendum elementary |
| 15 | A | B03-4-Theorem3.1 | NOT FOUND | B03-4 (smy55x32g_m4), Thm 3.1 lines 184-244; no closer prior in internal corpus and recorded zbMATH/web searches (search-relative) |
| 16 | A | B03-4-Theorem5.4 | ELEMENTARY | B03-4 (smy55x32g_m4), Thm 5.4 lines 445-470; short corollary of Thm 4.2 estimates, Lemma 5.3 and Weyl equidistribution; no closer prior found |
| 17 | A | B03-10-Corollary2.3 | ELEMENTARY | B03-10 (smy578f5e_m2), Cor 2.3 lines 90-99; immediate from Thm 2.2(b)-(c) and Laguerre derivative theorem; no closer prior found |
| 18 | A | B03-6-TheoremA | KNOWN VARIANT | Caparatta-Pauli-Saidak Exp. Math. 34 (2025) 541-554, DOI 10.1080/10586458.2024.2382362; arXiv:2301.08149v3 Thm 3.5 eq (4) p. 8 and Cor 3.8 p. 9 |
| 19 | A | B04-25-Theorem2 | ELEMENTARY | archived Part I RL monomial rule + report Theorem 1 eq. (3.6) + cubic discriminant; no closer prior (Caparatta-Pauli-Saidak arXiv:2301.08149; Wani-Sheikh DOI 10.3390/math14152722) |
| 20 | A | B07-21-Theorem2.2 | PRIOR | archive results/census/sources/riemann_hypothesis_findings_ii/swarm_smy578f5e_m6/report.md Lemma 2.1 + Theorem 2.2 + Theorem 4.3(1) (mtime 02:20 < 03:03); (I)/(II)=(E)/(O) |
| 21 | A | B07-21-Theorem2.4 | ELEMENTARY | archived quartet identity + Chebyshev identities at Phi=arccos(3/4) (3cosPhi+4cos3Phi=0); explicit 3+4-copy multiset; no external prior found |
| 22 | A | B07-17-Theorem1 | NOT FOUND | 18 zbMATH + 6 public-web queries + arXiv/Crossref attempts (429); no closer prior; archive smy58ipnt/m3 real-slope and smy578f5e/m3 cofinite-integer predecessors only |
| 23 | B | B07-24-Theorem1.1 | ELEMENTARY | archive smy578f5e/m1 Theorem 1.1 interior identity + Gamma expansion A_{2-eps}=eps+(gamma-log2)eps^2+... + finite-part kernel expansion; no closer endpoint prior found |
| 24 | B | B07-22-TheoremA | ELEMENTARY | archive smy578f5e/m5 Lemma 3.1/Corollary 4.3 + smy55x32g/m2 Lemma 2.1; psi=u*u/\|\|u\|\|_2^2 gives psi-hat>=0 and honest dyadic divergence |
| 25 | B | RH-III-T2.4 | ELEMENTARY | report Lemma 1.1 Riemann-von Mangoldt N_rho + Tonelli/Gamma integral + Gaussian moments; no RH-1..RH-4 proofcheck coverage (Part III/m2 absent) |
| 26 | B | RH-III-T2.6 | ELEMENTARY | Stieltjes integration by parts with Riemann-von Mangoldt N_rho (report Lemma 1.1); no RH-1..RH-4 proofcheck coverage (Part III/m2 absent) |
| 27 | B | RH-III-P3.8 | ELEMENTARY | Titchmarsh (1986) §7.2 Thms 7.2–7.3 + Hölder/Lyapunov; results/census/sources_vol1/smy3fiw8o/m2/report.md l.531 Prop. 3.8 |
| 28 | B | RH-III-C3.3 | ELEMENTARY | earlier item results/census/sources_vol1/smy3fiw8o/m2/report.md l.405 Thm 3.2(3); target l.456 Cor. 3.3 |
| 29 | B | RH-III-C2.2 | KNOWN VARIANT | Voros, Ann. Inst. Fourier 53 (2003) 665–699, p. 675 eq. (40); results/census/sources_vol1/smy3fiw8o/m2/report.md l.199 Cor. 2.2 |
| 30 | B | RH-III-C4.9 | ELEMENTARY | earlier item results/census/sources_vol1/smy3fiw8o/m2/report.md l.560 Thm 4.1 + admissibility 0.4; target l.706 Cor. 4.9 |
| 31 | B | RH-III-P4.8 | ELEMENTARY | algebra using results/census/sources_vol1/smy3fiw8o/m2/report.md l.560 Thm 4.1; target l.661 Prop. 4.8 |
| 32 | B | RH-VII-T2.1 | ELEMENTARY | de Bruijn (1950) theta–Fourier representation + Mittag-Leffler identity + RL–Caputo relation; results/census/sources_vol1/smy3fiw8o/m5/report.md l.171 Thm 2.1 |
| 33 | B | RH-VII-P2.4 | ELEMENTARY | change of variables λ=u² in H₋ₜ(0) gives Laplace transform of w≥0; results/census/sources_vol1/smy3fiw8o/m5/report.md l.274 Prop. 2.4 |
| 34 | B | RH-VII-P3.4 | ELEMENTARY | Pólya–Schur (1914) criterion / direct polynomial scaling + explicit m=2; results/census/sources_vol1/smy3fiw8o/m5/report.md l.402 Prop. 3.4 |
| 35 | B | RH-VII-C5.1 | ELEMENTARY | derivation report.md §35: Hurwitz theorem (classical local-uniform-limit real-zero principle; Rouché) applied to the t↓0 limits of C_beta, H_s, S_s to H_0 = xi(1/2+iz/2)/8; part (b) prior form is de Bruijn, Duke Math. J. 17 (1950) 197-226, DOI 10.1215/S0012-7094-50-01720-0, Thm (i)-(ii) (and m5 Prop. 1.2); no closer prior for the fractional-flow families (audit queries: 53 distinct zbMATH searches (+1 repeat) + 14 zbMATH shows + 7 Crossref + 12 web + 10 arXiv fetches, 27 Dec 2026) |
| 36 | B | RH-VII-P5.2 | ELEMENTARY | derivation report.md §36: explicit 4-line even-polynomial perturbation F = H_0 + c z^{2M} + d z^{2M+2} with 2M>N and F(zeta)=0 at a non-real zeta with H_0(zeta)!=0 (m5 Prop. 1.1); no closer prior found (zbMATH 0 for finite jet+zeros, finitely many Taylor+zeros, finite number of Taylor coefficients; Crossref/web nil) |
| 37 | B | RH-VIII-T3.2 | ELEMENTARY | derivation report.md §37 from Noor, Adv. Math. 350 (2019) 242-255, arXiv:1809.09577v4 explicit coefficients c_n(k)=H_n-H_floor(n/k)-log k (only O(k/n) there) + Euler-Maclaurin: c_n(k)=(r-(k-1)/2)/n+O_k(n^-2), periodic mean square (k^2-1)/12; no closer prior for the H^{2,alpha} threshold or constant (zbMATH/Crossref/web queries 27 Dec 2026) |
| 38 | B | RH-VIII-T4.2 | ELEMENTARY | derivation report.md §38: short proof from Noor coefficients (m6 Lemma 3.1) + weighted Mobius inversion (m6 Lemma 4.1) + classical PNT series sum mu(d)/d=0, sum mu(d)log d/d=-1, giving G_n=G_0 -> 0; no closer prior found (Noor 2019, Calderaro-Manzur-Noor-Santos arXiv:2203.05030, Manzur-Noor-Santos arXiv:2111.05398, Ghosh-Kremnizer-Noor-Santos Adv. Math. 455 (2024) 109872, arXiv:2206.00434 all lack it; zbMATH/Crossref/web nil) |
| 39 | B | RH-VIII-C3.5 | ELEMENTARY | derivation report.md §39: immediate corollary of m6 Lemma 3.3 + Theorem 3.4 (maximal k_0 log singularity at primitive k_0-th root; log\|e^{it}-1\| has Fourier coefficients -1/(2\|n\|)+O(n^-2), so not in H^{2,1/2}); no closer prior found |
| 40 | B | B03-1-Theorem3.1 | ELEMENTARY | derivation report.md §40: classical paired Hadamard product (report Lemma 2.1) + classical Fourier formula F[log\|t-a+ib\|](xi)=-pi e^{-b\|xi\|}/\|xi\| giving D_R^beta log\|t-a+ib\|=-Gamma(beta)Re(b+i(t-a))^{-beta} (0<beta<1; b=0 case archived Part IV m7 Prop. 3) + N(T)=O(T log T) summation by parts; no external prior found (zbMATH Riesz+zeta+zeros 30, fractional Laplacian+Riemann zeta 0, Riesz derivative+logarithm 0, fractional+Riemann xi 3, Riesz+explicit formula 45; Crossref/linkup nil) |
| 41 | B | B03-1-Theorem4.2 | ELEMENTARY | derivation report.md §41: paired Hadamard logarithmic derivative d_sigma u_sigma=Re(xi'/xi)=sum_rho b_rho/(b_rho^2+(t-gamma_rho)^2) + classical Poisson-kernel Riesz formula D_R^beta[b/((t-a)^2+b^2)]=Gamma(beta+1)Re(b+i(t-a))^{-beta-1} + N(T)=O(T log T); no external prior found (searches as §40) |
| 42 | B | B03-4-Theorem4.2 | KNOWN VARIANT | Bombieri-Lagarias, J. Number Theory 77 (1999) 274-287, DOI 10.1006/jnth.1999.2392 (restated Lagarias, Ann. Inst. Fourier 57 (2007) 1689-1740, §1 eqs. (1.6)-(1.8), arXiv:math/0404394v4 pp. 2-3), general multiset Li criterion; dictionary Z_q={1/(1-(1-1/rho)^q)}: lambda_Z(qn)=lambda_{Z_q}(n) and Re rho'=1/2 <=> Re rho=1/2, rho'=rho/q+O(1); Li 1997 J. Number Theory 65, 325-333, DOI 10.1006/jnth.1997.2137 (q=1); direct q-progression statement not found (zbMATH progressions 0, 26+26 Li-criterion records, Crossref/web nil) |
| 43 | B | B03-7-Theorem1.1 | NOT FOUND | none found (zbMATH/Crossref/web, log Q43); source report smy55x32g_m7 Thm 1.1; answers Open Point 3 of Part III/m2 (no RH proofcheck coverage) |
| 44 | B | B03-9-Theorem1.3 | ELEMENTARY | Riemann-von Mangoldt (Titchmarsh 2nd ed. Sec. 9.4) + Jensen; derivation Sec. 5.2; source report smy578f5e_m1 Thm 1.3 |
| 45 | C | B03-10-Theorem2.2 | ELEMENTARY | Part VII/m5 Prop. 1.1 + Thm 2.2; Watson endpoint asymptotic + Hadamard factorization + Laguerre derivative theorem; derivation Sec. 5.3; no prior for A^s H_0 found |
| 46 | C | B03-14-Theorem4.3 | NOT FOUND | no external prior found (Li 1997; Bombieri-Lagarias 1999; archived B03-4 homogeneous case); sufficiency direction refuted internally by B07-21 Theorem 2.4 (verified numerically) |
| 47 | C | B04-29-Theorem2.2 | NOT FOUND | none found (zbMATH/Crossref/web, log Q47); source report smy59z6f0_m5 Thm 2.2; classical Nyman-Beurling/Baez-Duarte H^2 results do not give H^{2,1/2} |
| 48 | C | RH-III-T3.5 | ELEMENTARY | classical Weyl-Marchaud formula (Samko-Kilbas-Marichev 1993, Ch. 5) applied termwise to zeta(x)-1; closest prior Guariglia 2015/2019 for the series; Part III/m2, no RH proofcheck coverage |
| 49 | C | RH-III-C4.6 | ELEMENTARY | immediate corollary of Part III/m2 Theorem 4.5 (injectivity of F) and RH definition; Part III/m2, no RH proofcheck coverage |
| 50 | C | RH-III-P2.7 | PRIOR | Voros 2003 eq. (42) (Ann. Inst. Fourier 53, 665-699; arXiv:math/0104051v4) gives log(xi(s)/xi(0)) = -sum_{n>=1}(sum_rho rho^-n)s^n/n, i.e. target (2.8); also Matiyasevich 1989 and Lehmer 1988; Part III/m2, no RH proofcheck coverage |
| 51 | C | RH-VII-P1.1 | PRIOR | de Bruijn, Duke Math. J. 17 (1950) 197–226, DOI 10.1215/S0012-7094-50-01720-0; Titchmarsh (1986) p.255; Rodgers–Tao, Forum Math. Pi 8 (2020) e6, §1 p.2 eqs (1),(3),(4) and text |
| 52 | C | RH-VII-P1.2 | PRIOR | de Bruijn 1950 Thm 13 (quoted in Newman 1976 p.246); Newman, Proc. AMS 61 (1976) 245–251 Thm 3 p.247 and Remark 2; Rodgers–Tao 2020 §1 p.2 (H_t real iff t≥Λ; RH iff Λ≤0) |
| 53 | C | RH-VIII-P2.1 | KNOWN VARIANT | Titchmarsh (1986) Eq (2.1.5); Burnol, Contemp. Math. 287 (2001) 23–26 Eq (2.3) (arXiv:math/9910055v3 p.3); derivation from M(ρ_α−αρ_1) and linearity; Báez-Duarte Adv. Math. 101 (1993) 10–30 class B |
| 54 | C | RH-VIII-C5.4 | ELEMENTARY | derivation from m6 Lemma 3.3 (lines 301–320) and Theorem 3.4 proof (lines 322–348), multiplier (1−z)^β; no closer prior (2 web + 2 zbMATH) |
| 55 | C | B03-6-TheoremB | KNOWN VARIANT | Lawless, arXiv:2610.12498v2 §10.1 Lemma 10.1 Eq (10.3), Thm 10.3, Cor 10.5; dictionary G_α=aΓ(3+α)Q_α^I, t=S²/P |
| 56 | C | B03-7-Corollary1.2 | ELEMENTARY | one-line corollary of same-report Theorem 1.1 (lines 65–79, proof 326–333) + conjugation symmetry; archived Part III m2 Thm 4.5 / Open Point 3; no closer prior (2 web + 1 zbMATH) |
| 57 | C | B03-9-Theorem1.1 | ELEMENTARY | derivation from Ros-Oton–Serra, Calc. Var. PDE 50 (2014) 723–750 Prop 3.2 / arXiv:1401.4946v2 Prop 2.1 + Poincaré–Lelong + Riesz kernel; report Lemma 2.1 and §3; no closer ξ-specific prior (9 web + 5 zbMATH + 2 Crossref) |
| 58 | C | B03-9-Theorem1.2 | ELEMENTARY | derivation from B03-9 Theorem 1.1 + Lemma 2.2(3)/Lemma 2.3 (2.10) and §4 lines 505–552; no closer prior |
| 59 | C | B03-14-Proposition5.2 | KNOWN VARIANT | archive smy55x32g/m4 Example 3.2 lines 246-261 & Proposition 5.1 lines 395-418 (results/census/sources/riemann_hypothesis_findings_ii/swarm_smy55x32g_m4/report.md); r=2,3,4 are instances theta=2pi/3 (2^j,4^j not 0 mod 3) and theta=pi/2 (3^j odd); 5-optimality uses parent Prop 5.1 (8->5 interval tweak); ~19 ext queries no closer prior |
| 60 | C | B04-25-Proposition4 | ELEMENTARY | exact computation: RL monomial rule D^{1/2}x^k=Gamma(k+1)/Gamma(k+1/2)x^{k-1/2} (Vol I Part I eq (1.7), results/census/sources_vol1/smy3fiw8o/m1/report.md) on p4=x^4-6x^2-8x-3 + quartic discriminant -19193135104/(42875pi^3) (SymPy verified); archive cubic analogue Vol I m1 Counterexample 8.1 lines 611-640 and smy55x32g/m6 Theorems A-C (degree<=2); closest ext Caparatta-Pauli-Saidak arXiv:2301.08149/Exp.Math.34(2025)541-554 and Lawless arXiv:2610.12498 neither contains it |
| 61 | C | B07-17-Theorem2 | KNOWN VARIANT | archive smy58ipnt/m3 Theorem 2 lines 91-133 (results/census/sources/riemann_hypothesis_findings_iii/swarm_smy58ipnt_m3/report.md) = real a>2, b=a/2, d=1, P=1+X, Z+={rho_a,conj}, Z-=empty; target degree-d/any-shift extension via F_Z+(b+an)-F_Z-(b+an)=rho_0^{-(b+an)}P(z)=0 (mpmath checked a=5,b=-5/3,P=1+X+X^2); no ext prior (~7 queries) |
| 62 | C | B07-19-Theorem2.2 | ELEMENTARY | short derivation from archived mode formula U_alpha e^{lambda x}=e^{lambda x}lambda^{alpha(x)}(1+alpha' log lambda/lambda) (smy58ipnt/m8 Sec 6 item 1 lines 508-511, results/census/sources/riemann_hypothesis_findings_iii/swarm_smy58ipnt_m8/report.md) and constant-order group law smy578f5e/m8 Lemma 3.2; Taylor expansion/Taylor remainder in parent report lines 326-488; frozen-order analogue smy58ipnt/m8 Theorem 3.1 is V_alpha not U_alpha; ~6 ext queries no prior |
| 63 | C | B07-19-Theorem2.3 | ELEMENTARY | evaluation of Theorem 2.2 coefficient at x=0: K_U(0)=(logZ)Z^{2a}(cos((a+1)theta)/cos^{a+1}theta-1)<0 by elementary reverse cosine inequality cos(gamma theta)<cos^gamma theta, 1<gamma<2 (Lemma 2.2 parent report lines 490-568, 4-line calculus proof); frozen-order positivity K_V(0)>0 archived smy58ipnt/m8 Theorem 3.1 lines 375-430; mpmath check a=1/4,k=1,Z=2 gives -0.0373246874 vs +0.0209633340; no ext prior |
| 64 | C | B07-20-Theorem2.1 | KNOWN VARIANT | archive smy58ipnt/m6 Theorem 2.1 lines 188-230 (results/census/sources/riemann_hypothesis_findings_iii/swarm_smy58ipnt_m6/report.md) = beta=0 specialization exactly (X_{alpha,0;q}=X_{alpha,q}, (T_{alpha,0;q})=(T_{alpha,q})); beta-extension uses archived smy578f5e/m5 packet inputs plus new iterated-log Lorentz Lemma 3.1 and endpoint clauses; ~8 ext queries (zbMATH/Crossref/arXiv) no prior for three-parameter threshold |
| 65 | C | B07-21-Theorem2.1 | KNOWN VARIANT | earlier archive smy578f5e/m6 Theorem 4.3(2) lines 414-441 + Corollary 4.4(2) lines 442-455 (results/census/sources/riemann_hypothesis_findings_ii/swarm_smy578f5e_m6/report.md; 02:20 UTC vs parent 03:03 UTC): q<=1 makes (R_{c,q}) empty/false for every c, giving eventual sufficiency; RH iff all n>=0 equivalent via Vol I Part I Cor 3.3; also archived smy55x32g/m4 Theorem 4.2 homogeneous case; ~10 ext queries no prior |
| 66 | C | B07-23-Theorem2.1 | KNOWN VARIANT | archive smy58ipnt/m2 Theorem 2.1 lines 101-154 (results/census/sources/riemann_hypothesis_findings_iii/swarm_smy58ipnt_m2/report.md) = finite-J specialization K4; archive smy578f5e/m7 Theorem 2.1 = \|J\|=1 specialization; countable gap extension by finite block + h in H^{2,alpha0} and Cauchy-Schwarz (parent report Lemmas 3.1-3.3 lines 197-370); ~8 ext queries no prior |

## Notes

- Slice reports: `.ultramath/smy6712u1/m1, m2, m3, m4, m5, m6, m7, m8` (`report.md`, `next_status.tsv`).
- Proofcheck RH-1..RH-4 cover volume-I Parts I (m1), II (m4), IV (m7), V (m3), VI (m8); none covers Parts III (m2), VII (m5) or VIII (m6), so the volume-I targets of this wave are not proofcheck-verified.
- PRIOR items (4): `B07-21-Theorem2.2` (rank 20; earlier archive `smy578f5e/m6` Lemma 2.1 + Thm 2.2 + Thm 4.3(1)); `RH-III-P2.7` (rank 50; Voros 2003 eq. (42), arXiv:math/0104051); `RH-VII-P1.1` (rank 51; de Bruijn 1950 / Titchmarsh p.255 / Rodgers–Tao 2020); `RH-VII-P1.2` (rank 52; de Bruijn 1950 Thm 13; Newman 1976 Thm 3; Rodgers–Tao 2020).
- NOT FOUND items (5, search-relative): `B03-4-Theorem3.1` (rank 15; lacunary no-go); `B07-17-Theorem1` (rank 22; complete complex affine-ray determinacy criterion); `B03-7-Theorem1.1` (rank 43; exact interpolation of compatible finite complex data); `B03-14-Theorem4.3` (rank 46; exact shifted-progression classification); `B04-29-Theorem2.2` (rank 47; critical Sobolev endpoint of the Beurling–Nyman annihilator).
- Validity finding: `B03-14-Theorem4.3(2)` (and Theorem 4.2) is false as stated — the multiplier-gap in Lemma 3.2, with the explicit multi-quartet counterexample of `B07-21-Theorem2.4` (q=16/5, 3+4 copies of quartets, λ=28>0). Recorded by m6; the status remains NOT FOUND for external prior.
- Other caveats: chronology from companion mtimes was used for the archive-internal PRIOR calls; several ELEMENTARY calls rest on same-report earlier items (e.g. RH-III-C3.3 on RH-III-T3.2; RH-III-P3.7; B03-7-Corollary1.2).
