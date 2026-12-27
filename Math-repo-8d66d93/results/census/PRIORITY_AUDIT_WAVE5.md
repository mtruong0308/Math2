# Priority audit — WAVE 5 (q-series/modular forms + fractional calculus, 56 targets): final table (27 Dec 2026)

All eight directions of swarm `smy66nyhz` are accepted (8/8). Wave 5 audited the 56 candidate-new items of the
13 strong-new, not-yet-audited reports of the `fractional_qseries_modular_findings` programme (volumes I–VI):
B03-27, B03-28, B03-29, B03-32, B12-13, B12-14, B12-15, B02-26, B02-27, B02-28, B02-29, B02-31, B10-35.
Targets ordered by distinctiveness in `NEXT_PRIORITY_TARGETS_WAVE5.md`; statuses are search-relative only.

## Final counts

| status | count |
|---|---:|
| PRIOR | 4 |
| KNOWN VARIANT | 20 |
| ELEMENTARY | 27 |
| NOT FOUND | 5 |
| **total** | **56** |

## Combined priority-audit counts, waves 1–5

| wave | targets | PRIOR | KNOWN VARIANT | ELEMENTARY | NOT FOUND |
|---|---:|---:|---:|---:|---:|
| wave 1 | 26 | 4 | 3 | 19 | 0 |
| wave 2 | 14 | 0 | 3 | 11 | 0 |
| wave 3 | 59 | 2 | 14 | 43 | 0 |
| wave 4 | 44 | 3 | 5 | 36 | 0 |
| wave 5 | 56 | 4 | 20 | 27 | 5 |
| **total** | **199** | **13** | **45** | **136** | **5** |

(Wave-1/2/3/4 counts from `PRIORITY_AUDIT_NEW26.md`, `PRIORITY_AUDIT_WAVE2.md`, `PRIORITY_AUDIT_WAVE3.md`, `PRIORITY_AUDIT_WAVE4.md`. Waves 6–9 are still running.)

## Slices

| slice | member | ranks | targets | PRIOR | KNOWN VARIANT | ELEMENTARY | NOT FOUND |
|---|---|---|---:|---:|---:|---:|---:|
| Wave5-A | m3 | 1–7 | 7 | 0 | 1 | 4 | 2 |
| Wave5-B | m2 | 8–14 | 7 | 0 | 1 | 5 | 1 |
| Wave5-C | m1 | 15–21 | 7 | 1 | 3 | 3 | 0 |
| Wave5-D | m4 | 22–28 | 7 | 1 | 2 | 3 | 1 |
| Wave5-E | m5 | 29–35 | 7 | 0 | 3 | 3 | 1 |
| Wave5-F | m6 | 36–42 | 7 | 0 | 3 | 4 | 0 |
| Wave5-G | m7 | 43–49 | 7 | 2 | 3 | 2 | 0 |
| Wave5-H | m8 | 50–56 | 7 | 0 | 4 | 3 | 0 |

## Target statuses

| rank | tier | target | status | source |
|---:|---|---|---|---|
| 1 | A | B03-28-Theorem1 | ELEMENTARY | DLMF §§20.2,20.5,20.7,22.2,22.7,19.7 + Legendre relation; derivation in report §2–3; no closer prior found |
| 2 | A | B03-29-Theorem3.1 | ELEMENTARY | Dedekind eta transformation law (Apostol 1990; Rademacher 1973; DLMF §23.17) + weight κ∈½ℤ definition; 8-line proof in report §3; no closer prior found |
| 3 | A | B03-27-Theorem3.2 | ELEMENTARY | Euler q-binomial (Gasper–Rahman 2004; DLMF §17.5) + Al–Salam/Agarwal diagonal action (Al-Salam 1966; Agarwal 1969) + q-Gamma definition; proof in report §3.2; no closer prior found |
| 4 | A | B03-32-Theorem2.2 | ELEMENTARY | spherical-harmonic dimension formula d_l + generating function (1+x)/(1−x)^n at x=e^{−t} + hyperbolic algebra; proof in report §2; no closer prior found |
| 5 | A | B12-15-Theorem5.1 | NOT FOUND | no prior for general 0<γ<n/2 found; closest: Dowker arXiv:1010.0566 (J. Phys. A 44 (2011) 115402), integer-order GJMS determinants on spheres, and archived B03-32 (γ=1/2) |
| 6 | A | B12-14-Theorem2 | KNOWN VARIANT | archive-internal close variant: fractional_qseries_modular_findings / swarm_smy4v4gqj_m4, Theorem 3 (report.md line 131) has the same λ-algebraicity, degree d(p/q)=ψ*(p)ψ*(q), and L_s criterion; B12-14 adds k/C(λ)-parity and Hecke interpretation |
| 7 | A | B12-13-Theorem3.3 | NOT FOUND | no prior for explicit sharp remainder bounds/optimal truncation found; closest Borel/transseries prior: Dorigoni–Kleinschmidt arXiv:2001.11035 §3.3 (CNTP 15 (2021) 1–57) and Broadhurst–Dorigoni arXiv:2507.21352; archived B03-30 gives only O(t^N) asymptotics |
| 8 | A | B02-31-Theorem4.2 | ELEMENTARY | archived smy57ytle_m8 Cor. 5.1 + vol. V m8 Prop. 3.2, Lemma 3.4, Lemma 4.1 (root count); no prior found; nearest external Dowker J. Phys. A 44 (2011) 115402 (integer-order GJMS only) |
| 9 | A | B02-26-TheoremB | ELEMENTARY | classical theta S-transform with characteristics (DLMF 20.7; Mumford) + archived vol. I m7 eq. (6.4) and vol. V m3 Lemma 3; no prior found |
| 10 | A | B02-29-Theorem1 | KNOWN VARIANT | Broadhurst-Dorigoni arXiv:2507.21352 eqs. (3.30),(3.35),(3.36),(3.40),(3.43),(3.44) at s1=s2=0, r1=r2=q, chi1=chi2=chi (y=t/2pi, eps=W, z=kappa m/t, F_{0,0,0,0}=f, F_{0,0,1,1}=g; transseries parameter (3.42) conjectural, numerically verified); no earlier prior found |
| 11 | A | B10-35-Theorem2.2 | ELEMENTARY | archived vol. I m5 Thm. 4.1 recurrence + exact SymPy computation: F_10 factorisation, disc(F_10) = -6583165038521807067735546045007746970764128855260097006317894908938958536704000000000000000 < 0, Sturm count 8 real roots; no prior found |
| 12 | A | B02-27-Theorem1 | NOT FOUND | searched zbMATH (56 queries), Crossref (15), arXiv, web (6); closest Kronecker congruences mod p at prime level (Kronecker 1857; Igusa 1959; Cho-Koo-Park 2009; Betina-Lecouturier 2018 arXiv:1704.06941; Jung-Koo-Shin 2026) do not contain the odd-N mod-2 collapse; archive smy57ytle_m7 had only numerical N<=21 |
| 13 | A | B02-28-TheoremB | ELEMENTARY | vol. V m5 Thm. A (cusp asymptotic (0.4), rank 29) + archived smy57ytle_m4 Lemma 4.2 (class G); no prior found |
| 14 | A | B03-28-Theorem2 | ELEMENTARY | classical K=(pi/2)theta_3^2 (DLMF 22.2.2), Gauss AGM theorem (Borwein-Borwein Ch. 2), elementary theta bounds; later generalisation archived vol. II B12-14 Thm. 4; no prior found |
| 15 | A | B03-28-Theorem3 | KNOWN VARIANT | classical commensurability/Hecke-correspondence theory (Shimura 1971, Chs. 1-3) + classical lambda modular equations of every degree (Ramanujan; Berndt, Ramanujan's Notebooks III; Berndt-Chan-Zhang, TAMS 349 (1997) 2125-2173); degree = [Gamma(2):Gamma(2) cap N^{-1}Gamma(2)N] = psi*(p)psi*(q) by elementary index count; no verbatim prior found for the exact dichotomy/psi* formula (27 Dec 2026) |
| 16 | A | B03-29-Theorem4.1 | ELEMENTARY | no closer prior found; 4-line derivation from P_alpha(q)=exp(alpha B(q)), B(q)=sum sigma_1(k)q^k/k (Euler-product logarithm); integer-alpha case is the classical Euler-transform / k-colored-partition recurrence; archived vol. I m5 Thm 4.1 (lines 218-269), quoted as (0.1) in vol. III m5; fractional-partition papers (Chan-Wang 2019; Iskander-Jain-Talvola 2020) do not state the polynomial recurrence |
| 17 | A | B03-29-Theorem6.2 | PRIOR | Iskander-Jain-Talvola, Res. Number Theory 6 (2020) Paper 20, DOI 10.1007/s40993-020-00195-0, arXiv:1907.03026 Cor. 1.2: p_alpha(n) ~ sqrt(12/alpha) e^{(alpha pi/6)lambda_alpha(n)}/lambda_alpha(n)^{(alpha+3)/2}, lambda_alpha=(24n/alpha-1)^{1/2}, same constant, all alpha>0; cumulative (6.4) by 1-line Laplace comparison (cf. Ingham 1941); stronger archived vol. II m5 Thm 1.1; cf. Wright 1934 / Meinardus 1954 |
| 18 | A | B03-27-Theorem5.1 | ELEMENTARY | no closer prior found (zbMATH/arXiv title searches); 3-line termwise application of the Al-Salam (1966) / Agarwal (1969) diagonal action I_q^alpha x^n = Gamma_q(n+1)/Gamma_q(n+alpha+1) x^{n+alpha} (archived B03-27 Lemma 1.2/Thm 2.1) to the absolutely convergent series theta(x), A_q(x); archived vol. V m5 uses (5.3) as input (A1) |
| 19 | A | B03-32-Theorem3.3 | KNOWN VARIANT | Dowker, J. Phys. A 44 (2011) 115402, arXiv:1010.0566 eqs. (19),(21) (det_zeta P_{2k} on S^d all d,k; k=1/2 is P_1=B, M(d,1/2)=0) and arXiv:1310.0759 eq. (3) at k=1/2 (Barnes multiple gamma form); Cunha-Freitas, J. Number Theory 267 (2025) 134-175, arXiv:2404.12114 Thm 2.4 (finite Riemann-zeta form for zeta_{S^n}(s,lambda_n)); dictionary zeta_n(w)=zeta_{S^n}(w/2,lambda_n)+a^{-w}, det P_1=a(det lambda_n)^{1/2}; archived QFT-iii m2 Thm 2 (S^2), QFT-vi m1 (0.8)-(0.10') (S^3,S^4) |
| 20 | A | B12-15-Theorem3.1 | KNOWN VARIANT | Seeley, Proc. Sympos. Pure Math. 10 (1967) 288-307 (also Gilkey, Invariance Theory 2nd ed. 1995; Grubb 2009): for a classical elliptic PDO of order m>0 on a closed n-manifold Tr P^{-s} continues meromorphically with simple poles in {(n-j)/m: j>=0}, regular at 0; dictionary m=2gamma, k=n-j; residues by Stirling expansion of log lambda_{gamma,l}; archived partial case B03-32 Thm 5.2 (continuation to Re s>(n-1)/(2gamma), leading residue 1/(gamma(n-1)!)) |
| 21 | B | B12-14-Theorem1 | ELEMENTARY | no closer prior found; strip from Im(N^s z)>0 (elementary); natural boundary of k/lambda on R (classical modular lambda; report Lemma 2 via rational cusps); cusp asymptotics from product formula (DLMF 20.5) and lambda(-1/tau)=1-lambda(tau) (DLMF 22.2/20.7); archived vol. I m4 covers real s only |
| 22 | B | B12-13-Theorem2.2 | KNOWN VARIANT | Dorigoni-Kleinschmidt 2021, Commun. Number Theory Phys. 15(1) 1-57, arXiv:2001.11035, eqs (3.7), (3.18)-(3.24) and Sec.2.2 eqs (2.24)-(2.32), dictionary alpha=s-r, beta=s, q=e^{-t}; archived Vol IV m5 (R3) |
| 23 | B | B02-31-Theorem4.3 | PRIOR | Dowker 2013 arXiv:1310.0759 Sec.2 eq (3), Sec.3 pp.2-3 (M=M1+M2 and eqs (4)-(5)), a_n(gamma)=-2M(n,(n-1)/2,gamma); Dowker 2011 J. Phys. A 44 115402 arXiv:1010.0566 p.9; Dowker 2015 J. Phys. A 48 025401 arXiv:1310.5563 Sec.7 p.9 |
| 24 | B | B02-26-TheoremA | ELEMENTARY | classical theta-characteristic S/T transformation (Farkas-Kra 2001 AMS GSM 37 Ch. VI; Mumford 1983 Tata Lectures on Theta I Ch. I-II; Zemel 2019 Ramanujan J. 50, 367-391) differentiated m times + heat equation; derivation report.md Sec.3 |
| 25 | B | B02-29-Theorem3 | KNOWN VARIANT | Broadhurst-Dorigoni 2026, Commun. Number Theory Phys. 20(3) 607-688, arXiv:2507.21352v2, eqs (3.35), (3.38)-(3.40), (3.43)-(3.47) at s1=s2=0, r1=r2=q, chi1=chi2=chi, dictionary t=2pi y, epsilon(chi)=W(chi); Dorigoni-Kleinschmidt 2021 eqs (2.29)-(2.32) untwisted |
| 26 | B | B10-35-Theorem1.1 | ELEMENTARY | Faa di Bruno/exponential formula (Bell 1927 Annals of Math. 29, 38-46; Stanley EC2 Thm 5.1.4) + archived Vol I m5 Thm 4.1 eq (4.4); derivation report.md Sec.5 |
| 27 | B | B10-35-Theorem3.2 | ELEMENTARY | no closer prior found; elementary bound sigma_1(m)/m<=1+log n and sum z^j/(j!)^2<=e^{2 sqrt z} + archived Vol II m5 Thm 1.1 leading term; derivation report.md Sec.6 |
| 28 | B | B02-27-Theorem2 | NOT FOUND | no closer prior in zbMATH/Crossref/arXiv/web searches 27 Dec 2026; closest classical Kronecker/Weber lambda-modular integrality (archived smy57ytle_m7 Sec.2) and Betina-Lecouturier 2017 arXiv:1704.06941 mod-p congruence (p>=5); no prior for v2(a_ij)>=4\|d-i-j\| or R_N in Z[u,v] |
| 29 | B | B02-28-TheoremA | NOT FOUND | searched zbMATH/arXiv/Crossref/linkup (query log in report.md §4); closest Zhang arXiv:0912.3030 (=Q. J. Math. 59 (2008) 389-407) Cor. 3, Berndt-Kim PAMS 139 (2011) 3779-3788, McIntosh Ramanujan J. 45 (2018) 895-907 |
| 30 | B | B03-27-Theorem4.2 | ELEMENTARY | B03-27 Thm 2.1 (2.3)-(2.4) + Lemma 4.1 (4.2)-(4.3) (Al-Salam 1966/67; Agarwal 1969 diagonal action; Euler Lambert expansion); no prior formula found |
| 31 | B | B03-27-Theorem6.1 | KNOWN VARIANT | Abdeljawad-Baleanu, Commun. Nonlinear Sci. Numer. Simul. 16 (2011) 4682-4688, Def. 10 (48) and Ex. 9 (47), arXiv:1102.1444; Nagai, J. Nonlinear Math. Phys. 10 (2003) Suppl. 2, 133-142; Annaby-Mansour, LNM 2056 (2012) |
| 32 | B | B03-32-Theorem3.2 | ELEMENTARY | B03-32 Thm 3.1 (3.2) + Thm 2.2 (2.2) + Prop 2.1 (2.1) + zeta_H(-r,a)=-B_{r+1}(a)/(r+1) and Mellin constant term; closest prior variant Dowker J. Phys. A 44 (2011) 115402 eq (11) (integer k) |
| 33 | B | B03-32-Theorem5.2 | KNOWN VARIANT | Morpurgo, Int. Math. Res. Not. 1999 No. 20, 1101-1117 (Zbl 0963.58012), meromorphic continuation and simple poles at n/d,(n-2)/d,... for A_d (d=2gamma); residue = classical Weyl coefficient (Seeley 1967; Gilkey) |
| 34 | B | B12-15-Theorem4.1 | KNOWN VARIANT | Dowker, J. Phys. A 44 (2011) 115402 (arXiv:1010.0566) eq (11) with Barnes Bernoulli polynomials (integer k; odd-d vanishing), and arXiv:1310.0759 (continuation in k); B12-15 real-gamma Hurwitz/Stirling form agrees exactly at integer gamma and at gamma=1/2 |
| 35 | B | B12-15-Theorem6.1 | ELEMENTARY | B12-15 Thm 3.1 residues (3.4) + inverse-Mellin pole-to-heat-term correspondence; k=n case prior B03-32 Thm 5.2 / classical Weyl law (Seeley 1967) |
| 36 | B | B12-14-Theorem3 | ELEMENTARY | Elementary: same report vol. II swarm_smy4wuytj_m7 Lemma 3 + Theorem 2 branch-degree indices (deg_C(Y) k(aτ)=2d(a) if p odd, d(a) if p even; deg_C(k)=d(a)) and minimal-polynomial/norm argument; no closer external prior found (zbMATH/linkup, 27 Dec 2026). |
| 37 | B | B12-14-Theorem4 | ELEMENTARY | Elementary: archived vol. I swarm_smy4v4gqj_m4 Theorem 2 (real fractional AGM) + DLMF 20.7 theta duplication + geometric tail bound \|θ3(w)-1\|≤2r/(1-r); cf. Morita–Horiguchi, Numer. Math. 20 (1973) 425–430 for complex AGM convergence. |
| 38 | B | B12-13-Theorem2.5 | KNOWN VARIANT | Dorigoni–Kleinschmidt arXiv:2001.11035 (CNTP 15 (2021) 1–57) eqs. (3.18)–(3.20),(3.24) and Broadhurst–Dorigoni arXiv:2507.21352 (CNTP 20 (2026) 607–688) eq. (3.33)/(3.35); dictionary α=s−r, β=s, q=e^{−t}; positive-axis Borel branch point at t=1 with coefficient cos(πs−πr/2) and exponent 2s−r−1. |
| 39 | B | B02-31-Proposition3.2 | KNOWN VARIANT | Dowker arXiv:1310.0759 eqs. (2)–(4) and explicit \overline M(4,k), \overline M(6,k), \overline M(8,k), \overline M(10,k); J. Phys. A 44 (2011) 115402 / arXiv:1010.0566; dictionary n=d, γ=k, a_n(γ)=−2M(n,(n−1)/2,γ); explicit polynomials match a_4,a_6,a_8,a_10; target is k=m/2 rearranged via Q_n,W_r. |
| 40 | B | B02-26-TheoremC | ELEMENTARY | Elementary: archived vol. I swarm_smy4v4gqj_m7 eq. (6.4) cusp expansion + theta S-law (DLMF 20.7(viii)) + same-report (vol. V swarm_smy591bsg_m3) Lemma 3/Theorem B cusp rules; coefficient comparison forces s∈2Z>0; no closer external prior found. |
| 41 | C | B02-29-Theorem2 | KNOWN VARIANT | Broadhurst–Dorigoni arXiv:2507.21352 (CNTP 20 (2026) 607–688) eqs. (3.9),(3.33)/(3.35),(3.42)–(3.45) with s1=s2=0, χ1=χ2=χ, q=e^{−t}; Dorigoni–Kleinschmidt arXiv:2001.11035 eqs. (3.18)–(3.19) for trivial character; grouping m=n1n2 gives poles ±4π²m/q² and residues. |
| 42 | C | B10-35-Theorem2.1 | ELEMENTARY | Elementary: vol. III swarm_smy4yp98g_m5 Theorem 1.1 + vol. I swarm_smy4v4gqj_m5 eq. (4.6) (Euler pentagonal) + Jacobi triple product (Andrews, Theory of Partitions Ch. 2) + rational-root theorem; no closer external prior found. |
| 43 | C | B10-35-Theorem4.1 | ELEMENTARY | Euler pentagonal theorem (Andrews, Theory of Partitions, Ch.5) + Jacobi cube identity (Jacobi 1829; Andrews Ch.2) + archived B12-12 Thm 1.1 definitions of L_alpha; 3-line ratio derivation; no closer prior found (27 Dec 2026) |
| 44 | C | B03-27-Theorem2.1 | KNOWN VARIANT | Rajkovic-Marinkovic-Stankovic arXiv:0909.0387 Lemma 12 (eqs. (29)-(31)) at a->0+, lambda=n; Agarwal 1969 DOI 10.1017/S0305004100045060; archive reuse vol. ii m3 (1.10), vol. iii m3 (1.5) |
| 45 | C | B03-27-Proposition3.6 | ELEMENTARY | No closer prior; 3-line derivation from D_q f_beta = -q^beta/(1-q) f_{beta+1} and archived B03-27 Thm 3.2(3)/(3.8); reused vol. v m7 Remark 3.5 |
| 46 | C | B03-27-Proposition2.3 | PRIOR | Rajkovic-Marinkovic-Stankovic arXiv:0909.0387 Theorem 16 at a=0 (a->0+ limit), exact Caputo-RL q-relation; archive reuse vol. ii m3 (1.11), vol. iii m3 (1.9) |
| 47 | C | B03-32-Theorem3.1 | KNOWN VARIANT | Cunha-Freitas arXiv:2404.12114 Thm 2.4 & p.8 pole list (J. Number Theory 267 (2025) 134-175, DOI 10.1016/j.jnt.2024.08.004): zeta_{S^n}(s,lambda_n)=sum_{k>=1} d_k(k+a)^{-2s}=zeta_n(2s)-a^{-2s}; Hurwitz form/residues 2 lines |
| 48 | C | B03-32-Theorem4.1 | PRIOR | Chen-Shi arXiv:2401.02087v3 Theorem 1(3) at sigma=1/2 (same c_n=Gamma((n+1)/2)/((n-1)pi^{(n+1)/2})); earlier cf. Qing-Raske IMRN 2006 Thm 2.1, DOI 10.1155/imrn/2006/94172 |
| 49 | C | B12-15-Corollary7.1 | KNOWN VARIANT | Archived gamma=1/2 case B03-32 Remark 3.4 (det P_1 scales by R^{-zeta_n(0)}) + general rigid-rescaling formula Diaz arXiv:0803.0571 Sec. 3; dictionary order 1->2 gamma, zeta_n(0)->zeta_{n,gamma}(0), exponent -1->-2 gamma; 2-line chain rule |
| 50 | C | B12-13-Proposition2.6 | KNOWN VARIANT | Broadhurst-Dorigoni arXiv:2507.21352v2 (3.35)-(3.36),(3.41) [CNTP 20 (2026) 607-688]; Dorigoni-Kleinschmidt arXiv:2001.11035 (2.29)-(2.31),(2.39); dictionary (s1,s2)=(s-r,s), q=e^{-t}: cos(pi s-pi r/2)=0 kills the 2F1(...,1\|t) term; report Thm 2.4 (2.9) |
| 51 | C | B12-13-Theorem3.2 | KNOWN VARIANT | Sauzin arXiv:1405.0356 Thm 7.2 & §7.2 eq. (29) (standard Borel-Laplace remainder identity; dictionary z=1/t, phi-hat <-> B_K-tilde); Dorigoni-Kleinschmidt arXiv:2001.11035 (2.30); theta=0 clause (3.6) valid; theta!=0 clause defective as stated (Barnes integral (3.2) converges only for w>0) |
| 52 | C | B02-31-Corollary4.4 | ELEMENTARY | v m8 report.md Thm 4.2 l.429-439, Thm 4.3 l.441-462, Cor. 4.4 l.464-480 + archived iv m8 Cor. 5.2 l.673-691 + exact rational computation (verify.py §4; b_n(1/2)!=0 for even n<=16); Dowker arXiv:1010.0566 §7 is integer-order context only |
| 53 | C | B02-26-Corollary | ELEMENTARY | v m3 report.md Cor. l.122-138, proof §5 l.457-470; inputs: Fourier expansion of Dirichlet characters (Montgomery-Vaughan Ch. 9; Davenport Ch. 9) + definition (A4) of W_{2M,m}; no closer prior |
| 54 | C | B03-28-Proposition1 | ELEMENTARY | I m4 report.md Prop. 1 l.54-66, proof D(x^k)=kx^k => e^{uD}F(x)=F(e^u x); classical scaling flow generated by x d/dx (Olver, Applications of Lie Groups to Differential Equations, 2nd ed. 1993, Ch. 2) |
| 55 | C | B03-29-Theorem5.1 | KNOWN VARIANT | Miller-Ross (Wiley 1993) formula quoted in arXiv:1904.02577 eq. (6): D^mu e^{lambda x}=lambda^mu e^{lambda x} gamma(-mu,lambda x)/Gamma(-mu); dictionary lambda=B(q), x=alpha; Caputo/monomial cases Kilbas-Srivastava-Trujillo (2006) Ch. 2 |
| 56 | C | B03-29-Theorem6.1 | KNOWN VARIANT | classical eta transformation (Apostol, Modular Functions and Dirichlet Series, 2nd ed. 1990, Ch. 3) + product; explicit (q;q)_inf forms in Dorigoni-Kleinschmidt arXiv:2001.11035 App. A (A.7)-(A.8) and Banerjee-Wilkerson arXiv:1602.01085 Thm 3.2/(3.1); dictionary (q;q)_inf=e^{t/24} eta(it/2pi), P_alpha=(q;q)_inf^{-alpha} |

## Notes

- Slice reports: `.ultramath/smy66nyhz/m3, m2, m1, m4, m5, m6, m7, m8` (`report.md`, `next_status.tsv`).
- PRIOR items (4): `B03-29-Theorem6.2` (rank 17; Iskander–Jain–Talvola arXiv:1907.03026 Cor. 1.2, same asymptotic and constant for all α>0); `B02-31-Theorem4.3` (rank 23; Dowker arXiv:1310.0759 eq. (3) and §3, a_n(γ)=−2M(n,(n−1)/2,γ), odd polynomial with roots ±1/2 and odd-d vanishing); `B03-27-Proposition2.3` (rank 46; Rajkovic–Marinkovic–Stankovic arXiv:0909.0387 Thm 16 at a=0); `B03-32-Theorem4.1` (rank 48; Chen–Shi arXiv:2401.02087v3 Thm 1(3) at σ=1/2; cf. Qing–Raske IMRN 2006 Thm 2.1).
- NOT FOUND items (5, search-relative only): `B02-27-Theorem1` (rank 12; parity collapse P_N(X,k)≡(X+k)^{d(N)} mod 2 for every odd N; 56 zbMATH + 15 Crossref + web queries, closest Kronecker congruences mod p at prime level); `B02-27-Theorem2` (rank 28; 2-adic bound v₂(a_ij)≥4|d−i−j| and R_N∈Z[u,v]); `B12-15-Theorem5.1` (rank 5; exact general-γ determinant formula 0<γ<n/2, closest Dowker integer-order GJMS and archived γ=1/2 case); `B12-13-Theorem3.3` (rank 7; explicit sharp remainder bounds/optimal truncation, closest Dorigoni–Kleinschmidt and Broadhurst–Dorigoni); `B02-28-TheoremA` (rank 29; cusp asymptotics of the fractional q-Airy transform, closest Zhang arXiv:0912.3030, Berndt–Kim 2011, McIntosh 2018).
- Strongest KNOWN VARIANT calls: `B02-29-Theorem1` (rank 10) and `B02-29-Theorem2` (rank 41) and `B12-13-Theorem2.5`, `B12-13-Proposition2.6` via Broadhurst–Dorigoni arXiv:2507.21352 eqs. (3.30)–(3.44) (note the transseries parameter (3.42) is conjectural there; at s1=s2=0 the Borel transform is rational, so the target is unconditional); `B02-31-Proposition3.2` (rank 39) and `B12-15-Theorem4.1` (rank 34) via Dowker (integer order); `B03-28-Theorem3`, `B03-32-Theorem3.3`, `B12-15-Theorem3.1` via Shimura/Dowker–Cunha–Freitas/Seeley; `B12-14-Theorem2` (rank 6) archive-internal close variant of vol. I m4 Theorem 3; `B02-29-Theorem2`, `B12-15-Theorem4.1`, `B12-15-Theorem5.1` etc. via Dorigoni–Kleinschmidt arXiv:2001.11035.
- Proof-level observations recorded without changing status: `B12-13-Theorem3.2` (rank 51) — the θ≠0 clause and Lemma 3.1 holomorphy claim are defective as stated (|w^{−z}|=|w|^{−c_K} only on w>0); the θ=0 identity is the classical Borel–Laplace remainder identity (Sauzin arXiv:1405.0356 Thm 7.2/eq. (29)); `B02-31-Theorem4.2` (rank 8) and `B02-28-TheoremB` (rank 13) rest on earlier same-report items `B02-31-Proposition3.2` (rank 39, elsewhere in this wave) and `B02-28-TheoremA` (rank 29, NOT FOUND); if such dependencies were disallowed the two would be NOT FOUND; `B10-35-Theorem3.2` (rank 27) flagged borderline ELEMENTARY (strict few-lines reading NOT FOUND); `B12-15` summary line 44 typo `−27959/232243200` for the correct `−27859/232243200` (Theorem 4.1 line 380, B03-32 (3.6)).
