# Priority audit — WAVE 4 (six unaudited tier-1 Kaluza–Klein / fractional-calculus reports, 44 targets): final table (27 Dec 2026)

All eight directions of swarm `smy664e0f` are accepted (8/8). Wave 4 audited the 44 candidate-new items of the six tier-1
reports of `results/census/STRONG_CANDIDATES.md` that were never proofchecked or audited: B02-02 and B01-05 (Kaluza–Klein),
B08-34, B08-04, B10-07 and B03-17 (fractional calculus / QFT / stable noise). Targets ordered by distinctiveness in
`NEXT_PRIORITY_TARGETS_WAVE4.md`; statuses are search-relative only.

## Final counts

| status | count |
|---|---:|
| PRIOR | 3 |
| KNOWN VARIANT | 5 |
| ELEMENTARY | 36 |
| NOT FOUND | 0 |
| **total** | **44** |

## Combined priority-audit counts, waves 1–4

| wave | targets | PRIOR | KNOWN VARIANT | ELEMENTARY | NOT FOUND |
|---|---:|---:|---:|---:|---:|
| wave 1 | 26 | 4 | 3 | 19 | 0 |
| wave 2 | 14 | 0 | 3 | 11 | 0 |
| wave 3 | 59 | 2 | 14 | 43 | 0 |
| wave 4 | 44 | 3 | 5 | 36 | 0 |
| **total** | **143** | **9** | **25** | **109** | **0** |

(Wave-1/2/3 counts from `PRIORITY_AUDIT_NEW26.md`, `PRIORITY_AUDIT_WAVE2.md`, `PRIORITY_AUDIT_WAVE3.md`. Waves 5–8 are still running.)

## Slices

| slice | member | ranks | targets | PRIOR | KNOWN VARIANT | ELEMENTARY | NOT FOUND |
|---|---|---|---:|---:|---:|---:|---:|
| Wave4-A | m4 | 1–6 | 6 | 0 | 0 | 6 | 0 |
| Wave4-B | m2 | 7–11 | 5 | 0 | 0 | 5 | 0 |
| Wave4-C | m3 | 12–17 | 6 | 0 | 1 | 5 | 0 |
| Wave4-D | m8 | 18–22 | 5 | 0 | 0 | 5 | 0 |
| Wave4-E | m5 | 23–28 | 6 | 0 | 2 | 4 | 0 |
| Wave4-F | m7 | 29–33 | 5 | 0 | 1 | 4 | 0 |
| Wave4-G | m1 | 34–39 | 6 | 3 | 1 | 2 | 0 |
| Wave4-H | m6 | 40–44 | 5 | 0 | 0 | 5 | 0 |

## Target statuses

| rank | tier | target | status | source |
|---:|---|---|---|---|
| 1 | A | B08-34-Theorem1 | ELEMENTARY | no closer prior; dominated convergence on x^{-b}int x^alpha dmu + diagonal spectral counting (source report Lemma 9, §3.2); derivation report.md §2.1; 161 completed queries 27 Dec 2026 |
| 2 | A | B08-34-Theorem2 | ELEMENTARY | no closer prior; classical Laplace Abelian lemma by substitution and dominated convergence (Feller Vol. II Ch. XIII; source report Lemma 10, §3.3) + Theorem 1 spectral step; derivation report.md §2.2; 161 completed queries 27 Dec 2026 |
| 3 | A | B08-34-Theorem3 | ELEMENTARY | no closer prior; explicit r=1/4 beta_n=2^{-2^n} oscillating atomic construction verified by elementary exponential-sum estimates and integer-square intervals (source report §3.4); derivation report.md §2.3; borderline strict few-lines reading -> NOT FOUND; 161 completed queries 27 Dec 2026 |
| 4 | A | B08-34-Theorem4 | ELEMENTARY | no closer prior; one-variable calculus and floor/ceiling counting (source report §3.5); derivation report.md §2.4; wording note on 'nearest square' (k_0 maximizer definition correct); 161 completed queries 27 Dec 2026 |
| 5 | A | B03-17-Theorem5 | ELEMENTARY | no closer prior for full statement; three-series criterion + symmetric alpha-stable tail constant (Samorodnitsky-Taqqu §1.3) + regular-variation one-big-jump closure (source report Lemmas 2-4); derivation report.md §2.5; closest related prior Cambanis-Rosinski-Woyczynski 1985; 161 completed queries 27 Dec 2026 |
| 6 | A | B03-17-Theorem7 | ELEMENTARY | no closer prior; classical symmetric alpha-stable series criterion + tail constant (Samorodnitsky-Taqqu §1.3) + lattice counting and period average (source report Lemmas 5,7, §6); derivation report.md §2.6; closest related context Marcus-Pisier 1984; 161 completed queries 27 Dec 2026 |
| 7 | A | B08-04-Theorem2.2 | ELEMENTARY | no closer prior found (139 external queries, 27 Dec 2026); direct specialisation of same-report Thm 2.1 recurrence (2.3) + s=1 formula (1.8); 4-line sign analysis, report.md lines 183-199; archive precursor B09-2 Cor 2.4 only qualitative |
| 8 | A | B08-04-Corollary3.4 | ELEMENTARY | no closer prior found (139 external queries, 27 Dec 2026); read-off from same-report Thm 3.3/Lemmas 3.1-3.2 eqs (3.8)-(3.10) + archived weight 4s-7 (B07-8 Prop 1.4), report.md lines 277-281; B09-2 Thm 3.1/B07-8 §1.3 are partial/different antecedents |
| 9 | A | B03-17-Corollary6 | ELEMENTARY | no closer prior found (139 external queries, 27 Dec 2026); specialisation of same-report Thm 5 (5.1)-(5.2) + classical SαS tail (Samorodnitsky-Taqqu Prop 1.2.15) + one-big-jump sum lemma (Embrechts-Klüppelberg-Mikosch §1.3; report Lemma 3) + lattice sum iff β>d/2 + (2.12); report.md lines 272-293 |
| 10 | A | B08-04-Theorem4.1 | ELEMENTARY | no closer prior found (139 external queries, 27 Dec 2026); exact one-loop Feynman-parameter/Beta/tensor-moment computation from classical inputs + archived scalar bubble B07-8 Lemma 2.2, report.md lines 293-322, verify.py lines 144-273 (115 checks rerun); borderline computational, strict few-lines reading would be NOT FOUND |
| 11 | A | B03-17-Corollary8 | ELEMENTARY | no closer prior found (139 external queries, 27 Dec 2026); direct comparison corollary of same-report Thm 7 + Cor 6/Thm 5(3) with archived Part VIII Thm 6 at H=1/2, report.md lines 329-331 |
| 12 | A | B02-02-Result5 | ELEMENTARY | B02-02 Thm 5 (line 348) explicit ζ_α(s)=(p-1)/(p^{αs}-p) + classical p-adic non-continuity of n↦p^n (Mahler 1958, J. Reine Angew. Math. 199, 23–34; Conrad, p-adic interpolation, Thm 2.1/Rem 2.4); no prior obstruction found |
| 13 | A | B10-07-Theorem2 | KNOWN VARIANT | Elizalde–Cognola–Zerbini, Nucl. Phys. B 532 (1998) 407–428, arXiv:hep-th/9804118, Eqs. (2.1),(2.10)-(2.11),(2.17) with H=A, V=4, h=2, D=4, g0=1, K0=a0=1/32 gives 1/8−2log2 and e^{1/8}/4 |
| 14 | A | B10-07-Theorem3 | ELEMENTARY | Three-line algebra from B10-07 Eqs. (0.10),(0.12) (report Theorem 1/Lemma 2): log det'P4 − 2 log det'A = −6 log Glaisher + (1/2)log2 − 1/24; no prior CP² ratio found |
| 15 | A | B10-07-Theorem5 | ELEMENTARY | Definitional spectral fractional calculus ζ_{A^r}(s)=ζ_A(rs) (standard complex powers, Seeley 1967) + B10-07 Eq. (0.10)/Theorem 1; no prior CP² fractional determinant found |
| 16 | A | B01-05-Theorem4.1 | ELEMENTARY | B02-04 Thm 4.1 local Igusa factors (same volume, earlier; class cls; cf. Cowan–Katz–White arXiv:1506.07869) + (1−p^{-1}) factorization + Euler products of ζ_S,L_S + Mertens; no prior exact global formula found |
| 17 | A | B01-05-Corollary4.3 | ELEMENTARY | Specialization of B01-05 Thm 4.1 to Q=x²+y², S={2}, χ_{-4}, plus parity split for Z_{Q,2}, classical Z_Q^∞(t)=4ζ(t)β(t) and β(1)=π/4; no prior exact all-prime identity found |
| 18 | A | B03-17-Theorem9 | ELEMENTARY | no closer prior found (61 external requests: arXiv/zbMATH/Crossref/Linkup, 27 Dec 2026); elementary derivation from spectral definition (7.1)-(7.5) + parallelogram inequality (Lemma 6) + explicit spacelike-separated bumps; report.md lines 187-199, 335-382; nearest context Pryhara-Shevchenko arXiv:1707.08415 and Samorodnitsky-Taqqu 1994 |
| 19 | A | B08-04-Theorem3.3 | ELEMENTARY | no closer prior found (61 external requests, 27 Dec 2026); elementary: archived Gamma^(4)/bubble (B07-8 Lemma 2.2) x classical harmonic Riesz convolution (report Lemmas 1.2, 3.1, 3.2, lines 218-276); L_h(1)=5/256, C4^num(1)=35/1024 rechecked; no external prior |
| 20 | A | B08-04-Corollary2.4 | ELEMENTARY | no closer prior found (61 external requests, 27 Dec 2026); elementary corollary of report Theorem 2.1/2.2 (lines 166-216) + archived DGR symbol and one-step mixing (B07-8 Prop 1.4; B09-2 Cor 2.4, w_out=8s-8) |
| 21 | B | B08-04-Theorem2.1 | ELEMENTARY | no closer prior found (61 external requests, 27 Dec 2026); elementary row-by-row triangular solve of archived K_ell kernel (B09-2 Theorem 2.2 -> report Theorem 1.4) + Stirling bound (report (1.9)), report.md lines 127-154, 166-181; qualitative precursor B09-2 Cor 2.4 |
| 22 | B | B08-04-Theorem5.1 | ELEMENTARY | no closer prior found (61 external requests, 27 Dec 2026); elementary Bernoulli ODE y=1/g extending archived truncated RG witness (B07-8 Prop 2.5; B09-2 Prop 4.1) + report Theorem 4.1; report.md lines 293-388; v->0 needs lambda_v<0 (true for B_v(s), not arbitrary B_v in R) |
| 23 | B | B08-04-Proposition5.2 | ELEMENTARY | archived tower smy4pcj4c_m2 Cor. 2.4 + archived triangular-ODE witness smy4nezdq_m8 Prop. 2.5; explicit lower-triangular variation-of-constants derivation; no external prior found (zbMATH/Crossref/arXiv/web, 27 Dec 2026) |
| 24 | B | B10-07-Theorem1 | KNOWN VARIANT | scalar-A values/determinant prior: Anninos-Baracco-Brian-Denef arXiv:2505.11330v3 eqs. (4.11),(5.8),(B.2) (g_A=4g dictionary); Spreafico arXiv:math/0110175 §4 (ζ(0)=-89/30=4×; printed ζ'(0) discrepancy noted); Awonusika JNT 190 (2018) 131-155 abstract; Hajli JNT 208 (2020) 120-147 abstract; P2/P4 shifts elementary from report eqs. (2.2),(2.4) |
| 25 | B | B10-07-Theorem4 | ELEMENTARY | classical constant-rescaling zeta law (det'L_c=c^{-2q ζ_L(0)}det'L) + ζ(0) values (Anninos et al. arXiv:2505.11330v3 eq. (5.8); report eqs. (0.6)); no CP² scaling prior found (zbMATH/Crossref/arXiv/web, 27 Dec 2026) |
| 26 | B | B10-07-Proposition3 | ELEMENTARY | partial-fraction telescoping (ζ_P4(2)=1/256·1/16) and Hurwitz-expansion evaluation at s=-1 (ζ_R(-5)=-1/252, ζ_R(-3)=1/120) from report eqs. (0.3),(0.4),(2.3); no prior for exact values found (zbMATH/Crossref/arXiv/web, 27 Dec 2026) |
| 27 | B | B10-07-Corollary2 | KNOWN VARIANT | scalar-A pole/residue prior: Spreafico arXiv:math/0110175 Prop. 3 + §4 (multiplicity factor 4 dictionary); Anninos et al. eq. (4.11) a4=31/120 and eq. (5.8); Awonusika JNT 190 (2018) abstract/zbMATH review (heat coefficients n=1..5); P2/P4 pole parts elementary from report eqs. (2.2),(2.4) |
| 28 | B | B01-05-Theorem5.1 | ELEMENTARY | local cusp factor B02-04-Theorem5.1 (padic_kk_findings/swarm_smxvenfuf_m4) and Nicaise arXiv:1708.09637 Example 1 (classical plane-cusp local data near origin, p>3); Mertens theorem (report Lemma 2.1) + Euler-product rearrangement; no prior global cusp product found (zbMATH/Crossref/arXiv/web, 27 Dec 2026) |
| 29 | B | B01-05-Theorem3.1 | ELEMENTARY | Mertens + Euler product + local monomial Igusa formula (B02-04/m4 Thm 3.1); 3-line derivation in report.md |
| 30 | B | B01-05-Theorem6.1 | ELEMENTARY | PNT/Mertens prime-sum estimates (B01-05 Lemmas 2.1-2.2) + local expansions (1.2),(4.6),(5.2); derivation in report.md |
| 31 | B | B01-05-Corollary6.2 | ELEMENTARY | 5-line ratio argument from B01-05 Theorem 6.1; no prior located |
| 32 | B | B01-05-Proposition6.3 | ELEMENTARY | explicit pole at s=0 from B01-05 Thms 3.1/4.1/5.1 vs 2R^{2s}zeta(2s)\|_{0}=-1 and B02-02 Thm 5 zeta_alpha(0)=-1 |
| 33 | C | B02-02-Result3 | KNOWN VARIANT | Bendikov-Cygan-Woess J. Spectr. Theory 9 (2019) 195-226 Thm 3.2 (arXiv:1610.03292) + Sun arXiv:2608.26726v2 Thms 1.1,3.1,Rem 4.6 + CCZG St. Petersburg Math. J. 29 (2018) 529-544 Ex 5.1 / Vladimirov 1990 |
| 34 | C | B02-02-Result4 | PRIOR | Chacón-Cortés–Zúñiga-Galindo, St. Petersburg Math. J. 29 (2018) 529–544, Ex. 5.1 p. 8 & Thm 7.5 p. 15 (arXiv:1511.02146), n=1, β=α; Karlsson arXiv:1907.01832 §4.1 p. 10; archive duplicate B02-10 Thm 4.1 |
| 35 | C | B02-02-Result1 | PRIOR | Chacón-Cortés–Zúñiga-Galindo (2018) Ex. 5.1 p. 8 & Prop. 5.3 p. 7 (arXiv:1511.02146), n=1, β=α; Sun arXiv:2608.26726v2 Thm 3.1 p. 13; archive duplicates B02-10 Thm 2.1, B02-09 Thm 1 |
| 36 | C | B02-02-Result2 | PRIOR | Chacón-Cortés–Zúñiga-Galindo (2018) Lemma 6.1 pp. 8–9 (arXiv:1511.02146), n=1, β=α (+1 constant mode); archive duplicate B02-10 Thm 3.1; BCW arXiv:1610.03292 Thm 3.2 (profile) |
| 37 | C | B02-02-Result6 | ELEMENTARY | Classical Newton-polygon theorem (Koblitz, p-adic Numbers, 2nd ed., Ch. IV §3; Gouvêa §6.4) + spectrum (B02-02 Thm 1 / CCZG Ex. 5.1); no closer prior found; cf. B02-10 §7.6 (later same-batch remark) |
| 38 | C | B02-02-Result7 | ELEMENTARY | Local zeta formula (B02-02 Thm 5(i) / CCZG Ex. 5.1) + Chebyshev/PNT for ϑ(X) + Mertens Σ_{q≤X}1/q = log log X + O(1); no closer prior found |
| 39 | C | B03-17-Proposition11 | KNOWN VARIANT | Khoshnevisan–Nualart, Bernoulli 14 (2008) 899–925, eqs. (1.2)–(1.3) p. 900, eq. (2.1) p. 902, Ex. 2.2 p. 903 (arXiv:0709.3165; noise normalization χ=1/2 vs 1); cf. Balan, ALEA 20 (2023) eq. (8) |
| 40 | C | B03-17-Theorem4 | ELEMENTARY | Samorodnitsky–Taqqu 1994 (Zbl 0925.60027) Prop. 1.2.16 + one-big-jump tail (ibid. §1.2, Ch. 3 §3.4–3.5; Feller Vol. II Ch. VIII & XVII §5–6; Zolotarev 1986 Zbl 0589.60015) + integration by parts; proof in B03-17 report.md lines 214–233; no closer prior found (27 Dec 2026) |
| 41 | C | B08-34-Corollary5 | ELEMENTARY | direct computation from Definitions 1.1–1.3 (B08-34 report.md lines 210–214, proof line 372); inputs Sylvester diagonal inertia + earlier Theorems 1(1)–(2), 4(3); no closer prior found (27 Dec 2026) |
| 42 | C | B08-34-Corollary8 | ELEMENTARY | diagonalization of q_mu (Definition 1.3) + Theorem 1(1)–(2) + Theorem 4(3) + classical Pontryagin-space definition (Bognár 1974 Zbl 0286.46028; Azizov–Iokhvidov 1989 Zbl 0714.47028); B08-34 report.md line 221, proof line 378; no closer prior found (27 Dec 2026) |
| 43 | C | B08-34-Corollary6 | ELEMENTARY | verbatim repetition of Theorem 1 proof on Z^d (B08-34 report.md lines 216–217, proof line 374): dominated convergence + local finiteness #{k in Z^d: \|k\|^2 < X} < infinity + #{\|k\|_inf <= N}=(2N+1)^d; no closer prior found (27 Dec 2026) |
| 44 | C | B08-34-Corollary7 | ELEMENTARY | Plancherel + multiplication-operator spectral theorem + continuity/non-atomicity of Lebesgue measure (B08-34 report.md line 219, proof line 376): negative spectral subspace is L^2({phi_mu(\|xi\|^2)<0}), empty or infinite-dimensional; no closer prior found (27 Dec 2026) |

## Notes

- Slice reports: `.ultramath/smy664e0f/m4, m2, m3, m8, m5, m7, m1, m6` (`report.md`, `next_status.tsv`).
- Strongest calls: B02-02 Result4/Result1/Result2 PRIOR (Chacón-Cortés–Zúñiga-Galindo 2018, Ex. 5.1, Lemma 6.1, Thm 7.5; Sun arXiv:2608.26726v2 Thm 3.1; archive duplicates B02-10/B02-09); B10-07 Theorem1/Corollary2 and Theorem2 KNOWN VARIANT (Anninos et al. arXiv:2505.11330v3 eqs. (4.11),(5.8); Elizalde–Cognola–Zerbini arXiv:hep-th/9804118; Spreafico math/0110175); B02-02 Result3, B01-05 Theorem3.1/6.1 etc. known variants/elementary as per slice tables.
- Proof-level observations recorded without changing status: B08-04-Theorem5.1's v→0 conclusion needs λ_v<0 (true for the report's B_v(s), not arbitrary B_v∈R); B08-04-Corollary3.4 wording on superficial degree/log divergence; B08-34-Theorem3 flagged borderline ELEMENTARY (strictest reading NOT FOUND); B10-07-Theorem1/Corollary2 note a printed ζ'(0) discrepancy in Spreafico, used only via ζ(0)/pole structure.
