# Priority audit of the 31 candidate new theorems (27 December 2026)

**Swarms.** `smy5xgr3z` (8 members: six cluster audits, database/full-text sweep, reduction-and-witness auditor, citation-lineage auditor) and the one-member replacement `smy5yqlr5` for the B03-30 cluster (the original B03-30 auditor ended before submitting; its draft report is retained at `.ultramath/smy5xgr3z/m6/report.md`; the replacement's report `.ultramath/smy5yqlr5/m1/report.md` was accepted on 27 Dec 2026 and confirms the B03-30 statuses T3.2 PRIOR, P4.4 PRIOR, T5.2 ELEMENTARY). **Model:** deepseek/deepseek-v4.1-flash, reasoning max. **Statuses are search-relative; no absolute priority claim.**

**Status conventions.** PRIOR = an explicit prior statement (with locator and specialization); KNOWN VARIANT = same mathematics in different notation/normalisation/parameter range; ELEMENTARY = a short derivation from classical results even if not stated verbatim; NOT FOUND = no closer prior found in the sources searched. Databases/tools: arXiv API/HTML/PDF, zbMATH Open, Crossref, OpenAlex (incl. forward citations), OpenCitations, INSPIRE, DLMF, direct publisher/ADS pages; access limits (HTTP 429/503, bot challenges, image-only ADS scans) are recorded in the member reports.

**Consolidated counts (31):** PRIOR **2** · KNOWN VARIANT **6** · ELEMENTARY **22** · NOT FOUND **1**.

Consolidation rule: where auditors differed on a labelling convention, the stronger supported prior claim is shown (the difference is noted); all agree that the item has a short derivation from the cited classical results. Only **B08-15 Corollary 5.4** remains NOT FOUND.

| # | ID | Statement | Status | Key sources / evidence |
|---|---|---|---|---|
| 1 | B05-04 T1 | Theorem 1: fractional superalgebra ($Q_1=D_s$, $Q_2=iRD_s$, $\{Q_a,Q_b\}=2\delta_{ab}H_s$, $\mathcal Q^2=0$) | ELEMENTARY | 4-line algebra; $D_s$ and spectrum prior: Hekmati–Mickelsson arXiv:0801.2522 (CMP 299 (2010) 741–763); Quan–Uhlmann arXiv:2204.00965; Bernstein 2016; reflection-graded $N=2$: Junker arXiv:2608.04503 eqs. (12)–(13); Post–Vinet–Zhedanov arXiv:1107.5844 |
| 2 | B05-04 T2 | Theorem 2: spectrum $\{0\}\cup\{n^{2s}\}$, parity pairing, $\operatorname{Tr}(Re^{-\beta H_s})=1$, index 1 | ELEMENTARY | Spectrum prior (Hekmati–Mickelsson; companion Part I $\Delta_0^se^{imx}=\lvert m\rvert^{2s}e^{imx}$); trace/index is the 2-line parity cancellation (Witten 1982) |
| 3 | B05-04 C3 | Corollary 3: $\operatorname{Tr}(RU_\theta e^{-\beta H_s})=1$ | ELEMENTARY | One-line Fourier computation from T2; no prior source found |
| 4 | B05-04 T6 | Theorem 6: index rigidity under odd deformations $\operatorname{Tr}(Re^{-\beta H_{s,f}})=1$ | KNOWN VARIANT | Classical Witten-index deformation invariance: Witten Nucl. Phys. B 202 (1982) 253–316, DOI 10.1016/0550-3213(82)90071-2, pp. 258–259; Spector arXiv:hep-th/9408126 App. A; Smilga arXiv:2112.13397 Thm 1; Bernstein–Brown PRD 31 (1985) 1515; Gesztesy–Simon JFA 79 (1988) 91–102 |
| 5 | B05-04 T7 | Theorem 7: $s=1$ pure gauge; $E_1(a)=1+a^2c_2(s)+O(a^4)$, $c_2(s)=(2^s-2)/(2(2^s-1))$ | ELEMENTARY | (i) classical gauge transformation; (ii) exact three-mode second-order Kato computation; no prior for $c_2(s)$ found |
| 6 | B05-04 T8 | Theorem 8: odd-cycle $Q_s^{(N)}$, $(Q_s^{(N)})^2=(L_N)^s$, supertrace 1, $\det'((L_N)^s)=N^{2s}$ | ELEMENTARY | Diagonal sign choice on classical cycle spectrum; determinant clause duplicates companion Part V Thm 3.6; no prior for the signed root found |
| 7 | B05-04 P9 | Proposition 9: even-cycle obstruction | ELEMENTARY | 2-line linear algebra from simple $R$-fixed eigenvalue $\lambda_{N/2}=4$; no prior source found |
| 8 | B02-10 T3.3 | Theorem 3.3: Mellin expansion and log-periodic $P$ | KNOWN VARIANT | Same-volume B02-02 Thm 4(ii–iii)/5(v); $P(x)=\frac{p-1}{p}F(x/\alpha)$ is the $\mathbb Q_p$ heat-kernel profile of Bendikov–Cygan–Woess arXiv:1610.03292 Thm 3.2 (J. Spectr. Theory 9 (2019) 195–226); exact two-series identity elementary. (Consensus: KV; one auditor E.) |
| 9 | B02-10 T6.1 | Theorem 6.1: profinite Ihara limit of $(1-u^{p^n})^{-2}$ | ELEMENTARY | Cycle Ihara $(1-u^N)^{-2}$ classical (Terras, Example 1); Teichmüller decomposition; no prior for the profinite limit found |
| 10 | B02-10 T7.2 | Theorem 7.2: first Newton slope for $B\not\equiv1\pmod\ell$ | ELEMENTARY | Eulerian generating function (Gessel arXiv:2101.07384; Iijima–Sasaki–Takahashi–Yoshinaga arXiv:1611.10147), Worpitzky/Fermat congruence, Legendre; no prior for $F_r$ (archive `smxvenfuf_m6`/`smxveokvc_m3` treat a different series) |
| 11 | B02-10 T7.4 | Theorem 7.4: pole trichotomy, slope $\gamma-\delta$ | ELEMENTARY | Same Eulerian valuation estimate $v_\ell(A_n(B))=v_\ell(n!)$; no prior source found |
| 12 | B08-01 T1.1 | Theorem 1.1: finite-volume strain Ward identity | KNOWN VARIANT | Parameter-derivative covariance identity: Maulén–Davis–Pons arXiv:2403.09860 Eq. (1); Can et al. arXiv:2007.01523v2 Eq. (28) (not Eq. (56)); no DGR-specific prior found |
| 13 | B08-01 C1.2 | Corollary 1.2: trace identity | ELEMENTARY | Two-line symbol identity $\sum_i b_{ii}=s q_\varepsilon^{2s}$ plus volume term |
| 14 | B08-01 T2.2 | Theorem 2.2: infinite-lattice tail | KNOWN VARIANT | Scalar trace explicitly prior: Hake–Keller–Pogorzelski arXiv:2601.00902 Thm A.1 ($d=3,\sigma=s$); archived `smy4pcj4c/m1` Lemma 3.1 eq. (3.5); tensor part is the twice-differentiated classical Riesz kernel. (Consensus: KV; some auditors E with scalar PRIOR.) |
| 15 | B08-01 C4.2 | Corollary 4.2: first-order strain response after mass renormalization | ELEMENTARY | Internal one-loop covariance (`smy4920nh/m6` Prop. 4.6; same-swarm m8) + metric derivative; $h$-dependent counterterm $r_h=3\lambda C_{\varepsilon,h}(0)$ |
| 16 | B08-01 P4.3 | Proposition 4.3: one-loop Ward source pure trace | ELEMENTARY | Three-line substitution in linearised Ward equation; internal Ward identity (archived B09-06 Thm 2.1) |
| 17 | B03-31 T5.1 | Theorem 5.1: fractional Lambert expansion | ELEMENTARY | Jacobi triple product (DLMF 20.5.3) + Fourier multiplier $L_s$ (Roncal–Stinga eq. (1.1)); no verbatim prior found |
| 18 | B03-31 T6.1 | Theorem 6.1: Mellin transform, rational twists, cusp asymptotics | ELEMENTARY | Standard Mellin inversion/Hurwitz formulas (De Nápoli–Stinga §2–3; DLMF 25.11); later companion vol. II m2 Thm 1.5 generalises it |
| 19 | B03-31 T7.1 | Theorem 7.1: no scalar $S$-modular weight | ELEMENTARY | Two-line cusp comparison (exponential vs power); Kaneko–Zagier quasimodular context |
| 20 | B08-15 T2.1 | Theorem 2.1: transport identity | KNOWN VARIANT | $d=2,s=2$ classical extended-source area formula: Witt–Mao ApJ 430 (1994) 505; Gould ApJ 421 (1994) L71; Mao–Witt MNRAS 300 (1998) 1041; Narayan–Bartelmann Eq. (25); general $(d,s)$ from archived [iii/m5] Props. 4–5. (Consensus: KV; m2 E.) |
| 21 | B08-15 T3.1 | Theorem 3.1: exact centered-ball formula $(Y^d-X^d)/R^d$ | KNOWN VARIANT | $d=2,s=2$ is Witt–Mao Eq. (14) $\sqrt{1+4/R^2}$; Gould Eq. (2.4); Lee et al. arXiv:0901.1316; general $(d,s)$ by integrating T2.1. (Consensus: KV; m2 E.) |
| 22 | B08-15 C3.2 | Corollary 3.2: annular sources | ELEMENTARY | Difference of two centered balls; $d=2,s=2$ shell formula Mao–Witt Eqs. (17),(19) |
| 23 | B08-15 T4.1 | Theorem 4.1: small-$R$ expansion | ELEMENTARY | Inverse-function Taylor expansion at $y=1$; $d=2,s=2$ expansion of $\sqrt{1+4/R^2}$ |
| 24 | B08-15 T4.3 | Theorem 4.3: large-$R$ master expansion | ELEMENTARY | Elementary root bounds $R<Y<R+R^{-p}$, $(R+1)^{-1/p}<X<R^{-1/p}$; no prior general $(d,s)$ found |
| 25 | B08-15 C4.4 | Corollary 4.4: explicit demagnification radius $R_0$ | ELEMENTARY | Mean-value bound from the root inequalities; strict at $R=R_0$ |
| 26 | B08-15 P5.2 | Proposition 5.2: strict decay at $s=1$ | ELEMENTARY | One-variable calculus: sign of $\phi(X)-\phi(Y)$, $\phi(t)=t^d/(t^{d+1}+d)$; no prior found (m2 kept NOT FOUND) |
| 27 | B08-15 T5.3 | Theorem 5.3: $s\ge1\Rightarrow\mathcal M_{d,s}(R)>1$ | ELEMENTARY | From P5.2 and $\partial_p\mathcal M<0$; no prior found (m2 kept NOT FOUND) |
| 28 | B08-15 C5.4 | Corollary 5.4: crossing, $\{R:\mathcal M<1\}=(R_c,\infty)$, minimum $<1$ | **NOT FOUND** | No prior located; proof is the self-contained strict-unimodality argument R1 (convexity of $F(\tau)$); the only remaining candidate-new statement |
| 29 | B03-30 T3.2 | Theorem 3.2: resonance $s=m$ triple-pole formula | **PRIOR** | Zhang arXiv:1901.01109 Cor. 4 Eq. (2.21) with $a=1,b=m,x=t$; also Dorigoni–Kleinschmidt arXiv:2001.11035 Eq. (3.7) at $\alpha=\beta=m$ |
| 30 | B03-30 P4.4 | Proposition 4.4: failure of finite modular termination at $r=3,s=1/2$ | **PRIOR** | Zhang arXiv:1901.01109 Cor. 6 Eq. (2.25) with $a=1,\alpha=3,b=1/2$; also Dorigoni–Kleinschmidt Eq. (3.7) at $(\alpha,\beta)=(1/2,-5/2)$; nontermination addendum elementary |
| 31 | B03-30 T5.2 | Theorem 5.2: root-of-unity radial asymptotics | ELEMENTARY | Pole part of $D(w,\omega)$: Auli–Bayad–Beck arXiv:1601.06839 Eq. (4.2) (entire remainder) + Mellin residues; $C_1=(2/m)(\gamma-\log m)$; $s=0$ case Dorigoni–Kleinschmidt §2.4; no verbatim prior found |

## Source corrections surfaced by the audit

- Witten, *Constraints on supersymmetry breaking*, Nucl. Phys. B 202 (1982) 253–316: the DOI printed in `B05-04/report.md` (`10.1016/0550-3213(82)90071-1`) is a 404; the correct DOI is **10.1016/0550-3213(82)90071-2**.
- Can et al. arXiv:2007.01523v2: the covariance identity is Eq. (28) (v2 has equations only up to (43)); m4's "Eq. (56)" is not in arXiv v2.
- Added prior not in the original prior-work list: Hekmati–Mickelsson arXiv:0801.2522 (circle fractional Dirac operator $D^q=\sum\operatorname{sgn}(k)\lvert k\rvert^q$ and its spectrum); reflection-graded $N=2$ algebra (Junker arXiv:2608.04503 eqs. (12)–(13)); Hake–Keller–Pogorzelski arXiv:2601.00902 Thm A.1 for the scalar lattice Riesz tail; Zhang arXiv:1901.01109; Auli–Bayad–Beck arXiv:1601.06839.

## Wording changes applied to NEW_THEOREMS.pdf / NEW_CANDIDATES.md

1. Title retitled from "Candidate New Theorems to Mathematics" to "Theorem Statements from the Tier-1 Proofcheck Funnel" (subtitle: "Full statements and proofs, with a dedicated priority audit") — 30 of the 31 items are PRIOR/KNOWN VARIANT/ELEMENTARY.
2. Abstract and title-page box state the audit outcome (2 PRIOR · 6 KNOWN VARIANT · 22 ELEMENTARY · 1 NOT FOUND; only B08-15 Cor 5.4 remains NOT FOUND).
3. Each item's "Novelty" line replaced by a "Priority" line carrying the status and the source(s)/locator.
4. B03-30 section introduction corrected: none of its three listed items is new (T3.2 and P4.4 are PRIOR via Zhang arXiv:1901.01109; T5.2 ELEMENTARY).
5. `NEW_CANDIDATES.md` rewritten to carry the statuses; candidate-new list narrowed to the single NOT FOUND item.

## Trimmed draft of the theorem list

`results/funnel_tier1/NEW_THEOREMS_TRIMMED.pdf` (source `NEW_THEOREMS_TRIMMED.tex`, 5 pp)
is the trim requested after the audit: it keeps only the statement still candidate-new —
**B08-15 Corollary 5.4** — with the B08-15 conventions, the statements (only) of the
results cited in its proof, its correction note, the full proof (strict-unimodality
argument R1) and its priority line; a status table lists the 30 excluded items by report.
The complete 31-item record remains `NEW_THEOREMS.pdf` (29 pp). **Final count (audit complete):**
the B03-30 entries — T3.2 PRIOR (Zhang arXiv:1901.01109, Cor. 4 Eq. (2.21), with a=1, b=m, x=t),
P4.4 PRIOR (Zhang Cor. 6 Eq. (2.25), with a=1, α=3, b=s) and T5.2 ELEMENTARY — were
confirmed by the one-member replacement swarm `smy5yqlr5` (accepted 27 Dec 2026). The
consolidated counts stand (2 PRIOR, 6 KNOWN VARIANT, 22 ELEMENTARY, 1 NOT FOUND) and the
final candidate-new count is **1: B08-15 Corollary 5.4**.
