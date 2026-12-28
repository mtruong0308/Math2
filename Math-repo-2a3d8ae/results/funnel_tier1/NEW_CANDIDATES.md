# Theorem statements and priority status — tier-1 proofcheck funnel (27 Dec 2026)

Scope: the 31 statements printed with proofs in `results/funnel_tier1/NEW_THEOREMS.pdf`
(source `NEW_THEOREMS.tex`, 29 pp) from six proofchecked reports (B05-04, B02-10, B08-01,
B03-31, B08-15, B03-30).

**Priority audit (swarms `smy5xgr3z` and `smy5yqlr5`, search-relative; no absolute priority
claim).** All 31 statements were audited item by item against primary sources (arXiv, zbMATH,
Crossref, OpenAlex/OpenCitations, INSPIRE, DLMF, publisher pages). Outcome:
**2 PRIOR, 6 KNOWN VARIANT, 22 ELEMENTARY, 1 NOT FOUND.** Only **B08-15 Corollary 5.4**
remains a candidate new theorem in the sources searched; the other 30 are prior statements,
known variants, or short derivations from classical results. Full evidence, quotations and
locators are in `results/funnel_tier1/PRIORITY_AUDIT.md`; proofcheck verdicts are in
`VERDICT.md`; statement corrections in `CORRECTIONS.md`.

**Trimmed list.** `NEW_THEOREMS_TRIMMED.pdf` (source `NEW_THEOREMS_TRIMMED.tex`, 5 pp)
prints only the statement still candidate-new — B08-15 Corollary 5.4, with the B08-15
conventions, the statements of the cited results, its correction note, full proof and
priority line — plus a status table by report and the final count. The complete 31-item
record remains `NEW_THEOREMS.pdf` (29 pp). **Final count (audit complete):** the B03-30
entries (2 PRIOR, 1 ELEMENTARY) were confirmed by the one-member replacement swarm
`smy5yqlr5` (accepted 27 Dec 2026); the candidate-new count is **1** (B08-15 Corollary 5.4).

Status key: **PRIOR** = explicit prior statement (locator and specialization given);
**KNOWN VARIANT** = same mathematics in different notation/parameter range; **ELEMENTARY** =
short derivation from classical results; **NOT FOUND** = no closer prior found in the
sources searched.

| # | ID | statement | status | source / evidence |
|---|---|---|---|---|
| 1 | B05-04 T1 | Thm 1 fractional superalgebra | ELEMENTARY | 4-line algebra; $D_s$ prior (Hekmati–Mickelsson arXiv:0801.2522); reflection grading (Junker arXiv:2608.04503 eqs. (12)–(13)) |
| 2 | B05-04 T2 | Thm 2 spectrum, parity, Witten index | ELEMENTARY | spectrum prior (Hekmati–Mickelsson; companion Part I); parity pairing (Witten 1982) |
| 3 | B05-04 C3 | Cor 3 equivariant index | ELEMENTARY | one-line Fourier computation |
| 4 | B05-04 T6 | Thm 6 index rigidity under odd deformations | KNOWN VARIANT | Witten Nucl. Phys. B 202 (1982) 253–316 (DOI 10.1016/0550-3213(82)90071-2) pp. 258–259; Spector hep-th/9408126 App. A; Smilga 2112.13397 Thm 1 |
| 5 | B05-04 T7 | Thm 7 $s=1$ gauge; exact $c_2(s)$ | ELEMENTARY | classical gauge + 3-mode Kato computation; no prior for $c_2(s)$ |
| 6 | B05-04 T8 | Thm 8 odd-cycle fractional SUSY | ELEMENTARY | diagonal sign choice; determinant = companion Part V Thm 3.6 |
| 7 | B05-04 P9 | Prop 9 even-cycle obstruction | ELEMENTARY | 2-line linear algebra ($\lambda_{N/2}=4$ simple, $R$-fixed) |
| 8 | B02-10 T3.3 | Thm 3.3 Mellin expansion, log-periodic $P$ | KNOWN VARIANT | same-volume B02-02 Thm 4(ii–iii)/5(v); Bendikov–Cygan–Woess arXiv:1610.03292 Thm 3.2 |
| 9 | B02-10 T6.1 | Thm 6.1 profinite Ihara limit | ELEMENTARY | Terras cycle Ihara $(1-u^N)^{-2}$; Teichmüller limit |
| 10 | B02-10 T7.2 | Thm 7.2 first Newton slope | ELEMENTARY | Eulerian generating function + Worpitzky/Fermat + Legendre |
| 11 | B02-10 T7.4 | Thm 7.4 pole trichotomy | ELEMENTARY | Eulerian valuation estimate $v_\ell(A_n(B))=v_\ell(n!)$ |
| 12 | B08-01 T1.1 | Thm 1.1 finite-volume strain Ward identity | KNOWN VARIANT | Maulén–Davis–Pons arXiv:2403.09860 Eq. (1); Can et al. arXiv:2007.01523v2 Eq. (28) |
| 13 | B08-01 C1.2 | Cor 1.2 trace identity | ELEMENTARY | two-line symbol identity |
| 14 | B08-01 T2.2 | Thm 2.2 infinite-lattice tail | KNOWN VARIANT | scalar trace Hake–Keller–Pogorzelski arXiv:2601.00902 Thm A.1; archived `smy4pcj4c/m1` Lemma 3.1; tensor = differentiated Riesz kernel |
| 15 | B08-01 C4.2 | Cor 4.2 first-order strain response | ELEMENTARY | internal one-loop covariance (`smy4920nh/m6` Prop. 4.6; m8) + metric derivative |
| 16 | B08-01 P4.3 | Prop 4.3 one-loop Ward source pure trace | ELEMENTARY | 3-line Ward algebra; internal B09-06 Thm 2.1 |
| 17 | B03-31 T5.1 | Thm 5.1 fractional Lambert expansion | ELEMENTARY | Jacobi triple product (DLMF 20.5.3) + multiplier (Roncal–Stinga eq. (1.1)) |
| 18 | B03-31 T6.1 | Thm 6.1 Mellin transform, rational twists | ELEMENTARY | Mellin inversion/Hurwitz (De Nápoli–Stinga §2–3; DLMF 25.11) |
| 19 | B03-31 T7.1 | Thm 7.1 no scalar $S$-modular weight | ELEMENTARY | two-line cusp comparison |
| 20 | B08-15 T2.1 | Thm 2.1 transport identity | KNOWN VARIANT | $d=2,s=2$ classical (Witt–Mao 1994; Gould 1994; Mao–Witt 1998); general from [iii/m5] Props. 4–5 |
| 21 | B08-15 T3.1 | Thm 3.1 exact centered-ball formula | KNOWN VARIANT | $d=2,s=2$ Witt–Mao Eq. (14) $\sqrt{1+4/R^2}$; general by integrating T2.1 |
| 22 | B08-15 C3.2 | Cor 3.2 annular sources | ELEMENTARY | difference of two balls |
| 23 | B08-15 T4.1 | Thm 4.1 small-$R$ expansion | ELEMENTARY | inverse-function Taylor expansion |
| 24 | B08-15 T4.3 | Thm 4.3 large-$R$ master expansion | ELEMENTARY | elementary root bounds |
| 25 | B08-15 C4.4 | Cor 4.4 explicit demagnification radius $R_0$ | ELEMENTARY | mean-value bound from root inequalities |
| 26 | B08-15 P5.2 | Prop 5.2 strict decay at $s=1$ | ELEMENTARY | one-variable calculus; no prior found |
| 27 | B08-15 T5.3 | Thm 5.3 global magnification $s\ge1$ | ELEMENTARY | from Prop 5.2 and $\partial_p\mathcal M<0$; no prior found |
| 28 | B08-15 C5.4 | Cor 5.4 crossing, interval, global minimum | **NOT FOUND** | no prior located; proof is the self-contained strict-unimodality argument R1 — the only remaining candidate-new statement |
| 29 | B03-30 T3.2 | Thm 3.2 resonance $s=m$ triple-pole formula | **PRIOR** | Zhang arXiv:1901.01109 Cor. 4 Eq. (2.21) with $a=1,b=m$; also Dorigoni–Kleinschmidt arXiv:2001.11035 Eq. (3.7) |
| 30 | B03-30 P4.4 | Prop 4.4 failure of finite modular termination | **PRIOR** | Zhang arXiv:1901.01109 Cor. 6 Eq. (2.25) with $a=1,\alpha=3,b=1/2$; also Dorigoni–Kleinschmidt Eq. (3.7) |
| 31 | B03-30 T5.2 | Thm 5.2 root-of-unity radial asymptotics | ELEMENTARY | Auli–Bayad–Beck arXiv:1601.06839 Eq. (4.2) + Mellin residues; $C_1=(2/m)(\gamma-\log m)$ |

**Notes.** (i) Auditors differed only on labelling conventions: B08-01 T2.2 and B08-15
T2.1/T3.1 are listed KNOWN VARIANT here (classical $d=2,s=2$ endpoint or prior scalar kernel),
some auditors called them ELEMENTARY with the classical case noted; B08-15 P5.2/T5.3 are
listed ELEMENTARY (derivation given) though the B08-15 cluster auditor kept NOT FOUND for
lack of a named theorem; all agree on the facts. (ii) The priority audit is search-relative;
“NOT FOUND” is not a priority claim. (iii) Source corrections found: Witten DOI
`…90071-2` (not `…90071-1`); Can et al. arXiv v2 Eq. (28) (not (56)); added direct prior
Hekmati–Mickelsson arXiv:0801.2522 for the circle fractional Dirac operator. (iv) Census
counts and `new` class labels are screening-level and unchanged; the classifications above
supersede them for claims of novelty.
