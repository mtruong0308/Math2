# Funnel verdict — five candidate theorem packages

**Swarm:** `smy5blei1` (8 members, deepseek/deepseek-v4.1-flash, reasoning max, 200 model calls/member, 360 min budget).
**Date:** 27 December 2026.
**Sources:** read-only copies in `results/funnel/<PKG>/` (see `README.md`); companion originals not touched.
**Reports:** member reports live under `.ultramath/smy5blei1/m<k>/report.md` (list at the end).

**Outcome.** Seven directions were accepted (five proofchecks, one novelty report for
FUJITA+S2RES, one artifact/provenance audit). The adversarial direction ended without a
formal submission; its complete report and scripts are on disk at
`.ultramath/smy5blei1/m8/`. **Four of the five packages survive with local corrections.
FUJITA is defective: the quantitative bound of Theorem A is false, with an explicit
counterexample.** The qualitative Fujita exponent may still be true, but the package's
argument does not establish it as written.

## Verdict table

| Package | Proofcheck | Novelty | Outcome |
|---|---|---|---|
| RENYI | VERIFIED WITH CORRECTION | exact thresholds SURVIVES; qualitative threshold PRIOR | The sharp concavity thresholds $\alpha_n$ stand ($\alpha_3\approx1.8092$, $\alpha_4\approx1.6811$, $\alpha_5\approx1.5970$); one local typo in 5d. |
| MONOTONE | VERIFIED | PRIOR (classical) | Correct self-contained exposition; all four rows of the classification and order independence are classical (Ando–Hiai, Hiai–Sano, Kraus, Löwner). |
| LOEWNER | VERIFIED WITH CORRECTION (both reports) | classical ingredients PRIOR; fixed-state classification and unbounded theorem SURVIVES/UNCERTAIN | Main theorems hold; one false displayed finite-$t$ inequality in report V (repairable), one scope wording in report IV, several local slips. |
| FUJITA | **GAP OR FALSE** | Theorem B explicit ball SURVIVES; Theorem A quantitative claim gets no credit | **Theorem A's bound (0.3)/(0.5) is false** (reversed inequality; explicit datum with a mild solution past the asserted $T_*$). Lemmas 1–2, Theorem B and Cor. C(ii) stand. |
| S2RES | VERIFIED WITH CORRECTION | kernel and Bessel–Abel representations PRIOR; Lemma A/B, concavity, metric range SURVIVES | $R_s$ is a metric iff $1<s\le3/2$ (endpoint included); four local corrections; the integral representation (0.4)–(0.6) is prior (Minakshisundaram 1949; De Nápoli–Stinga 2019). |

---

## 1. RENYI — sharp Rényi-entropy concavity thresholds on $D_n$, $n=2,3,4,5$

**Verdict:** 2d VERIFIED, 3d VERIFIED, 4d VERIFIED, 5d VERIFIED WITH CORRECTION; package VERIFIED WITH CORRECTION.
Independent recomputation confirms the endpoints
$\alpha_3=1+\tau_3=1.8092052676588483046\ldots$,
$\alpha_4=1.6810942542458950832\ldots$,
$\alpha_5=1.5970256624344423580\ldots$, and $\alpha_2=2$, together with the
"failure for every $n\ge5$" padding argument.

**Corrections / issues**
- `RENYI/source_report_5d.md:321`: $p_i^{\alpha-\beta}=p_i^2$ is a typo; here
  $\beta=2-\alpha$, so $\alpha-\beta=2\alpha-2=2\tau$ and the correct statement is
  "$p_i^{2\tau}$ independent of $i$"; the conclusion (all $p_i$ equal) still follows.
- `RENYI/source_report_5d.md:588`: editing leftover "?" inside the correct factorisation.
- `RENYI/source_verify_4d.py:32–44` (and the analogous helper in `source_verify_5d.py:51–59`): the auxiliary `d2psi_dL2` formula is incomplete ($B'=Br$, so $d/dL[B(rc+\tau s)]=B[(r^2+dr)c+2r\tau s+\tau^2(c+1)]$). The assertion at line 193 remains true because the true second derivative is also negative; no proof step uses the helper.
- `RENYI/source_report_2d.md:532`/`source_verify_2d.py:223,248`: prose quotes observed slacks ($>10^{-4}$) while the script only enforces $<10^{-11}$ and $>-10^{-9}$.
- `RENYI/source_report_5d.md:795` (§6 item 6): describes random concavity violations above $\alpha$, but the script checks $Q_\alpha>\alpha$ on rational diagonal vectors there (equivalent via Lemma 3.1).

**Novelty.** Concavity for $0<\alpha\le1$ and Schur-concavity for $\alpha>0$ are PRIOR
(Ho–Verdú ISIT 2015, quoting Ben-Bassat–Raviv 1978; Bebiano et al. arXiv:1706.00442);
the qualitative $N$-dependent threshold is PRIOR/ADJACENT (Bengtsson–Życzkowski, 2nd ed.
§2.7, with Harremoës' bound $q_*\le1+\ln4/\ln(N-1)$). The exact values $\alpha_n=1+\tau_n$,
the root characterisation $M_n(\tau_n)=\tau_n$, and the all-$n\ge5$ failure statement
were not found in the literature (SURVIVES, not a proof of novelty). A removed Zenodo
record was found but not counted as a prior source.

**Artifact grade:** HIGH.

## 2. MONOTONE — real-order matrix monotonicity and convexity on the positive-definite cone

**Verdict:** VERIFIED. Theorem 0.1 (all four rows), endpoints $p\in\{-1,0,1,2\}$,
order independence, and all proof steps check out. No mathematical gap found.

**Editorial remarks only**
- `MONOTONE/source_report.md:174` says all counterexamples are positive-definite; the intermediate $A_0=\operatorname{diag}(1,0)$ and $|e_1\rangle\langle e_1|$ are PSD and perturbed later.
- `MONOTONE/source_report.md:235`: "convexity" should read "concavity".
- `MONOTONE/source_report.md:571`: "(3.12) holds" for an inequality; script also tests $q=1.01$.

**Novelty.** PRIOR for the substantive theorem: Ando–Hiai, Math. Ann. 350 (2011)
(exact quote covering operator monotone nondecreasing/nonincreasing and operator convex
ranges), Hiai–Sano, J. Math. Soc. Japan 64 (2012), Prop. 3.1 (order 2 equals operator,
hence order independence), Audenaert–Hiai LAA 439 (2013), Fehr QIT notes App. B
(Thm B.2, Cor B.14), Löwner 1934, Kraus 1936, Bendat–Sherman 1955. The explicit
$2\times2$ counterexample families are ADJACENT. The report itself claims no priority.

**Artifact grade:** HIGH.

## 3. LOEWNER — Fréchet derivative complete positivity (both reports)

**Verdict:** both `source_report_iv_m4.md` and `source_report_v_m6.md` VERIFIED WITH
CORRECTION. Main theorems (IV (1.1), (1.2), (1.4), Cor. 1.3, Thm 1.4; V (1.1), (1.2),
Props. 1.3, 1.4) and the sharp constants hold.

**Corrections / issues**
- **V (3.4)** (`LOEWNER/source_report_v_m6.md:288–294`): false displayed inequality. For $\lambda>0$, $(\lambda+\tfrac34c)(\lambda+c)<(\lambda+c)^2$, so the middle bound is larger than $f'(c)\|Y\|$. Counterexample: $f=\log t$, $X=cI$, $Y=I$, $t=-c/4$ gives $\Phi_t(I)=\frac4c\log\frac43\,I=1.150728\ldots$ at $c=1$, while $f'(1)=1$. Repair: $f'(3c/4)$ (or $\frac43 f'(c)$). Theorem 1.1 is unaffected: (1.3) is proved separately for $\Phi=\Phi_0$.
- **V Lemma 2.2(4)** (`:184`): claims $-f''(0+)=2I_3$ with $I_3=\int_0^1\lambda^{-3}d\nu$; the integral must run over $(0,\infty)$ (counterexample $\nu=\delta_2$: $-f''(0+)=1/4\ne0$). Correct formula already used in (1.10).
- **V (0.1)/Lemma 2.1** (`:21,174`): the Löwner measure must live on $[0,\infty)$; on $(0,\infty)$ it excludes the atom at $0$ needed for $f=-1/t$.
- **V `:235`**: domination at $t=0$ fails (repair with $|h_\lambda(0)|\le\lambda^{-2}$); **V `:340`**: the embedding of bounded $X$ into the fixed $H$ needs the compression argument (as in IV); **V `:21`**: cross-reference to Lemma 2.1 (not 2.3).
- **IV `:448`**: "Fact A with $s=\alpha/2$" gives only $D(B^{\alpha/4})=D(A^{\alpha/4})$; the form-domain equality $D(X_t^{\alpha/2})=D(X^{\alpha/2})$ needs $s=\alpha$.
- **IV (1.4)** (`:63–69`): scope should read $X\in\mathcal P_c(\mathcal H)$ with $\dim\mathcal H\ge2$ (negative spectra make $t^\alpha$ undefined; on 1-dimensional $H$, CP holds for every $\alpha\ge0$).
- Sharpness confirmed: for $f=-1/t$, $X=cI$, $Y=I$, $t=-c/4$ the remainder bound $(2/3)|t|^2\|Y\|^2(-f''(c))=1/(12c)$ is attained exactly, so the constant $2/3$ and radius $c/4$ cannot be improved.

**Novelty.** Classical Löwner/Schur-multiplier ingredients PRIOR (Löwner 1934;
Donoghue 1974; Bhatia; Daleckii–Krein; Franz–Hiai–Ricard arXiv:1105.3881 Thm 3.3 for the
positivity version of "CP derivative for all $X$ $\Rightarrow$ operator monotone").
CP of $D(C\mapsto C^p)$ for $0<p<1$ is PRIOR/ADJACENT (stated as a known lemma in
QICLean PR #572). SURVIVES (no prior found): the fixed-state classification for
$\alpha>1$ (CP iff $X$ scalar), the unbounded theorem (V Thm 1.1), the boundary-zero
theorem (V Thm 1.2) and the exact constants. Sano (LAA 456, 2014) could not be read —
possible prior there. "SURVIVES" is provisional.

**Artifact grades:** MODERATE–HIGH for the finite-dimensional statements actually
tested; LOW–MODERATE for the infinite-dimensional/unbounded claims, which the scripts
cannot test (all 29 + 46 checks are finite-dimensional or truncated; `source_verify_v_m6.py:229`
is a vacuous `check(True)`).

## 4. FUJITA — Theorem A is false; the rest partially stands

**Verdict: GAP OR FALSE.**

- **Fatal error.** `FUJITA/source_report.md:355–357`: from $G(0)\le K(T+1)^{-d/2}$ and $1-p<0$ the proof asserts $G(0)^{1-p}\le[K(T+1)^{-d/2}]^{1-p}$. The correct inequality is $\ge$. Step 3 therefore gives two lower bounds on $G(0)^{1-p}$ and no bound on $T$; (3.2) does not imply (0.3). `source_verify.py:277–280` prints the same false implication as a label while checking only the exponent identity, so 38/38 PASS does not test it.
- **Counterexample to (0.3)/(0.5)** (found by the adversarial member, verified independently): $d=1$, $s=1/2$, $\lambda=1$, $p=3/2$ ($\theta=1/4$), $u_0=\frac1{2000}\mathbf 1_{[-1000,1000]}$, so $\|u_0\|_1=1$, $\|u_0\|_\infty=1/2000$, $K=C_{1,1/2}=1.20677959$, $K^{1-p}=0.9103031$. At $T=50$ the claimed (0.3) reads $9.355079>0.910303$ (violated by a factor $10.28$); the claimed $T_*=2.8009027$ would forbid a solution on $[0,50)$. But a mild solution exists on $[0,t_w)$ with $t_w=\varepsilon^{1-p}/(p-1)=89.4427$: the constant majorant $w'=w^p$, $w(0)=1/2000$ dominates the monotone iteration because $p_{\lambda,t}$ is a probability density and the semigroup is positivity preserving and $L^\infty$-contractive.
- **Local corrections** (from the package proofcheck, all confirmed): $T=\infty$ notation (`:64,290–308`) — prove for finite $S$ then let $S\to\infty$; the "i.e." semigroup display (`:495–497`) is off by $\lambda^{2d}$ at coincidence; `:424` drops a factor $2M$ (the next display (4.3b) has it); `:342` calls $G^{1-p}$ nondecreasing although $1-p<0$; `:603–605` claims an ODE integration the script does not perform; "Equivalently" at `:71–73` is one-directional; the $\theta=1$ endpoint uses only Steps 0–3.
- **Still valid:** Lemma 1 (sharp $c_s=2^s-1$), Lemma 2 (kernel bounds), Theorem B (explicit small-data constants and ball), Corollary C(ii) (scaling for global existence). §5.2 and §5.3 inherit the false (0.3). Corollary C(i) inherits it.
- The earlier acceptance of the FUJITA proofcheck as "VERIFIED WITH CORRECTION" is **superseded**: both the adversarial member (finding f2) and the artifact audit caught the reversal. The qualitative statement "$T<\infty$ for $1<p<1+2/d$" is not established by this package.

**Novelty (as far as the search went).** Operator $L_{\lambda,s}$ PRIOR up to parameter
renaming (relativistic $\alpha$-stable generator; Chen–Kim–Song, Ann. Probab. 40 (2012)).
Qualitative exponent $1+2/d$ ADJACENT (Alfaro, Ann. IHP 34 (2017), Thms 2.3–2.4;
Alfaro–Kavian 2020; Meglioli–Punzo arXiv:2610.01588 Cor. 3.5(ii)). Theorem B's explicit
constants/ball SURVIVES. The $\lambda$-independence and discontinuity at $\lambda=0$
SURVIVES (the limit exponent $1+2s/d$ is PRIOR: Sugitani 1975; Birkner–López-Mimbela–Wakolbinger 2005).
The quantitative Theorem A claim gets no novelty credit (it is false). Lemma 1 SURVIVES.

**Artifact grade:** LOW for Theorem A's quantitative statements; MODERATE–HIGH for
Lemma 1, Lemma 2, the constants table and arithmetic.

## 5. S2RES — spectral fractional Green resistance on $S^2$

**Verdict:** VERIFIED WITH CORRECTION. Headline: $R_s$ is a metric iff $1<s\le3/2$,
including $s=3/2$.

**Corrections / issues**
- `S2RES/source_report.md:29`: $\nu=s-\tfrac32\in(-\tfrac12,0]$ for $s\in(1,3/2]$, not $(-\tfrac12,\tfrac12]$.
- Eq. (2.26) (`:339–344`): $\frac{d}{d\theta}[2(\cosh t-\cos\theta)^{-1/2}]=-\sin\theta(\cosh t-\cos\theta)^{-3/2}$; the integrated formula (0.5)/(2.27) is nevertheless right (antiderivative $-2(\cosh t-\cos\theta)^{-1/2}$).
- Lemma B (`:81–91, 487–498, 689`): stated for continuous nonincreasing $\phi$ but differentiated; repaired by adding local absolute continuity or using the Stieltjes measure $-d\phi$. The application is unchanged ($\phi_s$ smooth, moments finite).
- `:535`: "$u=\cosh t-1$, then $a=1+u$" should be $\cosh t=1+u$.
- §8: says SymPy checked (2.13) (it checks (0.10), (4.6), and the derivative identity) and quotes $<10^{-25}$ against $10^{-24}$ asserts (actual errors $\sim10^{-32}$).

**Novelty.** The kernel $K_{-s}$ and the Bessel–Abel representations (0.4)–(0.6) are
PRIOR: Minakshisundaram (1949), restated in De Nápoli–Stinga, Contemp. Math. 723 (2019),
Thm 5.1 eq. (5.3); the $n=3$ specialisation (Poisson kernel
$P_{e^{-t}}(x)=e^{t/2}\sinh t/(4\pi\sqrt2(\cosh t-x)^{3/2})$, one integration by parts
with $A'=\tfrac12 w_s$) reproduces (0.5) exactly. SURVIVES (no prior found): Lemma 3.1
ratio bounds, Lemma A ($\sigma_s$ strictly decreasing), Lemma B, strict concavity
$R_s''<0$, and the global metric range incl. endpoint. Failure for $s>3/2$ and
divergence for $s\le1$ are PRIOR (archived Part VII).

**Artifact grade:** HIGH–MODERATE.

---

## 6. Artifact and provenance audit

- All nine shipped scripts (`RENYI` ×4, `MONOTONE`, `LOEWNER` ×2, `FUJITA`, `S2RES`)
  rerun **byte-identically** to their saved outputs; all deterministic (seeded where
  random), no file writes, fail-fast. No sign of fabricated or hard-coded outputs
  (two hard-coded 50/80-digit roots in RENYI 3d/4d were independently recomputed to
  $\ge35$ digits).
- Substantive artifact problem: FUJITA `source_verify.py:277–280` (false implication
  label, check passes on the exponent identity only). Also FUJITA: "grid of 8 cases"
  prints 7 rows (the $\theta=1$ case is skipped); `source_report.md:603–605` claims an
  ODE integration not in the script.
- LOEWNER: `source_verify_v_m6.py:229` is a vacuous `check(True)` counted in the 46;
  `source_verify_iv_m4.py:50` uses `[1.05,1.1,1.5,2.0,3.0]` vs the report's
  $\{1.1,1.5,2,3\}$.
- Coverage: all LOEWNER checks are finite-dimensional/truncated; the infinite-dimensional
  and unbounded theorems are not testable by the scripts. RENYI 5d's "$n\ge5$" claim is
  not exercised at $n>5$ by the script (padding verified numerically).
- Provenance: classical references checked in zbMATH (Löwner, Donoghue, Bhatia, Rényi
  exact; Szegő query failed with HTTP 502). Companion archive inputs cited in the
  `sources*.md` files are not present in this project and could not be verified.
- No package was found fabricated, non-deterministic or non-reproducible.

## 7. Cross-package consistency

- Shared threshold $0<\alpha\le1$: MONOTONE $t^p$ operator monotone; LOEWNER $D_\alpha(X)$
  CP for every $X$; RENYI $S_\alpha$ concave — all coincide; orientation remarks agree
  ($D_p(X)[I]=pX^{p-1}<0$ for $p<0$ is consistent with "monotone nonincreasing").
- RENYI thresholds ordered $\alpha_2=2>\alpha_3>\alpha_4>\alpha_5$, with the $n\ge5$
  bound $\alpha_5$ consistent with computed $\tau_6,\dots,\tau_9$.
- LOEWNER IV Thm 1.4 and V Thm 1.1 give the same derivative operator for
  $f=t^\alpha$, $0<\alpha<1$; measure convention differs (IV on $[0,\infty)$ correct,
  V on $(0,\infty)$ needs the fix above).

## 8. Residual uncertainty

1. **FUJITA:** the qualitative blow-up threshold $1+2/d$ is plausible and adjacent to
   published results, but this package does not prove it; Theorem A's proof is invalid
   and its quantitative bounds are false. Theorem B stands as verified.
2. **LOEWNER:** the unbounded/infinite-dimensional theorems rest on classical inputs
   (Kato form perturbation, Löwner); numerical checks cannot test them. Sano (2014) is
   unread and may contain prior statements.
3. **Novelty:** "SURVIVES" means only that no prior source was found in the documented
   searches (OpenAlex and Semantic Scholar returned HTTP 429; no non-English or
   unindexed work was searched; full-text search is limited to titles/abstracts plus
   downloaded PDFs). It is not a proof of novelty.
4. **Archived inputs:** companion-project archive files cited by the reports are not
   present here; attributions to archived results could not be checked line by line.
5. **Numerics:** all numerical checks are corroborative, not proofs.

## 9. Member reports (accepted)

| Member | Direction | Report |
|---|---|---|
| m1 | RENYI proofcheck (+ focused RENYI novelty) | `.ultramath/smy5blei1/m1/report.md` |
| m2 | MONOTONE proofcheck + novelty | `.ultramath/smy5blei1/m2/report.md` |
| m3 | artifact & provenance audit | `.ultramath/smy5blei1/m3/report.md` |
| m4 | FUJITA proofcheck (accepted in error; see §4) | `.ultramath/smy5blei1/m4/report.md` |
| m5 | S2RES proofcheck | `.ultramath/smy5blei1/m5/report.md` |
| m6 | LOEWNER proofcheck (both reports) + targeted novelty | `.ultramath/smy5blei1/m6/report.md` |
| m7 | FUJITA + S2RES novelty / cross-check | `.ultramath/smy5blei1/m7/report.md` |
| m8 | adversarial verification — direction ended without a formal submission; report on disk | `.ultramath/smy5blei1/m8/report.md` |
