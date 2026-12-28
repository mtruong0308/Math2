# Funnel 2 verdict — four candidate theorem packages + KREIN1/RELMECH8 overlap audit

**Swarm:** `smy5dy34b` — 12 members (6 deepseek/deepseek-v4.1-flash, 3 moonshotai/kimi-k3.1-pro, 3 mistralai/mistral-5-flash), reasoning max, 200 model calls/member, 360 min.
**Date:** 27 December 2026.
**Sources:** read-only copies in `results/funnel2/<PKG>/` (see `README.md`); companion originals not touched.
**Outcome:** all 12 directions accepted. One package has a **false stated corollary** (RELMECH2 Corollary 3.2 / bound (3.14)); two packages need local mathematical corrections (KK1, KREIN3 prose); KREIN8's main theorems stand but its verifier is weak and one ancillary claim is false; the two overlap packages share a classical core and are complementary, with local false clauses in KREIN1 and prose errors in RELMECH8.

## Verdict table

| Package | Proofcheck | Novelty (search-relative) | Outcome |
|---|---|---|---|
| **KK1** | VERIFIED WITH CORRECTION | explicit family SURVIVES; framework/quotes PRIOR | Negative-energy contracting KK bubble counterexample stands after squaring the bolt condition (typo in eq. (11)). |
| **KREIN3** | VERIFIED WITH CORRECTION (prose/verifier only) | determinant PRIOR (Heine–Selberg); inertia law strong ADJACENT (Costin–David); packaging/integer table SURVIVES | All inertia, determinant, integer-endpoint and threshold theorems are correct. |
| **KREIN8** | Theorems 1–3 VERIFIED WITH CORRECTION; verifier GAP-like | uniform $O(d)$ bounds SURVIVE; tools classical | Theorems stand (one missing proof line); smooth-symbol ancillary claim false; verifier can pass a false $0.98d$ bound. |
| **RELMECH2** | **GAP OR FALSE** (Cor. 3.2/(3.14)); core Theorem 3.1, Thm 4.1, Cor. 4.2–4.3 verified with correction | exact $\min\operatorname{Re}\widehat G$ SURVIVES; threshold archived; passivity classical | The cycle work $W(\omega)$ is **not** minimised at $\omega_*$; the sharp uniform bound (3.14) is false. |
| **KREIN1 vs RELMECH8** | shared upper-lip KL core VERIFIED; KREIN1 localized GAP OR FALSE ($\varepsilon c>0$ lower-lip clause); RELMECH8 KL core VWC, prescription support gap | shared density also PRIOR (Calcagni–Rachwał 2023 eqs. (78),(84)) | Duplicate classical core, complementary extensions, neither globally stronger. |

---

## 1. KK1 — explicit negative-energy contracting Kaluza–Klein bubble datum

**Proofcheck: VERIFIED WITH CORRECTION.**

- **Correction (typo).** The smooth-bolt condition is printed as $\alpha'(\rho_0)R^2\beta(\rho_0)/4=1$ at `KK1/report.md:67` (eq. (11)) and again at `:78–80`; the correct condition is
  $$\frac{\alpha'(\rho_0)^2R^2\beta(\rho_0)}{4}=1.$$
  Line `:165–167` compounds it: $7R^2(4/(49R^2))/4=1/7\ne1$; the correct check is $7^2R^2(4/(49R^2))/4=1$. Eq. (16) at `:121` already uses $\beta_0=4/(\alpha'(1)^2R^2)=4/(49R^2)$, so the explicit family is smooth and the theorem is unchanged. Horowitz–Lu v2 Eq. (11) itself carries $(\alpha')^2$ and Eq. (6) $bR^2/(4a)=1$ with $a=1/(\alpha'\beta),b=\alpha'$.
- **Verified content.** Hamiltonian identity (9), bolt Ricci $R_{\theta\theta}(\rho_0)=1-\rho_0\alpha'\beta$, the explicit family $\alpha=1-\rho^{-7}$, $h_1=1-15\rho^{-7}$, $h_2=\rho+\frac34\rho^{-6}>0$, $e^J$, $Q$, $\beta=Q/e^J$, positivity bound (25), ADM energy $E=147/416-7/(32R^2)$ (also from Horowitz–Lu Eq. (13a): $I_1=\log(64/343)$, $I_2=61/208$), thresholds $E<0\iff R^2<13/21$, $\ddot A<0\iff R^2>4/7$, endpoints at $R^2=3/5,13/21$; independent symbolic Ricci ($R^{(4)}=0$, $R_{\theta\theta}(1)=1/21$ at $R^2=3/5$), ODE integration to $10^{-10}$, Gauss–Codazzi acceleration sign.
- **Artifact notes.** `KK1/verify.py:169` is a literal `check(..., True)`; `:104–114` checks the bolt only at $\rho=1$; $R_{\theta\theta},\ddot A$ are checked against their defining expressions; `KK1/sources.md:44–45` claims a time-dependent check not present in the script; `:64–65` cites mpmath absent from the script. All three independent proofchecks (m2, m3, m6) and the mutation audit agree.
- **Novelty.** The explicit family, constants and interval $4/7<R^2<13/21$ SURVIVE the documented searches; the framework, the verbatim Horowitz–Lu open-question sentence (arXiv:2507.22120v2 Sec. V.2), $E=m+\mu$, Eq. (33) and the Corley–Jacobson Brill–Horowitz statement are PRIOR. No later counterexample found (one unrelated INSPIRE citation).

## 2. KREIN3 — inertia of the fractional-derivative boundary Hankel form

**Proofcheck: VERIFIED WITH CORRECTION.** Theorems 1–3 and Proposition 4 (inertia formula (1.3), determinant (1.5), Beta proof (1.6)–(1.7), integer endpoints (1.9)–(1.12), sharp threshold $\alpha\le0$) are correct; corrections are local prose/definition and verifier items:

- define $L_\alpha$ for all real $\alpha$ by its moment formula and attribute positive semidefiniteness to $B_\alpha(p,q)=L_\alpha(pq)$, not to the functional $L_\alpha$ (`:167–172, 178–205, 718–723`);
- `:229–231` calls the form "nonsingular" while citing the singular integer formulas; the singularity order is $1+\alpha$ at the threshold, distribution order $\lfloor\alpha\rfloor+1$ for non-integer $\alpha>0$;
- `:742–744` attributes the $2<\alpha<3$ formula to the endpoint $\alpha=2$ (where (1.12) gives $(1,0,1)$ at $n=2$);
- `verify.py:157` prints the wrong label ($\beta_j=a_{j-1}a_j$ instead of $a_{2j-1}a_{2j}$); §9 overstates that (3.3) is checked (only (3.1) is); coverage limits (`mp.beta` vs Gamma, RL only $0<\alpha<1$, fixed $10^{-40}$ threshold).

Independent checks: 434/434 non-integer inertias and determinants, 143/143 integer endpoints, 88/88 jet identities, 64/64 negative orders, direct Hadamard subtraction 28/28, Theorem-2 quadrature 12/12; shipped output byte-identical.

**Novelty.** The determinant formula (1.5) is PRIOR: classical Heine–Selberg Beta-moment determinant, analytically continued (Luque–Thibon arXiv:math-ph/0211044 Eqs. (10),(12); verified symbolically for $n\le6$). The non-integer inertia law is strong ADJACENT: Costin–David arXiv:1606.02642v3 Theorem 2 Eqs. (9)–(11) give finite-part Jacobi norms $a_r=(r!)^2/(2r-\alpha)$ after $(\alpha_{\rm CD},\beta_{\rm CD})=(0,-1-\alpha)$, same single sign change and Gamma parity swap — labeled ADJACENT, not PRIOR, because the displayed theorem excludes parameter $0$. SURVIVE: the exact fractional-boundary packaging, identity (1.6), and the integer-endpoint table. `sources.md:182–184` should move (1.5) out of "new material".

## 3. KREIN8 — uniform $O(d)$ finite-size Toeplitz/Weyl bounds

**Proofcheck: Theorems 1–3 (and lemmas) VERIFIED WITH CORRECTION; verifier weak.**

- **Proof completion.** The $x<d$ branch of Theorem 1 (`KREIN8/report.md:303–315`) only derives the coarse $<2d$ bound; add $n\mu=M\mu-d\mu\le x+r_--d\mu<d+r_--d\mu=r_-+d(1-\mu)$ to obtain (1.7). Theorem unchanged.
- **False ancillary claim** (`:392–394, 400–402, 427–430`; `sources.md:77–80`): continuous-$F$ Toeplitz distribution does not give exact sign-count limits for every smooth symbol when $\mu_0(g)>0$. Counterexample: a nonnegative smooth bump supported in a proper arc has $T_n(g)\succ0$ ($n_+/n=1$) while $\mu_+<1$.
- **Verifier.** `verify.py:94–100` passes Laurent coefficients to `mp.polyroots` in ascending rather than descending order: $\mu_-=0.262599$ instead of $0.349144$ for the shipped generic $d=4$ symbol. The suite never tests (1.7), uses a fixed $10^{-8}$ inertia threshold, checks congruence rather than generalized eigenvalues, skips 8 near-zero archived cases, and is bare-`assert` based: under `python3 -O` it skips every check and still prints `ALL CHECKS PASSED`. Mutation testing: the suite accepts the false bound $|n_--n\mu_-|\le0.98d$ (counterexample $d=1$, $w=\cos\theta+0.999$, $n=69$: error $0.982314$) and a nullity bound $4d\to d$.
- **Sharpness.** Theorem 3's witness gives constant $\ge1/2$; the family $w=\cos\theta+b$, $b\uparrow1$, shows any universal constant in (1.5) is actually $\ge1$.

**Novelty.** The exact uniform bounds (1.5)–(1.7) and the Fourier–Galerkin ghost count SURVIVE search-relatively; qualitative Toeplitz theory, circulant embedding, interlacing, arc counting are classical; the smooth-weight exact-limit claim is false and gets no credit.

## 4. RELMECH2 — fractional Maxwell kernel active band and passivity

**Proofcheck: GAP OR FALSE** (the stated extremal cycle-work claim); the core is verified with correction.

- **False claim.** `RELMECH2/report.md:38, 303–322` (Corollary 3.2, eqs. (3.13)–(3.14)), repeated at `:385, 410, 419` and `sources.md:32`: the cycle work $W(\omega)=\frac{\pi}{\omega}|\theta_0|^2\operatorname{Re}\widehat G_\alpha(i\omega)=\pi\eta|\theta_0|^2 f(x)/x^{1/\alpha}$ is **not** minimised at $\omega_*$. Counterexample ($\alpha=3/2$, $\eta=\tau=|\theta_0|=1$): $W(\omega_*)=-0.3615434$, $W(2^{2/3})=-0.3774967<W(\omega_*)$, true minimiser $\omega\approx1.6395604$ with $W=-0.3807100$ ($W'(\omega_*)>0$). Stationarity is $\alpha x f'(x)=f(x)$; with $x=(\omega\tau)^\alpha$ the stationary points solve $(\alpha+1)a x^3-(2\alpha+1+2a^2)x^2+(\alpha+3)a x-1=0$ ($a=\sin\beta$). The unique minimiser lies in $(\csc\beta,\cot(\beta/2))$ (checked numerically for $\alpha\in(1,2)$; uniqueness not proved analytically).
- **Still valid.** Theorem 3.1 (exact active band $\omega>\omega_c=\tau^{-1}(\csc\beta)^{1/\alpha}$, exact minimum of $\operatorname{Re}\widehat G_\alpha$ at $\omega_*=\tau^{-1}(\cot(\beta/2))^{1/\alpha}$ with value $-\eta(\sec\beta-1)/2$, derivative factorization, endpoint limits), Lemma 2.1 (cycle-work necessity; line 166 sign typo: replace $-\Psi(t)$ by $\inf\Psi-\Psi(t)$), Theorem 4.1 (no free-energy/dissipation pair on the active band), Corollaries 4.2–4.3 (with $\omega_*$ replaced by $\omega_W$ for the largest-$|W|$ sentence).
- **Verifier gap.** `verify.py` tests only the minimum of $\operatorname{Re}\widehat G$ and $W$ at a single frequency; never Corollary 3.2; lines 180–185 are definitional self-comparisons; the grid loop can be skipped (`alpha_grid=[]` still passes).

**Novelty.** The exact minimum of $\operatorname{Re}\widehat G_\alpha$ SURVIVES; the threshold is archived/PRIOR and cycle-work passivity is classical/ADJACENT; Corollary 3.2 gets no novelty credit (false).

## 5. Overlap audit — KREIN1 vs RELMECH8

**Shared upper-lip KL core: VERIFIED (with corrections to both reports).** With $h_\alpha(z)=(m^2-z)^{-\alpha}$ (principal), $G_\alpha=h_\alpha^+$, $G_\alpha^{\rm conj}=h_\alpha^-$; on $s=m^2+u$: $h_\alpha^\pm=u^{-\alpha}e^{\pm i\pi\alpha}$,
$$\rho_\alpha(s)=\frac{\sin(\pi\alpha)}{\pi}(s-m^2)^{-\alpha};$$
positive continuum for $0<\alpha<1$; positive atom $\delta_{m^2}$ at $\alpha=1$; for $1<\alpha<2$, KREIN1 proves **no signed Radon measure** (threshold scaling), RELMECH8 proves **no positive measure even with polynomial $P$** for every $\alpha>1$ (large-negative-$z$ asymptotics). Both proofs are correct in their measure classes.

**KREIN1 — GAP OR FALSE as written (localized).**
- `OVERLAP_KREIN1/report.md:182–185`: the clause "for $0<\alpha<1$ exactly $\varepsilon c>0$ gives a positive Radon KL measure" is false under its fixed kernel (1.3). Counterexample $\alpha=1/2$, $c=-1$, $\varepsilon=-1$: $\varepsilon c>0$ and candidate density positive, but $G=-(m^2-p^2)^{-1/2}<0$ below threshold, impossible for a nonzero positive measure. Correct: fixed kernel requires $c>0$ and the upper lip; lower lip needs the conjugate kernel and $-\operatorname{Im}G/\pi$.
- `:64–71`: "the factor $-1$ does not affect the sign of the KL measure" is false if only $G$ is negated with (1.3) fixed.
- Other local items: Theorem 2 opening $\alpha\ne1$ vs its $\alpha=1$ bullet (`:148–149, 184–185`); Corollary 1 proof misses a zero-coefficient term (`:231–238`); $\sum c_j=0$ called UV cancellation for unequal orders (`:231–234, 677–680`); piecewise-lip hypothesis missing and "even $G(-p)=G(p)$" not equivalent to dependence on $p^2$ (`:162–165, 691–696`); conjugate no-go lip wording (`:135–138, 417–423`); `:350–351` $\int_0^1u^{1-\alpha}du\to1$ not $0$ (the vanishing factor is $\sin\pi\alpha/\pi$); $\delta'$ endpoint no-go needs the inversion sentence (`:439–443`).

**RELMECH8 — KL core VERIFIED WITH CORRECTION; prescription support gap.**
- `:41–49`: the displayed density vanishes at $\alpha=1$; the measure is the separate atom $\delta_{m^2}$.
- `:145, 195`: "a constant phase has no effect on the jump sign or on positivity" is false literally (at $\alpha=1/2$, $h^+=iu^{-1/2}$; multiplying by $i$ gives zero imaginary part). The displayed identity (2.4) is correct; it is a change of notation, not an invariance.
- `:281–286`: quantifier "for all $z\in\mathbb C\setminus[m^2,\infty)$ real $z<m^2$" garbled (proof uses real $z=-R$).
- `:350–393`: $G_R,G_A$ are defined as momentum multipliers; the position-space support/noncausality argument needs the future-tube/edge-of-the-wedge uniqueness step — **unsupported as written** (multiplier identities (4.3)–(4.5) verified).
- `:492`: finite-part sign reason reversed wording; `:572` cites nonexistent (5.9); `:579` falsely says the script writes `verify_output.txt`; `verify.py:282–283` (`ok3`) is a tautology.

**Relationship.** Neither package is globally stronger: KREIN1 adds signed-measure exclusion on $1<\alpha<2$, real-branch counting, finite distinct-mass Pauli–Villars theorem, $\delta'$ endpoint; RELMECH8 adds all-$\alpha>1$ positive no-go with polynomial terms, four prescriptions, causal subordination, explicit finite part, and $d\ge1$. The shared density/Stieltjes calculation is a duplicated classical core and is also externally PRIOR: Calcagni–Rachwał arXiv:2210.04914v2 Eqs. (78), (84) give $\tilde G(z)=(m^2-z)^{-\gamma}$ and $\rho_F(s)=|s-m^2|^{-\gamma}\sin(\pi\gamma)/\pi$, positive for $2n<\gamma<2n+1$ (neither overlap report cited this).

## 6. Artifact, mutation and provenance audit

- All six shipped `verify.py` scripts rerun from copies: exit 0, outputs byte-identical to shipped `verify_output.txt` (SHA-256 recorded by several members). Only KK1's script writes its own output file; the other five print to stdout (so `OVERLAP_RELMECH8/report.md:579` is wrong).
- **Mutation testing** (77 curated mutants on the six verifiers: 49 killed, 28 survived): constants/signs are generally well tested, but every suite silently accepts deleted test cases, and several false strengthenings pass — most strikingly KREIN8 with the bound weakened to $0.98d$ (counterexample above) or nullity $4d\to d$, and a wrong $A_s$ diagonal.
- Verifier defects found: KREIN8 `polyroots` order bug and `python3 -O` bypass; KK1 `verify.py:169` literal `True`; RELMECH2 definitional self-comparisons and untested $W$-minimum; OVERLAP_KREIN1 `alpha_vals=[]` vacuity and trivial arithmetic checks; OVERLAP_RELMECH8 `ok3` tautology and $10^{-3}$-level tolerances.
- Provenance: archived companion inputs cited in the `sources.md` files are absent here and could not be verified; classical inputs are or were checked externally where feasible (MathWorld/DLMF, arXiv sources: Horowitz–Lu 2507.22120v2, Corley–Jacobson gr-qc/9403017, Costin–David 1606.02642v3, Luque–Thibon math-ph/0211044, Calcagni–Rachwał 2210.04914v2).

## 7. Cross-package synthesis

The sign dictionary of the four packages: $\operatorname{sgn}(1/\Gamma(1-\alpha))=\operatorname{sgn}\sin\pi\alpha=(-1)^{\lfloor\alpha\rfloor}$; with $\beta=\pi(\alpha-1)/2$, $a=\sin\beta=-\cos(\pi\alpha/2)$ has $\operatorname{sgn}a=-\operatorname{sgn}\sin\pi\alpha$. Hence for $\alpha\in(0,1)\cup(1,2)$ the following are equivalent: $\alpha<1$ (resp. $>1$); KL density $\rho_\alpha>0$ (resp. $<0$); fractional-Maxwell cut density $w_\alpha$ of that sign; work passivity on all frequencies (resp. nonempty active band $\omega>\omega_c$); KREIN3 inertia $(1,n-1,0)$ (resp. $(n-1,1,0)$). At $\alpha\to1^-$ both densities concentrate ($\rho_\alpha ds\rightharpoonup\delta_{m^2}$, $w_\alpha dr\rightharpoonup(\eta/\tau)\delta_{1/\tau}$); the active-band work form has infinite negative index (contrasting with KREIN3's bounded index $1$ on $1<\alpha<2$). KREIN8 has no $\alpha$-threshold: its inertia error is $O(d)$ uniform in $s,m$.

## 8. Lean 4 formalisation

- `m6/kl_formalization.lean` (compiles here under Lean 4.33.1, exit 0, no `sorry`/axiom): $\sin\pi a$ sign lemmas, `klDensity_pos/neg/sign_iff` on $0<a<2$, Gamma reflection specialisation, KREIN3 $\beta_j$ contraction identity, one-arc floor-count core of KREIN8 Lemma 2, sharpness constant $C\ge1/2$.
- `m2/lean/KK1.lean` and `m2/lean/RELMECH2.lean` (both compile, exit 0, no `sorry`/axiom): KK1 rational core ($E<0\iff s<13/21$, $R_{\theta\theta}>0\iff s>4/7$, endpoints, counterexample interval, correct-vs-literal bolt constants, positivity remainder); RELMECH2 core ($f<0\iff x>1/a$, sharp minimum of $f$, derivative identities, $h'(u_*)>0$ machine-checking the refutation of Cor. 3.2 at $\alpha=3/2$, discrete passivity lemma).

## 9. Residual uncertainty

1. RELMECH2's corrected minimiser $\omega_W$ is the unique root of an explicit cubic in $(\csc\beta,\cot(\beta/2))$: numerically checked for $\alpha\in(1,2)$, uniqueness not proved analytically. The corrected statement can be given without uniqueness.
2. "SURVIVES" is search-relative only (OpenAlex/Semantic Scholar 429 limits; no MathSciNet/Google Scholar full text; indexes incomplete); it is not a priority claim.
3. Archived companion files (`results/fractional_*.tex`, `kk_findings/...`, `relativistic_mechanics_findings*.tex`) are absent; quoted archive statements were checked only internally or against external primary sources where fetched.
4. Numerical checks are corroborative; the verdicts rest on the line-by-line proof audits and (where available) Lean kernels.
5. KREIN3's general-$\alpha$ proof rests on quoted classical Gauss-continued-fraction/Stieltjes–Heilermann results; KREIN8's proof is analytic with independent finite/random tests; KK1 verifies the initial datum and initial acceleration, not the subsequent 5D evolution.

## 10. Member reports (all 12 accepted)

| Member | Direction | Report |
|---|---|---|
| m1 | d10 mutation-testing + artifact audit | `.ultramath/smy5dy34b/m1/report.md` |
| m2 | d12 KK1/RELMECH2 proofcheck + Lean | `.ultramath/smy5dy34b/m2/report.md`, `m2/lean/{KK1,RELMECH2}.lean` |
| m3 | d1 full funnel-2 audit | `.ultramath/smy5dy34b/m3/report.md` |
| m4 | d8 external novelty (W5/W6) | `.ultramath/smy5dy34b/m4/report.md` |
| m5 | d9 cross-package synthesis | `.ultramath/smy5dy34b/m5/report.md` |
| m6 | d11 Lean KL formalisation + full audit | `.ultramath/smy5dy34b/m6/report.md`, `m6/kl_formalization.lean` |
| m7 | d4 second overlap audit | `.ultramath/smy5dy34b/m7/report.md` |
| m8 | d6 KREIN8 proofcheck | `.ultramath/smy5dy34b/m8/report.md` |
| m9 | d5 KREIN3 proofcheck | `.ultramath/smy5dy34b/m9/report.md` |
| m10 | d7 novelty KK1 + KREIN3 | `.ultramath/smy5dy34b/m10/report.md` |
| m11 | d2 overlap audit (first) | `.ultramath/smy5dy34b/m11/report.md` |
| m12 | d3 artifact/external audit | `.ultramath/smy5dy34b/m12/report.md` |
