# Fact-check report for the three fractional-calculus volumes and companions

Audit date: 25 December 2026. Scope:

- `fractional_quantum_mechanics_findings.pdf` and `fractional_quantum_mechanics_findings_humanized.pdf`
- `fractional_general_relativity_findings.pdf` and `fractional_general_relativity_findings_humanized.pdf`
- `fractional_pde_findings.pdf` and `fractional_pde_findings_humanized.pdf`

Method: every PDF was checked against its generated LaTeX, the 22 accepted member reports, the saved verification outputs, and a fresh rerun of all 22 verification scripts. I also checked every theorem-like entry for a proof or an immediate derivation from a preceding result.

## 1. Mechanical verification status

- Page counts are as stated: long volumes 84, 114, 108 pages; all three human guides exactly 20 pages.
- Long volumes and human guides compile with zero LaTeX errors and zero overfull boxes.
- All 22 verification scripts were rerun. Every mathematical output matched the saved output after ignoring elapsed-time lines, and one script's own final write-confirmation line. No numerical check was found stale.
- All numbered theorem/proposition/lemma/corollary statements in the 22 reports have a proof or are immediate consequences of an immediately preceding proved result, except for the explicitly external classical inputs listed in §3 below.
- The theorem catalogues and provenance appendices match the report theorem numbering.

## 2. Claims that are overstated or missing a hypothesis in the PDFs

These are claims in the volumes or human guides that need qualification; the underlying report usually has the correct hypothesis.

1. **QM human guide, Part I (also scorecard): global monotonicity of the eigenmode modulus.**
   The guide says the eigenmode ratio "decreases and tends to 0 for \(0<\alpha<1\)" and calls this a "global classification". The report proves the small-time decrease from \(\kappa(\alpha)<0\), the large-time decay from \(E_\alpha(-iy)\sim -i/[y\Gamma(1-\alpha)]\), and finite numerical samples. Its Open Points explicitly state that global monotonicity of \(|E_\alpha(-iy)|\) for all \(y>0\) was not proved. The guide should say "decreases for small \(t\) and tends to \(0\) as \(t\to\infty\)." The list of open points in the companion volume correctly records this.

2. **QM long volume key box and QM human guide, Part I/scorecard/quick answers: Caputo no-go without the bounded-generator hypothesis.**
   The summary says without qualification that "no nontrivial Caputo propagator with \(\alpha\ne1\) is norm-preserving or additive-semigroup." Report Theorem 2.4 assumes \(A\) bounded (finite-dimensional or bounded-generator sector). The unbounded self-adjoint case is left open in the report. The theorem statement in the body is correctly qualified; the summary/card should also be qualified.

3. **QM human guide, Part II card and quick answers: "point interactions exist only when \(\alpha>d\)."**
   Report Theorem 12 proves point evaluation is bounded on \(H^{\alpha/2}\) iff \(\alpha>d\), so the quadratic-form delta interaction and explicit bound state exist only in that case. For \(\alpha\le d\), the report says a point interaction requires a renormalized or self-adjoint-extension prescription; it does not prove that no point interaction can exist. The guide should say "the form-defined delta well exists only when \(\alpha>d\)."

4. **GR long volume key box and GR human guide, Part I/card/quick answers: conformal \(P_\alpha\) negative modes without excluding Gamma poles.**
   The summary says \(P_\alpha\) "has negative modes for \(\alpha>n/2\)." Report Theorem 4.1 assumes \(\alpha\) is away from the poles \(\alpha\in\{n/2+\ell+k\}\). At those poles the gamma-ratio operator is not a finite self-adjoint operator on smooth spherical harmonics. The summary should add "for admissible \(\alpha\) away from the gamma poles." The proof sketch in the human guide also says "a sufficiently large integer \(\ell\)" whereas the report uses \(\ell=\lfloor\alpha-n/2\rfloor\) away from integer cases.

5. **GR human guide, Part V text, threshold table and FAQ: Davies point called a "temperature maximum of order \(m\)."**
   Report Theorem 3.2 only assumes \(T_H'(r_D)=\cdots=T_H^{(m-1)}(r_D)=0\) and \(T_H^{(m)}(r_D)\ne0\). It is not necessarily a maximum for odd \(m\). In particular the Reissner--Nordström--AdS threshold \(Q=L/6\) has \(m=3\) with \(T_H'''>0\), a stationary inflection, not a maximum. Replace "maximum" by "critical point" or "Davies point."

6. **GR human guide, Part VII card: "energy-injecting above \(2\)."**
   Report Theorem 3.1 establishes positive work for \(2<\alpha<4\) in its convergence strip. The card omits the upper bound \(4\), although the main text and the long volume key box correctly state \(2<\alpha<4\).

7. **GR human guide, Part VI ADM-mass display: the \(+\infty\) branch is a formal extension.**
   The piecewise display lists \(+\infty\) for \(1<s<3/2\). Report Theorem 5.1 explicitly labels this a formal extension of the radial power; it is not an additional constructed finite solution or a finite ADM mass. The guide should mark that row "formal extension."

8. **GR long volume (report text) and GR human guide, Part III: cusp no-caustic claim for all \(\gamma>0\).**
   Proposition 6 of the lensing report is set up for \(0<\gamma<2\) and \(0<s<2\), where the cusp source is locally integrable and its gamma factors are defined. The summary sentence "for \(0<s\le1\), no radial caustic occurs for any positive cusp slope \(\gamma\)" extends beyond the proved range \(\gamma<2\); for \(\gamma\ge2\) the source \(r^{-\gamma}\) is not locally integrable and the calculation is not established. The same overstatement is in the human guide ("for any \(\gamma>0\)").

9. **GR long volume key box and GR human guide, Part VII card/scorecard: tensor tilts without the matched-impulse qualification.**
   Report Proposition 4.3 obtains the opposite-sign logarithmic tilt in a matched superhorizon impulse approximation, not from an exact all-\(k\) solution. The long volume body and the human guide's main Part VII paragraph state this qualification; the key box and the card drop it. They should say "in the matched superhorizon impulse approximation."

10. **GR long volume key box and GR human guide, Part VIII/text/tables/scorecard/quick answers: UV thresholds and white-noise failure without \(H\in[1/2,1)\).**
    Report Theorem 6 and Corollary 7 are stated for \(H\in[1/2,1)\). For \(H<1/2\) the temporal covariance is distributional and the report only gives formal power counting (explicitly listed as open). Several summaries state the iff thresholds for general \(H\) and, in the human guide, that white noise fails "for every \(H<1\)." The proven statement is \(H\in[1/2,1)\); \(H<1/2\) is formal. This is the most repeated qualification gap in the summary material.

11. **PDE long volume key box/threshold map/catalogue and PDE human guide, Part V/text/tables/scorecard/quick answers: wave moment threshold without \(B(t)\ne0\).**
    Report Theorem 5 assumes
    \[
    B(t)=\frac{t^2}{2}\int f+\frac{t^3}{6}\int g\ne0.
    \]
    Only then does the leading term \(A_{d,s}B(t)|x|^{-d-2s}\) appear and give "absolute \(p\)-th moment finite iff \(p<2s\)." If \(B(t)=0\), the leading tail vanishes and the theorem does not apply. The body theorem has the hypothesis; the summaries drop it. The PDE human guide's counterexample table ("second moment diverges for every \(s<1\)") and quick answer need "for generic data with \(B(t)\ne0\)."

12. **PDE human guide, Part VI card: "polynomial moments vanish beyond \(q=2s\) at \(\lambda=0\)."**
    The moments do not vanish; they cease to be finite (the integral diverges). The report's Theorem 5.2 says finite iff \(q<2s\). This is a wording error; replace "vanish beyond" by "fail to be finite at or above."

13. **PDE human guide, bottom-line box: "fractional waves lose moments below \(p=2s\)."**
    The inequality is inverted. The report proves moments are finite for \(p<2s\) and diverge at \(p\ge2s\) (for generic data with \(B(t)\ne0\)). Replace "below" by "at and above."

## 3. Claims resting on external classical results (cited, not proved internally or checked by a script)

These are not errors—the reports identify them as classical inputs in `references.md`—but under a strict "proved here or rerun script" standard they are dependencies, not self-contained proofs.

1. **QM report m1, Lemma 2.5:** imaginary-axis asymptotics of \(E_\alpha(-iy)\). The report explicitly calls this a classical contour-integral result; no proof is included. It is used in Corollary 2.6 and Proposition 4.3. The script checks sample values, not the asymptotic theorem.
2. **QM report m8, Theorem 2:** the sharp fractional Hardy inequality is imported from Herbst and Bogdan--Dyda and explicitly not reproved. **Theorem 3** also uses the standard pseudodifferential Weyl law, plus KLMN/min--max theory.
3. **GR report m2, Theorem 3.1:** the full Mittag-Leffler expansion on the negative real axis is taken from classical contour-deformation results; the proof cites references rather than deriving it.
4. **GR report m7, Proposition 7.1:** failure of positivity preservation for every \(\alpha>1\) invokes Courrège's characterization of Feller generators. Only the \(\alpha=2\) counterexample is checked elementarily and symbolically; there is no rerun-script witness for general \(\alpha>1\).
5. **GR report m7, conformal operator family \(P_\alpha\):** the existence/conformal covariance of the Branson/GJMS family and its spherical eigenvalues are classical input. The report proves the spectral rigidity, sign thresholds and Green kernel given that family.
6. **GR report m4, Proposition 4.3:** the tensor tilt is conditional on the stated superhorizon impulse approximation and matching; it is not an exact solution of the full de Sitter mode equation. This is stated in the report but should accompany every citation of the tilt.
7. **GR report m4, Theorem 4.2:** late-time asymptotics use standard Laplace Abelian/Tauberian branch-point asymptotics, cited rather than reproved.
8. **PDE report m2, Lemma 3.1:** the stable-subordinator density series is Pollard's classical series; the proof sketches the derivation and tail but treats positivity and total mass as classical stable-law facts. The Bessel \(K_1\) asymptotic used in Theorem 6.1 is also a standard classical input.

## 4. Explicitly numerical or computer-assisted statements (not proof gaps; script-confirmed)

- **PDE report m3, Theorem 3.4:** the exact count of three positive zeros of \(E_{3/2}(-x)\) is computer-assisted, using interval arithmetic in `verify_fractional_wave.py`; the script was rerun and reproduced the zero enclosures and count. This is exact conditional on that certificate, not a handwritten proof alone.
- **GR report m2, dip threshold:** \(\alpha_{\rm dip}=1.5991152063\ldots\), \(z_{\rm dip}=5.2106879798\ldots\) is numerical; the report states that a full analytic proof of global positivity below the dip remains open. The script reproduces the bracketing values.
- **GR report m1, computational note:** finite-offset demagnification for sampled orders below \(s=2\) is numerical. The report explicitly does not promote it to a theorem; the asymptotic theorem is separate. The script reproduces the sample values.
- All other quoted numerical values in the three human guides were traced to either exact formulas in the reports or rerun script output. No stale or unmatched numerical value was found.

## 5. Open points in the source reports that must not be cited as established

The reports themselves list open items. The main ones are: global modulus monotonicity and general CP order in QM m1; all offset magnification in GR m1; analytic location of the AdS dip in GR m2; rigorous \(H<1/2\) stochastic noise in GR m3; full all-\(k\) de Sitter tensor spectrum and Schwarzschild quasinormal modes in GR m4; finer critical Coulomb/oscillator spectra in QM m8; general zero count of \(E_\alpha(-x)\) in PDE m3; uniqueness outside the quadratic Sonine obstacle family in PDE m7; and variable-order/nonselfadjoint extensions in several parts. These are correctly marked open in the long volumes; they should not be repeated as proved in summaries.

## 6. Overall assessment

No fatal gap was found in the 22 accepted reports under their stated hypotheses. All rerun scripts match. The actionable corrections are concentrated in the synthesized front matter and the human guides: restore the missing hypotheses/ranges listed in §2, and label the external classical dependencies in §3 when presenting the volumes as fully self-contained.
