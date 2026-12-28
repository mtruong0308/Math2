# Priority audit — WAVE 2 (second wave, 14 targets) — integrated status table (final, 27 Dec 2026)

Batch: `results/census/NEXT_PRIORITY_TARGETS_WAVE2.md` (14 targets from 8 strong-new reports of the 40-report screen).
Swarm `smy632nac` (8 members: 5 cluster auditors + reduction auditor + provenance fact-check + citation snowballing): **5 accepted slices** — Wave2-A (m1, idx 29), Wave2-B (m2, idx 31), Wave2-C (m3, idx 37), Wave2-D (m8, idx 13+19), Wave2-E (m5, idx 12+3+10) — covering all 14 targets.
Three cross-cutting members (m7 reduction, m6 provenance, m4 citation snowballing) ended without submitting; their findings, where present on the board, were read but are not part of the accepted counts.

Statuses are search-relative; no absolute priority claim. Status key: PRIOR = explicit prior statement; KNOWN VARIANT = same mathematics in different notation/normalisation/parameter range; ELEMENTARY = short derivation from classical results; NOT FOUND = no closer prior found in the sources searched.

| # | target_id | statement (short title) | status | source (one-line locator) | slice |
|---:|---|---|---|---|---|
| 1 | `29-Theorem1` | Circular timelike orbits and linear stability | **KNOWN VARIANT** | Bini & Geralico 2004 arXiv:1408.4270 Eq (15)-(16) p.4 (IJMPD 13, 983) + Bini et al. 2005 arXiv:1408.4273 Eq (2.22)-(2.23) p.5 (J. Phys. A 38, 1163) + Gonzalez & Lopez-Suspes 2014 arXiv:1104.0346 Eq (17)-(20) + Vogt & Letelier 2005 gr-qc/0409109 Eq (10),(34)-(35) + Jia et al. 2018 arXiv:1704.01689 Eq (36),(38); dictionary in report.md Sec.2.3 | m1 |
| 2 | `29-Theorem2` | Root count of the radial-marginal polynomial | **ELEMENTARY** | no closer prior; elementary algebra (discriminant/resultant/palindromic cubics) from archived Vol I m8 Eq (8) line 102 + prior circular-geodesic criterion, derivation report.md Sec.3; 118 completed queries 27 Dec 2026 (strict few-lines reading: NOT FOUND) | m1 |
| 3 | `29-Theorem3` | Complete equatorial classification | **ELEMENTARY** | no closer prior; archived Vol I m8 Theorem 2a lines 128-136 + Coelho & Herdeiro 2009 arXiv:0909.4413 Sec.3.1.2 p.7 (PRD 80, 104036) + 29-Theorem2 + elementary Lemmas 1-2, derivation report.md Sec.4; 118 completed queries (strict few-lines reading: NOT FOUND) | m1 |
| 4 | `31-Theorem1` | Exact factorization and unique coaxial embedding threshold | **ELEMENTARY** | Jacobson & Soong, CQG 26 (2009) 055014, arXiv:0809.2369, sec. 3 eqs. (17),(22)-(24) (R,u<=1 <=> 4C_i^2-G_i'^2>=0) + archived Vol I m2 swarm_smy5jvgwv_m2 Thm 1 eq. (2.5) + direct factorization (sympy re-verified); no prior two-rod statement found | m2 |
| 5 | `31-Theorem4` | Horizon tidal tensor and curvature identity | **ELEMENTARY** | Cederbaum et al. arXiv:2403.14422 Remark 2.8 + archived Vol I m4 swarm_smy5jvgwv_m4 Prop. 2 + Zhang et al. PRD 86 (2012) 084049, arXiv:1208.3034, eq. (3.6) + archived Vol I m2 Thm 2 eqs. (3.3)-(3.6); lambda_H=K_i/2 sympy re-verified; no prior two-rod formula found | m2 |
| 6 | `37-Theorem3` | Exact optical scalar curvature and nonpositive sign | **ELEMENTARY** | Classical 3-D conformal scalar-curvature formula (Freire notes p.1, Lee-Parker eq. (2.6)) applied to gbar=e^{-2U}h + classical/archived static electrovacuum Weyl eqs. (Vol I m7 report eqs. (1a)-(1b), lines 20-25) + archived Harrison chain-rule identity f'^2-e^{-2U}g'^2=1 (Vol I m7 report line 67, eq. (8)) + 3-line reduction; no prior statement found (68 queries; SymPy check_37.py) | m3 |
| 7 | `37-Proposition7` | Optical scalar flatness of the extremal MP limit | **ELEMENTARY** | Optical metric H^4(drho^2+dz^2+rho^2 dphi^2) explicitly prior: Cornish & Gibbons, Class. Quantum Grav. 14 (1997) 1865-1881, arXiv:gr-qc/9612060, eq. (4) at a=0 with eqs. (2)-(3) (corroborated Trettel arXiv:2505.04633); flatness Rbar_MP=0 in 2 lines from Delta H=0 + classical 3-D conformal formula; sigma^2 rate from (2.7) + archived small-rod expansion (Vol I m7 line 216); no closer prior; 68 queries | m3 |
| 8 | `13-TheoremB` | Explicit 2×2 diagonal Weyl matrix | **ELEMENTARY** | Classical Mittag-Leffler partial fractions (m2 report eqs. (3.1)-(3.2)) + standard boundary-triple Weyl formula; full derivation report.md §2; archive precursors Krein I m2 eq. (0.2) (= s=2 specialization, channel j=0) and Krein IV m5 eq. (0.6) (2x2 template); no closer prior found (65 zbMATH + 37 arXiv + 12 Crossref + 11 web queries, 27 Dec 2026) | m8 |
| 9 | `13-TheoremC` | Krein–Langer index two for the Weyl kernel | **ELEMENTARY** | 3-line derivation report.md §3: K=Q+z^-1 I_2 with Q matrix Herglotz gives S_K=S_Q-I_2/(z conj w) with S_Q>=0 => kappa<=2; at z=i S_K(i,i)=diag(Im R_0(i),Im R_1(i))<0 => kappa>=2; classical Krein-Langer negative-squares calculus; no closer prior found | m8 |
| 10 | `19-Theorem1` | Complete index classification for z^α log z | **ELEMENTARY** | stricter reduction call: elementary computation from classical inputs — integral representation log z = int_0^inf (1/(1+s)-1/(s+z)) ds, divided-difference integral (4.1), moment-subspace identity (4.10) by the recurrence U_{p+1}=M_p-sU_p, Vandermonde rank (index bounds), Cauchy Gram kernel 2i/(u-vbar) (Lemma 5.1) + large-radius angle witnesses giving k / k+1; no prior statement found (94 queries) [reclassified NOT FOUND -> ELEMENTARY, 27 Dec 2026] | m8; reclassified |
| 11 | `12-Theorem1.1` | Complete inertia classification for 0<α≤3 | **ELEMENTARY** | Schoenberg 1938 (Zbl 0019.41502) negative definite |x|^beta for 0<beta<2, stated as |x|^alpha, alpha in (0,2), cndf in Böttcher-Keller-Ressel-Schilling VMSTA 5 (2018) Table 1 DOI 10.15559/18-VMSTA116; plus Poisson-kernel/Plancherel formula (1.8) and rank-3 moment algebra at alpha=3; no prior assembled inertia statement found (zbMATH/arXiv/web, 27 Dec 2026) | m5 |
| 12 | `12-Theorem1.4` | Sharp rank-one mean threshold C_α for 1<α<2 | **KNOWN VARIANT** | Classical Riesz p-energy/capacity and equilibrium measure of the interval for -1<p<1, p=1-alpha in (-1,0): Clark-Laugesen arXiv:2406.10781v1 p.15 Appendix A (quoting Borodachov-Hardin-Saff 2019 Zbl 1437.41002 Prop 4.6.1), Cap_p=[Gamma(1/2)/(Gamma((1-p)/2)Gamma(1+p/2))]^(1/p), d mu proportional to (1-x^2)^(-(1-p)/2) dx; dictionary C_alpha(T)=V_{1-alpha}([0,T])/(2 Gamma(alpha)) and phi_0/b_alpha = equilibrium density, verified symbolically and to 30 digits; inequality/inertia follow by 4-line mean-zero duality; no closer prior statement of the inequality/inertia found (zbMATH/arXiv/web, 27 Dec 2026) | m5 |
| 13 | `3-Theorem1` | Diagonal Padé inertia dichotomy | **ELEMENTARY** | Classical Padé/Jacobi package: Padé 1892 DOI 10.24033/asens.378 (Zbl 2685240), Baker-Graves-Morris 1996 Zbl 0923.41001, Bennett-Martin-O'Bryant arXiv:2108.00549 Thm 5, DLMF 16.4.3 + 18.16.1, Szegő Zbl 0305.42011; atomic Pick-inertia lemma exact in archive Krein II m5/swarm_smy5apaiy_m5 report.md lines 75-86; residue signs from report (2.36); no prior index statement found (zbMATH/arXiv/web, 27 Dec 2026) | m5 |
| 14 | `10-Theorem1` | Sharp threshold on every box and rectangle | **KNOWN VARIANT** | Exact d=1, L=1 case is archive Krein III m3 (fractional_krein_space_findings_iii/swarm_smy5elw3c_m3 report.md Theorem 1 lines 65-110 == new report idx 2, byte-identical), stated for all p>0 with rank-one p=1 and witnesses; target extends to all d>=1 and L>0 via transverse block decomposition (2.3)/(2.10) and massive blocks (report idx 10 Theorem 1); no prior box statement found in literature (zbMATH/arXiv/web, 27 Dec 2026) | m5 |

## Counts

**Final counts over 14 targets: PRIOR 0 · KNOWN VARIANT 3 · ELEMENTARY 11 · NOT FOUND 0.**

## Stricter reduction call on `19-Theorem1` (27 Dec 2026)

`19-Theorem1` (`z^α log z` Pick-kernel index classification) was returned NOT FOUND by the Wave2-D auditor (no closer prior in 65 zbMATH + 37 arXiv + 12 Crossref + 11 web queries; nearest archive relatives are the `z^α` classes, Krein I m3 and Krein IV m4, a different kernel).

Stricter reduction call: **reclassified to ELEMENTARY**. The proof is an extended but purely elementary computation from classical inputs, with no unproven external input:
- the classical integral representation $\log z=\int_0^\infty(1/(1+s)-1/(s+z))\,ds$;
- the divided-difference integral (4.1) and the moment-subspace identity (4.10) $Q_m(c)=(-1)^m\int_0^\infty s^m|U_0(s)|^2ds$ under $M_0=\dots=M_{r-1}=0$ ($r=\lceil m/2\rceil$), proved by the recurrence $U_{p+1}=M_p-sU_p$ (explicit algebra);
- Vandermonde rank of the moment functionals $\Rightarrow$ the index bounds $n_-\le k$ (even $m=2k$), $n_+\le k+1$ (odd $m=2k+1$);
- the classical Cauchy Gram kernel $2i/(u_j-\bar u_k)$ (Hardy-space reproducing kernel, Lemma 5.1) and the large-radius angles $e^{im\theta_j}=\pm i$ ($\Rightarrow$ sharp witnesses $k$ / $k+1$);
- the boundary-diagonal divergence (Lemma 2.1, a 10-line $\varepsilon\downarrow0$ estimate) gives $\kappa_\pm=\infty$ at non-integer orders.

So the classification is derivable, though not in a literal handful of lines: like `4-Theorem1`, `30-Theorem6` and `28-Theorem4.1`, it is a borderline ELEMENTARY call under the strict "few lines" reading. With this call the wave-2 NOT FOUND total is 0.

Also borderline ELEMENTARY: `29-Theorem2`, `29-Theorem3` (member notes strict few-lines reading would be NOT FOUND).

## Notes

- `29-Theorem1` KNOWN VARIANT: Bini–Geralico arXiv:1408.4270 eqs. (15)–(16), Bini et al. arXiv:1408.4273 eqs. (2.22)–(2.23), González–López-Suspes arXiv:1104.0346 eqs. (17)–(26), Vogt–Letelier gr-qc/0409109, Jia–Pang–Yang arXiv:1704.01689 — same static Weyl metric with ψ=U/2.
- `37-Proposition7` ELEMENTARY: optical metric H⁴δ prior in Cornish–Gibbons CQG 14 (1997) 1865, arXiv:gr-qc/9612060 eq. (4) at a=0; flatness and σ² rate by 2–3 lines.
- `12-Theorem1.4` KNOWN VARIANT: classical Riesz p-energy/capacity equilibrium measure (Clark–Laugesen arXiv:2406.10781 p. 15, quoting Borodachov–Hardin–Saff Prop. 4.6.1); dictionary p=1−α; C_α formula verified numerically.
- `10-Theorem1` KNOWN VARIANT: exact d=1, L=1 case is archive Krein III m3 Theorem 1 (same as idx 2); target adds all d≥1, L>0 via block decomposition.
- `13-TheoremB`/`13-TheoremC` ELEMENTARY: Mittag-Leffler partial fractions + boundary-triple Weyl formula; 3-line negative-squares derivation for κ=2 (K=Q+z⁻¹I₂ with Q Herglotz).
- `31-Theorem1`/`31-Theorem4` ELEMENTARY: Jacobson–Soong surface-of-revolution criterion (arXiv:0809.2369) + archived horizon metric; Cederbaum et al. + archived Vol I m4 Prop. 2 + Zhang et al. eq. (3.6).


## Combined counts across both waves (40 targets)

| wave | targets | PRIOR | KNOWN VARIANT | ELEMENTARY | NOT FOUND |
|---|---:|---:|---:|---:|---:|
| wave 1 (`PRIORITY_AUDIT_NEW26.md`) | 26 | 4 | 3 | 19 | 0 |
| wave 2 (`PRIORITY_AUDIT_WAVE2.md`, incl. reclassified `19-Theorem1`) | 14 | 0 | 3 | 11 | 0 |
| **both waves** | **40** | **4** | **6** | **30** | **0** |

No NOT FOUND survivors in either wave. Wave 1 includes the three reclassified light-ring items (`27-Theorem2b/3a/3b`) and the accepted Cluster E replacement; wave 2 includes the reclassified `19-Theorem1`.
