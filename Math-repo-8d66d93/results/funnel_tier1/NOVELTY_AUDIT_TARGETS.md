# Priority-audit targets — the 31 candidate-new statements of NEW_THEOREMS.pdf

Source of truth for the full statements: `results/funnel_tier1/NEW_THEOREMS.tex` (and .pdf),
sections 1–6; source reports under `results/funnel_tier1/<ID>/report.md`; corrected census
statements in `results/census/Bxx_items.tsv`. This file only enumerates the targets.

Statuses to assign per target: **PRIOR** / **KNOWN VARIANT** / **ELEMENTARY** / **NOT FOUND**
(search-relative). Every verdict needs sources (authors, title, year, journal, arXiv/DOI/URL,
theorem or equation number, short quoted fragment) and either a one-line derivation or the
search queries behind a NOT FOUND.

## B05-04 — fractional supercharges on the circle (7)

1. **B05-04 T1** — Theorem 1: fractional superalgebra with $Q_1=D_s=\operatorname{sgn}(D)|D|^s$, $Q_2=iRD_s$; $\{Q_a,Q_b\}=2\delta_{ab}H_s$, $\{Q_a,R\}=0$, $[Q_a,H_s]=0$; $Q=((1-R)D_s)/\sqrt2$, $Q^2=0$, $\{Q,Q^*\}=2H_s$.
2. **B05-04 T2** — Theorem 2: spectrum $\{0\}\cup\{n^{2s}\}$ with parity pairing; $\operatorname{Tr}(R e^{-\beta H_s})=1$; graded index $1$.
3. **B05-04 C3** — Corollary 3: $\operatorname{Tr}(R U_\theta e^{-\beta H_s})=1$ for all $\theta$.
4. **B05-04 T6** — Theorem 6: index rigidity under odd deformations: $\operatorname{Tr}(R e^{-\beta H_{s,f}})=1$, $H_{s,f}=(D_s+M_f)^2$.
5. **B05-04 T7** — Theorem 7: $s=1$ pure gauge; for $f=a\sin x$, $E_1(a)=1+a^2 c_2(s)+O(a^4)$, $c_2(s)=(2^s-2)/(2(2^s-1))$, so non-isospectral for $s\ne1$, $0<|a|\ll1$.
6. **B05-04 T8** — Theorem 8: odd-cycle finite-dimensional fractional SUSY: diagonal $Q_s^{(N)}$, $(Q_s^{(N)})^2=(L_N)^s$, supertrace $1$, $\det'((L_N)^s)=N^{2s}$.
7. **B05-04 P9** — Proposition 9: even-cycle obstruction (no odd square root of the full $(L_N)^s$).

## B02-10 — finite-level and profinite p-adic circles (4)

8. **B02-10 T3.3** — Theorem 3.3: exact Mellin expansion of $H(t)$ and the log-periodic $P(\log_p t)$; positive nonconstant $P$.
9. **B02-10 T6.1** — Theorem 6.1: profinite Ihara limit of $Z_{C_{p^n}}(u)=(1-u^{p^n})^{-2}$ for $u\in\mathbb Q_p$ ($|u|_p<1\to1$, $|u|_p>1\to0$; unit cases).
10. **B02-10 T7.2** — Theorem 7.2: first Newton slope of the $\ell$-adic interpolation $F_r$ when $B=p^{1-\alpha r}\not\equiv1\pmod\ell$: $\sigma=v_\ell(c)-1/(\ell-1)$, $v_\ell(a_{\ell^k})=\ell^k\sigma+1/(\ell-1)$.
11. **B02-10 T7.4** — Theorem 7.4: pole trichotomy for $B\equiv1\pmod\ell$, $B\ne1$; first slope $\gamma-\delta$ in all three cases, $v_\ell(a_n)-v_\ell(a_0)=n(\gamma-\delta)$.

## B08-01 — lattice Ward identities for the DGR fractional $\Phi^4_3$ measure (5)

12. **B08-01 T1.1** — Theorem 1.1: exact finite-volume lattice strain Ward identity, derivative = $-\sum\eta^{ij}\operatorname{Cov}(F,Q_{ij})$, kernel $B_{ij}(z)=N^{-3}\sum_k e^{ikz}b_{ij}(k)$.
13. **B08-01 C1.2** — Corollary 1.2: exact trace identity $\sum_i Q_{ii}=(s-\frac32)S^{\rm kin}-\frac32S^{\rm pot}$.
14. **B08-01 T2.2** — Theorem 2.2: infinite-lattice tail $B_{ij}(z)=-\frac{K_{3,s}}2|z|^{-5-2s}[(2s+3)z_iz_j-\delta_{ij}|z|^2]+O(|z|^{-5-2s})$, $K_{3,s}=\frac{4^s s\Gamma(\frac32+s)}{\pi^{3/2}\Gamma(1-s)}$.
15. **B08-01 C4.2** — Corollary 4.2: first-order strain response equals the free one after mass renormalization; nonlocal kernel.
16. **B08-01 P4.3** — Proposition 4.3: one-loop translation-Ward source is pure trace: $A^{(1)}_j=\alpha(p_j+q_j)$.

## B03-31 — fractional Laplacian on the circle (3)

17. **B03-31 T5.1** — Theorem 5.1: fractional Lambert expansion $L_s\log\vartheta(x,t)=2(2\pi)^s\sum_{k\ge1}(-1)^{k-1}k^{s-1}\frac{Q^k}{1-Q^{2k}}\cos(2\pi kx)$, divisor-sum form at $x=0$, $s=1$ simplification.
18. **B03-31 T6.1** — Theorem 6.1: Mellin transform $2\Gamma(z)\pi^{-z}\zeta(2z-s)$, small-$u$ expansion, rational-twist coefficient $C_{r/N}$, cusp asymptotics.
19. **B03-31 T7.1** — Theorem 7.1: no pair $C\ne0$, $k\in\mathbb C$ with $\mathcal F_s(-1/\tau)=C(-i\tau)^k\mathcal F_s(\tau)$.

## B08-15 — extended-source magnification for the fractional point lens (9)

20. **B08-15 T2.1** — Theorem 2.1: transport identity $\int I\mu_{\rm tot}u^{d-1}du=\int_1^\infty I(y-y^{-p})y^{d-1}dy+\int_0^1 I(x^{-p}-x)x^{d-1}dx$.
21. **B08-15 T3.1** — Theorem 3.1: $\mathcal M_{d,s}(R)=(Y(R)^d-X(R)^d)/R^d$.
22. **B08-15 C3.2** — Corollary 3.2: annular sources.
23. **B08-15 T4.1** — Theorem 4.1: small-$R$ expansion of $\mathcal M_{d,s}(R)$.
24. **B08-15 T4.3** — Theorem 4.3: large-$R$ master expansion and three regimes.
25. **B08-15 C4.4** — Corollary 4.4: explicit $R_0$ with $\mathcal M_{d,s}(R)<1$ for $R\ge R_0$, $0<s<1$.
26. **B08-15 P5.2** — Proposition 5.2: $s=1$: $\mathcal M_{d,1}$ strictly decreasing and $>1$.
27. **B08-15 T5.3** — Theorem 5.3: $s\ge1\implies\mathcal M_{d,s}(R)>1$ for all $R>0$.
28. **B08-15 C5.4** — Corollary 5.4: $0<s<1$: crossing, $\{R:\mathcal M<1\}=(R_c,\infty)$, global minimum $<1$.

## B03-30 — fractional Weyl calculus on Lambert and Eisenstein series (3)

29. **B03-30 T3.2** — Theorem 3.2: resonance at $s=m\ge1$: explicit triple-pole polynomial in $\log t$, $(\log t)^2$ coefficient $c_{r_0}t^{r_0}/2$, $r_0=m-1$.
30. **B03-30 P4.4** — Proposition 4.4: failure of finite modular termination at $r=3$, $s=1/2$: $t^{-7/2}$ coefficient $\pi^{9/2}/48\ne0$ and nonterminating series.
31. **B03-30 T5.2** — Theorem 5.2: root-of-unity radial asymptotics with $C_0=1/m$, explicit $C_1$, residue at $z=1-s$.

## Prior work already located by earlier novelty members (verify, extend, do not stop here)

- B05-04: Witten 1982; Spector hep-th/9408126; Smilga arXiv:2112.13397 (index deformation invariance);
  Andrianov–Ioffe–Spiridonov Phys. Lett. A 174 (1993) 273, hep-th/9303005 (higher-derivative SUSY);
  Bernstein 2016 (fractional Dirac operator); Quan–Uhlmann arXiv:2204.00965.
- B02-10: same-volume B02-02; CCZG arXiv:1511.02146; Karlsson arXiv:1907.01832; Sun arXiv:2608.26726v2;
  archived smxvenfuf_m6 Theorem A; smxveokvc_m3.
- B08-01: same-swarm m3/m8 (fractional_open_qft_iii_findings, swarm smy4re7kw); archived B09-06;
  archived smy4920nh/m6 Prop 4.6 and smy4920nh/m8; smy4pcj4c/m1,m3; Paulos–Rychkov–van Rees–Zan
  arXiv:1509.00008; Rajabpour arXiv:1103.3625; Hake–Keller–Pogorzelski.
- B03-31: Roncal–Stinga, Commun. Contemp. Math. 18 (2016) 1550033, arXiv:1209.6104;
  De Nápoli–Stinga, Contemp. Math. 723 (2019) 167–189, arXiv:1709.00448; Gay–Sebbar,
  Quantum Stud. Math. Found. 11 (2024).
- B08-15: Witt–Mao, ApJ 430 (1994) 505; Gould, ApJ 421 (1994) L71 (d=2, s=2 endpoint);
  archived [iii/m5] = fractional_general_relativity_findings_iii/swarm_smy55p1ko_m5.
- B03-30: Banerjee–Wilkerson arXiv:1602.01085; Dixit–Kesarwani–Kumar arXiv:2012.12064;
  Dorigoni–Kleinschmidt arXiv:2001.11035; Knopp 1907; Wigert 1916.
