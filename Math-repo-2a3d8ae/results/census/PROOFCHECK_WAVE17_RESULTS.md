# PROOFCHECK WAVE 17 — results: independent proofcheck of the 32 NOT FOUND items (27 Dec 2026)

Swarm `smy6br5yk` (8 members, `deepseek/deepseek-v4.1-flash`, reasoning max, 300 steps, 360 minutes) ended **solved**: 8/8 members accepted, 32/32 targets checked. Each target was assigned to one member by round-robin over the worklist `PROOFCHECK_WAVE17_TARGETS.md` (tier A first). Source reports are the priority-audit wave reports under `results/census/sources/` and `results/census/sources_vol1/`; full statements and proofs are reproduced in `results/census/NOT_FOUND_ITEMS.pdf`.

A second, independent checker wave (17B, swarm `smy6cyq4v`) is running in parallel on the four targets that were still open at the time of writing (positions 8, 16, 24, 32); its verdicts will be cross-checked against this table when it reports. The novelty re-audit of the 11 tier-A items (swarm `smy6cwwo4`) is a separate, later stage.

## Headline

- **23 VERIFIED** — statement correct as stated, proof complete.
- **8 VERIFIED WITH CORRECTION** — statement true; proof text, constant, hypothesis or quantifier needs an explicit correction (recorded below).
- **1 REFUTED** — statement false as stated; explicit counterexample given and checked (`B03-14-Theorem4.3`).
- **0 GAP**.

| tier | targets | VERIFIED | VERIFIED WITH CORRECTION | REFUTED | GAP |
|---|---:|---:|---:|---:|---:|
| A | 12 | 9 | 3 | 0 | 0 |
| B | 13 | 10 | 3 | 0 | 0 |
| C | 7 | 4 | 2 | 1 | 0 |
| **total** | **32** | **23** | **8** | **1** | **0** |

## Full table

| pos | tier | ID | wave / rank | verdict | member |
|---:|:---:|---|---|---|---|
| 1 | A | B12-15-Theorem5.1 | wave 5, rank 5 | **VERIFIED** | m1 |
| 2 | A | B12-13-Theorem3.3 | wave 5, rank 7 | **VERIFIED WITH CORRECTION** | m2 |
| 3 | A | B02-27-Theorem1 | wave 5, rank 12 | **VERIFIED** | m3 |
| 4 | A | B03-4-Theorem3.1 | wave 7, rank 15 | **VERIFIED** | m4 |
| 5 | A | B07-17-Theorem1 | wave 7, rank 22 | **VERIFIED** | m5 |
| 6 | A | DG-III-T5.1 | wave 10, rank 3 | **VERIFIED WITH CORRECTION** | m6 |
| 7 | A | B06-26-Maintheorem | wave 12, rank 21 | **VERIFIED WITH CORRECTION** | m7 |
| 8 | A | FR-VI-T3.1 | wave 13, rank 5 | **VERIFIED** | m8 |
| 9 | A | FR-V-T2.3 | wave 13, rank 12 | **VERIFIED** | m1 |
| 10 | A | FR-II-T3.4 | wave 13, rank 16 | **VERIFIED** | m2 |
| 11 | A | B12-37-Theorem2.2 | wave 16, rank 5 | **VERIFIED** | m3 |
| 12 | A | B12-39-Theorem4.1 | wave 16, rank 10 | **VERIFIED** | m4 |
| 13 | B | B02-27-Theorem2 | wave 5, rank 28 | **VERIFIED** | m5 |
| 14 | B | B02-28-TheoremA | wave 5, rank 29 | **VERIFIED** | m6 |
| 15 | B | B03-7-Theorem1.1 | wave 7, rank 43 | **VERIFIED WITH CORRECTION** | m7 |
| 16 | B | B08-37-Theorem1 | wave 9, rank 32 | **VERIFIED** | m8 |
| 17 | B | DG-VI-P4 | wave 10, rank 41 | **VERIFIED** | m1 |
| 18 | B | B10-26-Result1 | wave 12, rank 31 | **VERIFIED** | m2 |
| 19 | B | B06-29-Theorem0.1 | wave 12, rank 38 | **VERIFIED** | m3 |
| 20 | B | B10-26-Theorem3.1 | wave 12, rank 42 | **VERIFIED** | m4 |
| 21 | B | FR-IV-T7.1 | wave 13, rank 32 | **VERIFIED** | m5 |
| 22 | B | FR-III-T4.1 | wave 13, rank 36 | **VERIFIED** | m6 |
| 23 | B | B05-27-Theorem3.3 | wave 14, rank 19 | **VERIFIED** | m7 |
| 24 | B | B05-30-Theorem | wave 14, rank 24 | **VERIFIED WITH CORRECTION** | m8 |
| 25 | B | B12-9-Theorem3.4 | wave 16, rank 44 | **VERIFIED WITH CORRECTION** | m1 |
| 26 | C | B03-14-Theorem4.3 | wave 7, rank 46 | **REFUTED** | m2 |
| 27 | C | B04-29-Theorem2.2 | wave 7, rank 47 | **VERIFIED WITH CORRECTION** | m3 |
| 28 | C | B06-17-Theorem1 | wave 8, rank 46 | **VERIFIED** | m4 |
| 29 | C | B04-17-Theorem1 | wave 14, rank 33 | **VERIFIED** | m5 |
| 30 | C | B05-28-Theorem2.1 | wave 14, rank 44 | **VERIFIED** | m6 |
| 31 | C | B10-34-Theorem5 | wave 16, rank 55 | **VERIFIED WITH CORRECTION** | m7 |
| 32 | C | B01-16-Theorem4.1 | wave 16, rank 72 | **VERIFIED** | m8 |

## REFUTED (1)

### B03-14-Theorem4.3 — pos 26, tier C, wave 7, rank 46 (m2)

Counterexample q=16/5, Phi=arccos(3/4), c=16Phi/(5pi), a=1/10, theta1=5pi/16, theta2=15pi/16, Z=3 copies Q(theta1,a)+4 copies Q(theta2,a): all zeros off Re=1/2 and in strip, (R_{c,q}) fails (cos2Phi=1/8>0, cosPhi=3/4, cos3Phi=-9/16 nonzero), yet lambda_Z(c+qn)=28>0 for all n>=0 since 3cosPhi+4cos3Phi=0. Lemma 3.2 gap: line 330 identifies class sum with unweighted D(q,c0;phi), ignoring multiplicities/subsets; here C_chi=2i sqrt7 and F is identically 0 on H={+-1}. Theorem 4.2 and Theorem 4.3(2) false; part 1 (Theorem 2.2) and Lemma 3.1 appear correct.

## VERIFIED WITH CORRECTION (8)

### B12-13-Theorem3.3 — pos 2, tier A (m2)

(3.12) constant 3/4 is false (missing factor 4 in line 529: 2^{2z+2s-r} pi^{2z+2s-r-2}=4(2pi)^{-2K+2s-r-1}); corrected constant 3 (or 2 with sharper sine bound). Explicit counterexample K=10 s=-1/2 r=1/5 t=4: |R|/t^{9.5}=2.45949e-10 vs RHS 2.29280e-10 (ratio 1.0727). (3.13) proof arithmetic wrong (C_*=20 works; line 582 integral 4sqrt(2pi C) not 4sqrt(C)); (3.14) constant corrected to 30/20 (or 60/40 with proved C_*=20); (3.15) true. Lemma 3.1 bound on |arg w|<pi false (|w^{-z}|=|w|^{-c_K}e^{y arg w}); theta=0 case valid and (3.9) follows from (3.10).

### DG-III-T5.1 — pos 6, tier A (m6)

Theorem 5.1 statement true: mu_0=2a-1, mu_1=0, mu_m=-[(m-1)(m+1)^{2a}+(m+1)(m-1)^{2a}]/(2m) (m>=2), mu_m(a;R)=R^{-2a}mu_m(a); checked symbolically (m=0..5 + general m) and with the full exact operator on a Fourier grid (m=0..6, a=0.1,0.25,0.5,0.7,0.9,1.0; O(eps^2) remainder confirmed). Proof-text correction needed at line 152 (and Lemma 2.2): exact preservation of the zero eigenvalue does NOT make Lemma 2.2's hypothesis (no first-order coupling out of the kernel) automatic, since E e_0=-h''/2 and E_{0,+-m}=m^2/4 != 0; what is true and sufficient is (2.7) for k,n!=0 (Daleckii-Krein on ker^perp, kernel exactly zero) plus the k=0 entry via L_0 psi=-E e_0: <e_0,f(L_eps)e_n>=-eps<psi,f(L_0)e_n>+O(eps^2)=eps q_a(0,n)E_{0n}+O(eps^2), confirmed numerically (d/d eps of e_0-coefficient = -1/2 for m=1, and mu_1=0).

### B06-26-Maintheorem — pos 7, tier A (m7)

True; proof complete after local text fixes: line 70 exponent should be (a/b)^{d/alpha+d/2}; line 391 parenthetical alternative insufficient, use archived E_0>κ bound (swarm_smy530777_m1 Thm 2(A),(5.5)) for N_alpha(E-epsilon)=0 when E-epsilon<=κ; line 308 2 should be 2^a absorbed in constant.

### B03-7-Theorem1.1 — pos 15, tier B (m7)

True; Lemma 5.1 quantifier needs correction: K0 must depend on y (uniformly on compact y-sets), not be independent of y; theorem statement and proof then valid. Lemma 3.1 mean argument needs standard almost-periodic nonnegative zero-mean justification.

### B05-30-Theorem — pos 24, tier B (m8)

Statement true. Lemma 2.1 (M_beta>0, partial_s M>0, partial_r partial_s M<0, strict cross negativity for disjointly supported nonnegative u,v) and Proposition 3.1 (Markov/Kato Q(|q|)<=Q(q), Q(q,q^-)>=Q(q^-)>=0) verified; density extension to X_alpha and nonnegativity test v=q^- are rigorous. Numeric exact-Galerkin checks q(1)=1, q>0 on [0.002,0.998] for alpha in {0.55..0.99}, gamma in {0.1,1,10,100}; low-order truncation sign changes reproduced (alpha=0.6,gamma=10,N=10 min -3.7e-3); sampled G_D>0. CORRECTION at lines 376-384: the claim that Beurling-Deny/Fukushima theory yields a Harnack inequality for irreducible (nonlocal) Dirichlet forms is overstated, and Lemma 5.1(3) is stated for zero-Dirichlet u in X_{alpha,0} whereas q_{gamma,Q}(T)=Q!=0; replace by the standard strong maximum principle for nonnegative weak solutions of the fractional Sturm-Liouville equation L_alpha q+gamma q=0 on (0,T) (or positivity improving of the resolvent plus the local Harnack/strong maximum principle on K compact in (0,T)). No constant/sign/quantifier error.

### B12-9-Theorem3.4 — pos 25, tier B (m1)

Parts 1-4, integral (3.4), C^m threshold, real-analyticity at s=0, r_T=0 verified; (3.4) matches definition (0.1) numerically to 1e-13..1e-15 (x=1,1/3; s=0,1,0.25, gamma=(1,1;64,65)). BUT displayed cocycle identity (3.10) is false as written under the standard action: its RHS equals r_{delta gamma}(x), not r_{gamma delta}(x). Counterexample: chi_4, gamma=(1,1;64,65), delta=(1,0;64,1), x=1, s=1: r_{gamma delta}=-249586.81-19496.16i vs RHS=-3731.48-137.16i (=r_{delta gamma}); corrected RHS r_delta(x)+conj(chi_Sh(delta))(c_delta x+d_delta)^{-kappa} r_gamma(delta x) equals r_{gamma delta} to 6e-36. Corrected identity: r_{gamma delta}(x;s)=r_delta(x;s)+conj(chi_Sh(delta))(c_delta x+d_delta)^{-kappa}r_gamma(delta x;s); also fix proof lines 493-496. Literal reading of (3.10) would be REFUTED; one-swap repair.

### B04-29-Theorem2.2 — pos 27, tier C (m3)

Theorem true and proof complete after two proof-text corrections: line 187 tail sign must be minus in 1+L_K = sum_{k<=K} mu(k)log k/k (chi(k/K)-1) - sum_{k>K} mu(k)log k/k; line 253 inequality 1/q<=k/n should be 1/q<=2k/n (q=floor(n/k)). PNT estimates, Lemma 3.2 formula (3.10), Mobius identity (3.12), W_n identities/bound and density/duality argument checked; numeric sign check and norm decay included.

### B10-34-Theorem5 — pos 31, tier C (m7)

True. Lemma 4 index mismatch: with y=e^{-ε(m+1)} the ratio is (yq^α;q)_∞/(y;q)_∞, obtained by subtracting s=0 from s=α (not s=1 from s=1+α); Lemma 5 relative error bound should be C_α(1/m+ε+1/(m t_m))=o(1) for θ>1/2, not ε/M+ε. Conclusion unchanged.

## VERIFIED (23)

B12-15-Theorem5.1, B02-27-Theorem1, B03-4-Theorem3.1, B07-17-Theorem1, FR-VI-T3.1, FR-V-T2.3, FR-II-T3.4, B12-37-Theorem2.2, B12-39-Theorem4.1, B02-27-Theorem2, B02-28-TheoremA, B08-37-Theorem1, DG-VI-P4, B10-26-Result1, B06-29-Theorem0.1, B10-26-Theorem3.1, FR-IV-T7.1, FR-III-T4.1, B05-27-Theorem3.3, B06-17-Theorem1, B04-17-Theorem1, B05-28-Theorem2.1, B01-16-Theorem4.1.

## Notes for the monograph and next steps

- `results/census/NOT_FOUND_ITEMS.pdf` reproduces the source reports as written and does **not** yet carry the corrections or the refutation recorded here. The 9 non-VERIFIED items need an erratum/correction note: `B03-14-Theorem4.3` (refuted: statement and proof must be retracted or restricted), the 8 VERIFIED WITH CORRECTION items (proof-text/constant corrections listed above).
- The 8 VERIFIED WITH CORRECTION items: `B12-13-Theorem3.3` (constant 3/4 -> 3, or 2 with the sharper sine bound; (3.13)/(3.14) constants adjusted), `DG-III-T5.1` (Lemma 2.2 kernel-coupling justification), `B06-26-Maintheorem` (exponent d/alpha+d/2; boundary case via archived E_0>kappa bound), `B03-7-Theorem1.1` (Lemma 5.1 quantifier K0=K0(y)), `B05-30-Theorem` (strong maximum principle instead of a Beurling-Deny/Fukushima Harnack claim), `B12-9-Theorem3.4` (one-swap cocycle identity), `B04-29-Theorem2.2` (tail sign; 2k/n), `B10-34-Theorem5` (Lemma 4 index ratio and Lemma 5 error bound).
