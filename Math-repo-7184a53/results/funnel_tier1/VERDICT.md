# Tier-1 proofcheck funnel — verdicts on B02-10, B08-01, B05-04, B03-31, B08-15, B03-30

**Pairs:** first (B02-10, B08-01) swarm `smy5jdb60`; second (B05-04, B03-31) swarm `smy5ku67y`; third (B08-15, B03-30) swarm `smy5vahgh` — sections in order below.

**Swarm:** `smy5jdb60` — 8 members, deepseek/deepseek-v4.1-flash, reasoning max, 200 model calls/member, 360 min.
**Date:** 27 December 2026. **Sources:** read-only copies in `results/funnel_tier1/B02-10/` and `B08-01/`
(byte-identical to the companion project; `cmp`-checked).
**Member reports:** `.ultramath/smy5jdb60/m<k>/report.md` (gitignored). All 8 directions accepted.

**Directions.** m4 = B02-10 proofcheck A; m5 = B08-01 proofcheck A; m3 = artifact audit + numerical
re-derivation; m7 = statement-drift check (census vs report); m2 = novelty backdrop; m1 = Lean 4
formal spot-check; m8 = assumption-budget / circularity; m6 = definition / normalization audit.

**Outcome in one line.** Neither package contains a false headline *theorem*, but **both contain
false clauses / wrong normalizations that must be corrected**: B02-10 Theorem 7.4 (a false clause in
part 3 and a missing degenerate case) and Theorem 6.1 (false for C_p units, missing |u|_p>1) are
**GAP OR FALSE**; B02-10 Theorem 4.1 carries a false "no functional equation" clause; B08-01's
definition (1.5) is mis-normalized against (0.3) (its §1 identities hold literally only with the
corrected kernel), and Theorem 4.1, Cor 3.3, Cor 1.3 carry definition/scope errors. Novelty is much
weaker than the census `new` label: B02-10 duplicates B02-02 and literature; B08-01 overlaps
same-swarm reports and an archived proposition.

All scripts: `certify.py` (532 lines) and `verify.py` (54/54) rerun deterministically in ~4 s and
reproduce the shipped outputs byte-identically (sha256 match by m8/m6; md5 by m3/m7/m1). `verify.py`
has ≈5–11 tautological checks (count depends on definition); the substantive checks are real.
`certify.py`'s α=1 tail bound uses the α=2 Γ(1/2+iy) inequality (needs √y for α=1; intervals still
true); margin text 1e−11(1+80) vs script 1e−12(1+K); intervals printed %.9f (round-to-nearest).

## B02-10 — consolidated per-item verdicts (13 items)

| item | verdict | issues |
|---|---|---|
| Theorem 2.2 (ball Vladimirov integral rep.) | VERIFIED | normalization convention: "standard Vladimirov" uses prefactor 1/Γ_p(−α) (symbol p^{−α}\|ξ\|^α); D^α_{Q_p} undefined |
| Theorem 3.1 (heat kernel in v_p) | VERIFIED | — |
| Theorem 3.3 (Mellin, log-periodic) | VERIFIED | Table 1 intervals reproduced independently by m3/m7/m8/m1/m6 |
| Theorem 3.5 (sharp Weyl law) | VERIFIED | — |
| Theorem 4.1 (spectral zeta, det, Casimir) | **VERIFIED WITH CORRECTION (false clause)** | "no functional equation" FALSE for every α: ζ_D(2/α−s) = −p^{αs−1}ζ_D(s) (α=2: ζ_D(1−s)=−p^{2s−1}ζ_D(s); ξ=sin(2πs)p^sζ_D(s) has ξ(1−s)=ξ(s)); also v_p(ζ_D(−m))=αm needs αm∈ℤ |
| Theorem 4.3 (finite-level zeros on Re s=1/α) | VERIFIED | — |
| Theorem 4.5 (Green kernel) | VERIFIED | overlaps sibling smxveokvc_m1 (uncited) |
| Theorem 6.1 (profinite Ihara limit) | **GAP OR FALSE** | (i) omits \|u\|_p>1: limit 0; (ii) false for C_p units: p=2, u=ζ3∈Q2(ζ3): Z alternates between (1−ζ3)^{-2} and (1−ζ3²)^{-2}, no limit |
| Theorem 6.2 (cycle Laplacian Newton polygon) | VERIFIED | sign typo in proof lines 219/656/660: 2−z−z^{-1} = +(1−z)(1−z^{-1}), not − |
| Theorem 6.3 (shifted Ihara Newton polygon) | VERIFIED | — |
| Theorem 7.2 (generic first Newton slope) | VERIFIED | — |
| Theorem 7.4 (pole trichotomy) | **GAP OR FALSE** | (i) omits B=1 (αr=1): pole at expansion point, no Taylor series, first slope undefined (witness ℓ=3,p=2,α=1,r=1); (ii) part-3 clause "first slope depends on Eulerian values A_n(B)" is FALSE: for B≡1 mod ℓ, v_ℓ(A_n(B))=v_ℓ(n!) so v_ℓ(a_n)−v_ℓ(a_0)=n(γ−δ), first slope = γ−δ in all three cases (witness ℓ=3,p=7,α=3,r=0: slope 1) |
| Result 1 (sharp p-adic obstructions) | VERIFIED WITH CORRECTION | sign slip: "Newton slopes 2/φ(p^m)" should be −2/φ(p^m) (root valuations +2/φ); "spectrum fills [0,4]" → dense in [0,4]; α∈ℤ for p-adic valuations |
| (supporting) Theorem 1.1(b) line 95 | VERIFIED WITH CORRECTION | S_n f = p^{−n}∫ should be p^{+n}∫ (witness f=1: printed gives p^{−2n}, true 1) |

Non-headline: the only external citation, `results/padic_prime_zeta_note.md`, exists in the companion
project (absent here) — uncheckable, not load-bearing. No dependency cycle.

## B08-01 — consolidated per-item verdicts (11 items)

| item | verdict | issues |
|---|---|---|
| Theorem 1.1 (strain Ward identity) | VERIFIED WITH CORRECTION | definition (1.5) B_ij(z)=(1/V)Σ_k is mis-normalized against (0.3): with the (0.3)-consistent convention the kernel must be (1/N³)Σ = (ε³/V)Σ (m5 I-1); literal §1 identities fail at ε≠1 (witness N=6, ε=0.7: dS/dh11 = −172.410167 vs literal Q11 = +73.425488; corrected −172.410167012) |
| Corollary 1.2 (trace identity) | VERIFIED WITH CORRECTION | inherits (1.5) normalization |
| Corollary 1.3 (Euler/virial) | **VERIFIED WITH CORRECTION / GAP for ε-dependent r** | (1.17c–d) hold only at fixed a=m²−r; otherwise +ε^{2s+1}(dr/dε)⟨Σψ²⟩ is missing (witness N=1, s=1/2, m²=λ=1, r=ε^{-2}, ε=0.5: LHS −0.901257 vs printed RHS +1.730188) |
| Theorem 2.2 (infinite-lattice tail) | VERIFIED | statement should repeat 0<s<1 |
| Theorem 3.1 (free continuum strain response) | VERIFIED WITH CORRECTION | inherits (1.5); continuum limit imported from archived m3 |
| Theorem 3.2 (no local quadratic stress tensor) | VERIFIED | proof line 342 omits the volume term: correct V = b − δ_ij(\|p\|^{2s}+m²)/2 |
| Corollary 3.3 (trace obstruction, s=1) | VERIFIED WITH CORRECTION | line 354 kinetic bilinear symbol is (s−3/2)/2·\|p\|^{2s}, not s\|p\|^{2s}; dimension exclusion contradicted by line 466 (aδ_ij:φ²: has dim 3); 1/16 vs standard 1/8 labels swapped |
| Theorem 4.1 (one-loop covariance, mass counterterm) | VERIFIED WITH CORRECTION | definition (4.2) line 379: 1/V should be ε³; formula itself correct; duplicates archived smy4920nh/m6 Prop 4.6 (uncited; line 6 "no archived theorem is re-proved" false) |
| Corollary 4.2 (first-order response = free) | VERIFIED WITH CORRECTION | needs the h-dependent counterterm r_h=3λC_{ε,h}(0); "finite range" wording vacuous on a finite torus |
| Proposition 4.3 (Ward source pure trace) | VERIFIED | — |
| Proposition 5.1 (integral discretization trace) | VERIFIED WITH CORRECTION | inherits (1.5); subleading (5.6)–(5.7) inherit archived m3's partial Taylor-coefficient proof |
| (supporting) Lemma 2.1(4) | GAP (literal finite-volume reading) | on a fixed torus B_ij is always finite-range and every function of N³ momenta is a trig polynomial |

## What fails — the correction list

**B02-10 (false or missing statements):**
1. Thm 4.1: "no functional equation" → replace by ζ_D(2/α−s)=−p^{αs−1}ζ_D(s) (reflection about 1/α; α=2: s↔1−s).
2. Thm 6.1: add |u|_p>1 → 0; restrict to u∈Q_p or state C_p scope (false for C_p units such as ζ3 at p=2).
3. Thm 7.4: exclude/define B=1 (αr=1); delete "depends on Eulerian values", replace by first slope γ−δ.
4. Result 1 / summary line 33: slope sign (−2/φ(p^m)); "[0,4]" → dense.
5. Thm 1.1(b) line 95: p^{+n}∫; Thm 6.2 proof sign typo; αm∈ℤ domain for (4.4).
6. Census item statements B02_items.tsv idx 10 carry the Thm 4.1 and Thm 7.4 false clauses and the Result 1/summary sign slip.

**B08-01 (definition / scope errors; no false theorem):**
7. (1.5) kernel normalization: 1/V → 1/N³ = ε³/V (or state the convention); affects §1, Thm 3.1, Cor 4.2, Prop 5.1 literally at ε≠1.
8. (4.2) definition: 1/V → ε³.
9. Cor 3.3 line 354: symbol (s−3/2)/2·|p|^{2s}; dimension argument incomplete (line 466).
10. (1.17c–d): "valid for every r_{ε,M}" needs fixed r or the extra term +ε^{2s+1}r′(ε)⟨Σψ²⟩.
11. Thm 3.2 proof: V=b−δ_ij(|p|^{2s}+m²)/2; Cor 4.2: h-dependent counterterm; finite-range wording; Lemma 2.1(4) finite-volume vacuity; line 515 index notation.
12. Census item statement Cor 3.3 repeats the symbol typo.

**Novelty backdrop (m2, search-relative):** B02-10's core (spectrum, boxed heat kernel, Weyl count,
ζ with poles/residue/reflection, finite-level zeros) is already in same-volume B02-02, and in
CCZG (arXiv:1511.02146 Ex. 5.1, Lemma 6.1, Thm 7.5), Karlsson (arXiv:1907.01832 §4.1), Sun
(arXiv:2608.26726v2 Thm 3.1); new-looking: full Mellin expansion + certified Table 1, §6 graph/Ihara
observations, Eulerian lemmas 7.2/7.4. B08-01 overlaps same-swarm m3 (metric-variation kernel,
locality no-go) and m8 (one-loop covariance), archived B09-06 (all-order no-go), archived
smy4920nh/m6 Prop 4.6 (Thm 4.1), and physics prior (Paulos–Rychkov–van Rees–Zan, Rajabpour);
new-looking: §1 lattice Ward/trace identities, Thm 2.2 tail constant K_{3,s}-structure, Cor 4.2,
Prop 4.3.

**Lean (m1):** `B02_lean.lean` (20 declarations) and `B08_lean.lean` (13) compile under Lean 4.33.1
with Mathlib, no `sorry` (5 `native_decide` in the C4 matrix identity); all algebraic cores of
§6–7 / §1 checked; analytic steps not formalized.

---

**Correction pass (27 Dec 2026).** The flagged item statements in `results/census/B02_items.tsv`
(idx 10: Theorem 2.2 convention note, Theorem 4.1 reflection clause, Theorem 6.1
|u|_p>1/C_p scope, Theorem 7.4 B≠1 and γ−δ slope, Result 1 slope sign and density) and
`results/census/B08_items.tsv` (idx 1: Theorem 1.1 kernel normalization, Corollary 1.3 fixed-a
scope, Corollary 3.3 bilinear symbol, Theorem 4.1 c_λ definition) were patched; the before/after
record is `results/funnel_tier1/CORRECTIONS.md`. Counts and classes are unchanged.
`B02_CANDIDATE_NEW_ITEMS.pdf`, `B08_CANDIDATE_NEW_ITEMS.pdf` and `ALL_CANDIDATE_NEW_ITEMS.pdf`
were rebuilt from the patched TSVs.

---

# Second pair — B05-04 and B03-31 (swarm `smy5ku67y`, 27 Dec 2026)

**Swarm:** `smy5ku67y` — 8 members, deepseek/deepseek-v4.1-flash, reasoning max, 200 model calls/member, 360 min; all 8 directions accepted (solved).
**Sources:** read-only copies in `results/funnel_tier1/B05-04/` and `B03-31/` (byte-identical to the companion project; `cmp` and sha256 checked).
**Member reports:** `.ultramath/smy5ku67y/m<k>/report.md` (gitignored).

**Directions.** m1 = B05-04 proofcheck A; m2 = B03-31 proofcheck A; m5 = artifact audit; m7 = assumption budget / circularity (+ statement-drift cross-check); m8 = novelty backdrop; m6 = cross-package consistency; m4 = analytic-rigor audit; m3 = exact finite-dimensional sympy model + full referee report.

**Outcome in one line.** Both packages are sound theorem packages with one false clause each, already reported: **B05-04 Proposition 12** states a false classification (oddness does *not* fix $q(n)=\operatorname{sgn}(n)|n|^m$; the root is not unique; $Q=\pm D^m$ for odd $m$, none local for even $m$ — the title no-go survives); **B03-31 Theorem 6.1 eq. (6.11)** is false at every positive even integer $s$ ($\zeta(-2j)=0$ while $L_{2j}\vartheta(1/2,t)\ne0$ is exponentially small), and its line 551 "leading term $t^{-1/2}$" clause fails when $C_{r/N}(-s)=0$. No wrong constants anywhere. Novelty is weaker than the census `new` label: for B03-31, Thm 1.1, 3.1, 4.1 are prior (Roncal–Stinga 2016; De Nápoli–Stinga 2019; Gay–Sebbar 2024); for B05-04, Thm 6 is the standard Witten-index deformation argument and Props 12–15 are expository.

**Counts.** B05-04: 11 VERIFIED, 3 VERIFIED WITH CORRECTION (Thm 5 notation, Thm 7 scope, Prop 9 hypothesis/wording), 1 GAP OR FALSE (Prop 12 false clause; corrected conclusion true), 0 UNCHECKABLE. B03-31: 10 VERIFIED, 1 VERIFIED WITH CORRECTION (Thm 6.1 (6.11) + line 551), 0 GAP OR FALSE, 0 UNCHECKABLE.

## B05-04 — consolidated per-item verdicts (15 items)

| item | verdict | issues |
|---|---|---|
| Theorem 1 (fractional superalgebra) | VERIFIED | — |
| Theorem 2 (spectrum, parity pairing, Witten index) | VERIFIED | proof text line 113: $R=\mathrm{diag}(1,-1)$ on $\operatorname{span}\{e_n^+,e_n^-\}$, not an exchange (true in basis $\{e_n,e_{-n}\}$); no effect |
| Corollary 3 (equivariant index) | VERIFIED | — |
| Theorem 4 (partition function, high-$T$) | VERIFIED | classical; leading coefficient attributed to archive Part I Thm 3.1(3.10) |
| Theorem 5 (spectral zeta, determinant) | VERIFIED WITH CORRECTION | line 185 eigenvalues $(2\pi n/L)^{2s}$ should be $|2\pi n/L|^{2s}$ (witness $n=-1,L=2\pi,s=1/2$: $-1$ vs $+1$); $\det=L^{2s}$ correct; census states det only |
| Theorem 6 (index rigidity under odd deformations) | VERIFIED | mechanism standard (Witten 1982; Spector hep-th/9408126; Smilga 2112.13397); qualify novelty |
| Theorem 7 ($s=1$ pure gauge; $s\ne1$ not) | VERIFIED WITH CORRECTION | (ii) line 253/census: "for every $s\ne1$" needs $0<|a|\ll1$; witness $a=0$ ($H_{s,0}=H_s$). $c_2(s)=(2^s-2)/(2(2^s-1))$ re-derived exactly (SymPy) and numerically |
| Theorem 8 (odd-cycle finite SUSY) | VERIFIED | $N=3,5,7,9,15,21$ + exact trig checks; $\det'((L_N)^s)=N^{2s}$ |
| Proposition 9 (even-cycle obstruction) | VERIFIED WITH CORRECTION | add $s>0$; statement wording ("no such $Q$ exists with $Q^2$ equal …" restates the hypothesis); census inherits the missing $s>0$ |
| Proposition 10 (differential-order classification) | VERIFIED | proof wording line 341: "not an odd positive integer" |
| Proposition 11 (no fractional derivation) | VERIFIED | proof checks only $Q_1$: add $Q_2(e^{2ix})=i2^s e^{-2ix}\ne2i$ at $f=g=e^{ix}$ |
| Proposition 12 (local odd square root) | **GAP OR FALSE** | false sign/uniqueness clause; corrected classification below; title no-go true |
| Proposition 13 (rotation spin unchanged) | VERIFIED | core operator statement; anyon/Lorentz sentence interpretive |
| Proposition 14 (exchange statistics) | VERIFIED | core; permutation symmetry immediate |
| Proposition 15 (spectral dimension) | VERIFIED | — |

## B03-31 — consolidated per-item verdicts (11 items)

| item | verdict | issues |
|---|---|---|
| Theorem 1.1 (Riesz integral, kernel) | VERIFIED | prior: Roncal–Stinga 2016 (arXiv:1209.6104) Thm 1.5/eq. (1.5); De Nápoli–Stinga 2019 (arXiv:1709.00448) Sec. 3 Hurwitz kernel |
| Theorem 2.1 (dual fractional theta) | VERIFIED | elementary consequence of the multiplier and Poisson summation |
| Corollary 2.2 (Gaussian value) | VERIFIED | class `ext`; cross-ref "(6.4)"→"(6.5)" in report |
| Theorem 3.1 (heat-smoothed theta, Balakrishnan) | VERIFIED | prior: Roncal–Stinga eq. (1.5); De Nápoli–Stinga Sec. 3 |
| Theorem 3.2 (periodized fractional heat kernels) | VERIFIED | (3.8)–(3.9) checked; standard |
| Theorem 3.3 (semigroup on theta) | VERIFIED | (3.11) checked to $10^{-45}$; elementary |
| Theorem 4.1 (Green kernel, polylog) | VERIFIED | prior: De Nápoli–Stinga eq. (2.1),(2.4); Gay–Sebbar 2024 polylog kernel |
| Theorem 4.2 (fractional Laplacian of Poisson kernel) | VERIFIED | multiplier applied to classical $P_r$; De Nápoli–Stinga Sec. 4 |
| Theorem 5.1 (fractional Lambert expansion) | VERIFIED | modest novelty; termwise from Jacobi triple product |
| Theorem 6.1 (Mellin, rational twists, cusps) | VERIFIED WITH CORRECTION | eq. (6.11) false for $s=2,4,6,\dots$; line 551 "leading term $t^{-1/2}$" fails when $C_{r/N}(-s)=0$ (all rational $r/N$ at $s=2j$); (6.3)–(6.10), (6.12) correct; proof of (6.4)/(6.8) only sketched |
| Theorem 7.1 (no scalar $S$-modular weight) | VERIFIED | proof sound from cusp asymptotics |

## What fails — the correction list (second pair)

**B05-04 (false or missing statements):**
1. Prop 12 lines 362–368 (census idx 4): false "oddness fixes $q(n)=\operatorname{sgn}(n)|n|^m$", "for odd $m$, $Q=D^m$", "for even $m$ the unique choice $Q=D_m$". Correct: $q(n)=\sigma_n|n|^m$, $q(-n)=-q(n)$, $\sigma_n=\pm1$ free; local iff $q=\pm x^m$; odd local roots $Q=\pm D^m$ iff $m$ odd; even $m$: none. Witnesses: $m=1$ flip at $\pm2$; $Q=-D$ (local); $m=2$ flip at $\pm1$.
2. Thm 7(ii) line 253 (and Appendix line 518; census idx 4): add $0<|a|\ll1$ ($a=0$ is isospectral).
3. Thm 5 line 185: $|2\pi n/L|^{2s}$ (census already fine).
4. Prop 9 lines 315–321 (census idx 4): add $s>0$, rewrite the redundant "no such $Q$ exists" wording.
5. Thm 2 proof line 113: $R=\operatorname{diag}(1,-1)$ in the $\{e_n^+,e_n^-\}$ basis; Prop 11 proof: add the $Q_2$ check; Prop 10: "odd positive integer"; Prop 12 consequence line 372: keep "translation-invariant".
6. §8 report/script mismatches: line 463 lists $H$-spectrum $2^{2s}$ while the script checks $|\lambda(Q_1)|=2^s$; line 467 says "$<4\times10^{-9}$", code threshold $5\times10^{-3}$; line 465 "$10^{-12}$" vs threshold $10^{-8}$; docstring says scipy, imports none.

**B03-31 (false or missing statements):**
7. Thm 6.1 eq. (6.11) lines 518–523 (census idx 31): false for $s=2,4,6,\dots$; witness $s=2,t=10$: $L_2\vartheta(1/2,10)=-0.717499356656\ldots$ vs RHS $0$; $s=4$: $+476.60415076\ldots$; $s=6$: $-166885.2575\ldots$. Restrict to $s\notin2\mathbb Z_{>0}$ or state the coefficient.
8. Line 551: "leading term is $t^{-1/2}$ with coefficient $C_{r/N}(-s)$" fails when $C_{r/N}(-s)=0$; for every rational $r/N$ and $s=2j$, $C_{r/N}(-2j)=0$ (witness $r/N=1/4,s=2,t=10$: $-25.8146817\ldots$ while the coefficient is 0); true decay then exponential.
9. Proof sketch of (6.4)/(6.8): contour shift, decay and Stirling/zeta bounds only sketched (standard, not false); notation overload $N$; cosmetic.

**Artifacts.** Both scripts rerun deterministically and byte-identically: B05 `verify.py` 143/143, sha256 `748d69bb2f68cbf84551eb9db54de30e680fa739f842e3374af7261c8a441c3b`; B03 `verify.py` 52/52, sha256 `9cdbbcf9dbf1bd96e15c2b7cb5738a9166abc82a73961390f9d4c6c60e6d5679`. Tautology: B05 ≥107/143 checks structural or zero-mode dominated (≈36–50 substantive: 20 cycle det, 7 $c_2$, 5 high-$T$, 2 gauge, 1 weak Leibniz, 1 SymPy); §7 checks weak; no script check for Thm 5, Cor 3, Prop 9, Prop 12, Props 13–15. B03 ≥8/52 vacuous, ~3 weak; no check of (6.11) at even $s$ and no direct check of Thm 7.1.

**Cross-package dictionary (m6).** $H_s^{\mathrm{B05}}=(2\pi)^{-2s}L_{2s}^{\mathrm{B03}}$ under $\theta=2\pi x$; 84/84 crosschecks. All constants agree; no contradiction.

**Novelty backdrop (m8, search-relative; not a priority claim).**
B05-04: the reflection-graded fractional $N=2$ model, exact $a^2$ shift and odd-cycle root/even-cycle obstruction were not found in the searched literature (arXiv metadata/HTML; full text not available). Not new: fractional Dirac operator class (Bernstein 2016; Quan–Uhlmann 2022), Witten-index deformation invariance (Thm 6), higher-derivative supercharges (Andrianov–Ioffe–Spiridonov 1993), Props 4, 5, 10, 11, 13–15.
B03-31: Thm 1.1, 3.1, 4.1 are prior art — cite Roncal–Stinga, Commun. Contemp. Math. 18 (2016) 1550033, arXiv:1209.6104 (Thm 1.5, eq. (1.5)); De Nápoli–Stinga, Contemp. Math. 723 (2019) 167–189, arXiv:1709.00448 (Sec. 2–4); Gay–Sebbar, Quantum Stud. Math. Found. 11 (2024). Thms 2.1, 3.2, 3.3, 4.2 are elementary consequences; a defensible modest-new set is at most {5.1, 6.1, 7.1}. The census `new` class column is a screening label with no literature search and is left unchanged; the downgrade recommendation is recorded here.

**Lean.** Not attempted for this pair.

**Correction pass (second pair, 27 Dec 2026).** `results/census/B05_items.tsv` idx 4 (Theorem 7 scope, Proposition 9 $s>0$/wording, Proposition 12 classification) and `results/census/B03_items.tsv` idx 31 (Theorem 6.1 (6.11) qualifier, $C_{r/N}(-s)\ne0$) were patched; before/after in `results/funnel_tier1/CORRECTIONS.md`. Counts (1237 new / 328 ext / 120 cls / 3 unc) and classes unchanged. `B05_CANDIDATE_NEW_ITEMS.pdf` (17 pp), `B03_CANDIDATE_NEW_ITEMS.pdf` (21 pp) and `ALL_CANDIDATE_NEW_ITEMS.pdf` (186 pp) rebuilt from the patched TSVs.

## All four reports — consolidated summary

| report | items | VERIFIED | VERIFIED WITH CORRECTION | GAP OR FALSE | headline issue |
|---|---|---|---|---|---|
| B02-10 | 13 | 9 | 2 | 2 | Thm 7.4 (missing $B=1$, false "depends on Eulerian values"); Thm 6.1 (false for $C_p$ units, omits $|u|_p>1$) |
| B08-01 | 11 | 3 | 8 (Cor 1.3: VWC/GAP for $\varepsilon$-dependent $r$) | 0 | (1.5) kernel normalization $1/V$ vs $1/N^3$; Cor 3.3 bilinear symbol; Thm 4.1 uncited duplicate |
| B05-04 | 15 | 11 | 3 | 1 | Prop 12 false classification clause (title no-go true); Thm 7(ii) scope |
| B03-31 | 11 | 10 | 1 | 0 | Thm 6.1 eq. (6.11) false at $s=2,4,\dots$; line 551 $C_{r/N}(-s)\ne0$; novelty overstated |

---

# Third pair — B08-15 and B03-30 (swarm `smy5vahgh`, 27 Dec 2026)

**Swarm:** `smy5vahgh` — 8 members, deepseek/deepseek-v4.1-flash, reasoning max, 200 model calls/member, 360 min; all 8 directions accepted (solved).
**Sources:** read-only copies in `results/funnel_tier1/B08-15/` and `B03-30/` (byte-identical to the companion project; sha256 checked).
**Member reports:** `.ultramath/smy5vahgh/m<k>/report.md` (gitignored).

**Directions.** m1 = B08-15 proofcheck A; m2 = B03-30 proofcheck A; m3 = artifact audit; m4 = independent numerical re-derivation; m5 = assumption-budget / circularity audit; m6 = analytic-rigor audit; m7 = repair dossier (corrected theorems + proofs); m8 = novelty backdrop + referee checks.

**Outcome in one line.** B08-15's nine headline statements are all **true**; the only headline defect is a proof gap in Corollary 5.4(2) (the printed proof gives one crossing and $[R_0,\infty)\subset\{\mathcal M<1\}$ but not connectedness), which m7's repair proof R1 closes by proving strict unimodality for $0<s<1$; Corollary 4.4's proof needs the strict inequalities at $R=R_0$, and the non-headline sentence at line 199 is false. B03-30's twelve headline formulas are all true, but **Theorem 5.1 carries a false clause** (the Mellin strip $\operatorname{Re}(z+s)>1$ must also require $\operatorname{Re}z>0$, i.e. $\operatorname{Re}z>\max(0,1-\operatorname{Re}s)$; the census row repeats it), Theorem 3.4's absorption condition has the sign reversed, Corollary 4.3's "special to $s=0$" sentence is false, and Proposition 4.4's nontermination proof is completed. Novelty: B08-15's general $(d,s)$ fractional-lens package is plausibly new (the $d=2,s=2$ endpoint is classical); B03-30 is largely classical or close to Banerjee–Wilkerson 2016/17, Dixit–Kesarwani–Kumar 2022, Dorigoni–Kleinschmidt 2021 — at most modest explicit formulas.

**Counts.** B08-15: 7 VERIFIED, 2 VERIFIED WITH CORRECTION (Cor 4.4 proof endpoint; Cor 5.4 proof gap closed by repair R1), 0 GAP OR FALSE (statements). B03-30: 8 VERIFIED, 3 VERIFIED WITH CORRECTION (Thm 3.4 absorption clause; Cor 4.3 classification sentence; Prop 4.4 proof gap), 1 GAP OR FALSE (Thm 5.1 false Mellin-strip clause; main Hurwitz identity true and corrected).

## B08-15 — consolidated per-item verdicts (9 items)

| item | verdict | issues |
|---|---|---|
| Theorem 2.1 (transport identity) | VERIFIED | Jacobians cancel; direct quadrature to $10^{-80}$; endpoint $p=1$ included |
| Theorem 3.1 (exact centered-ball magnification) | VERIFIED | $(Y^d-X^d)/R^d$; quadrature to $10^{-80}$; $d=2,s=2$ gives $\sqrt{1+4/R^2}$ |
| Corollary 3.2 (annular sources) | VERIFIED | same substitution; quadrature to $10^{-51}$ |
| Theorem 4.1 (small-$R$ expansion) | VERIFIED | $a_1,a_2,a_3$ and $B$ symbolic; coefficient verified |
| Theorem 4.3 (large-$R$ master expansion) | VERIFIED | three regimes, exponent identity $E_+-E_-=(p+1)(p-d)/p$, endpoint $p=1$ |
| Corollary 4.4 (explicit $R_0$) | VERIFIED WITH CORRECTION | statement true; proof writes $R>R_0$ — strict root inequalities give $\mathcal M(R_0)<1$ too; $T>1$ so the max is redundant |
| Proposition 5.2 (strict decay at $s=1$) | VERIFIED | bracket identity, $\phi$, $t_*$; both cases incl. $d=2$ boundary |
| Theorem 5.3 (global magnification $s\ge1$) | VERIFIED | Prop 5.2 + $\partial_p\mathcal M<0$; endpoint $s=d$ |
| Corollary 5.4 (demagnification and minimum, $0<s<1$) | VERIFIED WITH CORRECTION | printed proof of the "open interval" clause is a gap (proof l.465 only gives one IVT crossing and $[R_0,\infty)$; l.496 disclaims uniqueness); repair R1 proves strict unimodality: with $\tau=X/Y$, $F(\tau)$ strictly convex, unique zero $\tau_*$, unique $R_*$, $\{R>0:\mathcal M<1\}=(R_c,\infty)$ |

**Non-headline findings (B08-15).** (i) Report line 199 false: $h(R)=y(R)^d-y(-R)^d$ is odd, so $\mathcal M=h/R^d$ has parity $(-1)^{d-1}$ (odd for even $d$) and a pole of order $d-1$ at $R=0$; witness $d=2,p=1$ gives $\pm\sqrt5$ at $R=\pm1$. Correct: $h$ is odd analytic, $\mathcal M$ is analytic on $(0,\infty)$ with a pole at $0$. (ii) l.26/67/481 overstate or misdescribe `verify.py` (fixed 9-point grid, not "log-spaced"; checks (2.2)–(2.3), not (1.7); does not test the interval claim or $R=R_0$ equality). (iii) Remark 5.5 cites archived Theorem 7 for $d\ge2$; the $d=2$ case is the archived paragraph after Theorem 7/Corollary 8. (iv) §7 item 5 ("does not prove uniqueness") is superseded by R1. No wrong constant or formula found.

## B03-30 — consolidated per-item verdicts (12 items)

| item | verdict | issues |
|---|---|---|
| Theorem 1.1 (Weyl eigenfunctions, semigroup, derivative) | VERIFIED | proof typo l.97: $A-\lvert s\rvert$ should be $A+\lvert s\rvert$ |
| Theorem 2.1 (Mellin transform) | VERIFIED | strip $\operatorname{Re}z>\max(0,1+r-\operatorname{Re}s)$ is correct and sharp |
| Theorem 3.1 (Lambert generic expansion) | VERIFIED | proof wording l.167 wrong for $s\in\mathbb Z_{\le0}$ (cancellation gives residue $0$); formula verified at $s=0,-1,-2$ |
| Theorem 3.2 (resonance $s=m\ge1$) | VERIFIED | triple-pole constants exact; proof sign typo l.219 ($-m+k$ should be $m-k$) |
| Theorem 3.4 (generalized $L_r$) | VERIFIED WITH CORRECTION | absorption condition reversed (l.244): should be $\operatorname{Re}(1-s)<-N$ or $\operatorname{Re}(1+r-s)<-N$; witness $r=1,s=-2,N=1$: first term $-t^{-3}\ne O(t)$ |
| Theorem 4.1 (modular Eisenstein reciprocity) | VERIFIED | classical |
| Theorem 4.2 (quasimodular $E_2$ reciprocity) | VERIFIED | classical |
| Corollary 4.3 (termination at $s=0$) | VERIFIED WITH CORRECTION | $s=0$ statement true; the closing sentence "special … to $s=0$" is false: holds for every integer $s\le0$ with odd $r$ (witness $r=3,s=-1$: $4\pi^4/(15t^5)+O(e^{-4\pi^2/t})$) |
| Proposition 4.4 (failure of finite termination) | VERIFIED WITH CORRECTION | statement true; proof checked only $k=0,1,2$; completed: every coefficient $\zeta(\frac12-k)\zeta(-\frac52-k)$ is nonzero (half-integer arguments, no zeros except negative even integers) |
| Theorem 5.1 (Hurwitz representation + Mellin) | **GAP OR FALSE** | finite Hurwitz identity true; the Mellin strip clause $\operatorname{Re}(z+s)>1$ is false: convergence needs $\operatorname{Re}z>\max(0,1-\operatorname{Re}s)$. Witnesses: $m=2,\omega=-1,s=5/2,z=-1/2$ ($\operatorname{Re}(z+s)=2>1$, $D(5/2,-1)=-0.63956\ldots\ne0$, integral diverges); $s=3/2,z=-1/4$; $s=5,z=-1/2$; $s=2,z=-1/2$ |
| Theorem 5.2 (root-of-unity radial asymptotics) | VERIFIED | $C_0=1/m$, $C_1$ correct; proof should state initial contour $c>\max(0,1-\operatorname{Re}s)$ |
| Corollary 5.3 ($\omega=-1$) | VERIFIED | — |

**Other B03-30 findings.** l.42 "$L_{2k-1}$ is $E_{2k}$" wrong (correct relation $E_{2k}=1-\frac{4k}{B_{2k}}L_{2k-1}$); l.49 wrong cross-refs (Thm 4.2, Prop 4.4); l.31/40 divergent-sum and "uniformly" wording; l.253 $\zeta(-k)^2$ missing $1/\pi^2$; sources.md l.18 Laurent typo, l.25 DLMF §27.2 wrong (modular forms are Ch. 23), Flajolet–Gourdon–Dumas (not Sedgewick), BFOR citation wrong (background only); §6 "every displayed constant" overstatement. No wrong residue or constant in any headline formula.

## What fails — the correction list (third pair)

**B08-15 (proof-level; statements true):**
1. Cor 5.4(2): printed proof gap; add repair proof R1 (strict unimodality for $0<s<1$: $\sigma(\tau)=F(\tau)/(\tau-1)$ strictly increasing, unique $\tau_*$, $\mathcal M'$ changes sign once at $R_*$, $\{R>0:\mathcal M<1\}=(R_c,\infty)$). Statement unchanged.
2. Cor 4.4: add strict inequalities at $R=R_0$ ($Y-R=Y^{-p}<R^{-p}$, $X>(R+1)^{-1/p}\ge2^{-1/p}R^{-1/p}$); $T>1$. Statement unchanged.
3. Line 199: replace the false parity/analyticity sentence by the correct statement ($h$ odd analytic; $\mathcal M=h/R^d$ has parity $(-1)^{d-1}$, pole of order $d-1$ at $0$).
4. Minor: l.26, l.67, l.481 wording; l.467 citation; §7(5) superseded.

**B03-30:**
5. Thm 5.1 l.396–401 (and census idx 30 Theorem 5.1): replace the strip by $\operatorname{Re}z>\max(0,1-\operatorname{Re}s)$ (equivalently $\operatorname{Re}z>0$ and $\operatorname{Re}(z+s)>1$).
6. Thm 3.4 l.244: replace "$\operatorname{Re}(s-1)$ or $\operatorname{Re}(s-1-r)$ is below $-N$" by "$\operatorname{Re}(1-s)<-N$ or $\operatorname{Re}(1+r-s)<-N$".
7. Cor 4.3 l.343: replace the false "special to $s=0$" sentence by the correct statement (truncation for every integer $s\le0$ with odd $r$; at negative $s$ it is a derivative $D^nL_{2k-1}$).
8. Prop 4.4 l.358–361: replace the three-coefficient argument by the all-$k$ nonvanishing argument.
9. Minor: l.42, l.49, l.31, l.40, l.97, l.167, l.219, l.253, sources.md l.18/25, Thm 5.2 contour.

**Artifacts.** Both scripts rerun deterministically and byte-identically: B08-15 `verify.py` sha256 `a5c64eb6ea0bbfda27d8b532e7f51de3473764331dab4592c85a4959dea5c2d4` (17 `OK` lines); B03-30 `verify.py` sha256 `e5e0be75c50fa891961f6693e58e8cdc08972eeb1098e3cc30df8c2eb366d2d9` (76 PASS). Neither is tautological (mutation tests fail at the expected checks); coverage gaps: B08-15 does not test the interval clause or $R=R_0$; B03-30 does not test the strip clause, $m\ge3$ resonances, $m\ge4$ twisted asymptotics. Independent checks by m4/m5/m7/m8 (quadrature to $10^{-51}$–$10^{-81}$; direct series to $10^{-30}$–$10^{-60}$) fill the gaps.

**Novelty backdrop (m8, search-relative; not a priority claim).**
B08-15: the general $(d,s)$ fractional-lens transport identity, ball/annulus formula, both asymptotics, explicit $R_0$ bound and $s=1$ global-sign threshold were not found in the literature searched; the $d=2,s=2$ specialization is classical extended-source lensing (Witt–Mao 1994; Gould 1994). B03-30: main ingredients classical or close to prior work — Banerjee–Wilkerson arXiv:1602.01085 (Lambert series near $q=1$), Dixit–Kesarwani–Kumar arXiv:2012.12064, Dorigoni–Kleinschmidt arXiv:2001.11035 (root-of-unity and fractional-derivative Lambert expansions, closest for Thm 5.2/Cor 5.3); the $s\ne0$ fractional packaging, the explicit resonance formula (Thm 3.2), Prop 4.4 and Thm 5.2 are at most modest candidate-new. Census `new` class column kept (screening label).

**Census statement check.** B08-15 idx 15: all nine census statements true; no statement change needed. B03-30 idx 30: only Theorem 5.1 needed a statement change (strip clause).

**Correction pass (third pair, 27 Dec 2026).** `results/census/B03_items.tsv` idx 30, Theorem 5.1: replaced "where Re(z+s)>1" by "for Re z>max(0,1−Re s)". No other census statement changed. Counts (1237 new / 328 ext / 120 cls / 3 unc) and classes unchanged. `B03_CANDIDATE_NEW_ITEMS.pdf` (21 pp) and `ALL_CANDIDATE_NEW_ITEMS.pdf` (186 pp) rebuilt from the patched TSV.

## All six reports — consolidated summary

| report | items | VERIFIED | VERIFIED WITH CORRECTION | GAP OR FALSE | headline issue |
|---|---|---|---|---|---|
| B02-10 | 13 | 9 | 2 | 2 | Thm 7.4 (missing $B=1$, false "depends on Eulerian values"); Thm 6.1 (false for $C_p$ units, omits $|u|_p>1$) |
| B08-01 | 11 | 3 | 8 (Cor 1.3: VWC/GAP for $\varepsilon$-dependent $r$) | 0 | (1.5) kernel normalization $1/V$ vs $1/N^3$; Cor 3.3 bilinear symbol; Thm 4.1 uncited duplicate |
| B05-04 | 15 | 11 | 3 | 1 | Prop 12 false classification clause (title no-go true); Thm 7(ii) scope |
| B03-31 | 11 | 10 | 1 | 0 | Thm 6.1 eq. (6.11) false at $s=2,4,\dots$; line 551 $C_{r/N}(-s)\ne0$; novelty overstated |
| B08-15 | 9 | 7 | 2 | 0 | Cor 5.4(2) proof gap (statement true, repair R1); line 199 false non-headline sentence |
| B03-30 | 12 | 8 | 3 | 1 | Thm 5.1 Mellin-strip clause false; Thm 3.4 absorption sign; Cor 4.3 "special to $s=0$" false; novelty overstated |

Totals over the six proofchecked reports: **71 headline items — 48 VERIFIED, 19 VERIFIED WITH CORRECTION, 4 GAP OR FALSE.**


---

## Priority audit (27 Dec 2026) — swarms `smy5xgr3z` and `smy5yqlr5`

All 31 statements of `NEW_THEOREMS.pdf` were audited for priority against primary sources
(arXiv, zbMATH, Crossref, OpenAlex/OpenCitations, INSPIRE, DLMF). Consolidated, search-relative
statuses: **2 PRIOR** (B03-30 T3.2, P4.4 — Zhang arXiv:1901.01109 Cor. 4 Eq. (2.21), Cor. 6
Eq. (2.25); also Dorigoni–Kleinschmidt arXiv:2001.11035 Eq. (3.7)), **6 KNOWN VARIANT**
(B05-04 T6; B02-10 T3.3; B08-01 T1.1, T2.2; B08-15 T2.1, T3.1), **22 ELEMENTARY**, and
**1 NOT FOUND** (B08-15 Cor 5.4). Only the last remains a candidate new statement. Full
per-statement table, sources and the wording changes applied to `NEW_THEOREMS.pdf` and
`NEW_CANDIDATES.md` are in `results/funnel_tier1/PRIORITY_AUDIT.md`.

Trimmed list: `results/funnel_tier1/NEW_THEOREMS_TRIMMED.pdf` (5 pp) keeps only the single
candidate-new item, B08-15 Corollary 5.4; the complete 31-item record remains
`NEW_THEOREMS.pdf` (29 pp). The B03-30 replacement swarm `smy5yqlr5` submitted and was
accepted (T3.2 PRIOR, P4.4 PRIOR, T5.2 ELEMENTARY, confirming the draft); the audit is
complete and the final count is 1 candidate-new item.
