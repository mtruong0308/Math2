# Consolidated verdict — fourteen-package re-verification (OP-3, OP-2, OP-4, PDE-3, DG-3, DG-6, REL-2, DG-5, RH-1, RH-4, REL-1, GR-2, DG-4, GR-3)

**Compiled:** 27 Dec 2026, ~01:10 UTC. **Swarm:** `smy53ocph` (8 members, `deepseek/deepseek-v4.1-flash`,
reasoning effort max, 200 model calls per member; ended solved, 8 accepted).

**Bottom line.** All fourteen packages: **VERIFIED** — thirteen **VERIFIED WITH CORRECTION** and one
(**RH-4**) **VERIFIED**. No numbered theorem, proposition, lemma or corollary is false as stated; no
counterexample to a numbered statement was found; every defect is a local proof-text, wording,
cross-reference, numerical-reporting or file-name slip; every slip with mathematical content has been
applied. The headlines and sharp constants all stand.

**Scope.** These are the fourteen remaining candidate theorem packages of the 26-candidate dossier of
the companion project `p-46c6b8f0e0c343cdae67c8c4dd7fd61a`. The other twelve were covered by
`VERDICT.md` (QM-2, OP-1, PDE-1) and `VERDICT-nine-packages.md` (QM-1, PDE-2, GR-1, REL-4, DG-1,
DG-2, RH-2, RH-3, REL-3).

**Packaging.** For each package `results/proofcheck/<PKG>/` holds `source_report.md`,
`references_source.md`, the source scripts and outputs (`source_*`), the earlier swarm's
`verification_report.md`, `references_verification.md`, its `verify_*.py` and
`verification_output.txt`. 114 files, byte-identical to the copies in the companion project's
`.ultramath` directories at packaging time (27 Dec 2026, ~00:18 UTC). The companion originals remain
untouched.

**The round.** One swarm, `smy53ocph`: seven members took two packages each (d1–d7) and one ran a
cross-package computational-reproducibility audit (d8).

| direction | member | packages |
|---|---|---|
| d1 | m3 | OP-3, DG-3 |
| d2 | m7 | OP-2, REL-2 |
| d3 | m8 | RH-1, RH-4 |
| d4 | m1 | DG-4, GR-3 |
| d5 | m5 | PDE-3, DG-6 |
| d6 | m6 | OP-4, DG-5 |
| d7 | m2 | REL-1, GR-2 |
| d8 | m4 | reproducibility audit, all 14 packages |

All 8 submissions were read against the source files and accepted. One first rejection: m4's report
initially quoted "fine Nyström grid" numbers for an OP-4 check that were not in its saved log (the
saved script printed coarse-grid values > 1 with a false "(<=1)" tag); it added the fine-grid run to
`audit/op4_audit.py` and its log, marked the coarse grid as discarded, and was accepted.

**Applied corrections.** 65 anchored edits across the fourteen `source_report.md` files, one
application, in three saved scripts `.scratch/apply_corr14.py`, `.scratch/apply_corr14b.py`,
`.scratch/apply_corr14c.py` (each asserts a unique match for every anchor; all matched at first
run). The result is `results/proofcheck/corrections-14.diff`:

- 14 files, 54 hunks, +87/−80, 602 lines, 56,916 bytes;
- regenerated from the pre-edit backups `.scratch/proofcheck_orig14/<PKG>__source_report.md`
  (never from the pass scripts), and verified by `patch -p1` against those backups: it reproduces
  the current fourteen files byte-for-byte.

**Computational reproducibility (d8).** All 15 shipped source scripts (REL-1 has two) and all 14
prior `verify_*.py` scripts were rerun from copies with rc=0: 14/15 source outputs are
byte-identical to the shipped `source_*output*.txt` (PDE-3 differs only in its elapsed-time line);
10/14 prior outputs are byte-identical (the other four differ only in timing lines or the original
scipy warning path). Independent audit scripts were written for all 14 packages (`audit/`,
`audit_logs/` under `.ultramath/smy53ocph/m4/`) and re-test every headline formula from the
definitions. The coordinator independently compared the run outputs against the shipped outputs and
re-checked the two remaining slips it reports.

## Table

| Package | Member | Verdict | Accepted corrections (line refs are to the pre-edit `source_report.md`) | Leftovers (not applied) |
|---|---|---|---|---|
| OP-3 | m3 | VERIFIED WITH CORRECTION | L459/620 false operator-norm convergence claim → strong convergence + ‖A_N‖→‖T_α‖=2^α (witness f_N=z^{N−1}); L622 eigenvector family → φ_r=(2r+1)π/(2N+1), same eigenvalues 4cos²(kπ/(2N+1)); L450–456 Poisson limit → P[|F_α|²](w)→|F_α(−1)|²=4^α; L656–659 α_0 notation → 0≤α≤1, M=2 | L150 boundary-zero justification wording; L595 density step; L173 log-integrability wording |
| OP-2 | m7 | VERIFIED WITH CORRECTION | Thm 4.1 proof rewritten over L¹ (g=I^{α−1}f∈L¹ by Tonelli; α=2 endpoint: kernel {0}); L545 "unaffected at the quoted precision" | — |
| OP-4 | m6 | VERIFIED WITH CORRECTION | Prop. 7 L526/547/551: sign of K_C from (2.5) → |K_C|, |R_C f_C| (norms unchanged); Lemma 4 proof L347 false lower bound φ'(r)≥c a^{p−1}(r−a) for p<1 → split at r=2a, c_p=min_{1≤u≤2}(u^p−1)/(u−1) | — |
| PDE-3 | m5 | VERIFIED WITH CORRECTION | four wrong equation refs: L24, 42, 123 → (4.5), L124 → (4.6); "spectral gap" for μ_1(λ) → principal eigenvalue (L43, 658, 679, 685, 751); gap μ_2−μ_1>0 stated | L721 "coefficients of smooth functions" wording |
| DG-3 | m3 | VERIFIED WITH CORRECTION | Lemma 2.1 proof L96: t x_v≤e_u(v) → ≥ | L404 informal operator-norm wording |
| DG-6 | m5 | VERIFIED WITH CORRECTION | L547 "every ε≠0" → 0<|ε|≤1; K(d)≤d^{−2} globally (sinh(d/2)≥d/2) added at L307; L117 "Hamiltonian geodesic" → minimizing constant-speed geodesic; L85 γ_T on [0,T] | σ/d notation clash L294–306 |
| REL-2 | m7 | VERIFIED WITH CORRECTION | Prop. 4.3 proof: full-support argument added (interval I, P(Z(t)∈I)≥m_I P(u_1<E(t)≤u_2)>0); Remark 4.4 convention c=κ=1 | source-script tail truncation (s=10^6; 0.12% at x=50) left as is |
| DG-5 | m6 | VERIFIED WITH CORRECTION | L53 "Lemma 3" → local estimate in the proof of Theorem 3; L214 boundary trace fixed at 1/2 (a shift c diverges like c ε^{−α}/α); L411 finite parts: first 0, third +L^{−α}/α; L426–430 residual cap O(ε^{1−α})→0 | — |
| RH-1 | m8 | VERIFIED WITH CORRECTION | L637 false bullet: integer integration does not preserve real-rootedness (p=(x−1)(x−2)(x−4)(x−5)); L71 "for |z|<1" → near 0; L125 "inside |z|<1 … or at z=1" → in |z|≤1/boundary; L291/382 N∈ℕ; L531 T>0 | — |
| RH-4 | m8 | VERIFIED | minor textual only: L129 O_ε→O_{α,ε}; L153–155 −1<α<0; L243–244 direction wording; L426 "n with Λ(n)≠0" | eq. (8.10) "α<0" wording L777; θ=0 endpoint note in Thm 6.1 proof |
| REL-1 | m2 | VERIFIED WITH CORRECTION | L237 E_α'(z)=α^{−1}E_{α,α}(z) (extra n removed); L384–385 ρ'<0 needs ρ_0>0; L575 §4.1 argument via Lemma 2.2(3) | L429 dt_U notation; L547 implicit ρ_0>0; Prop. 5.1 ρ_0=0 degenerate |
| GR-2 | m2 | VERIFIED WITH CORRECTION | Cor. 5.4 (L421/423): smooth → continuous (smooth when σ is smooth); L229/L548 numerical range → [1.0×10^{−54}, 8.9×10^{−28}] | Remark 5.5 implicit hypotheses; references_source.md "Corollary 6.2" |
| DG-4 | m1 | VERIFIED WITH CORRECTION | (0.2) diagonal caveat; Thm 2(3) smoothness via heat-kernel parametrix; Thm 2(2) heat-kernel derivation; Thm 3(2) critical-rectifiability detail; Thm 4(1) "(5.7) at integer s" removed; Thm 4(3) s≠3/2 → s≠1; Thm 4(2) Abel-sense wording; Prop. 5(1) Taylor split at |ℓ|≤|v|^{−1}; Open point 1 boundary s=(n+1)/2 open; L4/338 file names source_verification.py | Cor. 1 Bernstein/Markov compression; HK5 prefix L39 |
| GR-3 | m1 | VERIFIED WITH CORRECTION | (2.22) inf over D_T={f∈L²: ∫(T−s)^{α−1}|f|<∞} not L²; stationary-point argument added to Thm 5 proof; Thm 6(6) dust-only wording + matching B(Q/T)²=V_0ρ_{m0}; §3 script names source_verify.py/source_verification_output.txt; Thm 2 static-subinterval sentence | §1.2 L103 remark |

## Per-package detail and sources

Reports: `.ultramath/smy53ocph/<member>/report.md`; audit scripts and logs under `.ultramath/smy53ocph/m4/`.

### OP-3 — m3 (d1), VERIFIED WITH CORRECTION
All numbered results (Theorem 2.1, Remark 2.2, Theorem 2.3, Corollary 2.4, Proposition 2.5,
Theorem 3.1, Proposition 4.1, Lemma 4.2, Theorem 4.3, Corollary 4.4, Theorem 5.1) and their
constants and thresholds are correct. Corrections: (1) the unnumbered claim that the finite
sections converge in operator norm (L459, L620) is false — A_N has finite rank while T_α is not
compact; the test f_N=z^{N−1} gives P_N T_α P_N f_N=z^{N−1}, so
‖(T_α−P_N T_α P_N)f_N‖_2≥|c_1^{(α)}|=α (the text now says strong convergence and
‖A_N‖→‖T_α‖=2^α); (2) the eigenvector family in the proof of (4.13) is φ_r=(2r+1)π/(2N+1)
(the printed kπ/(2N+1) fails the last-row condition; eigenvalue list unchanged after k=N−r);
(3) the Poisson-integral limit at L450–456 is P[|F_α|²](w)→|F_α(−1)|²=4^α as w→−1 radially
(the printed →|F_α(w)|² is false; it is the Poisson extension); (4) the α_0 notation slip at
L656–659 (take 0≤α≤1, M=2). New numerical evidence: argument-principle zero counts to 10^{−42}…10^{−65},
trace formula, finite-section norms, Poisson integral.

### OP-2 — m7 (d2), VERIFIED WITH CORRECTION
All numbered statements are true: trace identities, the α=3/2 L² threshold, the α=2 reality
threshold, the α=1 trace-class limit. Corrections: (1) the proof of Theorem 4.1 opened with
f∈L² and concluded the L¹ algebraic kernel — now rewritten over L¹ (g=I^{α−1}f∈L¹ by Tonelli,
I¹g=I^α f=ct, hence g=c a.e., and f=c f_α), with the α=2 endpoint (L¹ kernel {0}) stated;
(2) the L545 caveat now says the α=1.7 pair is unaffected "at the quoted precision".
New numerical evidence: Nyström traces and determinants, zeros at 90 digits (α=1.2,1.5,1.7,1.9,1.95),
adjoint kernel (4.6) tested to 2.6×10^{−15}.

### OP-4 — m6 (d6), VERIFIED WITH CORRECTION
The theorem statements, constants, uniform-in-η asymptotics, empty spectrum, closedness,
pseudospectral consequence, numerical range and scaling are correct. Corrections: (1) the proof of
Proposition 7 treated the real resolvent kernel K_C as positive (L526, 546–547, 551–556); from
(2.5), K_C(ξ,t)=−(1/γ)e^{−[C(ξ−t)+F_p(ξ)−F_p(t)]/γ}≤0, so the text now uses |K_C| and
|R_C f_C|; all norms and (4.6) are unchanged; (2) the Lemma 4 proof's bound
φ'(r)≥c a^{p−1}(r−a) for r≥a (L347) is false for 0<p<1 (p=1/2, γ=1, a=1 gives ratio
1/(√r+1)→0) and is replaced by the split at r=2a with
c_p=min_{1≤u≤2}(u^p−1)/(u−1)>0; the estimate (3.7) survives.

### PDE-3 — m5 (d5), VERIFIED WITH CORRECTION
No mathematical error in any theorem or proof step. Corrections: four wrong equation references
(L24, 42, 123 should cite (4.5); L124 should cite (4.6)); "spectral gap" was used for the principal
eigenvalue μ_1(λ) at L43, 658, 679, 685, 751 — renamed to principal eigenvalue (and the gap
μ_2−μ_1>0 stated at L685).

### DG-3 — m3 (d1), VERIFIED WITH CORRECTION
All numbered theorems, the sharp cycle constants and the open-point integers are correct. One sign
slip: Lemma 2.1 proof L96, t x_v≤e_u(v) should be t x_v≥e_u(v) (lines 98/100 already use the
correct direction).

### DG-6 — m5 (d5), VERIFIED WITH CORRECTION
The sharp αp=1 collapse, Morrey/chain-metric theorems, existence, exact constant-speed and
concentration formulas, and regional non-stationarity are correct. Corrections: (1) the
non-uniqueness note's "for every ε≠0" is false — from |z(1−z)−w(1−w)|=|z−w||1−z−w| the domination
requires |ε|≤1; restricted to 0<|ε|≤1; (2) the derivation at L331–332 used K(d)≤d^{−2} for d≥1,
now stated globally since sinh(d/2)≥d/2; (3) "Hamiltonian geodesic segment" → minimizing
constant-speed geodesic segment (L117); (4) γ_T defined on [0,T] (L85).

### REL-2 — m7 (d2), VERIFIED WITH CORRECTION
All numbered statements are true, including full support of Z(t). Corrections: (1) Proposition 4.3
stated supp Z(t)=ℝ but its proof only gave unbounded support; a full-support argument is added
(fix an interval I, take u_2>u_1>0 with cu_1>|x_0|+δ; P(Z(t)∈I)≥m_I P(u_1<E(t)≤u_2)>0);
(2) Remark 4.4 now states the dimensionless convention c=κ=1. The source script's s=10^6
truncation (0.12% at x=50) is a numerical artefact, no formula change.

### DG-5 — m6 (d6), VERIFIED WITH CORRECTION
All numbered statements (Theorems 1, 3, 7, 8, 10; Prop. 4; Cor. 2, 5, 9; Lemma 6) are correct.
Corrections: (1) L53's "Lemma 3" does not exist — replaced by the local estimate in the proof of
Theorem 3; (2) L214: the boundary trace is fixed to χ|_{∂E}=1/2 (a change by c shifts the inner
integral by c∫_{M∖B_ε^g(x)}K_α, which diverges like c ε^{−α}/α); (3) L411: the finite parts are 0
(first) and +L^{−α}/α (third), giving 2L^{−α}/α; (4) L426–430: for finite ε the branch switch on
the cap ρ_0≤ε leaves O(ε^{1−α})→0.

### RH-1 — m8 (d3), VERIFIED WITH CORRECTION
All numbered results (Prop. 2.2, 2.3, 2.5, 7.1; Thm. 2.4, 3.2, 4.1, 5.1, 6.2; Cor. 3.3, 4.2, 4.3,
7.2; Counterexamples 5.2, 8.1; Lemma 6.1) are correct. Corrections: (1) the §8 bullet (L637) that
integer integration preserves real-rootedness is false — p=(x−1)(x−2)(x−4)(x−5) has antiderivatives
with critical values C+218/15, C+196/15, C+272/15, C+50/3, so real-rootedness would need
C≥−218/15 and C≤−50/3 at once; (2) L71 domain wording; (3) L125 "inside |z|<1 … or at z=1";
(4) N∈ℕ at L291/382; (5) T>0 at L531.

### RH-4 — m8 (d3), VERIFIED
Every numbered statement and proof step is correct; only textual slips were fixed: O_ε→O_{α,ε}
(L129), the range −1<α<0 (L153–155), the direction wording (L243–244), and "n with Λ(n)≠0"
(L426).

### REL-1 — m2 (d7), VERIFIED WITH CORRECTION
All numbered results, signs, constants and thresholds are correct. Corrections: (1) Lemma 2.1 proof
L237: E_α'(z)=α^{−1}E_{α,α}(z) (the displayed sum had an extra factor n); (2) (3.7) needs
ρ_0>0 for ρ'<0 (at ρ_0=0, ρ≡0); (3) §4.1 L575 now uses the Lemma 2.2(3) argument.

### GR-2 — m2 (d7), VERIFIED WITH CORRECTION
All main theorems (Prop. 2.2, Lemma 3.1, Prop. 3.2, Thm. 4.1, Thm. 5.1, Cor. 5.2, Thm. 5.3,
Thm. 6.1, §7) and constants are correct. Corrections: (1) Cor. 5.4 overstated regularity — local
boundedness gives a finite positive continuous u, not smooth; counterexample σ=1_{|y|<1} at s=1/2
gives u(r)=J(r)/(πr) with u∈C but u′∼(1/π)log|r−1|→−∞ at r=1; text now says continuous (smooth
when σ is smooth); (2) the PV range quoted at L229/L548 is [1.0×10^{−54}, 8.9×10^{−28}], not
10^{−52}–10^{−27}.

### DG-4 — m1 (d4), VERIFIED WITH CORRECTION
All numbered theorems, propositions and corollaries are true with correct constants. Corrections:
(1) (0.2) diagonal caveat; (2) an added heat-kernel-parametrix proof of the smoothness of Q_s
in Thm 2(3); (3) an added direct heat-kernel derivation of the critical log constant in Thm 2(2);
(4) an added sentence for the critical rectifiability case in Thm 3(2); (5) removed the false
"(5.7) at integer s" in Thm 4(1); (6) typo s≠3/2 → s≠1 in Thm 4(3); (7) Abel-sense wording for
f_s″ in Thm 4(2); (8) the Taylor split at |ℓ|≤|v|^{−1} in Prop. 5(1) (the remainder series needs
s>(n+4)/2, e.g. n=1, s=2 gives Σ1=∞); (9) Open point 1 boundary s=(n+1)/2 declared open;
(10) file names source_verification.py/source_verification_output.txt (L4, L338).

### GR-3 — m1 (d4), VERIFIED WITH CORRECTION
All numbered conclusions and constants are correct. Corrections: (1) (2.22) is now an infimum over
the dense domain D_T={f∈L²(0,T):∫_0^T(T−s)^{α−1}|f(s)|ds<∞}, since g_T∉L² for α≤1/2;
(2) the stationary-point argument is added to the Thm 5 proof; (3) Thm 6(6) now says dust-only
(Λ=0) and records the matching B(Q/T)²=V_0ρ_{m0}; (4) §3 script names source_verify.py /
source_verification_output.txt; (5) the Thm 2 proof's static-subinterval sentence is added.

## Leftovers (deliberately not applied)

- OP-3: L150 boundary-zero justification wording; L595 density step; L173 log-integrability wording.
- PDE-3: L721 "coefficients of smooth functions" wording.
- DG-3: L404 informal "operator-norm convergence on all grid data" wording.
- DG-6: σ/d notation clash at L294–306.
- REL-2: the source script's s=10^6 tail truncation (0.12% at x=50) — no text change.
- RH-4: eq. (8.10) "(α<0, |γ|→∞)" wording (L777); θ=0 endpoint note in Thm 6.1's proof.
- REL-1: L429 dt_U=x⁰ notation; L547 implicit ρ_0>0; Prop. 5.1 ρ_0=0 degenerate reading.
- GR-2: Remark 5.5 implicit hypotheses; references_source.md "Corollary 6.2".
- DG-4: Cor. 1 Bernstein/Markov compression; HK5 prefix at L39.
- GR-3: §1.2 L103 remark.

None of these is a wrong formula, constant or hypothesis.
