# ERRATUM / CORRECTION NOTE — Priority audits: NOT FOUND items (full statements and proofs)

**Status:** working erratum (27 Dec 2026). Applies to `results/census/NOT_FOUND_ITEMS.pdf` (82 pp., 32 items, commit `9136d12`),
which reproduces, for each of the 32 NOT FOUND items of priority-audit waves 1–16, the statement and proof of the source report
as recorded. **The PDF itself has not been changed.** The corrections below come from the independent proofcheck wave 17
(swarm `smy6br5yk`, 8 members; results `results/census/PROOFCHECK_WAVE17_RESULTS.md`, commit `428a6b7`) and from its
cross-check wave 17B (swarm `smy6cyq4v`; positions 8, 16, 24, 32; worklist `results/census/PROOFCHECK_WAVE17B_TARGETS.md`).

Wave 17 verdicts on the 32 items: **23 VERIFIED, 8 VERIFIED WITH CORRECTION, 1 REFUTED, 0 GAP**. Wave 17B re-checked positions
8, 16, 24, 32: it confirms the statements and adds corrections for positions 8 and 16 (and none for 32); on position 24
(B05-30-Theorem) both members reported VERIFIED WITH CORRECTION; the wave-17B cross-check is complete (results:
`results/census/PROOFCHECK_WAVE17B_RESULTS.md`).

## Summary table

| pos | ID | tier | wave 17 | wave 17B | correction needed |
|---:|---|:---:|---|---|---|
| 26 | `B03-14-Theorem4.3` | C | **REFUTED** | — | Theorem 4.3(2) and Theorem 4.2 false as stated; explicit 28-zero counterexample; gap in Lemma 3.2 line 330 |
| 2 | `B12-13-Theorem3.3` | A | VERIFIED WITH CORRECTION | — | missing factor 4 in line 529; constant 3/4 → 3 (or 2); (3.13)/(3.14) constants; Lemma 3.1 bound |
| 6 | `DG-III-T5.1` | A | VERIFIED WITH CORRECTION | — | line 152 / Lemma 2.2: kernel coupling is not zero; (2.7) on ker⊥ plus k=0 entry via L_0 ψ = −E e_0 |
| 7 | `B06-26-Maintheorem` | A | VERIFIED WITH CORRECTION | — | line 70 exponent (a/b)^{d/α+d/2}; line 391 boundary case via archived E_0>κ bound; line 308 2^a |
| 15 | `B03-7-Theorem1.1` | B | VERIFIED WITH CORRECTION | — | Lemma 5.1 quantifier K_0 = K_0(y) (uniform on compact sets); Lemma 3.1 mean argument |
| 24 | `B05-30-Theorem` | B | VERIFIED WITH CORRECTION | m5, m6 VWC | lines 376–384: replace Beurling–Deny/Fukushima Harnack claim; Lemma 5.1(3) zero-Dirichlet mismatch; m5 adds C1–C6 (Lemma 2.1(3) regularity, a.e. wording, Kato vs Markov, G₀ kernel, kernel-bound Harnack repair, local SMP) |
| 25 | `B12-9-Theorem3.4` | B | VERIFIED WITH CORRECTION | — | (3.10) cocycle identity has γ↔δ swapped (RHS is r_{δγ}); one-swap repair; proof lines 493–496 |
| 27 | `B04-29-Theorem2.2` | C | VERIFIED WITH CORRECTION | — | line 187 tail sign minus; line 253 1/q ≤ 2k/n |
| 31 | `B10-34-Theorem5` | C | VERIFIED WITH CORRECTION | — | Lemma 4 ratio (yq^α;q)_∞/(y;q)_∞; Lemma 5 error bound C_α(1/m+ε+1/(m t_m)) |
| 8 | `FR-VI-T3.1` | A | VERIFIED | VWC (m1; m2 VERIFIED) | multiplicity wording at α=1; line 579 ≤ π/2; indentation at λ=0 |
| 16 | `B08-37-Theorem1` | B | VERIFIED | VWC (m4, m3) | Lemma 2.2 line 255 C_1 depends on n; Remark 3.2 needs b≠1, sin πa sin πc > 0 |
| 32 | `B01-16-Theorem4.1` | C | VERIFIED | VERIFIED (m7, m8) | none (minor: line 138 e^{−c/u} → e^{−c/(2u)}; Def 4.0 domain wording) |

---

## 1. REFUTED

### `B03-14-Theorem4.3` — pos 26, tier C, wave 7, rank 46 (wave 17 member m2)

**Statement.** With (𝒱_{c,q}) the resonance condition (E) ∨ (O), Theorem 4.3 claims: (1) if (𝒱_{c,q}) holds, an admissible
off-critical quartet has λ_Z(c+qn) > 0 for all large n; (2) if (𝒱_{c,q}) fails, every symmetric zero model of Li type with
λ_Z(c+qn) ≥ 0 eventually has all zeros on Re s = 1/2.

**Counterexample (verified independently in wave 17 and re-checked in this session).** Take
q = 16/5, Φ = arccos(3/4), c = 16Φ/(5π), a = 1/10, θ₁ = 5π/16, θ₂ = 15π/16, and
𝒵 = 3·Q(θ₁,a) + 4·Q(θ₂,a) (28 zeros, all off Re s = 1/2 and inside the strip). Then:

- (E) fails: the only integer 1 ≤ k < q/2 = 1.6 is k = 1, and cos(2πc/q) = cos 2Φ = 2(3/4)² − 1 = 1/8 > 0;
- (O) fails: the odd integers < q = 3.2 are 1, 3, and cos Φ = 3/4, cos 3Φ = −9/16 are both nonzero;
- yet λ_𝒵(c+qn) = 28 > 0 for all n ≥ 0, because α_n θ₁ = Φ + nπ, α_n θ₂ = 3Φ + 3nπ and 3 cos Φ + 4 cos 3Φ = 0.

**Where the proof breaks.** Lemma 3.2, line 330 identifies a frequency-class (weighted, possibly proper sub-multiset) sum
with the unweighted D(q,c₀;φ) of Lemma 3.1; here C_χ = 3e^{iΦ} + 4e^{3iΦ} = 2i√7 is purely imaginary and F vanishes
identically on H = {(±1,…,±1)}. **Theorem 4.3(2) and Theorem 4.2 are false as stated**; part 1 (Theorem 2.2) and Lemma 3.1
appear correct. A revised monograph must mark this item as refuted or restrict it.

---

## 2. VERIFIED WITH CORRECTION (wave 17, 8 items)

### `B12-13-Theorem3.3` — pos 2, tier A (m2)

(3.12) constant 3/4 is false (missing factor 4 at line 529: |2^{2z+2s−r} π^{2z+2s−r−2}| = 4(2π)^{−2K+2s−r−1}); corrected
constant 3 (or 2 with the sharper sine bound). Explicit numerical failure of (3.12): K = 10, s = −1/2, r = 1/5, t = 4 gives
|R|/t^{9.5} = 2.45949·10⁻¹⁰ vs RHS 2.29280·10⁻¹⁰ (ratio 1.0727). (3.13) proof arithmetic wrong (C_* = 20 works; line 582
integral 4√(2πC) not 4√C); (3.14) constant corrected to 30/20 (or 60/40 with proved C_* = 20); (3.15) true. Lemma 3.1 bound on
|arg w| < π is false (|w^{−z}| = |w|^{−c_K} e^{y arg w}); the θ = 0 case is valid and (3.9) follows from (3.10).

### `DG-III-T5.1` — pos 6, tier A (m6)

Theorem 5.1 statement true: μ₀ = 2α−1, μ₁ = 0, μ_m = −[(m−1)(m+1)^{2α}+(m+1)(m−1)^{2α}]/(2m) (m ≥ 2), μ_m(α;R) = R^{−2α}μ_m(α).
Proof-text correction at line 152 (and Lemma 2.2): exact preservation of the zero eigenvalue does not make Lemma 2.2's
hypothesis (no first-order coupling out of the kernel) automatic, since E e₀ = −h''/2 and E_{0,±m} = m²/4 ≠ 0 for h = cos mθ.
What is true and sufficient: (2.7) for k,n ≠ 0 (Daleckii–Krein on ker⊥, kernel exactly zero) plus the k = 0 entry via
L₀ψ = −E e₀: ⟨e₀, f(L_ε)e_n⟩ = −ε⟨ψ, f(L₀)e_n⟩ + O(ε²) = ε q_α(0,n) E_{0n} + O(ε²) (confirmed numerically: d/dε of the
e₀-coefficient = −1/2 for m = 1, and μ₁ = 0).

### `B06-26-Maintheorem` — pos 7, tier A (m7)

True; proof complete after local text fixes: line 70 exponent should be (a/b)^{d/α+d/2}; line 391 parenthetical alternative
insufficient — use the archived E₀ > κ bound (swarm_smy530777_m1, Thm 2(A), (5.5)) for N_α(E−ε) = 0 when E−ε ≤ κ;
line 308, 2 should be 2^a, absorbed in the constant.

### `B03-7-Theorem1.1` — pos 15, tier B (m7)

True; Lemma 5.1 quantifier needs correction: K₀ must depend on y (uniformly on compact y-sets), not be independent of y;
the theorem statement and proof are then valid. Lemma 3.1's mean argument needs the standard almost-periodic nonnegative
zero-mean justification.

### `B05-30-Theorem` — pos 24, tier B (m8)

Statement true. Lemma 2.1 (M_β > 0, ∂_s M > 0, ∂_r∂_s M < 0, strict cross negativity for disjointly supported nonnegative u,v)
and Proposition 3.1 (Markov/Kato Q(|q|) ≤ Q(q), Q(q,q⁻) ≥ Q(q⁻) ≥ 0) verified; density extension to X_α and nonnegativity test
v = q⁻ are rigorous; numerical exact-Galerkin checks pass. **Correction at lines 376–384:** the claim that
Beurling–Deny/Fukushima theory yields a Harnack inequality for irreducible (nonlocal) Dirichlet forms is overstated, and
Lemma 5.1(3) is stated for zero-Dirichlet u ∈ X_{α,0} whereas q_{γ,Q}(T) = Q ≠ 0; replace by the standard strong maximum
principle for nonnegative weak solutions of the fractional Sturm–Liouville equation L_α q + γ q = 0 on (0,T) (or positivity
improving of the resolvent plus the local Harnack/strong maximum principle on K ⋐ (0,T)). No constant/sign/quantifier error.
**Wave-17B cross-check, m5 (VERIFIED WITH CORRECTION).** Statement true, no counterexample; §1–§4 re-verified with symbolic/numerical checks (check_symbolic.py all pass; check.py: kernel signs, cross term B = −5.65·10⁻² < 0, Kato inequalities, Galerkin solutions positive for α ∈ {0.55,0.70,0.85}, γ ∈ {0.1,1,10}). Six explicit proof-text corrections refining the above:

- **C1** (line 133): Lemma 2.1(3) needs a regularity hypothesis — u, v ∈ C¹([0,T]) (or AC with u′, v′ ∈ L^∞), not arbitrary nonnegative disjointly supported functions.
- **C1b** (lines 194–220): touching component intervals (b = c) need the integrability justification |u ∂_r∂_s M| ≤ C (b−s)(r−s)^{2β−3}, locally integrable since 2β−1 > −1.
- **C2** (line 244): “away from the finitely many zeros of q” → distributional/a.e. statement (q′ bounded makes the double integral absolutely convergent).
- **C3** (lines 352, 376): Q(|u|) ≤ Q(u) is the positivity-preserving/Kato property, not the full Markov property; unit contraction needs a proof (Beurling–Deny from ∂_r∂_s M < 0) or must be weakened.
- **C4** (line 352): G₀ is the full-operator inverse, not the Dirichlet inverse; irreducibility is correctly given at lines 376–378 (delete/replace the “G₀ > 0 ⇒ irreducible” sentence).
- **C5** (lines 352, 382): irreducibility alone does not give Harnack for nonlocal forms; add an absolute-continuity/kernel-bound hypothesis or cite the fractional-Laplacian strong maximum principle using −∂_s∂_r M_β(s,r) ≍ c_β |s−r|^{−1−2α} > 0 on compacts.
- **C6** (line 382): apply the strong maximum principle locally on (0,T) to the continuous weakly (L_α + γ)-harmonic q ∈ X_α; q ≡ 0 is excluded by q(T) = Q > 0.

**Wave-17B cross-check, m6 (VERIFIED WITH CORRECTION).** Independent Jacobi–Galerkin solver and falsification sweep confirm the statement (no counterexample; strict positivity on α ∈ [0.51,0.99], γ ∈ [0.1,100]) and the main correction (lines 352, 380–382: Lemma 5.1(3) is stated only for zero Dirichlet endpoints while q(T) = Q > 0; replace by the interior/nonlocal strong maximum principle via the Beurling–Deny jump measure from Lemma 2.1(3); remove the Harnack claim). Minor additions: line 347 “equivalently” (G_D and R_γ positivity preserving proved separately), line 352 delete the “G₀ strictly positive ⇒ irreducible” inference (irreducibility already at lines 376–378), lines 294–298/374 record Q_α(q,q⁻) ≥ Q_α(q⁻) for all q ∈ X_α, line 211 the boundary term vanishes because ∂_s M_β(s,T) = 0, missing archived verify.py/verify_output.txt, lines 133/244 regularity and a.e. wording. With m5 and m6 the wave-17B cross-check of this item is complete.

### `B12-9-Theorem3.4` — pos 25, tier B (m1)

Parts 1–4, integral (3.4), C^m threshold, real-analyticity at s = 0, r_T = 0 verified; (3.4) matches definition (0.1)
numerically to 10⁻¹³–10⁻¹⁵. **But the displayed cocycle identity (3.10) is false as written under the standard action:** its
RHS equals r_{δγ}(x), not r_{γδ}(x). Counterexample: χ₄, γ = (1 1; 64 65), δ = (1 0; 64 1), x = 1, s = 1:
r_{γδ} = −249586.81 − 19496.16i vs RHS = −3731.48 − 137.16i (= r_{δγ}); the corrected RHS r_δ(x) +
conj(χ_Sh(δ))(c_δ x + d_δ)^{−κ} r_γ(δx) equals r_{γδ} to 6·10⁻³⁶. Corrected identity:
r_{γδ}(x;s) = r_δ(x;s) + conj(χ_Sh(δ))(c_δ x + d_δ)^{−κ} r_γ(δx;s); also fix proof lines 493–496. A strictly literal reading
of the "Moreover" clause alone would be REFUTED; the correction is a one-swap repair and all numbered assertions are true.

### `B04-29-Theorem2.2` — pos 27, tier C (m3)

Theorem true and proof complete after two proof-text corrections: line 187 tail sign must be minus,
1+L_K = Σ_{k≤K} (μ(k) log k/k)(χ(k/K)−1) − Σ_{k>K} μ(k) log k/k; line 253, 1/q ≤ k/n should be 1/q ≤ 2k/n (q = ⌊n/k⌋).
PNT estimates, Lemma 3.2 formula (3.10), Möbius identity (3.12), W_n identities/bound and the density/duality argument checked.

### `B10-34-Theorem5` — pos 31, tier C (m7)

True. Lemma 4 index mismatch: with y = e^{−ε(m+1)} the ratio is (yq^α;q)_∞/(y;q)_∞, obtained by subtracting s = 0 from
s = α (not s = 1 from s = 1+α); Lemma 5 relative error bound should be C_α(1/m + ε + 1/(m t_m)) = o(1) for θ > 1/2, not
ε/M + ε. Conclusion unchanged.

---

## 3. Wave-17B cross-check refinements (positions 8, 16, 32; position 24 pending)

### `FR-VI-T3.1` — pos 8, tier A (wave 17: VERIFIED, m8; wave 17B: m1 VERIFIED WITH CORRECTION, m2 VERIFIED)

Theorem 3.1 is true and its constants are correct. Corrections (proof text; no constant or hypothesis change):

1. **Multiplicity wording (lines 320, 641; also summary line 30).** "Exactly two zeros in Re λ > 0" must read "exactly two zeros
   counted with multiplicity". At α = 1, a = 1, b = 2, ϰ = (√2−1)² = 3−2√2 ∈ (0, ϰ_c(1)), ϰ_c(1) = 1:
   𝒢(λ;ϰ) = λ² + (ϰ−1)λ + ϰ = (λ − (√2−1))², a double positive zero (one zero of multiplicity two).
2. **Line 579 endpoint inequality.** "|αθ| ≤ απ/2 < π/2" fails at α = 1; replace by |αθ| ≤ απ/2 ≤ π/2 < π.
3. **Analyticity at λ = 0 (lines 521–522, 552).** For 0 < α < 1, λ^α has a branch point at λ = 0: 𝒢 is analytic on Re λ > 0
   and continuous on the closed right half-disk, not analytic at 0. Indent the contour around 0 by a small semicircle inside
   Re λ > 0; 𝒢(0;ϰ) = ϰ ≠ 0 so the change of argument on the arc → 0 (routine detail, not a gap).

Minor: line 494 "if a ≥ b all terms in (3.20) are positive" — at a = b the term (a−b)y vanishes (wording only, m2);
line 273 "𝒢 = 0 ⟺ ℱ = 0" should be read on Re λ ≥ 0 \ {0}.

### `B08-37-Theorem1` — pos 16, tier B (wave 17: VERIFIED, m8; wave 17B: m4 and m3, both VERIFIED WITH CORRECTION)

Statement, 6-row table and both corollaries are true; no counterexample. Proof-text repairs:

1. **Lemma 2.2, line 255.** The constants C₀, C₁ are independent of ε but **not of n**: C₁ = C₁(n) depends on n and the chosen
   separation of s₁,…,s_n (min gap ≤ |J|/(n−1)). The proof fixes n first and then sends ε ↓ 0, so the conclusion is unchanged.
2. **Remark 3.2, lines 373–375.** "Off the curve a+c = 2b, the Schur complement changes sign" needs b ≠ 1 and
   sin(πa) sin(πc) > 0. Counterexamples: (a,b,c) = (0.5,1.2,1.5) (Schur complement < 0 for all s though a+c−2b = −0.4 ≠ 0)
   and (0.5,1,0.5) (b = 1, N(s) ⪰ 0, not indefinite). Remark 3.2 is not used in the proof of Theorem 1.
3. Editorial: line 6 calls the boundary-symbol classification "Proposition 2"; its actual label is Proposition 3.1.
   Wave-17 caveat: Lemma 2.1(3) text slip "M_β(s,T) = 0" for "∂_s M_β(s,T) = 0"; the uniform O(1) needs a compact
   subinterval of J (stated).

### `B01-16-Theorem4.1` — pos 32, tier C (wave 17: VERIFIED, m8; wave 17B: m7 and m8, both VERIFIED)

No correction. Minor text points: line 138 e^{−c/u} should be e^{−c/(2u)} (auxiliary Lemma 2.1(b)); Definition 4.0's x^κ is
defined for x > 0 while (4.2) quantifies x ∈ ℚ \ {0}.

---

## 4. How to apply this to the monograph

- `results/census/NOT_FOUND_ITEMS.pdf` / `.tex` and its generator (`.scratch/trim/make_notfound_full_pdf.py` with
  `.scratch/trim/nf_full_spec.py`) are unchanged. The monograph reproduces the source reports; rather than silently rewriting
  the quoted report text, the clean route is an **Erratum appendix** in the monograph carrying this note, plus a footnote on the
  affected items pointing to it (and marking `B03-14-Theorem4.3` as refuted).
- Full member reports and evidence: `.ultramath/smy6br5yk/m{1..8}/` (wave 17: `report.md`, `verdicts.tsv`, scripts) and
  `.ultramath/smy6cyq4v/m{1..4,7,8}/` (wave 17B); consolidated verdict tables in
  `results/census/PROOFCHECK_WAVE17_RESULTS.md`.
- Pending: wave-17B reports on `B05-30-Theorem` (m5, m6). Add their outcome to §2 before freezing the erratum.
