# Paper A — proof and citation audit

Audit of `results/tex/signature-mod8.tex` (PDF `results/signature-mod8.pdf`),
carried out 17 December 2026 against the synthesis
(`results/reality-open-problem-7-synthesis.md`) and the primary sources.

Status codes:

- **P** — complete proof in the draft text.
- **S** — proof sketch in the text, with the missing/cited ingredient named.
- **X** — external theorem cited, no proof in the text.
- **R** — proved only in an accepted report / the synthesis (not reproduced in the draft).
- **C** — certificate-only: exact finite computation in the repository, no proof in the text.
- **D** — definition or bookkeeping.

## 1. Statement-by-statement status

| Item | Statement | Status | Notes / source |
|---|---|---|---|
| Def. 2.1 | finite metric group, Gauss sum, $c(A,q)$ | D | — |
| Prop. 2.2 | block values $c(C_r(t)),c(E_r),c(F_r),c(O(p,k,u))$ | C | 114 explicit block matrices; exact Gauss sums (synthesis §3.1, m4) |
| Prop. 2.3 | parity law $c\equiv\rank_2(A)\pmod2$ | R/C | follows from block values; no proof written |
| §2.1 | Witt group $W_\pt(2)$, $W_{\mathrm{bil}}$, $\ker F$, Adams twists, tensor with lattice | R | synthesis §12.3 (accepted m1); structural + computations |
| Thm. 3.1 (C1) | existence + Milgram congruence | X | Milgram 1974; Wall 1963; Nikulin 1980 Thm 1.10.1; Zhu 2025 |
| Thm. 3.2 (C2) | stable functor $F:\Met\to\Herm_\C[E_8^{-1}]$ | X/R | Wall 1972; monoidality/compatibility from synthesis §3.3 (m3/m6), not proved in draft |
| Thm. 3.3 (C3) | condensation = even overlattice, $\sigma$ preserved | X/R | standard (Nikulin Prop. 1.4.1); proof omitted in draft |
| §3 caveat | strict-functor impossibility | S | one-line argument; positive-definite rank-8 metabolic examples are C |
| Prop. 3.4 (N) | order-12 class: $c=0$, Witt order 4, $A_1^2\oplus E_6$ | C | synthesis §3.6 (m4 exact) |
| Thm. 4.1 | exact $s_{\min}\in\{r_0,r_0+8\}$ | S | lower bound + Nikulin sufficiency (BSV Thm 3.5); boundary bit defined |
| block values | $s_{\min}$ of blocks | C/R | synthesis §13.1 (m6/m3) |
| Thm. 4.2 | signature spectrum, gap $g$, distribution | R | synthesis §13.1 (m6 Thm 3) |
| Prop. 4.3 | cyclic submonoids | R | synthesis §13.1 (m6 Thm 5) |
| census | 523 classes, 33 boundary-obstructed, 93 of rank $\le4$ | C | scripts; note 260+99+14+150 = 523, the extra orders 49,121,125 need wording check |
| Thm. 5.1 (O1) | no additive integer lift | P | full matrix argument in text; uses the block-value computation $c(x)=2$, $c(y)=6$ (C) |
| Prop. 5.2 (O2) | anti-isometry dichotomy | S/X | uses Milgram + Nikulin uniqueness/surjectivity; no detailed proof |
| §5.2 examples | minimal $c=4$ examples $F_1$, $(\Z_3^2,(x^2+y^2)/3)$, $(\Z/2)^4$ | C | synthesis §3.5 |
| §5.3 | block re-decompositions shift by 8 | C | explicit isometries, synthesis §3.5 |
| Thm. 6.1 | carry cocycle, range, defect decomposition, order 8, non-descent | R | synthesis §13.2 (m3/m6); part 1 formal; examples/census C |
| Thm. 6.2 | closed formula for $\tau$, locality, examples | R | synthesis §14.1–14.2 (m1/m2/m3); census C |
| normalisation | $q_{s_{\min}}$, $o(A,B)$, census | R/C | synthesis §14.1 |
| Thm. 7.1 | quotient forms $\widetilde q_k$, $\tau_{2^k}=|A[2^k]|\tau(\widetilde q_k)$ | R | synthesis §12.2 (m3 Thm 1.4) |
| block formulas | $\sigma_k$ of blocks | C | 426 exact cyclotomic checks |
| Q2 obstructions | infinite values, condensation failure, anti-isometry, additivity, order-12 | C/R | explicit examples, synthesis §12.2 |
| completeness | $102$ classes, $35$ collision groups, $76$ pairs | C | finite census; general statement is a conjecture |
| Thm. 8.1 (Q3) | no reading lifts all forms | S | literal reading asserted; trace via Jacobowitz block theorem (X) and table (C); even, $\Z/4$, odd readings C/R |
| Thm. 9.1 (q5crit) | criterion $B^\perp$ real | R | synthesis §12.1 (m7 Thm 1) |
| Thm. 9.2 (q5witt) | failure of Witt cancellation, explicit isometry | C/R | explicit generator images listed but not checked in text |
| Thm. 9.3 (q5min) | minimal order 128, four types, two ambient classes | C/R | exhaustive search over 351 classes; hand reduction mentioned, not written |
| Thm. 9.4 (q5lagr) | Lagrangian criterion, minimal order 16 | R/C | criterion from synthesis §12.1; minimum by search |
| Thm. 9.5 (q5lat) | lattice translation | R | synthesis §12.1 (m7 Thm 6.1) |

## 2. Counts

Numbered environments in the draft: 1 definition, 5 propositions, 15 theorems,
1 conjecture-free block list. Of these:

- complete proof in text: **1** (Theorem 5.1, O1);
- proof sketch in text: **4** (s_min, O2, strict-functor caveat, Q3);
- external citation only: **3** (C1, C2, C3; C2 partly R);
- proved only in accepted reports/synthesis: **9** (Witt group, sigspec, cyclic,
  carry, tau, quot, q5crit, q5lagr, q5lat);
- certificate-only (with or without report): **10+** (blocks, parity, N, $s_{\min}$
  block values, censuses, Q2 block formulas, q5witt, q5min, Q3 subclaims).

So the draft is currently a synthesis-style exposition: one complete in-text proof,
a few sketches, and the rest stated with citations or certificates. Before submission,
each **R** and **C** item needs either a proof sketch in the text or an explicit
appendix reference; the **C** items need a clear "computer-assisted" statement.

## 3. Citation audit

Verified online (arXiv/DOI/publisher pages):

- Milgram, *Surgery with coefficients*, Ann. of Math. **100** (1974) 194–248 — correct.
- Wall, *Quadratic forms on finite groups, and related topics*, Topology **2** (1963)
  281–298 — correct (DOI 10.1016/0040-9383(63)90012-0).
- Wall 1972: the draft cited *On the classification of Hermitian forms. II. Semisimple
  rings*, Invent. Math. **18** (1972) 119–141. The stable-lattice statement is Wall,
  *Quadratic forms on finite groups*, Bull. London Math. Soc. **4** (1972) 156–160
  (DOI 10.1112/blms/4.2.156). **Corrected in the draft.**
- Nikulin, Izv. Akad. Nauk SSSR Ser. Mat. **43** (1979) 111–177; English transl.
  Math. USSR Izv. **14** (1980) 103–167 — standard reference (not re-fetched).
- Zhu, arXiv:2512.15334 — verified: *Quadratic Gauss sums over $\Z^n/c\Z^n$: explicit
  formulas, a duality theorem, and applications to Weil representations and cubic
  hypersurfaces over $\F_p$*, Xiao-Jie Zhu, 17 Dec 2025. Draft year **2024 → 2025**
  corrected and `\cite{Zhu}` added.
- Brandhorst–Sonel–Veniani, arXiv:2003.08914, *Idoneal genera and K3 surfaces covering
  an Enriques surface* — verified (v7, 2025), Theorems 3.5, 3.6.
- Brandhorst–Hofmann–Manthe, arXiv:2104.12529, *Generation of local unitary groups*,
  J. Algebra **609** (2022) 484–513 — verified. Draft bibitem lacked S. Manthe and the
  title; **corrected**.
- Geiko–Moore, arXiv:2209.04519, *When does a three-dimensional Chern–Simons–Witten
  theory have a time reversal symmetry?* — verified.
- Jacobowitz, *Hermitian forms over local fields*, Amer. J. Math. **84** (1962)
  441–465 — verified.

Internal references `[synthesis]`, `[reality]`, `[kreinqc]`: resolved — all three
working-document citations and bibitems were removed; formerly cited statements are
restated self-containedly in Appendix A (see §10).

## 4. Errors and fixes applied during the audit

1. Abstract said positive definite realisations exist "in every rank at least
   $s_{\min}$" — false (rank must satisfy $r\equiv c\pmod8$). Fixed to
   "$r\ge s_{\min}(A,q)$ with $r\equiv c(A,q)\pmod8$".
2. Theorem 4.1 said "$s_{\min}\in\{\ell,\ell+8\}$ modulo 8" — meaningless as written.
   Fixed to "$s_{\min}\equiv c\pmod8$ and $\ell(A)\le s_{\min}\le\ell(A)+8$".
3. $s_{\min}(C_r(5))$ list omitted the exception $C_1(5)\cong C_1(1)$ with
   $s_{\min}=1$; added.
4. Wall 1972 citation corrected (see above); Zhu year corrected; BH authors/title added;
   `\cite` keys added at the points where authors were named in text.
5. §10 sentence claiming the listed structural theorems are independent of all
   computations was too strong; rewritten to separate structural proofs from the
   certificate-dependent statements (blocks, censuses, Q3 tables, q5witt isometry,
   minimality statements, Q2 block formulas).

## 5. Remaining gaps (before submission)

- Turn the **R** items into in-text proof sketches (or appendix proofs): carry/tau,
  quotient forms (Q2), q5 criterion, q5 Lagrange criterion, lattice translation,
  signature spectrum, cyclic submonoids, Witt-group statements.
- Supply proofs or explicit "computer-assisted" labels for the **C** items; in
  particular Proposition 2.2 (block values) is a one-page Gauss-sum computation and
  should be proved in text.
- Prove Theorem 3.2 (C2) packaging carefully (monoidality, $F(A,-q)=\overline{F(A,q)}$,
  condensation compatibility) and Theorem 3.3 (C3) (standard but should be written).
- Fix the census wording (whether orders 49, 121, 125 are included in 523).
- Define the bilinear blocks $A_r(u)$ used in §2.1 (only $C,E,F,O$ are defined).
- Resolve the internal-reference format: append the synthesis or replace by published
  sources.


## 6. Second pass (same day): gaps closed

After the first audit the following were added to `signature-mod8.tex`:

- **Definition of the bilinear blocks** `A_r(u)`, `E_r`, `F_r` in §2.1, and correction of
  the sentence "each other block is metabolic": `A_r(u)` with `r` odd is equal to `A_1`
  in `W_bil`, not zero (the proof sketch now gives the Lagrangians).
- **Proof of Proposition 2.2 by Gauss sums** (new `proof` environment): explicit
  unnormalised higher Gauss sums for `C_r(t)`, `E_r`, `F_r` at every `2^ell`, and the
  classical odd-prime evaluation `G(u;p^{2m})=p^m`, `G(u;p^{2m+1})=p^mG(u;p)`,
  `G(u;p)=(u/p) eps_p sqrt(p)`; the four cases of `c(O(p,k,u))` are read off.
- **Proof of the parity law** from the block values (one line).
- **Proof sketches for the nine R-items:** Witt group structure and forgetful map;
  signature spectrum (Nikulin criterion A/B/C); cyclic submonoids (boundary-bit check);
  carry cocycle (subadditivity, defect decomposition, order 8, non-coboundary, examples);
  defect tau (substitution of r_0 and boundary bit); quotient forms (vanishing,
  well-definedness, non-degeneracy, fibre sum); q5 criterion (orthogonal splitting);
  Lagrangian criterion (cocycle and quadratic equations, cyclic odd case, minimal order
  16); lattice translation (Nikulin uniqueness/surjectivity).
- **Correction of the quotient-form identity:** the draft (following the synthesis)
  wrote `tau_{2^k}(q)=|A[2^k]| tau(q_tilde_k)` with normalised `tau`; the correct
  normalised identity has the factor `sqrt(|A_tilde_k|)`:
  `tau_{2^k}(q)=|A[2^k]| sqrt(|A_tilde_k|) tau(q_tilde_k)`. The phase statement
  `c(A_tilde_k,q_tilde_k)=sigma_k` is unchanged.

Status after the second pass: Proposition 2.2, the parity law, and Theorem O1 have
complete proofs in the text; the nine R-items now each have a proof sketch in the text
(with the detailed finite checks still in the accepted reports); the certificate-only
items are unchanged and remain listed in §1.

## 7. Third pass: appendix, internal references, overfull boxes

Changes made in response to the request to restructure the appendix and the internal
references:

- **New Appendix A, "Statements cited from the working notes"** (paper now 17 pp, was
  12 pp; all labels resolve, no undefined references):
  - A.1 block table (114 matrices: 30 C, 6 E, 6 F, 72 U; ADE realisations), the
    order-12 class, the 523-class census (Table 1: 260+99+14+150; 33
    boundary-obstructed; tau 412/111), orders 49/121/125, order 256, extended orders,
    gap and carry distributions, the 93-class low-rank check;
  - A.2 Q2: the block formulas of §7 are now proved from Proposition 2.2 by evaluating
    the unnormalised Gauss sums there at level k; 426 exact checks; the 102-class
    completeness census (35 groups, 76 pairs);
  - A.3 Q3 trace table (Table 2) and lift counts (2 of 9 at order 4; 5 of 30 at
    order 16, with the list);
  - A.4 Q5 explicit isometry check for Theorem 9.2 (target = B_2 ⊕ C' in coordinates
    C_1(1)⊕C_2(7)⊕C_1(3)⊕C_3(1); q'(Te_i) = q(e_i) = (1/4, 7/8, 1/4, 3/16) and
    vanishing cross polar terms; value distribution witness N_C(3/16)=2,
    N_C(13/16)=0), and the minimality searches (351 classes; order-16 Lagrangian
    with |Aut(E_2)| = 96, |Anti(E_2)| = 4, image of order 2 in S_3);
  - A.5 script index (Table 3: 22 scripts with paths under .ultramath/).
- **Internal references:** intro now calls [reality] a companion note and [synthesis]
  the working notes, and states that every statement quoted from them is restated in
  Appendix A and every finite computation recorded in Appendix A.5. Removed the two
  "(as cited in \cite{synthesis})" clauses (BH, Jacobowitz); annotated the three
  companion/working notes in the bibliography as cited for provenance only.
- **§10** rewritten as a summary pointing to the appendices; it no longer says "the
  s_min census: 523 classes of order ≤32" (incorrect: 523 = 260 + 99 + 14 + 150, the
  orders 49, 121, 125 being additional and order 256 separate).
- **Overfull boxes fixed** (previously 4, at lines 163, 383, 426, 719): Proposition 2.2
  display merged into a single cases environment; s_min block values split into two
  displays; cyclic-submonoid display split; "Even reading" item reworded. `grep
  Overfull signature-mod8.log` is empty.
- Added a Keywords line after the abstract; no MSC codes or affiliation added.
- Rebuilt with `latexmk -g -pdf -interaction=nonstopmode -halt-on-error`, copied
  `signature-mod8.pdf` to `results/signature-mod8.pdf`, `cmp` identical (17 pp).


## 8. Diagrams added

Four TikZ diagrams were added to `signature-mod8.tex` (paper now 19 pp):

- **Figure 1 (signature clock, §2, after the parity law):** the eight residue classes
  mod 8 around a circle with their ADE root-lattice representatives
  ($A_1,A_2,A_3,D_4,D_5,E_6,E_7,E_8\mapsto 1,\dots,7,0$).
- **Figure 2 (condensation square, §3, after Theorem C3):** $L\subset M=\pi^{-1}(K)
  \subset L^\vee$ over $(A_L,q_L)\to(K^\perp/K,q)$, with $\disc$ the vertical maps and
  the caption recording $\disc(M)\cong K^\perp/K$ and $\sigma(M)=\sigma(L)$.
- **Figure 3 (signature spectrum, §4, after Theorem 4.2):** the $(t_+,t_-)$-plane for
  $\ell=4$, $c=0$: the shaded forbidden triangle $t_++t_-<4$, the filled allowed
  lattice points with $t_+-t_-\equiv0\pmod8$, and the boundary point $(2,2)$ as an open
  circle governed by the boundary bit (sign $(-1)^{t_-}$).
- **Figure 4 (decision tree, end of §6):** the $s_{\min}$/$\tau$ decision tree
  (adapted from the synthesis Figure 2): $r_0>\ell$ versus $r_0=\ell$, then the
  boundary bit $\varepsilon^+_\ell(A)$, with the closed formula in the bottom box.

Preamble additions: `\usepackage{tikz}`, `\usetikzlibrary{arrows.meta,positioning,calc}`.
The text now points to each figure. Also corrected Proposition N's ``$\tau=1$'' to
``Gauss sum $\tau(q)=1$'' (the symbol $\tau$ is the defect in §6). Rebuilt with
latexmk; 0 overfull boxes, no undefined references; `results/signature-mod8.pdf`
copied and `cmp`-verified (19 pp).

## 9. Supplementary material packaging

- Created `results/paperA-supplement/` (205 files, 3.7 MB) with `README.md`,
  collecting the certificate scripts, outputs and explicit data for Appendix A:
  `smxplacod/m4` (block table, censuses), `smxplacod/m3` (block signs),
  `smxpui859/m1` (Witt group), `smxpui859/m3` (Q2), `smxpui859/m7` (Q5),
  `smxpsqsdi/m1,m6,m3` (Q3), `smxpx42rt/m3` ($s_{\min}$/carry), `smxq24e5t/m1,m7`
  ($\tau$ census).  Packaged also as `results/paperA-supplement.zip` (743 KB).
- Appendix A was retitled “Computer-assisted certificates” (label `app:imported`
  unchanged); its introductory paragraph and the §10 sentence now point to the
  supplementary directory, and the script-index path base was changed from
  `.ultramath/` to `paperA-supplement/`.
- Rebuilt: 19 pp, 0 overfull boxes, no undefined references; canonical
  `results/signature-mod8.pdf` `cmp`-verified.


## 10. Removal of internal working-document citations

- Removed all citations and bibitems `kreinqc`, `reality`, `synthesis` from
  `signature-mod8.tex`; the bibliography now contains only published references
  (Milgram, Wall, Nikulin, Zhu, BSV, BH, Geiko–Moore, Jacobowitz).
- Rewrote the affected sentences self-containedly: abstract closing sentence, the
  Krein-space motivation in the introduction, the “Open Problem 7 / Q1 / Q2–Q5”
  provenance paragraph, the appendix introduction, the twist-criterion and
  non-pointed/categorical open-problem items, and the “accepted reports” wording in
  §10; the splitting open problem no longer refers to a companion paper.
- Rebuilt: 19 pp, 0 overfull boxes, no undefined references; canonical
  `results/signature-mod8.pdf` `cmp`-verified.

## 11. Strengthened sketches: C2 monoidality, C3 overlattice, boundary-bit sign

- **Theorem C2 (stable functor) proof sketch added** after the statement: defines
  $F(A,q)=[V(L(A,q))]$ in the localisation at $E_8,E_8(-1),U$; well-definedness via
  Wall's stable classification by discriminant form and signature mod 8;
  monoidality from $L(A)\oplus L(B)$ realising $A\oplus B$; duality
  $F(A,-q)=\overline{F(A,q)}$ via $V(-L)$; condensation compatibility via
  $M\otimes\mathbb R=L\otimes\mathbb R$ from Theorem C3.
- **Theorem C3 (condensation = even overlattice) proof added**: evenness of
  $M=\pi^{-1}(K)$ from isotropy of $K$ (explicit $x^2/2$ and $(x,y)$ computation),
  duality $M^\vee=\pi^{-1}(K^\perp)$ and $A_M\cong K^\perp/K$ with non-degenerate
  induced form, $M\otimes\mathbb R=L\otimes\mathbb R$ and signature equality,
  converse $K=M/L$ isotropic, and the Gauss-sum identity
  $\sum_A e^{2\pi i q}=|K|\sum_{K^\perp/K}e^{2\pi i q}$ by summing over cosets of
  $K$, giving $G(q_L)=[M:L]G(q_M)$ and invariance of $c$.
- **Boundary-bit sign**: introduced both Nikulin boundary bits
  $\varepsilon^\sigma_\ell(A)$ ($\sigma=\pm1$; the 2-adic condition is independent of
  $\sigma$, the odd-prime conditions carry $\sigma$).  Added Lemma 4.1 (active
  boundary sign): if $t_++t_-=\ell$ and $t_+-t_-\equiv c\pmod8$, then
  $(-1)^{t_-}=(-1)^{(\ell-c)/2}=:\sigma_\ell$, and existence at rank $\ell$ is
  equivalent to $\varepsilon^{\sigma_\ell}_\ell(A)=1$; the proof rewrites
  $t_+-t_-=c+8k$ and matches Nikulin's determinant conditions (B),(C).
  Theorem 4.3 (signature spectrum) item 3 and its proof sketch now state the
  active sign precisely instead of the informal “boundary bit with sign $(-1)^{t_-}$”.
- Rebuilt: 20 pp (was 19), 0 overfull boxes, no undefined references; canonical
  `results/signature-mod8.pdf` `cmp`-verified.

## 12. Final verification pass

Requested check (17 December 2026): rerun the cited scripts, re-check every count,
report submission readiness.  Runs used CPython 3 with exact integer, rational and
cyclotomic arithmetic in the project VM, from copies of `results/paperA-supplement/`.

### 12.1 Script reruns

All 22 scripts of Table 3 exit 0.  Wall times (s) of the rerun:

| script | rc | s |
|---|---:|---:|
| `smxplacod/m4/compute_table32.py` | 0 | 9 |
| `smxplacod/m4/verify_blocks.py` | 0 | 0 |
| `smxplacod/m4/block_table.py` | 0 | 7 |
| `smxplacod/m4/verify_criterion.py` | 0 | 1 |
| `smxplacod/m4/verify_cond.py` | 0 | 14 |
| `smxplacod/m4/verify_small_anti.py` | 0 | 8 |
| `smxplacod/m4/summary_stats.py` | 0 | 32 |
| `smxplacod/m3/scripts/report_checks.py` | 0 | 2 |
| `smxpui859/m1/verify.py` | 0 | 13 |
| `smxpui859/m3/scripts/verify_q2_obstructions.py` | 0 | 10 |
| `smxpui859/m3/scripts/verify_kk_small.py` | 0 | 10 |
| `smxpsqsdi/m1/scripts/verify_blocks.py` | 0 | 1 |
| `smxpsqsdi/m6/verify_q3.py` | 0 | 2 |
| `smxpsqsdi/m3/verify_claims.py` | 0 | 0 |
| `smxpui859/m7/q5_cert_small.py` | 0 | 2 |
| `smxpui859/m7/q5_search128.py` | 0 | 99 |
| `smxpui859/m7/q5_lagr_min.py` | 0 | 3 |
| `smxpx42rt/m3/scripts/smin_certificate.py` | 0 | 29 |
| `smxpx42rt/m3/scripts/cocycle_certificate.py` | 0 | 21 |
| `smxpx42rt/m3/scripts/validate_lowrank.py` | 0 | 40 |
| `smxq24e5t/m1/census.py` | 0 | 72 |
| `smxq24e5t/m7/census_256.py` | 0 | 193 |

Run conventions.  A first pass that invoked every script with working directory
equal to the script's own directory, from a flat copy (`.scratch/paperA_verify/`,
not named `.ultramath/`), failed for four scripts without any defect in the
scripts: the three Q5 scripts raise `ModuleNotFoundError: metric` because they
insert `../../../.ultramath/smxplacod/m4` into `sys.path`, and
`smin_certificate.py` raises `FileNotFoundError: 'work/smin_32.json'` because it
must be run from `smxpx42rt/m3/` as `python3 scripts/smin_certificate.py`.  With
the supplement copied to `<parent>/.ultramath/` and those three directory
conventions the six affected scripts exit 0 (times in the table are from that
second invocation).  Appendix A.5 and the supplement README now state the two
path conventions; the supplement zip was regenerated from the updated directory.

### 12.2 Counts re-checked

Every number in the main text and Appendix A was compared with the rerun outputs
and with the archived certificates:

- Block table: 114 rows = 30 C (C_1: 2; C_r, 2<=r<=8: 4 each), 6 E, 6 F, 72 U =
  36 odd prime powers p^k <= 125, two units each; all 36 bases prime.
- `compute_table32.py`: 260 classes of order <=32; c-distribution
  0:37, 1:37, 2:33, 3:28, 4:27, 5:28, 6:33, 7:37; 40 real, 64 Gauss, 14
  anti-involutions; order 4: 9 classes, order 16: 30 classes.
- `verify_criterion.py`: 4987 block multisets, 0 mismatches, 861 twist-real.
- `verify_cond.py`: 5416 subgroups, 561 isotropic, 0 mismatches.
- Census Table 1: 523 = 260+99+14+150; boundary-obstructed 16+8+1+8 = 33;
  tau=0: 227+70+13+102 = 412; tau=1: 33+29+1+48 = 111 (boundary by order
  16/8/1/8 from `cert_523.json`).
- Orders 49, 121, 125: 4+4+8 classes, all tau=0.
- Order 256: 281 classes, 21 boundary failures, tau 178/103, c-distribution
  0:47, 1:32, 2:37, 3:32, 4:32, 5:32, 6:37, 7:32; 1309 block multisets, 22 group
  types; 37 real, 79 Gauss, 30 anti-involutions, 37 anti-isometries.
- Extended orders: `cert_extended.json` has 1285 classes over the 20 orders
  36,48,49,72,81,96,100,108,121,125,144,162,200,216,225,243,256,324,400,486 with
  tau 0:963, 1:322; the 990 classes outside orders 81 and 256 have tau 0:772,
  1:218 (see 12.3).
- Signature spectrum: gap g = -2:144, 0:59, 2:79, 4:105, 6:136 (sum 523);
  s_min - ell = 0:86, 1:12, 2:105, 3:8, 4:118, 5:12, 6:134, 7:14, 8:33;
  s_indef = 2:49, 3:114, 4:145, 5:132, 6:72, 7:10, 8:1.
- Carry: 137,026 unordered pairs, d = -2:927, -1:73,239, 0:62,860, 0 bad;
  5000 deterministic triple checks pass.
- Rank <=4: `validate_lowrank.py` reproduces 93 = 1+16+25+25+26 classes with
  s_min <= 4, 0 warnings, 0 mismatches.
- Carry triple checks: 10^6 exhaustive small triples, 0 failures; 50,000 random
  triples, 0 failures.
- Q2: 426 exact block checks; 102 classes (1,2,9,12,30,48 by order); 35 collision
  groups; 76 colliding pairs, 0 failures; 0 collision groups after adding
  sigma_0; order-12 sequence sigma_0..8 = [0, None, 6, 2, 6, 2, 6, 2, 6],
  |tau_{2^k}|^2 = 12 (k=0), 0 (k=1), 48 (k>=2).
- Q3: Table 2 matches `blocks_out.txt`/`verify_out.txt`; order-4 image 2 of 9
  (C_1(1)^2, C_1(3)^2), order-16 image 5 of 30 (C_2(1)^2, C_2(3)^2, E_1^2,
  C_1(1)^4, C_1(1)^2+C_1(3)^2).
- Q5: 351 classes (1,2,9,12,30,48,99,150), no failure below 128, exactly four
  ordered pairs at order 128 (B_1 or B_2 against C_1(1)+C_3(3) or C_1(3)+C_3(1))
  with ambient classes A_+ (c=4) and A_- (c=0); E_2: |Aut|=96, |Anti|=4;
  L_0: |Aut(L_0)|=6, restrictions 2; (Z/2)^4: |Aut|=20160; Z/25: |Aut|=20.
- The explicit isometry T of Appendix A.4 was checked directly: q'(Te_i)=q(e_i)
  = (1/4, 7/8, 1/4, 3/16), all mixed polar terms vanish, the induced map is a
  bijection on all 128 elements, the value-distribution witness is N_C(3/16)=2,
  N_C(13/16)=0, N_C'(3/16)=0, N_C'(13/16)=2.

### 12.3 Discrepancy found and fixed

Section 6 and Appendix A.1 said that the extended orders 36,...,486 contribute
990 classes with tau = 0:963, tau = 1:322 (and that the extended set has 1285
classes).  `cert_extended.json` shows that 1285 classes and tau 0:963/1:322 are
the totals of the 20-order extended set including order 81 (14 classes) and
order 256 (281 classes), which the text counts separately; the 990 classes
outside orders 81 and 256 have tau = 0:772 and tau = 1:218 (963-178-13 = 772,
322-103-1 = 218).  Both sentences now give 1285/963/322 for the full extended
set and 990/772/218 for the classes outside orders 81 and 256.  Rebuilt: 20 pp,
0 overfull boxes, 0 LaTeX warnings, no undefined references; canonical
`results/signature-mod8.pdf` `cmp`-identical to `results/tex/signature-mod8.pdf`.

### 12.4 Submission readiness

- Paper: 20 pp, 0 overfull/underfull boxes, 0 LaTeX warnings, 0 undefined
  references/citations; 4 figures; bibliography of 8 published items; keywords
  present; author line `M. Truong and D. Smittle`, date 17 December 2026.
- Supplement: `results/paperA-supplement/` (206 files) and
  `results/paperA-supplement.zip` (229 entries), README with run instructions.
- Non-blocking points: no author affiliation and no MSC codes; the Q3 lift
  counts 2/9 and 5/30 are consequences of the block classification and the
  census, not printed by a single script; `census_extended.py` (extended-order
  census) is in the supplement but not in Table 3 and still reads the working
  repository's absolute path to `smxpx42rt/m6/tables/classes.csv`; open problems
  remain listed in §11.

## 13. Status of two open problems after swarm `smxr6igyz`

Two items of §11 were updated on 17 December 2026 to reflect results of swarm
`smxr6igyz` (folded in full in Paper B, Theorems 6.2, 7.8 and §9):

- §11 item 2 (Carry versus Aut-lift): now states the independence outcome — the carry
  class is determined by $c$ (and trivial on free presentations), while the Aut-lift
  splitting status varies within a definite genus; $A_1$ and $L_p$ share the profile
  $(1,1,1,0,0)$.
- §11 item 9 (Splitting): the existence question for $Q=C_2$ is now recorded with a
  positive answer (rank-18 lattice with $A_L\cong C_1(1)^{\oplus2}$; $L_p$ surjective
  non-split while $L_p\oplus U^m$ splits for $m\ge1$); the general splitting criterion
  beyond (K) remains open.
- Preamble: added `\newcommand{\N}{\mathbb{N}}`.

Rebuilt: 20 pp (unchanged), 0 overfull boxes, 0 LaTeX warnings, no undefined
references; canonical PDF cmp-identical.

## 14. Mirroring the m2 and m4 folds (abstract and §11 item 9)

The rank-2 indefinite results (m2: Theorems 5.4–5.5 of Paper B) and the rank-8
determinant-9 genus (m4: Theorem 7.10 of Paper B) were mirrored into Paper A on
17 December 2026, without changing any statement proved in Paper A:

- Abstract: a sentence recording the two splitting facts — in rank 2 every surjective
  indefinite even lattice with $|\Aut(A_L,q_L)|>4$ is non-split and $mU$ has
  $|\Aut(H_m)|=2^{\omega(m)}\varphi(m)$ with $\pi$ surjective exactly for $m\le4$;
  the rank-8 determinant-9 genus has exactly four classes, all split.
- §11 item 9 (Splitting): added the rank-2 non-split outcomes (section forces
  $Q\in\{1,C_2,V_4\}$; the scan $-\det\le1000$: 2088 classes, 1267 surjective, 838
  split, 429 non-split; first at determinant $-20$, $|Q|=12$), the family $mU$
  ($|Q|=2^{\omega(m)}\varphi(m)$, surjective iff $m\le4$, generalising $P_p=pU$),
  and the rank-8 determinant-9 genus (discriminant forms $O(3,2,a)$, $a\equiv1,2\pmod3$,
  and the hyperbolic $((\Z/3)^2,xy/3)$; 4 classes, all surjective and split, counts
  $2\,620/5$, $10\,208/10$, $3\,256/10$, $504\,640/180$). The closing caveat
  "These splitting results are not proved here" is unchanged.

The certificates remain those of `results/paperB-supplement/smxr6igyz/{m2,m4}/`
(see Paper B Appendix A.11–A.12). Rebuilt with latexmk: 20 pp (unchanged), 0
overfull boxes, 0 LaTeX warnings, no undefined references; canonical PDF
`results/signature-mod8.pdf` cmp-identical.
