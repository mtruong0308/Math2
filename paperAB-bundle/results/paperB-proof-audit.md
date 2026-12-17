# Paper B — proof and citation audit

Audit of `results/tex/splitting-autlift.tex` (PDF `results/splitting-autlift.pdf`), 17
December 2026, against the synthesis (`results/reality-open-problem-7-synthesis.md`
§§9–28) and primary sources.

Status codes as in the Paper A audit: **P** complete proof in text, **S** proof sketch in
text, **X** external citation, **R** proved only in the accepted reports / synthesis,
**C** certificate-only (exact finite computation).

## 1. Statement-by-statement status

| Item | Statement | Status | Notes / source |
|---|---|---|---|
| Lemma 2.1 | sections ↔ $Z^1(Q,N)$; $G$-conjugacy ↔ $Q$-orbits on $H^1(Q,N)$ | P (standard) | torsor argument; qualification added for the "Q acts trivially" clause (computed cases) |
| Prop. 2.2 | full-root structural criterion | P | proof added (roots intrinsic; $W(R)$ acts trivially on $A_R$; stabiliser) |
| Prop. 3.1 | $Q=C_2$, non-exponent-2 split via $-I$ | P | immediate from $Q=\{1,-1\}$ |
| Prop. 3.2 | $Q=V_4$ involution criterion | P | proof added (centrality of $-I$, generation of $V_4$) |
| §3, $H_2$ case | every surjective $H_2$ lattice splits | S | proof sketch added (Nikulin uniqueness; $L_v\subset E_8^a$; glue $H_{\mathrm{even}}$; stabiliser computation) |
| Thm. 4.1 | test forms $F_1$ and order-12 | S | split models + Nikulin uniqueness; explicit matrices |
| Kneser–GHS facts | $P=O'=E$, $N=P\rtimes V_4$, $G/P\cong V_4\times Q_G$ | X | Gritsenko–Hulek–Sankaran 2009, Thms 1.7, Props 3.3–3.4; Kneser |
| Thm. 4.2 | non-abelian $H^1$ criterion, profiles, torsors | S | proof sketch added (profile invariance, obstruction cocycle, Jordan–Zassenhaus) |
| §4 applications | $5U\oplus U^2$ profiles, sharpness | C/R | explicit computations, synthesis §16.3 |
| Thm. 5.1 | rank-1 $\langle N\rangle$ | S | proof sketch added (CRT count, image of $\{\pm1\}$) |
| Thm. 5.2 | ADE root lattices | S | proof sketch added; $A_n$ notation corrected to $Q=\Aut(A_{A_n},q)$ |
| Thm. 5.3 | $P_p=pU$ | S | proof sketch added; hypothesis corrected from "odd prime" to "prime" (the statement includes $p=2$) |
| Thm. 6.1 | $L_p=U\oplus\langle16p\rangle$ family | P | complete proof: explicit $M_p$ for surjectivity, Claim 1 (involutions), Claim 2 (integral reflections act by $\pm1$, all valuation cases), non-splitting; scripts in Appendix A.6 |
| §6 position | critical rank $3=\ell_q+2$, outside (K) | R | synthesis §17 |
| Thm. 7.1 | five exponent-2 forms with $|\Aut|=2$ | S | proof sketch added; $n=4$ exhaustive check ($7168$ forms) is C |
| Thm. 7.2 | $A_1^2{}^\pm$ definite ranks 2,6,10,14 | S/C | stabiliser criterion + Out computations; completeness by mass formula/Kneser (C) |
| Thm. 7.3 | $\Delta_3^1,\Delta_3^2$ ranks 7,9,15 | S/C | proof sketch added; masses/root counts from certificates |
| Thm. 7.4 | rank-17 det-32 and det-$\le128$ searches; order-4 bound | C | exhaustive computer searches (synthesis §§26–27); no hand proof |
| Thm. 7.5 | rank-23 $\Delta_3^2$: full-root 92-class layer ($\det R\le512$) and $E_8$-containing classes | C | synthesis §28, coordinator-verified (`certify.py` rerun); folded in this pass |
| Thm. 7.6 | non-surjective families in ranks $15+8j$ | S | proof sketch added ($q(h_j)=0$, coset minimum $\ge4$, trivial stabiliser, primitive) |
| Thm. 7.7 | non-surjective families in ranks $17+8j$ | S | proof sketch added (three families) |
| Prop. 8.1 | exact section/class counts ($A_n,D_n,E_6,E_8^r$) | S/C | proof sketch added; specific numbers from enumeration |
| §8 further counts | $A_2^2$, $A_2^2\oplus E_8$, $L_2,L_3,L_5$, lower bounds | C/R | synthesis §§10, 15 |
| §9 | computations and certificates | — | sentence softened: the structural criteria are algebraic, finite classifications/counts are computer-assisted |

## 2. Counts

Numbered environments: 1 lemma, 4 propositions, 13 theorems (20 items), plus unnumbered
claims ($H_2$ case, Kneser–GHS facts, applications, further counts).

After the edits:

- complete proof in text: **4** (Lemma 2.1 standard, Props 2.2, 3.1, 3.2);
- proof sketch in text: **14** ($H_2$ case, Thms 4.1, 4.2, 5.1, 5.2, 5.3, 6.1, 7.1, 7.2
  paragraph, 7.3, 7.5, 7.6, 7.7, Prop 8.1);
- certificate-only (wholly or in its numerical part): **Thms 7.4, 7.5** and the numerical
  parts of Thms 7.1–7.3, 7.4, 7.6–7.7 (root counts/orders/masses verified by computation),
  Prop. 8.1 and the further counts of §8;
- external citation: Kneser–GHS facts (GHS 2009; Kneser).

## 3. Citation audit

- **Gritsenko–Hulek–Sankaran**: the draft cited *The Kodaira dimension of the moduli of
  K3 surfaces*, J. Algebra 322 (2009). That is **not** the paper containing the
  Kneser/GHS orthogonal-group statements; the correct reference is *Abelianisation of
  orthogonal groups and the fundamental group of modular varieties*, J. Algebra **322**
  (2009), no. 2, 463–478 (DOI 10.1016/j.jalgebra.2009.01.037), Theorems 1.7 and
  Propositions 3.3–3.4. **Corrected in the draft.**
- Nikulin 1979/1980: bibitem correct; `\cite{Nikulin}` added at its first use in the
  proof discussion of Theorem 4.1.
- Brandhorst–Sonel–Veniani arXiv:2003.08914: bibitem correct; `\cite{BSV}` added.
- Internal references `[synthesis]`, `[reality]`, `[kreinqc]`: resolved in the latest
  pass — all three working-document citations and bibitems were removed; statements
  formerly cited to the working notes are restated self-containedly in Appendix A
  (including the explicit Gram matrix of $L_{12}$ and four further det-32 families).
  GHS is cited directly; its Theorem 1.7 and Propositions 3.3–3.4 were checked against
  arXiv:0810.1614.
- Kneser is now cited as \cite{Kneser} with the bibitem M. Kneser, *Erzeugung
  ganzzahliger orthogonaler Gruppen durch Spiegelungen*, Math. Ann. **255** (1981)
  453–462 (fixed in commit 0ba3e77; this audit line was stale).

## 4. Errors and fixes applied during the audit

1. Theorem 5.3 assumed "$p$ odd" but then listed $p=2$ ($2$ sections/$2$ classes);
   changed to "$p$ prime".
2. Theorem 5.2 wrote "$\Aut(A_n)$" for the automorphism group of the discriminant form;
   lattice automorphisms $O(A_n)$ have order $2(n+1)!$ and the intended group is
   $Q=\Aut(A_{A_n},q_{A_n})$. Corrected.
3. GHS bibliography entry corrected (see above).
4. Missing definition: the order-4 criterion in Theorem 7.4 used $c$ without defining it
   as the multiplicity $c_F$ of an irreducible factor; clarified.
5. Stale phrase "the rank-23 definite genus is the subject of a running search" replaced
   by "is not treated here".
6. Lemma 2.1 rephrased from "sections are precisely $Z^1(Q,N)$" to the correct bijection
   after fixing a section, and the trivial-$Q$-action clause qualified as computed cases.
7. §9 overstatement "the structural theorems are proved independently of the
   computations" replaced by a precise separation of algebraic criteria from
   computer-assisted classifications/counts.
8. Added proof sketches/arguments for the statements listed in §1 (structural criterion,
   $V_4$ criterion, $H_2$ case, $H^1$ criterion, rank-1, ADE, $P_p$, exponent-2
   classification, $\Delta$ ranks, families, counts).

## 5. Remaining gaps before submission

- Appendix A collects the certificate statements and script names for all C-items
  (Theorems 7.1–7.3, 7.4, 7.5, 7.6–7.7, Proposition 8.1, the counts of §8 and the
  §4/§6 computations), Theorem 7.4 has a proof sketch, and the scripts/data are
  packaged in `results/paperB-supplement/` (with README).  Some auxiliary scripts keep
  absolute paths from the working repository and would need path edits to rerun
  elsewhere; the main certificate scripts use paths relative to their member directory.
- The rank-23 definite $\Delta_3^2$ genus is only partially treated: Theorem 7.5
  settles the $E_8$-containing classes and the 92-class full-root layer with
  $\det R\le512$; the rest of rank 23 remains open.


## 6. Rank-23 92-class layer folded in from synthesis §28

After synthesis §28 was written (swarm `smxqyjrcp` ended exhausted; its 92-class
full-root layer and 9 $E_8$-containing classes were verified by a coordinator rerun of
`certify.py`, exit 0, 196 s; `mass_check.sage` exit 0), the verified rank-23 results
were folded into Paper B:

- New **Theorem 7.5** ("Rank $23$: full-root layer and $E_8$-containing classes") added
  after Theorem 7.4 (rank-17 searches), with proof sketch:
  1. $E_8$-containing lattices: $L\cong E_8\oplus M$ with $M$ one of the nine rank-15
     classes of Theorem 7.3; nine classes, root counts $414,422,430,446,478,494,510,542,606$;
     eight split, one non-surjective $E_8\oplus(D_8\oplus A_1\oplus D_6)$; eight
     full-root, the ninth $E_8\oplus(A_{13}+K)$ ($K=\binom{8\ -2}{-2\ 4}$) has root
     rank 21 and is split.
  2. The 92 full-root classes with $\det R\le512$: 62 split, 30 non-surjective,
     0 surjective non-split, arising among 329 rank-23 ADE types (50 carrying
     full-root glue); a table by $m=1,\dots,8$ gives types/classes/split/non-surjective
     ($7,33,24,74,7,83,4,97$; $6,23,1,32,0,3,0,27$; $62$ split; $30$ non-surjective).
  3. Mass values $4316059147606501/3818664606301630112150323200000$ and
     $m_{\rm gen}=90400907392342867835907019/57279969094524451682254848000000$
     ($7.1615\times10^{-10}$ of the genus mass); 93 distinct explicit classes with
     the non-full-root $E_8\oplus(A_{13}+K)$ class; the rest of the genus (root rank
     $<23$ or $\det R>512$) is not classified.
- Theorem 7.3's closing sentence updated: rank 23 is treated only in part in
  Theorem 7.5, the rest open.
- Abstract, summary item 5, §9 computations (new certificate entries and mass),
  §10 open problems item 4 and summary item 7 updated consistently.
- Bibliography entry for `synthesis` updated from sections 9--27 to 9--28.
- Fixed four overfull hboxes (three pre-existing in the rank-15/17 proofs, one new) by
  displaying the rank-7/9/15 masses and splitting the long root-count lists; the
  rebuild has 0 overfull boxes and no undefined references. PDF is 13 pp (was 12).

## 7. Diagrams added

Four TikZ diagrams were added to `splitting-autlift.tex` (Paper B now 14 pp, was 13):

- **Figure 1 (Aut-lift square, §2, after Proposition 2.2):** the two exact rows
  $1\to W(R)\to\operatorname{Stab}_{O(R)}(H)\to\operatorname{Stab}_{\Out(R)}(H)\to1$
  and $1\to\Osh(L)\to O(L)\xrightarrow{\pi}\pi(O(L))\to1$, with the middle isomorphism
  of Proposition 2.2, $W(R)\subseteq\Osh(L)$ and the action on $A_L=H^\perp/H$.
- **Figure 2 (splitting criteria, end of §3):** the criteria of Propositions 3.1, 3.2
  and 2.2 collected as three boxes feeding the splitting of
  $1\to\Osh(L)\to O(L)\to Q\to1$.
- **Figure 3 (Kneser--GHS subgroup structure, §4.2):** $P\triangleleft N\triangleleft G$
  with quotient $Q_G=G/N$, $N/P\cong V_4$ and $P$ perfect, matching $N=P\rtimes V_4$
  and $G/P\cong V_4\times Q_G$.
- **Figure 4 (definite rank landscape, end of §7.4):** the $\Delta_3^1$ and
  $\Delta_3^2$ ranks with the verified entries (ranks 7, 9, 15, 17, 23, 25 and the
  family towers $15+8j$, $17+8j$), arrows $+8$ for $E_8$ stabilisation.

Preamble additions: `\usepackage{float}`, `\usepackage{tikz}`,
`\usetikzlibrary{arrows.meta,positioning,calc}`. The text points to each figure.
Rebuilt with `latexmk -g -pdf -interaction=nonstopmode -halt-on-error`; 0 overfull
boxes, no undefined references; `results/splitting-autlift.pdf` copied and `cmp`-verified
(14 pp).


## 8. Consistency pass on the diagrams and Theorem 7.5

Rechecked the four diagrams and the rank-23 Theorem 7.5 against the sources and
against each other:

- **Theorem 7.5 numbers** match synthesis §28, `certify.out` (rerun: `CERTIFICATE OK`,
  exit 0, 196 s), `fullroot_det_le_512.json`, `types_summary_det_le_512.csv` and
  `e8_classes.json`: 92 classes = 62 split + 30 non-surjective (0 surjective
  non-split); by $m=1,\dots,8$: classes $6,23,1,32,0,3,0,27$, split
  $6,15,1,19,0,3,0,18$, non-surjective $0,8,0,13,0,0,0,9$; 329 ADE types, 50 with
  full-root glue; 9 $E_8$-containing classes with root counts
  $414,422,430,446,478,494,510,542,606$, eight split and one non-surjective, eight
  overlapping the 92 and one non-full-root $E_8\oplus(A_{13}+K)$; masses
  $4316059147606501/3818664606301630112150323200000$ and
  $90400907392342867835907019/57279969094524451682254848000000$, fraction
  $7.161530683881299\times10^{-10}$, union mass
  $332005758841657/293743431253971547088486400000$ (93 distinct classes);
  stabilisers 24 trivial + 6 $C_2$ trivial for the 30 non-surjective classes.
- **Fixes made in this pass:** defined $\mathcal H_R$ in the proof sketch of
  Theorem 7.5 (it was used undefined); added the missing `$Q\cong C_2$` justification
  for the involution-to-section step; made Figure 2's third box quote Proposition 2.2
  with its exact hypothesis ($\operatorname{Stab}_{\Out(R)}(H)=\langle\tau\rangle\cong C_2$
  and $\tau$ nontrivial on $A_L$); added “(8 overlap)” to the rank-23 box of Figure 4
  (the 92 full-root and 9 $E_8$-containing classes share eight classes, 93 distinct);
  defined $K=\bigl(\begin{smallmatrix}8&-2\\-2&4\end{smallmatrix}\bigr)$ at its first
  use in Theorem 7.3; clarified $\S9$'s wording (92 full-root classes include eight of
  the nine $E_8$-containing classes); Theorem 7.5 item 2 now says “is one of exactly
  92 isometry classes”.
- Rebuilt: 14 pp, 0 overfull boxes, no undefined references; canonical PDF
  `results/splitting-autlift.pdf` `cmp`-verified.


## 9. Certificate appendix and removal of working-document citations

- **Appendix A, "Computer-assisted certificates"** added (paper now 16 pp, was 14):
  A.1 exponent-2 forms, the $A_1^2{}^\pm$ genera and the ranks $7,9,15$ $\Delta$ genera,
  including the explicit Gram matrix of $L_{12}$; A.2 the rank-17 searches; A.3 the
  rank-23 full-root layer (and $E_8$-containing classes); A.4 the infinite families and
  four further explicit det-32 families; A.5 section/conjugacy counts; A.6 stable-range
  applications and the non-split family $L_p=U\oplus\langle16p\rangle$.
- **Theorem 7.4 proof sketch** added, following the rank-17 enumeration (58 types, 1088
  isotropic subgroups, 1080 quotient-$\Delta_3^1$, 75 full-root, 14 orbits: 11 split,
  3 non-surjective; order-4 criterion and the 65 candidates).
- **Internal working-document citations removed:** `\cite{reality}`,
  `\cite{kreinqc}`, `\cite{synthesis}` and their three bibitems are gone; the GHS
  bibitem no longer says “as cited in [synthesis]”; the sentence citing “§24 of
  [synthesis]” for four further families is replaced by explicit formulas in
  Appendix A.4; “explicit Gram matrix in [synthesis]” is replaced by the matrix in
  Appendix A.1; the `certify.py` reference points to Appendix A.3; “accepted sections”
  is reworded to “explicit sections”. The bibliography now has only Nikulin, GHS, BSV,
  Kneser.
- Rebuilt: 16 pp, 0 overfull boxes, no undefined references; canonical PDF
  `results/splitting-autlift.pdf` `cmp`-verified.


## 10. Supplementary material and full proof of Theorem 6.1

- **Supplementary material:** `results/paperB-supplement/` (411 files, 4.6 MB;
  `README.md` maps each member directory to the statement it certifies) packages all
  scripts, `.out` certificates and explicit data (Gram matrices, glue subgroups,
  sections, tables) referred to in Appendix A, preserving the `<swarm>/<member>/`
  structure. Appendix A now refers to this directory rather than `.ultramath/`.
- **Theorem 6.1:** the proof sketch was replaced by a complete proof.  It contains
  (1)–(3) the discriminant form computation, the determination of $Q_p\cong V_4$, and
  the explicit matrix $M_p$ with $\pi_p(M_p)=c=10p-1$ (surjectivity); and (4) the
  classification of involutions: Claim 1 ($A=\pm I$ or $\pm\sigma_w$, with
  $\sigma_w$ integral iff $k\mid\gcd(a,b,16p\xi)$), Claim 2 (every integral
  reflection acts on $A_{L_p}$ by $u\equiv1-16p\xi^2/k\pmod{16p}$), and the full
  valuation analysis for $T=8p\xi^2/k$: $T>0$ cases (i)–(iv), $T<0$ cases
  (i$'$)–(iv$'$), using $p\equiv5\pmod8$ (so $2$ is a non-square and $-1$ a square
  modulo $p$) to eliminate all but $u\equiv\pm1\pmod{16p}$; concluding that every
  involution maps into $\{\pm1\}$ and no section exists.
- Rebuilt: 17 pp (was 16), 0 overfull boxes, no undefined references; canonical PDF
  `results/splitting-autlift.pdf` `cmp`-verified.

## 11. Final verification pass

Requested check (17 December 2026): rerun the cited scripts, re-check every count,
report submission readiness.  Runs used CPython 3.12 and SageMath 10.8 in the
project VM, from a copy of `results/paperB-supplement/` (`.scratch/paperB_verify/`),
with each script's own directory as working directory.

### 11.1 Script reruns

All 60 scripts named in Appendix A exit 0.  There are 61 runs because
`smxqn0kls/m2/neighbor_orbits.sage <name>` takes one argument and was run for the
six names `E8A1, D10, D14, E8D6, E7sq, L4`.  Wall times in seconds (all rc $=0$;
sum of run times 4466 s, wall time about 54 min with three directory groups in
parallel):

| directory | scripts and times (s) |
|---|---|
| `smxqjlyks/m1` | `certify_d1.py` 0.2, `verify_n4.py` 0.3 |
| `smxqn0kls/m1` | `certify_all.sage` 3.3, `neighbor_enum.sage` 4.2, `mass_checks.sage` 2.7 |
| `smxqn0kls/m2` | `certify_all.sage` 5.4; `neighbor_orbits.sage` E8A1 2.4, D10 2.6, D14 117.9, E8D6 130.6, E7sq 97.4, L4 87.6 |
| `smxqoiwhk/m2` | `generate_rank15.sage` 20.4, `generate_rank9.sage` 2.9, `certify_rank15.sage` 5.7, `certify_small_ranks.sage` 3.1 |
| `smxqoiwhk/m1` | `certify_rank7_9.sage` 2.9, `certify_rank15.sage` 2.8, `search_rank15_det_le_128.sage` 113.7 |
| `smxqrbyrt/m1` | `validate_rank15.py` 58.3, `search_rank17.py` 83.7, `certify_fullroot.py` 4.4, `verify_out.py` 51.4 |
| `smxqpbpg7/m2` | `certify_rank17_det32.sage` 3.7, `search_order4_bounds.sage` 256.7, `certify_rank17_known15.sage` 4.0 |
| `smxqpbpg7/m1` | `certify_family.sage` 3.1, `variant_search.sage` 9.8, `certify_variant_families.sage` 3.3 |
| `smxqyjrcp/m1` | `certify.py` 303.2, `lib17.py` 0.6, `analyze_lib.py` 0.6, `isotropic_general.py` 0.0, `mass_m1234.py` 186.0, `analyze_fullroot.py` 45.5, `analyze_m5678.py` 1138.1, `finish_m8_mass.py` 121.0, `verify_counts_m5678.py` 1462.1, `assemble_results.py` 0.6, `export_tables.py` 0.0, `mass_check.sage` 1.0 |
| `smxprmwaq/m4` | `finite_forms.py` 0.0, `a2a2_sections.py` 0.6, `verify_h5_sections.py` 0.4, `a4a4_section.py` 0.4, `stabilization_bounds.py` 0.6, `e8_d8_count.py` 70.3 |
| `smxq3s9eh/m8` | `root_family_counts.py` 0.2, `verify_discriminant_families.sage` 1.1, `weyl_constants.sage` 32.0, `verify_L2_sections.py` 0.2, `verify_pU.py` 0.0 |
| `smxqfzc00/m3` | `verify_kneser_structure.py` 0.3, `spinor_norm.py` 0.3, `verify_sections_profiles.py` 0.5, `search_block_sections.py` 0.6, `verify_finite_forms.py` 0.0 |
| `smxqhww5w/m4` | `symbolic_family.py` 0.6, `certificate_family.py` 11.0, `verify_reflection_cases.py` 1.2, `verify_U80.py` 2.8 |

Output comparison.  48 outputs are identical to the archived `.out` files after
stripping printed run times.  Two are not, both benign:

- `smxqyjrcp/m1/analyze_m5678.py`: the archived `analyze_m5678.out` was a partial
  log (31 lines, stopping at `[181/191]`); the rerun completed (66 lines, 191
  types, 30 classes) with the summary `m 6 {'split': 3}`,
  `m 8 {'split': 18, 'non_surjective': 9}` and mass
  $1351275721/1208407573954339799040000$.  The supplement copy was replaced by
  the complete output.
- `smxprmwaq/m4/e8_d8_count.py`: the order of the 10 involution classes and 14
  order-4 classes is nondeterministic in Sage; as a multiset the output is
  identical and all summary numbers agree (`total involutions 199952`,
  `|Hom(D8,W(E8))| = 2805332224`, 678 classes, `A2+A2+E8` sections
  `168319933440`, 2712 classes).

Eleven runs have no archived `.out`: `mass_checks.sage`, the extra
`neighbor_orbits.sage E8A1` run, the five `smxprmwaq/m4` scripts, `verify_U80.py`
(checked directly against the paper; see below) and the three library modules
`lib17.py`, `analyze_lib.py`, `isotropic_general.py` (which print nothing).

### 11.2 Counts re-checked

Every number in the main text and Appendix A was compared with the rerun outputs
and the archived certificates:

- Theorem 7.1: 7168 non-degenerate forms on $(\Z/2)^4$, 448 alternating; orbit
  sizes 840, 1680, 2520, 1680; minimal $|\Aut|=8$; the five forms with
  $|\Aut|=2$ for $n\le 3$; all listed realising lattices (D8, 2U, $A_1^2$,
  $A_1^2\oplus U$, $D_6$, $-A_1^2\oplus U$, $A_1^2\oplus E_7$, diag(2,2,-2),
  $A_1\oplus D_6$, diag(2,-2,-2)) and their invariants.
- Theorem 7.2: ranks 2, 6, 10, 14 have 1, 1, 2, 4 classes; masses $1/8$,
  $1/46080$, $1/2229534720$, $42151/192824431607808000$; $|O(L)|$, $|O_\#(L)|$,
  $|\Aut(A_L,q_L)|=2$; both independent runs agree; the neighbour-orbit counts
  $10, 14, 34, 20, 41$ for $D_{10}, D_{14}, E_8D_6, E_7^2, L_4$ (and 14 for
  $E_8A_1$) all reproduce; the Gram matrix of $L_{12}$ was checked directly
  (even, positive definite, det 4, discriminant values $0,\frac12,\frac34,\frac34$).
- Theorem 7.3: rank 7: 1 class, 62 roots, $|O|=92160$, mass $1/92160$; rank 9:
  2 classes, 130 and 114 roots, $|O|=23224320$, $20643840$, mass
  $17/185794560$; rank 15: 9 classes, root counts $174, 182, 190, 206, 238, 254,
  270, 302, 366$, one non-surjective class $D_8\oplus A_1\oplus D_6$
  ($|O|=237817036800$, $|\mathrm{Out}|=4$, trivial stabiliser), mass
  $3773551/385648863215616000$.
- Theorem 7.4: rank-17 det 32: 8 classes, 3 non-surjective, 5 split, 0 surjective
  non-split, with the named non-surjective classes; det $\le128$: 58 types
  ($4,17,12,25$ for $m=1..4$), 1088 isotropic $H$, 1080 with quotient
  $\Delta_3^1$, 75 full-root, 14 orbits (11 split, 3 non-surjective, 0); the
  order-4 bound: 65 candidates, only $A_1\oplus D_4\oplus D_6^2$ (split) and
  $A_1\oplus D_8^2$ (non-surjective); rank-15 det $\le128$ independent check
  (46 types, 8 orbits, 7 split, 1 non-surjective).
- Theorem 7.5: 329 rank-23 ADE types, 50 with full-root glue, 92 classes (62
  split, 30 non-surjective, 0 surjective non-split); by $m$: types
  $7,33,24,74,7,83,4,97$, classes $6,23,1,32,0,3,0,27$, split
  $6,15,1,19,0,3,0,18$, non-surjective $0,8,0,13,0,0,0,9$; mass
  $4316059147606501/3818664606301630112150323200000$, fraction
  $7.161530683881299\times10^{-10}$, genus mass
  $90400907392342867835907019/57279969094524451682254848000000$; the 9
  $E_8$-containing classes have root counts $414,422,430,446,478,494,510,542,606$
  (eight split, one non-surjective); union mass
  $332005758841657/293743431253971547088486400000$; 24 trivial and 6
  $C_2$-acting-trivially stabilisers among the 30 non-surjective classes; the
  $m=5..8$ count check gives 191 types, isotropic $H$ totals by $m$
  $\{5{:}10,6{:}373,7{:}0,8{:}49089\}$, full-root $H$ totals
  $\{5{:}0,6{:}10,7{:}0,8{:}3084\}$ (total 3094).
- Theorems 7.6–7.7: family root-count formulas and all listed instances: ranks
  15, 23, 31 give $174, 542, 1166$; Family I gives $242, 674, 1362$; Family II
  gives $242, 610, 1234$; Family III gives $450, 418, 946, 850, 786, 754$; rank
  25 four classes ($674,610,450,418$) and rank 33 six
  ($1362,1234,946,850,786,754$); $|\mathrm{Out}|=4$, stabiliser 1; the four
  further det-32 families are certified for the listed 11 examples; the
  $E_8$-propagation roots $174, 414, 654$ and $242, 482, 722$.
- Proposition 8.1 and §8: $A_2:4/2$, $A_3:10/3$, $A_4:26/3$, $A_{12}:568504/7$;
  $D_6:632/6$, $D_7:3256/10$, $D_8:15360/10$, $D_{12}:0$; $E_6$: 892 sections in
  5 classes; $E_7,E_8$: 1/1; $I_1=199952$, $I_2=40677531904$,
  $I_3=8412178813227008$; $c_1=10, c_2=56, c_3=230, c_4=771$; $A_2^2$: 60
  sections in 4 classes with orbit sizes $18,18,18,6$; $A_2^2\oplus E_8$:
  $168319933440$ sections in 2712 classes with
  $|\mathrm{Hom}(D_8,W(E_8))|=2805332224$ in 678 classes; $L_2$: one class;
  $L_3=3U$: 1/1; $L_5=5U$: 0 sections; $L_3\oplus U$: $\ge10$;
  $A_2^2\oplus U$: $\ge29$; $L_5\oplus U$: three distinct character profiles.
- Theorem 6.1 and §4: the $p=5$ matrix and $Q=\{1,31,49,79\}$; the family
  certificates for the ten primes $p\le157$; reflection cases for
  $p=5,13,29,37,53,61$; the symbolic identities for $M_p$; the $5U\oplus U^2$
  Gram matrix, determinant $-25$, ranks and the three profiles A, B, C; the
  `verify_U80.py` check ($|A|=80$, $|Q|=4$, $Q$ units $\{1,31,49,79\}$,
  reflection images $u\in\{1,79\}$).

### 11.3 Text and supplement changes

No numerical error was found in the paper.  Changes made in this pass:

- `results/paperB-supplement/smxqyjrcp/m1/analyze_m5678.out` (an ignored `.out`
  file) was replaced by the complete rerun output; the archived copy was
  truncated at `[181/191]`.
- Supplement README: added a short "Running the scripts" section (invocation
  conventions, the argument of `neighbor_orbits.sage`, the complete
  `analyze_m5678.out`); `results/paperB-supplement.zip` regenerated (445 entries,
  412 files).
- This audit section.  The paper `.tex` and PDF are unchanged (17 pp, 0 overfull
  boxes, 0 LaTeX warnings, 0 undefined references).

### 11.4 Submission readiness

- Paper: 17 pp, 0 overfull/underfull warnings, 0 LaTeX warnings, 0 undefined
  references/citations; 4 figures; bibliography of 4 published items; author line
  `M. Truong and D. Smittle`, date 17 December 2026.
- Supplement: `results/paperB-supplement/` (412 files) and
  `results/paperB-supplement.zip` (445 entries).
- Non-blocking points: no author affiliation, no MSC codes and no keywords line;
  the lower bounds $L_5\oplus U\ge3$ and $L_5\oplus E_8\ge2$ of §8 are quoted
  from the earlier working notes rather than printed by a single supplement
  script (`stabilization_bounds.py` certifies $L_3\oplus U=10$ and
  $A_2^2\oplus U=29$; `search_block_sections.py` gives the three character
  profiles of $L_5\oplus U$); open problems are listed in §10.

## 12. Folding the accepted swarm `smxr6igyz` results (Theorems 6.2, 7.8, §9)

Three results accepted by the coordinator from swarm `smxr6igyz` (members m5, m6, m7)
were integrated into Paper B on 17 December 2026:

- **Theorem 6.2 (`thm:stab`; m5, direction d6).** Stabilisation of the non-split family:
  for every prime $p\equiv5\pmod8$ and every $m\ge1$ the lattice $L_p\oplus U^m$ splits
  (explicit integral involution $H_k$ built from $y,z$ and
  $A=I_4+\frac83y(J_2y)^{\mathsf T}+\frac13z(J_2z)^{\mathsf T}$), while $L_p$ is
  non-split (Theorem 6.1); $L_p\oplus U^m$ satisfies (K) for $m\ge2$. Placed in §6
  after the Position paragraph, with a full proof.
- **Theorem 7.8 (`thm:r18`; m6, direction d2).** Rank-18 surjective non-split class with
  $Q=C_2$: $L=R+\Z h$, $R=A_9\oplus A_9$,
  $h=\frac15(1,2,3,4,0,1,2,3,4,2,4,1,3,0,2,4,1,3)$; $A_L\cong A_1^2{}^+$, $180$ roots,
  $\Out(R)=D_8$, stabiliser $C_4$ with trivial involution action, order-4 lift giving
  surjectivity and no involution mapping to $\theta$. Placed at the end of §7 with a
  proof sketch; the exhaustive rank-18 ADE full-root search $\det R=4m^2\le256$
  (three full-root classes) is recorded there.
- **§9 (new section; m7, direction d4).** Carry data and the Aut-lift obstruction:
  Proposition 9.1 (the carry class $[d]=-c^*[\varepsilon]$ pulls back to zero on every
  free presentation $\N^k\to M_S$; it is relation-level, with the O1 witness
  $2x\cong2y$) and Theorem 9.2 (the Aut-lift obstruction is not determined by the
  discriminant form, genus or carry data; four-case table for $(\tau,\text{status})$
  with $Q=C_2$; $A_1$ and $L_p$ share the profile
  $(c,\ell,s_{\min},\tau,d(A,A))=(1,1,1,0,0)$; all eight phases occur among split ADE
  lattices), plus the remark on the absence of a functorial identification. Definitions
  of $c,s_{\min},d,[d],\tau$ are recalled in the section.

Other edits: abstract and Summary items 4–7 updated (new item 7 for §9; open problems
reduced to the remaining questions), the computations list extended with the new
certificates, the open-problems list shortened (items on $Q=C_2$ existence and the
carry relation removed as settled), and Appendix A gained subsections A.7
(`app:stab`), A.8 (`app:r18`) and A.9 (`app:carry`). The certificates of the three
members were copied into `results/paperB-supplement/smxr6igyz/{m5,m6,m7}/` (50 files,
without caches), the README directory map extended, and the supplement zip regenerated
(500 entries, 462 files).

Rebuilt with latexmk: 21 pp (was 17), 0 overfull boxes, 0 LaTeX warnings, no undefined
references; canonical PDF `results/splitting-autlift.pdf` cmp-identical.

**Addendum (m8, direction d3).** After the first folding, member m8's report was
accepted: the rank-$18$ $A_1^2{}^+$ genus is classified (13 classes, mass
$692319119/15105094674429247488000$, 10 split, 2 non-surjective, 1 surjective
non-split, namely the class of Theorem 7.8).  It was folded as Theorem 7.9
(`thm:r18genus`) with proof sketch, appendix subsection A.10 (`app:r18genus`),
abstract/Summary/open-problems/computations updates, and the certificates copied to
`results/paperB-supplement/smxr6igyz/m8/` (47 files).  Rebuilt: 21 pp, 0 overfull
boxes, 0 LaTeX warnings, no undefined references; canonical PDF cmp-identical.

## 13. Folding the unsubmitted drafts m1, m2, m4 (Theorems 5.4, 5.5, 7.10, 7.11)

Swarm `smxr6igyz` ended with four accepted results (m5–m8, §12 above) and four
members that ended without submitting: m1 (d7), m2 (d5), m3 (d1) and m4 (d9).
The three directories with finished computations were re-run by the coordinator and
their outputs reproduced; they were then folded into Paper B as four new theorems.

- **Theorem 5.4 (`thm:mU`; m2).** The family $mU$: $A_L\cong H_m=((\Z/m)^2,xy/m)$,
  $|\Aut(H_m)|=2^{\omega(m)}\varphi(m)$, $O(mU)=\{\pm I,\pm\mathrm{swap}\}$, image
  order $1,2,4$ for $m=1,2,m\ge3$, surjective iff $m\in\{1,2,3,4\}$ (sections/classes
  $1/1$, $2/2$, $1/1$, $1/1$), index $2^{\omega(m)-2}\varphi(m)$ for $m\ge3$; proved
  in the paper via the primitive isotropic vectors of $H_{p^a}$ (generalises
  Theorem 5.3, $P_p=pU$). `mU_check.py` verifies $1\le m\le15$; output identical.
- **Theorem 5.5 (`thm:rank2ns`; m2).** A section in rank 2 embeds $Q$ in
  $O(1,1;\R)$, whose finite subgroups are $1,C_2,V_4$; hence $|Q|>4$ forces
  non-splitting, and $Q\cong V_4$ can fail. Four explicit lattices: $G_1=[[-4,2],[2,4]]$
  ($\det=-20$, $|Q|=12$, $Q\cong D_{12}$), $G_2=[[-4,4],[4,4]]$ ($\det=-32$, $Q\cong
  C_2^3$), $G_3=[[4,7],[7,-14]]$ ($\det=-105$, $Q\cong C_2^3$), $G_4=[[-12,4],[4,10]]$
  ($\det=-136$, $Q\cong V_4$, $O(L)=\SO(L)$). The exhaustive scan
  (`certify_rank2.py 1000`, 32 s) gives 2194 proper forms / 2088 isometry classes,
  1267 surjective, 838 split, 429 non-split (376 with $|Q|>4$, 53 with $Q\cong V_4$
  and no improper automorph); all 357 with $|Q|\le2$ split, and of the 534 with
  $Q\cong V_4$ 481 split. The draft's featured examples were $D=32$ ($Q=8$) and
  $D=136$; the scan shows the smallest is $D=20$ ($|Q|=12$), and the theorem uses
  the scan's ordering. **This contradicts the paper's former wording "the first—and
  only known—surjective non-split family is $L_p$"**: the abstract, Summary item 4,
  the §6 "Position" paragraph and the open problems were rewritten accordingly
  (the §6 title is now "The family $L_p=U\oplus\langle16p\rangle$").
  Reruns: `certify_rank2.py 1000` (31.6 s, output matches), `mU_check.py`,
  `verify_examples.py` (identical); `gen_forms_1000.sage 1000` +
  `BinaryQF_reduced_representatives` cross-check (per-D class sets equal up to the
  reduction convention). Independent recheck of the 53 non-split $V_4$ classes:
  0 improper automorphs in all 53; all 481 split $V_4$ classes have an improper
  involution.
- **Theorem 7.10 (`thm:r8det9`; m4).** The rank-8 determinant-9 genus: 4 classes
  $A_8$, $L_{E_7}$, $L_{84}$, $E_6\oplus A_2$, all surjective and split; table with
  $|\#\Phi|$, $|O(L)|$, $A_L$, $|Q|$, $|N|$, sections and classes ($2\,620/5$,
  $10\,208/10$, $3\,256/10$, $504\,640/180$); genus masses $1/645120$, $1/645120$,
  $1/1244160$ (sum $17/4354560$); $A_8$, $L_{E_7}$ and $L_{84}$ agree with
  Proposition 8.1, the $E_6\oplus A_2$ count is new.
  Reruns (all exit 0, outputs identical to the archived `.out`):
  `certify_rank8_det9.sage` (2.8 s), `root_systems.sage`, `check_Qstructure.sage`,
  `w6_hom.sage`, `wd7_classes.sage`, `ct_counts2.gap`, `confirm_p5.sage`,
  `neighbors_p2_p5.sage`, `small_counts.py`, `check_negI_E6.sage`.
- **Theorem 7.11 (`thm:e8idx4`; m1).** Index-4 sublattices of $E_8$: 11 $W(E_8)$-orbits
  (4 with quotient $V_4$, orbit sizes 1120, 1575, 3780, 4320; 7 with quotient $C_4$,
  sizes 240, 2160, 6720, 8640, 15120, 15120, 17280), 10 isometry classes (two
  $A_7$ orbits isometric), one non-surjective orbit ($V_4[1,2,3]$), the other ten
  split with exact section/class counts.
  Reruns (all exit 0, outputs identical; only timing fields of the JSONs differ):
  `orbits.py`, `classes.py`, `autgroups.py`, `structures.py`, `split.py`,
  `sections.py`, `roots.py`, `isometry_pair.py`.

**Not folded: m3 (d1).** m3 ended without a report or board finding; its directory
contains only exploratory scripts for the exact section counts of $L_3\oplus U$,
$L_5\oplus U$, $L_5\oplus E_8$ (explicit $4\times4$ matrix sections, fixed-sublattice
profiles). Nothing citable.

**Where things went.** New §5.1 (Theorems 5.4, 5.5), new §7.5 (Theorem 7.10) and
§7.6 (Theorem 7.11); abstract; Summary items 3–5; §6 title and Position paragraph;
computations list and the computation paragraph of §10; open problems §11 items 1, 3,
4; appendix subsections A.11 (`app:rank2`), A.12 (`app:r8det9`) and A.13
(`app:e8idx4`). Certificates copied to
`results/paperB-supplement/smxr6igyz/{m1,m2,m4}/` (142 files without caches); the
README directory map was extended and the zip regenerated.

Rebuilt with latexmk: 25 pp (was 21), 0 overfull boxes, 0 LaTeX warnings, no
undefined references; canonical PDF `results/splitting-autlift.pdf` cmp-identical.

**Wording pass.** The abstract and §11 were sharpened to name the new results
explicitly: the abstract now records the $504\,640$ sections in $180$ classes of
$E_6\oplus A_2$, the exact section counts of the index-$4$ sublattices of $E_8$, and
lists them among the collected counts; §11 item 3 marks the rank-$8$ determinant-$9$
genus and the index-$4$ sublattices as settled, and item 4 adds the open question of
a structural description of the rank-$2$ surjective non-split classes with
$Q\cong V_4$ beyond the scan $-\det\le1000$. Rebuilt: 25 pp, 0 overfull boxes,
0 LaTeX warnings; canonical PDF cmp-identical.
