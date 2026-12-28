# Report (m4, direction d9): complete classification of positive definite even lattices of rank 8 and determinant 9

## Problem

Open problem 4 of Paper B asks for complete classifications of definite genera beyond the
tabulated ranks.  I treated the first 3-elementary determinant, rank 8 and determinant 9:
classify all positive definite even lattices \(L\) of rank 8 with \(\det L=9\), determine
their full isometry groups \(O(L)\), their discriminant forms \(A_L\), the image of
\(\pi:O(L)\to Q=\operatorname{Aut}(A_L,q_L)\), and the exact section and conjugacy-class
counts when \(\pi\) is surjective.

## Main theorem

Let \(L\) be positive definite even of rank 8 and determinant 9.  Then \(L\) is isometric
to exactly one of the following four lattices.  In the table, \(\#\Phi\) is the number of
roots, \(G_L\) is an explicit Gram matrix (see below), and \(N=\ker\pi=O_\#(L)\).

| class | root system | \(\#\Phi\) | \(|O(L)|\) | \(A_L\) | \(|Q|\) | \(|N|\) | sections | conjugacy classes |
|---|---:|---:|---:|---|---:|---:|---:|---:|
| \(A_8\) | \(A_8\) | 72 | 725 760 | \(C_9\), \(a\equiv1\pmod3\) | 2 | 362 880 | 2 620 | 5 |
| \(L_{E_7}\) (E7-glue) | \(E_7\) | 126 | 5 806 080 | \(C_9\), \(a\equiv1\pmod3\) | 2 | 2 903 040 | 10 208 | 10 |
| \(L_{84}\) | \(D_7\) | 84 | 645 120 | \(C_9\), \(a\equiv2\pmod3\) | 2 | 322 560 | 3 256 | 10 |
| \(E_6\oplus A_2\) | \(E_6+A_2\) | 78 | 1 244 160 | \(C_3^2\), hyperbolic | 4 | 311 040 | 504 640 | 180 |

All four lattices have \(\pi\) surjective and split.  In particular this genus contains no
surjective non-split class and no non-surjective class.  The exact counts for
\(E_6\oplus A_2\) (504 640 sections in 180 classes) are not among the counts tabulated in
Paper B; the other three counts are included for completeness.

The three genus masses are
\[
m(C_9,a\equiv1)=\frac1{645120},\qquad
m(C_9,a\equiv2)=\frac1{645120},\qquad
m(C_3^2,\mathrm{hyp})=\frac1{1244160},
\]
whose sum is \(17/4354560\).

## Proof / certificate

### 1. Finite quadratic modules of order 9

There are four isometry classes of non-degenerate finite quadratic modules of order 9:

* cyclic \(C_9=\mathbb Z/9\), \(q_a(x)=a x^2/9\), \(a\in(\mathbb Z/9)^\times\).  Squares
  modulo 9 are \(\{1,4,7\}\), so there are two classes, represented by \(a=1\) and \(a=2\).
  For both, the exact Gauss sum in \(\mathbb Q(\zeta_9)\) is
  \(\sum_{x=0}^8\zeta_9^{a x^2}=3\), so the Brown/Milgram invariant is \(\beta=0\).
* non-cyclic \(C_3^2\).  Over \(\mathbb F_3\) there are two non-degenerate symmetric
  bilinear forms, hence two quadratic refinements
  \(q(x)=x^T A x/3\): the hyperbolic form (representative \(q=xy/3\), \(|\operatorname{Aut}|=4\))
  has exact Gauss sum \(+3\) and \(\beta=0\); the anisotropic form
  \(q=(x^2+y^2)/3\) (\(|\operatorname{Aut}|=8\)) has Gauss sum \(-3\) and \(\beta=4\).

For every even lattice Milgram's theorem gives
\(\beta(A_L,q_L)\equiv \sigma(L)\pmod 8\).  Here \(\sigma(L)=8\equiv0\pmod8\), so the
anisotropic \(C_3^2\) form is excluded.  Exactly three discriminant forms remain, defining
exactly three genera.  The script `work/certify_rank8_det9.sage` (Part 1) verifies the
Gauss sums and automorphism orders exactly in a cyclotomic field.

### 2. Completeness of the genus lists

Explicit seeds:

* \(A_8\) (Cartan matrix) for the genus \(C_9,a\equiv1\);
* \(E_7\oplus\langle18\rangle\) glued by the isotropic vector \(g_{E_7}+v/2\), where
  \(q(g_{E_7})=3/4\) and \(v^2=18\), for the same genus;
* the index-3 sublattice of \(E_8\),
  \(L_v=\{x\in E_8:(x,v)\equiv0\pmod3\}\) with \(v=(1,0,1,0,0,0,0,0)\), for the genus
  \(C_9,a\equiv2\);
* the standard block lattice \(E_6\oplus A_2\) for the hyperbolic genus.

For each genus I ran Kneser \(p\)-neighbour enumeration (`neighbor_iteration`, exact
integral arithmetic) and checked the Smith--Minkowski--Siegel mass identity
\(\sum_{\text{classes}}1/|O(L)|=m_{\text{genus}}\).  The results (reproduced in
`work/certify_rank8_det9.out`, and with primes \(p=2,5\) independently in
`work/neighbors_p2_p5.out`; for \(C_9,a\equiv2\) also \(p=7\) in `work/confirm_p5.out`)
are:

\[
\begin{array}{c|c|c|c}
\text{genus}&\text{mass}&\text{neighbour classes}&\sum 1/|O(L)|\\ \hline
C_9,\ a\equiv1 &1/645120&2\ (|O|=725760,\ 5806080)&1/645120\\
C_9,\ a\equiv2 &1/645120&1\ (|O|=645120)&1/645120\\
C_3^2,\ \mathrm{hyp}&1/1244160&1\ (|O|=1244160)&1/1244160
\end{array}
\]

All three equalities are exact rational identities, certifying that the displayed lists
are complete.

Explicit Gram matrices:

\[
G(A_8)=\begin{pmatrix}2&-1&&&\\-1&2&-1&&\\&\ddots&\ddots&\ddots&\\&&-1&2&-1\\&&&-1&2\end{pmatrix},\qquad
G(E_6\oplus A_2)=\operatorname{diag}(C(E_6),C(A_2)),
\]
\[
G(L_{E_7})=
\begin{pmatrix}
2&0&-1&0&0&0&0&0\\
0&2&0&-1&0&0&0&-1\\
-1&0&2&-1&0&0&0&0\\
0&-1&-1&2&-1&0&0&1\\
0&0&0&-1&2&-1&0&-1\\
0&0&0&0&-1&2&-1&0\\
0&0&0&0&0&-1&2&1\\
0&-1&0&1&-1&0&1&6
\end{pmatrix},
\]
\[
G(L_{84})=
\begin{pmatrix}
10&3&6&8&0&0&0&12\\
3&4&2&4&0&0&0&6\\
6&2&6&5&0&0&0&9\\
8&4&5&10&-1&0&0&12\\
0&0&0&-1&2&-1&0&0\\
0&0&0&0&-1&2&-1&0\\
0&0&0&0&0&-1&2&0\\
12&6&9&12&0&0&0&18
\end{pmatrix}.
\]

All are integral, even, positive definite, of determinant 9.  The root sublattices were
identified independently by extracting simple roots from the norm-2 vectors:
`work/root_systems.out` gives \(A_8,E_7,D_7,E_6+A_2\) respectively.

### 3. \(\operatorname{Aut}(A_L,q_L)\), images, sections

The script `work/certify_rank8_det9.sage` (Part 3) computes \(\operatorname{Aut}(A_L,q_L)\)
by exact enumeration of the 9-element module, maps every generator of \(O(L)\) to its
permutation action on \(A_L\), and computes the subgroup image and kernel.  Output:
all four images equal \(Q\), with kernel orders as in the table.  The structures are
\(Q\cong C_2\) for the three cyclic classes and \(Q\cong C_2^2\) for \(E_6\oplus A_2\)
(checked in `work/check_Qstructure.out`).

The section counts follow from the exact group structures:

* \(O(A_8)=W(A_8)\times\langle-I\rangle\), \(N=W(A_8)\cong S_9\).  Sections correspond
  to involutions of \(W(A_8)=S_9\): \(2620\) sections, \(5\) classes (identity plus four
  order-2 classes; GAP character table `work/ct_counts2.out`).
* \(O(L_{E_7})=W(E_7)\times\langle-I_L\rangle\), \(N=W(E_7)\).  Sections correspond to
  involutions of \(W(E_7)\): \(10208\) sections, \(10\) classes (identity plus nine
  order-2 classes; `work/ct_counts2.out`).
* \(O(L_{84})=W(D_7)\times\langle-I_L\rangle\), \(N=W(D_7)\).  Sections correspond to
  involutions of \(W(D_7)\): \(3256\) sections, \(10\) classes (identity plus nine
  order-2 classes; direct signed-permutation computation in `work/wd7_classes.out`).
* \(O(E_6\oplus A_2)=O(E_6)\times O(A_2)=(W(E_6)\times C_2)\times(S_3\times C_2)\).
  Here \(N=W(E_6)\times S_3\), \(Q\cong C_2^2\), and \(O(L)=N\times V\) with \(V\cong Q\)
  central.  Sections are \(\operatorname{Hom}(Q,N)\):
  \[
  |\operatorname{Hom}(V_4,W(E_6))|=50\,464,\qquad
  \#(W(E_6)\text{-orbits})=45
  \]
  (explicit enumeration in `work/w6_hom.out`), and
  \(|\operatorname{Hom}(V_4,S_3)|=10\) with \(4\) \(S_3\)-orbits.  Thus
  sections \(=50464\cdot10=504\,640\), classes \(=45\cdot4=180\).  Splitting is also
  witnessed by the explicit involution \(h=\operatorname{diag}(-I_6,I_2)\), whose image
  is \(\ne 1,-I\) (`work/certify_rank8_det9.out`).

## Scope and what remains open

* The theorem is complete for positive definite even rank 8 and determinant 9 only.  It
  does not address the open ranks of Problem 4 (\(A_1^2{}^+\) rank 18, \(A_1^2{}^-\) rank
  22, the remaining rank-23 \(\Delta_3^2\) genus, rank 17 beyond determinant 128) nor the
  general splitting/surjectivity problems 1, 2, 3, 5, 6.
* No surjective non-split or non-surjective class occurs in this genus; all four classes
  split.
* Everything is exact (integer/rational/cyclotomic arithmetic); no numerical
  approximation is used.

## Reproduction

Run from `.ultramath/smxr6igyz/m4/`:

```
sage work/certify_rank8_det9.sage | tee work/certify_rank8_det9.out
sage work/root_systems.sage | tee work/root_systems.out
sage work/check_Qstructure.sage | tee work/check_Qstructure.out
sage work/w6_hom.sage | tee work/w6_hom.out
sage work/wd7_classes.sage | tee work/wd7_classes.out
gap -q work/ct_counts2.gap | tee work/ct_counts2.out
sage work/confirm_p5.sage | tee work/confirm_p5.out
sage work/neighbors_p2_p5.sage | tee work/neighbors_p2_p5.out
python3 work/small_counts.py | tee work/small_counts.out
sage work/check_negI_E6.sage | tee work/check_negI_E6.out
```

All exit status 0 and reproduce the displayed tables and assertions.  Main files:
`work/certify_rank8_det9.sage` (classification, masses, Aut/image, Gauss sums),
`work/certify_rank8_det9.out`, `work/root_systems.sage/.out`,
`work/check_Qstructure.sage/.out`, `work/w6_hom.sage/.out`,
`work/wd7_classes.sage/.out`, `work/ct_counts2.gap/.out`,
`work/neighbors_p2_p5.sage/.out`, `work/confirm_p5.sage/.out`, `work/small_counts.py/.out`, `work/check_negI_E6.sage/.out`.
